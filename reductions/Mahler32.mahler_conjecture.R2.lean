import FormalConjectures.Wikipedia.Mahler32
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
# Reduction of Mahler's 3/2 Problem via Mahler's Recurrence and 2-adic Valuation

For any Z-number `x > 0`, let `g_n = Nat.floor (x * (3 / 2) ^ (n + 1))` and
`r_n = Int.fract (x * (3 / 2) ^ (n + 1))`. Inside `main`, we prove unconditionally:

1. **Mahler's recurrence (Mahler 1968)**: `g_0 >= 1` and `g_n = T^[n] g_0` for all `n`,
   where `T(m) = (3 * m + 1) / 2`.
2. **Exact fractional-part dynamics**: if `g_n` is even then `r_{n+1} = (3 / 2) * r_n` and
   `r_n < 1 / 3`; if `g_n` is odd then `r_{n+1} = (3 / 2) * r_n - 1 / 2` and `1 / 3 <= r_n < 1 / 2`.
3. **Forbidden parity patterns**: no two consecutive iterates are odd (so `g_n % 4 != 3` for
   all `n`), and the alternating pattern `odd, even, odd, even, odd` is impossible (since it
   forces `r_n >= 133 / 243 > 1 / 2`). Consequently, every 5 consecutive iterates contain at
   most 2 odd terms.

This reduces `Mahler32.mahler_conjecture` to two purely arithmetic hypotheses on the Mahler map
`T(m) = (3 * m + 1) / 2`:
- `H1`: No positive integer whose `T`-orbit has unbounded 2-adic valuation can avoid `3 mod 4`
  and have at most 2 odd terms in every 5 consecutive iterates.
- `H2`: Every `T`-orbit starting from `g >= 1` has unbounded 2-adic valuation (hits multiples
  of `2 ^ K` for every `K`).

Reference: K. Mahler, An unsolved problem on the powers of 3/2, J. Austral. Math. Soc. 8 (1968),
313-321.
-/

namespace OMA.R_Mahler32_mahler_conjecture_R2

/-- No Mahler orbit starting from `g >= 1` with unbounded 2-adic valuation can avoid `3 mod 4`
and contain at most 2 odd terms in every block of 5 consecutive iterates. -/
def H1 : Prop :=
  ∀ g : ℕ, 1 ≤ g →
    (∀ K : ℕ, ∃ n : ℕ, 2 ^ K ∣ (fun m => (3 * m + 1) / 2)^[n] g) →
    (∀ n : ℕ, (fun m => (3 * m + 1) / 2)^[n] g % 4 ≠ 3) →
    (∀ n : ℕ, (Finset.range 5).sum (fun k => (fun m => (3 * m + 1) / 2)^[n + k] g % 2) ≤ 2) →
    False

/-- Every Mahler orbit starting from `g >= 1` has unbounded 2-adic valuation. -/
def H2 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ K : ℕ, ∃ n : ℕ, 2 ^ K ∣ (fun m => (3 * m + 1) / 2)^[n] g

section

private lemma natFloor_add_fract {y : ℝ} (hy : 0 ≤ y) :
    (Nat.floor y : ℝ) + Int.fract y = y := by
  have hfl : (Int.floor y : ℝ) = (Nat.floor y : ℝ) := by
    have hi : Int.floor y = (Nat.floor y : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast Nat.floor_le hy, by exact_mod_cast Nat.lt_floor_add_one y⟩
    rw [hi]
    norm_cast
  rw [← hfl, Int.floor_add_fract]

private lemma floor_and_fract_of_eq {y r : ℝ} {m : ℕ}
    (h : y = (m : ℝ) + r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Nat.floor y = m ∧ Int.fract y = r := by
  have hy0 : 0 ≤ y := by rw [h]; positivity
  have hfl : Nat.floor y = m := by
    rw [Nat.floor_eq_iff hy0]
    constructor <;> linarith
  have hfr : Int.fract y = r := by
    have hsum := natFloor_add_fract hy0
    rw [hfl] at hsum
    linarith
  exact ⟨hfl, hfr⟩

private lemma floor_step {y : ℝ} (hy : 0 ≤ y)
    (h1 : Int.fract y < 1 / 2) (h2 : Int.fract ((3 / 2 : ℝ) * y) < 1 / 2) :
    Nat.floor ((3 / 2 : ℝ) * y) = (3 * Nat.floor y + 1) / 2 ∧
    (Nat.floor y % 2 = 0 →
      Int.fract ((3 / 2 : ℝ) * y) = (3 / 2 : ℝ) * Int.fract y ∧ Int.fract y < 1 / 3) ∧
    (Nat.floor y % 2 = 1 →
      Int.fract ((3 / 2 : ℝ) * y) = (3 / 2 : ℝ) * Int.fract y - 1 / 2 ∧ 1 / 3 ≤ Int.fract y) := by
  set g := Nat.floor y
  set r := Int.fract y
  have hr0 : 0 ≤ r := Int.fract_nonneg y
  have hy_eq : y = (g : ℝ) + r := (natFloor_add_fract hy).symm
  rcases Nat.mod_two_eq_zero_or_one g with heven | hodd
  · obtain ⟨k, hk⟩ : ∃ k, g = 2 * k := ⟨g / 2, by omega⟩
    have hmul : (3 / 2 : ℝ) * y = ((3 * k : ℕ) : ℝ) + (3 / 2 : ℝ) * r := by
      rw [hy_eq, hk]
      push_cast
      ring
    have ⟨hfl, hfr⟩ := floor_and_fract_of_eq hmul (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [hfl, hk]
      omega
    · intro _
      refine ⟨hfr, ?_⟩
      linarith
    · intro hbad
      omega
  · obtain ⟨k, hk⟩ : ∃ k, g = 2 * k + 1 := ⟨g / 2, by omega⟩
    have hr_ge : 1 / 3 ≤ r := by
      by_contra hlt
      push Not at hlt
      have hmul : (3 / 2 : ℝ) * y = ((3 * k + 1 : ℕ) : ℝ) + (1 / 2 + (3 / 2 : ℝ) * r) := by
        rw [hy_eq, hk]
        push_cast
        ring
      have ⟨_, hfr⟩ := floor_and_fract_of_eq hmul (by linarith) (by linarith)
      linarith
    have hmul : (3 / 2 : ℝ) * y = ((3 * k + 2 : ℕ) : ℝ) + ((3 / 2 : ℝ) * r - 1 / 2) := by
      rw [hy_eq, hk]
      push_cast
      ring
    have ⟨hfl, hfr⟩ := floor_and_fract_of_eq hmul (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [hfl, hk]
      omega
    · intro hbad
      omega
    · intro _
      exact ⟨hfr, hr_ge⟩

private lemma z_step {x : ℝ} (hx : IsZNumber x) (n : ℕ) :
    Nat.floor (x * (3 / 2 : ℝ) ^ (n + 2)) =
      (3 * Nat.floor (x * (3 / 2 : ℝ) ^ (n + 1)) + 1) / 2 ∧
    (Nat.floor (x * (3 / 2 : ℝ) ^ (n + 1)) % 2 = 0 →
      Int.fract (x * (3 / 2 : ℝ) ^ (n + 2)) = (3 / 2 : ℝ) * Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) ∧
      Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) < 1 / 3) ∧
    (Nat.floor (x * (3 / 2 : ℝ) ^ (n + 1)) % 2 = 1 →
      Int.fract (x * (3 / 2 : ℝ) ^ (n + 2)) =
        (3 / 2 : ℝ) * Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) - 1 / 2 ∧
      1 / 3 ≤ Int.fract (x * (3 / 2 : ℝ) ^ (n + 1))) := by
  have hmul : (3 / 2 : ℝ) * (x * (3 / 2 : ℝ) ^ (n + 1)) = x * (3 / 2 : ℝ) ^ (n + 2) := by ring
  have hy : 0 ≤ x * (3 / 2 : ℝ) ^ (n + 1) := by
    have hx0 : 0 < x := hx.1
    positivity
  have h1 : Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) < 1 / 2 := hx.2 (n + 1) (by omega)
  have h2 : Int.fract ((3 / 2 : ℝ) * (x * (3 / 2 : ℝ) ^ (n + 1))) < 1 / 2 := by
    rw [hmul]
    exact hx.2 (n + 2) (by omega)
  have hs := floor_step hy h1 h2
  rw [hmul] at hs
  exact hs

private lemma floor_iterate {x : ℝ} (hx : IsZNumber x) (n : ℕ) :
    Nat.floor (x * (3 / 2 : ℝ) ^ (n + 1)) =
      (fun m => (3 * m + 1) / 2)^[n] (Nat.floor (x * (3 / 2 : ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact (z_step hx n).1

private lemma g0_pos {x : ℝ} (hx : IsZNumber x) :
    1 ≤ Nat.floor (x * (3 / 2 : ℝ)) := by
  by_contra hlt
  have h0 : Nat.floor (x * (3 / 2 : ℝ)) = 0 := by omega
  have hiter0 : ∀ n : ℕ, (fun m => (3 * m + 1) / 2)^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  have hlt1 : ∀ n : ℕ, x * (3 / 2 : ℝ) ^ (n + 1) < 1 := by
    intro n
    have hfl : Nat.floor (x * (3 / 2 : ℝ) ^ (n + 1)) = 0 := by
      rw [floor_iterate hx n, h0, hiter0 n]
    have hsum := natFloor_add_fract (by have := hx.1; positivity : 0 ≤ x * (3 / 2 : ℝ) ^ (n + 1))
    rw [hfl] at hsum
    have hfr := hx.2 (n + 1) (by omega)
    simp only [Nat.cast_zero, zero_add] at hsum
    linarith
  have hx0 : 0 < x := hx.1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / x)
  have hbern : 1 + ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (N + 1) := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) (N + 1)
    norm_num at hb
    push_cast
    linarith
  have hN' : 2 < x * (N : ℝ) := by
    have := (div_lt_iff₀ hx0).mp hN
    linarith
  have hge1 : 1 ≤ x * (3 / 2 : ℝ) ^ (N + 1) := by
    have hmul : x * (1 + ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) ≤ x * (3 / 2 : ℝ) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left hbern hx0.le
    push_cast at hmul
    nlinarith
  linarith [hlt1 N]

private lemma no_consec_odd {x : ℝ} (hx : IsZNumber x) (n : ℕ) :
    ¬ ((fun m => (3 * m + 1) / 2)^[n] (Nat.floor (x * (3 / 2 : ℝ))) % 2 = 1 ∧
       (fun m => (3 * m + 1) / 2)^[n + 1] (Nat.floor (x * (3 / 2 : ℝ))) % 2 = 1) := by
  rintro ⟨h1, h2⟩
  rw [← floor_iterate hx n] at h1
  rw [← floor_iterate hx (n + 1)] at h2
  have hs1 := (z_step hx n).2.2 h1
  have hs2 := (z_step hx (n + 1)).2.2 h2
  have hrn : Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) < 1 / 2 := hx.2 (n + 1) (by omega)
  linarith

private lemma mod_four_ne_three {x : ℝ} (hx : IsZNumber x) (n : ℕ) :
    (fun m => (3 * m + 1) / 2)^[n] (Nat.floor (x * (3 / 2 : ℝ))) % 4 ≠ 3 := by
  intro h3
  apply no_consec_odd hx n
  refine ⟨by omega, ?_⟩
  rw [Function.iterate_succ_apply']
  omega

private lemma no_alternating_five {x : ℝ} (hx : IsZNumber x) (n : ℕ) :
    ¬ ((fun m => (3 * m + 1) / 2)^[n] (Nat.floor (x * (3 / 2 : ℝ))) % 2 = 1 ∧
       (fun m => (3 * m + 1) / 2)^[n + 2] (Nat.floor (x * (3 / 2 : ℝ))) % 2 = 1 ∧
       (fun m => (3 * m + 1) / 2)^[n + 4] (Nat.floor (x * (3 / 2 : ℝ))) % 2 = 1) := by
  rintro ⟨h0, h2, h4⟩
  have h1 : (fun m => (3 * m + 1) / 2)^[n + 1] (Nat.floor (x * (3 / 2 : ℝ))) % 2 = 0 := by
    have hnc := no_consec_odd hx n
    omega
  have h3 : (fun m => (3 * m + 1) / 2)^[n + 3] (Nat.floor (x * (3 / 2 : ℝ))) % 2 = 0 := by
    have hnc := no_consec_odd hx (n + 2)
    rw [show n + 2 + 1 = n + 3 by omega] at hnc
    omega
  rw [← floor_iterate hx n] at h0
  rw [← floor_iterate hx (n + 1)] at h1
  rw [← floor_iterate hx (n + 2)] at h2
  rw [← floor_iterate hx (n + 3)] at h3
  rw [← floor_iterate hx (n + 4)] at h4
  have hs0 := (z_step hx n).2.2 h0
  have hs1 := (z_step hx (n + 1)).2.1 h1
  have hs2 := (z_step hx (n + 2)).2.2 h2
  have hs3 := (z_step hx (n + 3)).2.1 h3
  have hs4 := (z_step hx (n + 4)).2.2 h4
  have hrn : Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) < 1 / 2 := hx.2 (n + 1) (by omega)
  linarith

private lemma sum_five_le_two {x : ℝ} (hx : IsZNumber x) (n : ℕ) :
    (Finset.range 5).sum (fun k =>
      (fun m => (3 * m + 1) / 2)^[n + k] (Nat.floor (x * (3 / 2 : ℝ))) % 2) ≤ 2 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
  have hnc0 := no_consec_odd hx n
  have hnc1 := no_consec_odd hx (n + 1)
  have hnc2 := no_consec_odd hx (n + 2)
  have hnc3 := no_consec_odd hx (n + 3)
  have halt := no_alternating_five hx n
  rw [show n + 1 + 1 = n + 2 by omega] at hnc1
  rw [show n + 2 + 1 = n + 3 by omega] at hnc2
  rw [show n + 3 + 1 = n + 4 by omega] at hnc3
  omega

end

theorem main : H1 → H2 → type_of% @Mahler32.mahler_conjecture := by
  intro h1 h2 x hx
  exact h1 (Nat.floor (x * (3 / 2 : ℝ))) (g0_pos hx) (h2 _ (g0_pos hx))
    (mod_four_ne_three hx) (sum_five_le_two hx)

end OMA.R_Mahler32_mahler_conjecture_R2
