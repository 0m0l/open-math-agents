import FormalConjectures.ErdosProblems.«393»
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Erdős 393: splitting bounded-width factorizations at `2^n`

Credit: @bigdegenenergy
-/

namespace OMA.R_Erdos393_erdos_393_R3

open Filter
open scoped Nat BigOperators

private theorem minimum_attained (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ Erdos393.f n ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + Erdos393.f n),
      a ∈ s ∧ a + Erdos393.f n ∈ s ∧ (∏ i ∈ s, i) = n ! := by
  have hpos : 0 < Erdos393.f n := Erdos393.one_le_f n hn
  unfold Erdos393.f at hpos ⊢
  exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)

/-- At any fixed width bound, eventually no factorization has minimum at most `2^n`. -/
def H1 : Prop :=
  ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (m a : ℕ) (s : Finset ℕ),
      1 ≤ m → m ≤ B → a ≤ 2 ^ n → s ⊆ Finset.Icc a (a + m) →
      a ∈ s → a + m ∈ s → (∏ i ∈ s, i) ≠ n !

/-- The complementary open range: the minimum factor exceeds `2^n`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (m a : ℕ) (s : Finset ℕ),
      1 ≤ m → m ≤ B → 2 ^ n < a → s ⊆ Finset.Icc a (a + m) →
      a ∈ s → a + m ∈ s → (∏ i ∈ s, i) ≠ n !

theorem main : H1 → H2 → type_of% @Erdos393.erdos_393 := by
  intro h1 h2
  refine tendsto_atTop.2 fun B ↦ ?_
  filter_upwards [h1 B, h2 B, eventually_ge_atTop (2 : ℕ)] with n hsmall hlarge hn
  by_contra h
  have hm : Erdos393.f n ≤ B := le_of_lt (lt_of_not_ge h)
  obtain ⟨hpos, a, s, hsub, ha, hend, hprod⟩ := minimum_attained n hn
  rcases le_or_gt a (2 ^ n) with hle | hgt
  · exact hsmall _ a s hpos hm hle hsub ha hend hprod
  · exact hlarge _ a s hpos hm hgt hsub ha hend hprod

/-- A bounded interval has at most `B+1` distinct factors, and factorial growth
beats a fixed exponential envelope for their product in the small-minimum range. -/
theorem h1_proved : H1 := by
  intro B
  have hev : ∀ᶠ n : ℕ in atTop,
      (B + 1) ^ (B + 1) * (2 ^ (B + 1)) ^ n < n ! := by
    simpa only [Nat.sub_zero] using
      Nat.eventually_mul_pow_lt_factorial_sub ((B + 1) ^ (B + 1)) (2 ^ (B + 1)) 0
  filter_upwards [hev] with n hn
  intro m a s _ hm ha hsub _ _
  have hcard : s.card ≤ B + 1 := by
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  have hbase : 2 ^ n + B ≤ (B + 1) * 2 ^ n := by
    have hb := Nat.mul_le_mul_left B (show 1 ≤ (2 : ℕ) ^ n by omega)
    rw [Nat.add_mul, one_mul]
    omega
  apply ne_of_lt
  calc
    (∏ i ∈ s, i) ≤ (2 ^ n + B) ^ s.card := by
      apply Finset.prod_le_pow_card
      intro i hi
      have hi' := (Finset.mem_Icc.mp (hsub hi)).2
      omega
    _ ≤ (2 ^ n + B) ^ (B + 1) := Nat.pow_le_pow_right (by omega) hcard
    _ ≤ ((B + 1) * 2 ^ n) ^ (B + 1) := Nat.pow_le_pow_left hbase _
    _ = (B + 1) ^ (B + 1) * (2 ^ (B + 1)) ^ n := by
      simp only [mul_pow, ← pow_mul, Nat.mul_comm n (B + 1)]
    _ < n ! := hn

end OMA.R_Erdos393_erdos_393_R3
