import FormalConjectures.ErdosProblems.«365»

/-! Count distinct square classes of n(n+1) instead of pairs. A gap
within each class costs at most one logarithm in passing to all pairs. -/
namespace OMA.R_Erdos365_erdos_365_parts_ii_R3
open Filter Finset

def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → n < m → m ≤ 5*n → ∀ z : ℕ, n*(n+1)*m*(m+1) ≠ z^2

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ n ∈ S, 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n+1)) →
    (∀ n ∈ S, ∀ m ∈ S, n < m → ∀ z : ℕ, n*(n+1)*m*(m+1) ≠ z^2) →
    (S.card : ℝ) ≤ C * Real.log x ^ k

theorem main : H1 → H2 → type_of% @Erdos365.erdos_365.parts.ii := by
  classical
  rintro gap ⟨C, hp, k, h⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 / Real.log 2) * C, by positivity, k+1, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  let S := (Icc 1 x).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n+1))
  have hs (n : ℕ) : n ∈ S ↔ 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n+1) := by
    simp [S, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero, and_assoc]
  have he : {n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n+1)} = ↑S :=
    Set.ext fun n => (hs n).symm
  rw [he, Set.ncard_coe_finset]
  let T := range (Nat.log 2 x + 1)
  have hmap : (↑S : Set ℕ).MapsTo (Nat.log 2) ↑T := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((hs n).1 hn).2.1))
  have hcard (j : ℕ) : ((S.filter (fun n => Nat.log 2 n = j)).card : ℝ) ≤
      C * Real.log x ^ k := by
    apply hx
    · exact fun n hn => (hs n).1 (mem_filter.1 hn).1
    intro n hn m hm hnm
    obtain ⟨hn, hj⟩ := mem_filter.1 hn
    have hn0 := ((hs n).1 hn).1
    have hlow := Nat.pow_log_le_self 2 hn0.ne'
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    rw [pow_succ, (mem_filter.1 hm).2, ← hj] at hu
    exact gap n m hn0 hnm (by omega)
  have hxlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by exact_mod_cast hx2)
  have ht : (T.card : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
    have hlog := Real.natLog_le_logb x 2
    simp only [Real.logb, Nat.cast_ofNat] at hlog
    simp only [T, card_range, Nat.cast_add, Nat.cast_one]
    have hh := (le_div_iff₀ hl).mp hlog
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ T, C * Real.log x ^ k := sum_le_sum fun j _ => hcard j
    _ = (T.card : ℝ) * (C * Real.log x ^ k) := by simp
    _ ≤ ((2 / Real.log 2) * Real.log x) * (C * Real.log x ^ k) :=
      mul_le_mul_of_nonneg_right ht (mul_nonneg hp.le (pow_nonneg (hl.le.trans hxlog) _))
    _ = _ := by rw [pow_succ]; ring

end OMA.R_Erdos365_erdos_365_parts_ii_R3
