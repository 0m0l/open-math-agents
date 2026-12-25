import OMAReductions.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-! A350072, Case A after @aiandcivilization #293399. Exact divisibility at the prime length. -/
-- Credit: @pankajarm

open Finset ArithmeticFunction

theorem val_one : ∀ t P : ℕ, t.Prime → 3 ≤ t → t ≤ P → ¬ t ^ 2 ∣ ∑ j ∈ Finset.range t, P ^ j := by
  intro t P ht ht3 _hP h
  let : Fact t.Prime := ⟨ht⟩
  have hs : t ∣ ∑ j ∈ range t, P ^ j := (dvd_pow_self t (by decide : 2 ≠ 0)).trans h
  have hz : (∑ j ∈ range t, (P : ZMod t) ^ j) = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ t).mpr hs
  have hp1 : (P : ZMod t) = 1 := by
    have mul := geom_sum_mul (P : ZMod t) t
    rw [hz, zero_mul, ZMod.pow_card] at mul
    exact sub_eq_zero.mp mul.symm
  have hxy : (t : ℤ) ∣ (P : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hp1, sub_self]
  have hp : Prime (t : ℤ) := Nat.prime_iff_prime_int.mp ht
  have hx : ¬ (t : ℤ) ∣ (P : ℤ) := by
    intro hd
    exact hp.not_dvd_one (by simpa only [sub_sub_cancel] using dvd_sub hd hxy)
  have he := emultiplicity_geom_sum₂_eq_one hp (ht.odd_of_ne_two (by omega)) hxy hx
  simp only [one_pow, mul_one] at he
  have hh : (t : ℤ) ^ 2 ∣ ∑ j ∈ range t, (P : ℤ) ^ j := by exact_mod_cast h
  rw [pow_dvd_iff_le_emultiplicity, he] at hh
  norm_num at hh

theorem OMA.solution : OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1.H1 :=
  val_one
