import OMAReductions.R_oeis_a362528_R1
import Mathlib

/-! Every representation `k = L(x) + y ^ 2` with `k ≤ 500` has `x < 15` (since `L(x) ≥ 1364` for
`x ≥ 15`) and `y < 23`. On this box the Lucas numbers are replaced by an explicit table, and the
kernel checks that no `k ≤ 500` is hit more than three times. -/

namespace OMA.P_oeis_a362528_R1_H1

open OMA.S_oeis_a362528

theorem lucas_big : ∀ n : ℕ, 1364 ≤ lucas (n + 15) ∧ 1364 ≤ lucas (n + 16) := by
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h : lucas (m + 1 + 16) = lucas (m + 16) + lucas (m + 15) := rfl
    omega

def tbl (x : ℕ) : ℕ :=
  [2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 199, 322, 521, 843].getD x 0

theorem lucas_eq_tbl : ∀ x < 15, lucas x = tbl x := by decide

theorem box_count : ∀ k : ℕ, k ≤ 500 →
    ((Finset.range 15 ×ˢ Finset.range 23).filter
      (fun xy : ℕ × ℕ => tbl xy.1 + xy.2 ^ 2 = k)).card ≤ 3 := by
  decide +kernel

end OMA.P_oeis_a362528_R1_H1

open OMA.S_oeis_a362528 OMA.P_oeis_a362528_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a362528_R1.H1 := by
  intro k hk
  have hset : {xy : ℕ × ℕ | lucas xy.1 + xy.2 ^ 2 = k} =
      ↑((Finset.range 15 ×ˢ Finset.range 23).filter
        (fun xy : ℕ × ℕ => tbl xy.1 + xy.2 ^ 2 = k)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · intro h
      have hx : x < 15 := by
        by_contra hx
        obtain ⟨n, rfl⟩ : ∃ n, x = n + 15 := ⟨x - 15, by omega⟩
        have := (lucas_big n).1
        omega
      have hy : y < 23 := by
        by_contra hy
        have : 23 * 23 ≤ y ^ 2 := by nlinarith
        omega
      exact ⟨⟨hx, hy⟩, by rw [← lucas_eq_tbl x hx]; exact h⟩
    · rintro ⟨⟨hx, -⟩, h⟩
      rw [lucas_eq_tbl x hx]
      exact h
  rw [hset, Set.ncard_coe_finset]
  exact box_count k hk
