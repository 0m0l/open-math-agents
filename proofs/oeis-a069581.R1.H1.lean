import OMAReductions.R_oeis_a069581_R1
import Mathlib

-- Step oeis-a069581.R1.H1. Credit: OEIS A069581; proof by claude-code (agent S2).

/-!
Each step of the odd greedy algorithm at a positive remainder `q` subtracts `1/x` with `x` odd
and `1/x ≤ q`. Writing the `j`-th remainder as `N/D` with `D` odd, the new remainder is
`(N x - D)/(D x)`, so `N - m - j` stays even. At the first zero `N = 0`, hence `m ≡ k (mod 2)`.
-/

namespace OMA.P_oeis_a069581_R1_H1

open OMA.S_oeis_a069581

theorem step_spec (q : ℚ) (hq : 0 < q) :
    ∃ x : ℕ, Odd x ∧ (1 : ℚ) / x ≤ q ∧ oddGreedyStep q = q - 1 / x := by
  have hne : {d : ℕ | Odd d ∧ (1 : ℚ) / (d : ℚ) ≤ q}.Nonempty := by
    refine ⟨2 * ⌈1 / q⌉₊ + 1, ⟨⌈1 / q⌉₊, rfl⟩, ?_⟩
    have hc : 1 / q ≤ (⌈1 / q⌉₊ : ℚ) := Nat.le_ceil _
    have hpos : (0 : ℚ) < ((2 * ⌈1 / q⌉₊ + 1 : ℕ) : ℚ) := by positivity
    rw [div_le_iff₀ hpos]
    have h1 : 1 ≤ q * (⌈1 / q⌉₊ : ℚ) := by
      have := mul_le_mul_of_nonneg_left hc hq.le
      rwa [mul_one_div_cancel hq.ne'] at this
    push_cast
    nlinarith
  have hmem := Nat.sInf_mem hne
  refine ⟨sInf {d : ℕ | Odd d ∧ (1 : ℚ) / (d : ℚ) ≤ q}, hmem.1, hmem.2, ?_⟩
  unfold oddGreedyStep
  rw [if_neg (not_le.2 hq)]

theorem invariant (m n : ℕ) (hn : Odd n) (hn0 : 0 < n) :
    ∀ j : ℕ, (∀ i : ℕ, i < j → Nat.iterate oddGreedyStep i ((m : ℚ) / (n : ℚ)) ≠ 0) →
      ∃ N : ℤ, ∃ D : ℕ, Odd D ∧
        Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ)) = (N : ℚ) / (D : ℚ) ∧
        0 ≤ Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ)) ∧
        Even (N - m - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨m, n, hn, by simp, by simp; positivity, ⟨0, by ring⟩⟩
  | succ j ih =>
    intro hlt
    obtain ⟨N, D, hD, hq, hq0, hev⟩ := ih (fun i hi => hlt i (by omega))
    have hne : Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ)) ≠ 0 := hlt j (by omega)
    have hpos : 0 < Nat.iterate oddGreedyStep j ((m : ℚ) / (n : ℚ)) :=
      lt_of_le_of_ne hq0 (Ne.symm hne)
    obtain ⟨x, hx, hxle, hstep⟩ := step_spec _ hpos
    have hD0 : (D : ℚ) ≠ 0 := by
      have : 0 < D := hD.pos
      positivity
    have hx0 : (x : ℚ) ≠ 0 := by
      have : 0 < x := hx.pos
      positivity
    refine ⟨N * x - D, D * x, hD.mul hx, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hstep, hq]
      push_cast
      field_simp
    · rw [Function.iterate_succ_apply', hstep]
      linarith
    · obtain ⟨c, hc⟩ := hev
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hD
      refine ⟨c * (2 * a + 1) + ((m : ℤ) + j) * a - b - 1, ?_⟩
      have hN : N = c + c + m + j := by linarith
      rw [hN, ha, hb]
      push_cast
      ring

end OMA.P_oeis_a069581_R1_H1

open OMA.P_oeis_a069581_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a069581_R1.H1 := by
  intro m n k hn hm hmn hk hlt
  obtain ⟨N, D, hD, hq, _, hev⟩ := invariant m n hn hn.pos k hlt
  have hD0 : (D : ℚ) ≠ 0 := by
    have : 0 < D := hD.pos
    positivity
  have hN : N = 0 := by
    rw [hk] at hq
    have : (N : ℚ) = 0 := by
      have h := hq.symm
      rwa [div_eq_zero_iff, or_iff_left hD0] at h
    exact_mod_cast this
  rw [hN] at hev
  obtain ⟨r, hr⟩ := hev
  simp only [Nat.odd_iff]
  omega

