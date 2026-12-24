import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H1_R1
import Mathlib

/-! Chebyshev-type density bound from `x# ≤ 4 ^ x`: with `Y = 2 ^ (4c)`, the primes `≤ x` above `Y`
number `m` with `Y ^ m ≤ x# ≤ 4 ^ x`, so `4cm ≤ 2x`; the primes `≤ Y` number at most `Y + 1`.
Hence `c · π(x) ≤ c (Y + 1) + x / 2 ≤ x` once `x ≥ 2c(Y + 1)`. -/

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H1_R1.H2 := by
  intro c
  refine ⟨2 * (c * (2 ^ (4 * c) + 1)), fun x hx => ?_⟩
  set Y : ℕ := 2 ^ (4 * c) with hY
  set P : Finset ℕ := (Finset.range (x + 1)).filter Nat.Prime with hP
  set S : Finset ℕ := P.filter (fun p => p ≤ Y) with hS
  set L : Finset ℕ := P.filter (fun p => ¬ p ≤ Y) with hL
  have hsplit : S.card + L.card = P.card := Finset.card_filter_add_card_filter_not _
  have hScard : S.card ≤ Y + 1 := by
    have hsub : S ⊆ Finset.range (Y + 1) := by
      intro p hp
      rw [hS, Finset.mem_filter] at hp
      rw [Finset.mem_range]
      omega
    have := Finset.card_le_card hsub
    rwa [Finset.card_range] at this
  have hprod : Y ^ L.card ≤ 4 ^ x := by
    have h1 : Y ^ L.card ≤ ∏ p ∈ L, p := by
      apply Finset.pow_card_le_prod
      intro p hp
      rw [hL, Finset.mem_filter] at hp
      show Y ≤ p
      omega
    have h2 : ∏ p ∈ L, p ≤ ∏ p ∈ P, p := by
      apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      intro p hp _
      rw [hP, Finset.mem_filter] at hp
      exact hp.2.one_lt.le
    have h3 : ∏ p ∈ P, p ≤ 4 ^ x := by
      have := primorial_le_four_pow x
      unfold primorial at this
      exact this
    exact h1.trans (h2.trans h3)
  have hexp : 4 * c * L.card ≤ 2 * x := by
    have h4 : (4 : ℕ) ^ x = 2 ^ (2 * x) := by
      rw [pow_mul]
      norm_num
    rw [hY, ← pow_mul, h4] at hprod
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hprod
  have hassoc : 4 * c * L.card = 4 * (c * L.card) := by ring
  have hmulS : c * S.card ≤ c * (Y + 1) := Nat.mul_le_mul_left _ hScard
  have hgoal : c * P.card = c * S.card + c * L.card := by
    rw [← hsplit]
    ring
  rw [hgoal]
  omega
