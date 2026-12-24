import OMAStatements.S_oeis_a105596
import Mathlib

-- Shortened from the merged proof (SulkBash); the argument is theirs. The oddness of `b n` is
-- the argument of the merged proof of oeis-a105595.

open OMA.S_oeis_a105596 Finset.HasAntidiagonal

theorem OMA.solution : type_of% @OMA.S_oeis_a105596.main := by
  have hb (n : ℕ) : ∃ u : ℤ, (b n : ℤ) = 2 * u + 1 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hs : ∀ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + 1), (j.choose k : ZMod 2) = 2 ^ j := fun j hj => by
      rw [← Finset.sum_subset (f := fun k => (j.choose k : ZMod 2))
        (Finset.range_subset_range.2 (Finset.mem_range.1 hj))
        fun x _ hx => by simp [Nat.choose_eq_zero_of_lt (by simpa using hx : j < x)],
        ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    have : ((b n : ℕ) : ZMod 2) = 1 := by
      simp only [b, T, Nat.cast_sum, ZMod.natCast_mod, Nat.cast_mul]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun j hj => by rw [← Finset.mul_sum, hs j hj],
        Finset.sum_eq_single 0 (fun j _ hj => by rw [h2, zero_pow hj, mul_zero]) (by simp)]
      simp
    obtain ⟨u, hu⟩ := ZMod.natCast_eq_one_iff_odd.mp this
    exact ⟨u, by rw [hu]; push_cast; ring⟩
  choose u hu using hb
  -- Reflecting `(i, j) ↦ (j, i)` on the antidiagonal multiplies the sign `(-1)^i` by `(-1)^m`.
  have key (m : ℕ) (f : ℕ → ℕ → ℤ) : ∑ p ∈ antidiagonal m, (-1) ^ p.1 * f p.1 p.2 =
      (-1) ^ m * ∑ p ∈ antidiagonal m, (-1) ^ p.1 * f p.2 p.1 := by
    rw [Finset.mul_sum, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := (Even.add_self p.1).neg_one_pow (α := ℤ)
    rw [← mem_antidiagonal.1 hp]
    simp only [Prod.fst_swap, Prod.snd_swap, pow_add] at this ⊢
    linear_combination (-(-1) ^ p.2 * f p.2 p.1) * this
  have hc (m : ℕ) : c m = ∑ p ∈ antidiagonal m, (-1) ^ p.1 * ((b p.1 : ℤ) * b p.2) := by
    simp only [c, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine fun n => ⟨?_, ?_⟩
  · have h1 := key (2 * n) fun _ j => u j
    have hS : ∑ p ∈ antidiagonal (2 * n), (-1 : ℤ) ^ p.1 = 1 := by
      simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, neg_one_geom_sum]
    rw [(even_two_mul n).neg_one_pow, one_mul] at h1
    simp only [hc, hu, show ∀ x y z : ℤ, x * ((2 * y + 1) * (2 * z + 1)) =
      4 * (x * (y * z)) + 2 * (x * z) + 2 * (x * y) + x from fun _ _ _ => by ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hS]
    omega
  · have h1 := key (2 * n + 1) fun i j => b i * b j
    rw [(odd_two_mul_add_one n).neg_one_pow] at h1
    have h2 : ∑ p ∈ antidiagonal (2 * n + 1), (-1 : ℤ) ^ p.1 * (b p.2 * b p.1) = c (2 * n + 1) := by
      rw [hc]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hc (2 * n + 1)]
