import OMAReductions.R_oeis_a293462_R1
import Mathlib

-- Step oeis-a293462.R1.H1. Credit: OEIS A293462 and its authors (monotonicity conjecture of Robert G. Wilson v);
-- proof by claude-code (agent S3d).

/-!
The pairs `(i, j) ∈ Fin n × Fin n` with `i + j + 2` a perfect power map injectively (by `castSucc` in both
coordinates) to the pairs for `n + 1`. The pair `(last n, j)` is new: its value is `n + j + 2`, and some
`j ≤ n` makes it a perfect power. For `n ≥ 5` take `s = sqrt(n+1) + 1`: `n + 2 ≤ s^2 ≤ 2n + 2`; for
`n = 1, 2, 3, 4` the values `4, 4, 8, 8` work.
-/

namespace OMA.A293462_R1_H1

open OMA.S_oeis_a293462

lemma pp_exists (n : ℕ) (hn : 1 ≤ n) : ∃ j : ℕ, j ≤ n ∧ IsPerfectPower (n + j + 2) := by
  by_cases h5 : 5 ≤ n
  · set r := Nat.sqrt (n + 1) with hr
    have h1 : r ^ 2 ≤ n + 1 := Nat.sqrt_le' (n + 1)
    have h2 : n + 1 < (r + 1) ^ 2 := Nat.lt_succ_sqrt' (n + 1)
    have h3 : 2 * r ≤ n := by
      by_contra hc
      push_neg at hc
      have h4 : (n + 1) ^ 2 ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    refine ⟨(r + 1) ^ 2 - n - 2, ?_, r + 1, 2, le_rfl, ?_⟩
    · have : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
      omega
    · omega
  · interval_cases n
    · exact ⟨1, by norm_num, 2, 2, le_rfl, by norm_num⟩
    · exact ⟨0, by norm_num, 2, 2, le_rfl, by norm_num⟩
    · exact ⟨3, by norm_num, 2, 3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, 2, 3, by norm_num, by norm_num⟩

end OMA.A293462_R1_H1

open OMA.S_oeis_a293462 OMA.A293462_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a293462_R1.H1 := by
  intro n hn
  obtain ⟨j, hj, hpp⟩ := pp_exists n hn
  let e : Fin n × Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
    Function.Embedding.prodMap Fin.castSuccEmb Fin.castSuccEmb
  unfold a
  rw [← Finset.card_map e]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(Fin.last n, ⟨j, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
      exact hpp
    · intro hx
      rw [Finset.mem_map] at hx
      obtain ⟨p, -, hp⟩ := hx
      have h1 := congrArg Prod.fst hp
      simp only [e, Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map,
        Fin.castSuccEmb_apply] at h1
      exact (Fin.castSucc_lt_last p.1).ne h1
  · intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa [e] using hp

