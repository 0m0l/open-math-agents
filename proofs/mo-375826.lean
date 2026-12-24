import OMAStatements.S_mo_375826
import Mathlib

open OMA.S_mo_375826

theorem OMA.solution : type_of% @OMA.S_mo_375826.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Card, sum, and multiplicities of abVarHT d
    intro d
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [abVarHT]; ring
    · simp [abVarHT]
    · simp [abVarHT, Multiset.count_replicate]
    · simp [abVarHT, Multiset.count_replicate]
    · intro w h0 h1
      simp [abVarHT, Multiset.count_replicate, h0.symm, h1.symm]
  · -- 2. Regularity iff d <= 1, weak regularity iff d <= 2, fails iff d > 2
    intro d
    refine ⟨⟨fun h ↦ by simpa [abVarHT, Multiset.count_replicate] using h 0, fun hd w ↦ ?_⟩,
            ⟨fun h ↦ by simpa [abVarHT, Multiset.count_replicate] using h 0, fun hd w ↦ ?_⟩,
            ⟨fun ⟨w, hw⟩ ↦ ?_, fun hd ↦ ⟨0, by simpa [abVarHT, Multiset.count_replicate] using hd⟩⟩⟩
    · by_cases h0 : w = 0
      · subst h0; simpa [abVarHT, Multiset.count_replicate] using hd
      · by_cases h1 : w = 1
        · subst h1; simpa [abVarHT, Multiset.count_replicate] using hd
        · simp [abVarHT, Multiset.count_replicate, Ne.symm h0, Ne.symm h1]
    · by_cases h0 : w = 0
      · subst h0; simpa [abVarHT, Multiset.count_replicate] using hd
      · by_cases h1 : w = 1
        · subst h1; simpa [abVarHT, Multiset.count_replicate] using hd
        · simp [abVarHT, Multiset.count_replicate, Ne.symm h0, Ne.symm h1]
    · by_cases h0 : w = 0
      · subst h0; simpa [abVarHT, Multiset.count_replicate] using hw
      · by_cases h1 : w = 1
        · subst h1; simpa [abVarHT, Multiset.count_replicate] using hw
        · simp [abVarHT, Multiset.count_replicate, Ne.symm h0, Ne.symm h1] at hw
  · -- 3. Regular weight sum vs abelian variety weight sum
    intro d hd
    have hsum : ∑ k ∈ Finset.range (2 * d), k = d * (2 * d - 1) := by
      have h := Finset.sum_range_id (2 * d)
      rw [show 2 * d * (2 * d - 1) / 2 = d * (2 * d - 1) by
        rw [Nat.mul_assoc, Nat.mul_div_right _ (by norm_num : 0 < 2)]] at h
      exact h
    exact ⟨hsum, lt_mul_of_one_lt_right (by omega) (by omega)⟩
  · -- 4. Sym^k weights 0..k are pairwise distinct
    intro k
    exact ⟨fun i j h ↦ Fin.ext h, by simp⟩
