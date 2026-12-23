import OMAReductions.R_oeis_a181901_R1_H2_R1
namespace OMA.S_oeis_a181901

def lts_P (j : ℕ) := [2, 2, 3, 5, 7, 11, 13, 17, 19, 23][j]!

def lts_T (i : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 i, (-1) ^ (i - j) * lts_P j

lemma lts_hT (i) (x : i ≤ 9) : s i = lts_T i :=
  Finset.sum_congr rfl fun j y =>
    have h := (by decide : ∀ j ≤ 9,
      Nat.count Nat.Prime (lts_P j) = j - 1 ∧ (lts_P j).Prime) j (by grind)
    Nat.nth_count h.2 ▸ h.1 ▸ rfl

lemma lts_e {n m} (_ : n ≤ 9) : Separates n m ↔
    ∀ k ≤ n, ∀ i < k, 0 < i → ¬2 * lts_T i ^ 2 ≡ 2 * lts_T k ^ 2 [ZMOD m] :=
  ⟨fun h k u i v w => lts_hT i (by omega) ▸ lts_hT k (by omega) ▸ h i k w v u,
    fun h i k w v u => lts_hT i (by omega) ▸ lts_hT k (by omega) ▸ h k u i v w⟩

lemma lts_key {S : Set ℕ} {c} (h : c ∈ S ∧ ∀ m < c, m ∉ S) : sInf S = c :=
  IsLeast.csInf_eq ⟨h.1, fun m x => not_lt.1 (h.2 m · x)⟩

end OMA.S_oeis_a181901

theorem OMA.solution : OMA.R_oeis_a181901_R1_H2_R1.H1 := by
  refine ⟨OMA.S_oeis_a181901.lts_key ?_, OMA.S_oeis_a181901.lts_key ?_,
    OMA.S_oeis_a181901.lts_key ?_⟩ <;>
  simp [OMA.S_oeis_a181901.lts_e] <;> decide
