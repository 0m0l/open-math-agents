import OMAStatements.S_mo_481641
import Mathlib

namespace OMA.P481641
open OMA.S_mo_481641

lemma sumsq {k : ℕ} (F G : Finset (Fin (k + 1))) (hFG : F ⊆ G) :
    (∑ i, (bary F i - bary G i) ^ 2) =
      (F.card : ℝ) * (1 / F.card - 1 / G.card) ^ 2 + ((G.card : ℝ) - F.card) * (1 / G.card) ^ 2 := by
  classical
  have hfz : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), i ∉ G → (bary F i - bary G i) ^ 2 = 0 := by
    intro i _ hi
    have hiF : i ∉ F := fun h => hi (hFG h)
    simp [bary, hi, hiF]
  rw [← Finset.sum_subset (Finset.subset_univ G) hfz, ← Finset.sum_sdiff hFG]
  have h1 : ∀ i ∈ G \ F, (bary F i - bary G i) ^ 2 = (1 / (G.card : ℝ)) ^ 2 := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    simp [bary, hi.1, hi.2]
  have h2 : ∀ i ∈ F, (bary F i - bary G i) ^ 2 = (1 / (F.card : ℝ) - 1 / G.card) ^ 2 := by
    intro i hi
    simp [bary, hi, hFG hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    Finset.card_sdiff_of_subset hFG, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (Finset.card_le_card hFG)]
  ring

lemma sumsq' {k : ℕ} (F G : Finset (Fin (k + 1))) (hFG : F ⊆ G) (hF : F.Nonempty) :
    (∑ i, (bary F i - bary G i) ^ 2) = 1 / (F.card : ℝ) - 1 / G.card := by
  rw [sumsq F G hFG]
  have ha : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hb : (0 : ℝ) < G.card := by exact_mod_cast (hF.mono hFG).card_pos
  field_simp
  ring

end OMA.P481641

theorem OMA.solution : type_of% @OMA.S_mo_481641.main := by
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have bounds : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ k + 1 →
      1 / Real.sqrt ((k : ℝ) * (k + 1)) ≤ Real.sqrt (1 / (a : ℝ) - 1 / b) ∧
        Real.sqrt (1 / (a : ℝ) - 1 / b) ≤ Real.sqrt ((k : ℝ) / (k + 1)) := by
    intro a b ha hab hb
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hb' : (b : ℝ) ≤ k + 1 := by exact_mod_cast hb
    have hak : (a : ℝ) ≤ k := by linarith
    have ha0 : (0 : ℝ) < a := by linarith
    have hb0 : (0 : ℝ) < b := by linarith
    have hba : (0 : ℝ) < b - a := by linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have he : 1 / (a : ℝ) - 1 / b = (b - a) / (a * b) := by
      rw [div_sub_div _ _ ha0.ne' hb0.ne']; ring
    rw [he]
    constructor
    · rw [← Real.sqrt_one, ← Real.sqrt_div' 1 (by positivity), Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (mul_pos ha0 hb0)]
      nlinarith [mul_le_mul hak hb' hb0.le hk0.le, mul_nonneg (by linarith : (0:ℝ) ≤ b - a - 1) (by positivity : (0:ℝ) ≤ k * (k + 1))]
    · apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 ha') (by positivity : (0:ℝ) ≤ b),
        mul_nonneg (sub_nonneg.2 ha') (by positivity : (0:ℝ) ≤ (k:ℝ) * b),
        mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 ha')]
  refine ⟨?_, ?_, ?_⟩
  · intro F G hF hFG
    unfold OMA.S_mo_481641.edgeLen
    rw [OMA.P481641.sumsq' F G hFG.subset hF]
    refine bounds _ _ hF.card_pos (Finset.card_lt_card hFG) ?_
    simpa using Finset.card_le_univ G
  · refine ⟨{0}, Finset.univ, by simp, ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      have := congrArg Finset.card h
      simp at this
      omega
    · unfold OMA.S_mo_481641.edgeLen
      rw [OMA.P481641.sumsq' _ _ (Finset.subset_univ _) (by simp)]
      congr 1
      simp
      field_simp
      ring
  · refine ⟨Finset.univ.erase 0, Finset.univ, ?_, Finset.erase_ssubset (Finset.mem_univ _), ?_⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp [Fin.ext_iff]
    · have hne : (Finset.univ.erase (0 : Fin (k + 1))).Nonempty := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      unfold OMA.S_mo_481641.edgeLen
      rw [OMA.P481641.sumsq' _ _ (Finset.erase_subset _ _) hne, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      rw [← Real.sqrt_one, ← Real.sqrt_div' 1 (by positivity), Real.sqrt_one]
      congr 1
      push_cast
      field_simp
      ring
