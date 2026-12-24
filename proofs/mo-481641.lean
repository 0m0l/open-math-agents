import OMAStatements.S_mo_481641
import Mathlib

open OMA.S_mo_481641

private lemma formula {k : ℕ} (F G : Finset (Fin (k+1))) (h : F.Nonempty) (s : F ⊆ G) : edgeLen F G = Real.sqrt (((G.card : ℝ) - F.card) / (F.card * G.card)) := by
  have a : (0:ℝ) < F.card := by exact_mod_cast h.card_pos
  have b : (0:ℝ) < G.card := by exact_mod_cast (h.mono s).card_pos
  unfold edgeLen
  congr 1
  calc
    _ = ∑ i : Fin (k+1), ((if i ∈ F then (1/(F.card:ℝ))^2 - 2 / (F.card * (G.card:ℝ)) else 0) + (if i ∈ G then (1/(G.card:ℝ))^2 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ F
      · simp [bary, hi, s hi]; field_simp; ring
      · by_cases hj : i ∈ G <;> simp [bary, hi, hj]
    _ = _ := by simp [Finset.sum_add_distrib]; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_mo_481641.main := by
  intro k hk
  have K : (1:ℝ) ≤ k := by exact_mod_cast hk
  have low : 1 / Real.sqrt ((k:ℝ)*(k+1)) = Real.sqrt (1/((k:ℝ)*(k+1))) := by rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
  rw [low]
  constructor
  · intro F G h s
    rw [formula F G h s.le]
    have a : (1:ℝ) ≤ F.card := by exact_mod_cast h.card_pos
    have d : (F.card:ℝ)+1 ≤ G.card := by exact_mod_cast Finset.card_lt_card s
    have b : (G.card:ℝ) ≤ k+1 := by exact_mod_cast (show G.card ≤ k+1 by simpa using Finset.card_le_univ G)
    have ak : (0:ℝ) < k := by linarith
    have af : (0:ℝ) < F.card := by linarith
    have ag : (0:ℝ) < G.card := by linarith
    constructor <;> apply Real.sqrt_le_sqrt <;> apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    · calc
        _ ≤ (k:ℝ)*(k+1) := by simp only [one_mul]; apply mul_le_mul (by linarith) b (by positivity) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (G.card:ℝ)-F.card-1 by linarith) (show 0 ≤ (k:ℝ)*(k+1) by positivity)]
    · nlinarith [mul_nonneg (show 0 ≤ (F.card:ℝ)-1 by linarith) (show 0 ≤ (k:ℝ)*G.card by positivity), mul_nonneg (show 0 ≤ (F.card:ℝ)-1 by linarith) (show 0 ≤ (k:ℝ)+1 by positivity)]
  · let U : Finset (Fin (k+1)) := Finset.univ
    have cu : U.card = k+1 := by simp [U]
    have mem : (0 : Fin (k+1)) ∈ U := Finset.mem_univ _
    let T := U.erase 0
    have ct : T.card = k := by simp [T, Finset.card_erase_of_mem mem, cu]
    constructor
    · refine ⟨{0}, U, by simp, ?_, ?_⟩
      · apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨by simp [U], fun e => ?_⟩
        have eq := congrArg Finset.card e
        simp [cu] at eq
        omega
      · rw [formula _ _ (by simp) (by simp [U]), cu]; simp
    · have ht : T.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨T, U, ht, Finset.erase_ssubset mem, ?_⟩
      rw [formula _ _ ht (Finset.erase_subset ..), ct, cu]; simp
