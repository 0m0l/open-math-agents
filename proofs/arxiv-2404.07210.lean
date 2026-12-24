import OMAStatements.S_arxiv_2404_07210
import Mathlib

open Finset OMA.S_arxiv_2404_07210 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07210.main := by
  intro ι _ layer kept c v j d a b β hd ha hβ hβ1 hsub hcard hdom hsum
  have hLpos : 0 < layerBound a b d j := by
    unfold layerBound
    apply mul_pos
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · apply Real.rpow_pos_of_pos
      have : 1 ≤ max j 1 := le_max_right _ _
      exact_mod_cast (show 0 < max j 1 by omega)
  set L := layerBound a b d j with hL
  have hwpos : (0 : ℝ) < (v : ℝ) + 1 := by positivity
  set w : ℝ := (v : ℝ) + 1 with hw
  set O := layer \ kept with hOdef
  rcases O.eq_empty_or_nonempty with hO | hO
  · rw [hO, Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg hwpos.le _) hLpos.le
  obtain ⟨i0, hi0O, hi0max⟩ := O.exists_max_image (fun i => ‖c i‖) hO
  have ht0 : 0 ≤ ‖c i0‖ := norm_nonneg _
  have hi0 := Finset.mem_sdiff.mp hi0O
  have hkc : kept.card = v := by
    have hlt : kept.card < layer.card :=
      Finset.card_lt_card ⟨hsub, fun h => hi0.2 (h hi0.1)⟩
    omega
  have hkept : ∀ k ∈ kept, ‖c i0‖ ^ β ≤ ‖c k‖ ^ β :=
    fun k hk => Real.rpow_le_rpow ht0 (hdom i0 hi0O k hk) hβ.le
  have hA : w * ‖c i0‖ ^ β ≤ L ^ β := by
    have h1 : ∑ k ∈ kept, ‖c i0‖ ^ β ≤ ∑ k ∈ kept, ‖c k‖ ^ β := Finset.sum_le_sum hkept
    rw [Finset.sum_const, hkc, nsmul_eq_mul] at h1
    have h2 : ∑ k ∈ insert i0 kept, ‖c k‖ ^ β ≤ ∑ i ∈ layer, ‖c i‖ ^ β :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hi0.1 hsub)
        (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    rw [Finset.sum_insert hi0.2] at h2
    rw [hw]
    linarith
  have hB : ∑ i ∈ O, ‖c i‖ ≤ ‖c i0‖ ^ (1 - β) * L ^ β := by
    calc ∑ i ∈ O, ‖c i‖ ≤ ∑ i ∈ O, ‖c i0‖ ^ (1 - β) * ‖c i‖ ^ β := by
          apply Finset.sum_le_sum
          intro i hi
          have e : ‖c i‖ = ‖c i‖ ^ (1 - β) * ‖c i‖ ^ β := by
            rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 - β) + β ≠ 0)]
            norm_num
          have h3 : ‖c i‖ ^ (1 - β) ≤ ‖c i0‖ ^ (1 - β) :=
            Real.rpow_le_rpow (norm_nonneg _) (hi0max i hi) (by linarith)
          calc ‖c i‖ = ‖c i‖ ^ (1 - β) * ‖c i‖ ^ β := e
            _ ≤ ‖c i0‖ ^ (1 - β) * ‖c i‖ ^ β :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖c i0‖ ^ (1 - β) * ∑ i ∈ O, ‖c i‖ ^ β := by rw [Finset.mul_sum]
      _ ≤ ‖c i0‖ ^ (1 - β) * L ^ β := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0 _)
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)) hsum
  have htβ : ‖c i0‖ ^ β ≤ L ^ β / w := by
    rw [le_div_iff₀ hwpos]
    linarith
  have hexp : 0 ≤ (1 - β) / β := div_nonneg (by linarith) hβ.le
  have e1 : ‖c i0‖ ^ (1 - β) = (‖c i0‖ ^ β) ^ ((1 - β) / β) := by
    rw [← Real.rpow_mul ht0]
    congr 1
    field_simp
  have hC : ‖c i0‖ ^ (1 - β) ≤ L ^ (1 - β) / w ^ ((1 - β) / β) := by
    rw [e1]
    calc (‖c i0‖ ^ β) ^ ((1 - β) / β) ≤ (L ^ β / w) ^ ((1 - β) / β) :=
          Real.rpow_le_rpow (Real.rpow_nonneg ht0 _) htβ hexp
      _ = L ^ (1 - β) / w ^ ((1 - β) / β) := by
          rw [Real.div_rpow (Real.rpow_nonneg hLpos.le _) hwpos.le, ← Real.rpow_mul hLpos.le]
          congr 2
          field_simp
  have e2 : w ^ (1 - 1 / β) = (w ^ ((1 - β) / β))⁻¹ := by
    rw [← Real.rpow_neg hwpos.le]
    congr 1
    field_simp
    ring
  have hLL : L ^ (1 - β) * L ^ β = L := by
    rw [← Real.rpow_add hLpos]
    simp
  calc ∑ i ∈ O, ‖c i‖ ≤ ‖c i0‖ ^ (1 - β) * L ^ β := hB
    _ ≤ L ^ (1 - β) / w ^ ((1 - β) / β) * L ^ β :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hLpos.le _)
    _ = (w ^ ((1 - β) / β))⁻¹ * (L ^ (1 - β) * L ^ β) := by ring
    _ = w ^ (1 - 1 / β) * L := by rw [hLL, e2]
