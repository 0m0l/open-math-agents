import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1_H2_R1

-- Credit: @SulkBash

lemma Erdos101Peel4.step {t d s Y X : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (h : d + t = s) (hY : Y < X)
    (hm : t - κ * Y ≤ (s : ℝ) - κ * X) : κ ≤ d := by
  have : (Y : ℝ) + 1 ≤ X := by exact_mod_cast hY
  subst h; push_cast at hm; nlinarith

open Finset EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1.H1 := by
  intro c hc A A0 A1 A2 A3 h0 h1 h2 h3 R hR hcard
  let p : Fin 4 → ℝ² × ℝ² × ℝ² × ℝ² → ℝ² := ![Prod.fst, (·.2.1), (·.2.2.1), (·.2.2.2)]
  have hk : 0 ≤ c / 8 * #A := by positivity
  obtain ⟨R', hR', hm⟩ := exists_max_image R.powerset
    (fun S => (#S : ℝ) - c / 8 * #A * ↑(∑ i, #(S.image (p i)))) ⟨R, mem_powerset_self R⟩
  have k i : ∀ a ∈ R'.image (p i), c / 8 * #A ≤ (#(R'.filter (p i · = a)) : ℝ) := fun a ha =>
    Erdos101Peel4.step hk (card_filter_add_card_filter_not _)
      (sum_lt_sum (fun j _ => card_le_card (image_subset_image (filter_subset (¬p i · = a) R')))
        ⟨i, mem_univ _, card_lt_card ⟨image_subset_image (filter_subset _ _), fun h => by
          obtain ⟨r, hr, e⟩ := mem_image.1 (h ha); exact (mem_filter.1 hr).2 e⟩⟩)
      (hm _ (mem_powerset.2 ((filter_subset _ _).trans (mem_powerset.1 hR'))))
  have hs : (↑(∑ i, #(R.image (p i))) : ℝ) ≤ 4 * #A := by
    exact_mod_cast (sum_le_card_nsmul univ _ _ fun i _ => card_le_card (image_subset_iff.2
      fun r hr => by obtain ⟨a, b, d, e⟩ := hR r hr; fin_cases i; exacts [h0 a, h1 b, h2 d, h3 e])).trans_eq (by simp)
  have := hm R (mem_powerset_self R)
  refine ⟨R', mem_powerset.1 hR', ?_, k 0, k 1, k 2, k 3⟩
  nlinarith [mul_le_mul_of_nonneg_left hs hk, mul_nonneg hk (Nat.cast_nonneg (α := ℝ) (∑ i, #(R'.image (p i))))]
