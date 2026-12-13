import OMAStatements.S_mo_106392

/-!
Sum triangle indicators for the expectation, then compare each summand for the
Markov bound. Requiring a fixed clique forces all its triples to be triangles,
as suggested by Anthony Quas on MathOverflow and developed in Yufei Zhao's
MIT 18.226 lecture notes, Example 8.2.4.
-/

open Finset
open OMA.S_mo_106392

theorem OMA.solution : type_of% @OMA.S_mo_106392.main := by
  classical
  intro n p _ _ w hw law
  let triples := (univ : Finset (Fin n)).powersetCard 3
  let mean : ℝ := (n.choose 3 : ℝ) * p ^ 3
  have expected : (∑ g : Config n, w g * triangles g) = mean := by
    have indicator (g : Config n) : (triangles g : ℝ) =
        ∑ t ∈ triples, if t.powersetCard 2 ⊆ g then 1 else 0 := by
      simp [triangles, triples]
    simp_rw [indicator, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ triples, p ^ 3 := by
        refine sum_congr rfl (fun t ht => ?_)
        simpa [prob, card_powersetCard, (mem_powersetCard.mp ht).2, Nat.choose]
          using law (t.powersetCard 2) (powersetCard_mono (subset_univ t))
      _ = mean := by simp [mean, triples, nsmul_eq_mul]
  refine ⟨expected, ?_, ?_⟩
  · intro hpos
    change 0 < mean at hpos
    let cutoff := (3 / 2 : ℝ) * mean
    change prob w (fun g => cutoff < triangles g) ≤ 2 / 3
    have bound : cutoff * prob w (fun g => cutoff < triangles g) ≤ mean := by
      rw [prob, mul_sum]
      refine (sum_le_sum ?_).trans_eq expected
      intro g _
      split_ifs with hg
      · simpa [mul_comm] using mul_le_mul_of_nonneg_right hg.le (hw g)
      · simpa using mul_nonneg (hw g) (Nat.cast_nonneg (triangles g))
    by_contra! h
    dsimp [cutoff] at bound h
    nlinarith [mul_pos hpos (sub_pos.mpr h)]
  · intro s hs
    rw [← card_powersetCard, ← law _ (powersetCard_mono (subset_univ s))]
    unfold prob
    apply sum_le_sum
    intro g _
    by_cases hg : s.powersetCard 2 ⊆ g
    · have hcount : s.card.choose 3 ≤ triangles g := by
        rw [triangles, ← card_powersetCard]
        exact card_le_card fun t ht => mem_filter.mpr
          ⟨powersetCard_mono (subset_univ s) ht,
            (powersetCard_mono (mem_powersetCard.mp ht).1).trans hg⟩
      have hevent := hs.trans_le (by exact_mod_cast hcount : (s.card.choose 3 : ℝ) ≤ triangles g)
      simp [hg, hevent]
    · simp only [if_neg hg]
      split_ifs
      · exact hw g
      · exact le_rfl
