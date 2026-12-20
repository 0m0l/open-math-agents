import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H2 := by
  intro η₀ hη₀ S T₀ hED hcard
  constructor
  · intro x
    have hinj : Set.InjOn (fun e : S × S × S => e.2.1) (T₀.filter (fun e => e.1 = x)) := by
      rintro ⟨x₁, y₁, z₁⟩ he₁ ⟨x₂, y₂, z₂⟩ he₂ h
      simp only [mem_coe, mem_filter] at he₁ he₂
      dsimp at h
      rcases he₁ with ⟨he₁, rfl⟩
      rcases he₂ with ⟨he₂, rfl⟩
      subst h
      have hz : z₁ = z₂ := hED.inj₂ he₁ he₂
      subst hz
      rfl
    calc (T₀.filter (fun e => e.1 = x)).card
        ≤ (Finset.univ : Finset S).card := Finset.card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
      _ = S.card := Fintype.card_coe S
  · have hsum : (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ)) = (T₀.card : ℝ) := by
      have hnat : T₀.card = ∑ x : S, (T₀.filter (fun e => e.1 = x)).card :=
        Finset.card_eq_sum_card_fiberwise (s := T₀) (t := (Finset.univ : Finset S))
          (f := fun e : S × S × S => e.1) (fun _ _ => mem_univ _)
      exact_mod_cast hnat.symm
    have hcs : (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ)) ^ 2 ≤
        (S.card : ℝ) * ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
      simpa [Fintype.card_coe] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
          (f := fun x : S => ((T₀.filter (fun e => e.1 = x)).card : ℝ)))
    rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · have hS0' : (S.card : ℝ) = 0 := by exact_mod_cast hS0
      rw [hS0']
      norm_num
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · have hSpos' : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
      have hsq : (η₀ * (S.card : ℝ) ^ 2) ^ 2 ≤ (T₀.card : ℝ) ^ 2 := by
        have hnn : 0 ≤ η₀ * (S.card : ℝ) ^ 2 := by positivity
        gcongr
      rw [← hsum] at hsq
      have hmul : (S.card : ℝ) * (η₀ ^ 2 * (S.card : ℝ) ^ 3) ≤
          (S.card : ℝ) * ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
        calc (S.card : ℝ) * (η₀ ^ 2 * (S.card : ℝ) ^ 3)
            = (η₀ * (S.card : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ)) ^ 2 := hsq
          _ ≤ (S.card : ℝ) * ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := hcs
      exact le_of_mul_le_mul_left hmul hSpos'
