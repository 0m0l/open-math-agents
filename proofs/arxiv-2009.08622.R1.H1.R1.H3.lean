import OMAReductions.R_arxiv_2009_08622_R1_H1_R1

-- Step arxiv-2009.08622.R1.H1.R1.H3: hypothesis H3 of reduction arxiv-2009.08622.R1.H1.R1
-- Credit: @chrisneeley

open Polynomial OMA.S_arxiv_2009_08622

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H3

lemma hnum (z : RatFunc ℚ) : algebraMap _ _ z.num = z * algebraMap _ _ z.denom :=
  (div_eq_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)).1 z.num_div_denom

lemma height_le (x : RatFunc ℚ) (N D : ℚ[X]) (hD : D ≠ 0)
    (hx : x = algebraMap _ _ N / algebraMap _ _ D) :
    max x.num.natDegree x.denom.natDegree ≤ max N.natDegree D.natDegree := by
  refine max_le_max ?_ (natDegree_le_of_dvd ((RatFunc.denom_dvd hD).2 ⟨N, hx⟩) hD)
  rcases eq_or_ne N 0 with rfl | hN
  · simp [hx]
  exact natDegree_le_of_dvd ((RatFunc.num_dvd hN).2 ⟨D, hD, hx⟩) hN

lemma eqn {P : Model} {x y : RatFunc ℚ} (h : (genericCurve P).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap _ _ (P.1.map (Int.castRingHom ℚ)) * x +
      algebraMap _ _ (P.2.map (Int.castRingHom ℚ)) := by
  simpa [genericCurve, WeierstrassCurve.Affine.equation_iff] using h.1

end OMA.P_arxiv_2009_08622_R1_H1_R1_H3

open Classical in
theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1.H3 := by
  open WeierstrassCurve.Affine OMA.P_arxiv_2009_08622_R1_H1_R1_H3 in
  intro P _ q
  obtain ⟨q, rfl⟩ := neg_surjective q
  cases q with
  | zero => exact ⟨0, fun p => by simp [← Point.zero_def]; omega⟩
  | some x₀ y₀ h₀ =>
    let A := P.1.map (Int.castRingHom ℚ)
    let B := P.2.map (Int.castRingHom ℚ)
    refine ⟨max x₀.num.natDegree x₀.denom.natDegree + y₀.num.natDegree + y₀.denom.natDegree +
      A.natDegree + B.natDegree + (Point.some _ _ h₀ + Point.some _ _ h₀).rec (motive := fun _ => ℕ)
        0 (fun x _ _ => max x.num.natDegree x.denom.natDegree) +
      max x₀.num.natDegree x₀.denom.natDegree, fun p => ?_⟩
    rw [sub_neg_eq_add]
    cases p with
    | zero => exact le_add_left (le_add_left le_rfl)
    | some x y h =>
      rcases eq_or_ne x x₀ with rfl | hx
      · rcases Y_eq_of_X_eq h.1 h₀.1 rfl with rfl | hy
        · exact le_add_left (le_add_right (le_add_left le_rfl))
        · rw [Point.add_of_Y_eq rfl hy]
          exact Nat.zero_le _
      rw [Point.add_of_X_ne hx]
      dsimp only
      have hW : (y * algebraMap _ _ x.denom ^ 2) ^ 2 =
          algebraMap _ _ (x.num ^ 3 * x.denom + A * x.num * x.denom ^ 3 + B * x.denom ^ 4) := by
        simp only [map_add, map_mul, map_pow, hnum]
        linear_combination algebraMap _ (RatFunc ℚ) x.denom ^ 4 * eqn h
      obtain ⟨w, hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := ℚ[X])
        two_pos (hW ▸ isIntegral_algebraMap)
      have := (natDegree_pow w 2).symm.trans_le ((congrArg natDegree (RatFunc.algebraMap_injective ℚ
        ((map_pow _ w 2).trans (hw ▸ hW)))).trans_le (by compute_degree))
      have hD : (x.num * x₀.denom - x₀.num * x.denom) ^ 2 * y₀.denom ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 fun h => hx
          (((RatFunc.num_mul_eq_mul_denom_iff x₀.denom_ne_zero).1 h).trans x₀.num_div_denom)))
          y₀.denom_ne_zero
      refine (height_le _ (y₀.denom * (x.num ^ 2 * x₀.num * x₀.denom +
        x.num * x₀.num ^ 2 * x.denom + A * x.num * x.denom * x₀.denom ^ 2 +
        A * x₀.num * x₀.denom * x.denom ^ 2 + 2 * B * x.denom ^ 2 * x₀.denom ^ 2) -
        2 * w * y₀.num * x₀.denom ^ 2) _ hD ?_).trans (max_le ?_ ?_)
      · rw [eq_div_iff (RatFunc.algebraMap_ne_zero hD), slope_of_X_ne hx]
        simp only [addX, genericCurve, map_add, map_sub, map_mul, map_pow, map_ofNat, hnum, hw]
        linear_combination algebraMap _ (RatFunc ℚ) x.denom ^ 2 *
          algebraMap _ (RatFunc ℚ) x₀.denom ^ 2 * algebraMap _ (RatFunc ℚ) y₀.denom *
          (((y - y₀) / (x - x₀) * (x - x₀) + y - y₀) * div_mul_cancel₀ (y - y₀) (sub_ne_zero.2 hx) +
            eqn h + eqn h₀)
      all_goals (compute_degree; omega)
