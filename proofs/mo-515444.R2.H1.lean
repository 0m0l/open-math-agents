import OMAReductions.R_mo_515444_R2

open Polynomial

-- Credit to @bigdegenenergy for the reduction to the size-five case.
namespace OMA.ShiftedPascalFive

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  fun i j => ((i.val + 1).choose j.val : ℤ)

set_option maxHeartbeats 2000000 in
private theorem charpoly_A : A.charpoly =
    X ^ 5 - C 15 * X ^ 4 + C 65 * X ^ 3 - C 90 * X ^ 2 + C 31 * X - 1 := by
  rw [Matrix.charpoly]
  have hm : Matrix.charmatrix A =
      !![X - 1, -1, 0, 0, 0;
         -1, X - 2, -1, 0, 0;
         -1, -3, X - 3, -1, 0;
         -1, -4, -6, X - 4, -1;
         -1, -5, -10, -10, X - 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.charmatrix_apply, Matrix.diagonal_apply, Nat.choose,
        Polynomial.C_ofNat]
  rw [hm]
  simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.submatrix_apply]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.succ, Fin.castSucc, Fin.castPred, Fin.pred,
    Fin.castAdd, Fin.castLE, Matrix.cons_val_zero', Matrix.cons_val_succ']
  ring

private noncomputable def f : (ZMod 2)[X] := X ^ 5 + X ^ 4 + X ^ 3 + X + 1

private theorem charpoly_mod_two : A.charpoly.map (Int.castRingHom (ZMod 2)) = f := by
  rw [charpoly_A]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  have c15 : (Int.castRingHom (ZMod 2)) 15 = 1 := by decide
  have c65 : (Int.castRingHom (ZMod 2)) 65 = 1 := by decide
  have c90 : (Int.castRingHom (ZMod 2)) 90 = 0 := by decide
  have c31 : (Int.castRingHom (ZMod 2)) 31 = 1 := by decide
  have hn (p : (ZMod 2)[X]) : -p = p := CharTwo.neg_eq p
  simp [c15, c65, c90, c31, f, sub_eq_add_neg, hn]

private theorem binary (a : ZMod 2) : a = 0 ∨ a = 1 := by
  exact (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a

private theorem f_eval_ne_zero (a : ZMod 2) : f.eval a ≠ 0 := by
  rcases binary a with rfl | rfl <;> simp only [f, eval_add, eval_pow, eval_X, eval_one] <;>
    decide

private theorem no_small_factor (g : (ZMod 2)[X]) (hm : g.Monic)
    (hpos : 0 < g.natDegree) (hle : g.natDegree ≤ 2) (hdvd : g ∣ f) : False := by
  have hroot (a : ZMod 2) : g.eval a ≠ 0 :=
    fun he => f_eval_ne_zero a (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd he)
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with h1 | h2
  · have he : g = X + C (g.coeff 0) := hm.eq_X_add_C h1
    have hr := hroot (-(g.coeff 0))
    rw [he] at hr
    apply hr
    simp only [eval_add, eval_X, eval_C, coeff_add, coeff_X_zero, coeff_C_zero,
      zero_add, neg_add_cancel]
  · have hlead : g.coeff 2 = 1 := by simpa only [h2] using hm.coeff_natDegree
    have he : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
      conv_lhs => rw [g.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
      simp [Finset.sum_range_succ, hlead, add_comm, add_left_comm]
    have hc0 : g.coeff 0 = 1 := by
      rcases binary (g.coeff 0) with h0 | h0
      · have hr := hroot 0
        rw [he, h0] at hr
        simp at hr
      · exact h0
    have hc1 : g.coeff 1 = 1 := by
      rcases binary (g.coeff 1) with h0 | h0
      · have hr := hroot 1
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [he, hc0, h0] at hr
        simp [h11] at hr
      · exact h0
    have hg : g = X ^ 2 + X + 1 := by rw [he, hc0, hc1]; simp
    have hf : f = g * X ^ 3 + (X + 1) := by rw [hg, f]; ring
    have hrem : g ∣ X + 1 := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q - X ^ 3, ?_⟩
      rw [mul_sub, ← hq, hf]
      ring
    have hn : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
      intro hh
      have hh' := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) hh
      simp [coeff_one] at hh'
    have hdeg := natDegree_le_of_dvd hrem hn
    rw [h2] at hdeg
    have hx : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    omega

private theorem irreducible_f : Irreducible f := by
  have hm : f.Monic := by
    rw [← charpoly_mod_two]
    exact A.charpoly_monic.map _
  have hd : f.natDegree = 5 := by
    rw [← charpoly_mod_two, A.charpoly_monic.natDegree_map]
    simp
  have hne : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hd
    omega
  rw [hm.irreducible_iff_lt_natDegree_lt hne]
  intro g hgm hg hdiv
  apply no_small_factor g hgm _ _ hdiv
  · exact (Finset.mem_Ioc.mp hg).1
  · have h := (Finset.mem_Ioc.mp hg).2
    omega

end OMA.ShiftedPascalFive

open OMA.ShiftedPascalFive in
theorem OMA.solution : OMA.R_mo_515444_R2.H1 := by
  change Irreducible (OMA.S_mo_515444.shiftedPascal 5).charpoly
  have hm : A.map (Int.castRingHom ℚ) = OMA.S_mo_515444.shiftedPascal 5 := by
    ext i j
    simp [A, OMA.S_mo_515444.shiftedPascal]
  rw [← hm, Matrix.charpoly_map]
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    A.charpoly_monic.isPrimitive).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 2)) A.charpoly A.charpoly_monic
  rw [charpoly_mod_two]
  exact irreducible_f
