import OMAStatements.S_mo_420260

open OMA.S_mo_420260 Set Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420260.main) := fun claim => by
  let f (x : ℝ) := x ^ 3 - 3 * x
  let bump (e : ℝ) (p : Plane) := -(e * min |p.1 + 1| 1)
  have hp1 : StrictPeak f (-1) := ⟨1, by norm_num, fun x hx hr => by
    have h2 : 0 < (x + 1) ^ 2 := sq_pos_of_ne_zero (by simpa using abs_pos.mp hx)
    have := (abs_lt.mp hr).2; dsimp [f]; nlinarith [mul_pos h2 (show 0 < 2 - x by linarith)]⟩
  have hp2 : StrictPeak (fun t => -f t) 1 := ⟨1, by norm_num, fun x hx hr => by
    have h2 : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hx)
    have := (abs_lt.mp hr).1; dsimp [f]; nlinarith [mul_pos h2 (show 0 < x + 2 by linarith)]⟩
  have hsmall : ∀ d > 0, ∃ η > 0, ∀ e : ℝ, 0 < |e| → |e| < η → ∀ p, |bump e p| < d := fun d hd =>
    ⟨d, hd, fun e _ he p => by
      have nn : 0 ≤ min |p.1 + 1| 1 := le_min (abs_nonneg _) (by norm_num)
      simpa [bump, abs_mul, abs_of_nonneg nn] using
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg e)).trans_lt (by simpa using he))⟩
  obtain ⟨η, hη, all⟩ := claim f (-1) 1 bump (by dsimp [f]; fun_prop) hp1 hp2
    (fun _ => by dsimp [bump]; fun_prop) hsmall (1 / 2) (by norm_num)
  let e := η / 2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨⟨x, y⟩, hd, hs⟩ := all e (abs_pos.mpr he.ne') (by rw [abs_of_pos he]; dsimp [e]; linarith)
  have hx : |x + 1| < 1 / 2 := by simpa [Real.dist_eq] using (le_max_left (dist x (-1)) (dist y 1)).trans_lt hd
  let F (t : ℝ) := Perturbed f bump e (t, y)
  have dz : HasDerivAt F 0 x := by
    simpa [F, Function.comp_def] using (hs.1.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).hasDerivAt
  have small : ∀ᶠ t in 𝓝 x, |t + 1| < 1 :=
    (show Continuous fun t : ℝ => |t + 1| by fun_prop).continuousAt.eventually_lt continuousAt_const (by linarith)
  have dfx : HasDerivAt f (3 * (x - 1) * (x + 1)) x := by
    rw [show 3 * (x - 1) * (x + 1) = 3 * x ^ 2 - 3 by ring]
    simpa [f, Pi.sub_def] using (hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul 3)
  have base := dfx.add_const (f y)
  have line := ((hasDerivAt_id x).add_const 1).const_mul e
  have xx := (abs_lt.mp hx).2
  by_cases side : 0 ≤ x + 1
  · have edge : HasDerivWithinAt F (3 * (x - 1) * (x + 1) - e) (Ici x) x :=
      (show HasDerivAt (fun t => f t + f y - e * (t + 1)) _ x by
        simpa [Pi.sub_def] using base.sub line).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (by filter_upwards [small.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (htx : x ≤ t)
            change f t + f y + -(e * min |t + 1| 1) = _
            rw [min_eq_left ht.le, abs_of_nonneg (by linarith)]; ring) self_mem_Ici
    have d := (dz.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
      (edge.derivWithin (uniqueDiffWithinAt_Ici x))
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x - 1 ≤ 0 by linarith) side]
  · have edge : HasDerivWithinAt F (3 * (x - 1) * (x + 1) + e) (Iic x) x :=
      (show HasDerivAt (fun t => f t + f y + e * (t + 1)) _ x by
        simpa [Pi.add_def] using base.add line).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (by filter_upwards [small.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (htx : t ≤ x)
            change f t + f y + -(e * min |t + 1| 1) = _
            rw [min_eq_left ht.le, abs_of_nonpos (by linarith)]; ring) self_mem_Iic
    have d := (dz.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
      (edge.derivWithin (uniqueDiffWithinAt_Iic x))
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x - 1 ≤ 0 by linarith) (le_of_not_ge side)]
