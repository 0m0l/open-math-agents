import OMAStatements.S_arxiv_2412_03929

open OMA.S_arxiv_2412_03929
open Real

private noncomputable def ff (z : ℝ) : ℝ := 2 / cosh z ^ 2 - 2 / 3
private noncomputable def gg (z : ℝ) : ℝ := -4 * sinh z / cosh z ^ 3
private noncomputable def hh (z : ℝ) : ℝ :=
  -4 / cosh z ^ 2 + 12 * sinh z ^ 2 / cosh z ^ 4
private noncomputable def jj (z : ℝ) : ℝ :=
  32 * sinh z / cosh z ^ 3 - 48 * sinh z ^ 3 / cosh z ^ 5

private theorem dff (z : ℝ) : HasDerivAt ff (gg z) z := by
  have nz := ne_of_gt (cosh_pos z)
  have h := ((hasDerivAt_const z (2 : ℝ)).div ((hasDerivAt_cosh z).pow 2)
    (pow_ne_zero 2 nz)).sub_const (2 / 3)
  unfold ff gg
  refine h.congr_deriv ?_
  norm_num [Pi.pow_apply]
  field_simp [nz]
  ring

private theorem dgg (z : ℝ) : HasDerivAt gg (hh z) z := by
  have nz := ne_of_gt (cosh_pos z)
  have h := ((hasDerivAt_sinh z).const_mul (-4)).div
    ((hasDerivAt_cosh z).pow 3) (pow_ne_zero 3 nz)
  unfold gg hh
  refine h.congr_deriv ?_
  norm_num [Pi.pow_apply]
  field_simp [nz]
  ring

private theorem dhh (z : ℝ) : HasDerivAt hh (jj z) z := by
  have nz := ne_of_gt (cosh_pos z)
  have h1 := (hasDerivAt_const z (-4 : ℝ)).div
    ((hasDerivAt_cosh z).pow 2) (pow_ne_zero 2 nz)
  have h2 := (((hasDerivAt_sinh z).pow 2).const_mul 12).div
    ((hasDerivAt_cosh z).pow 4) (pow_ne_zero 4 nz)
  unfold hh jj
  refine (h1.add h2).congr_deriv ?_
  norm_num [Pi.pow_apply]
  field_simp [nz]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_03929.main) := by
  intro H
  have he := H 4 0 (by norm_num) 1 0
  have hs : sqrt (4 : ℝ) = 2 := by norm_num
  have hx : (fun y : ℝ => u 4 0 y 0) = ff := by
    funext y
    simp [u, ff, hs, div_pow]
    ring
  have ht : (fun s : ℝ => u 4 0 1 s) = (fun s : ℝ => ff (1 - 4 * s)) := by
    funext s
    simp [u, ff, hs, div_pow]
    ring
  have harg : HasDerivAt (fun s : ℝ => 1 - 4 * s) (-4) 0 := by
    have h : HasDerivAt (fun s : ℝ => 4 * s) (4 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul 4
    simpa using h.const_sub 1
  have htime : deriv (fun s : ℝ => ff (1 - 4 * s)) 0 = gg 1 * (-4) := by
    have hd := (dff (1 - 4 * (0 : ℝ))).comp 0 harg
    simpa [Function.comp_def] using hd.deriv
  have hfg : deriv ff = gg := funext fun z => (dff z).deriv
  have hgh : deriv gg = hh := funext fun z => (dgg z).deriv
  have hhj : deriv hh = jj := funext fun z => (dhh z).deriv
  have hthird : iteratedDeriv 3 ff = jj := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hfg, hgh, hhj]
  change deriv (fun s : ℝ => u 4 0 1 s) 0 =
    -6 * (fun y : ℝ => u 4 0 y 0) 1 * deriv (fun y : ℝ => u 4 0 y 0) 1 -
      iteratedDeriv 3 (fun y : ℝ => u 4 0 y 0) 1 at he
  rw [hx, ht, htime, hfg, hthird] at he
  have nz := ne_of_gt (cosh_pos (1 : ℝ))
  have hp : 0 < sinh (1 : ℝ) := sinh_pos_iff.mpr (by norm_num)
  have hident := cosh_sq_sub_sinh_sq (1 : ℝ)
  have hr : -6 * ff 1 * gg 1 - jj 1 = 0 := by
    unfold ff gg jj
    field_simp [nz]
    ring_nf
    nlinarith [congrArg (fun q : ℝ => q * sinh 1) hident]
  rw [hr] at he
  have hne : gg 1 ≠ 0 := by
    unfold gg
    exact div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hp)) (pow_ne_zero 3 nz)
  exact (mul_ne_zero hne (by norm_num)) he
