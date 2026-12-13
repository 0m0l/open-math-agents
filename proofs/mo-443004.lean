import OMAStatements.S_mo_443004

open OMA.S_mo_443004
open scoped ContDiff

namespace OMA.P_mo_443004

noncomputable def h (p : Plane) : ℝ := Real.sin (p.1 ^ 2 * p.2)

lemma field (p : Plane) :
    hamiltonianField h p =
    (Real.cos (p.1 ^ 2 * p.2) * p.1 ^ 2,
      -(Real.cos (p.1 ^ 2 * p.2) * (2 * p.1 * p.2))) := by
  have hd : HasDerivAt (fun y : ℝ => p.1 ^ 2 * y) (p.1 ^ 2) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (p.1 ^ 2)
  have hd' : HasDerivAt (fun x : ℝ => x ^ 2 * p.2) (2 * p.1 * p.2) p.1 := by
    have hh := ((hasDerivAt_id p.1).pow 2).mul_const p.2
    norm_num [Pi.pow_apply, id] at hh
    exact hh
  simp only [hamiltonianField, h, hd.sin.deriv, hd'.sin.deriv]

end OMA.P_mo_443004

open OMA.P_mo_443004

theorem OMA.solution : type_of% @OMA.S_mo_443004.main := by
  refine ⟨h, ?_, ?_, ?_⟩
  · exact Real.contDiff_sin.comp ((contDiff_fst.pow 2).mul contDiff_snd)
  · intro p
    exact lt_of_le_of_lt (Real.abs_sin_le_one _) (by linarith [Real.pi_gt_d2])
  · rintro ⟨F, a, g⟩
    let p : Plane := (1, 0)
    let x : ℝ → ℝ := fun t => (F t p).1
    let y : ℝ → ℝ := fun t => (F t p).2
    have x0 : x 0 = 1 := by simp [x, p, a.identity]
    have y0 : y 0 = 0 := by simp [y, p, a.identity]
    have dx (t : ℝ) : HasDerivAt x (Real.cos (x t ^ 2 * y t) * x t ^ 2) t := by
      have hd := (g (F t p)).1
      rw [field] at hd
      have hc := hd.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
      simpa [Function.comp_def, ← a.add, sub_add_cancel, x, y] using hc
    have dy (t : ℝ) : HasDerivAt y (-(Real.cos (x t ^ 2 * y t) * (2 * x t * y t))) t := by
      have hd := (g (F t p)).2
      rw [field] at hd
      have hc := hd.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
      simpa [Function.comp_def, ← a.add, sub_add_cancel, x, y] using hc
    let z : ℝ → ℝ := fun t => x t ^ 2 * y t
    have dz (t : ℝ) : HasDerivAt z 0 t := by
      have hh := ((dx t).pow 2).mul (dy t)
      norm_num [Pi.pow_apply] at hh
      have he : 2 * x t * (Real.cos (x t ^ 2 * y t) * x t ^ 2) * y t +
        -(x t ^ 2 * (Real.cos (x t ^ 2 * y t) * (2 * x t * y t))) = 0 := by ring
      rwa [he] at hh
    have hz (t : ℝ) : z t = 0 := by
      calc
        z t = z 0 := is_const_of_deriv_eq_zero
          (fun s => (dz s).differentiableAt) (fun s => (dz s).deriv) t 0
        _ = 0 := by simp [z, x0, y0]
    have dx' (t : ℝ) : HasDerivAt x (x t ^ 2) t := by
      have ht := dx t
      change HasDerivAt x (Real.cos (z t) * x t ^ 2) t at ht
      simpa [hz] using ht
    have hm : Monotone x := monotone_of_deriv_nonneg
      (fun t => (dx' t).differentiableAt) (fun t => by rw [(dx' t).deriv]; positivity)
    have hn (t : ℝ) (ht : 0 ≤ t) : x t ≠ 0 := by
      have hh := hm ht
      rw [x0] at hh
      linarith
    let w : ℝ → ℝ := fun t => (x t)⁻¹ + t
    have dw (t : ℝ) (ht : 0 ≤ t) : HasDerivAt w 0 t := by
      have hh := ((dx' t).inv (hn t ht)).add (hasDerivAt_id t)
      convert hh using 1 <;> try rfl
      field_simp [hn t ht]
      <;> norm_num
    have wc : ContinuousOn w (Set.Icc 0 2) := fun t ht =>
      (dw t ht.1).continuousAt.continuousWithinAt
    have wd : DifferentiableOn ℝ w (Set.Ioo 0 2) := fun t ht =>
      (dw t ht.1.le).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope w (by norm_num : (0 : ℝ) < 2) wc wd
    rw [(dw c hc.1.le).deriv] at he
    have hwe : w 2 = w 0 := by linarith
    have hp : 0 < x 2 := by
      have hh := hm (by norm_num : (0 : ℝ) ≤ 2)
      rw [x0] at hh
      linarith
    have hi := inv_pos.mpr hp
    simp [w, x0] at hwe
    linarith
