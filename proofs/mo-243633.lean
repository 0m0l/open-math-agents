import OMAStatements.S_mo_243633

open OMA.S_mo_243633

namespace OMA.P_mo_243633

lemma key (y : ℝ) (hy : 0 < y) :
    LB (deriv Real.log) (metric (deriv Real.log) 1 1) y = 4 / y ^ 2 := by
  have ha : deriv Real.log = fun y => y⁻¹ := by
    funext y; exact Real.deriv_log y
  have hm : metric (deriv Real.log) 1 1 = fun v : ℝ => (v⁻¹) ^ 2 := by
    funext v; simp [metric, ha]
  have h1 : ∀ u : ℝ, 0 < u → deriv (fun v : ℝ => (v⁻¹) ^ 2) u = -2 * u⁻¹ ^ 3 := by
    intro u hu
    have h : HasDerivAt (fun v : ℝ => (v⁻¹) ^ 2)
        (((2 : ℕ) : ℝ) * u⁻¹ ^ (2 - 1) * -(u ^ 2)⁻¹) u := (hasDerivAt_inv hu.ne').pow 2
    rw [h.deriv]
    have : u ≠ 0 := ne_of_gt hu
    push_cast
    field_simp <;> ring
  have hev : (fun u : ℝ => ((fun y : ℝ => y⁻¹) u)⁻¹ * deriv (fun v : ℝ => (v⁻¹) ^ 2) u)
      =ᶠ[nhds y] fun u : ℝ => -2 * u⁻¹ ^ 2 := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    simp only [inv_inv]
    rw [h1 u hu]
    have : u ≠ 0 := ne_of_gt hu
    field_simp
  have hd : HasDerivAt (fun u : ℝ => -2 * u⁻¹ ^ 2)
      (-2 * ((2 : ℕ) * y⁻¹ ^ (2 - 1) * -(y ^ 2)⁻¹)) y :=
    ((hasDerivAt_inv hy.ne').pow 2).const_mul (-2)
  unfold LB
  rw [hm, ha, hev.deriv_eq, hd.deriv]
  have : y ≠ 0 := ne_of_gt hy
  have e : (2 : ℕ) - 1 = 1 := rfl
  simp only [e, pow_one, Nat.cast_ofNat, inv_inv]
  field_simp <;> ring

end OMA.P_mo_243633

theorem OMA.solution : type_of% @OMA.S_mo_243633.main := by
  refine ⟨?_, ?_⟩
  · intro i j x
    have hc : metric (fun _ => (1 : ℝ)) i j = fun _ => metric (fun _ => (1 : ℝ)) i j 0 := by
      funext y
      rfl
    simp only [LB]
    rw [hc]
    simp
  · intro y hy
    refine ⟨OMA.P_mo_243633.key y hy, ?_⟩
    rw [OMA.P_mo_243633.key y hy]
    positivity
