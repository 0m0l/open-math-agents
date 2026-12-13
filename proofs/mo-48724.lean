import OMAStatements.S_mo_48724

open Set Real Filter OMA.S_mo_48724

namespace OMA.Mo48724Counterexample

noncomputable def forcing (y x : ℝ) : ℝ :=
  π ^ 2 * (min |y| (sin (π * x)) - y)

theorem forcing_lipschitz :
    ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × ℝ => forcing p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  have linear (c : ℝ) :
      LipschitzWith ⟨|c|, abs_nonneg c⟩ (fun x : ℝ => c * x) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      change |c * x - c * y| ≤ |c| * |x - y|
      rw [← mul_sub, abs_mul]
  have hfst : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) := LipschitzWith.prod_fst
  have hsnd : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) := LipschitzWith.prod_snd
  have habs : LipschitzWith 1 (fun p : ℝ × ℝ => |p.1|) := by
    refine LipschitzWith.mk_one fun p q => ?_
    rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (le_max_left _ _)
  have hsin := Real.lipschitzWith_sin.comp ((linear π).comp hsnd)
  exact ⟨_, ((linear (π ^ 2)).comp ((habs.min hsin).sub hfst)).lipschitzOnWith⟩

theorem sin_nonneg_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ sin (π * x) :=
  Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg pi_pos.le hx.1, by simpa using mul_le_mul_of_nonneg_left hx.2 pi_pos.le⟩

theorem zero_solution : IsSolution forcing 0 0 (fun _ => 0) := by
  refine ⟨rfl, rfl, fun _ => 0, ?_⟩
  intro x hx
  have hf : forcing 0 x = 0 := by
    simp [forcing, min_eq_left (sin_nonneg_unit hx)]
  rw [hf]
  exact ⟨(hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt,
    (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt⟩

theorem unique_zero (z : ℝ → ℝ) (hz : IsSolution forcing 0 0 z) :
    EqOn z (fun _ => 0) (Icc (0 : ℝ) 1) := by
  obtain ⟨hz0, hz1, v, hv⟩ := hz
  let w (x : ℝ) := v x * sin (π * x) - z x * (π * cos (π * x))
  have hderiv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt w (π ^ 2 * min |z x| (sin (π * x)) * sin (π * x))
        (Icc 0 1) x := by
    obtain ⟨hzx, hvx⟩ := hv x hx
    have hs : HasDerivWithinAt (fun t : ℝ => sin (π * t)) (cos (π * x) * π) (Icc 0 1) x :=
      ((Real.hasDerivAt_sin (π * x)).comp x (hasDerivAt_const_mul π)).hasDerivWithinAt
    have hc : HasDerivWithinAt (fun t : ℝ => π * cos (π * t))
        (π * (-sin (π * x) * π)) (Icc 0 1) x :=
      (((Real.hasDerivAt_cos (π * x)).comp x (hasDerivAt_const_mul π)).const_mul π).hasDerivWithinAt
    apply ((hvx.mul hs).sub (hzx.mul hc)).congr_deriv
    simp only [forcing]
    ring
  have hmono : MonotoneOn w (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x hx => (hderiv x hx).continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).mono interior_subset) ?_
    intro x hx
    have hs := sin_nonneg_unit (interior_subset hx)
    exact mul_nonneg (mul_nonneg (sq_nonneg π) (le_min (abs_nonneg _) hs)) hs
  have hw0 : w 0 = 0 := by simp [w, hz0]
  have hw1 : w 1 = 0 := by simp [w, hz1, Real.sin_pi]
  have hw (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : w x = 0 := by
    have hl := hmono (by simp : (0 : ℝ) ∈ Icc 0 1) hx hx.1
    have hr := hmono hx (by simp : (1 : ℝ) ∈ Icc 0 1) hx.2
    exact le_antisymm (hw1 ▸ hr) (hw0 ▸ hl)
  intro x hx
  change z x = 0
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · exact hx0 ▸ hz0
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · exact hx1.symm ▸ hz1
  have hnhds := Icc_mem_nhds hx0 hx1
  have hwconst : HasDerivAt w 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset hnhds hw)
  have hd := ((hderiv x hx).hasDerivAt hnhds).unique hwconst
  have hs : 0 < sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx0)
      (by simpa using mul_lt_mul_of_pos_left hx1 pi_pos)
  have hm : min |z x| (sin (π * x)) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hs.ne')).resolve_left
      (pow_ne_zero _ pi_ne_zero)
  by_contra hz'
  exact (lt_min (abs_pos.mpr hz') hs).ne' hm

noncomputable def angle (n : ℕ) : ℝ := π / (n + 1 : ℝ)

noncomputable def deficit (n : ℕ) : ℝ :=
  angle n ^ 2 - 4 * sin (angle n / 2) ^ 2

noncomputable def amplitude (n : ℕ) : ℝ := angle n ^ 2 / deficit n

noncomputable def grid (n i : ℕ) : ℝ := amplitude n * sin (angle n * (i : ℝ))

theorem deficit_pos (n : ℕ) : 0 < deficit n := by
  have hh : 0 < angle n / 2 := div_pos (div_pos pi_pos (by positivity)) (by norm_num)
  have hangle : angle n ≤ π :=
    div_le_self pi_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hs : 0 ≤ sin (angle n / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi hh (by linarith [pi_pos])).le
  have hsq := (sq_lt_sq₀ hs hh.le).2 (Real.sin_lt hh)
  unfold deficit
  linarith

theorem one_le_amplitude (n : ℕ) : 1 ≤ amplitude n := by
  apply (le_div_iff₀ (deficit_pos n)).2
  unfold deficit
  linarith [sq_nonneg (sin (angle n / 2))]

theorem discrete_grid (n : ℕ) : IsDiscreteSolution forcing 0 0 n (grid n) := by
  refine ⟨by simp [grid], ?_, ?_⟩
  · have hd : (n : ℝ) + 1 ≠ 0 := by positivity
    have ha : angle n * ((n : ℝ) + 1) = π := div_mul_cancel₀ π hd
    simp [grid, Nat.cast_add, ha]
  intro i hi hin
  have harg : π * ((i : ℝ) / (n + 1 : ℝ)) = angle n * (i : ℝ) := by
    unfold angle
    ring
  have hplus : angle n * ((i + 1 : ℕ) : ℝ) = angle n * (i : ℝ) + angle n := by
    push_cast
    ring
  have hminus : angle n * ((i - 1 : ℕ) : ℝ) = angle n * (i : ℝ) - angle n := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    ring
  have hix : (i : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hin
  have hs : 0 ≤ sin (angle n * (i : ℝ)) := by
    rw [← harg]
    exact sin_nonneg_unit ⟨by positivity, (div_le_one (by positivity)).2 hix.le⟩
  have hmin : sin (angle n * (i : ℝ)) ≤ |amplitude n * sin (angle n * (i : ℝ))| := by
    have ha := one_le_amplitude n
    rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans ha) hs)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hs
  have hamplitude : amplitude n * deficit n = angle n ^ 2 :=
    div_mul_cancel₀ _ (deficit_pos n).ne'
  have hcos : cos (angle n) = 1 - 2 * sin (angle n / 2) ^ 2 := by
    conv_lhs => rw [show angle n = 2 * (angle n / 2) by ring]
    exact Real.cos_two_mul_eq_one_sub _
  have hrec : amplitude n * (2 * cos (angle n) - 2) =
      angle n ^ 2 * (1 - amplitude n) := by
    rw [hcos]
    unfold deficit at hamplitude
    linear_combination hamplitude
  simp only [grid, forcing, harg, min_eq_right hmin, hplus, hminus, Real.sin_add, Real.sin_sub]
  calc
    _ = (amplitude n * (2 * cos (angle n) - 2)) * sin (angle n * (i : ℝ)) := by ring
    _ = _ := by rw [hrec, angle]; ring

theorem midpoint_error (k : ℕ) :
    1 ≤ maxError (fun _ => 0) (2 * k + 1) (grid (2 * k + 1)) := by
  let n := 2 * k + 1
  let i := k + 1
  change 1 ≤ maxError (fun _ => 0) n (grid n)
  have hcast : (n : ℝ) + 1 = 2 * (i : ℝ) := by
    dsimp [n, i]
    push_cast
    ring
  have hphase : angle n * (i : ℝ) = π / 2 := by
    unfold angle
    rw [hcast]
    have hi : (i : ℝ) ≠ 0 := by dsimp [i]; positivity
    field_simp
  have hterm : |(fun _ : ℝ => (0 : ℝ)) ((i : ℝ) / (n + 1 : ℝ)) - grid n i| =
      amplitude n := by
    simp [grid, hphase, abs_of_nonneg (zero_le_one.trans (one_le_amplitude n))]
  have hmem : i ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by dsimp [i, n]; omega)
  exact (one_le_amplitude n).trans (Finset.le_sup'_of_le _ hmem hterm.ge)

end OMA.Mo48724Counterexample

open OMA.Mo48724Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48724.main) := by
  intro h
  have ht := h forcing forcing_lipschitz 0 0 (fun _ => 0) zero_solution unique_zero
    grid discrete_grid
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht 1 zero_lt_one)
  have hlt := hN (2 * N + 1) (by omega)
  have hge := midpoint_error N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans hge)] at hlt
  exact (not_lt_of_ge hge) hlt
