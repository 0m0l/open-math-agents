import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1

-- Credit: @Oceanswave
/-! Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2.H2.R1.H1`: splits any
`r : ℚ` as `q + ⌊r⌋` with `q ∈ [0, 1)` in lowest terms `a / c`, absorbs the integer shift into
`Complex.exp_int_mul_two_pi_mul_I`, bounds `y ^ N ≤ y ^ p` for `N ≥ p` on `(0, 1)`, and lifts
the explicit bound via `Ioo_mem_nhdsGT`. -/

open Complex Filter Asymptotics Topology

private lemma q1 (n : ℕ) (x : ℝ) (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n * (((x + (k : ℝ) : ℝ) : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * n * (x : ℂ)) := by
  have z0 :
      2 * Real.pi * Complex.I * n * (((x + (k : ℝ) : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * n * (x : ℂ) +
      (((n : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [z0, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h2 E hE r p
  let k : ℤ := ⌊r⌋
  let q : ℚ := r - (k : ℚ)
  have z12 : 0 ≤ q := sub_nonneg.mpr (Int.floor_le r)
  have z15 : q < 1 := by
    have z14 : r < (k : ℚ) + 1 := Int.lt_floor_add_one r
    linarith
  let a : ℕ := q.num.toNat
  let c : ℕ := q.den
  have z2 : 0 < c := q.pos
  have z1 : 0 ≤ q.num := Rat.num_nonneg.mpr z12
  have z0 : (a : ℤ) = q.num := Int.toNat_of_nonneg z1
  have z7 : a = q.num.natAbs := by
    have : (a : ℤ) = (q.num.natAbs : ℤ) := z0.trans (Int.natAbs_of_nonneg z1).symm
    exact_mod_cast this
  have z9 : Nat.Coprime a c := by
    rw [z7]
    exact q.reduced
  have z8 : a < c := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) < 1 := by
      rwa [Rat.num_div_den]
    have z3 : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr z2
    have z11 : (q.num : ℚ) < (q.den : ℚ) := (div_lt_one z3).mp h1
    have h3 : q.num < (c : ℤ) := by exact_mod_cast z11
    omega
  have z5 : (q : ℝ) = (a : ℝ) / (c : ℝ) := by
    rw [Rat.cast_def, ← z0]
    push_cast
    rfl
  have z6 : (r : ℝ) = (a : ℝ) / (c : ℝ) + (k : ℝ) := by
    have z13 : r = q + (k : ℚ) := by simp [q]
    rw [z13, Rat.cast_add, Rat.cast_intCast, z5]
  obtain ⟨N, hN⟩ := exists_nat_ge p
  obtain ⟨C, hC0, hC⟩ := h2 E a c z2 z8 z9 N
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun y hy => ?_⟩
  have z10 :
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose
        (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ) y =
      ∑' n : ℕ, (E.LFunction n : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
          (Real.exp (-(2 * Real.pi * n * y)) : ℂ)) := by
    rw [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose_spec,
      z6]
    refine tsum_congr fun n => ?_
    rw [q1]
  rw [z10, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le p)]
  have z4 : y ^ N ≤ y ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le hN
  exact (hC y hy.1 hy.2).trans (mul_le_mul_of_nonneg_left z4 hC0)
