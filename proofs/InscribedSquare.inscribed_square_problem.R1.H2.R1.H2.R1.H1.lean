import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1_H2_R1

/-!
# Proof of `InscribedSquare.inscribed_square_problem.R1.H2.R1.H2.R1.H1`

Lattice rounding for planar squares: given a set `S ⊆ ℝ²` and `ρ > 0` such that for every `ε > 0`
there is an axis-arbitrary square of side length at least `ρ` whose four vertices lie within `ε`
of `S`, we choose `K = ⌈2 / ρ⌉₊` and, for each `N : ℕ`, mesh `h = 1 / (m + 1)` with
`m = max (4 * N + 3) ⌈2 / ρ⌉₊` so that `4 * h ≤ 1 / (N + 1)` and `h ≤ ρ / 2`. Rounding the base
vertex `a` and side vector `b` of an `h`-approximate square coordinatewise to the nearest `h`-grid
points (`⌊x / h + 1 / 2⌋`) introduces Euclidean error at most `(√2 / 2) * h ≤ h` on each of `a`,
`b`, and the rotated side vector `!₂[-b 1, b 0]`. By the triangle inequality, the resulting grid
square has side length at least `ρ - h ≥ ρ / 2 ≥ 1 / (K + 1)` and all four vertices within `4 * h`
of `S`.

Attribution: reduction `InscribedSquare.inscribed_square_problem.R1.H2.R1.H2.R1` (PR #282531 by
`@zxcipo753`).
-/

open scoped EuclideanGeometry

namespace InscribedSquareR1H2R1H2R1H1

private lemma coord_round_sq {x h : ℝ} (hh : 0 < h) :
    (((⌊x / h + 1 / 2⌋ : ℤ) : ℝ) * h - x) ^ 2 ≤ (h / 2) ^ 2 := by
  have hlo : ((⌊x / h + 1 / 2⌋ : ℤ) : ℝ) ≤ x / h + 1 / 2 := Int.floor_le _
  have hhi : x / h + 1 / 2 < ((⌊x / h + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiv : x / h * h = x := div_mul_cancel₀ x hh.ne'
  have h1 : ((⌊x / h + 1 / 2⌋ : ℤ) : ℝ) * h - x ≤ h / 2 := by
    have := mul_le_mul_of_nonneg_right hlo hh.le
    linarith
  have h2 : -(h / 2) ≤ ((⌊x / h + 1 / 2⌋ : ℤ) : ℝ) * h - x := by
    have := mul_le_mul_of_nonneg_right hhi.le hh.le
    linarith
  nlinarith

private lemma grid_round_dist (p : ℝ²) {h : ℝ} (hh : 0 < h) :
    dist (!₂[(((⌊p 0 / h + 1 / 2⌋ : ℤ) : ℝ) * h),
             (((⌊p 1 / h + 1 / 2⌋ : ℤ) : ℝ) * h)] : ℝ²) p ≤ h := by
  have h0 := coord_round_sq (x := p 0) hh
  have h1 := coord_round_sq (x := p 1) hh
  have hsq : dist (!₂[(((⌊p 0 / h + 1 / 2⌋ : ℤ) : ℝ) * h),
                      (((⌊p 1 / h + 1 / 2⌋ : ℤ) : ℝ) * h)] : ℝ²) p ^ 2 ≤ h ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    nlinarith
  exact le_of_not_gt fun hlt => by
    nlinarith [dist_nonneg (x := (!₂[(((⌊p 0 / h + 1 / 2⌋ : ℤ) : ℝ) * h),
      (((⌊p 1 / h + 1 / 2⌋ : ℤ) : ℝ) * h)] : ℝ²)) (y := p)]

private lemma dist_add_le {x₁ x₂ y₁ y₂ : ℝ²} :
    dist (x₁ + y₁) (x₂ + y₂) ≤ dist x₁ x₂ + dist y₁ y₂ := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_add_comm]
  exact norm_add_le (x₁ - x₂) (y₁ - y₂)

private lemma rot_grid_dist (b : ℝ²) (u v : ℤ) (h : ℝ) :
    dist (!₂[(((-v : ℤ) : ℝ) * h), ((u : ℝ) * h)] : ℝ²) (!₂[-b 1, b 0] : ℝ²) =
      dist (!₂[((u : ℝ) * h), ((v : ℝ) * h)] : ℝ²) b := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

end InscribedSquareR1H2R1H2R1H1

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1_H2_R1.H1 := by
  intro S ρ hρ happrox
  refine ⟨⌈2 / ρ⌉₊, fun N => ?_⟩
  let m : ℕ := max (4 * N + 3) ⌈2 / ρ⌉₊
  let h : ℝ := 1 / ((m : ℝ) + 1)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hm_ge_N : (4 : ℝ) * ((N : ℝ) + 1) ≤ (m : ℝ) + 1 := by
    have h1 : 4 * N + 3 ≤ m := le_max_left _ _
    have h2 : ((4 * N + 3 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2
    linarith
  have hm_ge_rho : 2 / ρ ≤ (m : ℝ) + 1 := by
    have h1 : 2 / ρ ≤ (⌈2 / ρ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / ρ⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  have hmesh : 4 * h ≤ 1 / ((N : ℝ) + 1) := by
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    dsimp [h]
    rw [mul_one_div, div_le_div_iff₀ hm1_pos hN1_pos]
    linarith
  have hh_le_half : h ≤ ρ / 2 := by
    dsimp [h]
    rw [div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 ≤ ((m : ℝ) + 1) * ρ := (div_le_iff₀ hρ).mp hm_ge_rho
    linarith
  have hK_le_half : 1 / ((⌈2 / ρ⌉₊ : ℝ) + 1) ≤ ρ / 2 := by
    have hK1_pos : (0 : ℝ) < (⌈2 / ρ⌉₊ : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hK1_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 / ρ ≤ (⌈2 / ρ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 ≤ (⌈2 / ρ⌉₊ : ℝ) * ρ := (div_le_iff₀ hρ).mp h1
    nlinarith
  obtain ⟨a, b, hbρ, ⟨y₀, hy₀S, hy₀⟩, ⟨y₁, hy₁S, hy₁⟩, ⟨y₂, hy₂S, hy₂⟩, ⟨y₃, hy₃S, hy₃⟩⟩ :=
    happrox h hh_pos
  let i : ℤ := ⌊a 0 / h + 1 / 2⌋
  let j : ℤ := ⌊a 1 / h + 1 / 2⌋
  let u : ℤ := ⌊b 0 / h + 1 / 2⌋
  let v : ℤ := ⌊b 1 / h + 1 / 2⌋
  refine ⟨m, i, j, u, v, ?_, ?_, ?_⟩
  · exact hmesh
  · change 1 / ((⌈2 / ρ⌉₊ : ℝ) + 1) ≤
      dist (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²)
           ((!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) + !₂[(u : ℝ) * h, (v : ℝ) * h])
    have ha_eq : dist (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²)
        ((!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) + !₂[(u : ℝ) * h, (v : ℝ) * h]) =
        ‖(!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²)‖ := by
      rw [dist_eq_norm]
      simp
    rw [ha_eq]
    have hb_err : dist (!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²) b ≤ h :=
      InscribedSquareR1H2R1H2R1H1.grid_round_dist b hh_pos
    have htri : ‖b‖ ≤ dist (!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²) b +
        ‖(!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²)‖ := by
      rw [dist_comm, dist_eq_norm]
      simpa [sub_add_cancel] using
        norm_add_le (b - (!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²)) (!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²)
    linarith
  · intro k
    have ha_err : dist (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) a ≤ h :=
      InscribedSquareR1H2R1H2R1H1.grid_round_dist a hh_pos
    have hb_err : dist (!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²) b ≤ h :=
      InscribedSquareR1H2R1H2R1H1.grid_round_dist b hh_pos
    have hd_err : dist (!₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h] : ℝ²) (!₂[-b 1, b 0] : ℝ²) ≤ h := by
      rw [InscribedSquareR1H2R1H2R1H1.rot_grid_dist b u v h]
      exact hb_err
    fin_cases k
    · refine ⟨y₀, hy₀S, ?_⟩
      change dist (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) y₀ ≤ 4 * h
      have h1 := dist_triangle (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) a y₀
      linarith
    · refine ⟨y₁, hy₁S, ?_⟩
      change dist ((!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) + !₂[(u : ℝ) * h, (v : ℝ) * h]) y₁ ≤ 4 * h
      have h1 := dist_triangle
        ((!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) + !₂[(u : ℝ) * h, (v : ℝ) * h]) (a + b) y₁
      have h2 := InscribedSquareR1H2R1H2R1H1.dist_add_le
        (x₁ := (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²)) (x₂ := a)
        (y₁ := (!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²)) (y₂ := b)
      linarith
    · refine ⟨y₂, hy₂S, ?_⟩
      change dist ((!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) + !₂[(u : ℝ) * h, (v : ℝ) * h] +
        !₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h]) y₂ ≤ 4 * h
      have h1 := dist_triangle
        ((!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) + !₂[(u : ℝ) * h, (v : ℝ) * h] +
          !₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h])
        (a + b + !₂[-b 1, b 0]) y₂
      have h2 := InscribedSquareR1H2R1H2R1H1.dist_add_le
        (x₁ := (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) + !₂[(u : ℝ) * h, (v : ℝ) * h])
        (x₂ := a + b)
        (y₁ := (!₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h] : ℝ²))
        (y₂ := (!₂[-b 1, b 0] : ℝ²))
      have h3 := InscribedSquareR1H2R1H2R1H1.dist_add_le
        (x₁ := (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²)) (x₂ := a)
        (y₁ := (!₂[(u : ℝ) * h, (v : ℝ) * h] : ℝ²)) (y₂ := b)
      linarith
    · refine ⟨y₃, hy₃S, ?_⟩
      change dist ((!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) +
        !₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h]) y₃ ≤ 4 * h
      have h1 := dist_triangle
        ((!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²) + !₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h])
        (a + !₂[-b 1, b 0]) y₃
      have h2 := InscribedSquareR1H2R1H2R1H1.dist_add_le
        (x₁ := (!₂[(i : ℝ) * h, (j : ℝ) * h] : ℝ²)) (x₂ := a)
        (y₁ := (!₂[((-v : ℤ) : ℝ) * h, (u : ℝ) * h] : ℝ²))
        (y₂ := (!₂[-b 1, b 0] : ℝ²))
      linarith
