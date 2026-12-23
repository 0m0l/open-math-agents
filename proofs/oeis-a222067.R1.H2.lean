import OMAReductions.R_oeis_a222067_R1

-- Step oeis-a222067.R1.H2: hypothesis H2 of reduction oeis-a222067.R1
-- Credit: @josephabickel
-- H2 := ∃ C : Set (EuclideanSpace ℝ (Fin 6)), IsSpherePacking C ∧ 1 / (8 * Real.sqrt 3) ≤ centerDensity C

open OMA.S_oeis_a222067 MeasureTheory

private noncomputable def matB : Matrix (Fin 6) (Fin 6) ℝ :=
  let s2 := Real.sqrt 2
  let s3 := Real.sqrt 3
  !![2 * s2, s2, 0, 0, 0, s2 / 2;
     0, s2, s2, 0, 0, s2 / 2;
     0, 0, s2, s2, 0, s2 / 2;
     0, 0, 0, s2, s2, s2 / 2;
     0, 0, 0, 0, s2, s2 / 2;
     0, 0, 0, 0, 0, s2 * s3 / 2]

private lemma matB_upperTriangular : matB.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [matB]

private lemma matB_det : matB.det = 8 * Real.sqrt 3 := by
  rw [Matrix.det_of_isUpperTriangular matB_upperTriangular]
  rw [Fin.prod_univ_six]
  simp only [matB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 *
        (Real.sqrt 2 * Real.sqrt 3 / 2)
      = (Real.sqrt 2 ^ 2) ^ 3 * Real.sqrt 3 := by ring
    _ = 8 * Real.sqrt 3 := by rw [h2]; norm_num

private noncomputable def mapB (u : Fin 6 → ℝ) : EuclideanSpace ℝ (Fin 6) :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm (matB.mulVec u)

private lemma mapB_apply (u : Fin 6 → ℝ) :
    mapB u 0 = Real.sqrt 2 * (2 * u 0 + u 1 + u 5 / 2) ∧
    mapB u 1 = Real.sqrt 2 * (u 1 + u 2 + u 5 / 2) ∧
    mapB u 2 = Real.sqrt 2 * (u 2 + u 3 + u 5 / 2) ∧
    mapB u 3 = Real.sqrt 2 * (u 3 + u 4 + u 5 / 2) ∧
    mapB u 4 = Real.sqrt 2 * (u 4 + u 5 / 2) ∧
    mapB u 5 = Real.sqrt 2 * (Real.sqrt 3 / 2 * u 5) := by
  simp only [mapB, WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, matB,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma mapB_sub (u v : Fin 6 → ℝ) : mapB u - mapB v = mapB (u - v) := by
  ext i
  simp only [mapB, WithLp.equiv_symm_apply, PiLp.sub_apply, Matrix.mulVec_sub, Pi.sub_apply]

private lemma mapB_add (u v : Fin 6 → ℝ) : mapB u + mapB v = mapB (u + v) := by
  ext i
  simp only [mapB, WithLp.equiv_symm_apply, PiLp.add_apply, Matrix.mulVec_add, Pi.add_apply]

private lemma norm_sq_eq_sum_six (x : EuclideanSpace ℝ (Fin 6)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  simp [Real.norm_eq_abs, sq_abs]

private lemma odd_sq_ge_one (a : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (1 : ℝ) ≤ (2 * (a : ℝ) + (s : ℝ)) ^ 2 := by
  have hi : (1 : ℤ) ≤ (2 * a + s) ^ 2 := by
    rcases hs with rfl | rfl
    · have h : 2 * a + 1 ≤ -1 ∨ 1 ≤ 2 * a + 1 := by omega
      rcases h with h | h <;> nlinarith
    · have h : 2 * a + -1 ≤ -1 ∨ 1 ≤ 2 * a + -1 := by omega
      rcases h with h | h <;> nlinarith
  exact_mod_cast hi

private lemma d5_min_sq (a0 a1 a2 a3 a4 : ℤ)
    (hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 ∨ a4 ≠ 0)
    (heven : ∃ k : ℤ, a0 + a1 + a2 + a3 + a4 = 2 * k) :
    (2 : ℤ) ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 := by
  have hparity : ∀ x : ℤ, (x ^ 2 - x) % 2 = 0 := fun x => by
    rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have : (t + t) ^ 2 - (t + t) = 2 * (2 * t ^ 2 - t) := by ring
      omega
    · have : (2 * t + 1) ^ 2 - (2 * t + 1) = 2 * (2 * t ^ 2 + t) := by ring
      omega
  rcases heven with ⟨k, hk⟩
  have h0 := hparity a0; have h1 := hparity a1; have h2 := hparity a2
  have h3 := hparity a3; have h4 := hparity a4
  have hsq : ∀ x : ℤ, x ≠ 0 → 1 ≤ x ^ 2 := fun x hx => by
    have : x ≤ -1 ∨ 1 ≤ x := by omega
    rcases this with h | h <;> nlinarith
  have hpos : 1 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 := by
    rcases hne with h | h | h | h | h <;>
      linarith [hsq _ h, sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg a4]
  omega

private lemma norm_mapB_int_ge_two (z : Fin 6 → ℤ) (hz : z ≠ 0) :
    2 ≤ ‖mapB (fun i => (z i : ℝ))‖ := by
  have hsq : (4 : ℝ) ≤ ‖mapB (fun i => (z i : ℝ))‖ ^ 2 := by
    rw [norm_sq_eq_sum_six]
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := mapB_apply (fun i => (z i : ℝ))
    rw [c0, c1, c2, c3, c4, c5]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    by_cases hz5 : z 5 = 0
    · have hz5r : (z 5 : ℝ) = 0 := by exact_mod_cast hz5
      let a0 : ℤ := 2 * z 0 + z 1
      let a1 : ℤ := z 1 + z 2
      let a2 : ℤ := z 2 + z 3
      let a3 : ℤ := z 3 + z 4
      let a4 : ℤ := z 4
      have hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 ∨ a4 ≠ 0 := by
        by_contra hall
        have ha0z : a0 = 0 := by tauto
        have ha1z : a1 = 0 := by tauto
        have ha2z : a2 = 0 := by tauto
        have ha3z : a3 = 0 := by tauto
        have ha4z : a4 = 0 := by tauto
        dsimp [a0, a1, a2, a3, a4] at ha0z ha1z ha2z ha3z ha4z
        apply hz
        ext i
        simp only [Pi.zero_apply]
        match i with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | 3 => omega
        | 4 => omega
        | 5 => omega
      have hev : ∃ k : ℤ, a0 + a1 + a2 + a3 + a4 = 2 * k :=
        ⟨z 0 + z 1 + z 2 + z 3 + z 4, by dsimp [a0, a1, a2, a3, a4]; ring⟩
      have hd5 : (2 : ℝ) ≤ (a0 : ℝ) ^ 2 + (a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2 + (a3 : ℝ) ^ 2 + (a4 : ℝ) ^ 2 := by
        exact_mod_cast d5_min_sq a0 a1 a2 a3 a4 hne hev
      have ha0 : 2 * (z 0 : ℝ) + (z 1 : ℝ) + (z 5 : ℝ) / 2 = (a0 : ℝ) := by dsimp [a0]; push_cast; linarith
      have ha1 : (z 1 : ℝ) + (z 2 : ℝ) + (z 5 : ℝ) / 2 = (a1 : ℝ) := by dsimp [a1]; push_cast; linarith
      have ha2 : (z 2 : ℝ) + (z 3 : ℝ) + (z 5 : ℝ) / 2 = (a2 : ℝ) := by dsimp [a2]; push_cast; linarith
      have ha3 : (z 3 : ℝ) + (z 4 : ℝ) + (z 5 : ℝ) / 2 = (a3 : ℝ) := by dsimp [a3]; push_cast; linarith
      have ha4 : (z 4 : ℝ) + (z 5 : ℝ) / 2 = (a4 : ℝ) := by dsimp [a4]; linarith
      rw [ha0, ha1, ha2, ha3, ha4, hz5r]
      nlinarith [hs2]
    · by_cases h1 : z 5 = 1 ∨ z 5 = -1
      · have hq0 := odd_sq_ge_one (2 * z 0 + z 1) (z 5) h1
        have hq1 := odd_sq_ge_one (z 1 + z 2) (z 5) h1
        have hq2 := odd_sq_ge_one (z 2 + z 3) (z 5) h1
        have hq3 := odd_sq_ge_one (z 3 + z 4) (z 5) h1
        have hq4 := odd_sq_ge_one (z 4) (z 5) h1
        have hz5sq : ((z 5 : ℝ)) ^ 2 = 1 := by rcases h1 with h | h <;> rw [h] <;> norm_num
        push_cast at hq0 hq1 hq2 hq3 hq4
        have t0 : (1 / 2 : ℝ) ≤ (Real.sqrt 2 * (2 * (z 0 : ℝ) + (z 1 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 := by
          have : (Real.sqrt 2 * (2 * (z 0 : ℝ) + (z 1 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 =
              Real.sqrt 2 ^ 2 / 4 * (2 * (2 * (z 0 : ℝ) + (z 1 : ℝ)) + (z 5 : ℝ)) ^ 2 := by ring
          rw [this, hs2]; linarith
        have t1 : (1 / 2 : ℝ) ≤ (Real.sqrt 2 * ((z 1 : ℝ) + (z 2 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 := by
          have : (Real.sqrt 2 * ((z 1 : ℝ) + (z 2 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 =
              Real.sqrt 2 ^ 2 / 4 * (2 * ((z 1 : ℝ) + (z 2 : ℝ)) + (z 5 : ℝ)) ^ 2 := by ring
          rw [this, hs2]; linarith
        have t2 : (1 / 2 : ℝ) ≤ (Real.sqrt 2 * ((z 2 : ℝ) + (z 3 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 := by
          have : (Real.sqrt 2 * ((z 2 : ℝ) + (z 3 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 =
              Real.sqrt 2 ^ 2 / 4 * (2 * ((z 2 : ℝ) + (z 3 : ℝ)) + (z 5 : ℝ)) ^ 2 := by ring
          rw [this, hs2]; linarith
        have t3 : (1 / 2 : ℝ) ≤ (Real.sqrt 2 * ((z 3 : ℝ) + (z 4 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 := by
          have : (Real.sqrt 2 * ((z 3 : ℝ) + (z 4 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 =
              Real.sqrt 2 ^ 2 / 4 * (2 * ((z 3 : ℝ) + (z 4 : ℝ)) + (z 5 : ℝ)) ^ 2 := by ring
          rw [this, hs2]; linarith
        have t4 : (1 / 2 : ℝ) ≤ (Real.sqrt 2 * ((z 4 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 := by
          have : (Real.sqrt 2 * ((z 4 : ℝ) + (z 5 : ℝ) / 2)) ^ 2 =
              Real.sqrt 2 ^ 2 / 4 * (2 * (z 4 : ℝ) + (z 5 : ℝ)) ^ 2 := by ring
          rw [this, hs2]; linarith
        have t5 : (Real.sqrt 2 * (Real.sqrt 3 / 2 * (z 5 : ℝ))) ^ 2 = 3 / 2 := by
          have : (Real.sqrt 2 * (Real.sqrt 3 / 2 * (z 5 : ℝ))) ^ 2 =
              Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2 / 4 * (z 5 : ℝ) ^ 2 := by ring
          rw [this, hs2, hs3, hz5sq]; norm_num
        linarith
      · have hz5ge : (4 : ℤ) ≤ z 5 ^ 2 := by
          have : z 5 ≤ -2 ∨ 2 ≤ z 5 := by omega
          rcases this with h | h <;> nlinarith
        have hz5r : (4 : ℝ) ≤ (z 5 : ℝ) ^ 2 := by exact_mod_cast hz5ge
        have t5 : (6 : ℝ) ≤ (Real.sqrt 2 * (Real.sqrt 3 / 2 * (z 5 : ℝ))) ^ 2 := by
          have : (Real.sqrt 2 * (Real.sqrt 3 / 2 * (z 5 : ℝ))) ^ 2 =
              Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2 / 4 * (z 5 : ℝ) ^ 2 := by ring
          rw [this, hs2, hs3]; linarith
        nlinarith [sq_nonneg (Real.sqrt 2 * (2 * (z 0 : ℝ) + (z 1 : ℝ) + (z 5 : ℝ) / 2)),
          sq_nonneg (Real.sqrt 2 * ((z 1 : ℝ) + (z 2 : ℝ) + (z 5 : ℝ) / 2)),
          sq_nonneg (Real.sqrt 2 * ((z 2 : ℝ) + (z 3 : ℝ) + (z 5 : ℝ) / 2)),
          sq_nonneg (Real.sqrt 2 * ((z 3 : ℝ) + (z 4 : ℝ) + (z 5 : ℝ) / 2)),
          sq_nonneg (Real.sqrt 2 * ((z 4 : ℝ) + (z 5 : ℝ) / 2))]
  nlinarith [norm_nonneg (mapB (fun i => (z i : ℝ)))]

private lemma norm_mapB_cube_le (r : Fin 6 → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    ‖mapB r‖ ≤ 20 := by
  have hsq : ‖mapB r‖ ^ 2 ≤ 400 := by
    rw [norm_sq_eq_sum_six]
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := mapB_apply r
    rw [c0, c1, c2, c3, c4, c5]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    obtain ⟨h0l, h0u⟩ := hr 0; obtain ⟨h1l, h1u⟩ := hr 1; obtain ⟨h2l, h2u⟩ := hr 2
    obtain ⟨h3l, h3u⟩ := hr 3; obtain ⟨h4l, h4u⟩ := hr 4; obtain ⟨h5l, h5u⟩ := hr 5
    have sq_le : ∀ x c : ℝ, 0 ≤ x → x ≤ c → x ^ 2 ≤ c ^ 2 := fun x c hx hxc => by
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hxc)]
    have t0 : (Real.sqrt 2 * (2 * r 0 + r 1 + r 5 / 2)) ^ 2 ≤ 32 := by
      have h := sq_le (2 * r 0 + r 1 + r 5 / 2) 4 (by linarith) (by linarith)
      rw [mul_pow, hs2]; linarith
    have t1 : (Real.sqrt 2 * (r 1 + r 2 + r 5 / 2)) ^ 2 ≤ 18 := by
      have h := sq_le (r 1 + r 2 + r 5 / 2) 3 (by linarith) (by linarith)
      rw [mul_pow, hs2]; linarith
    have t2 : (Real.sqrt 2 * (r 2 + r 3 + r 5 / 2)) ^ 2 ≤ 18 := by
      have h := sq_le (r 2 + r 3 + r 5 / 2) 3 (by linarith) (by linarith)
      rw [mul_pow, hs2]; linarith
    have t3 : (Real.sqrt 2 * (r 3 + r 4 + r 5 / 2)) ^ 2 ≤ 18 := by
      have h := sq_le (r 3 + r 4 + r 5 / 2) 3 (by linarith) (by linarith)
      rw [mul_pow, hs2]; linarith
    have t4 : (Real.sqrt 2 * (r 4 + r 5 / 2)) ^ 2 ≤ 8 := by
      have h := sq_le (r 4 + r 5 / 2) 2 (by linarith) (by linarith)
      rw [mul_pow, hs2]; linarith
    have t5 : (Real.sqrt 2 * (Real.sqrt 3 / 2 * r 5)) ^ 2 ≤ 2 := by
      have h := sq_le (r 5) 1 h5l h5u.le
      have heq : (Real.sqrt 2 * (Real.sqrt 3 / 2 * r 5)) ^ 2 =
          Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2 / 4 * r 5 ^ 2 := by ring
      rw [heq, hs2, hs3]; linarith
    linarith
  nlinarith [norm_nonneg (mapB r)]

private lemma mapB_surjective : Function.Surjective mapB := by
  have hdet : matB.det ≠ 0 := by rw [matB_det]; positivity
  intro y
  let v : Fin 6 → ℝ := WithLp.equiv 2 (Fin 6 → ℝ) y
  let u : Fin 6 → ℝ := matB⁻¹.mulVec v
  refine ⟨u, ?_⟩
  simp only [mapB, u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv matB (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, v, Equiv.symm_apply_apply]

private lemma mapB_int_coord_bound {R : ℝ} (hR : 0 ≤ R) (z : Fin 6 → ℤ)
    (hnorm : ‖mapB (fun i => (z i : ℝ))‖ < R) :
    ∀ i : Fin 6, |(z i : ℝ)| ≤ 10 * R := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := mapB_apply (fun i => (z i : ℝ))
  have hcoord : ∀ i : Fin 6, |mapB (fun i => (z i : ℝ)) i| ≤ R := fun i =>
    (PiLp.norm_apply_le (mapB (fun i => (z i : ℝ))) i).trans hnorm.le
  have hs2ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs3ge : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have ha0 : |2 * (z 0 : ℝ) + (z 1 : ℝ) + (z 5 : ℝ) / 2| ≤ R := by
    have h := hcoord 0; rw [c0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at h
    nlinarith [abs_nonneg (2 * (z 0 : ℝ) + (z 1 : ℝ) + (z 5 : ℝ) / 2)]
  have ha1 : |(z 1 : ℝ) + (z 2 : ℝ) + (z 5 : ℝ) / 2| ≤ R := by
    have h := hcoord 1; rw [c1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at h
    nlinarith [abs_nonneg ((z 1 : ℝ) + (z 2 : ℝ) + (z 5 : ℝ) / 2)]
  have ha2 : |(z 2 : ℝ) + (z 3 : ℝ) + (z 5 : ℝ) / 2| ≤ R := by
    have h := hcoord 2; rw [c2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at h
    nlinarith [abs_nonneg ((z 2 : ℝ) + (z 3 : ℝ) + (z 5 : ℝ) / 2)]
  have ha3 : |(z 3 : ℝ) + (z 4 : ℝ) + (z 5 : ℝ) / 2| ≤ R := by
    have h := hcoord 3; rw [c3, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at h
    nlinarith [abs_nonneg ((z 3 : ℝ) + (z 4 : ℝ) + (z 5 : ℝ) / 2)]
  have ha4 : |(z 4 : ℝ) + (z 5 : ℝ) / 2| ≤ R := by
    have h := hcoord 4; rw [c4, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at h
    nlinarith [abs_nonneg ((z 4 : ℝ) + (z 5 : ℝ) / 2)]
  have ha5 : |(z 5 : ℝ)| ≤ 2 * R := by
    have h := hcoord 5
    rw [c5, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)] at h
    have hprod : (1 / 2 : ℝ) ≤ Real.sqrt 2 * (Real.sqrt 3 / 2) := by nlinarith
    nlinarith [abs_nonneg (z 5 : ℝ), hprod]
  rw [abs_le] at ha0 ha1 ha2 ha3 ha4 ha5
  intro i
  match i with
  | 0 => rw [abs_le]; constructor <;> linarith
  | 1 => rw [abs_le]; constructor <;> linarith
  | 2 => rw [abs_le]; constructor <;> linarith
  | 3 => rw [abs_le]; constructor <;> linarith
  | 4 => rw [abs_le]; constructor <;> linarith
  | 5 => rw [abs_le]; constructor <;> linarith

private lemma vol_cell_le :
    volume (mapB '' Set.pi Set.univ (fun _ : Fin 6 => Set.Ico (0 : ℝ) 1)) ≤
      ENNReal.ofReal (8 * Real.sqrt 3) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)
  let linB : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
    e.symm.toLinearMap.comp (matB.mulVecLin.comp e.toLinearMap)
  let b := EuclideanSpace.basisFun (Fin 6) ℝ
  have hsub : mapB '' Set.pi Set.univ (fun _ : Fin 6 => Set.Ico (0 : ℝ) 1) ⊆
      linB '' parallelepiped b := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨e.symm u, ?_, ?_⟩
    · refine ⟨u, ⟨fun i => (hu i trivial).1, fun i => (hu i trivial).2.le⟩, ?_⟩
      ext i
      simp [b, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
    · simp [linB, mapB, e]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis linB = matB := by
    ext i j
    simp [LinearMap.toMatrix_apply, linB, b, e, EuclideanSpace.basisFun_apply]
  have hdet : LinearMap.det linB = matB.det := by
    rw [← LinearMap.det_toMatrix b.toBasis linB, hmat]
  calc volume (mapB '' Set.pi Set.univ (fun _ : Fin 6 => Set.Ico (0 : ℝ) 1))
      ≤ volume (linB '' parallelepiped b) := measure_mono hsub
    _ = ENNReal.ofReal |LinearMap.det linB| * volume (parallelepiped b) :=
        Measure.addHaar_image_linearMap volume linB (parallelepiped b)
    _ = ENNReal.ofReal (8 * Real.sqrt 3) := by
        rw [hdet, matB_det, b.volume_parallelepiped, mul_one,
          abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.sqrt 3)]

theorem OMA.solution : OMA.R_oeis_a222067_R1.H2 := by
  let C : Set (EuclideanSpace ℝ (Fin 6)) := Set.range (fun z : Fin 6 → ℤ => mapB (fun i => (z i : ℝ)))
  refine ⟨C, ?_, ?_⟩
  · rintro x ⟨z, rfl⟩ y ⟨w, rfl⟩ hxy
    have hzw : z - w ≠ 0 := by
      intro h
      apply hxy
      have : z = w := sub_eq_zero.mp h
      rw [this]
    rw [dist_eq_norm, mapB_sub]
    have hcast : (fun i => (z i : ℝ)) - (fun i => (w i : ℝ)) = fun i => ((z - w) i : ℝ) := by
      ext i; simp
    rw [hcast]
    exact norm_mapB_int_ge_two (z - w) hzw
  · have hvol_ball : ∀ r : ℝ, 0 ≤ r →
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) r)).toReal = r ^ 6 * (Real.pi ^ 3 / 6) := by
      intro r hr
      rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp)]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
        finrank_euclideanSpace_fin, Nat.factorial]
      rw [ENNReal.toReal_ofReal (by positivity)]
      ring
    have hvol_unit : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal = Real.pi ^ 3 / 6 := by
      simpa using hvol_ball 1 (by norm_num)
    let f : ℝ → ℝ := fun R =>
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)).toReal
    let g : ℝ → ℝ := fun R =>
      (Real.pi ^ 3 / (48 * Real.sqrt 3)) * ((R - 21) / R) ^ 6
    have hfg : ∀ᶠ R : ℝ in Filter.atTop, g R ≤ f R := by
      filter_upwards [Filter.eventually_gt_atTop (22 : ℝ)] with R hR
      let M : ℤ := ⌈10 * R⌉
      let box : Finset (Fin 6 → ℤ) := Fintype.piFinset (fun _ : Fin 6 => Finset.Icc (-M) M)
      let S : Finset (Fin 6 → ℤ) := box.filter (fun z => ‖mapB (fun i => (z i : ℝ))‖ < R - 1)
      -- Lower bound: S.card * vol(B 1) ≤ vol((⋃ x ∈ C, B(x, 1)) ∩ B(0, R))
      have hdisj : (S : Set (Fin 6 → ℤ)).PairwiseDisjoint
          (fun z => Metric.ball (mapB (fun i => (z i : ℝ))) 1) := by
        intro z _ w _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro y hyz hyw
        rw [Metric.mem_ball] at hyz hyw
        have hd : 2 ≤ dist (mapB (fun i => (z i : ℝ))) (mapB (fun i => (w i : ℝ))) := by
          rw [dist_eq_norm, mapB_sub]
          have hcast : (fun i => (z i : ℝ)) - (fun i => (w i : ℝ)) = fun i => ((z - w) i : ℝ) := by
            ext i; simp
          rw [hcast]
          exact norm_mapB_int_ge_two (z - w) (sub_ne_zero.mpr hne)
        linarith [dist_triangle_left (mapB (fun i => (z i : ℝ))) (mapB (fun i => (w i : ℝ))) y]
      have hsub_balls : (⋃ z ∈ S, Metric.ball (mapB (fun i => (z i : ℝ))) 1) ⊆
          (⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R := by
        intro y hy
        simp only [Set.mem_iUnion, exists_prop] at hy
        obtain ⟨z, hzS, hyz⟩ := hy
        have hz_lt : ‖mapB (fun i => (z i : ℝ))‖ < R - 1 := (Finset.mem_filter.mp hzS).2
        refine ⟨?_, ?_⟩
        · exact Set.mem_iUnion₂.mpr ⟨mapB (fun i => (z i : ℝ)), ⟨z, rfl⟩, hyz⟩
        · rw [Metric.mem_ball, dist_zero_right]
          rw [Metric.mem_ball, dist_eq_norm] at hyz
          have htr := norm_add_le (y - mapB (fun i => (z i : ℝ))) (mapB (fun i => (z i : ℝ)))
          rw [sub_add_cancel] at htr
          linarith
      have hlow_meas : (S.card : ENNReal) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1) ≤
          volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R) := by
        calc (S.card : ENNReal) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)
            = ∑ z ∈ S, volume (Metric.ball (mapB (fun i => (z i : ℝ))) 1) := by
              rw [Finset.sum_congr rfl (fun z _ => Measure.addHaar_ball_center _ _ _),
                Finset.sum_const, nsmul_eq_mul]
          _ = volume (⋃ z ∈ S, Metric.ball (mapB (fun i => (z i : ℝ))) 1) := by
              rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
          _ ≤ volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R) :=
              measure_mono hsub_balls
      -- Upper bound on ball(0, R - 21): covered by translates of fundamental cell
      let P : Set (EuclideanSpace ℝ (Fin 6)) :=
        mapB '' Set.pi Set.univ (fun _ : Fin 6 => Set.Ico (0 : ℝ) 1)
      have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R - 21) ⊆
          ⋃ z ∈ S, ((mapB (fun i => (z i : ℝ))) + ·) '' P := by
        intro y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        obtain ⟨u, rfl⟩ := mapB_surjective y
        let z : Fin 6 → ℤ := fun i => ⌊u i⌋
        let r : Fin 6 → ℝ := fun i => u i - (z i : ℝ)
        have hr : ∀ i, 0 ≤ r i ∧ r i < 1 := fun i => ⟨Int.fract_nonneg (u i), Int.fract_lt_one (u i)⟩
        have hdecomp : mapB u = mapB (fun i => (z i : ℝ)) + mapB r := by
          rw [mapB_add]
          congr 1; ext i; simp [r]
        have hz_norm : ‖mapB (fun i => (z i : ℝ))‖ < R - 1 := by
          have hr20 := norm_mapB_cube_le r hr
          have heq : mapB (fun i => (z i : ℝ)) = mapB u - mapB r := by
            rw [hdecomp, add_sub_cancel_right]
          rw [heq]
          have htr := norm_sub_le (mapB u) (mapB r)
          linarith
        have hz_box : z ∈ box := by
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_Icc]
          have hcb := mapB_int_coord_bound (by linarith : 0 ≤ R) z (by linarith) i
          rw [abs_le] at hcb
          have hM : 10 * R ≤ (M : ℝ) := Int.le_ceil (10 * R)
          have h1 : (-(M : ℝ)) ≤ (z i : ℝ) := by linarith
          have h2 : (z i : ℝ) ≤ (M : ℝ) := by linarith
          exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz_box, hz_norm⟩
        refine Set.mem_iUnion₂.mpr ⟨z, hzS, ?_⟩
        exact ⟨mapB r, ⟨r, fun i _ => hr i, rfl⟩, hdecomp.symm⟩
      have hup_meas : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R - 21)) ≤
          (S.card : ENNReal) * ENNReal.ofReal (8 * Real.sqrt 3) := by
        calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R - 21))
            ≤ volume (⋃ z ∈ S, ((mapB (fun i => (z i : ℝ))) + ·) '' P) := measure_mono hcov
          _ ≤ ∑ z ∈ S, volume (((mapB (fun i => (z i : ℝ))) + ·) '' P) := measure_biUnion_finset_le S _
          _ = ∑ _z ∈ S, volume P := by
              refine Finset.sum_congr rfl (fun z _ => ?_)
              have hpre : ((mapB (fun i => (z i : ℝ))) + ·) '' P =
                  (fun y => y + -(mapB (fun i => (z i : ℝ)))) ⁻¹' P := by
                ext y
                simp only [Set.mem_image, Set.mem_preimage]
                constructor
                · rintro ⟨p, hp, rfl⟩; simpa using hp
                · intro hy; exact ⟨y + -(mapB (fun i => (z i : ℝ))), hy, by abel⟩
              rw [hpre, measure_preimage_add_right]
          _ ≤ (S.card : ENNReal) * ENNReal.ofReal (8 * Real.sqrt 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              gcongr
              exact vol_cell_le
      -- Convert to ℝ inequalities
      have hballR_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R) ≠ ⊤ :=
        measure_ball_lt_top.ne
      have hball1_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1) ≠ ⊤ :=
        measure_ball_lt_top.ne
      have hinter_lt_top :
          volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_ball_lt_top).ne
      have hlow_r : (S.card : ℝ) * (Real.pi ^ 3 / 6) ≤
          (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)).toReal := by
        have h := ENNReal.toReal_mono hinter_lt_top hlow_meas
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hvol_unit] at h
        exact h
      have hup_r : (R - 21) ^ 6 * (Real.pi ^ 3 / 6) ≤ (S.card : ℝ) * (8 * Real.sqrt 3) := by
        have hfin : (S.card : ENNReal) * ENNReal.ofReal (8 * Real.sqrt 3) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
        have h := ENNReal.toReal_mono hfin hup_meas
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal (by positivity), hvol_ball (R - 21) (by linarith)] at h
        exact h
      dsimp only [f, g]
      rw [hvol_ball R (by linarith)]
      have hRpos : 0 < R := by linarith
      have hpi_pos : 0 < Real.pi ^ 3 / 6 := by positivity
      have hs3_pos : 0 < 8 * Real.sqrt 3 := by positivity
      have hden_pos : 0 < R ^ 6 * (Real.pi ^ 3 / 6) := by positivity
      rw [le_div_iff₀ hden_pos]
      have hcard_ge : (R - 21) ^ 6 * (Real.pi ^ 3 / 6) / (8 * Real.sqrt 3) ≤ (S.card : ℝ) :=
        (div_le_iff₀ hs3_pos).mpr hup_r
      have hstep := mul_le_mul_of_nonneg_right hcard_ge hpi_pos.le
      refine le_trans ?_ (hstep.trans hlow_r)
      field_simp
      ring_nf
      exact le_rfl
    have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (Real.pi ^ 3 / (48 * Real.sqrt 3))) := by
      have h1 : Filter.Tendsto (fun R : ℝ => (R - 21) / R) Filter.atTop (nhds 1) := by
        have hdiv : Filter.Tendsto (fun R : ℝ => 1 - 21 / R) Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
        rw [sub_zero] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        field_simp [hR.ne']
      have h2 : Filter.Tendsto (fun R : ℝ => ((R - 21) / R) ^ 6) Filter.atTop (nhds 1) := by
        simpa using h1.pow 6
      simpa [g] using tendsto_const_nhds.mul h2
    have hf_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := by
      refine ⟨1, Filter.eventually_map.mpr ?_⟩
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      dsimp only [f]
      have hden_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)).toReal := by
        rw [hvol_ball R hR.le]; positivity
      rw [div_le_one hden_pos]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
    have hupper : Real.pi ^ 3 / (48 * Real.sqrt 3) ≤ upperDensity C := by
      unfold upperDensity
      change Real.pi ^ 3 / (48 * Real.sqrt 3) ≤ Filter.limsup f Filter.atTop
      rw [← hg_tendsto.limsup_eq]
      exact Filter.limsup_le_limsup hfg hg_tendsto.isBoundedUnder_ge.isCoboundedUnder_le hf_bdd
    unfold centerDensity
    rw [hvol_unit, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hupper (by positivity : (0 : ℝ) ≤ 8 * Real.sqrt 3)
    refine le_trans ?_ h
    field_simp
    ring_nf
    exact le_rfl
