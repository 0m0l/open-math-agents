import OMAStatements.S_mo_164167

open OMA.S_mo_164167 Matrix

namespace OMA.P_mo_164167

section
open scoped Matrix.Norms.Elementwise

theorem compactUnitary : IsCompact (unitaryGroup (Fin 2) ℂ : Set Mat) := by
  have hc : IsClosed (unitaryGroup (Fin 2) ℂ : Set Mat) := by
    rw [show (unitaryGroup (Fin 2) ℂ : Set Mat) = {A | A * star A = 1} from
      Set.ext fun _ => mem_unitaryGroup_iff]
    exact isClosed_eq (by fun_prop : Continuous fun A : Mat => A * star A) continuous_const
  refine (isCompact_closedBall (0 : Mat) 1).of_isClosed_subset hc ?_
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
  intro i j
  have h := congrArg (fun B : Mat => (B i i).re) (mem_unitaryGroup_iff.mp hA)
  simp only [mul_apply, Fin.sum_univ_two, star_apply, Complex.star_def, Complex.add_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, one_apply_eq, Complex.one_re] at h
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  fin_cases j <;> simp at * <;> nlinarith [sq_nonneg (A i 0).re, sq_nonneg (A i 0).im,
    sq_nonneg (A i 1).re, sq_nonneg (A i 1).im]

end

theorem decompose (Z : Mat) : ∃! P : Mat × Mat, star P.1 = -P.1 ∧
    star P.2 = -P.2 ∧ Z = P.1 + Complex.I • P.2 := by
  let a : ℂ := 1 / 2
  let b : ℂ := -Complex.I / 2
  have ha : star a = a := by simp [a, Complex.star_def]
  have hb : star b = -b := by simp [b, Complex.star_def, neg_div]
  have hab : Complex.I * b = a := by
    dsimp [a, b]
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
  refine ⟨(a • (Z - star Z), b • (Z + star Z)), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [star_smul, ha, star_sub, star_star, ← smul_sub, ← smul_neg, neg_sub]
  · simp only [star_smul, hb, star_add, star_star, neg_smul, add_comm]
  · dsimp
    rw [smul_smul, hab]
    module <;> norm_num [a]
  · rintro ⟨X, Y⟩ ⟨hX, hY, hZ⟩
    have hs : star Z = -X + Complex.I • Y := by
      rw [hZ, star_add, star_smul, hX, hY, Complex.star_def, Complex.conj_I, neg_smul, smul_neg,
        neg_neg]
    apply Prod.ext
    · change X = a • (Z - star Z)
      rw [hs, hZ]
      module <;> norm_num [a]
    · change Y = b • (Z + star Z)
      rw [hs, hZ]
      have hbi : b * Complex.I = a := by rw [mul_comm, hab]
      simp only [smul_add, smul_smul, hbi]
      module <;> norm_num [a]

open GeneralLinearGroup
open scoped Matrix.Norms.Operator NNReal

abbrev U := upperRightHom (R := ℂ)
noncomputable def D : G := mkOfDetNeZero !![3, 0; 0, 1] (by norm_num [det_fin_two])

theorem conjugate (n : ℕ) (z : ℂ) : D ^ n * U z = U (3 ^ n * z) * D ^ n := by
  have h (w : ℂ) : D * U w = U (3 * w) * D := by
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [D, U, upperRightHom_apply, mul_apply, Fin.sum_univ_two]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' D, mul_assoc, ih, ← mul_assoc, h, mul_assoc, pow_succ' (3 : ℂ), mul_assoc]

theorem entryBound (A : Mat) : ‖A 0 1‖ ≤ ‖A‖ := by
  rw [linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (f := fun j => ‖A 0 j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ 1)).trans (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ 0))

theorem longDistance (M : Type) [MetricSpace M] (e : G ≃ₜ M)
    (L : ∀ a x y : G, dist (e (a * x)) (e (a * y)) = dist (e x) (e y))
    (geo : ∀ x y : M, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      ∃ p : M, dist x p = t * dist x y ∧ dist p y = (1 - t) * dist x y) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ n : ℕ, ∀ i j : Fin n,
      dist (e 1) (e (U (3 ^ n * (i.val : ℂ)))) ≤ C * n ∧
      (i ≠ j → δ * n ≤ dist (e (U (3 ^ n * (i.val : ℂ)))) (e (U (3 ^ n * (j.val : ℂ))))) := by
  let d (g : G) := dist (e 1) (e g)
  have addD (g h : G) : d (g * h) ≤ d g + d h := by
    have hl := L g 1 h
    rw [mul_one] at hl
    simpa only [d, hl] using dist_triangle (e 1) (e g) (e (g * h))
  have powD (g : G) (n : ℕ) : d (g ^ n) ≤ d g * n := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [addD (g ^ n) g]
  have cont : Continuous (fun x : M => ‖(e.symm x : Mat)‖) :=
    (continuous_norm.comp Units.continuous_val).comp e.symm.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt cont (show Continuous fun _ : M => (2 : ℝ) from continuous_const)) (e 1) (by simp)
  let δ := r / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have localBound (g : G) (hg : d g ≤ δ) : ‖(g : Mat)‖ ≤ 2 := by
    have h := hball (show e g ∈ Metric.ball (e 1) r from by
      rw [Metric.mem_ball, dist_comm]
      change d g < r
      dsimp [δ] at hg
      linarith)
    exact le_of_lt (by simpa using h)
  have normBound (n : ℕ) (g : G) (hg : d g ≤ δ * n) : ‖(g : Mat)‖ ≤ 2 ^ n := by
    induction n generalizing g with
    | zero =>
      have hz : d g ≤ 0 := by simpa only [Nat.cast_zero, mul_zero] using hg
      have hg' : e 1 = e g := dist_eq_zero.mp (le_antisymm hz dist_nonneg)
      rw [← e.injective hg']
      simp
    | succ n ih =>
      let t := (n : ℝ) / (n + 1)
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_iff₀ hn).mpr (by linarith)⟩
      obtain ⟨p, hp, hp'⟩ := geo (e 1) (e g) t ht
      let a := e.symm p
      have he : e a = p := e.apply_symm_apply p
      have ha : d a ≤ δ * n := by
        rw [show d a = t * d g from by simpa [d, he] using hp, Nat.cast_succ] at *
        exact (mul_le_mul_of_nonneg_left hg ht.1).trans_eq (by dsimp [t]; field_simp <;> ring)
      have hb : d (a⁻¹ * g) ≤ δ := by
        rw [show d (a⁻¹ * g) = (1 - t) * d g from by
          simpa [d, he] using (L a 1 (a⁻¹ * g)).symm.trans (by simpa [he] using hp')]
        rw [Nat.cast_succ] at hg
        exact (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht.2)).trans_eq
          (by dsimp [t]; field_simp <;> ring)
      calc
        ‖(g : Mat)‖ = ‖((a * (a⁻¹ * g) : G) : Mat)‖ := by simp
        _ ≤ 2 ^ n * 2 := (norm_mul_le _ _).trans (by gcongr; exacts [ih a ha, localBound _ hb])
        _ = _ := by rw [pow_succ]
  let C := d D + d (D⁻¹) + d (U 1) + 1
  have hC : 0 < C := by dsimp [C, d]; positivity
  refine ⟨C, δ, hC, hδ, fun n i j => ⟨?_, ?_⟩⟩
  · rw [eq_mul_inv_iff_mul_eq.mpr (conjugate n (i.val : ℂ)).symm,
      ← inv_pow, show U (i.val : ℂ) = U 1 ^ i.val from by
        simpa [nsmul_eq_mul] using U.map_nsmul_eq_pow i.val 1]
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    change d _ ≤ (d D + d D⁻¹ + d (U 1) + 1) * n
    nlinarith [Nat.cast_nonneg (α := ℝ) n, addD (D ^ n * U 1 ^ i.val) (D⁻¹ ^ n), addD (D ^ n) (U 1 ^ i.val),
      powD D n, powD D⁻¹ n, powD (U 1) i.val, mul_le_mul_of_nonneg_left hi (dist_nonneg : 0 ≤ d (U 1))]
  · intro hij
    have hnorm : 2 ^ n < ‖((U (3 ^ n * (i.val : ℂ)))⁻¹ * U (3 ^ n * (j.val : ℂ)) : G).val‖ := by
      apply lt_of_lt_of_le _ (entryBound _)
      rw [← U.map_neg_eq_inv, ← U.map_add_eq_mul]
      change 2 ^ n < ‖-(3 ^ n * (i.val : ℂ)) + 3 ^ n * (j.val : ℂ)‖
      rw [show -(3 ^ n * (i.val : ℂ)) + 3 ^ n * (j.val : ℂ) =
        (3 : ℂ) ^ n * ((j.val : ℂ) - i.val) by ring, norm_mul, norm_pow, Complex.norm_ofNat]
      have hji : (1 : ℝ) ≤ ‖(j.val : ℂ) - i.val‖ := by
        have hz : (((j.val : ℤ) - i.val : ℤ) : ℂ) = (j.val : ℂ) - i.val := by push_cast; rfl
        rw [← hz, Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast (show 1 ≤ |(j.val : ℤ) - i.val| by
          have : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
          by_contra! h
          obtain ⟨h₁, h₂⟩ := abs_lt.mp h
          omega)
      exact (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega : n ≠ 0)).trans_le
        (le_mul_of_one_le_right (by positivity) hji)
    by_contra! h
    have hL := L (U (3 ^ n * (i.val : ℂ))) 1
      ((U (3 ^ n * (i.val : ℂ)))⁻¹ * U (3 ^ n * (j.val : ℂ)))
    exact hnorm.not_ge (normBound n _ (by
      change dist (e 1) _ ≤ _
      rw [← hL, mul_one, mul_inv_cancel_left]
      exact h.le))

end OMA.P_mo_164167

open OMA.P_mo_164167

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_164167.main := by
  classical
  refine ⟨compactUnitary, decompose, ?_⟩
  intro M _ e L geo cmp
  obtain ⟨C, δ, hC, hδ, hsep⟩ := longDistance M e L geo
  let o := e 1
  letI : WeaklyLocallyCompactSpace Mat :=
    inferInstanceAs (WeaklyLocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  letI : WeaklyLocallyCompactSpace G :=
    inferInstanceAs (WeaklyLocallyCompactSpace Matˣ)
  letI : WeaklyLocallyCompactSpace M := e.symm.isClosedEmbedding.weaklyLocallyCompactSpace
  obtain ⟨ρ, hρ, hK⟩ := Metric.exists_isCompact_closedBall o
  let r := min ρ C
  have hr : 0 < r := lt_min hρ hC
  have hk : IsCompact (Metric.closedBall o r) :=
    hK.of_isClosed_subset Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall (min_le_left _ _))
  let q := r / C * δ
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨s, _, hs, hcover⟩ := hk.finite_cover_balls (show 0 < q / 2 by positivity)
  letI := hs.fintype
  let n := Fintype.card s + 1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.succ_pos _)
  have hCn : 0 < C * (n : ℝ) := by positivity
  let t := r / (C * n)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le hCn.le, (div_le_iff₀ hCn).mpr (by
      rw [one_mul]
      exact (min_le_right ρ C).trans (le_mul_of_one_le_right hC.le hn))⟩
  have htr : t * (C * n) = r := div_mul_cancel₀ _ hCn.ne'
  have htq : t * (δ * n) = q := by dsimp [t, q]; field_simp
  let x (i : Fin n) := e (U (3 ^ n * (i.val : ℂ)))
  choose p hp hp' using fun i : Fin n => geo o (x i) t ht
  have hmem (i : Fin n) : p i ∈ Metric.closedBall o r := by
    rw [Metric.mem_closedBall, dist_comm, hp, ← htr]
    exact mul_le_mul_of_nonneg_left (hsep n i i).1 ht.1
  have hnear (i : Fin n) : ∃ y : s, dist (p i) y < q / 2 := by
    simpa only [Set.mem_iUnion, Metric.mem_ball, SetCoe.exists] using hcover (hmem i)
  choose f hf using hnear
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h₁ := cmp o (x i) (x j) (p i) t ht (hp i) (hp' i)
    have h₂ := cmp o (x j) (p i) (p j) t ht (hp j) (hp' j)
    rw [dist_comm (x j) o, dist_comm (x j) (x i), dist_comm (x j) (p i)] at h₁
    rw [dist_comm (p i) o, hp] at h₂
    have hsquare : (t * dist (x i) (x j)) ^ 2 ≤ dist (p i) (p j) ^ 2 := by
      calc
        _ = (1 - t) * (t * dist o (x i)) ^ 2 +
            t * ((1 - t) * dist o (x j) ^ 2 + t * dist (x i) (x j) ^ 2 -
              t * (1 - t) * dist o (x i) ^ 2) - t * (1 - t) * dist o (x j) ^ 2 := by ring
        _ ≤ _ := (sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ ht.1)) _).trans h₂
    have hlower := (mul_le_mul_of_nonneg_left ((hsep n i j).2 hne) ht.1).trans
      ((sq_le_sq₀ (by positivity) dist_nonneg).mp hsquare)
    rw [htq] at hlower
    have htriangle := dist_triangle (p i) (f i : M) (p j)
    have hi := hf i
    have hj := hf j
    rw [← hij, dist_comm] at hj
    linarith
  have hcard := Fintype.card_le_of_injective f hinj
  simp [n] at hcard
