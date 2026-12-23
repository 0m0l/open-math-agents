import OMAStatements.S_mo_243197

open Filter Topology RealInnerProductSpace

namespace OMAProofMo243197

/-- One-dimensional second-derivative test at a local maximum. -/
theorem sdt1 {h h' : ℝ → ℝ} {h2 : ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (hd2 : HasDerivAt h' h2 0) (hmax : IsLocalMax h 0) : h' 0 = 0 ∧ h2 ≤ 0 := by
  have hz : h' 0 = 0 := hmax.hasDerivAt_eq_zero (hd 0)
  refine ⟨hz, ?_⟩
  have hdh : deriv h = h' := funext fun t => (hd t).deriv
  by_contra hneg0
  have hneg : 0 < h2 := lt_of_not_ge hneg0
  have hmin : IsLocalMin h 0 := by
    apply isLocalMin_of_deriv_deriv_pos
    · rw [hdh, hd2.deriv]; exact hneg
    · rw [hdh]; exact hz
    · exact (hd 0).continuousAt
  have heq : h =ᶠ[𝓝 0] fun _ => h 0 := by
    filter_upwards [hmin, hmax] with y h1 h2
    exact le_antisymm h2 h1
  have h2' : deriv h =ᶠ[𝓝 0] deriv (fun _ : ℝ => h 0) := heq.deriv
  have h3 : deriv (deriv h) 0 = deriv (deriv (fun _ : ℝ => h 0)) 0 := h2'.deriv_eq
  rw [hdh, hd2.deriv] at h3
  simp at h3
  linarith

/-- Squared Euclidean distance on `ℝᵐ`. -/
noncomputable def rho2 {m : ℕ} (x0 y : Fin m → ℝ) : ℝ := ∑ k, (y k - x0 k) ^ 2

theorem rho2_line {m : ℕ} (x0 y : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    rho2 x0 (y + t • Pi.single i 1) = rho2 x0 y + 2 * t * (y i - x0 i) + t ^ 2 := by
  unfold rho2
  have h : ∀ k, (y + t • (Pi.single i 1 : Fin m → ℝ)) k - x0 k =
      (y k - x0 k) + t * (Pi.single i (1:ℝ) : Fin m → ℝ) k := by
    intro k; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [h, add_sq, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem rho2_cont {m : ℕ} (x0 : Fin m → ℝ) : Continuous (rho2 x0) := by
  unfold rho2
  fun_prop

theorem ball_compact {m : ℕ} (x0 : Fin m → ℝ) : IsCompact {y | rho2 x0 y ≤ 1} := by
  apply (isCompact_closedBall x0 1).of_isClosed_subset
  · exact isClosed_le (rho2_cont x0) continuous_const
  · intro y hy
    change rho2 x0 y ≤ 1 at hy
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro k
    rw [Real.dist_eq]
    have h1 : (y k - x0 k) ^ 2 ≤ rho2 x0 y := by
      unfold rho2
      exact Finset.single_le_sum (f := fun k => (y k - x0 k) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)
    have h2 : (y k - x0 k) ^ 2 ≤ 1 := le_trans h1 hy
    rw [← sq_le_one_iff_abs_le_one]
    exact h2

theorem line_deriv1 {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℂ)} (hF : ContDiff ℝ 2 F)
    (x : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (x + s • Pi.single i 1))
      (fderiv ℝ F (x + t • Pi.single i 1) (Pi.single i 1)) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Fin m → ℝ)) (Pi.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i 1 : Fin m → ℝ)).const_add x
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  exact (hd _).hasFDerivAt.comp_hasDerivAt t hline

theorem line_deriv2 {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℂ)} (hF : ContDiff ℝ 2 F)
    (x : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ F (x + s • Pi.single i 1) (Pi.single i 1))
      (fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) (x + t • Pi.single i 1)
        (Pi.single i 1)) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Fin m → ℝ)) (Pi.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i 1 : Fin m → ℝ)).const_add x
  have hs : ContDiff ℝ 1 (fun y => fderiv ℝ F y (Pi.single i 1 : Fin m → ℝ)) :=
    (hF.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd : Differentiable ℝ (fun y => fderiv ℝ F y (Pi.single i 1 : Fin m → ℝ)) :=
    hs.differentiable (by norm_num)
  exact (hd _).hasFDerivAt.comp_hasDerivAt t hline


/-- The two facts of the second-derivative test along the `i`-th coordinate line through an
interior maximum `x1` of `ψ y = (1 - ρ²(y))² |F y|²` over the closed unit ball around `x0`. -/
theorem dir_raw {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℂ)} (hF : ContDiff ℝ 2 F)
    (x0 x1 : Fin m → ℝ) (hs : 0 < 1 - rho2 x0 x1)
    (hmax : ∀ y, rho2 x0 y ≤ 1 →
      (1 - rho2 x0 y) ^ 2 * ∑ j, ‖F y j‖ ^ 2 ≤ (1 - rho2 x0 x1) ^ 2 * ∑ j, ‖F x1 j‖ ^ 2)
    (i : Fin m) :
    2 * (1 - rho2 x0 x1) * (-2 * (x1 i - x0 i)) * (∑ j, ‖F x1 j‖ ^ 2) +
        (1 - rho2 x0 x1) ^ 2 *
          (∑ j, 2 * ⟪F x1 j, fderiv ℝ F x1 (Pi.single i 1) j⟫) = 0 ∧
      (8 * (x1 i - x0 i) ^ 2 - 4 * (1 - rho2 x0 x1)) * (∑ j, ‖F x1 j‖ ^ 2) +
        2 * (2 * (1 - rho2 x0 x1) * (-2 * (x1 i - x0 i))) *
          (∑ j, 2 * ⟪F x1 j, fderiv ℝ F x1 (Pi.single i 1) j⟫) +
        (1 - rho2 x0 x1) ^ 2 *
          (∑ j, 2 * (⟪F x1 j,
              fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) x1 (Pi.single i 1) j⟫ +
            ⟪fderiv ℝ F x1 (Pi.single i 1) j, fderiv ℝ F x1 (Pi.single i 1) j⟫)) ≤ 0 := by
  set e : Fin m → ℝ := Pi.single i 1 with he
  set s := 1 - rho2 x0 x1 with hsdef
  set d := x1 i - x0 i with hd
  set c := fderiv ℝ (fun y => fderiv ℝ F y e) x1 e with hc
  set b := fderiv ℝ F x1 e with hb
  set f : ℝ → Fin n → ℂ := fun t => F (x1 + t • e) with hfdef
  set g : ℝ → Fin n → ℂ := fun t => fderiv ℝ F (x1 + t • e) e with hgdef
  have hf : ∀ t j, HasDerivAt (fun t => f t j) (g t j) t := fun t j =>
    hasDerivAt_pi.mp (line_deriv1 hF x1 i t) j
  have hg0 : ∀ j, HasDerivAt (fun t => g t j) (c j) 0 := by
    intro j
    have := hasDerivAt_pi.mp (line_deriv2 hF x1 i 0) j
    simpa using this
  have hf0 : f 0 = F x1 := by simp [hfdef]
  have hgz : g 0 = b := by simp [hgdef, hb]
  set U : ℝ → ℝ := fun t => ∑ j, ‖f t j‖ ^ 2 with hUdef
  set U' : ℝ → ℝ := fun t => ∑ j, 2 * ⟪f t j, g t j⟫ with hU'def
  have hU : ∀ t, HasDerivAt U (U' t) t := by
    intro t
    exact HasDerivAt.fun_sum (fun j _ => (hf t j).norm_sq)
  have hU' : HasDerivAt U' (∑ j, 2 * (⟪f 0 j, c j⟫ + ⟪g 0 j, g 0 j⟫)) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hf 0 j).inner ℝ (hg0 j)).const_mul 2
  set E : ℝ → ℝ := fun t => (s - 2 * t * d - t ^ 2) ^ 2 with hEdef
  set E' : ℝ → ℝ := fun t => 2 * (s - 2 * t * d - t ^ 2) * (-2 * d - 2 * t) with hE'def
  have hP : ∀ t, HasDerivAt (fun t => s - 2 * t * d - t ^ 2) (-2 * d - 2 * t) t := by
    intro t
    exact (((hasDerivAt_const t s).fun_sub (((hasDerivAt_id' t).const_mul 2).mul_const d)).fun_sub
      (hasDerivAt_pow 2 t)).congr_deriv (by norm_num <;> ring)
  have hP' : ∀ t, HasDerivAt (fun t => -2 * d - 2 * t) (-2) t := by
    intro t
    exact ((hasDerivAt_const t (-2 * d)).fun_sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv
      (by ring)
  have hE : ∀ t, HasDerivAt E (E' t) t := by
    intro t
    exact ((hP t).fun_pow 2).congr_deriv (by simp only [hE'def]; norm_num <;> ring)
  have hE' : HasDerivAt E' (8 * d ^ 2 - 4 * s) 0 := by
    exact (((hP 0).const_mul 2).fun_mul (hP' 0)).congr_deriv (by norm_num <;> ring)
  set h : ℝ → ℝ := fun t => E t * U t with hhdef
  set h' : ℝ → ℝ := fun t => E' t * U t + E t * U' t with hh'def
  have hh : ∀ t, HasDerivAt h (h' t) t := fun t => (hE t).fun_mul (hU t)
  have hh' : HasDerivAt h' ((8 * d ^ 2 - 4 * s) * U 0 + E' 0 * U' 0 +
      (E' 0 * U' 0 + E 0 * ∑ j, 2 * (⟪f 0 j, c j⟫ + ⟪g 0 j, g 0 j⟫))) 0 :=
    (hE'.fun_mul (hU 0)).fun_add ((hE 0).fun_mul hU')
  have hcont : Continuous (fun t : ℝ => rho2 x0 x1 + 2 * t * d + t ^ 2) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), rho2 x0 x1 + 2 * t * d + t ^ 2 < 1 := by
    have h0 : rho2 x0 x1 + 2 * (0:ℝ) * d + (0:ℝ) ^ 2 < 1 := by simp; linarith
    exact (hcont.tendsto 0).eventually (gt_mem_nhds h0)
  have hlm : IsLocalMax h 0 := by
    filter_upwards [hev] with t ht
    have key := hmax (x1 + t • e) (by rw [he, rho2_line]; linarith)
    rw [he, rho2_line] at key
    have e1 : h t = (1 - (rho2 x0 x1 + 2 * t * (x1 i - x0 i) + t ^ 2)) ^ 2 *
        ∑ j, ‖F (x1 + t • e) j‖ ^ 2 := by
      simp only [hhdef, hEdef, hUdef, hfdef, hsdef, hd]; ring
    have e2 : h 0 = (1 - rho2 x0 x1) ^ 2 * ∑ j, ‖F x1 j‖ ^ 2 := by
      simp only [hhdef, hEdef, hUdef, hfdef, hsdef]; simp
    rw [e1, e2]
    exact key
  obtain ⟨r1, r2⟩ := sdt1 hh hh' hlm
  have hU0 : U 0 = ∑ j, ‖F x1 j‖ ^ 2 := by simp [hUdef, hf0]
  have hU'0 : U' 0 = ∑ j, 2 * ⟪F x1 j, b j⟫ := by simp [hU'def, hf0, hgz]
  have hE0 : E 0 = s ^ 2 := by simp [hEdef]
  have hE'0 : E' 0 = 2 * s * (-2 * d) := by simp [hE'def] <;> ring
  simp only [hh'def] at r1
  rw [hU0, hU'0, hE0, hE'0] at r1 r2
  rw [hf0, hgz] at r2
  constructor
  · linarith
  · linarith

/-- Algebra: from the two second-derivative-test facts to `s² q ≤ (24 d² + 4 s) u`. -/
theorem dir_alg (s d u p q : ℝ) (hs : 0 < s)
    (h1 : 2 * s * (-2 * d) * u + s ^ 2 * p = 0)
    (h2 : (8 * d ^ 2 - 4 * s) * u + 2 * (2 * s * (-2 * d)) * p + s ^ 2 * q ≤ 0) :
    s ^ 2 * q ≤ (24 * d ^ 2 + 4 * s) * u := by
  have hp : s * p = 4 * d * u := by
    have : s * (s * p - 4 * d * u) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have h3 : 2 * (2 * s * (-2 * d)) * p = -32 * d ^ 2 * u := by linear_combination (-8 * d) * hp
  nlinarith [h2, h3]

theorem bound_A_term {n : ℕ} (hn : 0 < n) (M : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j k, ‖A j k‖ ≤ M) (a b : Fin n → ℂ) :
    -(∑ j, ‖b j‖ ^ 2 + (n : ℝ) ^ 2 * M ^ 2 * ∑ j, ‖a j‖ ^ 2) ≤
      2 * ∑ j, ⟪a j, A.mulVec b j⟫ := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrow (j : Fin n) :
      -2 * ⟪a j, A.mulVec b j⟫ ≤
        ∑ k : Fin n, (‖b k‖ ^ 2 / (n : ℝ) + (n : ℝ) * M ^ 2 * ‖a j‖ ^ 2) := by
    have hnorm : ‖A.mulVec b j‖ ≤ ∑ k : Fin n, M * ‖b k‖ := by
      rw [Matrix.mulVec_apply_eq_sum]
      calc
        ‖∑ k : Fin n, A j k * b k‖ ≤ ∑ k : Fin n, ‖A j k * b k‖ :=
          norm_sum_le _ _
        _ ≤ ∑ k : Fin n, M * ‖b k‖ := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hA j k) (norm_nonneg _)
    calc
      -2 * ⟪a j, A.mulVec b j⟫ ≤ 2 * ‖a j‖ * ‖A.mulVec b j‖ := by
        have h := abs_real_inner_le_norm (a j) (A.mulVec b j)
        have h' := neg_abs_le (⟪a j, A.mulVec b j⟫)
        linarith
      _ ≤ 2 * ‖a j‖ * (∑ k : Fin n, M * ‖b k‖) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ∑ k : Fin n, 2 * M * ‖a j‖ * ‖b k‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ ∑ k : Fin n, (‖b k‖ ^ 2 / (n : ℝ) + (n : ℝ) * M ^ 2 * ‖a j‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk
        apply (mul_le_mul_iff_left₀ hnR).mp
        have hc := div_mul_cancel₀ (‖b k‖ ^ 2) (ne_of_gt hnR)
        nlinarith only [sq_nonneg (‖b k‖ - (n : ℝ) * M * ‖a j‖), hc]
  have hs := Finset.sum_le_sum fun (j : Fin n) (_ : j ∈ Finset.univ) => hrow j
  have he : (∑ j : Fin n, ∑ k : Fin n,
      (‖b k‖ ^ 2 / (n : ℝ) + (n : ℝ) * M ^ 2 * ‖a j‖ ^ 2)) =
      (∑ k : Fin n, ‖b k‖ ^ 2) + (n : ℝ) ^ 2 * M ^ 2 * ∑ j : Fin n, ‖a j‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [ne_of_gt hnR]
    <;> ring
  rw [he, ← Finset.mul_sum] at hs
  linarith

theorem bound_B_term {n : ℕ} (M : ℝ) (Bm : Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ j k, ‖Bm j k‖ ≤ M) (a : Fin n → ℂ) :
    -((n : ℝ) * |M| * ∑ j, ‖a j‖ ^ 2) ≤ ∑ j, ⟪a j, Bm.mulVec a j⟫ := by
  have hpoint (j k : Fin n) :
      -(|M| * ((‖a j‖ ^ 2 + ‖a k‖ ^ 2) / 2)) ≤
        ⟪a j, Bm j k * a k⟫ := by
    have hab : |⟪a j, Bm j k * a k⟫| ≤ |M| * (‖a j‖ * ‖a k‖) := by
      calc
        |⟪a j, Bm j k * a k⟫| ≤ ‖a j‖ * ‖Bm j k * a k‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖Bm j k‖ * (‖a j‖ * ‖a k‖) := by rw [norm_mul]; ring
        _ ≤ |M| * (‖a j‖ * ‖a k‖) :=
          mul_le_mul_of_nonneg_right ((hB j k).trans (le_abs_self M))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hs : ‖a j‖ * ‖a k‖ ≤ (‖a j‖ ^ 2 + ‖a k‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖a j‖ - ‖a k‖)]
    exact neg_le_of_abs_le (hab.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg M)))
  have hsum : (∑ j : Fin n, ∑ k : Fin n, (‖a j‖ ^ 2 + ‖a k‖ ^ 2)) =
      2 * (n : ℝ) * ∑ j, ‖a j‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  calc
    -((n : ℝ) * |M| * ∑ j, ‖a j‖ ^ 2) =
        ∑ j : Fin n, ∑ k : Fin n, -(|M| * ((‖a j‖ ^ 2 + ‖a k‖ ^ 2) / 2)) := by
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [hsum]
      ring
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, ⟪a j, Bm j k * a k⟫ := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpoint j k
    _ = ∑ j, ⟪a j, Bm.mulVec a j⟫ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mulVec_apply_eq_sum, inner_sum]

namespace CodexW34834

theorem bound {n : ℕ} (hn : 0 < n) (M : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j k, ‖A j k‖ ≤ M)
    (a b : Fin n → ℂ) :
    -((∑ j, ‖b j‖ ^ 2) + (n : ℝ) ^ 2 * M ^ 2 * ∑ j, ‖a j‖ ^ 2) ≤
      2 * ∑ j, ⟪a j, A.mulVec b j⟫ := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp (j k : Fin n) :
      -((n : ℝ) ^ 2 * M ^ 2 * ‖a j‖ ^ 2 + ‖b k‖ ^ 2) ≤
        2 * (n : ℝ) * ⟪a j, A j k * b k⟫ := by
    have hnorm : ‖a j‖ * ‖A j k * b k‖ ≤ ‖a j‖ * M * ‖b k‖ := by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hA j k) (norm_nonneg _)) (norm_nonneg _)
    have hi := (abs_real_inner_le_norm (a j) (A j k * b k)).trans hnorm
    have hlo := (neg_le_abs (⟪a j, A j k * b k⟫ : ℝ)).trans hi
    have hm := mul_le_mul_of_nonneg_left hlo hnR.le
    nlinarith [sq_nonneg ((n : ℝ) * M * ‖a j‖ - ‖b k‖)]
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hp j k
  have ht : -((n : ℝ) * ((∑ j, ‖b j‖ ^ 2) +
      (n : ℝ) ^ 2 * M ^ 2 * ∑ j, ‖a j‖ ^ 2)) ≤
      (n : ℝ) * (2 * ∑ j, ⟪a j, A.mulVec b j⟫) := by
    calc
      _ = ∑ j, ∑ k, -((n : ℝ) ^ 2 * M ^ 2 * ‖a j‖ ^ 2 + ‖b k‖ ^ 2) := by
        simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc, ← Finset.mul_sum]
        ring
      _ ≤ ∑ j, ∑ k, 2 * (n : ℝ) * ⟪a j, A j k * b k⟫ := hs
      _ = _ := by
        simp only [Matrix.mulVec_apply_eq_sum, inner_sum, ← Finset.mul_sum]
        ring
  nlinarith

end CodexW34834

theorem pde_lower {m n : ℕ} (hn : 0 < n) (MA MB : ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (Bm : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j k, ‖A i j k‖ ≤ MA) (hB : ∀ j k, ‖Bm j k‖ ≤ MB)
    (a : Fin n → ℂ) (b c : Fin m → Fin n → ℂ)
    (hpde : ∑ i, c i = ∑ i, (A i).mulVec (b i) + Bm.mulVec a +
      ((∑ j, ‖a j‖ ^ 2 : ℝ) : ℂ) • a) :
    2 * (∑ j, ‖a j‖ ^ 2) ^ 2 -
        ((m : ℝ) * (n : ℝ) ^ 2 * MA ^ 2 + 2 * (n : ℝ) * |MB|) * ∑ j, ‖a j‖ ^ 2 ≤
      ∑ i, ∑ j, 2 * (⟪a j, c i j⟫ + ⟪b i j, b i j⟫) := by
  have hc (j : Fin n) :
      (∑ i, c i j) = (∑ i, (A i).mulVec (b i) j) + Bm.mulVec a j +
        ((∑ k, ‖a k‖ ^ 2 : ℝ) : ℂ) * a j := by
    have h := congrFun hpde j
    simpa only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hi (j : Fin n) :
      (∑ i, ⟪a j, c i j⟫) =
        (∑ i, ⟪a j, (A i).mulVec (b i) j⟫) + ⟪a j, Bm.mulVec a j⟫ +
          (∑ k, ‖a k‖ ^ 2) * ‖a j‖ ^ 2 := by
    rw [← inner_sum, hc]
    rw [inner_add_right, inner_add_right, inner_sum,
      ← Complex.real_smul, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have he : (∑ i, ∑ j, 2 * (⟪a j, c i j⟫ + ⟪b i j, b i j⟫)) =
      (∑ i, 2 * ∑ j, ⟪a j, (A i).mulVec (b i) j⟫) +
        2 * (∑ j, ⟪a j, Bm.mulVec a j⟫) +
        2 * (∑ j, ‖a j‖ ^ 2) ^ 2 + 2 * ∑ i, ∑ j, ‖b i j‖ ^ 2 := by
    simp only [real_inner_self_eq_norm_sq, mul_add, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => ⟪a j, c i j⟫)]
    simp_rw [hi]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => ⟪a j, (A i).mulVec (b i) j⟫)]
    ring
  have hAs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    CodexW34834.bound hn MA (A i) (hA i) a (b i)
  have hAt : -((∑ i, ∑ j, ‖b i j‖ ^ 2) +
      (m : ℝ) * (n : ℝ) ^ 2 * MA ^ 2 * ∑ j, ‖a j‖ ^ 2) ≤
      ∑ i, 2 * ∑ j, ⟪a j, (A i).mulVec (b i) j⟫ := by
    simpa only [Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_assoc] using hAs
  have hBt := bound_B_term MB Bm hB a
  have hb : 0 ≤ ∑ i, ∑ j, ‖b i j‖ ^ 2 := by positivity
  rw [he]
  nlinarith

/-- Final algebra at the maximum point. -/
theorem final_alg (m K s u Q : ℝ) (hm : 0 ≤ m) (hK : 0 ≤ K) (hs : 0 < s) (hs1 : s ≤ 1)
    (hu : 0 ≤ u) (hlow : 2 * u ^ 2 - K * u ≤ Q)
    (hup : s ^ 2 * Q ≤ (24 * (1 - s) + 4 * m * s) * u) :
    s ^ 2 * u ≤ K / 2 + 12 + 2 * m := by
  rcases hu.lt_or_eq with hu' | hu'
  · have hs2 : 0 < s ^ 2 := by positivity
    have h1 : s ^ 2 * (2 * u ^ 2 - K * u) ≤ (24 * (1 - s) + 4 * m * s) * u :=
      le_trans (mul_le_mul_of_nonneg_left hlow hs2.le) hup
    have h2 : s ^ 2 * (2 * u - K) ≤ 24 * (1 - s) + 4 * m * s := by
      have : (s ^ 2 * (2 * u - K)) * u ≤ (24 * (1 - s) + 4 * m * s) * u := by nlinarith
      exact le_of_mul_le_mul_right this hu'
    have h3 : s ^ 2 ≤ 1 := by nlinarith
    have h4 : 24 * (1 - s) + 4 * m * s ≤ 24 + 4 * m := by nlinarith
    nlinarith
  · subst hu'
    (try simp)
    positivity

theorem key_bound {m n : ℕ} (hn : 0 < n)
    (A : Fin m → (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (B : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℂ) (MA MB : ℝ)
    (hA : ∀ i x j k, ‖A i x j k‖ ≤ MA) (hB : ∀ x j k, ‖B x j k‖ ≤ MB)
    (F : (Fin m → ℝ) → (Fin n → ℂ)) (hF : OMA.S_mo_243197.IsVectorPoissonSol A B F)
    (x0 : Fin m → ℝ) :
    ∑ j, ‖F x0 j‖ ^ 2 ≤
      ((m : ℝ) * (n : ℝ) ^ 2 * MA ^ 2 + 2 * (n : ℝ) * |MB|) / 2 + 12 + 2 * m := by
  classical
  let ψ : (Fin m → ℝ) → ℝ := fun y =>
    (1 - rho2 x0 y) ^ 2 * ∑ j, ‖F y j‖ ^ 2
  have hc : Continuous ψ := by
    apply Continuous.mul
    · exact (continuous_const.sub (rho2_cont x0)).pow 2
    · apply continuous_finset_sum
      intro j hj
      exact ((continuous_apply j).comp hF.1.continuous).norm.pow 2
  have hx0 : rho2 x0 x0 ≤ 1 := by simp [rho2]
  obtain ⟨x1, hx1, hmax⟩ := (ball_compact x0).exists_isMaxOn
    ⟨x0, hx0⟩ hc.continuousOn
  have hstart : (∑ j, ‖F x0 j‖ ^ 2) ≤ ψ x1 := by
    simpa [ψ, rho2] using hmax hx0
  let s : ℝ := 1 - rho2 x0 x1
  let u : ℝ := ∑ j, ‖F x1 j‖ ^ 2
  let b : Fin m → Fin n → ℂ := fun i => fderiv ℝ F x1 (Pi.single i 1)
  let c : Fin m → Fin n → ℂ := fun i =>
    fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) x1 (Pi.single i 1)
  let q : Fin m → ℝ := fun i =>
    ∑ j, 2 * (⟪F x1 j, c i j⟫ + ⟪b i j, b i j⟫)
  let K : ℝ := (m : ℝ) * (n : ℝ) ^ 2 * MA ^ 2 + 2 * (n : ℝ) * |MB|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hs0 : 0 ≤ s := sub_nonneg.mpr hx1
  have hr : 0 ≤ rho2 x0 x1 := by unfold rho2; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  change (∑ j, ‖F x0 j‖ ^ 2) ≤ K / 2 + 12 + 2 * m
  change (∑ j, ‖F x0 j‖ ^ 2) ≤ s ^ 2 * u at hstart
  rcases eq_or_lt_of_le hs0 with hs | hs
  · rw [← hs] at hstart
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at hstart
    exact hstart.trans (by positivity)
  have hdir : ∀ i, s ^ 2 * q i ≤ (24 * (x1 i - x0 i) ^ 2 + 4 * s) * u := by
    intro i
    have hd := dir_raw hF.1 x0 x1 hs (fun y hy => hmax hy) i
    exact dir_alg s (x1 i - x0 i) u _ (q i) hs hd.1 hd.2
  have hup : s ^ 2 * (∑ i, q i) ≤ (24 * (1 - s) + 4 * (m : ℝ) * s) * u := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdir i)
    rw [← Finset.mul_sum] at hh
    have he : (∑ i, (24 * (x1 i - x0 i) ^ 2 + 4 * s) * u) =
        (24 * (1 - s) + 4 * (m : ℝ) * s) * u := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [s, rho2]
      ring
    exact he ▸ hh
  have hpde : (∑ i, c i) = (∑ i, (A i x1).mulVec (b i)) +
      (B x1).mulVec (F x1) + (u : ℂ) • F x1 := by
    have hh := hF.2 x1
    change -(∑ i, c i) + (∑ i, (A i x1).mulVec (b i)) +
      (B x1).mulVec (F x1) + (u : ℂ) • F x1 = 0 at hh
    linear_combination -hh
  have hlow : 2 * u ^ 2 - K * u ≤ ∑ i, q i := by
    exact pde_lower hn MA MB (fun i => A i x1) (B x1)
      (fun i j k => hA i x1 j k) (hB x1) (F x1) b c hpde
  exact hstart.trans (final_alg m K s u (∑ i, q i)
    (Nat.cast_nonneg m) hK hs hs1 hu hlow hup)

end OMAProofMo243197

theorem OMA.solution : type_of% @OMA.S_mo_243197.main := by
  intro m n A B _ _ _ _ hA hB
  obtain ⟨MA, hMA⟩ := hA
  obtain ⟨MB, hMB⟩ := hB
  refine ⟨((m : ℝ) * (n : ℝ) ^ 2 * MA ^ 2 + 2 * (n : ℝ) * |MB|) / 2 + 12 + 2 * m, ?_⟩
  intro F hF x
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    show ∑ j : Fin 0, ‖F x j‖ ^ 2 ≤ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · exact OMAProofMo243197.key_bound hn A B MA MB hMA hMB F hF x
