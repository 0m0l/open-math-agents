import OMAStatements.S_mo_478153
import Mathlib

open OMA.S_mo_478153

theorem OMA.solution : type_of% @OMA.S_mo_478153.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hitchin rank-2 commutator reduction to Δu = e^{2u} - |q|^2 e^{-2u}
    intro q u Δu
    have htr : (hitchinPhi q u).trace = 0 := by
      simp [hitchinPhi, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdet : (hitchinPhi q u).det = -q := by
      rw [Matrix.det_fin_two]; simp [hitchinPhi]
      rw [mul_assoc, ← Complex.exp_add]; simp
    have hcomm : hitchinPhi q u * (hitchinPhi q u).conjTranspose -
        (hitchinPhi q u).conjTranspose * hitchinPhi q u =
        Matrix.diagonal ![(Complex.normSq q * Real.exp (-2 * u) - Real.exp (2 * u) : ℂ),
          -((Complex.normSq q * Real.exp (-2 * u) - Real.exp (2 * u) : ℝ) : ℂ)] := by
      have hexp1 : Complex.exp (-(u : ℂ)) * Complex.exp (-(u : ℂ)) = Complex.exp (-(2 * (u : ℂ))) := by
        rw [← Complex.exp_add]; ring_nf
      have hexp2 : Complex.exp (u : ℂ) * Complex.exp (u : ℂ) = Complex.exp (2 * (u : ℂ)) := by
        rw [← Complex.exp_add]; ring_nf
      have hq : q * (starRingEnd ℂ) q = (Complex.normSq q : ℂ) := Complex.mul_conj q
      have hc1 : (starRingEnd ℂ) (Complex.exp (-(u : ℂ))) = Complex.exp (-(u : ℂ)) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.conj_ofReal]
      have hc2 : (starRingEnd ℂ) (Complex.exp (u : ℂ)) = Complex.exp (u : ℂ) := by
        rw [← Complex.ofReal_exp, Complex.conj_ofReal]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hitchinPhi, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Matrix.diagonal, hc1, hc2]
      · calc q * Complex.exp (-(u : ℂ)) * ((starRingEnd ℂ) q * Complex.exp (-(u : ℂ))) -
              Complex.exp (u : ℂ) * Complex.exp (u : ℂ)
            = (q * (starRingEnd ℂ) q) * (Complex.exp (-(u : ℂ)) * Complex.exp (-(u : ℂ))) -
              (Complex.exp (u : ℂ) * Complex.exp (u : ℂ)) := by ring
          _ = (Complex.normSq q : ℂ) * Complex.exp (-(2 * (u : ℂ))) - Complex.exp (2 * (u : ℂ)) := by
              rw [hq, hexp1, hexp2]
      · calc Complex.exp (u : ℂ) * Complex.exp (u : ℂ) -
              (starRingEnd ℂ) q * Complex.exp (-(u : ℂ)) * (q * Complex.exp (-(u : ℂ)))
            = (Complex.exp (u : ℂ) * Complex.exp (u : ℂ)) -
              (q * (starRingEnd ℂ) q) * (Complex.exp (-(u : ℂ)) * Complex.exp (-(u : ℂ))) := by ring
          _ = Complex.exp (2 * (u : ℂ)) - (Complex.normSq q : ℂ) * Complex.exp (-(2 * (u : ℂ))) := by
              rw [hq, hexp1, hexp2]
    have hiff : (Matrix.diagonal ![(Δu : ℂ), -(Δu : ℂ)] +
        (hitchinPhi q u * (hitchinPhi q u).conjTranspose -
          (hitchinPhi q u).conjTranspose * hitchinPhi q u) = 0) ↔
        Δu = Real.exp (2 * u) - Complex.normSq q * Real.exp (-2 * u) := by
      rw [hcomm]
      constructor
      · intro h
        have h00 := congrFun (congrFun h 0) 0
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply,
          Matrix.cons_val_zero] at h00
        have hr := congrArg Complex.re h00
        simp only [Complex.add_re, Complex.ofReal_re, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hr
        linarith
      · intro h
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal, h] <;> push_cast <;> ring
    exact ⟨htr, hdet, hcomm, hiff⟩
  · -- (2) Poincaré disk Liouville PDE Δu = e^{2u} and K = -1
    intro x y hdisk
    dsimp only
    have hd_all : ∀ a b : ℝ, a ^ 2 + b ^ 2 < 1 →
        HasDerivAt (fun t : ℝ => poincareU t b) (2 * a / (1 - (a ^ 2 + b ^ 2))) a := fun a b hab => by
      unfold poincareU
      have hpos : 0 < (1 - (a ^ 2 + b ^ 2)) / 2 := by linarith
      have hin : HasDerivAt (fun t : ℝ => (1 - (t ^ 2 + b ^ 2)) / 2) (-a) a := by
        have h := (((hasDerivAt_pow 2 a).add_const (b ^ 2)).const_sub 1).div_const 2
        have hval : -((2 : ℕ) * a ^ (2 - 1)) / 2 = -a := by norm_num; ring
        rwa [hval] at h
      have hlog := (hin.log hpos.ne').fun_neg
      have hval : -(-a / ((1 - (a ^ 2 + b ^ 2)) / 2)) = 2 * a / (1 - (a ^ 2 + b ^ 2)) := by
        field_simp [(show 1 - (a ^ 2 + b ^ 2) ≠ 0 by linarith)]
      rwa [hval] at hlog
    have huxx : deriv (fun s => deriv (fun t => poincareU t y) s) x =
        (2 * (1 - (x ^ 2 + y ^ 2)) + 4 * x ^ 2) / (1 - (x ^ 2 + y ^ 2)) ^ 2 := by
      have hev : (fun s => deriv (fun t => poincareU t y) s) =ᶠ[nhds x]
          fun s => 2 * s / (1 - (s ^ 2 + y ^ 2)) := by
        have hopen : IsOpen {s : ℝ | s ^ 2 + y ^ 2 < 1} :=
          isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const
        filter_upwards [hopen.mem_nhds hdisk] with s hs
        exact (hd_all s y hs).deriv
      have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
      have hden : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 + y ^ 2)) (-2 * x) x := by
        have h := ((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_sub 1
        have hval : -((2 : ℕ) * x ^ (2 - 1)) = -2 * x := by norm_num
        rwa [hval] at h
      have hq := hnum.fun_div hden (by linarith)
      rw [hev.deriv_eq, hq.deriv]; ring
    have hsym : ∀ a b : ℝ, poincareU a b = poincareU b a := fun a b => by
      unfold poincareU; congr 3; ring
    have huyy : deriv (fun s => deriv (fun t => poincareU x t) s) y =
        (2 * (1 - (x ^ 2 + y ^ 2)) + 4 * y ^ 2) / (1 - (x ^ 2 + y ^ 2)) ^ 2 := by
      have hev : (fun s => deriv (fun t => poincareU x t) s) =ᶠ[nhds y]
          fun s => 2 * s / (1 - (s ^ 2 + x ^ 2)) := by
        have hopen : IsOpen {s : ℝ | s ^ 2 + x ^ 2 < 1} :=
          isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const
        filter_upwards [hopen.mem_nhds (by linarith : y ^ 2 + x ^ 2 < 1)] with s hs
        have hfn : (fun t => poincareU x t) = fun t => poincareU t x := funext fun t => hsym x t
        rw [hfn]; exact (hd_all s x hs).deriv
      have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 y := by simpa using (hasDerivAt_id' y).const_mul 2
      have hden : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 + x ^ 2)) (-2 * y) y := by
        have h := ((hasDerivAt_pow 2 y).add_const (x ^ 2)).const_sub 1
        have hval : -((2 : ℕ) * y ^ (2 - 1)) = -2 * y := by norm_num
        rwa [hval] at h
      have hq := hnum.fun_div hden (by linarith)
      rw [hev.deriv_eq, hq.deriv]; ring
    have hexp : Real.exp (2 * poincareU x y) = 4 / (1 - (x ^ 2 + y ^ 2)) ^ 2 := by
      unfold poincareU
      have hpos : 0 < (1 - (x ^ 2 + y ^ 2)) / 2 := by linarith
      rw [show 2 * -Real.log ((1 - (x ^ 2 + y ^ 2)) / 2) =
          -(2 * Real.log ((1 - (x ^ 2 + y ^ 2)) / 2)) by ring, Real.exp_neg,
        show 2 * Real.log ((1 - (x ^ 2 + y ^ 2)) / 2) =
          ((2 : ℕ) : ℝ) * Real.log ((1 - (x ^ 2 + y ^ 2)) / 2) by norm_num,
        Real.exp_nat_mul, Real.exp_log hpos]
      field_simp [(show 1 - (x ^ 2 + y ^ 2) ≠ 0 by linarith)]; ring
    have hlap : deriv (fun s => deriv (fun t => poincareU t y) s) x +
        deriv (fun s => deriv (fun t => poincareU x t) s) y = Real.exp (2 * poincareU x y) := by
      rw [huxx, huyy, hexp]; field_simp [(show 1 - (x ^ 2 + y ^ 2) ≠ 0 by linarith)]; ring
    have hK : -(deriv (fun s => deriv (fun t => poincareU t y) s) x +
        deriv (fun s => deriv (fun t => poincareU x t) s) y) * Real.exp (-2 * poincareU x y) = -1 := by
      rw [hlap, show -Real.exp (2 * poincareU x y) * Real.exp (-2 * poincareU x y) =
          -(Real.exp (2 * poincareU x y) * Real.exp (-2 * poincareU x y)) by ring,
        ← Real.exp_add]; simp
    exact ⟨hlap, hK⟩
  · -- (3) Curvature pinching K = -1 + |q|^2 e^{-4u} ≥ -1
    intro q u
    dsimp only
    have hK : -(Real.exp (2 * u) - Complex.normSq q * Real.exp (-2 * u)) * Real.exp (-2 * u) =
        -1 + Complex.normSq q * Real.exp (-4 * u) := by
      have h1 : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-2 * u) * Real.exp (-2 * u) = Real.exp (-4 * u) := by
        rw [← Real.exp_add]; ring_nf
      calc -(Real.exp (2 * u) - Complex.normSq q * Real.exp (-2 * u)) * Real.exp (-2 * u)
          = -(Real.exp (2 * u) * Real.exp (-2 * u)) +
            Complex.normSq q * (Real.exp (-2 * u) * Real.exp (-2 * u)) := by ring
        _ = -1 + Complex.normSq q * Real.exp (-4 * u) := by rw [h1, h2]
    have hge : -1 ≤ -1 + Complex.normSq q * Real.exp (-4 * u) := by
      linarith [mul_nonneg (Complex.normSq_nonneg q) (Real.exp_pos (-4 * u)).le]
    have heq : (-1 + Complex.normSq q * Real.exp (-4 * u) = -1) ↔ q = 0 := by
      constructor
      · intro h
        have : Complex.normSq q * Real.exp (-4 * u) = 0 := by linarith
        exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (Real.exp_pos _).ne')
      · rintro rfl; simp
    have hlt : (-1 + Complex.normSq q * Real.exp (-4 * u) < 0) ↔ ‖q‖ < Real.exp (2 * u) := by
      rw [Complex.normSq_eq_norm_sq]
      have hpos : 0 < Real.exp (4 * u) := Real.exp_pos _
      have he4 : Real.exp (-4 * u) = (Real.exp (4 * u))⁻¹ := by rw [← Real.exp_neg]; ring_nf
      have hsq : Real.exp (2 * u) ^ 2 = Real.exp (4 * u) := by rw [sq, ← Real.exp_add]; ring_nf
      rw [he4]
      constructor
      · intro h
        have h1 : ‖q‖ ^ 2 < Real.exp (2 * u) ^ 2 := by
          rw [hsq]
          have : ‖q‖ ^ 2 * (Real.exp (4 * u))⁻¹ < 1 := by linarith
          have := mul_lt_mul_of_pos_right this hpos
          rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
        nlinarith [norm_nonneg q, Real.exp_pos (2 * u)]
      · intro h
        have h1 : ‖q‖ ^ 2 < Real.exp (4 * u) := by rw [← hsq]; nlinarith [norm_nonneg q]
        have := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hpos)
        rw [mul_inv_cancel₀ hpos.ne'] at this
        linarith
    rw [hK] at *
    exact ⟨rfl, hge, heq, hlt⟩
  · -- (4) Constant flat-torus solution u = (1/2) log ‖q‖
    intro q hq
    dsimp only
    have hnp : 0 < ‖q‖ := norm_pos_iff.mpr hq
    rw [show 2 * (Real.log ‖q‖ / 2) = Real.log ‖q‖ by ring,
      show -2 * (Real.log ‖q‖ / 2) = -Real.log ‖q‖ by ring,
      Real.exp_log hnp, Real.exp_neg, Real.exp_log hnp, Complex.normSq_eq_norm_sq]
    field_simp [hnp.ne']; ring
