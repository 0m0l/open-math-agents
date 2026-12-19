import OMAStatements.S_arxiv_2407_03464

/-!
Proof by explicit real and imaginary parts. Write `t = x + iy`.

Lemma 4.4: with `θ = πy ∈ (−π/2, 0)`, `a = πx`, `b = π(x − ζ)`,
`Im (sinh(πt) cosh(π(t − ζ))) = sin θ cos θ cosh(a + b) < 0`, and
`Re f'' = π cosh(πζ) · Im D / |D|² < 0`.

Lemma 5.3: with `φ = 2πy ∈ (−π, −π/2)`, `A = 2πx`, `c = cosh(2πσ) ≥ 1`,
`Re f'' = 2π Im(sinh(2πt) / (c + cosh(2πt)))`, whose numerator is
`sin φ (c cosh A + cos φ) < 0` since `cos φ > −1`.

In both cases `arg(−f'') ∈ (−π/2, π/2)` follows from `Re(−f'') > 0`
(`Complex.abs_arg_lt_pi_div_two_iff`).
-/

namespace OMA.P_arxiv_2407_03464

open OMA.S_arxiv_2407_03464 Complex

lemma sinh_parts (a θ : ℝ) :
    Complex.sinh ((a : ℂ) + (θ : ℂ) * I) =
      ((Real.sinh a * Real.cos θ : ℝ) : ℂ) + ((Real.cosh a * Real.sin θ : ℝ) : ℂ) * I := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  push_cast; ring

lemma cosh_parts (a θ : ℝ) :
    Complex.cosh ((a : ℂ) + (θ : ℂ) * I) =
      ((Real.cosh a * Real.cos θ : ℝ) : ℂ) + ((Real.sinh a * Real.sin θ : ℝ) : ℂ) * I := by
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  push_cast; ring

lemma arg_of_re {w : ℂ} (h : w.re < 0) :
    Complex.arg (-w) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have : |Complex.arg (-w)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp; linarith))
  exact ⟨by linarith [neg_abs_le (Complex.arg (-w))], lt_of_le_of_lt (le_abs_self _) this⟩

lemma partM (ζ : ℝ) (t : ℂ) (h1 : -1 / 2 < t.im) (h2 : t.im < 0) : (fppM ζ t).re < 0 := by
  set x := t.re
  set y := t.im
  have ht : t = (x : ℂ) + (y : ℂ) * I := (Complex.re_add_im t).symm
  set θ := Real.pi * y with hθ
  have hpi := Real.pi_pos
  have hθ1 : -(Real.pi / 2) < θ := by rw [hθ]; nlinarith
  have hθ2 : θ < 0 := by rw [hθ]; nlinarith
  have hsin : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ2 (by linarith)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ1, by linarith⟩
  have e1 : (Real.pi : ℂ) * t = ((Real.pi * x : ℝ) : ℂ) + (θ : ℂ) * I := by
    rw [ht, hθ]; push_cast; ring
  have e2 : (Real.pi : ℂ) * (t - ζ) = ((Real.pi * (x - ζ) : ℝ) : ℂ) + (θ : ℂ) * I := by
    rw [ht, hθ]; push_cast; ring
  set D := Complex.sinh ((Real.pi : ℂ) * t) * Complex.cosh ((Real.pi : ℂ) * (t - ζ)) with hD
  have hDim : D.im = Real.sin θ * Real.cos θ *
      (Real.sinh (Real.pi * x) * Real.sinh (Real.pi * (x - ζ)) +
        Real.cosh (Real.pi * x) * Real.cosh (Real.pi * (x - ζ))) := by
    rw [hD, e1, e2, sinh_parts, cosh_parts]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have hcoshsum : 0 < Real.sinh (Real.pi * x) * Real.sinh (Real.pi * (x - ζ)) +
      Real.cosh (Real.pi * x) * Real.cosh (Real.pi * (x - ζ)) := by
    rw [add_comm, ← Real.cosh_add]; exact Real.cosh_pos _
  have hDneg : D.im < 0 := by
    rw [hDim]
    have : Real.sin θ * Real.cos θ < 0 := mul_neg_of_neg_of_pos hsin hcos
    exact mul_neg_of_neg_of_pos this hcoshsum
  have hN : 0 < Complex.normSq D := by
    rw [Complex.normSq_apply]; nlinarith
  have hc : Complex.cosh ((Real.pi : ℂ) * ζ) = ((Real.cosh (Real.pi * ζ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cosh]; push_cast; ring_nf
  unfold fppM
  rw [← hD, hc, Complex.div_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  have hch := Real.cosh_pos (Real.pi * ζ)
  have : Real.pi * Real.cosh (Real.pi * ζ) * D.im / Complex.normSq D < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hpi hch) hDneg) hN
  have e : ((Real.pi * 0 - 0 * 1) * Real.cosh (Real.pi * ζ) -
      (Real.pi * 1 + 0 * 0) * 0) * D.re / Complex.normSq D +
      ((Real.pi * 0 - 0 * 1) * 0 + (Real.pi * 1 + 0 * 0) * Real.cosh (Real.pi * ζ)) * D.im /
        Complex.normSq D = Real.pi * Real.cosh (Real.pi * ζ) * D.im / Complex.normSq D := by
    ring
  linarith [e]

lemma partQ (σ : ℝ) (t : ℂ) (h1 : -1 / 2 < t.im) (h2 : t.im < -1 / 4) : (fppQ σ t).re < 0 := by
  set x := t.re
  set y := t.im
  have ht : t = (x : ℂ) + (y : ℂ) * I := (Complex.re_add_im t).symm
  set φ := 2 * Real.pi * y with hφ
  set A := 2 * Real.pi * x with hA
  have hpi := Real.pi_pos
  have hφ1 : -Real.pi < φ := by rw [hφ]; nlinarith
  have hφ2 : φ < -(Real.pi / 2) := by rw [hφ]; nlinarith
  have hsin : Real.sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hφ1
  have hcos : -1 < Real.cos φ := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : φ + Real.pi ≤ Real.pi)
      (by linarith : 0 < φ + Real.pi)
    rw [Real.cos_add_pi, Real.cos_zero] at h
    linarith
  set c := Real.cosh (2 * Real.pi * σ) with hc
  have hc1 : 1 ≤ c := Real.one_le_cosh _
  have hch1 : 1 ≤ Real.cosh A := Real.one_le_cosh _
  have e1 : 2 * (Real.pi : ℂ) * t = (A : ℂ) + (φ : ℂ) * I := by
    rw [ht, hφ, hA]; push_cast; ring
  have ec : Complex.cosh (2 * (Real.pi : ℂ) * σ) = (c : ℂ) := by
    rw [hc, Complex.ofReal_cosh]; push_cast; ring_nf
  set den := Complex.cosh (2 * (Real.pi : ℂ) * σ) + Complex.cosh (2 * (Real.pi : ℂ) * t) with hden
  set S := Complex.sinh (2 * (Real.pi : ℂ) * t) with hS
  have hdre : den.re = c + Real.cosh A * Real.cos φ := by
    rw [hden, ec, e1, cosh_parts]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hdim : den.im = Real.sinh A * Real.sin φ := by
    rw [hden, ec, e1, cosh_parts]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hSre : S.re = Real.sinh A * Real.cos φ := by
    rw [hS, e1, sinh_parts]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hSim : S.im = Real.cosh A * Real.sin φ := by
    rw [hS, e1, sinh_parts]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hid := Real.cosh_sq_sub_sinh_sq A
  have hnum : S.im * den.re - S.re * den.im = Real.sin φ * (c * Real.cosh A + Real.cos φ) := by
    rw [hSre, hSim, hdre, hdim]
    linear_combination Real.sin φ * Real.cos φ * hid
  have hpos : 0 < c * Real.cosh A + Real.cos φ := by nlinarith
  have hnumneg : S.im * den.re - S.re * den.im < 0 := by
    rw [hnum]; exact mul_neg_of_neg_of_pos hsin hpos
  have hN : 0 < Complex.normSq den := by
    rw [Complex.normSq_apply]
    by_contra hle
    push_neg at hle
    have h0 : den.re = 0 ∧ den.im = 0 := by
      constructor <;> nlinarith [mul_self_nonneg den.re, mul_self_nonneg den.im]
    rw [h0.1, h0.2] at hnumneg
    simp at hnumneg
  have hWim : (S / den).im < 0 := by
    rw [Complex.div_im]
    have : S.im * den.re / Complex.normSq den - S.re * den.im / Complex.normSq den =
        (S.im * den.re - S.re * den.im) / Complex.normSq den := by ring
    rw [this]
    exact div_neg_of_neg_of_pos hnumneg hN
  unfold fppQ
  rw [← hden, ← hS]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
  nlinarith

end OMA.P_arxiv_2407_03464

open OMA.S_arxiv_2407_03464 OMA.P_arxiv_2407_03464 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_03464.main := by
  refine ⟨fun ζ t h1 h2 => ?_, fun σ t h1 h2 => ?_⟩
  · have h := partM ζ t h1 h2
    exact ⟨h, arg_of_re h⟩
  · have h := partQ σ t h1 h2
    exact ⟨h, arg_of_re h⟩
