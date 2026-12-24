import OMAStatements.S_mo_344742
import Mathlib

-- Problem: mo-344742
-- Upstream: https://mathoverflow.net/questions/344742
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.aux_low (A B t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (cs : t*B ≤ (1-t)*A) : (A+B)/4 ≤ A*(1+t) + B*(1-3*t) := by
  rcases le_total t (1/4) with h | h
  · have h1 := mul_nonneg hB (sub_nonneg.2 h)
    have h2 := mul_nonneg hA ht
    linarith
  · have h3 : 0 ≤ t*((A*(1+t)+B*(1-3*t)) - (A+B)/4) := by
      have h5 : 0 ≤ (3*t-3/4)*((1-t)*A - t*B) :=
        mul_nonneg (by linarith) (by linarith)
      have h6 := mul_nonneg hA (sq_nonneg (t-3/8))
      have h7 : t*((A*(1+t)+B*(1-3*t)) - (A+B)/4)
        = (3*t-3/4)*((1-t)*A - t*B) + 4*(A*(t-3/8)^2) + 3/16*A := by ring
      rw [h7]; linarith
    have := nonneg_of_mul_nonneg_right h3 (by linarith)
    linarith

theorem OMA.aux_core(p0 p1 p2 v0 v1 v2 X0 X1 X2 Y0 Y1 Y2 : ℝ)
    (hp : p0^2+p1^2+p2^2 = 1) (hv : v0^2+v1^2+v2^2 = 1)
    (hX : p0*X0+p1*X1+p2*X2 = 0)
    (hY : p0*Y0+p1*Y1+p2*Y2 + (v0*X0+v1*X1+v2*X2) = 0)
    (e0 : X0 - (X2*v0+p2*Y0+X0*v2+p0*Y2)/100 = 0)
    (e1 : X1 - (X2*v1+p2*Y1+X1*v2+p1*Y2)/100 = 0)
    (e2 : X2*p0+p2*X0+Y0/100 = 0)
    (e3 : X2*p1+p2*X1+Y1/100 = 0) :
    X0 = 0 ∧ X1 = 0 ∧ X2 = 0 ∧ Y0 = 0 ∧ Y1 = 0 ∧ Y2 = 0 := by
  have key : X0^2+X1^2+(p2*X0+X2*p0)^2+(p2*X1+X2*p1)^2
      = (2*X2*(v0*X0+v1*X1)+v2*X2^2+v2*(X0^2+X1^2))/100 := by
    linear_combination X0*e0+X1*e1+(p2*X0+X2*p0)*e2+(p2*X1+X2*p1)*e3 - X2/100*hY + Y2/100*hX
  have lhs : X0^2+X1^2+(p2*X0+X2*p0)^2+(p2*X1+X2*p1)^2
      = (X0^2+X1^2)*(1+p2^2) + X2^2*(1-3*p2^2) := by
    linear_combination 2*p2*X2*hX + X2^2*hp
  have cs : p2^2*X2^2 ≤ (1-p2^2)*(X0^2+X1^2) := by
    have h1 : p2^2*X2^2 = (p0*X0+p1*X1)^2 := by
      linear_combination (p2*X2 - (p0*X0+p1*X1))*hX
    have h2 : 1-p2^2 = p0^2+p1^2 := by linarith
    have h3 := sq_nonneg (p0*X1-p1*X0)
    rw [h1, h2]; linarith only [h3]
  have hv2 : v2 ≤ 1 := by
    have h3 := sq_nonneg v0
    have h4 := sq_nonneg v1
    have h5 := sq_nonneg (v2-1)
    linarith only [h3, h4, h5, hv]
  have rhs : 2*X2*(v0*X0+v1*X1)+v2*X2^2+v2*(X0^2+X1^2) ≤ 2*(X0^2+X1^2+X2^2) := by
    have h1 : (v0*X0+v1*X1)^2 ≤ X0^2+X1^2 := by
      have h3 : (v0*X0+v1*X1)^2 + (v0*X1-v1*X0)^2 + v2^2*(X0^2+X1^2) = X0^2+X1^2 := by
        linear_combination (X0^2+X1^2)*hv
      have h4 := sq_nonneg (v0*X1-v1*X0)
      have h5 := mul_nonneg (sq_nonneg v2) (add_nonneg (sq_nonneg X0) (sq_nonneg X1))
      linarith only [h3, h4, h5]
    have h2 := mul_nonneg (sub_nonneg.2 hv2) (add_nonneg (add_nonneg (sq_nonneg X0) (sq_nonneg X1)) (sq_nonneg X2))
    have h6 := sq_nonneg (X2-(v0*X0+v1*X1))
    linarith only [h1, h2, h6]
  have low : (X0^2+X1^2+X2^2)/4 ≤ (X0^2+X1^2)*(1+p2^2) + X2^2*(1-3*p2^2) := by
    exact OMA.aux_low _ _ _ (by positivity) (by positivity) (by positivity) cs
  have hz : X0^2+X1^2+X2^2 ≤ 0 := by
    rw [← lhs, key] at low
    linarith only [low, rhs]
  have g0 := sq_nonneg X0
  have g1 := sq_nonneg X1
  have g2 := sq_nonneg X2
  have x0 : X0 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith only [hz, g1, g2]) g0)
  have x1 : X1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith only [hz, g0, g2]) g1)
  have x2 : X2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith only [hz, g0, g1]) g2)
  clear g0 g1 g2 hz low rhs cs lhs key hv2
  subst x0 x1 x2
  have y0 : Y0 = 0 := by linarith
  have y1 : Y1 = 0 := by linarith
  subst y0 y1
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  linear_combination (-Y2)*hp - 100*p0*e0 - 100*p1*e1 + p2*hY

theorem OMA.aux_q (a b c d x y z w : ℝ) (hq : a^2+b^2+c^2+d^2 = 1)
    (ho : a*x+b*y+c*z+d*w = 0)
    (p0 : 2*(a*x+b*y-c*z-d*w) = 0)
    (p1 : 2*(b*z+c*y+a*w+d*x) = 0)
    (p2 : 2*(b*w+d*y-a*z-c*x) = 0)
    (v0 : 2*(b*z+c*y-a*w-d*x) = 0)
    (v1 : 2*(a*x-b*y+c*z-d*w) = 0)
    (v2 : 2*(c*w+d*z+a*y+b*x) = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have k1 : b*w+d*y+a*z+c*x = 0 := by
    have A0 : 2*(b*w+d*y+a*z+c*x)*(a^2+b^2+c^2+d^2) + 2*(2*(b*d+a*c))*(a*x+b*y+c*z+d*w)
      = 2*(b*z+c*y+a*w+d*x)*(2*(c*d+a*b)) + 2*(b*c+a*d)*(2*(c*w+d*z+a*y+b*x))
        - 2*(b*w+d*y-a*z-c*x)*(a^2-b^2+c^2-d^2) - 2*(b*d-a*c)*(2*(a*x-b*y+c*z-d*w)) := by ring
    rw [hq, ho, p1, p2, v1, v2] at A0
    linarith
  have k2 : c*w+d*z-a*y-b*x = 0 := by
    have A0 : 2*(c*w+d*z-a*y-b*x)*(a^2+b^2+c^2+d^2) + 2*(2*(c*d-a*b))*(a*x+b*y+c*z+d*w)
      = 2*(b*w+d*y-a*z-c*x)*(2*(b*c-a*d)) + 2*(b*d-a*c)*(2*(b*z+c*y-a*w-d*x))
        - 2*(a*x+b*y-c*z-d*w)*(2*(c*d+a*b)) - (a^2+b^2-c^2-d^2)*(2*(c*w+d*z+a*y+b*x)) := by ring
    rw [hq, ho, p0, p2, v0, v2] at A0
    linarith
  have k3 : a*x-b*y-c*z+d*w = 0 := by
    have A0 : 2*(a*x-b*y-c*z+d*w)*(a^2+b^2+c^2+d^2) + 2*(a^2-b^2-c^2+d^2)*(a*x+b*y+c*z+d*w)
      = 2*(a*x+b*y-c*z-d*w)*(a^2-b^2+c^2-d^2) + (a^2+b^2-c^2-d^2)*(2*(a*x-b*y+c*z-d*w))
        - 2*(b*z+c*y+a*w+d*x)*(2*(b*c-a*d)) - 2*(b*c+a*d)*(2*(b*z+c*y-a*w-d*x)) := by ring
    rw [hq, ho, p0, p1, v0, v1] at A0
    linarith
  have s0 : a*x = 0 := by linarith
  have s1 : b*y = 0 := by linarith
  have s2 : c*z = 0 := by linarith
  have s3 : d*w = 0 := by linarith
  have ab : a*y+b*x = 0 := by linarith
  have ac : a*z+c*x = 0 := by linarith
  have ad : a*w+d*x = 0 := by linarith
  have bc : b*z+c*y = 0 := by linarith
  have bd : b*w+d*y = 0 := by linarith
  have cd : c*w+d*z = 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-x)*hq + a*s0 + b*ab + c*ac + d*ad - a*s1 - a*s2 - a*s3
  · linear_combination (-y)*hq + b*s1 + a*ab + c*bc + d*bd - b*s0 - b*s2 - b*s3
  · linear_combination (-z)*hq + c*s2 + a*ac + b*bc + d*cd - c*s0 - c*s1 - c*s3
  · linear_combination (-w)*hq + d*s3 + a*ad + b*bd + c*cd - d*s0 - d*s1 - d*s2

theorem OMA.aux_c (t s : ℝ) (z w u y : ℂ) (h : t ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0)
    (ho : t = 0 ∨ z ≠ 0 ∨ w ≠ 0 ∨ s = 0)
    (h1 : (t:ℂ)*u + s*z = 0) (h2 : (t:ℂ)*y + s*w + z*u = 0)
    (h3 : z*y+w*u = 0) (h4 : w*y = 0) : s = 0 ∧ u = 0 ∧ y = 0 := by
  by_cases hw : w = 0
  · subst hw
    by_cases hz : z = 0
    · subst hz
      have ht : t ≠ 0 := by simpa using h
      have hs : s = 0 := by simpa [ht] using ho
      have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
      subst hs
      simp_all
    · have hy : y = 0 := by simpa [hz] using h3
      subst hy
      have hu : u = 0 := by simpa [hz] using h2
      subst hu
      simpa [hz] using h1
  · have hy : y = 0 := by simpa [hw] using h4
    subst hy
    have hu : u = 0 := by simpa [hw] using h3
    subst hu
    simpa [hw] using h2

theorem OMA.aux_line {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
  have := ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)
  simpa using this

theorem OMA.aux_comp {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x v : Fin n → ℝ)
    (h : deriv (fun t : ℝ => f (x + t • v)) 0 = 0) (i : Fin m) :
    HasDerivAt (fun t : ℝ => f (x + t • v) i) 0 0 := by
  have hd : DifferentiableAt ℝ (fun t : ℝ => f (x + t • v)) 0 := by
    have h1 : Differentiable ℝ f := hf.differentiable (by simp)
    have h2 : Differentiable ℝ (fun t : ℝ => x + t • v) := by fun_prop
    exact (h1.comp h2) 0
  have := hd.hasDerivAt
  rw [h] at this
  exact (hasDerivAt_pi.1 this) i

open OMA.S_mo_344742 in
theorem OMA.aux3 : IsCoverImmersion (n := 3) immersion3 := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) immersion3 := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [immersion3, firstColumn, secondColumn] <;> fun_prop
  refine ⟨hc, ?_, ?_⟩
  · intro x
    simp [immersion3, firstColumn, secondColumn]
  · intro q u hq ho hd
    have H := OMA.aux_comp _ hc q u hd
    have h := OMA.aux_line q u
    change ∑ i : Fin 4, q i * q i = 1 at hq
    change ∑ i : Fin 4, q i * u i = 0 at ho
    rw [Fin.sum_univ_four] at hq ho
    have P0 : HasDerivAt (fun t : ℝ => firstColumn (q + t • u) 0)
        (2*(q 0*u 0+q 1*u 1-q 2*u 2-q 3*u 3)) 0 :=
      ((((h 0).pow 2).add ((h 1).pow 2)).sub ((h 2).pow 2)).sub ((h 3).pow 2)
        |>.congr_deriv (by simp; ring)
    have P1 : HasDerivAt (fun t : ℝ => firstColumn (q + t • u) 1)
        (2*(q 1*u 2+q 2*u 1+q 0*u 3+q 3*u 0)) 0 :=
      ((((h 1).mul (h 2)).add ((h 0).mul (h 3))).const_mul 2)
        |>.congr_deriv (by simp; ring)
    have P2 : HasDerivAt (fun t : ℝ => firstColumn (q + t • u) 2)
        (2*(q 1*u 3+q 3*u 1-q 0*u 2-q 2*u 0)) 0 :=
      ((((h 1).mul (h 3)).sub ((h 0).mul (h 2))).const_mul 2)
        |>.congr_deriv (by simp; ring)
    have V0 : HasDerivAt (fun t : ℝ => secondColumn (q + t • u) 0)
        (2*(q 1*u 2+q 2*u 1-q 0*u 3-q 3*u 0)) 0 :=
      ((((h 1).mul (h 2)).sub ((h 0).mul (h 3))).const_mul 2)
        |>.congr_deriv (by simp; ring)
    have V1 : HasDerivAt (fun t : ℝ => secondColumn (q + t • u) 1)
        (2*(q 0*u 0-q 1*u 1+q 2*u 2-q 3*u 3)) 0 :=
      ((((h 0).pow 2).sub ((h 1).pow 2)).add ((h 2).pow 2)).sub ((h 3).pow 2)
        |>.congr_deriv (by simp; ring)
    have V2 : HasDerivAt (fun t : ℝ => secondColumn (q + t • u) 2)
        (2*(q 2*u 3+q 3*u 2+q 0*u 1+q 1*u 0)) 0 :=
      ((((h 2).mul (h 3)).add ((h 0).mul (h 1))).const_mul 2)
        |>.congr_deriv (by simp; ring)
    have e0 := (P0.sub (((P2.mul V0).add (P0.mul V2)).div_const 100)).unique (H 0)
    have e1 := (P1.sub (((P2.mul V1).add (P1.mul V2)).div_const 100)).unique (H 1)
    have e2 := ((P2.mul P0).add (V0.div_const 100)).unique (H 2)
    have e3 := ((P2.mul P1).add (V1.div_const 100)).unique (H 3)
    simp only [zero_smul, add_zero] at e0 e1 e2 e3
    have hq' : q 0^2+q 1^2+q 2^2+q 3^2 = 1 := by linarith
    have f1 : firstColumn q 0^2 + firstColumn q 1^2 + firstColumn q 2^2 = 1 := by
      simp [firstColumn]
      linear_combination (q 0^2+q 1^2+q 2^2+q 3^2+1)*hq'
    have f2 : secondColumn q 0^2 + secondColumn q 1^2 + secondColumn q 2^2 = 1 := by
      simp [secondColumn]
      linear_combination (q 0^2+q 1^2+q 2^2+q 3^2+1)*hq'
    have f3 : firstColumn q 0 * (2*(q 0*u 0+q 1*u 1-q 2*u 2-q 3*u 3))
        + firstColumn q 1 * (2*(q 1*u 2+q 2*u 1+q 0*u 3+q 3*u 0))
        + firstColumn q 2 * (2*(q 1*u 3+q 3*u 1-q 0*u 2-q 2*u 0)) = 0 := by
      simp [firstColumn]
      linear_combination 2*(q 0^2+q 1^2+q 2^2+q 3^2)*ho
    have f4 : firstColumn q 0 * (2*(q 1*u 2+q 2*u 1-q 0*u 3-q 3*u 0))
        + firstColumn q 1 * (2*(q 0*u 0-q 1*u 1+q 2*u 2-q 3*u 3))
        + firstColumn q 2 * (2*(q 2*u 3+q 3*u 2+q 0*u 1+q 1*u 0))
        + (secondColumn q 0 * (2*(q 0*u 0+q 1*u 1-q 2*u 2-q 3*u 3))
        + secondColumn q 1 * (2*(q 1*u 2+q 2*u 1+q 0*u 3+q 3*u 0))
        + secondColumn q 2 * (2*(q 1*u 3+q 3*u 1-q 0*u 2-q 2*u 0))) = 0 := by
      simp [firstColumn, secondColumn]
      ring
    obtain ⟨a0, a1, a2, b0, b1, b2⟩ := OMA.aux_core _ _ _ _ _ _ _ _ _ _ _ _ f1 f2 f3 f4
      (by linear_combination e0) (by linear_combination e1)
      (by linear_combination e2) (by linear_combination e3)
    obtain ⟨c0, c1, c2, c3⟩ := OMA.aux_q _ _ _ _ _ _ _ _ hq' ho a0 a1 a2 b0 b1 b2
    ext i
    fin_cases i <;> simpa

open OMA.S_mo_344742 in
theorem OMA.aux4 : IsCoverImmersion (n := 4) immersion4 := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) immersion4 := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [immersion4] <;> fun_prop
  refine ⟨hc, ?_, ?_⟩
  · intro x
    simp [immersion4]
  · intro x v hx ho hd
    have H := OMA.aux_comp _ hc x v hd
    have h := OMA.aux_line x v
    change ∑ i : Fin 5, x i * x i = 1 at hx
    change ∑ i : Fin 5, x i * v i = 0 at ho
    rw [Fin.sum_univ_five] at hx ho
    have e0 := (((h 0).const_mul 2).mul (h 1)).unique (H 0)
    have e1 := (((h 0).const_mul 2).mul (h 2)).unique (H 1)
    have e2 := ((((h 1).pow 2).sub ((h 2).pow 2)).add (((h 0).const_mul 2).mul (h 3))).unique (H 2)
    have e3 := ((((h 1).const_mul 2).mul (h 2)).add (((h 0).const_mul 2).mul (h 4))).unique (H 3)
    have e4 := ((((h 1).mul (h 3)).sub ((h 2).mul (h 4))).const_mul 2).unique (H 4)
    have e5 := ((((h 1).mul (h 4)).add ((h 2).mul (h 3))).const_mul 2).unique (H 5)
    have e6 := (((h 3).pow 2).sub ((h 4).pow 2)).unique (H 6)
    have e7 := (((h 3).const_mul 2).mul (h 4)).unique (H 7)
    simp only [zero_smul, add_zero] at e0 e1 e2 e3 e4 e5 e6 e7
    norm_num at e2 e6
    have nz : x 0 ≠ 0 ∨ (⟨x 1, x 2⟩ : ℂ) ≠ 0 ∨ (⟨x 3, x 4⟩ : ℂ) ≠ 0 := by
      by_contra hh
      simp only [not_or, not_not, Complex.ext_iff, Complex.zero_re, Complex.zero_im] at hh
      obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := hh
      simp [h0, h1, h2, h3, h4] at hx
    have nz2 : x 0 = 0 ∨ (⟨x 1, x 2⟩ : ℂ) ≠ 0 ∨ (⟨x 3, x 4⟩ : ℂ) ≠ 0 ∨ v 0 = 0 := by
      by_contra hh
      simp only [not_or, not_not, Complex.ext_iff, Complex.zero_re, Complex.zero_im] at hh
      obtain ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hh
      simp [h0, h1, h2, h3, h4, h5] at ho
    obtain ⟨r0, r1, r2⟩ := OMA.aux_c (x 0) (v 0) ⟨x 1, x 2⟩ ⟨x 3, x 4⟩ ⟨v 1, v 2⟩ ⟨v 3, v 4⟩ nz nz2
      (by apply Complex.ext <;> simp <;> linarith)
      (by apply Complex.ext <;> simp <;> linarith)
      (by apply Complex.ext <;> simp <;> linarith)
      (by apply Complex.ext <;> simp <;> linarith)
    simp only [Complex.ext_iff, Complex.zero_re, Complex.zero_im] at r1 r2
    ext i
    fin_cases i
    · simpa using r0
    · simpa using r1.1
    · simpa using r1.2
    · simpa using r2.1
    · simpa using r2.2

theorem OMA.solution : type_of% @OMA.S_mo_344742.main := by
  exact ⟨OMA.aux3, OMA.aux4⟩
