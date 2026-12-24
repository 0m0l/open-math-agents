import OMAStatements.S_mo_491955
import Mathlib

namespace OMA_H_S
open OMA.S_mo_491955 Topology

noncomputable def F (c e k : ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun y => c * Real.log ((1 + e * ((y 0)^2 + (y 1)^2)) / k)

lemma line (e : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => 1 + e * ((Function.update x i s 0)^2 + (Function.update x i s 1)^2))
      (e * (2 * Function.update x i t i)) t := by
  fin_cases i <;> simp [Function.update] <;>
    first
    | simpa using (((hasDerivAt_pow 2 t).add_const ((x 1)^2)).const_mul e)
    | simpa using (((hasDerivAt_pow 2 t).const_add ((x 0)^2)).const_mul e)

lemma d1 (c e k : ℝ) (hk : k ≠ 0) (x : Fin 2 → ℝ) (i : Fin 2)
    (h : 1 + e * ((x 0)^2 + (x 1)^2) ≠ 0) :
    pderiv i (F c e k) x = c * (2 * e * x i) / (1 + e * ((x 0)^2 + (x 1)^2)) := by
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have H := (((line e x i (x i)).div_const k).log (by rw [hx]; exact div_ne_zero h hk)).const_mul c
  unfold pderiv F
  rw [H.deriv, hx]
  field_simp

lemma d2 (c e k : ℝ) (hk : k ≠ 0) (x : Fin 2 → ℝ) (i j : Fin 2)
    (h : 1 + e * ((x 0)^2 + (x 1)^2) ≠ 0) :
    pderiv i (pderiv j (F c e k)) x = c * 2 * e *
      ((if i = j then 1 else 0) * (1 + e * ((x 0)^2 + (x 1)^2)) - x j * (2 * e * x i)) /
      (1 + e * ((x 0)^2 + (x 1)^2))^2 := by
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have L := line e x i (x i)
  have hev : ∀ᶠ s in 𝓝 (x i),
      1 + e * ((Function.update x i s 0)^2 + (Function.update x i s 1)^2) ≠ 0 :=
    L.continuousAt.eventually_ne (by rw [hx]; exact h)
  have E : (fun s => pderiv j (F c e k) (Function.update x i s)) =ᶠ[𝓝 (x i)]
      fun s => c * (2 * e * Function.update x i s j) /
        (1 + e * ((Function.update x i s 0)^2 + (Function.update x i s 1)^2)) :=
    hev.mono fun s hs => d1 c e k hk _ j hs
  have N : HasDerivAt (fun s => c * (2 * e * Function.update x i s j))
      (c * (2 * e * (if i = j then 1 else 0))) (x i) := by
    have : HasDerivAt (fun s => Function.update x i s j) (if i = j then (1:ℝ) else 0) (x i) := by
      by_cases hij : i = j
      · subst hij; simpa using hasDerivAt_id' (x i)
      · simp [hij, Function.update_of_ne (Ne.symm hij)]
        exact hasDerivAt_const _ _
    exact (this.const_mul (2*e)).const_mul c
  have Q := N.div L (by rw [hx]; exact h)
  change deriv (fun s => pderiv j (F c e k) (Function.update x i s)) (x i) = _
  rw [E.deriv_eq, show deriv (fun s => c * (2 * e * Function.update x i s j) /
        (1 + e * ((Function.update x i s 0)^2 + (Function.update x i s 1)^2))) (x i) = _ from Q.deriv, hx]
  ring

lemma curv (c e k : ℝ) (hk : k ≠ 0) (x : Fin 2 → ℝ)
    (h : 1 + e * ((x 0)^2 + (x 1)^2) ≠ 0) :
    confCurv (F c e k) x = -Real.exp (-2 * F c e k x) * (c * 4 * e / (1 + e * ((x 0)^2 + (x 1)^2))^2) := by
  unfold confCurv lapl2
  rw [d2 c e k hk x 0 0 h, d2 c e k hk x 1 1 h]
  simp only [if_true]
  ring

lemma htanh (t : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have hc := (Real.cosh_pos t).ne'
  have H := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  refine H.congr_deriv ?_
  rw [← Real.cosh_sq_sub_sinh_sq t]; ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_491955.main := by
  open OMA.S_mo_491955 OMA_H_S Topology in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x r2 u f
    have hu : u = F (-(1/2)) 1 1 := by
      funext y; simp [u, F, add_assoc]
    have hf : f = F (-1) 1 1 := by
      funext y; simp [f, F, add_assoc]
    have hp : (0:ℝ) < 1 + (x 0)^2 + (x 1)^2 := by positivity
    have h : 1 + 1 * ((x 0)^2 + (x 1)^2) ≠ 0 := by rw [one_mul, ← add_assoc]; exact hp.ne'
    have hE : Real.exp (2 * u x) = (1 + (x 0)^2 + (x 1)^2)⁻¹ := by
      have : 2 * u x = -Real.log (1 + (x 0)^2 + (x 1)^2) := by simp only [u]; ring
      rw [this, Real.exp_neg, Real.exp_log hp]
    have hE' : Real.exp (-2 * u x) = 1 + (x 0)^2 + (x 1)^2 := by
      rw [neg_mul, Real.exp_neg, hE, inv_inv]
    have hK : confCurv u x = 2 / (1 + r2) := by
      rw [hu, curv _ _ _ one_ne_zero x h, ← hu, hE']
      simp only [r2, one_mul, ← add_assoc]
      field_simp
      ring
    refine ⟨hK, ?_, ?_⟩
    · intro i j
      rw [hK, hE]
      unfold confHess confChristoffel
      rw [hu, hf]
      simp only [Fin.sum_univ_two, d1 _ _ _ one_ne_zero x _ h, d2 _ _ _ one_ne_zero x _ _ h]
      have h' : 1 + (x 0)^2 + (x 1)^2 ≠ 0 := hp.ne'
      fin_cases i <;> fin_cases j <;> simp [r2, ← add_assoc] <;> field_simp <;> ring
    · rw [hK, hE', hf, d1 _ _ _ one_ne_zero x 0 h, d1 _ _ _ one_ne_zero x 1 h]
      have h' : 1 + (x 0)^2 + (x 1)^2 ≠ 0 := hp.ne'
      simp only [r2, one_mul, ← add_assoc]
      field_simp
      ring
  · intro x uS
    have hu : uS = F (-1) 1 2 := by
      funext y; simp [uS, F, add_assoc]
    have hp : (0:ℝ) < 1 + (x 0)^2 + (x 1)^2 := by positivity
    have h : 1 + 1 * ((x 0)^2 + (x 1)^2) ≠ 0 := by rw [one_mul, ← add_assoc]; exact hp.ne'
    have hE : Real.exp (-2 * uS x) = ((1 + (x 0)^2 + (x 1)^2)/2)^2 := by
      have : -2 * uS x = (2:ℕ) * Real.log ((1 + (x 0)^2 + (x 1)^2)/2) := by
        simp only [uS]; push_cast; ring
      rw [this, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hu, curv _ _ _ two_ne_zero x h, ← hu, hE]
    have h' : 1 + (x 0)^2 + (x 1)^2 ≠ 0 := hp.ne'
    simp only [one_mul, ← add_assoc]
    field_simp
    ring
  · intro x hx uH
    have hu : uH = F (-1) (-1) 2 := by
      funext y
      simp only [uH, F]
      rw [show (1 - y 0 ^ 2 - y 1 ^ 2) = 1 + -1 * (y 0 ^ 2 + y 1 ^ 2) by ring]
      ring
    have hp : (0:ℝ) < 1 - (x 0)^2 - (x 1)^2 := by linarith
    have h : 1 + -1 * ((x 0)^2 + (x 1)^2) ≠ 0 := by
      intro h0; linarith
    have hE : Real.exp (-2 * uH x) = ((1 - (x 0)^2 - (x 1)^2)/2)^2 := by
      have : -2 * uH x = (2:ℕ) * Real.log ((1 - (x 0)^2 - (x 1)^2)/2) := by
        simp only [uH]; push_cast; ring
      rw [this, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hu, curv _ _ _ two_ne_zero x h, ← hu, hE]
    rw [show 1 + -1 * (x 0 ^ 2 + x 1 ^ 2) = (1 - x 0 ^ 2 - x 1 ^ 2) by ring]
    have h' := hp.ne'
    field_simp
    ring
  · intro h f lam s hh hf hs K e1 e2
    have h1 : ContDiff ℝ 2 (deriv h) := ((contDiff_succ_iff_deriv (n := 2)).1 hh).2.2
    have h2 : ContDiff ℝ 1 (deriv (deriv h)) := ((contDiff_succ_iff_deriv (n := 1)).1 h1).2.2
    have f1 : ContDiff ℝ 2 (deriv f) := ((contDiff_succ_iff_deriv (n := 2)).1 hf).2.2
    have f2 : ContDiff ℝ 1 (deriv (deriv f)) := ((contDiff_succ_iff_deriv (n := 1)).1 f1).2.2
    have dh : DifferentiableAt ℝ h s := hh.differentiable (by norm_num) s
    have dh1 : DifferentiableAt ℝ (deriv h) s := h1.differentiable (by norm_num) s
    have dh2 : DifferentiableAt ℝ (deriv (deriv h)) s := h2.differentiable (by norm_num) s
    have df : DifferentiableAt ℝ f s := hf.differentiable (by norm_num) s
    have df1 : DifferentiableAt ℝ (deriv f) s := f1.differentiable (by norm_num) s
    have df2 : DifferentiableAt ℝ (deriv (deriv f)) s := f2.differentiable (by norm_num) s
    have dK : DifferentiableAt ℝ K s := dh2.neg.div dh hs.ne'
    have hev : ∀ᶠ r in 𝓝 s, 0 < h r := dh.continuousAt.eventually (lt_mem_nhds hs)
    have E1 : deriv (deriv f) =ᶠ[𝓝 s] fun r => deriv h r / h r * deriv f r :=
      hev.mono fun r hr => by
        have a := e1 r hr
        have b := e2 r hr
        change _ = deriv h r / h r * deriv f r
        linarith
    have E2 : K =ᶠ[𝓝 s] fun r => lam - deriv (deriv f) r :=
      hev.mono fun r hr => by
        have a := e1 r hr
        change _ = lam - deriv (deriv f) r
        linarith
    have D3 := (dh1.hasDerivAt.div dh.hasDerivAt hs.ne').mul df1.hasDerivAt
    have t3 : deriv (deriv (deriv f)) s = -(K s * deriv f s) := by
      rw [E1.deriv_eq]
      refine D3.deriv.trans ?_
      rw [E1.self_of_nhds]
      simp only [K, Pi.div_apply]
      have := hs.ne'
      field_simp
      ring
    have tK : deriv K s = K s * deriv f s := by
      rw [E2.deriv_eq, deriv_const_sub, t3, neg_neg]
    refine ⟨tK, ?_⟩
    have D := ((dK.hasDerivAt.const_mul 2).add (df1.hasDerivAt.pow 2)).sub (df.hasDerivAt.const_mul (2*lam))
    refine D.deriv.trans ?_
    have a := e1 s hs
    rw [tK, show deriv (deriv f) s = lam - K s by linarith]
    push_cast
    ring
  · intro s hs h f K
    have hc := (Real.cosh_pos s).ne'
    have hsn := (Real.sinh_pos_iff.2 hs).ne'
    have t1 : deriv h = fun t => 1 / Real.cosh t ^ 2 := funext fun t => (htanh t).deriv
    have t2 : deriv (deriv h) s = -(2 * Real.sinh s) / Real.cosh s ^ 3 := by
      rw [t1]
      have H := (hasDerivAt_const s (1:ℝ)).div ((Real.hasDerivAt_cosh s).pow 2) (pow_ne_zero 2 hc)
      refine H.deriv.trans ?_
      simp only [Pi.pow_apply]
      push_cast
      field_simp
      ring
    have g1 : deriv f = fun t => -2 * (Real.sinh t / Real.cosh t) :=
      funext fun t => (((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne').const_mul (-2)).deriv
    have g2 : deriv (deriv f) s = -2 / Real.cosh s ^ 2 := by
      rw [g1]
      have H := ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc).const_mul (-2)
      refine H.deriv.trans ?_
      rw [show Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s = 1 by
        rw [← Real.cosh_sq_sub_sinh_sq s]; ring]
      ring
    have hK : K s = 2 / Real.cosh s ^ 2 := by
      simp only [K]
      rw [t2]
      simp only [h, Real.tanh_eq_sinh_div_cosh]
      field_simp
    refine ⟨hK, ?_, ?_, ?_⟩
    · rw [g2, hK]; ring
    · rw [t1, g1, hK]
      simp only [h, Real.tanh_eq_sinh_div_cosh]
      field_simp
      ring
    · rw [g1, hK]
      field_simp
      rw [Real.cosh_sq]
      ring
  · intro lam s hs h f K
    have t1 : deriv h = fun _ => (1:ℝ) := funext fun t => deriv_id t
    have g1 : deriv f = fun t => lam * t := by
      funext t
      refine (((hasDerivAt_pow 2 t).const_mul (lam/2)).deriv).trans ?_
      push_cast; ring
    have g2 : deriv (deriv f) s = lam := by
      rw [g1]; simpa using ((hasDerivAt_id' s).const_mul lam).deriv
    have hK : K s = 0 := by simp [K, t1]
    refine ⟨hK, ?_, ?_, ?_⟩
    · rw [g2, hK, add_zero]
    · rw [t1, g1, hK]; simp only [h, id_eq]; field_simp; ring
    · rw [g1, hK]; simp only [f]; ring
  · intro L f K lam hL hf hK h0 h1 e
    have f1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2
    have I : ∫ s in (0:ℝ)..L, deriv (deriv f) s = deriv f L - deriv f 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ => f1.differentiable (by norm_num) t)
        ((f1.continuous_deriv le_rfl).intervalIntegrable _ _)
    have E : (fun s => deriv (deriv f) s) = fun s => lam - K s := funext fun s => by
      have := e s; linarith
    rw [E, intervalIntegral.integral_sub intervalIntegrable_const (hK.intervalIntegrable _ _), h1] at I
    simp at I
    rw [show (∫ s in (0:ℝ)..L, K s) = L * lam by linarith]
    field_simp
  · intro L f K0 lam hL hf h0 h1 e
    have f1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2
    have G : ∀ (g : ℝ → ℝ) (c : ℝ), Differentiable ℝ g → (∀ s, deriv g s = c) → ∀ s, g s = g 0 + c * s := by
      intro g c hg hd s
      have H : ∀ t, HasDerivAt (fun t => g t - c * t) 0 t := fun t => by
        have := (hg t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul c)
        rw [hd t] at this
        exact this.congr_deriv (by ring)
      have := is_const_of_deriv_eq_zero (fun t => (H t).differentiableAt) (fun t => (H t).deriv) s 0
      simp at this
      linarith
    have A := G (deriv f) (lam - K0) (f1.differentiable (by norm_num)) (fun s => by have := e s; linarith)
    have c0 : lam - K0 = 0 := by
      have := A L
      rw [h1] at this
      have : (lam - K0) * L = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hL.ne'
    have B := G f (deriv f 0) (hf.differentiable (by norm_num)) (fun s => by rw [A s, c0]; ring)
    have a0 : deriv f 0 = 0 := by
      have := B L
      rw [h0] at this
      have : deriv f 0 * L = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hL.ne'
    refine ⟨by linarith, fun s => ?_⟩
    rw [B s, a0]; ring
  · intro f lam hf e1 e2
    have f1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2
    have hpi := Real.pi_pos
    have m : Real.pi/2 ∈ Set.Ioo (0:ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have m3 : Real.pi/3 ∈ Set.Ioo (0:ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have hl : lam = 1 := by
      have := e2 _ m
      rw [Real.cos_pi_div_two] at this
      simp at this
      linarith
    refine ⟨hl, fun s hs => ?_⟩
    have z : deriv f (Real.pi/3) = 0 := by
      have := e2 _ m3
      rw [Real.cos_pi_div_three, hl] at this
      have hsin : Real.sin (Real.pi/3) ≠ 0 := (Real.sin_pos_of_mem_Ioo m3).ne'
      have h2 : 1 / 2 / Real.sin (Real.pi / 3) ≠ 0 := div_ne_zero (by norm_num) hsin
      exact (mul_eq_zero.1 (by linarith : 1 / 2 / Real.sin (Real.pi / 3) * deriv f (Real.pi/3) = 0)).resolve_left h2
    rw [← z]
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f1.differentiable (by norm_num)).differentiableOn
      (fun t ht => by
        have := e1 t ht
        change deriv (deriv f) t = 0
        linarith) hs m3
