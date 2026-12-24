import OMAStatements.S_mo_120314
import Mathlib

namespace OMA_H_S
open scoped Matrix

noncomputable def F (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p v : ℝ × ℝ) : ℝ :=
  Real.sqrt (![v.1, v.2] ⬝ᵥ (g p).mulVec ![v.1, v.2])

noncomputable def L (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), F g (γ t) (deriv γ t)

noncomputable def C (r : ℝ) (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (r * Real.cos ((n : ℝ) * t), r * Real.sin ((n : ℝ) * t))

noncomputable def R (r θ : ℝ) (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (r * (1 - Real.cos ((n : ℝ) * t)) / 2 * Real.cos θ,
    r * (1 - Real.cos ((n : ℝ) * t)) / 2 * Real.sin θ)

lemma F_cont (g) (hg : Continuous g) {X : Type} [TopologicalSpace X] (p v : X → ℝ × ℝ)
    (hp : Continuous p) (hv : Continuous v) : Continuous (fun x => F g (p x) (v x)) := by
  unfold F
  apply Real.continuous_sqrt.comp
  have hv' : Continuous (fun x => ![(v x).1, (v x).2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hv.fst
    · exact hv.snd
  exact Continuous.dotProduct hv' (Continuous.matrix_mulVec (hg.comp hp) hv')

lemma F_smul (g p) (c : ℝ) (hc : 0 ≤ c) (v : ℝ × ℝ) : F g p (c • v) = c * F g p v := by
  unfold F
  have : ![(c • v).1, (c • v).2] = c • ![v.1, v.2] := by
    ext i; fin_cases i <;> simp
  rw [this, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc]

lemma F_neg (g p) (v : ℝ × ℝ) : F g p (-v) = F g p v := by
  unfold F
  have : ![(-v).1, (-v).2] = -![v.1, v.2] := by
    ext i; fin_cases i <;> simp
  rw [this, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

lemma F_abs (g p) (c : ℝ) (v : ℝ × ℝ) : F g p (c • v) = |c| * F g p v := by
  rcases le_total 0 c with h | h
  · rw [F_smul g p c h, abs_of_nonneg h]
  · have : c • v = -((-c) • v) := by simp
    rw [this, F_neg, F_smul g p (-c) (by linarith), abs_of_nonpos h]

lemma scale (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi))
    (hc : Continuous f) :
    ∫ t in (0:ℝ)..(2 * Real.pi), (n:ℝ) * f (n * t) = (n:ℝ) * ∫ t in (0:ℝ)..(2 * Real.pi), f t := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f hn0]
  have h := hf.intervalIntegral_add_zsmul_eq (n:ℤ) 0 (fun a b => hc.intervalIntegrable a b)
  simp at h
  rw [mul_zero, h, smul_eq_mul]
  field_simp

lemma dC (r : ℝ) (n : ℕ) (t : ℝ) : deriv (C r n) t =
    (n:ℝ) • (-(r * Real.sin (n * t)), r * Real.cos (n * t)) := by
  apply HasDerivAt.deriv
  have h : HasDerivAt (fun t : ℝ => (n:ℝ) * t) n t := by
    simpa using (hasDerivAt_id t).const_mul (n:ℝ)
  have := (h.cos.const_mul r).prodMk (h.sin.const_mul r)
  refine this.congr_deriv ?_
  ext <;> simp <;> ring

lemma dR (r θ : ℝ) (n : ℕ) (t : ℝ) : deriv (R r θ n) t =
    ((n:ℝ) * (r * Real.sin (n * t) / 2)) • (Real.cos θ, Real.sin θ) := by
  apply HasDerivAt.deriv
  have h : HasDerivAt (fun t : ℝ => (n:ℝ) * t) n t := by
    simpa using (hasDerivAt_id t).const_mul (n:ℝ)
  have h2 := ((h.cos.const_sub 1).const_mul r).div_const 2
  have := (h2.mul_const (Real.cos θ)).prodMk (h2.mul_const (Real.sin θ))
  refine this.congr_deriv ?_
  ext <;> simp <;> first | exact Or.inl trivial | (left; ring) | ring

noncomputable def fC (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (t : ℝ) : ℝ :=
  F g (r * Real.cos t, r * Real.sin t) (-(r * Real.sin t), r * Real.cos t)

noncomputable def fR (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (r θ : ℝ) (t : ℝ) : ℝ :=
  F g (r * (1 - Real.cos t) / 2 * Real.cos θ, r * (1 - Real.cos t) / 2 * Real.sin θ)
    ((r * Real.sin t / 2) • (Real.cos θ, Real.sin θ))

lemma LC (g) (hg : Continuous g) (r : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    L g (C r n) = n * ∫ t in (0:ℝ)..(2 * Real.pi), fC g r t := by
  rw [← scale n hn (fC g r)]
  · unfold L
    congr 1; funext t
    rw [dC, F_smul _ _ _ (by positivity)]
    rfl
  · intro t; simp [fC, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · exact F_cont g hg _ _ (by fun_prop) (by fun_prop)

lemma LR (g) (hg : Continuous g) (r θ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    L g (R r θ n) = n * ∫ t in (0:ℝ)..(2 * Real.pi), fR g r θ t := by
  rw [← scale n hn (fR g r θ)]
  · unfold L
    congr 1; funext t
    rw [dR, mul_smul, F_smul _ _ _ (by positivity)]
    rfl
  · intro t; simp [fR, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · exact F_cont g hg _ _ (by fun_prop) (by fun_prop)

lemma LC1 (g) (hg : Continuous g) (r : ℝ) :
    L g (C r 1) = ∫ t in (0:ℝ)..(2 * Real.pi), fC g r t := by
  simpa using LC g hg r 1 le_rfl

lemma LR1 (g) (hg : Continuous g) (r θ : ℝ) :
    L g (R r θ 1) = ∫ t in (0:ℝ)..(2 * Real.pi), fR g r θ t := by
  simpa using LR g hg r θ 1 le_rfl

lemma key (g) (hg : Continuous g) (α a b : ℝ)
    (ha : 0 ≤ a)
    (hC : ∀ r : ℝ, 0 < r → r < 1 → L g (C r 1) ≤ b * (α * r))
    (hR : ∀ r θ : ℝ, 0 < r → r < 1 → a * (2 * r) ≤ L g (R r θ 1)) :
    a * (2 * Real.pi) ≤ b * α := by
  -- radial bound at apex
  have hsin : ∫ t in (0:ℝ)..(2 * Real.pi), |Real.sin t| / 2 = 2 := by
    have h1 : ∫ t in (0:ℝ)..Real.pi, |Real.sin t| / 2 = 1 := by
      rw [intervalIntegral.integral_congr (g := fun t => Real.sin t / 2)]
      · rw [intervalIntegral.integral_div, integral_sin]; norm_num
      · intro t ht
        rw [Set.uIcc_of_le Real.pi_pos.le] at ht
        simp only
        rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht)]
    have h2 : ∫ t in Real.pi..(2 * Real.pi), |Real.sin t| / 2 = 1 := by
      have := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
        (fun t => |Real.sin t| / 2) Real.pi
      rw [zero_add, ← two_mul] at this
      rw [← this]
      simpa [Real.sin_add_pi] using h1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi), h1, h2]
    · norm_num
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hdir : ∀ θ : ℝ, a ≤ F g 0 (Real.cos θ, Real.sin θ) := by
    intro θ
    let G : ℝ → ℝ → ℝ := fun r t => |Real.sin t| / 2 *
      F g (r * (1 - Real.cos t) / 2 * Real.cos θ, r * (1 - Real.cos t) / 2 * Real.sin θ)
        (Real.cos θ, Real.sin θ)
    have hG : Continuous (fun r => ∫ t in (0:ℝ)..(2 * Real.pi), G r t) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      apply Continuous.mul (by fun_prop)
      exact F_cont g hg _ _ (by fun_prop) (by fun_prop)
    have h0 : ∫ t in (0:ℝ)..(2 * Real.pi), G 0 t = 2 * F g 0 (Real.cos θ, Real.sin θ) := by
      have : G 0 = fun t => |Real.sin t| / 2 * F g 0 (Real.cos θ, Real.sin θ) := by
        funext t; simp [G, Prod.zero_eq_mk]
      rw [this, intervalIntegral.integral_mul_const, hsin]
    have hev : ∀ r ∈ Set.Ioo (0:ℝ) 1, 2 * a ≤ ∫ t in (0:ℝ)..(2 * Real.pi), G r t := by
      intro r hr
      have h := hR r θ hr.1 hr.2
      rw [LR1 g hg] at h
      have : (∫ t in (0:ℝ)..(2 * Real.pi), fR g r θ t)
          = r * ∫ t in (0:ℝ)..(2 * Real.pi), G r t := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext t
        unfold fR
        rw [F_abs, abs_div, abs_mul, abs_of_pos hr.1, abs_two]
        simp only [G]; ring
      rw [this] at h
      have h' : r * (2 * a) ≤ r * ∫ t in (0:ℝ)..(2 * Real.pi), G r t := by linarith
      exact le_of_mul_le_mul_left h' hr.1
    have : 2 * a ≤ ∫ t in (0:ℝ)..(2 * Real.pi), G 0 t := by
      apply ge_of_tendsto (hG.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      exact hev r hr
    rw [h0] at this
    linarith
  let H : ℝ → ℝ → ℝ := fun r t =>
    F g (r * Real.cos t, r * Real.sin t) (-Real.sin t, Real.cos t)
  have hH : Continuous (fun r => ∫ t in (0:ℝ)..(2 * Real.pi), H r t) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact F_cont g hg _ _ (by fun_prop) (by fun_prop)
  have h1 : (∫ t in (0:ℝ)..(2 * Real.pi), H 0 t) ≤ b * α := by
    apply le_of_tendsto (hH.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    have h := hC r hr.1 hr.2
    rw [LC1 g hg] at h
    have : (∫ t in (0:ℝ)..(2 * Real.pi), fC g r t)
        = r * ∫ t in (0:ℝ)..(2 * Real.pi), H r t := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t
      unfold fC
      have : ((-(r * Real.sin t), r * Real.cos t) : ℝ × ℝ) = r • (-Real.sin t, Real.cos t) := by
        ext <;> simp
      rw [this, F_smul _ _ _ hr.1.le]
    rw [this] at h
    have h' : r * (∫ t in (0:ℝ)..(2 * Real.pi), H r t) ≤ r * (b * α) := by linarith
    exact le_of_mul_le_mul_left h' hr.1
  have h2 : (∫ t in (0:ℝ)..(2 * Real.pi), a) ≤ ∫ t in (0:ℝ)..(2 * Real.pi), H 0 t := by
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact intervalIntegrable_const
    · exact Continuous.intervalIntegrable (F_cont g hg _ _ (by fun_prop) (by fun_prop)) _ _
    · intro t _
      have := hdir (t + Real.pi / 2)
      rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
      simpa [H, Prod.zero_eq_mk] using this
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_120314.main := by
  intro vec riemLen circleLoop radialLoop α hα hα2
  have e1 : ∀ g r n, riemLen g (circleLoop r n) = L g (C r n) := fun _ _ _ => rfl
  have e2 : ∀ g r θ n, riemLen g (radialLoop r θ n) = L g (R r θ n) := fun _ _ _ _ => rfl
  simp only [e1, e2]
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · intro g hg r θ n hn
    rw [LC g hg r n hn, LR g hg r θ n hn, LC1 g hg, LR1 g hg]
    exact ⟨rfl, rfl⟩
  · rintro ⟨g, δ, hg, _, hδ, hC, hR⟩
    -- divide by n
    have lim : ∀ x y : ℝ, (∀ n : ℕ, 1 ≤ n → |(n:ℝ) * x - (n:ℝ) * y| ≤ δ) → x = y := by
      intro x y h
      by_contra hne
      have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (δ / |x - y|)
      have h1 := h (n+1) (by omega)
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)] at h1
      rw [div_lt_iff₀ hpos] at hn
      push_cast at h1
      nlinarith
    have := key g hg α 1 1 (by norm_num) (fun r h0 h1 => by
        have : L g (C r 1) = α * r := by
          apply lim
          intro n hn
          have h := hC r h0 h1 n hn
          rw [LC g hg r n hn, ← LC1 g hg] at h
          rwa [← mul_assoc]
        linarith) (fun r θ h0 h1 => by
        have : L g (R r θ 1) = 2 * r := by
          apply lim
          intro n hn
          have h := hR r θ h0 h1 n hn
          rw [LR g hg r θ n hn, ← LR1 g hg] at h
          rwa [← mul_assoc]
        linarith)
    linarith
  · rintro ε hε hε2 ⟨g, hg, _, hC, hR⟩
    rw [lt_div_iff₀ (by linarith)] at hε2
    have h1 : ε < 1 := by nlinarith
    have := key g hg α (1-ε) (1+ε) (by linarith) (fun r h0 h1 => (hC r h0 h1).2)
      (fun r θ h0 h1 => (hR r θ h0 h1).1)
    nlinarith
