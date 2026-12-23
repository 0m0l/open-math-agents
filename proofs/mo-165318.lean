import OMAStatements.S_mo_165318

open OMA.S_mo_165318
open MeasureTheory Set InnerProductSpace Metric Complex
open scoped Real Topology

namespace OMA.P_mo_165318

lemma pnorm (θ : ℝ) : ‖point θ‖ = 1 := by simp [point, norm_circleMap_zero]

lemma radial_mem (θ r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    (r : ℂ) * point θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_mul, pnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

lemma bound_disk {F : ℂ → ℝ} (hc : Continuous F) (hh : HarmonicOnNhd F disk)
    (a : ℝ) (hb : ∀ θ, F (point θ) ≤ a) :
    ∀ z ∈ closedBall (0 : ℂ) 1, F z ≤ a := by
  have hb' : ∀ z ∈ sphere (0 : ℂ) 1, F z ≤ a := by
    intro z hz
    have : z ∈ range (circleMap 0 1) := by simpa [range_circleMap] using hz
    obtain ⟨θ,rfl⟩ := this
    exact hb θ
  intro z hz
  rw [mem_closedBall] at hz
  rcases lt_or_eq_of_le hz with hz|hz
  · have hw : z ∈ ball (0 : ℂ) 1 := hz
    have hF : HarmonicContOnCl F (ball 0 1) := HarmonicContOnCl.mk_ball hh hc.continuousOn
    have ha : HarmonicContOnCl (fun _ : ℂ => a) (ball 0 1) := harmonicContOnCl_const
    rw [← hF.circleAverage_poissonKernel_smul hw, ← ha.circleAverage_poissonKernel_smul hw]
    have hk : ContinuousOn (poissonKernel 0 z) (sphere 0 |(1 : ℝ)|) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      exact continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)
    apply Real.circleAverage_mono (hk.smul hc.continuousOn).circleIntegrable'
      (hk.smul continuousOn_const).circleIntegrable'
    intro w hw'
    have hw'' : w ∈ sphere (0 : ℂ) 1 := by simpa using hw'
    have hnon : 0 ≤ poissonKernel 0 z w := by
      rw [poissonKernel_def]
      simp only [sub_zero]
      rw [mem_sphere_iff_norm, sub_zero] at hw''
      have hz' : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
      exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (hb' w hw'') hnon
  · exact hb' z hz

lemma deriv_sign {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 1)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, f r ≤ f 1) : 0 ≤ d := by
  have hm : IsMaxOn f (Icc (0 : ℝ) 1) 1 := h
  have ht : (0 : ℝ) - 1 ∈ posTangentConeAt (Icc (0 : ℝ) 1) 1 := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    rw [segment_eq_uIcc]
    simp
  have he := hm.localize.hasFDerivWithinAt_nonpos hd.hasDerivWithinAt.hasFDerivWithinAt ht
  simpa using he

lemma difference_sign {u v d e : ℝ → ℝ} {U V : ℂ → ℝ}
    (hu : SquareExtension u U d) (hv : SquareExtension v V e) (θ : ℝ)
    (hm : ∀ ψ, u ψ ^ 2 - v ψ ^ 2 ≤ u θ ^ 2 - v θ ^ 2) : e θ ≤ d θ := by
  have h := bound_disk (hu.1.sub hv.1) (hu.2.1.sub hv.2.1)
    (u θ ^ 2 - v θ ^ 2) (fun ψ => by
      change U (point ψ) - V (point ψ) ≤ _
      rw [← show trace U ψ = U (point ψ) from rfl, ← show trace V ψ = V (point ψ) from rfl,
        hu.2.2.1, hv.2.2.1]
      exact hm ψ)
  have hd := deriv_sign (hu.2.2.2.2 θ |>.sub (hv.2.2.2.2 θ)) (fun r hr => by
    have hh := h ((r : ℂ) * point θ) (radial_mem θ r hr)
    change U ((r : ℂ) * point θ) - V ((r : ℂ) * point θ) ≤ U ((1 : ℝ) * point θ) - V ((1 : ℝ) * point θ)
    simp only [Complex.ofReal_one, one_mul]
    change U ((r : ℂ) * point θ) - V ((r : ℂ) * point θ) ≤ trace U θ - trace V θ
    rw [hu.2.2.1 θ, hv.2.2.1 θ]
    exact hh)
  linarith

lemma resolvent_le (τ : ℝ) (ht : 0 < τ) (g u v : ℝ → ℝ)
    (hu : IsResolvent τ g u) (hv : IsResolvent τ g v) : ∀ θ, u θ ≤ v θ := by
  obtain ⟨hcu, hbu, U, d, hU, hgu⟩ := hu
  obtain ⟨hcv, hbv, V, e, hV, hgv⟩ := hv
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    (show (sphere (0 : ℂ) 1).Nonempty from ⟨point 0, by simp [mem_sphere, dist_zero_right, pnorm]⟩)
    (hU.1.sub hV.1).continuousOn
  have : z ∈ range (circleMap 0 1) := by simpa [range_circleMap] using hz
  obtain ⟨θ,rfl⟩ := this
  have hmax : ∀ ψ, u ψ ^ 2 - v ψ ^ 2 ≤ u θ ^ 2 - v θ ^ 2 := by
    intro ψ
    have h := hm (show point ψ ∈ sphere (0 : ℂ) 1 by simp [mem_sphere, dist_zero_right, pnorm])
    change U (point ψ) - V (point ψ) ≤ U (point θ) - V (point θ) at h
    change trace U ψ - trace V ψ ≤ trace U θ - trace V θ at h
    simpa only [hU.2.2.1, hV.2.2.1] using h
  have hd := difference_sign hU hV θ hmax
  have huv : u θ ≤ v θ := by nlinarith [hgu θ, hgv θ, mul_nonneg ht.le (sub_nonneg.mpr hd)]
  intro ψ
  have h := hmax ψ
  nlinarith [hbu θ |>.1, hbv θ |>.1, hbu ψ |>.1, hbv ψ |>.1,
    mul_nonneg (sub_nonneg.mpr huv) (add_nonneg (hbu θ |>.1) (hbv θ |>.1))]

noncomputable def wave (n : ℕ) (a b c : ℝ) (θ : ℝ) :=
  a + b * Real.cos (n * θ) + c * Real.cos (2 * n * θ)

lemma wave_cont (n : ℕ) (a b c : ℝ) : Continuous (wave n a b c) := by
  unfold wave
  fun_prop

lemma re_radial (n : ℕ) (r θ : ℝ) :
    (((r : ℂ) * point θ)^n).re = r^n * Real.cos ((n : ℝ)*θ) := by
  rw [mul_pow, ← Complex.ofReal_pow, point, circleMap_zero_pow]
  simp only [circleMap_zero, one_pow, Complex.ofReal_one, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

lemma extension (n : ℕ) (a b c : ℝ) :
    ∃ U d, SquareExtension (wave n a b c) U d ∧ ∀ θ,
      d θ = (n : ℝ) * ((2*a*b+b*c)*Real.cos (n*θ) +
        2*(2*a*c+b^2/2)*Real.cos (2*n*θ) +
        3*(b*c)*Real.cos (3*n*θ) + 4*(c^2/2)*Real.cos (4*n*θ)) := by
  let F : ℂ → ℂ := fun z => ((a^2+b^2/2+c^2/2 : ℝ) : ℂ) +
    ((2*a*b+b*c : ℝ) : ℂ)*z^n + ((2*a*c+b^2/2 : ℝ) : ℂ)*z^(2*n) + ((b*c : ℝ) : ℂ)*z^(3*n) + ((c^2/2 : ℝ) : ℂ)*z^(4*n)
  let D : ℝ → ℝ := fun θ => (n : ℝ) * ((2*a*b+b*c)*Real.cos (n*θ) +
    2*(2*a*c+b^2/2)*Real.cos (2*n*θ) +
    3*(b*c)*Real.cos (3*n*θ) + 4*(c^2/2)*Real.cos (4*n*θ))
  refine ⟨fun z => (F z).re, D, ⟨by dsimp [F]; fun_prop, ?_, ?_, by dsimp [D]; fun_prop, ?_⟩, fun _ => rfl⟩
  · intro z hz
    exact (show AnalyticAt ℂ F z by dsimp [F]; fun_prop).harmonicAt_re
  · intro θ
    change (F (point θ)).re = _
    have hp (k : ℕ) := re_radial k 1 θ
    simp only [Complex.ofReal_one, one_mul, one_pow] at hp
    simp only [F, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hp, Nat.cast_mul, Nat.cast_ofNat, wave]
    have h1 := Real.cos_two_mul ((n : ℝ)*θ)
    have h2 := Real.cos_two_mul (2*(n:ℝ)*θ)
    have h3 := Real.two_mul_cos_mul_cos ((n:ℝ)*θ) (2*(n:ℝ)*θ)
    rw [show (n:ℝ)*θ-2*n*θ = -(n*θ) by ring, Real.cos_neg,
      show (n:ℝ)*θ+2*n*θ = 3*n*θ by ring] at h3
    rw [show 2*((n:ℝ)*θ) = 2*n*θ by ring] at h1
    rw [show 2*(2*(n:ℝ)*θ) = 4*n*θ by ring] at h2
    rw [h2, h1] at ⊢
    rw [h1] at h3
    rw [show Real.cos (3*(n:ℝ)*θ) = 2*Real.cos (n*θ)*(2*Real.cos (n*θ)^2-1)-Real.cos (n*θ) by linarith]
    ring
  · intro θ
    have hh : (fun r : ℝ => (F ((r : ℂ) * point θ)).re) =
        fun r => a^2+b^2/2+c^2/2 + (2*a*b+b*c)*(r^n * Real.cos (n*θ)) +
          (2*a*c+b^2/2)*(r^(2*n)*Real.cos (2*n*θ)) +
          (b*c)*(r^(3*n)*Real.cos (3*n*θ)) + (c^2/2)*(r^(4*n)*Real.cos (4*n*θ)) := by
      funext r
      simp only [F, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_radial, Nat.cast_mul, Nat.cast_ofNat]
    rw [hh]
    have hder := (((((hasDerivAt_const (x := (1:ℝ)) (c := a^2+b^2/2+c^2/2)).add
      (((hasDerivAt_pow n (1:ℝ)).mul_const (Real.cos (n*θ))).const_mul (2*a*b+b*c))).add
      (((hasDerivAt_pow (2*n) (1:ℝ)).mul_const (Real.cos (2*n*θ))).const_mul (2*a*c+b^2/2))).add
      (((hasDerivAt_pow (3*n) (1:ℝ)).mul_const (Real.cos (3*n*θ))).const_mul (b*c))).add
      (((hasDerivAt_pow (4*n) (1:ℝ)).mul_const (Real.cos (4*n*θ))).const_mul (c^2/2)))
    exact hder.congr_deriv (by simp [D, Nat.cast_mul] <;> ring)

lemma wave_bounds (n : ℕ) (a b c : ℝ) (h0 : |b| + |c| ≤ a)
    (h1 : a + |b| + |c| ≤ 1) : ∀ θ, wave n a b c θ ∈ Icc 0 1 := by
  intro θ
  have hb := abs_mul b (Real.cos (n*θ))
  have hc := abs_mul c (Real.cos (2*n*θ))
  have hb' := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (n*θ)) (abs_nonneg b)
  have hc' := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2*n*θ)) (abs_nonneg c)
  constructor <;> dsimp [wave] <;> linarith [le_abs_self (b*Real.cos (n*θ)), neg_abs_le (b*Real.cos (n*θ)),
    le_abs_self (c*Real.cos (2*n*θ)), neg_abs_le (c*Real.cos (2*n*θ))]

lemma counter (M : ℝ) (L : ℝ → ℝ) (hM : 0 ≤ M) (hL : Monotone L)
    (hLn : ∀ r ≥ 0, 0 ≤ L r) :
    ¬ ∀ τ > 0, ∀ g u v : ℝ → ℝ, Admissible g →
        IsResolvent τ g u → IsResolvent (4 * τ) g v →
          boundaryNorm (fun θ => u θ - v θ) ≤ τ * M * L (boundaryNorm g) := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + 8 * M * L (2*Real.pi) / Real.pi)
  have hn' : (0:ℝ) < n := by
    have := hLn (2*Real.pi) (by positivity)
    nlinarith [div_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) hM) this) Real.pi_pos.le]
  let τ : ℝ := 1 / (2*n)
  let g := wave n (1/2) (3/16) (1/128)
  let u := wave n (1/2) (1/8) 0
  let v := wave n (1/2) (1/16) 0
  obtain ⟨G,DG,hG,_⟩ := extension n (1/2) (3/16) (1/128)
  obtain ⟨U,DU,hU,hDU⟩ := extension n (1/2) (1/8) 0
  obtain ⟨V,DV,hV,hDV⟩ := extension n (1/2) (1/16) 0
  have hg : Admissible g := ⟨wave_cont _ _ _ _, wave_bounds _ _ _ _ (by norm_num) (by norm_num), G,DG,hG⟩
  have hu : IsResolvent τ g u := by
    refine ⟨wave_cont _ _ _ _, wave_bounds _ _ _ _ (by norm_num) (by norm_num), U, DU, hU, ?_⟩
    intro θ
    rw [hDU]
    dsimp [u,g,wave,τ]
    field_simp
    <;> ring
  have hv : IsResolvent (4*τ) g v := by
    refine ⟨wave_cont _ _ _ _, wave_bounds _ _ _ _ (by norm_num) (by norm_num), V, DV, hV, ?_⟩
    intro θ
    rw [hDV]
    dsimp [v,g,wave,τ]
    field_simp
    <;> ring
  have H := h τ (by dsimp [τ]; positivity) g u v hg hu hv
  have hgb : boundaryNorm g ≤ 2*Real.pi := by
    unfold boundaryNorm
    have he : (∫ θ in (0:ℝ)..2*Real.pi, (1:ℝ)) = 2*Real.pi := by simp
    calc
      _ ≤ ∫ θ in (0:ℝ)..2*Real.pi, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on (by positivity) (hg.1.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro θ _
        rw [abs_of_nonneg (hg.2.1 θ).1]
        exact (hg.2.1 θ).2
      _ = _ := he
  have hlb : Real.pi / 16 ≤ boundaryNorm (fun θ => u θ - v θ) := by
    have he : (fun θ => (Real.cos ((n:ℝ)*θ))^2 / 16) =
      (fun θ => (1/16:ℝ) * (Real.cos ((n:ℝ)*θ))^2) := by funext θ; ring
    have hi : (∫ θ in (0:ℝ)..2*Real.pi, (Real.cos ((n:ℝ)*θ))^2 / 16) = Real.pi/16 := by
      rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x ^ 2) hn'.ne']
      rw [mul_zero, integral_cos_sq]
      rw [show (n:ℝ)*(2*Real.pi) = (↑(2*n):ℝ)*Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
      simp
      field_simp
    rw [← hi]
    unfold boundaryNorm
    apply intervalIntegral.integral_mono_on (by positivity)
      ((show Continuous (fun θ : ℝ => Real.cos ((n:ℝ)*θ)^2/16) by fun_prop).intervalIntegrable _ _)
      (((wave_cont n (1/2) (1/8) 0).sub (wave_cont n (1/2) (1/16) 0)).abs.intervalIntegrable _ _)
    intro θ _
    dsimp [u,v,wave]
    rw [show 1/2 + 1/8 * Real.cos (↑n*θ) + 0*Real.cos (2*↑n*θ) -
        (1/2 + 1/16*Real.cos (↑n*θ) + 0*Real.cos (2*↑n*θ)) =
        (1/16:ℝ)*Real.cos (↑n*θ) by ring, abs_mul]
    norm_num
    nlinarith [Real.abs_cos_le_one (↑n*θ), abs_nonneg (Real.cos (↑n*θ)), sq_abs (Real.cos (↑n*θ))]
  have hupper := mul_le_mul_of_nonneg_left (hL hgb) (mul_nonneg (show 0 ≤ τ by positivity) hM)
  have hcontra := le_trans hlb (le_trans H (by simpa [mul_assoc] using hupper))
  dsimp [τ] at hcontra
  have H' := (le_div_iff₀ (show 0 < 2*(n:ℝ) by positivity)).mp (show Real.pi/16 ≤ (M * L (2*Real.pi))/(2*n) by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hcontra)
  have hn'' := (div_lt_iff₀ Real.pi_pos).mp (show 8*M*L (2*Real.pi)/Real.pi < n by linarith)
  nlinarith

end OMA.P_mo_165318

open OMA.P_mo_165318

theorem OMA.solution : type_of% @OMA.S_mo_165318.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u d e U V hU hV
    funext θ
    exact le_antisymm (difference_sign hV hU θ (by simp)) (difference_sign hU hV θ (by simp))
  · intro τ ht g u v hu hv
    funext θ
    exact le_antisymm (resolvent_le τ ht g u v hu hv θ) (resolvent_le τ ht g v u hv hu θ)
  · rintro ⟨M,hM,L,hL,hLn,h⟩
    exact counter M L hM hL hLn h
