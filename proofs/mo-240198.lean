import OMAStatements.S_mo_240198
import Mathlib

namespace W91B
open Filter Topology

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def Xf (v : E3) : E3 :=
  WithLp.toLp 2 ![v 1 * v 2, -(v 2) ^ 2 * v 1 - (v 2) ^ 3 * v 0, -(v 2) ^ 3]

lemma coord_cd {m : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ m (fun v : E3 => v i) :=
  (contDiff_apply ℝ ℝ i).comp PiLp.contDiff_ofLp

lemma Xf_cd : ContDiff ℝ 1 Xf := by
  unfold Xf
  refine PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)
  have h0 := coord_cd (m := 1) 0
  have h1 := coord_cd (m := 1) 1
  have h2 := coord_cd (m := 1) 2
  fin_cases i <;> simp <;> fun_prop

def S : Set E3 := {v | -1 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = 0 ∧ v 2 = 0}

noncomputable def pt (x : ℝ) : E3 := WithLp.toLp 2 ![x, 0, 0]

lemma pt_cont : Continuous pt := by
  unfold pt
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 0)).continuous.comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma S_eq : S = pt '' Set.Icc (-1) 1 := by
  ext v
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨v 0, ⟨h1, h2⟩, ?_⟩
    ext i
    fin_cases i <;> simp [pt, h3, h4]
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    simp [S, pt, h1, h2]

lemma S_compact : IsCompact S := by
  rw [S_eq]
  exact isCompact_Icc.image pt_cont

noncomputable def Fc : E3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 => EuclideanSpace.proj (i.succ))

lemma Fc_apply (v : E3) : Fc v = WithLp.toLp 2 ![v 1, v 2] := by
  ext i
  fin_cases i <;> rfl

lemma Fc_zero (v : E3) : Fc v = 0 ↔ v 1 = 0 ∧ v 2 = 0 := by
  rw [Fc_apply]
  constructor
  · intro h
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simp at e1 e2
    exact ⟨e1, e2⟩
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [h1, h2]

lemma Fc_surj (p : E3) : Function.Surjective (fderiv ℝ Fc p) := by
  rw [show fderiv ℝ Fc p = Fc from Fc.fderiv]
  intro w
  refine ⟨WithLp.toLp 2 ![0, w 0, w 1], ?_⟩
  rw [Fc_apply]
  ext i
  fin_cases i <;> simp

lemma chart (p : E3) (hp : p ∈ S) : ∃ (U : Set E3) (F : E3 → EuclideanSpace ℝ (Fin 2)) (g : E3 → ℝ),
    IsOpen U ∧ p ∈ U ∧ (∀ k : ℕ, ContDiffOn ℝ k F U) ∧
    (∀ k : ℕ, ContDiffOn ℝ k g U) ∧ Function.Surjective (fderiv ℝ F p) ∧
    (g p = 0 → Function.Surjective ((fderiv ℝ F p).prod (fderiv ℝ g p))) ∧
    (∀ q ∈ U, q ∈ S ↔ F q = 0 ∧ 0 ≤ g q) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have c0 : Continuous (fun v : E3 => v 0) := (coord_cd (m := 0) 0).continuous
  rcases le_or_gt 0 (p 0) with h | h
  · have hg : HasFDerivAt (fun v : E3 => 1 - v 0) (-(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
      exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.const_sub 1
    refine ⟨{v | -1 < v 0}, Fc, fun v => 1 - v 0, isOpen_lt continuous_const c0, by simp; linarith,
      fun k => Fc.contDiff.contDiffOn, fun k => ?_, Fc_surj p, fun _ => ?_, ?_⟩
    · exact (contDiff_const.sub (coord_cd 0)).contDiffOn
    · rw [hg.fderiv, show fderiv ℝ Fc p = Fc from Fc.fderiv]
      rintro ⟨w, c⟩
      refine ⟨WithLp.toLp 2 ![-c, w 0, w 1], ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [ContinuousLinearMap.prod_apply]
        rw [Fc_apply]
        ext i
        fin_cases i <;> simp
      · simp
    · intro q hq
      simp only [Set.mem_ofPred_eq] at hq
      simp only [S, Set.mem_ofPred_eq, Fc_zero]
      constructor
      · rintro ⟨a, b, c, d⟩
        exact ⟨⟨c, d⟩, by linarith⟩
      · rintro ⟨⟨c, d⟩, e⟩
        exact ⟨by linarith, by linarith, c, d⟩
  · have hg : HasFDerivAt (fun v : E3 => 1 + v 0) ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
      exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.const_add 1
    refine ⟨{v | v 0 < 1}, Fc, fun v => 1 + v 0, isOpen_lt c0 continuous_const, by simp; linarith,
      fun k => Fc.contDiff.contDiffOn, fun k => ?_, Fc_surj p, fun _ => ?_, ?_⟩
    · exact (contDiff_const.add (coord_cd 0)).contDiffOn
    · rw [hg.fderiv, show fderiv ℝ Fc p = Fc from Fc.fderiv]
      rintro ⟨w, c⟩
      refine ⟨WithLp.toLp 2 ![c, w 0, w 1], ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [ContinuousLinearMap.prod_apply]
        rw [Fc_apply]
        ext i
        fin_cases i <;> simp
      · simp
    · intro q hq
      simp only [Set.mem_ofPred_eq] at hq
      simp only [S, Set.mem_ofPred_eq, Fc_zero]
      constructor
      · rintro ⟨a, b, c, d⟩
        exact ⟨⟨c, d⟩, by linarith⟩
      · rintro ⟨⟨c, d⟩, e⟩
        exact ⟨by linarith, by linarith, c, d⟩

lemma Xf_S (v : E3) (hv : v 2 = 0) : Xf v = 0 := by
  ext i
  fin_cases i <;> simp [Xf, hv]

noncomputable def Lf (t : ℝ) : ℝ := Real.log (2 * t + 1) / 2
noncomputable def zf (t : ℝ) : ℝ := Real.exp (-(Lf t))
noncomputable def gam (t : ℝ) : E3 :=
  WithLp.toLp 2 ![Real.sin (Lf t), zf t * Real.cos (Lf t), zf t]

lemma zf_sq (t : ℝ) (ht : 0 < 2 * t + 1) : zf t ^ 2 = 1 / (2 * t + 1) := by
  unfold zf Lf
  rw [sq, ← Real.exp_add, show -(Real.log (2 * t + 1) / 2) + -(Real.log (2 * t + 1) / 2)
    = -Real.log (2 * t + 1) by ring, Real.exp_neg, Real.exp_log ht, one_div]

lemma zf_pos (t : ℝ) : 0 < zf t := Real.exp_pos _

lemma hL (t : ℝ) (ht : 0 < 2 * t + 1) : HasDerivAt Lf (1 / (2 * t + 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  have h2 := (h1.log ht.ne').div_const 2
  exact h2.congr_deriv (by ring)

lemma gam_deriv (t : ℝ) (ht : 0 < 2 * t + 1) : HasDerivAt gam (Xf (gam t)) t := by
  have hl := hL t ht
  have hz : HasDerivAt zf (-(zf t) * (1 / (2 * t + 1))) t := by
    have := hl.neg.exp
    show HasDerivAt (fun x => Real.exp (-(Lf x))) _ t
    exact this.congr_deriv (by simp only [zf, Pi.neg_apply]; ring)
  have hs := hl.sin
  have hc := hl.cos
  have hzc := hz.mul hc
  have hv : HasDerivAt (fun t => ![Real.sin (Lf t), zf t * Real.cos (Lf t), zf t])
      ![Real.cos (Lf t) * (1 / (2 * t + 1)),
        -(zf t) * (1 / (2 * t + 1)) * Real.cos (Lf t) + zf t * (-Real.sin (Lf t) * (1 / (2 * t + 1))),
        -(zf t) * (1 / (2 * t + 1))] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hs
    · exact hzc
    · exact hz
  have hg : HasDerivAt gam (WithLp.toLp 2 ![Real.cos (Lf t) * (1 / (2 * t + 1)),
        -(zf t) * (1 / (2 * t + 1)) * Real.cos (Lf t) + zf t * (-Real.sin (Lf t) * (1 / (2 * t + 1))),
        -(zf t) * (1 / (2 * t + 1))]) t :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hv
  convert hg using 1
  have q := zf_sq t ht
  ext i
  fin_cases i
  · simp [Xf, gam]
    linear_combination (Real.cos (Lf t)) * q
  · simp [Xf, gam]
    linear_combination (-(zf t * Real.cos (Lf t) + zf t * Real.sin (Lf t))) * q
  · simp [Xf, gam]
    linear_combination (zf t) * q

lemma gam_approach (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop, ∃ p ∈ S, dist (gam t) p < ε := by
  rw [Filter.eventually_atTop]
  refine ⟨max 0 (1 / ε ^ 2), fun t ht => ⟨pt (Real.sin (Lf t)), ?_, ?_⟩⟩
  · simp [S, pt, Real.neg_one_le_sin, Real.sin_le_one]
  · have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 1 / ε ^ 2 ≤ t := le_trans (le_max_right _ _) ht
    have hpos : 0 < 2 * t + 1 := by linarith
    have q := zf_sq t hpos
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
    simp only [gam, pt]
    simp
    have hcs : Real.cos (Lf t) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hz2 : 0 ≤ zf t ^ 2 := sq_nonneg _
    have hε2 : 0 < ε ^ 2 := by positivity
    have key : 2 * zf t ^ 2 < ε ^ 2 := by
      rw [q]
      rw [div_le_iff₀ hε2] at ht1
      rw [← lt_div_iff₀' (by norm_num), div_lt_div_iff₀ hpos (by norm_num)]
      nlinarith
    have e : (|zf t| * |Real.cos (Lf t)|) ^ 2 = zf t ^ 2 * Real.cos (Lf t) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hcs hz2]

lemma cluster (θ c : ℝ) (hs : Real.sin θ = c) (hc : Real.cos θ = 0) (_hθ : 0 ≤ θ) :
    ClusterPt (WithLp.toLp 2 ![c, 0, 0] : E3) (map gam atTop) := by
  let Lk : ℕ → ℝ := fun k => θ + k * (2 * Real.pi)
  let tk : ℕ → ℝ := fun k => (Real.exp (2 * Lk k) - 1) / 2
  have hLk : Tendsto Lk atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have htk : Tendsto tk atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) hLk
    have := Real.add_one_le_exp (2 * Lk k)
    simp only [tk]
    linarith
  have hLf : ∀ k, Lf (tk k) = Lk k := by
    intro k
    simp only [Lf, tk]
    rw [show 2 * ((Real.exp (2 * Lk k) - 1) / 2) + 1 = Real.exp (2 * Lk k) by ring, Real.log_exp]
    ring
  let Q : ℝ → E3 := fun w => WithLp.toLp 2 ![c, 0, w]
  have hQ : Continuous Q := by
    refine (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 0)).continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hlim : Tendsto (gam ∘ tk) atTop (𝓝 (WithLp.toLp 2 ![c, 0, 0] : E3)) := by
    have h1 : Tendsto (fun k => Q (Real.exp (-(Lk k)))) atTop (𝓝 (Q 0)) :=
      (hQ.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp hLk)
    refine h1.congr (fun k => ?_)
    simp only [Function.comp, gam, zf, hLf, Q]
    have e1 : Real.sin (Lk k) = c := by simp only [Lk]; rw [Real.sin_add_nat_mul_two_pi, hs]
    have e2 : Real.cos (Lk k) = 0 := by simp only [Lk]; rw [Real.cos_add_nat_mul_two_pi, hc]
    rw [e1, e2, mul_zero]
  exact MapClusterPt.of_comp htk hlim.mapClusterPt

lemma const_cp {l : Filter ℝ} [l.NeBot] (c A : E3) (h : ClusterPt A (map (fun _ : ℝ => c) l)) :
    A = c := by
  rw [Filter.map_const, ← principal_singleton, ← mem_closure_iff_clusterPt, closure_singleton] at h
  exact h

end W91B

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240198.main) := by
  intro h
  have h3 := h 3 1 (by norm_num)
  dsimp only at h3
  have hA := W91B.cluster (Real.pi / 2) 1 (Real.sin_pi_div_two) (Real.cos_pi_div_two) (by positivity)
  have hB := W91B.cluster (3 * Real.pi / 2) (-1) (by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two])
    (by rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]) (by positivity)
  obtain ⟨u, ⟨huS, hud⟩, hlim⟩ := h3 W91B.Xf W91B.S W91B.Xf_cd W91B.S_compact W91B.chart
    (fun p hp => ⟨fun _ => p, rfl, fun _ => hp, fun t => by
      rw [W91B.Xf_S p hp.2.2.2]; exact hasDerivAt_const t p⟩)
    W91B.gam (fun t ht => (W91B.gam_deriv t (by simp at ht; linarith)).hasDerivWithinAt)
    W91B.gam_approach
  have hconst : ∀ t, u t = u 0 := fun t =>
    is_const_of_deriv_eq_zero (fun x => (hud x).differentiableAt)
      (fun x => by rw [(hud x).deriv, W91B.Xf_S _ (huS x).2.2.2]) t 0
  have hu : u = fun _ => u 0 := funext hconst
  have hne : (WithLp.toLp 2 ![1, 0, 0] : W91B.E3) ≠ WithLp.toLp 2 ![-1, 0, 0] := by
    intro e
    have := congrArg (fun w : W91B.E3 => w 0) e
    norm_num at this
  rcases hlim with e | e
  · have hA' : (WithLp.toLp 2 ![1, 0, 0] : W91B.E3) ∈ {p | ClusterPt p (Filter.map u Filter.atTop)} := by
      rw [← e]; exact hA
    have hB' : (WithLp.toLp 2 ![-1, 0, 0] : W91B.E3) ∈ {p | ClusterPt p (Filter.map u Filter.atTop)} := by
      rw [← e]; exact hB
    rw [hu] at hA' hB'
    exact hne ((W91B.const_cp _ _ hA').trans (W91B.const_cp _ _ hB').symm)
  · have hA' : (WithLp.toLp 2 ![1, 0, 0] : W91B.E3) ∈ {p | ClusterPt p (Filter.map u Filter.atBot)} := by
      rw [← e]; exact hA
    have hB' : (WithLp.toLp 2 ![-1, 0, 0] : W91B.E3) ∈ {p | ClusterPt p (Filter.map u Filter.atBot)} := by
      rw [← e]; exact hB
    rw [hu] at hA' hB'
    exact hne ((W91B.const_cp _ _ hA').trans (W91B.const_cp _ _ hB').symm)
