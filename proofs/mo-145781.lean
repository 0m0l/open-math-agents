import OMAStatements.S_mo_145781
import Mathlib

-- Problem: mo-145781
-- Upstream: https://mathoverflow.net/questions/145781
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_145781
open Set Filter Metric Topology BoundedContinuousFunction OMA.S_mo_145781
open scoped ContDiff

lemma approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) (x : E)
    (h : ∀ L : E →L[ℝ] ℝ, (∀ j, L (v j) = 0) → L x = 0) :
    ∃ w : ℕ → ℕ → ℝ, Tendsto (fun i => ∑ j ∈ Finset.range (i+1), w i j • v j)
      atTop (𝓝 x) := by
  let S := fun i : ℕ => Submodule.span ℝ (range fun j : Fin (i+1) => v j)
  have hm : Monotone S := by
    intro i k hik
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j, by omega⟩, rfl⟩
  let P := ⨆ i, S i
  have hx : x ∈ closure (P : Set E) := by
    by_contra hn
    obtain ⟨L,u,hu,hl⟩ := geometric_hahn_banach_closed_point P.convex.closure isClosed_closure hn
    have hz := hu 0 (subset_closure P.zero_mem)
    rw [map_zero] at hz
    have he : L x = 0 := by
      apply h
      intro j
      have hj : v j ∈ P := (le_iSup S j : S j ≤ P)
        (Submodule.subset_span (mem_range.mpr ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩))
      by_contra hne
      have ht := hu _ (subset_closure (P.smul_mem (u / L (v j)) hj))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at ht
      exact lt_irrefl _ ht
    linarith
  have ha (i : ℕ) : ∃ w : ℕ → ℝ, dist x (∑ j ∈ Finset.range (i+1), w j • v j) <
      infDist x (S i) + 1 / ((i : ℝ)+1) := by
    obtain ⟨y,hy,hd⟩ := (infDist_lt_iff (x := x) (s := (S i : Set E))
      ⟨0,(S i).zero_mem⟩).mp (lt_add_of_pos_right _ (show 0 < 1 / ((i : ℝ)+1) by positivity))
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ
      (v := fun j : Fin (i+1) => v j)).mp hy
    refine ⟨fun j => if hj : j < i+1 then c ⟨j,hj⟩ else 0, ?_⟩
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [dif_pos (Fin.isLt _), Fin.eta]
    rw [hc]
    exact hd
  choose w hw using ha
  refine ⟨w, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := (Submodule.mem_iSup_of_directed S hm.directed_le).mp hy
  filter_upwards [eventually_ge_atTop k,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))] with i hi hi'
  rw [dist_comm]
  apply (hw i).trans
  exact (add_lt_add ((infDist_le_dist_of_mem (hm hi hk)).trans_lt hd) hi').trans_eq
    (add_halves ε)

structure Jet (M : ℕ → ℝ) where
  a : ℕ → ℝ → ℝ
  bd : ∀ j t, t ∈ Ioo (-2 : ℝ) 2 → ‖a j t‖ ≤ M j
  der : ∀ j t, t ∈ Ioo (-2 : ℝ) 2 → HasDerivAt (a j) (a (j+1) t) t

variable {M : ℕ → ℝ}
instance : TopologicalSpace (Jet M) := ⊥
instance : DiscreteTopology (Jet M) := ⟨rfl⟩

noncomputable def V (M : ℕ → ℝ) (j : ℕ) (t : ℝ) : Jet M →ᵇ ℝ :=
  if ht : t ∈ Ioo (-2 : ℝ) 2 then
    mkOfBound ⟨fun a => a.a j t, continuous_of_discreteTopology⟩ (M j + M j)
      (fun a b => (dist_le_norm_add_norm _ _).trans (add_le_add (a.bd j t ht) (b.bd j t ht)))
  else 0

lemma valV (j : ℕ) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) (a : Jet M) :
    V M j t a = a.a j t := by
  unfold V
  rw [dif_pos ht]
  rfl

lemma derV (hp : ∀ j, 0 < M j) (j : ℕ) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (V M j) (V M (j+1) t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let U := Ioo (-2 : ℝ) 2 ∩ ball t (c / M (j+2))
  have hu : t ∈ U := ⟨ht, mem_ball_self (div_pos hc (hp _))⟩
  have he : ∀ᶠ h : ℝ in 𝓝 0, t+h ∈ U :=
    (show Tendsto (fun h : ℝ => t+h) (𝓝 0) (𝓝 t) by
      simpa using (tendsto_const_nhds (x := t)).add (show Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) from tendsto_id)).eventually
        ((isOpen_Ioo.inter isOpen_ball).eventually_mem hu)
  filter_upwards [he] with h hh
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro a
  simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.smul_apply, valV j hh.1, valV j ht, valV (j+1) ht, smul_eq_mul]
  have hb (z : ℝ) (hz : z ∈ U) : ‖a.a (j+1) z - a.a (j+1) t‖ ≤ c := by
    apply (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (a.der (j+1) y hy).hasDerivWithinAt) (a.bd (j+2))
      (convex_Ioo _ _) ht hz.1).trans
    rw [mul_comm, ← dist_eq_norm]
    exact ((lt_div_iff₀ (hp _)).mp (mem_ball.mp hz.2)).le
  have hd (z : ℝ) (hz : z ∈ U) :
      HasDerivWithinAt (fun y => a.a j y - y * a.a (j+1) t)
        (a.a (j+1) z - a.a (j+1) t) U z := by
    simpa only [one_mul] using! ((a.der j z hz.1).sub ((hasDerivAt_id' z).mul_const (a.a (j+1) t))).hasDerivWithinAt
      (s := U)
  have hr := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    ((convex_Ioo _ _).inter (convex_ball _ _)) hu hh
  rw [add_sub_cancel_left] at hr
  rw [show a.a j (t+h) - (t+h) * a.a (j+1) t - (a.a j t - t * a.a (j+1) t) =
      a.a j (t+h) - a.a j t - h * a.a (j+1) t by ring] at hr
  exact hr

lemma weights (hp : ∀ j, 0 < M j) (hq : QuasianalyticWeight M) :
    ∃ w : ℕ → ℕ → ℝ, ∀ a : Jet M,
      Tendsto (fun i => ∑ j ∈ Finset.range (i+1), w i j * a.a j 0) atTop (𝓝 (a.a 0 1)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have h1 : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have ann (L : (Jet M →ᵇ ℝ) →L[ℝ] ℝ) (hl : ∀ j, L (V M j 0) = 0) : L (V M 0 1) = 0 := by
    let g := fun j => L ∘ V M j
    have hd (j : ℕ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
        HasDerivAt (g j) (g (j+1) t) t :=
      L.hasFDerivAt.comp_hasDerivAt t (derV hp j ht)
    have he (j : ℕ) : EqOn (iteratedDeriv j (g 0)) (g j) (Ioo (-2 : ℝ) 2) := by
      induction j with
      | zero => simp only [iteratedDeriv_zero]; exact fun _ _ => rfl
      | succ j ih =>
        intro t ht
        rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
        exact (hd j t ht).deriv
    have hs : ContDiffOn ℝ ∞ (g 0) (Ioo (-2 : ℝ) 2) := by
      apply contDiffOn_of_differentiableOn_deriv
      intro j _
      exact (show DifferentiableOn ℝ (g j) (Ioo (-2 : ℝ) 2) from
        fun t ht => (hd j t ht).differentiableAt.differentiableWithinAt).congr
          ((iteratedDerivWithin_of_isOpen (n := j) isOpen_Ioo).trans (he j))
    apply hq (g 0) hs _ (fun j => (he j h0).trans (hl j)) h1
    refine ⟨‖L‖+1, 1, by positivity, by norm_num, ?_⟩
    intro j t ht
    rw [he j ht, one_pow, mul_one]
    apply (L.le_opNorm _).trans
    apply mul_le_mul (by linarith) _ (norm_nonneg _) (by positivity)
    apply (BoundedContinuousFunction.norm_le (hp j).le).mpr
    intro a
    rw [valV j ht]
    exact a.bd j t ht
  obtain ⟨w,hw⟩ := approx (fun j => V M j 0) (V M 0 1) ann
  refine ⟨w, fun a => ?_⟩
  let e : (Jet M →ᵇ ℝ) →L[ℝ] ℝ := evalCLM ℝ a
  have he (j : ℕ) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : e (V M j t) = a.a j t := valV j ht a
  have hh := (e.continuous.tendsto _).comp hw
  simpa only [Function.comp_def, map_sum, map_smul, he _ h0, he _ h1, smul_eq_mul] using hh

lemma lineDer {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo (-2 : ℝ) 2))
    (j : ℕ) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g t) t := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  have hd := hg.differentiableOn_iteratedDerivWithin (m := j) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) isOpen_Ioo.uniqueDiffOn
  exact (hd.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm).differentiableAt
    (isOpen_Ioo.mem_nhds ht)

end OMA.Aux_mo_145781

open OMA.Aux_mo_145781 Set Filter Metric Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_145781.main := by
  intro M hp _ hq
  obtain ⟨w,hw⟩ := weights hp hq
  refine ⟨w, ?_⟩
  rintro d _ f ⟨r,A,B,hr,ha,hb,hf,hbound⟩
  refine ⟨min (r/2) (1/B), by positivity, ?_⟩
  intro x hx
  rw [mem_ball, dist_zero_right, lt_min_iff] at hx
  let L : ℝ →L[ℝ] (Fin d → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hL (t : ℝ) : L t = t • x := rfl
  have hm : MapsTo L (Ioo (-2 : ℝ) 2) (ball 0 r) := by
    intro t ht
    rw [mem_ball, dist_zero_right, hL, norm_smul, Real.norm_eq_abs]
    have ht' : |t| < 2 := abs_lt.mpr ht
    exact (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg x)).trans_lt (by linarith [hx.1])
  let g := f ∘ L
  have hg : ContDiffOn ℝ ∞ g (Ioo (-2 : ℝ) 2) := hf.comp L.contDiff.contDiffOn hm
  have he (j : ℕ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      iteratedDeriv j g t = iteratedFDeriv ℝ j f (L t) (fun _ => x) := by
    have ho : IsOpen (L ⁻¹' ball 0 r) := isOpen_ball.preimage L.continuous
    have ht' : t ∈ L ⁻¹' ball 0 r := hm ht
    have eq := L.iteratedFDerivWithin_comp_right hf isOpen_ball.uniqueDiffOn ho.uniqueDiffOn
      (hm ht) (i := j) (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top))
    rw [iteratedFDerivWithin_of_isOpen j ho ht',
      iteratedFDerivWithin_of_isOpen j isOpen_ball (hm ht)] at eq
    unfold g
    rw [iteratedDeriv_eq_iteratedFDeriv, eq]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL]
  have bd (j : ℕ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      ‖iteratedDeriv j g t / A‖ ≤ M j := by
    rw [norm_div, Real.norm_of_nonneg ha.le, div_le_iff₀ ha, he j t ht]
    apply ((iteratedFDeriv ℝ j f (L t)).le_opNorm (fun _ => x)).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply (mul_le_mul_of_nonneg_right (hbound j _ (hm ht)) (pow_nonneg (norm_nonneg x) j)).trans
    have hu : B * ‖x‖ ≤ 1 := by rw [mul_comm]; exact ((lt_div_iff₀ hb).mp hx.2).le
    calc
      _ = M j * A * (B * ‖x‖)^j := by rw [mul_pow]; ring
      _ ≤ M j * A := mul_le_of_le_one_right (mul_nonneg (hp j).le ha.le)
        (pow_le_one₀ (by positivity) hu)
  let a : Jet M := ⟨fun j t => iteratedDeriv j g t / A, bd,
    fun j _ ht => (lineDer hg j ht).div_const A⟩
  have hh := (hw a).mul_const A
  have h0 (j : ℕ) : a.a j 0 * A = iteratedFDeriv ℝ j f 0 (fun _ => x) := by
    change iteratedDeriv j g 0 / A * A = _
    rw [div_mul_cancel₀ _ ha.ne', he j 0 (by norm_num), map_zero]
  have h1 : a.a 0 1 * A = f x := by
    change iteratedDeriv 0 g 1 / A * A = _
    rw [div_mul_cancel₀ _ ha.ne', iteratedDeriv_zero]
    simp [g, hL]
  simpa only [Finset.sum_mul, mul_assoc, h0, h1] using hh
