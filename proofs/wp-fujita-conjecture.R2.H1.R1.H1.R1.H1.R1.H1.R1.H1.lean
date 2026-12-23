import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1
/- Coordinate chart helpers adapted from the earlier Antigravity curve formalization. -/
namespace FujitaR2H1

open OMA.S_wp_fujita_conjecture Set Filter
open scoped ContDiff Manifold Topology
noncomputable section
def e1CLE : Coordinates 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

lemma e1CLE_apply (z : Coordinates 1) : e1CLE z = z 0 := rfl
lemma e1CLE_symm_apply (w : ℂ) : e1CLE.symm w = fun _ => w := rfl
lemma chart_transition_holo_1D {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (i j : M) :
    AnalyticOnNhd ℂ (e1CLE ∘ (L.chart i ∘ (L.chart j).symm) ∘ e1CLE.symm)
      (e1CLE.toHomeomorph '' ((L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source)) := by
  set U := (L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source
  have hU : IsOpen U := (L.chart j).isOpen_inter_preimage_symm (L.chart i).open_source
  have hmem := IsManifold.compatible_of_mem_maximalAtlas (L.compatible j) (L.compatible i)
  have hcd := contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid hmem)
  have hphi_diff : DifferentiableOn ℂ (L.chart i ∘ (L.chart j).symm) U :=
    hcd.differentiableOn (by simp)
  refine DifferentiableOn.analyticOnNhd ?_ (e1CLE.toHomeomorph.isOpenMap U hU)
  rintro _ ⟨z, hz, rfl⟩
  have hd : DifferentiableAt ℂ (L.chart i ∘ (L.chart j).symm) z :=
    hphi_diff.differentiableAt (hU.mem_nhds hz)
  exact (e1CLE.differentiableAt.comp (e1CLE z)
    ((by simpa using hd : DifferentiableAt ℂ _ (e1CLE.symm (e1CLE z))).comp
      (e1CLE z) e1CLE.symm.differentiableAt)).differentiableWithinAt

end
end FujitaR2H1

namespace FujitaPoleCoordinates

open OMA.S_wp_fujita_conjecture FujitaR2H1 Filter Set
open scoped Topology Manifold ContDiff
noncomputable section

/-- The holomorphic divided difference of a one-variable holomorphic germ. -/
lemma dividedDifference {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (dslope f a) a := by
  obtain ⟨U,hf,hU,hUa⟩ := eventually_nhds_iff.mp ha.eventually_analyticAt
  have hd : DifferentiableOn ℂ f U := fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (hU.mem_nhds hUa)).mpr hd).analyticOnNhd hU a hUa

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]

/-- Holomorphy of a change of bundle charts at an overlap point. -/
lemma chart_change (L : HolomorphicLineBundle 1 M) (p i x : M)
    (hp : x ∈ (L.chart p).source) (hi : x ∈ (L.chart i).source) :
    AnalyticAt ℂ (L.chart p ∘ (L.chart i).symm) (L.chart i x) := by
  let f := L.chart p ∘ (L.chart i).symm
  have hz : L.chart i x ∈ (L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart p).source :=
    ⟨(L.chart i).map_source hi,by simpa only [mem_preimage,(L.chart i).left_inv hi] using hp⟩
  have h := chart_transition_holo_1D L p i (e1CLE (L.chart i x)) ⟨_,hz,rfl⟩
  have H := (e1CLE.symm.analyticAt _).comp (h.comp (e1CLE.analyticAt (L.chart i x)))
  simpa only [Function.comp_assoc,Function.comp_def,
    ContinuousLinearEquiv.symm_apply_apply] using H


end
end FujitaPoleCoordinates

namespace FujitaSmoothPoles
open OMA.S_wp_fujita_conjecture FujitaPoleCoordinates Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
noncomputable section

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]

/-- A compact coordinate disk at one marked point excludes the other marked points. -/
lemma supporting_disk (L : HolomorphicLineBundle 1 M) (S : Finset M) (p : S) :
    ∃ B : ContDiffBump (L.chart p p), closedBall (L.chart p p) B.rOut ⊆ (L.chart p).target ∧
      ∀ z ∈ closedBall (L.chart p p) B.rOut, ∀ q : S, (L.chart p).symm z = q → q = p := by
  classical
  let e := L.chart p
  let V := ((S.erase p : Finset M) : Set M)ᶜ
  have hV : IsOpen V := (S.erase p.val).finite_toSet.isClosed.isOpen_compl
  have hp : (p : M) ∈ V := by simp [V]
  have hcent : e p ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source (L.mem_source p), by simpa only [mem_preimage,e.left_inv (L.mem_source p)] using hp⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ((e.isOpen_inter_preimage_symm hV).mem_nhds hcent)
  let B : ContDiffBump (e p) := ⟨r/4,r/2,by positivity,by linarith⟩
  have hd : closedBall (e p) B.rOut ⊆ e.target ∩ e.symm ⁻¹' V :=
    fun z hz => hsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by change r/2 < r; linarith)))
  refine ⟨B,fun z hz => (hd hz).1,?_⟩
  intro z hz q he
  apply Subtype.ext
  by_contra hn
  have hfree := (hd hz).2
  change e.symm z ∉ S.erase (p : M) at hfree
  exact hfree (he ▸ Finset.mem_erase.mpr ⟨hn,q.property⟩)

def diskSet (L : HolomorphicLineBundle 1 M) (p : M) (B : ContDiffBump (L.chart p p)) : Set M :=
  (L.chart p).symm '' closedBall (L.chart p p) B.rOut

lemma diskSet_closed (L : HolomorphicLineBundle 1 M) (p : M) (B : ContDiffBump (L.chart p p))
    (hB : closedBall (L.chart p p) B.rOut ⊆ (L.chart p).target) :
    IsClosed (diskSet L p B) :=
  ((isCompact_closedBall _ _).image_of_continuousOn ((L.chart p).continuousOn_symm.mono hB)).isClosed

def polar (z₀ : Coordinates 1) {d : ℕ} (c : Fin (min d 2) → ℂ) (z : Coordinates 1) : ℂ :=
  ∑ j, c j / (z 0 - z₀ 0) ^ (j.val+1)

lemma polar_analytic {z₀ z : Coordinates 1} {d : ℕ} (c : Fin (min d 2) → ℂ) (h : z ≠ z₀) :
    AnalyticAt ℂ (polar z₀ c) z := by
  have hdiff : z 0 - z₀ 0 ≠ 0 := by
    intro he
    apply h
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact sub_eq_zero.mp he
  apply Finset.analyticAt_fun_sum
  intro j _
  apply analyticAt_const.div
  · exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z).sub analyticAt_const).pow _
  · exact pow_ne_zero _ hdiff

def localTerm (L : HolomorphicLineBundle 1 M) (m : ℕ) (p : M)
    (B : ContDiffBump (L.chart p p)) {d : ℕ} (c : Fin (min d 2) → ℂ) (i x : M) : ℂ := by
  classical
  exact if x ∈ (L.chart p).source then
    (L.transition p i x ^ m)⁻¹ * ((B (L.chart p x) : ℝ) : ℂ) * polar (L.chart p p) c (L.chart p x)
  else 0

lemma localTerm_zero (L : HolomorphicLineBundle 1 M) (m : ℕ) (p : M)
    (B : ContDiffBump (L.chart p p)) {d : ℕ} (c : Fin (min d 2) → ℂ) (i x : M)
    (hx : x ∉ diskSet L p B) : localTerm L m p B c i x = 0 := by
  classical
  by_cases hs : x ∈ (L.chart p).source
  · have hb : B.rOut ≤ dist (L.chart p x) (L.chart p p) := by
      by_contra! h
      exact hx ⟨L.chart p x,Metric.mem_closedBall.mpr h.le,(L.chart p).left_inv hs⟩
    simp [localTerm,hs,B.zero_of_le_dist hb]
  · simp [localTerm,hs]

lemma localTerm_glue (L : HolomorphicLineBundle 1 M) (m : ℕ) (p : M)
    (B : ContDiffBump (L.chart p p)) {d : ℕ} (c : Fin (min d 2) → ℂ) (i j x : M)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) :
    localTerm L m p B c j x = (L.transition i j x ^ m)⁻¹ * localTerm L m p B c i x := by
  classical
  by_cases hp : x ∈ (L.chart p).source
  · simp only [localTerm,if_pos hp,←L.transition_comp p i j x hp hi hj,mul_pow,mul_inv_rev]
    ring
  · simp [localTerm,hp]

lemma localTerm_smooth (L : HolomorphicLineBundle 1 M) (m : ℕ) (p : M)
    (B : ContDiffBump (L.chart p p)) (hB : closedBall (L.chart p p) B.rOut ⊆ (L.chart p).target)
    {d : ℕ} (c : Fin (min d 2) → ℂ) (i x : M) (hi : x ∈ (L.chart i).source) (hxp : x ≠ p) :
    ContDiffAt ℝ ∞ (fun z => localTerm L m p B c i ((L.chart i).symm z)) (L.chart i x) := by
  classical
  let e := L.chart i
  have hcont : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := e.tendsto_symm hi
  by_cases hxin : x ∈ diskSet L p B
  · obtain ⟨w,hw,rfl⟩ := hxin
    let x := (L.chart p).symm w
    have hp : x ∈ (L.chart p).source := (L.chart p).map_target (hB hw)
    have htr := L.transition_holomorphic i p (e x)
      ⟨e.map_source hi,by change (L.chart i).symm ((L.chart i) x) ∈ (L.chart p).source; rw [(L.chart i).left_inv hi]; exact hp⟩
    have hc := chart_change L p i x hp hi
    have hn : L.chart p x ≠ L.chart p p := fun he => hxp ((L.chart p).injOn hp (L.mem_source p) he)
    have hval : (L.chart p ∘ e.symm) (e x) = L.chart p x := congrArg (L.chart p) (e.left_inv hi)
    have hpol := (polar_analytic c hn).comp_of_eq hc hval
    have hsm : ContDiffAt ℝ ∞ (fun z => (L.transition i p (e.symm z)) ^ m *
        ((B (L.chart p (e.symm z)) : ℝ) : ℂ) * polar (L.chart p p) c (L.chart p (e.symm z))) (e x) :=
      (((htr.pow m).contDiffAt.restrict_scalars ℝ).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (B.contDiffAt.comp _ (hc.contDiffAt.restrict_scalars ℝ)))).mul
          (hpol.contDiffAt.restrict_scalars ℝ)
    apply hsm.congr_of_eventuallyEq
    filter_upwards [hcont.eventually ((L.chart p).open_source.mem_nhds hp),
      hcont.eventually (e.open_source.mem_nhds hi)] with z hz hzi
    let y := e.symm z
    have he := L.transition_comp p i p y hz hzi hz
    have hs := L.transition_comp p p p y hz hz hz
    have hne := L.transition_ne p p y hz hz
    have hone : L.transition p p y = 1 := (mul_eq_left₀ hne).mp hs
    have hinv : (L.transition p i y)⁻¹ = L.transition i p y := by
      rw [hone] at he
      exact (inv_eq_of_mul_eq_one_left he).symm.symm
    change localTerm L m p B c i y = L.transition i p y ^ m * _ * _
    change y ∈ (L.chart p).source at hz
    simp only [localTerm,if_pos hz,←inv_pow,hinv]
    rfl
  · have hzero : (fun z => localTerm L m p B c i (e.symm z)) =ᶠ[𝓝 (e x)] fun _ => 0 := by
      filter_upwards [hcont.eventually ((diskSet_closed L p B hB).isOpen_compl.mem_nhds hxin)] with z hz
      exact localTerm_zero L m p B c i _ hz
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- Global smooth polar data in the inverse tensor-power frame, with the
prescribed Laurent polynomial on a full neighborhood of every marked point. -/
theorem smooth_polar_model (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ)
    (c : (Σ p : D.support, Fin (min (D p) 2)) → ℂ) :
    ∃ u : M → Coordinates 1 → ℂ,
      (∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) ∧
      (∀ i x, x ∈ (L.chart i).source → D x = 0 →
        ContDiffAt ℝ ∞ (u i) (L.chart i x)) ∧
      ∀ p : D.support, u p =ᶠ[𝓝 (L.chart p p)] polar (L.chart p p) (fun j => c ⟨p,j⟩) := by
  classical
  choose B hB hdis using supporting_disk L D.support
  let term (p : D.support) (i x : M) := localTerm L m p (B p) (fun j => c ⟨p,j⟩) i x
  let u (i : M) (z : Coordinates 1) := ∑ p : D.support, term p i ((L.chart i).symm z)
  refine ⟨u,?_,?_,?_⟩
  · intro i j x hi hj
    simp only [u,(L.chart i).left_inv hi,(L.chart j).left_inv hj,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => localTerm_glue L m p (B p) _ i j x hi hj
  · intro i x hi hz
    apply ContDiffAt.sum
    intro p _
    apply localTerm_smooth L m p (B p) (hB p) _ i x hi
    intro he
    exact (Finsupp.mem_support_iff.mp p.property) (he ▸ hz)
  · intro p
    let e := L.chart p
    have hpt := e.map_source (L.mem_source p)
    have hother (q : D.support) (hqp : q ≠ p) : (p : M) ∉ diskSet L q (B q) := by
      rintro ⟨z,hz,he⟩
      exact hqp (hdis q z hz p he).symm
    have hzq (q : D.support) : ∀ᶠ z in 𝓝 (e p), q ≠ p → term q p (e.symm z) = 0 := by
      by_cases hqp : q = p
      · exact Eventually.of_forall fun _ h => (h hqp).elim
      filter_upwards [(e.tendsto_symm (L.mem_source p)).eventually
        ((diskSet_closed L q (B q) (hB q)).isOpen_compl.mem_nhds (hother q hqp))] with z hz
      exact fun _ => localTerm_zero L m q (B q) _ p _ hz
    filter_upwards [eventually_all.mpr hzq, e.open_target.mem_nhds hpt, (B p).eventuallyEq_one]
      with z hq hzt hfix
    change (∑ q : D.support, term q p (e.symm z)) = _
    rw [Finset.sum_eq_single p (fun q _ hn => hq q hn) (by simp)]
    have hs := e.map_target hzt
    have hone : L.transition p p (e.symm z) = 1 :=
      (mul_eq_left₀ (L.transition_ne p p _ hs hs)).mp (L.transition_comp p p p _ hs hs hs)
    change localTerm L m p (B p) _ p (e.symm z) = _
    have hz' : L.chart p (e.symm z) = z := e.right_inv hzt
    change B p z = 1 at hfix
    change e.symm z ∈ (L.chart (p : M)).source at hs
    simp only [localTerm,if_pos hs,hone,one_pow,inv_one,one_mul,hz',hfix,Complex.ofReal_one]


end
end FujitaSmoothPoles

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro M _ _ _ _ _ L m D c
  exact FujitaSmoothPoles.smooth_polar_model L m D c
