import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1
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

/-- A meromorphic coefficient regularized in the chart centered at p has the
same pole-order bound in any frame containing p. -/
lemma transport (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ)
    (u : M → Coordinates 1 → ℂ)
    (compat : ∀ i j x, D x = 0 → x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x))
    (p i : M) (hip : p ∈ (L.chart i).source)
    (h : Coordinates 1 → ℂ) (ha : AnalyticAt ℂ h (L.chart p p))
    (he : ∀ᶠ z in 𝓝 (L.chart p p), z ∈ (L.chart p).target → D ((L.chart p).symm z) = 0 →
      h z = (z 0 - (L.chart p p) 0) ^ D p * u p z) :
    ∃ k : Coordinates 1 → ℂ, AnalyticAt ℂ k (L.chart i p) ∧
      ∀ᶠ z in 𝓝 (L.chart i p), z ∈ (L.chart i).target → D ((L.chart i).symm z) = 0 →
        k z = (z 0 - (L.chart i p) 0) ^ D p * u i z := by
  let z₀ := L.chart i p
  let w₀ := L.chart p p
  let F := L.chart p ∘ (L.chart i).symm
  let ψ := e1CLE ∘ (L.chart i ∘ (L.chart p).symm) ∘ e1CLE.symm
  have hF : AnalyticAt ℂ F z₀ := chart_change L p i p (L.mem_source p) hip
  have hcenter : F z₀ = w₀ := congrArg (L.chart p) ((L.chart i).left_inv hip)
  have hψ : AnalyticAt ℂ ψ (e1CLE w₀) := chart_transition_holo_1D L i p _ ⟨w₀,
    ⟨(L.chart p).map_source (L.mem_source p),by simpa [w₀,(L.chart p).left_inv (L.mem_source p)] using hip⟩,rfl⟩
  let g := L.transition p i ∘ (L.chart p).symm
  have hg : AnalyticAt ℂ g w₀ := L.transition_holomorphic p i _ ⟨(L.chart p).map_source (L.mem_source p),
    by simpa [w₀,(L.chart p).left_inv (L.mem_source p)] using hip⟩
  have hgne : g w₀ ≠ 0 := by
    simpa [g,w₀,(L.chart p).left_inv (L.mem_source p)] using L.transition_ne p i p (L.mem_source p) hip
  let q := dslope ψ (e1CLE w₀)
  let k := fun z => (q (e1CLE (F z)))^(D p) * ((g (F z))^m)⁻¹ * h (F z)
  have hfcont : Tendsto F (𝓝 z₀) (𝓝 w₀) := hcenter ▸ hF.continuousAt
  refine ⟨k,?_,?_⟩
  · have hq : AnalyticAt ℂ (fun z => q (e1CLE (F z))) z₀ :=
      (show AnalyticAt ℂ (q ∘ e1CLE) (F z₀) by rw [hcenter]; exact (dividedDifference hψ).comp (e1CLE.analyticAt w₀)).comp hF
    have hg' := (hcenter.symm ▸ hg).comp hF
    have hne : (g (F z₀))^m ≠ 0 := pow_ne_zero m (hcenter.symm ▸ hgne)
    exact ((hq.pow _).mul ((hg'.pow _).inv hne)).mul ((show AnalyticAt ℂ h (F z₀) by rw [hcenter]; exact ha).comp hF)
  · have hnear : (L.chart i).target ∩ (L.chart i).symm ⁻¹' (L.chart p).source ∈ 𝓝 z₀ :=
      ((L.chart i).isOpen_inter_preimage_symm (L.chart p).open_source).mem_nhds
        ⟨(L.chart i).map_source hip, by simpa [z₀,(L.chart i).left_inv hip] using L.mem_source p⟩
    filter_upwards [hnear,hfcont.eventually he] with z hz hzreg
    intro ht hD
    let x := (L.chart i).symm z
    have hpx : x ∈ (L.chart p).source := hz.2
    have hix : x ∈ (L.chart i).source := (L.chart i).map_target ht
    have hpz : (L.chart p).symm (F z) = x := (L.chart p).left_inv hpx
    have hiz : L.chart i x = z := (L.chart i).right_inv ht
    have hh := hzreg ((L.chart p).map_source hpx) (hpz.symm ▸ hD)
    have hc := compat p i x hD hpx hix
    rw [hiz] at hc
    have hgval : g (F z) = L.transition p i x := congrArg (L.transition p i) hpz
    have hdiff : (e1CLE (F z) - e1CLE w₀) * q (e1CLE (F z)) = z 0 - z₀ 0 := by
      have hh := sub_smul_dslope ψ (e1CLE w₀) (e1CLE (F z))
      have e₁ : ψ (e1CLE (F z)) = z 0 := by
        change e1CLE (L.chart i ((L.chart p).symm (e1CLE.symm (e1CLE (F z))))) = z 0
        rw [e1CLE.symm_apply_apply,hpz,hiz]
        rfl
      have e₀ : ψ (e1CLE w₀) = z₀ 0 := by
        change e1CLE (L.chart i ((L.chart p).symm (e1CLE.symm (e1CLE (L.chart p p))))) = z₀ 0
        rw [e1CLE.symm_apply_apply,(L.chart p).left_inv (L.mem_source p)]
        rfl
      simpa only [q,smul_eq_mul,e₁,e₀] using hh
    change q (e1CLE (F z)) ^ D p * ((g (F z)) ^ m)⁻¹ * h (F z) = _
    rw [hh,hc,hgval,← hdiff,mul_pow]
    change _ = _ * (_ * u p (F z))
    change _ = _
    simp only [e1CLE_apply] at *
    ring

end
end FujitaPoleCoordinates

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro M _ _ _ L m D u htrans reg p i hi h
  obtain ⟨h,ha,he⟩ := h
  exact FujitaPoleCoordinates.transport L m D u htrans p i hi h ha he
