import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1
namespace OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_fujita_conjecture Complex Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators Real

/-- A smooth section with the specified local singular parts can be constructed
in the inverse tensor-power frame by cutting off each pole inside a coordinate disk. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Coordinates 1) M]
    [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ),
    ∀ c : (Σ p : D.support, Fin (min (D p) 2)) → ℂ, ∃ u : M → Coordinates 1 → ℂ,
      (∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) ∧
      (∀ i x, x ∈ (L.chart i).source → D x = 0 → ContDiffAt ℝ ∞ (u i) (L.chart i x)) ∧
      ∀ p : D.support, ∀ᶠ z in 𝓝 (L.chart p p), u p z =
        ∑ j : Fin (min (D p) 2), c ⟨p,j⟩ / (z 0 - (L.chart p p) 0) ^ (j.val+1)

/-- Dolbeault solvability on a compact complex curve. A smooth framewise
correction cancels the antiholomorphic derivative away from the punctures when
the boundary periods against all global dual holomorphic differentials vanish. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Coordinates 1) M]
    [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ),
    let frame := fun (v : M → Coordinates 1 → ℂ) => ∀ i j x,
      x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      v j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * v i (L.chart i x)
    ∀ u : M → Coordinates 1 → ℂ, frame u →
    (∀ i x, x ∈ (L.chart i).source → D x = 0 → ContDiffAt ℝ ∞ (u i) (L.chart i x)) →
    (∀ p : D.support, ∀ᶠ z in 𝓝[≠] (L.chart p p), DifferentiableAt ℂ (u p) z) →
    (∀ s : GlobalSection L (adjointTransition L m), ∃ R : D.support → ℝ, (∀ p, 0 < R p) ∧
      ∀ r : D.support → ℝ, (∀ p, 0 < r p ∧ r p ≤ R p) →
        (∑ p : D.support, ∮ z in C((L.chart p p) 0, r p),
          u p (fun _ => z) * s.val p (fun _ => z)) = 0) →
    ∃ v : M → Coordinates 1 → ℂ, frame v ∧
      (∀ i x, x ∈ (L.chart i).source → ContDiffAt ℝ ∞ (v i) (L.chart i x)) ∧
      ∀ i x, x ∈ (L.chart i).source → D x = 0 →
        let F := fun w : ℂ => u i (fun _ => w) - v i (fun _ => w)
        fderiv ℝ F ((L.chart i x) 0) I = I * fderiv ℝ F ((L.chart i x) 0) 1

/-- The boundary period of a pole of order at most two pairs its coefficients
with the value and the directional derivative of a test section. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) (s : GlobalSection L g)
    (p : M) (d : ℕ) (c : Fin (min d 2) → ℂ),
    let z₀ := (L.chart p p) 0
    ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r ≤ R →
      (∮ z in C(z₀,r), (∑ j, c j / (z-z₀)^(j.val+1)) * s.val p (fun _ => z)) =
        (2 * Real.pi * I) * ∑ j, c j *
          (if j.val = 0 then s.val p (L.chart p p)
           else fderiv ℂ (s.val p) (L.chart p p) (fun _ => 1))

lemma poles_differentiable {c z : Coordinates 1} (d : ℕ) (a : Fin (min d 2) → ℂ) (h : z ≠ c) :
    DifferentiableAt ℂ (fun y : Coordinates 1 => ∑ j, a j / (y 0 - c 0) ^ (j.val+1)) z := by
  have hn : z 0 - c 0 ≠ 0 := by
    intro he
    apply h
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact sub_eq_zero.mp he
  apply AnalyticAt.differentiableAt
  apply Finset.analyticAt_fun_sum
  intro j _
  apply analyticAt_const.div
  · exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z).sub analyticAt_const).pow _
  · exact pow_ne_zero _ hn

theorem main : H1 → H2 → H3 → OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro smooth solve residue M _ _ _ _ _ L m D hmass g J jet c hann
  obtain ⟨u,hug,hus,hup⟩ := smooth M L m D c
  let e : Coordinates 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  have e0 (x : Coordinates 1) : e x = x 0 := rfl
  have ev (z : ℂ) : e.symm z = fun _ => z := rfl
  have hpolar (p : D.support) : u p =ᶠ[𝓝 (L.chart p p)] (fun z => ∑ j, c ⟨p,j⟩ / (z 0 - (L.chart p p) 0) ^ (j.val+1)) := hup p
  have hdif (p : D.support) : ∀ᶠ z in 𝓝[≠] (L.chart p p), DifferentiableAt ℂ (u p) z := by
    filter_upwards [nhdsWithin_le_nhds (hpolar p).eventuallyEq_nhds, self_mem_nhdsWithin] with z hne hz
    exact (poles_differentiable (D p) (fun j => c ⟨p,j⟩) hz).congr_of_eventuallyEq hne
  have hpairs (s : GlobalSection L (adjointTransition L m)) := fun p : D.support =>
    residue M L _ s p (D p) (fun j => c ⟨p,j⟩)
  obtain ⟨v,hvg,hvs,hd⟩ := solve M L m D u hug hus hdif (by
    intro s
    choose R hr hr' using hpairs s
    have hex (p : D.support) : ∃ b : ℝ, 0 < b ∧ ∀ z ∈ ball (e (L.chart p p)) b,
        u p (e.symm z) = ∑ j, c ⟨p,j⟩ / (z-e (L.chart p p)) ^ (j.val+1) := by
      have hmap := (e.symm.continuousAt (x := e (L.chart p p))).tendsto
      rw [e.symm_apply_apply] at hmap
      have h := (hpolar p).comp_tendsto hmap
      obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp h
      exact ⟨b,hb,fun z hz => hb' hz⟩
    choose B hB hsmall using hex
    refine ⟨fun p => min (R p) (B p / 2), fun p => lt_min (hr p) (half_pos (hB p)), ?_⟩
    intro r hrule
    have hh (p : D.support) :
        (∮ z in C((L.chart p p) 0, r p), u p (fun _ => z) * s.val p (fun _ => z)) =
          (2 * Real.pi * I) * ∑ j, c ⟨p,j⟩ * jet s ⟨p,j⟩ := by
      refine (circleIntegral.integral_congr (hrule p).1.le ?_).trans
        (hr' p (r p) (hrule p).1 ((hrule p).2.trans (min_le_left _ _)))
      intro w hw
      have hw' : w ∈ ball (e (L.chart p p)) (B p) := Metric.mem_ball.mpr (by
        rw [e0,Metric.mem_sphere.mp hw]
        have := (hrule p).2.trans (min_le_right _ _)
        linarith [hB p])
      exact congrArg (fun a => a * s.val p (fun _ => w)) (hsmall p w hw')
    simp_rw [hh]
    rw [←Finset.mul_sum,←Fintype.sum_sigma',hann,mul_zero])
  let W (i : M) (z : Coordinates 1) := u i z - v i z
  have hW (i x : M) (hi : x ∈ (L.chart i).source) (hx : D x = 0) :
      DifferentiableAt ℂ (W i) (L.chart i x) := by
    let F (z : ℂ) := W i (e.symm z)
    have hreal : DifferentiableAt ℝ F (e (L.chart i x)) := by
      have hw : DifferentiableAt ℝ (W i) (L.chart i x) := ((hus i x hi hx).sub (hvs i x hi)).differentiableAt (by simp)
      have hw' : DifferentiableAt ℝ (W i) (e.symm (e (L.chart i x))) := by simpa only [e.symm_apply_apply] using hw
      exact hw'.comp _ (e.symm.differentiableAt.restrictScalars ℝ)
    have hcomplex : DifferentiableAt ℂ F (e (L.chart i x)) :=
      differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hreal,hd i x hi hx⟩
    simpa only [F,Function.comp_def,e.symm_apply_apply] using hcomplex.comp (L.chart i x) e.differentiableAt
  have hA (p : M) (hp : D p = 0) : AnalyticAt ℂ (W p) (L.chart p p) := by
    let ch := L.chart p
    have he := ch.tendsto_symm (L.mem_source p)
    have hopen : IsOpen ((D.support : Set M)ᶜ) := D.support.finite_toSet.isClosed.isOpen_compl
    have hg : p ∈ (D.support : Set M)ᶜ := by simpa [Finsupp.mem_support_iff] using hp
    have ht := ch.open_target.mem_nhds (ch.map_source (L.mem_source p))
    have h := (e.symm.continuousAt (x := e (ch p))).tendsto
    rw [e.symm_apply_apply] at h
    have hsc : AnalyticAt ℂ (W p ∘ e.symm) (e (ch p)) := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [h.eventually ht,h.eventually (he.eventually (hopen.mem_nhds hg))] with z hzt hfree
      have hzero : D (ch.symm (e.symm z)) = 0 := by simpa [Finsupp.mem_support_iff] using hfree
      have hdz := hW p _ (ch.map_target hzt) hzero
      rw [ch.right_inv hzt] at hdz
      exact hdz.comp z e.symm.differentiableAt
    simpa only [Function.comp_def,e.symm_apply_apply] using hsc.comp (e.analyticAt (ch p))
  refine ⟨W,?_,hA,?_⟩
  · intro i j x _ hi hj
    dsimp [W]
    rw [hug i j x hi hj,hvg i j x hi hj,mul_sub]
  · intro p
    let ch := L.chart (p : M)
    have he := ch.tendsto_symm (L.mem_source p)
    have hopen : IsOpen (((D.support.erase (p : M) : Finset M) : Set M)ᶜ) :=
      (D.support.erase (p : M)).finite_toSet.isClosed.isOpen_compl
    have hf : (p : M) ∈ (((D.support.erase (p : M) : Finset M) : Set M)ᶜ) := by simp
    have ht := ch.open_target.mem_nhds (ch.map_source (L.mem_source p))
    have h := (e.symm.continuousAt (x := e (ch p))).tendsto
    rw [e.symm_apply_apply] at h
    have huA : AnalyticAt ℂ (v p ∘ e.symm) (e (ch p)) := by
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      · have ha : Tendsto e.symm (𝓝[≠] (e (ch p))) (𝓝[≠] (ch p)) := by
          apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.mono_left nhdsWithin_le_nhds)
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact fun he => hz (by simpa using congrArg e he)
        filter_upwards [nhdsWithin_le_nhds (h.eventually ht),
          nhdsWithin_le_nhds (h.eventually (he.eventually (hopen.mem_nhds hf))),
          ha.eventually (hdif p),self_mem_nhdsWithin] with z hz hfree hu hn
        have hne : ch.symm (e.symm z) ≠ p := by
          intro hcontra
          apply hn
          have hh := congrArg ch hcontra
          rw [ch.right_inv hz] at hh
          simpa using congrArg e hh
        have hzero : D (ch.symm (e.symm z)) = 0 := by
          simpa [Finset.mem_erase,hne,Finsupp.mem_support_iff] using hfree
        have hh := hW p _ (ch.map_target hz) hzero
        change DifferentiableAt ℂ (W p) (ch (ch.symm (e.symm z))) at hh
        rw [ch.right_inv hz] at hh
        have hh' : DifferentiableAt ℂ (v p) (e.symm z) := by
          have hfun : (fun a => u p a - W p a) = v p := funext fun a => by simp [W]
          rw [←hfun]
          exact hu.sub hh
        exact hh'.comp z e.symm.differentiableAt
      · apply ContinuousAt.comp _ e.symm.continuousAt
        rw [e.symm_apply_apply]
        exact (hvs p p (L.mem_source p)).continuousAt
    have hvA : AnalyticAt ℂ (v p) (ch p) := by
      simpa only [Function.comp_def,e.symm_apply_apply] using huA.comp (e.analyticAt (ch p))
    refine ⟨fun z => -v p z,hvA.neg,?_⟩
    filter_upwards [hup p] with z hz hzt hfree
    let t := z 0 - (ch p) 0
    have hne : t ≠ 0 := by
      intro htzero
      have heq : z = ch p := by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact sub_eq_zero.mp htzero
      rw [heq,ch.left_inv (L.mem_source p)] at hfree
      exact (Finsupp.mem_support_iff.mp p.property) hfree
    change t ^ D p * (u p z - v p z) = _
    rw [hz,mul_sub,Finset.mul_sum]
    have hpow (j : Fin (min (D p) 2)) : t ^ D p * (c ⟨p,j⟩ / t^(j.val+1)) =
        c ⟨p,j⟩ * t^(D p - (j.val+1)) := by
      have hj : j.val+1 ≤ D p := (Nat.succ_le_of_lt j.isLt).trans (Nat.min_le_left _ _)
      have hfac : t ^ D p = t^(D p - (j.val+1)) * t^(j.val+1) := by rw [←pow_add,Nat.sub_add_cancel hj]
      rw [hfac]
      field_simp
    change (∑ j, t ^ D p * (c ⟨p,j⟩ / t^(j.val+1))) - t^D p * v p z = t^D p * (-v p z) + ∑ j, c ⟨p,j⟩ * t^(D p - (j.val+1))
    simp only [hpow,mul_neg]
    ring

end OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1
