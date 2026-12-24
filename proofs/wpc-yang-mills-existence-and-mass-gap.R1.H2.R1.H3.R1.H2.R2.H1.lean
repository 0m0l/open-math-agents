import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2

/- Joint measurability on all ordered tubes.
   Credit: @rautej1

Use only the reconstruction hypotheses on analyticity, the imaginary
root and smoothness at separated points. Restrict to a complex line
through the imaginary slice and recover all its derivatives by real
difference quotients. Taylor disks propagate measurability. Continuity
in complex time then supplies joint Borel measurability.

No local domination estimate or spatial derivative of the continued
function is used. See also Eloitor's parent lemma line_analytic.
-/
open Filter Set Metric Complex Topology MeasureTheory
open scoped Classical

namespace SlicePropagation

variable {X : Type*} [MeasurableSpace X]

/- A pointwise limit only needs measurable approximants eventually. -/
lemma measurable_of_eventual {ι : Type*} (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated]
    {F : ι → X → ℂ} {f : X → ℂ} (hm : ∀ᶠ i in l, Measurable (F i))
    (lim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) : Measurable f := by
  let G (i : ι) := if Measurable (F i) then F i else fun _ => (0 : ℂ)
  refine measurable_of_tendsto_metrizable' (f := G) l (fun i => ?_) ?_
  · unfold G
    split
    · assumption
    · exact measurable_const
  · have eq : F =ᶠ[l] G := hm.mono fun i h => (if_pos h).symm
    exact (tendsto_pi_nhds.mpr lim).congr' eq

/- The derivative can be taken entirely along the real axis. -/
lemma measurable_derivative (F : X → ℂ → ℂ) (z : ℂ)
    (hd : ∀ x, DifferentiableAt ℂ (F x) z)
    (hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (z + t)) :
    Measurable fun x => deriv (F x) z := by
  have here : Measurable fun x => F x z := by simpa using hm.self_of_nhds
  have realLim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds
        (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  refine measurable_of_eventual (𝓝[≠] (0 : ℝ))
    (F := fun t x => (t : ℂ)⁻¹ • (F x (z + t) - F x z)) ?_ ?_
  · filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
    exact (ht.sub here).const_smul (t : ℂ)⁻¹
  · intro x
    exact (hasDerivAt_iff_tendsto_slope_zero.mp (hd x).hasDerivAt).comp realLim

/- Repeating real differentiation recovers the whole Taylor jet. -/
lemma measurable_jet (F : X → ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hol : ∀ x, DifferentiableOn ℂ (F x) (ball c r))
    (hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (c + t)) (n : ℕ) :
    Measurable fun x => iteratedDeriv n (F x) c := by
  have analy (x : X) (z : ℂ) (hz : z ∈ ball c r) (k : ℕ) :
      AnalyticAt ℂ (iteratedDeriv k (F x)) z := by
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact (hol x).analyticAt (isOpen_ball.mem_nhds hz)
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  suffices ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => iteratedDeriv n (F x) (c + t) by
    simpa using this.self_of_nhds
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hm
  | succ k ih =>
    have near : ∀ᶠ t : ℝ in 𝓝 0, c + (t : ℂ) ∈ ball c r := by
      have lim : Tendsto (fun t : ℝ => c + (t : ℂ)) (𝓝 0) (𝓝 c) := by
        simpa [Pi.add_def] using (continuous_const.add continuous_ofReal :
          Continuous (fun t : ℝ => c + (t : ℂ))).tendsto 0
      exact lim (ball_mem_nhds c hr)
    filter_upwards [near,ih.eventually_nhds] with t ht H
    simp only [iteratedDeriv_succ]
    apply measurable_derivative (fun x => iteratedDeriv k (F x)) _
      (fun x => (analy x _ ht k).differentiableAt)
    have lim : Tendsto (fun u : ℝ => t + u) (𝓝 0) (𝓝 t) := by
      simpa [Pi.add_def] using ((continuous_const.add continuous_id : Continuous (fun u : ℝ => t + u))).tendsto 0
    filter_upwards [lim H] with u hu
    simpa only [mem_preimage,mem_ofPred_eq,ofReal_add, add_assoc] using hu

lemma on_ball (F : X → ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hol : ∀ x, DifferentiableOn ℂ (F x) (ball c r))
    (hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (c + t))
    {z : ℂ} (hz : z ∈ ball c r) : Measurable fun x => F x z := by
  have eq (x : X) := (Complex.hasSum_taylorSeries_on_ball (hol x) hz).tsum_eq
  simp_rw [← eq]
  exact Measurable.tsum fun k => ((measurable_jet F c hr hol hm k).const_smul
    ((z - c)^k)).const_smul (k.factorial : ℂ)⁻¹

/- The domain may consist of any common neighbourhoods of a
connected set of centres. Measurability propagates both ways across
nearby centres, since both Taylor disks fit in the original one. -/
theorem along_centres {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (p : A → ℂ) (hp : Continuous p) (F : X → ℂ → ℂ)
    (hol : ∀ a, ∃ r : ℝ, 0 < r ∧ ∀ x, DifferentiableOn ℂ (F x) (ball (p a) r))
    (a₀ : A) (hm : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (p a₀ + t))
    (b : A) : Measurable fun x => F x (p b) := by
  let P (a : A) := ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (p a + t)
  have carry (a b : A) {r : ℝ} (hab : dist (p b) (p a) < r)
      (hf : ∀ x, DifferentiableOn ℂ (F x) (ball (p a) r)) (ha : P a) : P b := by
    have lim : Tendsto (fun t : ℝ => p b + (t : ℂ)) (𝓝 0) (𝓝 (p b)) := by
      simpa [Pi.add_def] using ((continuous_const.add continuous_ofReal :
        Continuous (fun t : ℝ => p b + (t : ℂ)))).tendsto 0
    filter_upwards [lim (isOpen_ball.mem_nhds (mem_ball.mpr hab))] with t ht
    exact on_ball F _ (dist_nonneg.trans_lt hab) hf ha ht
  have loc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    obtain ⟨r,hr,hf⟩ := hol a
    filter_upwards [hp.continuousAt (ball_mem_nhds (p a) (half_pos hr))] with b hb
    have hba := mem_ball.mp (show p b ∈ ball (p a) (r/2) from hb)
    apply propext
    constructor
    · apply carry b a (r := r/2) (by rwa [dist_comm])
      exact fun x => (hf x).mono (ball_subset_ball' (by linarith))
    · exact carry a b (hba.trans (half_lt_self hr)) hf
  have h : P b := (loc.apply_eq_of_preconnectedSpace a₀ b) ▸ (show P a₀ from hm)
  simpa using (show ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (p b + t) from h).self_of_nhds

end SlicePropagation

/- Joint measurability on any finite-dimensional tube stable under
real translation. The zero-variable case is included. -/
namespace TubeFamily

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

lemma joint (Ω : Set (Fin n → ℂ)) (hΩ : IsOpen Ω)
    (stable : ∀ z ∈ Ω, ∀ w : Fin n → ℂ, (∀ i, (w i).im = (z i).im) → w ∈ Ω)
    (K : (Fin n → ℂ) → X → ℂ) (hd : ∀ x, DifferentiableOn ℂ (fun z => K z x) Ω)
    (hm : ∀ u : Fin n → ℝ, (fun i => (u i : ℂ) * I) ∈ Ω →
      Measurable (K fun i => (u i : ℂ) * I)) :
    Measurable (fun p : Ω × X => K p.1 p.2) := by
  apply measurable_uncurry_of_continuous_of_measurable (u := fun z : Ω => K z)
  · intro x
    exact (hd x).continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  intro z
  let L (w : ℂ) : Fin n → ℂ :=
    fun i => (((z.val i).im : ℂ) + w * (z.val i).re) * I
  let p (r : ℝ) := -(r : ℂ) * I
  have line (r : ℝ) : L (p r) ∈ Ω := by
    refine stable z.val z.property _ fun i => ?_
    simp [L,p]
  have diff : Differentiable ℂ L := by unfold L; fun_prop
  let F (x : X) (w : ℂ) := K (L w) x
  have hol (a : ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ x, DifferentiableOn ℂ (F x) (ball (p a) r) := by
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
      (diff.continuous.continuousAt (hΩ.mem_nhds (line a)))
    exact ⟨r,hr,fun x => (hd x).comp diff.differentiableOn sub⟩
  have ini : ∀ᶠ t : ℝ in 𝓝 0, Measurable fun x => F x (p 0 + t) := by
    have tend : Tendsto (fun t : ℝ => L (p 0 + t)) (𝓝 0) (𝓝 (L (p 0))) := by
      have hh : Continuous (fun t : ℝ => L (p 0 + t)) := by
        exact diff.continuous.comp (continuous_const.add continuous_ofReal)
      simpa only [ofReal_zero,add_zero] using hh.tendsto 0
    filter_upwards [tend (hΩ.mem_nhds (line 0))] with t ht
    let u : Fin n → ℝ := fun i => (z.val i).im + t*(z.val i).re
    have e : L (p 0 + t) = fun i => (u i : ℂ) * I := by
      ext i
      simp [L,p,u]
    change L (p 0 + t) ∈ Ω at ht
    change Measurable (K (L (p 0 + t)))
    rw [e] at ht ⊢
    exact hm u ht
  have hl : L (p 1) = z.val := by
    funext i
    apply Complex.ext <;> simp [L,p]
  have h := SlicePropagation.along_centres p (by unfold p; fun_prop) F hol 0 ini 1
  change Measurable (K (L (p 1))) at h
  rwa [hl] at h

end TubeFamily

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

namespace ImaginaryRoot

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {n : ℕ}

lemma initial (hr : T.Reconstructed) (v : Fin n → T.Tag) (u : Fin n → ℝ)
    (hu : StrictMono u) : Continuous fun x : Fin n → Space =>
      T.continuation v (fun i => (u i : ℂ) * I) x := by
  let R (x : Fin n → Space) : Points n :=
    WithLp.toLp 2 fun i => WithLp.toLp 2
      (Fin.snoc (α := fun _ : Fin 4 => ℝ) (fun j => (x i) j) (u i))
  have ct : Continuous R := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp [Fin.snoc] <;> fun_prop
  have ht (x : Fin n → Space) (i : Fin n) : time (R x i) = u i := by
    exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) (u i) (fun j => (x i) j)
  have sp (x) : Hierarchy.spatialPoints (R x) = x := by
    funext i
    ext j
    simp [Hierarchy.spatialPoints, R, spatial]
  have tm (x) : StrictMono fun i => time (R x i) := by simpa only [ht] using hu
  have sep (x) : R x ∈ WilsonFamily.separated n := by
    intro i j h
    exact (tm x).injective (congrArg time h)
  have eq (x) : T.continuation v (fun i => (u i : ℂ) * I) x =
      T.correlation (some T.selected) v (R x) := by
    rw [← hr.root v (R x) (tm x), sp]
    have eq : Hierarchy.imaginaryTimes (R x) = fun i => (u i : ℂ) * I := by
      funext i
      exact congrArg (fun r : ℝ => (r : ℂ) * I) (ht x i)
    rw [eq]
  simp_rw [eq]
  exact (hr.smooth _ _).continuousOn.comp_continuous ct sep

lemma tube_open (n : ℕ) : IsOpen (Hierarchy.orderedTube n) := by
  have eq : Hierarchy.orderedTube n = ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
      {z : Fin n → ℂ | (z i).im < (z j).im} := by
    ext z
    simp only [Hierarchy.orderedTube, mem_ofPred_eq, mem_iInter, StrictMono]
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_im.comp (continuous_apply i))
        (continuous_im.comp (continuous_apply j))

end ImaginaryRoot

namespace ImaginaryRoot

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {n : ℕ}

/-- The continuation is jointly measurable for arbitrary arity, fields
and tube arguments, even with no spatial bounds away from imaginary times. -/
theorem continuation_joint (hr : T.Reconstructed) (v : Fin n → T.Tag) :
    Measurable (fun p : ↥(Hierarchy.orderedTube n) × (Fin n → Space) =>
      T.continuation v p.1 p.2) := by
  refine TubeFamily.joint _ (tube_open n) ?_ (T.continuation v) (hr.analytic v) ?_
  · intro z hz w he
    change StrictMono fun i => (w i).im
    simp_rw [he]
    exact hz
  · intro u hu
    change StrictMono (fun i => ((u i : ℂ) * I).im) at hu
    exact (initial hr v u (by simpa using hu)).measurable

theorem interior_slice (hr : T.Reconstructed) (v : Fin n → T.Tag)
    (h : Fin n → ℝ) (hh : StrictMono h) (z : ℂ) (hz : 0 < z.im) :
    Measurable fun x : Points n => T.continuation v
      (fun i => (time (x i) : ℂ) + z * h i) (Hierarchy.spatialPoints x) := by
  let L (x : Points n) : Fin n → ℂ := fun i => (time (x i) : ℂ) + z * h i
  have hc : Continuous L := by unfold L time; fun_prop
  have tube (x : Points n) : L x ∈ Hierarchy.orderedTube n := by
    show StrictMono fun i => (L x i).im
    intro i j hij
    simpa [L] using mul_lt_mul_of_pos_left (hh hij) hz
  have sp : Continuous (Hierarchy.spatialPoints (n := n)) := by
    unfold Hierarchy.spatialPoints spatial
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro j
    fun_prop
  exact (continuation_joint hr v).comp ((hc.subtype_mk tube).prodMk sp).measurable

end ImaginaryRoot

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R2.H1 := by
  intro g C order T _ _ _ _ hT _ _
  dsimp only
  intro z hz
  apply Measurable.aestronglyMeasurable
  apply ImaginaryRoot.interior_slice hT.reconstruction (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩)
    ![-1,1] _ z hz
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  norm_num

