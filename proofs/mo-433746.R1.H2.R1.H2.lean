import OMAReductions.R_mo_433746_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# MO 433746, the Dirichlet half-Laplacian on an interval

The half-line phase and quasimode method follow Kulczycki, Kwaśnicki,
Małecki and Stós, https://arxiv.org/abs/0906.3113. The strict comparison
with period-four sine and cosine spaces identifies each index and parity.
The interval cutoff estimate then gives the asymptotic error through
the weak form and spectral Parseval identities.

The weak-to-pointwise infrastructure reuses the companion proof of
mo-433746.R1.H1 with a general L² right-hand side. Attribution for the
adapted TauCeti line-removability argument is included below.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real BigOperators

namespace OMA.MO433746IntervalSpectrum

open OMA.S_mo_433746

noncomputable def bandEdge (j : ℕ) : ℝ := (j:ℝ)*Real.pi/2
noncomputable def modeCenter (j : ℕ) : ℝ := bandEdge (j+1) - Real.pi/8
noncomputable def modeSign (j : ℕ) : ℝ := if j % 2 = 0 then 1 else -1

noncomputable def pairing (f g : ℝ → ℝ) : ℝ := ∫ x in interval, f x * g x

def reflect (f : ℝ → ℝ) : ℝ → ℝ := fun x => f (-x)

def OrderedModes (e : ℕ → ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  Monotone e ∧ (∀ j, 0 < e j) ∧ (∀ j, IsWeakEigenfunction (u j) (e j)) ∧
  (∀ j, Continuous (u j)) ∧
  (∀ j k, pairing (u j) (u k) = if j = k then 1 else 0) ∧
  (∀ f g : ℝ → ℝ, IsFormDomain f → IsFormDomain g →
    (∀ j, pairing f (u j) = pairing g (u j)) → f =ᵐ[volume] g)

def InBands (e : ℕ → ℝ) : Prop :=
  ∀ j, bandEdge j ≤ e j ∧ e j < bandEdge (j+1)

def TailRayleigh (e : ℕ → ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ m f, IsFormDomain f → (∀ k < m, pairing f (u k) = 0) →
    e m * pairing f f ≤ energy f f

def ParityTests (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ j, ∃ f : ℝ → ℝ, IsFormDomain f ∧ (∀ x, f (-x) = modeSign j * f x) ∧
    0 < pairing f f ∧ (∀ k < j, pairing f (u k) = 0) ∧
    energy f f < bandEdge (j+1) * pairing f f

private theorem bandEdge_mono : Monotone bandEdge := by
  intro i j h
  unfold bandEdge
  gcongr

theorem strictly_ordered_of_bands {e : ℕ → ℝ} (hb : InBands e) :
    StrictMono e := by
  intro j k hjk
  exact (hb j).2.trans_le ((bandEdge_mono (Nat.succ_le_of_lt hjk)).trans (hb k).1)

private theorem pairing_comm (f g : ℝ → ℝ) : pairing f g = pairing g f := by
  simp only [pairing, mul_comm (f _)]

private theorem pairing_mul_left (c : ℝ) (f g : ℝ → ℝ) :
    pairing (fun x => c * f x) g = c * pairing f g := by
  simp only [pairing, mul_assoc, integral_const_mul]

private theorem pairing_congr_right (f : ℝ → ℝ) {g h : ℝ → ℝ} (hh : g =ᵐ[volume] h) :
    pairing f g = pairing f h := integral_congr_ae (ae_restrict_of_ae (Filter.EventuallyEq.rfl.mul hh))

private theorem pairing_congr_left {f g : ℝ → ℝ} (hh : f =ᵐ[volume] g) (h : ℝ → ℝ) :
    pairing f h = pairing g h := integral_congr_ae (ae_restrict_of_ae (hh.mul Filter.EventuallyEq.rfl))

private theorem neg_mem_iff (x : ℝ) : -x ∈ interval ↔ x ∈ interval := by
  change (-1 < -x ∧ -x < 1) ↔ (-1 < x ∧ x < 1)
  constructor <;> intro hx <;> exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem neg_pair_preimage : (fun x : ℝ => -x) ⁻¹' interval = interval :=
  Set.ext neg_mem_iff

private theorem reflect_pairing (f g : ℝ → ℝ) : pairing (reflect f) (reflect g) = pairing f g := by
  have H := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun x => f x * g x) interval
  rwa [neg_pair_preimage] at H

private noncomputable abbrev ppvol : Measure (ℝ × ℝ) := volume.prod volume

private def negBoth (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, -z.2)

private theorem negBoth_measurePreserving : MeasurePreserving negBoth ppvol ppvol :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

private theorem negBoth_measurableEmbedding : MeasurableEmbedding negBoth :=
  ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding

private noncomputable def integrand (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) * (g z.1 - g z.2)/(z.1-z.2)^2

private theorem integrand_reflect (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    integrand (reflect f) (reflect g) z = integrand f g (negBoth z) := by
  unfold integrand reflect negBoth
  simp only [show -z.1 - -z.2 = -(z.1-z.2) by ring, neg_sq]

private theorem weak_reflect {f : ℝ → ℝ} {a : ℝ} (hf : IsWeakEigenfunction f a) :
    IsWeakEigenfunction (reflect f) a := by
  have hform {g : ℝ → ℝ} (hg : IsFormDomain g) : IsFormDomain (reflect g) := by
    refine ⟨hg.1.comp_measurePreserving (Measure.measurePreserving_neg volume), ?_, ?_⟩
    · have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hg.2.1
      filter_upwards [hp] with x hx hxi
      exact hx (fun hi => hxi ((neg_mem_iff x).mp hi))
    · have hi : Integrable (integrand g g) ppvol := by
        have h := hg.2.2
        change Integrable (fun z : ℝ × ℝ => (g z.1-g z.2)^2/(z.1-z.2)^2) ppvol at h
        unfold integrand
        simpa only [pow_two] using h
      have h := (negBoth_measurePreserving.integrable_comp_emb negBoth_measurableEmbedding).mpr hi
      change Integrable (fun z : ℝ × ℝ => (reflect g z.1 - reflect g z.2)^2/(z.1-z.2)^2) ppvol
      change Integrable (fun z => integrand g g (negBoth z)) ppvol at h
      rw [show (fun z => integrand g g (negBoth z)) = integrand (reflect g) (reflect g)
        from funext (fun z => (integrand_reflect g g z).symm)] at h
      unfold integrand at h
      simpa only [pow_two] using h
  have hre (g h : ℝ → ℝ) : energy (reflect g) (reflect h) = energy g h := by
    change (∫ z, integrand (reflect g) (reflect h) z ∂ppvol) / _ =
      (∫ z, integrand g h z ∂ppvol) / _
    simp only [integrand_reflect, negBoth_measurePreserving.integral_comp negBoth_measurableEmbedding
      (integrand g h)]
  have hre' (g : ℝ → ℝ) : reflect (reflect g) = g := by funext x; simp [reflect]
  exact ⟨hform hf.1, fun g hg => by
    have H := hf.2 (reflect g) (hform hg)
    change energy f (reflect g) = a * pairing f (reflect g) at H
    rw [← hre f (reflect g), hre', ← reflect_pairing f (reflect g), hre' g] at H
    exact H⟩

private theorem const_mul_form {f : ℝ → ℝ} (hf : IsFormDomain f) (c : ℝ) :
    IsFormDomain (fun x => c * f x) := by
  refine ⟨hf.1.const_mul c, ?_, ?_⟩
  · filter_upwards [hf.2.1] with x hx hxi
    simp [hx hxi]
  · convert hf.2.2.const_mul (c ^ 2) using 1
    funext z
    rw [← mul_sub, mul_pow, mul_div_assoc]

private theorem mode_orthogonal_of_ne {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsWeakEigenfunction f a) (hg : IsWeakEigenfunction g b) (h : a ≠ b) :
    pairing f g = 0 := by
  have hs : energy f g = energy g f := by simp only [energy, mul_comm (f _ - f _)]
  rw [hf.2 g hg.1, hg.2 f hf.1] at hs
  change a * pairing f g = b * pairing g f at hs
  rw [pairing_comm g f] at hs
  exact (mul_eq_zero.mp (show (a-b)*pairing f g = 0 by linarith)).resolve_left (sub_ne_zero.mpr h)

/-- A parity trial vector below the upper band edge forces the eigenmode in
that band to have the parity of the trial vector. -/
theorem parity_of_band_tests {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : OrderedModes e u) (hb : InBands e) (hr : TailRayleigh e u)
    (ht : ParityTests u) :
    ∀ j x, u j (-x) = if j % 2 = 0 then u j x else -u j x := by
  rcases hm with ⟨hmon, hpos, hw, hc, horth, hsep⟩
  have hstr := strictly_ordered_of_bands hb
  intro j x
  obtain ⟨f, hf, hfs, hfm, hfo, hfe⟩ := ht j
  have hfn : pairing f (u j) ≠ 0 := by
    intro hz
    have hl := hr (j+1) f hf (fun k hk =>
      ((Nat.lt_succ_iff.mp hk).lt_or_eq).elim (hfo k) (fun h => h ▸ hz))
    have hh := mul_le_mul_of_nonneg_right (hb (j+1)).1 hfm.le
    exact (hfe.not_ge (hh.trans hl))
  let v := reflect (u j)
  let c := pairing v (u j)
  have hv := weak_reflect (hw j)
  have hcoeff (k : ℕ) : pairing v (u k) = pairing (fun y => c * u j y) (u k) := by
    rw [pairing_mul_left, horth]
    by_cases h : j = k
    · subst k
      simp [c]
    · rw [if_neg h, mul_zero]
      exact mode_orthogonal_of_ne hv (hw k) (fun he => h (hstr.injective he))
  have hv_ae := hsep v (fun y => c*u j y) hv.1 (const_mul_form (hw j).1 c) hcoeff
  have hproj : pairing f v = c * pairing f (u j) := by
    rw [pairing_congr_right f hv_ae, pairing_comm f, pairing_mul_left, pairing_comm (u j)]
  have hrf : reflect f = fun y => modeSign j * f y := funext hfs
  have hfv : pairing f v = modeSign j * pairing f (u j) := by
    have H := reflect_pairing (reflect f) (u j)
    change pairing (reflect (reflect f)) v = pairing (reflect f) (u j) at H
    have hn : reflect (reflect f) = f := by funext y; simp [reflect]
    rw [hn, hrf, pairing_mul_left] at H
    exact H
  have hcs : c = modeSign j :=
    mul_right_cancel₀ hfn (hproj.symm.trans hfv)
  have hv_eq : v = fun y => c * u j y :=
    Measure.eq_of_ae_eq hv_ae ((hc j).comp continuous_neg) (continuous_const.mul (hc j))
  change v x = _
  rw [congrFun hv_eq x, hcs]
  by_cases h : j % 2 = 0 <;> simp [modeSign, h]

/-- An abstract residual bound against a sequence of mode coefficients implies
that an eigenvalue is in the residual window. -/
theorem mode_near_of_residual (e a : ℕ → ℝ) (μ δ m : ℝ)
    (hδ : 0 < δ) (_hm : 0 < m)
    (hs : HasSum (fun j => (a j)^2) m)
    (hr : Summable (fun j => (e j-μ)^2*(a j)^2))
    (hbound : (∑' j, (e j-μ)^2*(a j)^2) < δ^2 * m) :
    ∃ j, |e j-μ| < δ := by
  by_contra! h
  have hmono (j : ℕ) : δ^2 * (a j)^2 ≤ (e j-μ)^2*(a j)^2 := by
    have h' := (sq_le_sq₀ hδ.le (abs_nonneg _)).mpr (h j)
    rw [sq_abs] at h'
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
  have H := (hs.summable.mul_left (δ^2)).tsum_le_tsum hmono hr
  rw [tsum_mul_left, hs.tsum_eq] at H
  exact hbound.not_ge H

/-- Once there is one eigenvalue per band, no trace or index-counting estimate
is required to identify the eigenvalue located by a small residual. -/
theorem identify_mode_in_window {e : ℕ → ℝ} (hb : InBands e)
    {j k : ℕ} {δ : ℝ} (hδ : δ ≤ Real.pi/8)
    (h : |e k - modeCenter j| < δ) : k = j := by
  have hwin := abs_lt.mp h
  have hp := Real.pi_pos
  have hc : modeCenter j = bandEdge j + 3*Real.pi/8 := by
    unfold modeCenter bandEdge
    push_cast
    ring
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hr
  · have H := (hb k).2.trans_le (bandEdge_mono (Nat.succ_le_of_lt hl))
    linarith [hwin.1]
  · have H := (bandEdge_mono (Nat.succ_le_of_lt hr)).trans (hb k).1
    unfold modeCenter at hwin
    linarith [hwin.2]

theorem rate_of_tail_windows {e : ℕ → ℝ} (hb : InBands e)
    (A : ℝ) (hA : 0 < A) (N : ℕ)
    (h : ∀ j ≥ N, ∃ k, |e k - modeCenter j| < A / ((j : ℝ)+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, |e j - modeCenter j| ≤ C / ((j : ℝ)+1) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (8*A/Real.pi)
  let R := max N M
  let err := fun j : ℕ => |e j - modeCenter j| * ((j:ℝ)+1)
  let C := A + ∑ j ∈ Finset.range R, err j
  have he (j : ℕ) : 0 ≤ err j := by unfold err; positivity
  have hsum : 0 ≤ ∑ j ∈ Finset.range R, err j := Finset.sum_nonneg (fun _ _ => he _)
  have hC : A ≤ C := le_add_of_nonneg_right hsum
  refine ⟨C, hA.trans_le hC, fun j => ?_⟩
  have hj : 0 < (j:ℝ)+1 := by positivity
  by_cases hjR : j < R
  · rw [le_div_iff₀ hj]
    change err j ≤ C
    exact (Finset.single_le_sum (f := err) (fun i _ => he i) (Finset.mem_range.mpr hjR)).trans
      (le_add_of_nonneg_left hA.le)
  · have hJ : R ≤ j := le_of_not_gt hjR
    have hNj : N ≤ j := (le_max_left _ _).trans hJ
    have hMj : M ≤ j := (le_max_right _ _).trans hJ
    have hc : (M : ℝ) ≤ (j:ℝ) := by exact_mod_cast hMj
    have hsmall : A / ((j:ℝ)+1) ≤ Real.pi/8 := by
      rw [div_le_iff₀ hj]
      have hM' := (div_lt_iff₀ Real.pi_pos).mp hM
      nlinarith only [hM', mul_nonneg (sub_nonneg.mpr hc) Real.pi_pos.le, Real.pi_pos]
    obtain ⟨k, hk⟩ := h j hNj
    have heq := identify_mode_in_window hb hsmall hk
    subst k
    exact hk.le.trans (div_le_div_of_nonneg_right hC hj.le)

end OMA.MO433746IntervalSpectrum

namespace OMA.MO433746IntervalSpectrum
open OMA.S_mo_433746
open scoped RealInnerProductSpace
noncomputable abbrev U := Lp ℝ 2 (volume : Measure ℝ)
noncomputable abbrev V := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

noncomputable def quotient (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) / (z.1 - z.2)

def zeroOutside (f : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → f x = 0

def graphSet : Set (U × V) :=
  {w | zeroOutside w.1 ∧ w.2 =ᵐ[volume] quotient w.1}

private theorem ae_fst {p : ℝ → Prop} (hp : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z.1 :=
  MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hp

private theorem ae_snd {p : ℝ → Prop} (hp : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z.2 :=
  MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hp

theorem quotient_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    quotient f =ᵐ[volume] quotient g := by
  filter_upwards [ae_fst h, ae_snd h] with z h₁ h₂
  simp [quotient, h₁, h₂]

private theorem quotient_meas {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (quotient f) volume := by
  change AEStronglyMeasurable (fun z : ℝ × ℝ => (f z.1 - f z.2) / (z.1 - z.2)) volume
  simp only [div_eq_mul_inv]
  exact ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul (by
      fun_prop : Measurable (fun z : ℝ × ℝ => (z.1 - z.2)⁻¹)).aestronglyMeasurable

theorem isFormDomain_iff_quotient {f : ℝ → ℝ} : IsFormDomain f ↔
    MemLp f 2 volume ∧ zeroOutside f ∧ MemLp (quotient f) 2 volume := by
  constructor <;> rintro ⟨hl, hs, hq⟩ <;> refine ⟨hl, hs, ?_⟩
  · apply (memLp_two_iff_integrable_sq (quotient_meas hl.aestronglyMeasurable)).2
    simpa [quotient, div_pow] using hq
  · have hi := (memLp_two_iff_integrable_sq (quotient_meas hl.aestronglyMeasurable)).1 hq
    simpa [quotient, div_pow] using hi

theorem isFormDomain_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    IsFormDomain f ↔ IsFormDomain g := by
  have hs : zeroOutside f ↔ zeroOutside g := by
    constructor <;> intro hh
    · filter_upwards [h, hh] with x hx h' hi
      rw [← hx, h' hi]
    · filter_upwards [h, hh] with x hx h' hi
      rw [hx, h' hi]
  simp only [isFormDomain_iff_quotient, memLp_congr_ae h, hs,
    memLp_congr_ae (quotient_congr h)]

theorem isFormDomain_iff_graph {f : ℝ → ℝ} : IsFormDomain f ↔
    ∃ w ∈ graphSet, (w.1 : ℝ → ℝ) =ᵐ[volume] f := by
  constructor
  · rw [isFormDomain_iff_quotient]
    rintro ⟨hf, hs, hq⟩
    refine ⟨(hf.toLp f, hq.toLp (quotient f)), ⟨?_, ?_⟩, hf.coeFn_toLp⟩
    · filter_upwards [hf.coeFn_toLp, hs] with x hx h' hi
      rw [hx, h' hi]
    · exact hq.coeFn_toLp.trans (quotient_congr hf.coeFn_toLp).symm
  · rintro ⟨w, ⟨ws, wq⟩, hf⟩
    apply (isFormDomain_congr hf).1
    exact isFormDomain_iff_quotient.2 ⟨Lp.memLp w.1, ws, (Lp.memLp w.2).ae_eq wq⟩

theorem graph_energy {u v : U × V} (hu : u ∈ graphSet) (hv : v ∈ graphSet) :
    energy u.1 v.1 = inner ℝ u.2 v.2 / (2 * Real.pi) := by
  unfold energy
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu.2, hv.2] with z hz hz'
  rw [Real.inner_apply, hz, hz', quotient, quotient, div_mul_div_comm, pow_two]

theorem isClosed_graphSet : IsClosed graphSet := by
  apply IsSeqClosed.isClosed
  intro w x hw hx
  obtain ⟨a, ha, hax⟩ := (tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto x).comp hx)).exists_seq_tendsto_ae
  have ht := ((continuous_snd.tendsto x).comp hx).comp ha.tendsto_atTop
  obtain ⟨b, hb, hbx⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hfst : ∀ᵐ y ∂(volume : Measure ℝ),
      Tendsto (fun n => (w (a (b n))).1 y) atTop (𝓝 (x.1 y)) := by
    filter_upwards [hax] with y hy
    exact hy.comp hb.tendsto_atTop
  have hs : ∀ᵐ y ∂(volume : Measure ℝ), ∀ n, y ∉ interval → (w n).1 y = 0 :=
    ae_all_iff.2 fun n => (hw n).1
  have hq : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ∀ n, (w n).2 z = quotient (w n).1 z :=
    ae_all_iff.2 fun n => (hw n).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hs, hfst] with y hy ht hyo
    have he : (fun n => (w (a (b n))).1 y) = fun _ => 0 := funext fun n => hy _ hyo
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · filter_upwards [hq, ae_fst hfst, ae_snd hfst, hbx] with z hz hz₁ hz₂ ht
    have hlim : Tendsto (fun n => quotient (w (a (b n))).1 z) atTop (𝓝 (quotient x.1 z)) :=
      (hz₁.sub hz₂).div_const _
    have he : (fun n => (w (a (b n))).2 z) = fun n => quotient (w (a (b n))).1 z :=
      funext fun n => hz _
    change Tendsto (fun n => (w (a (b n))).2 z) atTop (𝓝 (x.2 z)) at ht
    rw [he] at ht
    exact tendsto_nhds_unique ht hlim

private theorem quotient_add (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    quotient (f + g) z = quotient f z + quotient g z := by
  have h : f z.1 + g z.1 - (f z.2 + g z.2) =
      (f z.1 - f z.2) + (g z.1 - g z.2) := by ring
  simp only [quotient, Pi.add_apply, h, add_div]

private theorem quotient_smul (c : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :
    quotient (c • f) z = c * quotient f z := by
  simp only [quotient, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc]

noncomputable def graphSubmodule : Submodule ℝ (U × V) where
  carrier := graphSet
  zero_mem' := by
    change zeroOutside (⇑(0 : U)) ∧ (⇑(0 : V)) =ᵐ[volume] quotient (⇑(0 : U))
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
      exact hx
    · have hq := quotient_congr (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ)), hq] with z hz hz'
      rw [hz, hz']
      simp [quotient]
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · change zeroOutside (⇑(u.1 + v.1))
      filter_upwards [hu.1, hv.1, Lp.coeFn_add u.1 v.1] with x hx hy hz hi
      rw [hz]
      change u.1 x + v.1 x = 0
      rw [hx hi, hy hi, add_zero]
    · change (⇑(u.2 + v.2)) =ᵐ[volume] quotient (⇑(u.1 + v.1))
      have hq := quotient_congr (Lp.coeFn_add u.1 v.1)
      filter_upwards [hu.2, hv.2, Lp.coeFn_add u.2 v.2, hq] with z hx hy hz hq'
      rw [hz, hq', quotient_add]
      change u.2 z + v.2 z = _
      rw [hx, hy]
  smul_mem' c u hu := by
    refine ⟨?_, ?_⟩
    · change zeroOutside (⇑(c • u.1))
      filter_upwards [hu.1, Lp.coeFn_smul c u.1] with x hx hy hi
      simp [hy, hx hi]
    · change (⇑(c • u.2)) =ᵐ[volume] quotient (⇑(c • u.1))
      have hq := quotient_congr (Lp.coeFn_smul c u.1)
      filter_upwards [hu.2, Lp.coeFn_smul c u.2, hq] with z hx hy hz
      simp [hy, hz, quotient_smul, hx, smul_eq_mul]

instance : CompleteSpace graphSubmodule := isClosed_graphSet.completeSpace_coe

private theorem integral_sq_eq_norm_sq {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (f : Lp ℝ 2 μ) : (∫ x, (f x) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

/-- Coercivity from the unit-length exterior interval `(2,3)`. -/
theorem graph_coercive (w : U × V) (hw : w ∈ graphSet) :
    ‖w.1‖ ^ 2 ≤ 16 * ‖w.2‖ ^ 2 := by
  let J := Set.Ioo (2 : ℝ) 3
  let μ : Measure ℝ := volume
  let ν : Measure ℝ := μ.restrict J
  have hμ : μ.prod μ = (volume : Measure (ℝ × ℝ)) := rfl
  have hle : μ.prod ν ≤ μ.prod μ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hv : ν Set.univ = 1 := by
    norm_num [ν, μ, J, Measure.restrict_apply, Real.volume_Ioo]
  have hvInt : ∫ _y, (1 : ℝ) ∂ν = 1 := by simp [hv, integral_const, Measure.real]
  have hy : ∀ᵐ y ∂ν, y ∈ J := ae_restrict_mem measurableSet_Ioo
  have huSq : Integrable (fun x => (w.1 x)^2) μ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable w.1)).1 (Lp.memLp w.1)
  have hqSq : Integrable (fun z => (w.2 z)^2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable w.2)).1 (Lp.memLp w.2)
  have hleft : Integrable (fun z : ℝ × ℝ => (w.1 z.1)^2) (μ.prod ν) := by
    have hyInt : Integrable (fun _ : ℝ => (1 : ℝ)) ν :=
      integrable_const_iff.2 (Or.inr ⟨by rw [hv]; exact ENNReal.one_lt_top⟩)
    simpa using huSq.mul_prod hyInt
  have hc : ∀ᵐ z ∂(μ.prod ν), (w.1 z.1)^2 ≤ 16 * (w.2 z)^2 := by
    have hxzero := ae_mono hle (ae_fst hw.1)
    have hyzero := ae_mono hle (ae_snd hw.1)
    have hzq := ae_mono hle hw.2
    filter_upwards [hxzero, hyzero, hzq, Measure.quasiMeasurePreserving_snd.ae hy]
      with z hxs hys hq hj
    by_cases hxi : z.1 ∈ interval
    · have hx : -1 < z.1 ∧ z.1 < 1 := hxi
      have hy : 2 < z.2 ∧ z.2 < 3 := hj
      have hz : z.2 ∉ interval := by intro hi; exact (not_lt_of_ge (by linarith : 1 ≤ z.2)) hi.2
      have hxy : z.1 - z.2 ≠ 0 := by linarith [hx.2, hy.1]
      have he : w.2 z * (z.1 - z.2) = w.1 z.1 := by
        rw [hq, quotient, hys hz, sub_zero, div_mul_cancel₀ _ hxy]
      have hdist : (z.1 - z.2)^2 ≤ 16 := by
        have ha : |z.1 - z.2| ≤ 4 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        nlinarith [abs_nonneg (z.1 - z.2), sq_abs (z.1 - z.2)]
      rw [← he, mul_pow]
      calc
        _ ≤ (w.2 z)^2 * 16 := mul_le_mul_of_nonneg_left hdist (sq_nonneg (w.2 z))
        _ = _ := mul_comm _ _
    · simpa only [hxs hxi, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (w.2 z)))
  calc
    ‖w.1‖ ^ 2 = ∫ z : ℝ × ℝ, (w.1 z.1)^2 ∂(μ.prod ν) := by
      rw [integral_prod _ hleft, ← integral_sq_eq_norm_sq]
      congr 1
      funext x
      simpa only [mul_one, hvInt] using
        (integral_const_mul (μ := ν) ((w.1 x)^2) (fun _ => (1 : ℝ))).symm
    _ ≤ ∫ z : ℝ × ℝ, 16 * (w.2 z)^2 ∂(μ.prod ν) :=
      integral_mono_ae hleft ((hqSq.mono_measure hle).const_mul _) hc
    _ ≤ ∫ z : ℝ × ℝ, 16 * (w.2 z)^2 ∂(μ.prod μ) :=
      integral_mono_measure hle (Eventually.of_forall fun _ => by positivity) (hqSq.const_mul _)
    _ = 16 * ‖w.2‖ ^ 2 := by rw [integral_const_mul, integral_sq_eq_norm_sq]

noncomputable def graphToU : graphSubmodule →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U V).comp graphSubmodule.subtypeL

noncomputable def graphToV : graphSubmodule →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ U V).comp graphSubmodule.subtypeL

private theorem graph_norm_le (x : graphSubmodule) : ‖x‖ ≤ 4 * ‖graphToV x‖ := by
  have h := graph_coercive x.1 x.2
  have h₁ : ‖x.1.1‖ ≤ 4 * ‖x.1.2‖ := by
    by_contra! hk
    have hl := mul_self_lt_mul_self (show 0 ≤ 4 * ‖x.1.2‖ by positivity) hk
    nlinarith
  change ‖x.1‖ ≤ 4 * ‖x.1.2‖
  exact max_le h₁ (by nlinarith [norm_nonneg x.1.2])

private theorem graphToV_anti : AntilipschitzWith 4 graphToV := by
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  simpa only [dist_eq_norm, ← map_sub, NNReal.coe_ofNat] using graph_norm_le (x - y)

/-- The same form domain, now as a Hilbert space with norm `‖quotient f‖₂`. -/
noncomputable def energySpace : Submodule ℝ V := graphToV.range

instance : CompleteSpace energySpace := (graphToV_anti.isClosed_range graphToV.uniformContinuous).completeSpace_coe

noncomputable def energyEquiv : graphSubmodule ≃L[ℝ] energySpace :=
  ContinuousLinearEquiv.ofBijective graphToV.rangeRestrict
    (LinearMap.ker_eq_bot.mpr fun x y h => graphToV_anti.injective (congrArg Subtype.val h))
    (LinearMap.range_eq_top.mpr (by
      intro y
      obtain ⟨x, hx⟩ := y.2
      exact ⟨x, Subtype.ext hx⟩))

noncomputable def energyInclusion : energySpace →L[ℝ] U :=
  graphToU.comp energyEquiv.symm.toContinuousLinearMap


end OMA.MO433746IntervalSpectrum

namespace OMA.MO433746IntervalSpectrum

open OMA.S_mo_433746
open scoped RealInnerProductSpace

private noncomputable def formLift (f : ℝ → ℝ) (hf : IsFormDomain f) : graphSubmodule :=
  ⟨(isFormDomain_iff_graph.mp hf).choose, (isFormDomain_iff_graph.mp hf).choose_spec.1⟩

private theorem formLift_ae (f : ℝ → ℝ) (hf : IsFormDomain f) :
    (⇑(formLift f hf).1.1) =ᵐ[volume] f := (isFormDomain_iff_graph.mp hf).choose_spec.2

private theorem form_subtype (x : graphSubmodule) : IsFormDomain x.1.1 :=
  isFormDomain_iff_graph.mpr ⟨x.1, x.2, Filter.EventuallyEq.rfl⟩

private theorem graph_pair (x y : graphSubmodule) :
    inner ℝ x.1.1 y.1.1 = pairing x.1.1 y.1.1 := by
  rw [L2.inner_def, pairing, ← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [y.2.1] with t ht
  by_cases hx : t ∈ interval
  · simp [Set.indicator_of_mem hx, mul_comm]
  · simp [Set.indicator_of_notMem hx, ht hx]

private theorem energy_congr_left_new {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (w : ℝ → ℝ) :
    energy f w = energy g w := by
  unfold energy
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_fst h, ae_snd h] with z h₁ h₂
  rw [h₁, h₂]

private theorem energy_inclusion_on_graph (x : graphSubmodule) :
    energyInclusion (energyEquiv x) = x.1.1 := by
  simp [energyInclusion, graphToU]

private theorem energy_inner_on_graph (x y : graphSubmodule) :
    inner ℝ (energyEquiv x) (energyEquiv y) = (2*Real.pi) * energy x.1.1 y.1.1 := by
  rw [graph_energy x.2 y.2]
  change inner ℝ x.1.2 y.1.2 = _
  field_simp [Real.pi_ne_zero]

/-- Parseval for the exact form and mass, using only the supplied
separation property on the form domain. -/
theorem mode_parseval {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ} (hm : OrderedModes e u)
    {f : ℝ → ℝ} (hf : IsFormDomain f) :
    HasSum (fun j => (pairing f (u j))^2) (pairing f f) ∧
    HasSum (fun j => e j * (pairing f (u j))^2) (energy f f) := by
  classical
  rcases hm with ⟨_, hpos, hw, _, horth, hsep⟩
  let L := fun j => formLift (u j) (hw j).1
  let F := formLift f hf
  let s := fun j => Real.sqrt ((2*Real.pi)*e j)
  let v := fun j => (s j)⁻¹ • energyEquiv (L j)
  have hs (j : ℕ) : 0 < s j := Real.sqrt_pos.mpr (by positivity [hpos j])
  have hs2 (j : ℕ) : s j^2 = (2*Real.pi)*e j := Real.sq_sqrt (by positivity [hpos j])
  have hvpair (j : ℕ) (x : graphSubmodule) :
      inner ℝ (v j) (energyEquiv x) = s j * pairing (u j) x.1.1 := by
    change inner ℝ ((s j)⁻¹ • energyEquiv (L j)) (energyEquiv x) = _
    rw [real_inner_smul_left (energyEquiv (L j)) (energyEquiv x) ((s j)⁻¹), energy_inner_on_graph, energy_congr_left_new (formLift_ae (u j) (hw j).1)]
    rw [(hw j).2 _ (form_subtype x)]
    change (s j)⁻¹ * (2 * Real.pi * (e j * pairing (u j) x.1.1)) = _
    have he := hs2 j
    field_simp [(hs j).ne']
    nlinarith only [congrArg (fun r : ℝ => r * pairing (u j) x.1.1) he]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (v i) ((s j)⁻¹ • energyEquiv (L j)) = _
    rw [real_inner_smul_right (v i) (energyEquiv (L j)) ((s j)⁻¹), hvpair, pairing_congr_right _ (formLift_ae (u j) (hw j).1), horth]
    by_cases h : i = j
    · subst j
      simp only [if_true, mul_one, inv_mul_cancel₀ (hs i).ne']
    · simp [h]
  have hspan : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    let x := energyEquiv.symm y
    have hex : energyEquiv x = y := energyEquiv.apply_symm_apply _
    have hcoeff (j : ℕ) : pairing (⇑x.1.1) (u j) = 0 := by
      have hh := ((Submodule.span ℝ (range v)).mem_orthogonal y).mp hy (v j)
        (Submodule.subset_span (mem_range_self j))
      rw [← hex, hvpair, pairing_comm (u j)] at hh
      exact (mul_eq_zero.mp hh).resolve_left (hs j).ne'
    have hz : IsFormDomain (0 : ℝ → ℝ) := by
      exact ⟨MemLp.zero, by simp, by simp⟩
    have hx0 : (⇑x.1.1) =ᵐ[volume] (0 : ℝ → ℝ) :=
      hsep _ 0 (form_subtype x) hz (fun j => by simpa [pairing] using hcoeff j)
    have hE := energy_inner_on_graph x x
    rw [energy_congr_left_new hx0] at hE
    have hzero : energy (0 : ℝ → ℝ) (⇑x.1.1) = 0 := by simp [energy]
    rw [hzero, mul_zero, hex, real_inner_self_eq_norm_sq] at hE
    exact (Submodule.mem_bot ℝ).2 (norm_eq_zero.mp (by nlinarith only [hE]))
  let b := HilbertBasis.mkOfOrthogonalEqBot hv hspan
  have hb (j : ℕ) : b j = v j :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hspan) j
  have hin (j : ℕ) : inner ℝ (b j) (energyEquiv F) = s j * pairing f (u j) := by
    rw [hb, hvpair, pairing_congr_right _ (formLift_ae f hf), pairing_comm (u j)]
  have hone (j : ℕ) : energyInclusion (b j) = (s j)⁻¹ • (L j).1.1 := by
    rw [hb]
    change energyInclusion ((s j)⁻¹ • energyEquiv (L j)) = _
    rw [map_smul, energy_inclusion_on_graph]
  have hsum := ((b.hasSum_repr (energyEquiv F)).mapL energyInclusion).mapL (innerSL ℝ F.1.1)
  have hsum' : HasSum (fun j => pairing f (u j)^2) (pairing f f) := by
    have he (j : ℕ) : inner ℝ F.1.1
        (energyInclusion (b.repr (energyEquiv F) j • b j)) = pairing f (u j)^2 := by
      rw [b.repr_apply_apply, hin, map_smul, hone, smul_smul, real_inner_smul_right,
        graph_pair, pairing_congr_left (formLift_ae f hf),
        pairing_congr_right _ (formLift_ae (u j) (hw j).1)]
      field_simp [(hs j).ne']
    change HasSum (fun j => inner ℝ F.1.1
      (energyInclusion (b.repr (energyEquiv F) j • b j)))
      (inner ℝ F.1.1 (energyInclusion (energyEquiv F))) at hsum
    rw [energy_inclusion_on_graph, graph_pair, pairing_congr_left (formLift_ae f hf),
      pairing_congr_right _ (formLift_ae f hf)] at hsum
    simpa only [he] using hsum
  refine ⟨hsum', ?_⟩
  have hval : inner ℝ (energyEquiv F) (energyEquiv F) = (2*Real.pi) * energy f f := by
    have hI := energy_inner_on_graph F F
    have hleft := energy_congr_left_new (formLift_ae f hf) (⇑F.1.1)
    have hright : energy f (⇑F.1.1) = energy f f := by
      calc
        energy f (⇑F.1.1) = energy (⇑F.1.1) f := by simp only [energy, mul_comm (f _ - f _)]
        _ = energy f f := energy_congr_left_new (formLift_ae f hf) f
    rw [hleft, hright] at hI
    exact hI
  have hE := ((b.hasSum_inner_mul_inner (energyEquiv F) (energyEquiv F)).mul_left
    ((2*Real.pi)⁻¹))
  have ee (j : ℕ) :
      (2*Real.pi)⁻¹ * (inner ℝ (energyEquiv F) (b j) * inner ℝ (b j) (energyEquiv F)) =
        e j * pairing f (u j)^2 := by
    rw [real_inner_comm (b j) (energyEquiv F), hin, ← pow_two, mul_pow, hs2]
    field_simp [Real.pi_ne_zero]
  have hpi : 2*Real.pi ≠ 0 := by positivity
  simpa only [ee, hval, inv_mul_cancel_left₀ hpi] using hE

theorem tail_rayleigh_of_modes {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ} (hm : OrderedModes e u) :
    TailRayleigh e u := by
  intro m f hf hfo
  obtain ⟨hM, hE⟩ := mode_parseval hm hf
  have hcmp (j : ℕ) : e m * pairing f (u j)^2 ≤ e j * pairing f (u j)^2 := by
    by_cases hj : j < m
    · simp [hfo j hj]
    · exact mul_le_mul_of_nonneg_right (hm.1 (le_of_not_gt hj)) (sq_nonneg _)
  have H := (hM.summable.mul_left (e m)).tsum_le_tsum hcmp hE.summable
  simpa only [tsum_mul_left, hM.tsum_eq, hE.tsum_eq] using H

private theorem lp_pairing (r : U) (x : graphSubmodule) :
    inner ℝ x.1.1 r = pairing (⇑x.1.1) r := by
  rw [L2.inner_def, pairing, ← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [x.2.1] with t ht
  by_cases hx : t ∈ interval
  · simp [Set.indicator_of_mem hx, mul_comm]
  · simp [Set.indicator_of_notMem hx, ht hx]

/-- A weak residual in the actual MO form locates a spectral value.
It is enough to bound its full-space L² norm. -/
theorem mode_near_of_weak_residual {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : OrderedModes e u) {f ρ : ℝ → ℝ} (hf : IsFormDomain f)
    (hρ : MemLp ρ 2 volume) {μ δ : ℝ} (hδ : 0 < δ)
    (hfpos : 0 < pairing f f)
    (he : ∀ g, IsFormDomain g → energy f g - μ * pairing f g = pairing ρ g)
    (hb : (∫ x, (ρ x)^2) < δ^2 * pairing f f) :
    ∃ k, |e k-μ| < δ := by
  let L := fun j => formLift (u j) (hm.2.2.1 j).1
  let v : ℕ → U := fun j => (L j).1.1
  let R : U := hρ.toLp ρ
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (L i).1.1 (L j).1.1 = _
    rw [graph_pair, pairing_congr_left (formLift_ae (u i) (hm.2.2.1 i).1),
      pairing_congr_right _ (formLift_ae (u j) (hm.2.2.1 j).1)]
    exact hm.2.2.2.2.1 i j
  have hcoef (j : ℕ) : inner ℝ (v j) R = (e j-μ) * pairing f (u j) := by
    have H := he (u j) (hm.2.2.1 j).1
    have hh : energy f (u j) = e j * pairing f (u j) := by
      rw [show energy f (u j) = energy (u j) f by simp only [energy, mul_comm (f _ - f _)]]
      rw [(hm.2.2.1 j).2 _ hf]
      exact congrArg (e j * ·) (pairing_comm (u j) f)
    rw [hh] at H
    change inner ℝ (L j).1.1 R = _
    rw [lp_pairing, pairing_congr_left (formLift_ae (u j) (hm.2.2.1 j).1),
      pairing_congr_right _ hρ.coeFn_toLp, pairing_comm (u j)]
    linarith only [H]
  have hnorm : ‖R‖^2 = ∫ x, (ρ x)^2 := by
    rw [← integral_sq_eq_norm_sq]
    exact integral_congr_ae (hρ.coeFn_toLp.mono (fun x hx => by dsimp only; rw [hx]))
  have hsq (j : ℕ) : ‖inner ℝ (v j) R‖^2 = (e j-μ)^2*(pairing f (u j))^2 := by
    rw [hcoef, Real.norm_eq_abs, sq_abs, mul_pow]
  have H := hv.tsum_inner_products_le R
  rw [hnorm] at H
  simp only [hsq] at H
  have hsum : Summable (fun j => (e j-μ)^2*(pairing f (u j))^2) := by
    simpa only [hsq] using hv.inner_products_summable R
  exact mode_near_of_residual e _ _ _ _ hδ hfpos (mode_parseval hm hf).1 hsum (H.trans_lt hb)

theorem bands_of_lower_and_tests {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : OrderedModes e u) (hl : ∀ j, bandEdge j ≤ e j) (ht : ParityTests u) :
    InBands e := by
  intro j
  obtain ⟨f, hf, _, hpos, hz, he⟩ := ht j
  refine ⟨hl j, ?_⟩
  have h := tail_rayleigh_of_modes hm j f hf hz
  exact lt_of_mul_lt_mul_right (h.trans_lt he) hpos.le

/-- A common spectral comparison and localized weak residuals suffice for
all three conclusions. No assumptions about the first few eigenfunctions
and no heat-trace estimate are needed. -/
theorem spectrum_of_comparison_and_weak_residuals {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : OrderedModes e u) (hl : ∀ j, bandEdge j ≤ e j) (ht : ParityTests u)
    (A : ℝ) (hA : 0 < A) (N : ℕ)
    (h : ∀ j ≥ N, ∃ f ρ : ℝ → ℝ, IsFormDomain f ∧ MemLp ρ 2 volume ∧
      0 < pairing f f ∧
      (∀ g, IsFormDomain g → energy f g - modeCenter j * pairing f g = pairing ρ g) ∧
      (∫ x, (ρ x)^2) < (A/((j:ℝ)+1))^2 * pairing f f) :
    StrictMono e ∧
    (∃ C : ℝ, 0 < C ∧ ∀ j, |e j-modeCenter j| ≤ C/((j:ℝ)+1)) ∧
    (∀ j x, u j (-x) = if j % 2 = 0 then u j x else -u j x) := by
  have bands := bands_of_lower_and_tests hm hl ht
  refine ⟨strictly_ordered_of_bands bands, ?_, parity_of_band_tests hm bands (tail_rayleigh_of_modes hm) ht⟩
  apply rate_of_tail_windows bands A hA N
  intro j hj
  obtain ⟨f, ρ, hf, hρ, hp, he, hb⟩ := h j hj
  exact mode_near_of_weak_residual hm hf hρ (by positivity) hp he hb

end OMA.MO433746IntervalSpectrum

/-! Working lemmas for the interval comparison and half-line phase. -/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace OMA.MO433746IntervalSpectrum

open OMA.S_mo_433746

noncomputable def imageMultiplier (t : ℝ) : ℝ := 2 / (Real.exp (4*t)-1)

noncomputable def imageTranslated (t x y : ℝ) : ℝ :=
  imageMultiplier t * Real.cosh (t*(x-y))

noncomputable def imageReflected (t x y : ℝ) : ℝ :=
  imageMultiplier t * Real.exp (2*t) * Real.cosh (t*(x+y))

private theorem exp_neg_band {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (-4*t) ∧ Real.exp (-4*t) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

private theorem imageMultiplier_pos {t : ℝ} (ht : 0 < t) :
    0 < imageMultiplier t := by
  unfold imageMultiplier
  exact div_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

private theorem exp_series_term (t b : ℝ) (j : ℕ) :
    Real.exp (-t*(4*(j:ℝ)+b)) = Real.exp (-t*b) * Real.exp (-4*t)^j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

private theorem exp_series (t b : ℝ) (ht : 0 < t) :
    (∑' j : ℕ, Real.exp (-t*(4*(j:ℝ)+b))) =
      Real.exp (t*(4-b)) / (Real.exp (4*t)-1) := by
  simp only [exp_series_term, tsum_mul_left,
    tsum_geometric_of_lt_one (exp_neg_band ht).1.le (exp_neg_band ht).2]
  rw [show t*(4-b) = -t*b + 4*t by ring, Real.exp_add,
    show -4*t = -(4*t) by ring, Real.exp_neg]
  have h : Real.exp (4*t) ≠ 0 := (Real.exp_pos _).ne'
  have H := (Real.one_lt_exp_iff.mpr (show 0 < 4*t by positivity)).ne
  have E : 1 - (Real.exp (4*t))⁻¹ ≠ 0 := by
    intro he
    apply H
    have := (sub_eq_zero.mp he)
    field_simp [h] at this
    linarith
  field_simp [h, H, E]

private theorem exp_series_summable {t : ℝ} (b : ℝ) (ht : 0 < t) :
    Summable fun j : ℕ => Real.exp (-t*(4*(j:ℝ)+b)) := by
  simpa only [exp_series_term] using
    (summable_geometric_of_lt_one (exp_neg_band ht).1.le (exp_neg_band ht).2).mul_left (Real.exp (-t*b))

/-- Translated intervals on both sides, excluding the principal interval. -/
theorem translated_exponential_images (t x y : ℝ) (ht : 0 < t) :
    (∑' j : ℕ, (Real.exp (-t*(4*(j:ℝ)+ (4-(x-y)))) +
      Real.exp (-t*(4*(j:ℝ)+ (4+(x-y)))))) = imageTranslated t x y := by
  rw [Summable.tsum_add (exp_series_summable _ ht) (exp_series_summable _ ht),
    exp_series _ _ ht, exp_series _ _ ht]
  unfold imageTranslated imageMultiplier
  rw [Real.cosh_eq, show t*(4-(4-(x-y))) = t*(x-y) by ring,
    show t*(4-(4+(x-y))) = -(t*(x-y)) by ring]
  ring

/-- Reflected intervals on both sides, including the two nearest images. -/
theorem reflected_exponential_images (t x y : ℝ) (ht : 0 < t) :
    (∑' j : ℕ, (Real.exp (-t*(4*(j:ℝ)+ (2-(x+y)))) +
      Real.exp (-t*(4*(j:ℝ)+ (2+(x+y)))))) = imageReflected t x y := by
  rw [Summable.tsum_add (exp_series_summable _ ht) (exp_series_summable _ ht),
    exp_series _ _ ht, exp_series _ _ ht]
  unfold imageReflected imageMultiplier
  rw [Real.cosh_eq, show t*(4-(2-(x+y))) = 2*t+t*(x+y) by ring,
    show t*(4-(2+(x+y))) = 2*t+ -(t*(x+y)) by ring, Real.exp_add, Real.exp_add]
  ring

/-- The two comparison kernels are sums of two rank-one kernels.
The sign σ = 1 is the Neumann comparison and σ = -1 the Dirichlet comparison. -/
theorem image_rank_two (σ t x y : ℝ) :
    imageReflected t x y + σ * imageTranslated t x y =
      (imageMultiplier t * (Real.exp (2*t)+σ)) *
        (Real.cosh (t*x) * Real.cosh (t*y)) +
      (imageMultiplier t * (Real.exp (2*t)-σ)) *
        (Real.sinh (t*x) * Real.sinh (t*y)) := by
  unfold imageReflected imageTranslated
  rw [mul_add, Real.cosh_add, mul_sub t, Real.cosh_sub]
  ring

private noncomputable abbrev ιmeasure : Measure ℝ := volume.restrict interval

theorem image_comparison_positive (σ t : ℝ) (hσ : |σ| ≤ 1) (ht : 0 < t)
    {f : ℝ → ℝ} (hf : IntegrableOn f interval) :
    0 ≤ ∫ z : ℝ × ℝ, f z.1 * f z.2 *
      (imageReflected t z.1 z.2 + σ * imageTranslated t z.1 z.2)
      ∂(ιmeasure.prod ιmeasure) := by
  let C := fun x => f x * Real.cosh (t*x)
  let S := fun x => f x * Real.sinh (t*x)
  have bounded_product {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun x => f x * g x) ιmeasure := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) hg.continuousOn
    refine (hf.norm.const_mul (max 0 M)).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    have hI : MeasurableSet interval := measurableSet_Ioo
    filter_upwards [ae_restrict_mem (μ := volume) hI] with x hx
    rw [norm_mul, mul_comm (max 0 M)]
    exact mul_le_mul_of_nonneg_left ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_right _ _)) (norm_nonneg _)
  have hC : Integrable C ιmeasure := bounded_product (by fun_prop)
  have hS : Integrable S ιmeasure := bounded_product (by fun_prop)
  let c := imageMultiplier t * (Real.exp (2*t)+σ)
  let d := imageMultiplier t * (Real.exp (2*t)-σ)
  have he (z : ℝ × ℝ) : f z.1 * f z.2 *
      (imageReflected t z.1 z.2 + σ * imageTranslated t z.1 z.2) =
      c * (C z.1 * C z.2) + d * (S z.1 * S z.2) := by
    rw [image_rank_two]
    unfold C S c d
    ring
  have hc : 0 < c := by
    have hp := Real.one_lt_exp_iff.mpr (show 0 < 2*t by positivity)
    exact mul_pos (imageMultiplier_pos ht) (by linarith [(abs_le.mp hσ).1])
  have hd : 0 < d := by
    have hp := Real.one_lt_exp_iff.mpr (show 0 < 2*t by positivity)
    exact mul_pos (imageMultiplier_pos ht) (by linarith [(abs_le.mp hσ).2])
  simp only [he]
  rw [integral_add ((hC.mul_prod hC).const_mul c) ((hS.mul_prod hS).const_mul d),
    integral_const_mul, integral_const_mul, integral_prod_mul, integral_prod_mul,
    ← pow_two, ← pow_two]
  exact add_nonneg (mul_nonneg hc.le (sq_nonneg _)) (mul_nonneg hd.le (sq_nonneg _))

/-- The imaginary contribution at the pole in the half-line factor.
Only the phase is needed, so no logarithmic normalization is imposed. -/
theorem phase_at_i :
    ((∫ t in Ioi (0 : ℝ), ((Real.pi/2)-Real.arctan t) / (1+t^2)) / Real.pi) =
      Real.pi/8 := by
  let F := fun t : ℝ => -(Real.pi/2 - Real.arctan t)^2 / 2
  have hp := Real.pi_pos
  have hD (t : ℝ) : HasDerivAt F ((Real.pi/2 - Real.arctan t)/(1+t^2)) t := by
    have H := (((Real.hasDerivAt_arctan' t).const_sub (Real.pi/2)).pow 2).neg.div_const 2
    exact H.congr_deriv (by ring)
  have hInt : IntegrableOn (fun t => (Real.pi/2 - Real.arctan t)/(1+t^2)) (Ioi (0:ℝ)) := by
    have hm : Measurable (fun t => (Real.pi/2 - Real.arctan t)/(1+t^2)) :=
      (continuous_const.sub Real.continuous_arctan).measurable.div (by fun_prop)
    have hq : IntegrableOn (fun t : ℝ => (Real.pi/2)*((1+t^2)⁻¹)) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn.const_mul _
    refine hq.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have hnon := (Real.arctan_lt_pi_div_two t).le
    change ‖(Real.pi/2 - Real.arctan t)/(1+t^2)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity [sub_nonneg.mpr hnon]), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by
      linarith [Real.arctan_nonneg.mpr (le_of_lt ht)]) (by positivity)
  have hA := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hlim : Tendsto F atTop (𝓝 0) := by
    have H := (((tendsto_const_nhds (x := Real.pi/2)).sub hA).pow 2).neg.div_const 2
    simpa [F] using H
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hD t) hInt hlim]
  simp only [F, Real.arctan_zero, sub_zero, neg_div, sub_neg_eq_add, zero_add]
  field_simp
  norm_num

theorem arg_add_I (t : ℝ) (ht : 0 < t) :
    Complex.arg ((t:ℂ)+Complex.I) = Real.pi/2 - Real.arctan t := by
  let z : ℂ := (t:ℂ)+Complex.I
  have hre : 0 < z.re := by simpa [z] using ht
  have him : 0 ≤ z.im := by simp [z]
  have ha := Complex.arg_nonneg_iff.mpr him
  have hlt := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hlo : -(Real.pi/2) < z.arg := by linarith [Real.pi_pos]
  have ht' := Real.arctan_tan hlo hlt
  rw [Complex.tan_arg] at ht'
  change z.arg = _
  rw [← ht']
  simpa only [z, Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, zero_add, add_zero, one_div] using Real.arctan_inv_of_pos ht

/-- The subtracted logarithm in the half-line factor does not affect the
imaginary part of the pole value. This suffices for the phase. -/
theorem phase_complex_log :
    ((∫ t in Ioi (0 : ℝ), (Complex.log ((t:ℂ)+Complex.I)).im / (1+t^2)) / Real.pi) =
      Real.pi/8 := by
  have he : EqOn (fun t : ℝ => (Complex.log ((t:ℂ)+Complex.I)).im / (1+t^2))
      (fun t : ℝ => (Real.pi/2-Real.arctan t)/(1+t^2)) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [Complex.log_im, arg_add_I t ht]
  rw [setIntegral_congr_fun measurableSet_Ioi he, phase_at_i]

/-- The Laplace representation used to convert exponential image sums to
the inverse-square singular kernel. -/
theorem laplace_inverse_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t * Real.exp (-a*t)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), t * Real.exp (-a*t)) = (a^2)⁻¹ := by
  let F := fun t : ℝ => -(a*t+1) * Real.exp (-a*t) / a^2
  have hd (t : ℝ) : HasDerivAt F (t * Real.exp (-a*t)) t := by
    have H := ((((hasDerivAt_id' t).const_mul a).add_const 1).neg.mul
      (((hasDerivAt_id' t).const_mul (-a)).exp)).div_const (a^2)
    refine H.congr_deriv ?_
    change (-(a*1) * Real.exp (-a*t) + -(a*t+1) * (Real.exp (-a*t)*(-a*1))) / a^2 = _
    field_simp [ha.ne']
    ring
  have hl : Tendsto (fun t : ℝ => Real.exp (-a*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  have hlx : Tendsto (fun t : ℝ => (a*t) * Real.exp (-a*t)) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_const_mul_atTop_of_pos ha).mpr (tendsto_id (α := ℝ)))
    simpa only [Function.comp_def, id_eq, pow_one, neg_mul] using H
  have hf : Tendsto F atTop (𝓝 0) := by
    have H := ((hlx.add hl).neg).div_const (a^2)
    simpa only [F, add_mul, one_mul, neg_mul, add_zero, neg_zero, zero_div] using H
  have hfi : IntegrableOn (fun t => t * Real.exp (-a*t)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd t) (fun t ht =>
      mul_nonneg ht.le (Real.exp_pos _).le) hf
  refine ⟨hfi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hfi hf]
  simp only [F, mul_zero, zero_add, Real.exp_zero, mul_one, sub_neg_eq_add, neg_div,
    zero_add, one_div]

private theorem summable_image_inverse_sq {b : ℝ} (hb : 0 < b) :
    Summable (fun j : ℕ => ((4*(j:ℝ)+b)^2)⁻¹) := by
  apply (summable_nat_add_iff (f := fun j : ℕ => ((4*(j:ℝ)+b)^2)⁻¹) 1).mp
  have H := (summable_nat_add_iff (f := fun j : ℕ => 1/(j:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine H.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
  rw [one_div]
  have h₀ : 0 < ((j+1 : ℕ):ℝ) := by positivity
  have h₁ : ((j+1 : ℕ):ℝ) ≤ 4*((j+1 : ℕ):ℝ)+b := by linarith
  exact inv_anti₀ (sq_pos_of_pos h₀) (pow_le_pow_left₀ h₀.le h₁ 2)

private theorem image_laplace_summation {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (∑' j : ℕ, (((4*(j:ℝ)+b)^2)⁻¹ + ((4*(j:ℝ)+c)^2)⁻¹)) =
      ∫ t in Ioi (0 : ℝ), t *
        (∑' j : ℕ, (Real.exp (-t*(4*(j:ℝ)+b)) + Real.exp (-t*(4*(j:ℝ)+c)))) := by
  let G := fun (j : ℕ) (t : ℝ) =>
    t * Real.exp (-(4*(j:ℝ)+b)*t) + t * Real.exp (-(4*(j:ℝ)+c)*t)
  have hd (j : ℕ) : 0 < 4*(j:ℝ)+b := by positivity
  have he (j : ℕ) : 0 < 4*(j:ℝ)+c := by positivity
  have hg (j : ℕ) : IntegrableOn (G j) (Ioi 0) :=
    (laplace_inverse_sq (hd j)).1.add (laplace_inverse_sq (he j)).1
  have hi (j : ℕ) : (∫ t in Ioi (0:ℝ), G j t) =
      ((4*(j:ℝ)+b)^2)⁻¹ + ((4*(j:ℝ)+c)^2)⁻¹ := by
    unfold G
    rw [integral_add (laplace_inverse_sq (hd j)).1 (laplace_inverse_sq (he j)).1,
      (laplace_inverse_sq (hd j)).2, (laplace_inverse_sq (he j)).2]
  have hnorm (j : ℕ) : (∫ t in Ioi (0:ℝ), ‖G j t‖) = ∫ t in Ioi (0:ℝ), G j t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have H : 0 ≤ G j t := by unfold G; have H₀ : 0 < t := ht; positivity
    exact Real.norm_of_nonneg H
  have hs : Summable (fun j : ℕ => ∫ t in Ioi (0:ℝ), ‖G j t‖) := by
    simp only [hnorm, hi]
    exact (summable_image_inverse_sq hb).add (summable_image_inverse_sq hc)
  calc
    _ = ∑' j, (∫ t in Ioi (0:ℝ), G j t) := tsum_congr (fun j => (hi j).symm)
    _ = ∫ t in Ioi (0:ℝ), ∑' j, G j t :=
      integral_tsum_of_summable_integral_norm hg hs
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change (∑' j, G j t) =
        t*(∑' j : ℕ, (Real.exp (-t*(4*(j:ℝ)+b)) + Real.exp (-t*(4*(j:ℝ)+c))))
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      unfold G
      rw [show -(4*(j:ℝ)+b)*t = -t*(4*(j:ℝ)+b) by ring,
        show -(4*(j:ℝ)+c)*t = -t*(4*(j:ℝ)+c) by ring]
      ring

noncomputable def translatedSquareImages (x y : ℝ) : ℝ :=
  ∑' j : ℕ, (((4*(j:ℝ)+4-(x-y))^2)⁻¹ + ((4*(j:ℝ)+4+(x-y))^2)⁻¹)

noncomputable def reflectedSquareImages (x y : ℝ) : ℝ :=
  ∑' j : ℕ, (((4*(j:ℝ)+2-(x+y))^2)⁻¹ + ((4*(j:ℝ)+2+(x+y))^2)⁻¹)

theorem translated_images_laplace {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    translatedSquareImages x y = ∫ t in Ioi (0:ℝ), t * imageTranslated t x y := by
  have h₁ : 0 < 4-(x-y) := by linarith [hx.2, hy.1]
  have h₂ : 0 < 4+(x-y) := by linarith [hx.1, hy.2]
  unfold translatedSquareImages
  simp only [add_sub_assoc, add_assoc]
  refine (image_laplace_summation h₁ h₂).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change _ * _ = t * imageTranslated t x y
  rw [translated_exponential_images t x y ht]

theorem reflected_images_laplace {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    reflectedSquareImages x y = ∫ t in Ioi (0:ℝ), t * imageReflected t x y := by
  have h₁ : 0 < 2-(x+y) := by linarith [hx.2, hy.2]
  have h₂ : 0 < 2+(x+y) := by linarith [hx.1, hy.1]
  unfold reflectedSquareImages
  simp only [add_sub_assoc, add_assoc]
  refine (image_laplace_summation h₁ h₂).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change _ * _ = t * imageReflected t x y
  rw [reflected_exponential_images t x y ht]

end OMA.MO433746IntervalSpectrum

/-! A disk-mean alternative to the half-plane contour for the boundary matching
integral of the half-line mode. -/

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real Interval

namespace OMA.MO433746IntervalSpectrum

private noncomputable def cayley (z : ℂ) : ℂ := I*((1+z)/(1-z))
private noncomputable def invCayleyReal (t : ℝ) : ℂ := ((t:ℂ)-I)/((t:ℂ)+I)
private noncomputable def realAngle (t : ℝ) : ℝ := Real.pi+2*Real.arctan t

private theorem w_ne_one {w : ℂ} (hw : ‖w‖ < 1) : w ≠ 1 := by
  intro h
  simp [h] at hw

private theorem cayley_upper {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayley w).im := by
  have H := w_ne_one hw
  have hp := Complex.normSq_pos.mpr (sub_ne_zero.mpr H.symm)
  have he : (cayley w).im = (1-‖w‖^2)/normSq (1-w) := by
    unfold cayley
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.div_re, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      Complex.sub_re, Complex.sub_im, zero_sub, Complex.normSq_apply]
    ring
  have hh : ‖w‖^2 < 1 := by simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg w) (by norm_num)).mpr hw
  rw [he]
  exact div_pos (sub_pos.mpr hh) hp

private theorem cayley_differentiableAt {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableAt ℂ cayley w := by
  have hw' : 1 - w ≠ 0 := sub_ne_zero.mpr (w_ne_one hw).symm
  unfold cayley
  fun_prop

private theorem realAngle_image : realAngle '' (univ : Set ℝ) = Ioo 0 (2*Real.pi) := by
  ext θ
  constructor
  · rintro ⟨t, _, rfl⟩
    change 0 < Real.pi+2*Real.arctan t ∧ Real.pi+2*Real.arctan t < 2*Real.pi
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan t],
      by linarith [Real.arctan_lt_pi_div_two t]⟩
  · intro hθ
    refine ⟨Real.tan ((θ-Real.pi)/2), mem_univ _, ?_⟩
    unfold realAngle
    rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
    ring

private theorem realAngle_deriv (t : ℝ) :
    HasDerivAt realAngle (2/(1+t^2)) t := by
  unfold realAngle
  simpa only [div_eq_mul_inv] using (((Real.hasDerivAt_arctan' t).const_mul 2).const_add Real.pi)

private theorem realAngle_inj : Function.Injective realAngle := by
  intro x y he
  apply Real.arctan_injective
  unfold realAngle at he
  linarith

private theorem invCayleyReal_denom (t : ℝ) : (t:ℂ)+I ≠ 0 := by
  intro h
  have H := congrArg Complex.im h
  norm_num at H

private theorem invCayleyReal_exp (t : ℝ) :
    exp ((realAngle t : ℂ)*I) = invCayleyReal t := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold realAngle invCayleyReal
  rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, Real.sin_two_mul,
    Real.cos_two_mul, Real.cos_arctan, Real.sin_arctan]
  apply (eq_div_iff (invCayleyReal_denom t)).mpr
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_sub, zero_add, add_zero, mul_one, Complex.sub_re]
    have hn : Real.sqrt (1+t^2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsq := Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
    field_simp [hn]
    nlinarith only [congrArg (fun x : ℝ => x * t) hsq]
  · simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_add, add_zero, mul_one, mul_zero,
      zero_sub, Complex.sub_im]
    have hn : Real.sqrt (1+t^2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsq := Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
    field_simp [hn]
    linarith

private theorem cauchy_weight_change (f : ℂ → ℂ) (r : ℝ) :
    Real.circleAverage f 0 r =
      ∫ t : ℝ, ((1/(Real.pi*(1+t^2)) : ℝ) : ℂ) * f ((r:ℂ)*invCayleyReal t) := by
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Real.pi),
    integral_Ioc_eq_integral_Ioo, ← realAngle_image,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ => (realAngle_deriv t).hasDerivWithinAt) realAngle_inj.injOn]
  rw [Measure.restrict_univ, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [abs_of_pos (by positivity : 0 < 2/(1+t^2))]
  have he : circleMap 0 r (realAngle t) = (r:ℂ)*invCayleyReal t := by
    simp [circleMap, invCayleyReal_exp]
  rw [he, smul_smul]
  have hm : (2*Real.pi)⁻¹ * (2/(1+t^2)) = (1/(Real.pi*(1+t^2))) := by
    field_simp [Real.pi_ne_zero, show 1+t^2 ≠ 0 by positivity]
  rw [hm, Complex.real_smul]

private theorem mean_on_cauchy_radius {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ g w) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∫ t : ℝ, ((1/(Real.pi*(1+t^2)) : ℝ) : ℂ) *
      g (cayley ((r:ℂ)*invCayleyReal t))) = g I := by
  let f := g ∘ cayley
  have hD (w : ℂ) (hw : ‖w‖ < 1) : DifferentiableAt ℂ f w :=
    (hg _ (cayley_upper hw)).comp w (cayley_differentiableAt hw)
  have hFc : DiffContOnCl ℂ f (Metric.ball 0 |r|) := by
    refine ⟨fun z hz => (hD z ?_).differentiableWithinAt, fun z hz => (hD z ?_).continuousAt.continuousWithinAt⟩
    · exact (mem_ball_zero_iff.mp hz).trans (by rwa [abs_of_nonneg hr])
    · have hcl : z ∈ Metric.closedBall (0:ℂ) |r| := (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hz
      exact (mem_closedBall_zero_iff.mp hcl).trans_lt (by rwa [abs_of_nonneg hr])
  have he := hFc.circleAverage
  rw [cauchy_weight_change] at he
  simpa only [f, Function.comp_apply, cayley, add_zero, sub_zero, div_one, mul_one] using he

/-- With controlled radial boundary values, Cauchy's weighted average on the
line equals the interior value at i. The assumption on the bound is stated
for the whole integrand, so the lemma does not fix a growth exponent. -/
theorem cauchy_boundary_mean
    {g : ℂ → ℂ} (hg : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ g w)
    {G : ℝ → ℂ} (hG : ∀ᵐ t : ℝ ∂volume,
      Tendsto (fun r : ℝ => g (cayley ((r:ℂ)*invCayleyReal t))) (𝓝[<] (1:ℝ)) (𝓝 (G t)))
    (B : ℝ → ℝ) (hB : Integrable B)
    (hbound : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), ∀ᵐ t : ℝ ∂volume,
      ‖((1/(Real.pi*(1+t^2)) : ℝ) : ℂ) * g (cayley ((r:ℂ)*invCayleyReal t))‖ ≤ B t) :
    (∫ t : ℝ, ((1/(Real.pi*(1+t^2)) : ℝ) : ℂ)*G t) = g I := by
  have hband : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), r ∈ Ico 0 1 := by
    have H := (nhdsWithin_le_nhds (s := Iio (1:ℝ))) (Ici_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [H, self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)] with r h₀ h₁
    exact ⟨h₀,h₁⟩
  have hnorm (t : ℝ) : ‖invCayleyReal t‖ = 1 := by
    unfold invCayleyReal
    rw [norm_div, show ‖(t:ℂ)-I‖ = ‖(t:ℂ)+I‖ by
      simpa only [map_add, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg] using Complex.norm_conj ((t:ℂ)+I)]
    exact div_self (norm_ne_zero_iff.mpr (invCayleyReal_denom t))
  have hc : Tendsto (fun r : ℝ => ∫ t : ℝ, ((1/(Real.pi*(1+t^2)) : ℝ) : ℂ) *
      g (cayley ((r:ℂ)*invCayleyReal t))) (𝓝[<] (1:ℝ))
      (𝓝 (∫ t : ℝ, ((1/(Real.pi*(1+t^2)) : ℝ):ℂ)*G t)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ hbound hB ?_
    · filter_upwards [hband] with r hr
      have hinv : Continuous invCayleyReal := by
        unfold invCayleyReal
        exact (by fun_prop : Continuous (fun t : ℝ => (t:ℂ)-I)).div
          (by fun_prop) invCayleyReal_denom
      have hh : Continuous (fun t => (r:ℂ)*invCayleyReal t) := continuous_const.mul hinv
      have hc (t : ℝ) : ContinuousAt (fun t : ℝ => g (cayley ((r:ℂ)*invCayleyReal t))) t := by
        have hnorm' : ‖(r:ℂ)*invCayleyReal t‖ < 1 := by
          simpa only [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hr.1] using hr.2
        have H : ContinuousAt (g ∘ cayley) ((r:ℂ)*invCayleyReal t) :=
          (hg _ (cayley_upper hnorm')).continuousAt.comp (cayley_differentiableAt hnorm').continuousAt
        change ContinuousAt ((g ∘ cayley) ∘ (fun u : ℝ => (r:ℂ)*invCayleyReal u)) t
        exact ContinuousAt.comp (f := fun u : ℝ => (r:ℂ)*invCayleyReal u) H hh.continuousAt
      have hm : Continuous (fun t : ℝ => g (cayley ((r:ℂ)*invCayleyReal t))) := continuous_iff_continuousAt.mpr hc
      exact ((Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun t => by positivity))).mul hm).aestronglyMeasurable
    · exact hG.mono (fun t ht => tendsto_const_nhds.mul ht)
  have hconst : Tendsto (fun r : ℝ => ∫ t : ℝ, ((1/(Real.pi*(1+t^2)) : ℝ) : ℂ) *
      g (cayley ((r:ℂ)*invCayleyReal t))) (𝓝[<] (1:ℝ)) (𝓝 (g I)) :=
    tendsto_const_nhds.congr' (hband.mono (fun r hr => (mean_on_cauchy_radius hg hr.1 hr.2).symm))
  exact tendsto_nhds_unique hc hconst

end OMA.MO433746IntervalSpectrum

/-! The holomorphic normalizing factor for the half-line profile.
Subtracting the real term log(1+s) keeps a simple integrable majorant and
does not change the phase. -/

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

namespace OMA.MO433746IntervalSpectrum

private noncomputable abbrev posVolume : Measure ℝ := volume.restrict (Ioi 0)

noncomputable def factorIntegrand (z : ℂ) (s : ℝ) : ℂ :=
  (Complex.log ((z+(s:ℂ))/(1+(s:ℂ)))) / (((1+s^2 : ℝ):ℂ))

noncomputable def halfLineLogFactor (z : ℂ) : ℂ :=
  (∫ s : ℝ, factorIntegrand z s ∂posVolume) / (Real.pi : ℂ)

private theorem halfLineRatio_im {z : ℂ} {s : ℝ} (_hs : 0 ≤ s) :
    ((z+(s:ℂ))/(1+(s:ℂ))).im = z.im/(1+s) := by
  rw [show (1+(s:ℂ)) = ((1+s : ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im]
  simp

private theorem halfLineRatio_in_slit {z : ℂ} (hz : 0 < z.im) {s : ℝ} (hs : 0 ≤ s) :
    (z+(s:ℂ))/(1+(s:ℂ)) ∈ Complex.slitPlane := by
  have H := halfLineRatio_im (z := z) hs
  have H' : 0 < ((z+(s:ℂ))/(1+(s:ℂ))).im := H.symm ▸ div_pos hz (by positivity)
  exact Or.inr H'.ne'

private theorem halfLineRatio_norm {z : ℂ} {s : ℝ} (hs : 0 ≤ s) :
    ‖(z+(s:ℂ))/(1+(s:ℂ))‖ ≤ 1+‖z‖ := by
  rw [norm_div, show (1+(s:ℂ)) = ((1+s : ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have H := norm_add_le z (s:ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] at H
  nlinarith only [H, norm_nonneg z, mul_nonneg (norm_nonneg z) hs]

private theorem halfLineRatio_norm_lower {z : ℂ} (hz : 0 < z.im) {s : ℝ} (hs : 0 ≤ s) :
    ((1+‖z‖)/z.im + 1)⁻¹ ≤ ‖(z+(s:ℂ))/(1+(s:ℂ))‖ := by
  let L := (1+‖z‖)/z.im + 1
  have hL : 0 < L := by unfold L; positivity
  have H : z.im ≤ ‖z + (s:ℂ)‖ := by
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using Complex.im_le_norm (z + (s:ℂ))
  have hs' : s ≤ ‖z+(s:ℂ)‖+‖z‖ := by
    simpa [add_comm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] using
      (norm_sub_le (z+(s:ℂ)) z)
  have hc : 1+‖z‖ ≤ ((1+‖z‖)/z.im)*‖z+(s:ℂ)‖ := by
    calc
      _ = ((1+‖z‖)/z.im)*z.im := by field_simp [hz.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)
  change L⁻¹ ≤ _
  rw [norm_div, show (1+(s:ℂ)) = ((1+s : ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
  apply (inv_mul_le_iff₀ hL).mpr
  unfold L
  linarith only [hs', hc]

private theorem factorIntegrand_measurable {z : ℂ} (hz : 0 < z.im) :
    AEStronglyMeasurable (factorIntegrand z) posVolume := by
  have H : ContinuousOn (factorIntegrand z) (Ioi 0) := by
    intro s hs
    have Hpos : 0 ≤ s := le_of_lt hs
    have hd : (1+(s:ℂ)) ≠ 0 := by
      rw [show 1+(s:ℂ) = ((1+s:ℝ):ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hR : ContinuousAt (fun t : ℝ => (z+(t:ℂ))/(1+(t:ℂ))) s :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hd
    have hlog : ContinuousAt (fun t : ℝ => Complex.log ((z+(t:ℂ))/(1+(t:ℂ)))) s :=
      ContinuousAt.comp (f := fun t : ℝ => (z+(t:ℂ))/(1+(t:ℂ)))
        (continuousAt_clog (halfLineRatio_in_slit hz Hpos)) hR
    exact (hlog.div (g := fun t : ℝ => ((1+t^2:ℝ):ℂ)) (by fun_prop)
      (Complex.ofReal_ne_zero.mpr (show 1+s^2 ≠ 0 by positivity))).continuousWithinAt
  exact H.aestronglyMeasurable measurableSet_Ioi

theorem factorIntegrand_integrable {z : ℂ} (hz : 0 < z.im) :
    Integrable (factorIntegrand z) posVolume := by
  let L := (1+‖z‖)/z.im + 1
  let U := 1+‖z‖
  let C := |Real.log L⁻¹| + |Real.log U| + Real.pi
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  refine (integrable_inv_one_add_sq.integrableOn.const_mul C).mono' (factorIntegrand_measurable hz) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi 0) measurableSet_Ioi] with s hs
  let w := (z+(s:ℂ))/(1+(s:ℂ))
  have hlow : L⁻¹ ≤ ‖w‖ := halfLineRatio_norm_lower hz (le_of_lt hs)
  have hhigh : ‖w‖ ≤ U := halfLineRatio_norm (le_of_lt hs)
  have hr : 0 < ‖w‖ := (inv_pos.mpr hL).trans_le hlow
  have hRe : |(Complex.log w).re| ≤ |Real.log L⁻¹| + |Real.log U| := by
    rw [Complex.log_re]
    apply abs_le.mpr
    constructor
    · have H := Real.log_le_log (inv_pos.mpr hL) hlow
      linarith only [H, neg_abs_le (Real.log L⁻¹), abs_nonneg (Real.log U)]
    · have H := Real.log_le_log hr hhigh
      linarith only [H, le_abs_self (Real.log U), abs_nonneg (Real.log L⁻¹)]
  have him : |(Complex.log w).im| ≤ Real.pi := by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
  have hn : ‖Complex.log w‖ ≤ C := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hRe him)
  change ‖Complex.log w / (((1+s^2 : ℝ):ℂ))‖ ≤ C * ((1+s^2)⁻¹)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem halfLineLogFactor_holomorphic {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ halfLineLogFactor z := by
  let s := {w : ℂ | z.im/2 < w.im}
  have hs : s ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
    change z.im/2 < z.im
    linarith)
  have hp (w : ℂ) (hw : w ∈ s) : 0 < w.im := by
    have H : z.im/2 < w.im := hw
    linarith
  let DF := fun (w : ℂ) (u : ℝ) => (w+(u:ℂ))⁻¹ / (((1+u^2 : ℝ):ℂ))
  let bound := fun u : ℝ => (z.im/2)⁻¹ * (1+u^2)⁻¹
  have hbound : Integrable bound posVolume := integrable_inv_one_add_sq.integrableOn.const_mul _
  have hdif (w : ℂ) (hw : w ∈ s) (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun w => factorIntegrand w u) (DF w u) w := by
    have hne : 1+(u:ℂ) ≠ 0 := by
      exact_mod_cast (show (1:ℝ)+u ≠ 0 by positivity)
    have hwne : w+(u:ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this
      exact (hp w hw).ne' this
    unfold factorIntegrand
    have H := ((((hasDerivAt_id' w).add_const (u:ℂ)).div_const (1+(u:ℂ))).clog
      (halfLineRatio_in_slit (hp w hw) hu)).div_const (((1+u^2 : ℝ):ℂ))
    refine H.congr_deriv ?_
    unfold DF
    simp only [one_div]
    field_simp [hne, hwne, Complex.ofReal_ne_zero.mpr (show 1+u^2 ≠ 0 by positivity)]
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (factorIntegrand w) posVolume :=
    Filter.Eventually.mono hs (fun w hw => factorIntegrand_measurable (hp w hw))
  have hm' : AEStronglyMeasurable (DF z) posVolume :=
    (by unfold DF; fun_prop : Measurable (DF z)).aestronglyMeasurable
  have hB : ∀ᵐ u ∂posVolume, ∀ w ∈ s, ‖DF w u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi 0) measurableSet_Ioi] with u hu
    intro w hw
    have hw' : z.im/2 ≤ ‖w+(u:ℂ)‖ := by
      have ha : z.im/2 < w.im := hw
      have hb : w.im ≤ ‖w+(u:ℂ)‖ := by
        simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using Complex.im_le_norm (w+(u:ℂ))
      exact ha.le.trans hb
    unfold DF bound
    rw [norm_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hw') (by positivity)
  have hdiff : ∀ᵐ u ∂posVolume, ∀ w ∈ s, HasDerivAt (fun w => factorIntegrand w u) (DF w u) w := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi 0) measurableSet_Ioi] with u hu
    exact fun w hw => hdif w hw u (le_of_lt hu)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := factorIntegrand)
    (F' := DF) (bound := bound) (μ := posVolume) hs hm (factorIntegrand_integrable hz)
    hm' hB hbound hdiff
  exact (H.2.div_const (Real.pi:ℂ)).differentiableAt

theorem halfLineLogFactor_re_le {z : ℂ} (hz : 0 < z.im) :
    (halfLineLogFactor z).re ≤ Real.log (1+‖z‖) / 2 := by
  let L := Real.log (1+‖z‖)
  have hL : IntegrableOn (fun s : ℝ => L*(1+s^2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.const_mul L
  have hR : IntegrableOn (fun s => (factorIntegrand z s).re) (Ioi 0) :=
    Complex.reCLM.integrable_comp (factorIntegrand_integrable hz)
  have hpoint : ∀ᵐ s ∂posVolume, (factorIntegrand z s).re ≤ L*(1+s^2)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi 0) measurableSet_Ioi] with s hs
    let w := (z+(s:ℂ))/(1+(s:ℂ))
    have hw : w ≠ 0 := by
      have hh := halfLineRatio_in_slit hz (le_of_lt hs)
      exact Complex.slitPlane_ne_zero hh
    change (Complex.log w / ((1+s^2 : ℝ):ℂ)).re ≤ _
    rw [Complex.div_ofReal_re, Complex.log_re, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (norm_pos_iff.mpr hw) (halfLineRatio_norm (le_of_lt hs))) (by positivity)
  have hI := integral_mono_ae hR hL hpoint
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero] at hI
  have H := integral_re (factorIntegrand_integrable hz)
  change (∫ s : ℝ, (factorIntegrand z s).re ∂posVolume) =
    (∫ s : ℝ, factorIntegrand z s ∂posVolume).re at H
  rw [H] at hI
  unfold halfLineLogFactor
  rw [Complex.div_ofReal_re, div_le_iff₀ Real.pi_pos]
  change _ ≤ (L/2)*Real.pi
  calc
    _ ≤ L*(Real.pi/2) := hI
    _ = _ := by ring

theorem exp_halfLineLogFactor_bound {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.exp (halfLineLogFactor z)‖ ≤ Real.sqrt (1+‖z‖) := by
  rw [Complex.norm_exp]
  have h := Real.exp_le_exp.mpr (halfLineLogFactor_re_le hz)
  have he : Real.exp (Real.log (1+‖z‖) / 2) = Real.sqrt (1+‖z‖) := by
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt (by positivity),
      show (2:ℝ)*(Real.log (1+‖z‖)/2) = Real.log (1+‖z‖) by ring, Real.exp_log (by positivity)]
  exact h.trans_eq he

private theorem log_near_singularity_integrable (t : ℝ) :
    Integrable (fun s => |Real.log (min 1 |s+t|)|) volume := by
  let J := Icc (-1-t) (1-t)
  have he (s : ℝ) :
      |Real.log (min 1 |s+t|)| = J.indicator (fun x => |Real.log (x+t)|) s := by
    by_cases h : s ∈ J
    · have h' : |s+t| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [min_eq_right h', Real.log_abs, indicator_of_mem h]
    · have h' : 1 ≤ |s+t| := le_of_not_ge (fun hh => h ⟨by linarith [(abs_le.mp hh).1],
        by linarith [(abs_le.mp hh).2]⟩)
      simp [min_eq_left h', indicator_of_notMem h]
  simp only [he]
  apply (integrable_indicator_iff (show MeasurableSet J from measurableSet_Icc)).mpr
  have H := (intervalIntegral.intervalIntegrable_log' (a := (-1:ℝ)) (b := 1)).comp_add_right t
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp H).abs

private theorem fixed_real_lower_ratio {z : ℂ} {t s K : ℝ}
    (hs : 0 ≤ s) (hK : 0 ≤ K) (_hpos : 0 < z.im) (hcone : |z.re-t| ≤ K*z.im) :
    min 1 |s+t| / ((1+K)*(2+|t|)) ≤ ‖(z+(s:ℂ))/(1+(s:ℂ))‖ := by
  let w := z + (s:ℂ)
  have hh : |s+t| ≤ (1+K)*‖w‖ := by
    have him : z.im ≤ ‖w‖ := by simpa [w] using Complex.im_le_norm w
    have hre : |z.re+s| ≤ ‖w‖ := by simpa [w] using Complex.abs_re_le_norm w
    calc
      _ = |(z.re+s) - (z.re-t)| := congrArg abs (by ring)
      _ ≤ |z.re+s| + |z.re-t| := abs_sub _ _
      _ ≤ ‖w‖ + K*‖w‖ := add_le_add hre (hcone.trans (mul_le_mul_of_nonneg_left him hK))
      _ = _ := by ring
  have hh' : s ≤ |t| + |s+t| := by
    have H := abs_sub (s+t) t
    rw [add_sub_cancel_right, abs_of_nonneg hs, add_comm] at H
    exact H
  have hb : (1+s)*min 1 |s+t| ≤ (2+|t|)*|s+t| := by
    by_cases hle : |s+t| ≤ 1
    · rw [min_eq_right hle]
      exact mul_le_mul_of_nonneg_right (by linarith only [hh', hle]) (abs_nonneg _)
    · have HR : 1 ≤ |s+t| := le_of_not_ge hle
      rw [min_eq_left HR, mul_one]
      nlinarith only [hh', HR, mul_nonneg (abs_nonneg t) (sub_nonneg.mpr HR)]
  rw [norm_div, show 1+(s:ℂ) = ((1+s : ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1+s by positivity),
    div_le_div_iff₀ (show 0 < (1+K)*(2+|t|) by positivity) (show 0 < 1+s by positivity)]
  rw [mul_comm (min 1 |s+t|)]
  change _ ≤ ‖w‖ * ((1+K)*(2+|t|))
  exact hb.trans ((mul_le_mul_of_nonneg_left hh (show 0 ≤ 2+|t| by positivity)).trans_eq (by ring))

private theorem factorIntegrand_real_limit {ℓ : Filter ℝ} {w : ℝ → ℂ}
    {t s : ℝ} (h : Tendsto w ℓ (𝓝 (t:ℂ))) (hpos : ∀ᶠ r in ℓ, 0 < (w r).im)
    (hs : 0 < s) (hne : s ≠ -t) :
    Tendsto (fun r => factorIntegrand (w r) s) ℓ (𝓝 (factorIntegrand (t:ℂ) s)) := by
  let z : ℂ := ((t:ℂ)+(s:ℂ))/(1+(s:ℂ))
  have hz : z.im = 0 := by
    unfold z
    rw [halfLineRatio_im hs.le, Complex.ofReal_im, zero_div]
  have hzn : z ≠ 0 := by
    unfold z
    apply div_ne_zero
    · have hh : t+s ≠ 0 := by intro hh; apply hne; linarith
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr hh
    · rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hnorm : Tendsto (fun r => (w r + (s:ℂ))/(1+(s:ℂ))) ℓ (𝓝 z) :=
    (h.add_const _).div_const _
  have hlog : Tendsto (fun r => Complex.log ((w r + (s:ℂ))/(1+(s:ℂ)))) ℓ (𝓝 (Complex.log z)) := by
    by_cases hlt : z.re < 0
    · have H := (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hlt hz).tendsto
      refine H.comp (tendsto_nhdsWithin_iff.mpr ⟨hnorm, ?_⟩)
      filter_upwards [hpos] with r hr
      have hh := halfLineRatio_im (z := w r) hs.le
      exact hh.symm ▸ div_nonneg hr.le (by positivity)
    · have hre : 0 < z.re := by
        by_contra! h'
        apply hzn
        apply Complex.ext
        · exact le_antisymm h' (le_of_not_gt hlt)
        · exact hz
      exact (continuousAt_clog (Or.inl hre)).tendsto.comp hnorm
  exact hlog.div_const _

/-- At every real point, the logarithmic factor has its expected
nontangential boundary value from above. -/
theorem halfLineLogFactor_nt_limit {ℓ : Filter ℝ} [ℓ.IsCountablyGenerated]
    {w : ℝ → ℂ} {t : ℝ} (ht : Tendsto w ℓ (𝓝 (t:ℂ)))
    (hpos : ∀ᶠ r in ℓ, 0 < (w r).im) {K : ℝ} (hK : 0 ≤ K)
    (hcone : ∀ᶠ r in ℓ, |(w r).re-t| ≤ K*(w r).im) :
    Tendsto (fun r => halfLineLogFactor (w r)) ℓ (𝓝 (halfLineLogFactor (t:ℂ))) := by
  let Q := (1+K)*(2+|t|)
  let L := Real.log Q
  let U := Real.log (2+|t|)
  let B := fun s => (|L|+|U|+Real.pi)*(1+s^2)⁻¹ + |Real.log (min 1 |s+t|)|
  have hQ : 0 < Q := by unfold Q; positivity
  have hB : Integrable B posVolume :=
    (integrable_inv_one_add_sq.integrableOn.const_mul _).add (log_near_singularity_integrable t).integrableOn
  have hnear : ∀ᶠ r in ℓ, ‖w r‖ < 1+|t| := by
    have H := ht.norm
    have hh : ‖(t:ℂ)‖ < 1+|t| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    exact H (Iio_mem_nhds hh)
  have ha : ∀ᵐ s : ℝ ∂posVolume, s ∈ Ioi (0:ℝ) ∧ s ≠ -t := by
    refine (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae ?_)
    rw [ae_iff]
    simp
  have H : Tendsto (fun r => ∫ s, factorIntegrand (w r) s ∂posVolume) ℓ
      (𝓝 (∫ s, factorIntegrand (t:ℂ) s ∂posVolume)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
    · exact hpos.mono (fun _ hr => factorIntegrand_measurable hr)
    · filter_upwards [hpos,hcone,hnear] with r hr hc hn
      filter_upwards [ha] with s hs
      let z := (w r+(s:ℂ))/(1+(s:ℂ))
      have hu : 0 < min 1 |s+t| := lt_min (by norm_num) (abs_pos.mpr (by
        intro h; apply hs.2; linarith))
      have hz := fixed_real_lower_ratio hs.1.le hK hr hc
      have hz' : 0 < ‖z‖ := (div_pos hu hQ).trans_le hz
      have H₀ := Real.log_le_log (div_pos hu hQ) hz
      rw [Real.log_div hu.ne' hQ.ne'] at H₀
      have H₁ : Real.log ‖z‖ ≤ U :=
        Real.log_le_log hz' ((halfLineRatio_norm hs.1.le).trans (by linarith))
      have Hre : |(Complex.log z).re| ≤ |Real.log (min 1 |s+t|)|+|L|+|U| := by
        rw [Complex.log_re, abs_le]
        unfold L
        exact ⟨by linarith only [H₀, neg_abs_le (Real.log (min 1 |s+t|)),
          le_abs_self (Real.log Q), abs_nonneg U],
          by linarith only [H₁, le_abs_self U, abs_nonneg (Real.log (min 1 |s+t|)),
            abs_nonneg (Real.log Q)]⟩
      have Him : |(Complex.log z).im| ≤ Real.pi := by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
      have hlog := (Complex.norm_le_abs_re_add_abs_im (Complex.log z)).trans (add_le_add Hre Him)
      change ‖Complex.log z / ((1+s^2 : ℝ):ℂ)‖ ≤ B s
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_eq_mul_inv]
      have hweight : (1+s^2)⁻¹ ≤ 1 :=
        (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg s))
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = (|L|+|U|+Real.pi)*(1+s^2)⁻¹ +
            |Real.log (min 1 |s+t|)| * (1+s^2)⁻¹ := by ring
        _ ≤ B s := add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hweight) _
    · exact ha.mono (fun s hs => factorIntegrand_real_limit ht hpos hs.1 hs.2)
  exact H.div_const _

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

private noncomputable def radialLift (r t : ℝ) : ℂ :=
  cayley ((r:ℂ)*invCayleyReal t)

private noncomputable def coneScale (r : ℝ) := (1-r)/(1+r)

private theorem radialLift_explicit {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    radialLift r t =
      ((t:ℂ)+(coneScale r:ℂ)*I)/(1-((coneScale r)*t:ℝ)*I) := by
  let a := coneScale r
  have hd : (1:ℂ) + r ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have ht := invCayleyReal_denom t
  have hD : (1:ℂ)-(a*t:ℝ)*I ≠ 0 := by
    intro h
    have H := congrArg Complex.re h
    norm_num [Complex.mul_re] at H
  let D := 1 - (r:ℂ)*invCayleyReal t
  let N := 1 + (r:ℂ)*invCayleyReal t
  have hIdD : D * ((t:ℂ)+I) = (I*(1+(r:ℂ))) * ((1:ℂ)-(a*t:ℝ)*I) := by
    unfold D invCayleyReal a coneScale
    push_cast
    field_simp [hd, ht]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hIdN : (I*N) * ((t:ℂ)+I) = (I*(1+(r:ℂ))) * ((t:ℂ)+(a:ℂ)*I) := by
    unfold N invCayleyReal a coneScale
    push_cast
    field_simp [hd, ht]
    ring
  have hrd : D ≠ 0 := by
    intro he
    rw [he, zero_mul] at hIdD
    exact (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hd) hD) hIdD.symm
  change I * (N/D) = ((t:ℂ)+(a:ℂ)*I)/(1-(a*t:ℝ)*I)
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hrd hD).mpr
  apply mul_right_cancel₀ ht
  calc
    _ = (I*N*((t:ℂ)+I))*((1:ℂ)-(a*t:ℝ)*I) := by ring
    _ = ((t:ℂ)+(a:ℂ)*I)*(D*((t:ℂ)+I)) := by rw [hIdN, hIdD]; ring
    _ = _ := by ring

private theorem radialLift_coords {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    let a := coneScale r
    (radialLift r t).re = (t-a^2*t)/(1+(a*t)^2) ∧
    (radialLift r t).im = a*(1+t^2)/(1+(a*t)^2) := by
  rw [radialLift_explicit hr t]
  dsimp only
  constructor
  · rw [Complex.div_re]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, zero_sub, sub_zero, add_zero, zero_add,
      mul_one, pow_two]
    ring
  · rw [Complex.div_im]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, zero_sub, sub_zero, add_zero, zero_add,
      mul_one, pow_two]
    ring

private theorem coneScale_pos_le {r : ℝ} (hr : r ∈ Ico 0 1) :
    0 < coneScale r ∧ coneScale r ≤ 1 := by
  unfold coneScale
  exact ⟨div_pos (sub_pos.mpr hr.2) (by linarith [hr.1]),
    (div_le_one (by linarith [hr.1])).mpr (by linarith [hr.1])⟩

private theorem radialLift_cone {r : ℝ} (hr : r ∈ Ico 0 1) (t : ℝ) :
    0 < (radialLift r t).im ∧
    |(radialLift r t).re-t| ≤ |t| * (radialLift r t).im := by
  have ha := coneScale_pos_le hr
  obtain ⟨hre, him⟩ := radialLift_coords hr.1 t
  let a := coneScale r
  have hd : 0 < 1+(a*t)^2 := by positivity
  change (radialLift r t).re = (t-a^2*t)/(1+(a*t)^2) at hre
  change (radialLift r t).im = a*(1+t^2)/(1+(a*t)^2) at him
  have hA : 0 < a := ha.1
  have hB : a ≤ 1 := ha.2
  rw [hre, him]
  constructor
  · positivity
  · rw [div_sub' hd.ne', mul_div_assoc]
    have he : t-a^2*t - (1+(a*t)^2)*t = -(a*a*(t*(1+t^2))) := by ring
    rw [he, abs_div, abs_of_pos hd, abs_neg, abs_mul, abs_mul a a,
      abs_of_pos hA, abs_mul t, abs_of_pos (by positivity : 0 < 1+t^2)]
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd.le
    have hh : a*a ≤ a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hB hA.le
    calc
      _ ≤ a * (|t| * (1+t^2)) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring

private theorem radialLift_norm_le {r : ℝ} (hr : r ∈ Ico 0 1) (t : ℝ) :
    ‖radialLift r t‖ ≤ 1+|t| := by
  rw [radialLift_explicit hr.1 t, norm_div]
  let a := coneScale r
  have ha : 0 < a := (coneScale_pos_le hr).1
  have hle : a ≤ 1 := (coneScale_pos_le hr).2
  have hd : 1 ≤ ‖(1:ℂ)-(a*t:ℝ)*I‖ := by
    have H := Complex.re_le_norm ((1:ℂ)-(a*t:ℝ)*I)
    simpa [Complex.mul_re] using H
  have hn := norm_add_le (t:ℂ) ((a:ℂ)*I)
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hn
  change ‖(t:ℂ)+(a:ℂ)*I‖ / ‖(1:ℂ)-(a*t:ℝ)*I‖ ≤ _
  exact (div_le_self (norm_nonneg _) hd).trans (hn.trans (by linarith))

private theorem radialLift_limit (t : ℝ) :
    Tendsto (fun r : ℝ => radialLift r t) (𝓝[<] (1:ℝ)) (𝓝 (t:ℂ)) := by
  have hne : (1:ℂ) - invCayleyReal t ≠ 0 := by
    intro h
    have he := (sub_eq_zero.mp h).symm
    unfold invCayleyReal at he
    rw [div_eq_iff (invCayleyReal_denom t), one_mul] at he
    have h := congrArg Complex.im he
    norm_num at h
  have H : ContinuousAt (fun r : ℝ => radialLift r t) 1 := by
    unfold radialLift cayley
    have h : (1:ℂ) - ((1:ℝ):ℂ)*invCayleyReal t ≠ 0 := by simpa using hne
    exact continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) h)
  have h₀ : radialLift 1 t = (t:ℂ) := by
    rw [radialLift_explicit (by norm_num)]
    simp [coneScale]
  rw [← h₀]
  exact H.continuousWithinAt

private theorem seedDominant_integrable :
    Integrable (fun t : ℝ => Real.sqrt (2+|t|)/(Real.pi*(1+t^2))) volume := by
  have H : Integrable (fun t : ℝ => (1+t^2)^((-3:ℝ)/4)) volume := by
    have H := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3/2) (by norm_num))
    simpa only [Real.norm_eq_abs, sq_abs, show -(3/2:ℝ)/2=(-3:ℝ)/4 by ring] using H
  have hm : Measurable (fun t : ℝ => Real.sqrt (2+|t|)/(Real.pi*(1+t^2))) := by fun_prop
  refine (H.const_mul (Real.sqrt 3/Real.pi)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have hp : 0 < 1+t^2 := by positivity
  have hsq : 0 ≤ 2+|t| := by positivity
  have ha : 2+|t| ≤ 3 * Real.sqrt (1+t^2) := by
    apply (sq_le_sq₀ hsq (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hp.le]
    nlinarith only [sq_nonneg (2*|t|-1), sq_abs t]
  have hb : Real.sqrt (2+|t|) ≤ Real.sqrt 3 * (1+t^2)^((1:ℝ)/4) := by
    have HL := Real.sqrt_le_sqrt ha
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at HL
    simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,
      show (1/2:ℝ)*(1/2)=1/4 by ring] at HL
    simpa only [Real.sqrt_eq_rpow] using HL
  rw [Real.norm_of_nonneg (by positivity)]
  have he : (Real.sqrt 3/Real.pi) * (1+t^2)^((-3:ℝ)/4) =
      (Real.sqrt 3 * (1+t^2)^((1:ℝ)/4))/(Real.pi*(1+t^2)) := by
    rw [show (-3:ℝ)/4 = (1:ℝ)/4-1 by ring, Real.rpow_sub hp, Real.rpow_one]
    field_simp [hp.ne', Real.pi_ne_zero]
  rw [he]
  exact div_le_div_of_nonneg_right hb (by positivity)

/-- The seam identity for the complex half-line profile, before scaling.
This is the boundary matching integral; it is not yet a weak eigenfunction. -/
theorem halfLine_matching_integral {y : ℝ} (hy : 0 ≤ y) :
    (∫ t : ℝ, ((1/(Real.pi*(1+t^2)) : ℝ):ℂ) *
      (Complex.exp (halfLineLogFactor (t:ℂ)) * Complex.exp (I*(y:ℂ)*(t:ℂ)))) =
    Complex.exp (halfLineLogFactor I) * (Real.exp (-y):ℂ) := by
  let g := fun z : ℂ => Complex.exp (halfLineLogFactor z) * Complex.exp (I*(y:ℂ)*z)
  have hg (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ g z := by
    exact (halfLineLogFactor_holomorphic hz).cexp.mul (by fun_prop)
  have hband : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), r ∈ Ico 0 1 := by
    have H := (nhdsWithin_le_nhds (s := Iio (1:ℝ))) (Ici_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [H, self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)] with r h₀ h₁
    exact ⟨h₀,h₁⟩
  have hab (z : ℂ) (hz : 0 < z.im) : ‖g z‖ ≤ Real.sqrt (1+‖z‖) := by
    have hl := exp_halfLineLogFactor_bound hz
    have hr : ‖Complex.exp (I*(y:ℂ)*z)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, one_mul, zero_add, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg hy hz.le)
    unfold g
    rw [norm_mul]
    exact (mul_le_mul hl hr (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  have hlim (t : ℝ) : Tendsto (fun r : ℝ => g (radialLift r t))
      (𝓝[<] (1:ℝ)) (𝓝 (g (t:ℂ))) := by
    have H := halfLineLogFactor_nt_limit (radialLift_limit t)
      (hband.mono (fun _ hr => (radialLift_cone hr t).1))
      (abs_nonneg t) (hband.mono (fun _ hr => (radialLift_cone hr t).2))
    unfold g
    exact ((Complex.continuous_exp.tendsto _).comp H).mul
      ((Complex.continuous_exp.tendsto _).comp ((radialLift_limit t).const_mul _))
  have hm := cauchy_boundary_mean hg (G := fun t => g (t:ℂ))
    (Eventually.of_forall hlim) _ seedDominant_integrable ?_
  · change _ = _ at hm
    have hs : I*(y:ℂ)*I = (-(y:ℂ)) := by
      rw [mul_right_comm, Complex.I_mul_I, neg_one_mul]
    simpa only [g, hs, ← Complex.ofReal_neg, Complex.ofReal_exp] using hm
  · filter_upwards [hband] with r hr
    filter_upwards with t
    change ‖((1/(Real.pi*(1+t^2)) : ℝ):ℂ) * g (radialLift r t)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have H : ‖g (radialLift r t)‖ ≤ Real.sqrt (2+|t|) :=
      (hab _ (radialLift_cone hr t).1).trans
        (Real.sqrt_le_sqrt (by linarith [radialLift_norm_le hr t]))
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_left H (show 0 ≤ (Real.pi*(1+t^2))⁻¹ by positivity)

/-- The actual normalized holomorphic factor has the phase π/8 at i. -/
theorem halfLineLogFactor_I_im : (halfLineLogFactor Complex.I).im = Real.pi/8 := by
  rw [halfLineLogFactor, Complex.div_ofReal_im]
  have hi := factorIntegrand_integrable (show 0 < Complex.I.im by simp)
  have he : (∫ s in Ioi (0 : ℝ), (factorIntegrand Complex.I s).im) =
      (∫ s in Ioi (0 : ℝ), (Complex.log ((s:ℂ)+Complex.I)).im / (1+s^2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hpos : 0 < (1+s : ℝ) := by
      have hh : 0 < s := hs
      positivity
    rw [factorIntegrand, Complex.div_ofReal_im,
      show 1+(s:ℂ) = ((1+s : ℝ):ℂ) by push_cast; rfl,
      show (I+(s:ℂ))/((1+s : ℝ):ℂ) = (I+(s:ℂ))*(((1+s : ℝ)⁻¹ : ℝ):ℂ) by
        rw [div_eq_mul_inv, Complex.ofReal_inv],
      Complex.log_im,
      Complex.arg_mul_real (inv_pos.mpr hpos), ← Complex.log_im, add_comm Complex.I]
  change ((∫ s in Ioi (0 : ℝ), factorIntegrand Complex.I s).im) / Real.pi = _
  have H := _root_.integral_im hi
  change (∫ s in Ioi (0 : ℝ), (factorIntegrand Complex.I s).im) =
    (∫ s in Ioi (0 : ℝ), factorIntegrand Complex.I s).im at H
  rw [← H, he]
  exact phase_complex_log

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

theorem halfLineLogFactor_measurable : Measurable halfLineLogFactor := by
  have H : Measurable (fun p : ℂ × ℝ => factorIntegrand p.1 p.2) := by
    unfold factorIntegrand
    refine Measurable.div (Measurable.clog ?_) (by fun_prop)
    fun_prop
  exact (H.stronglyMeasurable.integral_prod_right' (ν := posVolume)).measurable.div measurable_const

theorem factorIntegrand_real_integrable (t : ℝ) :
    Integrable (factorIntegrand (t:ℂ)) posVolume := by
  let L := Real.log (2+|t|)
  let B := fun s => (2*|L|+Real.pi)*(1+s^2)⁻¹ + |Real.log (min 1 |s+t|)|
  have hB : Integrable B posVolume :=
    (integrable_inv_one_add_sq.integrableOn.const_mul _).add (log_near_singularity_integrable t).integrableOn
  have hm : Measurable (factorIntegrand (t:ℂ)) := by
    unfold factorIntegrand
    refine Measurable.div (Measurable.clog ?_) (by fun_prop)
    fun_prop
  refine hB.mono' hm.aestronglyMeasurable ?_
  have ha : ∀ᵐ s : ℝ ∂posVolume, s ∈ Ioi (0:ℝ) ∧ s ≠ -t := by
    refine (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae ?_)
    rw [ae_iff]
    simp
  filter_upwards [ha] with s hs
  have hs₀ : 0 ≤ s := (show 0 < s from hs.1).le
  have hpos : 0 < 1+s := by positivity
  have hq : 0 < 2+|t| := by positivity
  let z := ((t:ℂ)+(s:ℂ))/(1+(s:ℂ))
  have hz : ‖z‖ = |s+t|/(1+s) := by
    unfold z
    rw [show (t:ℂ)+(s:ℂ) = ((t+s:ℝ):ℂ) by push_cast; rfl,
      show 1+(s:ℂ) = ((1+s:ℝ):ℂ) by push_cast; rfl,
      norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hpos, add_comm t s]
  have hst : 0 < |s+t| := abs_pos.mpr (by intro h; exact hs.2 (by linarith))
  have hmin : 0 < min 1 |s+t| := lt_min (by norm_num) hst
  have htail : s ≤ |t|+|s+t| := by
    have H := abs_sub (s+t) t
    rw [add_sub_cancel_right, abs_of_nonneg hs₀, add_comm] at H
    exact H
  have hlo : min 1 |s+t| / (2+|t|) ≤ ‖z‖ := by
    rw [hz, div_le_div_iff₀ hq hpos]
    by_cases h : |s+t| ≤ 1
    · rw [min_eq_right h]
      exact mul_le_mul_of_nonneg_left (by linarith only [htail, h]) hst.le
    · have h' : 1 ≤ |s+t| := le_of_not_ge h
      rw [min_eq_left h', one_mul]
      nlinarith only [htail, h', mul_nonneg (abs_nonneg t) (sub_nonneg.mpr h')]
  have hlow := Real.log_le_log (div_pos hmin hq) hlo
  rw [Real.log_div hmin.ne' hq.ne'] at hlow
  have hhigh : Real.log ‖z‖ ≤ L :=
    Real.log_le_log (hz ▸ div_pos hst hpos)
      ((halfLineRatio_norm hs₀).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith))
  have hRe : |(Complex.log z).re| ≤ |Real.log (min 1 |s+t|)|+2*|L| := by
    rw [Complex.log_re, abs_le]
    unfold L at *
    constructor
    · linarith only [hlow, neg_abs_le (Real.log (min 1 |s+t|)), le_abs_self (Real.log (2+|t|)),
        abs_nonneg (Real.log (2+|t|))]
    · linarith only [hhigh, le_abs_self (Real.log (2+|t|)), abs_nonneg (Real.log (min 1 |s+t|)),
        abs_nonneg (Real.log (2+|t|))]
  have hIm : |(Complex.log z).im| ≤ Real.pi := by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
  have hn := (Complex.norm_le_abs_re_add_abs_im (Complex.log z)).trans (add_le_add hRe hIm)
  change ‖Complex.log z / ((1+s^2 : ℝ):ℂ)‖ ≤ B s
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
  have hweight : (1+s^2)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg s))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (2*|L|+Real.pi)*(1+s^2)⁻¹ + |Real.log (min 1 |s+t|)| *(1+s^2)⁻¹ := by ring
    _ ≤ B s := add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hweight) _

/-- Boundary phase, including the cut on the negative axis. -/
theorem halfLineLogFactor_real_im (t : ℝ) :
    (halfLineLogFactor (t:ℂ)).im = Real.arctan (max 0 (-t)) := by
  let b := max 0 (-t)
  have he : EqOn (fun s => (factorIntegrand (t:ℂ) s).im)
      ((Ioo 0 b).indicator (fun s => Real.pi / (1+s^2))) (Ioi 0) := by
    intro s hs
    have hs₀ : 0 < s := hs
    have hb : 0 < 1+s := by positivity
    change (factorIntegrand (t:ℂ) s).im = _
    rw [factorIntegrand, Complex.div_ofReal_im, Complex.log_im,
      show ((t:ℂ)+(s:ℂ))/(1+(s:ℂ)) = (( (t+s)/(1+s) : ℝ):ℂ) by push_cast; rfl]
    by_cases hp : s < -t
    · rw [indicator_of_mem (show s ∈ Ioo 0 b from ⟨hs₀, hp.trans_le (le_max_right _ _)⟩),
        Complex.arg_ofReal_of_neg (div_neg_of_neg_of_pos (by linarith) hb)]
    · have hm : b ≤ s := max_le hs₀.le (le_of_not_gt hp)
      rw [indicator_of_notMem (show s ∉ Ioo 0 b from fun h => (not_lt_of_ge hm) h.2),
        Complex.arg_ofReal_of_nonneg (div_nonneg (by linarith [le_of_not_gt hp]) hb.le), zero_div]
  unfold halfLineLogFactor
  rw [Complex.div_ofReal_im]
  have H := _root_.integral_im (factorIntegrand_real_integrable t)
  change (∫ s in Ioi (0 : ℝ), (factorIntegrand (t:ℂ) s).im) =
    (∫ s in Ioi (0 : ℝ), factorIntegrand (t:ℂ) s).im at H
  rw [← H, setIntegral_congr_fun measurableSet_Ioi he, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_max_left 0 (-t))]
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
    integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
  rw [mul_comm Real.pi, mul_inv_cancel_right₀ Real.pi_ne_zero]

end OMA.MO433746IntervalSpectrum
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors.
Ported to Lean 4.33.1 and renamed for this module. The Apache license
applicable to this portion appears at the end of the file.
Source: TauCeti/Analysis/Complex/Conformal/Removability/Basic.lean
at f98bd9c3c208db35fc8f57a4d28b8c152fb83008.
-/
namespace OMA.MO433746IntervalSpectrum.Removability

open Complex Set intervalIntegral MeasureTheory
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set ℂ} {F : ℂ → E}

/-- A rectangle whose open imaginary range avoids `0` has a vanishing boundary integral for any
function continuous on a domain `Ω` containing the (closed) rectangle and holomorphic on the part
of `Ω` off the real axis. This is the per-rectangle input to Morera's theorem; it is applied both
to axis-avoiding rectangles directly and to the two axis-bounded halves of a straddling
rectangle. -/
private lemma boundaryIntegral_eq_zero_off_axis
    (hcont : ContinuousOn F Ω) (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ 0}))
    {z w : ℂ} (hsub : Complex.Rectangle z w ⊆ Ω) (haxis : (0 : ℝ) ∉ uIoo z.im w.im) :
    ((∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))) = 0 := by
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z w
    (hcont.mono hsub) (hdiff.mono fun p hp => ?_)
  rw [Complex.mem_reProdIm, Ioo_min_max, Ioo_min_max] at hp
  exact ⟨hsub (Complex.mem_reProdIm.mpr ⟨uIoo_subset_uIcc_self hp.1, uIoo_subset_uIcc_self hp.2⟩),
    fun h0 => haxis (h0 ▸ hp.2)⟩

/-- The integral of `F` along a vertical edge of the rectangle — the edge with fixed real part `a`
— splits at the real axis: the interval integral over `[[z.im, w.im]]` equals the sum of the
integrals over `z.im → 0` and `0 → w.im`, whenever `F` is continuous on a domain `Ω` containing the
rectangle and `0` lies in the imaginary range `[[z.im, w.im]]`. This is the edge-splitting step
used to recombine the two halves of a straddling rectangle. -/
private lemma vertical_edge_split_at_zero
    (hcont : ContinuousOn F Ω) {z w : ℂ} (hsub : Complex.Rectangle z w ⊆ Ω)
    (h0mem : (0 : ℝ) ∈ [[z.im, w.im]]) {a : ℝ} (ha : a ∈ [[z.re, w.re]]) :
    (∫ y : ℝ in z.im..w.im, F (↑a + ↑y * I)) =
      (∫ y : ℝ in z.im..(0 : ℝ), F (↑a + ↑y * I)) +
        ∫ y : ℝ in (0 : ℝ)..w.im, F (↑a + ↑y * I) := by
  -- `F` is continuous along the edge, hence interval-integrable on the parts below and above `0`.
  have contV : ContinuousOn (fun t : ℝ => F (↑a + ↑t * I)) [[z.im, w.im]] :=
    hcont.comp (by fun_prop) fun t ht => hsub (by
      rw [Complex.Rectangle, Complex.mem_reProdIm]
      exact ⟨by simpa using ha, by simpa using ht⟩)
  refine (integral_add_adjacent_intervals ?_ ?_).symm
  · exact (contV.mono (uIcc_subset_uIcc left_mem_uIcc h0mem)).intervalIntegrable
  · exact (contV.mono (uIcc_subset_uIcc h0mem right_mem_uIcc)).intervalIntegrable

/-- A rectangle that *straddles* the real axis — `0` lies strictly inside its imaginary range — has
a vanishing boundary integral: split it at the axis into a lower and an upper half, each an
axis-bounded rectangle handled by `boundaryIntegral_eq_zero_off_axis`, and recombine, the shared
axis edge cancelling. -/
private lemma boundaryIntegral_eq_zero_of_straddling
    (hcont : ContinuousOn F Ω) (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ 0}))
    {z w : ℂ} (hsub : Complex.Rectangle z w ⊆ Ω) (hstr : (0 : ℝ) ∈ uIoo z.im w.im) :
    ((∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))) = 0 := by
  have h0mem : (0 : ℝ) ∈ [[z.im, w.im]] := uIoo_subset_uIcc_self hstr
  -- The lower half `[z, ↑w.re]` and the upper half `[↑z.re, w]`, each bounded by the axis.
  have R1 := boundaryIntegral_eq_zero_off_axis hcont hdiff (z := z) (w := w.re)
    (fun p hp => hsub <| by
      simp only [Complex.Rectangle, Complex.mem_reProdIm, Complex.ofReal_re,
        Complex.ofReal_im] at hp ⊢
      exact ⟨hp.1, uIcc_subset_uIcc left_mem_uIcc h0mem hp.2⟩) (by simp)
  have R2 := boundaryIntegral_eq_zero_off_axis hcont hdiff (z := z.re) (w := w)
    (fun p hp => hsub <| by
      simp only [Complex.Rectangle, Complex.mem_reProdIm, Complex.ofReal_re,
        Complex.ofReal_im] at hp ⊢
      exact ⟨hp.1, uIcc_subset_uIcc h0mem right_mem_uIcc hp.2⟩) (by simp)
  simp only [Complex.ofReal_re, Complex.ofReal_im] at R1 R2
  -- Split each vertical edge at the axis into its part below and its part above.
  rw [vertical_edge_split_at_zero hcont hsub h0mem right_mem_uIcc,
    vertical_edge_split_at_zero hcont hsub h0mem left_mem_uIcc, smul_add, smul_add]
  linear_combination (norm := module) R1 + R2

variable [CompleteSpace E]

/-- **Painlevé removability of the real axis.** A function continuous on an open set `Ω ⊆ ℂ` and
holomorphic on the part of `Ω` off the real axis is holomorphic on all of `Ω`.

This is the base case of removability across a line: an arbitrary line is reduced to it by an
affine change of variable in
`TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω)
    (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ 0})) :
    DifferentiableOn ℂ F Ω := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hΩ).mp ⟨?_, hcont⟩
  intro z w hsub
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  by_cases hstr : (0 : ℝ) ∈ uIoo z.im w.im
  · exact boundaryIntegral_eq_zero_of_straddling hcont hdiff hsub hstr
  · exact boundaryIntegral_eq_zero_off_axis hcont hdiff hsub hstr

/-- **Gluing across the real axis.** A function on an open set `Ω ⊆ ℂ` that is holomorphic on the
open upper part and on the open lower part of `Ω`, and merely *continuous* on `Ω`, is holomorphic
on all of `Ω`. This is the form in which removability is used to glue two separately defined
holomorphic branches along the axis, as in the Schwarz reflection principle. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_im_pos_of_differentiableOn_im_neg
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω)
    (hpos : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | 0 < z.im}))
    (hneg : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im < 0})) :
    DifferentiableOn ℂ F Ω := by
  refine differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hΩ hcont ?_
  have hoffAxis : Ω ∩ {z : ℂ | z.im ≠ 0} = Ω ∩ {z | 0 < z.im} ∪ Ω ∩ {z | z.im < 0} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, ne_iff_lt_or_gt]
    tauto
  rw [hoffAxis]
  exact hpos.union_of_isOpen hneg (hΩ.inter (isOpen_lt continuous_const continuous_im))
    (hΩ.inter (isOpen_lt continuous_im continuous_const))

private theorem
    differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap_of_ne
    {p q : ℂ} {S : Set ℂ}
    (hpq : p ≠ q) (hS : S ⊆ Set.range (AffineMap.lineMap (k := ℝ) p q))
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω) (hdiff : DifferentiableOn ℂ F (Ω \ S)) :
    DifferentiableOn ℂ F Ω := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hφdiff : Differentiable ℂ (fun w : ℂ => p + (q - p) * w) := by fun_prop
  have hψdiff : Differentiable ℂ (fun z : ℂ => (z - p) / (q - p)) := by fun_prop
  -- `w ↦ p + (q - p) * w` is a biholomorphism of `ℂ`, with inverse `z ↦ (z - p) / (q - p)`.
  have hφinv : ∀ z : ℂ, p + (q - p) * ((z - p) / (q - p)) = z := fun z => by
    rw [mul_div_cancel₀ _ hd]; ring
  have hΩ'open : IsOpen ((fun w : ℂ => p + (q - p) * w) ⁻¹' Ω) := hΩ.preimage hφdiff.continuous
  -- Pulled back along the chart, the removable set is swallowed by the real axis.
  have key : DifferentiableOn ℂ (F ∘ fun w : ℂ => p + (q - p) * w)
      ((fun w : ℂ => p + (q - p) * w) ⁻¹' Ω) := by
    refine differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hΩ'open
      (hcont.comp hφdiff.continuous.continuousOn fun w hw => hw) ?_
    refine hdiff.comp hφdiff.differentiableOn fun w hw => ⟨hw.1, fun hmem => hw.2 ?_⟩
    obtain ⟨t, ht⟩ := hS hmem
    rw [AffineMap.lineMap_apply_module', Complex.real_smul] at ht
    -- `t * (q - p) + p = p + (q - p) * w` forces `w = t`, hence `w.im = 0`.
    have hwt : (q - p) * w = (q - p) * (t : ℂ) := by linear_combination -ht
    simp [mul_left_cancel₀ hd hwt]
  -- Transport back along the inverse chart.
  refine (key.comp hψdiff.differentiableOn fun z hz => ?_).congr fun z _ => ?_
  · simpa only [Set.mem_preimage, hφinv z] using hz
  · simp only [Function.comp_apply, hφinv z]

/-- **Painlevé removability across a line.** Let `S` be any subset of the line through points
`p` and `q`, such as the whole line or a segment. A function continuous on an open set `Ω ⊆ ℂ`
and holomorphic on `Ω \ S` is holomorphic on all of `Ω`.

For distinct `p` and `q`, the line is straightened to the real axis by the affine chart
`w ↦ p + (q - p) * w`; when `p = q`, `S` is a singleton and is contained in any nondegenerate
line through `p`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap
    {p q : ℂ} {S : Set ℂ}
    (hS : S ⊆ Set.range (AffineMap.lineMap (k := ℝ) p q))
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω) (hdiff : DifferentiableOn ℂ F (Ω \ S)) :
    DifferentiableOn ℂ F Ω := by
  by_cases hpq : p = q
  · subst q
    refine differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap_of_ne
      (p := p) (q := p + 1) (by simp) (fun z hz => ?_) hΩ hcont hdiff
    obtain ⟨t, rfl⟩ := hS hz
    exact ⟨0, by simp⟩
  · exact differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap_of_ne
      hpq hS hΩ hcont hdiff

/-- **Painlevé removability across a horizontal line.** A function continuous on an open set
`Ω ⊆ ℂ` and holomorphic off the horizontal line `{z | z.im = c}` is holomorphic on all of `Ω`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_diff_im_eq {c : ℝ}
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω)
    (hdiff : DifferentiableOn ℂ F (Ω \ {z : ℂ | z.im = c})) :
    DifferentiableOn ℂ F Ω := by
  refine differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap
    (p := c * I) (q := 1 + c * I) (fun z hz => ?_) hΩ hcont hdiff
  rw [mem_ofPred_eq] at hz
  exact ⟨z.re, Complex.ext (by simp [AffineMap.lineMap_apply_module'])
    (by simp [AffineMap.lineMap_apply_module', hz])⟩

/-- **Painlevé removability across a vertical line.** A function continuous on an open set
`Ω ⊆ ℂ` and holomorphic off the vertical line `{z | z.re = c}` is holomorphic on all of `Ω`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_diff_re_eq {c : ℝ}
    (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω)
    (hdiff : DifferentiableOn ℂ F (Ω \ {z : ℂ | z.re = c})) :
    DifferentiableOn ℂ F Ω := by
  refine differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap
    (p := (c : ℂ)) (q := (c : ℂ) + I) (fun z hz => ?_) hΩ hcont hdiff
  rw [mem_ofPred_eq] at hz
  exact ⟨z.im, Complex.ext (by simp [AffineMap.lineMap_apply_module', hz])
    (by simp [AffineMap.lineMap_apply_module'])⟩

end OMA.MO433746IntervalSpectrum.Removability
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

private noncomputable def liftAt (t r : ℝ) : ℂ := (t:ℂ)+(r:ℂ)*Complex.I

theorem exp_halfLineLogFactor_real_bound (t : ℝ) :
    ‖Complex.exp (halfLineLogFactor (t:ℂ))‖ ≤ Real.sqrt (1+|t|) := by
  have ht : Tendsto (liftAt t) (𝓝[>] (0:ℝ)) (𝓝 (t:ℂ)) := by
    have H : ContinuousAt (liftAt t) 0 := by unfold liftAt; fun_prop
    have H' := H.continuousWithinAt (s := Ioi (0:ℝ))
    change Tendsto (liftAt t) (𝓝[>] (0:ℝ)) (𝓝 (liftAt t 0)) at H'
    simpa only [liftAt, Complex.ofReal_zero, zero_mul, add_zero] using H'
  have hr : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hI : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < (liftAt t r).im :=
    hr.mono (by intro r h; simpa [liftAt, Complex.mul_im] using h)
  have hc : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), |(liftAt t r).re-t| ≤ 0*(liftAt t r).im := by
    filter_upwards with r
    simp [liftAt, Complex.mul_re]
  have H := halfLineLogFactor_nt_limit ht hI (le_refl 0) hc
  have HL := (((Complex.continuous_exp.tendsto _).comp H).norm)
  have HR : Tendsto (fun r => Real.sqrt (1+‖liftAt t r‖))
      (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt (1+|(t:ℝ)|))) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, Function.comp_def] using
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add ht.norm)
  exact le_of_tendsto_of_tendsto HL HR (hI.mono fun _ hr => exp_halfLineLogFactor_bound hr)

noncomputable def halfLineDensity (t : ℝ) : ℂ :=
  ((1/(Real.pi*(1+t^2)) : ℝ):ℂ) * Complex.exp (halfLineLogFactor (t:ℂ))

theorem halfLineDensity_measurable : Measurable halfLineDensity := by
  unfold halfLineDensity
  exact Measurable.mul (by fun_prop)
    (Complex.continuous_exp.measurable.comp (halfLineLogFactor_measurable.comp (by fun_prop)))

theorem halfLineDensity_integrable : Integrable halfLineDensity := by
  refine seedDominant_integrable.mono' halfLineDensity_measurable.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [halfLineDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
    mul_le_mul_of_nonneg_left ((exp_halfLineLogFactor_real_bound t).trans
      (Real.sqrt_le_sqrt (by linarith : 1+|t| ≤ 2+|t|)))
      (show 0 ≤ (Real.pi*(1+t^2))⁻¹ by positivity)

private noncomputable def profileLaplace (s : Set ℝ) (z : ℂ) : ℂ :=
  ∫ t in s, halfLineDensity t * Complex.exp ((t:ℂ)*z)

private theorem exp_t_mul_bound {z : ℂ} {t : ℝ} (h : t*z.re ≤ 0) :
    ‖Complex.exp ((t:ℂ)*z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa [Complex.mul_re] using h

private theorem profileLaplace_integrable {s : Set ℝ} (hs : MeasurableSet s) {z : ℂ}
    (h : ∀ t ∈ s, t*z.re ≤ 0) :
    IntegrableOn (fun t => halfLineDensity t * Complex.exp ((t:ℂ)*z)) s := by
  refine halfLineDensity_integrable.integrableOn.norm.mono'
    (halfLineDensity_measurable.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) hs] with t ht
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_t_mul_bound (h t ht))

private theorem profileLaplace_continuousOn {s : Set ℝ} (hs : MeasurableSet s) {S : Set ℂ}
    (h : ∀ z ∈ S, ∀ t ∈ s, t*z.re ≤ 0) : ContinuousOn (profileLaplace s) S := by
  intro z hz
  have hn : ∀ᶠ w in 𝓝[S] z, w ∈ S := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖halfLineDensity t‖)
  · exact Eventually.of_forall (fun _ => (halfLineDensity_measurable.mul (by fun_prop)).aestronglyMeasurable)
  · filter_upwards [hn] with w hw
    filter_upwards [ae_restrict_mem (μ := volume) hs] with t ht
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_t_mul_bound (h w hw t ht))
  · exact halfLineDensity_integrable.integrableOn.norm
  · refine Eventually.of_forall (fun t => ?_)
    have H : ContinuousAt (fun w : ℂ => halfLineDensity t * Complex.exp ((t:ℂ)*w)) z := by fun_prop
    exact H.tendsto.mono_left nhdsWithin_le_nhds

private theorem profileLaplace_norm_le {s : Set ℝ} (hs : MeasurableSet s) {z : ℂ}
    (h : ∀ t ∈ s, t*z.re ≤ 0) :
    ‖profileLaplace s z‖ ≤ ∫ t : ℝ, ‖halfLineDensity t‖ := by
  unfold profileLaplace
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (profileLaplace_integrable hs h).norm
    halfLineDensity_integrable.integrableOn.norm ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) hs] with t ht
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_t_mul_bound (h t ht))
  · exact setIntegral_le_integral halfLineDensity_integrable.norm (Eventually.of_forall (fun _ => norm_nonneg _))

private theorem profileLaplace_derivative {s : Set ℝ} (hs : MeasurableSet s) {z : ℂ} {S : Set ℂ}
    (hS : S ∈ 𝓝 z) {d : ℝ} (hd : 0 < d)
    (h : ∀ w ∈ S, ∀ t ∈ s, t*w.re ≤ -d*|t|) :
    IntegrableOn (fun t => halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*z))) s ∧
    HasDerivAt (profileLaplace s)
      (∫ t in s, halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*z))) z := by
  let G := fun (w : ℂ) (t : ℝ) => halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*w))
  have H (w : ℂ) : Measurable (G w) := halfLineDensity_measurable.mul (by fun_prop)
  have hInt : IntegrableOn (fun t => halfLineDensity t * Complex.exp ((t:ℂ)*z)) s :=
    profileLaplace_integrable hs (fun t ht =>
      (h z (mem_of_mem_nhds hS) t ht).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (abs_nonneg _)))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => halfLineDensity t * Complex.exp ((t:ℂ)*w)) (μ := volume.restrict s)
    (F' := G) (bound := fun t => (Real.exp (-1)/d)*‖halfLineDensity t‖) hS
    (Eventually.of_forall (fun _ => (halfLineDensity_measurable.mul (by fun_prop)).aestronglyMeasurable))
    hInt (H z).aestronglyMeasurable ?_ (halfLineDensity_integrable.integrableOn.norm.const_mul _) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) hs] with t ht w hw
    change ‖G w t‖ ≤ _
    dsimp only [G]
    have hre : ((t:ℂ)*w).re = t*w.re := by simp [Complex.mul_re]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
    have hb : |t| * Real.exp (t*w.re) ≤ Real.exp (-1)/d := by
      apply (le_div_iff₀ hd).mpr
      calc
        _ ≤ |t| *Real.exp (-(d*|t|))*d := by
          gcongr
          simpa only [neg_mul] using h w hw t ht
        _ = (d*|t|)*Real.exp (-(d*|t|)) := by ring
        _ ≤ _ := Real.mul_exp_neg_le_exp_neg_one _
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb (norm_nonneg (halfLineDensity t))
  · exact Eventually.of_forall fun t w _ => by
      have HH := (((hasDerivAt_id' w).const_mul (t:ℂ)).cexp.const_mul (halfLineDensity t))
      simpa only [G, mul_one, mul_comm (Complex.exp ((t:ℂ)*w))] using HH

private theorem profileLaplace_neg_derivative {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t => halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*z))) (Iio 0) ∧
    HasDerivAt (profileLaplace (Iio 0))
      (∫ t in Iio (0:ℝ), halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*z))) z := by
  refine profileLaplace_derivative measurableSet_Iio
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show z.re/2 < z.re by linarith)) (d := z.re/2) (by linarith) ?_
  intro w hw t ht
  have h₀ : t < 0 := ht
  have h₁ : z.re/2 < w.re := hw
  rw [abs_of_neg h₀]
  calc
    _ ≤ t*(z.re/2) := mul_le_mul_of_nonpos_left h₁.le h₀.le
    _ = _ := by ring

private theorem profileLaplace_pos_derivative {z : ℂ} (hz : z.re < 0) :
    HasDerivAt (profileLaplace (Ioi 0))
      (∫ t in Ioi (0:ℝ), halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*z))) z := by
  refine (profileLaplace_derivative measurableSet_Ioi
    ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show z.re < z.re/2 by linarith)) (d := -(z.re/2)) (by linarith) ?_).2
  intro w hw t ht
  have h₀ : 0 < t := ht
  have h₁ : w.re < z.re/2 := hw
  rw [abs_of_pos h₀, neg_neg, mul_comm (z.re/2)]
  exact mul_le_mul_of_nonneg_left h₁.le h₀.le

private noncomputable def phaseWave (z : ℂ) : ℂ :=
  Complex.exp (Complex.I*(z+(Real.pi/8:ℝ)))

private noncomputable def profileScale : ℝ :=
  Real.exp (-(halfLineLogFactor Complex.I).re)

noncomputable def halfLineProfile (z : ℂ) : ℂ :=
  if 0 ≤ z.re then phaseWave z - (profileScale:ℂ)*profileLaplace (Iio 0) z
  else (profileScale:ℂ)*profileLaplace (Ioi 0) z

private theorem profile_matched {z : ℂ} (hx : z.re = 0) (hy : 0 ≤ z.im) :
    phaseWave z - (profileScale:ℂ)*profileLaplace (Iio 0) z =
      (profileScale:ℂ)*profileLaplace (Ioi 0) z := by
  have hz : z = Complex.I*(z.im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hx]
  have hi := profileLaplace_integrable (s := univ) MeasurableSet.univ (z := z) (by simp [hx])
  have hIntegral : (∫ t : ℝ, halfLineDensity t * Complex.exp ((t:ℂ)*z)) =
      Complex.exp (halfLineLogFactor Complex.I) * (Real.exp (-z.im):ℂ) := by
    convert halfLine_matching_integral hy using 1
    congr 1
    funext t
    rw [halfLineDensity, mul_assoc]
    congr 3
    nth_rewrite 1 [hz]
    ring
  have hSplit : profileLaplace (Iio 0) z + profileLaplace (Ioi 0) z =
      ∫ t : ℝ, halfLineDensity t * Complex.exp ((t:ℂ)*z) := by
    have HD : Disjoint (Iio (0:ℝ)) (Ici 0) := Iio_disjoint_Ici le_rfl
    have hf : Integrable (fun t => halfLineDensity t * Complex.exp ((t:ℂ)*z)) := by
      simpa only [integrableOn_univ] using hi
    have H := setIntegral_union HD measurableSet_Ici hf.integrableOn hf.integrableOn
    rwa [Iio_union_Ici, setIntegral_univ, integral_Ici_eq_integral_Ioi, eq_comm] at H
  have hsI : (profileScale:ℂ)*Complex.exp (halfLineLogFactor Complex.I) =
      Complex.exp (Complex.I*(Real.pi/8:ℝ)) := by
    rw [profileScale, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, halfLineLogFactor_I_im]
  have hs : phaseWave z = (profileScale:ℂ)*
      (profileLaplace (Iio 0) z + profileLaplace (Ioi 0) z) := by
    rw [hSplit, hIntegral, ← mul_assoc, hsI, Complex.ofReal_exp, ← Complex.exp_add]
    unfold phaseWave
    congr 1
    nth_rewrite 1 [hz]
    rw [Complex.ofReal_neg]
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  rw [hs, mul_add, add_sub_cancel_left]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

theorem halfLineProfile_continuousOn : ContinuousOn halfLineProfile {z | 0 ≤ z.im} := by
  apply ContinuousOn.if
  · intro z hz
    have hf := hz.2
    have hl : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    rw [frontier, hl.closure_eq] at hf
    have hx : 0 ≤ z.re := hf.1
    have hh : ¬ 0 < z.re := by
      intro hp
      exact hf.2 (mem_interior_iff_mem_nhds.mpr
        (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp)
          (fun w hw => show 0 ≤ w.re from le_of_lt hw)))
    exact profile_matched (le_antisymm (le_of_not_gt hh) hx) hz.1
  · refine (show Continuous phaseWave by unfold phaseWave; fun_prop).continuousOn.sub
      (continuousOn_const.mul ((profileLaplace_continuousOn measurableSet_Iio
        (S := {z : ℂ | 0 ≤ z.re}) (fun z hz t ht => mul_nonpos_of_nonpos_of_nonneg
          (le_of_lt ht) hz)).mono ?_))
    intro z hz
    have HH : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    exact (HH.closure_subset_iff.mpr Subset.rfl) hz.2
  · refine continuousOn_const.mul ((profileLaplace_continuousOn measurableSet_Ioi
      (S := {z : ℂ | z.re ≤ 0}) (fun z hz t ht =>
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hz)).mono ?_)
    exact fun z hz => closure_minimal (fun w hw => le_of_not_ge hw)
      (isClosed_le Complex.continuous_re continuous_const) hz.2

private theorem profile_positive_eq {z : ℂ} (hz : 0 < z.re) :
    halfLineProfile =ᶠ[𝓝 z] (fun w => phaseWave w - (profileScale:ℂ)*profileLaplace (Iio 0) w) := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
  exact if_pos (le_of_lt hw)

private theorem profile_negative_eq {z : ℂ} (hz : z.re < 0) :
    halfLineProfile =ᶠ[𝓝 z] (fun w => (profileScale:ℂ)*profileLaplace (Ioi 0) w) := by
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
  exact if_neg (not_le_of_gt hw)

private theorem phaseWave_derivative (z : ℂ) :
    HasDerivAt phaseWave (Complex.I*phaseWave z) z := by
  have H : HasDerivAt phaseWave (phaseWave z*(Complex.I*1)) z :=
    (((hasDerivAt_id' z).add_const ((Real.pi/8:ℝ):ℂ)).const_mul Complex.I).cexp
  simpa only [mul_one, mul_comm (phaseWave z)] using H

private theorem profile_positive_derivative {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt halfLineProfile (Complex.I*phaseWave z -
      (profileScale:ℂ)*(∫ t in Iio (0:ℝ), halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*z)))) z :=
  ((phaseWave_derivative z).sub ((profileLaplace_neg_derivative hz).2.const_mul _)).congr_of_eventuallyEq
    (profile_positive_eq hz)

theorem halfLineProfile_holomorphic :
    DifferentiableOn ℂ halfLineProfile {z | 0 < z.im} := by
  refine Removability.differentiableOn_of_continuousOn_of_differentiableOn_diff_re_eq
    (c := 0) (isOpen_lt continuous_const Complex.continuous_im)
    (halfLineProfile_continuousOn.mono (fun z hz => show 0 ≤ z.im from le_of_lt hz)) ?_
  intro z hz
  have hx : z.re ≠ 0 := hz.2
  rcases lt_or_gt_of_ne hx with h|h
  · have H := (profileLaplace_pos_derivative h).const_mul ((profileScale:ℝ):ℂ)
    exact (H.congr_of_eventuallyEq (profile_negative_eq h)).differentiableAt.differentiableWithinAt
  · exact (profile_positive_derivative h).differentiableAt.differentiableWithinAt

theorem halfLineProfile_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 ≤ z.im → ‖halfLineProfile z‖ ≤ B := by
  let M := ∫ t : ℝ, ‖halfLineDensity t‖
  let c := profileScale
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hc : 0 ≤ c := le_of_lt (Real.exp_pos _)
  refine ⟨1+c*M, by positivity, fun z hz => ?_⟩
  have hw : ‖phaseWave z‖ ≤ 1 := by
    rw [phaseWave, Complex.norm_exp, Real.exp_le_one_iff]
    simp [Complex.mul_re, hz]
  rw [halfLineProfile]
  split_ifs with h
  · refine (norm_sub_le _ _).trans (add_le_add hw ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (profileLaplace_norm_le measurableSet_Iio
      (fun t ht => mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) h)) hc
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    have hh := mul_le_mul_of_nonneg_left (profileLaplace_norm_le measurableSet_Ioi
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (le_of_not_ge h))) hc
    exact hh.trans (le_add_of_nonneg_left zero_le_one)

private theorem density_real_im {t : ℝ} (ht : 0 ≤ t) :
    (halfLineDensity t).im = 0 := by
  have h : (halfLineLogFactor (t:ℂ)).im = 0 := by
    rw [halfLineLogFactor_real_im, max_eq_left (neg_nonpos.mpr ht), Real.arctan_zero]
  simp only [halfLineDensity, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_im,
    h, Real.sin_zero, zero_mul, mul_zero, add_zero]

theorem halfLineProfile_dirichlet {x : ℝ} (hx : x ≤ 0) :
    (halfLineProfile (x:ℂ)).im = 0 := by
  have hh : halfLineProfile (x:ℂ) = (profileScale:ℂ)*profileLaplace (Ioi 0) (x:ℂ) := by
    by_cases h : x < 0
    · exact if_neg (not_le_of_gt h)
    · have h₀ : x = 0 := le_antisymm hx (le_of_not_gt h)
      simpa only [halfLineProfile, Complex.ofReal_re, h₀, Complex.ofReal_zero, Complex.zero_re, le_refl, if_true] using
        (profile_matched (z := (0:ℂ)) (by simp) (by simp))
  rw [hh, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, profileLaplace]
  have hi := _root_.integral_im (profileLaplace_integrable (z := (x:ℂ)) measurableSet_Ioi
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hx))
  change (∫ t in Ioi (0 : ℝ), (halfLineDensity t * Complex.exp ((t:ℂ)*(x:ℂ))).im) =
    (∫ t in Ioi (0 : ℝ), halfLineDensity t * Complex.exp ((t:ℂ)*(x:ℂ))).im at hi
  rw [← hi]
  have he : EqOn (fun t => (halfLineDensity t * Complex.exp ((t:ℂ)*(x:ℂ))).im) (fun _ => 0) (Ioi 0) := by
    intro t ht
    have ht₀ : 0 ≤ t := le_of_lt ht
    simp [Complex.mul_im, Complex.exp_im, density_real_im ht₀]
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_zero, mul_zero]

private theorem density_robin {t : ℝ} (ht : t < 0) :
    (halfLineDensity t).im + t*(halfLineDensity t).re = 0 := by
  have H := halfLineLogFactor_real_im t
  rw [max_eq_right (neg_nonneg.mpr ht.le)] at H
  simp only [halfLineDensity, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.exp_im, Complex.exp_re, H, zero_mul, sub_zero, add_zero, Real.sin_arctan,
    Real.cos_arctan]
  ring

/-- At each positive real point the profile extends analytically across the
boundary and obeys the Robin condition for its imaginary part. -/
theorem halfLineProfile_robin {x : ℝ} (hx : 0 < x) :
    (Complex.I*deriv halfLineProfile (x:ℂ)+halfLineProfile (x:ℂ)).im = 0 := by
  let z := (x:ℂ)
  have hx' : 0 < z.re := hx
  let f := fun t => halfLineDensity t * Complex.exp ((t:ℂ)*z)
  let g := fun t => halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*z))
  let s := Iio (0:ℝ)
  have hg : IntegrableOn g s := (profileLaplace_neg_derivative hx').1
  have hf : IntegrableOn f s := profileLaplace_integrable measurableSet_Iio
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) hx.le)
  have hder := (profile_positive_derivative hx').deriv
  change (Complex.I * deriv halfLineProfile z + halfLineProfile z).im = 0
  rw [hder, show halfLineProfile z = phaseWave z - (profileScale:ℂ)*profileLaplace s z from if_pos hx'.le]
  change (Complex.I*(Complex.I*phaseWave z-(profileScale:ℂ)*(∫ t in s, g t)) +
    (phaseWave z-(profileScale:ℂ)*(∫ t in s, f t))).im = 0
  have hE : Complex.I*(Complex.I*phaseWave z-(profileScale:ℂ)*(∫ t in s, g t)) +
      (phaseWave z-(profileScale:ℂ)*(∫ t in s, f t)) =
      -(profileScale:ℂ)*(Complex.I*(∫ t in s, g t)+(∫ t in s, f t)) := by
    ring_nf
    simp [Complex.I_sq]
  have hi : (∫ t in s, (Complex.I*g t+f t).im) =
      (∫ t in s, Complex.I*g t+f t).im := _root_.integral_im ((hg.const_mul _).add hf)
  rw [hE, ← integral_const_mul, ← integral_add (hg.const_mul _) hf, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, add_zero, ← hi]
  have hzero : EqOn (fun t => (Complex.I*g t+f t).im) (fun _ => 0) s := by
    intro t ht
    have ht' : t < 0 := ht
    change (Complex.I * (halfLineDensity t * ((t:ℂ)*Complex.exp ((t:ℂ)*z))) +
      halfLineDensity t * Complex.exp ((t:ℂ)*z)).im = 0
    simp only [z, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.add_im,
      zero_mul, mul_zero, sub_zero, zero_add, one_mul]
    linear_combination Real.exp (t*x) * density_robin ht'
  rw [setIntegral_congr_fun measurableSet_Iio hzero, integral_zero, mul_zero]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

/-- The extension is the Poisson extension of its real-axis trace. The
integration variable is translated and scaled so the kernel has unit scale. -/
theorem halfLineProfile_poisson (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, ((1/(Real.pi*(1+t^2)) : ℝ):ℂ) * halfLineProfile ((x+y*t:ℝ):ℂ)) =
    halfLineProfile ((x:ℂ)+(y:ℂ)*Complex.I) := by
  let a := fun z : ℂ => (x:ℂ)+(y:ℂ)*z
  let H := fun z : ℂ => halfLineProfile (a z)
  have hc : Continuous a := by unfold a; fun_prop
  have ha (z : ℂ) : (a z).im = y*z.im := by simp [a, Complex.mul_im]
  have hg (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ H z := by
    have H₀ : a z ∈ {w : ℂ | 0 < w.im} := by change 0 < (a z).im; rw [ha]; positivity
    have h := (halfLineProfile_holomorphic (a z) H₀).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds H₀)
    exact h.comp z (by unfold a; fun_prop)
  have hband : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), r ∈ Ico 0 1 := by
    have h := (nhdsWithin_le_nhds (s := Iio (1:ℝ))) (Ici_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [h, self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)] with r h₀ h₁
    exact ⟨h₀,h₁⟩
  have hm (t : ℝ) : Tendsto (fun r : ℝ => H (radialLift r t)) (𝓝[<] (1:ℝ)) (𝓝 (H (t:ℂ))) := by
    have H₁ : a (t:ℂ) ∈ {w : ℂ | 0 ≤ w.im} := by
      change 0 ≤ (a (t:ℂ)).im
      simp [ha]
    apply (halfLineProfile_continuousOn (a (t:ℂ)) H₁).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨(hc.tendsto _).comp (radialLift_limit t), ?_⟩
    filter_upwards [hband] with r hr
    rw [ha]
    exact mul_nonneg hy.le (radialLift_cone hr t).1.le
  obtain ⟨B,hB,hbound⟩ := halfLineProfile_bounded
  have hInt : Integrable (fun t : ℝ => (B/Real.pi)*(1+t^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hb : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), ∀ᵐ t : ℝ ∂volume,
      ‖((1/(Real.pi*(1+t^2)) : ℝ):ℂ) * H (radialLift r t)‖ ≤ (B/Real.pi)*(1+t^2)⁻¹ := by
    filter_upwards [hband] with r hr
    filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hh := hbound (a (radialLift r t)) (by rw [ha]; exact mul_nonneg hy.le (radialLift_cone hr t).1.le)
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by rw [one_div, mul_inv, div_eq_mul_inv]; ring)
  have h := cauchy_boundary_mean hg (Eventually.of_forall hm) _ hInt hb
  simpa only [H, a, Complex.ofReal_add, Complex.ofReal_mul] using h

/-- Signed derivative of the Poisson extension at height zero. -/
theorem halfLineProfile_normal_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (halfLineProfile ((x:ℂ)+(y:ℂ)*Complex.I)).im)
      (-((halfLineProfile (x:ℂ)).im)) 0 := by
  let a := fun y : ℝ => (x:ℂ)+(y:ℂ)*Complex.I
  have ha : HasDerivAt a Complex.I 0 := by
    have H := (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const Complex.I
    simpa [a] using H.const_add (x:ℂ)
  have h₀ : a 0 = (x:ℂ) := by simp [a]
  have hd : HasDerivAt halfLineProfile (deriv halfLineProfile (x:ℂ)) (a 0) := by
    rw [h₀]
    exact (profile_positive_derivative (show 0 < (x:ℂ).re from hx)).differentiableAt.hasDerivAt
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hd.comp 0 ha)
  have hR := halfLineProfile_robin hx
  rw [Complex.add_im] at hR
  change HasDerivAt (fun y : ℝ => (halfLineProfile ((x:ℂ)+(y:ℂ)*Complex.I)).im)
    ((deriv halfLineProfile (x:ℂ)*Complex.I).im) 0 at h
  have He : (deriv halfLineProfile (x:ℂ)*Complex.I).im = -((halfLineProfile (x:ℂ)).im) := by
    rw [mul_comm]; linarith
  exact He ▸ h

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

/-- The boundary trace used for a left-endpoint interval quasimode. -/
noncomputable def halfLineTrace (x : ℝ) : ℝ :=
  (halfLineProfile (x:ℂ)).im

theorem halfLineTrace_continuous : Continuous halfLineTrace := by
  apply continuousOn_univ.mp
  exact Complex.continuous_im.comp_continuousOn (halfLineProfile_continuousOn.comp
    Complex.continuous_ofReal.continuousOn (fun x _ => by simp))

private theorem density_im_nonneg_le {t : ℝ} (ht : t < 0) :
    0 ≤ (halfLineDensity t).im ∧ (halfLineDensity t).im ≤ (2/Real.pi)*(-t) := by
  have H := halfLineLogFactor_real_im t
  rw [max_eq_right (neg_nonneg.mpr ht.le)] at H
  have hs : 1 ≤ Real.sqrt (1 + t^2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+t^2 from
      le_add_of_nonneg_right (sq_nonneg t))
  have hn := exp_halfLineLogFactor_real_bound t
  rw [Complex.norm_exp, abs_of_neg ht] at hn
  have hq : Real.sqrt (1-t) ≤ 2*(1+t^2) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by linarith : 0 ≤ 1-t)]
    nlinarith [sq_nonneg (t+1), sq_nonneg t, sq_nonneg (t^2)]
  have he : (halfLineDensity t).im =
      (Real.exp (halfLineLogFactor (t:ℂ)).re / (Real.pi*(1+t^2))) *
        ((-t)/Real.sqrt (1+t^2)) := by
    simp only [halfLineDensity, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.exp_im,
      H, Real.sin_arctan, zero_mul, add_zero, div_eq_mul_inv]
    ring
  have hr : Real.exp (halfLineLogFactor (t:ℂ)).re / (Real.pi*(1+t^2)) ≤ 2/Real.pi := by
    calc
      _ ≤ (2*(1+t^2))/(Real.pi*(1+t^2)) :=
        div_le_div_of_nonneg_right (hn.trans hq) (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero, show 1+t^2 ≠ 0 by positivity]
  rw [he]
  have h' : 0 ≤ -t := neg_nonneg.mpr ht.le
  refine ⟨by positivity, ?_⟩
  exact mul_le_mul hr (div_le_self h' hs) (by positivity) (by positivity)

/-- A positive, inverse-square bound for the tail of the half-line
correction. This does not estimate the error of gluing on the interval. -/
theorem halfLineTrace_tail {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.sin (x+Real.pi/8)-halfLineTrace x ∧
    Real.sin (x+Real.pi/8)-halfLineTrace x ≤ (2*profileScale/Real.pi)/(x^2) := by
  let f := fun t => halfLineDensity t * Complex.exp ((t:ℂ)*(x:ℂ))
  let h := fun t : ℝ => (-t)*Real.exp (t*x)
  have hc : 0 ≤ profileScale := (Real.exp_pos _).le
  have hg : IntegrableOn f (Iio (0:ℝ)) :=
    profileLaplace_integrable measurableSet_Iio (fun t ht =>
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) hx.le)
  have hi := _root_.integral_im hg
  change (∫ t in Iio (0 : ℝ), (f t).im) = (∫ t in Iio (0 : ℝ), f t).im at hi
  have hw : (phaseWave (x:ℂ)).im = Real.sin (x+Real.pi/8) := by
    simp [phaseWave, Complex.mul_re, Complex.mul_im, Complex.exp_im]
  have hID : Real.sin (x+Real.pi/8)-halfLineTrace x =
      profileScale*(∫ t in Iio (0 : ℝ), (f t).im) := by
    unfold halfLineTrace halfLineProfile
    rw [if_pos (show 0 ≤ (x:ℂ).re from hx.le), Complex.sub_im, hw, sub_sub_cancel,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change profileScale*(∫ t in Iio (0:ℝ), f t).im = _
    rw [← hi]
  have hf (t : ℝ) : (f t).im = (halfLineDensity t).im * Real.exp (t*x) := by
    simp only [f, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_add]
  have hLaplace := laplace_inverse_sq hx
  have hI : IntegrableOn h (Iio 0) := by
    have H := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (g := (Iio (0:ℝ)).indicator h) (Homeomorph.neg ℝ).measurableEmbedding
    apply (integrable_indicator_iff measurableSet_Iio).mp
    apply H.mp
    have hEq : (Iio (0:ℝ)).indicator h ∘ (fun t : ℝ => -t) =
        (Ioi (0:ℝ)).indicator (fun t => t * Real.exp (-x*t)) := by
      funext t
      by_cases ht : 0 < t
      · simp [ht, h, mul_comm t x]
      · simp [ht]
    rw [hEq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr hLaplace.1
  have hE : (∫ t in Iio (0 : ℝ), h t) = (x^2)⁻¹ := by
    have HE := integral_comp_neg_Ioi (0:ℝ) h
    rw [neg_zero, integral_Iic_eq_integral_Iio] at HE
    rw [← HE]
    convert hLaplace.2 using 1
    congr 1
    funext t
    simp [h, mul_comm t x]
  have hf_int : IntegrableOn (fun t => (f t).im) (Iio (0:ℝ)) :=
    Complex.imCLM.integrable_comp hg
  have hb : ∫ t in Iio (0 : ℝ), (f t).im ≤ (2/Real.pi)*(x^2)⁻¹ := by
    rw [← hE, ← integral_const_mul]
    refine integral_mono_ae hf_int (hI.const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iio : MeasurableSet (Iio (0:ℝ)))] with t ht
    rw [hf]
    exact (mul_le_mul_of_nonneg_right (density_im_nonneg_le ht).2 (Real.exp_pos _).le).trans_eq (by unfold h; ring)
  rw [hID]
  constructor
  · apply mul_nonneg hc
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iio : MeasurableSet (Iio (0:ℝ)))] with t ht
    rw [hf]
    exact mul_nonneg (density_im_nonneg_le ht).1 (Real.exp_pos _).le
  · exact (mul_le_mul_of_nonneg_left hb hc).trans_eq (by ring)

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

private noncomputable def symNumerator (x t : ℝ) : ℝ :=
  2*halfLineTrace x-halfLineTrace (x+t)-halfLineTrace (x-t)

private noncomputable def regularSymKernel (x y t : ℝ) : ℝ :=
  symNumerator x t / (y^2+t^2)

private theorem bounded_trace : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |halfLineTrace x| ≤ B := by
  obtain ⟨B,hB,h⟩ := halfLineProfile_bounded
  exact ⟨B,hB,fun x => (Complex.abs_im_le_norm _).trans (h (x:ℂ) (by simp))⟩

private theorem poissonTraceChange (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (halfLineProfile ((x:ℂ)+(y:ℂ)*Complex.I)).im =
      Real.pi⁻¹*y*(∫ t : ℝ, halfLineTrace (x+t)/(y^2+t^2)) := by
  obtain ⟨B,hB,hbound⟩ := halfLineProfile_bounded
  let k := fun t : ℝ => (1/(Real.pi*(1+t^2)) : ℝ)
  let f := fun t : ℝ => (k t:ℂ) * halfLineProfile ((x+y*t:ℝ):ℂ)
  have hk : Integrable k := by
    simpa only [k, one_div, mul_inv] using (integrable_inv_one_add_sq.const_mul Real.pi⁻¹)
  have hf : Integrable f := by
    refine (hk.const_mul B).mono' ?_ (Eventually.of_forall fun t => ?_)
    · have hcont : Continuous fun t : ℝ => halfLineProfile ((x+y*t:ℝ):ℂ) :=
        continuousOn_univ.mp (halfLineProfile_continuousOn.comp (by fun_prop) (by simp))
      exact (show Continuous f from (show Continuous fun t : ℝ => (k t:ℂ) by
        unfold k; exact Complex.continuous_ofReal.comp
          (continuous_const.div (by fun_prop) (fun _ => by positivity))).mul hcont).aestronglyMeasurable
    · change ‖(k t:ℂ) * halfLineProfile ((x+y*t:ℝ):ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold k; positivity),
        mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbound _ (by simp)) (by unfold k; positivity)
  have H := congrArg Complex.im (halfLineProfile_poisson x hy)
  have hi := _root_.integral_im hf
  change (∫ t : ℝ, (f t).im) = (∫ t : ℝ, f t).im at hi
  change (∫ t : ℝ, f t).im = _ at H
  rw [← hi] at H
  rw [← H]
  let g := fun t : ℝ => halfLineTrace (x+t)/(y^2+t^2)
  have H₂ := Measure.integral_comp_mul_left g y
  have he (t : ℝ) : (f t).im = Real.pi⁻¹*y^2*g (y*t) := by
    have hy' : y ≠ 0 := hy.ne'
    have hπ := Real.pi_ne_zero
    have h₀ : 1+t^2 ≠ 0 := by positivity
    have h₁ : y^2+(y*t)^2 ≠ 0 := by positivity
    simp only [f, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, k, g, halfLineTrace]
    field_simp
  simp_rw [he, integral_const_mul, H₂, abs_of_pos (inv_pos.mpr hy), smul_eq_mul]
  change Real.pi⁻¹*y^2*(y⁻¹*(∫ t, g t)) = Real.pi⁻¹*y*(∫ t, g t)
  field_simp

private theorem integrable_unscaled_kernel {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => (y^2+t^2)⁻¹) volume := by
  let k := fun t : ℝ => (y^2+t^2)⁻¹
  have H := (integrable_inv_one_add_sq.const_mul ((y^2)⁻¹))
  have HE : (fun t : ℝ => (y^2)⁻¹ * (1+t^2)⁻¹) = fun t => k (y*t) := by
    funext t
    unfold k
    rw [← mul_inv]
    congr 1
    ring
  rw [HE] at H
  exact (integrable_comp_mul_left_iff k hy.ne').mp H

private theorem integral_unscaled_kernel {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, (y^2+t^2)⁻¹) = Real.pi/y := by
  let k := fun t : ℝ => (y^2+t^2)⁻¹
  have H := Measure.integral_comp_mul_left k y
  have HE : (fun t : ℝ => k (y*t)) = (fun t : ℝ => (y^2)⁻¹ * (1+t^2)⁻¹) := by
    funext t
    unfold k
    rw [← mul_inv]
    congr 1
    ring
  rw [HE, integral_const_mul, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr hy),
    smul_eq_mul] at H
  change (∫ t : ℝ, k t) = _
  apply (mul_left_cancel₀ (inv_ne_zero hy.ne'))
  rw [← H]
  field_simp

private theorem poissonTraceSlope (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ((halfLineProfile ((x:ℂ)+(y:ℂ)*Complex.I)).im-halfLineTrace x)/y =
      -((2*Real.pi)⁻¹ * (∫ t : ℝ, regularSymKernel x y t)) := by
  let kg := fun t : ℝ => (y^2+t^2)⁻¹
  have hK := integrable_unscaled_kernel hy
  obtain ⟨B,hB,hbound⟩ := bounded_trace
  have hTrace := halfLineTrace_continuous.measurable
  have hF (a : ℝ) : Integrable (fun t : ℝ => halfLineTrace (x+a*t)*kg t) := by
    refine (hK.const_mul B).mono' (by dsimp [kg]; fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ kg t by unfold kg; positivity)]
    exact mul_le_mul_of_nonneg_right (hbound _) (by unfold kg; positivity)
  have hneg : (∫ t : ℝ, halfLineTrace (x-t)*kg t) = ∫ t : ℝ, halfLineTrace (x+t)*kg t := by
    have H := Measure.integral_comp_mul_left (fun t => halfLineTrace (x+t)*kg t) (-1)
    simpa [kg, sub_eq_add_neg] using H
  have he : (∫ t : ℝ, regularSymKernel x y t) =
      2*halfLineTrace x*(Real.pi/y) - 2*(∫ t : ℝ, halfLineTrace (x+t)*kg t) := by
    let F₀ := fun t => 2*halfLineTrace x*kg t
    let F₁ := fun t => halfLineTrace (x+t)*kg t
    let F₂ := fun t => halfLineTrace (x-t)*kg t
    have h₀ : Integrable F₀ := hK.const_mul _
    have h₁' : Integrable F₁ := by simpa [F₁] using hF 1
    have h₂' : Integrable F₂ := by simpa [F₂, sub_eq_add_neg] using hF (-1)
    have H : regularSymKernel x y = fun t => (2*halfLineTrace x*kg t -
        halfLineTrace (x+t)*kg t)-halfLineTrace (x-t)*kg t := by
      funext t
      simp only [regularSymKernel, symNumerator, kg, div_eq_mul_inv, sub_mul]
    rw [H]
    change (∫ t : ℝ, (F₀-F₁) t - F₂ t) = _
    rw [integral_sub (h₀.sub h₁') h₂']
    have h₀₁ : ∫ t : ℝ, (F₀-F₁) t = (∫ t, F₀ t) - (∫ t, F₁ t) := integral_sub h₀ h₁'
    rw [h₀₁]
    dsimp only [F₀, F₁, F₂]
    rw [integral_const_mul, hneg, show (∫ t : ℝ, kg t) = Real.pi/y from integral_unscaled_kernel hy]
    ring
  rw [poissonTraceChange x hy, he]
  change (Real.pi⁻¹*y*(∫ t : ℝ, halfLineTrace (x+t)*kg t)-halfLineTrace x)/y = _
  field_simp [Real.pi_ne_zero, hy.ne']
  ring

/-- The Cauchy principal value equation for the half-line profile, in
symmetric form. The only assumption here is integrability of the symmetric
second difference divided by the square of the offset. -/
theorem halfLineTrace_symmetric_equation {x : ℝ} (hx : 0 < x)
    (hi : Integrable (regularSymKernel x 0)) :
    (2*Real.pi)⁻¹ * (∫ t : ℝ, regularSymKernel x 0 t) = halfLineTrace x := by
  have hnear : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) :=
    nhdsWithin_mono _ (by intro t ht; exact ne_of_gt ht)
  let H := fun y : ℝ => (halfLineProfile ((x:ℂ)+(y:ℂ)*Complex.I)).im
  have H₀ : H 0 = halfLineTrace x := by simp [H, halfLineTrace]
  have hH := (halfLineProfile_normal_derivative hx).tendsto_slope_zero.mono_left hnear
  change Tendsto (fun y : ℝ => y⁻¹*(H (0+y)-H 0)) (𝓝[>] (0:ℝ))
    (𝓝 (-halfLineTrace x)) at hH
  have hDer : Tendsto (fun y : ℝ => (H y-halfLineTrace x)/y) (𝓝[>] (0:ℝ))
    (𝓝 (-halfLineTrace x)) := by
    simpa only [H₀, zero_add, div_eq_mul_inv, mul_comm] using hH
  have hI : Tendsto (fun y : ℝ => ∫ t : ℝ, regularSymKernel x y t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t : ℝ, regularSymKernel x 0 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖regularSymKernel x 0 t‖)
      (Eventually.of_forall fun _ => ?_) (Eventually.of_forall fun y => Eventually.of_forall fun t => ?_)
      hi.norm ?_
    · apply Measurable.aestronglyMeasurable
      have hTrace := halfLineTrace_continuous.measurable
      unfold regularSymKernel symNumerator
      fun_prop
    · by_cases ht : t = 0
      · simp [ht, regularSymKernel, symNumerator, two_mul]
      · simp only [Real.norm_eq_abs, regularSymKernel, abs_div, abs_of_nonneg (by positivity : 0 ≤ y^2+t^2),
          zero_pow (by norm_num : 2 ≠ 0), zero_add, abs_of_nonneg (sq_nonneg t)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero ht)
          (le_add_of_nonneg_left (sq_nonneg y))
    · have hAE : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hAE] with t ht
      have HC : ContinuousAt (fun y : ℝ => regularSymKernel x y t) 0 :=
        continuousAt_const.div (by fun_prop) (by simpa using pow_ne_zero 2 ht)
      exact HC.continuousWithinAt
  have ht := (tendsto_const_nhds (x := (2*Real.pi)⁻¹).mul hI).neg
  have hEq : (fun y : ℝ => -((2*Real.pi)⁻¹*(∫ t : ℝ, regularSymKernel x y t))) =ᶠ[𝓝[>] (0:ℝ)]
      (fun y : ℝ => (H y-halfLineTrace x)/y) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
    exact (poissonTraceSlope x hy).symm
  exact neg_injective (tendsto_nhds_unique (ht.congr' hEq) hDer)

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

noncomputable def symmetricKernel (h : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (2*h x-h (x+t)-h (x-t))/t^2

/-- The first derivatives cancel when the two opposite displacements are added. -/
private theorem symmetric_short_bound {h : ℝ → ℝ} (hc : ContDiffOn ℝ 2 h (Ioi 0))
    {a b δ : ℝ} (_hδ : 0 < δ) (hleft : 0 < a-δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ∀ t ∈ Ioo (0:ℝ) δ,
      |symmetricKernel h x t| ≤ C := by
  have hi : IsOpen (Ioi (0:ℝ)) := isOpen_Ioi
  have hin : Icc (a-δ) (b+δ) ⊆ Ioi 0 := fun _ hx ↦ hleft.trans_le hx.1
  have hD : ContDiffOn ℝ 1 (deriv h) (Ioi 0) := hc.deriv_of_isOpen hi (by norm_num)
  have hDD : ContinuousOn (deriv (deriv h)) (Ioi 0) :=
    hD.continuousOn_deriv_of_isOpen hi (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDD.mono hin)
  let L : ℝ := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  have hLc (x : ℝ) (hx : x ∈ Icc (a-δ) (b+δ)) : ‖deriv (deriv h) x‖ ≤ L :=
    (hM x hx).trans (le_max_left _ _)
  have hh (x : ℝ) (hx : x ∈ Ioi 0) : DifferentiableAt ℝ h x :=
    ((hc.contDiffAt (hi.mem_nhds hx)).differentiableAt (by norm_num))
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : DifferentiableAt ℝ (deriv h) x :=
    ((hD.contDiffAt (hi.mem_nhds hx)).differentiableAt (by norm_num))
  refine ⟨2*L, by positivity, ?_⟩
  intro x hx t ht
  have hw : Icc (x-t) (x+t) ⊆ Icc (a-δ) (b+δ) := by
    intro y hy
    exact ⟨by linarith [hx.1,hy.1,ht.2],by linarith [hx.2,hy.2,ht.2]⟩
  have hxw : x ∈ Icc (x-t) (x+t) := ⟨by linarith [ht.1],by linarith [ht.1]⟩
  let g := fun y : ℝ ↦ h y - (y-x) * deriv h x
  have hG (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : HasDerivAt g (deriv h y - deriv h x) y := by
    change HasDerivAt (h - fun z : ℝ ↦ (z-x)*deriv h x) _ _
    simpa using (hh y (hin (hw hy))).hasDerivAt.sub
      (((hasDerivAt_id y).sub_const x).mul_const (deriv h x))
  have hGbound (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : ‖deriv g y‖ ≤ L*t := by
    rw [(hG y hy).deriv]
    have hdif := (convex_Icc (a-δ) (b+δ)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ hd z (hin hz)) hLc (hw hxw) (hw hy)
    calc
      ‖deriv h y - deriv h x‖ ≤ L * ‖y-x‖ := hdif
      _ ≤ L*t := by
        rw [Real.norm_eq_abs]
        gcongr
        exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hr (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : |g y - g x| ≤ L*t*|y-x| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (x-t) (x+t)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hG z hz).differentiableAt) hGbound hxw hy
  have hab : x-t ≤ x+t := by linarith [ht.1]
  have hp := hr (x+t) (right_mem_Icc.mpr hab)
  have hm := hr (x-t) (left_mem_Icc.mpr hab)
  rw [show x+t-x=t by ring, abs_of_pos ht.1] at hp
  rw [show x-t-x= -t by ring, abs_neg, abs_of_pos ht.1] at hm
  rw [symmetricKernel, abs_div, abs_of_nonneg (sq_nonneg t),
      div_le_iff₀ (sq_pos_of_pos ht.1)]
  calc
    |2*h x - h (x+t) - h (x-t)| = |(g x-g (x+t))+(g x-g (x-t))| := by
      congr 1
      dsimp [g]
      ring
    _ ≤ |g (x+t)-g x|+|g (x-t)-g x| := by
      simpa only [abs_sub_comm (g x) (g (x+t)), abs_sub_comm (g x) (g (x-t))]
        using abs_add_le (g x-g (x+t)) (g x-g (x-t))
    _ ≤ 2*L*t^2 := by nlinarith only [hp,hm]

theorem halfLineTrace_smooth :
    ContDiffOn ℝ 2 halfLineTrace (Ioi 0) := by
  have H : DifferentiableOn ℂ halfLineProfile {z : ℂ | 0 < z.re} := fun _ hz =>
    (profile_positive_derivative hz).differentiableAt.differentiableWithinAt
  have HA := (Complex.analyticOnNhd_iff_differentiableOn
    (isOpen_lt continuous_const Complex.continuous_re)).mpr H
  have HD := HA.contDiffOn_of_completeSpace (n := (2:WithTop ℕ∞))
  have HR := HD.restrict_scalars ℝ
  exact Complex.imCLM.contDiff.comp_contDiffOn (HR.comp
    Complex.ofRealCLM.contDiff.contDiffOn (fun x hx => show 0 < (x:ℂ).re from hx))

private theorem symmetricKernel_even (h : ℝ → ℝ) (x t : ℝ) :
    symmetricKernel h x (-t) = symmetricKernel h x t := by
  unfold symmetricKernel
  rw [← sub_eq_add_neg, sub_neg_eq_add, neg_sq]
  ring

theorem halfLineTrace_symmetric_integrable {x : ℝ} (hx : 0 < x) :
    Integrable (regularSymKernel x 0) := by
  let δ := x/2
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hshort⟩ := symmetric_short_bound (a := x) (b := x) (δ := δ)
    halfLineTrace_smooth hd (by dsimp [δ]; linarith)
  obtain ⟨B,hB,hbounded⟩ := bounded_trace
  let A := fun t : ℝ => (1+((δ/2)^2)⁻¹)*(1+t^2)⁻¹
  let F₀ := (Icc (-δ/2) (δ/2)).indicator (fun _ : ℝ => C)
  let F₁ := fun t : ℝ => (4*B)*A t
  have hA : Integrable A := integrable_inv_one_add_sq.const_mul _
  have h₀ : Integrable F₀ :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C := C) measure_Icc_lt_top.ne)
  have h₁ : Integrable F₁ := hA.const_mul _
  have hTrace := halfLineTrace_continuous.measurable
  refine (h₀.add h₁).mono' (by apply Measurable.aestronglyMeasurable; unfold regularSymKernel symNumerator; fun_prop)
    (Eventually.of_forall fun t => ?_)
  have hF : 0 ≤ F₁ t := by unfold F₁ A; positivity
  change ‖regularSymKernel x 0 t‖ ≤ F₀ t+F₁ t
  have hK : regularSymKernel x 0 t = symmetricKernel halfLineTrace x t := by
    simp [regularSymKernel, symNumerator, symmetricKernel]
  rw [Real.norm_eq_abs, hK]
  by_cases ht : |t| ≤ δ/2
  · have hJ : t ∈ Icc (-δ/2) (δ/2) := by simpa only [neg_div, mem_Icc] using abs_le.mp ht
    rw [show F₀ t = C from indicator_of_mem hJ _]
    refine le_trans ?_ (le_add_of_nonneg_right hF)
    by_cases h0 : t = 0
    · simp [h0, symmetricKernel, hC]
    have hpos : 0 < |t| := abs_pos.mpr h0
    have hle : |t| < δ := by linarith
    have H := hshort x ⟨le_rfl,le_rfl⟩ |t| ⟨hpos,hle⟩
    rcases lt_or_gt_of_ne h0 with h|h
    · simpa only [abs_of_neg h, symmetricKernel_even] using H
    · simpa only [abs_of_pos h] using H
  · have hpos : δ/2 < |t| := lt_of_not_ge ht
    have hJ : t ∉ Icc (-δ/2) (δ/2) := by
      intro h; exact ht (abs_le.mpr (by simpa only [neg_div, mem_Icc] using h))
    rw [show F₀ t = 0 from indicator_of_notMem hJ _, zero_add]
    have hsq : 0 < t^2 := by
      rw [← sq_abs]
      exact sq_pos_of_pos ((by positivity : 0 < δ/2).trans hpos)
    have hdsq : 0 < (δ/2)^2 := by positivity
    have hh : (t^2)⁻¹ ≤ A t := by
      unfold A
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hsq (by positivity)]
      have H : (δ/2)^2 ≤ t^2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (by positivity) hpos.le _
      have HH := mul_le_mul_of_nonneg_right H (inv_nonneg.mpr hdsq.le)
      rw [mul_inv_cancel₀ hdsq.ne'] at HH
      nlinarith
    rw [symmetricKernel, abs_div, abs_of_nonneg hsq.le, div_eq_mul_inv]
    have hn : |2*halfLineTrace x - halfLineTrace (x+t) - halfLineTrace (x-t)| ≤ 4*B := by
      calc
        _ ≤ |2*halfLineTrace x - halfLineTrace (x+t)| + |halfLineTrace (x-t)| := abs_sub _ _
        _ ≤ (|2*halfLineTrace x|+|halfLineTrace (x+t)|)+|halfLineTrace (x-t)| := by
          exact add_le_add_left (abs_sub _ _) _
        _ ≤ _ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          linarith [hbounded x, hbounded (x+t), hbounded (x-t)]
    exact mul_le_mul hn hh (by positivity) (by positivity)

/-- The normalized half-line eigenfunction, with no remaining analytic
premise, satisfies the symmetric principal value equation. -/
theorem halfLineTrace_eigen {x : ℝ} (hx : 0 < x) :
    (2*Real.pi)⁻¹*(∫ t : ℝ, symmetricKernel halfLineTrace x t) = halfLineTrace x := by
  have H := halfLineTrace_symmetric_equation hx (halfLineTrace_symmetric_integrable hx)
  simpa only [regularSymKernel, symNumerator, symmetricKernel, zero_pow (by decide : 2 ≠ 0), zero_add] using H

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

/-- A translated and scaled left-endpoint half-line trial mode. -/
noncomputable def endpointTrace (b μ x : ℝ) : ℝ := halfLineTrace (μ*(x-b))

theorem endpointTrace_zero {b μ x : ℝ} (hμ : 0 < μ) (hx : x ≤ b) :
    endpointTrace b μ x = 0 :=
  halfLineProfile_dirichlet (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr hx))

theorem endpointTrace_operator {b μ x : ℝ} (hμ : 0 < μ) (hx : b < x) :
    Integrable (symmetricKernel (endpointTrace b μ) x) ∧
    (2*Real.pi)⁻¹*(∫ t : ℝ, symmetricKernel (endpointTrace b μ) x t) =
      μ*endpointTrace b μ x := by
  let a := μ*(x-b)
  have ha : 0 < a := mul_pos hμ (sub_pos.mpr hx)
  let K := symmetricKernel halfLineTrace a
  have H (t : ℝ) : symmetricKernel (endpointTrace b μ) x t = μ^2*K (μ*t) := by
    have H₁ : μ*(x+t-b) = a+μ*t := by unfold a; ring
    have H₂ : μ*(x-t-b) = a-μ*t := by unfold a; ring
    simp only [symmetricKernel, endpointTrace, K, H₁, H₂]
    by_cases ht : t = 0
    · simp [ht]
    field_simp [hμ.ne', ht]
    rfl
  have hK : Integrable K := (halfLineTrace_symmetric_integrable ha).congr
    (Eventually.of_forall (fun t => by simp [K, regularSymKernel, symNumerator, symmetricKernel]))
  constructor
  · rw [funext H]
    exact ((integrable_comp_mul_left_iff K hμ.ne').mpr hK).const_mul _
  · simp_rw [H, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hμ), smul_eq_mul]
    have h := halfLineTrace_eigen ha
    change (2*Real.pi)⁻¹*(∫ t : ℝ, K t) = endpointTrace b μ x at h
    rw [← h]
    field_simp [hμ.ne']

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

/-- The nonoscillating correction to the half-line sine wave. -/
noncomputable def endpointRemainder (x : ℝ) : ℝ :=
  if 0 < x then Real.sin (x+Real.pi/8)-halfLineTrace x else 0

theorem endpointRemainder_measurable : Measurable endpointRemainder := by
  have hTrace := halfLineTrace_continuous.measurable
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem endpointRemainder_integrable : Integrable endpointRemainder := by
  obtain ⟨B,hB,hb⟩ := bounded_trace
  let T := 2*profileScale/Real.pi
  have hT : 0 ≤ T := by unfold T profileScale; positivity
  let A := max (2*(1+B)) (2*T)
  have hc : ∀ x : ℝ, ‖endpointRemainder x‖ ≤ A*(1+x^2)⁻¹ := by
    intro x
    have hA : 0 ≤ A := le_trans (by positivity) (le_max_left _ _)
    by_cases h : 0 < x
    · have hp := halfLineTrace_tail h
      rw [Real.norm_eq_abs, endpointRemainder, if_pos h, abs_of_nonneg hp.1, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      by_cases h₁ : x ≤ 1
      · have hh : Real.sin (x+Real.pi/8)-halfLineTrace x ≤ 1+B := by
          linarith [Real.sin_le_one (x+Real.pi/8), (abs_le.mp (hb x)).1]
        have hsq : 1+x^2 ≤ 2 := by nlinarith
        exact (mul_le_mul hh hsq (by positivity) (by positivity)).trans
          ((mul_comm (1+B) 2).le.trans (le_max_left _ _))
      · have hsq : 1+x^2 ≤ 2*x^2 := by nlinarith
        have hqp : Real.sin (x+Real.pi/8)-halfLineTrace x ≤ T/(x^2) := hp.2
        have H := (mul_le_mul hqp hsq (by positivity) (by positivity))
        have He : (T/(x^2))*(2*x^2) = 2*T := by field_simp [h.ne']
        exact H.trans (He.le.trans (le_max_right _ _))
    · rw [endpointRemainder, if_neg h, norm_zero]
      positivity
  exact (integrable_inv_one_add_sq.const_mul A).mono' endpointRemainder_measurable.aestronglyMeasurable
    (Eventually.of_forall hc)

theorem endpointRemainder_sq_integrable : Integrable (fun x => (endpointRemainder x)^2) := by
  obtain ⟨B,hB,hb⟩ := bounded_trace
  refine (endpointRemainder_integrable.norm.const_mul (1+B)).mono' (endpointRemainder_measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← sq_abs, pow_two]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases hx : 0 < x
  · rw [endpointRemainder, if_pos hx]
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (hb _))
  · rw [endpointRemainder, if_neg hx, abs_zero]
    positivity

/-- At the candidate frequency the reflected sine component matches exactly
on the entire overlap. Only the two decaying endpoint corrections remain. -/
theorem endpoint_sine_matching (j : ℕ) (x : ℝ) :
    Real.sin (modeCenter j*(1-x)+Real.pi/8) =
      (-1:ℝ)^j*Real.sin (modeCenter j*(x+1)+Real.pi/8) := by
  have he : modeCenter j*(1-x)+Real.pi/8 =
    ((j+1:ℕ):ℝ)*Real.pi-(modeCenter j*(x+1)+Real.pi/8) := by
    unfold modeCenter bandEdge
    ring
  rw [he, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

end OMA.MO433746IntervalSpectrum

/-
Apache license for the TauCeti removability portion.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

/-- The probability-normalized Cauchy kernel evaluated on a real cosine. -/
theorem cauchy_cosine {a : ℝ} (ha : 0 ≤ a) :
    (∫ t : ℝ, (1/(Real.pi*(1+t^2)))*Real.cos (a*t)) = Real.exp (-a) := by
  let g := fun z : ℂ => Complex.exp (Complex.I*(a:ℂ)*z)
  let k := fun t : ℝ => 1/(Real.pi*(1+t^2))
  have hk : Integrable k := by
    simpa only [k, one_div, mul_inv] using
      integrable_inv_one_add_sq.const_mul Real.pi⁻¹
  have hband : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), r ∈ Ico 0 1 := by
    have H := (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
      (Ici_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [H, self_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)] with r h₀ h₁
    exact ⟨h₀,h₁⟩
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hv (z : ℂ) (hz : 0 ≤ z.im) : ‖g z‖ ≤ 1 := by
    dsimp only [g]
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa [Complex.mul_re, Complex.mul_im] using
      neg_nonpos.mpr (mul_nonneg ha hz)
  have hc : ∀ t : ℝ, Tendsto (fun r : ℝ => g (radialLift r t)) (𝓝[<] (1:ℝ)) (𝓝 (g (t:ℂ))) :=
    fun t => (hg.continuous.tendsto _).comp (radialLift_limit t)
  have hd : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), ∀ᵐ t : ℝ ∂volume,
      ‖((k t:ℝ):ℂ)*g (radialLift r t)‖ ≤ k t := by
    filter_upwards [hband] with r hr
    filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k t by unfold k; positivity)]
    exact mul_le_of_le_one_right (by unfold k; positivity) (hv _ (radialLift_cone hr t).1.le)
  have H := cauchy_boundary_mean (fun z _ => hg z) (Eventually.of_forall hc) k hk hd
  let f := fun t : ℝ => (k t:ℂ)*g (t:ℂ)
  have hf : Integrable f := by
    refine hk.mono' ?_ (Eventually.of_forall ?_)
    · have hcont : Continuous fun t : ℝ => (k t:ℂ) :=
        Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop)
          (fun t => show Real.pi*(1+t^2) ≠ 0 from by positivity))
      exact (hcont.mul (hg.continuous.comp Complex.continuous_ofReal)).aestronglyMeasurable
    · intro t
      change ‖(k t:ℂ)*g (t:ℂ)‖ ≤ k t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k t by unfold k; positivity)]
      exact mul_le_of_le_one_right (by unfold k; positivity) (hv _ (by simp))
  have He := _root_.integral_re hf
  change (∫ t : ℝ, (f t).re) = (∫ t : ℝ, f t).re at He
  have H' := congrArg Complex.re H
  change (∫ t : ℝ, f t).re = (g Complex.I).re at H'
  rw [← He] at H'
  have hgI : g Complex.I = (Real.exp (-a):ℂ) := by
    unfold g
    rw [mul_right_comm, Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have hreal (t : ℝ) : (f t).re = k t*Real.cos (a*t) := by
    have harg : Complex.I*(a:ℂ)*(t:ℂ) = Complex.I*((a*t:ℝ):ℂ) := by push_cast; ring
    simp [f, g, harg, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  simpa only [hgI, Complex.ofReal_re, hreal, k] using H'

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

private noncomputable def cosineKernel (a y t : ℝ) : ℝ :=
  (1-Real.cos (a*t))/(y^2+t^2)

private theorem cosineKernel_bound (a y t : ℝ) :
    ‖cosineKernel a y t‖ ≤ (a^2/2+2)*(1+t^2)⁻¹ := by
  let n := 1-Real.cos (a*t)
  have hn : 0 ≤ n := sub_nonneg.mpr (Real.cos_le_one _)
  have hn₂ : n ≤ 2 := by linarith [Real.neg_one_le_cos (a*t)]
  have hn₁ : n ≤ a^2*t^2/2 := by
    have H := Real.sin_sq_le_sq (x := a*t/2)
    have h := Real.cos_two_mul (a*t/2)
    rw [show 2*(a*t/2) = a*t by ring] at h
    have hp := Real.sin_sq_add_cos_sq (a*t/2)
    dsimp [n]
    nlinarith
  have hn₃ : n*(1+t^2) ≤ (a^2/2+2)*(y^2+t^2) := by
    calc
      _ = n+n*t^2 := by ring
      _ ≤ a^2*t^2/2+2*t^2 := add_le_add hn₁ (mul_le_mul_of_nonneg_right hn₂ (sq_nonneg t))
      _ = (a^2/2+2)*t^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg y)) (by positivity)
  change ‖n/(y^2+t^2)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (by positivity)), ← div_eq_mul_inv]
  by_cases h : y^2+t^2 = 0
  · rw [h, div_zero]; positivity
  exact (div_le_div_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h)) (by positivity)).mpr hn₃

private theorem cosineKernel_integrable (a y : ℝ) : Integrable (cosineKernel a y) := by
  refine (integrable_inv_one_add_sq.const_mul (a^2/2+2)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold cosineKernel; fun_prop)
    (Eventually.of_forall (cosineKernel_bound a y))

private theorem cosineKernel_regular_integral {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) :
    (∫ t : ℝ, cosineKernel a y t) = Real.pi*(1-Real.exp (-(a*y)))/y := by
  have hI : Integrable (fun t : ℝ => Real.cos ((a*y)*t)*(1+t^2)⁻¹) := by
    refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1+t^2)⁻¹)]
    exact mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have H := cauchy_cosine (mul_nonneg ha hy.le)
  have hfun (t : ℝ) : (1/(Real.pi*(1+t^2)))*Real.cos ((a*y)*t) =
      Real.pi⁻¹*(Real.cos ((a*y)*t)*(1+t^2)⁻¹) := by
    rw [one_div, mul_inv]
    ring
  simp_rw [hfun, integral_const_mul] at H
  have H₁ : (∫ t : ℝ, Real.cos ((a*y)*t)*(1+t^2)⁻¹) = Real.pi*Real.exp (-(a*y)) := by
    rw [← H]
    field_simp [Real.pi_ne_zero]
  have HE (t : ℝ) : cosineKernel (a*y) 1 t =
      (1+t^2)⁻¹-Real.cos ((a*y)*t)*(1+t^2)⁻¹ := by
    simp [cosineKernel, div_eq_mul_inv, sub_mul]
  have H₂ : (∫ t : ℝ, cosineKernel (a*y) 1 t) = Real.pi*(1-Real.exp (-(a*y))) := by
    simp_rw [HE]
    rw [integral_sub integrable_inv_one_add_sq hI, integral_univ_inv_one_add_sq, H₁]
    ring
  have hs (t : ℝ) : cosineKernel a y (y*t) = (y^2)⁻¹*cosineKernel (a*y) 1 t := by
    have hden : y^2+(y*t)^2 = y^2*(1+t^2) := by ring
    simp only [cosineKernel, hden, mul_assoc, one_pow, div_eq_mul_inv, mul_inv]
    ring
  have H₃ := Measure.integral_comp_mul_left (cosineKernel a y) y
  simp_rw [hs, integral_const_mul] at H₃
  rw [H₂, abs_of_pos (inv_pos.mpr hy), smul_eq_mul] at H₃
  apply (mul_left_cancel₀ (inv_ne_zero hy.ne'))
  rw [← H₃]
  field_simp [hy.ne']

/-- The order-one multiplier, with its normalization as used in the interval
quadratic form. -/
theorem cosineKernel_integral (a : ℝ) :
    Integrable (fun t : ℝ => (1-Real.cos (a*t))/t^2) ∧
      (∫ t : ℝ, (1-Real.cos (a*t))/t^2) = Real.pi*|a| := by
  have hK : Integrable (fun t : ℝ => cosineKernel a 0 t) := cosineKernel_integrable a 0
  simp only [cosineKernel, zero_pow (by decide : 2 ≠ 0), zero_add] at hK
  refine ⟨hK,?_⟩
  have hcos (t : ℝ) : Real.cos (a*t) = Real.cos (|a| *t) := by
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), neg_mul, Real.cos_neg]
  simp_rw [hcos]
  let b := |a|
  have H : Tendsto (fun y : ℝ => ∫ t : ℝ, cosineKernel b y t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t : ℝ, cosineKernel b 0 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => (b^2/2+2)*(1+t^2)⁻¹)
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => Eventually.of_forall (cosineKernel_bound b y))
      (integrable_inv_one_add_sq.const_mul _) ?_
    · apply Measurable.aestronglyMeasurable
      unfold cosineKernel
      fun_prop
    · have hAE : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hAE] with t ht
      have HC : ContinuousAt (fun y : ℝ => cosineKernel b y t) 0 :=
        continuousAt_const.div (by fun_prop) (by simpa using pow_ne_zero 2 ht)
      exact HC.continuousWithinAt
  have hDerivative : HasDerivAt (fun y : ℝ => Real.pi*(1-Real.exp (-(b*y))))
      (Real.pi*b) 0 := by
    have hd := (((hasDerivAt_id' (0:ℝ)).const_mul b).neg.exp)
    have HE := (hasDerivAt_const (0:ℝ) (c := (1:ℝ))).sub hd
    simpa using HE.const_mul Real.pi
  have hNear : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) :=
    nhdsWithin_mono _ (by intro t ht; exact ne_of_gt ht)
  have hLimit := hDerivative.tendsto_slope_zero.mono_left hNear
  have hD : Tendsto (fun y : ℝ => Real.pi*(1-Real.exp (-(b*y)))/y)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.pi*b)) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hLimit
  have hEq : (fun y : ℝ => Real.pi*(1-Real.exp (-(b*y)))/y) =ᶠ[𝓝[>] (0:ℝ)]
      (fun y : ℝ => ∫ t : ℝ, cosineKernel b y t) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
    exact (cosineKernel_regular_integral (abs_nonneg a) hy).symm
  have HH := tendsto_nhds_unique H (hD.congr' hEq)
  simpa only [cosineKernel, zero_pow (by decide : 2 ≠ 0), zero_add] using HH

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval

/-- The nonnegative Laplace density of all reflected and translated exterior images. -/
noncomputable def imageDensity (t x y : ℝ) : ℝ :=
  t*(imageTranslated t x y+imageReflected t x y)

private theorem imageDensity_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 < imageDensity t x y :=
  mul_pos ht (add_pos (mul_pos (imageMultiplier_pos ht) (Real.cosh_pos _))
    (mul_pos (mul_pos (imageMultiplier_pos ht) (Real.exp_pos _)) (Real.cosh_pos _)))

private theorem image_pos (x y : ℝ) (hx : x ∈ interval) (hy : y ∈ interval) :
    0 < translatedSquareImages x y ∧ 0 < reflectedSquareImages x y := by
  have pos_tsum {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
      0 < ∑' j : ℕ, (((4*(j:ℝ)+b)^2)⁻¹ + ((4*(j:ℝ)+c)^2)⁻¹) := by
    exact (by positivity : 0 < (((4*((0:ℕ):ℝ)+b)^2)⁻¹ + ((4*((0:ℕ):ℝ)+c)^2)⁻¹)).trans_le
      ((summable_image_inverse_sq hb).add (summable_image_inverse_sq hc) |>.le_tsum 0 (fun _ _ => by positivity))
  refine ⟨?_,?_⟩
  · simpa only [translatedSquareImages, ← add_sub_assoc, ← add_assoc] using
      pos_tsum (b := 4-(x-y)) (c := 4+(x-y)) (by linarith [hx.2,hy.1]) (by linarith [hx.1,hy.2])
  · simpa only [reflectedSquareImages, ← add_sub_assoc, ← add_assoc] using
      pos_tsum (b := 2-(x+y)) (c := 2+(x+y)) (by linarith [hx.2,hy.2]) (by linarith [hx.1,hy.1])

private theorem imageDensity_integrable_in_t {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    IntegrableOn (fun t => imageDensity t x y) (Ioi 0) := by
  have hI₁ : IntegrableOn (fun t => t * imageTranslated t x y) (Ioi 0) := by
    by_contra hn
    have H := translated_images_laplace hx hy
    rw [integral_undef hn] at H
    exact (ne_of_gt (image_pos x y hx hy).1) H
  have hI₂ : IntegrableOn (fun t => t * imageReflected t x y) (Ioi 0) := by
    by_contra hn
    have H := reflected_images_laplace hx hy
    rw [integral_undef hn] at H
    exact (ne_of_gt (image_pos x y hx hy).2) H
  have H := hI₁.add hI₂
  exact H.congr (Eventually.of_forall (fun t => by simp [imageDensity, mul_add]))

private theorem imageDensity_row_value {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IntegrableOn (fun y => imageDensity t x y) interval ∧
      (∫ y in interval, imageDensity t x y) =
        Real.exp (-(1-x)*t)+Real.exp (-(1+x)*t) := by
  let k := imageMultiplier t
  let C := fun y : ℝ => k*Real.sinh (t*(x-y))*(-1) +
    k*Real.exp (2*t)*Real.sinh (t*(x+y))
  have hd (y : ℝ) : HasDerivAt C (imageDensity t x y) y := by
    have h₁ := (((hasDerivAt_id' y).const_sub x).const_mul t).sinh.const_mul k
    have h₂ := (((hasDerivAt_id' y).const_add x).const_mul t).sinh.const_mul (k*Real.exp (2*t))
    have h₃ := (h₁.mul_const (-1)).add h₂
    exact h₃.congr_deriv (by
      simp only [imageDensity, imageTranslated, imageReflected, k, mul_one]
      ring)
  have hc : Continuous (fun y : ℝ => imageDensity t x y) := by
    unfold imageDensity imageTranslated imageReflected
    fun_prop
  have h := hc.intervalIntegrable (μ := volume) (-1) 1
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) h
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at H
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h, H.trans ?_⟩
  dsimp only [C]
  have hden : Real.exp (4*t)-1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have hExp : Real.exp (4*t) = Real.exp (2*t)^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h₁ : Real.sinh (t*(x+1))-Real.sinh (t*(x-1)) =
      2*Real.cosh (t*x)*Real.sinh t := by
    rw [mul_add, mul_sub, mul_one, Real.sinh_add, Real.sinh_sub]
    ring
  have hk : k*(1+Real.exp (2*t))*(2*Real.sinh t) = 2*Real.exp (-t) := by
    unfold k imageMultiplier
    rw [Real.sinh_eq, hExp, show Real.exp (2*t) = Real.exp t^2 by
      rw [← Real.exp_nat_mul]; norm_num]
    rw [Real.exp_neg]
    have hden' : (Real.exp t ^ 2)^2-1 ≠ 0 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      convert hden using 2 <;> norm_num <;> ring
    have hn' : (-1 + Real.exp t^4) ≠ 0 := by
      convert hden' using 1
      ring
    field_simp [hden', (Real.exp_pos t).ne']
    ring_nf
    field_simp [hn']
    ring
  calc
    _ = k*(1+Real.exp (2*t))*(Real.sinh (t*(x+1))-Real.sinh (t*(x-1))) := by
      norm_num
      rw [show t*(x+ -1) = t*(x-1) by ring]
      ring
    _ = (k*(1+Real.exp (2*t))*(2*Real.sinh t))*Real.cosh (t*x) := by rw [h₁]; ring
    _ = _ := by
      rw [hk, Real.cosh_eq, show -(1-x)*t = -t+t*x by ring,
        show -(1+x)*t = -t + -(t*x) by ring, Real.exp_add, Real.exp_add]
      ring

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval

noncomputable def imageOutside (x y : ℝ) : ℝ :=
  translatedSquareImages x y + reflectedSquareImages x y

theorem imageOutside_measurable : Measurable (fun z : ℝ × ℝ => imageOutside z.1 z.2) := by
  unfold imageOutside translatedSquareImages reflectedSquareImages
  exact (Measurable.tsum (fun _ => by fun_prop)).add (Measurable.tsum (fun _ => by fun_prop))

theorem imageOutside_nonneg (x y : ℝ) : 0 ≤ imageOutside x y := by
  unfold imageOutside translatedSquareImages reflectedSquareImages
  exact add_nonneg (tsum_nonneg (fun _ => by positivity)) (tsum_nonneg (fun _ => by positivity))

theorem imageOutside_symm (x y : ℝ) : imageOutside y x = imageOutside x y := by
  unfold imageOutside translatedSquareImages reflectedSquareImages
  congr 1
  · apply tsum_congr
    intro j
    rw [show 4*(j:ℝ)+4-(y-x) = 4*(j:ℝ)+4+(x-y) by ring,
      show 4*(j:ℝ)+4+(y-x) = 4*(j:ℝ)+4-(x-y) by ring, add_comm]
  · simp only [add_comm y x]

private theorem imageOutside_eq_integral {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    (∫ t in Ioi (0 : ℝ), imageDensity t x y) = imageOutside x y := by
  have hh : IntegrableOn (fun t => t * imageTranslated t x y) (Ioi 0) := by
    by_contra hn
    have H := translated_images_laplace hx hy
    rw [integral_undef hn] at H
    exact (ne_of_gt (image_pos x y hx hy).1) H
  have hh' : IntegrableOn (fun t => t * imageReflected t x y) (Ioi 0) := by
    by_contra hn
    have H := reflected_images_laplace hx hy
    rw [integral_undef hn] at H
    exact (ne_of_gt (image_pos x y hx hy).2) H
  simp only [imageDensity, mul_add, integral_add hh hh', imageOutside, translated_images_laplace hx hy,
    reflected_images_laplace hx hy]

private theorem exp_neg_integral_pos {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t => Real.exp (-b*t)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), Real.exp (-b*t)) = b⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_neg_of_pos hb) 0
  rw [mul_zero, Real.exp_zero, neg_div, div_neg_eq_neg_div, neg_neg, one_div] at h
  refine ⟨?_,h⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact (inv_ne_zero hb.ne') h.symm

private theorem imageOutside_row_lintegral {x : ℝ} (hx : x ∈ interval) :
    (∫⁻ y, ENNReal.ofReal (imageOutside x y) ∂ιmeasure) = ENNReal.ofReal (2/(1-x^2)) := by
  let μ : Measure ℝ := volume.restrict interval
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun (t y : ℝ) => imageDensity t x y
  let G := fun t : ℝ => Real.exp (-(1-x)*t)+Real.exp (-(1+x)*t)
  have hG₁ := exp_neg_integral_pos (show 0 < 1-x by linarith [hx.2])
  have hG₂ := exp_neg_integral_pos (show 0 < 1+x by linarith [hx.1])
  have hGi : Integrable G ν := hG₁.1.add hG₂.1
  have hGnn : ∀ᵐ t : ℝ ∂ν, 0 ≤ G t := Eventually.of_forall (fun _ => by unfold G; positivity)
  have hGInt : (∫ t, G t ∂ν) = 2/(1-x^2) := by
    change (∫ t in Ioi (0:ℝ), Real.exp (-(1-x)*t)+Real.exp (-(1+x)*t)) = _
    rw [integral_add hG₁.1 hG₂.1, hG₁.2, hG₂.2]
    have hn₁ : 1-x ≠ 0 := by linarith [hx.2]
    have hn₂ : 1+x ≠ 0 := by linarith [hx.1]
    have hn₃ : 1-x^2 ≠ 0 := by rw [show 1-x^2=(1-x)*(1+x) by ring]; exact mul_ne_zero hn₁ hn₂
    field_simp [hn₁,hn₂,hn₃]
    ring
  calc
    _ = ∫⁻ y, ∫⁻ t, ENNReal.ofReal (F t y) ∂ν ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with y hy
      rw [← imageOutside_eq_integral hx hy]
      apply ofReal_integral_eq_lintegral_ofReal (imageDensity_integrable_in_t hx hy)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      exact (imageDensity_pos ht x y).le
    _ = ∫⁻ t, ∫⁻ y, ENNReal.ofReal (F t y) ∂μ ∂ν := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      unfold Function.uncurry F imageDensity imageTranslated imageReflected imageMultiplier
      fun_prop
    _ = ∫⁻ t, ENNReal.ofReal (G t) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      change _ = ENNReal.ofReal (Real.exp (-(1-x)*t)+Real.exp (-(1+x)*t))
      rw [← (imageDensity_row_value ht x).2]
      exact (ofReal_integral_eq_lintegral_ofReal (imageDensity_row_value ht x).1
        (Eventually.of_forall (fun y => (imageDensity_pos ht x y).le))).symm
    _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hGi hGnn, hGInt]

/-- All image interactions have exactly the mass of the exterior Dirichlet term. -/
theorem imageOutside_row {x : ℝ} (hx : x ∈ interval) :
    IntegrableOn (imageOutside x) interval ∧
      (∫ y in interval, imageOutside x y) = 2/(1-x^2) := by
  let μ := ιmeasure
  have hTonelli := imageOutside_row_lintegral hx
  have hM : Measurable (imageOutside x) := by
    change Measurable ((fun z : ℝ × ℝ => imageOutside z.1 z.2) ∘ (fun y : ℝ => (x,y)))
    exact imageOutside_measurable.comp (measurable_prodMk_left (x := x))
  have hnn : 0 ≤ᵐ[μ] imageOutside x :=
    Eventually.of_forall (fun y => imageOutside_nonneg x y)
  have hI : Integrable (imageOutside x) μ := by
    refine ⟨hM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    rw [hTonelli]
    exact ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  have H := ofReal_integral_eq_lintegral_ofReal hI hnn
  rw [hTonelli] at H
  have hn : 0 ≤ 2/(1-x^2) := by
    apply div_nonneg (by norm_num)
    rw [show 1-x^2=(1-x)*(1+x) by ring]
    exact mul_nonneg (by linarith [hx.2]) (by linarith [hx.1])
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hn).mp H

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval

private noncomputable abbrev ιmeasure₂ : Measure (ℝ × ℝ) := ιmeasure.prod ιmeasure

theorem image_square_weighted_integrable {f : ℝ → ℝ} (hm : Measurable f)
    (hW : IntegrableOn (fun x => f x^2*(2/(1-x^2))) interval) :
    Integrable (fun z : ℝ × ℝ => f z.1^2 * imageOutside z.1 z.2) ιmeasure₂ := by
  let F := fun z : ℝ × ℝ => f z.1^2*imageOutside z.1 z.2
  have hM : Measurable F := ((hm.comp measurable_fst).pow_const _).mul imageOutside_measurable
  have H (x : ℝ) (hx : x ∈ interval) :
      Integrable (fun y => F (x,y)) ιmeasure ∧
        (∫ y, ‖F (x,y)‖ ∂ιmeasure) = f x^2*(2/(1-x^2)) := by
    have H₁ := imageOutside_row hx
    refine ⟨H₁.1.const_mul (f x^2),?_⟩
    have hg (y : ℝ) : ‖F (x,y)‖ = f x^2*imageOutside x y :=
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (imageOutside_nonneg _ _))
    simp_rw [hg, integral_const_mul, H₁.2]
  apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
  refine ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with x hx
    exact (H x hx).1
  · refine hW.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with x hx
    exact (H x hx).2.symm

private theorem abs_mul_two_le_sq_add_sq (a b : ℝ) : |a*b| ≤ (a^2+b^2)/2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]

theorem image_cross_integrable {f : ℝ → ℝ} (hm : Measurable f)
    (hW : IntegrableOn (fun x => f x^2*(2/(1-x^2))) interval) :
    Integrable (fun z : ℝ × ℝ => |f z.1 * f z.2| * imageOutside z.1 z.2) ιmeasure₂ := by
  have hI₁ := image_square_weighted_integrable hm hW
  have hI₂ : Integrable (fun z : ℝ × ℝ => f z.2^2*imageOutside z.1 z.2) ιmeasure₂ := by
    have h := hI₁.swap
    apply h.congr
    exact Eventually.of_forall (fun z => by change f z.2^2*imageOutside z.2 z.1 = _; rw [imageOutside_symm])
  have hDom : Integrable
      (fun z : ℝ × ℝ => (f z.1^2+f z.2^2)/2*imageOutside z.1 z.2) ιmeasure₂ := by
    have He (z : ℝ × ℝ) : (f z.1^2+f z.2^2)/2*imageOutside z.1 z.2 =
        (1/2)*(f z.1^2*imageOutside z.1 z.2 + f z.2^2*imageOutside z.1 z.2) := by ring
    simp_rw [He]
    exact (hI₁.add hI₂).const_mul _
  have hmCross : Measurable (fun z : ℝ × ℝ => |f z.1 * f z.2| * imageOutside z.1 z.2) := by
    apply Measurable.mul _ imageOutside_measurable
    exact (((hm.comp measurable_fst).mul (hm.comp measurable_snd)).abs)
  refine hDom.mono' hmCross.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (imageOutside_nonneg _ _))]
  exact mul_le_mul_of_nonneg_right (abs_mul_two_le_sq_add_sq _ _) (imageOutside_nonneg _ _)

private theorem image_combo_bound (σ t x y : ℝ) (hσ : |σ| ≤ 1) (ht : 0 < t) :
    |t*(imageReflected t x y + σ * imageTranslated t x y)| ≤ imageDensity t x y := by
  have hA : 0 ≤ imageTranslated t x y := (mul_pos (imageMultiplier_pos ht) (Real.cosh_pos _)).le
  have hR : 0 ≤ imageReflected t x y :=
    (mul_pos (mul_pos (imageMultiplier_pos ht) (Real.exp_pos _)) (Real.cosh_pos _)).le
  rw [imageDensity, abs_mul, abs_of_nonneg ht.le]
  apply mul_le_mul_of_nonneg_left _ ht.le
  calc
    _ ≤ |imageReflected t x y| + |σ * imageTranslated t x y| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hR, abs_of_nonneg hA, add_comm (imageTranslated t x y)]
      exact add_le_add le_rfl (mul_le_of_le_one_left hA hσ)

private theorem radial_kernel_integrability {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    IntegrableOn (fun t => t * imageTranslated t x y) (Ioi 0) ∧
    IntegrableOn (fun t => t * imageReflected t x y) (Ioi 0) := by
  constructor
  · by_contra hn
    have H := translated_images_laplace hx hy
    rw [integral_undef hn] at H
    exact (ne_of_gt (image_pos x y hx hy).1) H
  · by_contra hn
    have H := reflected_images_laplace hx hy
    rw [integral_undef hn] at H
    exact (ne_of_gt (image_pos x y hx hy).2) H

/-- The nonnegative comparison density for fixed Laplace parameter. -/
noncomputable def imageMomentDensity (σ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t*(∫ z : ℝ × ℝ, f z.1*f z.2*
    (imageReflected t z.1 z.2 + σ*imageTranslated t z.1 z.2) ∂ιmeasure₂)

set_option maxHeartbeats 800000 in
theorem inverseSquare_comparison_integral (σ : ℝ) (hσ : |σ| ≤ 1)
    {f : ℝ → ℝ} (hm : Measurable f)
    (hW : IntegrableOn (fun x => f x^2*(2/(1-x^2))) interval) :
    IntegrableOn (imageMomentDensity σ f) (Ioi 0) ∧
      (∫ z : ℝ × ℝ, f z.1*f z.2*
        (reflectedSquareImages z.1 z.2 + σ*translatedSquareImages z.1 z.2) ∂ιmeasure₂) =
      ∫ t in Ioi 0, imageMomentDensity σ f t := by
  let F := fun (z : ℝ × ℝ) (t : ℝ) => f z.1*f z.2 *
    (t*(imageReflected t z.1 z.2 + σ*imageTranslated t z.1 z.2))
  let μ := ιmeasure₂
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have he : ∀ᵐ z ∂μ, z.1 ∈ interval ∧ z.2 ∈ interval := by
    unfold μ ιmeasure₂ ιmeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hM : Measurable (Function.uncurry F) := by
    have hFst : Measurable (fun z : (ℝ × ℝ) × ℝ => f z.1.1) :=
      hm.comp (measurable_fst.comp measurable_fst)
    have hSnd : Measurable (fun z : (ℝ × ℝ) × ℝ => f z.1.2) :=
      hm.comp (measurable_snd.comp measurable_fst)
    unfold Function.uncurry F imageReflected imageTranslated imageMultiplier
    fun_prop
  have hz (z : ℝ × ℝ) (hx : z.1 ∈ interval) (hy : z.2 ∈ interval) :
      Integrable (F z) ν ∧
        (∫ t, ‖F z t‖ ∂ν) ≤ |f z.1 * f z.2| * imageOutside z.1 z.2 := by
    have hI := (imageDensity_integrable_in_t hx hy).const_mul |f z.1*f z.2|
    have hB : ∀ᵐ t ∂ν, ‖F z t‖ ≤ |f z.1*f z.2| *imageDensity t z.1 z.2 := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (image_combo_bound σ t z.1 z.2 hσ ht) (abs_nonneg _)
    have hInt : Integrable (F z) ν := hI.mono' (hM.comp measurable_prodMk_left).aestronglyMeasurable hB
    refine ⟨hInt,(integral_mono_ae hInt.norm hI hB).trans_eq ?_⟩
    rw [integral_const_mul, imageOutside_eq_integral hx hy]
  have hInt : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
    constructor
    · exact he.mono (fun z h => (hz z h.1 h.2).1)
    · apply (image_cross_integrable hm hW).mono'
        hM.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      filter_upwards [he] with z h
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact (hz z h.1 h.2).2
  have heq : ∀ᵐ z ∂μ, (∫ t, F z t ∂ν) = f z.1*f z.2*
      (reflectedSquareImages z.1 z.2 + σ*translatedSquareImages z.1 z.2) := by
    filter_upwards [he] with z h
    obtain ⟨hA,hR⟩ := radial_kernel_integrability h.1 h.2
    have hh (t : ℝ) : t*(imageReflected t z.1 z.2+σ*imageTranslated t z.1 z.2) =
        t*imageReflected t z.1 z.2 + σ*(t*imageTranslated t z.1 z.2) := by ring
    simp only [F, hh, integral_const_mul]
    have H := integral_add hR (hA.const_mul σ)
    change (∫ t, t*imageReflected t z.1 z.2 + σ*(t*imageTranslated t z.1 z.2) ∂ν) =
      (∫ t, t*imageReflected t z.1 z.2 ∂ν) + (∫ t, σ*(t*imageTranslated t z.1 z.2) ∂ν) at H
    rw [H, integral_const_mul, ← translated_images_laplace h.1 h.2, ← reflected_images_laplace h.1 h.2]
  have hh (t : ℝ) : (∫ z, F z t ∂μ) = imageMomentDensity σ f t := by
    have H (z : ℝ × ℝ) : F z t = t*(f z.1*f z.2*
        (imageReflected t z.1 z.2 + σ*imageTranslated t z.1 z.2)) := by unfold F; ring
    simp_rw [H, integral_const_mul, imageMomentDensity] <;> rfl
  constructor
  · have H : Integrable (fun t => ∫ z, F z t ∂μ) ν := hInt.integral_prod_right
    exact H.congr (Eventually.of_forall hh)
  · rw [← integral_congr_ae heq, integral_integral hInt]
    change (∫ z, Function.uncurry F z ∂μ.prod ν) = _
    rw [integral_prod_symm _ hInt]
    change (∫ t, ∫ z, F z t ∂μ ∂ν) = _
    simp_rw [hh] <;> rfl

theorem inverseSquare_comparison_positive (σ : ℝ) (hσ : |σ| ≤ 1)
    {f : ℝ → ℝ} (hm : Measurable f) (hf : IntegrableOn f interval)
    (hW : IntegrableOn (fun x => f x^2*(2/(1-x^2))) interval) :
    0 ≤ ∫ z : ℝ × ℝ, f z.1*f z.2*
      (reflectedSquareImages z.1 z.2 + σ*translatedSquareImages z.1 z.2) ∂ιmeasure₂ := by
  rw [(inverseSquare_comparison_integral σ hσ hm hW).2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact mul_nonneg ht.le (image_comparison_positive σ t hσ ht hf)

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval

private theorem inv_sq_integral {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ici d) ∧
      (∫ t in Ici d, (t^2)⁻¹) = d⁻¹ := by
  have heq : EqOn (fun t : ℝ => (t^2)⁻¹) (fun t => t ^ (-2 : ℝ)) (Ioi d) := by
    intro t ht
    change (t^2)⁻¹ = t ^ (-2 : ℝ)
    rw [Real.rpow_neg (hd.trans ht).le, Real.rpow_ofNat]
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi, integrableOn_congr_fun heq measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hd
  · rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi heq,
      integral_Ioi_rpow_of_lt (by norm_num) hd]
    norm_num
    rw [Real.rpow_neg hd.le, Real.rpow_one]

private theorem exterior_kernel {x : ℝ} (hx : x ∈ interval) :
    IntegrableOn (fun y : ℝ => ((x-y)^2)⁻¹) intervalᶜ ∧
      (∫ y in intervalᶜ, ((x-y)^2)⁻¹) = 2 / (1 - x^2) := by
  let f := fun y : ℝ => ((x-y)^2)⁻¹
  have hm : Iic (-1 : ℝ) = (fun t : ℝ => x-t) '' Ici (x+1) := by
    ext y
    constructor
    · intro hy
      exact ⟨x-y, show x+1 ≤ x-y by linarith [show y ≤ -1 from hy], by ring⟩
    · rintro ⟨t, ht, rfl⟩
      change x-t ≤ -1
      linarith [show x+1 ≤ t from ht]
  have hp : Ici (1 : ℝ) = (fun t : ℝ => x+t) '' Ici (1-x) := by
    ext y
    constructor
    · intro hy
      exact ⟨y-x, show 1-x ≤ y-x by linarith [show 1 ≤ y from hy], by ring⟩
    · rintro ⟨t, ht, rfl⟩
      change 1 ≤ x+t
      linarith [show 1-x ≤ t from ht]
  have hDm (t : ℝ) : HasDerivWithinAt (fun t : ℝ => x-t) (-1) (Ici (x+1)) t := by
    simpa using ((hasDerivAt_id t).const_sub x).hasDerivWithinAt
  have hDp (t : ℝ) : HasDerivWithinAt (fun t : ℝ => x+t) 1 (Ici (1-x)) t := by
    simpa using ((hasDerivAt_id t).const_add x).hasDerivWithinAt
  have hmmeas : MeasurableSet (Ici (x+1)) := measurableSet_Ici
  have hpmeas : MeasurableSet (Ici (1-x)) := measurableSet_Ici
  have him : InjOn (fun t : ℝ => x-t) (Ici (x+1)) := by intro a _ b _ he; linarith
  have hip : InjOn (fun t : ℝ => x+t) (Ici (1-x)) := by intro a _ b _ he; linarith
  have hfm : (fun t : ℝ => |(-1 : ℝ)| • f (x-t)) = (fun t : ℝ => (t^2)⁻¹) := by
    funext t
    simp [f]
  have hfp : (fun t : ℝ => |(1 : ℝ)| • f (x+t)) = (fun t : ℝ => (t^2)⁻¹) := by
    funext t
    simp [f, show x-(x+t) = -t by ring]
  obtain ⟨hm_i, hm_val⟩ := inv_sq_integral (show 0 < x+1 by linarith [hx.1])
  obtain ⟨hp_i, hp_val⟩ := inv_sq_integral (show 0 < 1-x by linarith [hx.2])
  have him' : IntegrableOn f (Iic (-1)) := by
    rw [hm, integrableOn_image_iff_integrableOn_abs_deriv_smul hmmeas (fun t _ => hDm t) him, hfm]
    exact hm_i
  have hip' : IntegrableOn f (Ici 1) := by
    rw [hp, integrableOn_image_iff_integrableOn_abs_deriv_smul hpmeas (fun t _ => hDp t) hip, hfp]
    exact hp_i
  have hparts : intervalᶜ = Iic (-1 : ℝ) ∪ Ici 1 := by
    ext z
    constructor
    · intro hz
      change ¬ (-1 < z ∧ z < 1) at hz
      rcases not_and_or.mp hz with hl | hr
      · exact Or.inl (le_of_not_gt hl)
      · exact Or.inr (le_of_not_gt hr)
    · intro hz hi
      exact hz.elim (fun h => hi.1.not_ge h) (fun h => hi.2.not_ge h)
  change IntegrableOn f _ ∧ (∫ y in _, f y) = _
  rw [hparts]
  refine ⟨him'.union hip', ?_⟩
  have hdis : Disjoint (Iic (-1 : ℝ)) (Ici 1) := by
    refine Set.disjoint_left.mpr ?_
    intro z h hz
    linarith [show z ≤ -1 from h, show 1 ≤ z from hz]
  rw [setIntegral_union hdis measurableSet_Ici him' hip', hm, hp,
    integral_image_eq_integral_abs_deriv_smul hmmeas (fun t _ => hDm t) him f,
    integral_image_eq_integral_abs_deriv_smul hpmeas (fun t _ => hDp t) hip f,
    hfm, hfp, hm_val, hp_val]
  have hne₁ : x+1 ≠ 0 := by linarith [hx.1]
  have hne₂ : 1-x ≠ 0 := by linarith [hx.2]
  have hne₃ : 1-x^2 ≠ 0 := by rw [show 1-x^2=(x+1)*(1-x) by ring]; exact mul_ne_zero hne₁ hne₂
  field_simp [hne₁, hne₂, hne₃]
  ring

private noncomputable abbrev vol2 : Measure (ℝ × ℝ) := volume.prod volume

private noncomputable def formKernel (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) * (g z.1 - g z.2) / (z.1 - z.2)^2

private theorem formKernel_swap (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    formKernel f g z.swap = formKernel f g z := by
  unfold formKernel
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub (f z.1), ← neg_sub (g z.1), ← neg_sub z.1, neg_mul_neg, neg_sq]

private theorem exterior_pair {f g : ℝ → ℝ}
    (hf : ∀ x ∉ interval, f x = 0) (hg : ∀ x ∉ interval, g x = 0)
    (hi : IntegrableOn (formKernel f g) (interval ×ˢ intervalᶜ) vol2) :
    IntegrableOn (fun x => f x * g x * (2/(1-x^2))) interval ∧
      (∫ z in interval ×ˢ intervalᶜ, formKernel f g z ∂vol2) =
        ∫ x in interval, f x * g x * (2/(1-x^2)) := by
  have hval : EqOn (fun x => ∫ y in intervalᶜ, formKernel f g (x,y))
      (fun x => f x * g x * (2/(1-x^2))) interval := by
    intro x hx
    have heq : EqOn (fun y => formKernel f g (x,y))
        (fun y => (f x * g x) * ((x-y)^2)⁻¹) intervalᶜ := by
      intro y hy
      simp [formKernel, hf y hy, hg y hy, div_eq_mul_inv]
    change (∫ y in intervalᶜ, formKernel f g (x,y)) = f x * g x * (2/(1-x^2))
    have hm : MeasurableSet intervalᶜ := measurableSet_Ioo.compl
    exact (setIntegral_congr_fun (μ := volume) hm heq).trans
      (by rw [integral_const_mul, (exterior_kernel hx).2])
  refine ⟨?_, (setIntegral_prod _ hi).trans (setIntegral_congr_fun measurableSet_Ioo hval)⟩
  apply (integrableOn_congr_fun hval measurableSet_Ioo).mp
  rw [IntegrableOn, vol2, ← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

private theorem formKernel_partition (f g : ℝ → ℝ)
    (hf : ∀ x ∉ interval, f x = 0) (_hg : ∀ x ∉ interval, g x = 0)
    (hi : Integrable (formKernel f g) vol2) :
    (∫ z, formKernel f g z ∂vol2) =
      (∫ z in interval ×ˢ interval, formKernel f g z ∂vol2) +
      2 * ∫ z in interval ×ˢ intervalᶜ, formKernel f g z ∂vol2 := by
  let k := formKernel f g
  let A := interval
  let B := intervalᶜ
  have hmA : MeasurableSet A := measurableSet_Ioo
  have hmB : MeasurableSet B := hmA.compl
  have he (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ z in s ×ˢ (univ : Set ℝ), k z ∂vol2) =
        (∫ z in s ×ˢ A, k z ∂vol2) + ∫ z in s ×ˢ B, k z ∂vol2 := by
    have hd : Disjoint (s ×ˢ A) (s ×ˢ B) :=
      Set.disjoint_left.mpr (fun z h₁ h₂ => h₂.2 h₁.2)
    rw [← setIntegral_union hd (hs.prod hmB) hi.integrableOn hi.integrableOn,
      ← Set.prod_union, show A ∪ B = univ from union_compl_self _]
  have he' : (∫ z, k z ∂vol2) = (∫ z in A ×ˢ (univ : Set ℝ), k z ∂vol2) +
      ∫ z in B ×ˢ (univ : Set ℝ), k z ∂vol2 := by
    have hd : Disjoint (A ×ˢ (univ : Set ℝ)) (B ×ˢ (univ : Set ℝ)) :=
      Set.disjoint_left.mpr (fun z h₁ h₂ => h₂.1 h₁.1)
    rw [← setIntegral_union hd (hmB.prod MeasurableSet.univ) hi.integrableOn hi.integrableOn,
      ← Set.union_prod, show A ∪ B = univ from union_compl_self _, univ_prod_univ, Measure.restrict_univ]
  rw [he', he A hmA, he B hmB]
  have hswap : (∫ z in B ×ˢ A, k z ∂vol2) = ∫ z in A ×ˢ B, k z ∂vol2 := by
    simpa only [k, formKernel_swap] using setIntegral_prod_swap A B k
  have hzero : (∫ z in B ×ˢ B, k z ∂vol2) = 0 := by
    rw [← integral_zero (α := ℝ × ℝ) (G := ℝ) (μ := vol2.restrict (B ×ˢ B))]
    apply setIntegral_congr_fun (hmB.prod hmB)
    intro z hz
    simp [k, formKernel, hf z.1 hz.1, hf z.2 hz.2]
  rw [hswap, hzero]
  ring

/-- Decomposition of the zero-extension form into the interior and the
two equal exterior terms. Used with the matching mass of the image kernels. -/
theorem zero_energy_split {f : ℝ → ℝ} (hf : IsFormDomain f)
    (hz : ∀ x ∉ interval, f x = 0) :
    IntegrableOn (fun x => f x^2*(2/(1-x^2))) interval ∧
      energy f f = ((∫ z, (f z.1-f z.2)^2/(z.1-z.2)^2 ∂ιmeasure₂) +
        2*(∫ x in interval, f x^2*(2/(1-x^2))))/(2*Real.pi) := by
  have H : Integrable (formKernel f f) vol2 := by
    have H := hf.2.2
    change Integrable (fun z : ℝ × ℝ => (f z.1-f z.2)^2/(z.1-z.2)^2) vol2 at H
    exact H.congr (Eventually.of_forall (fun z => by simp only [formKernel, pow_two]))
  obtain ⟨hI,hExt⟩ := exterior_pair hz hz H.integrableOn
  have hP := formKernel_partition f f hz hz H
  rw [hExt] at hP
  unfold energy
  change _ ∧ (∫ z, formKernel f f z ∂vol2) / (2*Real.pi) = _
  rw [hP]
  have hEq : (∫ z in interval ×ˢ interval, formKernel f f z ∂vol2) =
      ∫ z, (f z.1-f z.2)^2/(z.1-z.2)^2 ∂ιmeasure₂ := by
    rw [vol2, ← Measure.prod_restrict]
    simp only [formKernel, ← pow_two]
  exact ⟨by simpa only [← pow_two] using hI, by rw [hEq]; simp only [pow_two]⟩

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval

/-- Energy per unit mass of the even (σ = 1) or odd (σ = -1) reflected
periodic extension, expressed by its translated and reflected images. -/
noncomputable def imageExtensionEnergy (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ((∫ z, (f z.1-f z.2)^2/(z.1-z.2)^2 ∂ιmeasure₂) +
   (∫ z, (f z.1-f z.2)^2*translatedSquareImages z.1 z.2 +
     (f z.1-σ*f z.2)^2*reflectedSquareImages z.1 z.2 ∂ιmeasure₂))/(2*Real.pi)

private theorem imageWeighted_integral {f : ℝ → ℝ} (hm : Measurable f)
    (hW : IntegrableOn (fun x => f x^2*(2/(1-x^2))) interval) :
    (∫ z : ℝ × ℝ, f z.1^2 * imageOutside z.1 z.2 ∂ιmeasure₂) =
      ∫ x in interval, f x^2*(2/(1-x^2)) := by
  rw [integral_prod _ (image_square_weighted_integrable hm hW)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change (∫ y, f x^2*imageOutside x y ∂ιmeasure) = _
  rw [integral_const_mul, (imageOutside_row hx).2]

private theorem imageCrossCombo_integrable (σ : ℝ) (hσ : |σ| ≤ 1) {f : ℝ → ℝ}
    (hm : Measurable f) (hW : IntegrableOn (fun x => f x^2 * (2/(1-x^2))) interval) :
    Integrable (fun z : ℝ × ℝ => f z.1*f z.2 *
      (translatedSquareImages z.1 z.2 + σ*reflectedSquareImages z.1 z.2)) ιmeasure₂ := by
  have ht : Measurable (fun z : ℝ × ℝ => translatedSquareImages z.1 z.2) := by
    unfold translatedSquareImages
    exact Measurable.tsum (fun _ => by fun_prop)
  have hr : Measurable (fun z : ℝ × ℝ => reflectedSquareImages z.1 z.2) := by
    unfold reflectedSquareImages
    exact Measurable.tsum (fun _ => by fun_prop)
  have hM : Measurable (fun z : ℝ × ℝ => f z.1*f z.2 *
      (translatedSquareImages z.1 z.2 + σ*reflectedSquareImages z.1 z.2)) :=
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul (ht.add (measurable_const.mul hr))
  refine (image_cross_integrable hm hW).mono' hM.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hA : 0 ≤ translatedSquareImages z.1 z.2 := tsum_nonneg (fun _ => by positivity)
  have hR : 0 ≤ reflectedSquareImages z.1 z.2 := tsum_nonneg (fun _ => by positivity)
  calc
    _ ≤ |translatedSquareImages z.1 z.2| + |σ*reflectedSquareImages z.1 z.2| := abs_add_le _ _
    _ ≤ imageOutside z.1 z.2 := by
      rw [abs_mul, abs_of_nonneg hA, abs_of_nonneg hR, imageOutside]
      exact add_le_add le_rfl (mul_le_of_le_one_left hR hσ)

private theorem imageExtensionEnergy_expansion {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hm : Measurable f)
    (hW : IntegrableOn (fun x => f x^2*(2/(1-x^2))) interval) :
    Integrable (fun z : ℝ × ℝ => (f z.1-f z.2)^2*translatedSquareImages z.1 z.2 +
      (f z.1-σ*f z.2)^2*reflectedSquareImages z.1 z.2) ιmeasure₂ ∧
    (∫ z : ℝ × ℝ, (f z.1-f z.2)^2*translatedSquareImages z.1 z.2 +
      (f z.1-σ*f z.2)^2*reflectedSquareImages z.1 z.2 ∂ιmeasure₂) =
      2*(∫ x in interval, f x^2*(2/(1-x^2))) -
      2*(∫ z : ℝ × ℝ, f z.1*f z.2 *
        (translatedSquareImages z.1 z.2+σ*reflectedSquareImages z.1 z.2) ∂ιmeasure₂) := by
  let G₁ := fun z : ℝ × ℝ => f z.1^2*imageOutside z.1 z.2
  let G₂ := fun z : ℝ × ℝ => f z.2^2*imageOutside z.1 z.2
  let G₃ := fun z : ℝ × ℝ => f z.1*f z.2 * (translatedSquareImages z.1 z.2 + σ*reflectedSquareImages z.1 z.2)
  have hI₁ : Integrable G₁ ιmeasure₂ := image_square_weighted_integrable hm hW
  have hEq : G₁ ∘ Prod.swap = G₂ := by
    funext z
    change f z.2^2*imageOutside z.2 z.1 = f z.2^2*imageOutside z.1 z.2
    rw [imageOutside_symm]
  have hI₂ : Integrable G₂ ιmeasure₂ := hEq ▸ hI₁.swap
  have hI₃ : Integrable G₃ ιmeasure₂ :=
    imageCrossCombo_integrable σ (by rcases hσ with rfl|rfl <;> norm_num) hm hW
  have hE (z : ℝ × ℝ) : (f z.1-f z.2)^2*translatedSquareImages z.1 z.2 +
      (f z.1-σ*f z.2)^2*reflectedSquareImages z.1 z.2 =
      (G₁+G₂) z-2*G₃ z := by
    have H : σ^2 = 1 := by rcases hσ with rfl|rfl <;> norm_num
    dsimp [G₁,G₂,G₃,imageOutside]
    ring_nf
    rw [H]
    ring
  have hh : (∫ z, G₂ z ∂ιmeasure₂) = ∫ z, G₁ z ∂ιmeasure₂ := by
    simpa only [← hEq, Function.comp_apply] using integral_prod_swap (μ := ιmeasure) (ν := ιmeasure) G₁
  refine ⟨((hI₁.add hI₂).sub (hI₃.const_mul 2)).congr (Eventually.of_forall (fun z => (hE z).symm)),?_⟩
  simp_rw [hE]
  rw [integral_sub (hI₁.add hI₂) (hI₃.const_mul 2)]
  have H := integral_add hI₁ hI₂
  change (∫ z, (G₁+G₂) z ∂ιmeasure₂) = (∫ z, G₁ z ∂ιmeasure₂)+(∫ z, G₂ z ∂ιmeasure₂) at H
  rw [H, integral_const_mul, hh]
  change ((∫ z, f z.1^2 * imageOutside z.1 z.2 ∂ιmeasure₂) +
      (∫ z, f z.1^2 * imageOutside z.1 z.2 ∂ιmeasure₂)) - _ = _
  rw [imageWeighted_integral hm hW]
  unfold G₃
  ring

/-- Exact error formula between the original form and either image extension. -/
theorem imageExtensionEnergy_difference {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hm : Measurable f) (hf : IsFormDomain f)
    (hz : ∀ x ∉ interval, f x = 0) :
    energy f f - imageExtensionEnergy σ f =
      (∫ z : ℝ × ℝ, f z.1*f z.2 *
        (translatedSquareImages z.1 z.2 + σ*reflectedSquareImages z.1 z.2) ∂ιmeasure₂)/Real.pi := by
  obtain ⟨hW,hE⟩ := zero_energy_split hf hz
  rw [hE, imageExtensionEnergy, (imageExtensionEnergy_expansion hσ hm hW).2]
  ring

/-- The non-strict comparison on both sides, before identifying the image
extensions with the periodic Fourier energies. -/
theorem imageExtensionEnergy_bracket {f : ℝ → ℝ} (hm : Measurable f)
    (hf : IsFormDomain f) (hz : ∀ x ∉ interval, f x = 0) :
    imageExtensionEnergy 1 f ≤ energy f f ∧ energy f f ≤ imageExtensionEnergy (-1) f := by
  have hW := (zero_energy_split hf hz).1
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict interval) := ⟨by simp [interval]⟩
  have hF : IntegrableOn f interval :=
    ((hf.1 : MemLp f 2 volume).restrict interval).integrable (by norm_num)
  have hn := inverseSquare_comparison_positive 1 (by norm_num) hm hF hW
  have hd := inverseSquare_comparison_positive (-1) (by norm_num) hm hF hW
  constructor
  · rw [← sub_nonneg, imageExtensionEnergy_difference (Or.inl rfl) hm hf hz]
    simp only [one_mul] at hn ⊢
    simp_rw [add_comm (translatedSquareImages _ _)]
    exact div_nonneg hn Real.pi_pos.le
  · rw [← sub_nonpos, imageExtensionEnergy_difference (Or.inr rfl) hm hf hz]
    apply div_nonpos_of_nonpos_of_nonneg _ Real.pi_pos.le
    have H (z : ℝ × ℝ) : f z.1*f z.2*(translatedSquareImages z.1 z.2 + -1*reflectedSquareImages z.1 z.2) =
      -(f z.1*f z.2*(reflectedSquareImages z.1 z.2 + -1*translatedSquareImages z.1 z.2)) := by ring
    simp_rw [H, integral_neg]
    exact neg_nonpos.mpr hd

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open scoped ENNReal NNReal Real

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private abbrev Period4 := AddCircle (4:ℝ)

private noncomputable abbrev period4Haar : Measure Period4 := haarAddCircle

private theorem fourier_add_arg (n : ℤ) (x y : Period4) :
    (fourier n) (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

/-- Translation on the period-four circle multiplies Fourier coefficients by
the corresponding character. This proof works for arbitrary measurable
representatives and does not use pointwise Fourier series convergence. -/
theorem period4_translate_coeff (f : Period4 → ℂ) (z : Period4) (n : ℤ) :
    fourierCoeff (fun x => f (x+z)) n = fourier n z*fourierCoeff f n := by
  let g := fun x : Period4 => fourier (-n) (x-z)*f x
  have H := integral_add_right_eq_self (μ := period4Haar) g z
  have he (x : Period4) : g (x+z) = fourier (-n) x*f (x+z) := by
    simp [g]
  simp_rw [he] at H
  simp only [fourierCoeff, smul_eq_mul]
  change (∫ x, fourier (-n) x*f (x+z) ∂period4Haar) = _
  rw [H]
  have h (x : Period4) : g x = fourier n z * (fourier (-n) x * f x) := by
    unfold g
    rw [sub_eq_add_neg, fourier_add_arg, fourier_apply (n := -n) (x := -z), neg_zsmul, smul_neg,
      neg_neg, ← fourier_apply]
    ring
  simp_rw [h, integral_const_mul]

private theorem period4_translate_memLp {f : Period4 → ℂ} (hf : MemLp f 2 period4Haar)
    (z : Period4) : MemLp (fun x => f (x+z)) 2 period4Haar :=
  hf.comp_measurePreserving (measurePreserving_add_right period4Haar z)

/-- Parseval for a translated difference. Integrating this nonnegative
series against the inverse-square kernel gives the period-four form. -/
theorem period4_translate_parseval {f : Period4 → ℂ} (hf : MemLp f 2 period4Haar) (z : Period4) :
    HasSum (fun n : ℤ => ‖fourier n z-1‖^2 * ‖fourierCoeff f n‖^2)
      (∫ x : Period4, ‖f (x+z)-f x‖^2 ∂period4Haar) := by
  let d := fun x : Period4 => f (x+z)-f x
  have hM := period4_translate_memLp hf z
  have hd : MemLp d 2 period4Haar := hM.sub hf
  let D := hd.toLp d
  have heq : (fun x => D x) =ᵐ[period4Haar] d := hd.coeFn_toLp
  have H := hasSum_sq_fourierCoeff D
  have HI : (∫ x : Period4, ‖D x‖^2 ∂period4Haar) = ∫ x : Period4, ‖d x‖^2 ∂period4Haar :=
    integral_congr_ae (heq.fun_comp (fun a : ℂ => ‖a‖^2))
  rw [HI] at H
  have hb (n : ℤ) : fourierCoeff d n = (fourier n z-1)*fourierCoeff f n := by
    have i₁ := (hM.integrable (by norm_num)).fourier_smul (-n)
    have i₂ := (hf.integrable (by norm_num)).fourier_smul (-n)
    have e (x : Period4) : fourier (-n) x • d x =
        fourier (-n) x • f (x+z) - fourier (-n) x • f x := by exact smul_sub _ _ _
    calc
      _ = fourierCoeff (fun x => f (x+z)) n-fourierCoeff f n := by
        simp only [fourierCoeff, e, integral_sub i₁ i₂]
      _ = _ := by rw [period4_translate_coeff, sub_mul, one_mul]
  have Hn (n : ℤ) : ‖fourierCoeff D n‖^2 = ‖fourier n z-1‖^2 * ‖fourierCoeff f n‖^2 := by
    rw [fourierCoeff_congr_ae heq, hb, norm_mul, mul_pow]
  simpa only [Hn] using H

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open scoped ENNReal NNReal Real

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

noncomputable def period4Energy (f : Period4 → ℂ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ENNReal.ofReal ((∫ x : Period4, ‖f (x+(t:Period4))-f x‖^2 ∂period4Haar) /
    (2*Real.pi*t^2))

private theorem period4_fourier_norm_sub (n : ℤ) (t : ℝ) :
    ‖fourier n (t:Period4) - 1‖^2 = 2*(1-Real.cos (((n:ℝ)*Real.pi/2)*t)) := by
  let a := (n:ℝ)*Real.pi/2
  have he : (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(t:ℂ))/((4:ℝ):ℂ) =
      Complex.I*((a*t:ℝ):ℂ) := by
    unfold a
    push_cast
    ring
  rw [fourier_coe_apply, he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs, mul_pow]
  have hc := Real.cos_two_mul (a*t/2)
  rw [show 2*(a*t/2) = a*t by ring] at hc
  change 2^2*Real.sin (a*t/2)^2 = 2*(1-Real.cos (a*t))
  rw [hc]
  have h := Real.sin_sq_add_cos_sq (a*t/2)
  nlinarith only [h]

/-- Diagonalization of the period-four half-Laplacian in the Haar-normalized
Fourier basis. The extended-real formulation also covers infinite energy. -/
theorem period4Energy_eq_fourier {f : Period4 → ℂ} (hf : MemLp f 2 period4Haar) :
    period4Energy f =
      ∑' n : ℤ, ENNReal.ofReal (|(n:ℝ)| *Real.pi/2*‖fourierCoeff f n‖^2) := by
  let q := fun (n : ℤ) (t : ℝ) =>
    (‖fourierCoeff f n‖^2/Real.pi)*((1-Real.cos (((n:ℝ)*Real.pi/2)*t))/t^2)
  have qnn (n : ℤ) (t : ℝ) : 0 ≤ q n t := by
    exact mul_nonneg (by positivity)
      (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))
  have hL (n : ℤ) : Integrable (q n) :=
    (cosineKernel_integral ((n:ℝ)*Real.pi/2)).1.const_mul _
  have hV (n : ℤ) : (∫ t, q n t) = |(n:ℝ)| *Real.pi/2*‖fourierCoeff f n‖^2 := by
    change (∫ t : ℝ, (‖fourierCoeff f n‖^2/Real.pi)*((1-Real.cos (((n:ℝ)*Real.pi/2)*t))/t^2)) = _
    rw [integral_const_mul, (cosineKernel_integral ((n:ℝ)*Real.pi/2)).2, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    field_simp [Real.pi_ne_zero]
  have hSum (t : ℝ) :
      HasSum (fun n => q n t) ((∫ x : Period4, ‖f (x+(t:Period4))-f x‖^2 ∂period4Haar) /
        (2*Real.pi*t^2)) := by
    apply ((period4_translate_parseval hf (t:Period4)).div_const _).congr_fun
    intro n
    rw [period4_fourier_norm_sub]
    by_cases ht : t = 0
    · simp [ht,q]
    · dsimp [q]
      field_simp [Real.pi_ne_zero,ht]
  unfold period4Energy
  calc
    _ = ∫⁻ t : ℝ, ∑' n : ℤ, ENNReal.ofReal (q n t) := by
      apply lintegral_congr
      intro t
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => qnn n t) (hSum t).summable, (hSum t).tsum_eq]
    _ = ∑' n : ℤ, ∫⁻ t : ℝ, ENNReal.ofReal (q n t) := by
      apply lintegral_tsum
      intro n
      apply Measurable.aemeasurable
      apply ENNReal.measurable_ofReal.comp
      unfold q
      fun_prop
    _ = _ := by
      apply tsum_congr
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hL n) (Eventually.of_forall (qnn n)), hV]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private noncomputable def foldedSegment (σ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℂ :=
  if 0 ≤ s then (f (s-1):ℂ) else ((σ*f (-s-1):ℝ):ℂ)

/-- Extend by even or odd reflection, with the original interval identified
with the positive half of the period-four circle by (s=x+1). -/
noncomputable def periodicExtension (σ : ℝ) (f : ℝ → ℝ) : Period4 → ℂ :=
  AddCircle.liftIco (4:ℝ) (-2) (foldedSegment σ f)

theorem periodicExtension_measurable (σ : ℝ) {f : ℝ → ℝ} (hm : Measurable f) :
    Measurable (periodicExtension σ f) := by
  have H : Measurable (foldedSegment σ f) := by
    unfold foldedSegment
    exact Measurable.ite (measurableSet_Ici (a := (0:ℝ)))
      (Complex.continuous_ofReal.measurable.comp (hm.comp (by fun_prop)))
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hm.comp (by fun_prop))))
  change Measurable ((foldedSegment σ f) ∘ Subtype.val ∘ AddCircle.measurableEquivIco (4:ℝ) (-2))
  exact H.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (4:ℝ) (-2)).measurable)

private theorem periodicExtension_fundamental {σ : ℝ} {f : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ico (-2 : ℝ) 2) :
    periodicExtension σ f (s:Period4) = foldedSegment σ f s := by
  apply AddCircle.liftIco_coe_apply
  simpa only [show (-2:ℝ)+4=2 by norm_num] using hs

theorem periodicExtension_on_interval (σ : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ interval) :
    periodicExtension σ f ((x+1:ℝ):Period4) = (f x:ℂ) := by
  have hx' : 0 < x+1 := by linarith [hx.1]
  rw [periodicExtension_fundamental ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    foldedSegment, if_pos hx'.le, add_sub_cancel_right]

theorem periodicExtension_on_reflected_interval (σ : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ interval) :
    periodicExtension σ f ((-(x+1):ℝ):Period4) = ((σ*f x:ℝ):ℂ) := by
  have hx' : -(x+1) < 0 := by linarith [hx.1]
  rw [periodicExtension_fundamental ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    foldedSegment, if_neg (not_le_of_gt hx'), neg_neg, add_sub_cancel_right]

private theorem coe_period4_add_shift (s : ℝ) (k : ℤ) :
    ((s+4*(k:ℝ):ℝ):Period4) = (s:Period4) := by
  rw [mul_comm 4, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

theorem periodicExtension_on_translated_cell (σ : ℝ) (f : ℝ → ℝ) (k : ℤ)
    {x : ℝ} (hx : x ∈ interval) :
    periodicExtension σ f ((x+1+4*(k:ℝ):ℝ):Period4) = (f x:ℂ) := by
  rw [coe_period4_add_shift, periodicExtension_on_interval σ f hx]

theorem periodicExtension_on_reflected_cell (σ : ℝ) (f : ℝ → ℝ) (k : ℤ)
    {x : ℝ} (hx : x ∈ interval) :
    periodicExtension σ f ((-(x+1)+4*(k:ℝ):ℝ):Period4) = ((σ*f x:ℝ):ℂ) := by
  rw [coe_period4_add_shift, periodicExtension_on_reflected_interval σ f hx]

theorem periodicExtension_memLp (σ : ℝ) (hσ : |σ| ≤ 1) {f : ℝ → ℝ} (hm : Measurable f)
    {B : ℝ} (_hB : 0 ≤ B) (hf : ∀ x : ℝ, ‖f x‖ ≤ B) :
    MemLp (periodicExtension σ f) 2 period4Haar := by
  apply MemLp.mono_exponent (q := ∞) _ (by simp)
  refine memLp_top_of_bound (periodicExtension_measurable σ hm).aestronglyMeasurable B
    (Eventually.of_forall fun z => ?_)
  let s := AddCircle.measurableEquivIco (4:ℝ) (-2) z
  change ‖foldedSegment σ f s‖ ≤ B
  unfold foldedSegment
  split_ifs
  · rw [Complex.norm_real]
    exact hf _
  · rw [Complex.norm_real, norm_mul, Real.norm_eq_abs σ]
    exact (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans (by simpa only [one_mul] using hf (-↑s-1))

theorem periodicExtension_representative (σ : ℝ) (f : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Ico (-2 : ℝ) 2) :
    periodicExtension σ f (s:Period4) =
      if 0 ≤ s then (f (s-1):ℂ) else ((σ*f (-s-1):ℝ):ℂ) :=
  periodicExtension_fundamental hs

theorem periodicExtension_add (σ : ℝ) (f g : ℝ → ℝ) :
    periodicExtension σ (f+g) = periodicExtension σ f + periodicExtension σ g := by
  funext z
  simp only [periodicExtension, AddCircle.liftIco, Function.comp_apply, Set.domRestrict_apply, foldedSegment, Pi.add_apply]
  split <;> push_cast <;> ring

theorem periodicExtension_smul (σ a : ℝ) (f : ℝ → ℝ) :
    periodicExtension σ (a • f) = fun z => (a:ℂ)*periodicExtension σ f z := by
  funext z
  simp only [periodicExtension, AddCircle.liftIco, Function.comp_apply, Set.domRestrict_apply, foldedSegment, Pi.smul_apply, smul_eq_mul]
  split <;> push_cast <;> ring

@[simp] theorem periodicExtension_zero (σ : ℝ) : periodicExtension σ 0 = 0 := by
  have H := periodicExtension_smul σ 0 (0:ℝ → ℝ)
  funext z
  simpa only [zero_smul, ofReal_zero, zero_mul, Pi.zero_apply] using congrFun H z

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

theorem periodicExtension_reflection {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hf : ∀ x ∉ interval, f x = 0) (z : Period4) :
    periodicExtension σ f (-z) = (σ:ℂ)*periodicExtension σ f z := by
  let s := AddCircle.equivIco (4:ℝ) (-2) z
  have Hs : ((s:ℝ):Period4) = z := (AddCircle.equivIco (4:ℝ) (-2)).symm_apply_apply z
  have hI : (s:ℝ) ∈ Ico (-2:ℝ) 2 := by
    simpa only [show (-2:ℝ)+4=2 by norm_num] using s.property
  have h₂ : (s:ℝ) < 2 := hI.2
  have h₁ : -2 ≤ (s:ℝ) := hI.1
  have hl : f (-1) = 0 := hf _ (by simp [interval])
  have hr : f 1 = 0 := hf _ (by simp [interval])
  rw [← Hs, ← AddCircle.coe_neg, periodicExtension_fundamental hI]
  by_cases hs : (s:ℝ) = -2
  · have H : ((-(s:ℝ)):Period4) = ((s:ℝ):Period4) := by
      rw [← AddCircle.coe_neg, hs, show -(-2:ℝ) = -2+4 by norm_num, AddCircle.coe_add_period]
    rw [← AddCircle.coe_neg] at H
    rw [H, periodicExtension_fundamental hI]
    norm_num [foldedSegment, hs, hr]
  have ht : -(s:ℝ) ∈ Ico (-2:ℝ) 2 :=
    ⟨by linarith, by linarith [lt_of_le_of_ne h₁ (Ne.symm hs)]⟩
  rw [periodicExtension_fundamental ht]
  rcases lt_trichotomy (s:ℝ) 0 with h|h|h
  · have hp : 0 ≤ -(s:ℝ) := neg_nonneg.mpr h.le
    rw [foldedSegment, if_pos hp, foldedSegment, if_neg (not_le_of_gt h), Complex.ofReal_mul]
    rcases hσ with rfl|rfl <;> simp
  · simp [foldedSegment, h, hl]
  · have hn : ¬ 0 ≤ -(s:ℝ) := not_le_of_gt (neg_neg_of_pos h)
    rw [foldedSegment, if_neg hn, foldedSegment, if_pos h.le, neg_neg, Complex.ofReal_mul]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval

/-- Decompose the real line into the positive and negative half-cells of
the period-four fundamental interval. Endpoints are Lebesgue null. -/
theorem lintegral_period4_cells (g : ℝ → ℝ≥0∞) :
    (∫⁻ s : ℝ, g s) =
      ∑' k : ℤ, ((∫⁻ s in Ioo (4*(k:ℝ)) (4*(k:ℝ)+2), g s) +
        (∫⁻ s in Ioo (4*(k:ℝ)-2) (4*(k:ℝ)), g s)) := by
  let C := fun k : ℤ => Ico (4*(k:ℝ)-2) (4*(k:ℝ)+2)
  have hC : (⋃ k, C k) = univ := by
    refine eq_univ_of_forall fun s => ?_
    let k := ⌊(s+2)/4⌋
    have hl := Int.floor_le ((s+2)/4)
    have hu := Int.lt_floor_add_one ((s+2)/4)
    change (k:ℝ) ≤ (s+2)/4 at hl
    change (s+2)/4 < (k:ℝ)+1 at hu
    exact mem_iUnion.mpr ⟨k,by change 4*(k:ℝ)-2 ≤ s ∧ s < 4*(k:ℝ)+2; constructor <;> linarith⟩
  have hd : Pairwise (fun k l => Disjoint (C k) (C l)) := by
    intro k l h
    apply disjoint_left.mpr
    intro s hs ht
    rcases lt_or_gt_of_ne h with hk|hl
    · have hkl : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk
      linarith [hs.2,ht.1]
    · have hlk : (l:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hl
      linarith [ht.2,hs.1]
  calc
    _ = ∫⁻ s in (⋃ k, C k), g s := by rw [hC, Measure.restrict_univ]
    _ = ∑' k : ℤ, ∫⁻ s in C k, g s := lintegral_iUnion (fun _ => measurableSet_Ico) hd _
    _ = _ := by
      apply tsum_congr
      intro k
      let a := 4*(k:ℝ)
      have hd' : Disjoint (Ico a (a+2)) (Ico (a-2) a) := by
        apply disjoint_left.mpr
        intro s hs ht
        exact (not_lt_of_ge hs.1) ht.2
      have hU : Ico a (a+2) ∪ Ico (a-2) a = C k := by
        rw [union_comm, Ico_union_Ico_eq_Ico (by linarith : a-2 ≤ a) (by linarith : a ≤ a+2)]
      change _ = (∫⁻ s in Ioo a (a+2),g s)+(∫⁻ s in Ioo (a-2) a,g s)
      rw [restrict_Ioo_eq_restrict_Ico, restrict_Ioo_eq_restrict_Ico, ← hU,
        lintegral_union measurableSet_Ico hd']

/-- The two affine changes of variable in the half-cell decomposition. -/
theorem lintegral_period4_fold (g : ℝ → ℝ≥0∞) :
    (∫⁻ s : ℝ, g s) =
      ∑' k : ℤ, ((∫⁻ y in interval, g (y+1+4*(k:ℝ))) +
        (∫⁻ y in interval, g (-(y+1)+4*(k:ℝ)))) := by
  rw [lintegral_period4_cells]
  apply tsum_congr
  intro k
  let a := 4*(k:ℝ)
  have he₁ : (fun y : ℝ => y+1+a) '' interval = Ioo a (a+2) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · intro hy
      exact ⟨y-1-a,⟨by linarith [hy.1],by linarith [hy.2]⟩,by ring⟩
  have he₂ : (fun y : ℝ => -(y+1)+a) '' interval = Ioo (a-2) a := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    · intro hy
      exact ⟨a-y-1,⟨by linarith [hy.2],by linarith [hy.1]⟩,by ring⟩
  have hd₁ (x : ℝ) : HasDerivWithinAt (fun y : ℝ => y+1+a) 1 interval x :=
    (((hasDerivAt_id' x).add_const 1).add_const a).hasDerivWithinAt
  have hd₂ (x : ℝ) : HasDerivWithinAt (fun y : ℝ => -(y+1)+a) (-1) interval x :=
    (((hasDerivAt_id' x).add_const 1).neg.add_const a).hasDerivWithinAt
  have hi₁ : InjOn (fun y : ℝ => y+1+a) interval := by intro x _ y _ h; linarith
  have hi₂ : InjOn (fun y : ℝ => -(y+1)+a) interval := by intro x _ y _ h; linarith
  have H₁ := lintegral_image_eq_lintegral_abs_deriv_mul
    (measurableSet_Ioo : MeasurableSet interval) (fun x _ => hd₁ x) hi₁ g
  have H₂ := lintegral_image_eq_lintegral_abs_deriv_mul
    (measurableSet_Ioo : MeasurableSet interval) (fun x _ => hd₂ x) hi₂ g
  change (∫⁻ y in (fun z : ℝ => z+1+a) '' interval, g y) = _ at H₁
  change (∫⁻ y in (fun z : ℝ => -(z+1)+a) '' interval, g y) = _ at H₂
  rw [he₁] at H₁
  rw [he₂] at H₂
  simpa only [a, interval, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using congrArg₂ (·+·) H₁ H₂

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

/-- Split the translated lattice kernel into the principal term and all other images. -/
theorem translated_int_images {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    (∑' k : ℤ, ENNReal.ofReal (((x-y-4*(k:ℝ))^2)⁻¹)) =
      ENNReal.ofReal (((x-y)^2)⁻¹+translatedSquareImages x y) := by
  let f := fun k : ℤ => ENNReal.ofReal (((x-y-4*(k:ℝ))^2)⁻¹)
  let a := fun j : ℕ => (((4*(j:ℝ)+4-(x-y))^2)⁻¹)
  let b := fun j : ℕ => (((4*(j:ℝ)+4+(x-y))^2)⁻¹)
  have ha : Summable a := by
    simpa only [a, add_sub_assoc] using summable_image_inverse_sq (b := 4-(x-y)) (by linarith [hx.2,hy.1])
  have hb : Summable b := by
    simpa only [b, add_assoc] using summable_image_inverse_sq (b := 4+(x-y)) (by linarith [hx.1,hy.2])
  have h₁ (j : ℕ) : f ((j:ℤ)+1) = ENNReal.ofReal (a j) := by
    unfold f a
    push_cast
    rw [show (x-y-4*((j:ℝ)+1)) = -(4*(j:ℝ)+4-(x-y)) by ring, neg_sq]
  have h₂ (j : ℕ) : f (-((j:ℤ)+1)) = ENNReal.ofReal (b j) := by
    unfold f b
    push_cast
    rw [show x-y-4*(-((j:ℝ)+1)) = 4*(j:ℝ)+4+(x-y) by ring]
  change (∑' k, f k) = _
  rw [tsum_of_add_one_of_neg_add_one ENNReal.summable ENNReal.summable]
  simp_rw [h₁,h₂]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold a; positivity) ha,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold b; positivity) hb]
  have h0 : f 0 = ENNReal.ofReal (((x-y)^2)⁻¹) := by simp [f]
  have hs : translatedSquareImages x y = (∑' j, a j)+(∑' j, b j) := ha.tsum_add hb
  rw [h0, hs, ENNReal.ofReal_add (by positivity) (add_nonneg (tsum_nonneg (fun _ => by unfold a; positivity))
    (tsum_nonneg (fun _ => by unfold b; positivity))),
    ENNReal.ofReal_add (tsum_nonneg (fun _ => by unfold a; positivity)) (tsum_nonneg (fun _ => by unfold b; positivity))]
  ac_rfl

/-- The reflected lattice has no principal term. -/
theorem reflected_int_images {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) :
    (∑' k : ℤ, ENNReal.ofReal (((x+y+2-4*(k:ℝ))^2)⁻¹)) =
      ENNReal.ofReal (reflectedSquareImages x y) := by
  let f := fun k : ℤ => ENNReal.ofReal (((x+y+2-4*(k:ℝ))^2)⁻¹)
  let g := fun k : ℤ => f (-k)
  let a := fun j : ℕ => (((4*(j:ℝ)+2-(x+y))^2)⁻¹)
  let b := fun j : ℕ => (((4*(j:ℝ)+2+(x+y))^2)⁻¹)
  have ha : Summable a := by
    simpa only [a, add_sub_assoc] using summable_image_inverse_sq (b := 2-(x+y)) (by linarith [hx.2,hy.2])
  have hb : Summable b := by
    simpa only [b, add_assoc] using summable_image_inverse_sq (b := 2+(x+y)) (by linarith [hx.1,hy.1])
  have h₁ (j : ℕ) : g (j:ℤ) = ENNReal.ofReal (b j) := by
    unfold g f b
    push_cast
    rw [show x+y+2-4*(-(j:ℝ)) = 4*(j:ℝ)+2+(x+y) by ring]
  have h₂ (j : ℕ) : g (-((j:ℤ)+1)) = ENNReal.ofReal (a j) := by
    unfold g f a
    push_cast
    rw [neg_neg]
    rw [show (x+y+2-4*((j:ℝ)+1)) = -(4*(j:ℝ)+2-(x+y)) by ring, neg_sq]
  change (∑' k, f k) = _
  have HE : (∑' k, g k) = ∑' k, f k := Equiv.tsum_eq (Equiv.neg ℤ) f
  rw [← HE, tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  simp_rw [h₁,h₂]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold a; positivity) ha,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold b; positivity) hb]
  have hs : reflectedSquareImages x y = (∑' j, a j)+(∑' j, b j) := ha.tsum_add hb
  rw [hs, ENNReal.ofReal_add (tsum_nonneg (fun _ => by unfold a; positivity))
      (tsum_nonneg (fun _ => by unfold b; positivity)), add_comm]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private noncomputable def periodicJumpKernel (F : Period4 → ℂ) (s u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖F (s:Period4)-F (u:Period4)‖^2/(s-u)^2)

/-- The interaction at an interior point with the whole reflected periodic
extension equals the principal kernel plus all translated and reflected images. -/
theorem periodicExtension_kernel_row (σ : ℝ) {f : ℝ → ℝ} (hm : Measurable f)
    {x : ℝ} (hx : x ∈ interval) :
    (∫⁻ s : ℝ, periodicJumpKernel (periodicExtension σ f) (x+1) s) =
      ∫⁻ y in interval, ENNReal.ofReal
        ((f x-f y)^2*(((x-y)^2)⁻¹+translatedSquareImages x y) +
          (f x-σ*f y)^2*reflectedSquareImages x y) := by
  let G := fun s : ℝ => periodicJumpKernel (periodicExtension σ f) (x+1) s
  let A := fun (k : ℤ) (y : ℝ) =>
    ENNReal.ofReal ((f x-f y)^2) * ENNReal.ofReal (((x-y-4*(k:ℝ))^2)⁻¹)
  let B := fun (k : ℤ) (y : ℝ) =>
    ENNReal.ofReal ((f x-σ*f y)^2) * ENNReal.ofReal (((x+y+2-4*(k:ℝ))^2)⁻¹)
  have heA (k : ℤ) (y : ℝ) (hy : y ∈ interval) : G (y+1+4*(k:ℝ)) = A k y := by
    unfold G periodicJumpKernel A
    rw [periodicExtension_on_interval σ f hx, periodicExtension_on_translated_cell σ f k hy,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      show x+1-(y+1+4*(k:ℝ)) = x-y-4*(k:ℝ) by ring, div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _)]
  have heB (k : ℤ) (y : ℝ) (hy : y ∈ interval) : G (-(y+1)+4*(k:ℝ)) = B k y := by
    unfold G periodicJumpKernel B
    rw [periodicExtension_on_interval σ f hx, periodicExtension_on_reflected_cell σ f k hy,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      show x+1-(-(y+1)+4*(k:ℝ)) = x+y+2-4*(k:ℝ) by ring, div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _)]
  have ha (k : ℤ) : Measurable (A k) := by unfold A; fun_prop
  have hb (k : ℤ) : Measurable (B k) := by unfold B; fun_prop
  change (∫⁻ s : ℝ, G s) = _
  rw [lintegral_period4_fold]
  have HE (k : ℤ) :
      ((∫⁻ y in interval, G (y+1+4*(k:ℝ)))+(∫⁻ y in interval, G (-(y+1)+4*(k:ℝ)))) =
      (∫⁻ y in interval, A k y)+(∫⁻ y in interval, B k y) := by
    congr 1 <;> apply lintegral_congr_ae <;>
      filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with y hy
    · exact heA k y hy
    · exact heB k y hy
  simp_rw [HE]
  rw [ENNReal.tsum_add, ← lintegral_tsum (fun k => (ha k).aemeasurable),
    ← lintegral_tsum (fun k => (hb k).aemeasurable)]
  rw [← lintegral_add_left (Measurable.tsum ha)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with y hy
  simp only [A, B, ENNReal.tsum_mul_left, translated_int_images hx hy, reflected_int_images hx hy]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact (ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (add_nonneg (by positivity)
    (tsum_nonneg (fun _ => by positivity)))) (mul_nonneg (sq_nonneg _) (tsum_nonneg (fun _ => by positivity)))).symm

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private theorem lintegral_period4_haar (g : Period4 → ℝ≥0∞) :
    (∫⁻ z, g z ∂period4Haar) =
      ENNReal.ofReal (1/4:ℝ)*∫⁻ s in Ioo (-2:ℝ) 2, g (s:Period4) := by
  have H := AddCircle.lintegral_preimage (4:ℝ) (-2) g
  rw [show (-2:ℝ)+4=2 by norm_num, ← restrict_Ioo_eq_restrict_Ioc, volume_eq_smul_haarAddCircle,
    lintegral_smul_measure, smul_eq_mul] at H
  rw [H, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
  norm_num

private noncomputable def translatedJump (F : Period4 → ℂ) (t : ℝ) (z : Period4) : ℝ≥0∞ :=
  ENNReal.ofReal (‖F z-F (z+(t:Period4))‖^2/t^2)

private theorem translatedJump_measurable {F : Period4 → ℂ} (hm : Measurable F) :
    Measurable (fun z : ℝ × Period4 => translatedJump F z.1 z.2) := by
  have hc : Measurable (fun t : ℝ => (t:Period4)) := AddCircle.measurable_mk'
  have h₁ : Measurable (fun z : ℝ × Period4 => F z.2) := hm.comp measurable_snd
  have h₂ : Measurable (fun z : ℝ × Period4 => F (z.2+(z.1:Period4))) :=
    hm.comp (measurable_snd.add (hc.comp measurable_fst))
  unfold translatedJump
  exact ENNReal.measurable_ofReal.comp (((h₁.sub h₂).norm.pow_const _).div (measurable_fst.pow_const _))

private theorem period4Energy_jump {F : Period4 → ℂ} (hm : Measurable F) (hF : MemLp F 2 period4Haar) :
    period4Energy F = ENNReal.ofReal ((2*Real.pi)⁻¹) *
      ∫⁻ t : ℝ, ∫⁻ z : Period4, translatedJump F t z ∂period4Haar := by
  let c := (2*Real.pi)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hM : Measurable (fun z : ℝ × Period4 => translatedJump F z.1 z.2) := translatedJump_measurable hm
  have hN : Measurable (fun t : ℝ => ∫⁻ z : Period4, translatedJump F t z ∂period4Haar) :=
    hM.lintegral_prod_right'
  rw [← lintegral_const_mul _ hN]
  apply lintegral_congr
  intro t
  let d := fun z : Period4 => F (z+(t:Period4))-F z
  have hd : MemLp d 2 period4Haar := (period4_translate_memLp hF _).sub hF
  have hI : Integrable (fun z => ‖d z‖^2) period4Haar :=
    (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have h₀ (z : Period4) : translatedJump F t z = ENNReal.ofReal (‖d z‖^2 / t^2) := by
    unfold translatedJump d
    rw [norm_sub_rev]
  have hS (z : Period4) : ‖d z‖^2/(t^2) = (t^2)⁻¹*‖d z‖^2 := by ring
  change ENNReal.ofReal ((∫ z, ‖d z‖^2 ∂period4Haar)/(2*Real.pi*t^2)) =
    ENNReal.ofReal c*(∫⁻ z, translatedJump F t z ∂period4Haar)
  simp_rw [h₀,hS]
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul ((t^2)⁻¹))
    (Eventually.of_forall (fun _ => by positivity)), integral_const_mul, ← ENNReal.ofReal_mul hc]
  congr 1
  unfold c
  rw [div_eq_mul_inv, mul_inv]
  ring

private theorem translatedJump_reflect {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {F : Period4 → ℂ} (hF : ∀ z, F (-z) = (σ:ℂ)*F z) (t s : ℝ) :
    translatedJump F t ((-s:ℝ):Period4) = translatedJump F (-t) (s:Period4) := by
  have h : ((-s:ℝ):Period4)+(t:Period4) = -((s:Period4)+((-t:ℝ):Period4)) := by
    simp only [AddCircle.coe_neg, neg_add, neg_neg]
  rw [translatedJump, h, AddCircle.coe_neg, hF, hF, ← mul_sub, norm_mul]
  have hs : ‖(σ:ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; rcases hσ with rfl|rfl <;> norm_num
  rw [hs, one_mul]
  simp only [translatedJump, neg_sq]

private theorem lintegral_neg_interval (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioo (-2:ℝ) 0, g s) = ∫⁻ s in Ioo (0:ℝ) 2, g (-s) := by
  have he : (fun s : ℝ => -s) '' Ioo (0:ℝ) 2 = Ioo (-2:ℝ) 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
    · intro hx
      exact ⟨-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,by ring⟩
  have hd (x : ℝ) : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Ioo 0 2) x :=
    (hasDerivAt_neg' x).hasDerivWithinAt
  have H := lintegral_image_eq_lintegral_abs_deriv_mul
    (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 2)) (fun x _ => hd x)
    ((neg_injective : Function.Injective (fun y : ℝ => -y)).injOn) g
  simpa only [he, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using H

set_option maxHeartbeats 600000 in
theorem period4Energy_folded {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hm : Measurable f) (hz : ∀ x ∉ interval, f x = 0)
    (hF : MemLp (periodicExtension σ f) 2 period4Haar) :
    period4Energy (periodicExtension σ f) = ENNReal.ofReal ((4*Real.pi)⁻¹) *
      ∫⁻ x in interval, ∫⁻ u : ℝ, periodicJumpKernel (periodicExtension σ f) (x+1) u := by
  let F := periodicExtension σ f
  let J := fun (t s : ℝ) => translatedJump F t (s:Period4)
  have hc : Measurable (fun s : ℝ => (s:Period4)) := AddCircle.measurable_mk'
  have hS : Measurable (fun z : ℝ × ℝ => (z.1,(z.2:Period4))) :=
    measurable_fst.prodMk (hc.comp measurable_snd)
  have hM : Measurable (Function.uncurry J) := by
    change Measurable ((fun z : ℝ × Period4 => translatedJump F z.1 z.2) ∘
      (fun z : ℝ × ℝ => (z.1,(z.2:Period4))))
    exact (translatedJump_measurable (periodicExtension_measurable σ hm)).comp hS
  have hN : Measurable (fun t : ℝ => ∫⁻ s in Ioo (0:ℝ) 2, J t s) := hM.lintegral_prod_right'
  have hs (t : ℝ) : (∫⁻ s in Ioo (-2:ℝ) 2, J t s) =
      (∫⁻ s in Ioo (0:ℝ) 2, J (-t) s)+(∫⁻ s in Ioo (0:ℝ) 2, J t s) := by
    have HU : Ioo (-2:ℝ) 2 = Ioo (-2) 0 ∪ Ico 0 2 := by
      ext s
      constructor
      · intro hh
        by_cases h : s < 0
        · exact Or.inl ⟨hh.1,h⟩
        · exact Or.inr ⟨le_of_not_gt h,hh.2⟩
      · intro h
        rcases h with h|h
        · exact ⟨h.1,by linarith [h.2]⟩
        · exact ⟨by linarith [h.1],h.2⟩
    have HD : Disjoint (Ioo (-2:ℝ) 0) (Ico 0 2) := by
      apply disjoint_left.mpr
      intro y h₁ h₂
      exact (not_lt_of_ge h₂.1) h₁.2
    rw [HU, lintegral_union measurableSet_Ico HD,
      ← restrict_Ioo_eq_restrict_Ico, lintegral_neg_interval]
    congr 1
    apply lintegral_congr
    intro s
    exact translatedJump_reflect hσ (periodicExtension_reflection hσ hz) t s
  have hneg : (∫⁻ t : ℝ, ∫⁻ s in Ioo (0:ℝ) 2, J (-t) s) =
      ∫⁻ t : ℝ, ∫⁻ s in Ioo (0:ℝ) 2, J t s := by
    have H := lintegral_map (μ := (volume : Measure ℝ)) hN measurable_neg
    rw [Measure.map_neg_eq_self] at H
    exact H.symm
  have hPosInt (t : ℝ) : (∫⁻ z, translatedJump F t z ∂period4Haar) =
      ENNReal.ofReal (1/4:ℝ)*(∫⁻ s in Ioo (-2:ℝ) 2, J t s) :=
    lintegral_period4_haar _
  rw [period4Energy_jump (periodicExtension_measurable σ hm) hF]
  change ENNReal.ofReal ((2*Real.pi)⁻¹)*(∫⁻ t : ℝ, ∫⁻ z : Period4, translatedJump F t z ∂period4Haar) =
    ENNReal.ofReal ((4*Real.pi)⁻¹)*∫⁻ x in interval, ∫⁻ u : ℝ, periodicJumpKernel F (x+1) u
  simp_rw [hPosInt, hs]
  let P := fun t : ℝ => ∫⁻ s in Ioo (0:ℝ) 2, J t s
  let Pneg := fun t : ℝ => P (-t)
  have hP : Measurable P := hN
  have hPneg : Measurable Pneg := hP.comp measurable_neg
  change ENNReal.ofReal ((2*Real.pi)⁻¹)*(∫⁻ t : ℝ, ENNReal.ofReal (1/4:ℝ)*(Pneg+P) t) = _
  rw [lintegral_const_mul _ (hPneg.add hP)]
  have Hint := lintegral_add_left (μ := (volume : Measure ℝ)) hPneg P
  change (∫⁻ t : ℝ, (Pneg+P) t) = (∫⁻ t : ℝ, P (-t))+(∫⁻ t : ℝ, P t) at Hint
  rw [Hint, show (∫⁻ t : ℝ, P (-t)) = ∫⁻ t : ℝ, P t from hneg]
  have hS : (∫⁻ t : ℝ, ∫⁻ s in Ioo (0:ℝ) 2, J t s) =
      ∫⁻ x in interval, ∫⁻ u : ℝ, periodicJumpKernel F (x+1) u := by
    rw [lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioo 0 2)) hM.aemeasurable]
    let W := fun s : ℝ => ∫⁻ t : ℝ, J t s
    change (∫⁻ s in Ioo (0:ℝ) 2, W s) = _
    have hi : (fun y : ℝ => y+1) '' interval = Ioo 0 2 := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
      · intro hy
        exact ⟨y-1,⟨by linarith [hy.1],by linarith [hy.2]⟩,by ring⟩
    have H := lintegral_image_eq_lintegral_abs_deriv_mul
      (measurableSet_Ioo : MeasurableSet interval)
      (fun x _ => ((hasDerivAt_id' x).add_const 1).hasDerivWithinAt)
      (by intro a _ b _ he; linarith : InjOn (fun a : ℝ => a+1) interval) W
    change (∫⁻ y in (fun z : ℝ => z+1) '' interval,W y) = _ at H
    rw [hi] at H
    simp only [abs_one, ENNReal.ofReal_one, one_mul] at H
    rw [H]
    apply lintegral_congr
    intro x
    have hJ (t : ℝ) : J t (x+1) = periodicJumpKernel F (x+1) ((x+1)+t) := by
      unfold J translatedJump periodicJumpKernel
      simp only [AddCircle.coe_add, show x+1-(x+1+t) = -t by ring, neg_sq]
    simp_rw [W, hJ, lintegral_add_left_eq_self]
  have hS' : (∫⁻ t : ℝ, P t) = _ := hS
  have hConst : ENNReal.ofReal ((2*Real.pi)⁻¹)*ENNReal.ofReal (1/4:ℝ)*(2:ℝ≥0∞) =
      ENNReal.ofReal ((4*Real.pi)⁻¹) := by
    rw [← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*Real.pi)⁻¹),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*Real.pi)⁻¹*(1/4))]
    congr 1
    field_simp [Real.pi_ne_zero]
  rw [← two_mul, ← mul_assoc, ← mul_assoc, hConst, hS']

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

/-- Identify the two image energies with the actual Fourier-diagonal
period-four form. Both form and mass of the extension have the same
factor of one half from Haar normalization. -/
theorem period4Energy_eq_image {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hm : Measurable f) (hz : ∀ x ∉ interval, f x = 0)
    (hf : IsFormDomain f) (hF : MemLp (periodicExtension σ f) 2 period4Haar) :
    period4Energy (periodicExtension σ f) = ENNReal.ofReal (imageExtensionEnergy σ f / 2) := by
  let G := fun z : ℝ × ℝ => (f z.1-f z.2)^2/(z.1-z.2)^2
  let H := fun z : ℝ × ℝ => (f z.1-f z.2)^2*translatedSquareImages z.1 z.2 +
    (f z.1-σ*f z.2)^2*reflectedSquareImages z.1 z.2
  have hG : Integrable G ιmeasure₂ := by
    have I : Integrable G vol2 := hf.2.2
    rw [ιmeasure₂, ιmeasure, Measure.prod_restrict]
    exact I.integrableOn
  have hH : Integrable H ιmeasure₂ :=
    (imageExtensionEnergy_expansion hσ hm (zero_energy_split hf hz).1).1
  have hmG : Measurable G := by unfold G; fun_prop
  have hmA : Measurable (fun z : ℝ × ℝ => translatedSquareImages z.1 z.2) := by
    unfold translatedSquareImages
    exact Measurable.tsum (fun _ => by fun_prop)
  have hmB : Measurable (fun z : ℝ × ℝ => reflectedSquareImages z.1 z.2) := by
    unfold reflectedSquareImages
    exact Measurable.tsum (fun _ => by fun_prop)
  have hmH : Measurable H := by unfold H; fun_prop
  have hnn : ∀ᵐ z ∂ιmeasure₂, 0 ≤ G z+H z :=
    Eventually.of_forall (fun z => add_nonneg
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg (fun _ => by positivity)))
        (mul_nonneg (sq_nonneg _) (tsum_nonneg (fun _ => by positivity)))))
  rw [period4Energy_folded hσ hm hz hF]
  have HI : (∫⁻ x in interval, ∫⁻ u : ℝ, periodicJumpKernel (periodicExtension σ f) (x+1) u) =
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (G z + H z) ∂ιmeasure₂ := by
    have hMe : AEMeasurable (Function.uncurry (fun x y : ℝ => ENNReal.ofReal (G (x,y)+H (x,y)))) ιmeasure₂ :=
      (ENNReal.measurable_ofReal.comp (hmG.add hmH)).aemeasurable
    have Hs := lintegral_lintegral hMe
    change (∫⁻ x in interval, ∫⁻ y in interval, ENNReal.ofReal (G (x,y)+H (x,y))) =
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (G z + H z) ∂ιmeasure₂) at Hs
    rw [← Hs]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with x hx
    rw [periodicExtension_kernel_row σ hm hx]
    apply lintegral_congr
    intro y
    congr 1
    unfold G H
    rw [div_eq_mul_inv]
    ring
  rw [HI]
  change ENNReal.ofReal ((4*Real.pi)⁻¹)*(∫⁻ z, ENNReal.ofReal ((G+H) z) ∂ιmeasure₂) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hG.add hH) (show 0 ≤ᵐ[ιmeasure₂] (G+H) from hnn),
    ← ENNReal.ofReal_mul (by positivity)]
  have he : (∫ z, (G+H) z ∂ιmeasure₂) = (∫ z, G z ∂ιmeasure₂)+(∫ z, H z ∂ιmeasure₂) :=
    integral_add hG hH
  rw [he]
  unfold imageExtensionEnergy
  change ENNReal.ofReal ((4*Real.pi)⁻¹*((∫ z, G z ∂ιmeasure₂)+(∫ z, H z ∂ιmeasure₂))) =
    ENNReal.ofReal (((∫ z, G z ∂ιmeasure₂)+(∫ z, H z ∂ιmeasure₂))/(2*Real.pi)/2)
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open scoped ENNReal NNReal Real ComplexConjugate

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private theorem fourier_neg_arg (n : ℤ) (z : Period4) :
    fourier n (-z) = fourier (-n) z := by
  simp only [fourier_apply, smul_neg, neg_zsmul]

/-- Reflection sends a Fourier coefficient to the opposite frequency. -/
theorem period4_coeff_neg {f : Period4 → ℂ} {c : ℂ} (h : ∀ z, f (-z) = c*f z) (n : ℤ) :
    fourierCoeff f (-n) = c*fourierCoeff f n := by
  let G := fun z : Period4 => fourier n z*f z
  have H := (Measure.measurePreserving_neg period4Haar).integral_comp
    (Homeomorph.neg Period4).measurableEmbedding G
  have he (z : Period4) : G (-z) = c*(fourier (-n) z*f z) := by
    unfold G
    rw [fourier_neg_arg n z, h]
    ring
  simp_rw [he, integral_const_mul] at H
  simpa only [fourierCoeff, neg_neg, smul_eq_mul, G] using H.symm

/-- A real periodic function has conjugate coefficients at opposite frequencies. -/
theorem period4_real_coeff_neg (f : Period4 → ℝ) (n : ℤ)
    (_hf : Integrable f period4Haar) :
    fourierCoeff (fun x => (f x:ℂ)) (-n) = conj (fourierCoeff (fun x => (f x:ℂ)) n) := by
  let g := fun z : Period4 => fourier (-n) z * (f z:ℂ)
  have he := integral_conj (f := g) (μ := period4Haar)
  have he' (z : Period4) : conj (g z) = fourier n z * (f z:ℂ) := by
    unfold g
    rw [map_mul, ← fourier_neg, neg_neg, Complex.conj_ofReal]
  simp_rw [he'] at he
  simpa only [fourierCoeff, neg_neg, smul_eq_mul, g] using he

/-- The nonnegative-frequency Neumann coefficients are real, so killing each
coefficient imposes only one real linear constraint. -/
theorem period4_even_coeff_real (f : Period4 → ℝ)
    (hf : Integrable f period4Haar) (h : ∀ z, f (-z) = f z) (n : ℤ) :
    (fourierCoeff (fun x => (f x:ℂ)) n).im = 0 := by
  have H := period4_coeff_neg (f := fun x => (f x:ℂ)) (c := 1) (fun z => by simp [h]) n
  rw [period4_real_coeff_neg f n hf, one_mul] at H
  have he := congrArg Complex.im H
  rw [Complex.conj_im] at he
  linarith

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

/-- The factor 1/2 in the reflected extension energy agrees with its Haar
mass. Consequently the Fourier Rayleigh quotient has the interval normalization. -/
theorem periodicExtension_mass {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hz : ∀ x ∉ interval, f x = 0)
    (hf : MemLp f 2 volume) (hF : MemLp (periodicExtension σ f) 2 period4Haar) :
    (∫ z, ‖periodicExtension σ f z‖^2 ∂period4Haar) =
      (∫ x in interval, f x^2)/2 := by
  let F := periodicExtension σ f
  let K := fun z : Period4 => ENNReal.ofReal (‖F z‖^2)
  let G := fun s : ℝ => K (s:Period4)
  have hFI : Integrable (fun z => ‖F z‖^2) period4Haar :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hfI : IntegrableOn (fun x => f x^2) interval :=
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).integrableOn
  have he (s : ℝ) : G (-s) = G s := by
    unfold G K F
    rw [AddCircle.coe_neg, periodicExtension_reflection hσ hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
    rw [h, one_mul]
  have h := lintegral_period4_haar K
  have HU : Ioo (-2:ℝ) 2 = Ioo (-2) 0 ∪ Ico 0 2 := by
    ext s
    constructor
    · intro hh
      by_cases h : s < 0
      · exact Or.inl ⟨hh.1,h⟩
      · exact Or.inr ⟨le_of_not_gt h,hh.2⟩
    · intro h
      rcases h with h|h
      · exact ⟨h.1,by linarith [h.2]⟩
      · exact ⟨by linarith [h.1],h.2⟩
  have hd : Disjoint (Ioo (-2:ℝ) 0) (Ico 0 2) := by
    apply disjoint_left.mpr
    intro s h₁ h₂
    exact (not_lt_of_ge h₂.1) h₁.2
  have hG : (∫⁻ s in Ioo (-2:ℝ) 2, G s) =
      (∫⁻ s in Ioo (0:ℝ) 2, G s)+(∫⁻ s in Ioo (0:ℝ) 2, G s) := by
    rw [HU, lintegral_union measurableSet_Ico hd, ← restrict_Ioo_eq_restrict_Ico, lintegral_neg_interval]
    simp_rw [he]
  have heI : (∫⁻ s in Ioo (0:ℝ) 2, G s) = ∫⁻ x in interval, ENNReal.ofReal (f x^2) := by
    have hi : (fun y : ℝ => y+1) '' interval = Ioo 0 2 := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
      · intro hy
        exact ⟨y-1,⟨by linarith [hy.1],by linarith [hy.2]⟩,by ring⟩
    have H := lintegral_image_eq_lintegral_abs_deriv_mul
      (measurableSet_Ioo : MeasurableSet interval)
      (fun x _ => ((hasDerivAt_id' x).add_const 1).hasDerivWithinAt)
      (by intro a _ b _ he; linarith : InjOn (fun a : ℝ => a+1) interval) G
    change (∫⁻ y in (fun z : ℝ => z+1) '' interval,G y) = _ at H
    rw [hi] at H
    simp only [abs_one, ENNReal.ofReal_one, one_mul] at H
    rw [H]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with x hx
    unfold G K F
    rw [periodicExtension_on_interval σ f hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have H : ENNReal.ofReal (∫ z, ‖F z‖^2 ∂period4Haar) =
      ENNReal.ofReal ((∫ x in interval, f x^2)/2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFI (Eventually.of_forall (fun _ => sq_nonneg _))]
    change (∫⁻ z, K z ∂period4Haar) = _
    rw [h, show (∫⁻ s in Ioo (-2:ℝ) 2, K (s:Period4)) = ∫⁻ s in Ioo (-2:ℝ) 2, G s from rfl,
      hG, heI, ← ofReal_integral_eq_lintegral_ofReal hfI (Eventually.of_forall (fun _ => sq_nonneg _)),
      ← ENNReal.ofReal_add (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
    congr 1
    ring
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))
    (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num))).mp H

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval

/-- A continuous real function is integrable over this bounded interval. -/
theorem integrable_interval_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f interval :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    (hf.intervalIntegrable _ _)

private theorem continuous_moment {g : ℝ → ℝ} (hg : Continuous g)
    {f : ℝ → ℝ} (hf : Continuous f) : Continuous (fun t : ℝ => ∫ x in interval, f x*g (t*x)) := by
  let G := fun (t x : ℝ) => f x * g (t*x)
  have hc : Continuous (Function.uncurry G) := by
    exact (hf.comp continuous_snd).mul (hg.comp (continuous_fst.mul continuous_snd))
  have H := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) hc
    (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))
  have he (t : ℝ) : (∫ x in Icc (-1:ℝ) 1, G t x) = ∫ x in interval, G t x := by
    rw [interval, restrict_Ioo_eq_restrict_Icc]
  simpa only [he, G] using H

noncomputable def imageCoshMoment (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in interval, f x * Real.cosh (t*x)

noncomputable def imageSinhMoment (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in interval, f x * Real.sinh (t*x)

theorem imageMomentDensity_eq (σ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    imageMomentDensity σ f t = t*(
      (imageMultiplier t*(Real.exp (2*t)+σ))*(imageCoshMoment f t)^2 +
      (imageMultiplier t*(Real.exp (2*t)-σ))*(imageSinhMoment f t)^2) := by
  let C := fun x => f x * Real.cosh (t*x)
  let S := fun x => f x * Real.sinh (t*x)
  have hC : Integrable C ιmeasure := integrable_interval_of_continuous (by unfold C; fun_prop)
  have hS : Integrable S ιmeasure := integrable_interval_of_continuous (by unfold S; fun_prop)
  let c := imageMultiplier t*(Real.exp (2*t)+σ)
  let d := imageMultiplier t*(Real.exp (2*t)-σ)
  have he (z : ℝ × ℝ) : f z.1*f z.2*(imageReflected t z.1 z.2 + σ*imageTranslated t z.1 z.2) =
      c*(C z.1*C z.2)+d*(S z.1*S z.2) := by
    rw [image_rank_two]
    unfold C S c d
    ring
  unfold imageMomentDensity
  simp_rw [he]
  rw [integral_add ((hC.mul_prod hC).const_mul c) ((hS.mul_prod hS).const_mul d),
    integral_const_mul, integral_const_mul, integral_prod_mul, integral_prod_mul, ← pow_two, ← pow_two]
  rfl

theorem imageMomentDensity_continuousOn (σ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (imageMomentDensity σ f) (Ioi 0) := by
  have H : imageMomentDensity σ f = fun t => t*(
      (imageMultiplier t*(Real.exp (2*t)+σ))*(imageCoshMoment f t)^2 +
      (imageMultiplier t*(Real.exp (2*t)-σ))*(imageSinhMoment f t)^2) :=
    funext (imageMomentDensity_eq σ hf)
  rw [H]
  have hC : Continuous (imageCoshMoment f) := continuous_moment Real.continuous_cosh hf
  have hS : Continuous (imageSinhMoment f) := continuous_moment Real.continuous_sinh hf
  have hM : ContinuousOn imageMultiplier (Ioi 0) := by
    unfold imageMultiplier
    apply continuousOn_const.div (by fun_prop)
    intro t ht
    have H : 0 < t := ht
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  exact continuous_id.continuousOn.mul
    (((hM.mul (by fun_prop)).mul (hC.pow 2).continuousOn).add
      ((hM.mul (by fun_prop)).mul (hS.pow 2).continuousOn))

private theorem imageMoments_zero_of_density_zero {σ t : ℝ} (hσ : |σ| ≤ 1) (ht : 0 < t)
    {f : ℝ → ℝ} (hf : Continuous f) (hz : imageMomentDensity σ f t = 0) :
    imageCoshMoment f t = 0 ∧ imageSinhMoment f t = 0 := by
  have hE := Real.one_lt_exp_iff.mpr (show 0 < 2*t by positivity)
  have hc : 0 < imageMultiplier t*(Real.exp (2*t)+σ) :=
    mul_pos (imageMultiplier_pos ht) (by linarith [(abs_le.mp hσ).1])
  have hd : 0 < imageMultiplier t*(Real.exp (2*t)-σ) :=
    mul_pos (imageMultiplier_pos ht) (by linarith [(abs_le.mp hσ).2])
  rw [imageMomentDensity_eq σ hf] at hz
  have H := (mul_eq_zero.mp hz).resolve_left ht.ne'
  constructor
  · by_contra hn
    have hpos := mul_pos hc (sq_pos_of_ne_zero hn)
    linarith only [H,hpos,mul_nonneg hd.le (sq_nonneg (imageSinhMoment f t))]
  · by_contra hn
    have hpos := mul_pos hd (sq_pos_of_ne_zero hn)
    linarith only [H,hpos,mul_nonneg hc.le (sq_nonneg (imageCoshMoment f t))]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Polynomial
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval Polynomial

/-- A nonzero continuous function in this interval cannot have all its
positive integer Laplace moments zero. Polynomial approximation in eˣ is
sufficient, so no complex uniqueness theorem is needed. -/
theorem exists_positive_laplace_moment {f : ℝ → ℝ} (hf : Continuous f)
    (hJ : 0 < ∫ x in interval, f x^2) :
    ∃ t : ℝ, 0 < t ∧ (∫ x in interval, f x*Real.exp (t*x)) ≠ 0 := by
  by_contra! h
  let e : C(ℝ,ℝ) := ⟨Real.exp, Real.continuous_exp⟩
  let A : Subalgebra ℝ C(ℝ,ℝ) := Algebra.adjoin ℝ {e}
  have he : e ∈ A := Algebra.subset_adjoin (by simp)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    exact ⟨Real.exp, ⟨e,he,rfl⟩, Real.exp_injective.ne hxy⟩
  let F : C(ℝ,ℝ) := ⟨fun x => f x*Real.exp (-x), by fun_prop⟩
  let B := ∫ x in interval, |f x*Real.exp x|
  let J := ∫ x in interval, f x^2
  have hB : 0 ≤ B := integral_nonneg (fun _ => abs_nonneg _)
  let ε := J/(2*(1+B))
  have hp : 0 < ε := div_pos hJ (by positivity)
  obtain ⟨g,hg,hnear⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hsep F
    (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)) hp
  change g ∈ Algebra.adjoin ℝ {e} at hg
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨p,hpG⟩ := hg
  change Polynomial.aeval e p = g at hpG
  have hEval (p : ℝ[X]) (x : ℝ) :
      (Polynomial.aeval e p : C(ℝ,ℝ)) x = p.eval (Real.exp x) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ContinuousMap.add_apply, Polynomial.eval_add, ha, hb]
    | monomial n a =>
      simp [Polynomial.aeval_monomial, e]
  have hVan (p : ℝ[X]) : (∫ x in interval, (f x*Real.exp x)*p.eval (Real.exp x)) = 0 := by
    let K := fun (q : ℝ[X]) (x : ℝ) => (f x*Real.exp x)*q.eval (Real.exp x)
    have hK (q : ℝ[X]) : IntegrableOn (K q) interval :=
      integrable_interval_of_continuous ((hf.mul Real.continuous_exp).mul (q.continuous.comp Real.continuous_exp))
    change (∫ x in interval, K p x) = 0
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      have heq (x : ℝ) : K (a+b) x = K a x + K b x := by simp [K, mul_add]
      simp_rw [heq]
      rw [integral_add (hK a) (hK b),ha,hb,add_zero]
    | monomial n a =>
      have hEq (x : ℝ) : K (Polynomial.monomial n a) x = a*(f x*Real.exp (((n:ℝ)+1)*x)) := by
        simp only [K, Polynomial.eval_monomial, ← Real.exp_nat_mul, add_mul, one_mul, Real.exp_add]
        ring
      simp_rw [hEq, integral_const_mul]
      rw [h _ (by positivity), mul_zero]
  let Δ := fun x => f x^2 - (f x*Real.exp x)*p.eval (Real.exp x)
  have hΔ : IntegrableOn Δ interval := integrable_interval_of_continuous
    ((hf.pow 2).sub ((hf.mul Real.continuous_exp).mul (p.continuous.comp Real.continuous_exp)))
  have hb : IntegrableOn (fun x => ε*|f x*Real.exp x|) interval :=
    (integrable_interval_of_continuous (hf.mul Real.continuous_exp).abs).const_mul _
  have heq : (∫ x in interval, Δ x) = J := by
    unfold Δ J
    have h₁ : IntegrableOn (fun x => f x^2) interval := integrable_interval_of_continuous (hf.pow 2)
    have h₂ : IntegrableOn (fun x => (f x*Real.exp x)*p.eval (Real.exp x)) interval :=
      integrable_interval_of_continuous ((hf.mul Real.continuous_exp).mul (p.continuous.comp Real.continuous_exp))
    rw [integral_sub h₁ h₂, hVan, sub_zero]
  have hLE : J ≤ ε*B := by
    have HE : ε*B = ∫ x in interval, ε*|f x*Real.exp x| := by rw [integral_const_mul]
    rw [← heq, HE]
    apply integral_mono_ae hΔ hb
    filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with x hx
    have hh := hnear x (Ioo_subset_Icc_self hx)
    rw [← hpG, hEval] at hh
    change ‖p.eval (Real.exp x)-f x*Real.exp (-x)‖ < ε at hh
    have hE : Real.exp x*Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hA : Δ x = (f x*Real.exp x)*(f x*Real.exp (-x)-p.eval (Real.exp x)) := by
      unfold Δ
      linear_combination -(f x)^2 * hE
    rw [hA, mul_comm ε]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hh.le) (abs_nonneg _)
  have hneq : ε*B < J := by
    have hJ' : 0 < J := hJ
    unfold ε
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0 < 2*(1+B))).mpr (by nlinarith only [hJ',hB,mul_nonneg hJ'.le hB])
  exact (not_lt_of_ge hLE) hneq

theorem inverseSquare_comparison_strict (σ : ℝ) (hσ : |σ| ≤ 1) {f : ℝ → ℝ}
    (hf : Continuous f) (hW : IntegrableOn (fun x => f x^2*(2/(1-x^2))) interval)
    (hmass : 0 < ∫ x in interval, f x^2) :
    0 < ∫ z : ℝ × ℝ, f z.1*f z.2*
      (reflectedSquareImages z.1 z.2 + σ*translatedSquareImages z.1 z.2) ∂ιmeasure₂ := by
  obtain ⟨hI,hE⟩ := inverseSquare_comparison_integral σ hσ hf.measurable hW
  rw [hE]
  have hN : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] imageMomentDensity σ f := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg ht.le (image_comparison_positive σ t hσ ht (integrable_interval_of_continuous hf))
  by_contra! hn
  have hZ := le_antisymm hn (integral_nonneg_of_ae hN)
  have ha := (integral_eq_zero_iff_of_nonneg_ae hN hI).mp hZ
  have h0 := Measure.eqOn_open_of_ae_eq ha isOpen_Ioi (imageMomentDensity_continuousOn σ hf)
    continuousOn_const
  obtain ⟨t,ht,hnz⟩ := exists_positive_laplace_moment hf hmass
  obtain ⟨hc,hs⟩ := imageMoments_zero_of_density_zero hσ ht hf (h0 ht)
  apply hnz
  have hC : IntegrableOn (fun x => f x*Real.cosh (t*x)) interval := integrable_interval_of_continuous (by fun_prop)
  have hS : IntegrableOn (fun x => f x*Real.sinh (t*x)) interval := integrable_interval_of_continuous (by fun_prop)
  have he (x : ℝ) : f x * Real.exp (t*x) = f x*Real.cosh (t*x) + f x*Real.sinh (t*x) := by
    rw [← mul_add, Real.cosh_add_sinh]
  simp_rw [he]
  rw [integral_add hC hS]
  change imageCoshMoment f t + imageSinhMoment f t = 0
  rw [hc, hs, add_zero]

theorem imageExtensionEnergy_strict_dirichlet {f : ℝ → ℝ} (hf : Continuous f)
    (hF : IsFormDomain f) (hz : ∀ x ∉ interval, f x = 0) (hmass : 0 < pairing f f) :
    energy f f < imageExtensionEnergy (-1) f := by
  have hd := inverseSquare_comparison_strict (-1) (by norm_num) hf (zero_energy_split hF hz).1
    (by simpa only [pairing,pow_two] using hmass)
  rw [← sub_neg, imageExtensionEnergy_difference (Or.inr rfl) hf.measurable hF hz]
  apply div_neg_of_neg_of_pos _ Real.pi_pos
  have H (z : ℝ × ℝ) : f z.1*f z.2*(translatedSquareImages z.1 z.2 + -1*reflectedSquareImages z.1 z.2) =
    -(f z.1*f z.2*(reflectedSquareImages z.1 z.2 + -1*translatedSquareImages z.1 z.2)) := by ring
  simp_rw [H, integral_neg]
  exact neg_lt_zero.mpr hd

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real BigOperators

theorem form_add {f g : ℝ → ℝ} (hf : IsFormDomain f) (hg : IsFormDomain g) :
    IsFormDomain (f+g) := by
  obtain ⟨hl,hs,hq⟩ := isFormDomain_iff_quotient.mp hf
  obtain ⟨hl',hs',hq'⟩ := isFormDomain_iff_quotient.mp hg
  refine isFormDomain_iff_quotient.mpr ⟨hl.add hl',?_,?_⟩
  · filter_upwards [hs,hs'] with x hx hx'
    intro hi
    simp [hx hi, hx' hi]
  · have H := hq.add hq'
    apply H.ae_eq
    filter_upwards with z
    change quotient f z + quotient g z = quotient (f+g) z
    unfold quotient
    rw [← add_div]
    congr 1
    simp only [Pi.add_apply]
    ring

theorem form_smul {f : ℝ → ℝ} (hf : IsFormDomain f) (c : ℝ) :
    IsFormDomain (c • f) := by
  obtain ⟨hl,hs,hq⟩ := isFormDomain_iff_quotient.mp hf
  refine isFormDomain_iff_quotient.mpr ⟨hl.const_smul c,?_,?_⟩
  · filter_upwards [hs] with x hx
    intro hi
    simp [hx hi]
  · apply (hq.const_smul c).ae_eq
    filter_upwards with z
    change c*quotient f z = quotient (c • f) z
    simp only [quotient, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc]

theorem form_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (hf : ∀ i ∈ s, IsFormDomain (f i)) :
    IsFormDomain (∑ i ∈ s, f i) := by
  have H0 : IsFormDomain (0 : ℝ → ℝ) := by
    refine ⟨MemLp.zero, ?_, ?_⟩
    · exact Eventually.of_forall (fun _ _ => rfl)
    · simp
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using H0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    apply form_add (hf j (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- For a function in the form domain, continuity fixes the a.e. zero
extension everywhere, including at the endpoints. -/
theorem continuous_form_zero_off {f : ℝ → ℝ} (hf : IsFormDomain f) (hc : Continuous f) :
    ∀ x ∉ interval, f x = 0 := by
  have hClosed : IsClosed {x | f x = 0} := isClosed_eq hc continuous_const
  have hm (V : Set ℝ) (ho : IsOpen V) (hs : V ⊆ intervalᶜ) : V ⊆ {x | f x = 0} := by
    have H : f =ᵐ[(volume : Measure ℝ).restrict V] (0 : ℝ → ℝ) := by
      filter_upwards [ae_restrict_of_ae hf.2.1,ae_restrict_mem ho.measurableSet] with x hx hxV
      exact hx (hs hxV)
    exact Measure.eqOn_open_of_ae_eq H ho hc.continuousOn continuousOn_const
  intro x hx
  by_cases h : x ≤ -1
  · have H := closure_minimal (hm (Iio (-1:ℝ)) isOpen_Iio (fun y hy hi => (not_lt_of_ge hy.le) hi.1)) hClosed
    rw [closure_Iio] at H
    exact H h
  · have H := closure_minimal (hm (Ioi (1:ℝ)) isOpen_Ioi (fun y hy hi => (not_lt_of_ge hy.le) hi.2)) hClosed
    rw [closure_Ioi] at H
    exact H (le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩))

theorem bounded_zero_extension {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ x ∉ interval, f x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ interval
  · exact (hB x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
  · rw [hz x hx,norm_zero]
    exact le_max_right _ _

noncomputable def finiteTrial {α : Type*} [Fintype α] (u : α → ℝ → ℝ) (a : α → ℝ) : ℝ → ℝ :=
  fun x => ∑ i, a i*u i x

theorem finiteTrial_form {α : Type*} [Fintype α] {u : α → ℝ → ℝ} (hu : ∀ i, IsFormDomain (u i))
    (a : α → ℝ) : IsFormDomain (finiteTrial u a) := by
  have H : finiteTrial u a = ∑ i, a i • u i := by
    funext x
    simp [finiteTrial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [H]
  exact form_sum _ _ (fun i _ => form_smul (hu i) _)

theorem finiteTrial_continuous {α : Type*} [Fintype α] {u : α → ℝ → ℝ} (hu : ∀ i, Continuous (u i))
    (a : α → ℝ) : Continuous (finiteTrial u a) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (hu i))

theorem finiteTrial_zero_off {α : Type*} [Fintype α] {u : α → ℝ → ℝ} (hu : ∀ i x, x ∉ interval → u i x = 0)
    (a : α → ℝ) : ∀ x ∉ interval, finiteTrial u a x = 0 := by
  intro x hx
  simp [finiteTrial, hu _ x hx]

def coefficientConstraints {α β : Type*} [Fintype α] (m : β → α → ℝ) :
    (α → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun a j := ∑ i, a i * m j i
  map_add' a b := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    rw [Finset.mul_sum]

/-- More real trial vectors than real linear constraints always leave
a nonzero vector of coefficients. -/
theorem exists_nonzero_coefficients {α β : Type*} [Fintype α] [Fintype β]
    (hd : Fintype.card β < Fintype.card α) (m : β → α → ℝ) :
    ∃ a : α → ℝ, a ≠ 0 ∧ ∀ j, (∑ i, a i*m j i) = 0 := by
  classical
  have h : LinearMap.ker (coefficientConstraints m) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hd
  obtain ⟨a,ha,han⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨a,han,?_⟩
  intro j
  exact congrFun (LinearMap.mem_ker.mp ha) j

theorem pairing_finiteTrial_left {α : Type*} [Fintype α] {u : α → ℝ → ℝ}
    (hu : ∀ i, MemLp (u i) 2 volume) {v : ℝ → ℝ} (hv : MemLp v 2 volume)
    (a : α → ℝ) :
    pairing (finiteTrial u a) v = ∑ i, a i*pairing (u i) v := by
  unfold pairing finiteTrial
  have h (x : ℝ) : (∑ i, a i*u i x)*v x = ∑ i, a i*(u i x*v x) := by
    simp [Finset.sum_mul, mul_assoc]
  simp_rw [h]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro i hi
    exact (((hu i).integrable_mul hv).const_mul (a i)).integrableOn

theorem pairing_finiteTrial_orthonormal {α : Type*} [Fintype α] [DecidableEq α] {u : α → ℝ → ℝ}
    (hu : ∀ i, IsFormDomain (u i)) (horth : ∀ i j, pairing (u i) (u j) = if i = j then 1 else 0)
    (a : α → ℝ) : pairing (finiteTrial u a) (finiteTrial u a) = ∑ i, (a i)^2 := by
  classical
  have h (i : α) : pairing (u i) (finiteTrial u a) = a i := by
    rw [pairing_comm, pairing_finiteTrial_left (fun i => (hu i).1) (hu i).1]
    simp_rw [horth]
    simp [Finset.sum_ite_eq']
  rw [pairing_finiteTrial_left (fun i => (hu i).1) (finiteTrial_form hu a).1]
  simp only [h,pow_two]

theorem pairing_finiteTrial_positive {α : Type*} [Fintype α] [DecidableEq α] {u : α → ℝ → ℝ}
    (hu : ∀ i, IsFormDomain (u i)) (horth : ∀ i j, pairing (u i) (u j) = if i = j then 1 else 0)
    {a : α → ℝ} (ha : a ≠ 0) : 0 < pairing (finiteTrial u a) (finiteTrial u a) := by
  classical
  have hex : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨i,hi⟩ := hex
  rw [pairing_finiteTrial_orthonormal hu horth]
  exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i))

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real BigOperators

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

noncomputable def frequencyWeight (n : ℤ) : ℝ := |(n:ℝ)| *Real.pi/2

theorem imageExtensionEnergy_nonneg (σ : ℝ) (f : ℝ → ℝ) : 0 ≤ imageExtensionEnergy σ f := by
  unfold imageExtensionEnergy
  apply div_nonneg _ (by positivity)
  apply add_nonneg
  · exact integral_nonneg (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  · apply integral_nonneg
    intro z
    exact add_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg (fun _ => by positivity)))
      (mul_nonneg (sq_nonneg _) (tsum_nonneg (fun _ => by positivity)))

theorem periodicExtension_good {σ : ℝ} (hσ : |σ| ≤ 1) {f : ℝ → ℝ}
    (hc : Continuous f) (hz : ∀ x ∉ interval, f x = 0) : MemLp (periodicExtension σ f) 2 period4Haar := by
  obtain ⟨B,hB,h⟩ := bounded_zero_extension hc hz
  exact periodicExtension_memLp σ hσ hc.measurable hB h

theorem periodicExtension_mass_tsum {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hc : Continuous f) (hz : ∀ x ∉ interval, f x = 0) (hf : IsFormDomain f) :
    (∑' n : ℤ, ENNReal.ofReal (‖fourierCoeff (periodicExtension σ f) n‖^2)) =
      ENNReal.ofReal (pairing f f/2) := by
  have hL := periodicExtension_good (σ := σ) (by rcases hσ with rfl|rfl <;> norm_num) hc hz
  let G := hL.toLp (periodicExtension σ f)
  have heq : (fun x => G x) =ᵐ[period4Haar] periodicExtension σ f := hL.coeFn_toLp
  have hF := hasSum_sq_fourierCoeff G
  change HasSum (fun n => ‖fourierCoeff (fun x => G x) n‖^2) _ at hF
  rw [fourierCoeff_congr_ae heq] at hF
  have he : (∫ x, ‖G x‖^2 ∂period4Haar) = ∫ x, ‖periodicExtension σ f x‖^2 ∂period4Haar :=
    integral_congr_ae (heq.fun_comp (fun a : ℂ => ‖a‖^2))
  rw [he, periodicExtension_mass hσ hz hf.1 hL] at hF
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hF.summable, hF.tsum_eq]
  simp only [pairing,pow_two]

theorem periodicExtension_energy_tsum {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hc : Continuous f) (hz : ∀ x ∉ interval, f x = 0) (hf : IsFormDomain f) :
    (∑' n : ℤ, ENNReal.ofReal (frequencyWeight n*‖fourierCoeff (periodicExtension σ f) n‖^2)) =
      ENNReal.ofReal (imageExtensionEnergy σ f/2) := by
  have hL := periodicExtension_good (σ := σ) (by rcases hσ with rfl|rfl <;> norm_num) hc hz
  exact (period4Energy_eq_fourier hL).symm.trans (period4Energy_eq_image hσ hc.measurable hz hf hL)

theorem imageExtensionEnergy_lower {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hc : Continuous f) (hz : ∀ x ∉ interval, f x = 0) (hf : IsFormDomain f)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℤ, frequencyWeight n < a → fourierCoeff (periodicExtension σ f) n = 0) :
    a*pairing f f ≤ imageExtensionEnergy σ f := by
  have H := periodicExtension_mass_tsum hσ hc hz hf
  have E := periodicExtension_energy_tsum hσ hc hz hf
  have hh : ENNReal.ofReal (a*(pairing f f/2)) ≤ ENNReal.ofReal (imageExtensionEnergy σ f/2) := by
    rw [ENNReal.ofReal_mul ha, ← H, ← ENNReal.tsum_mul_left, ← E]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← ENNReal.ofReal_mul ha]
    by_cases hn : frequencyWeight n < a
    · simp [h n hn]
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_of_not_gt hn) (sq_nonneg _))
  have hl := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (imageExtensionEnergy_nonneg σ f) (by norm_num))).mp hh
  linarith

theorem imageExtensionEnergy_upper {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℝ → ℝ} (hc : Continuous f) (hz : ∀ x ∉ interval, f x = 0) (hf : IsFormDomain f)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℤ, a < frequencyWeight n → fourierCoeff (periodicExtension σ f) n = 0) :
    imageExtensionEnergy σ f ≤ a*pairing f f := by
  have H := periodicExtension_mass_tsum hσ hc hz hf
  have E := periodicExtension_energy_tsum hσ hc hz hf
  have hm : 0 ≤ pairing f f := integral_nonneg (fun x => mul_self_nonneg (f x))
  have hh : ENNReal.ofReal (imageExtensionEnergy σ f/2) ≤ ENNReal.ofReal (a*(pairing f f/2)) := by
    rw [ENNReal.ofReal_mul ha, ← H, ← ENNReal.tsum_mul_left, ← E]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← ENNReal.ofReal_mul ha]
    by_cases hn : a < frequencyWeight n
    · simp [h n hn]
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_of_not_gt hn) (sq_nonneg _))
  have hl := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (div_nonneg hm (by norm_num)))).mp hh
  linarith

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real BigOperators

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private theorem energy_eq_quotient_integral (u v : ℝ → ℝ) :
    energy u v = (∫ z, quotient u z * quotient v z) / (2*Real.pi) := by
  unfold energy
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp [quotient, div_mul_div_comm, pow_two]

theorem energy_finiteTrial_left {α : Type*} [Fintype α] {u : α → ℝ → ℝ}
    (hu : ∀ i, IsFormDomain (u i)) {v : ℝ → ℝ} (hv : IsFormDomain v) (a : α → ℝ) :
    energy (finiteTrial u a) v = ∑ i, a i*energy (u i) v := by
  have hQ (z : ℝ × ℝ) : quotient (finiteTrial u a) z = ∑ i, a i*quotient (u i) z := by
    unfold quotient finiteTrial
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_sub, mul_div_assoc]
  simp_rw [energy_eq_quotient_integral, hQ, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, Finset.sum_div, mul_div_assoc]
  · intro i hi
    exact (((isFormDomain_iff_quotient.mp (hu i)).2.2.integrable_mul
      (isFormDomain_iff_quotient.mp hv).2.2).const_mul (a i))

theorem energy_finiteTrial_eigen {α : Type*} [Fintype α] [DecidableEq α]
    {u : α → ℝ → ℝ} {e : α → ℝ} (hu : ∀ i, IsWeakEigenfunction (u i) (e i))
    (horth : ∀ i j, pairing (u i) (u j) = if i = j then 1 else 0)
    (a : α → ℝ) : energy (finiteTrial u a) (finiteTrial u a) = ∑ i, e i*(a i)^2 := by
  have hF (i : α) : IsFormDomain (u i) := (hu i).1
  have ha := finiteTrial_form hF a
  rw [energy_finiteTrial_left hF ha]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(hu i).2 _ ha]
  change a i * (e i * pairing (u i) (finiteTrial u a)) = _
  rw [pairing_comm, pairing_finiteTrial_left (fun j => (hF j).1) (hF i).1]
  have he : (∑ j, a j*pairing (u j) (u i)) = a i := by
    simp_rw [horth]
    simp
  rw [he]
  ring

private noncomputable def extensionLinear (σ : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (Period4 → ℂ) where
  toFun := periodicExtension σ
  map_add' := periodicExtension_add σ
  map_smul' c f := by
    rw [periodicExtension_smul]
    rfl

theorem periodicExtension_finiteTrial (σ : ℝ) {α : Type*} [Fintype α]
    (u : α → ℝ → ℝ) (a : α → ℝ) :
    periodicExtension σ (finiteTrial u a) =
      ∑ i, (fun z => (a i:ℂ)*periodicExtension σ (u i) z) := by
  have H : finiteTrial u a = ∑ i, a i • u i := by
    funext x
    simp [finiteTrial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [H]
  change extensionLinear σ (∑ i, a i • u i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact periodicExtension_smul σ (a i) (u i)

theorem coefficient_finiteTrial (σ : ℝ) (hσ : |σ| ≤ 1) {α : Type*} [Fintype α] {u : α → ℝ → ℝ}
    (hc : ∀ i, Continuous (u i)) (hz : ∀ i x, x ∉ interval → u i x = 0)
    (a : α → ℝ) (n : ℤ) :
    fourierCoeff (periodicExtension σ (finiteTrial u a)) n =
      ∑ i, (a i:ℂ)*fourierCoeff (periodicExtension σ (u i)) n := by
  let g := fun (i : α) (z : Period4) => (a i:ℂ)*periodicExtension σ (u i) z
  have hI (i : α) (_ : i ∈ (Finset.univ : Finset α)) : Integrable (g i) period4Haar :=
    ((periodicExtension_good hσ (hc i) (hz i)).integrable (by norm_num)).const_mul _
  have HE := congrFun (fourierCoeff.sum Finset.univ g hI) n
  rw [periodicExtension_finiteTrial]
  change fourierCoeff (∑ i, g i) n = _
  rw [HE]
  simp only [Finset.sum_apply, g, fourierCoeff.const_mul]

/-- At the even extension, all real trial functions have real coefficients. -/
theorem evenExtension_coeff_real {f : ℝ → ℝ} (hc : Continuous f)
    (hz : ∀ x ∉ interval, f x = 0) (n : ℤ) :
    (fourierCoeff (periodicExtension 1 f) n).im = 0 := by
  let g := fun z : Period4 => (periodicExtension 1 f z).re
  have hg (z : Period4) : (g z:ℂ) = periodicExtension 1 f z := by
    let s := AddCircle.equivIco (4:ℝ) (-2) z
    have Hs : ((s:ℝ):Period4) = z := (AddCircle.equivIco (4:ℝ) (-2)).symm_apply_apply z
    have hI : (s:ℝ) ∈ Ico (-2:ℝ) 2 := by
      simpa only [show (-2:ℝ)+4=2 by norm_num] using s.property
    unfold g
    rw [← Hs, periodicExtension_representative _ _ hI]
    split <;> simp
  have hI : Integrable g period4Haar :=
    Complex.reCLM.integrable_comp ((periodicExtension_good (σ := 1) (by norm_num) hc hz).integrable (by norm_num))
  have he (z : Period4) : g (-z) = g z := by
    unfold g
    rw [periodicExtension_reflection (Or.inl rfl) hz, ofReal_one, one_mul]
  have H := period4_even_coeff_real g hI he n
  simpa only [hg] using H

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval BigOperators

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private lemma integrable_inverse_sq_right {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ ↦ (t^2)⁻¹) (Ioi d) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hd).congr_fun ?_
    measurableSet_Ioi
  intro t ht
  change t ^ (-2 : ℝ) = (t^2)⁻¹
  rw [Real.rpow_neg (hd.trans ht).le, Real.rpow_ofNat]

private noncomputable def radialTail (ε t : ℝ) : ℝ :=
  if ε < |t| then (t^2)⁻¹ else 0

private lemma radialTail_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (radialTail ε) := by
  let f : ℝ → ℝ := (Ioi ε).indicator (fun t : ℝ ↦ (t^2)⁻¹)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrable_inverse_sq_right hε)
  have hneg : Integrable (fun t ↦ f (-t)) := ((Measure.measurePreserving_neg volume).integrable_comp hf.aestronglyMeasurable).mpr hf
  have heq (t : ℝ) : radialTail ε t = f t + f (-t) := by
    by_cases hp : ε < t
    · have ht : 0 < t := hε.trans hp
      simp [radialTail, f, abs_of_pos ht, hp, show ¬ ε < -t by linarith]
    · by_cases hn : ε < -t
      · have ht : t < 0 := by linarith
        simp [radialTail, f, abs_of_neg ht, hp, hn]
      · have h := abs_le.mpr ⟨show -ε ≤ t by linarith, le_of_not_gt hp⟩
        simp [radialTail, f, hp, hn, not_lt.mpr h]
  exact (hf.add hneg).congr (Eventually.of_forall fun t ↦ (heq t).symm)

private lemma compact_support_of_zero_off {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x ∉ Icc a b, g x = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx ↦ by by_contra hn; exact hx (hg x hn))

theorem compact_lipschitz_form_of_zero_off {g : ℝ → ℝ} {a b : ℝ} (hout : ∀ x ∉ interval, g x = 0)
    (hg : ∀ x ∉ Icc a b, g x = 0) {L : ℝ≥0} (hL : LipschitzWith L g) : IsFormDomain g := by
  have hc := hL.continuous
  have hs := compact_support_of_zero_off hg
  refine ⟨hc.memLp_of_hasCompactSupport hs, Eventually.of_forall hout, ?_⟩
  obtain ⟨M₀,hM₀⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  let M := max M₀ 0
  have hM (x : ℝ) : |g x| ≤ M := by
    by_cases hx : x ∈ Icc a b
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · simp [hg x hx,M]
  let T : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) +
    fun t ↦ (4*M^2)*radialTail 1 t
  have hT : Integrable T := by
    apply Integrable.add
    · exact (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := (L:ℝ)^2) measure_Icc_lt_top.ne)
    · exact (radialTail_integrable (by norm_num)).const_mul (4*M^2)
  have hTnonneg (t : ℝ) : 0 ≤ T t := by
    change 0 ≤ (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) t + _
    have h₁ : 0 ≤ (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) t :=
      indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have h₂ : 0 ≤ radialTail 1 t := by unfold radialTail; split <;> positivity
    positivity
  have hTeven (t : ℝ) : T (-t) = T t := by
    have h₁ : -t ∈ Icc (-1:ℝ) 1 ↔ t ∈ Icc (-1:ℝ) 1 := by
      simp only [mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
    change (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) (-t) + (4*M^2)*radialTail 1 (-t) =
      (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) t + (4*M^2)*radialTail 1 t
    have hr : radialTail 1 (-t) = radialTail 1 t := by rw [radialTail,radialTail,abs_neg,neg_sq]
    rw [hr]
    by_cases ht : t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem ht,indicator_of_mem (h₁.mpr ht)]
    · rw [indicator_of_notMem ht,indicator_of_notMem (fun ht' ↦ ht (h₁.mp ht'))]
  have hbound (x y : ℝ) : (g x-g y)^2/(x-y)^2 ≤ T (y-x) := by
    by_cases he : x=y
    · simpa [he] using hTnonneg 0
    have hnorm : |g x-g y| ≤ (L:ℝ)*|x-y| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul x y
    have hdiv : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    have hsabs : |y-x| = |x-y| := abs_sub_comm _ _
    by_cases hxy : |y-x| ≤ 1
    · have hmem : y-x ∈ Icc (-1:ℝ) 1 := abs_le.mp hxy
      change _ ≤ (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) (y-x) + (4*M^2)*radialTail 1 (y-x)
      rw [indicator_of_mem hmem,radialTail,if_neg (not_lt.mpr hxy),mul_zero,add_zero,
        div_le_iff₀ hdiv]
      have hf := sq_le_sq.mpr (show |g x-g y| ≤ |(L:ℝ)*(x-y)| by
        simpa [abs_mul, abs_of_nonneg L.coe_nonneg] using hnorm)
      simpa [mul_pow] using hf
    · have hmem : y-x ∉ Icc (-1:ℝ) 1 := fun hm ↦ hxy (abs_le.mpr hm)
      change _ ≤ (Icc (-1:ℝ) 1).indicator (fun _ : ℝ ↦ (L:ℝ)^2) (y-x) + (4*M^2)*radialTail 1 (y-x)
      rw [indicator_of_notMem hmem,zero_add,radialTail,if_pos (lt_of_not_ge hxy),
        show y-x = -(x-y) by ring,neg_sq,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hG : |g x-g y| ≤ 2*M := (abs_sub _ _).trans (by linarith [hM x,hM y])
      have hf := sq_le_sq.mpr (show |g x-g y| ≤ |2*M| by simpa [abs_mul,abs_of_nonneg (show 0 ≤ M from le_max_right _ _)] using hG)
      nlinarith only [hf]
  let I : ℝ → ℝ := (Icc a b).indicator (fun _ ↦ 1)
  have hI : Integrable I := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne)
  have hA : Integrable (fun z : ℝ × ℝ ↦ I z.1 * T z.2) vol2 := hI.mul_prod hT
  have hA' : Integrable (fun z : ℝ × ℝ ↦ I z.1 * T (z.2-z.1)) vol2 := by
    simp only [sub_eq_neg_add]
    exact ((measurePreserving_prod_neg_add (volume : Measure ℝ) volume).integrable_comp
      hA.aestronglyMeasurable).mpr hA
  have hB' : Integrable (fun z : ℝ × ℝ ↦ I z.2 * T (z.1-z.2)) vol2 := hA'.swap
  change Integrable (fun z : ℝ × ℝ ↦ (g z.1-g z.2)^2/(z.1-z.2)^2) vol2
  refine (hA'.add hB').mono' (by
    exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
  exact Eventually.of_forall fun z ↦ by
    change ‖(g z.1-g z.2)^2/(z.1-z.2)^2‖ ≤ I z.1*T (z.2-z.1)+I z.2*T (z.1-z.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hEq : T (z.1-z.2) = T (z.2-z.1) := by rw [show z.1-z.2 = -(z.2-z.1) by ring,hTeven]
    by_cases h₁ : z.1 ∈ Icc a b <;> by_cases h₂ : z.2 ∈ Icc a b
    · simp only [I,indicator_of_mem h₁,indicator_of_mem h₂,one_mul,hEq]
      exact (hbound _ _).trans (le_add_of_nonneg_right (hTnonneg _))
    · simpa [I,indicator_of_mem h₁,indicator_of_notMem h₂] using hbound z.1 z.2
    · simpa [I,indicator_of_notMem h₁,indicator_of_mem h₂,hEq] using hbound z.1 z.2
    · simp [I,indicator_of_notMem h₁,indicator_of_notMem h₂,hg _ h₁,hg _ h₂]

private def clippedCoordinate (x : ℝ) : ℝ := min (max x (-1)) 1

noncomputable def sineTrial (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (bandEdge n*(clippedCoordinate x+1))

theorem sineTrial_eq_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    sineTrial n x = Real.sin (bandEdge n*(x+1)) := by
  simp [sineTrial, clippedCoordinate, max_eq_left hx.1, min_eq_left hx.2]

theorem sineTrial_zero_off (n : ℕ) (x : ℝ) (hx : x ∉ interval) : sineTrial n x = 0 := by
  by_cases h : x ≤ -1
  · simp [sineTrial, clippedCoordinate, max_eq_right h]
  · have hh : 1 ≤ x := le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩)
    rw [sineTrial, clippedCoordinate, max_eq_left (le_of_not_ge h), min_eq_right hh]
    have hc : bandEdge n*(1+1) = (n:ℝ)*Real.pi := by unfold bandEdge; ring
    rw [hc, Real.sin_nat_mul_pi]

theorem sineTrial_lipschitz (n : ℕ) : LipschitzWith (Real.toNNReal (bandEdge n)) (sineTrial n) := by
  have hc : LipschitzWith 1 clippedCoordinate :=
    ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max_const (-1)).min_const 1
  have ha : 0 ≤ bandEdge n := by unfold bandEdge; positivity
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hc.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq] at h
  rw [Real.dist_eq, Real.coe_toNNReal _ ha]
  calc
    _ ≤ |bandEdge n*(clippedCoordinate x+1)-bandEdge n*(clippedCoordinate y+1)| :=
      Real.abs_sin_sub_sin_le _ _
    _ = bandEdge n*|clippedCoordinate x-clippedCoordinate y| := by
      rw [show bandEdge n*(clippedCoordinate x+1)-bandEdge n*(clippedCoordinate y+1) =
        bandEdge n*(clippedCoordinate x-clippedCoordinate y) by ring, abs_mul, abs_of_nonneg ha]
    _ ≤ _ := by rw [Real.dist_eq]; gcongr

theorem sineTrial_form (n : ℕ) : IsFormDomain (sineTrial n) :=
  compact_lipschitz_form_of_zero_off (a := -1) (b := 1) (sineTrial_zero_off n)
    (fun x hx => sineTrial_zero_off n x (fun hi => hx (Ioo_subset_Icc_self hi))) (sineTrial_lipschitz n)

theorem sineTrial_continuous (n : ℕ) : Continuous (sineTrial n) :=
  (sineTrial_lipschitz n).continuous

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real BigOperators

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

noncomputable def period4Sine (n : ℕ) (z : Period4) : ℂ :=
  (fourier (n:ℤ) z-fourier (-(n:ℤ)) z)/(2*Complex.I)

theorem period4Sine_eval (n : ℕ) (s : ℝ) :
    period4Sine n (s:Period4) = (Real.sin (bandEdge n*s):ℂ) := by
  have h (m : ℤ) : fourier m (s:Period4) =
      Complex.exp (Complex.I*((m:ℝ)*Real.pi/2*s:ℝ)) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [period4Sine, h, h, Complex.ofReal_sin]
  unfold bandEdge Complex.sin
  push_cast
  ring_nf
  rw [Complex.inv_I]
  ring

theorem periodicExtension_sineTrial (n : ℕ) :
    periodicExtension (-1) (sineTrial n) = period4Sine n := by
  funext z
  let s := AddCircle.equivIco (4:ℝ) (-2) z
  have Hs : ((s:ℝ):Period4) = z := (AddCircle.equivIco (4:ℝ) (-2)).symm_apply_apply z
  have hI : (s:ℝ) ∈ Ico (-2:ℝ) 2 := by
    simpa only [show (-2:ℝ)+4=2 by norm_num] using s.property
  have h₁ : -2 ≤ (s:ℝ) := hI.1
  have h₂ : (s:ℝ) < 2 := hI.2
  rw [← Hs, periodicExtension_representative _ _ hI, period4Sine_eval]
  split_ifs with h
  · rw [sineTrial_eq_of_mem ⟨by linarith, by linarith⟩, sub_add_cancel]
  · have hs : (-(s:ℝ)-1) ∈ Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [sineTrial_eq_of_mem hs, sub_add_cancel, mul_neg, Real.sin_neg, neg_one_mul, neg_neg]

theorem period4Sine_fourierCoeff (n : ℕ) (k : ℤ) :
    fourierCoeff (period4Sine n) k =
      (((if (n:ℤ) = k then 1 else 0) : ℂ) - (if -(n:ℤ) = k then 1 else 0))/(2*Complex.I) := by
  let a := (fourier (T := (4:ℝ)) (n:ℤ) : Period4 → ℂ)
  let b := (fourier (T := (4:ℝ)) (-(n:ℤ)) : Period4 → ℂ)
  have hA : Integrable a period4Haar := (fourier (n:ℤ)).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hB : Integrable b period4Haar := (fourier (-(n:ℤ))).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he : period4Sine n = fun z => (2*Complex.I)⁻¹*(a-b) z := by
    funext z
    unfold period4Sine a b
    change _ = (2*Complex.I)⁻¹*(fourier (n:ℤ) z-fourier (-(n:ℤ)) z)
    ring
  have hneg : fourierCoeff (-(b:Period4 → ℂ)) k = -fourierCoeff b k := by
    change fourierCoeff (fun x => - b x) k = _
    have H : (fun x => -b x) = fun x => (-1:ℂ)*b x := by funext x; simp
    rw [H, fourierCoeff.const_mul, neg_one_mul]
  have hsub : fourierCoeff (a-b) k = fourierCoeff a k-fourierCoeff b k := by
    rw [sub_eq_add_neg, fourierCoeff.add hA hB.neg]
    change fourierCoeff a k + fourierCoeff (-b) k = _
    rw [hneg, sub_eq_add_neg]
  rw [he, fourierCoeff.const_mul, hsub]
  unfold a b
  simp only [fourierCoeff_fourier, Pi.single_apply, div_eq_mul_inv, eq_comm]
  ring

theorem sineTrial_parity (n : ℕ) (x : ℝ) :
    sineTrial n (-x) = -((-1:ℝ)^n)*sineTrial n x := by
  by_cases hx : x ∈ interval
  · have hnx : -x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [sineTrial_eq_of_mem (Ioo_subset_Icc_self hx), sineTrial_eq_of_mem hnx]
    have hh : bandEdge n*(-x+1) = (n:ℝ)*Real.pi-bandEdge n*(x+1) := by unfold bandEdge; ring
    rw [hh, Real.sin_nat_mul_pi_sub]
    ring
  · have hnx : -x ∉ interval := by intro h; exact hx ⟨by linarith [h.2],by linarith [h.1]⟩
    rw [sineTrial_zero_off n x hx, sineTrial_zero_off n (-x) hnx, mul_zero]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real BigOperators

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

@[simp] theorem frequencyWeight_nat (n : ℕ) : frequencyWeight (n:ℤ) = bandEdge n := by
  simp [frequencyWeight, bandEdge]

@[simp] theorem frequencyWeight_neg (n : ℤ) : frequencyWeight (-n) = frequencyWeight n := by
  simp [frequencyWeight]

theorem bandEdge_lt_of_nat_lt {n m : ℕ} (h : n < m) : bandEdge n < bandEdge m := by
  unfold bandEdge
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) Real.pi_pos)
    (by norm_num)

private theorem nat_lt_of_bandEdge_lt {n m : ℕ} (h : bandEdge n < bandEdge m) : n < m := by
  by_contra! h'
  exact h.not_ge (bandEdge_mono h')

/-- The non-strict Neumann lower bound, indexed by the existing ordered weak
modes. Only j real Fourier constraints are needed in the (j+1)-mode span. -/
theorem indexed_neumann_lower {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ} (hm : OrderedModes e u) (j : ℕ) :
    bandEdge j ≤ e j := by
  classical
  rcases hm with ⟨hmon,hpos,hw,hc,horth,hsep⟩
  let v : Fin (j+1) → ℝ → ℝ := fun i => u i.val
  let eig : Fin (j+1) → ℝ := fun i => e i.val
  have hv (i : Fin (j+1)) : IsWeakEigenfunction (v i) (eig i) := hw i.val
  have hvf (i : Fin (j+1)) : IsFormDomain (v i) := (hv i).1
  have hvc (i : Fin (j+1)) : Continuous (v i) := hc i.val
  have hvz (i : Fin (j+1)) : ∀ x ∉ interval, v i x = 0 := continuous_form_zero_off (hvf i) (hvc i)
  have ho (i k : Fin (j+1)) : pairing (v i) (v k) = if i = k then 1 else 0 := by
    change pairing (u i.val) (u k.val) = _
    rw [horth]
    simp only [Fin.val_inj]
  let M := fun (k : Fin j) (i : Fin (j+1)) =>
    (fourierCoeff (periodicExtension 1 (v i)) (k.val:ℤ)).re
  obtain ⟨a,ha,hM⟩ := exists_nonzero_coefficients (α := Fin (j+1)) (β := Fin j) (by simp) M
  let f := finiteTrial v a
  have hf : IsFormDomain f := finiteTrial_form hvf a
  have hfc : Continuous f := finiteTrial_continuous hvc a
  have hfz : ∀ x ∉ interval, f x = 0 := finiteTrial_zero_off hvz a
  have hmass : 0 < pairing f f := pairing_finiteTrial_positive hvf ho ha
  have hzero (k : ℕ) (hk : k < j) : fourierCoeff (periodicExtension 1 f) (k:ℤ) = 0 := by
    apply Complex.ext
    · change (fourierCoeff (periodicExtension 1 (finiteTrial v a)) (k:ℤ)).re = 0
      rw [coefficient_finiteTrial 1 (by norm_num) hvc hvz]
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact hM ⟨k,hk⟩
    · exact evenExtension_coeff_real hfc hfz _
  have hcuts : ∀ n : ℤ, frequencyWeight n < bandEdge j →
      fourierCoeff (periodicExtension 1 f) n = 0 := by
    have H (n : ℤ) (hn : 0 ≤ n) (hle : frequencyWeight n < bandEdge j) :
        fourierCoeff (periodicExtension 1 f) n = 0 := by
      have hn' : (n.toNat:ℤ) = n := Int.toNat_of_nonneg hn
      have hk : bandEdge n.toNat < bandEdge j := by
        simpa only [← frequencyWeight_nat, hn'] using hle
      simpa only [hn'] using hzero n.toNat (nat_lt_of_bandEdge_lt hk)
    intro n hn
    by_cases h : 0 ≤ n
    · exact H n h hn
    · have h' := H (-n) (neg_nonneg.mpr (le_of_not_ge h)) (by simpa only [frequencyWeight_neg] using hn)
      have hr := period4_coeff_neg (f := periodicExtension 1 f) (c := (1:ℂ)) (fun z => by
        simpa only [Complex.ofReal_one] using periodicExtension_reflection (Or.inl rfl) hfz z) n
      rw [hr, one_mul] at h'
      exact h'
  have hL := imageExtensionEnergy_lower (σ := 1) (Or.inl rfl) hfc hfz hf
    (a := bandEdge j) (by unfold bandEdge; positivity) hcuts
  have hR : energy f f ≤ e j * pairing f f := by
    rw [energy_finiteTrial_eigen hv ho a, pairing_finiteTrial_orthonormal hvf ho a, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hmon (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
  exact le_of_mul_le_mul_right (hL.trans ((imageExtensionEnergy_bracket hfc.measurable hf hfz).1.trans hR)) hmass

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex AddCircle
open OMA.S_mo_433746
open scoped ENNReal NNReal Real BigOperators

local instance : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

private theorem sineCombination_coeff {α : Type*} [Fintype α] (n : α → ℕ) (a : α → ℝ)
    (k : ℤ) :
    fourierCoeff (periodicExtension (-1) (finiteTrial (fun i => sineTrial (n i)) a)) k =
      ∑ i, (a i:ℂ)*
        (((if (n i:ℤ) = k then 1 else 0) : ℂ)-(if -(n i:ℤ) = k then 1 else 0))/(2*Complex.I) := by
  rw [coefficient_finiteTrial (-1) (by norm_num)
    (hc := fun i => sineTrial_continuous (n i)) (hz := fun i => sineTrial_zero_off (n i))]
  simp only [periodicExtension_sineTrial, period4Sine_fourierCoeff, mul_div_assoc]

/-- Any nonzero combination of distinct positive sine modes gives a genuine
trial vector, strictly below the largest Dirichlet frequency in its span. -/
theorem sineCombination_rayleigh {α : Type*} [Fintype α]
    {n : α → ℕ} (hInj : Function.Injective n) (hn : ∀ i, 0 < n i)
    {m : ℕ} (hM : ∀ i, n i ≤ m) {a : α → ℝ} (ha : a ≠ 0) :
    let f := finiteTrial (fun i => sineTrial (n i)) a
    IsFormDomain f ∧ 0 < pairing f f ∧ energy f f < bandEdge m*pairing f f := by
  classical
  let f := finiteTrial (fun i => sineTrial (n i)) a
  change IsFormDomain f ∧ 0 < pairing f f ∧ energy f f < bandEdge m*pairing f f
  have hf : IsFormDomain f := finiteTrial_form (fun i => sineTrial_form (n i)) _
  have hc : Continuous f := finiteTrial_continuous (fun i => sineTrial_continuous (n i)) _
  have hz : ∀ x ∉ interval, f x = 0 := finiteTrial_zero_off (fun i => sineTrial_zero_off (n i)) _
  have hex : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨i,hi⟩ := hex
  have hci : fourierCoeff (periodicExtension (-1) f) (n i:ℤ) = (a i:ℂ)/(2*Complex.I) := by
    change fourierCoeff (periodicExtension (-1) (finiteTrial (fun i => sineTrial (n i)) a)) (n i:ℤ) = _
    rw [sineCombination_coeff]
    rw [Finset.sum_eq_single i]
    · have hnot : -(n i:ℤ) ≠ (n i:ℤ) := by have H := hn i; omega
      simp [hnot]
    · intro k hk hki
      have h₂ : (n k:ℤ) ≠ (n i:ℤ) := by
        intro he
        exact hki (hInj (Int.ofNat.inj he))
      have h₃ : -(n k:ℤ) ≠ (n i:ℤ) := by have H := hn i; omega
      simp [h₂,h₃]
    · simp
  have hcnz : fourierCoeff (periodicExtension (-1) f) (n i:ℤ) ≠ 0 := by
    rw [hci]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hi) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hSum := periodicExtension_mass_tsum (σ := -1) (Or.inr rfl) hc hz hf
  have hmpos : 0 < pairing f f := by
    have H : 0 < ENNReal.ofReal (pairing f f/2) := by
      rw [← hSum]
      exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hcnz))).trans_le (ENNReal.le_tsum (n i:ℤ))
    exact (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp (ENNReal.ofReal_pos.mp H)
  have hfreq : ∀ k : ℤ, bandEdge m < frequencyWeight k → fourierCoeff (periodicExtension (-1) f) k = 0 := by
    intro k hk
    change fourierCoeff (periodicExtension (-1) (finiteTrial (fun i => sineTrial (n i)) a)) k = _
    rw [sineCombination_coeff, Finset.sum_eq_zero]
    intro i hi
    have hn' : bandEdge (n i) ≤ bandEdge m := bandEdge_mono (hM i)
    have h₁ : (n i:ℤ) ≠ k := fun he => by
      rw [← he, frequencyWeight_nat] at hk
      exact hk.not_ge hn'
    have h₂ : -(n i:ℤ) ≠ k := fun he => by
      rw [← he, frequencyWeight_neg, frequencyWeight_nat] at hk
      exact hk.not_ge hn'
    simp [h₁,h₂]
  exact ⟨hf,hmpos,(imageExtensionEnergy_strict_dirichlet hc hf hz hmpos).trans_le
    (imageExtensionEnergy_upper (Or.inr rfl) hc hz hf (by unfold bandEdge; positivity) hfreq)⟩

theorem indexed_dirichlet_upper {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ} (hm : OrderedModes e u) (j : ℕ) :
    e j < bandEdge (j+1) := by
  classical
  let n : Fin (j+1) → ℕ := fun i => i.val+1
  let v : Fin (j+1) → ℝ → ℝ := fun i => sineTrial (n i)
  let A (k : Fin j) (i : Fin (j+1)) := pairing (v i) (u k.val)
  obtain ⟨a,ha,hA⟩ := exists_nonzero_coefficients (α := Fin (j+1)) (β := Fin j) (by simp) A
  let f := finiteTrial v a
  obtain ⟨hf,hMass,he⟩ := sineCombination_rayleigh (n := n)
    (by intro i k h; apply Fin.ext; exact Nat.succ.inj h) (fun i => by unfold n; omega)
    (fun i => Nat.succ_le_of_lt i.isLt) ha
  have hord (k : ℕ) (hk : k < j) : pairing f (u k) = 0 := by
    change pairing (finiteTrial v a) (u k) = _
    rw [pairing_finiteTrial_left (fun i => (sineTrial_form (n i)).1) ((hm.2.2.1 k).1.1)]
    exact hA ⟨k,hk⟩
  have hL := tail_rayleigh_of_modes hm j f hf hord
  exact lt_of_mul_lt_mul_right (hL.trans_lt he) hMass.le

/-- Combined Neumann and strict Dirichlet indexed brackets. -/
theorem bands_of_form_comparisons {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ} (hm : OrderedModes e u) :
    InBands e := fun j => ⟨indexed_neumann_lower hm j, indexed_dirichlet_upper hm j⟩

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real BigOperators

private theorem parity_of_one_band_test {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : OrderedModes e u) (hb : InBands e) (hr : TailRayleigh e u) {j : ℕ}
    (ht : ∃ f : ℝ → ℝ, IsFormDomain f ∧ (∀ x, f (-x) = modeSign j * f x) ∧
      0 < pairing f f ∧ (∀ k < j, pairing f (u k) = 0) ∧
      energy f f < bandEdge (j+1) * pairing f f) :
    ∀ x, u j (-x) = if j % 2 = 0 then u j x else -u j x := by
  rcases hm with ⟨hmon, hpos, hw, hc, horth, hsep⟩
  have hstr := strictly_ordered_of_bands hb
  intro x
  obtain ⟨f, hf, hfs, hfm, hfo, hfe⟩ := ht
  have hfn : pairing f (u j) ≠ 0 := by
    intro hz
    have hl := hr (j+1) f hf (fun k hk =>
      ((Nat.lt_succ_iff.mp hk).lt_or_eq).elim (hfo k) (fun h => h ▸ hz))
    have hh := mul_le_mul_of_nonneg_right (hb (j+1)).1 hfm.le
    exact (hfe.not_ge (hh.trans hl))
  let v := reflect (u j)
  let c := pairing v (u j)
  have hv := weak_reflect (hw j)
  have hcoeff (k : ℕ) : pairing v (u k) = pairing (fun y => c * u j y) (u k) := by
    rw [pairing_mul_left, horth]
    by_cases h : j = k
    · subst k
      simp [c]
    · rw [if_neg h, mul_zero]
      exact mode_orthogonal_of_ne hv (hw k) (fun he => h (hstr.injective he))
  have hv_ae := hsep v (fun y => c*u j y) hv.1 (const_mul_form (hw j).1 c) hcoeff
  have hproj : pairing f v = c * pairing f (u j) := by
    rw [pairing_congr_right f hv_ae, pairing_comm f, pairing_mul_left, pairing_comm (u j)]
  have hrf : reflect f = fun y => modeSign j * f y := funext hfs
  have hfv : pairing f v = modeSign j * pairing f (u j) := by
    have H := reflect_pairing (reflect f) (u j)
    change pairing (reflect (reflect f)) v = pairing (reflect f) (u j) at H
    have hn : reflect (reflect f) = f := by funext y; simp [reflect]
    rw [hn, hrf, pairing_mul_left] at H
    exact H
  have hcs : c = modeSign j :=
    mul_right_cancel₀ hfn (hproj.symm.trans hfv)
  have hv_eq : v = fun y => c * u j y :=
    Measure.eq_of_ae_eq hv_ae ((hc j).comp continuous_neg) (continuous_const.mul (hc j))
  change v x = _
  rw [congrFun hv_eq x, hcs]
  by_cases h : j % 2 = 0 <;> simp [modeSign, h]

private theorem pairing_orthogonal_of_signs {f g : ℝ → ℝ} {r s : ℝ}
    (hf : ∀ x, f (-x) = r*f x) (hg : ∀ x, g (-x) = s*g x) (hrs : r*s = -1) :
    pairing f g = 0 := by
  have H := reflect_pairing f g
  have HE : pairing (reflect f) (reflect g) = (r*s)*pairing f g := by
    have Hf : reflect f = fun x => r*f x := funext hf
    have Hg : reflect g = fun x => s*g x := funext hg
    rw [Hf,Hg,pairing_mul_left,pairing_comm f,pairing_mul_left,pairing_comm g,mul_assoc]
  rw [HE,hrs,neg_one_mul] at H
  linarith

private theorem product_modeSign_of_different_residue {j k : ℕ} (h : j%2 ≠ k%2) :
    modeSign j*modeSign k = -1 := by
  have hj : j%2 < 2 := Nat.mod_lt _ (by decide)
  have hk : k%2 < 2 := Nat.mod_lt _ (by decide)
  by_cases he : j%2 = 0
  · have hn : k%2 ≠ 0 := by omega
    simp [modeSign, he, hn]
  · have hn : k%2 = 0 := by omega
    simp [modeSign, he, hn]

private theorem sineTrial_parity_index (j i : ℕ) (x : ℝ) :
    sineTrial (2*i+j%2+1) (-x) = modeSign j * sineTrial (2*i+j%2+1) x := by
  rw [sineTrial_parity, neg_one_pow_eq_pow_mod_two, modeSign]
  have h : j%2 < 2 := Nat.mod_lt _ (by decide)
  by_cases he : j%2 = 0
  · have hm : (2*i+j%2+1)%2 = 1 := by omega
    simp [he,hm]
  · have hm : (2*i+j%2+1)%2 = 0 := by omega
    simp [he,hm]

/-- At each index, constrain only the earlier modes of the same parity.
The lower and upper spectral brackets are already independent of parity,
so induction on the index is not circular. -/
theorem parityTests_of_form_comparisons {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : OrderedModes e u) : ParityTests u := by
  classical
  have hb := bands_of_form_comparisons hm
  have hr := tail_rayleigh_of_modes hm
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let d := j/2
    let n : Fin (d+1) → ℕ := fun i => 2*i.val+j%2+1
    let v : Fin (d+1) → ℝ → ℝ := fun i => sineTrial (n i)
    let T (k : Fin d) (i : Fin (d+1)) := pairing (v i) (u (2*k.val+j%2))
    obtain ⟨a,ha,hA⟩ := exists_nonzero_coefficients (α := Fin (d+1)) (β := Fin d) (by simp) T
    let f := finiteTrial v a
    have hnp : ∀ i, 0 < n i := by intro i; unfold n; omega
    have hn' : ∀ i, n i ≤ j+1 := by
      intro i
      have hi := i.isLt
      unfold d at hi
      unfold n
      omega
    obtain ⟨hf,hMass,he⟩ := sineCombination_rayleigh (n := n)
      (by intro i k h; apply Fin.ext; unfold n at h; omega) hnp hn' ha
    have hpar (x : ℝ) : f (-x) = modeSign j*f x := by
      unfold f finiteTrial
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hm := sineTrial_parity_index j i.val x
      change a i * sineTrial (2*i.val+j%2+1) (-x) =
        modeSign j * (a i*sineTrial (2*i.val+j%2+1) x)
      rw [hm]
      ring
    have hord (k : ℕ) (hk : k < j) : pairing f (u k) = 0 := by
      by_cases h : j%2 = k%2
      · have hk' : k/2 < d := by unfold d; omega
        have hK : 2*(k/2)+j%2 = k := by omega
        change pairing (finiteTrial v a) (u k) = _
        rw [pairing_finiteTrial_left (fun i => (sineTrial_form (n i)).1) ((hm.2.2.1 k).1.1)]
        have hh := hA ⟨k/2,hk'⟩
        change (∑ i, a i*pairing (v i) (u (2*(k/2)+j%2))) = 0 at hh
        simpa only [hK] using hh
      · have hp : ∀ x, u k (-x) = if k%2 = 0 then u k x else -u k x :=
          parity_of_one_band_test hm hb hr (ih k hk)
        have hK (x : ℝ) : u k (-x) = modeSign k*u k x := by
          rw [hp, modeSign]
          split <;> simp
        exact pairing_orthogonal_of_signs hpar hK (product_modeSign_of_different_residue h)
    exact ⟨f,hf,hpar,hMass,hord,he⟩

theorem indexed_modes_parity {e : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hm : OrderedModes e u) :
    ∀ j x, u j (-x) = if j % 2 = 0 then u j x else -u j x :=
  parity_of_band_tests hm (bands_of_form_comparisons hm) (tail_rayleigh_of_modes hm)
    (parityTests_of_form_comparisons hm)

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

/-- The nonnegative real density of the half-line endpoint correction. -/
noncomputable def endpointDensity (s : ℝ) : ℝ := profileScale*(halfLineDensity (-s)).im

theorem endpointDensity_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ endpointDensity s :=
  mul_nonneg (Real.exp_pos _).le (density_im_nonneg_le (neg_neg_of_pos hs)).1

theorem endpointDensity_le_linear {s : ℝ} (hs : 0 < s) :
    endpointDensity s ≤ (2*profileScale/Real.pi)*s := by
  unfold endpointDensity
  have H := (density_im_nonneg_le (neg_neg_of_pos hs)).2
  rw [neg_neg] at H
  exact (mul_le_mul_of_nonneg_left H (show 0 ≤ profileScale from (Real.exp_pos _).le)).trans_eq (by ring)

theorem endpointDensity_measurable : Measurable endpointDensity := by
  exact measurable_const.mul (Complex.continuous_im.measurable.comp
    (halfLineDensity_measurable.comp measurable_neg))

/-- The exact Laplace representation also holds at the positive-side endpoint.
Its value at zero is sin(π/8), since the trace vanishes there. -/
theorem halfLineTrace_eq_sine_sub_laplace {x : ℝ} (hx : 0 ≤ x) :
    Real.sin (x+Real.pi/8)-halfLineTrace x =
      ∫ s in Ioi (0:ℝ), endpointDensity s*Real.exp (-s*x) := by
  let f := fun t => halfLineDensity t * Complex.exp ((t:ℂ)*(x:ℂ))
  have hg : IntegrableOn f (Iio (0:ℝ)) :=
    profileLaplace_integrable measurableSet_Iio (fun t ht =>
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) hx)
  have hi := _root_.integral_im hg
  change (∫ t in Iio (0 : ℝ), (f t).im) = (∫ t in Iio (0 : ℝ), f t).im at hi
  have hw : (phaseWave (x:ℂ)).im = Real.sin (x+Real.pi/8) := by
    simp [phaseWave, Complex.mul_re, Complex.mul_im, Complex.exp_im]
  have hID : Real.sin (x+Real.pi/8)-halfLineTrace x =
      profileScale*(∫ t in Iio (0 : ℝ), (f t).im) := by
    unfold halfLineTrace halfLineProfile
    rw [if_pos (show 0 ≤ (x:ℂ).re from hx), Complex.sub_im, hw, sub_sub_cancel,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change profileScale*(∫ t in Iio (0:ℝ), f t).im = _
    rw [← hi]
  have hR (t : ℝ) : (f (-t)).im = (halfLineDensity (-t)).im*Real.exp (-t*x) := by
    simp only [f, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_add]
  have H := integral_comp_neg_Ioi (0:ℝ) (fun t => (f t).im)
  rw [neg_zero, integral_Iic_eq_integral_Iio] at H
  rw [hID, ← H]
  simp_rw [hR, endpointDensity, mul_assoc, integral_const_mul]

theorem endpointDensity_total :
    (∫ s in Ioi (0:ℝ), endpointDensity s) = Real.sin (Real.pi/8) := by
  have H := halfLineTrace_eq_sine_sub_laplace (x := 0) le_rfl
  have h0 : halfLineTrace 0 = 0 := halfLineProfile_dirichlet le_rfl
  simpa only [zero_add, h0, sub_zero, mul_zero, Real.exp_zero, mul_one] using H.symm

private theorem seedDominant_bound (t : ℝ) :
    Real.sqrt (2+|t|)/(Real.pi*(1+t^2)) ≤ (Real.sqrt 3/Real.pi)*(1+t^2)^((-3:ℝ)/4) := by
  have hp : 0 < 1+t^2 := by positivity
  have hsq : 0 ≤ 2+|t| := by positivity
  have ha : 2+|t| ≤ 3 * Real.sqrt (1+t^2) := by
    apply (sq_le_sq₀ hsq (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hp.le]
    nlinarith only [sq_nonneg (2*|t|-1), sq_abs t]
  have hb : Real.sqrt (2+|t|) ≤ Real.sqrt 3 * (1+t^2)^((1:ℝ)/4) := by
    have H := Real.sqrt_le_sqrt ha
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at H
    simpa only [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,
      show (1/2:ℝ)*(1/2)=1/4 by ring] using H
  have he : (Real.sqrt 3/Real.pi) * (1+t^2)^((-3:ℝ)/4) =
      (Real.sqrt 3 * (1+t^2)^((1:ℝ)/4))/(Real.pi*(1+t^2)) := by
    rw [show (-3:ℝ)/4 = (1:ℝ)/4-1 by ring, Real.rpow_sub hp, Real.rpow_one]
    field_simp [hp.ne', Real.pi_ne_zero]
  rw [he]
  exact div_le_div_of_nonneg_right hb (by positivity)

theorem endpointDensity_quarter_integrable :
    IntegrableOn (fun s => s^((1:ℝ)/4) * endpointDensity s) (Ioi 0) := by
  let C := profileScale*(Real.sqrt 3/Real.pi)
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 5/4) (by norm_num)
  have hInt : IntegrableOn (fun s => C * (1+s^2)^((-5:ℝ)/8)) (Ioi 0) := by
    have hi : IntegrableOn (fun s : ℝ => (1+s^2)^((-5:ℝ)/8)) (Ioi 0) := by
      simpa only [Real.norm_eq_abs, sq_abs, show -(5/4:ℝ)/2=(-5:ℝ)/8 by ring] using h.integrableOn
    exact Integrable.const_mul hi C
  have hm := endpointDensity_measurable
  refine hInt.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  have hDn : ‖halfLineDensity (-s)‖ ≤ (Real.sqrt 3/Real.pi)*(1+s^2)^((-3:ℝ)/4) := by
    calc
      _ ≤ Real.sqrt (2+|-s|)/(Real.pi*(1+(-s)^2)) := by
        rw [halfLineDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h₂ : Real.sqrt (1+|-s|) ≤ Real.sqrt (2+|-s|) := Real.sqrt_le_sqrt (by linarith)
        simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
          mul_le_mul_of_nonneg_left ((exp_halfLineLogFactor_real_bound (-s)).trans h₂)
            (show 0 ≤ (Real.pi*(1+(-s)^2))⁻¹ by positivity)
      _ ≤ _ := by simpa only [neg_sq] using seedDominant_bound (-s)
  have hdom : endpointDensity s ≤ C*(1+s^2)^((-3:ℝ)/4) := by
    unfold endpointDensity C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.im_le_norm _).trans hDn)
      (show 0 ≤ profileScale from (Real.exp_pos _).le)
  have hpow : s^((1:ℝ)/4) ≤ (1+s^2)^((1:ℝ)/8) := by
    rw [show (1:ℝ)/4=2*(1/8:ℝ) by ring, Real.rpow_mul hs'.le, Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (endpointDensity_nonneg hs'))]
  calc
    _ ≤ (1+s^2)^((1:ℝ)/8)*(C*(1+s^2)^((-3:ℝ)/4)) :=
      mul_le_mul hpow hdom (endpointDensity_nonneg hs') (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add (by positivity : 0 < 1+s^2)]
      norm_num

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology Complex
open scoped ENNReal NNReal Real

/-- Laplace moments of the endpoint density. The index tracks differentiation,
without needing a finite first moment at zero. -/
noncomputable def endpointMoment (k : ℕ) (x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), endpointDensity s*s^k*Real.exp (-s*x)

private theorem power_exp_integrableOn (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => s^k*Real.exp (-s*x)) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := (k:ℝ)) (b := x) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) hx
  simpa only [Real.rpow_natCast, Real.rpow_one, show ∀ s : ℝ, -x*s = -s*x by intro s; ring] using H

private noncomputable def densityLinearConstant : ℝ := 2*profileScale/Real.pi

private theorem densityLinearConstant_nonneg : 0 ≤ densityLinearConstant := by
  unfold densityLinearConstant profileScale
  positivity

private theorem endpointMoment_integrand_bound (k : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ‖endpointDensity s*s^k*Real.exp (-s*x)‖ ≤
      densityLinearConstant*(s^(k+1)*Real.exp (-s*x)) := by
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (endpointDensity_nonneg hs) (by positivity))
    (Real.exp_pos _).le), pow_succ]
  calc
    _ ≤ (densityLinearConstant*s)*s^k*Real.exp (-s*x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (endpointDensity_le_linear hs) (by positivity)) (by positivity)
    _ = _ := by ring

theorem endpointMoment_integrableOn (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => endpointDensity s*s^k*Real.exp (-s*x)) (Ioi 0) := by
  have hm := endpointDensity_measurable
  refine ((power_exp_integrableOn (k+1) hx).const_mul densityLinearConstant).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with s hs
  exact endpointMoment_integrand_bound k hs x

theorem endpointMoment_nonneg (k : ℕ) (x : ℝ) : 0 ≤ endpointMoment k x := by
  apply setIntegral_nonneg measurableSet_Ioi
  exact fun s hs => mul_nonneg (mul_nonneg (endpointDensity_nonneg hs)
    (pow_nonneg (le_of_lt hs) _)) (Real.exp_pos _).le

theorem endpointMoment_zero_eq {x : ℝ} (hx : 0 ≤ x) :
    endpointMoment 0 x = Real.sin (x+Real.pi/8)-halfLineTrace x := by
  simpa only [endpointMoment, pow_zero, mul_one] using (halfLineTrace_eq_sine_sub_laplace hx).symm

theorem endpointMoment_hasDerivAt (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (endpointMoment k) (-endpointMoment (k+1) x) x := by
  have hm := endpointDensity_measurable
  let μ := volume.restrict (Ioi (0:ℝ))
  let F (t s : ℝ) := endpointDensity s*s^k*Real.exp (-s*t)
  let F' (t s : ℝ) := -(endpointDensity s*s^(k+1)*Real.exp (-s*t))
  have H : Integrable (F' x) μ ∧
      HasDerivAt (fun t => ∫ s, F t s ∂μ) (∫ s, F' x s ∂μ) x :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := x)
    (bound := fun s : ℝ => densityLinearConstant*(s^(k+2)*Real.exp (-s*(x/2))))
    (s := Ioi (x/2)) (Ioi_mem_nhds (by linarith)) (Eventually.of_forall (fun t => by unfold F; fun_prop))
    (endpointMoment_integrableOn k hx) (by unfold F'; fun_prop)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with s hs t ht
      change ‖-(endpointDensity s*s^(k+1)*Real.exp (-s*t))‖ ≤ _
      rw [norm_neg]
      refine (endpointMoment_integrand_bound (k+1) hs t).trans ?_
      apply mul_le_mul_of_nonneg_left _ densityLinearConstant_nonneg
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_lt ht) (neg_nonpos.mpr (le_of_lt hs)))) (pow_nonneg (le_of_lt hs) _))
    ((power_exp_integrableOn (k+2) (half_pos hx)).const_mul densityLinearConstant)
    (Eventually.of_forall (fun s t _ => by
      have h := ((((hasDerivAt_id t).const_mul (-s)).exp).const_mul (endpointDensity s*s^k))
      have he : F' t s = endpointDensity s*s^k*(Real.exp (-s*t)*(-s*1)) := by
        dsimp [F']
        rw [pow_succ]
        ring
      rw [he]
      exact h))
  have hI : (∫ s, F' x s ∂μ) = -endpointMoment (k+1) x := by
    simp only [F', μ, endpointMoment, integral_neg]
  have h := H.2
  rw [hI] at h
  exact h

private theorem power_exp_integral_scale (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ s in Ioi (0:ℝ), s^k*Real.exp (-s*x)) =
      (∫ s in Ioi (0:ℝ), s^k*Real.exp (-s))/x^(k+1) := by
  have he (s : ℝ) : s^k*Real.exp (-s*x) = (x^k)⁻¹*((x*s)^k*Real.exp (-(x*s))) := by
    rw [mul_pow, show -(x*s)= -s*x by ring]
    field_simp [hx.ne']
  simp_rw [he, integral_const_mul]
  rw [integral_comp_mul_left_Ioi (fun s : ℝ => s^k*Real.exp (-s)) 0 hx, mul_zero, smul_eq_mul]
  rw [pow_succ]
  field_simp [hx.ne']

theorem endpointMoment_far_bound (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 < x → endpointMoment k x ≤ B/x^(k+2) := by
  refine ⟨densityLinearConstant*(∫ s in Ioi (0:ℝ), s^(k+1)*Real.exp (-s)), ?_, ?_⟩
  · exact mul_nonneg densityLinearConstant_nonneg (setIntegral_nonneg measurableSet_Ioi
      (fun s hs => mul_nonneg (pow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le))
  intro x hx
  have H := setIntegral_mono_on (endpointMoment_integrableOn k hx)
    ((power_exp_integrableOn (k+1) hx).const_mul densityLinearConstant) measurableSet_Ioi
    (fun s hs => (le_abs_self _).trans (endpointMoment_integrand_bound k hs x))
  rw [integral_const_mul, power_exp_integral_scale (k+1) hx] at H
  exact H.trans_eq (by ring)

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

private noncomputable def quarterMass : ℝ :=
  ∫ s in Ioi (0:ℝ), s^((1:ℝ)/4)*endpointDensity s

private theorem quarterMass_nonneg : 0 ≤ quarterMass :=
  setIntegral_nonneg measurableSet_Ioi (fun s hs =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (endpointDensity_nonneg hs))

private theorem one_sub_exp_neg_le_quarter {v : ℝ} (hv : 0 ≤ v) :
    1-Real.exp (-v) ≤ v^((1:ℝ)/4) := by
  by_cases hv1 : v ≤ 1
  · have H := Real.add_one_le_exp (-v)
    have h₀ : v ≤ v^((1:ℝ)/4) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hv hv1 (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1)
    linarith
  · have H := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
      (le_of_not_ge hv1) (by norm_num : (0:ℝ) ≤ 1/4)
    rw [Real.one_rpow] at H
    linarith [Real.exp_pos (-v)]

private theorem threeQuarters_exp_bound {v : ℝ} (hv : 0 ≤ v) :
    v^((3:ℝ)/4)*Real.exp (-v) ≤ 1 := by
  have H : v^((3:ℝ)/4) ≤ 1+v := by
    by_cases h : v ≤ 1
    · have h' := Real.rpow_le_rpow hv h (by norm_num : (0:ℝ) ≤ 3/4)
      rw [Real.one_rpow] at h'
      linarith
    · have h' := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (by norm_num : (3:ℝ)/4 ≤ 1)
      rw [Real.rpow_one] at h'
      linarith
  calc
    _ ≤ Real.exp v * Real.exp (-v) :=
      mul_le_mul_of_nonneg_right (H.trans (by linarith [Real.add_one_le_exp v])) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem endpointMoment_one_near_bound {x : ℝ} (hx : 0 < x) :
    endpointMoment 1 x ≤ quarterMass*x^((-3:ℝ)/4) := by
  have H (s : ℝ) (hs : 0 < s) : endpointDensity s*s^1*Real.exp (-s*x) ≤
      (s^((1:ℝ)/4)*endpointDensity s)*x^((-3:ℝ)/4) := by
    have H₀ := threeQuarters_exp_bound (mul_nonneg hs.le hx.le)
    have he : s^((1:ℝ)/4)*x^((-3:ℝ)/4)*((s*x)^((3:ℝ)/4)*Real.exp (-s*x)) =
        s*Real.exp (-s*x) := by
      rw [Real.mul_rpow hs.le hx.le]
      have h₁ : s^((1:ℝ)/4)*s^((3:ℝ)/4) = s := by
        rw [← Real.rpow_add hs, show (1:ℝ)/4+3/4 = 1 by ring, Real.rpow_one]
      have h₂ : x^((-3:ℝ)/4)*x^((3:ℝ)/4) = 1 := by
        rw [← Real.rpow_add hx, show (-3:ℝ)/4+3/4 = 0 by ring, Real.rpow_zero]
      calc
        _ = (s^((1:ℝ)/4)*s^((3:ℝ)/4))*(x^((-3:ℝ)/4)*x^((3:ℝ)/4))*Real.exp (-s*x) := by ring
        _ = _ := by rw [h₁, h₂, mul_one]
    have h₁ : s*Real.exp (-s*x) ≤ s^((1:ℝ)/4)*x^((-3:ℝ)/4) := by
      rw [← he]
      simpa only [mul_one, neg_mul] using mul_le_mul_of_nonneg_left H₀ (by positivity :
        0 ≤ s^((1:ℝ)/4)*x^((-3:ℝ)/4))
    rw [pow_one, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ (endpointDensity_nonneg hs)).trans_eq (by ring)
  have hi := endpointDensity_quarter_integrable.mul_const (x^((-3:ℝ)/4))
  simpa only [endpointMoment, quarterMass, integral_mul_const] using
    setIntegral_mono_on (endpointMoment_integrableOn 1 hx) hi measurableSet_Ioi H

theorem halfLineTrace_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt halfLineTrace (Real.cos (x+Real.pi/8)+endpointMoment 1 x) x := by
  have H := (((hasDerivAt_id x).add_const (Real.pi/8)).sin).sub (endpointMoment_hasDerivAt 0 hx)
  simp only [id_eq, mul_one, sub_neg_eq_add, zero_add] at H
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  change halfLineTrace y = Real.sin (y+Real.pi/8)-endpointMoment 0 y
  rw [endpointMoment_zero_eq (le_of_lt hy), sub_sub_cancel]

theorem halfLineTrace_deriv_bound {x : ℝ} (hx : 0 < x) :
    |deriv halfLineTrace x| ≤ 1+quarterMass*x^((-3:ℝ)/4) := by
  rw [(halfLineTrace_hasDerivAt hx).deriv]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · rw [abs_of_nonneg (endpointMoment_nonneg 1 x)]
    exact endpointMoment_one_near_bound hx

private theorem endpointMoment_zero_difference {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |endpointMoment 0 x-endpointMoment 0 y| ≤ quarterMass*(y-x)^((1:ℝ)/4) := by
  have hd : IntegrableOn endpointDensity (Ioi (0:ℝ)) := by
    have H : Integrable (fun s : ℝ => halfLineDensity (-s)) :=
      ((Measure.measurePreserving_neg volume).integrable_comp
        halfLineDensity_integrable.aestronglyMeasurable).mpr halfLineDensity_integrable
    exact (H.im.const_mul profileScale).integrableOn
  have H (z : ℝ) (hz : 0 ≤ z) :
      IntegrableOn (fun s => endpointDensity s*Real.exp (-s*z)) (Ioi 0) := by
    have hm := endpointDensity_measurable
    refine hd.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (endpointDensity_nonneg hs) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (endpointDensity_nonneg hs)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hs)) hz))
  have hy := hx.trans hxy
  simp only [endpointMoment, pow_zero, mul_one]
  rw [← integral_sub (H x hx) (H y hy)]
  have he (s : ℝ) : endpointDensity s*Real.exp (-s*x)-endpointDensity s*Real.exp (-s*y) =
      endpointDensity s*Real.exp (-s*x)*(1-Real.exp (-(s*(y-x)))) := by
    rw [mul_sub, mul_one, mul_assoc (endpointDensity s), ← Real.exp_add]
    congr 3
    ring
  simp_rw [he]
  have hnon (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : 0 ≤
      endpointDensity s*Real.exp (-s*x)*(1-Real.exp (-(s*(y-x)))) := by
    exact mul_nonneg (mul_nonneg (endpointDensity_nonneg hs) (Real.exp_pos _).le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt hs) (sub_nonneg.mpr hxy)))))
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi hnon)]
  have heq : IntegrableOn (fun s => endpointDensity s*Real.exp (-s*x)*(1-Real.exp (-(s*(y-x))))) (Ioi 0) :=
    ((H x hx).sub (H y hy)).congr (Eventually.of_forall he)
  rw [quarterMass, ← integral_mul_const]
  refine setIntegral_mono_on heq (endpointDensity_quarter_integrable.mul_const _) measurableSet_Ioi ?_
  intro s hs
  have hsa : 0 ≤ s := le_of_lt hs
  have hex : Real.exp (-s*x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
  calc
    _ ≤ (endpointDensity s*1)*(s*(y-x))^((1:ℝ)/4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hex (endpointDensity_nonneg hs))
        (one_sub_exp_neg_le_quarter (mul_nonneg hsa (sub_nonneg.mpr hxy)))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hsa (sub_nonneg.mpr hxy)])))
        (mul_nonneg (endpointDensity_nonneg hs) zero_le_one)
    _ = _ := by rw [Real.mul_rpow hsa (sub_nonneg.mpr hxy)]; ring

/-- Uniform Hölder control for the zero extension of the half-line trace. -/
theorem halfLineTrace_quarter_holder :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ,
      |halfLineTrace x-halfLineTrace y| ≤ B*|x-y|^((1:ℝ)/4) := by
  obtain ⟨M,hM,hMb⟩ := bounded_trace
  let B := max (2*M) (1+quarterMass)
  have hB : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have H (x y : ℝ) (hxy : x ≤ y) :
      |halfLineTrace x-halfLineTrace y| ≤ B*(y-x)^((1:ℝ)/4) := by
    by_cases hfar : 1 ≤ y-x
    · have hp : 1 ≤ (y-x)^((1:ℝ)/4) := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hfar
          (by norm_num : (0:ℝ) ≤ 1/4)
      exact (abs_sub _ _).trans ((by linarith [hMb x,hMb y] : _ ≤ 2*M).trans
        ((le_max_left _ _).trans (le_mul_of_one_le_right hB hp)))
    have hh (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hdiff : b-a ≤ y-x) :
        |halfLineTrace a-halfLineTrace b| ≤ B*(y-x)^((1:ℝ)/4) := by
      have hb := ha.trans hab
      have he := endpointMoment_zero_difference ha hab
      have hw := Real.abs_sin_sub_sin_le (a+Real.pi/8) (b+Real.pi/8)
      rw [show (a+Real.pi/8)-(b+Real.pi/8)=a-b by ring, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)] at hw
      have hδ : y-x ≤ (y-x)^((1:ℝ)/4) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (sub_nonneg.mpr hxy) (le_of_not_ge hfar)
          (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1)
      rw [endpointMoment_zero_eq ha, endpointMoment_zero_eq hb] at he
      have hf : halfLineTrace a-halfLineTrace b =
          (Real.sin (a+Real.pi/8)-Real.sin (b+Real.pi/8)) -
          ((Real.sin (a+Real.pi/8)-halfLineTrace a)-(Real.sin (b+Real.pi/8)-halfLineTrace b)) := by ring
      rw [hf]
      refine (abs_sub _ _).trans ((add_le_add (hw.trans (hdiff.trans hδ))
        (he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hab) hdiff (by norm_num))
          quarterMass_nonneg))).trans ?_)
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    by_cases hx : 0 ≤ x
    · exact hh x y hx hxy le_rfl
    have hz (v : ℝ) (hv : v ≤ 0) : halfLineTrace v = 0 := halfLineProfile_dirichlet hv
    by_cases hy : 0 ≤ y
    · simpa only [hz x (le_of_not_ge hx), hz 0 le_rfl] using hh 0 y le_rfl hy (by linarith)
    rw [hz x (le_of_not_ge hx), hz y (le_of_not_ge hy)]
    simp only [sub_self, abs_zero]
    positivity
  refine ⟨B,hB,fun x y => ?_⟩
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact H x y h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [abs_sub_comm (halfLineTrace y) (halfLineTrace x)] using H y x h

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

/-- Smooth right cutoff with a width of 2/3 and exact reflection complement. -/
noncomputable def spliceCutoff (x : ℝ) : ℝ := Real.smoothTransition ((3*x+1)/2)

theorem spliceCutoff_nonneg (x : ℝ) : 0 ≤ spliceCutoff x :=
  Real.smoothTransition.nonneg _

theorem spliceCutoff_le_one (x : ℝ) : spliceCutoff x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem spliceCutoff_zero {x : ℝ} (hx : x ≤ -1/3) : spliceCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem spliceCutoff_one {x : ℝ} (hx : 1/3 ≤ x) : spliceCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem spliceCutoff_contDiff {n : ℕ∞} : ContDiff ℝ n spliceCutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem spliceCutoff_reflect (x : ℝ) : spliceCutoff (-x) = 1-spliceCutoff x := by
  let t := (3*x+1)/2
  have he : (3*(-x)+1)/2 = 1-t := by dsimp [t]; ring
  change Real.smoothTransition ((3*(-x)+1)/2) = 1-Real.smoothTransition t
  rw [he]
  have H := Real.smoothTransition.pos_denom t
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1-t)) (expNegInvGlue t)]
  field_simp [H.ne']
  <;> ring

theorem modeCenter_pos (j : ℕ) : 0 < modeCenter j := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have he : modeCenter j = ((j:ℝ)/2+3/8)*Real.pi := by
    simp only [modeCenter,bandEdge,Nat.cast_succ]; ring
  rw [he]
  exact mul_pos (by linarith) Real.pi_pos

theorem modeCenter_linear_lower (j : ℕ) :
    (3*Real.pi/8)*((j:ℝ)+1) ≤ modeCenter j := by
  have H := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) Real.pi_pos.le
  unfold modeCenter bandEdge
  push_cast
  linarith

noncomputable def intervalQuasimode (j : ℕ) (x : ℝ) : ℝ :=
  (1-spliceCutoff x)*endpointTrace (-1) (modeCenter j) x +
    spliceCutoff x*((-1:ℝ)^j*endpointTrace (-1) (modeCenter j) (-x))

theorem intervalQuasimode_reflect (j : ℕ) (x : ℝ) :
    intervalQuasimode j (-x) = (-1:ℝ)^j*intervalQuasimode j x := by
  have he : ((-1:ℝ)^j)*(-1:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
  rw [intervalQuasimode, intervalQuasimode, spliceCutoff_reflect, neg_neg, sub_sub_cancel]
  linear_combination -(spliceCutoff x*endpointTrace (-1) (modeCenter j) (-x))*he

theorem intervalQuasimode_zero_off (j : ℕ) {x : ℝ} (hx : x ∉ interval) :
    intervalQuasimode j x = 0 := by
  have ho : x ≤ -1 ∨ 1 ≤ x := by
    change ¬ (-1 < x ∧ x < 1) at hx
    by_cases h : x ≤ -1
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩))
  rcases ho with h | h
  · rw [intervalQuasimode, spliceCutoff_zero (by linarith : x ≤ -1/3),
      endpointTrace_zero (modeCenter_pos j) h]
    ring
  · rw [intervalQuasimode, spliceCutoff_one (by linarith : 1/3 ≤ x),
      endpointTrace_zero (modeCenter_pos j) (show -x ≤ -1 by linarith)]
    ring

theorem endpointTrace_continuous (b μ : ℝ) : Continuous (endpointTrace b μ) := by
  unfold endpointTrace
  exact halfLineTrace_continuous.comp (by fun_prop)

theorem intervalQuasimode_continuous (j : ℕ) : Continuous (intervalQuasimode j) := by
  unfold intervalQuasimode
  have hh : Continuous spliceCutoff := (spliceCutoff_contDiff (n := 0)).continuous
  have hp := endpointTrace_continuous (-1) (modeCenter j)
  exact ((continuous_const.sub hh).mul hp).add (hh.mul (continuous_const.mul (hp.comp continuous_neg)))

theorem intervalQuasimode_contDiffOn (j : ℕ) : ContDiffOn ℝ 2 (intervalQuasimode j) interval := by
  have hcut : ContDiffOn ℝ 2 spliceCutoff interval := spliceCutoff_contDiff.contDiffOn
  have hf (a : ℝ → ℝ) (ha : ContDiff ℝ 2 a) (hm : MapsTo a interval (Ioi (0:ℝ))) :
      ContDiffOn ℝ 2 (fun x => halfLineTrace (a x)) interval :=
    (halfLineTrace_smooth.of_le (by simp)).comp ha.contDiffOn hm
  have h₁ : ContDiffOn ℝ 2 (endpointTrace (-1) (modeCenter j)) interval := by
    apply hf _ (by fun_prop)
    intro x hx
    exact mul_pos (modeCenter_pos j) (sub_pos.mpr hx.1)
  have h₂ : ContDiffOn ℝ 2 (fun x => endpointTrace (-1) (modeCenter j) (-x)) interval := by
    apply hf _ (by fun_prop)
    intro x hx
    exact mul_pos (modeCenter_pos j) (by linarith [hx.2] : 0 < -x - -1)
  exact ((contDiffOn_const.sub hcut).mul h₁).add (hcut.mul (contDiffOn_const.mul h₂))

theorem intervalQuasimode_mass_form (j : ℕ) :
    MemLp (intervalQuasimode j) 2 volume := by
  have hs : Function.support (intervalQuasimode j) ⊆ Icc (-1:ℝ) 1 := by
    intro x hx
    by_contra hn
    exact hx (intervalQuasimode_zero_off j (fun hi => hn (Ioo_subset_Icc_self hi)))
  have h := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  exact (intervalQuasimode_continuous j).memLp_of_hasCompactSupport h

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real Interval

/-- Left and right dilations of the nonoscillating correction. -/
noncomputable def leftRemainder (μ x : ℝ) : ℝ := endpointRemainder (μ*(x+1))

noncomputable def leftWave (μ x : ℝ) : ℝ := Real.sin (μ*(x+1)+Real.pi/8)

theorem endpointTrace_eq_wave_sub {μ x : ℝ} (hμ : 0 < μ) (hx : -1 < x) :
    endpointTrace (-1) μ x = leftWave μ x-leftRemainder μ x := by
  have ha : 0 < μ*(x+1) := mul_pos hμ (by linarith)
  simp only [endpointTrace, leftWave, leftRemainder, endpointRemainder, sub_neg_eq_add, if_pos ha,
    sub_sub_cancel]

theorem leftRemainder_nonneg (μ x : ℝ) : 0 ≤ leftRemainder μ x := by
  unfold leftRemainder endpointRemainder
  split_ifs with h
  · exact (halfLineTrace_tail h).1
  · rfl

theorem leftRemainder_scaled_integrable {μ : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Integrable F) : Integrable (fun x => F (μ*(x+1))) :=
  (measurePreserving_add_right volume (1:ℝ)).integrable_comp (hF.comp_mul_left' hμ.ne').aestronglyMeasurable |>.mpr (hF.comp_mul_left' hμ.ne')

theorem leftRemainder_scaled_integral {μ : ℝ} (hμ : 0 < μ) (F : ℝ → ℝ) :
    (∫ x, F (μ*(x+1))) = μ⁻¹*(∫ x, F x) := by
  rw [integral_add_right_eq_self (fun x => F (μ*x)) 1, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hμ), smul_eq_mul]

theorem intervalQuasimode_eq_wave_sub {j : ℕ} {x : ℝ} (hx : x ∈ interval) :
    intervalQuasimode j x = leftWave (modeCenter j) x -
      ((1-spliceCutoff x)*leftRemainder (modeCenter j) x +
        spliceCutoff x*((-1:ℝ)^j*leftRemainder (modeCenter j) (-x))) := by
  have hh : -1 < -x := by linarith [hx.2]
  have hw : leftWave (modeCenter j) (-x) = (-1:ℝ)^j*leftWave (modeCenter j) x := by
    simpa only [leftWave, show -x+1=1-x by ring] using endpoint_sine_matching j x
  have hσ : (-1:ℝ)^j*(-1:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
  rw [intervalQuasimode, endpointTrace_eq_wave_sub (modeCenter_pos j) hx.1,
    endpointTrace_eq_wave_sub (modeCenter_pos j) hh, hw]
  linear_combination (spliceCutoff x*leftWave (modeCenter j) x)*hσ

private theorem leftWave_mass_lower {μ : ℝ} (hμ : 0 < μ) :
    1-μ⁻¹ ≤ ∫ x in interval, (leftWave μ x)^2 := by
  let c := μ+Real.pi/8
  have H : (∫ x in interval, (leftWave μ x)^2) =
      μ⁻¹*(∫ x in μ*(-1)+c..μ*1+c, Real.sin x ^ 2) := by
    rw [interval, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    simpa only [leftWave, c, smul_eq_mul, show ∀ x : ℝ, μ*x+(μ+Real.pi/8)=μ*(x+1)+Real.pi/8 by intro x; ring]
      using intervalIntegral.integral_comp_mul_add (fun x : ℝ => Real.sin x ^ 2)
        (a := -1) (b := 1) hμ.ne' c
  rw [H, integral_sin_sq]
  have h1 (t : ℝ) : |Real.sin t * Real.cos t| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
      (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have hc : μ-1 ≤
      (Real.sin (μ*(-1)+c)*Real.cos (μ*(-1)+c) -
        Real.sin (μ*1+c)*Real.cos (μ*1+c)+(μ*1+c)-(μ*(-1)+c))/2 := by
    linarith [(abs_le.mp (h1 (μ*(-1)+c))).1, (abs_le.mp (h1 (μ*1+c))).2]
  have h := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hμ.le)
  have he : (1:ℝ)-μ⁻¹ = μ⁻¹*(μ-1) := by field_simp [hμ.ne']
  rw [he]
  exact h

private noncomputable def remainderSqMass : ℝ := ∫ x, (endpointRemainder x)^2

private theorem remainderSqMass_nonneg : 0 ≤ remainderSqMass :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem intervalQuasimode_error_squared {j : ℕ} {x : ℝ} (hx : x ∈ interval) :
    (intervalQuasimode j x-leftWave (modeCenter j) x)^2 ≤
      2*((leftRemainder (modeCenter j) x)^2+(leftRemainder (modeCenter j) (-x))^2) := by
  let R := leftRemainder (modeCenter j) x
  let S := leftRemainder (modeCenter j) (-x)
  let a := 1-spliceCutoff x
  let b := spliceCutoff x
  let σ := (-1:ℝ)^j
  have hR : 0 ≤ R := leftRemainder_nonneg _ _
  have hS : 0 ≤ S := leftRemainder_nonneg _ _
  have ha : 0 ≤ a := sub_nonneg.mpr (spliceCutoff_le_one _)
  have hb : 0 ≤ b := spliceCutoff_nonneg _
  have ha' : a ≤ 1 := by dsimp [a]; linarith [spliceCutoff_nonneg x]
  have hb' : b ≤ 1 := spliceCutoff_le_one _
  have hσ : |σ| = 1 := by simp [σ, abs_pow]
  rw [intervalQuasimode_eq_wave_sub hx]
  have he : |leftWave (modeCenter j) x -
      ((1-spliceCutoff x)*leftRemainder (modeCenter j) x +
        spliceCutoff x*((-1:ℝ)^j*leftRemainder (modeCenter j) (-x))) -
      leftWave (modeCenter j) x| ≤ R+S := by
    rw [show leftWave (modeCenter j) x-(a*R+b*(σ*S))-leftWave (modeCenter j) x = -(a*R+b*(σ*S)) by ring, abs_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg ha, abs_of_nonneg hb,
      abs_of_nonneg hR, abs_of_nonneg hS]
    exact add_le_add (mul_le_of_le_one_left hR ha') (mul_le_of_le_one_left hS hb')
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  exact hh.trans (by nlinarith only [sq_nonneg (R-S)])

theorem intervalQuasimode_mass_lower :
    ∃ N : ℕ, ∀ j ≥ N, 1/4 ≤ pairing (intervalQuasimode j) (intervalQuasimode j) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((16*remainderSqMass+2)/(3*Real.pi/8))
  refine ⟨N,?_⟩
  intro j hj
  let μ := modeCenter j
  let f := intervalQuasimode j
  let W := leftWave μ
  have hμ : 0 < μ := modeCenter_pos j
  have hLL := leftRemainder_scaled_integrable hμ endpointRemainder_sq_integrable
  change Integrable (fun x => (leftRemainder μ x)^2) at hLL
  have hRR : Integrable (fun x => (leftRemainder μ (-x))^2) :=
    ((Measure.measurePreserving_neg volume).integrable_comp hLL.aestronglyMeasurable).mpr hLL
  have hD₁ : IntegrableOn (fun x => (f x-W x)^2) interval :=
    (((intervalQuasimode_continuous j).sub (show Continuous W by unfold W leftWave; fun_prop)).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hD₂ : IntegrableOn (fun x => 2*((leftRemainder μ x)^2+(leftRemainder μ (-x))^2)) interval :=
    ((hLL.add hRR).const_mul 2).integrableOn
  have hError := setIntegral_mono_on hD₁ hD₂ measurableSet_Ioo (fun x hx => intervalQuasimode_error_squared hx)
  have hE : (∫ x in interval, (f x-W x)^2) ≤ 4*μ⁻¹*remainderSqMass := by
    refine hError.trans ?_
    have hF := setIntegral_le_integral (s := interval) ((hLL.add hRR).const_mul 2)
      (Eventually.of_forall (fun x => show 0 ≤ 2*((leftRemainder μ x)^2+(leftRemainder μ (-x))^2) by positivity))
    refine hF.trans_eq ?_
    rw [integral_const_mul]
    change 2*(∫ x, (leftRemainder μ x)^2+(leftRemainder μ (-x))^2) = 4*μ⁻¹*remainderSqMass
    rw [integral_add hLL hRR,
      integral_neg_eq_self (fun x => (leftRemainder μ x)^2) volume]
    change 2*((∫ x, endpointRemainder (μ*(x+1))^2)+(∫ x, endpointRemainder (μ*(x+1))^2)) = _
    rw [leftRemainder_scaled_integral hμ (fun x => endpointRemainder x ^2)]
    unfold remainderSqMass
    ring
  have hw : Continuous W := by unfold W leftWave; fun_prop
  have hW : IntegrableOn (fun x => W x^2) interval := (hw.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf : IntegrableOn (fun x => f x^2) interval :=
    (intervalQuasimode_mass_form j).integrable_sq.integrableOn
  have ha := setIntegral_mono_on (hW.const_mul (1/2)) (hf.add hD₁) measurableSet_Ioo
    (by intro x _; change (1/2)*W x^2 ≤ f x^2+(f x-W x)^2; nlinarith only [sq_nonneg (2*f x-W x)])
  change (∫ x in interval, f x^2+(f x-W x)^2) ≥ (∫ x in interval, (1/2)*W x^2) at ha
  rw [integral_add hf hD₁, integral_const_mul] at ha
  have hm := leftWave_mass_lower hμ
  have hμ' : 16*remainderSqMass+2 ≤ μ := by
    have H := (div_lt_iff₀ (by positivity : 0 < 3*Real.pi/8)).mp hN
    have h := (modeCenter_linear_lower j)
    have hcast : (N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith only [H,h,mul_nonneg (show 0 ≤ 3*Real.pi/8 by positivity) (sub_nonneg.mpr hcast), Real.pi_pos]
  have hinv : μ*μ⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
  have H := mul_le_mul_of_nonneg_right hμ' (inv_nonneg.mpr hμ.le)
  change 1/4 ≤ ∫ x in interval, f x*f x
  simp_rw [← pow_two]
  nlinarith only [ha,hE,hm,H,hinv]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

/-- On the left half the quasimode is the left half-line eigenfunction plus
this difference. The difference vanishes identically before the transition. -/
noncomputable def spliceDifference (j : ℕ) (x : ℝ) : ℝ :=
  intervalQuasimode j x-endpointTrace (-1) (modeCenter j) x

theorem spliceDifference_eq_cut (j : ℕ) (x : ℝ) :
    spliceDifference j x = spliceCutoff x *
      ((-1:ℝ)^j*endpointTrace (-1) (modeCenter j) (-x) - endpointTrace (-1) (modeCenter j) x) := by
  unfold spliceDifference intervalQuasimode
  ring

theorem spliceDifference_zero {j : ℕ} {x : ℝ} (hx : x ≤ -1/3) : spliceDifference j x = 0 := by
  rw [spliceDifference_eq_cut, spliceCutoff_zero hx, zero_mul]

theorem spliceDifference_continuous (j : ℕ) : Continuous (spliceDifference j) := by
  exact (intervalQuasimode_continuous j).sub (endpointTrace_continuous (-1) (modeCenter j))

theorem spliceDifference_eq_remainders {j : ℕ} {x : ℝ} (hx : x ∈ interval) :
    spliceDifference j x = spliceCutoff x *
      (leftRemainder (modeCenter j) x - (-1:ℝ)^j*leftRemainder (modeCenter j) (-x)) := by
  have hh : -1 < -x := by linarith [hx.2]
  have hw : leftWave (modeCenter j) (-x) = (-1:ℝ)^j*leftWave (modeCenter j) x := by
    simpa only [leftWave, show -x+1=1-x by ring] using endpoint_sine_matching j x
  have hσ : (-1:ℝ)^j*(-1:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
  rw [spliceDifference_eq_cut, endpointTrace_eq_wave_sub (modeCenter_pos j) hx.1,
    endpointTrace_eq_wave_sub (modeCenter_pos j) hh, hw]
  linear_combination (spliceCutoff x*leftWave (modeCenter j) x)*hσ

private theorem leftRemainder_eq_moment {μ x : ℝ} (hμ : 0 < μ) (hx : -1 < x) :
    leftRemainder μ x = endpointMoment 0 (μ*(x+1)) := by
  have ha : 0 < μ*(x+1) := mul_pos hμ (by linarith)
  rw [endpointMoment_zero_eq ha.le]
  simp only [leftRemainder, endpointRemainder, if_pos ha]

private theorem endpointMoment_scaled_bound (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ μ d : ℝ, 0 < μ → 1/3 ≤ d →
      μ^k*endpointMoment k (μ*d) ≤ B/μ^2 := by
  obtain ⟨C,hC,hCb⟩ := endpointMoment_far_bound k
  refine ⟨C*3^(k+2), by positivity, ?_⟩
  intro μ d hμ hd
  have hd0 : 0 < d := (by norm_num : (0:ℝ) < 1/3).trans_le hd
  have hpos : 0 < μ*d := mul_pos hμ hd0
  calc
    _ ≤ μ^k*(C/(μ*d)^(k+2)) := mul_le_mul_of_nonneg_left (hCb _ hpos) (by positivity)
    _ ≤ μ^k*(C/(μ/3)^(k+2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left hC (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hd hμ.le]) _
    _ = _ := by
      rw [div_pow, pow_add]
      field_simp [hμ.ne']
      <;> ring

noncomputable def localRemainder0 (j : ℕ) (x : ℝ) : ℝ :=
  endpointMoment 0 (modeCenter j*(x+1)) - (-1:ℝ)^j*endpointMoment 0 (modeCenter j*(1-x))

noncomputable def localRemainder1 (j : ℕ) (x : ℝ) : ℝ :=
  -(modeCenter j)*(endpointMoment 1 (modeCenter j*(x+1)) + (-1:ℝ)^j*endpointMoment 1 (modeCenter j*(1-x)))

noncomputable def localRemainder2 (j : ℕ) (x : ℝ) : ℝ :=
  (modeCenter j)^2*(endpointMoment 2 (modeCenter j*(x+1)) - (-1:ℝ)^j*endpointMoment 2 (modeCenter j*(1-x)))

private theorem localMoment_deriv_left (j k : ℕ) {x : ℝ} (hx : x ∈ interval) :
    HasDerivAt (fun y => endpointMoment k (modeCenter j*(y+1)))
      (-endpointMoment (k+1) (modeCenter j*(x+1))*modeCenter j) x := by
  have hp := mul_pos (modeCenter_pos j) (show 0 < x+1 by linarith [hx.1])
  have hd := (endpointMoment_hasDerivAt k hp).comp x (((hasDerivAt_id x).add_const 1).const_mul (modeCenter j))
  simpa only [Function.comp_def, mul_one, id_eq] using hd

private theorem localMoment_deriv_right (j k : ℕ) {x : ℝ} (hx : x ∈ interval) :
    HasDerivAt (fun y => endpointMoment k (modeCenter j*(1-y)))
      (endpointMoment (k+1) (modeCenter j*(1-x))*modeCenter j) x := by
  have hp := mul_pos (modeCenter_pos j) (show 0 < 1-x by linarith [hx.2])
  have hd := (endpointMoment_hasDerivAt k hp).comp x
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul (modeCenter j))
  simpa only [Function.comp_def, zero_sub, mul_neg, neg_mul_neg, neg_mul, neg_neg, mul_one, Pi.sub_apply, id_eq] using hd

theorem localRemainder0_deriv (j : ℕ) {x : ℝ} (hx : x ∈ interval) :
    HasDerivAt (localRemainder0 j) (localRemainder1 j x) x := by
  have hd := (localMoment_deriv_left j 0 hx).sub
    ((localMoment_deriv_right j 0 hx).const_mul ((-1:ℝ)^j))
  have he : localRemainder1 j x =
      -endpointMoment 1 (modeCenter j*(x+1))*modeCenter j -
        (-1:ℝ)^j*(endpointMoment 1 (modeCenter j*(1-x))*modeCenter j) := by
    unfold localRemainder1
    ring
  rw [he]
  exact hd

theorem localRemainder1_deriv (j : ℕ) {x : ℝ} (hx : x ∈ interval) :
    HasDerivAt (localRemainder1 j) (localRemainder2 j x) x := by
  have hd := ((localMoment_deriv_left j 1 hx).add
    ((localMoment_deriv_right j 1 hx).const_mul ((-1:ℝ)^j))).const_mul (-(modeCenter j))
  have he : localRemainder2 j x = -(modeCenter j)*
      (-endpointMoment 2 (modeCenter j*(x+1))*modeCenter j +
        (-1:ℝ)^j*(endpointMoment 2 (modeCenter j*(1-x))*modeCenter j)) := by
    unfold localRemainder2
    ring
  rw [he]
  exact hd

theorem spliceDifference_eq_local {j : ℕ} {x : ℝ} (hx : x ∈ interval) :
    spliceDifference j x = spliceCutoff x*localRemainder0 j x := by
  rw [spliceDifference_eq_remainders hx, localRemainder0, leftRemainder_eq_moment (modeCenter_pos j) hx.1,
    leftRemainder_eq_moment (modeCenter_pos j) (show -1 < -x by linarith [hx.2]),
    show -x+1=1-x by ring]

private theorem localRemainder_bounds :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j (x : ℝ), x ∈ Icc (-2/3:ℝ) (2/3) →
      |localRemainder0 j x| ≤ B/(modeCenter j)^2 ∧
      |localRemainder1 j x| ≤ B/(modeCenter j)^2 ∧
      |localRemainder2 j x| ≤ B/(modeCenter j)^2 := by
  obtain ⟨B0,hB0,h0⟩ := endpointMoment_scaled_bound 0
  obtain ⟨B1,hB1,h1⟩ := endpointMoment_scaled_bound 1
  obtain ⟨B2,hB2,h2⟩ := endpointMoment_scaled_bound 2
  refine ⟨2*(B0+B1+B2), by positivity, ?_⟩
  intro j x hx
  let μ := modeCenter j
  have hμ : 0 < μ := modeCenter_pos j
  have hL : 1/3 ≤ x+1 := by linarith [hx.1]
  have hR : 1/3 ≤ 1-x := by linarith [hx.2]
  have hσ : |(-1:ℝ)^j| = 1 := by simp [abs_pow]
  have hsum (k : ℕ) (B : ℝ) (hB : B ≤ B0+B1+B2)
      (hm : ∀ μ d : ℝ, 0 < μ → 1/3 ≤ d → μ^k*endpointMoment k (μ*d) ≤ B/μ^2) :
      μ^k*(endpointMoment k (μ*(x+1))+endpointMoment k (μ*(1-x))) ≤ 2*(B0+B1+B2)/μ^2 := by
    have H := add_le_add (hm μ (x+1) hμ hL) (hm μ (1-x) hμ hR)
    rw [← mul_add, ← add_div] at H
    exact H.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  have hplus (k : ℕ) :
      |endpointMoment k (μ*(x+1)) + (-1:ℝ)^j*endpointMoment k (μ*(1-x))| ≤
        endpointMoment k (μ*(x+1))+endpointMoment k (μ*(1-x)) := by
    refine (abs_add_le ..).trans_eq ?_
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (endpointMoment_nonneg _ _),
      abs_of_nonneg (endpointMoment_nonneg _ _)]
  have hminus (k : ℕ) :
      |endpointMoment k (μ*(x+1)) - (-1:ℝ)^j*endpointMoment k (μ*(1-x))| ≤
        endpointMoment k (μ*(x+1))+endpointMoment k (μ*(1-x)) := by
    refine (abs_sub ..).trans_eq ?_
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (endpointMoment_nonneg _ _),
      abs_of_nonneg (endpointMoment_nonneg _ _)]
  refine ⟨?_,?_,?_⟩
  · exact (hminus 0).trans (by simpa only [pow_zero,mul_one,one_mul] using hsum 0 B0 (by linarith) h0)
  · change |(-μ)*(endpointMoment 1 (μ*(x+1))+(-1:ℝ)^j*endpointMoment 1 (μ*(1-x)))| ≤ _
    rw [abs_mul, abs_neg, abs_of_pos hμ]
    exact (mul_le_mul_of_nonneg_left (hplus 1) hμ.le).trans (by
      simpa only [pow_one] using hsum 1 B1 (by linarith) h1)
  · change |μ^2*(endpointMoment 2 (μ*(x+1))-(-1:ℝ)^j*endpointMoment 2 (μ*(1-x)))| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg μ)]
    exact (mul_le_mul_of_nonneg_left (hminus 2) (by positivity)).trans (hsum 2 B2 (by linarith) h2)

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

private theorem spliceDifference_hasDerivAt {j : ℕ} {x : ℝ} (hx : x ∈ interval) :
    HasDerivAt (spliceDifference j)
      (deriv spliceCutoff x*localRemainder0 j x+spliceCutoff x*localRemainder1 j x) x := by
  have H := ((spliceCutoff_contDiff (n := 2)).differentiable (by norm_num) x).hasDerivAt.mul
    (localRemainder0_deriv j hx)
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact spliceDifference_eq_local hy

private theorem spliceDifference_deriv_hasDerivAt {j : ℕ} {x : ℝ} (hx : x ∈ interval) :
    HasDerivAt (deriv (spliceDifference j))
      (deriv (deriv spliceCutoff) x*localRemainder0 j x+
        2*deriv spliceCutoff x*localRemainder1 j x+spliceCutoff x*localRemainder2 j x) x := by
  have hC := spliceCutoff_contDiff (n := 2)
  have hc := (hC.differentiable (by norm_num) x).hasDerivAt
  have hD : ContDiff ℝ (1:ℕ∞) (deriv spliceCutoff) :=
    (spliceCutoff_contDiff (n := (1:ℕ∞)+1)).deriv'
  have hc' := (hD.differentiable (by norm_num) x).hasDerivAt
  have hd := (hc'.mul (localRemainder0_deriv j hx)).add (hc.mul (localRemainder1_deriv j hx))
  have hd' := hd.congr_of_eventuallyEq (f₁ := deriv (spliceDifference j)) (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (spliceDifference_hasDerivAt (j := j) hy).deriv)
  have he : deriv (deriv spliceCutoff) x*localRemainder0 j x +
      2*deriv spliceCutoff x*localRemainder1 j x + spliceCutoff x*localRemainder2 j x =
      (deriv (deriv spliceCutoff) x*localRemainder0 j x+deriv spliceCutoff x*localRemainder1 j x) +
        (deriv spliceCutoff x*localRemainder1 j x+spliceCutoff x*localRemainder2 j x) := by ring
  rw [he]
  exact hd'

private theorem spliceDifference_deriv_zero_near {j : ℕ} {x : ℝ} (hx : x < -1/3) :
    HasDerivAt (spliceDifference j) 0 x ∧ HasDerivAt (deriv (spliceDifference j)) 0 x := by
  have hD (y : ℝ) (hy : y < -1/3) : HasDerivAt (spliceDifference j) 0 y := by
    refine (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz
    exact spliceDifference_zero (le_of_lt hz)
  refine ⟨hD x hx, (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact (hD y hy).deriv

theorem spliceDifference_short_bounds :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j (x : ℝ), x ≤ 1/3 →
      |spliceDifference j x| ≤ B/(modeCenter j)^2 ∧
      DifferentiableAt ℝ (spliceDifference j) x ∧
      DifferentiableAt ℝ (deriv (spliceDifference j)) x ∧
      |deriv (deriv (spliceDifference j)) x| ≤ B/(modeCenter j)^2 := by
  obtain ⟨M,hM,hMb⟩ := localRemainder_bounds
  have hC := spliceCutoff_contDiff (n := 2)
  have hD : ContDiff ℝ (1:ℕ∞) (deriv spliceCutoff) :=
    (spliceCutoff_contDiff (n := (1:ℕ∞)+1)).deriv'
  have hD' : ContDiff ℝ (0:ℕ∞) (deriv (deriv spliceCutoff)) :=
    (show ContDiff ℝ ((0:ℕ∞)+1) (deriv spliceCutoff) by simpa using hD).deriv'
  obtain ⟨L0,hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2/3:ℝ) (2/3)) hD.continuous.continuousOn
  obtain ⟨L1,hL1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2/3:ℝ) (2/3)) hD'.continuous.continuousOn
  let L := max 0 L0+max 0 L1
  have hL : 0 ≤ L := add_nonneg (le_max_left _ _) (le_max_left _ _)
  let B := (3*L+1)*M
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro j x hx
  by_cases hx' : x < -1/2
  · have hx'' : x < -1/3 := by linarith
    obtain ⟨h₁,h₂⟩ := spliceDifference_deriv_zero_near (j := j) hx''
    refine ⟨?_,h₁.differentiableAt,h₂.differentiableAt,?_⟩
    · rw [spliceDifference_zero hx''.le, abs_zero]; positivity
    · rw [h₂.deriv, abs_zero]; positivity
  have hi : x ∈ interval := ⟨by linarith [le_of_not_gt hx'],by linarith⟩
  have hK : x ∈ Icc (-2/3:ℝ) (2/3) := ⟨by linarith [le_of_not_gt hx'],by linarith⟩
  obtain ⟨h0,h1,h2⟩ := hMb j x hK
  have h₀ := spliceDifference_hasDerivAt (j := j) hi
  have h₁ := spliceDifference_deriv_hasDerivAt (j := j) hi
  have hq : |spliceCutoff x| ≤ 1 := by rw [abs_of_nonneg (spliceCutoff_nonneg _)]; exact spliceCutoff_le_one _
  have hq' : |deriv spliceCutoff x| ≤ L := by
    refine (Real.norm_eq_abs _ ▸ hL0 x hK).trans ?_
    dsimp [L]
    linarith [le_max_right 0 L0, le_max_left 0 L1]
  have hq'' : |deriv (deriv spliceCutoff) x| ≤ L := by
    refine (Real.norm_eq_abs _ ▸ hL1 x hK).trans ?_
    dsimp [L]
    linarith [le_max_left 0 L0, le_max_right 0 L1]
  refine ⟨?_,h₀.differentiableAt,h₁.differentiableAt,?_⟩
  · rw [spliceDifference_eq_local hi, abs_mul]
    have hb' : M ≤ B := by dsimp [B]; nlinarith only [mul_nonneg hL hM]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hq).trans h0).trans
      (div_le_div_of_nonneg_right hb' (sq_nonneg _))
  · rw [h₁.deriv]
    let q := spliceCutoff x
    let q' := deriv spliceCutoff x
    let q'' := deriv (deriv spliceCutoff) x
    let r0 := localRemainder0 j x
    let r1 := localRemainder1 j x
    let r2 := localRemainder2 j x
    let m := M/(modeCenter j)^2
    change |q''*r0+2*q'*r1+q*r2| ≤ _
    have hm : 0 ≤ m := by dsimp [m]; positivity
    calc
      _ ≤ |q''*r0|+|2*q'*r1|+|q*r2| :=
        (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ L*m+2*L*m+1*m := by
        rw [abs_mul q'', abs_mul (2*q'), abs_mul (2:ℝ), abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul q]
        exact add_le_add (add_le_add (mul_le_mul hq'' h0 (abs_nonneg _) hL)
          (mul_le_mul (mul_le_mul_of_nonneg_left hq' (by norm_num)) h1 (abs_nonneg _) (by positivity)))
          (mul_le_mul hq h2 (abs_nonneg _) (by norm_num))
      _ = _ := by dsimp [B,m]; ring

/-- Quantitative symmetric Taylor cancellation on one segment. -/
theorem symmetricKernel_le_second_deriv {h : ℝ → ℝ} {x t B : ℝ} (ht : 0 < t)
    (hd : ∀ y ∈ Icc (x-t) (x+t), DifferentiableAt ℝ h y)
    (hdd : ∀ y ∈ Icc (x-t) (x+t), DifferentiableAt ℝ (deriv h) y)
    (hb : ∀ y ∈ Icc (x-t) (x+t), |deriv (deriv h) y| ≤ B) :
    |symmetricKernel h x t| ≤ 2*B := by
  have hxw : x ∈ Icc (x-t) (x+t) := ⟨by linarith,by linarith⟩
  let g := fun y : ℝ ↦ h y - (y-x) * deriv h x
  have hG (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : HasDerivAt g (deriv h y - deriv h x) y := by
    change HasDerivAt (h - fun z : ℝ ↦ (z-x)*deriv h x) _ _
    simpa using (hd y hy).hasDerivAt.sub (((hasDerivAt_id y).sub_const x).mul_const (deriv h x))
  have hGbound (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : ‖deriv g y‖ ≤ B*t := by
    rw [(hG y hy).deriv]
    have hdif := (convex_Icc (x-t) (x+t)).norm_image_sub_le_of_norm_deriv_le
      hdd (fun y hy => by simpa only [Real.norm_eq_abs] using hb y hy) hxw hy
    have hB : 0 ≤ B := (abs_nonneg _).trans (hb x hxw)
    refine hdif.trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hr (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : |g y - g x| ≤ B*t*|y-x| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (x-t) (x+t)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hG z hz).differentiableAt) hGbound hxw hy
  have hab : x-t ≤ x+t := by linarith
  have hp := hr (x+t) (right_mem_Icc.mpr hab)
  have hm := hr (x-t) (left_mem_Icc.mpr hab)
  rw [show x+t-x=t by ring, abs_of_pos ht] at hp
  rw [show x-t-x= -t by ring, abs_neg, abs_of_pos ht] at hm
  rw [symmetricKernel, abs_div, abs_of_nonneg (sq_nonneg t), div_le_iff₀ (sq_pos_of_pos ht)]
  calc
    |2*h x - h (x+t) - h (x-t)| = |(g x-g (x+t))+(g x-g (x-t))| := by
      congr 1
      dsimp [g]
      ring
    _ ≤ |g (x+t)-g x|+|g (x-t)-g x| := by
      simpa only [abs_sub_comm (g x) (g (x+t)), abs_sub_comm (g x) (g (x-t))]
        using abs_add_le (g x-g (x+t)) (g x-g (x-t))
    _ ≤ 2*B*t^2 := by nlinarith only [hp,hm]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

/-- Integrating by parts rather than taking an absolute value inside the
integral preserves the inverse frequency of the oscillating tail. -/
theorem oscillatory_inverse_square_tail {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 < μ) (θ : ℝ) :
    |∫ t in Ioi a, Real.sin (μ*t+θ)/t^2| ≤ 2/μ := by
  let u := fun t : ℝ => t^(-2:ℝ)
  let u' := fun t : ℝ => -2*t^(-3:ℝ)
  let v := fun t : ℝ => -Real.cos (μ*t+θ)/μ
  let v' := fun t : ℝ => Real.sin (μ*t+θ)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have huv (t : ℝ) (ht : t ∈ Ioi a) : HasDerivAt u (u' t) t := by
    have H := Real.hasDerivAt_rpow_const (p := -2) (Or.inl (ha0.trans ht).ne')
    simpa only [u, u', show (-2:ℝ)-1 = -3 by norm_num] using H
  have hvv (t : ℝ) (_ : t ∈ Ioi a) : HasDerivAt v (v' t) t := by
    have H := (((((hasDerivAt_id t).const_mul μ).add_const θ).cos).neg).div_const μ
    have he : v' t = -(-Real.sin (μ*t+θ)*(μ*1))/μ := by
      dsimp [v']
      field_simp [hμ.ne']
    rw [he]
    exact H
  have hcos (t : ℝ) : |Real.cos t| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hsine (t : ℝ) : |Real.sin t| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have hvb (t : ℝ) : |v t| ≤ μ⁻¹ := by
    change |(-Real.cos (μ*t+θ))/μ| ≤ _
    rw [abs_div, abs_neg, abs_of_pos hμ, ← one_div]
    exact div_le_div_of_nonneg_right (hcos _) hμ.le
  have hii : IntegrableOn u (Ioi a) := integrableOn_Ioi_rpow_of_lt (by norm_num) ha0
  have hiii : IntegrableOn (fun t : ℝ => (2/μ)*t^(-3:ℝ)) (Ioi a) := by
    have H := integrableOn_Ioi_rpow_of_lt (a := (-3:ℝ)) (by norm_num) ha0
    exact H.const_mul _
  have hab (t : ℝ) (ht : t ∈ Ioi a) : ‖(u' * v) t‖ ≤ (2/μ)*t^(-3:ℝ) := by
    have ht0 : 0 < t := ha0.trans ht
    change |(-2*t^(-3:ℝ))*v t| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc
      _ ≤ |(-2:ℝ)| *t^(-3:ℝ)*μ⁻¹ :=
        mul_le_mul_of_nonneg_left (hvb t) (by positivity)
      _ = _ := by norm_num; ring
  have hi₀ : IntegrableOn (u * v') (Ioi a) := by
    refine hii.mono' (by dsimp [u,v']; fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi a) measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (ha0.trans ht).le
    change |t^(-2:ℝ)*Real.sin (μ*t+θ)| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 _) (hsine _)
  have hi₁ : IntegrableOn (u' * v) (Ioi a) :=
    hiii.mono' (by dsimp [u',v]; fun_prop)
      ((ae_restrict_mem (μ := volume) (s := Ioi a) measurableSet_Ioi).mono hab)
  have ha' : Tendsto (u * v) (𝓝[>] a) (𝓝 (u a*v a)) := by
    have hu : ContinuousAt u a := by
      unfold u
      exact continuousAt_id.rpow_const (Or.inl ha0.ne')
    have hv : ContinuousAt v a := by unfold v; fun_prop
    exact (hu.mul hv).continuousWithinAt
  have hlim : Tendsto (u * v) atTop (𝓝 0) := by
    have H := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).mul_const μ⁻¹
    rw [zero_mul] at H
    refine squeeze_zero_norm' ?_ H
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change |t^(-2:ℝ)*v t| ≤ t^(-2:ℝ)*μ⁻¹
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact mul_le_mul_of_nonneg_left (hvb _) (Real.rpow_nonneg ht.le _)
  have he := integral_Ioi_mul_deriv_eq_deriv_mul huv hvv hi₀ hi₁ ha' hlim
  have hb₀ : |u a*v a| ≤ μ⁻¹ := by
    have hu1 : u a ≤ 1 := by
      unfold u
      rw [Real.rpow_neg ha0.le, Real.rpow_ofNat]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ ha)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ u a from Real.rpow_nonneg ha0.le _)]
    exact (mul_le_mul_of_nonneg_left (hvb a) (Real.rpow_nonneg ha0.le _)).trans
      (mul_le_of_le_one_left (inv_nonneg.mpr hμ.le) hu1)
  have hb₁ : |∫ t in Ioi a, (u' * v) t| ≤ μ⁻¹ := by
    have hb := norm_integral_le_of_norm_le hiii
      ((ae_restrict_mem (μ := volume) (s := Ioi a) measurableSet_Ioi).mono hab)
    rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) ha0] at hb
    have ee : (-3:ℝ)+1 = -2 := by norm_num
    rw [ee] at hb
    have ha1 : a^(-2:ℝ) ≤ 1 := by
      rw [Real.rpow_neg ha0.le, Real.rpow_ofNat]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ ha)
    exact hb.trans (by
      calc
        _ = μ⁻¹*a^(-2:ℝ) := by ring
        _ ≤ μ⁻¹ := mul_le_of_le_one_right (inv_nonneg.mpr hμ.le) ha1)
  have heq : (∫ t in Ioi a, Real.sin (μ*t+θ)/t^2) = ∫ t in Ioi a, u t*v' t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [u,v', Real.rpow_neg (ha0.trans ht).le, Real.rpow_ofNat, div_eq_mul_inv]
    ring
  rw [heq, he, zero_sub]
  have H := abs_sub (-(u a*v a)) (∫ t in Ioi a, (u' * v) t)
  rw [abs_neg] at H
  exact H.trans ((add_le_add hb₀ hb₁).trans_eq (by ring))

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

private theorem invSquare_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ioi a) ∧
    (∫ t in Ioi a, (t^2)⁻¹) = a⁻¹ := by
  have he (t : ℝ) (ht : t ∈ Ioi a) : t^(-2:ℝ) = (t^2)⁻¹ := by
    rw [Real.rpow_neg (ha.trans ht).le,Real.rpow_ofNat]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num) ha).congr_fun he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) ha]
  norm_num [show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]

private noncomputable def remainderL1 : ℝ := ∫ x, endpointRemainder x

private theorem remainderL1_nonneg : 0 ≤ remainderL1 := by
  apply integral_nonneg
  intro x
  unfold endpointRemainder
  split_ifs with h
  · exact (halfLineTrace_tail h).1
  · rfl

private theorem leftRemainderL1 {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Integrable (fun t => leftRemainder μ (x+t)) ∧
    (∫ t, leftRemainder μ (x+t)) = μ⁻¹*remainderL1 := by
  have hi := leftRemainder_scaled_integrable hμ endpointRemainder_integrable
  have hi' : Integrable (leftRemainder μ) := hi
  refine ⟨((measurePreserving_add_left volume x).integrable_comp hi'.aestronglyMeasurable).mpr hi',?_⟩
  rw [integral_add_left_eq_self (leftRemainder μ)]
  exact leftRemainder_scaled_integral hμ _

private theorem rightRemainderL1 {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Integrable (fun t => leftRemainder μ (-(x+t))) ∧
    (∫ t, leftRemainder μ (-(x+t))) = μ⁻¹*remainderL1 := by
  have hi : Integrable (leftRemainder μ) := leftRemainder_scaled_integrable hμ endpointRemainder_integrable
  have hr : Integrable (fun t => leftRemainder μ (-t)) :=
    ((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨((measurePreserving_add_left volume x).integrable_comp hr.aestronglyMeasurable).mpr hr,?_⟩
  rw [integral_add_left_eq_self (fun t => leftRemainder μ (-t)),
    integral_neg_eq_self (leftRemainder μ) volume]
  exact leftRemainder_scaled_integral hμ _

theorem spliceDifference_interior_bound (j : ℕ) {y : ℝ} (hy : y < 1) :
    |spliceDifference j y| ≤ leftRemainder (modeCenter j) y+leftRemainder (modeCenter j) (-y) := by
  by_cases h : -1 < y
  · have hs : |(-1:ℝ)^j| = 1 := by simp [abs_pow]
    have hn (z : ℝ) : 0 ≤ leftRemainder (modeCenter j) z := leftRemainder_nonneg _ _
    rw [spliceDifference_eq_remainders ⟨h,hy⟩,abs_mul,abs_of_nonneg (spliceCutoff_nonneg y)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (spliceCutoff_le_one y)).trans ?_
    exact (abs_sub ..).trans_eq (by rw [abs_mul,hs,one_mul,abs_of_nonneg (hn y),abs_of_nonneg (hn (-y))])
  · rw [spliceDifference_zero (by linarith [le_of_not_gt h] : y ≤ -1/3),abs_zero]
    exact add_nonneg (leftRemainder_nonneg _ _) (leftRemainder_nonneg _ _)

private theorem spliceDifference_mid_integral_bound (j : ℕ) {x : ℝ} (hx : x ≤ 0) :
    |∫ t in Ioc (1/3:ℝ) (1-x), spliceDifference j (x+t)/t^2| ≤
      18*(modeCenter j)⁻¹*remainderL1 := by
  let μ := modeCenter j
  have hμ : 0 < μ := modeCenter_pos j
  let F := fun t => 9*(leftRemainder μ (x+t)+leftRemainder μ (-(x+t)))
  have hfi : Integrable F := ((leftRemainderL1 hμ x).1.add (rightRemainderL1 hμ x).1).const_mul _
  have hn : ∀ t, 0 ≤ F t := fun t => mul_nonneg (by norm_num) (add_nonneg
    (leftRemainder_nonneg _ _) (leftRemainder_nonneg _ _))
  have hs : ∀ᵐ t ∂volume.restrict (Ioc (1/3:ℝ) (1-x)),
      ‖spliceDifference j (x+t)/t^2‖ ≤ F t := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1/3:ℝ) (1-x)) measurableSet_Ioc,
      ((volume : Measure ℝ).ae_ne (1-x)).filter_mono ae_restrict_le] with t ht ht'
    have hty : x+t < 1 := by
      have := lt_of_le_of_ne ht.2 ht'
      linarith
    have hpos : 0 < t := (by norm_num : (0:ℝ)<1/3).trans ht.1
    have hsq : (t^2)⁻¹ ≤ 9 := by
      rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hpos)]
      nlinarith only [mul_nonneg (show 0 ≤ t-1/3 by linarith [ht.1])
        (show 0 ≤ t+1/3 by positivity)]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), div_eq_mul_inv]
    have H := mul_le_mul (spliceDifference_interior_bound j hty) hsq (by positivity)
      (add_nonneg (leftRemainder_nonneg _ _) (leftRemainder_nonneg _ _))
    exact H.trans_eq (by unfold F μ; ring)
  have H := norm_integral_le_of_norm_le hfi.integrableOn hs
  rw [Real.norm_eq_abs] at H
  refine H.trans ((setIntegral_le_integral hfi (Eventually.of_forall hn)).trans_eq ?_)
  rw [show (∫ t, F t) = 9*((∫ t, leftRemainder μ (x+t))+(∫ t, leftRemainder μ (-(x+t)))) by
    unfold F
    rw [integral_const_mul, integral_add (leftRemainderL1 hμ x).1 (rightRemainderL1 hμ x).1],
    (leftRemainderL1 hμ x).2, (rightRemainderL1 hμ x).2]
  ring

private theorem spliceDifference_outer_integral_bound (j : ℕ) {x : ℝ} (hx : x ≤ 0) :
    |∫ t in Ioi (1-x), spliceDifference j (x+t)/t^2| ≤
      2/(modeCenter j)+(modeCenter j)⁻¹*remainderL1 := by
  let μ := modeCenter j
  let a := 1-x
  let θ := μ*(x+1)+Real.pi/8
  let W := fun t : ℝ => Real.sin (μ*t+θ)/t^2
  let R := fun t : ℝ => leftRemainder μ (x+t)/t^2
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hμ : 0 < μ := modeCenter_pos j
  have hW : IntegrableOn W (Ioi a) := by
    refine ((invSquare_Ioi (zero_lt_one.trans_le ha)).1).mono' (by
      have hWm : Measurable W := by unfold W; fun_prop
      exact hWm.aestronglyMeasurable) ?_
    exact Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs]
      change |Real.sin (μ*t+θ)/t^2| ≤ _
      rw [abs_div, abs_of_nonneg (sq_nonneg t), div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩))
  have hb : ∀ᵐ t ∂volume.restrict (Ioi a), ‖R t‖ ≤ leftRemainder μ (x+t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi a) measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := ha.trans (le_of_lt ht)
    change ‖leftRemainder μ (x+t)/t^2‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (leftRemainder_nonneg _ _) (sq_nonneg _))]
    exact div_le_self (leftRemainder_nonneg _ _) (one_le_pow₀ ht1)
  have hi := (leftRemainderL1 hμ x).1
  have hR : IntegrableOn R (Ioi a) := hi.integrableOn.mono' (by
    have hm := endpointRemainder_measurable
    have hRm : Measurable R := by unfold R leftRemainder; fun_prop
    exact hRm.aestronglyMeasurable) hb
  have he : (∫ t in Ioi a, spliceDifference j (x+t)/t^2) =
      ∫ t in Ioi a, -W t+R t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 1 ≤ x+t := by
      change 1-x < t at ht
      linarith
    change spliceDifference j (x+t)/t^2 = _
    unfold spliceDifference
    rw [intervalQuasimode_zero_off j (fun h => not_lt_of_ge ht' h.2),
      endpointTrace_eq_wave_sub hμ (by linarith)]
    dsimp [W,R,θ,leftWave,μ]
    rw [show modeCenter j*(x+t+1)+Real.pi/8 =
      modeCenter j*t+(modeCenter j*(x+1)+Real.pi/8) by ring]
    ring
  change |∫ t in Ioi a, spliceDifference j (x+t)/t^2| ≤ _
  rw [he]
  change |∫ t in Ioi a, (-W) t+R t| ≤ _
  rw [integral_add hW.neg hR]
  change |(∫ t in Ioi a, -W t)+(∫ t in Ioi a, R t)| ≤ _
  rw [integral_neg]
  have hRb := norm_integral_le_of_norm_le hi.integrableOn hb
  rw [Real.norm_eq_abs] at hRb
  have hR' := hRb.trans ((setIntegral_le_integral hi (Eventually.of_forall
    (fun t => leftRemainder_nonneg μ (x+t)))).trans_eq (leftRemainderL1 hμ x).2)
  simpa only [abs_neg] using (abs_add_le ..).trans
    (add_le_add (show |-(∫ t in Ioi a, W t)| ≤ 2/μ by rw [abs_neg]; exact oscillatory_inverse_square_tail ha hμ θ) hR')

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

private theorem invSquare_mul_bounded {f : ℝ → ℝ} (hf : Measurable f) {B a : ℝ}
    (hB : 0 ≤ B) (hb : ∀ t, |f t| ≤ B) (ha : 0 < a) :
    IntegrableOn (fun t => f t/t^2) (Ioi a) := by
  have hm : Measurable (fun t => f t/t^2) := by fun_prop
  refine ((invSquare_Ioi ha).1.const_mul B).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg t),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hb t) (by positivity))

private theorem spliceDifference_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, |spliceDifference j x| ≤ B := by
  obtain ⟨M,hM,hMb⟩ := bounded_trace
  refine ⟨2*M,by positivity,?_⟩
  intro j x
  have hσ : |(-1:ℝ)^j| = 1 := by simp [abs_pow]
  rw [spliceDifference_eq_cut, abs_mul, abs_of_nonneg (spliceCutoff_nonneg x)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (spliceCutoff_le_one x)).trans ?_
  refine (abs_sub ..).trans ?_
  rw [abs_mul, hσ, one_mul]
  exact (add_le_add (hMb _) (hMb _)).trans_eq (by ring)

private theorem full_integral_of_even {f : ℝ → ℝ} (hf : Measurable f) (he : ∀ t, f (-t) = f t)
    (hi : IntegrableOn f (Ioi 0)) :
    Integrable f ∧ (∫ t, f t) = 2*(∫ t in Ioi (0:ℝ), f t) := by
  have hn : IntegrableOn f (Iio (0:ℝ)) := by
    have H := (Measure.measurePreserving_neg volume).restrict_preimage (s := Ioi (0:ℝ)) measurableSet_Ioi
    have hes : (fun x : ℝ => -x) ⁻¹' Ioi (0:ℝ) = Iio 0 := by ext x; simp
    rw [hes] at H
    change Integrable f (volume.restrict (Iio (0:ℝ)))
    have hh := (H.integrable_comp hi.aestronglyMeasurable).mpr hi
    change Integrable (fun x => f (-x)) (volume.restrict (Iio (0:ℝ))) at hh
    simpa only [he] using hh
  have hn' : IntegrableOn f (Iic (0:ℝ)) := (integrableOn_Iic_iff_integrableOn_Iio (f := f) (b := 0)).mpr hn
  have H := integral_comp_neg_Ioi (0:ℝ) f
  simp_rw [he,neg_zero] at H
  have hall : Integrable f := by
    have hi' := hi.union hn'
    rwa [← compl_Ioi, union_compl_self, integrableOn_univ] at hi'
  refine ⟨hall,?_⟩
  rw [← integral_add_compl measurableSet_Ioi hall, compl_Ioi, ← H]
  ring

theorem spliceDifference_operator_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j (x : ℝ), 1 ≤ modeCenter j → x ≤ 0 →
      Integrable (symmetricKernel (spliceDifference j) x) ∧
      |(2*Real.pi)⁻¹*(∫ t, symmetricKernel (spliceDifference j) x t) -
        modeCenter j*spliceDifference j x| ≤ A/(modeCenter j) := by
  obtain ⟨B,hB,hb⟩ := spliceDifference_short_bounds
  obtain ⟨M,hM,hMb⟩ := spliceDifference_bounded
  let A := (7*B+19*remainderL1+2)/Real.pi+B
  have hA : 0 ≤ A := by dsimp [A]; positivity [remainderL1_nonneg,Real.pi_pos]
  refine ⟨A,hA,?_⟩
  intro j x hμ1 hx
  let μ := modeCenter j
  let δ := spliceDifference j
  let K := symmetricKernel δ x
  let d : ℝ := 1/3
  have hd : 0 < d := by norm_num [d]
  have hμ : 0 < μ := modeCenter_pos j
  have hmK : Measurable K := by
    have H := spliceDifference_continuous j
    unfold K symmetricKernel δ
    fun_prop
  have hnear (t : ℝ) (ht : t ∈ Ioc 0 d) : |K t| ≤ 2*(B/μ^2) := by
    have H (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : y ≤ 1/3 := by
      linarith [show t ≤ 1/3 from ht.2,hy.2]
    exact symmetricKernel_le_second_deriv ht.1
      (fun y hy => (hb j y (H y hy)).2.1) (fun y hy => (hb j y (H y hy)).2.2.1)
      (fun y hy => (hb j y (H y hy)).2.2.2)
  have hc : IntegrableOn (fun _ : ℝ => 2*(B/μ^2)) (Ioc 0 d) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hneari : IntegrableOn K (Ioc 0 d) := by
    refine hc.mono' hmK.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 d) measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hnear t ht
  have hnearb := norm_integral_le_of_norm_le (f := K) hc (by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 d) measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hnear t ht)
  rw [Real.norm_eq_abs, integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
    sub_zero,smul_eq_mul] at hnearb
  have hfarEq (t : ℝ) (ht : t ∈ Ioi d) : K t = (2*δ x-δ (x+t))/t^2 := by
    have hh : x-t ≤ -1/3 := by linarith [show 1/3 < t from ht]
    unfold K symmetricKernel
    rw [show δ (x-t)=0 from spliceDifference_zero hh, sub_zero]
  have hF : IntegrableOn (fun t => δ (x+t)/t^2) (Ioi d) :=
    invSquare_mul_bounded ((spliceDifference_continuous j).measurable.comp (by fun_prop))
      hM (fun t => hMb j (x+t)) hd
  have hI : IntegrableOn (fun t => (t^2)⁻¹) (Ioi d) := (invSquare_Ioi hd).1
  have hfari : IntegrableOn K (Ioi d) := by
    have hh : IntegrableOn (fun t => 2*δ x*(t^2)⁻¹-δ (x+t)/t^2) (Ioi d) :=
      (hI.const_mul (2*δ x)).sub hF
    refine hh.congr_fun ?_ measurableSet_Ioi
    intro t ht
    rw [hfarEq t ht]
    change 2*δ x*(t^2)⁻¹-δ (x+t)/t^2 = _
    ring
  have hfarval : (∫ t in Ioi d, K t) =
      2*δ x*d⁻¹-(∫ t in Ioi d, δ (x+t)/t^2) := by
    calc
      _ = ∫ t in Ioi d, (2*δ x)*(t^2)⁻¹-δ (x+t)/t^2 := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        rw [hfarEq t ht]
        ring
      _ = _ := by
        rw [integral_sub (hI.const_mul (2*δ x)) hF, integral_const_mul, (invSquare_Ioi hd).2]
  have hfarint : |∫ t in Ioi d, δ (x+t)/t^2| ≤ (19*remainderL1+2)/μ := by
    have hda : d ≤ 1-x := by dsimp [d]; linarith
    have hmid := spliceDifference_mid_integral_bound j hx
    have hout := spliceDifference_outer_integral_bound j hx
    rw [← Ioc_union_Ioi_eq_Ioi hda, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi hda))]
    exact (abs_add_le ..).trans ((add_le_add hmid hout).trans_eq (by dsimp [μ]; ring))
  have hsmall : |δ x| ≤ B/μ^2 := (hb j x (by linarith)).1
  have hIpos : IntegrableOn K (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hd.le]
    exact hneari.union hfari
  obtain ⟨hi,hval⟩ := full_integral_of_even hmK (symmetricKernel_even δ x) hIpos
  refine ⟨hi,?_⟩
  have hpos : |∫ t in Ioi (0:ℝ), K t| ≤ 7*(B/μ^2)+(19*remainderL1+2)/μ := by
    rw [← Ioc_union_Ioi_eq_Ioi hd.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hneari hfari,hfarval]
    have H : |2*δ x*d⁻¹| ≤ 2*(B/μ^2)*d⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd), abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (inv_nonneg.mpr hd.le)
    refine (abs_add_le ..).trans ((add_le_add hnearb ((abs_sub ..).trans (add_le_add H hfarint))).trans ?_)
    rw [max_eq_left hd.le]
    dsimp [d]
    norm_num
    linarith [(show 0 ≤ B/μ^2 by positivity)]
  have he : (2*Real.pi)⁻¹*(∫ t, K t) = Real.pi⁻¹*(∫ t in Ioi (0:ℝ), K t) := by rw [hval]; ring
  change |(2*Real.pi)⁻¹*(∫ t, K t)-μ*δ x| ≤ _
  rw [he]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le), abs_of_pos hμ]
  have hS : B/μ^2 ≤ B/μ := div_le_div_of_nonneg_left hB hμ
    (by nlinarith only [mul_nonneg hμ.le (sub_nonneg.mpr hμ1)])
  calc
    _ ≤ Real.pi⁻¹*(7*(B/μ^2)+(19*remainderL1+2)/μ)+μ*(B/μ^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hpos (inv_nonneg.mpr Real.pi_pos.le))
        (mul_le_mul_of_nonneg_left hsmall hμ.le)
    _ ≤ Real.pi⁻¹*(7*(B/μ)+(19*remainderL1+2)/μ)+μ*(B/μ^2) := by gcongr
    _ = _ := by unfold A; field_simp [Real.pi_ne_zero,hμ.ne']; ring

noncomputable def intervalResidual (j : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ interval then
      (2*Real.pi)⁻¹*(∫ t, symmetricKernel (intervalQuasimode j) x t) - modeCenter j*intervalQuasimode j x
    else 0

/-- Uniform interval pointwise residual. The two sides are related by parity;
only the left-side oscillatory exterior contribution needs estimation. -/
theorem intervalResidual_uniform :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j, 1 ≤ modeCenter j → ∀ x : ℝ,
      (x ∈ interval → Integrable (symmetricKernel (intervalQuasimode j) x)) ∧
      |intervalResidual j x| ≤ A/(modeCenter j) := by
  obtain ⟨A,hA,hb⟩ := spliceDifference_operator_bound
  refine ⟨A,hA,?_⟩
  intro j hμ x
  let μ := modeCenter j
  let φ := intervalQuasimode j
  let ψ := endpointTrace (-1) μ
  let σ : ℝ := (-1)^j
  have hs : |σ| = 1 := by simp [σ, abs_pow]
  have hleft (y : ℝ) (hy : y ∈ interval) (hy' : y ≤ 0) :
      Integrable (symmetricKernel φ y) ∧ |intervalResidual j y| ≤ A/μ := by
    have He := endpointTrace_operator (modeCenter_pos j) hy.1
    have Hd := hb j y hμ hy'
    have hK (t : ℝ) : symmetricKernel φ y t =
        symmetricKernel ψ y t+symmetricKernel (spliceDifference j) y t := by
      simp only [symmetricKernel,spliceDifference,φ,ψ,μ]
      ring
    refine ⟨?_,?_⟩
    · rw [funext hK]; exact He.1.add Hd.1
    · rw [intervalResidual,if_pos hy]
      change |(2*Real.pi)⁻¹*(∫ t, symmetricKernel φ y t)-μ*φ y| ≤ _
      rw [funext hK, integral_add He.1 Hd.1, mul_add, He.2]
      have he : μ*ψ y+(2*Real.pi)⁻¹*(∫ t, symmetricKernel (spliceDifference j) y t)-μ*φ y =
          (2*Real.pi)⁻¹*(∫ t, symmetricKernel (spliceDifference j) y t)-μ*spliceDifference j y := by
        unfold spliceDifference φ ψ μ
        ring
      rw [he]
      exact Hd.2
  by_cases hx : x ∈ interval
  · by_cases hx0 : x ≤ 0
    · exact ⟨fun _ => (hleft x hx hx0).1,(hleft x hx hx0).2⟩
    · have hnx : -x ∈ interval := ⟨by linarith [hx.2],by linarith [hx.1]⟩
      obtain ⟨hi,hR⟩ := hleft (-x) hnx (by linarith [lt_of_not_ge hx0])
      have hK (t : ℝ) : symmetricKernel φ x t = σ*symmetricKernel φ (-x) t := by
        have hpar (z : ℝ) : φ z = σ*φ (-z) := by
          simpa only [neg_neg] using intervalQuasimode_reflect j (-z)
        have hp₁ : -(x+t) = -x-t := by ring
        have hp₂ : -(x-t) = -x+t := by ring
        unfold symmetricKernel
        rw [hpar x,hpar (x+t),hpar (x-t),hp₁,hp₂]
        ring
      have hRe : intervalResidual j x = σ*intervalResidual j (-x) := by
        rw [intervalResidual,intervalResidual,if_pos hx,if_pos hnx]
        change (2*Real.pi)⁻¹*(∫ t, symmetricKernel φ x t)-μ*φ x =
          σ*((2*Real.pi)⁻¹*(∫ t, symmetricKernel φ (-x) t)-μ*φ (-x))
        have hpar : φ x = σ*φ (-x) := by simpa only [neg_neg] using intervalQuasimode_reflect j (-x)
        rw [funext hK, integral_const_mul, hpar]
        ring
      exact ⟨fun _ => (funext hK).symm ▸ hi.const_mul σ,
        by rw [hRe,abs_mul,hs,one_mul]; exact hR⟩
  · refine ⟨fun h => (hx h).elim,?_⟩
    rw [intervalResidual,if_neg hx,abs_zero]
    exact div_nonneg hA (modeCenter_pos j).le

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

/-- Distance from the nearer endpoint, on the open interval. -/
noncomputable def intervalDepth (x : ℝ) : ℝ := min (x+1) (1-x)

private theorem intervalDepth_pos {x : ℝ} (hx : x ∈ interval) : 0 < intervalDepth x :=
  lt_min (by linarith [hx.1]) (by linarith [hx.2])

private theorem intervalDepth_le_one (x : ℝ) : intervalDepth x ≤ 1 := by
  by_cases hx : x ≤ 0
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private theorem intervalDepth_segment {x y : ℝ} (hy : |y-x| ≤ intervalDepth x/2) :
    intervalDepth x/2 ≤ intervalDepth y := by
  have hL : intervalDepth x ≤ x+1 := min_le_left _ _
  have hR : intervalDepth x ≤ 1-x := min_le_right _ _
  apply le_min
  · linarith [(abs_le.mp hy).1]
  · linarith [(abs_le.mp hy).2]

private theorem intervalDepth_inv_sqrt_integrable :
    IntegrableOn (fun x : ℝ => (intervalDepth x)^((-1:ℝ)/2)) interval := by
  let F := fun t : ℝ => t^((-1:ℝ)/2)
  have hF : IntegrableOn F (Ioo 0 2) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 2)).mpr (by norm_num)
  have ha : IntegrableOn (fun x : ℝ => F (x+1)) interval := by
    have H := (measurePreserving_add_right volume (1:ℝ)).restrict_preimage (s := Ioo 0 2) measurableSet_Ioo
    have he : (fun x : ℝ => x+1) ⁻¹' Ioo 0 2 = interval := by
      ext x
      simp only [mem_preimage, interval, mem_Ioo]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [he] at H
    exact (H.integrable_comp hF.aestronglyMeasurable).mpr hF
  have hb : IntegrableOn (fun x : ℝ => F (1-x)) interval := by
    have he : (fun x : ℝ => -x) ⁻¹' interval = interval := by
      ext x
      simp only [mem_preimage, interval, mem_Ioo]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have H := (Measure.measurePreserving_neg volume).restrict_preimage (s := interval) measurableSet_Ioo
    rw [he] at H
    have H' := (H.integrable_comp ha.aestronglyMeasurable).mpr ha
    change Integrable (fun x : ℝ => F (-x+1)) (volume.restrict interval) at H'
    change Integrable (fun x : ℝ => F (1-x)) (volume.restrict interval)
    simpa only [show ∀ x : ℝ, -x+1=1-x by intro x; ring] using H'
  refine (ha.add hb).mono' (by
    have H : Measurable (fun x : ℝ => (intervalDepth x)^((-1:ℝ)/2)) := by unfold intervalDepth; fun_prop
    exact H.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := interval) measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (intervalDepth_pos hx).le _)]
  rcases min_choice (x+1) (1-x) with h | h
  · unfold intervalDepth
    rw [h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith [hx.2]) _)
  · unfold intervalDepth
    rw [h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith [hx.1]) _)

private theorem radialThreeHalves_integral {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => |t|^((-3:ℝ)/2)) {t | r < |t|} ∧
    (∫ t in {t : ℝ | r < |t|}, |t|^((-3:ℝ)/2)) = 4*r^((-1:ℝ)/2) := by
  have hi : IntegrableOn (fun t : ℝ => |t|^((-3:ℝ)/2)) (Ioi r) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)/2 < -1) hr).congr_fun ?_ measurableSet_Ioi
    exact fun t ht => by rw [abs_of_pos (hr.trans ht)]
  have he : {t : ℝ | r < |t|} = Iio (-r) ∪ Ioi r := by
    ext t
    simp only [mem_setOf_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor <;> intro h <;> rcases h with h | h <;> (first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
  have hf : IntegrableOn (fun t : ℝ => |t|^((-3:ℝ)/2)) (Iio (-r)) := by
    have H := (Measure.measurePreserving_neg volume).restrict_preimage (s := Ioi r) measurableSet_Ioi
    have hes : (fun x : ℝ => -x) ⁻¹' Ioi r = Iio (-r) := by ext x; simp
    rw [hes] at H
    change Integrable (fun t : ℝ => |t|^((-3:ℝ)/2)) (volume.restrict (Iio (-r)))
    have hh := (H.integrable_comp hi.aestronglyMeasurable).mpr hi
    change Integrable (fun t : ℝ => |-t|^((-3:ℝ)/2)) (volume.restrict (Iio (-r))) at hh
    simpa only [abs_neg] using hh
  rw [he]
  refine ⟨hf.union hi,?_⟩
  have H := integral_comp_neg_Ioi r (fun t : ℝ => |t|^((-3:ℝ)/2))
  rw [integral_Iic_eq_integral_Iio] at H
  simp_rw [abs_neg] at H
  have hd : Disjoint (Iio (-r)) (Ioi r) := Set.disjoint_left.mpr
    (fun t ht ht' => by have h1 : t < -r := ht; have h2 : r < t := ht'; linarith)
  rw [setIntegral_union hd measurableSet_Ioi hf hi, ← H]
  have hie : (∫ t in Ioi r, |t|^((-3:ℝ)/2)) = ∫ t in Ioi r, t^((-3:ℝ)/2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [abs_of_pos (hr.trans ht)])
  rw [hie, integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)/2 < -1) hr,
    show (-3:ℝ)/2+1 = -1/2 by ring]
  ring

/-- Bounded energy for a compact zero extension with a quarter-Hölder trace
and the matching interior derivative bound. -/
theorem quasimode_form_of_endpoint_bounds {f : ℝ → ℝ} {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hc : Continuous f) (hLp : MemLp f 2 volume) (hz : ∀ x ∉ interval, f x = 0)
    (hdiff : ∀ x ∈ interval, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ interval, |deriv f x| ≤ D*(intervalDepth x)^((-3:ℝ)/4))
    (hh : ∀ x y, |f x-f y| ≤ B*|x-y|^((1:ℝ)/4)) : IsFormDomain f := by
  classical
  let Q := fun x y : ℝ => (f x-f y)^2/(x-y)^2
  have hQ (x y : ℝ) : 0 ≤ Q x y := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hrow (x : ℝ) (hx : x ∈ interval) :
      Integrable (Q x) ∧ (∫ y, Q x y) ≤
        (2*D^2+4*B^2)*(2:ℝ)^((1:ℝ)/2)*(intervalDepth x)^((-1:ℝ)/2) := by
    let r := intervalDepth x/2
    have hr : 0 < r := half_pos (intervalDepth_pos hx)
    let L := D*r^((-3:ℝ)/4)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hnear (t : ℝ) (ht : |t| ≤ r) : Q x (x+t) ≤ L^2 := by
      by_cases ht0 : t = 0
      · simp [ht0, Q, sq_nonneg L]
      let J := Icc (x-r) (x+r)
      have hJ (z : ℝ) (hz : z ∈ J) : r ≤ intervalDepth z := by
        apply intervalDepth_segment
        change |z-x| ≤ r
        exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hJI (z : ℝ) (hz : z ∈ J) : z ∈ interval := by
        have hp := hr.trans_le (hJ z hz)
        exact ⟨by linarith [lt_of_lt_of_le hp (min_le_left (z+1) (1-z))],
          by linarith [lt_of_lt_of_le hp (min_le_right (z+1) (1-z))]⟩
      have hxJ : x ∈ J := ⟨by linarith, by linarith⟩
      have htJ : x+t ∈ J := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
      have hdist := (convex_Icc (x-r) (x+r)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hdiff z (hJI z hz)) (fun z hz => by
          rw [Real.norm_eq_abs]
          exact (hd z (hJI z hz)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr (hJ z hz) (by norm_num)) hD)) hxJ htJ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show x+t-x=t by ring] at hdist
      have H := pow_le_pow_left₀ (abs_nonneg _) hdist 2
      rw [sq_abs, mul_pow, sq_abs] at H
      dsimp [Q]
      rw [show x-(x+t)= -t by ring, neg_sq, div_le_iff₀ (sq_pos_of_ne_zero ht0)]
      simpa only [← neg_sub (f x) (f (x+t)), neg_sq] using H
    have hfar (t : ℝ) (ht : r < |t|) : Q x (x+t) ≤ B^2*|t|^((-3:ℝ)/2) := by
      have ht0 : 0 < |t| := hr.trans ht
      have H := hh x (x+t)
      rw [show x-(x+t)= -t by ring, abs_neg] at H
      have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
      rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast (abs_nonneg t), show (1:ℝ)/4*((2:ℕ):ℝ)=1/2 by norm_num] at H'
      dsimp [Q]
      rw [show x-(x+t)= -t by ring, neg_sq, ← sq_abs t, div_le_iff₀ (sq_pos_of_pos ht0)]
      refine H'.trans_eq ?_
      rw [mul_assoc, ← Real.rpow_ofNat |t|, ← Real.rpow_add ht0,
        show (-3:ℝ)/2+2=1/2 by ring]
    let A := fun t : ℝ => if |t| ≤ r then L^2 else B^2*|t|^((-3:ℝ)/2)
    have hset : {t : ℝ | |t| ≤ r} = Icc (-r) r := by ext t; change |t| ≤ r ↔ _; exact abs_le
    have hRad := radialThreeHalves_integral hr
    have hA₁ : IntegrableOn (fun _ : ℝ => L^2) {t : ℝ | |t| ≤ r} := by
      rw [hset]
      exact integrableOn_const (measure_Icc_lt_top.ne)
    have hA₂ : IntegrableOn (fun t : ℝ => B^2*|t|^((-3:ℝ)/2)) {t | r < |t|} := hRad.1.const_mul _
    have hAc : {t : ℝ | r < |t|} = {t : ℝ | |t| ≤ r}ᶜ := by ext t; simp
    have hs : MeasurableSet {t : ℝ | |t| ≤ r} := by rw [hset]; exact measurableSet_Icc
    have hai : Integrable A := by
      unfold A
      exact Integrable.piecewise hs hA₁ (hAc ▸ hA₂)
    have hAi : (∫ t, A t) = (2*D^2+4*B^2)*r^((-1:ℝ)/2) := by
      rw [← integral_add_compl hs hai]
      have h₁ : (∫ t in {t : ℝ | |t| ≤ r}, A t) = (∫ _t in Icc (-r) r, L^2) := by
        rw [← hset]
        exact setIntegral_congr_fun hs (fun t ht => if_pos ht)
      have h₂ : (∫ t in {t : ℝ | |t| ≤ r}ᶜ, A t) =
          ∫ t in {t : ℝ | r < |t|}, B^2*|t|^((-3:ℝ)/2) := by
        rw [← hAc]
        exact setIntegral_congr_fun (measurableSet_lt measurable_const (by fun_prop))
          (fun t ht => if_neg (not_le.mpr ht))
      rw [h₁,h₂,integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith : -r ≤ r),
        smul_eq_mul, integral_const_mul, hRad.2]
      simp only [L, mul_pow, ← Real.rpow_mul_natCast hr.le, show (-3:ℝ)/4*((2:ℕ):ℝ) = -3/2 by norm_num]
      have he : r*r^((-3:ℝ)/2) = r^((-1:ℝ)/2) := by
        have h := (Real.rpow_add hr (1:ℝ) (-3/2)).symm
        simpa only [Real.rpow_one, show (1:ℝ)+ -3/2 = -1/2 by ring] using h
      linear_combination (2*D^2)*he
    have hbound (t : ℝ) : ‖Q x (x+t)‖ ≤ A t := by
      rw [Real.norm_of_nonneg (hQ _ _)]
      by_cases ht : |t| ≤ r
      · exact by simpa only [A,if_pos ht] using hnear t ht
      · exact by simpa only [A,if_neg ht] using hfar t (lt_of_not_ge ht)
    have hAi' : Integrable (fun t => Q x (x+t)) :=
      hai.mono' (by
        have hqm : Measurable (fun t => Q x (x+t)) := by unfold Q; fun_prop
        exact hqm.aestronglyMeasurable) (Eventually.of_forall hbound)
    have H := (measurePreserving_add_left volume x).integrable_comp (by
      have hqm : Measurable (Q x) := by unfold Q; fun_prop
      exact hqm.aestronglyMeasurable : AEStronglyMeasurable (Q x) volume)
    refine ⟨H.mp hAi',?_⟩
    have H' := norm_integral_le_of_norm_le hai (Eventually.of_forall hbound)
    rw [integral_add_left_eq_self (Q x), Real.norm_of_nonneg (integral_nonneg (hQ x)), hAi] at H'
    refine H'.trans_eq ?_
    dsimp [r]
    rw [div_eq_mul_inv, Real.mul_rpow (intervalDepth_pos hx).le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), show -((-1:ℝ)/2)=1/2 by ring]
    ring
  let G := fun z : ℝ × ℝ => if z.1 ∈ interval then Q z.1 z.2 else 0
  have hG (x y : ℝ) : 0 ≤ G (x,y) := by unfold G; split_ifs; exacts [hQ _ _, le_rfl]
  have hqm : Measurable (fun z : ℝ × ℝ => Q z.1 z.2) := by unfold Q; fun_prop
  have hmG : Measurable G := Measurable.ite (measurableSet_Ioo.preimage measurable_fst) hqm measurable_const
  have hGi : Integrable G ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hmG.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall (fun x => by
        by_cases hx : x ∈ interval
        · simpa only [G,if_pos hx] using (hrow x hx).1
        · simp only [G,if_neg hx]; exact integrable_zero _ _ _)
    · let F := fun x : ℝ => (2*D^2+4*B^2)*(2:ℝ)^((1:ℝ)/2)*(intervalDepth x)^((-1:ℝ)/2)
      have hFi : Integrable (interval.indicator F) :=
        (integrable_indicator_iff measurableSet_Ioo).mpr (intervalDepth_inv_sqrt_integrable.const_mul _)
      refine hFi.mono' ((hmG.stronglyMeasurable.norm.integral_prod_right' (ν := volume)).aestronglyMeasurable) ?_
      refine Eventually.of_forall (fun x => ?_)
      by_cases hx : x ∈ interval
      · simp_rw [G,if_pos hx,indicator_of_mem hx,Real.norm_of_nonneg (hQ x _)]
        rw [Real.norm_of_nonneg (integral_nonneg (hQ x))]
        exact (hrow x hx).2
      · simp [G,hx]
  have hSym : Integrable (fun z : ℝ × ℝ => G z.swap) ((volume : Measure ℝ).prod volume) := hGi.swap
  refine ⟨hLp,Eventually.of_forall hz,?_⟩
  change Integrable (fun z : ℝ × ℝ => Q z.1 z.2) ((volume : Measure ℝ).prod volume)
  refine (hGi.add hSym).mono' hqm.aestronglyMeasurable (Eventually.of_forall (fun z => ?_))
  rw [Real.norm_of_nonneg (hQ _ _)]
  have he : Q z.2 z.1 = Q z.1 z.2 := by
    unfold Q
    rw [← neg_sub (f z.1) (f z.2), ← neg_sub z.1 z.2, neg_sq, neg_sq]
  by_cases hx : z.1 ∈ interval <;> by_cases hy : z.2 ∈ interval
  · simp [G,hx,hy,he,le_add_of_nonneg_right (hQ z.1 z.2)]
  · simp [G,hx,hy]
  · simp [G,hx,hy,he]
  · simp [G,hx,hy,Q,hz z.1 hx,hz z.2 hy]

end OMA.MO433746IntervalSpectrum
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

private theorem spliceCutoff_deriv_bounded : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |deriv spliceCutoff x| ≤ L := by
  have hc := (spliceCutoff_contDiff (n := 1)).continuous_deriv_one
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1/3:ℝ) (1/3)) hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  by_cases hx : x ∈ Icc (-1/3:ℝ) (1/3)
  · simpa only [Real.norm_eq_abs] using (hB x hx).trans (le_max_right 0 B)
  have he : x < -1/3 ∨ 1/3 < x := by
    rcases not_and_or.mp (show ¬(-1/3 ≤ x ∧ x ≤ 1/3) from hx) with h | h
    · exact Or.inl (lt_of_not_ge h)
    · exact Or.inr (lt_of_not_ge h)
  have hD : HasDerivAt spliceCutoff 0 x := by
    rcases he with h | h
    · refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      exact spliceCutoff_zero (le_of_lt hy)
    · refine (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact spliceCutoff_one (le_of_lt hy)
  rw [hD.deriv,abs_zero]
  exact le_max_left _ _

private theorem spliceCutoff_quarter_holder :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |spliceCutoff x-spliceCutoff y| ≤ B*|x-y|^((1:ℝ)/4) := by
  obtain ⟨L,hL,hLb⟩ := spliceCutoff_deriv_bounded
  refine ⟨max 1 L,(by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _),?_⟩
  intro x y
  by_cases h : |x-y| ≤ 1
  · have H := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (spliceCutoff_contDiff (n := 1)).differentiable (by norm_num) z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using hLb z) (mem_univ y) (mem_univ x)
    have ht : |x-y| ≤ |x-y|^((1:ℝ)/4) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (abs_nonneg _) h (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at H
    exact H.trans (mul_le_mul (le_max_right _ _) ht (abs_nonneg _) (le_max_left _ _ |>.trans' (by norm_num)))
  · have H : 1 ≤ |x-y|^((1:ℝ)/4) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
        (le_of_not_ge h) (by norm_num : (0:ℝ) ≤ 1/4)
    refine (abs_le.mpr ⟨?_,?_⟩ : |spliceCutoff x-spliceCutoff y| ≤ 1).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) H))
    · linarith [spliceCutoff_nonneg x,spliceCutoff_le_one y]
    · linarith [spliceCutoff_nonneg y,spliceCutoff_le_one x]

private theorem quarter_holder_mul {f g : ℝ → ℝ} {M N A B : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hN : ∀ x, |g x| ≤ N)
    (hA : ∀ x y, |f x-f y| ≤ A*|x-y|^((1:ℝ)/4))
    (hB : ∀ x y, |g x-g y| ≤ B*|x-y|^((1:ℝ)/4))
    (x y : ℝ) :
    |f x*g x-f y*g y| ≤ (M*B+A*N)*|x-y|^((1:ℝ)/4) := by
  rw [show f x*g x-f y*g y = f x*(g x-g y)+(f x-f y)*g y by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hM _) (hB _ _) (abs_nonneg _) ((abs_nonneg _).trans (hM x)))
    (mul_le_mul (hA _ _) (hN _) (abs_nonneg _) ((abs_nonneg _).trans (hA x y)))).trans_eq (by ring)

private theorem intervalQuasimode_quarter_holder (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |intervalQuasimode j x-intervalQuasimode j y| ≤ B*|x-y|^((1:ℝ)/4) := by
  obtain ⟨L,hL,hLb⟩ := spliceCutoff_quarter_holder
  obtain ⟨H,hH,hHb⟩ := halfLineTrace_quarter_holder
  obtain ⟨M,hM,hMb⟩ := bounded_trace
  let μ := modeCenter j
  let ψ := endpointTrace (-1) μ
  let σ : ℝ := (-1)^j
  have hμ : 0 < μ := modeCenter_pos j
  have hσ : |σ| = 1 := by simp [σ, abs_pow]
  let C := H*μ^((1:ℝ)/4)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp (x y : ℝ) : |ψ x-ψ y| ≤ C*|x-y|^((1:ℝ)/4) := by
    have H₀ := hHb (μ*(x- -1)) (μ*(y- -1))
    rw [show μ*(x- -1)-μ*(y- -1)=μ*(x-y) by ring,abs_mul,abs_of_pos hμ,
      Real.mul_rpow hμ.le (abs_nonneg _), ← mul_assoc] at H₀
    exact H₀
  have hp' (x y : ℝ) : |σ*ψ (-x)-σ*ψ (-y)| ≤ C*|x-y|^((1:ℝ)/4) := by
    rw [← mul_sub,abs_mul,hσ,one_mul]
    simpa only [show -x - -y = -(x-y) by ring,abs_neg] using hp (-x) (-y)
  have hm (x : ℝ) : |ψ x| ≤ M := hMb _
  have hm' (x : ℝ) : |σ*ψ (-x)| ≤ M := by rw [abs_mul,hσ,one_mul]; exact hm _
  have hq (x : ℝ) : |spliceCutoff x| ≤ 1 := by rw [abs_of_nonneg (spliceCutoff_nonneg _)]; exact spliceCutoff_le_one _
  have hq' (x : ℝ) : |1-spliceCutoff x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (spliceCutoff_le_one _))]
    linarith [spliceCutoff_nonneg x]
  have hL' (x y : ℝ) : |(1-spliceCutoff x)-(1-spliceCutoff y)| ≤ L*|x-y|^((1:ℝ)/4) := by
    simpa only [show (1-spliceCutoff x)-(1-spliceCutoff y) = -(spliceCutoff x-spliceCutoff y) by ring,abs_neg]
      using hLb x y
  refine ⟨2*(C+L*M),by positivity,?_⟩
  intro x y
  unfold intervalQuasimode
  change |((1-spliceCutoff x)*ψ x+spliceCutoff x*(σ*ψ (-x)))-
    ((1-spliceCutoff y)*ψ y+spliceCutoff y*(σ*ψ (-y)))| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (quarter_holder_mul hq' hm hL' hp x y)
    (quarter_holder_mul hq hm' hLb hp' x y)).trans_eq (by ring))

private theorem intervalQuasimode_deriv_depth_bound (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ interval, |deriv (intervalQuasimode j) x| ≤ D*(intervalDepth x)^((-3:ℝ)/4) := by
  obtain ⟨L,hL,hLb⟩ := spliceCutoff_deriv_bounded
  obtain ⟨M,hM,hMb⟩ := bounded_trace
  let μ := modeCenter j
  let σ : ℝ := (-1)^j
  let C := μ*(1+quarterMass*μ^((-3:ℝ)/4))
  have hμ : 0 < μ := modeCenter_pos j
  have hC : 0 ≤ C := by dsimp [C]; positivity [quarterMass_nonneg]
  have hσ : |σ| = 1 := by simp [σ, abs_pow]
  refine ⟨2*(L*M+C),by positivity,?_⟩
  intro x hx
  let d := intervalDepth x
  let a := μ*(x+1)
  let b := μ*(1-x)
  have hd : 0 < d := intervalDepth_pos hx
  have ha : 0 < a := mul_pos hμ (by linarith [hx.1])
  have hb : 0 < b := mul_pos hμ (by linarith [hx.2])
  have hdb : 1 ≤ d^((-3:ℝ)/4) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hd (intervalDepth_le_one x)
      (by norm_num : (-3:ℝ)/4 ≤ 0)
  have hc' (v : ℝ) (hv : 0 < v) (hv' : μ*d ≤ v) :
      μ*|deriv halfLineTrace v| ≤ C*d^((-3:ℝ)/4) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hμ hd) hv' (by norm_num : (-3:ℝ)/4 ≤ 0)
    rw [Real.mul_rpow hμ.le hd.le] at hpow
    calc
      _ ≤ μ*(1+quarterMass*v^((-3:ℝ)/4)) := mul_le_mul_of_nonneg_left (halfLineTrace_deriv_bound hv) hμ.le
      _ ≤ μ*(d^((-3:ℝ)/4)+quarterMass*(μ^((-3:ℝ)/4)*d^((-3:ℝ)/4))) :=
        mul_le_mul_of_nonneg_left (add_le_add hdb (mul_le_mul_of_nonneg_left hpow quarterMass_nonneg)) hμ.le
      _ = _ := by dsimp [C]; ring
  have h₁ := hc' a ha (mul_le_mul_of_nonneg_left (min_le_left (x+1) (1-x)) hμ.le)
  have h₂ := hc' b hb (mul_le_mul_of_nonneg_left (min_le_right (x+1) (1-x)) hμ.le)
  let F := fun y : ℝ => halfLineTrace (μ*(y+1))
  let G := fun y : ℝ => σ*halfLineTrace (μ*(1-y))
  have hF : HasDerivAt F (deriv halfLineTrace a*μ) x := by
    have h := (halfLineTrace_hasDerivAt ha).differentiableAt.hasDerivAt
    simpa only [F,a,Function.comp_def,mul_one,id_eq] using
      h.comp x (((hasDerivAt_id x).add_const 1).const_mul μ)
  have hG : HasDerivAt G (σ*(deriv halfLineTrace b*(-μ))) x := by
    have h := (halfLineTrace_hasDerivAt hb).differentiableAt.hasDerivAt
    simpa only [G,b,Function.comp_def,zero_sub,mul_neg,mul_one,Pi.sub_apply,id_eq] using
      (h.comp x (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul μ)).const_mul σ
  have hq : HasDerivAt spliceCutoff (deriv spliceCutoff x) x :=
    ((spliceCutoff_contDiff (n := 1)).differentiable (by norm_num) x).hasDerivAt
  have htrial : HasDerivAt (intervalQuasimode j)
      ((-deriv spliceCutoff x)*F x+(1-spliceCutoff x)*(deriv halfLineTrace a*μ)+
       (deriv spliceCutoff x*G x+spliceCutoff x*(σ*(deriv halfLineTrace b*(-μ))))) x := by
    have hQ0 : HasDerivAt (fun y : ℝ => 1-spliceCutoff y) (-deriv spliceCutoff x) x := by
      change HasDerivAt ((fun _ : ℝ => (1:ℝ))-spliceCutoff) _ _
      have h0 : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 x := hasDerivAt_const x 1
      simpa only [zero_sub] using h0.sub hq
    have he : (fun y => (1-spliceCutoff y)*F y+spliceCutoff y*G y) = intervalQuasimode j := by
      ext y
      simp only [F,G,intervalQuasimode,endpointTrace,μ,σ,sub_neg_eq_add,show 1-y= -y+1 by ring]
    rw [← he]
    exact (hQ0.mul hF).add (hq.mul hG)
  rw [htrial.deriv]
  have hQ : |spliceCutoff x| ≤ 1 := by rw [abs_of_nonneg (spliceCutoff_nonneg _)]; exact spliceCutoff_le_one _
  have hQ' : |1-spliceCutoff x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (spliceCutoff_le_one _))]
    linarith [spliceCutoff_nonneg x]
  have hGG : |G x| ≤ M := by dsimp [G]; rw [abs_mul,hσ,one_mul]; exact hMb _
  have hA₁ : |(-deriv spliceCutoff x)*F x| ≤ L*M := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul (hLb _) (hMb _) (abs_nonneg _) hL
  have hA₂ : |(1-spliceCutoff x)*(deriv halfLineTrace a*μ)| ≤ C*d^((-3:ℝ)/4) := by
    rw [abs_mul,abs_mul,abs_of_pos hμ,mul_comm (|deriv halfLineTrace a|) μ]
    exact (mul_le_of_le_one_left (by positivity) hQ').trans h₁
  have hA₃ : |deriv spliceCutoff x*G x| ≤ L*M := by
    rw [abs_mul]
    exact mul_le_mul (hLb _) hGG (abs_nonneg _) hL
  have hA₄ : |spliceCutoff x*(σ*(deriv halfLineTrace b*(-μ)))| ≤ C*d^((-3:ℝ)/4) := by
    rw [abs_mul, abs_mul, abs_mul, hσ, one_mul, abs_neg, abs_of_pos hμ,
      mul_comm (|deriv halfLineTrace b|) μ]
    exact (mul_le_of_le_one_left (by positivity) hQ).trans h₂
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hA₁ hA₂))
    ((abs_add_le ..).trans (add_le_add hA₃ hA₄))) |>.trans ?_
  have h := le_mul_of_one_le_right (mul_nonneg hL hM) hdb
  nlinarith only [h]

theorem intervalQuasimode_form (j : ℕ) : IsFormDomain (intervalQuasimode j) := by
  obtain ⟨D,hD,hDb⟩ := intervalQuasimode_deriv_depth_bound j
  obtain ⟨B,hB,hBb⟩ := intervalQuasimode_quarter_holder j
  apply quasimode_form_of_endpoint_bounds hD hB (intervalQuasimode_continuous j)
    (intervalQuasimode_mass_form j) (fun _ hx => intervalQuasimode_zero_off j hx) _ hDb hBb
  intro x hx
  exact ((intervalQuasimode_contDiffOn j).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)

end OMA.MO433746IntervalSpectrum
namespace HalfLaplaceProof

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
open OMA.S_mo_433746

private noncomputable def symmetricKernel (h : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (2 * h x - h (x+t) - h (x-t)) / t^2

noncomputable def principalValue (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in Ioi (0:ℝ), symmetricKernel h x t) / Real.pi

/-- The first derivatives cancel when the two opposite displacements are added. -/
private theorem symmetric_short_bound {h : ℝ → ℝ} (hc : ContDiffOn ℝ 2 h interval)
    {a b δ : ℝ} (_hδ : 0 < δ) (hleft : -1 < a-δ) (hright : b+δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ∀ t ∈ Ioo (0:ℝ) δ,
      |symmetricKernel h x t| ≤ C := by
  have hi : IsOpen interval := isOpen_Ioo
  have hin : Icc (a-δ) (b+δ) ⊆ interval := fun x hx ↦
    ⟨hleft.trans_le hx.1, hx.2.trans_lt hright⟩
  have hD : ContDiffOn ℝ 1 (deriv h) interval := hc.deriv_of_isOpen hi (by norm_num)
  have hDD : ContinuousOn (deriv (deriv h)) interval :=
    hD.continuousOn_deriv_of_isOpen hi (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDD.mono hin)
  let L : ℝ := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  have hLc (x : ℝ) (hx : x ∈ Icc (a-δ) (b+δ)) : ‖deriv (deriv h) x‖ ≤ L :=
    (hM x hx).trans (le_max_left _ _)
  have hh (x : ℝ) (hx : x ∈ interval) : DifferentiableAt ℝ h x :=
    ((hc.contDiffAt (hi.mem_nhds hx)).differentiableAt (by norm_num))
  have hd (x : ℝ) (hx : x ∈ interval) : DifferentiableAt ℝ (deriv h) x :=
    ((hD.contDiffAt (hi.mem_nhds hx)).differentiableAt (by norm_num))
  refine ⟨2*L, by positivity, ?_⟩
  intro x hx t ht
  have hw : Icc (x-t) (x+t) ⊆ Icc (a-δ) (b+δ) := by
    intro y hy
    exact ⟨by linarith [hx.1,hy.1,ht.2],by linarith [hx.2,hy.2,ht.2]⟩
  have hxw : x ∈ Icc (x-t) (x+t) := ⟨by linarith [ht.1],by linarith [ht.1]⟩
  let g := fun y : ℝ ↦ h y - (y-x) * deriv h x
  have hG (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : HasDerivAt g (deriv h y - deriv h x) y := by
    change HasDerivAt (h - fun z : ℝ ↦ (z-x)*deriv h x) _ _
    simpa using (hh y (hin (hw hy))).hasDerivAt.sub
      (((hasDerivAt_id y).sub_const x).mul_const (deriv h x))
  have hGbound (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : ‖deriv g y‖ ≤ L*t := by
    rw [(hG y hy).deriv]
    have hdif := (convex_Icc (a-δ) (b+δ)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ hd z (hin hz)) hLc (hw hxw) (hw hy)
    calc
      ‖deriv h y - deriv h x‖ ≤ L * ‖y-x‖ := hdif
      _ ≤ L*t := by
        rw [Real.norm_eq_abs]
        gcongr
        exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hr (y : ℝ) (hy : y ∈ Icc (x-t) (x+t)) : |g y - g x| ≤ L*t*|y-x| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (x-t) (x+t)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hG z hz).differentiableAt) hGbound hxw hy
  have hab : x-t ≤ x+t := by linarith [ht.1]
  have hp := hr (x+t) (right_mem_Icc.mpr hab)
  have hm := hr (x-t) (left_mem_Icc.mpr hab)
  rw [show x+t-x=t by ring, abs_of_pos ht.1] at hp
  rw [show x-t-x= -t by ring, abs_neg, abs_of_pos ht.1] at hm
  rw [symmetricKernel, abs_div, abs_of_nonneg (sq_nonneg t),
      div_le_iff₀ (sq_pos_of_pos ht.1)]
  calc
    |2*h x - h (x+t) - h (x-t)| = |(g x-g (x+t))+(g x-g (x-t))| := by
      congr 1
      dsimp [g]
      ring
    _ ≤ |g (x+t)-g x|+|g (x-t)-g x| := by
      simpa only [abs_sub_comm (g x) (g (x+t)), abs_sub_comm (g x) (g (x-t))]
        using abs_add_le (g x-g (x+t)) (g x-g (x-t))
    _ ≤ 2*L*t^2 := by nlinarith only [hp,hm]

private lemma integrable_inverse_sq_right {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ ↦ (t^2)⁻¹) (Ioi d) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hd).congr_fun ?_
    measurableSet_Ioi
  intro t ht
  change t ^ (-2 : ℝ) = (t^2)⁻¹
  rw [Real.rpow_neg (hd.trans ht).le, Real.rpow_ofNat]

private lemma continuous_form_support {h : ℝ → ℝ} (hc : Continuous h) (hf : IsFormDomain h) :
    ∀ x ∉ Icc (-1:ℝ) 1, h x = 0 := by
  let U := (Icc (-1:ℝ) 1)ᶜ
  have ho : IsOpen U := isClosed_Icc.isOpen_compl
  have hsub : interval ⊆ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self
  have hz : h =ᵐ[(volume : Measure ℝ).restrict U] (fun _ ↦ 0) := by
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict U, h x = 0
    rw [ae_restrict_iff' ho.measurableSet]
    filter_upwards [hf.2.1] with x hx hxu
    exact hx (fun hxi ↦ hxu (hsub hxi))
  exact Measure.eqOn_open_of_ae_eq hz ho hc.continuousOn continuous_const.continuousOn

private lemma bounded_continuous_form {h : ℝ → ℝ} (hc : Continuous h) (hf : IsFormDomain h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |h x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · have h := hM x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · simp [continuous_form_support hc hf x hx]

private lemma symmetric_majorant {h : ℝ → ℝ} (hc : ContDiffOn ℝ 2 h interval)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ x ∈ Icc a b, ∀ t > 0, |symmetricKernel h x t| ≤ B t := by
  let δ := min (a+1) (1-b) / 2
  have hδ' : 0 < min (a+1) (1-b) := lt_min (by linarith) (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlo : -1 < a-δ := by dsimp [δ]; linarith [min_le_left (a+1) (1-b)]
  have hhi : b+δ < 1 := by dsimp [δ]; linarith [min_le_right (a+1) (1-b)]
  obtain ⟨C, hC, hbound⟩ := symmetric_short_bound hc hδ hlo hhi
  let B₀ := (Ioc 0 (δ/2)).indicator (fun _ : ℝ ↦ C)
  let B₁ := (Ioi (δ/2)).indicator (fun t : ℝ ↦ (4*M) * (t^2)⁻¹)
  refine ⟨B₀+B₁, ?_, ?_⟩
  · apply Integrable.add
    · exact (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (C := C) (measure_Ioc_lt_top.ne))
    · apply (integrable_indicator_iff measurableSet_Ioi).mpr
      change Integrable _ ((volume : Measure ℝ).restrict (Ioi (δ/2)))
      exact (integrable_inverse_sq_right (show 0 < δ/2 by positivity)).const_mul (4*M)
  · intro x hx t ht
    change _ ≤ B₀ t + B₁ t
    by_cases htd : t ≤ δ/2
    · have h₀ : t ∈ Ioc 0 (δ/2) := ⟨ht,htd⟩
      have h₁ : t ∉ Ioi (δ/2) := not_lt.mpr htd
      simp only [B₀,B₁,indicator_of_mem h₀,indicator_of_notMem h₁,add_zero]
      exact hbound x hx t ⟨ht, by linarith⟩
    · have h₀ : t ∉ Ioc 0 (δ/2) := fun h ↦ htd h.2
      have h₁ : t ∈ Ioi (δ/2) := lt_of_not_ge htd
      simp only [B₀,B₁,indicator_of_mem h₁,indicator_of_notMem h₀,zero_add,
        symmetricKernel, abs_div, abs_of_nonneg (sq_nonneg t)]
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc
        |2*h x-h (x+t)-h (x-t)| ≤ |2*h x-h (x+t)| + |h (x-t)| := abs_sub _ _
        _ ≤ (|2*h x| + |h (x+t)|) + |h (x-t)| := by gcongr; exact abs_sub _ _
        _ ≤ 4*M := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hM x,hM (x+t),hM (x-t)]

private lemma continuous_symmetric_right {h : ℝ → ℝ} (hc : Continuous h) (t : ℝ) :
    Continuous (fun x : ℝ ↦ symmetricKernel h x t) := by
  unfold symmetricKernel
  fun_prop

private lemma integral_symmetric_ae {h : ℝ → ℝ} (hc : Continuous h) {x : ℝ} :
    AEStronglyMeasurable (symmetricKernel h x) (volume.restrict (Ioi 0)) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold symmetricKernel
  fun_prop

theorem principalValue_continuousOn {h : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h) :
    ContinuousOn (principalValue h) interval := by
  obtain ⟨M, _, hM⟩ := bounded_continuous_form hc hf
  intro x hx
  obtain ⟨a, ha, hax⟩ := exists_between hx.1
  obtain ⟨b, hxb, hb⟩ := exists_between hx.2
  obtain ⟨B, hB, hbound⟩ := symmetric_majorant hs hM ha hb
  have hxevent : ∀ᶠ z in 𝓝 x, z ∈ Icc a b :=
    mem_of_superset (isOpen_Ioo.mem_nhds ⟨hax,hxb⟩) Ioo_subset_Icc_self
  have htend : Tendsto (fun z ↦ ∫ t in Ioi (0:ℝ), symmetricKernel h z t) (𝓝 x)
      (𝓝 (∫ t in Ioi (0:ℝ), symmetricKernel h x t)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun z ↦ integral_symmetric_ae hc
    · filter_upwards [hxevent] with z hz
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs] using hbound z hz t ht
    · exact hB.integrableOn
    · exact Eventually.of_forall fun t ↦ (continuous_symmetric_right hc t).tendsto x
  exact (htend.div_const Real.pi).mono_left nhdsWithin_le_nhds

private noncomputable def cutKernel (h : ℝ → ℝ) (x ε y : ℝ) : ℝ :=
  if ε < |x-y| then (h x - h y) / (x-y)^2 else 0

private noncomputable def radialTail (ε t : ℝ) : ℝ :=
  if ε < |t| then (t^2)⁻¹ else 0

private lemma radialTail_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (radialTail ε) := by
  let f : ℝ → ℝ := (Ioi ε).indicator (fun t : ℝ ↦ (t^2)⁻¹)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrable_inverse_sq_right hε)
  have hneg : Integrable (fun t ↦ f (-t)) := ((Measure.measurePreserving_neg volume).integrable_comp hf.aestronglyMeasurable).mpr hf
  have heq (t : ℝ) : radialTail ε t = f t + f (-t) := by
    by_cases hp : ε < t
    · have ht : 0 < t := hε.trans hp
      simp [radialTail, f, abs_of_pos ht, hp, show ¬ ε < -t by linarith]
    · by_cases hn : ε < -t
      · have ht : t < 0 := by linarith
        simp [radialTail, f, abs_of_neg ht, hp, hn]
      · have h := abs_le.mpr ⟨show -ε ≤ t by linarith, le_of_not_gt hp⟩
        simp [radialTail, f, hp, hn, not_lt.mpr h]
  exact (hf.add hneg).congr (Eventually.of_forall fun t ↦ (heq t).symm)

private lemma cutKernel_eq_mul (h : ℝ → ℝ) (x ε y : ℝ) :
    cutKernel h x ε y = (h x - h y) * radialTail ε (x-y) := by
  unfold cutKernel radialTail
  split <;> simp_all [div_eq_mul_inv]

private lemma integral_cutKernel_eq (h : ℝ → ℝ) (x ε : ℝ) :
    (∫ y, cutKernel h x ε y) / Real.pi = truncatedOperator h x ε := by
  rw [truncatedOperator, ← integral_indicator (show MeasurableSet {y : ℝ | ε < |x-y|} by
    exact measurableSet_lt measurable_const (by fun_prop))]
  rfl

private lemma truncated_symmetric_eq {h : ℝ → ℝ} (hc : Continuous h) {M : ℝ}
    (hM : ∀ x, |h x| ≤ M) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    truncatedOperator h x ε = (∫ t in Ioi ε, symmetricKernel h x t) / Real.pi := by
  let fp := fun t : ℝ ↦ (h x-h (x+t)) / t^2
  let fm := fun t : ℝ ↦ (h x-h (x-t)) / t^2
  have hpm : ∀ t : ℝ, |h x-h t| ≤ 2*M := fun t ↦
    (abs_sub _ _).trans (by linarith [hM x,hM t])
  have hi (g : ℝ → ℝ) (hg : Measurable g) (hgb : ∀ t, |g t| ≤ 2*M) :
      IntegrableOn (fun t ↦ g t / t^2) (Ioi ε) := by
    refine ((integrable_inverse_sq_right hε).const_mul (2*M)).mono' (by
      exact (hg.div (by fun_prop)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_div,abs_of_nonneg (sq_nonneg t),div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hgb t) (by positivity)
  have hip := hi _ (by fun_prop : Measurable (fun t : ℝ ↦ h x-h (x+t))) (fun t ↦ hpm (x+t))
  have him := hi _ (by fun_prop : Measurable (fun t : ℝ ↦ h x-h (x-t))) (fun t ↦ hpm (x-t))
  let Fp := (Ioi ε).indicator fp
  let Fm := (Ioi ε).indicator fm
  have hFp : Integrable Fp := (integrable_indicator_iff measurableSet_Ioi).mpr hip
  have hFm : Integrable Fm := (integrable_indicator_iff measurableSet_Ioi).mpr him
  have hFmn : Integrable (fun t ↦ Fm (-t)) := ((Measure.measurePreserving_neg volume).integrable_comp hFm.aestronglyMeasurable).mpr hFm
  have heq (t : ℝ) : cutKernel h x ε (x+t) = Fp t + Fm (-t) := by
    have hs : x-(x+t) = -t := by ring
    have hr : x-(-t) = x+t := by ring
    by_cases hp : ε < t
    · have ht : 0 < t := hε.trans hp
      simp [cutKernel, hs, abs_of_pos ht, hp, Fp, Fm, fp, show ¬ ε < -t by linarith]
    · by_cases hn : ε < -t
      · have ht : t < 0 := by linarith
        simp [cutKernel, hs, hr, abs_of_neg ht, hp, hn, Fp, Fm, fm]
      · have h := abs_le.mpr ⟨show -ε ≤ t by linarith, le_of_not_gt hp⟩
        simp [cutKernel, hs, hp, hn, not_lt.mpr h, Fp, Fm]
  rw [← integral_cutKernel_eq, ← integral_add_left_eq_self (cutKernel h x ε) x]
  simp_rw [heq]
  rw [integral_add hFp hFmn, integral_neg_eq_self Fm volume]
  unfold Fp Fm
  rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]
  rw [← integral_add hip him]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by
    dsimp [fp,fm,symmetricKernel]
    ring

private lemma truncated_tendsto_principalValue {h : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h) {x : ℝ} (hx : x ∈ interval) :
    Tendsto (truncatedOperator h x) (𝓝[>] (0:ℝ)) (𝓝 (principalValue h x)) := by
  obtain ⟨M, _, hM⟩ := bounded_continuous_form hc hf
  obtain ⟨B,hB,hbound⟩ := symmetric_majorant hs hM hx.1 hx.2
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let F := fun ε : ℝ ↦ (Ioi ε).indicator (symmetricKernel h x)
  have htend : Tendsto (fun ε ↦ ∫ t, F ε t ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, symmetricKernel h x t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun ε ↦ (integral_symmetric_ae hc).indicator measurableSet_Ioi
    · refine Eventually.of_forall fun ε ↦ ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have hb := hbound x ⟨le_rfl,le_rfl⟩ t ht
      by_cases hε : t ∈ Ioi ε
      · simpa [F,indicator_of_mem hε, Real.norm_eq_abs] using hb
      · simpa [F,indicator_of_notMem hε] using (abs_nonneg _).trans hb
    · exact hB.integrableOn
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < t :=
        (isOpen_Iio.mem_nhds ht : Iio t ∈ 𝓝 (0:ℝ)) |> nhdsWithin_le_nhds
      exact tendsto_const_nhds.congr' <| he.mono fun ε hε ↦ (indicator_of_mem hε _).symm
  have hEq : (fun ε ↦ (∫ t, F ε t ∂μ) / Real.pi) =ᶠ[𝓝[>] (0:ℝ)] truncatedOperator h x := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    rw [truncated_symmetric_eq hc hM x hε]
    unfold F
    dsimp only [μ]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    rw [inter_eq_self_of_subset_left (Ioi_subset_Ioi hε.le)]
  exact (htend.div_const Real.pi).congr' hEq

private noncomputable abbrev vol2 : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private noncomputable def differenceQuotient (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (h z.1 - h z.2) / (z.1-z.2)

private lemma differenceQuotient_aesm {h : ℝ → ℝ} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (differenceQuotient h) vol2 := by
  have hfst : AEMeasurable (fun z : ℝ × ℝ ↦ h z.1) vol2 :=
    hh.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hsnd : AEMeasurable (fun z : ℝ × ℝ ↦ h z.2) vol2 :=
    hh.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ((hfst.sub hsnd).div (by fun_prop)).aestronglyMeasurable

private lemma differenceQuotient_memLp {h : ℝ → ℝ} (hh : IsFormDomain h) :
    MemLp (differenceQuotient h) 2 vol2 := by
  apply (memLp_two_iff_integrable_sq (differenceQuotient_aesm hh.1.aestronglyMeasurable)).mpr
  have he := hh.2.2
  change Integrable (fun z : ℝ × ℝ ↦ (h z.1-h z.2)^2/(z.1-z.2)^2) vol2 at he
  simpa only [differenceQuotient, div_pow] using he

private lemma energy_integrable {h g : ℝ → ℝ} (hh : IsFormDomain h) (hg : IsFormDomain g) :
    Integrable (fun z ↦ differenceQuotient h z * differenceQuotient g z) vol2 :=
  (differenceQuotient_memLp hh).integrable_mul (differenceQuotient_memLp hg)

private lemma energy_eq_quotients (h g : ℝ → ℝ) : energy h g =
    (∫ z, differenceQuotient h z * differenceQuotient g z ∂vol2) / (2*Real.pi) := by
  unfold energy
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by simp [differenceQuotient, pow_two, div_mul_div_comm]

private noncomputable def directedIntegrand (h g : ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  g z.1 * cutKernel h z.1 ε z.2

private noncomputable def cutEnergy (h g : ℝ → ℝ) (ε : ℝ) : ℝ × ℝ → ℝ :=
  {z : ℝ × ℝ | ε < |z.1-z.2|}.indicator
    (fun z ↦ differenceQuotient h z * differenceQuotient g z)

private lemma directed_integrable {h g : ℝ → ℝ} (hc : Continuous h) (hg : Integrable g)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Integrable (directedIntegrand h g ε) vol2 := by
  have hK : Integrable (fun z : ℝ × ℝ ↦ |g z.1| * radialTail ε z.2) vol2 :=
    hg.norm.mul_prod (radialTail_integrable hε)
  have hK' : Integrable (fun z : ℝ × ℝ ↦ |g z.1| * radialTail ε (-z.1+z.2)) vol2 :=
    ((measurePreserving_prod_neg_add (volume : Measure ℝ) volume).integrable_comp
      hK.aestronglyMeasurable).mpr hK
  have hdir : AEStronglyMeasurable (directedIntegrand h g ε) vol2 := by
    unfold directedIntegrand
    apply (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    refine Measurable.aestronglyMeasurable ?_
    unfold cutKernel
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  refine (hK'.const_mul (2*M)).mono' hdir ?_
  exact Eventually.of_forall fun z ↦ by
    have htail : radialTail ε (z.1-z.2) = radialTail ε (-z.1+z.2) := by
      rw [show -z.1+z.2 = -(z.1-z.2) by ring]
      rw [radialTail,radialTail,abs_neg,neg_sq]
    have hnn : 0 ≤ radialTail ε (-z.1+z.2) := by unfold radialTail; split <;> positivity
    rw [directedIntegrand,cutKernel_eq_mul,htail,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hnn]
    calc
      |g z.1| * (|h z.1-h z.2| * radialTail ε (-z.1+z.2))
          ≤ |g z.1| * ((2*M) * radialTail ε (-z.1+z.2)) := by
        gcongr
        exact (abs_sub _ _).trans (by linarith [hM z.1,hM z.2])
      _ = _ := by ring

private lemma cutEnergy_split (h g : ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) :
    cutEnergy h g ε z = directedIntegrand h g ε z + directedIntegrand h g ε z.swap := by
  have happ : |z.2-z.1| = |z.1-z.2| := abs_sub_comm _ _
  by_cases hz : ε < |z.1-z.2|
  · simp only [cutEnergy,directedIntegrand,cutKernel,Prod.fst_swap,Prod.snd_swap,happ,
      hz,if_true,indicator_of_mem (show z ∈ {z : ℝ × ℝ | ε < |z.1-z.2|} from hz),differenceQuotient]
    rw [show z.2-z.1 = -(z.1-z.2) by ring, neg_sq, div_mul_div_comm, ← pow_two]
    ring
  · simp only [cutEnergy,directedIntegrand,cutKernel,Prod.fst_swap,Prod.snd_swap,happ,
      hz,if_false,indicator_of_notMem (show z ∉ {z : ℝ × ℝ | ε < |z.1-z.2|} from hz),mul_zero,add_zero]

private lemma energy_truncated_eq {h g : ℝ → ℝ} (hc : Continuous h) (hf : IsFormDomain h)
    (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    (∫ z, cutEnergy h g ε z ∂vol2) / (2*Real.pi) = ∫ x, g x * truncatedOperator h x ε := by
  obtain ⟨M, _, hM⟩ := bounded_continuous_form hc hf
  have hi := directed_integrable hc hg hM hε
  simp_rw [cutEnergy_split]
  have hswap : Integrable (fun z ↦ directedIntegrand h g ε z.swap) vol2 := hi.swap
  rw [integral_add hi hswap, integral_prod_swap]
  rw [integral_prod _ hi]
  have heq (x : ℝ) : (∫ y, directedIntegrand h g ε (x,y)) =
      Real.pi * (g x * truncatedOperator h x ε) := by
    simp only [directedIntegrand, integral_const_mul]
    rw [← integral_cutKernel_eq]
    field_simp [Real.pi_ne_zero]
  simp_rw [heq,integral_const_mul]
  field_simp [Real.pi_ne_zero]
  ring

private lemma cutEnergy_tendsto {h g : ℝ → ℝ} (hh : IsFormDomain h) (hg : IsFormDomain g) :
    Tendsto (fun ε ↦ (∫ z, cutEnergy h g ε z ∂vol2) / (2*Real.pi)) (𝓝[>] (0:ℝ))
      (𝓝 (energy h g)) := by
  rw [energy_eq_quotients]
  apply Tendsto.div_const
  let F : ℝ × ℝ → ℝ := fun z ↦ differenceQuotient h z * differenceQuotient g z
  have hi : Integrable F vol2 := energy_integrable hh hg
  apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖F z‖)
  · exact Eventually.of_forall fun ε ↦ hi.aestronglyMeasurable.indicator
      (measurableSet_lt measurable_const (by fun_prop))
  · exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ by
      change ‖cutEnergy h g ε z‖ ≤ ‖F z‖
      by_cases hz : z ∈ {z : ℝ × ℝ | ε < |z.1-z.2|}
      · simp [cutEnergy,indicator_of_mem hz,F]
      · simp [cutEnergy,indicator_of_notMem hz]
  · exact hi.norm
  · refine Eventually.of_forall fun z ↦ ?_
    by_cases hz : z.1 = z.2
    · have hz' : F z = 0 := by simp [F,differenceQuotient,hz]
      have hzero : ∀ ε, cutEnergy h g ε z = 0 := by
        intro ε
        change {w : ℝ × ℝ | ε < |w.1-w.2|}.indicator F z = 0
        by_cases hmem : z ∈ {w : ℝ × ℝ | ε < |w.1-w.2|}
        · rw [indicator_of_mem hmem,hz']
        · exact indicator_of_notMem hmem _
      change Tendsto (fun ε ↦ cutEnergy h g ε z) (𝓝[>] (0:ℝ)) (𝓝 (F z))
      rw [hz', show (fun ε ↦ cutEnergy h g ε z) = fun _ ↦ 0 from funext hzero]
      exact tendsto_const_nhds
    · have hp : 0 < |z.1-z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
      have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Iio |z.1-z.2| :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hp)
      exact tendsto_const_nhds.congr' <| he.mono fun ε hε ↦
        (indicator_of_mem (show z ∈ {z : ℝ × ℝ | ε < |z.1-z.2|} from hε) F).symm

private lemma truncated_measurable {h : ℝ → ℝ} (hc : Continuous h) (ε : ℝ) :
    Measurable (fun x ↦ truncatedOperator h x ε) := by
  have hcut : Measurable (fun z : ℝ × ℝ ↦ cutKernel h z.1 ε z.2) := by
    unfold cutKernel
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) measurable_const
  simp_rw [← integral_cutKernel_eq]
  exact (hcut.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _

private lemma bounded_truncated_on_compact {h : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h) {a b : ℝ}
    (ha : -1 < a) (hb : b < 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Icc a b, ∀ ε > 0, |truncatedOperator h x ε| ≤ C := by
  obtain ⟨M, _, hM⟩ := bounded_continuous_form hc hf
  obtain ⟨B,hB,hbound⟩ := symmetric_majorant hs hM ha hb
  refine ⟨(∫ t, |B t|) / Real.pi, div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) Real.pi_pos.le, ?_⟩
  intro x hx ε hε
  rw [truncated_symmetric_eq hc hM x hε, abs_div, abs_of_pos Real.pi_pos]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [← integral_indicator measurableSet_Ioi]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB.abs ?_
  exact Eventually.of_forall fun t ↦ by
    by_cases ht : t ∈ Ioi ε
    · rw [indicator_of_mem ht,Real.norm_eq_abs]
      exact (hbound x hx t (hε.trans ht)).trans (le_abs_self _)
    · simp [indicator_of_notMem ht]

private lemma form_integrable_of_compact {g : ℝ → ℝ} (hg : IsFormDomain g) {a b : ℝ}
    (hgs : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc a b → g x = 0) : Integrable g := by
  let F := (Icc a b).indicator g
  have heq : F =ᵐ[(volume : Measure ℝ)] g := by
    filter_upwards [hgs] with x hx
    by_cases hm : x ∈ Icc a b
    · exact indicator_of_mem hm _
    · rw [show F x = 0 from indicator_of_notMem hm _,hx hm]
  have hF : MemLp F 2 volume := MemLp.ae_eq heq.symm hg.1
  have hF1 : MemLp F 1 volume := hF.mono_exponent_of_measure_support_ne_top
    (fun x hx ↦ indicator_of_notMem hx _) measure_Icc_lt_top.ne (by norm_num)
  exact (memLp_one_iff_integrable.mp hF1).congr heq

private lemma form_pairing_on_compact {h g : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h) (hg : IsFormDomain g)
    {a b : ℝ} (ha : -1 < a) (hb : b < 1)
    (hgs : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc a b → g x = 0) :
    energy h g = ∫ x, g x * principalValue h x := by
  have hi := form_integrable_of_compact hg hgs
  obtain ⟨C,hC,hCt⟩ := bounded_truncated_on_compact hc hs hf ha hb
  have ht : Tendsto (fun ε ↦ ∫ x, g x * truncatedOperator h x ε) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, g x * principalValue h x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * |g x|)
    · exact Eventually.of_forall fun ε ↦ hi.aestronglyMeasurable.mul
        (truncated_measurable hc ε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
      filter_upwards [hgs] with x hx
      by_cases hxm : x ∈ Icc a b
      · rw [Real.norm_eq_abs,abs_mul,mul_comm C]
        exact mul_le_mul_of_nonneg_left (hCt x hxm ε hε) (abs_nonneg _)
      · simp [hx hxm]
    · exact hi.abs.const_mul C
    · filter_upwards [hgs] with x hx
      by_cases hxm : x ∈ Icc a b
      · exact (truncated_tendsto_principalValue hc hs hf
          ⟨ha.trans_le hxm.1,hxm.2.trans_lt hb⟩).const_mul (g x)
      · simp [hx hxm]
  have ht' := cutEnergy_tendsto hf hg
  have he : (fun ε ↦ (∫ z, cutEnergy h g ε z ∂vol2) / (2*Real.pi)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun ε ↦ ∫ x, g x * truncatedOperator h x ε) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    exact energy_truncated_eq hc hf hi hε
  exact tendsto_nhds_unique (ht'.congr' he) ht

private noncomputable def clipReal (B x : ℝ) : ℝ := max (-B) (min B x)

private lemma abs_clipReal_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |clipReal B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clipReal_le {R : ℝ} (hR : 0 < R) (f g : ℝ) :
    |f*g - clipReal (R*g^2) (f*g)| ≤ f^2/R := by
  let B := R*g^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases h : |f*g| ≤ B
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [clipReal,min_eq_right h₂,max_eq_right h₁,sub_self,abs_zero]
    positivity
  · have hr : |f * g| ≤ f^2/R := by
      by_cases hg : g = 0
      · rw [hg,mul_zero,abs_zero]; positivity
      have hga : 0 < |g| := abs_pos.mpr hg
      have hlt : R*|g| < |f| := by
        apply (mul_lt_mul_iff_right₀ hga).mp
        have ht := lt_of_not_ge h
        change R*g^2 < |f*g| at ht
        rw [abs_mul, ← sq_abs g, pow_two, ← mul_assoc] at ht
        nlinarith only [ht]
      apply (le_div_iff₀ hR).mpr
      rw [abs_mul,show |f| * |g| * R = |f| * (R * |g|) by ring,← sq_abs f,pow_two]
      exact mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
    refine le_trans ?_ hr
    have ht : B < |f*g| := lt_of_not_ge h
    rcases lt_or_ge (f*g) 0 with hp | hp
    · rw [abs_of_neg hp] at ht hr ⊢
      have ht' : f*g ≤ -B := by linarith
      rw [clipReal,min_eq_right (by linarith),max_eq_left ht',
        abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg hp] at ht hr ⊢
      rw [clipReal,min_eq_left ht.le,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
      linarith

/-- A bounded family of real L² functions that converges pointwise has convergent
pairings against any fixed real L² test. The clipped product is dominated by a
constant times the square of the test, and the clipping error is uniformly small. -/
private lemma tendsto_l2_pairing {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → X → ℝ} {f₀ g : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h₀ : MemLp f₀ 2 μ) (hg : MemLp g 2 μ)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) l (𝓝 (f₀ x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ᶠ n in l, (∫ x, f n x ^ 2 ∂μ) ≤ C)
    (hC₀ : (∫ x, f₀ x ^ 2 ∂μ) ≤ C) :
    Tendsto (fun n ↦ ∫ x, f n x*g x ∂μ) l (𝓝 (∫ x, f₀ x*g x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := 4*C/ε+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : C/R < ε/4 := by
    apply (div_lt_iff₀ hR).mpr
    dsimp [R]
    have hh : ε/4*(4*C/ε+1) = C+ε/4 := by field_simp [hε.ne']
    rw [hh]
    linarith
  let B := fun x ↦ R*g x^2
  let A := fun u : X → ℝ ↦ fun x ↦ clipReal (B x) (u x*g x)
  have hBi : Integrable B μ := hg.integrable_sq.const_mul R
  have hB' : ∀ x, 0 ≤ B x := by intro x; dsimp [B]; positivity
  have haesm {u : X → ℝ} (hu : MemLp u 2 μ) : AEStronglyMeasurable (A u) μ := by
    exact ((hBi.aemeasurable.neg).max
      (hBi.aemeasurable.min (hu.aemeasurable.mul hg.aemeasurable))).aestronglyMeasurable
  have hbnd (u : X → ℝ) : ∀ x, ‖A u x‖ ≤ B x := by
    intro x
    exact abs_clipReal_le (hB' x) _
  have hai {u : X → ℝ} (hu : MemLp u 2 μ) : Integrable (A u) μ :=
    hBi.mono' (haesm hu) (Eventually.of_forall (hbnd u))
  have ht : Tendsto (fun n ↦ ∫ x, A (f n) x ∂μ) l (𝓝 (∫ x, A f₀ x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun n ↦ haesm (hf n))
      (Eventually.of_forall fun n ↦ Eventually.of_forall (hbnd (f n))) hBi
    filter_upwards [hpt] with x hx
    unfold A clipReal
    exact tendsto_const_nhds.max (tendsto_const_nhds.min (hx.mul_const (g x)))
  have herr {u : X → ℝ} (hu : MemLp u 2 μ) (hCb : (∫ x, u x^2 ∂μ) ≤ C) :
      dist (∫ x, u x*g x ∂μ) (∫ x, A u x ∂μ) ≤ C/R := by
    have huI : Integrable (fun x ↦ u x*g x) μ := hu.integrable_mul hg
    rw [dist_eq_norm, ← integral_sub huI (hai hu)]
    have hb : Integrable (fun x ↦ u x^2/R) μ := hu.integrable_sq.div_const R
    calc
      ‖∫ x, (fun y ↦ u y*g y) x - A u x ∂μ‖ ≤ ∫ x, u x^2/R ∂μ := by
        exact norm_integral_le_of_norm_le hb (Eventually.of_forall fun x ↦
          abs_sub_clipReal_le hR (u x) (g x))
      _ ≤ C/R := by rw [integral_div]; exact div_le_div_of_nonneg_right hCb hR.le
  filter_upwards [hCb, Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with n hn hn'
  calc
    dist (∫ x, f n x*g x ∂μ) (∫ x, f₀ x*g x ∂μ)
        ≤ dist (∫ x, f n x*g x ∂μ) (∫ x, A (f n) x ∂μ) +
            (dist (∫ x, A (f n) x ∂μ) (∫ x, A f₀ x ∂μ) +
            dist (∫ x, A f₀ x ∂μ) (∫ x, f₀ x*g x ∂μ)) := by
          exact (dist_triangle _ (∫ x, A (f n) x ∂μ) _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by
      have h₁ := (herr (hf n) hn).trans_lt hsmall
      have h₂ := (herr h₀ hC₀).trans_lt hsmall
      rw [dist_comm (∫ x, A f₀ x ∂μ) (∫ x, f₀ x*g x ∂μ)]
      linarith

private def dilate (t : ℝ) (h : ℝ → ℝ) (x : ℝ) := h (t*x)

private lemma l2_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : MemLp f 2 μ)
    {t : ℝ} (ht : t ≠ 0) : MemLp (fun x ↦ f (t • x)) 2 μ := by
  have hmap : MemLp f 2 (μ.map (fun x ↦ t • x)) := by
    rw [Measure.map_addHaar_smul μ ht]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map (by fun_prop)

private lemma quotient_dilate (h : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) (z : ℝ × ℝ) :
    differenceQuotient (dilate t h) z = t * differenceQuotient h (t • z) := by
  change (h (t*z.1)-h (t*z.2))/(z.1-z.2) = t*((h (t*z.1)-h (t*z.2))/(t*z.1-t*z.2))
  rw [← mul_sub]
  by_cases hz : z.1 = z.2
  · simp [hz]
  · field_simp [ht,sub_ne_zero.mpr hz]

private lemma l2_quotient_dilate {h : ℝ → ℝ} (hh : IsFormDomain h) {t : ℝ} (ht : t ≠ 0) :
    MemLp (differenceQuotient (dilate t h)) 2 vol2 := by
  rw [show differenceQuotient (dilate t h) = fun z ↦ t * differenceQuotient h (t • z)
    from funext (quotient_dilate h ht)]
  exact (l2_dilate (differenceQuotient_memLp hh) ht).const_mul t

private lemma dilate_ae_support {g : ℝ → ℝ} (hg : IsFormDomain g) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc (-a) a → dilate a⁻¹ g x = 0 := by
  have hq : Measure.QuasiMeasurePreserving (fun x : ℝ ↦ a⁻¹*x) volume volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Real.map_volume_mul_left (inv_ne_zero ha.ne')]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [hq.tendsto_ae.eventually hg.2.1] with x hx hout
  apply hx
  intro hin
  change -1 < a⁻¹*x ∧ a⁻¹*x < 1 at hin
  apply hout
  constructor
  · have h := mul_le_mul_of_nonneg_left hin.1.le ha.le
    rwa [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,mul_neg, mul_one] at h
  · have h := mul_le_mul_of_nonneg_left hin.2.le ha.le
    rwa [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,mul_one] at h

private lemma dilate_test_form {g : ℝ → ℝ} (hg : IsFormDomain g) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    IsFormDomain (dilate a⁻¹ g) := by
  refine ⟨l2_dilate hg.1 (inv_ne_zero ha.ne'),?_,?_⟩
  · filter_upwards [dilate_ae_support hg ha] with x hx xi
    exact hx (fun hyn ↦ xi ⟨by linarith [hyn.1],by linarith [hyn.2]⟩)
  · change Integrable (fun z : ℝ × ℝ ↦ (dilate a⁻¹ g z.1-dilate a⁻¹ g z.2)^2/(z.1-z.2)^2) vol2
    simpa only [differenceQuotient,div_pow] using
      (l2_quotient_dilate hg (inv_ne_zero ha.ne')).integrable_sq

private lemma integral_dilate_two (F : ℝ × ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ z, F (a • z) ∂vol2) = (a^2)⁻¹ * ∫ z, F z ∂vol2 := by
  rw [Measure.integral_comp_smul_of_nonneg vol2 F a (hR := ha), Module.finrank_prod, Module.finrank_self,
    show (1:ℕ)+1=2 by decide,smul_eq_mul]

private lemma dilate_quotient_square (h : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ z, differenceQuotient (dilate a h) z^2 ∂vol2 =
      ∫ z, differenceQuotient h z^2 ∂vol2 := by
  simp_rw [quotient_dilate h ha.ne',mul_pow,integral_const_mul]
  rw [integral_dilate_two (fun z ↦ differenceQuotient h z^2) ha.le]
  field_simp [ha.ne']

private lemma dilate_square (h : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x, dilate a h x^2) = a⁻¹ * ∫ x, h x^2 := by
  simpa [dilate,smul_eq_mul,abs_of_pos (inv_pos.mpr ha)] using
    Measure.integral_comp_mul_left (fun x ↦ h x^2) a

private lemma dilate_pair (h g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x, h x * dilate a⁻¹ g x) = a * ∫ x, dilate a h x * g x := by
  let F := fun x : ℝ ↦ dilate a h x * g x
  have hF := Measure.integral_comp_inv_mul_left F a
  simp only [F,dilate,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,abs_of_pos ha,smul_eq_mul] at hF
  exact hF

private lemma dilate_energy_pair (h g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    energy h (dilate a⁻¹ g) = energy (dilate a h) g := by
  rw [energy_eq_quotients,energy_eq_quotients]
  congr 1
  let F := fun z ↦ differenceQuotient (dilate a h) z * differenceQuotient g z
  have hF := integral_dilate_two F (inv_pos.mpr ha).le
  have heq (z : ℝ × ℝ) : F (a⁻¹ • z) =
      a^2 * (differenceQuotient h z * differenceQuotient (dilate a⁻¹ g) z) := by
    dsimp [F]
    rw [quotient_dilate h ha.ne',smul_smul,mul_inv_cancel₀ ha.ne',one_smul,
      quotient_dilate g (inv_ne_zero ha.ne')]
    field_simp [ha.ne']
  simp_rw [heq,integral_const_mul] at hF
  rw [inv_pow, inv_inv] at hF
  exact (mul_left_cancel₀ (pow_ne_zero 2 ha.ne') hF)

private noncomputable def approximationScale (n : ℕ) : ℝ := 1 - ((n:ℝ)+2)⁻¹

private lemma approximationScale_bound (n : ℕ) : 1/2 ≤ approximationScale n := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hp : 0 < (n:ℝ)+2 := by positivity
  have hi : ((n:ℝ)+2)⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  norm_num at hi
  dsimp [approximationScale]
  linarith

private lemma approximationScale_pos (n : ℕ) : 0 < approximationScale n :=
  (by norm_num : (0:ℝ)<1/2).trans_le (approximationScale_bound n)

private lemma approximationScale_lt (n : ℕ) : approximationScale n < 1 := by
  have h : 0 < ((n:ℝ)+2)⁻¹ := by positivity
  dsimp [approximationScale]
  linarith

private lemma approximationScale_tendsto : Tendsto approximationScale atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ ↦ 1-((n:ℝ)+2)⁻¹) atTop (𝓝 1)
  simpa using
    (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp h)

private lemma dilate_values_tendsto {h : ℝ → ℝ} (hc : Continuous h) (x : ℝ) :
    Tendsto (fun n ↦ dilate (approximationScale n) h x) atTop (𝓝 (h x)) := by
  have hx : Tendsto (fun n ↦ approximationScale n*x) atTop (𝓝 x) := by
    simpa only [one_mul] using approximationScale_tendsto.mul_const x
  exact hc.continuousAt.tendsto.comp hx

private lemma dilate_l2_pair_tendsto {h g : ℝ → ℝ}
    (hpt : ∀ᵐ x ∂volume, Tendsto (fun n ↦ dilate (approximationScale n) h x) atTop (𝓝 (h x)))
    (hh : MemLp h 2 volume) (hg : MemLp g 2 volume) :
    Tendsto (fun n ↦ ∫ x, dilate (approximationScale n) h x*g x) atTop (𝓝 (∫ x, h x*g x)) := by
  let C := ∫ x, h x^2
  have hC : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (h x)
  apply tendsto_l2_pairing (C := 2*C)
    (fun n ↦ l2_dilate hh (approximationScale_pos n).ne') hh hg
    hpt (by positivity)
  · exact Eventually.of_forall fun n ↦ by
      change (∫ x, dilate (approximationScale n) h x^2) ≤ 2*C
      rw [dilate_square h (approximationScale_pos n)]
      have hn : (approximationScale n)⁻¹ ≤ 2 := by
        simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/2) (approximationScale_bound n)
      exact mul_le_mul_of_nonneg_right hn hC
  · change C ≤ 2*C
    linarith

private lemma dilate_energy_tendsto {h g : ℝ → ℝ} (hc : Continuous h)
    (hh : IsFormDomain h) (hg : IsFormDomain g) :
    Tendsto (fun n ↦ energy h (dilate (approximationScale n)⁻¹ g)) atTop (𝓝 (energy h g)) := by
  simp_rw [fun n ↦ dilate_energy_pair h g (approximationScale_pos n)]
  simp_rw [energy_eq_quotients]
  apply Tendsto.div_const
  let C := ∫ z, differenceQuotient h z^2 ∂vol2
  have hC : 0 ≤ C := integral_nonneg fun z ↦ sq_nonneg _
  have hval (z : ℝ × ℝ) : Tendsto (fun n ↦ differenceQuotient (dilate (approximationScale n) h) z)
      atTop (𝓝 (differenceQuotient h z)) := by
    unfold differenceQuotient
    exact ((dilate_values_tendsto hc z.1).sub (dilate_values_tendsto hc z.2)).div_const _
  exact tendsto_l2_pairing
    (fun n ↦ l2_quotient_dilate hh (approximationScale_pos n).ne')
    (differenceQuotient_memLp hh) (differenceQuotient_memLp hg) (Eventually.of_forall hval) hC
    (Eventually.of_forall fun n ↦ (dilate_quotient_square h (approximationScale_pos n)).le) le_rfl

private lemma integral_form_full {h g : ℝ → ℝ} (hg : IsFormDomain g) :
    (∫ x in interval, h x*g x) = ∫ x, h x*g x := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hg.2.1] with x hx hn
  rw [hx hn,mul_zero]

/-- Bridge from a bounded or L² principal value to the exact form pairing.
The equality is first tested away from the endpoints and then extended by dilation. -/
theorem energy_eq_local_operator {h r : ℝ → ℝ} (hc : Continuous h)
    (hs : ContDiffOn ℝ 2 h interval) (hf : IsFormDomain h)
    (hR : MemLp r 2 volume) (hRc : ContinuousOn r interval)
    (hzero : ∀ x ∉ interval, r x = 0)
    (hpv : ∀ x ∈ interval, principalValue h x = r x) :
    ∀ g, IsFormDomain g → energy h g = ∫ x in interval, r x*g x := by
  intro g hg
  let G := fun n ↦ dilate (approximationScale n)⁻¹ g
  have hG (n : ℕ) : IsFormDomain (G n) :=
    dilate_test_form hg (approximationScale_pos n) (approximationScale_lt n)
  have hI (n : ℕ) : energy h (G n) = ∫ x, r x*G n x := by
    have hs' := dilate_ae_support hg (approximationScale_pos n)
    have h₀ := approximationScale_lt n
    rw [form_pairing_on_compact hc hs hf (hG n) (neg_lt_neg h₀) h₀ hs']
    apply integral_congr_ae
    filter_upwards [(hG n).2.1] with x hx
    by_cases hx' : x ∈ interval
    · rw [hpv x hx', mul_comm]
    · simp [hx hx']
  have hpt : ∀ᵐ x ∂volume, Tendsto (fun n ↦ dilate (approximationScale n) r x) atTop (𝓝 (r x)) := by
    filter_upwards [(volume : Measure ℝ).ae_ne (-1), (volume : Measure ℝ).ae_ne 1] with x hneg hpos
    have hx : Tendsto (fun n ↦ approximationScale n*x) atTop (𝓝 x) := by
      simpa only [one_mul] using approximationScale_tendsto.mul_const x
    by_cases hxi : x ∈ interval
    · exact (hRc x hxi).continuousAt (isOpen_Ioo.mem_nhds hxi) |>.tendsto.comp hx
    have hxo : x ∈ (Icc (-1:ℝ) 1)ᶜ := by
      intro hx'
      refine hxi ⟨?_, ?_⟩
      · exact lt_of_le_of_ne hx'.1 (Ne.symm hneg)
      · exact lt_of_le_of_ne hx'.2 hpos
    have hv := hx.eventually (isClosed_Icc.isOpen_compl.mem_nhds hxo)
    rw [hzero x hxi]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv] with n hn
    exact (hzero _ (fun hall => hn (Ioo_subset_Icc_self hall))).symm
  have htl : Tendsto (fun n ↦ energy h (G n)) atTop (𝓝 (energy h g)) :=
    dilate_energy_tendsto hc hf hg
  have ht := dilate_l2_pair_tendsto hpt hR hg.1
  have htr : Tendsto (fun n ↦ ∫ x, r x*G n x) atTop (𝓝 (∫ x, r x*g x)) := by
    simpa only [G, dilate_pair r g (approximationScale_pos _), one_mul] using
      approximationScale_tendsto.mul ht
  rw [integral_form_full hg]
  exact tendsto_nhds_unique (htl.congr hI) htr

/-- The positive-radius principal value equals the full symmetric integral. -/
theorem principalValue_eq_full {h : ℝ → ℝ} {x : ℝ}
    (hi : Integrable (fun t : ℝ => (2*h x-h (x+t)-h (x-t))/t^2)) :
    principalValue h x = (2*Real.pi)⁻¹ * (∫ t : ℝ, (2*h x-h (x+t)-h (x-t))/t^2) := by
  change Integrable (symmetricKernel h x) at hi
  have he (t : ℝ) : symmetricKernel h x (-t) = symmetricKernel h x t := by
    rw [symmetricKernel, symmetricKernel, neg_sq]
    congr 1
    rw [show x+ -t = x-t by ring, show x- -t = x+t by ring]
    ring
  have hn := integral_comp_neg_Ioi (0 : ℝ) (symmetricKernel h x)
  simp_rw [he, neg_zero] at hn
  change principalValue h x = (2*Real.pi)⁻¹ * (∫ t, symmetricKernel h x t)
  rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi, ← hn, principalValue]
  ring

end HalfLaplaceProof
namespace OMA.MO433746IntervalSpectrum

open Filter MeasureTheory Set Topology
open OMA.S_mo_433746
open scoped ENNReal NNReal Real

theorem intervalResidual_zero_off (j : ℕ) {x : ℝ} (hx : x ∉ interval) :
    intervalResidual j x = 0 := by rw [intervalResidual, if_neg hx]

private theorem intervalResidual_measurable (j : ℕ) : Measurable (intervalResidual j) := by
  let f := intervalQuasimode j
  have hc := intervalQuasimode_continuous j
  have hm : Measurable (fun z : ℝ × ℝ => symmetricKernel f z.1 z.2) := by
    unfold symmetricKernel f
    fun_prop
  unfold intervalResidual
  exact Measurable.ite measurableSet_Ioo
    (((hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _).sub
      (hc.measurable.const_mul _)) measurable_const

private theorem intervalResidual_memLp (j : ℕ) {B : ℝ} (hB : ∀ x, |intervalResidual j x| ≤ B) :
    MemLp (intervalResidual j) 2 volume := by
  have hi : IsFiniteMeasure ((volume : Measure ℝ).restrict interval) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have h : MemLp (intervalResidual j) 2 (volume.restrict interval) :=
    MemLp.of_bound (intervalResidual_measurable j).aestronglyMeasurable B (Eventually.of_forall hB)
  have he : interval.indicator (intervalResidual j) = intervalResidual j := by
    ext x
    by_cases hx : x ∈ interval
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, intervalResidual_zero_off j hx]
  rw [← he]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo).mpr h

private theorem intervalResidual_squared_bound (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hBb : ∀ x, |intervalResidual j x| ≤ B) :
    (∫ x, (intervalResidual j x)^2) ≤ 2*B^2 := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := interval)
    (Eventually.of_forall (fun x hx => by rw [intervalResidual_zero_off j hx, zero_pow (by decide : 2 ≠ 0)]))]
  have hin := (intervalResidual_memLp j hBb).integrable_sq.integrableOn (s := interval)
  have hm := setIntegral_mono_on hin (integrableOn_const (C := B^2) measure_Ioo_lt_top.ne)
    measurableSet_Ioo (fun x _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBb x) 2)
  rwa [integral_const, measureReal_restrict_apply_univ, interval, Real.volume_real_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1),
    smul_eq_mul, show (1:ℝ)-(-1)=2 by norm_num] at hm

/-- The (L^2) residual is the error in the original weak form, not merely
a pointwise identity for compactly supported smooth tests. -/
theorem intervalResidual_weak (j : ℕ)
    (hi : ∀ x ∈ interval, Integrable (symmetricKernel (intervalQuasimode j) x))
    (hR : MemLp (intervalResidual j) 2 volume) :
    ∀ g, IsFormDomain g → energy (intervalQuasimode j) g -
      modeCenter j*pairing (intervalQuasimode j) g = pairing (intervalResidual j) g := by
  let f := intervalQuasimode j
  let μ := modeCenter j
  let ρ := intervalResidual j
  let r := fun x => ρ x+μ*f x
  have hc : Continuous f := intervalQuasimode_continuous j
  have hs : ContDiffOn ℝ 2 f interval := intervalQuasimode_contDiffOn j
  have hf : IsFormDomain f := intervalQuasimode_form j
  have hr : MemLp r 2 volume := hR.add (hf.1.const_smul μ)
  have hzero (x : ℝ) (hx : x ∉ interval) : r x = 0 := by
    dsimp [r,ρ,f]
    rw [intervalResidual_zero_off j hx,intervalQuasimode_zero_off j hx,mul_zero,zero_add]
  have hpv (x : ℝ) (hx : x ∈ interval) : HalfLaplaceProof.principalValue f x = r x := by
    rw [HalfLaplaceProof.principalValue_eq_full (show Integrable (symmetricKernel f x) from hi x hx)]
    dsimp [r,ρ,μ]
    rw [intervalResidual, if_pos hx]
    change _ = _ - modeCenter j*f x+modeCenter j*f x
    rw [sub_add_cancel]
    rfl
  have hrc : ContinuousOn r interval :=
    (HalfLaplaceProof.principalValue_continuousOn hc hs hf).congr (fun x hx => (hpv x hx).symm)
  intro g hg
  rw [HalfLaplaceProof.energy_eq_local_operator hc hs hf hr hrc hzero hpv g hg]
  have hI : IntegrableOn (fun x => ρ x*g x) interval := (hR.integrable_mul hg.1).integrableOn
  have hI' : IntegrableOn (fun x => μ*(f x*g x)) interval :=
    ((hf.1.integrable_mul hg.1).const_mul μ).integrableOn
  have he : (∫ x in interval, r x*g x) = (∫ x in interval, ρ x*g x)+(μ*∫ x in interval, f x*g x) := by
    calc
      _ = ∫ x in interval, ρ x*g x+μ*(f x*g x) := by congr 1; ext x; unfold r; ring
      _ = _ := by rw [integral_add hI hI',integral_const_mul]
  rw [he]
  change pairing ρ g+μ*pairing f g-μ*pairing f g = pairing ρ g
  ring

/-- An asymptotic sequence of weak interval quasimodes, with the normalization
and quantitative error required by the spectral assembly. -/
theorem intervalQuasimodes : ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ,
    ∀ j ≥ N, ∃ f ρ : ℝ → ℝ, IsFormDomain f ∧ MemLp ρ 2 volume ∧
      0 < pairing f f ∧
      (∀ g, IsFormDomain g → energy f g - modeCenter j*pairing f g = pairing ρ g) ∧
      (∫ x, (ρ x)^2) < (A/((j:ℝ)+1))^2*pairing f f := by
  obtain ⟨B,hB,hb⟩ := intervalResidual_uniform
  obtain ⟨N,hN⟩ := intervalQuasimode_mass_lower
  let c := 3*Real.pi/8
  let K := B/c
  have hc : 0 < c := by dsimp [c]; positivity [Real.pi_pos]
  have hK : 0 ≤ K := div_nonneg hB hc.le
  obtain ⟨N',hN'⟩ := exists_nat_gt c⁻¹
  refine ⟨4*K+1,by positivity, max N N',?_⟩
  intro j hj
  let μ := modeCenter j
  let n := (j:ℝ)+1
  let f := intervalQuasimode j
  let ρ := intervalResidual j
  have hμ : 0 < μ := modeCenter_pos j
  have hn : 0 < n := by dsimp [n]; positivity
  have hcomp : c*n ≤ μ := modeCenter_linear_lower j
  have hsmall : 1 ≤ μ := by
    have H := lt_of_lt_of_le hN' (show (N':ℝ) ≤ (j:ℝ) by exact_mod_cast (le_max_right N N').trans hj)
    have H' : c⁻¹ < n := by dsimp [n]; linarith
    have h := mul_lt_mul_of_pos_left H' hc
    rw [mul_inv_cancel₀ hc.ne'] at h
    exact h.le.trans hcomp
  have hm : 1/4 ≤ pairing f f := hN j ((le_max_left N N').trans hj)
  have hρ (x : ℝ) : |ρ x| ≤ B/μ := (hb j hsmall x).2
  have hLp := intervalResidual_memLp j hρ
  refine ⟨f,ρ,intervalQuasimode_form j,hLp,(by norm_num : (0:ℝ)<1/4).trans_le hm,
    intervalResidual_weak j (fun x hx => (hb j hsmall x).1 hx) hLp,?_⟩
  have hC : B/μ ≤ K/n := (div_le_div_of_nonneg_left hB (mul_pos hc hn) hcomp).trans_eq (by
    dsimp [K]
    rw [div_div])
  have hs : (∫ x, (ρ x)^2) ≤ 2*(K/n)^2 := (intervalResidual_squared_bound j
    (div_nonneg hB hμ.le) hρ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg hB hμ.le) hC 2) (by norm_num))
  refine hs.trans_lt ?_
  have hgt : 2*K^2 < (4*K+1)^2*(1/4) := by nlinarith only [sq_nonneg K,hK]
  have hgt' : 2*(K/n)^2 < ((4*K+1)/n)^2*(1/4) := by
    simpa only [div_pow,mul_div_assoc,div_mul_eq_mul_div] using
      div_lt_div_of_pos_right hgt (sq_pos_of_pos hn)
  exact hgt'.trans_le (mul_le_mul_of_nonneg_left hm (sq_nonneg _))

end OMA.MO433746IntervalSpectrum

open OMA.MO433746IntervalSpectrum in
theorem OMA.solution : OMA.R_mo_433746_R1_H2_R1.H2 := by
  intro e u hmono hpos hweak hcont horth hcomplete
  have hm : OrderedModes e u := ⟨hmono,hpos,hweak,hcont,horth,hcomplete⟩
  obtain ⟨A,hA,N,hN⟩ := intervalQuasimodes
  simpa only [modeCenter,bandEdge,Nat.cast_succ] using
    spectrum_of_comparison_and_weak_residuals hm (indexed_neumann_lower hm)
      (parityTests_of_form_comparisons hm) A hA N hN
