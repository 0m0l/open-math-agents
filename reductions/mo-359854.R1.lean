import OMAStatements.S_mo_359854
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_359854_R1

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- The forward approximate-identity theorem in measure for integrable inputs.
It will be used for compactly truncated inputs. -/
def H1 : Prop :=
  ∀ K u : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable u → Integrable u →
    TendstoInMeasure volume
      (fun (n : ℕ) (x : ℝ) => ∫ t, ((n : ℝ) + 1) *
        K (((n : ℝ) + 1) * (x - t)) * u t) atTop u

/-- For a locally integrable input with convergent full convolutions, the signed tail
outside the larger interval disappears in measure on the smaller interval. -/
def H2 : Prop :=
  ∀ K f g : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable f →
    (∀ r : ℕ, IntegrableOn f (Icc (-(r : ℝ)) (r : ℝ))) →
    (∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l * (x - t)) * f t)) →
    MemLp g 2 volume →
    Tendsto (fun l : ℝ => ∫⁻ x,
      ENNReal.ofReal (((∫ t, l * K (l * (x - t)) * f t) - g x) ^ 2)) atTop (𝓝 0) →
    ∀ r : ℕ, TendstoInMeasure (volume.restrict (Icc (-(r : ℝ)) (r : ℝ)))
      (fun (n : ℕ) (x : ℝ) => ∫ t in (Icc (-((r : ℝ) + 1)) ((r : ℝ) + 1))ᶜ,
        ((n : ℝ) + 1) * K (((n : ℝ) + 1) * (x - t)) * f t) atTop (fun _ => 0)

/-- Local integrability from absolute existence of all translates at just one scale. -/
def H3 : Prop :=
  ∀ K f : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K → Measurable f →
    (∀ x, Integrable (fun t => K (x - t) * f t)) →
    ∀ r : ℕ, IntegrableOn f (Icc (-(r : ℝ)) (r : ℝ))

theorem inMeasure_mono_measure {μ ν : Measure ℝ} (hμν : μ ≤ ν)
    {v : ℕ → ℝ → ℝ} {w : ℝ → ℝ} (h : TendstoInMeasure ν v atTop w) :
    TendstoInMeasure μ v atTop w := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => bot_le) (fun _ => hμν _)

private theorem inMeasure_add {μ : Measure ℝ} {u v : ℕ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hu : TendstoInMeasure μ u atTop a) (hv : TendstoInMeasure μ v atTop b) :
    TendstoInMeasure μ (fun n x => u n x + v n x) atTop (fun x => a x + b x) := by
  rw [tendstoInMeasure_iff_norm] at hu hv ⊢
  intro ε hε
  have hab := (hu (ε / 2) (by positivity)).add (hv (ε / 2) (by positivity))
  rw [zero_add] at hab
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_contra hn
  have h₁ : ‖u n x - a x‖ < ε / 2 := lt_of_not_ge (fun hh => hn (Or.inl hh))
  have h₂ : ‖v n x - b x‖ < ε / 2 := lt_of_not_ge (fun hh => hn (Or.inr hh))
  have he : u n x + v n x - (a x + b x) = (u n x - a x) + (v n x - b x) := by ring
  change ε ≤ ‖u n x + v n x - (a x + b x)‖ at hx
  rw [he] at hx
  linarith [norm_add_le (u n x - a x) (v n x - b x)]

private theorem square_to_inMeasure {v : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) volume) (hw : AEStronglyMeasurable w volume)
    (h : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((v n x - w x) ^ 2)) atTop (𝓝 0)) :
    TendstoInMeasure volume v atTop w := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hv hw
  have hEq (n : ℕ) : eLpNorm (v n - w) 2 volume =
      (∫⁻ x, ENNReal.ofReal ((v n x - w x) ^ 2)) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    norm_num only [ENNReal.toReal_ofNat]
    congr 2
    ext x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    change ‖v n x - w x‖ₑ ^ (2 : ℕ) = ENNReal.ofReal ((v n x - w x) ^ 2)
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  simp_rw [hEq]
  have hc := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp h
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hc

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_359854.main := by
  intro h₁ h₂ h₃ K f g hK hpos hKi hKmass hf hconv hg hlim
  have hloc : ∀ r : ℕ, IntegrableOn f (Icc (-(r : ℝ)) (r : ℝ)) :=
    h₃ K f hK hpos hKi hf (fun x => by simpa using hconv 1 one_pos x)
  let v : ℕ → ℝ → ℝ := fun n x => ∫ t, ((n : ℝ) + 1) *
    K (((n : ℝ) + 1) * (x - t)) * f t
  have hvm (n : ℕ) : AEStronglyMeasurable (v n) volume := by
    have hm : Measurable (fun p : ℝ × ℝ => ((n : ℝ) + 1) *
        K (((n : ℝ) + 1) * (p.1 - p.2)) * f p.2) :=
      (measurable_const.mul (hK.comp (measurable_const.mul
        (measurable_fst.sub measurable_snd)))).mul (hf.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hvlim : TendstoInMeasure volume v atTop g := by
    apply square_to_inMeasure hvm hg.aestronglyMeasurable
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact hlim.comp hn
  let s : ℕ → Set ℝ := fun r => Icc (-(r : ℝ)) (r : ℝ)
  have hcover : (⋃ r, s r) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  rw [← Measure.restrict_univ (μ := volume), ← hcover, ae_eq_restrict_iUnion_iff]
  intro r
  have hs : MeasurableSet (s (r + 1)) := measurableSet_Icc
  have hsub : s r ⊆ s (r + 1) := by
    change Icc (-(r : ℝ)) (r : ℝ) ⊆ Icc (-((↑(r + 1) : ℝ))) (↑(r + 1) : ℝ)
    apply Icc_subset_Icc <;> push_cast <;> linarith
  let u := (s (r + 1)).indicator f
  have hu : Integrable u := integrable_indicator_iff hs |>.mpr (hloc (r + 1))
  have hu_eq : u =ᵐ[volume.restrict (s r)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (s r) from measurableSet_Icc)]
      with x hx
    exact indicator_of_mem (hsub hx) _
  have htr := inMeasure_mono_measure (μ := volume.restrict (s r))
    Measure.restrict_le_self (h₁ K u hK hpos hKi hKmass (hf.indicator hs) hu)
  have htail := h₂ K f g hK hpos hKi hKmass hf hloc hconv hg hlim r
  have htail' : TendstoInMeasure (volume.restrict (s r))
      (fun (n : ℕ) (x : ℝ) => ∫ t in (s (r + 1))ᶜ,
        ((n : ℝ) + 1) * K (((n : ℝ) + 1) * (x - t)) * f t) atTop (fun _ => 0) := by
    simpa [s, Nat.cast_add, Nat.cast_one] using htail
  have hsum := inMeasure_add htr htail'
  have hvf : TendstoInMeasure (volume.restrict (s r)) v atTop f := by
    apply hsum.congr _ _
    · intro n
      refine Eventually.of_forall fun x => ?_
      have he : (fun t => ((n : ℝ) + 1) * K (((n : ℝ) + 1) * (x - t)) * u t) =
          (s (r + 1)).indicator
            (fun t => ((n : ℝ) + 1) * K (((n : ℝ) + 1) * (x - t)) * f t) := by
        funext t
        by_cases ht : t ∈ s (r + 1) <;> simp [u, ht]
      dsimp only [v]
      rw [he, integral_indicator hs]
      exact integral_add_compl hs (hconv _ (by positivity) x)
    · simpa using hu_eq
  exact tendstoInMeasure_ae_unique hvf (inMeasure_mono_measure Measure.restrict_le_self hvlim)

end OMA.R_mo_359854_R1
