import OMAStatements.S_uniqueness_porous_medium_flow_fractional_pressure

open MeasureTheory Set Cardinal
open OMA.S_uniqueness_porous_medium_flow_fractional_pressure

namespace OMAPf

def sec (N : Set (E 2 × ℝ)) (t : ℝ) : Set (E 2) := (fun x : E 2 => (x, t)) ⁻¹' N

lemma cont_le {G : Set ℝ} (hG : MeasurableSet G) (h : volume G ≠ 0) : 𝔠 ≤ #G := by
  have := hG.standardBorel
  by_cases hc : Countable G
  · exact absurd ((Set.countable_coe_iff.mp hc).measure_zero volume) h
  · have hX : #(ℕ → Bool) = 𝔠 := by simp [Cardinal.two_power_aleph0]
    rw [Cardinal.mk_congr (PolishSpace.measurableEquivNatBoolOfNotCountable hc).toEquiv, hX]

lemma card_meas : #{N : Set (E 2 × ℝ) | MeasurableSet N} ≤ 𝔠 := by
  obtain ⟨b, hb, he⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := E 2 × ℝ)
  have hbound := MeasurableSpace.cardinal_measurableSet_le_continuum
    ((Cardinal.le_aleph0_iff_set_countable.mpr hb).trans Cardinal.aleph0_le_continuum)
  rw [he]
  exact hbound

lemma good_times (N : Set (E 2 × ℝ)) (hN : MeasurableSet N) (h0 : volume N = 0) :
    𝔠 ≤ #{t : ℝ // t ∈ Ioo (0:ℝ) 1 ∧ (volume : Measure (E 2)) (sec N t) = 0} := by
  have hf : Measurable (fun t : ℝ => (volume : Measure (E 2)) (sec N t)) :=
    measurable_measure_prodMk_right hN
  have hint : ∫⁻ t, (volume : Measure (E 2)) (sec N t) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hN] at h0
    exact h0
  have hae := (lintegral_eq_zero_iff hf).mp hint
  have hbad : volume {t : ℝ | ¬ ((volume : Measure (E 2)) (sec N t) = 0)} = 0 := ae_iff.mp hae
  let G : Set ℝ := {t | t ∈ Ioo (0:ℝ) 1 ∧ (volume : Measure (E 2)) (sec N t) = 0}
  have hG : MeasurableSet G := measurableSet_Ioo.inter (hf (measurableSet_singleton 0))
  have hGv : volume G ≠ 0 := by
    intro hG0
    have h1 : volume (Ioo (0:ℝ) 1) = 0 := by
      apply measure_mono_null _ (measure_union_null hG0 hbad)
      intro t ht
      by_cases h : (volume : Measure (E 2)) (sec N t) = 0
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    simp at h1
  exact cont_le hG hGv

lemma bad_set : ∃ S : Set (E 2 × ℝ), S ⊆ Set.univ ×ˢ Ioo (0:ℝ) 1 ∧
    (∀ t, (sec S t).Subsingleton) ∧ volume S ≠ 0 := by
  classical
  let ι := {N : Set (E 2 × ℝ) // MeasurableSet N ∧ volume N = 0}
  have hι : #ι ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective
      (f := fun N : ι => (⟨N.1, N.2.1⟩ : {N : Set (E 2 × ℝ) | MeasurableSet N}))
      (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))).trans card_meas
  let I := (#ι).ord.ToType
  have hc : #I = #ι := by simp [I, Cardinal.mk_toType]
  let e : I ≃ ι := (Cardinal.eq.mp hc).some
  have hI : ∀ i : I, #(Iio i) < 𝔠 := fun i =>
    (Cardinal.mk_Iio_lt i (by simp [I, Cardinal.mk_toType])).trans_le (hc.le.trans hι)
  have hex : ∀ (i : I) (g : ∀ j : I, j < i → ℝ), ∃ τ : ℝ, τ ∈ Ioo (0:ℝ) 1 ∧
      (volume : Measure (E 2)) (sec (e i).1 τ) = 0 ∧ ∀ j (h : j < i), g j h ≠ τ := by
    intro i g
    by_contra hne
    push Not at hne
    have hs : {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ (volume : Measure (E 2)) (sec (e i).1 t) = 0} ⊆
        range (fun j : Iio i => g j.1 j.2) := by
      rintro τ ⟨h1, h2⟩
      obtain ⟨j, hj, hjτ⟩ := hne τ h1 h2
      exact ⟨⟨j, hj⟩, hjτ⟩
    have hle : 𝔠 ≤ #(Iio i) :=
      ((good_times (e i).1 (e i).2.1 (e i).2.2).trans (Cardinal.mk_le_mk_of_subset hs)).trans
        Cardinal.mk_range_le
    exact absurd (hI i) (not_lt.mpr hle)
  let tt : I → ℝ := wellFounded_lt.fix (fun i g => (hex i g).choose)
  have hspec : ∀ i, tt i ∈ Ioo (0:ℝ) 1 ∧ (volume : Measure (E 2)) (sec (e i).1 (tt i)) = 0 ∧
      ∀ j, j < i → tt j ≠ tt i := by
    intro i
    have hs := (hex i (fun j _ => tt j)).choose_spec
    have hti : tt i = (hex i (fun j _ => tt j)).choose := WellFounded.fix_eq _ _ _
    rw [← hti] at hs
    exact hs
  have hinj : Function.Injective tt := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab ((hspec b).2.2 a h)
    · exact h
    · exact absurd hab.symm ((hspec a).2.2 b h)
  have hx : ∀ i, ∃ x : E 2, x ∉ sec (e i).1 (tt i) := by
    intro i
    by_contra hne
    push Not at hne
    have hu : sec (e i).1 (tt i) = Set.univ := eq_univ_of_forall hne
    have h2 := (hspec i).2.1
    rw [hu] at h2
    exact (isOpen_univ.measure_ne_zero volume univ_nonempty) h2
  choose x hx using hx
  refine ⟨range (fun i => (x i, tt i)), ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Set.mk_mem_prod (mem_univ _) (hspec i).1
  · intro t a ha b hb
    simp only [sec, mem_preimage, mem_range, Prod.mk.injEq] at ha hb
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have hij : i = j := hinj (hi.2.trans hj.2.symm)
    subst hij
    exact hi.1.symm.trans hj.1
  · intro hS
    obtain ⟨N, hSN, hNm, hN0⟩ := exists_measurable_superset_of_null hS
    have hei : e (e.symm ⟨N, hNm, hN0⟩) = ⟨N, hNm, hN0⟩ := e.apply_symm_apply _
    apply hx (e.symm ⟨N, hNm, hN0⟩)
    rw [hei]
    exact hSN (mem_range_self _)

noncomputable def vf (S : Set (E 2 × ℝ)) (x : E 2) (t : ℝ) : ℝ :=
  S.indicator (fun _ => (1:ℝ)) (x, t)

lemma vf_ae (S : Set (E 2 × ℝ)) (hS : ∀ t, (sec S t).Subsingleton) (t : ℝ) :
    ∀ᵐ x ∂(volume : Measure (E 2)), vf S x t = 0 := by
  have h0 : (volume : Measure (E 2)) (sec S t) = 0 := (hS t).measure_zero volume
  rw [ae_iff]
  apply measure_mono_null _ h0
  intro x hx
  by_contra hxs
  have hxs' : (x, t) ∉ S := hxs
  exact absurd (Set.indicator_of_notMem hxs' (fun _ => (1:ℝ))) hx

lemma vf_ae' (S : Set (E 2 × ℝ)) (hS : ∀ t, (sec S t).Subsingleton) (t : ℝ) :
    (fun x => vf S x t) =ᵐ[(volume : Measure (E 2))] 0 :=
  vf_ae S hS t

lemma vf_mul (S : Set (E 2 × ℝ)) (hS : ∀ t, (sec S t).Subsingleton) (t : ℝ)
    (g : E 2 → ℝ) : ∫ x, vf S x t * g x = 0 :=
  integral_eq_zero_of_ae ((vf_ae S hS t).mono (fun x hx => by simp [hx]))

lemma pressure_vf (S : Set (E 2 × ℝ)) (hS : ∀ t, (sec S t).Subsingleton) (s : ℝ)
    (x : E 2) (t : ℝ) : pressure 2 s (vf S) x t = 0 := by
  simp only [pressure, vf_mul S hS, mul_zero]

end OMAPf

open OMAPf

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_uniqueness_porous_medium_flow_fractional_pressure.main) := by
  intro H
  obtain ⟨S, hSsub, hSsec, hS0⟩ := bad_set
  have hu : IsBoundedWeakSolution 2 (1/2) 1 (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) := by
    refine ⟨fun _ _ => le_rfl, ⟨0, fun _ _ => le_rfl⟩, ⟨0, fun t _ => ⟨by simp, by simp⟩⟩,
      Filter.Eventually.of_forall (fun t _ φ i _ _ => by simp [pressure]), fun i => by simp,
      fun φ _ => by simp⟩
  have hv : IsBoundedWeakSolution 2 (1/2) 1 (fun _ => 0) (vf S) (fun _ _ _ => 0) := by
    refine ⟨fun x t => ?_, ⟨1, fun x t => ?_⟩, ⟨0, fun t _ => ⟨?_, ?_⟩⟩,
      Filter.Eventually.of_forall (fun t _ φ i _ _ => ?_), fun i => by simp,
      fun φ _ => ?_⟩
    · show 0 ≤ S.indicator (fun _ => (1:ℝ)) (x, t)
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · show S.indicator (fun _ => (1:ℝ)) (x, t) ≤ 1
      by_cases h : (x, t) ∈ S
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    · exact (integrable_zero (E 2) ℝ volume).congr (vf_ae' S hSsec t).symm
    · exact (integral_eq_zero_of_ae (vf_ae' S hSsec t)).le
    · simp [pressure_vf S hSsec]
    · simp [vf_mul S hSsec]
  have h := H 2 (1/2) 1 (by norm_num) ⟨by norm_num, by norm_num⟩ one_pos (fun _ => 0)
    (fun _ => le_rfl) ⟨0, fun _ => le_rfl⟩ HasCompactSupport.zero (fun _ _ => 0) (vf S)
    (fun _ _ _ => 0) (fun _ _ _ => 0) hu hv
  rw [ae_iff] at h
  apply hS0
  apply measure_mono_null _ h
  intro z hz
  have h1 : vf S z.1 z.2 = 1 := by
    simp only [vf, Prod.mk.eta]
    exact Set.indicator_of_mem hz _
  show ¬ (z.2 ∈ Ioo (0:ℝ) 1 → (0:ℝ) = vf S z.1 z.2)
  rw [h1]
  intro hh
  exact absurd (hh (Set.mem_prod.mp (hSsub hz)).2) (by norm_num)
