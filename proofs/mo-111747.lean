import OMAStatements.S_mo_111747

open OMA.S_mo_111747
open MeasureTheory
open scoped SchwartzMap FourierTransform Pointwise Topology

lemma mo111747_finite_inter (K : Set ℝ) (hK : IsCompact K) :
    (K ∩ Set.range (Int.cast : ℤ → ℝ)).Finite := by
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  rw [← Set.image_preimage_eq_inter_range]
  apply Set.Finite.image
  refine (Set.finite_Icc (⌊a⌋ : ℤ) ⌈b⌉).subset ?_
  intro z hz
  change (z : ℝ) ∈ K at hz
  change ⌊a⌋ ≤ z ∧ z ≤ ⌈b⌉
  constructor
  · exact_mod_cast (Int.floor_le a).trans (ha hz)
  · exact_mod_cast (hb hz).trans (Int.le_ceil b)

lemma mo111747_closed : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hfin := mo111747_finite_inter (Set.Icc (x - 1) (x + 1)) isCompact_Icc
  have hI : Set.Ioo (x - 1) (x + 1) ∈ 𝓝 x :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hc : (Set.Icc (x - 1) (x + 1) ∩ Set.range (Int.cast : ℤ → ℝ))ᶜ ∈ 𝓝 x :=
    hfin.isClosed.isOpen_compl.mem_nhds (fun h => hx h.2)
  refine Filter.mem_of_superset (Filter.inter_mem hI hc) ?_
  intro y hy hb
  exact hy.2 ⟨⟨hy.1.1.le, hy.1.2.le⟩, hb⟩

lemma mo111747_extend (F : ℤ → ℝ) :
    ∃ L : ℝ → ℝ, PiecewiseSmooth L ∧ HasCountableFourierSupport L ∧
      ∀ z : ℤ, L (z : ℝ) = F z := by
  classical
  let B : Set ℝ := Set.range (Int.cast : ℤ → ℝ)
  let L : ℝ → ℝ := fun x =>
    if h : x ∈ B then F (Classical.choose h) else 0
  have hz : ∀ x ∉ B, L x = 0 := by
    intro x hx
    exact dif_neg hx
  have hae : L =ᵐ[volume] (fun _ => 0) := by
    have hB : ∀ᵐ x ∂volume, x ∉ B := by
      rw [ae_iff]
      simpa using (Set.countable_range (Int.cast : ℤ → ℝ)).measure_zero volume
    exact hB.mono hz
  refine ⟨L, ⟨B, mo111747_closed, mo111747_finite_inter, contDiffOn_const.congr hz⟩,
    ?_, ?_⟩
  · refine ⟨locallyIntegrable_zero.congr hae.symm, 0, ∅, isClosed_empty,
      Set.countable_empty, ?_, ?_⟩
    · intro φ _
      have hφ : (fun x => (L x : ℂ) * φ x) =ᵐ[volume] (fun _ => 0) := by
        filter_upwards [hae] with x hx
        simp [hx]
      simp [integral_congr_ae hφ]
    · intro φ _ _
      simp [FourierTransform.fourier_zero]
  · intro z
    have h : (z : ℝ) ∈ B := ⟨z, rfl⟩
    have heq : Classical.choose h = z := Int.cast_injective (Classical.choose_spec h)
    simp only [L, dif_pos h, heq]

theorem OMA.solution : type_of% @OMA.S_mo_111747.main := by
  intro d vertices
  let P := convexHull ℝ (vertices : Set (Fin d → ℝ))
  let F : ℤ → ℝ := fun z =>
    if 0 < z then (latticeCount ((z : ℝ) • P) : ℝ)
    else (latticeCount (interior ((-(z : ℝ)) • P)) : ℝ)
  obtain ⟨L, hs, hf, hL⟩ := mo111747_extend F
  refine ⟨L, hs, hf, ?_⟩
  intro n hn
  have hp : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hm : ¬ (0 : ℤ) < -(n : ℤ) := by omega
  constructor
  · have h := hL (n : ℤ)
    dsimp only [F] at h
    rw [if_pos hp] at h
    simpa [P] using h
  · have h := hL (-(n : ℤ))
    dsimp only [F] at h
    rw [if_neg hm] at h
    simpa [P] using h
