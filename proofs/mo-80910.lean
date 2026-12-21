-- Credit: @zhibuzhibu
import OMAStatements.S_mo_80910

namespace OMA.Work

open Set OMA.S_mo_80910

private theorem slit_domain : Domain Complex.slitPlane := by
  refine ⟨Complex.isOpen_slitPlane, ?_, ⟨1, Complex.one_mem_slitPlane⟩⟩
  exact
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected

private theorem null_empty : NullProjections (∅ : Set ℂ) := by
  simp [NullProjections]

private theorem endpoint_distance :
    dist (-3 + Complex.I : ℂ) (-3 - Complex.I) = 2 := by
  have hsub :
      (-3 + Complex.I : ℂ) - (-3 - Complex.I) =
        (2 : ℂ) * Complex.I := by
    ring
  rw [Complex.dist_eq, hsub, norm_mul]
  norm_num

private theorem no_short_path :
    ¬ ShortPath Complex.slitPlane (∅ : Set ℂ)
      (-3 + Complex.I) (-3 - Complex.I) 1 := by
  rintro ⟨p, hp, hp0, hp1, hpD, hpLen⟩
  have him :
      ContinuousOn (fun t => (p t).im) (Icc (0 : ℝ) 1) :=
    Complex.continuous_im.comp_continuousOn hp
  have hzero : (0 : ℝ) ∈ Icc ((p 1).im) ((p 0).im) := by
    norm_num [hp0, hp1]
  obtain ⟨t, ht, ht0⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) him hzero
  have hpos : 0 < (p t).re := by
    rcases Complex.mem_slitPlane_iff.mp (hpD t ht).1 with hr | hi
    · exact hr
    · exact False.elim (hi ht0)
  have hedge :
      edist (p t) (p 0) ≤ ENNReal.ofReal (3 : ℝ) := by
    calc
      edist (p t) (p 0) ≤ eVariationOn p (Icc (0 : ℝ) 1) :=
        eVariationOn.edist_le p ht (by norm_num)
      _ ≤ ENNReal.ofReal (3 : ℝ) := by
        have hsum : (2 : ℝ) + 1 = 3 := by norm_num
        simpa only [endpoint_distance, hsum] using hpLen
  have hsmall : dist (p t) (p 0) ≤ (3 : ℝ) := by
    apply
      (ENNReal.ofReal_le_ofReal_iff
        (by norm_num : (0 : ℝ) ≤ 3)).mp
    simpa only [edist_dist] using hedge
  have hnorm : ‖p t - (-3 + Complex.I)‖ ≤ (3 : ℝ) := by
    simpa only [hp0, dist_eq_norm] using hsmall
  have hreal :
      (p t).re + 3 ≤ ‖p t - (-3 + Complex.I)‖ := by
    simpa using Complex.re_le_norm (p t - (-3 + Complex.I))
  linarith only [hpos, hnorm, hreal]

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro h
  exact OMA.Work.no_short_path
    (h Complex.slitPlane ∅ OMA.Work.slit_domain
      (Set.empty_subset _) OMA.Work.null_empty
      (-3 + Complex.I) (-3 - Complex.I)
      (by norm_num [Complex.mem_slitPlane_iff])
      (by norm_num [Complex.mem_slitPlane_iff])
      1 (by norm_num))
