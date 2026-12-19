import OMAStatements.S_mo_261561

open MeasureTheory Set OMA.S_mo_261561

private noncomputable def cutoff (c δ : ℝ) : ℝ → ℝ :=
  (Ioo 0 c).indicator (fun _ => δ)

private lemma integrable_cutoff (c δ : ℝ) :
    IntegrableOn (cutoff c δ) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (fun _ : ℝ => δ) (Ioo 0 c) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  exact (hi.integrable_indicator measurableSet_Ioo).integrableOn

private lemma integral_cutoff {c δ : ℝ} (hc : 0 ≤ c) :
    (∫ t in Ioi (0 : ℝ), cutoff c δ t) = c * δ := by
  unfold cutoff
  rw [setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (fun _ hx => hx.1), setIntegral_const,
    Real.volume_real_Ioo_of_le hc]
  simp

private lemma ray_inclusion {L : Type*} [Order.Frame L]
    (μ : ProbabilityValuation L)
    (random : ∀ U V, μ.mass U = μ.mass (U ⊓ V) → U ≤ V)
    (f g : LowerRealMap L) (hf : IsProbabilityDensity μ f)
    (hg : IsProbabilityDensity μ g)
    (h : ∀ U, densityMass μ f U = densityMass μ g U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : f.ray b ≤ g.ray a := by
  let U := f.ray b
  let V := g.ray a
  let D := U ⊓ V
  let δ := μ.mass U - μ.mass D
  have hδ : 0 ≤ δ := sub_nonneg.mpr (μ.monotone_mass inf_le_left)
  let pf : ℝ → ℝ := fun t => profile μ f U t - profile μ f D t
  let pg : ℝ → ℝ := fun t => profile μ g U t - profile μ g D t
  have hnonneg (k : LowerRealMap L) (t : ℝ) :
      profile μ k D t ≤ profile μ k U t :=
    μ.monotone_mass (inf_le_inf_right _ inf_le_left)
  have hlower (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : cutoff b δ t ≤ pf t := by
    by_cases htb : t < b
    · rw [cutoff, indicator_of_mem (show t ∈ Ioo 0 b from ⟨ht, htb⟩)]
      have hU : U ≤ f.ray t := f.antitone_ray htb.le
      have hD : D ≤ f.ray t := inf_le_left.trans hU
      change δ ≤ μ.mass (U ⊓ f.ray t) - μ.mass (D ⊓ f.ray t)
      rw [inf_eq_left.mpr hU, inf_eq_left.mpr hD]
    · rw [cutoff, indicator_of_notMem (show t ∉ Ioo 0 b from fun hs => htb hs.2)]
      exact sub_nonneg.mpr (hnonneg f t)
  have hupper (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : pg t ≤ cutoff a δ t := by
    by_cases hta : t < a
    · rw [cutoff, indicator_of_mem (show t ∈ Ioo 0 a from ⟨ht, hta⟩)]
      have hV : V ≤ g.ray t := g.antitone_ray hta.le
      have hD : D ≤ g.ray t := inf_le_right.trans hV
      change μ.mass (U ⊓ g.ray t) - μ.mass (D ⊓ g.ray t) ≤ δ
      rw [inf_eq_left.mpr hD]
      exact sub_le_sub_right (μ.monotone_mass inf_le_left) _
    · rw [cutoff, indicator_of_notMem (show t ∉ Ioo 0 a from fun hs => hta hs.2)]
      have hV : g.ray t ≤ V := g.antitone_ray (le_of_not_gt hta)
      have hi : U ⊓ g.ray t = D ⊓ g.ray t := by
        dsimp [D]
        rw [inf_assoc, inf_eq_right.mpr hV]
      change μ.mass (U ⊓ g.ray t) - μ.mass (D ⊓ g.ray t) ≤ 0
      rw [hi, sub_self]
  have hfi : IntegrableOn pf (Ioi (0 : ℝ)) := (hf.1 U).sub (hf.1 D)
  have hgi : IntegrableOn pg (Ioi (0 : ℝ)) := (hg.1 U).sub (hg.1 D)
  have he : (∫ t in Ioi (0 : ℝ), pf t) = ∫ t in Ioi (0 : ℝ), pg t := by
    change (∫ t in Ioi (0 : ℝ), profile μ f U t - profile μ f D t) =
      ∫ t in Ioi (0 : ℝ), profile μ g U t - profile μ g D t
    rw [integral_sub (hf.1 U) (hf.1 D), integral_sub (hg.1 U) (hg.1 D)]
    change densityMass μ f U - densityMass μ f D =
      densityMass μ g U - densityMass μ g D
    rw [h U, h D]
  have h₁ := setIntegral_mono_on (integrable_cutoff b δ) hfi measurableSet_Ioi hlower
  have h₂ := setIntegral_mono_on hgi (integrable_cutoff a δ) measurableSet_Ioi hupper
  rw [integral_cutoff (ha.trans hab.le), he] at h₁
  rw [integral_cutoff ha] at h₂
  have hzero : δ = 0 := by
    by_contra hn
    exact (not_lt_of_ge (h₁.trans h₂)) (mul_lt_mul_of_pos_right hab (lt_of_le_of_ne hδ (Ne.symm hn)))
  exact random U V (sub_eq_zero.mp hzero)

theorem OMA.solution : type_of% @OMA.S_mo_261561.main := by
  intro L _ μ random f g hf hg h
  have h_le (s t : LowerRealMap L) (hs : IsProbabilityDensity μ s)
      (ht : IsProbabilityDensity μ t) (hst : ∀ U, densityMass μ s U = densityMass μ t U)
      (a : ℝ) : s.ray a ≤ t.ray a := by
    by_cases ha : a < 0
    · rw [s.negative_ray a ha, t.negative_ray a ha]
    · rw [s.rounded a]
      exact iSup_le fun b => ray_inclusion μ random s t hs ht hst (le_of_not_gt ha) b.property
  have hr : f.ray = g.ray := funext fun a => le_antisymm (h_le f g hf hg h a)
    (h_le g f hg hf (fun U => (h U).symm) a)
  cases f
  cases g
  cases hr
  rfl
