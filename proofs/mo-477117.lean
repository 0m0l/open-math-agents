import OMAStatements.S_mo_477117

namespace OMA.Disproof477117

open MeasureTheory OMA.S_mo_477117

/-- Liouville numbers above `2`: an uncountable null set far from `[0, 1]`. -/
def L2 : Set ℝ := {x | Liouville x} ∩ Set.Ioi 2

/-- The counterexample: two isolated points `0, 1` together with `L2`. -/
def S0 : Set ℝ := {0, 1} ∪ L2

theorem L2_not_countable : ¬ L2.Countable := by
  intro hc
  have hd : Dense ({x : ℝ | Liouville x} ∩ L2ᶜ) :=
    Dense.inter_of_Gδ IsGδ.setOfPred_liouville hc.isGδ_compl dense_liouville (hc.dense_compl ℝ)
  obtain ⟨x, hx, hxU⟩ := hd.exists_mem_open (isOpen_Ioi (a := (2 : ℝ))) ⟨3, by norm_num⟩
  exact hx.2 ⟨hx.1, hxU⟩

theorem S0_null : volume S0 = 0 := by
  apply measure_union_null
  · exact (Set.toFinite _).measure_zero _
  · exact measure_mono_null Set.inter_subset_left volume_setOfPred_liouville

theorem S0_not_countable : ¬ S0.Countable := fun h =>
  L2_not_countable (h.mono Set.subset_union_right)

theorem no_rep (a b : ℝ) (D : Set ℝ) (hD1 : Set.Ioo a b ⊆ D) (hD2 : D ⊆ Set.Icc a b)
    (f : ℝ → ℝ) (hmono : MonotoneOn f D) (hdense : D ⊆ closure (discontSet f D))
    (himg : f '' D = S0) : False := by
  have h0 : (0 : ℝ) ∈ f '' D := by rw [himg]; simp [S0]
  have h1 : (1 : ℝ) ∈ f '' D := by rw [himg]; simp [S0]
  obtain ⟨t0, ht0D, ht0⟩ := h0
  obtain ⟨t1, ht1D, ht1⟩ := h1
  have hlt : t0 < t1 := by
    by_contra hle
    have := hmono ht1D ht0D (not_lt.1 hle)
    rw [ht0, ht1] at this
    norm_num at this
  have hsub : Set.Ioo t0 t1 ⊆ D := fun t ht =>
    hD1 ⟨lt_of_le_of_lt (hD2 ht0D).1 ht.1, lt_of_lt_of_le ht.2 (hD2 ht1D).2⟩
  have hval : ∀ t ∈ D, t0 ≤ t → t ≤ t1 → f t = 0 ∨ f t = 1 := by
    intro t htD h1t h2t
    have hft : f t ∈ S0 := himg ▸ ⟨t, htD, rfl⟩
    have l0 : 0 ≤ f t := ht0 ▸ hmono ht0D htD h1t
    have l1 : f t ≤ 1 := ht1 ▸ hmono htD ht1D h2t
    rcases hft with h | h
    · simpa using h
    · have : 2 < f t := h.2
      linarith
  have hcD : (t0 + t1) / 2 ∈ D := hsub ⟨by linarith, by linarith⟩
  obtain ⟨u, v, huv, hIsub, y, hconst⟩ :
      ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ D ∧ ∃ y : ℝ, ∀ t ∈ Set.Ioo u v, f t = y := by
    rcases hval _ hcD (by linarith) (by linarith) with hc | hc
    · refine ⟨t0, (t0 + t1) / 2, by linarith,
        fun t ht => hsub ⟨ht.1, by linarith [ht.2]⟩, 0, fun t ht => ?_⟩
      have htD : t ∈ D := hsub ⟨ht.1, by linarith [ht.2]⟩
      have e1 := hmono htD hcD ht.2.le
      have e2 := hmono ht0D htD ht.1.le
      linarith
    · refine ⟨(t0 + t1) / 2, t1, by linarith,
        fun t ht => hsub ⟨by linarith [ht.1], ht.2⟩, 1, fun t ht => ?_⟩
      have htD : t ∈ D := hsub ⟨by linarith [ht.1], ht.2⟩
      have e1 := hmono hcD htD ht.1.le
      have e2 := hmono htD ht1D ht.2.le
      linarith
  have hx : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hcl := hdense (hIsub hx)
  obtain ⟨z, hzI, hzdisc⟩ := mem_closure_iff.1 hcl (Set.Ioo u v) isOpen_Ioo hx
  have hz2 : ¬ ContinuousWithinAt f D z := hzdisc.2
  apply hz2
  apply ContinuousAt.continuousWithinAt
  have hev : (fun _ => y) =ᶠ[nhds z] f := by
    filter_upwards [isOpen_Ioo.mem_nhds hzI] with t ht using (hconst t ht).symm
  exact continuousAt_const.congr hev

end OMA.Disproof477117

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477117.main) := by
  intro h
  obtain ⟨a, b, -, D, hD1, hD2, f, hmono, -, hdense, -, himg⟩ :=
    h OMA.Disproof477117.S0 OMA.Disproof477117.S0_null OMA.Disproof477117.S0_not_countable
  exact OMA.Disproof477117.no_rep a b D hD1 hD2 f hmono hdense himg
