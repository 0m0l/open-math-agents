import OMAStatements.S_arxiv_2403_14976

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2403_14976_R1

open OMA.S_arxiv_2403_14976 (fareyTriangle bcz μ IsMixing IsRigid)
open MeasureTheory Filter Topology Set
open scoped symmDiff ENNReal

/-- No rigidity sequence has consecutive entries at arbitrarily late indices. -/
def H1 : Prop :=
  ∀ n : ℕ → ℕ, StrictMono n →
    (∀ K : ℕ, ∃ k ≥ K, n (k + 1) = n k + 1) →
    ¬ (∀ A : Set (ℝ × ℝ), MeasurableSet A →
      Tendsto (fun k => μ ((bcz^[n k] ⁻¹' A) ∆ A)) atTop (𝓝 0))

/-- The remaining rigidity case: all sufficiently late gaps are at least two. -/
def H2 : Prop :=
  ∀ n : ℕ → ℕ, StrictMono n →
    (∃ K : ℕ, ∀ k ≥ K, n k + 2 ≤ n (k + 1)) →
    ¬ (∀ A : Set (ℝ × ℝ), MeasurableSet A →
      Tendsto (fun k => μ ((bcz^[n k] ⁻¹' A) ∆ A)) atTop (𝓝 0))

/-- The mixing input, restricted to disjoint test sets. -/
def H3 : Prop :=
  ∀ A B : Set (ℝ × ℝ), MeasurableSet A → MeasurableSet B → Disjoint A B →
    Tendsto (fun j : ℕ => μ (bcz^[j] ⁻¹' A ∩ B)) atTop (𝓝 (μ A * μ B))

section Proofs

private theorem measurable_bcz : Measurable bcz := by
  unfold bcz
  fun_prop

private theorem rectangle_subset :
    Ioc (5/8 : ℝ) (3/4) ×ˢ Ioc (7/8 : ℝ) 1 ⊆ fareyTriangle := by
  intro p hp
  rcases hp with ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
  exact ⟨by linarith, by linarith, by linarith, hb', by linarith⟩

private theorem rectangle_volume_ne_zero :
    volume (Ioc (5/8 : ℝ) (3/4) ×ˢ Ioc (7/8 : ℝ) 1) ≠ 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  exact mul_ne_zero (by norm_num [ENNReal.ofReal_eq_zero])
    (by norm_num [ENNReal.ofReal_eq_zero])

private theorem triangle_volume_ne_zero : volume fareyTriangle ≠ 0 :=
  ne_of_gt ((pos_iff_ne_zero.mpr rectangle_volume_ne_zero).trans_le
    (measure_mono rectangle_subset))

private theorem triangle_volume_ne_top : volume fareyTriangle ≠ ∞ := by
  have hs : fareyTriangle ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  refine ne_of_lt ((measure_mono hs).trans_lt ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem μ_univ : μ univ = 1 := by
  rw [μ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.inv_mul_cancel triangle_volume_ne_zero triangle_volume_ne_top

private theorem μ_ne_top (A : Set (ℝ × ℝ)) : μ A ≠ ∞ := by
  have h := measure_mono (subset_univ A) (μ := μ)
  rw [μ_univ] at h
  exact ne_of_lt (h.trans_lt ENNReal.one_lt_top)

/-- A late unit gap compares two approximations to the very same preimage.
This argument uses measurability, but does not need measure preservation. -/
private theorem zero_of_unit_gaps {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {T : X → X} (hT : Measurable T) {n : ℕ → ℕ}
    (hg : ∀ K : ℕ, ∃ k ≥ K, n (k + 1) = n k + 1)
    (hr : ∀ A : Set X, MeasurableSet A →
      Tendsto (fun k => ν ((T^[n k] ⁻¹' A) ∆ A)) atTop (𝓝 0))
    (A : Set X) (hA : MeasurableSet A) : ν ((T ⁻¹' A) ∆ A) = 0 := by
  let C := T ⁻¹' A
  have hC : MeasurableSet C := hT hA
  have hsum : Tendsto
      (fun k => ν ((T^[n k] ⁻¹' C) ∆ C) + ν ((T^[n (k + 1)] ⁻¹' A) ∆ A))
      atTop (𝓝 0) := by
    simpa using (hr C hC).add ((hr A hA).comp (tendsto_add_atTop_nat 1))
  have hf : ∃ᶠ k in atTop, ν (C ∆ A) ≤
      ν ((T^[n k] ⁻¹' C) ∆ C) + ν ((T^[n (k + 1)] ⁻¹' A) ∆ A) := by
    apply frequently_atTop.mpr
    intro K
    obtain ⟨k, hk, he⟩ := hg K
    refine ⟨k, hk, ?_⟩
    have heq : T^[n (k + 1)] ⁻¹' A = T^[n k] ⁻¹' C := by
      rw [he, Function.iterate_succ', preimage_comp]
    rw [heq, symmDiff_comm (T^[n k] ⁻¹' C) C]
    exact measure_symmDiff_le _ _ _
  exact le_antisymm (ge_of_tendsto_of_frequently hsum hf) bot_le

/-- BCZ fails the identity test already for a vertical strip. -/
theorem unit_gap_obstruction : H1 := by
  intro n _ hg hr
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc (5/8 : ℝ) (3/4)
  let R : Set (ℝ × ℝ) := Ioc (5/8 : ℝ) (3/4) ×ˢ Ioc (7/8 : ℝ) 1
  have hA : MeasurableSet A := measurable_fst measurableSet_Ioc
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hs : R ⊆ (bcz ⁻¹' A) ∆ A := by
    intro p hp
    refine mem_symmDiff.mpr (Or.inr ⟨hp.1, ?_⟩)
    intro hb
    have hb' : p.2 ≤ (3/4 : ℝ) := hb.2
    have hp' : (7/8 : ℝ) < p.2 := hp.2.1
    linarith
  have hm : μ R ≠ 0 := by
    rw [μ, Measure.smul_apply, Measure.restrict_apply hR,
      inter_eq_left.mpr rectangle_subset]
    exact mul_ne_zero (by simpa using triangle_volume_ne_top) rectangle_volume_ne_zero
  have hzero := zero_of_unit_gaps measurable_bcz hg hr A hA
  exact hm (nonpos_iff_eq_zero.mp ((measure_mono hs).trans_eq hzero))

private theorem measure_inter_union {A B C : Set (ℝ × ℝ)}
    (hBC : Disjoint B C) (hA : MeasurableSet A) (hC : MeasurableSet C) :
    μ (A ∩ (B ∪ C)) = μ (A ∩ B) + μ (A ∩ C) := by
  rw [inter_union_distrib_left, measure_union _ (hA.inter hC)]
  exact hBC.mono inter_subset_right inter_subset_right

private theorem disjoint_mixing_suffices (h : H3) : IsMixing bcz μ := by
  have hd (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) :
      Tendsto (fun j : ℕ => μ (bcz^[j] ⁻¹' D ∩ D)) atTop (𝓝 (μ D * μ D)) := by
    have hn (j : ℕ) : μ D = μ (bcz^[j] ⁻¹' D ∩ D) + μ (bcz^[j] ⁻¹' Dᶜ ∩ D) := by
      have he : (bcz^[j] ⁻¹' D) ∪ (bcz^[j] ⁻¹' Dᶜ) = univ := by simp
      have hf : Disjoint (bcz^[j] ⁻¹' D) (bcz^[j] ⁻¹' Dᶜ) := by
        rw [preimage_compl]
        exact disjoint_compl_right
      simpa only [← inter_comm D (bcz^[j] ⁻¹' D),
        ← inter_comm D (bcz^[j] ⁻¹' Dᶜ), he, inter_univ] using
        (measure_inter_union (A := D) hf hD ((measurable_bcz.iterate j) hD.compl))
    have hf : μ D = μ D * μ D + μ Dᶜ * μ D := by
      rw [← add_mul, measure_add_measure_compl hD, μ_univ, one_mul]
    have ht := ENNReal.Tendsto.sub
      (tendsto_const_nhds (x := μ D) (f := (atTop : Filter ℕ)))
      (h Dᶜ D hD.compl hD disjoint_compl_left) (Or.inl (μ_ne_top D))
    convert ht using 1
    · funext j
      rw [hn j, ENNReal.add_sub_cancel_right (μ_ne_top _)]
    · congr 1
      symm
      calc
        μ D - μ Dᶜ * μ D = (μ D * μ D + μ Dᶜ * μ D) - μ Dᶜ * μ D :=
          congrArg (fun x => x - μ Dᶜ * μ D) hf
        _ = μ D * μ D :=
          ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top (μ_ne_top _) (μ_ne_top _))
  intro A B hA hB
  let D := A ∩ B
  let E := A \ B
  let F := B \ A
  have hD : MeasurableSet D := hA.inter hB
  have hE : MeasurableSet E := hA.diff hB
  have hF : MeasurableSet F := hB.diff hA
  have hEB : Disjoint E B := disjoint_left.mpr (fun _ hx => hx.2)
  have hDF : Disjoint D F := disjoint_left.mpr (fun _ hx hy => hy.2 hx.1)
  have hDE : Disjoint D E := disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hAeq : D ∪ E = A := by dsimp [D, E]; tauto_set
  have hBeq : D ∪ F = B := by dsimp [D, F]; tauto_set
  have hDB : Tendsto (fun j : ℕ => μ (bcz^[j] ⁻¹' D ∩ B)) atTop (𝓝 (μ D * μ B)) := by
    convert (hd D hD).add (h D F hD hF hDF) using 1
    · funext j
      rw [← measure_inter_union hDF ((measurable_bcz.iterate j) hD) hF, hBeq]
    · rw [← mul_add, ← measure_union hDF hF, hBeq]
  convert hDB.add (h E B hE hB hEB) using 1
  · funext j
    have hh : Disjoint (bcz^[j] ⁻¹' D) (bcz^[j] ⁻¹' E) :=
      disjoint_left.mpr (fun _ hx hy => (disjoint_left.mp hDE) hx hy)
    have hu : (bcz^[j] ⁻¹' D) ∪ (bcz^[j] ⁻¹' E) = bcz^[j] ⁻¹' A := by
      rw [← preimage_union, hAeq]
    simpa only [hu, inter_comm B] using
      (measure_inter_union (A := B) hh hB ((measurable_bcz.iterate j) hE))
  · rw [← add_mul, ← measure_union hDE hE, hAeq]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2403_14976.main := by
  intro h1 h2 h3
  refine ⟨disjoint_mixing_suffices h3, ?_⟩
  rintro ⟨n, hn, hr⟩
  by_cases hg : ∀ K : ℕ, ∃ k ≥ K, n (k + 1) = n k + 1
  · exact h1 n hn hg hr
  · push Not at hg
    obtain ⟨K, hK⟩ := hg
    apply h2 n hn ⟨K, ?_⟩ hr
    intro k hk
    have hlt : n k < n (k + 1) := hn (Nat.lt_succ_self k)
    have hne := hK k hk
    omega

end Proofs

end OMA.R_arxiv_2403_14976_R1
