import OMAReductions.R_arxiv_2002_06221_R2
import Mathlib


open MeasureTheory Metric Filter
open scoped ENNReal Topology

private noncomputable def portion {d : ℕ} (a b : Fin d → ℝ) (ψ : ℕ+ → ℝ)
    (u v : ℝ) (N : ℕ) : ℝ :=
  (volume (Set.Ioo u v ∩ {t : ℝ | ∃ q : ℕ+, N ≤ (q : ℕ) ∧
    ∃ p : Fin d → ℤ, ∀ i, |((q : ℕ) : ℝ) * (a i * t + b i) - (p i : ℝ)| < ψ q})).toReal / (v-u)

private theorem fill (S : Set ℝ) (hs : MeasurableSet S) (h : ℝ) (hp : 0 < h)
    (bound : ∀ u v : ℝ, u < v → h ≤ volume.real (Set.Ioo u v ∩ S) / (v-u)) :
    ∀ᵐ t : ℝ, t ∈ S := by
  by_contra bad
  have hn : volume.restrict Sᶜ ≠ 0 := by
    rw [Ne,Measure.restrict_eq_zero]
    exact fun h => bad (ae_iff.mpr h)
  let : NeZero (volume.restrict Sᶜ) := ⟨hn⟩
  obtain ⟨x,hx⟩ := (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    volume Sᶜ 1).exists
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have lim := hx (fun _ : ℝ => x) id (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] 0) from tendsto_id)
    (pos.mono fun r hr => mem_closedBall_self (by simpa using hr.le))
  have top := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp lim
  rw [ENNReal.toReal_one] at top
  obtain ⟨r,hr,high⟩ := (pos.and (top.eventually (lt_mem_nhds
    (show 1-h < 1 by linarith)))).exists
  change 1-h < (volume (Sᶜ ∩ closedBall x r) / volume (closedBall x r)).toReal at high
  rw [ENNReal.toReal_div,← measureReal_def,← measureReal_def,Real.closedBall_eq_Icc,
    Real.volume_real_Icc,max_eq_left (by linarith)] at high
  let A := Sᶜ ∩ Set.Icc (x-r) (x+r)
  let B := Set.Ioo (x-r) (x+r) ∩ S
  have sub : A ∪ B ⊆ Set.Icc (x-r) (x+r) :=
    Set.union_subset Set.inter_subset_right (Set.inter_subset_left.trans Set.Ioo_subset_Icc_self)
  have both := measureReal_mono (μ := volume) sub measure_Icc_lt_top.ne
  have dis : Disjoint A B := Set.disjoint_left.mpr fun _ a b => a.1 b.2
  rw [measureReal_union dis (measurableSet_Ioo.inter hs)
    (measure_ne_top_of_subset Set.inter_subset_right measure_Icc_lt_top.ne)
    (measure_ne_top_of_subset Set.inter_subset_left measure_Ioo_lt_top.ne),
    Real.volume_real_Icc,max_eq_left (by linarith)] at both
  have hpos : 0 < x+r-(x-r) := by linarith
  have low := (le_div_iff₀ hpos).mp (bound (x-r) (x+r) (by linarith))
  have hhigh := (lt_div_iff₀ hpos).mp high
  dsimp only [A,B] at both
  linarith

private def hits {d : ℕ} (ψ : ℕ+ → ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ q : ℕ+, N ≤ (q : ℕ) ∧ ∃ p : Fin d → ℤ, ∀ i, |((q : ℕ) : ℝ) * x i - (p i : ℝ)| < ψ q

private theorem hitsOpen {d : ℕ} (ψ : ℕ+ → ℝ) (N : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | hits ψ N x} := by
  simp only [hits,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine isOpen_iUnion fun q => IsOpen.inter ?_ (isOpen_iUnion fun p => ?_)
  · by_cases h : N ≤ (q : ℕ) <;> simp [h]
  · exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

private theorem sliceHits {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (pos : 0 < Module.finrank ℝ L.direction) (ψ : ℕ+ → ℝ)
    (line : ∀ a b : Fin d → ℝ, a ≠ 0 → ∃ h : ℝ, 0 < h ∧
      ∀ u v : ℝ, u < v → ∀ N, h ≤ portion a b ψ u v N)
    (y : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    ∀ᵐ z : L.direction ∂Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ),
      hits ψ N ((z : EuclideanSpace ℝ (Fin d)) + y) := by
  let μ : Measure L.direction := Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
  let : Nontrivial L.direction := Module.finrank_pos_iff.mp pos
  obtain ⟨v,hv⟩ := exists_ne (0 : L.direction)
  let a := fun i => (v : EuclideanSpace ℝ (Fin d)) i
  have ha : a ≠ 0 := by
    intro eq
    exact hv (Subtype.ext (PiLp.ext fun i => congrFun eq i))
  let p := fun (z : L.direction) (t : ℝ) => hits ψ N ((↑(z + t • v) : EuclideanSpace ℝ (Fin d)) + y)
  have lines : ∀ᵐ z ∂μ, ∀ᵐ t : ℝ, p z t := by
    apply ae_of_all
    intro z
    obtain ⟨h,hp,hh⟩ := line a (fun i => (z : EuclideanSpace ℝ (Fin d)) i + y i) ha
    apply fill {t | p z t} ((hitsOpen ψ N).measurableSet.preimage
      (show Measurable (fun t : ℝ => (↑(z + t • v) : EuclideanSpace ℝ (Fin d)) + y)
        by fun_prop)) h hp
    intro u w hw
    have low := hh u w hw N
    unfold portion at low
    refine le_trans low (le_of_eq ?_)
    rw [measureReal_def]
    congr 4
    ext t
    simp only [Set.mem_ofPred_eq,p,hits,a,Submodule.coe_add,Submodule.coe_smul_of_tower,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    simp only [mul_comm t,add_left_comm,add_comm]
  have meas : MeasurableSet {zt : L.direction × ℝ | p zt.1 zt.2} :=
    (hitsOpen ψ N).measurableSet.preimage
      (show Measurable (fun zt : L.direction × ℝ =>
        (↑(zt.1 + zt.2 • v) : EuclideanSpace ℝ (Fin d)) + y) by fun_prop)
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm (p := p) meas).mp lines).exists
  rw [ae_iff] at ht ⊢
  exact (measure_preimage_add_right μ (t • v)
    {z : L.direction | ¬ hits ψ N ((z : EuclideanSpace ℝ (Fin d)) + y)}).symm.trans ht

theorem OMA.solution : OMA.R_arxiv_2002_06221_R2.H3 := by
  intro d L pos ψ line
  by_cases empty : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · obtain ⟨y,hy⟩ := empty
    let f := fun z : L.direction => (z : EuclideanSpace ℝ (Fin d)) + y
    have iso : Isometry f := by
      intro z w
      exact edist_add_right _ _ _
    have all : ∀ᵐ z : L.direction ∂Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ),
        ∀ N, hits ψ N (f z) := ae_all_iff.mpr (sliceHits L pos ψ line y)
    rw [ae_iff] at all
    rw [← iso.hausdorffMeasure_image (.inl (by positivity))] at all
    refine measure_mono_null ?_ all
    intro x hx
    let z : L.direction := ⟨x - y,AffineSubspace.vsub_mem_direction hx.1 hy⟩
    have hz : f z = x := sub_add_cancel x y
    refine ⟨z,?_,hz⟩
    change ¬ ∀ N, hits ψ N (f z)
    intro good
    have fin := Set.not_infinite.mp hx.2
    obtain ⟨q,hq⟩ := fin.bddAbove
    obtain ⟨r,hr,p,hp⟩ := good ((q : ℕ)+1)
    rw [hz] at hp
    have le : (r : ℕ) ≤ (q : ℕ) := hq (show r ∈ _ from ⟨p,hp⟩)
    omega
  · apply measure_mono_null _ (measure_empty (μ := Measure.hausdorffMeasure
      (Module.finrank ℝ L.direction : ℝ)))
    intro x hx
    exact (empty ⟨x,hx.1⟩).elim
