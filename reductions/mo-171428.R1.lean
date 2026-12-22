import OMAStatements.S_mo_171428
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
The transfinite construction adapts Satz 3 of P. Erdős and B. Volkmann,
"Additive Gruppen mit vorgegebener Hausdorffscher Dimension", J. reine angew.
Math. 221 (1966), 203–208. We use Borel sets of dimension below one and keep
track of the cardinality of each earlier span. The construction also applies
inside an additive subgroup, with any uncountable cardinal as the bound.
-/

namespace OMA.R_mo_171428_R1

open Set MeasureTheory Cardinal
open scoped Cardinal ENNReal NNReal Pointwise

private theorem measurable_hull {s : Set ℝ} (hs : dimH s < 1) :
    ∃ B : Set ℝ, MeasurableSet B ∧ dimH B < 1 ∧ s ⊆ B := by
  obtain ⟨t, ht, ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
  let μ : Measure ℝ := Measure.hausdorffMeasure (t : ℝ)
  have hz : μ s = 0 := hausdorffMeasure_of_dimH_lt ht
  refine ⟨toMeasurable μ s, measurableSet_toMeasurable _ _, ?_, subset_toMeasurable _ _⟩
  apply lt_of_le_of_lt _ ht'
  apply dimH_le_of_hausdorffMeasure_ne_top
  change μ (toMeasurable μ s) ≠ ⊤
  rw [measure_toMeasurable, hz]
  exact ENNReal.zero_ne_top

private theorem borel_codes :
    ∃ B : (𝔠 : Cardinal.{0}).ord.ToType → Set ℝ, (∀ i, dimH (B i) < 1) ∧
      ∀ s : Set ℝ, dimH s < 1 → ∃ i, s ⊆ B i := by
  classical
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  let D := {s : Set ℝ | MeasurableSet s ∧ dimH s < 1}
  let _ : Nonempty D := ⟨⟨∅, MeasurableSet.empty, by simp⟩⟩
  have hcard : #D ≤ 𝔠 := by
    have hD : D ⊆ {s : Set ℝ | MeasurableSet s} := fun _ hs => hs.1
    refine (mk_le_mk_of_subset hD).trans ?_
    obtain ⟨b, hb, he⟩ := (inferInstance : MeasurableSpace.CountablyGenerated ℝ).isCountablyGenerated
    change #{s : Set ℝ | @MeasurableSet ℝ _ s} ≤ 𝔠
    rw [he]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum (hb.le_aleph0.trans aleph0_le_continuum)
  obtain ⟨e⟩ := (Cardinal.le_def D I).mp (hcard.trans_eq (mk_ord_toType _).symm)
  let B (i : I) : D := Function.invFun e i
  refine ⟨fun i => (B i).1, fun i => (B i).2.2, ?_⟩
  intro s hs
  obtain ⟨t, htm, htd, hst⟩ := measurable_hull hs
  let d : D := ⟨t, htm, htd⟩
  have hd : B (e d) = d := Function.leftInverse_invFun e.injective d
  exact ⟨e d, by simpa only [hd] using hst⟩

section Construction

variable {κ : Cardinal.{0}} {I : Type} [LinearOrder I]
variable (hκ : ℵ₀ < κ) (hinit : ∀ i : I, #(Iio i) < κ)
variable (V : AddSubgroup ℝ)
variable (hcover : ∀ (τ : Type) (_ : #τ < κ) (C : τ → Set ℝ),
  (∀ a, dimH (C a) < 1) → ∃ x ∈ V, ∀ a, x ∉ C a)

include hκ hinit in
private theorem field_card {i : I} (y : Iio i → ℝ) :
    #(Subfield.closure (range y)) < κ := by
  refine (Subfield.cardinalMk_closure_le_max _).trans_lt (max_lt ?_ hκ)
  exact mk_range_le.trans_lt (hinit i)

include hκ hinit hcover in
private theorem choose_next (B : I → Set ℝ) (hB : ∀ i, dimH (B i) < 1)
    (i : I) (y : Iio i → ℝ) :
    ∃ x ∈ V, ∀ j ≤ i, ∀ u ∈ Subfield.closure (range y),
      ∀ n : ℤ, n ≠ 0 → u + n • x ∉ B j := by
  classical
  let K := Subfield.closure (range y)
  let J := Iic i × K × {n : ℤ // n ≠ 0}
  have hi : #(Iic i) < κ := by
    rw [← Iio_insert, mk_insert self_notMem_Iio]
    exact add_one_lt_of_lt hκ.le (hinit i)
  have hJ : #J < κ := by
    change #((Iic i) × K × {n : ℤ // n ≠ 0}) < κ
    simp only [mk_prod, lift_id]
    exact mul_lt_of_lt hκ.le hi (mul_lt_of_lt hκ.le (field_card hκ hinit y)
      (mk_le_aleph0.trans_lt hκ))
  let F (z : J) (x : ℝ) : ℝ := z.2.1.1 + (z.2.2.1 : ℝ) * x
  obtain ⟨x, hxV, hx⟩ := hcover J hJ (fun z => F z ⁻¹' B z.1.1) (by
    intro z
    have hn : (z.2.2.1 : ℝ) ≠ 0 := by exact_mod_cast z.2.2.2
    have ha := (isometry_add_left (z.2.1.1 : ℝ)).antilipschitz.comp
      (antilipschitzWith_mul_left hn)
    exact (ha.dimH_preimage_le _).trans_lt (hB _))
  refine ⟨x, hxV, fun j hj u hu n hn => ?_⟩
  simpa [F, zsmul_eq_mul] using hx (⟨j, hj⟩, ⟨u, hu⟩, ⟨n, hn⟩)

include hκ hinit hcover in
private theorem generators [WellFoundedLT I] (B : I → Set ℝ) (hB : ∀ i, dimH (B i) < 1) :
    ∃ x : I → ℝ, ∀ i, x i ∈ V ∧ ∀ j ≤ i,
      ∀ u ∈ Subfield.closure (range (fun k : Iio i => x k)),
      ∀ n : ℤ, n ≠ 0 → u + n • x i ∉ B j := by
  classical
  let step (i : I) (v : ∀ k, k < i → ℝ) : ℝ :=
    (choose_next hκ hinit V hcover B hB i fun k => v k k.2).choose
  let x : I → ℝ := wellFounded_lt.fix step
  refine ⟨x, fun i => ?_⟩
  have hi : x i = step i (fun k _ => x k) := wellFounded_lt.fix_eq step i
  have hp := (choose_next hκ hinit V hcover B hB i (fun k : Iio i => x k)).choose_spec
  exact ⟨hi.symm ▸ hp.1, fun j hj u hu n hn => hi.symm ▸ hp.2 j hj u hu n hn⟩

private theorem early_sum (x : I → ℝ) (i : I) (s : Finset I)
    (c : I →₀ ℤ) (hs : ∀ k ∈ s, k < i) :
    (∑ k ∈ s, c k • x k) ∈ Subfield.closure (range (fun k : Iio i => x k)) := by
  apply sum_mem
  intro k hk
  have hkx : x k ∈ Subfield.closure (range (fun t : Iio i => x t)) :=
    Subfield.subset_closure ⟨⟨k, hs k hk⟩, rfl⟩
  exact (Subfield.closure _).zsmul_mem hkx _

private theorem trace_subset (x : I → ℝ) (B : I → Set ℝ)
    (hx : ∀ i, ∀ j ≤ i, ∀ u ∈ Subfield.closure (range (fun k : Iio i => x k)),
      ∀ n : ℤ, n ≠ 0 → u + n • x i ∉ B j) (j : I) :
    ((Finsupp.linearCombination ℤ x).range : Set ℝ) ∩ B j ⊆
      (Subfield.closure (range (fun k : Iio j => x k)) : Set ℝ) := by
  classical
  rintro _ ⟨⟨c, rfl⟩, hmem⟩
  change (∑ k ∈ c.support, c k • x k) ∈ B j at hmem
  change (∑ k ∈ c.support, c k • x k) ∈ Subfield.closure _
  by_cases he : c.support.Nonempty
  · let m := c.support.max' he
    have hm : m ∈ c.support := Finset.max'_mem _ _
    by_cases hmj : m < j
    · exact early_sum _ _ _ _ fun k hk => (Finset.le_max' _ _ hk).trans_lt hmj
    · exfalso
      have hu := early_sum x m (c.support.erase m) c (by
        intro k hk
        obtain ⟨hne, hks⟩ := Finset.mem_erase.mp hk
        exact lt_of_le_of_ne (Finset.le_max' _ _ hks) hne)
      apply hx m j (le_of_not_gt hmj) _ hu (c m) (Finsupp.mem_support_iff.mp hm)
      rwa [Finset.sum_erase_add _ _ hm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    exact zero_mem _

include hκ hinit hcover in
/-- A cofinal family of subcritical subsets of the ambient group and a lower
bound on its covering number suffice to bound every subcritical intersection. -/
theorem exists_small_traces_in [WellFoundedLT I] (B : I → Set ℝ) (hB : ∀ i, dimH (B i) < 1)
    (hcof : ∀ s : Set ℝ, s ⊆ V → dimH s < 1 → ∃ i, s ⊆ B i) :
    ∃ G : AddSubgroup ℝ, G ≤ V ∧ dimH (G : Set ℝ) = 1 ∧
      ∀ s : Set ℝ, dimH s < 1 → #↥((G : Set ℝ) ∩ s) < κ := by
  classical
  obtain ⟨x, hx⟩ := generators hκ hinit V hcover B hB
  let G := (Finsupp.linearCombination ℤ x).range.toAddSubgroup
  have hxG (i : I) : x i ∈ G := ⟨Finsupp.single i 1, by simp⟩
  have hGV : G ≤ V := by
    rintro _ ⟨c, rfl⟩
    change (∑ k ∈ c.support, c k • x k) ∈ V
    exact sum_mem fun k _ => V.zsmul_mem (hx k).1 _
  refine ⟨G, hGV, ?_, ?_⟩
  · apply le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
    by_contra! hlt
    obtain ⟨i, hi⟩ := hcof _ hGV hlt
    have havoid := (hx i).2 i le_rfl 0 (zero_mem _) 1 one_ne_zero
    exact havoid (by simpa using hi (hxG i))
  · intro s hs
    obtain ⟨j, hj⟩ := hcof ((G : Set ℝ) ∩ s) (fun _ ha => hGV ha.1)
      ((dimH_mono inter_subset_right).trans_lt hs)
    have hsub : (G : Set ℝ) ∩ s ⊆
        (Subfield.closure (range (fun k : Iio j => x k)) : Set ℝ) :=
      (subset_inter inter_subset_left hj).trans (trace_subset x B (fun i => (hx i).2) j)
    exact (mk_le_mk_of_subset hsub).trans_lt (field_card hκ hinit _)

end Construction

/-- At the continuum the Borel hulls supply the cofinal family in ZFC. -/
theorem continuum_small_traces
    (hcover : ∀ (τ : Type) (_ : #τ < 𝔠) (C : τ → Set ℝ),
      (∀ a, dimH (C a) < 1) → ∃ x : ℝ, ∀ a, x ∉ C a) :
    ∃ G : AddSubgroup ℝ, dimH (G : Set ℝ) = 1 ∧
      ∀ s : Set ℝ, dimH s < 1 → #↥((G : Set ℝ) ∩ s) < 𝔠 := by
  obtain ⟨B, hB, hcof⟩ := borel_codes
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  have hinit (i : I) : #(Iio i) < 𝔠 := by
    simpa [I] using mk_Iio_lt i (by simp [I])
  obtain ⟨G, _, hG, htrace⟩ := exists_small_traces_in aleph0_lt_continuum hinit ⊤
    (fun τ hτ C hC => by simpa using hcover τ hτ C hC) B hB (fun s _ => hcof s)
  exact ⟨G, hG, htrace⟩

/-- The transfinite construction settles the case where both smallness
conditions hold. The cardinal of the continuum is unrestricted. -/
theorem of_cardinal_assumptions
    (hcover : ∀ (τ : Type) (_ : #τ < 𝔠) (C : τ → Set ℝ),
      (∀ a, dimH (C a) < 1) → ∃ x : ℝ, ∀ a, x ∉ C a)
    (hsmall : ∀ s : Set ℝ, #s < 𝔠 → dimH s = 0) : type_of% @OMA.S_mo_171428.main := by
  obtain ⟨G, hG, htrace⟩ := continuum_small_traces hcover
  refine ⟨G, hG, fun H hHG ⟨hpos, hlt⟩ => ?_⟩
  have hc := htrace (H : Set ℝ) hlt
  rw [inter_eq_right.mpr (show (H : Set ℝ) ⊆ G from hHG)] at hc
  exact hpos.ne' (hsmall H hc)

/-- The classical continuum-hypothesis case of Erdős and Volkmann. -/
theorem of_continuum_hypothesis (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    type_of% @OMA.S_mo_171428.main := by
  apply of_cardinal_assumptions
  · intro τ hτ C hC
    have : Countable τ := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (hCH ▸ hτ))
    have hnull (i : τ) : volume (C i) = 0 := by
      simpa using hausdorffMeasure_of_dimH_lt (d := (1 : ℝ≥0)) (s := C i) (by simpa using hC i)
    by_contra! h
    have hu := measure_iUnion_null hnull
    rw [iUnion_eq_univ_iff.mpr h, Real.volume_univ] at hu
    exact ENNReal.top_ne_zero hu
  · intro s hs
    exact dimH_countable (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hCH ▸ hs)))

/-- A countable union of bounded pieces detects positive Hausdorff dimension. -/
private theorem bounded_piece {s : Set ℝ} (hs : 0 < dimH s) :
    ∃ A : Set ℝ, Bornology.IsBounded A ∧ A ⊆ s ∧ 0 < dimH A := by
  rw [← Metric.iUnion_inter_closedBall_nat s 0, dimH_iUnion, lt_iSup_iff] at hs
  obtain ⟨n, hn⟩ := hs
  exact ⟨_, Metric.isBounded_closedBall.subset inter_subset_right, inter_subset_left, hn⟩

private theorem signed_sums_subset {A : Set ℝ} {H : AddSubgroup ℝ}
    (hA : A ⊆ H) (n : ℕ) : n • (A ∪ -A) ⊆ (H : Set ℝ) := by
  have hsym : A ∪ -A ⊆ (H : Set ℝ) := by
    apply union_subset hA
    intro x hx
    simpa using H.neg_mem (hA (show -x ∈ A from hx))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact H.add_mem (ih ha) (hsym hb)

/-- A positive-dimensional generating set suffices when the finite signed
sumsets of every bounded positive-dimensional subset of its span approach
dimension one. -/
theorem of_bounded_sumsets (S : Set ℝ) (hS : 0 < dimH S)
    (hgrowth : ∀ A : Set ℝ, Bornology.IsBounded A → A ⊆ AddSubgroup.closure S →
      0 < dimH A → ∀ t : ℝ≥0∞, t < 1 → ∃ n : ℕ, t < dimH (n • (A ∪ -A))) :
    type_of% @OMA.S_mo_171428.main := by
  let V := AddSubgroup.closure S
  have hfull (H : AddSubgroup ℝ) (hHV : H ≤ V) (hp : 0 < dimH (H : Set ℝ)) :
      1 ≤ dimH (H : Set ℝ) := by
    by_contra! hlt
    obtain ⟨A, hb, ha, hpos⟩ := bounded_piece hp
    obtain ⟨n, hn⟩ := hgrowth A hb (ha.trans hHV) hpos _ hlt
    exact hn.not_ge (dimH_mono (signed_sums_subset ha n))
  have hp : 0 < dimH (V : Set ℝ) := hS.trans_le (dimH_mono AddSubgroup.subset_closure)
  exact ⟨V, le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) (hfull V le_rfl hp),
    fun H hHV ⟨hpos, hlt⟩ => hlt.not_ge (hfull H hHV hpos)⟩

/-- In the exceptional covering case, construct a positive-dimensional set
with bounded signed sumsets approaching dimension one in its integer span. -/
def H1 : Prop :=
  (∀ s : Set ℝ, #s < 𝔠 → dimH s = 0) →
  ∀ (ι : Type) (C : ι → Set ℝ), #ι < 𝔠 → (∀ i, dimH (C i) < 1) → (⋃ i, C i) = Set.univ →
    ∃ S : Set ℝ, 0 < dimH S ∧
      ∀ A : Set ℝ, Bornology.IsBounded A → A ⊆ AddSubgroup.closure S → 0 < dimH A →
        ∀ t : ℝ≥0∞, t < 1 → ∃ n : ℕ, t < dimH (n • (A ∪ -A))

/-- Given a sub-continuum intermediate subgroup, lower the cardinal bound on
all intermediate subgroups in a full-dimensional group. -/
def H2 : Prop :=
  ∀ H : AddSubgroup ℝ, #H < 𝔠 → 0 < dimH (H : Set ℝ) → dimH (H : Set ℝ) < 1 →
    ∃ G : AddSubgroup ℝ, dimH (G : Set ℝ) = 1 ∧
      ∀ K : AddSubgroup ℝ, K ≤ G → 0 < dimH (K : Set ℝ) → dimH (K : Set ℝ) < 1 → #K < #H

theorem of_small_intermediate (h₂ : H2) (H : AddSubgroup ℝ) (hc : #H < 𝔠)
    (hp : 0 < dimH (H : Set ℝ)) (hlt : dimH (H : Set ℝ) < 1) :
    type_of% @OMA.S_mo_171428.main := by
  let W : Set Cardinal.{0} := {κ | ∃ K : AddSubgroup ℝ, #K = κ ∧ κ < 𝔠 ∧
    0 < dimH (K : Set ℝ) ∧ dimH (K : Set ℝ) < 1}
  obtain ⟨κ, hκ, hmin⟩ := wellFounded_lt.has_min W ⟨#H, H, rfl, hc, hp, hlt⟩
  obtain ⟨D, hD, hk, hpos, hdim⟩ := hκ
  obtain ⟨G, hG, hbound⟩ := h₂ D (hD ▸ hk) hpos hdim
  refine ⟨G, hG, fun K hKG ⟨hKpos, hKdim⟩ => ?_⟩
  have hltκ := (hbound K hKG hKpos hKdim).trans_eq hD
  exact hmin #K ⟨K, rfl, hltκ.trans hk, hKpos, hKdim⟩ hltκ

theorem main : H1 → H2 → type_of% @OMA.S_mo_171428.main := by
  classical
  intro h₁ h₂
  by_contra hmiss
  have no_small (H : AddSubgroup ℝ) (hH : #H < 𝔠) :
      ¬ (0 < dimH (H : Set ℝ) ∧ dimH (H : Set ℝ) < 1) :=
    fun ⟨hp, hlt⟩ => hmiss (of_small_intermediate h₂ H hH hp hlt)
  have hsmall (s : Set ℝ) (hs : #s < 𝔠) : dimH s = 0 := by
    by_contra hz
    let V := (Subfield.closure s).toAddSubgroup
    have hc : #V < 𝔠 := (Subfield.cardinalMk_closure_le_max s).trans_lt
      (max_lt hs aleph0_lt_continuum)
    have hp : 0 < dimH (V : Set ℝ) :=
      (pos_iff_ne_zero.mpr hz).trans_le (dimH_mono Subfield.subset_closure)
    have hV := le_of_not_gt (fun hlt => no_small V hc ⟨hp, hlt⟩)
    apply hmiss
    refine ⟨V, le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) hV, ?_⟩
    intro K hKV
    exact no_small K ((mk_le_mk_of_subset (show (K : Set ℝ) ⊆ V from hKV)).trans_lt hc)
  by_cases hcov : ∃ (ι : Type) (C : ι → Set ℝ), #ι < 𝔠 ∧
      (∀ i, dimH (C i) < 1) ∧ (⋃ i, C i) = Set.univ
  · obtain ⟨ι, C, hcard, hdim, hU⟩ := hcov
    obtain ⟨S, hS, hgrowth⟩ := h₁ hsmall ι C hcard hdim hU
    exact hmiss (of_bounded_sumsets S hS hgrowth)
  · apply hmiss
    apply of_cardinal_assumptions _ hsmall
    intro ι hι C hC
    by_contra! hh
    exact hcov ⟨ι, C, hι, hC, iUnion_eq_univ_iff.mpr hh⟩

end OMA.R_mo_171428_R1
