import OMAStatements.S_mo_355355
import Mathlib

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace OMA.P_mo_355355

noncomputable section

variable {n : ℕ}

/-- grid cube of side 1/k in the box [-R,R]^(n+1) -/
def cube (R k : ℕ) (z : Fin (n + 1) → Fin (2 * R * k)) : Set (Fin (n + 1) → ℝ) :=
  Set.pi univ fun i => Icc (-(R : ℝ) + ((z i : ℕ) : ℝ) / k) (-(R : ℝ) + (((z i : ℕ) : ℝ) + 1) / k)

def corner (R k : ℕ) (z : Fin (n + 1) → Fin (2 * R * k)) : Fin (n + 1) → ℝ :=
  fun i => -(R : ℝ) + ((z i : ℕ) : ℝ) / k

lemma cube_diam (R k : ℕ) (hk : 1 ≤ k) (z : Fin (n + 1) → Fin (2 * R * k)) :
    ediam (cube R k z) ≤ 1 / k := by
  refine ediam_pi_le_of_le fun b => ?_
  simp only [Real.ediam_Icc, add_div, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hk), le_refl,
    add_sub_add_left_eq_sub, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.ofReal_natCast]

lemma cube_sub (R k : ℕ) (hk : 1 ≤ k) (z : Fin (n + 1) → Fin (2 * R * k)) :
    cube R k z ⊆ Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ)) := by
  intro x hx
  have kpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [cube, mem_univ_pi, mem_Icc] at hx
  rw [mem_Icc]
  constructor
  · intro i
    have := (hx i).1
    have h0 : (0 : ℝ) ≤ ((z i : ℕ) : ℝ) / k := by positivity
    show -(R : ℝ) ≤ x i
    linarith
  · intro i
    have := (hx i).2
    have h1 : (((z i : ℕ) : ℝ) + 1) / k ≤ 2 * R := by
      rw [div_le_iff₀ kpos]
      have : (z i : ℕ) + 1 ≤ 2 * R * k := (z i).2
      exact_mod_cast this
    show x i ≤ (R : ℝ)
    linarith

lemma corner_mem (R k : ℕ) (hk : 1 ≤ k) (z : Fin (n + 1) → Fin (2 * R * k)) :
    corner R k z ∈ cube R k z := by
  have kpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [cube, corner, mem_univ_pi, mem_Icc]
  intro i
  refine ⟨le_rfl, ?_⟩
  have : ((z i : ℕ) : ℝ) / k ≤ (((z i : ℕ) : ℝ) + 1) / k := by gcongr; linarith
  linarith

lemma dist_corner (R k : ℕ) (hk : 1 ≤ k) (z : Fin (n + 1) → Fin (2 * R * k))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ cube R k z) : dist x (corner R k z) ≤ 1 / k := by
  have kpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [dist_pi_le_iff (by positivity)]
  intro i
  simp only [cube, mem_univ_pi, mem_Icc] at hx
  have h1 := (hx i).1
  have h2 := (hx i).2
  rw [Real.dist_eq, abs_le]
  simp only [corner]
  rw [add_div] at h2
  constructor <;> linarith [show (0 : ℝ) ≤ 1 / k by positivity]

lemma cover (R k : ℕ) (hk : 1 ≤ k) :
    (Set.pi univ fun _ : Fin (n + 1) => Ioo (-(R : ℝ)) R) ⊆ ⋃ z, cube (n := n) R k z := by
  have npos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  intro x hx
  simp only [mem_Ioo, mem_univ_pi] at hx
  simp only [cube, mem_iUnion, mem_univ_pi]
  have hlt : ∀ i, ⌊(x i + R) * k⌋₊ < 2 * R * k := by
    intro i
    rw [Nat.floor_lt (mul_nonneg (by linarith [(hx i).1]) npos.le)]
    push_cast
    nlinarith [(hx i).2]
  refine ⟨fun i => ⟨⌊(x i + R) * k⌋₊, hlt i⟩, fun i => ⟨?_, ?_⟩⟩
  · calc -(R : ℝ) + ((⌊(x i + R) * k⌋₊ : ℕ) : ℝ) / k ≤ -(R : ℝ) + (x i + R) * k / k := by
          gcongr
          exact Nat.floor_le (mul_nonneg (by linarith [(hx i).1]) npos.le)
      _ = x i := by field_simp; ring
  · calc x i = -(R : ℝ) + (x i + R) * k / k := by field_simp; ring
      _ ≤ -(R : ℝ) + (((⌊(x i + R) * k⌋₊ : ℕ) : ℝ) + 1) / k := by
          gcongr
          exact (Nat.lt_floor_add_one _).le

/-- the counting function, weighted -/
def FF (g : (Fin (n + 1) → ℝ) → ℝ) (R : ℕ) (L : ℝ≥0) (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ z : Fin (n + 1) → Fin (2 * R * k),
    (Icc (g (corner R k z) - L / k) (g (corner R k z) + L / k)).indicator 1 t
      * ((k : ℝ≥0∞)⁻¹) ^ n

lemma FF_meas (g : (Fin (n + 1) → ℝ) → ℝ) (R : ℕ) (L : ℝ≥0) (k : ℕ) :
    Measurable (FF g R L k) := by
  unfold FF
  refine Finset.measurable_sum _ fun z _ => ?_
  exact (measurable_one.indicator measurableSet_Icc).mul_const _

lemma FF_int (g : (Fin (n + 1) → ℝ) → ℝ) (R : ℕ) (L : ℝ≥0) (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ t, FF g R L k t = ((2 * R : ℕ) : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (2 * L) := by
  have kpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold FF
  rw [lintegral_finset_sum _ (fun z _ =>
    (measurable_one.indicator measurableSet_Icc).mul_const _)]
  have hz : ∀ z : Fin (n + 1) → Fin (2 * R * k),
      ∫⁻ t, (Icc (g (corner R k z) - L / k) (g (corner R k z) + L / k)).indicator 1 t
        * ((k : ℝ≥0∞)⁻¹) ^ n = ENNReal.ofReal (2 * L) * ((k : ℝ≥0∞)⁻¹) ^ (n + 1) := by
    intro z
    rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Icc),
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    have : g (corner R k z) + L / k - (g (corner R k z) - L / k) = 2 * L / k := by ring
    rw [this, ENNReal.ofReal_div_of_pos kpos, ENNReal.ofReal_natCast, div_eq_mul_inv, pow_succ]
    ring
  rw [Finset.sum_congr rfl (fun z _ => hz z)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul]
  have hk1 : (k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simpa using (by omega : k ≠ 0)) (by simp)
  push_cast
  calc (2 * (R : ℝ≥0∞) * k) ^ (n + 1) * (ENNReal.ofReal (2 * L) * ((k : ℝ≥0∞)⁻¹) ^ (n + 1))
      = (2 * (R : ℝ≥0∞)) ^ (n + 1) * ENNReal.ofReal (2 * L)
          * ((k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) ^ (n + 1) := by
        rw [mul_pow, mul_pow ((k : ℝ≥0∞))]
        ring
    _ = _ := by rw [hk1, one_pow, mul_one]

lemma upper_box (g : (Fin (n + 1) → ℝ) → ℝ) (R : ℕ) (L : ℝ≥0)
    (hL : LipschitzOnWith L g (Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))))
    (d : ℝ) (hd : (n : ℝ) < d) :
    ∀ᵐ t : ℝ, μH[d] (g ⁻¹' {t} ∩ Set.pi univ fun _ : Fin (n + 1) => Ioo (-(R : ℝ)) R) ≠ ⊤ := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg n) hd
  have hlim : Measurable (fun t => liminf (fun k => FF g R L k t) atTop) :=
    Measurable.liminf fun k => FF_meas g R L k
  have hint : ∫⁻ t, liminf (fun k => FF g R L k t) atTop ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_liminf_le fun k => FF_meas g R L k)
    refine ne_top_of_le_ne_top ?_ (liminf_le_liminf
      (v := fun _ => ((2 * R : ℕ) : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (2 * L)) ?_)
    · rw [liminf_const]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top
    · exact eventually_atTop.2 ⟨1, fun k hk => (FF_int g R L k hk).le⟩
  filter_upwards [ae_lt_top hlim hint] with t ht
  refine ne_top_of_le_ne_top ht.ne ?_
  have A : Tendsto (fun k : ℕ => 1 / (k : ℝ≥0∞)) atTop (𝓝 0) := by
    simp only [one_div, ENNReal.tendsto_inv_nat_nhds_zero]
  set At := g ⁻¹' {t} ∩ Set.pi univ fun _ : Fin (n + 1) => Ioo (-(R : ℝ)) R with hAt
  have key := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (ι := fun k : ℕ => Fin (n + 1) → Fin (2 * R * k))
    d At (fun k : ℕ => 1 / (k : ℝ≥0∞)) A (fun k z => cube R k z ∩ At)
    (eventually_atTop.2 ⟨1, fun k hk z =>
      (ediam_mono inter_subset_left).trans (cube_diam R k hk z)⟩)
    (eventually_atTop.2 ⟨1, fun k hk x hx => by
      obtain ⟨z, hz⟩ := mem_iUnion.mp (cover R k hk hx.2)
      exact mem_iUnion.mpr ⟨z, hz, hx⟩⟩)
  refine key.trans (liminf_le_liminf (eventually_atTop.2 ⟨1, fun k hk => ?_⟩))
  have kpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold FF
  apply Finset.sum_le_sum
  intro z _
  rcases (cube R k z ∩ At).eq_empty_or_nonempty with he | ⟨x, hxc, hxA⟩
  · rw [he, ediam_empty, ENNReal.zero_rpow_of_pos hd0]
    exact bot_le
  · have hgx : g x = t := hxA.1
    have hmem : t ∈ Icc (g (corner R k z) - L / k) (g (corner R k z) + L / k) := by
      have h1 := hL.dist_le_mul x (cube_sub R k hk z hxc) (corner R k z)
        (cube_sub R k hk z (corner_mem R k hk z))
      have h2 := dist_corner R k hk z hxc
      have h3 : dist (g x) (g (corner R k z)) ≤ L / k := by
        calc dist (g x) (g (corner R k z)) ≤ L * dist x (corner R k z) := h1
          _ ≤ L * (1 / k) := by gcongr
          _ = L / k := by ring
      rw [Real.dist_eq, abs_le, hgx] at h3
      constructor <;> linarith [h3.1, h3.2]
    rw [indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hdi : ediam (cube R k z ∩ At) ≤ (k : ℝ≥0∞)⁻¹ := by
      have := (ediam_mono (inter_subset_left (t := At))).trans (cube_diam R k hk z)
      rwa [one_div] at this
    have hle1 : (k : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]
      exact_mod_cast hk
    calc ediam (cube R k z ∩ At) ^ d ≤ ((k : ℝ≥0∞)⁻¹) ^ d := ENNReal.rpow_le_rpow hdi hd0.le
      _ ≤ ((k : ℝ≥0∞)⁻¹) ^ (n : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge hle1 hd.le
      _ = ((k : ℝ≥0∞)⁻¹) ^ n := ENNReal.rpow_natCast _ _

lemma upper (g : (Fin (n + 1) → ℝ) → ℝ) (hg : LocallyLipschitz g) :
    ∀ᵐ t : ℝ, dimH (g ⁻¹' {t}) ≤ (n : ℝ≥0∞) := by
  have hR : ∀ R : ℕ, ∀ j : ℕ, ∀ᵐ t : ℝ,
      dimH (g ⁻¹' {t} ∩ Set.pi univ fun _ : Fin (n + 1) => Ioo (-(R : ℝ)) R)
        ≤ (((n : ℝ≥0) + 1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := by
    intro R j
    obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc (a := fun _ : Fin (n + 1) => -(R : ℝ)) (b := fun _ => (R : ℝ)))
      hg.locallyLipschitzOn
    have hd : (n : ℝ) < (((n : ℝ≥0) + 1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
      push_cast
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    filter_upwards [upper_box g R L hL _ hd] with t ht
    exact dimH_le_of_hausdorffMeasure_ne_top ht
  have hall := ae_all_iff.mpr fun R => ae_all_iff.mpr (hR R)
  filter_upwards [hall] with t ht
  have hU : g ⁻¹' {t} = ⋃ R : ℕ,
      (g ⁻¹' {t} ∩ Set.pi univ fun _ : Fin (n + 1) => Ioo (-(R : ℝ)) R) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_univ_pi, mem_Ioo, exists_and_left, iff_self_and]
    intro _
    refine ⟨⌊‖x‖⌋₊ + 1, fun i => ?_⟩
    have h1 : |x i| ≤ ‖x‖ := by
      have := norm_le_pi_norm x i
      rwa [Real.norm_eq_abs] at this
    have h2 : ‖x‖ < (⌊‖x‖⌋₊ + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  rw [hU, dimH_iUnion]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
  refine iSup_le fun R => (ht R j).trans ?_
  have : ((n : ℝ≥0) + 1 / ((j : ℝ≥0) + 1) : ℝ≥0) ≤ (n : ℝ≥0) + ε := by
    gcongr
    rw [← NNReal.coe_le_coe]
    push_cast
    exact hj.le
  calc (((n : ℝ≥0) + 1 / ((j : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ≤ (((n : ℝ≥0) + ε : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr this
    _ = (n : ℝ≥0∞) + ε := by push_cast; rfl

lemma lower (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hf : Continuous f) (t : ℝ)
    (p q : EuclideanSpace ℝ (Fin (n + 1))) (hp : f p < t) (hq : t < f q) :
    (n : ℝ≥0∞) ≤ dimH (f ⁻¹' {t}) := by
  have hv : q - p ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    subst h
    exact lt_irrefl _ (hp.trans hq)
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have hfin : Module.finrank ℝ (ℝ ∙ (q - p))ᗮ = n := Submodule.finrank_orthogonal_span_singleton hv
  set Kc := (ℝ ∙ (q - p))ᗮ with hKc
  set π := Kc.orthogonalProjection with hπ
  have hπv : π (q - p) = 0 := by
    apply Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
    exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _)
  set W : Set Kc := {y | f (p + ((y - π p : Kc) : EuclideanSpace ℝ (Fin (n + 1)))) < t ∧
    t < f (q + ((y - π p : Kc) : EuclideanSpace ℝ (Fin (n + 1))))} with hW
  have hWopen : IsOpen W := by
    have c1 : Continuous fun y : Kc =>
        f (p + ((y - π p : Kc) : EuclideanSpace ℝ (Fin (n + 1)))) :=
      hf.comp (continuous_const.add (continuous_subtype_val.comp (continuous_id.sub continuous_const)))
    have c2 : Continuous fun y : Kc =>
        f (q + ((y - π p : Kc) : EuclideanSpace ℝ (Fin (n + 1)))) :=
      hf.comp (continuous_const.add (continuous_subtype_val.comp (continuous_id.sub continuous_const)))
    exact (isOpen_lt c1 continuous_const).inter (isOpen_lt continuous_const c2)
  have hWmem : π p ∈ W := by
    simp only [hW, mem_setOf_eq, sub_self, Submodule.coe_zero, add_zero]
    exact ⟨hp, hq⟩
  have hWsub : W ⊆ π '' (f ⁻¹' {t}) := by
    intro y hy
    set w : Kc := y - π p with hw
    have hcont : ContinuousOn (fun s : ℝ => f (p + (w : EuclideanSpace ℝ (Fin (n + 1)))
        + s • (q - p))) (Icc 0 1) := by
      exact (hf.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hivt := intermediate_value_Icc (zero_le_one' ℝ) hcont
    have ht' : t ∈ Icc (f (p + (w : EuclideanSpace ℝ (Fin (n + 1))) + (0 : ℝ) • (q - p)))
        (f (p + (w : EuclideanSpace ℝ (Fin (n + 1))) + (1 : ℝ) • (q - p))) := by
      constructor
      · rw [zero_smul, add_zero]
        exact hy.1.le
      · have : p + (w : EuclideanSpace ℝ (Fin (n + 1))) + (1 : ℝ) • (q - p)
            = q + (w : EuclideanSpace ℝ (Fin (n + 1))) := by
          rw [one_smul]; abel
        rw [this]
        exact hy.2.le
    obtain ⟨s, _, hs⟩ := hivt ht'
    refine ⟨p + (w : EuclideanSpace ℝ (Fin (n + 1))) + s • (q - p), hs, ?_⟩
    rw [map_add, map_add, map_smul, hπv, smul_zero, add_zero,
      Submodule.orthogonalProjection_mem_subspace_eq_self, hw]
    abel
  calc (n : ℝ≥0∞) = (Module.finrank ℝ Kc : ℝ≥0∞) := by rw [hfin]
    _ = dimH W := (Real.dimH_of_mem_nhds (hWopen.mem_nhds hWmem)).symm
    _ ≤ dimH (π '' (f ⁻¹' {t})) := dimH_mono hWsub
    _ ≤ dimH (f ⁻¹' {t}) := π.lipschitz.dimH_image_le _

end

end OMA.P_mo_355355

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_355355.main := by
  intro n f hf
  set e := EuclideanSpace.equiv (Fin (n + 1)) ℝ with he
  have hg : LocallyLipschitz (f ∘ e.symm) := hf.comp e.symm.lipschitz.locallyLipschitz
  have hlev : ∀ t, f ⁻¹' {t} = e ⁻¹' ((f ∘ e.symm) ⁻¹' {t}) := by
    intro t
    ext x
    simp
  have hS1 : ({t | (∃ x, f x = t) ∧ ∀ p, t ≤ f p} : Set ℝ).Subsingleton := by
    rintro a ⟨⟨x, rfl⟩, ha⟩ b ⟨⟨y, rfl⟩, hb⟩
    exact le_antisymm (ha y) (hb x)
  have hS2 : ({t | (∃ x, f x = t) ∧ ∀ p, f p ≤ t} : Set ℝ).Subsingleton := by
    rintro a ⟨⟨x, rfl⟩, ha⟩ b ⟨⟨y, rfl⟩, hb⟩
    exact le_antisymm (hb x) (ha y)
  have h1 := compl_mem_ae_iff.mpr (hS1.measure_zero volume)
  have h2 := compl_mem_ae_iff.mpr (hS2.measure_zero volume)
  filter_upwards [OMA.P_mo_355355.upper (f ∘ e.symm) hg, h1, h2] with t hup h1t h2t
  by_cases hne : f ⁻¹' {t} = ∅
  · exact Or.inl hne
  · right
    obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hx0' : f x0 = t := hx0
    apply le_antisymm
    · rw [hlev t, ContinuousLinearEquiv.dimH_preimage]
      exact hup
    · have hp : ∃ p, f p < t := by
        by_contra hcon
        push_neg at hcon
        exact h1t ⟨⟨x0, hx0'⟩, hcon⟩
      have hq : ∃ q, t < f q := by
        by_contra hcon
        push_neg at hcon
        exact h2t ⟨⟨x0, hx0'⟩, hcon⟩
      obtain ⟨p, hp⟩ := hp
      obtain ⟨q, hq⟩ := hq
      exact OMA.P_mo_355355.lower f hf.continuous t p q hp hq
