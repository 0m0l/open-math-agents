import OMAStatements.S_mo_188477
import Mathlib

open Set Finset MeasureTheory

theorem ip_bary {d n : ℕ} (p : Fin n → (Fin d → ℝ)) (w : Fin n → ℝ) :
    OMA.S_mo_188477.barycenter p w = ∑ i, w i • p i := by
  simp [OMA.S_mo_188477.barycenter]

theorem ip_le_one {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ stdSimplex ℝ (Fin n)) (i : Fin n) : w i ≤ 1 := by
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

theorem ip_bdd {d n : ℕ} (p : Fin n → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    BddBelow ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ OMA.S_mo_188477.barycenter p ⁻¹' {x})) := by
  refine ⟨-∑ i, |f (p i)|, ?_⟩
  rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := hw.1 i
  have h1 := ip_le_one hw i
  have := neg_abs_le (f (p i))
  have := le_abs_self (f (p i))
  nlinarith [abs_nonneg (f (p i))]

theorem ip_ne {d n : ℕ} (p : Fin n → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ OMA.S_mo_188477.sampleHull p) :
    ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ OMA.S_mo_188477.barycenter p ⁻¹' {x})).Nonempty := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨_, w, ⟨hw, rfl⟩, rfl⟩

theorem ip_le {d n : ℕ} (p : Fin n → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : w ∈ stdSimplex ℝ (Fin n)) (hwx : OMA.S_mo_188477.barycenter p w = x) :
    OMA.S_mo_188477.interpolant p f x ≤ ∑ i, w i * f (p i) :=
  csInf_le (ip_bdd p f x) ⟨w, ⟨hw, hwx⟩, rfl⟩

theorem ip_diff {d n : ℕ} (p : Fin n → (Fin d → ℝ)) (f g : (Fin d → ℝ) → ℝ) (B : ℝ)
    (hB : ∀ i, |f (p i) - g (p i)| ≤ B) {x : Fin d → ℝ}
    (hx : x ∈ OMA.S_mo_188477.sampleHull p) :
    OMA.S_mo_188477.interpolant p f x ≤ OMA.S_mo_188477.interpolant p g x + B := by
  have : OMA.S_mo_188477.interpolant p f x - B ≤ OMA.S_mo_188477.interpolant p g x := by
    refine le_csInf (ip_ne p g hx) ?_
    rintro _ ⟨w, ⟨hw, hwx⟩, rfl⟩
    have h1 := ip_le p f hw hwx
    have h2 : ∑ i, w i * f (p i) ≤ ∑ i, w i * g (p i) + B := by
      have : ∑ i, w i * f (p i) - ∑ i, w i * g (p i) ≤ ∑ i, w i * B := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have := (abs_le.1 (hB i)).2
        have := hw.1 i
        nlinarith
      rw [← Finset.sum_mul, hw.2, one_mul] at this
      linarith
    linarith
  linarith

theorem ip_convex {d n : ℕ} (p : Fin n → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) :
    ConvexOn ℝ (OMA.S_mo_188477.sampleHull p) (OMA.S_mo_188477.interpolant p f) := by
  refine ⟨(convex_stdSimplex ℝ (Fin n)).linear_image _, ?_⟩
  intro x hx y hy a b ha hb hab
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨_, ⟨w, ⟨hw, hwx⟩, rfl⟩, hwlt⟩ := Real.lt_sInf_add_pos (ip_ne p f hx) he
  obtain ⟨_, ⟨v, ⟨hv, hvy⟩, rfl⟩, hvlt⟩ := Real.lt_sInf_add_pos (ip_ne p f hy) he
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hwx hvy
  have hz : a • w + b • v ∈ stdSimplex ℝ (Fin n) := convex_stdSimplex ℝ (Fin n) hw hv ha hb hab
  have hzx : OMA.S_mo_188477.barycenter p (a • w + b • v) = a • x + b • y := by
    rw [map_add, map_smul, map_smul, hwx, hvy]
  have h := ip_le p f hz hzx
  have hsum : ∑ i, (a • w + b • v) i * f (p i) =
      a * ∑ i, w i * f (p i) + b * ∑ i, v i * f (p i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at h
  simp only [smul_eq_mul]
  have e1 : a * ∑ i, w i * f (p i) ≤ a * (OMA.S_mo_188477.interpolant p f x + e) :=
    mul_le_mul_of_nonneg_left hwlt.le ha
  have e2 : b * ∑ i, v i * f (p i) ≤ b * (OMA.S_mo_188477.interpolant p f y + e) :=
    mul_le_mul_of_nonneg_left hvlt.le hb
  have : a * e + b * e = e := by rw [← add_mul, hab, one_mul]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  intro d n p f g c₁ c₂ B hdn hinj hp hf hg hK hB0 hB
  set S := OMA.S_mo_188477.sampleHull p with hS
  have hconv : Convex ℝ S := (convex_stdSimplex ℝ (Fin n)).linear_image _
  have hsub : S ⊆ Set.Icc 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [ip_bary]
    exact (convex_Icc 0 1).sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ => hp i)
  have hcomp : IsCompact S :=
    (isCompact_stdSimplex ℝ (Fin n)).image (LinearMap.continuous_of_finiteDimensional _)
  have hmeasS : MeasurableSet S := hcomp.isClosed.measurableSet
  have hfin : volume S < ⊤ := (measure_mono hsub).trans_lt measure_Icc_lt_top
  set F : (Fin d → ℝ) → ℝ := fun x =>
    (OMA.S_mo_188477.interpolant p f x - OMA.S_mo_188477.interpolant p g x) ^ 2 with hF
  have hFb : ∀ x ∈ S, ‖F x‖ ≤ B ^ 2 := by
    intro x hx
    have h1 := ip_diff p f g B hB hx
    have h2 := ip_diff p g f B (fun i => by rw [abs_sub_comm]; exact hB i) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [hF]
    nlinarith
  have hcont : ContinuousOn F (interior S) :=
    (((ip_convex p f).continuousOn_interior).sub ((ip_convex p g).continuousOn_interior)).pow 2
  have hfront : volume (frontier S) = 0 := hconv.addHaar_frontier volume
  have hmeas : AEStronglyMeasurable F (volume.restrict S) := by
    have h1 := hcont.aestronglyMeasurable (μ := volume) isOpen_interior.measurableSet
    rwa [Measure.restrict_congr_set (interior_ae_eq_of_null_frontier hfront)] at h1
  have hint : IntegrableOn F S := IntegrableOn.of_bound hfin hmeas (B ^ 2)
    ((ae_restrict_iff' hmeasS).2 (Filter.Eventually.of_forall hFb))
  refine ⟨hint, ?_⟩
  have hmem : ∀ i, p i ∈ S := by
    intro i
    refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
    rw [ip_bary]
    simp [Pi.single_apply]
  have hcount : OMA.S_mo_188477.sampleCount p S = n := by
    classical
    unfold OMA.S_mo_188477.sampleCount
    convert (Finset.card_univ (α := Fin n)).trans (Fintype.card_fin n)
    exact Finset.filter_true_of_mem (fun i _ => hmem i)
  have hvol : volume.real S ≤ c₂ := by
    have := (hK S hconv hsub (by rw [hcount]; exact hdn)).2
    rw [hcount] at this
    have hn : (n : ℝ) ≠ 0 := by
      have : 0 < n := by omega
      exact_mod_cast this.ne'
    rwa [mul_div_cancel_left₀ _ hn] at this
  have h1 := norm_setIntegral_le_of_norm_le_const hfin hFb
  rw [Real.norm_eq_abs] at h1
  calc (∫ x in S, F x) ≤ |∫ x in S, F x| := le_abs_self _
    _ ≤ B ^ 2 * volume.real S := h1
    _ ≤ B ^ 2 * c₂ := mul_le_mul_of_nonneg_left hvol (sq_nonneg B)
    _ = c₂ * B ^ 2 := mul_comm _ _
