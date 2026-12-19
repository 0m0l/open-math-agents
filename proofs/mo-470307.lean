import OMAStatements.S_mo_470307

namespace Mo470307Proof

open OMA.S_mo_470307 hiding main
open MeasureTheory

/-! ### Section 1: Basic properties of unitMeasure, graphons, and cutNorm -/

private lemma unitMeasure_univ : unitMeasure Set.univ = 1 := by
  simp [unitMeasure, Real.volume_Icc]

private instance instIsProbabilityMeasureUnit : IsProbabilityMeasure unitMeasure :=
  ⟨unitMeasure_univ⟩

private lemma unitMeasure_Ico_zero_one : unitMeasure (Set.Ico (0 : ℝ) 1) = 1 := by
  rw [unitMeasure, Measure.restrict_apply measurableSet_Ico]
  have h : Set.Ico (0 : ℝ) 1 ∩ Set.Icc 0 1 = Set.Ico 0 1 :=
    Set.inter_eq_left.mpr Set.Ico_subset_Icc_self
  rw [h, Real.volume_Ico]
  norm_num

private lemma unitMeasure_Ico_sub (m a : ℕ) (hm : 0 < m) (ha : a < m) :
    unitMeasure (Set.Ico ((a : ℝ) / m) (((a : ℝ) + 1) / m)) = ENNReal.ofReal (1 / (m : ℝ)) := by
  rw [unitMeasure, Measure.restrict_apply measurableSet_Ico]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_le : (a : ℝ) + 1 ≤ m := by exact_mod_cast ha
  have hsub : Set.Ico ((a : ℝ) / m) (((a : ℝ) + 1) / m) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x ⟨hx1, hx2⟩
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg a) (le_of_lt hm_pos)) hx1, ?_⟩
    exact le_trans (le_of_lt hx2) ((div_le_one hm_pos).mpr ha_le)
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico]
  congr 1
  field_simp
  ring

private lemma graphAdj_symm (G : FinGraph) (u v : ℕ) : graphAdj G u v = graphAdj G v u := by
  simp only [graphAdj, decide_eq_decide]
  tauto

private lemma stepGraphon_isGraphon (G : FinGraph) : IsGraphon (stepGraphon G) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmul : Measurable (fun x : ℝ => (G.1 : ℝ) * x) :=
      measurable_const.mul measurable_id
    have hcell : Measurable (fun x : ℝ => Int.toNat ⌊(G.1 : ℝ) * x⌋) :=
      (measurable_of_countable Int.toNat).comp (Int.measurable_floor.comp hmul)
    have hpair : Measurable (fun p : ℝ × ℝ =>
        (Int.toNat ⌊(G.1 : ℝ) * p.1⌋, Int.toNat ⌊(G.1 : ℝ) * p.2⌋)) :=
      (hcell.comp measurable_fst).prodMk (hcell.comp measurable_snd)
    exact (measurable_of_countable (fun q : ℕ × ℕ =>
      if graphAdj G q.1 q.2 then (1 : ℝ) else 0)).comp hpair
  · intro x y
    simp only [stepGraphon, graphAdj_symm]
  · intro x y
    simp only [stepGraphon]
    split_ifs <;> norm_num

private lemma graphon_comp_isGraphon {W : ℝ → ℝ → ℝ} (hW : IsGraphon W)
    {φ : ℝ → ℝ} (hφ : IsMeasurePreservingBij φ) :
    IsGraphon (fun x y => W (φ x) (φ y)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hW.1.comp ((hφ.2.measurable.comp measurable_fst).prodMk
      (hφ.2.measurable.comp measurable_snd))
  · intro x y
    exact hW.2.1 (φ x) (φ y)
  · intro x y
    exact hW.2.2 (φ x) (φ y)

private lemma graphon_sub_abs_le_one {U W : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hW : IsGraphon W)
    (x y : ℝ) : |U x y - W x y| ≤ 1 := by
  have hu := hU.2.2 x y
  have hw := hW.2.2 x y
  rw [abs_le]
  constructor <;> linarith

private lemma cutNorm_set_bddAbove {D : ℝ → ℝ → ℝ} (hD : ∀ x y, |D x y| ≤ 1) :
    BddAbove { r : ℝ | ∃ S T : Set ℝ, MeasurableSet S ∧ MeasurableSet T ∧
      r = |∫ p in S ×ˢ T, D p.1 p.2 ∂(unitMeasure.prod unitMeasure)| } := by
  refine ⟨1, ?_⟩
  rintro r ⟨S, T, _, _, rfl⟩
  have hnorm : ‖∫ p in S ×ˢ T, D p.1 p.2 ∂(unitMeasure.prod unitMeasure)‖ ≤
      1 * ((unitMeasure.prod unitMeasure).restrict (S ×ˢ T)).real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun p => by
      simpa [Real.norm_eq_abs] using hD p.1 p.2
  rw [Real.norm_eq_abs, one_mul] at hnorm
  refine le_trans hnorm ?_
  rw [Measure.real, Measure.restrict_apply_univ]
  have hle : (unitMeasure.prod unitMeasure) (S ×ˢ T) ≤ 1 := by
    calc (unitMeasure.prod unitMeasure) (S ×ˢ T)
        ≤ (unitMeasure.prod unitMeasure) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

private lemma abs_setIntegral_le_cutNorm {D : ℝ → ℝ → ℝ} (hD : ∀ x y, |D x y| ≤ 1)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |∫ p in S ×ˢ T, D p.1 p.2 ∂(unitMeasure.prod unitMeasure)| ≤ cutNorm D := by
  apply le_csSup (cutNorm_set_bddAbove hD)
  exact ⟨S, T, hS, hT, rfl⟩

private lemma edgeFactor_measurable {H : FinGraph} {W : ℝ → ℝ → ℝ} (hW : IsGraphon W)
    (u v : Fin H.1) :
    Measurable (fun x : Fin H.1 → ℝ =>
      if graphAdj H u.1 v.1 then W (x u) (x v) else 1 - W (x u) (x v)) := by
  have hw : Measurable (fun x : Fin H.1 → ℝ => W (x u) (x v)) :=
    hW.1.comp (f := fun x : Fin H.1 → ℝ => (x u, x v))
      ((measurable_pi_apply u).prodMk (measurable_pi_apply v))
  cases h : graphAdj H u.1 v.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact measurable_const.sub hw
  · simp only [↓reduceIte]
    exact hw

private lemma edgeFactor_bounds {H : FinGraph} {W : ℝ → ℝ → ℝ} (hW : IsGraphon W)
    (u v : Fin H.1) (x : Fin H.1 → ℝ) :
    0 ≤ (if graphAdj H u.1 v.1 then W (x u) (x v) else 1 - W (x u) (x v)) ∧
    (if graphAdj H u.1 v.1 then W (x u) (x v) else 1 - W (x u) (x v)) ≤ 1 := by
  have hw := hW.2.2 (x u) (x v)
  cases graphAdj H u.1 v.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    constructor <;> linarith

private lemma sampleProb_comp_eq (H : FinGraph) {W : ℝ → ℝ → ℝ} (hW : IsGraphon W)
    {φ : ℝ → ℝ} (hφ : IsMeasurePreservingBij φ) :
    sampleProb H (fun x y => W (φ x) (φ y)) = sampleProb H W := by
  set μk := Measure.pi (fun _ : Fin H.1 => unitMeasure)
  set Φ : (Fin H.1 → ℝ) → (Fin H.1 → ℝ) := fun x i => φ (x i)
  have hΦ : MeasurePreserving Φ μk μk :=
    measurePreserving_pi (fun _ => unitMeasure) (fun _ => unitMeasure) (fun _ => hφ.2)
  set F : (Fin H.1 → ℝ) → ℝ := fun x =>
    ∏ e ∈ edgePairs H.1,
      if graphAdj H e.1.1 e.2.1 then W (x e.1) (x e.2) else 1 - W (x e.1) (x e.2)
  have hF_meas : Measurable F :=
    Finset.measurable_prod _ fun e _ => edgeFactor_measurable hW e.1 e.2
  change ∫ x, F (Φ x) ∂μk = ∫ x, F x ∂μk
  have hmap := MeasureTheory.integral_map hΦ.measurable.aemeasurable
    (by rw [hΦ.map_eq]; exact hF_meas.aestronglyMeasurable)
  rw [hΦ.map_eq] at hmap
  exact hmap.symm

/-! ### Section 2: Layer-cake Fubini bilinear cut-norm bound -/

private lemma layer_cake (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ s : ℝ, (if s ≤ c then (1 : ℝ) else 0) ∂unitMeasure = c := by
  have hEq : (fun s : ℝ => if s ≤ c then (1 : ℝ) else 0) =
      (Set.Iic c).indicator (fun _ => (1 : ℝ)) := by
    ext s
    simp [Set.indicator]
  rw [hEq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  rw [Measure.real, unitMeasure, Measure.restrict_apply measurableSet_Iic]
  have hInter : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2 hc1⟩
  rw [hInter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hc0]

private lemma abs_integral_mul_le_cutNorm
    {D : ℝ → ℝ → ℝ} (hD_meas : Measurable (Function.uncurry D)) (hD_le : ∀ x y, |D x y| ≤ 1)
    {a b : ℝ → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_bd : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb_bd : ∀ y, 0 ≤ b y ∧ b y ≤ 1) :
    |∫ p : ℝ × ℝ, a p.1 * b p.2 * D p.1 p.2 ∂(unitMeasure.prod unitMeasure)| ≤ cutNorm D := by
  set μ2 := unitMeasure.prod unitMeasure
  set K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q =>
    (if q.1 ≤ a p.1 then (1 : ℝ) else 0) * (if q.2 ≤ b p.2 then (1 : ℝ) else 0) * D p.1 p.2
  have hK_meas : Measurable (Function.uncurry K) := by
    have h1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        if z.2.1 ≤ a z.1.1 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd)
        (ha_meas.comp (measurable_fst.comp measurable_fst)))
        measurable_const measurable_const
    have h2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        if z.2.2 ≤ b z.1.2 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd)
        (hb_meas.comp (measurable_snd.comp measurable_fst)))
        measurable_const measurable_const
    have h3 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => D z.1.1 z.1.2) :=
      hD_meas.comp measurable_fst
    exact (h1.mul h2).mul h3
  have hK_int : Integrable (Function.uncurry K) (μ2.prod μ2) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    change |(if z.2.1 ≤ a z.1.1 then (1 : ℝ) else 0) *
      (if z.2.2 ≤ b z.1.2 then (1 : ℝ) else 0) * D z.1.1 z.1.2| ≤ 1
    split_ifs <;> simp [hD_le]
  have hinner : ∀ p : ℝ × ℝ, ∫ q : ℝ × ℝ, K p q ∂μ2 = a p.1 * b p.2 * D p.1 p.2 := by
    intro p
    change ∫ q : ℝ × ℝ,
      ((if q.1 ≤ a p.1 then (1 : ℝ) else 0) * (if q.2 ≤ b p.2 then (1 : ℝ) else 0)) * D p.1 p.2 ∂μ2 = _
    rw [integral_mul_const]
    have hprod : ∫ q : ℝ × ℝ,
        (if q.1 ≤ a p.1 then (1 : ℝ) else 0) * (if q.2 ≤ b p.2 then (1 : ℝ) else 0) ∂μ2 =
        (∫ s : ℝ, (if s ≤ a p.1 then (1 : ℝ) else 0) ∂unitMeasure) *
        (∫ t : ℝ, (if t ≤ b p.2 then (1 : ℝ) else 0) ∂unitMeasure) := by
      exact integral_prod_mul (fun s => if s ≤ a p.1 then (1 : ℝ) else 0)
        (fun t => if t ≤ b p.2 then (1 : ℝ) else 0)
    rw [hprod, layer_cake (a p.1) (ha_bd p.1).1 (ha_bd p.1).2,
        layer_cake (b p.2) (hb_bd p.2).1 (hb_bd p.2).2]
  have hrewrite : ∫ p : ℝ × ℝ, a p.1 * b p.2 * D p.1 p.2 ∂μ2 =
      ∫ q : ℝ × ℝ, (∫ p : ℝ × ℝ, K p q ∂μ2) ∂μ2 := by
    calc ∫ p, a p.1 * b p.2 * D p.1 p.2 ∂μ2
        = ∫ p, (∫ q, K p q ∂μ2) ∂μ2 := integral_congr_ae (Filter.Eventually.of_forall fun p => (hinner p).symm)
      _ = ∫ q, (∫ p, K p q ∂μ2) ∂μ2 := integral_integral_swap hK_int
  rw [hrewrite]
  have houter_bound : ∀ q : ℝ × ℝ, |∫ p : ℝ × ℝ, K p q ∂μ2| ≤ cutNorm D := by
    intro q
    set S : Set ℝ := {x : ℝ | q.1 ≤ a x}
    set T : Set ℝ := {y : ℝ | q.2 ≤ b y}
    have hS : MeasurableSet S := measurableSet_le measurable_const ha_meas
    have hT : MeasurableSet T := measurableSet_le measurable_const hb_meas
    have hEq : (fun p : ℝ × ℝ => K p q) = (S ×ˢ T).indicator (fun p => D p.1 p.2) := by
      ext p
      by_cases h1 : q.1 ≤ a p.1 <;> by_cases h2 : q.2 ≤ b p.2 <;>
        simp [K, S, T, Set.indicator, h1, h2]
    rw [hEq, integral_indicator (hS.prod hT)]
    exact abs_setIntegral_le_cutNorm hD_le hS hT
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ2) (C := cutNorm D)
    (f := fun q => ∫ p, K p q ∂μ2)
    (Filter.Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using houter_bound q)
  rw [Real.norm_eq_abs] at hnorm
  have hμ2 : μ2.real Set.univ = 1 := by
    rw [Measure.real, measure_univ]; simp
  rw [hμ2, mul_one] at hnorm
  exact hnorm

/-! ### Section 3: Telescoping counting lemma -/

private lemma list_prod_sub_prod {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map f).prod - (L.map g).prod =
    ∑ i : Fin L.length,
      ((L.take i.1).map f).prod * (f (L.get i) - g (L.get i)) * ((L.drop (i.1 + 1)).map g).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change (List.map f (a :: t)).prod - (List.map g (a :: t)).prod =
      ∑ i : Fin (t.length + 1),
        ((List.take i.1 (a :: t)).map f).prod *
          (f ((a :: t).get i) - g ((a :: t).get i)) *
          ((List.drop (i.1 + 1) (a :: t)).map g).prod
    rw [Fin.sum_univ_succ]
    simp only [List.map_cons, List.prod_cons, Fin.val_zero, List.take_zero, List.map_nil,
      List.prod_nil, one_mul, List.get_eq_getElem, List.getElem_cons_zero, Nat.zero_add,
      List.drop_succ_cons, List.drop_zero, Fin.val_succ, List.take_succ_cons,
      List.getElem_cons_succ]
    have hsum :
        (∑ i : Fin t.length,
          f a * ((t.take i.1).map f).prod * (f t[i.1] - g t[i.1]) * ((t.drop (i.1 + 1)).map g).prod) =
        f a * ∑ i : Fin t.length,
          ((t.take i.1).map f).prod * (f t[i.1] - g t[i.1]) * ((t.drop (i.1 + 1)).map g).prod := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [List.get_eq_getElem] at ih
    rw [hsum, ← ih]
    ring

private def splitTwoEquiv {k : ℕ} (u v : Fin k) (huv : u ≠ v) :
    (Fin k → ℝ) ≃ᵐ (ℝ × ℝ) × ({w : {w : Fin k // w ≠ u} // w.1 ≠ v} → ℝ) :=
  letI : Unique {w : Fin k // w = u} :=
    { default := ⟨u, rfl⟩, uniq := fun ⟨_, h⟩ => Subtype.ext h }
  letI : Unique {w : {w : Fin k // w ≠ u} // w.1 = v} :=
    { default := ⟨⟨v, huv.symm⟩, rfl⟩, uniq := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Subtype.ext h) }
  let e1 : (Fin k → ℝ) ≃ᵐ ({w : Fin k // w = u} → ℝ) × ({w : Fin k // w ≠ u} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) (fun w => w = u)
  let e2 : ({w : Fin k // w = u} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.piUnique (fun _ : {w : Fin k // w = u} => ℝ)
  let e3 : ({w : Fin k // w ≠ u} → ℝ) ≃ᵐ
      ({w : {w : Fin k // w ≠ u} // w.1 = v} → ℝ) × ({w : {w : Fin k // w ≠ u} // w.1 ≠ v} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {w : Fin k // w ≠ u} => ℝ) (fun w => w.1 = v)
  let e4 : ({w : {w : Fin k // w ≠ u} // w.1 = v} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.piUnique (fun _ : {w : {w : Fin k // w ≠ u} // w.1 = v} => ℝ)
  ((e1.trans (e2.prodCongr (e3.trans (e4.prodCongr (MeasurableEquiv.refl _))))).trans
    (MeasurableEquiv.prodAssoc).symm)

private lemma measurePreserving_splitTwoEquiv {k : ℕ} (u v : Fin k) (huv : u ≠ v) :
    MeasurePreserving (splitTwoEquiv u v huv)
      (Measure.pi fun _ : Fin k => unitMeasure)
      ((unitMeasure.prod unitMeasure).prod
        (Measure.pi fun _ : {w : {w : Fin k // w ≠ u} // w.1 ≠ v} => unitMeasure)) := by
  let : Unique {w : Fin k // w = u} :=
    { default := ⟨u, rfl⟩, uniq := fun ⟨_, h⟩ => Subtype.ext h }
  let : Unique {w : {w : Fin k // w ≠ u} // w.1 = v} :=
    { default := ⟨⟨v, huv.symm⟩, rfl⟩, uniq := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Subtype.ext h) }
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin k => unitMeasure) (fun w => w = u)
  have h2 := measurePreserving_piUnique (fun _ : {w : Fin k // w = u} => unitMeasure)
  have h3 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : {w : Fin k // w ≠ u} => unitMeasure) (fun w => w.1 = v)
  have h4 := measurePreserving_piUnique (fun _ : {w : {w : Fin k // w ≠ u} // w.1 = v} => unitMeasure)
  have h5 := MeasurePreserving.id (Measure.pi fun _ : {w : {w : Fin k // w ≠ u} // w.1 ≠ v} => unitMeasure)
  have h345 : MeasurePreserving
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {w : Fin k // w ≠ u} => ℝ) (fun w => w.1 = v)).trans
        ((MeasurableEquiv.piUnique (fun _ : {w : {w : Fin k // w ≠ u} // w.1 = v} => ℝ)).prodCongr
          (MeasurableEquiv.refl _)))
      (Measure.pi fun _ : {w : Fin k // w ≠ u} => unitMeasure)
      (unitMeasure.prod (Measure.pi fun _ : {w : {w : Fin k // w ≠ u} // w.1 ≠ v} => unitMeasure)) := by
    have h4' : MeasurePreserving
        (MeasurableEquiv.piUnique (fun _ : {w : {w : Fin k // w ≠ u} // w.1 = v} => ℝ))
        (@Measure.pi _ _ (Subtype.fintype (fun w : {w : Fin k // w ≠ u} => w.1 = v)) _ (fun _ => unitMeasure))
        unitMeasure := by
      convert h4
    exact (h4'.prod h5).comp h3
  have h2' : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {w : Fin k // w = u} => ℝ))
      (@Measure.pi _ _ (Subtype.fintype (fun w : Fin k => w = u)) _ (fun _ => unitMeasure))
      unitMeasure := by
    convert h2
  have h12345 := (h2'.prod h345).comp h1
  have hassoc := (measurePreserving_prodAssoc (μa := unitMeasure) (μb := unitMeasure)
    (μc := Measure.pi fun _ : {w : {w : Fin k // w ≠ u} // w.1 ≠ v} => unitMeasure)).symm
  exact hassoc.comp h12345

private lemma splitTwoEquiv_apply {k : ℕ} (u v : Fin k) (huv : u ≠ v) (x : Fin k → ℝ) :
    splitTwoEquiv u v huv x = ((x u, x v), fun w => x w.1.1) := rfl

private lemma splitTwoEquiv_symm_apply_fst {k : ℕ} (u v : Fin k) (huv : u ≠ v)
    (s t : ℝ) (z : {w : {w : Fin k // w ≠ u} // w.1 ≠ v} → ℝ) :
    (splitTwoEquiv u v huv).symm ((s, t), z) u = s := by
  have h := (splitTwoEquiv u v huv).apply_symm_apply ((s, t), z)
  rw [splitTwoEquiv_apply] at h
  exact congrArg (fun p => p.1.1) h

private lemma splitTwoEquiv_symm_apply_snd {k : ℕ} (u v : Fin k) (huv : u ≠ v)
    (s t : ℝ) (z : {w : {w : Fin k // w ≠ u} // w.1 ≠ v} → ℝ) :
    (splitTwoEquiv u v huv).symm ((s, t), z) v = t := by
  have h := (splitTwoEquiv u v huv).apply_symm_apply ((s, t), z)
  rw [splitTwoEquiv_apply] at h
  exact congrArg (fun p => p.1.2) h

private lemma splitTwoEquiv_symm_apply_other {k : ℕ} (u v : Fin k) (huv : u ≠ v)
    (s t : ℝ) (z : {w : {w : Fin k // w ≠ u} // w.1 ≠ v} → ℝ)
    (w : Fin k) (hwu : w ≠ u) (hwv : w ≠ v) :
    (splitTwoEquiv u v huv).symm ((s, t), z) w = z ⟨⟨w, hwu⟩, hwv⟩ := by
  have h := (splitTwoEquiv u v huv).apply_symm_apply ((s, t), z)
  rw [splitTwoEquiv_apply] at h
  exact congrFun (congrArg Prod.snd h) ⟨⟨w, hwu⟩, hwv⟩

private lemma abs_integral_telescope_term (H : FinGraph) {U W : ℝ → ℝ → ℝ}
    (hU : IsGraphon U) (hW : IsGraphon W)
    (L : List (Fin H.1 × Fin H.1))
    (hL_lt : ∀ e ∈ L, e.1 < e.2)
    (hL_nodup : L.Nodup)
    (i : Fin L.length) :
    |∫ x : Fin H.1 → ℝ,
      ((L.take i.1).map (fun e => if graphAdj H e.1.1 e.2.1 then U (x e.1) (x e.2) else 1 - U (x e.1) (x e.2))).prod *
      ((if graphAdj H (L.get i).1.1 (L.get i).2.1 then U (x (L.get i).1) (x (L.get i).2) else 1 - U (x (L.get i).1) (x (L.get i).2)) -
       (if graphAdj H (L.get i).1.1 (L.get i).2.1 then W (x (L.get i).1) (x (L.get i).2) else 1 - W (x (L.get i).1) (x (L.get i).2))) *
      ((L.drop (i.1 + 1)).map (fun e => if graphAdj H e.1.1 e.2.1 then W (x e.1) (x e.2) else 1 - W (x e.1) (x e.2))).prod
      ∂(Measure.pi fun _ : Fin H.1 => unitMeasure)| ≤
    cutNorm (fun x y => U x y - W x y) := by
  set u := (L.get i).1
  set v := (L.get i).2
  have huv_lt : u < v := hL_lt (L.get i) (List.get_mem L i)
  have huv : u ≠ v := ne_of_lt huv_lt
  set eSplit := splitTwoEquiv u v huv
  have hSplitMP := measurePreserving_splitTwoEquiv u v huv
  set μk := Measure.pi (fun _ : Fin H.1 => unitMeasure)
  set μ2 := unitMeasure.prod unitMeasure
  set Z := {w : {w : Fin H.1 // w ≠ u} // w.1 ≠ v} → ℝ
  set μZ : Measure Z := Measure.pi (fun _ => unitMeasure)
  have h_no_both : ∀ (e : Fin H.1 × Fin H.1), e ∈ L → e ≠ (u, v) →
      ¬((e.1 = u ∨ e.1 = v) ∧ (e.2 = u ∨ e.2 = v)) := by
    intro e he hne ⟨h1, h2⟩
    have hlt := hL_lt e he
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    · exact hne (Prod.ext h1 h2)
    · rw [h1, h2] at hlt; exact lt_irrefl _ (lt_trans hlt huv_lt)
    · rw [h1, h2] at hlt; exact lt_irrefl _ hlt
  have h_take_ne : ∀ e ∈ L.take i.1, e ∈ L ∧ e ≠ (u, v) := by
    intro e he
    rw [List.mem_iff_getElem] at he
    rcases he with ⟨j, hj, rfl⟩
    have hj' : j < min i.1 L.length := by simpa [List.length_take] using hj
    have hj_lt : j < i.1 := (lt_min_iff.mp hj').1
    have hj_L : j < L.length := lt_trans hj_lt i.2
    refine ⟨by rw [List.getElem_take]; exact List.getElem_mem hj_L, ?_⟩
    rw [List.getElem_take]
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.mp hL_nodup)
      (a₁ := ⟨j, hj_L⟩) (a₂ := i) (by simpa [u, v, List.get_eq_getElem] using heq)
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega
  have h_drop_ne : ∀ e ∈ L.drop (i.1 + 1), e ∈ L ∧ e ≠ (u, v) := by
    intro e he
    rw [List.mem_iff_getElem] at he
    rcases he with ⟨j, hj, rfl⟩
    have hj_L : i.1 + 1 + j < L.length := by
      simp only [List.length_drop] at hj; omega
    refine ⟨by rw [List.getElem_drop]; exact List.getElem_mem hj_L, ?_⟩
    rw [List.getElem_drop]
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.mp hL_nodup)
      (a₁ := ⟨i.1 + 1 + j, hj_L⟩) (a₂ := i) (by simpa [u, v, List.get_eq_getElem] using heq)
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega
  set G : (Fin H.1 → ℝ) → ℝ := fun x =>
    ((L.take i.1).map (fun e => if graphAdj H e.1.1 e.2.1 then U (x e.1) (x e.2) else 1 - U (x e.1) (x e.2))).prod *
    ((if graphAdj H u.1 v.1 then U (x u) (x v) else 1 - U (x u) (x v)) -
     (if graphAdj H u.1 v.1 then W (x u) (x v) else 1 - W (x u) (x v))) *
    ((L.drop (i.1 + 1)).map (fun e => if graphAdj H e.1.1 e.2.1 then W (x e.1) (x e.2) else 1 - W (x e.1) (x e.2))).prod
  have hList_meas : ∀ (M : List (Fin H.1 × Fin H.1)) {V : ℝ → ℝ → ℝ}, IsGraphon V →
      Measurable (fun x : Fin H.1 → ℝ =>
        (M.map (fun e => if graphAdj H e.1.1 e.2.1 then V (x e.1) (x e.2) else 1 - V (x e.1) (x e.2))).prod) := by
    intro M V hV
    induction M with
    | nil => simp [measurable_const]
    | cons e t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (edgeFactor_measurable hV e.1 e.2).mul ih
  have hG_meas : Measurable G := by
    have h1 := hList_meas (L.take i.1) hU
    have h2 := (edgeFactor_measurable hU u v).sub (edgeFactor_measurable hW u v)
    have h3 := hList_meas (L.drop (i.1 + 1)) hW
    exact (h1.mul h2).mul h3
  have hList_bd : ∀ (M : List (Fin H.1 × Fin H.1)) {V : ℝ → ℝ → ℝ}, IsGraphon V → ∀ (x : Fin H.1 → ℝ),
      0 ≤ (M.map (fun e => if graphAdj H e.1.1 e.2.1 then V (x e.1) (x e.2) else 1 - V (x e.1) (x e.2))).prod ∧
      (M.map (fun e => if graphAdj H e.1.1 e.2.1 then V (x e.1) (x e.2) else 1 - V (x e.1) (x e.2))).prod ≤ 1 := by
    intro M V hV x
    induction M with
    | nil => simp
    | cons e t ih =>
      simp only [List.map_cons, List.prod_cons]
      have he := edgeFactor_bounds hV e.1 e.2 x
      exact ⟨mul_nonneg he.1 ih.1, mul_le_one₀ he.2 ih.1 ih.2⟩
  have hG_bd : ∀ x, |G x| ≤ 1 := by
    intro x
    have h1 := hList_bd (L.take i.1) hU x
    have h3 := hList_bd (L.drop (i.1 + 1)) hW x
    have h2 : |(if graphAdj H u.1 v.1 then U (x u) (x v) else 1 - U (x u) (x v)) -
        (if graphAdj H u.1 v.1 then W (x u) (x v) else 1 - W (x u) (x v))| ≤ 1 := by
      cases graphAdj H u.1 v.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : (1 - U (x u) (x v)) - (1 - W (x u) (x v)) = -(U (x u) (x v) - W (x u) (x v)) := by ring
        rw [heq, abs_neg]
        exact graphon_sub_abs_le_one hU hW (x u) (x v)
      · simp only [↓reduceIte]
        exact graphon_sub_abs_le_one hU hW (x u) (x v)
    simp only [G, abs_mul]
    rw [abs_of_nonneg h1.1, abs_of_nonneg h3.1]
    exact mul_le_one₀ (mul_le_one₀ h1.2 (abs_nonneg _) h2) h3.1 h3.2
  have hMP_symm : MeasurePreserving eSplit.symm (μ2.prod μZ) μk := hSplitMP.symm
  have hInt_eq : ∫ x, G x ∂μk = ∫ pz : (ℝ × ℝ) × Z, G (eSplit.symm pz) ∂(μ2.prod μZ) := by
    have hmap := MeasureTheory.integral_map hMP_symm.measurable.aemeasurable
      (by rw [hMP_symm.map_eq]; exact hG_meas.aestronglyMeasurable)
    rw [hMP_symm.map_eq] at hmap
    exact hmap
  have hInt_G_prod : Integrable (fun pz : (ℝ × ℝ) × Z => G (eSplit.symm pz)) (μ2.prod μZ) := by
    refine Integrable.of_bound (hG_meas.comp eSplit.symm.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun pz => by simpa [Real.norm_eq_abs] using hG_bd (eSplit.symm pz))
  have hFubini : ∫ pz : (ℝ × ℝ) × Z, G (eSplit.symm pz) ∂(μ2.prod μZ) =
      ∫ z : Z, (∫ p : ℝ × ℝ, G (eSplit.symm (p, z)) ∂μ2) ∂μZ :=
    integral_prod_symm (fun pz => G (eSplit.symm pz)) hInt_G_prod
  change |∫ x, G x ∂μk| ≤ cutNorm (fun x y => U x y - W x y)
  rw [hInt_eq, hFubini]
  have hInner_le : ∀ z : Z, |∫ p : ℝ × ℝ, G (eSplit.symm (p, z)) ∂μ2| ≤
      cutNorm (fun x y => U x y - W x y) := by
    intro z
    set L1A := (L.take i.1).filter (fun e => decide (e.1 = u ∨ e.2 = u))
    set L1B := (L.take i.1).filter (fun e => !decide (e.1 = u ∨ e.2 = u))
    set L2A := (L.drop (i.1 + 1)).filter (fun e => decide (e.1 = u ∨ e.2 = u))
    set L2B := (L.drop (i.1 + 1)).filter (fun e => !decide (e.1 = u ∨ e.2 = u))
    set a_z : ℝ → ℝ := fun s =>
      (L1A.map (fun e => if graphAdj H e.1.1 e.2.1 then U (eSplit.symm ((s, 0), z) e.1) (eSplit.symm ((s, 0), z) e.2)
        else 1 - U (eSplit.symm ((s, 0), z) e.1) (eSplit.symm ((s, 0), z) e.2))).prod *
      (L2A.map (fun e => if graphAdj H e.1.1 e.2.1 then W (eSplit.symm ((s, 0), z) e.1) (eSplit.symm ((s, 0), z) e.2)
        else 1 - W (eSplit.symm ((s, 0), z) e.1) (eSplit.symm ((s, 0), z) e.2))).prod
    set b_z : ℝ → ℝ := fun t =>
      (L1B.map (fun e => if graphAdj H e.1.1 e.2.1 then U (eSplit.symm ((0, t), z) e.1) (eSplit.symm ((0, t), z) e.2)
        else 1 - U (eSplit.symm ((0, t), z) e.1) (eSplit.symm ((0, t), z) e.2))).prod *
      (L2B.map (fun e => if graphAdj H e.1.1 e.2.1 then W (eSplit.symm ((0, t), z) e.1) (eSplit.symm ((0, t), z) e.2)
        else 1 - W (eSplit.symm ((0, t), z) e.1) (eSplit.symm ((0, t), z) e.2))).prod
    have hfilter_prod : ∀ (M : List (Fin H.1 × Fin H.1)) (f : Fin H.1 × Fin H.1 → ℝ) (q : Fin H.1 × Fin H.1 → Bool),
        (M.map f).prod = ((M.filter q).map f).prod * ((M.filter (fun e => !q e)).map f).prod := by
      intro M f q
      induction M with
      | nil => simp
      | cons e t ih =>
        by_cases hq : q e <;> simp [hq, ih] <;> ring
    have h_eq_no_v : ∀ s t (w : Fin H.1), w ≠ v →
        eSplit.symm ((s, t), z) w = eSplit.symm ((s, 0), z) w := by
      intro s t w hwv
      by_cases hwu : w = u
      · subst hwu
        rw [splitTwoEquiv_symm_apply_fst, splitTwoEquiv_symm_apply_fst]
      · rw [splitTwoEquiv_symm_apply_other u v huv s t z w hwu hwv,
            splitTwoEquiv_symm_apply_other u v huv s 0 z w hwu hwv]
    have h_eq_no_u : ∀ s t (w : Fin H.1), w ≠ u →
        eSplit.symm ((s, t), z) w = eSplit.symm ((0, t), z) w := by
      intro s t w hwu
      by_cases hwv : w = v
      · subst hwv
        rw [splitTwoEquiv_symm_apply_snd, splitTwoEquiv_symm_apply_snd]
      · rw [splitTwoEquiv_symm_apply_other u v huv s t z w hwu hwv,
            splitTwoEquiv_symm_apply_other u v huv 0 t z w hwu hwv]
    have hG_factor : ∀ p : ℝ × ℝ,
        G (eSplit.symm (p, z)) =
          (if graphAdj H u.1 v.1 then (1 : ℝ) else -1) *
            (a_z p.1 * b_z p.2 * (U p.1 p.2 - W p.1 p.2)) := by
      intro p
      rcases p with ⟨s, t⟩
      have h1 : ((L.take i.1).map (fun e => if graphAdj H e.1.1 e.2.1 then U (eSplit.symm ((s, t), z) e.1) (eSplit.symm ((s, t), z) e.2)
          else 1 - U (eSplit.symm ((s, t), z) e.1) (eSplit.symm ((s, t), z) e.2))).prod =
          (L1A.map (fun e => if graphAdj H e.1.1 e.2.1 then U (eSplit.symm ((s, 0), z) e.1) (eSplit.symm ((s, 0), z) e.2)
            else 1 - U (eSplit.symm ((s, 0), z) e.1) (eSplit.symm ((s, 0), z) e.2))).prod *
          (L1B.map (fun e => if graphAdj H e.1.1 e.2.1 then U (eSplit.symm ((0, t), z) e.1) (eSplit.symm ((0, t), z) e.2)
            else 1 - U (eSplit.symm ((0, t), z) e.1) (eSplit.symm ((0, t), z) e.2))).prod := by
        rw [hfilter_prod (L.take i.1) _ (fun e => decide (e.1 = u ∨ e.2 = u))]
        congr 1
        · congr 1
          refine List.map_congr_left fun e he => ?_
          simp only [List.mem_filter, decide_eq_true_eq] at he
          have ⟨heL, hene⟩ := h_take_ne e he.1
          have hnb := h_no_both e heL hene
          have h1v : e.1 ≠ v := by
            intro h; rcases he.2 with h2 | h2
            · exact huv (h2.symm.trans h)
            · exact hnb ⟨Or.inr h, Or.inl h2⟩
          have h2v : e.2 ≠ v := by
            intro h; rcases he.2 with h2 | h2
            · exact hnb ⟨Or.inl h2, Or.inr h⟩
            · exact huv (h2.symm.trans h)
          rw [h_eq_no_v s t e.1 h1v, h_eq_no_v s t e.2 h2v]
        · congr 1
          refine List.map_congr_left fun e he => ?_
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at he
          rw [h_eq_no_u s t e.1 he.2.1, h_eq_no_u s t e.2 he.2.2]
      have h2 : ((L.drop (i.1 + 1)).map (fun e => if graphAdj H e.1.1 e.2.1 then W (eSplit.symm ((s, t), z) e.1) (eSplit.symm ((s, t), z) e.2)
          else 1 - W (eSplit.symm ((s, t), z) e.1) (eSplit.symm ((s, t), z) e.2))).prod =
          (L2A.map (fun e => if graphAdj H e.1.1 e.2.1 then W (eSplit.symm ((s, 0), z) e.1) (eSplit.symm ((s, 0), z) e.2)
            else 1 - W (eSplit.symm ((s, 0), z) e.1) (eSplit.symm ((s, 0), z) e.2))).prod *
          (L2B.map (fun e => if graphAdj H e.1.1 e.2.1 then W (eSplit.symm ((0, t), z) e.1) (eSplit.symm ((0, t), z) e.2)
            else 1 - W (eSplit.symm ((0, t), z) e.1) (eSplit.symm ((0, t), z) e.2))).prod := by
        rw [hfilter_prod (L.drop (i.1 + 1)) _ (fun e => decide (e.1 = u ∨ e.2 = u))]
        congr 1
        · congr 1
          refine List.map_congr_left fun e he => ?_
          simp only [List.mem_filter, decide_eq_true_eq] at he
          have ⟨heL, hene⟩ := h_drop_ne e he.1
          have hnb := h_no_both e heL hene
          have h1v : e.1 ≠ v := by
            intro h; rcases he.2 with h2 | h2
            · exact huv (h2.symm.trans h)
            · exact hnb ⟨Or.inr h, Or.inl h2⟩
          have h2v : e.2 ≠ v := by
            intro h; rcases he.2 with h2 | h2
            · exact hnb ⟨Or.inl h2, Or.inr h⟩
            · exact huv (h2.symm.trans h)
          rw [h_eq_no_v s t e.1 h1v, h_eq_no_v s t e.2 h2v]
        · congr 1
          refine List.map_congr_left fun e he => ?_
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at he
          rw [h_eq_no_u s t e.1 he.2.1, h_eq_no_u s t e.2 he.2.2]
      simp only [G]
      rw [h1, h2, splitTwoEquiv_symm_apply_fst, splitTwoEquiv_symm_apply_snd]
      cases graphAdj H u.1 v.1 <;> simp only [↓reduceIte, Bool.false_eq_true, a_z, b_z] <;> ring
    have ha_meas : Measurable a_z := by
      have harg : Measurable (fun s : ℝ => eSplit.symm ((s, (0 : ℝ)), z)) :=
        eSplit.symm.measurable.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
      exact ((hList_meas L1A hU).comp harg).mul ((hList_meas L2A hW).comp harg)
    have hb_meas : Measurable b_z := by
      have harg : Measurable (fun t : ℝ => eSplit.symm (((0 : ℝ), t), z)) :=
        eSplit.symm.measurable.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      exact ((hList_meas L1B hU).comp harg).mul ((hList_meas L2B hW).comp harg)
    have ha_bd : ∀ s, 0 ≤ a_z s ∧ a_z s ≤ 1 := by
      intro s
      have h1 := hList_bd L1A hU (eSplit.symm ((s, 0), z))
      have h2 := hList_bd L2A hW (eSplit.symm ((s, 0), z))
      exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
    have hb_bd : ∀ t, 0 ≤ b_z t ∧ b_z t ≤ 1 := by
      intro t
      have h1 := hList_bd L1B hU (eSplit.symm ((0, t), z))
      have h2 := hList_bd L2B hW (eSplit.symm ((0, t), z))
      exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
    have hEq_int : ∫ p : ℝ × ℝ, G (eSplit.symm (p, z)) ∂μ2 =
        (if graphAdj H u.1 v.1 then (1 : ℝ) else -1) *
          ∫ p : ℝ × ℝ, a_z p.1 * b_z p.2 * (U p.1 p.2 - W p.1 p.2) ∂μ2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall hG_factor)
    rw [hEq_int, abs_mul]
    have hsign : |(if graphAdj H u.1 v.1 then (1 : ℝ) else -1)| = 1 := by
      by_cases h : graphAdj H u.1 v.1 <;> simp [h]
    rw [hsign, one_mul]
    have hD_meas : Measurable (Function.uncurry (fun x y => U x y - W x y)) := hU.1.sub hW.1
    exact abs_integral_mul_le_cutNorm hD_meas (graphon_sub_abs_le_one hU hW)
      ha_meas hb_meas ha_bd hb_bd
  have hnorm := norm_integral_le_of_norm_le_const (μ := μZ) (C := cutNorm (fun x y => U x y - W x y))
    (f := fun z => ∫ p : ℝ × ℝ, G (eSplit.symm (p, z)) ∂μ2)
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hInner_le z)
  rw [Real.norm_eq_abs] at hnorm
  have hμZ : μZ.real Set.univ = 1 := by
    rw [Measure.real, measure_univ]; simp
  rw [hμZ, mul_one] at hnorm
  exact hnorm

private lemma abs_sampleProb_sub_le_cutNorm (H : FinGraph) {U W : ℝ → ℝ → ℝ}
    (hU : IsGraphon U) (hW : IsGraphon W) :
    |sampleProb H U - sampleProb H W| ≤
      ((edgePairs H.1).card : ℝ) * cutNorm (fun x y => U x y - W x y) := by
  set μk := Measure.pi (fun _ : Fin H.1 => unitMeasure)
  set L := (edgePairs H.1).toList
  have hL_len : L.length = (edgePairs H.1).card := Finset.length_toList _
  have hL_nodup : L.Nodup := Finset.nodup_toList _
  have hL_lt : ∀ e ∈ L, e.1 < e.2 := by
    intro e he
    have he' : e ∈ edgePairs H.1 := Finset.mem_toList.mp he
    exact (Finset.mem_filter.mp he').2
  set FU : (Fin H.1 → ℝ) → ℝ := fun x =>
    ∏ e ∈ edgePairs H.1, if graphAdj H e.1.1 e.2.1 then U (x e.1) (x e.2) else 1 - U (x e.1) (x e.2)
  set FW : (Fin H.1 → ℝ) → ℝ := fun x =>
    ∏ e ∈ edgePairs H.1, if graphAdj H e.1.1 e.2.1 then W (x e.1) (x e.2) else 1 - W (x e.1) (x e.2)
  have hFU_int : Integrable FU μk := by
    refine Integrable.of_bound
      (Finset.measurable_prod _ fun e _ => edgeFactor_measurable hU e.1 e.2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun e _ => (edgeFactor_bounds hU e.1 e.2 x).1)]
    exact Finset.prod_le_one (fun e _ => (edgeFactor_bounds hU e.1 e.2 x).1)
      (fun e _ => (edgeFactor_bounds hU e.1 e.2 x).2)
  have hFW_int : Integrable FW μk := by
    refine Integrable.of_bound
      (Finset.measurable_prod _ fun e _ => edgeFactor_measurable hW e.1 e.2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun e _ => (edgeFactor_bounds hW e.1 e.2 x).1)]
    exact Finset.prod_le_one (fun e _ => (edgeFactor_bounds hW e.1 e.2 x).1)
      (fun e _ => (edgeFactor_bounds hW e.1 e.2 x).2)
  change |∫ x, FU x ∂μk - ∫ x, FW x ∂μk| ≤ _
  rw [← integral_sub hFU_int hFW_int]
  set term : Fin L.length → (Fin H.1 → ℝ) → ℝ := fun i x =>
    ((L.take i.1).map (fun e => if graphAdj H e.1.1 e.2.1 then U (x e.1) (x e.2) else 1 - U (x e.1) (x e.2))).prod *
    ((if graphAdj H (L.get i).1.1 (L.get i).2.1 then U (x (L.get i).1) (x (L.get i).2) else 1 - U (x (L.get i).1) (x (L.get i).2)) -
     (if graphAdj H (L.get i).1.1 (L.get i).2.1 then W (x (L.get i).1) (x (L.get i).2) else 1 - W (x (L.get i).1) (x (L.get i).2))) *
    ((L.drop (i.1 + 1)).map (fun e => if graphAdj H e.1.1 e.2.1 then W (x e.1) (x e.2) else 1 - W (x e.1) (x e.2))).prod
  have hsub_eq : ∀ x, FU x - FW x = ∑ i : Fin L.length, term i x := by
    intro x
    have hprodU : FU x = (L.map (fun e => if graphAdj H e.1.1 e.2.1 then U (x e.1) (x e.2) else 1 - U (x e.1) (x e.2))).prod := by
      simp [FU, L]
    have hprodW : FW x = (L.map (fun e => if graphAdj H e.1.1 e.2.1 then W (x e.1) (x e.2) else 1 - W (x e.1) (x e.2))).prod := by
      simp [FW, L]
    rw [hprodU, hprodW]
    exact list_prod_sub_prod L _ _
  have hterm_int : ∀ i : Fin L.length, Integrable (term i) μk := by
    intro i
    have hList_meas : ∀ (M : List (Fin H.1 × Fin H.1)) {V : ℝ → ℝ → ℝ}, IsGraphon V →
        Measurable (fun x : Fin H.1 → ℝ =>
          (M.map (fun e => if graphAdj H e.1.1 e.2.1 then V (x e.1) (x e.2) else 1 - V (x e.1) (x e.2))).prod) := by
      intro M V hV
      induction M with
      | nil => simp [measurable_const]
      | cons e t ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (edgeFactor_measurable hV e.1 e.2).mul ih
    have hList_bd : ∀ (M : List (Fin H.1 × Fin H.1)) {V : ℝ → ℝ → ℝ}, IsGraphon V → ∀ (x : Fin H.1 → ℝ),
        0 ≤ (M.map (fun e => if graphAdj H e.1.1 e.2.1 then V (x e.1) (x e.2) else 1 - V (x e.1) (x e.2))).prod ∧
        (M.map (fun e => if graphAdj H e.1.1 e.2.1 then V (x e.1) (x e.2) else 1 - V (x e.1) (x e.2))).prod ≤ 1 := by
      intro M V hV x
      induction M with
      | nil => simp
      | cons e t ih =>
        simp only [List.map_cons, List.prod_cons]
        have he := edgeFactor_bounds hV e.1 e.2 x
        exact ⟨mul_nonneg he.1 ih.1, mul_le_one₀ he.2 ih.1 ih.2⟩
    refine Integrable.of_bound
      ((((hList_meas (L.take i.1) hU).mul
        ((edgeFactor_measurable hU (L.get i).1 (L.get i).2).sub
          (edgeFactor_measurable hW (L.get i).1 (L.get i).2))).mul
        (hList_meas (L.drop (i.1 + 1)) hW)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hList_bd (L.take i.1) hU x
    have h3 := hList_bd (L.drop (i.1 + 1)) hW x
    have h2 : |(if graphAdj H (L.get i).1.1 (L.get i).2.1 then U (x (L.get i).1) (x (L.get i).2)
        else 1 - U (x (L.get i).1) (x (L.get i).2)) -
        (if graphAdj H (L.get i).1.1 (L.get i).2.1 then W (x (L.get i).1) (x (L.get i).2)
        else 1 - W (x (L.get i).1) (x (L.get i).2))| ≤ 1 := by
      cases graphAdj H (L.get i).1.1 (L.get i).2.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : (1 - U (x (L.get i).1) (x (L.get i).2)) - (1 - W (x (L.get i).1) (x (L.get i).2)) =
            -(U (x (L.get i).1) (x (L.get i).2) - W (x (L.get i).1) (x (L.get i).2)) := by ring
        rw [heq, abs_neg]
        exact graphon_sub_abs_le_one hU hW (x (L.get i).1) (x (L.get i).2)
      · simp only [↓reduceIte]
        exact graphon_sub_abs_le_one hU hW (x (L.get i).1) (x (L.get i).2)
    simp only [term, abs_mul]
    rw [abs_of_nonneg h1.1, abs_of_nonneg h3.1]
    exact mul_le_one₀ (mul_le_one₀ h1.2 (abs_nonneg _) h2) h3.1 h3.2
  have hInt_sum : ∫ x, (FU x - FW x) ∂μk = ∑ i : Fin L.length, ∫ x, term i x ∂μk := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hterm_int i)]
    exact integral_congr_ae (Filter.Eventually.of_forall hsub_eq)
  rw [hInt_sum]
  calc |∑ i : Fin L.length, ∫ x, term i x ∂μk|
      ≤ ∑ i : Fin L.length, |∫ x, term i x ∂μk| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin L.length, cutNorm (fun x y => U x y - W x y) :=
        Finset.sum_le_sum fun i _ => abs_integral_telescope_term H hU hW L hL_lt hL_nodup i
    _ = ((edgePairs H.1).card : ℝ) * cutNorm (fun x y => U x y - W x y) := by
        simp [hL_len]

private lemma abs_sampleProb_sub_le_cutDist (H : FinGraph) {U W : ℝ → ℝ → ℝ}
    (hU : IsGraphon U) (hW : IsGraphon W) :
    |sampleProb H U - sampleProb H W| ≤ ((edgePairs H.1).card : ℝ) * cutDist U W := by
  set S := { d : ℝ | ∃ φ : ℝ → ℝ, IsMeasurePreservingBij φ ∧
    d = cutNorm (fun x y => U x y - W (φ x) (φ y)) }
  have hS_ne : S.Nonempty := by
    refine ⟨cutNorm (fun x y => U x y - W x y), id, ?_, rfl⟩
    exact ⟨Set.bijOn_id _, MeasurePreserving.id _⟩
  by_cases hC : (edgePairs H.1).card = 0
  · have hbound := abs_sampleProb_sub_le_cutNorm H hU hW
    rw [hC, Nat.cast_zero, zero_mul] at hbound ⊢
    exact hbound
  · have hC_pos : (0 : ℝ) < ((edgePairs H.1).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
    rw [← div_le_iff₀' hC_pos]
    apply le_csInf hS_ne
    rintro d ⟨φ, hφ, rfl⟩
    rw [div_le_iff₀' hC_pos]
    rw [← sampleProb_comp_eq H hW hφ]
    exact abs_sampleProb_sub_le_cutNorm H hU (graphon_comp_isGraphon hW hφ)

private lemma card_edgePairs_le (k : ℕ) : (edgePairs k).card ≤ k * (k - 1) / 2 := by
  have h2 : 2 * (edgePairs k).card ≤ k * (k - 1) := by
    have hdisj : Disjoint (edgePairs k) (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact absurd (lt_trans hp1 hp2) (lt_irrefl _)
    have hcard_swap : (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)).card = (edgePairs k).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have hsub : edgePairs k ∪ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1) ⊆
        Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2) := by
      intro p hp
      simp only [Finset.mem_union, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with h | h
      · exact ne_of_lt h
      · exact ne_of_gt h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_swap, ← two_mul] at hle
    have hoff : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)).card = k * (k - 1) := by
      have hdiag : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card = k := by
        have : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card = (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (by rw [← hp₁, ← hp₂, h])
          · intro a _
            exact ⟨(a, a), by simp, rfl⟩
        simpa using this
      have htot : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card +
          (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)).card =
          (Finset.univ : Finset (Fin k × Fin k)).card :=
        Finset.card_filter_add_card_filter_not (fun p : Fin k × Fin k => p.1 = p.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      rw [hdiag] at htot
      cases k with
      | zero => simp at htot ⊢
      | succ n =>
        simp only [Nat.add_sub_cancel]
        have : (n + 1) * (n + 1) = (n + 1) + (n + 1) * n := by ring
        omega
    omega
  omega

/-! ### Section 4: Exact rational formula for sampleProb H (stepGraphon G) -/

private def digit (m code i : ℕ) : ℕ :=
  (code / m ^ i) % m

private def checkRow (H G : FinGraph) (code u : ℕ) : ℕ → Bool
  | 0 => true
  | v + 1 => checkRow H G code u v &&
      (graphAdj H v u == graphAdj G (digit G.1 code v) (digit G.1 code u))

private def isMatchAux (H G : FinGraph) (code : ℕ) : ℕ → Bool
  | 0 => true
  | u + 1 => isMatchAux H G code u && checkRow H G code u u

private def isMatch (H G : FinGraph) (code : ℕ) : Bool :=
  isMatchAux H G code H.1

private def countUpTo (H G : FinGraph) : ℕ → ℕ
  | 0 => 0
  | c + 1 => countUpTo H G c + if isMatch H G c then 1 else 0

private def countMatches (H G : FinGraph) : ℕ :=
  countUpTo H G (G.1 ^ H.1)

private lemma checkRow_eq_true (H G : FinGraph) (code u n : ℕ) :
    checkRow H G code u n = true ↔
      ∀ v < n, graphAdj H v u = graphAdj G (digit G.1 code v) (digit G.1 code u) := by
  induction n with
  | zero => simp [checkRow]
  | succ n ih =>
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · exact h1 v hlt
      · exact h2
    · intro h
      exact ⟨fun v hv => h v (Nat.lt_succ_of_lt hv), h n (Nat.lt_succ_self n)⟩

private lemma isMatchAux_eq_true (H G : FinGraph) (code n : ℕ) :
    isMatchAux H G code n = true ↔
      ∀ u < n, ∀ v < u, graphAdj H v u = graphAdj G (digit G.1 code v) (digit G.1 code u) := by
  induction n with
  | zero => simp [isMatchAux]
  | succ n ih =>
    simp only [isMatchAux, Bool.and_eq_true, ih, checkRow_eq_true]
    constructor
    · rintro ⟨h1, h2⟩ u hu v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact h1 u hlt v hv
      · exact h2 v hv
    · intro h
      exact ⟨fun u hu v hv => h u (Nat.lt_succ_of_lt hu) v hv,
        fun v hv => h n (Nat.lt_succ_self n) v hv⟩

private lemma isMatch_eq_true (H G : FinGraph) (code : ℕ) :
    isMatch H G code = true ↔
      ∀ e ∈ edgePairs H.1,
        graphAdj H e.1.1 e.2.1 = graphAdj G (digit G.1 code e.1.1) (digit G.1 code e.2.1) := by
  rw [isMatch, isMatchAux_eq_true]
  constructor
  · intro h e he
    have hlt : e.1.1 < e.2.1 := (Finset.mem_filter.mp he).2
    exact h e.2.1 e.2.2 e.1.1 hlt
  · intro h u hu v hv
    have he : (⟨v, lt_trans hv hu⟩, ⟨u, hu⟩) ∈ edgePairs H.1 := by
      simp [edgePairs, hv]
    exact h _ he

private lemma countUpTo_eq_card (H G : FinGraph) (n : ℕ) :
    countUpTo H G n = ((Finset.range n).filter (fun c => isMatch H G c = true)).card := by
  induction n with
  | zero => simp [countUpTo]
  | succ n ih =>
    rw [countUpTo, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      simp
    · simp

private lemma base_repr_bijective (m k : ℕ) (hm : 0 < m) :
    Function.Bijective (fun c : Fin (m ^ k) =>
      (fun i : Fin k => ⟨digit m c.1 i.1, Nat.mod_lt _ hm⟩ : Fin k → Fin m)) := by
  have hcard : Fintype.card (Fin (m ^ k)) = Fintype.card (Fin k → Fin m) := by
    simp
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  intro c₁ c₂ heq
  apply Fin.ext
  have hdig : ∀ i < k, (c₁.1 / m ^ i) % m = (c₂.1 / m ^ i) % m := by
    intro i hi
    have h := congrFun heq ⟨i, hi⟩
    exact congrArg Fin.val h
  suffices ∀ n a b : ℕ, a < m ^ n → b < m ^ n →
      (∀ i < n, (a / m ^ i) % m = (b / m ^ i) % m) → a = b from
    this k c₁.1 c₂.1 c₁.2 c₂.2 hdig
  intro n
  induction n with
  | zero =>
    intro a b ha hb _
    simp at ha hb; omega
  | succ n ih =>
    intro a b ha hb hd
    have h0 : a % m = b % m := by
      have := hd 0 (Nat.zero_lt_succ n)
      simpa using this
    have hdiv : a / m = b / m := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul hm]
        simpa [pow_succ] using ha
      · rw [Nat.div_lt_iff_lt_mul hm]
        simpa [pow_succ] using hb
      · intro i hi
        have := hd (i + 1) (Nat.add_lt_add_right hi 1)
        simpa [pow_succ', Nat.div_div_eq_div_mul] using this
    have ha_eq := Nat.div_add_mod a m
    have hb_eq := Nat.div_add_mod b m
    rw [← ha_eq, ← hb_eq, hdiv, h0]

private lemma sampleProb_stepGraphon_eq (H G : FinGraph) (hm : 0 < G.1) :
    sampleProb H (stepGraphon G) =
      (((countMatches H G : ℚ) / ((G.1 ^ H.1 : ℕ) : ℚ) : ℚ) : ℝ) := by
  set k := H.1
  set m := G.1
  set μk := Measure.pi (fun _ : Fin k => unitMeasure)
  set F : (Fin k → ℝ) → ℝ := fun x =>
    ∏ e ∈ edgePairs k,
      if graphAdj H e.1.1 e.2.1 then stepGraphon G (x e.1) (x e.2)
      else 1 - stepGraphon G (x e.1) (x e.2)
  set cellSet : (Fin k → Fin m) → Set (Fin k → ℝ) := fun f =>
    Set.univ.pi (fun i => Set.Ico ((f i : ℝ) / m) (((f i : ℝ) + 1) / m))
  have hcell_meas : ∀ f, MeasurableSet (cellSet f) := fun f =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcell_disj : Pairwise (fun f₁ f₂ => Disjoint (cellSet f₁) (cellSet f₂)) := by
    intro f₁ f₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    ext i
    have h1 := hx1 i (Set.mem_univ i)
    have h2 := hx2 i (Set.mem_univ i)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlt1 : (f₁ i : ℝ) < (f₂ i : ℝ) + 1 := by
      have : (f₁ i : ℝ) / m < ((f₂ i : ℝ) + 1) / m := lt_of_le_of_lt h1.1 h2.2
      exact (div_lt_div_iff_of_pos_right hm_pos).mp this
    have hlt2 : (f₂ i : ℝ) < (f₁ i : ℝ) + 1 := by
      have : (f₂ i : ℝ) / m < ((f₁ i : ℝ) + 1) / m := lt_of_le_of_lt h2.1 h1.2
      exact (div_lt_div_iff_of_pos_right hm_pos).mp this
    have h1n : (f₁ i).1 < (f₂ i).1 + 1 := by exact_mod_cast hlt1
    have h2n : (f₂ i).1 < (f₁ i).1 + 1 := by exact_mod_cast hlt2
    omega
  have hunion_eq : (⋃ f : Fin k → Fin m, cellSet f) = Set.univ.pi (fun _ : Fin k => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_iUnion, cellSet, Set.mem_univ_pi, Set.mem_Ico]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    constructor
    · rintro ⟨f, hf⟩ i
      have hi := hf i
      have hf_le : (f i : ℝ) + 1 ≤ m := by exact_mod_cast (f i).2
      exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)) hi.1,
        lt_of_lt_of_le hi.2 ((div_le_one hm_pos).mpr hf_le)⟩
    · intro hx
      refine ⟨fun i => ⟨Int.toNat ⌊(m : ℝ) * x i⌋, ?_⟩, ?_⟩
      · have hmul_nonneg : 0 ≤ (m : ℝ) * x i := mul_nonneg (le_of_lt hm_pos) (hx i).1
        have hmul_lt : (m : ℝ) * x i < m := by
          calc (m : ℝ) * x i < (m : ℝ) * 1 := mul_lt_mul_of_pos_left (hx i).2 hm_pos
            _ = m := mul_one _
        have hfl_nonneg : (0 : ℤ) ≤ ⌊(m : ℝ) * x i⌋ := Int.floor_nonneg.mpr hmul_nonneg
        have hfl_lt : ⌊(m : ℝ) * x i⌋ < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hmul_lt)
        omega
      · intro i
        have hmul_nonneg : 0 ≤ (m : ℝ) * x i := mul_nonneg (le_of_lt hm_pos) (hx i).1
        have hfl_nonneg : (0 : ℤ) ≤ ⌊(m : ℝ) * x i⌋ := Int.floor_nonneg.mpr hmul_nonneg
        have hcast : ((Int.toNat ⌊(m : ℝ) * x i⌋ : ℕ) : ℝ) = (⌊(m : ℝ) * x i⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
        rw [hcast, div_le_iff₀ hm_pos, lt_div_iff₀ hm_pos]
        constructor
        · rw [mul_comm]; exact Int.floor_le _
        · rw [mul_comm]; exact Int.lt_floor_add_one _
  have hunion_compl_zero : μk (⋃ f : Fin k → Fin m, cellSet f)ᶜ = 0 := by
    rw [hunion_eq]
    have hmeas_union : MeasurableSet (Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hmu : μk (Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1) = 1 := by
      rw [Measure.pi_pi]
      simp [unitMeasure_Ico_zero_one]
    rw [measure_compl hmeas_union (measure_ne_top μk _), measure_univ, hmu, tsub_self]
  have hF_int : Integrable F μk := by
    have hG := stepGraphon_isGraphon G
    refine Integrable.of_bound
      (Finset.measurable_prod _ fun e _ => edgeFactor_measurable hG e.1 e.2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun e _ => (edgeFactor_bounds hG e.1 e.2 x).1)]
    exact Finset.prod_le_one (fun e _ => (edgeFactor_bounds hG e.1 e.2 x).1)
      (fun e _ => (edgeFactor_bounds hG e.1 e.2 x).2)
  have hInt_union : sampleProb H (stepGraphon G) =
      ∫ x in (⋃ f : Fin k → Fin m, cellSet f), F x ∂μk := by
    change ∫ x, F x ∂μk = _
    rw [← setIntegral_univ]
    symm
    refine setIntegral_congr_set ?_
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    rw [Set.sdiff_eq_compl_inter, Set.inter_univ]
    exact hunion_compl_zero
  have hInt_sum : ∫ x in (⋃ f : Fin k → Fin m, cellSet f), F x ∂μk =
      ∑ f : Fin k → Fin m, ∫ x in cellSet f, F x ∂μk := by
    have hbi : (⋃ f : Fin k → Fin m, cellSet f) =
        ⋃ f ∈ (Finset.univ : Finset (Fin k → Fin m)), cellSet f := by simp
    rw [hbi]
    exact integral_biUnion_finset Finset.univ (fun f _ => hcell_meas f)
      (fun f₁ _ f₂ _ hne => hcell_disj hne) (fun f _ => hF_int.integrableOn)
  have hF_on_cell : ∀ (f : Fin k → Fin m) (x : Fin k → ℝ), x ∈ cellSet f →
      F x = if (∀ e ∈ edgePairs k, graphAdj H e.1.1 e.2.1 = graphAdj G (f e.1).1 (f e.2).1) then 1 else 0 := by
    intro f x hx
    have hcell_val : ∀ i : Fin k, Int.toNat ⌊(G.1 : ℝ) * x i⌋ = (f i).1 := by
      intro i
      have hi := hx i (Set.mem_univ i)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h1 : ((f i).1 : ℝ) ≤ (m : ℝ) * x i := by
        rw [mul_comm]; exact (div_le_iff₀ hm_pos).mp hi.1
      have h2 : (m : ℝ) * x i < ((f i).1 : ℝ) + 1 := by
        rw [mul_comm]; exact (lt_div_iff₀ hm_pos).mp hi.2
      have hfl : ⌊(m : ℝ) * x i⌋ = ((f i).1 : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      change Int.toNat ⌊(m : ℝ) * x i⌋ = (f i).1
      rw [hfl]
      exact Int.toNat_natCast _
    have hterm_eq : ∀ e ∈ edgePairs k,
        (if graphAdj H e.1.1 e.2.1 then stepGraphon G (x e.1) (x e.2)
         else 1 - stepGraphon G (x e.1) (x e.2)) =
        if graphAdj H e.1.1 e.2.1 = graphAdj G (f e.1).1 (f e.2).1 then (1 : ℝ) else 0 := by
      intro e _
      rw [stepGraphon, hcell_val e.1, hcell_val e.2]
      cases graphAdj H e.1.1 e.2.1 <;> cases graphAdj G (f e.1).1 (f e.2).1 <;> norm_num
    simp only [F]
    rw [Finset.prod_congr rfl hterm_eq]
    by_cases hall : ∀ e ∈ edgePairs k, graphAdj H e.1.1 e.2.1 = graphAdj G (f e.1).1 (f e.2).1
    · rw [if_pos hall]
      exact Finset.prod_eq_one fun e he => by simp [hall e he]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨e, he, hne⟩
      exact Finset.prod_eq_zero he (by simp [hne])
  have hcell_vol : ∀ f : Fin k → Fin m, (μk (cellSet f)).toReal = (1 / (m : ℝ)) ^ k := by
    intro f
    rw [Measure.pi_pi]
    have hprod : (∏ i : Fin k, unitMeasure (Set.Ico ((f i : ℝ) / m) (((f i : ℝ) + 1) / m))) =
        ENNReal.ofReal ((1 / (m : ℝ)) ^ k) := by
      have h1 : ∀ i : Fin k, unitMeasure (Set.Ico ((f i : ℝ) / m) (((f i : ℝ) + 1) / m)) =
          ENNReal.ofReal (1 / (m : ℝ)) := fun i => unitMeasure_Ico_sub m (f i).1 hm (f i).2
      simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by positivity)]
    rw [hprod, ENNReal.toReal_ofReal (by positivity)]
  have hInt_cell : ∀ f : Fin k → Fin m,
      ∫ x in cellSet f, F x ∂μk =
        (if (∀ e ∈ edgePairs k, graphAdj H e.1.1 e.2.1 = graphAdj G (f e.1).1 (f e.2).1) then (1 : ℝ) else 0) *
          (1 / (m : ℝ)) ^ k := by
    intro f
    rw [setIntegral_congr_fun (hcell_meas f) (hF_on_cell f), setIntegral_const, smul_eq_mul,
      Measure.real, hcell_vol f, mul_comm]
  rw [hInt_union, hInt_sum]
  simp_rw [hInt_cell, ← Finset.sum_mul]
  have hsum_eq :
      (∑ f : Fin k → Fin m,
        if (∀ e ∈ edgePairs k, graphAdj H e.1.1 e.2.1 = graphAdj G (f e.1).1 (f e.2).1) then (1 : ℝ) else 0) =
      (countMatches H G : ℝ) := by
    have hcard_eq :
        (Finset.univ.filter (fun f : Fin k → Fin m =>
          ∀ e ∈ edgePairs k, graphAdj H e.1.1 e.2.1 = graphAdj G (f e.1).1 (f e.2).1)).card =
        countMatches H G := by
      rw [countMatches, countUpTo_eq_card]
      have hbij := base_repr_bijective m k hm
      symm
      refine Finset.card_bij
        (fun c hc => (fun i : Fin k => ⟨digit m c i.1, Nat.mod_lt _ hm⟩ : Fin k → Fin m)) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hc ⊢
        exact (isMatch_eq_true H G c).mp hc.2
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hc₁ hc₂
        have hinj := hbij.1 (a₁ := ⟨c₁, hc₁.1⟩) (a₂ := ⟨c₂, hc₂.1⟩) heq
        exact congrArg Fin.val hinj
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rcases hbij.2 f with ⟨⟨c, hc⟩, hcf⟩
        refine ⟨c, ?_, hcf⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hc, (isMatch_eq_true H G c).mpr ?_⟩
        intro e he
        have h1 : digit m c e.1.1 = (f e.1).1 := congrArg Fin.val (congrFun hcf e.1)
        have h2 : digit m c e.2.1 = (f e.2).1 := congrArg Fin.val (congrFun hcf e.2)
        rw [h1, h2]
        exact hf e he
    rw [← hcard_eq]
    simp
  rw [hsum_eq]
  push_cast
  rw [one_div, inv_pow, div_eq_mul_inv]

/-! ### Section 5: Computability lemmas -/

private lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.nat_rec (f := fun _ : ℕ => (1 : ℕ))
    (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  refine h.of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ n ih => simpa [pow_succ] using congrArg (· * a) ih

private lemma primrec_nat_gcd : Primrec₂ Nat.gcd := by
  have hfg : Primrec₂ (fun a b : ℕ => Nat.findGreatest (fun d => d ∣ a ∧ d ∣ b) a) := by
    have hpred : PrimrecRel (fun (p : ℕ × ℕ) (d : ℕ) => d ∣ p.1 ∧ d ∣ p.2) := by
      have hd1 : PrimrecRel (fun (p : ℕ × ℕ) (d : ℕ) => p.1 % d = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
      have hd2 : PrimrecRel (fun (p : ℕ × ℕ) (d : ℕ) => p.2 % d = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
      exact (hd1.and hd2).of_eq fun ⟨p, d⟩ => by
        simp [Nat.dvd_iff_mod_eq_zero]
    exact Primrec.nat_findGreatest Primrec.fst hpred
  have h1 : Primrec₂ (fun a b : ℕ =>
      if a = 0 then b else if b = 0 then a else Nat.findGreatest (fun d => d ∣ a ∧ d ∣ b) a) := by
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.snd ?_
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst hfg
  refine h1.of_eq fun a b => ?_
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte]
      symm
      apply le_antisymm
      · exact Nat.le_findGreatest (Nat.gcd_le_left b (Nat.pos_of_ne_zero ha))
          ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩
      · have hspec := Nat.findGreatest_spec (m := 1) (n := a) (P := fun d => d ∣ a ∧ d ∣ b)
          (Nat.pos_of_ne_zero ha) ⟨one_dvd a, one_dvd b⟩
        exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha))
          (Nat.dvd_gcd hspec.1 hspec.2)

private lemma primrec_nat_pair : Primrec₂ Nat.pair := by
  have h : Primrec (fun p : ℕ × ℕ => Encodable.encode p) := Primrec.encode
  exact h

private lemma encode_int_natCast (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  rfl

private lemma ofNat_int_natAbs (n : ℕ) : (Denumerable.ofNat ℤ n).natAbs = (n + 1) / 2 := by
  have h1 : Denumerable.ofNat ℤ n = Equiv.intEquivNat.symm n := rfl
  rw [h1]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h2 : Equiv.intEquivNat.symm (2 * k) = (k : ℤ) := by
      apply Equiv.intEquivNat.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h2]; omega
  · have h2 : Equiv.intEquivNat.symm (2 * k + 1) = Int.negSucc k := by
      apply Equiv.intEquivNat.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h2]; simp; omega

private lemma rat_encode_eq (q : ℚ) :
    @Encodable.encode ℚ Rat.instEncodable q = Nat.pair (Encodable.encode q.num) q.den := rfl

private lemma mem_range_rat_encode_iff (k : ℕ) :
    k ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) ↔
      0 < k.unpair.2 ∧ Nat.gcd ((k.unpair.1 + 1) / 2) k.unpair.2 = 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [rat_encode_eq, Nat.unpair_pair]
    refine ⟨q.pos, ?_⟩
    have hof : Denumerable.ofNat ℤ (Encodable.encode q.num) = q.num :=
      Equiv.symm_apply_apply Equiv.intEquivNat q.num
    have h := ofNat_int_natAbs (Encodable.encode q.num)
    rw [hof] at h
    rw [← h]
    exact q.reduced
  · rintro ⟨hpos, hcop⟩
    set n : ℤ := Denumerable.ofNat ℤ k.unpair.1
    have hred : n.natAbs.Coprime k.unpair.2 := by
      rw [Nat.Coprime, ofNat_int_natAbs]; exact hcop
    refine ⟨⟨n, k.unpair.2, Nat.pos_iff_ne_zero.mp hpos, hred⟩, ?_⟩
    rw [rat_encode_eq]
    have hnum : Encodable.encode n = k.unpair.1 :=
      Equiv.apply_symm_apply Equiv.intEquivNat k.unpair.1
    rw [hnum, Nat.pair_unpair]

private lemma primrec_nat_div_rat : Primrec₂ (fun (a b : ℕ) => (a : ℚ) / (b : ℚ)) := by
  rw [Primrec₂, ← Primrec.encode_iff]
  have hvalid : PrimrecPred (fun k : ℕ =>
      0 < k.unpair.2 ∧ Nat.gcd ((k.unpair.1 + 1) / 2) k.unpair.2 = 1) := by
    have h1 : PrimrecPred (fun k : ℕ => 0 < k.unpair.2) :=
      Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.unpair)
    have h2 : PrimrecPred (fun k : ℕ => Nat.gcd ((k.unpair.1 + 1) / 2) k.unpair.2 = 1) :=
      Primrec.eq.comp
        (primrec_nat_gcd.comp
          (Primrec.nat_div.comp
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
            (Primrec.const 2))
          (Primrec.snd.comp Primrec.unpair))
        (Primrec.const 1)
    exact h1.and h2
  have hcount : Primrec (fun x : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (0 : ℕ)
        (fun k IH => IH + if 0 < k.unpair.2 ∧ Nat.gcd ((k.unpair.1 + 1) / 2) k.unpair.2 = 1 then 1 else 0) x) := by
    apply Primrec.nat_rec₁ 0
    refine Primrec.nat_add.comp Primrec.snd ?_
    exact Primrec.ite (hvalid.comp Primrec.fst) (Primrec.const 1) (Primrec.const 0)
  have hcode : Primrec (fun p : ℕ × ℕ =>
      if p.2 = 0 then Nat.pair 0 1
      else Nat.pair (2 * (p.1 / Nat.gcd p.1 p.2)) (p.2 / Nat.gcd p.1 p.2)) := by
    refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (Nat.pair 0 1)) ?_
    exact primrec_nat_pair.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_div.comp Primrec.fst (primrec_nat_gcd.comp Primrec.fst Primrec.snd)))
      (Primrec.nat_div.comp Primrec.snd (primrec_nat_gcd.comp Primrec.fst Primrec.snd))
  refine (hcount.comp hcode).of_eq fun p => ?_
  have hcount_eq : ∀ x : ℕ,
      Nat.rec (motive := fun _ => ℕ) (0 : ℕ)
        (fun k IH => IH + if 0 < k.unpair.2 ∧ Nat.gcd ((k.unpair.1 + 1) / 2) k.unpair.2 = 1 then 1 else 0) x =
      (List.range x).countP (fun k =>
        @decide (k ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
          (@Encodable.decidableRangeEncode ℚ Rat.instEncodable k)) := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, ← ih]
      by_cases h : 0 < x.unpair.2 ∧ Nat.gcd ((x.unpair.1 + 1) / 2) x.unpair.2 = 1
      · have h' : x ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) :=
          (mem_range_rat_encode_iff x).mpr h
        simp [h, h']
      · have h' : x ∉ Set.range (@Encodable.encode ℚ Rat.instEncodable) :=
          mt (mem_range_rat_encode_iff x).mp h
        simp [h, h']
  have hcode_eq :
      (if p.2 = 0 then Nat.pair 0 1
       else Nat.pair (2 * (p.1 / Nat.gcd p.1 p.2)) (p.2 / Nat.gcd p.1 p.2)) =
      @Encodable.encode ℚ Rat.instEncodable ((p.1 : ℚ) / (p.2 : ℚ)) := by
    rcases p with ⟨a, b⟩
    dsimp only
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, Nat.cast_zero, div_zero, rat_encode_eq, Rat.zero_num, Rat.zero_den]
      have h0 : Encodable.encode (0 : ℤ) = 0 := by
        simpa using encode_int_natCast 0
      rw [h0]
    · simp only [hb, ↓reduceIte]
      rw [rat_encode_eq]
      set g := Nat.gcd a b
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
      have hb_div_pos : 0 < b / g := Nat.div_pos (Nat.gcd_le_right a (Nat.pos_of_ne_zero hb)) hg_pos
      have hcop : (a / g).Coprime (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hcop_int : ((a / g : ℕ) : ℤ).natAbs.Coprime (b / g) := by
        simpa only [Int.natAbs_natCast] using hcop
      let q : ℚ := ⟨((a / g : ℕ) : ℤ), b / g, Nat.pos_iff_ne_zero.mp hb_div_pos, hcop_int⟩
      have hq : (a : ℚ) / (b : ℚ) = q := by
        have h1 : (a : ℚ) / (b : ℚ) = ((a / g : ℕ) : ℚ) / ((b / g : ℕ) : ℚ) := by
          have ha_eq : (a : ℚ) = ((a / g : ℕ) : ℚ) * (g : ℚ) := by
            exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
          have hb_eq : (b : ℚ) = ((b / g : ℕ) : ℚ) * (g : ℚ) := by
            exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
          have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hg_pos)
          rw [ha_eq, hb_eq, mul_div_mul_right _ _ hg_ne]
        rw [h1]
        have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
        rw [← hq_eq]
        dsimp only [q]
        rw [Int.cast_natCast]
      rw [hq]
      change Nat.pair (2 * (a / g)) (b / g) = Nat.pair (Encodable.encode ((a / g : ℕ) : ℤ)) (b / g)
      rw [encode_int_natCast]
  rw [hcount_eq, hcode_eq]
  rfl

private lemma primrec_list_mem_pair :
    Primrec (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => decide (p.1 ∈ p.2)) := by
  have h : Primrec (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      List.foldl (fun (acc : Bool) (b : ℕ × ℕ) =>
        if acc = true then true else if b = p.1 then true else false) false p.2) := by
    have hh : Primrec₂ (fun (p : (ℕ × ℕ) × List (ℕ × ℕ)) (s : Bool × (ℕ × ℕ)) =>
        if s.1 = true then true else if s.2 = p.1 then true else false) := by
      refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const true) ?_
      exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
        (Primrec.const true) (Primrec.const false)
    exact Primrec.list_foldl (α := (ℕ × ℕ) × List (ℕ × ℕ)) (β := ℕ × ℕ) (σ := Bool)
      Primrec.snd (Primrec.const false) hh
  refine h.of_eq fun ⟨x, l⟩ => ?_
  have hfold : ∀ (init : Bool) (l : List (ℕ × ℕ)),
      List.foldl (fun acc b => if acc = true then true else if b = x then true else false) init l =
      (init || decide (x ∈ l)) := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases init with
      | true => simp
      | false =>
        by_cases hax : a = x
        · simp [hax]
        · have hxne : x ≠ a := Ne.symm hax
          simp [hax, hxne]
  simpa using hfold false l

private lemma primrec_graphAdj :
    Primrec (fun p : FinGraph × ℕ × ℕ => graphAdj p.1 p.2.1 p.2.2) := by
  have hne : PrimrecPred (fun p : FinGraph × ℕ × ℕ => p.2.1 ≠ p.2.2) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).not
  have hlt1 : PrimrecPred (fun p : FinGraph × ℕ × ℕ => p.2.1 < p.1.1) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hlt2 : PrimrecPred (fun p : FinGraph × ℕ × ℕ => p.2.2 < p.1.1) :=
    Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hmem1 : PrimrecPred (fun p : FinGraph × ℕ × ℕ => (p.2.1, p.2.2) ∈ p.1.2) := by
    have hpair : Primrec (fun p : FinGraph × ℕ × ℕ => (p.2, p.1.2)) :=
      Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)
    have h := Primrec.eq.comp (primrec_list_mem_pair.comp hpair) (Primrec.const true)
    exact h.of_eq fun p => by simp
  have hmem2 : PrimrecPred (fun p : FinGraph × ℕ × ℕ => (p.2.2, p.2.1) ∈ p.1.2) := by
    have hpair : Primrec (fun p : FinGraph × ℕ × ℕ => ((p.2.2, p.2.1), p.1.2)) :=
      Primrec.pair
        (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)
    have h := Primrec.eq.comp (primrec_list_mem_pair.comp hpair) (Primrec.const true)
    exact h.of_eq fun p => by simp
  have hall : PrimrecPred (fun p : FinGraph × ℕ × ℕ =>
      p.2.1 ≠ p.2.2 ∧ p.2.1 < p.1.1 ∧ p.2.2 < p.1.1 ∧ ((p.2.1, p.2.2) ∈ p.1.2 ∨ (p.2.2, p.2.1) ∈ p.1.2)) :=
    hne.and (hlt1.and (hlt2.and (hmem1.or hmem2)))
  exact (Primrec.ite hall (Primrec.const true) (Primrec.const false)).of_eq fun p => by
    simp [graphAdj]

private lemma primrec_digit : Primrec (fun p : ℕ × ℕ × ℕ => digit p.1 p.2.1 p.2.2) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd)
      (primrec_nat_pow.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
    Primrec.fst

private lemma primrec_bool_and : Primrec₂ (fun a b : Bool => a && b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    Primrec.snd (Primrec.const false)).of_eq fun ⟨a, b⟩ => by cases a <;> simp

private lemma primrec_bool_beq : Primrec₂ (fun a b : Bool => a == b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd)
    (Primrec.const true) (Primrec.const false)).of_eq fun ⟨a, b⟩ => by cases a <;> cases b <;> simp

private lemma primrec_checkRow :
    Primrec₂ (fun (a : (FinGraph × FinGraph) × ℕ × ℕ) (n : ℕ) =>
      checkRow a.1.1 a.1.2 a.2.1 a.2.2 n) := by
  have hg : Primrec₂ (fun (a : (FinGraph × FinGraph) × ℕ × ℕ) (s : ℕ × Bool) =>
      s.2 && (graphAdj a.1.1 s.1 a.2.2 ==
        graphAdj a.1.2 (digit a.1.2.1 a.2.1 s.1) (digit a.1.2.1 a.2.1 a.2.2))) := by
    have hH : Primrec (fun x : ((FinGraph × FinGraph) × ℕ × ℕ) × (ℕ × Bool) => x.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hG : Primrec (fun x : ((FinGraph × FinGraph) × ℕ × ℕ) × (ℕ × Bool) => x.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hcode : Primrec (fun x : ((FinGraph × FinGraph) × ℕ × ℕ) × (ℕ × Bool) => x.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hu : Primrec (fun x : ((FinGraph × FinGraph) × ℕ × ℕ) × (ℕ × Bool) => x.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hv : Primrec (fun x : ((FinGraph × FinGraph) × ℕ × ℕ) × (ℕ × Bool) => x.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hIH : Primrec (fun x : ((FinGraph × FinGraph) × ℕ × ℕ) × (ℕ × Bool) => x.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hadjH := primrec_graphAdj.comp (hH.pair (hv.pair hu))
    have hdv := primrec_digit.comp ((Primrec.fst.comp hG).pair (hcode.pair hv))
    have hdu := primrec_digit.comp ((Primrec.fst.comp hG).pair (hcode.pair hu))
    have hadjG := primrec_graphAdj.comp (hG.pair (hdv.pair hdu))
    exact primrec_bool_and.comp hIH (primrec_bool_beq.comp hadjH hadjG)
  have h := Primrec.nat_rec (Primrec.const true) hg
  refine h.of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [checkRow, ih]

private lemma primrec_isMatchAux :
    Primrec₂ (fun (a : (FinGraph × FinGraph) × ℕ) (n : ℕ) =>
      isMatchAux a.1.1 a.1.2 a.2 n) := by
  have hg : Primrec₂ (fun (a : (FinGraph × FinGraph) × ℕ) (s : ℕ × Bool) =>
      s.2 && checkRow a.1.1 a.1.2 a.2 s.1 s.1) := by
    have hHG : Primrec (fun x : ((FinGraph × FinGraph) × ℕ) × (ℕ × Bool) => x.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hcode : Primrec (fun x : ((FinGraph × FinGraph) × ℕ) × (ℕ × Bool) => x.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hu : Primrec (fun x : ((FinGraph × FinGraph) × ℕ) × (ℕ × Bool) => x.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hIH : Primrec (fun x : ((FinGraph × FinGraph) × ℕ) × (ℕ × Bool) => x.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hcr := primrec_checkRow.comp (hHG.pair (hcode.pair hu)) hu
    exact primrec_bool_and.comp hIH hcr
  have h := Primrec.nat_rec (Primrec.const true) hg
  refine h.of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [isMatchAux, ih]

private lemma primrec_isMatch :
    Primrec (fun p : (FinGraph × FinGraph) × ℕ => isMatch p.1.1 p.1.2 p.2) :=
  primrec_isMatchAux.comp Primrec.id (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))

private lemma primrec_countUpTo :
    Primrec₂ (fun (a : FinGraph × FinGraph) (n : ℕ) => countUpTo a.1 a.2 n) := by
  have hg : Primrec₂ (fun (a : FinGraph × FinGraph) (s : ℕ × ℕ) =>
      s.2 + if isMatch a.1 a.2 s.1 = true then 1 else 0) := by
    refine Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) ?_
    refine Primrec.ite
      (Primrec.eq.comp (primrec_isMatch.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  have h := Primrec.nat_rec (Primrec.const 0) hg
  refine h.of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [countUpTo, ih]

private lemma primrec_countMatches : Primrec₂ countMatches :=
  primrec_countUpTo.comp Primrec.id
    (primrec_nat_pow.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))

end Mo470307Proof

theorem OMA.solution : type_of% @OMA.S_mo_470307.main := by
  intro G N W hG_pos hG_comp hN_comp hCauchy hW hLim
  let C_fn : OMA.S_mo_470307.FinGraph → ℕ := fun H => max 1 (H.1 * (H.1 - 1) / 2)
  let eps_fn : OMA.S_mo_470307.FinGraph → ℕ → ℚ := fun H r =>
    (1 : ℚ) / (((C_fn H * 2 ^ (r + 1)) : ℕ) : ℚ)
  let idx_fn : OMA.S_mo_470307.FinGraph → ℕ → ℕ := fun H r => N (eps_fn H r) + 1
  let approx : OMA.S_mo_470307.FinGraph → ℕ → ℚ := fun H r =>
    let Gn := G (idx_fn H r)
    (Mo470307Proof.countMatches H Gn : ℚ) / ((Gn.1 ^ H.1 : ℕ) : ℚ)
  refine ⟨approx, ?_, ?_⟩
  · have hC_prim : Primrec C_fn := by
      have htri : Primrec (fun H : OMA.S_mo_470307.FinGraph => H.1 * (H.1 - 1) / 2) :=
        Primrec.nat_div.comp
          (Primrec.nat_mul.comp Primrec.fst
            (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
          (Primrec.const 2)
      refine (Primrec.ite (Primrec.nat_lt.comp htri (Primrec.const 1))
        (Primrec.const 1) htri).of_eq fun H => ?_
      change (if H.1 * (H.1 - 1) / 2 < 1 then 1 else H.1 * (H.1 - 1) / 2) = max 1 (H.1 * (H.1 - 1) / 2)
      split_ifs <;> omega
    have hden_prim : Primrec₂ (fun (H : OMA.S_mo_470307.FinGraph) (r : ℕ) => C_fn H * 2 ^ (r + 1)) :=
      Primrec.nat_mul.comp (hC_prim.comp Primrec.fst)
        (Mo470307Proof.primrec_nat_pow.comp (Primrec.const 2)
          (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    have heps_prim : Primrec₂ eps_fn :=
      (Mo470307Proof.primrec_nat_div_rat.comp (Primrec.const 1) hden_prim).of_eq fun p => by
        simp [eps_fn]
    have hidx_comp : Computable₂ idx_fn :=
      (Primrec.nat_add.to_comp).comp (hN_comp.comp heps_prim.to_comp) (Computable.const 1)
    have hGn_comp : Computable₂ (fun H r => G (idx_fn H r)) :=
      hG_comp.comp hidx_comp
    have hnum_comp : Computable₂ (fun H r => Mo470307Proof.countMatches H (G (idx_fn H r))) :=
      Mo470307Proof.primrec_countMatches.to_comp.comp Computable.fst hGn_comp
    have hpow_comp : Computable₂ (fun H r => (G (idx_fn H r)).1 ^ H.1) :=
      Mo470307Proof.primrec_nat_pow.to_comp.comp
        ((Primrec.fst.to_comp).comp hGn_comp)
        ((Primrec.fst.to_comp).comp Computable.fst)
    exact Mo470307Proof.primrec_nat_div_rat.to_comp.comp hnum_comp hpow_comp
  · intro H r
    set C := C_fn H
    have hC_ge_one : 1 ≤ C := le_max_left _ _
    have hC_ge_card : (OMA.S_mo_470307.edgePairs H.1).card ≤ C :=
      le_trans (Mo470307Proof.card_edgePairs_le H.1) (le_max_right _ _)
    set denom : ℕ := C * 2 ^ (r + 1)
    have hdenom_pos : 0 < denom := Nat.mul_pos (by omega) (by positivity)
    set eps : ℚ := eps_fn H r
    have heps_pos : (0 : ℚ) < eps := by
      simp only [eps, eps_fn]
      exact div_pos zero_lt_one (Nat.cast_pos.mpr hdenom_pos)
    set n := idx_fn H r
    have hn_gt : N eps < n := Nat.lt_succ_self (N eps)
    have happrox_eq : ((approx H r : ℚ) : ℝ) =
        OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G n)) := by
      exact (Mo470307Proof.sampleProb_stepGraphon_eq H (G n) (hG_pos n)).symm
    rw [happrox_eq]
    have hle_half :
        |OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G n)) -
          OMA.S_mo_470307.sampleProb H W| ≤ (1 / 2 : ℝ) ^ (r + 1) := by
      have hev : ∀ᶠ m in Filter.atTop,
          |OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G n)) -
            OMA.S_mo_470307.sampleProb H W| ≤
          (1 / 2 : ℝ) ^ (r + 1) +
            ((OMA.S_mo_470307.edgePairs H.1).card : ℝ) *
              OMA.S_mo_470307.cutDist (OMA.S_mo_470307.stepGraphon (G m)) W := by
        filter_upwards [Filter.eventually_gt_atTop (N eps)] with m hm
        have hGn := Mo470307Proof.stepGraphon_isGraphon (G n)
        have hGm := Mo470307Proof.stepGraphon_isGraphon (G m)
        have h1 := Mo470307Proof.abs_sampleProb_sub_le_cutDist H hGn hGm
        have h2 := Mo470307Proof.abs_sampleProb_sub_le_cutDist H hGm hW
        have hcau := hCauchy eps heps_pos n m hn_gt hm
        have h1' : |OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G n)) -
            OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G m))| ≤ (1 / 2 : ℝ) ^ (r + 1) := by
          have hC_real : ((OMA.S_mo_470307.edgePairs H.1).card : ℝ) ≤ (C : ℝ) := by
            exact_mod_cast hC_ge_card
          have heps_real : (eps : ℝ) = 1 / ((C : ℝ) * (2 : ℝ) ^ (r + 1)) := by
            simp [eps, eps_fn, C]
          have hC_pos_r : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
          calc |OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G n)) -
                OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G m))|
              ≤ ((OMA.S_mo_470307.edgePairs H.1).card : ℝ) *
                  OMA.S_mo_470307.cutDist (OMA.S_mo_470307.stepGraphon (G n))
                    (OMA.S_mo_470307.stepGraphon (G m)) := h1
            _ ≤ ((OMA.S_mo_470307.edgePairs H.1).card : ℝ) * (eps : ℝ) := by
                exact mul_le_mul_of_nonneg_left (le_of_lt hcau) (Nat.cast_nonneg _)
            _ ≤ (C : ℝ) * (eps : ℝ) := by
                exact mul_le_mul_of_nonneg_right hC_real (by exact_mod_cast le_of_lt heps_pos)
            _ = (1 / 2 : ℝ) ^ (r + 1) := by
                rw [heps_real]
                field_simp
                rw [← mul_pow]
                norm_num
        calc |OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G n)) -
              OMA.S_mo_470307.sampleProb H W|
            ≤ |OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G n)) -
                OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G m))| +
              |OMA.S_mo_470307.sampleProb H (OMA.S_mo_470307.stepGraphon (G m)) -
                OMA.S_mo_470307.sampleProb H W| := abs_sub_le _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (r + 1) +
              ((OMA.S_mo_470307.edgePairs H.1).card : ℝ) *
                OMA.S_mo_470307.cutDist (OMA.S_mo_470307.stepGraphon (G m)) W :=
              add_le_add h1' h2
      have htend : Filter.Tendsto
          (fun m => (1 / 2 : ℝ) ^ (r + 1) +
            ((OMA.S_mo_470307.edgePairs H.1).card : ℝ) *
              OMA.S_mo_470307.cutDist (OMA.S_mo_470307.stepGraphon (G m)) W)
          Filter.atTop (nhds ((1 / 2 : ℝ) ^ (r + 1))) := by
        have hmul := hLim.const_mul ((OMA.S_mo_470307.edgePairs H.1).card : ℝ)
        simpa using hmul.const_add ((1 / 2 : ℝ) ^ (r + 1))
      exact ge_of_tendsto htend hev
    refine lt_of_le_of_lt hle_half ?_
    rw [pow_succ]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
    linarith
