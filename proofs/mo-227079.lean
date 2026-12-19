import OMAStatements.S_mo_227079

open scoped BigOperators unitInterval

namespace OMA.MO227079

abbrev SupportedRealization {n : ℕ} (C : Set (Finset (Fin n))) : Type :=
  {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ C, ∀ i, x i ≠ 0 → i ∈ s}

abbrev coordinatePuncture {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n) : Type :=
  {x : SupportedRealization C // x.val v < 1}

noncomputable def normalize {n : ℕ} (v : Fin n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i = v then 0 else x i / (1 - x v)

theorem normalize_mem {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n)
    (x : coordinatePuncture C v) :
    (∀ i, 0 ≤ normalize v x.val.val i) ∧
      (∑ i, normalize v x.val.val i) = 1 ∧
      ∃ s ∈ C, ∀ i, normalize v x.val.val i ≠ 0 → i ∈ s := by
  have hsum : ∑ i ∈ Finset.univ.erase v, x.val.val i = 1 - x.val.val v := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) x.val.val
      (Finset.mem_univ v)
    rw [x.val.property.2.1] at h
    linarith
  have den : 0 < 1 - x.val.val v := sub_pos.mpr x.property
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = v
    · simp [normalize, hi]
    · simp [normalize, hi, div_nonneg (x.val.property.1 i) den.le]
  · have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (normalize v x.val.val)
      (Finset.mem_univ v)
    rw [show normalize v x.val.val v = 0 by simp [normalize], add_zero] at h
    rw [← h]
    calc
      (∑ i ∈ Finset.univ.erase v, normalize v x.val.val i) =
          ∑ i ∈ Finset.univ.erase v, x.val.val i / (1 - x.val.val v) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [normalize, (Finset.mem_erase.mp hi).1]
      _ = 1 := by rw [← Finset.sum_div, hsum, div_self den.ne']
  · rcases x.val.property.2.2 with ⟨s, hs, hsx⟩
    exact ⟨s, hs, fun i hi => hsx i (fun hz => hi (by simp [normalize, hz]))⟩

theorem continuous_normalize {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n) :
    Continuous (fun x : coordinatePuncture C v => normalize v x.val.val) := by
  have coord (i : Fin n) : Continuous (fun x : coordinatePuncture C v => x.val.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  apply continuous_pi
  intro i
  by_cases hi : i = v
  · simpa [normalize, hi] using
      (continuous_const : Continuous (fun _ : coordinatePuncture C v => (0 : ℝ)))
  · simp only [normalize, if_neg hi]
    exact (coord i).div (continuous_const.sub (coord v)) (fun x => (sub_pos.mpr x.property).ne')

noncomputable def interpolate {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n)
    (t : unitInterval) (x : coordinatePuncture C v) : coordinatePuncture C v := by
  let y : Fin n → ℝ := fun i => (1 - (t : ℝ)) * normalize v x.val.val i + (t : ℝ) * x.val.val i
  have ht0 : (0 : ℝ) ≤ t := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have hn := normalize_mem C v x
  refine ⟨⟨y, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hn.1 i))
      (mul_nonneg ht0 (x.val.property.1 i))
  · change (∑ i, ((1 - (t : ℝ)) * normalize v x.val.val i + (t : ℝ) * x.val.val i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn.2.1,
      x.val.property.2.1]
    ring
  · rcases x.val.property.2.2 with ⟨s, hs, hsx⟩
    refine ⟨s, hs, fun i hi => hsx i ?_⟩
    intro hz
    exact hi (by simp [y, normalize, hz])
  · change y v < 1
    simp [y, normalize]
    exact (mul_le_of_le_one_left (x.val.property.1 v) ht1).trans_lt x.property

theorem continuous_interpolate {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n) :
    Continuous (fun tx : unitInterval × coordinatePuncture C v =>
      interpolate C v tx.1 tx.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have htime : Continuous (fun tx : unitInterval × coordinatePuncture C v =>
      (tx.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hnorm : Continuous (fun tx : unitInterval × coordinatePuncture C v =>
      normalize v tx.2.val.val i) :=
    (continuous_apply i).comp ((continuous_normalize C v).comp continuous_snd)
  have hx : Continuous (fun tx : unitInterval × coordinatePuncture C v => tx.2.val.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_const.sub htime).mul hnorm).add (htime.mul hx)

abbrev vertexDeletion {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n) : Type :=
  {x : SupportedRealization C // x.val v = 0}

noncomputable def retractDeletion {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n) :
    C(coordinatePuncture C v, vertexDeletion C v) :=
  ⟨fun x => ⟨⟨normalize v x.val.val, normalize_mem C v x⟩, by simp [normalize]⟩,
    ((continuous_normalize C v).subtype_mk _).subtype_mk _⟩

def includeDeletion {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n) :
    C(vertexDeletion C v, coordinatePuncture C v) :=
  ⟨fun x => ⟨x.val, by simp [x.property]⟩,
    continuous_subtype_val.subtype_mk _⟩

noncomputable def deletionHomotopyEquiv {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n) :
    ContinuousMap.HomotopyEquiv (coordinatePuncture C v) (vertexDeletion C v) where
  toFun := retractDeletion C v
  invFun := includeDeletion C v
  left_inv := ⟨{
    toContinuousMap := ⟨fun tx => interpolate C v tx.1 tx.2, continuous_interpolate C v⟩
    map_zero_left := by
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      change (1 - (0 : ℝ)) * normalize v x.val.val i + 0 * x.val.val i =
        normalize v x.val.val i
      ring
    map_one_left := by
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      change (1 - (1 : ℝ)) * normalize v x.val.val i + 1 * x.val.val i = x.val.val i
      ring
  }⟩
  right_inv := by
    have hfun : (retractDeletion C v).comp (includeDeletion C v) =
        ContinuousMap.id (vertexDeletion C v) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      change normalize v x.val.val i = x.val.val i
      by_cases h : i = v
      · subst i
        simp [normalize, x.property]
      · simp [normalize, h, x.property]
    rw [hfun]

theorem coordinateSumWithout {n : ℕ} {C : Set (Finset (Fin n))}
    (x : SupportedRealization C) (v : Fin n) :
    (∑ i ∈ Finset.univ.erase v, x.val i) = 1 - x.val v := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) x.val (Finset.mem_univ v)
  rw [x.property.2.1] at h
  linarith

theorem eqVertexOfCoordinateOne {n : ℕ} {C : Set (Finset (Fin n))}
    {x a : SupportedRealization C} {v : Fin n} (hx : x.val v = 1) (ha : a.val v = 1) :
    x = a := by
  apply Subtype.ext
  funext i
  by_cases hiv : i = v
  · subst i
    rw [hx, ha]
  · have hin : i ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hiv, Finset.mem_univ i⟩
    have hx' := Finset.single_le_sum (fun j _ => x.property.1 j) hin
    have ha' := Finset.single_le_sum (fun j _ => a.property.1 j) hin
    rw [coordinateSumWithout x v, hx, sub_self] at hx'
    rw [coordinateSumWithout a v, ha, sub_self] at ha'
    exact (le_antisymm hx' (x.property.1 i)).trans (le_antisymm ha' (a.property.1 i)).symm

def genuinePunctureHomeomorph {n : ℕ} {C : Set (Finset (Fin n))}
    (a : SupportedRealization C) (v : Fin n) (ha : a.val v = 1) :
    {x : SupportedRealization C // x ≠ a} ≃ₜ coordinatePuncture C v :=
  Homeomorph.setCongr (by
    ext x
    change x ≠ a ↔ x.val v < 1
    constructor
    · intro hne
      have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase v, x.val i :=
        Finset.sum_nonneg (fun i _ => x.property.1 i)
      rw [coordinateSumWithout x v] at hsum
      by_contra! h
      exact hne (eqVertexOfCoordinateOne (le_antisymm (sub_nonneg.mp hsum) h) ha)
    · intro hlt heq
      rw [heq, ha] at hlt
      exact (lt_irrefl _) hlt)

noncomputable def punctureDeletionHomotopyEquiv {n : ℕ} {C : Set (Finset (Fin n))}
    (a : SupportedRealization C) (v : Fin n) (ha : a.val v = 1) :
    ContinuousMap.HomotopyEquiv {x : SupportedRealization C // x ≠ a} (vertexDeletion C v) :=
  (genuinePunctureHomeomorph a v ha).toHomotopyEquiv.trans (deletionHomotopyEquiv C v)

noncomputable def scaleCoordinates {n : ℕ} (c x : Fin n → ℝ) (i : Fin n) : ℝ :=
  c i * x i / ∑ j, c j * x j

theorem positiveCoordinateSum {n : ℕ} {C : Set (Finset (Fin n))} (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (x : SupportedRealization C) : 0 < ∑ i, c i * x.val i := by
  have hex : ∃ i, 0 < x.val i := by
    by_contra! hx
    have hsum : (∑ i, x.val i) ≤ 0 := Finset.sum_nonpos fun i _ => hx i
    rw [x.property.2.1] at hsum
    norm_num at hsum
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hc j).le (x.property.1 j))
    ⟨i, Finset.mem_univ i, mul_pos (hc i) hi⟩

noncomputable def projectiveRescale {n : ℕ} (C : Set (Finset (Fin n))) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) : C(SupportedRealization C, SupportedRealization C) where
  toFun x := ⟨scaleCoordinates c x.val, by
    have h := positiveCoordinateSum c hc x
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact div_nonneg (mul_nonneg (hc i).le (x.property.1 i)) h.le
    · simp only [scaleCoordinates, ← Finset.sum_div, div_self h.ne']
    · obtain ⟨f, hf, hxf⟩ := x.property.2.2
      exact ⟨f, hf, fun i hi => hxf i (fun hzero => hi (by simp [scaleCoordinates, hzero]))⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hterm (j : Fin n) :
        Continuous (fun x : SupportedRealization C => c j * x.val j) :=
      continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
    have htotal : Continuous (fun x : SupportedRealization C => ∑ j, c j * x.val j) :=
      continuous_finsetSum _ (fun j _ => hterm j)
    exact (hterm i).div htotal (fun x => (positiveCoordinateSum c hc x).ne')

theorem projectiveRescale_inverse {n : ℕ} (C : Set (Finset (Fin n))) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (x : SupportedRealization C) :
    projectiveRescale C (fun i => (c i)⁻¹) (fun i => inv_pos.mpr (hc i))
      (projectiveRescale C c hc x) = x := by
  apply Subtype.ext
  funext i
  let S := ∑ j, c j * x.val j
  have hS : S ≠ 0 := (positiveCoordinateSum c hc x).ne'
  have hterm (j : Fin n) : (c j)⁻¹ * (c j * x.val j / S) = x.val j / S := by
    field_simp [(hc j).ne']
  change (c i)⁻¹ * (c i * x.val i / S) / (∑ j, (c j)⁻¹ * (c j * x.val j / S)) =
    x.val i
  simp_rw [hterm]
  rw [← Finset.sum_div, x.property.2.1]
  field_simp

noncomputable def projectiveHomeomorph {n : ℕ} (C : Set (Finset (Fin n))) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) : SupportedRealization C ≃ₜ SupportedRealization C where
  toEquiv :=
    { toFun := projectiveRescale C c hc
      invFun := projectiveRescale C (fun i => (c i)⁻¹) (fun i => inv_pos.mpr (hc i))
      left_inv := projectiveRescale_inverse C c hc
      right_inv := fun x => by
        simpa only [inv_inv] using
          projectiveRescale_inverse C (fun i => (c i)⁻¹) (fun i => inv_pos.mpr (hc i)) x }
  continuous_toFun := (projectiveRescale C c hc).continuous
  continuous_invFun := (projectiveRescale C (fun i => (c i)⁻¹) _).continuous

theorem sameSupport_orbit {n : ℕ} {C : Set (Finset (Fin n))}
    (x y : SupportedRealization C) (hs : ∀ i, x.val i = 0 ↔ y.val i = 0) :
    ∃ e : SupportedRealization C ≃ₜ SupportedRealization C, e x = y := by
  classical
  let c : Fin n → ℝ := fun i => if x.val i = 0 then 1 else y.val i / x.val i
  have hc (i : Fin n) : 0 < c i := by
    by_cases h : x.val i = 0
    · simp [c, h]
    · have hx : 0 < x.val i := lt_of_le_of_ne (x.property.1 i) (Ne.symm h)
      have hy : 0 < y.val i :=
        lt_of_le_of_ne (y.property.1 i) (Ne.symm (fun hz => h ((hs i).mpr hz)))
      simpa [c, h] using div_pos hy hx
  have hprod (i : Fin n) : c i * x.val i = y.val i := by
    by_cases h : x.val i = 0
    · simp [c, h, (hs i).mp h]
    · simp [c, h]
  refine ⟨projectiveHomeomorph C c hc, ?_⟩
  apply Subtype.ext
  funext i
  change c i * x.val i / (∑ j, c j * x.val j) = y.val i
  simp_rw [hprod]
  rw [y.property.2.1, div_one]

end OMA.MO227079

open scoped BigOperators unitInterval

namespace OMA.MO227079

def edgeDeleted {n : ℕ} (C : Set (Finset (Fin n))) (a b : Fin n) :
    Set (Finset (Fin n)) :=
  {s | s ∈ C ∧ ¬ (a ∈ s ∧ b ∈ s)}

noncomputable def edgeShift {n : ℕ} (a b c : Fin n) (u : ℝ) (i : Fin n) : ℝ :=
  (if i = c then 2 * u else 0) - (if i = a then u else 0) - (if i = b then u else 0)

theorem sum_edgeShift {n : ℕ} (a b c : Fin n) (u : ℝ) :
    ∑ i, edgeShift a b c u i = 0 := by
  simp only [edgeShift, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

noncomputable def shiftPoint {n : ℕ} (a b c : Fin n) (u : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => x i + edgeShift a b c u i

theorem shiftPoint_nonneg {n : ℕ} {a b c : Fin n} {x : Fin n → ℝ} {u : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : ∀ i, 0 ≤ x i) (hu0 : 0 ≤ u) (hua : u ≤ x a) (hub : u ≤ x b) :
    ∀ i, 0 ≤ shiftPoint a b c u x i := by
  intro i
  by_cases hia : i = a
  · subst i
    simp [shiftPoint, edgeShift, hac, hab]
    linarith
  by_cases hib : i = b
  · subst i
    simp [shiftPoint, edgeShift, hbc, hab.symm]
    linarith
  by_cases hic : i = c
  · subst i
    simp [shiftPoint, edgeShift, hac.symm, hbc.symm]
    linarith [hx c]
  · simpa [shiftPoint, edgeShift, hia, hib, hic] using hx i

theorem shiftPoint_support {n : ℕ} (C : Set (Finset (Fin n))) (a b c : Fin n)
    (triangle : ({a, b, c} : Finset (Fin n)) ∈ C)
    (free : ∀ f ∈ C, a ∈ f → b ∈ f → f ⊆ {a, b, c})
    (x : SupportedRealization C) (u : ℝ) (hu0 : 0 ≤ u) (hua : u ≤ x.val a)
    (hub : u ≤ x.val b) :
    ∃ f ∈ C, ∀ i, shiftPoint a b c u x.val i ≠ 0 → i ∈ f := by
  obtain ⟨f, hf, hxf⟩ := x.property.2.2
  by_cases hz : u = 0
  · refine ⟨f, hf, ?_⟩
    intro i hi
    apply hxf
    simpa [shiftPoint, edgeShift, hz] using hi
  · have hp : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hz)
    refine ⟨{a, b, c}, triangle, ?_⟩
    intro i hi
    by_contra hn
    have hzc : i ≠ c := fun h => hn (by simp [h])
    have hza : i ≠ a := fun h => hn (by simp [h])
    have hzb : i ≠ b := fun h => hn (by simp [h])
    have hnz : x.val i ≠ 0 := by
      simpa [shiftPoint, edgeShift, hza, hzb, hzc] using hi
    exact hn (free f hf (hxf a (ne_of_gt (hp.trans_le hua)))
      (hxf b (ne_of_gt (hp.trans_le hub))) (hxf i hnz))

noncomputable def slidePoint {n : ℕ} (C : Set (Finset (Fin n))) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (triangle : ({a, b, c} : Finset (Fin n)) ∈ C)
    (free : ∀ f ∈ C, a ∈ f → b ∈ f → f ⊆ {a, b, c})
    (t : unitInterval) (x : SupportedRealization C) : SupportedRealization C := by
  let m := min (x.val a) (x.val b)
  let u := (1 - (t : ℝ)) * m
  have hm : 0 ≤ m := le_min (x.property.1 a) (x.property.1 b)
  have hu0 : 0 ≤ u := mul_nonneg (sub_nonneg.mpr t.property.2) hm
  have hum : u ≤ m := mul_le_of_le_one_left hm (by linarith [t.property.1])
  have hua : u ≤ x.val a := hum.trans (min_le_left _ _)
  have hub : u ≤ x.val b := hum.trans (min_le_right _ _)
  refine ⟨shiftPoint a b c u x.val, shiftPoint_nonneg hab hac hbc x.property.1 hu0 hua hub,
    ?_, shiftPoint_support C a b c triangle free x u hu0 hua hub⟩
  simp [shiftPoint, Finset.sum_add_distrib, x.property.2.1, sum_edgeShift]

theorem continuous_slidePoint {n : ℕ} (C : Set (Finset (Fin n))) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (triangle : ({a, b, c} : Finset (Fin n)) ∈ C)
    (free : ∀ f ∈ C, a ∈ f → b ∈ f → f ⊆ {a, b, c}) :
    Continuous (fun tx : unitInterval × SupportedRealization C =>
      slidePoint C a b c hab hac hbc triangle free tx.1 tx.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have ht : Continuous (fun tx : unitInterval × SupportedRealization C => (tx.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx (j : Fin n) : Continuous (fun tx : unitInterval × SupportedRealization C =>
      tx.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have hu : Continuous (fun tx : unitInterval × SupportedRealization C =>
      (1 - (tx.1 : ℝ)) * min (tx.2.val a) (tx.2.val b)) :=
    (continuous_const.sub ht).mul ((hx a).min (hx b))
  have hterm (d : Fin n) (k : ℝ) : Continuous
      (fun tx : unitInterval × SupportedRealization C =>
        if i = d then k * ((1 - (tx.1 : ℝ)) * min (tx.2.val a) (tx.2.val b)) else 0) := by
    by_cases h : i = d
    · simp only [h, if_true]
      exact continuous_const.mul hu
    · simp only [h, if_false]
      exact continuous_const
  exact (hx i).add (((hterm c 2).sub (by simpa using hterm a 1)).sub
    (by simpa using hterm b 1))

theorem realization_has_nonzero {n : ℕ} {C : Set (Finset (Fin n))}
    (x : SupportedRealization C) : ∃ i, x.val i ≠ 0 := by
  by_contra! hz
  have h := x.property.2.1
  simp [hz] at h

theorem edge_slide_zero {n : ℕ} (C : Set (Finset (Fin n))) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (triangle : ({a, b, c} : Finset (Fin n)) ∈ C)
    (free : ∀ f ∈ C, a ∈ f → b ∈ f → f ⊆ {a, b, c})
    (x : SupportedRealization C) :
    (slidePoint C a b c hab hac hbc triangle free 0 x).val a = 0 ∨
      (slidePoint C a b c hab hac hbc triangle free 0 x).val b = 0 := by
  rcases le_total (x.val a) (x.val b) with h | h
  · left
    change shiftPoint a b c ((1 - (0 : ℝ)) * min (x.val a) (x.val b)) x.val a = 0
    simp [shiftPoint, edgeShift, hac, hab, min_eq_left h]
  · right
    change shiftPoint a b c ((1 - (0 : ℝ)) * min (x.val a) (x.val b)) x.val b = 0
    simp [shiftPoint, edgeShift, hbc, hab.symm, min_eq_right h]

theorem support_of_edge_slide_zero {n : ℕ} (C : Set (Finset (Fin n))) (a b : Fin n)
    (down : ∀ f ∈ C, ∀ s ⊆ f, s.Nonempty → s ∈ C)
    (x : SupportedRealization C) (hz : x.val a = 0 ∨ x.val b = 0) :
    ∃ f ∈ edgeDeleted C a b, ∀ i, x.val i ≠ 0 → i ∈ f := by
  classical
  obtain ⟨f, hf, hxf⟩ := x.property.2.2
  let s := f.filter (fun i => x.val i ≠ 0)
  have hcover : ∀ i, x.val i ≠ 0 → i ∈ s := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨hxf i hi, hi⟩
  have hn : s.Nonempty := by
    obtain ⟨i, hi⟩ := realization_has_nonzero x
    exact ⟨i, hcover i hi⟩
  refine ⟨s, ⟨down f hf s (Finset.filter_subset _ _) hn, ?_⟩, hcover⟩
  rintro ⟨ha, hb⟩
  exact hz.elim (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

def includeEdgeDeletion {n : ℕ} (C : Set (Finset (Fin n))) (a b : Fin n) :
    C(SupportedRealization (edgeDeleted C a b), SupportedRealization C) where
  toFun x := ⟨x.val, x.property.1, x.property.2.1, by
    obtain ⟨f, hf, hxf⟩ := x.property.2.2
    exact ⟨f, hf.1, hxf⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

noncomputable def retractEdgeDeletion {n : ℕ} (C : Set (Finset (Fin n))) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (triangle : ({a, b, c} : Finset (Fin n)) ∈ C)
    (free : ∀ f ∈ C, a ∈ f → b ∈ f → f ⊆ {a, b, c})
    (down : ∀ f ∈ C, ∀ s ⊆ f, s.Nonempty → s ∈ C) :
    C(SupportedRealization C, SupportedRealization (edgeDeleted C a b)) where
  toFun x :=
    let y := slidePoint C a b c hab hac hbc triangle free 0 x
    ⟨y.val, y.property.1, y.property.2.1,
      support_of_edge_slide_zero C a b down y
        (edge_slide_zero C a b c hab hac hbc triangle free x)⟩
  continuous_toFun :=
    (continuous_subtype_val.comp ((continuous_slidePoint C a b c hab hac hbc triangle free).comp
      (continuous_const.prodMk continuous_id))).subtype_mk _

noncomputable def freeEdgeHomotopyEquiv {n : ℕ} (C : Set (Finset (Fin n))) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (triangle : ({a, b, c} : Finset (Fin n)) ∈ C)
    (free : ∀ f ∈ C, a ∈ f → b ∈ f → f ⊆ {a, b, c})
    (down : ∀ f ∈ C, ∀ s ⊆ f, s.Nonempty → s ∈ C) :
    ContinuousMap.HomotopyEquiv (SupportedRealization C)
      (SupportedRealization (edgeDeleted C a b)) where
  toFun := retractEdgeDeletion C a b c hab hac hbc triangle free down
  invFun := includeEdgeDeletion C a b
  left_inv := ⟨{
    toContinuousMap :=
      ⟨fun tx => slidePoint C a b c hab hac hbc triangle free tx.1 tx.2,
        continuous_slidePoint C a b c hab hac hbc triangle free⟩
    map_zero_left := fun _ => rfl
    map_one_left := by
      intro x
      apply Subtype.ext
      funext i
      change shiftPoint a b c ((1 - (1 : ℝ)) * min (x.val a) (x.val b)) x.val i = x.val i
      simp [shiftPoint, edgeShift]
  }⟩
  right_inv := by
    have hh : (retractEdgeDeletion C a b c hab hac hbc triangle free down).comp
        (includeEdgeDeletion C a b) = ContinuousMap.id
          (SupportedRealization (edgeDeleted C a b)) := by
      apply ContinuousMap.ext
      intro x
      obtain ⟨f, hf, hxf⟩ := x.property.2.2
      have ha : x.val a = 0 ∨ x.val b = 0 := by
        by_contra! h
        exact hf.2 ⟨hxf a h.1, hxf b h.2⟩
      have hm : min (x.val a) (x.val b) = 0 := by
        rcases ha with hz | hz
        · rw [hz, min_eq_left (x.property.1 b)]
        · rw [hz, min_eq_right (x.property.1 a)]
      apply Subtype.ext
      funext i
      change shiftPoint a b c ((1 - (0 : ℝ)) * min (x.val a) (x.val b)) x.val i = x.val i
      simp [hm, shiftPoint, edgeShift]
    rw [hh]

end OMA.MO227079

namespace OMA.MO227079.Folding

abbrev Polygon (k : ℕ) := Fin (2 * (k + 2))
abbrev Vert (k : ℕ) := Fin (2 * (k + 2) + 2)

def low0 (k : ℕ) : Vert k := ⟨0, by omega⟩
def low1 (k : ℕ) : Vert k := ⟨1, by omega⟩

def top {k : ℕ} (i : Polygon k) : Vert k := ⟨i.val + 2, by have := i.isLt; omega⟩

def next {k : ℕ} (i : Polygon k) : Polygon k :=
  ⟨(i.val + 1) % (2 * (k + 2)), Nat.mod_lt _ (by omega)⟩

def fold {k : ℕ} (i : Polygon k) : Vert k :=
  if i.val % 2 = 0 then low0 k else low1 k

theorem top_injective {k : ℕ} : Function.Injective (top (k := k)) := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change a.val + 2 = b.val + 2 at hh
  omega

theorem next_ne {k : ℕ} (i : Polygon k) : next i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  change (i.val + 1) % (2 * (k + 2)) = i.val at h'
  have hi := i.isLt
  by_cases hlt : i.val + 1 < 2 * (k + 2)
  · rw [Nat.mod_eq_of_lt hlt] at h'
    omega
  · have heq : i.val + 1 = 2 * (k + 2) := by omega
    rw [heq, Nat.mod_self] at h'
    omega

theorem fold_ne_next {k : ℕ} (i : Polygon k) : fold i ≠ fold (next i) := by
  have hi := i.isLt
  have hp : ((next i).val % 2 = 0) ↔ i.val % 2 ≠ 0 := by
    change ((i.val + 1) % (2 * (k + 2))) % 2 = 0 ↔ i.val % 2 ≠ 0
    by_cases hlt : i.val + 1 < 2 * (k + 2)
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have heq : i.val + 1 = 2 * (k + 2) := by omega
      rw [heq, Nat.mod_self]
      omega
  have h01 : low0 k ≠ low1 k := by
    intro h
    have he := congrArg Fin.val h
    change 0 = 1 at he
    omega
  by_cases h : i.val % 2 = 0
  · have hn : (next i).val % 2 ≠ 0 := fun e => (hp.mp e) h
    simpa [fold, h, hn] using h01
  · simpa [fold, h, hp.mpr h] using h01.symm

theorem fold_ne_top {k : ℕ} (i j : Polygon k) : fold i ≠ top j := by
  intro h
  have hv := congrArg Fin.val h
  unfold fold at hv
  split at hv
  · change 0 = j.val + 2 at hv
    omega
  · change 1 = j.val + 2 at hv
    omega

def high {k : ℕ} (i : Polygon k) : Finset (Vert k) :=
  {top i, top (next i), fold i}

def low {k : ℕ} (i : Polygon k) : Finset (Vert k) :=
  {fold i, fold (next i), top (next i)}

def diagonal {k : ℕ} (i : Polygon k) : Finset (Vert k) :=
  {fold i, top (next i)}

def upperEdge {k : ℕ} (i : Polygon k) : Finset (Vert k) :=
  {top i, top (next i)}

theorem high_card {k : ℕ} (i : Polygon k) : (high i).card = 3 := by
  have h1 : top i ≠ top (next i) := fun h => next_ne i (top_injective h).symm
  have h2 : top i ≠ fold i := (fold_ne_top i i).symm
  have h3 : top (next i) ≠ fold i := (fold_ne_top i (next i)).symm
  simp [high, h1, h2, h3, Finset.card_insert_of_notMem]

theorem low_card {k : ℕ} (i : Polygon k) : (low i).card = 3 := by
  have h1 := fold_ne_next i
  have h2 := fold_ne_top i (next i)
  have h3 := fold_ne_top (next i) (next i)
  simp [low, h1, h2, h3, Finset.card_insert_of_notMem]

def triangles (k : ℕ) : Finset (Finset (Vert k)) :=
  (Finset.univ.image high) ∪ (Finset.univ.image low)

theorem triangle_card {k : ℕ} {t : Finset (Vert k)} (ht : t ∈ triangles k) :
    t.card = 3 := by
  rw [triangles, Finset.mem_union] at ht
  rcases ht with hh | hl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact high_card i
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact low_card i

theorem next_injective {k : ℕ} : Function.Injective (next (k := k)) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hv := congrArg Fin.val h
  change (i.val + 1) % (2 * (k + 2)) = (j.val + 1) % (2 * (k + 2)) at hv
  by_cases hilt : i.val + 1 < 2 * (k + 2) <;>
    by_cases hjlt : j.val + 1 < 2 * (k + 2)
  · rw [Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt hjlt] at hv
    omega
  · have he : j.val + 1 = 2 * (k + 2) := by omega
    rw [Nat.mod_eq_of_lt hilt, he, Nat.mod_self] at hv
    omega
  · have he : i.val + 1 = 2 * (k + 2) := by omega
    rw [Nat.mod_eq_of_lt hjlt, he, Nat.mod_self] at hv
    omega
  · omega

theorem next_next_ne {k : ℕ} (i : Polygon k) : next (next i) ≠ i := by
  intro he
  have hi := i.isLt
  have hj := (next i).isLt
  have hn : (next i).val = (i.val + 1) % (2 * (k + 2)) := rfl
  have hv : ((next i).val + 1) % (2 * (k + 2)) = i.val := congrArg Fin.val he
  by_cases hilt : i.val + 1 < 2 * (k + 2) <;>
    by_cases hjlt : (next i).val + 1 < 2 * (k + 2)
  · rw [Nat.mod_eq_of_lt hilt] at hn
    rw [Nat.mod_eq_of_lt hjlt] at hv
    omega
  · rw [Nat.mod_eq_of_lt hilt] at hn
    have hje : (next i).val + 1 = 2 * (k + 2) := by omega
    rw [hje, Nat.mod_self] at hv
    omega
  · have hie : i.val + 1 = 2 * (k + 2) := by omega
    rw [hie, Nat.mod_self] at hn
    rw [Nat.mod_eq_of_lt hjlt] at hv
    omega
  · have hie : i.val + 1 = 2 * (k + 2) := by omega
    rw [hie, Nat.mod_self] at hn
    omega

theorem top_mem_high {k : ℕ} (i j : Polygon k) :
    top i ∈ high j ↔ i = j ∨ i = next j := by
  simp [high, top_injective.eq_iff, (fold_ne_top j i).symm]

theorem top_mem_low {k : ℕ} (i j : Polygon k) :
    top i ∈ low j ↔ i = next j := by
  simp [low, top_injective.eq_iff, (fold_ne_top j i).symm,
    (fold_ne_top (next j) i).symm]

theorem upperEdge_unique_high {k : ℕ} (i j : Polygon k)
    (h : upperEdge i ⊆ high j) : i = j := by
  have h₁ := (top_mem_high i j).1 (h (by simp [upperEdge]))
  have h₂ := (top_mem_high (next i) j).1 (h (by simp [upperEdge]))
  rcases h₁ with hij | hij
  · exact hij
  · rcases h₂ with hji | hji
    · exact False.elim (next_next_ne j (by rw [← hij, hji]))
    · exact False.elim (next_ne i (hji.trans hij.symm))

theorem upperEdge_not_low {k : ℕ} (i j : Polygon k) : ¬ upperEdge i ⊆ low j := by
  intro h
  have h₁ := (top_mem_low i j).1 (h (by simp [upperEdge]))
  have h₂ := (top_mem_low (next i) j).1 (h (by simp [upperEdge]))
  exact next_ne i (h₂.trans h₁.symm)

theorem diagonal_unique_low {k : ℕ} (i j : Polygon k)
    (h : diagonal i ⊆ low j) : i = j :=
  next_injective ((top_mem_low (next i) j).1 (h (by simp [diagonal])))

end OMA.MO227079.Folding

namespace OMA.MO227079.Folding

open OMA.MO227079

def Downward {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∀ f ∈ C, ∀ s ⊆ f, s.Nonempty → s ∈ C

def ambient {k : ℕ} : Set (Finset (Vert k)) :=
  {f | ∃ t ∈ triangles k, f ⊆ t}

theorem ambient_downward {k : ℕ} : Downward (ambient (k := k)) := by
  rintro f ⟨t, ht, hft⟩ s hsf _
  exact ⟨t, ht, hsf.trans hft⟩

theorem edgeDeleted_downward {n : ℕ} {C : Set (Finset (Fin n))} (hC : Downward C)
    (a b : Fin n) : Downward (edgeDeleted C a b) := by
  rintro f ⟨hf, hn⟩ s hsf he
  exact ⟨hC f hf s hsf he, fun h => hn ⟨hsf h.1, hsf h.2⟩⟩

theorem freeUpper {k : ℕ} (i : Polygon k) (f : Finset (Vert k))
    (hf : f ∈ ambient) (ha : top i ∈ f) (hb : top (next i) ∈ f) :
    f ⊆ high i := by
  obtain ⟨t, ht, hft⟩ := hf
  have he : upperEdge i ⊆ t := by
    intro w hw
    simp only [upperEdge, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hft ha
    · exact hft hb
  rw [triangles, Finset.mem_union] at ht
  rcases ht with hh | hl
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
    have hj := upperEdge_unique_high i j he
    simpa [hj] using hft
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
    exact False.elim (upperEdge_not_low i j he)

theorem freeLower {k : ℕ} {C : Set (Finset (Vert k))}
    (sub : C ⊆ ambient) (noHigh : ∀ j, high j ∉ C) (i : Polygon k)
    (f : Finset (Vert k)) (hf : f ∈ C) (ha : fold i ∈ f) (hb : top (next i) ∈ f) :
    f ⊆ low i := by
  obtain ⟨t, ht, hft⟩ := sub hf
  have hs : diagonal i ⊆ f := by
    intro w hw
    simp only [diagonal, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ha
    · exact hb
  have he : diagonal i ⊆ t := hs.trans hft
  rw [triangles, Finset.mem_union] at ht
  rcases ht with hh | hl
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
    have hc : (diagonal i).card = 2 := by
      simp [diagonal, fold_ne_top i (next i), Finset.card_insert_of_notMem]
    have hle : f.card ≤ 2 := by
      by_contra! h
      have hcard : (high j).card ≤ f.card := by rw [high_card]; omega
      have eq := Finset.eq_of_subset_of_card_le hft hcard
      exact noHigh j (eq ▸ hf)
    have eq := Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hle)
    rw [← eq]
    simp [diagonal, low]
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
    have hj := diagonal_unique_low i j he
    simpa [hj] using hft

theorem collapseFamily {n : ℕ} {ι : Type} [DecidableEq ι]
    (a b c : ι → Fin n) (hab : ∀ i, a i ≠ b i) (hac : ∀ i, a i ≠ c i)
    (hbc : ∀ i, b i ≠ c i) (C : Set (Finset (Fin n))) (hC : Downward C)
    (free : ∀ i, ∀ f ∈ C, a i ∈ f → b i ∈ f → f ⊆ {a i, b i, c i})
    (indices : Finset ι) :
    ∃ D : Set (Finset (Fin n)), D ⊆ C ∧ Downward D ∧
      (∀ i ∈ indices, ({a i, b i, c i} : Finset (Fin n)) ∉ D) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (SupportedRealization C) (SupportedRealization D)) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    exact ⟨C, Set.Subset.rfl, hC, by simp, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
  | @insert i indices hi ih =>
    obtain ⟨D, hDC, hD, hId, ⟨iso⟩⟩ := ih
    by_cases hmem : ({a i, b i, c i} : Finset (Fin n)) ∈ D
    · let E := edgeDeleted D (a i) (b i)
      have hED : E ⊆ D := fun _ h => h.1
      refine ⟨E, hED.trans hDC, edgeDeleted_downward hD _ _, ?_, ?_⟩
      · intro j hj hf
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hf.2 (by simp)
        · exact hId j hj hf.1
      · exact ⟨iso.trans (freeEdgeHomotopyEquiv D (a i) (b i) (c i)
          (hab i) (hac i) (hbc i) hmem (fun f hf => free i f (hDC hf)) hD)⟩
    · refine ⟨D, hDC, hD, ?_, ⟨iso⟩⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hmem
      · exact hId j hj

theorem stripReduction {k : ℕ} (C : Set (Finset (Vert k))) (hC : Downward C)
    (sub : C ⊆ ambient) :
    ∃ D : Set (Finset (Vert k)), D ⊆ C ∧ Downward D ∧
      (∀ f ∈ D, f.card ≤ 2) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (SupportedRealization C) (SupportedRealization D)) := by
  obtain ⟨D, hDC, hD, highGone, ⟨upperIso⟩⟩ :=
    collapseFamily top (fun i => top (next i)) fold
      (fun i h => next_ne i (top_injective h).symm)
      (fun i => (fold_ne_top i i).symm)
      (fun i => (fold_ne_top i (next i)).symm)
      C hC (fun i f hf => freeUpper i f (sub hf)) Finset.univ
  have noHigh (j : Polygon k) : high j ∉ D := highGone j (Finset.mem_univ j)
  have lowEq (i : Polygon k) :
      ({fold i, top (next i), fold (next i)} : Finset (Vert k)) = low i := by
    ext v
    simp [low, or_comm]
  obtain ⟨E, hED, hE, lowGone, ⟨lowerIso⟩⟩ :=
    collapseFamily fold (fun i => top (next i)) (fun i => fold (next i))
      (fun i => fold_ne_top i (next i)) fold_ne_next
      (fun i => (fold_ne_top (next i) (next i)).symm)
      D hD (fun i f hf ha hb => by
        rw [lowEq]
        exact freeLower (hDC.trans sub) noHigh i f hf ha hb) Finset.univ
  refine ⟨E, hED.trans hDC, hE, ?_, ⟨upperIso.trans lowerIso⟩⟩
  intro f hf
  obtain ⟨t, ht, hft⟩ := sub (hDC (hED hf))
  by_contra! h
  have hcard : t.card ≤ f.card := by rw [triangle_card ht]; omega
  have he := Finset.eq_of_subset_of_card_le hft hcard
  have htE : t ∈ E := he ▸ hf
  rw [triangles, Finset.mem_union] at ht
  rcases ht with hh | hl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact noHigh i (hED htE)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact lowGone i (Finset.mem_univ i) (lowEq i ▸ htE)

def vertexDeletedFaces {n : ℕ} (C : Set (Finset (Fin n))) (v : Fin n) :
    Set (Finset (Fin n)) :=
  {f | f ∈ C ∧ v ∉ f}

theorem vertexDeletedFaces_downward {n : ℕ} {C : Set (Finset (Fin n))} (hC : Downward C)
    (v : Fin n) : Downward (vertexDeletedFaces C v) := by
  rintro f ⟨hf, hn⟩ s hsf he
  exact ⟨hC f hf s hsf he, fun h => hn (hsf h)⟩

def vertexDeletionHomeomorph {n : ℕ} (C : Set (Finset (Fin n))) (hC : Downward C)
    (v : Fin n) :
    vertexDeletion C v ≃ₜ SupportedRealization (vertexDeletedFaces C v) := by
  let f : vertexDeletion C v → SupportedRealization (vertexDeletedFaces C v) := fun x =>
    ⟨x.val.val, x.val.property.1, x.val.property.2.1, by
      obtain ⟨t, ht, hxt⟩ := x.val.property.2.2
      have hn : (t.erase v).Nonempty := by
        obtain ⟨i, hi⟩ := realization_has_nonzero x.val
        refine ⟨i, Finset.mem_erase.mpr ⟨?_, hxt i hi⟩⟩
        intro e
        exact hi (e.symm ▸ x.property)
      refine ⟨t.erase v, ⟨hC t ht _ (Finset.erase_subset _ _) hn, by simp⟩, ?_⟩
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun e => hi (e.symm ▸ x.property), hxt i hi⟩⟩
  let g : SupportedRealization (vertexDeletedFaces C v) → vertexDeletion C v := fun x =>
    ⟨⟨x.val, x.property.1, x.property.2.1, by
      obtain ⟨t, ht, hxt⟩ := x.property.2.2
      exact ⟨t, ht.1, hxt⟩⟩, by
      obtain ⟨t, ht, hxt⟩ := x.property.2.2
      by_contra hn
      exact ht.2 (hxt v hn)⟩
  exact
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun x => Subtype.ext rfl }
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

theorem vertexPunctureStripReduction {k : ℕ} (C : Set (Finset (Vert k)))
    (hC : Downward C) (sub : C ⊆ ambient) (v : Vert k)
    (x : SupportedRealization C) (hx : x.val v = 1) :
    ∃ D : Set (Finset (Vert k)), D ⊆ vertexDeletedFaces C v ∧ Downward D ∧
      (∀ f ∈ D, f.card ≤ 2) ∧
      Nonempty (ContinuousMap.HomotopyEquiv {y : SupportedRealization C // y ≠ x}
        (SupportedRealization D)) := by
  obtain ⟨D, hsub, hD, hcard, ⟨e⟩⟩ :=
    stripReduction (vertexDeletedFaces C v) (vertexDeletedFaces_downward hC v)
      (fun _ hf => sub hf.1)
  refine ⟨D, hsub, hD, hcard, ⟨?_⟩⟩
  exact (punctureDeletionHomotopyEquiv x v hx).trans
    ((vertexDeletionHomeomorph C hC v).toHomotopyEquiv.trans e)

end OMA.MO227079.Folding

open scoped BigOperators

namespace OMA.MO227079

abbrev StellarRealization {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n)) :=
  {z : (Fin n → ℝ) × ℝ //
    (∀ i, 0 ≤ z.1 i) ∧ 0 ≤ z.2 ∧ (∑ i, z.1 i) + z.2 = 1 ∧
    (∃ i ∈ s, z.1 i = 0) ∧
    ∃ f ∈ C, (∀ i, z.1 i ≠ 0 → i ∈ f) ∧ (z.2 ≠ 0 → s ⊆ f)}

theorem sum_onFace {n : ℕ} (s : Finset (Fin n)) (r : ℝ) :
    (∑ i : Fin n, if i ∈ s then r else 0) = (s.card : ℝ) * r := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun i : Fin n => i ∈ s)) = s := by ext; simp
  rw [h]
  simp

noncomputable def splitFace {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n))
    (hs : s.Nonempty) (x : SupportedRealization C) : StellarRealization C s := by
  let m := s.inf' hs x.val
  have hnon : 0 ≤ m := Finset.le_inf' hs _ (fun i _ => x.property.1 i)
  have hle : ∀ i ∈ s, m ≤ x.val i := fun i hi => Finset.inf'_le _ hi
  refine ⟨(fun i => x.val i - if i ∈ s then m else 0, (s.card : ℝ) * m), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simp [hi, sub_nonneg.mpr (hle i hi)]
    · simp [hi, x.property.1 i]
  · exact mul_nonneg (Nat.cast_nonneg _) hnon
  · simp [Finset.sum_sub_distrib, x.property.2.1]
  · obtain ⟨i, hi, eq⟩ := Finset.exists_mem_eq_inf' hs x.val
    exact ⟨i, hi, by change x.val i - (if i ∈ s then m else 0) = 0; simp [hi, m, eq]⟩
  · obtain ⟨f, hf, hx⟩ := x.property.2.2
    refine ⟨f, hf, ?_, ?_⟩
    · intro i hn
      apply hx i
      intro hzero
      by_cases hi : i ∈ s
      · have hm : m = 0 := le_antisymm (hzero ▸ hle i hi) hnon
        exact hn (by simp [hzero, hm])
      · exact hn (by simp [hzero, hi])
    · intro hn i hi
      apply hx i
      intro hzero
      have hm : m = 0 := le_antisymm (hzero ▸ hle i hi) hnon
      exact hn (by simp [hm])

noncomputable def joinFace {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n))
    (hs : s.Nonempty) (z : StellarRealization C s) : SupportedRealization C := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  let r := z.val.2 / (s.card : ℝ)
  refine ⟨fun i => z.val.1 i + if i ∈ s then r else 0, ?_, ?_, ?_⟩
  · intro i
    apply add_nonneg (z.property.1 i)
    split_ifs with hi
    · exact div_nonneg z.property.2.1 (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [Finset.sum_add_distrib, sum_onFace]
    have hh : (s.card : ℝ) * r = z.val.2 := by
      dsimp [r]
      field_simp
    rw [hh]
    exact z.property.2.2.1
  · obtain ⟨f, hf, hold, hnew⟩ := z.property.2.2.2.2
    refine ⟨f, hf, ?_⟩
    intro i hz
    by_cases ho : z.val.1 i = 0
    · by_cases hi : i ∈ s
      · apply hnew _ hi
        intro hh
        exact hz (by simp [ho, hi, r, hh])
      · exact False.elim (hz (by simp [ho, hi]))
    · exact hold i ho

theorem join_split {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n))
    (hs : s.Nonempty) (x : SupportedRealization C) :
    joinFace C s hs (splitFace C s hs x) = x := by
  apply Subtype.ext
  funext i
  let m := s.inf' hs x.val
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  change (x.val i - (if i ∈ s then m else 0)) +
    (if i ∈ s then ((s.card : ℝ) * m) / (s.card : ℝ) else 0) = x.val i
  rw [mul_comm (s.card : ℝ) m, mul_div_cancel_right₀ _ hcard]
  ring

theorem joinFace_min {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n))
    (hs : s.Nonempty) (z : StellarRealization C s) :
    s.inf' hs (joinFace C s hs z).val = z.val.2 / (s.card : ℝ) := by
  apply le_antisymm
  · obtain ⟨i, hi, hz⟩ := z.property.2.2.2.1
    refine (Finset.inf'_le (joinFace C s hs z).val hi).trans ?_
    change (z.val.1 i + if i ∈ s then z.val.2 / (s.card : ℝ) else 0) ≤ _
    simp [hi, hz]
  · apply Finset.le_inf'
    intro i hi
    change _ ≤ (z.val.1 i + if i ∈ s then z.val.2 / (s.card : ℝ) else 0)
    simp [hi, z.property.1 i]

theorem split_join {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n))
    (hs : s.Nonempty) (z : StellarRealization C s) :
    splitFace C s hs (joinFace C s hs z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    change (z.val.1 i + (if i ∈ s then z.val.2 / (s.card : ℝ) else 0)) -
      (if i ∈ s then s.inf' hs (joinFace C s hs z).val else 0) = z.val.1 i
    rw [joinFace_min]
    ring
  · have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
    change (s.card : ℝ) * s.inf' hs (joinFace C s hs z).val = z.val.2
    rw [joinFace_min]
    field_simp

theorem splitFace_continuous {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n))
    (hs : s.Nonempty) :
    Continuous (splitFace C s hs) := by
  apply Continuous.subtype_mk
  have hcoord (i : Fin n) : Continuous (fun x : SupportedRealization C => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hm : Continuous (fun x : SupportedRealization C => s.inf' hs x.val) := by
    have heq : s.inf' hs (fun (i : Fin n) (x : SupportedRealization C) => x.val i) =
        (fun x : SupportedRealization C => s.inf' hs x.val) := by
      funext x
      exact Finset.inf'_apply hs _ x
    rw [← heq]
    exact Continuous.finset_inf' hs (fun i _ => hcoord i)
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    change Continuous (fun x : SupportedRealization C =>
      x.val i - if i ∈ s then s.inf' hs x.val else 0)
    by_cases h : i ∈ s
    · simp only [h, if_true]
      exact (hcoord i).sub hm
    · simpa only [h, if_false, sub_zero] using hcoord i
  · exact continuous_const.mul hm

theorem joinFace_continuous {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n))
    (hs : s.Nonempty) :
    Continuous (joinFace C s hs) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hcoord : Continuous (fun z : StellarRealization C s => z.val.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
  have hnew : Continuous (fun z : StellarRealization C s => z.val.2 / (s.card : ℝ)) :=
    (continuous_snd.comp continuous_subtype_val).div_const _
  change Continuous (fun z : StellarRealization C s =>
    z.val.1 i + if i ∈ s then z.val.2 / (s.card : ℝ) else 0)
  by_cases h : i ∈ s
  · simp only [h, if_true]
    exact hcoord.add hnew
  · simpa only [h, if_false, add_zero] using hcoord

noncomputable def stellarHomeomorph {n : ℕ} (C : Set (Finset (Fin n)))
    (s : Finset (Fin n)) (hs : s.Nonempty) :
    SupportedRealization C ≃ₜ StellarRealization C s where
  toEquiv := ⟨splitFace C s hs, joinFace C s hs, join_split C s hs, split_join C s hs⟩
  continuous_toFun := splitFace_continuous C s hs
  continuous_invFun := joinFace_continuous C s hs

end OMA.MO227079

namespace OMA.MO227079

abbrev StellarPuncture {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n)) :=
  {z : StellarRealization C s // z.val.2 < 1}

def faceDeletedFaces {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n)) :
    Set (Finset (Fin n)) := {f | f ∈ C ∧ ¬ s ⊆ f}

theorem faceDeletedFaces_downward {n : ℕ} {C : Set (Finset (Fin n))}
    (hC : Folding.Downward C) (s : Finset (Fin n)) :
    Folding.Downward (faceDeletedFaces C s) := by
  rintro f ⟨hf, hs⟩ g hgf hg
  exact ⟨hC f hf g hgf hg, fun h => hs (h.trans hgf)⟩

noncomputable def stellarRescale {n : ℕ} (C : Set (Finset (Fin n)))
    (s : Finset (Fin n)) (p : unitInterval × StellarPuncture C s) : StellarPuncture C s := by
  let z := p.2.val
  let t := (p.1 : ℝ)
  let m := z.val.2
  let q := (1 - t) * m
  have ht : 0 ≤ t := p.1.property.1
  have ht' : t ≤ 1 := p.1.property.2
  have hm : 0 ≤ m := z.property.2.1
  have hm' : m < 1 := p.2.property
  have hq : 0 ≤ q := mul_nonneg (sub_nonneg.mpr ht') hm
  have hqm : q ≤ m := by dsimp [q]; nlinarith [mul_nonneg ht hm]
  have hq' : q < 1 := hqm.trans_lt hm'
  let a := (1 - q) / (1 - m)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  refine ⟨⟨(fun i => a * z.val.1 i, q), ?_, hq, ?_, ?_, ?_⟩, hq'⟩
  · intro i
    exact mul_nonneg ha (z.property.1 i)
  · have hz : (∑ i, z.val.1 i) = 1 - m := by
      have := z.property.2.2.1
      dsimp [m]
      linarith
    change (∑ i, a * z.val.1 i) + q = 1
    rw [← Finset.mul_sum, hz]
    have hm'' : 1 - m ≠ 0 := by linarith
    have he : a * (1 - m) = 1 - q := div_mul_cancel₀ _ hm''
    rw [he]
    ring
  · obtain ⟨i, hi, hzi⟩ := z.property.2.2.2.1
    exact ⟨i, hi, by simp [hzi]⟩
  · obtain ⟨f, hf, hold, hnew⟩ := z.property.2.2.2.2
    refine ⟨f, hf, fun i hi => hold i (fun h => hi (by simp [h])), ?_⟩
    exact fun hq₀ => hnew (fun hm₀ => hq₀ (by change m = 0 at hm₀; simp [q, hm₀]))

theorem stellarRescale_continuous {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n)) :
    Continuous (stellarRescale C s) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hc (i : Fin n) : Continuous (fun p : unitInterval × StellarPuncture C s =>
      p.2.val.val.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd))
  have hm : Continuous (fun p : unitInterval × StellarPuncture C s => p.2.val.val.2) :=
    continuous_snd.comp ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)
  have ht : Continuous (fun p : unitInterval × StellarPuncture C s => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hq : Continuous (fun p : unitInterval × StellarPuncture C s =>
      (1 - (p.1 : ℝ)) * p.2.val.val.2) := (continuous_const.sub ht).mul hm
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact ((continuous_const.sub hq).div (continuous_const.sub hm)
      (fun p => sub_ne_zero.mpr (ne_of_gt p.2.property))).mul (hc i)
  · exact hq


abbrev StellarEquator {n : ℕ} (C : Set (Finset (Fin n))) (s : Finset (Fin n)) :=
  {z : StellarPuncture C s // z.val.val.2 = 0}

noncomputable def stellarEquatorHomotopyEquiv {n : ℕ} (C : Set (Finset (Fin n)))
    (s : Finset (Fin n)) :
    ContinuousMap.HomotopyEquiv (StellarPuncture C s) (StellarEquator C s) where
  toFun := ⟨fun z => ⟨stellarRescale C s (1, z), by
    change (1 - (1 : ℝ)) * z.val.val.2 = 0
    simp⟩, ((stellarRescale_continuous C s).comp
      (continuous_const.prodMk continuous_id)).subtype_mk (by
        intro z
        change (1 - (1 : ℝ)) * z.val.val.2 = 0
        simp)⟩
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ⟨({
    toContinuousMap := ⟨stellarRescale C s, stellarRescale_continuous C s⟩
    map_zero_left := fun z => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · funext i
        change (1 - (1 - (0 : ℝ)) * z.val.val.2) / (1 - z.val.val.2) * z.val.val.1 i = _
        simp [div_self (sub_ne_zero.mpr (ne_of_gt z.property))]
      · change (1 - (0 : ℝ)) * z.val.val.2 = _
        simp
    map_one_left := fun _ => rfl
    } : (ContinuousMap.id (StellarPuncture C s)).Homotopy _).symm⟩
  right_inv := by
    refine ⟨?_⟩
    let T : C(StellarEquator C s, StellarEquator C s) :=
      ⟨fun z => ⟨stellarRescale C s (1, z.val), by
        change (1 - (1 : ℝ)) * z.val.val.val.2 = 0
        simp⟩, (((stellarRescale_continuous C s).comp
          (continuous_const.prodMk continuous_subtype_val))).subtype_mk (by
          intro z
          change (1 - (1 : ℝ)) * z.val.val.val.2 = 0
          simp)⟩
    change T.Homotopy (ContinuousMap.id _)
    suffices h : T = ContinuousMap.id _ by rw [h]; exact ContinuousMap.Homotopy.refl _
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change (1 - (1 - (1 : ℝ)) * z.val.val.val.2) / (1 - z.val.val.val.2) *
        z.val.val.val.1 i = z.val.val.val.1 i
      simp [z.property]
    · change (1 - (1 : ℝ)) * z.val.val.val.2 = z.val.val.val.2
      simp [z.property]

def stellarEquatorHomeomorph {n : ℕ} (C : Set (Finset (Fin n)))
    (hC : Folding.Downward C) (s : Finset (Fin n)) :
    StellarEquator C s ≃ₜ SupportedRealization (faceDeletedFaces C s) := by
  let f : StellarEquator C s → SupportedRealization (faceDeletedFaces C s) := fun z =>
    ⟨z.val.val.val.1, z.val.val.property.1, by
      have hz := z.val.val.property.2.2.1
      rw [z.property, add_zero] at hz
      exact hz, by
      obtain ⟨j, hjs, hj⟩ := z.val.val.property.2.2.2.1
      obtain ⟨t, ht, hz, _⟩ := z.val.val.property.2.2.2.2
      have hne : (t.erase j).Nonempty := by
        have hsum := z.val.val.property.2.2.1
        rw [z.property, add_zero] at hsum
        let y : SupportedRealization C :=
          ⟨z.val.val.val.1, z.val.val.property.1, hsum, t, ht, hz⟩
        obtain ⟨i, hi⟩ := realization_has_nonzero y
        exact ⟨i, Finset.mem_erase.mpr ⟨fun he => hi (he.symm ▸ hj), hz i hi⟩⟩
      refine ⟨t.erase j, ⟨hC t ht _ (Finset.erase_subset _ _) hne, ?_⟩, ?_⟩
      · intro h
        simpa using h hjs
      · exact fun i hi => Finset.mem_erase.mpr ⟨fun he => hi (he.symm ▸ hj), hz i hi⟩⟩
  let g : SupportedRealization (faceDeletedFaces C s) → StellarEquator C s := fun x => by
    refine ⟨⟨⟨(x.val, 0), x.property.1, le_rfl, by simpa using x.property.2.1,
      ?_, ?_⟩, zero_lt_one⟩, rfl⟩
    · obtain ⟨t, ⟨_, hst⟩, hxt⟩ := x.property.2.2
      obtain ⟨i, hi, hit⟩ : ∃ i ∈ s, i ∉ t := by simpa [Finset.subset_iff] using hst
      exact ⟨i, hi, by by_contra h; exact hit (hxt i h)⟩
    · obtain ⟨t, ⟨ht, _⟩, hxt⟩ := x.property.2.2
      exact ⟨t, ht, hxt, by simp⟩
  refine ⟨⟨f, g, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl z.property.symm)))
  · intro x
    exact Subtype.ext rfl
  · exact (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  · exact (((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _).subtype_mk _


theorem stellarSecond_le_one {n : ℕ} {C : Set (Finset (Fin n))} {s : Finset (Fin n)}
    (z : StellarRealization C s) : z.val.2 ≤ 1 := by
  have hsum := z.property.2.2.1
  have hnon : 0 ≤ ∑ i, z.val.1 i := Finset.sum_nonneg fun i _ => z.property.1 i
  linarith

theorem stellarSecond_eq_one_unique {n : ℕ} {C : Set (Finset (Fin n))} {s : Finset (Fin n)}
    {z w : StellarRealization C s} (hz : z.val.2 = 1) (hw : w.val.2 = 1) : z = w := by
  have hzero (u : StellarRealization C s) (hu : u.val.2 = 1) (i : Fin n) : u.val.1 i = 0 := by
    have hsum := u.property.2.2.1
    have hi : u.val.1 i ≤ ∑ j, u.val.1 j :=
      Finset.single_le_sum (fun j _ => u.property.1 j) (Finset.mem_univ i)
    linarith [u.property.1 i]
  exact Subtype.ext (Prod.ext (funext fun i => (hzero z hz i).trans (hzero w hw i).symm)
    (hz.trans hw.symm))

noncomputable def stellarPunctureHomeomorph {n : ℕ} (C : Set (Finset (Fin n)))
    (s : Finset (Fin n)) (hs : s.Nonempty) (x : SupportedRealization C)
    (hx : (splitFace C s hs x).val.2 = 1) :
    {y : SupportedRealization C // y ≠ x} ≃ₜ StellarPuncture C s := by
  let e := stellarHomeomorph C s hs
  have h (y : SupportedRealization C) : y ≠ x ↔ (e y).val.2 < 1 := by
    constructor
    · intro hy
      refine lt_of_le_of_ne (stellarSecond_le_one (e y)) ?_
      intro h₁
      exact hy (e.injective (stellarSecond_eq_one_unique h₁ hx))
    · intro hy he
      subst y
      exact (ne_of_lt hy) hx
  exact e.subtype h

noncomputable def faceBarycenter {n : ℕ} (C : Set (Finset (Fin n)))
    (s : Finset (Fin n)) (hs : s.Nonempty) (hCs : s ∈ C) :
    StellarRealization C s :=
  ⟨(fun _ => 0, 1), fun _ => le_rfl, zero_le_one, by simp,
    by obtain ⟨i, hi⟩ := hs; exact ⟨i, hi, rfl⟩,
    s, hCs, by simp, fun _ => Finset.Subset.rfl⟩

theorem faceBarycenter_support {n : ℕ} (C : Set (Finset (Fin n)))
    (s : Finset (Fin n)) (hs : s.Nonempty) (hCs : s ∈ C) (i : Fin n) :
    (joinFace C s hs (faceBarycenter C s hs hCs)).val i ≠ 0 ↔ i ∈ s := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  change 0 + (if i ∈ s then 1 / (s.card : ℝ) else 0) ≠ 0 ↔ i ∈ s
  by_cases hi : i ∈ s <;> simp [hi, hcard]

noncomputable def punctureFaceDeletionEquiv {n : ℕ} (C : Set (Finset (Fin n)))
    (hC : Folding.Downward C) (s : Finset (Fin n)) (hs : s.Nonempty)
    (hCs : s ∈ C) (x : SupportedRealization C)
    (hx : ∀ i, x.val i ≠ 0 ↔ i ∈ s) :
    ContinuousMap.HomotopyEquiv {y : SupportedRealization C // y ≠ x}
      (SupportedRealization (faceDeletedFaces C s)) := by
  let xₛ := joinFace C s hs (faceBarycenter C s hs hCs)
  have horbit (i : Fin n) : x.val i ≠ 0 ↔ xₛ.val i ≠ 0 :=
    (hx i).trans (faceBarycenter_support C s hs hCs i).symm
  have hzero (i : Fin n) : x.val i = 0 ↔ xₛ.val i = 0 := by
    simpa only [not_not] using not_congr (horbit i)
  let e := (sameSupport_orbit x xₛ hzero).choose
  have he : e x = xₛ := (sameSupport_orbit x xₛ hzero).choose_spec
  let hom : {y : SupportedRealization C // y ≠ x} ≃ₜ
      {y : SupportedRealization C // y ≠ xₛ} :=
    e.subtype (fun y => by rw [← he]; exact e.injective.ne_iff.symm)
  have hsplit : (splitFace C s hs xₛ).val.2 = 1 := by
    dsimp [xₛ]
    rw [split_join]
    rfl
  exact hom.toHomotopyEquiv.trans ((stellarPunctureHomeomorph C s hs xₛ hsplit).toHomotopyEquiv.trans
    ((stellarEquatorHomotopyEquiv C s).trans (stellarEquatorHomeomorph C hC s).toHomotopyEquiv))


theorem Folding.anyPunctureStripReduction {k : ℕ} (x : SupportedRealization (ambient (k := k))) :
    ∃ s ∈ ambient (k := k), ∃ D, D ⊆ faceDeletedFaces ambient s ∧ Downward D ∧
      (∀ f ∈ D, f.card ≤ 2) ∧
      Nonempty (ContinuousMap.HomotopyEquiv {y : SupportedRealization ambient // y ≠ x}
        (SupportedRealization D)) := by
  classical
  let s := Finset.univ.filter (fun i : Vert k => x.val i ≠ 0)
  have hs (i : Vert k) : x.val i ≠ 0 ↔ i ∈ s := by simp [s]
  obtain ⟨i, hi⟩ := realization_has_nonzero x
  have hne : s.Nonempty := ⟨i, (hs i).mp hi⟩
  obtain ⟨f, hf, hx⟩ := x.property.2.2
  have hsf : s ⊆ f := fun j hj => hx j ((hs j).mpr hj)
  have hCs : s ∈ ambient := ambient_downward f hf s hsf hne
  let dd := faceDeletedFaces (ambient (k := k)) s
  obtain ⟨D, hsub, hD, hcard, ⟨e⟩⟩ :=
    stripReduction dd (faceDeletedFaces_downward ambient_downward s) (fun _ hf => hf.1)
  exact ⟨s, hCs, D, hsub, hD, hcard,
    ⟨(punctureFaceDeletionEquiv ambient ambient_downward s hne hCs x hs).trans e⟩⟩

end OMA.MO227079

namespace OMA.MO227079.Folding

theorem collapseFamily_exact {n : ℕ} {ι : Type} [DecidableEq ι]
    (a b c : ι → Fin n) (hab : ∀ i, a i ≠ b i) (hac : ∀ i, a i ≠ c i)
    (hbc : ∀ i, b i ≠ c i) (C : Set (Finset (Fin n))) (hC : Downward C)
    (free : ∀ i, ∀ f ∈ C, a i ∈ f → b i ∈ f → f ⊆ {a i, b i, c i})
    (distinct : Function.Injective (fun i => ({a i, b i, c i} : Finset (Fin n))))
    (indices : Finset ι) :
    ∃ D : Set (Finset (Fin n)), Downward D ∧
      (∀ f, f ∈ D ↔ f ∈ C ∧ ∀ i ∈ indices, ({a i, b i, c i} : Finset (Fin n)) ∈ C →
        ¬ (a i ∈ f ∧ b i ∈ f)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (SupportedRealization C) (SupportedRealization D)) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    exact ⟨C, hC, by simp, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
  | @insert i indices hi ih =>
    obtain ⟨D, hD, hchar, ⟨e⟩⟩ := ih
    have ht : ({a i, b i, c i} : Finset (Fin n)) ∈ D ↔
        ({a i, b i, c i} : Finset (Fin n)) ∈ C := by
      rw [hchar]
      refine ⟨And.left, fun hf => ⟨hf, ?_⟩⟩
      intro j hj _ ⟨haj, hbj⟩
      have hsub := free j _ hf haj hbj
      have hc₁ : ({a i, b i, c i} : Finset (Fin n)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hab i, hac i, hbc i]
      have hc₂ : ({a j, b j, c j} : Finset (Fin n)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hab j, hac j, hbc j]
      have hij := distinct (Finset.eq_of_subset_of_card_le hsub (by rw [hc₁, hc₂]))
      exact hi (hij.symm ▸ hj)
    by_cases hm : ({a i, b i, c i} : Finset (Fin n)) ∈ C
    · let E := edgeDeleted D (a i) (b i)
      refine ⟨E, edgeDeleted_downward hD _ _, ?_, ⟨e.trans
        (freeEdgeHomotopyEquiv D (a i) (b i) (c i) (hab i) (hac i) (hbc i)
          (ht.mpr hm) (fun f hf => free i f ((hchar f).mp hf).1) hD)⟩⟩
      intro f
      change f ∈ D ∧ ¬ (a i ∈ f ∧ b i ∈ f) ↔ _
      rw [hchar]
      simp only [Finset.forall_mem_insert, hm, true_implies]
      tauto
    · refine ⟨D, hD, fun f => ?_, ⟨e⟩⟩
      rw [hchar]
      simp [hm]


def highRemainder {k : ℕ} (C : Set (Finset (Vert k))) : Set (Finset (Vert k)) :=
  {f | f ∈ C ∧ ∀ i : Polygon k, high i ∈ C → ¬ upperEdge i ⊆ f}

def stripRemainder {k : ℕ} (C : Set (Finset (Vert k))) : Set (Finset (Vert k)) :=
  {f | f ∈ highRemainder C ∧ ∀ i : Polygon k, low i ∈ highRemainder C → ¬ diagonal i ⊆ f}

theorem exactStripReduction {k : ℕ} (C : Set (Finset (Vert k))) (hC : Downward C)
    (sub : C ⊆ ambient) :
    Downward (stripRemainder C) ∧
    (∀ f ∈ stripRemainder C, f.card ≤ 2) ∧
    Nonempty (ContinuousMap.HomotopyEquiv (SupportedRealization C)
      (SupportedRealization (stripRemainder C))) := by
  have highInj : Function.Injective (high (k := k)) := by
    intro i j h
    exact upperEdge_unique_high i j (by
      rw [← h]
      simp [upperEdge, high, Finset.insert_subset_iff])
  have lowInj : Function.Injective (low (k := k)) := by
    intro i j h
    exact diagonal_unique_low i j (by
      rw [← h]
      simp [diagonal, low, Finset.insert_subset_iff])
  obtain ⟨D, hD, hchar, ⟨upperIso⟩⟩ :=
    collapseFamily_exact top (fun i => top (next i)) fold
      (fun i h => next_ne i (top_injective h).symm)
      (fun i => (fold_ne_top i i).symm)
      (fun i => (fold_ne_top i (next i)).symm)
      C hC (fun i f hf => freeUpper i f (sub hf)) highInj Finset.univ
  have hDe : D = highRemainder C := by
    ext f
    simpa [highRemainder, high, upperEdge, Finset.insert_subset_iff] using hchar f
  subst D
  have hsub (f) (hf : f ∈ highRemainder C) : f ∈ ambient := sub hf.1
  have noHigh (i : Polygon k) : high i ∉ highRemainder C := by
    intro h
    exact h.2 i h.1 (by simp [upperEdge, high, Finset.insert_subset_iff])
  have lowEq (i : Polygon k) :
      ({fold i, top (next i), fold (next i)} : Finset (Vert k)) = low i := by
    ext v
    simp [low, or_comm]
  obtain ⟨E, hE, hechar, ⟨lowerIso⟩⟩ :=
    collapseFamily_exact fold (fun i => top (next i)) (fun i => fold (next i))
      (fun i => fold_ne_top i (next i)) fold_ne_next
      (fun i => (fold_ne_top (next i) (next i)).symm)
      (highRemainder C) hD (fun i f hf ha hb => by
        rw [lowEq]
        exact freeLower hsub noHigh i f hf ha hb)
      (fun i j h => lowInj (by simpa only [lowEq] using h)) Finset.univ
  have hEe : E = stripRemainder C := by
    ext f
    simpa [stripRemainder, lowEq, diagonal, Finset.insert_subset_iff] using hechar f
  subst E
  refine ⟨hE, ?_, ⟨upperIso.trans lowerIso⟩⟩
  intro f hf
  obtain ⟨t, ht, hft⟩ := hsub f hf.1
  by_contra! h
  have hcard : t.card ≤ f.card := by rw [triangle_card ht]; omega
  have he := Finset.eq_of_subset_of_card_le hft hcard
  have htE : t ∈ stripRemainder C := he ▸ hf
  rw [triangles, Finset.mem_union] at ht
  rcases ht with hh | hl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact noHigh i htE.1
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact htE.2 i htE.1 (by simp [diagonal, low, Finset.insert_subset_iff])


theorem anyPunctureExactStrip {k : ℕ} (x : SupportedRealization (ambient (k := k))) :
    ∃ s ∈ ambient (k := k),
      (∀ i, x.val i ≠ 0 ↔ i ∈ s) ∧
      Nonempty (ContinuousMap.HomotopyEquiv {y : SupportedRealization ambient // y ≠ x}
        (SupportedRealization (stripRemainder (faceDeletedFaces ambient s)))) := by
  classical
  let s := Finset.univ.filter (fun i : Vert k => x.val i ≠ 0)
  have hs (i : Vert k) : x.val i ≠ 0 ↔ i ∈ s := by simp [s]
  obtain ⟨i, hi⟩ := realization_has_nonzero x
  have hne : s.Nonempty := ⟨i, (hs i).mp hi⟩
  obtain ⟨f, hf, hx⟩ := x.property.2.2
  have hsf : s ⊆ f := fun j hj => hx j ((hs j).mpr hj)
  have hCs : s ∈ ambient := ambient_downward f hf s hsf hne
  obtain ⟨_, _, ⟨e⟩⟩ := exactStripReduction (faceDeletedFaces ambient s)
    (faceDeletedFaces_downward ambient_downward s) (fun _ hf => hf.1)
  exact ⟨s, hCs, hs, ⟨(punctureFaceDeletionEquiv ambient ambient_downward s hne hCs x hs).trans e⟩⟩

end OMA.MO227079.Folding

namespace OMA.MO227079

abbrev GraphVertex {n : ℕ} (D : Set (Finset (Fin n))) :=
  {i : Fin n // ({i} : Finset (Fin n)) ∈ D}

abbrev GraphEdge {n : ℕ} (D : Set (Finset (Fin n))) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ∈ D}

noncomputable def graphVertexPoint {n : ℕ} {D : Set (Finset (Fin n))}
    (v : GraphVertex D) : SupportedRealization D :=
  ⟨fun j => if j = v.val then 1 else 0,
    fun j => by by_cases h : j = v.val <;> simp [h], by simp,
    {v.val}, v.property, fun i hi => by by_contra h; exact hi (by simpa using h)⟩

noncomputable def graphEdgePoint {n : ℕ} {D : Set (Finset (Fin n))}
    (e : GraphEdge D) (t : unitInterval) : SupportedRealization D := by
  let u := e.val.1
  let v := e.val.2
  have hne : u ≠ v := ne_of_lt e.property.1
  refine ⟨fun j => (if j = u then 1 - (t : ℝ) else 0) + (if j = v then (t : ℝ) else 0),
    ?_, ?_, {u, v}, e.property.2, ?_⟩
  · intro j
    apply add_nonneg <;> split_ifs
    · exact sub_nonneg.mpr t.property.2
    · exact le_rfl
    · exact t.property.1
    · exact le_rfl
  · rw [Finset.sum_add_distrib]
    simp
  · intro j hj
    by_contra h
    have hu : j ≠ u := fun eq => h (by simp [eq])
    have hv : j ≠ v := fun eq => h (by simp [eq])
    exact hj (by simp [hu, hv])

theorem graphEdgePoint_continuous {n : ℕ} {D : Set (Finset (Fin n))}
    (e : GraphEdge D) : Continuous (graphEdgePoint e) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun t : unitInterval =>
    (if j = e.val.1 then 1 - (t : ℝ) else 0) + (if j = e.val.2 then (t : ℝ) else 0))
  apply Continuous.add
  · split_ifs
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_const
  · split_ifs
    · exact continuous_subtype_val
    · exact continuous_const

theorem graphEdge_endpoints {n : ℕ} {D : Set (Finset (Fin n))} (hD : Folding.Downward D)
    (e : GraphEdge D) :
    ∃ u v : GraphVertex D, u.val = e.val.1 ∧ v.val = e.val.2 ∧
      graphEdgePoint e 0 = graphVertexPoint u ∧ graphEdgePoint e 1 = graphVertexPoint v := by
  have hu : ({e.val.1} : Finset (Fin n)) ∈ D :=
    hD _ e.property.2 _ (by simp) (by simp)
  have hv : ({e.val.2} : Finset (Fin n)) ∈ D :=
    hD _ e.property.2 _ (by simp) (by simp)
  refine ⟨⟨e.val.1, hu⟩, ⟨e.val.2, hv⟩, rfl, rfl, ?_, ?_⟩
  · apply Subtype.ext
    funext j
    change (if j = e.val.1 then 1 - (0 : ℝ) else 0) + (if j = e.val.2 then 0 else 0) = _
    simp [graphVertexPoint]
  · apply Subtype.ext
    funext j
    change (if j = e.val.1 then 1 - (1 : ℝ) else 0) + (if j = e.val.2 then 1 else 0) = _
    simp [graphVertexPoint]


theorem graphPoint_cases {n : ℕ} {D : Set (Finset (Fin n))}
    (hcard : ∀ f ∈ D, f.card ≤ 2) (x : SupportedRealization D) :
    (∃ v, graphVertexPoint v = x) ∨ (∃ e t, graphEdgePoint e t = x) := by
  obtain ⟨f, hf, hx⟩ := x.property.2.2
  obtain ⟨j, hj⟩ := realization_has_nonzero x
  have hfne : f.Nonempty := ⟨j, hx j hj⟩
  have hfpos := hfne.card_pos
  have hfc := hcard f hf
  have hsum : ∑ i ∈ f, x.val i = 1 := by
    refine Eq.trans ?_ x.property.2.1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    by_contra hn
    exact hi (hx i hn)
  have cardcases : f.card = 1 ∨ f.card = 2 := by omega
  rcases cardcases with hc | hc
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    left
    refine ⟨⟨v, hf⟩, ?_⟩
    simp only [Finset.sum_singleton] at hsum
    apply Subtype.ext
    funext i
    change (if i = v then 1 else 0) = x.val i
    by_cases hi : i = v
    · simp [hi, hsum]
    · rw [if_neg hi]
      by_contra hn
      exact hi (Finset.mem_singleton.mp (hx i (Ne.symm hn)))
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have hcase (u v : Fin n) (huv : u < v) (hf' : ({u, v} : Finset (Fin n)) ∈ D)
        (hs : x.val u + x.val v = 1) (hsupp : ∀ i, x.val i ≠ 0 → i ∈ ({u, v} : Finset (Fin n))) :
        ∃ e t, graphEdgePoint e t = x := by
      let t : unitInterval := ⟨x.val v, x.property.1 _, by linarith [x.property.1 u]⟩
      refine ⟨⟨(u, v), huv, hf'⟩, t, ?_⟩
      apply Subtype.ext
      funext i
      change (if i = u then 1 - x.val v else 0) + (if i = v then x.val v else 0) = x.val i
      by_cases hi : i = u
      · subst i
        rw [if_pos rfl, if_neg huv.ne, add_zero]
        linarith
      · by_cases hj : i = v
        · simp [hj, huv.ne.symm]
        · simp only [hi, hj, if_false, zero_add]
          by_contra hn
          have := hsupp i (Ne.symm hn)
          simp [hi, hj] at this
    have habsum : x.val a + x.val b = 1 := by simpa [hab] using hsum
    right
    rcases lt_or_gt_of_ne hab with h | h
    · exact hcase a b h hf habsum hx
    · exact hcase b a h (by simpa [Finset.pair_comm] using hf)
        (by simpa [add_comm] using habsum) (by simpa [Finset.pair_comm] using hx)


abbrev GraphCharts {n : ℕ} (D : Set (Finset (Fin n))) :=
  GraphVertex D ⊕ (GraphEdge D × unitInterval)

noncomputable def graphChart {n : ℕ} (D : Set (Finset (Fin n))) :
    GraphCharts D → SupportedRealization D :=
  Sum.elim graphVertexPoint fun p => graphEdgePoint p.1 p.2

theorem graphChart_continuous {n : ℕ} (D : Set (Finset (Fin n))) :
    Continuous (graphChart D) := continuous_sum_dom.mpr
  ⟨continuous_of_discreteTopology, continuous_prod_of_discrete_left.mpr graphEdgePoint_continuous⟩

theorem graphChart_surjective {n : ℕ} {D : Set (Finset (Fin n))}
    (hcard : ∀ f ∈ D, f.card ≤ 2) : Function.Surjective (graphChart D) := by
  intro x
  rcases graphPoint_cases hcard x with ⟨v, hv⟩ | ⟨e, t, he⟩
  · exact ⟨.inl v, hv⟩
  · exact ⟨.inr (e, t), he⟩

theorem graphChart_quotient {n : ℕ} {D : Set (Finset (Fin n))}
    (hcard : ∀ f ∈ D, f.card ≤ 2) : Topology.IsQuotientMap (graphChart D) := by
  have : CompactSpace (GraphVertex D) := Finite.compactSpace
  have : CompactSpace (GraphEdge D) := Finite.compactSpace
  have hc := graphChart_continuous D
  exact hc.isClosedMap.isQuotientMap hc (graphChart_surjective hcard)


def graphSource {n : ℕ} {D : Set (Finset (Fin n))} (hD : Folding.Downward D)
    (e : GraphEdge D) : GraphVertex D :=
  ⟨e.val.1, hD _ e.property.2 _ (by simp) (by simp)⟩

def graphTarget {n : ℕ} {D : Set (Finset (Fin n))} (hD : Folding.Downward D)
    (e : GraphEdge D) : GraphVertex D :=
  ⟨e.val.2, hD _ e.property.2 _ (by simp) (by simp)⟩

theorem graphEdge_zero {n : ℕ} {D : Set (Finset (Fin n))} (hD : Folding.Downward D)
    (e : GraphEdge D) : graphEdgePoint e 0 = graphVertexPoint (graphSource hD e) := by
  obtain ⟨u, _, hu, _, h₀, _⟩ := graphEdge_endpoints hD e
  exact h₀.trans (congrArg graphVertexPoint (Subtype.ext hu))

theorem graphEdge_one {n : ℕ} {D : Set (Finset (Fin n))} (hD : Folding.Downward D)
    (e : GraphEdge D) : graphEdgePoint e 1 = graphVertexPoint (graphTarget hD e) := by
  obtain ⟨_, v, _, hv, _, h₁⟩ := graphEdge_endpoints hD e
  exact h₁.trans (congrArg graphVertexPoint (Subtype.ext hv))

theorem graphVertexPoint_injective {n : ℕ} {D : Set (Finset (Fin n))} :
    Function.Injective (graphVertexPoint (D := D)) := by
  intro u v h
  apply Subtype.ext
  have hh := congrArg (fun z : SupportedRealization D => z.val u.val) h
  change (if u.val = u.val then (1 : ℝ) else 0) = (if u.val = v.val then 1 else 0) at hh
  by_contra hne
  simp [hne] at hh

theorem graphEdgePoint_support {n : ℕ} {D : Set (Finset (Fin n))}
    (e : GraphEdge D) (t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1)
    (i : Fin n) :
    (graphEdgePoint e t).val i ≠ 0 ↔ i ∈ ({e.val.1, e.val.2} : Finset (Fin n)) := by
  have hn₀ : (t : ℝ) ≠ 0 := fun h => ht₀ (Subtype.ext h)
  have hn₁ : (t : ℝ) ≠ 1 := fun h => ht₁ (Subtype.ext h)
  have hlt := e.property.1
  change ((if i = e.val.1 then 1 - (t : ℝ) else 0) +
    (if i = e.val.2 then (t : ℝ) else 0)) ≠ 0 ↔ _
  by_cases hi : i = e.val.1
  · simp [hi, hlt.ne, sub_ne_zero.mpr hn₁.symm]
  · by_cases hj : i = e.val.2
    · simp [hj, hlt.ne.symm, hn₀]
    · simp [hi, hj]

theorem graphEdgePoint_ne_vertex {n : ℕ} {D : Set (Finset (Fin n))}
    (e : GraphEdge D) (t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1)
    (v : GraphVertex D) : graphEdgePoint e t ≠ graphVertexPoint v := by
  intro h
  have he (i : Fin n) (hi : i ∈ ({e.val.1, e.val.2} : Finset (Fin n))) : i = v.val := by
    have hh := (graphEdgePoint_support e t ht₀ ht₁ i).mpr hi
    rw [h] at hh
    by_contra hn
    exact hh (by change (if i = v.val then (1 : ℝ) else 0) = 0; simp [hn])
  exact e.property.1.ne ((he _ (by simp)).trans (he _ (by simp)).symm)

theorem graphEdgePoint_interior_inj {n : ℕ} {D : Set (Finset (Fin n))}
    (e e' : GraphEdge D) (t t' : unitInterval)
    (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) (ht'₀ : t' ≠ 0) (ht'₁ : t' ≠ 1)
    (h : graphEdgePoint e t = graphEdgePoint e' t') : e = e' ∧ t = t' := by
  have hp : ({e.val.1, e.val.2} : Finset (Fin n)) = {e'.val.1, e'.val.2} := by
    ext i
    rw [← graphEdgePoint_support e t ht₀ ht₁, ← graphEdgePoint_support e' t' ht'₀ ht'₁, h]
  have he : e = e' := by
    have h₀ : e.val.1 ∈ ({e'.val.1, e'.val.2} : Finset (Fin n)) := by rw [← hp]; simp
    have h₁ : e.val.2 ∈ ({e'.val.1, e'.val.2} : Finset (Fin n)) := by rw [← hp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₀ h₁
    have hlt := e.property.1
    have hlt' := e'.property.1
    apply Subtype.ext
    apply Prod.ext
    · rcases h₀ with h₀ | h₀
      · exact h₀
      · rcases h₁ with h₁ | h₁ <;> omega
    · rcases h₁ with h₁ | h₁
      · rcases h₀ with h₀ | h₀ <;> omega
      · exact h₁
  subst e'
  have hh := congrArg (fun z : SupportedRealization D => z.val e.val.2) h
  change ((if e.val.2 = e.val.1 then 1 - (t : ℝ) else 0) + (if e.val.2 = e.val.2 then (t : ℝ) else 0)) =
    (if e.val.2 = e.val.1 then 1 - (t' : ℝ) else 0) + (if e.val.2 = e.val.2 then (t' : ℝ) else 0) at hh
  exact ⟨rfl, Subtype.ext (by simpa [e.property.1.ne.symm] using hh)⟩


noncomputable def graphChartLabel {n : ℕ} {D : Set (Finset (Fin n))} (hD : Folding.Downward D) :
    GraphCharts D → GraphCharts D
  | .inl v => .inl v
  | .inr (e, t) =>
    if t = 0 then .inl (graphSource hD e)
    else if t = 1 then .inl (graphTarget hD e)
    else .inr (e, t)

theorem graphChartLabel_factor {n : ℕ} {D : Set (Finset (Fin n))} (hD : Folding.Downward D)
    {p q : GraphCharts D} (he : graphChart D p = graphChart D q) :
    graphChartLabel hD p = graphChartLabel hD q := by
  have normalize (r : GraphCharts D) :
      graphChart D (graphChartLabel hD r) = graphChart D r ∧
      (∀ e t, graphChartLabel hD r = .inr (e, t) → t ≠ 0 ∧ t ≠ 1) := by
    rcases r with a | ⟨e, t⟩
    · simp [graphChartLabel]
    · by_cases ht₀ : t = 0
      · subst t
        simp [graphChartLabel, graphChart, graphEdge_zero hD]
      · by_cases ht₁ : t = 1
        · subst t
          simp [graphChartLabel, graphChart, graphEdge_one hD]
        · refine ⟨by simp [graphChartLabel, ht₀, ht₁], ?_⟩
          intro e' t' ht
          have hs : (Sum.inr (e, t) : GraphCharts D) = .inr (e', t') := by
            simpa [graphChartLabel, ht₀, ht₁] using ht
          have hpair := Sum.inr.inj hs
          cases hpair
          exact ⟨ht₀, ht₁⟩
  obtain ⟨hp, hp'⟩ := normalize p
  obtain ⟨hq, hq'⟩ := normalize q
  have hh := hp.trans (he.trans hq.symm)
  rcases ep : graphChartLabel hD p with v | ⟨e, t⟩ <;>
    rcases eq : graphChartLabel hD q with w | ⟨d, u⟩ <;> rw [ep, eq] at hh
  · exact congrArg Sum.inl (graphVertexPoint_injective hh)
  · exact False.elim (graphEdgePoint_ne_vertex d u (hq' d u eq).1 (hq' d u eq).2 v hh.symm)
  · exact False.elim (graphEdgePoint_ne_vertex e t (hp' e t ep).1 (hp' e t ep).2 w hh)
  · obtain ⟨rfl, rfl⟩ := graphEdgePoint_interior_inj e d t u
      (hp' e t ep).1 (hp' e t ep).2 (hq' d u eq).1 (hq' d u eq).2 hh
    rfl

noncomputable def graphGlue {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (hcard : ∀ f ∈ D, f.card ≤ 2)
    {Y : Type*} [TopologicalSpace Y] (v : GraphVertex D → Y)
    (paths : GraphEdge D → C(unitInterval, Y))
    (start : ∀ e, paths e 0 = v (graphSource hD e))
    (finish : ∀ e, paths e 1 = v (graphTarget hD e)) :
    {g : C(SupportedRealization D, Y) //
      (∀ i, g (graphVertexPoint i) = v i) ∧ (∀ e t, g (graphEdgePoint e t) = paths e t)} := by
  let F : GraphCharts D → Y := Sum.elim v fun p => paths p.1 p.2
  have hnorm (p : GraphCharts D) : F (graphChartLabel hD p) = F p := by
    rcases p with i | ⟨e, t⟩
    · rfl
    · by_cases h₀ : t = 0
      · subst t
        simpa [F, graphChartLabel] using (start e).symm
      · by_cases h₁ : t = 1
        · subst t
          simpa [F, graphChartLabel] using (finish e).symm
        · simp [graphChartLabel, h₀, h₁]
  let G := fun x => F ((graphChart_surjective hcard x).choose)
  have he (p : GraphCharts D) : G (graphChart D p) = F p := by
    let q := (graphChart_surjective hcard (graphChart D p)).choose
    have hq : graphChart D q = graphChart D p :=
      (graphChart_surjective hcard (graphChart D p)).choose_spec
    exact (hnorm q).symm.trans
      ((congrArg F (graphChartLabel_factor hD hq)).trans (hnorm p))
  have hg : Continuous G := by
    apply (graphChart_quotient hcard).continuous_iff.mpr
    have heq : G ∘ graphChart D = F := funext he
    rw [heq]
    exact continuous_sum_dom.mpr
      ⟨continuous_of_discreteTopology, continuous_prod_of_discrete_left.mpr
        (fun e => (paths e).continuous)⟩
  exact ⟨⟨G, hg⟩, fun i => he (.inl i), fun e t => he (.inr (e, t))⟩

end OMA.MO227079

namespace OMA.MO227079

abbrev Circle := AddCircle (1 : ℝ)

def CircleModTwo {X : Type*} [TopologicalSpace X] (f g : C(X, Circle)) : Prop :=
  ∃ h : C(X, Circle), f - g = h + h

def circleModTwoSetoid (X : Type*) [TopologicalSpace X] : Setoid C(X, Circle) where
  r := CircleModTwo
  iseqv := by
    constructor
    · intro f
      exact ⟨0, by simp⟩
    · rintro f g ⟨h, hh⟩
      exact ⟨-h, by calc
        g - f = -(f - g) := by abel
        _ = -h + -h := by rw [hh]; abel⟩
    · rintro f g k ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by calc
        f - k = (f - g) + (g - k) := by abel
        _ = (a + b) + (a + b) := by rw [ha, hb]; abel⟩

def CircleModTwoClasses (X : Type*) [TopologicalSpace X] :=
  Quotient (circleModTwoSetoid X)


theorem circleModTwo_of_homotopy {X : Type*} [TopologicalSpace X]
    {f g : C(X, Circle)} (H : f.Homotopy g) : CircleModTwo f g := by
  let cover : IsCoveringMap (QuotientAddGroup.mk : ℝ → Circle) :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  let K : C(unitInterval × X, Circle) :=
    ⟨fun p => f p.2 - H p, (f.continuous.comp continuous_snd).sub H.continuous⟩
  have h₀ (x : X) : K (0, x) = QuotientAddGroup.mk (0 : ℝ) := by
    change f x - H (0, x) = _
    rw [H.apply_zero, sub_self]
    rfl
  let L := cover.liftHomotopy K (0 : C(X, ℝ)) h₀
  let h : C(X, Circle) :=
    ⟨fun x => QuotientAddGroup.mk (L (1, x) / 2),
      cover.continuous.comp ((L.continuous.comp
        (continuous_const.prodMk continuous_id)).div_const 2)⟩
  refine ⟨h, ContinuousMap.ext fun x => ?_⟩
  change f x - g x = QuotientAddGroup.mk (L (1, x) / 2) + QuotientAddGroup.mk (L (1, x) / 2)
  rw [← QuotientAddGroup.mk_add, show L (1, x) / 2 + L (1, x) / 2 = L (1, x) by ring]
  have hL := cover.liftHomotopy_lifts K (0 : C(X, ℝ)) h₀
  have h1 := congrFun hL (1, x)
  change QuotientAddGroup.mk (L (1, x)) = f x - H (1, x) at h1
  rw [H.apply_one] at h1
  exact h1.symm


def circleModTwoPrecomp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (u : C(X, Y)) : CircleModTwoClasses Y → CircleModTwoClasses X :=
  Quotient.map (fun f => f.comp u) (by
    intro f g hfg
    obtain ⟨h, eq⟩ := hfg
    exact ⟨h.comp u, ContinuousMap.ext fun x =>
      congrArg (fun k : C(Y, Circle) => k (u x)) eq⟩)

noncomputable def circleModTwoEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : CircleModTwoClasses X ≃ CircleModTwoClasses Y where
  toFun := circleModTwoPrecomp e.invFun
  invFun := circleModTwoPrecomp e.toFun
  left_inv := by
    intro cls
    induction cls using Quotient.inductionOn with
    | _ f =>
      apply Quotient.sound
      exact circleModTwo_of_homotopy
        ((ContinuousMap.Homotopy.refl f).comp e.left_inv.some)
  right_inv := by
    intro cls
    induction cls using Quotient.inductionOn with
    | _ f =>
      apply Quotient.sound
      exact circleModTwo_of_homotopy
        ((ContinuousMap.Homotopy.refl f).comp e.right_inv.some)



theorem circleCover : IsCoveringMap (QuotientAddGroup.mk : ℝ → Circle) :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap

theorem realCircleProjection_zero (x : ℝ) :
    (QuotientAddGroup.mk x : Circle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  change QuotientAddGroup.mk x = (QuotientAddGroup.mk 0 : Circle) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, sub_zero, AddSubgroup.mem_zmultiples_iff]
  simp [zsmul_eq_mul]

def punctureHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : ({p : X // p ≠ x} ≃ₜ {q : Y // q ≠ e x}) where
  toEquiv :=
    { toFun := fun p => ⟨e p, fun h => p.property (e.injective h)⟩
      invFun := fun q => ⟨e.symm q, fun h => q.property (by simpa using congrArg e h)⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q) }
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

noncomputable def punctureParityCard {X : Type*} [TopologicalSpace X] (x : X) : ℕ :=
  Nat.card (CircleModTwoClasses {p : X // p ≠ x})

theorem punctureParityCard_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : punctureParityCard x = punctureParityCard (e x) :=
  Nat.card_congr (circleModTwoEquiv (punctureHomeomorph e x).toHomotopyEquiv)

end OMA.MO227079

namespace OMA.MO227079

noncomputable def graphVertexLift {n : ℕ} {D : Set (Finset (Fin n))}
    (f : C(SupportedRealization D, Circle)) (v : GraphVertex D) : ℝ :=
  (QuotientAddGroup.mk_surjective (f (graphVertexPoint v))).choose

theorem graphVertexLift_spec {n : ℕ} {D : Set (Finset (Fin n))}
    (f : C(SupportedRealization D, Circle)) (v : GraphVertex D) :
    (QuotientAddGroup.mk (graphVertexLift f v) : Circle) = f (graphVertexPoint v) :=
  (QuotientAddGroup.mk_surjective (f (graphVertexPoint v))).choose_spec

theorem graphLiftExists {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (f : C(SupportedRealization D, Circle)) (e : GraphEdge D) :
    ∃ p : C(unitInterval, ℝ), (∀ t, (QuotientAddGroup.mk (p t) : Circle) =
      f (graphEdgePoint e t)) ∧ p 0 = graphVertexLift f (graphSource hD e) := by
  let p : C(unitInterval, Circle) :=
    ⟨fun t => f (graphEdgePoint e t), f.continuous.comp (graphEdgePoint_continuous e)⟩
  have h₀ : p 0 = QuotientAddGroup.mk (graphVertexLift f (graphSource hD e)) := by
    change f (graphEdgePoint e 0) = _
    rw [graphEdge_zero hD, graphVertexLift_spec]
  obtain ⟨q, hq, hq₀⟩ := circleCover.exists_path_lifts p _ h₀
  exact ⟨q, fun t => congrFun hq t, hq₀⟩

noncomputable def graphEdgeLift {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (f : C(SupportedRealization D, Circle)) (e : GraphEdge D) :
    C(unitInterval, ℝ) := (graphLiftExists hD f e).choose

theorem graphEdgeLift_spec {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (f : C(SupportedRealization D, Circle)) (e : GraphEdge D) :
    (∀ t, (QuotientAddGroup.mk (graphEdgeLift hD f e t) : Circle) =
      f (graphEdgePoint e t)) ∧ graphEdgeLift hD f e 0 = graphVertexLift f (graphSource hD e) :=
  (graphLiftExists hD f e).choose_spec

theorem graphEdgeInteger_exists {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (f : C(SupportedRealization D, Circle)) (e : GraphEdge D) :
    ∃ m : ℤ, (m : ℝ) = graphEdgeLift hD f e 1 - graphVertexLift f (graphTarget hD e) := by
  apply (realCircleProjection_zero _).mp
  rw [QuotientAddGroup.mk_sub, (graphEdgeLift_spec hD f e).1, graphVertexLift_spec,
    graphEdge_one hD, sub_self]

noncomputable def graphEdgeInteger {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (f : C(SupportedRealization D, Circle)) (e : GraphEdge D) : ℤ :=
  (graphEdgeInteger_exists hD f e).choose

theorem graphEdgeInteger_spec {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (f : C(SupportedRealization D, Circle)) (e : GraphEdge D) :
    (graphEdgeInteger hD f e : ℝ) =
      graphEdgeLift hD f e 1 - graphVertexLift f (graphTarget hD e) :=
  (graphEdgeInteger_exists hD f e).choose_spec

theorem circleModTwo_of_graphParity {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (hcard : ∀ s ∈ D, s.card ≤ 2)
    (f g : C(SupportedRealization D, Circle))
    (hp : ∀ e, graphEdgeInteger hD f e % 2 = graphEdgeInteger hD g e % 2) :
    CircleModTwo f g := by
  let v : GraphVertex D → Circle := fun i =>
    QuotientAddGroup.mk ((graphVertexLift f i - graphVertexLift g i) / 2)
  let paths : GraphEdge D → C(unitInterval, Circle) := fun e =>
    ⟨fun t => QuotientAddGroup.mk ((graphEdgeLift hD f e t - graphEdgeLift hD g e t) / 2),
      circleCover.continuous.comp
        (((graphEdgeLift hD f e).continuous.sub (graphEdgeLift hD g e).continuous).div_const 2)⟩
  have h₀ (e : GraphEdge D) : paths e 0 = v (graphSource hD e) := by
    change (QuotientAddGroup.mk ((graphEdgeLift hD f e 0 - graphEdgeLift hD g e 0) / 2) : Circle) = _
    rw [(graphEdgeLift_spec hD f e).2, (graphEdgeLift_spec hD g e).2]
  have h₁ (e : GraphEdge D) : paths e 1 = v (graphTarget hD e) := by
    change (QuotientAddGroup.mk ((graphEdgeLift hD f e 1 - graphEdgeLift hD g e 1) / 2) : Circle) =
      QuotientAddGroup.mk ((graphVertexLift f (graphTarget hD e) -
        graphVertexLift g (graphTarget hD e)) / 2)
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
    apply (realCircleProjection_zero _).mpr
    have hz := hp e
    let m := (graphEdgeInteger hD f e - graphEdgeInteger hD g e) / 2
    have hm : graphEdgeInteger hD f e - graphEdgeInteger hD g e = 2 * m := by
      dsimp [m]
      omega
    have hm' : (graphEdgeInteger hD f e : ℝ) - (graphEdgeInteger hD g e : ℝ) = 2 * (m : ℝ) := by
      exact_mod_cast hm
    rw [graphEdgeInteger_spec, graphEdgeInteger_spec] at hm'
    exact ⟨m, by linarith⟩
  let q := graphGlue hD hcard v paths h₀ h₁
  refine ⟨q.val, ContinuousMap.ext fun x => ?_⟩
  rcases graphPoint_cases hcard x with ⟨i, rfl⟩ | ⟨e, t, rfl⟩
  · change f (graphVertexPoint i) - g (graphVertexPoint i) =
      q.val (graphVertexPoint i) + q.val (graphVertexPoint i)
    rw [q.property.1]
    change _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
    rw [← QuotientAddGroup.mk_add, show
      (graphVertexLift f i - graphVertexLift g i) / 2 +
      (graphVertexLift f i - graphVertexLift g i) / 2 =
      graphVertexLift f i - graphVertexLift g i by ring]
    rw [QuotientAddGroup.mk_sub, graphVertexLift_spec, graphVertexLift_spec]
  · change f (graphEdgePoint e t) - g (graphEdgePoint e t) =
      q.val (graphEdgePoint e t) + q.val (graphEdgePoint e t)
    rw [q.property.2]
    change _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
    rw [← QuotientAddGroup.mk_add, show
      (graphEdgeLift hD f e t - graphEdgeLift hD g e t) / 2 +
      (graphEdgeLift hD f e t - graphEdgeLift hD g e t) / 2 =
      graphEdgeLift hD f e t - graphEdgeLift hD g e t by ring]
    rw [QuotientAddGroup.mk_sub, (graphEdgeLift_spec hD f e).1, (graphEdgeLift_spec hD g e).1]


noncomputable def graphParityKey {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (f : C(SupportedRealization D, Circle)) (e : GraphEdge D) : Fin 2 :=
  ⟨(graphEdgeInteger hD f e % 2).toNat, by
    have h₀ := Int.emod_nonneg (graphEdgeInteger hD f e) (by decide : (2 : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos (graphEdgeInteger hD f e) (by decide : (0 : ℤ) < 2)
    omega⟩

theorem graphParityKey_sound {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (hcard : ∀ s ∈ D, s.card ≤ 2)
    (f g : C(SupportedRealization D, Circle)) (hp : graphParityKey hD f = graphParityKey hD g) :
    CircleModTwo f g := by
  apply circleModTwo_of_graphParity hD hcard
  intro e
  have he := congrArg (fun h : GraphEdge D → Fin 2 => (h e).val) hp
  change (graphEdgeInteger hD f e % 2).toNat = (graphEdgeInteger hD g e % 2).toNat at he
  have hf := Int.emod_nonneg (graphEdgeInteger hD f e) (by decide : (2 : ℤ) ≠ 0)
  have hg := Int.emod_nonneg (graphEdgeInteger hD g e) (by decide : (2 : ℤ) ≠ 0)
  omega

theorem graphParity_card_le {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (hcard : ∀ s ∈ D, s.card ≤ 2) :
    Finite (CircleModTwoClasses (SupportedRealization D)) ∧
    Nat.card (CircleModTwoClasses (SupportedRealization D)) ≤ 2 ^ Nat.card (GraphEdge D) := by
  classical
  let K := Set.range (graphParityKey hD)
  let Q : K → CircleModTwoClasses (SupportedRealization D) :=
    fun k => Quotient.mk _ k.property.choose
  have hQ : Function.Surjective Q := by
    intro a
    induction a using Quotient.inductionOn with
    | _ f =>
      refine ⟨⟨graphParityKey hD f, f, rfl⟩, Quotient.sound ?_⟩
      exact graphParityKey_sound hD hcard _ _ (Exists.choose_spec (show
        ∃ g, graphParityKey hD g = graphParityKey hD f from ⟨f, rfl⟩))
  let : Fintype (GraphEdge D) := Fintype.ofFinite _
  have hf := Finite.of_surjective Q hQ
  refine ⟨hf, ?_⟩
  calc
    _ ≤ Nat.card K := Nat.card_le_card_of_surjective Q hQ
    _ ≤ Nat.card (GraphEdge D → Fin 2) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [Nat.card_eq_fintype_card]


noncomputable def weightedGraphMap {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (hc : ∀ s ∈ D, s.card ≤ 2) (w : GraphEdge D → ℤ) :
    {f : C(SupportedRealization D, Circle) //
       (∀ v, f (graphVertexPoint v) = 0) ∧
       ∀ e t, f (graphEdgePoint e t) = QuotientAddGroup.mk ((w e : ℝ) * (t : ℝ))} := by
  let paths : GraphEdge D → C(unitInterval, Circle) := fun e =>
    ⟨fun t => QuotientAddGroup.mk ((w e : ℝ) * (t : ℝ)),
      circleCover.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have h₀ (e : GraphEdge D) : paths e 0 = 0 := by
    change (QuotientAddGroup.mk ((w e : ℝ) * 0) : Circle) = 0
    rw [mul_zero]
    rfl
  have h₁ (e : GraphEdge D) : paths e 1 = 0 := by
    apply (realCircleProjection_zero _).mpr
    exact ⟨w e, by change (w e : ℝ) = (w e : ℝ) * 1; rw [mul_one]⟩
  exact graphGlue hD hc (fun _ => 0) paths h₀ h₁

theorem weightedGraph_double_eval {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (hc : ∀ s ∈ D, s.card ≤ 2)
    (u v : GraphEdge D → ℤ) (h : C(SupportedRealization D, Circle))
    (hh : (weightedGraphMap hD hc u).val - (weightedGraphMap hD hc v).val = h + h)
    (e : GraphEdge D) :
    h (graphVertexPoint (graphTarget hD e)) - h (graphVertexPoint (graphSource hD e)) =
      (QuotientAddGroup.mk (((u e : ℝ) - (v e : ℝ)) / 2) : Circle) := by
  let p := graphEdgeLift hD h e
  let z := graphVertexLift h (graphSource hD e)
  let w := (u e : ℝ) - (v e : ℝ)
  have hop (t : unitInterval) :
      (QuotientAddGroup.mk ((u e : ℝ) * (t : ℝ)) : Circle) -
        QuotientAddGroup.mk ((v e : ℝ) * (t : ℝ)) =
        h (graphEdgePoint e t) + h (graphEdgePoint e t) := by
    have ht := congrArg (fun f : C(SupportedRealization D, Circle) => f (graphEdgePoint e t)) hh
    change _ = h (graphEdgePoint e t) + h (graphEdgePoint e t) at ht
    rw [← (weightedGraphMap hD hc u).property.2, ← (weightedGraphMap hD hc v).property.2]
    exact ht
  have hz : (QuotientAddGroup.mk (z + z) : Circle) = 0 := by
    have ht := congrArg (fun f : C(SupportedRealization D, Circle) =>
      f (graphVertexPoint (graphSource hD e))) hh
    change (weightedGraphMap hD hc u).val _ - (weightedGraphMap hD hc v).val _ =
      h _ + h _ at ht
    rw [(weightedGraphMap hD hc u).property.1, (weightedGraphMap hD hc v).property.1, sub_self] at ht
    simpa only [QuotientAddGroup.mk_add, graphVertexLift_spec, z] using ht.symm
  have he : ((QuotientAddGroup.mk : ℝ → Circle) ∘ fun t : unitInterval => 2 * (p t - z)) =
      ((QuotientAddGroup.mk : ℝ → Circle) ∘ fun t : unitInterval => w * (t : ℝ)) := by
    funext t
    change (QuotientAddGroup.mk (2 * (p t - z)) : Circle) = QuotientAddGroup.mk (w * (t : ℝ))
    rw [show 2 * (p t - z) = (p t + p t) - (z + z) by ring, QuotientAddGroup.mk_sub,
      hz, sub_zero, QuotientAddGroup.mk_add, (graphEdgeLift_spec hD h e).1,
      ← hop, ← QuotientAddGroup.mk_sub]
    congr 1
    dsimp [w]
    ring
  have h₀ : 2 * (p 0 - z) = w * ((0 : unitInterval) : ℝ) := by
    change 2 * (graphEdgeLift hD h e 0 - graphVertexLift h (graphSource hD e)) = w * 0
    rw [(graphEdgeLift_spec hD h e).2, sub_self, mul_zero, mul_zero]
  have eq := circleCover.eq_of_comp_eq
    (continuous_const.mul (p.continuous.sub continuous_const))
    (continuous_const.mul continuous_subtype_val) he 0 h₀
  have h₁ := congrFun eq 1
  change 2 * (p 1 - z) = w * 1 at h₁
  have hhalf : p 1 - z = w / 2 := by linarith
  have hq := congrArg (QuotientAddGroup.mk : ℝ → Circle) hhalf
  rw [QuotientAddGroup.mk_sub] at hq
  change (QuotientAddGroup.mk (graphEdgeLift hD h e 1) : Circle) -
    QuotientAddGroup.mk (graphVertexLift h (graphSource hD e)) = _ at hq
  rw [(graphEdgeLift_spec hD h e).1, graphEdge_one hD, graphVertexLift_spec] at hq
  exact hq


theorem graphParity_card_ge_fan {n r : ℕ} {D : Set (Finset (Fin n))}
    (hD : Folding.Downward D) (hc : ∀ s ∈ D, s.card ≤ 2)
    (a b : GraphVertex D) (A B : Fin (r + 1) → GraphEdge D)
    (hA : Function.Injective A)
    (ha : ∀ i, graphSource hD (A i) = a) (hb : ∀ i, graphSource hD (B i) = b)
    (ht : ∀ i, graphTarget hD (A i) = graphTarget hD (B i)) (hab : a ≠ b) :
    2 ^ r ≤ Nat.card (CircleModTwoClasses (SupportedRealization D)) := by
  classical
  let weight (x : Fin r → Fin 2) (e : GraphEdge D) : ℤ :=
    ∑ i : Fin r, if A i.succ = e then ((x i).val : ℤ) else 0
  have hwA (x : Fin r → Fin 2) (i : Fin r) :
      weight x (A i.succ) = (x i).val := by
    unfold weight
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hne : A j.succ ≠ A i.succ := fun h => hj (Fin.succ_injective _ (hA h))
      simp [hne]
    · simp
  have hw₀ (x : Fin r → Fin 2) : weight x (A 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : A i.succ ≠ A 0 := fun h => Fin.succ_ne_zero i (hA h)
    simp [hne]
  have hwB (x : Fin r → Fin 2) (i : Fin (r + 1)) : weight x (B i) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hne : A j.succ ≠ B i := by
      intro h
      apply hab
      rw [← ha j.succ, h, hb]
    simp [hne]
  let Q : (Fin r → Fin 2) → CircleModTwoClasses (SupportedRealization D) :=
    fun x => Quotient.mk _ (weightedGraphMap hD hc (weight x)).val
  have hQ : Function.Injective Q := by
    intro x y hxy
    have hrel : CircleModTwo (weightedGraphMap hD hc (weight x)).val
        (weightedGraphMap hD hc (weight y)).val := Quotient.exact hxy
    obtain ⟨f, hf⟩ := hrel
    have diff := weightedGraph_double_eval hD hc (weight x) (weight y) f hf
    have hA₀ := diff (A 0)
    have hB₀ := diff (B 0)
    rw [ha, ht, hw₀, hw₀] at hA₀
    rw [hb, hwB, hwB] at hB₀
    have hz : (QuotientAddGroup.mk (((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) : Circle) = 0 := by
      rw [sub_self]
      rfl
    have hz' : (QuotientAddGroup.mk ((((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) / 2) : Circle) = 0 := by
      rw [sub_self, zero_div]
      rfl
    rw [hz'] at hA₀ hB₀
    have hab' : f (graphVertexPoint a) = f (graphVertexPoint b) :=
      (sub_eq_zero.mp hA₀).symm.trans (sub_eq_zero.mp hB₀)
    funext i
    have hAi := diff (A i.succ)
    have hBi := diff (B i.succ)
    rw [ha, ht, hwA, hwA] at hAi
    rw [hb, hwB, hwB, hz'] at hBi
    rw [hab', hBi] at hAi
    obtain ⟨m, hm⟩ := (realCircleProjection_zero _).mp hAi.symm
    have hm' : 2 * (m : ℝ) = ((x i).val : ℝ) - ((y i).val : ℝ) := by
      push_cast at hm
      linarith
    have hmi : 2 * m = ((x i).val : ℤ) - ((y i).val : ℤ) := by exact_mod_cast hm'
    have hxi := (x i).isLt
    have hyi := (y i).isLt
    exact Fin.ext (by omega)
  have := (graphParity_card_le hD hc).1
  have h := Nat.card_le_card_of_injective Q hQ
  simpa [Nat.card_eq_fintype_card] using h

end OMA.MO227079

namespace OMA.MO227079.Folding

def bottom {k : ℕ} : Finset (Vert k) := {low0 k, low1 k}

theorem bottom_ne (k : ℕ) : low0 k ≠ low1 k := by
  intro h
  have he := congrArg Fin.val h
  change 0 = 1 at he
  omega

theorem top_ne_bottom {k : ℕ} (i : Polygon k) (p : Vert k) (hp : p ∈ bottom) : top i ≠ p := by
  simp only [bottom, Finset.mem_insert, Finset.mem_singleton] at hp
  intro h
  rcases hp with rfl | rfl
  · have h' := congrArg Fin.val h
    change i.val + 2 = 0 at h'
    omega
  · have h' := congrArg Fin.val h
    change i.val + 2 = 1 at h'
    omega

theorem bottom_subset_low {k : ℕ} (i : Polygon k) : bottom ⊆ low i := by
  have hf := fold_ne_next i
  by_cases h₁ : i.val % 2 = 0 <;> by_cases h₂ : (next i).val % 2 = 0 <;>
    simp_all [fold, low, bottom, Finset.insert_subset_iff]

theorem low_ambient {k : ℕ} (i : Polygon k) : low i ∈ ambient := by
  exact ⟨low i, by simp [triangles], Finset.Subset.rfl⟩

theorem bottom_ambient {k : ℕ} : bottom ∈ ambient (k := k) :=
  ambient_downward _ (low_ambient (0 : Polygon k)) _ (bottom_subset_low _)
    ⟨low0 k, by simp [bottom]⟩

def bottomGraph (k : ℕ) : Set (Finset (Vert k)) :=
  stripRemainder (faceDeletedFaces ambient bottom)

theorem bottomGraph_spec (k : ℕ) :
    Downward (bottomGraph k) ∧ (∀ f ∈ bottomGraph k, f.card ≤ 2) ∧
    Nonempty (ContinuousMap.HomotopyEquiv
      (SupportedRealization (faceDeletedFaces (ambient (k := k)) bottom))
      (SupportedRealization (bottomGraph k))) :=
  exactStripReduction _ (faceDeletedFaces_downward ambient_downward bottom) (fun _ hf => hf.1)

theorem bottomGraph_edge {k : ℕ} (p : Vert k) (hp : p ∈ bottom) (i : Polygon k) :
    ({p, top i} : Finset (Vert k)) ∈ bottomGraph k := by
  have nextSurj : Function.Surjective (next (k := k)) :=
    Finite.injective_iff_surjective.mp next_injective
  obtain ⟨j, hj⟩ := nextSurj i
  have hedge : ({p, top i} : Finset (Vert k)) ⊆ low j := by
    rw [← hj]
    have := bottom_subset_low j hp
    exact Finset.insert_subset_iff.mpr ⟨this, Finset.singleton_subset_iff.mpr (by simp [low])⟩
  refine ⟨⟨⟨ambient_downward _ (low_ambient j) _ hedge ⟨p, by simp⟩, ?_⟩, ?_⟩, ?_⟩
  · intro hb
    have l₀ := hb (show low0 k ∈ bottom by simp [bottom])
    have l₁ := hb (show low1 k ∈ bottom by simp [bottom])
    simp only [Finset.mem_insert, Finset.mem_singleton] at l₀ l₁
    have h₀ := top_ne_bottom i (low0 k) (by simp [bottom])
    have h₁ := top_ne_bottom i (low1 k) (by simp [bottom])
    exact bottom_ne k ((l₀.resolve_right h₀.symm).trans (l₁.resolve_right h₁.symm).symm)
  · intro j _ h
    have l₀ := h (show top j ∈ upperEdge j by simp [upperEdge])
    have l₁ := h (show top (next j) ∈ upperEdge j by simp [upperEdge])
    simp only [Finset.mem_insert, Finset.mem_singleton] at l₀ l₁
    exact next_ne j (top_injective ((l₁.resolve_left (top_ne_bottom _ p hp)).trans
      (l₀.resolve_left (top_ne_bottom _ p hp)).symm))
  · intro j hlow
    exact False.elim (hlow.1.2 (bottom_subset_low j))

theorem bottomGraph_card_lower (k : ℕ) :
    2 ^ (2 * (k + 2) - 1) ≤ Nat.card (CircleModTwoClasses (SupportedRealization (bottomGraph k))) := by
  let D := bottomGraph k
  let hd := (bottomGraph_spec k).1
  let hc := (bottomGraph_spec k).2.1
  let r := 2 * (k + 2) - 1
  let idx : Fin (r + 1) → Polygon k := Fin.cast (by dsimp [r]; omega)
  let A : Fin (r + 1) → GraphEdge D := fun i =>
    ⟨(low0 k, top (idx i)), by change 0 < (idx i).val + 2; omega,
      bottomGraph_edge _ (by simp [bottom]) _⟩
  let B : Fin (r + 1) → GraphEdge D := fun i =>
    ⟨(low1 k, top (idx i)), by change 1 < (idx i).val + 2; omega,
      bottomGraph_edge _ (by simp [bottom]) _⟩
  refine graphParity_card_ge_fan hd hc (graphSource hd (A 0)) (graphSource hd (B 0)) A B ?_
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)
    (fun h => bottom_ne _ (congrArg Subtype.val h))
  intro i j h
  have hh : top (idx i) = top (idx j) := congrArg (fun e : GraphEdge D => e.val.2) h
  apply Fin.ext
  exact congrArg Fin.val (top_injective hh)

theorem bottomPuncture_card_lower (k : ℕ) :
    ∃ x : SupportedRealization (ambient (k := k)), 2 ^ (2 * (k + 2) - 1) ≤ punctureParityCard x := by
  have hne : (bottom (k := k)).Nonempty := ⟨low0 k, by simp [bottom]⟩
  let x := joinFace ambient bottom hne (faceBarycenter ambient bottom hne bottom_ambient)
  have hx (i : Vert k) : x.val i ≠ 0 ↔ i ∈ bottom :=
    faceBarycenter_support ambient bottom hne bottom_ambient i
  obtain ⟨e⟩ := (bottomGraph_spec k).2.2
  let E := (punctureFaceDeletionEquiv ambient ambient_downward bottom hne bottom_ambient x hx).trans e
  refine ⟨x, ?_⟩
  change _ ≤ Nat.card (CircleModTwoClasses {y : SupportedRealization ambient // y ≠ x})
  rw [Nat.card_congr (circleModTwoEquiv E)]
  exact bottomGraph_card_lower k


theorem allPunctures_card_upper {k : ℕ} (x : SupportedRealization (ambient (k := k))) :
    punctureParityCard x ≤ 2 ^ ((2 * (k + 2) + 2) ^ 2) := by
  obtain ⟨_, _, D, _, hD, hc, ⟨e⟩⟩ := anyPunctureStripReduction x
  have hi : Function.Injective (Subtype.val : GraphEdge D → Vert k × Vert k) :=
    Subtype.val_injective
  have hcard := Nat.card_le_card_of_injective _ hi
  have hbound : Nat.card (GraphEdge D) ≤ (2 * (k + 2) + 2) ^ 2 := by
    simpa [Nat.card_eq_fintype_card, pow_two] using hcard
  change Nat.card (CircleModTwoClasses {y : SupportedRealization ambient // y ≠ x}) ≤ _
  rw [Nat.card_congr (circleModTwoEquiv e)]
  exact (graphParity_card_le hD hc).2.trans (Nat.pow_le_pow_right (by decide) hbound)

theorem sparse_strips_not_homeomorphic {j k : ℕ}
    (hgap : (2 * (j + 2) + 2) ^ 2 < 2 * (k + 2) - 1) :
    ¬ Nonempty (SupportedRealization (ambient (k := j)) ≃ₜ SupportedRealization (ambient (k := k))) := by
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := bottomPuncture_card_lower k
  have hup := allPunctures_card_upper (e.symm x)
  rw [punctureParityCard_eq e.symm x] at hx
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hgap)) (hx.trans hup)


def sparseParameter : ℕ → ℕ
  | 0 => 0
  | i + 1 => (2 * (sparseParameter i + 2) + 2) ^ 2 + 1

theorem sparseParameter_step (i : ℕ) : sparseParameter i < sparseParameter (i + 1) := by
  rw [sparseParameter]
  have hn : 2 * (sparseParameter i + 2) + 2 ≤ (2 * (sparseParameter i + 2) + 2) ^ 2 := by
    have hh := Nat.le_mul_of_pos_right (2 * (sparseParameter i + 2) + 2) (by omega :
      0 < 2 * (sparseParameter i + 2) + 2)
    simpa [pow_two] using hh
  omega

theorem sparseParameter_strict : StrictMono sparseParameter :=
  strictMono_nat_of_lt_succ sparseParameter_step

theorem sparseParameter_separates {i j : ℕ} (hij : i < j) :
    ¬ Nonempty (SupportedRealization (ambient (k := sparseParameter i)) ≃ₜ
      SupportedRealization (ambient (k := sparseParameter j))) := by
  apply sparse_strips_not_homeomorphic
  have hle := sparseParameter_strict.monotone (show i + 1 ≤ j by omega)
  rw [sparseParameter] at hle
  omega

end OMA.MO227079.Folding

namespace OMA.MO227079.Folding

def freeBoundary {k : ℕ} : Set (Finset (Vert k)) :=
  {e | e.card = 2 ∧ ∃! t, t ∈ triangles k ∧ e ⊆ t}

theorem high_mem_triangles {k : ℕ} (i : Polygon k) : high i ∈ triangles k := by
  simp [triangles]

theorem low_mem_triangles {k : ℕ} (i : Polygon k) : low i ∈ triangles k := by
  simp [triangles]

theorem high_ne_low {k : ℕ} (i j : Polygon k) : high i ≠ low j := by
  intro h
  exact upperEdge_not_low i j (by rw [← h]; simp [upperEdge, high, Finset.insert_subset_iff])

theorem low_injective {k : ℕ} : Function.Injective (low (k := k)) := by
  intro i j h
  exact diagonal_unique_low i j (by rw [← h]; simp [diagonal, low, Finset.insert_subset_iff])

theorem upperEdge_card {k : ℕ} (i : Polygon k) : (upperEdge i).card = 2 := by
  have hne : top i ≠ top (next i) := fun h => next_ne i (top_injective h).symm
  simp [upperEdge, hne, Finset.card_insert_of_notMem]

theorem upperEdge_boundary {k : ℕ} (i : Polygon k) : upperEdge i ∈ freeBoundary := by
  refine ⟨upperEdge_card i, high i, ⟨high_mem_triangles i, by
    simp [upperEdge, high, Finset.insert_subset_iff]⟩, ?_⟩
  intro t ⟨ht, he⟩
  rw [triangles, Finset.mem_union] at ht
  rcases ht with h | h
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    rw [upperEdge_unique_high i j he]
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact False.elim (upperEdge_not_low i j he)

theorem bottom_not_boundary {k : ℕ} : bottom (k := k) ∉ freeBoundary := by
  rintro ⟨_, t, _, uniq⟩
  have h₀ := uniq (low (0 : Polygon k)) ⟨low_mem_triangles _, bottom_subset_low _⟩
  have h₁ := uniq (low (1 : Polygon k)) ⟨low_mem_triangles _, bottom_subset_low _⟩
  have h := congrArg Fin.val (low_injective (h₀.trans h₁.symm))
  change 0 = 1 % (2 * (k + 2)) at h
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem fold_mem_bottom {k : ℕ} (i : Polygon k) : fold i ∈ bottom := by
  unfold fold
  split <;> simp [bottom]

theorem cross_not_boundary {k : ℕ} (p : Vert k) (hp : p ∈ bottom) (i : Polygon k) :
    ({p, top i} : Finset (Vert k)) ∉ freeBoundary := by
  rintro ⟨_, t, _, uniq⟩
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp (next_injective (k := k))) i
  have hl : ({p, top i} : Finset (Vert k)) ⊆ low j := by
    rw [← hj]
    exact Finset.insert_subset_iff.mpr
      ⟨bottom_subset_low j hp, Finset.singleton_subset_iff.mpr (by simp [low])⟩
  have hpalt : p = fold i ∨ p = fold j := by
    have hneq := fold_ne_next j
    rw [hj] at hneq
    have hfoldi := fold_mem_bottom i
    have hfoldj := fold_mem_bottom j
    simp only [bottom, Finset.mem_insert, Finset.mem_singleton] at hp hfoldi hfoldj
    rcases hp with hh | hh <;> rcases hfoldi with ha | ha <;> rcases hfoldj with hb | hb <;>
      simp_all
  have h₁ := uniq (low j) ⟨low_mem_triangles j, hl⟩
  rcases hpalt with rfl | rfl
  · have h₂ := uniq (high i) ⟨high_mem_triangles i, by simp [high, Finset.insert_subset_iff]⟩
    exact high_ne_low i j (h₂.trans h₁.symm)
  · have h₂ := uniq (high j) ⟨high_mem_triangles j, by
      rw [← hj]
      simp [high, Finset.insert_subset_iff]⟩
    exact high_ne_low j j (h₂.trans h₁.symm)


theorem bottom_or_top {k : ℕ} (v : Vert k) : v ∈ bottom ∨ ∃ i, v = top i := by
  by_cases h : v.val < 2
  · have hv : v = low0 k ∨ v = low1 k := by
      by_cases h₀ : v.val = 0
      · exact Or.inl (Fin.ext h₀)
      · exact Or.inr (Fin.ext (by change v.val = 1; omega))
    simpa [bottom] using Or.inl hv
  · right
    let i : Polygon k := ⟨v.val - 2, by have := v.isLt; omega⟩
    exact ⟨i, Fin.ext (by change v.val = v.val - 2 + 2; omega)⟩

theorem freeBoundary_iff {k : ℕ} (e : Finset (Vert k)) :
    e ∈ freeBoundary ↔ ∃ i : Polygon k, e = upperEdge i := by
  constructor
  · intro h
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h.1
    rcases bottom_or_top a with ha | ⟨i, rfl⟩
    · rcases bottom_or_top b with hb | ⟨j, rfl⟩
      · have hsub : ({a, b} : Finset (Vert k)) ⊆ bottom :=
          Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
        have hbc : (bottom (k := k)).card = 2 := by
          simp [bottom, Finset.card_insert_of_notMem, bottom_ne]
        have he := Finset.eq_of_subset_of_card_le hsub (hbc.trans h.1.symm).le
        exact False.elim (bottom_not_boundary (he ▸ h))
      · exact False.elim (cross_not_boundary a ha j h)
    · rcases bottom_or_top b with hb | ⟨j, rfl⟩
      · exact False.elim (cross_not_boundary b hb i (by simpa [Finset.pair_comm] using h))
      · obtain ⟨t, ⟨ht, he⟩, _⟩ := h.2
        rw [triangles, Finset.mem_union] at ht
        rcases ht with hh | hl
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hh
          have hm₀ := (top_mem_high i l).mp (he (by simp))
          have hm₁ := (top_mem_high j l).mp (he (by simp))
          refine ⟨l, ?_⟩
          rcases hm₀ with rfl | rfl <;> rcases hm₁ with hh | hh
          · exact False.elim (hab (congrArg top hh).symm)
          · rw [hh]
            rfl
          · rw [hh]
            exact Finset.pair_comm _ _
          · exact False.elim (hab (congrArg top hh).symm)
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hl
          have hm₀ := (top_mem_low i l).mp (he (by simp))
          have hm₁ := (top_mem_low j l).mp (he (by simp))
          exact False.elim (hab (congrArg top (hm₀.trans hm₁.symm)))
  · rintro ⟨i, rfl⟩
    exact upperEdge_boundary i

end OMA.MO227079.Folding

namespace OMA.MO227079.Folding

def SimpCollapse {n : ℕ} (C D : Set (Finset (Fin n))) : Prop :=
  ∃ s ∈ C, ∃ t ∈ C, s ⊆ t ∧ t.card = s.card + 1 ∧
    (∀ u ∈ C, s ⊆ u → u = s ∨ u = t) ∧ D = C \ {s, t}

theorem simplicialFreeEdge {n : ℕ} {C : Set (Finset (Fin n))} (hC : Downward C)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ C)
    (free : ∀ f ∈ C, a ∈ f → b ∈ f → f ⊆ {a, b, c}) :
    SimpCollapse C (edgeDeleted C a b) := by
  let s : Finset (Fin n) := {a, b}
  let t : Finset (Fin n) := {a, b, c}
  have hs : s ⊆ t := by simp [s, t, Finset.insert_subset_iff]
  have hsC : s ∈ C := hC t ht s hs ⟨a, by simp [s]⟩
  have hsc : s.card = 2 := by simp [s, Finset.card_insert_of_notMem, hab]
  have htc : t.card = 3 := by simp [t, Finset.card_insert_of_notMem, hab, hac, hbc]
  have hcases (u : Finset (Fin n)) (hu : u ∈ C) (hsu : s ⊆ u) : u = s ∨ u = t := by
    have hut := free u hu (hsu (by simp [s])) (hsu (by simp [s]))
    have hlo := Finset.card_le_card hsu
    have hhi := Finset.card_le_card hut
    rw [hsc] at hlo
    rw [htc] at hhi
    by_cases he : u.card = 2
    · exact Or.inl (Finset.eq_of_subset_of_card_le hsu (by omega)).symm
    · exact Or.inr (Finset.eq_of_subset_of_card_le hut (by omega))
  refine ⟨s, hsC, t, ht, hs, by omega, hcases, ?_⟩
  ext f
  change f ∈ C ∧ ¬ (a ∈ f ∧ b ∈ f) ↔ f ∈ C ∧ f ∉ ({s, t} : Set (Finset (Fin n)))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hf, hn⟩
    refine ⟨hf, ?_⟩
    rintro (rfl | rfl) <;> simp [s, t] at hn
  · rintro ⟨hf, hn⟩
    exact ⟨hf, fun h => hn (hcases f hf (by simp [s, Finset.insert_subset_iff, h.1, h.2]))⟩

theorem simplicialFamily_exact {n : ℕ} {ι : Type} [DecidableEq ι]
    (a b c : ι → Fin n) (hab : ∀ i, a i ≠ b i) (hac : ∀ i, a i ≠ c i)
    (hbc : ∀ i, b i ≠ c i) (C : Set (Finset (Fin n))) (hC : Downward C)
    (free : ∀ i, ∀ f ∈ C, a i ∈ f → b i ∈ f → f ⊆ {a i, b i, c i})
    (distinct : Function.Injective (fun i => ({a i, b i, c i} : Finset (Fin n))))
    (indices : Finset ι) :
    ∃ D : Set (Finset (Fin n)), Downward D ∧
      (∀ f, f ∈ D ↔ f ∈ C ∧ ∀ i ∈ indices, ({a i, b i, c i} : Finset (Fin n)) ∈ C →
        ¬ (a i ∈ f ∧ b i ∈ f)) ∧
      Relation.ReflTransGen SimpCollapse C D := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    exact ⟨C, hC, by simp, Relation.ReflTransGen.refl⟩
  | @insert i indices hi ih =>
    obtain ⟨D, hD, hchar, chain⟩ := ih
    have ht : ({a i, b i, c i} : Finset (Fin n)) ∈ D ↔
        ({a i, b i, c i} : Finset (Fin n)) ∈ C := by
      rw [hchar]
      refine ⟨And.left, fun hf => ⟨hf, ?_⟩⟩
      intro j hj _ ⟨haj, hbj⟩
      have hsub := free j _ hf haj hbj
      have hc₁ : ({a i, b i, c i} : Finset (Fin n)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hab i, hac i, hbc i]
      have hc₂ : ({a j, b j, c j} : Finset (Fin n)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hab j, hac j, hbc j]
      have hij := distinct (Finset.eq_of_subset_of_card_le hsub (by rw [hc₁, hc₂]))
      exact hi (hij.symm ▸ hj)
    by_cases hm : ({a i, b i, c i} : Finset (Fin n)) ∈ C
    · let E := edgeDeleted D (a i) (b i)
      refine ⟨E, edgeDeleted_downward hD _ _, ?_, chain.tail
        (simplicialFreeEdge hD (hab i) (hac i) (hbc i)
          (ht.mpr hm) (fun f hf => free i f ((hchar f).mp hf).1))⟩
      intro f
      change f ∈ D ∧ ¬ (a i ∈ f ∧ b i ∈ f) ↔ _
      rw [hchar]
      simp only [Finset.forall_mem_insert, hm, true_implies]
      tauto
    · refine ⟨D, hD, fun f => ?_, chain⟩
      rw [hchar]
      simp [hm]

theorem simplicialStripReduction {k : ℕ} (C : Set (Finset (Vert k))) (hC : Downward C)
    (sub : C ⊆ ambient) :
    Relation.ReflTransGen SimpCollapse C (stripRemainder C) := by
  have highInj : Function.Injective (high (k := k)) := by
    intro i j h
    exact upperEdge_unique_high i j (by
      rw [← h]
      simp [upperEdge, high, Finset.insert_subset_iff])
  have lowInj : Function.Injective (low (k := k)) := by
    intro i j h
    exact diagonal_unique_low i j (by
      rw [← h]
      simp [diagonal, low, Finset.insert_subset_iff])
  obtain ⟨D, hD, hchar, upperChain⟩ :=
    simplicialFamily_exact top (fun i => top (next i)) fold
      (fun i h => next_ne i (top_injective h).symm)
      (fun i => (fold_ne_top i i).symm)
      (fun i => (fold_ne_top i (next i)).symm)
      C hC (fun i f hf => freeUpper i f (sub hf)) highInj Finset.univ
  have hDe : D = highRemainder C := by
    ext f
    simpa [highRemainder, high, upperEdge, Finset.insert_subset_iff] using hchar f
  subst D
  have hsub (f) (hf : f ∈ highRemainder C) : f ∈ ambient := sub hf.1
  have noHigh (i : Polygon k) : high i ∉ highRemainder C := by
    intro h
    exact h.2 i h.1 (by simp [upperEdge, high, Finset.insert_subset_iff])
  have lowEq (i : Polygon k) :
      ({fold i, top (next i), fold (next i)} : Finset (Vert k)) = low i := by
    ext v
    simp [low, or_comm]
  obtain ⟨E, hE, hechar, lowerChain⟩ :=
    simplicialFamily_exact fold (fun i => top (next i)) (fun i => fold (next i))
      (fun i => fold_ne_top i (next i)) fold_ne_next
      (fun i => (fold_ne_top (next i) (next i)).symm)
      (highRemainder C) hD (fun i f hf ha hb => by
        rw [lowEq]
        exact freeLower hsub noHigh i f hf ha hb)
      (fun i j h => lowInj (by simpa only [lowEq] using h)) Finset.univ
  have hEe : E = stripRemainder C := by
    ext f
    simpa [stripRemainder, lowEq, diagonal, Finset.insert_subset_iff] using hechar f
  subst E
  exact upperChain.trans lowerChain


def solidFaces {k : ℕ} : Set (Finset (Vert k)) :=
  {s | s.Nonempty ∧ s ∈ ambient}

theorem solidFaces_downward {k : ℕ} : Downward (solidFaces (k := k)) := by
  rintro f ⟨_, hf⟩ s hsf hs
  exact ⟨hs, ambient_downward f hf s hsf hs⟩

theorem upper_high_subset {k : ℕ} (i : Polygon k) : upperEdge i ⊆ high i :=
  by simp [upperEdge, high, Finset.insert_subset_iff]

theorem high_solid {k : ℕ} (i : Polygon k) : high i ∈ solidFaces := by
  exact ⟨⟨top i, by simp [high]⟩, high i, high_mem_triangles i, Finset.Subset.rfl⟩

theorem low_solid {k : ℕ} (i : Polygon k) : low i ∈ solidFaces :=
  ⟨⟨fold i, by simp [low]⟩, low_ambient i⟩

theorem low_highRemainder_solid {k : ℕ} (i : Polygon k) :
    low i ∈ highRemainder (solidFaces (k := k)) :=
  ⟨low_solid i, fun j _ => upperEdge_not_low j i⟩

def vertical {k : ℕ} (i : Polygon k) : Finset (Vert k) := {fold i, top i}

theorem bottom_in_solid_remainder {k : ℕ} : bottom ∈ stripRemainder (solidFaces (k := k)) := by
  refine ⟨⟨⟨⟨low0 k, by simp [bottom]⟩, bottom_ambient⟩, ?_⟩, ?_⟩
  · intro i _ hi
    exact (top_ne_bottom i (top i) (hi (by simp [upperEdge]))) rfl
  · intro i _ hi
    exact (top_ne_bottom (next i) (top (next i)) (hi (by simp [diagonal]))) rfl

theorem vertical_in_solid_remainder {k : ℕ} (i : Polygon k) :
    vertical i ∈ stripRemainder (solidFaces (k := k)) := by
  have hv : vertical i ⊆ high i := by simp [vertical, high, Finset.insert_subset_iff]
  have htop (j : Polygon k) (hj : top j ∈ vertical i) : j = i := by
    simp only [vertical, Finset.mem_insert, Finset.mem_singleton] at hj
    exact top_injective (hj.resolve_left (fold_ne_top i j).symm)
  refine ⟨⟨solidFaces_downward _ (high_solid i) _ hv ⟨top i, by simp [vertical]⟩, ?_⟩, ?_⟩
  · intro j _ h
    have h₀ := htop j (h (by simp [upperEdge]))
    have h₁ := htop (next j) (h (by simp [upperEdge]))
    exact next_ne j (h₁.trans h₀.symm)
  · intro j _ h
    have ht := htop (next j) (h (by simp [diagonal]))
    have hf := h (show fold j ∈ diagonal j by simp [diagonal])
    simp only [vertical, Finset.mem_insert, Finset.mem_singleton] at hf
    exact fold_ne_next j (ht.symm ▸ hf.resolve_right (fold_ne_top j i))

def remainingTree {k : ℕ} (indices : Finset (Polygon k)) : Set (Finset (Vert k)) :=
  {s | s.Nonempty ∧ (s ⊆ bottom ∨ ∃ i ∈ indices, s ⊆ vertical i)}

theorem remainingTree_downward {k : ℕ} (indices : Finset (Polygon k)) : Downward (remainingTree indices) := by
  rintro f ⟨_, hf⟩ s hsf hne
  rcases hf with hf | ⟨i, hi, hf⟩
  · exact ⟨hne, Or.inl (hsf.trans hf)⟩
  · exact ⟨hne, Or.inr ⟨i, hi, hsf.trans hf⟩⟩

theorem remainingTree_full {k : ℕ} :
    stripRemainder (solidFaces (k := k)) = remainingTree Finset.univ := by
  have hC := exactStripReduction (solidFaces (k := k)) solidFaces_downward (fun _ hf => hf.2)
  ext f
  constructor
  · intro hf
    have hne := hf.1.1.1
    refine ⟨hne, ?_⟩
    have hcard := hC.2.1 f hf
    have hpos := hne.card_pos
    have hc : f.card = 1 ∨ f.card = 2 := by omega
    rcases hc with h₁ | h₂
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h₁
      rcases bottom_or_top p with hp | ⟨i, rfl⟩
      · exact Or.inl (Finset.singleton_subset_iff.mpr hp)
      · exact Or.inr ⟨i, Finset.mem_univ _, by simp [vertical]⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h₂
      have cross (p : Vert k) (hp : p ∈ bottom) (i : Polygon k)
          (he : ({p, top i} : Finset (Vert k)) ∈ stripRemainder solidFaces) :
          ∃ j ∈ (Finset.univ : Finset (Polygon k)), ({p, top i} : Finset (Vert k)) ⊆ vertical j := by
        have hfold : p = fold i := by
          by_contra hne
          obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp (next_injective (k := k))) i
          have hf := fold_ne_next j
          rw [hj] at hf
          have hp' : p = fold j := by
            have hi := fold_mem_bottom i
            have hj' := fold_mem_bottom j
            simp only [bottom, Finset.mem_insert, Finset.mem_singleton] at hp hi hj'
            rcases hp with hp | hp <;> rcases hi with hi | hi <;> rcases hj' with hj' | hj' <;>
              simp_all
          exact he.2 j (low_highRemainder_solid j)
            (by rw [diagonal, hj, ← hp'])
        exact ⟨i, Finset.mem_univ _, by rw [hfold]; exact Finset.Subset.rfl⟩
      rcases bottom_or_top a with ha | ⟨i, rfl⟩
      · rcases bottom_or_top b with hb | ⟨j, rfl⟩
        · exact Or.inl (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
        · exact Or.inr (cross a ha j hf)
      · rcases bottom_or_top b with hb | ⟨j, rfl⟩
        · exact Or.inr (by simpa [Finset.pair_comm] using (cross b hb i
            (by simpa [Finset.pair_comm] using hf)))
        · exfalso
          obtain ⟨t, ht, he⟩ := hf.1.1.2
          rw [triangles, Finset.mem_union] at ht
          rcases ht with hh | hl
          · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hh
            have h₀ := (top_mem_high i l).mp (he (by simp))
            have h₁ := (top_mem_high j l).mp (he (by simp))
            have hup : upperEdge l ⊆ ({top i, top j} : Finset (Vert k)) := by
              rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;>
                simp_all [upperEdge, Finset.pair_comm]
            exact hf.1.2 l (high_solid l) hup
          · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hl
            have h₀ := (top_mem_low i l).mp (he (by simp))
            have h₁ := (top_mem_low j l).mp (he (by simp))
            exact hab (congrArg top (h₀.trans h₁.symm))
  · rintro ⟨hne, hf⟩
    rcases hf with hf | ⟨i, _, hf⟩
    · exact hC.1 _ bottom_in_solid_remainder f hf hne
    · exact hC.1 _ (vertical_in_solid_remainder i) f hf hne


theorem top_mem_vertical {k : ℕ} (i j : Polygon k) : top i ∈ vertical j ↔ i = j := by
  simp [vertical, (fold_ne_top j i).symm, top_injective.eq_iff]

theorem remainingTree_erase {k : ℕ} (indices : Finset (Polygon k)) (i : Polygon k) (hi : i ∈ indices) :
    SimpCollapse (remainingTree indices) (remainingTree (indices.erase i)) := by
  let s : Finset (Vert k) := {top i}
  let t := vertical i
  have hs : s ⊆ t := by simp [s, t, vertical]
  have hei (f : Finset (Vert k)) (hf : f ∈ remainingTree indices) (hif : top i ∈ f) : f ⊆ t := by
    rcases hf.2 with hf | ⟨j, _, hf⟩
    · exact False.elim (top_ne_bottom i (top i) (hf hif) rfl)
    · have he := (top_mem_vertical i j).mp (hf hif)
      subst j
      exact hf
  have hcases (f : Finset (Vert k)) (hf : f ∈ remainingTree indices) (hsf : s ⊆ f) :
      f = s ∨ f = t := by
    have hft := hei f hf (hsf (by simp [s]))
    have hcard : t.card = 2 := by
      simp [t, vertical, Finset.card_insert_of_notMem, fold_ne_top]
    have hlo := Finset.card_le_card hsf
    have hhi := Finset.card_le_card hft
    have hsc : s.card = 1 := Finset.card_singleton _
    by_cases he : f.card = 1
    · exact Or.inl (Finset.eq_of_subset_of_card_le hsf (by omega)).symm
    · exact Or.inr (Finset.eq_of_subset_of_card_le hft (by omega))
  have ht : t ∈ remainingTree indices := ⟨⟨top i, by simp [t, vertical]⟩, Or.inr ⟨i, hi, Finset.Subset.rfl⟩⟩
  have hsm : s ∈ remainingTree indices := remainingTree_downward indices _ ht _ hs ⟨top i, by simp [s]⟩
  refine ⟨s, hsm, t, ht, hs, by simp [s, t, vertical, Finset.card_insert_of_notMem, fold_ne_top],
    hcases, ?_⟩
  ext f
  constructor
  · rintro ⟨hf, hl⟩
    have hno : top i ∉ f := by
      intro hh
      rcases hl with hl | ⟨j, hj, hl⟩
      · exact top_ne_bottom i (top i) (hl hh) rfl
      · exact (Finset.mem_erase.mp hj).1 ((top_mem_vertical i j).mp (hl hh)).symm
    refine ⟨⟨hf, hl.imp id (fun ⟨j, hj, ht⟩ => ⟨j, (Finset.mem_erase.mp hj).2, ht⟩)⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact hno (by simp [s])
    · exact hno (by simp [t, vertical])
  · rintro ⟨hf, hn⟩
    have hno : top i ∉ f := by
      intro hh
      have hsf : s ⊆ f := Finset.singleton_subset_iff.mpr hh
      apply hn
      simpa using hcases f hf hsf
    refine ⟨hf.1, ?_⟩
    rcases hf.2 with h | ⟨j, hj, hfsub⟩
    · exact Or.inl h
    · by_cases he : j = i
      · subst j
        left
        intro v hv
        have htmem := hfsub hv
        simp only [vertical, Finset.mem_insert, Finset.mem_singleton] at htmem
        have htop : v ≠ top i := fun h => hno (h ▸ hv)
        exact (htmem.resolve_right htop).symm ▸ fold_mem_bottom i
      · exact Or.inr ⟨j, Finset.mem_erase.mpr ⟨he, hj⟩, hfsub⟩

theorem remainingTree_to_bottom {k : ℕ} (indices : Finset (Polygon k)) :
    Relation.ReflTransGen SimpCollapse (remainingTree indices) (remainingTree ∅) := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact Relation.ReflTransGen.refl
  | @insert i indices hi ih =>
    have h := remainingTree_erase (insert i indices) i (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hi] at h
    exact (Relation.ReflTransGen.single h).trans ih

theorem bottom_to_point {k : ℕ} :
    SimpCollapse (remainingTree (∅ : Finset (Polygon k))) {({low0 k} : Finset (Vert k))} := by
  let s : Finset (Vert k) := {low1 k}
  let t := bottom (k := k)
  have ht : t ∈ remainingTree (∅ : Finset (Polygon k)) :=
    ⟨⟨low0 k, by simp [t, bottom]⟩, Or.inl Finset.Subset.rfl⟩
  have hs : s ⊆ t := by simp [s, t, bottom]
  have hsc : s.card = 1 := Finset.card_singleton _
  have htc : t.card = 2 := by simp [t, bottom, bottom_ne, Finset.card_insert_of_notMem]
  have hsub (f : Finset (Vert k)) (hf : f ∈ remainingTree (∅ : Finset (Polygon k))) : f ⊆ t := by
    simpa [remainingTree, t] using hf.2
  refine ⟨s, remainingTree_downward _ _ ht _ hs ⟨low1 k, by simp [s]⟩,
    t, ht, hs, by omega, ?_, ?_⟩
  · intro f hf hsf
    have h₀ := Finset.card_le_card hsf
    have h₁ := Finset.card_le_card (hsub f hf)
    by_cases hc : f.card = 1
    · exact Or.inl (Finset.eq_of_subset_of_card_le hsf (by omega)).symm
    · exact Or.inr (Finset.eq_of_subset_of_card_le (hsub f hf) (by omega))
  · ext f
    constructor
    · intro hf
      have he : f = {low0 k} := hf
      subst f
      refine ⟨⟨⟨low0 k, by simp⟩, Or.inl (by simp [t, bottom])⟩, ?_⟩
      intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact bottom_ne k (Finset.singleton_inj.mp h)
      · have h' := congrArg Finset.card h
        rw [Finset.card_singleton, htc] at h'
        omega
    · rintro ⟨hf, hn⟩
      have hst := hsub f hf
      have hnot : low1 k ∉ f := by
        intro h
        have hs' : s ⊆ f := Finset.singleton_subset_iff.mpr h
        have h₀ := Finset.card_le_card hs'
        have h₁ := Finset.card_le_card hst
        apply hn
        by_cases hc : f.card = 1
        · exact Or.inl (Finset.eq_of_subset_of_card_le hs' (by omega)).symm
        · exact Or.inr (Finset.eq_of_subset_of_card_le hst (by omega))
      have hsingle : f ⊆ ({low0 k} : Finset (Vert k)) := by
        intro v hv
        have hh := hst hv
        simp only [t, bottom, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
        exact hh.resolve_right (fun eq => hnot (eq ▸ hv))
      exact Finset.eq_of_subset_of_card_le hsingle (by
        rw [Finset.card_singleton]
        exact hf.1.card_pos)

theorem solidFaces_collapsible (k : ℕ) :
    Relation.ReflTransGen SimpCollapse (solidFaces (k := k)) {({low0 k} : Finset (Vert k))} := by
  have h := simplicialStripReduction (solidFaces (k := k)) solidFaces_downward (fun _ hf => hf.2)
  rw [remainingTree_full] at h
  exact (h.trans (remainingTree_to_bottom Finset.univ)).tail bottom_to_point

end OMA.MO227079.Folding


namespace OMA.MO227079

private def cycleNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cycleNext_step {m : ℕ} (i : Fin m) (h : i.val + 1 < m) :
    (cycleNext i).val = i.val + 1 := Nat.mod_eq_of_lt h

private theorem cycleNext_wrap {m : ℕ} (i : Fin m) (h : m ≤ i.val + 1) :
    (cycleNext i).val = 0 := by
  have h' : i.val + 1 = m := by have := i.isLt; omega
  change (i.val + 1) % m = 0
  rw [h', Nat.mod_self]

private theorem cycleNext_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycleNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases ht : i.val + 1 < m
  · rw [cycleNext_step i ht] at hv
    omega
  · rw [cycleNext_wrap i (by omega)] at hv
    omega

private theorem cycleNext_next_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycleNext (cycleNext i) ≠ i := by
  intro hi
  have hv := congrArg Fin.val hi
  by_cases h₀ : i.val + 1 < m <;>
    by_cases h₁ : (cycleNext i).val + 1 < m
  · rw [cycleNext_step _ h₁, cycleNext_step _ h₀] at hv
    omega
  · rw [cycleNext_wrap _ (by omega)] at hv
    have h₂ := cycleNext_step _ h₀
    omega
  · rw [cycleNext_step _ h₁, cycleNext_wrap _ (by omega)] at hv
    have := i.isLt
    omega
  · have h₂ := cycleNext_wrap i (by omega)
    omega

private def cycleCoord {m n : ℕ} (a : Fin m → Fin n) (p : Fin m × unitInterval)
    (v : Fin n) : ℝ :=
  (if v = a p.1 then 1 - (p.2 : ℝ) else 0) +
  (if v = a (cycleNext p.1) then (p.2 : ℝ) else 0)

private noncomputable def cycleChart {m n : ℕ} (a : Fin m → Fin n)
    (D : Set (Finset (Fin n))) (hD : ∀ i, {a i, a (cycleNext i)} ∈ D)
    (p : Fin m × unitInterval) : SupportedRealization D :=
  ⟨cycleCoord a p, by
    intro v
    unfold cycleCoord
    apply add_nonneg
    · split
      · exact sub_nonneg.mpr p.2.property.2
      · exact le_rfl
    · split
      · exact p.2.property.1
      · exact le_rfl, by
    simp [cycleCoord, Finset.sum_add_distrib], {a p.1, a (cycleNext p.1)}, hD p.1, by
    intro v hv
    contrapose! hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [cycleCoord, hv.1, hv.2]⟩

private theorem cycleChart_continuous {m n : ℕ} (a : Fin m → Fin n)
    (D : Set (Finset (Fin n))) (hD : ∀ i, {a i, a (cycleNext i)} ∈ D) :
    Continuous (cycleChart a D hD) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  change Continuous (fun t : unitInterval =>
    (if v = a i then 1 - (t : ℝ) else 0) +
    (if v = a (cycleNext i) then (t : ℝ) else 0))
  apply Continuous.add
  · by_cases h : v = a i
    · simp only [if_pos h]
      exact continuous_const.sub continuous_subtype_val
    · simp only [if_neg h]
      exact continuous_const
  · by_cases h : v = a (cycleNext i)
    · simp only [if_pos h]
      exact continuous_subtype_val
    · simp only [if_neg h]
      exact continuous_const

private theorem cycleChart_close {m n : ℕ} (a : Fin m → Fin n)
    (D : Set (Finset (Fin n))) (hD : ∀ i, {a i, a (cycleNext i)} ∈ D) (i : Fin m) :
    cycleChart a D hD (i, 1) = cycleChart a D hD (cycleNext i, 0) := by
  apply Subtype.ext
  funext v
  change cycleCoord a (i, 1) v = cycleCoord a (cycleNext i, 0) v
  simp [cycleCoord]

private theorem cycleChart_inj_half_open {m n : ℕ} (hm : 3 ≤ m)
    (a : Fin m → Fin n) (ha : Function.Injective a)
    (D : Set (Finset (Fin n))) (hD : ∀ i, {a i, a (cycleNext i)} ∈ D)
    (p q : Fin m × unitInterval) (hp : (p.2 : ℝ) < 1) (hq : (q.2 : ℝ) < 1)
    (h : cycleChart a D hD p = cycleChart a D hD q) : p = q := by
  obtain ⟨i,t⟩ := p
  obtain ⟨j,u⟩ := q
  change (t : ℝ) < 1 at hp
  change (u : ℝ) < 1 at hq
  have he (v : Fin n) : cycleCoord a (i,t) v = cycleCoord a (j,u) v :=
    congrArg (fun x : SupportedRealization D => x.val v) h
  have hmij : i = j ∨ i = cycleNext j := by
    by_contra! hn
    have h1 : a i ≠ a j := fun e => hn.1 (ha e)
    have h2 : a i ≠ a (cycleNext j) := fun e => hn.2 (ha e)
    have hself : a i ≠ a (cycleNext i) := fun e => cycleNext_ne hm i (ha e).symm
    have he' := he (a i)
    simp only [cycleCoord, h1, h2, hself, if_false, if_true, add_zero] at he'
    linarith
  have hmji : j = i ∨ j = cycleNext i := by
    by_contra! hn
    have h1 : a j ≠ a i := fun e => hn.1 (ha e)
    have h2 : a j ≠ a (cycleNext i) := fun e => hn.2 (ha e)
    have hself : a j ≠ a (cycleNext j) := fun e => cycleNext_ne hm j (ha e).symm
    have he' := he (a j)
    simp only [cycleCoord, h1, h2, hself, if_false, if_true, add_zero] at he'
    linarith
  have hij : i = j := by
    rcases hmij with h | h
    · exact h
    rcases hmji with h' | h'
    · exact h'.symm
    exact False.elim (cycleNext_next_ne hm i ((congrArg cycleNext h').symm.trans h.symm))
  subst j
  congr 1
  apply Subtype.ext
  have he' := he (a (cycleNext i))
  have hself : a (cycleNext i) ≠ a i := fun e => cycleNext_ne hm i (ha e)
  simpa [cycleCoord, hself] using he'

private theorem cycleChart_surjective {m n : ℕ} (hm : 3 ≤ m)
    (a : Fin m → Fin n) (ha : Function.Injective a)
    (D : Set (Finset (Fin n))) (hD : ∀ i, {a i, a (cycleNext i)} ∈ D)
    (hfaces : ∀ s ∈ D, ∃ i, s ⊆ {a i, a (cycleNext i)}) :
    Function.Surjective (cycleChart a D hD) := by
  intro x
  obtain ⟨s, hs, hxs⟩ := x.property.2.2
  obtain ⟨i, hi⟩ := hfaces s hs
  have he (v : Fin n) (h₁ : v ≠ a i) (h₂ : v ≠ a (cycleNext i)) : x.val v = 0 := by
    by_contra hh
    have := hi (hxs v hh)
    simp [h₁, h₂] at this
  have hne : a i ≠ a (cycleNext i) := fun h => cycleNext_ne hm i (ha h).symm
  have hsum : x.val (a i) + x.val (a (cycleNext i)) = 1 := by
    calc
      _ = ∑ v ∈ ({a i, a (cycleNext i)} : Finset (Fin n)), x.val v := by simp [hne]
      _ = ∑ v : Fin n, x.val v := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v hv hno
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno
        exact he v hno.1 hno.2
      _ = 1 := x.property.2.1
  let t : unitInterval := ⟨x.val (a (cycleNext i)), x.property.1 _, by
    have := x.property.1 (a i)
    linarith⟩
  refine ⟨(i,t), Subtype.ext ?_⟩
  funext v
  change cycleCoord a (i,t) v = x.val v
  by_cases h₁ : v = a i
  · subst v
    simpa [cycleCoord, hne, t] using (show 1 - x.val (a (cycleNext i)) = x.val (a i) by linarith)
  · by_cases h₂ : v = a (cycleNext i)
    · subst v
      simp [cycleCoord, hne.symm, t]
    · simp [cycleCoord, h₁, h₂, he v h₁ h₂]

private noncomputable def cycleReal {m : ℕ} (p : Fin m × unitInterval) : ℝ :=
  ((p.1.val : ℝ) + (p.2 : ℝ)) / (m : ℝ)

private noncomputable def cyclePhase {m : ℕ} (p : Fin m × unitInterval) : Circle :=
  QuotientAddGroup.mk (cycleReal p)

private theorem cyclePhase_continuous (m : ℕ) : Continuous (cyclePhase (m := m)) := by
  change Continuous ((QuotientAddGroup.mk : ℝ → Circle) ∘ cycleReal (m := m))
  refine circleCover.continuous.comp ?_
  apply continuous_prod_of_discrete_left.mpr
  intro i
  change Continuous (fun t : unitInterval => ((i.val : ℝ) + (t : ℝ)) / (m : ℝ))
  exact ((continuous_const : Continuous (fun _ : unitInterval => (i.val : ℝ))).add
    (continuous_subtype_val : Continuous (fun t : unitInterval => (t : ℝ)))).div_const (m : ℝ)

private theorem cyclePhase_close {m : ℕ} (i : Fin m) :
    cyclePhase (i, 1) = cyclePhase (cycleNext i, 0) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have h : ((cycleNext i).val : ℝ) = (i.val : ℝ) + 1 ∨
      (((cycleNext i).val : ℝ) = 0 ∧ (i.val : ℝ) + 1 = m) := by
    by_cases hh : i.val + 1 < m
    · left
      exact_mod_cast cycleNext_step i hh
    · right
      constructor
      · exact_mod_cast cycleNext_wrap i (show m ≤ i.val + 1 by omega)
      · have he : i.val + 1 = m := by have := i.isLt; omega
        exact_mod_cast he
  change (QuotientAddGroup.mk (((i.val : ℝ) + 1) / (m : ℝ)) : Circle) =
      QuotientAddGroup.mk ((((cycleNext i).val : ℝ) + 0) / m)
  rcases h with h | ⟨h,h'⟩
  · simp [h]
  · rw [h, h', zero_add, zero_div, div_self hm]
    have h1 := (realCircleProjection_zero 1).mpr ⟨1, by norm_num⟩
    exact h1

private theorem cyclePhase_inj_half_open {m : ℕ} (p q : Fin m × unitInterval)
    (hp : (p.2 : ℝ) < 1) (hq : (q.2 : ℝ) < 1)
    (h : cyclePhase p = cyclePhase q) : p = q := by
  obtain ⟨i,t⟩ := p
  obtain ⟨j,u⟩ := q
  change (t : ℝ) < 1 at hp
  change (u : ℝ) < 1 at hq
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hnon (k : Fin m) (s : unitInterval) : 0 ≤ cycleReal (k,s) := by
    exact div_nonneg (add_nonneg (by positivity) s.property.1) hm.le
  have hlt (k : Fin m) (s : unitInterval) (hs : (s : ℝ) < 1) : cycleReal (k,s) < 1 := by
    have hk : (k.val : ℝ) + 1 ≤ m := by
      exact_mod_cast (show k.val + 1 ≤ m by have := k.isLt; omega)
    apply (div_lt_iff₀ hm).2
    change (k.val : ℝ) + (s : ℝ) < 1 * (m : ℝ)
    linarith
  have hz : (QuotientAddGroup.mk (cycleReal (i,t) - cycleReal (j,u)) : Circle) = 0 := by
    rw [QuotientAddGroup.mk_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨z,hz⟩ := (realCircleProjection_zero _).mp hz
  have hza : (-1 : ℝ) < z := by linarith [hnon i t, hlt j u hq]
  have hzb : (z : ℝ) < 1 := by linarith [hnon j u, hlt i t hp]
  have hza' : (-1 : ℤ) < z := by exact_mod_cast hza
  have hzb' : z < (1 : ℤ) := by exact_mod_cast hzb
  have hz0 : z = 0 := by omega
  have heer : cycleReal (i,t) = cycleReal (j,u) := by
    rw [hz0] at hz
    exact sub_eq_zero.mp (by simpa using hz.symm)
  have hh : (i.val : ℝ) + (t : ℝ) = (j.val : ℝ) + (u : ℝ) := by
    exact (div_left_inj' hm.ne').mp heer
  have hij : i = j := by
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hc : (i.val : ℝ) + 1 ≤ j.val := by
        exact_mod_cast (show i.val + 1 ≤ j.val by omega)
      linarith [u.property.1]
    · have hc : (j.val : ℝ) + 1 ≤ i.val := by
        exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      linarith [t.property.1]
  subst j
  exact Prod.ext rfl (Subtype.ext (add_left_cancel hh))

private theorem cyclePhase_surjective {m : ℕ} (hm : 0 < m) :
    Function.Surjective (cyclePhase (m := m)) := by
  intro x
  obtain ⟨y,rfl⟩ := (QuotientAddGroup.mk_surjective :
    Function.Surjective (QuotientAddGroup.mk : ℝ → Circle)) x
  let r := Int.fract y * (m : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr₀ : 0 ≤ r := mul_nonneg (Int.fract_nonneg _) hm'.le
  have hr₁ : r < (m : ℝ) := by
    dsimp [r]
    simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one y) hm'
  have hf : ⌊r⌋₊ < m := (Nat.floor_lt hr₀).2 hr₁
  let i : Fin m := ⟨⌊r⌋₊,hf⟩
  let t : unitInterval := ⟨Int.fract r, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hreal : cycleReal (i,t) = Int.fract y := by
    change ((⌊r⌋₊ : ℝ) + Int.fract r) / (m : ℝ) = _
    rw [natCast_floor_eq_intCast_floor hr₀, Int.fract]
    have hsum : (⌊r⌋ : ℝ) + (r - (⌊r⌋ : ℝ)) = r := by ring
    rw [hsum]
    exact mul_div_cancel_right₀ _ hm'.ne'
  refine ⟨(i,t), ?_⟩
  change QuotientAddGroup.mk (cycleReal (i,t)) = QuotientAddGroup.mk y
  rw [hreal, Int.fract, QuotientAddGroup.mk_sub,
    (realCircleProjection_zero _).mpr ⟨⌊y⌋,rfl⟩, sub_zero]

end OMA.MO227079

namespace OMA.MO227079

private theorem cycleChart_fibers {m n : ℕ} (hm : 3 ≤ m)
    (a : Fin m → Fin n) (ha : Function.Injective a)
    (D : Set (Finset (Fin n))) (hD : ∀ i, {a i, a (cycleNext i)} ∈ D)
    (p q : Fin m × unitInterval) :
    cycleChart a D hD p = cycleChart a D hD q ↔ cyclePhase p = cyclePhase q := by
  have norm (v : Fin m × unitInterval) :
      ∃ w : Fin m × unitInterval, (w.2 : ℝ) < 1 ∧
        cycleChart a D hD v = cycleChart a D hD w ∧ cyclePhase v = cyclePhase w := by
    obtain ⟨i,t⟩ := v
    by_cases h : (t : ℝ) = 1
    · have ht : t = 1 := Subtype.ext h
      subst t
      exact ⟨(cycleNext i, 0), by norm_num, cycleChart_close a D hD i, cyclePhase_close i⟩
    · exact ⟨(i,t), lt_of_le_of_ne t.property.2 h, rfl, rfl⟩
  obtain ⟨p', hp', hC, hP⟩ := norm p
  obtain ⟨q', hq', hD', hQ⟩ := norm q
  rw [hC, hD', hP, hQ]
  constructor
  · intro h
    exact congrArg cyclePhase (cycleChart_inj_half_open hm a ha D hD _ _ hp' hq' h)
  · intro h
    exact congrArg (cycleChart a D hD) (cyclePhase_inj_half_open _ _ hp' hq' h)

private noncomputable def cycleCircleHomeomorph {m n : ℕ} (hm : 3 ≤ m)
    (a : Fin m → Fin n) (ha : Function.Injective a)
    (D : Set (Finset (Fin n))) (hD : ∀ i, {a i, a (cycleNext i)} ∈ D)
    (hfaces : ∀ s ∈ D, ∃ i, s ⊆ {a i, a (cycleNext i)}) :
    SupportedRealization D ≃ₜ Circle := by
  let C := cycleChart a D hD
  let P := cyclePhase (m := m)
  have hC : Continuous C := cycleChart_continuous a D hD
  have hP : Continuous P := cyclePhase_continuous m
  have hCs : Function.Surjective C := cycleChart_surjective hm a ha D hD hfaces
  have hPs : Function.Surjective P := cyclePhase_surjective (by omega)
  let f : SupportedRealization D → Circle := fun x => P (hCs x).choose
  have hf (v) : f (C v) = P v :=
    (cycleChart_fibers hm a ha D hD _ _).mp (hCs (C v)).choose_spec
  have hfcont : Continuous f := by
    have : CompactSpace (Fin m) := Finite.compactSpace
    have hQ := hC.isClosedMap.isQuotientMap hC hCs
    exact hQ.continuous_iff.mpr (by
      have he : f ∘ C = P := funext hf
      simpa only [he] using hP)
  have hfbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨v,rfl⟩ := hCs x
      obtain ⟨w,rfl⟩ := hCs y
      rw [hf, hf] at hxy
      exact (cycleChart_fibers hm a ha D hD _ _).mpr hxy
    · intro y
      obtain ⟨v,rfl⟩ := hPs y
      exact ⟨C v, hf v⟩
  have : CompactSpace (Fin m) := Finite.compactSpace
  have : CompactSpace (SupportedRealization D) := by
    refine ⟨?_⟩
    rw [← Set.range_eq_univ.mpr hCs, ← Set.image_univ]
    exact isCompact_univ.image hC
  have hf' : Continuous (Equiv.ofBijective f hfbij) := hfcont
  exact hf'.homeoOfEquivCompactToT2

/-- The downward triangle face family of the complete graph on three vertices. -/
def circleTriangleFaces : Set (Finset (Fin 3)) :=
  {s | (∃ v, s = {v}) ∨ ∃ u v, u ≠ v ∧ s = {u, v}}

noncomputable def triangleCircle : SupportedRealization circleTriangleFaces ≃ₜ Circle := by
  apply cycleCircleHomeomorph (m := 3) (by decide) id Function.injective_id
  · intro i
    right
    exact ⟨i, cycleNext i, (cycleNext_ne (by decide) i).symm, rfl⟩
  · rintro s (⟨i,rfl⟩ | ⟨u,v,huv,rfl⟩)
    · exact ⟨i, by simp⟩
    · fin_cases u <;> fin_cases v
      all_goals first | exact False.elim (huv rfl) |
        exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

namespace Folding

/-- Every folding cylinder has the same topological circle as its free boundary. -/
noncomputable def freeBoundaryCircle (k : ℕ) :
    SupportedRealization (freeBoundary (k := k)) ≃ₜ Circle := by
  apply cycleCircleHomeomorph (m := 2 * (k + 2)) (by omega) top top_injective
  · exact upperEdge_boundary
  · intro s hs
    obtain ⟨i,rfl⟩ := (freeBoundary_iff s).mp hs
    exact ⟨i, Finset.Subset.rfl⟩

end Folding
end OMA.MO227079


namespace OMA.MO227079.Folding

def stripComplex (k : ℕ) : OMA.S_mo_227079.TwoComplex where
  n := 2 * (k + 2) + 2
  triangles := triangles k
  nonempty := ⟨high (0 : Polygon k), high_mem_triangles _⟩
  card_three := fun _ ht => triangle_card ht

theorem stripComplex_collapsible (k : ℕ) :
    OMA.S_mo_227079.Collapsible (stripComplex k) :=
  ⟨low0 k, solidFaces_collapsible k⟩

def stripRealizationHomeomorph (k : ℕ) :
    OMA.S_mo_227079.Realization (OMA.S_mo_227079.faces (stripComplex k)) ≃ₜ
      SupportedRealization (ambient (k := k)) := by
  let f : OMA.S_mo_227079.Realization (OMA.S_mo_227079.faces (stripComplex k)) →
      SupportedRealization (ambient (k := k)) := fun x =>
    ⟨x.val, x.property.1, x.property.2.1, by
      obtain ⟨s, hs, hx⟩ := x.property.2.2
      exact ⟨s, hs.2, hx⟩⟩
  let g : SupportedRealization (ambient (k := k)) →
      OMA.S_mo_227079.Realization (OMA.S_mo_227079.faces (stripComplex k)) := fun x =>
    ⟨x.val, x.property.1, x.property.2.1, by
      obtain ⟨s, hs, hx⟩ := x.property.2.2
      obtain ⟨v, hv⟩ := realization_has_nonzero x
      exact ⟨s, ⟨⟨v, hx v hv⟩, hs⟩, hx⟩⟩
  exact ⟨⟨f, g, fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩,
    continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩

theorem sparseComplexes_separate {i j : ℕ} (hij : i ≠ j) :
    ¬ OMA.S_mo_227079.SameType (stripComplex (sparseParameter i))
      (stripComplex (sparseParameter j)) := by
  rintro ⟨e⟩
  let ee := (stripRealizationHomeomorph (sparseParameter i)).symm.trans
    (e.trans (stripRealizationHomeomorph (sparseParameter j)))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact sparseParameter_separates hlt ⟨ee⟩
  · exact sparseParameter_separates hgt ⟨ee.symm⟩

theorem strip_disproof_with_boundary
    (boundary : ∀ k : ℕ, Nonempty
      (OMA.S_mo_227079.Realization (OMA.S_mo_227079.boundaryEdges (stripComplex k)) ≃ₜ
        OMA.S_mo_227079.Realization (OMA.S_mo_227079.graphFaces (⊤ : SimpleGraph (Fin 3))))) :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≠ 1) →
      ∃ N : ℕ, ∀ K : Fin (N + 1) → OMA.S_mo_227079.TwoComplex,
        (∀ i, OMA.S_mo_227079.Collapsible (K i) ∧
          Nonempty (OMA.S_mo_227079.Realization (OMA.S_mo_227079.boundaryEdges (K i)) ≃ₜ
            OMA.S_mo_227079.Realization (OMA.S_mo_227079.graphFaces G))) →
        ∃ i j, i ≠ j ∧ OMA.S_mo_227079.SameType (K i) (K j)) := by
  intro h
  letI : DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj := inferInstance
  have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v ≠ 1 := by decide
  obtain ⟨N, hN⟩ := h 3 (⊤ : SimpleGraph (Fin 3)) hdeg
  let K : Fin (N + 1) → OMA.S_mo_227079.TwoComplex :=
    fun i => stripComplex (sparseParameter i.val)
  obtain ⟨i, j, hij, hsame⟩ := hN K (fun i =>
    ⟨stripComplex_collapsible (sparseParameter i.val), boundary _⟩)
  exact sparseComplexes_separate (fun h => hij (Fin.ext h)) hsame

end OMA.MO227079.Folding


/-- Folded cylinders give infinitely many pairwise nonhomeomorphic collapsible
two-complexes whose free edges form a circle. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227079.main) := by
  apply OMA.MO227079.Folding.strip_disproof_with_boundary
  intro k
  change Nonempty (OMA.MO227079.SupportedRealization
    (OMA.MO227079.Folding.freeBoundary (k := k)) ≃ₜ
      OMA.MO227079.SupportedRealization OMA.MO227079.circleTriangleFaces)
  exact ⟨(OMA.MO227079.Folding.freeBoundaryCircle k).trans OMA.MO227079.triangleCircle.symm⟩

