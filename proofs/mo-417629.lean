import OMAStatements.S_mo_417629

/-!
# Disproof of MO 417629: Extending good covers of `∂M` to `M`

We construct a smooth compact connected 2-manifold with boundary `Cyl = S¹ × [0, 2]` with a free
continuous `ℤ/2`-action `shift (θ, t) = (θ + 1/2, t)`, an equivariant collar `collarMap` onto
`{t < 1/2 ∨ 3/2 < t}`, and an equivariant good cover `U_cyl` of `range collarMap` containing:
1. An exponential spiral `spiralU` in `{t < 1/2}` whose closure accumulates on `{t = 1/2}` and
   meets `halfCollar collarMap`; any open `V ∋ (0, 1/2)` in an extending good cover has
   path-connected `V ∩ spiralU`, yielding a loop in `V` of winding number `+1` (contradicting
   contractibility of `V` via finite-grid homotopy lifting).
2. A parabolic horseshoe `horseshoeU` in `{t > 3/2}` whose intersection with `halfCollar` is
   nonempty and disconnected, refuting the half-collar restriction disjunct.
-/

namespace OMA.P_mo_417629

open OMA.S_mo_417629 Set Metric Topology
open scoped Manifold

/-! ### Section 1: Elementary homeomorphisms of intervals and rectangles -/

private noncomputable def homeoIooReal {a b : ℝ} (hab : a < b) : ↥(Ioo a b) ≃ₜ ℝ where
  toFun x := Real.log ((x.1 - a) / (b - x.1))
  invFun y := ⟨(a + b * Real.exp y) / (1 + Real.exp y), by
    have he : 0 < Real.exp y := Real.exp_pos y
    have hd : 0 < 1 + Real.exp y := by linarith
    constructor
    · rw [lt_div_iff₀ hd]; nlinarith
    · rw [div_lt_iff₀ hd]; nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    have hxa : 0 < x.1 - a := sub_pos.mpr x.2.1
    have hbx : 0 < b - x.1 := sub_pos.mpr x.2.2
    have hpos : 0 < (x.1 - a) / (b - x.1) := div_pos hxa hbx
    rw [Real.exp_log hpos]
    have hne : b - x.1 ≠ 0 := hbx.ne'
    have hne2 : 1 + (x.1 - a) / (b - x.1) ≠ 0 := by positivity
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hne, hne2, hba]
    ring
  right_inv y := by
    dsimp only
    have he : 0 < Real.exp y := Real.exp_pos y
    have hd : 0 < 1 + Real.exp y := by linarith
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hden : b - (a + b * Real.exp y) / (1 + Real.exp y) ≠ 0 := by
      have hlt : (a + b * Real.exp y) / (1 + Real.exp y) < b := by
        rw [div_lt_iff₀ hd]; nlinarith
      linarith
    have hcalc : ((a + b * Real.exp y) / (1 + Real.exp y) - a) /
        (b - (a + b * Real.exp y) / (1 + Real.exp y)) = Real.exp y := by
      rw [div_eq_iff hden]
      field_simp [hd.ne', hba]
      ring
    rw [hcalc, Real.log_exp]
  continuous_toFun := by
    refine Continuous.log ?_ fun x => (div_pos (sub_pos.mpr x.2.1) (sub_pos.mpr x.2.2)).ne'
    exact (continuous_subtype_val.sub continuous_const).div
      (continuous_const.sub continuous_subtype_val) (fun x => (sub_pos.mpr x.2.2).ne')
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.add (continuous_const.mul Real.continuous_exp)).div
      (continuous_const.add Real.continuous_exp)
      (fun y => (by positivity : (0 : ℝ) < 1 + Real.exp y).ne')

private noncomputable def homeoIoiReal (a : ℝ) : ↥(Ioi a) ≃ₜ ℝ where
  toFun x := Real.log (x.1 - a)
  invFun y := ⟨a + Real.exp y, by change a < a + Real.exp y; linarith [Real.exp_pos y]⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    rw [Real.exp_log (sub_pos.mpr x.2)]
    ring
  right_inv y := by dsimp only; simp
  continuous_toFun :=
    (continuous_subtype_val.sub continuous_const).log (fun x => (sub_pos.mpr x.2).ne')
  continuous_invFun :=
    (continuous_const.add Real.continuous_exp).subtype_mk _

private noncomputable def homeoIcoIci {a b : ℝ} (hab : a < b) :
    ↥(Ico a b) ≃ₜ ↥(Ici (0 : ℝ)) where
  toFun x := ⟨(x.1 - a) / (b - x.1), div_nonneg (sub_nonneg.mpr x.2.1) (sub_pos.mpr x.2.2).le⟩
  invFun y := ⟨(a + b * y.1) / (1 + y.1), by
    have hy : 0 ≤ y.1 := y.2
    have hd : 0 < 1 + y.1 := by linarith
    constructor
    · rw [le_div_iff₀ hd]; nlinarith
    · rw [div_lt_iff₀ hd]; nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    have hbx : 0 < b - x.1 := sub_pos.mpr x.2.2
    have hnn : 0 ≤ (x.1 - a) / (b - x.1) := div_nonneg (sub_nonneg.mpr x.2.1) hbx.le
    have hd : 0 < 1 + (x.1 - a) / (b - x.1) := by linarith
    rw [div_eq_iff hd.ne']
    field_simp [hbx.ne']
    ring
  right_inv y := by
    apply Subtype.ext
    dsimp only
    have hy : 0 ≤ y.1 := y.2
    have hd : 0 < 1 + y.1 := by linarith
    have hden : b - (a + b * y.1) / (1 + y.1) ≠ 0 := by
      have hlt : (a + b * y.1) / (1 + y.1) < b := by rw [div_lt_iff₀ hd]; nlinarith
      linarith
    rw [div_eq_iff hden]
    field_simp [hd.ne']
    ring
  continuous_toFun :=
    ((continuous_subtype_val.sub continuous_const).div
      (continuous_const.sub continuous_subtype_val)
      (fun x => (sub_pos.mpr x.2.2).ne')).subtype_mk _
  continuous_invFun :=
    ((continuous_const.add (continuous_const.mul continuous_subtype_val)).div
      (continuous_const.add continuous_subtype_val)
      (fun y => (by linarith [show 0 ≤ y.1 from y.2] : (0 : ℝ) < 1 + y.1).ne')).subtype_mk _

private noncomputable def homeoIocIci {a b : ℝ} (hab : a < b) :
    ↥(Ioc a b) ≃ₜ ↥(Ici (0 : ℝ)) where
  toFun x := ⟨(b - x.1) / (x.1 - a), div_nonneg (sub_nonneg.mpr x.2.2) (sub_pos.mpr x.2.1).le⟩
  invFun y := ⟨(b + a * y.1) / (1 + y.1), by
    have hy : 0 ≤ y.1 := y.2
    have hd : 0 < 1 + y.1 := by linarith
    constructor
    · rw [lt_div_iff₀ hd]; nlinarith
    · rw [div_le_iff₀ hd]; nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    have hxa : 0 < x.1 - a := sub_pos.mpr x.2.1
    have hnn : 0 ≤ (b - x.1) / (x.1 - a) := div_nonneg (sub_nonneg.mpr x.2.2) hxa.le
    have hd : 0 < 1 + (b - x.1) / (x.1 - a) := by linarith
    rw [div_eq_iff hd.ne']
    field_simp [hxa.ne']
    ring
  right_inv y := by
    apply Subtype.ext
    dsimp only
    have hy : 0 ≤ y.1 := y.2
    have hd : 0 < 1 + y.1 := by linarith
    have hden : (b + a * y.1) / (1 + y.1) - a ≠ 0 := by
      have hgt : a < (b + a * y.1) / (1 + y.1) := by rw [lt_div_iff₀ hd]; nlinarith
      linarith
    rw [div_eq_iff hden]
    field_simp [hd.ne']
    ring
  continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).div
      (continuous_subtype_val.sub continuous_const)
      (fun x => (sub_pos.mpr x.2.1).ne')).subtype_mk _
  continuous_invFun :=
    ((continuous_const.add (continuous_const.mul continuous_subtype_val)).div
      (continuous_const.add continuous_subtype_val)
      (fun y => (by linarith [show 0 ≤ y.1 from y.2] : (0 : ℝ) < 1 + y.1).ne')).subtype_mk _

private noncomputable def homeoProdEuc2 : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  invFun v := (v.ofLp 0, v.ofLp 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    have h : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp h
  continuous_invFun :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

private noncomputable def homeoProdHalfSpace2 :
    ↥(Ici (0 : ℝ)) × ℝ ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨WithLp.toLp 2 ![p.1.1, p.2], p.1.2⟩
  invFun v := (⟨v.1.ofLp 0, v.2⟩, v.1.ofLp 1)
  left_inv _ := rfl
  right_inv v := by apply Subtype.ext; ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact homeoProdEuc2.continuous.comp (continuous_subtype_val.prodMap continuous_id)
  continuous_invFun :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      continuous_subtype_val).subtype_mk _).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)

private noncomputable def homeoRectEuc2 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ↥(Ioo a b) × ↥(Ioo c d) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  ((homeoIooReal hab).prodCongr (homeoIooReal hcd)).trans homeoProdEuc2

private noncomputable def homeoIoiIooEuc2 (a : ℝ) {c d : ℝ} (hcd : c < d) :
    ↥(Ioi a) × ↥(Ioo c d) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  ((homeoIoiReal a).prodCongr (homeoIooReal hcd)).trans homeoProdEuc2

private noncomputable def homeoHalfIco2 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ↥(Ioo a b) × ↥(Ico c d) ≃ₜ EuclideanHalfSpace 2 :=
  ((homeoIooReal hab).prodCongr (homeoIcoIci hcd)).trans
    ((Homeomorph.prodComm ℝ ↥(Ici (0 : ℝ))).trans homeoProdHalfSpace2)

private noncomputable def homeoHalfIoc2 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ↥(Ioo a b) × ↥(Ioc c d) ≃ₜ EuclideanHalfSpace 2 :=
  ((homeoIooReal hab).prodCongr (homeoIocIci hcd)).trans
    ((Homeomorph.prodComm ℝ ↥(Ici (0 : ℝ))).trans homeoProdHalfSpace2)

/-! ### Section 2: The cylinder `Cyl = AddCircle 1 × [0, 2]` as a smooth 2-manifold with boundary -/

private abbrev Cyl := AddCircle (1 : ℝ) × ↥(Icc (0 : ℝ) 2)

private lemma coe_addCircle_eq_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, y - x = k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    linarith

private lemma coe_addCircle_inj_of_abs_lt_one {x y : ℝ}
    (heq : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) (h : |y - x| < 1) : x = y := by
  obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff x y).mp heq
  rw [hk] at h
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp h
    have h2 : (-1 : ℤ) < k := by exact_mod_cast h1.1
    have h3 : k < (1 : ℤ) := by exact_mod_cast h1.2
    omega
  rw [hk0, Int.cast_zero] at hk
  linarith

private lemma equivIco_coe_eq {a x : ℝ} (hx : x ∈ Ico a (a + 1)) :
    (AddCircle.equivIco (1 : ℝ) a (x : AddCircle (1 : ℝ))).1 = x := by
  have h1 : ((AddCircle.equivIco (1 : ℝ) a (x : AddCircle (1 : ℝ))).1 : AddCircle (1 : ℝ)) =
      (x : AddCircle (1 : ℝ)) := by simp
  have h2 := (AddCircle.equivIco (1 : ℝ) a (x : AddCircle (1 : ℝ))).2
  have h2a : a ≤ (AddCircle.equivIco (1 : ℝ) a (x : AddCircle (1 : ℝ))).1 := h2.1
  have h2b : (AddCircle.equivIco (1 : ℝ) a (x : AddCircle (1 : ℝ))).1 < a + 1 := h2.2
  have hxa : a ≤ x := hx.1
  have hxb : x < a + 1 := hx.2
  exact coe_addCircle_inj_of_abs_lt_one h1 (abs_lt.mpr ⟨by linarith, by linarith⟩)

private noncomputable def arcChart (a : ℝ) : OpenPartialHomeomorph (AddCircle (1 : ℝ)) ℝ where
  toFun θ := (AddCircle.equivIco (1 : ℝ) a θ).1
  invFun x := (x : AddCircle (1 : ℝ))
  source := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo a (a + 2 / 3)
  target := Ioo a (a + 2 / 3)
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [equivIco_coe_eq ⟨hx.1.le, by linarith [hx.2]⟩]
    exact hx
  map_target' := fun x hx => ⟨x, hx, rfl⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [equivIco_coe_eq ⟨hx.1.le, by linarith [hx.2]⟩]
  right_inv' := fun x hx => equivIco_coe_eq ⟨hx.1.le, by linarith [hx.2]⟩
  open_source := (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap _ isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_def]
    intro V hV
    rw [isOpen_induced_iff]
    refine ⟨((↑) : ℝ → AddCircle (1 : ℝ)) '' (V ∩ Ioo a (a + 2 / 3)),
      (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap _ (hV.inter isOpen_Ioo), ?_⟩
    ext ⟨θ, hθ⟩
    simp only [mem_preimage, domRestrict_apply]
    rcases hθ with ⟨x, hx, rfl⟩
    rw [equivIco_coe_eq ⟨hx.1.le, by linarith [hx.2]⟩]
    constructor
    · rintro ⟨y, ⟨hyV, hyI⟩, hyeq⟩
      have hxy : y = x := coe_addCircle_inj_of_abs_lt_one hyeq
        (abs_lt.mpr ⟨by linarith [hx.1, hyI.2], by linarith [hx.2, hyI.1]⟩)
      exact hxy ▸ hyV
    · intro hxV
      exact ⟨x, ⟨hxV, hx⟩, rfl⟩
  continuousOn_invFun := continuous_quotient_mk'.continuousOn

private noncomputable def cylChart (a : ℝ) (isRight : Bool) :
    OpenPartialHomeomorph Cyl (EuclideanHalfSpace 2) where
  toFun p :=
    ⟨WithLp.toLp 2 ![if isRight then 2 - p.2.1 else p.2.1, arcChart a p.1], by
      change 0 ≤ if isRight then 2 - p.2.1 else p.2.1
      split_ifs <;> linarith [p.2.2.1, p.2.2.2]⟩
  invFun v :=
    ((arcChart a).symm (v.1.ofLp 1),
      ⟨if isRight then max 0 (min 2 (2 - v.1.ofLp 0)) else max 0 (min 2 (v.1.ofLp 0)),
        by split_ifs <;> constructor <;> simp⟩)
  source := (arcChart a).source ×ˢ
    {t : ↥(Icc (0 : ℝ) 2) | if isRight then 1 / 2 < t.1 else t.1 < 3 / 2}
  target := {v : EuclideanHalfSpace 2 | v.1.ofLp 0 < 3 / 2 ∧ v.1.ofLp 1 ∈ Ioo a (a + 2 / 3)}
  map_source' := by
    rintro ⟨θ, t⟩ ⟨hθ, ht⟩
    refine ⟨?_, (arcChart a).map_source hθ⟩
    change (if isRight then 2 - t.1 else t.1) < 3 / 2
    cases isRight
    · simpa using ht
    · simp only [↓reduceIte] at ht ⊢; change 1 / 2 < t.1 at ht; linarith
  map_target' := by
    rintro ⟨v, hv0⟩ ⟨hv_lt, hv1⟩
    refine ⟨(arcChart a).map_target hv1, ?_⟩
    cases isRight
    · change max 0 (min 2 (v.ofLp 0)) < 3 / 2
      rw [min_eq_right (by linarith), max_eq_right hv0]; exact hv_lt
    · change 1 / 2 < max 0 (min 2 (2 - v.ofLp 0))
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  left_inv' := by
    rintro ⟨θ, t⟩ ⟨hθ, ht⟩
    apply Prod.ext
    · exact (arcChart a).left_inv hθ
    · apply Subtype.ext
      cases isRight
      · change max 0 (min 2 t.1) = t.1
        rw [min_eq_right t.2.2, max_eq_right t.2.1]
      · change max 0 (min 2 (2 - (2 - t.1))) = t.1
        have : 2 - (2 - t.1) = t.1 := by ring
        rw [this, min_eq_right t.2.2, max_eq_right t.2.1]
  right_inv' := by
    rintro ⟨v, hv0⟩ ⟨hv_lt, hv1⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · change (if isRight then 2 - _ else _) = v.ofLp 0
      cases isRight
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [min_eq_right (by linarith), max_eq_right hv0]
      · simp only [↓reduceIte]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · exact (arcChart a).right_inv hv1
  open_source := by
    refine (arcChart a).open_source.prod ?_
    cases isRight
    · exact isOpen_lt continuous_subtype_val continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val
  open_target := by
    have h0 : Continuous (fun v : EuclideanHalfSpace 2 => v.1.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous (fun v : EuclideanHalfSpace 2 => v.1.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
    exact (isOpen_lt h0 continuous_const).inter (isOpen_Ioo.preimage h1)
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hfst : Continuous (fun p : ↥((arcChart a).source ×ˢ
        {t : ↥(Icc (0 : ℝ) 2) | if isRight then 1 / 2 < t.1 else t.1 < 3 / 2}) =>
        if isRight then 2 - p.1.2.1 else p.1.2.1) := by
      cases isRight
      · exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      · exact continuous_const.sub
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hsnd : Continuous (fun p : ↥((arcChart a).source ×ˢ
        {t : ↥(Icc (0 : ℝ) 2) | if isRight then 1 / 2 < t.1 else t.1 < 3 / 2}) =>
        arcChart a p.1.1) :=
      (continuousOn_iff_continuous_domRestrict.mp (arcChart a).continuousOn_toFun).comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => p.2.1)
    exact homeoProdEuc2.continuous.comp (hfst.prodMk hsnd)
  continuousOn_invFun := by
    set T : Set (EuclideanHalfSpace 2) :=
      {v : EuclideanHalfSpace 2 | v.1.ofLp 0 < 3 / 2 ∧ v.1.ofLp 1 ∈ Ioo a (a + 2 / 3)}
    have h1 : ContinuousOn (fun v : EuclideanHalfSpace 2 => (arcChart a).symm (v.1.ofLp 1)) T :=
      (arcChart a).continuousOn_invFun.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          continuous_subtype_val).continuousOn
        (fun _ h => h.2)
    have h0 : Continuous (fun v : EuclideanHalfSpace 2 => v.1.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h2 : Continuous (fun v : EuclideanHalfSpace 2 =>
        (⟨if isRight then max 0 (min 2 (2 - v.1.ofLp 0)) else max 0 (min 2 (v.1.ofLp 0)),
          by split_ifs <;> constructor <;> simp⟩ : ↥(Icc (0 : ℝ) 2))) := by
      refine Continuous.subtype_mk ?_ _
      cases isRight
      · exact continuous_const.max (continuous_const.min h0)
      · exact continuous_const.max (continuous_const.min (continuous_const.sub h0))
    exact h1.prodMk h2.continuousOn

private noncomputable instance instChartedSpaceCyl :
    ChartedSpace (EuclideanHalfSpace 2) Cyl where
  atlas := {cylChart 0 false, cylChart (1 / 2) false, cylChart 0 true, cylChart (1 / 2) true}
  chartAt p :=
    cylChart (if (AddCircle.equivIco (1 : ℝ) 0 p.1).1 ∈ Ioo (1 / 12 : ℝ) (7 / 12) then 0 else 1 / 2)
      (decide (1 ≤ p.2.1))
  mem_chart_source p := by
    constructor
    · set x := (AddCircle.equivIco (1 : ℝ) 0 p.1).1
      have hx := (AddCircle.equivIco (1 : ℝ) 0 p.1).2
      have hcoe : (x : AddCircle (1 : ℝ)) = p.1 :=
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply p.1
      split_ifs with h
      · exact ⟨x, ⟨by linarith [h.1], by linarith [h.2]⟩, hcoe⟩
      · rw [mem_Ioo, not_and_or] at h
        rcases h with hle | hge
        · push Not at hle
          refine ⟨x + 1, ⟨by linarith [hx.1], by linarith [hle]⟩, ?_⟩
          rw [QuotientAddGroup.mk_add, AddCircle.coe_period (1 : ℝ), add_zero, hcoe]
        · push Not at hge
          exact ⟨x, ⟨by linarith [hge], by linarith [hx.2]⟩, hcoe⟩
    · change if decide (1 ≤ p.2.1) then 1 / 2 < p.2.1 else p.2.1 < 3 / 2
      by_cases h : 1 ≤ p.2.1
      · simp [h]; linarith
      · simp [h]; linarith
  chart_mem_atlas p := by
    split_ifs <;> cases decide (1 ≤ p.2.1) <;> simp

private lemma cylChart_transition_contDiffOn (a₁ a₂ : ℝ) (r₁ r₂ : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((𝓡∂ 2) ∘ ((cylChart a₁ r₁).symm.trans (cylChart a₂ r₂)) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' ((cylChart a₁ r₁).symm.trans (cylChart a₂ r₂)).source ∩ range (𝓡∂ 2)) := by
  intro v hv
  have hv_src : (𝓡∂ 2).symm v ∈ ((cylChart a₁ r₁).symm.trans (cylChart a₂ r₂)).source := hv.1
  have hv_rng : v ∈ range (𝓡∂ 2) := hv.2
  have hsymm_v : ((𝓡∂ 2).symm v).1 = v := by
    rcases hv_rng with ⟨w, rfl⟩
    rw [(𝓡∂ 2).left_inv w]; rfl
  have hv1_tgt : (𝓡∂ 2).symm v ∈ (cylChart a₁ r₁).target := hv_src.1
  have hv2_src : (cylChart a₁ r₁).symm ((𝓡∂ 2).symm v) ∈ (cylChart a₂ r₂).source := hv_src.2
  set w₀ := ((cylChart a₁ r₁).symm.trans (cylChart a₂ r₂)) ((𝓡∂ 2).symm v)
  have hk_ex : ∃ k : ℤ, w₀.1.ofLp 1 - v.ofLp 1 = k := by
    have hq : ((v.ofLp 1 : ℝ) : AddCircle (1 : ℝ)) = ((w₀.1.ofLp 1 : ℝ) : AddCircle (1 : ℝ)) := by
      have hleft : (arcChart a₂) ((arcChart a₁).symm (v.ofLp 1)) = w₀.1.ofLp 1 := by
        simp [w₀, cylChart, hsymm_v]
      have hsrc2 : (arcChart a₁).symm (v.ofLp 1) ∈ (arcChart a₂).source := by
        simpa [cylChart, hsymm_v] using hv2_src.1
      have hinv := (arcChart a₂).left_inv hsrc2
      rw [hleft] at hinv
      exact hinv.symm
    exact (coe_addCircle_eq_iff _ _).mp hq
  obtain ⟨k, hk⟩ := hk_ex
  have hw1_mem : v.ofLp 1 + k ∈ Ioo a₂ (a₂ + 2 / 3) := by
    have : v.ofLp 1 + k = w₀.1.ofLp 1 := by linarith
    rw [this]
    exact ((cylChart a₂ r₂).map_source hv2_src).2
  have hv0_lt : v.ofLp 0 < 3 / 2 := by simpa [cylChart, hsymm_v] using hv1_tgt.1
  set δ : ℝ := min (3 / 2 - v.ofLp 0) (min (v.ofLp 1 + k - a₂) (a₂ + 2 / 3 - (v.ofLp 1 + k)))
  have hδ : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [hw1_mem.1]) (by linarith [hw1_mem.2]))
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u => WithLp.toLp 2 ![if r₁ = r₂ then u.ofLp 0 else 2 - u.ofLp 0, u.ofLp 1 + k]
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun u : EuclideanSpace ℝ (Fin 2) =>
        if r₁ = r₂ then u.ofLp 0 else 2 - u.ofLp 0) := by
      split_ifs
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : EuclideanSpace ℝ (Fin 2) => u.ofLp 1 + (k : ℝ)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add contDiff_const
    have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun u : EuclideanSpace ℝ (Fin 2) =>
        (![if r₁ = r₂ then u.ofLp 0 else 2 - u.ofLp 0, u.ofLp 1 + (k : ℝ)] : Fin 2 → ℝ)) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact h0
      · exact h1
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi
  have hagree : ∀ u, u ∈ ball v δ → u ∈ range (𝓡∂ 2) →
      ((𝓡∂ 2) ∘ ((cylChart a₁ r₁).symm.trans (cylChart a₂ r₂)) ∘ (𝓡∂ 2).symm) u = F u := by
    intro u hu hu_rng
    have hu0_nn : 0 ≤ u.ofLp 0 := by rcases hu_rng with ⟨⟨z, hz⟩, rfl⟩; exact hz
    have hsymm_u : ((𝓡∂ 2).symm u).1 = u := by
      rcases hu_rng with ⟨z, rfl⟩; rw [(𝓡∂ 2).left_inv z]; rfl
    have hdu0 : |u.ofLp 0 - v.ofLp 0| < δ := by
      have h1 : |u.ofLp 0 - v.ofLp 0| ≤ ‖u - v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
      have h2 : ‖u - v‖ < δ := by simpa [mem_ball, dist_eq_norm] using hu
      exact h1.trans_lt h2
    have hdu1 : |u.ofLp 1 - v.ofLp 1| < δ := by
      have h1 : |u.ofLp 1 - v.ofLp 1| ≤ ‖u - v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 1
      have h2 : ‖u - v‖ < δ := by simpa [mem_ball, dist_eq_norm] using hu
      exact h1.trans_lt h2
    have hu0_lt : u.ofLp 0 < 3 / 2 := by
      have h1 := (abs_lt.mp hdu0).2
      have h2 : δ ≤ 3 / 2 - v.ofLp 0 := min_le_left _ _
      linarith
    have hu1_mem : u.ofLp 1 + k ∈ Ioo a₂ (a₂ + 2 / 3) := by
      have h1 := abs_lt.mp hdu1
      have h2 : δ ≤ v.ofLp 1 + k - a₂ := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : δ ≤ a₂ + 2 / 3 - (v.ofLp 1 + k) := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hval : ((𝓡∂ 2) ∘ ((cylChart a₁ r₁).symm.trans (cylChart a₂ r₂)) ∘ (𝓡∂ 2).symm) u =
        (cylChart a₂ r₂ ((cylChart a₁ r₁).symm ((𝓡∂ 2).symm u))).1 := rfl
    rw [hval]
    ext i
    fin_cases i
    · change (if r₂ then 2 - (if r₁ then max 0 (min 2 (2 - ((𝓡∂ 2).symm u).1.ofLp 0))
          else max 0 (min 2 (((𝓡∂ 2).symm u).1.ofLp 0)))
        else (if r₁ then max 0 (min 2 (2 - ((𝓡∂ 2).symm u).1.ofLp 0))
          else max 0 (min 2 (((𝓡∂ 2).symm u).1.ofLp 0)))) =
        (if r₁ = r₂ then u.ofLp 0 else 2 - u.ofLp 0)
      rw [hsymm_u]
      cases r₁ <;> cases r₂ <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      · rw [min_eq_right (by linarith), max_eq_right hu0_nn]
      · rw [min_eq_right (by linarith), max_eq_right hu0_nn]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · change arcChart a₂ ((((𝓡∂ 2).symm u).1.ofLp 1 : ℝ) : AddCircle (1 : ℝ)) = u.ofLp 1 + k
      rw [hsymm_u]
      have hcoe_eq : ((u.ofLp 1 : ℝ) : AddCircle (1 : ℝ)) =
          ((u.ofLp 1 + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
        rw [coe_addCircle_eq_iff]; exact ⟨k, by ring⟩
      rw [hcoe_eq]
      exact (arcChart a₂).right_inv hu1_mem
  refine (hF_smooth.contDiffWithinAt).congr_of_eventuallyEq ?_ (hagree v (mem_ball_self hδ) hv_rng)
  rw [eventuallyEq_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds v hδ] with u hu hu_set
  exact hagree u hu hu_set.2

private noncomputable instance instIsManifoldCyl : IsManifold (𝓡∂ 2) (⊤ : ℕ∞) Cyl := by
  refine { compatible := ?_ }
  intro e₁ e₂ he₁ he₂
  have hmem1 : ∃ a₁ r₁, e₁ = cylChart a₁ r₁ := by
    simp only [atlas] at he₁
    rcases he₁ with rfl | rfl | rfl | rfl
    · exact ⟨0, false, rfl⟩
    · exact ⟨1 / 2, false, rfl⟩
    · exact ⟨0, true, rfl⟩
    · exact ⟨1 / 2, true, rfl⟩
  have hmem2 : ∃ a₂ r₂, e₂ = cylChart a₂ r₂ := by
    simp only [atlas] at he₂
    rcases he₂ with rfl | rfl | rfl | rfl
    · exact ⟨0, false, rfl⟩
    · exact ⟨1 / 2, false, rfl⟩
    · exact ⟨0, true, rfl⟩
    · exact ⟨1 / 2, true, rfl⟩
  rcases hmem1 with ⟨a₁, r₁, rfl⟩
  rcases hmem2 with ⟨a₂, r₂, rfl⟩
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨cylChart_transition_contDiffOn a₁ a₂ r₁ r₂,
    cylChart_transition_contDiffOn a₂ a₁ r₂ r₁⟩

private lemma frontier_range_halfSpace2 :
    frontier (range (𝓡∂ 2)) = {v : EuclideanSpace ℝ (Fin 2) | v.ofLp 0 = 0} := by
  have hrng : range (𝓡∂ 2) = {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v.ofLp 0} := by
    ext v
    change (∃ y : EuclideanHalfSpace 2, y.1 = v) ↔ 0 ≤ v.ofLp 0
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨v, h⟩, rfl⟩⟩
  rw [hrng]
  ext v
  change (v ∈ closure {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w.ofLp 0} ∧
    v ∉ interior {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w.ofLp 0}) ↔ v.ofLp 0 = 0
  have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w.ofLp 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  rw [hclosed.closure_eq]
  constructor
  · rintro ⟨hv0, hnot⟩
    by_contra hne
    have hpos : 0 < v.ofLp 0 := lt_of_le_of_ne hv0 (Ne.symm hne)
    apply hnot
    have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | 0 < w.ofLp 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    exact mem_interior.mpr ⟨{w : EuclideanSpace ℝ (Fin 2) | 0 < w.ofLp 0},
      fun w (hw : 0 < w.ofLp 0) => show 0 ≤ w.ofLp 0 from le_of_lt hw, hopen, hpos⟩
  · intro hv0
    refine ⟨le_of_eq hv0.symm, fun hint => ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(δ / 2), v.ofLp 1]
    have hw_ball : w ∈ ball v δ := by
      rw [mem_ball, dist_eq_norm]
      have hsub : w - v = WithLp.toLp 2 ![-(δ / 2), 0] := by
        ext i; fin_cases i
        · change -(δ / 2) - v.ofLp 0 = -(δ / 2); rw [hv0, sub_zero]
        · change v.ofLp 1 - v.ofLp 1 = 0; ring
      rw [hsub, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        abs_neg, abs_of_pos (half_pos hδ), abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (half_pos hδ).le]
      linarith
    have hw_nn : 0 ≤ w.ofLp 0 := hball hw_ball
    change 0 ≤ -(δ / 2) at hw_nn
    linarith

private lemma mem_boundary_cyl_iff (p : Cyl) :
    p ∈ (𝓡∂ 2).boundary Cyl ↔ p.2.1 = 0 ∨ p.2.1 = 2 := by
  change (extChartAt (𝓡∂ 2) p p) ∈ frontier (range (𝓡∂ 2)) ↔ p.2.1 = 0 ∨ p.2.1 = 2
  rw [frontier_range_halfSpace2]
  change (if decide (1 ≤ p.2.1) then 2 - p.2.1 else p.2.1) = 0 ↔ p.2.1 = 0 ∨ p.2.1 = 2
  by_cases h : 1 ≤ p.2.1
  · simp only [h, decide_true, ↓reduceIte]
    constructor
    · intro h2; right; linarith
    · rintro (h0 | h2) <;> linarith
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h0; left; exact h0
    · rintro (h0 | h2) <;> linarith

/-! ### Section 3: Free `G = Multiplicative (ZMod 2)` action and smooth collar `c` -/

private abbrev G2 := Multiplicative (ZMod 2)

private noncomputable def shift (p : Cyl) : Cyl :=
  (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), p.2)

private lemma shift_shift (p : Cyl) : shift (shift p) = p := by
  apply Prod.ext
  · dsimp [shift]
    rw [add_assoc, ← QuotientAddGroup.mk_add]
    have h1 : (1 / 2 + 1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, AddCircle.coe_period (1 : ℝ), add_zero]
  · rfl

private lemma shift_continuous : Continuous shift :=
  (continuous_fst.add continuous_const).prodMk continuous_snd

private noncomputable def shiftHomeo : Cyl ≃ₜ Cyl where
  toFun := shift
  invFun := shift
  left_inv := shift_shift
  right_inv := shift_shift
  continuous_toFun := shift_continuous
  continuous_invFun := shift_continuous

private lemma shift_image_shift (S : Set Cyl) : shift '' (shift '' S) = S := by
  ext p
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    rwa [shift_shift]
  · intro hp
    exact ⟨shift p, ⟨p, hp, rfl⟩, shift_shift p⟩

private lemma shift_ne_self (p : Cyl) : shift p ≠ p := by
  intro h
  have h1 : p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = p.1 := congrArg Prod.fst h
  have h2 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = (0 : ℝ) := by
    have := add_left_cancel (show p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = p.1 + 0 by
      simpa using h1)
    simpa using this
  obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff (1 / 2) 0).mp h2
  have h1 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 0 := by constructor <;> linarith
  have h2 : (-1 : ℤ) < k := by exact_mod_cast h1.1
  have h3 : k < (0 : ℤ) := by exact_mod_cast h1.2
  omega

private noncomputable instance instMulActionG2Cyl : MulAction G2 Cyl where
  smul g p := if Multiplicative.toAdd g = 0 then p else shift p
  one_smul p := by
    change (if Multiplicative.toAdd (1 : G2) = 0 then p else shift p) = p
    simp
  mul_smul g₁ g₂ p := by
    change (if Multiplicative.toAdd (g₁ * g₂) = 0 then p else shift p) =
      (if Multiplicative.toAdd g₁ = 0 then
        (if Multiplicative.toAdd g₂ = 0 then p else shift p)
      else shift (if Multiplicative.toAdd g₂ = 0 then p else shift p))
    rw [toAdd_mul]
    have hcase : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcase (Multiplicative.toAdd g₁) with h1 | h1 <;>
    rcases hcase (Multiplicative.toAdd g₂) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h1, h2, h11, shift_shift]

private instance instContinuousConstSMulG2Cyl : ContinuousConstSMul G2 Cyl where
  continuous_const_smul g := by
    change Continuous (fun p : Cyl => if Multiplicative.toAdd g = 0 then p else shift p)
    split_ifs
    · exact continuous_id
    · exact shift_continuous

private lemma isFreeAction_G2 : IsFreeAction G2 Cyl := by
  intro g x hgx
  change (if Multiplicative.toAdd g = 0 then x else shift x) = x at hgx
  by_cases h : Multiplicative.toAdd g = 0
  · exact Multiplicative.toAdd.injective (by simpa using h)
  · rw [if_neg h] at hgx
    exact absurd hgx (shift_ne_self x)

private noncomputable def collarMap :
    (𝓡∂ 2).boundary Cyl × ↥(Ico (0 : ℝ) 1) → Cyl :=
  fun ⟨x, t⟩ =>
    (x.1.1,
      ⟨if x.1.2.1 = 0 then t.1 / 2 else 2 - t.1 / 2, by
        split_ifs <;> constructor <;> linarith [t.2.1, t.2.2]⟩)

private lemma range_collarMap :
    range collarMap = {p : Cyl | p.2.1 < 1 / 2 ∨ 3 / 2 < p.2.1} := by
  ext ⟨θ, t⟩
  change (∃ q, collarMap q = (θ, t)) ↔ t.1 < 1 / 2 ∨ 3 / 2 < t.1
  constructor
  · rintro ⟨⟨⟨⟨θ', s⟩, hs⟩, ⟨u, hu⟩⟩, heq⟩
    have ht : t.1 = if s.1 = 0 then u / 2 else 2 - u / 2 :=
      congrArg (fun p : Cyl => p.2.1) heq |>.symm
    rw [ht]
    split_ifs
    · left; linarith [hu.2]
    · right; linarith [hu.2]
  · rintro (hlt | hgt)
    · have hb : (θ, ⟨0, ⟨le_rfl, by norm_num⟩⟩) ∈ (𝓡∂ 2).boundary Cyl :=
        (mem_boundary_cyl_iff _).mpr (Or.inl rfl)
      refine ⟨(⟨(θ, ⟨0, ⟨le_rfl, by norm_num⟩⟩), hb⟩,
        ⟨2 * t.1, ⟨by linarith [t.2.1], by linarith⟩⟩), ?_⟩
      apply Prod.ext; · rfl
      apply Subtype.ext; simp [collarMap]
    · have hb : (θ, ⟨2, ⟨by norm_num, le_rfl⟩⟩) ∈ (𝓡∂ 2).boundary Cyl :=
        (mem_boundary_cyl_iff _).mpr (Or.inr rfl)
      refine ⟨(⟨(θ, ⟨2, ⟨by norm_num, le_rfl⟩⟩), hb⟩,
        ⟨2 * (2 - t.1), ⟨by linarith [t.2.2], by linarith⟩⟩), ?_⟩
      apply Prod.ext; · rfl
      apply Subtype.ext; simp [collarMap]

private lemma halfCollar_collarMap :
    halfCollar collarMap = {p : Cyl | p.2.1 < 1 / 4 ∨ 7 / 4 < p.2.1} := by
  ext ⟨θ, t⟩
  change (∃ q, q.2.1 < 1 / 2 ∧ collarMap q = (θ, t)) ↔ t.1 < 1 / 4 ∨ 7 / 4 < t.1
  constructor
  · rintro ⟨⟨⟨⟨θ', s⟩, hs⟩, ⟨u, hu⟩⟩, hu_lt, heq⟩
    have ht : t.1 = if s.1 = 0 then u / 2 else 2 - u / 2 :=
      congrArg (fun p : Cyl => p.2.1) heq |>.symm
    rw [ht]
    split_ifs
    · left; linarith
    · right; linarith
  · rintro (hlt | hgt)
    · have hb : (θ, ⟨0, ⟨le_rfl, by norm_num⟩⟩) ∈ (𝓡∂ 2).boundary Cyl :=
        (mem_boundary_cyl_iff _).mpr (Or.inl rfl)
      refine ⟨(⟨(θ, ⟨0, ⟨le_rfl, by norm_num⟩⟩), hb⟩,
        ⟨2 * t.1, ⟨by linarith [t.2.1], by linarith⟩⟩), by dsimp; linarith, ?_⟩
      apply Prod.ext; · rfl
      apply Subtype.ext; simp [collarMap]
    · have hb : (θ, ⟨2, ⟨by norm_num, le_rfl⟩⟩) ∈ (𝓡∂ 2).boundary Cyl :=
        (mem_boundary_cyl_iff _).mpr (Or.inr rfl)
      refine ⟨(⟨(θ, ⟨2, ⟨by norm_num, le_rfl⟩⟩), hb⟩,
        ⟨2 * (2 - t.1), ⟨by linarith [t.2.2], by linarith⟩⟩), by dsimp; linarith, ?_⟩
      apply Prod.ext; · rfl
      apply Subtype.ext; simp [collarMap]

private lemma isEquivariantCollar_collarMap :
    IsEquivariantCollar 2 G2 Cyl collarMap := by
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Continuous collarMap := by
      have h0 : Continuous (fun q : (𝓡∂ 2).boundary Cyl × ↥(Ico (0 : ℝ) 1) => q.1.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
      have h1 : Continuous (fun q : (𝓡∂ 2).boundary Cyl × ↥(Ico (0 : ℝ) 1) =>
          if q.1.1.2.1 = 0 then q.2.1 / 2 else 2 - q.2.1 / 2) := by
        rw [continuous_iff_continuousAt]
        intro q
        have hq := (mem_boundary_cyl_iff q.1.1).mp q.1.2
        rcases hq with h0q | h2q
        · have hopen : IsOpen {r : (𝓡∂ 2).boundary Cyl × ↥(Ico (0 : ℝ) 1) | r.1.1.2.1 < 1} :=
            isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_fst))) continuous_const
          refine ((continuous_subtype_val.comp continuous_snd).div_const 2).continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds (show q.1.1.2.1 < 1 by linarith)] with r hr
          have hr0 : r.1.1.2.1 = 0 := by
            rcases (mem_boundary_cyl_iff r.1.1).mp r.1.2 with h | h <;> linarith
          simp [hr0]
        · have hopen : IsOpen {r : (𝓡∂ 2).boundary Cyl × ↥(Ico (0 : ℝ) 1) | 1 < r.1.1.2.1} :=
            isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_snd.comp
              (continuous_subtype_val.comp continuous_fst)))
          have hsub : Continuous (fun r : (𝓡∂ 2).boundary Cyl × ↥(Ico (0 : ℝ) 1) =>
              (2 : ℝ) - r.2.1 / 2) :=
            continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)
          refine hsub.continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds (show 1 < q.1.1.2.1 by linarith)] with r hr
          have hr2 : r.1.1.2.1 ≠ 0 := by linarith
          simp [hr2]
      exact h0.prodMk (h1.subtype_mk _)
    have hopen_rng : IsOpen (range collarMap) := by
      rw [range_collarMap]
      exact (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    let inv : ↥(range collarMap) → (𝓡∂ 2).boundary Cyl × ↥(Ico (0 : ℝ) 1) := fun p =>
      if h : p.1.2.1 < 1 / 2 then
        (⟨(p.1.1, ⟨0, ⟨le_rfl, by norm_num⟩⟩), (mem_boundary_cyl_iff _).mpr (Or.inl rfl)⟩,
          ⟨2 * p.1.2.1, ⟨by linarith [p.1.2.2.1], by linarith⟩⟩)
      else
        (⟨(p.1.1, ⟨2, ⟨by norm_num, le_rfl⟩⟩), (mem_boundary_cyl_iff _).mpr (Or.inr rfl)⟩,
          ⟨2 * (2 - p.1.2.1), ⟨by linarith [p.1.2.2.2], by
            have hp : p.1.2.1 < 1 / 2 ∨ 3 / 2 < p.1.2.1 := by
              simpa [range_collarMap] using p.2
            rcases hp with hlt | hgt
            · exact absurd hlt h
            · linarith⟩⟩)
    have hinv_cont : Continuous inv := by
      refine Continuous.prodMk ?_ ?_
      · rw [continuous_iff_continuousAt]
        intro p
        rw [IsInducing.subtypeVal.continuousAt_iff]
        have hp : p.1.2.1 < 1 / 2 ∨ 3 / 2 < p.1.2.1 := by simpa [range_collarMap] using p.2
        rcases hp with hlt | hgt
        · have hopen : IsOpen {q : ↥(range collarMap) | q.1.2.1 < 1 / 2} :=
            isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
              continuous_const
          have hc : Continuous (fun q : ↥(range collarMap) =>
              ((q.1.1, ⟨0, ⟨le_rfl, by norm_num⟩⟩) : Cyl)) :=
            (continuous_fst.comp continuous_subtype_val).prodMk continuous_const
          refine hc.continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds hlt] with q hq
          change ((q.1.1, ⟨0, ⟨le_rfl, by norm_num⟩⟩) : Cyl) = (inv q).1.1
          simp only [inv, hq, ↓reduceDIte]
        · have hopen : IsOpen {q : ↥(range collarMap) | 3 / 2 < q.1.2.1} :=
            isOpen_lt continuous_const
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          have hc : Continuous (fun q : ↥(range collarMap) =>
              ((q.1.1, ⟨2, ⟨by norm_num, le_rfl⟩⟩) : Cyl)) :=
            (continuous_fst.comp continuous_subtype_val).prodMk continuous_const
          refine hc.continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds hgt] with q hq
          have hnlt : ¬q.1.2.1 < 1 / 2 := by linarith
          change ((q.1.1, ⟨2, ⟨by norm_num, le_rfl⟩⟩) : Cyl) = (inv q).1.1
          simp only [inv, hnlt, ↓reduceDIte]
      · rw [continuous_iff_continuousAt]
        intro p
        rw [IsInducing.subtypeVal.continuousAt_iff]
        have hp : p.1.2.1 < 1 / 2 ∨ 3 / 2 < p.1.2.1 := by simpa [range_collarMap] using p.2
        rcases hp with hlt | hgt
        · have hopen : IsOpen {q : ↥(range collarMap) | q.1.2.1 < 1 / 2} :=
            isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
              continuous_const
          have hc : Continuous (fun q : ↥(range collarMap) => (2 : ℝ) * q.1.2.1) :=
            continuous_const.mul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          refine hc.continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds hlt] with q hq
          change (2 : ℝ) * q.1.2.1 = (inv q).2.1
          simp only [inv, hq, ↓reduceDIte]
        · have hopen : IsOpen {q : ↥(range collarMap) | 3 / 2 < q.1.2.1} :=
            isOpen_lt continuous_const
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          have hc : Continuous (fun q : ↥(range collarMap) => (2 : ℝ) * (2 - q.1.2.1)) :=
            continuous_const.mul (continuous_const.sub
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
          refine hc.continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds hgt] with q hq
          have hnlt : ¬q.1.2.1 < 1 / 2 := by linarith
          change (2 : ℝ) * (2 - q.1.2.1) = (inv q).2.1
          simp only [inv, hnlt, ↓reduceDIte]
    have hleft : ∀ q, inv ⟨collarMap q, mem_range_self q⟩ = q := by
      rintro ⟨⟨⟨θ, s⟩, hs⟩, ⟨u, hu⟩⟩
      rcases (mem_boundary_cyl_iff (θ, s)).mp hs with hs0 | hs2
      · change s.1 = 0 at hs0
        have hlt : (collarMap (⟨(θ, s), hs⟩, ⟨u, hu⟩)).2.1 < 1 / 2 := by
          change (if s.1 = 0 then u / 2 else 2 - u / 2) < 1 / 2
          rw [if_pos hs0]; linarith [hu.2]
        simp only [inv, hlt, ↓reduceDIte]
        apply Prod.ext
        · apply Subtype.ext; apply Prod.ext; · rfl
          apply Subtype.ext; exact hs0.symm
        · apply Subtype.ext
          change 2 * (if s.1 = 0 then u / 2 else 2 - u / 2) = u
          rw [if_pos hs0]; ring
      · change s.1 = 2 at hs2
        have hs_ne : s.1 ≠ 0 := by linarith
        have hnlt : ¬(collarMap (⟨(θ, s), hs⟩, ⟨u, hu⟩)).2.1 < 1 / 2 := by
          change ¬(if s.1 = 0 then u / 2 else 2 - u / 2) < 1 / 2
          rw [if_neg hs_ne]; linarith [hu.2]
        simp only [inv, hnlt, ↓reduceDIte]
        apply Prod.ext
        · apply Subtype.ext; apply Prod.ext; · rfl
          apply Subtype.ext; exact hs2.symm
        · apply Subtype.ext
          change 2 * (2 - (if s.1 = 0 then u / 2 else 2 - u / 2)) = u
          rw [if_neg hs_ne]; ring
    have hright : ∀ p : ↥(range collarMap),
        (⟨collarMap (inv p), mem_range_self _⟩ : ↥(range collarMap)) = p := by
      intro p
      apply Subtype.ext
      by_cases h : p.1.2.1 < 1 / 2
      · simp only [inv, h, ↓reduceDIte]
        apply Prod.ext; · rfl
        apply Subtype.ext; simp [collarMap]
      · simp only [inv, h, ↓reduceDIte]
        apply Prod.ext; · rfl
        apply Subtype.ext; simp [collarMap]
    let e : (𝓡∂ 2).boundary Cyl × ↥(Ico (0 : ℝ) 1) ≃ₜ ↥(range collarMap) :=
      { toFun := fun q => ⟨collarMap q, mem_range_self q⟩
        invFun := inv
        left_inv := hleft
        right_inv := hright
        continuous_toFun := hcont.subtype_mk _
        continuous_invFun := hinv_cont }
    have hcomp : collarMap = Subtype.val ∘ e := rfl
    rw [hcomp]
    exact hopen_rng.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  · intro x
    apply Prod.ext; · rfl
    apply Subtype.ext
    rcases (mem_boundary_cyl_iff x.1).mp x.2 with h0 | h2
    · simp [collarMap, h0]
    · simp [collarMap, h2]
  · intro g x t
    have hx : g • x.1 ∈ (𝓡∂ 2).boundary Cyl := by
      rw [mem_boundary_cyl_iff]
      have h := (mem_boundary_cyl_iff x.1).mp x.2
      change (if Multiplicative.toAdd g = 0 then x.1 else shift x.1).2.1 = 0 ∨
        (if Multiplicative.toAdd g = 0 then x.1 else shift x.1).2.1 = 2
      split_ifs <;> simpa [shift] using h
    refine ⟨hx, ?_⟩
    change collarMap (⟨if Multiplicative.toAdd g = 0 then x.1 else shift x.1, hx⟩, t) =
      if Multiplicative.toAdd g = 0 then collarMap (x, t) else shift (collarMap (x, t))
    split_ifs <;> rfl

/-! ### Section 4: The equivariant good cover `𝒰_cyl` of `range collarMap` -/

private noncomputable def tOfY (y : ℝ) : ℝ :=
  1 / 2 - (1 / 2) * Real.exp (-(y + 1) / 8)

private noncomputable def yOfT (t : ℝ) : ℝ :=
  -8 * Real.log (1 - 2 * t) - 1

private lemma tOfY_yOfT {t : ℝ} (ht : t < 1 / 2) : tOfY (yOfT t) = t := by
  unfold tOfY yOfT
  have h12 : 0 < 1 - 2 * t := by linarith
  have hexp : -(-8 * Real.log (1 - 2 * t) - 1 + 1) / 8 = Real.log (1 - 2 * t) := by ring
  rw [hexp, Real.exp_log h12]
  ring

private lemma yOfT_tOfY (y : ℝ) : yOfT (tOfY y) = y := by
  unfold yOfT tOfY
  have h12 : 1 - 2 * (1 / 2 - 1 / 2 * Real.exp (-(y + 1) / 8)) = Real.exp (-(y + 1) / 8) := by ring
  rw [h12, Real.log_exp]
  ring

private lemma tOfY_lt_half (y : ℝ) : tOfY y < 1 / 2 := by
  unfold tOfY; linarith [Real.exp_pos (-(y + 1) / 8)]

private lemma tOfY_nonneg {y : ℝ} (hy : -1 ≤ y) : 0 ≤ tOfY y := by
  unfold tOfY
  have hle : -(y + 1) / 8 ≤ 0 := by linarith
  have hexp : Real.exp (-(y + 1) / 8) ≤ 1 := Real.exp_le_one_iff.mpr hle
  linarith

private lemma tOfY_mem_Icc {y : ℝ} (hy : -1 ≤ y) : tOfY y ∈ Icc (0 : ℝ) 2 :=
  ⟨tOfY_nonneg hy, (tOfY_lt_half y).le.trans (by norm_num)⟩

private lemma yOfT_ge_neg_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) : -1 ≤ yOfT t := by
  unfold yOfT
  have h1 : 1 - 2 * t ≤ 1 := by linarith
  have h2 : 0 < 1 - 2 * t := by linarith
  have hlog : Real.log (1 - 2 * t) ≤ 0 := Real.log_nonpos h2.le h1
  linarith

private lemma tOfY_lt_quarter_of_lt {y : ℝ} (hy : y < 9 / 2) : tOfY y < 1 / 4 := by
  unfold tOfY
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hgt : -Real.log 2 < -(y + 1) / 8 := by linarith
  have hexp : (1 / 2 : ℝ) < Real.exp (-(y + 1) / 8) := by
    have h := Real.exp_strictMono hgt
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa [one_div] using h
  linarith

private lemma tOfY_continuous : Continuous tOfY :=
  continuous_const.sub (continuous_const.mul
    (Real.continuous_exp.comp (((continuous_id.add continuous_const).neg).div_const 8)))

private lemma yOfT_continuousOn : ContinuousOn yOfT (Iio (1 / 2 : ℝ)) := by
  refine ((continuousOn_const.mul ?_).sub continuousOn_const)
  exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).log
    (fun t ht => by
      dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; change t < 1 / 2 at ht; linarith)

private lemma arcChart_coe {a x : ℝ} (hx : x ∈ Ioo a (a + 2 / 3)) :
    arcChart a (x : AddCircle (1 : ℝ)) = x :=
  (arcChart a).right_inv hx

private def arcI : Fin 2 → Set ℝ
  | 0 => Ioo (0 : ℝ) (1 / 3)
  | 1 => Ioo (1 / 4 : ℝ) (7 / 12)

private lemma arcI_subset_target (j : Fin 2) : arcI j ⊆ Ioo (0 : ℝ) (2 / 3) := by
  fin_cases j <;> intro x hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma arcI_mem_iff (j : Fin 2) (θ : AddCircle (1 : ℝ)) :
    (∃ α ∈ arcI j, θ = (α : AddCircle (1 : ℝ))) ↔
      θ ∈ (arcChart 0).source ∧ arcChart 0 θ ∈ arcI j := by
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hα0 : α ∈ Ioo (0 : ℝ) (0 + 2 / 3) := by simpa using arcI_subset_target j hα
    exact ⟨⟨α, hα0, rfl⟩, by rw [arcChart_coe hα0]; exact hα⟩
  · rintro ⟨hsrc, hmem⟩
    exact ⟨arcChart 0 θ, hmem, ((arcChart 0).left_inv hsrc).symm⟩

private noncomputable def spiralU : Set Cyl :=
  {p : Cyl | ∃ (s u : ℝ), 4 < s ∧ u ∈ Ioo (-1 : ℝ) 1 ∧
    p.1 = (s : AddCircle (1 : ℝ)) ∧ p.2.1 = tOfY (s + u / 6)}

private noncomputable def spiralU' : Set Cyl := shift '' spiralU

private noncomputable def bSet (j : Fin 2) : Set Cyl :=
  {p : Cyl | ∃ θ ∈ arcI j, p.1 = (θ : AddCircle (1 : ℝ)) ∧ p.2.1 < 1 / 2 ∧ yOfT p.2.1 - θ < 2}

private noncomputable def bSet' (j : Fin 2) : Set Cyl := shift '' bSet j

private noncomputable def pSet (j : Fin 2) (m : ℕ) : Set Cyl :=
  {p : Cyl | ∃ θ ∈ arcI j, p.1 = (θ : AddCircle (1 : ℝ)) ∧ p.2.1 < 1 / 2 ∧
    yOfT p.2.1 - θ ∈ Ioo ((m : ℝ) / 16) ((m : ℝ) / 16 + 1 / 8)}

private noncomputable def pSet' (j : Fin 2) (m : ℕ) : Set Cyl := shift '' pSet j m

private noncomputable def rSet (j : Fin 2) : Set Cyl :=
  {p : Cyl | ∃ θ ∈ arcI j, p.1 = (θ : AddCircle (1 : ℝ)) ∧ 3 / 2 < p.2.1}

private noncomputable def rSet' (j : Fin 2) : Set Cyl := shift '' rSet j

private noncomputable def gPar (θ : ℝ) : ℝ := 13 / 8 + 10 * (θ - 1 / 6) ^ 2

private lemma gPar_bounds {θ : ℝ} (hθ : θ ∈ arcI 0) :
    3 / 2 + 1 / 32 < gPar θ ∧ gPar θ + 1 / 32 < 2 := by
  dsimp [gPar, arcI] at *
  have h1 : |θ - 1 / 6| < 1 / 6 := abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsq : (θ - 1 / 6) ^ 2 < 1 / 36 := by nlinarith [abs_lt.mp h1]
  have hnn : 0 ≤ (θ - 1 / 6) ^ 2 := sq_nonneg _
  constructor <;> linarith

private noncomputable def horseshoeU : Set Cyl :=
  {p : Cyl | ∃ θ ∈ arcI 0, p.1 = (θ : AddCircle (1 : ℝ)) ∧ |p.2.1 - gPar θ| < 1 / 32}

private noncomputable def horseshoeU' : Set Cyl := shift '' horseshoeU

private noncomputable def U_cyl : Set (Set Cyl) :=
  {spiralU, spiralU', horseshoeU, horseshoeU'} ∪
  {U | ∃ j : Fin 2, U = bSet j ∨ U = bSet' j ∨ U = rSet j ∨ U = rSet' j} ∪
  {U | ∃ (j : Fin 2) (m : ℕ), 16 ≤ m ∧ (U = pSet j m ∨ U = pSet' j m)}

private lemma isEquivariantCover_U_cyl : IsEquivariantCover G2 U_cyl := by
  intro g U hU
  change (fun x : Cyl => if Multiplicative.toAdd g = 0 then x else shift x) '' U ∈ U_cyl
  by_cases hg : Multiplicative.toAdd g = 0
  · simp [hg, hU]
  · simp only [hg, ↓reduceIte]
    rcases hU with (h1 | h2) | h3
    · rcases h1 with rfl | rfl | rfl | rfl
      · left; left; right; left; rfl
      · left; left; left; exact shift_image_shift spiralU
      · left; left; right; right; right; rfl
      · left; left; right; right; left; exact shift_image_shift horseshoeU
    · rcases h2 with ⟨j, rfl | rfl | rfl | rfl⟩
      · left; right; exact ⟨j, Or.inr (Or.inl rfl)⟩
      · left; right; exact ⟨j, Or.inl (shift_image_shift _)⟩
      · left; right; exact ⟨j, Or.inr (Or.inr (Or.inr rfl))⟩
      · left; right; exact ⟨j, Or.inr (Or.inr (Or.inl (shift_image_shift _)))⟩
    · rcases h3 with ⟨j, m, hm, rfl | rfl⟩
      · right; exact ⟨j, m, hm, Or.inr rfl⟩
      · right; exact ⟨j, m, hm, Or.inl (shift_image_shift _)⟩

private lemma spiralU_subset_left : spiralU ⊆ {p : Cyl | p.2.1 < 1 / 2} := by
  rintro p ⟨s, u, _, _, _, ht⟩
  change p.2.1 < 1 / 2
  rw [ht]; exact tOfY_lt_half _

private lemma horseshoeU_subset_right : horseshoeU ⊆ {p : Cyl | 3 / 2 < p.2.1} := by
  rintro p ⟨θ, hθ, _, hlt⟩
  change 3 / 2 < p.2.1
  have hb := (gPar_bounds hθ).1
  linarith [(abs_lt.mp hlt).1]

private lemma sUnion_U_cyl : ⋃₀ U_cyl = range collarMap := by
  rw [range_collarMap]
  ext p
  simp only [mem_sUnion]
  constructor
  · rintro ⟨U, hU, hpU⟩
    rcases hU with (h1 | h2) | h3
    · rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl (spiralU_subset_left hpU)
      · rcases hpU with ⟨q, hq, rfl⟩; exact Or.inl (by simpa [shift] using spiralU_subset_left hq)
      · exact Or.inr (horseshoeU_subset_right hpU)
      · rcases hpU with ⟨q, hq, rfl⟩
        exact Or.inr (by simpa [shift] using horseshoeU_subset_right hq)
    · rcases h2 with ⟨j, rfl | rfl | rfl | rfl⟩
      · rcases hpU with ⟨_, _, _, hlt, _⟩; exact Or.inl hlt
      · rcases hpU with ⟨q, ⟨_, _, _, hlt, _⟩, rfl⟩; exact Or.inl hlt
      · rcases hpU with ⟨_, _, _, hgt⟩; exact Or.inr hgt
      · rcases hpU with ⟨q, ⟨_, _, _, hgt⟩, rfl⟩; exact Or.inr hgt
    · rcases h3 with ⟨j, m, _, rfl | rfl⟩
      · rcases hpU with ⟨_, _, _, hlt, _⟩; exact Or.inl hlt
      · rcases hpU with ⟨q, ⟨_, _, _, hlt, _⟩, rfl⟩; exact Or.inl hlt
  · intro hp
    -- Find `j : Fin 2` and `isShifted` so `p.1` (or `(shift p).1`) lies in `coe '' arcI j`
    have harc : (∃ j : Fin 2, ∃ θ ∈ arcI j, p.1 = (θ : AddCircle (1 : ℝ))) ∨
        (∃ j : Fin 2, ∃ θ ∈ arcI j, (shift p).1 = (θ : AddCircle (1 : ℝ))) := by
      set x := (AddCircle.equivIco (1 : ℝ) 0 p.1).1
      have hx := (AddCircle.equivIco (1 : ℝ) 0 p.1).2
      have hcoe : (x : AddCircle (1 : ℝ)) = p.1 :=
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply p.1
      by_cases h1 : x < 1 / 12
      · right; refine ⟨1, x + 1 / 2, ⟨by linarith [hx.1], by linarith⟩, ?_⟩
        dsimp [shift]; rw [← hcoe, ← QuotientAddGroup.mk_add]
      · push Not at h1
        by_cases h2 : x < 7 / 24
        · left; exact ⟨0, x, ⟨by linarith, by linarith⟩, hcoe.symm⟩
        · push Not at h2
          by_cases h3 : x < 13 / 24
          · left; exact ⟨1, x, ⟨by linarith, by linarith⟩, hcoe.symm⟩
          · push Not at h3
            by_cases h4 : x < 19 / 24
            · right; refine ⟨0, x - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
              dsimp only [shift]
              rw [← hcoe, ← QuotientAddGroup.mk_add, coe_addCircle_eq_iff]
              exact ⟨-1, by ring⟩
            · push Not at h4
              right; refine ⟨1, x - 1 / 2, ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
              dsimp only [shift]
              rw [← hcoe, ← QuotientAddGroup.mk_add, coe_addCircle_eq_iff]
              exact ⟨-1, by ring⟩
    -- Helper: cover any point `q` with `q.1 ∈ coe '' arcI j`
    have hcov_base : ∀ (q : Cyl) (j : Fin 2) (θ : ℝ), θ ∈ arcI j →
        q.1 = (θ : AddCircle (1 : ℝ)) → (q.2.1 < 1 / 2 ∨ 3 / 2 < q.2.1) →
        ∃ U ∈ U_cyl, q ∈ U := by
      intro q j θ hθ hq1 hq2
      rcases hq2 with hlt | hgt
      · by_cases hw : yOfT q.2.1 - θ < 2
        · exact ⟨bSet j, Or.inl (Or.inr ⟨j, Or.inl rfl⟩), ⟨θ, hθ, hq1, hlt, hw⟩⟩
        · push Not at hw
          set w : ℝ := yOfT q.2.1 - θ
          set m : ℕ := Nat.floor (16 * w) - 1
          have h16w : (32 : ℝ) ≤ 16 * w := by linarith
          have hfl_ge : 32 ≤ Nat.floor (16 * w) := by
            exact_mod_cast Nat.le_floor h16w
          have hm_ge : 16 ≤ m := by omega
          have hm_lt : (m : ℝ) / 16 < w := by
            have hle : ((Nat.floor (16 * w) : ℕ) : ℝ) ≤ 16 * w :=
              Nat.floor_le (by linarith)
            have hm_eq : (m : ℝ) = (Nat.floor (16 * w) : ℝ) - 1 := by
              have : m + 1 = Nat.floor (16 * w) := by omega
              have hcast : ((m + 1 : ℕ) : ℝ) = (Nat.floor (16 * w) : ℝ) := by exact_mod_cast this
              push_cast at hcast; linarith
            linarith
          have hw_lt : w < (m : ℝ) / 16 + 1 / 8 := by
            have hlt' : 16 * w < (Nat.floor (16 * w) : ℝ) + 1 := Nat.lt_floor_add_one (16 * w)
            have hm_eq : (m : ℝ) = (Nat.floor (16 * w) : ℝ) - 1 := by
              have : m + 1 = Nat.floor (16 * w) := by omega
              have hcast : ((m + 1 : ℕ) : ℝ) = (Nat.floor (16 * w) : ℝ) := by exact_mod_cast this
              push_cast at hcast; linarith
            linarith
          exact ⟨pSet j m, Or.inr ⟨j, m, hm_ge, Or.inl rfl⟩, ⟨θ, hθ, hq1, hlt, hm_lt, hw_lt⟩⟩
      · exact ⟨rSet j, Or.inl (Or.inr ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩), ⟨θ, hθ, hq1, hgt⟩⟩
    rcases harc with ⟨j, θ, hθ, h1⟩ | ⟨j, θ, hθ, h1⟩
    · exact hcov_base p j θ hθ h1 hp
    · obtain ⟨U, hU, hmem⟩ := hcov_base (shift p) j θ hθ h1 hp
      have hgU : shift '' U ∈ U_cyl := by
        have h := isEquivariantCover_U_cyl (Multiplicative.ofAdd (1 : ZMod 2)) U hU
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simpa [HSMul.hSMul, SMul.smul, hne] using h
      exact ⟨shift '' U, hgU, ⟨shift p, hmem, shift_shift p⟩⟩

private lemma isOpen_spiralU : IsOpen spiralU := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨θ₀, t₀⟩ ⟨s₀, u₀, hs₀, hu₀, rfl, ht₀⟩
  set δ : ℝ := min (1 / 12) (min ((s₀ - 4) / 2) ((1 - |u₀|) / 12))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith)
    (by have := abs_lt.mpr hu₀; linarith))
  set W : Set Cyl :=
    (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (s₀ - δ) (s₀ + δ)) ×ˢ
    {t : ↥(Icc (0 : ℝ) 2) | t.1 < 1 / 2 ∧ |yOfT t.1 - (s₀ + u₀ / 6)| < δ}
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro ⟨θ, t⟩ ⟨⟨s, hs, rfl⟩, ⟨ht_lt, hy_lt⟩⟩
    have hds : |s - s₀| < δ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs4 : 4 < s := by
      have : δ ≤ (s₀ - 4) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp hds).1]
    set u : ℝ := 6 * (yOfT t.1 - s)
    have hu_mem : u ∈ Ioo (-1 : ℝ) 1 := by
      have hδu : δ ≤ (1 - |u₀|) / 12 := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : |yOfT t.1 - s| < |u₀| / 6 + 2 * δ := by
        have htri : |yOfT t.1 - s| ≤ |yOfT t.1 - (s₀ + u₀ / 6)| + |s₀ - s| + |u₀ / 6| := by
          have : yOfT t.1 - s = (yOfT t.1 - (s₀ + u₀ / 6)) + (s₀ - s) + u₀ / 6 := by ring
          rw [this]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_sub_comm s₀ s, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
        linarith
      have habs : |u| < 1 := by
        dsimp [u]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
      exact abs_lt.mp habs
    refine ⟨s, u, hs4, hu_mem, rfl, ?_⟩
    have : s + u / 6 = yOfT t.1 := by dsimp [u]; ring
    rw [this, tOfY_yOfT ht_lt]
  · refine ((AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap _ isOpen_Ioo).prod ?_
    have hopen1 : IsOpen {t : ↥(Icc (0 : ℝ) 2) | t.1 < 1 / 2} :=
      isOpen_lt continuous_subtype_val continuous_const
    rw [isOpen_iff_forall_mem_open]
    rintro t ⟨ht1, ht2⟩
    have hcont : ContinuousAt (fun x : ↥(Icc (0 : ℝ) 2) => |yOfT x.1 - (s₀ + u₀ / 6)|) t := by
      have hy : ContinuousAt (fun x : ↥(Icc (0 : ℝ) 2) => yOfT x.1) t :=
        (yOfT_continuousOn.continuousAt (isOpen_Iio.mem_nhds ht1)).comp
          continuous_subtype_val.continuousAt
      exact (hy.sub continuousAt_const).abs
    have hmem : {x : ↥(Icc (0 : ℝ) 2) | x.1 < 1 / 2 ∧ |yOfT x.1 - (s₀ + u₀ / 6)| < δ} ∈ 𝓝 t :=
      Filter.inter_mem (hopen1.mem_nhds ht1) (hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds ht2))
    obtain ⟨V, hVsub, hVopen, htV⟩ := _root_.mem_nhds_iff.mp hmem
    exact ⟨V, hVsub, hVopen, htV⟩
  · refine ⟨⟨s₀, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    change t₀.1 < 1 / 2 ∧ |yOfT t₀.1 - (s₀ + u₀ / 6)| < δ
    change t₀.1 = tOfY (s₀ + u₀ / 6) at ht₀
    rw [ht₀]
    refine ⟨tOfY_lt_half _, ?_⟩
    rw [yOfT_tOfY, sub_self, abs_zero]
    exact hδ

private lemma isOpen_U_cyl : ∀ U ∈ U_cyl, IsOpen U := by
  have isOpen_bSet : ∀ j : Fin 2, IsOpen (bSet j) := by
    intro j
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨θ, hθ, hp1, hlt, hw⟩
    have hsrc : p.1 ∈ (arcChart 0).source := ((arcI_mem_iff j p.1).mp ⟨θ, hθ, hp1⟩).1
    have hcont_arc : ContinuousAt (fun q : Cyl => arcChart 0 q.1) p :=
      ((arcChart 0).continuousOn_toFun.continuousAt ((arcChart 0).open_source.mem_nhds hsrc)).comp
        continuous_fst.continuousAt
    have hcont_y : ContinuousAt (fun q : Cyl => yOfT q.2.1) p :=
      (yOfT_continuousOn.continuousAt (isOpen_Iio.mem_nhds hlt)).comp
        (f := fun q : Cyl => q.2.1) (continuous_subtype_val.comp continuous_snd).continuousAt
    have hmem_nhds : bSet j ∈ 𝓝 p := by
      have h1 : {q : Cyl | q.1 ∈ (arcChart 0).source} ∈ 𝓝 p :=
        ((arcChart 0).open_source.preimage continuous_fst).mem_nhds hsrc
      have h2 : {q : Cyl | arcChart 0 q.1 ∈ arcI j} ∈ 𝓝 p := by
        have hopenI : IsOpen (arcI j) := by fin_cases j <;> exact isOpen_Ioo
        exact hcont_arc.preimage_mem_nhds (hopenI.mem_nhds
          (((arcI_mem_iff j p.1).mp ⟨θ, hθ, hp1⟩).2))
      have h3 : {q : Cyl | q.2.1 < 1 / 2} ∈ 𝓝 p :=
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).mem_nhds hlt
      have h4 : {q : Cyl | yOfT q.2.1 - arcChart 0 q.1 < 2} ∈ 𝓝 p := by
        have hθeq : arcChart 0 p.1 = θ := by
          rw [hp1]; exact arcChart_coe (by simpa using arcI_subset_target j hθ)
        exact (hcont_y.sub hcont_arc).preimage_mem_nhds
          (isOpen_Iio.mem_nhds (by change yOfT p.2.1 - arcChart 0 p.1 < 2; rwa [hθeq]))
      filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
      exact ⟨arcChart 0 q.1, hq2, ((arcChart 0).left_inv hq1).symm, hq3, hq4⟩
    obtain ⟨V, hVsub, hVopen, hpV⟩ := _root_.mem_nhds_iff.mp hmem_nhds
    exact ⟨V, hVsub, hVopen, hpV⟩
  have isOpen_pSet : ∀ (j : Fin 2) (m : ℕ), IsOpen (pSet j m) := by
    intro j m
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨θ, hθ, hp1, hlt, hw⟩
    have hsrc : p.1 ∈ (arcChart 0).source := ((arcI_mem_iff j p.1).mp ⟨θ, hθ, hp1⟩).1
    have hcont_arc : ContinuousAt (fun q : Cyl => arcChart 0 q.1) p :=
      ((arcChart 0).continuousOn_toFun.continuousAt ((arcChart 0).open_source.mem_nhds hsrc)).comp
        continuous_fst.continuousAt
    have hcont_y : ContinuousAt (fun q : Cyl => yOfT q.2.1) p :=
      (yOfT_continuousOn.continuousAt (isOpen_Iio.mem_nhds hlt)).comp
        (f := fun q : Cyl => q.2.1) (continuous_subtype_val.comp continuous_snd).continuousAt
    have hmem_nhds : pSet j m ∈ 𝓝 p := by
      have h1 : {q : Cyl | q.1 ∈ (arcChart 0).source} ∈ 𝓝 p :=
        ((arcChart 0).open_source.preimage continuous_fst).mem_nhds hsrc
      have h2 : {q : Cyl | arcChart 0 q.1 ∈ arcI j} ∈ 𝓝 p := by
        have hopenI : IsOpen (arcI j) := by fin_cases j <;> exact isOpen_Ioo
        exact hcont_arc.preimage_mem_nhds (hopenI.mem_nhds
          (((arcI_mem_iff j p.1).mp ⟨θ, hθ, hp1⟩).2))
      have h3 : {q : Cyl | q.2.1 < 1 / 2} ∈ 𝓝 p :=
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).mem_nhds hlt
      have h4 : {q : Cyl | yOfT q.2.1 - arcChart 0 q.1 ∈
          Ioo ((m : ℝ) / 16) ((m : ℝ) / 16 + 1 / 8)} ∈ 𝓝 p := by
        have hθeq : arcChart 0 p.1 = θ := by
          rw [hp1]; exact arcChart_coe (by simpa using arcI_subset_target j hθ)
        exact (hcont_y.sub hcont_arc).preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by
            change yOfT p.2.1 - arcChart 0 p.1 ∈ Ioo ((m : ℝ) / 16) ((m : ℝ) / 16 + 1 / 8)
            rwa [hθeq]))
      filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
      exact ⟨arcChart 0 q.1, hq2, ((arcChart 0).left_inv hq1).symm, hq3, hq4⟩
    obtain ⟨V, hVsub, hVopen, hpV⟩ := _root_.mem_nhds_iff.mp hmem_nhds
    exact ⟨V, hVsub, hVopen, hpV⟩
  have isOpen_rSet : ∀ j : Fin 2, IsOpen (rSet j) := by
    intro j
    have hopenI : IsOpen (arcI j) := by fin_cases j <;> exact isOpen_Ioo
    have heq : rSet j = (((↑) : ℝ → AddCircle (1 : ℝ)) '' arcI j) ×ˢ
        {t : ↥(Icc (0 : ℝ) 2) | 3 / 2 < t.1} := by
      ext ⟨θ, t⟩
      simp only [rSet, mem_prod]
      constructor
      · rintro ⟨α, hα, rfl, ht⟩; exact ⟨⟨α, hα, rfl⟩, ht⟩
      · rintro ⟨⟨α, hα, rfl⟩, ht⟩; exact ⟨α, hα, rfl, ht⟩
    rw [heq]
    exact ((AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap _ hopenI).prod
      (isOpen_lt continuous_const continuous_subtype_val)
  have isOpen_horseshoeU : IsOpen horseshoeU := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨θ, hθ, hp1, hlt⟩
    have hsrc : p.1 ∈ (arcChart 0).source := ((arcI_mem_iff 0 p.1).mp ⟨θ, hθ, hp1⟩).1
    have hcont_arc : ContinuousAt (fun q : Cyl => arcChart 0 q.1) p :=
      ((arcChart 0).continuousOn_toFun.continuousAt ((arcChart 0).open_source.mem_nhds hsrc)).comp
        continuous_fst.continuousAt
    have hcont_g : ContinuousAt (fun q : Cyl => |q.2.1 - gPar (arcChart 0 q.1)|) p := by
      have hg : Continuous gPar := by
        unfold gPar; exact continuous_const.add (continuous_const.mul
          ((continuous_id.sub continuous_const).pow 2))
      exact ((continuous_subtype_val.comp continuous_snd).continuousAt.sub
        (hg.continuousAt.comp hcont_arc)).abs
    have hmem_nhds : horseshoeU ∈ 𝓝 p := by
      have h1 : {q : Cyl | q.1 ∈ (arcChart 0).source} ∈ 𝓝 p :=
        ((arcChart 0).open_source.preimage continuous_fst).mem_nhds hsrc
      have h2 : {q : Cyl | arcChart 0 q.1 ∈ arcI 0} ∈ 𝓝 p :=
        hcont_arc.preimage_mem_nhds (isOpen_Ioo.mem_nhds
          (((arcI_mem_iff 0 p.1).mp ⟨θ, hθ, hp1⟩).2))
      have h3 : {q : Cyl | |q.2.1 - gPar (arcChart 0 q.1)| < 1 / 32} ∈ 𝓝 p := by
        have hθeq : arcChart 0 p.1 = θ := by
          rw [hp1]; exact arcChart_coe (by simpa using arcI_subset_target 0 hθ)
        exact hcont_g.preimage_mem_nhds (isOpen_Iio.mem_nhds (by rwa [hθeq]))
      filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
      exact ⟨arcChart 0 q.1, hq2, ((arcChart 0).left_inv hq1).symm, hq3⟩
    obtain ⟨V, hVsub, hVopen, hpV⟩ := _root_.mem_nhds_iff.mp hmem_nhds
    exact ⟨V, hVsub, hVopen, hpV⟩
  intro U hU
  rcases hU with (h1 | h2) | h3
  · rcases h1 with rfl | rfl | rfl | rfl
    · exact isOpen_spiralU
    · exact shiftHomeo.isOpenMap _ isOpen_spiralU
    · exact isOpen_horseshoeU
    · exact shiftHomeo.isOpenMap _ isOpen_horseshoeU
  · rcases h2 with ⟨j, rfl | rfl | rfl | rfl⟩
    · exact isOpen_bSet j
    · exact shiftHomeo.isOpenMap _ (isOpen_bSet j)
    · exact isOpen_rSet j
    · exact shiftHomeo.isOpenMap _ (isOpen_rSet j)
  · rcases h3 with ⟨j, m, _, rfl | rfl⟩
    · exact isOpen_pSet j m
    · exact shiftHomeo.isOpenMap _ (isOpen_pSet j m)

/-! #### The 5 homeomorphism building blocks for `IsGoodCover 2 U_cyl` -/

private noncomputable def spiralHomeo : ↥spiralU ≃ₜ ↥(Ioi (4 : ℝ)) × ↥(Ioo (-1 : ℝ) 1) := by
  let fwd : ↥(Ioi (4 : ℝ)) × ↥(Ioo (-1 : ℝ) 1) → ↥spiralU := fun ⟨s, u⟩ =>
    ⟨((s.1 : AddCircle (1 : ℝ)), ⟨tOfY (s.1 + u.1 / 6), tOfY_mem_Icc (by
      have := s.2; have := u.2.1; change 4 < s.1 at *; linarith)⟩),
      ⟨s.1, u.1, s.2, u.2, rfl, rfl⟩⟩
  have hbij : Function.Bijective fwd := by
    constructor
    · rintro ⟨⟨s₁, hs₁⟩, ⟨u₁, hu₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨u₂, hu₂⟩⟩ heq
      have h1 : (s₁ : AddCircle (1 : ℝ)) = (s₂ : AddCircle (1 : ℝ)) :=
        congrArg (fun p : ↥spiralU => p.1.1) heq
      have h2 : tOfY (s₁ + u₁ / 6) = tOfY (s₂ + u₂ / 6) :=
        congrArg (fun p : ↥spiralU => p.1.2.1) heq
      have hy : s₁ + u₁ / 6 = s₂ + u₂ / 6 := by
        have := congrArg yOfT h2; rwa [yOfT_tOfY, yOfT_tOfY] at this
      have hds : |s₂ - s₁| < 1 := by
        have : s₂ - s₁ = (u₁ - u₂) / 6 := by linarith
        rw [this]; exact abs_lt.mpr ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
      have hs : s₁ = s₂ := coe_addCircle_inj_of_abs_lt_one h1 hds
      have hu : u₁ = u₂ := by linarith
      exact Prod.ext (Subtype.ext hs) (Subtype.ext hu)
    · rintro ⟨⟨θ, t⟩, ⟨s, u, hs, hu, h1, ht⟩⟩
      refine ⟨(⟨s, hs⟩, ⟨u, hu⟩), ?_⟩
      apply Subtype.ext; apply Prod.ext; · exact h1.symm
      apply Subtype.ext; exact ht.symm
  have hcont : Continuous fwd := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_quotient_mk'.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    exact tOfY_continuous.comp ((continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).div_const 6))
  let e : ↥(Ioi (4 : ℝ)) × ↥(Ioo (-1 : ℝ) 1) ≃ ↥spiralU := Equiv.ofBijective fwd hbij
  have hinv_cont : Continuous e.symm := by
    rw [continuous_iff_continuousAt]
    intro p
    set su := e.symm p
    have hsu : fwd su = p := e.apply_symm_apply p
    have hp1 : p.1.1 = (su.1.1 : AddCircle (1 : ℝ)) :=
      (congrArg (fun q : ↥spiralU => q.1.1) hsu).symm
    have hp2 : p.1.2.1 = tOfY (su.1.1 + su.2.1 / 6) :=
      (congrArg (fun q : ↥spiralU => q.1.2.1) hsu).symm
    set a : ℝ := su.1.1 - 1 / 3
    have hsrc : p.1.1 ∈ (arcChart a).source := ⟨su.1.1, ⟨by dsimp [a]; linarith,
      by dsimp [a]; linarith⟩, hp1.symm⟩
    have hopenW : IsOpen {q : ↥spiralU | q.1.1 ∈ (arcChart a).source ∧
        |yOfT q.1.2.1 - arcChart a q.1.1| < 1 / 3} := by
      rw [isOpen_iff_forall_mem_open]
      rintro q ⟨hq1, hq2⟩
      have hc1 : ContinuousAt (fun r : ↥spiralU => arcChart a r.1.1) q :=
        ((arcChart a).continuousOn_toFun.continuousAt ((arcChart a).open_source.mem_nhds hq1)).comp
          (f := fun r : ↥spiralU => r.1.1) (continuous_fst.comp continuous_subtype_val).continuousAt
      have hc2 : ContinuousAt (fun r : ↥spiralU => yOfT r.1.2.1) q :=
        (yOfT_continuousOn.continuousAt (isOpen_Iio.mem_nhds (spiralU_subset_left q.2))).comp
          (f := fun r : ↥spiralU => r.1.2.1)
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      have hmem : {r : ↥spiralU | r.1.1 ∈ (arcChart a).source ∧
          |yOfT r.1.2.1 - arcChart a r.1.1| < 1 / 3} ∈ 𝓝 q :=
        Filter.inter_mem
          (((arcChart a).open_source.preimage
            (continuous_fst.comp continuous_subtype_val)).mem_nhds hq1)
          ((hc2.sub hc1).abs.preimage_mem_nhds (isOpen_Iio.mem_nhds hq2))
      obtain ⟨V, hVs, hVo, hqV⟩ := _root_.mem_nhds_iff.mp hmem
      exact ⟨V, hVs, hVo, hqV⟩
    have hpW : p ∈ {q : ↥spiralU | q.1.1 ∈ (arcChart a).source ∧
        |yOfT q.1.2.1 - arcChart a q.1.1| < 1 / 3} := by
      refine ⟨hsrc, ?_⟩
      have harc : arcChart a p.1.1 = su.1.1 := by
        rw [hp1]; exact arcChart_coe ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
      rw [harc, hp2, yOfT_tOfY]
      have : su.1.1 + su.2.1 / 6 - su.1.1 = su.2.1 / 6 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have := abs_lt.mpr su.2.2
      linarith
    have hcont_local : ContinuousAt (fun q : ↥spiralU =>
        (arcChart a q.1.1, 6 * (yOfT q.1.2.1 - arcChart a q.1.1))) p := by
      have hc1 : ContinuousAt (fun r : ↥spiralU => arcChart a r.1.1) p :=
        ((arcChart a).continuousOn_toFun.continuousAt ((arcChart a).open_source.mem_nhds hsrc)).comp
          (f := fun r : ↥spiralU => r.1.1) (continuous_fst.comp continuous_subtype_val).continuousAt
      have hc2 : ContinuousAt (fun r : ↥spiralU => yOfT r.1.2.1) p :=
        (yOfT_continuousOn.continuousAt (isOpen_Iio.mem_nhds (spiralU_subset_left p.2))).comp
          (f := fun r : ↥spiralU => r.1.2.1)
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      exact hc1.prodMk (continuousAt_const.mul (hc2.sub hc1))
    have hind : IsInducing (fun z : ↥(Ioi (4 : ℝ)) × ↥(Ioo (-1 : ℝ) 1) => (z.1.1, z.2.1)) :=
      IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
    rw [hind.continuousAt_iff]
    refine hcont_local.congr ?_
    filter_upwards [hopenW.mem_nhds hpW] with q ⟨hq1, hq2⟩
    set sq := e.symm q
    have hsq : fwd sq = q := e.apply_symm_apply q
    have hq_fst : q.1.1 = (sq.1.1 : AddCircle (1 : ℝ)) :=
      (congrArg (fun r : ↥spiralU => r.1.1) hsq).symm
    have hq_snd : q.1.2.1 = tOfY (sq.1.1 + sq.2.1 / 6) :=
      (congrArg (fun r : ↥spiralU => r.1.2.1) hsq).symm
    have hcoe_eq : (arcChart a q.1.1 : AddCircle (1 : ℝ)) = (sq.1.1 : AddCircle (1 : ℝ)) := by
      rw [← hq_fst]; exact (arcChart a).left_inv hq1
    have hdiff_lt : |sq.1.1 - arcChart a q.1.1| < 1 := by
      rw [hq_snd, yOfT_tOfY] at hq2
      have htri : |sq.1.1 - arcChart a q.1.1| ≤
          |sq.1.1 + sq.2.1 / 6 - arcChart a q.1.1| + |sq.2.1 / 6| := by
        have : sq.1.1 - arcChart a q.1.1 =
            (sq.1.1 + sq.2.1 / 6 - arcChart a q.1.1) - sq.2.1 / 6 := by ring
        rw [this]; exact abs_sub _ _
      have hu_lt : |sq.2.1 / 6| < 1 / 6 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        linarith [abs_lt.mpr sq.2.2]
      linarith
    have hs_eq : arcChart a q.1.1 = sq.1.1 := coe_addCircle_inj_of_abs_lt_one hcoe_eq hdiff_lt
    apply Prod.ext
    · exact hs_eq
    · change 6 * (yOfT q.1.2.1 - arcChart a q.1.1) = sq.2.1
      rw [hq_snd, yOfT_tOfY, hs_eq]; ring
  exact
    { toEquiv := e.symm
      continuous_toFun := hinv_cont
      continuous_invFun := hcont }

private lemma homeo_of_box_R {W : Set Cyl} {A B : ℝ} (hAB : A < B) (hlen : B - A ≤ 2 / 3)
    (hW : W = {p : Cyl | ∃ α ∈ Ioo A B, p.1 = (α : AddCircle (1 : ℝ)) ∧ 3 / 2 < p.2.1}) :
    Nonempty (↥W ≃ₜ EuclideanHalfSpace 2) := by
  subst hW
  have hsub : Ioo A B ⊆ Ioo A (A + 2 / 3) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  let e : ↥{p : Cyl | ∃ α ∈ Ioo A B, p.1 = (α : AddCircle (1 : ℝ)) ∧ 3 / 2 < p.2.1} ≃ₜ
      ↥(Ioo A B) × ↥(Ioc (3 / 2 : ℝ) 2) :=
    { toFun := fun p =>
        (⟨arcChart A p.1.1, by
            rcases p.2 with ⟨α, hα, hp1, _⟩
            rw [hp1, arcChart_coe (hsub hα)]; exact hα⟩,
          ⟨p.1.2.1, ⟨by rcases p.2 with ⟨_, _, _, ht⟩; exact ht, p.1.2.2.2⟩⟩)
      invFun := fun ⟨α, t⟩ =>
        ⟨((α.1 : AddCircle (1 : ℝ)), ⟨t.1, ⟨by linarith [t.2.1], t.2.2⟩⟩),
          ⟨α.1, α.2, rfl, t.2.1⟩⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · rcases p.2 with ⟨α, hα, hp1, _⟩
          dsimp only; rw [hp1, arcChart_coe (hsub hα)]
        · apply Subtype.ext; rfl
      right_inv := fun ⟨α, t⟩ => by
        apply Prod.ext
        · apply Subtype.ext; dsimp only; exact arcChart_coe (hsub α.2)
        · apply Subtype.ext; rfl
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · refine Continuous.subtype_mk ?_ _
          refine (continuousOn_iff_continuous_domRestrict.mp (arcChart A).continuousOn_toFun).comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => ?_)
          rcases p.2 with ⟨α, hα, hp1, _⟩
          exact ⟨α, hsub hα, hp1.symm⟩
        · exact (continuous_subtype_val.comp (continuous_snd.comp
            continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_quotient_mk'.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _) }
  exact ⟨e.trans (homeoHalfIoc2 hAB (by norm_num))⟩

private lemma homeo_of_par_R {W : Set Cyl} {A B s0 : ℝ} (hAB : A < B) (hlen : B - A ≤ 2 / 3)
    (harc : ∀ α ∈ Ioo A B, α - s0 ∈ arcI 0)
    (hW : W = {p : Cyl | ∃ α ∈ Ioo A B, p.1 = (α : AddCircle (1 : ℝ)) ∧
      |p.2.1 - gPar (α - s0)| < 1 / 32}) :
    Nonempty (↥W ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  subst hW
  have hsub : Ioo A B ⊆ Ioo A (A + 2 / 3) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hg_cont : Continuous gPar := by
    unfold gPar; exact continuous_const.add (continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2))
  let e : ↥{p : Cyl | ∃ α ∈ Ioo A B, p.1 = (α : AddCircle (1 : ℝ)) ∧
      |p.2.1 - gPar (α - s0)| < 1 / 32} ≃ₜ ↥(Ioo A B) × ↥(Ioo (-1 / 32 : ℝ) (1 / 32)) :=
    { toFun := fun p =>
        (⟨arcChart A p.1.1, by
            rcases p.2 with ⟨α, hα, hp1, _⟩
            rw [hp1, arcChart_coe (hsub hα)]; exact hα⟩,
          ⟨p.1.2.1 - gPar (arcChart A p.1.1 - s0), by
            rcases p.2 with ⟨α, hα, hp1, hlt⟩
            rw [hp1, arcChart_coe (hsub hα)]
            exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2⟩⟩)
      invFun := fun ⟨α, u⟩ =>
        ⟨((α.1 : AddCircle (1 : ℝ)), ⟨gPar (α.1 - s0) + u.1, by
            have hb := gPar_bounds (harc α.1 α.2)
            exact ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩),
          by
            refine ⟨α.1, α.2, rfl, ?_⟩
            have : gPar (α.1 - s0) + u.1 - gPar (α.1 - s0) = u.1 := by ring
            rw [this]; exact abs_lt.mpr ⟨by linarith [u.2.1], u.2.2⟩⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · rcases p.2 with ⟨α, hα, hp1, _⟩
          dsimp only; rw [hp1, arcChart_coe (hsub hα)]
        · apply Subtype.ext; dsimp only; ring
      right_inv := fun ⟨α, u⟩ => by
        have hα : arcChart A (α.1 : AddCircle (1 : ℝ)) = α.1 := arcChart_coe (hsub α.2)
        apply Prod.ext
        · apply Subtype.ext; exact hα
        · apply Subtype.ext; dsimp only; rw [hα]; ring
      continuous_toFun := by
        have hc_arc : Continuous (fun p : ↥{p : Cyl | ∃ α ∈ Ioo A B,
            p.1 = (α : AddCircle (1 : ℝ)) ∧ |p.2.1 - gPar (α - s0)| < 1 / 32} =>
            arcChart A p.1.1) := by
          refine (continuousOn_iff_continuous_domRestrict.mp (arcChart A).continuousOn_toFun).comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => ?_)
          rcases p.2 with ⟨α, hα, hp1, _⟩
          exact ⟨α, hsub hα, hp1.symm⟩
        refine (hc_arc.subtype_mk _).prodMk ?_
        exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
          (hg_cont.comp (hc_arc.sub continuous_const))).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_quotient_mk'.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
        exact ((hg_cont.comp ((continuous_subtype_val.comp continuous_fst).sub
          continuous_const)).add (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  exact ⟨e.trans (homeoRectEuc2 hAB (by norm_num))⟩

private lemma homeo_of_bBox_L {W : Set Cyl} {A B D : ℝ} (hAB : A < B) (hlen : B - A ≤ 2 / 3)
    (hD : ∀ α ∈ Ioo A B, -1 < α + D)
    (hW : W = {p : Cyl | ∃ α ∈ Ioo A B, p.1 = (α : AddCircle (1 : ℝ)) ∧
      p.2.1 < 1 / 2 ∧ yOfT p.2.1 < α + D}) :
    Nonempty (↥W ≃ₜ EuclideanHalfSpace 2) := by
  subst hW
  have hsub : Ioo A B ⊆ Ioo A (A + 2 / 3) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  let e : ↥{p : Cyl | ∃ α ∈ Ioo A B, p.1 = (α : AddCircle (1 : ℝ)) ∧
      p.2.1 < 1 / 2 ∧ yOfT p.2.1 < α + D} ≃ₜ ↥(Ioo A B) × ↥(Ico (0 : ℝ) 1) :=
    { toFun := fun p =>
        (⟨arcChart A p.1.1, by
            rcases p.2 with ⟨α, hα, hp1, _, _⟩
            rw [hp1, arcChart_coe (hsub hα)]; exact hα⟩,
          ⟨(yOfT p.1.2.1 + 1) / (arcChart A p.1.1 + D + 1), by
            rcases p.2 with ⟨α, hα, hp1, hlt, hy⟩
            rw [hp1, arcChart_coe (hsub hα)]
            have hden : 0 < α + D + 1 := by linarith [hD α hα]
            have hnum : 0 ≤ yOfT p.1.2.1 + 1 := by linarith [yOfT_ge_neg_one p.1.2.2.1 hlt]
            exact ⟨div_nonneg hnum hden.le, (div_lt_one hden).mpr (by linarith)⟩⟩)
      invFun := fun ⟨α, u⟩ =>
        ⟨((α.1 : AddCircle (1 : ℝ)), ⟨tOfY (u.1 * (α.1 + D + 1) - 1),
            tOfY_mem_Icc (by
              have hden : 0 < α.1 + D + 1 := by linarith [hD α.1 α.2]
              nlinarith [u.2.1])⟩),
          by
            have hden : 0 < α.1 + D + 1 := by linarith [hD α.1 α.2]
            refine ⟨α.1, α.2, rfl, tOfY_lt_half _, ?_⟩
            rw [yOfT_tOfY]; nlinarith [u.2.2]⟩
      left_inv := fun p => by
        rcases p.2 with ⟨α, hα, hp1, hlt, _⟩
        have harc : arcChart A p.1.1 = α := by rw [hp1]; exact arcChart_coe (hsub hα)
        have hden : α + D + 1 ≠ 0 := by linarith [hD α hα]
        apply Subtype.ext; apply Prod.ext
        · dsimp only; rw [harc, hp1]
        · apply Subtype.ext; dsimp only; rw [harc]
          have : (yOfT p.1.2.1 + 1) / (α + D + 1) * (α + D + 1) - 1 = yOfT p.1.2.1 := by
            field_simp [hden]; ring
          rw [this, tOfY_yOfT hlt]
      right_inv := fun ⟨α, u⟩ => by
        have harc : arcChart A (α.1 : AddCircle (1 : ℝ)) = α.1 := arcChart_coe (hsub α.2)
        have hden : α.1 + D + 1 ≠ 0 := by linarith [hD α.1 α.2]
        apply Prod.ext
        · apply Subtype.ext; exact harc
        · apply Subtype.ext; dsimp only; rw [harc, yOfT_tOfY]
          field_simp [hden]; ring
      continuous_toFun := by
        have hc_arc : Continuous (fun p : ↥{p : Cyl | ∃ α ∈ Ioo A B,
            p.1 = (α : AddCircle (1 : ℝ)) ∧ p.2.1 < 1 / 2 ∧ yOfT p.2.1 < α + D} =>
            arcChart A p.1.1) := by
          refine (continuousOn_iff_continuous_domRestrict.mp (arcChart A).continuousOn_toFun).comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => ?_)
          rcases p.2 with ⟨α, hα, hp1, _, _⟩
          exact ⟨α, hsub hα, hp1.symm⟩
        have hc_y : Continuous (fun p : ↥{p : Cyl | ∃ α ∈ Ioo A B,
            p.1 = (α : AddCircle (1 : ℝ)) ∧ p.2.1 < 1 / 2 ∧ yOfT p.2.1 < α + D} =>
            yOfT p.1.2.1) := by
          refine (continuousOn_iff_continuous_domRestrict.mp yOfT_continuousOn).comp
            ((continuous_subtype_val.comp (continuous_snd.comp
              continuous_subtype_val)).subtype_mk fun p => ?_)
          rcases p.2 with ⟨_, _, _, hlt, _⟩; exact hlt
        refine (hc_arc.subtype_mk _).prodMk ?_
        refine Continuous.subtype_mk ?_ _
        refine (hc_y.add continuous_const).div ((hc_arc.add continuous_const).add continuous_const)
          fun p => ?_
        rcases p.2 with ⟨α, hα, hp1, _, _⟩
        rw [hp1, arcChart_coe (hsub hα)]
        linarith [hD α hα]
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_quotient_mk'.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
        refine Continuous.subtype_mk ?_ _
        exact tOfY_continuous.comp (((continuous_subtype_val.comp continuous_snd).mul
          (((continuous_subtype_val.comp continuous_fst).add continuous_const).add
            continuous_const)).sub continuous_const) }
  exact ⟨e.trans (homeoHalfIco2 hAB zero_lt_one)⟩

private lemma homeo_of_pBox_L {W : Set Cyl} {A B C D : ℝ} (hAB : A < B) (hlen : B - A ≤ 2 / 3)
    (hCD : C < D) (hC : ∀ α ∈ Ioo A B, -1 ≤ α + C)
    (hW : W = {p : Cyl | ∃ α ∈ Ioo A B, p.1 = (α : AddCircle (1 : ℝ)) ∧
      p.2.1 < 1 / 2 ∧ yOfT p.2.1 - α ∈ Ioo C D}) :
    Nonempty (↥W ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  subst hW
  have hsub : Ioo A B ⊆ Ioo A (A + 2 / 3) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  let e : ↥{p : Cyl | ∃ α ∈ Ioo A B, p.1 = (α : AddCircle (1 : ℝ)) ∧
      p.2.1 < 1 / 2 ∧ yOfT p.2.1 - α ∈ Ioo C D} ≃ₜ ↥(Ioo A B) × ↥(Ioo C D) :=
    { toFun := fun p =>
        (⟨arcChart A p.1.1, by
            rcases p.2 with ⟨α, hα, hp1, _, _⟩
            rw [hp1, arcChart_coe (hsub hα)]; exact hα⟩,
          ⟨yOfT p.1.2.1 - arcChart A p.1.1, by
            rcases p.2 with ⟨α, hα, hp1, _, hw⟩
            rw [hp1, arcChart_coe (hsub hα)]; exact hw⟩)
      invFun := fun ⟨α, w⟩ =>
        ⟨((α.1 : AddCircle (1 : ℝ)), ⟨tOfY (α.1 + w.1),
            tOfY_mem_Icc (by linarith [hC α.1 α.2, w.2.1])⟩),
          by
            refine ⟨α.1, α.2, rfl, tOfY_lt_half _, ?_⟩
            rw [yOfT_tOfY]
            have : α.1 + w.1 - α.1 = w.1 := by ring
            rw [this]; exact w.2⟩
      left_inv := fun p => by
        rcases p.2 with ⟨α, hα, hp1, hlt, _⟩
        have harc : arcChart A p.1.1 = α := by rw [hp1]; exact arcChart_coe (hsub hα)
        apply Subtype.ext; apply Prod.ext
        · dsimp only; rw [harc, hp1]
        · apply Subtype.ext; dsimp only; rw [harc]
          have : α + (yOfT p.1.2.1 - α) = yOfT p.1.2.1 := by ring
          rw [this, tOfY_yOfT hlt]
      right_inv := fun ⟨α, w⟩ => by
        have harc : arcChart A (α.1 : AddCircle (1 : ℝ)) = α.1 := arcChart_coe (hsub α.2)
        apply Prod.ext
        · apply Subtype.ext; exact harc
        · apply Subtype.ext; dsimp only; rw [harc, yOfT_tOfY]; ring
      continuous_toFun := by
        have hc_arc : Continuous (fun p : ↥{p : Cyl | ∃ α ∈ Ioo A B,
            p.1 = (α : AddCircle (1 : ℝ)) ∧ p.2.1 < 1 / 2 ∧ yOfT p.2.1 - α ∈ Ioo C D} =>
            arcChart A p.1.1) := by
          refine (continuousOn_iff_continuous_domRestrict.mp (arcChart A).continuousOn_toFun).comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => ?_)
          rcases p.2 with ⟨α, hα, hp1, _, _⟩
          exact ⟨α, hsub hα, hp1.symm⟩
        have hc_y : Continuous (fun p : ↥{p : Cyl | ∃ α ∈ Ioo A B,
            p.1 = (α : AddCircle (1 : ℝ)) ∧ p.2.1 < 1 / 2 ∧ yOfT p.2.1 - α ∈ Ioo C D} =>
            yOfT p.1.2.1) := by
          refine (continuousOn_iff_continuous_domRestrict.mp yOfT_continuousOn).comp
            ((continuous_subtype_val.comp (continuous_snd.comp
              continuous_subtype_val)).subtype_mk fun p => ?_)
          rcases p.2 with ⟨_, _, _, hlt, _⟩; exact hlt
        exact (hc_arc.subtype_mk _).prodMk ((hc_y.sub hc_arc).subtype_mk _)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_quotient_mk'.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
        refine Continuous.subtype_mk ?_ _
        exact tOfY_continuous.comp ((continuous_subtype_val.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd)) }
  exact ⟨e.trans (homeoRectEuc2 hAB hCD)⟩

/-! #### Disjointness helpers and full `isGoodCover_U_cyl` -/

private lemma spiralU_disjoint_spiralU' : Disjoint spiralU spiralU' := by
  rw [Set.disjoint_left]
  rintro p ⟨s₁, u₁, _, hu₁, hp1, hp2⟩ ⟨q, ⟨s₂, u₂, _, hu₂, hq1, hq2⟩, rfl⟩
  have heq1 : (s₁ : AddCircle (1 : ℝ)) = ((s₂ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.mk_add, ← hq1]
    exact hp1.symm
  have heq2 : s₁ + u₁ / 6 = s₂ + u₂ / 6 := by
    have h : tOfY (s₁ + u₁ / 6) = tOfY (s₂ + u₂ / 6) := hp2.symm.trans hq2
    have := congrArg yOfT h; rwa [yOfT_tOfY, yOfT_tOfY] at this
  obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff s₁ (s₂ + 1 / 2)).mp heq1
  have hdiff : (k : ℝ) - 1 / 2 = (u₁ - u₂) / 6 := by linarith
  have hlt : |(k : ℝ) - 1 / 2| < 1 / 3 := by
    rw [hdiff]; exact abs_lt.mpr ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
  have h1 : (1 / 6 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 5 / 6 := by
    have := abs_lt.mp hlt; constructor <;> linarith
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  omega

private lemma horseshoeU_disjoint_horseshoeU' : Disjoint horseshoeU horseshoeU' := by
  rw [Set.disjoint_left]
  rintro p ⟨θ₁, hθ₁, hp1, _⟩ ⟨q, ⟨θ₂, hθ₂, hq1, _⟩, rfl⟩
  have heq : (θ₁ : AddCircle (1 : ℝ)) = ((θ₂ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.mk_add, ← hq1]
    exact hp1.symm
  obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff θ₁ (θ₂ + 1 / 2)).mp heq
  dsimp [arcI] at hθ₁ hθ₂
  have h1 : (1 / 6 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 5 / 6 := by
    constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  omega

private lemma bSet_y_lt {j : Fin 2} {p : Cyl} (hp : p ∈ bSet j) : yOfT p.2.1 < 31 / 12 := by
  rcases hp with ⟨θ, hθ, _, _, hw⟩
  fin_cases j <;> dsimp [arcI] at hθ <;> linarith [hθ.2]

private lemma spiralU_y_gt {p : Cyl} (hp : p ∈ spiralU) : 23 / 6 < yOfT p.2.1 := by
  rcases hp with ⟨s, u, hs, hu, _, ht⟩
  rw [ht, yOfT_tOfY]; linarith [hu.1]

private lemma arc_pullback {α₀ : ℝ} {j : Fin 2} {sh : ℝ}
    (hmem : ∃ θ ∈ arcI j, (α₀ : AddCircle (1 : ℝ)) = ((θ + sh : ℝ) : AddCircle (1 : ℝ))) :
    ∃ (a b s0 : ℝ), b - a = 1 / 3 ∧ α₀ ∈ Ioo a b ∧
      (∀ α, α ∈ Ioo a b ↔ α - s0 ∈ arcI j) ∧
      (∀ α : ℝ, (α : AddCircle (1 : ℝ)) = (((α - s0) + sh : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ θ : AddCircle (1 : ℝ), (∃ β ∈ arcI j, θ = ((β + sh : ℝ) : AddCircle (1 : ℝ))) ↔
        ∃ α ∈ Ioo a b, θ = (α : AddCircle (1 : ℝ))) := by
  rcases hmem with ⟨θ₀, hθ₀, heq⟩
  obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff (θ₀ + sh) α₀).mp heq.symm
  set s0 : ℝ := sh + (k : ℝ)
  set a0 : ℝ := if j = 0 then 0 else 1 / 4
  set b0 : ℝ := if j = 0 then 1 / 3 else 7 / 12
  have harc_eq : arcI j = Ioo a0 b0 := by fin_cases j <;> rfl
  refine ⟨a0 + s0, b0 + s0, s0, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases j <;> dsimp [a0, b0] <;> ring
  · rw [harc_eq] at hθ₀
    have hα : α₀ = θ₀ + s0 := by dsimp [s0]; linarith
    rw [hα]; exact ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩
  · intro α; rw [harc_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · intro α
    rw [coe_addCircle_eq_iff]
    refine ⟨-k, ?_⟩
    dsimp [s0]; push_cast; ring
  · intro θ
    constructor
    · rintro ⟨β, hβ, rfl⟩
      refine ⟨β + s0, ?_, ?_⟩
      · rw [harc_eq] at hβ; exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      · rw [coe_addCircle_eq_iff]; refine ⟨k, ?_⟩; dsimp [s0]; ring
    · rintro ⟨α, hα, rfl⟩
      refine ⟨α - s0, ?_, ?_⟩
      · rw [harc_eq]; exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
      · rw [coe_addCircle_eq_iff]; refine ⟨-k, ?_⟩; dsimp [s0]; push_cast; ring

private lemma arcI_inj {j : Fin 2} {x y : ℝ} (hx : x ∈ arcI j) (hy : y ∈ arcI j)
    (heq : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) : x = y := by
  fin_cases j <;> dsimp [arcI] at hx hy <;>
    exact coe_addCircle_inj_of_abs_lt_one heq
      (abs_lt.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)

private lemma shift_addCircle_eq {x y : ℝ}
    (h : ((x + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((y + 1 / 2 : ℝ) : AddCircle (1 : ℝ))) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add] at h
  exact add_right_cancel h

private lemma shift_cancel_half (x : ℝ) :
    ((x + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) =
      (x : AddCircle (1 : ℝ)) := by
  rw [← QuotientAddGroup.mk_add]
  have : (x + 1 / 2 + 1 / 2 : ℝ) = x + 1 := by ring
  rw [this, QuotientAddGroup.mk_add, AddCircle.coe_period (1 : ℝ), add_zero]

private lemma pullback_pSet {α₀ : ℝ} {p₀ : Cyl} (hα₀ : (α₀ : AddCircle (1 : ℝ)) = p₀.1)
    {j : Fin 2} {m : ℕ} (hm : 16 ≤ m) {U : Set Cyl} (hU : U = pSet j m ∨ U = pSet' j m)
    (hp₀ : p₀ ∈ U) :
    ∃ (a b c d : ℝ), b - a = 1 / 3 ∧ d - c = 1 / 8 ∧
      α₀ ∈ Ioo a b ∧ yOfT p₀.2.1 - α₀ ∈ Ioo c d ∧ (∀ α ∈ Ioo a b, -1 ≤ α + c) ∧
      U = {p : Cyl | ∃ α ∈ Ioo a b, p.1 = (α : AddCircle (1 : ℝ)) ∧
        p.2.1 < 1 / 2 ∧ yOfT p.2.1 - α ∈ Ioo c d} := by
  rcases hU with rfl | rfl
  · have hmem : ∃ θ ∈ arcI j, (α₀ : AddCircle (1 : ℝ)) = ((θ + 0 : ℝ) : AddCircle (1 : ℝ)) := by
      rcases hp₀ with ⟨θ, hθ, h1, _, _⟩
      exact ⟨θ, hθ, by rw [add_zero, hα₀, h1]⟩
    obtain ⟨a, b, s0, hlen, hα0, harc, hcoe, hiff⟩ := arc_pullback hmem
    have hcoe0 : ∀ α : ℝ, (α : AddCircle (1 : ℝ)) = ((α - s0 : ℝ) : AddCircle (1 : ℝ)) :=
      fun α => by
      simpa using hcoe α
    refine ⟨a, b, (m : ℝ) / 16 - s0, (m : ℝ) / 16 + 1 / 8 - s0, hlen, by ring, hα0, ?_, ?_, ?_⟩
    · rcases hp₀ with ⟨θ, hθ, h1, _, hw⟩
      have hθeq : α₀ - s0 = θ :=
        arcI_inj ((harc α₀).mp hα0) hθ ((hcoe0 α₀).symm.trans (hα₀.trans h1))
      rw [← hθeq] at hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · intro α hα
      have h3 : α - s0 ∈ arcI j := (harc α).mp hα
      have hpos : 0 < α - s0 := by fin_cases j <;> dsimp [arcI] at h3 <;> linarith [h3.1]
      have hm' : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    · ext p; constructor
      · rintro ⟨θ, hθ, h1, hlt, hw⟩
        obtain ⟨α, hα, hα1⟩ := (hiff p.1).mp ⟨θ, hθ, by simpa using h1⟩
        have hθeq : α - s0 = θ :=
          arcI_inj ((harc α).mp hα) hθ ((hcoe0 α).symm.trans (hα1.symm.trans h1))
        rw [← hθeq] at hw; exact ⟨α, hα, hα1, hlt, by linarith [hw.1], by linarith [hw.2]⟩
      · rintro ⟨α, hα, h1, hlt, hw⟩
        exact ⟨α - s0, (harc α).mp hα, h1.trans (hcoe0 α), hlt,
          ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
  · have hmem : ∃ θ ∈ arcI j, (α₀ : AddCircle (1 : ℝ)) = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rcases hp₀ with ⟨q, ⟨θ, hθ, h1, _, _⟩, hq⟩
      have hfst : p₀.1 = q.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := congrArg Prod.fst hq.symm
      exact ⟨θ, hθ, by rw [hα₀, hfst, h1, ← QuotientAddGroup.mk_add]⟩
    obtain ⟨a, b, s0, hlen, hα0, harc, hcoe, hiff⟩ := arc_pullback hmem
    refine ⟨a, b, (m : ℝ) / 16 - s0, (m : ℝ) / 16 + 1 / 8 - s0, hlen, by ring, hα0, ?_, ?_, ?_⟩
    · rcases hp₀ with ⟨q, ⟨θ, hθ, h1, _, hw⟩, hq⟩
      have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hq
      have hp1 : p₀.1 = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        have := congrArg Prod.fst hq.symm; dsimp [shift] at this
        rw [this, h1, ← QuotientAddGroup.mk_add]
      have hθeq : α₀ - s0 = θ :=
        arcI_inj ((harc α₀).mp hα0) hθ (shift_addCircle_eq ((hcoe α₀).symm.trans (hα₀.trans hp1)))
      rw [h2, ← hθeq] at hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · intro α hα
      have h3 : α - s0 ∈ arcI j := (harc α).mp hα
      have hpos : 0 < α - s0 := by fin_cases j <;> dsimp [arcI] at h3 <;> linarith [h3.1]
      have hm' : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    · ext p; constructor
      · rintro ⟨q, ⟨θ, hθ, h1, hlt, hw⟩, rfl⟩
        have hp1 : (shift q).1 = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
          dsimp [shift]; rw [h1, ← QuotientAddGroup.mk_add]
        obtain ⟨α, hα, hα1⟩ := (hiff (shift q).1).mp ⟨θ, hθ, hp1⟩
        have hθeq : α - s0 = θ :=
          arcI_inj ((harc α).mp hα) hθ
            (shift_addCircle_eq ((hcoe α).symm.trans (hα1.symm.trans hp1)))
        rw [← hθeq] at hw
        exact ⟨α, hα, hα1, hlt,
          by dsimp [shift]; linarith [hw.1], by dsimp [shift]; linarith [hw.2]⟩
      · rintro ⟨α, hα, h1, hlt, hw⟩
        refine ⟨shift p, ⟨α - s0, (harc α).mp hα, ?_, hlt,
          ⟨by dsimp [shift]; linarith [hw.1], by dsimp [shift]; linarith [hw.2]⟩⟩, shift_shift p⟩
        dsimp only [shift]; rw [h1, hcoe α, shift_cancel_half]

private lemma pullback_bSet {α₀ : ℝ} {p₀ : Cyl} (hα₀ : (α₀ : AddCircle (1 : ℝ)) = p₀.1)
    {j : Fin 2} {U : Set Cyl} (hU : U = bSet j ∨ U = bSet' j) (hp₀ : p₀ ∈ U) :
    ∃ (a b d : ℝ), b - a = 1 / 3 ∧ α₀ ∈ Ioo a b ∧ yOfT p₀.2.1 < α₀ + d ∧
      (∀ α ∈ Ioo a b, -1 < α + d) ∧
      U = {p : Cyl | ∃ α ∈ Ioo a b, p.1 = (α : AddCircle (1 : ℝ)) ∧
        p.2.1 < 1 / 2 ∧ yOfT p.2.1 < α + d} := by
  rcases hU with rfl | rfl
  · have hmem : ∃ θ ∈ arcI j, (α₀ : AddCircle (1 : ℝ)) = ((θ + 0 : ℝ) : AddCircle (1 : ℝ)) := by
      rcases hp₀ with ⟨θ, hθ, h1, _, _⟩
      exact ⟨θ, hθ, by rw [add_zero, hα₀, h1]⟩
    obtain ⟨a, b, s0, hlen, hα0, harc, hcoe, hiff⟩ := arc_pullback hmem
    have hcoe0 : ∀ α : ℝ, (α : AddCircle (1 : ℝ)) = ((α - s0 : ℝ) : AddCircle (1 : ℝ)) :=
      fun α => by
      simpa using hcoe α
    refine ⟨a, b, 2 - s0, hlen, hα0, ?_, ?_, ?_⟩
    · rcases hp₀ with ⟨θ, hθ, h1, _, hw⟩
      have hθeq : α₀ - s0 = θ :=
        arcI_inj ((harc α₀).mp hα0) hθ ((hcoe0 α₀).symm.trans (hα₀.trans h1))
      linarith
    · intro α hα
      have h3 : α - s0 ∈ arcI j := (harc α).mp hα
      fin_cases j <;> dsimp [arcI] at h3 <;> linarith [h3.1]
    · ext p; constructor
      · rintro ⟨θ, hθ, h1, hlt, hw⟩
        obtain ⟨α, hα, hα1⟩ := (hiff p.1).mp ⟨θ, hθ, by simpa using h1⟩
        have hθeq : α - s0 = θ :=
          arcI_inj ((harc α).mp hα) hθ ((hcoe0 α).symm.trans (hα1.symm.trans h1))
        exact ⟨α, hα, hα1, hlt, by linarith⟩
      · rintro ⟨α, hα, h1, hlt, hy⟩
        exact ⟨α - s0, (harc α).mp hα, h1.trans (hcoe0 α), hlt, by linarith⟩
  · have hmem : ∃ θ ∈ arcI j, (α₀ : AddCircle (1 : ℝ)) = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rcases hp₀ with ⟨q, ⟨θ, hθ, h1, _, _⟩, hq⟩
      have hfst : p₀.1 = q.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := congrArg Prod.fst hq.symm
      exact ⟨θ, hθ, by rw [hα₀, hfst, h1, ← QuotientAddGroup.mk_add]⟩
    obtain ⟨a, b, s0, hlen, hα0, harc, hcoe, hiff⟩ := arc_pullback hmem
    refine ⟨a, b, 2 - s0, hlen, hα0, ?_, ?_, ?_⟩
    · rcases hp₀ with ⟨q, ⟨θ, hθ, h1, _, hw⟩, hq⟩
      have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hq
      have hp1 : p₀.1 = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        have := congrArg Prod.fst hq.symm; dsimp [shift] at this
        rw [this, h1, ← QuotientAddGroup.mk_add]
      have hθeq : α₀ - s0 = θ :=
        arcI_inj ((harc α₀).mp hα0) hθ (shift_addCircle_eq ((hcoe α₀).symm.trans (hα₀.trans hp1)))
      rw [h2] at hw; linarith
    · intro α hα
      have h3 : α - s0 ∈ arcI j := (harc α).mp hα
      fin_cases j <;> dsimp [arcI] at h3 <;> linarith [h3.1]
    · ext p; constructor
      · rintro ⟨q, ⟨θ, hθ, h1, hlt, hw⟩, rfl⟩
        have hp1 : (shift q).1 = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
          dsimp [shift]; rw [h1, ← QuotientAddGroup.mk_add]
        obtain ⟨α, hα, hα1⟩ := (hiff (shift q).1).mp ⟨θ, hθ, hp1⟩
        have hθeq : α - s0 = θ :=
          arcI_inj ((harc α).mp hα) hθ
            (shift_addCircle_eq ((hcoe α).symm.trans (hα1.symm.trans hp1)))
        exact ⟨α, hα, hα1, hlt, by dsimp [shift]; linarith⟩
      · rintro ⟨α, hα, h1, hlt, hy⟩
        refine ⟨shift p, ⟨α - s0, (harc α).mp hα, ?_, hlt,
          by dsimp [shift]; linarith⟩, shift_shift p⟩
        dsimp only [shift]; rw [h1, hcoe α, shift_cancel_half]

private lemma pullback_rSet {α₀ : ℝ} {p₀ : Cyl} (hα₀ : (α₀ : AddCircle (1 : ℝ)) = p₀.1)
    {j : Fin 2} {U : Set Cyl} (hU : U = rSet j ∨ U = rSet' j) (hp₀ : p₀ ∈ U) :
    ∃ (a b : ℝ), b - a = 1 / 3 ∧ α₀ ∈ Ioo a b ∧
      U = {p : Cyl | ∃ α ∈ Ioo a b, p.1 = (α : AddCircle (1 : ℝ)) ∧ 3 / 2 < p.2.1} := by
  rcases hU with rfl | rfl
  · have hmem : ∃ θ ∈ arcI j, (α₀ : AddCircle (1 : ℝ)) = ((θ + 0 : ℝ) : AddCircle (1 : ℝ)) := by
      rcases hp₀ with ⟨θ, hθ, h1, _⟩
      exact ⟨θ, hθ, by rw [add_zero, hα₀, h1]⟩
    obtain ⟨a, b, s0, hlen, hα0, harc, hcoe, hiff⟩ := arc_pullback hmem
    have hcoe0 : ∀ α : ℝ, (α : AddCircle (1 : ℝ)) = ((α - s0 : ℝ) : AddCircle (1 : ℝ)) :=
      fun α => by
      simpa using hcoe α
    refine ⟨a, b, hlen, hα0, ?_⟩
    ext p; constructor
    · rintro ⟨θ, hθ, h1, hgt⟩
      obtain ⟨α, hα, hα1⟩ := (hiff p.1).mp ⟨θ, hθ, by simpa using h1⟩
      exact ⟨α, hα, hα1, hgt⟩
    · rintro ⟨α, hα, h1, hgt⟩
      exact ⟨α - s0, (harc α).mp hα, h1.trans (hcoe0 α), hgt⟩
  · have hmem : ∃ θ ∈ arcI j, (α₀ : AddCircle (1 : ℝ)) = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rcases hp₀ with ⟨q, ⟨θ, hθ, h1, _⟩, hq⟩
      have hfst : p₀.1 = q.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := congrArg Prod.fst hq.symm
      exact ⟨θ, hθ, by rw [hα₀, hfst, h1, ← QuotientAddGroup.mk_add]⟩
    obtain ⟨a, b, s0, hlen, hα0, harc, hcoe, hiff⟩ := arc_pullback hmem
    refine ⟨a, b, hlen, hα0, ?_⟩
    ext p; constructor
    · rintro ⟨q, ⟨θ, hθ, h1, hgt⟩, rfl⟩
      have hp1 : (shift q).1 = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        dsimp [shift]; rw [h1, ← QuotientAddGroup.mk_add]
      obtain ⟨α, hα, hα1⟩ := (hiff (shift q).1).mp ⟨θ, hθ, hp1⟩
      exact ⟨α, hα, hα1, hgt⟩
    · rintro ⟨α, hα, h1, hgt⟩
      refine ⟨shift p, ⟨α - s0, (harc α).mp hα, ?_, hgt⟩, shift_shift p⟩
      dsimp only [shift]; rw [h1, hcoe α, shift_cancel_half]

private lemma pullback_horseshoe {α₀ : ℝ} {p₀ : Cyl} (hα₀ : (α₀ : AddCircle (1 : ℝ)) = p₀.1)
    {U : Set Cyl} (hU : U = horseshoeU ∨ U = horseshoeU') (hp₀ : p₀ ∈ U) :
    ∃ (a b s0 : ℝ), b - a = 1 / 3 ∧ α₀ ∈ Ioo a b ∧
      (∀ α, α ∈ Ioo a b ↔ α - s0 ∈ arcI 0) ∧
      U = {p : Cyl | ∃ α ∈ Ioo a b, p.1 = (α : AddCircle (1 : ℝ)) ∧
        |p.2.1 - gPar (α - s0)| < 1 / 32} := by
  rcases hU with rfl | rfl
  · have hmem : ∃ θ ∈ arcI 0, (α₀ : AddCircle (1 : ℝ)) = ((θ + 0 : ℝ) : AddCircle (1 : ℝ)) := by
      rcases hp₀ with ⟨θ, hθ, h1, _⟩
      exact ⟨θ, hθ, by rw [add_zero, hα₀, h1]⟩
    obtain ⟨a, b, s0, hlen, hα0, harc, hcoe, hiff⟩ := arc_pullback hmem
    have hcoe0 : ∀ α : ℝ, (α : AddCircle (1 : ℝ)) = ((α - s0 : ℝ) : AddCircle (1 : ℝ)) :=
      fun α => by
      simpa using hcoe α
    refine ⟨a, b, s0, hlen, hα0, harc, ?_⟩
    ext p; constructor
    · rintro ⟨θ, hθ, h1, hlt⟩
      obtain ⟨α, hα, hα1⟩ := (hiff p.1).mp ⟨θ, hθ, by simpa using h1⟩
      have hθeq : α - s0 = θ :=
        arcI_inj ((harc α).mp hα) hθ ((hcoe0 α).symm.trans (hα1.symm.trans h1))
      exact ⟨α, hα, hα1, hθeq.symm ▸ hlt⟩
    · rintro ⟨α, hα, h1, hlt⟩
      exact ⟨α - s0, (harc α).mp hα, h1.trans (hcoe0 α), hlt⟩
  · have hmem : ∃ θ ∈ arcI 0, (α₀ : AddCircle (1 : ℝ)) = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rcases hp₀ with ⟨q, ⟨θ, hθ, h1, _⟩, hq⟩
      have hfst : p₀.1 = q.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := congrArg Prod.fst hq.symm
      exact ⟨θ, hθ, by rw [hα₀, hfst, h1, ← QuotientAddGroup.mk_add]⟩
    obtain ⟨a, b, s0, hlen, hα0, harc, hcoe, hiff⟩ := arc_pullback hmem
    refine ⟨a, b, s0, hlen, hα0, harc, ?_⟩
    ext p; constructor
    · rintro ⟨q, ⟨θ, hθ, h1, hlt⟩, rfl⟩
      have hp1 : (shift q).1 = ((θ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        dsimp [shift]; rw [h1, ← QuotientAddGroup.mk_add]
      obtain ⟨α, hα, hα1⟩ := (hiff (shift q).1).mp ⟨θ, hθ, hp1⟩
      have hθeq : α - s0 = θ :=
        arcI_inj ((harc α).mp hα) hθ (shift_addCircle_eq ((hcoe α).symm.trans (hα1.symm.trans hp1)))
      exact ⟨α, hα, hα1, hθeq.symm ▸ hlt⟩
    · rintro ⟨α, hα, h1, hlt⟩
      refine ⟨shift p, ⟨α - s0, (harc α).mp hα, ?_, hlt⟩, shift_shift p⟩
      dsimp only [shift]; rw [h1, hcoe α, shift_cancel_half]

private lemma eq_of_same_addCircle_near {α₀ a₁ b₁ a₂ b₂ α β : ℝ}
    (hl1 : b₁ - a₁ = 1 / 3) (hl2 : b₂ - a₂ = 1 / 3)
    (h01 : α₀ ∈ Ioo a₁ b₁) (h02 : α₀ ∈ Ioo a₂ b₂)
    (hα : α ∈ Ioo a₁ b₁) (hβ : β ∈ Ioo a₂ b₂)
    (heq : (β : AddCircle (1 : ℝ)) = (α : AddCircle (1 : ℝ))) : β = α := by
  have h1 : |α - α₀| < 1 / 3 :=
    abs_lt.mpr ⟨by linarith [hα.1, h01.2], by linarith [hα.2, h01.1]⟩
  have h2 : |β - α₀| < 1 / 3 :=
    abs_lt.mpr ⟨by linarith [hβ.1, h02.2], by linarith [hβ.2, h02.1]⟩
  have h1' := abs_lt.mp h1; have h2' := abs_lt.mp h2
  exact coe_addCircle_inj_of_abs_lt_one heq (abs_lt.mpr ⟨by linarith, by linarith⟩)

private lemma isGoodCover_left_p {F : Finset (Set Cyl)} {p₀ : Cyl} {α₀ : ℝ}
    (hFne : F.Nonempty) (hFsub : (↑F : Set (Set Cyl)) ⊆ U_cyl)
    (hp₀ : ∀ U ∈ F, p₀ ∈ U) (hα₀ : (α₀ : AddCircle (1 : ℝ)) = p₀.1) (hp₀L : p₀.2.1 < 1 / 2)
    {U_p : Set Cyl} (hUpF : U_p ∈ F) {jp : Fin 2} {mp : ℕ} (hmp : 16 ≤ mp)
    (hUp_eq : U_p = pSet jp mp ∨ U_p = pSet' jp mp) :
    Nonempty (↥(⋂ U ∈ F, U) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨ap, bp, cp, dp, hlen_p, hwid_p, hα0_p, hw0_p, hC_p, hUp_box⟩ :=
    pullback_pSet hα₀ hmp hUp_eq (hp₀ U_p hUpF)
  have hEach_box : ∀ U ∈ F, ∃ (aU bU cU dU : ℝ),
      α₀ ∈ Ioo aU bU ∧ yOfT p₀.2.1 - α₀ ∈ Ioo cU dU ∧
      ∀ (α : ℝ) (t : ↥(Icc (0 : ℝ) 2)),
        α ∈ Ioo ap bp → t.1 < 1 / 2 → yOfT t.1 - α ∈ Ioo cp dp →
        (((α : AddCircle (1 : ℝ)), t) ∈ U ↔ α ∈ Ioo aU bU ∧ yOfT t.1 - α ∈ Ioo cU dU) := by
    intro U hUF
    have hp0U := hp₀ U hUF
    rcases hFsub hUF with (h1 | h2) | h3
    · rcases h1 with rfl | rfl | rfl | rfl
      · rcases hp0U with ⟨s₀, u₀, hs₀, hu₀, hp1, hp2⟩
        obtain ⟨k₀, hk₀⟩ := (coe_addCircle_eq_iff α₀ s₀).mp (hα₀.trans hp1)
        have hs0_eq : s₀ = α₀ + (k₀ : ℝ) := by linarith
        have hw0_k0 : yOfT p₀.2.1 - α₀ ∈ Ioo ((k₀ : ℝ) - 1 / 6) ((k₀ : ℝ) + 1 / 6) := by
          rw [hp2, yOfT_tOfY, hs0_eq]; exact ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
        refine ⟨max ap (4 - (k₀ : ℝ)), bp, (k₀ : ℝ) - 1 / 6, (k₀ : ℝ) + 1 / 6,
          ⟨max_lt hα0_p.1 (by linarith), hα0_p.2⟩, hw0_k0, ?_⟩
        intro α t hα hlt hw; constructor
        · rintro ⟨s, u, hs, hu, h1, ht⟩
          obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff α s).mp h1
          have hs_eq : s = α + (k : ℝ) := by linarith
          have hwk : yOfT t.1 - α = (k : ℝ) + u / 6 := by rw [ht, yOfT_tOfY, hs_eq]; ring
          have hk_eq : k = k₀ := by
            have hdiff : |(k : ℝ) - (k₀ : ℝ)| < 1 := by
              have h1' : |(yOfT t.1 - α) - (yOfT p₀.2.1 - α₀)| < 1 / 8 :=
                abs_lt.mpr ⟨by linarith [hw.1, hw0_p.2], by linarith [hw.2, hw0_p.1]⟩
              have h2' : |(yOfT t.1 - α) - (k : ℝ)| < 1 / 6 := by
                have heq : yOfT t.1 - α - (k : ℝ) = u / 6 := by linarith
                rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
                linarith [abs_lt.mpr hu]
              have h3' : |(yOfT p₀.2.1 - α₀) - (k₀ : ℝ)| < 1 / 6 :=
                abs_lt.mpr ⟨by linarith [hw0_k0.1], by linarith [hw0_k0.2]⟩
              have := abs_lt.mp h1'; have := abs_lt.mp h2'; have := abs_lt.mp h3'
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            have h1' : (-1 : ℝ) < ((k - k₀ : ℤ) : ℝ) ∧ ((k - k₀ : ℤ) : ℝ) < 1 := by
              push_cast; exact abs_lt.mp hdiff
            have h2' : (-1 : ℤ) < k - k₀ := by exact_mod_cast h1'.1
            have h3' : k - k₀ < (1 : ℤ) := by exact_mod_cast h1'.2
            omega
          subst hk_eq
          exact ⟨⟨max_lt hα.1 (by linarith), hα.2⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
        · rintro ⟨⟨hα_lo, _⟩, ⟨hw_lo, hw_hi⟩⟩
          refine ⟨α + (k₀ : ℝ), 6 * (yOfT t.1 - α - (k₀ : ℝ)), ?_, ?_, ?_, ?_⟩
          · linarith [le_max_right ap (4 - (k₀ : ℝ))]
          · exact ⟨by linarith, by linarith⟩
          · rw [coe_addCircle_eq_iff]; exact ⟨k₀, by ring⟩
          · have : α + (k₀ : ℝ) + 6 * (yOfT t.1 - α - (k₀ : ℝ)) / 6 = yOfT t.1 := by ring
            rw [this, tOfY_yOfT hlt]
      · rcases hp0U with ⟨q, ⟨s₀, u₀, hs₀, hu₀, hq1, hq2⟩, hqp⟩
        have hp1 : p₀.1 = ((s₀ + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
          have := congrArg Prod.fst hqp.symm; dsimp [shift] at this
          rw [this, hq1, ← QuotientAddGroup.mk_add]
        have hp2 : p₀.2.1 = tOfY (s₀ + u₀ / 6) :=
          (congrArg (fun r : Cyl => r.2.1) hqp.symm).trans hq2
        obtain ⟨k₀, hk₀⟩ := (coe_addCircle_eq_iff α₀ (s₀ + 1 / 2)).mp (hα₀.trans hp1)
        have hs0_eq : s₀ = α₀ + (k₀ : ℝ) - 1 / 2 := by linarith
        have hw0_k0 : yOfT p₀.2.1 - α₀ ∈
            Ioo ((k₀ : ℝ) - 1 / 2 - 1 / 6) ((k₀ : ℝ) - 1 / 2 + 1 / 6) := by
          rw [hp2, yOfT_tOfY, hs0_eq]; exact ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
        refine ⟨max ap (9 / 2 - (k₀ : ℝ)), bp,
          (k₀ : ℝ) - 1 / 2 - 1 / 6, (k₀ : ℝ) - 1 / 2 + 1 / 6,
          ⟨max_lt hα0_p.1 (by linarith), hα0_p.2⟩, hw0_k0, ?_⟩
        intro α t hα hlt hw; constructor
        · rintro ⟨q', ⟨s, u, hs, hu, hq1', hq2'⟩, hqp'⟩
          have h1 : (α : AddCircle (1 : ℝ)) = ((s + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
            have := congrArg Prod.fst hqp'.symm; dsimp [shift] at this
            rw [this, hq1', ← QuotientAddGroup.mk_add]
          have ht : t.1 = tOfY (s + u / 6) :=
            (congrArg (fun r : Cyl => r.2.1) hqp'.symm).trans hq2'
          obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff α (s + 1 / 2)).mp h1
          have hs_eq : s = α + (k : ℝ) - 1 / 2 := by linarith
          have hwk : yOfT t.1 - α = (k : ℝ) - 1 / 2 + u / 6 := by
            rw [ht, yOfT_tOfY, hs_eq]; ring
          have hk_eq : k = k₀ := by
            have hdiff : |(k : ℝ) - (k₀ : ℝ)| < 1 := by
              have h1' : |(yOfT t.1 - α) - (yOfT p₀.2.1 - α₀)| < 1 / 8 :=
                abs_lt.mpr ⟨by linarith [hw.1, hw0_p.2], by linarith [hw.2, hw0_p.1]⟩
              have h2' : |(yOfT t.1 - α) - ((k : ℝ) - 1 / 2)| < 1 / 6 := by
                have heq : yOfT t.1 - α - ((k : ℝ) - 1 / 2) = u / 6 := by linarith
                rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
                linarith [abs_lt.mpr hu]
              have h3' : |(yOfT p₀.2.1 - α₀) - ((k₀ : ℝ) - 1 / 2)| < 1 / 6 :=
                abs_lt.mpr ⟨by linarith [hw0_k0.1], by linarith [hw0_k0.2]⟩
              have := abs_lt.mp h1'; have := abs_lt.mp h2'; have := abs_lt.mp h3'
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            have h1' : (-1 : ℝ) < ((k - k₀ : ℤ) : ℝ) ∧ ((k - k₀ : ℤ) : ℝ) < 1 := by
              push_cast; exact abs_lt.mp hdiff
            have h2' : (-1 : ℤ) < k - k₀ := by exact_mod_cast h1'.1
            have h3' : k - k₀ < (1 : ℤ) := by exact_mod_cast h1'.2
            omega
          subst hk_eq
          exact ⟨⟨max_lt hα.1 (by linarith), hα.2⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
        · rintro ⟨⟨hα_lo, _⟩, ⟨hw_lo, hw_hi⟩⟩
          refine ⟨shift ((α : AddCircle (1 : ℝ)), t),
            ⟨α + (k₀ : ℝ) - 1 / 2, 6 * (yOfT t.1 - α - ((k₀ : ℝ) - 1 / 2)),
              ?_, ?_, ?_, ?_⟩, shift_shift _⟩
          · linarith [le_max_right ap (9 / 2 - (k₀ : ℝ))]
          · exact ⟨by linarith, by linarith⟩
          · dsimp only [shift]; rw [← QuotientAddGroup.mk_add, coe_addCircle_eq_iff]
            exact ⟨k₀ - 1, by push_cast; ring⟩
          · dsimp [shift]
            have : α + (k₀ : ℝ) - 1 / 2 +
                6 * (yOfT t.1 - α - ((k₀ : ℝ) - 1 / 2)) / 6 = yOfT t.1 := by ring
            rw [this, tOfY_yOfT hlt]
      · have hgt : 3 / 2 < p₀.2.1 := horseshoeU_subset_right hp0U
        linarith
      · rcases hp0U with ⟨q, hq, hqp⟩
        have hgt : 3 / 2 < q.2.1 := horseshoeU_subset_right hq
        have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hqp
        linarith
    · rcases h2 with ⟨j, hUeq | hUeq | hUeq | hUeq⟩
      · obtain ⟨a, b, d, hlen, hα0, hy0, _, hbox⟩ :=
          pullback_bSet hα₀ (Or.inl hUeq) hp0U
        refine ⟨a, b, cp, d, hα0, ⟨hw0_p.1, by linarith⟩, fun α t hα hlt hw => ?_⟩
        rw [hbox]; constructor
        · rintro ⟨β, hβ, h1, _, hyβ⟩
          have hβα := eq_of_same_addCircle_near hlen_p hlen hα0_p hα0 hα hβ h1.symm
          subst hβα; exact ⟨hβ, ⟨hw.1, by linarith⟩⟩
        · rintro ⟨hαab, ⟨_, hwd⟩⟩; exact ⟨α, hαab, rfl, hlt, by linarith⟩
      · obtain ⟨a, b, d, hlen, hα0, hy0, _, hbox⟩ :=
          pullback_bSet hα₀ (Or.inr hUeq) hp0U
        refine ⟨a, b, cp, d, hα0, ⟨hw0_p.1, by linarith⟩, fun α t hα hlt hw => ?_⟩
        rw [hbox]; constructor
        · rintro ⟨β, hβ, h1, _, hyβ⟩
          have hβα := eq_of_same_addCircle_near hlen_p hlen hα0_p hα0 hα hβ h1.symm
          subst hβα; exact ⟨hβ, ⟨hw.1, by linarith⟩⟩
        · rintro ⟨hαab, ⟨_, hwd⟩⟩; exact ⟨α, hαab, rfl, hlt, by linarith⟩
      · subst hUeq; rcases hp0U with ⟨_, _, _, hgt⟩; linarith
      · subst hUeq; rcases hp0U with ⟨q, ⟨_, _, _, hgt⟩, hq⟩
        have : 3 / 2 < p₀.2.1 := by rw [← congrArg (fun r : Cyl => r.2.1) hq]; exact hgt
        linarith
    · rcases h3 with ⟨j, m, hm, hUeq⟩
      obtain ⟨a, b, c, d, hlen, _, hα0, hw0, _, hbox⟩ := pullback_pSet hα₀ hm hUeq hp0U
      refine ⟨a, b, c, d, hα0, hw0, fun α t hα hlt _ => ?_⟩
      rw [hbox]; constructor
      · rintro ⟨β, hβ, h1, _, hwβ⟩
        have hβα := eq_of_same_addCircle_near hlen_p hlen hα0_p hα0 hα hβ h1.symm
        subst hβα; exact ⟨hβ, hwβ⟩
      · rintro ⟨hαab, hwm⟩; exact ⟨α, hαab, rfl, hlt, hwm⟩
  classical
  choose aU bU cU dU hα0U hw0U hiffU using hEach_box
  set A : ℝ := max ap (F.attach.sup' (Finset.attach_nonempty_iff.mpr hFne) fun x => aU x.1 x.2)
  set B : ℝ := min bp (F.attach.inf' (Finset.attach_nonempty_iff.mpr hFne) fun x => bU x.1 x.2)
  set C : ℝ := max cp (F.attach.sup' (Finset.attach_nonempty_iff.mpr hFne) fun x => cU x.1 x.2)
  set D : ℝ := min dp (F.attach.inf' (Finset.attach_nonempty_iff.mpr hFne) fun x => dU x.1 x.2)
  have hA_lt : A < α₀ := max_lt hα0_p.1 ((Finset.sup'_lt_iff _).mpr fun x _ => (hα0U x.1 x.2).1)
  have hB_gt : α₀ < B := lt_min hα0_p.2 ((Finset.lt_inf'_iff _).mpr fun x _ => (hα0U x.1 x.2).2)
  have hC_lt : C < yOfT p₀.2.1 - α₀ :=
    max_lt hw0_p.1 ((Finset.sup'_lt_iff _).mpr fun x _ => (hw0U x.1 x.2).1)
  have hD_gt : yOfT p₀.2.1 - α₀ < D :=
    lt_min hw0_p.2 ((Finset.lt_inf'_iff _).mpr fun x _ => (hw0U x.1 x.2).2)
  have hlen : B - A ≤ 2 / 3 := by
    have : ap ≤ A := le_max_left _ _; have : B ≤ bp := min_le_left _ _; linarith
  have hC_ge : ∀ α ∈ Ioo A B, -1 ≤ α + C := fun α hα => by
    have hαp : α ∈ Ioo ap bp := ⟨(le_max_left _ _).trans_lt hα.1, hα.2.trans_le (min_le_left _ _)⟩
    have hcp : cp ≤ C := le_max_left _ _
    linarith [hC_p α hαp]
  refine homeo_of_pBox_L (hA_lt.trans hB_gt) hlen (hC_lt.trans hD_gt) hC_ge ?_
  ext p; simp only [mem_iInter]; constructor
  · intro hpF
    have hpUp := hpF U_p hUpF; rw [hUp_box] at hpUp
    rcases hpUp with ⟨α, hαp, hp1, hlt, hwp⟩
    have hmem_x : ∀ x : {x // x ∈ F}, α ∈ Ioo (aU x.1 x.2) (bU x.1 x.2) ∧
        yOfT p.2.1 - α ∈ Ioo (cU x.1 x.2) (dU x.1 x.2) := fun x =>
      (hiffU x.1 x.2 α p.2 hαp hlt hwp).mp (by simpa [← hp1] using hpF x.1 x.2)
    exact ⟨α, ⟨max_lt hαp.1 ((Finset.sup'_lt_iff _).mpr fun x _ => (hmem_x x).1.1),
      lt_min hαp.2 ((Finset.lt_inf'_iff _).mpr fun x _ => (hmem_x x).1.2)⟩, hp1, hlt,
      ⟨max_lt hwp.1 ((Finset.sup'_lt_iff _).mpr fun x _ => (hmem_x x).2.1),
      lt_min hwp.2 ((Finset.lt_inf'_iff _).mpr fun x _ => (hmem_x x).2.2)⟩⟩
  · rintro ⟨α, hα, hp1, hlt, hw⟩ U hUF
    have hαp : α ∈ Ioo ap bp := ⟨(le_max_left _ _).trans_lt hα.1, hα.2.trans_le (min_le_left _ _)⟩
    have hwp : yOfT p.2.1 - α ∈ Ioo cp dp :=
      ⟨(le_max_left _ _).trans_lt hw.1, hw.2.trans_le (min_le_left _ _)⟩
    have h1a := Finset.le_sup' (f := fun x : {x // x ∈ F} => aU x.1 x.2)
      (Finset.mem_attach F ⟨U, hUF⟩)
    have h2b := Finset.inf'_le (f := fun x : {x // x ∈ F} => bU x.1 x.2)
      (Finset.mem_attach F ⟨U, hUF⟩)
    have h1c := Finset.le_sup' (f := fun x : {x // x ∈ F} => cU x.1 x.2)
      (Finset.mem_attach F ⟨U, hUF⟩)
    have h2d := Finset.inf'_le (f := fun x : {x // x ∈ F} => dU x.1 x.2)
      (Finset.mem_attach F ⟨U, hUF⟩)
    have hp' : ((α : AddCircle (1 : ℝ)), p.2) ∈ U :=
      (hiffU U hUF α p.2 hαp hlt hwp).mpr
        ⟨⟨(h1a.trans (le_max_right _ _)).trans_lt hα.1,
          hα.2.trans_le ((min_le_right _ _).trans h2b)⟩,
         ⟨(h1c.trans (le_max_right _ _)).trans_lt hw.1,
          hw.2.trans_le ((min_le_right _ _).trans h2d)⟩⟩
    simpa [← hp1] using hp'

private lemma isGoodCover_left_b {F : Finset (Set Cyl)} {p₀ : Cyl} {α₀ : ℝ}
    (hFne : F.Nonempty) (hp₀ : ∀ U ∈ F, p₀ ∈ U) (hα₀ : (α₀ : AddCircle (1 : ℝ)) = p₀.1)
    (hAll_b : ∀ U ∈ F, ∃ j : Fin 2, U = bSet j ∨ U = bSet' j) :
    Nonempty (↥(⋂ U ∈ F, U) ≃ₜ EuclideanHalfSpace 2) := by
  have hEach_b : ∀ U ∈ F, ∃ (aU bU dU : ℝ), bU - aU = 1 / 3 ∧
      α₀ ∈ Ioo aU bU ∧ yOfT p₀.2.1 < α₀ + dU ∧ (∀ α ∈ Ioo aU bU, -1 < α + dU) ∧
      U = {p : Cyl | ∃ α ∈ Ioo aU bU, p.1 = (α : AddCircle (1 : ℝ)) ∧
        p.2.1 < 1 / 2 ∧ yOfT p.2.1 < α + dU} := fun U hUF => by
    obtain ⟨j, hUeq⟩ := hAll_b U hUF
    exact pullback_bSet hα₀ hUeq (hp₀ U hUF)
  classical
  choose aU bU dU hlenU hα0U _ hDU hUeq using hEach_b
  obtain ⟨U_b, hUbF⟩ := id hFne
  set A : ℝ := F.attach.sup' (Finset.attach_nonempty_iff.mpr hFne) fun x => aU x.1 x.2
  set B : ℝ := F.attach.inf' (Finset.attach_nonempty_iff.mpr hFne) fun x => bU x.1 x.2
  set D : ℝ := F.attach.inf' (Finset.attach_nonempty_iff.mpr hFne) fun x => dU x.1 x.2
  have hA_lt : A < α₀ := (Finset.sup'_lt_iff _).mpr fun x _ => (hα0U x.1 x.2).1
  have hB_gt : α₀ < B := (Finset.lt_inf'_iff _).mpr fun x _ => (hα0U x.1 x.2).2
  have hlen : B - A ≤ 2 / 3 := by
    have h1 := Finset.le_sup' (f := fun x : {x // x ∈ F} => aU x.1 x.2)
      (Finset.mem_attach F ⟨U_b, hUbF⟩)
    have h2 := Finset.inf'_le (f := fun x : {x // x ∈ F} => bU x.1 x.2)
      (Finset.mem_attach F ⟨U_b, hUbF⟩)
    linarith [hlenU U_b hUbF]
  have hD_gt : ∀ α ∈ Ioo A B, -1 < α + D := by
    intro α hα
    obtain ⟨x, hx, hxD⟩ := Finset.exists_mem_eq_inf'
      (Finset.attach_nonempty_iff.mpr hFne) (fun x : {x // x ∈ F} => dU x.1 x.2)
    dsimp only [D]; rw [hxD]
    have h1 := Finset.le_sup' (f := fun y : {y // y ∈ F} => aU y.1 y.2) hx
    have h2 := Finset.inf'_le (f := fun y : {y // y ∈ F} => bU y.1 y.2) hx
    exact hDU x.1 x.2 α ⟨h1.trans_lt hα.1, hα.2.trans_le h2⟩
  refine homeo_of_bBox_L (hA_lt.trans hB_gt) hlen hD_gt ?_
  ext p; simp only [mem_iInter]; constructor
  · intro hpF
    have hpUb := hpF U_b hUbF; rw [hUeq U_b hUbF] at hpUb
    rcases hpUb with ⟨α, hαb, hp1, hlt, _⟩
    have hα_all : ∀ x : {x // x ∈ F}, α ∈ Ioo (aU x.1 x.2) (bU x.1 x.2) ∧
        yOfT p.2.1 < α + dU x.1 x.2 := fun x => by
      have hpx := hpF x.1 x.2; rw [hUeq x.1 x.2] at hpx
      rcases hpx with ⟨β, hβ, hp1', _, hyβ⟩
      have hβα := eq_of_same_addCircle_near (hlenU U_b hUbF) (hlenU x.1 x.2)
        (hα0U U_b hUbF) (hα0U x.1 x.2) hαb hβ (hp1'.symm.trans hp1)
      subst hβα; exact ⟨hβ, hyβ⟩
    refine ⟨α, ⟨(Finset.sup'_lt_iff _).mpr fun x _ => (hα_all x).1.1,
      (Finset.lt_inf'_iff _).mpr fun x _ => (hα_all x).1.2⟩, hp1, hlt, ?_⟩
    obtain ⟨x, _, hxD⟩ := Finset.exists_mem_eq_inf'
      (Finset.attach_nonempty_iff.mpr hFne) (fun x : {x // x ∈ F} => dU x.1 x.2)
    dsimp only [D]; rw [hxD]; exact (hα_all x).2
  · rintro ⟨α, hα, hp1, hlt, hy⟩ U hUF
    rw [hUeq U hUF]
    have h1 := Finset.le_sup' (f := fun x : {x // x ∈ F} => aU x.1 x.2)
      (Finset.mem_attach F ⟨U, hUF⟩)
    have h2 := Finset.inf'_le (f := fun x : {x // x ∈ F} => bU x.1 x.2)
      (Finset.mem_attach F ⟨U, hUF⟩)
    have h3 := Finset.inf'_le (f := fun x : {x // x ∈ F} => dU x.1 x.2)
      (Finset.mem_attach F ⟨U, hUF⟩)
    exact ⟨α, ⟨h1.trans_lt hα.1, hα.2.trans_le h2⟩, hp1, hlt, by linarith⟩

private lemma rSet_ne_horseshoe (j : Fin 2) :
    rSet j ≠ horseshoeU ∧ rSet j ≠ horseshoeU' ∧ rSet' j ≠ horseshoeU ∧ rSet' j ≠ horseshoeU' := by
  have hex : ∃ p ∈ rSet j, p.2.1 = 2 := by
    fin_cases j
    · exact ⟨(((1 / 6 : ℝ) : AddCircle (1 : ℝ)), ⟨2, ⟨by norm_num, le_rfl⟩⟩),
        ⟨1 / 6, ⟨by norm_num, by norm_num⟩, rfl, by norm_num⟩, rfl⟩
    · exact ⟨(((5 / 12 : ℝ) : AddCircle (1 : ℝ)), ⟨2, ⟨by norm_num, le_rfl⟩⟩),
        ⟨5 / 12, ⟨by norm_num, by norm_num⟩, rfl, by norm_num⟩, rfl⟩
  have hno_H : ∀ p, p ∈ horseshoeU → p.2.1 ≠ 2 := by
    rintro p ⟨θ, hθ, _, hlt⟩ h2
    rw [h2] at hlt; linarith [(gPar_bounds hθ).2, (abs_lt.mp hlt).2]
  have hno_H' : ∀ p, p ∈ horseshoeU' → p.2.1 ≠ 2 := by
    rintro p ⟨q, hq, rfl⟩ h2
    exact hno_H q hq h2
  obtain ⟨p, hp, hp2⟩ := hex
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; exact hno_H p (heq ▸ hp) hp2
  · intro heq; exact hno_H' p (heq ▸ hp) hp2
  · intro heq; exact hno_H (shift p) (heq ▸ ⟨p, hp, rfl⟩) hp2
  · intro heq; exact hno_H' (shift p) (heq ▸ ⟨p, hp, rfl⟩) hp2

private lemma isGoodCover_right {F : Finset (Set Cyl)} {p₀ : Cyl} {α₀ : ℝ}
    (hFne : F.Nonempty) (hp₀ : ∀ U ∈ F, p₀ ∈ U) (hα₀ : (α₀ : AddCircle (1 : ℝ)) = p₀.1)
    (hAll_R : ∀ U ∈ F,
      U = horseshoeU ∨ U = horseshoeU' ∨ ∃ j : Fin 2, U = rSet j ∨ U = rSet' j) :
    Nonempty (↥(⋂ U ∈ F, U) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨
    Nonempty (↥(⋂ U ∈ F, U) ≃ₜ EuclideanHalfSpace 2) := by
  have hEach_R : ∀ U ∈ F, ∃ (aU bU : ℝ), bU - aU = 1 / 3 ∧ α₀ ∈ Ioo aU bU ∧
      ((U = horseshoeU ∨ U = horseshoeU') →
        ∃ s0 : ℝ, (∀ α, α ∈ Ioo aU bU ↔ α - s0 ∈ arcI 0) ∧
          U = {p : Cyl | ∃ α ∈ Ioo aU bU, p.1 = (α : AddCircle (1 : ℝ)) ∧
            |p.2.1 - gPar (α - s0)| < 1 / 32}) ∧
      ((¬(U = horseshoeU ∨ U = horseshoeU')) →
        U = {p : Cyl | ∃ α ∈ Ioo aU bU, p.1 = (α : AddCircle (1 : ℝ)) ∧ 3 / 2 < p.2.1}) := by
    intro U hUF
    rcases hAll_R U hUF with hH | hH | ⟨j, hR⟩
    · obtain ⟨a, b, s0, hlen, hα0, harc, hbox⟩ := pullback_horseshoe hα₀ (Or.inl hH) (hp₀ U hUF)
      exact ⟨a, b, hlen, hα0, fun _ => ⟨s0, harc, hbox⟩, fun hn => absurd (Or.inl hH) hn⟩
    · obtain ⟨a, b, s0, hlen, hα0, harc, hbox⟩ := pullback_horseshoe hα₀ (Or.inr hH) (hp₀ U hUF)
      exact ⟨a, b, hlen, hα0, fun _ => ⟨s0, harc, hbox⟩, fun hn => absurd (Or.inr hH) hn⟩
    · obtain ⟨a, b, hlen, hα0, hbox⟩ := pullback_rSet hα₀ hR (hp₀ U hUF)
      have hne := rSet_ne_horseshoe j
      have hnotH : ¬(U = horseshoeU ∨ U = horseshoeU') := by
        rcases hR with rfl | rfl <;> rintro (h | h)
        · exact hne.1 h
        · exact hne.2.1 h
        · exact hne.2.2.1 h
        · exact hne.2.2.2 h
      exact ⟨a, b, hlen, hα0, fun h => absurd h hnotH, fun _ => hbox⟩
  classical
  choose aU bU hlenU hα0U hHcase hRcase using hEach_R
  obtain ⟨U₀, hU₀F⟩ := id hFne
  set A : ℝ := F.attach.sup' (Finset.attach_nonempty_iff.mpr hFne) fun x => aU x.1 x.2
  set B : ℝ := F.attach.inf' (Finset.attach_nonempty_iff.mpr hFne) fun x => bU x.1 x.2
  have hA_lt : A < α₀ := (Finset.sup'_lt_iff _).mpr fun x _ => (hα0U x.1 x.2).1
  have hB_gt : α₀ < B := (Finset.lt_inf'_iff _).mpr fun x _ => (hα0U x.1 x.2).2
  have hlen : B - A ≤ 2 / 3 := by
    have h1 := Finset.le_sup' (f := fun x : {x // x ∈ F} => aU x.1 x.2)
      (Finset.mem_attach F ⟨U₀, hU₀F⟩)
    have h2 := Finset.inf'_le (f := fun x : {x // x ∈ F} => bU x.1 x.2)
      (Finset.mem_attach F ⟨U₀, hU₀F⟩)
    linarith [hlenU U₀ hU₀F]
  by_cases hhas_H : ∃ U ∈ F, U = horseshoeU ∨ U = horseshoeU'
  · obtain ⟨U_H, hUHF, hUH_eq⟩ := hhas_H
    obtain ⟨s0, hs0_arc, hUH_box⟩ := hHcase U_H hUHF hUH_eq
    have harc_AB : ∀ α ∈ Ioo A B, α - s0 ∈ arcI 0 := fun α hα => by
      have h1 := Finset.le_sup' (f := fun x : {x // x ∈ F} => aU x.1 x.2)
        (Finset.mem_attach F ⟨U_H, hUHF⟩)
      have h2 := Finset.inf'_le (f := fun x : {x // x ∈ F} => bU x.1 x.2)
        (Finset.mem_attach F ⟨U_H, hUHF⟩)
      exact (hs0_arc α).mp ⟨h1.trans_lt hα.1, hα.2.trans_le h2⟩
    refine Or.inl (homeo_of_par_R (hA_lt.trans hB_gt) hlen harc_AB ?_)
    ext p; simp only [mem_iInter]; constructor
    · intro hpF
      have hpH := hpF U_H hUHF; rw [hUH_box] at hpH
      rcases hpH with ⟨α, hαH, hp1, hlt⟩
      have hα_all : ∀ x : {x // x ∈ F}, α ∈ Ioo (aU x.1 x.2) (bU x.1 x.2) := fun x => by
        have hpx := hpF x.1 x.2
        have hβ_ex : ∃ β ∈ Ioo (aU x.1 x.2) (bU x.1 x.2), p.1 = (β : AddCircle (1 : ℝ)) := by
          by_cases hxH : x.1 = horseshoeU ∨ x.1 = horseshoeU'
          · obtain ⟨_, _, hbox⟩ := hHcase x.1 x.2 hxH
            rw [hbox] at hpx; rcases hpx with ⟨β, hβ, hp1', _⟩; exact ⟨β, hβ, hp1'⟩
          · rw [hRcase x.1 x.2 hxH] at hpx; rcases hpx with ⟨β, hβ, hp1', _⟩; exact ⟨β, hβ, hp1'⟩
        rcases hβ_ex with ⟨β, hβ, hp1'⟩
        have hβα := eq_of_same_addCircle_near (hlenU U_H hUHF) (hlenU x.1 x.2)
          (hα0U U_H hUHF) (hα0U x.1 x.2) hαH hβ (hp1'.symm.trans hp1)
        exact hβα ▸ hβ
      exact ⟨α, ⟨(Finset.sup'_lt_iff _).mpr fun x _ => (hα_all x).1,
        (Finset.lt_inf'_iff _).mpr fun x _ => (hα_all x).2⟩, hp1, hlt⟩
    · rintro ⟨α, hα, hp1, hlt⟩ U hUF
      have h1 := Finset.le_sup' (f := fun x : {x // x ∈ F} => aU x.1 x.2)
        (Finset.mem_attach F ⟨U, hUF⟩)
      have h2 := Finset.inf'_le (f := fun x : {x // x ∈ F} => bU x.1 x.2)
        (Finset.mem_attach F ⟨U, hUF⟩)
      have hαU : α ∈ Ioo (aU U hUF) (bU U hUF) := ⟨h1.trans_lt hα.1, hα.2.trans_le h2⟩
      by_cases hU_H : U = horseshoeU ∨ U = horseshoeU'
      · have hU_eq_UH : U = U_H := by
          rcases hUH_eq with rfl | rfl <;> rcases hU_H with rfl | rfl
          · rfl
          · exact absurd (hp₀ horseshoeU' hUF)
              (Set.disjoint_left.mp horseshoeU_disjoint_horseshoeU' (hp₀ horseshoeU hUHF))
          · exact absurd (hp₀ horseshoeU' hUHF)
              (Set.disjoint_left.mp horseshoeU_disjoint_horseshoeU' (hp₀ horseshoeU hUF))
          · rfl
        rw [hU_eq_UH, hUH_box]; exact ⟨α, hU_eq_UH ▸ hαU, hp1, hlt⟩
      · rw [hRcase U hUF hU_H]
        have hgt : 3 / 2 < p.2.1 := by
          have hb := (gPar_bounds (harc_AB α hα)).1; linarith [(abs_lt.mp hlt).1]
        exact ⟨α, hαU, hp1, hgt⟩
  · push Not at hhas_H
    refine Or.inr (homeo_of_box_R (hA_lt.trans hB_gt) hlen ?_)
    ext p; simp only [mem_iInter]; constructor
    · intro hpF
      have hn0 : ¬(U₀ = horseshoeU ∨ U₀ = horseshoeU') := fun h =>
        h.elim (hhas_H U₀ hU₀F).1 (hhas_H U₀ hU₀F).2
      have hp0 := hpF U₀ hU₀F; rw [hRcase U₀ hU₀F hn0] at hp0
      rcases hp0 with ⟨α, hα0', hp1, hgt⟩
      have hα_all : ∀ x : {x // x ∈ F}, α ∈ Ioo (aU x.1 x.2) (bU x.1 x.2) := fun x => by
        have hnx : ¬(x.1 = horseshoeU ∨ x.1 = horseshoeU') := fun h =>
          h.elim (hhas_H x.1 x.2).1 (hhas_H x.1 x.2).2
        have hpx := hpF x.1 x.2; rw [hRcase x.1 x.2 hnx] at hpx
        rcases hpx with ⟨β, hβ, hp1', _⟩
        have hβα := eq_of_same_addCircle_near (hlenU U₀ hU₀F) (hlenU x.1 x.2)
          (hα0U U₀ hU₀F) (hα0U x.1 x.2) hα0' hβ (hp1'.symm.trans hp1)
        exact hβα ▸ hβ
      exact ⟨α, ⟨(Finset.sup'_lt_iff _).mpr fun x _ => (hα_all x).1,
        (Finset.lt_inf'_iff _).mpr fun x _ => (hα_all x).2⟩, hp1, hgt⟩
    · rintro ⟨α, hα, hp1, hgt⟩ U hUF
      have hnx : ¬(U = horseshoeU ∨ U = horseshoeU') := fun h =>
        h.elim (hhas_H U hUF).1 (hhas_H U hUF).2
      rw [hRcase U hUF hnx]
      have h1 := Finset.le_sup' (f := fun x : {x // x ∈ F} => aU x.1 x.2)
        (Finset.mem_attach F ⟨U, hUF⟩)
      have h2 := Finset.inf'_le (f := fun x : {x // x ∈ F} => bU x.1 x.2)
        (Finset.mem_attach F ⟨U, hUF⟩)
      exact ⟨α, ⟨h1.trans_lt hα.1, hα.2.trans_le h2⟩, hp1, hgt⟩

private lemma isGoodCover_U_cyl : IsGoodCover 2 U_cyl := by
  refine ⟨isOpen_U_cyl, ?_⟩
  intro F hFne hFsub hI_ne
  obtain ⟨p₀, hp₀I⟩ := hI_ne
  have hp₀ : ∀ U ∈ F, p₀ ∈ U := by simpa [mem_iInter] using hp₀I
  have hp₀_rng : p₀.2.1 < 1 / 2 ∨ 3 / 2 < p₀.2.1 := by
    obtain ⟨U₀, hU₀F⟩ := hFne
    have hmem : p₀ ∈ ⋃₀ U_cyl := ⟨U₀, hFsub hU₀F, hp₀ U₀ hU₀F⟩
    rw [sUnion_U_cyl, range_collarMap] at hmem; exact hmem
  obtain ⟨α₀, hα₀⟩ := QuotientAddGroup.mk_surjective p₀.1
  rcases hp₀_rng with hp₀L | hp₀R
  · by_cases honly_sp : ∀ U ∈ F, U = spiralU ∨ U = spiralU'
    · obtain ⟨U₀, hU₀F⟩ := hFne
      rcases honly_sp U₀ hU₀F with rfl | rfl
      · have hFeq : F = {spiralU} := by
          ext U; simp only [Finset.mem_singleton]; constructor
          · intro hUF
            rcases honly_sp U hUF with rfl | rfl
            · rfl
            · exact absurd (hp₀ spiralU' hUF)
                (Set.disjoint_left.mp spiralU_disjoint_spiralU' (hp₀ spiralU hU₀F))
          · rintro rfl; exact hU₀F
        rw [hFeq]; have hI : (⋂ U ∈ ({spiralU} : Finset (Set Cyl)), U) = spiralU := by simp
        rw [hI]; exact Or.inl ⟨spiralHomeo.trans (homeoIoiIooEuc2 4 (by norm_num))⟩
      · have hFeq : F = {spiralU'} := by
          ext U; simp only [Finset.mem_singleton]; constructor
          · intro hUF
            rcases honly_sp U hUF with rfl | rfl
            · exact absurd (hp₀ spiralU' hU₀F)
                (Set.disjoint_left.mp spiralU_disjoint_spiralU' (hp₀ spiralU hUF))
            · rfl
          · rintro rfl; exact hU₀F
        rw [hFeq]; have hI : (⋂ U ∈ ({spiralU'} : Finset (Set Cyl)), U) = spiralU' := by simp
        rw [hI]
        let e_sh : ↥spiralU' ≃ₜ ↥spiralU :=
          { toFun := fun p => ⟨shift p.1, by rcases p.2 with ⟨q, hq, heq⟩; rwa [← heq, shift_shift]⟩
            invFun := fun p => ⟨shift p.1, ⟨p.1, p.2, rfl⟩⟩
            left_inv := fun p => Subtype.ext (shift_shift p.1)
            right_inv := fun p => Subtype.ext (shift_shift p.1)
            continuous_toFun := (shift_continuous.comp continuous_subtype_val).subtype_mk
              (fun p => by
                rcases p.2 with ⟨q, hq, heq⟩; change shift p.1 ∈ spiralU
                rwa [← heq, shift_shift])
            continuous_invFun := (shift_continuous.comp continuous_subtype_val).subtype_mk
              (fun p => ⟨p.1, p.2, rfl⟩) }
        exact Or.inl ⟨(e_sh.trans spiralHomeo).trans (homeoIoiIooEuc2 4 (by norm_num))⟩
    · push Not at honly_sp
      by_cases hhas_p : ∃ U ∈ F, ∃ (j : Fin 2) (m : ℕ), 16 ≤ m ∧ (U = pSet j m ∨ U = pSet' j m)
      · obtain ⟨U_p, hUpF, jp, mp, hmp, hUp_eq⟩ := hhas_p
        exact Or.inl (isGoodCover_left_p hFne hFsub hp₀ hα₀ hp₀L hUpF hmp hUp_eq)
      · push Not at hhas_p
        obtain ⟨U_b, hUbF, hUb_not_sp⟩ := honly_sp
        have hUb_b : ∃ j : Fin 2, U_b = bSet j ∨ U_b = bSet' j := by
          rcases hFsub hUbF with (h1 | h2) | h3
          · rcases h1 with rfl | rfl | rfl | rfl
            · exact absurd rfl hUb_not_sp.1
            · exact absurd rfl hUb_not_sp.2
            · have hgt : 3 / 2 < p₀.2.1 := horseshoeU_subset_right (hp₀ _ hUbF); linarith
            · rcases hp₀ _ hUbF with ⟨q, hq, hqp⟩
              have hgt : 3 / 2 < q.2.1 := horseshoeU_subset_right hq
              have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hqp
              linarith
          · rcases h2 with ⟨j, rfl | rfl | rfl | rfl⟩
            · exact ⟨j, Or.inl rfl⟩
            · exact ⟨j, Or.inr rfl⟩
            · rcases hp₀ _ hUbF with ⟨_, _, _, hgt⟩; linarith
            · rcases hp₀ _ hUbF with ⟨q, ⟨_, _, _, hgt⟩, hqp⟩
              have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hqp
              linarith
          · rcases h3 with ⟨j, m, hm, h⟩
            exact (h.elim (hhas_p U_b hUbF j m hm).1 (hhas_p U_b hUbF j m hm).2).elim
        have hy0_lt : yOfT p₀.2.1 < 31 / 12 := by
          rcases hUb_b with ⟨j, rfl | rfl⟩
          · exact bSet_y_lt (hp₀ _ hUbF)
          · rcases hp₀ _ hUbF with ⟨q, hq, hqp⟩
            have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hqp
            rw [← h2]; exact bSet_y_lt hq
        have hAll_b : ∀ U ∈ F, ∃ j : Fin 2, U = bSet j ∨ U = bSet' j := by
          intro U hUF
          rcases hFsub hUF with (h1 | h2) | h3
          · rcases h1 with rfl | rfl | rfl | rfl
            · linarith [spiralU_y_gt (hp₀ _ hUF)]
            · rcases hp₀ _ hUF with ⟨q, hq, hqp⟩
              have hyq := spiralU_y_gt hq
              have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hqp
              rw [h2] at hyq; linarith
            · have hgt : 3 / 2 < p₀.2.1 := horseshoeU_subset_right (hp₀ _ hUF); linarith
            · rcases hp₀ _ hUF with ⟨q, hq, hqp⟩
              have hgt : 3 / 2 < q.2.1 := horseshoeU_subset_right hq
              have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hqp
              linarith
          · rcases h2 with ⟨j, rfl | rfl | rfl | rfl⟩
            · exact ⟨j, Or.inl rfl⟩
            · exact ⟨j, Or.inr rfl⟩
            · rcases hp₀ _ hUF with ⟨_, _, _, hgt⟩; linarith
            · rcases hp₀ _ hUF with ⟨q, ⟨_, _, _, hgt⟩, hqp⟩
              have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hqp
              linarith
          · rcases h3 with ⟨j, m, hm, h⟩
            exact (h.elim (hhas_p U hUF j m hm).1 (hhas_p U hUF j m hm).2).elim
        exact Or.inr (isGoodCover_left_b hFne hp₀ hα₀ hAll_b)
  · have hAll_R : ∀ U ∈ F,
        U = horseshoeU ∨ U = horseshoeU' ∨ ∃ j : Fin 2, U = rSet j ∨ U = rSet' j := by
      intro U hUF
      rcases hFsub hUF with (h1 | h2) | h3
      · rcases h1 with rfl | rfl | rfl | rfl
        · have hlt : p₀.2.1 < 1 / 2 := spiralU_subset_left (hp₀ _ hUF); linarith
        · rcases hp₀ _ hUF with ⟨q, hq, hqp⟩
          have hlt : q.2.1 < 1 / 2 := spiralU_subset_left hq
          have h2 : q.2.1 = p₀.2.1 := by simpa [shift] using congrArg (fun r : Cyl => r.2.1) hqp
          linarith
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases h2 with ⟨j, rfl | rfl | rfl | rfl⟩
        · rcases hp₀ _ hUF with ⟨_, _, _, hlt, _⟩; linarith
        · rcases hp₀ _ hUF with ⟨q, ⟨_, _, _, hlt, _⟩, hqp⟩
          have : p₀.2.1 < 1 / 2 := by rw [← congrArg (fun r : Cyl => r.2.1) hqp]; exact hlt
          linarith
        · exact Or.inr (Or.inr ⟨j, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨j, Or.inr rfl⟩)
      · rcases h3 with ⟨j, m, _, rfl | rfl⟩
        · rcases hp₀ _ hUF with ⟨_, _, _, hlt, _⟩; linarith
        · rcases hp₀ _ hUF with ⟨q, ⟨_, _, _, hlt, _⟩, hqp⟩
          have : p₀.2.1 < 1 / 2 := by rw [← congrArg (fun r : Cyl => r.2.1) hqp]; exact hlt
          linarith
    exact isGoodCover_right hFne hp₀ hα₀ hAll_R

/-! ### Section 5: Winding-number homotopy invariance and refutation of all 3 disjuncts -/

private noncomputable def localLift (x : ℝ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  x + (AddCircle.equivIco (1 : ℝ) (-1 / 2) (θ - (x : AddCircle (1 : ℝ)))).1

private lemma localLift_coe (x : ℝ) (θ : AddCircle (1 : ℝ)) :
    (localLift x θ : AddCircle (1 : ℝ)) = θ := by
  unfold localLift
  rw [QuotientAddGroup.mk_add]
  have h : ((AddCircle.equivIco (1 : ℝ) (-1 / 2) (θ - (x : AddCircle (1 : ℝ)))).1 :
      AddCircle (1 : ℝ)) = θ - (x : AddCircle (1 : ℝ)) := by simp
  rw [h, add_sub_cancel]

private lemma norm_coe_eq_abs_of_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ‖(u : AddCircle (1 : ℝ))‖ = |u| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hu)

private lemma localLift_dist {x : ℝ} {θ : AddCircle (1 : ℝ)}
    (_ : dist θ (x : AddCircle (1 : ℝ)) < 1 / 2) :
    |localLift x θ - x| = dist θ (x : AddCircle (1 : ℝ)) := by
  unfold localLift
  set d := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (θ - (x : AddCircle (1 : ℝ)))).1
  have hd := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (θ - (x : AddCircle (1 : ℝ)))).2
  have hd_le : |d| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hcoe : (d : AddCircle (1 : ℝ)) = θ - (x : AddCircle (1 : ℝ)) := by simp [d]
  have hnorm : ‖(d : AddCircle (1 : ℝ))‖ = |d| := norm_coe_eq_abs_of_le_half hd_le
  have : x + d - x = d := by ring
  rw [this, ← hnorm, hcoe, ← dist_eq_norm]

private noncomputable def liftStep (f : ℝ → AddCircle (1 : ℝ)) (N : ℕ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => localLift (liftStep f N x₀ k) (f (((k + 1 : ℕ) : ℝ) / (N : ℝ)))

private lemma liftStep_coe (f : ℝ → AddCircle (1 : ℝ)) (N : ℕ) (x₀ : ℝ)
    (hx₀ : (x₀ : AddCircle (1 : ℝ)) = f 0) :
    ∀ k : ℕ, (liftStep f N x₀ k : AddCircle (1 : ℝ)) = f ((k : ℝ) / (N : ℝ))
  | 0 => by simpa [liftStep] using hx₀
  | k + 1 => localLift_coe _ _

private lemma liftStep_eq_of_lift {f : ℝ → AddCircle (1 : ℝ)} {α : ℝ → ℝ} {N : ℕ}
    (hN : 0 < N)
    (hlift : ∀ t ∈ Icc (0 : ℝ) 1, (α t : AddCircle (1 : ℝ)) = f t)
    (hstep : ∀ k < N, |α (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - α ((k : ℝ) / (N : ℝ))| < 1 / 4) :
    ∀ k ≤ N, liftStep f N (α 0) k = α ((k : ℝ) / (N : ℝ)) := by
  intro k hk
  induction k with
  | zero => simp [liftStep]
  | succ k ih =>
    have hklt : k < N := Nat.lt_of_succ_le hk
    have hprev := ih hklt.le
    simp only [liftStep, hprev]
    have ht1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hk)⟩
    have ht0 : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hklt.le)⟩
    have hdist :
        dist (f (((k + 1 : ℕ) : ℝ) / (N : ℝ))) (α ((k : ℝ) / (N : ℝ)) : AddCircle (1 : ℝ)) <
          1 / 4 := by
      rw [← hlift _ ht1, dist_eq_norm, ← QuotientAddGroup.mk_sub]
      rw [norm_coe_eq_abs_of_le_half ((hstep k hklt).le.trans (by norm_num))]
      exact hstep k hklt
    have hloc := localLift_dist (hdist.trans (by norm_num))
    have hcoe_eq : (localLift (α ((k : ℝ) / (N : ℝ))) (f (((k + 1 : ℕ) : ℝ) / (N : ℝ))) :
        AddCircle (1 : ℝ)) = (α (((k + 1 : ℕ) : ℝ) / (N : ℝ)) : AddCircle (1 : ℝ)) := by
      rw [localLift_coe, hlift _ ht1]
    have habs : |α (((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
        localLift (α ((k : ℝ) / (N : ℝ))) (f (((k + 1 : ℕ) : ℝ) / (N : ℝ)))| < 1 := by
      have h1 := hstep k hklt
      have h2 : |localLift (α ((k : ℝ) / (N : ℝ))) (f (((k + 1 : ℕ) : ℝ) / (N : ℝ))) -
          α ((k : ℝ) / (N : ℝ))| < 1 / 4 := by linarith
      have := abs_lt.mp h1; have := abs_lt.mp h2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact coe_addCircle_inj_of_abs_lt_one hcoe_eq habs

private lemma winding_zero_of_homotopy
    {H : ℝ × ℝ → AddCircle (1 : ℝ)} {α : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hα_cont : ContinuousOn α (Icc 0 1))
    (hH0 : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = H (0, 0))
    (hH1 : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = H (0, 0))
    (hHt1 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (0, 0))
    (hlift : ∀ s ∈ Icc (0 : ℝ) 1, (α s : AddCircle (1 : ℝ)) = H (s, 0)) :
    α 1 = α 0 := by
  have hucH := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont
  have hucα := isCompact_Icc.uniformContinuousOn_of_continuous hα_cont
  rw [Metric.uniformContinuousOn_iff] at hucH hucα
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hucH (1 / 16) (by norm_num)
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := hucα (1 / 16) (by norm_num)
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    rw [this, Nat.cast_zero] at hN_gt
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ]
  have hinvN : (1 : ℝ) / (N : ℝ) < δ := by
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rw [div_lt_iff₀ hN']
    have h2 : 2 / δ < (N : ℝ) := hN_gt
    rw [div_lt_iff₀ hδ] at h2
    linarith
  have hinvN1 : (1 : ℝ) / (N : ℝ) < δ₁ := hinvN.trans_le (min_le_left _ _)
  have hinvN2 : (1 : ℝ) / (N : ℝ) < δ₂ := hinvN.trans_le (min_le_right _ _)
  have hstep_H_s : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ k < N,
      dist (H (((k + 1 : ℕ) : ℝ) / (N : ℝ), t)) (H ((k : ℝ) / (N : ℝ), t)) < 1 / 16 := by
    intro t ht k hk
    have hs0 : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hk.le)⟩
    have hs1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity,
        (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast (Nat.succ_le_of_lt hk))⟩
    refine hδ₁_prop _ ⟨hs1, ht⟩ _ ⟨hs0, ht⟩ ?_
    change max (dist (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ((k : ℝ) / (N : ℝ))) (dist t t) < δ₁
    rw [dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have hsub : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; ring
    rw [hsub, abs_of_pos (by positivity)]
    exact hinvN1
  have hstep_H_t : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ j < N,
      dist (H (s, ((j + 1 : ℕ) : ℝ) / (N : ℝ))) (H (s, (j : ℝ) / (N : ℝ))) < 1 / 16 := by
    intro s hs j hj
    have ht0 : (j : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hj.le)⟩
    have ht1 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity,
        (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast (Nat.succ_le_of_lt hj))⟩
    refine hδ₁_prop _ ⟨hs, ht1⟩ _ ⟨hs, ht0⟩ ?_
    change max (dist s s) (dist (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ))) < δ₁
    rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have hsub : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; ring
    rw [hsub, abs_of_pos (by positivity)]
    exact hinvN1
  -- Define `L j k := liftStep (fun s => H (s, j/N)) N (α 0) k`
  let L : ℕ → ℕ → ℝ := fun j k => liftStep (fun s => H (s, (j : ℝ) / (N : ℝ))) N (α 0) k
  have hL_coe : ∀ j ≤ N, ∀ k,
      (L j k : AddCircle (1 : ℝ)) = H ((k : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ)) := by
    intro j hj k
    have ht : (j : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hj)⟩
    refine liftStep_coe _ N (α 0) ?_ k
    rw [hlift 0 ⟨le_rfl, zero_le_one⟩, hH0 _ ht]
  have hL_step : ∀ j ≤ N, ∀ k < N, |L j (k + 1) - L j k| < 1 / 16 := by
    intro j hj k hk
    have ht : (j : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hj)⟩
    have hdist : dist (H (((k + 1 : ℕ) : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ)))
        (L j k : AddCircle (1 : ℝ)) < 1 / 16 := by
      rw [hL_coe j hj k]; exact hstep_H_s _ ht k hk
    have hloc := localLift_dist (hdist.trans (by norm_num))
    change |localLift (L j k) (H (((k + 1 : ℕ) : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ))) - L j k| < 1 / 16
    linarith
  -- Induction on `k`: adjacent slices `j` and `j+1` stay within `1/16` at every `k ≤ N`
  have hL_adj : ∀ j < N, ∀ k ≤ N, |L (j + 1) k - L j k| < 1 / 16 := by
    intro j hj k hk
    induction k with
    | zero => simp [L, liftStep]
    | succ k ih =>
      have hklt : k < N := Nat.lt_of_succ_le hk
      have hprev := ih hklt.le
      have h1 := hL_step (j + 1) (Nat.succ_le_of_lt hj) k hklt
      have h2 := hL_step j hj.le k hklt
      have htri : |L (j + 1) (k + 1) - L j (k + 1)| ≤ 1 / 2 := by
        have := abs_lt.mp hprev; have := abs_lt.mp h1; have := abs_lt.mp h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← norm_coe_eq_abs_of_le_half htri, QuotientAddGroup.mk_sub,
        hL_coe (j + 1) (Nat.succ_le_of_lt hj) (k + 1), hL_coe j hj.le (k + 1), ← dist_eq_norm]
      have hs : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hk)⟩
      exact hstep_H_t _ hs j hj
  -- Therefore `L (j + 1) N = L j N` for every `j < N`, hence `L 0 N = L N N`
  have hL_const : ∀ j ≤ N, L j N = L 0 N := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hjlt : j < N := Nat.lt_of_succ_le hj
      have hclose : |L (j + 1) N - L j N| < 1 := (hL_adj j hjlt N le_rfl).trans (by norm_num)
      have hcoe_eq : (L j N : AddCircle (1 : ℝ)) = (L (j + 1) N : AddCircle (1 : ℝ)) := by
        have ht0 : (j : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hjlt.le)⟩
        have ht1 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hj)⟩
        have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (by exact_mod_cast hN_pos.ne')
        rw [hL_coe j hjlt.le N, hL_coe (j + 1) hj N, hNN, hH1 _ ht0, hH1 _ ht1]
      exact (coe_addCircle_inj_of_abs_lt_one hcoe_eq hclose).symm.trans (ih hjlt.le)
  -- Identify `L 0 N = α 1` and `L N N = α 0`
  have hL0 : L 0 N = α 1 := by
    have hstepα : ∀ k < N, |α (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - α ((k : ℝ) / (N : ℝ))| < 1 / 4 := by
      intro k hk
      have hs0 : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hk.le)⟩
      have hs1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity,
        (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast (Nat.succ_le_of_lt hk))⟩
      have hd : dist (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ((k : ℝ) / (N : ℝ)) < δ₂ := by
        rw [Real.dist_eq]
        have hsub : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; ring
        rw [hsub, abs_of_pos (by positivity)]
        exact hinvN2
      have := hδ₂_prop _ hs1 _ hs0 hd
      rw [Real.dist_eq] at this
      linarith
    have h := liftStep_eq_of_lift hN_pos
      (fun s hs => by simpa using hlift s hs) hstepα N le_rfl
    have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (by exact_mod_cast hN_pos.ne')
    simpa [L, hNN] using h
  have hLN : L N N = α 0 := by
    have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (by exact_mod_cast hN_pos.ne')
    have hconst : ∀ s ∈ Icc (0 : ℝ) 1, (α 0 : AddCircle (1 : ℝ)) = H (s, (N : ℝ) / (N : ℝ)) := by
      intro s hs
      rw [hNN, hHt1 s hs, ← hlift 0 ⟨le_rfl, zero_le_one⟩]
    have h := liftStep_eq_of_lift (α := fun _ => α 0) hN_pos hconst
      (fun _ _ => by simp) N le_rfl
    simpa [L] using h
  rw [← hL0, ← hL_const N le_rfl, hLN]

private lemma winding_zero_of_good_set {V : Set Cyl}
    (hV : Nonempty (↥V ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨ Nonempty (↥V ≃ₜ EuclideanHalfSpace 2))
    {γ : ℝ → Cyl} {α : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 1))
    (hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V)
    (hγ_loop : γ 1 = γ 0)
    (hα_cont : ContinuousOn α (Icc 0 1))
    (hlift : ∀ s ∈ Icc (0 : ℝ) 1, (α s : AddCircle (1 : ℝ)) = (γ s).1) :
    α 1 = α 0 := by
  -- Clamp `s` to `[0, 1]` to define a global continuous loop `γ_I : ℝ → ↥V`
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hclamp_mem : ∀ s, clamp s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc (0 : ℝ) 1, clamp s = s := fun s hs => by
    dsimp [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let γV : ℝ → ↥V := fun s => ⟨γ (clamp s), hγ_mem _ (hclamp_mem s)⟩
  have hγV_cont : Continuous γV :=
    ((continuousOn_iff_continuous_domRestrict.mp hγ_cont).comp
      (hclamp_cont.subtype_mk hclamp_mem)).subtype_mk _
  rcases hV with hV1 | hV2
  · cases hV1 with | intro e =>
    let H : ℝ × ℝ → AddCircle (1 : ℝ) := fun ⟨s, t⟩ =>
      (e.symm ((1 - t) • e (γV s) + t • e (γV 0))).1.1
    have hH_cont : Continuous H :=
      continuous_fst.comp (continuous_subtype_val.comp (e.symm.continuous.comp
        (((continuous_const.sub continuous_snd).smul
            (e.continuous.comp (hγV_cont.comp continuous_fst))).add
          (continuous_snd.smul continuous_const))))
    refine winding_zero_of_homotopy hH_cont.continuousOn hα_cont ?_ ?_ ?_ ?_
    · intro t _
      dsimp [H]; rw [← add_smul, sub_add_cancel, one_smul, e.symm_apply_apply]
      have : (1 - (0 : ℝ)) • e (γV 0) + (0 : ℝ) • e (γV 0) = e (γV 0) := by simp
      rw [this, e.symm_apply_apply]
    · intro t _
      have h10 : γV 1 = γV 0 := by
        apply Subtype.ext; dsimp [γV]
        rw [hclamp_eq 1 ⟨zero_le_one, le_rfl⟩, hclamp_eq 0 ⟨le_rfl, zero_le_one⟩, hγ_loop]
      dsimp [H]; rw [h10, ← add_smul, sub_add_cancel, one_smul, e.symm_apply_apply]
      have : (1 - (0 : ℝ)) • e (γV 0) + (0 : ℝ) • e (γV 0) = e (γV 0) := by simp
      rw [this, e.symm_apply_apply]
    · intro s _
      dsimp [H]; simp [e.symm_apply_apply]
    · intro s hs
      dsimp [H]
      have : (1 - (0 : ℝ)) • e (γV s) + (0 : ℝ) • e (γV 0) = e (γV s) := by simp
      rw [this, e.symm_apply_apply]
      change (α s : AddCircle (1 : ℝ)) = (γ (clamp s)).1
      rw [hclamp_eq s hs, hlift s hs]
  · cases hV2 with | intro e =>
    let mix : ℝ → ℝ → EuclideanHalfSpace 2 := fun s t =>
      ⟨(1 - clamp t) • (e (γV s)).1 + (clamp t) • (e (γV 0)).1, by
        have hc := hclamp_mem t
        change 0 ≤ (1 - clamp t) * (e (γV s)).1.ofLp 0 + clamp t * (e (γV 0)).1.ofLp 0
        have h1 : 0 ≤ (e (γV s)).1.ofLp 0 := (e (γV s)).2
        have h2 : 0 ≤ (e (γV 0)).1.ofLp 0 := (e (γV 0)).2
        nlinarith [hc.1, hc.2]⟩
    let H : ℝ × ℝ → AddCircle (1 : ℝ) := fun ⟨s, t⟩ => (e.symm (mix s t)).1.1
    have hH_cont : Continuous H := by
      refine continuous_fst.comp (continuous_subtype_val.comp (e.symm.continuous.comp ?_))
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (hclamp_cont.comp continuous_snd)).smul
          (continuous_subtype_val.comp (e.continuous.comp (hγV_cont.comp continuous_fst)))).add
        ((hclamp_cont.comp continuous_snd).smul continuous_const)
    refine winding_zero_of_homotopy hH_cont.continuousOn hα_cont ?_ ?_ ?_ ?_
    · intro t _
      have h1 : mix 0 t = e (γV 0) := by
        apply Subtype.ext; dsimp [mix]; rw [← add_smul, sub_add_cancel, one_smul]
      have h0 : mix 0 0 = e (γV 0) := by
        apply Subtype.ext; dsimp [mix]; rw [hclamp_eq 0 ⟨le_rfl, zero_le_one⟩]; simp
      dsimp [H]; rw [h1, h0]
    · intro t _
      have h10 : γV 1 = γV 0 := by
        apply Subtype.ext; dsimp [γV]
        rw [hclamp_eq 1 ⟨zero_le_one, le_rfl⟩, hclamp_eq 0 ⟨le_rfl, zero_le_one⟩, hγ_loop]
      have h1 : mix 1 t = e (γV 0) := by
        apply Subtype.ext; dsimp [mix]; rw [h10, ← add_smul, sub_add_cancel, one_smul]
      have h0 : mix 0 0 = e (γV 0) := by
        apply Subtype.ext; dsimp [mix]; rw [hclamp_eq 0 ⟨le_rfl, zero_le_one⟩]; simp
      dsimp [H]; rw [h1, h0]
    · intro s _
      have h1 : mix s 1 = e (γV 0) := by
        apply Subtype.ext; dsimp [mix]; rw [hclamp_eq 1 ⟨zero_le_one, le_rfl⟩]; simp
      have h0 : mix 0 0 = e (γV 0) := by
        apply Subtype.ext; dsimp [mix]; rw [hclamp_eq 0 ⟨le_rfl, zero_le_one⟩]; simp
      dsimp [H]; rw [h1, h0]
    · intro s hs
      have h0 : mix s 0 = e (γV s) := by
        apply Subtype.ext; dsimp [mix]; rw [hclamp_eq 0 ⟨le_rfl, zero_le_one⟩]; simp
      dsimp [H]; rw [h0, e.symm_apply_apply]
      change (α s : AddCircle (1 : ℝ)) = (γ (clamp s)).1
      rw [hclamp_eq s hs, hlift s hs]

private lemma not_good_cover_containing_spiralU {𝒱 : Set (Set Cyl)}
    (hgood : IsGoodCover 2 𝒱) (hcov : ⋃₀ 𝒱 = univ) (hsp : spiralU ∈ 𝒱) : False := by
  let p₀ : Cyl := ((0 : AddCircle (1 : ℝ)), ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩)
  have hp₀ : p₀ ∈ ⋃₀ 𝒱 := hcov ▸ mem_univ p₀
  obtain ⟨V, hV𝒱, hp₀V⟩ := hp₀
  have hVopen : IsOpen V := hgood.1 V hV𝒱
  obtain ⟨W₁, W₂, hW₁, hW₂, hp₀1, hp₀2, hprodV⟩ := isOpen_prod_iff.mp hVopen p₀.1 p₀.2 hp₀V
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW₂ p₀.2 hp₀2
  -- Choose `k : ℕ` with `k ≥ 5` so that `tOfY k` and `tOfY (k+1)` lie in `ball p₀.2 δ`
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (-8 * Real.log (min (1 / 2) δ) + 10)
  set k : ℕ := max 5 k₀
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 5 k₀
  have hk_log : -8 * Real.log (min (1 / 2) δ) + 10 < (k : ℝ) :=
    hk₀.trans_le (by exact_mod_cast le_max_right 5 k₀)
  have h_in_W2 : ∀ (r : ℝ) (hr : (k : ℝ) ≤ r),
      (⟨tOfY r, tOfY_mem_Icc (by linarith)⟩ : ↥(Icc (0 : ℝ) 2)) ∈ W₂ := by
    intro r hr
    apply hball
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hlt : tOfY r < 1 / 2 := tOfY_lt_half r
    have hmin_pos : 0 < min (1 / 2) δ := lt_min (by norm_num) hδ
    have hgt : -(r + 1) / 8 < Real.log (min (1 / 2) δ) := by linarith
    have hexp : Real.exp (-(r + 1) / 8) < min (1 / 2) δ := by
      have := Real.exp_strictMono hgt
      rwa [Real.exp_log hmin_pos] at this
    have hdiff : 1 / 2 - tOfY r < δ := by
      unfold tOfY
      have := hexp.trans_le (min_le_right (1 / 2) δ)
      linarith
    change |tOfY r - 1 / 2| < δ
    rw [abs_of_neg (by linarith)]
    linarith
  let a_k : Cyl := ((0 : AddCircle (1 : ℝ)), ⟨tOfY (k : ℝ), tOfY_mem_Icc (by linarith)⟩)
  let a_k1 : Cyl := ((0 : AddCircle (1 : ℝ)), ⟨tOfY ((k : ℝ) + 1), tOfY_mem_Icc (by linarith)⟩)
  have hak_V : a_k ∈ V := hprodV ⟨hp₀1, h_in_W2 (k : ℝ) le_rfl⟩
  have hak1_V : a_k1 ∈ V := hprodV ⟨hp₀1, h_in_W2 ((k : ℝ) + 1) (by linarith)⟩
  have hak_sp : a_k ∈ spiralU := by
    refine ⟨(k : ℝ), 0, by linarith, ⟨by norm_num, by norm_num⟩, ?_, by simp [a_k]⟩
    change ((0 : ℝ) : AddCircle (1 : ℝ)) = ((k : ℝ) : AddCircle (1 : ℝ))
    rw [coe_addCircle_eq_iff]; exact ⟨(k : ℤ), by push_cast; ring⟩
  have hak1_sp : a_k1 ∈ spiralU := by
    refine ⟨(k : ℝ) + 1, 0, by linarith, ⟨by norm_num, by norm_num⟩, ?_, by simp [a_k1]⟩
    change ((0 : ℝ) : AddCircle (1 : ℝ)) = (((k : ℝ) + 1 : ℝ) : AddCircle (1 : ℝ))
    rw [coe_addCircle_eq_iff]; exact ⟨(k : ℤ) + 1, by push_cast; ring⟩
  -- Apply `IsGoodCover 2 𝒱` to `F = {V, spiralU}` to get path-connectedness of `V ∩ spiralU`
  have hVU_good : Nonempty (↥(V ∩ spiralU) ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨
      Nonempty (↥(V ∩ spiralU) ≃ₜ EuclideanHalfSpace 2) := by
    classical
    have hF := hgood.2 ({V, spiralU} : Finset (Set Cyl)) (by simp)
      (by intro U hU; simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hU; rcases hU with rfl | rfl <;> assumption)
      (by refine ⟨a_k, ?_⟩; simp [hak_V, hak_sp])
    have heq : (⋂ U ∈ ({V, spiralU} : Finset (Set Cyl)), U) = V ∩ spiralU := by
      ext x; simp
    rwa [heq] at hF
  have hPC : PathConnectedSpace ↥(V ∩ spiralU) := by
    rcases hVU_good with h1 | h2
    · cases h1 with | intro e => exact e.symm.surjective.pathConnectedSpace e.symm.continuous
    · cases h2 with | intro e => exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  -- Extract a continuous path `γ₁` inside `V ∩ spiralU` from `a_k` to `a_k1`
  obtain ⟨γ₁⟩ := hPC.joined ⟨a_k, hak_V, hak_sp⟩ ⟨a_k1, hak1_V, hak1_sp⟩
  -- Build concatenated loop `γ : ℝ → Cyl` in `V` and continuous lift `α : ℝ → ℝ`
  -- On `[0, 1/2]`: follow `γ₁` (lift = `(spiralHomeo (γ₁ (2*s))).1.1`);
  -- On `[1/2, 1]`: vertical segment back from `a_k1` to `a_k` at `θ = 0` (constant lift = `k + 1`)!
  let sCoord : ↥(V ∩ spiralU) → ℝ := fun p => (spiralHomeo ⟨p.1, p.2.2⟩).1.1
  have hsCoord_cont : Continuous sCoord :=
    continuous_subtype_val.comp (continuous_fst.comp (spiralHomeo.continuous.comp
      (continuous_subtype_val.subtype_mk fun p => p.2.2)))
  have hsCoord_coe : ∀ p : ↥(V ∩ spiralU), (sCoord p : AddCircle (1 : ℝ)) = p.1.1 := by
    intro p
    have h := spiralHomeo.symm_apply_apply ⟨p.1, p.2.2⟩
    have h1 := congrArg (fun q : ↥spiralU => q.1.1) h
    exact h1
  have hsCoord_ak : sCoord ⟨a_k, hak_V, hak_sp⟩ = (k : ℝ) := by
    have h : spiralHomeo.symm (⟨(k : ℝ), show (4 : ℝ) < (k : ℝ) by linarith⟩,
        ⟨0, ⟨by norm_num, by norm_num⟩⟩) = ⟨a_k, hak_sp⟩ := by
      apply Subtype.ext; apply Prod.ext
      · change ((k : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
        rw [coe_addCircle_eq_iff]; exact ⟨-(k : ℤ), by push_cast; ring⟩
      · apply Subtype.ext; change tOfY ((k : ℝ) + 0 / 6) = tOfY (k : ℝ); simp
    have h' := congrArg spiralHomeo h
    rw [spiralHomeo.apply_symm_apply] at h'
    exact (congrArg (fun z : ↥(Ioi (4 : ℝ)) × ↥(Ioo (-1 : ℝ) 1) => z.1.1) h').symm
  have hsCoord_ak1 : sCoord ⟨a_k1, hak1_V, hak1_sp⟩ = (k : ℝ) + 1 := by
    have h : spiralHomeo.symm (⟨(k : ℝ) + 1, show (4 : ℝ) < (k : ℝ) + 1 by linarith⟩,
        ⟨0, ⟨by norm_num, by norm_num⟩⟩) = ⟨a_k1, hak1_sp⟩ := by
      apply Subtype.ext; apply Prod.ext
      · change (((k : ℝ) + 1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
        rw [coe_addCircle_eq_iff]; exact ⟨-((k : ℤ) + 1), by push_cast; ring⟩
      · apply Subtype.ext; change tOfY ((k : ℝ) + 1 + 0 / 6) = tOfY ((k : ℝ) + 1); simp
    have h' := congrArg spiralHomeo h
    rw [spiralHomeo.apply_symm_apply] at h'
    exact (congrArg (fun z : ↥(Ioi (4 : ℝ)) × ↥(Ioo (-1 : ℝ) 1) => z.1.1) h').symm
  let clampI : ℝ → unitInterval := fun s =>
    ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hclampI_cont : Continuous clampI :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let segT' : ℝ → ↥(Icc (0 : ℝ) 2) := fun τ =>
    ⟨tOfY ((k : ℝ) + (1 - (clampI τ).1)),
      tOfY_mem_Icc (by linarith [(clampI τ).2.1, (clampI τ).2.2])⟩
  have hsegT'_cont : Continuous segT' :=
    (tOfY_continuous.comp (continuous_const.add
      (continuous_const.sub (continuous_subtype_val.comp hclampI_cont)))).subtype_mk _
  let γ : ℝ → Cyl := fun s =>
    if s ≤ 1 / 2 then (γ₁ (clampI (2 * s))).1
    else ((0 : AddCircle (1 : ℝ)), segT' (2 * s - 1))
  let α : ℝ → ℝ := fun s =>
    if s ≤ 1 / 2 then sCoord (γ₁ (clampI (2 * s)))
    else (k : ℝ) + 1
  have hγ_half : (γ₁ (clampI (2 * (1 / 2 : ℝ)))).1 =
      ((0 : AddCircle (1 : ℝ)), segT' (2 * (1 / 2 : ℝ) - 1)) := by
    have h1 : clampI (2 * (1 / 2 : ℝ)) = (1 : unitInterval) := by
      apply Subtype.ext; dsimp [clampI]; norm_num
    have h0 : clampI (2 * (1 / 2 : ℝ) - 1) = (0 : unitInterval) := by
      apply Subtype.ext; dsimp [clampI]; norm_num
    rw [h1, γ₁.target]
    apply Prod.ext; · rfl
    apply Subtype.ext; dsimp [segT']; rw [h0]; simp [a_k1]
  have hα_half : sCoord (γ₁ (clampI (2 * (1 / 2 : ℝ)))) = (k : ℝ) + 1 := by
    have h1 : clampI (2 * (1 / 2 : ℝ)) = (1 : unitInterval) := by
      apply Subtype.ext; dsimp [clampI]; norm_num
    rw [h1, γ₁.target, hsCoord_ak1]
  have hγ_cont : Continuous γ := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const
      (fun s hs => by rw [hs]; exact hγ_half)
    · exact continuous_subtype_val.comp
        (γ₁.continuous.comp (hclampI_cont.comp (continuous_const.mul continuous_id)))
    · exact continuous_const.prodMk
        (hsegT'_cont.comp ((continuous_const.mul continuous_id).sub continuous_const))
  have hα_cont : Continuous α := by
    refine Continuous.if_le ?_ continuous_const continuous_id continuous_const
      (fun s hs => by rw [hs]; exact hα_half)
    exact hsCoord_cont.comp
      (γ₁.continuous.comp (hclampI_cont.comp (continuous_const.mul continuous_id)))
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V := by
    intro s _
    dsimp [γ]
    split_ifs
    · exact (γ₁ _).2.1
    · refine hprodV ⟨hp₀1, h_in_W2 ((k : ℝ) + (1 - (clampI (2 * s - 1)).1)) ?_⟩
      linarith [(clampI (2 * s - 1)).2.2]
  have hγ_loop : γ 1 = γ 0 := by
    have h1 : γ 1 = a_k := by
      dsimp [γ]
      rw [if_neg (by norm_num)]
      have hc : clampI (2 * (1 : ℝ) - 1) = (1 : unitInterval) := by
        apply Subtype.ext; dsimp [clampI]; norm_num
      apply Prod.ext; · rfl
      apply Subtype.ext; dsimp [segT']; rw [hc]; simp [a_k]
    have h0 : γ 0 = a_k := by
      dsimp [γ]
      rw [if_pos (by norm_num)]
      have hc : clampI (2 * (0 : ℝ)) = (0 : unitInterval) := by
        apply Subtype.ext; dsimp [clampI]; norm_num
      rw [hc, γ₁.source]
    rw [h1, h0]
  have hlift : ∀ s ∈ Icc (0 : ℝ) 1, (α s : AddCircle (1 : ℝ)) = (γ s).1 := by
    intro s _
    dsimp [α, γ]
    split_ifs
    · exact hsCoord_coe _
    · change (((k : ℝ) + 1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
      rw [coe_addCircle_eq_iff]; exact ⟨-((k : ℤ) + 1), by push_cast; ring⟩
  -- Apply `IsGoodCover 2 𝒱` to `F = {V}` and conclude `α 1 = α 0`
  have hV_good : Nonempty (↥V ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨
      Nonempty (↥V ≃ₜ EuclideanHalfSpace 2) := by
    have hF := hgood.2 ({V} : Finset (Set Cyl)) (by simp)
      (by intro U hU; simp only [Finset.coe_singleton, mem_singleton_iff] at hU; rwa [hU])
      (by refine ⟨p₀, ?_⟩; simp [hp₀V])
    have heq : (⋂ U ∈ ({V} : Finset (Set Cyl)), U) = V := by simp
    rwa [heq] at hF
  have hwind := winding_zero_of_good_set hV_good hγ_cont.continuousOn hγ_mem hγ_loop
    hα_cont.continuousOn hlift
  have hα0 : α 0 = (k : ℝ) := by
    dsimp [α]; rw [if_pos (by norm_num)]
    have hc : clampI (2 * (0 : ℝ)) = (0 : unitInterval) := by
      apply Subtype.ext; dsimp [clampI]; norm_num
    rw [hc, γ₁.source, hsCoord_ak]
  have hα1 : α 1 = (k : ℝ) + 1 := by dsimp [α]; rw [if_neg (by norm_num)]
  linarith

private lemma spiralU_meets_halfCollar : (spiralU ∩ halfCollar collarMap).Nonempty := by
  refine ⟨(((41 / 10 : ℝ) : AddCircle (1 : ℝ)),
    ⟨tOfY (41 / 10), tOfY_mem_Icc (by norm_num)⟩), ?_, ?_⟩
  · exact ⟨41 / 10, 0, by norm_num, ⟨by norm_num, by norm_num⟩, rfl, by simp⟩
  · rw [halfCollar_collarMap]
    left
    exact tOfY_lt_quarter_of_lt (by norm_num)

private lemma horseshoeU_inter_halfCollar_nonempty :
    (horseshoeU ∩ halfCollar collarMap).Nonempty := by
  have hg_lt2 : gPar (1 / 36) ≤ 2 := by unfold gPar; norm_num
  have hg_gt : 7 / 4 < gPar (1 / 36) := by unfold gPar; norm_num
  refine ⟨(((1 / 36 : ℝ) : AddCircle (1 : ℝ)), ⟨gPar (1 / 36), ⟨by linarith, hg_lt2⟩⟩), ?_, ?_⟩
  · exact ⟨1 / 36, ⟨by norm_num, by norm_num⟩, rfl, by simp⟩
  · rw [halfCollar_collarMap]; right; exact hg_gt

private lemma not_connected_horseshoeU_inter_halfCollar :
    ¬ConnectedSpace ↥(horseshoeU ∩ halfCollar collarMap) := by
  intro hconn
  set W : Set Cyl := horseshoeU ∩ halfCollar collarMap
  have hW_sub_arc : ∀ p : ↥W, p.1.1 ∈ (arcChart 0).source := fun p => by
    rcases p.2.1 with ⟨θ, hθ, hp1, _⟩
    exact ((arcI_mem_iff 0 p.1.1).mp ⟨θ, hθ, hp1⟩).1
  have hc_arc : Continuous (fun p : ↥W => arcChart 0 p.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp (arcChart 0).continuousOn_toFun).comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk hW_sub_arc)
  set A₁ : Set ↥W := {p : ↥W | arcChart 0 p.1.1 < 1 / 6}
  set A₂ : Set ↥W := {p : ↥W | 1 / 6 < arcChart 0 p.1.1}
  have hA₁_open : IsOpen A₁ := isOpen_lt hc_arc continuous_const
  have hA₂_open : IsOpen A₂ := isOpen_lt continuous_const hc_arc
  have hA₁_ne : A₁.Nonempty := by
    have hg_lt2 : gPar (1 / 36) ≤ 2 := by unfold gPar; norm_num
    have hg_gt : 7 / 4 < gPar (1 / 36) := by unfold gPar; norm_num
    let p₁ : ↥W := ⟨(((1 / 36 : ℝ) : AddCircle (1 : ℝ)), ⟨gPar (1 / 36), ⟨by linarith, hg_lt2⟩⟩),
      ⟨⟨1 / 36, ⟨by norm_num, by norm_num⟩, rfl, by simp⟩,
        by rw [halfCollar_collarMap]; right; exact hg_gt⟩⟩
    refine ⟨p₁, ?_⟩
    change arcChart 0 ((1 / 36 : ℝ) : AddCircle (1 : ℝ)) < 1 / 6
    rw [arcChart_coe (by constructor <;> norm_num)]
    norm_num
  have hA₂_ne : A₂.Nonempty := by
    have hg_lt2 : gPar (11 / 36) ≤ 2 := by unfold gPar; norm_num
    have hg_gt : 7 / 4 < gPar (11 / 36) := by unfold gPar; norm_num
    let p₂ : ↥W := ⟨(((11 / 36 : ℝ) : AddCircle (1 : ℝ)), ⟨gPar (11 / 36), ⟨by linarith, hg_lt2⟩⟩),
      ⟨⟨11 / 36, ⟨by norm_num, by norm_num⟩, rfl, by simp⟩,
        by rw [halfCollar_collarMap]; right; exact hg_gt⟩⟩
    refine ⟨p₂, ?_⟩
    change 1 / 6 < arcChart 0 ((11 / 36 : ℝ) : AddCircle (1 : ℝ))
    rw [arcChart_coe (by constructor <;> norm_num)]
    norm_num
  have hcov : A₁ ∪ A₂ = univ := by
    ext p
    simp only [mem_union, mem_univ, iff_true]
    rcases lt_trichotomy (arcChart 0 p.1.1) (1 / 6 : ℝ) with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      rcases p.2.1 with ⟨θ, hθ, hp1, hpar⟩
      have hθeq : θ = 1 / 6 := by
        have hsub0 := arcI_subset_target 0 hθ
        have := arcChart_coe (a := 0) ⟨hsub0.1, by linarith [hsub0.2]⟩
        rw [← hp1, heq] at this; exact this.symm
      rw [hθeq] at hpar
      have hg16 : gPar (1 / 6) = 13 / 8 := by unfold gPar; ring
      rw [hg16] at hpar
      have hhc := p.2.2
      rw [halfCollar_collarMap] at hhc
      rcases hhc with hlt | hgt <;> linarith [(abs_lt.mp hpar).1, (abs_lt.mp hpar).2]
    · exact Or.inr hgt
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 => linarith_dummy h1 h2
  have hclopen : IsClopen A₁ := by
    refine ⟨?_, hA₁_open⟩
    have hcompl : A₁ᶜ = A₂ := by
      ext p; constructor
      · intro h; rcases (hcov ▸ mem_univ p : p ∈ A₁ ∪ A₂) with h1 | h2
        · exact absurd h1 h
        · exact h2
      · intro h2 h1; exact Set.disjoint_left.mp hdisj h1 h2
    rw [← isOpen_compl_iff, hcompl]; exact hA₂_open
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact hA₁_ne.ne_empty hemp
  · obtain ⟨p, hp2⟩ := hA₂_ne
    have hp1 : p ∈ A₁ := huniv ▸ mem_univ p
    exact Set.disjoint_left.mp hdisj hp1 hp2
where
  linarith_dummy {a b : ℝ} (h1 : a < b) (h2 : b < a) : False := lt_asymm h1 h2

private instance instConnectedSpaceCyl : ConnectedSpace Cyl := by
  have : ConnectedSpace (AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))).connectedSpace
      continuous_quotient_mk'
  have : ConnectedSpace ↥(Icc (0 : ℝ) 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  exact inferInstance

private lemma main_disproof :
    ¬ (∀ (n : ℕ) [NeZero n]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) (⊤ : ℕ∞) M]
      (G : Type) [Group G] [Fintype G] [MulAction G M] [ContinuousConstSMul G M],
      IsFreeAction G M →
      ∀ (c : (𝓡∂ n).boundary M × Set.Ico (0 : ℝ) 1 → M),
        IsEquivariantCollar n G M c →
        ∀ (𝒰 : Set (Set M)),
          IsEquivariantCover G 𝒰 →
          IsGoodCover n 𝒰 →
          ⋃₀ 𝒰 = Set.range c →
          (∃ 𝒱 : Set (Set M), IsEquivariantCover G 𝒱 ∧ IsGoodCover n 𝒱 ∧
            ⋃₀ 𝒱 = Set.univ ∧ 𝒰 ⊆ 𝒱) ∨
          (∃ 𝒱 : Set (Set M), IsEquivariantCover G 𝒱 ∧ IsGoodCover n 𝒱 ∧
            ⋃₀ 𝒱 = Set.univ ∧
            {W : Set M | ∃ U ∈ 𝒰, W = U ∩ halfCollar c ∧ W.Nonempty} ⊆ 𝒱) ∨
          (∃ 𝒱 : Set (Set M), IsEquivariantCover G 𝒱 ∧ IsGoodCover n 𝒱 ∧
            ⋃₀ 𝒱 = Set.univ ∧
            {U ∈ 𝒰 | (U ∩ halfCollar c).Nonempty} ⊆ 𝒱)) := by
  intro hmain
  have hres := hmain 2 Cyl G2 isFreeAction_G2 collarMap isEquivariantCollar_collarMap
    U_cyl isEquivariantCover_U_cyl isGoodCover_U_cyl sUnion_U_cyl
  rcases hres with ⟨𝒱, _, hgood, hcov, hsub⟩ | ⟨𝒱, _, hgood, _, hsub⟩ | ⟨𝒱, _, hgood, hcov, hsub⟩
  · exact not_good_cover_containing_spiralU hgood hcov
      (hsub (Or.inl (Or.inl (Or.inl rfl))))
  · have hmem : horseshoeU ∩ halfCollar collarMap ∈ 𝒱 :=
      hsub ⟨horseshoeU, Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))), rfl,
        horseshoeU_inter_halfCollar_nonempty⟩
    have hF := hgood.2 ({horseshoeU ∩ halfCollar collarMap} : Finset (Set Cyl)) (by simp)
      (by intro U hU; simp only [Finset.coe_singleton, mem_singleton_iff] at hU; rwa [hU])
      (by simpa using horseshoeU_inter_halfCollar_nonempty)
    have heq : (⋂ U ∈ ({horseshoeU ∩ halfCollar collarMap} : Finset (Set Cyl)), U) =
        horseshoeU ∩ halfCollar collarMap := by simp
    rw [heq] at hF
    have hconn : ConnectedSpace ↥(horseshoeU ∩ halfCollar collarMap) := by
      rcases hF with h1 | h2
      · cases h1 with | intro e => exact e.symm.surjective.connectedSpace e.symm.continuous
      · cases h2 with | intro e => exact e.symm.surjective.connectedSpace e.symm.continuous
    exact not_connected_horseshoeU_inter_halfCollar hconn
  · have hmem : spiralU ∈ 𝒱 :=
      hsub ⟨Or.inl (Or.inl (Or.inl rfl)), spiralU_meets_halfCollar⟩
    exact not_good_cover_containing_spiralU hgood hcov hmem

end OMA.P_mo_417629

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417629.main) :=
  OMA.P_mo_417629.main_disproof
