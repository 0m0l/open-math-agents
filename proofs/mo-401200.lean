import OMAStatements.S_mo_401200

open OMA.S_mo_401200
open Set ContinuousMap Topology
open scoped unitInterval

namespace OMA.P_mo_401200

private abbrev Aff (n : ℕ) := Fin n → ℂ

private def model {n : ℕ} (s : Set (Aff n)) : Set (Aff n × ℂ) :=
  {p | p.1 ∈ s ∨ p.2 = 0 ∨ p.2 = 1}

private def cylinder {X : Type} (x : X) (t : I) : Suspension X :=
  Quot.mk _ (.inl (x, t))

private def pole (X : Type) (b : Bool) : Suspension X :=
  Quot.mk _ (.inr b)

private theorem cylinder_zero {X : Type} (x : X) : cylinder x 0 = pole X false :=
  Quot.sound (SuspensionRel.lower x)

private theorem cylinder_one {X : Type} (x : X) : cylinder x 1 = pole X true :=
  Quot.sound (SuspensionRel.upper x)

private theorem continuous_cylinder {X : Type} [TopologicalSpace X] :
    Continuous (fun p : X × I => cylinder p.1 p.2) :=
  continuous_quot_mk.comp continuous_inl

private noncomputable def clamp : ℝ → I := projIcc 0 1 zero_le_one

private theorem continuous_clamp : Continuous clamp := continuous_projIcc

private theorem clamp_coe (t : I) : clamp (t : ℝ) = t := projIcc_val zero_le_one t

private def complexTime (t : I) : ℂ := (t : ℝ)

private theorem continuous_complexTime : Continuous complexTime :=
  Complex.continuous_ofReal.comp continuous_subtype_val

private noncomputable def height (z : ℂ) : I := clamp z.re

private theorem continuous_height : Continuous height :=
  continuous_clamp.comp Complex.continuous_re

private theorem height_complexTime (t : I) : height (complexTime t) = t := by
  simp [height, complexTime, clamp_coe]

private theorem complexTime_zero : complexTime 0 = 0 := by simp [complexTime]
private theorem complexTime_one : complexTime 1 = 1 := by simp [complexTime]

private theorem height_zero : height 0 = 0 := by
  rw [← complexTime_zero, height_complexTime]

private theorem height_one : height 1 = 1 := by
  rw [← complexTime_one, height_complexTime]

/- The middle third traverses the cylinder. The outer thirds lie in the end fibers. -/
private noncomputable def stretch (t : I) : I := clamp (3 * (t : ℝ) - 1)

private noncomputable def weight (t : I) : ℝ := min 1 (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))))

private theorem continuous_stretch : Continuous stretch :=
  continuous_clamp.comp (by fun_prop)

private theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

private theorem stretch_zero : stretch 0 = 0 := by
  apply projIcc_eq_zero.mpr
  norm_num

private theorem stretch_one : stretch 1 = 1 := by
  apply projIcc_eq_one.mpr
  norm_num

private theorem weight_zero : weight 0 = 0 := by norm_num [weight]
private theorem weight_one : weight 1 = 0 := by norm_num [weight]

private theorem weight_of_middle {t : I} (h₀ : stretch t ≠ 0) (h₁ : stretch t ≠ 1) :
    weight t = 1 := by
  have hl : ¬ (3 * (t : ℝ) - 1 ≤ 0) :=
    fun h => h₀ (projIcc_eq_zero.mpr h)
  have hu : ¬ (1 ≤ 3 * (t : ℝ) - 1) :=
    fun h => h₁ (projIcc_eq_one.mpr h)
  unfold weight
  exact min_eq_left (le_min (by linarith) (by linarith))

private def mix (a : I) (z w : ℂ) : ℂ :=
  (1 - complexTime a) * z + complexTime a * w

private theorem continuous_mix : Continuous (fun p : I × (ℂ × ℂ) => mix p.1 p.2.1 p.2.2) := by
  unfold mix
  have h := continuous_complexTime.comp (continuous_fst : Continuous (Prod.fst : I × (ℂ × ℂ) → I))
  exact ((continuous_const.sub h).mul continuous_snd.fst).add (h.mul continuous_snd.snd)

private theorem mix_zero (z w : ℂ) : mix 0 z w = z := by simp [mix, complexTime_zero]
private theorem mix_one (z w : ℂ) : mix 1 z w = w := by simp [mix, complexTime_one]
private theorem mix_self (a : I) (z : ℂ) : mix a z z = z := by unfold mix; ring

private abbrev Raw (X : Type) := (X × I) ⊕ Bool

private noncomputable def fromRaw {n : ℕ} (s : Set (Aff n)) : Raw s → model s
  | .inl (x, t) => ⟨(fun i => (weight t : ℂ) * x.val i, complexTime (stretch t)), by
      by_cases h₀ : stretch t = 0
      · exact Or.inr (Or.inl (by rw [h₀, complexTime_zero]))
      by_cases h₁ : stretch t = 1
      · exact Or.inr (Or.inr (by rw [h₁, complexTime_one]))
      left
      simpa [weight_of_middle h₀ h₁] using x.property⟩
  | .inr b => ⟨(0, if b then 1 else 0), by cases b <;> simp [model]⟩

private theorem fromRaw_rel {n : ℕ} (s : Set (Aff n)) (a b : Raw s)
    (h : SuspensionRel s a b) : fromRaw s a = fromRaw s b := by
  cases h <;> apply Subtype.ext <;>
    simp [fromRaw, stretch_zero, stretch_one, weight_zero, weight_one,
      complexTime_zero, complexTime_one, Pi.zero_def]

private noncomputable def fromSusp {n : ℕ} (s : Set (Aff n)) : C(Suspension s, model s) where
  toFun := Quot.lift (fromRaw s) (fromRaw_rel s)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sum_dom.mpr
    constructor
    · apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact continuous_pi fun i =>
          (Complex.continuous_ofReal.comp (continuous_weight.comp continuous_snd)).mul
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
      · exact continuous_complexTime.comp (continuous_stretch.comp continuous_snd)
    · exact continuous_of_discreteTopology

private noncomputable def toSuspFun {n : ℕ} {s : Set (Aff n)} (p : model s) : Suspension s := by
  classical
  exact if h : p.val.1 ∈ s then cylinder ⟨p.val.1, h⟩ (height p.val.2)
    else pole s (if p.val.2 = 0 then false else true)

private theorem toSuspFun_of_mem {n : ℕ} {s : Set (Aff n)} (p : model s) (h : p.val.1 ∈ s) :
    toSuspFun p = cylinder ⟨p.val.1, h⟩ (height p.val.2) := by
  classical
  simp [toSuspFun, h]

private theorem toSuspFun_of_zero {n : ℕ} {s : Set (Aff n)} (p : model s) (h : p.val.2 = 0) :
    toSuspFun p = pole s false := by
  classical
  by_cases hx : p.val.1 ∈ s
  · rw [toSuspFun_of_mem p hx, h, height_zero, cylinder_zero]
  · simp [toSuspFun, hx, h]

private theorem toSuspFun_of_one {n : ℕ} {s : Set (Aff n)} (p : model s) (h : p.val.2 = 1) :
    toSuspFun p = pole s true := by
  classical
  by_cases hx : p.val.1 ∈ s
  · rw [toSuspFun_of_mem p hx, h, height_one, cylinder_one]
  · simp [toSuspFun, hx, h]

private noncomputable def toSusp {n : ℕ} (s : Set (Aff n)) (hs : IsClosed s) :
    C(model s, Suspension s) where
  toFun := toSuspFun
  continuous_toFun := by
    let A : Set (model s) := {p | p.val.1 ∈ s}
    let B : Set (model s) := {p | p.val.2 = 0}
    let D : Set (model s) := {p | p.val.2 = 1}
    have hA : IsClosed A := hs.preimage (continuous_fst.comp continuous_subtype_val)
    have hB : IsClosed B := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have hD : IsClosed D := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have gA : ContinuousOn toSuspFun A := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfst : Continuous (fun p : A => (⟨p.val.val.1, p.property⟩ : s)) :=
        Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _
      have hsnd : Continuous (fun p : A => height p.val.val.2) :=
        continuous_height.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      refine (continuous_cylinder.comp (hfst.prodMk hsnd)).congr ?_
      intro p
      exact (toSuspFun_of_mem p.val p.property).symm
    have gB : ContinuousOn toSuspFun B :=
      continuousOn_const.congr fun p hp => toSuspFun_of_zero p hp
    have gD : ContinuousOn toSuspFun D :=
      continuousOn_const.congr fun p hp => toSuspFun_of_one p hp
    have cover : A ∪ (B ∪ D) = univ := by
      apply eq_univ_of_forall
      exact fun p => p.property
    rw [← continuousOn_univ, ← cover]
    exact gA.union_of_isClosed (gB.union_of_isClosed gD hB hD) hA (hB.union hD)

private theorem stretch_at_zero {z : ℂ} (h : z = 0) :
    complexTime (stretch (height z)) = 0 := by
  rw [h, height_zero, stretch_zero, complexTime_zero]

private theorem stretch_at_one {z : ℂ} (h : z = 1) :
    complexTime (stretch (height z)) = 1 := by
  rw [h, height_one, stretch_one, complexTime_one]

private noncomputable def moveHeight {n : ℕ} {s : Set (Aff n)} (a : I) (p : model s) : model s :=
  ⟨(p.val.1, mix a (complexTime (stretch (height p.val.2))) p.val.2), by
    rcases p.property with hx | h₀ | h₁
    · exact Or.inl hx
    · exact Or.inr (Or.inl (by rw [stretch_at_zero h₀, h₀, mix_self]))
    · exact Or.inr (Or.inr (by rw [stretch_at_one h₁, h₁, mix_self]))⟩

private noncomputable def moveScale {n : ℕ} {s : Set (Aff n)} (a : I) (p : model s) : model s :=
  ⟨(fun i => mix a (weight (height p.val.2) : ℂ) 1 * p.val.1 i,
      complexTime (stretch (height p.val.2))), by
    by_cases h₀ : stretch (height p.val.2) = 0
    · exact Or.inr (Or.inl (by rw [h₀, complexTime_zero]))
    by_cases h₁ : stretch (height p.val.2) = 1
    · exact Or.inr (Or.inr (by rw [h₁, complexTime_one]))
    have hx : p.val.1 ∈ s := by
      rcases p.property with hx | hz | hz
      · exact hx
      · exact (h₀ (by rw [hz, height_zero, stretch_zero])).elim
      · exact (h₁ (by rw [hz, height_one, stretch_one])).elim
    left
    simpa [weight_of_middle h₀ h₁, mix_self] using hx⟩

private theorem continuous_moveHeight {n : ℕ} {s : Set (Aff n)} :
    Continuous (fun p : I × model s => moveHeight p.1 p.2) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun p : I × model s => p.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have h' := continuous_complexTime.comp (continuous_stretch.comp (continuous_height.comp h))
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    (continuous_mix.comp (continuous_fst.prodMk (h'.prodMk h)))

private theorem continuous_moveScale {n : ℕ} {s : Set (Aff n)} :
    Continuous (fun p : I × model s => moveScale p.1 p.2) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun p : I × model s => height p.2.val.2) :=
    continuous_height.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hw := Complex.continuous_ofReal.comp (continuous_weight.comp h)
  refine (continuous_pi fun i => ?_).prodMk
    (continuous_complexTime.comp (continuous_stretch.comp h))
  exact (continuous_mix.comp (continuous_fst.prodMk (hw.prodMk continuous_const))).mul
    ((continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))

private theorem from_to {n : ℕ} {s : Set (Aff n)} (hs : IsClosed s) (p : model s) :
    fromSusp s (toSusp s hs p) = moveScale 0 p := by
  change fromSusp s (toSuspFun p) = moveScale 0 p
  by_cases hx : p.val.1 ∈ s
  · rw [toSuspFun_of_mem p hx]
    apply Subtype.ext
    change (_, _) = (_, _)
    simp only [mix_zero]
  · rcases p.property.resolve_left hx with h₀ | h₁
    · rw [toSuspFun_of_zero p h₀]
      apply Subtype.ext
      change (0, (0 : ℂ)) = _
      simp [moveScale, h₀, height_zero, weight_zero, stretch_zero, mix_zero, complexTime_zero,
        Pi.zero_def]
    · rw [toSuspFun_of_one p h₁]
      apply Subtype.ext
      change (0, (1 : ℂ)) = _
      simp [moveScale, h₁, height_one, weight_one, stretch_one, mix_zero, complexTime_one,
        Pi.zero_def]

private theorem to_from_cylinder {n : ℕ} {s : Set (Aff n)} (hs : IsClosed s) (x : s) (t : I) :
    toSusp s hs (fromSusp s (cylinder x t)) = cylinder x (stretch t) := by
  change toSuspFun (fromRaw s (.inl (x, t))) = _
  by_cases h₀ : stretch t = 0
  · rw [h₀, cylinder_zero]
    apply toSuspFun_of_zero
    change complexTime (stretch t) = 0
    rw [h₀, complexTime_zero]
  by_cases h₁ : stretch t = 1
  · rw [h₁, cylinder_one]
    apply toSuspFun_of_one
    change complexTime (stretch t) = 1
    rw [h₁, complexTime_one]
  have h : (fromRaw s (.inl (x, t))).val.1 = x.val := by
    simp [fromRaw, weight_of_middle h₀ h₁]
  rw [toSuspFun_of_mem _ (h ▸ x.property)]
  change cylinder _ (height (complexTime (stretch t))) = _
  rw [height_complexTime]
  congr 1
  exact Subtype.ext h

private theorem to_from_pole {n : ℕ} {s : Set (Aff n)} (hs : IsClosed s) (b : Bool) :
    toSusp s hs (fromSusp s (pole s b)) = pole s b := by
  cases b
  · exact toSuspFun_of_zero (fromRaw s (.inr false)) rfl
  · exact toSuspFun_of_one (fromRaw s (.inr true)) rfl

private noncomputable def slide (a t : I) : I := clamp ((1 - (a : ℝ)) * (stretch t : ℝ) + (a : ℝ) * (t : ℝ))

private theorem continuous_slide : Continuous (fun p : I × I => slide p.1 p.2) := by
  unfold slide
  apply continuous_clamp.comp
  have h := continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : I × I → I))
  have h' := continuous_subtype_val.comp (continuous_stretch.comp (continuous_snd : Continuous (Prod.snd : I × I → I)))
  have h'' := continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : I × I → I))
  exact ((continuous_const.sub h).mul h').add (h.mul h'')

private theorem slide_left (a : I) : slide a 0 = 0 := by
  have h : (1 - (a : ℝ)) * (stretch (0 : I) : ℝ) + (a : ℝ) * ((0 : I) : ℝ) = ((0 : I) : ℝ) := by
    simp [stretch_zero]
  rw [slide, h, clamp_coe]

private theorem slide_right (a : I) : slide a 1 = 1 := by
  have h : (1 - (a : ℝ)) * (stretch (1 : I) : ℝ) + (a : ℝ) * ((1 : I) : ℝ) = ((1 : I) : ℝ) := by
    simp [stretch_one]
  rw [slide, h, clamp_coe]

private theorem slide_start (t : I) : slide 0 t = stretch t := by simp [slide, clamp_coe]
private theorem slide_end (t : I) : slide 1 t = t := by simp [slide, clamp_coe]

private noncomputable def slideRaw {X : Type} (a : I) : Raw X → Suspension X
  | .inl (x, t) => cylinder x (slide a t)
  | .inr b => pole X b

private theorem slideRaw_rel {X : Type} (a : I) (x y : Raw X) (h : SuspensionRel X x y) :
    slideRaw a x = slideRaw a y := by
  cases h <;> simp [slideRaw, slide_left, slide_right, cylinder_zero, cylinder_one]

private noncomputable def slideSusp {X : Type} (a : I) : Suspension X → Suspension X :=
  Quot.lift (slideRaw a) (slideRaw_rel a)

private theorem continuous_slideSusp {X : Type} [TopologicalSpace X] :
    Continuous (fun p : I × Suspension X => slideSusp p.1 p.2) := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  let L : I × (X × I) → Suspension X := fun p => cylinder p.2.1 (slide p.1 p.2.2)
  let R : I × Bool → Suspension X := fun p => pole X p.2
  have hL : Continuous L := continuous_cylinder.comp
    (continuous_snd.fst.prodMk (continuous_slide.comp (continuous_fst.prodMk continuous_snd.snd)))
  have hb : Continuous (pole X) := continuous_of_discreteTopology
  have hR : Continuous R := hb.comp continuous_snd
  convert (hL.sumElim hR).comp (Homeomorph.prodSumDistrib : I × Raw X ≃ₜ
    (I × (X × I)) ⊕ (I × Bool)).continuous using 1
  funext p
  rcases p with ⟨a, p⟩
  cases p <;> rfl

private noncomputable def suspensionEquiv {n : ℕ} {s : Set (Aff n)} (hs : IsClosed s) :
    ContinuousMap.HomotopyEquiv (Suspension s) (model s) where
  toFun := fromSusp s
  invFun := toSusp s hs
  left_inv := by
    refine ⟨{ toFun := fun p => slideSusp p.1 p.2
              continuous_toFun := continuous_slideSusp
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro q
      induction q using Quot.inductionOn with
      | _ u =>
        rcases u with ⟨x, t⟩ | b
        · change cylinder x (slide 0 t) = toSusp s hs (fromSusp s (cylinder x t))
          rw [slide_start, to_from_cylinder]
        · exact (to_from_pole hs b).symm
    · intro q
      induction q using Quot.inductionOn with
      | _ u =>
        rcases u with ⟨x, t⟩ | b
        · change cylinder x (slide 1 t) = cylinder x t
          rw [slide_end]
        · rfl
  right_inv := by
    let mid : C(model s, model s) :=
      ⟨moveHeight 0, continuous_moveHeight.comp (continuous_const.prodMk continuous_id)⟩
    apply Homotopic.trans (g := mid)
    · refine ⟨{ toFun := fun p => moveScale p.1 p.2
                continuous_toFun := continuous_moveScale
                map_zero_left := fun p => (from_to hs p).symm
                map_one_left := ?_ }⟩
      intro p
      apply Subtype.ext
      simp [mid, moveScale, moveHeight, mix_one, mix_zero]
    · refine ⟨{ toFun := fun p => moveHeight p.1 p.2
                continuous_toFun := continuous_moveHeight
                map_zero_left := fun _ => rfl
                map_one_left := ?_ }⟩
      intro p
      apply Subtype.ext
      simp [moveHeight, mix_one]

private theorem closed_zeroLocus {n : ℕ} (F : Set (MvPolynomial (Fin n) ℂ)) :
    IsClosed (zeroLocus F) := by
  have eq : zeroLocus F = ⋂ p : F, {x | MvPolynomial.eval x p.val = 0} := by
    ext x
    simp [zeroLocus]
  rw [eq]
  exact isClosed_iInter fun p => isClosed_eq (MvPolynomial.continuous_eval p.val) continuous_const

private noncomputable def endPoly (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  let z := MvPolynomial.X (Fin.last n)
  z * (z - 1)

private noncomputable def modelEquations {n : ℕ} (F : Set (MvPolynomial (Fin n) ℂ)) :
    Set (MvPolynomial (Fin (n + 1)) ℂ) :=
  (fun p => MvPolynomial.rename Fin.castSucc p * endPoly n) '' F

private def splitLast (n : ℕ) : Aff (n + 1) ≃ₜ Aff n × ℂ where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  continuous_toFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last n))
  continuous_invFun := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (continuous_snd : Continuous (Prod.snd : Aff n × ℂ → ℂ))
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using (continuous_apply j).comp
        (continuous_fst : Continuous (Prod.fst : Aff n × ℂ → Aff n))

private theorem mem_modelEquations {n : ℕ} (F : Set (MvPolynomial (Fin n) ℂ)) (x : Aff (n + 1)) :
    x ∈ zeroLocus (modelEquations F) ↔ splitLast n x ∈ model (zeroLocus F) := by
  change (∀ p ∈ modelEquations F, MvPolynomial.eval x p = 0) ↔
    ((∀ p ∈ F, MvPolynomial.eval (Fin.init x) p = 0) ∨ x (Fin.last n) = 0 ∨ x (Fin.last n) = 1)
  simp only [modelEquations, forall_mem_image, endPoly, map_mul, MvPolynomial.eval_rename,
    map_sub, MvPolynomial.eval_X, map_one, mul_eq_zero, sub_eq_zero]
  classical
  by_cases h₀ : x (Fin.last n) = 0 <;> by_cases h₁ : x (Fin.last n) = 1 <;>
    simp [h₀, h₁, Function.comp_def] <;> rfl

theorem realize (n : ℕ) (F : Set (MvPolynomial (Fin n) ℂ)) :
    ∃ (m : ℕ) (G : Set (MvPolynomial (Fin m) ℂ)),
      Nonempty (ContinuousMap.HomotopyEquiv (Suspension (zeroLocus F)) (zeroLocus G)) :=
  ⟨n + 1, modelEquations F,
    ⟨(suspensionEquiv (closed_zeroLocus F)).trans
      (((splitLast n).subtype (mem_modelEquations F)).symm.toHomotopyEquiv)⟩⟩

end OMA.P_mo_401200

theorem OMA.solution : type_of% @OMA.S_mo_401200.main :=
  OMA.P_mo_401200.realize
