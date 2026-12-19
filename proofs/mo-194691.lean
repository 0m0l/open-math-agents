import OMAStatements.S_mo_194691

open Function Set Topology
open scoped unitInterval

noncomputable section

namespace OMA.P_mo_194691

open OMA.S_mo_194691

universe u

variable {A B D : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

private theorem weak_post (g : C(A, B)) (r : C(B, D)) (s : C(D, B))
    (hrs : (r.comp s).Homotopic (ContinuousMap.id D))
    (hsr : (s.comp r).Homotopic (ContinuousMap.id B)) :
    WeakEquiv (r.comp g) ↔ WeakEquiv g := by
  constructor
  · intro h K _ hK
    obtain ⟨lift, faithful⟩ := h K hK
    constructor
    · intro v
      obtain ⟨w, hw⟩ := lift (r.comp v)
      have h₁ : (s.comp (r.comp (g.comp w))).Homotopic (s.comp (r.comp v)) :=
        (ContinuousMap.Homotopic.refl s).comp hw
      have h₂ : (s.comp (r.comp (g.comp w))).Homotopic (g.comp w) :=
        hsr.comp (ContinuousMap.Homotopic.refl (g.comp w))
      have h₃ : (s.comp (r.comp v)).Homotopic v :=
        hsr.comp (ContinuousMap.Homotopic.refl v)
      exact ⟨w, h₂.symm.trans (h₁.trans h₃)⟩
    · intro v w hvw
      exact faithful v w ((ContinuousMap.Homotopic.refl r).comp hvw)
  · intro h K _ hK
    obtain ⟨lift, faithful⟩ := h K hK
    constructor
    · intro v
      obtain ⟨w, hw⟩ := lift (s.comp v)
      have h₁ : (r.comp (g.comp w)).Homotopic (r.comp (s.comp v)) :=
        (ContinuousMap.Homotopic.refl r).comp hw
      have h₂ : (r.comp (s.comp v)).Homotopic v :=
        hrs.comp (ContinuousMap.Homotopic.refl v)
      exact ⟨w, h₁.trans h₂⟩
    · intro v w hvw
      apply faithful v w
      have h₁ : (s.comp (r.comp (g.comp v))).Homotopic (s.comp (r.comp (g.comp w))) :=
        (ContinuousMap.Homotopic.refl s).comp hvw
      have h₂ : (s.comp (r.comp (g.comp v))).Homotopic (g.comp v) :=
        hsr.comp (ContinuousMap.Homotopic.refl (g.comp v))
      have h₃ : (s.comp (r.comp (g.comp w))).Homotopic (g.comp w) :=
        hsr.comp (ContinuousMap.Homotopic.refl (g.comp w))
      exact h₂.symm.trans (h₁.trans h₃)

private theorem weak_pre_homeo (g : C(B, D)) (e : A ≃ₜ B) :
    WeakEquiv (g.comp (e : C(A, B))) ↔ WeakEquiv g := by
  have right : (e : C(A, B)).comp (e.symm : C(B, A)) = ContinuousMap.id B :=
    Homeomorph.toContinuousMap_comp_symm e
  have left : (e.symm : C(B, A)).comp (e : C(A, B)) = ContinuousMap.id A :=
    Homeomorph.symm_comp_toContinuousMap e
  constructor
  · intro h K _ hK
    obtain ⟨lift, faithful⟩ := h K hK
    constructor
    · intro v
      obtain ⟨w, hw⟩ := lift v
      exact ⟨(e : C(A, B)).comp w, hw⟩
    · intro v w hvw
      have ev : (e : C(A, B)).comp ((e.symm : C(B, A)).comp v) = v := by
        rw [← ContinuousMap.comp_assoc, right, ContinuousMap.id_comp]
      have ew : (e : C(A, B)).comp ((e.symm : C(B, A)).comp w) = w := by
        rw [← ContinuousMap.comp_assoc, right, ContinuousMap.id_comp]
      have h₁ := faithful ((e.symm : C(B, A)).comp v) ((e.symm : C(B, A)).comp w) (by
        change (g.comp ((e : C(A, B)).comp ((e.symm : C(B, A)).comp v))).Homotopic
          (g.comp ((e : C(A, B)).comp ((e.symm : C(B, A)).comp w)))
        rwa [ev, ew])
      simpa only [ev, ew] using (ContinuousMap.Homotopic.refl (e : C(A, B))).comp h₁
  · intro h K _ hK
    obtain ⟨lift, faithful⟩ := h K hK
    constructor
    · intro v
      obtain ⟨w, hw⟩ := lift v
      refine ⟨(e.symm : C(B, A)).comp w, ?_⟩
      change (g.comp ((e : C(A, B)).comp ((e.symm : C(B, A)).comp w))).Homotopic v
      rwa [← ContinuousMap.comp_assoc (e : C(A, B)), right, ContinuousMap.id_comp]
    · intro v w hvw
      have h₁ := faithful ((e : C(A, B)).comp v) ((e : C(A, B)).comp w) hvw
      have h₂ := (ContinuousMap.Homotopic.refl (e.symm : C(B, A))).comp h₁
      simpa only [← ContinuousMap.comp_assoc, left, ContinuousMap.id_comp] using h₂

private theorem weak_id (A : Type u) [TopologicalSpace A] :
    WeakEquiv (ContinuousMap.id A) := by
  intro K _ _
  refine ⟨fun h => ⟨h, ?_⟩, fun g h w => ?_⟩
  · simpa using ContinuousMap.Homotopic.refl h
  · simpa using w

private def blend (s a b : I) : I :=
  ⟨(1 - (s : ℝ)) * a + (s : ℝ) * b, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) a.property.1)
        (mul_nonneg s.property.1 b.property.1)
    · have hz : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
      calc
        (1 - (s : ℝ)) * a + (s : ℝ) * b ≤
            (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left a.property.2 hz)
            (mul_le_mul_of_nonneg_left b.property.2 s.property.1)
        _ = 1 := by ring⟩

@[simp] private theorem blend_zero (a b : I) : blend 0 a b = a := by
  apply Subtype.ext
  simp [blend]

@[simp] private theorem blend_one (a b : I) : blend 1 a b = b := by
  apply Subtype.ext
  simp [blend]

@[simp] private theorem blend_same (s a : I) : blend s a a = a := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * a + (s : ℝ) * a = (a : ℝ)
  ring

private theorem continuous_blend {T : Type*} [TopologicalSpace T]
    {s a b : T → I} (hs : Continuous s) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => blend (s x) (a x) (b x)) := by
  apply Continuous.subtype_mk
  fun_prop

private abbrev HF (p : C(A, I)) (t : I) :=
  PathPullback (ContinuousMap.const Unit t) p

private def forget (p : C(A, I)) (t : I) : C(HF p t, A) :=
  ⟨fun w => w.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

private def straightPath (t : I) : C(I, C(I, I)) :=
  (⟨fun w : I × I => blend w.2 w.1 t, by
    exact continuous_blend continuous_snd continuous_fst continuous_const⟩ : C(I × I, I)).curry

private def straight (p : C(A, I)) (t : I) : C(A, HF p t) :=
  ⟨fun x => ⟨((), x, straightPath t (p x)), by
    change blend 0 (p x) t = p x ∧ blend 1 (p x) t = t
    simp⟩, by
      change Continuous (fun x => (⟨((), x, straightPath t (p x)), _⟩ : {z : Unit × A × C(I, I) // _}))
      exact (continuous_const.prodMk (continuous_id.prodMk
        ((straightPath t).continuous.comp p.continuous))).subtype_mk _⟩

private def mixedPath (p : C(A, I)) (t : I) : C(I × HF p t, C(I, I)) :=
  (⟨fun w : (I × HF p t) × I =>
    blend w.1.1 (w.1.2.1.2.2 w.2) (blend w.2 (p w.1.2.1.2.1) t), by
      apply continuous_blend
      · exact continuous_fst.comp continuous_fst
      · exact continuous_eval.comp ((continuous_snd.comp
          (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).prodMk
          continuous_snd)
      · exact continuous_blend continuous_snd
          (p.continuous.comp (continuous_fst.comp (continuous_snd.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
          continuous_const⟩ : C((I × HF p t) × I, I)).curry

private theorem straight_forget (p : C(A, I)) (t : I) :
    (ContinuousMap.id (HF p t)).Homotopic ((straight p t).comp (forget p t)) := by
  refine ⟨⟨⟨fun w => ⟨((), w.2.1.2.1, mixedPath p t w), ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · change blend w.1 (w.2.1.2.2 0) (blend 0 (p w.2.1.2.1) t) = p w.2.1.2.1 ∧
      blend w.1 (w.2.1.2.2 1) (blend 1 (p w.2.1.2.1) t) = t
    rw [w.2.property.1, w.2.property.2]
    simp
  · change Continuous (fun w : I × HF p t => (⟨((), w.2.1.2.1, mixedPath p t w), _⟩ :
      {z : Unit × A × C(I, I) // _}))
    exact (continuous_const.prodMk ((continuous_fst.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      (mixedPath p t).continuous)).subtype_mk _
  · intro w
    apply Subtype.ext
    have he : mixedPath p t (0, w) = w.1.2.2 := by
      ext v
      exact congrArg Subtype.val (blend_zero _ _)
    cases w.1.1
    exact congrArg (fun g => ((), w.1.2.1, g)) he
  · intro w
    apply Subtype.ext
    have he : mixedPath p t (1, w) = straightPath t (p w.1.2.1) := by
      ext v
      exact congrArg Subtype.val (blend_one _ _)
    exact congrArg (fun g => ((), w.1.2.1, g)) he

private def fiberVal (p : C(A, I)) (t : I) : C({x : A // p x = t}, A) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private theorem weak_fiber_comparison (p : C(A, I)) (t : I) :
    WeakEquiv (fiberComparison p t) ↔ WeakEquiv (fiberVal p t) := by
  have hrs : (forget p t).comp (straight p t) = ContinuousMap.id A := by
    ext x
    rfl
  have h := weak_post (fiberComparison p t) (forget p t) (straight p t)
    (hrs ▸ ContinuousMap.Homotopic.refl (ContinuousMap.id A)) (straight_forget p t).symm
  exact h.symm


private theorem q_isQuotient (f : C(A, B)) : IsQuotientMap (cylinderQuotient f) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨z | b⟩
  · exact ⟨.inl (z.1, z.2.1), by simp [cylinderQuotient, z.2.property]⟩
  · exact ⟨.inr b, rfl⟩

private def cylTop (f : C(A, B)) : C(B, Cylinder f) :=
  ⟨fun b => ⟨.inr b⟩, (q_isQuotient f).continuous.comp continuous_inr⟩

private theorem cylTop_apply (f : C(A, B)) (b : B) : cylTop f b = ⟨.inr b⟩ := rfl

private def cylLeft (f : C(A, B)) (z : A × {t : I // t ≠ 1}) : Cylinder f := ⟨.inl z⟩

private theorem continuous_cylLeft (f : C(A, B)) : Continuous (cylLeft f) := by
  have h : cylLeft f = fun z =>
      cylinderQuotient f (.inl (z.1, z.2.1)) := by
    funext z
    simp [cylLeft, cylinderQuotient, z.2.property]
  rw [h]
  exact (q_isQuotient f).continuous.comp (continuous_inl.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

private def cylRetract (f : C(A, B)) : C(Cylinder f, B) :=
  ⟨fun w => w.repr.elim (fun z => f z.1) id, by
    apply (q_isQuotient f).continuous_iff.mpr
    apply continuous_sum_dom.mpr
    constructor
    · convert f.continuous.comp (continuous_fst : Continuous (Prod.fst : A × I → A)) using 1
      funext z
      by_cases h : z.2 = 1 <;> simp [Function.comp_def, cylinderQuotient, h]
    · exact continuous_id⟩

private def cylStep (f : C(A, B)) (w : I × Cylinder f) : Cylinder f :=
  match w.2.repr with
  | .inl z => cylinderQuotient f (.inl (z.1, blend w.1 z.2.1 1))
  | .inr z => ⟨.inr z⟩

private theorem continuous_cylStep (f : C(A, B)) : Continuous (cylStep f) := by
  apply (q_isQuotient f).continuous_lift_prod_right
  let fromLeft : C((A × I) × I, C(I, Cylinder f)) :=
    (⟨fun w : ((A × I) × I) × I => cylinderQuotient f
      (.inl (w.1.1.1, blend w.2 w.1.1.2 1)), by
        exact (q_isQuotient f).continuous.comp (continuous_inl.comp
          ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_blend continuous_snd
              (continuous_snd.comp (continuous_fst.comp continuous_fst)) continuous_const)))⟩ :
      C(((A × I) × I) × I, Cylinder f)).curry
  let moved : C((A × I) ⊕ B, C(I, Cylinder f)) :=
    ⟨Sum.elim (fun z => fromLeft (z, 0)) (fun z => ContinuousMap.const I (cylTop f z)),
      continuous_sum_dom.mpr
        ⟨fromLeft.continuous.comp (continuous_id.prodMk continuous_const), by fun_prop⟩⟩
  have hf : (fun w : I × ((A × I) ⊕ B) => cylStep f (w.1, cylinderQuotient f w.2)) =
      fun w => moved w.2 w.1 := by
    funext w
    rcases w with ⟨s, z | b⟩
    · by_cases h : z.2 = 1
      · simp [moved, fromLeft, cylStep, cylinderQuotient, h, cylTop]
      · simp [moved, fromLeft, cylStep, cylinderQuotient, h]
    · rfl
  rw [hf]
  exact moved.uncurry.continuous.comp continuous_swap

private theorem cyl_homotopy (f : C(A, B)) :
    (ContinuousMap.id (Cylinder f)).Homotopic ((cylTop f).comp (cylRetract f)) := by
  refine ⟨⟨⟨cylStep f, continuous_cylStep f⟩, ?_, ?_⟩⟩
  · rintro ⟨z | b⟩
    · simp [cylStep, cylinderQuotient, z.2.property]
    · rfl
  · rintro ⟨z | b⟩
    · simp [cylStep, cylinderQuotient, cylRetract, cylTop_apply]
    · rfl

private theorem cylLeft_embedding (f : C(A, B)) : IsOpenEmbedding (cylLeft f) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_cylLeft f)
    (fun x y h => Sum.inl.inj (congrArg Cylinder.repr h)) ?_
  intro U hU
  let ins : A × {t : I // t ≠ 1} → A × I := fun x => (x.1, x.2.1)
  have ht : IsOpen {t : I | t ≠ 1} := isOpen_ne
  have hi : IsOpenMap ins := IsOpenMap.id.prodMap ht.isOpenMap_subtype_val
  change IsOpen (cylinderQuotient f ⁻¹' (cylLeft f '' U))
  have hset : cylinderQuotient f ⁻¹' (cylLeft f '' U) =
      (Sum.inl : A × I → (A × I) ⊕ B) '' (ins '' U) := by
    ext z
    cases z with
    | inr b => simp [cylinderQuotient, cylLeft]
    | inl y =>
      by_cases hy : y.2 = 1
      · constructor
        · rintro ⟨x, hx, he⟩
          simp [cylinderQuotient, cylLeft, hy] at he
        · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
          have hxy : ins x = y := Sum.inl.inj he
          have hcoord : x.2.1 = y.2 := congrArg Prod.snd hxy
          exact (x.2.property (hcoord.trans hy)).elim
      · constructor
        · rintro ⟨x, hx, he⟩
          have hxy : x = (y.1, ⟨y.2, hy⟩) := by
            simpa [cylLeft, cylinderQuotient, hy] using he
          exact ⟨ins x, ⟨x, hx, rfl⟩, by simp [ins, hxy]⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
          have hxy : ins x = y := Sum.inl.inj he
          exact ⟨x, hx, by
            rw [← hxy]
            simp [cylLeft, ins, cylinderQuotient, x.2.property]⟩
  rw [hset]
  exact isOpenMap_inl _ (hi _ hU)

private def leftCoord (f : C(A, B)) (t : I) (ht : t ≠ 1)
    (x : {v : Cylinder f // height f v = t}) : A × {s : I // s ≠ 1} :=
  match h : x.1.repr with
  | .inl z => z
  | .inr b => False.elim (ht (x.property.symm.trans (by
      change x.1.repr.elim (fun z => z.2.1) (fun _ => 1) = 1
      rw [h]; rfl)))

private theorem leftCoord_comp (f : C(A, B)) (t : I) (ht : t ≠ 1)
    (x : {v : Cylinder f // height f v = t}) :
    cylLeft f (leftCoord f t ht x) = x.1 := by
  rcases x with ⟨⟨z | b⟩, hx⟩
  · rfl
  · exact (ht hx.symm).elim

private def leftFiber (f : C(A, B)) (t : I) (ht : t ≠ 1) :
    A ≃ₜ {v : Cylinder f // height f v = t} where
  toFun a := ⟨cylLeft f (a, ⟨t, ht⟩), rfl⟩
  invFun x := (leftCoord f t ht x).1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨z | b⟩, hx⟩
    · apply Subtype.ext
      change cylLeft f (z.1, ⟨t, ht⟩) = ⟨.inl z⟩
      have h : z.2.1 = t := hx
      cases z with
      | mk a s =>
        have hs : (⟨t, ht⟩ : {s : I // s ≠ 1}) = s := Subtype.ext h.symm
        rw [hs]
        rfl
    · exact (ht hx.symm).elim
  continuous_toFun :=
    ((continuous_cylLeft f).comp (continuous_id.prodMk continuous_const)).subtype_mk _
  continuous_invFun := continuous_fst.comp ((cylLeft_embedding f).isEmbedding.continuous_iff.mpr
    (by
      have hcomp : Continuous (fun x : {v : Cylinder f // height f v = t} =>
          cylLeft f (leftCoord f t ht x)) := by
        simpa only [Function.comp_apply, leftCoord_comp] using
          (continuous_subtype_val : Continuous (fun x : {v : Cylinder f // height f v = t} => x.1))
      exact hcomp))

private def topFiber (f : C(A, B)) : B ≃ₜ {v : Cylinder f // height f v = 1} where
  toFun b := ⟨cylTop f b, rfl⟩
  invFun x := cylRetract f x.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨z | b⟩, hx⟩
    · exact (z.2.property hx).elim
    · rfl
  continuous_toFun := (cylTop f).continuous.subtype_mk _
  continuous_invFun := (cylRetract f).continuous.comp continuous_subtype_val

private theorem fiber_at_left (f : C(A, B)) (t : I) (ht : t ≠ 1) :
    WeakEquiv (fiberComparison (height f) t) ↔ WeakEquiv f := by
  have hr : ((cylRetract f).comp (cylTop f)).Homotopic (ContinuousMap.id B) :=
    ContinuousMap.Homotopic.refl _
  have h := weak_post (fiberVal (height f) t) (cylRetract f) (cylTop f)
    hr (cyl_homotopy f).symm
  have he := weak_pre_homeo ((cylRetract f).comp (fiberVal (height f) t)) (leftFiber f t ht)
  change WeakEquiv f ↔ _ at he
  exact (weak_fiber_comparison _ _).trans (h.symm.trans he.symm)

private theorem fiber_at_top (f : C(A, B)) :
    WeakEquiv (fiberComparison (height f) 1) := by
  have hr : ((cylRetract f).comp (cylTop f)).Homotopic (ContinuousMap.id B) :=
    ContinuousMap.Homotopic.refl _
  have h := weak_post (fiberVal (height f) 1) (cylRetract f) (cylTop f)
    hr (cyl_homotopy f).symm
  have he := weak_pre_homeo ((cylRetract f).comp (fiberVal (height f) 1)) (topFiber f)
  change WeakEquiv (ContinuousMap.id B) ↔ _ at he
  exact (weak_fiber_comparison _ _).mpr (h.mp (he.mp (weak_id B)))

end OMA.P_mo_194691

open OMA.S_mo_194691 OMA.P_mo_194691 in
theorem OMA.solution : type_of% @OMA.S_mo_194691.main := by
  intro Y X E B _ _ _ _ a e b p h
  let f := comparison a e b p h
  constructor
  · intro hf t
    by_cases ht : t = 1
    · subst t
      exact fiber_at_top f
    · exact (fiber_at_left f t ht).mpr hf
  · intro hq
    exact (fiber_at_left f 0 (by norm_num)).mp (hq 0)
