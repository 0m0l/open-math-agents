import OMAStatements.S_mo_70901
import Mathlib

open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_70901

universe v u


namespace OMA_H_O

section lims
variable {D : Type u} [Category.{v} D]
@[simp] lemma pl1 {W X Y Z : D} (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) : pullback.lift a b h ≫ pullback.fst f g = a := pullback.lift_fst _ _ _
@[simp] lemma pl2 {W X Y Z : D} (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) : pullback.lift a b h ≫ pullback.snd f g = b := pullback.lift_snd _ _ _
@[simp] lemma pr1 {W X Y : D} [HasBinaryProduct X Y] (a : W ⟶ X) (b : W ⟶ Y) :
    prod.lift a b ≫ (prod.fst : X ⨯ Y ⟶ X) = a := prod.lift_fst _ _
@[simp] lemma pr2 {W X Y : D} [HasBinaryProduct X Y] (a : W ⟶ X) (b : W ⟶ Y) :
    prod.lift a b ≫ (prod.snd : X ⨯ Y ⟶ Y) = b := prod.lift_snd _ _
@[simp] lemma cp1 {W X Y : D} [HasBinaryCoproduct X Y] (a : X ⟶ W) (b : Y ⟶ W) :
    (coprod.inl : X ⟶ X ⨿ Y) ≫ coprod.desc a b = a := coprod.inl_desc _ _
@[simp] lemma cp2 {W X Y : D} [HasBinaryCoproduct X Y] (a : X ⟶ W) (b : Y ⟶ W) :
    (coprod.inr : Y ⟶ X ⨿ Y) ≫ coprod.desc a b = b := coprod.inr_desc _ _
@[simp] lemma pm1 {X Y X' Y' : D} [HasBinaryProduct X Y] [HasBinaryProduct X' Y']
    (a : X ⟶ X') (b : Y ⟶ Y') :
    prod.map a b ≫ (prod.fst : X' ⨯ Y' ⟶ X') = prod.fst ≫ a := prod.map_fst _ _
@[simp] lemma pm2 {X Y X' Y' : D} [HasBinaryProduct X Y] [HasBinaryProduct X' Y']
    (a : X ⟶ X') (b : Y ⟶ Y') :
    prod.map a b ≫ (prod.snd : X' ⨯ Y' ⟶ Y') = prod.snd ≫ b := prod.map_snd _ _
@[simp] lemma pm1' {X Y X' Y' Z : D} [HasBinaryProduct X Y] [HasBinaryProduct X' Y']
    (a : X ⟶ X') (b : Y ⟶ Y') (c : X' ⟶ Z) :
    prod.map a b ≫ (prod.fst : X' ⨯ Y' ⟶ X') ≫ c = prod.fst ≫ a ≫ c := by
  rw [← Category.assoc, pm1, Category.assoc]
@[simp] lemma pm2' {X Y X' Y' Z : D} [HasBinaryProduct X Y] [HasBinaryProduct X' Y']
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Y' ⟶ Z) :
    prod.map a b ≫ (prod.snd : X' ⨯ Y' ⟶ Y') ≫ c = prod.snd ≫ b ≫ c := by
  rw [← Category.assoc, pm2, Category.assoc]
end lims

section basic
variable {C : Type u} [Category.{v} C] [ModelCategory C]

lemma exists_cof (X : C) : ∃ (Y : C) (q : Y ⟶ X), IsCofibrant Y ∧ Fibration q ∧ WeakEquivalence q := by
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) (initial.to X)
  refine ⟨d.Z, d.p, ?_, inferInstance, inferInstance⟩
  rw [isCofibrant_iff_of_isInitial d.i initialIsInitial]
  infer_instance

lemma isoQ {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] : IsIso ((toHo C).map f) :=
  Localization.inverts (toHo C) (weakEquivalences C) f (mem_weakEquivalences f)

lemma whitehead0 {X Y : C} [IsCofibrant X] [IsFibrant X] [IsCofibrant Y] [IsFibrant Y]
    (f : X ⟶ Y) (hf : IsIso ((toHo C).map f)) : WeakEquivalence f := by
  let d := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) f
  let W := d.Z
  let i : X ⟶ W := d.i
  let p : W ⟶ Y := d.p
  have fac : i ≫ p = f := d.fac
  haveI : Cofibration i := inferInstanceAs (Cofibration d.i)
  haveI : WeakEquivalence i := inferInstanceAs (WeakEquivalence d.i)
  haveI : Fibration p := inferInstanceAs (Fibration d.p)
  haveI : IsCofibrant W := isCofibrant_of_cofibration i
  haveI : IsFibrant W := isFibrant_of_fibration p
  haveI := isoQ i
  haveI : IsIso ((toHo C).map p) := by
    have h2 : (toHo C).map i ≫ (toHo C).map p = (toHo C).map f := by
      rw [← Functor.map_comp, fac]
    haveI : IsIso ((toHo C).map i ≫ (toHo C).map p) := by rw [h2]; exact hf
    exact IsIso.of_isIso_comp_left ((toHo C).map i) _
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (toHo C) Y W (inv ((toHo C).map p))
  have h1 : LeftHomotopyRel (g ≫ p) (𝟙 Y) := by
    rw [LeftHomotopyRel.iff_map_eq (toHo C) _ _]
    simp [hg]
  obtain ⟨P, _, ⟨h⟩⟩ := h1.exists_good_cylinder
  obtain ⟨g', h', hh⟩ := h.covering_homotopy p g rfl
  have e1 : g' ≫ p = 𝟙 Y := by rw [← h'.h₁, Category.assoc, hh, h.h₁]
  have e2 : (toHo C).map g' = inv ((toHo C).map p) := by
    rw [← hg]
    exact ((LeftHomotopyRel.iff_map_eq (toHo C) _ _).1 h'.leftHomotopyRel).symm
  have h3 : LeftHomotopyRel (𝟙 W) (p ≫ g') := by
    rw [LeftHomotopyRel.iff_map_eq (toHo C) _ _]
    simp [e2]
  obtain ⟨P', ⟨k⟩⟩ := h3
  have h4 : WeakEquivalence (p ≫ g') := k.weakEquivalence_iff.1 inferInstance
  have h5 : WeakEquivalence p := by
    rw [weakEquivalence_iff] at h4 ⊢
    refine MorphismProperty.of_retract (P := weakEquivalences C) (f := p) (g := p ≫ g') ?_ h4
    exact
      { i := Arrow.homMk (𝟙 W) g' (by simp)
        r := Arrow.homMk (𝟙 W) p (by simp [e1])
        retract := by ext <;> simp [e1] }
  rw [← fac]
  infer_instance

lemma whitehead {X Y : C} [IsCofibrant X] [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) (hf : IsIso ((toHo C).map f)) : WeakEquivalence f := by
  obtain ⟨Y', q, _, _, _⟩ := exists_cof Y
  haveI : IsFibrant Y' := isFibrant_of_fibration q
  have sq : CommSq (initial.to Y') (initial.to X) q f := ⟨by ext⟩
  haveI : Cofibration (initial.to X) := (isCofibrant_iff X).1 inferInstance
  have fac : sq.lift ≫ q = f := sq.fac_right
  haveI := isoQ q
  have : WeakEquivalence sq.lift := by
    apply whitehead0
    haveI : IsIso ((toHo C).map sq.lift ≫ (toHo C).map q) := by
      rw [← Functor.map_comp, fac]; exact hf
    exact IsIso.of_isIso_comp_right _ ((toHo C).map q)
  rw [← fac]
  infer_instance

variable [HasZeroMorphisms C]

lemma ker_pb {W X B : C} (p : W ⟶ B) (r : X ⟶ B) (q : W ⟶ X) (w : p ≫ 𝟙 B = q ≫ r) :
    IsPullback (kernel.map p r q (𝟙 B) w) (kernel.ι p) (kernel.ι r) q := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s => kernel.lift p s.snd ?_) ?_ ?_ ?_)
  · have : p = q ≫ r := by simpa using w
    rw [this, ← Category.assoc, ← s.condition, Category.assoc, kernel.condition, comp_zero]
  · intro s
    rw [← cancel_mono (kernel.ι r)]
    simp [s.condition]
  · intro s; simp
  · intro s m h1 h2
    rw [← cancel_mono (kernel.ι p)]
    simp [h2]

lemma L1 {W X B : C} (p : W ⟶ B) (r : X ⟶ B) (q : W ⟶ X) (w : p ≫ 𝟙 B = q ≫ r)
    [Fibration q] [WeakEquivalence q] : WeakEquivalence (kernel.map p r q (𝟙 B) w) := by
  rw [weakEquivalence_iff]
  exact (MorphismProperty.of_isPullback (ker_pb p r q w).flip (mem_trivialFibrations q)).2

lemma L2 {X Y B : C} (p : X ⟶ B) (r : Y ⟶ B) (f : X ⟶ Y) (w : p ≫ 𝟙 B = f ≫ r)
    [Fibration p] [Fibration r] [WeakEquivalence f] :
    WeakEquivalence (kernel.map p r f (𝟙 B) w) := by
  have w' : p = f ≫ r := by simpa using w
  let m : X ⟶ pullback p r := pullback.lift (𝟙 X) f (by simpa using w')
  let d := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) m
  let W := d.Z
  let j : X ⟶ W := d.i
  let q : W ⟶ pullback p r := d.p
  have fac : j ≫ q = m := d.fac
  haveI : WeakEquivalence j := inferInstanceAs (WeakEquivalence d.i)
  haveI : Fibration q := inferInstanceAs (Fibration d.p)
  let q1 := q ≫ pullback.fst p r
  let q2 := q ≫ pullback.snd p r
  haveI : Fibration q1 := inferInstanceAs (Fibration (q ≫ pullback.fst p r))
  haveI : Fibration q2 := inferInstanceAs (Fibration (q ≫ pullback.snd p r))
  have f1 : j ≫ q1 = 𝟙 X := by
    simp only [q1, ← Category.assoc, fac]; simp [m]
  have f2 : j ≫ q2 = f := by
    simp only [q2, ← Category.assoc, fac]; simp [m]
  haveI : WeakEquivalence q1 := weakEquivalence_of_precomp_of_fac f1
  haveI : WeakEquivalence q2 := weakEquivalence_of_precomp_of_fac f2
  have wj : p ≫ 𝟙 B = j ≫ (q1 ≫ p) := by rw [← Category.assoc, f1]; simp
  have w1 : (q1 ≫ p) ≫ 𝟙 B = q1 ≫ p := by simp
  have w2 : (q1 ≫ p) ≫ 𝟙 B = q2 ≫ r := by simp [q1, q2, pullback.condition]
  haveI := L1 (q1 ≫ p) p q1 w1
  haveI := L1 (q1 ≫ p) r q2 w2
  have g1 : kernel.map p (q1 ≫ p) j (𝟙 B) wj ≫ kernel.map (q1 ≫ p) p q1 (𝟙 B) w1 = 𝟙 _ := by
    rw [← cancel_mono (kernel.ι p)]
    simp [f1]
  have g2 : kernel.map p (q1 ≫ p) j (𝟙 B) wj ≫ kernel.map (q1 ≫ p) r q2 (𝟙 B) w2
      = kernel.map p r f (𝟙 B) w := by
    rw [← cancel_mono (kernel.ι r)]
    simp [f2]
  haveI : WeakEquivalence (kernel.map p (q1 ≫ p) j (𝟙 B) wj) :=
    weakEquivalence_of_postcomp_of_fac g1
  rw [← g2]
  infer_instance

lemma L3 [IsProper C] {E B E' B' : C} (p : E ⟶ B) (p' : E' ⟶ B') (e : E ⟶ E') (d : B ⟶ B')
    (w : p ≫ d = e ≫ p') [Fibration p] [Fibration p'] [WeakEquivalence e] [WeakEquivalence d] :
    WeakEquivalence (kernel.map p p' e d w) := by
  have sq := IsPullback.of_hasPullback p' d
  haveI : WeakEquivalence (pullback.fst p' d) := IsProper.right _ _ _ _ sq
  let f : E ⟶ pullback p' d := pullback.lift e p w.symm
  have hf : f ≫ pullback.fst p' d = e := by simp [f]
  haveI : WeakEquivalence f := weakEquivalence_of_postcomp_of_fac hf
  have wf : p ≫ 𝟙 B = f ≫ pullback.snd p' d := by simp [f]
  haveI := L2 p (pullback.snd p' d) f wf
  haveI := isIso_kernel_map_of_isPullback sq.flip
  have g : kernel.map p _ f (𝟙 B) wf ≫ kernel.map _ _ _ _ sq.flip.w = kernel.map p p' e d w := by
    rw [← cancel_mono (kernel.ι p')]
    simp [hf]
  rw [← g]
  infer_instance

lemma ker_fib [HasZeroObject C] {E B : C} (p : E ⟶ B) [hp : Fibration p] :
    IsFibrant (kernel p) := by
  open ZeroObject in
  have sq : IsPullback (kernel.ι p) (0 : kernel p ⟶ (0 : C)) p (0 : (0 : C) ⟶ B) := by
    refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
      (fun s => kernel.lift p s.fst (by rw [s.condition, comp_zero])) ?_ ?_ ?_)
    · intro s; simp
    · intro s; exact (isZero_zero C).eq_of_tgt _ _
    · intro s m h1 h2
      rw [← cancel_mono (kernel.ι p)]
      simp [h1]
  rw [isFibrant_iff_of_isTerminal _ (isZero_zero C).isTerminal, fibration_iff]
  exact MorphismProperty.of_isPullback sq (mem_fibrations p)

end basic

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasZeroObject C] [HasZeroMorphisms C]
variable [HasBinaryProducts (Ho C)] (Λ : LoopFunctor C)

lemma key {E B E' B' : C} [IsFibrant E] [IsFibrant B] [IsFibrant E'] [IsFibrant B']
    (p : E ⟶ B) (p' : E' ⟶ B') [Fibration p] [Fibration p']
    (e : E ⟶ E') (d : B ⟶ B') (w : p ≫ d = e ≫ p')
    (ψ : (toHo C).obj (kernel p') ⨯ Λ.Ω.obj ((toHo C).obj B') ⟶ (toHo C).obj (kernel p'))
    (hψ : IsFiberAction Λ p' ψ)
    (P : PathObject B) [P.IsVeryGood] (A : C) [IsCofibrant A] (I : Cylinder A) [I.IsGood]
    (x y : A ⟶ kernel p) (h : A ⟶ kernel P.p) (K : I.I ⟶ P.P) (α : I.I ⟶ E)
    (h1 : I.i₀ ≫ K = 0) (h2 : I.i₁ ≫ K = h ≫ kernel.ι P.p) (h3 : K ≫ P.p₀ = 0)
    (h4 : α ≫ p = K ≫ P.p₁) (h5 : I.i₀ ≫ α = x ≫ kernel.ι p) (h6 : I.i₁ ≫ α = y ≫ kernel.ι p) :
    prod.lift ((toHo C).map x ≫ (toHo C).map (kernel.map p p' e d w))
      ((toHo C).map h ≫ (Λ.iso P).hom ≫ Λ.Ω.map ((toHo C).map d)) ≫ ψ =
      (toHo C).map y ≫ (toHo C).map (kernel.map p p' e d w) := by
  obtain ⟨P', _⟩ := PathObject.exists_very_good B'
  have sq : CommSq (d ≫ P'.ι) P.ι P'.p (prod.lift (P.p₀ ≫ d) (P.p₁ ≫ d)) := ⟨by
    ext <;> simp⟩
  let k := sq.lift
  have k0 : P.ι ≫ k = d ≫ P'.ι := sq.fac_left
  have kk : k ≫ P'.p = prod.lift (P.p₀ ≫ d) (P.p₁ ≫ d) := sq.fac_right
  have k1 : k ≫ P'.p₀ = P.p₀ ≫ d := by rw [← P'.p_fst, ← Category.assoc, kk]; simp
  have k2 : k ≫ P'.p₁ = P.p₁ ≫ d := by rw [← P'.p_snd, ← Category.assoc, kk]; simp
  have hz : (kernel.ι P.p ≫ k) ≫ P'.p = 0 := by
    have a0 : kernel.ι P.p ≫ P.p₀ = 0 := by
      rw [← P.p_fst, ← Category.assoc, kernel.condition, zero_comp]
    have a1 : kernel.ι P.p ≫ P.p₁ = 0 := by
      rw [← P.p_snd, ← Category.assoc, kernel.condition, zero_comp]
    rw [Category.assoc, kk]
    ext
    · simp [reassoc_of% a0]
    · simp [reassoc_of% a1]
  let l : kernel P.p ⟶ kernel P'.p := kernel.lift _ _ hz
  have hl : l ≫ kernel.ι P'.p = kernel.ι P.p ≫ k := kernel.lift_ι _ _ _
  have nat := Λ.naturality P P' d k k0 k1 k2 l hl
  have := hψ P' A I (x ≫ kernel.map p p' e d w) (y ≫ kernel.map p p' e d w) (h ≫ l) (K ≫ k)
    (α ≫ e) (by rw [← Category.assoc, h1, zero_comp])
    (by rw [← Category.assoc, h2, Category.assoc, Category.assoc, hl])
    (by rw [Category.assoc, k1, ← Category.assoc, h3, zero_comp])
    (by rw [Category.assoc, ← w, ← Category.assoc, h4, Category.assoc, Category.assoc, k2])
    (by rw [← Category.assoc, h5]; simp)
    (by rw [← Category.assoc, h6]; simp)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, nat] at this
  exact this

lemma mid [IsProper C] {E B E' B' : C} [IsFibrant E] [IsFibrant B] [IsFibrant E'] [IsFibrant B']
    (p : E ⟶ B) (p' : E' ⟶ B') [Fibration p] [Fibration p']
    (ψ : (toHo C).obj (kernel p) ⨯ Λ.Ω.obj ((toHo C).obj B) ⟶ (toHo C).obj (kernel p))
    (hψ : IsFiberAction Λ p ψ)
    (ψ' : (toHo C).obj (kernel p') ⨯ Λ.Ω.obj ((toHo C).obj B') ⟶ (toHo C).obj (kernel p'))
    (hψ' : IsFiberAction Λ p' ψ')
    (β : (toHo C).obj E ≅ (toHo C).obj E') (γ : (toHo C).obj B ≅ (toHo C).obj B')
    (hc : (toHo C).map p ≫ γ.hom = β.hom ≫ (toHo C).map p') :
    AreEquivalent Λ ((toHo C).map (kernel.ι p)) ((toHo C).map p) ψ
      ((toHo C).map (kernel.ι p')) ((toHo C).map p') ψ' := by
  obtain ⟨B1, q, _, _, _⟩ := exists_cof B
  haveI : IsFibrant B1 := isFibrant_of_fibration q
  obtain ⟨E1, t, _, _, _⟩ := exists_cof (pullback p q)
  let p1 : E1 ⟶ B1 := t ≫ pullback.snd p q
  let e1 : E1 ⟶ E := t ≫ pullback.fst p q
  haveI : Fibration p1 := inferInstanceAs (Fibration (t ≫ pullback.snd p q))
  haveI : WeakEquivalence e1 := inferInstanceAs (WeakEquivalence (t ≫ pullback.fst p q))
  haveI : IsFibrant E1 := isFibrant_of_fibration p1
  have w1 : p1 ≫ q = e1 ≫ p := by simp [p1, e1, pullback.condition]
  clear_value p1 e1
  haveI := isoQ q
  haveI := isoQ e1
  obtain ⟨d2, hd2⟩ := map_surjective_of_isLocalization (toHo C) B1 B' ((toHo C).map q ≫ γ.hom)
  obtain ⟨e0, he0⟩ := map_surjective_of_isLocalization (toHo C) E1 E' ((toHo C).map e1 ≫ β.hom)
  have hr : LeftHomotopyRel (e0 ≫ p') (p1 ≫ d2) := by
    rw [LeftHomotopyRel.iff_map_eq (toHo C) _ _, Functor.map_comp, Functor.map_comp, he0, hd2,
      Category.assoc, ← hc, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, w1]
  obtain ⟨J, _, ⟨H⟩⟩ := hr.exists_good_cylinder
  obtain ⟨e2, H', HH⟩ := H.covering_homotopy p' e0 rfl
  have w2 : p1 ≫ d2 = e2 ≫ p' := by rw [← H'.h₁, Category.assoc, HH, H.h₁]
  have he2 : (toHo C).map e2 = (toHo C).map e1 ≫ β.hom := by
    rw [← he0]
    exact ((LeftHomotopyRel.iff_map_eq (toHo C) _ _).1 H'.leftHomotopyRel).symm
  haveI : WeakEquivalence d2 := whitehead d2 (by rw [hd2]; infer_instance)
  haveI : WeakEquivalence e2 := whitehead e2 (by rw [he2]; infer_instance)
  haveI := L3 p1 p e1 q w1
  haveI := L3 p1 p' e2 d2 w2
  haveI := isoQ (kernel.map p1 p e1 q w1)
  haveI := isoQ (kernel.map p1 p' e2 d2 w2)
  let a1 := asIso ((toHo C).map (kernel.map p1 p e1 q w1))
  let a2 := asIso ((toHo C).map (kernel.map p1 p' e2 d2 w2))
  refine ⟨a1.symm ≪≫ a2, β, γ, ?_, hc, ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.eq_inv_comp]
    simp only [a1, a2, asIso_hom]
    rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, kernel.lift_ι, kernel.lift_ι,
      Functor.map_comp, Functor.map_comp, he2, Category.assoc]
  · obtain ⟨P, _⟩ := PathObject.exists_very_good B1
    haveI := ker_fib p1
    haveI := ker_fib P.p
    let W := (toHo C).obj (kernel p1) ⨯ Λ.Ω.obj ((toHo C).obj B1)
    haveI : (toHo C).EssSurj := Localization.essSurj (toHo C) (weakEquivalences C)
    obtain ⟨A, s, _, _, _⟩ := exists_cof ((toHo C).objPreimage W)
    haveI := isoQ s
    let θ : (toHo C).obj A ≅ W := asIso ((toHo C).map s) ≪≫ (toHo C).objObjPreimageIso W
    obtain ⟨x, hx⟩ := map_surjective_of_isLocalization (toHo C) A (kernel p1) (θ.hom ≫ prod.fst)
    obtain ⟨h, hh⟩ := map_surjective_of_isLocalization (toHo C) A (kernel P.p)
      (θ.hom ≫ prod.snd ≫ (Λ.iso P).inv)
    obtain ⟨I, _⟩ := Cylinder.exists_very_good A
    have sK : CommSq (coprod.desc 0 (h ≫ kernel.ι P.p)) I.i P.p₀ (0 : I.I ⟶ B1) := ⟨by
      have a0 : kernel.ι P.p ≫ P.p₀ = 0 := by
        rw [← P.p_fst, ← Category.assoc, kernel.condition, zero_comp]
      ext <;> simp [a0]⟩
    have K0 : I.i₀ ≫ sK.lift = 0 := by
      rw [← I.inl_i, Category.assoc, sK.fac_left]; simp
    have K1 : I.i₁ ≫ sK.lift = h ≫ kernel.ι P.p := by
      rw [← I.inr_i, Category.assoc, sK.fac_left]; simp
    have sA : CommSq (x ≫ kernel.ι p1) I.i₀ p1 (sK.lift ≫ P.p₁) := ⟨by
      rw [← Category.assoc, K0]; simp⟩
    have hy : (I.i₁ ≫ sA.lift) ≫ p1 = 0 := by
      have a1 : kernel.ι P.p ≫ P.p₁ = 0 := by
        rw [← P.p_snd, ← Category.assoc, kernel.condition, zero_comp]
      rw [Category.assoc, sA.fac_right, ← Category.assoc, K1, Category.assoc, a1, comp_zero]
    let y : A ⟶ kernel p1 := kernel.lift _ _ hy
    have r1 := key Λ p1 p e1 q w1 ψ hψ P A I x y h sK.lift sA.lift K0 K1 sK.fac_right
      sA.fac_right sA.fac_left (kernel.lift_ι _ _ _).symm
    have r2 := key Λ p1 p' e2 d2 w2 ψ' hψ' P A I x y h sK.lift sA.lift K0 K1 sK.fac_right
      sA.fac_right sA.fac_left (kernel.lift_ι _ _ _).symm
    have hh' : (toHo C).map h ≫ (Λ.iso P).hom = θ.hom ≫ prod.snd := by rw [hh]; simp
    rw [reassoc_of% hh', hx] at r1 r2
    have t1 : prod.lift ((θ.hom ≫ prod.fst) ≫ a1.hom)
        (θ.hom ≫ prod.snd ≫ Λ.Ω.map ((toHo C).map q)) =
        θ.hom ≫ prod.map a1.hom (Λ.Ω.map ((toHo C).map q)) := by
      ext <;> simp
    have t2 : prod.lift ((θ.hom ≫ prod.fst) ≫ a2.hom)
        (θ.hom ≫ prod.snd ≫ Λ.Ω.map ((toHo C).map d2)) =
        θ.hom ≫ prod.map a1.hom (Λ.Ω.map ((toHo C).map q)) ≫
          prod.map (a1.symm ≪≫ a2).hom (Λ.Ω.map γ.hom) := by
      rw [hd2]
      ext <;> simp
    change prod.lift ((θ.hom ≫ prod.fst) ≫ a1.hom) _ ≫ ψ = _ ≫ a1.hom at r1
    change prod.lift ((θ.hom ≫ prod.fst) ≫ a2.hom) _ ≫ ψ' = _ ≫ a2.hom at r2
    rw [t1] at r1
    rw [t2] at r2
    rw [← cancel_epi (θ.hom ≫ prod.map a1.hom (Λ.Ω.map ((toHo C).map q)))]
    rw [← Category.assoc, r1]
    simp only [Category.assoc] at r2 ⊢
    rw [r2]
    simp

lemma symm' {X Y Z X' Y' Z' : Ho C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {φ : X ⨯ Λ.Ω.obj Z ⟶ X}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {φ' : X' ⨯ Λ.Ω.obj Z' ⟶ X'}
    (h : AreEquivalent Λ f g φ f' g' φ') : AreEquivalent Λ f' g' φ' f g φ := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := h
  refine ⟨a.symm, b.symm, c.symm, ?_, ?_, ?_⟩
  · simp [Iso.comp_inv_eq, h1]
  · simp [Iso.comp_inv_eq, h2]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h3, ← Category.assoc, prod.map_map]
    simp [← Functor.map_comp]

lemma trans' {X Y Z X' Y' Z' X'' Y'' Z'' : Ho C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {φ : X ⨯ Λ.Ω.obj Z ⟶ X}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {φ' : X' ⨯ Λ.Ω.obj Z' ⟶ X'}
    {f'' : X'' ⟶ Y''} {g'' : Y'' ⟶ Z''} {φ'' : X'' ⨯ Λ.Ω.obj Z'' ⟶ X''}
    (h : AreEquivalent Λ f g φ f' g' φ') (k : AreEquivalent Λ f' g' φ' f'' g'' φ'') :
    AreEquivalent Λ f g φ f'' g'' φ'' := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := h
  obtain ⟨a', b', c', k1, k2, k3⟩ := k
  refine ⟨a ≪≫ a', b ≪≫ b', c ≪≫ c', ?_, ?_, ?_⟩
  · simp [reassoc_of% h1, k1]
  · simp [reassoc_of% h2, k2]
  · rw [Iso.trans_hom, ← Category.assoc, h3, Category.assoc, k3, ← Category.assoc, prod.map_map]
    simp

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_70901.main := by
  intro C _ _ _ _ _ Λ _ X Y Z f g φ φ' h h'
  obtain ⟨E, B, _, _, p, _, ψ, hψ, e⟩ := h
  obtain ⟨E', B', _, _, p', _, ψ', hψ', e'⟩ := h'
  refine OMA_H_O.trans' Λ e (OMA_H_O.trans' Λ ?_ (OMA_H_O.symm' Λ e'))
  obtain ⟨a, b, c, h1, h2, h3⟩ := e
  obtain ⟨a', b', c', k1, k2, k3⟩ := e'
  refine OMA_H_O.mid Λ p p' ψ hψ ψ' hψ' (b.symm ≪≫ b') (c.symm ≪≫ c') ?_
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, ← k2,
    Iso.eq_inv_comp, ← Category.assoc, ← h2]
  simp
