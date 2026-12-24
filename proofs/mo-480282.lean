import OMAStatements.S_mo_480282
import Mathlib
-- Credit: @pankajarm

open CategoryTheory Category Limits OMA.S_mo_480282

namespace X152W4

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] (K : CofibrationCategory 𝒞)

theorem C_isoComp {X Y Z : 𝒞} (f : X ⟶ Y) [IsIso f] {g : Y ⟶ Z} (hg : K.C g) : K.C (f ≫ g) :=
  K.C_comp (K.iso_mem_C f) hg

theorem C_compIso {X Y Z : 𝒞} {f : X ⟶ Y} (g : Y ⟶ Z) [IsIso g] (hf : K.C f) : K.C (f ≫ g) :=
  K.C_comp hf (K.iso_mem_C g)

theorem W_comp {X Y Z : 𝒞} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : K.W f) (hg : K.W g) : K.W (f ≫ g) := by
  have := K.W_two_out_of_three
  exact K.W.comp_mem f g hf hg

theorem W_of_precomp {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : K.W f) (hfg : K.W (f ≫ g)) :
    K.W g := by
  have := K.W_two_out_of_three
  exact K.W.of_precomp f g hf hfg

theorem W_of_postcomp {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) (hg : K.W g) (hfg : K.W (f ≫ g)) :
    K.W f := by
  have := K.W_two_out_of_three
  exact K.W.of_postcomp f g hg hfg

theorem C_of_isInitial {J Z : 𝒞} (hJ : IsInitial J) (f : J ⟶ Z) : K.C f := by
  let _ := K.hasInitial
  have : f = hJ.to (⊥_ 𝒞) ≫ initial.to Z := hJ.hom_ext _ _
  rw [this]
  haveI : IsIso (hJ.to (⊥_ 𝒞)) := ⟨⟨initial.to J, hJ.hom_ext _ _, initialIsInitial.hom_ext _ _⟩⟩
  exact C_isoComp K _ (K.initial_C Z)

theorem levelwise {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (h : reedyC K α) : ∀ n : ℕ, K.C (α.app n) := by
  intro n
  induction n with
  | zero => exact h.1
  | succ n ih =>
    haveI := K.hasPushout_of_C (X.map (homOfLE (Nat.le_succ n))) ih
    have hpo := IsPushout.of_hasPushout (α.app n) (X.map (homOfLE (Nat.le_succ n)))
    have h1 := h.2 n _ _ _ hpo
    have h2 := K.C_pushout hpo ih
    rw [← hpo.inr_desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
      (α.naturality (homOfLE (Nat.le_succ n))).symm]
    exact K.C_comp h2 h1

/-- If `g` is an isomorphism in a pushout square, so is `inl`. -/
theorem isIso_inl {A B C P : 𝒞} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ P} {inr : C ⟶ P}
    (hpo : IsPushout f g inl inr) [IsIso g] : IsIso inl := by
  refine ⟨⟨hpo.desc (𝟙 B) (inv g ≫ f) (by simp), hpo.inl_desc _ _ _, ?_⟩⟩
  apply hpo.hom_ext
  · simp
  · rw [hpo.inr_desc_assoc, assoc, hpo.w, IsIso.inv_hom_id_assoc, comp_id]

theorem initial_iff (I : ℕ ⥤ 𝒞) (hI : IsInitial I) (X : ℕ ⥤ 𝒞) :
    isReedyCofibrant K X ↔ reedyC K (hI.to X) := by
  let _ := K.hasInitial
  have hIn : ∀ n, IsInitial (I.obj n) := fun n =>
    IsInitial.isInitialObj ((evaluation ℕ 𝒞).obj n) I hI
  have hiso : ∀ n, IsIso (I.map (homOfLE (Nat.le_succ n))) := fun n =>
    ⟨⟨(hIn (n + 1)).to _, (hIn n).hom_ext _ _, (hIn (n + 1)).hom_ext _ _⟩⟩
  constructor
  · intro hX
    refine ⟨C_of_isInitial K (hIn 0) _, fun n P inl inr hpo => ?_⟩
    haveI := hiso n
    haveI := isIso_inl hpo
    have e : hpo.desc (X.map (homOfLE (Nat.le_succ n))) ((hI.to X).app (n + 1))
        ((hI.to X).naturality (homOfLE (Nat.le_succ n))).symm =
        inv inl ≫ X.map (homOfLE (Nat.le_succ n)) := by
      rw [IsIso.eq_inv_comp, hpo.inl_desc]
    rw [e]
    exact C_isoComp K _ (hX n)
  · intro h n
    have hl := levelwise K _ h n
    haveI := hiso n
    haveI := K.hasPushout_of_C (I.map (homOfLE (Nat.le_succ n))) hl
    have hpo := IsPushout.of_hasPushout ((hI.to X).app n) (I.map (homOfLE (Nat.le_succ n)))
    haveI := isIso_inl hpo
    have h1 := h.2 n _ _ _ hpo
    rw [← hpo.inl_desc (X.map (homOfLE (Nat.le_succ n))) ((hI.to X).app (n + 1))
      ((hI.to X).naturality (homOfLE (Nat.le_succ n))).symm]
    exact C_isoComp K _ h1

/-- Reedy cofibrancy can be checked on one chosen pushout at each stage. -/
theorem reedyC_of_exists {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (h0 : K.C (α.app 0))
    (h : ∀ n : ℕ, ∃ (P : 𝒞) (inl : Y.obj n ⟶ P) (inr : X.obj (n + 1) ⟶ P)
      (hpo : IsPushout (α.app n) (X.map (homOfLE (Nat.le_succ n))) inl inr),
      K.C (hpo.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
        (α.naturality (homOfLE (Nat.le_succ n))).symm)) : reedyC K α := by
  refine ⟨h0, fun n P' inl' inr' hpo' => ?_⟩
  obtain ⟨P, inl, inr, hpo, hC⟩ := h n
  have e : hpo'.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
        (α.naturality (homOfLE (Nat.le_succ n))).symm =
      (hpo'.isoIsPushout _ _ hpo).hom ≫ hpo.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
        (α.naturality (homOfLE (Nat.le_succ n))).symm := by
    apply hpo'.hom_ext
    · rw [hpo'.inl_desc, IsPushout.inl_isoIsPushout_hom_assoc, hpo.inl_desc]
    · rw [hpo'.inr_desc, IsPushout.inr_isoIsPushout_hom_assoc, hpo.inr_desc]
  rw [e]
  exact C_isoComp K _ hC

theorem reedyC_of_isIso {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) [IsIso α] : reedyC K α := by
  refine ⟨K.iso_mem_C _, fun n P inl inr hpo => ?_⟩
  haveI : IsIso (α.app n) := inferInstance
  haveI := hpo.isIso_inr_of_isIso
  have e : hpo.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
        (α.naturality (homOfLE (Nat.le_succ n))).symm = inv inr ≫ α.app (n + 1) := by
    rw [IsIso.eq_inv_comp, hpo.inr_desc]
  rw [e]
  exact C_isoComp K _ (K.iso_mem_C _)

theorem reedyC_comp {X Y Z : ℕ ⥤ 𝒞} (α : X ⟶ Y) (β : Y ⟶ Z) (hα : reedyC K α)
    (hβ : reedyC K β) : reedyC K (α ≫ β) := by
  refine ⟨by simpa using K.C_comp hα.1 hβ.1, fun n Q qZ qX hQ => ?_⟩
  have hαn := levelwise K α hα n
  have hβn := levelwise K β hβ n
  haveI := K.hasPushout_of_C (X.map (homOfLE (Nat.le_succ n))) hαn
  haveI := K.hasPushout_of_C (Y.map (homOfLE (Nat.le_succ n))) hβn
  have hA := IsPushout.of_hasPushout (α.app n) (X.map (homOfLE (Nat.le_succ n)))
  have hR := IsPushout.of_hasPushout (β.app n) (Y.map (homOfLE (Nat.le_succ n)))
  have hLα := hα.2 n _ _ _ hA
  have hLβ := hβ.2 n _ _ _ hR
  have hQw : α.app n ≫ β.app n ≫ qZ = X.map (homOfLE (Nat.le_succ n)) ≫ qX := by
    simpa using hQ.w
  set u := hA.desc (β.app n ≫ qZ) qX hQw with hu
  have hv : (α ≫ β).app n ≫ pushout.inl (β.app n) (Y.map (homOfLE (Nat.le_succ n))) =
      X.map (homOfLE (Nat.le_succ n)) ≫ α.app (n + 1) ≫
        pushout.inr (β.app n) (Y.map (homOfLE (Nat.le_succ n))) := by
    rw [NatTrans.comp_app, assoc, hR.w, ← assoc, ← assoc, α.naturality]
  set v := hQ.desc _ _ hv with hvdef
  -- top square
  have big1 : IsPushout (α.app n ≫ β.app n) (X.map (homOfLE (Nat.le_succ n))) qZ
      (pushout.inr (α.app n) (X.map (homOfLE (Nat.le_succ n))) ≫ u) := by
    rw [hA.inr_desc]
    simpa using hQ
  have top : IsPushout (β.app n) (pushout.inl (α.app n) (X.map (homOfLE (Nat.le_succ n))))
      qZ u := big1.of_left (hA.inl_desc _ _ _).symm hA
  have big2 : IsPushout (β.app n)
      (pushout.inl (α.app n) (X.map (homOfLE (Nat.le_succ n))) ≫
        hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
          (α.naturality (homOfLE (Nat.le_succ n))).symm) (qZ ≫ v)
      (pushout.inr (β.app n) (Y.map (homOfLE (Nat.le_succ n)))) := by
    rw [hA.inl_desc, hQ.inl_desc]
    exact hR
  have sq : u ≫ v = hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
          (α.naturality (homOfLE (Nat.le_succ n))).symm ≫
        pushout.inr (β.app n) (Y.map (homOfLE (Nat.le_succ n))) := by
    apply hA.hom_ext
    · rw [hA.inl_desc_assoc, hA.inl_desc_assoc, assoc, hQ.inl_desc, hR.w]
    · rw [hA.inr_desc_assoc, hA.inr_desc_assoc, hQ.inr_desc]
  have bot := big2.of_top sq top
  have hvC := K.C_pushout bot.flip hLα
  have e : hQ.desc (Z.map (homOfLE (Nat.le_succ n))) ((α ≫ β).app (n + 1))
      ((α ≫ β).naturality (homOfLE (Nat.le_succ n))).symm =
      v ≫ hR.desc (Z.map (homOfLE (Nat.le_succ n))) (β.app (n + 1))
        (β.naturality (homOfLE (Nat.le_succ n))).symm := by
    apply hQ.hom_ext
    · rw [hQ.inl_desc, hQ.inl_desc_assoc, hR.inl_desc]
    · rw [hQ.inr_desc, hQ.inr_desc_assoc, assoc, hR.inr_desc, NatTrans.comp_app]
  rw [e]
  exact K.C_comp hvC hLβ


theorem hasPushout_functor {X Y Z : ℕ ⥤ 𝒞} (α : X ⟶ Y) (β : X ⟶ Z)
    (hα : ∀ n, K.C (α.app n)) : HasPushout α β := by
  have : ∀ k, HasColimit ((span α β).flip.obj k) := fun k => by
    exact @hasColimit_of_iso _ _ _ _ _ _ (K.hasPushout_of_C (β.app k) (hα k)) (diagramIsoSpan _)
  infer_instance

theorem app_pushout {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (h : IsPushout α β inl inr) (hα : ∀ n, K.C (α.app n)) (n : ℕ) :
    IsPushout (α.app n) (β.app n) (inl.app n) (inr.app n) := by
  have : ∀ k, HasColimit ((span α β).flip.obj k) := fun k => by
    exact @hasColimit_of_iso _ _ _ _ _ _ (K.hasPushout_of_C (β.app k) (hα k)) (diagramIsoSpan _)
  exact h.map ((evaluation ℕ 𝒞).obj n)

theorem reedyC_pushout {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (h : IsPushout α β inl inr) (hα : reedyC K α) : reedyC K inr := by
  have hl := levelwise K α hα
  have hn := app_pushout K h hl
  refine ⟨K.C_pushout (hn 0) hα.1, fun n Q qP qZ hQ => ?_⟩
  haveI := K.hasPushout_of_C (X.map (homOfLE (Nat.le_succ n))) (hl n)
  have hA := IsPushout.of_hasPushout (α.app n) (X.map (homOfLE (Nat.le_succ n)))
  have hLα := hα.2 n _ _ _ hA
  have hw : α.app n ≫ inl.app n ≫ qP =
      X.map (homOfLE (Nat.le_succ n)) ≫ β.app (n + 1) ≫ qZ := by
    rw [(hn n).w_assoc, hQ.w, ← assoc, ← assoc, β.naturality]
  set u := hA.desc (inl.app n ≫ qP) (β.app (n + 1) ≫ qZ) hw with hu
  have big1 : IsPushout (α.app n)
      (X.map (homOfLE (Nat.le_succ n)) ≫ β.app (n + 1))
      (pushout.inl (α.app n) (X.map (homOfLE (Nat.le_succ n))) ≫ u) qZ := by
    rw [hA.inl_desc, β.naturality]
    exact (hn n).paste_vert hQ
  have step1 : IsPushout (pushout.inr (α.app n) (X.map (homOfLE (Nat.le_succ n))))
      (β.app (n + 1)) u qZ := big1.of_top (hA.inr_desc _ _ _) hA
  have big2 : IsPushout
      (pushout.inr (α.app n) (X.map (homOfLE (Nat.le_succ n))) ≫
        hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
          (α.naturality (homOfLE (Nat.le_succ n))).symm)
      (β.app (n + 1)) (inl.app (n + 1))
      (qZ ≫ hQ.desc (P.map (homOfLE (Nat.le_succ n))) (inr.app (n + 1))
        (inr.naturality (homOfLE (Nat.le_succ n))).symm) := by
    rw [hA.inr_desc, hQ.inr_desc]
    exact hn (n + 1)
  have sq : hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
          (α.naturality (homOfLE (Nat.le_succ n))).symm ≫ inl.app (n + 1) =
      u ≫ hQ.desc (P.map (homOfLE (Nat.le_succ n))) (inr.app (n + 1))
        (inr.naturality (homOfLE (Nat.le_succ n))).symm := by
    apply hA.hom_ext
    · rw [hA.inl_desc_assoc, hA.inl_desc_assoc, assoc, hQ.inl_desc, inl.naturality]
    · rw [hA.inr_desc_assoc, hA.inr_desc_assoc, assoc, hQ.inr_desc, (hn (n + 1)).w]
  have bot := big2.of_left sq step1
  exact K.C_pushout bot hLα

theorem reedyW_pushout {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (h : IsPushout α β inl inr) (hα : reedyC K α) (hW : reedyW K α) : reedyW K inr := by
  have hl := levelwise K α hα
  intro n
  exact K.CW_pushout (app_pushout K h hl n) (hl n) (hW n)


/-- One stage of the Reedy factorization. -/
structure FStage {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (n : ℕ) where
  Z : 𝒞
  i : X.obj n ⟶ Z
  p : Z ⟶ Y.obj n
  hi : K.C i
  hp : K.W p
  w : i ≫ p = α.app n

variable {K}

noncomputable def FStage.first {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) : FStage K α 0 where
  Z := (K.factor (α.app 0)).choose
  i := (K.factor (α.app 0)).choose_spec.choose
  p := (K.factor (α.app 0)).choose_spec.choose_spec.choose
  hi := (K.factor (α.app 0)).choose_spec.choose_spec.choose_spec.1
  hp := (K.factor (α.app 0)).choose_spec.choose_spec.choose_spec.2.1
  w := (K.factor (α.app 0)).choose_spec.choose_spec.choose_spec.2.2

theorem FStage.hasPushout {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    HasPushout s.i (X.map (homOfLE (Nat.le_succ n))) :=
  K.hasPushout_of_C _ s.hi

noncomputable def FStage.latch {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    @pushout _ _ _ _ _ s.i (X.map (homOfLE (Nat.le_succ n))) s.hasPushout ⟶ Y.obj (n + 1) :=
  @pushout.desc _ _ _ _ _ _ s.i (X.map (homOfLE (Nat.le_succ n))) s.hasPushout
    (s.p ≫ Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
    (by rw [← assoc, s.w, α.naturality])

noncomputable def FStage.nextZ {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) : 𝒞 :=
  (K.factor s.latch).choose

noncomputable def FStage.jj {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    @pushout _ _ _ _ _ s.i (X.map (homOfLE (Nat.le_succ n))) s.hasPushout ⟶ s.nextZ :=
  (K.factor s.latch).choose_spec.choose

noncomputable def FStage.qq {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    s.nextZ ⟶ Y.obj (n + 1) :=
  (K.factor s.latch).choose_spec.choose_spec.choose

theorem FStage.jj_C {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) : K.C s.jj :=
  (K.factor s.latch).choose_spec.choose_spec.choose_spec.1

theorem FStage.qq_W {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) : K.W s.qq :=
  (K.factor s.latch).choose_spec.choose_spec.choose_spec.2.1

theorem FStage.jj_qq {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    s.jj ≫ s.qq = s.latch :=
  (K.factor s.latch).choose_spec.choose_spec.choose_spec.2.2

noncomputable def FStage.next {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    FStage K α (n + 1) where
  Z := s.nextZ
  i := @pushout.inr _ _ _ _ _ s.i (X.map (homOfLE (Nat.le_succ n))) s.hasPushout ≫ s.jj
  p := s.qq
  hi := K.C_comp (@K.C_pushout _ _ _ _ _ _ _ _ _ (@IsPushout.of_hasPushout _ _ _ _ _ _ _
    s.hasPushout) s.hi) s.jj_C
  hp := s.qq_W
  w := by
    rw [assoc, s.jj_qq]
    exact @pushout.inr_desc _ _ _ _ _ _ _ _ s.hasPushout _ _ _

noncomputable def FStage.trans {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    s.Z ⟶ s.next.Z :=
  @pushout.inl _ _ _ _ _ s.i (X.map (homOfLE (Nat.le_succ n))) s.hasPushout ≫ s.jj

theorem FStage.nat_i {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    X.map (homOfLE (Nat.le_succ n)) ≫ s.next.i = s.i ≫ s.trans := by
  have := s.hasPushout
  simp only [FStage.next, FStage.trans]
  rw [← assoc, ← assoc, pushout.condition]

theorem FStage.nat_p {X Y : ℕ ⥤ 𝒞} {α : X ⟶ Y} {n : ℕ} (s : FStage K α n) :
    s.trans ≫ s.next.p = s.p ≫ Y.map (homOfLE (Nat.le_succ n)) := by
  have := s.hasPushout
  simp only [FStage.next, FStage.trans]
  rw [assoc, s.jj_qq]
  unfold FStage.latch
  exact pushout.inl_desc _ _ _

noncomputable def fstage {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) : (n : ℕ) → FStage K α n
  | 0 => FStage.first α
  | n + 1 => (fstage α n).next

variable (K)

noncomputable def factorObj {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) : ℕ ⥤ 𝒞 :=
  Functor.ofSequence (X := fun n => (fstage (K := K) α n).Z) (fun n => (fstage α n).trans)

theorem factorObj_map {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (n : ℕ) :
    (factorObj K α).map (homOfLE (Nat.le_succ n)) = (fstage (K := K) α n).trans :=
  Functor.ofSequence_map_homOfLE_succ _ n

noncomputable def factorI {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) : X ⟶ factorObj K α :=
  NatTrans.ofSequence (fun n => (fstage (K := K) α n).i) (fun n => by
    rw [factorObj_map]
    exact (fstage (K := K) α n).nat_i)

noncomputable def factorP {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) : factorObj K α ⟶ Y :=
  NatTrans.ofSequence (fun n => (fstage (K := K) α n).p) (fun n => by
    rw [factorObj_map]
    exact (fstage (K := K) α n).nat_p)

theorem factor_reedy {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) :
    ∃ (Z : ℕ ⥤ 𝒞) (i : X ⟶ Z) (p : Z ⟶ Y), reedyC K i ∧ reedyW K p ∧ i ≫ p = α := by
  refine ⟨factorObj K α, factorI K α, factorP K α, ?_, fun n => (fstage α n).hp, ?_⟩
  · refine reedyC_of_exists K _ (fstage α 0).hi (fun n => ?_)
    have hP := (fstage (K := K) α n).hasPushout
    have hpo : IsPushout ((factorI K α).app n) (X.map (homOfLE (Nat.le_succ n)))
        (@pushout.inl _ _ _ _ _ _ _ hP) (@pushout.inr _ _ _ _ _ _ _ hP) :=
      @IsPushout.of_hasPushout _ _ _ _ _ _ _ hP
    refine ⟨_, _, _, hpo, ?_⟩
    have e : hpo.desc ((factorObj K α).map (homOfLE (Nat.le_succ n))) ((factorI K α).app (n + 1))
        ((factorI K α).naturality (homOfLE (Nat.le_succ n))).symm = (fstage α n).jj := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc, factorObj_map]
        rfl
      · rw [hpo.inr_desc]
        rfl
    rw [e]
    exact (fstage α n).jj_C
  · ext n
    exact (fstage α n).w


theorem colim_decomp_aux [HasColimitsOfShape ℕ 𝒞] {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y)
    (hl : ∀ n, K.C (α.app n)) (T : ℕ ⥤ 𝒞) (inl : ∀ n, Y.obj n ⟶ T.obj n)
    (inr : ∀ n, colimit X ⟶ T.obj n)
    (hP : ∀ n, IsPushout (α.app n) (colimit.ι X n) (inl n) (inr n))
    (hinl : ∀ n, inl n ≫ T.map (homOfLE (Nat.le_succ n)) =
      Y.map (homOfLE (Nat.le_succ n)) ≫ inl (n + 1))
    (hinr : ∀ n, inr n ≫ T.map (homOfLE (Nat.le_succ n)) = inr (n + 1)) :
    ∃ (T : ℕ ⥤ 𝒞) (l0 : Y.obj 0 ⟶ T.obj 0) (a : colimit X ⟶ T.obj 0)
      (e : colimit T ⟶ colimit Y),
      IsIso e ∧ IsPushout (α.app 0) (colimit.ι X 0) l0 a ∧
      colim.map α = a ≫ colimit.ι T 0 ≫ e ∧
      ∀ n : ℕ, ∃ (A : 𝒞) (aY : Y.obj n ⟶ A) (aX : X.obj (n + 1) ⟶ A)
        (hA : IsPushout (α.app n) (X.map (homOfLE (Nat.le_succ n))) aY aX)
        (g : A ⟶ T.obj n) (k : Y.obj (n + 1) ⟶ T.obj (n + 1)),
        IsPushout (hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
          (α.naturality (homOfLE (Nat.le_succ n))).symm) g k
          (T.map (homOfLE (Nat.le_succ n))) := by
  -- cocone on T with apex colimit Y
  let c : ∀ n, T.obj n ⟶ colimit Y := fun n =>
    (hP n).desc (colimit.ι Y n) (colim.map α) (by simp)
  have hc : ∀ n, T.map (homOfLE (n.le_add_right 1)) ≫ c (n + 1) =
      c n ≫ ((Functor.const ℕ).obj (colimit Y)).map (homOfLE (n.le_add_right 1)) := by
    intro n
    rw [Functor.const_obj_map, comp_id]
    apply (hP n).hom_ext
    · rw [reassoc_of% (hinl n), (hP (n + 1)).inl_desc, (hP n).inl_desc, colimit.w]
    · rw [reassoc_of% (hinr n), (hP (n + 1)).inr_desc, (hP n).inr_desc]
  let cc : Cocone T := ⟨colimit Y, NatTrans.ofSequence c hc⟩
  -- cocone on Y with apex colimit T
  have hd : ∀ n, Y.map (homOfLE (n.le_add_right 1)) ≫ (inl (n + 1) ≫ colimit.ι T (n + 1)) =
      (inl n ≫ colimit.ι T n) ≫
        ((Functor.const ℕ).obj (colimit T)).map (homOfLE (n.le_add_right 1)) := by
    intro n
    rw [Functor.const_obj_map, comp_id, ← assoc, ← hinl n, assoc, colimit.w]
  let dd : Cocone Y := ⟨colimit T, NatTrans.ofSequence (fun n => inl n ≫ colimit.ι T n) hd⟩
  let e : colimit T ⟶ colimit Y := colimit.desc T cc
  let f : colimit Y ⟶ colimit T := colimit.desc Y dd
  have he : ∀ n, colimit.ι T n ≫ e = c n := fun n => colimit.ι_desc cc n
  have hf : ∀ n, colimit.ι Y n ≫ f = inl n ≫ colimit.ι T n := fun n => colimit.ι_desc dd n
  have hinrT : ∀ n, inr n ≫ colimit.ι T n = inr 0 ≫ colimit.ι T 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← hinr n, assoc, colimit.w]
  have hfe : f ≫ e = 𝟙 _ := by
    apply colimit.hom_ext
    intro n
    rw [reassoc_of% (hf n), he, (hP n).inl_desc, comp_id]
  have hef : e ≫ f = 𝟙 _ := by
    apply colimit.hom_ext
    intro n
    rw [reassoc_of% (he n), comp_id]
    apply (hP n).hom_ext
    · rw [(hP n).inl_desc_assoc, hf]
    · rw [(hP n).inr_desc_assoc, hinrT]
      apply colimit.hom_ext
      intro k
      rw [colimit.ι_map_assoc, hf, (hP k).w_assoc, hinrT]
  refine ⟨T, inl 0, inr 0, e, ⟨⟨f, hef, hfe⟩⟩, hP 0, ?_, fun n => ?_⟩
  · rw [he]
    exact ((hP 0).inr_desc _ _ _).symm
  · haveI := K.hasPushout_of_C (X.map (homOfLE (Nat.le_succ n))) (hl n)
    have hA := IsPushout.of_hasPushout (α.app n) (X.map (homOfLE (Nat.le_succ n)))
    refine ⟨_, _, _, hA, ?_⟩
    have hwu : α.app n ≫ inl n = X.map (homOfLE (Nat.le_succ n)) ≫
        colimit.ι X (n + 1) ≫ inr n := by
      rw [(hP n).w, ← assoc, colimit.w]
    set u := hA.desc (inl n) (colimit.ι X (n + 1) ≫ inr n) hwu with hu
    have big1 : IsPushout (α.app n) (X.map (homOfLE (Nat.le_succ n)) ≫ colimit.ι X (n + 1))
        (pushout.inl (α.app n) (X.map (homOfLE (Nat.le_succ n))) ≫ u) (inr n) := by
      rw [hA.inl_desc, colimit.w]
      exact hP n
    have step1 := big1.of_top (hA.inr_desc _ _ _) hA
    have big2 : IsPushout
        (pushout.inr (α.app n) (X.map (homOfLE (Nat.le_succ n))) ≫
          hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
            (α.naturality (homOfLE (Nat.le_succ n))).symm)
        (colimit.ι X (n + 1)) (inl (n + 1)) (inr n ≫ T.map (homOfLE (Nat.le_succ n))) := by
      rw [hA.inr_desc, hinr]
      exact hP (n + 1)
    have sq : hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
          (α.naturality (homOfLE (Nat.le_succ n))).symm ≫ inl (n + 1) =
        u ≫ T.map (homOfLE (Nat.le_succ n)) := by
      apply hA.hom_ext
      · rw [hA.inl_desc_assoc, hA.inl_desc_assoc, hinl]
      · rw [hA.inr_desc_assoc, hA.inr_desc_assoc, assoc, hinr, (hP (n + 1)).w]
    exact ⟨u, inl (n + 1), big2.of_left sq step1⟩

theorem colim_decomp [HasColimitsOfShape ℕ 𝒞] {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y)
    (hl : ∀ n, K.C (α.app n)) :
    ∃ (T : ℕ ⥤ 𝒞) (l0 : Y.obj 0 ⟶ T.obj 0) (a : colimit X ⟶ T.obj 0)
      (e : colimit T ⟶ colimit Y),
      IsIso e ∧ IsPushout (α.app 0) (colimit.ι X 0) l0 a ∧
      colim.map α = a ≫ colimit.ι T 0 ≫ e ∧
      ∀ n : ℕ, ∃ (A : 𝒞) (aY : Y.obj n ⟶ A) (aX : X.obj (n + 1) ⟶ A)
        (hA : IsPushout (α.app n) (X.map (homOfLE (Nat.le_succ n))) aY aX)
        (g : A ⟶ T.obj n) (k : Y.obj (n + 1) ⟶ T.obj (n + 1)),
        IsPushout (hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
          (α.naturality (homOfLE (Nat.le_succ n))).symm) g k
          (T.map (homOfLE (Nat.le_succ n))) := by
  have hex : ∀ n, ∃ (P : 𝒞) (inl : Y.obj n ⟶ P) (inr : colimit X ⟶ P),
      IsPushout (α.app n) (colimit.ι X n) inl inr := fun n => by
    haveI := K.hasPushout_of_C (colimit.ι X n) (hl n)
    exact ⟨_, _, _, IsPushout.of_hasPushout _ _⟩
  choose P inl inr hP using hex
  have hw : ∀ n, α.app n ≫ Y.map (homOfLE (Nat.le_succ n)) ≫ inl (n + 1) =
      colimit.ι X n ≫ inr (n + 1) := fun n => by
    rw [← assoc, ← α.naturality, assoc, (hP (n + 1)).w, ← assoc, colimit.w X]
  let t : ∀ n, P n ⟶ P (n + 1) := fun n =>
    (hP n).desc (Y.map (homOfLE (Nat.le_succ n)) ≫ inl (n + 1)) (inr (n + 1)) (hw n)
  have hTmap : ∀ n, (Functor.ofSequence t).map (homOfLE (Nat.le_succ n)) = t n := fun n =>
    Functor.ofSequence_map_homOfLE_succ t n
  exact colim_decomp_aux K α hl (Functor.ofSequence t) inl inr hP
    (fun n => by rw [hTmap]; exact (hP n).inl_desc _ _ _)
    (fun n => by rw [hTmap]; exact (hP n).inr_desc _ _ _)


theorem colim_C [HasColimitsOfShape ℕ 𝒞] (hC : ClosedUnderSeqColim K.C) {X Y : ℕ ⥤ 𝒞}
    (α : X ⟶ Y) (hα : reedyC K α) : K.C (colim.map α) := by
  obtain ⟨T, l0, a, e, he, h0, heq, hn⟩ := colim_decomp K α (levelwise K α hα)
  haveI := he
  rw [heq]
  refine K.C_comp (K.C_pushout h0 hα.1) (C_compIso K e (hC T (fun n => ?_)))
  obtain ⟨A, aY, aX, hA, g, k, hpo⟩ := hn n
  exact K.C_pushout hpo (hα.2 n _ _ _ hA)

theorem colim_CW [HasColimitsOfShape ℕ 𝒞] (hCW : ClosedUnderSeqColim (K.C ⊓ K.W))
    {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (hα : reedyC K α) (hW : reedyW K α) :
    K.C (colim.map α) ∧ K.W (colim.map α) := by
  have hl := levelwise K α hα
  obtain ⟨T, l0, a, e, he, h0, heq, hn⟩ := colim_decomp K α hl
  haveI := he
  have hT := hCW T (fun n => by
    obtain ⟨A, aY, aX, hA, g, k, hpo⟩ := hn n
    have hLC := hα.2 n _ _ _ hA
    have haX : K.W aX := K.CW_pushout hA (hl n) (hW n)
    have hLW : K.W (hA.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
        (α.naturality (homOfLE (Nat.le_succ n))).symm) := by
      refine W_of_precomp K aX _ haX ?_
      rw [hA.inr_desc]
      exact hW (n + 1)
    exact (MorphismProperty.inf_iff _ _ _).2 ⟨K.C_pushout hpo hLC, K.CW_pushout hpo hLC hLW⟩)
  rw [MorphismProperty.inf_iff] at hT
  rw [heq]
  refine ⟨K.C_comp (K.C_pushout h0 hα.1) (C_compIso K e hT.1), ?_⟩
  exact W_comp K (K.CW_pushout h0 (hl 0) (hW 0)) (W_comp K hT.2 (K.iso_mem_W e))

theorem colim_kenBrown [HasColimitsOfShape ℕ 𝒞] (hCW : ClosedUnderSeqColim (K.C ⊓ K.W))
    {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (hX : isReedyCofibrant K X) (hY : isReedyCofibrant K Y)
    (hα : reedyW K α) : K.W (colim.map α) := by
  let _ := K.hasInitial
  have hI : IsInitial (⊥_ (ℕ ⥤ 𝒞)) := initialIsInitial
  have hIX := (initial_iff K _ hI X).1 hX
  have hIY := (initial_iff K _ hI Y).1 hY
  haveI := hasPushout_functor K (hI.to X) (hI.to Y) (levelwise K _ hIX)
  have hpo := IsPushout.of_hasPushout (hI.to X) (hI.to Y)
  have hjY := reedyC_pushout K hpo hIX
  have hjX := reedyC_pushout K hpo.flip hIY
  obtain ⟨Z, i, p, hi, hp, hip⟩ := factor_reedy K
    (pushout.desc α (𝟙 Y) (hI.hom_ext _ _) : pushout (hI.to X) (hI.to Y) ⟶ Y)
  have hXW : reedyW K (pushout.inl (hI.to X) (hI.to Y) ≫ i) := fun n =>
    W_of_postcomp K _ (p.app n) (hp n) (by
      rw [← NatTrans.comp_app, assoc, hip, pushout.inl_desc]
      exact hα n)
  have hYW : reedyW K (pushout.inr (hI.to X) (hI.to Y) ≫ i) := fun n =>
    W_of_postcomp K _ (p.app n) (hp n) (by
      rw [← NatTrans.comp_app, assoc, hip, pushout.inr_desc]
      exact K.iso_mem_W _)
  have h1 := (colim_CW K hCW _ (reedyC_comp K _ _ hjX hi) hXW).2
  have h2 := (colim_CW K hCW _ (reedyC_comp K _ _ hjY hi) hYW).2
  have h3 : K.W (colim.map p) := by
    refine W_of_precomp K _ _ h2 ?_
    rw [← Functor.map_comp, assoc, hip, pushout.inr_desc]
    exact K.iso_mem_W _
  have e : α = (pushout.inl (hI.to X) (hI.to Y) ≫ i) ≫ p := by
    rw [assoc, hip, pushout.inl_desc]
  rw [e, Functor.map_comp]
  exact W_comp K h1 h3

theorem part4 [HasColimitsOfShape ℕ 𝒞] (hC : ClosedUnderSeqColim K.C)
    (hCW : ClosedUnderSeqColim (K.C ⊓ K.W)) :
    Functor.IsLeftAdjoint (colim (J := ℕ) (C := 𝒞)) ∧
      (∀ {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y), reedyC K α → K.C (colim.map α)) ∧
      (∀ {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y), reedyC K α → reedyW K α →
        K.C (colim.map α) ∧ K.W (colim.map α)) ∧
      (∀ {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y), isReedyCofibrant K X → isReedyCofibrant K Y →
        reedyW K α → K.W (colim.map α)) :=
  ⟨⟨_, ⟨colimConstAdj⟩⟩, fun α hα => colim_C K hC α hα, fun α hα hW => colim_CW K hCW α hα hW,
    fun α hX hY hW => colim_kenBrown K hCW α hX hY hW⟩


theorem reedyCofibrant_of_reedyC {Z P : ℕ ⥤ 𝒞} (hZ : isReedyCofibrant K Z) (j : Z ⟶ P)
    (hj : reedyC K j) : isReedyCofibrant K P := by
  let _ := K.hasInitial
  have hI : IsInitial (⊥_ (ℕ ⥤ 𝒞)) := initialIsInitial
  rw [initial_iff K _ hI P]
  have e : hI.to P = hI.to Z ≫ j := hI.hom_ext _ _
  rw [e]
  exact reedyC_comp K _ _ ((initial_iff K _ hI Z).1 hZ) hj

theorem fs_isPushout_of_amb {X Y Z P : (isReedyCofibrant K).FullSubcategory}
    {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (h : IsPushout α.hom β.hom inl.hom inr.hom) : IsPushout α β inl inr :=
  IsPushout.of_map_of_faithful (ObjectProperty.ι _) h

theorem fs_pushout_exists {X Y Z : (isReedyCofibrant K).FullSubcategory}
    (α : X ⟶ Y) (β : X ⟶ Z) (hα : reedyC K α.hom) :
    ∃ (P : (isReedyCofibrant K).FullSubcategory) (inl : Y ⟶ P) (inr : Z ⟶ P),
      IsPushout α β inl inr ∧ IsPushout α.hom β.hom inl.hom inr.hom := by
  haveI := hasPushout_functor K α.hom β.hom (levelwise K _ hα)
  have hpo := IsPushout.of_hasPushout α.hom β.hom
  have hPc := reedyCofibrant_of_reedyC K Z.property _ (reedyC_pushout K hpo hα)
  let P : (isReedyCofibrant K).FullSubcategory := ⟨pushout α.hom β.hom, hPc⟩
  let inl : Y ⟶ P := ObjectProperty.homMk (pushout.inl α.hom β.hom)
  let inr : Z ⟶ P := ObjectProperty.homMk (pushout.inr α.hom β.hom)
  exact ⟨P, inl, inr, fs_isPushout_of_amb K hpo, hpo⟩

theorem fs_amb {X Y Z P : (isReedyCofibrant K).FullSubcategory}
    {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (h : IsPushout α β inl inr) (hα : reedyC K α.hom) :
    IsPushout α.hom β.hom inl.hom inr.hom := by
  obtain ⟨P', inl', inr', h', ha'⟩ := fs_pushout_exists K α β hα
  let e := h'.isoIsPushout _ _ h
  refine ha'.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) ((ObjectProperty.ι _).mapIso e)
    (by simp) (by simp) ?_ ?_
  · have := congrArg InducedCategory.Hom.hom (h'.inl_isoIsPushout_hom _ _ h)
    rw [Iso.refl_hom, id_comp]
    exact this
  · have := congrArg InducedCategory.Hom.hom (h'.inr_isoIsPushout_hom _ _ h)
    rw [Iso.refl_hom, id_comp]
    exact this

theorem bot_reedyCofibrant [HasInitial (ℕ ⥤ 𝒞)] : isReedyCofibrant K (⊥_ (ℕ ⥤ 𝒞)) := by
  have hI : IsInitial (⊥_ (ℕ ⥤ 𝒞)) := initialIsInitial
  rw [initial_iff K _ hI]
  have e : hI.to (⊥_ (ℕ ⥤ 𝒞)) = 𝟙 _ := hI.hom_ext _ _
  rw [e]
  exact reedyC_of_isIso K _

theorem fs_hasInitial : HasInitial (isReedyCofibrant K).FullSubcategory := by
  let _ := K.hasInitial
  have hI : IsInitial (⊥_ (ℕ ⥤ 𝒞)) := initialIsInitial
  let I0 : (isReedyCofibrant K).FullSubcategory := ⟨⊥_ (ℕ ⥤ 𝒞), bot_reedyCofibrant K⟩
  have hI0 : IsInitial I0 := IsInitial.isInitialOfObj (ObjectProperty.ι _) I0 hI
  exact hI0.hasInitial

theorem fs_initial_C (X : (isReedyCofibrant K).FullSubcategory) :
    reedyC K (@initial.to _ _ (fs_hasInitial K) X).hom := by
  let _ := K.hasInitial
  have hI : IsInitial (⊥_ (ℕ ⥤ 𝒞)) := initialIsInitial
  let I0 : (isReedyCofibrant K).FullSubcategory := ⟨⊥_ (ℕ ⥤ 𝒞), bot_reedyCofibrant K⟩
  have hI0 : IsInitial I0 := IsInitial.isInitialOfObj (ObjectProperty.ι _) I0 hI
  let _ := fs_hasInitial K
  have hJ : IsInitial (⊥_ (isReedyCofibrant K).FullSubcategory).obj :=
    hI.ofIso ((ObjectProperty.ι _).mapIso (initialIsoIsInitial hI0)).symm
  have e : (initial.to X).hom = hJ.to X.obj := hJ.hom_ext _ _
  rw [e]
  exact (initial_iff K _ hJ X.obj).1 X.property

noncomputable def fsCat : CofibrationCategory (isReedyCofibrant K).FullSubcategory where
  W := fun _ _ α => reedyW K α.hom
  C := fun _ _ α => reedyC K α.hom
  iso_mem_W := fun f _ n => K.iso_mem_W (f.hom.app n)
  iso_mem_C := fun f _ => reedyC_of_isIso K f.hom
  W_two_out_of_three :=
    { comp_mem := fun f g hf hg n => W_comp K (hf n) (hg n)
      of_postcomp := fun f g hg hfg n => W_of_postcomp K _ _ (hg n) (hfg n)
      of_precomp := fun f g hf hfg n => W_of_precomp K _ _ (hf n) (hfg n) }
  C_comp := fun hf hg => reedyC_comp K _ _ hf hg
  hasInitial := fs_hasInitial K
  initial_C := fun X => fs_initial_C K X
  hasPushout_of_C := fun {X Y Z f} g hf => by
    obtain ⟨P, inl, inr, h, _⟩ := fs_pushout_exists K f g hf
    exact h.hasPushout
  C_pushout := fun h hf => reedyC_pushout K (fs_amb K h hf) hf
  CW_pushout := fun h hf hw => reedyW_pushout K (fs_amb K h hf) hf hw
  factor := fun {X Y} f => by
    obtain ⟨Z, i, p, hi, hp, hip⟩ := factor_reedy K f.hom
    refine ⟨⟨Z, reedyCofibrant_of_reedyC K X.property i hi⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk p, hi, hp, ?_⟩
    ext1
    exact hip

end X152W4

theorem OMA.solution : type_of% @OMA.S_mo_480282.main :=
  ⟨fun K => ⟨X152W4.levelwise K, X152W4.initial_iff K,
      ⟨X152W4.fsCat K, fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩,
    fun K => ⟨fun β hα => X152W4.hasPushout_functor K _ β (X152W4.levelwise K _ hα),
      fun h hα => X152W4.reedyC_pushout K h hα,
      fun h hα hW => X152W4.reedyW_pushout K h hα hW, X152W4.factor_reedy K⟩,
    fun K _ hC hCW => X152W4.part4 K hC hCW⟩
