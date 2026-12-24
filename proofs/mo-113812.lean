import OMAStatements.S_mo_113812
import Mathlib

-- Problem: mo-113812
-- Upstream: https://mathoverflow.net/questions/113812
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits TopologicalSpace OMA.S_mo_113812

namespace OMA.P113812

section Univ

variable {A : Type 1} [Category.{0} A] [Abelian A] {B : Type 1} [Category.{0} B] [Abelian B]

noncomputable abbrev ses {X M : A} (i : X ⟶ M) : ShortComplex A :=
  ShortComplex.mk i (cokernel.π i) (cokernel.condition i)

lemma ses_exact {X M : A} (i : X ⟶ M) [Mono i] : (ses i).ShortExact :=
  { exact := ShortComplex.exact_cokernel i
    mono_f := by dsimp; infer_instance
    epi_g := by dsimp; infer_instance }

lemma epi_delta (T : CohomologicalDeltaFunctor A B) (n : ℕ) (E : ShortComplex A)
    (hE : E.ShortExact) (h : (T.obj (n + 1)).map E.f = 0) : Epi (T.δ n E hE) :=
  (ShortComplex.exact_iff_epi _ h).1 (T.exact_right n E hE)

lemma exists_desc (T S : CohomologicalDeltaFunctor A B) (n : ℕ) (η : T.obj n ⟶ S.obj n)
    (E : ShortComplex A) (hE : E.ShortExact) (h : (T.obj (n + 1)).map E.f = 0) :
    ∃ a : (T.obj (n + 1)).obj E.X₁ ⟶ (S.obj (n + 1)).obj E.X₁,
      T.δ n E hE ≫ a = η.app E.X₃ ≫ S.δ n E hE := by
  have hep : Epi (T.δ n E hE) := epi_delta T n E hE h
  have hex := T.exact_left n E hE
  haveI : Epi (ShortComplex.mk ((T.obj n).map E.g) (T.δ n E hE) (T.zero_left n E hE)).g := hep
  have hk : (T.obj n).map E.g ≫ (η.app E.X₃ ≫ S.δ n E hE) = 0 := by
    rw [← Category.assoc, η.naturality, Category.assoc, S.zero_left, comp_zero]
  exact ⟨hex.desc _ hk, hex.g_desc _ hk⟩

lemma key (T S : CohomologicalDeltaFunctor A B) (n : ℕ) (η : T.obj n ⟶ S.obj n)
    {Y N : A} (j : Y ⟶ N) [Mono j] (hj : (T.obj (n + 1)).map j = 0)
    (a : (T.obj (n + 1)).obj Y ⟶ (S.obj (n + 1)).obj Y)
    (ha : T.δ n (ses j) (ses_exact j) ≫ a = η.app (cokernel j) ≫ S.δ n (ses j) (ses_exact j))
    (E : ShortComplex A) (hE : E.ShortExact) (f : E.X₁ ⟶ Y) :
    T.δ n E hE ≫ (T.obj (n + 1)).map f ≫ a =
      η.app E.X₃ ≫ S.δ n E hE ≫ (S.obj (n + 1)).map f := by
  haveI := hE.mono_f
  haveI := hE.epi_g
  let k : Y ⟶ pushout E.f (f ≫ j) := j ≫ pushout.inr E.f (f ≫ j)
  have hfk : f ≫ k = E.f ≫ pushout.inl E.f (f ≫ j) := by
    rw [pushout.condition, Category.assoc]
  haveI : Mono k := mono_comp _ _
  have hk : (T.obj (n + 1)).map k = 0 := by
    rw [Functor.map_comp, hj, zero_comp]
  obtain ⟨b, hb⟩ := exists_desc T S n η (ses k) (ses_exact k) hk
  have hz : E.f ≫ (pushout.inl E.f (f ≫ j) ≫ cokernel.π k) = 0 := by
    rw [← Category.assoc, ← hfk, Category.assoc, cokernel.condition, comp_zero]
  let φ : E ⟶ ses k :=
    { τ₁ := f
      τ₂ := pushout.inl E.f (f ≫ j)
      τ₃ := hE.exact.desc _ hz
      comm₁₂ := hfk
      comm₂₃ := (hE.exact.g_desc _ hz).symm }
  let ψ : ses j ⟶ ses k :=
    { τ₁ := 𝟙 Y
      τ₂ := pushout.inr E.f (f ≫ j)
      τ₃ := cokernel.desc j (pushout.inr E.f (f ≫ j) ≫ cokernel.π k)
        (by rw [← Category.assoc]; exact cokernel.condition k)
      comm₁₂ := Category.id_comp _
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  have gen : ∀ (D : ShortComplex A) (hD : D.ShortExact) (θ : D ⟶ ses k),
      T.δ n D hD ≫ (T.obj (n + 1)).map θ.τ₁ ≫ b =
        η.app D.X₃ ≫ S.δ n D hD ≫ (S.obj (n + 1)).map θ.τ₁ := by
    intro D hD θ
    rw [← Category.assoc, ← T.δ_natural n hD (ses_exact k) θ, Category.assoc, hb,
      ← Category.assoc, η.naturality, Category.assoc, S.δ_natural n hD (ses_exact k) θ]
  have hab : a = b := by
    haveI := epi_delta T n (ses j) (ses_exact j) hj
    have h2 := gen _ (ses_exact j) ψ
    have e1 : (T.obj (n + 1)).map ψ.τ₁ = 𝟙 _ := (T.obj (n + 1)).map_id Y
    have e2 : (S.obj (n + 1)).map ψ.τ₁ = 𝟙 _ := (S.obj (n + 1)).map_id Y
    rw [e1, e2] at h2
    rw [← cancel_epi (T.δ n (ses j) (ses_exact j)), ha]
    refine Eq.trans ?_ (h2.symm.trans ?_)
    · exact congrArg (η.app (cokernel j) ≫ ·) (Category.comp_id _).symm
    · exact congrArg (T.δ n (ses j) (ses_exact j) ≫ ·) (Category.id_comp _)
  rw [hab]
  exact gen E hE φ

lemma step (T S : CohomologicalDeltaFunctor A B) (hT : IsEffaceable T) (n : ℕ)
    (η : T.obj n ⟶ S.obj n) :
    ∃ θ : T.obj (n + 1) ⟶ S.obj (n + 1), ∀ (E : ShortComplex A) (hE : E.ShortExact),
      η.app E.X₃ ≫ S.δ n E hE = T.δ n E hE ≫ θ.app E.X₁ := by
  choose M i hi h0 using hT n
  have hd : ∀ X, ∃ a : (T.obj (n + 1)).obj X ⟶ (S.obj (n + 1)).obj X,
      T.δ n (ses (i X)) (ses_exact (i X)) ≫ a =
        η.app (cokernel (i X)) ≫ S.δ n (ses (i X)) (ses_exact (i X)) :=
    fun X => exists_desc T S n η (ses (i X)) (ses_exact (i X)) (h0 X)
  choose a ha using hd
  refine ⟨{ app := a, naturality := ?_ }, ?_⟩
  · intro X Y f
    haveI := epi_delta T n (ses (i X)) (ses_exact (i X)) (h0 X)
    rw [← cancel_epi (T.δ n (ses (i X)) (ses_exact (i X)))]
    refine (key T S n η (i Y) (h0 Y) (a Y) (ha Y) (ses (i X)) (ses_exact (i X)) f).trans ?_
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (S.obj (n + 1)).map f) (ha X).symm
  · intro E hE
    have := key T S n η (i E.X₁) (h0 _) (a _) (ha _) E hE (𝟙 _)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id] at this
    exact this.symm

lemma mor_ext {T S : CohomologicalDeltaFunctor A B} {f g : DeltaFunctorMorphism T S}
    (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g
  congr
  exact funext h

lemma uniq {T S : CohomologicalDeltaFunctor A B} (hT : IsEffaceable T)
    (f g : DeltaFunctorMorphism T S) (h : f.app 0 = g.app 0) : f = g := by
  apply mor_ext
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    ext X
    obtain ⟨M, i, hi, h0⟩ := hT n X
    haveI := epi_delta T n (ses i) (ses_exact i) h0
    have h1 := f.comm_δ n (ses i) (ses_exact i)
    have h2 := g.comm_δ n (ses i) (ses_exact i)
    rw [ih] at h1
    exact (cancel_epi (T.δ n (ses i) (ses_exact i))).1 (h1.symm.trans h2)

theorem univ (T S : CohomologicalDeltaFunctor A B) (hT : IsEffaceable T)
    (η₀ : T.obj 0 ⟶ S.obj 0) : ∃! (η : DeltaFunctorMorphism T S), η.app 0 = η₀ := by
  choose st hst using step T S hT
  let η : ∀ n, T.obj n ⟶ S.obj n := fun n => Nat.rec η₀ (fun n x => st n x) n
  refine ⟨⟨η, fun n E hE => hst n (η n) E hE⟩, rfl, ?_⟩
  intro g hg
  exact uniq hT _ _ hg

def idMor (T : CohomologicalDeltaFunctor A B) : DeltaFunctorMorphism T T :=
  ⟨fun n => 𝟙 _, fun n E hE => by
    rw [NatTrans.id_app, NatTrans.id_app, Category.id_comp, Category.comp_id]⟩

def compMor {T S R : CohomologicalDeltaFunctor A B} (f : DeltaFunctorMorphism T S)
    (g : DeltaFunctorMorphism S R) : DeltaFunctorMorphism T R :=
  ⟨fun n => f.app n ≫ g.app n, fun n E hE => by
    rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, g.comm_δ, ← Category.assoc,
      f.comm_δ, Category.assoc]⟩

theorem uniqIso (T S : CohomologicalDeltaFunctor A B) (hT : IsEffaceable T) (hS : IsEffaceable S)
    (R : A ⥤ B) (eT : T.obj 0 ≅ R) (eS : S.obj 0 ≅ R) :
    ∃! (e : DeltaFunctorIso T S),
      e.hom.app 0 = eT.hom ≫ eS.inv ∧ e.inv.app 0 = eS.hom ≫ eT.inv := by
  obtain ⟨f, hf, -⟩ := univ T S hT (eT.hom ≫ eS.inv)
  obtain ⟨g, hg, -⟩ := univ S T hS (eS.hom ≫ eT.inv)
  have h1 : compMor f g = idMor T := uniq hT _ _ (by
    change f.app 0 ≫ g.app 0 = 𝟙 _
    rw [hf, hg]; simp)
  have h2 : compMor g f = idMor S := uniq hS _ _ (by
    change g.app 0 ≫ f.app 0 = 𝟙 _
    rw [hf, hg]; simp)
  refine ⟨⟨f, g, fun n => congrArg (fun m => m.app n) h1,
    fun n => congrArg (fun m => m.app n) h2⟩, ⟨hf, hg⟩, ?_⟩
  rintro ⟨f', g', _, _⟩ ⟨hf', hg'⟩
  have e1 : f' = f := uniq hT _ _ (hf'.trans hf.symm)
  have e2 : g' = g := uniq hS _ _ (hg'.trans hg.symm)
  subst e1 e2
  rfl

/-! Sums and shifts -/

noncomputable def sumF (F G : A ⥤ B) : A ⥤ B where
  obj X := F.obj X ⊞ G.obj X
  map f := biprod.map (F.map f) (G.map f)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

lemma sum_exact {X₁ X₂ X₃ Y₁ Y₂ Y₃ : B} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃}
    (w : f ≫ g = 0) (w' : f' ≫ g' = 0) (h : (ShortComplex.mk f g w).Exact)
    (h' : (ShortComplex.mk f' g' w').Exact)
    (W : biprod.map f f' ≫ biprod.map g g' = 0) :
    (ShortComplex.mk (biprod.map f f') (biprod.map g g') W).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements] at h h' ⊢
  intro P x hx
  dsimp at x hx h h'
  have hx1 : (x ≫ biprod.fst) ≫ g = 0 := by
    have := congrArg (· ≫ biprod.fst) hx
    simpa using this
  have hx2 : (x ≫ biprod.snd) ≫ g' = 0 := by
    have := congrArg (· ≫ biprod.snd) hx
    simpa using this
  obtain ⟨P1, p1, hp1, y1, hy1⟩ := h _ hx1
  obtain ⟨P2, p2, hp2, y2, hy2⟩ := h' (p1 ≫ x ≫ biprod.snd) (by
    rw [Category.assoc, hx2, comp_zero])
  refine ⟨P2, p2 ≫ p1, epi_comp _ _, biprod.lift (p2 ≫ y1) y2, ?_⟩
  dsimp
  ext
  · simp [hy1]
  · simpa using hy2

lemma map_zero' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : B} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃}
    (w : f ≫ g = 0) (w' : f' ≫ g' = 0) : biprod.map f f' ≫ biprod.map g g' = 0 := by
  ext <;> simp [w, w']

noncomputable def isoZ (P Z : B) (hZ : IsZero Z) : P ⊞ Z ≅ P where
  hom := biprod.fst
  inv := biprod.lift (𝟙 _) 0
  hom_inv_id := by
    apply biprod.hom_ext
    · simp
    · exact hZ.eq_of_tgt _ _
  inv_hom_id := by simp

noncomputable def sumT (T S : CohomologicalDeltaFunctor A B) : CohomologicalDeltaFunctor A B where
  obj n := sumF (T.obj n) (S.obj n)
  additive n := by
    haveI := T.additive n
    haveI := S.additive n
    constructor
    intro X Y f g
    change biprod.map ((T.obj n).map (f + g)) ((S.obj n).map (f + g)) =
      biprod.map ((T.obj n).map f) ((S.obj n).map f) +
        biprod.map ((T.obj n).map g) ((S.obj n).map g)
    ext <;> simp [Functor.map_add]
  δ n E hE := biprod.map (T.δ n E hE) (S.δ n E hE)
  δ_natural n E₁ E₂ h₁ h₂ φ := by
    have e1 := T.δ_natural n h₁ h₂ φ
    have e2 := S.δ_natural n h₁ h₂ φ
    dsimp [sumF]
    ext <;> simp [e1, e2]
  exact_mid n E hE := by
    haveI := T.additive n
    haveI := S.additive n
    exact sum_exact _ _ (T.exact_mid n E hE) (S.exact_mid n E hE) _
  zero_left n E hE := map_zero' (T.zero_left n E hE) (S.zero_left n E hE)
  exact_left n E hE := sum_exact _ _ (T.exact_left n E hE) (S.exact_left n E hE) _
  zero_right n E hE := map_zero' (T.zero_right n E hE) (S.zero_right n E hE)
  exact_right n E hE := sum_exact _ _ (T.exact_right n E hE) (S.exact_right n E hE) _

open ZeroObject in
noncomputable def zF : A ⥤ B := (Functor.const A).obj 0

lemma zF_zero (X : A) : IsZero ((zF : A ⥤ B).obj X) := isZero_zero B

lemma zF_add : (zF : A ⥤ B).Additive := ⟨fun {X _ _ _} => (zF_zero X).eq_of_src _ _⟩

noncomputable def shObj (T : CohomologicalDeltaFunctor A B) : ℕ → A ⥤ B
  | 0 => zF
  | n + 1 => T.obj n

noncomputable def shδ (T : CohomologicalDeltaFunctor A B) : ∀ (n : ℕ) (E : ShortComplex A),
    E.ShortExact → ((shObj T n).obj E.X₃ ⟶ (shObj T (n + 1)).obj E.X₁)
  | 0, _, _ => 0
  | n + 1, E, hE => T.δ n E hE

lemma sh_add (T : CohomologicalDeltaFunctor A B) : ∀ n, (shObj T n).Additive
  | 0 => zF_add
  | n + 1 => T.additive n

noncomputable def shift (T : CohomologicalDeltaFunctor A B)
    (hm : ∀ {X Y : A} (i : X ⟶ Y), Mono i → Mono ((T.obj 0).map i)) :
    CohomologicalDeltaFunctor A B where
  obj := shObj T
  additive := sh_add T
  δ := shδ T
  δ_natural n E₁ E₂ h₁ h₂ φ := by
    cases n with
    | zero => exact (zF_zero (A := A) (B := B) _).eq_of_src _ _
    | succ n => exact T.δ_natural n h₁ h₂ φ
  exact_mid n E hE := by
    cases n with
    | zero => exact ShortComplex.exact_of_isZero_X₂ _ (zF_zero (A := A) (B := B) E.X₂)
    | succ n => exact T.exact_mid n E hE
  zero_left n E hE := by
    cases n with
    | zero => exact (zF_zero (A := A) (B := B) _).eq_of_src _ _
    | succ n => exact T.zero_left n E hE
  exact_left n E hE := by
    cases n with
    | zero => exact ShortComplex.exact_of_isZero_X₂ _ (zF_zero (A := A) (B := B) E.X₃)
    | succ n => exact T.exact_left n E hE
  zero_right n E hE := by
    cases n with
    | zero => exact (zF_zero (A := A) (B := B) _).eq_of_src _ _
    | succ n => exact T.zero_right n E hE
  exact_right n E hE := by
    cases n with
    | zero => exact (ShortComplex.exact_iff_mono _ rfl).2 (hm E.f hE.mono_f)
    | succ n => exact T.exact_right n E hE

noncomputable def sumZ (F : A ⥤ B) : sumF F zF ≅ F :=
  NatIso.ofComponents (fun X => isoZ (F.obj X) (zF.obj X) (zF_zero X))
    (fun f => biprod.map_fst (F.map f) (zF.map f))

lemma eff_of_iso {T S : CohomologicalDeltaFunctor A B} (e : DeltaFunctorIso S T)
    (hT : IsEffaceable T) : IsEffaceable S := by
  intro n X
  obtain ⟨M, i, hi, h0⟩ := hT n X
  refine ⟨M, i, hi, ?_⟩
  have h1 := congrArg (fun t => NatTrans.app t M) (e.hom_inv_id (n + 1))
  rw [NatTrans.comp_app, NatTrans.id_app] at h1
  rw [← Category.comp_id ((S.obj (n + 1)).map i), ← h1, ← Category.assoc,
    (e.hom.app (n + 1)).naturality, h0, comp_zero, zero_comp]

theorem extra (T : CohomologicalDeltaFunctor A B)
    (hm : ∀ {X Y : A} (i : X ⟶ Y), Mono i → Mono ((T.obj 0).map i)) :
    ∃ (E : CohomologicalDeltaFunctor A B),
      Nonempty (E.obj 0 ≅ T.obj 0) ∧
      ((∃ X : A, ¬ IsZero ((T.obj 0).obj X)) →
        ¬ IsEffaceable E ∧ (IsEffaceable T → IsEmpty (DeltaFunctorIso E T))) := by
  refine ⟨sumT T (shift T hm), ⟨sumZ (T.obj 0)⟩, ?_⟩
  rintro ⟨X, hX⟩
  have hne : ¬ IsEffaceable (sumT T (shift T hm)) := by
    intro h
    obtain ⟨M, i, hi, h0⟩ := h 0 X
    have h1 : biprod.map ((T.obj 1).map i) ((T.obj 0).map i) = 0 := h0
    have h2 : (T.obj 0).map i = 0 := by
      have := congrArg (fun t => biprod.inr ≫ t ≫ biprod.snd) h1
      simpa using this
    haveI := hm i hi
    exact hX (IsZero.of_mono_eq_zero _ h2)
  exact ⟨hne, fun hT => ⟨fun e => hne (eff_of_iso e hT)⟩⟩

/-- ordinary theory from an exact functor -/
noncomputable def ordObj (F : A ⥤ B) : ℕ → A ⥤ B
  | 0 => F
  | _ + 1 => zF

noncomputable def ord (F : A ⥤ B) (hF : F.Additive)
    (hex : ∀ S : ShortComplex A, S.ShortExact → (S.map F).Exact)
    (hep : ∀ S : ShortComplex A, S.ShortExact → Epi (F.map S.g)) :
    CohomologicalDeltaFunctor A B where
  obj := ordObj F
  additive n := by
    cases n with
    | zero => exact hF
    | succ n => exact zF_add
  δ n E hE := 0
  δ_natural n E₁ E₂ h₁ h₂ φ := by rw [comp_zero, zero_comp]
  exact_mid n E hE := by
    cases n with
    | zero => exact hex E hE
    | succ n => exact ShortComplex.exact_of_isZero_X₂ _ (zF_zero (A := A) (B := B) E.X₂)
  zero_left n E hE := comp_zero
  exact_left n E hE := by
    cases n with
    | zero => exact (ShortComplex.exact_iff_epi _ rfl).2 (hep E hE)
    | succ n => exact ShortComplex.exact_of_isZero_X₂ _ (zF_zero (A := A) (B := B) E.X₃)
  zero_right n E hE := zero_comp
  exact_right n E hE := ShortComplex.exact_of_isZero_X₂ _ (zF_zero (A := A) (B := B) E.X₁)

end Univ

/-! Sheaves -/

lemma app_mono {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (i : F ⟶ G) (hi : Mono i)
    (U : (Opens X)ᵒᵖ) : Mono (i.hom.app U) := by
  have h : Mono ((TopCat.Sheaf.forget AddCommGrpCat.{0} X).map i) := inferInstance
  exact (NatTrans.mono_iff_mono_app _).1 h U

lemma rel_add (X : TopCat.{0}) (U : Opens X) : (relSections X U).Additive := by
  constructor
  intro F G φ ψ
  apply equalizer.hom_ext
  refine (kernel.lift_ι _ _ _).trans ?_
  refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·) (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _)).symm
  exact Preadditive.comp_add _ _ _ _ _ _

lemma rel_mono (X : TopCat.{0}) (U : Opens X) {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (i : F ⟶ G) (hi : Mono i) : Mono ((relSections X U).map i) := by
  have h1 := app_mono i hi (Opposite.op ⊤)
  have h2 : Mono (kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op)) := equalizer.ι_mono
  have h : (relSections X U).map i ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op) =
      kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ i.hom.app (Opposite.op ⊤) :=
    kernel.lift_ι _ _ _
  haveI : Mono ((relSections X U).map i ≫
      kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op)) := by
    rw [h]; exact @mono_comp _ _ _ _ _ _ h2 _ h1
  exact mono_of_mono _ (kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op))

lemma bot_zero (X : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    F.obj.map (homOfLE (le_top : (⊥ : Opens X) ≤ ⊤)).op = 0 :=
  (TopCat.Sheaf.isTerminalOfEmpty F).hom_ext _ _

noncomputable def relBot (X : TopCat.{0}) : relSections X ⊥ ≅ globalSections X :=
  NatIso.ofComponents (fun F =>
    { hom := kernel.ι (F.obj.map (homOfLE (le_top : (⊥ : Opens X) ≤ ⊤)).op)
      inv := kernel.lift _ (𝟙 _) (by rw [bot_zero]; exact comp_zero)
      hom_inv_id := by
        apply equalizer.hom_ext
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (kernel.ι _ ≫ ·) (kernel.lift_ι _ _ _)).trans ?_
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      inv_hom_id := kernel.lift_ι _ _ _ }) (fun f => kernel.lift_ι _ _ _)

lemma relMap_id (X : TopCat.{0}) (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    relSectionsMap (𝟙 X) (le_refl U) (𝟙 F) = 𝟙 ((relSections X U).obj F) := by
  apply equalizer.hom_ext
  refine (kernel.lift_ι _ _ _).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma relMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : Opens X} {V : Opens Y} {W : Opens Z}
    (hUV : U ≤ (Opens.map f).obj V) (hVW : V ≤ (Opens.map g).obj W)
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    {G : TopCat.Sheaf AddCommGrpCat.{0} Y}
    {H : TopCat.Sheaf AddCommGrpCat.{0} Z}
    (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj F)
    (ψ : H ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).obj G) :
    relSectionsMap g hVW ψ ≫ relSectionsMap f hUV φ =
      relSectionsMap (f ≫ g) (hUV.trans ((Opens.map f).monotone hVW))
        (ψ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).map φ) := by
  apply equalizer.hom_ext
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (relSectionsMap g hVW ψ ≫ ·) (kernel.lift_ι _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ φ.hom.app (Opposite.op ⊤)) (kernel.lift_ι _ _ _)).trans ?_
  refine Eq.trans ?_ (kernel.lift_ι _ _ _).symm
  exact Category.assoc _ _ _

lemma gs_add (X : TopCat.{0}) : (globalSections X).Additive := ⟨rfl⟩

lemma gs_exact (X : TopCat.{0}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X))
    (hS : S.ShortExact) : haveI := gs_add X; (S.map (globalSections X)).Exact := by
  haveI := gs_add X
  haveI : PreservesLimitsOfSize.{0, 0} (globalSections X) :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0}
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (Opposite.op ⊤)))
  exact hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance

lemma gs_epi (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1})))
    (hS : S.ShortExact) : Epi ((globalSections (TopCat.of PUnit.{1})).map S.g) := by
  have h := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).mpr hS.epi_g
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, hV, ⟨s, hs⟩, hx⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).1 h ⊤ t PUnit.unit trivial
  have hVt : V = ⊤ := by
    ext x; cases x; exact ⟨fun _ => trivial, fun _ => hx⟩
  subst hVt
  refine ⟨s, hs.trans ?_⟩
  have : (homOfLE hV).op = 𝟙 (Opposite.op (⊤ : Opens (TopCat.of PUnit.{1}))) := rfl
  change S.X₃.obj.map (homOfLE hV).op t = t
  rw [this, S.X₃.obj.map_id]
  rfl

lemma gs_nonzero : ∃ F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1}),
    ¬ IsZero ((globalSections (TopCat.of PUnit.{1})).obj F) := by
  classical
  refine ⟨skyscraperSheaf (X := TopCat.of PUnit.{1}) PUnit.unit (AddCommGrpCat.of ℤ), ?_⟩
  intro h
  have e : (globalSections (TopCat.of PUnit.{1})).obj
      (skyscraperSheaf (X := TopCat.of PUnit.{1}) PUnit.unit (AddCommGrpCat.of ℤ)) =
      AddCommGrpCat.of ℤ := if_pos trivial
  rw [e] at h
  have := AddCommGrpCat.subsingleton_of_isZero h
  exact absurd (Subsingleton.elim (α := ℤ) 0 1) (by decide)

end OMA.P113812

open OMA.P113812

theorem OMA.solution : type_of% @OMA.S_mo_113812.main := by
  refine ⟨fun A _ _ B _ _ T S hT η₀ => univ T S hT η₀,
    fun X U => ⟨rel_add X U, fun i hi => rel_mono X U i hi⟩,
    fun X => ⟨relBot X⟩, ⟨relMap_id, fun f g => relMap_comp f g⟩,
    fun X U T S hT hS eT eS => uniqIso T S hT hS _ eT eS,
    fun A _ _ B _ _ T hm => extra T hm, ?_⟩
  let T := ord (globalSections (TopCat.of PUnit.{1})) (gs_add _) (gs_exact _) gs_epi
  have hT : IsEffaceable T := fun n X => ⟨X, 𝟙 X, inferInstance,
    IsZero.eq_of_src (show IsZero ((T.obj (n + 1)).obj X) from zF_zero X) _ _⟩
  obtain ⟨E, hE, h⟩ := extra T (fun i hi => app_mono i hi _)
  obtain ⟨h1, h2⟩ := h gs_nonzero
  exact ⟨T, E, ⟨Iso.refl _⟩, hE, hT, h1,
    ⟨fun e => (h2 hT).false ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩⟩⟩
