import OMAStatements.S_mo_313487
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_313487

theorem OMA.S_mo_313487.nt_ext {A : SmallCat} {P Q : Presheaf A} {α β : NatTrans P Q}
    (h : ∀ a x, α.app a x = β.app a x) : α = β := by
  cases α; cases β; congr; funext a x; exact h a x

theorem OMA.S_mo_313487.cnt_ext {A : SmallCat} {P Q : CoPresheaf A} {α β : CoNatTrans P Q}
    (h : ∀ a x, α.app a x = β.app a x) : α = β := by
  cases α; cases β; congr; funext a x; exact h a x

def OMA.S_mo_313487.isbAdj (A : SmallCat) : IsbellAdjunction A where
  homEquiv F G :=
    { toFun := fun φ =>
        { app := fun b x =>
            { app := fun a g => (φ.app a g).app b x
              natural := fun {a a'} f g => by
                show (φ.app a' (G.map f g)).app b x = A.comp ((φ.app a g).app b x) f
                rw [φ.natural]; rfl }
          natural := fun {b b'} f x => by
            apply OMA.S_mo_313487.cnt_ext
            intro a g
            show (φ.app a g).app b (F.map f x) = A.comp f ((φ.app a g).app b' x)
            rw [(φ.app a g).natural]; rfl }
      invFun := fun ψ =>
        { app := fun a g =>
            { app := fun b x => (ψ.app b x).app a g
              natural := fun {b b'} f x => by
                show (ψ.app b (F.map f x)).app a g = A.comp f ((ψ.app b' x).app a g)
                rw [ψ.natural]; rfl }
          natural := fun {a a'} f g => by
            apply OMA.S_mo_313487.nt_ext
            intro b x
            show (ψ.app b x).app a' (G.map f g) = A.comp ((ψ.app b x).app a g) f
            rw [(ψ.app b x).natural]; rfl }
      left_inv := fun φ => OMA.S_mo_313487.cnt_ext fun a g =>
        OMA.S_mo_313487.nt_ext fun b x => rfl
      right_inv := fun ψ => OMA.S_mo_313487.nt_ext fun b x =>
        OMA.S_mo_313487.cnt_ext fun a g => rfl }
  natural_left α φ := OMA.S_mo_313487.nt_ext fun b x =>
        OMA.S_mo_313487.cnt_ext fun a g => rfl
  natural_right β φ := OMA.S_mo_313487.nt_ext fun b x =>
        OMA.S_mo_313487.cnt_ext fun a g => rfl

theorem OMA.S_mo_313487.yon_nat {A : SmallCat} {a c : A.Obj}
    (α : NatTrans (yoneda A a) (yoneda A c)) (b : A.Obj) (x : A.Hom b a) :
    α.app b x = A.comp x (α.app a (A.id a)) := by
  have := α.natural x (A.id a)
  simp only [yoneda] at this
  rw [← this, A.comp_id]

theorem OMA.S_mo_313487.unit_iso (A : SmallCat) (a : A.Obj) :
    IsPshIso (isbellUnit A (yoneda A a)) := by
  refine ⟨{ app := fun b β => β.app a (NatTrans.id (yoneda A a))
            natural := fun {b b'} f β => rfl }, ?_, ?_⟩
  · exact OMA.S_mo_313487.nt_ext fun b x => rfl
  · apply OMA.S_mo_313487.nt_ext
    intro b (β : CoNatTrans (isbellO A (yoneda A a)) (coyoneda A b))
    apply OMA.S_mo_313487.cnt_ext
    intro c (α : NatTrans (yoneda A a) (yoneda A c))
    show α.app b (β.app a (NatTrans.id (yoneda A a))) = β.app c α
    have hα : α = (isbellO A (yoneda A a)).map (α.app a (A.id a)) (NatTrans.id (yoneda A a)) :=
      OMA.S_mo_313487.nt_ext fun d y => OMA.S_mo_313487.yon_nat α d y
    exact (OMA.S_mo_313487.yon_nat α b _).trans ((β.natural _ _).symm.trans
      (congrArg (β.app c) hα.symm))

theorem OMA.S_mo_313487.solution_aux : type_of% @OMA.S_mo_313487.main := by
  refine ⟨fun A => ⟨OMA.S_mo_313487.isbAdj A⟩, fun A a => ⟨?_, ?_, OMA.S_mo_313487.unit_iso A a⟩,
    fun A F => ?_, fun A G => ?_, ?_, ⟨OMA.S_mo_313487.unit_iso OneCat (), ?_⟩, ?_⟩
  · refine ⟨⟨{ app := fun c α => α.app a (A.id a), natural := ?_ },
      { app := fun c f => yonedaHom A f, natural := ?_ }, ?_, ?_⟩⟩
    · intro c d f α
      show A.comp (α.app a (A.id a)) f = A.comp (α.app a (A.id a)) f
      rfl
    · intro c d f g
      apply OMA.S_mo_313487.nt_ext; intro b x
      exact (A.comp_assoc x g f).symm
    · apply OMA.S_mo_313487.cnt_ext; intro c α
      apply OMA.S_mo_313487.nt_ext; intro b x
      exact (OMA.S_mo_313487.yon_nat α b x).symm
    · apply OMA.S_mo_313487.cnt_ext; intro c f
      exact A.id_comp f
  · refine ⟨⟨{ app := fun c β => β.app a (A.id a), natural := ?_ },
      { app := fun c f => coyonedaHom A f, natural := ?_ }, ?_, ?_⟩⟩
    · intro c d f β; rfl
    · intro c d f g
      apply OMA.S_mo_313487.cnt_ext; intro b x
      exact A.comp_assoc f g x
    · apply OMA.S_mo_313487.nt_ext; intro c (β : CoNatTrans (coyoneda A a) (coyoneda A c))
      apply OMA.S_mo_313487.cnt_ext; intro b x
      show A.comp (β.app a (A.id a)) x = β.app b x
      have := β.natural x (A.id a)
      simp only [coyoneda] at this
      exact this.symm.trans (congrArg (β.app b) (A.id_comp x))
    · apply OMA.S_mo_313487.nt_ext; intro c f
      exact A.comp_id f
  · exact ⟨⟨{ app := fun _ x => x, natural := fun _ _ => rfl },
      { app := fun _ x => x, natural := fun _ _ => rfl }, rfl, rfl⟩⟩
  · refine ⟨⟨{ app := fun c α => α.app c (A.id c), natural := ?_ },
      { app := fun c g => { app := fun b h => G.map h g, natural := ?_ }, natural := ?_ }, ?_, ?_⟩⟩
    · intro c d f (α : NatTrans (yoneda A d) G)
      show α.app c (A.comp (A.id c) f) = G.map f (α.app d (A.id d))
      exact (congrArg (α.app c) ((A.id_comp f).trans (A.comp_id f).symm)).trans (α.natural f (A.id d))
    · intro b b' f h
      exact G.map_comp f h g
    · intro c d f g
      apply OMA.S_mo_313487.nt_ext; intro b h
      exact (G.map_comp h f g).symm
    · apply OMA.S_mo_313487.nt_ext; intro c (α : NatTrans (yoneda A c) G)
      apply OMA.S_mo_313487.nt_ext; intro b h
      show G.map h (α.app c (A.id c)) = α.app b h
      exact (α.natural h (A.id c)).symm.trans (congrArg (α.app b) (A.comp_id h))
    · apply OMA.S_mo_313487.nt_ext; intro c g
      exact G.map_id g
  · intro K M A a a' ha ha'
    obtain ⟨h1, h2⟩ := M.lax_idem a ha
    obtain ⟨h1', h2'⟩ := M.lax_idem a' ha'
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := M.Tmap_anti h2
      rw [M.Tmap_comp, M.Tmap_id] at this
      exact this
    · have := M.Tmap_anti h1
      rw [M.Tmap_comp, M.Tmap_id] at this
      exact this
    · -- a = a ∘ id ≤ a ∘ (η ∘ a') = (a ∘ η) ∘ a' ≤ id ∘ a' = a'
      have s1 : K.le (K.comp a (K.id (M.T A))) (K.comp a (K.comp (M.η A) a')) :=
        K.comp_mono (K.le_refl a) h1'
      rw [K.comp_id, ← K.comp_assoc] at s1
      have s2 : K.le (K.comp (K.comp a (M.η A)) a') (K.comp (K.id A) a') :=
        K.comp_mono h2 (K.le_refl a')
      rw [K.id_comp] at s2
      exact K.le_trans s1 s2
    · have s1 : K.le (K.comp a' (K.id (M.T A))) (K.comp a' (K.comp (M.η A) a)) :=
        K.comp_mono (K.le_refl a') h1
      rw [K.comp_id, ← K.comp_assoc] at s1
      have s2 : K.le (K.comp (K.comp a' (M.η A)) a) (K.comp (K.id A) a) :=
        K.comp_mono h2' (K.le_refl a)
      rw [K.id_comp] at s2
      exact K.le_trans s1 s2
  · refine ⟨(0 : Int), rfl, ⟨Int.le_refl 0, Int.le_refl 0⟩, ⟨Int.le_refl 0, Int.le_refl 0⟩⟩
  · rintro ⟨β, h1, _⟩
    have e1 := congrArg (fun γ => γ.app () true) h1
    have e2 := congrArg (fun γ => γ.app () false) h1
    simp only [NatTrans.comp, NatTrans.id] at e1 e2
    have : (isbellUnit OneCat boolPsh).app () true = (isbellUnit OneCat boolPsh).app () false :=
      OMA.S_mo_313487.cnt_ext fun _ _ => rfl
    rw [this] at e1
    rw [e1] at e2
    exact Bool.noConfusion e2

theorem OMA.solution : type_of% @OMA.S_mo_313487.main := OMA.S_mo_313487.solution_aux
