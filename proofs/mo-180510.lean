import OMAStatements.S_mo_180510
open OMA.S_mo_180510
open CategoryTheory Limits Opposite

universe u

def localePreimageFrameHom {A B : Type u} (f : A → B) : FrameHom (Set B) (Set A) where
  toFun := Set.preimage f
  map_inf' := by intros; rfl
  map_top' := by rfl
  map_sSup' := by intros; ext; simp

def localeMapOfFunction {A B : Type u} (f : A → B) : op (Frm.of (Set A)) ⟶ op (Frm.of (Set B)) :=
  (Frm.ofHom (localePreimageFrameHom f)).op

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180510.main) := by
  intro h
  let X : Locale := op (Frm.of (Set (ULift Unit)))
  let Z : Locale := op (Frm.of (Set (ULift Empty)))
  let g : Z ⟶ X := localeMapOfFunction (fun a : ULift Empty => Empty.elim a.down)
  letI : HasPullback (𝟙 X) g :=
    ⟨⟨⟨PullbackCone.mk g (𝟙 Z) (by simp),
      PullbackCone.IsLimit.mk _ (fun s => s.snd)
        (fun s => by simpa using s.condition.symm)
        (fun s => by simp)
        (fun s m _ hm => by simpa using hm)⟩⟩⟩
  letI : Epi (pullback.fst (𝟙 X) g) := h (𝟙 X) g (regularEpiOfEffectiveEpi _)
  let W : Locale := op (Frm.of (Set (ULift Bool)))
  let p : X ⟶ W := localeMapOfFunction (fun _ : ULift Unit => (⟨true⟩ : ULift Bool))
  let q : X ⟶ W := localeMapOfFunction (fun _ : ULift Unit => (⟨false⟩ : ULift Bool))
  have hg : g ≫ p = g ≫ q := by
    apply Quiver.Hom.unop_inj
    ext s a
    exact Empty.elim a.down
  have hfst : pullback.fst (𝟙 X) g ≫ p = pullback.fst (𝟙 X) g ≫ q := by
    have hc : pullback.fst (𝟙 X) g = pullback.snd (𝟙 X) g ≫ g := by
      simpa using pullback.condition (f := 𝟙 X) (g := g)
    rw [hc, Category.assoc, Category.assoc, hg]
  have hpq : p = q := (cancel_epi (pullback.fst (𝟙 X) g)).mp hfst
  have hk := congrArg (fun k : X ⟶ W => k.unop (Set.singleton (⟨true⟩ : ULift Bool))) hpq
  have hm := congrArg (fun s : Set (ULift Unit) => (⟨()⟩ : ULift Unit) ∈ s) hk
  change ((⟨true⟩ : ULift Bool) ∈ Set.singleton ⟨true⟩) =
    ((⟨false⟩ : ULift Bool) ∈ Set.singleton ⟨true⟩) at hm
  have hm' : (⟨false⟩ : ULift Bool) = ⟨true⟩ :=
    Set.mem_singleton_iff.mp (Eq.mp hm (Set.mem_singleton_iff.mpr rfl))
  exact Bool.noConfusion (congrArg ULift.down hm')
