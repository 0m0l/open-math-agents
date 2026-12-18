import OMAStatements.S_mo_283567

open Set OMA.S_mo_283567

namespace BoundaryExtension

variable {X : Type} [TopologicalSpace X] {S : Set X}

noncomputable def extend (f : S → S) (x : X) : X := by
  classical
  exact if h : x ∈ S then (f ⟨x, h⟩).1 else x

lemma inside (f : S → S) (x : X) (h : x ∈ S) :
    extend f x = (f ⟨x, h⟩).1 := by
  simp [extend, h]

lemma outside (f : S → S) (x : X) (h : x ∉ S) : extend f x = x := by
  simp [extend, h]

lemma glue {Y : Type} [TopologicalSpace Y] (hs : IsClosed S)
    (p : Y → X) (hp : Continuous p) (F : Y → S → S)
    (hc : Continuous (fun z : Y × S => F z.1 z.2))
    (hb : ∀ y (x : S), x.1 ∈ frontier S → F y x = x) :
    Continuous (fun y => extend (F y) (p y)) := by
  let A := p ⁻¹' S
  let B := p ⁻¹' (interior S)ᶜ
  have ha : ContinuousOn (fun y => extend (F y) (p y)) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q : A → S := fun y => ⟨p y.1, y.2⟩
    have hq : Continuous q :=
      (hp.comp continuous_subtype_val).subtype_mk (fun y => y.2)
    have he : A.domRestrict (fun y => extend (F y) (p y)) =
        fun y : A => (F y.1 (q y)).1 := by
      funext y
      exact inside (F y.1) (p y.1) y.2
    rw [he]
    exact continuous_subtype_val.comp (hc.comp (continuous_subtype_val.prodMk hq))
  have hB : ContinuousOn (fun y => extend (F y) (p y)) B := by
    refine hp.continuousOn.congr ?_
    intro y hy
    change extend (F y) (p y) = p y
    change p y ∉ interior S at hy
    by_cases h : p y ∈ S
    · rw [inside _ _ h, hb y _ ⟨subset_closure h, hy⟩]
    · exact outside _ _ h
  have cover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases h : p y ∈ S
    · exact Or.inl h
    · exact Or.inr (fun hi => h (interior_subset hi))
  have hu := ha.union_of_isClosed hB (hs.preimage hp) (isOpen_interior.isClosed_compl.preimage hp)
  rw [cover, continuousOn_univ] at hu
  exact hu

lemma cont (hs : IsClosed S) (f : S ≃ₜ S)
    (hf : ∀ x : S, x.1 ∈ frontier S → f x = x) : Continuous (extend f) :=
  glue hs id continuous_id (fun _ => f) (f.continuous.comp continuous_snd) (fun _ => hf)

lemma cancel (f : S ≃ₜ S) : Function.LeftInverse (extend f.symm) (extend f) := by
  intro x
  by_cases h : x ∈ S
  · rw [inside _ _ h, inside _ _ (f ⟨x, h⟩).2]
    exact congrArg Subtype.val (f.symm_apply_apply ⟨x, h⟩)
  · rw [outside _ _ h, outside _ _ h]

noncomputable def liftHomeo (hs : IsClosed S) (f : HomeoRelBoundary S) : X ≃ₜ X where
  toFun := extend f.1
  invFun := extend f.1.symm
  left_inv := cancel f.1
  right_inv := cancel f.1.symm
  continuous_toFun := cont hs f.1 f.2
  continuous_invFun := cont hs f.1.symm (by
    intro x hx
    apply f.1.injective
    rw [f.1.apply_symm_apply, f.2 x hx])

end BoundaryExtension

open BoundaryExtension

theorem OMA.solution : type_of% @OMA.S_mo_283567.main := by
  intro X inst S hs
  refine ⟨liftHomeo hs, fun f x hx => inside f.1 x hx,
    fun f x hx => outside f.1 x hx, ?_, ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    change extend (Homeomorph.refl S) x = x
    by_cases h : x ∈ S
    · exact inside _ _ h
    · exact outside _ _ h
  · intro f g
    apply Homeomorph.ext
    intro x
    change extend (f.1.trans g.1) x = extend g.1 (extend f.1 x)
    by_cases h : x ∈ S
    · rw [inside _ _ h, inside _ _ h, inside _ _ (f.1 ⟨x, h⟩).2]
      rfl
    · rw [outside _ _ h, outside _ _ h, outside _ _ h]
  · rintro f g ⟨H, hc, h0, h1, hb⟩
    refine ⟨fun z => extend (fun x => H (z.1, x)) z.2,
      glue hs Prod.snd continuous_snd (fun z x => H (z.1, x))
        (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        (fun z => hb z.1), ?_, ?_⟩
    · intro x
      exact congrArg (fun k : S → S => extend k x) (funext h0)
    · intro x
      exact congrArg (fun k : S → S => extend k x) (funext h1)
