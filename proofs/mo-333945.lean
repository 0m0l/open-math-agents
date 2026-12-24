import OMAStatements.S_mo_333945

open CategoryTheory Opposite OMA.S_mo_333945
open scoped Simplicial MonoidalCategory

namespace OMA.Counter333945

universe u

abbrev Path (n : SimplexCategoryᵒᵖ) := Fin (n.unop.len + 1) →o Fin 3

def Rel {n : SimplexCategoryᵒᵖ} (a b : Path n) : Prop :=
  a = b ∨ (∀ k, a k ≠ 2) ∧ (∀ k, b k ≠ 2)

def qmk {n : SimplexCategoryᵒᵖ} (a : Path n) : ULift.{u} (Quot (@Rel n)) := ⟨Quot.mk _ a⟩

def D : SSet.{u} where
  obj n := ULift.{u} (Quot (@Rel n))
  map {n m} f := ↾fun q => Quot.lift (fun a : Path n => qmk (a.comp f.unop.toOrderHom)) (by
    intro a b h
    apply congrArg ULift.up
    apply Quot.sound
    rcases h with h | ⟨ha, hb⟩
    · subst b
      exact Or.inl rfl
    · exact Or.inr ⟨fun k => ha _, fun k => hb _⟩) q.down
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro ⟨q⟩
    refine Quot.inductionOn q ?_
    intro a
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro ⟨q⟩
    refine Quot.inductionOn q ?_
    intro a
    rfl

def good {n : SimplexCategoryᵒᵖ} (q : D.{u}.obj n) : Prop :=
  Quot.lift (fun a : Path n => (∀ k, a k ≠ 1) ∨ (∀ k, a k ≠ 2)) (by
    intro a b h
    rcases h with h | ⟨ha, hb⟩
    · subst b
      rfl
    · exact propext ⟨fun _ => Or.inr hb, fun _ => Or.inr ha⟩) q.down

def A : D.{u}.Subcomplex where
  obj _ := {a | good a}
  map {n m} f := by
    intro ⟨q⟩
    refine Quot.inductionOn q ?_
    intro a h
    change (∀ k, a k ≠ 1) ∨ (∀ k, a k ≠ 2) at h
    change (∀ k, a (f.unop.toOrderHom k) ≠ 1) ∨ (∀ k, a (f.unop.toOrderHom k) ≠ 2)
    exact h.imp (fun h k => h _) (fun h k => h _)

lemma inner : SSet.innerFibrations A.{u}.ι := by
  intro X Y f hf
  obtain ⟨i, h0, hn⟩ := hf
  rename_i n
  constructor
  intro u v sq
  let z := SSet.yonedaEquiv v
  have hz : good z := by
    have he (e : (Δ[n + 2] : SSet.{u}).obj (op (SimplexCategory.mk 1)))
        (hm : e ∈ (SSet.horn (n + 2) i).obj _) :
        good (D.map (SSet.stdSimplex.objEquiv e).op z) := by
      have hv := congrArg (fun f => f.app (op (SimplexCategory.mk 1)) ⟨e, hm⟩) sq.w
      change (u.app _ ⟨e, hm⟩).val = v.app _ e at hv
      have hzv : SSet.yonedaEquiv.symm z = v := Equiv.symm_apply_apply _ _
      have hh : (SSet.yonedaEquiv.symm z).app _ e = D.map (SSet.stdSimplex.objEquiv e).op z := rfl
      rw [hzv, ← hv] at hh
      rw [← hh]
      exact (u.app _ ⟨e, hm⟩).property
    revert he
    obtain ⟨q⟩ := z
    refine Quot.inductionOn q ?_
    intro a he
    change (∀ k, a k ≠ 1) ∨ (∀ k, a k ≠ 2)
    by_contra hbad
    push Not at hbad
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := hbad
    let L := Fin.last (n + 2)
    have hL : a L = 2 := by
      have hh := a.monotone (Fin.le_last l)
      rw [hl] at hh
      exact le_antisymm (Fin.le_last _) hh
    have forbid (j t : Fin (n + 3)) (hjt : j ≤ t) (hj : a j = 1) (ht : a t = 2)
        (r : Fin (n + 3)) (hr : r ≠ i) (hrj : r ≠ j) (hrt : r ≠ t) : False := by
      let e := SSet.stdSimplex.edge.{u} (n + 2) j t hjt
      have hm : e ∈ (SSet.horn (n + 2) i).obj (op (SimplexCategory.mk 1)) := by
        intro hall
        have hh : r ∈ Set.range (SSet.stdSimplex.asOrderHom e) ∪ {i} := hall ▸ Set.mem_univ _
        rcases hh with ⟨p, hp⟩ | hp
        · fin_cases p
          · exact hrj hp.symm
          · exact hrt hp.symm
        · exact hr hp
      have hh := he e hm
      change (∀ p : Fin 2, a ((SSet.stdSimplex.objEquiv e).toOrderHom p) ≠ 1) ∨
        (∀ p : Fin 2, a ((SSet.stdSimplex.objEquiv e).toOrderHom p) ≠ 2) at hh
      exact hh.elim (fun h => h 0 hj) (fun h => h 1 ht)
    have h0L : (0 : Fin (n + 3)) ≠ L := by
      intro eq
      have hh := congrArg Fin.val eq
      change 0 = n + 2 at hh
      omega
    by_cases hk0 : k = 0
    · subst k
      have h01 : (0 : Fin (n + 3)) ≤ 1 := Fin.zero_le _
      have h1 := a.monotone h01
      rw [hk] at h1
      have h1L : (1 : Fin (n + 3)) ≠ L := by
        intro eq
        have hh := congrArg Fin.val eq
        change 1 = n + 2 at hh
        omega
      have ha : a 1 = 1 ∨ a 1 = 2 := by omega
      rcases ha with ha | ha
      · exact forbid 1 L (Fin.le_last _) ha hL 0 (ne_of_lt h0) (by simp) h0L
      · exact forbid 0 1 h01 hk ha L (ne_of_gt hn) (Ne.symm h0L) (Ne.symm h1L)
    · exact forbid k L (Fin.le_last _) hk hL 0 (ne_of_lt h0) (Ne.symm hk0) h0L
  let lift : Δ[n + 2] ⟶ A.toSSet := SSet.yonedaEquiv.symm ⟨z, hz⟩
  have fac : lift ≫ A.ι = v := by
    apply SSet.yonedaEquiv.injective
    have hl : SSet.yonedaEquiv lift = (⟨z, hz⟩ : A.toSSet.obj (op (SimplexCategory.mk (n + 2)))) :=
      Equiv.apply_symm_apply _ _
    exact congrArg Subtype.val hl
  refine ⟨⟨lift, ?_, fac⟩⟩
  apply (cancel_mono A.ι).mp
  rw [Category.assoc, fac, sq.w]

abbrev s (n : ℕ) := op (SimplexCategory.mk n)

abbrev read {m : SimplexCategoryᵒᵖ} {n : ℕ} (x : (Δ[n] : SSet.{u}).obj m) :=
  (SSet.stdSimplex.objEquiv x).toOrderHom

def chart (a b : Fin 2) : Fin 3 := if b = 0 then a.castSucc else 2

lemma chart_mono {a a' b b' : Fin 2} (ha : a ≤ a') (hb : b ≤ b') :
    chart a b ≤ chart a' b' := by
  unfold chart
  split_ifs with h h' h'
  · exact ha
  · exact Fin.le_last _
  · rw [h'] at hb
    exact (h (le_antisymm hb (Fin.zero_le _))).elim
  · rfl

def fp {m : SimplexCategoryᵒᵖ} (a b : Fin (m.unop.len + 1) →o Fin 2) : Path m :=
  ⟨fun k => chart (a k) (b k), fun _ _ h => chart_mono (a.monotone h) (b.monotone h)⟩

def gp {m : SimplexCategoryᵒᵖ} (b : Fin (m.unop.len + 1) →o Fin 2) : Path m :=
  fp (OrderHom.const _ 0) b

def F : simplexCylinder.{u}.obj (SimplexCategory.mk 1) ⟶ D.{u} where
  app _ := ↾fun (a, b) => qmk (fp (read a) (read b))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro ab
    rfl

def G : simplexCylinder.{u}.obj (SimplexCategory.mk 0) ⟶ A.{u}.toSSet where
  app _ := ↾fun (_, b) => ⟨qmk (gp (read b)), Or.inl (by
    intro k
    change chart 0 (read b k) ≠ 1
    unfold chart
    split <;> decide)⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro ab
    apply Subtype.ext
    rfl

def V (k : Fin 3) : Vertex D.{u} := qmk (OrderHom.const _ k)

def X : Vertex A.{u}.toSSet := ⟨V 0, Or.inl (fun _ => by decide : ∀ _ : Fin 1, (0 : Fin 3) ≠ 1)⟩

def Y : Vertex A.{u}.toSSet := ⟨V 2, Or.inl (fun _ => by decide : ∀ _ : Fin 1, (2 : Fin 3) ≠ 1)⟩

lemma Fe0 : (cylinderEndpoint.{u} 0).app (SimplexCategory.mk 1) ≫ F = SSet.const (V 0) := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro a
  change qmk (fp (read a) (OrderHom.const _ 0)) = qmk (OrderHom.const _ 0 : Path m)
  apply congrArg ULift.up
  apply Quot.sound
  refine Or.inr ⟨fun k => ?_, fun k => ?_⟩
  · change (read a k).castSucc ≠ (2 : Fin 3)
    generalize read a k = j
    fin_cases j <;> decide
  · change (0 : Fin 3) ≠ 2
    decide

lemma Fe1 : (cylinderEndpoint.{u} 1).app (SimplexCategory.mk 1) ≫ F = SSet.const (V 2) := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro a
  rfl

lemma Ge0 : (cylinderEndpoint.{u} 0).app (SimplexCategory.mk 0) ≫ G = SSet.const X := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro a
  rfl

lemma Ge1 : (cylinderEndpoint.{u} 1).app (SimplexCategory.mk 0) ≫ G = SSet.const Y := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro a
  rfl

noncomputable def top : (SSet.horn.{u} 1 0).toSSet ⟶ mappingSpace X Y :=
  SSet.const (⟨G, Ge0, Ge1⟩ : (mappingSpace X Y).obj (s 0))

noncomputable def bot : Δ[1] ⟶ mappingSpace (V.{u} 0) (V 2) :=
  SSet.yonedaEquiv.symm (⟨F, Fe0, Fe1⟩ : (mappingSpace (V 0) (V 2)).obj (s 1))

lemma square : CommSq top (SSet.horn.{u} 1 0).ι (mappingSpaceMap A.ι X Y) bot := by
  constructor
  apply SSet.horn.hom_ext
  intro j hj
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst j
  apply Subtype.ext
  change G ≫ A.ι = simplexCylinder.map (SSet.stdSimplex.objEquiv (SSet.horn.face 0 1 hj).val) ≫ F
  have he : SSet.stdSimplex.objEquiv (SSet.horn.face.{u} 0 1 hj).val =
      SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0 := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext _ _
    intro k
    fin_cases k
    rfl
  rw [he]
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro ab
  rfl

lemma notLift (h : HasLiftingProperty (SSet.horn.{u} 1 0).ι (mappingSpaceMap A.ι X Y)) : False := by
  let : square.HasLift := h.sq_hasLift square
  have hf := congrArg SSet.yonedaEquiv square.fac_right
  have hb : SSet.yonedaEquiv bot = (⟨F, Fe0, Fe1⟩ : (mappingSpace (V 0) (V 2)).obj (s 1)) :=
    Equiv.apply_symm_apply _ _
  rw [SSet.yonedaEquiv_comp] at hf
  change (mappingSpaceMap A.ι X Y).app (s 1) (SSet.yonedaEquiv square.lift) = SSet.yonedaEquiv bot at hf
  rw [hb] at hf
  let a : (Δ[1] : SSet.{u}).obj (s 1) := SSet.stdSimplex.const 1 1 _
  let b : (Δ[1] : SSet.{u}).obj (s 1) := SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk 1))
  let L := (SSet.yonedaEquiv square.lift).val
  have he := congrArg (fun f => f.val.app (s 1) (a, b)) hf
  change (L.app (s 1) (a, b)).val = qmk (fp (read a) (read b)) at he
  have hg := (L.app (s 1) (a, b)).property
  change good (L.app (s 1) (a, b)).val at hg
  rw [he] at hg
  change (∀ k : Fin 2, fp (read a) (read b) k ≠ 1) ∨
    (∀ k : Fin 2, fp (read a) (read b) k ≠ 2) at hg
  exact hg.elim (fun h => h 0 rfl) (fun h => h 1 rfl)

end OMA.Counter333945

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333945.main) := by
  intro h
  open OMA.Counter333945 in
  exact notLift (h A.toSSet D A.ι inner X Y 0 0)
