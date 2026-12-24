import OMAStatements.S_mo_345712
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_345712

namespace OMA.S345712

theorem diag_fst (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) :
    C.comp (C.fstProj X) (C.diag X) = C.id X :=
  C.pullLift_proj _ _ _ _

theorem diag_snd (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) :
    C.comp (C.sndProj X) (C.diag X) = C.id X :=
  C.pullLift_hom _ _ _ _

theorem part1a (C : CtxCat) (n : Nat) (X : C.Obj (n + 1)) (I : IdTypeForm C X) :
    ReflFactorsDiag I ↔ (ReflIsCompositeSection I ∧ ReflIsSecondSection I) := by
  unfold ReflFactorsDiag ReflIsCompositeSection ReflIsSecondSection
  constructor
  · intro h
    rw [C.comp_assoc, C.comp_assoc, h]
    exact ⟨diag_fst C X, diag_snd C X⟩
  · rintro ⟨h1, h2⟩
    rw [C.comp_assoc] at h1 h2
    exact C.pullLift_uniq _ _ _ _ _ h1 h2

theorem twist_diag (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) :
    C.comp (C.twist X) (C.diag X) = C.diag X := by
  apply C.pullLift_uniq
  · show C.comp (C.pullProj (C.proj X)) (C.comp (C.twist X) (C.diag X)) = C.id X
    refine (C.comp_assoc _ _ _).symm.trans ?_
    show C.comp (C.comp (C.pullProj (C.proj X)) (C.pullLift _ _ _ _)) (C.diag X) = C.id X
    exact (congrArg (fun k => C.comp k (C.diag X)) (C.pullLift_proj _ _ _ _)).trans (diag_snd C X)
  · show C.comp (C.pullHom (C.proj X)) (C.comp (C.twist X) (C.diag X)) = C.id X
    refine (C.comp_assoc _ _ _).symm.trans ?_
    show C.comp (C.comp (C.pullHom (C.proj X)) (C.pullLift _ _ _ _)) (C.diag X) = C.id X
    exact (congrArg (fun k => C.comp k (C.diag X)) (C.pullLift_hom _ _ _ _)).trans (diag_fst C X)

theorem cast_proj (C : CtxCat) {m n : Nat} {Δ : C.Obj m} {E : C.Obj (n + 1)}
    (u : C.Hom Δ (C.ft E)) :
    (Eq.rec (motive := fun Y _ => C.Hom (C.pullObj u) Y) (C.proj (C.pullObj u))
      (C.ft_pullObj u)) = C.pullProj u := (C.pullProj_eq u).symm

theorem j_to_llp (C : CtxCat) {n : Nat} {X : C.Obj (n + 1)} (I : IdTypeForm C X)
    (hJ : HasJElim C I) : HasLLPAgainstDisplay C I := by
  intro m E u d h
  obtain ⟨j, hj1, hj2⟩ := hJ (C.pullObj u) (C.ft_pullObj u) (C.pullLift u I.refl d h.symm)
    ((congrArg (fun k => C.comp k (C.pullLift u I.refl d h.symm)) (cast_proj C u)).trans
      (C.pullLift_proj _ _ _ _))
  have hj1' : C.comp (C.pullProj u) j = C.id _ :=
    (congrArg (fun k => C.comp k j) (cast_proj C u)).symm.trans hj1
  refine ⟨C.comp (C.pullHom u) j, ?_, ?_⟩
  · rw [← C.comp_assoc, ← C.pull_comm, C.comp_assoc, hj1', C.comp_id]
  · rw [C.comp_assoc, hj2, C.pullLift_hom]

theorem llp_to_j_aux (C : CtxCat) {n : Nat} {X : C.Obj (n + 1)} {B : C.Obj (n + 4)}
    {Z : C.Obj (n + 3)} (hft : C.ft B = Z) (rf : C.Hom X Z) (d : C.Hom X B)
    (hd : C.comp (hft ▸ C.proj B) d = rf)
    (hL : ∀ u : C.Hom Z (C.ft B), C.comp (C.proj B) d = C.comp u rf →
      ∃ l : C.Hom Z B, C.comp (C.proj B) l = u ∧ C.comp l rf = d) :
    ∃ j : C.Hom Z B, C.comp (hft ▸ C.proj B) j = C.id Z ∧ C.comp j rf = d := by
  subst hft
  exact hL (C.id _) (by rw [C.id_comp]; exact hd)

theorem llp_to_j (C : CtxCat) {n : Nat} {X : C.Obj (n + 1)} (I : IdTypeForm C X)
    (hL : HasLLPAgainstDisplay C I) : HasJElim C I := by
  intro B hft d hd
  exact llp_to_j_aux C hft I.refl d hd (fun u h => hL B u d h)

theorem symm_aux (C : CtxCat) {n : Nat} {X : C.Obj (n + 1)} {D : C.Obj (n + 3)}
    {Z : C.Obj (n + 2)} (e : C.ft D = Z) (idProj : C.Hom D Z) (hp : idProj = e ▸ C.proj D)
    (t : C.Hom Z Z) (dg : C.Hom X Z) (rf : C.Hom X D) (h1 : C.comp idProj rf = dg)
    (h2 : C.comp t dg = dg)
    (hJ : ∀ (B : C.Obj (n + 4)) (hft : C.ft B = D) (d : C.Hom X B),
      C.comp (hft ▸ C.proj B) d = rf →
      ∃ j : C.Hom D B, C.comp (hft ▸ C.proj B) j = C.id D ∧ C.comp j rf = d) :
    ∃ s : C.Hom D D, C.comp idProj s = C.comp t idProj ∧ C.comp s rf = rf := by
  subst e
  subst hp
  let f := C.comp t (C.proj D)
  have hc : C.comp f rf = C.comp (C.proj D) rf := by
    show C.comp (C.comp t (C.proj D)) rf = _
    rw [C.comp_assoc, h1, h2]
  obtain ⟨j, hj1, hj2⟩ := hJ (C.pullObj f) (C.ft_pullObj f) (C.pullLift f rf rf hc)
    ((congrArg (fun k => C.comp k (C.pullLift f rf rf hc)) (cast_proj C f)).trans
      (C.pullLift_proj _ _ _ _))
  have hj1' : C.comp (C.pullProj f) j = C.id _ :=
    (congrArg (fun k => C.comp k j) (cast_proj C f)).symm.trans hj1
  refine ⟨C.comp (C.pullHom f) j, ?_, ?_⟩
  · rw [← C.comp_assoc, ← C.pull_comm, C.comp_assoc, hj1', C.comp_id]
  · rw [C.comp_assoc, hj2, C.pullLift_hom]

theorem part1c (C : CtxCat) (n : Nat) (X : C.Obj (n + 1)) (I : IdTypeForm C X)
    (hp : I.idProj = (I.ft_idObj ▸ C.proj I.idObj)) (hD : ReflFactorsDiag I)
    (hJ : HasJElim C I) : HasSymmetry I :=
  symm_aux C I.ft_idObj I.idProj hp (C.twist X) (C.diag X) I.refl hD (twist_diag C X) hJ

end OMA.S345712

namespace OMA.S345712

theorem sigma_cast {α : Type} {β : α → Type} (p : Σ a, β a) {i : α} (e : p.1 = i) :
    (⟨i, cast (congrArg β e) p.2⟩ : Σ a, β a) = p := by
  obtain ⟨a, b⟩ := p
  cases e; rfl

theorem part2a (n : Nat) (X : SetCtxCat.Obj (n + 1)) :
    ReflFactorsDiag (stdIdType X) ∧ HasJElim SetCtxCat (stdIdType X) := by
  refine ⟨rfl, ?_⟩
  intro B hft d hd
  obtain ⟨B1, B2⟩ := B
  change B1 = _ at hft
  subst hft
  have hdx : ∀ x, (d x).1 = (stdIdType X).refl x := fun x => congrFun hd x
  let g : ∀ i, B2 i := fun ⟨⟨x, b⟩, ⟨h⟩⟩ => by
    subst h
    exact cast (congrArg B2 (hdx x)) (d x).2
  refine ⟨fun i => ⟨i, g i⟩, rfl, ?_⟩
  funext x
  exact sigma_cast (d x) (hdx x)

end OMA.S345712

namespace OMA.S345712

theorem part2b : ReflIsCompositeSection twistedIdForm ∧
      HasJElim SetCtxCat twistedIdForm ∧
      ¬ ReflFactorsDiag twistedIdForm := by
  refine ⟨rfl, ?_, ?_⟩
  · intro B hft d hd
    obtain ⟨B1, B2⟩ := B
    change B1 = _ at hft
    subst hft
    have hdx : ∀ x, (d x).1 = twistedIdForm.refl x := fun x => congrFun hd x
    let g : ∀ i, B2 i := fun ⟨⟨x, b⟩, ⟨h⟩⟩ => by
      subst h
      exact cast (congrArg B2 (hdx x)) (d x).2
    refine ⟨fun i => ⟨i, g i⟩, rfl, ?_⟩
    funext x
    exact sigma_cast (d x) (hdx x)
  · intro h
    have := congrArg (fun s => s.2) (congrFun h ⟨PUnit.unit, true⟩)
    exact Bool.noConfusion this

theorem part2c : ReflFactorsDiag trivIdForm ∧ ¬ HasJElim SetCtxCat trivIdForm := by
  refine ⟨rfl, ?_⟩
  intro hJ
  obtain ⟨j, hj1, _⟩ := hJ ⟨trivIdForm.idObj, fun i => PLift (i.1.1.2 = i.1.2)⟩ rfl
    (fun x => ⟨trivIdForm.refl x, ⟨rfl⟩⟩) rfl
  let i0 : TelEval trivIdForm.idObj := ⟨⟨⟨PUnit.unit, true⟩, false⟩, PUnit.unit⟩
  have e : (j i0).1 = i0 := congrFun hj1 i0
  have p := (j i0).2
  rw [e] at p
  exact Bool.noConfusion p.down

end OMA.S345712

theorem OMA.solution : type_of% @OMA.S_mo_345712.main :=
  ⟨OMA.S345712.part1a,
   fun C _ _ I => ⟨OMA.S345712.j_to_llp C I, OMA.S345712.llp_to_j C I⟩,
   OMA.S345712.part1c, OMA.S345712.part2a, OMA.S345712.part2b, OMA.S345712.part2c⟩
