import OMAStatements.S_mo_267808
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_267808
namespace OMA.S_mo_267808.Pf

theorem part3 : ¬ IsEssSmall SetCat.{u} := by
  rintro ⟨A, f, hf⟩
  obtain ⟨a, ⟨e⟩⟩ := hf (Set (Σ a, f a))
  have hinj : Function.Injective e.inv := by
    intro x y h
    have h1 := congrFun e.hom_inv x
    have h2 := congrFun e.hom_inv y
    simp only at h1 h2
    rw [← h1, ← h2, h]
  exact Function.cantor_injective (fun s => (⟨a, e.inv s⟩ : Σ a, f a))
    (fun x y h => hinj (eq_of_heq (Sigma.mk.inj h).2))

section split
variable {Obj : Type w₁} (C : Cat.{w₁, u} Obj) {I : DirPoset.{u}} {X : DirDiag C I}

def HasSplit (c : DirCocone C X) : Prop :=
  ∃ (j : I.Idx) (s : C.Hom c.pt (X.obj j)), C.comp (c.ι j) s = C.id c.pt ∧
    ∀ i, ∃ (k : I.Idx) (hik : I.le i k) (hjk : I.le j k),
      C.comp (X.map hjk) (C.comp s (c.ι i)) = X.map hik

theorem split_colim (c : DirCocone C X) (hc : HasSplit C c) : IsDirColim C c := by
  obtain ⟨j, s, hs, hk⟩ := hc
  intro c'
  refine ⟨C.comp (c'.ι j) s, fun i => ?_, fun u' hu' => ?_⟩
  · obtain ⟨k, hik, hjk, e⟩ := hk i
    rw [C.comp_assoc, ← c'.comm hjk, C.comp_assoc, e, c'.comm hik]
  · rw [← hu' j, C.comp_assoc, hs, C.comp_id]

theorem split_of_colim (c0 c : DirCocone C X) (h0 : HasSplit C c0) (hc : IsDirColim C c) :
    HasSplit C c := by
  have hc0 := split_colim C c0 h0
  obtain ⟨j, s0, hs0, hk0⟩ := h0
  obtain ⟨v, hv, -⟩ := hc c0
  obtain ⟨u0, hu0, -⟩ := hc0 c
  have huv : C.comp u0 v = C.id c.pt := by
    obtain ⟨w, -, hw⟩ := hc c
    have e1 := hw (C.comp u0 v) (fun i => by rw [C.comp_assoc, hv, hu0])
    have e2 := hw (C.id c.pt) (fun i => by rw [C.id_comp])
    rw [e1, e2]
  refine ⟨j, C.comp s0 v, ?_, fun i => ?_⟩
  · rw [← hu0 j, C.comp_assoc, ← C.comp_assoc (c0.ι j), hs0, C.id_comp, huv]
  · obtain ⟨k, hik, hjk, e⟩ := hk0 i
    refine ⟨k, hik, hjk, ?_⟩
    rw [C.comp_assoc, hv, e]

end split

theorem split_map {Obj₁ : Type w₁} {Obj₂ : Type w₂} {C : Cat.{w₁, u} Obj₁}
    {D : Cat.{w₂, u} Obj₂} (F : Functor C D) {I : DirPoset.{u}} {X : DirDiag C I}
    (c : DirCocone C X) (h : HasSplit C c) : HasSplit D (mapDirCocone F c) := by
  obtain ⟨j, s, hs, hk⟩ := h
  refine ⟨j, F.map s, ?_, fun i => ?_⟩
  · show D.comp (F.map (c.ι j)) (F.map s) = D.id (F.obj c.pt)
    rw [← F.map_comp, hs, F.map_id]
  · obtain ⟨k, hik, hjk, e⟩ := hk i
    refine ⟨k, hik, hjk, ?_⟩
    show D.comp (F.map (X.map hjk)) (D.comp (F.map s) (F.map (c.ι i))) = F.map (X.map hik)
    rw [← F.map_comp, ← F.map_comp, e]

theorem upper_bound (I : DirPoset.{u}) (s : Finset I.Idx) : ∃ k, ∀ i ∈ s, I.le i k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨k⟩ := I.nonempty
    exact ⟨k, by simp⟩
  | insert a s _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', h1, h2⟩ := I.directed a k
    refine ⟨k', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1
    · exact I.trans (hk i hi) h2

section fin
variable {n : Nat} {I : DirPoset.{u}} (X : DirDiag (FinSetLe.{u} n) I)

theorem fmap_refl (i : I.Idx) (x : Fin (X.obj i).down.val) : (X.map (I.refl i)).down x = x := by
  rw [X.map_refl]

theorem fmap_trans {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k)
    (x : Fin (X.obj i).down.val) :
    (X.map (I.trans hij hjk)).down x = (X.map hjk).down ((X.map hij).down x) := by
  rw [X.map_trans]

theorem fmap_any {i k : I.Idx} (h h' : I.le i k) (x : Fin (X.obj i).down.val) :
    (X.map h).down x = (X.map h').down x := rfl

def FRel (a b : Σ i : I.Idx, Fin (X.obj i).down.val) : Prop :=
  ∃ (k : I.Idx) (ha : I.le a.1 k) (hb : I.le b.1 k), (X.map ha).down a.2 = (X.map hb).down b.2

theorem frel_push {a b : Σ i : I.Idx, Fin (X.obj i).down.val} {k k' : I.Idx}
    (ha : I.le a.1 k) (hb : I.le b.1 k) (e : (X.map ha).down a.2 = (X.map hb).down b.2)
    (hk : I.le k k') :
    (X.map (I.trans ha hk)).down a.2 = (X.map (I.trans hb hk)).down b.2 := by
  rw [fmap_trans X ha hk, fmap_trans X hb hk, e]

theorem frel_equiv : Equivalence (FRel X) := by
  refine ⟨fun a => ⟨a.1, I.refl _, I.refl _, rfl⟩, fun ⟨k, ha, hb, e⟩ => ⟨k, hb, ha, e.symm⟩, ?_⟩
  rintro a b c ⟨k, ha, hb, e⟩ ⟨k', hb', hc, e'⟩
  obtain ⟨m, h1, h2⟩ := I.directed k k'
  refine ⟨m, I.trans ha h1, I.trans hc h2, ?_⟩
  rw [frel_push X ha hb e h1, fmap_any X (I.trans hb h1) (I.trans hb' h2),
    frel_push X hb' hc e' h2]

def FQ := Quot (FRel X)

theorem fq_eq {a b : Σ i : I.Idx, Fin (X.obj i).down.val}
    (h : (Quot.mk (FRel X) a : FQ X) = Quot.mk (FRel X) b) : FRel X a b :=
  (frel_equiv X).eqvGen_iff.1 (Quot.eqvGen_exact h)

theorem fq_card (s : Finset (FQ X)) : s.card ≤ n := by
  classical
  obtain ⟨k, hk⟩ := upper_bound I (s.image (fun q => (Quot.out q).1))
  have hle : ∀ q ∈ s, I.le (Quot.out q).1 k := fun q hq => hk _ (Finset.mem_image_of_mem _ hq)
  let g : s → Fin (X.obj k).down.val := fun q => (X.map (hle q.1 q.2)).down (Quot.out q.1).2
  have hg : Function.Injective g := by
    intro q1 q2 h
    apply Subtype.ext
    rw [← Quot.out_eq q1.1, ← Quot.out_eq q2.1]
    exact Quot.sound ⟨k, hle q1.1 q1.2, hle q2.1 q2.2, h⟩
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, Fintype.card_fin] at this
  exact this.trans (X.obj k).down.property

theorem fq_finite : Finite (FQ X) := by
  by_contra h
  rw [not_finite_iff_infinite] at h
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (FQ X) (n + 1)
  have := fq_card X s
  omega

theorem fq_natcard : Nat.card (FQ X) ≤ n := by
  have := fq_finite X
  have : Fintype (FQ X) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact fq_card X _

noncomputable def fqEquiv : FQ X ≃ Fin (Nat.card (FQ X)) :=
  @Finite.equivFin _ (fq_finite X)

noncomputable def c0 : DirCocone (FinSetLe.{u} n) X where
  pt := ULift.up ⟨Nat.card (FQ X), fq_natcard X⟩
  ι i := ULift.up (fun x => fqEquiv X (Quot.mk _ ⟨i, x⟩))
  comm {i j} h := by
    show ULift.up (fun x => fqEquiv X (Quot.mk _ ⟨j, (X.map h).down x⟩)) =
      ULift.up (fun x => fqEquiv X (Quot.mk _ ⟨i, x⟩))
    congr 1
    funext x
    congr 1
    exact Quot.sound ⟨j, I.refl j, h, by rw [fmap_refl]⟩

theorem c0_split : HasSplit (FinSetLe.{u} n) (c0 X) := by
  classical
  have := fq_finite X
  have : Fintype (FQ X) := Fintype.ofFinite _
  obtain ⟨j, hj⟩ := upper_bound I (Finset.univ.image (fun q : FQ X => (Quot.out q).1))
  have hsurj : Function.Surjective
      (fun x : Fin (X.obj j).down.val => fqEquiv X (Quot.mk _ ⟨j, x⟩)) := by
    intro y
    have hq := hj _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((fqEquiv X).symm y)))
    refine ⟨(X.map hq).down (Quot.out ((fqEquiv X).symm y)).2, ?_⟩
    have : (Quot.mk (FRel X) ⟨j, (X.map hq).down (Quot.out ((fqEquiv X).symm y)).2⟩ : FQ X) =
        (fqEquiv X).symm y := by
      conv_rhs => rw [← Quot.out_eq ((fqEquiv X).symm y)]
      exact Quot.sound ⟨j, I.refl j, hq, by rw [fmap_refl]⟩
    show fqEquiv X (Quot.mk _ _) = y
    rw [this, Equiv.apply_symm_apply]
  let sf := Function.surjInv hsurj
  refine ⟨j, ULift.up sf, ?_, fun i => ?_⟩
  · show ULift.up (fun y => fqEquiv X (Quot.mk _ ⟨j, sf y⟩)) = ULift.up (fun y => y)
    congr 1
    funext y
    exact Function.surjInv_eq hsurj y
  · have hx : ∀ x : Fin (X.obj i).down.val,
        FRel X ⟨j, sf (fqEquiv X (Quot.mk _ ⟨i, x⟩))⟩ ⟨i, x⟩ := by
      intro x
      apply fq_eq
      apply (fqEquiv X).injective
      exact Function.surjInv_eq hsurj _
    choose kx hkx1 hkx2 hkx3 using hx
    obtain ⟨k, hk⟩ := upper_bound I (insert i (insert j (Finset.univ.image kx)))
    refine ⟨k, hk i (by simp), hk j (by simp), ?_⟩
    apply ULift.ext
    funext x
    have hkk : I.le (kx x) k := hk _ (by simp)
    exact frel_push X (hkx1 x) (hkx2 x) (hkx3 x) hkk

end fin

theorem fin_hasColims (n : Nat) : HasDirColims (FinSetLe.{u} n) :=
  fun _ X => ⟨c0 X, split_colim _ _ (c0_split X)⟩

theorem fin_preserves {Obj₂ : Type w₂} {D : Cat.{w₂, u} Obj₂} (n : Nat)
    (F : Functor (FinSetLe.{u} n) D) : PreservesDirColims F :=
  fun _ X c hc => split_colim _ _ (split_map F c (split_of_colim _ (c0 X) c (c0_split X) hc))

theorem part1 : (∀ n : Nat, HasDirColims (FinSetLe.{u} n)) ∧
     (∀ (n m : Nat) (h : n ≤ m), PreservesDirColims (finSetLeIncl.{u} h)) ∧
     (∀ n : Nat, PreservesDirColims (finSetLeToSet.{u} n)) ∧
     (∀ (ObjE : Type (u + 1)) (E : Cat.{u + 1, u} ObjE) (n : Nat)
       (F : Functor (FinSetLe.{u} n) E), PreservesDirColims F) :=
  ⟨fin_hasColims, fun n _ h => fin_preserves n (finSetLeIncl h),
    fun n => fin_preserves n (finSetLeToSet n), fun _ _ n F => fin_preserves n F⟩

section setc
variable {I : DirPoset.{u}} (X : DirDiag SetCat.{u} I)

def SRel (a b : Σ i : I.Idx, X.obj i) : Prop :=
  ∃ (k : I.Idx) (ha : I.le a.1 k) (hb : I.le b.1 k), X.map ha a.2 = X.map hb b.2

def setColim : DirCocone SetCat.{u} X where
  pt := Quot (SRel X)
  ι i x := Quot.mk _ ⟨i, x⟩
  comm {i j} h := funext fun x => Quot.sound ⟨j, I.refl j, h, by rw [X.map_refl]⟩

theorem setColim_is : IsDirColim SetCat.{u} (setColim X) := by
  intro c'
  refine ⟨Quot.lift (fun a => c'.ι a.1 a.2) ?_, fun i => rfl, fun u' hu' => ?_⟩
  · rintro a b ⟨k, ha, hb, e⟩
    have h1 := congrFun (c'.comm ha) a.2
    have h2 := congrFun (c'.comm hb) b.2
    simp only at h1 h2
    rw [← h1, ← h2, e]
  · funext q
    induction q using Quot.ind with
    | mk a => exact congrFun (hu' a.1) a.2

end setc

theorem set_hasColims : HasDirColims SetCat.{u} := fun _ X => ⟨setColim X, setColim_is X⟩

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

section eqh
variable {Obj : Type w₁} (C : Cat.{w₁, w} Obj)

def eqHom {A B : Obj} (h : A = B) : C.Hom A B := h ▸ C.id A

theorem eqHom_self {A : Obj} (h : A = A) : eqHom C h = C.id A := rfl

theorem eqHom_comp {A B B' : Obj} (h1 : A = B) (h2 : B = B') :
    C.comp (eqHom C h2) (eqHom C h1) = eqHom C (h1.trans h2) := by
  subst h1; subst h2
  exact C.id_comp _

theorem eqHom_comp_assoc {A B B' Z : Obj} (h1 : A = B) (h2 : B = B') (f : C.Hom Z A) :
    C.comp (eqHom C h2) (C.comp (eqHom C h1) f) = C.comp (eqHom C (h1.trans h2)) f := by
  rw [← C.comp_assoc, eqHom_comp]

theorem eqHom_irrel {A B : Obj} (h1 h2 : A = B) : eqHom C h1 = eqHom C h2 := rfl

end eqh

theorem map_eqHom {Obj₁ : Type w₁} {Obj₂ : Type w₂} {C : Cat.{w₁, w} Obj₁}
    {D : Cat.{w₂, w} Obj₂} (F : Functor C D) {A B : Obj₁} (h : A = B) :
    F.map (eqHom C h) = eqHom D (congrArg F.obj h) := by
  subst h
  exact F.map_id _

section phi
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)

abbrev fo (N a : Nat) (h : a ≤ N) : FinObj.{u} N := ULift.up ⟨a, h⟩

abbrev fh {N a b : Nat} (ha : a ≤ N) (hb : b ≤ N) (f : Fin a → Fin b) :
    (FinSetLe.{u} N).Hom (fo N a ha) (fo N b hb) := ULift.up f

abbrev Ob (a : Nat) : ObjE := (F a).obj (fo a a le_rfl)

include hF in
theorem objEq {a N M : Nat} (ha : a ≤ N) (hNM : N ≤ M) :
    (F M).obj (fo M a (Nat.le_trans ha hNM)) = (F N).obj (fo N a ha) :=
  congrArg (fun G => Functor.obj G (fo N a ha)) (hF N M hNM)

theorem mapEq_gen {N M : Nat} (hNM : N ≤ M) (G : Functor (FinSetLe.{u} N) E)
    (hG : functorComp (F M) (finSetLeIncl.{u} hNM) = G) {a b : Nat} (ha : a ≤ N) (hb : b ≤ N)
    (f : Fin a → Fin b) :
    G.map (fh ha hb f) = E.comp (eqHom E (congrArg (fun G => Functor.obj G (fo N b hb)) hG))
      (E.comp ((F M).map (fh (Nat.le_trans ha hNM) (Nat.le_trans hb hNM) f))
        (eqHom E (congrArg (fun G => Functor.obj G (fo N a ha)) hG).symm)) := by
  subst hG
  exact ((E.id_comp _).trans (E.comp_id _)).symm

include hF in
theorem mapEq {N M : Nat} (hNM : N ≤ M) {a b : Nat} (ha : a ≤ N) (hb : b ≤ N)
    (f : Fin a → Fin b) :
    (F N).map (fh ha hb f) = E.comp (eqHom E (objEq E F hF hb hNM))
      (E.comp ((F M).map (fh (Nat.le_trans ha hNM) (Nat.le_trans hb hNM) f))
        (eqHom E (objEq E F hF ha hNM).symm)) :=
  mapEq_gen E F hNM (F N) (hF N M hNM) ha hb f

def Phi {a b : Nat} (f : Fin a → Fin b) : E.Hom (Ob E F a) (Ob E F b) :=
  E.comp (eqHom E (objEq E F hF (le_refl b) (le_max_right a b)))
    (E.comp ((F (max a b)).map (fh (le_max_left a b) (le_max_right a b) f))
      (eqHom E (objEq E F hF (le_refl a) (le_max_left a b)).symm))

theorem Phi_at {a b N : Nat} (ha : a ≤ N) (hb : b ≤ N) (f : Fin a → Fin b) :
    Phi E F hF f = E.comp (eqHom E (objEq E F hF (le_refl b) hb))
      (E.comp ((F N).map (fh ha hb f)) (eqHom E (objEq E F hF (le_refl a) ha).symm)) := by
  have h1 : max a b ≤ max (max a b) N := le_max_left _ _
  have h2 : N ≤ max (max a b) N := le_max_right _ _
  unfold Phi
  rw [mapEq E F hF h1, mapEq E F hF h2]
  simp only [E.comp_assoc]
  rw [eqHom_comp_assoc, eqHom_comp_assoc, eqHom_comp, eqHom_comp]

theorem Phi_comp {a b c : Nat} (f : Fin a → Fin b) (g : Fin b → Fin c) :
    E.comp (Phi E F hF g) (Phi E F hF f) = Phi E F hF (fun x => g (f x)) := by
  have ha : a ≤ max a (max b c) := le_max_left _ _
  have hb : b ≤ max a (max b c) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : c ≤ max a (max b c) := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [Phi_at E F hF hb hc, Phi_at E F hF ha hb, Phi_at E F hF ha hc]
  simp only [E.comp_assoc]
  rw [← E.comp_assoc (eqHom E _) (eqHom E _), eqHom_comp, eqHom_self, E.id_comp,
    ← E.comp_assoc ((F _).map _), ← (F _).map_comp]

theorem Phi_id (a : Nat) : Phi E F hF (fun x : Fin a => x) = E.id (Ob E F a) := by
  rw [Phi_at E F hF (le_refl a) (le_refl a)]
  have : (F a).map (fh (le_refl a) (le_refl a) (fun x : Fin a => x)) = E.id _ :=
    (F a).map_id _
  rw [this, E.id_comp, eqHom_comp]
  exact eqHom_self E _

end phi

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

abbrev finPoset (X : Type u) : DirPoset.{u} where
  Idx := Finset X
  le S T := S ⊆ T
  nonempty := ⟨∅⟩
  refl _ := Finset.Subset.refl _
  trans h1 h2 := Finset.Subset.trans h1 h2
  directed S T := by
    classical
    exact ⟨S ∪ T, Finset.subset_union_left, Finset.subset_union_right⟩

section gcon
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)

noncomputable def PhiS {X Y : Type u} {S : Finset X} {T : Finset Y} (g : S → T) :
    E.Hom (Ob E F S.card) (Ob E F T.card) :=
  Phi E F hF (fun i => T.equivFin (g (S.equivFin.symm i)))

theorem PhiS_comp {X Y Z : Type u} {S : Finset X} {T : Finset Y} {U : Finset Z}
    (f : S → T) (g : T → U) :
    E.comp (PhiS E F hF g) (PhiS E F hF f) = PhiS E F hF (fun x => g (f x)) := by
  unfold PhiS
  rw [Phi_comp]
  congr 1
  funext i
  simp

theorem PhiS_id {X : Type u} (S : Finset X) (g : S → S) (hg : ∀ x, g x = x) :
    PhiS E F hF g = E.id _ := by
  unfold PhiS
  have : (fun i => S.equivFin (g (S.equivFin.symm i))) = fun i => i := by
    funext i
    simp [hg]
  rw [this, Phi_id]

theorem PhiS_ext {X Y : Type u} {S : Finset X} {T : Finset Y} (f g : S → T)
    (h : ∀ x, (f x).1 = (g x).1) : PhiS E F hF f = PhiS E F hF g := by
  have : f = g := funext fun x => Subtype.ext (h x)
  rw [this]

noncomputable abbrev DX (X : Type u) : DirDiag E (finPoset X) where
  obj S := Ob E F (Finset.card S)
  map {S T} h := PhiS E F hF (fun x : ↥(S : Finset X) => (⟨x.1, h x.2⟩ : ↥(T : Finset X)))
  map_refl S := PhiS_id E F hF _ _ (fun _ => rfl)
  map_trans hij hjk := by
    rw [PhiS_comp]

variable (hE : HasDirColims E)

noncomputable def cX (X : Type u) : DirCocone E (DX E F hF X) :=
  Classical.choose (hE (finPoset X) (DX E F hF X))

theorem cX_is (X : Type u) : IsDirColim E (cX E F hF hE X) :=
  Classical.choose_spec (hE (finPoset X) (DX E F hF X))

theorem cX_sub {Y : Type u} {A B : Finset Y} (hAB : A ⊆ B) :
    (cX E F hF hE Y).ι A = E.comp ((cX E F hF hE Y).ι B)
      (PhiS E F hF (fun x : A => (⟨x.1, hAB x.2⟩ : B))) :=
  ((cX E F hF hE Y).comm hAB).symm

theorem ι_congr {X Y : Type u} {S : Finset X} {A B : Finset Y} (ga : S → A) (gb : S → B)
    (h : ∀ x, (ga x).1 = (gb x).1) :
    E.comp ((cX E F hF hE Y).ι A) (PhiS E F hF ga) =
      E.comp ((cX E F hF hE Y).ι B) (PhiS E F hF gb) := by
  classical
  have hA : A ⊆ A ∪ B := Finset.subset_union_left
  have hB : B ⊆ A ∪ B := Finset.subset_union_right
  rw [cX_sub E F hF hE hA, cX_sub E F hF hE hB, E.comp_assoc, E.comp_assoc, PhiS_comp,
    PhiS_comp]
  congr 1
  apply PhiS_ext
  intro x
  exact h x

noncomputable def mapCocone {X Y : Type u} (f : X → Y) : DirCocone E (DX E F hF X) where
  pt := (cX E F hF hE Y).pt
  ι S := by
    classical
    exact E.comp ((cX E F hF hE Y).ι (S.image f))
      (PhiS E F hF (fun x : ↥(S : Finset X) =>
        (⟨f x.1, Finset.mem_image_of_mem f x.2⟩ : ↥(Finset.image f (S : Finset X)))))
  comm {S T} h := by
    classical
    rw [E.comp_assoc, PhiS_comp]
    apply ι_congr
    intro x
    rfl

noncomputable def Gmap {X Y : Type u} (f : X → Y) :
    E.Hom (cX E F hF hE X).pt (cX E F hF hE Y).pt :=
  Classical.choose (cX_is E F hF hE X (mapCocone E F hF hE f))

theorem Gmap_spec {X Y : Type u} (f : X → Y) (S : Finset X) :
    E.comp (Gmap E F hF hE f) ((cX E F hF hE X).ι S) = (mapCocone E F hF hE f).ι S :=
  (Classical.choose_spec (cX_is E F hF hE X (mapCocone E F hF hE f))).1 S

theorem Gmap_uniq {X Y : Type u} (f : X → Y) (u' : E.Hom (cX E F hF hE X).pt (cX E F hF hE Y).pt)
    (h : ∀ S, E.comp u' ((cX E F hF hE X).ι S) = (mapCocone E F hF hE f).ι S) :
    u' = Gmap E F hF hE f :=
  (Classical.choose_spec (cX_is E F hF hE X (mapCocone E F hF hE f))).2 u' h

theorem hom_ext_cX {X : Type u} {P : ObjE} (u₁ u₂ : E.Hom (cX E F hF hE X).pt P)
    (h : ∀ S, E.comp u₁ ((cX E F hF hE X).ι S) = E.comp u₂ ((cX E F hF hE X).ι S)) :
    u₁ = u₂ := by
  let c' : DirCocone E (DX E F hF X) :=
    { pt := P, ι := fun S => E.comp u₂ ((cX E F hF hE X).ι S),
      comm := fun hS => by rw [E.comp_assoc, (cX E F hF hE X).comm hS] }
  obtain ⟨w, -, hw⟩ := cX_is E F hF hE X c'
  rw [hw u₁ h, hw u₂ (fun _ => rfl)]

theorem mapCocone_ι {X Y : Type u} (f : X → Y) (S : Finset X) {B : Finset Y}
    (g : S → B) (hg : ∀ x, (g x).1 = f x.1) :
    (mapCocone E F hF hE f).ι S = E.comp ((cX E F hF hE Y).ι B) (PhiS E F hF g) := by
  classical
  show E.comp _ _ = _
  apply ι_congr
  intro x
  exact (hg x).symm

noncomputable abbrev Gfun : Functor SetCat.{u} E where
  obj X := (cX E F hF hE X).pt
  map f := Gmap E F hF hE f
  map_id X := by
    symm
    apply Gmap_uniq
    intro S
    rw [E.id_comp, mapCocone_ι E F hF hE _ S (fun x => x) (fun _ => rfl), PhiS_id E F hF _ _
      (fun _ => rfl), E.comp_id]
  map_comp {X Y Z} g f := by
    symm
    apply Gmap_uniq
    intro S
    classical
    show E.comp (E.comp (Gmap E F hF hE g) (Gmap E F hF hE f)) _ = _
    rw [E.comp_assoc, Gmap_spec,
      mapCocone_ι E F hF hE f S (fun x => (⟨f x.1, Finset.mem_image_of_mem f x.2⟩ :
        ↥(S.image f))) (fun _ => rfl),
      ← E.comp_assoc, Gmap_spec,
      mapCocone_ι E F hF hE g (S.image f) (fun y => (⟨g y.1, Finset.mem_image_of_mem g y.2⟩ :
        ↥((S.image f).image g))) (fun _ => rfl),
      E.comp_assoc, PhiS_comp,
      mapCocone_ι E F hF hE (SetCat.comp g f) S (fun x => (⟨g (f x.1),
        Finset.mem_image_of_mem g (Finset.mem_image_of_mem f x.2)⟩ : ↥((S.image f).image g)))
        (fun _ => rfl)]

end gcon

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

section alpha
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (hE : HasDirColims E)

theorem card_univ_ulift (k : Nat) : (Finset.univ : Finset (ULift.{u} (Fin k))).card = k := by
  simp

noncomputable def topCocone (k : Nat) : DirCocone E (DX E F hF (ULift.{u} (Fin k))) where
  pt := Ob E F (Finset.univ : Finset (ULift.{u} (Fin k))).card
  ι S := PhiS E F hF (fun x : ↥(S : Finset (ULift.{u} (Fin k))) =>
    (⟨x.1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (ULift.{u} (Fin k)))))
  comm {S T} h := by
    rw [PhiS_comp]

noncomputable def hom0 (k : Nat) :
    E.Hom (cX E F hF hE (ULift.{u} (Fin k))).pt
      (Ob E F (Finset.univ : Finset (ULift.{u} (Fin k))).card) :=
  Classical.choose (cX_is E F hF hE _ (topCocone E F hF k))

theorem hom0_spec (k : Nat) (S : Finset (ULift.{u} (Fin k))) :
    E.comp (hom0 E F hF hE k) ((cX E F hF hE _).ι S) = (topCocone E F hF k).ι S :=
  (Classical.choose_spec (cX_is E F hF hE _ (topCocone E F hF k))).1 S

theorem hom0_inv (k : Nat) :
    E.comp (hom0 E F hF hE k) ((cX E F hF hE (ULift.{u} (Fin k))).ι Finset.univ) = E.id _ := by
  rw [hom0_spec]
  exact PhiS_id E F hF _ _ (fun _ => rfl)

theorem inv_hom0 (k : Nat) :
    E.comp ((cX E F hF hE (ULift.{u} (Fin k))).ι Finset.univ) (hom0 E F hF hE k) = E.id _ := by
  apply hom_ext_cX
  intro S
  rw [E.comp_assoc, hom0_spec, E.id_comp]
  exact (cX_sub E F hF hE (Finset.subset_univ S)).symm

noncomputable def perm (k : Nat) (i : Fin (Finset.univ : Finset (ULift.{u} (Fin k))).card) : Fin k :=
  ((Finset.univ : Finset (ULift.{u} (Fin k))).equivFin.symm i).1.down

noncomputable def perm' (k : Nat) (j : Fin k) : Fin (Finset.univ : Finset (ULift.{u} (Fin k))).card :=
  (Finset.univ : Finset (ULift.{u} (Fin k))).equivFin ⟨ULift.up j, Finset.mem_univ _⟩

theorem perm_perm' (k : Nat) (j : Fin k) : perm.{u} k (perm'.{u} k j) = j := by
  simp only [perm, perm', Equiv.symm_apply_apply]

theorem perm'_perm (k : Nat) (i : Fin (Finset.univ : Finset (ULift.{u} (Fin k))).card) :
    perm'.{u} k (perm.{u} k i) = i := by
  simp only [perm, perm']
  have : (⟨ULift.up ((Finset.univ : Finset (ULift.{u} (Fin k))).equivFin.symm i).1.down,
      Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (ULift.{u} (Fin k)))) =
      (Finset.univ : Finset (ULift.{u} (Fin k))).equivFin.symm i := Subtype.ext rfl
  rw [this, Equiv.apply_symm_apply]

noncomputable def alphaIso (n : Nat) (X : FinObj.{u} n) :
    Iso E (Gfun E F hF hE |>.obj (ULift.{u} (Fin X.down.val))) ((F n).obj X) where
  hom := E.comp (eqHom E (objEq E F hF (le_refl X.down.val) X.down.property).symm)
    (E.comp (Phi E F hF (perm.{u} X.down.val)) (hom0 E F hF hE X.down.val))
  inv := E.comp ((cX E F hF hE (ULift.{u} (Fin X.down.val))).ι Finset.univ)
    (E.comp (Phi E F hF (perm'.{u} X.down.val))
      (eqHom E (objEq E F hF (le_refl X.down.val) X.down.property)))
  hom_inv := by
    simp only [E.comp_assoc]
    rw [← E.comp_assoc (hom0 E F hF hE _), hom0_inv, E.id_comp, ← E.comp_assoc (Phi E F hF _),
      Phi_comp]
    have : (fun x => perm.{u} X.down.val (perm'.{u} X.down.val x)) = fun x => x :=
      funext (perm_perm' _)
    rw [this, Phi_id, E.id_comp, eqHom_comp]
    rfl
  inv_hom := by
    simp only [E.comp_assoc]
    rw [← E.comp_assoc (eqHom E _) (eqHom E _), eqHom_comp, eqHom_self, E.id_comp,
      ← E.comp_assoc (Phi E F hF _), Phi_comp]
    have : (fun x => perm'.{u} X.down.val (perm.{u} X.down.val x)) = fun x => x :=
      funext (perm'_perm _)
    rw [this, Phi_id, E.id_comp]
    exact inv_hom0 E F hF hE _

end alpha

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

theorem tr_eq {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE) {A B Z : ObjE} (h : A = B)
    (g : E.Hom Z A) : (h ▸ g : E.Hom Z B) = E.comp (eqHom E h) g := by
  subst h
  exact (E.id_comp g).symm

section nat
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (hE : HasDirColims E)

theorem Fmap_Phi {n a b : Nat} (ha : a ≤ n) (hb : b ≤ n) (f : Fin a → Fin b) :
    E.comp ((F n).map (fh ha hb f)) (eqHom E (objEq E F hF (le_refl a) ha).symm) =
      E.comp (eqHom E (objEq E F hF (le_refl b) hb).symm) (Phi E F hF f) := by
  rw [Phi_at E F hF ha hb, ← E.comp_assoc, eqHom_comp, eqHom_self, E.id_comp]

theorem alpha_nat' (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n) (f : Fin a → Fin b) :
    E.comp (alphaIso E F hF hE n (fo n b hb)).hom
      (Gmap E F hF hE (fun x : ULift.{u} (Fin a) => (ULift.up (f x.down) : ULift.{u} (Fin b))))
      = E.comp ((F n).map (fh ha hb f)) (alphaIso E F hF hE n (fo n a ha)).hom := by
  classical
  apply hom_ext_cX
  intro S
  rw [E.comp_assoc, Gmap_spec,
    mapCocone_ι E F hF hE _ S (B := Finset.univ) (fun x => ⟨_, Finset.mem_univ _⟩) (fun _ => rfl)]
  simp only [alphaIso, E.comp_assoc]
  rw [← E.comp_assoc (hom0 E F hF hE b) ((cX E F hF hE _).ι Finset.univ), hom0_inv, E.id_comp,
    hom0_spec]
  rw [← E.comp_assoc ((F n).map _), Fmap_Phi E F hF ha hb]
  simp only [topCocone, PhiS, E.comp_assoc]
  rw [Phi_comp, ← E.comp_assoc (Phi E F hF f), Phi_comp, Phi_comp]
  congr 2
  funext i
  simp only [perm]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem alpha_nat (n : Nat) {X Y : FinObj.{u} n} (f : (FinSetLe.{u} n).Hom X Y) :
    E.comp (alphaIso E F hF hE n Y).hom ((functorComp (Gfun E F hF hE) (finSetLeToSet.{u} n)).map f)
      = E.comp ((F n).map f) (alphaIso E F hF hE n X).hom := by
  obtain ⟨⟨a, ha⟩⟩ := X
  obtain ⟨⟨b, hb⟩⟩ := Y
  obtain ⟨f⟩ := f
  exact alpha_nat' E F hF hE n a b ha hb f

end nat

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

section setfacts
variable {I : DirPoset.{u}} (X : DirDiag SetCat.{u} I)

theorem smap_trans {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k) (x : X.obj i) :
    X.map (I.trans hij hjk) x = X.map hjk (X.map hij x) :=
  congrFun (X.map_trans hij hjk) x

theorem srel_equiv : Equivalence (SRel X) := by
  refine ⟨fun a => ⟨a.1, I.refl _, I.refl _, rfl⟩, fun ⟨k, ha, hb, e⟩ => ⟨k, hb, ha, e.symm⟩, ?_⟩
  rintro a b c ⟨k, ha, hb, e⟩ ⟨k', hb', hc, e'⟩
  obtain ⟨m, h1, h2⟩ := I.directed k k'
  refine ⟨m, I.trans ha h1, I.trans hc h2, ?_⟩
  rw [smap_trans X ha h1, smap_trans X hc h2, e, ← e', ← smap_trans X hb h1, ← smap_trans X hb' h2]

variable {X} (c : DirCocone SetCat.{u} X) (hc : IsDirColim SetCat.{u} c)
include hc

theorem set_surj (y : c.pt) : ∃ i x, c.ι i x = y := by
  obtain ⟨uu, hu, -⟩ := hc (setColim X)
  obtain ⟨v, hv, -⟩ := setColim_is X c
  obtain ⟨w, -, hw⟩ := hc c
  have e1 : (fun z => v (uu z)) = w := hw _ (fun i => by
    funext x
    have h1 := congrFun (hu i) x
    have h2 := congrFun (hv i) x
    simp only at h1 h2 ⊢
    rw [h1]
    exact h2)
  have e2 : (fun z => z) = w := hw _ (fun i => rfl)
  obtain ⟨⟨i, x⟩, hx⟩ := Quot.exists_rep (uu y)
  refine ⟨i, x, ?_⟩
  have h2 := congrFun (hv i) x
  have h3 := congrFun (e1.trans e2.symm) y
  simp only at h2 h3
  rw [← h3, ← h2]
  show v (Quot.mk _ ⟨i, x⟩) = _
  rw [hx]

theorem set_eq {i j : I.Idx} (x : X.obj i) (y : X.obj j) (h : c.ι i x = c.ι j y) :
    SRel X ⟨i, x⟩ ⟨j, y⟩ := by
  obtain ⟨uu, hu, -⟩ := hc (setColim X)
  have h1 : uu (c.ι i x) = Quot.mk (SRel X) ⟨i, x⟩ := congrFun (hu i) x
  have h2 : uu (c.ι j y) = Quot.mk (SRel X) ⟨j, y⟩ := congrFun (hu j) y
  have : (Quot.mk (SRel X) ⟨i, x⟩) = Quot.mk (SRel X) ⟨j, y⟩ := by
    rw [← h1, ← h2]
    show uu (c.ι i x) = uu (c.ι j y)
    rw [h]
  exact (srel_equiv X).eqvGen_iff.1 (Quot.eqvGen_exact this)

end setfacts

section pres
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (hE : HasDirColims E)
    {I : DirPoset.{u}} (X : DirDiag SetCat.{u} I)
    (c' : DirCocone E (mapDirDiag (Gfun E F hF hE) X))

noncomputable def cι (i : I.Idx) : E.Hom (cX E F hF hE (X.obj i)).pt c'.pt := c'.ι i

theorem cι_comm {i k : I.Idx} (h : I.le i k) :
    E.comp (cι E F hF hE X c' k) (Gmap E F hF hE (X.map h)) = cι E F hF hE X c' i :=
  c'.comm h

noncomputable def psi {Z : Type u} {R : Finset Z} (i : I.Idx) {B : Finset (X.obj i)} (m : R → B) :
    E.Hom (Ob E F R.card) c'.pt :=
  E.comp (cι E F hF hE X c' i)
    (E.comp ((cX E F hF hE (X.obj i)).ι B) (PhiS E F hF m))

theorem psi_congr {Z : Type u} {R : Finset Z} (i : I.Idx) {B B' : Finset (X.obj i)} (m : R → B)
    (m' : R → B') (h : ∀ r, (m r).1 = (m' r).1) :
    psi E F hF hE X c' i m = psi E F hF hE X c' i m' := by
  unfold psi
  congr 1
  exact ι_congr E F hF hE m m' h

theorem psi_comp {Z W : Type u} {R : Finset Z} {R' : Finset W} (i : I.Idx) {B : Finset (X.obj i)}
    (m : R → B) (g : R' → R) :
    E.comp (psi E F hF hE X c' i m) (PhiS E F hF g) = psi E F hF hE X c' i (fun x => m (g x)) := by
  unfold psi
  rw [E.comp_assoc, E.comp_assoc, PhiS_comp]

theorem psi_push {Z : Type u} {R : Finset Z} {i k : I.Idx} (h : I.le i k) {B : Finset (X.obj i)}
    {B' : Finset (X.obj k)} (m : R → B) (m' : R → B') (hm : ∀ r, (m' r).1 = X.map h (m r).1) :
    psi E F hF hE X c' i m = psi E F hF hE X c' k m' := by
  classical
  unfold psi
  rw [← cι_comm E F hF hE X c' h, E.comp_assoc]
  congr 1
  rw [← E.comp_assoc, Gmap_spec, mapCocone_ι E F hF hE (X.map h) B
    (fun x => ⟨X.map h x.1, Finset.mem_image_of_mem _ x.2⟩) (fun _ => rfl), E.comp_assoc,
    PhiS_comp]
  apply ι_congr
  intro r
  exact (hm r).symm

variable {c : DirCocone SetCat.{u} X} (hc : IsDirColim SetCat.{u} c)

include hc in
theorem psi_eq {Z : Type u} {R : Finset Z} {i j : I.Idx} {B : Finset (X.obj i)}
    {B' : Finset (X.obj j)} (m : R → B) (m' : R → B')
    (hm : ∀ r, c.ι i (m r).1 = c.ι j (m' r).1) :
    psi E F hF hE X c' i m = psi E F hF hE X c' j m' := by
  classical
  have hs : ∀ r, SRel X ⟨i, (m r).1⟩ ⟨j, (m' r).1⟩ := fun r => set_eq c hc _ _ (hm r)
  choose kr hir hjr er using hs
  obtain ⟨K, hK⟩ := upper_bound I (insert i (insert j (Finset.univ.image kr)))
  have hiK : I.le i K := hK i (by simp)
  have hjK : I.le j K := hK j (by simp)
  have hrK : ∀ r, I.le (kr r) K := fun r => hK _ (by simp)
  have key : ∀ r, X.map hjK (m' r).1 = X.map hiK (m r).1 := by
    intro r
    have e1 : X.map hiK (m r).1 = X.map (I.trans (hir r) (hrK r)) (m r).1 := rfl
    have e2 : X.map hjK (m' r).1 = X.map (I.trans (hjr r) (hrK r)) (m' r).1 := rfl
    rw [e1, e2, smap_trans X (hir r) (hrK r), smap_trans X (hjr r) (hrK r)]
    exact congrArg (X.map (hrK r)) (er r).symm
  let B'' : Finset (X.obj K) := Finset.univ.image (fun r : R => X.map hiK (m r).1)
  let m'' : R → B'' := fun r => ⟨X.map hiK (m r).1, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
  rw [psi_push E F hF hE X c' hiK m m'' (fun _ => rfl),
    psi_push E F hF hE X c' hjK m' m'' (fun r => (key r).symm)]

end pres

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

section pres2
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (hE : HasDirColims E)
    {I : DirPoset.{u}} {X : DirDiag SetCat.{u} I}
    {c : DirCocone SetCat.{u} X} (hc : IsDirColim SetCat.{u} c)

include hc in
theorem lift_exists (S : Finset c.pt) : ∃ (i : I.Idx) (ℓ : S → X.obj i), ∀ s, c.ι i (ℓ s) = s.1 := by
  classical
  have hs := fun s : S => set_surj c hc s.1
  choose is xs hxs using hs
  obtain ⟨K, hK⟩ := upper_bound I (Finset.univ.image is)
  refine ⟨K, fun s => X.map (hK _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))) (xs s),
    fun s => ?_⟩
  rw [← hxs s]
  exact congrFun (c.comm _) (xs s)

noncomputable def sI (S : Finset c.pt) : I.Idx := Classical.choose (lift_exists hc S)

noncomputable def sL (S : Finset c.pt) : S → X.obj (sI hc S) :=
  Classical.choose (Classical.choose_spec (lift_exists hc S))

theorem sL_spec (S : Finset c.pt) (s : S) : c.ι (sI hc S) (sL hc S s) = s.1 :=
  Classical.choose_spec (Classical.choose_spec (lift_exists hc S)) s

noncomputable def sB (S : Finset c.pt) : Finset (X.obj (sI hc S)) := by
  classical
  exact Finset.univ.image (sL hc S)

theorem mem_sB (S : Finset c.pt) (s : S) : sL hc S s ∈ sB hc S := by
  classical
  unfold sB
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

noncomputable def sM (S : Finset c.pt) (s : S) : sB hc S :=
  ⟨sL hc S s, mem_sB hc S s⟩

variable (c' : DirCocone E (mapDirDiag (Gfun E F hF hE) X))

noncomputable def cS : DirCocone E (DX E F hF c.pt) where
  pt := c'.pt
  ι S := psi E F hF hE X c' (sI hc S) (sM hc S)
  comm {S T} h := by
    show E.comp (psi E F hF hE X c' _ _) (PhiS E F hF (fun x : S => (⟨x.1, h x.2⟩ : T))) = _
    rw [psi_comp]
    apply psi_eq E F hF hE X c' hc
    intro s
    show c.ι _ (sL hc T _) = c.ι _ (sL hc S s)
    rw [sL_spec, sL_spec]

theorem exist_part (w : E.Hom (cX E F hF hE c.pt).pt c'.pt)
    (hw1 : ∀ S, E.comp w ((cX E F hF hE c.pt).ι S) = psi E F hF hE X c' (sI hc S) (sM hc S))
    (i : I.Idx) : E.comp w (Gmap E F hF hE (c.ι i)) = cι E F hF hE X c' i := by
  classical
  apply hom_ext_cX
  intro T
  rw [E.comp_assoc, Gmap_spec, mapCocone_ι E F hF hE (c.ι i) T
    (fun t => (⟨c.ι i t.1, Finset.mem_image_of_mem _ t.2⟩ : ↥(T.image (c.ι i)))) (fun _ => rfl),
    ← E.comp_assoc, hw1]
  have e : E.comp (cι E F hF hE X c' i) ((cX E F hF hE (X.obj i)).ι T) =
      psi E F hF hE X c' i (fun t : T => t) := by
    unfold psi
    rw [PhiS_id E F hF _ _ (fun _ => rfl), E.comp_id]
  rw [e, psi_comp]
  apply psi_eq E F hF hE X c' hc
  intro t
  show c.ι _ (sL hc _ _) = c.ι i t.1
  rw [sL_spec]

theorem uniq_part (S : Finset c.pt) (u' : E.Hom (cX E F hF hE c.pt).pt c'.pt)
    (hu : E.comp u' (Gmap E F hF hE (c.ι (sI hc S))) = cι E F hF hE X c' (sI hc S)) :
    E.comp u' ((cX E F hF hE c.pt).ι S) = psi E F hF hE X c' (sI hc S) (sM hc S) := by
  have gmem : ∀ b : sB hc S, c.ι (sI hc S) b.1 ∈ S := by
    classical
    intro b
    have hb := b.2
    unfold sB at hb
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hb
    rw [← hs, sL_spec]
    exact s.2
  unfold psi
  rw [← hu, E.comp_assoc, ← E.comp_assoc (Gmap E F hF hE _), Gmap_spec,
    mapCocone_ι E F hF hE _ _ (B := S) (fun b => ⟨c.ι (sI hc S) b.1, gmem b⟩) (fun _ => rfl),
    E.comp_assoc, PhiS_comp, PhiS_id E F hF _ _ (fun x => Subtype.ext (sL_spec hc S x)),
    E.comp_id]

end pres2

theorem gfun_preserves {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (hE : HasDirColims E) : PreservesDirColims (Gfun E F hF hE) := by
  intro I X c hc c'
  obtain ⟨w, hw1, hw2⟩ := cX_is E F hF hE c.pt (cS E F hF hE hc c')
  exact ⟨w, fun i => exist_part E F hF hE hc c' w hw1 i,
    fun u' hu' => hw2 u' (fun S => uniq_part E F hF hE hc c' S u' (hu' _))⟩

theorem alpha_tr {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE) (hE : HasDirColims E)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (n m : Nat) (h : n ≤ m) (X : FinObj.{u} n)
    (e : (F m).obj ((finSetLeIncl.{u} h).obj X) = (F n).obj X) :
    E.comp (eqHom E e) (alphaIso E F hF hE m ((finSetLeIncl.{u} h).obj X)).hom =
      (alphaIso E F hF hE n X).hom := by
  obtain ⟨⟨a, ha⟩⟩ := X
  unfold alphaIso
  exact eqHom_comp_assoc E _ _ _

theorem part2_exists {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE) (hE : HasDirColims E)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n) :
    ∃ (G : Functor SetCat.{u} E), PreservesDirColims G ∧ CoconeNatIso E F hF G := by
  refine ⟨Gfun E F hF hE, gfun_preserves E F hF hE,
    fun n => { app := fun X => alphaIso E F hF hE n X,
               naturality := fun f => alpha_nat E F hF hE n f }, ?_⟩
  intro n m h X
  exact (tr_eq E _ _).trans (alpha_tr E hE F hF n m h X _)

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

theorem colim_ext {Obj : Type w₁} {C : Cat.{w₁, u} Obj} {I : DirPoset.{u}} {D : DirDiag C I}
    {c : DirCocone C D} (hc : IsDirColim C c) {P : Obj} (u₁ u₂ : C.Hom c.pt P)
    (h : ∀ i, C.comp u₁ (c.ι i) = C.comp u₂ (c.ι i)) : u₁ = u₂ := by
  let c' : DirCocone C D :=
    { pt := P, ι := fun i => C.comp u₂ (c.ι i),
      comm := fun hS => by rw [C.comp_assoc, c.comm hS] }
  obtain ⟨w, -, hw⟩ := hc c'
  rw [hw u₁ h, hw u₂ (fun _ => rfl)]

def DY (Y : Type u) : DirDiag SetCat.{u} (finPoset Y) where
  obj S := ↥(S : Finset Y)
  map {S T} h := fun x => (⟨x.1, h x.2⟩ : ↥(T : Finset Y))
  map_refl _ := rfl
  map_trans _ _ := rfl

def cY (Y : Type u) : DirCocone SetCat.{u} (DY Y) where
  pt := Y
  ι S := fun x => x.1
  comm _ := rfl

theorem cY_is (Y : Type u) : IsDirColim SetCat.{u} (cY Y) := by
  intro c'
  refine ⟨fun y => c'.ι {y} ⟨y, Finset.mem_singleton_self y⟩, fun S => ?_, fun u' hu' => ?_⟩
  · funext s
    have hs : ({s.1} : Finset Y) ⊆ S := Finset.singleton_subset_iff.2 s.2
    exact (congrFun (c'.comm hs) ⟨s.1, Finset.mem_singleton_self _⟩).symm
  · funext y
    exact congrFun (hu' {y}) ⟨y, Finset.mem_singleton_self y⟩

section gsec
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE) (G : Functor SetCat.{u} E)
    (hp : PreservesDirColims G)
include hp

theorem Gext (Y : Type u) {P : ObjE} (u₁ u₂ : E.Hom (G.obj Y) P)
    (h : ∀ S : Finset Y, E.comp u₁ (G.map (fun x : ↥S => x.1)) =
      E.comp u₂ (G.map (fun x : ↥S => x.1))) : u₁ = u₂ :=
  colim_ext (hp _ _ (cY Y) (cY_is Y)) u₁ u₂ h

theorem Gdesc (Y : Type u) {P : ObjE} (φ : ∀ S : Finset Y, E.Hom (G.obj {x // x ∈ S}) P)
    (hφ : ∀ (S T : Finset Y) (h : S ⊆ T),
      E.comp (φ T) (G.map (fun x : ↥S => (⟨x.1, h x.2⟩ : ↥T))) = φ S) :
    ∃ u : E.Hom (G.obj Y) P, ∀ S : Finset Y, E.comp u (G.map (fun x : ↥S => x.1)) = φ S := by
  let c' : DirCocone E (mapDirDiag G (DY Y)) :=
    { pt := P, ι := φ, comm := fun {S T} h => hφ S T h }
  obtain ⟨u, hu, -⟩ := hp _ _ (cY Y) (cY_is Y) c'
  exact ⟨u, hu⟩

end gsec

section bsec
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (G : Functor SetCat.{u} E)
    (α : ∀ n : Nat, NatIso (functorComp G (finSetLeToSet.{u} n)) (F n))
    (hα : ∀ (n m : Nat) (h : n ≤ m) (X : FinObj.{u} n),
      (congrFun (congrArg Functor.obj (hF n m h)) X ▸
        ((α m).app ((finSetLeIncl.{u} h).obj X)).hom) =
      ((α n).app X).hom)

def aN (N a : Nat) (h : a ≤ N) : E.Hom (G.obj (ULift.{u} (Fin a))) ((F N).obj (fo N a h)) :=
  ((α N).app (fo N a h)).hom

def bh (a : Nat) : E.Hom (G.obj (ULift.{u} (Fin a))) (Ob E F a) := ((α a).app (fo a a le_rfl)).hom

def bI (a : Nat) : E.Hom (Ob E F a) (G.obj (ULift.{u} (Fin a))) := ((α a).app (fo a a le_rfl)).inv

theorem bI_bh (a : Nat) : E.comp (bI E F G α a) (bh E F G α a) = E.id _ :=
  ((α a).app (fo a a le_rfl)).inv_hom

theorem bh_bI (a : Nat) : E.comp (bh E F G α a) (bI E F G α a) = E.id _ :=
  ((α a).app (fo a a le_rfl)).hom_inv

include hα in
theorem bh_level (a N : Nat) (h : a ≤ N) :
    bh E F G α a = E.comp (eqHom E (objEq E F hF (le_refl a) h)) (aN E F G α N a h) :=
  ((tr_eq E _ _).symm.trans (hα a N h (fo a a le_rfl))).symm

theorem aN_nat {N a b : Nat} (ha : a ≤ N) (hb : b ≤ N) (f : Fin a → Fin b) :
    E.comp (aN E F G α N b hb)
      (G.map (fun x : ULift.{u} (Fin a) => (ULift.up (f x.down) : ULift.{u} (Fin b)))) =
    E.comp ((F N).map (fh ha hb f)) (aN E F G α N a ha) :=
  (α N).naturality (fh ha hb f)

include hα in
theorem bh_nat {a b : Nat} (f : Fin a → Fin b) :
    E.comp (bh E F G α b)
      (G.map (fun x : ULift.{u} (Fin a) => (ULift.up (f x.down) : ULift.{u} (Fin b)))) =
    E.comp (Phi E F hF f) (bh E F G α a) := by
  have ha : a ≤ max a b := le_max_left _ _
  have hb : b ≤ max a b := le_max_right _ _
  rw [bh_level E F hF G α hα b _ hb, bh_level E F hF G α hα a _ ha, Phi_at E F hF ha hb,
    E.comp_assoc, aN_nat]
  simp only [E.comp_assoc]
  rw [eqHom_comp_assoc, eqHom_self, E.id_comp]

noncomputable def eS {Y : Type u} (S : Finset Y) (s : ↥S) : ULift.{u} (Fin S.card) := ULift.up (S.equivFin s)

noncomputable def eS' {Y : Type u} (S : Finset Y) (i : ULift.{u} (Fin S.card)) : ↥S :=
  S.equivFin.symm i.down

noncomputable def gh {Y : Type u} (S : Finset Y) : E.Hom (G.obj ↥S) (Ob E F S.card) :=
  E.comp (bh E F G α S.card) (G.map (eS S))

noncomputable def gi {Y : Type u} (S : Finset Y) : E.Hom (Ob E F S.card) (G.obj ↥S) :=
  E.comp (G.map (eS' S)) (bI E F G α S.card)

theorem gi_gh {Y : Type u} (S : Finset Y) : E.comp (gi E F G α S) (gh E F G α S) = E.id _ := by
  unfold gi gh
  rw [E.comp_assoc, ← E.comp_assoc (bI E F G α _), bI_bh, E.id_comp]
  show E.comp (G.map (eS' S)) (G.map (eS S)) = _
  rw [← G.map_comp]
  have : SetCat.comp (eS' S) (eS S) = SetCat.id _ := by
    funext s
    simp [eS, eS']
  rw [this, G.map_id]

theorem gh_gi {Y : Type u} (S : Finset Y) : E.comp (gh E F G α S) (gi E F G α S) = E.id _ := by
  unfold gi gh
  rw [E.comp_assoc, ← E.comp_assoc (G.map (eS S)), ← G.map_comp]
  have : SetCat.comp (eS S) (eS' S) = SetCat.id _ := by
    funext s
    simp [eS, eS']
  rw [this, G.map_id, E.id_comp, bh_bI]

include hα in
theorem gh_nat {Y Z : Type u} {S : Finset Y} {T : Finset Z} (g : ↥S → ↥T) :
    E.comp (gh E F G α T) (G.map g) = E.comp (PhiS E F hF g) (gh E F G α S) := by
  unfold gh PhiS
  have e : (fun s => eS T (g s)) = SetCat.comp
      (fun x : ULift.{u} (Fin S.card) => (ULift.up (T.equivFin (g (S.equivFin.symm x.down))) :
        ULift.{u} (Fin T.card))) (eS S) := by
    funext s
    simp [eS]
  rw [E.comp_assoc, ← G.map_comp]
  show E.comp _ (G.map (fun s => eS T (g s))) = _
  rw [e, G.map_comp, ← E.comp_assoc,
    bh_nat E F hF G α hα (fun i => T.equivFin (g (S.equivFin.symm i))), E.comp_assoc]

include hα in
theorem gi_nat {Y Z : Type u} {S : Finset Y} {T : Finset Z} (g : ↥S → ↥T) :
    E.comp (gi E F G α T) (PhiS E F hF g) = E.comp (G.map g) (gi E F G α S) := by
  have h1 := gh_nat E F hF G α hα g
  calc E.comp (gi E F G α T) (PhiS E F hF g)
      = E.comp (gi E F G α T) (E.comp (E.comp (PhiS E F hF g) (gh E F G α S)) (gi E F G α S)) := by
        rw [E.comp_assoc, gh_gi, E.comp_id]
    _ = E.comp (E.comp (gi E F G α T) (gh E F G α T)) (E.comp (G.map g) (gi E F G α S)) := by
        rw [← h1]
        simp only [E.comp_assoc]
    _ = E.comp (G.map g) (gi E F G α S) := by rw [gi_gh, E.id_comp]

end bsec

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

section usec
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (G₁ : Functor SetCat.{u} E)
    (α₁ : ∀ n : Nat, NatIso (functorComp G₁ (finSetLeToSet.{u} n)) (F n))
    (hα₁ : ∀ (n m : Nat) (h : n ≤ m) (X : FinObj.{u} n),
      (congrFun (congrArg Functor.obj (hF n m h)) X ▸
        ((α₁ m).app ((finSetLeIncl.{u} h).obj X)).hom) =
      ((α₁ n).app X).hom)
    (hp₁ : PreservesDirColims G₁)
    (G₂ : Functor SetCat.{u} E)
    (α₂ : ∀ n : Nat, NatIso (functorComp G₂ (finSetLeToSet.{u} n)) (F n))
    (hα₂ : ∀ (n m : Nat) (h : n ≤ m) (X : FinObj.{u} n),
      (congrFun (congrArg Functor.obj (hF n m h)) X ▸
        ((α₂ m).app ((finSetLeIncl.{u} h).obj X)).hom) =
      ((α₂ n).app X).hom)

noncomputable def th {Y : Type u} (S : Finset Y) : E.Hom (G₁.obj ↥S) (G₂.obj ↥S) :=
  E.comp (gi E F G₂ α₂ S) (gh E F G₁ α₁ S)

include hα₁ hα₂ in
theorem th_nat {Y Z : Type u} {S : Finset Y} {T : Finset Z} (g : ↥S → ↥T) :
    E.comp (th E F G₁ α₁ G₂ α₂ T) (G₁.map g) = E.comp (G₂.map g) (th E F G₁ α₁ G₂ α₂ S) := by
  unfold th
  rw [E.comp_assoc, gh_nat E F hF G₁ α₁ hα₁, ← E.comp_assoc, gi_nat E F hF G₂ α₂ hα₂,
    E.comp_assoc]

include hα₁ hα₂ in
theorem th_cocone (Y : Type u) (S T : Finset Y) (h : S ⊆ T) :
    E.comp (E.comp (G₂.map (fun x : ↥T => x.1)) (th E F G₁ α₁ G₂ α₂ T))
      (G₁.map (fun x : ↥S => (⟨x.1, h x.2⟩ : ↥T))) =
    E.comp (G₂.map (fun x : ↥S => x.1)) (th E F G₁ α₁ G₂ α₂ S) := by
  rw [E.comp_assoc, th_nat E F hF G₁ α₁ hα₁ G₂ α₂ hα₂, ← E.comp_assoc, ← G₂.map_comp]

include hα₁ hα₂ hp₁ in
theorem TH_ex (Y : Type u) : ∃ w : E.Hom (G₁.obj Y) (G₂.obj Y), ∀ S : Finset Y,
    E.comp w (G₁.map (fun x : ↥S => x.1)) =
      E.comp (G₂.map (fun x : ↥S => x.1)) (th E F G₁ α₁ G₂ α₂ S) :=
  Gdesc E G₁ hp₁ Y _ (th_cocone E F hF G₁ α₁ hα₁ G₂ α₂ hα₂ Y)

noncomputable def TH (Y : Type u) : E.Hom (G₁.obj Y) (G₂.obj Y) :=
  Classical.choose (TH_ex E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ Y)

theorem TH_spec (Y : Type u) (S : Finset Y) :
    E.comp (TH E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ Y) (G₁.map (fun x : ↥S => x.1)) =
      E.comp (G₂.map (fun x : ↥S => x.1)) (th E F G₁ α₁ G₂ α₂ S) :=
  Classical.choose_spec (TH_ex E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ Y) S

theorem th_th {Y : Type u} (S : Finset Y) :
    E.comp (th E F G₂ α₂ G₁ α₁ S) (th E F G₁ α₁ G₂ α₂ S) = E.id _ := by
  unfold th
  rw [E.comp_assoc, ← E.comp_assoc (gh E F G₂ α₂ S), gh_gi, E.id_comp, gi_gh]

theorem TH_TH (hp₂ : PreservesDirColims G₂) (Y : Type u) :
    E.comp (TH E F hF G₂ α₂ hα₂ hp₂ G₁ α₁ hα₁ Y) (TH E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ Y) =
      E.id _ := by
  apply Gext E G₁ hp₁ Y
  intro S
  rw [E.comp_assoc, TH_spec, ← E.comp_assoc, TH_spec, E.comp_assoc, th_th, E.comp_id, E.id_comp]

theorem TH_nat {Y Y' : Type u} (f : Y → Y') :
    E.comp (TH E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ Y') (G₁.map f) =
      E.comp (G₂.map f) (TH E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ Y) := by
  classical
  apply Gext E G₁ hp₁ Y
  intro S
  let fS : ↥S → ↥(S.image f) := fun x => ⟨f x.1, Finset.mem_image_of_mem f x.2⟩
  rw [E.comp_assoc, ← G₁.map_comp,
    show SetCat.comp f (fun x : ↥S => x.1) = SetCat.comp (fun x : ↥(S.image f) => x.1) fS from rfl,
    G₁.map_comp, ← E.comp_assoc, TH_spec, E.comp_assoc, th_nat E F hF G₁ α₁ hα₁ G₂ α₂ hα₂,
    ← E.comp_assoc, ← G₂.map_comp, E.comp_assoc, TH_spec, ← E.comp_assoc, ← G₂.map_comp]

end usec

theorem part2_uniq {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hF : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (G₁ G₂ : Functor SetCat.{u} E) (hp₁ : PreservesDirColims G₁) (hp₂ : PreservesDirColims G₂)
    (h₁ : CoconeNatIso E F hF G₁) (h₂ : CoconeNatIso E F hF G₂) : Nonempty (NatIso G₁ G₂) := by
  obtain ⟨α₁, hα₁⟩ := h₁
  obtain ⟨α₂, hα₂⟩ := h₂
  refine ⟨⟨fun Y => ⟨TH E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ Y, TH E F hF G₂ α₂ hα₂ hp₂ G₁ α₁ hα₁ Y,
    TH_TH E F hF G₂ α₂ hα₂ hp₂ G₁ α₁ hα₁ hp₁ Y, TH_TH E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ hp₂ Y⟩,
    fun f => TH_nat E F hF G₁ α₁ hα₁ hp₁ G₂ α₂ hα₂ f⟩⟩

end OMA.S_mo_267808.Pf
namespace OMA.S_mo_267808.Pf

section p4
variable {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)

abbrev Arr (i : I.Idx) : Type u := Σ X : D.Obj i, Σ Y : D.Obj i, (D.cat i).Hom X Y

theorem sig_of_tr {i : I.Idx} {X X' Y Y' : D.Obj i} (eX : X' = X) (eY : Y' = Y)
    (g : (D.cat i).Hom X' Y') (f : (D.cat i).Hom X Y) (h : eY ▸ eX ▸ g = f) :
    (⟨X', Y', g⟩ : Arr D i) = ⟨X, Y, f⟩ := by
  subst eX; subst eY; subst h; rfl

def pushA {i k : I.Idx} (h : I.le i k) (a : Arr D i) : Arr D k :=
  ⟨(D.map h).obj a.1, (D.map h).obj a.2.1, (D.map h).map a.2.2⟩

theorem pushA_refl {i : I.Idx} (a : Arr D i) : pushA D (I.refl i) a = a :=
  sig_of_tr D _ _ _ _ (D.map_refl_map i a.2.2)

theorem pushA_trans {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k) (a : Arr D i) :
    pushA D (I.trans hij hjk) a = pushA D hjk (pushA D hij a) :=
  sig_of_tr D _ _ _ _ (D.map_trans_map hij hjk a.2.2)


def OR (a b : Σ i : I.Idx, D.Obj i) : Prop :=
  ∃ (k : I.Idx) (ha : I.le a.1 k) (hb : I.le b.1 k), (D.map ha).obj a.2 = (D.map hb).obj b.2

theorem OR_push {a b : Σ i : I.Idx, D.Obj i} (h : OR D a b) :
    ∃ N, I.le a.1 N ∧ I.le b.1 N ∧ ∀ M (_ : I.le N M) (ha : I.le a.1 M) (hb : I.le b.1 M),
      (D.map ha).obj a.2 = (D.map hb).obj b.2 := by
  obtain ⟨N, ha, hb, e⟩ := h
  refine ⟨N, ha, hb, fun M hNM ha' hb' => ?_⟩
  calc (D.map ha').obj a.2 = (D.map hNM).obj ((D.map ha).obj a.2) := D.map_trans_obj ha hNM a.2
    _ = (D.map hNM).obj ((D.map hb).obj b.2) := by rw [e]
    _ = (D.map hb').obj b.2 := (D.map_trans_obj hb hNM b.2).symm

theorem OR_equiv : Equivalence (OR D) := by
  refine ⟨fun a => ⟨a.1, I.refl _, I.refl _, rfl⟩, fun ⟨k, ha, hb, e⟩ => ⟨k, hb, ha, e.symm⟩, ?_⟩
  intro a b c h1 h2
  obtain ⟨N1, ha1, hb1, e1⟩ := OR_push D h1
  obtain ⟨N2, hb2, hc2, e2⟩ := OR_push D h2
  obtain ⟨M, h1M, h2M⟩ := I.directed N1 N2
  exact ⟨M, I.trans ha1 h1M, I.trans hc2 h2M,
    (e1 M h1M _ (I.trans hb1 h1M)).trans (e2 M h2M _ _)⟩

def ObjC : Type u := Quot (OR D)

def cls (i : I.Idx) (X : D.Obj i) : ObjC D := Quot.mk _ ⟨i, X⟩

theorem cls_push {i k : I.Idx} (h : I.le i k) (X : D.Obj i) : cls D k ((D.map h).obj X) = cls D i X :=
  Quot.sound ⟨k, I.refl k, h, D.map_refl_obj k _⟩

theorem cls_eq {i j : I.Idx} {X : D.Obj i} {Y : D.Obj j} (h : cls D i X = cls D j Y) :
    OR D ⟨i, X⟩ ⟨j, Y⟩ :=
  (OR_equiv D).eqvGen_iff.1 (Quot.eqvGen_exact h)

abbrev A2 : Type u := Σ k : I.Idx, Arr D k

def AR (a b : A2 D) : Prop :=
  ∃ (K : I.Idx) (ha : I.le a.1 K) (hb : I.le b.1 K), pushA D ha a.2 = pushA D hb b.2

theorem AR_push {a b : A2 D} (h : AR D a b) :
    ∃ N, I.le a.1 N ∧ I.le b.1 N ∧ ∀ M (_ : I.le N M) (ha : I.le a.1 M) (hb : I.le b.1 M),
      pushA D ha a.2 = pushA D hb b.2 := by
  obtain ⟨N, ha, hb, e⟩ := h
  refine ⟨N, ha, hb, fun M hNM ha' hb' => ?_⟩
  calc pushA D ha' a.2 = pushA D hNM (pushA D ha a.2) := pushA_trans D ha hNM a.2
    _ = pushA D hNM (pushA D hb b.2) := by rw [e]
    _ = pushA D hb' b.2 := (pushA_trans D hb hNM b.2).symm

theorem AR_equiv : Equivalence (AR D) := by
  refine ⟨fun a => ⟨a.1, I.refl _, I.refl _, rfl⟩, fun ⟨k, ha, hb, e⟩ => ⟨k, hb, ha, e.symm⟩, ?_⟩
  intro a b c h1 h2
  obtain ⟨N1, ha1, hb1, e1⟩ := AR_push D h1
  obtain ⟨N2, hb2, hc2, e2⟩ := AR_push D h2
  obtain ⟨M, h1M, h2M⟩ := I.directed N1 N2
  exact ⟨M, I.trans ha1 h1M, I.trans hc2 h2M,
    (e1 M h1M _ (I.trans hb1 h1M)).trans (e2 M h2M _ _)⟩

theorem AR_of_push {k K : I.Idx} (h : I.le k K) (a : Arr D k) : AR D ⟨K, pushA D h a⟩ ⟨k, a⟩ :=
  ⟨K, I.refl K, h, pushA_refl D _⟩

def src (a : A2 D) : ObjC D := cls D a.1 a.2.1
def tgt (a : A2 D) : ObjC D := cls D a.1 a.2.2.1

abbrev HS (p q : ObjC D) : Type u := {a : A2 D // src D a = p ∧ tgt D a = q}

def HomC (p q : ObjC D) : Type u := Quot (fun a b : HS D p q => AR D a.1 b.1)

def hmk {p q : ObjC D} (a : A2 D) (h1 : src D a = p) (h2 : tgt D a = q) : HomC D p q :=
  Quot.mk _ ⟨a, h1, h2⟩

theorem hmk_eq {p q : ObjC D} {a b : A2 D} (h1 : src D a = p) (h2 : tgt D a = q)
    (h1' : src D b = p) (h2' : tgt D b = q) (h : AR D a b) : hmk D a h1 h2 = hmk D b h1' h2' :=
  Quot.sound h

def compA {k : I.Idx} (g f : Arr D k) (e : f.2.1 = g.1) : Arr D k :=
  ⟨f.1, g.2.1, (D.cat k).comp g.2.2 ((D.cat k).comp (eqHom _ e) f.2.2)⟩

theorem pushA_comp {k K : I.Idx} (h : I.le k K) (g f : Arr D k) (e : f.2.1 = g.1) :
    pushA D h (compA D g f e) = compA D (pushA D h g) (pushA D h f) (congrArg (D.map h).obj e) := by
  simp only [pushA, compA, Functor.map_comp, map_eqHom]

theorem compA_congr {k : I.Idx} {g1 g2 f1 f2 : Arr D k} (hg : g1 = g2) (hf : f1 = f2)
    (e1 : f1.2.1 = g1.1) (e2 : f2.2.1 = g2.1) : compA D g1 f1 e1 = compA D g2 f2 e2 := by
  subst hg; subst hf; rfl

theorem compA_idl {k : I.Idx} (Z : D.Obj k) (g f : Arr D k) (hg : g = ⟨Z, Z, (D.cat k).id Z⟩)
    (e : f.2.1 = g.1) : compA D g f e = f := by
  subst hg
  obtain ⟨A, B, f⟩ := f
  simp only at e
  subst e
  simp only [compA, eqHom_self, Cat.id_comp]

theorem compA_idr {k : I.Idx} (Z : D.Obj k) (g f : Arr D k) (hf : f = ⟨Z, Z, (D.cat k).id Z⟩)
    (e : f.2.1 = g.1) : compA D g f e = g := by
  subst hf
  obtain ⟨A, B, g⟩ := g
  simp only at e
  subst e
  simp only [compA, eqHom_self, Cat.id_comp, Cat.comp_id]

theorem compA_assoc {k : I.Idx} (x y z P Q : Arr D k) (e1 : z.2.1 = y.1) (e2 : y.2.1 = x.1)
    (hP : P = compA D x y e2) (hQ : Q = compA D y z e1) (e3 : z.2.1 = P.1) (e4 : Q.2.1 = x.1) :
    compA D P z e3 = compA D x Q e4 := by
  subst hP; subst hQ
  obtain ⟨X1, Y1, fx⟩ := x
  obtain ⟨X2, Y2, fy⟩ := y
  obtain ⟨X3, Y3, fz⟩ := z
  simp only at e1 e2
  subst e1; subst e2
  simp only [compA, show eqHom (D.cat k) e3 = (D.cat k).id Y3 from rfl,
    show eqHom (D.cat k) e4 = (D.cat k).id Y2 from rfl, Cat.id_comp, Cat.comp_assoc]

def IsComp (g f c : A2 D) : Prop :=
  ∃ (K : I.Idx) (hg : I.le g.1 K) (hf : I.le f.1 K) (e : (pushA D hf f.2).2.1 = (pushA D hg g.2).1),
    c = ⟨K, compA D (pushA D hg g.2) (pushA D hf f.2) e⟩

theorem comp_exists (g f : A2 D) (h : tgt D f = src D g) : ∃ c, IsComp D g f c := by
  obtain ⟨K, hf, hg, e⟩ := cls_eq D h
  exact ⟨_, K, hg, hf, e, rfl⟩

theorem IsComp_src {g f c : A2 D} (h : IsComp D g f c) : src D c = src D f := by
  obtain ⟨K, hg, hf, e, rfl⟩ := h
  exact cls_push D hf f.2.1

theorem IsComp_tgt {g f c : A2 D} (h : IsComp D g f c) : tgt D c = tgt D g := by
  obtain ⟨K, hg, hf, e, rfl⟩ := h
  exact cls_push D hg g.2.2.1

theorem comp_unique {g f c g' f' c' : A2 D} (hc : IsComp D g f c) (hc' : IsComp D g' f' c')
    (hgg : AR D g g') (hff : AR D f f') : AR D c c' := by
  obtain ⟨K, hg, hf, e, rfl⟩ := hc
  obtain ⟨K', hg', hf', e', rfl⟩ := hc'
  obtain ⟨N1, -, -, hN1⟩ := AR_push D hgg
  obtain ⟨N2, -, -, hN2⟩ := AR_push D hff
  obtain ⟨M1, hKM1, hK'M1⟩ := I.directed K K'
  obtain ⟨M2, hN1M2, hN2M2⟩ := I.directed N1 N2
  obtain ⟨M, h1M, h2M⟩ := I.directed M1 M2
  refine ⟨M, I.trans hKM1 h1M, I.trans hK'M1 h1M, ?_⟩
  show pushA D _ (compA D _ _ e) = pushA D _ (compA D _ _ e')
  rw [pushA_comp, pushA_comp]
  apply compA_congr D
  · rw [← pushA_trans, ← pushA_trans]
    exact hN1 M (I.trans hN1M2 h2M) _ _
  · rw [← pushA_trans, ← pushA_trans]
    exact hN2 M (I.trans hN2M2 h2M) _ _

noncomputable def compRep {p q r : ObjC D} (g : HS D q r) (f : HS D p q) : HomC D p r :=
  hmk D (Classical.choose (comp_exists D g.1 f.1 (f.2.2.trans g.2.1.symm)))
    ((IsComp_src D (Classical.choose_spec (comp_exists D g.1 f.1 (f.2.2.trans g.2.1.symm)))).trans
      f.2.1)
    ((IsComp_tgt D (Classical.choose_spec (comp_exists D g.1 f.1 (f.2.2.trans g.2.1.symm)))).trans
      g.2.2)

theorem compRep_eq {p q r : ObjC D} (g g' : HS D q r) (f f' : HS D p q) (hg : AR D g.1 g'.1)
    (hf : AR D f.1 f'.1) : compRep D g f = compRep D g' f' :=
  hmk_eq D _ _ _ _ (comp_unique D (Classical.choose_spec _) (Classical.choose_spec _) hg hf)

noncomputable def compC {p q r : ObjC D} (g : HomC D q r) (f : HomC D p q) : HomC D p r :=
  Quot.lift₂ (fun g f => compRep D g f)
    (fun g f1 f2 h => compRep_eq D g g f1 f2 ((AR_equiv D).refl _) h)
    (fun g1 g2 f h => compRep_eq D g1 g2 f f h ((AR_equiv D).refl _)) g f

theorem comp_mk {p q r : ObjC D} {g f c : A2 D} (hg1 : src D g = q) (hg2 : tgt D g = r)
    (hf1 : src D f = p) (hf2 : tgt D f = q) (hc : IsComp D g f c) :
    compC D (hmk D g hg1 hg2) (hmk D f hf1 hf2) =
      hmk D c ((IsComp_src D hc).trans hf1) ((IsComp_tgt D hc).trans hg2) := by
  show compRep D ⟨g, hg1, hg2⟩ ⟨f, hf1, hf2⟩ = _
  unfold compRep
  exact hmk_eq D _ _ _ _ (comp_unique D (Classical.choose_spec _) hc ((AR_equiv D).refl _)
    ((AR_equiv D).refl _))

noncomputable def idA (p : ObjC D) : A2 D :=
  ⟨(Quot.out p).1, ⟨(Quot.out p).2, (Quot.out p).2, (D.cat _).id _⟩⟩

noncomputable def idC (p : ObjC D) : HomC D p p :=
  hmk D (idA D p) (Quot.out_eq p) (Quot.out_eq p)

theorem pushA_id {k K : I.Idx} (h : I.le k K) (Z : D.Obj k) :
    pushA D h ⟨Z, Z, (D.cat k).id Z⟩ = ⟨(D.map h).obj Z, (D.map h).obj Z, (D.cat K).id _⟩ := by
  simp only [pushA, Functor.map_id]

theorem C_id_comp {p q : ObjC D} (f : HomC D p q) : compC D (idC D q) f = f := by
  induction f using Quot.ind with
  | mk a =>
  obtain ⟨a, h1, h2⟩ := a
  obtain ⟨K, ha, ho, e⟩ := cls_eq D (h2.trans (Quot.out_eq q).symm)
  have hc : IsComp D (idA D q) a ⟨K, compA D (pushA D ho (idA D q).2) (pushA D ha a.2) e⟩ :=
    ⟨K, ho, ha, e, rfl⟩
  show compC D (idC D q) (hmk D a h1 h2) = hmk D a h1 h2
  refine (comp_mk D (g := idA D q) (Quot.out_eq q) (Quot.out_eq q) h1 h2 hc).trans (hmk_eq D _ _ _ _ ⟨K, I.refl K, ha, ?_⟩)
  rw [pushA_refl]
  apply compA_idl D ((D.map ho).obj (Quot.out q).2)
  exact pushA_id D ho _

theorem C_comp_id {p q : ObjC D} (f : HomC D p q) : compC D f (idC D p) = f := by
  induction f using Quot.ind with
  | mk a =>
  obtain ⟨a, h1, h2⟩ := a
  obtain ⟨K, ho, ha, e⟩ := cls_eq D ((Quot.out_eq p).trans h1.symm)
  have hc : IsComp D a (idA D p) ⟨K, compA D (pushA D ha a.2) (pushA D ho (idA D p).2) e⟩ :=
    ⟨K, ha, ho, e, rfl⟩
  show compC D (hmk D a h1 h2) (idC D p) = hmk D a h1 h2
  refine (comp_mk D (f := idA D p) h1 h2 (Quot.out_eq p) (Quot.out_eq p) hc).trans (hmk_eq D _ _ _ _ ⟨K, I.refl K, ha, ?_⟩)
  rw [pushA_refl]
  apply compA_idr D ((D.map ho).obj (Quot.out p).2)
  exact pushA_id D ho _

theorem C_assoc {p q r s : ObjC D} (h : HomC D r s) (g : HomC D q r) (f : HomC D p q) :
    compC D (compC D h g) f = compC D h (compC D g f) := by
  induction h using Quot.ind with
  | mk ah =>
  induction g using Quot.ind with
  | mk ag =>
  induction f using Quot.ind with
  | mk af =>
  obtain ⟨ah, hh1, hh2⟩ := ah
  obtain ⟨ag, hg1, hg2⟩ := ag
  obtain ⟨af, hf1, hf2⟩ := af
  obtain ⟨N1, hfN1, hgN1, e1⟩ := OR_push D (cls_eq D (hf2.trans hg1.symm))
  obtain ⟨N2, hgN2, hhN2, e2⟩ := OR_push D (cls_eq D (hg2.trans hh1.symm))
  obtain ⟨M, h1M, h2M⟩ := I.directed N1 N2
  have hf : I.le af.1 M := I.trans hfN1 h1M
  have hg : I.le ag.1 M := I.trans hgN1 h1M
  have hh : I.le ah.1 M := I.trans hhN2 h2M
  have e1' : (pushA D hf af.2).2.1 = (pushA D hg ag.2).1 := e1 M h1M hf hg
  have e2' : (pushA D hg ag.2).2.1 = (pushA D hh ah.2).1 := e2 M h2M hg hh
  have cHG : IsComp D ah ag ⟨M, compA D (pushA D hh ah.2) (pushA D hg ag.2) e2'⟩ :=
    ⟨M, hh, hg, e2', rfl⟩
  have cGF : IsComp D ag af ⟨M, compA D (pushA D hg ag.2) (pushA D hf af.2) e1'⟩ :=
    ⟨M, hg, hf, e1', rfl⟩
  have e3 : (pushA D hf af.2).2.1 =
      (pushA D (I.refl M) (compA D (pushA D hh ah.2) (pushA D hg ag.2) e2')).1 := by
    rw [pushA_refl]; exact e1'
  have e4 : (pushA D (I.refl M) (compA D (pushA D hg ag.2) (pushA D hf af.2) e1')).2.1 =
      (pushA D hh ah.2).1 := by
    rw [pushA_refl]; exact e2'
  have c1 : IsComp D ⟨M, compA D (pushA D hh ah.2) (pushA D hg ag.2) e2'⟩ af
      ⟨M, compA D (pushA D (I.refl M) (compA D (pushA D hh ah.2) (pushA D hg ag.2) e2'))
        (pushA D hf af.2) e3⟩ := ⟨M, I.refl M, hf, e3, rfl⟩
  have c2 : IsComp D ah ⟨M, compA D (pushA D hg ag.2) (pushA D hf af.2) e1'⟩
      ⟨M, compA D (pushA D hh ah.2)
        (pushA D (I.refl M) (compA D (pushA D hg ag.2) (pushA D hf af.2) e1')) e4⟩ :=
    ⟨M, hh, I.refl M, e4, rfl⟩
  show compC D (compC D (hmk D ah hh1 hh2) (hmk D ag hg1 hg2)) (hmk D af hf1 hf2) =
    compC D (hmk D ah hh1 hh2) (compC D (hmk D ag hg1 hg2) (hmk D af hf1 hf2))
  rw [comp_mk D hh1 hh2 hg1 hg2 cHG, comp_mk D hg1 hg2 hf1 hf2 cGF, comp_mk D _ _ hf1 hf2 c1,
    comp_mk D hh1 hh2 _ _ c2]
  apply hmk_eq
  refine ⟨M, I.refl M, I.refl M, ?_⟩
  exact (pushA_refl D _).trans ((compA_assoc D _ _ _ _ _ e1' e2' (pushA_refl D _)
    (pushA_refl D _) e3 e4).trans (pushA_refl D _).symm)

noncomputable def CC : Cat.{u, u} (ObjC D) where
  Hom := HomC D
  id := idC D
  comp := compC D
  comp_assoc := C_assoc D
  id_comp := C_id_comp D
  comp_id := C_comp_id D


theorem hmk_tr {p q p' q' : ObjC D} (a : A2 D) (h1 : src D a = p) (h2 : tgt D a = q)
    (e1 : p = p') (e2 : q = q') :
    compC D (eqHom (CC D) e2) (compC D (hmk D a h1 h2) (eqHom (CC D) e1.symm)) =
      hmk D a (h1.trans e1) (h2.trans e2) := by
  subst e1; subst e2
  exact (C_id_comp D _).trans (C_comp_id D _)

noncomputable def ιF (i : I.Idx) : Functor (D.cat i) (CC D) where
  obj X := cls D i X
  map {X Y} f := hmk D ⟨i, X, Y, f⟩ rfl rfl
  map_id X := by
    obtain ⟨K, h1, h2, e⟩ := cls_eq D (Quot.out_eq (cls D i X))
    have e' : (D.map h1).obj (Quot.out (cls D i X)).2 = (D.map h2).obj X := e
    have key : pushA D h2 ⟨X, X, (D.cat i).id X⟩ = pushA D h1 (idA D (cls D i X)).2 := by
      refine (pushA_id D h2 X).trans (Eq.trans ?_ (pushA_id D h1 _).symm)
      rw [e']
    show hmk D ⟨i, X, X, _⟩ rfl rfl = idC D (cls D i X)
    unfold idC
    exact hmk_eq D _ _ _ _ ⟨K, h2, h1, key⟩
  map_comp {X Y Z} g f := by
    have hc : IsComp D ⟨i, Y, Z, g⟩ ⟨i, X, Y, f⟩
        ⟨i, compA D (pushA D (I.refl i) ⟨Y, Z, g⟩) (pushA D (I.refl i) ⟨X, Y, f⟩) rfl⟩ :=
      ⟨i, I.refl i, I.refl i, rfl, rfl⟩
    refine Eq.trans ?_ (comp_mk D rfl rfl rfl rfl hc).symm
    apply hmk_eq
    refine ⟨i, I.refl i, I.refl i, ?_⟩
    rw [pushA_refl, pushA_refl]
    refine Eq.trans ?_ (compA_congr D (pushA_refl D _).symm (pushA_refl D _).symm rfl _)
    simp only [compA, eqHom_self, Cat.id_comp]

theorem functor_ext {Obj₁ : Type w₁} {Obj₂ : Type w₂} {C : Cat.{w₁, w} Obj₁}
    {C' : Cat.{w₂, w} Obj₂} (F G : Functor C C') (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ X Y (f : C.Hom X Y),
      F.map f = C'.comp (eqHom C' (hobj Y).symm) (C'.comp (G.map f) (eqHom C' (hobj X)))) :
    F = G := by
  obtain ⟨Fo, Fm, _, _⟩ := F
  obtain ⟨Go, Gm, _, _⟩ := G
  have e : Fo = Go := funext hobj
  subst e
  have e2 : @Fm = @Gm := by
    funext X Y f
    exact (hmap X Y f).trans ((C'.id_comp _).trans (C'.comp_id _))
  subst e2
  rfl

theorem ι_compat {i j : I.Idx} (h : I.le i j) : functorComp (ιF D j) (D.map h) = ιF D i := by
  apply functor_ext _ _ (fun X => cls_push D h X)
  intro X Y f
  refine Eq.trans ?_ (hmk_tr D (p := cls D i X) (q := cls D i Y) (⟨i, X, Y, f⟩ : A2 D) rfl rfl (cls_push D h X).symm (cls_push D h Y).symm).symm
  show hmk D ⟨j, (D.map h).obj X, (D.map h).obj Y, (D.map h).map f⟩ rfl rfl = _
  exact hmk_eq D _ _ _ _ (AR_of_push D h _)

section univ
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE) (F : ∀ i : I.Idx, Functor (D.cat i) E)
    (hF : ∀ {i j : I.Idx} (h : I.le i j), functorComp (F j) (D.map h) = F i)

theorem fc_map {O1 : Type u} {O2 : Type u} {C1 : Cat.{u, u} O1} {C2 : Cat.{u, u} O2}
    (Fk : Functor C2 E) (M : Functor C1 C2) (G0 : Functor C1 E) (hG : functorComp Fk M = G0)
    {X Y : O1} (f : C1.Hom X Y) :
    Fk.map (M.map f) = E.comp (eqHom E (congrArg (fun G => Functor.obj G Y) hG).symm)
      (E.comp (G0.map f) (eqHom E (congrArg (fun G => Functor.obj G X) hG))) := by
  subst hG
  exact ((E.id_comp _).trans (E.comp_id _)).symm

theorem fc_map' {O1 : Type u} {O2 : Type u} {C1 : Cat.{u, u} O1} {C2 : Cat.{u, u} O2}
    (Fk : Functor C2 E) (M : Functor C1 C2) (G0 : Functor C1 E) (hG : functorComp Fk M = G0)
    {X Y : O1} (f : C1.Hom X Y) :
    G0.map f = E.comp (eqHom E (congrArg (fun G => Functor.obj G Y) hG))
      (E.comp (Fk.map (M.map f)) (eqHom E (congrArg (fun G => Functor.obj G X) hG).symm)) := by
  subst hG
  exact ((E.id_comp _).trans (E.comp_id _)).symm

include hF in
theorem Fobj_push {i k : I.Idx} (h : I.le i k) (X : D.Obj i) :
    (F k).obj ((D.map h).obj X) = (F i).obj X :=
  congrArg (fun G => Functor.obj G X) (hF h)

def Gobj : ObjC D → ObjE :=
  Quot.lift (fun a => (F a.1).obj a.2) (fun a b ⟨k, ha, hb, e⟩ => by
    show (F a.1).obj a.2 = (F b.1).obj b.2
    rw [← Fobj_push D E F hF ha, ← Fobj_push D E F hF hb, e])

def V {P Q : ObjE} (K : I.Idx) (x : Arr D K) (eP : (F K).obj x.1 = P) (eQ : (F K).obj x.2.1 = Q) :
    E.Hom P Q :=
  E.comp (eqHom E eQ) (E.comp ((F K).map x.2.2) (eqHom E eP.symm))

theorem V_congr {P Q : ObjE} {K : I.Idx} {x y : Arr D K} (h : x = y) (eP : (F K).obj x.1 = P)
    (eQ : (F K).obj x.2.1 = Q) (eP' : (F K).obj y.1 = P) (eQ' : (F K).obj y.2.1 = Q) :
    V D E F K x eP eQ = V D E F K y eP' eQ' := by
  subst h; rfl

include hF in
theorem V_push {P Q : ObjE} {k K : I.Idx} (h : I.le k K) (x : Arr D k) (eP : (F k).obj x.1 = P)
    (eQ : (F k).obj x.2.1 = Q) (eP' : (F K).obj (pushA D h x).1 = P)
    (eQ' : (F K).obj (pushA D h x).2.1 = Q) :
    V D E F k x eP eQ = V D E F K (pushA D h x) eP' eQ' := by
  have key : ∀ (Φ : Functor (D.cat k) E) (_ : functorComp (F K) (D.map h) = Φ)
      (eP : Φ.obj x.1 = P) (eQ : Φ.obj x.2.1 = Q),
      E.comp (eqHom E eQ) (E.comp (Φ.map x.2.2) (eqHom E eP.symm)) =
        V D E F K (pushA D h x) eP' eQ' := by
    intro Φ hG
    subst hG
    intro _ _
    rfl
  exact key (F k) (hF h) eP eQ

theorem V_comp {P M Q : ObjE} {K : I.Idx} (g f : Arr D K) (e : f.2.1 = g.1)
    (eP : (F K).obj (compA D g f e).1 = P) (eQ : (F K).obj (compA D g f e).2.1 = Q)
    (eP' : (F K).obj f.1 = P) (eM : (F K).obj f.2.1 = M) (eM' : (F K).obj g.1 = M)
    (eQ' : (F K).obj g.2.1 = Q) :
    V D E F K (compA D g f e) eP eQ = E.comp (V D E F K g eM' eQ') (V D E F K f eP' eM) := by
  simp only [V, compA, Functor.map_comp, map_eqHom, E.comp_assoc]
  rw [← E.comp_assoc (eqHom E eM'.symm) (eqHom E eM), eqHom_comp]

def Gval {p q : ObjC D} (a : HS D p q) : E.Hom (Gobj D E F hF p) (Gobj D E F hF q) :=
  V D E F a.1.1 a.1.2 (congrArg (Gobj D E F hF) a.2.1) (congrArg (Gobj D E F hF) a.2.2)

theorem Gval_resp {p q : ObjC D} (a b : HS D p q) (h : AR D a.1 b.1) :
    Gval D E F hF a = Gval D E F hF b := by
  obtain ⟨K, ha, hb, e⟩ := h
  have eP1 : (F K).obj (pushA D ha a.1.2).1 = Gobj D E F hF p :=
    (Fobj_push D E F hF ha _).trans (congrArg (Gobj D E F hF) a.2.1)
  have eQ1 : (F K).obj (pushA D ha a.1.2).2.1 = Gobj D E F hF q :=
    (Fobj_push D E F hF ha _).trans (congrArg (Gobj D E F hF) a.2.2)
  have eP2 : (F K).obj (pushA D hb b.1.2).1 = Gobj D E F hF p :=
    (Fobj_push D E F hF hb _).trans (congrArg (Gobj D E F hF) b.2.1)
  have eQ2 : (F K).obj (pushA D hb b.1.2).2.1 = Gobj D E F hF q :=
    (Fobj_push D E F hF hb _).trans (congrArg (Gobj D E F hF) b.2.2)
  exact (V_push D E F hF ha a.1.2 _ _ eP1 eQ1).trans ((V_congr D E F e eP1 eQ1 eP2 eQ2).trans
    (V_push D E F hF hb b.1.2 _ _ eP2 eQ2).symm)

def Gmp {p q : ObjC D} (f : HomC D p q) : E.Hom (Gobj D E F hF p) (Gobj D E F hF q) :=
  Quot.lift (Gval D E F hF) (Gval_resp D E F hF) f

noncomputable def GF : Functor (CC D) E where
  obj := Gobj D E F hF
  map f := Gmp D E F hF f
  map_id p := by
    show Gval D E F hF ⟨idA D p, Quot.out_eq p, Quot.out_eq p⟩ = _
    unfold Gval V
    rw [show (F (idA D p).1).map (idA D p).2.2.2 = E.id _ from (F _).map_id _]
    exact (congrArg (E.comp _) (E.id_comp _)).trans ((eqHom_comp E _ _).trans (eqHom_self E _))
  map_comp {p q r} g f := by
    induction g using Quot.ind with
    | mk ag =>
    induction f using Quot.ind with
    | mk af =>
    obtain ⟨ag, hg1, hg2⟩ := ag
    obtain ⟨af, hf1, hf2⟩ := af
    obtain ⟨c, hc⟩ := comp_exists D ag af (hf2.trans hg1.symm)
    have := comp_mk D hg1 hg2 hf1 hf2 hc
    show Gmp D E F hF (compC D (hmk D ag hg1 hg2) (hmk D af hf1 hf2)) = _
    rw [this]
    obtain ⟨K, hg, hf, e, rfl⟩ := hc
    show Gval D E F hF ⟨⟨K, compA D (pushA D hg ag.2) (pushA D hf af.2) e⟩,
      (cls_push D hf af.2.1).trans hf1, (cls_push D hg ag.2.2.1).trans hg2⟩ =
      E.comp (Gval D E F hF ⟨ag, hg1, hg2⟩) (Gval D E F hF ⟨af, hf1, hf2⟩)
    unfold Gval
    have EP : (F K).obj (pushA D hf af.2).1 = Gobj D E F hF p :=
      (Fobj_push D E F hF hf _).trans (congrArg (Gobj D E F hF) hf1)
    have EM : (F K).obj (pushA D hf af.2).2.1 = Gobj D E F hF q :=
      (Fobj_push D E F hF hf _).trans (congrArg (Gobj D E F hF) hf2)
    have EM' : (F K).obj (pushA D hg ag.2).1 = Gobj D E F hF q :=
      (Fobj_push D E F hF hg _).trans (congrArg (Gobj D E F hF) hg1)
    have EQ : (F K).obj (pushA D hg ag.2).2.1 = Gobj D E F hF r :=
      (Fobj_push D E F hF hg _).trans (congrArg (Gobj D E F hF) hg2)
    refine Eq.trans ?_ (congrArg₂ (fun a b => E.comp a b)
      (V_push D E F hF hg ag.2 _ _ EM' EQ).symm (V_push D E F hF hf af.2 _ _ EP EM).symm)
    exact V_comp D E F _ _ e _ _ EP EM EM' EQ

theorem GF_comm (i : I.Idx) : functorComp (GF D E F hF) (ιF D i) = F i := by
  refine functor_ext (functorComp (GF D E F hF) (ιF D i)) (F i) (fun X => rfl) ?_
  intro X Y f
  rfl

theorem GF_uniq (G' : Functor (CC D) E) (hG' : ∀ i, functorComp G' (ιF D i) = F i) :
    G' = GF D E F hF := by
  have hobj : ∀ p, G'.obj p = (GF D E F hF).obj p := by
    intro p
    induction p using Quot.ind with
    | mk a => exact congrArg (fun G => Functor.obj G a.2) (hG' a.1)
  apply functor_ext _ _ hobj
  intro p q f
  induction f using Quot.ind with
  | mk a =>
  obtain ⟨⟨k, X, Y, f⟩, h1, h2⟩ := a
  subst h1; subst h2
  have := fc_map E G' (ιF D k) (F k) (hG' k) f
  show G'.map ((ιF D k).map f) = _
  rw [this]
  show _ = E.comp _ (E.comp (V D E F k ⟨X, Y, f⟩ rfl rfl) _)
  unfold V
  simp only [eqHom_self, E.id_comp, E.comp_id]
  rfl

end univ

theorem part4 : ∀ (I : DirPoset.{u}) (D : SmallCatDirSys.{u} I),
      ∃ (ObjC : Type u) (C : Cat.{u, u} ObjC)
        (ι : ∀ i : I.Idx, Functor (D.cat i) C),
        (∀ {i j} (h : I.le i j), functorComp (ι j) (D.map h) = ι i) ∧
        (∀ (ObjE : Type (u + 1)) (E : Cat.{u + 1, u} ObjE)
          (F : ∀ i : I.Idx, Functor (D.cat i) E)
          (_hF : ∀ {i j} (h : I.le i j), functorComp (F j) (D.map h) = F i),
          ∃ (G : Functor C E),
            (∀ i, functorComp G (ι i) = F i) ∧
            (∀ (G' : Functor C E), (∀ i, functorComp G' (ι i) = F i) → G' = G)) :=
  fun I D => ⟨ObjC D, CC D, ιF D, fun h => ι_compat D h, fun _ E F hF =>
    ⟨GF D E F hF, GF_comm D E F hF, fun G' hG' => GF_uniq D E F hF G' hG'⟩⟩

end p4

end OMA.S_mo_267808.Pf

theorem OMA.solution : type_of% @OMA.S_mo_267808.main :=
  ⟨OMA.S_mo_267808.Pf.part1,
    ⟨OMA.S_mo_267808.Pf.set_hasColims, fun _ E hE F hF =>
      ⟨OMA.S_mo_267808.Pf.part2_exists E hE F hF, fun G₁ G₂ h₁ h₂ c₁ c₂ =>
        OMA.S_mo_267808.Pf.part2_uniq E F hF G₁ G₂ h₁ h₂ c₁ c₂⟩⟩,
    OMA.S_mo_267808.Pf.part3, OMA.S_mo_267808.Pf.part4⟩
