import OMAStatements.S_mo_243039

open OMA.S_mo_243039

namespace OMA.P_mo_243039

lemma sieve_eq {C : SmallCat} {A : C.Obj} (S R : Sieve C A)
    (h : ∀ (B : C.Obj) (f : C.Hom B A), S.mem f ↔ R.mem f) : S = R := by
  cases S with
  | mk m d =>
    cases R with
    | mk n e =>
      have he : @m = @n := funext fun B => funext fun f => propext (h B f)
      cases he
      rfl

def topSec {C : SmallCat} (J : GrothendieckTopology C) (A : C.Obj) :
    J.toCoverage.psh.obj A := ⟨Sieve.top C A, J.top_mem A⟩

lemma map_top {C : SmallCat} (J : GrothendieckTopology C)
    {A B : C.Obj} (f : C.Hom B A) :
    J.toCoverage.psh.map f (topSec J A) = topSec J B := by
  apply Subtype.ext
  apply sieve_eq
  intro D g
  exact Iff.rfl

lemma map_member {C : SmallCat} (J : GrothendieckTopology C)
    {A B : C.Obj} (t : J.toCoverage.psh.obj A) (f : C.Hom B A)
    (hf : t.1.mem f) : J.toCoverage.psh.map f t = topSec J B := by
  apply Subtype.ext
  apply sieve_eq
  intro D g
  change t.1.mem (C.comp f g) ↔ True
  exact ⟨fun _ => trivial, fun _ => t.1.downward_closed g hf⟩

lemma sheaf_trivial {C : SmallCat} (J : GrothendieckTopology C)
    (h : IsSheaf J.toCoverage J.toCoverage.psh) : IsTrivialTopology J := by
  intro A S hs
  let t : J.toCoverage.psh.obj A := ⟨S, hs⟩
  let x : (i : (J.toCoverage.fam A t).Idx) →
      J.toCoverage.psh.obj ((J.toCoverage.fam A t).dom i) :=
    fun i => topSec J _
  have hm : IsMatchingFamily J.toCoverage.psh (J.toCoverage.fam A t) x := by
    intro i j D u v huv
    exact (map_top J u).trans (map_top J v).symm
  have ht : t = topSec J A := (h A t x hm).2 t (topSec J A)
    (fun i => map_member J t i.2.1 i.2.2) (fun i => map_top J i.2.1)
  exact congrArg Subtype.val ht

lemma terminal_of_points {C : SmallCat} (T : FunctorialCoverage C) (E : Presheaf C)
    (p : ∀ A, E.obj A) (hp : ∀ A (x y : E.obj A), x = y) :
    IsTerminalInSheaves T E := by
  constructor
  · intro A t x hx
    exact ⟨⟨p A, fun i => hp _ _ _⟩, fun s₁ s₂ _ _ => hp A s₁ s₂⟩
  · intro F hF
    constructor
    · exact ⟨⟨fun A _ => p A, fun {_ _} _ _ => hp _ _ _⟩⟩
    · intro a b
      cases a with
      | mk fa ha =>
        cases b with
        | mk fb hb =>
          have he : fa = fb := funext fun A => funext fun x => hp A _ _
          cases he
          rfl

lemma trivial_terminal {C : SmallCat} (J : GrothendieckTopology C)
    (h : IsTrivialTopology J) : IsTerminalInSheaves J.toCoverage J.toCoverage.psh := by
  apply terminal_of_points J.toCoverage J.toCoverage.psh (topSec J)
  intro A x y
  apply Subtype.ext
  exact (h A x.1 x.2).trans (h A y.1 y.2).symm

def oneCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

def constPsh (X : Type) : Presheaf oneCat where
  obj := fun _ => X
  map := fun _ x => x
  map_id := by intros; rfl
  map_comp := by intros; rfl

def constCov (X : Type) : FunctorialCoverage oneCat where
  psh := constPsh X
  fam := fun A _ => ⟨Unit, fun _ => A, fun _ => oneCat.id A⟩
  pullback_factors := by
    intro A B g u j
    exact ⟨(), g, rfl⟩

lemma all_sheaf (X : Type) (F : Presheaf oneCat) : IsSheaf (constCov X) F := by
  intro A t x hx
  constructor
  · refine ⟨x (), ?_⟩
    intro i
    cases i
    exact F.map_id _
  · intro s₁ s₂ h₁ h₂
    have h : F.map (oneCat.id A) s₁ = F.map (oneCat.id A) s₂ :=
      (h₁ ()).trans (h₂ ()).symm
    rw [F.map_id, F.map_id] at h
    exact h

lemma bool_not_terminal : ¬ IsTerminalInSheaves (constCov Bool) (constPsh Bool) := by
  intro h
  let a : PShHom (constPsh Unit) (constPsh Bool) := ⟨fun _ _ => true, by intros; rfl⟩
  let b : PShHom (constPsh Unit) (constPsh Bool) := ⟨fun _ _ => false, by intros; rfl⟩
  have he := (h.2 (constPsh Unit) (all_sheaf Bool _)).2 a b
  have hf : true = false := congrArg (fun z : PShHom (constPsh Unit) (constPsh Bool) => z.app () ()) he
  cases hf

lemma not_iso : ¬ Nonempty (PShIso (constPsh Unit) (constPsh Bool)) := by
  rintro ⟨e⟩
  have h : e.invHom.app () true = e.invHom.app () false := by
    change (_ : Unit) = _
    exact Subsingleton.elim _ _
  have hf : true = false := (e.right_inv () true).symm.trans
    ((congrArg (e.toHom.app ()) h).trans (e.right_inv () false))
  cases hf

end OMA.P_mo_243039

open OMA.P_mo_243039

theorem OMA.solution : type_of% @OMA.S_mo_243039.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C J
    exact ⟨sheaf_trivial J, fun h => (trivial_terminal J h).1⟩
  · intro C J h
    exact trivial_terminal J (sheaf_trivial J h)
  · refine ⟨oneCat, constCov Unit, constCov Bool, all_sheaf Unit _, all_sheaf Bool _, ?_, ?_,
      bool_not_terminal, not_iso⟩
    · intro F
      exact ⟨fun _ => all_sheaf Bool F, fun _ => all_sheaf Unit F⟩
    · exact terminal_of_points _ _ (fun _ => ()) (fun _ x y => by
      change (x : Unit) = y
      exact @Subsingleton.elim Unit inferInstance x y)
