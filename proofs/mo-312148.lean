import OMAStatements.S_mo_312148
import Mathlib
-- Credit: @pankajarm
namespace OMA.Q312148
open OMA.S_mo_312148

universe u

section lin
variable {R : CommSemiring.{u}} {X : Type u}

structure IsLin (N : CommSemimodule.{u} R) (φ : FinSuppMeas R X → N.Carrier) : Prop where
  zero : φ (measZero R X) = N.zero
  add : ∀ μ ν, φ (measAdd μ ν) = N.add (φ μ) (φ ν)
  smul : ∀ r μ, φ (measSmul r μ) = N.smul r (φ μ)

lemma evalList_append (M : CommSemimodule.{u} R) (f : X → M.Carrier) (a b : List (R.Carrier × X)) :
    evalList M f (a ++ b) = M.add (evalList M f a) (evalList M f b) := by
  induction a with
  | nil => exact (M.zero_add _).symm
  | cons p xs ih => simp only [List.cons_append, evalList, ih, M.add_assoc]

lemma evalList_map (M : CommSemimodule.{u} R) (f : X → M.Carrier) (r : R.Carrier)
    (a : List (R.Carrier × X)) :
    evalList M f (a.map (fun p => (R.mul r p.1, p.2))) = M.smul r (evalList M f a) := by
  induction a with
  | nil => exact (M.smul_zero r).symm
  | cons p xs ih => simp only [List.map_cons, evalList, ih, M.mul_smul, M.smul_add]

lemma mul_one' (r : R.Carrier) : R.mul r R.one = r := by rw [R.mul_comm, R.one_mul]

lemma mk_cons (r : R.Carrier) (x : X) (l : List (R.Carrier × X)) :
    (Quotient.mk (measSetoid R X) ((r, x) :: l) : FinSuppMeas R X) =
      measAdd (measSmul r (dirac x)) (Quotient.mk (measSetoid R X) l) :=
  Quotient.sound (fun M f => by
    show evalList M f ((r, x) :: l) = evalList M f (([(R.one, x)].map _) ++ l)
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalList, mul_one'])

lemma ext_lin (N : CommSemimodule.{u} R) (φ ψ : FinSuppMeas R X → N.Carrier)
    (hφ : IsLin N φ) (hψ : IsLin N ψ) (h : ∀ x, φ (dirac x) = ψ (dirac x)) : φ = ψ := by
  funext μ
  induction μ using Quotient.inductionOn with
  | h l =>
    induction l with
    | nil => exact hφ.zero.trans hψ.zero.symm
    | cons p l ih =>
      obtain ⟨r, x⟩ := p
      rw [mk_cons]
      refine (hφ.add _ _).trans (Eq.trans ?_ (hψ.add _ _).symm)
      rw [hφ.smul, hψ.smul, h x]
      exact congrArg _ ih

lemma measEval_lin (N : CommSemimodule.{u} R) (f : X → N.Carrier) : IsLin N (measEval N f) where
  zero := rfl
  add μ ν := by
    induction μ using Quotient.inductionOn with
    | h l₁ => induction ν using Quotient.inductionOn with
      | h l₂ => exact evalList_append N f l₁ l₂
  smul r μ := by
    induction μ using Quotient.inductionOn with
    | h l => exact evalList_map N f r l

lemma measEval_dirac (N : CommSemimodule.{u} R) (f : X → N.Carrier) (x : X) :
    measEval N f (dirac x) = f x := by
  show N.add (N.smul R.one (f x)) N.zero = f x
  rw [N.one_smul, N.add_comm, N.zero_add]

lemma IsLin.comp {Y : Type u} (N : CommSemimodule.{u} R) {φ : FinSuppMeas R X → FinSuppMeas R Y}
    {ψ : FinSuppMeas R Y → N.Carrier} (hφ : IsLin (freeSemimodule R Y) φ) (hψ : IsLin N ψ) :
    IsLin N (fun μ => ψ (φ μ)) where
  zero := by simp only [hφ.zero]; exact hψ.zero
  add μ ν := by simp only [hφ.add]; exact hψ.add _ _
  smul r μ := by simp only [hφ.smul]; exact hψ.smul _ _

lemma id_lin : IsLin (freeSemimodule R X) (fun μ => μ) := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end lin

section monad

abbrev SetCat : SmallCat.{u+1, u} :=
  { Obj := Type u
    Hom := fun X Y => X → Y
    id := fun _ x => x
    comp := fun g f x => g (f x)
    comp_id_left := fun _ => rfl
    comp_id_right := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl }

lemma measMap_lin (R : CommSemiring.{u}) {X Y : Type u} (f : X → Y) : IsLin (freeSemimodule R Y) (measMap (R := R) f) :=
  measEval_lin _ _

lemma measJoin_lin (R : CommSemiring.{u}) {X : Type u} :
    IsLin (freeSemimodule R X) (measJoin (R := R) (X := X)) :=
  measEval_lin _ _

lemma measMap_dirac (R : CommSemiring.{u}) {X Y : Type u} (f : X → Y) (x : X) :
    measMap (R := R) f (dirac x) = dirac (f x) := measEval_dirac _ _ _

lemma measJoin_dirac (R : CommSemiring.{u}) {X : Type u} (μ : FinSuppMeas R X) :
    measJoin (dirac μ) = μ := measEval_dirac _ _ _

abbrev setFunctor (R : CommSemiring.{u}) : CatFunctor (SetCat.{u}) (SetCat.{u}) where
  onObj X := FinSuppMeas R X
  onHom f := measMap f
  map_id X := ext_lin _ _ _ (measMap_lin R _) id_lin (fun x => measMap_dirac R _ x)
  map_comp g f := by
    show measMap (fun x => g (f x)) = fun μ => measMap g (measMap f μ)
    exact ext_lin _ _ _ (measMap_lin R _)
      (IsLin.comp _ (measMap_lin R f) (measMap_lin R g))
      (fun x => by simp only [measMap_dirac]; rfl)

abbrev setMonad (R : CommSemiring.{u}) : CatMonad (SetCat.{u}) where
  T := setFunctor R
  eta X := fun x => dirac x
  mu X := measJoin
  eta_nat f := funext (fun x => measMap_dirac R f x)
  mu_nat f := by
    show (fun μ => measMap f (measJoin μ)) = (fun μ => measJoin (measMap (measMap f) μ))
    exact ext_lin _ _ _ (IsLin.comp _ (measJoin_lin R) (measMap_lin R f))
      (IsLin.comp _ (measMap_lin R _) (measJoin_lin R))
      (fun x => by
        show measMap f (measJoin (dirac x)) = measJoin (measMap (measMap f) (dirac x))
        rw [measMap_dirac, measJoin_dirac, measJoin_dirac])
  mu_eta_left X := funext (fun μ => measJoin_dirac R μ)
  mu_eta_right X := by
    show (fun μ => measJoin (measMap dirac μ)) = (fun μ => μ)
    exact ext_lin _ _ _ (IsLin.comp _ (measMap_lin R _) (measJoin_lin R)) id_lin
      (fun x => by
        show measJoin (measMap dirac (dirac x)) = dirac x
        rw [measMap_dirac, measJoin_dirac])
  mu_assoc X := by
    show (fun μ => measJoin (measJoin μ)) = (fun μ => measJoin (measMap measJoin μ))
    exact ext_lin _ _ _ (IsLin.comp _ (measJoin_lin R) (measJoin_lin R))
      (IsLin.comp _ (measMap_lin R _) (measJoin_lin R))
      (fun x => by
        show measJoin (measJoin (dirac x)) = measJoin (measMap measJoin (dirac x))
        rw [measMap_dirac, measJoin_dirac, measJoin_dirac])

end monad

section freeax
variable {R : CommSemiring.{u}} {X : Type u}
lemma f_add_assoc (a b c : FinSuppMeas R X) : measAdd (measAdd a b) c = measAdd a (measAdd b c) :=
  (freeSemimodule R X).add_assoc a b c
lemma f_add_comm (a b : FinSuppMeas R X) : measAdd a b = measAdd b a :=
  (freeSemimodule R X).add_comm a b
lemma f_zero_add (a : FinSuppMeas R X) : measAdd (measZero R X) a = a :=
  (freeSemimodule R X).zero_add a
lemma f_smul_add (r : R.Carrier) (a b : FinSuppMeas R X) :
    measSmul r (measAdd a b) = measAdd (measSmul r a) (measSmul r b) :=
  (freeSemimodule R X).smul_add r a b
lemma f_add_smul (r s : R.Carrier) (a : FinSuppMeas R X) :
    measSmul (R.add r s) a = measAdd (measSmul r a) (measSmul s a) :=
  (freeSemimodule R X).add_smul r s a
lemma f_mul_smul (r s : R.Carrier) (a : FinSuppMeas R X) :
    measSmul (R.mul r s) a = measSmul r (measSmul s a) :=
  (freeSemimodule R X).mul_smul r s a
lemma f_one_smul (a : FinSuppMeas R X) : measSmul R.one a = a :=
  (freeSemimodule R X).one_smul a
lemma f_zero_smul (a : FinSuppMeas R X) : measSmul R.zero a = measZero R X :=
  (freeSemimodule R X).zero_smul a
lemma f_smul_zero (r : R.Carrier) : measSmul r (measZero R X) = measZero R X :=
  (freeSemimodule R X).smul_zero r
end freeax

section em
variable {R : CommSemiring.{u}}

lemma alg_dirac (A : EMAlgebra (setMonad R)) (x : A.carrier) : A.alg (dirac x) = x :=
  congrFun A.alg_unit x

lemma alg_join (A : EMAlgebra (setMonad R)) (ρ : FinSuppMeas R (FinSuppMeas R A.carrier)) :
    A.alg (measJoin ρ) = A.alg (measMap A.alg ρ) :=
  congrFun A.alg_mul ρ

lemma join_add {X : Type u} (μ ν : FinSuppMeas R X) :
    measJoin (measAdd (dirac μ) (dirac ν)) = measAdd μ ν := by
  rw [(measJoin_lin R).add, measJoin_dirac, measJoin_dirac]; rfl

lemma join_smul {X : Type u} (r : R.Carrier) (μ : FinSuppMeas R X) :
    measJoin (measSmul r (dirac μ)) = measSmul r μ := by
  rw [(measJoin_lin R).smul, measJoin_dirac]; rfl

lemma alg_add (A : EMAlgebra (setMonad R)) (μ ν : FinSuppMeas R A.carrier) :
    A.alg (measAdd μ ν) = A.alg (measAdd (dirac (A.alg μ)) (dirac (A.alg ν))) := by
  rw [← join_add, alg_join, (measMap_lin R _).add, measMap_dirac, measMap_dirac]; rfl

lemma alg_smul (A : EMAlgebra (setMonad R)) (r : R.Carrier) (μ : FinSuppMeas R A.carrier) :
    A.alg (measSmul r μ) = A.alg (measSmul r (dirac (A.alg μ))) := by
  rw [← join_smul, alg_join, (measMap_lin R _).smul, measMap_dirac]; rfl

abbrev emToMod (A : EMAlgebra (setMonad R)) : CommSemimodule.{u} R where
  Carrier := A.carrier
  zero := A.alg (measZero R _)
  add x y := A.alg (measAdd (dirac x) (dirac y))
  smul r x := A.alg (measSmul r (dirac x))
  add_assoc x y z := by
    have h1 := alg_add A (measAdd (dirac x) (dirac y)) (dirac z)
    have h2 := alg_add A (dirac x) (measAdd (dirac y) (dirac z))
    rw [alg_dirac] at h1 h2
    rw [← h1, ← h2]
    exact congrArg A.alg (f_add_assoc _ _ _)
  add_comm x y := congrArg A.alg (f_add_comm _ _)
  zero_add x := by
    have h := alg_add A (measZero R _) (dirac x)
    rw [alg_dirac] at h
    rw [← h]
    exact (congrArg A.alg (f_zero_add _)).trans (alg_dirac A x)
  smul_add r x y := by
    have h1 := alg_smul A r (measAdd (dirac x) (dirac y))
    have h2 := alg_add A (measSmul r (dirac x)) (measSmul r (dirac y))
    rw [← h1, ← h2]
    exact congrArg A.alg (f_smul_add _ _ _)
  add_smul r s x := by
    have h := alg_add A (measSmul r (dirac x)) (measSmul s (dirac x))
    rw [← h]
    exact congrArg A.alg (f_add_smul _ _ _)
  mul_smul r s x := by
    have h := alg_smul A r (measSmul s (dirac x))
    rw [← h]
    exact congrArg A.alg (f_mul_smul _ _ _)
  one_smul x := (congrArg A.alg (f_one_smul _)).trans (alg_dirac A x)
  zero_smul x := congrArg A.alg (f_zero_smul _)
  smul_zero r := by
    have h := alg_smul A r (measZero R _)
    rw [← h]
    exact congrArg A.alg (f_smul_zero _)


def modToEM (N : CommSemimodule.{u} R) : EMAlgebra (setMonad R) where
  carrier := N.Carrier
  alg := measEval N id
  alg_unit := funext (fun x => measEval_dirac N id x)
  alg_mul := by
    show (fun ρ => measEval N id (measJoin ρ)) = (fun ρ => measEval N id (measMap (measEval N id) ρ))
    exact ext_lin N _ _ (IsLin.comp N (measJoin_lin R) (measEval_lin N id))
      (IsLin.comp N (measMap_lin R _) (measEval_lin N id))
      (fun x => by
        show measEval N id (measJoin (dirac x)) = measEval N id (measMap (measEval N id) (dirac x))
        rw [measJoin_dirac, measMap_dirac, measEval_dirac]; rfl)

lemma alg_lin (A : EMAlgebra (setMonad R)) : IsLin (emToMod A) A.alg where
  zero := rfl
  add μ ν := alg_add A μ ν
  smul r μ := alg_smul A r μ

lemma emToMod_modToEM (N : CommSemimodule.{u} R) : emToMod (modToEM N) = N := by
  obtain ⟨C, z, a, s, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := N
  have ha : ∀ x y : C, measEval (⟨C, z, a, s, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ : CommSemimodule R) id
      (measAdd (dirac x) (dirac y)) = a x y := by
    intro x y
    show a (s R.one x) (a (s R.one y) z) = a x y
    rw [h7, h7, h2 y, h3]
  have hs : ∀ (r : R.Carrier) (x : C), measEval (⟨C, z, a, s, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :
      CommSemimodule R) id (measSmul r (dirac x)) = s r x := by
    intro r x
    show a (s (R.mul r R.one) x) z = s r x
    rw [mul_one', h2, h3]
  simp only [emToMod, modToEM, CommSemimodule.mk.injEq, heq_eq_eq, true_and]
  refine ⟨rfl, ?_, ?_⟩
  · funext x y; exact ha x y
  · funext r x; exact hs r x

lemma modToEM_emToMod (A : EMAlgebra (setMonad R)) : modToEM (emToMod A) = A := by
  have hα : measEval (emToMod A) id = A.alg :=
    ext_lin (emToMod A) _ _ (measEval_lin _ _) (alg_lin A)
      (fun x => (measEval_dirac _ id x).trans (alg_dirac A x).symm)
  obtain ⟨C, α, h1, h2⟩ := A
  simp only [modToEM, EMAlgebra.mk.injEq]
  exact ⟨trivial, heq_of_eq hα⟩

def emEquiv : EMAlgebra (setMonad R) ≃ CommSemimodule.{u} R where
  toFun := emToMod
  invFun := modToEM
  left_inv := modToEM_emToMod
  right_inv := emToMod_modToEM

lemma hom_comm (A B : EMAlgebra (setMonad R)) (h : EMHom A B) (μ : FinSuppMeas R A.carrier) :
    h.hom (A.alg μ) = B.alg (measMap h.hom μ) := congrFun h.comm μ

def homTo (A B : EMAlgebra (setMonad R)) (h : EMHom A B) : SemimodHom (emToMod A) (emToMod B) where
  toFun := h.hom
  map_zero := by
    show h.hom (A.alg (measZero R _)) = B.alg (measZero R _)
    rw [hom_comm]; rfl
  map_add x y := by
    show h.hom (A.alg (measAdd (dirac x) (dirac y))) = B.alg (measAdd (dirac (h.hom x)) (dirac (h.hom y)))
    rw [hom_comm, (measMap_lin R _).add, measMap_dirac, measMap_dirac]; rfl
  map_smul r x := by
    show h.hom (A.alg (measSmul r (dirac x))) = B.alg (measSmul r (dirac (h.hom x)))
    rw [hom_comm, (measMap_lin R _).smul, measMap_dirac]; rfl

lemma IsLin.hom {X : Type u} {M N : CommSemimodule.{u} R} {φ : FinSuppMeas R X → M.Carrier}
    (hφ : IsLin M φ) (g : SemimodHom M N) : IsLin N (fun μ => g.toFun (φ μ)) where
  zero := by simp only [hφ.zero, g.map_zero]
  add μ ν := by simp only [hφ.add, g.map_add]
  smul r μ := by simp only [hφ.smul, g.map_smul]

def homFrom (A B : EMAlgebra (setMonad R)) (g : SemimodHom (emToMod A) (emToMod B)) : EMHom A B where
  hom := g.toFun
  comm := by
    show (fun μ => g.toFun (A.alg μ)) = (fun μ => B.alg (measMap g.toFun μ))
    exact ext_lin (emToMod B) _ _ ((alg_lin A).hom g)
      (IsLin.comp _ (measMap_lin R _) (alg_lin B))
      (fun x => by
        show g.toFun (A.alg (dirac x)) = B.alg (measMap g.toFun (dirac x))
        rw [measMap_dirac, alg_dirac, alg_dirac])

def homEquiv (A B : EMAlgebra (setMonad R)) : EMHom A B ≃ SemimodHom (emEquiv A) (emEquiv B) where
  toFun := homTo A B
  invFun := homFrom A B
  left_inv _ := rfl
  right_inv _ := rfl

theorem part1 (R : CommSemiring.{0}) :
      ∃ (H_set : CatMonad.{1, 0}
          { Obj := Type 0
            Hom := fun X Y => X → Y
            id := fun _ x => x
            comp := fun g f x => g (f x)
            comp_id_left := fun _ => rfl
            comp_id_right := fun _ => rfl
            comp_assoc := fun _ _ _ => rfl }),
        (∀ X, H_set.T.onObj X = FinSuppMeas R X) ∧
        (∃ eObj : EMAlgebra H_set ≃ CommSemimodule.{0} R,
          ∀ A B : EMAlgebra H_set,
            Nonempty (EMHom A B ≃ SemimodHom (eObj A) (eObj B))) :=
  ⟨setMonad R, fun _ => rfl, emEquiv, fun A B => ⟨homEquiv A B⟩⟩

end em
end OMA.Q312148


namespace OMA.Q312148
open OMA.S_mo_312148

universe v

section cat
variable {C : SmallCat.{u, v}}

lemma comp_assoc' (C : SmallCat.{u, v}) {W X Y Z : C.Obj} (h : C.Hom Y Z) (g : C.Hom X Y)
    (f : C.Hom W X) : C.comp (C.comp h g) f = C.comp h (C.comp g f) := C.comp_assoc h g f

abbrev klCat (M : CatMonad C) : SmallCat.{u, v} where
  Obj := C.Obj
  Hom X Y := C.Hom X (M.T.onObj Y)
  id X := M.eta X
  comp g f := C.comp (M.mu _) (C.comp (M.T.onHom g) f)
  comp_id_left f := by
    rw [← comp_assoc', M.mu_eta_right, C.comp_id_left]
  comp_id_right f := by
    rw [M.eta_nat, ← comp_assoc', M.mu_eta_left, C.comp_id_left]
  comp_assoc h g f := by
    simp only [M.T.map_comp, comp_assoc']
    rw [← comp_assoc' C (M.mu _) (M.T.onHom (M.mu _)), ← M.mu_assoc, comp_assoc',
      ← comp_assoc' C (M.mu _) (M.T.onHom (M.T.onHom h)), ← M.mu_nat, comp_assoc']


def klF (M : CatMonad C) : CatFunctor C (klCat M) where
  onObj X := X
  onHom f := C.comp (M.eta _) f
  map_id X := C.comp_id_right _
  map_comp g f := by
    show C.comp (M.eta _) (C.comp g f) =
      C.comp (M.mu _) (C.comp (M.T.onHom (C.comp (M.eta _) g)) (C.comp (M.eta _) f))
    rw [← comp_assoc' C (M.T.onHom _) (M.eta _) f, M.eta_nat, comp_assoc',
      ← comp_assoc' C (M.mu _) (M.eta _), M.mu_eta_left, C.comp_id_left, comp_assoc']

def klU (M : CatMonad C) : CatFunctor (klCat M) C where
  onObj X := M.T.onObj X
  onHom f := C.comp (M.mu _) (M.T.onHom f)
  map_id X := M.mu_eta_right X
  map_comp g f := by
    show C.comp (M.mu _) (M.T.onHom (C.comp (M.mu _) (C.comp (M.T.onHom g) f))) =
      C.comp (C.comp (M.mu _) (M.T.onHom g)) (C.comp (M.mu _) (M.T.onHom f))
    rw [M.T.map_comp, M.T.map_comp, ← comp_assoc', ← M.mu_assoc]
    simp only [comp_assoc']
    rw [← comp_assoc' C (M.mu _) (M.T.onHom (M.T.onHom g)), ← M.mu_nat, comp_assoc']

def klFact (M : CatMonad C) : MonadFactorization M where
  D := klCat M
  F := klF M
  U := klU M
  uf_obj X := rfl
  counit Y := C.id (M.T.onObj Y)
  counit_nat k := by
    show C.comp (M.mu _) (C.comp (M.T.onHom k) (C.id _)) =
      C.comp (M.mu _) (C.comp (M.T.onHom (C.id _)) (C.comp (M.eta _) (C.comp (M.mu _) (M.T.onHom k))))
    rw [M.T.map_id, C.comp_id_left, C.comp_id_right, ← comp_assoc', M.mu_eta_left, C.comp_id_left]
  triangle_F X := by
    show C.comp (M.mu _) (C.comp (M.T.onHom (C.id _)) (C.comp (M.eta _) (M.eta X))) = M.eta X
    rw [M.T.map_id, C.comp_id_left, ← comp_assoc', M.mu_eta_left, C.comp_id_left]
  triangle_U Y := by
    show C.comp (C.comp (M.mu _) (M.T.onHom (C.id _))) (M.eta _) = C.id _
    rw [M.T.map_id, C.comp_id_right, M.mu_eta_left]
  uf_hom f := by
    show C.comp (M.mu _) (M.T.onHom (C.comp (M.eta _) f)) = M.T.onHom f
    rw [M.T.map_comp, ← comp_assoc', M.mu_eta_right, C.comp_id_left]
  mu_eq X := by
    show C.comp (M.mu _) (M.T.onHom (C.id _)) = M.mu X
    rw [M.T.map_id, C.comp_id_right]


lemma EMHom.ext' {M : CatMonad C} {A B : EMAlgebra M} {f g : EMHom A B} (h : f.hom = g.hom) :
    f = g := by
  cases f; cases g; cases h; rfl

def emId {M : CatMonad C} (A : EMAlgebra M) : EMHom A A :=
  ⟨C.id _, by rw [C.comp_id_left, M.T.map_id, C.comp_id_right]⟩

def emComp {M : CatMonad C} {A B D : EMAlgebra M} (g : EMHom B D) (f : EMHom A B) : EMHom A D :=
  ⟨C.comp g.hom f.hom, by
    rw [comp_assoc', f.comm, ← comp_assoc', g.comm, comp_assoc', M.T.map_comp]⟩

abbrev emCat (M : CatMonad C) : SmallCat.{max u v, v} where
  Obj := EMAlgebra M
  Hom A B := EMHom A B
  id A := emId A
  comp g f := emComp g f
  comp_id_left _ := EMHom.ext' (C.comp_id_left _)
  comp_id_right _ := EMHom.ext' (C.comp_id_right _)
  comp_assoc _ _ _ := EMHom.ext' (C.comp_assoc _ _ _)


end cat

section emf
variable {C : SmallCat.{max u v, v}}

def freeAlg (M : CatMonad C) (X : C.Obj) : EMAlgebra M :=
  ⟨M.T.onObj X, M.mu X, M.mu_eta_left X, M.mu_assoc X⟩

def emF (M : CatMonad C) : CatFunctor C (emCat M) where
  onObj X := freeAlg M X
  onHom f := ⟨M.T.onHom f, M.mu_nat f⟩
  map_id X := EMHom.ext' (M.T.map_id X)
  map_comp g f := EMHom.ext' (M.T.map_comp g f)

def emU (M : CatMonad C) : CatFunctor (emCat M) C where
  onObj A := A.carrier
  onHom f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def emFact (M : CatMonad C) : MonadFactorization M where
  D := emCat M
  F := emF M
  U := emU M
  uf_obj X := rfl
  counit A := ⟨A.alg, A.alg_mul⟩
  counit_nat k := EMHom.ext' k.comm
  triangle_F X := EMHom.ext' (M.mu_eta_right X)
  triangle_U A := A.alg_unit
  uf_hom f := rfl
  mu_eq X := rfl


lemma castHom_self (C : SmallCat.{max u v, v}) {X Y : C.Obj} (h : X = X) (h' : Y = Y)
    (f : C.Hom X Y) : castHom C h h' f = f := rfl

lemma castHom_castHom (C : SmallCat.{max u v, v}) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (a : X₂ = X₃) (b : Y₂ = Y₃) (c : X₁ = X₂) (d : Y₁ = Y₂) (f : C.Hom X₁ Y₁) :
    castHom C a b (castHom C c d f) = castHom C (c.trans a) (d.trans b) f := by
  subst a b c d; rfl

lemma castHom_em_hom {M : CatMonad C} {A₁ A₂ B₁ B₂ : EMAlgebra M} (h : A₁ = A₂) (h' : B₁ = B₂)
    (f : EMHom A₁ B₁) :
    (castHom (emCat M) h h' f).hom =
      castHom C (congrArg EMAlgebra.carrier h) (congrArg EMAlgebra.carrier h') f.hom := by
  subst h h'; rfl

lemma emAlg_eq {M : CatMonad C} (A B : EMAlgebra M) (hB : B.carrier = A.carrier)
    (halg : castHom C (congrArg M.T.onObj hB) hB B.alg = A.alg) : B = A := by
  obtain ⟨c, a, p, q⟩ := A
  obtain ⟨c', a', p', q'⟩ := B
  simp only at hB
  subst hB
  simp only [castHom_self] at halg
  subst halg
  rfl

theorem em_terminal (M : CatMonad C) (E : MonadFactorization M) :
    ∃ K : FactorizationMor E (emFact M),
      ∀ K' : FactorizationMor E (emFact M), (∀ Y, K.K.onObj Y = K'.K.onObj Y) := by
  obtain ⟨⟨Tobj, Thom, hT1, hT2⟩, eta, mu, h1, h2, h3, h4, h5⟩ := M
  obtain ⟨D, F, U, uf_obj, counit, cn, tF, tU, uf_hom, mu_eq⟩ := E
  have hT : Tobj = fun X => U.onObj (F.onObj X) := (funext uf_obj).symm
  subst hT
  have hmu : mu = fun X => U.onHom (counit (F.onObj X)) := (funext mu_eq).symm
  subst hmu
  have hTh : @Thom = fun X Y f => U.onHom (F.onHom (X := X) (Y := Y) f) := by
    funext X Y f; exact (uf_hom f).symm
  subst hTh
  refine ⟨⟨⟨fun Y => ⟨U.onObj Y, U.onHom (counit Y), tU Y, ?_⟩,
      fun {Y₁ Y₂} k => ⟨U.onHom k, ?_⟩,
      fun Y => EMHom.ext' (U.map_id Y),
      fun g f => EMHom.ext' (U.map_comp g f)⟩,
      fun X => rfl, fun f => rfl, fun Y => rfl, fun g => rfl, fun Y => EMHom.ext' ((castHom_em_hom _ _ _).trans (castHom_self C _ _ _))⟩, ?_⟩
  · show C.comp (U.onHom (counit Y)) (U.onHom (counit (F.onObj (U.onObj Y)))) =
      C.comp (U.onHom (counit Y)) (U.onHom (F.onHom (U.onHom (counit Y))))
    rw [← U.map_comp, ← U.map_comp, cn]
  · show C.comp (U.onHom k) (U.onHom (counit Y₁)) =
      C.comp (U.onHom (counit Y₂)) (U.onHom (F.onHom (U.onHom k)))
    rw [← U.map_comp, ← U.map_comp, cn]
  · intro K' Y
    refine emAlg_eq (K'.K.onObj Y) _ ?_ ?_
    · exact (K'.comm_U_obj Y).symm
    have hc := (castHom_em_hom _ _ _).symm.trans (congrArg EMHom.hom (K'.comm_counit Y))
    have hu := K'.comm_U_hom (counit Y)
    refine Eq.trans (congrArg (castHom C _ _) hu.symm) ?_
    refine Eq.trans (castHom_castHom C _ _ _ _ _) ?_
    exact hc


lemma castHom_comp (D : SmallCat.{max u v, v}) {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : D.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂) (g : D.Hom Y₁ Z₁) (f : D.Hom X₁ Y₁) :
    castHom D hX hZ (D.comp g f) = D.comp (castHom D hY hZ g) (castHom D hX hY f) := by
  subst hX hY hZ; rfl

lemma castHom_counit {D : SmallCat.{max u v, v}} (F : CatFunctor C D) (U : CatFunctor D C)
    (counit : ∀ Y, D.Hom (F.onObj (U.onObj Y)) Y) {A B : D.Obj} (h : A = B) :
    castHom D (congrArg (fun Y => F.onObj (U.onObj Y)) h) h (counit A) = counit B := by
  subst h; rfl

theorem kl_initial (M : CatMonad C) (E : MonadFactorization M) :
    ∃ L : FactorizationMor (klFact M) E,
      ∀ L' : FactorizationMor (klFact M) E,
        (∀ X, L.K.onObj X = L'.K.onObj X) ∧
        (∀ {X Y} (f : (klFact M).D.Hom ((klFact M).F.onObj X) ((klFact M).F.onObj Y)),
          castHom E.D (L.comm_F_obj X) (L.comm_F_obj Y) (L.K.onHom f) =
          castHom E.D (L'.comm_F_obj X) (L'.comm_F_obj Y) (L'.K.onHom f)) := by
  obtain ⟨⟨Tobj, Thom, hT1, hT2⟩, eta, mu, h1, h2, h3, h4, h5⟩ := M
  obtain ⟨D, F, U, uf_obj, counit, cn, tF, tU, uf_hom, mu_eq⟩ := E
  have hT : Tobj = fun X => U.onObj (F.onObj X) := (funext uf_obj).symm
  subst hT
  have hmu : mu = fun X => U.onHom (counit (F.onObj X)) := (funext mu_eq).symm
  subst hmu
  have hTh : @Thom = fun X Y f => U.onHom (F.onHom (X := X) (Y := Y) f) := by
    funext X Y f; exact (uf_hom f).symm
  subst hTh
  have DA := @D.comp_assoc
  refine ⟨⟨⟨fun X => F.onObj X, fun {X Y} f => D.comp (counit (F.onObj Y)) (F.onHom f),
      fun X => tF X, ?_⟩, fun X => rfl, ?_, fun Y => rfl, ?_, ?_⟩, ?_⟩
  · intro X Y Z g f
    show D.comp (counit (F.onObj Z)) (F.onHom (C.comp (U.onHom (counit (F.onObj Z)))
        (C.comp (U.onHom (F.onHom g)) f))) =
      D.comp (D.comp (counit (F.onObj Z)) (F.onHom g)) (D.comp (counit (F.onObj Y)) (F.onHom f))
    have e1 := F.map_comp (U.onHom (counit (F.onObj Z))) (C.comp (U.onHom (F.onHom g)) f)
    have e2 := F.map_comp (U.onHom (F.onHom g)) f
    have c1 := cn (F.onHom g)
    have c2 := cn (counit (F.onObj Z))
    rw [e1, e2, DA, ← DA (F.onHom g) (counit _) (F.onHom f), c1,
      ← DA (counit (F.onObj Z)) (D.comp (counit _) _), ← DA (counit (F.onObj Z)) (counit _), c2]
    simp only [DA]
  · intro X Y f
    show D.comp (counit (F.onObj Y)) (F.onHom (C.comp (eta Y) f)) = F.onHom f
    rw [F.map_comp, ← DA]
    rw [show D.comp (counit (F.onObj Y)) (F.onHom (eta Y)) = D.id _ from tF Y, D.comp_id_left]
  · intro Y₁ Y₂ g
    show U.onHom (D.comp (counit (F.onObj Y₂)) (F.onHom g)) =
      C.comp (U.onHom (counit (F.onObj Y₂))) (U.onHom (F.onHom g))
    rw [U.map_comp]
  · intro Y
    show D.comp (counit (F.onObj Y)) (F.onHom (C.id _)) = counit (F.onObj Y)
    rw [F.map_id, D.comp_id_right]
  · intro L'
    refine ⟨fun X => (L'.comm_F_obj X).symm, ?_⟩
    intro X Y f
    change C.Hom X (U.onObj (F.onObj Y)) at f
    have hm := L'.K.map_comp (X := X) (Y := U.onObj (F.onObj Y)) (Z := Y)
      (C.id (U.onObj (F.onObj Y))) (C.comp (eta _) f)
    have hf : C.comp (U.onHom (counit (F.onObj Y)))
        (C.comp (U.onHom (F.onHom (C.id (U.onObj (F.onObj Y))))) (C.comp (eta _) f)) = f := by
      rw [F.map_id, U.map_id]
      simp only [C.comp_id_left]
      rw [← C.comp_assoc]
      rw [show C.comp (U.onHom (counit (F.onObj Y))) (eta (U.onObj (F.onObj Y))) = C.id _ from h3 Y]
      simp only [C.comp_id_left]
    have hm' : L'.K.onHom (X := X) (Y := Y) f = D.comp (L'.K.onHom (X := U.onObj (F.onObj Y)) (Y := Y)
        (C.id (U.onObj (F.onObj Y)))) (L'.K.onHom (X := X) (Y := U.onObj (F.onObj Y))
          (C.comp (eta _) f)) := by
      rw [← hm]; exact congrArg _ hf.symm
    refine Eq.trans ?_ (congrArg (castHom D (L'.comm_F_obj X) (L'.comm_F_obj Y)) hm').symm
    refine Eq.trans ?_ (castHom_comp D _ (L'.comm_F_obj (U.onObj (F.onObj Y))) _ _ _).symm
    have hFf := L'.comm_F_hom (X := X) (Y := U.onObj (F.onObj Y)) f
    have hcu := L'.comm_counit Y
    show D.comp (counit (F.onObj Y)) (F.onHom f) = _
    refine congrArg₂ D.comp ?_ hFf.symm
    refine (castHom_counit F U counit (L'.comm_F_obj Y)).symm.trans ?_
    refine (congrArg (castHom D _ _) hcu.symm).trans ?_
    exact castHom_castHom D _ _ _ _ _


end emf

theorem part2 :
    (∀ (C : SmallCat.{max u v, v}) (M : CatMonad C),
      ∃ (Kl EM : MonadFactorization M),
        (∀ E : MonadFactorization M,
          ∃ L : FactorizationMor Kl E,
            ∀ L' : FactorizationMor Kl E,
              (∀ X, L.K.onObj X = L'.K.onObj X) ∧
              (∀ {X Y} (f : Kl.D.Hom (Kl.F.onObj X) (Kl.F.onObj Y)),
                castHom E.D (L.comm_F_obj X) (L.comm_F_obj Y) (L.K.onHom f) =
                castHom E.D (L'.comm_F_obj X) (L'.comm_F_obj Y) (L'.K.onHom f))) ∧
        (∀ E : MonadFactorization M,
          ∃ K : FactorizationMor E EM,
            ∀ K' : FactorizationMor E EM,
              (∀ Y, K.K.onObj Y = K'.K.onObj Y))) :=
  fun _ M => ⟨klFact M, emFact M, fun E => kl_initial M E, fun E => em_terminal M E⟩

end OMA.Q312148


namespace OMA.Q312148

open OMA.S_mo_312148

abbrev natMod : CommSemimodule.{0} natSemiring where
  Carrier := Nat
  zero := 0
  add := Nat.add
  smul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  smul_add := Nat.left_distrib
  add_smul := Nat.right_distrib
  mul_smul := Nat.mul_assoc
  one_smul := Nat.one_mul
  zero_smul := Nat.zero_mul
  smul_zero := Nat.mul_zero

lemma part5a : measAdd (R := natSemiring) (dirac false) (dirac true) ≠
      measSmul (R := natSemiring) (2 : Nat) (dirac false) := by
  intro h
  have := congrArg (measEval natMod (fun b : Bool => if b then (1 : Nat) else 0)) h
  exact absurd this (by decide)

def boolSmul (r : Nat) (b : Bool) : Bool := if r % 2 = 0 then false else b

def z2Mod : CommSemimodule.{0} natSemiring where
  Carrier := Bool
  zero := false
  add := xor
  smul := boolSmul
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  smul_add := fun r x y => by
    unfold boolSmul; split_ifs <;> cases x <;> cases y <;> rfl
  add_smul := fun (r s : Nat) x => by
    show boolSmul (r + s) x = xor (boolSmul r x) (boolSmul s x)
    unfold boolSmul
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
    simp [Nat.add_mod, hr, hs]
  mul_smul := fun (r s : Nat) x => by
    show boolSmul (r * s) x = boolSmul r (boolSmul s x)
    unfold boolSmul
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
    simp [Nat.mul_mod, hr, hs]
  one_smul := fun x => by show boolSmul 1 x = x; simp [boolSmul]
  zero_smul := fun x => by show boolSmul 0 x = false; simp [boolSmul]
  smul_zero := fun r => by show boolSmul r false = false; simp [boolSmul]

def unitMod : CommSemimodule.{0} natSemiring where
  Carrier := PUnit
  zero := ()
  add := fun _ _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl
  zero_smul := fun _ => rfl
  smul_zero := fun _ => rfl

def toUnitH (M : CommSemimodule.{0} natSemiring) : SemimodHom M unitMod :=
  ⟨fun _ => (), rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def z2Gpd : SemimodGpd.{0} natSemiring where
  Ob := unitMod
  Mor := z2Mod
  src := toUnitH z2Mod
  tgt := toUnitH z2Mod
  idMor := ⟨fun _ => false, rfl, fun _ _ => rfl, fun r _ => by
    show false = boolSmul r false; simp [boolSmul]⟩
  inv := ⟨fun b => b, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  comp := fun g f _ => xor g f
  src_id := fun _ => rfl
  tgt_id := fun _ => rfl
  src_inv := fun _ => rfl
  tgt_inv := fun _ => rfl
  src_comp := fun _ _ _ => rfl
  tgt_comp := fun _ _ _ => rfl
  comp_id_left := fun f => by cases f <;> rfl
  comp_id_right := fun f => by cases f <;> rfl
  comp_assoc := fun h g f _ _ => by cases h <;> cases g <;> cases f <;> rfl
  comp_inv_left := fun f => by cases f <;> rfl
  comp_inv_right := fun f => by cases f <;> rfl
  comp_zero := rfl
  comp_add := fun g₁ f₁ g₂ f₂ _ _ => by
    cases g₁ <;> cases f₁ <;> cases g₂ <;> cases f₂ <;> rfl
  comp_smul := fun (r : Nat) (g f : Bool) _ => by
    show xor (boolSmul r g) (boolSmul r f) = boolSmul r (xor g f)
    unfold boolSmul; by_cases hr : r % 2 = 0 <;> simp [hr]

def z2Fun : GpdFunctor bZ2Groupoid (forgetSemimodGpd z2Gpd) where
  onObj := fun _ => ()
  onMor := fun b => b
  map_src := fun _ => rfl
  map_tgt := fun _ => rfl
  map_id := fun _ => rfl
  map_inv := fun _ => rfl
  map_comp := fun _ _ _ => rfl

lemma part5 : (measAdd (R := natSemiring) (dirac false) (dirac true) ≠
      measSmul (R := natSemiring) (2 : Nat) (dirac false) ∧
      ∃ (M : SemimodGpd.{0} natSemiring) (Φ : GpdFunctor bZ2Groupoid (forgetSemimodGpd M)),
        Φ.onMor false ≠ Φ.onMor true) :=
  ⟨part5a, z2Gpd, z2Fun, Bool.noConfusion⟩

def mu1 : FinSuppMeas natSemiring (Bool × Bool) :=
  measAdd (dirac (false, false)) (dirac (true, true))
def mu2 : FinSuppMeas natSemiring (Bool × Bool) :=
  measAdd (dirac (false, true)) (dirac (true, false))

lemma part6 : (∃ μ₁ μ₂ : FinSuppMeas natSemiring (Bool × Bool),
      μ₁ ≠ μ₂ ∧
      measMap Prod.fst μ₁ = measMap Prod.fst μ₂ ∧
      measMap Prod.snd μ₁ = measMap Prod.snd μ₂) := by
  refine ⟨mu1, mu2, ?_, rfl, ?_⟩
  · intro h
    have := congrArg (measEval natMod (fun p : Bool × Bool => if p.1 = p.2 then (1 : Nat) else 0)) h
    exact absurd this (by decide)
  · exact Quotient.sound (fun M f => by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalList]
      rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.smul _ (f false))])

end OMA.Q312148

namespace OMA.Q312148
open OMA.S_mo_312148

section p3
variable {R : CommSemiring.{0}}

/-- indiscrete product semimodule -/
def prodMod (N : CommSemimodule.{0} R) : CommSemimodule.{0} R where
  Carrier := N.Carrier × N.Carrier
  zero := (N.zero, N.zero)
  add a b := (N.add a.1 b.1, N.add a.2 b.2)
  smul r a := (N.smul r a.1, N.smul r a.2)
  add_assoc a b c := by simp only [N.add_assoc]
  add_comm a b := by simp only [N.add_comm a.1, N.add_comm a.2]
  zero_add a := by simp only [N.zero_add]
  smul_add r a b := by simp only [N.smul_add]
  add_smul r s a := by simp only [N.add_smul]
  mul_smul r s a := by simp only [N.mul_smul]
  one_smul a := by simp only [N.one_smul]
  zero_smul a := by simp only [N.zero_smul]
  smul_zero r := by simp only [N.smul_zero]

def indisc (N : CommSemimodule.{0} R) : SemimodGpd.{0} R where
  Ob := N
  Mor := prodMod N
  src := ⟨fun a => a.1, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  tgt := ⟨fun a => a.2, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  idMor := ⟨fun x => (x, x), rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  inv := ⟨fun a => (a.2, a.1), rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  comp g f _ := (f.1, g.2)
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  comp_id_left _ := rfl
  comp_id_right _ := rfl
  comp_assoc _ _ _ _ _ := rfl
  comp_inv_left f := rfl
  comp_inv_right f := rfl
  comp_zero := rfl
  comp_add _ _ _ _ _ _ := rfl
  comp_smul _ _ _ _ := rfl

variable (R) (G : SmallGroupoid.{0})

inductive Tm : Type
  | gen : G.Mor → Tm
  | zero : Tm
  | add : Tm → Tm → Tm
  | smul : R.Carrier → Tm → Tm
  | idm : FinSuppMeas R G.Obj → Tm
  | inv : Tm → Tm
  | comp : Tm → Tm → Tm

variable {R G}

def st : Tm R G → FinSuppMeas R G.Obj × FinSuppMeas R G.Obj
  | .gen f => (dirac (G.src f), dirac (G.tgt f))
  | .zero => (measZero R G.Obj, measZero R G.Obj)
  | .add a b => (measAdd (st a).1 (st b).1, measAdd (st a).2 (st b).2)
  | .smul r a => (measSmul r (st a).1, measSmul r (st a).2)
  | .idm x => (x, x)
  | .inv a => ((st a).2, (st a).1)
  | .comp a b => ((st b).1, (st a).2)

def WF : Tm R G → Prop
  | .gen _ => True
  | .zero => True
  | .add a b => WF a ∧ WF b
  | .smul _ a => WF a
  | .idm _ => True
  | .inv a => WF a
  | .comp a b => WF a ∧ WF b ∧ (st a).1 = (st b).2

section interp
variable (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M))

def ev : FinSuppMeas R G.Obj → M.Ob.Carrier := measEval M.Ob Φ.onObj

def interp : (t : Tm R G) → WF t →
    {m : M.Mor.Carrier // M.src.toFun m = ev M Φ (st t).1 ∧ M.tgt.toFun m = ev M Φ (st t).2}
  | .gen f, _ => ⟨Φ.onMor f, by
      refine ⟨(Φ.map_src f).trans (measEval_dirac _ _ _).symm,
        (Φ.map_tgt f).trans (measEval_dirac _ _ _).symm⟩⟩
  | .zero, _ => ⟨M.Mor.zero, by
      refine ⟨M.src.map_zero.trans (measEval_lin M.Ob _).zero.symm,
        M.tgt.map_zero.trans (measEval_lin M.Ob _).zero.symm⟩⟩
  | .add a b, w =>
      let x := interp a w.1
      let y := interp b w.2
      ⟨M.Mor.add x.1 y.1, by
        refine ⟨?_, ?_⟩
        · rw [M.src.map_add, x.2.1, y.2.1]; exact ((measEval_lin M.Ob _).add _ _).symm
        · rw [M.tgt.map_add, x.2.2, y.2.2]; exact ((measEval_lin M.Ob _).add _ _).symm⟩
  | .smul r a, w =>
      let x := interp a w
      ⟨M.Mor.smul r x.1, by
        refine ⟨?_, ?_⟩
        · rw [M.src.map_smul, x.2.1]; exact ((measEval_lin M.Ob _).smul _ _).symm
        · rw [M.tgt.map_smul, x.2.2]; exact ((measEval_lin M.Ob _).smul _ _).symm⟩
  | .idm x, _ => ⟨M.idMor.toFun (ev M Φ x), M.src_id _, M.tgt_id _⟩
  | .inv a, w =>
      let x := interp a w
      ⟨M.inv.toFun x.1, (M.src_inv _).trans x.2.2, (M.tgt_inv _).trans x.2.1⟩
  | .comp a b, w =>
      let x := interp a w.1
      let y := interp b w.2.1
      ⟨M.comp x.1 y.1 (by rw [x.2.1, y.2.2, w.2.2]),
        (M.src_comp _ _ _).trans y.2.1, (M.tgt_comp _ _ _).trans x.2.2⟩

end interp

variable (R G)

abbrev WT : Type := {t : Tm R G // WF t}

def tmSetoid : Setoid (WT R G) where
  r a b := ∀ (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)),
    (interp M Φ a.1 a.2).1 = (interp M Φ b.1 b.2).1
  iseqv := ⟨fun _ _ _ => rfl, fun h M Φ => (h M Φ).symm, fun h₁ h₂ M Φ => (h₁ M Φ).trans (h₂ M Φ)⟩

abbrev QM : Type := Quotient (tmSetoid R G)

variable {R G}

def interpQ (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)) : QM R G → M.Mor.Carrier :=
  Quotient.lift (fun a : WT R G => (interp M Φ a.1 a.2).1) (fun _ _ h => h M Φ)

lemma QM_ext {a b : QM R G} (h : ∀ M Φ, interpQ M Φ a = interpQ M Φ b) : a = b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound (fun M Φ => h M Φ)

def zeroQ : QM R G := Quotient.mk _ ⟨.zero, trivial⟩
def genQ (f : G.Mor) : QM R G := Quotient.mk _ ⟨.gen f, trivial⟩
def idQ (x : FinSuppMeas R G.Obj) : QM R G := Quotient.mk _ ⟨.idm x, trivial⟩
def addQ : QM R G → QM R G → QM R G :=
  Quotient.map₂ (fun a b => ⟨.add a.1 b.1, a.2, b.2⟩) (fun _ _ h₁ _ _ h₂ M Φ => by
    show M.Mor.add _ _ = M.Mor.add _ _
    rw [h₁ M Φ, h₂ M Φ])
def smulQ (r : R.Carrier) : QM R G → QM R G :=
  Quotient.map (fun a => ⟨.smul r a.1, a.2⟩) (fun _ _ h M Φ => by
    show M.Mor.smul _ _ = M.Mor.smul _ _
    rw [h M Φ])
def invQ : QM R G → QM R G :=
  Quotient.map (fun a => ⟨.inv a.1, a.2⟩) (fun _ _ h M Φ => by
    show M.inv.toFun _ = M.inv.toFun _
    rw [h M Φ])

/-- the model in the indiscrete groupoid -/
def Φ0 (G : SmallGroupoid.{0}) : GpdFunctor G (forgetSemimodGpd (indisc (freeSemimodule R G.Obj))) where
  onObj x := dirac x
  onMor f := (dirac (G.src f), dirac (G.tgt f))
  map_src _ := rfl
  map_tgt _ := rfl
  map_id x := by
    show (dirac (G.src (G.idMor x)), dirac (G.tgt (G.idMor x))) = (dirac x, dirac x)
    rw [G.src_id, G.tgt_id]
  map_inv f := by
    show (dirac (G.src (G.inv f)), dirac (G.tgt (G.inv f))) = (dirac (G.tgt f), dirac (G.src f))
    rw [G.src_inv, G.tgt_inv]
  map_comp g f h := by
    show (dirac (G.src (G.comp g f h)), dirac (G.tgt (G.comp g f h))) = (dirac (G.src f), dirac (G.tgt g))
    rw [G.src_comp, G.tgt_comp]

lemma ev0 (μ : FinSuppMeas R G.Obj) : ev (indisc (freeSemimodule R G.Obj)) (Φ0 G) μ = μ := by
  have := ext_lin (freeSemimodule R G.Obj) (measEval (freeSemimodule R G.Obj) (fun x => dirac x))
    (fun μ => μ) (measEval_lin _ _) id_lin (fun x => measEval_dirac _ _ x)
  exact congrFun this μ

lemma st_eq {a b : WT R G} (h : (tmSetoid R G) a b) : st a.1 = st b.1 := by
  have e := h _ (Φ0 G)
  have p1 := ((interp _ (Φ0 G) a.1 a.2).2.1).trans (ev0 _)
  have p2 := ((interp _ (Φ0 G) a.1 a.2).2.2).trans (ev0 _)
  have q1 := ((interp _ (Φ0 G) b.1 b.2).2.1).trans (ev0 _)
  have q2 := ((interp _ (Φ0 G) b.1 b.2).2.2).trans (ev0 _)
  apply Prod.ext
  · exact p1.symm.trans ((congrArg (fun m : (prodMod (freeSemimodule R G.Obj)).Carrier => m.1) e).trans q1)
  · exact p2.symm.trans ((congrArg (fun m : (prodMod (freeSemimodule R G.Obj)).Carrier => m.2) e).trans q2)

def stQ : QM R G → FinSuppMeas R G.Obj × FinSuppMeas R G.Obj :=
  Quotient.lift (fun a : WT R G => st a.1) (fun _ _ h => st_eq h)

lemma stQ_out (m : QM R G) : st (Quotient.out m).1 = stQ m := by
  conv_rhs => rw [← Quotient.out_eq m]
  rfl

noncomputable def compQ (g f : QM R G) (h : (stQ g).1 = (stQ f).2) : QM R G :=
  Quotient.mk _ ⟨.comp (Quotient.out g).1 (Quotient.out f).1, (Quotient.out g).2, (Quotient.out f).2,
    by rw [stQ_out, stQ_out]; exact h⟩

section ilem
variable (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M))

lemma interpQ_st (m : QM R G) : M.src.toFun (interpQ M Φ m) = ev M Φ (stQ m).1 ∧
    M.tgt.toFun (interpQ M Φ m) = ev M Φ (stQ m).2 := by
  induction m using Quotient.inductionOn with
  | h a => exact (interp M Φ a.1 a.2).2

lemma interpQ_src (m : QM R G) : M.src.toFun (interpQ M Φ m) = ev M Φ (stQ m).1 :=
  (interpQ_st M Φ m).1
lemma interpQ_tgt (m : QM R G) : M.tgt.toFun (interpQ M Φ m) = ev M Φ (stQ m).2 :=
  (interpQ_st M Φ m).2

lemma interpQ_zero : interpQ M Φ (zeroQ : QM R G) = M.Mor.zero := rfl
lemma interpQ_gen (f : G.Mor) : interpQ M Φ (genQ f) = Φ.onMor f := rfl
lemma interpQ_id (x) : interpQ M Φ (idQ x : QM R G) = M.idMor.toFun (ev M Φ x) := rfl
lemma interpQ_add (a b : QM R G) : interpQ M Φ (addQ a b) = M.Mor.add (interpQ M Φ a) (interpQ M Φ b) := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rfl
lemma interpQ_smul (r) (a : QM R G) : interpQ M Φ (smulQ r a) = M.Mor.smul r (interpQ M Φ a) := by
  induction a using Quotient.inductionOn
  rfl
lemma interpQ_inv (a : QM R G) : interpQ M Φ (invQ a) = M.inv.toFun (interpQ M Φ a) := by
  induction a using Quotient.inductionOn
  rfl

lemma comp_congr {a a' b b' : M.Mor.Carrier} (ha : a = a') (hb : b = b')
    (p : M.src.toFun a = M.tgt.toFun b) (p' : M.src.toFun a' = M.tgt.toFun b') :
    M.comp a b p = M.comp a' b' p' := by subst ha hb; rfl

lemma interpQ_comp_aux (g f : QM R G) (h : (stQ g).1 = (stQ f).2) :
    M.src.toFun (interpQ M Φ g) = M.tgt.toFun (interpQ M Φ f) := by
  rw [interpQ_src, interpQ_tgt, h]

lemma interpQ_comp (g f : QM R G) (h : (stQ g).1 = (stQ f).2) :
    interpQ M Φ (compQ g f h) = M.comp (interpQ M Φ g) (interpQ M Φ f) (interpQ_comp_aux M Φ g f h) := by
  show M.comp _ _ _ = _
  apply comp_congr
  · show interpQ M Φ (Quotient.mk _ (Quotient.out g)) = _
    rw [Quotient.out_eq]
  · show interpQ M Φ (Quotient.mk _ (Quotient.out f)) = _
    rw [Quotient.out_eq]

end ilem

lemma stQ_add (a b : QM R G) : stQ (addQ a b) = (measAdd (stQ a).1 (stQ b).1, measAdd (stQ a).2 (stQ b).2) := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rfl
lemma stQ_smul (r) (a : QM R G) : stQ (smulQ r a) = (measSmul r (stQ a).1, measSmul r (stQ a).2) := by
  induction a using Quotient.inductionOn
  rfl
lemma stQ_inv (a : QM R G) : stQ (invQ a) = ((stQ a).2, (stQ a).1) := by
  induction a using Quotient.inductionOn
  rfl
lemma stQ_comp (g f : QM R G) (h) : stQ (compQ g f h) = ((stQ f).1, (stQ g).2) := by
  show ((st (Quotient.out f).1).1, (st (Quotient.out g).1).2) = _
  rw [stQ_out, stQ_out]

lemma ev_lin (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)) : IsLin M.Ob (ev M Φ) :=
  measEval_lin _ _

end p3
end OMA.Q312148

namespace OMA.Q312148
open OMA.S_mo_312148

section p3b
variable {R : CommSemiring.{0}} {G : SmallGroupoid.{0}}

noncomputable abbrev morMod (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) : CommSemimodule.{0} R where
  Carrier := QM R G
  zero := zeroQ
  add := addQ
  smul := smulQ
  add_assoc a b c := QM_ext (fun M Φ => by simp only [interpQ_add, M.Mor.add_assoc])
  add_comm a b := QM_ext (fun M Φ => by simp only [interpQ_add, M.Mor.add_comm])
  zero_add a := QM_ext (fun M Φ => by simp only [interpQ_add, interpQ_zero, M.Mor.zero_add])
  smul_add r a b := QM_ext (fun M Φ => by simp only [interpQ_add, interpQ_smul, M.Mor.smul_add])
  add_smul r s a := QM_ext (fun M Φ => by simp only [interpQ_add, interpQ_smul, M.Mor.add_smul])
  mul_smul r s a := QM_ext (fun M Φ => by simp only [interpQ_smul, M.Mor.mul_smul])
  one_smul a := QM_ext (fun M Φ => by simp only [interpQ_smul, M.Mor.one_smul])
  zero_smul a := QM_ext (fun M Φ => by simp only [interpQ_smul, interpQ_zero, M.Mor.zero_smul])
  smul_zero r := QM_ext (fun M Φ => by simp only [interpQ_smul, interpQ_zero, M.Mor.smul_zero])


lemma L_src_inv (a : QM R G) : (stQ (invQ a)).1 = (stQ a).2 := by rw [stQ_inv]
lemma L_tgt_inv (a : QM R G) : (stQ (invQ a)).2 = (stQ a).1 := by rw [stQ_inv]
lemma L_src_comp (g f : QM R G) (h) : (stQ (compQ g f h)).1 = (stQ f).1 := by rw [stQ_comp]
lemma L_tgt_comp (g f : QM R G) (h) : (stQ (compQ g f h)).2 = (stQ g).2 := by rw [stQ_comp]
lemma L_comp_id_left (f : QM R G) (h) : compQ (idQ (stQ f).2) f h = f := QM_ext (fun M Φ => by
    rw [interpQ_comp]
    refine (comp_congr M ?_ rfl _ (by rw [M.src_id])).trans (M.comp_id_left _)
    rw [interpQ_id, interpQ_tgt])
lemma L_comp_id_right (f : QM R G) (h) : compQ f (idQ (stQ f).1) h = f := QM_ext (fun M Φ => by
    rw [interpQ_comp]
    refine (comp_congr M rfl ?_ _ (by rw [M.tgt_id])).trans (M.comp_id_right _)
    rw [interpQ_id, interpQ_src])
lemma interpQ_comp' (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)) (g f : QM R G) (h)
    {a b : M.Mor.Carrier} (ha : interpQ M Φ g = a) (hb : interpQ M Φ f = b) (p) :
    interpQ M Φ (compQ g f h) = M.comp a b p :=
  (interpQ_comp M Φ g f h).trans (comp_congr M ha hb _ p)

lemma L_comp_assoc (h g f : QM R G) (h₁ h₂ h₃ h₄) :
    compQ (compQ h g h₁) f h₃ = compQ h (compQ g f h₂) h₄ := QM_ext (fun M Φ => by
    have e1 := interpQ_comp' M Φ h g h₁ rfl rfl (interpQ_comp_aux M Φ _ _ h₁)
    have e2 := interpQ_comp' M Φ g f h₂ rfl rfl (interpQ_comp_aux M Φ _ _ h₂)
    have e3 := interpQ_comp' M Φ _ f h₃ e1 rfl (by rw [M.src_comp]; exact interpQ_comp_aux M Φ _ _ h₂)
    have e4 := interpQ_comp' M Φ h _ h₄ rfl e2 (by rw [M.tgt_comp]; exact interpQ_comp_aux M Φ _ _ h₁)
    rw [e3, e4]
    exact M.comp_assoc _ _ _ _ _)
lemma L_comp_inv_left (f : QM R G) (h) : compQ (invQ f) f h = idQ (stQ f).1 := QM_ext (fun M Φ => by
    rw [interpQ_comp]
    refine (comp_congr M (interpQ_inv M Φ f) rfl _ (by rw [M.src_inv])).trans ?_
    rw [M.comp_inv_left, interpQ_id, interpQ_src])
lemma L_comp_inv_right (f : QM R G) (h) : compQ f (invQ f) h = idQ (stQ f).2 := QM_ext (fun M Φ => by
    rw [interpQ_comp]
    refine (comp_congr M rfl (interpQ_inv M Φ f) _ (by rw [M.tgt_inv])).trans ?_
    rw [M.comp_inv_right, interpQ_id, interpQ_tgt])
lemma L_comp_zero (h) : compQ (zeroQ : QM R G) zeroQ h = zeroQ := QM_ext (fun M Φ => by
    rw [interpQ_comp]
    exact (comp_congr M (interpQ_zero M Φ) (interpQ_zero M Φ) _ (by rw [M.src.map_zero, M.tgt.map_zero])).trans
      M.comp_zero)
lemma L_comp_add (g₁ f₁ g₂ f₂ : QM R G) (h₁ h₂ h) :
    compQ (addQ g₁ g₂) (addQ f₁ f₂) h = addQ (compQ g₁ f₁ h₁) (compQ g₂ f₂ h₂) := QM_ext (fun M Φ => by
    rw [interpQ_comp' M Φ _ _ h (interpQ_add M Φ g₁ g₂) (interpQ_add M Φ f₁ f₂)
      (by rw [M.src.map_add, M.tgt.map_add, interpQ_comp_aux M Φ _ _ h₁, interpQ_comp_aux M Φ _ _ h₂])]
    rw [interpQ_add, interpQ_comp, interpQ_comp]
    exact M.comp_add _ _ _ _ _ _)
lemma L_comp_smul (r) (g f : QM R G) (h h') :
    compQ (smulQ r g) (smulQ r f) h' = smulQ r (compQ g f h) := QM_ext (fun M Φ => by
    rw [interpQ_comp' M Φ _ _ h' (interpQ_smul M Φ r g) (interpQ_smul M Φ r f)
      (by rw [M.src.map_smul, M.tgt.map_smul, interpQ_comp_aux M Φ _ _ h])]
    rw [interpQ_smul, interpQ_comp]
    exact M.comp_smul _ _ _ _)

noncomputable def FF (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) : SemimodGpd.{0} R where
  Ob := freeSemimodule R G.Obj
  Mor := morMod R G
  src := ⟨fun m => (stQ m).1, rfl, fun (a b : QM R G) => congrArg Prod.fst (stQ_add a b),
    fun r (a : QM R G) => congrArg Prod.fst (stQ_smul r a)⟩
  tgt := ⟨fun m => (stQ m).2, rfl, fun (a b : QM R G) => congrArg Prod.snd (stQ_add a b),
    fun r (a : QM R G) => congrArg Prod.snd (stQ_smul r a)⟩
  idMor := ⟨idQ, QM_ext (fun M Φ => by
      show M.idMor.toFun (ev M Φ (measZero R G.Obj)) = M.Mor.zero
      rw [(ev_lin M Φ).zero, M.idMor.map_zero]),
    fun (a b : FinSuppMeas R G.Obj) => QM_ext (fun M Φ => by
      show M.idMor.toFun (ev M Φ (measAdd a b)) = interpQ M Φ (addQ (idQ a) (idQ b))
      rw [interpQ_add]
      exact (congrArg M.idMor.toFun ((ev_lin M Φ).add a b)).trans (M.idMor.map_add _ _)),
    fun r (a : FinSuppMeas R G.Obj) => QM_ext (fun M Φ => by
      show M.idMor.toFun (ev M Φ (measSmul r a)) = interpQ M Φ (smulQ r (idQ a))
      rw [interpQ_smul]
      exact (congrArg M.idMor.toFun ((ev_lin M Φ).smul r a)).trans (M.idMor.map_smul _ _))⟩
  inv := ⟨invQ, QM_ext (fun M Φ => by
      show interpQ M Φ (invQ zeroQ) = _
      rw [interpQ_inv, interpQ_zero, M.inv.map_zero]),
    fun (a b : QM R G) => QM_ext (fun M Φ => by
      show interpQ M Φ (invQ (addQ a b)) = interpQ M Φ (addQ (invQ a) (invQ b))
      rw [interpQ_add, interpQ_inv, interpQ_inv, interpQ_inv, interpQ_add, M.inv.map_add]),
    fun r (a : QM R G) => QM_ext (fun M Φ => by
      show interpQ M Φ (invQ (smulQ r a)) = interpQ M Φ (smulQ r (invQ a))
      rw [interpQ_smul, interpQ_inv, interpQ_inv, interpQ_smul, M.inv.map_smul])⟩
  comp g f h := compQ g f h
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv a := L_src_inv a
  tgt_inv a := L_tgt_inv a
  src_comp g f h := L_src_comp g f h
  tgt_comp g f h := L_tgt_comp g f h
  comp_id_left f := L_comp_id_left f _
  comp_id_right f := L_comp_id_right f _
  comp_assoc h g f h₁ h₂ := L_comp_assoc h g f h₁ h₂ _ _
  comp_inv_left f := L_comp_inv_left f _
  comp_inv_right f := L_comp_inv_right f _
  comp_zero := L_comp_zero _
  comp_add g₁ f₁ g₂ f₂ h₁ h₂ := L_comp_add g₁ f₁ g₂ f₂ h₁ h₂ _
  comp_smul r g f h := L_comp_smul r g f h _

end p3b
end OMA.Q312148

namespace OMA.Q312148
open OMA.S_mo_312148

section p3c
variable {R : CommSemiring.{0}}

noncomputable def etaG (G : SmallGroupoid.{0}) : GpdFunctor G (forgetSemimodGpd (FF R G)) where
  onObj x := dirac x
  onMor f := genQ f
  map_src _ := rfl
  map_tgt _ := rfl
  map_id x := QM_ext (fun M Φ => by
    show Φ.onMor (G.idMor x) = M.idMor.toFun (ev M Φ (dirac x))
    exact (Φ.map_id x).trans (congrArg M.idMor.toFun (measEval_dirac M.Ob Φ.onObj x).symm))
  map_inv f := QM_ext (fun M Φ => by
    show Φ.onMor (G.inv f) = interpQ M Φ (invQ (genQ f))
    rw [Φ.map_inv, interpQ_inv]; rfl)
  map_comp g f h := QM_ext (fun M Φ => by
    show Φ.onMor (G.comp g f h) = interpQ M Φ (compQ (genQ g) (genQ f) (congrArg dirac h))
    rw [Φ.map_comp]
    exact (interpQ_comp M Φ (genQ g) (genQ f) (congrArg dirac h)).symm)

variable {G : SmallGroupoid.{0}}

noncomputable def liftG (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)) :
    SemimodGpdHom (FF R G) M where
  onObj := ⟨ev M Φ, (ev_lin M Φ).zero, (ev_lin M Φ).add, (ev_lin M Φ).smul⟩
  onMor := ⟨interpQ M Φ, interpQ_zero M Φ, fun a b => interpQ_add M Φ a b, fun r a => interpQ_smul M Φ r a⟩
  map_src f := interpQ_src M Φ f
  map_tgt f := interpQ_tgt M Φ f
  map_id x := interpQ_id M Φ x
  map_inv f := interpQ_inv M Φ f
  map_comp g f h := interpQ_comp M Φ g f h

lemma liftG_obj (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)) (x : G.Obj) :
    (liftG M Φ).onObj.toFun (dirac x) = Φ.onObj x := measEval_dirac _ _ _

lemma liftG_mor (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)) (f : G.Mor) :
    (liftG M Φ).onMor.toFun (genQ f) = Φ.onMor f := rfl

lemma SGHom_ext {M N : SemimodGpd.{0} R} {Ψ Ψ' : SemimodGpdHom M N}
    (h1 : Ψ.onObj.toFun = Ψ'.onObj.toFun) (h2 : Ψ.onMor.toFun = Ψ'.onMor.toFun) : Ψ = Ψ' := by
  obtain ⟨⟨a, _, _, _⟩, ⟨b, _, _, _⟩, _, _, _, _, _⟩ := Ψ
  obtain ⟨⟨a', _, _, _⟩, ⟨b', _, _, _⟩, _, _, _, _, _⟩ := Ψ'
  simp only at h1 h2
  subst h1 h2
  rfl

lemma compQ_mk (a b : WT R G) (w : (st a.1).1 = (st b.1).2) :
    (Quotient.mk _ (⟨Tm.comp a.1 b.1, (⟨a.2, b.2, w⟩ : WF (Tm.comp a.1 b.1))⟩ : WT R G) : QM R G) =
      compQ (Quotient.mk _ a) (Quotient.mk _ b) w := QM_ext (fun M Φ => by
  exact (interpQ_comp M Φ (Quotient.mk _ a) (Quotient.mk _ b) w).symm)

lemma uniqG (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)) (Ψ : SemimodGpdHom (FF R G) M)
    (h1 : ∀ x, Ψ.onObj.toFun (dirac x) = Φ.onObj x) (h2 : ∀ f, Ψ.onMor.toFun (genQ f) = Φ.onMor f) :
    Ψ = liftG M Φ := by
  have hO : Ψ.onObj.toFun = ev M Φ :=
    ext_lin M.Ob _ _ ⟨Ψ.onObj.map_zero, Ψ.onObj.map_add, Ψ.onObj.map_smul⟩ (ev_lin M Φ)
      (fun x => (h1 x).trans (measEval_dirac _ _ _).symm)
  refine SGHom_ext hO ?_
  funext m
  induction m using Quotient.inductionOn with
  | h a =>
    obtain ⟨t, w⟩ := a
    show Ψ.onMor.toFun (Quotient.mk _ ⟨t, w⟩) = (interp M Φ t w).1
    induction t with
    | gen f => exact h2 f
    | zero => exact Ψ.onMor.map_zero
    | add a b iha ihb =>
      exact (Ψ.onMor.map_add (Quotient.mk _ ⟨a, w.1⟩) (Quotient.mk _ ⟨b, w.2⟩)).trans
        (congrArg₂ M.Mor.add (iha w.1) (ihb w.2))
    | smul r a ih =>
      exact (Ψ.onMor.map_smul r (Quotient.mk _ ⟨a, w⟩)).trans (congrArg (M.Mor.smul r) (ih w))
    | idm x =>
      exact (Ψ.map_id x).trans (congrArg M.idMor.toFun (congrFun hO x))
    | inv a ih =>
      exact (Ψ.map_inv (Quotient.mk _ ⟨a, w⟩)).trans (congrArg M.inv.toFun (ih w))
    | comp a b iha ihb =>
      have e := compQ_mk ⟨a, w.1⟩ ⟨b, w.2.1⟩ w.2.2
      refine (congrArg Ψ.onMor.toFun e).trans ?_
      refine (Ψ.map_comp (Quotient.mk _ ⟨a, w.1⟩) (Quotient.mk _ ⟨b, w.2.1⟩) w.2.2).trans ?_
      exact comp_congr M (iha w.1) (ihb w.2.1) _ _

theorem part3 (R : CommSemiring.{0}) :
      ∃ (F : SmallGroupoid.{0} → SemimodGpd.{0} R)
        (etaG : ∀ G, GpdFunctor G (forgetSemimodGpd (F G))),
        (∀ G, (F G).Ob.Carrier = FinSuppMeas R G.Obj) ∧
        (∀ (G : SmallGroupoid.{0}) (M : SemimodGpd.{0} R)
            (Φ : GpdFunctor G (forgetSemimodGpd M)),
          ∃! Ψ : SemimodGpdHom (F G) M,
            (∀ x, Ψ.onObj.toFun ((etaG G).onObj x) = Φ.onObj x) ∧
            (∀ f, Ψ.onMor.toFun ((etaG G).onMor f) = Φ.onMor f)) :=
  ⟨FF R, etaG, fun _ => rfl, fun _ M Φ =>
    ⟨liftG M Φ, ⟨liftG_obj M Φ, liftG_mor M Φ⟩, fun Ψ h => uniqG M Φ Ψ h.1 h.2⟩⟩

end p3c
end OMA.Q312148

namespace OMA.Q312148
open OMA.S_mo_312148

abbrev GpdCat : SmallCat.{1, 0} :=
          { Obj := SmallGroupoid.{0}
            Hom := GpdFunctor.{0}
            id := fun G => ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
            comp := fun Ψ Φ =>
              ⟨fun x => Ψ.onObj (Φ.onObj x),
               fun f => Ψ.onMor (Φ.onMor f),
               fun f => by rw [Ψ.map_src, Φ.map_src],
               fun f => by rw [Ψ.map_tgt, Φ.map_tgt],
               fun x => by rw [Φ.map_id, Ψ.map_id],
               fun f => by rw [Φ.map_inv, Ψ.map_inv],
               fun g f h => by rw [Φ.map_comp, Ψ.map_comp]⟩
            comp_id_left := fun _ => rfl
            comp_id_right := fun _ => rfl
            comp_assoc := fun _ _ _ => rfl }

section p4a
variable {R : CommSemiring.{0}}

def toGF {M N : SemimodGpd.{0} R} (Ψ : SemimodGpdHom M N) :
    GpdFunctor (forgetSemimodGpd M) (forgetSemimodGpd N) :=
  ⟨Ψ.onObj.toFun, Ψ.onMor.toFun, Ψ.map_src, Ψ.map_tgt, Ψ.map_id, Ψ.map_inv, Ψ.map_comp⟩

def compSG {M N P : SemimodGpd.{0} R} (Ψ : SemimodGpdHom N P) (Φ : SemimodGpdHom M N) :
    SemimodGpdHom M P where
  onObj := ⟨fun x => Ψ.onObj.toFun (Φ.onObj.toFun x), by rw [Φ.onObj.map_zero, Ψ.onObj.map_zero],
    fun x y => by rw [Φ.onObj.map_add, Ψ.onObj.map_add],
    fun r x => by rw [Φ.onObj.map_smul, Ψ.onObj.map_smul]⟩
  onMor := ⟨fun x => Ψ.onMor.toFun (Φ.onMor.toFun x), by rw [Φ.onMor.map_zero, Ψ.onMor.map_zero],
    fun x y => by rw [Φ.onMor.map_add, Ψ.onMor.map_add],
    fun r x => by rw [Φ.onMor.map_smul, Ψ.onMor.map_smul]⟩
  map_src f := by simp only; rw [Ψ.map_src, Φ.map_src]
  map_tgt f := by simp only; rw [Ψ.map_tgt, Φ.map_tgt]
  map_id x := by simp only; rw [Φ.map_id, Ψ.map_id]
  map_inv f := by simp only; rw [Φ.map_inv, Ψ.map_inv]
  map_comp g f h := (congrArg Ψ.onMor.toFun (Φ.map_comp g f h)).trans (Ψ.map_comp _ _ _)

def idSG (M : SemimodGpd.{0} R) : SemimodGpdHom M M where
  onObj := ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  onMor := ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  map_src _ := rfl
  map_tgt _ := rfl
  map_id _ := rfl
  map_inv _ := rfl
  map_comp _ _ _ := rfl

lemma gf_ext {G H : SmallGroupoid.{0}} {Φ Ψ : GpdFunctor G H}
    (h1 : ∀ x, Φ.onObj x = Ψ.onObj x) (h2 : ∀ f, Φ.onMor f = Ψ.onMor f) : Φ = Ψ := by
  obtain ⟨a, b, _, _, _, _, _⟩ := Φ
  obtain ⟨a', b', _, _, _, _, _⟩ := Ψ
  have e1 : a = a' := funext h1
  have e2 : b = b' := funext h2
  subst e1 e2
  rfl

lemma sg_eq {G : SmallGroupoid.{0}} {M : SemimodGpd.{0} R} (Ψ1 Ψ2 : SemimodGpdHom (FF R G) M)
    (h1 : ∀ x, Ψ1.onObj.toFun (dirac x) = Ψ2.onObj.toFun (dirac x))
    (h2 : ∀ f, Ψ1.onMor.toFun (genQ f) = Ψ2.onMor.toFun (genQ f)) : Ψ1 = Ψ2 :=
  (uniqG M (GpdCat.comp (toGF Ψ2) (etaG G)) Ψ1 h1 h2).trans
    (uniqG M (GpdCat.comp (toGF Ψ2) (etaG G)) Ψ2 (fun _ => rfl) (fun _ => rfl)).symm

variable (R)
noncomputable def Tl {G H : SmallGroupoid.{0}} (Φ : GpdFunctor G H) : SemimodGpdHom (FF R G) (FF R H) :=
  liftG (FF R H) (GpdCat.comp (etaG H) Φ)

noncomputable def muS (G : SmallGroupoid.{0}) :
    SemimodGpdHom (FF R (forgetSemimodGpd (FF R G))) (FF R G) :=
  liftG (FF R G) (GpdCat.id (forgetSemimodGpd (FF R G)))
variable {R}

lemma Tl_obj {G H : SmallGroupoid.{0}} (Φ : GpdFunctor G H) (x : G.Obj) :
    (Tl R Φ).onObj.toFun (dirac x) = dirac (Φ.onObj x) := liftG_obj _ _ x
lemma Tl_mor {G H : SmallGroupoid.{0}} (Φ : GpdFunctor G H) (f : G.Mor) :
    (Tl R Φ).onMor.toFun (genQ f) = genQ (Φ.onMor f) := rfl
lemma muS_obj (G : SmallGroupoid.{0}) (x : (forgetSemimodGpd (FF R G)).Obj) :
    (muS R G).onObj.toFun (dirac x) = x := liftG_obj (FF R G) (GpdCat.id (forgetSemimodGpd (FF R G))) x
lemma muS_mor (G : SmallGroupoid.{0}) (f : QM R G) :
    (muS R G).onMor.toFun (genQ f) = f := rfl

noncomputable abbrev gpdFunctor (R : CommSemiring.{0}) : CatFunctor GpdCat GpdCat where
  onObj G := forgetSemimodGpd (FF R G)
  onHom Φ := toGF (Tl R Φ)
  map_id G := congrArg toGF (sg_eq (Tl R (GpdCat.id G)) (idSG _) (fun x => Tl_obj _ x) (fun _ => rfl))
  map_comp g f := congrArg toGF (sg_eq (Tl R (GpdCat.comp g f)) (compSG (Tl R g) (Tl R f))
    (fun x => by
      show _ = (Tl R g).onObj.toFun ((Tl R f).onObj.toFun (dirac x))
      rw [Tl_obj, Tl_obj, Tl_obj])
    (fun _ => rfl))

noncomputable abbrev gpdMonad (R : CommSemiring.{0}) : CatMonad GpdCat where
  T := gpdFunctor R
  eta G := etaG G
  mu G := toGF (muS R G)
  eta_nat f := gf_ext (fun x => Tl_obj f x) (fun _ => rfl)
  mu_nat f := congrArg toGF (sg_eq (compSG (Tl R f) (muS R _)) (compSG (muS R _) (Tl R (toGF (Tl R f))))
    (fun x => by
      show (Tl R f).onObj.toFun ((muS R _).onObj.toFun (dirac x)) =
        (muS R _).onObj.toFun ((Tl R (toGF (Tl R f))).onObj.toFun (dirac x))
      erw [Tl_obj, muS_obj, muS_obj]; rfl)
    (fun _ => rfl))
  mu_eta_left G := gf_ext (fun x => muS_obj G x) (fun _ => rfl)
  mu_eta_right G := congrArg toGF (sg_eq (compSG (muS R G) (Tl R (etaG G))) (idSG _)
    (fun x => by
      show (muS R G).onObj.toFun ((Tl R (etaG G)).onObj.toFun (dirac x)) = dirac x
      erw [Tl_obj, muS_obj]; rfl)
    (fun _ => rfl))
  mu_assoc G := congrArg toGF (sg_eq (compSG (muS R G) (muS R _)) (compSG (muS R G) (Tl R (toGF (muS R G))))
    (fun x => by
      show (muS R G).onObj.toFun ((muS R _).onObj.toFun (dirac x)) =
        (muS R G).onObj.toFun ((Tl R (toGF (muS R G))).onObj.toFun (dirac x))
      erw [Tl_obj, muS_obj, muS_obj]; rfl)
    (fun _ => rfl))

end p4a
end OMA.Q312148

namespace OMA.Q312148
open OMA.S_mo_312148

section p4b
variable {R : CommSemiring.{0}}

section gen
variable (P : CommSemimodule.{0} R) (X : Type) (gen : X → P.Carrier) (a : P.Carrier → X)
  (hu : ∀ x, a (gen x) = x)
  (ha : ∀ p q, a (P.add p q) = a (P.add (gen (a p)) (gen (a q))))
  (hs : ∀ r p, a (P.smul r p) = a (P.smul r (gen (a p))))

def mkMod : CommSemimodule.{0} R where
  Carrier := X
  zero := a P.zero
  add x y := a (P.add (gen x) (gen y))
  smul r x := a (P.smul r (gen x))
  add_assoc x y z := by
    have h1 := ha (P.add (gen x) (gen y)) (gen z)
    have h2 := ha (gen x) (P.add (gen y) (gen z))
    rw [hu] at h1 h2
    rw [← h1, ← h2]
    exact congrArg a (P.add_assoc _ _ _)
  add_comm x y := congrArg a (P.add_comm _ _)
  zero_add x := by
    have h := ha P.zero (gen x)
    rw [hu] at h
    rw [← h]
    exact (congrArg a (P.zero_add _)).trans (hu x)
  smul_add r x y := by
    have h1 := hs r (P.add (gen x) (gen y))
    have h2 := ha (P.smul r (gen x)) (P.smul r (gen y))
    rw [← h1, ← h2]
    exact congrArg a (P.smul_add _ _ _)
  add_smul r s x := by
    have h := ha (P.smul r (gen x)) (P.smul s (gen x))
    rw [← h]
    exact congrArg a (P.add_smul _ _ _)
  mul_smul r s x := by
    have h := hs r (P.smul s (gen x))
    rw [← h]
    exact congrArg a (P.mul_smul _ _ _)
  one_smul x := (congrArg a (P.one_smul _)).trans (hu x)
  zero_smul x := congrArg a (P.zero_smul _)
  smul_zero r := by
    have h := hs r P.zero
    rw [← h]
    exact congrArg a (P.smul_zero _)

end gen

lemma mkMod_self (P : CommSemimodule.{0} R) (N : CommSemimodule.{0} R) (gen : N.Carrier → P.Carrier) (a : P.Carrier → N.Carrier)
    (hu : ∀ x, a (gen x) = x)
    (ha : ∀ p q, a (P.add p q) = a (P.add (gen (a p)) (gen (a q))))
    (hs : ∀ r p, a (P.smul r p) = a (P.smul r (gen (a p))))
    (hz : a P.zero = N.zero) (hA : ∀ p q, a (P.add p q) = N.add (a p) (a q))
    (hS : ∀ r p, a (P.smul r p) = N.smul r (a p)) :
    mkMod P N.Carrier gen a hu ha hs = N := by
  cases N with
  | mk C z ad sm _ _ _ _ _ _ _ _ _ =>
  have e1 : (fun x y => a (P.add (gen x) (gen y))) = ad := by
    funext x y; rw [hA, hu, hu]
  have e2 : (fun r x => a (P.smul r (gen x))) = sm := by
    funext r x; rw [hS, hu]
  simp only at hz
  simp only [mkMod, CommSemimodule.mk.injEq, heq_eq_eq, true_and]
  exact ⟨hz, e1, e2⟩


variable {G : SmallGroupoid.{0}}

section alg
variable (A : EMAlgebra (gpdMonad R))

lemma au_obj (x : A.carrier.Obj) : A.alg.onObj (dirac x) = x :=
  congrFun (congrArg GpdFunctor.onObj A.alg_unit) x
lemma au_mor (f : A.carrier.Mor) : A.alg.onMor (genQ f) = f :=
  congrFun (congrArg GpdFunctor.onMor A.alg_unit) f
lemma am_obj (ρ) : A.alg.onObj ((muS R A.carrier).onObj.toFun ρ) =
    A.alg.onObj ((Tl R A.alg).onObj.toFun ρ) :=
  congrFun (congrArg GpdFunctor.onObj A.alg_mul) ρ
lemma am_mor (ρ) : A.alg.onMor ((muS R A.carrier).onMor.toFun ρ) =
    A.alg.onMor ((Tl R A.alg).onMor.toFun ρ) :=
  congrFun (congrArg GpdFunctor.onMor A.alg_mul) ρ

lemma ha_obj (p q : FinSuppMeas R A.carrier.Obj) : A.alg.onObj (measAdd p q) =
    A.alg.onObj (measAdd (dirac (A.alg.onObj p)) (dirac (A.alg.onObj q))) := by
  have h := am_obj A (measAdd (dirac p) (dirac q))
  have e1 := (muS R A.carrier).onObj.map_add (dirac p) (dirac q)
  have e2 := (Tl R A.alg).onObj.map_add (dirac p) (dirac q)
  erw [e1, e2, muS_obj, muS_obj, Tl_obj, Tl_obj] at h
  exact h
lemma hs_obj (r) (p : FinSuppMeas R A.carrier.Obj) : A.alg.onObj (measSmul r p) =
    A.alg.onObj (measSmul r (dirac (A.alg.onObj p))) := by
  have h := am_obj A (measSmul r (dirac p))
  have e1 := (muS R A.carrier).onObj.map_smul r (dirac p)
  have e2 := (Tl R A.alg).onObj.map_smul r (dirac p)
  erw [e1, e2, muS_obj, Tl_obj] at h
  exact h
lemma ha_mor (p q : QM R A.carrier) : A.alg.onMor (addQ p q) =
    A.alg.onMor (addQ (genQ (A.alg.onMor p)) (genQ (A.alg.onMor q))) := by
  have h := am_mor A (addQ (genQ p) (genQ q))
  have e1 := (muS R A.carrier).onMor.map_add (genQ p) (genQ q)
  have e2 := (Tl R A.alg).onMor.map_add (genQ p) (genQ q)
  erw [e1, e2] at h
  exact h
lemma hs_mor (r) (p : QM R A.carrier) : A.alg.onMor (smulQ r p) =
    A.alg.onMor (smulQ r (genQ (A.alg.onMor p))) := by
  have h := am_mor A (smulQ r (genQ p))
  have e1 := (muS R A.carrier).onMor.map_smul r (genQ p)
  have e2 := (Tl R A.alg).onMor.map_smul r (genQ p)
  erw [e1, e2] at h
  exact h

noncomputable def obMod : CommSemimodule.{0} R :=
  mkMod (freeSemimodule R A.carrier.Obj) A.carrier.Obj dirac A.alg.onObj (au_obj A) (ha_obj A) (hs_obj A)
noncomputable def morMod' : CommSemimodule.{0} R :=
  mkMod (morMod R A.carrier) A.carrier.Mor genQ A.alg.onMor (au_mor A) (ha_mor A) (hs_mor A)

end alg
end p4b
end OMA.Q312148

namespace OMA.Q312148
open OMA.S_mo_312148

section p4c
variable {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R))

lemma eG_id (x : A.carrier.Obj) : (genQ (A.carrier.idMor x) : QM R A.carrier) = idQ (dirac x) :=
  (etaG A.carrier).map_id x
lemma eG_inv (f : A.carrier.Mor) : (genQ (A.carrier.inv f) : QM R A.carrier) = invQ (genQ f) :=
  (etaG A.carrier).map_inv f
lemma eG_comp (g f : A.carrier.Mor) (h : A.carrier.src g = A.carrier.tgt f) :
    (genQ (A.carrier.comp g f h) : QM R A.carrier) = compQ (genQ g) (genQ f) (congrArg dirac h) :=
  (etaG A.carrier).map_comp g f h
lemma al_id (μ : FinSuppMeas R A.carrier.Obj) : A.alg.onMor (idQ μ) = A.carrier.idMor (A.alg.onObj μ) :=
  A.alg.map_id μ
lemma al_inv (m : QM R A.carrier) : A.alg.onMor (invQ m) = A.carrier.inv (A.alg.onMor m) :=
  A.alg.map_inv m
lemma al_src (m : QM R A.carrier) : A.carrier.src (A.alg.onMor m) = A.alg.onObj (stQ m).1 :=
  A.alg.map_src m
lemma al_tgt (m : QM R A.carrier) : A.carrier.tgt (A.alg.onMor m) = A.alg.onObj (stQ m).2 :=
  A.alg.map_tgt m
lemma al_comp (g f : QM R A.carrier) (h : (stQ g).1 = (stQ f).2) (p) :
    A.alg.onMor (compQ g f h) = A.carrier.comp (A.alg.onMor g) (A.alg.onMor f) p :=
  A.alg.map_comp g f h

lemma FF_id_zero : (idQ (measZero R A.carrier.Obj) : QM R A.carrier) = zeroQ := (FF R A.carrier).idMor.map_zero
lemma FF_id_add (a b : FinSuppMeas R A.carrier.Obj) :
    (idQ (measAdd a b) : QM R A.carrier) = addQ (idQ a) (idQ b) := (FF R A.carrier).idMor.map_add a b
lemma FF_id_smul (r) (a : FinSuppMeas R A.carrier.Obj) :
    (idQ (measSmul r a) : QM R A.carrier) = smulQ r (idQ a) := (FF R A.carrier).idMor.map_smul r a
lemma FF_inv_zero : (invQ zeroQ : QM R A.carrier) = zeroQ := (FF R A.carrier).inv.map_zero
lemma FF_inv_add (a b : QM R A.carrier) : invQ (addQ a b) = addQ (invQ a) (invQ b) :=
  (FF R A.carrier).inv.map_add a b
lemma FF_inv_smul (r) (a : QM R A.carrier) : invQ (smulQ r a) = smulQ r (invQ a) :=
  (FF R A.carrier).inv.map_smul r a

lemma emc_add (g₁ f₁ g₂ f₂ : A.carrier.Mor) (h₁ : A.carrier.src g₁ = A.carrier.tgt f₁)
    (h₂ : A.carrier.src g₂ = A.carrier.tgt f₂) (p) :
    A.carrier.comp (A.alg.onMor (addQ (genQ g₁) (genQ g₂))) (A.alg.onMor (addQ (genQ f₁) (genQ f₂))) p =
    A.alg.onMor (addQ (genQ (A.carrier.comp g₁ f₁ h₁)) (genQ (A.carrier.comp g₂ f₂ h₂))) := by
    have h' : (stQ (addQ (genQ g₁) (genQ g₂) : QM R A.carrier)).1 = (stQ (addQ (genQ f₁) (genQ f₂))).2 := by
      show measAdd (dirac (A.carrier.src g₁)) (dirac (A.carrier.src g₂)) =
        measAdd (dirac (A.carrier.tgt f₁)) (dirac (A.carrier.tgt f₂))
      rw [h₁, h₂]
    refine (al_comp A _ _ h' _).symm.trans ?_
    rw [eG_comp, eG_comp, L_comp_add (genQ g₁) (genQ f₁) (genQ g₂) (genQ f₂) (congrArg dirac h₁) (congrArg dirac h₂) h']

lemma emc_smul (r) (g f : A.carrier.Mor) (h : A.carrier.src g = A.carrier.tgt f) (p) :
    A.carrier.comp (A.alg.onMor (smulQ r (genQ g))) (A.alg.onMor (smulQ r (genQ f))) p =
    A.alg.onMor (smulQ r (genQ (A.carrier.comp g f h))) := by
    have h' : (stQ (smulQ r (genQ g)) : FinSuppMeas R A.carrier.Obj × _).1 = (stQ (smulQ r (genQ f))).2 := by
      show measSmul r (dirac (A.carrier.src g)) = measSmul r (dirac (A.carrier.tgt f))
      rw [h]
    refine (al_comp A _ _ h' _).symm.trans ?_
    rw [eG_comp, L_comp_smul r (genQ g) (genQ f) (congrArg dirac h) h']

noncomputable def emToSG : SemimodGpd.{0} R where
  Ob := obMod A
  Mor := morMod' A
  src := ⟨A.carrier.src, al_src A zeroQ, fun f g => al_src A (addQ (genQ f) (genQ g)),
    fun r f => al_src A (smulQ r (genQ f))⟩
  tgt := ⟨A.carrier.tgt, al_tgt A zeroQ, fun f g => al_tgt A (addQ (genQ f) (genQ g)),
    fun r f => al_tgt A (smulQ r (genQ f))⟩
  idMor := ⟨A.carrier.idMor, (al_id A _).symm.trans (congrArg A.alg.onMor (FF_id_zero A)),
    fun (x y : A.carrier.Obj) => by
      show A.carrier.idMor (A.alg.onObj (measAdd (dirac x) (dirac y))) =
        A.alg.onMor (addQ (genQ (A.carrier.idMor x)) (genQ (A.carrier.idMor y)))
      rw [← al_id, FF_id_add, eG_id, eG_id],
    fun r (x : A.carrier.Obj) => by
      show A.carrier.idMor (A.alg.onObj (measSmul r (dirac x))) =
        A.alg.onMor (smulQ r (genQ (A.carrier.idMor x)))
      rw [← al_id, FF_id_smul, eG_id]⟩
  inv := ⟨A.carrier.inv, by
      show A.carrier.inv (A.alg.onMor zeroQ) = A.alg.onMor zeroQ
      rw [← al_inv, FF_inv_zero],
    fun (f g : A.carrier.Mor) => by
      show A.carrier.inv (A.alg.onMor (addQ (genQ f) (genQ g))) =
        A.alg.onMor (addQ (genQ (A.carrier.inv f)) (genQ (A.carrier.inv g)))
      rw [← al_inv, FF_inv_add, eG_inv, eG_inv],
    fun r (f : A.carrier.Mor) => by
      show A.carrier.inv (A.alg.onMor (smulQ r (genQ f))) =
        A.alg.onMor (smulQ r (genQ (A.carrier.inv f)))
      rw [← al_inv, FF_inv_smul, eG_inv]⟩
  comp := A.carrier.comp
  src_id := A.carrier.src_id
  tgt_id := A.carrier.tgt_id
  src_inv := A.carrier.src_inv
  tgt_inv := A.carrier.tgt_inv
  src_comp := A.carrier.src_comp
  tgt_comp := A.carrier.tgt_comp
  comp_id_left := A.carrier.comp_id_left
  comp_id_right := A.carrier.comp_id_right
  comp_assoc := A.carrier.comp_assoc
  comp_inv_left := A.carrier.comp_inv_left
  comp_inv_right := A.carrier.comp_inv_right
  comp_zero := (al_comp A zeroQ zeroQ rfl _).symm.trans (congrArg A.alg.onMor (L_comp_zero rfl))
  comp_add g₁ f₁ g₂ f₂ h₁ h₂ := emc_add A g₁ f₁ g₂ f₂ h₁ h₂ _
  comp_smul r g f h := emc_smul A r g f h _

end p4c
end OMA.Q312148

namespace OMA.Q312148
open OMA.S_mo_312148

section p4d
variable {R : CommSemiring.{0}}

noncomputable def sgToEM (M : SemimodGpd.{0} R) : EMAlgebra (gpdMonad R) where
  carrier := forgetSemimodGpd M
  alg := toGF (liftG M (GpdCat.id _))
  alg_unit := gf_ext (fun x => liftG_obj M (GpdCat.id (forgetSemimodGpd M)) x) (fun _ => rfl)
  alg_mul := congrArg toGF (sg_eq (compSG (liftG M (GpdCat.id _)) (muS R _))
    (compSG (liftG M (GpdCat.id _)) (Tl R (toGF (liftG M (GpdCat.id (forgetSemimodGpd M))))))
    (fun x => by
      show (liftG M (GpdCat.id _)).onObj.toFun ((muS R _).onObj.toFun (dirac x)) =
        (liftG M (GpdCat.id _)).onObj.toFun ((Tl R (toGF (liftG M (GpdCat.id (forgetSemimodGpd M))))).onObj.toFun (dirac x))
      erw [muS_obj, Tl_obj, liftG_obj]; rfl)
    (fun _ => rfl))

lemma SG_ext {M N : SemimodGpd.{0} R} (hOb : M.Ob = N.Ob) (hMor : M.Mor = N.Mor)
    (hs : HEq M.src.toFun N.src.toFun) (ht : HEq M.tgt.toFun N.tgt.toFun)
    (hi : HEq M.idMor.toFun N.idMor.toFun) (hv : HEq M.inv.toFun N.inv.toFun)
    (hc : HEq M.comp N.comp) : M = N := by
  obtain ⟨Ob, Mor, ⟨s, _, _, _⟩, ⟨t, _, _, _⟩, ⟨i, _, _, _⟩, ⟨v, _, _, _⟩, c, _⟩ := M
  obtain ⟨Ob', Mor', ⟨s', _, _, _⟩, ⟨t', _, _, _⟩, ⟨i', _, _, _⟩, ⟨v', _, _, _⟩, c', _⟩ := N
  simp only at hOb hMor hs ht hi hv hc
  subst hOb hMor
  cases hs; cases ht; cases hi; cases hv; cases hc
  rfl

lemma emToSG_sgToEM (M : SemimodGpd.{0} R) : emToSG (sgToEM M) = M := by
  refine SG_ext ?_ ?_ HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  · exact mkMod_self (freeSemimodule R M.Ob.Carrier) M.Ob dirac (sgToEM M).alg.onObj (au_obj (sgToEM M)) (ha_obj (sgToEM M)) (hs_obj (sgToEM M)) rfl (fun p q => (measEval_lin M.Ob _).add p q)
      (fun r p => (measEval_lin M.Ob _).smul r p)
  · exact mkMod_self (morMod R (forgetSemimodGpd M)) M.Mor (genQ (R := R) (G := forgetSemimodGpd M)) (sgToEM M).alg.onMor (au_mor (sgToEM M)) (ha_mor (sgToEM M)) (hs_mor (sgToEM M)) rfl (fun p q => interpQ_add M _ p q)
      (fun r p => interpQ_smul M _ r p)

noncomputable def algHom (A : EMAlgebra (gpdMonad R)) : SemimodGpdHom (FF R A.carrier) (emToSG A) where
  onObj := ⟨A.alg.onObj, rfl, ha_obj A, hs_obj A⟩
  onMor := ⟨A.alg.onMor, rfl, ha_mor A, hs_mor A⟩
  map_src := A.alg.map_src
  map_tgt := A.alg.map_tgt
  map_id := A.alg.map_id
  map_inv := A.alg.map_inv
  map_comp := A.alg.map_comp

lemma sgToEM_emToSG (A : EMAlgebra (gpdMonad R)) : sgToEM (emToSG A) = A := by
  have e := sg_eq (algHom A) (liftG (emToSG A) (GpdCat.id _))
    (fun x => (au_obj A x).trans (liftG_obj (emToSG A) (GpdCat.id _) x).symm)
    (fun f => au_mor A f)
  refine emAlg_eq A (sgToEM (emToSG A)) rfl ?_
  change (sgToEM (emToSG A)).alg = A.alg
  refine gf_ext (fun x => ?_) (fun f => ?_)
  · exact (congrFun (congrArg (fun Ψ => Ψ.onObj.toFun) e) x).symm
  · exact (congrFun (congrArg (fun Ψ => Ψ.onMor.toFun) e) f).symm

def homTo' (A B : EMAlgebra (gpdMonad R)) (h : EMHom A B) : SemimodGpdHom (emToSG A) (emToSG B) where
  onObj := ⟨h.hom.onObj, by
      have := congrFun (congrArg GpdFunctor.onObj h.comm) (measZero R _)
      exact this.trans (congrArg B.alg.onObj (Tl R h.hom).onObj.map_zero),
    fun (x y : A.carrier.Obj) => by
      have := congrFun (congrArg GpdFunctor.onObj h.comm) (measAdd (dirac x) (dirac y))
      refine this.trans (congrArg B.alg.onObj ?_)
      exact ((Tl R h.hom).onObj.map_add (dirac x) (dirac y)).trans
        (congrArg₂ measAdd (Tl_obj h.hom x) (Tl_obj h.hom y)),
    fun r (x : A.carrier.Obj) => by
      have := congrFun (congrArg GpdFunctor.onObj h.comm) (measSmul r (dirac x))
      refine this.trans (congrArg B.alg.onObj ?_)
      exact ((Tl R h.hom).onObj.map_smul r (dirac x)).trans (congrArg (measSmul r) (Tl_obj h.hom x))⟩
  onMor := ⟨h.hom.onMor, by
      have := congrFun (congrArg GpdFunctor.onMor h.comm) zeroQ
      exact this.trans (congrArg B.alg.onMor (Tl R h.hom).onMor.map_zero),
    fun (x y : A.carrier.Mor) => by
      have := congrFun (congrArg GpdFunctor.onMor h.comm) (addQ (genQ x) (genQ y))
      exact this.trans (congrArg B.alg.onMor ((Tl R h.hom).onMor.map_add (genQ x) (genQ y))),
    fun r (x : A.carrier.Mor) => by
      have := congrFun (congrArg GpdFunctor.onMor h.comm) (smulQ r (genQ x))
      exact this.trans (congrArg B.alg.onMor ((Tl R h.hom).onMor.map_smul r (genQ x)))⟩
  map_src := h.hom.map_src
  map_tgt := h.hom.map_tgt
  map_id := h.hom.map_id
  map_inv := h.hom.map_inv
  map_comp := h.hom.map_comp

noncomputable def homFrom' (A B : EMAlgebra (gpdMonad R)) (Ψ : SemimodGpdHom (emToSG A) (emToSG B)) :
    EMHom A B where
  hom := toGF Ψ
  comm := by
    have e := sg_eq (compSG Ψ (algHom A)) (compSG (algHom B) (Tl R (toGF Ψ)))
      (fun x => by
        show Ψ.onObj.toFun (A.alg.onObj (dirac x)) = B.alg.onObj ((Tl R (toGF Ψ)).onObj.toFun (dirac x))
        exact (congrArg Ψ.onObj.toFun (au_obj A x)).trans
          ((au_obj B _).symm.trans (congrArg B.alg.onObj (Tl_obj (toGF Ψ) x).symm)))
      (fun f => by
        show Ψ.onMor.toFun (A.alg.onMor (genQ f)) = B.alg.onMor (genQ (Ψ.onMor.toFun f))
        exact (congrArg Ψ.onMor.toFun (au_mor A f)).trans (au_mor B _).symm)
    refine gf_ext (fun x => ?_) (fun f => ?_)
    · exact congrFun (congrArg (fun Ψ => Ψ.onObj.toFun) e) x
    · exact congrFun (congrArg (fun Ψ => Ψ.onMor.toFun) e) f

noncomputable def homEquiv' (A B : EMAlgebra (gpdMonad R)) :
    EMHom A B ≃ SemimodGpdHom (emToSG A) (emToSG B) where
  toFun := homTo' A B
  invFun := homFrom' A B
  left_inv _ := EMHom.ext' rfl
  right_inv _ := rfl

noncomputable def emEquiv' : EMAlgebra (gpdMonad R) ≃ SemimodGpd.{0} R where
  toFun := emToSG
  invFun := sgToEM
  left_inv := sgToEM_emToSG
  right_inv := emToSG_sgToEM

theorem part4 (R : CommSemiring.{0}) :
      ∃ (H_gpd : CatMonad.{1, 0}
          { Obj := SmallGroupoid.{0}
            Hom := GpdFunctor.{0}
            id := fun G => ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
            comp := fun Ψ Φ =>
              ⟨fun x => Ψ.onObj (Φ.onObj x),
               fun f => Ψ.onMor (Φ.onMor f),
               fun f => by rw [Ψ.map_src, Φ.map_src],
               fun f => by rw [Ψ.map_tgt, Φ.map_tgt],
               fun x => by rw [Φ.map_id, Ψ.map_id],
               fun f => by rw [Φ.map_inv, Ψ.map_inv],
               fun g f h => by rw [Φ.map_comp, Ψ.map_comp]⟩
            comp_id_left := fun _ => rfl
            comp_id_right := fun _ => rfl
            comp_assoc := fun _ _ _ => rfl }),
        (∀ G, (H_gpd.T.onObj G).Obj = FinSuppMeas R G.Obj) ∧
        (∃ eObj : EMAlgebra H_gpd ≃ SemimodGpd.{0} R,
          ∀ A B : EMAlgebra H_gpd,
            Nonempty (EMHom A B ≃ SemimodGpdHom (eObj A) (eObj B))) :=
  ⟨gpdMonad R, fun _ => rfl, emEquiv', fun A B => ⟨homEquiv' A B⟩⟩

end p4d
end OMA.Q312148

theorem OMA.solution : type_of% @OMA.S_mo_312148.main :=
  ⟨fun R => OMA.Q312148.part1 R, OMA.Q312148.part2, fun R => OMA.Q312148.part3 R,
    fun R => OMA.Q312148.part4 R, OMA.Q312148.part5, OMA.Q312148.part6⟩
