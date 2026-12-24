import OMAStatements.S_mo_251597
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_251597

namespace X155Mo251597

universe u v

section gen
variable {L : LexCat.{u, v}}

theorem prod_ext {X Y W : L.cat.Obj} {h k : L.cat.Hom W (L.prod X Y).obj}
    (h1 : L.cat.comp h (L.prod X Y).fst = L.cat.comp k (L.prod X Y).fst)
    (h2 : L.cat.comp h (L.prod X Y).snd = L.cat.comp k (L.prod X Y).snd) : h = k := by
  exact ((L.prod X Y).lift_uniq _ _ h h1 h2).trans ((L.prod X Y).lift_uniq _ _ k rfl rfl).symm

theorem comp_lift {X Y W W' : L.cat.Obj} (h : L.cat.Hom W' W) (f : L.cat.Hom W X)
    (g : L.cat.Hom W Y) :
    L.cat.comp h ((L.prod X Y).lift f g) = (L.prod X Y).lift (L.cat.comp h f) (L.cat.comp h g) :=
  (L.prod X Y).lift_uniq _ _ _
    (by rw [L.cat.comp_assoc, (L.prod X Y).lift_fst])
    (by rw [L.cat.comp_assoc, (L.prod X Y).lift_snd])

theorem lift_prodMap {X Y X' Y' W : L.cat.Obj} (a : L.cat.Hom W X) (b : L.cat.Hom W Y)
    (f : L.cat.Hom X X') (g : L.cat.Hom Y Y') :
    L.cat.comp ((L.prod X Y).lift a b) (prodMap L f g) =
      (L.prod X' Y').lift (L.cat.comp a f) (L.cat.comp b g) := by
  unfold prodMap
  rw [comp_lift, ← L.cat.comp_assoc, ← L.cat.comp_assoc, (L.prod X Y).lift_fst,
    (L.prod X Y).lift_snd]

theorem prodMap_comp {X Y X' Y' X'' Y'' : L.cat.Obj} (f : L.cat.Hom X X') (g : L.cat.Hom Y Y')
    (f' : L.cat.Hom X' X'') (g' : L.cat.Hom Y' Y'') :
    L.cat.comp (prodMap L f g) (prodMap L f' g') =
      prodMap L (L.cat.comp f f') (L.cat.comp g g') := by
  conv_lhs => rw [prodMap]
  rw [lift_prodMap, L.cat.comp_assoc, L.cat.comp_assoc]
  rfl

theorem prodMap_id {X Y : L.cat.Obj} :
    prodMap L (L.cat.id X) (L.cat.id Y) = L.cat.id (L.prod X Y).obj := by
  apply prod_ext
  · unfold prodMap; rw [(L.prod X Y).lift_fst, L.cat.comp_id, L.cat.id_comp]
  · unfold prodMap; rw [(L.prod X Y).lift_snd, L.cat.comp_id, L.cat.id_comp]

theorem prodMap_fst {X Y X' Y' : L.cat.Obj} (f : L.cat.Hom X X') (g : L.cat.Hom Y Y') :
    L.cat.comp (prodMap L f g) (L.prod X' Y').fst = L.cat.comp (L.prod X Y).fst f :=
  (L.prod X' Y').lift_fst _ _

theorem prodMap_snd {X Y X' Y' : L.cat.Obj} (f : L.cat.Hom X X') (g : L.cat.Hom Y Y') :
    L.cat.comp (prodMap L f g) (L.prod X' Y').snd = L.cat.comp (L.prod X Y).snd g :=
  (L.prod X' Y').lift_snd _ _

theorem term_ext {W : L.cat.Obj} (h k : L.cat.Hom W L.term.obj) : h = k := by
  rw [L.term.uniq h, L.term.uniq k]

theorem powProj_zero {X : L.cat.Obj} {k : Nat} (h : 0 < k + 1) :
    powProj L X (k := k + 1) ⟨0, h⟩ = (L.prod X (powObj L X k)).fst := rfl

theorem powProj_succ {X : L.cat.Obj} {k : Nat} (j : Nat) (h : j + 1 < k + 1) :
    powProj L X (k := k + 1) ⟨j + 1, h⟩ =
      L.cat.comp (L.prod X (powObj L X k)).snd (powProj L X ⟨j, by omega⟩) := rfl

theorem pow_ext {X : L.cat.Obj} : ∀ (k : Nat) {W : L.cat.Obj} (h h' : L.cat.Hom W (powObj L X k)),
    (∀ i, L.cat.comp h (powProj L X i) = L.cat.comp h' (powProj L X i)) → h = h'
  | 0, _, h, h', _ => term_ext h h'
  | k + 1, _, h, h', H => by
      apply prod_ext (L := L) (X := X) (Y := powObj L X k)
      · exact H ⟨0, by omega⟩
      · apply pow_ext k
        intro i
        have := H ⟨i.1 + 1, by omega⟩
        rw [powProj_succ] at this
        have e1 := L.cat.comp_assoc (X := (L.prod X (powObj L X k)).obj) h
          (L.prod X (powObj L X k)).snd (powProj L X i)
        have e2 := L.cat.comp_assoc (X := (L.prod X (powObj L X k)).obj) h'
          (L.prod X (powObj L X k)).snd (powProj L X i)
        exact e1.trans (this.trans e2.symm)

theorem powLift_proj {X W : L.cat.Obj} : ∀ {k : Nat} (fs : Fin k → L.cat.Hom W X) (i : Fin k),
    L.cat.comp (powLift L fs) (powProj L X i) = fs i
  | 0, _, i => Fin.elim0 i
  | k + 1, fs, ⟨0, h⟩ => (L.prod X (powObj L X k)).lift_fst _ _
  | k + 1, fs, ⟨j + 1, h⟩ => by
      calc L.cat.comp (Y := (L.prod X (powObj L X k)).obj) (powLift L fs) (powProj L X ⟨j + 1, h⟩)
          = L.cat.comp (L.cat.comp ((L.prod X (powObj L X k)).lift (fs ⟨0, by omega⟩)
              (powLift L (fun j : Fin k => fs ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)))
              (L.prod X (powObj L X k)).snd) (powProj L X ⟨j, by omega⟩) :=
            (L.cat.comp_assoc _ _ _).symm
        _ = fs ⟨j + 1, h⟩ := by rw [(L.prod X (powObj L X k)).lift_snd, powLift_proj]

theorem powLift_ext {X W : L.cat.Obj} {k : Nat} {fs gs : Fin k → L.cat.Hom W X}
    (h : ∀ i, fs i = gs i) : powLift L fs = powLift L gs := by
  rw [show fs = gs from funext h]

theorem comp_powLift {X W W' : L.cat.Obj} {k : Nat} (h : L.cat.Hom W' W)
    (fs : Fin k → L.cat.Hom W X) :
    L.cat.comp h (powLift L fs) = powLift L (fun i => L.cat.comp h (fs i)) := by
  apply pow_ext
  intro i
  rw [L.cat.comp_assoc, powLift_proj, powLift_proj]

theorem powMap_proj {X Y : L.cat.Obj} (f : L.cat.Hom X Y) : ∀ {k : Nat} (i : Fin k),
    L.cat.comp (powMap L f k) (powProj L Y i) = L.cat.comp (powProj L X i) f
  | 0, i => Fin.elim0 i
  | k + 1, ⟨0, h⟩ => prodMap_fst _ _
  | k + 1, ⟨j + 1, h⟩ => by
      calc L.cat.comp (X := (L.prod X (powObj L X k)).obj) (Y := (L.prod Y (powObj L Y k)).obj)
            (powMap L f (k + 1)) (powProj L Y ⟨j + 1, h⟩)
          = L.cat.comp (L.cat.comp (prodMap L f (powMap L f k)) (L.prod Y (powObj L Y k)).snd)
              (powProj L Y ⟨j, by omega⟩) := (L.cat.comp_assoc _ _ _).symm
        _ = L.cat.comp (L.cat.comp (L.prod X (powObj L X k)).snd (powMap L f k))
              (powProj L Y ⟨j, by omega⟩) := by rw [prodMap_snd]
        _ = L.cat.comp (L.cat.comp (L.prod X (powObj L X k)).snd (powProj L X ⟨j, by omega⟩)) f := by
              rw [L.cat.comp_assoc, powMap_proj, L.cat.comp_assoc]

theorem powLift_powMap {X Y W : L.cat.Obj} {k : Nat} (fs : Fin k → L.cat.Hom W X)
    (f : L.cat.Hom X Y) :
    L.cat.comp (powLift L fs) (powMap L f k) = powLift L (fun i => L.cat.comp (fs i) f) := by
  apply pow_ext
  intro i
  rw [L.cat.comp_assoc, powMap_proj, ← L.cat.comp_assoc, powLift_proj, powLift_proj]

theorem powMap_comp {X Y Z : L.cat.Obj} (f : L.cat.Hom X Y) (g : L.cat.Hom Y Z) (k : Nat) :
    L.cat.comp (powMap L f k) (powMap L g k) = powMap L (L.cat.comp f g) k := by
  apply pow_ext
  intro i
  rw [L.cat.comp_assoc, powMap_proj, ← L.cat.comp_assoc, powMap_proj, powMap_proj,
    L.cat.comp_assoc]

theorem powMap_id {X : L.cat.Obj} (k : Nat) :
    powMap L (L.cat.id X) k = L.cat.id (powObj L X k) := by
  apply pow_ext
  intro i
  rw [powMap_proj, L.cat.comp_id, L.cat.id_comp]

theorem pb_ext {X Y Z W : L.cat.Obj} {f : L.cat.Hom X Z} {g : L.cat.Hom Y Z}
    {h k : L.cat.Hom W (L.pullback f g).obj}
    (h1 : L.cat.comp h (L.pullback f g).fst = L.cat.comp k (L.pullback f g).fst)
    (h2 : L.cat.comp h (L.pullback f g).snd = L.cat.comp k (L.pullback f g).snd) : h = k := by
  have hc : L.cat.comp (L.cat.comp k (L.pullback f g).fst) f =
      L.cat.comp (L.cat.comp k (L.pullback f g).snd) g := by
    rw [L.cat.comp_assoc, L.cat.comp_assoc, (L.pullback f g).comm]
  exact ((L.pullback f g).lift_uniq _ _ hc h h1 h2).trans
    ((L.pullback f g).lift_uniq _ _ hc k rfl rfl).symm

end gen

section gen2
variable {L : LexCat.{u, v}}

theorem lift_diag {X W : L.cat.Obj} (h : L.cat.Hom W X) :
    (L.prod X X).lift h h = L.cat.comp h ((L.prod X X).lift (L.cat.id X) (L.cat.id X)) := by
  rw [comp_lift, L.cat.comp_id]

end gen2

section modcat
variable {L : LexCat.{u, v}} {T : PointedProtoSig}

theorem phom_ext {A B : ProtoAlg L T} {f g : ProtoHom L T A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem theta_zero (A : ProtoAlg L T) :
    L.cat.comp ((L.prod (powObj L A.carrier T.n) A.carrier).lift
      (powLift L (fun _ : Fin T.n => A.zero)) A.zero) A.theta = A.zero := by
  have h1 := congrArg (L.cat.comp (L.cat.comp A.zero
    ((L.prod A.carrier A.carrier).lift (L.cat.id _) (L.cat.id _)))) A.theta_alpha
  rw [← L.cat.comp_assoc, comp_lift, comp_powLift, L.cat.comp_assoc A.zero, (L.prod _ _).lift_snd,
    L.cat.comp_assoc A.zero, (L.prod _ _).lift_fst, L.cat.comp_id] at h1
  have e : (fun i => L.cat.comp (L.cat.comp A.zero
      ((L.prod A.carrier A.carrier).lift (L.cat.id _) (L.cat.id _))) (A.alpha i)) =
      (fun _ : Fin T.n => A.zero) := by
    funext i
    rw [L.cat.comp_assoc, A.alpha_diag, ← L.cat.comp_assoc,
      term_ext (L.cat.comp A.zero (L.term.toTerm A.carrier)) (L.cat.id _), L.cat.id_comp]
  rw [e] at h1
  exact h1

variable (L T) in
def termAlg : ProtoAlg L T where
  carrier := L.term.obj
  zero := L.cat.id _
  alpha := fun _ => L.term.toTerm _
  theta := L.term.toTerm _
  extra := fun _ => L.term.toTerm _
  alpha_diag := fun _ => term_ext _ _
  theta_alpha := term_ext _ _
  extra_zero := fun _ => term_ext _ _

def toTermAlg (A : ProtoAlg L T) : ProtoHom L T A (termAlg L T) where
  hom := L.term.toTerm _
  pres_zero := term_ext _ _
  pres_alpha := fun _ => term_ext _ _
  pres_theta := term_ext _ _
  pres_extra := fun _ => term_ext _ _

theorem powMap_from_term {X : L.cat.Obj} (z : L.cat.Hom L.term.obj X) (k : Nat) :
    powMap L z k = L.cat.comp (L.term.toTerm _) (powLift L (fun _ : Fin k => z)) := by
  apply pow_ext
  intro i
  rw [powMap_proj, L.cat.comp_assoc, powLift_proj, term_ext (powProj L L.term.obj i)]

def fromTermAlg (A : ProtoAlg L T) : ProtoHom L T (termAlg L T) A where
  hom := A.zero
  pres_zero := L.cat.id_comp _
  pres_alpha := fun i => by
    have hp : prodMap L A.zero A.zero = L.cat.comp (L.term.toTerm _)
        (L.cat.comp A.zero ((L.prod A.carrier A.carrier).lift (L.cat.id _) (L.cat.id _))) := by
      rw [← lift_diag, comp_lift]
      unfold prodMap
      congr 1 <;> exact congrArg (fun t => L.cat.comp t A.zero) (term_ext _ _)
    show L.cat.comp (L.term.toTerm _) A.zero = L.cat.comp (prodMap L A.zero A.zero) (A.alpha i)
    rw [hp, L.cat.comp_assoc, L.cat.comp_assoc, A.alpha_diag, ← L.cat.comp_assoc A.zero,
      term_ext (L.cat.comp A.zero (L.term.toTerm A.carrier)) (L.cat.id _), L.cat.id_comp]
  pres_theta := by
    have hp : prodMap L (powMap L A.zero T.n) A.zero = L.cat.comp (L.term.toTerm _)
        ((L.prod (powObj L A.carrier T.n) A.carrier).lift
          (powLift L (fun _ : Fin T.n => A.zero)) A.zero) := by
      rw [comp_lift]
      unfold prodMap
      rw [powMap_from_term, ← L.cat.comp_assoc]
      congr 1 <;> exact congrArg (fun t => L.cat.comp t _) (term_ext _ _)
    show L.cat.comp (L.term.toTerm _) A.zero =
      L.cat.comp (prodMap L (powMap L A.zero T.n) A.zero) A.theta
    rw [hp, L.cat.comp_assoc, theta_zero]
  pres_extra := fun op => by
    show L.cat.comp (L.term.toTerm _) A.zero = L.cat.comp (powMap L A.zero _) (A.extra op)
    rw [powMap_from_term, L.cat.comp_assoc, A.extra_zero]

def modZero : ZeroObj (ModCat L T) where
  obj := termAlg L T
  toZero := toTermAlg
  fromZero := fromTermAlg
  uniq_to := fun _ => phom_ext (term_ext _ _)
  uniq_from := fun {X} f => phom_ext (by
    have := f.pres_zero
    change L.cat.comp (L.cat.id _) f.hom = X.zero at this
    rw [L.cat.id_comp] at this
    exact this)

section pb
variable {X Y Z : ProtoAlg L T} (f : ProtoHom L T X Z) (g : ProtoHom L T Y Z)

def pbZero : L.cat.Hom L.term.obj (L.pullback f.hom g.hom).obj :=
  (L.pullback f.hom g.hom).lift X.zero Y.zero (by rw [f.pres_zero, g.pres_zero])

def pbAlpha (i : Fin T.n) :
    L.cat.Hom (L.prod (L.pullback f.hom g.hom).obj (L.pullback f.hom g.hom).obj).obj
      (L.pullback f.hom g.hom).obj :=
  (L.pullback f.hom g.hom).lift
    (L.cat.comp (prodMap L (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst) (X.alpha i))
    (L.cat.comp (prodMap L (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd) (Y.alpha i))
    (by rw [L.cat.comp_assoc, L.cat.comp_assoc, f.pres_alpha, g.pres_alpha, ← L.cat.comp_assoc,
          ← L.cat.comp_assoc, prodMap_comp, prodMap_comp, (L.pullback f.hom g.hom).comm])

def pbTheta :
    L.cat.Hom (L.prod (powObj L (L.pullback f.hom g.hom).obj T.n) (L.pullback f.hom g.hom).obj).obj
      (L.pullback f.hom g.hom).obj :=
  (L.pullback f.hom g.hom).lift
    (L.cat.comp (prodMap L (powMap L (L.pullback f.hom g.hom).fst T.n)
      (L.pullback f.hom g.hom).fst) X.theta)
    (L.cat.comp (prodMap L (powMap L (L.pullback f.hom g.hom).snd T.n)
      (L.pullback f.hom g.hom).snd) Y.theta)
    (by rw [L.cat.comp_assoc, L.cat.comp_assoc, f.pres_theta, g.pres_theta, ← L.cat.comp_assoc,
          ← L.cat.comp_assoc, prodMap_comp, prodMap_comp, powMap_comp, powMap_comp,
          (L.pullback f.hom g.hom).comm])

def pbExtra (op : T.Op) :
    L.cat.Hom (powObj L (L.pullback f.hom g.hom).obj (T.arity op)) (L.pullback f.hom g.hom).obj :=
  (L.pullback f.hom g.hom).lift
    (L.cat.comp (powMap L (L.pullback f.hom g.hom).fst (T.arity op)) (X.extra op))
    (L.cat.comp (powMap L (L.pullback f.hom g.hom).snd (T.arity op)) (Y.extra op))
    (by rw [L.cat.comp_assoc, L.cat.comp_assoc, f.pres_extra, g.pres_extra, ← L.cat.comp_assoc,
          ← L.cat.comp_assoc, powMap_comp, powMap_comp, (L.pullback f.hom g.hom).comm])

theorem pbZero_fst : L.cat.comp (pbZero f g) (L.pullback f.hom g.hom).fst = X.zero :=
  (L.pullback f.hom g.hom).lift_fst _ _ _
theorem pbZero_snd : L.cat.comp (pbZero f g) (L.pullback f.hom g.hom).snd = Y.zero :=
  (L.pullback f.hom g.hom).lift_snd _ _ _
theorem pbAlpha_fst (i : Fin T.n) : L.cat.comp (pbAlpha f g i) (L.pullback f.hom g.hom).fst =
    L.cat.comp (prodMap L (L.pullback f.hom g.hom).fst (L.pullback f.hom g.hom).fst) (X.alpha i) :=
  (L.pullback f.hom g.hom).lift_fst _ _ _
theorem pbAlpha_snd (i : Fin T.n) : L.cat.comp (pbAlpha f g i) (L.pullback f.hom g.hom).snd =
    L.cat.comp (prodMap L (L.pullback f.hom g.hom).snd (L.pullback f.hom g.hom).snd) (Y.alpha i) :=
  (L.pullback f.hom g.hom).lift_snd _ _ _
theorem pbTheta_fst : L.cat.comp (pbTheta f g) (L.pullback f.hom g.hom).fst =
    L.cat.comp (prodMap L (powMap L (L.pullback f.hom g.hom).fst T.n)
      (L.pullback f.hom g.hom).fst) X.theta :=
  (L.pullback f.hom g.hom).lift_fst _ _ _
theorem pbTheta_snd : L.cat.comp (pbTheta f g) (L.pullback f.hom g.hom).snd =
    L.cat.comp (prodMap L (powMap L (L.pullback f.hom g.hom).snd T.n)
      (L.pullback f.hom g.hom).snd) Y.theta :=
  (L.pullback f.hom g.hom).lift_snd _ _ _
theorem pbExtra_fst (op : T.Op) : L.cat.comp (pbExtra f g op) (L.pullback f.hom g.hom).fst =
    L.cat.comp (powMap L (L.pullback f.hom g.hom).fst (T.arity op)) (X.extra op) :=
  (L.pullback f.hom g.hom).lift_fst _ _ _
theorem pbExtra_snd (op : T.Op) : L.cat.comp (pbExtra f g op) (L.pullback f.hom g.hom).snd =
    L.cat.comp (powMap L (L.pullback f.hom g.hom).snd (T.arity op)) (Y.extra op) :=
  (L.pullback f.hom g.hom).lift_snd _ _ _

def pbAlg : ProtoAlg L T where
  carrier := (L.pullback f.hom g.hom).obj
  zero := pbZero f g
  alpha := pbAlpha f g
  theta := pbTheta f g
  extra := pbExtra f g
  alpha_diag := fun i => by
    apply pb_ext
    · rw [L.cat.comp_assoc, L.cat.comp_assoc, pbAlpha_fst, pbZero_fst, ← L.cat.comp_assoc,
        lift_prodMap, L.cat.id_comp, lift_diag, L.cat.comp_assoc, X.alpha_diag, ← L.cat.comp_assoc,
        term_ext (L.cat.comp _ (L.term.toTerm X.carrier))]
    · rw [L.cat.comp_assoc, L.cat.comp_assoc, pbAlpha_snd, pbZero_snd, ← L.cat.comp_assoc,
        lift_prodMap, L.cat.id_comp, lift_diag, L.cat.comp_assoc, Y.alpha_diag, ← L.cat.comp_assoc,
        term_ext (L.cat.comp _ (L.term.toTerm Y.carrier))]
  theta_alpha := by
    apply pb_ext
    · rw [L.cat.comp_assoc, pbTheta_fst, ← L.cat.comp_assoc, lift_prodMap,
        powLift_powMap, powLift_ext (fun i => pbAlpha_fst f g i), ← comp_powLift,
        ← prodMap_snd, ← comp_lift, L.cat.comp_assoc, X.theta_alpha, prodMap_fst]
    · rw [L.cat.comp_assoc, pbTheta_snd, ← L.cat.comp_assoc, lift_prodMap,
        powLift_powMap, powLift_ext (fun i => pbAlpha_snd f g i), ← comp_powLift,
        ← prodMap_snd, ← comp_lift, L.cat.comp_assoc, Y.theta_alpha, prodMap_fst]
  extra_zero := fun op => by
    apply pb_ext
    · rw [L.cat.comp_assoc, pbExtra_fst, ← L.cat.comp_assoc,
        powLift_powMap, powLift_ext (fun i => pbZero_fst f g), X.extra_zero, pbZero_fst]
    · rw [L.cat.comp_assoc, pbExtra_snd, ← L.cat.comp_assoc,
        powLift_powMap, powLift_ext (fun i => pbZero_snd f g), Y.extra_zero, pbZero_snd]

def pbFst : ProtoHom L T (pbAlg f g) X where
  hom := (L.pullback f.hom g.hom).fst
  pres_zero := pbZero_fst f g
  pres_alpha := fun i => pbAlpha_fst f g i
  pres_theta := pbTheta_fst f g
  pres_extra := fun op => pbExtra_fst f g op

def pbSnd : ProtoHom L T (pbAlg f g) Y where
  hom := (L.pullback f.hom g.hom).snd
  pres_zero := pbZero_snd f g
  pres_alpha := fun i => pbAlpha_snd f g i
  pres_theta := pbTheta_snd f g
  pres_extra := fun op => pbExtra_snd f g op

def pbLift {W : ProtoAlg L T} (a : ProtoHom L T W X) (b : ProtoHom L T W Y)
    (h : L.cat.comp a.hom f.hom = L.cat.comp b.hom g.hom) : ProtoHom L T W (pbAlg f g) where
  hom := (L.pullback f.hom g.hom).lift a.hom b.hom h
  pres_zero := by
    apply pb_ext
    · show L.cat.comp (L.cat.comp W.zero _) _ = L.cat.comp (pbZero f g) _
      rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_fst, a.pres_zero, pbZero_fst]
    · show L.cat.comp (L.cat.comp W.zero _) _ = L.cat.comp (pbZero f g) _
      rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_snd, b.pres_zero, pbZero_snd]
  pres_alpha := fun i => by
    apply pb_ext
    · show L.cat.comp (L.cat.comp (W.alpha i) ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (L.pullback f.hom g.hom).fst =
        L.cat.comp (L.cat.comp (prodMap L ((L.pullback f.hom g.hom).lift a.hom b.hom h) ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (pbAlpha f g i)) (L.pullback f.hom g.hom).fst
      rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_fst, a.pres_alpha, L.cat.comp_assoc,
        pbAlpha_fst, ← L.cat.comp_assoc, prodMap_comp, (L.pullback f.hom g.hom).lift_fst]
    · show L.cat.comp (L.cat.comp (W.alpha i) ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (L.pullback f.hom g.hom).snd =
        L.cat.comp (L.cat.comp (prodMap L ((L.pullback f.hom g.hom).lift a.hom b.hom h) ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (pbAlpha f g i)) (L.pullback f.hom g.hom).snd
      rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_snd, b.pres_alpha, L.cat.comp_assoc,
        pbAlpha_snd, ← L.cat.comp_assoc, prodMap_comp, (L.pullback f.hom g.hom).lift_snd]
  pres_theta := by
    apply pb_ext
    · show L.cat.comp (L.cat.comp W.theta ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (L.pullback f.hom g.hom).fst =
        L.cat.comp (L.cat.comp (prodMap L (powMap L ((L.pullback f.hom g.hom).lift a.hom b.hom h) T.n) ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (pbTheta f g)) (L.pullback f.hom g.hom).fst
      rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_fst, a.pres_theta, L.cat.comp_assoc,
        pbTheta_fst, ← L.cat.comp_assoc, prodMap_comp, powMap_comp,
        (L.pullback f.hom g.hom).lift_fst]
    · show L.cat.comp (L.cat.comp W.theta ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (L.pullback f.hom g.hom).snd =
        L.cat.comp (L.cat.comp (prodMap L (powMap L ((L.pullback f.hom g.hom).lift a.hom b.hom h) T.n) ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (pbTheta f g)) (L.pullback f.hom g.hom).snd
      rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_snd, b.pres_theta, L.cat.comp_assoc,
        pbTheta_snd, ← L.cat.comp_assoc, prodMap_comp, powMap_comp,
        (L.pullback f.hom g.hom).lift_snd]
  pres_extra := fun op => by
    apply pb_ext
    · show L.cat.comp (L.cat.comp (W.extra op) ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (L.pullback f.hom g.hom).fst =
        L.cat.comp (L.cat.comp (powMap L ((L.pullback f.hom g.hom).lift a.hom b.hom h) (T.arity op)) (pbExtra f g op)) (L.pullback f.hom g.hom).fst
      rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_fst, a.pres_extra, L.cat.comp_assoc,
        pbExtra_fst, ← L.cat.comp_assoc, powMap_comp, (L.pullback f.hom g.hom).lift_fst]
    · show L.cat.comp (L.cat.comp (W.extra op) ((L.pullback f.hom g.hom).lift a.hom b.hom h)) (L.pullback f.hom g.hom).snd =
        L.cat.comp (L.cat.comp (powMap L ((L.pullback f.hom g.hom).lift a.hom b.hom h) (T.arity op)) (pbExtra f g op)) (L.pullback f.hom g.hom).snd
      rw [L.cat.comp_assoc, (L.pullback f.hom g.hom).lift_snd, b.pres_extra, L.cat.comp_assoc,
        pbExtra_snd, ← L.cat.comp_assoc, powMap_comp, (L.pullback f.hom g.hom).lift_snd]

def modPb : PullbackCone (ModCat L T) f g where
  obj := pbAlg f g
  fst := pbFst f g
  snd := pbSnd f g
  comm := phom_ext (L.pullback f.hom g.hom).comm
  lift := fun a b h => pbLift f g a b (congrArg ProtoHom.hom h)
  lift_fst := fun _ _ _ => phom_ext ((L.pullback f.hom g.hom).lift_fst _ _ _)
  lift_snd := fun _ _ _ => phom_ext ((L.pullback f.hom g.hom).lift_snd _ _ _)
  lift_uniq := fun _ _ h k h1 h2 => phom_ext ((L.pullback f.hom g.hom).lift_uniq _ _
    (congrArg ProtoHom.hom h) k.hom (congrArg ProtoHom.hom h1) (congrArg ProtoHom.hom h2))

end pb

variable (L T) in
def modLex : LexCat.{max u v, v} where
  cat := ModCat L T
  term := { obj := termAlg L T, toTerm := toTermAlg, uniq := fun _ => phom_ext (term_ext _ _) }
  prod := fun X Y =>
    { obj := (modPb (toTermAlg X) (toTermAlg Y)).obj
      fst := (modPb (toTermAlg X) (toTermAlg Y)).fst
      snd := (modPb (toTermAlg X) (toTermAlg Y)).snd
      lift := fun a b => (modPb (toTermAlg X) (toTermAlg Y)).lift a b (phom_ext (term_ext _ _))
      lift_fst := fun _ _ => (modPb (toTermAlg X) (toTermAlg Y)).lift_fst _ _ _
      lift_snd := fun _ _ => (modPb (toTermAlg X) (toTermAlg Y)).lift_snd _ _ _
      lift_uniq := fun _ _ k h1 h2 => (modPb (toTermAlg X) (toTermAlg Y)).lift_uniq _ _ _ k h1 h2 }
  pullback := fun f g => modPb f g

end modcat

section ssfl
variable {L : LexCat.{u, v}} {T : PointedProtoSig}

theorem alg_recover (A : ProtoAlg L T) {W : L.cat.Obj} (x y : L.cat.Hom W A.carrier) :
    L.cat.comp ((L.prod (powObj L A.carrier T.n) A.carrier).lift
      (powLift L (fun i => L.cat.comp ((L.prod A.carrier A.carrier).lift x y) (A.alpha i))) y)
      A.theta = x := by
  have h1 := congrArg (L.cat.comp ((L.prod A.carrier A.carrier).lift x y)) A.theta_alpha
  rw [← L.cat.comp_assoc, comp_lift, comp_powLift, (L.prod _ _).lift_snd,
    (L.prod _ _).lift_fst] at h1
  exact h1

theorem alg_eq_of_alpha (A : ProtoAlg L T) {W : L.cat.Obj} (x y : L.cat.Hom W A.carrier)
    (h : ∀ i, L.cat.comp ((L.prod A.carrier A.carrier).lift x y) (A.alpha i) =
      L.cat.comp (L.term.toTerm W) A.zero) : x = y := by
  have hy : ∀ i, L.cat.comp ((L.prod A.carrier A.carrier).lift y y) (A.alpha i) =
      L.cat.comp (L.term.toTerm W) A.zero := by
    intro i
    rw [lift_diag, L.cat.comp_assoc, A.alpha_diag, ← L.cat.comp_assoc, term_ext (L.cat.comp y _)]
  calc x = _ := (alg_recover A x y).symm
    _ = L.cat.comp ((L.prod (powObj L A.carrier T.n) A.carrier).lift
          (powLift L (fun _ => L.cat.comp (L.term.toTerm W) A.zero)) y) A.theta := by
        rw [powLift_ext h]
    _ = L.cat.comp ((L.prod (powObj L A.carrier T.n) A.carrier).lift
          (powLift L (fun i => L.cat.comp ((L.prod A.carrier A.carrier).lift y y) (A.alpha i))) y)
          A.theta := by rw [powLift_ext hy]
    _ = y := alg_recover A y y

def invHom {A B : ProtoAlg L T} (f : ProtoHom L T A B) (r : L.cat.Hom B.carrier A.carrier)
    (h1 : L.cat.comp f.hom r = L.cat.id _) (h2 : L.cat.comp r f.hom = L.cat.id _) :
    ProtoHom L T B A where
  hom := r
  pres_zero := by rw [← f.pres_zero, L.cat.comp_assoc, h1, L.cat.comp_id]
  pres_alpha := fun i => by
    have e : L.cat.comp (prodMap L r r) (prodMap L f.hom f.hom) = L.cat.id _ := by
      rw [prodMap_comp, h2, prodMap_id]
    rw [← L.cat.id_comp (L.cat.comp (B.alpha i) r), ← e, L.cat.comp_assoc, ← L.cat.comp_assoc _ _ r,
      ← f.pres_alpha, L.cat.comp_assoc, h1, L.cat.comp_id]
  pres_theta := by
    have e : L.cat.comp (prodMap L (powMap L r T.n) r) (prodMap L (powMap L f.hom T.n) f.hom) =
        L.cat.id _ := by
      rw [prodMap_comp, h2, powMap_comp, h2, powMap_id, prodMap_id]
    rw [← L.cat.id_comp (L.cat.comp B.theta r), ← e, L.cat.comp_assoc, ← L.cat.comp_assoc _ _ r,
      ← f.pres_theta, L.cat.comp_assoc, h1, L.cat.comp_id]
  pres_extra := fun op => by
    have e : L.cat.comp (powMap L r (T.arity op)) (powMap L f.hom (T.arity op)) = L.cat.id _ := by
      rw [powMap_comp, h2, powMap_id]
    rw [← L.cat.id_comp (L.cat.comp (B.extra op) r), ← e, L.cat.comp_assoc,
      ← L.cat.comp_assoc _ _ r, ← f.pres_extra, L.cat.comp_assoc, h1, L.cat.comp_id]

theorem iso_hom {A B : ProtoAlg L T} {f : ProtoHom L T A B} (h : IsIso (ModCat L T) f) :
    ∃ r : L.cat.Hom B.carrier A.carrier,
      L.cat.comp f.hom r = L.cat.id _ ∧ L.cat.comp r f.hom = L.cat.id _ := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g.hom, congrArg ProtoHom.hom h1, congrArg ProtoHom.hom h2⟩

theorem zeroMor_hom (X Y : ProtoAlg L T) :
    (zeroMor (ModCat L T) modZero X Y).hom = L.cat.comp (L.term.toTerm X.carrier) Y.zero := rfl

theorem ker_point {A B : ProtoAlg L T} {p : ProtoHom L T A B}
    (K : KernelCone (ModCat L T) modZero p) {W : L.cat.Obj} (x : L.cat.Hom W A.carrier)
    (hx : L.cat.comp x p.hom = L.cat.comp (L.term.toTerm W) B.zero) :
    ∃ k : L.cat.Hom W K.obj.carrier, L.cat.comp k K.ker.hom = x := by
  have hc : (ModCat L T).comp (pbFst p (fromTermAlg B)) p =
      zeroMor (ModCat L T) modZero (pbAlg p (fromTermAlg B)) B := by
    apply phom_ext
    show L.cat.comp (L.pullback p.hom B.zero).fst p.hom = L.cat.comp (L.term.toTerm _) B.zero
    rw [(L.pullback p.hom B.zero).comm]
    exact congrArg (fun t => L.cat.comp t B.zero) (term_ext _ _)
  refine ⟨L.cat.comp ((L.pullback p.hom B.zero).lift x (L.term.toTerm W) hx)
    (K.lift (pbFst p (fromTermAlg B)) hc).hom, ?_⟩
  have hr : L.cat.comp (X := (L.pullback p.hom B.zero).obj)
      (K.lift (pbFst p (fromTermAlg B)) hc).hom K.ker.hom = (L.pullback p.hom B.zero).fst :=
    congrArg ProtoHom.hom (K.lift_ker (pbFst p (fromTermAlg B)) hc)
  exact (L.cat.comp_assoc _ _ _).trans ((congrArg (L.cat.comp _) hr).trans
    ((L.pullback p.hom B.zero).lift_fst _ _ _))

theorem ker_mono {A B : ProtoAlg L T} {p : ProtoHom L T A B}
    (K : KernelCone (ModCat L T) modZero p) {W : L.cat.Obj} (k1 k2 : L.cat.Hom W K.obj.carrier)
    (h : L.cat.comp k1 K.ker.hom = L.cat.comp k2 K.ker.hom) : k1 = k2 := by
  have hc : (ModCat L T).comp (pbFst p (fromTermAlg B)) p =
      zeroMor (ModCat L T) modZero (pbAlg p (fromTermAlg B)) B := by
    apply phom_ext
    show L.cat.comp (L.pullback p.hom B.zero).fst p.hom = L.cat.comp (L.term.toTerm _) B.zero
    rw [(L.pullback p.hom B.zero).comm]
    exact congrArg (fun t => L.cat.comp t B.zero) (term_ext _ _)
  have hK : L.cat.comp K.ker.hom p.hom = L.cat.comp (L.term.toTerm _) B.zero :=
    congrArg ProtoHom.hom K.comm
  let eL := (L.pullback p.hom B.zero).lift K.ker.hom (L.term.toTerm _) hK
  let e : ProtoHom L T K.obj (pbAlg p (fromTermAlg B)) :=
    pbLift p (fromTermAlg B) K.ker (toTermAlg K.obj) hK
  let r := K.lift (pbFst p (fromTermAlg B)) hc
  have hr : L.cat.comp (X := (L.pullback p.hom B.zero).obj) r.hom K.ker.hom =
      (L.pullback p.hom B.zero).fst :=
    congrArg ProtoHom.hom (K.lift_ker (pbFst p (fromTermAlg B)) hc)
  have hef : L.cat.comp eL (L.pullback p.hom B.zero).fst = K.ker.hom :=
    (L.pullback p.hom B.zero).lift_fst _ _ _
  have her : (ModCat L T).comp e r = (ModCat L T).id K.obj := by
    have u1 := K.lift_uniq K.ker K.comm ((ModCat L T).comp e r) (phom_ext (by
      show L.cat.comp (L.cat.comp eL r.hom) K.ker.hom = K.ker.hom
      exact (L.cat.comp_assoc _ _ _).trans ((congrArg (L.cat.comp eL) hr).trans hef)))
    have u2 := K.lift_uniq K.ker K.comm ((ModCat L T).id K.obj) ((ModCat L T).id_comp _)
    rw [u1, u2]
  have her' : L.cat.comp eL r.hom = L.cat.id _ := congrArg ProtoHom.hom her
  have hke : L.cat.comp k1 eL = L.cat.comp k2 eL := by
    apply pb_ext
    · exact (L.cat.comp_assoc _ _ _).trans ((congrArg (L.cat.comp k1) hef).trans
        (h.trans ((congrArg (L.cat.comp k2) hef).symm.trans (L.cat.comp_assoc _ _ _).symm)))
    · exact term_ext _ _
  calc k1 = L.cat.comp k1 (L.cat.comp eL r.hom) := by rw [her', L.cat.comp_id]
    _ = L.cat.comp (L.cat.comp k1 eL) r.hom := (L.cat.comp_assoc _ _ _).symm
    _ = L.cat.comp (L.cat.comp k2 eL) r.hom := by rw [hke]
    _ = L.cat.comp k2 (L.cat.comp eL r.hom) := L.cat.comp_assoc _ _ _
    _ = k2 := by rw [her', L.cat.comp_id]

theorem ssfl : SatisfiesSplitShortFive (ModCat L T) modZero := by
  intro A B A' B' p s hs p' s' hs' K K' f g hfp hsf kf hkf hg hkf_iso
  obtain ⟨gi, hg1, hg2⟩ := iso_hom hg
  obtain ⟨kfi, hk1m, hk2m⟩ := hkf_iso
  have hk1 : L.cat.comp kf.hom kfi.hom = L.cat.id _ := congrArg ProtoHom.hom hk1m
  have hk2 : L.cat.comp kfi.hom kf.hom = L.cat.id _ := congrArg ProtoHom.hom hk2m
  have hfp' : L.cat.comp f.hom p'.hom = L.cat.comp p.hom g.hom := congrArg ProtoHom.hom hfp
  have hsf' : L.cat.comp s.hom f.hom = L.cat.comp g.hom s'.hom := congrArg ProtoHom.hom hsf
  have hs1 : L.cat.comp s.hom p.hom = L.cat.id _ := congrArg ProtoHom.hom hs
  have hs1' : L.cat.comp s'.hom p'.hom = L.cat.id _ := congrArg ProtoHom.hom hs'
  have hkf' : L.cat.comp kf.hom K'.ker.hom = L.cat.comp K.ker.hom f.hom :=
    congrArg ProtoHom.hom hkf
  -- f is mono in L
  have fmono : ∀ {W : L.cat.Obj} (x y : L.cat.Hom W A.carrier),
      L.cat.comp x f.hom = L.cat.comp y f.hom → x = y := by
    intro W x y hxy
    have hp : L.cat.comp x p.hom = L.cat.comp y p.hom := by
      rw [← L.cat.comp_id (L.cat.comp x p.hom), ← L.cat.comp_id (L.cat.comp y p.hom), ← hg1,
        ← L.cat.comp_assoc, ← L.cat.comp_assoc, L.cat.comp_assoc x, L.cat.comp_assoc y, ← hfp',
        ← L.cat.comp_assoc x, ← L.cat.comp_assoc y, hxy]
    apply alg_eq_of_alpha A x y
    intro i
    have ht : L.cat.comp (L.cat.comp ((L.prod A.carrier A.carrier).lift x y) (A.alpha i)) p.hom =
        L.cat.comp (L.term.toTerm W) B.zero := by
      rw [L.cat.comp_assoc, p.pres_alpha, ← L.cat.comp_assoc, lift_prodMap, hp, lift_diag,
        L.cat.comp_assoc, B.alpha_diag, ← L.cat.comp_assoc, term_ext (L.cat.comp _ _)]
    obtain ⟨k, hk⟩ := ker_point K _ ht
    have hk0 : L.cat.comp k kf.hom = L.cat.comp (L.term.toTerm W) K'.obj.zero := by
      apply ker_mono K'
      rw [L.cat.comp_assoc, hkf', ← L.cat.comp_assoc, hk, L.cat.comp_assoc, f.pres_alpha,
        ← L.cat.comp_assoc, lift_prodMap, hxy, L.cat.comp_assoc, K'.ker.pres_zero, lift_diag,
        L.cat.comp_assoc, A'.alpha_diag, ← L.cat.comp_assoc, term_ext (L.cat.comp _ _)]
    have hk00 : k = L.cat.comp (L.term.toTerm W) K.obj.zero := by
      rw [← L.cat.comp_id k, ← hk1, ← L.cat.comp_assoc, hk0, L.cat.comp_assoc, kfi.pres_zero]
    rw [← hk, hk00, L.cat.comp_assoc, K.ker.pres_zero]
  -- splitting
  let σ := L.cat.comp p'.hom s'.hom
  have hσ : L.cat.comp σ p'.hom = p'.hom := by
    show L.cat.comp (L.cat.comp p'.hom s'.hom) p'.hom = p'.hom
    rw [L.cat.comp_assoc, hs1', L.cat.comp_id]
  have hb : L.cat.comp (L.cat.comp (L.cat.comp p'.hom gi) s.hom) f.hom = σ := by
    rw [L.cat.comp_assoc, hsf', ← L.cat.comp_assoc, L.cat.comp_assoc p'.hom, hg2, L.cat.comp_id]
  have hti : ∀ i, ∃ m : L.cat.Hom A'.carrier A.carrier, L.cat.comp m f.hom =
      L.cat.comp ((L.prod A'.carrier A'.carrier).lift (L.cat.id _) σ) (A'.alpha i) := by
    intro i
    have ht : L.cat.comp (L.cat.comp ((L.prod A'.carrier A'.carrier).lift (L.cat.id _) σ)
        (A'.alpha i)) p'.hom = L.cat.comp (L.term.toTerm _) B'.zero := by
      rw [L.cat.comp_assoc, p'.pres_alpha, ← L.cat.comp_assoc, lift_prodMap, hσ, L.cat.id_comp,
        lift_diag, L.cat.comp_assoc, B'.alpha_diag, ← L.cat.comp_assoc,
        term_ext (L.cat.comp _ _)]
    obtain ⟨k, hk⟩ := ker_point K' _ ht
    refine ⟨L.cat.comp k (L.cat.comp kfi.hom K.ker.hom), ?_⟩
    rw [L.cat.comp_assoc, L.cat.comp_assoc, ← hkf', ← L.cat.comp_assoc kfi.hom, hk2, L.cat.id_comp, hk]
  choose m hm using hti
  let r := L.cat.comp ((L.prod (powObj L A.carrier T.n) A.carrier).lift (powLift L m)
    (L.cat.comp (L.cat.comp p'.hom gi) s.hom)) A.theta
  have hr : L.cat.comp r f.hom = L.cat.id _ := by
    show L.cat.comp (L.cat.comp _ A.theta) f.hom = _
    rw [L.cat.comp_assoc, f.pres_theta, ← L.cat.comp_assoc, lift_prodMap, powLift_powMap,
      powLift_ext hm, hb]
    exact alg_recover A' (L.cat.id _) σ
  have hr' : L.cat.comp f.hom r = L.cat.id _ := by
    apply fmono
    rw [L.cat.comp_assoc, hr, L.cat.comp_id, L.cat.id_comp]
  exact ⟨invHom f r hr' hr, phom_ext hr', phom_ext hr⟩

end ssfl

section reg

theorem regEpi_epi {C : Cat.{u, v}} {X Y : C.Obj} {e : C.Hom X Y} (h : IsRegularEpi C e)
    {Z : C.Obj} (u1 u2 : C.Hom Y Z) (hu : C.comp e u1 = C.comp e u2) : u1 = u2 := by
  obtain ⟨R, p1, p2, hp, huniv⟩ := h
  obtain ⟨u, _, huniq⟩ := huniv (C.comp e u1)
    (by rw [← C.comp_assoc, hp, C.comp_assoc])
  rw [huniq u1 rfl, huniq u2 hu.symm]

theorem regEpi_stable (M : LexCat.{u, v}) {A B C : M.cat.Obj} (e : M.cat.Hom A B)
    (g : M.cat.Hom C B) (he : IsRegularEpi M.cat e) {I : M.cat.Obj} (e' : M.cat.Hom A I)
    (m : M.cat.Hom I B) (hem : M.cat.comp e' m = e) (hm : IsMono M.cat m)
    (hreg : ∀ u : M.cat.Hom B I, IsRegularEpi M.cat (M.pullback e' (M.cat.comp g u)).snd) :
    IsRegularEpi M.cat (M.pullback e g).snd := by
  -- m is an isomorphism
  obtain ⟨R0, p1, p2, hp, huniv⟩ := he
  have hpe : M.cat.comp p1 e' = M.cat.comp p2 e' := by
    apply hm
    rw [M.cat.comp_assoc, M.cat.comp_assoc, hem, hp]
  obtain ⟨u, hu, _⟩ := huniv e' hpe
  have hum : M.cat.comp u m = M.cat.id B := by
    apply regEpi_epi ⟨R0, p1, p2, hp, huniv⟩
    rw [← M.cat.comp_assoc, hu, hem, M.cat.comp_id]
  have hmu : M.cat.comp m u = M.cat.id I := by
    apply hm
    rw [M.cat.comp_assoc, hum, M.cat.comp_id, M.cat.id_comp]
  have heu : M.cat.comp e u = e' := hu
  let P := M.pullback e g
  let P' := M.pullback e' (M.cat.comp g u)
  have h1 : M.cat.comp P.fst e' = M.cat.comp P.snd (M.cat.comp g u) := by
    rw [← heu, ← M.cat.comp_assoc, P.comm, M.cat.comp_assoc]
  have h2 : M.cat.comp P'.fst e = M.cat.comp P'.snd g := by
    rw [← hem, ← M.cat.comp_assoc, P'.comm, M.cat.comp_assoc, M.cat.comp_assoc, hum,
      M.cat.comp_id]
  let φ := P'.lift P.fst P.snd h1
  let ψ := P.lift P'.fst P'.snd h2
  have hφψ : M.cat.comp φ ψ = M.cat.id P.obj := by
    rw [P.lift_uniq P.fst P.snd P.comm (M.cat.comp φ ψ)
      (by rw [M.cat.comp_assoc, P.lift_fst, P'.lift_fst])
      (by rw [M.cat.comp_assoc, P.lift_snd, P'.lift_snd]),
      P.lift_uniq P.fst P.snd P.comm (M.cat.id P.obj) (M.cat.id_comp _) (M.cat.id_comp _)]
  have hφs : M.cat.comp φ P'.snd = P.snd := P'.lift_snd _ _ _
  have hψs : M.cat.comp ψ P.snd = P'.snd := P.lift_snd _ _ _
  obtain ⟨R, q1, q2, hq, hqu⟩ := hreg u
  refine ⟨R, M.cat.comp q1 ψ, M.cat.comp q2 ψ, ?_, ?_⟩
  · show M.cat.comp (M.cat.comp q1 ψ) P.snd = M.cat.comp (M.cat.comp q2 ψ) P.snd
    rw [M.cat.comp_assoc, M.cat.comp_assoc, hψs]
    exact hq
  · intro Z h hh
    obtain ⟨u0, hu0, hu0u⟩ := hqu (M.cat.comp ψ h)
      (by rw [← M.cat.comp_assoc, ← M.cat.comp_assoc]; exact hh)
    refine ⟨u0, ?_, ?_⟩
    · show M.cat.comp P.snd u0 = h
      rw [← hφs, M.cat.comp_assoc, hu0, ← M.cat.comp_assoc, hφψ, M.cat.id_comp]
    · intro u' hu'
      apply hu0u
      rw [← hψs, M.cat.comp_assoc]
      exact congrArg (M.cat.comp ψ) hu'

theorem part_one (L : LexCat.{1, 0}) (T : PointedProtoSig) :
    ∃ (ML : LexCat.{1, 0}) (Z : ZeroObj ML.cat),
      ML.cat = ModCat L T ∧ SatisfiesSplitShortFive ML.cat Z :=
  ⟨modLex L T, modZero, rfl, ssfl⟩

theorem part_two (L : LexCat.{1, 0}) (T : PointedProtoSig)
    (E : ∀ {A B : L.cat.Obj}, L.cat.Hom A B → Prop)
    (hE : ∀ {A B C : L.cat.Obj} (e : L.cat.Hom A B) (g : L.cat.Hom C B),
      E e → E (L.pullback e g).snd)
    (hEreg : ∀ {A B : ProtoAlg L T} (e : ProtoHom L T A B),
      E e.hom → IsRegularEpi (ModCat L T) e)
    (hfact : ∀ {A B : ProtoAlg L T} (f : ProtoHom L T A B),
      ∃ (I : ProtoAlg L T) (e : ProtoHom L T A I) (m : ProtoHom L T I B),
        (ModCat L T).comp e m = f ∧ E e.hom ∧ IsMono (ModCat L T) m) :
    ∃ (ML : LexCat.{1, 0}), ML.cat = ModCat L T ∧ IsHomological ML := by
  refine ⟨modLex L T, rfl, modZero, ssfl, ?_, ?_⟩
  · intro A B f
    obtain ⟨I, e, m, hem, hE', hm⟩ := hfact f
    exact ⟨I, e, m, hem, hEreg e hE', hm⟩
  · intro A B C e g he
    obtain ⟨I, e', m, hem, hE', hm⟩ := hfact e
    exact regEpi_stable (modLex L T) e g he e' m hem hm
      (fun u => hEreg (pbSnd e' ((ModCat L T).comp g u)) (hE e'.hom _ hE'))

end reg

section top

theorem cm_ext {X Y : TopSpace} {f g : OMA.S_mo_251597.ContinuousMap X Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g
  congr
  funext x
  exact h x

theorem open_congr {X : TopSpace} {U V : X.Carrier → Prop} (hU : X.IsOpen U)
    (h : ∀ x, U x ↔ V x) : X.IsOpen V := by
  have : U = V := funext fun x => propext (h x)
  rw [← this]
  exact hU

theorem open_of_nbhd (X : TopSpace) (S : X.Carrier → Prop)
    (h : ∀ x, S x → ∃ W, X.IsOpen W ∧ W x ∧ ∀ y, W y → S y) : X.IsOpen S :=
  open_congr (X.isOpen_sUnion (fun W => X.IsOpen W ∧ ∀ y, W y → S y) (fun _ hW => hW.1))
    (fun x => ⟨fun ⟨_, ⟨_, hWS⟩, hx⟩ => hWS x hx,
      fun hx => let ⟨W, hW, hxW, hWS⟩ := h x hx; ⟨W, ⟨hW, hWS⟩, hxW⟩⟩)

theorem const_open (X : TopSpace) (P : Prop) : X.IsOpen (fun _ => P) := by
  by_cases hP : P
  · exact open_congr X.isOpen_univ (fun _ => ⟨fun _ => hP, fun _ => trivial⟩)
  · exact open_congr (X.isOpen_sUnion (fun _ => False) (fun _ h => h.elim))
      (fun _ => ⟨fun ⟨_, h, _⟩ => h.elim, fun h => (hP h).elim⟩)

def cst (X Y : TopSpace) (c : Y.Carrier) : OMA.S_mo_251597.ContinuousMap X Y :=
  ⟨fun _ => c, fun V _ => const_open X (V c)⟩

theorem powLift_pt {X W W' : TopSpace} : ∀ {k : Nat} (fs : Fin k → OMA.S_mo_251597.ContinuousMap W X)
    (gs : Fin k → OMA.S_mo_251597.ContinuousMap W' X) (w : W.Carrier) (w' : W'.Carrier),
    (∀ i, (fs i).toFun w = (gs i).toFun w') →
    (powLift topLexCat (W := W) (X := X) fs).toFun w = (powLift topLexCat (W := W') (X := X) gs).toFun w'
  | 0, _, _, _, _, _ => rfl
  | k + 1, fs, gs, w, w', h => Prod.ext (h ⟨0, by omega⟩)
      (powLift_pt (k := k) _ _ w w' (fun j => h ⟨j.1 + 1, by omega⟩))

variable {T : PointedProtoSig}

theorem alpha_diag_pt (A : ProtoAlg topLexCat T) (i : Fin T.n) (x : A.carrier.Carrier) :
    (A.alpha i).toFun (x, x) = A.zero.toFun PUnit.unit :=
  congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun (A.alpha_diag i)) x

theorem theta_alpha_pt (A : ProtoAlg topLexCat T) (x y : A.carrier.Carrier) :
    A.theta.toFun ((powLift topLexCat (fun i => A.alpha i)).toFun (x, y), y) = x :=
  congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun A.theta_alpha) (x, y)

def satFam (A : ProtoAlg topLexCat T) (x0 : A.carrier.Carrier) :
    Fin T.n → OMA.S_mo_251597.ContinuousMap A.carrier A.carrier := fun i =>
  topLexCat.cat.comp ((topLexCat.prod A.carrier A.carrier).lift
    (topLexCat.cat.id _) (cst A.carrier A.carrier x0)) (A.alpha i)

theorem sat_open {A B : ProtoAlg topLexCat T} (f : ProtoHom topLexCat T A B)
    (U : A.carrier.Carrier → Prop) (hU : A.carrier.IsOpen U) :
    A.carrier.IsOpen (fun a => ∃ x, U x ∧ f.hom.toFun x = f.hom.toFun a) := by
  apply open_of_nbhd
  rintro x0 ⟨u, hu, hfx⟩
  let h : OMA.S_mo_251597.ContinuousMap A.carrier A.carrier :=
    topLexCat.cat.comp ((topLexCat.prod _ _).lift
      (powLift topLexCat (satFam A x0)) (cst A.carrier A.carrier u)) A.theta
  refine ⟨fun y => U (h.toFun y), h.continuous U hU, ?_, ?_⟩
  · have e := powLift_pt (satFam A x0) (fun i => A.alpha i) x0 (u, u)
      (fun i => (alpha_diag_pt A i x0).trans (alpha_diag_pt A i u).symm)
    show U (A.theta.toFun ((powLift topLexCat (satFam A x0)).toFun x0, u))
    rw [e, theta_alpha_pt]
    exact hu
  · intro y hy
    refine ⟨h.toFun y, hy, ?_⟩
    have e1 := congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun f.pres_theta)
      ((powLift topLexCat (satFam A x0)).toFun y, u)
    have e2 := congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun
      (powLift_powMap (L := topLexCat) (satFam A x0) f.hom)) y
    have e3 := powLift_pt (fun i => topLexCat.cat.comp (satFam A x0 i) f.hom) (fun i => B.alpha i)
      y (f.hom.toFun y, f.hom.toFun u)
      (fun i => (congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun (f.pres_alpha i)) (y, x0)).trans
        (by show (B.alpha i).toFun (f.hom.toFun y, f.hom.toFun x0) = _; rw [← hfx]))
    have e4 := theta_alpha_pt B (f.hom.toFun y) (f.hom.toFun u)
    show f.hom.toFun (A.theta.toFun ((powLift topLexCat (satFam A x0)).toFun y, u)) = _
    refine e1.trans ?_
    show B.theta.toFun ((powMap topLexCat f.hom T.n).toFun
      ((powLift topLexCat (satFam A x0)).toFun y), f.hom.toFun u) = _
    exact (congrArg (fun v => B.theta.toFun (v, f.hom.toFun u)) (e2.trans e3)).trans e4

theorem part_3a {A B : ProtoAlg topLexCat T} (f : ProtoHom topLexCat T A B)
    (hq : OMA.S_mo_251597.IsQuotientMap f.hom) : OMA.S_mo_251597.IsOpenMap f.hom := by
  intro U hU
  rw [hq.2]
  exact open_congr (sat_open f U hU) (fun a => Iff.rfl)

theorem part_3b {X Y Z : TopSpace} (e : OMA.S_mo_251597.ContinuousMap X Z)
    (g : OMA.S_mo_251597.ContinuousMap Y Z)
    (hs : OMA.S_mo_251597.IsSurjective e.toFun) (ho : OMA.S_mo_251597.IsOpenMap e) :
    OMA.S_mo_251597.IsQuotientMap e ∧
      OMA.S_mo_251597.IsSurjective (topLexCat.pullback e g).snd.toFun ∧
      OMA.S_mo_251597.IsOpenMap (topLexCat.pullback e g).snd := by
  refine ⟨⟨hs, fun V => ⟨fun hV => e.continuous V hV, fun hpre => open_congr (ho _ hpre)
    (fun z => ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ hx, fun hz => ?_⟩)⟩⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hs z
    exact ⟨x, by rw [hx]; exact hz, hx⟩
  · intro y
    obtain ⟨x, hx⟩ := hs (g.toFun y)
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  · intro U hU
    apply open_of_nbhd
    rintro y ⟨p, hpU, rfl⟩
    obtain ⟨W, hW, hpW, hWU⟩ := hU p hpU
    obtain ⟨U1, V1, hU1, hV1, hp1, hp2, hsub⟩ := hW p.1 hpW
    refine ⟨fun y' => V1 y' ∧ ∃ x', U1 x' ∧ e.toFun x' = g.toFun y',
      Y.isOpen_inter _ _ hV1 (g.continuous _ (ho U1 hU1)), ⟨hp2, p.1.1, hp1, p.2⟩, ?_⟩
    rintro y' ⟨hy1, x', hx1, hx'⟩
    exact ⟨⟨(x', y'), hx'⟩, hWU _ (hsub (x', y') hx1 hy1), rfl⟩

theorem epi_of_surj {X Y Z : TopSpace} (q : OMA.S_mo_251597.ContinuousMap X Y)
    (hq : OMA.S_mo_251597.IsSurjective q.toFun) {φ1 φ2 : OMA.S_mo_251597.ContinuousMap Y Z}
    (h : topLexCat.cat.comp q φ1 = topLexCat.cat.comp q φ2) : φ1 = φ2 :=
  cm_ext fun y => by
    obtain ⟨x, hx⟩ := hq y
    rw [← hx]
    exact congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun h) x

theorem prodMap_os {X1 X2 Y1 Y2 : TopSpace} (e1 : OMA.S_mo_251597.ContinuousMap X1 Y1)
    (e2 : OMA.S_mo_251597.ContinuousMap X2 Y2)
    (s1 : OMA.S_mo_251597.IsSurjective e1.toFun) (o1 : OMA.S_mo_251597.IsOpenMap e1)
    (s2 : OMA.S_mo_251597.IsSurjective e2.toFun) (o2 : OMA.S_mo_251597.IsOpenMap e2) :
    OMA.S_mo_251597.IsSurjective (prodMap topLexCat e1 e2).toFun ∧
      OMA.S_mo_251597.IsOpenMap (prodMap topLexCat e1 e2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y1, y2⟩
    obtain ⟨x1, hx1⟩ := s1 y1
    obtain ⟨x2, hx2⟩ := s2 y2
    exact ⟨(x1, x2), Prod.ext hx1 hx2⟩
  · intro U hU p ⟨x, hxU, hxp⟩
    obtain ⟨U1, V1, hU1, hV1, h1, h2, hsub⟩ := hU x hxU
    refine ⟨fun y => ∃ a, U1 a ∧ e1.toFun a = y, fun y => ∃ b, V1 b ∧ e2.toFun b = y,
      o1 _ hU1, o2 _ hV1, ⟨x.1, h1, congrArg Prod.fst hxp⟩, ⟨x.2, h2, congrArg Prod.snd hxp⟩, ?_⟩
    rintro q ⟨a, ha, hqa⟩ ⟨b, hb, hqb⟩
    exact ⟨(a, b), hsub (a, b) ha hb, Prod.ext hqa hqb⟩

theorem powMap_os {X Y : TopSpace} (e : OMA.S_mo_251597.ContinuousMap X Y)
    (s : OMA.S_mo_251597.IsSurjective e.toFun) (o : OMA.S_mo_251597.IsOpenMap e) :
    ∀ k : Nat, OMA.S_mo_251597.IsSurjective (powMap topLexCat e k).toFun ∧
      OMA.S_mo_251597.IsOpenMap (powMap topLexCat e k)
  | 0 => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ _ => trivial⟩
  | k + 1 => prodMap_os e (powMap topLexCat e k) s o (powMap_os e s o k).1 (powMap_os e s o k).2

theorem cont_of_os {S S' Y : TopSpace} (q : OMA.S_mo_251597.ContinuousMap S' S)
    (hs : OMA.S_mo_251597.IsSurjective q.toFun) (ho : OMA.S_mo_251597.IsOpenMap q)
    (φ : S.Carrier → Y.Carrier)
    (hc : ∀ V, Y.IsOpen V → S'.IsOpen (fun s' => V (φ (q.toFun s')))) :
    ∀ V, Y.IsOpen V → S.IsOpen (fun s => V (φ s)) := fun V hV =>
  open_congr (ho _ (hc V hV)) (fun s => ⟨fun ⟨s', hs', hq⟩ => hq ▸ hs', fun h => by
    obtain ⟨s', hs'⟩ := hs s
    exact ⟨s', by rw [hs']; exact h, hs'⟩⟩)

theorem os_regEpi {A B : ProtoAlg topLexCat T} (e : ProtoHom topLexCat T A B)
    (hs : OMA.S_mo_251597.IsSurjective e.hom.toFun) (ho : OMA.S_mo_251597.IsOpenMap e.hom) :
    IsRegularEpi (ModCat topLexCat T) e := by
  refine ⟨pbAlg e e, pbFst e e, pbSnd e e, phom_ext (topLexCat.pullback e.hom e.hom).comm, ?_⟩
  intro (Z : ProtoAlg topLexCat T) (h : ProtoHom topLexCat T A Z) hh
  have hwd : ∀ a a', e.hom.toFun a = e.hom.toFun a' → h.hom.toFun a = h.hom.toFun a' :=
    fun a a' heq => congrFun (congrArg (fun t => t.hom.toFun) hh)
      (⟨(a, a'), heq⟩ : (topPullbackSpace e.hom e.hom).Carrier)
  let uf : B.carrier.Carrier → Z.carrier.Carrier := fun b => h.hom.toFun (Classical.choose (hs b))
  have huf : ∀ a, uf (e.hom.toFun a) = h.hom.toFun a :=
    fun a => hwd _ _ (Classical.choose_spec (hs (e.hom.toFun a)))
  have hq := (part_3b e.hom e.hom hs ho).1
  let uc : topLexCat.cat.Hom B.carrier Z.carrier := ⟨uf, fun V hV =>
    (hq.2 (fun b => V (uf b))).2 (open_congr (h.hom.continuous V hV)
      (fun a => by show V (h.hom.toFun a) ↔ V (uf (e.hom.toFun a)); rw [huf]))⟩
  have heu : topLexCat.cat.comp e.hom uc = h.hom := cm_ext huf
  have pq := prodMap_os e.hom e.hom hs ho hs ho
  have pw := powMap_os e.hom hs ho
  let U : ProtoHom topLexCat T B Z :=
    { hom := uc
      pres_zero := by
        rw [← e.pres_zero, topLexCat.cat.comp_assoc, heu, h.pres_zero]
      pres_alpha := fun i => by
        apply epi_of_surj (prodMap topLexCat e.hom e.hom) pq.1
        rw [← topLexCat.cat.comp_assoc, ← e.pres_alpha, topLexCat.cat.comp_assoc, heu,
          h.pres_alpha, ← topLexCat.cat.comp_assoc, prodMap_comp, heu]
      pres_theta := by
        apply epi_of_surj (prodMap topLexCat (powMap topLexCat e.hom T.n) e.hom)
          (prodMap_os _ _ (pw T.n).1 (pw T.n).2 hs ho).1
        rw [← topLexCat.cat.comp_assoc, ← e.pres_theta, topLexCat.cat.comp_assoc, heu,
          h.pres_theta, ← topLexCat.cat.comp_assoc, prodMap_comp, powMap_comp, heu]
      pres_extra := fun op => by
        apply epi_of_surj (powMap topLexCat e.hom (T.arity op)) (pw _).1
        rw [← topLexCat.cat.comp_assoc, ← e.pres_extra, topLexCat.cat.comp_assoc, heu,
          h.pres_extra, ← topLexCat.cat.comp_assoc, powMap_comp, heu] }
  refine ⟨U, phom_ext heu, fun u' hu' => phom_ext ?_⟩
  apply epi_of_surj e.hom hs
  rw [heu]
  exact congrArg ProtoHom.hom hu'

section img
variable {A B : ProtoAlg topLexCat T} (f : ProtoHom topLexCat T A B)

def imgSp : TopSpace where
  Carrier := { b : B.carrier.Carrier // ∃ a, f.hom.toFun a = b }
  IsOpen := fun V => A.carrier.IsOpen (fun a => V ⟨f.hom.toFun a, a, rfl⟩)
  isOpen_univ := A.carrier.isOpen_univ
  isOpen_inter := fun _ _ hU hV => A.carrier.isOpen_inter _ _ hU hV
  isOpen_sUnion := fun S hS => open_congr
    (A.carrier.isOpen_sUnion (fun W => ∃ V, S V ∧ W = fun a => V ⟨f.hom.toFun a, a, rfl⟩)
      (fun W ⟨V, hV, hW⟩ => hW ▸ hS V hV))
    (fun a => ⟨fun ⟨W, ⟨V, hV, hW⟩, ha⟩ => ⟨V, hV, by subst hW; exact ha⟩,
      fun ⟨V, hV, ha⟩ => ⟨_, ⟨V, hV, rfl⟩, ha⟩⟩)

def eC : topLexCat.cat.Hom A.carrier (imgSp f) := ⟨fun a => ⟨f.hom.toFun a, a, rfl⟩, fun _ hV => hV⟩

def mC : topLexCat.cat.Hom (imgSp f) B.carrier := ⟨Subtype.val, fun V hV => f.hom.continuous V hV⟩

theorem eC_mC : topLexCat.cat.comp (eC f) (mC f) = f.hom := cm_ext fun _ => rfl

theorem eC_surj : OMA.S_mo_251597.IsSurjective (eC f).toFun := by
  rintro ⟨b, a, rfl⟩
  exact ⟨a, rfl⟩

theorem eC_open : OMA.S_mo_251597.IsOpenMap (eC f) := by
  intro U hU
  show A.carrier.IsOpen (fun a => ∃ x, U x ∧ (eC f).toFun x = (eC f).toFun a)
  exact open_congr (sat_open f U hU) (fun a => ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, Subtype.ext h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, congrArg Subtype.val h⟩⟩)

def coreSt {S S' : TopSpace} (q : topLexCat.cat.Hom S' S)
    (hs : OMA.S_mo_251597.IsSurjective q.toFun) (ho : OMA.S_mo_251597.IsOpenMap q)
    (ψ : topLexCat.cat.Hom S' A.carrier) (φ : topLexCat.cat.Hom S B.carrier)
    (hc : ∀ s', f.hom.toFun (ψ.toFun s') = φ.toFun (q.toFun s')) :
    topLexCat.cat.Hom S (imgSp f) :=
  ⟨fun s => ⟨φ.toFun s, by
      obtain ⟨s', hs'⟩ := hs s
      exact ⟨ψ.toFun s', by rw [hc, hs']⟩⟩,
    cont_of_os q hs ho _ (fun V hV => open_congr (ψ.continuous _ hV) (fun s' =>
      Iff.of_eq (congrArg V (Subtype.ext (hc s')))))⟩

theorem powMap_eCmC (k : Nat) (v : (powObj topLexCat A.carrier k).Carrier) :
    (powMap topLexCat (mC f) k).toFun ((powMap topLexCat (eC f) k).toFun v) =
      (powMap topLexCat f.hom k).toFun v := by
  have := powMap_comp (L := topLexCat) (eC f) (mC f) k
  rw [eC_mC] at this
  exact congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun this) v

theorem pq_os : OMA.S_mo_251597.IsSurjective (prodMap topLexCat (eC f) (eC f)).toFun ∧
    OMA.S_mo_251597.IsOpenMap (prodMap topLexCat (eC f) (eC f)) :=
  prodMap_os _ _ (eC_surj f) (eC_open f) (eC_surj f) (eC_open f)

theorem pt_os : OMA.S_mo_251597.IsSurjective
      (prodMap topLexCat (powMap topLexCat (eC f) T.n) (eC f)).toFun ∧
    OMA.S_mo_251597.IsOpenMap (prodMap topLexCat (powMap topLexCat (eC f) T.n) (eC f)) :=
  prodMap_os _ _ (powMap_os _ (eC_surj f) (eC_open f) T.n).1
    (powMap_os _ (eC_surj f) (eC_open f) T.n).2 (eC_surj f) (eC_open f)

def imgZero : topLexCat.cat.Hom topLexCat.term.obj (imgSp f) :=
  ⟨fun t => ⟨B.zero.toFun t, A.zero.toFun t,
    congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun f.pres_zero) t⟩, fun _ _ => trivial⟩

def imgAlpha (i : Fin T.n) : topLexCat.cat.Hom (topLexCat.prod (imgSp f) (imgSp f)).obj (imgSp f) :=
  coreSt f (prodMap topLexCat (eC f) (eC f)) (pq_os f).1 (pq_os f).2 (A.alpha i)
    (topLexCat.cat.comp (prodMap topLexCat (mC f) (mC f)) (B.alpha i))
    (fun s' => congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun (f.pres_alpha i)) s')

def imgTheta : topLexCat.cat.Hom (topLexCat.prod (powObj topLexCat (imgSp f) T.n) (imgSp f)).obj
    (imgSp f) :=
  coreSt f (prodMap topLexCat (powMap topLexCat (eC f) T.n) (eC f)) (pt_os f).1 (pt_os f).2 A.theta
    (topLexCat.cat.comp (prodMap topLexCat (powMap topLexCat (mC f) T.n) (mC f)) B.theta)
    (fun s' => (congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun f.pres_theta) s').trans
      (congrArg (fun v => B.theta.toFun (v, f.hom.toFun s'.2)) (powMap_eCmC f T.n s'.1).symm))

def imgExtra (op : T.Op) : topLexCat.cat.Hom (powObj topLexCat (imgSp f) (T.arity op)) (imgSp f) :=
  coreSt f (powMap topLexCat (eC f) (T.arity op)) (powMap_os _ (eC_surj f) (eC_open f) _).1
    (powMap_os _ (eC_surj f) (eC_open f) _).2 (A.extra op)
    (topLexCat.cat.comp (powMap topLexCat (mC f) (T.arity op)) (B.extra op))
    (fun s' => (congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun (f.pres_extra op)) s').trans
      (congrArg (fun v => (B.extra op).toFun v) (powMap_eCmC f _ s').symm))

def imgAlg : ProtoAlg topLexCat T where
  carrier := imgSp f
  zero := imgZero f
  alpha := imgAlpha f
  theta := imgTheta f
  extra := imgExtra f
  alpha_diag := fun i => cm_ext fun c => Subtype.ext (alpha_diag_pt B i c.1)
  theta_alpha := cm_ext fun p => Subtype.ext (by
    have e2 := congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun
      (powLift_powMap (L := topLexCat) (fun i => imgAlpha f i) (mC f))) p
    have e3 := powLift_pt (fun i => topLexCat.cat.comp (imgAlpha f i) (mC f)) (fun i => B.alpha i)
      p (p.1.1, p.2.1) (fun i => rfl)
    exact (congrArg (fun v => B.theta.toFun (v, p.2.1)) (e2.trans e3)).trans
      (theta_alpha_pt B p.1.1 p.2.1))
  extra_zero := fun op => cm_ext fun t => Subtype.ext (by
    have e2 := congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun
      (powLift_powMap (L := topLexCat) (fun _ : Fin (T.arity op) => imgZero f) (mC f))) t
    have e3 := powLift_pt (fun _ : Fin (T.arity op) => topLexCat.cat.comp (imgZero f) (mC f))
      (fun _ => B.zero) t t (fun i => rfl)
    exact (congrArg (fun v => (B.extra op).toFun v) (e2.trans e3)).trans
      (congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun (B.extra_zero op)) t))

def eH : ProtoHom topLexCat T A (imgAlg f) where
  hom := eC f
  pres_zero := cm_ext fun t => Subtype.ext
    (congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun f.pres_zero) t)
  pres_alpha := fun i => cm_ext fun p => Subtype.ext
    (congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun (f.pres_alpha i)) p)
  pres_theta := cm_ext fun p => Subtype.ext
    ((congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun f.pres_theta) p).trans
      (congrArg (fun v => B.theta.toFun (v, f.hom.toFun p.2)) (powMap_eCmC f T.n p.1).symm))
  pres_extra := fun op => cm_ext fun p => Subtype.ext
    ((congrFun (congrArg OMA.S_mo_251597.ContinuousMap.toFun (f.pres_extra op)) p).trans
      (congrArg (fun v => (B.extra op).toFun v) (powMap_eCmC f _ p).symm))

def mH : ProtoHom topLexCat T (imgAlg f) B where
  hom := mC f
  pres_zero := cm_ext fun _ => rfl
  pres_alpha := fun _ => cm_ext fun _ => rfl
  pres_theta := cm_ext fun _ => rfl
  pres_extra := fun _ => cm_ext fun _ => rfl

end img

theorem part_3c :
    ∃ (ML : LexCat.{1, 0}), ML.cat = ModCat topLexCat T ∧ IsHomological ML :=
  part_two topLexCat T
    (fun e => OMA.S_mo_251597.IsSurjective e.toFun ∧ OMA.S_mo_251597.IsOpenMap e)
    (fun e g ⟨hs, ho⟩ => (part_3b e g hs ho).2)
    (fun e ⟨hs, ho⟩ => os_regEpi e hs ho)
    (fun f => ⟨imgAlg f, eH f, mH f, phom_ext (cm_ext fun _ => rfl), ⟨eC_surj f, eC_open f⟩,
      fun _ _ h => phom_ext (cm_ext fun z => Subtype.ext
        (congrFun (congrArg (fun t => t.hom.toFun) h) z))⟩)

end top

section wit

abbrev indisc (α : Type) : TopSpace where
  Carrier := α
  IsOpen := fun U => ∀ x y, U x → U y
  isOpen_univ := fun _ _ _ => trivial
  isOpen_inter := fun _ _ hU hV x y h => ⟨hU x y h.1, hV x y h.2⟩
  isOpen_sUnion := fun _ hS x y ⟨U, hSU, hx⟩ => ⟨U, hSU, hS U hSU x y hx⟩

def toIndisc (S : TopSpace) {α : Type} (φ : S.Carrier → α) :
    OMA.S_mo_251597.ContinuousMap S (indisc α) :=
  ⟨φ, fun V hV => by
    by_cases h : ∃ s, V (φ s)
    · obtain ⟨s0, h0⟩ := h
      exact open_congr S.isOpen_univ (fun s => ⟨fun _ => hV _ _ h0, fun _ => trivial⟩)
    · exact open_congr (const_open S False) (fun s => ⟨False.elim, fun hs => h ⟨s, hs⟩⟩)⟩

abbrev spA : TopSpace where
  Carrier := Fin 4
  IsOpen := fun U => (U 1 → U 0 ∧ U 2 ∧ U 3) ∧ (U 3 → U 0 ∧ U 1 ∧ U 2) ∧ (U 0 ↔ U 2)
  isOpen_univ := ⟨fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩,
    Iff.rfl⟩
  isOpen_inter := fun U V hU hV => by
    obtain ⟨a1, a2, a3⟩ := hU
    obtain ⟨b1, b2, b3⟩ := hV
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> tauto
  isOpen_sUnion := fun S hS =>
    ⟨fun ⟨U, hSU, h1⟩ => let ⟨a, b, c⟩ := (hS U hSU).1 h1; ⟨⟨U, hSU, a⟩, ⟨U, hSU, b⟩, ⟨U, hSU, c⟩⟩,
     fun ⟨U, hSU, h1⟩ => let ⟨a, b, c⟩ := (hS U hSU).2.1 h1;
      ⟨⟨U, hSU, a⟩, ⟨U, hSU, b⟩, ⟨U, hSU, c⟩⟩,
     ⟨fun ⟨U, hSU, h0⟩ => ⟨U, hSU, (hS U hSU).2.2.1 h0⟩,
      fun ⟨U, hSU, h2⟩ => ⟨U, hSU, (hS U hSU).2.2.2 h2⟩⟩⟩

def qf : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def gf : Fin 2 → Fin 3 := ![1, 2]

theorem qg_a : ∀ a : Fin 4, ∀ c : Fin 2, qf a = gf c → c = 0 → (a = 0 ∨ a = 2) := by decide
theorem qg_b : ∀ a : Fin 4, ∀ c : Fin 2, qf a = gf c → (a = 0 ∨ a = 2) → c = 0 := by decide

theorem part_4a : ∃ (A B C : TopSpace) (q : OMA.S_mo_251597.ContinuousMap A B)
    (g : OMA.S_mo_251597.ContinuousMap C B),
    OMA.S_mo_251597.IsQuotientMap q ∧
      ¬ OMA.S_mo_251597.IsQuotientMap (topLexCat.pullback q g).snd := by
  refine ⟨spA, indisc (Fin 3), indisc (Fin 2), toIndisc spA qf, toIndisc (indisc (Fin 2)) gf,
    ⟨?_, fun V => ⟨fun hV => (toIndisc spA qf).continuous V hV, fun h => ?_⟩⟩, ?_⟩
  · intro y
    show ∃ x : Fin 4, qf x = y
    revert y
    decide
  · obtain ⟨h1, h3, h02⟩ := h
    change (V 0 → V 0 ∧ V 1 ∧ V 2) at h1
    change (V 2 → V 0 ∧ V 0 ∧ V 1) at h3
    change (V 0 ↔ V 1) at h02
    intro x y hx
    have hall : ∀ z : Fin 3, V z := by
      have h0 : V 0 := by
        revert hx
        show V x → V 0
        fin_cases x
        · exact id
        · exact fun h => h02.2 h
        · exact fun h => (h3 h).1
      intro z
      fin_cases z
      · exact h0
      · exact (h1 h0).2.1
      · exact (h1 h0).2.2
    exact hall y
  · rintro ⟨_, h⟩
    have hV := (h (fun c => c = 0)).2 (by
      intro p hp
      refine ⟨fun r => r.1 = 0 ∨ r.1 = 2, ?_, qg_a p.1.1 p.1.2 p.2 hp, ?_⟩
      · intro r hr
        exact ⟨fun a => a = 0 ∨ a = 2, fun _ => True,
          (by refine ⟨?_, ?_, ?_⟩ <;> decide), (indisc (Fin 2)).isOpen_univ, hr, trivial,
          fun _ hq _ => hq⟩
      · intro y hy
        exact qg_b y.1.1 y.1.2 y.2 hy)
    exact absurd (hV (0 : Fin 2) (1 : Fin 2) rfl) (by decide)

abbrev spM : TopSpace where
  Carrier := Fin 3
  IsOpen := fun U => U 2 → U 0 ∧ U 1
  isOpen_univ := fun _ => ⟨trivial, trivial⟩
  isOpen_inter := fun _ _ hU hV h => ⟨⟨(hU h.1).1, (hV h.2).1⟩, ⟨(hU h.1).2, (hV h.2).2⟩⟩
  isOpen_sUnion := fun _ hS ⟨U, hSU, h2⟩ => ⟨⟨U, hSU, (hS U hSU h2).1⟩, ⟨U, hSU, (hS U hSU h2).2⟩⟩

abbrev spN : TopSpace where
  Carrier := Fin 2
  IsOpen := fun U => U 1 → U 0
  isOpen_univ := fun _ => trivial
  isOpen_inter := fun _ _ hU hV h => ⟨hU h.1, hV h.2⟩
  isOpen_sUnion := fun _ hS ⟨U, hSU, h1⟩ => ⟨U, hSU, hS U hSU h1⟩

theorem max2_3 : ∀ x : Fin 3, max 2 x = 2 ∧ max x 2 = 2 := by decide
theorem max1_2 : ∀ x : Fin 2, max 1 x = 1 ∧ max x 1 = 1 := by decide

def mulM : OMA.S_mo_251597.ContinuousMap (topProd spM spM) spM :=
  ⟨fun p => max (p.1 : Fin 3) (p.2 : Fin 3), fun V hV p hp => by
    have hall : V (2 : Fin 3) → ∀ z : Fin 3, V z := fun h2 z => by
      have := hV h2
      fin_cases z
      · exact this.1
      · exact this.2
      · exact h2
    refine ⟨fun x : Fin 3 => x = p.1 ∨ (p.1 : Fin 3) = 2, fun x : Fin 3 => x = p.2 ∨ (p.2 : Fin 3) = 2,
      fun h => ?_, fun h => ?_, Or.inl rfl, Or.inl rfl, ?_⟩
    · rcases h with h | h
      · exact ⟨Or.inr h.symm, Or.inr h.symm⟩
      · exact ⟨Or.inr h, Or.inr h⟩
    · rcases h with h | h
      · exact ⟨Or.inr h.symm, Or.inr h.symm⟩
      · exact ⟨Or.inr h, Or.inr h⟩
    · rintro ⟨a, b⟩ ha hb
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · have : (a, b) = p := Prod.ext ha hb
          rw [this]
          exact hp
        · have hp2 : V (2 : Fin 3) := by
            have := hp
            change V (max (p.1 : Fin 3) (p.2 : Fin 3)) at this
            rw [hb, (max2_3 _).2] at this
            exact this
          exact hall hp2 _
      · have hp2 : V (2 : Fin 3) := by
          have := hp
          change V (max (p.1 : Fin 3) (p.2 : Fin 3)) at this
          rw [ha, (max2_3 _).1] at this
          exact this
        exact hall hp2 _⟩

def mulN : OMA.S_mo_251597.ContinuousMap (topProd spN spN) spN :=
  ⟨fun p => max (p.1 : Fin 2) (p.2 : Fin 2), fun V hV p hp => by
    have hall : V (1 : Fin 2) → ∀ z : Fin 2, V z := fun h1 z => by
      fin_cases z
      · exact hV h1
      · exact h1
    refine ⟨fun x : Fin 2 => x = p.1 ∨ (p.1 : Fin 2) = 1, fun x : Fin 2 => x = p.2 ∨ (p.2 : Fin 2) = 1,
      fun h => ?_, fun h => ?_, Or.inl rfl, Or.inl rfl, ?_⟩
    · rcases h with h | h
      · exact Or.inr h.symm
      · exact Or.inr h
    · rcases h with h | h
      · exact Or.inr h.symm
      · exact Or.inr h
    · rintro ⟨a, b⟩ ha hb
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · have : (a, b) = p := Prod.ext ha hb
          rw [this]
          exact hp
        · have hp2 : V (1 : Fin 2) := by
            have := hp
            change V (max (p.1 : Fin 2) (p.2 : Fin 2)) at this
            rw [hb, (max1_2 _).2] at this
            exact this
          exact hall hp2 _
      · have hp2 : V (1 : Fin 2) := by
          have := hp
          change V (max (p.1 : Fin 2) (p.2 : Fin 2)) at this
          rw [ha, (max1_2 _).1] at this
          exact this
        exact hall hp2 _⟩

def monM : TopMonoid where
  space := spM
  one := (0 : Fin 3)
  mul := mulM
  one_mul := fun x => by
    revert x
    show ∀ x : Fin 3, max 0 x = x
    decide
  mul_one := fun x => by
    revert x
    show ∀ x : Fin 3, max x 0 = x
    decide
  mul_assoc := fun x y z => by
    revert x y z
    show ∀ x y z : Fin 3, max (max x y) z = max x (max y z)
    decide

def monN : TopMonoid where
  space := spN
  one := (0 : Fin 2)
  mul := mulN
  one_mul := fun x => by
    revert x
    show ∀ x : Fin 2, max 0 x = x
    decide
  mul_one := fun x => by
    revert x
    show ∀ x : Fin 2, max x 0 = x
    decide
  mul_assoc := fun x y z => by
    revert x y z
    show ∀ x y z : Fin 2, max (max x y) z = max x (max y z)
    decide

def fM : Fin 3 → Fin 2 := ![0, 1, 1]

def homMN : TopMonoidHom monM monN where
  map := ⟨fM, fun V hV h2 => ⟨hV h2, h2⟩⟩
  pres_one := rfl
  pres_mul := fun x y => by
    revert x y
    show ∀ x y : Fin 3, fM (max x y) = max (fM x) (fM y)
    decide

theorem part_4b : ∃ (M N : TopMonoid) (f : TopMonoidHom M N),
    OMA.S_mo_251597.IsQuotientMap f.map ∧ ¬ OMA.S_mo_251597.IsOpenMap f.map := by
  refine ⟨monM, monN, homMN, ⟨?_, fun V => ⟨fun hV => homMN.map.continuous V hV,
    fun h h1 => (h h1).1⟩⟩, ?_⟩
  · intro y
    revert y
    show ∀ y : Fin 2, ∃ x : Fin 3, fM x = y
    decide
  · intro h
    have := h (fun x : Fin 3 => x = 1) (fun h2 => absurd h2 (by decide))
    change (∃ x : Fin 3, x = 1 ∧ fM x = 1) → (∃ x : Fin 3, x = 1 ∧ fM x = 0) at this
    obtain ⟨x, hx, hfx⟩ := this ⟨1, rfl, rfl⟩
    subst hx
    exact absurd hfx (by decide)

def sig1 : PointedProtoSig := ⟨1, le_refl 1, Empty, fun _ => 0⟩
def sig2 : PointedProtoSig := ⟨2, by omega, Empty, fun _ => 0⟩

def alg1 : ProtoAlg topLexCat sig1 where
  carrier := indisc Bool
  zero := toIndisc _ (fun _ => false)
  alpha := fun _ => toIndisc _ (fun p : Bool × Bool => xor p.1 p.2)
  theta := toIndisc _ (fun p : (Bool × PUnit) × Bool => xor p.1.1 p.2)
  extra := fun op => op.elim
  alpha_diag := fun _ => cm_ext fun x => by
    show xor (x : Bool) x = false
    cases (x : Bool) <;> rfl
  theta_alpha := cm_ext fun p => by
    show xor (xor (p : Bool × Bool).1 p.2) p.2 = p.1
    cases (p : Bool × Bool).1 <;> cases (p : Bool × Bool).2 <;> rfl
  extra_zero := fun op => op.elim

def alg2 : ProtoAlg topLexCat sig2 where
  carrier := indisc Bool
  zero := toIndisc _ (fun _ => false)
  alpha := fun i => toIndisc _ (fun p : Bool × Bool =>
    if i.val = 0 then xor p.1 p.2 else (p.1 && !p.2))
  theta := toIndisc _ (fun p : (Bool × (Bool × PUnit)) × Bool => xor p.1.1 p.2)
  extra := fun op => op.elim
  alpha_diag := fun i => cm_ext fun x => by
    show (if i.val = 0 then xor (x : Bool) x else ((x : Bool) && !x)) = false
    split <;> cases (x : Bool) <;> rfl
  theta_alpha := cm_ext fun p => by
    show xor (if (0 : Nat) = 0 then xor (p : Bool × Bool).1 p.2 else (p.1 && !p.2)) p.2 = p.1
    cases (p : Bool × Bool).1 <;> cases (p : Bool × Bool).2 <;> rfl
  extra_zero := fun op => op.elim

theorem part_4c1 : ∃ (T1 : PointedProtoSig) (A1 : ProtoAlg topLexCat T1),
    T1.n = 1 ∧ ∃ x y : A1.carrier.Carrier, x ≠ y :=
  ⟨sig1, alg1, rfl, (true : Bool), (false : Bool), Bool.noConfusion⟩

theorem part_4c2 : ∃ (T2 : PointedProtoSig) (A2 : ProtoAlg topLexCat T2) (hn2 : T2.n = 2),
    ∃ (p : (topProd A2.carrier A2.carrier).Carrier),
      (A2.alpha ⟨0, by omega⟩).toFun p ≠ (A2.alpha ⟨1, by omega⟩).toFun p :=
  ⟨sig2, alg2, rfl, ((false : Bool), (true : Bool)), Bool.noConfusion⟩

end wit

end X155Mo251597

theorem OMA.solution : type_of% @OMA.S_mo_251597.main :=
  ⟨X155Mo251597.part_one, fun L T E hE hEreg hfact => X155Mo251597.part_two L T E hE hEreg hfact,
    fun _ => ⟨fun f hq => X155Mo251597.part_3a f hq,
      fun e g hs ho => X155Mo251597.part_3b e g hs ho, X155Mo251597.part_3c⟩,
    X155Mo251597.part_4a, X155Mo251597.part_4b, X155Mo251597.part_4c1, X155Mo251597.part_4c2⟩
