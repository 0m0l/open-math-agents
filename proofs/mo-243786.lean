import OMAStatements.S_mo_243786
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_243786

namespace OMA.P243786

def semiringOf {X : Type} (R : CommSemiringOn X) : CommSemiring X where
  add := R.add
  zero := R.zero
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => by show R.add a R.zero = a; rw [R.add_comm]; exact R.zero_add a
  add_comm := R.add_comm
  nsmul := @nsmulRec X ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => by show R.mul a R.one = a; rw [R.mul_comm]; exact R.one_mul a
  mul_comm := R.mul_comm
  zero_mul := R.zero_mul
  mul_zero := fun a => by show R.mul a R.zero = R.zero; rw [R.mul_comm]; exact R.zero_mul a
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

def ringOf {Y : Type} (S : CommRingOn Y) : CommRing Y :=
  { semiringOf S.toCommSemiringOn with
    neg := S.neg
    zsmul := @zsmulRec Y ⟨S.zero⟩ ⟨S.add⟩ ⟨S.neg⟩ (@nsmulRec Y ⟨S.zero⟩ ⟨S.add⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := S.add_left_neg }

theorem hom_ext {X Y : Type} {R : CommSemiringOn X} {S : CommSemiringOn Y}
    (f g : SemiringHom R S) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

def toRingHom {X Y : Type} {R : CommSemiringOn X} {S : CommSemiringOn Y} (f : SemiringHom R S) :
    letI := semiringOf R; letI := semiringOf S; X →+* Y :=
  letI := semiringOf R; letI := semiringOf S
  { toFun := f.toFun, map_one' := f.map_one, map_mul' := f.map_mul, map_zero' := f.map_zero,
    map_add' := f.map_add }

theorem part4 : (∀ (X : Type) (R : CommSemiringOn X),
        ∃ f : SemiringHom natRig R, ∀ f' : SemiringHom natRig R, f' = f) ∧
     (∀ (Y : Type) (S : CommRingOn Y),
        ∃ f : SemiringHom intRing.toCommSemiringOn S.toCommSemiringOn,
          ∀ f' : SemiringHom intRing.toCommSemiringOn S.toCommSemiringOn, f' = f) := by
  constructor
  · intro X R
    letI := semiringOf R
    refine ⟨⟨fun n => (n : X), Nat.cast_zero, Nat.cast_one, fun a b => Nat.cast_add a b,
      fun a b => Nat.cast_mul a b⟩, fun f' => hom_ext _ _ (fun n => ?_)⟩
    let g : ℕ →+* X :=
      RingHom.mk (MonoidHom.mk (OneHom.mk f'.toFun f'.map_one) f'.map_mul) f'.map_zero f'.map_add
    exact RingHom.congr_fun (RingHom.eq_natCast' g) n
  · intro Y S
    letI := ringOf S
    refine ⟨⟨fun n => (n : Y), Int.cast_zero, Int.cast_one, fun a b => Int.cast_add a b,
      fun a b => Int.cast_mul a b⟩, fun f' => hom_ext _ _ (fun n => ?_)⟩
    let g : ℤ →+* Y :=
      RingHom.mk (MonoidHom.mk (OneHom.mk f'.toFun f'.map_one) f'.map_mul) f'.map_zero f'.map_add
    exact RingHom.congr_fun (RingHom.eq_intCast' g) n


section Groth
variable {X : Type} (R : CommSemiringOn X)

def grel (p q : X × X) : Prop := ∃ k : X, R.add (R.add p.1 q.2) k = R.add (R.add p.2 q.1) k

def gsetoid : Setoid (X × X) where
  r := grel R
  iseqv := by
    letI := semiringOf R
    refine ⟨fun p => ⟨0, by show p.1 + p.2 + 0 = p.2 + p.1 + 0; ring⟩, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨k, hk⟩
      change a + d + k = b + c + k at hk
      exact ⟨k, by show c + b + k = d + a + k; calc
        c + b + k = b + c + k := by ring
        _ = a + d + k := hk.symm
        _ = d + a + k := by ring⟩
    · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ ⟨k, hk⟩ ⟨l, hl⟩
      change a + d + k = b + c + k at hk
      change c + f + l = d + e + l at hl
      refine ⟨c + d + k + l, ?_⟩
      show a + f + (c + d + k + l) = b + e + (c + d + k + l)
      calc a + f + (c + d + k + l) = (a + d + k) + (c + f + l) := by ring
        _ = (b + c + k) + (d + e + l) := by rw [hk, hl]
        _ = b + e + (c + d + k + l) := by ring

abbrev GK := Quotient (gsetoid R)

def gmk (a b : X) : GK R := Quotient.mk (gsetoid R) (a, b)

theorem gmk_eq (a b c d : X) (h : ∃ k, R.add (R.add a d) k = R.add (R.add b c) k) :
    gmk R a b = gmk R c d := Quotient.sound h

def gadd : GK R → GK R → GK R :=
  Quotient.lift₂ (fun p q => gmk R (R.add p.1 q.1) (R.add p.2 q.2)) (by
    letI := semiringOf R
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k, hk⟩ ⟨l, hl⟩
    change a + b' + k = b + a' + k at hk
    change c + d' + l = d + c' + l at hl
    apply gmk_eq
    refine ⟨k + l, ?_⟩
    show a + c + (b' + d') + (k + l) = b + d + (a' + c') + (k + l)
    calc a + c + (b' + d') + (k + l) = (a + b' + k) + (c + d' + l) := by ring
      _ = (b + a' + k) + (d + c' + l) := by rw [hk, hl]
      _ = b + d + (a' + c') + (k + l) := by ring)

theorem mul_resp {a b a' b' c d c' d' : X} (h1 : grel R (a, b) (a', b'))
    (h2 : grel R (c, d) (c', d')) :
    grel R (R.add (R.mul a c) (R.mul b d), R.add (R.mul a d) (R.mul b c))
      (R.add (R.mul a' c') (R.mul b' d'), R.add (R.mul a' d') (R.mul b' c')) := by
  letI := semiringOf R
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  change a + b' + k = b + a' + k at hk
  change c + d' + l = d + c' + l at hl
  apply (gsetoid R).iseqv.trans (y := (a' * c + b' * d, a' * d + b' * c))
  · refine ⟨k * (c + d), ?_⟩
    show a * c + b * d + (a' * d + b' * c) + k * (c + d) = a * d + b * c + (a' * c + b' * d) + k * (c + d)
    calc _ = c * (a + b' + k) + d * (b + a' + k) := by ring
      _ = c * (b + a' + k) + d * (a + b' + k) := by rw [hk]
      _ = _ := by ring
  · refine ⟨l * (a' + b'), ?_⟩
    show a' * c + b' * d + (a' * d' + b' * c') + l * (a' + b') =
      a' * d + b' * c + (a' * c' + b' * d') + l * (a' + b')
    calc _ = a' * (c + d' + l) + b' * (d + c' + l) := by ring
      _ = a' * (d + c' + l) + b' * (c + d' + l) := by rw [hl]
      _ = _ := by ring

def gmul : GK R → GK R → GK R :=
  Quotient.lift₂ (fun p q => gmk R (R.add (R.mul p.1 q.1) (R.mul p.2 q.2))
    (R.add (R.mul p.1 q.2) (R.mul p.2 q.1))) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ h1 h2
    exact Quotient.sound (mul_resp R h1 h2))

def gneg : GK R → GK R :=
  Quotient.lift (fun p => gmk R p.2 p.1) (by
    letI := semiringOf R
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k, hk⟩
    change a + b' + k = b + a' + k at hk
    apply gmk_eq
    refine ⟨k, ?_⟩
    show b + a' + k = a + b' + k
    exact hk.symm)

theorem gind {P : GK R → Prop} (h : ∀ a b, P (gmk R a b)) : ∀ x, P x := by
  intro x; induction x using Quotient.ind with
  | _ p => exact h p.1 p.2

def gring : CommRingOn (GK R) where
  zero := gmk R R.zero R.zero
  one := gmk R R.one R.zero
  add := gadd R
  mul := gmul R
  neg := gneg R
  add_assoc := by
    letI := semiringOf R
    refine gind R (fun a b => gind R (fun c d => gind R (fun e f => ?_)))
    exact gmk_eq R _ _ _ _ ⟨0, by show a + c + e + (b + (d + f)) + 0 = b + d + f + (a + (c + e)) + 0; ring⟩
  zero_add := by
    letI := semiringOf R
    refine gind R (fun a b => ?_)
    exact gmk_eq R _ _ _ _ ⟨0, by show 0 + a + b + 0 = 0 + b + a + 0; ring⟩
  add_comm := by
    letI := semiringOf R
    refine gind R (fun a b => gind R (fun c d => ?_))
    exact gmk_eq R _ _ _ _ ⟨0, by show a + c + (d + b) + 0 = b + d + (c + a) + 0; ring⟩
  mul_assoc := by
    letI := semiringOf R
    refine gind R (fun a b => gind R (fun c d => gind R (fun e f => ?_)))
    exact gmk_eq R _ _ _ _ ⟨0, by
      show (a * c + b * d) * e + (a * d + b * c) * f + (a * (c * f + d * e) + b * (c * e + d * f)) + 0
        = (a * c + b * d) * f + (a * d + b * c) * e + (a * (c * e + d * f) + b * (c * f + d * e)) + 0
      ring⟩
  one_mul := by
    letI := semiringOf R
    refine gind R (fun a b => ?_)
    exact gmk_eq R _ _ _ _ ⟨0, by show 1 * a + 0 * b + b + 0 = 1 * b + 0 * a + a + 0; ring⟩
  mul_comm := by
    letI := semiringOf R
    refine gind R (fun a b => gind R (fun c d => ?_))
    exact gmk_eq R _ _ _ _ ⟨0, by
      show a * c + b * d + (c * b + d * a) + 0 = a * d + b * c + (c * a + d * b) + 0; ring⟩
  zero_mul := by
    letI := semiringOf R
    refine gind R (fun a b => ?_)
    exact gmk_eq R _ _ _ _ ⟨0, by show 0 * a + 0 * b + 0 + 0 = 0 * b + 0 * a + 0 + 0; ring⟩
  left_distrib := by
    letI := semiringOf R
    refine gind R (fun a b => gind R (fun c d => gind R (fun e f => ?_)))
    exact gmk_eq R _ _ _ _ ⟨0, by
      show a * (c + e) + b * (d + f) + (a * d + b * c + (a * f + b * e)) + 0 =
        a * (d + f) + b * (c + e) + (a * c + b * d + (a * e + b * f)) + 0
      ring⟩
  add_left_neg := by
    letI := semiringOf R
    refine gind R (fun a b => ?_)
    exact gmk_eq R _ _ _ _ ⟨0, by show b + a + 0 + 0 = a + b + 0 + 0; ring⟩

def gι : SemiringHom R (gring R).toCommSemiringOn where
  toFun := fun x => gmk R x R.zero
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => by
    letI := semiringOf R
    exact gmk_eq R _ _ _ _ ⟨0, by show a + b + (0 + 0) + 0 = 0 + (a + b) + 0; ring⟩
  map_mul := fun a b => by
    letI := semiringOf R
    exact gmk_eq R _ _ _ _ ⟨0, by show a * b + (a * 0 + 0 * b) + 0 = 0 + (a * b + 0 * 0) + 0; ring⟩

theorem neg_hom {Y Z : Type} (S : CommRingOn Y) (T : CommRingOn Z)
    (g : SemiringHom S.toCommSemiringOn T.toCommSemiringOn) (y : Y) :
    g.toFun (S.neg y) = T.neg (g.toFun y) := by
  letI := ringOf T
  have h1 := g.map_add (S.neg y) y
  rw [S.add_left_neg, g.map_zero] at h1
  change 0 = g.toFun (S.neg y) + g.toFun y at h1
  show g.toFun (S.neg y) = - g.toFun y
  linear_combination -h1

theorem part3 : ∀ (X : Type) (R : CommSemiringOn X),
      ∃ (K : Type) (KR : CommRingOn K) (ι : SemiringHom R KR.toCommSemiringOn),
        ∀ (Y : Type) (S : CommRingOn Y) (f : SemiringHom R S.toCommSemiringOn),
          ∃ (g : SemiringHom KR.toCommSemiringOn S.toCommSemiringOn),
            (∀ x : X, g.toFun (ι.toFun x) = f.toFun x) ∧
            (∀ g' : SemiringHom KR.toCommSemiringOn S.toCommSemiringOn,
              (∀ x : X, g'.toFun (ι.toFun x) = f.toFun x) → g' = g) := by
  intro X R
  refine ⟨GK R, gring R, gι R, fun Y S f => ?_⟩
  letI := ringOf S
  letI := semiringOf R
  have fadd : ∀ a b, f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add
  have fmul : ∀ a b, f.toFun (a * b) = f.toFun a * f.toFun b := f.map_mul
  have f0 : f.toFun 0 = 0 := f.map_zero
  have f1 : f.toFun 1 = 1 := f.map_one
  let gf : GK R → Y := Quotient.lift (fun p => f.toFun p.1 - f.toFun p.2) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨k, hk⟩
    change a + d + k = b + c + k at hk
    have := congrArg f.toFun hk
    rw [fadd, fadd, fadd, fadd] at this
    show f.toFun a - f.toFun b = f.toFun c - f.toFun d
    linear_combination this)
  have gf_mk : ∀ a b, gf (gmk R a b) = f.toFun a - f.toFun b := fun _ _ => rfl
  let g : SemiringHom (gring R).toCommSemiringOn S.toCommSemiringOn :=
    { toFun := gf
      map_zero := by
        show gf (gmk R 0 0) = 0
        rw [gf_mk]; ring
      map_one := by
        show gf (gmk R 1 0) = 1
        rw [gf_mk, f1, f0]; ring
      map_add := by
        refine gind R (fun a b => gind R (fun c d => ?_))
        show gf (gmk R (a + c) (b + d)) = gf (gmk R a b) + gf (gmk R c d)
        rw [gf_mk, gf_mk, gf_mk, fadd, fadd]; ring
      map_mul := by
        refine gind R (fun a b => gind R (fun c d => ?_))
        show gf (gmk R (a * c + b * d) (a * d + b * c)) = gf (gmk R a b) * gf (gmk R c d)
        rw [gf_mk, gf_mk, gf_mk, fadd, fadd, fmul, fmul, fmul, fmul]; ring }
  refine ⟨g, fun x => ?_, fun g' hg' => hom_ext _ _ ?_⟩
  · show gf (gmk R x 0) = f.toFun x
    rw [gf_mk, f0, sub_zero]
  · refine gind R (fun a b => ?_)
    have e : gmk R a b = (gring R).add ((gι R).toFun a) ((gring R).neg ((gι R).toFun b)) :=
      gmk_eq R _ _ _ _ ⟨0, by show a + (0 + b) + 0 = b + (a + 0) + 0; ring⟩
    show g'.toFun (gmk R a b) = gf (gmk R a b)
    rw [gf_mk, e, g'.map_add, neg_hom (gring R) S g', hg', hg']
    show f.toFun a + - f.toFun b = _
    ring

end Groth


section Beck
variable {C : Cat}

theorem rc {X Y Y' Z W : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y} {f' : C.Hom Y' Z}
    {g' : C.Hom X Y'} (h : C.comp f g = C.comp f' g') (k : C.Hom W X) :
    C.comp f (C.comp g k) = C.comp f' (C.comp g' k) := by
  rw [← C.assoc, h, C.assoc]

theorem rc1 {X Y W : C.Obj} {f : C.Hom Y X} {g : C.Hom X Y} (h : C.comp f g = C.id X)
    (k : C.Hom W X) : C.comp f (C.comp g k) = k := by
  rw [← C.assoc, h, C.id_comp]

theorem mA (F : EndoFunctor C) {X Y Y' Z : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y}
    {f' : C.Hom Y' Z} {g' : C.Hom X Y'} (h : C.comp f g = C.comp f' g') :
    C.comp (F.map f) (F.map g) = C.comp (F.map f') (F.map g') := by
  rw [← F.map_comp, h, F.map_comp]

theorem rcA (F : EndoFunctor C) {X Y Y' Z W : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y}
    {f' : C.Hom Y' Z} {g' : C.Hom X Y'} (h : C.comp f g = C.comp f' g') (k : C.Hom W (F.obj X)) :
    C.comp (F.map f) (C.comp (F.map g) k) = C.comp (F.map f') (C.comp (F.map g') k) :=
  rc (mA F h) k

theorem mA1 (F : EndoFunctor C) {X Y Z : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y}
    {h' : C.Hom X Z} (h : C.comp f g = h') : C.comp (F.map f) (F.map g) = F.map h' := by
  rw [← F.map_comp, h]

theorem rcA1 (F : EndoFunctor C) {X Y Z W : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y}
    {h' : C.Hom X Z} (h : C.comp f g = h') (k : C.Hom W (F.obj X)) :
    C.comp (F.map f) (C.comp (F.map g) k) = C.comp (F.map h') k := by
  rw [← C.assoc, mA1 F h]

theorem mAid (F : EndoFunctor C) {X Y : C.Obj} {f : C.Hom Y X} {g : C.Hom X Y}
    (h : C.comp f g = C.id X) : C.comp (F.map f) (F.map g) = C.id (F.obj X) := by
  rw [mA1 F h, F.map_id]

theorem rcAid (F : EndoFunctor C) {X Y W : C.Obj} {f : C.Hom Y X} {g : C.Hom X Y}
    (h : C.comp f g = C.id X) (k : C.Hom W (F.obj X)) :
    C.comp (F.map f) (C.comp (F.map g) k) = k := rc1 (mAid F h) k

theorem rcA3 (F : EndoFunctor C) {X Y Y1 Y2 Z W : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y}
    {f' : C.Hom Y1 Z} {g' : C.Hom Y2 Y1} {g'' : C.Hom X Y2}
    (h : C.comp f g = C.comp f' (C.comp g' g'')) (k : C.Hom W (F.obj X)) :
    C.comp (F.map f) (C.comp (F.map g) k) =
      C.comp (F.map f') (C.comp (F.map g') (C.comp (F.map g'') k)) := by
  rw [← C.assoc, ← F.map_comp, h, F.map_comp, F.map_comp, C.assoc, C.assoc]

theorem mA3 (F : EndoFunctor C) {X Y Y1 Y2 Z : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y}
    {f' : C.Hom Y1 Z} {g' : C.Hom Y2 Y1} {g'' : C.Hom X Y2}
    (h : C.comp f g = C.comp f' (C.comp g' g'')) :
    C.comp (F.map f) (F.map g) = C.comp (F.map f') (C.comp (F.map g') (F.map g'')) := by
  rw [← F.map_comp, h, F.map_comp, F.map_comp]

variable {A M : Monad C} (L : DistLaw A M)

def compF : EndoFunctor C where
  obj := fun X => A.F.obj (M.F.obj X)
  map := fun f => A.F.map (M.F.map f)
  map_id := fun X => by rw [M.F.map_id, A.F.map_id]
  map_comp := fun g f => by rw [M.F.map_comp, A.F.map_comp]

def compMonad : Monad C where
  F := compF (A := A) (M := M)
  eta := fun X => C.comp (A.eta (M.F.obj X)) (M.eta X)
  mu := fun X => C.comp (A.F.map (M.mu X))
    (C.comp (A.mu (M.F.obj (M.F.obj X))) (A.F.map (L.lam (M.F.obj X))))
  eta_nat := fun f => by
    show C.comp (A.F.map (M.F.map f)) (C.comp (A.eta _) (M.eta _)) =
      C.comp (C.comp (A.eta _) (M.eta _)) f
    rw [rc (A.eta_nat (M.F.map f)), M.eta_nat f, C.assoc]
  mu_nat := fun f => by
    show C.comp (A.F.map (M.F.map f)) (C.comp (A.F.map (M.mu _))
      (C.comp (A.mu (M.F.obj (M.F.obj _))) (A.F.map (L.lam (M.F.obj _))))) =
      C.comp (C.comp (A.F.map (M.mu _))
      (C.comp (A.mu (M.F.obj (M.F.obj _))) (A.F.map (L.lam (M.F.obj _)))))
        (A.F.map (M.F.map (A.F.map (M.F.map f))))
    simp only [C.assoc]
    rw [rcA A.F (M.mu_nat f), rc (A.mu_nat (M.F.map (M.F.map f))), mA A.F (L.lam_nat (M.F.map f))]
  left_unit := fun X => by
    show C.comp (C.comp (A.F.map (M.mu X))
      (C.comp (A.mu (M.F.obj (M.F.obj X))) (A.F.map (L.lam (M.F.obj X)))))
      (C.comp (A.eta (M.F.obj (A.F.obj (M.F.obj X)))) (M.eta (A.F.obj (M.F.obj X)))) =
      C.id (A.F.obj (M.F.obj X))
    simp only [C.assoc]
    rw [rc (A.eta_nat (L.lam (M.F.obj X))), rc1 (A.left_unit _), L.unit_mul, mAid A.F (M.left_unit X)]
  right_unit := fun X => by
    show C.comp (C.comp (A.F.map (M.mu X))
      (C.comp (A.mu (M.F.obj (M.F.obj X))) (A.F.map (L.lam (M.F.obj X)))))
      (A.F.map (M.F.map (C.comp (A.eta (M.F.obj X)) (M.eta X)))) =
      C.id (A.F.obj (M.F.obj X))
    simp only [C.assoc, M.F.map_comp, A.F.map_comp]
    rw [rcA1 A.F (L.unit_add (M.F.obj X)), rc1 (A.right_unit _), mAid A.F (M.right_unit X)]
  assoc := fun X => by
    show C.comp (C.comp (A.F.map (M.mu X))
      (C.comp (A.mu (M.F.obj (M.F.obj X))) (A.F.map (L.lam (M.F.obj X)))))
      (C.comp (A.F.map (M.mu (A.F.obj (M.F.obj X))))
      (C.comp (A.mu (M.F.obj (M.F.obj (A.F.obj (M.F.obj X)))))
        (A.F.map (L.lam (M.F.obj (A.F.obj (M.F.obj X))))))) =
      C.comp (C.comp (A.F.map (M.mu X))
      (C.comp (A.mu (M.F.obj (M.F.obj X))) (A.F.map (L.lam (M.F.obj X)))))
      (A.F.map (M.F.map (C.comp (A.F.map (M.mu X))
      (C.comp (A.mu (M.F.obj (M.F.obj X))) (A.F.map (L.lam (M.F.obj X)))))))
    simp only [C.assoc, M.F.map_comp, A.F.map_comp]
    -- LHS
    rw [rcA3 A.F (L.mult_mul (M.F.obj X)), ← rc (A.mu_nat (M.mu (M.F.obj X))),
      rc (A.mu_nat (M.F.map (L.lam (M.F.obj X)))), rc (A.mu_nat (L.lam (M.F.obj (M.F.obj X)))),
      mA A.F (L.lam_nat (L.lam (M.F.obj X)))]
    -- RHS
    rw [← rcA A.F (L.lam_nat (M.mu X)), ← rc (A.mu_nat (M.F.map (M.mu X))), ← rcA A.F (M.assoc X),
      rcA3 A.F (L.mult_add (M.F.obj (M.F.obj X))), ← rc (A.assoc _)]

theorem rc3 {X Y1 Y2 Y' Z W : C.Obj} {f : C.Hom Y1 Z} {g : C.Hom Y2 Y1} {h : C.Hom X Y2}
    {f' : C.Hom Y' Z} {g' : C.Hom X Y'} (e : C.comp f (C.comp g h) = C.comp f' g') (k : C.Hom W X) :
    C.comp f (C.comp g (C.comp h k)) = C.comp f' (C.comp g' k) := by
  rw [← C.assoc g, ← C.assoc f, ← C.assoc f, C.assoc f g, e, C.assoc]

theorem rc4 {X Y1 Y2 Y3 Y' Z W : C.Obj} {f : C.Hom Y1 Z} {g : C.Hom Y2 Y1} {h1 : C.Hom Y3 Y2}
    {h2 : C.Hom X Y3} {f' : C.Hom Y' Z} {g' : C.Hom X Y'}
    (e : C.comp f (C.comp g (C.comp h1 h2)) = C.comp f' g') (k : C.Hom W X) :
    C.comp f (C.comp g (C.comp h1 (C.comp h2 k))) = C.comp f' (C.comp g' k) := by
  have := congrArg (fun t => C.comp t k) e
  simp only [C.assoc] at this
  exact this

def actOf (a : MonadAlg (compMonad L)) : C.Hom (A.F.obj (M.F.obj a.carrier)) a.carrier := a.act

def toBialg (a : MonadAlg (compMonad L)) : DistBialg L where
  carrier := a.carrier
  addAct := C.comp (actOf L a) (A.F.map (M.eta a.carrier))
  mulAct := C.comp (actOf L a) (A.eta (M.F.obj a.carrier))
  add_eta := by
    have ae : C.comp (actOf L a) (C.comp (A.eta (M.F.obj a.carrier)) (M.eta a.carrier)) = C.id _ :=
      a.act_eta
    rw [C.assoc, A.eta_nat (M.eta a.carrier), ae]
  mul_eta := by
    have ae : C.comp (actOf L a) (C.comp (A.eta (M.F.obj a.carrier)) (M.eta a.carrier)) = C.id _ :=
      a.act_eta
    rw [C.assoc, ae]
  add_mu := by
    have am : C.comp (actOf L a) (C.comp (A.F.map (M.mu a.carrier)) (C.comp (A.mu _)
        (A.F.map (L.lam (M.F.obj a.carrier))))) = C.comp (actOf L a) (A.F.map (M.F.map (actOf L a))) :=
      a.act_mu
    have F1 : C.comp (A.F.map (M.mu a.carrier)) (C.comp (A.mu _)
        (C.comp (A.F.map (L.lam (M.F.obj a.carrier))) (A.F.map (M.eta (A.F.obj (M.F.obj a.carrier))))))
        = A.mu (M.F.obj a.carrier) := by
      rw [mA1 A.F (L.unit_mul (M.F.obj a.carrier)), ← A.mu_nat (M.eta (M.F.obj a.carrier)),
        ← C.assoc, mA1 A.F (M.left_unit a.carrier), A.F.map_id, C.id_comp]
    have K1 : C.comp (actOf L a) (A.mu (M.F.obj a.carrier)) =
        C.comp (actOf L a) (C.comp (A.F.map (M.eta a.carrier)) (A.F.map (actOf L a))) := by
      rw [← F1, rc4 am, mA A.F (M.eta_nat (actOf L a))]
    rw [C.assoc, A.mu_nat (M.eta a.carrier), ← C.assoc, K1, A.F.map_comp]
    simp only [C.assoc]
  mul_mu := by
    have am : C.comp (actOf L a) (C.comp (A.F.map (M.mu a.carrier)) (C.comp (A.mu _)
        (A.F.map (L.lam (M.F.obj a.carrier))))) = C.comp (actOf L a) (A.F.map (M.F.map (actOf L a))) :=
      a.act_mu
    have F2 : C.comp (A.F.map (M.mu a.carrier)) (C.comp (A.mu _)
        (C.comp (A.F.map (L.lam (M.F.obj a.carrier)))
          (C.comp (A.eta _) (M.F.map (A.eta (M.F.obj a.carrier)))))) =
        C.comp (A.F.map (M.mu a.carrier)) (A.eta (M.F.obj (M.F.obj a.carrier))) := by
      rw [rc (A.eta_nat (L.lam (M.F.obj a.carrier))), rc1 (A.left_unit _), L.unit_add]
    rw [C.assoc, ← A.eta_nat (M.mu a.carrier), ← F2, rc4 am, rc (A.eta_nat (M.F.map (actOf L a))),
      M.F.map_comp]
    simp only [C.assoc]
  distrib := by
    have am : C.comp (actOf L a) (C.comp (A.F.map (M.mu a.carrier)) (C.comp (A.mu _)
        (A.F.map (L.lam (M.F.obj a.carrier))))) = C.comp (actOf L a) (A.F.map (M.F.map (actOf L a))) :=
      a.act_mu
    simp only [C.assoc, A.F.map_comp, M.F.map_comp]
    rw [← rc (A.eta_nat (M.F.map (actOf L a))), ← rc4 am]
    rw [rc (A.eta_nat (L.lam (M.F.obj a.carrier))), rc1 (A.left_unit _),
      ← L.lam_nat (M.eta a.carrier), rcAid A.F (M.right_unit a.carrier)]
    rw [← rcA A.F (M.eta_nat (actOf L a)), ← rc4 am]
    rw [rcA1 A.F (L.unit_mul (M.F.obj a.carrier)), ← rc (A.mu_nat (M.eta (M.F.obj a.carrier))),
      rcAid A.F (M.left_unit a.carrier), rc1 (A.right_unit (M.F.obj a.carrier))]

def fromBialg (b : DistBialg L) : MonadAlg (compMonad L) where
  carrier := b.carrier
  act := C.comp b.addAct (A.F.map b.mulAct)
  act_eta := by
    show C.comp (C.comp b.addAct (A.F.map b.mulAct)) (C.comp (A.eta _) (M.eta _)) = C.id _
    rw [C.assoc, rc (A.eta_nat b.mulAct), rc1 b.add_eta, b.mul_eta]
  act_mu := by
    show C.comp (C.comp b.addAct (A.F.map b.mulAct)) (C.comp (A.F.map (M.mu _))
      (C.comp (A.mu (M.F.obj (M.F.obj _))) (A.F.map (L.lam (M.F.obj _))))) =
      C.comp (C.comp b.addAct (A.F.map b.mulAct))
        (A.F.map (M.F.map (C.comp b.addAct (A.F.map b.mulAct))))
    simp only [C.assoc, A.F.map_comp, M.F.map_comp]
    rw [rcA A.F b.mul_mu, rc (A.mu_nat (M.F.map b.mulAct)), rc (A.mu_nat b.mulAct),
      rc b.add_mu, rcA3 A.F b.distrib, ← mA A.F (L.lam_nat b.mulAct)]

theorem act_round (a : MonadAlg (compMonad L)) :
    C.comp (C.comp (actOf L a) (A.F.map (M.eta a.carrier)))
      (A.F.map (C.comp (actOf L a) (A.eta (M.F.obj a.carrier)))) = actOf L a := by
  have am : C.comp (actOf L a) (C.comp (A.F.map (M.mu a.carrier)) (C.comp (A.mu _)
      (A.F.map (L.lam (M.F.obj a.carrier))))) = C.comp (actOf L a) (A.F.map (M.F.map (actOf L a))) :=
    a.act_mu
  simp only [C.assoc, A.F.map_comp]
  rw [← rcA A.F (M.eta_nat (actOf L a)), ← rc4 am, rcA1 A.F (L.unit_mul (M.F.obj a.carrier)),
    ← rc (A.mu_nat (M.eta (M.F.obj a.carrier))), rcAid A.F (M.left_unit a.carrier),
    A.right_unit, C.comp_id]

theorem from_to (a : MonadAlg (compMonad L)) : fromBialg L (toBialg L a) = a := by
  have h := act_round L a
  cases a
  unfold fromBialg toBialg
  congr 1

theorem to_from (b : DistBialg L) : toBialg L (fromBialg L b) = b := by
  cases b with
  | mk c addAct mulAct ae am me mm di =>
    unfold fromBialg toBialg
    congr 1
    · show C.comp (C.comp addAct (A.F.map mulAct)) (A.F.map (M.eta c)) = addAct
      rw [C.assoc, mA1 A.F me, A.F.map_id, C.comp_id]
    · show C.comp (C.comp addAct (A.F.map mulAct)) (A.eta (M.F.obj c)) = mulAct
      rw [C.assoc, A.eta_nat mulAct, ← C.assoc, ae, C.id_comp]

end Beck

theorem part1 : ∀ (C : Cat) (A M : S_mo_243786.Monad C) (L : DistLaw A M),
      ∃ (AM : S_mo_243786.Monad C),
        (∀ X, AM.F.obj X = A.F.obj (M.F.obj X)) ∧
        (∃ (toBialg : MonadAlg AM → DistBialg L)
           (fromBialg : DistBialg L → MonadAlg AM),
          (∀ a, fromBialg (toBialg a) = a) ∧
          (∀ b, toBialg (fromBialg b) = b)) :=
  fun _ _ _ L => ⟨compMonad L, fun _ => rfl, toBialg L, fromBialg L, from_to L, to_from L⟩



theorem fss_succ {M : Type} {k : ℕ} (js : Fin (k + 1) → ℕ) (xs : ∀ i, Fin (js i) → M)
    (idx : Fin (finSum js)) :
    finSumSplit js xs idx =
      if h : idx.val < finSum (fun i : Fin k => js i.castSucc) then
        finSumSplit (fun i : Fin k => js i.castSucc) (fun i => xs i.castSucc) ⟨idx.val, h⟩
      else xs (Fin.last k) ⟨idx.val - finSum (fun i : Fin k => js i.castSucc), by
        have := idx.isLt
        change idx.val < finSum (fun i : Fin k => js i.castSucc) + js (Fin.last k) at this
        omega⟩ := rfl

theorem fss_left {M : Type} {k : ℕ} (js : Fin (k + 1) → ℕ) (xs : ∀ i, Fin (js i) → M)
    (i : Fin (finSum (fun i : Fin k => js i.castSucc))) :
    finSumSplit js xs (Fin.castAdd (js (Fin.last k)) i) =
      finSumSplit (fun i : Fin k => js i.castSucc) (fun i => xs i.castSucc) i := by
  refine (fss_succ js xs (Fin.castAdd _ i)).trans ?_
  rw [dif_pos (by simp)]
  rfl

theorem fss_right {M : Type} {k : ℕ} (js : Fin (k + 1) → ℕ) (xs : ∀ i, Fin (js i) → M)
    (j : Fin (js (Fin.last k))) :
    finSumSplit js xs (Fin.natAdd (finSum (fun i : Fin k => js i.castSucc)) j) = xs (Fin.last k) j := by
  refine (fss_succ js xs (Fin.natAdd _ j)).trans ?_
  rw [dif_neg (by simp)]
  congr 1; ext; simp

theorem sumSplit {M : Type} [AddCommMonoid M] : ∀ {k : ℕ} (js : Fin k → ℕ) (xs : ∀ i, Fin (js i) → M),
    ∑ idx, finSumSplit js xs idx = ∑ i, ∑ j, xs i j
  | 0, js, xs => by
    show (∑ idx : Fin 0, finSumSplit js xs idx) = _
    rw [Finset.univ_eq_empty]; exact Finset.sum_empty
  | k + 1, js, xs => by
    refine (Fin.sum_univ_add (a := finSum (fun i : Fin k => js i.castSucc)) (b := js (Fin.last k))
      (finSumSplit js xs)).trans ?_
    rw [Fin.sum_univ_castSucc (f := fun i => ∑ j, xs i j), ← sumSplit (fun i : Fin k => js i.castSucc)
      (fun i => xs i.castSucc)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      exact fss_left js xs i
    · apply Finset.sum_congr rfl
      intro j _
      exact fss_right js xs j

theorem prodSplit {M : Type} [CommMonoid M] : ∀ {k : ℕ} (js : Fin k → ℕ) (xs : ∀ i, Fin (js i) → M),
    ∏ idx, finSumSplit js xs idx = ∏ i, ∏ j, xs i j
  | 0, js, xs => by
    show (∏ idx : Fin 0, finSumSplit js xs idx) = _
    rw [Finset.univ_eq_empty]; exact Finset.prod_empty
  | k + 1, js, xs => by
    refine (Fin.prod_univ_add (a := finSum (fun i : Fin k => js i.castSucc)) (b := js (Fin.last k))
      (finSumSplit js xs)).trans ?_
    rw [Fin.prod_univ_castSucc (f := fun i => ∏ j, xs i j), ← prodSplit (fun i : Fin k => js i.castSucc)
      (fun i => xs i.castSucc)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      exact fss_left js xs i
    · apply Finset.prod_congr rfl
      intro j _
      exact fss_right js xs j

theorem val_cast' {a b : ℕ} (h : Fin a = Fin b) (hab : a = b) (x : Fin a) :
    (cast h x).val = x.val := by subst hab; rfl

theorem fpi_castSucc {k : ℕ} (js : Fin (k + 1) → ℕ) (idx : Fin (finProd js)) (i : Fin k) :
    (finProdIndex js idx i.castSucc).val =
      (finProdIndex (fun j : Fin k => js j.castSucc)
        ⟨idx.val / js (Fin.last k), Nat.div_lt_of_lt_mul (by
          have := idx.isLt; simp only [finProd] at this; rw [Nat.mul_comm]; exact this)⟩ i).val := by
  conv_lhs => unfold finProdIndex
  simp only [Fin.val_castSucc, i.isLt, dif_pos]
  rw [val_cast' _ (congrArg js (Fin.ext rfl))]
  rfl

theorem fpi_last {k : ℕ} (js : Fin (k + 1) → ℕ) (idx : Fin (finProd js)) :
    (finProdIndex js idx (Fin.last k)).val = idx.val % js (Fin.last k) := by
  unfold finProdIndex
  simp only [Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
  rw [val_cast' _ rfl]
  rfl


theorem distribLemma {M : Type} [CommSemiring M] : ∀ {k : ℕ} (js : Fin k → ℕ)
    (xs : ∀ i, Fin (js i) → M),
    ∏ i, ∑ j, xs i j = ∑ idx : Fin (finProd js), ∏ i, xs i (finProdIndex js idx i)
  | 0, js, xs => by
    show _ = ∑ idx : Fin 1, _
    simp
  | k + 1, js, xs => by
    rw [Fin.prod_univ_castSucc (f := fun i => ∑ j, xs i j),
      distribLemma (fun i : Fin k => js i.castSucc) (fun i => xs i.castSucc), Finset.sum_mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp finProdFinEquiv
      (fun idx : Fin (finProd (fun i : Fin k => js i.castSucc) * js (Fin.last k)) =>
        ∏ i, xs i (finProdIndex js idx i)))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    have hv : (finProdFinEquiv (a, b)).val = b.val + js (Fin.last k) * a.val := rfl
    have hb := b.isLt
    have hdiv : (finProdFinEquiv (a, b)).val / js (Fin.last k) = a.val := by
      rw [hv, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
    have hmod : (finProdFinEquiv (a, b)).val % js (Fin.last k) = b.val := by
      rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    show _ = ∏ i : Fin (k + 1), xs i (finProdIndex js (finProdFinEquiv (a, b)) i)
    rw [Fin.prod_univ_castSucc]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      congr 1
      apply Fin.ext
      have h1 := fpi_castSucc js (finProdFinEquiv (a, b)) i
      exact (h1.trans (congrArg (fun t => (finProdIndex (fun i : Fin k => js i.castSucc) t i).val)
        (Fin.ext hdiv))).symm
    · congr 1
      apply Fin.ext
      exact ((fpi_last js (finProdFinEquiv (a, b))).trans hmod).symm


section Ev
variable {X : Type} (ev : ∀ {n : ℕ}, (Fin n → X) → X)

theorem ev_cast {m n : ℕ} (h : m = n) (xs : Fin m → X) :
    ev xs = ev (fun i : Fin n => xs (Fin.cast h.symm i)) := by
  subst h; rfl

theorem ev_fold (hid : ∀ x, ev (fun _ : Fin 1 => x) = x)
    (hcomp : ∀ {k : ℕ} (js : Fin k → ℕ) (xs : ∀ i, Fin (js i) → X),
      ev (finSumSplit js xs) = ev (fun i => ev (xs i)))
    (n : ℕ) (xs : Fin (n + 1) → X) :
    ev xs = ev ![ev (fun i : Fin n => xs i.castSucc), xs (Fin.last n)] := by
  let js : Fin 2 → ℕ := ![n, 1]
  let ys : ∀ i : Fin 2, Fin (js i) → X := fun i =>
    Fin.cases (motive := fun i => Fin (js i) → X) (fun j => xs (Fin.castSucc j))
      (fun i' => fun (_ : Fin (js i'.succ)) => xs (Fin.last n)) i
  have h1 := hcomp js ys
  have hR : (fun i => ev (ys i)) = ![ev (fun i : Fin n => xs i.castSucc), xs (Fin.last n)] := by
    funext i
    fin_cases i
    · rfl
    · exact hid _
  have hfs : finSum js = n + 1 := by simp [js, finSum]
  have hL : ev (finSumSplit js ys) = ev xs := by
    rw [ev_cast ev hfs]
    congr 1
    funext i
    refine (fss_succ js ys _).trans ?_
    obtain ⟨iv, hi⟩ := i
    by_cases h : iv < n
    · rw [dif_pos (show (Fin.cast hfs.symm ⟨iv, hi⟩).val < finSum (fun i : Fin 1 => js i.castSucc)
        from (show iv < 0 + n by omega))]
      refine (fss_succ _ _ _).trans ?_
      split
      · rename_i hc; exact absurd hc (Nat.not_lt_zero _)
      · exact congrArg xs (Fin.ext (show iv - 0 = iv from Nat.sub_zero iv))
    · rw [dif_neg (show ¬ (Fin.cast hfs.symm ⟨iv, hi⟩).val < finSum (fun i : Fin 1 => js i.castSucc)
        from (show ¬ iv < 0 + n by omega))]
      exact congrArg xs (Fin.ext (show n = iv by omega))
  rw [← hL, h1, hR]

theorem ev_zero (xs : Fin 0 → X) : ev xs = ev Fin.elim0 := by
  congr 1; funext i; exact i.elim0

def swap2 : FinPerm 2 := ⟨![1, 0], ![1, 0], by decide, by decide⟩
def cyc3 : FinPerm 3 := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

theorem ev_comm (hsym : ∀ {n : ℕ} (σ : FinPerm n) (xs : Fin n → X), ev xs = ev (fun i => xs (σ.toFun i)))
    (a b : X) : ev ![a, b] = ev ![b, a] := by
  rw [hsym swap2]
  congr 1; funext i; fin_cases i <;> rfl

theorem ev_unit (hid : ∀ x, ev (fun _ : Fin 1 => x) = x)
    (hcomp : ∀ {k : ℕ} (js : Fin k → ℕ) (xs : ∀ i, Fin (js i) → X),
      ev (finSumSplit js xs) = ev (fun i => ev (xs i))) (a : X) :
    ev ![ev Fin.elim0, a] = a := by
  have h := ev_fold ev hid hcomp 0 ![a]
  rw [ev_zero ev (fun i : Fin 0 => _)] at h
  have h' : ev ![ev Fin.elim0, a] = ev ![a] := h.symm
  have : (![a] : Fin 1 → X) = fun _ => a := by funext i; fin_cases i; rfl
  rw [h', this, hid]

theorem ev_assoc (hid : ∀ x, ev (fun _ : Fin 1 => x) = x)
    (hsym : ∀ {n : ℕ} (σ : FinPerm n) (xs : Fin n → X), ev xs = ev (fun i => xs (σ.toFun i)))
    (hcomp : ∀ {k : ℕ} (js : Fin k → ℕ) (xs : ∀ i, Fin (js i) → X),
      ev (finSumSplit js xs) = ev (fun i => ev (xs i))) (a b c : X) :
    ev ![ev ![a, b], c] = ev ![a, ev ![b, c]] := by
  have h1 := ev_fold ev hid hcomp 2 ![a, b, c]
  have h2 := ev_fold ev hid hcomp 2 ![b, c, a]
  have e1 : (fun i : Fin 2 => (![a, b, c] : Fin 3 → X) i.castSucc) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i : Fin 2 => (![b, c, a] : Fin 3 → X) i.castSucc) = ![b, c] := by
    funext i; fin_cases i <;> rfl
  rw [e1] at h1
  rw [e2] at h2
  have h3 : ev ![a, b, c] = ev ![b, c, a] := by
    rw [hsym cyc3]; congr 1; funext i; fin_cases i <;> rfl
  calc ev ![ev ![a, b], c] = ev ![a, b, c] := h1.symm
    _ = ev ![b, c, a] := h3
    _ = ev ![ev ![b, c], a] := h2
    _ = ev ![a, ev ![b, c]] := ev_comm ev hsym _ _

end Ev


section Rig
variable {X : Type}

theorem add_id (A : OperadPairAlgOn comComPair X) (x : X) :
    A.evalAdd (n := 1) () (fun _ => x) = x := A.evalAdd_id x
theorem add_sym (A : OperadPairAlgOn comComPair X) {n : ℕ} (σ : FinPerm n) (xs : Fin n → X) :
    A.evalAdd () xs = A.evalAdd () (fun i => xs (σ.toFun i)) := A.evalAdd_sym σ () xs
theorem add_comp (A : OperadPairAlgOn comComPair X) {k : ℕ} (js : Fin k → ℕ)
    (xs : ∀ i, Fin (js i) → X) :
    A.evalAdd () (finSumSplit js xs) = A.evalAdd () (fun i => A.evalAdd () (xs i)) :=
  A.evalAdd_comp js () (fun _ => ()) xs
theorem mul_id (A : OperadPairAlgOn comComPair X) (x : X) :
    A.evalMul (n := 1) () (fun _ => x) = x := A.evalMul_id x
theorem mul_sym (A : OperadPairAlgOn comComPair X) {n : ℕ} (σ : FinPerm n) (xs : Fin n → X) :
    A.evalMul () xs = A.evalMul () (fun i => xs (σ.toFun i)) := A.evalMul_sym σ () xs
theorem mul_comp (A : OperadPairAlgOn comComPair X) {k : ℕ} (js : Fin k → ℕ)
    (xs : ∀ i, Fin (js i) → X) :
    A.evalMul () (finSumSplit js xs) = A.evalMul () (fun i => A.evalMul () (xs i)) :=
  A.evalMul_comp js () (fun _ => ()) xs

def toRig (A : OperadPairAlgOn comComPair X) : CommSemiringOn X where
  zero := A.evalAdd (n := 0) () Fin.elim0
  one := A.evalMul (n := 0) () Fin.elim0
  add := fun a b => A.evalAdd (n := 2) () ![a, b]
  mul := fun a b => A.evalMul (n := 2) () ![a, b]
  add_assoc := ev_assoc (fun xs => A.evalAdd () xs) (add_id A) (add_sym A) (add_comp A)
  zero_add := ev_unit (fun xs => A.evalAdd () xs) (add_id A) (add_comp A)
  add_comm := ev_comm (fun xs => A.evalAdd () xs) (add_sym A)
  mul_assoc := ev_assoc (fun xs => A.evalMul () xs) (mul_id A) (mul_sym A) (mul_comp A)
  one_mul := ev_unit (fun xs => A.evalMul () xs) (mul_id A) (mul_comp A)
  mul_comm := ev_comm (fun xs => A.evalMul () xs) (mul_sym A)
  zero_mul := fun a => by
    let js : Fin 2 → ℕ := ![0, 1]
    let ys : ∀ i : Fin 2, Fin (js i) → X := fun i =>
      Fin.cases (motive := fun i => Fin (js i) → X) Fin.elim0
        (fun i' => fun (_ : Fin (js i'.succ)) => a) i
    have h := A.distrib js () (fun _ => ()) ys
    have hL : (fun i => A.evalAdd () (ys i)) = ![A.evalAdd (n := 0) () Fin.elim0, a] := by
      funext i; fin_cases i
      · exact ev_zero (fun xs => A.evalAdd () xs) _
      · exact add_id A a
    rw [hL] at h
    rw [h]
    exact (ev_cast (fun xs => A.evalAdd () xs) (show finProd js = 0 by rfl) _).trans
      (ev_zero (fun xs => A.evalAdd () xs) _)
  left_distrib := fun a b c => by
    let js : Fin 2 → ℕ := ![1, 2]
    let ys : ∀ i : Fin 2, Fin (js i) → X := fun i =>
      Fin.cases (motive := fun i => Fin (js i) → X) (fun _ => a)
        (fun i' => Fin.cases (motive := fun i' => Fin (js i'.succ) → X) (![b, c] : Fin 2 → X)
          (fun i'' => Fin.elim0 i'') i') i
    have h := A.distrib js () (fun _ => ()) ys
    have hL : (fun i => A.evalAdd () (ys i)) = ![a, A.evalAdd (n := 2) () ![b, c]] := by
      funext i; fin_cases i
      · exact add_id A a
      · rfl
    rw [hL] at h
    show A.evalMul (n := 2) () ![a, A.evalAdd (n := 2) () ![b, c]] = _
    rw [h]
    show A.evalAdd (n := 2) () _ = _
    congr 1
    funext idx; fin_cases idx
    · show A.evalMul (n := 2) () _ = _
      congr 1; funext i; fin_cases i <;> rfl
    · show A.evalMul (n := 2) () _ = _
      congr 1; funext i; fin_cases i <;> rfl

def permEquiv {n : ℕ} (σ : FinPerm n) : Fin n ≃ Fin n :=
  ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩

def fromRig (R : CommSemiringOn X) : OperadPairAlgOn comComPair X :=
  letI := semiringOf R
  { evalAdd := fun _ xs => ∑ i, xs i
    evalAdd_id := fun x => by simp
    evalAdd_sym := fun σ _ xs => ((permEquiv σ).sum_comp xs).symm
    evalAdd_comp := fun js _ _ xs => sumSplit js xs
    evalMul := fun _ xs => ∏ i, xs i
    evalMul_id := fun x => by simp
    evalMul_sym := fun σ _ xs => ((permEquiv σ).prod_comp xs).symm
    evalMul_comp := fun js _ _ xs => prodSplit js xs
    distrib := fun js _ _ xs => distribLemma js xs }

theorem rig_ext (R S : CommSemiringOn X) (h0 : R.zero = S.zero) (h1 : R.one = S.one)
    (ha : R.add = S.add) (hm : R.mul = S.mul) : R = S := by
  cases R; cases S
  simp only at h0 h1 ha hm
  subst h0 h1 ha hm
  rfl

theorem to_from_rig (R : CommSemiringOn X) : toRig (fromRig R) = R := by
  letI := semiringOf R
  apply rig_ext
  · show (∑ i : Fin 0, Fin.elim0 i : X) = R.zero
    simp; rfl
  · show (∏ i : Fin 0, Fin.elim0 i : X) = R.one
    simp; rfl
  · funext a b
    show (∑ i : Fin 2, (![a, b] : Fin 2 → X) i) = R.add a b
    rw [Fin.sum_univ_two]; rfl
  · funext a b
    show (∏ i : Fin 2, (![a, b] : Fin 2 → X) i) = R.mul a b
    rw [Fin.prod_univ_two]; rfl

theorem alg_ext (A B : OperadPairAlgOn comComPair X)
    (ha : ∀ n (xs : Fin n → X), A.evalAdd () xs = B.evalAdd () xs)
    (hm : ∀ n (xs : Fin n → X), A.evalMul () xs = B.evalMul () xs) : A = B := by
  cases A; cases B
  simp only at ha hm
  congr
  · funext n c xs; exact ha n xs
  · funext n c xs; exact hm n xs

theorem from_to_rig (A : OperadPairAlgOn comComPair X) : fromRig (toRig A) = A := by
  letI := semiringOf (toRig A)
  apply alg_ext
  · intro n
    induction n with
    | zero =>
      intro xs
      show (∑ i : Fin 0, xs i) = _
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact (ev_zero (fun xs => A.evalAdd () xs) xs).symm
    | succ n ih =>
      intro xs
      show (∑ i : Fin (n + 1), xs i) = _
      have ih' : (∑ i : Fin n, xs i.castSucc) = A.evalAdd () (fun i : Fin n => xs i.castSucc) :=
        ih _
      rw [Fin.sum_univ_castSucc, ih']
      exact (ev_fold (fun xs => A.evalAdd () xs) (add_id A) (add_comp A) n xs).symm
  · intro n
    induction n with
    | zero =>
      intro xs
      show (∏ i : Fin 0, xs i) = _
      rw [Finset.univ_eq_empty, Finset.prod_empty]
      exact (ev_zero (fun xs => A.evalMul () xs) xs).symm
    | succ n ih =>
      intro xs
      show (∏ i : Fin (n + 1), xs i) = _
      have ih' : (∏ i : Fin n, xs i.castSucc) = A.evalMul () (fun i : Fin n => xs i.castSucc) :=
        ih _
      rw [Fin.prod_univ_castSucc, ih']
      exact (ev_fold (fun xs => A.evalMul () xs) (mul_id A) (mul_comp A) n xs).symm

end Rig

theorem part2 : ∀ (X : Type),
      ∃ (toRig : OperadPairAlgOn comComPair X → CommSemiringOn X)
        (fromRig : CommSemiringOn X → OperadPairAlgOn comComPair X),
        (∀ A, fromRig (toRig A) = A) ∧
        (∀ R, toRig (fromRig R) = R) :=
  fun _ => ⟨toRig, fromRig, from_to_rig, to_from_rig⟩

end OMA.P243786

theorem OMA.solution : type_of% @OMA.S_mo_243786.main :=
  ⟨OMA.P243786.part1, OMA.P243786.part2, OMA.P243786.part3, OMA.P243786.part4⟩
