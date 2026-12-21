import OMAStatements.S_mo_390450
import Mathlib

-- Problem: mo-390450
-- Upstream: https://mathoverflow.net/questions/390450
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_390450
open OMA.S_mo_390450
variable {X : Grpd}

def path {x y : X.Obj} (p : x = y) : X.Hom x y := p ▸ X.id x

lemma square {x y u v : X.Obj} (p : x = u) (q : y = v)
    (f : X.Hom x y) (g : X.Hom u v) (h : (q ▸ (p ▸ f)) = g) :
    X.comp g (path p) = X.comp (path q) f := by
  cases p
  cases q
  change f = g at h
  simp [path, X.comp_id, X.id_comp, h]

abbrev I (X : Grpd) := X.Obj × X.Obj × X.Obj
abbrev E (i j : I X) := X.Hom i.1 j.1 × X.Hom i.2.1 j.2.1 × X.Hom i.2.2 j.2.2

structure D (X : Grpd) where
  o : I X → X.Obj
  m : ∀ {i j : I X}, E i j → X.Hom (o i) (o j)

def mul (A : A2GrpdAlg X) (F H : D X) : D X :=
  ⟨fun i => A.onObj (F.o i) (H.o i), fun f => A.onHom (F.m f) (H.m f)⟩

def constD (x : X.Obj) : D X := ⟨fun _ => x, fun _ => X.id x⟩

structure N (F H : D X) where
  c : ∀ i, X.Hom (F.o i) (H.o i)
  nat : ∀ {i j} (f : E i j), X.comp (H.m f) (c i) = X.comp (c j) (F.m f)

variable {F H K L : D X}
def N.thenN (a : N F H) (b : N H K) : N F K where
  c i := X.comp (b.c i) (a.c i)
  nat f := by rw [← X.comp_assoc, b.nat, X.comp_assoc, a.nat, X.comp_assoc]

def N.rev (a : N F H) : N H F where
  c i := X.inv (a.c i)
  nat {i j} f := by
    calc
      _ = X.comp (X.comp (X.inv (a.c j)) (a.c j)) (X.comp (F.m f) (X.inv (a.c i))) := by
        rw [X.inv_comp, X.id_comp]
      _ = _ := by
        rw [X.comp_assoc, ← X.comp_assoc (a.c j), ← a.nat, X.comp_assoc (H.m f),
          X.comp_inv, X.comp_id]

def same (F : D X) : N F F :=
  ⟨fun i => X.id (F.o i), fun f => by rw [X.comp_id, X.id_comp]⟩

def liftN (A : A2GrpdAlg X) (a : N F H) (b : N K L) :
    N (mul A F K) (mul A H L) where
  c i := A.onHom (a.c i) (b.c i)
  nat f := by simp only [mul, ← A.map_comp, a.nat, b.nat]

def leftN (A : A2GrpdAlg X) (F : D X) : N (mul A (constD A.e) F) F :=
  ⟨fun i => A.lUnit (F.o i), fun f => A.lUnit_nat (F.m f)⟩
def rightN (A : A2GrpdAlg X) (F : D X) : N (mul A F (constD A.e)) F :=
  ⟨fun i => A.rUnit (F.o i), fun f => A.rUnit_nat (F.m f)⟩

variable (T : A2TensorA2Alg X)
def swapN (F H K L : D X) :
    N (mul T.alg1 (mul T.alg2 F H) (mul T.alg2 K L))
      (mul T.alg2 (mul T.alg1 F K) (mul T.alg1 H L)) where
  c i := path (T.interchange_obj (F.o i) (H.o i) (K.o i) (L.o i))
  nat f := square _ _ _ _ (T.interchange_hom (F.m f) (H.m f) (K.m f) (L.m f))

def unitN : N (constD T.alg1.e) (constD T.alg2.e) :=
  ⟨fun _ => path T.unit_eq, fun _ => by simp only [constD, X.id_comp, X.comp_id]⟩

def rOne (F : D X) : N (mul T.alg1 F (constD T.alg2.e)) F :=
  (liftN T.alg1 (same F) (unitN T).rev).thenN (rightN T.alg1 F)
def lOne (F : D X) : N (mul T.alg1 (constD T.alg2.e) F) F :=
  (liftN T.alg1 (unitN T).rev (same F)).thenN (leftN T.alg1 F)

def compareN (F H : D X) : N (mul T.alg1 F H) (mul T.alg2 F H) :=
  (liftN T.alg1 (rightN T.alg2 F) (leftN T.alg2 H)).rev.thenN
    ((swapN T F _ _ H).thenN (liftN T.alg2 (rOne T F) (lOne T H)))

def braid (F H : D X) : N (mul T.alg1 F H) (mul T.alg1 H F) :=
  (liftN T.alg1 (leftN T.alg2 F) (rightN T.alg2 H)).rev.thenN
    ((swapN T _ F H _).thenN ((liftN T.alg2 (lOne T H) (rOne T F)).thenN
      (compareN T H F).rev))

def reassoc (F H K : D X) :
    N (mul T.alg1 (mul T.alg1 F H) K) (mul T.alg1 F (mul T.alg1 H K)) :=
  (liftN T.alg1 (compareN T F H) (leftN T.alg2 K).rev).thenN
    ((swapN T F H _ K).thenN ((liftN T.alg2 (rOne T F) (same _)).thenN
      (compareN T F (mul T.alg1 H K)).rev))

def fstD (X : Grpd) : D X := ⟨fun i => i.1, fun f => f.1⟩
def sndD (X : Grpd) : D X := ⟨fun i => i.2.1, fun f => f.2.1⟩
def thdD (X : Grpd) : D X := ⟨fun i => i.2.2, fun f => f.2.2⟩

def eh : OGrpdAlg X where
  toA2GrpdAlg := T.alg1
  assoc x y z := (reassoc T (fstD X) (sndD X) (thdD X)).c (x,y,z)
  assoc_nat {x x' y y' z z'} f g h :=
    (reassoc T (fstD X) (sndD X) (thdD X)).nat (i := (x,y,z)) (j := (x',y',z')) (f,g,h)
  comm x y := (braid T (fstD X) (sndD X)).c (x,y,x)
  comm_nat {x x' y y'} f g :=
    (braid T (fstD X) (sndD X)).nat (i := (x,y,x)) (j := (x',y',x')) (f,g,f)

variable (G : GroupData) (A : A2GrpdAlg (deloopGrpd G))
def op (g h : G.Carrier) : G.Carrier := @A.onHom () () () () g h

lemma hom (a b c d : G.Carrier) :
    op G A (G.mul a b) (G.mul c d) = G.mul (op G A a c) (op G A b d) :=
  @A.map_comp () () () () () () a b c d

lemma abel (g h : G.Carrier) (B : A2GrpdAlg (deloopGrpd G)) : G.mul g h = G.mul h g := by
  let r := B.rUnit ()
  let l := B.lUnit ()
  let a := G.mul (G.mul r g) (G.inv r)
  let b := G.mul (G.mul l h) (G.inv l)
  have hr : op G B a G.one = g := by
    have e : G.mul a r = G.mul r (op G B a G.one) := @B.rUnit_nat () () a
    unfold a at *
    rw [G.mul_assoc _ (G.inv r), G.inv_mul, G.mul_one] at e
    simpa only [← G.mul_assoc, G.inv_mul, G.one_mul] using
      congrArg (G.mul (G.inv r)) e.symm
  have hl : op G B G.one b = h := by
    have e : G.mul b l = G.mul l (op G B G.one b) := @B.lUnit_nat () () b
    unfold b at *
    rw [G.mul_assoc _ (G.inv l), G.inv_mul, G.mul_one] at e
    simpa only [← G.mul_assoc, G.inv_mul, G.one_mul] using
      congrArg (G.mul (G.inv l)) e.symm
  rw [← hr, ← hl, ← hom, ← hom, G.one_mul, G.one_mul, G.mul_one, G.mul_one]

lemma cancel (a b c : G.Carrier) (h : G.mul a b = G.mul a c) : b = c := by
  simpa only [← G.mul_assoc, G.inv_mul, G.one_mul] using congrArg (G.mul (G.inv a)) h

lemma formula (g h : G.Carrier) : op G A g h = G.mul g h := by
  have hr : op G A g G.one = g := by
    apply cancel G (A.rUnit ())
    rw [← abel G g (A.rUnit ()) A]
    exact (@A.rUnit_nat () () g).symm
  have hl : op G A G.one h = h := by
    apply cancel G (A.lUnit ())
    rw [← abel G h (A.lUnit ()) A]
    exact (@A.lUnit_nat () () h).symm
  simpa only [G.one_mul, G.mul_one, hr, hl] using hom G A g G.one G.one h

lemma idem (g : G.Carrier) (h : g = op G A g g) : g = G.one := by
  apply cancel G g
  rw [G.mul_one, ← formula G A, ← h]

variable (B : A2TensorA2Alg (deloopGrpd G))
lemma left1 (x : Unit) : B.alg1.lUnit x = G.one := by
  apply idem G B.alg2
  exact B.lUnit1_interchange () ()
lemma left2 (x : Unit) : B.alg2.lUnit x = G.one := by
  apply idem G B.alg1
  exact B.lUnit2_interchange () ()
lemma right1 (x : Unit) : B.alg1.rUnit x = G.one := by
  apply idem G B.alg2
  exact B.rUnit1_interchange () ()
lemma right2 (x : Unit) : B.alg2.rUnit x = G.one := by
  apply idem G B.alg1
  exact B.rUnit2_interchange () ()

lemma invOne : G.inv G.one = G.one := by
  simpa only [G.mul_one] using G.inv_mul G.one

lemma pathOne {x y : (deloopGrpd G).Obj} (p : x = y) :
    path (X := deloopGrpd G) p = G.one := by cases p; rfl

lemma mapOne {x y z w : (deloopGrpd G).Obj} :
    @A.onHom x y z w G.one G.one = G.one := A.map_id x z

lemma commOne (x y : Unit) : (eh B).comm x y = G.one := by
  simp only [eh, braid, compareN, N.thenN, N.rev, liftN, lOne, rOne, leftN, rightN,
    same, swapN, unitN, pathOne, left1, left2, right1, right2, deloopGrpd,
    mapOne, invOne, G.one_mul]

lemma assocOne (x y z : Unit) : (eh B).assoc x y z = G.one := by
  simp only [eh, reassoc, compareN, N.thenN, N.rev, liftN, lOne, rOne, leftN, rightN,
    same, swapN, unitN, pathOne, left1, left2, right1, right2, deloopGrpd,
    mapOne, invOne, G.one_mul]

lemma rigid : pentagonHolds (eh B) ∧ symmInvolutionHolds (eh B) := by
  constructor
  · intro w x y z
    rw [assocOne]
    change G.mul G.one G.one = G.mul (op G B.alg1 G.one G.one)
      (G.mul G.one (op G B.alg1 G.one G.one))
    simp only [formula, G.one_mul]
  · intro x y
    rw [commOne]
    exact G.one_mul G.one

def exampleO : OGrpdAlg (deloopGrpd intAddGroup) where
  e := ()
  onObj _ _ := ()
  onHom f g := Int.add f g
  map_id _ _ := rfl
  map_comp f g h k := by
    change Int at f g h k
    change (f : Int) + g + (h + k) = f + h + (g + k)
    omega
  lUnit _ := (0 : Int)
  lUnit_nat f := by
    change Int at f
    change (f : Int) + 0 = 0 + (0 + f)
    omega
  rUnit _ := (0 : Int)
  rUnit_nat f := by
    change Int at f
    change (f : Int) + 0 = 0 + (f + 0)
    omega
  assoc _ _ _ := (1 : Int)
  assoc_nat f g h := by
    change Int at f g h
    change (f : Int) + (g + h) + 1 = 1 + (f + g + h)
    omega
  comm _ _ := (1 : Int)
  comm_nat f g := by
    change Int at f g
    change (g : Int) + f + 1 = 1 + (f + g)
    omega

lemma noIso (C : A2TensorA2Alg (deloopGrpd intAddGroup)) :
    ¬ Nonempty (OAlgIso (eh C) exampleO) := by
  rintro ⟨i⟩
  have h := i.comm_compat () ()
  rw [commOne] at h
  have e : @i.onHom () () intAddGroup.one = intAddGroup.one := i.map_id ()
  change Int.add (@i.onHom () () intAddGroup.one) (i.mulCoh () ()) = Int.add (i.mulCoh () ()) 1 at h
  rw [e] at h
  let t : Int := i.mulCoh () ()
  change 0 + t = t + 1 at h
  omega

end OMA.Aux_mo_390450

open OMA.S_mo_390450 OMA.Aux_mo_390450

theorem OMA.solution : type_of% @OMA.S_mo_390450.main := by
  refine ⟨fun {_} T => eh T, fun _ => rfl, ?_, fun G A g h => abel G g h A.toA2GrpdAlg,
    rigid, exampleO, ?_, ?_, noIso⟩
  · intro X T
    let a := compareN T (fstD X) (sndD X)
    refine ⟨fun x y => a.c (x,y,x), ?_⟩
    intro x x' y y' f g
    exact a.nat (i := (x,y,x)) (j := (x',y',x')) (f,g,f)
  · intro h
    have e := h () () () ()
    exact (by decide : (2 : Int) ≠ 3) e
  · intro h
    have e := h () ()
    exact (by decide : (2 : Int) ≠ 0) e
