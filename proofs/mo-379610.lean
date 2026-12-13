import OMAStatements.S_mo_379610

namespace OMA.S_mo_379610.Proof

open OMA.S_mo_379610

/-! ## Section 1: Module, cast, and Hom-complex algebra helpers -/

private theorem km_add_zero {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem km_add_neg {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem km_sub_self {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.sub x x = M.zero :=
  km_add_neg M x

private theorem km_eq_neg_of_add_eq_zero {K : CRing} (M : KMod K) (x y : M.Carrier)
    (h : M.add x y = M.zero) : x = M.neg y := by
  have h1 := congrArg (fun z => M.add z (M.neg y)) h
  rw [M.add_assoc, km_add_neg, km_add_zero, M.zero_add] at h1
  exact h1

private theorem km_neg_zero {K : CRing} (M : KMod K) : M.neg M.zero = M.zero :=
  (km_eq_neg_of_add_eq_zero M M.zero M.zero (M.zero_add M.zero)).symm

private theorem km_sub_zero {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.sub x M.zero = x := by
  dsimp only [KMod.sub]
  rw [km_neg_zero, km_add_zero]

private theorem km_neg_neg {K : CRing} (M : KMod K) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  (km_eq_neg_of_add_eq_zero M x (M.neg x) (km_add_neg M x)).symm

private theorem km_neg_add {K : CRing} (M : KMod K) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply km_eq_neg_of_add_eq_zero
  rw [M.add_assoc, ← M.add_assoc (M.neg y) x y, M.add_comm (M.neg y) x,
      M.add_assoc x (M.neg y) y, M.add_left_neg, km_add_zero, M.add_left_neg]

private theorem km_add_four {K : CRing} (M : KMod K) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private theorem km_sub_add_cancel {K : CRing} (M : KMod K) (x y : M.Carrier) :
    M.add (M.sub x y) y = x := by
  dsimp only [KMod.sub]
  rw [M.add_assoc, M.add_left_neg, km_add_zero]

private theorem km_eq_of_sub_eq_zero {K : CRing} (M : KMod K) (x y : M.Carrier)
    (h : M.sub x y = M.zero) : x = y := by
  have h1 := congrArg (fun z => M.add z y) h
  rw [km_sub_add_cancel, M.zero_add] at h1
  exact h1

private theorem km_sub_add_sub {K : CRing} (M : KMod K) (x y z : M.Carrier) :
    M.add (M.sub x y) (M.sub y z) = M.sub x z := by
  dsimp only [KMod.sub]
  rw [M.add_assoc, ← M.add_assoc (M.neg y) y, M.add_left_neg, M.zero_add]

private theorem km_neg_sub {K : CRing} (M : KMod K) (x y : M.Carrier) :
    M.neg (M.sub x y) = M.sub y x := by
  dsimp only [KMod.sub]
  rw [km_neg_add, km_neg_neg, M.add_comm]

private theorem khom_map_zero {K : CRing} {M N : KMod K} (f : KHom M N) :
    f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

private theorem khom_map_neg {K : CRing} {M N : KMod K} (f : KHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply km_eq_neg_of_add_eq_zero
  rw [← f.map_add, M.add_left_neg, khom_map_zero]

private theorem khom_map_sub {K : CRing} {M N : KMod K} (f : KHom M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  dsimp only [KMod.sub]
  rw [f.map_add, khom_map_neg]

private theorem km_smul_zero {K : CRing} (M : KMod K) (c : K.Carrier) :
    M.smul c M.zero = M.zero := by
  have h1 := M.smul_add c M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smul c M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem km_smul_neg {K : CRing} (M : KMod K) (c : K.Carrier) (x : M.Carrier) :
    M.smul c (M.neg x) = M.neg (M.smul c x) := by
  apply km_eq_neg_of_add_eq_zero
  rw [← M.smul_add, M.add_left_neg, km_smul_zero]

private theorem signSmul_zero {K : CRing} (M : KMod K) (n : Nat) :
    signSmul M n M.zero = M.zero := by
  dsimp only [signSmul]
  split
  · rfl
  · exact km_neg_zero M

private theorem signSmul_add {K : CRing} (M : KMod K) (n : Nat) (x y : M.Carrier) :
    signSmul M n (M.add x y) = M.add (signSmul M n x) (signSmul M n y) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact km_neg_add M x y

private theorem signSmul_neg {K : CRing} (M : KMod K) (n : Nat) (x : M.Carrier) :
    signSmul M n (M.neg x) = M.neg (signSmul M n x) := by
  dsimp only [signSmul]
  split
  · rfl
  · rfl

private theorem signSmul_sub {K : CRing} (M : KMod K) (n : Nat) (x y : M.Carrier) :
    signSmul M n (M.sub x y) = M.sub (signSmul M n x) (signSmul M n y) := by
  dsimp only [KMod.sub]
  rw [signSmul_add, signSmul_neg]

private theorem signSmul_smul {K : CRing} (M : KMod K) (n : Nat) (c : K.Carrier) (x : M.Carrier) :
    signSmul M n (M.smul c x) = M.smul c (signSmul M n x) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact (km_smul_neg M c x).symm

private theorem signSmul_map {K : CRing} {M N : KMod K} (f : KHom M N) (n : Nat) (x : M.Carrier) :
    f.toFun (signSmul M n x) = signSmul N n (f.toFun x) := by
  dsimp only [signSmul]
  split
  · rfl
  · exact khom_map_neg f x

private theorem signSmul_succ {K : CRing} (M : KMod K) (n : Nat) (x : M.Carrier) :
    signSmul M (n + 1) x = M.neg (signSmul M n x) := by
  dsimp only [signSmul]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_pos h]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_pos h1, if_neg h, km_neg_neg]

private theorem signSmul_invol {K : CRing} (M : KMod K) (n : Nat) (x : M.Carrier) :
    signSmul M n (signSmul M n x) = x := by
  dsimp only [signSmul]
  split
  · rfl
  · exact km_neg_neg M x

private theorem signSmul_add_deg {K : CRing} (M : KMod K) (p q : Nat) (x : M.Carrier) :
    signSmul M (p + q) x = signSmul M p (signSmul M q x) := by
  dsimp only [signSmul]
  by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
  · have hpq : (p + q) % 2 = 0 := by omega
    rw [if_pos hpq, if_pos hp, if_pos hq]
  · have hpq : (p + q) % 2 ≠ 0 := by omega
    rw [if_neg hpq, if_pos hp, if_neg hq]
  · have hpq : (p + q) % 2 ≠ 0 := by omega
    rw [if_neg hpq, if_neg hp, if_pos hq]
  · have hpq : (p + q) % 2 = 0 := by omega
    rw [if_pos hpq, if_neg hp, if_neg hq, km_neg_neg]

/-! ### `pshCast` helpers -/

private theorem pshCast_refl {K : CRing} {C : SmallCat} (F : PShComplex K C)
    (m : Nat) (U : C.Obj) (x : ((F.obj m).sec U).Carrier) :
    pshCast F rfl U x = x := rfl

private theorem pshCast_trans {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 m3 : Nat} (h12 : m1 = m2) (h23 : m2 = m3) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    pshCast F h23 U (pshCast F h12 U x) = pshCast F (h12.trans h23) U x := by
  subst h12; subst h23; rfl

private theorem pshCast_eq_hom {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    ((pshCastHom F h).app U).toFun x = pshCast F h U x := by
  subst h; rfl

private theorem pshCast_zero {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) :
    pshCast F h U ((F.obj m1).sec U).zero = ((F.obj m2).sec U).zero := by
  subst h; rfl

private theorem pshCast_add {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x y : ((F.obj m1).sec U).Carrier) :
    pshCast F h U (((F.obj m1).sec U).add x y) =
      ((F.obj m2).sec U).add (pshCast F h U x) (pshCast F h U y) := by
  subst h; rfl

private theorem pshCast_neg {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    pshCast F h U (((F.obj m1).sec U).neg x) = ((F.obj m2).sec U).neg (pshCast F h U x) := by
  subst h; rfl

private theorem pshCast_sub {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x y : ((F.obj m1).sec U).Carrier) :
    pshCast F h U (((F.obj m1).sec U).sub x y) =
      ((F.obj m2).sec U).sub (pshCast F h U x) (pshCast F h U y) := by
  subst h; rfl

private theorem pshCast_signSmul {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (k : Nat) (x : ((F.obj m1).sec U).Carrier) :
    pshCast F h U (signSmul ((F.obj m1).sec U) k x) =
      signSmul ((F.obj m2).sec U) k (pshCast F h U x) := by
  subst h; rfl

private theorem pshCast_d {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    ((F.d m2).app U).toFun (pshCast F h U x) =
      pshCast F (congrArg (· + 1) h) U (((F.d m1).app U).toFun x) := by
  subst h; rfl

private theorem pshCast_chainMap {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (q : PShChainMap F G) {m1 m2 : Nat} (h : m1 = m2) (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) :
    ((q.map m2).app U).toFun (pshCast F h U x) =
      pshCast G h U (((q.map m1).app U).toFun x) := by
  subst h; rfl

private theorem pshCast_homComp_app {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} (f : HomCochain F G p) {n1 n2 : Nat} (h : n1 = n2)
    (U : C.Obj) (x : ((F.obj n1).sec U).Carrier) :
    ((f.comp n2).app U).toFun (pshCast F h U x) =
      pshCast G (congrArg (· + p) h) U (((f.comp n1).app U).toFun x) := by
  subst h; rfl

private theorem pshCast_mul_right {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (p : Nat) {q1 q2 : Nat} (hq : q1 = q2) (U : C.Obj)
    (a : ((A.cpx.obj p).sec U).Carrier) (b : ((A.cpx.obj q1).sec U).Carrier) :
    A.mul p q2 U a (pshCast A.cpx hq U b) =
      pshCast A.cpx (congrArg (p + ·) hq) U (A.mul p q1 U a b) := by
  subst hq; rfl

private def homCast {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p1 p2 : Nat} (h : p1 = p2) (f : HomCochain F G p1) : HomCochain F G p2 := by
  subst h; exact f

private theorem homCast_app {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p1 p2 : Nat} (h : p1 = p2) (f : HomCochain F G p1)
    (n : Nat) (U : C.Obj) (x : ((F.obj n).sec U).Carrier) :
    (((homCast h f).comp n).app U).toFun x =
      pshCast G (congrArg (n + ·) h) U (((f.comp n).app U).toFun x) := by
  subst h; rfl

/-! ### `HomCochain` arithmetic -/

private def zeroHomCochain {K : CRing} {C : SmallCat} (F G : PShComplex K C) (p : Nat) :
    HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun _ => ((G.obj (n + p)).sec U).zero
          map_add := fun _ _ => (((G.obj (n + p)).sec U).zero_add _).symm
          map_smul := fun c _ => (km_smul_zero ((G.obj (n + p)).sec U) c).symm }
      naturality := fun u _ => (zeroGlobalSec (G.obj (n + p))).compat u }

private def zeroHomNeg1 {K : CRing} {C : SmallCat} (F G : PShComplex K C) :
    HomNeg1 F G where
  comp n :=
    { app := fun U =>
        { toFun := fun _ => ((G.obj n).sec U).zero
          map_add := fun _ _ => (((G.obj n).sec U).zero_add _).symm
          map_smul := fun c _ => (km_smul_zero ((G.obj n).sec U) c).symm }
      naturality := fun u _ => (zeroGlobalSec (G.obj n)).compat u }

private def addHomCochain {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) : HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun x =>
            ((G.obj (n + p)).sec U).add (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x)
          map_add := fun x y => by
            rw [((f.comp n).app U).map_add, ((g.comp n).app U).map_add, km_add_four]
          map_smul := fun c x => by
            rw [((f.comp n).app U).map_smul, ((g.comp n).app U).map_smul, ((G.obj (n + p)).sec U).smul_add] }
      naturality := fun u x => by
        rw [((G.obj (n + p)).res u).map_add, (f.comp n).naturality u, (g.comp n).naturality u] }

private def negHomCochain {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f : HomCochain F G p) : HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun x => ((G.obj (n + p)).sec U).neg (((f.comp n).app U).toFun x)
          map_add := fun x y => by rw [((f.comp n).app U).map_add, km_neg_add]
          map_smul := fun c x => by rw [((f.comp n).app U).map_smul, km_smul_neg] }
      naturality := fun u x => by rw [khom_map_neg, (f.comp n).naturality u] }

private def signHomCochain {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (k : Nat) (f : HomCochain F G p) : HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun x => signSmul ((G.obj (n + p)).sec U) k (((f.comp n).app U).toFun x)
          map_add := fun x y => by rw [((f.comp n).app U).map_add, signSmul_add]
          map_smul := fun c x => by rw [((f.comp n).app U).map_smul, signSmul_smul] }
      naturality := fun u x => by rw [signSmul_map, (f.comp n).naturality u] }

private def addHomNeg1 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h1 h2 : HomNeg1 F G) : HomNeg1 F G where
  comp n :=
    { app := fun U =>
        { toFun := fun x =>
            ((G.obj n).sec U).add (((h1.comp n).app U).toFun x) (((h2.comp n).app U).toFun x)
          map_add := fun x y => by
            rw [((h1.comp n).app U).map_add, ((h2.comp n).app U).map_add, km_add_four]
          map_smul := fun c x => by
            rw [((h1.comp n).app U).map_smul, ((h2.comp n).app U).map_smul, ((G.obj n).sec U).smul_add] }
      naturality := fun u x => by
        rw [((G.obj n).res u).map_add, (h1.comp n).naturality u, (h2.comp n).naturality u] }

private def negHomNeg1 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h : HomNeg1 F G) : HomNeg1 F G where
  comp n :=
    { app := fun U =>
        { toFun := fun x => ((G.obj n).sec U).neg (((h.comp n).app U).toFun x)
          map_add := fun x y => by rw [((h.comp n).app U).map_add, km_neg_add]
          map_smul := fun c x => by rw [((h.comp n).app U).map_smul, km_smul_neg] }
      naturality := fun u x => by rw [khom_map_neg, (h.comp n).naturality u] }

private theorem homDiff_add {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) :
    HomEq (homDiff (addHomCochain f g)) (addHomCochain (homDiff f) (homDiff g)) := fun n U x => by
  let M := (G.obj (n + p + 1)).sec U
  change M.sub
      (((G.d (n + p)).app U).toFun (((G.obj (n + p)).sec U).add (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x)))
      (signSmul M p (pshCast G (by omega) U (((G.obj (n + 1 + p)).sec U).add
        (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))
        (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
  rw [((G.d (n + p)).app U).map_add, pshCast_add, signSmul_add]
  dsimp only [KMod.sub]
  rw [km_neg_add, km_add_four]
  rfl

private theorem homDiff_neg {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f : HomCochain F G p) :
    HomEq (homDiff (negHomCochain f)) (negHomCochain (homDiff f)) := fun n U x => by
  let M := (G.obj (n + p + 1)).sec U
  change M.sub
      (((G.d (n + p)).app U).toFun (((G.obj (n + p)).sec U).neg (((f.comp n).app U).toFun x)))
      (signSmul M p (pshCast G (by omega) U (((G.obj (n + 1 + p)).sec U).neg
        (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
  rw [khom_map_neg, pshCast_neg, signSmul_neg]
  change M.add (M.neg (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x)))
      (M.neg (M.neg (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))) =
    M.neg (M.add (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
      (M.neg (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))))
  rw [km_neg_add]

private theorem homDiff_sub {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) :
    HomEq (homDiff (subHomCochain f g)) (subHomCochain (homDiff f) (homDiff g)) := fun n U x => by
  let M := (G.obj (n + p + 1)).sec U
  change M.sub
      (((G.d (n + p)).app U).toFun (((G.obj (n + p)).sec U).sub (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x)))
      (signSmul M p (pshCast G (by omega) U (((G.obj (n + 1 + p)).sec U).sub
        (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))
        (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
  rw [khom_map_sub, pshCast_sub, signSmul_sub]
  change M.add
      (M.add (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
        (M.neg (((G.d (n + p)).app U).toFun (((g.comp n).app U).toFun x))))
      (M.neg (M.add (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))
        (M.neg (signSmul M p (pshCast G (by omega) U (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))))) =
    M.add
      (M.add (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
        (M.neg (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))))
      (M.neg (M.add (((G.d (n + p)).app U).toFun (((g.comp n).app U).toFun x))
        (M.neg (signSmul M p (pshCast G (by omega) U (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))))
  rw [km_neg_add, km_neg_add, km_add_four]

private theorem homDiff_sign {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (k : Nat) (f : HomCochain F G p) :
    HomEq (homDiff (signHomCochain k f)) (signHomCochain k (homDiff f)) := fun n U x => by
  let M := (G.obj (n + p + 1)).sec U
  change M.sub
      (((G.d (n + p)).app U).toFun (signSmul ((G.obj (n + p)).sec U) k (((f.comp n).app U).toFun x)))
      (signSmul M p (pshCast G (by omega) U (signSmul ((G.obj (n + 1 + p)).sec U) k
        (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
  rw [signSmul_map, pshCast_signSmul]
  have hcomm : signSmul M p (signSmul M k
      (pshCast G (by omega : n + 1 + p = n + (p + 1)) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))) =
    signSmul M k (signSmul M p
      (pshCast G (by omega : n + 1 + p = n + (p + 1)) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))) := by
    rw [← signSmul_add_deg, ← signSmul_add_deg, Nat.add_comm]
  rw [hcomm, ← signSmul_sub]
  rfl

private theorem homDiffNeg1_add {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h1 h2 : HomNeg1 F G) :
    HomEq (homDiffNeg1 (addHomNeg1 h1 h2)) (addHomCochain (homDiffNeg1 h1) (homDiffNeg1 h2)) := by
  intro n U x
  cases n with
  | zero => rfl
  | succ m =>
    change ((G.obj (m + 1)).sec U).add
        (((G.d m).app U).toFun (((G.obj m).sec U).add (((h1.comp m).app U).toFun x) (((h2.comp m).app U).toFun x)))
        (((G.obj (m + 1)).sec U).add
          (((h1.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x))
          (((h2.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x))) = _
    rw [((G.d m).app U).map_add, km_add_four]
    rfl

private theorem homDiffNeg1_neg {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h : HomNeg1 F G) :
    HomEq (homDiffNeg1 (negHomNeg1 h)) (negHomCochain (homDiffNeg1 h)) := by
  intro n U x
  cases n with
  | zero => rfl
  | succ m =>
    change ((G.obj (m + 1)).sec U).add
        (((G.d m).app U).toFun (((G.obj m).sec U).neg (((h.comp m).app U).toFun x)))
        (((G.obj (m + 1)).sec U).neg (((h.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x))) = _
    rw [khom_map_neg, ← km_neg_add]
    rfl

private theorem homDiffNeg1_zero {K : CRing} {C : SmallCat} (F G : PShComplex K C) :
    HomEq (zeroHomCochain F G 0) (homDiffNeg1 (zeroHomNeg1 F G)) := by
  intro n U x
  cases n with
  | zero => rfl
  | succ m =>
    change ((G.obj (m + 1)).sec U).zero =
      ((G.obj (m + 1)).sec U).add (((G.d m).app U).toFun ((G.obj m).sec U).zero) ((G.obj (m + 1)).sec U).zero
    rw [khom_map_zero, ((G.obj (m + 1)).sec U).zero_add]

private theorem isHomCoboundary_congr {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p} (hfg : HomEq f g) (hf : IsHomCoboundary f) :
    IsHomCoboundary g := by
  cases p with
  | zero => rcases hf with ⟨u, hu⟩; exact ⟨u, fun n U x => (hfg n U x).symm.trans (hu n U x)⟩
  | succ m => rcases hf with ⟨u, hu⟩; exact ⟨u, fun n U x => (hfg n U x).symm.trans (hu n U x)⟩

private theorem isHomCoboundary_zero {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} (f : HomCochain F G p)
    (hf : ∀ n U x, ((f.comp n).app U).toFun x = ((G.obj (n + p)).sec U).zero) :
    IsHomCoboundary f := by
  cases p with
  | zero => exact ⟨zeroHomNeg1 F G, fun n U x => (hf n U x).trans (homDiffNeg1_zero F G n U x)⟩
  | succ m =>
    refine ⟨zeroHomCochain F G m, fun n U x => ?_⟩
    rw [hf n U x]
    let M := (G.obj (n + m + 1)).sec U
    change M.zero = M.sub (((G.d (n + m)).app U).toFun ((G.obj (n + m)).sec U).zero)
        (signSmul M m (pshCast G (by omega) U ((G.obj (n + 1 + m)).sec U).zero))
    rw [khom_map_zero, pshCast_zero, signSmul_zero, km_sub_self]

private theorem isHomCoboundary_add {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p}
    (hf : IsHomCoboundary f) (hg : IsHomCoboundary g) :
    IsHomCoboundary (addHomCochain f g) := by
  cases p with
  | zero =>
    rcases hf with ⟨u, hu⟩; rcases hg with ⟨v, hv⟩
    refine ⟨addHomNeg1 u v, fun n U x => ?_⟩
    change ((G.obj (n + 0)).sec U).add (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x) = _
    rw [hu n U x, hv n U x]; exact (homDiffNeg1_add u v n U x).symm
  | succ m =>
    rcases hf with ⟨u, hu⟩; rcases hg with ⟨v, hv⟩
    refine ⟨addHomCochain u v, fun n U x => ?_⟩
    change ((G.obj (n + (m + 1))).sec U).add (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x) = _
    rw [hu n U x, hv n U x]; exact (homDiff_add u v n U x).symm

private theorem isHomCoboundary_neg {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f : HomCochain F G p} (hf : IsHomCoboundary f) :
    IsHomCoboundary (negHomCochain f) := by
  cases p with
  | zero =>
    rcases hf with ⟨u, hu⟩
    refine ⟨negHomNeg1 u, fun n U x => ?_⟩
    change ((G.obj (n + 0)).sec U).neg (((f.comp n).app U).toFun x) = _
    rw [hu n U x]; exact (homDiffNeg1_neg u n U x).symm
  | succ m =>
    rcases hf with ⟨u, hu⟩
    refine ⟨negHomCochain u, fun n U x => ?_⟩
    change ((G.obj (n + (m + 1))).sec U).neg (((f.comp n).app U).toFun x) = _
    rw [hu n U x]; exact (homDiff_neg u n U x).symm

private theorem homCohom_of_eq {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p} (h : HomEq f g) : HomCohom f g :=
  isHomCoboundary_zero (subHomCochain f g) (fun n U x => by
    change ((G.obj (n + p)).sec U).sub (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x) = _
    rw [h n U x]; exact km_sub_self _ _)

private theorem homCohom_symm {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p} (h : HomCohom f g) : HomCohom g f :=
  isHomCoboundary_congr (fun n U _ => km_neg_sub ((G.obj (n + p)).sec U) _ _) (isHomCoboundary_neg h)

private theorem homCohom_trans {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g h : HomCochain F G p} (hfg : HomCohom f g) (hgh : HomCohom g h) :
    HomCohom f h :=
  isHomCoboundary_congr (fun n U _ => km_sub_add_sub ((G.obj (n + p)).sec U) _ _ _)
    (isHomCoboundary_add hfg hgh)

private theorem isHomCocycle_sub {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    {p : Nat} {f g : HomCochain F G p} (hf : IsHomCocycle f) (hg : IsHomCocycle g) :
    IsHomCocycle (subHomCochain f g) := fun n U x => by
  rw [homDiff_sub f g n U x]
  change ((G.obj (n + (p + 1))).sec U).sub (((homDiff f).comp n).app U |>.toFun x)
      (((homDiff g).comp n).app U |>.toFun x) = _
  rw [hf n U x, hg n U x, km_sub_self]

private theorem isGlobalCoboundary_congr {K : CRing} {C : SmallCat} (F : PShComplex K C)
    {p : Nat} {s t : GlobalSec (F.obj p)} (h : ∀ U, s.val U = t.val U)
    (hs : IsGlobalCoboundary F s) : IsGlobalCoboundary F t := by
  cases p with
  | zero => intro U; rw [← h U]; exact hs U
  | succ m => rcases hs with ⟨u, hu⟩; exact ⟨u, fun U => (h U).symm.trans (hu U)⟩

/-! ### `preComp`, `postComp`, and `evalAtOne` compatibility -/

private theorem postComp_diff {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap G H) {p : Nat} (f : HomCochain F G p) :
    HomEq (homDiff (postComp q f)) (postComp q (homDiff f)) := fun n U x => by
  change ((H.obj (n + (p + 1))).sec U).sub
      (((H.d (n + p)).app U).toFun (((q.map (n + p)).app U).toFun (((f.comp n).app U).toFun x)))
      (signSmul ((H.obj (n + (p + 1))).sec U) p
        (pshCast H (by omega : n + 1 + p = n + (p + 1)) U
          (((q.map (n + 1 + p)).app U).toFun (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) =
    ((q.map (n + (p + 1))).app U).toFun
      (((G.obj (n + (p + 1))).sec U).sub
        (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
        (signSmul ((G.obj (n + (p + 1))).sec U) p
          (pshCast G (by omega : n + 1 + p = n + (p + 1)) U
            (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))
  rw [khom_map_sub, signSmul_map, pshCast_chainMap q (by omega : n + 1 + p = n + (p + 1))]
  have hqc : ((H.d (n + p)).app U).toFun (((q.map (n + p)).app U).toFun (((f.comp n).app U).toFun x)) =
      ((q.map (n + (p + 1))).app U).toFun (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x)) :=
    q.comm (n + p) U (((f.comp n).app U).toFun x)
  rw [hqc]

private theorem preComp_diff {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap F G) {p : Nat} (g : HomCochain G H p) :
    HomEq (homDiff (preComp q g)) (preComp q (homDiff g)) := fun n U x => by
  change ((H.obj (n + (p + 1))).sec U).sub
      (((H.d (n + p)).app U).toFun (((g.comp n).app U).toFun (((q.map n).app U).toFun x)))
      (signSmul ((H.obj (n + (p + 1))).sec U) p
        (pshCast H (by omega : n + 1 + p = n + (p + 1)) U
          (((g.comp (n + 1)).app U).toFun (((q.map (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) =
    ((H.obj (n + (p + 1))).sec U).sub
      (((H.d (n + p)).app U).toFun (((g.comp n).app U).toFun (((q.map n).app U).toFun x)))
      (signSmul ((H.obj (n + (p + 1))).sec U) p
        (pshCast H (by omega : n + 1 + p = n + (p + 1)) U
          (((g.comp (n + 1)).app U).toFun (((G.d n).app U).toFun (((q.map n).app U).toFun x)))))
  rw [← q.comm n U x]

private theorem postComp_cocycle {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap G H) {p : Nat} {f : HomCochain F G p} (hf : IsHomCocycle f) :
    IsHomCocycle (postComp q f) := fun n U x => by
  rw [postComp_diff q f n U x]
  change ((q.map (n + (p + 1))).app U).toFun (((homDiff f).comp n).app U |>.toFun x) = _
  rw [hf n U x, khom_map_zero]

private theorem preComp_cocycle {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap F G) {p : Nat} {g : HomCochain G H p} (hg : IsHomCocycle g) :
    IsHomCocycle (preComp q g) := fun n U x => by
  rw [preComp_diff q g n U x]
  exact hg n U (((q.map n).app U).toFun x)

private theorem preComp_sub {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap F G) {p : Nat} (g1 g2 : HomCochain G H p) :
    HomEq (preComp q (subHomCochain g1 g2)) (subHomCochain (preComp q g1) (preComp q g2)) :=
  fun _ _ _ => rfl

private theorem evalAtOne_diff {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    {p : Nat} (f : HomCochain A.cpx I p) (U : C.Obj) :
    (evalAtOne A I (homDiff f)).val U = (globalDiff I p (evalAtOne A I f)).val U := by
  change pshCast I (by omega : 0 + (p + 1) = p + 1) U
      (((I.obj (0 + (p + 1))).sec U).sub
        (((I.d (0 + p)).app U).toFun (((f.comp 0).app U).toFun (A.unit.val U)))
        (signSmul ((I.obj (0 + (p + 1))).sec U) p
          (pshCast I (by omega : 0 + 1 + p = 0 + (p + 1)) U
            (((f.comp 1).app U).toFun (((A.cpx.d 0).app U).toFun (A.unit.val U)))))) =
    ((I.d p).app U).toFun (pshCast I (by omega : 0 + p = p) U (((f.comp 0).app U).toFun (A.unit.val U)))
  rw [A.d_unit U, khom_map_zero, pshCast_zero, signSmul_zero, km_sub_zero,
      pshCast_d I (by omega : 0 + p = p) U]

private theorem evalAtOne_diffNeg1 {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    (h : HomNeg1 A.cpx I) (U : C.Obj) :
    (evalAtOne A I (homDiffNeg1 h)).val U = ((I.obj 0).sec U).zero := by
  change ((h.comp 0).app U).toFun (((A.cpx.d 0).app U).toFun (A.unit.val U)) = _
  rw [A.d_unit U, khom_map_zero]

private theorem evalAtOne_sub {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    {p : Nat} (f g : HomCochain A.cpx I p) (U : C.Obj) :
    (evalAtOne A I (subHomCochain f g)).val U =
      (subGlobalSec (evalAtOne A I f) (evalAtOne A I g)).val U := by
  change pshCast I (by omega : 0 + p = p) U
      (((I.obj (0 + p)).sec U).sub (((f.comp 0).app U).toFun (A.unit.val U))
        (((g.comp 0).app U).toFun (A.unit.val U))) = _
  exact pshCast_sub I (by omega : 0 + p = p) U _ _

private theorem evalAtOne_cocycle {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    {p : Nat} {f : HomCochain A.cpx I p} (hf : IsHomCocycle f) :
    IsGlobalCocycle I (evalAtOne A I f) := fun U => by
  rw [← evalAtOne_diff A I f U]
  change pshCast I (by omega : 0 + (p + 1) = p + 1) U
      (((homDiff f).comp 0).app U |>.toFun (A.unit.val U)) = _
  rw [hf 0 U (A.unit.val U), pshCast_zero]

private theorem evalAtOne_coboundary {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C)
    {p : Nat} {f : HomCochain A.cpx I p} (hf : IsHomCoboundary f) :
    IsGlobalCoboundary I (evalAtOne A I f) := by
  cases p with
  | zero =>
    rcases hf with ⟨h, hh⟩
    intro U
    change ((f.comp 0).app U).toFun (A.unit.val U) = _
    rw [hh 0 U (A.unit.val U)]
    exact evalAtOne_diffNeg1 A I h U
  | succ m =>
    rcases hf with ⟨h, hh⟩
    refine ⟨evalAtOne A I h, fun U => ?_⟩
    rw [← evalAtOne_diff A I h U]
    change pshCast I (by omega : 0 + (m + 1) = m + 1) U (((f.comp 0).app U).toFun (A.unit.val U)) =
      pshCast I (by omega : 0 + (m + 1) = m + 1) U (((homDiff h).comp 0).app U |>.toFun (A.unit.val U))
    rw [hh 0 U (A.unit.val U)]

private theorem evalAtQOne_coboundary {K : CRing} {C : SmallCat} {A : PShDGA K C}
    {I : PShComplex K C} (q : PShChainMap A.cpx I) {p : Nat}
    {g : HomCochain I I p} (hg : IsHomCoboundary g) :
    IsGlobalCoboundary I (evalAtQOne q g) := by
  apply evalAtOne_coboundary A I
  cases p with
  | zero =>
    rcases hg with ⟨h, hh⟩
    refine ⟨{ comp := fun n => compPShHom (h.comp n) (q.map (n + 1)) }, fun n U x => ?_⟩
    change ((g.comp n).app U).toFun (((q.map n).app U).toFun x) = _
    rw [hh n U (((q.map n).app U).toFun x)]
    cases n with
    | zero =>
      change ((h.comp 0).app U).toFun (((I.d 0).app U).toFun (((q.map 0).app U).toFun x)) =
        ((h.comp 0).app U).toFun (((q.map 1).app U).toFun (((A.cpx.d 0).app U).toFun x))
      rw [q.comm 0 U x]
    | succ m =>
      change ((I.obj (m + 1)).sec U).add
          (((I.d m).app U).toFun (((h.comp m).app U).toFun (((q.map (m + 1)).app U).toFun x)))
          (((h.comp (m + 1)).app U).toFun (((I.d (m + 1)).app U).toFun (((q.map (m + 1)).app U).toFun x))) =
        ((I.obj (m + 1)).sec U).add
          (((I.d m).app U).toFun (((h.comp m).app U).toFun (((q.map (m + 1)).app U).toFun x)))
          (((h.comp (m + 1)).app U).toFun (((q.map (m + 2)).app U).toFun (((A.cpx.d (m + 1)).app U).toFun x)))
      rw [q.comm (m + 1) U x]
  | succ m =>
    rcases hg with ⟨h, hh⟩
    refine ⟨preComp q h, fun n U x => ?_⟩
    rw [preComp_diff q h n U x]
    exact hh n U (((q.map n).app U).toFun x)

/-! ### Yoneda composition Leibniz rule and coboundary absorption -/

private theorem homComp_diff {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    {p q : Nat} (f : HomCochain G H p) (g : HomCochain F G q) :
    HomEq (homDiff (homComp f g))
      (addHomCochain
        (homCast (by omega : p + 1 + q = p + q + 1) (homComp (homDiff f) g))
        (signHomCochain p (@homComp K C F G H p (q + 1) f (homDiff g)))) := fun n U x => by
  let M := (H.obj (n + (p + q + 1))).sec U
  let t1 : M.Carrier :=
    pshCast H (by omega : n + q + p + 1 = n + (p + q + 1)) U
      (((H.d (n + q + p)).app U).toFun (((f.comp (n + q)).app U).toFun (((g.comp n).app U).toFun x)))
  let t2 : M.Carrier :=
    signSmul M p (pshCast H (by omega : n + q + 1 + p = n + (p + q + 1)) U
      (((f.comp (n + q + 1)).app U).toFun (((G.d (n + q)).app U).toFun (((g.comp n).app U).toFun x))))
  let t3 : M.Carrier :=
    signSmul M (p + q) (pshCast H (by omega : n + 1 + q + p = n + (p + q + 1)) U
      (((f.comp (n + 1 + q)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))
  have hlhs : (((homDiff (homComp f g)).comp n).app U).toFun x = M.sub t1 t3 := by
    change M.sub
        (((H.d (n + (p + q))).app U).toFun
          (((pshCastHom H (by omega : n + q + p = n + (p + q))).app U).toFun
            (((f.comp (n + q)).app U).toFun (((g.comp n).app U).toFun x))))
        (signSmul M (p + q) (pshCast H (by omega : n + 1 + (p + q) = n + (p + q + 1)) U
          (((pshCastHom H (by omega : n + 1 + q + p = n + 1 + (p + q))).app U).toFun
            (((f.comp (n + 1 + q)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))) = _
    rw [pshCast_eq_hom, pshCast_d H (by omega : n + q + p = n + (p + q)),
        pshCast_eq_hom, pshCast_trans]
  have hr1 : (((homCast (by omega : p + 1 + q = p + q + 1) (homComp (homDiff f) g)).comp n).app U).toFun x =
      M.sub t1 t2 := by
    rw [homCast_app]
    change pshCast H (by omega : n + (p + 1 + q) = n + (p + q + 1)) U
        (((pshCastHom H (by omega : n + q + (p + 1) = n + (p + 1 + q))).app U).toFun
          (((H.obj (n + q + (p + 1))).sec U).sub
            (((H.d (n + q + p)).app U).toFun (((f.comp (n + q)).app U).toFun (((g.comp n).app U).toFun x)))
            (signSmul ((H.obj (n + q + (p + 1))).sec U) p
              (pshCast H (by omega : n + q + 1 + p = n + q + (p + 1)) U
                (((f.comp (n + q + 1)).app U).toFun (((G.d (n + q)).app U).toFun (((g.comp n).app U).toFun x))))))) = _
    rw [pshCast_eq_hom, pshCast_trans, pshCast_sub, pshCast_signSmul, pshCast_trans]
  have hr2 : (((signHomCochain p (homComp f (homDiff g))).comp n).app U).toFun x = M.sub t2 t3 := by
    change signSmul M p
        (((pshCastHom H (by omega : n + (q + 1) + p = n + (p + (q + 1)))).app U).toFun
          (((f.comp (n + (q + 1))).app U).toFun
            (((G.obj (n + (q + 1))).sec U).sub
              (((G.d (n + q)).app U).toFun (((g.comp n).app U).toFun x))
              (signSmul ((G.obj (n + (q + 1))).sec U) q
                (pshCast G (by omega : n + 1 + q = n + (q + 1)) U
                  (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))))) = _
    rw [khom_map_sub, signSmul_map, pshCast_homComp_app f (by omega : n + 1 + q = n + (q + 1)),
        pshCast_eq_hom, pshCast_sub, pshCast_signSmul, pshCast_trans]
    change signSmul M p (M.sub
      (pshCast H (by omega : n + q + 1 + p = n + (p + q + 1)) U
        (((f.comp (n + (q + 1))).app U).toFun (((G.d (n + q)).app U).toFun (((g.comp n).app U).toFun x))))
      (signSmul M q
        (pshCast H (by omega : n + 1 + q + p = n + (p + q + 1)) U
          (((f.comp (n + 1 + q)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))) = M.sub t2 t3
    rw [signSmul_sub, ← signSmul_add_deg]
    rfl
  change (((homDiff (homComp f g)).comp n).app U).toFun x =
    M.add (((homCast (by omega : p + 1 + q = p + q + 1) (homComp (homDiff f) g)).comp n).app U |>.toFun x)
      (((signHomCochain p (homComp f (homDiff g))).comp n).app U |>.toFun x)
  rw [hlhs, hr1, hr2, km_sub_add_sub]

private theorem homComp_cocycle {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    {p q : Nat} {f : HomCochain G H p} {g : HomCochain F G q}
    (hf : IsHomCocycle f) (hg : IsHomCocycle g) :
    IsHomCocycle (homComp f g) := fun n U x => by
  rw [homComp_diff f g n U x]
  let M := (H.obj (n + (p + q + 1))).sec U
  have h1 : (((homCast (by omega : p + 1 + q = p + q + 1) (homComp (homDiff f) g)).comp n).app U).toFun x = M.zero := by
    rw [homCast_app]
    change pshCast H (by omega) U (((pshCastHom H (by omega)).app U).toFun
      (((homDiff f).comp (n + q)).app U |>.toFun (((g.comp n).app U).toFun x))) = M.zero
    rw [hf (n + q) U _, pshCast_eq_hom, pshCast_zero, pshCast_zero]
  have h2 : (((signHomCochain p (homComp f (homDiff g))).comp n).app U).toFun x = M.zero := by
    change signSmul M p (((pshCastHom H (by omega)).app U).toFun
      (((f.comp (n + (q + 1))).app U).toFun (((homDiff g).comp n).app U |>.toFun x))) = M.zero
    rw [hg n U x, khom_map_zero, pshCast_eq_hom, pshCast_zero, signSmul_zero]
  change M.add _ _ = M.zero
  rw [h1, h2, M.zero_add]

private theorem homComp_coboundary_right {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    {p q : Nat} {f : HomCochain G H p} {g : HomCochain F G q}
    (hf : IsHomCocycle f) (hg : IsHomCoboundary g) :
    IsHomCoboundary (homComp f g) := by
  cases q with
  | zero =>
    rcases hg with ⟨t, ht⟩
    cases p with
    | zero =>
      refine ⟨{ comp := fun n => compPShHom (f.comp n) (t.comp n) }, fun n U x => ?_⟩
      change ((f.comp n).app U).toFun (((g.comp n).app U).toFun x) = _
      rw [ht n U x]
      cases n with
      | zero => rfl
      | succ m =>
        change ((f.comp (m + 1)).app U).toFun (((G.obj (m + 1)).sec U).add
            (((G.d m).app U).toFun (((t.comp m).app U).toFun x))
            (((t.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x))) =
          ((H.obj (m + 1)).sec U).add
            (((H.d m).app U).toFun (((f.comp m).app U).toFun (((t.comp m).app U).toFun x)))
            (((f.comp (m + 1)).app U).toFun (((t.comp (m + 1)).app U).toFun (((F.d (m + 1)).app U).toFun x)))
        rw [((f.comp (m + 1)).app U).map_add]
        have hfc := km_eq_of_sub_eq_zero ((H.obj (m + 1)).sec U) _ _ (hf m U (((t.comp m).app U).toFun x))
        change ((H.d m).app U).toFun (((f.comp m).app U).toFun (((t.comp m).app U).toFun x)) =
          ((f.comp (m + 1)).app U).toFun (((G.d m).app U).toFun (((t.comp m).app U).toFun x)) at hfc
        rw [hfc]
    | succ m =>
      let u : HomCochain F H m :=
        { comp := fun n => match n with
            | 0 => (zeroHomCochain F H m).comp 0
            | k + 1 =>
              { app := fun U =>
                  { toFun := fun x =>
                      signSmul ((H.obj (k + 1 + m)).sec U) (m + 1)
                        (pshCast H (by omega : k + (m + 1) = k + 1 + m) U
                          (((f.comp k).app U).toFun (((t.comp k).app U).toFun x)))
                    map_add := fun x y => by
                      rw [((t.comp k).app U).map_add, ((f.comp k).app U).map_add, pshCast_add, signSmul_add]
                    map_smul := fun c x => by
                      rw [((t.comp k).app U).map_smul, ((f.comp k).app U).map_smul,
                          show ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : ((H.obj m1).sec U).Carrier),
                            pshCast H hm U (((H.obj m1).sec U).smul c z) = ((H.obj m2).sec U).smul c (pshCast H hm U z) by
                            intro m1 m2 hm; subst hm; intro z; rfl,
                          signSmul_smul] }
                naturality := fun {U V} v x => by
                  have hcn : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : ((H.obj m1).sec U).Carrier),
                      ((H.obj m2).res v).toFun (pshCast H hm U z) = pshCast H hm V (((H.obj m1).res v).toFun z) := by
                    intro m1 m2 hm; subst hm; intro z; rfl
                  rw [signSmul_map, hcn, (f.comp k).naturality v, (t.comp k).naturality v] } }
      refine ⟨u, fun n U x => ?_⟩
      change ((f.comp n).app U).toFun (((g.comp n).app U).toFun x) = _
      rw [ht n U x]
      cases n with
      | zero =>
        let M := (H.obj (0 + m + 1)).sec U
        change ((f.comp 0).app U).toFun (((t.comp 0).app U).toFun (((F.d 0).app U).toFun x)) =
          M.sub (((H.d (0 + m)).app U).toFun ((H.obj (0 + m)).sec U).zero)
            (signSmul M m
              (pshCast H (by omega : 0 + 1 + m = 0 + m + 1) U
                (signSmul ((H.obj (0 + 1 + m)).sec U) (m + 1)
                  (pshCast H (by omega : 0 + m + 1 = 0 + 1 + m) U
                    (((f.comp 0).app U).toFun (((t.comp 0).app U).toFun (((F.d 0).app U).toFun x)))))))
        rw [khom_map_zero, pshCast_signSmul, pshCast_trans, pshCast_refl,
            signSmul_succ, signSmul_neg, signSmul_invol]
        dsimp only [KMod.sub]
        rw [km_neg_neg, M.zero_add]
      | succ k =>
        let M := (H.obj (k + 1 + m + 1)).sec U
        change ((f.comp (k + 1)).app U).toFun (((G.obj (k + 1)).sec U).add
            (((G.d k).app U).toFun (((t.comp k).app U).toFun x))
            (((t.comp (k + 1)).app U).toFun (((F.d (k + 1)).app U).toFun x))) =
          M.sub
            (((H.d (k + 1 + m)).app U).toFun
              (signSmul ((H.obj (k + 1 + m)).sec U) (m + 1)
                (pshCast H (by omega : k + (m + 1) = k + 1 + m) U
                  (((f.comp k).app U).toFun (((t.comp k).app U).toFun x)))))
            (signSmul M m
              (pshCast H (by omega : k + 2 + m = k + 1 + m + 1) U
                (signSmul ((H.obj (k + 2 + m)).sec U) (m + 1)
                  (pshCast H (by omega : k + 1 + m + 1 = k + 2 + m) U
                    (((f.comp (k + 1)).app U).toFun (((t.comp (k + 1)).app U).toFun (((F.d (k + 1)).app U).toFun x)))))))
        rw [((f.comp (k + 1)).app U).map_add, signSmul_map,
            pshCast_d H (by omega : k + (m + 1) = k + 1 + m),
            pshCast_signSmul, pshCast_trans, pshCast_refl]
        change M.add _ _ = M.sub
          (signSmul M (m + 1) (pshCast H (by omega : k + (m + 1) + 1 = k + 1 + m + 1) U
            (((H.d (k + (m + 1))).app U).toFun (((f.comp k).app U).toFun (((t.comp k).app U).toFun x)))))
          (signSmul M m (signSmul M (m + 1)
            (((f.comp (k + 1)).app U).toFun (((t.comp (k + 1)).app U).toFun (((F.d (k + 1)).app U).toFun x)))))
        rw [signSmul_succ M m (((f.comp (k + 1)).app U).toFun (((t.comp (k + 1)).app U).toFun (((F.d (k + 1)).app U).toFun x))),
            signSmul_neg M m, signSmul_invol M m]
        dsimp only [KMod.sub]
        rw [km_neg_neg]
        have hfc := km_eq_of_sub_eq_zero ((H.obj (k + (m + 2))).sec U) _ _ (hf k U (((t.comp k).app U).toFun x))
        have hfc' := congrArg (fun z => signSmul M (m + 1) (pshCast H (by omega : k + (m + 2) = k + 1 + m + 1) U z)) hfc
        rw [pshCast_signSmul, pshCast_trans, pshCast_refl, signSmul_invol] at hfc'
        rw [hfc']
  | succ q' =>
    rcases hg with ⟨t, ht⟩
    refine ⟨signHomCochain p (homComp f t), fun n U x => ?_⟩
    rw [homDiff_sign p (homComp f t) n U x]
    change (((homCast (by omega : p + (q' + 1) = p + q' + 1) (homComp f g)).comp n).app U).toFun x =
      signSmul ((H.obj (n + (p + q' + 1))).sec U) p (((homDiff (homComp f t)).comp n).app U |>.toFun x)
    rw [homComp_diff f t n U x]
    let M := (H.obj (n + (p + (q' + 1)))).sec U
    have h1 : (((homCast (by omega : p + 1 + q' = p + q' + 1) (homComp (homDiff f) t)).comp n).app U).toFun x = M.zero := by
      rw [homCast_app]
      change pshCast H (by omega) U (((pshCastHom H (by omega)).app U).toFun
        (((homDiff f).comp (n + q')).app U |>.toFun (((t.comp n).app U).toFun x))) = M.zero
      rw [hf (n + q') U _, pshCast_eq_hom, pshCast_zero, pshCast_zero]
    change (((pshCastHom H (by omega)).app U).toFun
        (((f.comp (n + (q' + 1))).app U).toFun (((g.comp n).app U).toFun x))) =
      signSmul M p (M.add _ (signSmul M p (((homComp f (homDiff t)).comp n).app U |>.toFun x)))
    rw [h1, M.zero_add, signSmul_invol, ht n U x]
    rfl

private theorem homComp_coboundary_left {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    {p q : Nat} {f : HomCochain G H p} {g : HomCochain F G q}
    (hf : IsHomCoboundary f) (hg : IsHomCocycle g) :
    IsHomCoboundary (homComp f g) := by
  cases p with
  | zero =>
    rcases hf with ⟨s, hs⟩
    cases q with
    | zero =>
      refine ⟨{ comp := fun n => compPShHom (s.comp n) (g.comp (n + 1)) }, fun n U x => ?_⟩
      change ((f.comp n).app U).toFun (((g.comp n).app U).toFun x) = _
      rw [hs n U (((g.comp n).app U).toFun x)]
      cases n with
      | zero =>
        change ((s.comp 0).app U).toFun (((G.d 0).app U).toFun (((g.comp 0).app U).toFun x)) =
          ((s.comp 0).app U).toFun (((g.comp 1).app U).toFun (((F.d 0).app U).toFun x))
        have hgc := km_eq_of_sub_eq_zero ((G.obj 1).sec U) _ _ (hg 0 U x)
        change ((G.d 0).app U).toFun (((g.comp 0).app U).toFun x) =
          ((g.comp 1).app U).toFun (((F.d 0).app U).toFun x) at hgc
        rw [hgc]
      | succ m =>
        change ((H.obj (m + 1)).sec U).add
            (((H.d m).app U).toFun (((s.comp m).app U).toFun (((g.comp (m + 1)).app U).toFun x)))
            (((s.comp (m + 1)).app U).toFun (((G.d (m + 1)).app U).toFun (((g.comp (m + 1)).app U).toFun x))) =
          ((H.obj (m + 1)).sec U).add
            (((H.d m).app U).toFun (((s.comp m).app U).toFun (((g.comp (m + 1)).app U).toFun x)))
            (((s.comp (m + 1)).app U).toFun (((g.comp (m + 2)).app U).toFun (((F.d (m + 1)).app U).toFun x)))
        have hgc := km_eq_of_sub_eq_zero ((G.obj (m + 2)).sec U) _ _ (hg (m + 1) U x)
        change ((G.d (m + 1)).app U).toFun (((g.comp (m + 1)).app U).toFun x) =
          ((g.comp (m + 2)).app U).toFun (((F.d (m + 1)).app U).toFun x) at hgc
        rw [hgc]
    | succ k =>
      have hzero_add : ∀ (m : Nat) (w : HomCochain F H (0 + m)),
          IsHomCoboundary (homCast (Nat.zero_add m) w) → IsHomCoboundary w := by
        intro m w hw
        have haux : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : HomCochain F H m1),
            IsHomCoboundary (homCast hm z) → IsHomCoboundary z := by
          intro m1 m2 hm; subst hm; intro z hz; exact hz
        exact haux (0 + m) m (Nat.zero_add m) w hw
      apply hzero_add (k + 1) (homComp f g)
      let v : HomCochain F H k :=
        { comp := fun n => compPShHom (s.comp (n + k)) (g.comp n) }
      refine ⟨v, fun n U x => ?_⟩
      rw [homCast_app]
      change pshCast H (by omega : n + (0 + (k + 1)) = n + (k + 1)) U
          (((pshCastHom H (by omega : n + (k + 1) + 0 = n + (0 + (k + 1)))).app U).toFun
            (((f.comp (n + (k + 1))).app U).toFun (((g.comp n).app U).toFun x))) =
        ((H.obj (n + (k + 1))).sec U).sub
          (((H.d (n + k)).app U).toFun (((s.comp (n + k)).app U).toFun (((g.comp n).app U).toFun x)))
          (signSmul ((H.obj (n + (k + 1))).sec U) k
            (pshCast H (by omega : n + 1 + k = n + (k + 1)) U
              (((s.comp (n + 1 + k)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))
      rw [pshCast_eq_hom, pshCast_trans, pshCast_refl, hs (n + (k + 1)) U (((g.comp n).app U).toFun x)]
      have hcast_s : pshCast H (by omega : n + 1 + k = n + (k + 1)) U
          (((s.comp (n + 1 + k)).app U).toFun (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))) =
        ((s.comp (n + k + 1)).app U).toFun
          (pshCast G (by omega : n + 1 + (k + 1) = n + (k + 1) + 1) U
            (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))) := by
        have haux : ∀ (a b : Nat) (hab : a = b) (z : ((G.obj (a + 1)).sec U).Carrier),
            pshCast H hab U (((s.comp a).app U).toFun z) =
              ((s.comp b).app U).toFun (pshCast G (congrArg (· + 1) hab) U z) := by
          intro a b hab; subst hab; intro z; rfl
        exact haux (n + 1 + k) (n + (k + 1)) (by omega) _
      rw [hcast_s]
      have hgc := km_eq_of_sub_eq_zero ((G.obj (n + (k + 2))).sec U) _ _ (hg n U x)
      have hgc' : ((G.d (n + (k + 1))).app U).toFun (((g.comp n).app U).toFun x) =
          signSmul ((G.obj (n + (k + 2))).sec U) (k + 1)
            (pshCast G (by omega : n + 1 + (k + 1) = n + (k + 2)) U
              (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))) := hgc
      change ((H.obj (n + (k + 1))).sec U).add
          (((H.d (n + k)).app U).toFun (((s.comp (n + k)).app U).toFun (((g.comp n).app U).toFun x)))
          (((s.comp (n + k + 1)).app U).toFun (((G.d (n + (k + 1))).app U).toFun (((g.comp n).app U).toFun x))) = _
      rw [hgc']
      change ((H.obj (n + (k + 1))).sec U).add
          (((H.d (n + k)).app U).toFun (((s.comp (n + k)).app U).toFun (((g.comp n).app U).toFun x)))
          (((s.comp (n + k + 1)).app U).toFun
            (signSmul ((G.obj (n + k + 1 + 1)).sec U) (k + 1)
              (pshCast G (by omega : n + 1 + (k + 1) = n + k + 1 + 1) U
                (((g.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))) = _
      rw [signSmul_map ((s.comp (n + k + 1)).app U), signSmul_succ]
      rfl
  | succ p' =>
    rcases hf with ⟨s, hs⟩
    have hdeg : p' + 1 + q = p' + q + 1 := by omega
    have hcb : IsHomCoboundary (homCast hdeg (homComp f g)) := by
      refine ⟨homComp s g, fun n U x => ?_⟩
      rw [homCast_app, homComp_diff s g n U x]
      let M := (H.obj (n + (p' + q + 1))).sec U
      have h2 : (((signHomCochain p' (homComp s (homDiff g))).comp n).app U).toFun x = M.zero := by
        change signSmul M p' (((pshCastHom H (by omega)).app U).toFun
          (((s.comp (n + (q + 1))).app U).toFun (((homDiff g).comp n).app U |>.toFun x))) = M.zero
        rw [hg n U x, khom_map_zero, pshCast_eq_hom, pshCast_zero, signSmul_zero]
      change pshCast H (by omega) U (((pshCastHom H (by omega)).app U).toFun
          (((f.comp (n + q)).app U).toFun (((g.comp n).app U).toFun x))) =
        M.add (((homCast (by omega : p' + 1 + q = p' + q + 1) (homComp (homDiff s) g)).comp n).app U |>.toFun x) _
      rw [h2, km_add_zero, homCast_app, hs (n + q) U (((g.comp n).app U).toFun x)]
      rfl
    have hback : ∀ (m1 m2 : Nat) (hm : m1 = m2) (w : HomCochain F H m1),
        IsHomCoboundary (homCast hm w) → IsHomCoboundary w := by
      intro m1 m2 hm; subst hm; intro w hw; exact hw
    exact hback (p' + 1 + q) (p' + q + 1) hdeg (homComp f g) hcb

/-! ## Section 2: Part 1 — Strict DGA morphism `Φ : Γ(A) → End*(A)` and retraction `ev_1` -/

private theorem leftMulMap_unit {K : CRing} {C : SmallCat} (A : PShDGA K C) :
    HomEq (leftMulMap A A.unit) (idHomCochain A.cpx) := fun n U x =>
  A.one_mul n U x

private theorem leftMulMap_cup {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (p q : Nat) (a : GlobalSec (A.cpx.obj p)) (b : GlobalSec (A.cpx.obj q)) :
    HomEq (leftMulMap A (dgaCup A a b)) (homComp (leftMulMap A a) (leftMulMap A b)) := fun n U x => by
  change pshCast A.cpx (by omega : p + q + n = n + (p + q)) U (A.mul (p + q) n U (A.mul p q U (a.val U) (b.val U)) x) =
    ((pshCastHom A.cpx (by omega : n + q + p = n + (p + q))).app U).toFun
      (pshCast A.cpx (by omega : p + (n + q) = n + q + p) U
        (A.mul p (n + q) U (a.val U) (pshCast A.cpx (by omega : q + n = n + q) U (A.mul q n U (b.val U) x))))
  rw [pshCast_eq_hom, pshCast_trans, pshCast_mul_right A p (by omega : q + n = n + q),
      pshCast_trans, ← A.mul_assoc p q n U (a.val U) (b.val U) x, pshCast_trans]

private theorem leftMulMap_diff {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) :
    HomEq (homDiff (leftMulMap A a)) (leftMulMap A (globalDiff A.cpx p a)) := fun n U x => by
  let M := (A.cpx.obj (n + p + 1)).sec U
  change M.sub
      (((A.cpx.d (n + p)).app U).toFun (pshCast A.cpx (by omega : p + n = n + p) U (A.mul p n U (a.val U) x)))
      (signSmul M p (pshCast A.cpx (by omega : n + 1 + p = n + (p + 1)) U
        (pshCast A.cpx (by omega : p + (n + 1) = n + 1 + p) U (A.mul p (n + 1) U (a.val U) (((A.cpx.d n).app U).toFun x))))) =
    pshCast A.cpx (by omega : p + 1 + n = n + (p + 1)) U (A.mul (p + 1) n U (((A.cpx.d p).app U).toFun (a.val U)) x)
  rw [pshCast_d A.cpx (by omega : p + n = n + p), A.leibniz p n U (a.val U) x,
      pshCast_add, pshCast_trans, pshCast_signSmul, pshCast_trans]
  dsimp only [KMod.sub]
  rw [M.add_assoc, km_add_neg, km_add_zero]

private theorem evalAtOne_leftMulMap {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) (U : C.Obj) :
    (evalAtOne A A.cpx (leftMulMap A a)).val U = a.val U := by
  change pshCast A.cpx (by omega : 0 + p = p) U
      (pshCast A.cpx (by omega : p + 0 = 0 + p) U (A.mul p 0 U (a.val U) (A.unit.val U))) = a.val U
  rw [pshCast_trans, pshCast_refl, A.mul_one p U (a.val U)]

/-! ## Section 3: Part 2 — Strict DGA quasi-isomorphism `Φ_I : Γ(A) → End*(I)` -/

private theorem leftMulModMap_unit {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A) :
    HomEq (leftMulModMap I A.unit) (idHomCochain I.cpx) := fun n U x =>
  I.one_act n U x

private theorem leftMulModMap_cup {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    (p q : Nat) (a : GlobalSec (A.cpx.obj p)) (b : GlobalSec (A.cpx.obj q)) :
    HomEq (leftMulModMap I (dgaCup A a b)) (homComp (leftMulModMap I a) (leftMulModMap I b)) := fun n U x => by
  change I.act (p + q) n U (A.mul p q U (a.val U) (b.val U)) x =
    ((pshCastHom I.cpx (by omega : n + q + p = n + (p + q))).app U).toFun
      (I.act p (n + q) U (a.val U) (I.act q n U (b.val U) x))
  rw [pshCast_eq_hom, I.act_assoc p q n U (a.val U) (b.val U) x]

private theorem leftMulModMap_diff {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) :
    HomEq (homDiff (leftMulModMap I a)) (leftMulModMap I (globalDiff A.cpx p a)) := fun n U x => by
  let M := (I.cpx.obj (n + p + 1)).sec U
  change M.sub
      (((I.cpx.d (n + p)).app U).toFun (I.act p n U (a.val U) x))
      (signSmul M p (pshCast I.cpx (by omega : n + 1 + p = n + (p + 1)) U
        (I.act p (n + 1) U (a.val U) (((I.cpx.d n).app U).toFun x)))) =
    I.act (p + 1) n U (((A.cpx.d p).app U).toFun (a.val U)) x
  rw [I.act_leibniz p n U (a.val U) x]
  dsimp only [KMod.sub]
  rw [M.add_assoc, km_add_neg, km_add_zero]

private theorem evalAtQOne_leftMulModMap {K : CRing} {C : SmallCat} {A : PShDGA K C}
    (I : PShDGMod A) (q : PShDGModMap A I)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) (U : C.Obj) :
    (evalAtQOne q.chain (leftMulModMap I a)).val U = (globalMap q.chain p a).val U := by
  change pshCast I.cpx (by omega : 0 + p = p) U
      (I.act p 0 U (a.val U) (((q.chain.map 0).app U).toFun (A.unit.val U))) =
    ((q.chain.map p).app U).toFun (a.val U)
  rw [← q.map_act p 0 U (a.val U) (A.unit.val U), ← pshCast_chainMap q.chain (by omega : 0 + p = p),
      pshCast_trans, pshCast_refl, A.mul_one p U (a.val U)]

private theorem leftMulModMap_cocycle {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    {p : Nat} {a : GlobalSec (A.cpx.obj p)} (ha : IsGlobalCocycle A.cpx a) :
    IsHomCocycle (leftMulModMap I a) := fun n U x => by
  rw [leftMulModMap_diff I p a n U x]
  change I.act (p + 1) n U ((globalDiff A.cpx p a).val U) x = ((I.cpx.obj (n + (p + 1))).sec U).zero
  rw [ha U]
  have h0 : I.act (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero x = ((I.cpx.obj (n + (p + 1))).sec U).zero := by
    let M := (I.cpx.obj (n + (p + 1))).sec U
    have h1 := I.act_add_left (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero ((A.cpx.obj (p + 1)).sec U).zero x
    rw [((A.cpx.obj (p + 1)).sec U).zero_add] at h1
    have h2 := congrArg (M.add (M.neg (I.act (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero x))) h1
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  exact h0

private theorem leftMulModMap_sub {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    {p : Nat} (a a' : GlobalSec (A.cpx.obj p)) :
    HomEq (subHomCochain (leftMulModMap I a) (leftMulModMap I a'))
      (leftMulModMap I (subGlobalSec a a')) := fun n U x => by
  let M := (I.cpx.obj (n + p)).sec U
  have hneg : I.act p n U (((A.cpx.obj p).sec U).neg (a'.val U)) x = M.neg (I.act p n U (a'.val U) x) := by
    apply km_eq_neg_of_add_eq_zero
    rw [← I.act_add_left, ((A.cpx.obj p).sec U).add_left_neg]
    have h1 := I.act_add_left p n U ((A.cpx.obj p).sec U).zero ((A.cpx.obj p).sec U).zero x
    rw [((A.cpx.obj p).sec U).zero_add] at h1
    have h2 := congrArg (M.add (M.neg (I.act p n U ((A.cpx.obj p).sec U).zero x))) h1
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  change M.sub (I.act p n U (a.val U) x) (I.act p n U (a'.val U) x) =
    I.act p n U (((A.cpx.obj p).sec U).sub (a.val U) (a'.val U)) x
  dsimp only [KMod.sub]
  rw [I.act_add_left, hneg]

private theorem leftMulModMap_cohom {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A)
    {p : Nat} {a a' : GlobalSec (A.cpx.obj p)} (h : GlobalCohom A.cpx a a') :
    HomCohom (leftMulModMap I a) (leftMulModMap I a') := by
  apply isHomCoboundary_congr (fun n U x => (leftMulModMap_sub I a a' n U x).symm)
  cases p with
  | zero =>
    apply isHomCoboundary_zero
    intro n U x
    change I.act 0 n U ((subGlobalSec a a').val U) x = ((I.cpx.obj (n + 0)).sec U).zero
    rw [h U]
    let M := (I.cpx.obj (n + 0)).sec U
    have h1 := I.act_add_left 0 n U ((A.cpx.obj 0).sec U).zero ((A.cpx.obj 0).sec U).zero x
    rw [((A.cpx.obj 0).sec U).zero_add] at h1
    have h2 := congrArg (M.add (M.neg (I.act 0 n U ((A.cpx.obj 0).sec U).zero x))) h1
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  | succ m =>
    rcases h with ⟨u, hu⟩
    refine ⟨leftMulModMap I u, fun n U x => ?_⟩
    rw [leftMulModMap_diff I m u n U x]
    change I.act (m + 1) n U ((subGlobalSec a a').val U) x = I.act (m + 1) n U ((globalDiff A.cpx m u).val U) x
    rw [hu U]

/-! ## Section 4: Part 3 — General injective-resolution zig-zag (Yoneda = Cup) -/

private theorem leftMulMap_cocycle {K : CRing} {C : SmallCat} (A : PShDGA K C)
    {p : Nat} {a : GlobalSec (A.cpx.obj p)} (ha : IsGlobalCocycle A.cpx a) :
    IsHomCocycle (leftMulMap A a) := fun n U x => by
  rw [leftMulMap_diff A p a n U x]
  change pshCast A.cpx (by omega) U (A.mul (p + 1) n U ((globalDiff A.cpx p a).val U) x) = _
  rw [ha U]
  have h0 : A.mul (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero x = ((A.cpx.obj (p + 1 + n)).sec U).zero := by
    let M := (A.cpx.obj (p + 1 + n)).sec U
    have h1 := A.mul_add_left (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero ((A.cpx.obj (p + 1)).sec U).zero x
    rw [((A.cpx.obj (p + 1)).sec U).zero_add] at h1
    have h2 := congrArg (M.add (M.neg (A.mul (p + 1) n U ((A.cpx.obj (p + 1)).sec U).zero x))) h1
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  rw [h0, pshCast_zero]

private theorem evalAtOne_postComp_leftMulMap {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (I : PShComplex K C) (q : PShChainMap A.cpx I)
    (p : Nat) (a : GlobalSec (A.cpx.obj p)) (U : C.Obj) :
    (evalAtOne A I (postComp q (leftMulMap A a))).val U = (globalMap q p a).val U := by
  change pshCast I (by omega : 0 + p = p) U
      (((q.map (0 + p)).app U).toFun (pshCast A.cpx (by omega : p + 0 = 0 + p) U (A.mul p 0 U (a.val U) (A.unit.val U)))) =
    ((q.map p).app U).toFun (a.val U)
  rw [← pshCast_chainMap q (by omega : 0 + p = p), pshCast_trans, pshCast_refl, A.mul_one p U (a.val U)]

private theorem yoneda_cup_zigzag {K : CRing} {C : SmallCat} (A : PShDGA K C)
    (I : PShComplex K C) (q : PShChainMap A.cpx I)
    {p r : Nat} {a : GlobalSec (A.cpx.obj p)} {b : GlobalSec (A.cpx.obj r)}
    {g : HomCochain I I p} {h : HomCochain I I r}
    (_ha : IsGlobalCocycle A.cpx a) (hb : IsGlobalCocycle A.cpx b)
    (hg : IsHomCocycle g) (hh : IsHomCocycle h)
    (hga : HomCohom (preComp q g) (postComp q (leftMulMap A a)))
    (hhb : HomCohom (preComp q h) (postComp q (leftMulMap A b))) :
    IsHomCocycle (homComp g h) ∧
    HomCohom (preComp q (homComp g h)) (postComp q (leftMulMap A (dgaCup A a b))) := by
  refine ⟨homComp_cocycle hg hh, ?_⟩
  let f1 := homComp g (subHomCochain (preComp q h) (postComp q (leftMulMap A b)))
  let f2 := homComp (subHomCochain (preComp q g) (postComp q (leftMulMap A a))) (leftMulMap A b)
  have hf1 : IsHomCoboundary f1 := homComp_coboundary_right hg hhb
  have hf2 : IsHomCoboundary f2 := homComp_coboundary_left hga (leftMulMap_cocycle A hb)
  apply isHomCoboundary_congr _ (isHomCoboundary_add hf1 hf2)
  intro n U x
  let M := (I.obj (n + (p + r))).sec U
  have h1 : (((f1.comp n).app U).toFun x) =
      M.sub
        (((preComp q (homComp g h)).comp n).app U |>.toFun x)
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun
          (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x)))) := by
    change ((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun
        (((g.comp (n + r)).app U).toFun
          (((I.obj (n + r)).sec U).sub
            (((h.comp n).app U).toFun (((q.map n).app U).toFun x))
            (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x)))) = _
    rw [khom_map_sub, pshCast_eq_hom, pshCast_sub]
    change M.sub
      (pshCast I (by omega : n + r + p = n + (p + r)) U (((g.comp (n + r)).app U).toFun (((h.comp n).app U).toFun (((q.map n).app U).toFun x))))
      (pshCast I (by omega : n + r + p = n + (p + r)) U (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x)))) =
      M.sub
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun (((g.comp (n + r)).app U).toFun (((h.comp n).app U).toFun (((q.map n).app U).toFun x))))
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x))))
    rw [pshCast_eq_hom, pshCast_eq_hom]
  have h2 : (((f2.comp n).app U).toFun x) =
      M.sub
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun
          (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x))))
        (((postComp q (leftMulMap A (dgaCup A a b))).comp n).app U |>.toFun x) := by
    change ((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun
        (((I.obj (n + r + p)).sec U).sub
          (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x)))
          (((q.map (n + r + p)).app U).toFun (((leftMulMap A a).comp (n + r)).app U |>.toFun (((leftMulMap A b).comp n).app U |>.toFun x)))) = _
    rw [pshCast_eq_hom, pshCast_sub, ← pshCast_chainMap q (by omega : n + r + p = n + (p + r)),
        ← pshCast_eq_hom A.cpx (by omega : n + r + p = n + (p + r))]
    have hcup := leftMulMap_cup A p r a b n U x
    change M.sub
      (pshCast I (by omega : n + r + p = n + (p + r)) U (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x))))
      (((q.map (n + (p + r))).app U).toFun (((homComp (leftMulMap A a) (leftMulMap A b)).comp n).app U |>.toFun x)) =
      M.sub
        (((pshCastHom I (by omega : n + r + p = n + (p + r))).app U).toFun (((g.comp (n + r)).app U).toFun (((q.map (n + r)).app U).toFun (((leftMulMap A b).comp n).app U |>.toFun x))))
        (((q.map (n + (p + r))).app U).toFun (((leftMulMap A (dgaCup A a b)).comp n).app U |>.toFun x))
    rw [pshCast_eq_hom, ← hcup]
  change M.add (((f1.comp n).app U).toFun x) (((f2.comp n).app U).toFun x) =
    M.sub (((preComp q (homComp g h)).comp n).app U |>.toFun x)
      (((postComp q (leftMulMap A (dgaCup A a b))).comp n).app U |>.toFun x)
  rw [h1, h2, km_sub_add_sub]

/-! ## Section 5: Part 4 — Coupled positive (`(F2^{C_2})*` on `BC_2`) and negative (`Λ*(x)` on `1`) witnesses -/

private abbrev F2 : CRing where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- The 1-object groupoid `BC_2` (`Hom = Bool`, `id = false`, `comp = xor`). -/
private abbrev BC2Cat : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp g f := xor g f
  id_comp := by intro _ _ f; cases f <;> rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  comp_assoc := by intro _ _ _ _ h g f; cases h <;> cases g <;> cases f <;> rfl

private abbrev f2PairMod : KMod F2 where
  Carrier := Bool × Bool
  zero := (false, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg x := x
  smul c x := (and c x.1, and c x.2)
  add_assoc := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  zero_add := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  add_comm := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_left_neg := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  one_smul := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_smul := by intro c1 c2 ⟨a1,a2⟩; cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> rfl
  smul_add := by intro c ⟨a1,a2⟩ ⟨b1,b2⟩; cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_smul := by intro c1 c2 ⟨a1,a2⟩; cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> rfl

private abbrev f2c2PSh : PSh F2 BC2Cat where
  sec _ := f2PairMod
  res g :=
    { toFun := fun x => if g then (x.2, x.1) else x
      map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases g <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      map_smul := by intro c ⟨a1,a2⟩; cases g <;> cases c <;> cases a1 <;> cases a2 <;> rfl }
  res_id := fun _ _ => rfl
  res_comp := by intro _ _ _ g f ⟨a1,a2⟩; cases g <;> cases f <;> cases a1 <;> cases a2 <;> rfl

private abbrev f2c2Cpx : PShComplex F2 BC2Cat where
  obj _ := f2c2PSh
  d _ :=
    { app := fun _ =>
        { toFun := fun x => (xor x.1 x.2, xor x.1 x.2)
          map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
          map_smul := by intro c ⟨a1,a2⟩; cases c <;> cases a1 <;> cases a2 <;> rfl }
      naturality := by intro _ _ g ⟨a1,a2⟩; cases g <;> cases a1 <;> cases a2 <;> rfl }
  d_sq := by intro _ _ ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl

private abbrev f2c2Unit : GlobalSec (f2c2Cpx.obj 0) where
  val _ := (true, true)
  compat := by intro _ _ g; cases g <;> rfl

/-- Explicit injective DGA resolution `(F2^{C_2})*` of the constant sheaf `F2` on `BC_2`. -/
private abbrev f2c2DGA : PShDGA F2 BC2Cat where
  cpx := f2c2Cpx
  unit := f2c2Unit
  d_unit := fun _ => rfl
  mul p _ _ u v :=
    if p % 2 = 0 then (and u.1 v.1, and u.2 v.2) else (and u.1 v.2, and u.2 v.1)
  mul_add_left := by
    intro p _ _ ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_add_right := by
    intro p _ _ ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_smul_left := by
    intro p _ _ c ⟨a1,a2⟩ ⟨b1,b2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  mul_smul_right := by
    intro p _ _ c ⟨a1,a2⟩ ⟨b1,b2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  mul_res := by
    intro p _ _ _ g ⟨a1,a2⟩ ⟨b1,b2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;>
      cases g <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  mul_assoc := by
    intro p q r _ ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩
    have hcast_id : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : Bool × Bool),
        pshCast f2c2Cpx hm () z = z := by
      intro m1 m2 hm; subst hm; intro z; rfl
    rw [hcast_id]
    by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
    · have hpq : (p + q) % 2 = 0 := by omega
      simp only [hp, hq, hpq, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · have hpq : (p + q) % 2 ≠ 0 := by omega
      simp only [hp, hq, hpq, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · have hpq : (p + q) % 2 ≠ 0 := by omega
      simp only [hp, hq, hpq, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · have hpq : (p + q) % 2 = 0 := by omega
      simp only [hp, hq, hpq, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by
    intro q _ ⟨b1,b2⟩
    have hcast_id : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : Bool × Bool),
        pshCast f2c2Cpx hm () z = z := by
      intro m1 m2 hm; subst hm; intro z; rfl
    rw [hcast_id]
    cases b1 <;> cases b2 <;> rfl
  mul_one := by
    intro p _ ⟨a1,a2⟩
    by_cases hp : p % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> cases a1 <;> cases a2 <;> rfl
  leibniz := by
    intro p q _ ⟨a1,a2⟩ ⟨b1,b2⟩
    have hcast_id : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : Bool × Bool),
        pshCast f2c2Cpx hm () z = z := by
      intro m1 m2 hm; subst hm; intro z; rfl
    rw [hcast_id]
    by_cases hp : p % 2 = 0
    · have hp1 : (p + 1) % 2 ≠ 0 := by omega
      dsimp only [signSmul]
      simp only [hp, hp1, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
    · have hp1 : (p + 1) % 2 = 0 := by omega
      dsimp only [signSmul]
      simp only [hp, hp1, ↓reduceIte]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

/-- Helper: every `PShHom f2c2PSh f2c2PSh` is determined by its value on `(true, false)`. -/
private theorem f2c2_pshHom_eval (φ : PShHom f2c2PSh f2c2PSh) (x : Bool × Bool) :
    (φ.app ()).toFun x =
      (xor (and x.1 ((φ.app ()).toFun (true, false)).1) (and x.2 ((φ.app ()).toFun (true, false)).2),
       xor (and x.1 ((φ.app ()).toFun (true, false)).2) (and x.2 ((φ.app ()).toFun (true, false)).1)) := by
  have h0 : (φ.app ()).toFun (false, false) = (false, false) := khom_map_zero (φ.app ())
  have hg : (φ.app ()).toFun (false, true) = (((φ.app ()).toFun (true, false)).2, ((φ.app ()).toFun (true, false)).1) := by
    have hn := φ.naturality (U := ()) (V := ()) true (true, false)
    exact hn.symm
  have h11 : (φ.app ()).toFun (true, true) =
      (xor ((φ.app ()).toFun (true, false)).1 ((φ.app ()).toFun (true, false)).2,
       xor ((φ.app ()).toFun (true, false)).2 ((φ.app ()).toFun (true, false)).1) := by
    have ha := (φ.app ()).map_add (true, false) (false, true)
    change (φ.app ()).toFun (true, true) =
      f2PairMod.add ((φ.app ()).toFun (true, false)) ((φ.app ()).toFun (false, true)) at ha
    rw [ha, hg]
  rcases x with ⟨x1, x2⟩
  cases x1 <;> cases x2
  · rw [h0]; rfl
  · rw [hg]; cases ((φ.app ()).toFun (true, false)) with | mk v1 v2 => cases v1 <;> cases v2 <;> rfl
  · cases ((φ.app ()).toFun (true, false)) with | mk v1 v2 => cases v1 <;> cases v2 <;> rfl
  · rw [h11]; cases ((φ.app ()).toFun (true, false)) with | mk v1 v2 => cases v1 <;> cases v2 <;> rfl

/-- Convolution endomorphism `E_b : f2c2PSh → f2c2PSh` sending `(true, false)` to `(b, false)`. -/
private def f2c2ScaleHom (b : Bool) : PShHom f2c2PSh f2c2PSh where
  app _ :=
    { toFun := fun x => (and b x.1, and b x.2)
      map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases b <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      map_smul := by intro c ⟨a1,a2⟩; cases b <;> cases c <;> cases a1 <;> cases a2 <;> rfl }
  naturality := by intro _ _ g ⟨a1,a2⟩; cases b <;> cases g <;> cases a1 <;> cases a2 <;> rfl

/-- Inductive scalar sequence `c_n : Bool` defining the null-homotopy of a cocycle `f`
in `End*(f2c2Cpx)` with `f_0(1, 1) = (false, false)`. -/
private def f2c2NullCoeff {p : Nat} (f : HomCochain f2c2Cpx f2c2Cpx p) : Nat → Bool
  | 0 => false
  | n + 1 => xor (((f.comp n).app ()).toFun (true, false)).1 (f2c2NullCoeff f n)

private theorem f2c2_eval_qis_inj (p : Nat) (f : HomCochain f2c2Cpx f2c2Cpx p)
    (hf : IsHomCocycle f) (hcb : IsGlobalCoboundary f2c2Cpx (evalAtOne f2c2DGA f2c2Cpx f)) :
    IsHomCoboundary f := by
  have hcast_id : ∀ (m1 m2 : Nat) (hm : m1 = m2) (z : Bool × Bool),
      pshCast f2c2Cpx hm () z = z := by
    intro m1 m2 hm; subst hm; intro z; rfl
  have hf0 : ((f.comp 0).app ()).toFun (true, true) = (false, false) := by
    cases p with
    | zero => exact hcb ()
    | succ m =>
      rcases hcb with ⟨u, hu⟩
      have h1 := hu ()
      have hcomp := u.compat (U := ()) (V := ()) true
      change (((f.comp 0).app ()).toFun (true, true)) =
        (xor (u.val ()).1 (u.val ()).2, xor (u.val ()).1 (u.val ()).2) at h1
      have hinv : (u.val ()).1 = (u.val ()).2 := by
        change ((u.val ()).2, (u.val ()).1) = u.val () at hcomp
        exact (congrArg Prod.fst hcomp).symm
      rw [h1, hinv]; cases (u.val ()).2 <;> rfl
  -- For any `n`, `((f.comp n).app ()).toFun (true, false)` has both coordinates equal to `c_{n+1} ^^ c_n`
  have hinv : ∀ n : Nat,
      ((f.comp n).app ()).toFun (true, false) =
        (xor (f2c2NullCoeff f n) (f2c2NullCoeff f (n + 1)),
         xor (f2c2NullCoeff f n) (f2c2NullCoeff f (n + 1))) := by
    intro n
    induction n with
    | zero =>
      have h11 := f2c2_pshHom_eval (f.comp 0) (true, true)
      rw [hf0] at h11
      dsimp only [f2c2NullCoeff]
      cases hval : ((f.comp 0).app ()).toFun (true, false) with
      | mk v1 v2 =>
        rw [hval] at h11
        cases v1 <;> cases v2 <;> simp_all
    | succ k ih =>
      have hcoc := hf k () (true, false)
      change f2PairMod.sub
          (xor (((f.comp k).app ()).toFun (true, false)).1 (((f.comp k).app ()).toFun (true, false)).2,
           xor (((f.comp k).app ()).toFun (true, false)).1 (((f.comp k).app ()).toFun (true, false)).2)
          (signSmul f2PairMod p (pshCast f2c2Cpx (by omega) () (((f.comp (k + 1)).app ()).toFun (true, true)))) =
        (false, false) at hcoc
      rw [hcast_id] at hcoc
      have hsign_id : ∀ z : Bool × Bool, signSmul f2PairMod p z = z := fun z => by
        dsimp only [signSmul]; split <;> rfl
      rw [hsign_id, ih] at hcoc
      have hfk1 : ((f.comp (k + 1)).app ()).toFun (true, true) = (false, false) := by
        cases hval : ((f.comp (k + 1)).app ()).toFun (true, true) with
        | mk w1 w2 =>
          rw [hval] at hcoc
          cases (f2c2NullCoeff f k) <;> cases (f2c2NullCoeff f (k + 1)) <;> cases w1 <;> cases w2 <;> simp_all [KMod.sub, f2PairMod]
      have h11 := f2c2_pshHom_eval (f.comp (k + 1)) (true, true)
      rw [hfk1] at h11
      dsimp only [f2c2NullCoeff]
      cases hval : ((f.comp (k + 1)).app ()).toFun (true, false) with
      | mk v1 v2 =>
        rw [hval] at h11
        cases v1 <;> cases v2 <;> cases (f2c2NullCoeff f (k + 1)) <;> simp_all
  cases p with
  | zero =>
    refine ⟨{ comp := fun n => f2c2ScaleHom (f2c2NullCoeff f (n + 1)) }, fun n U x => ?_⟩
    cases U
    rw [f2c2_pshHom_eval (f.comp n) x, hinv n]
    cases n with
    | zero =>
      dsimp only [homDiffNeg1, compPShHom, compKHom, f2c2ScaleHom, f2c2NullCoeff, f2c2Cpx, f2PairMod]
      rcases x with ⟨x1, x2⟩
      cases x1 <;> cases x2 <;> cases (((f.comp 0).app ()).toFun (true, false)).1 <;> rfl
    | succ k =>
      dsimp only [homDiffNeg1, compPShHom, compKHom, f2c2ScaleHom, f2c2Cpx, f2PairMod]
      rcases x with ⟨x1, x2⟩
      cases x1 <;> cases x2 <;> cases (f2c2NullCoeff f (k + 1)) <;> cases (f2c2NullCoeff f (k + 2)) <;> rfl
  | succ m =>
    refine ⟨{ comp := fun n => f2c2ScaleHom (f2c2NullCoeff f n) }, fun n U x => ?_⟩
    cases U
    rw [f2c2_pshHom_eval (f.comp n) x, hinv n]
    change _ = f2PairMod.sub _ (signSmul f2PairMod m (pshCast f2c2Cpx (by omega) () _))
    rw [hcast_id]
    have hsign_id : ∀ z : Bool × Bool, signSmul f2PairMod m z = z := fun z => by
      dsimp only [signSmul]; split <;> rfl
    rw [hsign_id]
    dsimp only [homDiff, f2c2ScaleHom, f2c2Cpx, f2PairMod, KMod.sub]
    rcases x with ⟨x1, x2⟩
    cases x1 <;> cases x2 <;> cases (f2c2NullCoeff f n) <;> cases (f2c2NullCoeff f (n + 1)) <;> rfl

private theorem f2c2_eval_qis : IsEvalQis f2c2DGA f2c2Cpx := by
  refine ⟨f2c2_eval_qis_inj, fun p t ht => ?_⟩
  refine ⟨leftMulMap f2c2DGA t, leftMulMap_cocycle f2c2DGA ht, ?_⟩
  cases p with
  | zero =>
    intro U
    change f2PairMod.sub ((evalAtOne f2c2DGA f2c2Cpx (leftMulMap f2c2DGA t)).val U) (t.val U) = (false, false)
    rw [evalAtOne_leftMulMap f2c2DGA 0 t U]
    exact km_sub_self f2PairMod (t.val U)
  | succ m =>
    refine ⟨zeroGlobalSec (f2c2Cpx.obj m), fun U => ?_⟩
    change f2PairMod.sub ((evalAtOne f2c2DGA f2c2Cpx (leftMulMap f2c2DGA t)).val U) (t.val U) =
      ((f2c2Cpx.d m).app U).toFun (false, false)
    rw [evalAtOne_leftMulMap f2c2DGA (m + 1) t U, km_sub_self f2PairMod]
    rfl

private def f2c2Cocycle1 : GlobalSec (f2c2Cpx.obj 1) where
  val _ := (true, true)
  compat := by intro _ _ g; cases g <;> rfl

private theorem f2c2Cocycle1_isCocycle : IsGlobalCocycle f2c2Cpx f2c2Cocycle1 := fun _ => rfl

private theorem f2c2_cup_not_coboundary :
    ¬ IsGlobalCoboundary f2c2Cpx (dgaCup f2c2DGA f2c2Cocycle1 f2c2Cocycle1) := by
  rintro ⟨u, hu⟩
  have h1 := hu ()
  have hcomp := u.compat (U := ()) (V := ()) true
  have hinv : (u.val ()).1 = (u.val ()).2 := by
    change ((u.val ()).2, (u.val ()).1) = u.val () at hcomp
    exact (congrArg Prod.fst hcomp).symm
  change (true, true) = (xor (u.val ()).1 (u.val ()).2, xor (u.val ()).1 (u.val ()).2) at h1
  rw [hinv] at h1
  cases h : (u.val ()).2 <;> rw [h] at h1 <;> exact Bool.noConfusion (congrArg Prod.fst h1)

private theorem f2c2_yoneda_not_coboundary :
    ¬ IsHomCoboundary (homComp (leftMulMap f2c2DGA f2c2Cocycle1) (leftMulMap f2c2DGA f2c2Cocycle1)) := by
  intro hcb
  apply f2c2_cup_not_coboundary
  have hcup_cb : IsHomCoboundary (leftMulMap f2c2DGA (dgaCup f2c2DGA f2c2Cocycle1 f2c2Cocycle1)) :=
    isHomCoboundary_congr (fun n U x => (leftMulMap_cup f2c2DGA 1 1 f2c2Cocycle1 f2c2Cocycle1 n U x).symm) hcb
  have hev := evalAtOne_coboundary f2c2DGA f2c2Cpx hcup_cb
  exact isGlobalCoboundary_congr f2c2Cpx
    (fun U => evalAtOne_leftMulMap f2c2DGA 2 (dgaCup f2c2DGA f2c2Cocycle1 f2c2Cocycle1) U) hev

/-! ### Negative witness: exterior algebra `Λ*(x) = F2[x]/(x^2)` on the point category `1` -/

private abbrev UnitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def f2SelfMod : KMod F2 where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  smul := and
  add_assoc := F2.add_assoc
  zero_add := F2.zero_add
  add_comm := F2.add_comm
  add_left_neg := F2.add_left_neg
  one_smul := F2.one_mul
  mul_smul := F2.mul_assoc
  smul_add := F2.left_distrib
  add_smul := by intro c1 c2 a; cases c1 <;> cases c2 <;> cases a <;> rfl

private def zeroF2Mod : KMod F2 where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

private def extMod : Nat → KMod F2
  | 0 => f2SelfMod
  | 1 => f2SelfMod
  | _ + 2 => zeroF2Mod

private abbrev extPSh (n : Nat) : PSh F2 UnitCat where
  sec _ := extMod n
  res _ := idKHom (extMod n)
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

private abbrev extCpx : PShComplex F2 UnitCat where
  obj := extPSh
  d n :=
    { app := fun _ =>
        { toFun := fun _ => (extMod (n + 1)).zero
          map_add := fun _ _ => ((extMod (n + 1)).zero_add _).symm
          map_smul := fun c _ => (km_smul_zero (extMod (n + 1)) c).symm }
      naturality := fun _ _ => rfl }
  d_sq _ _ _ := rfl

private theorem extMod_subsingleton {m : Nat} (hm : 2 ≤ m) (x y : (extMod m).Carrier) : x = y := by
  match m, hm with
  | _ + 2, _ => rfl

private def extMul : (p q : Nat) → (extMod p).Carrier → (extMod q).Carrier → (extMod (p + q)).Carrier
  | 0, 0, a, b => and a b
  | 0, 1, a, b => and a b
  | 1, 0, a, b => and a b
  | p, q, _, _ => (extMod (p + q)).zero

private abbrev extDGA : PShDGA F2 UnitCat where
  cpx := extCpx
  unit := { val := fun _ => true, compat := fun _ => rfl }
  d_unit _ := rfl
  mul p q _ := extMul p q
  mul_add_left := by
    intro p q _ a1 a2 b
    match p, q with
    | 0, 0 => cases a1 <;> cases a2 <;> cases b <;> rfl
    | 0, 1 => cases a1 <;> cases a2 <;> cases b <;> rfl
    | 1, 0 => cases a1 <;> cases a2 <;> cases b <;> rfl
    | 0, _ + 2 => exact extMod_subsingleton (by omega) _ _
    | 1, _ + 1 => exact extMod_subsingleton (by omega) _ _
    | _ + 2, _ => exact extMod_subsingleton (by omega) _ _
  mul_add_right := by
    intro p q _ a b1 b2
    match p, q with
    | 0, 0 => cases a <;> cases b1 <;> cases b2 <;> rfl
    | 0, 1 => cases a <;> cases b1 <;> cases b2 <;> rfl
    | 1, 0 => cases a <;> cases b1 <;> cases b2 <;> rfl
    | 0, _ + 2 => exact extMod_subsingleton (by omega) _ _
    | 1, _ + 1 => exact extMod_subsingleton (by omega) _ _
    | _ + 2, _ => exact extMod_subsingleton (by omega) _ _
  mul_smul_left := by
    intro p q _ c a b
    match p, q with
    | 0, 0 => cases c <;> cases a <;> cases b <;> rfl
    | 0, 1 => cases c <;> cases a <;> cases b <;> rfl
    | 1, 0 => cases c <;> cases a <;> cases b <;> rfl
    | 0, _ + 2 => exact extMod_subsingleton (by omega) _ _
    | 1, _ + 1 => exact extMod_subsingleton (by omega) _ _
    | _ + 2, _ => exact extMod_subsingleton (by omega) _ _
  mul_smul_right := by
    intro p q _ c a b
    match p, q with
    | 0, 0 => cases c <;> cases a <;> cases b <;> rfl
    | 0, 1 => cases c <;> cases a <;> cases b <;> rfl
    | 1, 0 => cases c <;> cases a <;> cases b <;> rfl
    | 0, _ + 2 => exact extMod_subsingleton (by omega) _ _
    | 1, _ + 1 => exact extMod_subsingleton (by omega) _ _
    | _ + 2, _ => exact extMod_subsingleton (by omega) _ _
  mul_res _ _ _ _ _ _ _ := rfl
  mul_assoc := by
    intro p q r _ a b c
    match p, q, r with
    | 0, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
    | 0, 0, 1 => cases a <;> cases b <;> cases c <;> rfl
    | 0, 1, 0 => cases a <;> cases b <;> cases c <;> rfl
    | 1, 0, 0 => cases a <;> cases b <;> cases c <;> rfl
    | 0, 0, _ + 2 => exact extMod_subsingleton (by omega) _ _
    | 0, 1, _ + 1 => exact extMod_subsingleton (by omega) _ _
    | 1, 0, _ + 1 => exact extMod_subsingleton (by omega) _ _
    | 1, 1, _ => exact extMod_subsingleton (by omega) _ _
    | 0, _ + 2, _ => exact extMod_subsingleton (by omega) _ _
    | 1, _ + 2, _ => exact extMod_subsingleton (by omega) _ _
    | _ + 2, _, _ => exact extMod_subsingleton (by omega) _ _
  one_mul := by
    intro q _ b
    match q with
    | 0 => cases b <;> rfl
    | 1 => cases b <;> rfl
    | _ + 2 => exact extMod_subsingleton (by omega) _ _
  mul_one := by
    intro p _ a
    match p with
    | 0 => cases a <;> rfl
    | 1 => cases a <;> rfl
    | _ + 2 => exact extMod_subsingleton (by omega) _ _
  leibniz := by
    intro p q _ a b
    have hl : extMul (p + 1) q (extMod (p + 1)).zero b = (extMod (p + 1 + q)).zero := by
      match p, q with
      | 0, 0 => rfl
      | 0, _ + 1 => exact extMod_subsingleton (by omega) _ _
      | _ + 1, _ => exact extMod_subsingleton (by omega) _ _
    have hr : extMul p (q + 1) a (extMod (q + 1)).zero = (extMod (p + (q + 1))).zero := by
      match p, q with
      | 0, 0 => cases a <;> rfl
      | 0, _ + 1 => exact extMod_subsingleton (by omega) _ _
      | _ + 1, _ => exact extMod_subsingleton (by omega) _ _
    change (extMod (p + q + 1)).zero =
      (extMod (p + q + 1)).add
        (pshCast extCpx (by omega) () (extMul (p + 1) q (extMod (p + 1)).zero b))
        (signSmul (extMod (p + q + 1)) p (extMul p (q + 1) a (extMod (q + 1)).zero))
    rw [hl, hr, pshCast_zero]
    change (extMod (p + q + 1)).zero =
      (extMod (p + q + 1)).add (extMod (p + q + 1)).zero (signSmul (extMod (p + q + 1)) p (extMod (p + q + 1)).zero)
    rw [signSmul_zero, (extMod (p + q + 1)).zero_add]

/-- Degree-0 endomorphism `e_1 : Λ*(x) → Λ*(x)` projecting onto degree 1 (`1 ↦ 0`, `x ↦ x`). -/
private def extProj1 : HomCochain extCpx extCpx 0 where
  comp
    | 0 => (zeroHomCochain extCpx extCpx 0).comp 0
    | 1 => idPShHom (extCpx.obj 1)
    | n + 2 => (zeroHomCochain extCpx extCpx 0).comp (n + 2)

private theorem extProj1_isCocycle : IsHomCocycle extProj1 := by
  intro n U x
  cases U
  change (extMod (n + 1)).sub (extMod (n + 1)).zero
      (signSmul (extMod (n + 1)) 0 (pshCast extCpx (by omega) () (((extProj1.comp (n + 1)).app ()).toFun (extMod (n + 1)).zero))) =
    (extMod (n + 1)).zero
  rw [khom_map_zero, pshCast_zero, signSmul_zero, km_sub_self]

private theorem extProj1_eval_coboundary :
    IsGlobalCoboundary extCpx (evalAtOne extDGA extCpx extProj1) := fun _ => rfl

private theorem extProj1_not_coboundary : ¬ IsHomCoboundary extProj1 := by
  rintro ⟨h, hh⟩
  have h1 := hh 1 () true
  change true = xor (((extCpx.d 0).app ()).toFun (((h.comp 0).app ()).toFun true))
      (((h.comp 1).app ()).toFun (((extCpx.d 1).app ()).toFun true)) at h1
  have h0 : ((h.comp 1).app ()).toFun (extMod 2).zero = false := khom_map_zero ((h.comp 1).app ())
  change true = xor false (((h.comp 1).app ()).toFun (extMod 2).zero) at h1
  rw [h0] at h1
  exact Bool.noConfusion h1

private theorem extDGA_eval_not_qis : ¬ IsEvalQis extDGA extCpx := fun hq =>
  extProj1_not_coboundary (hq.1 0 extProj1 extProj1_isCocycle extProj1_eval_coboundary)

end OMA.S_mo_379610.Proof

theorem OMA.solution : type_of% @OMA.S_mo_379610.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro K C A
    exact ⟨OMA.S_mo_379610.Proof.leftMulMap_unit A,
           OMA.S_mo_379610.Proof.leftMulMap_cup A,
           OMA.S_mo_379610.Proof.leftMulMap_diff A,
           fun p f U => OMA.S_mo_379610.Proof.evalAtOne_diff A A.cpx f U,
           OMA.S_mo_379610.Proof.evalAtOne_leftMulMap A⟩
  · -- Part 2
    intro K C A I q
    refine ⟨OMA.S_mo_379610.Proof.leftMulModMap_unit I,
            OMA.S_mo_379610.Proof.leftMulModMap_cup I,
            OMA.S_mo_379610.Proof.leftMulModMap_diff I,
            OMA.S_mo_379610.Proof.evalAtQOne_leftMulModMap I q, ?_⟩
    intro hq hev
    refine ⟨fun p a ha => OMA.S_mo_379610.Proof.leftMulModMap_cocycle I ha,
            fun p a a' h => OMA.S_mo_379610.Proof.leftMulModMap_cohom I h, ?_, ?_⟩
    · intro p a ha hcb
      have hev_cb := OMA.S_mo_379610.Proof.evalAtQOne_coboundary q.chain hcb
      have hq_cb := OMA.S_mo_379610.Proof.isGlobalCoboundary_congr I.cpx
        (OMA.S_mo_379610.Proof.evalAtQOne_leftMulModMap I q p a) hev_cb
      exact hq.1 p a ha hq_cb
    · intro p g hg
      have hg_ev : OMA.S_mo_379610.IsGlobalCocycle I.cpx (OMA.S_mo_379610.evalAtQOne q.chain g) :=
        OMA.S_mo_379610.Proof.evalAtOne_cocycle A I.cpx (OMA.S_mo_379610.Proof.preComp_cocycle q.chain hg)
      rcases hq.2 p (OMA.S_mo_379610.evalAtQOne q.chain g) hg_ev with ⟨a, ha, hcoh⟩
      refine ⟨a, ha, ?_⟩
      have hcoc : OMA.S_mo_379610.IsHomCocycle (OMA.S_mo_379610.subHomCochain (OMA.S_mo_379610.leftMulModMap I a) g) :=
        OMA.S_mo_379610.Proof.isHomCocycle_sub (OMA.S_mo_379610.Proof.leftMulModMap_cocycle I ha) hg
      apply hev.1 p _ hcoc
      apply OMA.S_mo_379610.Proof.isGlobalCoboundary_congr I.cpx _ hcoh
      intro U
      change ((I.cpx.obj p).sec U).sub ((OMA.S_mo_379610.globalMap q.chain p a).val U)
          ((OMA.S_mo_379610.evalAtQOne q.chain g).val U) =
        OMA.S_mo_379610.pshCast I.cpx (Nat.zero_add p) U
          (((I.cpx.obj (0 + p)).sec U).sub
            ((((OMA.S_mo_379610.leftMulModMap I a).comp 0).app U).toFun (((q.chain.map 0).app U).toFun (A.unit.val U)))
            (((g.comp 0).app U).toFun (((q.chain.map 0).app U).toFun (A.unit.val U))))
      rw [OMA.S_mo_379610.Proof.pshCast_sub]
      change ((I.cpx.obj p).sec U).sub ((OMA.S_mo_379610.globalMap q.chain p a).val U)
          ((OMA.S_mo_379610.evalAtQOne q.chain g).val U) =
        ((I.cpx.obj p).sec U).sub ((OMA.S_mo_379610.evalAtQOne q.chain (OMA.S_mo_379610.leftMulModMap I a)).val U)
          ((OMA.S_mo_379610.evalAtQOne q.chain g).val U)
      rw [OMA.S_mo_379610.Proof.evalAtQOne_leftMulModMap I q p a U]
  · -- Part 3
    intro K C A I q hq hpre hev
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p a ha
      exact hpre.2 p (OMA.S_mo_379610.postComp q (OMA.S_mo_379610.leftMulMap A a))
        (OMA.S_mo_379610.Proof.postComp_cocycle q (OMA.S_mo_379610.Proof.leftMulMap_cocycle A ha))
    · intro p a g g' hg hg' h1 h2
      have hdiff : OMA.S_mo_379610.HomCohom (OMA.S_mo_379610.preComp q g) (OMA.S_mo_379610.preComp q g') :=
        OMA.S_mo_379610.Proof.homCohom_trans h1 (OMA.S_mo_379610.Proof.homCohom_symm h2)
      apply hpre.1 p (OMA.S_mo_379610.subHomCochain g g') (OMA.S_mo_379610.Proof.isHomCocycle_sub hg hg')
      exact OMA.S_mo_379610.Proof.isHomCoboundary_congr
        (fun n U x => (OMA.S_mo_379610.Proof.preComp_sub q g g' n U x).symm) hdiff
    · intro p g hg
      have hg_ev : OMA.S_mo_379610.IsGlobalCocycle I (OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)) :=
        OMA.S_mo_379610.Proof.evalAtOne_cocycle A I (OMA.S_mo_379610.Proof.preComp_cocycle q hg)
      rcases hq.2 p (OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)) hg_ev with ⟨a, ha, hcoh⟩
      refine ⟨a, ha, ?_⟩
      have hcoc : OMA.S_mo_379610.IsHomCocycle
          (OMA.S_mo_379610.subHomCochain (OMA.S_mo_379610.preComp q g)
            (OMA.S_mo_379610.postComp q (OMA.S_mo_379610.leftMulMap A a))) :=
        OMA.S_mo_379610.Proof.isHomCocycle_sub
          (OMA.S_mo_379610.Proof.preComp_cocycle q hg)
          (OMA.S_mo_379610.Proof.postComp_cocycle q (OMA.S_mo_379610.Proof.leftMulMap_cocycle A ha))
      apply hev.1 p _ hcoc
      have hsym : OMA.S_mo_379610.GlobalCohom I
          (OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g))
          (OMA.S_mo_379610.globalMap q p a) := by
        cases p with
        | zero =>
          intro U
          have h0 := OMA.S_mo_379610.Proof.km_eq_of_sub_eq_zero ((I.obj 0).sec U) _ _ (hcoh U)
          change ((I.obj 0).sec U).sub _ _ = _
          rw [h0]; exact OMA.S_mo_379610.Proof.km_sub_self _ _
        | succ m =>
          rcases hcoh with ⟨u, hu⟩
          let negU : OMA.S_mo_379610.GlobalSec (I.obj m) :=
            { val := fun U => ((I.obj m).sec U).neg (u.val U)
              compat := fun f => by
                rw [OMA.S_mo_379610.Proof.khom_map_neg, u.compat f] }
          refine ⟨negU, fun U => ?_⟩
          have h1 := hu U
          change ((I.obj (m + 1)).sec U).sub ((OMA.S_mo_379610.globalMap q (m + 1) a).val U)
              ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)).val U) =
            ((I.d m).app U).toFun (u.val U) at h1
          change ((I.obj (m + 1)).sec U).sub ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)).val U)
              ((OMA.S_mo_379610.globalMap q (m + 1) a).val U) =
            ((I.d m).app U).toFun (((I.obj m).sec U).neg (u.val U))
          rw [OMA.S_mo_379610.Proof.khom_map_neg, ← h1, OMA.S_mo_379610.Proof.km_neg_sub]
      apply OMA.S_mo_379610.Proof.isGlobalCoboundary_congr I _ hsym
      intro U
      rw [OMA.S_mo_379610.Proof.evalAtOne_sub A I]
      change ((I.obj p).sec U).sub ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)).val U)
          ((OMA.S_mo_379610.globalMap q p a).val U) =
        ((I.obj p).sec U).sub ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.preComp q g)).val U)
          ((OMA.S_mo_379610.evalAtOne A I (OMA.S_mo_379610.postComp q (OMA.S_mo_379610.leftMulMap A a))).val U)
      rw [OMA.S_mo_379610.Proof.evalAtOne_postComp_leftMulMap A I q p a U]
    · intro p r a b g h ha hb hg hh hga hhb
      exact OMA.S_mo_379610.Proof.yoneda_cup_zigzag A I q ha hb hg hh hga hhb
  · -- Part 4
    exact ⟨⟨OMA.S_mo_379610.Proof.F2, OMA.S_mo_379610.Proof.BC2Cat,
            OMA.S_mo_379610.Proof.f2c2DGA, OMA.S_mo_379610.Proof.f2c2Cocycle1,
            OMA.S_mo_379610.Proof.f2c2_eval_qis,
            OMA.S_mo_379610.Proof.f2c2Cocycle1_isCocycle,
            OMA.S_mo_379610.Proof.f2c2_cup_not_coboundary,
            OMA.S_mo_379610.Proof.f2c2_yoneda_not_coboundary⟩,
           ⟨OMA.S_mo_379610.Proof.F2, OMA.S_mo_379610.Proof.UnitCat,
            OMA.S_mo_379610.Proof.extDGA, OMA.S_mo_379610.Proof.extProj1,
            OMA.S_mo_379610.Proof.extProj1_isCocycle,
            OMA.S_mo_379610.Proof.extProj1_eval_coboundary,
            OMA.S_mo_379610.Proof.extProj1_not_coboundary,
            OMA.S_mo_379610.Proof.extDGA_eval_not_qis⟩⟩
