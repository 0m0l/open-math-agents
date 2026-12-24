import OMAStatements.S_mo_239173
import Mathlib
-- Credit: @pankajarm

namespace OMA.X245w3C
open OMA.S_mo_239173

instance agI (G : AbGroup) : AddCommGroup G.Carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  add_comm := G.add_comm
  neg_add_cancel := G.add_left_neg
  nsmul := @nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec _ ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩)

theorem gadd (G : AbGroup) (x y : G.Carrier) : G.add x y = x + y := rfl
theorem gzero (G : AbGroup) : G.zero = (0 : G.Carrier) := rfl
theorem gneg (G : AbGroup) (x : G.Carrier) : G.neg x = -x := rfl
theorem gsub (G : AbGroup) (x y : G.Carrier) : abSub G x y = x - y := (sub_eq_add_neg x y).symm

theorem hadd {G H : AbGroup} (f : AbHom G H) (x y : G.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

def toAH {G H : AbGroup} (f : AbHom G H) : G.Carrier →+ H.Carrier :=
  AddMonoidHom.mk' f.toFun (hadd f)

theorem hzero {G H : AbGroup} (f : AbHom G H) : f.toFun 0 = 0 := (toAH f).map_zero
theorem hneg {G H : AbGroup} (f : AbHom G H) (x : G.Carrier) : f.toFun (-x) = - f.toFun x :=
  (toAH f).map_neg x
theorem hsub {G H : AbGroup} (f : AbHom G H) (x y : G.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toAH f).map_sub x y

theorem homologous_equiv (C : ChainComplex) (n : Nat) : Equivalence (Homologous C n) where
  refl x := ⟨0, by rw [gsub, sub_self]; exact hzero _⟩
  symm := fun ⟨b, hb⟩ => ⟨-b, by rw [hneg, hb, gsub, gsub, neg_sub]⟩
  trans := fun ⟨b, hb⟩ ⟨c, hc⟩ => ⟨b + c, by rw [hadd, hb, hc]; simp only [gsub]; abel⟩

theorem dd (C : ChainComplex) (n : Nat) (x : (C.grp (n + 2)).Carrier) :
    (C.d n).toFun ((C.d (n + 1)).toFun x) = 0 := C.d_comp_d n x

def pmk (G H : AbGroup) (x : G.Carrier) (y : H.Carrier) : (prodAb G H).Carrier := (x, y)

theorem pmk_eq_iff {G H : AbGroup} (x x' : G.Carrier) (y y' : H.Carrier) :
    pmk G H x y = pmk G H x' y' ↔ x = x' ∧ y = y' := Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

def pfst {G H : AbGroup} (p : (prodAb G H).Carrier) : G.Carrier := p.1
def psnd {G H : AbGroup} (p : (prodAb G H).Carrier) : H.Carrier := p.2

theorem pmk_eta {G H : AbGroup} (p : (prodAb G H).Carrier) : p = pmk G H (pfst p) (psnd p) := rfl
theorem pfst_pmk {G H : AbGroup} (x : G.Carrier) (y : H.Carrier) : pfst (pmk G H x y) = x := rfl
theorem psnd_pmk {G H : AbGroup} (x : G.Carrier) (y : H.Carrier) : psnd (pmk G H x y) = y := rfl

theorem pzero {G H : AbGroup} : (prodAb G H).zero = pmk G H G.zero H.zero := rfl

theorem cyc0 (C : ChainComplex) (x : (C.grp 0).Carrier) : isCycle C 0 x := trivial

theorem cyc_succ (C : ChainComplex) (m : Nat) (x : (C.grp (m + 1)).Carrier) :
    isCycle C (m + 1) x ↔ (C.d m).toFun x = 0 := Iff.rfl

theorem cyc_add {C : ChainComplex} {n : Nat} {x y : (C.grp n).Carrier}
    (hx : isCycle C n x) (hy : isCycle C n y) : isCycle C n (x + y) := by
  cases n with
  | zero => trivial
  | succ m =>
    rw [cyc_succ] at *
    rw [hadd, hx, hy, add_zero]

theorem cyc_neg {C : ChainComplex} {n : Nat} {x : (C.grp n).Carrier}
    (hx : isCycle C n x) : isCycle C n (-x) := by
  cases n with
  | zero => trivial
  | succ m =>
    rw [cyc_succ] at *
    rw [hneg, hx, neg_zero]

theorem cyc_zero {C : ChainComplex} {n : Nat} : isCycle C n (0 : (C.grp n).Carrier) := by
  cases n with
  | zero => trivial
  | succ m => rw [cyc_succ]; exact hzero _

theorem bd_cyc {C : ChainComplex} {n : Nat} (b : (C.grp (n + 1)).Carrier) :
    isCycle C n ((C.d n).toFun b) := by
  cases n with
  | zero => trivial
  | succ m => rw [cyc_succ]; exact C.d_comp_d m b

theorem map_cyc {C D : ChainComplex} (φ : ChainMap C D) {n : Nat} {x : (C.grp n).Carrier}
    (hx : isCycle C n x) : isCycle D n ((φ.f n).toFun x) := by
  cases n with
  | zero => trivial
  | succ m =>
    rw [cyc_succ] at *
    rw [φ.comm, hx]; exact hzero _

def hmk (C : ChainComplex) (n : Nat) (x : Cycle C n) : (homologyAb C n).Carrier :=
  Quot.mk (Homologous C n) x

theorem hind {C : ChainComplex} {n : Nat} (q : (homologyAb C n).Carrier) :
    ∃ x, q = hmk C n x := by
  obtain ⟨x, hx⟩ := Quot.exists_rep q
  exact ⟨x, hx.symm⟩

theorem mk_eq_iff {C : ChainComplex} {n : Nat} (x y : Cycle C n) :
    hmk C n x = hmk C n y ↔ ∃ b, (C.d n).toFun b = x.1 - y.1 := by
  constructor
  · intro h
    have := (homologous_equiv C n).eqvGen_iff.mp (Quot.eqvGen_exact h)
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by rw [hb, gsub]⟩
  · rintro ⟨b, hb⟩
    exact Quot.sound ⟨b, by rw [hb, gsub]⟩

theorem hom_add_mk {C : ChainComplex} {n : Nat} (x y : Cycle C n) :
    (homologyAb C n).add (hmk C n x) (hmk C n y) =
      hmk C n ⟨x.1 + y.1, cyc_add x.2 y.2⟩ := rfl

theorem hom_neg_mk {C : ChainComplex} {n : Nat} (x : Cycle C n) :
    (homologyAb C n).neg (hmk C n x) = hmk C n ⟨-x.1, cyc_neg x.2⟩ := rfl

theorem hom_zero_eq {C : ChainComplex} {n : Nat} :
    (homologyAb C n).zero = hmk C n ⟨0, cyc_zero⟩ := rfl

theorem ind_mk {C D : ChainComplex} (φ : ChainMap C D) {n : Nat} (x : Cycle C n) :
    (inducedHomologyHom φ n).toFun (hmk C n x) =
      hmk D n ⟨(φ.f n).toFun x.1, map_cyc φ x.2⟩ := rfl

theorem mk_eq_zero_iff {C : ChainComplex} {n : Nat} (x : Cycle C n) :
    hmk C n x = (homologyAb C n).zero ↔ ∃ b, (C.d n).toFun b = x.1 := by
  rw [hom_zero_eq, mk_eq_iff]
  simp only [sub_zero]

section SES
variable {A B1 B2 C : ChainComplex} (f1 : ChainMap A B1) (f2 : ChainMap A B2)
  (g1 : ChainMap B1 C) (g2 : ChainMap B2 C)

structure IsSES : Prop where
  inj : ∀ n a, (f1.f n).toFun a = 0 → (f2.f n).toFun a = 0 → a = 0
  comp : ∀ n a, (g1.f n).toFun ((f1.f n).toFun a) = (g2.f n).toFun ((f2.f n).toFun a)
  ex : ∀ n b1 b2, (g1.f n).toFun b1 + (g2.f n).toFun b2 = 0 →
    ∃ a, (f1.f n).toFun a = b1 ∧ -(f2.f n).toFun a = b2
  surj : ∀ n c, ∃ b1 b2, (g1.f n).toFun b1 + (g2.f n).toFun b2 = c

def IsLift (n : Nat) (z : (C.grp (n + 1)).Carrier) (a : (A.grp n).Carrier) : Prop :=
  ∃ b1 b2, (g1.f (n + 1)).toFun b1 + (g2.f (n + 1)).toFun b2 = z ∧
    (f1.f n).toFun a = (B1.d n).toFun b1 ∧ -(f2.f n).toFun a = (B2.d n).toFun b2

variable {f1 f2 g1 g2}

theorem exists_lift (hS : IsSES f1 f2 g1 g2) (n : Nat) (z : (C.grp (n + 1)).Carrier)
    (hz : isCycle C (n + 1) z) : ∃ a, IsLift f1 f2 g1 g2 n z a := by
  obtain ⟨b1, b2, hb⟩ := hS.surj (n + 1) z
  have h : (g1.f n).toFun ((B1.d n).toFun b1) + (g2.f n).toFun ((B2.d n).toFun b2) = 0 := by
    rw [← g1.comm, ← g2.comm, ← hadd, hb]; exact hz
  obtain ⟨a, h1, h2⟩ := hS.ex n _ _ h
  exact ⟨a, b1, b2, hb, h1, h2⟩

theorem lift_cyc (hS : IsSES f1 f2 g1 g2) {n : Nat} {z : (C.grp (n + 1)).Carrier}
    {a : (A.grp n).Carrier} (hl : IsLift f1 f2 g1 g2 n z a) : isCycle A n a := by
  obtain ⟨b1, b2, _, h1, h2⟩ := hl
  cases n with
  | zero => trivial
  | succ m =>
    rw [cyc_succ]
    apply hS.inj m
    · rw [← f1.comm, h1]; exact dd B1 m b1
    · have : (f2.f (m + 1)).toFun a = -(B2.d (m + 1)).toFun b2 := by rw [← h2, neg_neg]
      rw [← f2.comm, this, hneg, dd B2 m b2, neg_zero]

theorem lift_add {n : Nat} {z z' : (C.grp (n + 1)).Carrier} {a a' : (A.grp n).Carrier}
    (hl : IsLift f1 f2 g1 g2 n z a) (hl' : IsLift f1 f2 g1 g2 n z' a') :
    IsLift f1 f2 g1 g2 n (z + z') (a + a') := by
  obtain ⟨b1, b2, hb, h1, h2⟩ := hl
  obtain ⟨b1', b2', hb', h1', h2'⟩ := hl'
  refine ⟨b1 + b1', b2 + b2', ?_, ?_, ?_⟩
  · rw [hadd, hadd, ← hb, ← hb']; abel
  · rw [hadd, hadd, h1, h1']
  · rw [hadd, hadd, ← h2, ← h2', neg_add]

theorem lift_unique (hS : IsSES f1 f2 g1 g2) {n : Nat} {z z' : (C.grp (n + 1)).Carrier}
    {a a' : (A.grp n).Carrier}
    (hl : IsLift f1 f2 g1 g2 n z a) (hl' : IsLift f1 f2 g1 g2 n z' a')
    (hzz : ∃ c, (C.d (n + 1)).toFun c = z - z') :
    ∃ e, (A.d n).toFun e = a - a' := by
  obtain ⟨b1, b2, hb, h1, h2⟩ := hl
  obtain ⟨b1', b2', hb', h1', h2'⟩ := hl'
  obtain ⟨c, hc⟩ := hzz
  obtain ⟨e1, e2, he⟩ := hS.surj (n + 2) c
  have hsum : (g1.f (n + 1)).toFun (b1 - b1' - (B1.d (n + 1)).toFun e1) +
      (g2.f (n + 1)).toFun (b2 - b2' - (B2.d (n + 1)).toFun e2) = 0 := by
    rw [hsub, hsub, hsub, hsub, ← g1.comm, ← g2.comm]
    have : (C.d (n + 1)).toFun ((g1.f (n + 2)).toFun e1) +
        (C.d (n + 1)).toFun ((g2.f (n + 2)).toFun e2) = z - z' := by
      rw [← hadd, he, hc]
    rw [← hb, ← hb'] at this
    rw [← sub_eq_zero.mpr this.symm]
    abel
  obtain ⟨e, he1, he2⟩ := hS.ex (n + 1) _ _ hsum
  refine ⟨e, ?_⟩
  have := hS.inj n ((A.d n).toFun e - (a - a'))
  rw [← sub_eq_zero]
  apply this
  · rw [hsub, hsub, ← f1.comm, he1, hsub, hsub, dd, h1, h1']; abel
  · rw [hsub, hsub, ← f2.comm]
    have k1 : (f2.f n).toFun a = -(B2.d n).toFun b2 := by rw [← h2, neg_neg]
    have k2 : (f2.f n).toFun a' = -(B2.d n).toFun b2' := by rw [← h2', neg_neg]
    have k3 : (f2.f (n + 1)).toFun e = -(b2 - b2' - (B2.d (n + 1)).toFun e2) := by
      rw [← he2, neg_neg]
    rw [k1, k2, k3, hneg, hsub, hsub, dd]; abel

variable (f1 f2 g1 g2)

noncomputable def connMap (hS : IsSES f1 f2 g1 g2) (n : Nat) :
    AbHom (homologyAb C (n + 1)) (homologyAb A n) where
  toFun := Quot.lift
    (fun z => Quot.mk (Homologous A n)
      ⟨Classical.choose (exists_lift hS n z.1 z.2),
        lift_cyc hS (Classical.choose_spec (exists_lift hS n z.1 z.2))⟩)
    (fun z z' h => (mk_eq_iff (C := A) _ _).2 (lift_unique hS
      (Classical.choose_spec (exists_lift hS n z.1 z.2))
      (Classical.choose_spec (exists_lift hS n z'.1 z'.2))
      (by obtain ⟨b, hb⟩ := h; exact ⟨b, by rw [hb, gsub]⟩)))
  map_add x y := by
    obtain ⟨z, rfl⟩ := hind x
    obtain ⟨z', rfl⟩ := hind y
    show hmk A n _ = (homologyAb A n).add (hmk A n _) (hmk A n _)
    rw [hom_add_mk, mk_eq_iff]
    exact lift_unique hS (Classical.choose_spec (exists_lift hS n _ (cyc_add z.2 z'.2)))
      (lift_add (Classical.choose_spec (exists_lift hS n z.1 z.2))
        (Classical.choose_spec (exists_lift hS n z'.1 z'.2)))
      ⟨0, by rw [hzero, sub_self]⟩

variable {f1 f2 g1 g2}

theorem conn_mk (hS : IsSES f1 f2 g1 g2) {n : Nat} (z : Cycle C (n + 1))
    (a : (A.grp n).Carrier) (hl : IsLift f1 f2 g1 g2 n z.1 a) :
    (connMap f1 f2 g1 g2 hS n).toFun (hmk C (n + 1) z) =
      hmk A n ⟨a, lift_cyc hS hl⟩ := by
  show hmk A n _ = _
  rw [mk_eq_iff]
  exact lift_unique hS (Classical.choose_spec (exists_lift hS n z.1 z.2)) hl
    ⟨0, by rw [hzero, sub_self]⟩

end SES

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

theorem les {A B1 B2 C : ChainComplex} {f1 : ChainMap A B1} {f2 : ChainMap A B2}
    {g1 : ChainMap B1 C} {g2 : ChainMap B2 C} (hS : IsSES f1 f2 g1 g2)
    (α : ∀ n, AbHom (homologyAb A n) (prodAb (homologyAb B1 n) (homologyAb B2 n)))
    (hα : ∀ n c, (α n).toFun c = pmk _ _ ((inducedHomologyHom f1 n).toFun c)
      ((homologyAb B2 n).neg ((inducedHomologyHom f2 n).toFun c)))
    (β : ∀ n, AbHom (prodAb (homologyAb B1 n) (homologyAb B2 n)) (homologyAb C n))
    (hβ : ∀ n p, (β n).toFun p = (homologyAb C n).add ((inducedHomologyHom g1 n).toFun (pfst p))
      ((inducedHomologyHom g2 n).toFun (psnd p))) :
    ∃ conn : ∀ n : Nat, AbHom (homologyAb C (n + 1)) (homologyAb A n),
      (∀ n p, (β n).toFun p = (homologyAb C n).zero ↔ ∃ c, (α n).toFun c = p) ∧
      (∀ n w, (conn n).toFun w = (homologyAb A n).zero ↔ ∃ p, (β (n + 1)).toFun p = w) ∧
      (∀ n c, (α n).toFun c = (prodAb (homologyAb B1 n) (homologyAb B2 n)).zero ↔
        ∃ w, (conn n).toFun w = c) ∧
      (∀ w, ∃ p, (β 0).toFun p = w) := by
  refine ⟨connMap f1 f2 g1 g2 hS, ?_, ?_, ?_, ?_⟩
  · intro n p
    obtain ⟨x1, hx1⟩ := hind (pfst p)
    obtain ⟨x2, hx2⟩ := hind (psnd p)
    have hp : p = pmk _ _ (hmk B1 n x1) (hmk B2 n x2) := by rw [pmk_eta p, hx1, hx2]
    subst hp
    rw [hβ, pfst_pmk, psnd_pmk, ind_mk, ind_mk, hom_add_mk, mk_eq_zero_iff]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨e1, e2, he⟩ := hS.surj (n + 1) c
      have hsum : (g1.f n).toFun (x1.1 - (B1.d n).toFun e1) +
          (g2.f n).toFun (x2.1 - (B2.d n).toFun e2) = 0 := by
        rw [hsub, hsub, ← g1.comm, ← g2.comm]
        have : (C.d n).toFun ((g1.f (n + 1)).toFun e1) +
            (C.d n).toFun ((g2.f (n + 1)).toFun e2) =
            (g1.f n).toFun x1.1 + (g2.f n).toFun x2.1 := by
          rw [← hadd, he, hc]
        rw [← sub_eq_zero.mpr this.symm]
        abel
      obtain ⟨a, ha1, ha2⟩ := hS.ex n _ _ hsum
      have hac : isCycle A n a := by
        cases n with
        | zero => trivial
        | succ m =>
          rw [cyc_succ]
          apply hS.inj m
          · rw [← f1.comm, ha1, hsub, dd]
            have := x1.2
            rw [cyc_succ] at this
            rw [this, sub_zero]
          · have k : (f2.f (m + 1)).toFun a = -(x2.1 - (B2.d (m + 1)).toFun e2) := by
              rw [← ha2, neg_neg]
            rw [← f2.comm, k, hneg, hsub, dd]
            have := x2.2
            rw [cyc_succ] at this
            rw [this, sub_zero, neg_zero]
      refine ⟨hmk A n ⟨a, hac⟩, ?_⟩
      rw [hα, ind_mk, ind_mk, hom_neg_mk, pmk_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [mk_eq_iff]
        refine ⟨-e1, ?_⟩
        show _ = (f1.f n).toFun a - x1.1
        rw [ha1, hneg]; abel
      · rw [mk_eq_iff]
        refine ⟨-e2, ?_⟩
        show _ = -(f2.f n).toFun a - x2.1
        rw [ha2, hneg]; abel
    · rintro ⟨c, hc⟩
      obtain ⟨a, rfl⟩ := hind c
      rw [hα, ind_mk, ind_mk, hom_neg_mk, pmk_eq_iff] at hc
      obtain ⟨e1, e2⟩ := hc
      rw [mk_eq_iff] at e1 e2
      obtain ⟨b1, hb1⟩ := e1
      obtain ⟨b2, hb2⟩ := e2
      refine ⟨-((g1.f (n + 1)).toFun b1 + (g2.f (n + 1)).toFun b2), ?_⟩
      show _ = (g1.f n).toFun x1.1 + (g2.f n).toFun x2.1
      rw [hneg, hadd, g1.comm, g2.comm]
      erw [hb1, hb2]
      rw [hsub, hsub, hneg, hS.comp]; abel
  · intro n w
    obtain ⟨z, rfl⟩ := hind w
    obtain ⟨a, hl⟩ := exists_lift hS n z.1 z.2
    rw [conn_mk hS z a hl, mk_eq_zero_iff]
    constructor
    · rintro ⟨a1, ha1⟩
      have hl' := hl
      obtain ⟨b1, b2, hb, h1, h2⟩ := hl'
      have c1 : isCycle B1 (n + 1) (b1 - (f1.f (n + 1)).toFun a1) := by
        rw [cyc_succ, hsub, f1.comm]
        erw [ha1]
        rw [h1, sub_self]
      have c2 : isCycle B2 (n + 1) (b2 + (f2.f (n + 1)).toFun a1) := by
        rw [cyc_succ, hadd, f2.comm]
        erw [ha1]
        rw [← h2]; exact neg_add_cancel _
      refine ⟨pmk _ _ (hmk B1 (n + 1) ⟨_, c1⟩) (hmk B2 (n + 1) ⟨_, c2⟩), ?_⟩
      rw [hβ, pfst_pmk, psnd_pmk, ind_mk, ind_mk, hom_add_mk, mk_eq_iff]
      refine ⟨0, ?_⟩
      show _ = (g1.f (n + 1)).toFun (b1 - _) + (g2.f (n + 1)).toFun (b2 + _) - z.1
      rw [hzero, hsub, hadd, hS.comp, ← hb]; abel
    · rintro ⟨p, hp⟩
      obtain ⟨x1, hx1⟩ := hind (pfst p)
      obtain ⟨x2, hx2⟩ := hind (psnd p)
      rw [hβ, hx1, hx2, ind_mk, ind_mk, hom_add_mk, mk_eq_iff] at hp
      obtain ⟨c, hc⟩ := hp
      obtain ⟨e1, e2, he⟩ := hS.surj (n + 2) c
      have hl0 : IsLift f1 f2 g1 g2 n z.1 0 := by
        refine ⟨x1.1 - (B1.d (n + 1)).toFun e1, x2.1 - (B2.d (n + 1)).toFun e2, ?_, ?_, ?_⟩
        · rw [hsub, hsub, ← g1.comm, ← g2.comm]
          have : (C.d (n + 1)).toFun ((g1.f (n + 2)).toFun e1) +
              (C.d (n + 1)).toFun ((g2.f (n + 2)).toFun e2) =
              (g1.f (n + 1)).toFun x1.1 + (g2.f (n + 1)).toFun x2.1 - z.1 := by
            rw [← hadd, he, hc]
          rw [← sub_eq_zero, ← sub_eq_zero.mpr this.symm]; abel
        · have := x1.2
          rw [cyc_succ] at this
          rw [hzero, hsub, this, dd, sub_zero]
        · have := x2.2
          rw [cyc_succ] at this
          rw [hzero, neg_zero, hsub, this, dd, sub_zero]
      obtain ⟨e, he⟩ := lift_unique hS hl hl0 ⟨0, by rw [hzero, sub_self]⟩
      exact ⟨e, by rw [he, sub_zero]⟩
  · intro n c
    obtain ⟨a, rfl⟩ := hind c
    rw [hα, ind_mk, ind_mk, hom_neg_mk, pzero, pmk_eq_iff, mk_eq_zero_iff, mk_eq_zero_iff]
    constructor
    · rintro ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
      have cz : isCycle C (n + 1) ((g1.f (n + 1)).toFun b1 + (g2.f (n + 1)).toFun b2) := by
        rw [cyc_succ, hadd, g1.comm, g2.comm]
        erw [hb1, hb2]
        rw [hneg, hS.comp, add_neg_cancel]
      have hl : IsLift f1 f2 g1 g2 n ((g1.f (n + 1)).toFun b1 + (g2.f (n + 1)).toFun b2) a.1 :=
        ⟨b1, b2, rfl, hb1.symm, hb2.symm⟩
      exact ⟨hmk C (n + 1) ⟨_, cz⟩, conn_mk hS ⟨_, cz⟩ a.1 hl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := hind w
      obtain ⟨a', hl⟩ := exists_lift hS n z.1 z.2
      rw [conn_mk hS z a' hl, mk_eq_iff] at hw
      obtain ⟨e, he⟩ := hw
      have hl' := hl
      obtain ⟨b1, b2, _, h1, h2⟩ := hl'
      refine ⟨⟨b1 - (f1.f (n + 1)).toFun e, ?_⟩, ⟨b2 + (f2.f (n + 1)).toFun e, ?_⟩⟩
      · show _ = (f1.f n).toFun a.1
        rw [hsub, f1.comm, he, ← h1, hsub]; abel
      · show _ = -(f2.f n).toFun a.1
        rw [hadd, f2.comm, he, ← h2, hsub]; abel
  · intro w
    obtain ⟨z, rfl⟩ := hind w
    obtain ⟨b1, b2, hb⟩ := hS.surj 0 z.1
    refine ⟨pmk _ _ (hmk B1 0 ⟨b1, cyc0 _ _⟩) (hmk B2 0 ⟨b2, cyc0 _ _⟩), ?_⟩
    rw [hβ, pfst_pmk, psnd_pmk, ind_mk, ind_mk, hom_add_mk, mk_eq_iff]
    refine ⟨0, ?_⟩
    show _ = (g1.f 0).toFun b1 + (g2.f 0).toFun b2 - z.1
    rw [hzero, hb, sub_self]

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

section Nerve
variable (H : SmallGroupoid)

def fgt (P : H.Obj → Bool) : GroupoidFunctor (restrictSmallGroupoid H P) H where
  obj x := x.1
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def incl {P Q : H.Obj → Bool} (hPQ : ∀ x, P x = true → Q x = true) :
    GroupoidFunctor (restrictSmallGroupoid H P) (restrictSmallGroupoid H Q) where
  obj x := ⟨x.1, hPQ x.1 x.2⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def liftCh (P : H.Obj → Bool) (hsat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) :
    ∀ {k : Nat} {x : H.Obj} (hx : P x = true), NerveChain H k x →
      NerveChain (restrictSmallGroupoid H P) k ⟨x, hx⟩
  | 0, _, _, NerveChain.nil _ => NerveChain.nil _
  | _ + 1, _, hx, NerveChain.cons (y := y) f rest =>
      NerveChain.cons (y := ⟨y, (hsat f).symm.trans hx⟩) f (liftCh P hsat _ rest)

variable {H}

theorem fgt_liftCh (P : H.Obj → Bool) (hsat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y)
    {k : Nat} {x : H.Obj} (hx : P x = true) (ch : NerveChain H k x) :
    mapNerveChain (fgt H P) (liftCh H P hsat hx ch) = ch := by
  induction ch with
  | nil x => rfl
  | cons f rest ih =>
    exact congrArg (NerveChain.cons (G := H) f) (ih _)

theorem liftCh_fgt (P : H.Obj → Bool) (hsat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y)
    {k : Nat} {x : (restrictSmallGroupoid H P).Obj}
    (ch : NerveChain (restrictSmallGroupoid H P) k x) :
    liftCh H P hsat x.2 (mapNerveChain (fgt H P) ch) = ch := by
  induction ch with
  | nil x => rfl
  | cons f rest ih =>
    exact congrArg (NerveChain.cons (G := restrictSmallGroupoid H P) f) ih

theorem fgt_incl_ch {P Q : H.Obj → Bool} (hPQ : ∀ x, P x = true → Q x = true)
    {k : Nat} {x : (restrictSmallGroupoid H P).Obj}
    (ch : NerveChain (restrictSmallGroupoid H P) k x) :
    mapNerveChain (fgt H Q) (mapNerveChain (incl H hPQ) ch) = mapNerveChain (fgt H P) ch := by
  induction ch with
  | nil x => rfl
  | cons f rest ih =>
    exact congrArg (NerveChain.cons (G := H) f) ih

def liftS (P : H.Obj → Bool) (hsat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) {k : Nat}
    (σ : NerveSimplex H k) (h : P σ.1 = true) : NerveSimplex (restrictSmallGroupoid H P) k :=
  ⟨⟨σ.1, h⟩, liftCh H P hsat h σ.2⟩

theorem fgt_liftS (P : H.Obj → Bool) (hsat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) {k : Nat}
    (σ : NerveSimplex H k) (h : P σ.1 = true) :
    mapNerve (fgt H P) (liftS P hsat σ h) = σ := by
  obtain ⟨x, ch⟩ := σ
  exact congrArg (Sigma.mk x) (fgt_liftCh P hsat h ch)

theorem liftS_fgt (P : H.Obj → Bool) (hsat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) {k : Nat}
    (σ : NerveSimplex (restrictSmallGroupoid H P) k) :
    liftS P hsat (mapNerve (fgt H P) σ) σ.1.2 = σ := by
  obtain ⟨x, ch⟩ := σ
  exact congrArg (Sigma.mk x) (liftCh_fgt P hsat ch)

theorem fgt_inj (P : H.Obj → Bool) (hsat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) {k : Nat} :
    Function.Injective (fun σ : NerveSimplex (restrictSmallGroupoid H P) k => mapNerve (fgt H P) σ) := by
  intro σ τ h
  have h1 := liftS_fgt P hsat σ
  have h2 := liftS_fgt P hsat τ
  simp only at h
  rw [← h1, ← h2]
  congr 1

theorem fgt_incl {P Q : H.Obj → Bool} (hPQ : ∀ x, P x = true → Q x = true) {k : Nat}
    (σ : NerveSimplex (restrictSmallGroupoid H P) k) :
    mapNerve (fgt H Q) (mapNerve (incl H hPQ) σ) = mapNerve (fgt H P) σ := by
  obtain ⟨x, ch⟩ := σ
  exact congrArg (Sigma.mk x.1) (fgt_incl_ch hPQ ch)

end Nerve

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

section FC
variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] {A : AbGroup}

def cf (c : (freeChainAb α A).Carrier) : α → A.Carrier :=
  Quot.lift (fun l => listCoeff A l) (fun _ _ h => funext h) c

def fmk (l : List (α × A.Carrier)) : (freeChainAb α A).Carrier := Quot.mk _ l

theorem fc_ind (c : (freeChainAb α A).Carrier) : ∃ l, c = fmk l := by
  obtain ⟨l, hl⟩ := Quot.exists_rep c
  exact ⟨l, hl.symm⟩

theorem cf_fmk (l : List (α × A.Carrier)) : cf (fmk l) = listCoeff A l := rfl

theorem cf_ext {c c' : (freeChainAb α A).Carrier} (h : ∀ s, cf c s = cf c' s) : c = c' := by
  obtain ⟨l, rfl⟩ := fc_ind c
  obtain ⟨l', rfl⟩ := fc_ind c'
  exact Quot.sound h

theorem lc_cons (p : α × A.Carrier) (l : List (α × A.Carrier)) (x : α) :
    listCoeff A (p :: l) x = if p.1 = x then p.2 + listCoeff A l x else listCoeff A l x := rfl

theorem lc_nil (x : α) : listCoeff A ([] : List (α × A.Carrier)) x = 0 := rfl

theorem lc_append (l1 l2 : List (α × A.Carrier)) (x : α) :
    listCoeff A (l1 ++ l2) x = listCoeff A l1 x + listCoeff A l2 x := by
  induction l1 with
  | nil => rw [List.nil_append, lc_nil, zero_add]
  | cons p tl ih =>
    rw [List.cons_append, lc_cons, lc_cons, ih]
    split_ifs
    · rw [add_assoc]
    · rfl

theorem lc_neg (l : List (α × A.Carrier)) (x : α) :
    listCoeff A (l.map (fun p => (p.1, A.neg p.2))) x = -listCoeff A l x := by
  induction l with
  | nil => rw [List.map_nil, lc_nil, neg_zero]
  | cons p tl ih =>
    rw [List.map_cons, lc_cons, lc_cons, ih]
    split_ifs
    · rw [neg_add]; rfl
    · rfl

theorem cf_add (c c' : (freeChainAb α A).Carrier) (s : α) : cf (c + c') s = cf c s + cf c' s := by
  obtain ⟨l, rfl⟩ := fc_ind c
  obtain ⟨l', rfl⟩ := fc_ind c'
  exact lc_append l l' s

theorem cf_neg (c : (freeChainAb α A).Carrier) (s : α) : cf (-c) s = -cf c s := by
  obtain ⟨l, rfl⟩ := fc_ind c
  exact lc_neg l s

theorem cf_zero (s : α) : cf (0 : (freeChainAb α A).Carrier) s = 0 := rfl

theorem push_fmk (f : α → β) (l : List (α × A.Carrier)) :
    (mapFreeChain A f).toFun (fmk l) = fmk (l.map (fun p => (f p.1, p.2))) := rfl

theorem lc_push_in {f : α → β} (hf : Function.Injective f) (l : List (α × A.Carrier)) (s : α) :
    listCoeff A (l.map (fun p => (f p.1, p.2))) (f s) = listCoeff A l s := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rw [List.map_cons, lc_cons, lc_cons, ih]
    simp only [hf.eq_iff]

theorem lc_push_out {f : α → β} {t : β} (ht : ∀ s, f s ≠ t) (l : List (α × A.Carrier)) :
    listCoeff A (l.map (fun p => (f p.1, p.2))) t = 0 := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    rw [List.map_cons, lc_cons, ih, if_neg (ht p.1)]

theorem cf_push_in {f : α → β} (hf : Function.Injective f) (c : (freeChainAb α A).Carrier)
    (s : α) : cf ((mapFreeChain A f).toFun c) (f s) = cf c s := by
  obtain ⟨l, rfl⟩ := fc_ind c
  exact lc_push_in hf l s

theorem cf_push_out {f : α → β} {t : β} (ht : ∀ s, f s ≠ t) (c : (freeChainAb α A).Carrier) :
    cf ((mapFreeChain A f).toFun c) t = 0 := by
  obtain ⟨l, rfl⟩ := fc_ind c
  exact lc_push_out ht l

theorem push_comp (f : α → β) (g : β → γ) (c : (freeChainAb α A).Carrier) :
    (mapFreeChain A g).toFun ((mapFreeChain A f).toFun c) =
      (mapFreeChain A (fun a => g (f a))).toFun c := by
  obtain ⟨l, rfl⟩ := fc_ind c
  rw [push_fmk, push_fmk, push_fmk, List.map_map]
  rfl

def pullL (r : α → Option γ) (l : List (α × A.Carrier)) : List (γ × A.Carrier) :=
  l.filterMap (fun p => (r p.1).map (fun c => (c, p.2)))

theorem lc_pull (r : α → Option γ) (e : γ → α) (hr : ∀ s c, r s = some c → e c = s)
    (l : List (α × A.Carrier)) (c : γ) :
    listCoeff A (pullL r l) c = if r (e c) = some c then listCoeff A l (e c) else 0 := by
  induction l with
  | nil => unfold pullL; split_ifs <;> rfl
  | cons p tl ih =>
    unfold pullL at ih ⊢
    rw [List.filterMap_cons]
    cases hp : r p.1 with
    | none =>
      simp only [Option.map_none]
      rw [ih]
      split_ifs with h
      · rw [lc_cons, if_neg]
        intro hpe
        rw [hpe, h] at hp
        cases hp
      · rfl
    | some c' =>
      simp only [Option.map_some]
      rw [lc_cons, ih]
      by_cases hc : c' = c
      · subst hc
        have he : e c' = p.1 := hr _ _ hp
        rw [if_pos rfl, he, if_pos hp, lc_cons, if_pos rfl, if_pos hp]
      · simp only [hc, if_false]
        split_ifs with h
        · rw [lc_cons, if_neg]
          intro hpe
          rw [hpe, h] at hp
          exact hc (Option.some_injective _ hp).symm
        · rfl

end FC

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

section DC
variable {A : AbGroup}

def dcf {X : DeltaSet} {n : Nat} (c : ((deltaChainComplex X A).grp n).Carrier) :
    X.Simplex n → A.Carrier := cf (α := X.Simplex n) c

theorem dcf_ext {X : DeltaSet} {n : Nat} {c c' : ((deltaChainComplex X A).grp n).Carrier}
    (h : ∀ s, dcf c s = dcf c' s) : c = c' := cf_ext (α := X.Simplex n) h

theorem dcf_add {X : DeltaSet} {n : Nat} (c c' : ((deltaChainComplex X A).grp n).Carrier)
    (s : X.Simplex n) : dcf (c + c') s = dcf c s + dcf c' s := cf_add (α := X.Simplex n) c c' s

theorem dcf_neg {X : DeltaSet} {n : Nat} (c : ((deltaChainComplex X A).grp n).Carrier)
    (s : X.Simplex n) : dcf (-c) s = -dcf c s := cf_neg (α := X.Simplex n) c s

theorem dcf_zero {X : DeltaSet} {n : Nat} (s : X.Simplex n) :
    dcf (0 : ((deltaChainComplex X A).grp n).Carrier) s = 0 := rfl

theorem dcf_in {X Y : DeltaSet} (f : DeltaMap X Y) {n : Nat}
    (hf : Function.Injective (f.map n)) (c : ((deltaChainComplex X A).grp n).Carrier)
    (s : X.Simplex n) : dcf (((deltaChainMap f A).f n).toFun c) (f.map n s) = dcf c s :=
  cf_push_in (α := X.Simplex n) hf c s

theorem dcf_out {X Y : DeltaSet} (f : DeltaMap X Y) {n : Nat} {t : Y.Simplex n}
    (ht : ∀ s, f.map n s ≠ t) (c : ((deltaChainComplex X A).grp n).Carrier) :
    dcf (((deltaChainMap f A).f n).toFun c) t = 0 :=
  cf_push_out (α := X.Simplex n) ht c

theorem dcm_comp {X Y Z W : DeltaSet} (f : DeltaMap X Y) (g : DeltaMap Y W) (f' : DeltaMap X Z)
    (g' : DeltaMap Z W) {n : Nat} (h : ∀ s, g.map n (f.map n s) = g'.map n (f'.map n s))
    (c : ((deltaChainComplex X A).grp n).Carrier) :
    ((deltaChainMap g A).f n).toFun (((deltaChainMap f A).f n).toFun c) =
      ((deltaChainMap g' A).f n).toFun (((deltaChainMap f' A).f n).toFun c) := by
  show (mapFreeChain A (g.map n)).toFun ((mapFreeChain A (f.map n)).toFun c) =
    (mapFreeChain A (g'.map n)).toFun ((mapFreeChain A (f'.map n)).toFun c)
  have e1 := push_comp (A := A) (f.map n) (g.map n) c
  have e2 := push_comp (A := A) (f'.map n) (g'.map n) c
  have : (fun a => g.map n (f.map n a)) = (fun a => g'.map n (f'.map n a)) := funext h
  rw [this] at e1
  exact e1.trans e2.symm

def dfmk {X : DeltaSet} {n : Nat} (l : List (X.Simplex n × A.Carrier)) :
    ((deltaChainComplex X A).grp n).Carrier := fmk (α := X.Simplex n) l

theorem dcf_pull {X Y : DeltaSet} {n : Nat} (r : Y.Simplex n → Option (X.Simplex n))
    (e : X.Simplex n → Y.Simplex n) (hr : ∀ s c, r s = some c → e c = s)
    (l : List (Y.Simplex n × A.Carrier)) (c : X.Simplex n) :
    dcf (dfmk (X := X) (n := n) (pullL r l)) c =
      if r (e c) = some c then dcf (dfmk (X := Y) (n := n) l) (e c) else 0 :=
  lc_pull r e hr l c

theorem dfc_ind {X : DeltaSet} {n : Nat} (c : ((deltaChainComplex X A).grp n).Carrier) :
    ∃ l : List (X.Simplex n × A.Carrier), c = dfmk l := fc_ind (α := X.Simplex n) c

end DC

section MV
variable {G : DeltaGroupoid}

theorem hIL (U V : SaturatedSubgroupoid G) (n : Nat) :
    ∀ x, (interSubgroupoid U V).mem n x = true → U.mem n x = true := by
  intro x h
  show U.mem n x = true
  have : (U.mem n x && V.mem n x) = true := h
  simp only [Bool.and_eq_true] at this
  exact this.1

theorem hIR (U V : SaturatedSubgroupoid G) (n : Nat) :
    ∀ x, (interSubgroupoid U V).mem n x = true → V.mem n x = true := by
  intro x h
  have : (U.mem n x && V.mem n x) = true := h
  simp only [Bool.and_eq_true] at this
  exact this.2

theorem k_inj (W : SaturatedSubgroupoid G) (n : Nat) :
    Function.Injective ((inclToTotal W).map n) :=
  fun _ _ h => fgt_inj (W.mem n) (W.saturated n) h

theorem k_base (W : SaturatedSubgroupoid G) (n : Nat)
    (σ : (classifyingDeltaSet (restrictDeltaGroupoid G W)).Simplex n) :
    ((inclToTotal W).map n σ).1 = σ.1.1 := rfl

theorem k_mem (W : SaturatedSubgroupoid G) (n : Nat)
    (σ : (classifyingDeltaSet (restrictDeltaGroupoid G W)).Simplex n) :
    W.mem n ((inclToTotal W).map n σ).1 = true := σ.1.2

theorem k_out (W : SaturatedSubgroupoid G) (n : Nat) (σ : (classifyingDeltaSet G).Simplex n)
    (h : W.mem n σ.1 = false) : ∀ s, (inclToTotal W).map n s ≠ σ := by
  intro s hs
  have := k_mem W n s
  rw [hs, h] at this
  cases this

theorem ki (U V : SaturatedSubgroupoid G) (n : Nat)
    (τ : (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :
    (inclToTotal U).map n ((inclInterLeft U V).map n τ) =
      (inclToTotal (interSubgroupoid U V)).map n τ :=
  fgt_incl (hIL U V n) τ

theorem kj (U V : SaturatedSubgroupoid G) (n : Nat)
    (τ : (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V))).Simplex n) :
    (inclToTotal V).map n ((inclInterRight U V).map n τ) =
      (inclToTotal (interSubgroupoid U V)).map n τ :=
  fgt_incl (hIR U V n) τ

theorem i_inj (U V : SaturatedSubgroupoid G) (n : Nat) :
    Function.Injective ((inclInterLeft U V).map n) := by
  intro a b h
  apply k_inj (interSubgroupoid U V) n
  rw [← ki, ← ki, h]

theorem j_inj (U V : SaturatedSubgroupoid G) (n : Nat) :
    Function.Injective ((inclInterRight U V).map n) := by
  intro a b h
  apply k_inj (interSubgroupoid U V) n
  rw [← kj, ← kj, h]

def rW (W : SaturatedSubgroupoid G) (n : Nat) (σ : (classifyingDeltaSet G).Simplex n) :
    Option ((classifyingDeltaSet (restrictDeltaGroupoid G W)).Simplex n) :=
  if h : W.mem n σ.1 = true then some (liftS (W.mem n) (W.saturated n) σ h) else none

theorem rW_spec (W : SaturatedSubgroupoid G) (n : Nat) (σ : (classifyingDeltaSet G).Simplex n)
    (c : (classifyingDeltaSet (restrictDeltaGroupoid G W)).Simplex n) (h : rW W n σ = some c) :
    (inclToTotal W).map n c = σ := by
  unfold rW at h
  split_ifs at h with h1
  cases h
  exact fgt_liftS (W.mem n) (W.saturated n) σ h1

theorem liftS_congr {H : SmallGroupoid} (P : H.Obj → Bool)
    (hsat : ∀ {x y : H.Obj}, H.Mor x y → P x = P y) {k : Nat}
    {σ σ' : NerveSimplex H k} (e : σ = σ') (h : P σ.1 = true) (h' : P σ'.1 = true) :
    liftS P hsat σ h = liftS P hsat σ' h' := by
  subst e; rfl

theorem rW_k (W : SaturatedSubgroupoid G) (n : Nat)
    (c : (classifyingDeltaSet (restrictDeltaGroupoid G W)).Simplex n) :
    rW W n ((inclToTotal W).map n c) = some c := by
  unfold rW
  rw [dif_pos (k_mem W n c)]
  exact congrArg some (liftS_fgt (W.mem n) (W.saturated n) c)

end MV

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

section MV2
variable {G : DeltaGroupoid}

theorem mv_ses (U V : SaturatedSubgroupoid G) (hcov : IsOrbifoldCover G U V) (A : AbGroup) :
    IsSES (deltaChainMap (inclInterLeft U V) A) (deltaChainMap (inclInterRight U V) A)
      (deltaChainMap (inclToTotal U) A) (deltaChainMap (inclToTotal V) A) where
  inj n a h1 _ := by
    apply dcf_ext; intro τ
    rw [← dcf_in (inclInterLeft U V) (i_inj U V n) a τ, h1, dcf_zero, dcf_zero]
  comp n a := dcm_comp _ _ _ _ (fun s => (ki U V n s).trans (kj U V n s).symm) a
  ex n b1 b2 h := by
    obtain ⟨l1, rfl⟩ := dfc_ind b1
    have hpt : ∀ σ, dcf (((deltaChainMap (inclToTotal U) A).f n).toFun (dfmk l1)) σ +
        dcf (((deltaChainMap (inclToTotal V) A).f n).toFun b2) σ = 0 := by
      intro σ; rw [← dcf_add, h, dcf_zero]
    let r := fun σ' => rW (interSubgroupoid U V) n ((inclToTotal U).map n σ')
    have hr : ∀ s c, r s = some c → (inclInterLeft U V).map n c = s := fun s c hc =>
      k_inj U n (by rw [ki]; exact rW_spec _ n _ c hc)
    have hri : ∀ τ, r ((inclInterLeft U V).map n τ) = some τ := fun τ => by
      simp only [r]; rw [ki]; exact rW_k _ n τ
    refine ⟨dfmk (pullL r l1), ?_, ?_⟩
    · apply dcf_ext; intro σ'
      by_cases hv : V.mem n σ'.1.1 = true
      · have hsome : ∃ τ, r σ' = some τ := by
          simp only [r]; unfold rW
          rw [dif_pos]
          · exact ⟨_, rfl⟩
          · show (U.mem n σ'.1.1 && V.mem n σ'.1.1) = true
            rw [σ'.1.2, hv]; rfl
        obtain ⟨τ, hτ⟩ := hsome
        obtain rfl := hr _ _ hτ
        rw [dcf_in _ (i_inj U V n), dcf_pull r _ hr, if_pos (hri τ)]
      · have hout : ∀ τ, (inclInterLeft U V).map n τ ≠ σ' := by
          intro τ hτ; apply hv; rw [← hτ]; exact hIR U V n _ τ.1.2
        rw [dcf_out _ hout]
        have h1 := hpt ((inclToTotal U).map n σ')
        rw [dcf_in _ (k_inj U n), dcf_out _ (k_out V n _ (by rw [k_base]; simpa using hv)), add_zero] at h1
        exact h1.symm
    · apply dcf_ext; intro ρ'
      rw [dcf_neg]
      by_cases hu : U.mem n ρ'.1.1 = true
      · have hsome : ∃ τ, rW (interSubgroupoid U V) n ((inclToTotal V).map n ρ') = some τ := by
          unfold rW
          rw [dif_pos]
          · exact ⟨_, rfl⟩
          · show (U.mem n ρ'.1.1 && V.mem n ρ'.1.1) = true
            rw [ρ'.1.2, hu]; rfl
        obtain ⟨τ, hτ⟩ := hsome
        have he : (inclInterRight U V).map n τ = ρ' :=
          k_inj V n (by rw [kj]; exact rW_spec _ n _ τ hτ)
        subst he
        rw [dcf_in _ (j_inj U V n), dcf_pull r _ hr, if_pos (hri τ)]
        have h1 := hpt ((inclToTotal U).map n ((inclInterLeft U V).map n τ))
        rw [dcf_in _ (k_inj U n)] at h1
        rw [show (inclToTotal U).map n ((inclInterLeft U V).map n τ) =
          (inclToTotal V).map n ((inclInterRight U V).map n τ) from
            (ki U V n τ).trans (kj U V n τ).symm] at h1
        rw [dcf_in _ (k_inj V n)] at h1
        exact neg_eq_of_add_eq_zero_right h1
      · have hout : ∀ τ, (inclInterRight U V).map n τ ≠ ρ' := by
          intro τ hτ; apply hu; rw [← hτ]; exact hIL U V n _ τ.1.2
        rw [dcf_out _ hout, neg_zero]
        have h1 := hpt ((inclToTotal V).map n ρ')
        rw [dcf_in _ (k_inj V n), dcf_out _ (k_out U n _ (by rw [k_base]; simpa using hu)), zero_add] at h1
        exact h1.symm
  surj n c := by
    obtain ⟨l, rfl⟩ := dfc_ind c
    let r2 := fun σ : (classifyingDeltaSet G).Simplex n =>
      if U.mem n σ.1 = true then none else rW V n σ
    have hr2 : ∀ s c, r2 s = some c → (inclToTotal V).map n c = s := by
      intro s c h
      simp only [r2] at h
      split_ifs at h
      exact rW_spec V n s c h
    refine ⟨dfmk (pullL (rW U n) l), dfmk (pullL r2 l), ?_⟩
    apply dcf_ext; intro σ
    rw [dcf_add]
    by_cases hu : U.mem n σ.1 = true
    · obtain ⟨σ'', rfl⟩ : ∃ σ'', (inclToTotal U).map n σ'' = σ :=
        ⟨_, fgt_liftS (U.mem n) (U.saturated n) σ hu⟩
      rw [dcf_in _ (k_inj U n), dcf_pull (rW U n) _ (rW_spec U n), if_pos (rW_k U n σ'')]
      by_cases hr : ∃ ρ, (inclToTotal V).map n ρ = (inclToTotal U).map n σ''
      · obtain ⟨ρ, hρ⟩ := hr
        rw [← hρ, dcf_in _ (k_inj V n), dcf_pull r2 _ hr2, if_neg, add_zero]
        simp only [r2]
        rw [if_pos]
        · simp
        · rw [hρ]; exact hu
      · push Not at hr
        rw [dcf_out _ hr, add_zero]
    · have hv : V.mem n σ.1 = true := (hcov n σ.1).resolve_left hu
      obtain ⟨σ'', rfl⟩ : ∃ σ'', (inclToTotal V).map n σ'' = σ :=
        ⟨_, fgt_liftS (V.mem n) (V.saturated n) σ hv⟩
      rw [dcf_out _ (k_out U n _ (by simpa using hu)), zero_add,
        dcf_in _ (k_inj V n), dcf_pull r2 _ hr2, if_pos]
      simp only [r2]
      rw [if_neg hu]
      exact rW_k V n σ''

end MV2

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

theorem part1 : ∀ (G : DeltaGroupoid) (U V : SaturatedSubgroupoid G) (_ : IsOrbifoldCover G U V)
    (A : AbGroup),
      (∀ n : Nat,
        (∀ c₁ c₂, (mvChainAlpha U V A n).toFun c₁ = (mvChainAlpha U V A n).toFun c₂ → c₁ = c₂) ∧
        (∀ p, (mvChainBeta U V A n).toFun p = ((orbifoldChainComplex G A).grp n).zero ↔
              ∃ c, (mvChainAlpha U V A n).toFun c = p) ∧
        (∀ w, ∃ p, (mvChainBeta U V A n).toFun p = w)) ∧
      ∃ conn : ∀ n : Nat,
        AbHom (orbifoldHomology G A (n + 1))
              (orbifoldHomology (restrictDeltaGroupoid G (interSubgroupoid U V)) A n),
        IsMayerVietorisLES G U V A conn := by
  intro G U V hcov A
  have hS := mv_ses U V hcov A
  refine ⟨fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c1 c2 h
    have h1 : ((deltaChainMap (inclInterLeft U V) A).f n).toFun c1 =
        ((deltaChainMap (inclInterLeft U V) A).f n).toFun c2 := congrArg Prod.fst h
    apply dcf_ext; intro τ
    rw [← dcf_in _ (i_inj U V n) c1, h1, dcf_in _ (i_inj U V n)]
  · intro p
    constructor
    · intro hp
      obtain ⟨a, h1, h2⟩ := hS.ex n p.1 p.2 hp
      exact ⟨a, Prod.ext h1 h2⟩
    · rintro ⟨c, rfl⟩
      show ((deltaChainMap (inclToTotal U) A).f n).toFun
          (((deltaChainMap (inclInterLeft U V) A).f n).toFun c) +
        ((deltaChainMap (inclToTotal V) A).f n).toFun
          (-((deltaChainMap (inclInterRight U V) A).f n).toFun c) = 0
      rw [hneg, hS.comp, add_neg_cancel]
  · intro w
    obtain ⟨b1, b2, h⟩ := hS.surj n w
    exact ⟨(b1, b2), h⟩
  · exact les hS (mvHomologyAlpha U V A) (fun _ _ => rfl) (mvHomologyBeta U V A) (fun _ _ => rfl)

theorem part2 : ∀ (Γ : SmallGroup) (act : DeltaGroupAction Γ)
       (U V : InvariantSubDelta act)
       (_ : ∀ n σ, U.mem n σ = true ∨ V.mem n σ = true)
       (A : AbGroup),
      ∃ (sU sV : SaturatedSubgroupoid (actionDeltaGroupoid Γ act)),
        (∀ n σ, sU.mem n σ = U.mem n σ) ∧
        (∀ n σ, sV.mem n σ = V.mem n σ) ∧
        IsOrbifoldCover (actionDeltaGroupoid Γ act) sU sV ∧
        ∃ conn : ∀ n : Nat,
          AbHom (orbifoldHomology (actionDeltaGroupoid Γ act) A (n + 1))
                (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid Γ act)
                  (interSubgroupoid sU sV)) A n),
          IsMayerVietorisLES (actionDeltaGroupoid Γ act) sU sV A conn := by
  intro Γ act U V hcov A
  let mk : InvariantSubDelta act → SaturatedSubgroupoid (actionDeltaGroupoid Γ act) := fun W =>
    { mem := W.mem
      saturated := fun n {x y} f => by
        have hf : act.act n f.1 x = y := f.2
        rw [← hf]
        exact (W.invariant n f.1 x).symm
      closed_face := fun i x h => W.closed_face i x h }
  have hc : IsOrbifoldCover (actionDeltaGroupoid Γ act) (mk U) (mk V) := fun n x => hcov n x
  exact ⟨mk U, mk V, fun _ _ => rfl, fun _ _ => rfl, hc, (part1 _ (mk U) (mk V) hc A).2⟩

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

section Concrete
variable {A : AbGroup}

theorem dcf_dfmk {X : DeltaSet} {n : Nat} (l : List (X.Simplex n × A.Carrier)) (s : X.Simplex n) :
    dcf (dfmk l) s = listCoeff A l s := rfl

theorem dcf_d0 (X : DeltaSet) (l : List (X.Simplex 1 × A.Carrier)) (s : X.Simplex 0) :
    dcf (((deltaChainComplex X A).d 0).toFun (dfmk l)) s =
      listCoeff A (l.map fun p => (X.face 0 p.1, p.2)) s -
      listCoeff A (l.map fun p => (X.face 1 p.1, p.2)) s := by
  show cf (α := X.Simplex 0) ((0 + fmk (l.map fun p => (X.face 0 p.1, p.2))) +
    -(fmk (l.map fun p => (X.face 1 p.1, p.2)))) s = _
  rw [cf_add, cf_add, cf_neg, cf_zero, zero_add, sub_eq_add_neg]
  rfl

theorem dcf_d1 (X : DeltaSet) (l : List (X.Simplex 2 × A.Carrier)) (s : X.Simplex 1) :
    dcf (((deltaChainComplex X A).d 1).toFun (dfmk l)) s =
      listCoeff A (l.map fun p => (X.face 0 p.1, p.2)) s -
      listCoeff A (l.map fun p => (X.face 1 p.1, p.2)) s +
      listCoeff A (l.map fun p => (X.face 2 p.1, p.2)) s := by
  show cf (α := X.Simplex 1) (((0 + fmk (l.map fun p => (X.face 0 p.1, p.2))) +
    -(fmk (l.map fun p => (X.face 1 p.1, p.2)))) + fmk (l.map fun p => (X.face 2 p.1, p.2))) s = _
  rw [cf_add, cf_add, cf_add, cf_neg, cf_zero, zero_add, sub_eq_add_neg]
  rfl

theorem pt_h1 : ∀ x : (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).Carrier,
    x = (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).zero := by
  intro x
  obtain ⟨z, rfl⟩ := hind x
  rw [mk_eq_zero_iff]
  refine ⟨dfmk [((PUnit.unit : ptDeltaSet.Simplex 2), dcf z.1 PUnit.unit)], ?_⟩
  apply dcf_ext; intro s
  refine (dcf_d1 ptDeltaSet _ _).trans ?_
  simp only [List.map_cons, List.map_nil, lc_cons, lc_nil]
  have e : ∀ t : ptDeltaSet.Simplex 1, t = s := fun t => rfl
  simp only [e, if_true, add_zero, sub_self, zero_add]
  rfl

end Concrete

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

abbrev PG : DeltaGroupoid := actionDeltaGroupoid z2Group ptZ2Action
abbrev PX : DeltaSet := classifyingDeltaSet PG

def pe (g : Bool) : PX.Simplex 1 :=
  ⟨PUnit.unit, NerveChain.cons (y := PUnit.unit) ⟨g, rfl⟩ (NerveChain.nil _)⟩

def pt2 (g h : Bool) : PX.Simplex 2 :=
  ⟨PUnit.unit, NerveChain.cons (y := PUnit.unit) ⟨g, rfl⟩
    (NerveChain.cons (y := PUnit.unit) ⟨h, rfl⟩ (NerveChain.nil _))⟩

theorem pface0 (g h : Bool) : PX.face 0 (pt2 g h) = pe h := rfl
theorem pface1 (g h : Bool) : PX.face 1 (pt2 g h) = pe (xor h g) := rfl
theorem pface2 (g h : Bool) : PX.face 2 (pt2 g h) = pe g := rfl

theorem pe_inj {g g' : Bool} : pe g = pe g' ↔ g = g' := by
  constructor
  · intro h
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    injection h2 with _ _ _ hf _
    exact congrArg Subtype.val hf
  · rintro rfl; rfl

theorem pe_surj : ∀ σ : PX.Simplex 1, ∃ g, σ = pe g
  | ⟨PUnit.unit, NerveChain.cons f (NerveChain.nil _)⟩ => ⟨f.1, rfl⟩

theorem pt2_surj : ∀ σ : PX.Simplex 2, ∃ g h, σ = pt2 g h
  | ⟨PUnit.unit, NerveChain.cons f (NerveChain.cons f2 (NerveChain.nil _))⟩ => ⟨f.1, f2.1, rfl⟩

theorem pv_unique : ∀ s t : PX.Simplex 0, s = t
  | ⟨PUnit.unit, NerveChain.nil _⟩, ⟨PUnit.unit, NerveChain.nil _⟩ => rfl

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

def toI (x : intAb.Carrier) : ℤ := x
def ofI (x : ℤ) : intAb.Carrier := x

def par (x : intAb.Carrier) : ZMod 2 := ((show ℤ from x) : ZMod 2)

theorem par_add (x y : intAb.Carrier) : par (x + y) = par x + par y := by
  show (((show ℤ from x) + (show ℤ from y) : ℤ) : ZMod 2) = _
  rw [Int.cast_add]; rfl

theorem par_neg (x : intAb.Carrier) : par (-x) = -par x := by
  show ((-(show ℤ from x) : ℤ) : ZMod 2) = _
  rw [Int.cast_neg]; rfl

theorem par_sub (x y : intAb.Carrier) : par (x - y) = par x - par y := by
  rw [sub_eq_add_neg, par_add, par_neg, sub_eq_add_neg]

theorem par_zero : par 0 = 0 := by
  show (((0 : ℤ)) : ZMod 2) = 0
  rw [Int.cast_zero]

theorem pd_single (g h c : Bool) (k : intAb.Carrier) :
    dcf (((deltaChainComplex PX intAb).d 1).toFun (dfmk [(pt2 g h, k)])) (pe c) =
      (if h = c then k else 0) - (if xor h g = c then k else 0) + (if g = c then k else 0) := by
  refine (dcf_d1 PX _ _).trans ?_
  simp only [List.map_cons, List.map_nil, lc_cons, lc_nil, pface0, pface1, pface2, pe_inj,
    add_zero]

theorem dfmk_cons {X : DeltaSet} {n : Nat} {A : AbGroup} (p : X.Simplex n × A.Carrier)
    (l : List (X.Simplex n × A.Carrier)) : dfmk (p :: l) = dfmk [p] + dfmk l := rfl

theorem dfmk_nil {X : DeltaSet} {n : Nat} {A : AbGroup} :
    dfmk (X := X) (n := n) (A := A) [] = 0 := rfl

theorem par_bd (l : List (PX.Simplex 2 × intAb.Carrier)) :
    par (dcf (((deltaChainComplex PX intAb).d 1).toFun (dfmk l)) (pe true)) = 0 := by
  induction l with
  | nil => rw [dfmk_nil, hzero, dcf_zero, par_zero]
  | cons p l ih =>
    rw [dfmk_cons, hadd, dcf_add, par_add, ih, add_zero]
    obtain ⟨σ, k⟩ := p
    obtain ⟨g, h, rfl⟩ := pt2_surj σ
    rw [pd_single]
    cases g <;> cases h <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, reduceIte, Bool.false_eq_true, Bool.true_eq_false, sub_zero, sub_self,
      zero_add, add_zero, par_add, par_sub, par_zero]
    all_goals (generalize par k = u; revert u; decide)

theorem p_cyc (c : ((deltaChainComplex PX intAb).grp 1).Carrier) :
    isCycle (deltaChainComplex PX intAb) 1 c := by
  rw [cyc_succ]
  obtain ⟨l, rfl⟩ := dfc_ind c
  apply dcf_ext; intro s
  refine (dcf_d0 PX l s).trans ?_
  have : (l.map fun p => (PX.face 0 p.1, p.2)) = (l.map fun p => (PX.face 1 p.1, p.2)) := by
    congr 1; funext p; rw [pv_unique (PX.face 0 p.1) (PX.face 1 p.1)]
  rw [this, sub_self, dcf_zero]

theorem pz2_h1 : ∃ x : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier,
        x ≠ (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∧
        (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).add x x =
          (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∧
        ∀ y : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier,
          y = (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∨ y = x := by
  refine ⟨hmk (deltaChainComplex PX intAb) 1 ⟨dfmk [(pe true, (1 : ℤ))], p_cyc _⟩, ?_, ?_, ?_⟩
  · intro h
    rw [mk_eq_zero_iff] at h
    obtain ⟨b, hb⟩ := h
    obtain ⟨l, rfl⟩ := dfc_ind b
    have := par_bd l
    rw [hb] at this
    revert this
    decide
  · rw [hom_add_mk, mk_eq_zero_iff]
    refine ⟨dfmk [(pt2 true true, (1 : ℤ)), (pt2 false false, (1 : ℤ))], ?_⟩
    apply dcf_ext; intro s
    obtain ⟨c, rfl⟩ := pe_surj s
    rw [dfmk_cons, hadd, dcf_add]
    erw [pd_single, pd_single]
    show _ = dcf (dfmk (X := PX) (n := 1) (A := intAb) [(pe true, (1 : ℤ))] +
      dfmk (X := PX) (n := 1) (A := intAb) [(pe true, (1 : ℤ))]) (pe c)
    rw [dcf_add, dcf_dfmk]
    cases c <;> rfl
  · intro y
    obtain ⟨z, rfl⟩ := hind y
    have hz : ∀ c, dcf z.1 (pe c) = if c then dcf z.1 (pe true) else dcf z.1 (pe false) := by
      intro c; cases c <;> rfl
    generalize ha : dcf z.1 (pe false) = a at hz
    generalize hb : dcf z.1 (pe true) = b at hz
    let m : intAb.Carrier := ofI (toI b / 2)
    have hB : ∀ c, dcf (((deltaChainComplex PX intAb).d 1).toFun
        (dfmk (X := PX) (n := 2) (A := intAb) [(pt2 false false, a + m), (pt2 true true, m)]))
        (pe c) = if c then m + m else a := by
      intro c
      rw [dfmk_cons, hadd, dcf_add, pd_single, pd_single]
      cases c <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> abel
    rcases Int.emod_two_eq_zero_or_one (toI b) with h2 | h2
    · left
      erw [mk_eq_zero_iff]
      refine ⟨dfmk (X := PX) (n := 2) (A := intAb) [(pt2 false false, a + m), (pt2 true true, m)], ?_⟩
      apply dcf_ext; intro s
      obtain ⟨c, rfl⟩ := pe_surj s
      erw [hB]
      rw [hz c]
      cases c
      · rfl
      · show toI b / 2 + toI b / 2 = toI b
        omega
    · right
      erw [mk_eq_iff]
      refine ⟨dfmk (X := PX) (n := 2) (A := intAb) [(pt2 false false, a + m), (pt2 true true, m)], ?_⟩
      apply dcf_ext; intro s
      obtain ⟨c, rfl⟩ := pe_surj s
      erw [hB]
      show _ = dcf (z.1 - dfmk (X := PX) (n := 1) (A := intAb) [(pe true, (1 : ℤ))]) (pe c)
      rw [sub_eq_add_neg, dcf_add, dcf_neg, dcf_dfmk, hz c, lc_cons, lc_nil]
      cases c
      · show toI a = toI a + -(0 : ℤ)
        simp
      · show toI b / 2 + toI b / 2 = toI b + -((1 : ℤ) + 0)
        omega

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

abbrev CG : DeltaGroupoid := actionDeltaGroupoid z2Group circleZ2Action
abbrev IX : DeltaSet :=
  classifyingDeltaSet (restrictDeltaGroupoid CG (interSubgroupoid circleCoverU circleCoverV))
abbrev UX : DeltaSet := classifyingDeltaSet (restrictDeltaGroupoid CG circleCoverU)
abbrev VX : DeltaSet := classifyingDeltaSet (restrictDeltaGroupoid CG circleCoverV)

theorem circ_cover : IsOrbifoldCover CG circleCoverU circleCoverV := by
  intro n x
  rcases n with _ | _ | n
  · left; rfl
  · cases x
    · left; rfl
    · right; rfl
  · exact (x : PEmpty).elim

def iv (b : Bool) : IX.Simplex 0 := ⟨⟨b, rfl⟩, NerveChain.nil _⟩
def uv (b : Bool) : UX.Simplex 0 := ⟨⟨b, rfl⟩, NerveChain.nil _⟩
def vv (b : Bool) : VX.Simplex 0 := ⟨⟨b, rfl⟩, NerveChain.nil _⟩
def ue (g : Bool) : UX.Simplex 1 :=
  ⟨⟨false, rfl⟩, NerveChain.cons (y := ⟨false, rfl⟩) ⟨g, rfl⟩ (NerveChain.nil _)⟩
def ve (g : Bool) : VX.Simplex 1 :=
  ⟨⟨true, rfl⟩, NerveChain.cons (y := ⟨true, rfl⟩) ⟨g, rfl⟩ (NerveChain.nil _)⟩

theorem uv_surj : ∀ s : UX.Simplex 0, ∃ b, s = uv b
  | ⟨⟨b, _⟩, NerveChain.nil _⟩ => ⟨b, rfl⟩

theorem vv_surj : ∀ s : VX.Simplex 0, ∃ b, s = vv b
  | ⟨⟨b, _⟩, NerveChain.nil _⟩ => ⟨b, rfl⟩

theorem ix1_empty : ∀ s : IX.Simplex 1, False
  | ⟨⟨b, hb⟩, _⟩ => by
    have : (circleCoverU.mem 1 b && circleCoverV.mem 1 b) = true := hb
    cases b <;> exact absurd this (by decide)

theorem ufaces (g : Bool) : UX.face 0 (ue g) = uv true ∧ UX.face 1 (ue g) = uv false :=
  ⟨rfl, rfl⟩

theorem vfaces (g : Bool) : VX.face 0 (ve g) = vv true ∧ VX.face 1 (ve g) = vv false :=
  ⟨rfl, rfl⟩

theorem iL_iv (b : Bool) : (inclInterLeft circleCoverU circleCoverV).map 0 (iv b) = uv b := rfl
theorem jR_iv (b : Bool) : (inclInterRight circleCoverU circleCoverV).map 0 (iv b) = vv b := rfl

theorem part4 : IsOrbifoldCover (actionDeltaGroupoid z2Group circleZ2Action) circleCoverU circleCoverV ∧
     ∀ conn : ∀ n : Nat,
       AbHom (orbifoldHomology (actionDeltaGroupoid z2Group circleZ2Action) intAb (n + 1))
             (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid z2Group circleZ2Action)
               (interSubgroupoid circleCoverU circleCoverV)) intAb n),
       IsMayerVietorisLES (actionDeltaGroupoid z2Group circleZ2Action) circleCoverU circleCoverV intAb conn →
       ∃ z : (orbifoldHomology (actionDeltaGroupoid z2Group circleZ2Action) intAb 1).Carrier,
         (conn 0).toFun z ≠
           (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid z2Group circleZ2Action)
             (interSubgroupoid circleCoverU circleCoverV)) intAb 0).zero := by
  refine ⟨circ_cover, ?_⟩
  intro conn hL
  let ch : ((deltaChainComplex IX intAb).grp 0).Carrier :=
    dfmk [(iv false, (1 : ℤ)), (iv true, (-1 : ℤ))]
  let c : (homologyAb (deltaChainComplex IX intAb) 0).Carrier :=
    hmk (deltaChainComplex IX intAb) 0 ⟨ch, cyc0 _ _⟩
  have hα : (mvHomologyAlpha circleCoverU circleCoverV intAb 0).toFun c =
      (prodAb (orbifoldHomology (restrictDeltaGroupoid CG circleCoverU) intAb 0)
        (orbifoldHomology (restrictDeltaGroupoid CG circleCoverV) intAb 0)).zero := by
    show pmk _ _ ((inducedHomologyHom (deltaChainMap (inclInterLeft circleCoverU circleCoverV) intAb) 0).toFun c)
      ((homologyAb _ 0).neg ((inducedHomologyHom (deltaChainMap (inclInterRight circleCoverU circleCoverV) intAb) 0).toFun c)) = _
    rw [ind_mk, ind_mk, hom_neg_mk, pzero, pmk_eq_iff, mk_eq_zero_iff, mk_eq_zero_iff]
    constructor
    · refine ⟨dfmk [(ue false, (-1 : ℤ))], ?_⟩
      apply dcf_ext; intro s
      obtain ⟨b, rfl⟩ := uv_surj s
      refine (dcf_d0 UX _ _).trans ?_
      cases b <;> rfl
    · refine ⟨dfmk [(ve false, (1 : ℤ))], ?_⟩
      apply dcf_ext; intro s
      obtain ⟨b, rfl⟩ := vv_surj s
      refine (dcf_d0 VX _ _).trans ?_
      cases b <;> rfl
  obtain ⟨w, hw⟩ := ((hL.2.2.1 0 c).1 hα)
  refine ⟨w, ?_⟩
  rw [hw]
  intro h0
  rw [mk_eq_zero_iff] at h0
  obtain ⟨b, hb⟩ := h0
  obtain ⟨l, rfl⟩ := dfc_ind b
  cases l with
  | nil =>
    have := congrArg (fun t => dcf t (iv false)) hb
    revert this
    rw [dfmk_nil, hzero]
    intro h
    have h' : (0 : ℤ) = 1 + 0 := h
    omega
  | cons p _ => exact (ix1_empty p.1).elim

end OMA.X245w3C

namespace OMA.X245w3C
open OMA.S_mo_239173

theorem solve : type_of% @OMA.S_mo_239173.main :=
  ⟨part1, part2, ⟨pt_h1, pz2_h1⟩, part4⟩

end OMA.X245w3C

theorem OMA.solution : type_of% @OMA.S_mo_239173.main := OMA.X245w3C.solve

