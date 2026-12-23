import OMAStatements.S_mo_145515
import Mathlib

-- Problem: mo-145515
-- Upstream: https://mathoverflow.net/questions/145515
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P145515
open OMA.S_mo_145515

instance instCR (R : CommRing0) : CommRing R.Carrier where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_zero := fun a => (R.add_comm a R.zero).trans (R.zero_add a)
  neg_add_cancel := R.neg_add_cancel
  mul_assoc := R.mul_assoc
  mul_comm := R.mul_comm
  one_mul := R.one_mul
  mul_one := fun a => (R.mul_comm a R.one).trans (R.one_mul a)
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    have h : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
      rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
    exact h
  zero_mul := fun a => by
    have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
      rw [← R.left_distrib, R.zero_add]
    have h2 := congrArg (fun z => R.add (R.neg (R.mul a R.zero)) z) h
    beta_reduce at h2
    rw [← R.add_assoc, R.neg_add_cancel, R.zero_add] at h2
    exact (R.mul_comm R.zero a).trans h2
  mul_zero := fun a => by
    have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
      rw [← R.left_distrib, R.zero_add]
    have h2 := congrArg (fun z => R.add (R.neg (R.mul a R.zero)) z) h
    beta_reduce at h2
    rw [← R.add_assoc, R.neg_add_cancel, R.zero_add] at h2
    exact h2
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)

instance instAG {R : CommRing0} (M : RMod R) : AddCommGroup M.Carrier where
  zero := M.zero
  add := M.add
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero := fun a => (M.add_comm a M.zero).trans (M.zero_add a)
  neg_add_cancel := M.neg_add_cancel
  nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
  zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩)

theorem eadd {R : CommRing0} (a b : R.Carrier) : R.add a b = a + b := rfl
theorem emul {R : CommRing0} (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem eneg {R : CommRing0} (a : R.Carrier) : R.neg a = -a := rfl
theorem ezero {R : CommRing0} : R.zero = 0 := rfl
theorem eone {R : CommRing0} : R.one = 1 := rfl
theorem madd {R : CommRing0} {M : RMod R} (a b : M.Carrier) : M.add a b = a + b := rfl
theorem mneg {R : CommRing0} {M : RMod R} (a : M.Carrier) : M.neg a = -a := rfl
theorem mzero {R : CommRing0} {M : RMod R} : M.zero = 0 := rfl

theorem lneg {R : CommRing0} {M N : RMod R} (f : RLin R M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h : N.add (f.toFun (M.neg x)) (f.toFun x) = N.zero := by
    rw [← f.map_add, M.neg_add_cancel, f.map_zero]
  exact eq_neg_of_add_eq_zero_left h

def isoOf {R : CommRing0} {M N : RMod R} (f : RLin R M N) (g : N.Carrier → M.Carrier)
    (l : ∀ x, g (f.toFun x) = x) (r : ∀ y, f.toFun (g y) = y) : RLinIso R M N where
  toLin := f
  invLin :=
    { toFun := g
      map_zero := by rw [← f.map_zero, l]
      map_add := fun v w => by
        rw [← l (M.add (g v) (g w)), f.map_add, r, r]
      map_smul := fun a v => by
        rw [← l (M.smul a (g v)), f.map_smul, r] }
  left_inv := l
  right_inv := r

def isoTrans {R : CommRing0} {M N K : RMod R} (e : RLinIso R M N) (f : RLinIso R N K) :
    RLinIso R M K :=
  isoOf
    { toFun := fun x => f.toLin.toFun (e.toLin.toFun x)
      map_zero := by rw [e.toLin.map_zero, f.toLin.map_zero]
      map_add := fun v w => by rw [e.toLin.map_add, f.toLin.map_add]
      map_smul := fun a v => by rw [e.toLin.map_smul, f.toLin.map_smul] }
    (fun y => e.invLin.toFun (f.invLin.toFun y))
    (fun x => by simp only [f.left_inv, e.left_inv])
    (fun x => by simp only [f.right_inv, e.right_inv])

theorem dd {R : CommRing0} {I : Type 0} (D : CoverGroupData R I) (P : PrincipalBundle D)
    (β : (AdC0 D).Carrier) :
    (adDelta1 D P).toFun ((adDelta0 D P).toFun β) = (AdC2 D).zero := by
  funext i j k
  simp only [adDelta1, adDelta0, AdC2, RLin.map_add, lneg, GrpWithAdHom.ad_compat,
    D.compat_0_lie, D.compat_1_lie, D.compat_2_lie, ← GrpWithAd.ad_mul, P.cocycle]
  simp only [madd, mneg, mzero]
  abel

theorem gauge {R : CommRing0} {A B G : GrpWithAd R} (f : GrpWithAdHom R A G)
    (f' : GrpWithAdHom R B G) (g : G.grp.Carrier) (x y : G.lie.mod.Carrier)
    (b : A.lie.mod.Carrier) (b' : B.lie.mod.Carrier) :
    (DualNumGrp G).mul ((dualNumHom f).toFun (A.grp.one, b)) (g, x) =
      (DualNumGrp G).mul (g, y) ((dualNumHom f').toFun (B.grp.one, b')) ↔
    G.lie.mod.add (f.lieHom.toLin.toFun b) x =
      G.lie.mod.add y ((G.ad g).toLin.toFun (f'.lieHom.toLin.toFun b')) := by
  simp only [DualNumGrp, dualNumHom, f.grpHom.map_one, f'.grpHom.map_one, G.ad_one,
    G.grp.one_mul, G.grp.mul_one, Prod.mk.injEq, true_and]

section gen
variable {R : CommRing0} {I : Type 0} {D : CoverGroupData R I} {P : PrincipalBundle D}

theorem lift_eq (d : FirstOrderDef D P) (i j : I) :
    d.lift i j = (P.trans i j, (d.lift i j).2) := Prod.ext (d.reduces i j) rfl

theorem fod_ext {d₁ d₂ : FirstOrderDef D P} (h : ∀ i j, (d₁.lift i j).2 = (d₂.lift i j).2) :
    d₁ = d₂ := by
  cases d₁ with | mk l₁ r₁ c₁ =>
  cases d₂ with | mk l₂ r₂ c₂ =>
  have hl : l₁ = l₂ := funext fun i => funext fun j =>
    Prod.ext ((r₁ i j).trans (r₂ i j).symm) (h i j)
  subst hl; rfl

theorem defEquiv_iff (d₁ d₂ : FirstOrderDef D P) :
    DefEquiv D P d₁ d₂ ↔ ∃ β : ∀ i, (D.G1 i).lie.mod.Carrier, ∀ i j,
      (D.G2 i j).lie.mod.add ((D.res12L i j).lieHom.toLin.toFun (β i)) (d₁.lift i j).2 =
      (D.G2 i j).lie.mod.add (d₂.lift i j).2 (((D.G2 i j).ad (P.trans i j)).toLin.toFun
        ((D.res12R i j).lieHom.toLin.toFun (β j))) := by
  unfold DefEquiv
  refine exists_congr fun β => forall_congr' fun i => forall_congr' fun j => ?_
  rw [lift_eq d₁ i j, lift_eq d₂ i j]
  exact gauge _ _ _ _ _ _ _

theorem coc (d : FirstOrderDef D P) :
    (adDelta1 D P).toFun (fun i j => (d.lift i j).2) = (AdC2 D).zero := by
  funext i j k
  have h := congrArg Prod.snd (d.cocycle i j k)
  rw [lift_eq d i j, lift_eq d j k, lift_eq d i k] at h
  exact (add_neg_eq_zero (G := (D.G3 i j k).lie.mod.Carrier)).mpr h

def ofZ (a : (AdZ1 D P).Carrier) : FirstOrderDef D P where
  lift := fun i j => (P.trans i j, a.1 i j)
  reduces := fun _ _ => rfl
  cocycle := fun i j k => Prod.ext (P.cocycle i j k) (by
    have h := congrFun (congrFun (congrFun a.2 i) j) k
    exact (add_neg_eq_zero (G := (D.G3 i j k).lie.mod.Carrier)).mp h)

def toZ (d : FirstOrderDef D P) : (AdZ1 D P).Carrier := ⟨fun i j => (d.lift i j).2, coc d⟩

theorem swap {M : RMod R} (l a b r : M.Carrier) :
    M.add b (M.neg a) = M.add l (M.neg r) ↔ M.add l a = M.add b r := by
  simp only [madd, mneg]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]
  exact eq_comm

theorem cob_iff (d₁ d₂ : FirstOrderDef D P) :
    CoboundEquiv D P (toZ d₁) (toZ d₂) ↔ DefEquiv D P d₁ d₂ := by
  rw [defEquiv_iff]
  refine exists_congr fun β => ?_
  constructor
  · intro h i j
    exact (swap _ _ _ _).mp (congrFun (congrFun h i) j)
  · intro h
    funext i j
    exact (swap _ _ _ _).mpr (h i j)

def tanIso : RLinIso R (TangentSpace D P) (AdH1 D P) :=
  isoOf
    { toFun := Quot.lift (fun d => Quot.mk _ (toZ d))
        (fun a b h => Quot.sound ((cob_iff a b).mpr h))
      map_zero := rfl
      map_add := fun v w => by
        induction v using Quot.ind with | _ a =>
        induction w using Quot.ind with | _ b =>
        rfl
      map_smul := fun c v => by
        induction v using Quot.ind with | _ a =>
        rfl }
    (Quot.lift (fun a => Quot.mk _ (ofZ a))
      (fun a b h => Quot.sound ((cob_iff (ofZ a) (ofZ b)).mp h)))
    (fun x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk _) (fod_ext fun i j => rfl))
    (fun x => by
      induction x using Quot.ind with | _ a => rfl)

theorem inf_iff (β : ∀ i, (D.G1 i).lie.mod.Carrier) :
    (∀ i j,
      (DualNumGrp (D.G2 i j)).mul
        ((dualNumHom (D.res12L i j)).toFun ((D.G1 i).grp.one, β i))
        (P.trans i j, (D.G2 i j).lie.mod.zero) =
      (DualNumGrp (D.G2 i j)).mul
        (P.trans i j, (D.G2 i j).lie.mod.zero)
        ((dualNumHom (D.res12R i j)).toFun ((D.G1 j).grp.one, β j))) ↔
    (adDelta0 D P).toFun β = (AdC1 D).zero := by
  simp only [gauge]
  constructor
  · intro h
    funext i j
    have h1 := h i j
    simp only [madd, mzero, add_zero, zero_add] at h1
    exact (add_neg_eq_zero (G := (D.G2 i j).lie.mod.Carrier)).mpr h1
  · intro h i j
    have h1 := congrFun (congrFun h i) j
    simp only [adDelta0, AdC1, madd, mneg, mzero, add_zero, zero_add] at h1 ⊢
    exact add_neg_eq_zero.mp h1

def infIso : RLinIso R (InfAutMod D P) (AdH0 D P) :=
  isoOf
    { toFun := fun b => ⟨b.1, (inf_iff b.1).mp b.2⟩
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
    (fun b => ⟨b.1, (inf_iff b.1).mpr b.2⟩)
    (fun _ => rfl) (fun _ => rfl)

theorem full_iff (hc : IsCentralAut D P) (d₁ d₂ : FirstOrderDef D P) :
    FullDefEquiv D P d₁ d₂ ↔ DefEquiv D P d₁ d₂ := by
  constructor
  · rintro ⟨h, β, H⟩
    rw [defEquiv_iff]
    refine ⟨β, fun i j => ?_⟩
    have h1 := congrArg Prod.snd (H i j)
    rw [lift_eq d₁ i j, lift_eq d₂ i j] at h1
    simp only [DualNumGrp, dualNumHom] at h1
    rw [hc h i j] at h1
    exact h1
  · rintro ⟨β, H⟩
    refine ⟨⟨fun i => (D.G1 i).grp.one, fun i j => ?_⟩, β, H⟩
    rw [GrpHom.map_one, GrpHom.map_one, Grp0.one_mul, Grp0.mul_one]

end gen

theorem mext {R : CommRing0} {X Y : Mat2 R} (h1 : X.a = Y.a) (h2 : X.b = Y.b) (h3 : X.c = Y.c)
    (h4 : X.d = Y.d) : X = Y := by
  cases X; cases Y; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

section sl
variable {R : CommRing0}

def m1 : Mat2 R := ⟨R.one, R.zero, R.zero, R.one⟩
def m0 : Mat2 R := ⟨R.zero, R.zero, R.zero, R.zero⟩
def ms (c : R.Carrier) (X : Mat2 R) : Mat2 R :=
  ⟨R.mul c X.a, R.mul c X.b, R.mul c X.c, R.mul c X.d⟩

theorem ms_one (X : Mat2 R) : ms R.one X = X := by
  apply mext <;> exact R.one_mul _
theorem mm_assoc (X Y Z : Mat2 R) : mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
  apply mext <;> simp only [mat2Mul, eadd, emul] <;> ring
theorem m1_mul (X : Mat2 R) : mat2Mul m1 X = X := by
  apply mext <;> simp only [mat2Mul, m1, eadd, emul, eone, ezero] <;> ring
theorem mul_m1 (X : Mat2 R) : mat2Mul X m1 = X := by
  apply mext <;> simp only [mat2Mul, m1, eadd, emul, eone, ezero] <;> ring
theorem adj_mul (X : Mat2 R) : mat2Mul (mat2Adj X) X = ms (mat2Det X) m1 := by
  apply mext <;> simp only [mat2Mul, mat2Adj, mat2Det, ms, m1, eadd, emul, eneg, eone, ezero] <;>
    ring
theorem mul_adj (X : Mat2 R) : mat2Mul X (mat2Adj X) = ms (mat2Det X) m1 := by
  apply mext <;> simp only [mat2Mul, mat2Adj, mat2Det, ms, m1, eadd, emul, eneg, eone, ezero] <;>
    ring
theorem adj_mul1 {X : Mat2 R} (h : mat2Det X = R.one) : mat2Mul (mat2Adj X) X = m1 := by
  rw [adj_mul, h, ms_one]
theorem mul_adj1 {X : Mat2 R} (h : mat2Det X = R.one) : mat2Mul X (mat2Adj X) = m1 := by
  rw [mul_adj, h, ms_one]
theorem det_mul (X Y : Mat2 R) : mat2Det (mat2Mul X Y) = R.mul (mat2Det X) (mat2Det Y) := by
  simp only [mat2Mul, mat2Det, eadd, emul, eneg]; ring
theorem det_adj (X : Mat2 R) : mat2Det (mat2Adj X) = mat2Det X := by
  simp only [mat2Adj, mat2Det, eadd, emul, eneg]; ring
theorem det_m1 : mat2Det (m1 : Mat2 R) = R.one := by
  simp only [m1, mat2Det, eadd, emul, eneg, eone, ezero]; ring
theorem adj_mm (X Y : Mat2 R) : mat2Adj (mat2Mul X Y) = mat2Mul (mat2Adj Y) (mat2Adj X) := by
  apply mext <;> simp only [mat2Mul, mat2Adj, eadd, emul, eneg] <;> ring
theorem mm_add (X Y Z : Mat2 R) :
    mat2Mul X (mat2Add Y Z) = mat2Add (mat2Mul X Y) (mat2Mul X Z) := by
  apply mext <;> simp only [mat2Mul, mat2Add, eadd, emul] <;> ring
theorem add_mm (X Y Z : Mat2 R) :
    mat2Mul (mat2Add X Y) Z = mat2Add (mat2Mul X Z) (mat2Mul Y Z) := by
  apply mext <;> simp only [mat2Mul, mat2Add, eadd, emul] <;> ring
theorem mm_neg (X Y : Mat2 R) : mat2Mul X (mat2Neg Y) = mat2Neg (mat2Mul X Y) := by
  apply mext <;> simp only [mat2Mul, mat2Neg, eadd, emul, eneg] <;> ring
theorem neg_mm (X Y : Mat2 R) : mat2Mul (mat2Neg X) Y = mat2Neg (mat2Mul X Y) := by
  apply mext <;> simp only [mat2Mul, mat2Neg, eadd, emul, eneg] <;> ring
theorem tr_conj (A X : Mat2 R) :
    mat2Tr (mat2Mul (mat2Mul A X) (mat2Adj A)) = R.mul (mat2Det A) (mat2Tr X) := by
  simp only [mat2Mul, mat2Adj, mat2Tr, mat2Det, eadd, emul, eneg]; ring

def dd1 (A B : Mat2 R) : R.Carrier :=
  R.add (R.add (R.mul A.a B.d) (R.mul B.a A.d)) (R.neg (R.add (R.mul A.b B.c) (R.mul B.b A.c)))

theorem dd1_mul (A B C E : Mat2 R) :
    dd1 (mat2Mul A C) (mat2Add (mat2Mul A E) (mat2Mul B C)) =
      R.add (R.mul (dd1 A B) (mat2Det C)) (R.mul (mat2Det A) (dd1 C E)) := by
  simp only [dd1, mat2Mul, mat2Add, mat2Det, eadd, emul, eneg]; ring
theorem dd1_adj (A B : Mat2 R) : dd1 (mat2Adj A) (mat2Adj B) = dd1 A B := by
  simp only [dd1, mat2Adj, eadd, emul, eneg]; ring
theorem tr_dd1 (A B : Mat2 R) : mat2Tr (mat2Mul B (mat2Adj A)) = dd1 A B := by
  simp only [dd1, mat2Mul, mat2Tr, mat2Adj, eadd, emul, eneg]; ring
theorem dd1_tr (A X : Mat2 R) : dd1 A (mat2Mul X A) = R.mul (mat2Det A) (mat2Tr X) := by
  simp only [dd1, mat2Mul, mat2Tr, mat2Det, eadd, emul, eneg]; ring
theorem rmz (a : R.Carrier) : R.mul a R.zero = R.zero := mul_zero (M₀ := R.Carrier) a
theorem rzm (a : R.Carrier) : R.mul R.zero a = R.zero := zero_mul (M₀ := R.Carrier) a

variable (R)

def slGrp : Grp0 where
  Carrier := { A : Mat2 R // mat2Det A = R.one }
  one := ⟨m1, det_m1⟩
  mul := fun A B => ⟨mat2Mul A.1 B.1, by rw [det_mul, A.2, B.2, R.one_mul]⟩
  inv := fun A => ⟨mat2Adj A.1, by rw [det_adj, A.2]⟩
  mul_assoc := fun _ _ _ => Subtype.ext (mm_assoc _ _ _)
  one_mul := fun _ => Subtype.ext (m1_mul _)
  mul_one := fun _ => Subtype.ext (mul_m1 _)
  inv_mul_cancel := fun A => Subtype.ext (adj_mul1 A.2)
  mul_inv_cancel := fun A => Subtype.ext (mul_adj1 A.2)

def slMod : RMod R where
  Carrier := { X : Mat2 R // mat2Tr X = R.zero }
  zero := ⟨m0, R.zero_add _⟩
  add := fun X Y => ⟨mat2Add X.1 Y.1, by
    have h1 := X.2
    have h2 := Y.2
    simp only [mat2Tr, mat2Add, eadd, ezero] at h1 h2 ⊢
    linear_combination h1 + h2⟩
  neg := fun X => ⟨mat2Neg X.1, by
    have h1 := X.2
    simp only [mat2Tr, mat2Neg, eadd, eneg, ezero] at h1 ⊢
    linear_combination -h1⟩
  smul := fun c X => ⟨ms c X.1, by
    have h1 := X.2
    simp only [mat2Tr, ms, eadd, emul, ezero] at h1 ⊢
    linear_combination c * h1⟩
  add_assoc := fun _ _ _ => Subtype.ext (by
    apply mext <;> simp only [mat2Add, eadd] <;> ring)
  add_comm := fun _ _ => Subtype.ext (by
    apply mext <;> simp only [mat2Add, eadd] <;> ring)
  zero_add := fun _ => Subtype.ext (by
    apply mext <;> simp only [mat2Add, m0, eadd, ezero] <;> ring)
  neg_add_cancel := fun _ => Subtype.ext (by
    apply mext <;> simp only [mat2Add, mat2Neg, m0, eadd, eneg, ezero] <;> ring)
  one_smul := fun _ => Subtype.ext (ms_one _)
  mul_smul := fun _ _ _ => Subtype.ext (by
    apply mext <;> simp only [ms, emul] <;> ring)
  smul_add := fun _ _ _ => Subtype.ext (by
    apply mext <;> simp only [ms, mat2Add, eadd, emul] <;> ring)
  add_smul := fun _ _ _ => Subtype.ext (by
    apply mext <;> simp only [ms, mat2Add, eadd, emul] <;> ring)

def br (X Y : Mat2 R) : Mat2 R := mat2Add (mat2Mul X Y) (mat2Neg (mat2Mul Y X))

def slLie : LieAlg R where
  mod := slMod R
  bracket := fun X Y => ⟨br R X.1 Y.1, by
    simp only [br, mat2Tr, mat2Add, mat2Mul, mat2Neg, eadd, emul, eneg, ezero]; ring⟩
  bracket_add_left := fun _ _ _ => Subtype.ext (by
    apply mext <;> simp only [slMod, br, mat2Add, mat2Mul, mat2Neg, eadd, emul, eneg] <;> ring)
  bracket_add_right := fun _ _ _ => Subtype.ext (by
    apply mext <;> simp only [slMod, br, mat2Add, mat2Mul, mat2Neg, eadd, emul, eneg] <;> ring)
  bracket_smul_left := fun _ _ _ => Subtype.ext (by
    apply mext <;> simp only [slMod, ms, br, mat2Add, mat2Mul, mat2Neg, eadd, emul, eneg] <;> ring)
  bracket_smul_right := fun _ _ _ => Subtype.ext (by
    apply mext <;> simp only [slMod, ms, br, mat2Add, mat2Mul, mat2Neg, eadd, emul, eneg] <;> ring)
  bracket_self := fun _ => Subtype.ext (by
    apply mext <;>
      simp only [slMod, m0, br, mat2Add, mat2Mul, mat2Neg, eadd, emul, eneg, ezero] <;> ring)
  jacobi := fun _ _ _ => Subtype.ext (by
    apply mext <;>
      simp only [slMod, m0, br, mat2Add, mat2Mul, mat2Neg, eadd, emul, eneg, ezero] <;> ring)

variable {R} in
theorem conj_mul {A : Mat2 R} (h : mat2Det A = R.one) (X Y : Mat2 R) :
    mat2Mul (mat2Mul (mat2Mul A X) (mat2Adj A)) (mat2Mul (mat2Mul A Y) (mat2Adj A)) =
      mat2Mul (mat2Mul A (mat2Mul X Y)) (mat2Adj A) := by
  simp only [mm_assoc]
  rw [← mm_assoc (mat2Adj A) A, adj_mul1 h, m1_mul]

def slAd (A : (slGrp R).Carrier) : LieHom R (slLie R) (slLie R) where
  toLin :=
    { toFun := fun X => ⟨mat2Mul (mat2Mul A.1 X.1) (mat2Adj A.1), by rw [tr_conj, X.2, rmz]⟩
      map_zero := Subtype.ext (by
        apply mext <;>
          simp only [slLie, slMod, m0, mat2Mul, mat2Adj, eadd, emul, eneg, ezero] <;> ring)
      map_add := fun _ _ => Subtype.ext (by
        simp only [slLie, slMod, mm_add, add_mm])
      map_smul := fun _ _ => Subtype.ext (by
        apply mext <;> simp only [slLie, slMod, ms, mat2Mul, mat2Adj, eadd, emul, eneg] <;> ring) }
  map_bracket := fun X Y => Subtype.ext (by
    simp only [slLie, br, conj_mul A.2, mm_add, add_mm, mm_neg, neg_mm])

def slG : GrpWithAd R where
  grp := slGrp R
  lie := slLie R
  ad := slAd R
  ad_one := fun _ => Subtype.ext (by
    apply mext <;>
      simp only [slAd, slGrp, m1, mat2Mul, mat2Adj, eadd, emul, eneg, ezero, eone] <;> ring)
  ad_mul := fun _ _ _ => Subtype.ext (by
    simp only [slAd, slGrp, adj_mm, mm_assoc])

theorem slModel : IsSL2AdModel R (slG R) :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

def slFree : RLinIso R (slG R).lie.mod (freeMod3 R) :=
  isoOf
    { toFun := fun X => (X.1.a, X.1.b, X.1.c)
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
    (fun x => ⟨⟨x.1, x.2.1, x.2.2, R.neg x.1⟩, add_neg_cancel (G := R.Carrier) x.1⟩)
    (fun X => Subtype.ext (mext rfl rfl rfl (by
      have h := X.2
      simp only [mat2Tr, eadd, ezero, eneg] at h ⊢
      linear_combination -h)))
    (fun _ => rfl)

def dualG : Grp0 where
  Carrier := { p : Mat2 R × Mat2 R // isSL2Dual p.1 p.2 }
  one := ⟨(m1, m0), det_m1, by
    simp only [m1, m0, eadd, emul, eneg, ezero, eone]; ring⟩
  mul := fun p q => ⟨(mat2Mul p.1.1 q.1.1, mat2Add (mat2Mul p.1.1 q.1.2) (mat2Mul p.1.2 q.1.1)),
    by rw [det_mul, p.2.1, q.2.1, R.one_mul], by
      have h1 : dd1 p.1.1 p.1.2 = R.zero := p.2.2
      have h2 : dd1 q.1.1 q.1.2 = R.zero := q.2.2
      refine (dd1_mul p.1.1 p.1.2 q.1.1 q.1.2).trans ?_
      rw [h1, h2, rmz, rzm, R.zero_add]⟩
  inv := fun p => ⟨(mat2Adj p.1.1, mat2Adj p.1.2), by rw [det_adj, p.2.1],
    (dd1_adj p.1.1 p.1.2).trans p.2.2⟩
  mul_assoc := fun _ _ _ => Subtype.ext (Prod.ext (mm_assoc _ _ _) (by
    apply mext <;> simp only [mat2Mul, mat2Add, eadd, emul] <;> ring))
  one_mul := fun _ => Subtype.ext (Prod.ext (m1_mul _) (by
    apply mext <;> simp only [m1, m0, mat2Mul, mat2Add, eadd, emul, ezero, eone] <;> ring))
  mul_one := fun _ => Subtype.ext (Prod.ext (mul_m1 _) (by
    apply mext <;> simp only [m1, m0, mat2Mul, mat2Add, eadd, emul, ezero, eone] <;> ring))
  inv_mul_cancel := fun p => Subtype.ext (Prod.ext (adj_mul1 p.2.1) (by
    have h := p.2.2
    apply mext <;> simp only [m0, mat2Adj, mat2Mul, mat2Add, eadd, emul, eneg, ezero] at h ⊢ <;>
      first | linear_combination h | linear_combination (0 : R.Carrier) * h))
  mul_inv_cancel := fun p => Subtype.ext (Prod.ext (mul_adj1 p.2.1) (by
    have h := p.2.2
    apply mext <;> simp only [m0, mat2Adj, mat2Mul, mat2Add, eadd, emul, eneg, ezero] at h ⊢ <;>
      first | linear_combination h | linear_combination (0 : R.Carrier) * h))

theorem dualModel : IsSL2DualMatGrp R (dualG R) := ⟨rfl, fun _ _ _ => rfl⟩

def fwd (p : (dualG R).Carrier) : (DualNumGrp (slG R)).Carrier :=
  (⟨p.1.1, p.2.1⟩, ⟨mat2Mul p.1.2 (mat2Adj p.1.1), (tr_dd1 p.1.1 p.1.2).trans p.2.2⟩)

def bwd (q : (DualNumGrp (slG R)).Carrier) : (dualG R).Carrier :=
  ⟨(q.1.1, mat2Mul q.2.1 q.1.1), q.1.2, by
    refine (dd1_tr q.1.1 q.2.1).trans ?_
    rw [q.2.2, rmz]⟩

theorem fwd_mul (p q : (dualG R).Carrier) :
    fwd R ((dualG R).mul p q) = (DualNumGrp (slG R)).mul (fwd R p) (fwd R q) := by
  refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
  change mat2Mul (mat2Add (mat2Mul p.1.1 q.1.2) (mat2Mul p.1.2 q.1.1))
      (mat2Adj (mat2Mul p.1.1 q.1.1)) =
    mat2Add (mat2Mul p.1.2 (mat2Adj p.1.1))
      (mat2Mul (mat2Mul p.1.1 (mat2Mul q.1.2 (mat2Adj q.1.1))) (mat2Adj p.1.1))
  rw [adj_mm, add_mm]
  simp only [mm_assoc]
  rw [← mm_assoc q.1.1 (mat2Adj q.1.1), mul_adj1 q.2.1, m1_mul]
  apply mext <;> exact R.add_comm _ _

theorem bwd_fwd (p : (dualG R).Carrier) : bwd R (fwd R p) = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change mat2Mul (mat2Mul p.1.2 (mat2Adj p.1.1)) p.1.1 = p.1.2
  rw [mm_assoc, adj_mul1 p.2.1, mul_m1]

theorem fwd_bwd (q : (DualNumGrp (slG R)).Carrier) : fwd R (bwd R q) = q := by
  refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
  change mat2Mul (mat2Mul q.2.1 q.1.1) (mat2Adj q.1.1) = q.2.1
  rw [mm_assoc, mul_adj1 q.1.2, mul_m1]

theorem fwd_one : fwd R (dualG R).one = (DualNumGrp (slG R)).one := by
  refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
  change mat2Mul m0 (mat2Adj m1) = m0
  apply mext <;> simp only [m0, m1, mat2Adj, mat2Mul, eadd, emul, eneg, ezero, eone] <;> ring

def dualIso : GrpIso (dualG R) (DualNumGrp (slG R)) where
  toHom := ⟨fwd R, fwd_one R, fwd_mul R⟩
  invHom := ⟨bwd R, by rw [← fwd_one, bwd_fwd], fun a b => by
    rw [← bwd_fwd R ((dualG R).mul (bwd R a) (bwd R b)), fwd_mul, fwd_bwd, fwd_bwd]⟩
  left_inv := bwd_fwd R
  right_inv := fwd_bwd R

def tMod : RMod R where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

def tG : GrpWithAd R where
  grp := ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩
  lie := ⟨tMod R, fun _ _ => (), fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  ad := fun _ => ⟨⟨fun _ => (), rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ad_one := fun _ => rfl
  ad_mul := fun _ _ _ => rfl

variable {R}

theorem smz (M : RMod R) (a : R.Carrier) : M.smul a M.zero = M.zero := by
  have h : M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero := by
    rw [← M.smul_add, M.zero_add]
  exact (add_eq_left (M := M.Carrier)).mp h

def zH (A B : GrpWithAd R) : GrpWithAdHom R A B where
  grpHom := ⟨fun _ => B.grp.one, rfl, fun _ _ => (B.grp.one_mul _).symm⟩
  lieHom := ⟨⟨fun _ => B.lie.mod.zero, rfl, fun _ _ => (B.lie.mod.zero_add _).symm,
    fun a _ => (smz B.lie.mod a).symm⟩, fun _ _ => (B.lie.bracket_self _).symm⟩
  ad_compat := fun _ _ => (RLin.map_zero _).symm

def sel (G : GrpWithAd R) (i j : Fin 3) : GrpWithAd R :=
  Fin.cases (motive := fun _ => GrpWithAd R)
    (Fin.cases (motive := fun _ => GrpWithAd R) G (fun _ => tG R) j) (fun _ => tG R) i

def cov (G : GrpWithAd R) : CoverGroupData R (Fin 3) where
  G1 := fun _ => G
  G2 := sel G
  G3 := fun _ _ _ => tG R
  res12L := fun _ _ => zH _ _
  res12R := fun _ _ => zH _ _
  res23_01 := fun _ _ _ => zH _ _
  res23_12 := fun _ _ _ => zH _ _
  res23_02 := fun _ _ _ => zH _ _
  compat_0_grp := fun _ _ _ _ => rfl
  compat_1_grp := fun _ _ _ _ => rfl
  compat_2_grp := fun _ _ _ _ => rfl
  compat_0_lie := fun _ _ _ _ => rfl
  compat_1_lie := fun _ _ _ _ => rfl
  compat_2_lie := fun _ _ _ _ => rfl

def bun (G : GrpWithAd R) : PrincipalBundle (cov G) where
  trans := fun i j => (sel G i j).grp.one
  cocycle := fun _ _ _ => rfl

def sx (G : GrpWithAd R) (x : G.lie.mod.Carrier) (i j : Fin 3) : (sel G i j).lie.mod.Carrier :=
  Fin.cases (motive := fun i => (sel G i j).lie.mod.Carrier)
    (Fin.cases (motive := fun j => (sel G 0 j).lie.mod.Carrier) x (fun _ => ()) j) (fun _ => ()) i

def mkD (G : GrpWithAd R) (x : G.lie.mod.Carrier) : FirstOrderDef (cov G) (bun G) where
  lift := fun i j => ((sel G i j).grp.one, sx G x i j)
  reduces := fun _ _ => rfl
  cocycle := fun _ _ _ => rfl

theorem covEq (G : GrpWithAd R) (d₁ d₂ : FirstOrderDef (cov G) (bun G))
    (h : DefEquiv _ _ d₁ d₂) : (d₁.lift 0 0).2 = (d₂.lift 0 0).2 := by
  obtain ⟨β, h⟩ := (defEquiv_iff d₁ d₂).mp h
  have h1 := h 0 0
  have e1 : ∀ i j x, ((cov G).res12L i j).lieHom.toLin.toFun x = ((cov G).G2 i j).lie.mod.zero :=
    fun _ _ _ => rfl
  have e2 : ∀ i j x, ((cov G).res12R i j).lieHom.toLin.toFun x = ((cov G).G2 i j).lie.mod.zero :=
    fun _ _ _ => rfl
  rw [e1, e2, RLin.map_zero, RMod.zero_add, RMod.add_comm, RMod.zero_add] at h1
  exact h1

def covIso (G : GrpWithAd R) : RLinIso R (TangentSpace (cov G) (bun G)) G.lie.mod :=
  isoOf
    { toFun := Quot.lift (fun d => (d.lift 0 0).2) (covEq G)
      map_zero := rfl
      map_add := fun v w => by
        induction v using Quot.ind with | _ a =>
        induction w using Quot.ind with | _ b =>
        rfl
      map_smul := fun c v => by
        induction v using Quot.ind with | _ a =>
        rfl }
    (fun x => Quot.mk _ (mkD G x))
    (fun x => by
      induction x using Quot.ind with | _ a =>
      refine congrArg (Quot.mk _) (fod_ext fun i j => ?_)
      revert j
      refine Fin.cases (fun j => ?_) (fun i j => rfl) i
      refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · rfl)
    (fun _ => rfl)

end sl

theorem rr (dimG g h0 h1 : Nat) (hg : g ≥ 2) (h00 : h0 = 0)
    (h : Int.ofNat h0 - Int.ofNat h1 = Int.ofNat dimG * (1 - Int.ofNat g)) :
    h1 = dimG * (g - 1) ∧ (dimG = 3 → g = 2 → h1 = 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  subst h00
  have e : h1 = dimG * k := by
    simp only [Int.ofNat_eq_natCast] at h
    push_cast at h
    have : (h1 : ℤ) = dimG * k := by linear_combination -h
    exact_mod_cast this
  refine ⟨by simpa using e, fun a b => ?_⟩
  have hk : k = 1 := by omega
  rw [e, a, hk]

end OMA.P145515

theorem OMA.solution : type_of% @OMA.S_mo_145515.main := by
  refine ⟨fun R I D P => ⟨OMA.P145515.dd D P, ⟨OMA.P145515.tanIso⟩, ⟨OMA.P145515.infIso⟩,
    OMA.P145515.full_iff⟩, fun R => ?_, OMA.P145515.rr⟩
  exact ⟨OMA.P145515.slG R, OMA.P145515.dualG R, OMA.P145515.cov (OMA.P145515.slG R),
    OMA.P145515.bun (OMA.P145515.slG R), OMA.P145515.slModel R, ⟨OMA.P145515.slFree R⟩,
    OMA.P145515.dualModel R, ⟨OMA.P145515.dualIso R⟩, fun _ => rfl,
    ⟨OMA.P145515.isoTrans (OMA.P145515.covIso _) (OMA.P145515.slFree R)⟩⟩
