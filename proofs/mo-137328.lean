import OMAStatements.S_mo_137328
noncomputable section
namespace CentralEx
open Matrix
open scoped commutatorElement
abbrev I := Fin 4
abbrev M (F : Type) := Matrix I I F
abbrev S (F : Type) [Field F] := Matrix.SpecialLinearGroup I F
variable {F : Type} [Field F]
def good (A : M F) := ∃ g : S F, g ∈ commutator (S F) ∧ g.val = A

lemma gm {A B : M F} (a : good A) (b : good B) : good (A * B) := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨h,hh,rfl⟩ := b
  exact ⟨g*h, Subgroup.mul_mem _ hg hh, rfl⟩

lemma gt {i j : I} (h : i ≠ j) (a : F) : good (transvection i j a) := by
  obtain ⟨k,ik,jk⟩ : ∃ k : I, i ≠ k ∧ j ≠ k := by
    revert h
    revert i j
    decide
  let x : S F := Matrix.SpecialLinearGroup.transvection ik a
  let y : S F := Matrix.SpecialLinearGroup.transvection jk.symm 1
  let z : S F := Matrix.SpecialLinearGroup.transvection h a
  have e : x*y = z*y*x := by
    apply Subtype.ext
    change transvection i k a * transvection k j (1:F) =
      transvection i j a * transvection k j 1 * transvection i k a
    simp [transvection, add_mul, mul_add, single_mul_single_same, single_mul_single_of_ne,
      h.symm, jk, add_assoc, add_comm, add_left_comm]
  refine ⟨⁅x,y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
  rw [commutatorElement_def,e,mul_inv_cancel_right,mul_inv_cancel_right]
  rfl

def pair (i j : I) (a : F) : I → F := fun l => if l = i then a else if l = j then a⁻¹ else 1

set_option maxHeartbeats 800000 in
lemma gp {i j : I} (h : i ≠ j) {a : F} (ha : a ≠ 0) : good (diagonal (pair i j a)) := by
  have t := gm (gm (gm (gt h (a-1)) (gt h.symm 1)) (gt h (a⁻¹-1))) (gt h.symm (-a))
  convert t using 1
  simp only [transvection, add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm, add_zero]
  ext l m
  simp only [diagonal_apply, pair, Matrix.add_apply, single_apply, Matrix.one_apply]
  by_cases li : i = l <;> by_cases lj : j = l <;> by_cases mi : i = m <;> by_cases mj : j = m <;>
    simp only [li,lj,mi,mj, and_true, true_and, false_and, and_false, if_true, if_false] <;>
    split_ifs <;> first | (exfalso; grind) | (field_simp; ring)


lemma perf : commutator (S F) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨L,R,d,e⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g.val
  have hd := g.property
  rw [e,det_mul,det_mul,TransvectionStruct.det_toMatrix_prod,
    TransvectionStruct.det_toMatrix_prod,one_mul,mul_one,det_diagonal,Fin.prod_univ_four] at hd
  have nz : d 0 * d 1 * d 2 * d 3 ≠ 0 := hd.symm ▸ one_ne_zero
  simp only [mul_ne_zero_iff] at nz
  have gd := gm (gm (gp (i:=0) (j:=3) (by decide) nz.1.1.1)
    (gp (i:=1) (j:=3) (by decide) nz.1.1.2)) (gp (i:=2) (j:=3) (by decide) nz.1.2)
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal] at gd
  have gl (l : List (TransvectionStruct I F)) : good (l.map TransvectionStruct.toMatrix).prod := by
    induction l with
    | nil => exact ⟨1,Subgroup.one_mem _,rfl⟩
    | cons t l ih =>
      obtain ⟨i,j,h,a⟩ := t
      exact gm (gt h a) ih
  have dd : good (diagonal d) := by
    convert gd using 2
    funext i
    fin_cases i <;> simp +decide [pair]
    rw [← mul_inv, ← mul_inv]
    exact eq_inv_of_mul_eq_one_right hd
  obtain ⟨x,hx,he⟩ := gm (gm (gl L) dd) (gl R)
  exact (show x = g from Subtype.ext (he.trans e.symm)) ▸ hx

open KaehlerDifferential
abbrev P := MvPolynomial Bool ℚ
abbrev K := FractionRing P
abbrev L := AlgebraicClosure K

lemma fieldData : ∃ (d e : Derivation ℚ L L) (a b : L),
    d a = a ∧ d b = 0 ∧ e a = 0 ∧ e b = b ∧ a ≠ 0 ∧ b ≠ 0 := by
  have : Algebra.FormallyEtale P K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have := Algebra.FormallyEtale.comp P K L
  let x (i : Bool) := algebraMap P L (MvPolynomial.X i)
  have nz (i : Bool) : x i ≠ 0 := by
    unfold x
    rw [IsScalarTower.algebraMap_apply P K L]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective P K)).mpr (MvPolynomial.X_ne_zero i))
  have lift (f : Bool → L) : ∃ d : Derivation ℚ L L, ∀ i, d (x i) = f i := by
    let l := (MvPolynomial.mkDerivation ℚ f).liftKaehlerDifferential.liftBaseChange L
    let m := (tensorKaehlerEquivOfFormallyEtale ℚ P L).symm
    refine ⟨(l.comp m.toLinearMap).compDer (D ℚ L), ?_⟩
    intro i
    change l (m (D ℚ L (algebraMap P L (MvPolynomial.X i)))) = _
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    simp [l]
  obtain ⟨d,hd⟩ := lift (fun i => if i then 0 else x false)
  obtain ⟨e,he⟩ := lift (fun i => if i then x true else 0)
  exact ⟨d,e,x false,x true,hd false,hd true,he false,he true,nz _,nz _⟩

variable [CharZero F] (d e : Derivation ℚ F F)

def dm (g : S F) : M F := g.val.map d

lemma dm_mul (g h : S F) : dm d (g*h) = dm d g * h.val + g.val * dm d h := by
  ext i j
  simp [dm, Matrix.mul_apply, map_sum, Derivation.leibniz, Finset.sum_add_distrib,
    smul_eq_mul, mul_comm, add_comm]

lemma dm_one : dm d 1 = 0 := by
  ext i j
  simp [dm, Matrix.one_apply, apply_ite d]

omit [CharZero F] in
lemma mi (g : S F) : g.val * (g⁻¹).val = 1 :=
  congrArg Subtype.val (mul_inv_cancel g)
omit [CharZero F] in
lemma im (g : S F) : (g⁻¹).val * g.val = 1 :=
  congrArg Subtype.val (inv_mul_cancel g)

def rD (g : S F) := dm d g * (g⁻¹).val
def lD (g : S F) := (g⁻¹).val * dm d g

lemma rmul (g h : S F) :
    rD d (g*h) = rD d g + g.val * rD d h * (g⁻¹).val := by
  unfold rD
  rw [dm_mul, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, add_mul]
  rw [mul_assoc (dm d g), ← mul_assoc h.val, mi, one_mul]
  simp only [mul_assoc]

lemma lmul (g h : S F) :
    lD d (g*h) = (h⁻¹).val * lD d g * h.val + lD d h := by
  unfold lD
  rw [dm_mul, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, mul_add]
  rw [← mul_assoc _ g.val, mul_assoc _ (g⁻¹).val g.val, im, mul_one]
  simp only [mul_assoc]

structure E (d e : Derivation ℚ F F) where
  g : S F
  t : F

def c (g h : S F) := trace (lD e g * rD d h)

instance : Mul (E d e) := ⟨fun x y => ⟨x.g*y.g,x.t+y.t+c d e x.g y.g⟩⟩
instance : One (E d e) := ⟨⟨1,0⟩⟩
instance : Inv (E d e) := ⟨fun x => ⟨x.g⁻¹,-x.t-c d e x.g⁻¹ x.g⟩⟩

instance : Group (E d e) := Group.ofLeftAxioms
  (by
    rintro ⟨g,t⟩ ⟨h,u⟩ ⟨k,v⟩
    change E.mk (d:=d) (e:=e) (g*h*k) (t+u+c d e g h+v+c d e (g*h) k) =
      E.mk (g*(h*k)) (t+(u+v+c d e h k)+c d e g (h*k))
    rw [mul_assoc]
    congr 1
    unfold c
    rw [lmul, rmul, add_mul, mul_add, trace_add, trace_add]
    simp only [mul_assoc]
    rw [trace_mul_comm (h⁻¹).val]
    simp only [mul_assoc]
    abel)
  (by
    rintro ⟨g,t⟩
    change E.mk (1*g) (0+t+c d e 1 g) = (⟨g,t⟩ : E d e)
    simp [c,lD,dm_one])
  (by
    rintro ⟨g,t⟩
    change E.mk (g⁻¹*g) (-t-c d e g⁻¹ g+t+c d e g⁻¹ g) = (⟨1,0⟩ : E d e)
    rw [inv_mul_cancel]
    congr 1
    abel)


abbrev W (F : Type) [Field F] := M F × F × M F × F

def act (x : E d e) : Module.End F (W F) where
  toFun w := (x.g.val * w.1, w.2.1,
    x.g.val * w.2.2.1 * (x.g⁻¹).val + w.2.1 • rD d x.g,
    w.2.2.2 + x.t * w.2.1 + trace (lD e x.g * w.2.2.1))
  map_add' u v := by
    simp [mul_add, add_mul, add_smul, trace_add, add_assoc, add_comm, add_left_comm]
  map_smul' a v := by
    simp [mul_add, smul_add, smul_smul, trace_smul,
      mul_left_comm, mul_assoc]

def rep : E d e →* Module.End F (W F) where
  toFun := act d e
  map_one' := by
    apply LinearMap.ext
    rintro ⟨A,r,X,s⟩
    change ((1:S F).val*A,r,(1:S F).val*X*((1:S F)⁻¹).val+r • rD d 1,
      s+0*r+trace (lD e 1*X)) = (A,r,X,s)
    simp [rD,lD,dm_one]
  map_mul' x y := by
    apply LinearMap.ext
    rintro ⟨A,r,X,s⟩
    change act d e (x*y) (A,r,X,s) = act d e x (act d e y (A,r,X,s))
    have mg : (x*y).g = x.g*y.g := rfl
    have mt : (x*y).t = x.t+y.t+c d e x.g y.g := rfl
    simp only [act,LinearMap.coe_mk,AddHom.coe_mk,mg,mt,rmul,lmul,
      _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Prod.mk.injEq,
      mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, trace_add,trace_smul,
      mul_assoc,true_and]
    rw [trace_mul_comm (y.g⁻¹).val]
    simp only [mul_assoc,c,smul_eq_mul]
    constructor
    · abel
    · ring

lemma faithful : Function.Injective (rep d e) := by
  rintro ⟨g,t⟩ ⟨h,u⟩ he
  have H := DFunLike.congr_fun he (1,1,0,0)
  simp [rep,act] at H
  exact congrArg₂ (fun a b => E.mk a b) (Subtype.ext H.1) H.2.2

def tor (a : F) (ha : a ≠ 0) : S F :=
  ⟨diagonal ![a,a⁻¹,1,1], by simp [det_diagonal, Fin.prod_univ_four,ha]⟩

omit [CharZero F] in
lemma tinv (a : F) (ha : a ≠ 0) :
    ((tor a ha)⁻¹).val = diagonal ![a⁻¹,a,1,1] := by
  have m : diagonal ![a⁻¹,a,1,1] * (tor a ha).val = 1 := by
    change diagonal _ * diagonal ![a,a⁻¹,1,1] = _
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  rw [← one_mul ((tor a ha)⁻¹).val, ← m, mul_assoc, mi, mul_one]

lemma dt (a : F) (ha : a ≠ 0) : dm d (tor a ha) =
    diagonal ![d a,d (a⁻¹),0,0] := by
  ext i j
  by_cases ij : i = j
  · subst j
    fin_cases i <;> simp [dm,tor]
  · simp [dm,tor,ij]

def proj : E d e →* S F where
  toFun := E.g
  map_mul' _ _ := rfl
  map_one' := rfl

lemma bad (a b : F) (da : d a = a) (db : d b = 0) (ea : e a = 0) (eb : e b = b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : E d e, proj d e x * proj d e y = proj d e y * proj d e x ∧ x*y ≠ y*x := by
  refine ⟨⟨tor a ha,0⟩,⟨tor b hb,0⟩,?_,?_⟩
  · apply Subtype.ext
    change diagonal ![a,a⁻¹,1,1] * diagonal ![b,b⁻¹,1,1] =
      diagonal ![b,b⁻¹,1,1] * diagonal ![a,a⁻¹,1,1]
    simp [diagonal_mul_diagonal,mul_comm]
  · intro h
    have H := congrArg E.t h
    change 0+0+c d e (tor a ha) (tor b hb) = 0+0+c d e (tor b hb) (tor a ha) at H
    simp only [c,rD,lD,tinv,dt,diagonal_mul_diagonal,trace_diagonal,Fin.sum_univ_four] at H
    simp [da,db,ea,eb,Derivation.leibniz_inv,ha,hb] at H
    field_simp at H
    ring_nf at H
    exact two_ne_zero H.symm

section
variable {G B T : Type*} [Group G] [Group B] [Group T]

lemma transfer (f : G →* T) (hf : Function.Injective f)
    (p : G →* B) (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center G)
    (hb : commutator B = ⊤)
    (badpair : ∃ x y, p x * p y = p y * p x ∧ x*y ≠ y*x) :
    ∃ H : Subgroup T, ⁅H,H⁆ = H ∧ ∃ q : H →* B, Function.Surjective q ∧
      q.ker ≤ Subgroup.center H ∧ q.ker ≠ ⊥ := by
  let C := commutator G
  have sur : C.map p = ⊤ := by
    unfold C commutator
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective p hp]
    exact hb
  have lift (x : G) : ∃ y ∈ C, p y = p x := by
    change p x ∈ C.map p
    rw [sur]
    trivial
  have replaceL (x y z : G) (h : p x = p y) : ⁅x,z⁆ = ⁅y,z⁆ := by
    have H := Subgroup.mem_center_iff.mp (hc (show y⁻¹*x ∈ p.ker by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel])) z
    rw [commutatorElement_def,commutatorElement_def]
    calc
      _ = y * (y⁻¹*x*z) * x⁻¹ * z⁻¹ := by group
      _ = _ := by rw [← H]; group
  have cp : ⁅C,C⁆ = C := by
    apply le_antisymm (Subgroup.commutator_le_self _)
    change ⁅(⊤ : Subgroup G),⊤⁆ ≤ _
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    obtain ⟨a,ha,pa⟩ := lift x
    obtain ⟨b,hb',pb⟩ := lift y
    rw [replaceL x a y pa.symm, ← commutatorElement_inv, replaceL y b a pb.symm,
      commutatorElement_inv]
    exact Subgroup.commutator_mem_commutator ha hb'
  let u := (C.equivMapOfInjective f hf).symm
  let q := (p.comp C.subtype).comp u.toMonoidHom
  refine ⟨C.map f,by rw [← Subgroup.map_commutator,cp],q,?_,?_,?_⟩
  · intro b
    obtain ⟨x,hx,he⟩ := (show b ∈ C.map p by rw [sur]; trivial)
    exact ⟨u.symm ⟨x,hx⟩,by simp [q,he]⟩
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply u.injective
    rw [map_mul,map_mul]
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hc (show (u x).val ∈ p.ker from hx)) (u y))
  · intro h
    obtain ⟨x,y,hxy,ne⟩ := badpair
    let z : C := ⟨⁅x,y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
    have hz : q (u.symm z) = q 1 := by
      simp only [q,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,u.apply_symm_apply,map_one]
      change p ⁅x,y⁆ = 1
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,hxy]
    have he := (q.ker_eq_bot_iff.mp h) hz
    have he' : z = 1 := by simpa using congrArg u he
    exact ne (commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val he'))
end

universe u v

def upSL : S F →* Matrix.SpecialLinearGroup I (ULift.{u} F) :=
  Matrix.SpecialLinearGroup.map ULift.ringEquiv.symm.toRingHom

omit [CharZero F] in
lemma upBij : Function.Bijective (upSL (F:=F)) := by
  let r : Matrix.SpecialLinearGroup I (ULift F) →* S F :=
    Matrix.SpecialLinearGroup.map ULift.ringEquiv.toRingHom
  exact ⟨Function.LeftInverse.injective (g:=r) (fun _ => Subtype.ext rfl),
    Function.RightInverse.surjective (g:=r) (fun _ => Subtype.ext rfl)⟩

abbrev U (F : Type) [Field F] := ULift.{v} (W F)

def upRep : E d e →* Module.End (ULift.{u} F) (U.{v} F) where
  toFun x := {
    toFun := fun w => ULift.up (rep d e x w.down)
    map_add' := fun a b => congrArg ULift.up (map_add (rep d e x) a.down b.down)
    map_smul' := fun a b => congrArg ULift.up (map_smul (rep d e x) a.down b.down) }
  map_one' := by
    apply LinearMap.ext
    intro w
    exact congrArg ULift.up (DFunLike.congr_fun (map_one (rep d e)) w.down)
  map_mul' x y := by
    apply LinearMap.ext
    intro w
    exact congrArg ULift.up (DFunLike.congr_fun (map_mul (rep d e) x y) w.down)

lemma counter (h : OMA.S_mo_137328.CentralExtensionsOfSLnAreTrivial.{u,v})
    [IsAlgClosed F] (ob : ∃ x y : E d e, proj d e x * proj d e y =
    proj d e y * proj d e x ∧ x*y ≠ y*x) : False := by
  let iso : ULift.{u} F ≃+* F := ULift.ringEquiv
  have : CharZero (ULift.{u} F) := iso.toRingHom.charZero
  have : IsAlgClosed (ULift.{u} F) := by
    constructor
    intro P
    have H := (IsAlgClosed.splits (P.map iso.toRingHom)).map iso.symm.toRingHom
    rw [Polynomial.map_map, show iso.symm.toRingHom.comp iso.toRingHom = RingHom.id _ by
      exact RingHom.ext (fun x => iso.symm_apply_apply x), Polynomial.map_id] at H
    exact H
  have : Module.Finite (ULift.{u} F) (U.{v} F) :=
    Module.Finite.of_restrictScalars_finite F _ _
  let f := (upRep.{u,v} d e).toHomUnits
  have hf : Function.Injective f := by
    intro x y he
    apply faithful d e
    apply LinearMap.ext
    intro w
    exact congrArg (fun z : (Module.End (ULift.{u} F) (U.{v} F))ˣ =>
      (z.val (ULift.up w)).down) he
  let p := upSL.{u}.comp (proj d e)
  have hp : Function.Surjective p := upBij.2.comp (fun g => ⟨⟨g,0⟩,rfl⟩)
  have hc : p.ker ≤ Subgroup.center (E d e) := by
    rintro ⟨g,t⟩ hx
    have hg : g = 1 := upBij.{u}.1 (show upSL g = upSL 1 by rw [map_one]; exact hx)
    subst g
    apply Subgroup.mem_center_iff.mpr
    rintro ⟨g,s⟩
    change E.mk (d:=d) (e:=e) (g*1) (s+t+c d e g 1) = E.mk (1*g) (t+s+c d e 1 g)
    simp [c,rD,lD,dm_one,add_comm]
  have hb : commutator (Matrix.SpecialLinearGroup I (ULift.{u} F)) = ⊤ := by
    have H := congrArg (Subgroup.map (upSL.{u} (F:=F))) (perf (F:=F))
    unfold commutator at H
    rw [Subgroup.map_commutator,Subgroup.map_top_of_surjective _ upBij.2] at H
    exact H
  obtain ⟨x,y,hxy,ne⟩ := ob
  obtain ⟨H,hH,q,hq,hc',hn⟩ := transfer f hf p hp hc hb
    ⟨x,y,by simp only [p,MonoidHom.comp_apply,← map_mul,hxy],ne⟩
  exact hn (h (ULift.{u} F) 4 le_rfl (U.{v} F) H hH q hq hc')

end CentralEx

open CentralEx in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137328.main) := by
  intro h
  obtain ⟨d,e,a,b,da,db,ea,eb,ha,hb⟩ := fieldData
  exact counter d e h (bad d e a b da db ea eb ha hb)
