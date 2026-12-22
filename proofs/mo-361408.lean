import OMAStatements.S_mo_361408
import Mathlib

-- Problem: mo-361408
-- Upstream: https://mathoverflow.net/questions/361408
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_361408
open OMA.S_mo_361408
variable {R : RingData} {M N P : RMod R}

theorem mz (f : RHom M N) : f.toFun M.zero = N.zero :=
  (kerMod f).zero.property

theorem diff (f : RHom M N) (x y : M.carrier) (h : f.toFun x = f.toFun y) :
    f.toFun (M.add x (M.neg y)) = N.zero := by
  rw [f.map_add, h, ← f.map_add, M.add_comm, M.add_left_neg, mz]

theorem inj (f : RHom M N) (h : ∀ x, f.toFun x = N.zero → x = M.zero) :
    IsRInjective f := by
  intro x y he
  have e := congrArg (fun t => M.add t y) (h _ (diff f x y he))
  change M.add (M.add x (M.neg y)) y = M.add M.zero y at e
  rw [M.add_assoc, M.add_left_neg, M.add_comm x, M.zero_add, M.zero_add] at e
  exact e

theorem criterion {f : RHom M N} {g : RHom N P} (e : IsExactAt f g) :
    IsRInjective g ↔ IsZeroRHom f := by
  constructor
  · intro i x
    exact i _ _ (((e _).2 ⟨x, rfl⟩).trans (mz g).symm)
  · intro z
    apply inj
    intro x h
    obtain ⟨y, rfl⟩ := (e x).1 h
    exact z y

theorem fromZero (f : RHom M N) (h : IsTrivialMod M) : IsZeroRHom f :=
  fun x => (congrArg f.toFun (h x)).trans (mz f)

theorem kerSmall (f : RHom M N) (h : IsRInjective f) : IsTrivialMod (kerMod f) :=
  fun x => Subtype.ext (h _ _ (x.property.trans (mz f).symm))

theorem cokSmall (f : RHom M N) (h : IsRSurjective f) : IsTrivialMod (cokerMod f) := by
  intro q
  induction q using Quot.ind with | _ x =>
      obtain ⟨a, ha⟩ := h (N.add x (N.neg N.zero))
      exact Quot.sound (r := CokerRel f) ⟨a, ha.symm⟩

theorem mv (D : MayerVietorisCoverData R) :
    IsShortExact (mvCokerToPi2 D) (mvPi2ToKer D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        intro h
        obtain ⟨z, hz⟩ := (D.exact_H2AB _).1 (diff D.j2 x y h)
        exact Quot.sound (r := CokerRel D.alpha2) ⟨z, hz.symm⟩
  · intro y
    obtain ⟨x, hx⟩ := (D.exact_H1C y.val).1 y.property
    exact ⟨x, Subtype.ext hx⟩
  · intro y
    constructor
    · intro h
      have hy : D.bdry.toFun y = D.H1C.zero :=
        congrArg (fun t : (kerMod D.psi1).carrier => t.val) h
      obtain ⟨x, hx⟩ := (D.exact_pi2 y).1 hy
      exact ⟨Quot.mk (CokerRel D.alpha2) x, hx⟩
    · rintro ⟨q, rfl⟩
      induction q using Quot.ind with
      | _ x => exact Subtype.ext ((D.exact_pi2 _).2 ⟨x, rfl⟩)

theorem gap (D : MayerVietorisCoverData R) :
    IsRBijective (mvPi2ToKer D) ↔ IsZeroRHom D.j2 := by
  have e : IsExactAt D.j2 (mvPi2ToKer D) := by
    intro y
    rw [← D.exact_pi2 y]
    exact ⟨fun h => congrArg (fun t : (kerMod D.psi1).carrier => t.val) h,
      fun h => Subtype.ext h⟩
  exact ⟨fun h => (criterion e).1 h.1, fun h => ⟨(criterion e).2 h, (mv D).2.1⟩⟩

theorem chain (C : ChainComplex3 R) (h : IsTrivialMod C.C2) :
    IsTrivialMod (chainH2 C) ∧ IsRBijective (chainH1Proj C) := by
  refine ⟨fun x => Subtype.ext (h x.val), ?_, ?_⟩
  · let f := chainD2Lift C
    let K := kerMod C.d1
    have respect : ∀ a b, CokerRel f a b → a = b := by
      intro a b hab
      obtain ⟨x, hx⟩ := hab
      have e : K.add a (K.neg b) = K.zero := hx.trans (fromZero f h x)
      have p := congrArg (fun t => K.add t b) e
      change K.add (K.add a (K.neg b)) b = K.add K.zero b at p
      rw [K.add_assoc, K.add_left_neg, K.add_comm a, K.zero_add, K.zero_add] at p
      exact p
    intro a b he
    exact congrArg (Quot.lift (fun t => t) respect) he
  · intro q
    induction q using Quot.ind with
    | _ x => exact ⟨x, rfl⟩

def U : RMod intRing where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

def Z : RMod intRing where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

def ident (A : RMod R) : RHom A A := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def nilMap (A B : RMod R) : RHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add _).symm
  map_smul r _ := by
    have e := B.smul_add r B.zero B.zero
    rw [B.zero_add] at e
    have p := congrArg (B.add (B.neg (B.smul r B.zero))) e
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at p
    exact p

theorem leftId (A B : RMod R) : IsExactAt (ident A) (nilMap A B) :=
  fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

theorem rightId (A B : RMod R) : IsExactAt (nilMap A B) (ident B) :=
  fun _ => ⟨fun h => ⟨A.zero, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

theorem middle (A B C : RMod R) (h : IsTrivialMod B) :
    IsExactAt (nilMap A B) (nilMap B C) :=
  fun y => ⟨fun _ => ⟨A.zero, (h y).symm⟩, fun _ => rfl⟩

def first : MayerVietorisCoverData intRing where
  H2C := U
  H2A := U
  H2B := U
  pi2X := Z
  H1C := Z
  H1A := U
  H1B := U
  alpha2 := nilMap _ _
  j2 := nilMap _ _
  bdry := ident _
  psi1 := nilMap _ _
  exact_H2AB := middle _ _ _ (fun _ => rfl)
  exact_pi2 := rightId _ _
  exact_H1C := leftId _ _

def second : MayerVietorisCoverData intRing where
  H2C := U
  H2A := Z
  H2B := U
  pi2X := directSum Z U
  H1C := U
  H1A := U
  H1B := U
  alpha2 := nilMap _ _
  j2 := ident _
  bdry := nilMap _ _
  psi1 := nilMap _ _
  exact_H2AB := rightId _ _
  exact_pi2 := leftId _ _
  exact_H1C := middle _ _ _ (fun _ => rfl)

def row (A : RMod intRing) : ChainComplex3 intRing :=
  ⟨A, U, U, nilMap _ _, nilMap _ _, fun _ => rfl⟩

def transMap : RHom (chainH2 (row Z)) (chainH0 (row U)) := nilMap _ _

theorem smallRow : IsTrivialMod (chainH1 (row U)) :=
  cokSmall (chainD2Lift (row U)) (fun _ => ⟨(), Subtype.ext rfl⟩)

def third : ThreePieceAsphericalData intRing where
  row0 := row Z
  row1 := row U
  pi2X := kerMod transMap
  d2 := transMap
  filtIncl := nilMap _ _
  filtProj := ident _
  filt_exact := ⟨fun x y _ => (smallRow x).trans (smallRow y).symm,
    fun x => ⟨x, rfl⟩, rightId _ _⟩

theorem nz : ¬ IsTrivialMod Z := fun h => Int.one_ne_zero (h (1 : Int))

end OMA.Aux_mo_361408

open OMA.S_mo_361408 OMA.Aux_mo_361408

theorem OMA.solution : type_of% @OMA.S_mo_361408.main := by
  refine ⟨?_, ⟨fun _ => chain, ?_⟩, ?_, ?_, ?_⟩
  · intro R D
    refine ⟨mv D, ?_, gap D, ?_, ?_⟩
    · intro h
      exact (gap D).2 (fromZero D.j2 (fun x => Prod.ext (h.1 x.1) (h.2 x.2)))
    · exact ⟨fun h x => (D.exact_H2AB x).1 (h x), fun h x => (D.exact_H2AB x).2 (h x)⟩
    · refine ⟨cokSmall _, ?_⟩
      intro h x
      apply (D.exact_H2AB x).1
      exact fromZero (mvCokerToPi2 D) h (Quot.mk (CokerRel D.alpha2) x)
  · intro R T
    obtain ⟨i, s, e⟩ := T.filt_exact
    constructor
    · intro h
      have k : IsTrivialMod (kerMod T.d2) := by
        cases h with
        | inl a => exact fun x => Subtype.ext (a x.val)
        | inr a => exact kerSmall _ a
      exact ⟨i, fun y => (e y).1 (k _)⟩
    · intro h
      exact ⟨(criterion e).2 (fromZero _ h), s⟩
  · exact ⟨first, fun _ => rfl, fun _ => rfl, nz, (gap first).2 (fun _ => rfl)⟩
  · refine ⟨second, fun _ => Subtype.ext rfl, ?_, ?_⟩
    · intro h
      exact nz (fun x => congrArg Prod.fst (h (x, ())))
    · intro h
      exact nz (fun x => congrArg Prod.fst ((gap second).1 h (x, ())))
  · refine ⟨third, smallRow, ?_, ?_, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
    · intro h
      exact nz (fun x => congrArg Subtype.val (h ⟨x, rfl⟩))
    · intro h
      exact nz (fun x => congrArg (fun y : (kerMod transMap).carrier => y.val.val)
        (h ⟨⟨x, rfl⟩, rfl⟩))
