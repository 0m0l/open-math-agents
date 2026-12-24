import OMAStatements.S_mo_275100
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic

open OMA.S_mo_275100

namespace OMA.P_mo_275100

instance carrierRing (R : RingWithHalf) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

@[simp] theorem add_eq {R : RingWithHalf} (x y : R.Carrier) : R.add x y = x + y := rfl
@[simp] theorem mul_eq {R : RingWithHalf} (x y : R.Carrier) : R.mul x y = x * y := rfl
@[simp] theorem neg_eq {R : RingWithHalf} (x : R.Carrier) : R.neg x = -x := rfl
@[simp] theorem zero_eq (R : RingWithHalf) : R.zero = (0 : R.Carrier) := rfl
@[simp] theorem one_eq (R : RingWithHalf) : R.one = (1 : R.Carrier) := rfl

theorem half_eq (R : RingWithHalf) : 2 * R.half = 1 := by
  simpa only [one_eq, add_eq, mul_eq, one_add_one_eq_two] using R.two_mul_half

def mkPlus {R : RingWithHalf} (ω : Form2 R) : Form2 R :=
  let s := hodgeStar ω
  let f := fun x y => R.half * (x + y)
  ⟨f ω.c12 s.c12, f ω.c13 s.c13, f ω.c14 s.c14,
   f ω.c23 s.c23, f ω.c24 s.c24, f ω.c34 s.c34⟩

def mkMinus {R : RingWithHalf} (ω : Form2 R) : Form2 R :=
  let s := hodgeStar ω
  let f := fun x y => R.half * (x - y)
  ⟨f ω.c12 s.c12, f ω.c13 s.c13, f ω.c14 s.c14,
   f ω.c23 s.c23, f ω.c24 s.c24, f ω.c34 s.c34⟩

end OMA.P_mo_275100

open OMA.P_mo_275100

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_275100.main := by
  intro R
  have h := half_eq R
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨a,b,c,d,e,f⟩
    simp [hodgeStar]
  · intro α β
    simp [inner2, hodgeStar]
    ring
  · intro ω
    refine ⟨mkPlus ω, mkMinus ω, ?_, ?_, ?_, ?_, ?_⟩
    · cases ω
      simp [addForm2, mkPlus, mkMinus, hodgeStar]
      repeat' constructor <;> grind
    · simp [mkPlus, hodgeStar] <;> (repeat' constructor <;> ring_nf <;> simp)
    · simp [mkMinus, hodgeStar, negForm2] <;> (repeat' constructor <;> ring_nf <;> simp)
    · simp [inner2, mkPlus, mkMinus, hodgeStar]
      ring
    · rintro ⟨a,b,c,d,e,f⟩ ⟨g,i,j,k,l,m⟩ hw hp hm
      rw [hw]
      simp [hodgeStar, negForm2] at hp hm
      simp [mkPlus, mkMinus, hodgeStar, addForm2]
      repeat' constructor
      all_goals grind
  · rintro ⟨a,b,c,d⟩
    rfl
  · intro u v
    simp [inner4, acsI] <;> ring
  · intro u v
    simp [inner4, acsI, evalForm2, omegaPrime] <;> ring
  · intro u v
    simp [gen20, addForm2C, ofReal2, smulForm2C, sdW2, sdW3, cI,
      acsI, evalForm2C, cOfReal, cAdd, cMul]
    repeat' constructor <;> ring_nf <;> simp
  · intro u v
    simp [gen02, addForm2C, ofReal2, smulForm2C, sdW2, sdW3, cI, cNeg,
      acsI, evalForm2C, cOfReal, cAdd, cMul]
    repeat' constructor <;> ring_nf <;> simp
  · intro u v
    simp [ofReal2, omegaPrime, acsI, evalForm2C, cOfReal, cAdd, cMul] <;> ring
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,j⟩,⟨k,l⟩,⟨m,n⟩⟩
    constructor
    · intro hs
      simp [hodgeStarC, cNeg] at hs
      refine ⟨⟨R.half * (c + f), R.half * (d - e)⟩,
        ⟨R.half * (c - f), R.half * (d + e)⟩, ⟨a,b⟩, ?_⟩
      simp [addForm2C, smulForm2C, gen20, gen02, ofReal2, omegaPrime,
        sdW2, sdW3, cNeg, cOfReal, cI, cAdd, cMul]
      repeat' constructor
      all_goals grind
    · rintro ⟨⟨x,y⟩,⟨z,w⟩,⟨s,t⟩, he⟩
      rw [he]
      simp [hodgeStarC, addForm2C, smulForm2C, gen20, gen02, ofReal2, omegaPrime,
        sdW2, sdW3, cNeg, cOfReal, cI, cAdd, cMul]
      repeat' constructor <;> ring_nf <;> simp
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,j⟩,⟨k,l⟩,⟨m,n⟩⟩
    constructor
    · intro hs
      simp [hodgeStarC, negForm2C, cNeg] at hs
      rcases hs with ⟨⟨rfl,rfl⟩, ⟨hk,hl⟩, ⟨rfl,rfl⟩, _⟩
      rw [hk, hl]
      constructor
      · intro u v
        simp [evalForm2C, acsI, cOfReal, cAdd, cMul]
        constructor <;> ring
      · simp [inner2C, omegaPrime, ofReal2, cOfReal, cAdd, cMul]
    · rintro ⟨ht, hp⟩
      have h13 := ht ⟨1,0,0,0⟩ ⟨0,0,1,0⟩
      have h14 := ht ⟨1,0,0,0⟩ ⟨0,0,0,1⟩
      simp [evalForm2C, acsI, cOfReal, cAdd, cMul] at h13 h14
      simp [inner2C, omegaPrime, ofReal2, cOfReal, cAdd, cMul] at hp
      simp [hodgeStarC, negForm2C, cNeg]
      repeat' constructor
      all_goals grind
  · rintro ⟨a,b,c,d⟩
    let x : Form3C R := ⟨⟨R.half*a,-(R.half*b)⟩,⟨R.half*b,R.half*a⟩,
      ⟨R.half*c,-(R.half*d)⟩,⟨R.half*d,R.half*c⟩⟩
    let y := conjForm3C x
    refine ⟨x,y,?_,?_,?_,rfl,?_⟩
    · simp [x,y,conjForm3C,cConj,ofReal3,cOfReal,addForm3C,cAdd]
      repeat' constructor <;> first | ring1 | grind
    · simp [x,IsType21,opJ3,smulForm3C,cI,cMul,cNeg]
    · simp [x,y,conjForm3C,cConj,IsType12,opJ3,smulForm3C,cI,cMul,cNeg]
    · rintro ⟨⟨xr,xi⟩,⟨yr,yi⟩,⟨zr,zi⟩,⟨wr,wi⟩⟩
        ⟨⟨ur,ui⟩,⟨vr,vi⟩,⟨sr,si⟩,⟨tr,ti⟩⟩ he h21 h12
      simp [ofReal3,cOfReal,addForm3C,cAdd] at he
      simp [IsType21,opJ3,smulForm3C,cI,cMul,cNeg] at h21
      simp [IsType12,opJ3,smulForm3C,cI,cMul,cNeg] at h12
      have hx : xr = R.half * a := by
        linear_combination -R.half * (he.1.1 + he.2.1.2 + h21.1.2 + h12.1.2) - xr * h
      have hy : yr = R.half * b := by
        linear_combination -R.half * (he.2.1.1 - he.1.2 - h21.1.1 + h12.1.1) - yr * h
      have hz : zr = R.half * c := by
        linear_combination -R.half * (he.2.2.1.1 + he.2.2.2.2 + h21.2.2.1.2 + h12.2.2.1.2) - zr * h
      have hw : wr = R.half * d := by
        linear_combination -R.half * (he.2.2.2.1 - he.2.2.1.2 - h21.2.2.1.1 + h12.2.2.1.1) - wr * h
      simp [x,y,conjForm3C,cConj]
      repeat' constructor
      all_goals grind
  · rintro ⟨a,b,c,d⟩
    simp [IsType21,ofReal3,zeroForm3,opJ3,smulForm3C,cI,cMul,cNeg,cOfReal]
    grind
  · refine ⟨fun z => ⟨z.c134,z.c234,z.c123,z.c124⟩, ?_, ?_⟩
    · rintro ⟨a,b,c,d⟩
      simp [wedge12, omegaPrime]
    · rintro ⟨a,b,c,d⟩
      simp [wedge12, omegaPrime]
  · intro a
    simp [wedge12C, wedge12, form1Part10, form1Part01, ofReal2, omegaPrime,
      ofReal3, addForm3C, IsType21, IsType12, opJ3, smulForm3C,
      conjForm3C, cConj, cOfReal, cAdd, cMul, cI, cNeg]
    repeat' constructor <;> first | ring1 | grind
  · intro p q
    let i := acsI q
    let f := fun x y => R.half * (x + y)
    let g := fun x y => R.half * (x - y)
    let n : Vec4 R := ⟨f p.x1 i.x1,f p.x2 i.x2,f p.x3 i.x3,f p.x4 i.x4⟩
    let e : Vec4 R := ⟨g p.x1 i.x1,g p.x2 i.x2,g p.x3 i.x3,g p.x4 i.x4⟩
    refine ⟨n,e,?_,?_,?_,?_,?_,?_⟩
    · cases p
      simp [n,e,f,g,i,add4,acsI]
      repeat' constructor <;> grind
    · cases q
      simp [n,e,f,g,i,add4,neg4,acsI]
      repeat' constructor <;> grind
    · simp [n,e,f,g,i,inner4,neg4,acsI] <;> ring
    · simp [altTangential,wedge12,sdW2,sdW3,addForm3,zeroForm3,neg4,acsI]
    · simp [e,g,i,altTangential,wedge12,sdW2,sdW3,addForm3,acsI]
      repeat' constructor <;> grind
    · intro r
      simp [altSelfDual,e,g,i,altTangential,wedge12,sdW2,sdW3,addForm3,acsI]
      repeat' constructor <;> grind
  · refine ⟨fun z => ⟨-(R.half*z.c124),-(R.half*z.c123),R.half*z.c234,R.half*z.c134⟩, ?_, ?_⟩
    · rintro ⟨a,b,c,d⟩
      simp [altTangential,wedge12,sdW2,sdW3,addForm3,acsI]
      repeat' constructor <;> grind
    · rintro ⟨a,b,c,d⟩
      simp [altTangential,wedge12,sdW2,sdW3,addForm3,acsI]
      repeat' constructor <;> grind
