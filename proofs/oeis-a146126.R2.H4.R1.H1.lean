import OMAReductions.R_oeis_a146126_R2_H4_R1

/-!
# Proof of `oeis-a146126.R2.H4.R1.H1` for OEIS A146126

Proves the exact plain-border domino (`k_int = 2a`) and tromino (`k_int = 3`)
DP counts for `m = 4, ..., 15` via verified transfer-matrix DP and 4-corner
inclusion-exclusion.
-/

namespace OMA.P_oeis_a146126_R2_H4_R1_H1
open OMA.S_oeis_a146126 Finset
def B1:Nat:=1048576
def B6:Nat:=1329227995784915872903807060280344576
def B7:Nat:=1393796574908163946345982392040522594123776
structure Lvl6 where (l0 l1 l2 l3 l4 l5:Nat)
def Lvl6.zero:Lvl6:=⟨0,0,0,0,0,0⟩
def Lvl6.add (a b:Lvl6):Lvl6:=⟨Nat.add a.l0 b.l0,Nat.add a.l1 b.l1,Nat.add a.l2 b.l2,Nat.add a.l3 b.l3,Nat.add a.l4 b.l4,Nat.add a.l5 b.l5⟩
def Lvl6.scale (c:Nat) (a:Lvl6):Lvl6:=⟨Nat.mul c a.l0,Nat.mul c a.l1,Nat.mul c a.l2,Nat.mul c a.l3,Nat.mul c a.l4,Nat.mul c a.l5⟩
def Lvl6.isZero4 (v:Lvl6):Bool:=Nat.beq (Nat.add (Nat.add v.l0 v.l1) (Nat.add v.l2 v.l3)) 0
def Lvl6.sh0_1 (a:Lvl6):Lvl6:=⟨Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1,Nat.mul a.l4 B1,Nat.mul a.l5 B1⟩
def Lvl6.sh0_2 (a:Lvl6):Lvl6:=⟨Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6,Nat.mul a.l4 B6,Nat.mul a.l5 B6⟩
def Lvl6.sh0_3 (a:Lvl6):Lvl6:=⟨Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7,Nat.mul a.l4 B7,Nat.mul a.l5 B7⟩
def Lvl6.sh1_0 (a:Lvl6):Lvl6:=⟨0,a.l0,a.l1,a.l2,a.l3,a.l4⟩
def Lvl6.sh1_1 (a:Lvl6):Lvl6:=⟨0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1,Nat.mul a.l4 B1⟩
def Lvl6.sh1_2 (a:Lvl6):Lvl6:=⟨0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6,Nat.mul a.l4 B6⟩
def Lvl6.sh1_3 (a:Lvl6):Lvl6:=⟨0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7,Nat.mul a.l4 B7⟩
def Lvl6.sh2_0 (a:Lvl6):Lvl6:=⟨0,0,a.l0,a.l1,a.l2,a.l3⟩
def Lvl6.sh2_1 (a:Lvl6):Lvl6:=⟨0,0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1⟩
def Lvl6.sh2_2 (a:Lvl6):Lvl6:=⟨0,0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6⟩
def Lvl6.sh2_3 (a:Lvl6):Lvl6:=⟨0,0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7⟩
def Lvl6.sh3_0 (a:Lvl6):Lvl6:=⟨0,0,0,a.l0,a.l1,a.l2⟩
def Lvl6.sh3_1 (a:Lvl6):Lvl6:=⟨0,0,0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1⟩
def Lvl6.sh3_2 (a:Lvl6):Lvl6:=⟨0,0,0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6⟩
def Lvl6.sh3_3 (a:Lvl6):Lvl6:=⟨0,0,0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7⟩
abbrev lA:=Lvl6.add
abbrev lS:=Lvl6.scale
abbrev lZ:=Lvl6.zero
abbrev h10:=Lvl6.sh1_0
abbrev h11:=Lvl6.sh1_1
abbrev h12:=Lvl6.sh1_2
abbrev h21:=Lvl6.sh2_1
abbrev h22:=Lvl6.sh2_2
abbrev h23:=Lvl6.sh2_3
abbrev h33:=Lvl6.sh3_3
structure Vec17 where (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16:Lvl6)
def Vec17.zero:Vec17:=⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ⟩
structure Arr3 (α:Type) where (x0 x1 x2:α)
structure Arr6 (α:Type) where (x0 x1 x2 x3 x4 x5:α)
structure Arr7 (α:Type) where (x0 x1 x2 x3 x4 x5 x6:α)
def Arr7.get {α:Type} (a:Arr7 α):Nat->α | 0=>a.x0 | 1=>a.x1 | 2=>a.x2 | 3=>a.x3 | 4=>a.x4 | 5=>a.x5 | _=>a.x6
structure Arr21 (α:Type) where (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:α)
def Arr21.getA {α:Type} (a:Arr21 α) (a0 a1:Nat):α:=match a0,a1 with
 | 0,0=>a.x0
 | 0,1=>a.x1
 | 0,2=>a.x2
 | 0,3=>a.x3
 | 0,4=>a.x4
 | 0,5=>a.x5
 | 1,0=>a.x6
 | 1,1=>a.x7
 | 1,2=>a.x8
 | 1,3=>a.x9
 | 1,4=>a.x10
 | 2,0=>a.x11
 | 2,1=>a.x12
 | 2,2=>a.x13
 | 2,3=>a.x14
 | 3,0=>a.x15
 | 3,1=>a.x16
 | 3,2=>a.x17
 | 4,0=>a.x18
 | 4,1=>a.x19
 | 5,0=>a.x20
 | _,_=>a.x0
structure Poly4 where (c0 c1 c2 c3:Nat)
def Poly4.zero:Poly4:=⟨0,0,0,0⟩
def Poly4.beq (a b:Poly4):Bool:=Nat.beq a.c0 b.c0&&Nat.beq a.c1 b.c1&&Nat.beq a.c2 b.c2&&Nat.beq a.c3 b.c3
def Poly4.sum4 (p:Poly4):Nat:=Nat.add (Nat.add p.c0 p.c1) (Nat.add p.c2 p.c3)
def Arr21.zeroPoly:Arr21 Poly4:=⟨Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero⟩
structure Mat3 where
 nz:Bool
 (m00 m01 m02 m10 m11 m12 m20 m21 m22:Poly4)
def Mat3.zero:Mat3:=⟨false,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero⟩
def mkMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22:Poly4):Mat3:=⟨!(Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add a00.sum4 a01.sum4) a02.sum4) a10.sum4) a11.sum4) a12.sum4) a20.sum4) a21.sum4) a22.sum4) 0),a00,a01,a02,a10,a11,a12,a20,a21,a22⟩
def Mat3.beqTrans (a b:Mat3):Bool:=a.m00.beq b.m00&&a.m01.beq b.m10&&a.m02.beq b.m20&&a.m10.beq b.m01&&a.m11.beq b.m11&&a.m12.beq b.m21&&a.m20.beq b.m02&&a.m21.beq b.m12&&a.m22.beq b.m22
def Arr21.zeroMat3:Arr21 Mat3:=⟨Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero⟩
def Arr21.beqTransMat3 (a b:Arr21 Mat3):Bool:=a.x0.beqTrans b.x0&&a.x1.beqTrans b.x1&&a.x2.beqTrans b.x2&&a.x3.beqTrans b.x3&&a.x4.beqTrans b.x4&&a.x5.beqTrans b.x5&&a.x6.beqTrans b.x6&&a.x7.beqTrans b.x7&&a.x8.beqTrans b.x8&&a.x9.beqTrans b.x9&&a.x10.beqTrans b.x10&&a.x11.beqTrans b.x11&&a.x12.beqTrans b.x12&&a.x13.beqTrans b.x13&&a.x14.beqTrans b.x14&&a.x15.beqTrans b.x15&&a.x16.beqTrans b.x16&&a.x17.beqTrans b.x17&&a.x18.beqTrans b.x18&&a.x19.beqTrans b.x19&&a.x20.beqTrans b.x20
def peelRow1 (r:Nat):Nat × Nat:=if Nat.beq r 0 then (0,0) else (Nat.mod r B1,Nat.div r B1)
def peelRow2 (r:Nat):Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0) else let t:=Nat.div r B1;(Nat.mod r B1,Nat.mod t B1,Nat.div t B1)
def peelRow3 (r:Nat):Nat × Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0,0) else let t1:=Nat.div r B1;let t2:=Nat.div t1 B1;(Nat.mod r B1,Nat.mod t1 B1,Nat.mod t2 B1,Nat.div t2 B1)
def peelL1 (x:Nat):Nat × Nat × Nat:=if Nat.beq x 0 then (0,0,0) else let r0:=peelRow1 (Nat.mod x B6);(r0.1,r0.2,Nat.div x B6)
def peelL2 (x:Nat):Arr6 Nat:=if Nat.beq x 0 then ⟨0,0,0,0,0,0⟩ else let r0:=peelRow2 (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then ⟨r0.1,r0.2.1,r0.2.2,0,0,0⟩ else let r1:=peelRow1 (Nat.mod q1 B6);⟨r0.1,r0.2.1,r0.2.2,r1.1,r1.2,Nat.div q1 B6⟩
def peelL3 (x:Nat):(Nat × Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat) × Nat:=if Nat.beq x 0 then ((0,0,0,0),(0,0,0),(0,0),0) else let r0:=peelRow3 (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then (r0,(0,0,0),(0,0),0) else let r1:=peelRow2 (Nat.mod q1 B6);let q2:=Nat.div q1 B6;if Nat.beq q2 0 then (r0,r1,(0,0),0) else let r2:=peelRow1 (Nat.mod q2 B6);(r0,r1,r2,Nat.div q2 B6)
def unpack4 (v:Lvl6):Arr21 Poly4:=if v.isZero4 then Arr21.zeroPoly else let p1:=peelL1 v.l1;let p2:=peelL2 v.l2;let p3:=peelL3 v.l3;⟨⟨v.l0,p1.1,0,0⟩,⟨p1.2.1,p2.x1,0,0⟩,⟨p2.x2,p3.1.2.2.1,0,0⟩,⟨p3.1.2.2.2,0,0,0⟩,Poly4.zero,Poly4.zero,⟨p1.2.2,p2.x3,0,0⟩,⟨p2.x4,p3.2.1.2.1,0,0⟩,⟨p3.2.1.2.2,0,0,0⟩,Poly4.zero,Poly4.zero,⟨p2.x5,p3.2.2.1.1,0,0⟩,⟨p3.2.2.1.2,0,0,0⟩,Poly4.zero,Poly4.zero,⟨p3.2.2.2,0,0,0⟩,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero,Poly4.zero⟩
def stepPlain (v:Vec17):Vec17:=⟨lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16,h10 (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16),h10 (lA (lA (lA (lA v.s0 v.s3) v.s5) v.s9) v.s15),h11 (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8),h11 (lA v.s0 v.s1),h11 (lA v.s15 v.s16),h11 (lA v.s9 v.s11),h21 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8),h21 (lA (lA (lA (lA v.s9 v.s11) v.s12) v.s15) v.s16),h12 (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16),h12 (lA (lA (lA v.s0 v.s1) v.s3) v.s7),h22 (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16),h22 (lA (lA v.s9 v.s10) v.s15),h22 (lA (lA v.s1 v.s2) v.s7),h22 (lA v.s0 v.s3),h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16),h33 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)⟩
def finishFull7 (v:Vec17):Arr7 (Arr3 Lvl6):=⟨⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8) v.s15) v.s16))) (h12 (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (h12 (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (h12 (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8))) (h12 (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (h12 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (h12 (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (h12 (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (h12 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (h12 (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16)) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16))) (h12 (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (h12 (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (h12 (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))⟩,⟨lA (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16)) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (h11 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (h12 (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (h12 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (h11 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (h12 (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16))) (h23 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩⟩
def makeInit7 (brLi crL:Nat):Vec17:=match brLi,crL with
| 0,0=>⟨⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩,lZ⟩
| 0,1=>⟨lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 0,2=>⟨lZ,lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,⟨0,0,B7,0,0,0⟩⟩
| 1,0=>⟨⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩,lZ⟩
| 1,1=>⟨lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 1,2=>⟨lZ,lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 2,0=>⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩,lZ⟩
| 2,1=>⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 2,2=>⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 3,0=>⟨⟨1,0,0,0,0,0⟩,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩,lZ⟩
| 3,1=>⟨lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 3,2=>⟨lZ,lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,⟨0,0,B7,0,0,0⟩⟩
| 4,0=>⟨⟨1,0,0,0,0,0⟩,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ⟩
| 4,1=>⟨lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ⟩
| 4,2=>⟨lZ,lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ⟩
| 5,0=>⟨lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩,lZ⟩
| 5,1=>⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 5,2=>⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 6,0=>⟨⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩,lZ⟩
| 6,1=>⟨lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| 6,2=>⟨lZ,lZ,⟨1,0,0,0,0,0⟩,lZ,lZ,lZ,lZ,lZ,⟨0,B1,0,0,0,0⟩,lZ,lZ,lZ,⟨0,B6,0,0,0,0⟩,lZ,lZ,lZ,⟨0,0,B7,0,0,0⟩⟩
| _,_=>Vec17.zero
abbrev UnpFull:=Arr7 (Arr7 (Arr21 Mat3))
def unpackCell4 (a0 a1 a2:Arr3 Lvl6):Arr21 Mat3:=if a0.x0.isZero4&&a0.x1.isZero4&&a0.x2.isZero4&&a1.x0.isZero4&&a1.x1.isZero4&&a1.x2.isZero4&&a2.x0.isZero4&&a2.x1.isZero4&&a2.x2.isZero4 then Arr21.zeroMat3 else let u00:=unpack4 a0.x0;let u01:=unpack4 a0.x1;let u02:=unpack4 a0.x2;let u10:=unpack4 a1.x0;let u11:=unpack4 a1.x1;let u12:=unpack4 a1.x2;let u20:=unpack4 a2.x0;let u21:=unpack4 a2.x1;let u22:=unpack4 a2.x2;⟨mkMat3 u00.x0 u01.x0 u02.x0 u10.x0 u11.x0 u12.x0 u20.x0 u21.x0 u22.x0,mkMat3 u00.x1 u01.x1 u02.x1 u10.x1 u11.x1 u12.x1 u20.x1 u21.x1 u22.x1,mkMat3 u00.x2 u01.x2 u02.x2 u10.x2 u11.x2 u12.x2 u20.x2 u21.x2 u22.x2,mkMat3 u00.x3 u01.x3 u02.x3 u10.x3 u11.x3 u12.x3 u20.x3 u21.x3 u22.x3,Mat3.zero,Mat3.zero,mkMat3 u00.x6 u01.x6 u02.x6 u10.x6 u11.x6 u12.x6 u20.x6 u21.x6 u22.x6,mkMat3 u00.x7 u01.x7 u02.x7 u10.x7 u11.x7 u12.x7 u20.x7 u21.x7 u22.x7,mkMat3 u00.x8 u01.x8 u02.x8 u10.x8 u11.x8 u12.x8 u20.x8 u21.x8 u22.x8,Mat3.zero,Mat3.zero,mkMat3 u00.x11 u01.x11 u02.x11 u10.x11 u11.x11 u12.x11 u20.x11 u21.x11 u22.x11,mkMat3 u00.x12 u01.x12 u02.x12 u10.x12 u11.x12 u12.x12 u20.x12 u21.x12 u22.x12,Mat3.zero,Mat3.zero,mkMat3 u00.x15 u01.x15 u02.x15 u10.x15 u11.x15 u12.x15 u20.x15 u21.x15 u22.x15,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero⟩
def isPalindromicFull (t:UnpFull):Bool:=((t.get 0).get 0).beqTransMat3 ((t.get 0).get 0)&&((t.get 0).get 1).beqTransMat3 ((t.get 1).get 0)&&((t.get 0).get 2).beqTransMat3 ((t.get 2).get 0)&&((t.get 0).get 3).beqTransMat3 ((t.get 3).get 0)&&((t.get 0).get 4).beqTransMat3 ((t.get 4).get 0)&&((t.get 0).get 5).beqTransMat3 ((t.get 5).get 0)&&((t.get 0).get 6).beqTransMat3 ((t.get 6).get 0)&&((t.get 1).get 1).beqTransMat3 ((t.get 1).get 1)&&((t.get 1).get 2).beqTransMat3 ((t.get 2).get 1)&&((t.get 1).get 3).beqTransMat3 ((t.get 3).get 1)&&((t.get 1).get 4).beqTransMat3 ((t.get 4).get 1)&&((t.get 1).get 5).beqTransMat3 ((t.get 5).get 1)&&((t.get 1).get 6).beqTransMat3 ((t.get 6).get 1)&&((t.get 2).get 2).beqTransMat3 ((t.get 2).get 2)&&((t.get 2).get 3).beqTransMat3 ((t.get 3).get 2)&&((t.get 2).get 4).beqTransMat3 ((t.get 4).get 2)&&((t.get 2).get 5).beqTransMat3 ((t.get 5).get 2)&&((t.get 2).get 6).beqTransMat3 ((t.get 6).get 2)&&((t.get 3).get 3).beqTransMat3 ((t.get 3).get 3)&&((t.get 3).get 4).beqTransMat3 ((t.get 4).get 3)&&((t.get 3).get 5).beqTransMat3 ((t.get 5).get 3)&&((t.get 3).get 6).beqTransMat3 ((t.get 6).get 3)&&((t.get 4).get 4).beqTransMat3 ((t.get 4).get 4)&&((t.get 4).get 5).beqTransMat3 ((t.get 5).get 4)&&((t.get 4).get 6).beqTransMat3 ((t.get 6).get 4)&&((t.get 5).get 5).beqTransMat3 ((t.get 5).get 5)&&((t.get 5).get 6).beqTransMat3 ((t.get 6).get 5)&&((t.get 6).get 6).beqTransMat3 ((t.get 6).get 6)
structure RowState where (vp:Vec17)
def initRowState (brLi crL:Nat):RowState:=⟨stepPlain (makeInit7 brLi crL)⟩
def stepRowState (st:RowState):RowState:=⟨stepPlain st.vp⟩
abbrev AllState:=Arr7 (Arr3 RowState)
def initAll:AllState:=⟨⟨initRowState 0 0,initRowState 0 1,initRowState 0 2⟩,⟨initRowState 1 0,initRowState 1 1,initRowState 1 2⟩,⟨initRowState 2 0,initRowState 2 1,initRowState 2 2⟩,⟨initRowState 3 0,initRowState 3 1,initRowState 3 2⟩,⟨initRowState 4 0,initRowState 4 1,initRowState 4 2⟩,⟨initRowState 5 0,initRowState 5 1,initRowState 5 2⟩,⟨initRowState 6 0,initRowState 6 1,initRowState 6 2⟩⟩
def stepAll (a:AllState):AllState:=⟨⟨stepRowState a.x0.x0,stepRowState a.x0.x1,stepRowState a.x0.x2⟩,⟨stepRowState a.x1.x0,stepRowState a.x1.x1,stepRowState a.x1.x2⟩,⟨stepRowState a.x2.x0,stepRowState a.x2.x1,stepRowState a.x2.x2⟩,⟨stepRowState a.x3.x0,stepRowState a.x3.x1,stepRowState a.x3.x2⟩,⟨stepRowState a.x4.x0,stepRowState a.x4.x1,stepRowState a.x4.x2⟩,⟨stepRowState a.x5.x0,stepRowState a.x5.x1,stepRowState a.x5.x2⟩,⟨stepRowState a.x6.x0,stepRowState a.x6.x1,stepRowState a.x6.x2⟩⟩
def buildUnpFull4 (a:AllState) (sel:RowState->Arr7 (Arr3 Lvl6)):UnpFull:=let row:=fun (r:Arr3 RowState)=>let f0:=sel r.x0;let f1:=sel r.x1;let f2:=sel r.x2;⟨unpackCell4 f0.x0 f1.x0 f2.x0,unpackCell4 f0.x1 f1.x1 f2.x1,unpackCell4 f0.x2 f1.x2 f2.x2,unpackCell4 f0.x3 f1.x3 f2.x3,unpackCell4 f0.x4 f1.x4 f2.x4,unpackCell4 f0.x5 f1.x5 f2.x5,unpackCell4 f0.x6 f1.x6 f2.x6⟩;⟨row a.x0,row a.x1,row a.x2,row a.x3,row a.x4,row a.x5,row a.x6⟩
def foldN1:Nat->Nat->(Nat->Nat->Nat)->Nat | 0,acc,_=>acc | k+1,acc,f=>foldN1 k (f k acc) f
structure PairSum where (s00 s01 i1 i2 j1 j2 k1 k2 l1 l2:Nat)
def PairSum.zero:PairSum:=⟨0,0,0,0,0,0,0,0,0,0⟩
def PairSum.add (a b:PairSum):PairSum:=⟨Nat.add a.s00 b.s00,Nat.add a.s01 b.s01,Nat.add a.i1 b.i1,Nat.add a.i2 b.i2,Nat.add a.j1 b.j1,Nat.add a.j2 b.j2,Nat.add a.k1 b.k1,Nat.add a.k2 b.k2,Nat.add a.l1 b.l1,Nat.add a.l2 b.l2⟩
def foldPS:Nat->PairSum->(Nat->PairSum->PairSum)->PairSum | 0,acc,_=>acc | k+1,acc,f=>foldPS k (f k acc) f
def sumTB (aT aB:Arr21 Mat3) (dt0p dt1p u:Nat):PairSum:=foldPS (Nat.add u 1) PairSum.zero fun t0 acc=>let t1:=Nat.sub u t0;let b0p:=Nat.add t0 dt0p;let b1p:=Nat.add t1 dt1p;if Nat.ble b0p 4||Nat.ble 11 b0p||Nat.ble b1p 4||Nat.ble 11 b1p then acc else let b0:=Nat.sub b0p 5;let b1:=Nat.sub b1p 5;if Nat.ble 6 (Nat.add b0 b1) then acc else let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0;if !mt.nz||!mb.nz then acc else let t00:=mt.m00;let b00:=mb.m00;PairSum.add acc ⟨Nat.mul t00.c0 b00.c0,Nat.add (Nat.mul t00.c1 b00.c0) (Nat.mul t00.c0 b00.c1),Nat.mul mt.m10.c0 b00.c0,Nat.mul mt.m20.c0 b00.c0,Nat.mul mt.m01.c0 b00.c0,Nat.mul mt.m02.c0 b00.c0,Nat.mul t00.c0 mb.m01.c0,Nat.mul t00.c0 mb.m02.c0,Nat.mul t00.c0 mb.m10.c0,Nat.mul t00.c0 mb.m20.c0⟩
def sumLR (aL aR:Arr21 Mat3) (dl0p dl1p v:Nat):PairSum:=foldPS (Nat.add v 1) PairSum.zero fun l0 acc=>let l1:=Nat.sub v l0;let r0p:=Nat.add l0 dl0p;let r1p:=Nat.add l1 dl1p;if Nat.ble r0p 4||Nat.ble 11 r0p||Nat.ble r1p 4||Nat.ble 11 r1p then acc else let r0:=Nat.sub r0p 5;let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then acc else let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0;if !ml.nz||!mr.nz then acc else let l00:=ml.m00;let r00:=mr.m00;PairSum.add acc ⟨Nat.mul l00.c0 r00.c0,Nat.add (Nat.mul l00.c1 r00.c0) (Nat.mul l00.c0 r00.c1),Nat.mul ml.m10.c0 r00.c0,Nat.mul ml.m20.c0 r00.c0,Nat.mul l00.c0 mr.m10.c0,Nat.mul l00.c0 mr.m20.c0,Nat.mul l00.c0 mr.m01.c0,Nat.mul l00.c0 mr.m02.c0,Nat.mul ml.m01.c0 r00.c0,Nat.mul ml.m02.c0 r00.c0⟩
def pairDot1 (tb lr:PairSum):Nat × Nat:=(Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul tb.s01 lr.s00) (Nat.mul tb.s00 lr.s01)) (Nat.mul tb.i2 lr.i1)) (Nat.mul tb.i1 lr.i2)) (Nat.mul tb.j2 lr.j1)) (Nat.mul tb.j1 lr.j2)) (Nat.mul tb.k2 lr.k1)) (Nat.mul tb.k1 lr.k2)) (Nat.mul tb.l2 lr.l1)) (Nat.mul tb.l1 lr.l2),Nat.add (Nat.add (Nat.add (Nat.mul tb.i2 lr.i2) (Nat.mul tb.j2 lr.j2)) (Nat.mul tb.k2 lr.k2)) (Nat.mul tb.l2 lr.l2))
structure CornerIE where
 pos:Bool
 (mult cs00 dt0p dt1p dl0p dl1p brTL brTR brBL brBR brLT brLB brRT brRB:Nat)
def cBit (mask idx:Nat):Nat:=Nat.mod (Nat.div mask (2 ^ idx)) 2
def cGrid (mask r c:Nat):Nat:=cBit mask (Nat.add (Nat.mul 4 r) c)
def cSum2 (mask i j:Nat):Nat:=Nat.add (Nat.add (cGrid mask i j) (cGrid mask i (Nat.add j 1))) (Nat.add (cGrid mask (Nat.add i 1) j) (cGrid mask (Nat.add i 1) (Nat.add j 1)))
def isValidCornerMask (mask:Nat):Bool:=let c00:=cGrid mask 0 0;let c01:=cGrid mask 0 1;let c02:=cGrid mask 0 2;let c03:=cGrid mask 0 3;let c10:=cGrid mask 1 0;let c13:=cGrid mask 1 3;let c20:=cGrid mask 2 0;let c23:=cGrid mask 2 3;let c30:=cGrid mask 3 0;let c31:=cGrid mask 3 1;let c32:=cGrid mask 3 2;let c33:=cGrid mask 3 3;let s00:=cSum2 mask 0 0;let s01:=cSum2 mask 0 1;let s02:=cSum2 mask 0 2;let s10:=cSum2 mask 1 0;let s11:=cSum2 mask 1 1;let s12:=cSum2 mask 1 2;let s20:=cSum2 mask 2 0;let s21:=cSum2 mask 2 1;let s22:=cSum2 mask 2 2;(Nat.beq c00 c01||Nat.beq c00 c10)&&(Nat.beq c03 c02||Nat.beq c03 c13)&&(Nat.beq c30 c31||Nat.beq c30 c20)&&(Nat.beq c33 c32||Nat.beq c33 c23)&&Nat.beq (Nat.add s11 s00) (Nat.add s10 s01)&&Nat.beq (Nat.add s12 s00) (Nat.add s10 s02)&&Nat.beq (Nat.add s21 s00) (Nat.add s20 s01)&&Nat.beq (Nat.add s22 s00) (Nat.add s20 s02)&&Nat.ble s00 5
def br7Code (b0 b1 req0 req1:Nat):Nat:=match b0,b1,req0,req1 with
 | 0,0,0,0=>0
 | 1,0,0,0=>1
 | 1,0,1,0=>2
 | 0,1,0,0=>3
 | 0,1,1,0=>4
 | 0,1,0,1=>5
 | 1,1,0,0=>6
 | _,_,_,_=>0
def beqBool (a b:Bool):Bool:=match a,b with | true,true=>true | false,false=>true | _,_=>false
def expandCornerOne (mask mult:Nat):List CornerIE:=let c00:=cGrid mask 0 0;let c01:=cGrid mask 0 1;let c02:=cGrid mask 0 2;let c03:=cGrid mask 0 3;let c10:=cGrid mask 1 0;let c11:=cGrid mask 1 1;let c12:=cGrid mask 1 2;let c13:=cGrid mask 1 3;let c20:=cGrid mask 2 0;let c21:=cGrid mask 2 1;let c22:=cGrid mask 2 2;let c23:=cGrid mask 2 3;let c30:=cGrid mask 3 0;let c31:=cGrid mask 3 1;let c32:=cGrid mask 3 2;let c33:=cGrid mask 3 3;let s00:=cSum2 mask 0 0;let s01:=cSum2 mask 0 1;let s02:=cSum2 mask 0 2;let s10:=cSum2 mask 1 0;let s20:=cSum2 mask 2 0;let dt0p:=Nat.sub (Nat.add 5 s00) s10;let dt1p:=Nat.sub (Nat.add 5 s10) s20;let dl0p:=Nat.sub (Nat.add 5 s00) s01;let dl1p:=Nat.sub (Nat.add 5 s01) s02;let ne:=fun v n1 n2=>if !Nat.beq v n1&&!Nat.beq v n2 then 1 else 0;let ne1:=fun v n1 n2=>Nat.beq v 1&&Nat.beq n1 0&&Nat.beq n2 0;let rTL0:=ne c01 c00 c11;let rTR0:=ne c02 c03 c12;let rBL0:=ne c31 c30 c21;let rBR0:=ne c32 c33 c22;let rLT0:=ne c10 c00 c11;let rLB0:=ne c20 c30 c21;let rRT0:=ne c13 c03 c12;let rRB0:=ne c23 c33 c22;let oTL:=if ne1 c11 c01 c10 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oTR:=if ne1 c12 c02 c13 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oBL:=if ne1 c21 c31 c20 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oBR:=if ne1 c22 c32 c23 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];oTL.flatMap fun (s1,tL1,lT1)=>oTR.flatMap fun (s2,tR1,rT1)=>oBL.flatMap fun (s3,bL1,lB1)=>oBR.map fun (s4,bR1,rB1)=>⟨beqBool (beqBool s1 s2) (beqBool s3 s4),mult,s00,dt0p,dt1p,dl0p,dl1p,br7Code c01 c11 rTL0 tL1,br7Code c02 c12 rTR0 tR1,br7Code c31 c21 rBL0 bL1,br7Code c32 c22 rBR0 bR1,br7Code c10 c11 rLT0 lT1,br7Code c20 c21 rLB0 lB1,br7Code c13 c12 rRT0 rT1,br7Code c23 c22 rRB0 rB1⟩
def validCornerMasks:List Nat:=[0,15,80,85,95,160,170,175,240,255,337,427,497,507,514,519,599,674,771,851,931,1011,1028,1038,1108,1198,1280,1295,1360,1365,1375,1440,1450,1455,1520,1535,1542,1794,1799,1879,1954,2141,2216,2296,2301,2553,2560,2575,2640,2645,2655,2720,2730,2735,2800,2815,2897,2987,3057,3067,3084,3164,3244,3324,3421,3496,3576,3581,3588,3598,3668,3758,3840,3855,3920,3925,3935,4000,4010,4015,4080,4095,4369,4529,4539,4883,5043,5392,5397,5407,5552,5567,5911,6585,6929,7089,7099,7453,7608,7613,7952,7957,7967,8112,8127,8224,8239,8304,8309,8319,8738,8743,8823,9252,9262,9332,9766,10365,10784,10799,10864,10869,10879,11308,11388,11812,11822,11892,12336,12341,12351,12593,12855,13107,13364,13616,13621,13631,14135,14397,14896,14901,14911,15153,15420,15677,15924,16176,16181,16191,16448,16463,16608,16618,16623,16875,16962,16967,17122,17219,17379,17476,17486,17646,17728,17743,17888,17898,17903,17990,18242,18247,18402,20817,20907,20977,20987,21251,21331,21411,21491,21760,21775,21840,21845,21855,21920,21930,21935,22000,22015,22274,22279,22359,22434,24672,24687,25186,25191,25700,25710,26214,28704,28719,28784,28789,28799,29041,29218,29223,29303,29475,29555,29732,29742,29812,29984,29999,30064,30069,30079,30246,30498,30503,30583,34952,35032,35037,35289,35456,35466,35471,35536,35551,35723,35793,35803,35980,36060,36232,36312,36317,36494,36736,36746,36751,36816,36831,39321,39825,39835,40344,40349,40848,40863,43101,43176,43256,43261,43520,43535,43600,43605,43615,43680,43690,43695,43760,43775,44044,44124,44204,44284,44548,44558,44628,44718,47133,47288,47293,47545,47632,47637,47647,47792,47807,47889,48049,48059,48156,48316,48413,48568,48573,48660,48912,48917,48927,49072,49087,49344,49354,49359,49611,49858,50115,50382,50624,50634,50639,51138,51400,51904,51914,51919,52171,52428,52680,52942,53184,53194,53199,53643,53713,53723,54147,54227,54656,54666,54671,54736,54751,55170,55769,56203,56273,56283,56712,56792,56797,57216,57226,57231,57296,57311,57408,57423,57568,57578,57583,57922,57927,58082,58436,58446,58606,58950,59624,59968,59983,60128,60138,60143,60492,60652,60996,61006,61166,61440,61455,61520,61525,61535,61600,61610,61615,61680,61695,61777,61867,61937,61947,61954,61959,62039,62114,62211,62291,62371,62451,62468,62478,62548,62638,62720,62735,62800,62805,62815,62880,62890,62895,62960,62975,62982,63234,63239,63319,63394,63581,63656,63736,63741,63993,64000,64015,64080,64085,64095,64160,64170,64175,64240,64255,64337,64427,64497,64507,64524,64604,64684,64764,64861,64936,65016,65021,65028,65038,65108,65198,65280,65295,65360,65365,65375,65440,65450,65455,65520,65535]
def d4CornerMasks:List (Nat × Nat):=[(0,1),(15,4),(80,8),(85,8),(95,8),(240,4),(255,4),(337,8),(427,8),(497,8),(507,8),(599,8),(674,8),(931,8),(1011,8),(1295,8),(1360,4),(1365,8),(1375,8),(1440,4),(1450,8),(1455,8),(1520,8),(1535,8),(1879,4),(1954,8),(2553,4),(2897,8),(2987,8),(3057,8),(3067,8),(3855,4),(3925,8),(3935,8),(4080,2),(4095,4),(4529,8),(4539,8),(5043,8),(5407,4),(5567,8),(6585,8),(7089,4),(7099,8),(7453,8),(7608,4),(7613,8),(7957,8),(7967,8),(8127,8),(10365,8),(10869,8),(10879,8),(11892,2),(14397,8),(14911,8),(15420,4),(15677,8),(16191,8),(39321,2),(39835,8),(40863,4),(47133,2),(47293,8),(47807,8),(48059,4),(48573,4),(49087,8),(65535,1)]
def cornersD4:List CornerIE:=d4CornerMasks.flatMap fun p=>expandCornerOne p.1 p.2
def cornersD4C2:List CornerIE:=cornersD4.filter fun c=>Nat.ble c.cs00 3
def cornersD4C3:List CornerIE:=cornersD4.filter fun c=>Nat.ble c.cs00 2
def combine4C2 (cs:List CornerIE) (tbT tbB tbL tbR:UnpFull):Int:=let res:=cs.foldl (fun (acc:Nat × Nat) c=>let remMax:=Nat.sub 3 c.cs00;let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR;let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB;let tb0:=sumTB aT aB c.dt0p c.dt1p 0;let lr0:=sumLR aL aR c.dl0p c.dl1p 0;let (p,n):=match remMax with | 0=>(Nat.mul tb0.s00 lr0.s00,0) | 1=>let tb1:=sumTB aT aB c.dt0p c.dt1p 1;let lr1:=sumLR aL aR c.dl0p c.dl1p 1;let p0:=Nat.add (Nat.mul tb0.s00 lr1.s00) (Nat.mul tb1.s00 lr0.s00);let d0:=pairDot1 tb0 lr0;(Nat.add p0 d0.1,d0.2) | 2=>let tb1:=sumTB aT aB c.dt0p c.dt1p 1;let tb2:=sumTB aT aB c.dt0p c.dt1p 2;let lr1:=sumLR aL aR c.dl0p c.dl1p 1;let lr2:=sumLR aL aR c.dl0p c.dl1p 2;let p0:=Nat.add (Nat.add (Nat.mul tb0.s00 lr2.s00) (Nat.mul tb1.s00 lr1.s00)) (Nat.mul tb2.s00 lr0.s00);let d0:=pairDot1 tb0 lr1;let d1:=pairDot1 tb1 lr0;(Nat.add (Nat.add p0 d0.1) d1.1,Nat.add d0.2 d1.2) | _=>let tb1:=sumTB aT aB c.dt0p c.dt1p 1;let tb2:=sumTB aT aB c.dt0p c.dt1p 2;let tb3:=sumTB aT aB c.dt0p c.dt1p 3;let lr1:=sumLR aL aR c.dl0p c.dl1p 1;let lr2:=sumLR aL aR c.dl0p c.dl1p 2;let lr3:=sumLR aL aR c.dl0p c.dl1p 3;let p0:=Nat.add (Nat.add (Nat.mul tb0.s00 lr3.s00) (Nat.mul tb1.s00 lr2.s00)) (Nat.add (Nat.mul tb2.s00 lr1.s00) (Nat.mul tb3.s00 lr0.s00));let d0:=pairDot1 tb0 lr2;let d1:=pairDot1 tb1 lr1;let d2:=pairDot1 tb2 lr0;(Nat.add (Nat.add (Nat.add p0 d0.1) d1.1) d2.1,Nat.add (Nat.add d0.2 d1.2) d2.2);let sp:=Nat.mul c.mult p;let sn:=Nat.mul c.mult n;if c.pos then (Nat.add acc.1 sp,Nat.add acc.2 sn) else (Nat.add acc.1 sn,Nat.add acc.2 sp)) (0,0);Int.ofNat res.1-Int.ofNat res.2
def sumLR0 (aL aR:Arr21 Mat3) (dl0p dl1p v:Nat):Nat:=foldN1 (Nat.add v 1) 0 fun l0 acc=>let l1:=Nat.sub v l0;let r0p:=Nat.add l0 dl0p;let r1p:=Nat.add l1 dl1p;if Nat.ble r0p 4||Nat.ble 11 r0p||Nat.ble r1p 4||Nat.ble 11 r1p then acc else let r0:=Nat.sub r0p 5;let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then acc else Nat.add acc (Nat.mul (aL.getA l0 l1).m00.c0 (aR.getA r1 r0).m00.c0)
def combine4K3 (cs:List CornerIE) (tp:UnpFull):Int:=let res:=cs.foldl (fun (acc:Nat × Nat) c=>let remMax:=Nat.sub 2 c.cs00;let aT:=(tp.get c.brTL).get c.brTR;let aB:=(tp.get c.brBL).get c.brBR;let aL:=(tp.get c.brLT).get c.brLB;let aR:=(tp.get c.brRT).get c.brRB;let tb0:=sumLR0 aT aB c.dt0p c.dt1p 0;let lr0:=sumLR0 aL aR c.dl0p c.dl1p 0;let sub:=match remMax with | 0=>Nat.mul tb0 lr0 | 1=>Nat.add (Nat.mul tb0 (sumLR0 aL aR c.dl0p c.dl1p 1)) (Nat.mul (sumLR0 aT aB c.dt0p c.dt1p 1) lr0) | _=>Nat.add (Nat.add (Nat.mul tb0 (sumLR0 aL aR c.dl0p c.dl1p 2)) (Nat.mul (sumLR0 aT aB c.dt0p c.dt1p 1) (sumLR0 aL aR c.dl0p c.dl1p 1))) (Nat.mul (sumLR0 aT aB c.dt0p c.dt1p 2) lr0);let sp:=Nat.mul c.mult sub;if c.pos then (Nat.add acc.1 sp,acc.2) else (acc.1,Nat.add acc.2 sp)) (0,0);Int.ofNat res.1-Int.ofNat res.2
def stepN:Nat->AllState->AllState | 0,a=>a | k+1,a=>stepN k (stepAll a)
def rowBits:Nat->Nat × Nat × Nat × Nat | 0=>(0,0,0,0) | 1=>(1,0,0,0) | 2=>(0,1,0,0) | 3=>(1,1,0,0) | 4=>(0,0,1,0) | 5=>(1,0,1,0) | 6=>(0,1,1,0) | 7=>(1,1,1,0) | 8=>(0,0,0,1) | 9=>(1,0,0,1) | 10=>(0,1,0,1) | 11=>(1,1,0,1) | 12=>(0,0,1,1) | 13=>(1,0,1,1) | 14=>(0,1,1,1) | _=>(1,1,1,1)
def rowSum2 (a b:Nat × Nat × Nat × Nat):Nat × Nat × Nat:=(Nat.add (Nat.add a.1 a.2.1) (Nat.add b.1 b.2.1),Nat.add (Nat.add a.2.1 a.2.2.1) (Nat.add b.2.1 b.2.2.1),Nat.add (Nat.add a.2.2.1 a.2.2.2) (Nat.add b.2.2.1 b.2.2.2))
def okBot (r3 r2:Nat):Bool:=let a:=rowBits r3;let b:=rowBits r2;(Nat.beq a.1 a.2.1||Nat.beq a.1 b.1)&&(Nat.beq a.2.2.2 a.2.2.1||Nat.beq a.2.2.2 b.2.2.2)
def okMid (r3 r2 r1:Nat):Bool:=let s2:=rowSum2 (rowBits r2) (rowBits r3);let s1:=rowSum2 (rowBits r1) (rowBits r2);Nat.beq (Nat.add s1.2.1 s2.1) (Nat.add s1.1 s2.2.1)&&Nat.beq (Nat.add s1.2.2 s2.1) (Nat.add s1.1 s2.2.2)
def okTop (r3 r2 r1 r0:Nat):Bool:=let a:=rowBits r0;let b:=rowBits r1;let s0:=rowSum2 a b;let s1:=rowSum2 b (rowBits r2);let s2:=rowSum2 (rowBits r2) (rowBits r3);(Nat.beq a.1 a.2.1||Nat.beq a.1 b.1)&&(Nat.beq a.2.2.2 a.2.2.1||Nat.beq a.2.2.2 b.2.2.2)&&Nat.beq (Nat.add s1.2.1 s0.1) (Nat.add s1.1 s0.2.1)&&Nat.beq (Nat.add s1.2.2 s0.1) (Nat.add s1.1 s0.2.2)&&Nat.beq (Nat.add s2.2.1 s0.1) (Nat.add s2.1 s0.2.1)&&Nat.beq (Nat.add s2.2.2 s0.1) (Nat.add s2.1 s0.2.2)&&Nat.ble s0.1 5
def genValidMasks:List Nat:=(List.range 16).flatMap fun r3=>(List.range 16).flatMap fun r2=>if okBot r3 r2 then (List.range 16).flatMap fun r1=>if okMid r3 r2 r1 then ((List.range 16).filter fun r0=>okTop r3 r2 r1 r0).map fun r0=>16*(16*(16*r3+r2)+r1)+r0 else [] else []
theorem chkValidMasks:genValidMasks=validCornerMasks:=by decide +kernel
def evalK2a3 (m:Nat) (a:AllState):Int × Bool:=let tp:=buildUnpFull4 a (fun r=>finishFull7 r.vp);let numDom:Int:=2*Int.ofNat (m-2)*Int.ofNat (m-3);let numTrom:Int:=2*Int.ofNat (m-2)*Int.ofNat (m-4)+4*Int.ofNat (m-3)*Int.ofNat (m-3);(numDom*combine4C2 cornersD4C2 tp tp tp tp+numTrom*combine4K3 cornersD4C3 tp,isPalindromicFull tp)
def evalSweepK2a3 (m:Nat):Nat->AllState->List (Int × Bool) | 0,_=>[] | k+1,a=>evalK2a3 m a :: evalSweepK2a3 (m+1) k (stepAll a)
theorem test_k2a3_m4to6:evalSweepK2a3 4 3 (stepN 1 initAll)=[(3328,true),(16604,true),(48016,true)]:=by decide +kernel
theorem test_k2a3_m7to9:evalSweepK2a3 7 3 (stepN 4 initAll)=[(108316,true),(210656,true),(370588,true)]:=by decide +kernel
theorem test_k2a3_m10to12:evalSweepK2a3 10 3 (stepN 7 initAll)=[(606064,true),(937436,true),(1387456,true)]:=by decide +kernel
theorem test_k2a3_m13to15:evalSweepK2a3 13 3 (stepN 10 initAll)=[(1981276,true),(2746448,true),(3712924,true)]:=by decide +kernel
def AdjRect {h w:ℕ} (p q:Fin h × Fin w):Prop:=(p.1=q.1∧(p.2.val+1=q.2.val∨q.2.val+1=p.2.val))∨(p.2=q.2∧(p.1.val+1=q.1.val∨q.1.val+1=p.1.val))
def NeighborRect {h w:ℕ} (x:Fin h->Fin w->Bool):Prop:=∀ p:Fin h × Fin w,∃ q:Fin h × Fin w,AdjRect p q∧x q.1 q.2=x p.1 p.2
def blockSet {m:ℕ} (a b:Fin 3) (x:Fin (m+4)->Fin (m+4)->Bool):Finset (Fin (m+4) × Fin (m+4)):=univ.filter fun p=>a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧x p.1 p.2=true
def coreTrueSet {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool):Finset (Fin (m+4) × Fin (m+4)):=univ.filter fun p=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧x p.1 p.2=true
def coreSum {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool):ℕ:=(coreTrueSet x).card
def encodeRow (r:ℕ) (f:ℕ->ℕ):ℕ:=∑ a1∈range (r+1),f a1*B1 ^ a1
def encodePolyK (k:ℕ) (f:ℕ->ℕ->ℕ->ℕ):ℕ:=∑ a0∈range (k+1),encodeRow (k-a0) (fun a1=>f a0 a1 (k-a0-a1))*B6 ^ a0
def encodeLvl6 (f:ℕ->ℕ->ℕ->ℕ):Lvl6:=⟨encodePolyK 0 f,encodePolyK 1 f,encodePolyK 2 f,encodePolyK 3 f,encodePolyK 4 f,encodePolyK 5 f⟩
def Poly4.getC (p:Poly4):ℕ->ℕ
 | 0=>p.c0 | 1=>p.c1 | 2=>p.c2 | 3=>p.c3 | _=>0
def Mat3.getM (m:Mat3) (i j:Fin 3):Poly4:=match i.val,j.val with
 | 0,0=>m.m00 | 0,1=>m.m01 | 0,2=>m.m02
 | 1,0=>m.m10 | 1,1=>m.m11 | 1,2=>m.m12
 | 2,0=>m.m20 | 2,1=>m.m21 | _,_=>m.m22
lemma B1_pos:0< B1:=by decide
lemma B6_eq:B6=B1 ^ 6:=by decide
lemma B7_eq:B7=B6*B1:=by decide
lemma B6_pos:0< B6:=by decide
lemma mod_base {a B:ℕ} (ha:a< B) (q:ℕ) :
   Nat.mod (a+q*B) B=a:=by
 change (a+q*B) % B=a;rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
lemma nat_add_eq (a b:ℕ):Nat.add a b=a+b:=rfl
lemma div_base {a B:ℕ} (hB:0< B) (ha:a< B) (q:ℕ) :
   Nat.div (a+q*B) B=q:=by
 change (a+q*B) / B=q;rw [Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt ha,Nat.zero_add]
lemma add_mul_eq_zero {a q B:ℕ} (hB:0< B) (h:a+q*B=0):a=0∧q=0:=by
 have ha:a=0:=by omega
 have hqB:q*B=0:=by omega
 exact ⟨ha,(Nat.mul_eq_zero.mp hqB).resolve_right (Nat.ne_of_gt hB)⟩
lemma encodeRow_lt:∀ (r:ℕ) (f:ℕ->ℕ),(∀ a ≤ r,f a< B1)->encodeRow r f< B1 ^ (r+1)
 | 0,f,hf=>by
     unfold encodeRow;simp only [Nat.zero_add,range_one,sum_singleton,pow_zero,mul_one,pow_one];exact hf 0 le_rfl
 | r+1,f,hf=>by
     unfold encodeRow;rw [sum_range_succ];have ih:=encodeRow_lt r f (fun a ha=>hf a (by omega));have hr:f (r+1)+1≤ B1:=hf (r+1) le_rfl;have hpow:B1 ^ (r+1+1)=B1*B1 ^ (r+1):=by rw [pow_succ']
     unfold encodeRow at ih
     calc ∑ x∈range (r+1),f x*B1 ^ x+f (r+1)*B1 ^ (r+1)
        < B1 ^ (r+1)+f (r+1)*B1 ^ (r+1):=by omega
       _=(f (r+1)+1)*B1 ^ (r+1):=by ring
       _≤ B1*B1 ^ (r+1):=Nat.mul_le_mul_right _ hr
       _=B1 ^ (r+1+1):=hpow.symm
lemma encodeRow_lt_B6 {r:ℕ} (hr:r≤ 5) {f:ℕ->ℕ} (hf:∀ a ≤ r,f a< B1) :
   encodeRow r f< B6:=by
 rw [B6_eq];exact lt_of_lt_of_le (encodeRow_lt r f hf) (Nat.pow_le_pow_right (by decide) (by omega))
lemma encodeRow_eq_zero_iff (r:ℕ) (f:ℕ->ℕ) :
   encodeRow r f=0↔∀ a ≤ r,f a=0:=by
 unfold encodeRow;rw [sum_eq_zero_iff];constructor
 . intro h a ha
   have h0:=h a (mem_range.mpr (by omega));exact (Nat.mul_eq_zero.mp h0).resolve_right (pow_ne_zero a (by decide))
 . intro h a ha
   rw [h a (by have:=mem_range.mp ha;omega),zero_mul]
lemma encodePolyK_eq_zero_iff (k:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   encodePolyK k f=0↔∀ a0 a1,a0+a1≤ k->f a0 a1 (k-a0-a1)=0:=by
 unfold encodePolyK;rw [sum_eq_zero_iff];constructor
 . intro h a0 a1 hle
   have h0:=h a0 (mem_range.mpr (by omega));have hr:encodeRow (k-a0) (fun a1=>f a0 a1 (k-a0-a1))=0:=(Nat.mul_eq_zero.mp h0).resolve_right (pow_ne_zero a0 (by decide));exact (encodeRow_eq_zero_iff _ _).mp hr a1 (by omega)
 . intro h a0 ha0
   have ha0':a0≤ k:=by have:=mem_range.mp ha0;omega
   have hr:encodeRow (k-a0) (fun a1=>f a0 a1 (k-a0-a1))=0:=(encodeRow_eq_zero_iff _ _).mpr (fun a1 ha1=>h a0 a1 (by omega));rw [hr,zero_mul]
lemma peelRow1_eq {c0 c1:ℕ} (h0:c0< B1) :
   peelRow1 (c0+c1*B1)=(c0,c1):=by
 unfold peelRow1
 by_cases hz:Nat.beq (c0+c1*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases add_mul_eq_zero B1_pos hz with ⟨hc0,hc1⟩;rw [hc0,hc1]
 . rw [if_neg hz,mod_base h0,div_base B1_pos h0]
lemma peelRow2_eq {c0 c1 c2:ℕ} (h0:c0< B1) (h1:c1< B1) :
   peelRow2 (c0+(c1+c2*B1)*B1)=(c0,c1,c2):=by
 unfold peelRow2
 by_cases hz:Nat.beq (c0+(c1+c2*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases add_mul_eq_zero B1_pos hz with ⟨hc0,hq⟩;rcases add_mul_eq_zero B1_pos hq with ⟨hc1,hc2⟩;rw [hc0,hc1,hc2]
 . rw [if_neg hz];dsimp only
   rw [mod_base h0,div_base B1_pos h0,mod_base h1,div_base B1_pos h1]
lemma peelRow3_eq {c0 c1 c2 c3:ℕ} (h0:c0< B1) (h1:c1< B1) (h2:c2< B1) :
   peelRow3 (c0+(c1+(c2+c3*B1)*B1)*B1)=(c0,c1,c2,c3):=by
 unfold peelRow3
 by_cases hz:Nat.beq (c0+(c1+(c2+c3*B1)*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases add_mul_eq_zero B1_pos hz with ⟨hc0,hq1⟩;rcases add_mul_eq_zero B1_pos hq1 with ⟨hc1,hq2⟩;rcases add_mul_eq_zero B1_pos hq2 with ⟨hc2,hc3⟩;rw [hc0,hc1,hc2,hc3]
 . rw [if_neg hz];dsimp only
   rw [mod_base h0,div_base B1_pos h0,mod_base h1,div_base B1_pos h1,mod_base h2,div_base B1_pos h2]
lemma encodeRow_horner0 (f:ℕ->ℕ):encodeRow 0 f=f 0:=by
 unfold encodeRow;simp
lemma encodeRow_horner1 (f:ℕ->ℕ):encodeRow 1 f=f 0+f 1*B1:=by
 unfold encodeRow;simp [sum_range_succ]
lemma encodeRow_horner2 (f:ℕ->ℕ):encodeRow 2 f=f 0+(f 1+f 2*B1)*B1:=by
 unfold encodeRow;simp [sum_range_succ];ring
lemma encodeRow_horner3 (f:ℕ->ℕ):encodeRow 3 f=f 0+(f 1+(f 2+f 3*B1)*B1)*B1:=by
 unfold encodeRow;simp [sum_range_succ];ring
lemma encodePolyK_horner0 (f:ℕ->ℕ->ℕ->ℕ):encodePolyK 0 f=f 0 0 0:=by
 unfold encodePolyK;simp [encodeRow_horner0]
lemma encodePolyK_horner1 (f:ℕ->ℕ->ℕ->ℕ) :
   encodePolyK 1 f=encodeRow 1 (fun a1=>f 0 a1 (1-a1))+f 1 0 0*B6:=by
 unfold encodePolyK;simp [sum_range_succ,encodeRow_horner0]
lemma encodePolyK_horner2 (f:ℕ->ℕ->ℕ->ℕ) :
   encodePolyK 2 f=encodeRow 2 (fun a1=>f 0 a1 (2-a1))+(encodeRow 1 (fun a1=>f 1 a1 (1-a1))+f 2 0 0*B6)*B6:=by
 unfold encodePolyK;simp [sum_range_succ,encodeRow_horner0];ring
lemma encodePolyK_horner3 (f:ℕ->ℕ->ℕ->ℕ) :
   encodePolyK 3 f=encodeRow 3 (fun a1=>f 0 a1 (3-a1))+(encodeRow 2 (fun a1=>f 1 a1 (2-a1))+(encodeRow 1 (fun a1=>f 2 a1 (1-a1))+f 3 0 0*B6)*B6)*B6:=by
 unfold encodePolyK;simp [sum_range_succ,encodeRow_horner0];ring
lemma peelL1_encodePolyK {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=1->f a0 a1 ec< B1) :
   peelL1 (encodePolyK 1 f)=(f 0 0 1,f 0 1 0,f 1 0 0):=by
 have hr0:encodeRow 1 (fun a1=>f 0 a1 (1-a1))< B6:=encodeRow_lt_B6 (by omega) (fun a ha=>hb 0 a (1-a) (by omega));unfold peelL1
 by_cases hz:Nat.beq (encodePolyK 1 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,encodePolyK_eq_zero_iff] at hz
   rw [hz 0 0 (by omega),hz 0 1 (by omega),hz 1 0 (by omega)]
 . rw [if_neg hz,encodePolyK_horner1];dsimp only
   rw [mod_base hr0,div_base B6_pos hr0,encodeRow_horner1,peelRow1_eq (hb 0 0 1 rfl)]
lemma peelL2_encodePolyK {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=2->f a0 a1 ec< B1) :
   peelL2 (encodePolyK 2 f)=⟨f 0 0 2,f 0 1 1,f 0 2 0,f 1 0 1,f 1 1 0,f 2 0 0⟩:=by
 have hr0:encodeRow 2 (fun a1=>f 0 a1 (2-a1))< B6:=encodeRow_lt_B6 (by omega) (fun a ha=>hb 0 a (2-a) (by omega));have hr1:encodeRow 1 (fun a1=>f 1 a1 (1-a1))< B6:=encodeRow_lt_B6 (by omega) (fun a ha=>hb 1 a (1-a) (by omega));unfold peelL2
 by_cases hz:Nat.beq (encodePolyK 2 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,encodePolyK_eq_zero_iff] at hz
   rw [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 2 0 (by omega)]
 . rw [if_neg hz,encodePolyK_horner2];dsimp only
   rw [mod_base hr0,div_base B6_pos hr0,encodeRow_horner2,peelRow2_eq (hb 0 0 2 rfl) (hb 0 1 1 rfl)];dsimp only;split_ifs with hq1
   . rw [Nat.beq_eq] at hq1;rcases add_mul_eq_zero B6_pos hq1 with ⟨h1,h2⟩
     rw [encodeRow_eq_zero_iff] at h1;rw [h1 0 (by omega),h1 1 (by omega),h2]
   . rw [mod_base hr1,div_base B6_pos hr1,encodeRow_horner1,peelRow1_eq (hb 1 0 1 rfl)]
lemma peelL3_encodePolyK {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=3->f a0 a1 ec< B1) :
   peelL3 (encodePolyK 3 f)=((f 0 0 3,f 0 1 2,f 0 2 1,f 0 3 0),(f 1 0 2,f 1 1 1,f 1 2 0),(f 2 0 1,f 2 1 0),f 3 0 0):=by
 have hr0:encodeRow 3 (fun a1=>f 0 a1 (3-a1))< B6:=encodeRow_lt_B6 (by omega) (fun a ha=>hb 0 a (3-a) (by omega));have hr1:encodeRow 2 (fun a1=>f 1 a1 (2-a1))< B6:=encodeRow_lt_B6 (by omega) (fun a ha=>hb 1 a (2-a) (by omega));have hr2:encodeRow 1 (fun a1=>f 2 a1 (1-a1))< B6:=encodeRow_lt_B6 (by omega) (fun a ha=>hb 2 a (1-a) (by omega));unfold peelL3
 by_cases hz:Nat.beq (encodePolyK 3 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,encodePolyK_eq_zero_iff] at hz
   simp only [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 0 3 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 1 2 (by omega),hz 2 0 (by omega),hz 2 1 (by omega),hz 3 0 (by omega)]
 . rw [if_neg hz,encodePolyK_horner3];dsimp only
   rw [mod_base hr0,div_base B6_pos hr0,encodeRow_horner3,peelRow3_eq (hb 0 0 3 rfl) (hb 0 1 2 rfl) (hb 0 2 1 rfl)];split_ifs with hq1 hq2
   . rw [Nat.beq_eq] at hq1;rcases add_mul_eq_zero B6_pos hq1 with ⟨h1,hq⟩
     rcases add_mul_eq_zero B6_pos hq with ⟨h2,h3⟩;rw [encodeRow_eq_zero_iff] at h1 h2;simp only [h1 0 (by omega),h1 1 (by omega),h1 2 (by omega),h2 0 (by omega),h2 1 (by omega),h3]
   . rw [div_base B6_pos hr1] at hq2
     rw [mod_base hr1,encodeRow_horner2,peelRow2_eq (hb 1 0 2 rfl) (hb 1 1 1 rfl)];rw [Nat.beq_eq] at hq2;rcases add_mul_eq_zero B6_pos hq2 with ⟨h2,h3⟩;rw [encodeRow_eq_zero_iff] at h2;simp only [h2 0 (by omega),h2 1 (by omega),h3]
   . rw [mod_base hr1,div_base B6_pos hr1,encodeRow_horner2,peelRow2_eq (hb 1 0 2 rfl) (hb 1 1 1 rfl),mod_base hr2,div_base B6_pos hr2,encodeRow_horner1,peelRow1_eq (hb 2 0 1 rfl)]
lemma unpack4_encodeLvl6 {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec≤ 3->f a0 a1 ec< B1)
   {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 3) (hec:ec≤ 1) :
   ((unpack4 (encodeLvl6 f)).getA a0 a1).getC ec=f a0 a1 ec:=by
 have ha0:a0≤ 3:=by omega
 have ha1:a1≤ 3:=by omega
 unfold unpack4
 by_cases hz:(encodeLvl6 f).isZero4=true
 . rw [if_pos hz]
   unfold Lvl6.isZero4 encodeLvl6 at hz;rw [Nat.beq_eq] at hz;change (encodePolyK 0 f+encodePolyK 1 f)+(encodePolyK 2 f+encodePolyK 3 f)=0 at hz;have h0:encodePolyK 0 f=0:=by omega
   have h1:encodePolyK 1 f=0:=by omega
   have h2:encodePolyK 2 f=0:=by omega
   have h3:encodePolyK 3 f=0:=by omega
   rw [encodePolyK_eq_zero_iff] at h0 h1 h2 h3
   have hfe:f a0 a1 ec=0:=by
     have hk:a0+a1+ec=0∨a0+a1+ec=1∨a0+a1+ec=2∨a0+a1+ec=3:=by omega
     rcases hk with h | h | h | h
     . have:=h0 a0 a1 (by omega);rwa [show 0-a0-a1=ec by omega] at this
     . have:=h1 a0 a1 (by omega);rwa [show 1-a0-a1=ec by omega] at this
     . have:=h2 a0 a1 (by omega);rwa [show 2-a0-a1=ec by omega] at this
     . have:=h3 a0 a1 (by omega);rwa [show 3-a0-a1=ec by omega] at this
   rw [hfe]
   interval_cases a0 <;> interval_cases a1 <;> interval_cases ec <;> (try omega) <;> rfl
 . rw [if_neg hz];dsimp only [encodeLvl6]
   rw [peelL1_encodePolyK (fun x y z h=>hb x y z (by omega)),peelL2_encodePolyK (fun x y z h=>hb x y z (by omega)),peelL3_encodePolyK (fun x y z h=>hb x y z (by omega)),encodePolyK_horner0]
   interval_cases a0 <;> interval_cases a1 <;> interval_cases ec <;> (try omega) <;> rfl
def Mat3.NzValid (m:Mat3):Prop:=m.nz=false->∀ (i j:Fin 3) (ec:ℕ),ec≤ 3->(m.getM i j).getC ec=0
lemma Mat3.nzValid_zero:Mat3.zero.NzValid:=by
 intro _ i j ec _;fin_cases i <;> fin_cases j <;> interval_cases ec <;> rfl
lemma Mat3.nzValid_mkMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22:Poly4) :
   (mkMat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).NzValid:=by
 intro hnz i j ec hec;unfold mkMat3 at hnz;simp only [Bool.not_eq_false',Nat.beq_eq,Poly4.sum4,nat_add_eq] at hnz
 fin_cases i <;> fin_cases j <;> interval_cases ec <;> simp only [Mat3.getM,Poly4.getC,mkMat3] <;> omega
lemma zeroPoly_getA_getC (a0 a1 ec:ℕ):(Arr21.zeroPoly.getA a0 a1).getC ec=0:=by
 unfold Arr21.zeroPoly Arr21.getA;have h0:Poly4.zero.getC ec=0:=by cases ec with | zero=>rfl | succ e=>cases e with | zero=>rfl | succ e=>cases e with | zero=>rfl | succ e=>cases e <;> rfl
 split <;> exact h0
lemma zeroMat3_getA (a0 a1:ℕ):Arr21.zeroMat3.getA a0 a1=Mat3.zero:=by
 unfold Arr21.zeroMat3 Arr21.getA;split <;> rfl
lemma arr21_mkMat3_4_getM (u00 u01 u02 u10 u11 u12 u20 u21 u22:Arr21 Poly4)
   (a0 a1:ℕ) (ha:a0+a1≤ 3) (i j:Fin 3) :
   let arr:Arr21 Mat3:=⟨mkMat3 u00.x0 u01.x0 u02.x0 u10.x0 u11.x0 u12.x0 u20.x0 u21.x0 u22.x0,mkMat3 u00.x1 u01.x1 u02.x1 u10.x1 u11.x1 u12.x1 u20.x1 u21.x1 u22.x1,mkMat3 u00.x2 u01.x2 u02.x2 u10.x2 u11.x2 u12.x2 u20.x2 u21.x2 u22.x2,mkMat3 u00.x3 u01.x3 u02.x3 u10.x3 u11.x3 u12.x3 u20.x3 u21.x3 u22.x3,Mat3.zero,Mat3.zero,mkMat3 u00.x6 u01.x6 u02.x6 u10.x6 u11.x6 u12.x6 u20.x6 u21.x6 u22.x6,mkMat3 u00.x7 u01.x7 u02.x7 u10.x7 u11.x7 u12.x7 u20.x7 u21.x7 u22.x7,mkMat3 u00.x8 u01.x8 u02.x8 u10.x8 u11.x8 u12.x8 u20.x8 u21.x8 u22.x8,Mat3.zero,Mat3.zero,mkMat3 u00.x11 u01.x11 u02.x11 u10.x11 u11.x11 u12.x11 u20.x11 u21.x11 u22.x11,mkMat3 u00.x12 u01.x12 u02.x12 u10.x12 u11.x12 u12.x12 u20.x12 u21.x12 u22.x12,Mat3.zero,Mat3.zero,mkMat3 u00.x15 u01.x15 u02.x15 u10.x15 u11.x15 u12.x15 u20.x15 u21.x15 u22.x15,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero,Mat3.zero⟩
   (arr.getA a0 a1).getM i j=(match i.val,j.val with
      | 0,0=>u00 | 0,1=>u01 | 0,2=>u02
      | 1,0=>u10 | 1,1=>u11 | 1,2=>u12
      | 2,0=>u20 | 2,1=>u21 | _,_=>u22).getA a0 a1∧(arr.getA a0 a1).NzValid:=by
 have ha0:a0≤ 3:=by omega
 have ha1:a1≤ 3:=by omega
 dsimp only
 interval_cases a0 <;> interval_cases a1 <;> (try omega) <;>
   exact ⟨by fin_cases i <;> fin_cases j <;> rfl,Mat3.nzValid_mkMat3 _ _ _ _ _ _ _ _ _⟩
lemma unpackCell4_spec (v00 v01 v02 v10 v11 v12 v20 v21 v22:Lvl6)
   (f:Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (hv:∀ i j:Fin 3,(match i.val,j.val with
     | 0,0=>v00 | 0,1=>v01 | 0,2=>v02
     | 1,0=>v10 | 1,1=>v11 | 1,2=>v12
     | 2,0=>v20 | 2,1=>v21 | _,_=>v22)=encodeLvl6 (f i j))
   (hb:∀ i j a0 a1 ec,a0+a1+ec≤ 3->f i j a0 a1 ec< B1)
   {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 3) (hec:ec≤ 1) (i j:Fin 3) :
   let c:=unpackCell4 ⟨v00,v01,v02⟩ ⟨v10,v11,v12⟩ ⟨v20,v21,v22⟩
   ((c.getA a0 a1).getM i j).getC ec=f i j a0 a1 ec∧(c.getA a0 a1).NzValid:=by
 dsimp only;unfold unpackCell4
 by_cases hz:v00.isZero4&&v01.isZero4&&v02.isZero4&&v10.isZero4&&v11.isZero4&&v12.isZero4&&v20.isZero4&&v21.isZero4&&v22.isZero4
 . rw [if_pos hz]
   have hzero:(encodeLvl6 (f i j)).isZero4=true:=by
     simp only [Bool.and_eq_true] at hz;rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h10⟩,h11⟩,h12⟩,h20⟩,h21⟩,h22⟩;have hvi:=hv i j
     fin_cases i <;> fin_cases j <;> (dsimp only at hvi;rw [← hvi];assumption)
   have hunp:=unpack4_encodeLvl6 (hb i j) ha hec
   have h0:((unpack4 (encodeLvl6 (f i j))).getA a0 a1).getC ec=0:=by
     unfold unpack4;rw [if_pos hzero,zeroPoly_getA_getC]
   rw [h0] at hunp;rw [zeroMat3_getA];exact ⟨by rw [← hunp];exact Mat3.nzValid_zero rfl i j ec (by omega),Mat3.nzValid_zero⟩
 . rw [if_neg hz];dsimp only
   rcases arr21_mkMat3_4_getM (unpack4 v00) (unpack4 v01) (unpack4 v02)
     (unpack4 v10) (unpack4 v11) (unpack4 v12) (unpack4 v20) (unpack4 v21) (unpack4 v22)
     a0 a1 (by omega) i j with ⟨hm,hnz⟩
   refine ⟨?_,hnz⟩;rw [hm];have hvi:=hv i j
   fin_cases i <;> fin_cases j <;>
     (simp only at hvi ⊢;rw [hvi];exact unpack4_encodeLvl6 (hb _ _) ha hec)
lemma encodeRow_add (r:ℕ) (f g:ℕ->ℕ) :
   encodeRow r (fun a=>f a+g a)=encodeRow r f+encodeRow r g:=by
 unfold encodeRow;simp [add_mul,sum_add_distrib]
lemma encodePolyK_add (k:ℕ) (f g:ℕ->ℕ->ℕ->ℕ) :
   encodePolyK k (fun a0 a1 ec=>f a0 a1 ec+g a0 a1 ec)=encodePolyK k f+encodePolyK k g:=by
 unfold encodePolyK;simp only [encodeRow_add,add_mul,sum_add_distrib]
lemma encodeLvl6_add (f g:ℕ->ℕ->ℕ->ℕ) :
   Lvl6.add (encodeLvl6 f) (encodeLvl6 g)=encodeLvl6 (fun a0 a1 ec=>f a0 a1 ec+g a0 a1 ec):=by
 simp only [Lvl6.add,encodeLvl6,encodePolyK_add];rfl
def shFn (b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ):ℕ->ℕ->ℕ->ℕ:=fun a0 a1 ec=>if b0≤ a0∧b1≤ a1∧dec≤ ec then f (a0-b0) (a1-b1) (ec-dec) else 0
lemma encodeRow_shift (r b1:ℕ) (f:ℕ->ℕ) :
   encodeRow r (fun a1=>if b1≤ a1 then f (a1-b1) else 0)=if b1≤ r then encodeRow (r-b1) f*B1 ^ b1 else 0:=by
 unfold encodeRow;split_ifs with hle
 . rw [sum_mul]
   have hsplit:∑ a1∈range (r+1),(if b1≤ a1 then f (a1-b1) else 0)*B1 ^ a1=∑ a1∈(range (r+1)).filter (fun a1=>b1≤ a1),f (a1-b1)*B1 ^ a1:=by
     rw [sum_filter];refine sum_congr rfl fun a _=>by split_ifs <;> simp
   rw [hsplit];symm;refine sum_nbij' (fun a=>a+b1) (fun a=>a-b1) ?_ ?_ ?_ ?_ ?_
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a _;simp
   . intro a ha;simp only [mem_filter,mem_range] at ha;omega
   . intro a _;simp only [Nat.add_sub_cancel];rw [pow_add];ring
 . apply sum_eq_zero;intro a ha;simp only [mem_range] at ha
   dsimp only;rw [if_neg (by omega),zero_mul]
lemma encodeRow_trunc (r m:ℕ) (hm:m≤ r) (f:ℕ->ℕ) :
   encodeRow r (fun a1=>if a1≤ m then f a1 else 0)=encodeRow m f:=by
 unfold encodeRow
 have hsub:range (m+1)⊆range (r+1):=by
   intro a ha;simp only [mem_range] at ha ⊢;omega
 rw [← sum_subset hsub]
 . refine sum_congr rfl fun a ha=>?_
   simp only [mem_range] at ha;dsimp only;rw [if_pos (by omega)]
 . intro a ha hna;simp only [mem_range] at ha hna;dsimp only;rw [if_neg (by omega),zero_mul]
lemma encodePolyK_shift (k b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   encodePolyK k (shFn b0 b1 dec f)=if b0+b1+dec≤ k then
       encodePolyK (k-(b0+b1+dec)) f*(B6 ^ b0*B1 ^ b1)
     else 0:=by
 unfold encodePolyK shFn;split_ifs with hle
 . rw [sum_mul]
   have hsplit:∑ a0∈range (k+1),encodeRow (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
         then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)*B6 ^ a0=∑ a0∈(range (k+1)).filter (fun a0=>b0≤ a0∧a0+b1+dec≤ k),encodeRow (k-a0-dec-b1) (fun a1=>f (a0-b0) a1 (k-a0-dec-b1-a1))*B1 ^ b1*B6 ^ a0:=by
     rw [sum_filter];refine sum_congr rfl fun a0 ha0=>?_;simp only [mem_range] at ha0;split_ifs with ha
     . have h1:encodeRow (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
           then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=encodeRow (k-a0) (fun a1=>if a1≤ k-a0-dec
             then (if b1≤ a1 then f (a0-b0) (a1-b1) (k-a0-dec-a1) else 0) else 0):=by
         unfold encodeRow;refine sum_congr rfl fun a1 ha1=>?_;simp only [mem_range] at ha1;dsimp only
         by_cases h1:b1≤ a1 <;> by_cases h2:a1≤ k-a0-dec
         . rw [if_pos (by omega),if_pos h2,if_pos h1,show k-a0-a1-dec=k-a0-dec-a1 by omega]
         . rw [if_neg (by omega),if_neg h2]
         . rw [if_neg (by omega),if_pos h2,if_neg h1]
         . rw [if_neg (by omega),if_neg h2]
       have h2:encodeRow (k-a0-dec) (fun a1=>if b1≤ a1
           then f (a0-b0) (a1-b1) (k-a0-dec-b1-(a1-b1)) else 0)=encodeRow (k-a0-dec) (fun a1=>if b1≤ a1
             then f (a0-b0) (a1-b1) (k-a0-dec-a1) else 0):=by
         unfold encodeRow;refine sum_congr rfl fun a1 _=>?_;dsimp only;split_ifs with hb1
         . rw [show k-a0-dec-b1-(a1-b1)=k-a0-dec-a1 by omega]
         . rfl
       rw [h1,encodeRow_trunc (k-a0) (k-a0-dec) (by omega),← h2,encodeRow_shift (k-a0-dec) b1 (fun a1=>f (a0-b0) a1 (k-a0-dec-b1-a1)),if_pos (by omega)]
     . suffices encodeRow (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
           then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=0 by rw [this,zero_mul]
       rw [encodeRow_eq_zero_iff];intro a1 ha1;rw [if_neg (by omega)]
   rw [hsplit];symm;refine sum_nbij' (fun a=>a+b0) (fun a=>a-b0) ?_ ?_ ?_ ?_ ?_
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a _;simp
   . intro a ha;simp only [mem_filter,mem_range] at ha;omega
   . intro a ha;simp only [mem_range] at ha
     simp only [Nat.add_sub_cancel];rw [show k-(a+b0)-dec-b1=k-(b0+b1+dec)-a by omega,pow_add];ring
 . apply sum_eq_zero;intro a0 ha0;simp only [mem_range] at ha0
   suffices encodeRow (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
       then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=0 by rw [this,zero_mul]
   rw [encodeRow_eq_zero_iff];intro a1 ha1;rw [if_neg (by omega)]
lemma encodeLvl6_sh_gen (b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   encodeLvl6 (shFn b0 b1 dec f)=⟨if b0+b1+dec≤ 0 then encodePolyK (0-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 1 then encodePolyK (1-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 2 then encodePolyK (2-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 3 then encodePolyK (3-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 4 then encodePolyK (4-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 5 then encodePolyK (5-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0⟩:=by
 simp only [encodeLvl6,encodePolyK_shift]
lemma encodeLvl6_sh1_0 (f):Lvl6.sh1_0 (encodeLvl6 f)=encodeLvl6 (shFn 0 0 1 f):=by
 rw [encodeLvl6_sh_gen];simp [Lvl6.sh1_0,encodeLvl6]
lemma encodeLvl6_sh1_1 (f):Lvl6.sh1_1 (encodeLvl6 f)=encodeLvl6 (shFn 0 1 0 f):=by
 rw [encodeLvl6_sh_gen];simp [Lvl6.sh1_1,encodeLvl6]
lemma encodeLvl6_sh2_1 (f):Lvl6.sh2_1 (encodeLvl6 f)=encodeLvl6 (shFn 0 1 1 f):=by
 rw [encodeLvl6_sh_gen];simp [Lvl6.sh2_1,encodeLvl6]
lemma encodeLvl6_sh1_2 (f):Lvl6.sh1_2 (encodeLvl6 f)=encodeLvl6 (shFn 1 0 0 f):=by
 rw [encodeLvl6_sh_gen];simp [Lvl6.sh1_2,encodeLvl6]
lemma encodeLvl6_sh2_2 (f):Lvl6.sh2_2 (encodeLvl6 f)=encodeLvl6 (shFn 1 0 1 f):=by
 rw [encodeLvl6_sh_gen];simp [Lvl6.sh2_2,encodeLvl6]
lemma encodeLvl6_sh2_3 (f):Lvl6.sh2_3 (encodeLvl6 f)=encodeLvl6 (shFn 1 1 0 f):=by
 rw [encodeLvl6_sh_gen];simp [Lvl6.sh2_3,encodeLvl6,← B7_eq]
lemma encodeLvl6_sh3_3 (f):Lvl6.sh3_3 (encodeLvl6 f)=encodeLvl6 (shFn 1 1 1 f):=by
 rw [encodeLvl6_sh_gen];simp [Lvl6.sh3_3,encodeLvl6,← B7_eq]
def stTup (i:Fin 17):Bool × Bool × Bool × Bool × Bool × Bool:=match i.val with
 | 0=>(false,false,false,false,false,false)
 | 1=>(false,false,true,false,false,false)
 | 2=>(false,false,true,false,false,true)
 | 3=>(false,true,false,false,false,false)
 | 4=>(false,true,false,false,true,false)
 | 5=>(false,true,false,true,false,false)
 | 6=>(false,true,false,true,true,false)
 | 7=>(false,true,true,false,false,false)
 | 8=>(false,true,true,true,false,false)
 | 9=>(true,false,false,false,false,false)
 | 10=>(true,false,false,true,false,false)
 | 11=>(true,false,true,false,false,false)
 | 12=>(true,false,true,false,false,true)
 | 13=>(true,false,true,true,false,false)
 | 14=>(true,false,true,true,false,true)
 | 15=>(true,true,false,false,false,false)
 | _=>(true,true,true,false,false,false)
def br7Tup (i:Fin 7):Bool × Bool × Bool × Bool:=match i.val with
 | 0=>(false,false,false,false)
 | 1=>(true,false,false,false)
 | 2=>(true,false,true,false)
 | 3=>(false,true,false,false)
 | 4=>(false,true,true,false)
 | 5=>(false,true,false,true)
 | _=>(true,true,false,false)
def crTup (i:Fin 3):Bool × Bool:=match i.val with
 | 0=>(false,false)
 | 1=>(true,false)
 | _=>(true,true)
inductive ColMode
 | plain | intReq | int2zReq | twoRow | twoRowHit | intOpt | intZero
 deriving DecidableEq
def stB0 (i:Fin 17):ℕ:=(stTup i).1.toNat
def stB1 (i:Fin 17):ℕ:=(stTup i).2.1.toNat
def stB2 (i:Fin 17):ℕ:=(stTup i).2.2.1.toNat
def edgeDec (mode:ColMode) (di:Fin 17):ℕ:=match mode with
 | .plain | .int2zReq | .intOpt=>stB2 di
 | .intReq | .twoRow | .twoRowHit | .intZero=>0
def edgeWt (mode:ColMode) (di:Fin 17):ℕ:=match mode with
 | .int2zReq=>if (stTup di).2.2.1 then 1 else 2
 | _=>1
def edgeOk (mode:ColMode) (si di:Fin 17):Bool:=
 let (p0,p1,p2,nd0,nd1,nd2):=stTup si
 let (b0,b1,b2,dn0,dn1,dn2):=stTup di
 let okPrev:=(!nd0||b0==p0)&&(!nd1||b1==p1)
 match mode with
 | .twoRow=>!p2&&!nd2&&!b2&&okPrev&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1))&&!dn2
 | .twoRowHit=>!p2&&!nd2&&!b2&&!b1&&okPrev&&(dn0==!(b0==b1||b0==p0))&&!dn1&&!dn2
 | .plain=>okPrev&&(!nd2||b2)&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&(dn2==(b2&&!b1&&!p2))
 | .intReq=>okPrev&&(!nd2||b2)&&b2&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
 | .int2zReq | .intOpt=>okPrev&&(!nd2||b2)&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
 | .intZero=>okPrev&&(!nd2||b2)&&!b2&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
def finOk (brR:Fin 7) (crR:Fin 3) (si:Fin 17) (b0 b1:Bool):Bool:=
 let (p0,p1,p2,nd0,nd1,nd2):=stTup si
 let (r0,r1,reqR0,reqR1):=br7Tup brR
 let (cR,reqCR):=crTup crR
 let n0:=!(b0==b1||b0==p0)
 let n1:=b1&&!b0&&!p1&&!cR
 let cRs:=cR&&(b1||p2)
 (!nd0||b0==p0)&&(!nd1||b1==p1)&&(!nd2||cR)&&(!n0||b0==r0)&&(!n1||b1==r1)&&(!reqR0||b0==r0)&&(!reqR1||b1==r1)&&(!reqCR||cRs)
def initOk (brL:Fin 7) (crL:Fin 3) (b0 b1:Bool) (si:Fin 17):Bool:=
 let (p0,p1,reqL0,reqL1):=br7Tup brL
 let (cL,reqCL):=crTup crL
 let (sb0,sb1,sb2,sn0,sn1,sn2):=stTup si
 (!reqL0||b0==p0)&&(!reqL1||b1==p1)&&(sb0==b0)&&(sb1==b1)&&(sb2==cL)&&(sn0==!(b0==b1||b0==p0))&&(sn1==(b1&&!b0&&!p1&&!cL))&&(sn2==(reqCL&&!b1))
def semInit (brL:Fin 7) (crL:Fin 3) (si:Fin 17) (a0 a1 ec:ℕ):ℕ:=∑ b0:Bool,∑ b1:Bool,if initOk brL crL b0 b1 si&&(a0==b0.toNat)&&(a1==b1.toNat)&&(ec==0) then 1 else 0
def semStep (mode:ColMode) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) (a0 a1 ec:ℕ):ℕ:=edgeWt mode di*shFn (stB0 di) (stB1 di) (edgeDec mode di)
   (fun x y z=>∑ si:Fin 17,if edgeOk mode si di then f si x y z else 0) a0 a1 ec
def semFinish (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (brR:Fin 7) (crR:Fin 3) (a0 a1 ec:ℕ):ℕ:=∑ b0:Bool,∑ b1:Bool,shFn b0.toNat b1.toNat 0
     (fun x y z=>∑ si:Fin 17,if finOk brR crR si b0 b1 then f si x y z else 0) a0 a1 ec
def encodeVec17 (f:Fin 17->ℕ->ℕ->ℕ->ℕ):Vec17:=⟨encodeLvl6 (f 0),encodeLvl6 (f 1),encodeLvl6 (f 2),encodeLvl6 (f 3),encodeLvl6 (f 4),encodeLvl6 (f 5),encodeLvl6 (f 6),encodeLvl6 (f 7),encodeLvl6 (f 8),encodeLvl6 (f 9),encodeLvl6 (f 10),encodeLvl6 (f 11),encodeLvl6 (f 12),encodeLvl6 (f 13),encodeLvl6 (f 14),encodeLvl6 (f 15),encodeLvl6 (f 16)⟩
def foldAdd {α:Type} (g:α->ℕ):List α->ℕ
 | []=>0
 | x :: xs=>xs.foldl (fun acc y=>acc+g y) (g x)
lemma foldAdd_eq_sum {α:Type} (g:α->ℕ) (L:List α) :
   foldAdd g L=(L.map g).sum:=by
 cases L with
 | nil=>rfl
 | cons x xs=>
     simp only [foldAdd,List.map_cons,List.sum_cons]
     have h:∀ (acc:ℕ) (ys:List α),ys.foldl (fun a y=>a+g y) acc=acc+(ys.map g).sum:=by
       intro acc ys;induction ys generalizing acc with
       | nil=>simp
       | cons y ys ih=>simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih];omega
     exact h (g x) xs
lemma sum_nodup_filter {α:Type} [DecidableEq α] (P:α->Bool) (g:α->ℕ) :
   ∀ (L:List α),L.Nodup->(∑ x∈L.toFinset,if P x then g x else 0)=((L.filter P).map g).sum
 | [],_=>by simp
 | x :: xs,hnd=>by
     rw [List.nodup_cons] at hnd;rw [List.toFinset_cons,sum_insert (by simp [hnd.1]),sum_nodup_filter P g xs hnd.2];rw [List.filter_cons]
     cases hP:P x <;> simp
def finRange17:List (Fin 17):=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
lemma finRange17_eq:List.finRange 17=finRange17:=by decide
lemma sum_fin17_filter (P:Fin 17->Bool) (g:Fin 17->ℕ) :
   (∑ si:Fin 17,if P si then g si else 0)=foldAdd g (finRange17.filter P):=by
 rw [foldAdd_eq_sum,← finRange17_eq,← sum_nodup_filter P g (List.finRange 17) (List.nodup_finRange 17),List.toFinset_finRange]
lemma shFn_scale (b0 b1 dec c:ℕ) (f:ℕ->ℕ->ℕ->ℕ) (a0 a1 ec:ℕ) :
   shFn b0 b1 dec (fun x y z=>c*f x y z) a0 a1 ec=c*shFn b0 b1 dec f a0 a1 ec:=by
 unfold shFn;split_ifs <;> simp
lemma shFn_zero (b0 b1 dec a0 a1 ec:ℕ) :
   shFn b0 b1 dec (fun _ _ _=>0) a0 a1 ec=0:=by
 unfold shFn;split_ifs <;> rfl
lemma shFn_id (f:ℕ->ℕ->ℕ->ℕ) (a0 a1 ec:ℕ) :
   shFn 0 0 0 f a0 a1 ec=f a0 a1 ec:=by
 unfold shFn;simp
lemma semStep_eq_foldAdd (mode:ColMode) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) :
   semStep mode f di=shFn (stB0 di) (stB1 di) (edgeDec mode di)
       (fun x y z=>edgeWt mode di*foldAdd (fun si=>f si x y z)
         (finRange17.filter (fun si=>edgeOk mode si di))):=by
 funext a0 a1 ec;simp only [semStep,shFn_scale,sum_fin17_filter]
lemma semFinish_eq_foldAdd (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (brR:Fin 7) (crR:Fin 3) :
   semFinish f brR crR=fun a0 a1 ec=>((shFn 0 0 0 (fun x y z=>foldAdd (fun si=>f si x y z) (finRange17.filter (fun si=>finOk brR crR si false false))) a0 a1 ec+shFn 0 1 0 (fun x y z=>foldAdd (fun si=>f si x y z) (finRange17.filter (fun si=>finOk brR crR si false true))) a0 a1 ec)+shFn 1 0 0 (fun x y z=>foldAdd (fun si=>f si x y z) (finRange17.filter (fun si=>finOk brR crR si true false))) a0 a1 ec)+shFn 1 1 0 (fun x y z=>foldAdd (fun si=>f si x y z) (finRange17.filter (fun si=>finOk brR crR si true true))) a0 a1 ec:=by
 funext a0 a1 ec;unfold semFinish;simp only [Fintype.sum_bool,Bool.toNat_false,Bool.toNat_true,sum_fin17_filter];omega
def applyWt (wt x:ℕ):ℕ:=if wt=1 then x else wt*x
def applySh (b0 b1 dec:ℕ) (g:ℕ->ℕ->ℕ->ℕ):ℕ->ℕ->ℕ->ℕ:=if b0=0∧b1=0∧dec=0 then g else shFn b0 b1 dec g
def semStepClean (mode:ColMode) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17):ℕ->ℕ->ℕ->ℕ:=match finRange17.filter (fun si=>edgeOk mode si di) with
 | []=>fun _ _ _=>0
 | x :: xs=>applySh (stB0 di) (stB1 di) (edgeDec mode di)
       (fun a0 a1 ec=>applyWt (edgeWt mode di)
         (xs.foldl (fun acc y=>acc+f y a0 a1 ec) (f x a0 a1 ec)))
lemma semStep_eq_clean (mode:ColMode) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) :
   semStep mode f di=semStepClean mode f di:=by
 rw [semStep_eq_foldAdd];unfold semStepClean
 cases hL:finRange17.filter (fun si=>edgeOk mode si di) with
 | nil=>
     funext a0 a1 ec;simp only [foldAdd,mul_zero,shFn_zero]
 | cons x xs=>
     funext a0 a1 ec;unfold applySh;split_ifs with h0
     . rcases h0 with ⟨hb0,hb1,hd⟩
       simp only [hb0,hb1,hd,shFn_id,applyWt,foldAdd];split_ifs with hw
       . rw [hw,one_mul]
       . rfl
     . simp only [applyWt,foldAdd]
       split_ifs with hw
       . simp only [hw,one_mul]
       . rfl
def finBucket (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (brR:Fin 7) (crR:Fin 3) (b0 b1:Bool) :
   Option (ℕ->ℕ->ℕ->ℕ):=match finRange17.filter (fun si=>finOk brR crR si b0 b1) with
 | []=>none
 | x :: xs=>some (applySh b0.toNat b1.toNat 0
       (fun a0 a1 ec=>xs.foldl (fun acc y=>acc+f y a0 a1 ec) (f x a0 a1 ec)))
def optAddFn:Option (ℕ->ℕ->ℕ->ℕ)->Option (ℕ->ℕ->ℕ->ℕ)->Option (ℕ->ℕ->ℕ->ℕ)
 | none,y=>y
 | some x,none=>some x
 | some x,some y=>some (fun a0 a1 ec=>x a0 a1 ec+y a0 a1 ec)
def optEvalFn:Option (ℕ->ℕ->ℕ->ℕ)->ℕ->ℕ->ℕ->ℕ
 | none=>fun _ _ _=>0
 | some x=>x
lemma optEvalFn_add (x y:Option (ℕ->ℕ->ℕ->ℕ)) (a0 a1 ec:ℕ) :
   optEvalFn (optAddFn x y) a0 a1 ec=optEvalFn x a0 a1 ec+optEvalFn y a0 a1 ec:=by
 cases x <;> cases y <;> simp [optAddFn,optEvalFn]
lemma optEvalFn_finBucket (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (brR:Fin 7) (crR:Fin 3)
   (b0 b1:Bool) (a0 a1 ec:ℕ) :
   optEvalFn (finBucket f brR crR b0 b1) a0 a1 ec=shFn b0.toNat b1.toNat 0
       (fun x y z=>foldAdd (fun si=>f si x y z) (finRange17.filter (fun si=>finOk brR crR si b0 b1)))
       a0 a1 ec:=by
 unfold finBucket
 cases finRange17.filter (fun si=>finOk brR crR si b0 b1) with
 | nil=>simp [optEvalFn,foldAdd,shFn_zero]
 | cons x xs=>
     simp only [optEvalFn,applySh,foldAdd]
     cases b0 <;> cases b1 <;> simp [shFn_id]
def semFinishClean (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (brR:Fin 7) (crR:Fin 3):ℕ->ℕ->ℕ->ℕ:=optEvalFn (optAddFn (optAddFn (optAddFn
   (finBucket f brR crR false false) (finBucket f brR crR false true))
   (finBucket f brR crR true false)) (finBucket f brR crR true true))
lemma semFinish_eq_clean (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (brR:Fin 7) (crR:Fin 3) :
   semFinish f brR crR=semFinishClean f brR crR:=by
 rw [semFinish_eq_foldAdd];funext a0 a1 ec;simp only [semFinishClean,optEvalFn_add,optEvalFn_finBucket,Bool.toNat_false,Bool.toNat_true]
lemma Vec17.mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8
   a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 a14 b14 a15 b15 a16 b16:Lvl6}
   (h0:a0=b0) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4)
   (h5:a5=b5) (h6:a6=b6) (h7:a7=b7) (h8:a8=b8) (h9:a9=b9)
   (h10:a10=b10) (h11:a11=b11) (h12:a12=b12) (h13:a13=b13)
   (h14:a14=b14) (h15:a15=b15) (h16:a16=b16) :
   Vec17.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16=Vec17.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16:=by
 subst_vars;rfl
lemma stepPlain_encode (f):stepPlain (encodeVec17 f)=encodeVec17 (semStep .plain f):=by
 simp only [stepPlain,lA,h10,h11,h12,h21,h22,h23,h33,encodeVec17,encodeLvl6_add,encodeLvl6_sh1_0,encodeLvl6_sh1_1,encodeLvl6_sh2_1,encodeLvl6_sh1_2,encodeLvl6_sh2_2,encodeLvl6_sh2_3,encodeLvl6_sh3_3,semStep_eq_clean];apply Vec17.mk_eq <;> exact congrArg encodeLvl6 rfl
lemma finishFull7_encode (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (brR:Fin 7) (crR:Fin 3) :
   let a:=(finishFull7 (encodeVec17 f)).get brR.val
   (match crR.val with | 0=>a.x0 | 1=>a.x1 | _=>a.x2)=encodeLvl6 (semFinish f brR crR):=by
 fin_cases brR <;> fin_cases crR <;>
   (simp only [finishFull7,lA,h11,h12,h23,Arr7.get,encodeVec17,encodeLvl6_add,encodeLvl6_sh1_1,encodeLvl6_sh1_2,encodeLvl6_sh2_3,semFinish_eq_clean];
    exact congrArg encodeLvl6 rfl)
lemma semInit_eq_zero_of_gt {brL:Fin 7} {crL:Fin 3} {si:Fin 17} {a0 a1 ec:ℕ}
   (h:1< a0∨1< a1∨0< ec):semInit brL crL si a0 a1 ec=0:=by
 unfold semInit;refine sum_eq_zero fun b0 _=>sum_eq_zero fun b1 _=>?_
 cases b0 <;> cases b1 <;> (simp only [Bool.toNat_false,Bool.toNat_true];split_ifs with hc <;> [skip;rfl])
 all_goals (simp only [Bool.and_eq_true,beq_iff_eq] at hc;omega)
lemma encodeLvl6_semInit (brL:Fin 7) (crL:Fin 3) (si:Fin 17) :
   encodeLvl6 (semInit brL crL si)=⟨semInit brL crL si 0 0 0,semInit brL crL si 0 1 0*B1+semInit brL crL si 1 0 0*B6,semInit brL crL si 1 1 0*B7,0,0,0⟩:=by
 have hz:∀ a0 a1 ec,1< a0∨1< a1∨0< ec->semInit brL crL si a0 a1 ec=0:=fun _ _ _ h=>semInit_eq_zero_of_gt h;unfold encodeLvl6
 congr 1
 . exact encodePolyK_horner0 _
 . rw [encodePolyK_horner1,encodeRow_horner1,hz 0 0 1 (by omega),zero_add]
 . rw [encodePolyK_horner2,encodeRow_horner2,encodeRow_horner1,hz 0 0 2 (by omega),hz 0 1 1 (by omega),hz 0 2 0 (by omega),hz 1 0 1 (by omega),hz 2 0 0 (by omega),B7_eq];ring
 . rw [encodePolyK_eq_zero_iff];intro a0 a1 hle;exact hz a0 a1 (3-a0-a1) (by omega)
 . rw [encodePolyK_eq_zero_iff];intro a0 a1 hle;exact hz a0 a1 (4-a0-a1) (by omega)
 . rw [encodePolyK_eq_zero_iff];intro a0 a1 hle;exact hz a0 a1 (5-a0-a1) (by omega)
lemma Lvl6.mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5:ℕ}
   (h0:a0=b0) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4) (h5:a5=b5) :
   Lvl6.mk a0 a1 a2 a3 a4 a5=Lvl6.mk b0 b1 b2 b3 b4 b5:=by
 subst_vars;rfl
lemma makeInit7_encode (brL:Fin 7) (crL:Fin 3) :
   makeInit7 brL.val crL.val=encodeVec17 (semInit brL crL):=by
 fin_cases brL <;> fin_cases crL
 all_goals
   simp only [makeInit7,lZ,encodeVec17,encodeLvl6_semInit,Lvl6.zero];apply Vec17.mk_eq <;> (apply Lvl6.mk_eq <;> decide +kernel)
def semSteps:List ColMode->(Fin 17->ℕ->ℕ->ℕ->ℕ)->(Fin 17->ℕ->ℕ->ℕ->ℕ)
 | [],f=>f
 | m :: ms,f=>semSteps ms (semStep m f)
lemma semSteps_append (ms1 ms2:List ColMode) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) :
   semSteps (ms1 ++ ms2) f=semSteps ms2 (semSteps ms1 f):=by
 induction ms1 generalizing f with
 | nil=>rfl
 | cons m ms ih=>exact ih (semStep m f)
def stOfCol (b0 b1 b2 n0 n1 n2:Bool):Fin 17:=match b0,b1,b2,n0,n1,n2 with
 | false,false,false,_,_,_=>0
 | false,false,true,_,_,false=>1
 | false,false,true,_,_,true=>2
 | false,true,false,false,false,_=>3
 | false,true,false,false,true,_=>4
 | false,true,false,true,false,_=>5
 | false,true,false,true,true,_=>6
 | false,true,true,false,_,_=>7
 | false,true,true,true,_,_=>8
 | true,false,false,false,_,_=>9
 | true,false,false,true,_,_=>10
 | true,false,true,false,_,false=>11
 | true,false,true,false,_,true=>12
 | true,false,true,true,_,false=>13
 | true,false,true,true,_,true=>14
 | true,true,false,_,_,_=>15
 | true,true,true,_,_,_=>16
def nextColState (mode:ColMode) (si:Fin 17) (col:Bool × Bool × Bool):Option (Fin 17):=
 let (p0,p1,p2,nd0,nd1,nd2):=stTup si
 let (b0,b1,b2):=col
 let okPrev:=(!nd0||b0==p0)&&(!nd1||b1==p1)
 match mode with
 | .twoRow=>if !p2&&!nd2&&!b2&&okPrev then
       some (stOfCol b0 b1 false (!(b0==b1||b0==p0)) (b1&&!b0&&!p1) false)
     else none
 | .twoRowHit=>if !p2&&!nd2&&!b2&&!b1&&okPrev then
       some (stOfCol b0 false false (!(b0==false||b0==p0)) false false)
     else none
 | .plain=>if okPrev&&(!nd2||b2) then
       some (stOfCol b0 b1 b2 (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!b2) (b2&&!b1&&!p2))
     else none
 | .intReq=>if okPrev&&(!nd2||b2)&&b2 then
       some (stOfCol b0 b1 true (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&false) false)
     else none
 | .int2zReq | .intOpt=>if okPrev&&(!nd2||b2) then
       some (stOfCol b0 b1 b2 (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!b2) false)
     else none
 | .intZero=>if okPrev&&(!nd2||b2)&&!b2 then
       some (stOfCol b0 b1 false (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&true) false)
     else none
def initColState (brL:Fin 7) (crL:Fin 3) (col:Bool × Bool × Bool):Option (Fin 17):=
 let (p0,p1,reqL0,reqL1):=br7Tup brL
 let (cL,reqCL):=crTup crL
 let (b0,b1,b2):=col
 if b2==cL&&(!reqL0||b0==p0)&&(!reqL1||b1==p1) then
   some (stOfCol b0 b1 cL (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!cL) (reqCL&&!b1))
 else none
lemma stOfCol_eq_iff (b0 b1 b2 n0 n1 n2:Bool) (di:Fin 17)
   (h0:b0=b1->n0=false)
   (h1:(b1=false∨b0=true∨b2=true)->n1=false)
   (h2:(b2=false∨b1=true)->n2=false) :
   stOfCol b0 b1 b2 n0 n1 n2=di↔(stTup di).1=b0∧(stTup di).2.1=b1∧(stTup di).2.2.1=b2∧(stTup di).2.2.2.1=n0∧(stTup di).2.2.2.2.1=n1∧(stTup di).2.2.2.2.2=n2:=by
 have hst:∀ (d:Fin 17),stOfCol (stTup d).1 (stTup d).2.1 (stTup d).2.2.1 (stTup d).2.2.2.1 (stTup d).2.2.2.2.1 (stTup d).2.2.2.2.2=d:=by
   decide
 have hinv:∀ (a0 a1 a2 m0 m1 m2:Bool),(a0=a1->m0=false)->(a1=false∨a0=true∨a2=true->m1=false)->(a2=false∨a1=true->m2=false)->stTup (stOfCol a0 a1 a2 m0 m1 m2)=(a0,a1,a2,m0,m1,m2):=by
   intro a0 a1 a2 m0 m1 m2;cases a0 <;> cases a1 <;> cases a2 <;> cases m0 <;> cases m1 <;> cases m2 <;> decide
 constructor
 . rintro rfl;have:=hinv b0 b1 b2 n0 n1 n2 h0 h1 h2;simp [this]
 . rintro ⟨e0,e1,e2,e3,e4,e5⟩;rw [← e0,← e1,← e2,← e3,← e4,← e5,hst di]
lemma initColState_eq_some_iff (brL:Fin 7) (crL:Fin 3) (col:Bool × Bool × Bool) (si:Fin 17) :
   (initColState brL crL col=some si)↔(col.2.2=(crTup crL).1∧initOk brL crL col.1 col.2.1 si=true):=by
 rcases col with ⟨b0,b1,b2⟩;have hcr:(crTup crL).1=false->(crTup crL).2=false:=by fin_cases crL <;> decide
 unfold initColState initOk
 generalize br7Tup brL=bt;rcases bt with ⟨p0,p1,reqL0,reqL1⟩
 generalize crTup crL=ct at hcr ⊢;rcases ct with ⟨cL,reqCL⟩
 dsimp only at hcr ⊢;split_ifs with hcond
 . rw [Option.some.injEq,stOfCol_eq_iff _ _ _ _ _ _ si
     (by intro h;subst h;simp)
     (by rintro (h | h | h) <;> simp_all)
     (by rintro (h | h) <;> simp_all)]
   simp only [Bool.and_eq_true,beq_iff_eq] at hcond ⊢
   tauto
 . simp only [false_iff,Bool.and_eq_true,beq_iff_eq] at hcond ⊢
   tauto
lemma nextColState_eq_some_iff (mode:ColMode) (si:Fin 17) (col:Bool × Bool × Bool) (di:Fin 17) :
   (nextColState mode si col=some di)↔(col=((stTup di).1,(stTup di).2.1,(stTup di).2.2.1)∧edgeOk mode si di=true):=by
 rcases col with ⟨b0,b1,b2⟩
 cases mode
 all_goals unfold nextColState edgeOk
 all_goals generalize stTup si=ts
 all_goals rcases ts with ⟨p0,p1,p2,nd0,nd1,nd2⟩
 all_goals dsimp only
 all_goals split_ifs with hcond
 all_goals first | (generalize stTup di=td;rcases td with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [false_iff,Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hcond ⊢;rintro ⟨⟨rfl,rfl,rfl⟩,h⟩;tauto) | (rw [Option.some.injEq,stOfCol_eq_iff _ _ _ _ _ _ di (by intro h;cases h;simp) (by rintro (h | h | h) <;> (try cases h) <;> simp) (by rintro (h | h) <;> (try cases h) <;> simp)];generalize stTup di=td;rcases td with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hcond ⊢;exact ⟨fun ⟨e0,e1,e2,e3,e4,e5⟩=>by rw [e0,e1,e2,e3,e4,e5];simp_all;try (cases b1 <;> cases b2 <;> cases p1 <;> simp_all),fun ⟨⟨rfl,rfl,rfl⟩,h⟩=>by simp_all⟩)
def colDec (mode:ColMode) (col:Bool × Bool × Bool):ℕ:=match mode with
 | .plain | .int2zReq | .intOpt=>col.2.2.toNat
 | .intReq | .twoRow | .twoRowHit | .intZero=>0
def colWt (mode:ColMode) (col:Bool × Bool × Bool):ℕ:=match mode with
 | .int2zReq=>if col.2.2 then 1 else 2
 | _=>1
def runPrefixAt (brL:Fin 7) (crL:Fin 3) (modes:List ColMode)
   (s:Fin (modes.length+1)->Bool × Bool × Bool) :
   (k:ℕ)->k≤ modes.length->Option (Fin 17)
 | 0,_=>initColState brL crL (s ⟨0,by omega⟩)
 | k+1,hk=>Option.bind (runPrefixAt brL crL modes s k (by omega))
       (fun si=>nextColState (modes.get ⟨k,hk⟩) si (s ⟨k+1,by omega⟩))
lemma runPrefixAt_snoc_prefix (brL:Fin 7) (crL:Fin 3) (modes:List ColMode) (m:ColMode)
   (s:Fin (modes.length+1)->Bool × Bool × Bool)
   (s':Fin ((modes ++ [m]).length+1)->Bool × Bool × Bool)
   (hs:∀ i:Fin (modes.length+1),s' ⟨i.val,by simp only [List.length_append,List.length_singleton];omega⟩=s i)
   (k:ℕ) (hk:k≤ modes.length) :
   runPrefixAt brL crL (modes ++ [m]) s' k (by simp only [List.length_append,List.length_singleton];omega)=runPrefixAt brL crL modes s k hk:=by
 induction k with
 | zero=>
     unfold runPrefixAt;have h0:=hs ⟨0,by omega⟩;dsimp only at h0;rw [h0]
 | succ k ih=>
     unfold runPrefixAt;rw [ih (by omega)]
     have hget:(modes ++ [m]).get ⟨k,by simp only [List.length_append,List.length_singleton];omega⟩=modes.get ⟨k,hk⟩:=by
       simp [List.get_eq_getElem,List.getElem_append_left hk]
     have hsk:=hs ⟨k+1,by omega⟩;dsimp only at hsk;rw [hget,hsk]
def prefA0 {L:ℕ} (s:Fin L->Bool × Bool × Bool):ℕ:=∑ i:Fin L,(s i).1.toNat
def prefA1 {L:ℕ} (s:Fin L->Bool × Bool × Bool):ℕ:=∑ i:Fin L,(s i).2.1.toNat
def prefEC (modes:List ColMode) (s:Fin (modes.length+1)->Bool × Bool × Bool):ℕ:=∑ k:Fin modes.length,colDec (modes.get k) (s ⟨k.val+1,by omega⟩)
def prefWt (modes:List ColMode) (s:Fin (modes.length+1)->Bool × Bool × Bool):ℕ:=∏ k:Fin modes.length,colWt (modes.get k) (s ⟨k.val+1,by omega⟩)
def stripEC (modes:List ColMode) (s:Fin (modes.length+2)->Bool × Bool × Bool):ℕ:=∑ k:Fin modes.length,colDec (modes.get k) (s ⟨k.val+1,by omega⟩)
def stripWt (modes:List ColMode) (s:Fin (modes.length+2)->Bool × Bool × Bool):ℕ:=∏ k:Fin modes.length,colWt (modes.get k) (s ⟨k.val+1,by omega⟩)
def runStripOk (brL brR:Fin 7) (crL crR:Fin 3) (modes:List ColMode)
   (s:Fin (modes.length+2)->Bool × Bool × Bool):Bool:=
 let last:=s ⟨modes.length+1,by omega⟩
 (last.2.2==(crTup crR).1)&&match runPrefixAt brL crL modes (fun i=>s ⟨i.val,by omega⟩) modes.length le_rfl with
 | none=>false
 | some si=>finOk brR crR si last.1 last.2.1
lemma sum_fin_succ_fun {n:ℕ} {α:Type} [Fintype α] (F:(Fin (n+1)->α)->ℕ) :
   (∑ s:Fin (n+1)->α,F s)=∑ p:(Fin n->α) × α,F (Fin.snoc p.1 p.2):=by
 let e:(Fin n->α) × α ≃ (Fin (n+1)->α):={ toFun:=fun p=>Fin.snoc p.1 p.2,invFun:=fun s=>(Fin.init s,s (Fin.last n)),left_inv:=fun ⟨s,a⟩=>by ext i <;> simp [Fin.init,Fin.snoc],right_inv:=fun s=>Fin.snoc_init_self s }
 exact (Fintype.sum_equiv e _ _ (fun _=>rfl)).symm
lemma semSteps_eq_sum_prefix (brL:Fin 7) (crL:Fin 3) (modes:List ColMode) :
   ∀ (si:Fin 17) (a0 a1 ec:ℕ),semSteps modes (semInit brL crL) si a0 a1 ec=∑ s:Fin (modes.length+1)->Bool × Bool × Bool,if runPrefixAt brL crL modes s modes.length le_rfl=some si∧prefA0 s=a0∧prefA1 s=a1∧prefEC modes s=ec
         then prefWt modes s else 0:=by
 induction modes using List.reverseRecOn with
 | nil=>
     intro si a0 a1 ec;simp only [semSteps,List.length_nil,runPrefixAt,prefA0,prefA1,prefEC,prefWt]
     let e:(Bool × Bool × Bool) ≃ (Fin 1->Bool × Bool × Bool):={ toFun:=fun x _=>x,invFun:=fun s=>s 0,left_inv:=fun _=>rfl,right_inv:=fun s=>by funext i;fin_cases i;rfl }
     rw [← Fintype.sum_equiv e _ _ (fun _=>rfl)];unfold semInit;rw [Fintype.sum_prod_type]
     simp_rw [Fintype.sum_prod_type]
     refine sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>?_;simp only [Fintype.sum_bool,e,Equiv.coe_fn_mk,initColState_eq_some_iff]
     cases hcr:(crTup crL).1 <;>
       (simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,↓reduceIte,Nat.zero_add,Nat.add_zero];split_ifs with h1 h2 <;>
         simp_all [Bool.and_eq_true,beq_iff_eq])
 | append_singleton modes m ih=>
     intro di a0 a1 ec;rw [semSteps_append,semSteps];dsimp only [semSteps];unfold semStep
     let N:=(modes ++ [m]).length
     have hN:N=modes.length+1:=by simp [N]
     let eSnoc:(Fin (modes.length+1)->Bool × Bool × Bool) × (Bool × Bool × Bool) ≃
         (Fin (modes.length+2)->Bool × Bool × Bool):={ toFun:=fun p=>Fin.snoc p.1 p.2,invFun:=fun s=>(Fin.init s,s (Fin.last (modes.length+1))),left_inv:=fun ⟨s,a⟩=>by simp [Fin.init_snoc,Fin.snoc_last],right_inv:=fun s=>Fin.snoc_init_self s }
     let eN:(Fin (modes.length+1)->Bool × Bool × Bool) × (Bool × Bool × Bool) ≃
         (Fin (N+1)->Bool × Bool × Bool):=eSnoc.trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _))
     symm;rw [← Fintype.sum_equiv eN _ _ (fun _=>rfl),Fintype.sum_prod_type];have hterm:∀ (s:Fin (modes.length+1)->Bool × Bool × Bool) (col:Bool × Bool × Bool),
         let s':=eN (s,col)
         (if runPrefixAt brL crL (modes ++ [m]) s' (modes ++ [m]).length le_rfl=some di∧prefA0 s'=a0∧prefA1 s'=a1∧prefEC (modes ++ [m]) s'=ec
          then prefWt (modes ++ [m]) s' else 0)=(if col=((stTup di).1,(stTup di).2.1,(stTup di).2.2.1)∧stB0 di≤ a0∧stB1 di≤ a1∧edgeDec m di≤ ec
          then edgeWt m di*∑ si:Fin 17,if edgeOk m si di then
            (if runPrefixAt brL crL modes s modes.length le_rfl=some si∧prefA0 s=a0-stB0 di∧prefA1 s=a1-stB1 di∧prefEC modes s=ec-edgeDec m di
             then prefWt modes s else 0) else 0
          else 0):=by
       intro s col;dsimp only
       have hs_pref:∀ i:Fin (modes.length+1),eN (s,col) ⟨i.val,by simp only [N,List.length_append,List.length_singleton];omega⟩=s i:=by
         intro i;simp only [eN,eSnoc,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.arrowCongr_apply,finCongr_symm];exact Fin.snoc_castSucc (α:=fun _=>Bool × Bool × Bool) col s i
       have hs_last:eN (s,col) ⟨modes.length+1,by simp only [N,List.length_append,List.length_singleton];omega⟩=col:=by
         simp only [eN,eSnoc,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.arrowCongr_apply,finCongr_symm];exact Fin.snoc_last (α:=fun _=>Bool × Bool × Bool) col s
       have hrun:runPrefixAt brL crL (modes ++ [m]) (eN (s,col)) (modes ++ [m]).length le_rfl=Option.bind (runPrefixAt brL crL modes s modes.length le_rfl) (fun si=>nextColState m si col):=by
         have h1:∀ (k:ℕ) (hk:k≤ (modes ++ [m]).length),k=modes.length+1->runPrefixAt brL crL (modes ++ [m]) (eN (s,col)) k hk=Option.bind (runPrefixAt brL crL modes s modes.length le_rfl) (fun si=>nextColState m si col):=by
           intro k hk hkeq;subst hkeq;conv_lhs=>unfold runPrefixAt
           rw [runPrefixAt_snoc_prefix brL crL modes m s (eN (s,col)) hs_pref modes.length le_rfl]
           have hget:(modes ++ [m]).get ⟨modes.length,hk⟩=m:=by
             simp [List.get_eq_getElem]
           rw [hget,hs_last]
         exact h1 _ le_rfl (by simp)
       have hA0:prefA0 (eN (s,col))=prefA0 s+col.1.toNat:=by
         unfold prefA0;rw [← Equiv.sum_comp (finCongr (show modes.length+1+1=(modes ++ [m]).length+1 by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun i _=>congrArg (fun p=>p.1.toNat) (hs_pref i)
         . exact congrArg (fun p=>p.1.toNat) hs_last
       have hA1:prefA1 (eN (s,col))=prefA1 s+col.2.1.toNat:=by
         unfold prefA1;rw [← Equiv.sum_comp (finCongr (show modes.length+1+1=(modes ++ [m]).length+1 by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun i _=>congrArg (fun p=>p.2.1.toNat) (hs_pref i)
         . exact congrArg (fun p=>p.2.1.toNat) hs_last
       have hEC:prefEC (modes ++ [m]) (eN (s,col))=prefEC modes s+colDec m col:=by
         unfold prefEC;rw [← Equiv.sum_comp (finCongr (show modes.length+1=(modes ++ [m]).length by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun k _=>?_
           have hget:(modes ++ [m]).get (finCongr (show modes.length+1=(modes ++ [m]).length by simp) k.castSucc)=modes.get k:=by
             simp [List.get_eq_getElem,List.getElem_append_left k.isLt]
           have hs1:=hs_pref ⟨k.val+1,by omega⟩;have hidx:(⟨(finCongr (show modes.length+1=(modes ++ [m]).length by simp) k.castSucc).val+1,by omega⟩:Fin ((modes ++ [m]).length+1))=⟨k.val+1,by simp only [List.length_append,List.length_singleton];omega⟩:=Fin.ext rfl;rw [hget,hidx,hs1]
         . have hget:(modes ++ [m]).get (finCongr (show modes.length+1=(modes ++ [m]).length by simp) (Fin.last modes.length))=m:=by
             simp [List.get_eq_getElem]
           have hidx:(⟨(finCongr (show modes.length+1=(modes ++ [m]).length by simp) (Fin.last modes.length)).val+1,by omega⟩:Fin ((modes ++ [m]).length+1))=⟨modes.length+1,by simp⟩:=Fin.ext rfl;rw [hget,hidx,hs_last]
       have hWt:prefWt (modes ++ [m]) (eN (s,col))=prefWt modes s*colWt m col:=by
         unfold prefWt;rw [← Equiv.prod_comp (finCongr (show modes.length+1=(modes ++ [m]).length by simp)),Fin.prod_univ_castSucc]
         congr 1
         . refine prod_congr rfl fun k _=>?_
           have hget:(modes ++ [m]).get (finCongr (show modes.length+1=(modes ++ [m]).length by simp) k.castSucc)=modes.get k:=by
             simp [List.get_eq_getElem,List.getElem_append_left k.isLt]
           have hs1:=hs_pref ⟨k.val+1,by omega⟩;have hidx:(⟨(finCongr (show modes.length+1=(modes ++ [m]).length by simp) k.castSucc).val+1,by omega⟩:Fin ((modes ++ [m]).length+1))=⟨k.val+1,by simp only [List.length_append,List.length_singleton];omega⟩:=Fin.ext rfl;rw [hget,hidx,hs1]
         . have hget:(modes ++ [m]).get (finCongr (show modes.length+1=(modes ++ [m]).length by simp) (Fin.last modes.length))=m:=by
             simp [List.get_eq_getElem]
           have hidx:(⟨(finCongr (show modes.length+1=(modes ++ [m]).length by simp) (Fin.last modes.length)).val+1,by omega⟩:Fin ((modes ++ [m]).length+1))=⟨modes.length+1,by simp⟩:=Fin.ext rfl;rw [hget,hidx,hs_last]
       rw [hrun,hA0,hA1,hEC,hWt]
       cases hopt:runPrefixAt brL crL modes s modes.length le_rfl with
       | none=>
           simp only [Option.bind_none,reduceCtorEq,false_and,↓reduceIte,sum_const_zero,mul_zero,ite_self]
       | some si0=>
           simp only [Option.bind_some,nextColState_eq_some_iff,Option.some.injEq];have hsum_si:(∑ si:Fin 17,if edgeOk m si di=true then
               if si0=si∧prefA0 s=a0-stB0 di∧prefA1 s=a1-stB1 di∧prefEC modes s=ec-edgeDec m di
               then prefWt modes s else 0 else 0)=if edgeOk m si0 di=true∧prefA0 s=a0-stB0 di∧prefA1 s=a1-stB1 di∧prefEC modes s=ec-edgeDec m di then prefWt modes s else 0:=by
             rw [sum_eq_single si0]
             . split_ifs <;> tauto
             . intro si _ hne;split_ifs with h1 h2
               . exact absurd h2.1.symm hne
               . rfl
               . rfl
             . intro h;exact absurd (mem_univ si0) h
           rw [hsum_si]
           by_cases hcol:col=((stTup di).1,(stTup di).2.1,(stTup di).2.2.1)
           . subst hcol
             have hcdec:colDec m ((stTup di).1,(stTup di).2.1,(stTup di).2.2.1)=edgeDec m di:=by
               cases m <;> rfl
             have hcwt:colWt m ((stTup di).1,(stTup di).2.1,(stTup di).2.2.1)=edgeWt m di:=by
               cases m <;> rfl
             rw [hcdec,hcwt];have hst0:((stTup di).1,(stTup di).2.1,(stTup di).2.2.1).1.toNat=stB0 di:=rfl;have hst1:((stTup di).1,(stTup di).2.1,(stTup di).2.2.1).2.1.toNat=stB1 di:=rfl;rw [hst0,hst1];simp only [true_and]
             by_cases h1:edgeOk m si0 di=true∧prefA0 s+stB0 di=a0∧prefA1 s+stB1 di=a1∧prefEC modes s+edgeDec m di=ec
             . rw [if_pos h1,if_pos ⟨by omega,by omega,by omega⟩,if_pos ⟨h1.1,by omega,by omega,by omega⟩,mul_comm]
             . rw [if_neg h1]
               by_cases h2:stB0 di≤ a0∧stB1 di≤ a1∧edgeDec m di≤ ec
               . rw [if_pos h2,if_neg (fun h3=>h1 ⟨h3.1,by omega,by omega,by omega⟩),mul_zero]
               . rw [if_neg h2]
           . simp only [hcol,false_and,↓reduceIte]
     simp_rw [hterm]
     rw [sum_comm];rw [sum_eq_single ((stTup di).1,(stTup di).2.1,(stTup di).2.2.1)]
     . unfold shFn
       by_cases hle:stB0 di≤ a0∧stB1 di≤ a1∧edgeDec m di≤ ec
       . rw [if_pos hle]
         simp only [true_and,hle,↓reduceIte];rw [← mul_sum,sum_comm]
         exact congrArg (edgeWt m di*·) (sum_congr rfl fun si _=>by
           split_ifs with hok
           . exact (ih si (a0-stB0 di) (a1-stB1 di) (ec-edgeDec m di)).symm
           . simp)
       . rw [if_neg hle]
         simp only [true_and,hle,↓reduceIte,sum_const_zero,mul_zero]
     . intro col _ hne
       refine sum_eq_zero fun s _=>by rw [if_neg (by tauto)]
     . intro h;exact absurd (mem_univ _) h
lemma semFinish_semSteps_eq_sum (brL brR:Fin 7) (crL crR:Fin 3) (modes:List ColMode)
   (a0 a1 ec:ℕ) :
   semFinish (semSteps modes (semInit brL crL)) brR crR a0 a1 ec=∑ s:Fin (modes.length+2)->Bool × Bool × Bool,if runStripOk brL brR crL crR modes s=true∧prefA0 s=a0∧prefA1 s=a1∧stripEC modes s=ec
       then stripWt modes s else 0:=by
 symm;rw [sum_fin_succ_fun,Fintype.sum_prod_type];have hterm:∀ (s:Fin (modes.length+1)->Bool × Bool × Bool) (col:Bool × Bool × Bool),(if runStripOk brL brR crL crR modes (Fin.snoc s col)=true∧prefA0 (Fin.snoc s col)=a0∧prefA1 (Fin.snoc s col)=a1∧stripEC modes (Fin.snoc s col)=ec
      then stripWt modes (Fin.snoc s col) else 0)=(if col.2.2=(crTup crR).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1
      then ∑ si:Fin 17,if finOk brR crR si col.1 col.2.1=true then
        (if runPrefixAt brL crL modes s modes.length le_rfl=some si∧prefA0 s=a0-col.1.toNat∧prefA1 s=a1-col.2.1.toNat∧prefEC modes s=ec
         then prefWt modes s else 0) else 0
      else 0):=by
   intro s col
   have hinit:(fun i:Fin (modes.length+1)=>Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩)=s:=by
     funext i;have hi:(⟨i.val,Nat.lt_succ_of_lt i.isLt⟩:Fin (modes.length+2))=i.castSucc:=rfl;rw [hi,Fin.snoc_castSucc]
   have hlast:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨modes.length+1,by omega⟩=col:=by
     have hl:(⟨modes.length+1,by omega⟩:Fin (modes.length+2))=Fin.last (modes.length+1):=rfl;rw [hl,Fin.snoc_last]
   have hA0:prefA0 (Fin.snoc s col)=prefA0 s+col.1.toNat:=by
     unfold prefA0;rw [Fin.sum_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.snoc_last]
   have hA1:prefA1 (Fin.snoc s col)=prefA1 s+col.2.1.toNat:=by
     unfold prefA1;rw [Fin.sum_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.snoc_last]
   have hEC:stripEC modes (Fin.snoc s col)=prefEC modes s:=by
     unfold stripEC prefEC;refine sum_congr rfl fun k _=>?_;have hk:(⟨k.val+1,by omega⟩:Fin (modes.length+2))=(⟨k.val+1,by omega⟩:Fin (modes.length+1)).castSucc:=rfl
     have h1:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨k.val+1,by omega⟩=s ⟨k.val+1,by omega⟩:=by
       rw [hk,Fin.snoc_castSucc]
     exact congrArg (colDec _) h1
   have hWt:stripWt modes (Fin.snoc s col)=prefWt modes s:=by
     unfold stripWt prefWt;refine prod_congr rfl fun k _=>?_;have hk:(⟨k.val+1,by omega⟩:Fin (modes.length+2))=(⟨k.val+1,by omega⟩:Fin (modes.length+1)).castSucc:=rfl
     have h1:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨k.val+1,by omega⟩=s ⟨k.val+1,by omega⟩:=by
       rw [hk,Fin.snoc_castSucc]
     exact congrArg (colWt _) h1
   unfold runStripOk;dsimp only;rw [hlast,hinit,hA0,hA1,hEC,hWt]
   cases hopt:runPrefixAt brL crL modes s modes.length le_rfl with
   | none=>simp
   | some si0=>
       have hsum_si:(∑ si:Fin 17,if finOk brR crR si col.1 col.2.1=true then
           if some si0=some si∧prefA0 s=a0-col.1.toNat∧prefA1 s=a1-col.2.1.toNat∧prefEC modes s=ec then prefWt modes s else 0 else 0)=if finOk brR crR si0 col.1 col.2.1=true∧prefA0 s=a0-col.1.toNat∧prefA1 s=a1-col.2.1.toNat∧prefEC modes s=ec then prefWt modes s else 0:=by
         rw [sum_eq_single si0]
         . split_ifs <;> tauto
         . intro si _ hne;split_ifs with h1 h2
           . exact absurd (Option.some.inj h2.1).symm hne
           . rfl
           . rfl
         . intro h;exact absurd (mem_univ si0) h
       rw [hsum_si]
       have hcond:((col.2.2==(crTup crR).1&&finOk brR crR si0 col.1 col.2.1)=true∧prefA0 s+col.1.toNat=a0∧prefA1 s+col.2.1.toNat=a1∧prefEC modes s=ec)↔((col.2.2=(crTup crR).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1)∧(finOk brR crR si0 col.1 col.2.1=true∧prefA0 s=a0-col.1.toNat∧prefA1 s=a1-col.2.1.toNat∧prefEC modes s=ec)):=by
         simp only [Bool.and_eq_true,beq_iff_eq];constructor
         . rintro ⟨⟨h1,h2⟩,h3,h4,h5⟩
           exact ⟨⟨h1,by omega,by omega⟩,⟨h2,by omega,by omega,h5⟩⟩
         . rintro ⟨⟨h1,hle0,hle1⟩,⟨h2,h3,h4,h5⟩⟩
           exact ⟨⟨h1,h2⟩,by omega,by omega,h5⟩
       by_cases hc1:col.2.2=(crTup crR).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1
       . rw [if_pos hc1]
         by_cases hc2:finOk brR crR si0 col.1 col.2.1=true∧prefA0 s=a0-col.1.toNat∧prefA1 s=a1-col.2.1.toNat∧prefEC modes s=ec
         . rw [if_pos (hcond.mpr ⟨hc1,hc2⟩),if_pos hc2]
         . rw [if_neg (fun h=>hc2 (hcond.mp h).2),if_neg hc2]
       . rw [if_neg (fun h=>hc1 (hcond.mp h).1),if_neg hc1]
 simp_rw [hterm]
 rw [sum_comm,Fintype.sum_prod_type];unfold semFinish shFn;refine sum_congr rfl fun b0 _=>?_;rw [Fintype.sum_prod_type];refine sum_congr rfl fun b1 _=>?_;rw [Fintype.sum_bool]
 cases hcr:(crTup crR).1 <;>
   (simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,↓reduceIte,sum_const_zero,Nat.zero_add,Nat.add_zero,Nat.zero_le,and_true,Nat.sub_zero];
    split_ifs with hle
    . rw [sum_comm];refine sum_congr rfl fun si _=>?_
      split_ifs with hok
      . exact (semSteps_eq_sum_prefix brL crL modes si (a0-b0.toNat) (a1-b1.toNat) ec).symm
      . simp
    . simp)
lemma card_bool_sum_le:∀ (m k:ℕ),(univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=k)).card≤ m ^ k
 | m,0=>by
     rw [pow_zero];refine card_le_one.mpr fun v hv w hw=>?_;simp only [mem_filter,mem_univ,true_and,sum_eq_zero_iff] at hv hw;funext j;have hvj:(v j).toNat=0:=hv j trivial;have hwj:(w j).toNat=0:=hw j trivial
     cases hv':v j <;> cases hw':w j <;> simp_all
 | m,k+1=>by
     classical
     by_cases hm0:m=0
     . subst hm0
       have hS:univ.filter (fun v:Fin 0->Bool=>(∑ j:Fin 0,(v j).toNat)=k+1)=∅:=by
         rw [eq_empty_iff_forall_notMem];intro v hv;simp at hv
       rw [hS];simp
     . let S:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=k+1)
       let T:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=k)
       have hex:∀ v∈S,∃ j:Fin m,v j=true:=by
         intro v hv;simp only [S,mem_filter,mem_univ,true_and] at hv
         by_contra hnone;push Not at hnone
         have:∑ j:Fin m,(v j).toNat=0:=sum_eq_zero fun j _=>by
             cases hj:v j
             . rfl
             . exact absurd hj (hnone j)
         omega
       have hpos:0< m:=Nat.pos_of_ne_zero hm0
       let g:(Fin m->Bool)->Fin m × (Fin m->Bool):=fun v=>if h:v∈S then
           let j:=Classical.choose (hex v h)
           (j,Function.update v j false)
         else (⟨0,hpos⟩,v)
       have hmaps:∀ v∈S,g v∈(univ:Finset (Fin m)) ×ˢ T:=by
         intro v hv;simp only [g,dif_pos hv,mem_product,mem_univ,true_and,T,mem_filter];have hj:v (Classical.choose (hex v hv))=true:=Classical.choose_spec (hex v hv);have hsum:=(mem_filter.mp hv).2
         have hupd:∑ i:Fin m,(Function.update v (Classical.choose (hex v hv)) false i).toNat+1=∑ i:Fin m,(v i).toNat:=by
           rw [← add_sum_erase _ _ (mem_univ (Classical.choose (hex v hv))),← add_sum_erase _ _ (mem_univ (Classical.choose (hex v hv)))];have h1:(Function.update v (Classical.choose (hex v hv)) false (Classical.choose (hex v hv))).toNat=0:=by simp
           have h2:(v (Classical.choose (hex v hv))).toNat=1:=by simp [hj]
           have hrest:∑ i∈univ.erase (Classical.choose (hex v hv)),(Function.update v (Classical.choose (hex v hv)) false i).toNat=∑ i∈univ.erase (Classical.choose (hex v hv)),(v i).toNat:=sum_congr rfl fun i hi=>by
               rw [Function.update_of_ne (ne_of_mem_erase hi)]
           rw [h1,h2,hrest];omega
         omega
       have hinj:Set.InjOn g S:=by
         intro v hv w hw hvw;simp only [mem_coe] at hv hw;dsimp only [g] at hvw;rw [dif_pos hv,dif_pos hw] at hvw;rcases Prod.mk.inj hvw with ⟨hj_eq,hf_eq⟩;have hvj:v (Classical.choose (hex v hv))=true:=Classical.choose_spec (hex v hv);have hwj:w (Classical.choose (hex w hw))=true:=Classical.choose_spec (hex w hw);funext i
         by_cases hi:i=Classical.choose (hex v hv)
         . subst hi;rw [hvj,hj_eq,hwj]
         . have hiw:i≠Classical.choose (hex w hw):=by rw [← hj_eq];exact hi
           have:=congrFun hf_eq i;rwa [Function.update_of_ne hi,Function.update_of_ne hiw] at this
       calc S.card≤ ((univ:Finset (Fin m)) ×ˢ T).card:=card_le_card_of_injOn g hmaps hinj
         _=m*T.card:=by simp [card_product]
         _≤ m*m ^ k:=Nat.mul_le_mul_left m (card_bool_sum_le m k)
         _=m ^ (k+1):=by rw [pow_succ']
def modesMaxWt (modes:List ColMode):ℕ:=(modes.map fun m=>match m with | .int2zReq=>2 | _=>1).prod
lemma stripWt_le_modesMaxWt (modes:List ColMode) (s:Fin (modes.length+2)->Bool × Bool × Bool) :
   stripWt modes s≤ modesMaxWt modes:=by
 unfold stripWt modesMaxWt
 have hlen:(modes.map fun m=>match m with | .int2zReq=>2 | _=>1).prod=∏ k:Fin modes.length,match modes.get k with | .int2zReq=>2 | _=>1:=by
   rw [← List.prod_ofFn];congr 1;apply List.ext_getElem <;> simp
 rw [hlen];refine prod_le_prod' fun k _=>?_;unfold colWt;cases modes.get k <;> simp;split_ifs <;> omega
lemma semFinish_semSteps_le (brL brR:Fin 7) (crL crR:Fin 3) (modes:List ColMode)
   (a0 a1 ec:ℕ) :
   semFinish (semSteps modes (semInit brL crL)) brR crR a0 a1 ec≤ modesMaxWt modes*(modes.length+2) ^ (a0+a1+ec):=by
 rw [semFinish_semSteps_eq_sum]
 let m:=modes.length+2
 let P:(Fin m->Bool × Bool × Bool)->Prop:=fun s=>runStripOk brL brR crL crR modes s=true∧prefA0 s=a0∧prefA1 s=a1∧stripEC modes s=ec
 have hle1:(∑ s:Fin m->Bool × Bool × Bool,if P s then stripWt modes s else 0)≤ (univ.filter (fun s=>P s)).card*modesMaxWt modes:=by
   rw [← sum_filter]
   calc ∑ s∈univ.filter (fun s=>P s),stripWt modes s
      ≤ ∑ _∈univ.filter (fun s=>P s),modesMaxWt modes:=sum_le_sum fun s _=>stripWt_le_modesMaxWt modes s
     _=(univ.filter (fun s=>P s)).card*modesMaxWt modes:=by simp
 let isEcPos (i:Fin m):Bool:=if h:0< i.val∧i.val-1< modes.length then
     match modes.get ⟨i.val-1,h.2⟩ with
     | .plain | .int2zReq | .intOpt=>true
     | _=>false
   else false
 let proj:(Fin m->Bool × Bool × Bool)->(Fin m->Bool) × (Fin m->Bool) × (Fin m->Bool):=fun s=>(fun i=>(s i).1,fun i=>(s i).2.1,fun i=>if isEcPos i then (s i).2.2 else false)
 have hfixed:∀ s,runStripOk brL brR crL crR modes s=true->∀ i:Fin m,isEcPos i=false->(s i).2.2=if i.val=0 then (crTup crL).1
         else if h:i.val-1< modes.length then
           match modes.get ⟨i.val-1,h⟩ with | .intReq=>true | _=>false
         else (crTup crR).1:=by
   intro s hok i hne;unfold runStripOk at hok;dsimp only at hok;simp only [Bool.and_eq_true,beq_iff_eq] at hok
   cases hpref:runPrefixAt brL crL modes (fun j=>s ⟨j.val,by omega⟩) modes.length le_rfl with
   | none=>simp [hpref] at hok
   | some siEnd=>
       have hstep:∀ k (hk:k≤ modes.length),∃ si,runPrefixAt brL crL modes (fun j=>s ⟨j.val,by omega⟩) k hk=some si:=by
         intro k hk
         have hdown:∀ t,∀ (ht:t≤ modes.length),(∃ si,runPrefixAt brL crL modes (fun j=>s ⟨j.val,by omega⟩) t ht=some si)->∀ u (hu:u≤ t),∃ si,runPrefixAt brL crL modes (fun j=>s ⟨j.val,by omega⟩) u (by omega)=some si:=by
           intro t
           induction t with
           | zero=>
               intro _ hsome u hu;have hu0:u=0:=by omega
               subst hu0;exact hsome
           | succ t iht=>
               intro ht hsome u hu
               by_cases hut:u=t+1
               . subst hut;exact hsome
               . rcases hsome with ⟨si,hsi⟩
                 unfold runPrefixAt at hsi
                 cases hprev:runPrefixAt brL crL modes (fun j=>s ⟨j.val,by omega⟩) t (by omega) with
                 | none=>simp [hprev] at hsi
                 | some si'=>exact iht (by omega) ⟨si',hprev⟩ u (by omega)
         exact hdown modes.length le_rfl ⟨siEnd,hpref⟩ k hk
       have hilt:i.val< modes.length+2:=i.isLt
       by_cases hi0:i.val=0
       . rw [if_pos hi0]
         rcases hstep 0 (Nat.zero_le _) with ⟨si0,hsi0⟩;unfold runPrefixAt at hsi0;rw [initColState_eq_some_iff] at hsi0;have hi_eq:i=⟨0,by omega⟩:=Fin.ext hi0;rw [hi_eq];exact hsi0.1
       . rw [if_neg hi0]
         by_cases him:i.val-1< modes.length
         . rw [dif_pos him]
           have hi_eq:i=⟨(i.val-1)+1,by omega⟩:=Fin.ext (by dsimp only;omega);rcases hstep (i.val-1+1) (by omega) with ⟨si1,hsi1⟩;unfold runPrefixAt at hsi1
           cases hprev:runPrefixAt brL crL modes (fun j=>s ⟨j.val,by omega⟩) (i.val-1) (by omega) with
           | none=>simp [hprev] at hsi1
           | some si0=>
               rw [hprev,Option.bind_some] at hsi1;rw [nextColState_eq_some_iff] at hsi1;simp only [isEcPos,show 0< i.val∧i.val-1< modes.length from ⟨by omega,him⟩] at hne;have hs_eq:(s i).2.2=(s ⟨i.val-1+1,by omega⟩).2.2:=congrArg (fun x=>(s x).2.2) hi_eq;rw [hs_eq,show (s ⟨i.val-1+1,by omega⟩).2.2=(stTup si1).2.2.1 from congrArg (fun p=>p.2.2) hsi1.1];have hok2:=hsi1.2
               cases hmd:modes.get ⟨i.val-1,him⟩ <;> simp only [hmd] at hne hok2 ⊢
               all_goals try contradiction
               . unfold edgeOk at hok2;simp only [Bool.and_eq_true] at hok2;exact hok2.1.1.1.2
               . unfold edgeOk at hok2;simp only [Bool.and_eq_true,Bool.not_eq_true'] at hok2;tauto
               . unfold edgeOk at hok2;simp only [Bool.and_eq_true,Bool.not_eq_true'] at hok2;tauto
               . unfold edgeOk at hok2;simp only [Bool.and_eq_true,Bool.not_eq_true'] at hok2;tauto
         . rw [dif_neg him]
           have hi_eq:i=⟨modes.length+1,by omega⟩:=Fin.ext (by dsimp only;omega);rw [hi_eq];exact hok.1
 let F0:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=a0)
 let F1:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=a1)
 let F2:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=ec)
 have hmaps:∀ s∈univ.filter (fun s=>P s),proj s∈F0 ×ˢ (F1 ×ˢ F2):=by
   intro s hs;simp only [mem_filter,mem_univ,true_and,P] at hs;simp only [proj,mem_product,F0,F1,F2,mem_filter,mem_univ,true_and];refine ⟨hs.2.1,hs.2.2.1,?_⟩;rw [← hs.2.2.2];unfold stripEC
   have hsplit:∑ j:Fin m,(if isEcPos j=true then (s j).2.2 else false).toNat=∑ j∈(univ:Finset (Fin m)).filter (fun j=>0< j.val∧j.val-1< modes.length),(if isEcPos j=true then (s j).2.2 else false).toNat:=by
     symm;refine sum_subset (filter_subset _ _) fun j _ hnj=>?_;simp only [mem_filter,mem_univ,true_and] at hnj;have hne:isEcPos j=false:=dif_neg hnj;rw [hne];rfl
   rw [hsplit];symm;refine sum_bij (fun (k:Fin modes.length) _=>(⟨k.val+1,by omega⟩:Fin m)) ?_ ?_ ?_ ?_
   . intro k _;simp only [mem_filter,mem_univ,true_and];omega
   . intro k1 _ k2 _ h;apply Fin.ext;have:=congrArg Fin.val h;dsimp only at this;omega
   . intro j hj;simp only [mem_filter,mem_univ,true_and] at hj
     refine ⟨⟨j.val-1,hj.2⟩,mem_univ _,Fin.ext (by dsimp only;omega)⟩
   . intro k _
     have hk:0< (k.val+1)∧(k.val+1)-1< modes.length:=⟨by omega,by omega⟩;have hkeq:(⟨(k.val+1)-1,hk.2⟩:Fin modes.length)=k:=Fin.ext (by dsimp only;omega);simp only [isEcPos,dif_pos hk,hkeq,colDec]
     cases modes.get k <;> simp
 have hinj:Set.InjOn proj (univ.filter (fun s=>P s)):=by
   intro s hs t ht hst;simp only [mem_coe,mem_filter,mem_univ,true_and,P] at hs ht;simp only [proj,Prod.mk.injEq] at hst;funext i;have h1:=congrFun hst.1 i;have h2:=congrFun hst.2.1 i;have h3:=congrFun hst.2.2 i
   cases hpos:isEcPos i
   . have hs2:=hfixed s hs.1 i hpos
     have ht2:=hfixed t ht.1 i hpos;exact Prod.ext h1 (Prod.ext h2 (hs2.trans ht2.symm))
   . simp only [hpos,↓reduceIte] at h3
     exact Prod.ext h1 (Prod.ext h2 h3)
 have hcard:(univ.filter (fun s=>P s)).card≤ m ^ (a0+a1+ec):=by
   calc (univ.filter (fun s=>P s)).card
      ≤ (F0 ×ˢ (F1 ×ˢ F2)).card:=card_le_card_of_injOn proj hmaps hinj
     _=F0.card*(F1.card*F2.card):=by simp [card_product]
     _≤ m ^ a0*(m ^ a1*m ^ ec):=Nat.mul_le_mul (card_bool_sum_le m a0) (Nat.mul_le_mul (card_bool_sum_le m a1) (card_bool_sum_le m ec))
     _=m ^ (a0+a1+ec):=by rw [← pow_add,← pow_add,add_assoc]
 calc (∑ s:Fin m->Bool × Bool × Bool,if P s then stripWt modes s else 0)
    ≤ (univ.filter (fun s=>P s)).card*modesMaxWt modes:=hle1
   _≤ m ^ (a0+a1+ec)*modesMaxWt modes:=Nat.mul_le_mul_right _ hcard
   _=modesMaxWt modes*m ^ (a0+a1+ec):=mul_comm _ _
def rowStateSpec (brL:Fin 7) (crL:Fin 3) (t:ℕ) (st:RowState):Prop:=st.vp=encodeVec17 (semSteps (List.replicate t .plain) (semInit brL crL))
lemma initRowState_spec (brL:Fin 7) (crL:Fin 3) :
   rowStateSpec brL crL 1 (initRowState brL.val crL.val):=by
 unfold rowStateSpec initRowState;rw [makeInit7_encode brL crL];simp [stepPlain_encode,semSteps]
lemma stepRowState_spec {brL:Fin 7} {crL:Fin 3} {t:ℕ} {st:RowState}
   (hst:rowStateSpec brL crL t st) :
   rowStateSpec brL crL (t+1) (stepRowState st):=by
 unfold rowStateSpec at hst ⊢;unfold stepRowState;rw [hst,stepPlain_encode,List.replicate_succ',semSteps_append];rfl
def allStateGet (a:AllState) (brL:Fin 7) (crL:Fin 3):RowState:=
 let r:=a.get brL.val
 match crL.val with | 0=>r.x0 | 1=>r.x1 | _=>r.x2
lemma stepN_initAll_spec (k:ℕ) (brL:Fin 7) (crL:Fin 3) :
   rowStateSpec brL crL (k+1) (allStateGet (stepN k initAll) brL crL):=by
 have hgen:∀ (k t:ℕ) (a:AllState),(∀ brL crL,rowStateSpec brL crL t (allStateGet a brL crL))->∀ brL crL,rowStateSpec brL crL (t+k) (allStateGet (stepN k a) brL crL):=by
   intro k;induction k with
   | zero=>intro t a ha brL crL;simpa [stepN] using ha brL crL
   | succ k ih=>
       intro t a ha brL crL
       have hstep:∀ brL crL,rowStateSpec brL crL (t+1) (allStateGet (stepAll a) brL crL):=by
         intro br cr
         have hget:allStateGet (stepAll a) br cr=stepRowState (allStateGet a br cr):=by
           fin_cases br <;> fin_cases cr <;> rfl
         rw [hget];exact stepRowState_spec (ha br cr)
       have hres:=ih (t+1) (stepAll a) hstep brL crL;rwa [show t+1+k=t+(k+1) by omega] at hres
 have hinit:∀ brL crL,rowStateSpec brL crL 1 (allStateGet initAll brL crL):=by
   intro br cr
   have hget:allStateGet initAll br cr=initRowState br.val cr.val:=by
     fin_cases br <;> fin_cases cr <;> rfl
   rw [hget];exact initRowState_spec br cr
 have hres:=hgen k 1 initAll hinit brL crL;rwa [add_comm] at hres
lemma nat_mul_eq (a b:ℕ):Nat.mul a b=a*b:=rfl
lemma nat_sub_eq (a b:ℕ):Nat.sub a b=a-b:=rfl
lemma nat_div_eq (a b:ℕ):Nat.div a b=a / b:=rfl
lemma nat_mod_eq (a b:ℕ):Nat.mod a b=a % b:=rfl
lemma foldN1_add (n acc:ℕ) (f:ℕ->ℕ) :
   foldN1 n acc (fun k s=>Nat.add s (f k))=acc+∑ k∈range n,f k:=by
 induction n generalizing acc with
 | zero=>simp [foldN1]
 | succ n ih=>
     unfold foldN1;rw [ih,sum_range_succ];change (acc+f n)+_=_;omega
lemma foldPS_add (n:ℕ) (acc:PairSum) (f:ℕ->PairSum) :
   (foldPS n acc (fun k a=>PairSum.add a (f k))).s00=acc.s00+∑ k∈range n,(f k).s00∧(foldPS n acc (fun k a=>PairSum.add a (f k))).s01=acc.s01+∑ k∈range n,(f k).s01∧(foldPS n acc (fun k a=>PairSum.add a (f k))).i1 =acc.i1 +∑ k∈range n,(f k).i1 ∧(foldPS n acc (fun k a=>PairSum.add a (f k))).i2 =acc.i2 +∑ k∈range n,(f k).i2 ∧(foldPS n acc (fun k a=>PairSum.add a (f k))).j1 =acc.j1 +∑ k∈range n,(f k).j1 ∧(foldPS n acc (fun k a=>PairSum.add a (f k))).j2 =acc.j2 +∑ k∈range n,(f k).j2 ∧(foldPS n acc (fun k a=>PairSum.add a (f k))).k1 =acc.k1 +∑ k∈range n,(f k).k1 ∧(foldPS n acc (fun k a=>PairSum.add a (f k))).k2 =acc.k2 +∑ k∈range n,(f k).k2 ∧(foldPS n acc (fun k a=>PairSum.add a (f k))).l1 =acc.l1 +∑ k∈range n,(f k).l1 ∧(foldPS n acc (fun k a=>PairSum.add a (f k))).l2 =acc.l2 +∑ k∈range n,(f k).l2:=by
 induction n generalizing acc with
 | zero=>simp [foldPS]
 | succ n ih=>
     unfold foldPS;have h:=ih (PairSum.add acc (f n));simp only [PairSum.add,nat_add_eq,sum_range_succ] at h ⊢;rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩;exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
lemma foldl_corner_signed (cs:List CornerIE) (acc:ℕ × ℕ)
   (step:ℕ × ℕ->CornerIE->ℕ × ℕ) (val:CornerIE->ℤ)
   (hstep:∀ s c,c∈cs->((step s c).1:ℤ)-(step s c).2=(s.1:ℤ)-s.2+val c) :
   ((cs.foldl step acc).1:ℤ)-(cs.foldl step acc).2=(acc.1:ℤ)-acc.2+(cs.map val).sum:=by
 induction cs generalizing acc with
 | nil=>simp
 | cons c cs ih=>
     simp only [List.foldl_cons,List.map_cons,List.sum_cons];rw [ih (step acc c) (fun s x hx=>hstep s x (List.mem_cons_of_mem c hx)),hstep acc c (List.mem_cons_self ..)];ring
def ccH (i:Fin 4):Fin 3:=match i.val with | 0=>0 | 1=>2 | 2=>1 | _=>2
def ccV (i:Fin 4):Fin 3:=match i.val with | 0=>0 | 1=>1 | 2=>2 | _=>2
def ccD (i:Fin 4):ℕ:=match i.val with | 0=>0 | _=>1
def ccS (i:Fin 4):ℤ:=match i.val with | 3=>-1 | _=>1
lemma ccH_0:ccH 0=0:=rfl
lemma ccH_1:ccH 1=2:=rfl
lemma ccH_2:ccH 2=1:=rfl
lemma ccH_3:ccH 3=2:=rfl
lemma ccV_0:ccV 0=0:=rfl
lemma ccV_1:ccV 1=1:=rfl
lemma ccV_2:ccV 2=2:=rfl
lemma ccV_3:ccV 3=2:=rfl
lemma ccD_0:ccD 0=0:=rfl
lemma ccD_1:ccD 1=1:=rfl
lemma ccD_2:ccD 2=1:=rfl
lemma ccD_3:ccD 3=1:=rfl
lemma ccS_0:ccS 0=1:=rfl
lemma ccS_1:ccS 1=1:=rfl
lemma ccS_2:ccS 2=1:=rfl
lemma ccS_3:ccS 3=-1:=rfl
lemma mat3_getM_00 (m:Mat3):m.getM 0 0=m.m00:=rfl
lemma mat3_getM_01 (m:Mat3):m.getM 0 1=m.m01:=rfl
lemma mat3_getM_02 (m:Mat3):m.getM 0 2=m.m02:=rfl
lemma mat3_getM_10 (m:Mat3):m.getM 1 0=m.m10:=rfl
lemma mat3_getM_11 (m:Mat3):m.getM 1 1=m.m11:=rfl
lemma mat3_getM_12 (m:Mat3):m.getM 1 2=m.m12:=rfl
lemma mat3_getM_20 (m:Mat3):m.getM 2 0=m.m20:=rfl
lemma mat3_getM_21 (m:Mat3):m.getM 2 1=m.m21:=rfl
lemma mat3_getM_22 (m:Mat3):m.getM 2 2=m.m22:=rfl
def polyMulZ (p q:Poly4) (d:ℕ):ℤ:=∑ r∈range (d+1),(p.getC r:ℤ)*(q.getC (d-r):ℤ)
def halfA (mt mr:Mat3) (i0 i2:Fin 4) (d:ℕ):ℤ:=∑ i1:Fin 4,if ccD i1≤ d then
   ccS i1*polyMulZ (mt.getM (ccH i0) (ccH i1)) (mr.getM (ccV i1) (ccV i2)) (d-ccD i1) else 0
def halfB (mb ml:Mat3) (i0 i2:Fin 4) (d:ℕ):ℤ:=∑ i3:Fin 4,if ccD i3≤ d then
   ccS i3*polyMulZ (mb.getM (ccH i3) (ccH i2)) (ml.getM (ccV i0) (ccV i3)) (d-ccD i3) else 0
def traceExact (mt mb ml mr:Mat3) (tc:ℕ):ℤ:=∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,ccS i0*ccS i1*ccS i2*ccS i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc then
       ((mt.getM (ccH i0) (ccH i1)).getC eT:ℤ)*((mb.getM (ccH i3) (ccH i2)).getC eB:ℤ)*((ml.getM (ccV i0) (ccV i3)).getC eL:ℤ)*((mr.getM (ccV i1) (ccV i2)).getC eR:ℤ)
     else 0
lemma traceExact_eq_zero_of_nz {mt mb ml mr:Mat3} {tc:ℕ} (htc:tc≤ 3)
   (ht:mt.NzValid) (hb:mb.NzValid) (hl:ml.NzValid) (hr:mr.NzValid)
   (h:mt.nz=false∨mb.nz=false∨ml.nz=false∨mr.nz=false) :
   traceExact mt mb ml mr tc=0:=by
 unfold traceExact;refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_
 suffices h0:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc then
         ((mt.getM (ccH i0) (ccH i1)).getC eT:ℤ)*((mb.getM (ccH i3) (ccH i2)).getC eB:ℤ)*((ml.getM (ccV i0) (ccV i3)).getC eL:ℤ)*((mr.getM (ccV i1) (ccV i2)).getC eR:ℤ)
       else 0)=0 by rw [h0,mul_zero]
 refine sum_eq_zero fun eT heT=>sum_eq_zero fun eB heB=>sum_eq_zero fun eL heL=>sum_eq_zero fun eR heR=>?_;simp only [mem_range] at heT heB heL heR;split_ifs
 . rcases h with h' | h' | h' | h'
   . rw [ht h' _ _ eT (by omega)];simp
   . rw [hb h' _ _ eB (by omega)];simp
   . rw [hl h' _ _ eL (by omega)];simp
   . rw [hr h' _ _ eR (by omega)];simp
 . rfl
lemma traceExact_eq_halves (mt mb ml mr:Mat3) (tc:ℕ) :
   traceExact mt mb ml mr tc=∑ i0:Fin 4,∑ i2:Fin 4,if ccD i0+ccD i2≤ tc then
         ccS i0*ccS i2*∑ d∈range (tc-ccD i0-ccD i2+1),halfA mt mr i0 i2 d*halfB mb ml i0 i2 (tc-ccD i0-ccD i2-d)
       else 0:=by
 unfold traceExact;refine sum_congr rfl fun i0 _=>?_;rw [sum_comm];refine sum_congr rfl fun i2 _=>?_
 by_cases hle:ccD i0+ccD i2≤ tc
 . rw [if_pos hle]
   let rem:=tc-ccD i0-ccD i2
   have hrhs:∑ d∈range (rem+1),halfA mt mr i0 i2 d*halfB mb ml i0 i2 (rem-d)=∑ i1:Fin 4,∑ i3:Fin 4,ccS i1*ccS i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc then
             ((mt.getM (ccH i0) (ccH i1)).getC eT:ℤ)*((mb.getM (ccH i3) (ccH i2)).getC eB:ℤ)*((ml.getM (ccV i0) (ccV i3)).getC eL:ℤ)*((mr.getM (ccV i1) (ccV i2)).getC eR:ℤ)
           else 0:=by
     have h1:∀ d∈range (rem+1),halfA mt mr i0 i2 d*halfB mb ml i0 i2 (rem-d)=∑ i1:Fin 4,∑ i3:Fin 4,ccS i1*ccS i3*(if ccD i1≤ d∧ccD i3≤ rem-d then
             polyMulZ (mt.getM (ccH i0) (ccH i1)) (mr.getM (ccV i1) (ccV i2)) (d-ccD i1)*polyMulZ (mb.getM (ccH i3) (ccH i2)) (ml.getM (ccV i0) (ccV i3)) (rem-d - ccD i3)
            else 0):=by
       intro d _;unfold halfA halfB;rw [sum_mul];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_
       by_cases hc1:ccD i1≤ d <;> by_cases hc2:ccD i3≤ rem-d
       . simp [hc1,hc2];ring
       . simp [hc1,hc2]
       . simp [hc1,hc2]
       . simp [hc1,hc2]
     rw [sum_congr rfl h1,sum_comm];refine sum_congr rfl fun i1 _=>?_;rw [sum_comm];refine sum_congr rfl fun i3 _=>?_;rw [← mul_sum];congr 1;have hinner:∀ (pT pB pL pR:Poly4),(∑ d∈range (rem+1),if ccD i1≤ d∧ccD i3≤ rem-d then
             polyMulZ pT pR (d-ccD i1)*polyMulZ pB pL (rem-d - ccD i3)
           else 0)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc then
             (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC eL:ℤ)*(pR.getC eR:ℤ)
           else 0:=by
       intro pT pB pL pR;have hstep:∀ d∈range (rem+1),(if ccD i1≤ d∧ccD i3≤ rem-d then
             polyMulZ pT pR (d-ccD i1)*polyMulZ pB pL (rem-d - ccD i3) else 0)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i1+eT+eR=d∧ccD i3+eB+eL=rem-d then
               (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC eL:ℤ)*(pR.getC eR:ℤ)
             else 0:=by
         intro d hd;simp only [mem_range] at hd;split_ifs with hc
         . unfold polyMulZ
           rw [sum_mul];have h2:∑ eT∈range (d-ccD i1+1),((pT.getC eT:ℤ)*(pR.getC (d-ccD i1-eT):ℤ))*∑ eB∈range (rem-d - ccD i3+1),(pB.getC eB:ℤ)*(pL.getC (rem-d - ccD i3-eB):ℤ)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),if eT≤ d-ccD i1∧eB≤ rem-d - ccD i3 then
                   (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC (rem-d - ccD i3-eB):ℤ)*(pR.getC (d-ccD i1-eT):ℤ)
                 else 0:=by
             have hsub1:range (d-ccD i1+1)⊆range (tc+1):=by
               intro x hx;simp only [mem_range] at hx ⊢;omega
             rw [← sum_subset hsub1]
             . refine sum_congr rfl fun eT heT=>?_
               simp only [mem_range] at heT;rw [mul_sum]
               have hsub2:range (rem-d - ccD i3+1)⊆range (tc+1):=by
                 intro x hx;simp only [mem_range] at hx ⊢;omega
               rw [← sum_subset hsub2]
               . refine sum_congr rfl fun eB heB=>?_
                 simp only [mem_range] at heB;rw [if_pos (by omega)];ring
               . intro eB heB hne;simp only [mem_range] at heB hne;rw [if_neg (by omega)]
             . intro eT heT hne;simp only [mem_range] at heT hne
               refine sum_eq_zero fun eB _=>by rw [if_neg (by omega)]
           rw [h2];refine sum_congr rfl fun eT heT=>sum_congr rfl fun eB heB=>?_;simp only [mem_range] at heT heB
           by_cases htb:eT≤ d-ccD i1∧eB≤ rem-d - ccD i3
           . rw [if_pos htb];symm
             rw [sum_eq_single (rem-d - ccD i3-eB)]
             . rw [sum_eq_single (d-ccD i1-eT)]
               . rw [if_pos (by omega)]
               . intro eR _ hne;rw [if_neg (by omega)]
               . intro h;exact absurd (mem_range.mpr (by omega)) h
             . intro eL _ hne;refine sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
             . intro h;exact absurd (mem_range.mpr (by omega)) h
           . rw [if_neg htb];symm
             refine sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
         . symm;refine sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
       rw [sum_congr rfl hstep];rw [sum_comm];refine sum_congr rfl fun eT heT=>?_;rw [sum_comm];refine sum_congr rfl fun eB heB=>?_;rw [sum_comm];refine sum_congr rfl fun eL heL=>?_;rw [sum_comm];refine sum_congr rfl fun eR heR=>?_
       by_cases heq:ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc
       . rw [if_pos heq,sum_eq_single (ccD i1+eT+eR)]
         . rw [if_pos (by omega)]
         . intro d _ hne;rw [if_neg (by omega)]
         . intro h;exact absurd (mem_range.mpr (by omega)) h
       . rw [if_neg heq];refine sum_eq_zero fun d hd=>?_
         simp only [mem_range] at hd;rw [if_neg (by omega)]
     exact hinner _ _ _ _
   rw [hrhs,mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>by ring
 . rw [if_neg hle]
   refine sum_eq_zero fun i1 _=>sum_eq_zero fun i3 _=>?_
   suffices h0:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc then
           ((mt.getM (ccH i0) (ccH i1)).getC eT:ℤ)*((mb.getM (ccH i3) (ccH i2)).getC eB:ℤ)*((ml.getM (ccV i0) (ccV i3)).getC eL:ℤ)*((mr.getM (ccV i1) (ccV i2)).getC eR:ℤ)
         else 0)=0 by rw [h0,mul_zero]
   refine sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
lemma traceExact_0 (mt mb ml mr:Mat3) :
   traceExact mt mb ml mr 0=(mt.m00.c0:ℤ)*mb.m00.c0*ml.m00.c0*mr.m00.c0:=by
 rw [traceExact_eq_halves];simp only [Fin.sum_univ_four,ccD_0,ccD_1,ccD_2,ccD_3,ccS_0,ccS_1,ccS_2,ccS_3,halfA,halfB,polyMulZ,ccH_0,ccH_1,ccH_2,ccH_3,ccV_0,ccV_1,ccV_2,ccV_3,sum_range_one,mat3_getM_00,Poly4.getC,Nat.reduceAdd,Nat.sub_zero,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte];ring
lemma traceExact_1 (mt mb ml mr:Mat3) :
   traceExact mt mb ml mr 1=(((mt.m00.c1:ℤ)*mb.m00.c0+mt.m00.c0*mb.m00.c1)*(ml.m00.c0*mr.m00.c0)+(mt.m00.c0*mb.m00.c0)*(ml.m00.c1*mr.m00.c0+ml.m00.c0*mr.m00.c1)+(mt.m20.c0*mb.m00.c0)*(ml.m10.c0*mr.m00.c0)+(mt.m10.c0*mb.m00.c0)*(ml.m20.c0*mr.m00.c0)+(mt.m02.c0*mb.m00.c0)*(ml.m00.c0*mr.m10.c0)+(mt.m01.c0*mb.m00.c0)*(ml.m00.c0*mr.m20.c0)+(mt.m00.c0*mb.m02.c0)*(ml.m00.c0*mr.m01.c0)+(mt.m00.c0*mb.m01.c0)*(ml.m00.c0*mr.m02.c0)+(mt.m00.c0*mb.m20.c0)*(ml.m01.c0*mr.m00.c0)+(mt.m00.c0*mb.m10.c0)*(ml.m02.c0*mr.m00.c0)) -
     ((mt.m20.c0*mb.m00.c0)*(ml.m20.c0*mr.m00.c0)+(mt.m02.c0*mb.m00.c0)*(ml.m00.c0*mr.m20.c0)+(mt.m00.c0*mb.m02.c0)*(ml.m00.c0*mr.m02.c0)+(mt.m00.c0*mb.m20.c0)*(ml.m02.c0*mr.m00.c0)):=by
 rw [traceExact_eq_halves];simp only [Fin.sum_univ_four,ccD_0,ccD_1,ccD_2,ccD_3,ccS_0,ccS_1,ccS_2,ccS_3,halfA,halfB,polyMulZ,ccH_0,ccH_1,ccH_2,ccH_3,ccV_0,ccV_1,ccV_2,ccV_3,sum_range_succ,range_zero,sum_empty,zero_add,mat3_getM_00,mat3_getM_01,mat3_getM_02,mat3_getM_10,mat3_getM_11,mat3_getM_12,mat3_getM_20,mat3_getM_21,mat3_getM_22,Poly4.getC,Nat.reduceAdd,Nat.reduceSub,Nat.sub_zero,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte];ring
def validB (t dtp:ℕ):Option ℕ:=
 let bp:=t+dtp
 if bp≤ 4∨11≤ bp then none else some (bp-5)
def UnpFullNzValid (t:UnpFull):Prop:=∀ (i j:ℕ) (a0 a1:ℕ),(((t.get i).get j).getA a0 a1).NzValid
def cornerExact (c:CornerIE) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ):ℤ:=if 6≤ c.cs00+cExtra then 0 else
 let rem:=5-c.cs00-cExtra
 let maxTc:=3-cExtra
 let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
 let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
 ∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ maxTc then
     match validB t0 c.dt0p,validB t1 c.dt1p,validB l0 c.dl0p,validB l1 c.dl1p with
     | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
           traceExact (aT.getA t0 t1) (aB.getA b1 b0) (aL.getA l0 l1) (aR.getA r1 r0)
             (rem-(t0+t1+l0+l1))
         else 0
     | _,_,_,_=>0
   else 0
def tbTerm (aT aB:Arr21 Mat3) (dt0p dt1p t0 t1:ℕ):PairSum:=match validB t0 dt0p,validB t1 dt1p with
 | some b0,some b1=>if b0+b1≤ 5 then
       let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0
       if !mt.nz||!mb.nz then PairSum.zero else
       let t00:=mt.m00;let b00:=mb.m00
       ⟨t00.c0*b00.c0,t00.c1*b00.c0+t00.c0*b00.c1,mt.m10.c0*b00.c0,mt.m20.c0*b00.c0,mt.m01.c0*b00.c0,mt.m02.c0*b00.c0,t00.c0*mb.m01.c0,t00.c0*mb.m02.c0,t00.c0*mb.m10.c0,t00.c0*mb.m20.c0⟩
     else PairSum.zero
 | _,_=>PairSum.zero
def lrTerm (aL aR:Arr21 Mat3) (dl0p dl1p l0 l1:ℕ):PairSum:=match validB l0 dl0p,validB l1 dl1p with
 | some r0,some r1=>if r0+r1≤ 5 then
       let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0
       if !ml.nz||!mr.nz then PairSum.zero else
       let l00:=ml.m00;let r00:=mr.m00
       ⟨l00.c0*r00.c0,l00.c1*r00.c0+l00.c0*r00.c1,ml.m10.c0*r00.c0,ml.m20.c0*r00.c0,l00.c0*mr.m10.c0,l00.c0*mr.m20.c0,l00.c0*mr.m01.c0,l00.c0*mr.m02.c0,ml.m01.c0*r00.c0,ml.m02.c0*r00.c0⟩
     else PairSum.zero
 | _,_=>PairSum.zero
lemma pairSum_add_zero (a:PairSum):PairSum.add a PairSum.zero=a:=by
 cases a;simp [PairSum.add,PairSum.zero]
lemma sumTB_eq_fold (aT aB:Arr21 Mat3) (dt0p dt1p u:ℕ) :
   sumTB aT aB dt0p dt1p u=foldPS (u+1) PairSum.zero (fun t0 acc=>PairSum.add acc (tbTerm aT aB dt0p dt1p t0 (u-t0))):=by
 unfold sumTB
 congr 1;funext t0 acc
 unfold tbTerm validB;simp only [nat_add_eq,nat_sub_eq,nat_mul_eq,Bool.or_eq_true,Nat.ble_eq]
 by_cases h1:t0+dt0p≤ 4∨11≤ t0+dt0p
 . rw [if_pos (Or.inl (Or.inl h1)),if_pos h1];exact (pairSum_add_zero acc).symm
 . by_cases h2:u-t0+dt1p≤ 4∨11≤ u-t0+dt1p
   . have h12:(((t0+dt0p≤ 4∨11≤ t0+dt0p)∨u-t0+dt1p≤ 4)∨11≤ u-t0+dt1p):=by tauto
     rw [if_pos h12,if_neg h1,if_pos h2];exact (pairSum_add_zero acc).symm
   . have h12:¬ (((t0+dt0p≤ 4∨11≤ t0+dt0p)∨u-t0+dt1p≤ 4)∨11≤ u-t0+dt1p):=by tauto
     rw [if_neg h12,if_neg h1,if_neg h2];dsimp only
     by_cases h3:t0+dt0p-5+(u-t0+dt1p-5)≤ 5
     . rw [if_neg (by omega),if_pos h3]
       by_cases h4:(!(aT.getA t0 (u-t0)).nz||!(aB.getA (u-t0+dt1p-5) (t0+dt0p-5)).nz)=true
       . rw [if_pos (by simpa using h4),if_pos (by simpa using h4)];exact (pairSum_add_zero acc).symm
       . rw [if_neg (by simpa using h4),if_neg (by simpa using h4)]
     . rw [if_pos (by omega),if_neg h3];exact (pairSum_add_zero acc).symm
lemma sumLR_eq_fold (aL aR:Arr21 Mat3) (dl0p dl1p v:ℕ) :
   sumLR aL aR dl0p dl1p v=foldPS (v+1) PairSum.zero (fun l0 acc=>PairSum.add acc (lrTerm aL aR dl0p dl1p l0 (v-l0))):=by
 unfold sumLR
 congr 1;funext l0 acc
 unfold lrTerm validB;simp only [nat_add_eq,nat_sub_eq,nat_mul_eq,Bool.or_eq_true,Nat.ble_eq]
 by_cases h1:l0+dl0p≤ 4∨11≤ l0+dl0p
 . rw [if_pos (Or.inl (Or.inl h1)),if_pos h1];exact (pairSum_add_zero acc).symm
 . by_cases h2:v-l0+dl1p≤ 4∨11≤ v-l0+dl1p
   . have h12:(((l0+dl0p≤ 4∨11≤ l0+dl0p)∨v-l0+dl1p≤ 4)∨11≤ v-l0+dl1p):=by tauto
     rw [if_pos h12,if_neg h1,if_pos h2];exact (pairSum_add_zero acc).symm
   . have h12:¬ (((l0+dl0p≤ 4∨11≤ l0+dl0p)∨v-l0+dl1p≤ 4)∨11≤ v-l0+dl1p):=by tauto
     rw [if_neg h12,if_neg h1,if_neg h2];dsimp only
     by_cases h3:l0+dl0p-5+(v-l0+dl1p-5)≤ 5
     . rw [if_neg (by omega),if_pos h3]
       by_cases h4:(!(aL.getA l0 (v-l0)).nz||!(aR.getA (v-l0+dl1p-5) (l0+dl0p-5)).nz)=true
       . rw [if_pos (by simpa using h4),if_pos (by simpa using h4)];exact (pairSum_add_zero acc).symm
       . rw [if_neg (by simpa using h4),if_neg (by simpa using h4)]
     . rw [if_pos (by omega),if_neg h3];exact (pairSum_add_zero acc).symm
lemma pairDot0_bilinear (aT aB aL aR:Arr21 Mat3) (dt0p dt1p dl0p dl1p u v:ℕ)
   (hT:∀ x y,(aT.getA x y).NzValid) (hB:∀ x y,(aB.getA x y).NzValid)
   (hL:∀ x y,(aL.getA x y).NzValid) (hR:∀ x y,(aR.getA x y).NzValid) :
   (((sumTB aT aB dt0p dt1p u).s00*(sumLR aL aR dl0p dl1p v).s00:ℕ):ℤ)=∑ t0∈range (u+1),∑ l0∈range (v+1),match validB t0 dt0p,validB (u-t0) dt1p,validB l0 dl0p,validB (v-l0) dl1p with
       | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
             traceExact (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 0
           else 0
       | _,_,_,_=>0:=by
 rw [sumTB_eq_fold,sumLR_eq_fold];have htb:=(foldPS_add (u+1) PairSum.zero (fun t0=>tbTerm aT aB dt0p dt1p t0 (u-t0))).1;have hlr:=(foldPS_add (v+1) PairSum.zero (fun l0=>lrTerm aL aR dl0p dl1p l0 (v-l0))).1;rw [htb,hlr];simp only [PairSum.zero,Nat.zero_add,Nat.cast_mul,Nat.cast_sum];rw [sum_mul];refine sum_congr rfl fun t0 _=>?_;rw [mul_sum];refine sum_congr rfl fun l0 _=>?_;unfold tbTerm lrTerm
 cases validB t0 dt0p <;> cases validB (u-t0) dt1p <;> cases validB l0 dl0p <;> cases validB (v-l0) dl1p
 all_goals try (simp [PairSum.zero])
 rename_i b0 b1 r0 r1
 by_cases hbr:b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos hbr.1,if_pos hbr.2,if_pos hbr]
   by_cases hnz:((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false)∨((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false)
   . have hzero:traceExact (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 0=0:=by
       apply traceExact_eq_zero_of_nz (by omega) (hT _ _) (hB _ _) (hL _ _) (hR _ _)
       tauto
     rw [hzero];rcases hnz with h1 | h2
     . rw [if_pos h1];simp
     . rw [if_pos h2];simp
   . have h1:¬ ((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false):=fun h=>hnz (Or.inl h)
     have h2:¬ ((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false):=fun h=>hnz (Or.inr h);rw [if_neg h1,if_neg h2];simp only [traceExact_0,Nat.cast_mul];ring
 . rw [if_neg hbr];by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5
   . exact absurd ⟨h1,h2⟩ hbr
   . simp [h1,h2]
   . simp [h1,h2]
   . simp [h1,h2]
lemma pairDot1_bilinear (aT aB aL aR:Arr21 Mat3) (dt0p dt1p dl0p dl1p u v:ℕ)
   (hT:∀ x y,(aT.getA x y).NzValid) (hB:∀ x y,(aB.getA x y).NzValid)
   (hL:∀ x y,(aL.getA x y).NzValid) (hR:∀ x y,(aR.getA x y).NzValid) :
   let d:=pairDot1 (sumTB aT aB dt0p dt1p u) (sumLR aL aR dl0p dl1p v)
   (d.1:ℤ)-d.2=∑ t0∈range (u+1),∑ l0∈range (v+1),match validB t0 dt0p,validB (u-t0) dt1p,validB l0 dl0p,validB (v-l0) dl1p with
       | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
             traceExact (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 1
           else 0
       | _,_,_,_=>0:=by
 dsimp only;rw [sumTB_eq_fold,sumLR_eq_fold];have htb:=foldPS_add (u+1) PairSum.zero (fun t0=>tbTerm aT aB dt0p dt1p t0 (u-t0));have hlr:=foldPS_add (v+1) PairSum.zero (fun l0=>lrTerm aL aR dl0p dl1p l0 (v-l0));rcases htb with ⟨ht0,ht1,hti1,hti2,htj1,htj2,htk1,htk2,htl1,htl2⟩;rcases hlr with ⟨hl0,hl1,hli1,hli2,hlj1,hlj2,hlk1,hlk2,hll1,hll2⟩;unfold pairDot1;dsimp only;rw [ht0,ht1,hti1,hti2,htj1,htj2,htk1,htk2,htl1,htl2,hl0,hl1,hli1,hli2,hlj1,hlj2,hlk1,hlk2,hll1,hll2];simp only [PairSum.zero,Nat.zero_add,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
 have hdist:∀ (F G:ℕ->ℤ),(∑ t0∈range (u+1),F t0)*(∑ l0∈range (v+1),G l0)=∑ t0∈range (u+1),∑ l0∈range (v+1),F t0*G l0:=by
   intro F G;rw [sum_mul];refine sum_congr rfl fun t0 _=>mul_sum ..
 simp only [hdist,← sum_add_distrib,← sum_sub_distrib];refine sum_congr rfl fun t0 _=>sum_congr rfl fun l0 _=>?_;unfold tbTerm lrTerm
 cases validB t0 dt0p <;> cases validB (u-t0) dt1p <;> cases validB l0 dl0p <;> cases validB (v-l0) dl1p
 all_goals try (simp [PairSum.zero])
 rename_i b0 b1 r0 r1
 by_cases hbr:b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos hbr.1,if_pos hbr.2,if_pos hbr]
   by_cases hnz:((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false)∨((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false)
   . have hzero:traceExact (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 1=0:=by
       apply traceExact_eq_zero_of_nz (by omega) (hT _ _) (hB _ _) (hL _ _) (hR _ _)
       tauto
     rw [hzero];rcases hnz with h1 | h2
     . rw [if_pos h1];simp
     . rw [if_pos h2];simp
   . have h1:¬ ((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false):=fun h=>hnz (Or.inl h)
     have h2:¬ ((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false):=fun h=>hnz (Or.inr h);rw [if_neg h1,if_neg h2];simp only [traceExact_1,Nat.cast_add,Nat.cast_mul];try ring
 . rw [if_neg hbr];by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5
   . exact absurd ⟨h1,h2⟩ hbr
   . simp [h1,h2]
   . simp [h1,h2]
   . simp [h1,h2]
lemma sum_4_by_u_v (rem:ℕ) (f:ℕ->ℕ->ℕ->ℕ->ℤ) :
   (∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1=rem then f t0 t1 l0 l1 else 0)=∑ u∈range (rem+1),∑ t0∈range (u+1),∑ l0∈range (rem-u+1),f t0 (u-t0) l0 (rem-u - l0):=by
 have h1:∀ t0 t1 l0 l1,(if t0+t1+l0+l1=rem then f t0 t1 l0 l1 else 0)=∑ u∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0:=by
   intro t0 t1 l0 l1
   by_cases h:t0+t1+l0+l1=rem
   . rw [if_pos h,sum_eq_single (t0+t1)]
     . rw [if_pos (by omega)]
     . intro u _ hne;rw [if_neg (by omega)]
     . intro hn;exact absurd (mem_range.mpr (by omega)) hn
   . rw [if_neg h];symm;refine sum_eq_zero fun u hu=>?_
     simp only [mem_range] at hu;rw [if_neg (by omega)]
 simp_rw [h1]
 have hswap:(∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),∑ u∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)=∑ u∈range (rem+1),∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0:=by
   trans (∑ t0∈range (rem+1),∑ u∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
   . refine sum_congr rfl fun t0 _=>?_
     trans (∑ t1∈range (rem+1),∑ u∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
     . refine sum_congr rfl fun t1 _=>?_
       trans (∑ l0∈range (rem+1),∑ u∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
       . refine sum_congr rfl fun l0 _=>sum_comm
       . exact sum_comm
     . exact sum_comm
   . exact sum_comm
 rw [hswap];refine sum_congr rfl fun u hu=>?_;simp only [mem_range] at hu;rw [← sum_subset (range_mono (show u+1≤ rem+1 by omega))]
 . refine sum_congr rfl fun t0 ht0=>?_
   simp only [mem_range] at ht0;rw [sum_eq_single (u-t0)]
   . rw [← sum_subset (range_mono (show rem-u+1≤ rem+1 by omega))]
     . refine sum_congr rfl fun l0 hl0=>?_
       simp only [mem_range] at hl0;rw [sum_eq_single (rem-u - l0)]
       . rw [if_pos (by omega)]
       . intro l1 _ hne;rw [if_neg (by omega)]
       . intro hn;exact absurd (mem_range.mpr (by omega)) hn
     . intro l0 _ hl0;simp only [mem_range] at hl0
       refine sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
   . intro t1 _ hne
     refine sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
   . intro hn;exact absurd (mem_range.mpr (by omega)) hn
 . intro t0 _ ht0;simp only [mem_range] at ht0
   refine sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
lemma sum_4_le_hi (hi:ℕ) (f:ℕ->ℕ->ℕ->ℕ->ℤ) :
   (∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),f t0 t1 l0 l1)=∑ t0∈range (hi+3),∑ t1∈range (hi+3),∑ l0∈range (hi+3),∑ l1∈range (hi+3),if t0+t1+l0+l1≤ hi then f t0 t1 l0 l1 else 0:=by
 symm;rw [← sum_subset (range_mono (show hi+1≤ hi+3 by omega))]
 . refine sum_congr rfl fun t0 ht0=>?_
   simp only [mem_range] at ht0;rw [← sum_subset (range_mono (show hi-t0+1≤ hi+3 by omega))]
   . refine sum_congr rfl fun t1 ht1=>?_
     simp only [mem_range] at ht1;rw [← sum_subset (range_mono (show hi-t0-t1+1≤ hi+3 by omega))]
     . refine sum_congr rfl fun l0 hl0=>?_
       simp only [mem_range] at hl0;rw [← sum_subset (range_mono (show hi-t0-t1-l0+1≤ hi+3 by omega))]
       . refine sum_congr rfl fun l1 hl1=>?_
         simp only [mem_range] at hl1;rw [if_pos (by omega)]
       . intro l1 _ hl1;simp only [mem_range] at hl1;rw [if_neg (by omega)]
     . intro l0 _ hl0;simp only [mem_range] at hl0
       refine sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
   . intro t1 _ ht1;simp only [mem_range] at ht1
     refine sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 . intro t0 _ ht0;simp only [mem_range] at ht0
   refine sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
def cornerCoreTerm (c:CornerIE) (tbT tbB tbL tbR:UnpFull) (t0 t1 l0 l1 tc:ℕ):ℤ:=match validB t0 c.dt0p,validB t1 c.dt1p,validB l0 c.dl0p,validB l1 c.dl1p with
 | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
       traceExact (((tbT.get c.brTL).get c.brTR).getA t0 t1)
         (((tbB.get c.brBL).get c.brBR).getA b1 b0)
         (((tbL.get c.brLT).get c.brLB).getA l0 l1)
         (((tbR.get c.brRT).get c.brRB).getA r1 r0) tc
     else 0
 | _,_,_,_=>0
lemma cornerExact_split (c:CornerIE) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ)
   (hcs:c.cs00+cExtra≤ 5) (hcE:cExtra≤ 3)
   (hT:UnpFullNzValid tbT) (hB:UnpFullNzValid tbB)
   (hL:UnpFullNzValid tbL) (hR:UnpFullNzValid tbR) :
   let rem:=5-c.cs00-cExtra
   let maxTc:=3-cExtra
   let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
   let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
   cornerExact c tbT tbB tbL tbR cExtra=(∑ u∈range (rem+1),(((sumTB aT aB c.dt0p c.dt1p u).s00*(sumLR aL aR c.dl0p c.dl1p (rem-u)).s00:ℕ):ℤ))+(if 1≤ rem∧1≤ maxTc then
       ∑ u∈range rem,
         let d:=pairDot1 (sumTB aT aB c.dt0p c.dt1p u) (sumLR aL aR c.dl0p c.dl1p (rem-1 - u))
         (d.1:ℤ)-d.2
      else 0)+(if 2≤ rem∧2≤ maxTc then
       let hi:=rem-2
       ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
         let tc:=rem-t0-t1-l0-l1
         if tc≤ maxTc then cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
      else 0):=by
 dsimp only;unfold cornerExact;rw [if_neg (by omega)];dsimp only
 set rem:=5-c.cs00-cExtra
 set maxTc:=3-cExtra
 set aT:=(tbT.get c.brTL).get c.brTR
 set aB:=(tbB.get c.brBL).get c.brBR
 set aL:=(tbL.get c.brLT).get c.brLB
 set aR:=(tbR.get c.brRT).get c.brRB
 have h0:(∑ u∈range (rem+1),(((sumTB aT aB c.dt0p c.dt1p u).s00*(sumLR aL aR c.dl0p c.dl1p (rem-u)).s00:ℕ):ℤ))=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1=rem then cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 0 else 0:=by
   rw [sum_4_by_u_v rem (fun t0 t1 l0 l1=>cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 0)];refine sum_congr rfl fun u _=>?_;exact pairDot0_bilinear aT aB aL aR c.dt0p c.dt1p c.dl0p c.dl1p u (rem-u)
     (hT _ _) (hB _ _) (hL _ _) (hR _ _)
 have h1:(if 1≤ rem∧1≤ maxTc then
     ∑ u∈range rem,
       let d:=pairDot1 (sumTB aT aB c.dt0p c.dt1p u) (sumLR aL aR c.dl0p c.dl1p (rem-1 - u))
       (d.1:ℤ)-d.2
     else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1+1=rem∧1≤ maxTc then
         cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 1 else 0:=by
   by_cases h1c:1≤ rem∧1≤ maxTc
   . rw [if_pos h1c]
     have hr:rem=(rem-1)+1:=by omega
     have hsub:(∑ u∈range ((rem-1)+1),
         let d:=pairDot1 (sumTB aT aB c.dt0p c.dt1p u) (sumLR aL aR c.dl0p c.dl1p (rem-1 - u))
         (d.1:ℤ)-d.2)=∑ t0∈range ((rem-1)+1),∑ t1∈range ((rem-1)+1),∑ l0∈range ((rem-1)+1),∑ l1∈range ((rem-1)+1),if t0+t1+l0+l1=rem-1 then cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 1 else 0:=by
       rw [sum_4_by_u_v (rem-1) (fun t0 t1 l0 l1=>cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 1)];refine sum_congr rfl fun u _=>?_;exact pairDot1_bilinear aT aB aL aR c.dt0p c.dt1p c.dl0p c.dl1p u (rem-1 - u)
         (hT _ _) (hB _ _) (hL _ _) (hR _ _)
     rw [← hr] at hsub;rw [hsub];symm;rw [← sum_subset (range_mono (show rem≤ rem+1 by omega))]
     . refine sum_congr rfl fun t0 _=>?_
       rw [← sum_subset (range_mono (show rem≤ rem+1 by omega))]
       . refine sum_congr rfl fun t1 _=>?_
         rw [← sum_subset (range_mono (show rem≤ rem+1 by omega))]
         . refine sum_congr rfl fun l0 _=>?_
           rw [← sum_subset (range_mono (show rem≤ rem+1 by omega))]
           . refine sum_congr rfl fun l1 _=>by split_ifs <;> first | rfl | omega
           . intro l1 _ hl1;simp only [mem_range] at hl1;rw [if_neg (by omega)]
         . intro l0 _ hl0;simp only [mem_range] at hl0
           refine sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
       . intro t1 _ ht1;simp only [mem_range] at ht1
         refine sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
     . intro t0 _ ht0;simp only [mem_range] at ht0
       refine sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
   . rw [if_neg h1c];symm
     refine sum_eq_zero fun t0 _=>sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 have h2:(if 2≤ rem∧2≤ maxTc then
     let hi:=rem-2
     ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
       let tc:=rem-t0-t1-l0-l1
       if tc≤ maxTc then cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
     else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1+2≤ rem∧rem-(t0+t1+l0+l1)≤ maxTc then
         cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 (rem-(t0+t1+l0+l1)) else 0:=by
   by_cases h2c:2≤ rem∧2≤ maxTc
   . rw [if_pos h2c]
     dsimp only;have hsum:=sum_4_le_hi (rem-2) (fun t0 t1 l0 l1=>if rem-t0-t1-l0-l1≤ maxTc then
         cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 (rem-t0-t1-l0-l1) else 0)
     have hr2:rem-2+3=rem+1:=by omega
     rw [hr2] at hsum;rw [hsum];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_;have hsubeq:rem-t0-t1-l0-l1=rem-(t0+t1+l0+l1):=by omega
     rw [hsubeq];split_ifs <;> first | rfl | omega
   . rw [if_neg h2c];symm
     refine sum_eq_zero fun t0 _=>sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 rw [h0,h1,h2];simp only [← sum_add_distrib];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_;change (if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ maxTc then
     cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 (rem-(t0+t1+l0+l1)) else 0)=_
 by_cases hle:t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ maxTc
 . rw [if_pos hle]
   rcases (show t0+t1+l0+l1=rem∨t0+t1+l0+l1+1=rem∨t0+t1+l0+l1+2≤ rem by omega) with
     heq | h1eq | h2le
   . have htc:rem-(t0+t1+l0+l1)=0:=by omega
     rw [htc,if_pos heq,if_neg (by omega),if_neg (by omega)];ring
   . have htc:rem-(t0+t1+l0+l1)=1:=by omega
     rw [htc,if_neg (by omega),if_pos ⟨h1eq,by omega⟩,if_neg (by omega)];ring
   . rw [if_neg (by omega),if_neg (by omega),if_pos ⟨h2le,hle.2⟩];ring
 . rw [if_neg hle,if_neg (by omega),if_neg (by omega),if_neg (by omega)];ring
lemma combine4C2_eq (cs:List CornerIE) (tbT tbB tbL tbR:UnpFull)
   (hcs:∀ c∈cs,c.cs00≤ 3)
   (hT:UnpFullNzValid tbT) (hB:UnpFullNzValid tbB)
   (hL:UnpFullNzValid tbL) (hR:UnpFullNzValid tbR) :
   combine4C2 cs tbT tbB tbL tbR=(cs.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tbT tbB tbL tbR 2).sum:=by
 unfold combine4C2;dsimp only;simp only [Int.ofNat_eq_natCast];rw [foldl_corner_signed cs (0,0) _ (fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tbT tbB tbL tbR 2)]
 . simp
 intro acc c hc;have hc3:c.cs00≤ 3:=hcs c hc;have hce:=cornerExact_split c tbT tbB tbL tbR 2 (by omega) (by omega) hT hB hL hR;dsimp only at hce;have hrem_eq:5-c.cs00-2=3-c.cs00:=by omega
 rw [hrem_eq] at hce;have hsub_eq:∀ pn,(match Nat.sub 3 c.cs00 with
     | 0=>(Nat.mul (sumTB ((tbT.get c.brTL).get c.brTR) ((tbB.get c.brBL).get c.brBR) c.dt0p c.dt1p 0).s00
             (sumLR ((tbL.get c.brLT).get c.brLB) ((tbR.get c.brRT).get c.brRB) c.dl0p c.dl1p 0).s00,0)
     | 1=>let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
            let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
            let tb0:=sumTB aT aB c.dt0p c.dt1p 0;let lr0:=sumLR aL aR c.dl0p c.dl1p 0
            let tb1:=sumTB aT aB c.dt0p c.dt1p 1;let lr1:=sumLR aL aR c.dl0p c.dl1p 1
            let p0:=Nat.add (Nat.mul tb0.s00 lr1.s00) (Nat.mul tb1.s00 lr0.s00)
            let d0:=pairDot1 tb0 lr0;(Nat.add p0 d0.1,d0.2)
     | 2=>let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
            let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
            let tb0:=sumTB aT aB c.dt0p c.dt1p 0;let lr0:=sumLR aL aR c.dl0p c.dl1p 0
            let tb1:=sumTB aT aB c.dt0p c.dt1p 1;let tb2:=sumTB aT aB c.dt0p c.dt1p 2
            let lr1:=sumLR aL aR c.dl0p c.dl1p 1;let lr2:=sumLR aL aR c.dl0p c.dl1p 2
            let p0:=Nat.add (Nat.add (Nat.mul tb0.s00 lr2.s00) (Nat.mul tb1.s00 lr1.s00)) (Nat.mul tb2.s00 lr0.s00)
            let d0:=pairDot1 tb0 lr1;let d1:=pairDot1 tb1 lr0
            (Nat.add (Nat.add p0 d0.1) d1.1,Nat.add d0.2 d1.2)
     | _=>let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
            let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
            let tb0:=sumTB aT aB c.dt0p c.dt1p 0;let lr0:=sumLR aL aR c.dl0p c.dl1p 0
            let tb1:=sumTB aT aB c.dt0p c.dt1p 1;let tb2:=sumTB aT aB c.dt0p c.dt1p 2
            let tb3:=sumTB aT aB c.dt0p c.dt1p 3;let lr1:=sumLR aL aR c.dl0p c.dl1p 1
            let lr2:=sumLR aL aR c.dl0p c.dl1p 2;let lr3:=sumLR aL aR c.dl0p c.dl1p 3
            let p0:=Nat.add (Nat.add (Nat.mul tb0.s00 lr3.s00) (Nat.mul tb1.s00 lr2.s00))
              (Nat.add (Nat.mul tb2.s00 lr1.s00) (Nat.mul tb3.s00 lr0.s00))
            let d0:=pairDot1 tb0 lr2;let d1:=pairDot1 tb1 lr1;let d2:=pairDot1 tb2 lr0
            (Nat.add (Nat.add (Nat.add p0 d0.1) d1.1) d2.1,Nat.add (Nat.add d0.2 d1.2) d2.2))=pn->(pn.1:ℤ)-pn.2=cornerExact c tbT tbB tbL tbR 2:=by
   intro pn hpn;subst hpn;rw [hce];rw [show Nat.sub 3 c.cs00=3-c.cs00 from rfl]
   generalize hrm_eq:3-c.cs00=rm
   have hrm:rm≤ 3:=by omega
   interval_cases rm <;>
     simp [sum_range_succ] <;> ring
 set pn:=(match Nat.sub 3 c.cs00 with
     | 0=>_ | 1=>_ | 2=>_ | _=>_)
 have hval:(pn.1:ℤ)-pn.2=cornerExact c tbT tbB tbL tbR 2:=hsub_eq pn rfl
 have hmul_sub:(c.mult:ℤ)*(pn.1:ℤ)-(c.mult:ℤ)*(pn.2:ℤ)=(c.mult:ℤ)*cornerExact c tbT tbB tbL tbR 2:=by
   rw [← mul_sub,hval]
 cases c.pos
 . simp only [Bool.false_eq_true,↓reduceIte,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul];linarith
 . simp only [↓reduceIte,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul];linarith
lemma sumLR0_eq (aL aR:Arr21 Mat3) (dl0p dl1p v:ℕ) :
   (sumLR0 aL aR dl0p dl1p v:ℤ)=∑ l0∈range (v+1),match validB l0 dl0p,validB (v-l0) dl1p with
       | some r0,some r1=>if r0+r1≤ 5 then ((aL.getA l0 (v-l0)).m00.c0:ℤ)*(aR.getA r1 r0).m00.c0 else 0
       | _,_=>0:=by
 unfold sumLR0;have hf:(fun l0 acc=>
     let l1:=Nat.sub v l0;let r0p:=Nat.add l0 dl0p;let r1p:=Nat.add l1 dl1p
     if Nat.ble r0p 4||Nat.ble 11 r0p||Nat.ble r1p 4||Nat.ble 11 r1p then acc else
     let r0:=Nat.sub r0p 5;let r1:=Nat.sub r1p 5
     if Nat.ble 6 (Nat.add r0 r1) then acc else
     Nat.add acc (Nat.mul (aL.getA l0 l1).m00.c0 (aR.getA r1 r0).m00.c0))=(fun l0 acc=>Nat.add acc (match validB l0 dl0p,validB (v-l0) dl1p with
       | some r0,some r1=>if r0+r1≤ 5 then (aL.getA l0 (v-l0)).m00.c0*(aR.getA r1 r0).m00.c0 else 0
       | _,_=>0)):=by
   funext l0 acc;unfold validB;simp only [nat_add_eq,nat_sub_eq,nat_mul_eq,Bool.or_eq_true,Nat.ble_eq];split_ifs <;> simp_all <;> omega
 rw [hf,foldN1_add,Nat.zero_add,Nat.cast_sum];refine sum_congr rfl fun l0 _=>?_
 cases validB l0 dl0p <;> cases validB (v-l0) dl1p <;> simp
lemma cornerExact_cExtra3 (c:CornerIE) (tbT tbB tbL tbR:UnpFull) (hc:c.cs00≤ 2) :
   let rem:=2-c.cs00
   let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
   let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
   cornerExact c tbT tbB tbL tbR 3=∑ u∈range (rem+1),(sumLR0 aT aB c.dt0p c.dt1p u:ℤ)*(sumLR0 aL aR c.dl0p c.dl1p (rem-u):ℤ):=by
 dsimp only;unfold cornerExact;rw [if_neg (by omega)];dsimp only;have hrm:5-c.cs00-3=2-c.cs00:=by omega
 rw [hrm]
 set rem:=2-c.cs00
 set aT:=(tbT.get c.brTL).get c.brTR;set aB:=(tbB.get c.brBL).get c.brBR
 set aL:=(tbL.get c.brLT).get c.brLB;set aR:=(tbR.get c.brRT).get c.brRB
 have hcond:∀ t0 t1 l0 l1,(t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-3)↔t0+t1+l0+l1=rem:=fun t0 t1 l0 l1=>by omega
 have hrew:(∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-3 then
         match validB t0 c.dt0p,validB t1 c.dt1p,validB l0 c.dl0p,validB l1 c.dl1p with
         | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
               traceExact (aT.getA t0 t1) (aB.getA b1 b0) (aL.getA l0 l1) (aR.getA r1 r0)
                 (rem-(t0+t1+l0+l1))
             else 0
         | _,_,_,_=>0
       else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1=rem then
         match validB t0 c.dt0p,validB t1 c.dt1p,validB l0 c.dl0p,validB l1 c.dl1p with
         | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
               traceExact (aT.getA t0 t1) (aB.getA b1 b0) (aL.getA l0 l1) (aR.getA r1 r0) 0
             else 0
         | _,_,_,_=>0
       else 0:=by
   refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_
   by_cases h:t0+t1+l0+l1=rem
   . rw [if_pos ⟨by omega,by omega⟩,if_pos h,show rem-(t0+t1+l0+l1)=0 by omega]
   . rw [if_neg (by omega),if_neg h]
 rw [hrew,sum_4_by_u_v rem];refine sum_congr rfl fun u _=>?_;rw [sumLR0_eq,sumLR0_eq,sum_mul];refine sum_congr rfl fun t0 _=>?_;rw [mul_sum];refine sum_congr rfl fun l0 _=>?_
 cases validB t0 c.dt0p <;> cases validB (u-t0) c.dt1p <;>
   cases validB l0 c.dl0p <;> cases validB (rem-u - l0) c.dl1p <;> try simp
 rename_i b0 b1 r0 r1
 by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5 <;> (simp [h1,h2,traceExact_0];try ring)
lemma combine4K3_eq (cs:List CornerIE) (tp:UnpFull)
   (hcs:∀ c∈cs,c.cs00≤ 2) :
   combine4K3 cs tp=(cs.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tp tp tp tp 3).sum:=by
 unfold combine4K3;dsimp only;simp only [Int.ofNat_eq_natCast];rw [foldl_corner_signed cs (0,0) _ (fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tp tp tp tp 3)]
 . simp
 intro acc c hc;have hc2:c.cs00≤ 2:=hcs c hc;have hce:=cornerExact_cExtra3 c tp tp tp tp hc2;dsimp only at hce
 set sub:=(match Nat.sub 2 c.cs00 with
     | 0=>Nat.mul (sumLR0 ((tp.get c.brTL).get c.brTR) ((tp.get c.brBL).get c.brBR) c.dt0p c.dt1p 0)
              (sumLR0 ((tp.get c.brLT).get c.brLB) ((tp.get c.brRT).get c.brRB) c.dl0p c.dl1p 0)
     | 1=>Nat.add (Nat.mul (sumLR0 ((tp.get c.brTL).get c.brTR) ((tp.get c.brBL).get c.brBR) c.dt0p c.dt1p 0)
              (sumLR0 ((tp.get c.brLT).get c.brLB) ((tp.get c.brRT).get c.brRB) c.dl0p c.dl1p 1))
              (Nat.mul (sumLR0 ((tp.get c.brTL).get c.brTR) ((tp.get c.brBL).get c.brBR) c.dt0p c.dt1p 1)
              (sumLR0 ((tp.get c.brLT).get c.brLB) ((tp.get c.brRT).get c.brRB) c.dl0p c.dl1p 0))
     | _=>Nat.add (Nat.add (Nat.mul (sumLR0 ((tp.get c.brTL).get c.brTR) ((tp.get c.brBL).get c.brBR) c.dt0p c.dt1p 0)
              (sumLR0 ((tp.get c.brLT).get c.brLB) ((tp.get c.brRT).get c.brRB) c.dl0p c.dl1p 2))
              (Nat.mul (sumLR0 ((tp.get c.brTL).get c.brTR) ((tp.get c.brBL).get c.brBR) c.dt0p c.dt1p 1)
              (sumLR0 ((tp.get c.brLT).get c.brLB) ((tp.get c.brRT).get c.brRB) c.dl0p c.dl1p 1)))
              (Nat.mul (sumLR0 ((tp.get c.brTL).get c.brTR) ((tp.get c.brBL).get c.brBR) c.dt0p c.dt1p 2)
              (sumLR0 ((tp.get c.brLT).get c.brLB) ((tp.get c.brRT).get c.brRB) c.dl0p c.dl1p 0)))
 have hsub:(sub:ℤ)=cornerExact c tp tp tp tp 3:=by
   dsimp only [sub];rw [hce,nat_sub_eq];set rm:=2-c.cs00;have hrm:rm≤ 2:=by omega
   interval_cases rm <;> (simp [sum_range_succ];try ring)
 change ((if c.pos then (Nat.add acc.1 (Nat.mul c.mult sub),acc.2)
          else (acc.1,Nat.add acc.2 (Nat.mul c.mult sub))).1:ℤ) -
        ((if c.pos then (Nat.add acc.1 (Nat.mul c.mult sub),acc.2)
          else (acc.1,Nat.add acc.2 (Nat.mul c.mult sub))).2:ℤ)=_
 cases c.pos
 . simp only [Bool.false_eq_true,↓reduceIte,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul,hsub];ring
 . simp only [↓reduceIte,nat_add_eq,nat_mul_eq,Nat.cast_add,Nat.cast_mul,hsub];ring
lemma sum_filter_cornerExact (cs:List CornerIE) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ)
   (hlim:cExtra≤ 5) :
   ((cs.filter fun c=>Nat.ble c.cs00 (5-cExtra)).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tbT tbB tbL tbR cExtra).sum=(cs.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tbT tbB tbL tbR cExtra).sum:=by
 induction cs with
 | nil=>simp
 | cons c cs ih=>
     simp only [List.filter_cons]
     by_cases h:c.cs00≤ 5-cExtra
     . simp only [Nat.ble_eq.mpr h,↓reduceIte,List.map_cons,List.sum_cons,ih]
     . have hbf:Nat.ble c.cs00 (5-cExtra)=false:=by
         rw [Bool.eq_false_iff];intro hb;exact h (Nat.ble_eq.mp hb)
       have hz:cornerExact c tbT tbB tbL tbR cExtra=0:=by unfold cornerExact;rw [if_pos (by omega)]
       simp only [hbf,Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons,ih,hz,mul_zero,zero_add]
def PalindromicFull (t:UnpFull):Prop:=∀ (i j:ℕ),i< 7->j< 7->∀ (a0 a1:ℕ) (r c:Fin 3),(((t.get i).get j).getA a0 a1).getM r c=(((t.get j).get i).getA a0 a1).getM c r
lemma poly4_beq_eq {a b:Poly4} (h:a.beq b=true):a=b:=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩;unfold Poly4.beq at h;simp only [Bool.and_eq_true,Nat.beq_eq] at h;rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩;rfl
lemma mat3_beqTrans_eq {a b:Mat3} (h:a.beqTrans b=true) (r c:Fin 3) :
   a.getM r c=b.getM c r:=by
 unfold Mat3.beqTrans at h;simp only [Bool.and_eq_true] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h10⟩,h11⟩,h12⟩,h20⟩,h21⟩,h22⟩
 fin_cases r <;> fin_cases c <;> simp only [Mat3.getM]
 . exact poly4_beq_eq h00
 . exact poly4_beq_eq h01
 . exact poly4_beq_eq h02
 . exact poly4_beq_eq h10
 . exact poly4_beq_eq h11
 . exact poly4_beq_eq h12
 . exact poly4_beq_eq h20
 . exact poly4_beq_eq h21
 . exact poly4_beq_eq h22
lemma arr21_forall {α β:Type} (P:α->β->Prop) (a:Arr21 α) (b:Arr21 β)
   (h0:P a.x0 b.x0) (h1:P a.x1 b.x1) (h2:P a.x2 b.x2) (h3:P a.x3 b.x3)
   (h4:P a.x4 b.x4) (h5:P a.x5 b.x5) (h6:P a.x6 b.x6) (h7:P a.x7 b.x7)
   (h8:P a.x8 b.x8) (h9:P a.x9 b.x9) (h10:P a.x10 b.x10) (h11:P a.x11 b.x11)
   (h12:P a.x12 b.x12) (h13:P a.x13 b.x13) (h14:P a.x14 b.x14) (h15:P a.x15 b.x15)
   (h16:P a.x16 b.x16) (h17:P a.x17 b.x17) (h18:P a.x18 b.x18) (h19:P a.x19 b.x19)
   (h20:P a.x20 b.x20) (a0 a1:ℕ):P (a.getA a0 a1) (b.getA a0 a1):=by
 unfold Arr21.getA;rcases a0 with _ | _ | _ | _ | _ | _ | a0 <;> rcases a1 with _ | _ | _ | _ | _ | _ | a1 <;> assumption
lemma arr7_forall_symm {α:Type} (P:α->α->Prop) (hsym:∀ x y,P x y->P y x) (t:Arr7 (Arr7 α))
   (h00:P t.x0.x0 t.x0.x0) (h01:P t.x0.x1 t.x1.x0) (h02:P t.x0.x2 t.x2.x0) (h03:P t.x0.x3 t.x3.x0)
   (h04:P t.x0.x4 t.x4.x0) (h05:P t.x0.x5 t.x5.x0) (h06:P t.x0.x6 t.x6.x0)
   (h11:P t.x1.x1 t.x1.x1) (h12:P t.x1.x2 t.x2.x1) (h13:P t.x1.x3 t.x3.x1) (h14:P t.x1.x4 t.x4.x1)
   (h15:P t.x1.x5 t.x5.x1) (h16:P t.x1.x6 t.x6.x1)
   (h22:P t.x2.x2 t.x2.x2) (h23:P t.x2.x3 t.x3.x2) (h24:P t.x2.x4 t.x4.x2) (h25:P t.x2.x5 t.x5.x2)
   (h26:P t.x2.x6 t.x6.x2)
   (h33:P t.x3.x3 t.x3.x3) (h34:P t.x3.x4 t.x4.x3) (h35:P t.x3.x5 t.x5.x3) (h36:P t.x3.x6 t.x6.x3)
   (h44:P t.x4.x4 t.x4.x4) (h45:P t.x4.x5 t.x5.x4) (h46:P t.x4.x6 t.x6.x4)
   (h55:P t.x5.x5 t.x5.x5) (h56:P t.x5.x6 t.x6.x5) (h66:P t.x6.x6 t.x6.x6)
   {i j:ℕ} (hi:i< 7) (hj:j< 7):P ((t.get i).get j) ((t.get j).get i):=by
 interval_cases i <;> interval_cases j <;> simp only [Arr7.get]
 all_goals first | assumption | exact hsym _ _ ‹_›
lemma arr21_beqTransMat3_eq {a b:Arr21 Mat3} (h:a.beqTransMat3 b=true) (a0 a1:ℕ) (r c:Fin 3) :
   (a.getA a0 a1).getM r c=(b.getA a0 a1).getM c r:=by
 unfold Arr21.beqTransMat3 at h;simp only [Bool.and_eq_true] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩;exact mat3_beqTrans_eq (arr21_forall (fun x y=>x.beqTrans y=true) a b
   h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 a0 a1) r c
lemma isPalindromicFull_spec {t:UnpFull} (h:isPalindromicFull t=true):PalindromicFull t:=by
 unfold isPalindromicFull at h;simp only [Bool.and_eq_true,Arr7.get] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h03⟩,h04⟩,h05⟩,h06⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h22⟩,h23⟩,h24⟩,h25⟩,h26⟩,h33⟩,h34⟩,h35⟩,h36⟩,h44⟩,h45⟩,h46⟩,h55⟩,h56⟩,h66⟩;intro i j hi hj a0 a1 r c;exact arr7_forall_symm (fun A B=>∀ a0 a1 r c,(A.getA a0 a1).getM r c=(B.getA a0 a1).getM c r)
   (fun _ _ hab a0 a1 r c=>(hab a0 a1 c r).symm) t
   (arr21_beqTransMat3_eq h00) (arr21_beqTransMat3_eq h01) (arr21_beqTransMat3_eq h02)
   (arr21_beqTransMat3_eq h03) (arr21_beqTransMat3_eq h04) (arr21_beqTransMat3_eq h05)
   (arr21_beqTransMat3_eq h06) (arr21_beqTransMat3_eq h11) (arr21_beqTransMat3_eq h12)
   (arr21_beqTransMat3_eq h13) (arr21_beqTransMat3_eq h14) (arr21_beqTransMat3_eq h15)
   (arr21_beqTransMat3_eq h16) (arr21_beqTransMat3_eq h22) (arr21_beqTransMat3_eq h23)
   (arr21_beqTransMat3_eq h24) (arr21_beqTransMat3_eq h25) (arr21_beqTransMat3_eq h26)
   (arr21_beqTransMat3_eq h33) (arr21_beqTransMat3_eq h34) (arr21_beqTransMat3_eq h35)
   (arr21_beqTransMat3_eq h36) (arr21_beqTransMat3_eq h44) (arr21_beqTransMat3_eq h45)
   (arr21_beqTransMat3_eq h46) (arr21_beqTransMat3_eq h55) (arr21_beqTransMat3_eq h56)
   (arr21_beqTransMat3_eq h66) hi hj a0 a1 r c
lemma traceExact_hflip (mt mt' mb mb' ml mr:Mat3) (tc:ℕ)
   (hmt:∀ r c,mt'.getM r c=mt.getM c r)
   (hmb:∀ r c,mb'.getM r c=mb.getM c r) :
   traceExact mt' mb' mr ml tc=traceExact mt mb ml mr tc:=by
 unfold traceExact;rw [sum_comm];refine sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>?_;rw [sum_comm];refine sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>?_;have hmul:ccS i1*ccS i0*ccS i3*ccS i2=ccS i0*ccS i1*ccS i2*ccS i3:=by ring
 rw [hmul];congr 1;refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>?_;rw [sum_comm];refine sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;rw [hmt,hmb];have hcond:(ccD i1+ccD i0+ccD i3+ccD i2+eT+eB+eR+eL=tc)↔(ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc):=by omega
 by_cases hc:ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc
 . rw [if_pos (hcond.mpr hc),if_pos hc];ring
 . rw [if_neg (fun h=>hc (hcond.mp h)),if_neg hc]
def swapHV (i:Fin 4):Fin 4:=match i.val with | 0=>0 | 1=>2 | 2=>1 | _=>3
lemma swapHV_0:swapHV 0=0:=rfl
lemma swapHV_1:swapHV 1=2:=rfl
lemma swapHV_2:swapHV 2=1:=rfl
lemma swapHV_3:swapHV 3=3:=rfl
lemma ccH_swapHV (i:Fin 4):ccH (swapHV i)=ccV i:=by fin_cases i <;> rfl
lemma ccV_swapHV (i:Fin 4):ccV (swapHV i)=ccH i:=by fin_cases i <;> rfl
lemma ccD_swapHV (i:Fin 4):ccD (swapHV i)=ccD i:=by fin_cases i <;> rfl
lemma ccS_swapHV (i:Fin 4):ccS (swapHV i)=ccS i:=by fin_cases i <;> rfl
lemma sum_fin4_swapHV (f:Fin 4->ℤ) :
   ∑ i:Fin 4,f (swapHV i)=∑ i:Fin 4,f i:=by
 simp only [Fin.sum_univ_four,swapHV_0,swapHV_1,swapHV_2,swapHV_3];ring
lemma traceExact_trans (mt mb ml mr:Mat3) (tc:ℕ) :
   traceExact ml mr mt mb tc=traceExact mt mb ml mr tc:=by
 unfold traceExact;rw [← sum_fin4_swapHV];refine sum_congr rfl fun i0 _=>?_
 have hswap13:∀ (g:Fin 4->Fin 4->Fin 4->ℤ),(∑ a:Fin 4,∑ b:Fin 4,∑ c:Fin 4,g a b c)=∑ c:Fin 4,∑ b:Fin 4,∑ a:Fin 4,g a b c:=by
   intro g;trans (∑ a:Fin 4,∑ c:Fin 4,∑ b:Fin 4,g a b c)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
 rw [hswap13,← sum_fin4_swapHV];refine sum_congr rfl fun i1 _=>?_;rw [← sum_fin4_swapHV];refine sum_congr rfl fun i2 _=>?_;rw [← sum_fin4_swapHV];refine sum_congr rfl fun i3 _=>?_;simp only [ccH_swapHV,ccV_swapHV,ccD_swapHV,ccS_swapHV];have hs:ccS i0*ccS i3*ccS i2*ccS i1=ccS i0*ccS i1*ccS i2*ccS i3:=by ring
 rw [hs];congr 1
 have hswapE:∀ (g:ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range (tc+1),∑ b∈range (tc+1),∑ c∈range (tc+1),∑ d∈range (tc+1),g a b c d)=∑ c∈range (tc+1),∑ d∈range (tc+1),∑ a∈range (tc+1),∑ b∈range (tc+1),g a b c d:=by
   intro g;trans (∑ a∈range (tc+1),∑ c∈range (tc+1),∑ b∈range (tc+1),∑ d∈range (tc+1),g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm]
     refine sum_congr rfl fun c _=>?_;trans (∑ a∈range (tc+1),∑ d∈range (tc+1),∑ b∈range (tc+1),g a b c d)
     . refine sum_congr rfl fun a _=>sum_comm
     . exact sum_comm
 rw [hswapE];refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;have hcond:(ccD i0+ccD i3+ccD i2+ccD i1+eL+eR+eT+eB=tc)↔(ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc):=by omega
 by_cases hc:ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc
 . rw [if_pos (hcond.mpr hc),if_pos hc];ring
 . rw [if_neg (fun h=>hc (hcond.mp h)),if_neg hc]
lemma validB_iff (t d r:ℕ) :
   validB t d=some r↔r< 6∧t+d=r+5:=by
 unfold validB;dsimp only;split_ifs with h
 . constructor
   . intro h1;cases h1
   . intro ⟨hr,heq⟩;omega
 . constructor
   . intro h1;injection h1 with h2;omega
   . intro ⟨hr,heq⟩;congr 1;omega
lemma cornerExact_eq_range6 (c:CornerIE) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ) :
   cornerExact c tbT tbB tbL tbR cExtra=∑ t0∈range 6,∑ t1∈range 6,∑ l0∈range 6,∑ l1∈range 6,if t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra then
         cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 (5-(t0+t1+l0+l1+c.cs00+cExtra))
       else 0:=by
 unfold cornerExact
 by_cases h6:6≤ c.cs00+cExtra
 . rw [if_pos h6];symm
   refine sum_eq_zero fun t0 _=>sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 . rw [if_neg h6];dsimp only
   set rem:=5-c.cs00-cExtra
   symm;rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
   . refine sum_congr rfl fun t0 _=>?_
     rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
     . refine sum_congr rfl fun t1 _=>?_
       rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
       . refine sum_congr rfl fun l0 _=>?_
         rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
         . refine sum_congr rfl fun l1 _=>?_
           have hcond:(t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra)↔(t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-cExtra):=by omega
           have hsub:5-(t0+t1+l0+l1+c.cs00+cExtra)=rem-(t0+t1+l0+l1):=by omega
           by_cases hc:t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-cExtra
           . rw [if_pos (hcond.mpr hc),if_pos hc,hsub];rfl
           . rw [if_neg (mt hcond.mp hc),if_neg hc]
         . intro l1 _ hl1;simp only [mem_range] at hl1;rw [if_neg (by omega)]
       . intro l0 _ hl0;simp only [mem_range] at hl0
         refine sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
     . intro t1 _ ht1;simp only [mem_range] at ht1
       refine sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
   . intro t0 _ ht0;simp only [mem_range] at ht0
     refine sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
lemma cornerExact_eq_sum8 (c:CornerIE) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ) :
   cornerExact c tbT tbB tbL tbR cExtra=∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
         traceExact (((tbT.get c.brTL).get c.brTR).getA t0 t1)
           (((tbB.get c.brBL).get c.brBR).getA b1 b0)
           (((tbL.get c.brLT).get c.brLB).getA l0 l1)
           (((tbR.get c.brRT).get c.brRB).getA r1 r0)
           (5-(t0+t1+l0+l1+c.cs00+cExtra))
       else 0:=by
 rw [cornerExact_eq_range6];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>?_;have hcollapse:∀ l0 l1,(if t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra then
       cornerCoreTerm c tbT tbB tbL tbR t0 t1 l0 l1 (5-(t0+t1+l0+l1+c.cs00+cExtra))
      else 0)=∑ b0∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
         traceExact (((tbT.get c.brTL).get c.brTR).getA t0 t1)
           (((tbB.get c.brBL).get c.brBR).getA b1 b0)
           (((tbL.get c.brLT).get c.brLB).getA l0 l1)
           (((tbR.get c.brRT).get c.brRB).getA r1 r0)
           (5-(t0+t1+l0+l1+c.cs00+cExtra))
       else 0:=by
   intro l0 l1;unfold cornerCoreTerm
   cases hb0:validB t0 c.dt0p with
   | none=>
       have hno:∀ b0< 6,t0+c.dt0p≠b0+5:=fun b0 hb0' heq=>by
         have:=(validB_iff t0 c.dt0p b0).mpr ⟨hb0',heq⟩;rw [hb0] at this;cases this
       simp only [ite_self];symm;refine sum_eq_zero fun b0 hb0'=>sum_eq_zero fun b1 _=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno b0 (mem_range.mp hb0') h.2.2.1)]
   | some b0=>
       have ⟨hb0lt,hb0eq⟩:=(validB_iff t0 c.dt0p b0).mp hb0;symm;rw [sum_eq_single b0]
       . cases hb1:validB t1 c.dt1p with
         | none=>
             have hno:∀ b1< 6,t1+c.dt1p≠b1+5:=fun b1 hb1' heq=>by
               have:=(validB_iff t1 c.dt1p b1).mpr ⟨hb1',heq⟩;rw [hb1] at this;cases this
             simp only [ite_self];refine sum_eq_zero fun b1 hb1'=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno b1 (mem_range.mp hb1') h.2.2.2.1)]
         | some b1=>
             have ⟨hb1lt,hb1eq⟩:=(validB_iff t1 c.dt1p b1).mp hb1;rw [sum_eq_single b1]
             . cases hr0:validB l0 c.dl0p with
               | none=>
                   have hno:∀ r0< 6,l0+c.dl0p≠r0+5:=fun r0 hr0' heq=>by
                     have:=(validB_iff l0 c.dl0p r0).mpr ⟨hr0',heq⟩;rw [hr0] at this;cases this
                   simp only [ite_self];refine sum_eq_zero fun r0 hr0'=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno r0 (mem_range.mp hr0') h.2.2.2.2.1)]
               | some r0=>
                   have ⟨hr0lt,hr0eq⟩:=(validB_iff l0 c.dl0p r0).mp hr0;rw [sum_eq_single r0]
                   . cases hr1:validB l1 c.dl1p with
                     | none=>
                         have hno:∀ r1< 6,l1+c.dl1p≠r1+5:=fun r1 hr1' heq=>by
                           have:=(validB_iff l1 c.dl1p r1).mpr ⟨hr1',heq⟩;rw [hr1] at this;cases this
                         simp only [ite_self];refine sum_eq_zero fun r1 hr1'=>?_;rw [if_neg (by intro h;exact hno r1 (mem_range.mp hr1') h.2.2.2.2.2.1)]
                     | some r1=>
                         have ⟨hr1lt,hr1eq⟩:=(validB_iff l1 c.dl1p r1).mp hr1;rw [sum_eq_single r1]
                         . simp only [hb0eq,hb1eq,hr0eq,hr1eq,true_and]
                           split_ifs <;> tauto
                         . intro r1' _ hne;rw [if_neg (by omega)]
                         . intro hn;exact absurd (mem_range.mpr hr1lt) hn
                   . intro r0' _ hne;refine sum_eq_zero fun r1 _=>by rw [if_neg (by omega)]
                   . intro hn;exact absurd (mem_range.mpr hr0lt) hn
             . intro b1' _ hne;refine sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>by rw [if_neg (by omega)]
             . intro hn;exact absurd (mem_range.mpr hb1lt) hn
       . intro b0' _ hne;refine sum_eq_zero fun b1 _=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>by rw [if_neg (by omega)]
       . intro hn;exact absurd (mem_range.mpr hb0lt) hn
 simp_rw [hcollapse]
 let G:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℤ:=fun b0 b1 l0 l1 r0 r1=>if t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
     traceExact (((tbT.get c.brTL).get c.brTR).getA t0 t1)
       (((tbB.get c.brBL).get c.brBR).getA b1 b0)
       (((tbL.get c.brLT).get c.brLB).getA l0 l1)
       (((tbR.get c.brRT).get c.brRB).getA r1 r0)
       (5-(t0+t1+l0+l1+c.cs00+cExtra))
   else 0
 change (∑ l0∈range 6,∑ l1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)=∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1;trans (∑ l0∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)
 . refine sum_congr rfl fun l0 _=>?_
   trans (∑ b0∈range 6,∑ l1∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)
   . exact sum_comm
   . refine sum_congr rfl fun b0 _=>sum_comm
 . rw [sum_comm]
   refine sum_congr rfl fun b0 _=>sum_comm
lemma cornerExact_hflip_gen (c c':CornerIE) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ)
   (hT:PalindromicFull tbT) (hB:PalindromicFull tbB)
   (hbrT:c.brTL< 7∧c.brTR< 7) (hbrB:c.brBL< 7∧c.brBR< 7)
   (hbr:c'.brTL=c.brTR∧c'.brTR=c.brTL∧c'.brBL=c.brBR∧c'.brBR=c.brBL∧c'.brLT=c.brRT∧c'.brLB=c.brRB∧c'.brRT=c.brLT∧c'.brRB=c.brLB)
   (hdt:c'.dt0p=c.dt0p∧c'.dt1p=c.dt1p)
   (hdl:c.dl0p+c'.dl1p=10∧c.dl1p+c'.dl0p=10)
   (hcs:c'.cs00+c.dl0p+c.dl1p=c.cs00+10) :
   cornerExact c' tbT tbB tbL tbR cExtra=cornerExact c tbT tbB tbR tbL cExtra:=by
 rw [cornerExact_eq_sum8,cornerExact_eq_sum8];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>?_
 have hswap4:∀ (g:ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,g a b c d)=∑ d∈range 6,∑ c∈range 6,∑ b∈range 6,∑ a∈range 6,g a b c d:=by
   intro g;trans (∑ a∈range 6,∑ b∈range 6,∑ d∈range 6,∑ c∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_comm
   trans (∑ a∈range 6,∑ d∈range 6,∑ b∈range 6,∑ c∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   rw [sum_comm];refine sum_congr rfl fun d _=>?_;trans (∑ a∈range 6,∑ c∈range 6,∑ b∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
 rw [hswap4];refine sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;rcases hbr with ⟨hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩;rw [hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB,hdt.1,hdt.2];have hcond':(t0+t1+r1+r0+c'.cs00+cExtra≤ 5∧5-(t0+t1+r1+r0+c'.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧r1+c'.dl0p=l1+5∧r0+c'.dl1p=l0+5∧b0+b1≤ 5∧l1+l0≤ 5)↔(t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5):=by omega
 by_cases hc:t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos (hcond'.mpr hc),if_pos hc]
   have htc:5-(t0+t1+r1+r0+c'.cs00+cExtra)=5-(t0+t1+l0+l1+c.cs00+cExtra):=by omega
   rw [htc];exact traceExact_hflip _ _ _ _ _ _ _
     (fun r c0=>hT c.brTR c.brTL hbrT.2 hbrT.1 t0 t1 r c0)
     (fun r c0=>hB c.brBR c.brBL hbrB.2 hbrB.1 b1 b0 r c0)
 . rw [if_neg (mt hcond'.mp hc),if_neg hc]
lemma cornerExact_trans_gen (c c':CornerIE) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ)
   (hbr:c'.brTL=c.brLT∧c'.brTR=c.brLB∧c'.brBL=c.brRT∧c'.brBR=c.brRB∧c'.brLT=c.brTL∧c'.brLB=c.brTR∧c'.brRT=c.brBL∧c'.brRB=c.brBR)
   (hdt:c'.dt0p=c.dl0p∧c'.dt1p=c.dl1p∧c'.dl0p=c.dt0p∧c'.dl1p=c.dt1p)
   (hcs:c'.cs00=c.cs00) :
   cornerExact c' tbT tbB tbL tbR cExtra=cornerExact c tbL tbR tbT tbB cExtra:=by
 rw [cornerExact_eq_sum8,cornerExact_eq_sum8]
 have hswap8:∀ (g:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,∑ e∈range 6,∑ f∈range 6,∑ p∈range 6,∑ q∈range 6,g a b c d e f p q)=∑ e∈range 6,∑ f∈range 6,∑ p∈range 6,∑ q∈range 6,∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,g a b c d e f p q:=by
   intro g
   have pull1:∀ (h:ℕ->ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,∑ x∈range 6,h a b c d x)=∑ x∈range 6,∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,h a b c d x:=by
     intro h;trans (∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ x∈range 6,∑ d∈range 6,h a b c d x)
     . refine sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_comm
     trans (∑ a∈range 6,∑ b∈range 6,∑ x∈range 6,∑ c∈range 6,∑ d∈range 6,h a b c d x)
     . refine sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_comm
     trans (∑ a∈range 6,∑ x∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,h a b c d x)
     . refine sum_congr rfl fun _ _=>sum_comm
     . exact sum_comm
   rw [pull1];refine sum_congr rfl fun e _=>?_;rw [pull1];refine sum_congr rfl fun f _=>?_;rw [pull1];refine sum_congr rfl fun p _=>?_;exact pull1 _
 rw [hswap8];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;rcases hbr with ⟨hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩;rw [hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB,hdt.1,hdt.2.1,hdt.2.2.1,hdt.2.2.2,hcs];have hcond:(l0+l1+t0+t1+c.cs00+cExtra≤ 5∧5-(l0+l1+t0+t1+c.cs00+cExtra)≤ 3-cExtra∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧r0+r1≤ 5∧b0+b1≤ 5)↔(t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5):=by omega
 by_cases hc:t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos (hcond.mpr hc),if_pos hc]
   have htc:5-(l0+l1+t0+t1+c.cs00+cExtra)=5-(t0+t1+l0+l1+c.cs00+cExtra):=by omega
   rw [htc];exact traceExact_trans _ _ _ _ _
 . rw [if_neg (mt hcond.mp hc),if_neg hc]
def mkMask4 (f:ℕ->ℕ->ℕ):ℕ:=f 0 0+2*f 0 1+4*f 0 2+8*f 0 3+16*f 1 0+32*f 1 1+64*f 1 2+128*f 1 3+256*f 2 0+512*f 2 1+1024*f 2 2+2048*f 2 3+4096*f 3 0+8192*f 3 1+16384*f 3 2+32768*f 3 3
def hflipMask (m:ℕ):ℕ:=mkMask4 fun r c=>cGrid m r (3-c)
def transMask (m:ℕ):ℕ:=mkMask4 fun r c=>cGrid m c r
lemma cGrid_le_one (m r c:ℕ):cGrid m r c≤ 1:=by
 unfold cGrid cBit;exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
lemma cGrid_mkMask4 {f:ℕ->ℕ->ℕ} (hf:∀ r< 4,∀ c< 4,f r c≤ 1)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   cGrid (mkMask4 f) r c=f r c:=by
 unfold cGrid cBit mkMask4;have h00:=hf 0 (by omega) 0 (by omega);have h01:=hf 0 (by omega) 1 (by omega);have h02:=hf 0 (by omega) 2 (by omega);have h03:=hf 0 (by omega) 3 (by omega);have h10:=hf 1 (by omega) 0 (by omega);have h11:=hf 1 (by omega) 1 (by omega);have h12:=hf 1 (by omega) 2 (by omega);have h13:=hf 1 (by omega) 3 (by omega);have h20:=hf 2 (by omega) 0 (by omega);have h21:=hf 2 (by omega) 1 (by omega);have h22:=hf 2 (by omega) 2 (by omega);have h23:=hf 2 (by omega) 3 (by omega);have h30:=hf 3 (by omega) 0 (by omega);have h31:=hf 3 (by omega) 1 (by omega);have h32:=hf 3 (by omega) 2 (by omega);have h33:=hf 3 (by omega) 3 (by omega)
 interval_cases r <;> interval_cases c <;>
   (simp only [nat_add_eq,nat_mul_eq,nat_div_eq,nat_mod_eq];omega)
lemma cGrid_hflipMask (m r c:ℕ) (hr:r< 4) (hc:c< 4) :
   cGrid (hflipMask m) r c=cGrid m r (3-c):=cGrid_mkMask4 (fun _ _ _ _=>cGrid_le_one m _ _) hr hc
lemma cGrid_transMask (m r c:ℕ) (hr:r< 4) (hc:c< 4) :
   cGrid (transMask m) r c=cGrid m c r:=cGrid_mkMask4 (fun _ _ _ _=>cGrid_le_one m _ _) hr hc
lemma br7Code_lt7 (b0 b1 r0 r1:ℕ):br7Code b0 b1 r0 r1< 7:=by
 rcases b0 with _ | _ | b0 <;> rcases b1 with _ | _ | b1 <;>
   rcases r0 with _ | _ | r0 <;> rcases r1 with _ | _ | r1 <;> simp [br7Code]
def maskVal (m:ℕ) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ):ℤ:=((expandCornerOne m 1).map fun c=>(if c.pos then (1:ℤ) else -1)*cornerExact c tbT tbB tbL tbR cExtra).sum
lemma list_sum_flatMap {α:Type} (l:List α) (f:α->List ℤ) :
   (l.flatMap f).sum=(l.map fun a=>(f a).sum).sum:=by
 induction l with | nil=>simp | cons a l ih=>simp [List.flatMap_cons,ih]
lemma list_mul_sum (k:ℤ) (l:List ℤ):k*l.sum=(l.map (k*·)).sum:=by
 induction l with | nil=>simp | cons a l ih=>simp [mul_add,ih]
lemma expandCornerOne_mult_sum (m mult:ℕ) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ) :
   ((expandCornerOne m mult).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tbT tbB tbL tbR cExtra).sum=(mult:ℤ)*maskVal m tbT tbB tbL tbR cExtra:=by
 unfold maskVal expandCornerOne;dsimp only;simp only [List.map_flatMap,List.map_map,list_sum_flatMap,Function.comp_def];rw [list_mul_sum,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s1,tL1,lT1⟩ _=>?_);dsimp only [Function.comp_def];rw [list_mul_sum,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s2,tR1,rT1⟩ _=>?_);dsimp only [Function.comp_def];rw [list_mul_sum,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s3,bL1,lB1⟩ _=>?_);dsimp only [Function.comp_def];rw [list_mul_sum,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s4,bR1,rB1⟩ _=>?_);dsimp only [Function.comp_def];rw [mul_comm _ (mult:ℤ),mul_assoc];rfl
lemma list_sum_flatMap_comm {α β:Type} (l1:List α) (l2:List β) (f:α->β->ℤ) :
   (l1.map fun a=>(l2.map fun b=>f a b).sum).sum=(l2.map fun b=>(l1.map fun a=>f a b).sum).sum:=by
 induction l1 with
 | nil=>simp
 | cons a l1 ih=>
     simp only [List.map_cons,List.sum_cons,ih];clear ih
     induction l2 with
     | nil=>simp
     | cons b l2 ih2=>
         simp only [List.map_cons,List.sum_cons];linarith
lemma beqBool_comm (a b:Bool):beqBool a b=beqBool b a:=by
 cases a <;> cases b <;> rfl
lemma beqBool_swap23 (a b c d:Bool) :
   beqBool (beqBool a c) (beqBool b d)=beqBool (beqBool a b) (beqBool c d):=by
 cases a <;> cases b <;> cases c <;> cases d <;> rfl
lemma cSum2_le_four (m i j:ℕ):cSum2 m i j≤ 4:=by
 unfold cSum2;simp only [nat_add_eq];have:=cGrid_le_one m i j;have:=cGrid_le_one m i (j+1);have:=cGrid_le_one m (i+1) j;have:=cGrid_le_one m (i+1) (j+1);omega
lemma maskVal_hflip {m:ℕ} (hm:isValidCornerMask m=true)
   (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ)
   (hT:PalindromicFull tbT) (hB:PalindromicFull tbB) :
   maskVal (hflipMask m) tbT tbB tbL tbR cExtra=maskVal m tbT tbB tbR tbL cExtra:=by
 have hgv:=cGrid_hflipMask m;have hs00le:=cSum2_le_four m 0 0;have hs01le:=cSum2_le_four m 0 1;have hs02le:=cSum2_le_four m 0 2;have hs10le:=cSum2_le_four m 1 0;have hs20le:=cSum2_le_four m 2 0
 have hvalid:cSum2 m 1 2+cSum2 m 0 0=cSum2 m 1 0+cSum2 m 0 2∧cSum2 m 2 2+cSum2 m 0 0=cSum2 m 2 0+cSum2 m 0 2:=by
   unfold isValidCornerMask at hm;simp only [Bool.and_eq_true,Nat.beq_eq,nat_add_eq] at hm;exact ⟨hm.1.1.1.2,hm.1.2⟩
 have hs00':cSum2 (hflipMask m) 0 0=cSum2 m 0 2:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 have hs01':cSum2 (hflipMask m) 0 1=cSum2 m 0 1:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),Nat.reduceSub];omega
 have hs02':cSum2 (hflipMask m) 0 2=cSum2 m 0 0:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),Nat.reduceSub];omega
 have hs10':cSum2 (hflipMask m) 1 0=cSum2 m 1 2:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 have hs20':cSum2 (hflipMask m) 2 0=cSum2 m 2 2:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 unfold maskVal expandCornerOne;dsimp only;simp only [hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 2 2 (by omega) (by omega),hgv 2 3 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),hgv 3 2 (by omega) (by omega),hgv 3 3 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub,hs00',hs01',hs02',hs10',hs20'];simp only [List.map_flatMap,List.map_map,list_sum_flatMap,Function.comp_def];rw [list_sum_flatMap_comm];refine congrArg List.sum (List.map_congr_left fun x1 _=>?_);refine congrArg List.sum (List.map_congr_left fun x2 _=>?_);rw [list_sum_flatMap_comm];refine congrArg List.sum (List.map_congr_left fun x3 _=>?_);refine congrArg List.sum (List.map_congr_left fun x4 _=>?_);rw [beqBool_comm x2.1 x1.1,beqBool_comm x4.1 x3.1]
 congr 1
 apply cornerExact_hflip_gen _ _ tbT tbB tbL tbR cExtra hT hB
 . exact ⟨br7Code_lt7 _ _ _ _,br7Code_lt7 _ _ _ _⟩
 . exact ⟨br7Code_lt7 _ _ _ _,br7Code_lt7 _ _ _ _⟩
 . exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
 . simp only [nat_add_eq,nat_sub_eq];omega
 . simp only [nat_add_eq,nat_sub_eq];omega
 . simp only [nat_add_eq,nat_sub_eq];omega
lemma list_sum_opt_swap (b:Bool) (f:Bool × ℕ × ℕ->ℤ) :
   ((if b then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map
     fun x=>f (x.1,x.2.2,x.2.1)).sum=((if b then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map f).sum:=by
 cases b <;> (simp;try ring)
lemma maskVal_trans (m:ℕ) (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ) :
   maskVal (transMask m) tbT tbB tbL tbR cExtra=maskVal m tbL tbR tbT tbB cExtra:=by
 have hgv:=cGrid_transMask m
 have hs00':cSum2 (transMask m) 0 0=cSum2 m 0 0:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega)];omega
 have hs01':cSum2 (transMask m) 0 1=cSum2 m 1 0:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega)];omega
 have hs02':cSum2 (transMask m) 0 2=cSum2 m 2 0:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega)];omega
 have hs10':cSum2 (transMask m) 1 0=cSum2 m 0 1:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega)];omega
 have hs20':cSum2 (transMask m) 2 0=cSum2 m 0 2:=by
   unfold cSum2;simp only [nat_add_eq,Nat.zero_add,Nat.reduceAdd,hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega)];omega
 have hne1_comm:∀ a b c:ℕ,(Nat.beq a 1&&Nat.beq b 0&&Nat.beq c 0)=(Nat.beq a 1&&Nat.beq c 0&&Nat.beq b 0):=fun a b c=>by
   cases Nat.beq a 1 <;> cases Nat.beq b 0 <;> cases Nat.beq c 0 <;> rfl
 unfold maskVal expandCornerOne;dsimp only;simp only [hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 2 2 (by omega) (by omega),hgv 2 3 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),hgv 3 2 (by omega) (by omega),hgv 3 3 (by omega) (by omega),hs00',hs01',hs02',hs10',hs20'];simp only [hne1_comm,List.map_flatMap,List.map_map,list_sum_flatMap,Function.comp_def];rw [← list_sum_opt_swap];refine congrArg List.sum (List.map_congr_left fun x1 _=>?_);rw [list_sum_flatMap_comm];rw [← list_sum_opt_swap];refine congrArg List.sum (List.map_congr_left fun x2 _=>?_);rw [← list_sum_opt_swap];refine congrArg List.sum (List.map_congr_left fun x3 _=>?_);rw [← list_sum_opt_swap];refine congrArg List.sum (List.map_congr_left fun x4 _=>?_);dsimp only;rw [beqBool_swap23 x1.1 x2.1 x3.1 x4.1]
 congr 1
 exact cornerExact_trans_gen _ _ tbT tbB tbL tbR cExtra
   ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
def mergeNatAux (x:ℕ) (xs:List ℕ) (rec:List ℕ->List ℕ):List ℕ->List ℕ
 | []=>x :: xs
 | y :: ys=>if Nat.ble x y then x :: rec (y :: ys) else y :: mergeNatAux x xs rec ys
def mergeNat:List ℕ->List ℕ->List ℕ
 | [],ys=>ys
 | x :: xs,ys=>mergeNatAux x xs (mergeNat xs) ys
lemma mergeNat_perm:∀ (xs ys:List ℕ),(mergeNat xs ys).Perm (xs ++ ys)
 | [],ys=>by simp [mergeNat]
 | x :: xs,ys=>by
   have hgo:∀ zs,(mergeNatAux x xs (mergeNat xs) zs).Perm (x :: (xs ++ zs)):=by
     intro zs;induction zs with
     | nil=>simp [mergeNatAux]
     | cons y ys ih=>
       unfold mergeNatAux;split_ifs
       . exact (mergeNat_perm xs (y :: ys)).cons x
       . exact (ih.cons y).trans ((List.Perm.swap x y (xs ++ ys)).trans (List.perm_middle.symm.cons x))
   simpa [mergeNat] using hgo ys
def mergePairs:List (List ℕ)->List (List ℕ)
 | a :: b :: rest=>mergeNat a b :: mergePairs rest
 | xss=>xss
lemma mergePairs_perm:∀ (xss:List (List ℕ)),(mergePairs xss).flatten.Perm xss.flatten
 | []=>List.Perm.refl _
 | [_]=>List.Perm.refl _
 | a :: b :: rest=>by
   simp only [mergePairs,List.flatten_cons];rw [← List.append_assoc];exact (mergeNat_perm a b).append (mergePairs_perm rest)
def bsortAux:ℕ->List (List ℕ)->List ℕ
 | 0,xss=>xss.flatten
 | k+1,xss=>match xss with
   | []=>[]
   | [xs]=>xs
   | _=>bsortAux k (mergePairs xss)
lemma bsortAux_perm:∀ (k:ℕ) (xss:List (List ℕ)),(bsortAux k xss).Perm xss.flatten
 | 0,_=>List.Perm.refl _
 | _+1,[]=>List.Perm.refl _
 | _+1,[_]=>by simp [bsortAux]
 | k+1,a :: b :: rest=>(bsortAux_perm k (mergePairs (a :: b :: rest))).trans (mergePairs_perm (a :: b :: rest))
def bsort (xs:List ℕ):List ℕ:=bsortAux 12 (xs.map fun x=>[x])
lemma bsort_perm (xs:List ℕ):(bsort xs).Perm xs:=by
 have h:=bsortAux_perm 12 (xs.map fun x=>[x])
 have hf:∀ l:List ℕ,(l.map fun x=>[x]).flatten=l:=fun l=>by
   induction l with | nil=>rfl | cons _ _ ih=>simp [ih]
 rwa [hf xs] at h
lemma orbit_partition_sum (L:List ℕ) (R:List (ℕ × ℕ)) (canon:ℕ->ℕ) (F:ℕ->ℤ)
   (hinv:∀ m∈L,F m=F (canon m))
   (hsort:bsort (L.map canon)=R.flatMap fun p=>List.replicate p.2 p.1) :
   (L.map F).sum=(R.map fun p=>(p.2:ℤ)*F p.1).sum:=by
 have h1:(L.map F).sum=((L.map canon).map F).sum:=by
   rw [List.map_map];exact congrArg List.sum (List.map_congr_left hinv)
 have hperm:(L.map canon).Perm (R.flatMap fun p=>List.replicate p.2 p.1):=by
   rw [← hsort];exact (bsort_perm (L.map canon)).symm
 have h2:((L.map canon).map F).sum=((R.flatMap fun p=>List.replicate p.2 p.1).map F).sum:=(hperm.map F).sum_eq
 have h3:∀ S:List (ℕ × ℕ),((S.flatMap fun p=>List.replicate p.2 p.1).map F).sum=(S.map fun p=>(p.2:ℤ)*F p.1).sum:=fun S=>by
   induction S with
   | nil=>simp
   | cons p rest ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,ih]
 rw [h1,h2,h3]
def d4Min (a b:ℕ):ℕ:=if Nat.ble a b then a else b
def d4Canon (m:ℕ):ℕ:=
 let m1:=hflipMask m
 let m2:=transMask m
 let m3:=hflipMask m2
 let m4:=transMask m1
 let m5:=transMask m3
 let m6:=hflipMask m4
 let m7:=hflipMask m5
 d4Min (d4Min (d4Min m m1) (d4Min m2 m3)) (d4Min (d4Min m4 m5) (d4Min m6 m7))
lemma validCornerMasks_all_valid:validCornerMasks.all isValidCornerMask=true:=by
 decide +kernel
lemma isValidCornerMask_hflip {m:ℕ} (hm:isValidCornerMask m=true) :
   isValidCornerMask (hflipMask m)=true:=by
 have hg:=cGrid_hflipMask m
 have hsum:∀ i< 3,∀ j< 3,cSum2 (hflipMask m) i j=cSum2 m i (2-j):=fun i hi j hj=>by
   unfold cSum2;simp only [nat_add_eq];rw [hg i j (by omega) (by omega),hg i (j+1) (by omega) (by omega),hg (i+1) j (by omega) (by omega),hg (i+1) (j+1) (by omega) (by omega)];rw [show 3-(j+1)=2-j by omega,show 3-j=(2-j)+1 by omega];omega
 have hle:=cSum2_le_four m 0 2;unfold isValidCornerMask at hm ⊢;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,nat_add_eq] at hm ⊢;rw [hg 0 0 (by omega) (by omega),hg 0 1 (by omega) (by omega),hg 0 2 (by omega) (by omega),hg 0 3 (by omega) (by omega),hg 1 0 (by omega) (by omega),hg 1 3 (by omega) (by omega),hg 2 0 (by omega) (by omega),hg 2 3 (by omega) (by omega),hg 3 0 (by omega) (by omega),hg 3 1 (by omega) (by omega),hg 3 2 (by omega) (by omega),hg 3 3 (by omega) (by omega),hsum 0 (by omega) 0 (by omega),hsum 0 (by omega) 1 (by omega),hsum 0 (by omega) 2 (by omega),hsum 1 (by omega) 0 (by omega),hsum 1 (by omega) 1 (by omega),hsum 1 (by omega) 2 (by omega),hsum 2 (by omega) 0 (by omega),hsum 2 (by omega) 1 (by omega),hsum 2 (by omega) 2 (by omega)];simp only [Nat.sub_zero,Nat.reduceSub];rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,_⟩;exact ⟨⟨⟨⟨⟨⟨⟨⟨h2,h1⟩,h4⟩,h3⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
lemma isValidCornerMask_trans {m:ℕ} (hm:isValidCornerMask m=true) :
   isValidCornerMask (transMask m)=true:=by
 have hg:=cGrid_transMask m
 have hsum:∀ i< 3,∀ j< 3,cSum2 (transMask m) i j=cSum2 m j i:=fun i hi j hj=>by
   unfold cSum2;simp only [nat_add_eq];rw [hg i j (by omega) (by omega),hg i (j+1) (by omega) (by omega),hg (i+1) j (by omega) (by omega),hg (i+1) (j+1) (by omega) (by omega)];omega
 unfold isValidCornerMask at hm ⊢;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,nat_add_eq] at hm ⊢;rw [hg 0 0 (by omega) (by omega),hg 0 1 (by omega) (by omega),hg 0 2 (by omega) (by omega),hg 0 3 (by omega) (by omega),hg 1 0 (by omega) (by omega),hg 1 3 (by omega) (by omega),hg 2 0 (by omega) (by omega),hg 2 3 (by omega) (by omega),hg 3 0 (by omega) (by omega),hg 3 1 (by omega) (by omega),hg 3 2 (by omega) (by omega),hg 3 3 (by omega) (by omega),hsum 0 (by omega) 0 (by omega),hsum 0 (by omega) 1 (by omega),hsum 0 (by omega) 2 (by omega),hsum 1 (by omega) 0 (by omega),hsum 1 (by omega) 1 (by omega),hsum 1 (by omega) 2 (by omega),hsum 2 (by omega) 0 (by omega),hsum 2 (by omega) 1 (by omega),hsum 2 (by omega) 2 (by omega)];rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩;exact ⟨⟨⟨⟨⟨⟨⟨⟨h1.symm,h3.symm⟩,h2.symm⟩,h4.symm⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,h9⟩
lemma validCornerMasks_trans_valid :
   validCornerMasks.all (fun m=>isValidCornerMask (transMask m))=true:=List.all_eq_true.mpr fun m hm=>isValidCornerMask_trans (List.all_eq_true.mp validCornerMasks_all_valid m hm)
lemma validCornerMasks_th_valid :
   validCornerMasks.all (fun m=>isValidCornerMask (transMask (hflipMask m)))=true:=List.all_eq_true.mpr fun m hm=>isValidCornerMask_trans (isValidCornerMask_hflip (List.all_eq_true.mp validCornerMasks_all_valid m hm))
lemma validCornerMasks_tht_valid :
   validCornerMasks.all (fun m=>isValidCornerMask (transMask (hflipMask (transMask m))))=true:=List.all_eq_true.mpr fun m hm=>isValidCornerMask_trans (isValidCornerMask_hflip (isValidCornerMask_trans (List.all_eq_true.mp validCornerMasks_all_valid m hm)))
lemma d4_partition_check :
   bsort (validCornerMasks.map d4Canon)=d4CornerMasks.flatMap (fun p=>List.replicate p.2 p.1):=by
 decide +kernel
def cornersFullSum (tbT tbB tbL tbR:UnpFull) (cExtra:ℕ):ℤ:=(validCornerMasks.map fun m=>maskVal m tbT tbB tbL tbR cExtra).sum
lemma d4_sum_eq_cornersFull (tp:UnpFull) (cExtra:ℕ) (hpal:PalindromicFull tp) :
   (cornersD4.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tp tp tp tp cExtra).sum=cornersFullSum tp tp tp tp cExtra:=by
 unfold cornersD4 cornersFullSum;rw [List.map_flatMap,list_sum_flatMap];have h1:(d4CornerMasks.map fun p=>((expandCornerOne p.1 p.2).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*cornerExact c tp tp tp tp cExtra).sum).sum=(d4CornerMasks.map fun p=>(p.2:ℤ)*maskVal p.1 tp tp tp tp cExtra).sum:=congrArg List.sum (List.map_congr_left fun p _=>expandCornerOne_mult_sum p.1 p.2 tp tp tp tp cExtra);rw [h1];symm;apply orbit_partition_sum validCornerMasks d4CornerMasks d4Canon
   (fun m=>maskVal m tp tp tp tp cExtra) _ d4_partition_check
 intro m hm;have hv0:=List.all_eq_true.mp validCornerMasks_all_valid m hm;have hv2:=List.all_eq_true.mp validCornerMasks_trans_valid m hm;have hv4:=List.all_eq_true.mp validCornerMasks_th_valid m hm;have hv5:=List.all_eq_true.mp validCornerMasks_tht_valid m hm;have h1':maskVal (hflipMask m) tp tp tp tp cExtra=maskVal m tp tp tp tp cExtra:=maskVal_hflip hv0 tp tp tp tp cExtra hpal hpal;have h2':maskVal (transMask m) tp tp tp tp cExtra=maskVal m tp tp tp tp cExtra:=maskVal_trans m tp tp tp tp cExtra
 have h3':maskVal (hflipMask (transMask m)) tp tp tp tp cExtra=maskVal m tp tp tp tp cExtra:=by
   rw [maskVal_hflip hv2 tp tp tp tp cExtra hpal hpal,h2']
 have h4':maskVal (transMask (hflipMask m)) tp tp tp tp cExtra=maskVal m tp tp tp tp cExtra:=by
   rw [maskVal_trans,h1']
 have h5':maskVal (transMask (hflipMask (transMask m))) tp tp tp tp cExtra=maskVal m tp tp tp tp cExtra:=by
   rw [maskVal_trans,h3']
 have h6':maskVal (hflipMask (transMask (hflipMask m))) tp tp tp tp cExtra=maskVal m tp tp tp tp cExtra:=by
   rw [maskVal_hflip hv4 tp tp tp tp cExtra hpal hpal,h4']
 have h7':maskVal (hflipMask (transMask (hflipMask (transMask m)))) tp tp tp tp cExtra=maskVal m tp tp tp tp cExtra:=by
   rw [maskVal_hflip hv5 tp tp tp tp cExtra hpal hpal,h5']
 have hmin:∀ a b,maskVal m tp tp tp tp cExtra=maskVal a tp tp tp tp cExtra->maskVal m tp tp tp tp cExtra=maskVal b tp tp tp tp cExtra->maskVal m tp tp tp tp cExtra=maskVal (d4Min a b) tp tp tp tp cExtra:=by
   intro a b ha hb;unfold d4Min;split_ifs <;> assumption
 unfold d4Canon;dsimp only;exact hmin _ _ (hmin _ _ (hmin _ _ rfl h1'.symm) (hmin _ _ h2'.symm h3'.symm))
   (hmin _ _ (hmin _ _ h4'.symm h5'.symm) (hmin _ _ h6'.symm h7'.symm))
lemma combine4C2_d4_eq (tp:UnpFull) (hNz:UnpFullNzValid tp) (hpal:PalindromicFull tp) :
   combine4C2 cornersD4C2 tp tp tp tp=cornersFullSum tp tp tp tp 2:=by
 rw [combine4C2_eq cornersD4C2 tp tp tp tp
     (fun c hc=>Nat.ble_eq.mp (List.mem_filter.mp hc).2) hNz hNz hNz hNz]
 unfold cornersD4C2;rw [sum_filter_cornerExact cornersD4 tp tp tp tp 2 (by omega),d4_sum_eq_cornersFull tp 2 hpal]
lemma combine4K3_d4_eq (tp:UnpFull) (hpal:PalindromicFull tp) :
   combine4K3 cornersD4C3 tp=cornersFullSum tp tp tp tp 3:=by
 rw [combine4K3_eq cornersD4C3 tp (fun c hc=>Nat.ble_eq.mp (List.mem_filter.mp hc).2)];unfold cornersD4C3;rw [sum_filter_cornerExact cornersD4 tp tp tp tp 3 (by omega),d4_sum_eq_cornersFull tp 3 hpal]
lemma lt_p1 (n:ℕ):n< n+2:=Nat.lt_succ_of_lt (Nat.lt_succ_self n)
lemma lt_s1 (n:ℕ):1< n+2:=Nat.succ_lt_succ (Nat.zero_lt_succ n)
lemma lt_s2 (n:ℕ):2< n+3:=Nat.succ_lt_succ (lt_s1 n)
lemma lt_s3 (n:ℕ):3< n+4:=Nat.succ_lt_succ (lt_s2 n)
lemma lt_a2 (n:ℕ):n+2< n+4:=Nat.lt_succ_of_lt (Nat.lt_succ_self (n+2))
lemma lt_a1 (n:ℕ):n+1< n+4:=Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (n+1)))
lemma arr21_getA_all {α:Type} {P:α->Prop} (a:Arr21 α)
   (h:P a.x0∧P a.x1∧P a.x2∧P a.x3∧P a.x4∧P a.x5∧P a.x6∧P a.x7∧P a.x8∧P a.x9∧P a.x10∧P a.x11∧P a.x12∧P a.x13∧P a.x14∧P a.x15∧P a.x16∧P a.x17∧P a.x18∧P a.x19∧P a.x20)
   (x y:ℕ):P (a.getA x y):=by
 unfold Arr21.getA;rcases x with _ | _ | _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | _ | _ | y <;> tauto
lemma arr7_get_all {α:Type} {P:α->Prop} (a:Arr7 α)
   (h:P a.x0∧P a.x1∧P a.x2∧P a.x3∧P a.x4∧P a.x5∧P a.x6) (i:ℕ) :
   P (a.get i):=by
 unfold Arr7.get;rcases i with _ | _ | _ | _ | _ | _ | i <;> tauto
lemma unpackCell4_nzValid (a0 a1 a2:Arr3 Lvl6) (x y:ℕ) :
   ((unpackCell4 a0 a1 a2).getA x y).NzValid:=by
 unfold unpackCell4;split_ifs
 . rw [zeroMat3_getA];exact Mat3.nzValid_zero
 . extract_lets
   apply arr21_getA_all (P:=Mat3.NzValid);refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   all_goals first | exact Mat3.nzValid_mkMat3 _ _ _ _ _ _ _ _ _ | exact Mat3.nzValid_zero
lemma buildUnpFull4_nzValid (a:AllState) (sel:RowState->Arr7 (Arr3 Lvl6)) :
   UnpFullNzValid (buildUnpFull4 a sel):=by
 intro i j a0 a1;unfold buildUnpFull4
 extract_lets row
 refine arr7_get_all (P:=fun (r:Arr7 (Arr21 Mat3))=>((r.get j).getA a0 a1).NzValid) _ ?_ i;refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 all_goals
   dsimp only [row];refine arr7_get_all (P:=fun (c:Arr21 Mat3)=>(c.getA a0 a1).NzValid) _ ?_ j;refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   all_goals exact unpackCell4_nzValid _ _ _ _ _
def arr3Get {α:Type} (a:Arr3 α) (i:Fin 3):α:=match i.val with | 0=>a.x0 | 1=>a.x1 | _=>a.x2
lemma buildUnpFull4_get (a:AllState) (sel:RowState->Arr7 (Arr3 Lvl6)) (brL brR:Fin 7) :
   ((buildUnpFull4 a sel).get brL.val).get brR.val=unpackCell4 ((sel (allStateGet a brL 0)).get brR.val)
       ((sel (allStateGet a brL 1)).get brR.val)
       ((sel (allStateGet a brL 2)).get brR.val):=by
 fin_cases brL <;> fin_cases brR <;> rfl
lemma buildUnpFull4_spec (a:AllState) (sel:RowState->Arr7 (Arr3 Lvl6))
   (F:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (hsel:∀ brL brR crL crR,arr3Get ((sel (allStateGet a brL crL)).get brR.val) crR=encodeLvl6 (F brL brR crL crR))
   (hb:∀ brL brR crL crR a0 a1 ec,a0+a1+ec≤ 3->F brL brR crL crR a0 a1 ec< B1)
   (brL brR:Fin 7) (crL crR:Fin 3) {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 3) (hec:ec≤ 1) :
   (((((buildUnpFull4 a sel).get brL.val).get brR.val).getA a0 a1).getM crL crR).getC ec=F brL brR crL crR a0 a1 ec:=by
 rw [buildUnpFull4_get]
 set r0:=(sel (allStateGet a brL 0)).get brR.val
 set r1:=(sel (allStateGet a brL 1)).get brR.val
 set r2:=(sel (allStateGet a brL 2)).get brR.val
 have hv:∀ i j:Fin 3,(match i.val,j.val with
     | 0,0=>r0.x0 | 0,1=>r0.x1 | 0,2=>r0.x2
     | 1,0=>r1.x0 | 1,1=>r1.x1 | 1,2=>r1.x2
     | 2,0=>r2.x0 | 2,1=>r2.x1 | _,_=>r2.x2)=encodeLvl6 (F brL brR i j):=by
   intro i j;have h:=hsel brL brR i j;unfold arr3Get at h
   fin_cases i <;> fin_cases j <;> exact h
 exact (unpackCell4_spec r0.x0 r0.x1 r0.x2 r1.x0 r1.x1 r1.x2 r2.x0 r2.x1 r2.x2
   (F brL brR) hv (hb brL brR) ha hec crL crR).1
lemma finishFull7_arr3Get (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (brR:Fin 7) (crR:Fin 3) :
   arr3Get ((finishFull7 (encodeVec17 f)).get brR.val) crR=encodeLvl6 (semFinish f brR crR):=finishFull7_encode f brR crR
def stripCount (modes:List ColMode) (brL brR:Fin 7) (crL crR:Fin 3) (a0 a1 ec:ℕ):ℕ:=∑ s:Fin (modes.length+2)->Bool × Bool × Bool,if runStripOk brL brR crL crR modes s=true∧prefA0 s=a0∧prefA1 s=a1∧stripEC modes s=ec
   then stripWt modes s else 0
lemma semFinish_semSteps_eq_stripCount (brL brR:Fin 7) (crL crR:Fin 3)
   (modes:List ColMode) (a0 a1 ec:ℕ) :
   semFinish (semSteps modes (semInit brL crL)) brR crR a0 a1 ec=stripCount modes brL brR crL crR a0 a1 ec:=semFinish_semSteps_eq_sum brL brR crL crR modes a0 a1 ec
lemma exists_stTup (b0 b1 b2 n0 n1 n2:Bool)
   (h0:b0=b1->n0=false)
   (h1:n1=true->b0=false∧b1=true∧b2=false)
   (h2:n2=true->b1=false∧b2=true) :
   ∃ si:Fin 17,stTup si=(b0,b1,b2,n0,n1,n2):=by
 revert b0 b1 b2 n0 n1 n2 h0 h1 h2;decide
lemma crTup_req_imp_c (i:Fin 3):(crTup i).2=true->(crTup i).1=true:=by
 revert i;decide
def modeCellOk (md:ColMode) (b1 b2 prevB2 nextB2:Bool):Prop:=match md with
 | .plain=>b2=true->b1=true∨prevB2=true∨nextB2=true
 | .intReq=>b2=true
 | .int2zReq | .intOpt=>True
 | .intZero=>b2=false
 | .twoRow=>prevB2=false∧b2=false
 | .twoRowHit=>prevB2=false∧b2=false∧b1=false
def stripLocalOk (brL brR:Fin 7) (crL crR:Fin 3) (modes:List ColMode)
   (s:Fin (modes.length+2)->Bool × Bool × Bool):Prop:=
 let (pL0,pL1,reqL0,reqL1):=br7Tup brL
 let (pR0,pR1,reqR0,reqR1):=br7Tup brR
 let (cL,reqCL):=crTup crL
 let (cR,reqCR):=crTup crR
 (s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(s ⟨modes.length+1,Nat.lt_succ_self _⟩).2.2=cR∧(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(reqR0=true->(s ⟨modes.length+1,Nat.lt_succ_self _⟩).1=pR0)∧(reqR1=true->(s ⟨modes.length+1,Nat.lt_succ_self _⟩).2.1=pR1)∧(reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true)∧(reqCR=true->(s ⟨modes.length+1,Nat.lt_succ_self _⟩).2.1=true∨(s ⟨modes.length,lt_p1 _⟩).2.2=true)∧(∀ j:Fin (modes.length+2),
   let prev0:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let next0:=if h:j.val+1=modes.length+2 then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=prev0∨(s j).1=next0)∧(∀ j:Fin (modes.length+2),(s j).2.1=true->
   let prev1:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let next1:=if h:j.val+1=modes.length+2 then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨prev1=true∨next1=true∨(s j).2.2=true)∧(∀ k:Fin modes.length,modeCellOk (modes.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
     (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2)
lemma hnd0_iff (p0 p1 prev0 b0:Bool) :
   (!(!(p0==p1||p0==prev0))||(b0==p0))=true↔(p0=p1∨p0=prev0∨p0=b0):=by
 revert p0 p1 prev0 b0;decide
lemma hnd0_fin_iff (p0 p1 prev0 r0:Bool) :
   (!(!(p0==p1||p0==prev0))||(p0==r0))=true↔(p0=p1∨p0=prev0∨p0=r0):=by
 revert p0 p1 prev0 r0;decide
lemma hnd1_fin_iff (p0 p1 p2 prev1 r1:Bool) :
   (!(p1&&!p0&&!prev1&&!p2)||(p1==r1))=true↔(p1=true->p0=true∨prev1=true∨r1=true∨p2=true):=by
 revert p0 p1 p2 prev1 r1;decide
lemma hnd1_iff (p0 p1 p2 prev1 b1:Bool) :
   (!(p1&&!p0&&!prev1&&!p2)||(b1==p1))=true↔(p1=true->p0=true∨prev1=true∨b1=true∨p2=true):=by
 revert p0 p1 p2 prev1 b1;decide
lemma hnd2_plain_iff (p1 p2 prev2 b2:Bool) :
   (!(p2&&!p1&&!prev2)||b2)=true↔(p2=true->p1=true∨prev2=true∨b2=true):=by
 revert p1 p2 prev2 b2;decide
lemma hnd2_init_iff (reqCL p1 b2:Bool) :
   (!(reqCL&&!p1)||b2)=true↔(reqCL=true->p1=true∨b2=true):=by
 revert reqCL p1 b2;decide
lemma hfin_cr_iff (reqCR cR b1 p2:Bool) (h:reqCR=true->cR=true) :
   (!reqCR||(cR&&(b1||p2)))=true↔(reqCR=true->b1=true∨p2=true):=by
 revert reqCR cR b1 p2 h;decide
lemma hreq_iff (req b p:Bool) :
   (!req||(b==p))=true↔(req=true->b=p):=by
 revert req b p;decide
lemma runPrefixAt_spec (brL:Fin 7) (crL:Fin 3) (modes:List ColMode)
   (s:Fin (modes.length+1)->Bool × Bool × Bool) :
   ∀ k (hk:k≤ modes.length) (si:Fin 17),runPrefixAt brL crL modes s k hk=some si ↔
       let (pL0,pL1,reqL0,reqL1):=br7Tup brL
       let (cL,reqCL):=crTup crL
       let (sb0,sb1,sb2,sn0,sn1,sn2):=stTup si
       let prev0k:=if _:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
       let prev1k:=if _:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
       sb0=(s ⟨k,by omega⟩).1∧sb1=(s ⟨k,by omega⟩).2.1∧sb2=(s ⟨k,by omega⟩).2.2∧sn0=!(sb0==sb1||sb0==prev0k)∧sn1=(sb1&&!sb0&&!prev1k&&!sb2)∧sn2=(if hk0:k=0 then reqCL&&!sb1
              else if modes.get ⟨k-1,by omega⟩=.plain then sb2&&!sb1&&!(s ⟨k-1,by omega⟩).2.2
              else false)∧(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(∀ j (hj:j< k),
         let prev0:=if _:j=0 then pL0 else (s ⟨j-1,by omega⟩).1
         let prev1:=if _:j=0 then pL1 else (s ⟨j-1,by omega⟩).2.1
         ((s ⟨j,by omega⟩).1=(s ⟨j,by omega⟩).2.1∨(s ⟨j,by omega⟩).1=prev0∨(s ⟨j,by omega⟩).1=(s ⟨j+1,by omega⟩).1)∧((s ⟨j,by omega⟩).2.1=true->(s ⟨j,by omega⟩).1=true∨prev1=true∨(s ⟨j+1,by omega⟩).2.1=true∨(s ⟨j,by omega⟩).2.2=true)∧(if hj0:j=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
          else modes.get ⟨j-1,by omega⟩=.plain->(s ⟨j,by omega⟩).2.2=true->(s ⟨j,by omega⟩).2.1=true∨(s ⟨j-1,by omega⟩).2.2=true∨(s ⟨j+1,by omega⟩).2.2=true))∧(∀ j (hj:j< k),match modes.get ⟨j,by omega⟩ with
         | .plain | .int2zReq | .intOpt=>True
         | .intReq=>(s ⟨j+1,by omega⟩).2.2=true
         | .intZero=>(s ⟨j+1,by omega⟩).2.2=false
         | .twoRow=>(s ⟨j,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.2=false
         | .twoRowHit=>(s ⟨j,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.1=false)
 | 0,_,si=>by
     unfold runPrefixAt;rw [initColState_eq_some_iff];unfold initOk;simp only [Bool.and_eq_true,beq_iff_eq,hreq_iff,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,and_true,↓reduceDIte];rcases hst:stTup si with ⟨sb0,sb1,sb2,sn0,sn1,sn2⟩;rcases hbr:br7Tup brL with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hcr:crTup crL with ⟨cL,reqCL⟩;dsimp only;constructor
     . rintro ⟨hb2,⟨⟨⟨⟨⟨⟨⟨hL0,hL1⟩,h0⟩,h1⟩,h2⟩,hn0⟩,hn1⟩,hn2⟩⟩
       refine ⟨h0,h1,h2.trans hb2.symm,?_,?_,?_,hb2,hL0,hL1⟩
       . rw [hn0,h0,h1]
       . rw [hn1,h0,h1,h2]
       . rw [hn2,h1]
     . rintro ⟨h0,h1,h2,hn0,hn1,hn2,hb2,hL0,hL1⟩
       refine ⟨hb2,⟨⟨⟨⟨⟨⟨⟨hL0,hL1⟩,h0⟩,h1⟩,h2.trans hb2⟩,?_⟩,?_⟩,?_⟩⟩
       . rw [hn0,h0,h1]
       . rw [hn1,h0,h1,h2.trans hb2]
       . rw [hn2,h1]
 | k+1,hk,di=>by
     unfold runPrefixAt;rw [Option.bind_eq_some_iff];have ih:=runPrefixAt_spec brL crL modes s k (by omega)
     simp_rw [ih,nextColState_eq_some_iff]
     rcases hbr:br7Tup brL with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hcr:crTup crL with ⟨cL,reqCL⟩;rcases hdi:stTup di with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,Nat.add_sub_cancel];have hsn2_cond:∀ (hc0:(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL),
         let sn2k:=if hk0:k=0 then reqCL&&!(s ⟨k,by omega⟩).2.1
           else if modes.get ⟨k-1,by omega⟩=.plain then
             (s ⟨k,by omega⟩).2.2&&!(s ⟨k,by omega⟩).2.1&&!(s ⟨k-1,by omega⟩).2.2
           else false
         (sn2k=true->(s ⟨k,by omega⟩).2.1=false∧(s ⟨k,by omega⟩).2.2=true)∧((!sn2k||(s ⟨k+1,by omega⟩).2.2)=true↔if hk0:k=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
           else modes.get ⟨k-1,by omega⟩=.plain->(s ⟨k,by omega⟩).2.2=true->(s ⟨k,by omega⟩).2.1=true∨(s ⟨k-1,by omega⟩).2.2=true∨(s ⟨k+1,by omega⟩).2.2=true):=by
       intro hc0;dsimp only
       by_cases hk0:k=0
       . subst hk0
         simp only [↓reduceDIte];refine ⟨fun h=>?_,hnd2_init_iff reqCL _ _⟩;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;have hc:=crTup_req_imp_c crL (by rw [hcr];exact h.1);rw [hcr] at hc;dsimp only at hc;exact ⟨h.2,hc0.trans hc⟩
       . simp only [hk0,↓reduceDIte]
         by_cases hpl:modes.get ⟨k-1,by omega⟩=.plain
         . simp only [hpl,↓reduceIte,forall_const]
           refine ⟨fun h=>?_,hnd2_plain_iff _ _ _ _⟩;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.2,h.1.1⟩
         . simp only [hpl,↓reduceIte,IsEmpty.forall_iff,iff_true]
           refine ⟨(fun h=>by cases h),?_⟩;rfl
     constructor
     . rintro ⟨si,⟨⟨hp0,hp1,hp2,hn0,hn1,hn2,hc0,hL0,hL1,hprev,hmdprev⟩,hcol,hedge⟩⟩
       have hcol0:db0=(s ⟨k+1,by omega⟩).1:=by
         have:=congrArg Prod.fst hcol;exact this.symm
       have hcol1:db1=(s ⟨k+1,by omega⟩).2.1:=by
         have:=congrArg (fun p=>p.2.1) hcol;exact this.symm
       have hcol2:db2=(s ⟨k+1,by omega⟩).2.2:=by
         have:=congrArg (fun p=>p.2.2) hcol;exact this.symm
       unfold edgeOk at hedge;rw [hdi] at hedge;rcases hsi:stTup si with ⟨p0,p1,p2,n0,n1,n2⟩;rw [hsi] at hp0 hp1 hp2 hn0 hn1 hn2 hedge;dsimp only at hp0 hp1 hp2 hn0 hn1 hn2 hedge;have hsn2_c:=hsn2_cond hc0;have hnd2_iff_cur:=hsn2_c.2;have hstep :
           dn0=!(db0==db1||db0==(s ⟨k,by omega⟩).1)∧dn1=(db1&&!db0&&!(s ⟨k,by omega⟩).2.1&&!db2)∧dn2=(if modes.get ⟨k,hk⟩=.plain then db2&&!db1&&!(s ⟨k,by omega⟩).2.2 else false)∧((s ⟨k,by omega⟩).1=(s ⟨k,by omega⟩).2.1∨(s ⟨k,by omega⟩).1=(if h:k=0 then pL0 else (s ⟨k-1,by omega⟩).1)∨(s ⟨k,by omega⟩).1=(s ⟨k+1,by omega⟩).1)∧((s ⟨k,by omega⟩).2.1=true->(s ⟨k,by omega⟩).1=true∨(if h:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1)=true∨(s ⟨k+1,by omega⟩).2.1=true∨(s ⟨k,by omega⟩).2.2=true)∧(if hk0:k=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
            else modes.get ⟨k-1,by omega⟩=.plain->(s ⟨k,by omega⟩).2.2=true->(s ⟨k,by omega⟩).2.1=true∨(s ⟨k-1,by omega⟩).2.2=true∨(s ⟨k+1,by omega⟩).2.2=true)∧(match modes.get ⟨k,hk⟩ with
            | .plain | .int2zReq | .intOpt=>True
            | .intReq=>(s ⟨k+1,by omega⟩).2.2=true
            | .intZero=>(s ⟨k+1,by omega⟩).2.2=false
            | .twoRow=>(s ⟨k,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.2=false
            | .twoRowHit=>(s ⟨k,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.1=false):=by
         cases hmd:modes.get ⟨k,hk⟩ <;> rw [hmd] at hedge <;>
           simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hedge
         ·
           obtain ⟨⟨⟨⟨⟨hok0,hok1⟩,hok2⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,hcol0,hnd0_iff] at hok0;rw [hn1,hp0,hp1,hp2,hcol1,hnd1_iff] at hok1;rw [hn2,hp1,hp2,hcol2,hnd2_iff_cur] at hok2;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2,hp2],hok0,hok1,hok2,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨hok0,hok1⟩,hok2⟩,hdb2⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,hcol0,hnd0_iff] at hok0;rw [hn1,hp0,hp1,hp2,hcol1,hnd1_iff] at hok1;rw [hn2,hp1,hp2,hcol2,hnd2_iff_cur] at hok2;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],hok0,hok1,hok2,hcol2.symm.trans hdb2⟩
         ·
           obtain ⟨⟨⟨⟨⟨hok0,hok1⟩,hok2⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,hcol0,hnd0_iff] at hok0;rw [hn1,hp0,hp1,hp2,hcol1,hnd1_iff] at hok1;rw [hn2,hp1,hp2,hcol2,hnd2_iff_cur] at hok2;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],hok0,hok1,hok2,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨hp2f,hn2f⟩,hdb2f⟩,⟨hok0,hok1⟩⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,hcol0,hnd0_iff] at hok0;rw [hn1,hp0,hp1,hp2,hcol1,hnd1_iff] at hok1;have hok2:(!n2||(s ⟨k+1,by omega⟩).2.2)=true:=by simp [hn2f]
           rw [hn2,hp1,hp2,hnd2_iff_cur] at hok2;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1,hdb2f];simp,by simp [hdn2],hok0,hok1,hok2,⟨hp2.symm.trans hp2f,hcol2.symm.trans hdb2f⟩⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨⟨hp2f,hn2f⟩,hdb2f⟩,hdb1f⟩,⟨hok0,hok1⟩⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,hcol0,hnd0_iff] at hok0;rw [hn1,hp0,hp1,hp2,hcol1,hnd1_iff] at hok1;have hok2:(!n2||(s ⟨k+1,by omega⟩).2.2)=true:=by simp [hn2f]
           rw [hn2,hp1,hp2,hnd2_iff_cur] at hok2;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hdb1f];simp,by simp [hdn2],hok0,hok1,hok2,⟨hp2.symm.trans hp2f,hcol2.symm.trans hdb2f,hcol1.symm.trans hdb1f⟩⟩
         ·
           obtain ⟨⟨⟨⟨⟨hok0,hok1⟩,hok2⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,hcol0,hnd0_iff] at hok0;rw [hn1,hp0,hp1,hp2,hcol1,hnd1_iff] at hok1;rw [hn2,hp1,hp2,hcol2,hnd2_iff_cur] at hok2;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],hok0,hok1,hok2,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨hok0,hok1⟩,hok2⟩,hdb2f⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,hcol0,hnd0_iff] at hok0;rw [hn1,hp0,hp1,hp2,hcol1,hnd1_iff] at hok1;rw [hn2,hp1,hp2,hcol2,hnd2_iff_cur] at hok2;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],hok0,hok1,hok2,hcol2.symm.trans hdb2f⟩
       obtain ⟨hdn0,hdn1,hdn2,hok0,hok1,hok2,hmdk⟩:=hstep;refine ⟨hcol0,hcol1,hcol2,hdn0,hdn1,hdn2,hc0,hL0,hL1,?_,?_⟩
       . intro j hj
         by_cases hjk:j< k
         . exact hprev j hjk
         . have hjeq:j=k:=by omega
           subst hjeq;exact ⟨hok0,hok1,hok2⟩
       . intro j hj
         by_cases hjk:j< k
         . exact hmdprev j hjk
         . have hjeq:j=k:=by omega
           subst hjeq;exact hmdk
     . rintro ⟨hcol0,hcol1,hcol2,hdn0,hdn1,hdn2,hc0,hL0,hL1,hall,hmdall⟩
       set p0:=(s ⟨k,by omega⟩).1
       set p1:=(s ⟨k,by omega⟩).2.1
       set p2:=(s ⟨k,by omega⟩).2.2
       set prev0k:=if h:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
       set prev1k:=if h:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
       set n0:=!(p0==p1||p0==prev0k)
       set n1:=p1&&!p0&&!prev1k&&!p2
       set n2:=if hk0:k=0 then reqCL&&!p1
                 else if modes.get ⟨k-1,by omega⟩=.plain then p2&&!p1&&!(s ⟨k-1,by omega⟩).2.2
                 else false
       have hsn2_c:=hsn2_cond hc0;obtain ⟨si,hsi⟩:=exists_stTup p0 p1 p2 n0 n1 n2
         (fun h=>by simp [n0,h])
         (fun h=>by simp only [n1,Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.1.2,h.1.1.1,h.2⟩)
         (fun h=>hsn2_c.1 h)
       refine ⟨si,?_,?_,?_⟩
       . rw [hsi];dsimp only
         exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc0,hL0,hL1,fun j hj=>hall j (by omega),fun j hj=>hmdall j (by omega)⟩
       . ext <;> [exact hcol0.symm;exact hcol1.symm;exact hcol2.symm]
       . unfold edgeOk;rw [hsi,hdi];dsimp only
         obtain ⟨hok0,hok1,hok2⟩:=hall k (by omega);have hmdk:=hmdall k (by omega)
         have hok0':(!n0||(db0==p0))=true:=by
           rw [hcol0];exact (hnd0_iff p0 p1 prev0k _).mpr hok0
         have hok1':(!n1||(db1==p1))=true:=by
           rw [hcol1];exact (hnd1_iff p0 p1 p2 prev1k _).mpr hok1
         have hok2':(!n2||db2)=true:=by
           rw [hcol2];exact hsn2_c.2.mpr hok2
         cases hmd:modes.get ⟨k,hk⟩ <;> rw [hmd] at hdn2 hmdk <;>
           simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hcol2.trans hmdk⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . have hn2f:n2=false:=by
             by_contra hn2t;push Not at hn2t
             have ht:=hsn2_c.1 (by cases hn:n2 <;> simp_all)
             exact Bool.noConfusion (hmdk.1.symm.trans ht.2)
           exact ⟨⟨⟨⟨⟨⟨hmdk.1,hn2f⟩,hcol2.trans hmdk.2⟩,⟨hok0',hok1'⟩⟩,hdn0⟩,by rw [hdn1,hcol2.trans hmdk.2];simp⟩,by simpa using hdn2⟩
         . have hn2f:n2=false:=by
             by_contra hn2t;push Not at hn2t
             have ht:=hsn2_c.1 (by cases hn:n2 <;> simp_all)
             exact Bool.noConfusion (hmdk.1.symm.trans ht.2)
           exact ⟨⟨⟨⟨⟨⟨⟨hmdk.1,hn2f⟩,hcol2.trans hmdk.2.1⟩,hcol1.trans hmdk.2.2⟩,⟨hok0',hok1'⟩⟩,hdn0⟩,by rw [hdn1,hcol1.trans hmdk.2.2];simp⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hcol2.trans hmdk⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
lemma runStripOk_iff_stripLocalOk (brL brR:Fin 7) (crL crR:Fin 3) (modes:List ColMode)
   (s:Fin (modes.length+2)->Bool × Bool × Bool) :
   runStripOk brL brR crL crR modes s=true↔stripLocalOk brL brR crL crR modes s:=by
 unfold runStripOk stripLocalOk
 set sp:Fin (modes.length+1)->Bool × Bool × Bool:=fun i=>s ⟨i.val,by omega⟩
 set last:=s ⟨modes.length+1,Nat.lt_succ_self _⟩
 rcases hbrL:br7Tup brL with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hbrR:br7Tup brR with ⟨pR0,pR1,reqR0,reqR1⟩;rcases hcrL:crTup crL with ⟨cL,reqCL⟩;rcases hcrR:crTup crR with ⟨cR,reqCR⟩
 have hcrR_imp:reqCR=true->cR=true:=by
   intro h;have:=crTup_req_imp_c crR (by rw [hcrR];exact h);rw [hcrR] at this;exact this
 have hcrL_imp:reqCL=true->cL=true:=by
   intro h;have:=crTup_req_imp_c crL (by rw [hcrL];exact h);rw [hcrL] at this;exact this
 dsimp only;constructor
 . intro h
   simp only [Bool.and_eq_true,beq_iff_eq] at h;obtain ⟨hlast2,hmatch⟩:=h
   cases hrun:runPrefixAt brL crL modes sp modes.length le_rfl with
   | none=>rw [hrun] at hmatch;cases hmatch
   | some si=>
     rw [hrun] at hmatch;dsimp only at hmatch;rw [runPrefixAt_spec,hbrL,hcrL] at hrun;rcases hsi:stTup si with ⟨p0,p1,p2,n0,n1,n2⟩;rw [hsi] at hrun;dsimp only at hrun;obtain ⟨hp0,hp1,hp2,hn0,hn1,hn2,hc0,hL0,hL1,hprev,hmdprev⟩:=hrun;unfold finOk at hmatch;rw [hsi,hbrR,hcrR] at hmatch;dsimp only at hmatch;simp only [Bool.and_eq_true] at hmatch;obtain ⟨⟨⟨⟨⟨⟨⟨hok0,hok1⟩,hok2⟩,hlast0⟩,hlast1⟩,hR0⟩,hR1⟩,hreqCR⟩:=hmatch;rw [hn0,hp0,hp1,hnd0_iff] at hok0;rw [hn1,hp0,hp1,hp2,hnd1_iff] at hok1;rw [hnd0_fin_iff] at hlast0;rw [hnd1_fin_iff] at hlast1;rw [hreq_iff] at hR0 hR1;rw [hfin_cr_iff _ _ _ _ hcrR_imp] at hreqCR;rw [hp0] at hlast0;rw [hp1] at hlast1;rw [hp2] at hreqCR;rw [← hlast2] at hlast1 hok2;refine ⟨hc0,hlast2,hL0,hL1,hR0,hR1,?_,hreqCR,?_,?_,?_⟩
     ·
       by_cases hm0:modes.length=0
       . rw [hn2,hp1] at hok2;simp only [hm0,↓reduceDIte] at hok2
         rw [hnd2_init_iff] at hok2;have h1:(⟨modes.length+1,Nat.lt_succ_self _⟩:Fin (modes.length+2))=⟨1,by omega⟩:=Fin.ext (by simp [hm0]);have h0:(⟨modes.length,lt_p1 _⟩:Fin (modes.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext (by simp [hm0]);simpa [sp,last,h0,h1] using hok2
       . exact (hprev 0 (by omega)).2.2
     ·
       intro j;have hjlt:=j.isLt
       by_cases hj:j.val< modes.length
       . have:=(hprev j.val hj).1
         simp only [sp] at this;have hne:j.val+1≠modes.length+2:=by omega
         have hne':j.val≠modes.length+1:=by omega
         have hjeq:(⟨j.val,by omega⟩:Fin (modes.length+2))=j:=Fin.ext rfl;simpa [hne,hne',hjeq] using this
       . by_cases hjm:j.val=modes.length
         . have hjeq:j=⟨modes.length,lt_p1 _⟩:=Fin.ext hjm
           rw [hjeq];have hne:modes.length+1≠modes.length+2:=by omega
           have hne':modes.length≠modes.length+1:=by omega
           simpa [sp,last,hne,hne'] using hok0
         . have hjeq:j=⟨modes.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega)
           rw [hjeq];have hne0:modes.length+1≠0:=by omega
           simpa [sp,last,hne0] using hlast0
     ·
       intro j;have hjlt:=j.isLt
       by_cases hj:j.val< modes.length
       . have:=(hprev j.val hj).2.1
         simp only [sp] at this;have hne:j.val+1≠modes.length+2:=by omega
         have hne':j.val≠modes.length+1:=by omega
         have hjeq:(⟨j.val,by omega⟩:Fin (modes.length+2))=j:=Fin.ext rfl;simpa [hne,hne',hjeq] using this
       . by_cases hjm:j.val=modes.length
         . have hjeq:j=⟨modes.length,lt_p1 _⟩:=Fin.ext hjm
           rw [hjeq];have hne:modes.length+1≠modes.length+2:=by omega
           have hne':modes.length≠modes.length+1:=by omega
           simpa [sp,last,hne,hne'] using hok1
         . have hjeq:j=⟨modes.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega)
           rw [hjeq];have hne0:modes.length+1≠0:=by omega
           simpa [sp,last,hne0] using hlast1
     ·
       intro k;have hklt:=k.isLt;unfold modeCellOk;have hmk:=hmdprev k.val hklt
       cases hmd:modes.get k <;> rw [hmd] at hmk
       ·
         by_cases hk1:k.val+1< modes.length
         . have h2:=(hprev (k.val+1) hk1).2.2
           simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,Nat.add_sub_cancel] at h2;exact h2 hmd
         . have hkeq:k.val+1=modes.length:=by omega
           have hmne:modes.length≠0:=by omega
           rw [hn2,hp1,hp2] at hok2;simp only [hmne,↓reduceDIte] at hok2;have hidx:(⟨modes.length-1,by omega⟩:Fin modes.length)=k:=Fin.ext (by dsimp;omega);rw [hidx,hmd,if_pos rfl,hnd2_plain_iff] at hok2;have hidx1:(⟨modes.length,lt_p1 _⟩:Fin (modes.length+2))=⟨k.val+1,by omega⟩:=Fin.ext (by dsimp;omega);have hidx0:(⟨modes.length-1,by omega⟩:Fin (modes.length+2))=⟨k.val,by omega⟩:=Fin.ext (by dsimp;omega);have hidx2:(⟨modes.length+1,Nat.lt_succ_self _⟩:Fin (modes.length+2))=⟨k.val+2,by omega⟩:=Fin.ext (by dsimp;omega);simpa [sp,last,hidx1,hidx0,hidx2] using hok2
       . exact hmk
       . trivial
       . exact hmk
       . exact hmk
       . trivial
       . exact hmk
 . rintro ⟨hc0,hlast2,hL0,hL1,hR0,hR1,hCL,hCR,hrow0,hrow1,hmodes⟩
   let k:=modes.length
   let p0:=(s ⟨k,by omega⟩).1
   let p1:=(s ⟨k,by omega⟩).2.1
   let p2:=(s ⟨k,by omega⟩).2.2
   let prev0k:=if _:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
   let prev1k:=if _:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
   let n0:=!(p0==p1||p0==prev0k)
   let n1:=p1&&!p0&&!prev1k&&!p2
   let n2:=if hk0:k=0 then reqCL&&!p1
             else if modes.get ⟨k-1,by omega⟩=.plain then p2&&!p1&&!(s ⟨k-1,by omega⟩).2.2
             else false
   have hn2_imp:n2=true->p1=false∧p2=true:=by
     dsimp only [n2];split_ifs with hk0 hpl
     . intro h;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
       have hct:=hcrL_imp h.1;have h0eq:(⟨k,by omega⟩:Fin (modes.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hk0;have hp2e:p2=(s ⟨0,Nat.zero_lt_succ _⟩).2.2:=congrArg (fun i=>(s i).2.2) h0eq;exact ⟨h.2,hp2e.trans (hc0.trans hct)⟩
     . intro h;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.2,h.1.1⟩
     . intro h;cases h
   obtain ⟨si,hsi⟩:=exists_stTup p0 p1 p2 n0 n1 n2
     (fun h=>by simp [n0,h])
     (fun h=>by simp only [n1,Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.1.2,h.1.1.1,h.2⟩)
     hn2_imp
   have hrun:runPrefixAt brL crL modes sp modes.length le_rfl=some si:=by
     rw [runPrefixAt_spec,hbrL,hcrL,hsi];dsimp only [p0,p1,p2,prev0k,prev1k,n0,n1,n2,k];refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc0,hL0,hL1,?_,?_⟩
     . intro j hj
       refine ⟨?_,?_,?_⟩
       . have:=hrow0 ⟨j,by omega⟩
         have hne:j+1≠modes.length+2:=by omega
         have hne':j≠modes.length+1:=by omega
         simpa [sp,hne,hne'] using this
       . have:=hrow1 ⟨j,by omega⟩
         have hne:j+1≠modes.length+2:=by omega
         have hne':j≠modes.length+1:=by omega
         simpa [sp,hne,hne'] using this
       . split_ifs with hj0
         . exact hCL
         . intro hpl
           have hm:=hmodes ⟨j-1,by omega⟩;unfold modeCellOk at hm;rw [hpl] at hm;have h1:(⟨j-1+1,by omega⟩:Fin (modes.length+2))=⟨j,by omega⟩:=Fin.ext (by dsimp;omega);have h2:(⟨j-1+2,by omega⟩:Fin (modes.length+2))=⟨j+1,by omega⟩:=Fin.ext (by dsimp;omega);simpa [sp,h1,h2] using hm
     . intro j hj
       have hm:=hmodes ⟨j,hj⟩;unfold modeCellOk at hm
       cases hmd:modes.get ⟨j,hj⟩ <;> rw [hmd] at hm
       . trivial
       . exact hm
       . trivial
       . exact hm
       . exact hm
       . trivial
       . exact hm
   rw [hrun];simp only [Bool.and_eq_true,beq_iff_eq];refine ⟨hlast2,?_⟩;unfold finOk;rw [hsi,hbrR,hcrR];dsimp only;simp only [Bool.and_eq_true]
   have hok0:p0=p1∨p0=prev0k∨p0=last.1:=by
     have:=hrow0 ⟨k,by omega⟩;have hne:k+1≠modes.length+2:=by omega
     have hne':k≠modes.length+1:=by omega
     simpa [p0,p1,prev0k,last,hne,hne'] using this
   have hok1:p1=true->p0=true∨prev1k=true∨last.2.1=true∨p2=true:=by
     have:=hrow1 ⟨k,by omega⟩;have hne:k+1≠modes.length+2:=by omega
     have hne':k≠modes.length+1:=by omega
     simpa [p0,p1,p2,prev1k,last,hne,hne'] using this
   have hlast0:last.1=last.2.1∨last.1=p0∨last.1=pR0:=by
     have:=hrow0 ⟨modes.length+1,Nat.lt_succ_self _⟩;have hne0:modes.length+1≠0:=by omega
     simpa [p0,last,k,hne0] using this
   have hlast1:last.2.1=true->last.1=true∨p1=true∨pR1=true∨cR=true:=by
     have:=hrow1 ⟨modes.length+1,Nat.lt_succ_self _⟩;have hne0:modes.length+1≠0:=by omega
     simpa [p1,last,k,hne0,hlast2] using this
   have hok2:(!n2||cR)=true:=by
     rw [← hlast2];dsimp only [n2];split_ifs with hk0 hpl
     . rw [hnd2_init_iff]
       have h0eq:(⟨k,by omega⟩:Fin (modes.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hk0;have h1eq:(⟨modes.length+1,Nat.lt_succ_self _⟩:Fin (modes.length+2))=⟨1,by omega⟩:=Fin.ext (by simp [k] at hk0;simp [hk0]);simpa [p1,last,h0eq,h1eq] using hCL
     . rw [hnd2_plain_iff]
       have hm:=hmodes ⟨k-1,by omega⟩;unfold modeCellOk at hm;rw [hpl] at hm;have h1eq:(⟨k-1+1,by omega⟩:Fin (modes.length+2))=⟨k,by omega⟩:=Fin.ext (by dsimp;omega);have h2eq:(⟨k-1+2,by omega⟩:Fin (modes.length+2))=⟨modes.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega);simpa [p1,p2,last,h1eq,h2eq] using hm
     . rfl
   exact ⟨⟨⟨⟨⟨⟨⟨(hnd0_iff p0 p1 prev0k last.1).mpr hok0,(hnd1_iff p0 p1 p2 prev1k last.2.1).mpr hok1⟩,hok2⟩,(hnd0_fin_iff last.1 last.2.1 p0 pR0).mpr hlast0⟩,(hnd1_fin_iff last.1 last.2.1 cR p1 pR1).mpr hlast1⟩,(hreq_iff reqR0 last.1 pR0).mpr hR0⟩,(hreq_iff reqR1 last.2.1 pR1).mpr hR1⟩,(hfin_cr_iff reqCR cR last.2.1 p2 hcrR_imp).mpr hCR⟩
def br7Fin (n:ℕ):Fin 7:=if h:n< 7 then ⟨n,h⟩ else 0
lemma br7Fin_val {n:ℕ} (hn:n< 7):(br7Fin n).val=n:=by
 simp [br7Fin,hn]
lemma br7Tup_br7Code (b0 b1 r0 r1:ℕ)
   (hb0:b0≤ 1) (hb1:b1≤ 1) (hr0le:r0≤ 1) (hr1le:r1≤ 1)
   (hr0:r0=1->b0≠b1) (hr1:r1=1->b0=0∧b1=1∧r0=0) :
   br7Tup (br7Fin (br7Code b0 b1 r0 r1))=(b0==1,b1==1,r0==1,r1==1):=by
 interval_cases b0 <;> interval_cases b1 <;> interval_cases r0 <;> interval_cases r1 <;>
   first | rfl | (exfalso;omega)
def TableMatches (tb:UnpFull) (F:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (cExtra:ℕ):Prop:=∀ (brL brR:Fin 7) (crL crR:Fin 3) (a0 a1 ec:ℕ),a0+a1+ec≤ 5-cExtra->ec≤ 3-cExtra->(cExtra=3->crL=0∧crR=0)->((((tb.get brL.val).get brR.val).getA a0 a1).getM crL crR).getC ec=F brL brR crL crR a0 a1 ec
def traceExactFn (FT FB FL FR:Fin 3->Fin 3->ℕ->ℕ) (tc:ℕ):ℤ:=∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,ccS i0*ccS i1*ccS i2*ccS i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc then
       (FT (ccH i0) (ccH i1) eT:ℤ)*(FB (ccH i3) (ccH i2) eB:ℤ)*(FL (ccV i0) (ccV i3) eL:ℤ)*(FR (ccV i1) (ccV i2) eR:ℤ)
     else 0
def cornerExactFn (c:CornerIE)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ) (cExtra:ℕ):ℤ:=∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
     traceExactFn
       (fun cl cr ec=>FT (br7Fin c.brTL) (br7Fin c.brTR) cl cr t0 t1 ec)
       (fun cl cr ec=>FB (br7Fin c.brBL) (br7Fin c.brBR) cl cr b1 b0 ec)
       (fun cl cr ec=>FL (br7Fin c.brLT) (br7Fin c.brLB) cl cr l0 l1 ec)
       (fun cl cr ec=>FR (br7Fin c.brRT) (br7Fin c.brRB) cl cr r1 r0 ec)
       (5-(t0+t1+l0+l1+c.cs00+cExtra))
   else 0
def maskValFn (m:ℕ) (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (cExtra:ℕ):ℤ:=((expandCornerOne m 1).map fun c=>(if c.pos then (1:ℤ) else -1)*cornerExactFn c FT FB FL FR cExtra).sum
def cornersFullSumFn (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (cExtra:ℕ):ℤ:=(validCornerMasks.map fun m=>maskValFn m FT FB FL FR cExtra).sum
lemma ccD_eq_zero_imp (i:Fin 4) (h:ccD i=0):ccH i=0∧ccV i=0:=by
 fin_cases i <;> simp [ccD,ccH,ccV] at h ⊢
lemma maskVal_eq_fn (m:ℕ) (tbT tbB tbL tbR:UnpFull)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (cExtra:ℕ) (hcE:cExtra≤ 3)
   (hT:TableMatches tbT FT cExtra) (hB:TableMatches tbB FB cExtra)
   (hL:TableMatches tbL FL cExtra) (hR:TableMatches tbR FR cExtra) :
   maskVal m tbT tbB tbL tbR cExtra=maskValFn m FT FB FL FR cExtra:=by
 unfold maskVal maskValFn;refine congrArg List.sum (List.map_congr_left fun c hc=>?_)
 congr 1
 have hmem:c.cs00=cSum2 m 0 0∧c.dt0p=5+cSum2 m 0 0-cSum2 m 1 0∧c.dt1p=5+cSum2 m 1 0-cSum2 m 2 0∧c.dl0p=5+cSum2 m 0 0-cSum2 m 0 1∧c.dl1p=5+cSum2 m 0 1-cSum2 m 0 2∧c.brTL< 7∧c.brTR< 7∧c.brBL< 7∧c.brBR< 7∧c.brLT< 7∧c.brLB< 7∧c.brRT< 7∧c.brRB< 7:=by
   unfold expandCornerOne at hc;simp only [List.mem_flatMap,List.mem_map] at hc;rcases hc with ⟨⟨_,_,_⟩,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,rfl⟩;exact ⟨rfl,rfl,rfl,rfl,rfl,br7Code_lt7 ..,br7Code_lt7 ..,br7Code_lt7 ..,br7Code_lt7 ..,br7Code_lt7 ..,br7Code_lt7 ..,br7Code_lt7 ..,br7Code_lt7 ..⟩
 obtain ⟨hcs00,hdt0,hdt1,hdl0,hdl1,hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩:=hmem;have hs00:=cSum2_le_four m 0 0;have hs10:=cSum2_le_four m 1 0;have hs20:=cSum2_le_four m 2 0;have hs01:=cSum2_le_four m 0 1;have hs02:=cSum2_le_four m 0 2;rw [cornerExact_eq_sum8];unfold cornerExactFn;refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;split_ifs with hcond
 . obtain ⟨hle5,htc3,htb0,htb1,hlr0,hlr1,_,_⟩:=hcond
   unfold traceExact traceExactFn;refine sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>?_
   congr 1
   refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;split_ifs with heq
   . have h3:cExtra=3->ccH i0=0∧ccH i1=0∧ccH i3=0∧ccH i2=0∧ccV i0=0∧ccV i3=0∧ccV i1=0∧ccV i2=0:=fun hc3=>by
       have h0:=ccD_eq_zero_imp i0 (by omega);have h1:=ccD_eq_zero_imp i1 (by omega);have h2:=ccD_eq_zero_imp i2 (by omega);have h3':=ccD_eq_zero_imp i3 (by omega);exact ⟨h0.1,h1.1,h3'.1,h2.1,h0.2,h3'.2,h1.2,h2.2⟩
     have heT:=hT (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) t0 t1 eT
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).1,(h3 hc3).2.1⟩)
     have heB:=hB (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) b1 b0 eB
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.1,(h3 hc3).2.2.2.1⟩)
     have heL:=hL (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) l0 l1 eL
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.2.2.1,(h3 hc3).2.2.2.2.2.1⟩)
     have heR:=hR (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) r1 r0 eR
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.2.2.2.2.1,(h3 hc3).2.2.2.2.2.2.2⟩)
     rw [br7Fin_val hTL,br7Fin_val hTR] at heT;rw [br7Fin_val hBL,br7Fin_val hBR] at heB;rw [br7Fin_val hLT,br7Fin_val hLB] at heL;rw [br7Fin_val hRT,br7Fin_val hRB] at heR;rw [heT,heB,heL,heR]
   . rfl
 . rfl
lemma cornersFullSum_eq_fn (tbT tbB tbL tbR:UnpFull)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (cExtra:ℕ) (hcE:cExtra≤ 3)
   (hT:TableMatches tbT FT cExtra) (hB:TableMatches tbB FB cExtra)
   (hL:TableMatches tbL FL cExtra) (hR:TableMatches tbR FR cExtra) :
   cornersFullSum tbT tbB tbL tbR cExtra=cornersFullSumFn FT FB FL FR cExtra:=congrArg List.sum (List.map_congr_left fun m _=>maskVal_eq_fn m tbT tbB tbL tbR FT FB FL FR cExtra hcE hT hB hL hR)
lemma ie_outer_bit (c11 c01 c10:ℕ) (P Q:Prop) [Decidable P] [Decidable Q]
   (h11:c11≤ 1) (h01:c01≤ 1) (h10:c10≤ 1) :
   ((if (Nat.beq c11 1&&Nat.beq c01 0&&Nat.beq c10 0)=true then
       [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map
     fun (sg,r1,r2)=>(if sg then (1:ℤ) else -1)*(if (r1=1->P)∧(r2=1->Q) then 1 else 0)).sum=if (c11=1->c01=1∨c10=1∨P∨Q) then 1 else 0:=by
 interval_cases c11 <;> interval_cases c01 <;> interval_cases c10 <;>
   by_cases hP:P <;> by_cases hQ:Q <;> simp [hP,hQ]
lemma ie_inner_bit (bH bV:Bool) (P Q:Prop) [Decidable P] [Decidable Q] :
   (∑ i:Fin 4,if bH=(crTup (ccH i)).1∧bV=(crTup (ccV i)).1∧((crTup (ccH i)).2=true->P)∧((crTup (ccV i)).2=true->Q)
     then ccS i else 0)=if bH=bV∧(bH=true->P∨Q) then 1 else 0:=by
 rw [Fin.sum_univ_four]
 cases bH <;> cases bV <;> by_cases hP:P <;> by_cases hQ:Q <;>
   simp [ccH,ccV,ccS,crTup,hP,hQ]
lemma ccD_eq_toNat_of_crH {i:Fin 4} {b:Bool} (h:b=(crTup (ccH i)).1) :
   ccD i=b.toNat:=by
 fin_cases i <;> simp [ccH,ccD,crTup] at h ⊢ <;> subst h <;> rfl
lemma list_sum_fintype_sum {α β:Type} [Fintype β] (l:List α) (f:α->β->ℤ) :
   (l.map fun a=>∑ x:β,f a x).sum=∑ x:β,(l.map fun a=>f a x).sum:=by
 induction l with
 | nil=>simp
 | cons a l ih=>simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]
lemma list_mul_map_sum {α:Type} (k:ℤ) (l:List α) (f:α->ℤ) :
   k*(l.map f).sum=(l.map fun x=>k*f x).sum:=by
 rw [list_mul_sum,List.map_map];rfl
lemma list_sum_flatMap4_factor {α β γ δ:Type}
   (l1:List α) (l2:List β) (l3:List γ) (l4:List δ)
   (f1:α->ℤ) (f2:β->ℤ) (f3:γ->ℤ) (f4:δ->ℤ) :
   ((l1.flatMap fun a=>l2.flatMap fun b=>l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=(l1.map f1).sum*(l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum:=by
 rw [list_sum_flatMap]
 have hstep1:∀ a,((l2.flatMap fun b=>l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=f1 a*((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum):=fun a=>by
   rw [list_sum_flatMap]
   have hstep2:∀ b,((l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=f2 b*(f1 a*((l3.map f3).sum*(l4.map f4).sum)):=fun b=>by
     rw [list_sum_flatMap];have h3:(l3.map fun c=>(l4.map fun d=>f1 a*f2 b*f3 c*f4 d).sum).sum=(l3.map fun c=>(f1 a*f2 b*(l4.map f4).sum)*f3 c).sum:=congrArg List.sum (List.map_congr_left fun c _=>by rw [← list_mul_map_sum];ring);rw [h3,← list_mul_map_sum];ring
   rw [congrArg List.sum (List.map_congr_left fun b _=>hstep2 b)];have h2':(l2.map fun b=>f2 b*(f1 a*((l3.map f3).sum*(l4.map f4).sum))).sum=(l2.map fun b=>(f1 a*((l3.map f3).sum*(l4.map f4).sum))*f2 b).sum:=congrArg List.sum (List.map_congr_left fun b _=>mul_comm _ _);rw [h2',← list_mul_map_sum];ring
 rw [congrArg List.sum (List.map_congr_left fun a _=>hstep1 a)];have h1':(l1.map fun a=>f1 a*((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum)).sum=(l1.map fun a=>((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum)*f1 a).sum:=congrArg List.sum (List.map_congr_left fun a _=>mul_comm _ _);rw [h1',← list_mul_map_sum];ring
lemma beqBool4_sign (s1 s2 s3 s4:Bool) :
   (if beqBool (beqBool s1 s2) (beqBool s3 s4)=true then (1:ℤ) else -1)=(if s1 then 1 else -1)*(if s2 then 1 else -1)*(if s3 then 1 else -1)*(if s4 then 1 else -1):=by
 cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> rfl
def stripCoreOk (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool) (modes:List ColMode)
   (s:Fin (modes.length+2)->Bool × Bool × Bool):Prop:=(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqR0=true->(s ⟨modes.length+1,Nat.lt_succ_self _⟩).1=pR0)∧(∀ j:Fin (modes.length+2),
   let prev0:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let next0:=if h:j.val+1=modes.length+2 then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=prev0∨(s j).1=next0)∧(∀ j:Fin (modes.length+2),(s j).2.1=true->
   let prev1:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let next1:=if h:j.val+1=modes.length+2 then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨prev1=true∨next1=true∨(s j).2.2=true)∧(∀ k:Fin modes.length,modeCellOk (modes.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
     (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2)
lemma stripLocalOk_iff_core (brL brR:Fin 7) (crL crR:Fin 3) (modes:List ColMode)
   (s:Fin (modes.length+2)->Bool × Bool × Bool) :
   stripLocalOk brL brR crL crR modes s ↔
     let (pL0,pL1,reqL0,reqL1):=br7Tup brL
     let (pR0,pR1,reqR0,reqR1):=br7Tup brR
     let (cL,reqCL):=crTup crL
     let (cR,reqCR):=crTup crR
     stripCoreOk pL0 pL1 reqL0 pR0 pR1 reqR0 modes s∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(reqR1=true->(s ⟨modes.length+1,Nat.lt_succ_self _⟩).2.1=pR1)∧(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(s ⟨modes.length+1,Nat.lt_succ_self _⟩).2.2=cR∧(reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true)∧(reqCR=true->(s ⟨modes.length+1,Nat.lt_succ_self _⟩).2.1=true∨(s ⟨modes.length,lt_p1 _⟩).2.2=true):=by
 unfold stripLocalOk stripCoreOk;rcases br7Tup brL with ⟨pL0,pL1,reqL0,reqL1⟩;rcases br7Tup brR with ⟨pR0,pR1,reqR0,reqR1⟩;rcases crTup crL with ⟨cL,reqCL⟩;rcases crTup crR with ⟨cR,reqCR⟩;dsimp only;tauto
def shellOk (mask:ℕ) (mT mB mL mR:List ColMode)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool)
   (cExtra:ℕ):Prop:=
 let c00:=cGrid mask 0 0==1;let c01:=cGrid mask 0 1==1
 let c02:=cGrid mask 0 2==1;let c03:=cGrid mask 0 3==1
 let c10:=cGrid mask 1 0==1;let c11:=cGrid mask 1 1==1
 let c12:=cGrid mask 1 2==1;let c13:=cGrid mask 1 3==1
 let c20:=cGrid mask 2 0==1;let c21:=cGrid mask 2 1==1
 let c22:=cGrid mask 2 2==1;let c23:=cGrid mask 2 3==1
 let c30:=cGrid mask 3 0==1;let c31:=cGrid mask 3 1==1
 let c32:=cGrid mask 3 2==1;let c33:=cGrid mask 3 3==1
 let s00:=cSum2 mask 0 0;let s01:=cSum2 mask 0 1;let s02:=cSum2 mask 0 2
 let s10:=cSum2 mask 1 0;let s20:=cSum2 mask 2 0
 let t0:=prefA0 sT;let t1:=prefA1 sT
 let b1:=prefA0 sB;let b0:=prefA1 sB
 let l0:=prefA0 sL;let l1:=prefA1 sL
 let r1:=prefA0 sR;let r0:=prefA1 sR
 let tc:=(sT ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR
 isValidCornerMask mask=true∧t0+t1+l0+l1+s00+cExtra+tc=5∧tc≤ 3-cExtra∧t0+s00=b0+s10∧t1+s10=b1+s20∧l0+s00=r0+s01∧l1+s01=r1+s02∧stripCoreOk c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) mT sT∧stripCoreOk c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) mB sB∧stripCoreOk c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) mL sL∧stripCoreOk c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) mR sR∧(c11=true->c01=true∨c10=true∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,lt_p1 _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,lt_p1 _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,lt_p1 _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,lt_p1 _⟩).2.2=true)
lemma ne_nat_eq_bool (v n1 n2:ℕ) (hv:v≤ 1) (h1:n1≤ 1) (h2:n2≤ 1) :
   ((if (!Nat.beq v n1&&!Nat.beq v n2)=true then 1 else 0)==1)=(!((v==1)==(n1==1))&&!((v==1)==(n2==1))):=by
 interval_cases v <;> interval_cases n1 <;> interval_cases n2 <;> rfl
lemma sum_mul4 {α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (f:α->ℤ) (g:β->ℤ) (h:γ->ℤ) (k:δ->ℤ) :
   (∑ a,f a)*(∑ b,g b)*(∑ c,h c)*(∑ d,k d)=∑ a,∑ b,∑ c,∑ d,f a*g b*h c*k d:=by
 have h1:(∑ a,f a)*(∑ b,g b)=∑ a,∑ b,f a*g b:=by
   rw [sum_mul];refine sum_congr rfl fun a _=>mul_sum ..
 have h2:(∑ a,∑ b,f a*g b)*(∑ c,h c)=∑ a,∑ b,∑ c,f a*g b*h c:=by
   rw [sum_mul];refine sum_congr rfl fun a _=>?_;rw [sum_mul];refine sum_congr rfl fun b _=>mul_sum ..
 rw [h1,h2,sum_mul];refine sum_congr rfl fun a _=>?_;rw [sum_mul];refine sum_congr rfl fun b _=>?_;rw [sum_mul];refine sum_congr rfl fun c _=>mul_sum ..
lemma sum_swap_1x4 {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->α->β->γ->δ->ℤ) :
   (∑ i∈A,∑ a,∑ b,∑ c,∑ d,F i a b c d)=∑ a,∑ b,∑ c,∑ d,∑ i∈A,F i a b c d:=by
 rw [sum_comm];refine sum_congr rfl fun a _=>?_;rw [sum_comm];refine sum_congr rfl fun b _=>?_;rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
lemma sum_swap_4x4 {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->ι->ι->ι->α->β->γ->δ->ℤ) :
   (∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ i3∈A,∑ a,∑ b,∑ c,∑ d,F i0 i1 i2 i3 a b c d)=∑ a,∑ b,∑ c,∑ d,∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d:=by
 trans (∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ a,∑ b,∑ c,∑ d,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_swap_1x4 A (F i0 i1 i2)
 trans (∑ i0∈A,∑ i1∈A,∑ a,∑ b,∑ c,∑ d,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_swap_1x4 A (fun i2 a b c d=>∑ i3∈A,F i0 i1 i2 i3 a b c d)
 trans (∑ i0∈A,∑ a,∑ b,∑ c,∑ d,∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_swap_1x4 A (fun i1 a b c d=>∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 exact sum_swap_1x4 A (fun i0 a b c d=>∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
lemma sum_swap_8x4 {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->ι->ι->ι->ι->ι->ι->ι->α->β->γ->δ->ℤ) :
   (∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,∑ a,∑ b,∑ c,∑ d,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)=∑ a,∑ b,∑ c,∑ d,∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d:=by
 trans (∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ a,∑ b,∑ c,∑ d,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)
 . exact sum_congr rfl fun x0 _=>sum_congr rfl fun x1 _=>sum_congr rfl fun x2 _=>sum_congr rfl fun x3 _=>sum_swap_4x4 A (F x0 x1 x2 x3)
 exact sum_swap_4x4 A (fun x0 x1 x2 x3 a b c d=>∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)
lemma ite_mul4 {P0 P1 P2 P3:Prop} [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3] :
   (if P0 then (1:ℤ) else 0)*(if P1 then 1 else 0)*(if P2 then 1 else 0)*(if P3 then 1 else 0)=if P0∧P1∧P2∧P3 then 1 else 0:=by
 by_cases h0:P0 <;> by_cases h1:P1 <;> by_cases h2:P2 <;> by_cases h3:P3 <;>
   simp [h0,h1,h2,h3]
lemma cornerExactFn_eq_sum_strips (c:CornerIE) (mT mB mL mR:List ColMode) (cExtra:ℕ) :
   cornerExactFn c (stripCount mT) (stripCount mB) (stripCount mL) (stripCount mR) cExtra=∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*(let t0:=prefA0 sT;let t1:=prefA1 sT
      let b1:=prefA0 sB;let b0:=prefA1 sB
      let l0:=prefA0 sL;let l1:=prefA1 sL
      let r1:=prefA0 sR;let r0:=prefA1 sR
      if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
        let tc:=5-(t0+t1+l0+l1+c.cs00+cExtra)
        ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
          then ccS i0*ccS i1*ccS i2*ccS i3 else 0
      else 0):=by
 classical
 unfold cornerExactFn traceExactFn stripCount;have hprod:∀ (clT crT clB crB clL crL clR crR:Fin 3) (t0 t1 b0 b1 l0 l1 r0 r1 eT eB eL eR:ℕ),((∑ sT,if runStripOk (br7Fin c.brTL) (br7Fin c.brTR) clT crT mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT then stripWt mT sT else 0:ℕ):ℤ)*((∑ sB,if runStripOk (br7Fin c.brBL) (br7Fin c.brBR) clB crB mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB then stripWt mB sB else 0:ℕ):ℤ)*((∑ sL,if runStripOk (br7Fin c.brLT) (br7Fin c.brLB) clL crL mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL then stripWt mL sL else 0:ℕ):ℤ)*((∑ sR,if runStripOk (br7Fin c.brRT) (br7Fin c.brRB) clR crR mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR then stripWt mR sR else 0:ℕ):ℤ)=∑ sT,∑ sB,∑ sL,∑ sR,((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*if (runStripOk (br7Fin c.brTL) (br7Fin c.brTR) clT crT mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT)∧(runStripOk (br7Fin c.brBL) (br7Fin c.brBR) clB crB mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB)∧(runStripOk (br7Fin c.brLT) (br7Fin c.brLB) clL crL mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL)∧(runStripOk (br7Fin c.brRT) (br7Fin c.brRB) clR crR mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR)
       then 1 else 0:=by
   intro clT crT clB crB clL crL clR crR t0 t1 b0 b1 l0 l1 r0 r1 eT eB eL eR;simp only [Nat.cast_sum];rw [sum_mul4];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
   by_cases h1:runStripOk (br7Fin c.brTL) (br7Fin c.brTR) clT crT mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT <;>
   by_cases h2:runStripOk (br7Fin c.brBL) (br7Fin c.brBR) clB crB mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB <;>
   by_cases h3:runStripOk (br7Fin c.brLT) (br7Fin c.brLB) clL crL mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL <;>
   by_cases h4:runStripOk (br7Fin c.brRT) (br7Fin c.brRB) clR crR mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR <;>
   simp [h1,h2,h3,h4]
 have htr_pull:∀ t0 t1 b0 b1 l0 l1 r0 r1 tc,(∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,ccS i0*ccS i1*ccS i2*ccS i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc then
           ((∑ sT,if runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT then stripWt mT sT else 0:ℕ):ℤ)*((∑ sB,if runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB then stripWt mB sB else 0:ℕ):ℤ)*((∑ sL,if runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL then stripWt mL sL else 0:ℕ):ℤ)*((∑ sR,if runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR then stripWt mR sR else 0:ℕ):ℤ)
         else 0)=∑ sT,∑ sB,∑ sL,∑ sR,((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*(if prefA0 sT=t0∧prefA1 sT=t1∧prefA0 sB=b1∧prefA1 sB=b0∧prefA0 sL=l0∧prefA1 sL=l1∧prefA0 sR=r1∧prefA1 sR=r0 then
         ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
           then ccS i0*ccS i1*ccS i2*ccS i3 else 0
        else 0):=by
   intro t0 t1 b0 b1 l0 l1 r0 r1 tc;have hi:∀ i0 i1 i2 i3:Fin 4,(ccS i0*ccS i1*ccS i2*ccS i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc then
           ((∑ sT,if runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT then stripWt mT sT else 0:ℕ):ℤ)*((∑ sB,if runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB then stripWt mB sB else 0:ℕ):ℤ)*((∑ sL,if runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL then stripWt mL sL else 0:ℕ):ℤ)*((∑ sR,if runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR then stripWt mR sR else 0:ℕ):ℤ)
         else 0)=∑ sT,∑ sB,∑ sL,∑ sR,((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*if prefA0 sT=t0∧prefA1 sT=t1∧prefA0 sB=b1∧prefA1 sB=b0∧prefA0 sL=l0∧prefA1 sL=l1∧prefA0 sR=r1∧prefA1 sR=r0∧ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
         then ccS i0*ccS i1*ccS i2*ccS i3 else 0:=by
     intro i0 i1 i2 i3;trans (ccS i0*ccS i1*ccS i2*ccS i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),∑ sT,∑ sB,∑ sL,∑ sR,if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc∧(runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT)∧(runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB)∧(runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL)∧(runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR)
           then ((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ) else 0)
     . congr 1
       refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_
       by_cases heq:ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc
       . rw [if_pos heq,hprod]
         refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
         by_cases hc4:(runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT)∧(runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB)∧(runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL)∧(runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR)
         . rw [if_pos hc4,mul_one,if_pos ⟨heq,hc4⟩]
         . rw [if_neg hc4,mul_zero,if_neg (by tauto)]
       . rw [if_neg heq];symm
         exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg (by tauto)
     . rw [sum_swap_4x4 (range (tc+1)),mul_sum]
       refine sum_congr rfl fun sT _=>?_;rw [mul_sum];refine sum_congr rfl fun sB _=>?_;rw [mul_sum];refine sum_congr rfl fun sL _=>?_;rw [mul_sum];refine sum_congr rfl fun sR _=>?_
       by_cases hok:prefA0 sT=t0∧prefA1 sT=t1∧prefA0 sB=b1∧prefA1 sB=b0∧prefA0 sL=l0∧prefA1 sL=l1∧prefA0 sR=r1∧prefA1 sR=r0∧ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
       . rw [if_pos hok]
         have hsum1:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc∧(runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT)∧(runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB)∧(runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL)∧(runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR)
               then ((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ) else 0)=((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ):=by
           rw [sum_eq_single (stripEC mT sT)]
           . rw [sum_eq_single (stripEC mB sB)]
             . rw [sum_eq_single (stripEC mL sL)]
               . rw [sum_eq_single (stripEC mR sR)]
                 . rw [if_pos];tauto
                 . intro eR _ hne;rw [if_neg];intro h;exact hne h.2.2.2.2.2.2.2.symm
                 . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
               . intro eL _ hne;refine sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.2.1.2.2.2.symm
               . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
             . intro eB _ hne;refine sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.1.2.2.2.symm
             . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
           . intro eT _ hne;refine sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.1.2.2.2.symm
           . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
         rw [hsum1];ring
       . rw [if_neg hok,mul_zero]
         have h0:∀ eT eB eL eR,(if ccD i0+ccD i1+ccD i2+ccD i3+eT+eB+eL+eR=tc∧(runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧prefA0 sT=t0∧prefA1 sT=t1∧stripEC mT sT=eT)∧(runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧prefA0 sB=b1∧prefA1 sB=b0∧stripEC mB sB=eB)∧(runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧prefA0 sL=l0∧prefA1 sL=l1∧stripEC mL sL=eL)∧(runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true∧prefA0 sR=r1∧prefA1 sR=r0∧stripEC mR sR=eR)
              then ((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ) else 0)=0:=by
           intro eT eB eL eR;rw [if_neg];intro h;apply hok;rcases h with ⟨heq,⟨rT,aT0,aT1,eT'⟩,⟨rB,aB0,aB1,eB'⟩,⟨rL,aL0,aL1,eL'⟩,⟨rR,aR0,aR1,eR'⟩⟩;subst eT' eB' eL' eR';exact ⟨aT0,aT1,aB0,aB1,aL0,aL1,aR0,aR1,heq,rT,rB,rL,rR⟩
         rw [sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>h0 eT eB eL eR,mul_zero]
   trans (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,∑ sT,∑ sB,∑ sL,∑ sR,((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*if prefA0 sT=t0∧prefA1 sT=t1∧prefA0 sB=b1∧prefA1 sB=b0∧prefA0 sL=l0∧prefA1 sL=l1∧prefA0 sR=r1∧prefA1 sR=r0∧ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
         then ccS i0*ccS i1*ccS i2*ccS i3 else 0)
   . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>hi i0 i1 i2 i3
   rw [sum_swap_4x4 (univ:Finset (Fin 4))];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
   by_cases hpa:prefA0 sT=t0∧prefA1 sT=t1∧prefA0 sB=b1∧prefA1 sB=b0∧prefA0 sL=l0∧prefA1 sL=l1∧prefA0 sR=r1∧prefA1 sR=r0
   . rw [if_pos hpa,mul_sum]
     refine sum_congr rfl fun i0 _=>?_;rw [mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i2 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_;simp [hpa]
   . rw [if_neg hpa,mul_zero]
     refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_;rw [if_neg (by tauto),mul_zero]
 let G8:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->(Fin (mT.length+2)->Bool × Bool × Bool)->(Fin (mB.length+2)->Bool × Bool × Bool)->(Fin (mL.length+2)->Bool × Bool × Bool)->(Fin (mR.length+2)->Bool × Bool × Bool)->ℤ:=fun t0 t1 b0 b1 l0 l1 r0 r1 sT sB sL sR=>if (t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5)∧(prefA0 sT=t0∧prefA1 sT=t1∧prefA0 sB=b1∧prefA1 sB=b0∧prefA0 sL=l0∧prefA1 sL=l1∧prefA0 sR=r1∧prefA1 sR=r0) then
       ((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=5-(t0+t1+l0+l1+c.cs00+cExtra)∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
         then ccS i0*ccS i1*ccS i2*ccS i3 else 0
     else 0
 trans (∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,∑ sT,∑ sB,∑ sL,∑ sR,G8 t0 t1 b0 b1 l0 l1 r0 r1 sT sB sL sR)
 . refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_
   by_cases h1:t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
   . rw [if_pos h1,htr_pull]
     refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_;dsimp only [G8]
     by_cases h2:prefA0 sT=t0∧prefA1 sT=t1∧prefA0 sB=b1∧prefA1 sB=b0∧prefA0 sL=l0∧prefA1 sL=l1∧prefA0 sR=r1∧prefA1 sR=r0
     . rw [if_pos h2,if_pos ⟨h1,h2⟩]
     . rw [if_neg h2,mul_zero,if_neg (by tauto)]
   . rw [if_neg h1];symm
     exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg (by tauto)
 rw [sum_swap_8x4 (range 6) G8];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_;dsimp only [G8]
 by_cases hok:prefA0 sT< 6∧prefA1 sT< 6∧prefA1 sB< 6∧prefA0 sB< 6∧prefA0 sL< 6∧prefA1 sL< 6∧prefA1 sR< 6∧prefA0 sR< 6∧prefA0 sT+prefA1 sT+prefA0 sL+prefA1 sL+c.cs00+cExtra≤ 5∧5-(prefA0 sT+prefA1 sT+prefA0 sL+prefA1 sL+c.cs00+cExtra)≤ 3-cExtra∧prefA0 sT+c.dt0p=prefA1 sB+5∧prefA1 sT+c.dt1p=prefA0 sB+5∧prefA0 sL+c.dl0p=prefA1 sR+5∧prefA1 sL+c.dl1p=prefA0 sR+5∧prefA1 sB+prefA0 sB≤ 5∧prefA1 sR+prefA0 sR≤ 5
 . rw [if_pos hok]
   rw [sum_eq_single (prefA0 sT)]
   . rw [sum_eq_single (prefA1 sT)]
     . rw [sum_eq_single (prefA1 sB)]
       . rw [sum_eq_single (prefA0 sB)]
         . rw [sum_eq_single (prefA0 sL)]
           . rw [sum_eq_single (prefA1 sL)]
             . rw [sum_eq_single (prefA1 sR)]
               . rw [sum_eq_single (prefA0 sR)]
                 . rw [if_pos];tauto
                 . intro _ _ hne;rw [if_neg];intro h;exact hne h.2.2.2.2.2.2.2.1.symm
                 . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
               . intro _ _ hne;exact sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.2.2.2.2.2.2.symm
               . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
             . intro _ _ hne;exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.2.2.2.2.1.symm
             . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
           . intro _ _ hne;exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.2.2.2.1.symm
           . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
         . intro _ _ hne;exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.2.1.symm
         . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
       . intro _ _ hne;exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.2.2.1.symm
       . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
     . intro _ _ hne;exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.1.symm
     . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
   . intro _ _ hne;exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.1.symm
   . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
 . rw [if_neg hok,mul_zero]
   refine sum_eq_zero fun t0 ht0=>sum_eq_zero fun t1 ht1=>sum_eq_zero fun b0 hb0=>sum_eq_zero fun b1 hb1=>sum_eq_zero fun l0 hl0=>sum_eq_zero fun l1 hl1=>sum_eq_zero fun r0 hr0=>sum_eq_zero fun r1 hr1=>?_;rw [if_neg];intro h;apply hok;simp only [mem_range] at ht0 ht1 hb0 hb1 hl0 hl1 hr0 hr1;rcases h with ⟨h1,⟨e1,e2,e3,e4,e5,e6,e7,e8⟩⟩;rw [e1,e2,e3,e4,e5,e6,e7,e8];exact ⟨ht0,ht1,hb0,hb1,hl0,hl1,hr0,hr1,h1⟩
def shellTcVal (mT mB mL mR:List ColMode)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool):ℕ:=(sT ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR
open scoped Classical in
lemma maskValFn_inner_ie (mT mB mL mR:List ColMode)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool)
   (brTL brTR brBL brBR brLT brLB brRT brRB:Fin 7) (tc:ℕ) :
   (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧runStripOk brTL brTR (ccH i0) (ccH i1) mT sT=true∧runStripOk brBL brBR (ccH i3) (ccH i2) mB sB=true∧runStripOk brLT brLB (ccV i0) (ccV i3) mL sL=true∧runStripOk brRT brRB (ccV i1) (ccV i2) mR sR=true
     then ccS i0*ccS i1*ccS i2*ccS i3 else 0)=(let (pTL0,pTL1,rTL0,rTL1):=br7Tup brTL
    let (pTR0,pTR1,rTR0,rTR1):=br7Tup brTR
    let (pBL0,pBL1,rBL0,rBL1):=br7Tup brBL
    let (pBR0,pBR1,rBR0,rBR1):=br7Tup brBR
    let (pLT0,pLT1,rLT0,rLT1):=br7Tup brLT
    let (pLB0,pLB1,rLB0,rLB1):=br7Tup brLB
    let (pRT0,pRT1,rRT0,rRT1):=br7Tup brRT
    let (pRB0,pRB1,rRB0,rRB1):=br7Tup brRB
    if shellTcVal mT mB mL mR sT sB sL sR=tc∧stripCoreOk pTL0 pTL1 rTL0 pTR0 pTR1 rTR0 mT sT∧stripCoreOk pBL0 pBL1 rBL0 pBR0 pBR1 rBR0 mB sB∧stripCoreOk pLT0 pLT1 rLT0 pLB0 pLB1 rLB0 mL sL∧stripCoreOk pRT0 pRT1 rRT0 pRB0 pRB1 rRB0 mR sR∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,lt_p1 _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,lt_p1 _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,lt_p1 _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,lt_p1 _⟩).2.2=true)
    then 1 else 0):=by
 simp_rw [runStripOk_iff_stripLocalOk,stripLocalOk_iff_core]
 rcases br7Tup brTL with ⟨pTL0,pTL1,rTL0,rTL1⟩;rcases br7Tup brTR with ⟨pTR0,pTR1,rTR0,rTR1⟩;rcases br7Tup brBL with ⟨pBL0,pBL1,rBL0,rBL1⟩;rcases br7Tup brBR with ⟨pBR0,pBR1,rBR0,rBR1⟩;rcases br7Tup brLT with ⟨pLT0,pLT1,rLT0,rLT1⟩;rcases br7Tup brLB with ⟨pLB0,pLB1,rLB0,rLB1⟩;rcases br7Tup brRT with ⟨pRT0,pRT1,rRT0,rRT1⟩;rcases br7Tup brRB with ⟨pRB0,pRB1,rRB0,rRB1⟩;dsimp only
 by_cases hbase:shellTcVal mT mB mL mR sT sB sL sR=tc∧stripCoreOk pTL0 pTL1 rTL0 pTR0 pTR1 rTR0 mT sT∧stripCoreOk pBL0 pBL1 rBL0 pBR0 pBR1 rBR0 mB sB∧stripCoreOk pLT0 pLT1 rLT0 pLB0 pLB1 rLB0 mL sL∧stripCoreOk pRT0 pRT1 rRT0 pRB0 pRB1 rRB0 mR sR∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)
 . obtain ⟨htc,hmT,hmB,hmL,hmR,hrTL,hrTR,hrBL,hrBR,hrLT,hrLB,hrRT,hrRB⟩:=hbase
   have hfac:∀ i0 i1 i2 i3:Fin 4,(if ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧(stripCoreOk pTL0 pTL1 rTL0 pTR0 pTR1 rTR0 mT sT∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccH i0)).1∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccH i1)).1∧((crTup (ccH i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((crTup (ccH i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,lt_p1 _⟩).2.2=true))∧(stripCoreOk pBL0 pBL1 rBL0 pBR0 pBR1 rBR0 mB sB∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccH i3)).1∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccH i2)).1∧((crTup (ccH i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((crTup (ccH i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,lt_p1 _⟩).2.2=true))∧(stripCoreOk pLT0 pLT1 rLT0 pLB0 pLB1 rLB0 mL sL∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccV i0)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccV i3)).1∧((crTup (ccV i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((crTup (ccV i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,lt_p1 _⟩).2.2=true))∧(stripCoreOk pRT0 pRT1 rRT0 pRB0 pRB1 rRB0 mR sR∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccV i1)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccV i2)).1∧((crTup (ccV i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((crTup (ccV i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,lt_p1 _⟩).2.2=true))
       then ccS i0*ccS i1*ccS i2*ccS i3 else 0)=(if (sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccH i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccV i0)).1∧((crTup (ccH i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((crTup (ccV i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)
        then ccS i0 else 0)*(if (sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccH i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccV i1)).1∧((crTup (ccH i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,lt_p1 _⟩).2.2=true)∧((crTup (ccV i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)
        then ccS i1 else 0)*(if (sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccH i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccV i2)).1∧((crTup (ccH i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,lt_p1 _⟩).2.2=true)∧((crTup (ccV i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,lt_p1 _⟩).2.2=true)
        then ccS i2 else 0)*(if (sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccH i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccV i3)).1∧((crTup (ccH i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((crTup (ccV i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,lt_p1 _⟩).2.2=true)
        then ccS i3 else 0):=by
     intro i0 i1 i2 i3
     by_cases h0:(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccH i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccV i0)).1∧((crTup (ccH i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((crTup (ccV i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true) <;>
     by_cases h1:(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccH i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccV i1)).1∧((crTup (ccH i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,lt_p1 _⟩).2.2=true)∧((crTup (ccV i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true) <;>
     by_cases h2:(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccH i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccV i2)).1∧((crTup (ccH i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,lt_p1 _⟩).2.2=true)∧((crTup (ccV i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,lt_p1 _⟩).2.2=true) <;>
     by_cases h3:(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccH i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccV i3)).1∧((crTup (ccH i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((crTup (ccV i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,lt_p1 _⟩).2.2=true)
     . have hd0:=ccD_eq_toNat_of_crH h0.1;have hd1:=ccD_eq_toNat_of_crH h1.1
       have hd2:=ccD_eq_toNat_of_crH h2.1;have hd3:=ccD_eq_toNat_of_crH h3.1;rw [if_pos h0,if_pos h1,if_pos h2,if_pos h3,if_pos];refine ⟨?_,?_,?_,?_,?_⟩
       . rw [hd0,hd1,hd2,hd3];exact htc
       . exact ⟨hmT,hrTL,hrTR,h0.1,h1.1,h0.2.2.1,h1.2.2.1⟩
       . exact ⟨hmB,hrBL,hrBR,h3.1,h2.1,h3.2.2.1,h2.2.2.1⟩
       . exact ⟨hmL,hrLT,hrLB,h0.2.1,h3.2.1,h0.2.2.2,h3.2.2.2⟩
       . exact ⟨hmR,hrRT,hrRB,h1.2.1,h2.2.1,h1.2.2.2,h2.2.2.2⟩
     all_goals
       simp only [h0,h1,h2,h3,↓reduceIte,mul_zero,zero_mul];rw [if_neg];rintro ⟨_,⟨_,_,_,aT0,aT1,bT0,bT1⟩,⟨_,_,_,aB0,aB1,bB0,bB1⟩,⟨_,_,_,aL0,aL1,bL0,bL1⟩,⟨_,_,_,aR0,aR1,bR0,bR1⟩⟩
       first | exact h0 ⟨aT0,aL0,bT0,bL0⟩ | exact h1 ⟨aT1,aR0,bT1,bR0⟩ | exact h2 ⟨aB1,aR1,bB1,bR1⟩ | exact h3 ⟨aB0,aL1,bB0,bL1⟩
   trans (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,(if (sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccH i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccV i0)).1∧((crTup (ccH i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((crTup (ccV i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)
        then ccS i0 else 0)*(if (sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccH i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccV i1)).1∧((crTup (ccH i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,lt_p1 _⟩).2.2=true)∧((crTup (ccV i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)
        then ccS i1 else 0)*(if (sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccH i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccV i2)).1∧((crTup (ccH i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,lt_p1 _⟩).2.2=true)∧((crTup (ccV i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,lt_p1 _⟩).2.2=true)
        then ccS i2 else 0)*(if (sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(crTup (ccH i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(crTup (ccV i3)).1∧((crTup (ccH i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((crTup (ccV i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,lt_p1 _⟩).2.2=true)
        then ccS i3 else 0))
   . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>hfac i0 i1 i2 i3
   rw [← sum_mul4,ie_inner_bit,ie_inner_bit,ie_inner_bit,ie_inner_bit,ite_mul4];refine if_congr ?_ rfl rfl;exact ⟨fun ⟨a,b,c,d⟩=>⟨htc,hmT,hmB,hmL,hmR,hrTL,hrTR,hrBL,hrBR,hrLT,hrLB,hrRT,hrRB,a.1,fun h=>by simpa only [or_assoc] using a.2 h,b.1,fun h=>by simpa only [or_assoc] using b.2 h,c.1,fun h=>by simpa only [or_assoc] using c.2 h,d.1,fun h=>by simpa only [or_assoc] using d.2 h⟩,fun ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a1,a2,b1,b2,c1,c2,d1,d2⟩=>⟨⟨a1,fun h=>by simpa only [or_assoc] using a2 h⟩,⟨b1,fun h=>by simpa only [or_assoc] using b2 h⟩,⟨c1,fun h=>by simpa only [or_assoc] using c2 h⟩,⟨d1,fun h=>by simpa only [or_assoc] using d2 h⟩⟩⟩
 . rw [if_neg (by
     rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,_⟩;exact hbase ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩)]
   refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_;rw [if_neg];rintro ⟨hsum,⟨mT',rTL',rTR',cT0,cT1,_⟩,⟨mB',rBL',rBR',cB0,cB1,_⟩,⟨mL',rLT',rLB',_⟩,⟨mR',rRT',rRB',_⟩⟩;apply hbase;have hd0:=ccD_eq_toNat_of_crH cT0;have hd1:=ccD_eq_toNat_of_crH cT1;have hd2:=ccD_eq_toNat_of_crH cB1;have hd3:=ccD_eq_toNat_of_crH cB0;have htc:shellTcVal mT mB mL mR sT sB sL sR=tc:=by unfold shellTcVal;rw [← hd0,← hd1,← hd2,← hd3];exact hsum
   exact ⟨htc,mT',mB',mL',mR',rTL',rTR',rBL',rBR',rLT',rLB',rRT',rRB'⟩
open scoped Classical in
lemma maskValFn_eq_sum_shellOk (mask:ℕ) (hvalid:isValidCornerMask mask=true)
   (mT mB mL mR:List ColMode) (cExtra:ℕ) :
   maskValFn mask (stripCount mT) (stripCount mB) (stripCount mL) (stripCount mR) cExtra=∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,if shellOk mask mT mB mL mR sT sB sL sR cExtra then
         ((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)
       else 0:=by
 have hcorners:(cGrid mask 0 0=cGrid mask 0 1∨cGrid mask 0 0=cGrid mask 1 0)∧(cGrid mask 0 3=cGrid mask 0 2∨cGrid mask 0 3=cGrid mask 1 3)∧(cGrid mask 3 0=cGrid mask 3 1∨cGrid mask 3 0=cGrid mask 2 0)∧(cGrid mask 3 3=cGrid mask 3 2∨cGrid mask 3 3=cGrid mask 2 3):=by
   unfold isValidCornerMask at hvalid;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at hvalid;exact ⟨hvalid.1.1.1.1.1.1.1.1,hvalid.1.1.1.1.1.1.1.2,hvalid.1.1.1.1.1.1.2,hvalid.1.1.1.1.1.2⟩
 unfold maskValFn;trans ((expandCornerOne mask 1).map fun c=>∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,(if c.pos then (1:ℤ) else -1)*(((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*(let t0:=prefA0 sT;let t1:=prefA1 sT
        let b1:=prefA0 sB;let b0:=prefA1 sB
        let l0:=prefA0 sL;let l1:=prefA1 sL
        let r1:=prefA0 sR;let r0:=prefA1 sR
        if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
          let tc:=5-(t0+t1+l0+l1+c.cs00+cExtra)
          ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
            then ccS i0*ccS i1*ccS i2*ccS i3 else 0
        else 0))).sum
 . refine congrArg List.sum (List.map_congr_left fun c _=>?_)
   rw [cornerExactFn_eq_sum_strips,mul_sum];refine sum_congr rfl fun sT _=>?_;rw [mul_sum];refine sum_congr rfl fun sB _=>?_;rw [mul_sum];refine sum_congr rfl fun sL _=>?_;rw [mul_sum]
 rw [list_sum_fintype_sum];refine sum_congr rfl fun sT _=>?_;rw [list_sum_fintype_sum];refine sum_congr rfl fun sB _=>?_;rw [list_sum_fintype_sum];refine sum_congr rfl fun sL _=>?_;rw [list_sum_fintype_sum];refine sum_congr rfl fun sR _=>?_;have hs00:=cSum2_le_four mask 0 0;have hs10:=cSum2_le_four mask 1 0;have hs20:=cSum2_le_four mask 2 0;have hs01:=cSum2_le_four mask 0 1;have hs02:=cSum2_le_four mask 0 2
 have hwt_out:∀ (F:CornerIE->ℤ),((expandCornerOne mask 1).map fun c=>(if c.pos then (1:ℤ) else -1)*(((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*F c)).sum=((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)*((expandCornerOne mask 1).map fun c=>(if c.pos then (1:ℤ) else -1)*F c).sum:=fun F=>by
   rw [list_mul_sum,List.map_map];refine congrArg List.sum (List.map_congr_left fun c _=>?_);dsimp only [Function.comp_def];ring
 rw [hwt_out]
 suffices hie:((expandCornerOne mask 1).map fun c=>(if c.pos then (1:ℤ) else -1)*(let t0:=prefA0 sT;let t1:=prefA1 sT
      let b1:=prefA0 sB;let b0:=prefA1 sB
      let l0:=prefA0 sL;let l1:=prefA1 sL
      let r1:=prefA0 sR;let r0:=prefA1 sR
      if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
        let tc:=5-(t0+t1+l0+l1+c.cs00+cExtra)
        ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=tc∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
          then ccS i0*ccS i1*ccS i2*ccS i3 else 0
      else 0)).sum=if shellOk mask mT mB mL mR sT sB sL sR cExtra then 1 else 0 by
   rw [hie];split_ifs <;> ring
 set t0:=prefA0 sT;set t1:=prefA1 sT
 set b1:=prefA0 sB;set b0:=prefA1 sB
 set l0:=prefA0 sL;set l1:=prefA1 sL
 set r1:=prefA0 sR;set r0:=prefA1 sR
 let tcVal:=shellTcVal mT mB mL mR sT sB sL sR
 have harith:(t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+cSum2 mask 0 0+cExtra≤ 5∧5-(t0+t1+l0+l1+cSum2 mask 0 0+cExtra)≤ 3-cExtra∧t0+(Nat.sub (Nat.add 5 (cSum2 mask 0 0)) (cSum2 mask 1 0))=b0+5∧t1+(Nat.sub (Nat.add 5 (cSum2 mask 1 0)) (cSum2 mask 2 0))=b1+5∧l0+(Nat.sub (Nat.add 5 (cSum2 mask 0 0)) (cSum2 mask 0 1))=r0+5∧l1+(Nat.sub (Nat.add 5 (cSum2 mask 0 1)) (cSum2 mask 0 2))=r1+5∧b0+b1≤ 5∧r0+r1≤ 5)↔(t0+t1+l0+l1+cSum2 mask 0 0+cExtra≤ 5∧5-(t0+t1+l0+l1+cSum2 mask 0 0+cExtra)≤ 3-cExtra∧t0+cSum2 mask 0 0=b0+cSum2 mask 1 0∧t1+cSum2 mask 1 0=b1+cSum2 mask 2 0∧l0+cSum2 mask 0 0=r0+cSum2 mask 0 1∧l1+cSum2 mask 0 1=r1+cSum2 mask 0 2):=by
   simp only [nat_add_eq,nat_sub_eq];omega
 unfold expandCornerOne;dsimp only;simp only [List.map_flatMap,List.map_map,Function.comp_def];have hc_le:∀ r c,cGrid mask r c≤ 1:=fun r c=>cGrid_le_one mask r c;have hmem_o:∀ (c11 c01 c10:ℕ) (x:Bool × ℕ × ℕ),(c00_ok:c01=c10∨True)->x∈(if (Nat.beq c11 1&&Nat.beq c01 0&&Nat.beq c10 0)=true then
       [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)])->x.2.1≤ 1∧x.2.2≤ 1∧(x.2.1=1->c11=1∧c01=0∧c10=0)∧(x.2.2=1->c11=1∧c01=0∧c10=0):=by
   intro c11 c01 c10 ⟨sg,r1,r2⟩ _ hx;split_ifs at hx with h
   . simp only [Bool.and_eq_true,Nat.beq_eq] at h
     simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hx;rcases hx with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp [h.1.1,h.1.2,h.2]
   . simp only [List.mem_singleton,Prod.mk.injEq] at hx
     rcases hx with ⟨_,rfl,rfl⟩;simp
 have hbr_red:∀ (c00 c01 c10 c11 r1:ℕ),c00≤ 1->c01≤ 1->c10≤ 1->c11≤ 1->r1≤ 1->(c00=c01∨c00=c10)->(r1=1->c11=1∧c01=0∧c10=0)->br7Tup (br7Fin (br7Code c01 c11 (if (!Nat.beq c01 c00&&!Nat.beq c01 c11)=true then 1 else 0) r1))=(c01==1,c11==1,!((c01==1)==(c00==1))&&!((c01==1)==(c11==1)),r1==1):=by
   intro c00 c01 c10 c11 r1 h00 h01 h10 h11 hr1 hc00 hr1_imp;rw [br7Tup_br7Code c01 c11 _ r1 h01 h11 (by split_ifs <;> omega) hr1
     (fun h=>by split_ifs at h with hn;exact fun heq=>by simp [heq] at hn)
     (fun h=>by
       obtain ⟨h1,h2,h3⟩:=hr1_imp h;refine ⟨h2,h1,?_⟩;have hc00':c00=0:=by omega
       simp [h1,h2,hc00'])]
   rw [ne_nat_eq_bool c01 c00 c11 h01 h00 h11]
 have hinner_i:=maskValFn_inner_ie mT mB mL mR sT sB sL sR
 set c00:=cGrid mask 0 0==1;set c01:=cGrid mask 0 1==1
 set c02:=cGrid mask 0 2==1;set c03:=cGrid mask 0 3==1
 set c10:=cGrid mask 1 0==1;set c11:=cGrid mask 1 1==1
 set c12:=cGrid mask 1 2==1;set c13:=cGrid mask 1 3==1
 set c20:=cGrid mask 2 0==1;set c21:=cGrid mask 2 1==1
 set c22:=cGrid mask 2 2==1;set c23:=cGrid mask 2 3==1
 set c30:=cGrid mask 3 0==1;set c31:=cGrid mask 3 1==1
 set c32:=cGrid mask 3 2==1;set c33:=cGrid mask 3 3==1
 set Pbase:Prop:=t0+t1+l0+l1+cSum2 mask 0 0+cExtra+shellTcVal mT mB mL mR sT sB sL sR=5∧shellTcVal mT mB mL mR sT sB sL sR≤ 3-cExtra∧t0+cSum2 mask 0 0=b0+cSum2 mask 1 0∧t1+cSum2 mask 1 0=b1+cSum2 mask 2 0∧l0+cSum2 mask 0 0=r0+cSum2 mask 0 1∧l1+cSum2 mask 0 1=r1+cSum2 mask 0 2∧stripCoreOk c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) mT sT∧stripCoreOk c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) mB sB∧stripCoreOk c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) mL sL∧stripCoreOk c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) mR sR∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,lt_p1 _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,lt_p1 _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,lt_p1 _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,lt_p1 _⟩).2.2=true)
 set oTL:=if (Nat.beq (cGrid mask 1 1) 1&&Nat.beq (cGrid mask 0 1) 0&&Nat.beq (cGrid mask 1 0) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oTR:=if (Nat.beq (cGrid mask 1 2) 1&&Nat.beq (cGrid mask 0 2) 0&&Nat.beq (cGrid mask 1 3) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oBL:=if (Nat.beq (cGrid mask 2 1) 1&&Nat.beq (cGrid mask 3 1) 0&&Nat.beq (cGrid mask 2 0) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oBR:=if (Nat.beq (cGrid mask 2 2) 1&&Nat.beq (cGrid mask 3 2) 0&&Nat.beq (cGrid mask 2 3) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 let Fterm:(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->ℤ:=fun x1 x2 x3 x4=>
     let (s1,tL1,lT1):=x1;let (s2,tR1,rT1):=x2
        let (s3,bL1,lB1):=x3;let (s4,bR1,rB1):=x4
        let c:CornerIE:=⟨beqBool (beqBool s1 s2) (beqBool s3 s4),1,cSum2 mask 0 0,Nat.sub (Nat.add 5 (cSum2 mask 0 0)) (cSum2 mask 1 0),Nat.sub (Nat.add 5 (cSum2 mask 1 0)) (cSum2 mask 2 0),Nat.sub (Nat.add 5 (cSum2 mask 0 0)) (cSum2 mask 0 1),Nat.sub (Nat.add 5 (cSum2 mask 0 1)) (cSum2 mask 0 2),br7Code (cGrid mask 0 1) (cGrid mask 1 1) (if (!Nat.beq (cGrid mask 0 1) (cGrid mask 0 0)&&!Nat.beq (cGrid mask 0 1) (cGrid mask 1 1))=true then 1 else 0) tL1,br7Code (cGrid mask 0 2) (cGrid mask 1 2) (if (!Nat.beq (cGrid mask 0 2) (cGrid mask 0 3)&&!Nat.beq (cGrid mask 0 2) (cGrid mask 1 2))=true then 1 else 0) tR1,br7Code (cGrid mask 3 1) (cGrid mask 2 1) (if (!Nat.beq (cGrid mask 3 1) (cGrid mask 3 0)&&!Nat.beq (cGrid mask 3 1) (cGrid mask 2 1))=true then 1 else 0) bL1,br7Code (cGrid mask 3 2) (cGrid mask 2 2) (if (!Nat.beq (cGrid mask 3 2) (cGrid mask 3 3)&&!Nat.beq (cGrid mask 3 2) (cGrid mask 2 2))=true then 1 else 0) bR1,br7Code (cGrid mask 1 0) (cGrid mask 1 1) (if (!Nat.beq (cGrid mask 1 0) (cGrid mask 0 0)&&!Nat.beq (cGrid mask 1 0) (cGrid mask 1 1))=true then 1 else 0) lT1,br7Code (cGrid mask 2 0) (cGrid mask 2 1) (if (!Nat.beq (cGrid mask 2 0) (cGrid mask 3 0)&&!Nat.beq (cGrid mask 2 0) (cGrid mask 2 1))=true then 1 else 0) lB1,br7Code (cGrid mask 1 3) (cGrid mask 1 2) (if (!Nat.beq (cGrid mask 1 3) (cGrid mask 0 3)&&!Nat.beq (cGrid mask 1 3) (cGrid mask 1 2))=true then 1 else 0) rT1,br7Code (cGrid mask 2 3) (cGrid mask 2 2) (if (!Nat.beq (cGrid mask 2 3) (cGrid mask 3 3)&&!Nat.beq (cGrid mask 2 3) (cGrid mask 2 2))=true then 1 else 0) rB1⟩
        (if c.pos then (1:ℤ) else -1)*if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+cExtra≤ 5∧5-(t0+t1+l0+l1+c.cs00+cExtra)≤ 3-cExtra∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
          ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if ccD i0+ccD i1+ccD i2+ccD i3+stripEC mT sT+stripEC mB sB+stripEC mL sL+stripEC mR sR=5-(t0+t1+l0+l1+c.cs00+cExtra)∧runStripOk (br7Fin c.brTL) (br7Fin c.brTR) (ccH i0) (ccH i1) mT sT=true∧runStripOk (br7Fin c.brBL) (br7Fin c.brBR) (ccH i3) (ccH i2) mB sB=true∧runStripOk (br7Fin c.brLT) (br7Fin c.brLB) (ccV i0) (ccV i3) mL sL=true∧runStripOk (br7Fin c.brRT) (br7Fin c.brRB) (ccV i1) (ccV i2) mR sR=true
            then ccS i0*ccS i1*ccS i2*ccS i3 else 0
        else 0
 rw [show _=(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>Fterm x1 x2 x3 x4).sum from rfl]
 by_cases hPb:Pbase
 . have hterm_eq:∀ x1∈oTL,∀ x2∈oTR,∀ x3∈oBL,∀ x4∈oBR,Fterm x1 x2 x3 x4=((if x1.1 then (1:ℤ) else -1)*if (x1.2.1=1->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x1.2.2=1->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x2.1 then (1:ℤ) else -1)*if (x2.2.1=1->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x2.2.2=1->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x3.1 then (1:ℤ) else -1)*if (x3.2.1=1->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x3.2.2=1->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)*((if x4.1 then (1:ℤ) else -1)*if (x4.2.1=1->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x4.2.2=1->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0):=by
     rintro ⟨s1,tL1,lT1⟩ hx1 ⟨s2,tR1,rT1⟩ hx2 ⟨s3,bL1,lB1⟩ hx3 ⟨s4,bR1,rB1⟩ hx4;have h1:=hmem_o (cGrid mask 1 1) (cGrid mask 0 1) (cGrid mask 1 0) _ (Or.inr trivial) hx1;have h2:=hmem_o (cGrid mask 1 2) (cGrid mask 0 2) (cGrid mask 1 3) _ (Or.inr trivial) hx2;have h3:=hmem_o (cGrid mask 2 1) (cGrid mask 3 1) (cGrid mask 2 0) _ (Or.inr trivial) hx3;have h4:=hmem_o (cGrid mask 2 2) (cGrid mask 3 2) (cGrid mask 2 3) _ (Or.inr trivial) hx4;dsimp only [Fterm];rw [if_pos (harith.mpr ⟨by omega,by omega,hPb.2.2.1,hPb.2.2.2.1,hPb.2.2.2.2.1,hPb.2.2.2.2.2.1⟩)];rw [hinner_i];rw [hbr_red _ _ _ _ tL1 (hc_le 0 0) (hc_le 0 1) (hc_le 1 0) (hc_le 1 1) h1.1 hcorners.1 h1.2.2.1];rw [hbr_red _ _ _ _ tR1 (hc_le 0 3) (hc_le 0 2) (hc_le 1 3) (hc_le 1 2) h2.1 hcorners.2.1 h2.2.2.1];rw [hbr_red _ _ _ _ bL1 (hc_le 3 0) (hc_le 3 1) (hc_le 2 0) (hc_le 2 1) h3.1 hcorners.2.2.1 h3.2.2.1];rw [hbr_red _ _ _ _ bR1 (hc_le 3 3) (hc_le 3 2) (hc_le 2 3) (hc_le 2 2) h4.1 hcorners.2.2.2 h4.2.2.1];rw [hbr_red _ _ _ _ lT1 (hc_le 0 0) (hc_le 1 0) (hc_le 0 1) (hc_le 1 1) h1.2.1 hcorners.1.symm
       (fun h=>let ⟨a,b,c⟩:=h1.2.2.2 h;⟨a,c,b⟩)]
     rw [hbr_red _ _ _ _ lB1 (hc_le 3 0) (hc_le 2 0) (hc_le 3 1) (hc_le 2 1) h3.2.1 hcorners.2.2.1.symm
       (fun h=>let ⟨a,b,c⟩:=h3.2.2.2 h;⟨a,c,b⟩)]
     rw [hbr_red _ _ _ _ rT1 (hc_le 0 3) (hc_le 1 3) (hc_le 0 2) (hc_le 1 2) h2.2.1 hcorners.2.1.symm
       (fun h=>let ⟨a,b,c⟩:=h2.2.2.2 h;⟨a,c,b⟩)]
     rw [hbr_red _ _ _ _ rB1 (hc_le 3 3) (hc_le 2 3) (hc_le 3 2) (hc_le 2 2) h4.2.1 hcorners.2.2.2.symm
       (fun h=>let ⟨a,b,c⟩:=h4.2.2.2 h;⟨a,c,b⟩)]
     dsimp only;rw [beqBool4_sign s1 s2 s3 s4]
     have h11:(tL1==1)=true->(cGrid mask 1 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h1.2.2.1 h).1]
     have h12:(tR1==1)=true->(cGrid mask 1 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h2.2.2.1 h).1]
     have h21:(bL1==1)=true->(cGrid mask 2 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h3.2.2.1 h).1]
     have h22:(bR1==1)=true->(cGrid mask 2 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h4.2.2.1 h).1]
     have h11':(lT1==1)=true->(cGrid mask 1 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h1.2.2.2 h).1]
     have h21':(lB1==1)=true->(cGrid mask 2 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h3.2.2.2 h).1]
     have h12':(rT1==1)=true->(cGrid mask 1 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h2.2.2.2 h).1]
     have h22':(rB1==1)=true->(cGrid mask 2 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h4.2.2.2 h).1]
     have hrhs_rearr:∀ (a1 a2 a3 a4 b1 b2 b3 b4:ℤ),(a1*b1)*(a2*b2)*(a3*b3)*(a4*b4)=(a1*a2*a3*a4)*(b1*b2*b3*b4):=by
       intros;ring
     rw [hrhs_rearr,ite_mul4]
     congr 1
     refine if_congr ?_ rfl rfl;constructor
     . rintro ⟨_,_,_,_,_,rTL,rTR,rBL,rBR,rLT,rLB,rRT,rRB,_⟩
       exact ⟨⟨fun e=>by have:=rTL (beq_iff_eq.mpr e);rwa [h11 (beq_iff_eq.mpr e)] at this,fun e=>by have:=rLT (beq_iff_eq.mpr e);rwa [h11' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rTR (beq_iff_eq.mpr e);rwa [h12 (beq_iff_eq.mpr e)] at this,fun e=>by have:=rRT (beq_iff_eq.mpr e);rwa [h12' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rBL (beq_iff_eq.mpr e);rwa [h21 (beq_iff_eq.mpr e)] at this,fun e=>by have:=rLB (beq_iff_eq.mpr e);rwa [h21' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rBR (beq_iff_eq.mpr e);rwa [h22 (beq_iff_eq.mpr e)] at this,fun e=>by have:=rRB (beq_iff_eq.mpr e);rwa [h22' (beq_iff_eq.mpr e)] at this⟩⟩
     . rintro ⟨hq1,hq2,hq3,hq4⟩
       exact ⟨by omega,hPb.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.2.1,fun h=>by rw [h11 h];exact hq1.1 (beq_iff_eq.mp h),fun h=>by rw [h12 h];exact hq2.1 (beq_iff_eq.mp h),fun h=>by rw [h21 h];exact hq3.1 (beq_iff_eq.mp h),fun h=>by rw [h22 h];exact hq4.1 (beq_iff_eq.mp h),fun h=>by rw [h11' h];exact hq1.2 (beq_iff_eq.mp h),fun h=>by rw [h21' h];exact hq3.2 (beq_iff_eq.mp h),fun h=>by rw [h12' h];exact hq2.2 (beq_iff_eq.mp h),fun h=>by rw [h22' h];exact hq4.2 (beq_iff_eq.mp h),hPb.2.2.2.2.2.2.2.2.2.2⟩
   have hflat:(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>Fterm x1 x2 x3 x4)=(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>((if x1.1 then (1:ℤ) else -1)*if (x1.2.1=1->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x1.2.2=1->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x2.1 then (1:ℤ) else -1)*if (x2.2.1=1->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x2.2.2=1->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x3.1 then (1:ℤ) else -1)*if (x3.2.1=1->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x3.2.2=1->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)*((if x4.1 then (1:ℤ) else -1)*if (x4.2.1=1->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x4.2.2=1->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)):=by
     refine List.flatMap_congr fun x1 hx1=>List.flatMap_congr fun x2 hx2=>List.flatMap_congr fun x3 hx3=>List.map_congr_left fun x4 hx4=>hterm_eq x1 hx1 x2 hx2 x3 hx3 x4 hx4
   rw [hflat,list_sum_flatMap4_factor];rw [ie_outer_bit _ _ _ _ _ (hc_le 1 1) (hc_le 0 1) (hc_le 1 0)];rw [ie_outer_bit _ _ _ _ _ (hc_le 1 2) (hc_le 0 2) (hc_le 1 3)];rw [ie_outer_bit _ _ _ _ _ (hc_le 2 1) (hc_le 3 1) (hc_le 2 0)];rw [ie_outer_bit _ _ _ _ _ (hc_le 2 2) (hc_le 3 2) (hc_le 2 3)]
   have he1:(cGrid mask 1 1=1->cGrid mask 0 1=1∨cGrid mask 1 0=1∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true)↔(c11=true->c01=true∨c10=true∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true):=by
     simp [c11,c01,c10,beq_iff_eq]
   have he2:(cGrid mask 1 2=1->cGrid mask 0 2=1∨cGrid mask 1 3=1∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true)↔(c12=true->c02=true∨c13=true∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true):=by
     simp [c12,c02,c13,beq_iff_eq]
   have he3:(cGrid mask 2 1=1->cGrid mask 3 1=1∨cGrid mask 2 0=1∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true)↔(c21=true->c31=true∨c20=true∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true):=by
     simp [c21,c31,c20,beq_iff_eq]
   have he4:(cGrid mask 2 2=1->cGrid mask 3 2=1∨cGrid mask 2 3=1∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true)↔(c22=true->c32=true∨c23=true∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true):=by
     simp [c22,c32,c23,beq_iff_eq]
   simp only [he1,he2,he3,he4];unfold shellOk;simp only [hvalid,true_and];rw [ite_mul4];refine if_congr ?_ rfl rfl;exact ⟨fun ⟨h1,h2,h3,h4⟩=>⟨hPb.1,hPb.2.1,hPb.2.2.1,hPb.2.2.2.1,hPb.2.2.2.2.1,hPb.2.2.2.2.2.1,hPb.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.2.1,h1,h2,h3,h4,hPb.2.2.2.2.2.2.2.2.2.2⟩,fun ⟨_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩=>⟨h1,h2,h3,h4⟩⟩
 ·
   have hnshell:¬ shellOk mask mT mB mL mR sT sB sL sR cExtra:=by
     intro h;apply hPb;unfold shellOk at h;rcases h with ⟨_,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,_,_,_,_,rest⟩;exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,rest⟩
   rw [if_neg hnshell]
   have hzero:∀ x1∈oTL,∀ x2∈oTR,∀ x3∈oBL,∀ x4∈oBR,Fterm x1 x2 x3 x4=0:=by
     rintro ⟨s1,tL1,lT1⟩ hx1 ⟨s2,tR1,rT1⟩ hx2 ⟨s3,bL1,lB1⟩ hx3 ⟨s4,bR1,rB1⟩ hx4;have h1:=hmem_o (cGrid mask 1 1) (cGrid mask 0 1) (cGrid mask 1 0) _ (Or.inr trivial) hx1;have h2:=hmem_o (cGrid mask 1 2) (cGrid mask 0 2) (cGrid mask 1 3) _ (Or.inr trivial) hx2;have h3:=hmem_o (cGrid mask 2 1) (cGrid mask 3 1) (cGrid mask 2 0) _ (Or.inr trivial) hx3;have h4:=hmem_o (cGrid mask 2 2) (cGrid mask 3 2) (cGrid mask 2 3) _ (Or.inr trivial) hx4;dsimp only [Fterm]
     by_cases ha:t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+cSum2 mask 0 0+cExtra≤ 5∧5-(t0+t1+l0+l1+cSum2 mask 0 0+cExtra)≤ 3-cExtra∧t0+Nat.sub (Nat.add 5 (cSum2 mask 0 0)) (cSum2 mask 1 0)=b0+5∧t1+Nat.sub (Nat.add 5 (cSum2 mask 1 0)) (cSum2 mask 2 0)=b1+5∧l0+Nat.sub (Nat.add 5 (cSum2 mask 0 0)) (cSum2 mask 0 1)=r0+5∧l1+Nat.sub (Nat.add 5 (cSum2 mask 0 1)) (cSum2 mask 0 2)=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
     . rw [if_pos ha,hinner_i]
       rw [hbr_red _ _ _ _ tL1 (hc_le 0 0) (hc_le 0 1) (hc_le 1 0) (hc_le 1 1) h1.1 hcorners.1 h1.2.2.1];rw [hbr_red _ _ _ _ tR1 (hc_le 0 3) (hc_le 0 2) (hc_le 1 3) (hc_le 1 2) h2.1 hcorners.2.1 h2.2.2.1];rw [hbr_red _ _ _ _ bL1 (hc_le 3 0) (hc_le 3 1) (hc_le 2 0) (hc_le 2 1) h3.1 hcorners.2.2.1 h3.2.2.1];rw [hbr_red _ _ _ _ bR1 (hc_le 3 3) (hc_le 3 2) (hc_le 2 3) (hc_le 2 2) h4.1 hcorners.2.2.2 h4.2.2.1];rw [hbr_red _ _ _ _ lT1 (hc_le 0 0) (hc_le 1 0) (hc_le 0 1) (hc_le 1 1) h1.2.1 hcorners.1.symm
         (fun h=>let ⟨a,b,c⟩:=h1.2.2.2 h;⟨a,c,b⟩)]
       rw [hbr_red _ _ _ _ lB1 (hc_le 3 0) (hc_le 2 0) (hc_le 3 1) (hc_le 2 1) h3.2.1 hcorners.2.2.1.symm
         (fun h=>let ⟨a,b,c⟩:=h3.2.2.2 h;⟨a,c,b⟩)]
       rw [hbr_red _ _ _ _ rT1 (hc_le 0 3) (hc_le 1 3) (hc_le 0 2) (hc_le 1 2) h2.2.1 hcorners.2.1.symm
         (fun h=>let ⟨a,b,c⟩:=h2.2.2.2 h;⟨a,c,b⟩)]
       rw [hbr_red _ _ _ _ rB1 (hc_le 3 3) (hc_le 2 3) (hc_le 3 2) (hc_le 2 2) h4.2.1 hcorners.2.2.2.symm
         (fun h=>let ⟨a,b,c⟩:=h4.2.2.2 h;⟨a,c,b⟩)]
       dsimp only;have hzero2:(if shellTcVal mT mB mL mR sT sB sL sR=5-(t0+t1+l0+l1+cSum2 mask 0 0+cExtra)∧stripCoreOk (cGrid mask 0 1==1) (cGrid mask 1 1==1)
             (!(cGrid mask 0 1==1)==(cGrid mask 0 0==1)&&!(cGrid mask 0 1==1)==(cGrid mask 1 1==1))
             (cGrid mask 0 2==1) (cGrid mask 1 2==1)
             (!(cGrid mask 0 2==1)==(cGrid mask 0 3==1)&&!(cGrid mask 0 2==1)==(cGrid mask 1 2==1)) mT sT∧stripCoreOk (cGrid mask 3 1==1) (cGrid mask 2 1==1)
             (!(cGrid mask 3 1==1)==(cGrid mask 3 0==1)&&!(cGrid mask 3 1==1)==(cGrid mask 2 1==1))
             (cGrid mask 3 2==1) (cGrid mask 2 2==1)
             (!(cGrid mask 3 2==1)==(cGrid mask 3 3==1)&&!(cGrid mask 3 2==1)==(cGrid mask 2 2==1)) mB sB∧stripCoreOk (cGrid mask 1 0==1) (cGrid mask 1 1==1)
             (!(cGrid mask 1 0==1)==(cGrid mask 0 0==1)&&!(cGrid mask 1 0==1)==(cGrid mask 1 1==1))
             (cGrid mask 2 0==1) (cGrid mask 2 1==1)
             (!(cGrid mask 2 0==1)==(cGrid mask 3 0==1)&&!(cGrid mask 2 0==1)==(cGrid mask 2 1==1)) mL sL∧stripCoreOk (cGrid mask 1 3==1) (cGrid mask 1 2==1)
             (!(cGrid mask 1 3==1)==(cGrid mask 0 3==1)&&!(cGrid mask 1 3==1)==(cGrid mask 1 2==1))
             (cGrid mask 2 3==1) (cGrid mask 2 2==1)
             (!(cGrid mask 2 3==1)==(cGrid mask 3 3==1)&&!(cGrid mask 2 3==1)==(cGrid mask 2 2==1)) mR sR∧((tL1==1)=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=(cGrid mask 1 1==1))∧((tR1==1)=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=(cGrid mask 1 2==1))∧((bL1==1)=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=(cGrid mask 2 1==1))∧((bR1==1)=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=(cGrid mask 2 2==1))∧((lT1==1)=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=(cGrid mask 1 1==1))∧((lB1==1)=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=(cGrid mask 2 1==1))∧((rT1==1)=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=(cGrid mask 1 2==1))∧((rB1==1)=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=(cGrid mask 2 2==1))∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,lt_p1 _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,lt_p1 _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,lt_p1 _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,lt_p1 _⟩).2.2=true)
           then (1:ℤ) else 0)=0:=by
         rw [if_neg];rintro ⟨htc',mT',mB',mL',mR',_,_,_,_,_,_,_,_,rest⟩;apply hPb;have ha':=harith.mp ha;exact ⟨by omega,by omega,ha'.2.2.1,ha'.2.2.2.1,ha'.2.2.2.2.1,ha'.2.2.2.2.2,mT',mB',mL',mR',rest⟩
       rw [hzero2,mul_zero]
     . rw [if_neg ha,mul_zero]
   have hsum0:∀ (L:List ℤ),(∀ x∈L,x=0)->L.sum=0:=by
     intro L hL;induction L with | nil=>rfl | cons a l ih=>simp [hL a (by simp),ih fun x hx=>hL x (by simp [hx])]
   apply hsum0;intro z hz;simp only [List.mem_flatMap,List.mem_map] at hz;rcases hz with ⟨x1,hx1,x2,hx2,x3,hx3,x4,hx4,rfl⟩;exact hzero x1 hx1 x2 hx2 x3 hx3 x4 hx4
open scoped Classical in
lemma cornersFullSumFn_eq_sum_shellOk
   (hcm:(List.range 65536).filter isValidCornerMask=validCornerMasks)
   (mT mB mL mR:List ColMode) (cExtra:ℕ) :
   cornersFullSumFn (stripCount mT) (stripCount mB) (stripCount mL) (stripCount mR) cExtra=∑ mask∈range 65536,∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,if shellOk mask mT mB mL mR sT sB sL sR cExtra then
         ((stripWt mT sT*stripWt mB sB*stripWt mL sL*stripWt mR sR:ℕ):ℤ)
       else 0:=by
 unfold cornersFullSumFn;rw [← hcm]
 have hfilter:∀ (l:List ℕ) (f:ℕ->ℤ),((l.filter isValidCornerMask).map f).sum=(l.map fun m=>if isValidCornerMask m=true then f m else 0).sum:=by
   intro l f;induction l with
   | nil=>simp
   | cons a l ih=>
       simp only [List.filter_cons,List.map_cons,List.sum_cons]
       cases isValidCornerMask a <;> simp [ih]
 rw [hfilter]
 have hrange:∀ (n:ℕ) (f:ℕ->ℤ),((List.range n).map f).sum=∑ m∈range n,f m:=by
   intro n f;induction n with
   | zero=>simp
   | succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp
 rw [hrange];refine sum_congr rfl fun mask _=>?_
 by_cases hv:isValidCornerMask mask=true
 . rw [if_pos hv,maskValFn_eq_sum_shellOk mask hv mT mB mL mR cExtra]
 . rw [if_neg hv];symm
   refine sum_eq_zero fun sT _=>sum_eq_zero fun sB _=>sum_eq_zero fun sL _=>sum_eq_zero fun sR _=>?_;rw [if_neg];intro h;exact hv h.1
def castStrip {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   Fin a->Bool × Bool × Bool:=fun i=>s (Fin.cast h i)
lemma prefA0_castStrip {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   prefA0 (castStrip h s)=prefA0 s:=by
 unfold prefA0 castStrip;exact Fintype.sum_equiv (finCongr h) _ _ (fun _=>rfl)
lemma prefA1_castStrip {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   prefA1 (castStrip h s)=prefA1 s:=by
 unfold prefA1 castStrip;exact Fintype.sum_equiv (finCongr h) _ _ (fun _=>rfl)
def cornerIdx (m:ℕ) (i:Fin 4):Fin (m+4):=match i.val with
 | 0=>⟨0,by omega⟩
 | 1=>⟨1,by omega⟩
 | 2=>⟨m+2,lt_a2 m⟩
 | _=>⟨m+3,Nat.lt_succ_self _⟩
def maskOfGrid {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):ℕ:=mkMask4 fun r c=>if hr:r< 4 then if hc:c< 4 then (g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩)).toNat else 0 else 0
lemma maskOfGrid_lt {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):maskOfGrid g< 65536:=by
 unfold maskOfGrid mkMask4;dsimp only;have hb:∀ (r c:ℕ),(if hr:r< 4 then if hc:c< 4 then
     (g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩)).toNat else 0 else 0)≤ 1:=by
   intro r c;split_ifs
   . cases g _ _ <;> decide
   . omega
   . omega
 have:=hb 0 0;have:=hb 0 1;have:=hb 0 2;have:=hb 0 3;have:=hb 1 0;have:=hb 1 1;have:=hb 1 2;have:=hb 1 3;have:=hb 2 0;have:=hb 2 1;have:=hb 2 2;have:=hb 2 3;have:=hb 3 0;have:=hb 3 1;have:=hb 3 2;have:=hb 3 3;omega
lemma cGrid_maskOfGrid {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   cGrid (maskOfGrid g) r c=(g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩)).toNat:=by
 unfold maskOfGrid;rw [cGrid_mkMask4 _ hr hc]
 . simp [hr,hc]
 . intro r' hr' c' hc';simp only [hr',hc',↓reduceDIte];cases g _ _ <;> decide
lemma cGrid_maskOfGrid_beq {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   (cGrid (maskOfGrid g) r c==1)=g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩):=by
 rw [cGrid_maskOfGrid g hr hc]
 cases g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩) <;> rfl
lemma mkMask4_cGrid_eq {mask:ℕ} (hm:mask< 65536) :
   mkMask4 (fun r c=>cGrid mask r c)=mask:=by
 unfold mkMask4 cGrid cBit;simp only [nat_add_eq,nat_mul_eq,nat_div_eq,nat_mod_eq];omega
def stripT {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun j=>(g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+2,by omega⟩,g ⟨1,lt_s1 _⟩ ⟨j.val+2,by omega⟩,g ⟨2,lt_s2 _⟩ ⟨j.val+2,by omega⟩)
def stripB {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun j=>(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val+2,by omega⟩,g ⟨m+2,lt_a2 m⟩ ⟨j.val+2,by omega⟩,g ⟨m+1,lt_a1 m⟩ ⟨j.val+2,by omega⟩)
def stripL {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun i=>(g ⟨i.val+2,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩,g ⟨i.val+2,by omega⟩ ⟨1,lt_s1 _⟩,g ⟨i.val+2,by omega⟩ ⟨2,lt_s2 _⟩)
def stripR {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun i=>(g ⟨i.val+2,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩,g ⟨i.val+2,by omega⟩ ⟨m+2,lt_a2 m⟩,g ⟨i.val+2,by omega⟩ ⟨m+1,lt_a1 m⟩)
def intCoreSet {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Finset (ℕ × ℕ):=(range (m-2) ×ˢ range (m-2)).filter fun p=>if h:p.1+3< m+4∧p.2+3< m+4 then g ⟨p.1+3,h.1⟩ ⟨p.2+3,h.2⟩=true else False
lemma mem_intCoreSet {m:ℕ} {g:Fin (m+4)->Fin (m+4)->Bool} {p:ℕ × ℕ} :
   p∈intCoreSet g↔p.1< m-2∧p.2< m-2∧∃ (h1:p.1+3< m+4) (h2:p.2+3< m+4),g ⟨p.1+3,h1⟩ ⟨p.2+3,h2⟩=true:=by
 unfold intCoreSet;simp only [mem_filter,mem_product,mem_range];constructor
 . rintro ⟨⟨h1,h2⟩,hg⟩
   have hlt:p.1+3< m+4∧p.2+3< m+4:=by omega
   rw [dif_pos hlt] at hg;exact ⟨h1,h2,hlt.1,hlt.2,hg⟩
 . rintro ⟨h1,h2,hlt1,hlt2,hg⟩
   exact ⟨⟨h1,h2⟩,by rw [dif_pos ⟨hlt1,hlt2⟩];exact hg⟩
def coreBorderSum {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool):ℕ:=(g ⟨2,lt_s2 _⟩ ⟨2,lt_s2 _⟩).toNat+(g ⟨2,lt_s2 _⟩ ⟨m+1,lt_a1 m⟩).toNat+(g ⟨m+1,lt_a1 m⟩ ⟨m+1,lt_a1 m⟩).toNat+(g ⟨m+1,lt_a1 m⟩ ⟨2,lt_s2 _⟩).toNat+(∑ k:Fin (m-2),(g ⟨2,lt_s2 _⟩ ⟨k.val+3,by omega⟩).toNat)+(∑ k:Fin (m-2),(g ⟨m+1,lt_a1 m⟩ ⟨k.val+3,by omega⟩).toNat)+(∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨2,lt_s2 _⟩).toNat)+(∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨m+1,lt_a1 m⟩).toNat)
def gridOfShell (m:ℕ) (hm:2≤ m) (mask:ℕ)
   (sT sB sL sR:Fin m->Bool × Bool × Bool) (S:Finset (ℕ × ℕ)) :
   Fin (m+4)->Fin (m+4)->Bool:=fun r c=>if hr0:r.val=0 then
   if hc0:c.val=0 then cGrid mask 0 0==1
   else if hc1:c.val=1 then cGrid mask 0 1==1
   else if hc2:c.val=m+2 then cGrid mask 0 2==1
   else if hc3:c.val=m+3 then cGrid mask 0 3==1
   else (sT ⟨c.val-2,by omega⟩).1
 else if hr1:r.val=1 then
   if hc0:c.val=0 then cGrid mask 1 0==1
   else if hc1:c.val=1 then cGrid mask 1 1==1
   else if hc2:c.val=m+2 then cGrid mask 1 2==1
   else if hc3:c.val=m+3 then cGrid mask 1 3==1
   else (sT ⟨c.val-2,by omega⟩).2.1
 else if hr2:r.val=m+2 then
   if hc0:c.val=0 then cGrid mask 2 0==1
   else if hc1:c.val=1 then cGrid mask 2 1==1
   else if hc2:c.val=m+2 then cGrid mask 2 2==1
   else if hc3:c.val=m+3 then cGrid mask 2 3==1
   else (sB ⟨c.val-2,by omega⟩).2.1
 else if hr3:r.val=m+3 then
   if hc0:c.val=0 then cGrid mask 3 0==1
   else if hc1:c.val=1 then cGrid mask 3 1==1
   else if hc2:c.val=m+2 then cGrid mask 3 2==1
   else if hc3:c.val=m+3 then cGrid mask 3 3==1
   else (sB ⟨c.val-2,by omega⟩).1
 else
   if hc0:c.val=0 then (sL ⟨r.val-2,by omega⟩).1
   else if hc1:c.val=1 then (sL ⟨r.val-2,by omega⟩).2.1
   else if hc2:c.val=m+2 then (sR ⟨r.val-2,by omega⟩).2.1
   else if hc3:c.val=m+3 then (sR ⟨r.val-2,by omega⟩).1
   else if hrt:r.val=2 then (sT ⟨c.val-2,by omega⟩).2.2
   else if hrb:r.val=m+1 then (sB ⟨c.val-2,by omega⟩).2.2
   else if hcl:c.val=2 then (sL ⟨r.val-2,by omega⟩).2.2
   else if hcr:c.val=m+1 then (sR ⟨r.val-2,by omega⟩).2.2
   else decide ((r.val-3,c.val-3)∈S)
lemma gridOfShell_of_grid {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   gridOfShell m hm (maskOfGrid g) (stripT g) (stripB g) (stripL g) (stripR g) (intCoreSet g)=g:=by
 funext r c;unfold gridOfShell stripT stripB stripL stripR;have hrlt:=r.isLt;have hclt:=c.isLt
 by_cases hr0:r.val=0
 . rw [dif_pos hr0]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr0])) (Fin.ext (by simp [cornerIdx,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr0])) (Fin.ext (by simp [cornerIdx,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr0])) (Fin.ext (by simp [cornerIdx,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr0])) (Fin.ext (by simp [cornerIdx,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr0];by_cases hr1:r.val=1
 . rw [dif_pos hr1]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr1])) (Fin.ext (by simp [cornerIdx,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr1])) (Fin.ext (by simp [cornerIdx,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr1])) (Fin.ext (by simp [cornerIdx,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr1])) (Fin.ext (by simp [cornerIdx,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext hr1.symm) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr1];by_cases hr2:r.val=m+2
 . rw [dif_pos hr2]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr2])) (Fin.ext (by simp [cornerIdx,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr2])) (Fin.ext (by simp [cornerIdx,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr2])) (Fin.ext (by simp [cornerIdx,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr2])) (Fin.ext (by simp [cornerIdx,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr2];by_cases hr3:r.val=m+3
 . rw [dif_pos hr3]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr3])) (Fin.ext (by simp [cornerIdx,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr3])) (Fin.ext (by simp [cornerIdx,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr3])) (Fin.ext (by simp [cornerIdx,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,cGrid_maskOfGrid_beq g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [cornerIdx,hr3])) (Fin.ext (by simp [cornerIdx,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr3]
 by_cases hc0:c.val=0;· rw [dif_pos hc0];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext hc1.symm)
 rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hc3];by_cases hrt:r.val=2;· rw [dif_pos hrt];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hrt];by_cases hrb:r.val=m+1;· rw [dif_pos hrb];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hrb];by_cases hcl:c.val=2;· rw [dif_pos hcl];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hcl];by_cases hcr:c.val=m+1;· rw [dif_pos hcr];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hcr]
 by_cases hg:g r c=true
 . rw [hg,decide_eq_true_iff,mem_intCoreSet]
   refine ⟨by omega,by omega,by omega,by omega,?_⟩
   convert hg using 2 <;> (ext;dsimp;omega)
 . have hgf:g r c=false:=by cases h:g r c <;> simp_all
   rw [hgf,decide_eq_false_iff_not,mem_intCoreSet];rintro ⟨_,_,_,_,hgt⟩
   have:g r c=true:=by convert hgt using 2 <;> (ext;dsimp;omega)
   rw [hgf] at this;cases this
lemma gridOfShell_roundtrip {m:ℕ} (hm:2≤ m) {mask:ℕ} (hmask:mask< 65536)
   (sT sB sL sR:Fin m->Bool × Bool × Bool) (S:Finset (ℕ × ℕ))
   (hS:∀ p∈S,p.1< m-2∧p.2< m-2)
   (hTL:(sT ⟨0,by omega⟩).2.2=(sL ⟨0,by omega⟩).2.2)
   (hTR:(sT ⟨m-1,by omega⟩).2.2=(sR ⟨0,by omega⟩).2.2)
   (hBR:(sB ⟨m-1,by omega⟩).2.2=(sR ⟨m-1,by omega⟩).2.2)
   (hBL:(sB ⟨0,by omega⟩).2.2=(sL ⟨m-1,by omega⟩).2.2) :
   let g:=gridOfShell m hm mask sT sB sL sR S
   maskOfGrid g=mask∧stripT g=sT∧stripB g=sB∧stripL g=sL∧stripR g=sR∧intCoreSet g=S:=by
 intro g
 have hcgrid:∀ r< 4,∀ c< 4,cGrid (maskOfGrid g) r c=cGrid mask r c:=by
   intro r hr c hc;rw [cGrid_maskOfGrid g hr hc];have hle:=cGrid_le_one mask r c
   have hval:g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩)=(cGrid mask r c==1):=by
     have hcol:∀ (a:ℕ) (c':Fin 4)
         (f:(cornerIdx m c').val≠0->(cornerIdx m c').val≠1->(cornerIdx m c').val≠m+2->(cornerIdx m c').val≠m+3->Bool),(if hc0:(cornerIdx m c').val=0 then cGrid mask a 0==1
          else if hc1:(cornerIdx m c').val=1 then cGrid mask a 1==1
          else if hc2:(cornerIdx m c').val=m+2 then cGrid mask a 2==1
          else if hc3:(cornerIdx m c').val=m+3 then cGrid mask a 3==1
          else f hc0 hc1 hc2 hc3)=(cGrid mask a c'.val==1):=by
       intro a c' f;rcases c' with ⟨cv,hcv⟩
       interval_cases cv
       . rw [dif_pos (by rfl)]
       . rw [dif_neg (by simp only [cornerIdx];omega),dif_pos (by rfl)]
       . rw [dif_neg (by simp only [cornerIdx];omega),dif_neg (by simp only [cornerIdx];omega),dif_pos (by rfl)]
       . rw [dif_neg (by simp only [cornerIdx];omega),dif_neg (by simp only [cornerIdx];omega),dif_neg (by simp only [cornerIdx];omega),dif_pos (by rfl)]
     dsimp only [g,gridOfShell]
     interval_cases r
     . rw [dif_pos (by rfl)];exact hcol 0 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [cornerIdx];omega),dif_pos (by rfl)];exact hcol 1 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [cornerIdx];omega),dif_neg (by simp only [cornerIdx];omega),dif_pos (by rfl)]
       exact hcol 2 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [cornerIdx];omega),dif_neg (by simp only [cornerIdx];omega),dif_neg (by simp only [cornerIdx];omega),dif_pos (by rfl)]
       exact hcol 3 ⟨c,hc⟩ (fun _ _ _ _=>_)
   rw [hval];interval_cases (cGrid mask r c) <;> rfl
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 . rw [← mkMask4_cGrid_eq (maskOfGrid_lt g),← mkMask4_cGrid_eq hmask]
   unfold mkMask4;simp only [hcgrid 0 (by omega) 0 (by omega),hcgrid 0 (by omega) 1 (by omega),hcgrid 0 (by omega) 2 (by omega),hcgrid 0 (by omega) 3 (by omega),hcgrid 1 (by omega) 0 (by omega),hcgrid 1 (by omega) 1 (by omega),hcgrid 1 (by omega) 2 (by omega),hcgrid 1 (by omega) 3 (by omega),hcgrid 2 (by omega) 0 (by omega),hcgrid 2 (by omega) 1 (by omega),hcgrid 2 (by omega) 2 (by omega),hcgrid 2 (by omega) 3 (by omega),hcgrid 3 (by omega) 0 (by omega),hcgrid 3 (by omega) 1 (by omega),hcgrid 3 (by omega) 2 (by omega),hcgrid 3 (by omega) 3 (by omega)]
 . funext j;have hj:=j.isLt
   ext
   . dsimp only [stripT,g,gridOfShell]
     rw [dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [stripT,g,gridOfShell]
     rw [dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [stripT,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
 . funext j;have hj:=j.isLt
   ext
   . dsimp only [stripB,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [stripB,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [stripB,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
 . funext i;have hi:=i.isLt
   ext
   . dsimp only [stripL,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [stripL,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [stripL,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     by_cases hi0:i.val+2=2
     . rw [dif_pos hi0]
       have hi0':i=⟨0,by omega⟩:=Fin.ext (by dsimp;omega);exact (congrArg (fun k=>(sT k).2.2) (Fin.ext rfl)).trans
         (hTL.trans (congrArg (fun k=>(sL k).2.2) hi0'.symm))
     rw [dif_neg hi0];by_cases him:i.val+2=m+1
     . rw [dif_pos him]
       have him':i=⟨m-1,by omega⟩:=Fin.ext (by dsimp;omega);exact (congrArg (fun k=>(sB k).2.2) (Fin.ext rfl)).trans
         (hBL.trans (congrArg (fun k=>(sL k).2.2) him'.symm))
     rw [dif_neg him,dif_pos rfl];congr 1
 . funext i;have hi:=i.isLt
   ext
   . dsimp only [stripR,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [stripR,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [stripR,g,gridOfShell]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     by_cases hi0:i.val+2=2
     . rw [dif_pos hi0]
       have hi0':i=⟨0,by omega⟩:=Fin.ext (by dsimp;omega);exact (congrArg (fun k=>(sT k).2.2) (Fin.ext (by dsimp;omega))).trans
         (hTR.trans (congrArg (fun k=>(sR k).2.2) hi0'.symm))
     rw [dif_neg hi0];by_cases him:i.val+2=m+1
     . rw [dif_pos him]
       have him':i=⟨m-1,by omega⟩:=Fin.ext (by dsimp;omega);exact (congrArg (fun k=>(sB k).2.2) (Fin.ext (by dsimp;omega))).trans
         (hBR.trans (congrArg (fun k=>(sR k).2.2) him'.symm))
     rw [dif_neg him,dif_neg (by omega),dif_pos rfl];congr 1
 . ext ⟨r,c⟩
   rw [mem_intCoreSet];constructor
   . rintro ⟨hr,hc,h1,h2,hg⟩
     dsimp only [g,gridOfShell] at hg;rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)] at hg;simp only [decide_eq_true_iff,Nat.add_sub_cancel] at hg;exact hg
   . intro hmem
     have ⟨hr,hc⟩:=hS (r,c) hmem;refine ⟨hr,hc,by omega,by omega,?_⟩;dsimp only [g,gridOfShell];rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)];simp [hmem]
lemma sum_fin_add4 {m:ℕ} (f:Fin (m+4)->ℕ) :
   (∑ i:Fin (m+4),f i)=f ⟨0,by omega⟩+f ⟨1,by omega⟩+f ⟨m+2,lt_a2 m⟩+f ⟨m+3,Nat.lt_succ_self _⟩+∑ j:Fin m,f ⟨j.val+2,by omega⟩:=by
 have h1:(univ:Finset (Fin (m+4)))=insert ⟨0,by omega⟩ (insert ⟨1,by omega⟩ (insert ⟨m+2,lt_a2 m⟩ (insert ⟨m+3,Nat.lt_succ_self _⟩
       ((univ:Finset (Fin m)).image (fun j=>⟨j.val+2,by omega⟩))))):=by
   ext i;simp only [mem_univ,mem_insert,mem_image,true_and,true_iff];have hi:=i.isLt
   by_cases h0:i.val=0
   . left;exact Fin.ext h0
   . by_cases h1:i.val=1
     . right;left;exact Fin.ext h1
     . by_cases h2:i.val=m+2
       . right;right;left;exact Fin.ext h2
       . by_cases h3:i.val=m+3
         . right;right;right;left;exact Fin.ext h3
         . right;right;right;right;exact ⟨⟨i.val-2,by omega⟩,Fin.ext (by dsimp;omega)⟩
 rw [h1,sum_insert,sum_insert,sum_insert,sum_insert,sum_image]
 . ring
 . intro a _ b _ h;exact Fin.ext (by have:=congrArg Fin.val h;dsimp at this;omega)
 . simp [Fin.ext_iff];try omega
 . simp [Fin.ext_iff];try omega
 . simp [Fin.ext_iff];try omega
 . simp [Fin.ext_iff];try omega
lemma sum_fin_ge2 {m:ℕ} (hm:2≤ m) (f:Fin m->ℕ) :
   (∑ j:Fin m,f j)=f ⟨0,by omega⟩+f ⟨m-1,by omega⟩+∑ k:Fin (m-2),f ⟨k.val+1,by omega⟩:=by
 have h1:(univ:Finset (Fin m))=insert ⟨0,by omega⟩ (insert ⟨m-1,by omega⟩
       ((univ:Finset (Fin (m-2))).image (fun k=>⟨k.val+1,by omega⟩))):=by
   ext j;simp only [mem_univ,mem_insert,mem_image,true_and,true_iff];have hj:=j.isLt
   by_cases h0:j.val=0
   . left;exact Fin.ext h0
   . by_cases hm1:j.val=m-1
     . right;left;exact Fin.ext hm1
     . right;right;exact ⟨⟨j.val-1,by omega⟩,Fin.ext (by dsimp;omega)⟩
 rw [h1,sum_insert,sum_insert,sum_image]
 . ring
 . intro a _ b _ h;exact Fin.ext (by have:=congrArg Fin.val h;dsimp at this;omega)
 . simp [Fin.ext_iff];try omega
 . simp [Fin.ext_iff];try omega
lemma coreSum_eq_sum_mid {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   coreSum g=∑ i:Fin m,∑ j:Fin m,(g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat:=by
 unfold coreSum coreTrueSet
 have h1:(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧g p.1 p.2=true)).card=∑ p:Fin (m+4) × Fin (m+4),if 2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2 then (g p.1 p.2).toNat else 0:=by
   rw [card_filter];refine sum_congr rfl fun p _=>?_
   by_cases h:2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2
   . cases g p.1 p.2 <;> simp [h]
   . rw [if_neg h,if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)]
 rw [h1,Fintype.sum_prod_type];rw [sum_fin_add4];have h0f:∀ j:Fin (m+4),(if 2≤ (0:ℕ)∧0< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨0,Nat.zero_lt_succ _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h1f:∀ j:Fin (m+4),(if 2≤ (1:ℕ)∧1< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨1,lt_s1 _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h2f:∀ j:Fin (m+4),(if 2≤ m+2∧m+2< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨m+2,lt_a2 m⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h3f:∀ j:Fin (m+4),(if 2≤ m+3∧m+3< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨m+3,Nat.lt_succ_self _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);simp only [h0f,h1f,h2f,h3f,sum_const_zero,zero_add];refine sum_congr rfl fun i _=>?_;rw [sum_fin_add4];have hi:=i.isLt;rw [if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega)];simp only [zero_add];refine sum_congr rfl fun j _=>?_;have hj:=j.isLt;rw [if_pos (by omega)]
lemma coreSum_eq_border_add_int {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   coreSum g=coreBorderSum hm g+(intCoreSet g).card:=by
 rw [coreSum_eq_sum_mid,sum_fin_ge2 hm]
 simp_rw [sum_fin_ge2 hm]
 have hint:(intCoreSet g).card=∑ r:Fin (m-2),∑ c:Fin (m-2),(g ⟨r.val+3,by omega⟩ ⟨c.val+3,by omega⟩).toNat:=by
   unfold intCoreSet
   have hcard:((range (m-2) ×ˢ range (m-2)).filter fun p=>if h:p.1+3< m+4∧p.2+3< m+4 then g ⟨p.1+3,h.1⟩ ⟨p.2+3,h.2⟩=true else False).card=(univ.filter fun p:Fin (m-2) × Fin (m-2)=>g ⟨p.1.val+3,by omega⟩ ⟨p.2.val+3,by omega⟩=true).card:=by
     refine card_bij (fun p hp=>⟨⟨p.1,(mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1)⟩,⟨p.2,(mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2)⟩⟩) ?_ ?_ ?_
     . intro p hp
       have h1:=(mem_filter.mp hp).1;have h2:=(mem_filter.mp hp).2;simp only [mem_product,mem_range] at h1;have hlt:p.1+3< m+4∧p.2+3< m+4:=by omega
       rw [dif_pos hlt] at h2;simpa using h2
     . intro p1 _ p2 _ heq
       exact Prod.ext (congrArg Fin.val (Prod.mk.inj heq).1) (congrArg Fin.val (Prod.mk.inj heq).2)
     . intro q hq
       simp only [mem_filter,mem_univ,true_and] at hq;refine ⟨(q.1.val,q.2.val),?_,by ext <;> rfl⟩
       simp only [mem_filter,mem_product,mem_range];exact ⟨⟨q.1.isLt,q.2.isLt⟩,by rw [dif_pos (by omega)];exact hq⟩
   rw [hcard,card_filter,Fintype.sum_prod_type];refine sum_congr rfl fun r _=>sum_congr rfl fun c _=>?_
   cases g ⟨r.val+3,by omega⟩ ⟨c.val+3,by omega⟩ <;> rfl
 rw [hint];simp only [sum_add_distrib];have hm1:m-1+2=m+1:=by omega
 have h02:(⟨0+2,by omega⟩:Fin (m+4))=⟨2,lt_s2 _⟩:=rfl;have hm1':(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,lt_a1 m⟩:=Fin.ext hm1;have hk:∀ k:Fin (m-2),(⟨k.val+1+2,by omega⟩:Fin (m+4))=⟨k.val+3,by omega⟩:=fun _=>rfl;simp only [h02,hm1',hk];unfold coreBorderSum;omega
lemma blockSet_card_eq {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (a b:Fin 3) :
   (blockSet a b g).card=cSum2 (maskOfGrid g) a.val b.val+(match a.val with
      | 0=>prefA0 (stripT g)+prefA1 (stripT g)
      | 1=>prefA1 (stripT g)+prefA1 (stripB g)
      | _=>prefA1 (stripB g)+prefA0 (stripB g))+(match b.val with
      | 0=>prefA0 (stripL g)+prefA1 (stripL g)
      | 1=>prefA1 (stripL g)+prefA1 (stripR g)
      | _=>prefA1 (stripR g)+prefA0 (stripR g))+coreSum g:=by
 unfold blockSet;have h1:(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧g p.1 p.2=true)).card=∑ p:Fin (m+4) × Fin (m+4),if a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)
       then (g p.1 p.2).toNat else 0:=by
   rw [card_filter];refine sum_congr rfl fun p _=>?_
   by_cases h:a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)
   . cases g p.1 p.2 <;> simp [h]
   . rw [if_neg h,if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)]
 rw [h1,Fintype.sum_prod_type,sum_fin_add4]
 simp_rw [sum_fin_add4]
 simp only [sum_add_distrib];rw [coreSum_eq_sum_mid];unfold cSum2 prefA0 prefA1 stripT stripB stripL stripR;simp only [nat_add_eq];have hcg:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),cGrid (maskOfGrid g) r c=(g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩)).toNat:=fun r hr c hc=>cGrid_maskOfGrid g hr hc;have hmid:(∑ i:Fin m,∑ j:Fin m,if a.val≤ i.val+2∧i.val+2< a.val+(m+2)∧b.val≤ j.val+2∧j.val+2< b.val+(m+2)
     then (g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat else 0)=∑ i:Fin m,∑ j:Fin m,(g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat:=by
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_;have:=a.isLt;have:=b.isLt;have:=i.isLt;have:=j.isLt;rw [if_pos (by omega)]
 rw [hmid]
 fin_cases a <;> fin_cases b <;> (
   dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two];simp only [hcg 0 (by omega) 0 (by omega),hcg 0 (by omega) 1 (by omega),hcg 0 (by omega) 2 (by omega),hcg 0 (by omega) 3 (by omega),hcg 1 (by omega) 0 (by omega),hcg 1 (by omega) 1 (by omega),hcg 1 (by omega) 2 (by omega),hcg 1 (by omega) 3 (by omega),hcg 2 (by omega) 0 (by omega),hcg 2 (by omega) 1 (by omega),hcg 2 (by omega) 2 (by omega),hcg 2 (by omega) 3 (by omega),hcg 3 (by omega) 0 (by omega),hcg 3 (by omega) 1 (by omega),hcg 3 (by omega) 2 (by omega),hcg 3 (by omega) 3 (by omega),cornerIdx];simp only [Nat.zero_add,
     show ∀ j:Fin m,(1≤ j.val+2∧j.val+2< 1+(m+2))↔True from fun j=>iff_true_intro (by have:=j.isLt;omega),
     show ∀ j:Fin m,(0≤ j.val+2∧j.val+2< m+2)↔True from fun j=>iff_true_intro (by have:=j.isLt;omega),
     show ∀ j:Fin m,(2≤ j.val+2∧j.val+2< 2+(m+2))↔True from fun j=>iff_true_intro (by have:=j.isLt;omega),
     show (0< m+2)↔True from iff_true_intro (by omega),show (1< m+2)↔True from iff_true_intro (by omega),
     show (0< 1+(m+2))↔True from iff_true_intro (by omega),show (1< 1+(m+2))↔True from iff_true_intro (by omega),
     show (0< 2+(m+2))↔True from iff_true_intro (by omega),show (1< 2+(m+2))↔True from iff_true_intro (by omega),
     show (m+2< m+2)↔False from iff_false_intro (by omega),show (m+3< m+2)↔False from iff_false_intro (by omega),
     show (1≤ m+2)↔True from iff_true_intro (by omega),show (m+2< 1+(m+2))↔True from iff_true_intro (by omega),
     show (m+3< 1+(m+2))↔False from iff_false_intro (by omega),show (2≤ m+2)↔True from iff_true_intro (by omega),
     show (m+2< 2+(m+2))↔True from iff_true_intro (by omega),show (m+3< 2+(m+2))↔True from iff_true_intro (by omega),
     show (2≤ m+3)↔True from iff_true_intro (by omega),show (1≤ m+3)↔True from iff_true_intro (by omega),
     show (0≤ m+2)↔True from iff_true_intro (by omega),show (0≤ m+3)↔True from iff_true_intro (by omega),
     show (1≤ 0)↔False from by decide,show (2≤ 0)↔False from by decide,
     show (2≤ 1)↔False from by decide,show (1≤ 1)↔True from by decide,
     show (0≤ 0)↔True from by decide,show (0≤ 1)↔True from by decide,and_true,and_false,↓reduceIte,sum_const_zero]
   omega)
lemma reqL0_iff_or (a b c x:Bool) :
   ((!(a==b)&&!(a==c))=true->x=a)↔(a=b∨a=c∨a=x):=by
 revert a b c x;decide
lemma adjRect_interior_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i j:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2)
   (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,AdjRect (i,j) q∧g q.1 q.2=v)↔g ⟨i.val-1,by omega⟩ j=v∨g ⟨i.val+1,by omega⟩ j=v∨g i ⟨j.val-1,by omega⟩=v∨g i ⟨j.val+1,by omega⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . right;right;right;have hq:qr=i:=h1.symm;have hc:qc=⟨j.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hc] at hgv;exact hgv
   . right;right;left;have hq:qr=i:=h1.symm;have hc:qc=⟨j.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hc] at hgv;exact hgv
   . right;left;have hq:qc=j:=h1.symm;have hr:qr=⟨i.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hr] at hgv;exact hgv
   . left;have hq:qc=j:=h1.symm;have hr:qr=⟨i.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hr] at hgv;exact hgv
 . rintro (h | h | h | h)
   . exact ⟨(⟨i.val-1,by omega⟩,j),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨i.val+1,by omega⟩,j),Or.inr ⟨rfl,Or.inl rfl⟩,h⟩
   . exact ⟨(i,⟨j.val-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(i,⟨j.val+1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h⟩
lemma adjRect_top_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (j:Fin (m+4)) (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,AdjRect (⟨0,by omega⟩,j) q∧g q.1 q.2=v)↔g ⟨1,lt_s1 _⟩ j=v∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val-1,by omega⟩=v∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+1,by omega⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . right;right;have hq:qr=⟨0,by omega⟩:=h1.symm;have hc:qc=⟨j.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hc] at hgv;exact hgv
   . right;left;have hq:qr=⟨0,by omega⟩:=h1.symm;have hc:qc=⟨j.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hc] at hgv;exact hgv
   . left;have hq:qc=j:=h1.symm;have hr:qr=⟨1,by omega⟩:=Fin.ext (by dsimp only at h2 ⊢;omega)
     rw [hq,hr] at hgv;exact hgv
   . exfalso;omega
 . rintro (h | h | h)
   . exact ⟨(⟨1,by omega⟩,j),Or.inr ⟨rfl,Or.inl rfl⟩,h⟩
   . exact ⟨(⟨0,by omega⟩,⟨j.val-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨0,by omega⟩,⟨j.val+1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h⟩
lemma adjRect_bot_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (j:Fin (m+4)) (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,AdjRect (⟨m+3,Nat.lt_succ_self _⟩,j) q∧g q.1 q.2=v)↔g ⟨m+2,lt_a2 m⟩ j=v∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val-1,by omega⟩=v∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val+1,by omega⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . right;right;have hq:qr=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hc:qc=⟨j.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hc] at hgv;exact hgv
   . right;left;have hq:qr=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hc:qc=⟨j.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hc] at hgv;exact hgv
   . exfalso;have:=qr.isLt;omega
   . left;have hq:qc=j:=h1.symm;have hr:qr=⟨m+2,lt_a2 m⟩:=Fin.ext (by dsimp only at h2 ⊢;omega)
     rw [hq,hr] at hgv;exact hgv
 . rintro (h | h | h)
   . exact ⟨(⟨m+2,lt_a2 m⟩,j),Or.inr ⟨rfl,Or.inr rfl⟩,h⟩
   . exact ⟨(⟨m+3,Nat.lt_succ_self _⟩,⟨j.val-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨m+3,Nat.lt_succ_self _⟩,⟨j.val+1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h⟩
lemma adjRect_left_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2) (v:Bool) :
   (∃ q,AdjRect (i,⟨0,by omega⟩) q∧g q.1 q.2=v)↔g i ⟨1,by omega⟩=v∨g ⟨i.val-1,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩=v∨g ⟨i.val+1,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=i:=h1.symm;have hc:qc=⟨1,by omega⟩:=Fin.ext (by dsimp only at h2 ⊢;omega)
     rw [hq,hc] at hgv;exact hgv
   . exfalso;omega
   . right;right;have hq:qc=⟨0,by omega⟩:=h1.symm;have hr:qr=⟨i.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hr] at hgv;exact hgv
   . right;left;have hq:qc=⟨0,by omega⟩:=h1.symm;have hr:qr=⟨i.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hr] at hgv;exact hgv
 . rintro (h | h | h)
   . exact ⟨(i,⟨1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h⟩
   . exact ⟨(⟨i.val-1,by omega⟩,⟨0,by omega⟩),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨i.val+1,by omega⟩,⟨0,by omega⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h⟩
lemma adjRect_right_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2) (v:Bool) :
   (∃ q,AdjRect (i,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=v)↔g i ⟨m+2,lt_a2 m⟩=v∨g ⟨i.val-1,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩=v∨g ⟨i.val+1,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=i:=h1.symm;have hc:qc=⟨m+2,lt_a2 m⟩:=Fin.ext (by dsimp only at h2 ⊢;omega)
     rw [hq,hc] at hgv;exact hgv
   . right;right;have hq:qc=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hr:qr=⟨i.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hr] at hgv;exact hgv
   . right;left;have hq:qc=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hr:qr=⟨i.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hr] at hgv;exact hgv
 . rintro (h | h | h)
   . exact ⟨(i,⟨m+2,lt_a2 m⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h⟩
   . exact ⟨(⟨i.val-1,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨i.val+1,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h⟩
def stripOuterOk {m:ℕ} (hm:2≤ m) (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool)
   (s:Fin m->Bool × Bool × Bool):Prop:=(reqL0=true->(s ⟨0,by omega⟩).1=pL0)∧(reqR0=true->(s ⟨m-1,by omega⟩).1=pR0)∧(∀ j:Fin m,
   let prev0:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let next0:=if h:j.val+1=m then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=prev0∨(s j).1=next0)∧(∀ j:Fin m,(s j).2.1=true->
   let prev1:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let next1:=if h:j.val+1=m then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨prev1=true∨next1=true∨(s j).2.2=true)
lemma stripCoreOk_castStrip {m:ℕ} (hm:2≤ m)
   (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool) (modes:List ColMode) (hlen:modes.length+2=m)
   (s:Fin m->Bool × Bool × Bool) :
   stripCoreOk pL0 pL1 reqL0 pR0 pR1 reqR0 modes (castStrip hlen s)↔stripOuterOk hm pL0 pL1 reqL0 pR0 pR1 reqR0 s∧(∀ k:Fin modes.length,modeCellOk (modes.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
         (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2):=by
 unfold stripCoreOk stripOuterOk castStrip;have hlast:(⟨modes.length+1,by omega⟩:Fin (modes.length+2)).cast hlen=⟨m-1,by omega⟩:=Fin.ext (by dsimp;omega);constructor
 . rintro ⟨hL,hR,h0,h1,hmd⟩
   refine ⟨⟨hL,by simpa [hlast] using hR,fun j=>?_,fun j=>?_⟩,fun k=>?_⟩
   . have:=h0 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;have heq:(j.val+1=modes.length+2)↔(j.val+1=m):=by omega
     split_ifs at this ⊢ <;> first | exact this | omega
   . have:=h1 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
   . exact hmd k
 . rintro ⟨⟨hL,hR,h0,h1⟩,hmd⟩
   refine ⟨hL,by simpa [hlast] using hR,fun j=>?_,fun j=>?_,fun k=>hmd k⟩
   . have:=h0 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
   . have:=h1 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
def gridShellBaseK {m:ℕ} (hm:2≤ m) (k:ℕ) (g:Fin (m+4)->Fin (m+4)->Bool):Prop:=
 let mask:=maskOfGrid g
 let sT:=stripT g;let sB:=stripB g;let sL:=stripL g;let sR:=stripR g
 let c00:=cGrid mask 0 0==1;let c01:=cGrid mask 0 1==1
 let c02:=cGrid mask 0 2==1;let c03:=cGrid mask 0 3==1
 let c10:=cGrid mask 1 0==1;let c11:=cGrid mask 1 1==1
 let c12:=cGrid mask 1 2==1;let c13:=cGrid mask 1 3==1
 let c20:=cGrid mask 2 0==1;let c21:=cGrid mask 2 1==1
 let c22:=cGrid mask 2 2==1;let c23:=cGrid mask 2 3==1
 let c30:=cGrid mask 3 0==1;let c31:=cGrid mask 3 1==1
 let c32:=cGrid mask 3 2==1;let c33:=cGrid mask 3 3==1
 isValidCornerMask mask=true∧prefA0 sT+prefA1 sT+prefA0 sL+prefA1 sL+cSum2 mask 0 0+coreSum g=k∧prefA0 sT+cSum2 mask 0 0=prefA1 sB+cSum2 mask 1 0∧prefA1 sT+cSum2 mask 1 0=prefA0 sB+cSum2 mask 2 0∧prefA0 sL+cSum2 mask 0 0=prefA1 sR+cSum2 mask 0 1∧prefA1 sL+cSum2 mask 0 1=prefA0 sR+cSum2 mask 0 2∧stripOuterOk hm c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) sT∧stripOuterOk hm c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) sB∧stripOuterOk hm c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) sL∧stripOuterOk hm c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) sR∧(c11=true->c01=true∨c10=true∨(sT ⟨0,by omega⟩).2.1=true∨(sL ⟨0,by omega⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨m-1,by omega⟩).2.1=true∨(sR ⟨0,by omega⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,by omega⟩).2.1=true∨(sL ⟨m-1,by omega⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-1,by omega⟩).2.1=true)∧((sT ⟨0,by omega⟩).2.2=true->(sT ⟨0,by omega⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,by omega⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((sT ⟨m-1,by omega⟩).2.2=true->(sT ⟨m-1,by omega⟩).2.1=true∨(sT ⟨m-2,by omega⟩).2.2=true∨(sR ⟨0,by omega⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((sB ⟨m-1,by omega⟩).2.2=true->(sB ⟨m-1,by omega⟩).2.1=true∨(sB ⟨m-2,by omega⟩).2.2=true∨(sR ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-2,by omega⟩).2.2=true)∧((sB ⟨0,by omega⟩).2.2=true->(sB ⟨0,by omega⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨m-1,by omega⟩).2.1=true∨(sL ⟨m-2,by omega⟩).2.2=true)
lemma validRect_c00_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,AdjRect (⟨0,by omega⟩,⟨0,by omega⟩) q∧g q.1 q.2=g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩)↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨1,lt_s1 _⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨1,lt_s1 _⟩ ⟨0,Nat.zero_lt_succ _⟩):=by
 have h0lt:0< m+4:=by omega
 have h1lt:1< m+4:=by omega
 have hm2lt:m+2< m+4:=by omega
 have hm3lt:m+3< m+4:=by omega
 have h2lt:2< m+4:=by omega
 have hm1lt:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=⟨0,h0lt⟩:=h1.symm;have hc:qc=⟨1,h1lt⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
   . right;have hc:qc=⟨0,h0lt⟩:=h1.symm;have hq:qr=⟨1,h1lt⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
 . rintro (h | h)
   . exact ⟨(⟨0,h0lt⟩,⟨1,h1lt⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h.symm⟩
   . exact ⟨(⟨1,h1lt⟩,⟨0,h0lt⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h.symm⟩
lemma validRect_c03_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,AdjRect (⟨0,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩)↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+2,lt_a2 m⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨1,lt_s1 _⟩ ⟨m+3,Nat.lt_succ_self _⟩):=by
 have h0lt:0< m+4:=by omega
 have h1lt:1< m+4:=by omega
 have hm2lt:m+2< m+4:=by omega
 have hm3lt:m+3< m+4:=by omega
 have h2lt:2< m+4:=by omega
 have hm1lt:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=⟨0,h0lt⟩:=h1.symm;have hc:qc=⟨m+2,hm2lt⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . right;have hc:qc=⟨m+3,hm3lt⟩:=h1.symm;have hq:qr=⟨1,h1lt⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
 . rintro (h | h)
   . exact ⟨(⟨0,h0lt⟩,⟨m+2,hm2lt⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h.symm⟩
   . exact ⟨(⟨1,h1lt⟩,⟨m+3,hm3lt⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h.symm⟩
lemma validRect_c30_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,AdjRect (⟨m+3,Nat.lt_succ_self _⟩,⟨0,by omega⟩) q∧g q.1 q.2=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩)↔(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨1,lt_s1 _⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+2,lt_a2 m⟩ ⟨0,Nat.zero_lt_succ _⟩):=by
 have h0lt:0< m+4:=by omega
 have h1lt:1< m+4:=by omega
 have hm2lt:m+2< m+4:=by omega
 have hm3lt:m+3< m+4:=by omega
 have h2lt:2< m+4:=by omega
 have hm1lt:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=⟨m+3,hm3lt⟩:=h1.symm;have hc:qc=⟨1,h1lt⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
   . exfalso;have:=qr.isLt;omega
   . right;have hc:qc=⟨0,h0lt⟩:=h1.symm;have hq:qr=⟨m+2,hm2lt⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
 . rintro (h | h)
   . exact ⟨(⟨m+3,hm3lt⟩,⟨1,h1lt⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h.symm⟩
   . exact ⟨(⟨m+2,hm2lt⟩,⟨0,h0lt⟩),Or.inr ⟨rfl,Or.inr rfl⟩,h.symm⟩
lemma validRect_c33_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,AdjRect (⟨m+3,Nat.lt_succ_self _⟩,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩)↔(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+2,lt_a2 m⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+2,lt_a2 m⟩ ⟨m+3,Nat.lt_succ_self _⟩):=by
 have h0lt:0< m+4:=by omega
 have h1lt:1< m+4:=by omega
 have hm2lt:m+2< m+4:=by omega
 have hm3lt:m+3< m+4:=by omega
 have h2lt:2< m+4:=by omega
 have hm1lt:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=⟨m+3,hm3lt⟩:=h1.symm;have hc:qc=⟨m+2,hm2lt⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;have:=qr.isLt;omega
   . right;have hc:qc=⟨m+3,hm3lt⟩:=h1.symm;have hq:qr=⟨m+2,hm2lt⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
 . rintro (h | h)
   . exact ⟨(⟨m+3,hm3lt⟩,⟨m+2,hm2lt⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h.symm⟩
   . exact ⟨(⟨m+2,hm2lt⟩,⟨m+3,hm3lt⟩),Or.inr ⟨rfl,Or.inr rfl⟩,h.symm⟩
lemma validRect_validMask_iff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   isValidCornerMask (maskOfGrid g)=true↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨1,lt_s1 _⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨1,lt_s1 _⟩ ⟨0,Nat.zero_lt_succ _⟩)∧(g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+2,lt_a2 m⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨1,lt_s1 _⟩ ⟨m+3,Nat.lt_succ_self _⟩)∧(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨1,lt_s1 _⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+2,lt_a2 m⟩ ⟨0,Nat.zero_lt_succ _⟩)∧(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+2,lt_a2 m⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+2,lt_a2 m⟩ ⟨m+3,Nat.lt_succ_self _⟩)∧cSum2 (maskOfGrid g) 1 1+cSum2 (maskOfGrid g) 0 0=cSum2 (maskOfGrid g) 1 0+cSum2 (maskOfGrid g) 0 1∧cSum2 (maskOfGrid g) 1 2+cSum2 (maskOfGrid g) 0 0=cSum2 (maskOfGrid g) 1 0+cSum2 (maskOfGrid g) 0 2∧cSum2 (maskOfGrid g) 2 1+cSum2 (maskOfGrid g) 0 0=cSum2 (maskOfGrid g) 2 0+cSum2 (maskOfGrid g) 0 1∧cSum2 (maskOfGrid g) 2 2+cSum2 (maskOfGrid g) 0 0=cSum2 (maskOfGrid g) 2 0+cSum2 (maskOfGrid g) 0 2:=by
 have hcg:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),cGrid (maskOfGrid g) r c=(g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩)).toNat:=fun r hr c hc=>cGrid_maskOfGrid g hr hc;have htoNat_inj:∀ a b:Bool,a.toNat=b.toNat↔a=b:=fun a b=>by cases a <;> cases b <;> decide
 unfold isValidCornerMask;have hs00:cSum2 (maskOfGrid g) 0 0≤ 5:=le_trans (cSum2_le_four _ 0 0) (by omega);simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,nat_add_eq,hcg 0 (by omega) 0 (by omega),hcg 0 (by omega) 1 (by omega),hcg 0 (by omega) 2 (by omega),hcg 0 (by omega) 3 (by omega),hcg 1 (by omega) 0 (by omega),hcg 1 (by omega) 3 (by omega),hcg 2 (by omega) 0 (by omega),hcg 2 (by omega) 3 (by omega),hcg 3 (by omega) 0 (by omega),hcg 3 (by omega) 1 (by omega),hcg 3 (by omega) 2 (by omega),hcg 3 (by omega) 3 (by omega),cornerIdx,htoNat_inj,hs00,and_true];exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h1⟩,h2⟩=>⟨a,b,c,d,e,f,h1,h2⟩,fun ⟨a,b,c,d,e,f,h1,h2⟩=>⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h1⟩,h2⟩⟩
lemma validRect_mp_stripT {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:NeighborRect g) :
   let mask:=maskOfGrid g
   let c00:=cGrid mask 0 0==1;let c01:=cGrid mask 0 1==1;let c02:=cGrid mask 0 2==1;let c03:=cGrid mask 0 3==1
   let c11:=cGrid mask 1 1==1;let c12:=cGrid mask 1 2==1
   stripOuterOk hm c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) (stripT g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(cGrid (maskOfGrid g) r c==1)=g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩):=fun r hr c hc=>cGrid_maskOfGrid_beq g hr hc;have hg_eq:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold stripOuterOk stripT;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),cornerIdx,reqL0_iff_or];refine ⟨?_,?_,fun j=>?_,fun j hj=>?_⟩
 . have h:=(adjRect_top_iff g ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (hg_eq rfl (by dsimp only;try omega)))
   . exact Or.inr (Or.inr (h.symm.trans (hg_eq rfl (by dsimp only;try omega))))
 . have h:=(adjRect_top_iff g ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (hg_eq rfl (by dsimp only;try omega))))
   . exact Or.inl (h.symm.trans (hg_eq rfl (by dsimp only;try omega)))
 . have h:=(adjRect_top_iff g ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have hjlt:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact h.symm.trans (hg_eq rfl (by dsimp only;try omega))
     . rw [dif_neg h0];exact h.symm.trans (hg_eq rfl (by dsimp only;try omega))
   . right;right;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (hg_eq rfl (by dsimp only;try omega))
     . rw [dif_neg h1];exact h.symm.trans (hg_eq rfl (by dsimp only;try omega))
 . have h:=(adjRect_interior_iff g ⟨1,lt_s1 _⟩ ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hj];exact hN _)
   have hjlt:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans h)
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans h)))
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact (hg_eq rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h0];exact (hg_eq rfl (by dsimp only;try omega)).trans h
   . right;right;left;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact (hg_eq rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h1];exact (hg_eq rfl (by dsimp only;try omega)).trans h
lemma validRect_mp_stripB {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:NeighborRect g) :
   let mask:=maskOfGrid g
   let c21:=cGrid mask 2 1==1;let c22:=cGrid mask 2 2==1
   let c30:=cGrid mask 3 0==1;let c31:=cGrid mask 3 1==1;let c32:=cGrid mask 3 2==1;let c33:=cGrid mask 3 3==1
   stripOuterOk hm c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) (stripB g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(cGrid (maskOfGrid g) r c==1)=g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩):=fun r hr c hc=>cGrid_maskOfGrid_beq g hr hc;have hg_eq:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold stripOuterOk stripB;simp only [hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),cornerIdx,reqL0_iff_or];refine ⟨?_,?_,fun j=>?_,fun j hj=>?_⟩
 . have h:=(adjRect_bot_iff g ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (hg_eq rfl (by dsimp only;try omega)))
   . exact Or.inr (Or.inr (h.symm.trans (hg_eq rfl (by dsimp only;try omega))))
 . have h:=(adjRect_bot_iff g ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (hg_eq rfl (by dsimp only;try omega))))
   . exact Or.inl (h.symm.trans (hg_eq rfl (by dsimp only;try omega)))
 . have h:=(adjRect_bot_iff g ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have hjlt:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact h.symm.trans (hg_eq rfl (by dsimp only;try omega))
     . rw [dif_neg h0];exact h.symm.trans (hg_eq rfl (by dsimp only;try omega))
   . right;right;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (hg_eq rfl (by dsimp only;try omega))
     . rw [dif_neg h1];exact h.symm.trans (hg_eq rfl (by dsimp only;try omega))
 . have h:=(adjRect_interior_iff g ⟨m+2,lt_a2 m⟩ ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hj];exact hN _)
   have hjlt:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans h)))
   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans h)
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact (hg_eq rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h0];exact (hg_eq rfl (by dsimp only;try omega)).trans h
   . right;right;left;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact (hg_eq rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h1];exact (hg_eq rfl (by dsimp only;try omega)).trans h
lemma validRect_mp_stripL {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:NeighborRect g) :
   let mask:=maskOfGrid g
   let c00:=cGrid mask 0 0==1;let c10:=cGrid mask 1 0==1;let c11:=cGrid mask 1 1==1
   let c20:=cGrid mask 2 0==1;let c21:=cGrid mask 2 1==1;let c30:=cGrid mask 3 0==1
   stripOuterOk hm c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) (stripL g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(cGrid (maskOfGrid g) r c==1)=g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩):=fun r hr c hc=>cGrid_maskOfGrid_beq g hr hc;have hg_eq:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold stripOuterOk stripL;simp only [hcb 0 (by omega) 0 (by omega),hcb 1 (by omega) 0 (by omega),hcb 2 (by omega) 0 (by omega),hcb 3 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 2 (by omega) 1 (by omega),cornerIdx,reqL0_iff_or];refine ⟨?_,?_,fun i=>?_,fun i hi=>?_⟩
 . have h:=(adjRect_left_iff g ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (hg_eq (by dsimp only;try omega) rfl))
   . exact Or.inr (Or.inr (h.symm.trans (hg_eq (by dsimp only;try omega) rfl)))
 . have h:=(adjRect_left_iff g ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (hg_eq (by dsimp only;try omega) rfl)))
   . exact Or.inl (h.symm.trans (hg_eq (by dsimp only;try omega) rfl))
 . have h:=(adjRect_left_iff g ⟨i.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have hilt:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact h.symm.trans (hg_eq (by dsimp only;try omega) rfl)
     . rw [dif_neg h0];exact h.symm.trans (hg_eq (by dsimp only;try omega) rfl)
   . right;right;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (hg_eq (by dsimp only;try omega) rfl)
     . rw [dif_neg h1];exact h.symm.trans (hg_eq (by dsimp only;try omega) rfl)
 . have h:=(adjRect_interior_iff g ⟨i.val+2,by omega⟩ ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hi];exact hN _)
   have hilt:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact (hg_eq (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h0];exact (hg_eq (by dsimp only;try omega) rfl).trans h
   . right;right;left;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact (hg_eq (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h1];exact (hg_eq (by dsimp only;try omega) rfl).trans h
   . exact Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans h)
   . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans h)))
lemma validRect_mp_stripR {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:NeighborRect g) :
   let mask:=maskOfGrid g
   let c03:=cGrid mask 0 3==1;let c12:=cGrid mask 1 2==1;let c13:=cGrid mask 1 3==1
   let c22:=cGrid mask 2 2==1;let c23:=cGrid mask 2 3==1;let c33:=cGrid mask 3 3==1
   stripOuterOk hm c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) (stripR g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(cGrid (maskOfGrid g) r c==1)=g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩):=fun r hr c hc=>cGrid_maskOfGrid_beq g hr hc;have hg_eq:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold stripOuterOk stripR;simp only [hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 3 (by omega),hcb 1 (by omega) 2 (by omega),hcb 2 (by omega) 2 (by omega),cornerIdx,reqL0_iff_or];refine ⟨?_,?_,fun i=>?_,fun i hi=>?_⟩
 . have h:=(adjRect_right_iff g ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (hg_eq (by dsimp only;try omega) rfl))
   . exact Or.inr (Or.inr (h.symm.trans (hg_eq (by dsimp only;try omega) rfl)))
 . have h:=(adjRect_right_iff g ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (hg_eq (by dsimp only;try omega) rfl)))
   . exact Or.inl (h.symm.trans (hg_eq (by dsimp only;try omega) rfl))
 . have h:=(adjRect_right_iff g ⟨i.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have hilt:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact h.symm.trans (hg_eq (by dsimp only;try omega) rfl)
     . rw [dif_neg h0];exact h.symm.trans (hg_eq (by dsimp only;try omega) rfl)
   . right;right;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (hg_eq (by dsimp only;try omega) rfl)
     . rw [dif_neg h1];exact h.symm.trans (hg_eq (by dsimp only;try omega) rfl)
 . have h:=(adjRect_interior_iff g ⟨i.val+2,by omega⟩ ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hi];exact hN _)
   have hilt:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact (hg_eq (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h0];exact (hg_eq (by dsimp only;try omega) rfl).trans h
   . right;right;left;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact (hg_eq (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h1];exact (hg_eq (by dsimp only;try omega) rfl).trans h
   . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans h)))
   . exact Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans h)
lemma validRect_mp_corners {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:NeighborRect g) :
   let mask:=maskOfGrid g;let sT:=stripT g;let sB:=stripB g;let sL:=stripL g;let sR:=stripR g
   let c01:=cGrid mask 0 1==1;let c02:=cGrid mask 0 2==1;let c10:=cGrid mask 1 0==1;let c11:=cGrid mask 1 1==1
   let c12:=cGrid mask 1 2==1;let c13:=cGrid mask 1 3==1;let c20:=cGrid mask 2 0==1;let c21:=cGrid mask 2 1==1
   let c22:=cGrid mask 2 2==1;let c23:=cGrid mask 2 3==1;let c31:=cGrid mask 3 1==1;let c32:=cGrid mask 3 2==1
   (c11=true->c01=true∨c10=true∨(sT ⟨0,by omega⟩).2.1=true∨(sL ⟨0,by omega⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨m-1,by omega⟩).2.1=true∨(sR ⟨0,by omega⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,by omega⟩).2.1=true∨(sL ⟨m-1,by omega⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-1,by omega⟩).2.1=true)∧((sT ⟨0,by omega⟩).2.2=true->(sT ⟨0,by omega⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,by omega⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((sT ⟨m-1,by omega⟩).2.2=true->(sT ⟨m-1,by omega⟩).2.1=true∨(sT ⟨m-2,by omega⟩).2.2=true∨(sR ⟨0,by omega⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((sB ⟨m-1,by omega⟩).2.2=true->(sB ⟨m-1,by omega⟩).2.1=true∨(sB ⟨m-2,by omega⟩).2.2=true∨(sR ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-2,by omega⟩).2.2=true)∧((sB ⟨0,by omega⟩).2.2=true->(sB ⟨0,by omega⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨m-1,by omega⟩).2.1=true∨(sL ⟨m-2,by omega⟩).2.2=true):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(cGrid (maskOfGrid g) r c==1)=g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩):=fun r hr c hc=>cGrid_maskOfGrid_beq g hr hc;have hg_eq:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·
   intro h;simp only [hcb 1 (by omega) 1 (by omega),hcb 0 (by omega) 1 (by omega),hcb 1 (by omega) 0 (by omega),cornerIdx,stripT,stripL] at h ⊢;have hn:=(adjRect_interior_iff g ⟨1,lt_s1 _⟩ ⟨1,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [hcb 1 (by omega) 2 (by omega),hcb 0 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),cornerIdx,stripT,stripR] at h ⊢
   have hn:=(adjRect_interior_iff g ⟨1,lt_s1 _⟩ ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d))
 . intro h;simp only [hcb 2 (by omega) 1 (by omega),hcb 3 (by omega) 1 (by omega),hcb 2 (by omega) 0 (by omega),cornerIdx,stripB,stripL] at h ⊢
   have hn:=(adjRect_interior_iff g ⟨m+2,lt_a2 m⟩ ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [hcb 2 (by omega) 2 (by omega),hcb 3 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),cornerIdx,stripB,stripR] at h ⊢
   have hn:=(adjRect_interior_iff g ⟨m+2,lt_a2 m⟩ ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d))
 ·
   intro h;simp only [stripT,stripL] at h ⊢;have hn:=(adjRect_interior_iff g ⟨2,lt_s2 _⟩ ⟨2,lt_s2 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d))
 . intro h;simp only [stripT,stripR] at h ⊢
   have hgt:g ⟨2,lt_s2 _⟩ ⟨m+1,lt_a1 m⟩=true:=(hg_eq rfl (by dsimp only;try omega)).trans h;have hn:=(adjRect_interior_iff g ⟨2,lt_s2 _⟩ ⟨m+1,lt_a1 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← hgt];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [stripB,stripR] at h ⊢
   have hgt:g ⟨m+1,lt_a1 m⟩ ⟨m+1,lt_a1 m⟩=true:=(hg_eq rfl (by dsimp only;try omega)).trans h;have hn:=(adjRect_interior_iff g ⟨m+1,lt_a1 m⟩ ⟨m+1,lt_a1 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← hgt];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans b)
   . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
 . intro h;simp only [stripB,stripL] at h ⊢
   have hn:=(adjRect_interior_iff g ⟨m+1,lt_a1 m⟩ ⟨2,lt_s2 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d))
lemma validRect_mp_core {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:NeighborRect g) :
   (∀ k:Fin (m-2),(g ⟨2,lt_s2 _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,lt_s1 _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,lt_s2 _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,lt_s2 _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,lt_s3 _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,lt_a1 m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,lt_a2 m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,lt_a1 m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,lt_a1 m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,lt_s2 _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,lt_s1 _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,lt_s2 _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,lt_s2 _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,lt_s3 _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,lt_a1 m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,lt_a2 m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,lt_a1 m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,lt_a1 m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))∧(∀ p (hp:p∈intCoreSet g),∃ q,AdjRect (⟨p.1+3,by have:=(mem_intCoreSet.mp hp).1;omega⟩,⟨p.2+3,by have:=(mem_intCoreSet.mp hp).2.1;omega⟩) q∧g q.1 q.2=true):=by
 have hg_eq:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);constructor
 ·
   intro k;have hk:=k.isLt;refine ⟨fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_⟩
   . have hn:=(adjRect_interior_iff g ⟨2,lt_s2 _⟩ ⟨k.val+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a)
     . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c))
     . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(adjRect_interior_iff g ⟨m+1,lt_a1 m⟩ ⟨k.val+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans a)))
     . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans b)
     . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c))
     . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(adjRect_interior_iff g ⟨k.val+3,by omega⟩ ⟨2,lt_s2 _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a))
     . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c)
     . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(adjRect_interior_iff g ⟨k.val+3,by omega⟩ ⟨m+1,lt_a1 m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a))
     . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans c)))
     . exact Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans d)
 ·
   intro p hp;obtain ⟨_,_,_,_,hgt⟩:=mem_intCoreSet.mp hp;have:=hN (⟨p.1+3,by omega⟩,⟨p.2+3,by omega⟩);rw [hgt] at this;exact this
lemma validRect_mpr_outerK {m:ℕ} (hm:2≤ m) (k:ℕ) (g:Fin (m+4)->Fin (m+4)->Bool) (h:gridShellBaseK hm k g) :
   ∀ p:Fin (m+4) × Fin (m+4),(p.1.val=0∨p.1.val=m+3∨p.2.val=0∨p.2.val=m+3)->∃ q,AdjRect p q∧g q.1 q.2=g p.1 p.2:=by
 rcases h with ⟨hvm,_,_,_,_,_,hST,hSB,hSL,hSR,_⟩;obtain ⟨hc00,hc03,hc30,hc33,_,_,_,_⟩:=(validRect_validMask_iff g).mp hvm;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(cGrid (maskOfGrid g) r c==1)=g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩):=fun r hr c hc=>cGrid_maskOfGrid_beq g hr hc;have h0lt:0< m+4:=by omega
 have h1lt:1< m+4:=by omega
 have hm2lt:m+2< m+4:=by omega
 have hm3lt:m+3< m+4:=by omega
 have h2lt:2< m+4:=by omega
 have hm1lt:m+1< m+4:=by omega
 have hg_eq:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold stripOuterOk at hST hSB hSL hSR;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 0 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),cornerIdx,reqL0_iff_or,stripT,stripB,stripL,stripR] at hST hSB hSL hSR;rintro ⟨r,c⟩ hout;dsimp only at hout;have hr:=r.isLt;have hc:=c.isLt
 by_cases hr0:r.val=0
 . have hreq:r=⟨0,h0lt⟩:=Fin.ext hr0;subst hreq
   by_cases hc0:c.val=0
   . have:c=⟨0,h0lt⟩:=Fin.ext hc0;subst this;exact (validRect_c00_iff g).mpr hc00
   . by_cases hc1:c.val=1
     . have:c=⟨1,h1lt⟩:=Fin.ext hc1;subst this
       rw [adjRect_top_iff g ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hST.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
     . by_cases hc2:c.val=m+2
       . have:c=⟨m+2,hm2lt⟩:=Fin.ext hc2;subst this
         rw [adjRect_top_iff g ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,lt_a1 m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hST;rcases hST.2.1 with h | h | h
         . exact Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans h.symm))
         . exact Or.inl h.symm
         . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans h.symm))
       . by_cases hc3:c.val=m+3
         . have:c=⟨m+3,hm3lt⟩:=Fin.ext hc3;subst this;exact (validRect_c03_iff g).mpr hc03
         . rw [adjRect_top_iff g c (by omega) (by omega)]
           have hj:=hST.2.2.1 ⟨c.val-2,by omega⟩;have hce:(⟨c.val-2+2,by omega⟩:Fin (m+4))=c:=Fin.ext (by dsimp only;try omega);dsimp only at hj;rw [hce] at hj;rcases hj with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:c.val-2=0
             . rw [dif_pos h0] at h;exact (hg_eq rfl (by dsimp only;try omega)).trans h.symm
             . rw [dif_neg h0] at h;exact (hg_eq rfl (by dsimp only;try omega)).trans h.symm
           . right;right;by_cases h1:c.val-2+1=m
             . rw [dif_pos h1] at h;exact (hg_eq rfl (by dsimp only;try omega)).trans h.symm
             . rw [dif_neg h1] at h;exact (hg_eq rfl (by dsimp only;try omega)).trans h.symm
 . by_cases hr3:r.val=m+3
   . have hreq:r=⟨m+3,hm3lt⟩:=Fin.ext hr3;subst hreq
     by_cases hc0:c.val=0
     . have:c=⟨0,h0lt⟩:=Fin.ext hc0;subst this;exact (validRect_c30_iff g).mpr hc30
     . by_cases hc1:c.val=1
       . have:c=⟨1,h1lt⟩:=Fin.ext hc1;subst this
         rw [adjRect_bot_iff g ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSB.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hc2:c.val=m+2
         . have:c=⟨m+2,hm2lt⟩:=Fin.ext hc2;subst this
           rw [adjRect_bot_iff g ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,lt_a1 m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSB;rcases hSB.2.1 with h | h | h
           . exact Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans h.symm))
         . by_cases hc3:c.val=m+3
           . have:c=⟨m+3,hm3lt⟩:=Fin.ext hc3;subst this;exact (validRect_c33_iff g).mpr hc33
           . rw [adjRect_bot_iff g c (by omega) (by omega)]
             have hj:=hSB.2.2.1 ⟨c.val-2,by omega⟩;have hce:(⟨c.val-2+2,by omega⟩:Fin (m+4))=c:=Fin.ext (by dsimp only;try omega);dsimp only at hj;rw [hce] at hj;rcases hj with h | h | h
             . exact Or.inl h.symm
             . right;left;by_cases h0:c.val-2=0
               . rw [dif_pos h0] at h;exact (hg_eq rfl (by dsimp only;try omega)).trans h.symm
               . rw [dif_neg h0] at h;exact (hg_eq rfl (by dsimp only;try omega)).trans h.symm
             . right;right;by_cases h1:c.val-2+1=m
               . rw [dif_pos h1] at h;exact (hg_eq rfl (by dsimp only;try omega)).trans h.symm
               . rw [dif_neg h1] at h;exact (hg_eq rfl (by dsimp only;try omega)).trans h.symm
   . by_cases hc0:c.val=0
     . have hceq:c=⟨0,h0lt⟩:=Fin.ext hc0;subst hceq
       by_cases hr1:r.val=1
       . have:r=⟨1,h1lt⟩:=Fin.ext hr1;subst this
         rw [adjRect_left_iff g ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSL.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hr2:r.val=m+2
         . have:r=⟨m+2,hm2lt⟩:=Fin.ext hr2;subst this
           rw [adjRect_left_iff g ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,lt_a1 m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSL;rcases hSL.2.1 with h | h | h
           . exact Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans h.symm))
         . rw [adjRect_left_iff g r (by omega) (by omega)]
           have hi:=hSL.2.2.1 ⟨r.val-2,by omega⟩;have hre:(⟨r.val-2+2,by omega⟩:Fin (m+4))=r:=Fin.ext (by dsimp only;try omega);dsimp only at hi;rw [hre] at hi;rcases hi with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at h;exact (hg_eq (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h0] at h;exact (hg_eq (by dsimp only;try omega) rfl).trans h.symm
           . right;right;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at h;exact (hg_eq (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h1] at h;exact (hg_eq (by dsimp only;try omega) rfl).trans h.symm
     . have hc3:c.val=m+3:=by omega
       have hceq:c=⟨m+3,hm3lt⟩:=Fin.ext hc3;subst hceq
       by_cases hr1:r.val=1
       . have:r=⟨1,h1lt⟩:=Fin.ext hr1;subst this
         rw [adjRect_right_iff g ⟨1,lt_s1 _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSR.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hr2:r.val=m+2
         . have:r=⟨m+2,hm2lt⟩:=Fin.ext hr2;subst this
           rw [adjRect_right_iff g ⟨m+2,lt_a2 m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,lt_a1 m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSR;rcases hSR.2.1 with h | h | h
           . exact Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) rfl).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans h.symm))
         . rw [adjRect_right_iff g r (by omega) (by omega)]
           have hi:=hSR.2.2.1 ⟨r.val-2,by omega⟩;have hre:(⟨r.val-2+2,by omega⟩:Fin (m+4))=r:=Fin.ext (by dsimp only;try omega);dsimp only at hi;rw [hre] at hi;rcases hi with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at h;exact (hg_eq (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h0] at h;exact (hg_eq (by dsimp only;try omega) rfl).trans h.symm
           . right;right;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at h;exact (hg_eq (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h1] at h;exact (hg_eq (by dsimp only;try omega) rfl).trans h.symm
lemma validRect_mpr_trueK {m:ℕ} (hm:2≤ m) (k:ℕ) (g:Fin (m+4)->Fin (m+4)->Bool)
   (h:gridShellBaseK hm k g)
   (hcbEdge:∀ k:Fin (m-2),(g ⟨2,lt_s2 _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,lt_s1 _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,lt_s2 _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,lt_s2 _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,lt_s3 _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,lt_a1 m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,lt_a2 m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,lt_a1 m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,lt_a1 m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,lt_s2 _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,lt_s1 _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,lt_s2 _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,lt_s2 _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,lt_s3 _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,lt_a1 m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,lt_a2 m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,lt_a1 m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,lt_a1 m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))
   (hint:∀ p (hp:p∈intCoreSet g),∃ q,AdjRect (⟨p.1+3,by have:=(mem_intCoreSet.mp hp).1;omega⟩,⟨p.2+3,by have:=(mem_intCoreSet.mp hp).2.1;omega⟩) q∧g q.1 q.2=true) :
   ∀ p:Fin (m+4) × Fin (m+4),g p.1 p.2=true->∃ q,AdjRect p q∧g q.1 q.2=true:=by
 have houter:=validRect_mpr_outerK hm k g h;rcases h with ⟨_,_,_,_,_,_,hST,hSB,hSL,hSR,h11,h12,h21,h22,hcc0,hcc1,hcc2,hcc3⟩;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(cGrid (maskOfGrid g) r c==1)=g (cornerIdx m ⟨r,hr⟩) (cornerIdx m ⟨c,hc⟩):=fun r hr c hc=>cGrid_maskOfGrid_beq g hr hc;have h0lt:0< m+4:=by omega
 have h1lt:1< m+4:=by omega
 have hm2lt:m+2< m+4:=by omega
 have hm3lt:m+3< m+4:=by omega
 have h2lt:2< m+4:=by omega
 have hm1lt:m+1< m+4:=by omega
 have hg_eq:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold stripOuterOk at hST hSB hSL hSR;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 0 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),cornerIdx,reqL0_iff_or,stripT,stripB,stripL,stripR] at hST hSB hSL hSR h11 h12 h21 h22 hcc0 hcc1 hcc2 hcc3;rintro ⟨r,c⟩ hgt;have hr:=r.isLt;have hc:=c.isLt
 by_cases hout:r.val=0∨r.val=m+3∨c.val=0∨c.val=m+3
 . rw [← hgt];exact houter (r,c) hout
 . rw [adjRect_interior_iff g r c (by omega) (by omega) (by omega) (by omega)]
   by_cases hr1:r.val=1
   . have hreq:r=⟨1,h1lt⟩:=Fin.ext hr1;subst hreq
     by_cases hc1:c.val=1
     . have hceq:c=⟨1,h1lt⟩:=Fin.ext hc1;subst hceq
       rcases h11 hgt with a | b | c' | d
       . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a)
       . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans b)))
       . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans c')))
       . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans d))
     . by_cases hc2:c.val=m+2
       . have hceq:c=⟨m+2,hm2lt⟩:=Fin.ext hc2;subst hceq
         rcases h12 hgt with a | b | c' | d
         . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a)
         . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans b)))
         . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c')))
         . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans d))
       . have hj:=hST.2.2.2 ⟨c.val-2,by omega⟩ ((hg_eq rfl (by dsimp only;try omega)).trans hgt)
         dsimp only at hj;rcases hj with a | b | c' | d
         . exact Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
         . right;right;left;by_cases h0:c.val-2=0
           . rw [dif_pos h0] at b;exact (hg_eq rfl (by dsimp only;try omega)).trans b
           . rw [dif_neg h0] at b;exact (hg_eq rfl (by dsimp only;try omega)).trans b
         . right;right;right;by_cases h1:c.val-2+1=m
           . rw [dif_pos h1] at c';exact (hg_eq rfl (by dsimp only;try omega)).trans c'
           . rw [dif_neg h1] at c';exact (hg_eq rfl (by dsimp only;try omega)).trans c'
         . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d))
   . by_cases hr2:r.val=m+2
     . have hreq:r=⟨m+2,hm2lt⟩:=Fin.ext hr2;subst hreq
       by_cases hc1:c.val=1
       . have hceq:c=⟨1,h1lt⟩:=Fin.ext hc1;subst hceq
         rcases h21 hgt with a | b | c' | d
         . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a))
         . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans b)))
         . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans c')))
         . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans d)
       . by_cases hc2:c.val=m+2
         . have hceq:c=⟨m+2,hm2lt⟩:=Fin.ext hc2;subst hceq
           rcases h22 hgt with a | b | c' | d
           . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a))
           . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans b)))
           . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c')))
           . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans d)
         . have hj:=hSB.2.2.2 ⟨c.val-2,by omega⟩ ((hg_eq rfl (by dsimp only;try omega)).trans hgt)
           dsimp only at hj;rcases hj with a | b | c' | d
           . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
           . right;right;left;by_cases h0:c.val-2=0
             . rw [dif_pos h0] at b;exact (hg_eq rfl (by dsimp only;try omega)).trans b
             . rw [dif_neg h0] at b;exact (hg_eq rfl (by dsimp only;try omega)).trans b
           . right;right;right;by_cases h1:c.val-2+1=m
             . rw [dif_pos h1] at c';exact (hg_eq rfl (by dsimp only;try omega)).trans c'
             . rw [dif_neg h1] at c';exact (hg_eq rfl (by dsimp only;try omega)).trans c'
           . exact Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d)
     . by_cases hc1:c.val=1
       . have hceq:c=⟨1,h1lt⟩:=Fin.ext hc1;subst hceq
         have hi:=hSL.2.2.2 ⟨r.val-2,by omega⟩ ((hg_eq (by dsimp only;try omega) rfl).trans hgt);dsimp only at hi;rcases hi with a | b | c' | d
         . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
         . left;by_cases h0:r.val-2=0
           . rw [dif_pos h0] at b;exact (hg_eq (by dsimp only;try omega) rfl).trans b
           . rw [dif_neg h0] at b;exact (hg_eq (by dsimp only;try omega) rfl).trans b
         . right;left;by_cases h1:r.val-2+1=m
           . rw [dif_pos h1] at c';exact (hg_eq (by dsimp only;try omega) rfl).trans c'
           . rw [dif_neg h1] at c';exact (hg_eq (by dsimp only;try omega) rfl).trans c'
         . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
       . by_cases hc2:c.val=m+2
         . have hceq:c=⟨m+2,hm2lt⟩:=Fin.ext hc2;subst hceq
           have hi:=hSR.2.2.2 ⟨r.val-2,by omega⟩ ((hg_eq (by dsimp only;try omega) rfl).trans hgt);dsimp only at hi;rcases hi with a | b | c' | d
           . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
           . left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at b;exact (hg_eq (by dsimp only;try omega) rfl).trans b
             . rw [dif_neg h0] at b;exact (hg_eq (by dsimp only;try omega) rfl).trans b
           . right;left;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at c';exact (hg_eq (by dsimp only;try omega) rfl).trans c'
             . rw [dif_neg h1] at c';exact (hg_eq (by dsimp only;try omega) rfl).trans c'
           . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
         . by_cases hr2':r.val=2
           . have hreq:r=⟨2,h2lt⟩:=Fin.ext hr2';subst hreq
             by_cases hc2':c.val=2
             . have hceq:c=⟨2,h2lt⟩:=Fin.ext hc2';subst hceq
               rcases hcc0 hgt with a | b | c' | d
               . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a)
               . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans b)))
               . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans c')))
               . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans d))
             . by_cases hcm1:c.val=m+1
               . have:c=⟨m+1,hm1lt⟩:=Fin.ext hcm1;subst this
                 rcases hcc1 ((hg_eq rfl (by dsimp only;try omega)).trans hgt) with a | b | c' | d
                 . exact Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
                 . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans c')))
                 . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans d))
               . have hke:=(hcbEdge ⟨c.val-3,by omega⟩).1 ((hg_eq rfl (by dsimp only;try omega)).trans hgt)
                 rcases hke with a | b | c' | d
                 . exact Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
                 . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans c')))
                 . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d))
           . by_cases hrm1:r.val=m+1
             . have hreq:r=⟨m+1,hm1lt⟩:=Fin.ext hrm1;subst hreq
               by_cases hc2':c.val=2
               . have:c=⟨2,h2lt⟩:=Fin.ext hc2';subst this
                 rcases hcc3 hgt with a | b | c' | d
                 . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans a))
                 . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans c')))
                 . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans d)
               . by_cases hcm1:c.val=m+1
                 . have:c=⟨m+1,hm1lt⟩:=Fin.ext hcm1;subst this
                   rcases hcc2 ((hg_eq rfl (by dsimp only;try omega)).trans hgt) with a | b | c' | d
                   . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
                   . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans b)))
                   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans c')))
                   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans d)
                 . have hke:=(hcbEdge ⟨c.val-3,by omega⟩).2.1 ((hg_eq rfl (by dsimp only;try omega)).trans hgt)
                   rcases hke with a | b | c' | d
                   . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
                   . exact Or.inr (Or.inr (Or.inl ((hg_eq rfl (by dsimp only;try omega)).trans b)))
                   . exact Or.inr (Or.inr (Or.inr ((hg_eq rfl (by dsimp only;try omega)).trans c')))
                   . exact Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d)
             . by_cases hc2':c.val=2
               . have hceq:c=⟨2,h2lt⟩:=Fin.ext hc2';subst hceq
                 have hke:=(hcbEdge ⟨r.val-3,by omega⟩).2.2.1 ((hg_eq (by dsimp only;try omega) rfl).trans hgt);rcases hke with a | b | c' | d
                 . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
                 . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans b)
                 . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans c'))
                 . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
               . by_cases hcm1:c.val=m+1
                 . have hceq:c=⟨m+1,hm1lt⟩:=Fin.ext hcm1;subst hceq
                   have hke:=(hcbEdge ⟨r.val-3,by omega⟩).2.2.2 ((hg_eq (by dsimp only;try omega) rfl).trans hgt);rcases hke with a | b | c' | d
                   . exact Or.inr (Or.inr (Or.inr ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
                   . exact Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans b)
                   . exact Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) rfl).trans c'))
                   . exact Or.inr (Or.inr (Or.inl ((hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
                 . have hmem:(r.val-3,c.val-3)∈intCoreSet g:=mem_intCoreSet.mpr
                     ⟨by omega,by omega,by omega,by omega,(hg_eq (by dsimp only;try omega) (by dsimp only;try omega)).trans hgt⟩
                   have hq:=hint (r.val-3,c.val-3) hmem;rw [← adjRect_interior_iff g r c (by omega) (by omega) (by omega) (by omega)];have hpair:((⟨(r.val-3,c.val-3).1+3,by dsimp only;omega⟩,⟨(r.val-3,c.val-3).2+3,by dsimp only;omega⟩):Fin (m+4) × Fin (m+4))=(r,c):=Prod.ext (Fin.ext (by dsimp only;try omega)) (Fin.ext (by dsimp only;try omega));rwa [hpair] at hq
lemma sum_range_prod4 {β γ δ ε:Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
   (N:ℕ) (F:ℕ × β × γ × δ × ε->ℤ) :
   (∑ a∈range N,∑ b:β,∑ c:γ,∑ d:δ,∑ e:ε,F (a,b,c,d,e))=∑ x∈range N ×ˢ (univ:Finset β) ×ˢ (univ:Finset γ) ×ˢ
           (univ:Finset δ) ×ˢ (univ:Finset ε),F x:=by
 rw [sum_product];refine sum_congr rfl fun a _=>?_;rw [sum_product];refine sum_congr rfl fun b _=>?_;rw [sum_product];refine sum_congr rfl fun c _=>?_;rw [sum_product]
lemma castStrip_cancel {l m:ℕ} (h:l+2=m) (s:Fin (l+2)->Bool × Bool × Bool) :
   castStrip h (castStrip h.symm s)=s:=by funext i;simp [castStrip]
lemma castStrip_cancel' {l m:ℕ} (h:l+2=m) (s:Fin m->Bool × Bool × Bool) :
   castStrip h.symm (castStrip h s)=s:=by funext i;simp [castStrip]
lemma castStrip_symm_inj {l m:ℕ} (h:l+2=m) {s1 s2:Fin (l+2)->Bool × Bool × Bool}
   (he:castStrip h.symm s1=castStrip h.symm s2):s1=s2:=by
 funext i;have:=congrFun he (i.cast h);simpa [castStrip] using this
lemma shellOk_corners {m:ℕ} (hm:2≤ m) {mask:ℕ}
   {mT mB mL mR:List ColMode}
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   {sT:Fin (mT.length+2)->Bool × Bool × Bool}
   {sB:Fin (mB.length+2)->Bool × Bool × Bool}
   {sL:Fin (mL.length+2)->Bool × Bool × Bool}
   {sR:Fin (mR.length+2)->Bool × Bool × Bool} {cExtra:ℕ}
   (hxs:shellOk mask mT mB mL mR sT sB sL sR cExtra) :
   (castStrip hmT.symm sT ⟨0,by omega⟩).2.2=(castStrip hmL.symm sL ⟨0,by omega⟩).2.2∧(castStrip hmT.symm sT ⟨m-1,by omega⟩).2.2=(castStrip hmR.symm sR ⟨0,by omega⟩).2.2∧(castStrip hmB.symm sB ⟨m-1,by omega⟩).2.2=(castStrip hmR.symm sR ⟨m-1,by omega⟩).2.2∧(castStrip hmB.symm sB ⟨0,by omega⟩).2.2=(castStrip hmL.symm sL ⟨m-1,by omega⟩).2.2:=by
 rcases hxs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTL,_,hTR,_,hBR,_,hBL,_⟩;have hT1:(⟨m-1,by omega⟩:Fin m).cast hmT.symm=⟨mT.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hB1:(⟨m-1,by omega⟩:Fin m).cast hmB.symm=⟨mB.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hL1:(⟨m-1,by omega⟩:Fin m).cast hmL.symm=⟨mL.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hR1:(⟨m-1,by omega⟩:Fin m).cast hmR.symm=⟨mR.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);exact ⟨hTL,by simpa [castStrip,hT1] using hTR,by simpa [castStrip,hB1,hR1] using hBR,by simpa [castStrip,hL1] using hBL⟩
abbrev ShellT5 (mT mB mL mR:List ColMode):Type:=ℕ × (Fin (mT.length+2)->Bool × Bool × Bool) ×
   (Fin (mB.length+2)->Bool × Bool × Bool) ×
   (Fin (mL.length+2)->Bool × Bool × Bool) ×
   (Fin (mR.length+2)->Bool × Bool × Bool)
def shellDom5 (N:ℕ) (mT mB mL mR:List ColMode):Finset (ShellT5 mT mB mL mR):=range N ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ
lemma mem_shellDom5 {N:ℕ} {mT mB mL mR:List ColMode} (x:ShellT5 mT mB mL mR) :
   x∈shellDom5 N mT mB mL mR↔x.1< N:=by
 rcases x with ⟨a,b,c,d,e⟩
 show (a,(b,c,d,e))∈range N ×ˢ _↔a< N
 rw [mem_product,mem_range];simp
open scoped Classical in
lemma shellSum_dom5_bij {m:ℕ} (hm:2≤ m) (N:ℕ) (hN:N=65536)
   (mT mB mL mR:List ColMode)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   (cExtra:ℕ) (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,p.1< m-2∧p.2< m-2) :
   (∑ x∈(shellDom5 N mT mB mL mR).filter (fun x=>shellOk x.1 mT mB mL mR x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 cExtra),((stripWt mT x.2.1*stripWt mB x.2.2.1*stripWt mL x.2.2.2.1*stripWt mR x.2.2.2.2:ℕ):ℤ))=∑ g∈univ.filter (fun g:Fin (m+4)->Fin (m+4)->Bool=>intCoreSet g=S∧shellOk (maskOfGrid g) mT mB mL mR
       (castStrip hmT (stripT g)) (castStrip hmB (stripB g))
       (castStrip hmL (stripL g)) (castStrip hmR (stripR g)) cExtra),((stripWt mT (castStrip hmT (stripT g))*stripWt mB (castStrip hmB (stripB g))*stripWt mL (castStrip hmL (stripL g))*stripWt mR (castStrip hmR (stripR g)):ℕ):ℤ):=by
 classical
 refine sum_bij
   (fun (x:ShellT5 mT mB mL mR) _=>gridOfShell m hm x.1
     (castStrip hmT.symm x.2.1) (castStrip hmB.symm x.2.2.1)
     (castStrip hmL.symm x.2.2.2.1) (castStrip hmR.symm x.2.2.2.2) S) ?_ ?_ ?_ ?_
 . intro x hx
   simp only [mem_filter,mem_shellDom5,mem_univ,true_and] at hx ⊢
   obtain ⟨hTL,hTR,hBR,hBL⟩:=shellOk_corners hm hmT hmB hmL hmR hx.2
   have hrt:=gridOfShell_roundtrip hm (hN ▸ hx.1) _ _ _ _ S hS hTL hTR hBR hBL
   rw [hrt.1,hrt.2.1,hrt.2.2.1,hrt.2.2.2.1,hrt.2.2.2.2.1,hrt.2.2.2.2.2,castStrip_cancel hmT,castStrip_cancel hmB,castStrip_cancel hmL,castStrip_cancel hmR]
   exact ⟨rfl,hx.2⟩
 . intro x1 hx1 x2 hx2 heq
   simp only [mem_filter,mem_shellDom5] at hx1 hx2
   obtain ⟨h1TL,h1TR,h1BR,h1BL⟩:=shellOk_corners hm hmT hmB hmL hmR hx1.2
   obtain ⟨h2TL,h2TR,h2BR,h2BL⟩:=shellOk_corners hm hmT hmB hmL hmR hx2.2
   have hrt1:=gridOfShell_roundtrip hm (hN ▸ hx1.1) (castStrip hmT.symm x1.2.1) (castStrip hmB.symm x1.2.2.1)
     (castStrip hmL.symm x1.2.2.2.1) (castStrip hmR.symm x1.2.2.2.2) S hS h1TL h1TR h1BR h1BL
   have hrt2:=gridOfShell_roundtrip hm (hN ▸ hx2.1) (castStrip hmT.symm x2.2.1) (castStrip hmB.symm x2.2.2.1)
     (castStrip hmL.symm x2.2.2.2.1) (castStrip hmR.symm x2.2.2.2.2) S hS h2TL h2TR h2BR h2BL
   refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
   . rw [← hrt1.1,← hrt2.1,heq]
   . exact castStrip_symm_inj hmT (by rw [← hrt1.2.1,← hrt2.2.1,heq])
   . exact castStrip_symm_inj hmB (by rw [← hrt1.2.2.1,← hrt2.2.2.1,heq])
   . exact castStrip_symm_inj hmL (by rw [← hrt1.2.2.2.1,← hrt2.2.2.2.1,heq])
   . exact castStrip_symm_inj hmR (by rw [← hrt1.2.2.2.2.1,← hrt2.2.2.2.2.1,heq])
 . intro g hg
   simp only [mem_filter,mem_univ,true_and] at hg
   refine ⟨(maskOfGrid g,castStrip hmT (stripT g),castStrip hmB (stripB g),castStrip hmL (stripL g),castStrip hmR (stripR g)),?_,?_⟩
   . simp only [mem_filter,mem_shellDom5];exact ⟨hN.symm ▸ maskOfGrid_lt g,hg.2⟩
   . rw [castStrip_cancel' hmT,castStrip_cancel' hmB,castStrip_cancel' hmL,castStrip_cancel' hmR,← hg.1]
     exact gridOfShell_of_grid hm g
 . intro x hx
   simp only [mem_filter,mem_shellDom5] at hx
   obtain ⟨hTL,hTR,hBR,hBL⟩:=shellOk_corners hm hmT hmB hmL hmR hx.2
   have hrt:=gridOfShell_roundtrip hm (hN ▸ hx.1) (castStrip hmT.symm x.2.1) (castStrip hmB.symm x.2.2.1)
     (castStrip hmL.symm x.2.2.2.1) (castStrip hmR.symm x.2.2.2.2) S hS hTL hTR hBR hBL
   rw [hrt.2.1,hrt.2.2.1,hrt.2.2.2.1,hrt.2.2.2.2.1,castStrip_cancel hmT,castStrip_cancel hmB,castStrip_cancel hmL,castStrip_cancel hmR]
open scoped Classical in
lemma shellSum_eq_gridSum {m:ℕ} (hm:2≤ m)
   (hcm:(List.range 65536).filter isValidCornerMask=validCornerMasks)
   (mT mB mL mR:List ColMode)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   (cExtra:ℕ) (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,p.1< m-2∧p.2< m-2) :
   cornersFullSumFn (stripCount mT) (stripCount mB) (stripCount mL) (stripCount mR) cExtra=∑ g:Fin (m+4)->Fin (m+4)->Bool,if intCoreSet g=S∧shellOk (maskOfGrid g) mT mB mL mR
            (castStrip hmT (stripT g)) (castStrip hmB (stripB g))
            (castStrip hmL (stripL g)) (castStrip hmR (stripR g)) cExtra
       then ((stripWt mT (castStrip hmT (stripT g))*stripWt mB (castStrip hmB (stripB g))*stripWt mL (castStrip hmL (stripL g))*stripWt mR (castStrip hmR (stripR g)):ℕ):ℤ)
       else 0:=by
 classical
 rw [cornersFullSumFn_eq_sum_shellOk hcm mT mB mL mR cExtra]
 have hlhs:=sum_range_prod4 65536 (fun x:ShellT5 mT mB mL mR=>if shellOk x.1 mT mB mL mR x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 cExtra then
     ((stripWt mT x.2.1*stripWt mB x.2.2.1*stripWt mL x.2.2.2.1*stripWt mR x.2.2.2.2:ℕ):ℤ) else 0)
 change (∑ a∈range 65536,∑ b,∑ c,∑ d,∑ e,_)=_
 rw [hlhs]
 change (∑ x∈shellDom5 65536 mT mB mL mR,_)=_
 rw [← sum_filter,← sum_filter]
 exact shellSum_dom5_bij hm 65536 rfl mT mB mL mR hmT hmB hmL hmR cExtra S hS
def modesPlain (k:ℕ):List ColMode:=List.replicate k .plain
lemma modesPlain_len (k:ℕ):(modesPlain k).length=k:=List.length_replicate
lemma modesPlain_get (k:ℕ) (i:Fin (modesPlain k).length):(modesPlain k).get i=.plain:=by
 rw [List.get_eq_getElem];simp [modesPlain]
lemma modesMaxWt_replicate_ne (k:ℕ) (md:ColMode) (h:md≠.int2zReq) :
   modesMaxWt (List.replicate k md)=1:=by
 induction k with
 | zero=>rfl
 | succ k ih=>unfold modesMaxWt at ih ⊢;cases md <;> simp_all
lemma modesMaxWt_plain (k:ℕ):modesMaxWt (modesPlain k)=1:=modesMaxWt_replicate_ne k .plain (by decide)
lemma stripWt_eq_one_of_ne {modes:List ColMode} (h:∀ k:Fin modes.length,modes.get k≠.int2zReq)
   (s:Fin (modes.length+2)->Bool × Bool × Bool):stripWt modes s=1:=by
 unfold stripWt;refine prod_eq_one fun k _=>?_;have hk:=h k
 cases hmd:modes.get k <;> simp_all [colWt]
lemma stripWt_plain (k:ℕ) (s:Fin ((modesPlain k).length+2)->Bool × Bool × Bool) :
   stripWt (modesPlain k) s=1:=stripWt_eq_one_of_ne (fun i=>by rw [modesPlain_get];decide) s
lemma stripEC_plain {m:ℕ} (hm:2≤ m) (s:Fin m->Bool × Bool × Bool) :
   stripEC (modesPlain (m-2)) (castStrip (by rw [modesPlain_len];omega) s)=∑ k:Fin (m-2),(s ⟨k.val+1,by omega⟩).2.2.toNat:=by
 unfold stripEC castStrip;refine Fintype.sum_equiv (finCongr (modesPlain_len (m-2))) _ _ fun k=>?_;rw [modesPlain_get];rfl
lemma cGrid_pack4 {r3 r2 r1 r0:ℕ} (h3:r3< 16) (h2:r2< 16) (h1:r1< 16) (h0:r0< 16) :
   let mask:=16*(16*(16*r3+r2)+r1)+r0
   (cGrid mask 0 0,cGrid mask 0 1,cGrid mask 0 2,cGrid mask 0 3)=rowBits r0∧(cGrid mask 1 0,cGrid mask 1 1,cGrid mask 1 2,cGrid mask 1 3)=rowBits r1∧(cGrid mask 2 0,cGrid mask 2 1,cGrid mask 2 2,cGrid mask 2 3)=rowBits r2∧(cGrid mask 3 0,cGrid mask 3 1,cGrid mask 3 2,cGrid mask 3 3)=rowBits r3:=by
 have hb:∀ r< 16,rowBits r=(r % 2,r / 2 % 2,r / 4 % 2,r / 8 % 2):=by
   intro r hr;interval_cases r <;> rfl
 rw [hb r0 h0,hb r1 h1,hb r2 h2,hb r3 h3];unfold cGrid cBit;simp only [nat_add_eq,nat_mul_eq,nat_div_eq,nat_mod_eq,Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩⟩
lemma isValidCornerMask_pack4 {r3 r2 r1 r0:ℕ} (h3:r3< 16) (h2:r2< 16) (h1:r1< 16) (h0:r0< 16) :
   isValidCornerMask (16*(16*(16*r3+r2)+r1)+r0)=(okBot r3 r2&&okMid r3 r2 r1&&okTop r3 r2 r1 r0):=by
 have hc:=cGrid_pack4 h3 h2 h1 h0;dsimp only at hc;obtain ⟨e0,e1,e2,e3⟩:=hc;unfold isValidCornerMask cSum2 okBot okMid okTop rowSum2
 generalize rowBits r0=t0 at e0 ⊢
 generalize rowBits r1=t1 at e1 ⊢
 generalize rowBits r2=t2 at e2 ⊢
 generalize rowBits r3=t3 at e3 ⊢
 rcases t0 with ⟨a0,a1,a2,a3⟩;rcases t1 with ⟨b0,b1,b2,b3⟩;rcases t2 with ⟨c0,c1,c2,c3⟩;rcases t3 with ⟨d0,d1,d2,d3⟩;simp only [Prod.mk.injEq] at e0 e1 e2 e3;simp only [e0.1,e0.2.1,e0.2.2.1,e0.2.2.2,e1.1,e1.2.1,e1.2.2.1,e1.2.2.2,e2.1,e2.2.1,e2.2.2.1,e2.2.2.2,e3.1,e3.2.1,e3.2.2.1,e3.2.2.2];apply Bool.eq_iff_iff.mpr;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,nat_add_eq];constructor
 . rintro ⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩
   exact ⟨⟨⟨hC,hD⟩,by omega,by omega⟩,⟨⟨⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩⟩
 . rintro ⟨⟨⟨hC,hD⟩,_,_⟩,⟨⟨⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩⟩
   exact ⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩
lemma range_mul_16 (k:ℕ) :
   List.range (16*k)=(List.range k).flatMap fun q=>(List.range 16).map fun r=>16*q+r:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [Nat.mul_succ,List.range_add,ih,List.range_succ (n:=k),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
theorem test_corners_complete:((List.range 65536).filter isValidCornerMask)=validCornerMasks:=by
 rw [← chkValidMasks]
 have h65:List.range 65536=(List.range 16).flatMap fun r3=>(List.range 16).flatMap fun r2=>(List.range 16).flatMap fun r1=>(List.range 16).map fun r0=>16*(16*(16*r3+r2)+r1)+r0:=by
   rw [show 65536=16*4096 by rfl,range_mul_16,
       show 4096=16*256 by rfl,range_mul_16,
       show 256=16*16 by rfl,range_mul_16]
   simp only [List.flatMap_assoc,List.flatMap_map]
 rw [h65,List.filter_flatMap];unfold genValidMasks;refine List.flatMap_congr fun r3 hr3=>?_;rw [List.mem_range] at hr3;rw [List.filter_flatMap];refine List.flatMap_congr fun r2 hr2=>?_;rw [List.mem_range] at hr2
 by_cases hb:okBot r3 r2=true
 . rw [if_pos hb,List.filter_flatMap]
   refine List.flatMap_congr fun r1 hr1=>?_;rw [List.mem_range] at hr1
   by_cases hm:okMid r3 r2 r1=true
   . rw [if_pos hm,List.filter_map]
     exact congrArg (List.map fun r0=>16*(16*(16*r3+r2)+r1)+r0)
       (List.filter_congr fun r0 hr0=>by
         rw [List.mem_range] at hr0;simp only [Function.comp_def,isValidCornerMask_pack4 hr3 hr2 hr1 hr0,hb,hm,Bool.true_and])
   . have hmf:okMid r3 r2 r1=false:=Bool.eq_false_iff.mpr hm
     rw [if_neg hm,List.filter_map]
     suffices h:List.filter (isValidCornerMask ∘ fun r0=>16*(16*(16*r3+r2)+r1)+r0) (List.range 16)=[] by
       rw [h];rfl
     rw [List.filter_eq_nil_iff];intro r0 hr0;rw [List.mem_range] at hr0;simp [isValidCornerMask_pack4 hr3 hr2 hr1 hr0,hmf]
 . have hbf:okBot r3 r2=false:=Bool.eq_false_iff.mpr hb
   rw [if_neg hb,List.filter_flatMap]
   suffices h:∀ r1∈List.range 16,((List.range 16).map fun r0=>16*(16*(16*r3+r2)+r1)+r0).filter isValidCornerMask=[] by
     rw [List.flatMap_eq_nil_iff];exact h
   intro r1 hr1;rw [List.mem_range] at hr1;rw [List.filter_map]
   suffices h0:List.filter (isValidCornerMask ∘ fun r0=>16*(16*(16*r3+r2)+r1)+r0) (List.range 16)=[] by
     rw [h0];rfl
   rw [List.filter_eq_nil_iff];intro r0 hr0;rw [List.mem_range] at hr0;simp [isValidCornerMask_pack4 hr3 hr2 hr1 hr0,hbf]
def BlockSumsRectK {m:ℕ} (k:ℕ) (x:Fin (m+4)->Fin (m+4)->Bool):Prop:=∀ a b:Fin 3,(blockSet a b x).card=k
lemma blockSumsRectK_iff_blockSums {m k:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool) :
   BlockSumsRectK k x↔BlockSums (m+2) k (fun r c=>(x r c).toNat):=by
 have hsum_eq:∀ r c:ℕ,(∑ p∈univ.filter (fun p:Fin (m+4) × Fin (m+4)=>r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)),(x p.1 p.2).toNat)=(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)∧x p.1 p.2=true)).card:=by
   intro r c;rw [card_eq_sum_ones,sum_filter,sum_filter];refine sum_congr rfl fun p _=>?_
   by_cases hp:r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)
   . cases x p.1 p.2 <;> simp [hp]
   . have hnot:¬(r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)∧x p.1 p.2=true):=fun h=>hp ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
     rw [if_neg hp,if_neg hnot]
 constructor
 . intro h r c hr hc
   rw [hsum_eq];exact h ⟨r,by omega⟩ ⟨c,by omega⟩
 . intro h a b
   unfold blockSet;rw [← hsum_eq];exact h a.val b.val (by omega) (by omega)
open scoped Classical in
noncomputable def validCountK (m k s:ℕ) (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop):ℤ:=∑ g:Fin (m+4)->Fin (m+4)->Bool,if BlockSumsRectK k g∧NeighborRect g∧coreSum g≤ s∧P g then 1 else 0
lemma natCard_eq_validCountK {m k s:ℕ} (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop) :
   (Nat.card {x:Fin (m+4)->Fin (m+4)->Bool //
     BlockSums (m+2) k (fun r c=>(x r c).toNat)∧(∀ p:Fin (m+4) × Fin (m+4),∃ q,Adj p q∧x q.1 q.2=x p.1 p.2)∧(univ.filter fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧x p.1 p.2=true).card≤ s∧P x}:ℤ)=validCountK m k s P:=by
 classical
 rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum];unfold validCountK;refine sum_congr rfl fun g _=>?_;have hiff:(BlockSums (m+2) k (fun r c=>(g r c).toNat)∧(∀ p:Fin (m+4) × Fin (m+4),∃ q,Adj p q∧g q.1 q.2=g p.1 p.2)∧(univ.filter fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧g p.1 p.2=true).card≤ s∧P g)↔(BlockSumsRectK k g∧NeighborRect g∧coreSum g≤ s∧P g):=⟨fun ⟨hB,hN,hc,hP⟩=>⟨(blockSumsRectK_iff_blockSums g).mpr hB,hN,hc,hP⟩,fun ⟨hB,hN,hc,hP⟩=>⟨(blockSumsRectK_iff_blockSums g).mp hB,hN,hc,hP⟩⟩
 by_cases h:BlockSumsRectK k g∧NeighborRect g∧coreSum g≤ s∧P g
 . rw [if_pos (hiff.mpr h),if_pos h];rfl
 . rw [if_neg (mt hiff.mp h),if_neg h];rfl
lemma validRectK_block_iff {m k:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   BlockSumsRectK k g↔cSum2 (maskOfGrid g) 1 1+cSum2 (maskOfGrid g) 0 0=cSum2 (maskOfGrid g) 1 0+cSum2 (maskOfGrid g) 0 1∧cSum2 (maskOfGrid g) 1 2+cSum2 (maskOfGrid g) 0 0=cSum2 (maskOfGrid g) 1 0+cSum2 (maskOfGrid g) 0 2∧cSum2 (maskOfGrid g) 2 1+cSum2 (maskOfGrid g) 0 0=cSum2 (maskOfGrid g) 2 0+cSum2 (maskOfGrid g) 0 1∧cSum2 (maskOfGrid g) 2 2+cSum2 (maskOfGrid g) 0 0=cSum2 (maskOfGrid g) 2 0+cSum2 (maskOfGrid g) 0 2∧prefA0 (stripT g)+prefA1 (stripT g)+prefA0 (stripL g)+prefA1 (stripL g)+cSum2 (maskOfGrid g) 0 0+coreSum g=k∧prefA0 (stripT g)+cSum2 (maskOfGrid g) 0 0=prefA1 (stripB g)+cSum2 (maskOfGrid g) 1 0∧prefA1 (stripT g)+cSum2 (maskOfGrid g) 1 0=prefA0 (stripB g)+cSum2 (maskOfGrid g) 2 0∧prefA0 (stripL g)+cSum2 (maskOfGrid g) 0 0=prefA1 (stripR g)+cSum2 (maskOfGrid g) 0 1∧prefA1 (stripL g)+cSum2 (maskOfGrid g) 0 1=prefA0 (stripR g)+cSum2 (maskOfGrid g) 0 2:=by
 have hcard:=fun a b=>blockSet_card_eq hm g a b;unfold BlockSumsRectK;constructor
 . intro h
   have h00:=h 0 0;rw [hcard 0 0] at h00;have h01:=h 0 1;rw [hcard 0 1] at h01;have h02:=h 0 2;rw [hcard 0 2] at h02;have h10:=h 1 0;rw [hcard 1 0] at h10;have h11:=h 1 1;rw [hcard 1 1] at h11;have h12:=h 1 2;rw [hcard 1 2] at h12;have h20:=h 2 0;rw [hcard 2 0] at h20;have h21:=h 2 1;rw [hcard 2 1] at h21;have h22:=h 2 2;rw [hcard 2 2] at h22;simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h00 h01 h02 h10 h11 h12 h20 h21 h22;omega
 . rintro ⟨e11,e12,e21,e22,e00,et0,et1,el0,el1⟩ a b
   rw [hcard a b];rcases a with ⟨av,ha⟩;rcases b with ⟨bv,hb⟩;interval_cases av <;> interval_cases bv <;> simp only <;> omega
lemma no_isolated_interior_zero_le3 {m k:ℕ} (hm:2≤ m) (hk:k≤ 3)
   (x:Fin (m+4)->Fin (m+4)->Bool) (hB:BlockSumsRectK k x)
   (i j:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2)
   (hj1:1≤ j.val) (hj2:j.val≤ m+2) :
   ∃ q:Fin (m+4) × Fin (m+4),AdjRect (i,j) q∧x q.1 q.2=false:=by
 by_contra hall
 push Not at hall
 set pN:Fin (m+4) × Fin (m+4):=(⟨i.val-1,by omega⟩,j)
 set pS:Fin (m+4) × Fin (m+4):=(⟨i.val+1,by omega⟩,j)
 set pW:Fin (m+4) × Fin (m+4):=(i,⟨j.val-1,by omega⟩)
 set pE:Fin (m+4) × Fin (m+4):=(i,⟨j.val+1,by omega⟩)
 have hN:x pN.1 pN.2=true:=by
   have:=hall pN (Or.inr ⟨rfl,Or.inr (by show i.val-1+1=i.val;omega)⟩)
   cases h:x pN.1 pN.2 <;> simp_all
 have hS:x pS.1 pS.2=true:=by
   have:=hall pS (Or.inr ⟨rfl,Or.inl rfl⟩)
   cases h:x pS.1 pS.2 <;> simp_all
 have hW:x pW.1 pW.2=true:=by
   have:=hall pW (Or.inl ⟨rfl,Or.inr (by show j.val-1+1=j.val;omega)⟩)
   cases h:x pW.1 pW.2 <;> simp_all
 have hE:x pE.1 pE.2=true:=by
   have:=hall pE (Or.inl ⟨rfl,Or.inl rfl⟩)
   cases h:x pE.1 pE.2 <;> simp_all
 let a:Fin 3:=if i.val=1 then 0 else if i.val=m+2 then 2 else 1
 let b:Fin 3:=if j.val=1 then 0 else if j.val=m+2 then 2 else 1
 have ha_in:a.val≤ i.val-1∧i.val+1< a.val+(m+2):=by dsimp only [a];split_ifs <;> simp <;> omega
 have hb_in:b.val≤ j.val-1∧j.val+1< b.val+(m+2):=by dsimp only [b];split_ifs <;> simp <;> omega
 have h4card:({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4))).card=4:=by
   have h1:pN≠pS:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pS] at this;omega
   have h2:pN≠pW:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pW] at this;omega
   have h3:pN≠pE:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pE] at this;omega
   have h4:pS≠pW:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pS,pW] at this;omega
   have h5:pS≠pE:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pS,pE] at this;omega
   have h6:pW≠pE:=fun h=>by have:=congrArg (fun p=>p.2.val) h;dsimp [pW,pE] at this;omega
   simp [h1,h2,h3,h4,h5,h6]
 have h4sub:({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4)))⊆blockSet a b x:=by
   intro q hq;simp only [mem_insert,mem_singleton] at hq;simp only [blockSet,mem_filter,mem_univ,true_and];rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [pN,pS,pW,pE] <;>
     first | exact ⟨by omega,by omega,by omega,by omega,hN⟩ | exact ⟨by omega,by omega,by omega,by omega,hS⟩ | exact ⟨by omega,by omega,by omega,by omega,hW⟩ | exact ⟨by omega,by omega,by omega,by omega,hE⟩
 have hle:=card_le_card h4sub;rw [h4card,hB a b] at hle;omega
lemma validRectK_iff_shell_core {m k:ℕ} (hm:2≤ m) (hk:k≤ 3) (g:Fin (m+4)->Fin (m+4)->Bool) :
   (BlockSumsRectK k g∧NeighborRect g)↔gridShellBaseK hm k g∧(∀ t:Fin (m-2),(g ⟨2,by omega⟩ ⟨t.val+3,by omega⟩=true->g ⟨1,by omega⟩ ⟨t.val+3,by omega⟩=true∨g ⟨2,by omega⟩ ⟨t.val+2,by omega⟩=true∨g ⟨2,by omega⟩ ⟨t.val+4,by omega⟩=true∨g ⟨3,by omega⟩ ⟨t.val+3,by omega⟩=true)∧(g ⟨m+1,by omega⟩ ⟨t.val+3,by omega⟩=true->g ⟨m+2,by omega⟩ ⟨t.val+3,by omega⟩=true∨g ⟨m+1,by omega⟩ ⟨t.val+2,by omega⟩=true∨g ⟨m+1,by omega⟩ ⟨t.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨t.val+3,by omega⟩=true)∧(g ⟨t.val+3,by omega⟩ ⟨2,by omega⟩=true->g ⟨t.val+3,by omega⟩ ⟨1,by omega⟩=true∨g ⟨t.val+2,by omega⟩ ⟨2,by omega⟩=true∨g ⟨t.val+4,by omega⟩ ⟨2,by omega⟩=true∨g ⟨t.val+3,by omega⟩ ⟨3,by omega⟩=true)∧(g ⟨t.val+3,by omega⟩ ⟨m+1,by omega⟩=true->g ⟨t.val+3,by omega⟩ ⟨m+2,by omega⟩=true∨g ⟨t.val+2,by omega⟩ ⟨m+1,by omega⟩=true∨g ⟨t.val+4,by omega⟩ ⟨m+1,by omega⟩=true∨g ⟨t.val+3,by omega⟩ ⟨m,by omega⟩=true))∧(∀ p (hp:p∈intCoreSet g),∃ q,AdjRect (⟨p.1+3,by have:=(mem_intCoreSet.mp hp).1;omega⟩,⟨p.2+3,by have:=(mem_intCoreSet.mp hp).2.1;omega⟩) q∧g q.1 q.2=true):=by
 constructor
 . rintro ⟨hB,hN⟩
   have hbeq:=(validRectK_block_iff hm g).mp hB;have hvm:isValidCornerMask (maskOfGrid g)=true:=(validRect_validMask_iff g).mpr
     ⟨(validRect_c00_iff g).mp (hN _),(validRect_c03_iff g).mp (hN _),(validRect_c30_iff g).mp (hN _),(validRect_c33_iff g).mp (hN _),hbeq.1,hbeq.2.1,hbeq.2.2.1,hbeq.2.2.2.1⟩
   obtain ⟨h11,h12,h21,h22,hcc0,hcc1,hcc2,hcc3⟩:=validRect_mp_corners hm g hN;obtain ⟨hcbEdge,hint⟩:=validRect_mp_core hm g hN;exact ⟨⟨hvm,hbeq.2.2.2.2.1,hbeq.2.2.2.2.2.1,hbeq.2.2.2.2.2.2.1,hbeq.2.2.2.2.2.2.2.1,hbeq.2.2.2.2.2.2.2.2,validRect_mp_stripT hm g hN,validRect_mp_stripB hm g hN,validRect_mp_stripL hm g hN,validRect_mp_stripR hm g hN,h11,h12,h21,h22,hcc0,hcc1,hcc2,hcc3⟩,hcbEdge,hint⟩
 . rintro ⟨hbase,hcbEdge,hint⟩
   have houter:=validRect_mpr_outerK hm k g hbase;have htrue:=validRect_mpr_trueK hm k g hbase hcbEdge hint;obtain ⟨_,_,_,_,e11,e12,e21,e22⟩:=(validRect_validMask_iff g).mp hbase.1;have hB:BlockSumsRectK k g:=(validRectK_block_iff hm g).mpr ⟨e11,e12,e21,e22,hbase.2.1,hbase.2.2.1,hbase.2.2.2.1,hbase.2.2.2.2.1,hbase.2.2.2.2.2.1⟩;refine ⟨hB,fun p=>?_⟩
   by_cases hout:p.1.val=0∨p.1.val=m+3∨p.2.val=0∨p.2.val=m+3
   . exact houter p hout
   . cases hg:g p.1 p.2
     . exact no_isolated_interior_zero_le3 hm hk g hB p.1 p.2 (by omega) (by omega) (by omega) (by omega)
     . exact htrue p hg
lemma shellOk_of_gridK_iff {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool)
   (mT mB mL mR:List ColMode)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m) (cExtra:ℕ) (hcE:cExtra≤ 3)
   (hcore :
     (∀ k:Fin mT.length,modeCellOk (mT.get k) (g ⟨1,by omega⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨2,by omega⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,by omega⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin mB.length,modeCellOk (mB.get k) (g ⟨m+2,by omega⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,by omega⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,by omega⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin mL.length,modeCellOk (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,by omega⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,by omega⟩) (g ⟨k.val+2,by omega⟩ ⟨2,by omega⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,by omega⟩))->(∀ k:Fin mR.length,modeCellOk (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,by omega⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,by omega⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,by omega⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,by omega⟩))->coreSum g=(g ⟨2,by omega⟩ ⟨2,by omega⟩).toNat+(g ⟨2,by omega⟩ ⟨m+1,by omega⟩).toNat+(g ⟨m+1,by omega⟩ ⟨m+1,by omega⟩).toNat+(g ⟨m+1,by omega⟩ ⟨2,by omega⟩).toNat+stripEC mT (castStrip hmT (stripT g))+stripEC mB (castStrip hmB (stripB g))+stripEC mL (castStrip hmL (stripL g))+stripEC mR (castStrip hmR (stripR g))) :
   shellOk (maskOfGrid g) mT mB mL mR
     (castStrip hmT (stripT g)) (castStrip hmB (stripB g))
     (castStrip hmL (stripL g)) (castStrip hmR (stripR g)) cExtra↔(gridShellBaseK hm (5-cExtra) g∧coreSum g≤ 3-cExtra∧(∀ k:Fin mT.length,modeCellOk (mT.get k) (g ⟨1,by omega⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨2,by omega⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,by omega⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin mB.length,modeCellOk (mB.get k) (g ⟨m+2,by omega⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,by omega⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,by omega⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin mL.length,modeCellOk (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,by omega⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,by omega⟩) (g ⟨k.val+2,by omega⟩ ⟨2,by omega⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,by omega⟩))∧(∀ k:Fin mR.length,modeCellOk (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,by omega⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,by omega⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,by omega⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,by omega⟩))):=by
 set tc:=(g ⟨2,by omega⟩ ⟨2,by omega⟩).toNat+(g ⟨2,by omega⟩ ⟨m+1,by omega⟩).toNat+(g ⟨m+1,by omega⟩ ⟨m+1,by omega⟩).toNat+(g ⟨m+1,by omega⟩ ⟨2,by omega⟩).toNat+stripEC mT (castStrip hmT (stripT g))+stripEC mB (castStrip hmB (stripB g))+stripEC mL (castStrip hmL (stripL g))+stripEC mR (castStrip hmR (stripR g))
 unfold shellOk gridShellBaseK;simp only [prefA0_castStrip,prefA1_castStrip,stripCoreOk_castStrip hm];have hlastT:(⟨mT.length+1,by omega⟩:Fin (mT.length+2)).cast hmT=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hlastB:(⟨mB.length+1,by omega⟩:Fin (mB.length+2)).cast hmB=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hlastL:(⟨mL.length+1,by omega⟩:Fin (mL.length+2)).cast hmL=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hlastR:(⟨mR.length+1,by omega⟩:Fin (mR.length+2)).cast hmR=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hpenT:(⟨mT.length,by omega⟩:Fin (mT.length+2)).cast hmT=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hpenB:(⟨mB.length,by omega⟩:Fin (mB.length+2)).cast hmB=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hpenL:(⟨mL.length,by omega⟩:Fin (mL.length+2)).cast hmL=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hpenR:(⟨mR.length,by omega⟩:Fin (mR.length+2)).cast hmR=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have h0T:(⟨0,by omega⟩:Fin (mT.length+2)).cast hmT=⟨0,by omega⟩:=rfl;have h0B:(⟨0,by omega⟩:Fin (mB.length+2)).cast hmB=⟨0,by omega⟩:=rfl;have h0L:(⟨0,by omega⟩:Fin (mL.length+2)).cast hmL=⟨0,by omega⟩:=rfl;have h0R:(⟨0,by omega⟩:Fin (mR.length+2)).cast hmR=⟨0,by omega⟩:=rfl;have h1T:(⟨1,by omega⟩:Fin (mT.length+2)).cast hmT=⟨1,by omega⟩:=rfl;have h1B:(⟨1,by omega⟩:Fin (mB.length+2)).cast hmB=⟨1,by omega⟩:=rfl;have h1L:(⟨1,by omega⟩:Fin (mL.length+2)).cast hmL=⟨1,by omega⟩:=rfl;have h1R:(⟨1,by omega⟩:Fin (mR.length+2)).cast hmR=⟨1,by omega⟩:=rfl;simp only [castStrip,hlastT,hlastB,hlastL,hlastR,hpenT,hpenB,hpenL,hpenR,h0T,h0B,h0L,h0R,h1T,h1B,h1L,h1R];have hagreeTL:(stripT g ⟨0,by omega⟩).2.2=(stripL g ⟨0,by omega⟩).2.2:=rfl
 have hagreeTR:(stripT g ⟨m-1,by omega⟩).2.2=(stripR g ⟨0,by omega⟩).2.2:=by
   simp only [stripT,stripR];exact congrArg₂ g (Fin.ext rfl) (Fin.ext (by dsimp only;try omega))
 have hagreeBR:(stripB g ⟨m-1,by omega⟩).2.2=(stripR g ⟨m-1,by omega⟩).2.2:=by
   simp only [stripB,stripR];exact congrArg₂ g (Fin.ext (by dsimp only;try omega)) (Fin.ext (by dsimp only;try omega))
 have hagreeBL:(stripB g ⟨0,by omega⟩).2.2=(stripL g ⟨m-1,by omega⟩).2.2:=by
   simp only [stripB,stripL];exact congrArg₂ g (Fin.ext (by dsimp only;try omega)) (Fin.ext rfl)
 have htc_eq:(stripT g ⟨0,by omega⟩).2.2.toNat+(stripT g ⟨m-1,by omega⟩).2.2.toNat+(stripB g ⟨m-1,by omega⟩).2.2.toNat+(stripB g ⟨0,by omega⟩).2.2.toNat+stripEC mT (castStrip hmT (stripT g))+stripEC mB (castStrip hmB (stripB g))+stripEC mL (castStrip hmL (stripL g))+stripEC mR (castStrip hmR (stripR g))=tc:=by
   dsimp only [tc,stripT,stripB];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,by omega⟩:=Fin.ext (by dsimp only;try omega);rw [hm1]
 have hmdT:(∀ k:Fin mT.length,modeCellOk (mT.get k) (stripT g ⟨k.val+1,by omega⟩).2.1
     (stripT g ⟨k.val+1,by omega⟩).2.2 (stripT g ⟨k.val,by omega⟩).2.2 (stripT g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mT.length,modeCellOk (mT.get k) (g ⟨1,by omega⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨2,by omega⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,by omega⟩ ⟨k.val+4,by omega⟩)):=Iff.rfl
 have hmdB:(∀ k:Fin mB.length,modeCellOk (mB.get k) (stripB g ⟨k.val+1,by omega⟩).2.1
     (stripB g ⟨k.val+1,by omega⟩).2.2 (stripB g ⟨k.val,by omega⟩).2.2 (stripB g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mB.length,modeCellOk (mB.get k) (g ⟨m+2,by omega⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,by omega⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,by omega⟩ ⟨k.val+4,by omega⟩)):=Iff.rfl
 have hmdL:(∀ k:Fin mL.length,modeCellOk (mL.get k) (stripL g ⟨k.val+1,by omega⟩).2.1
     (stripL g ⟨k.val+1,by omega⟩).2.2 (stripL g ⟨k.val,by omega⟩).2.2 (stripL g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mL.length,modeCellOk (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,by omega⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,by omega⟩) (g ⟨k.val+2,by omega⟩ ⟨2,by omega⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,by omega⟩)):=Iff.rfl
 have hmdR:(∀ k:Fin mR.length,modeCellOk (mR.get k) (stripR g ⟨k.val+1,by omega⟩).2.1
     (stripR g ⟨k.val+1,by omega⟩).2.2 (stripR g ⟨k.val,by omega⟩).2.2 (stripR g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mR.length,modeCellOk (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,by omega⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,by omega⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,by omega⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,by omega⟩)):=Iff.rfl
 simp only [htc_eq];simp only [hagreeTL,hagreeTR,hagreeBR,hagreeBL,true_and,hmdT,hmdB,hmdL,hmdR];constructor
 . rintro ⟨h1,h2,h3,h4,h5,h6,h7,⟨h8a,h8b⟩,⟨h9a,h9b⟩,⟨h10a,h10b⟩,⟨h11a,h11b⟩,h12,h13,h14,h15,h16,h17,h18,h19⟩
   have hc:=hcore h8b h9b h10b h11b;refine ⟨⟨h1,by omega,h4,h5,h6,h7,h8a,h9a,h10a,h11a,h12,h13,h14,h15,h16,h17,h18,h19⟩,by omega,h8b,h9b,h10b,h11b⟩
 . rintro ⟨⟨h1,h2,h4,h5,h6,h7,h8a,h9a,h10a,h11a,h12,h13,h14,h15,h16,h17,h18,h19⟩,hle,h8b,h9b,h10b,h11b⟩
   have hc:=hcore h8b h9b h10b h11b;refine ⟨h1,by omega,by omega,h4,h5,h6,h7,⟨h8a,h8b⟩,⟨h9a,h9b⟩,⟨h10a,h10b⟩,⟨h11a,h11b⟩,h12,h13,h14,h15,h16,h17,h18,h19⟩
lemma stepN_add (j k:ℕ) (a:AllState):stepN k (stepN j a)=stepN (j+k) a:=by
 induction j generalizing a with
 | zero=>simp [stepN]
 | succ j ih=>
     rw [show j+1+k=j+k+1 by omega];exact ih (stepAll a)
lemma intCoreEmpty_iff_forall {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   intCoreSet g=∅↔∀ r c:Fin (m+4),3≤ r.val->r.val< m+1->3≤ c.val->c.val< m+1->g r c=false:=by
 constructor
 . intro hemp r c hr1 hr2 hc1 hc2
   cases hg:g r c with
   | false=>rfl
   | true=>
       exfalso;have hmem:(r.val-3,c.val-3)∈intCoreSet g:=mem_intCoreSet.mpr
         ⟨by omega,by omega,by omega,by omega,by convert hg using 2 <;> (ext;dsimp only;omega)⟩
       rw [hemp] at hmem;exact notMem_empty _ hmem
 . intro hall;ext ⟨r,c⟩;simp only [mem_intCoreSet,notMem_empty,iff_false]
   rintro ⟨hr,hc,h1,h2,hgt⟩;have hf:=hall ⟨r+3,h1⟩ ⟨c+3,h2⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega);rw [hf] at hgt;cases hgt
lemma validCountK_plain_eq {m cE:ℕ} (hm:4≤ m) (hcE2:2≤ cE) (hcE3:cE≤ 3)
   (hcm:(List.range 65536).filter isValidCornerMask=validCornerMasks) :
   validCountK m (5-cE) (3-cE) (fun g=>intCoreSet g=∅)=cornersFullSumFn (stripCount (modesPlain (m-2))) (stripCount (modesPlain (m-2)))
       (stripCount (modesPlain (m-2))) (stripCount (modesPlain (m-2))) cE:=by
 classical
 have hlen:(modesPlain (m-2)).length+2=m:=by rw [modesPlain_len];omega
 rw [shellSum_eq_gridSum (by omega) hcm _ _ _ _ hlen hlen hlen hlen cE ∅ (fun p hp=>by simp at hp)];unfold validCountK;refine sum_congr rfl fun g _=>?_;simp only [stripWt_plain,mul_one,Nat.cast_one]
 by_cases hemp:intCoreSet g=∅
 . have hcore:coreSum g=(g ⟨2,by omega⟩ ⟨2,by omega⟩).toNat+(g ⟨2,by omega⟩ ⟨m+1,by omega⟩).toNat+(g ⟨m+1,by omega⟩ ⟨m+1,by omega⟩).toNat+(g ⟨m+1,by omega⟩ ⟨2,by omega⟩).toNat+stripEC (modesPlain (m-2)) (castStrip hlen (stripT g))+stripEC (modesPlain (m-2)) (castStrip hlen (stripB g))+stripEC (modesPlain (m-2)) (castStrip hlen (stripL g))+stripEC (modesPlain (m-2)) (castStrip hlen (stripR g)):=by
     rw [coreSum_eq_border_add_int (by omega) g,hemp,card_empty,add_zero];rw [stripEC_plain (by omega),stripEC_plain (by omega),stripEC_plain (by omega),stripEC_plain (by omega)];rfl
   have hiff:(BlockSumsRectK (5-cE) g∧NeighborRect g∧coreSum g≤ 3-cE∧intCoreSet g=∅)↔(intCoreSet g=∅∧shellOk (maskOfGrid g) (modesPlain (m-2)) (modesPlain (m-2))
         (modesPlain (m-2)) (modesPlain (m-2)) (castStrip hlen (stripT g))
         (castStrip hlen (stripB g)) (castStrip hlen (stripL g)) (castStrip hlen (stripR g)) cE):=by
     rw [shellOk_of_gridK_iff (by omega) g _ _ _ _ hlen hlen hlen hlen cE hcE3 (fun _ _ _ _=>hcore)];rw [← and_assoc,validRectK_iff_shell_core (by omega) (by omega) g];have hno_int:=(intCoreEmpty_iff_forall g).mp hemp;simp only [hemp,true_and,and_true,notMem_empty,IsEmpty.forall_iff,modesPlain_get,modeCellOk];constructor
     . rintro ⟨⟨hbase,hcb,_⟩,hcle⟩
       refine ⟨hbase,hcle,?_,?_,?_,?_⟩
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=modesPlain_len (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=hno_int ⟨3,by omega⟩ ⟨k.val+3,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega);simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=modesPlain_len (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=hno_int ⟨m,by omega⟩ ⟨k.val+3,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega);simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=modesPlain_len (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=hno_int ⟨k.val+3,by omega⟩ ⟨3,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega);simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=modesPlain_len (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.2 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=hno_int ⟨k.val+3,by omega⟩ ⟨m,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega);simp [this] at d
     . rintro ⟨hbase,hcle,hT,hB,hL,hR⟩
       refine ⟨⟨hbase,fun k=>?_,fun _=>trivial⟩,hcle⟩;have hk:k.val< (modesPlain (m-2)).length:=by rw [modesPlain_len];exact k.isLt
       exact ⟨fun h=>by rcases hT ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hB ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hL ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hR ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c))⟩
   by_cases h:BlockSumsRectK (5-cE) g∧NeighborRect g∧coreSum g≤ 3-cE∧intCoreSet g=∅
   . rw [if_pos h,if_pos (hiff.mp h)]
   . rw [if_neg h,if_neg (mt hiff.mpr h)]
 . rw [if_neg (fun h=>hemp h.2.2.2),if_neg (fun h=>hemp h.1)]
lemma validCountK_c3_true {m:ℕ} (hm:4≤ m)
   (hcm:(List.range 65536).filter isValidCornerMask=validCornerMasks) :
   validCountK m 2 0 (fun _=>True)=cornersFullSumFn (stripCount (modesPlain (m-2))) (stripCount (modesPlain (m-2)))
       (stripCount (modesPlain (m-2))) (stripCount (modesPlain (m-2))) 3:=by
 have hcongr:validCountK m 2 0 (fun _=>True)=validCountK m 2 0 (fun g=>intCoreSet g=∅):=by
   classical
   unfold validCountK;refine sum_congr rfl fun g _=>?_
   have hiff:(BlockSumsRectK 2 g∧NeighborRect g∧coreSum g≤ 0∧True)↔(BlockSumsRectK 2 g∧NeighborRect g∧coreSum g≤ 0∧intCoreSet g=∅):=by
     constructor
     . rintro ⟨hB,hN,hc0,_⟩
       have hcs:=coreSum_eq_border_add_int (by omega) g;exact ⟨hB,hN,hc0,card_eq_zero.mp (by omega)⟩
     . rintro ⟨hB,hN,hc0,_⟩;exact ⟨hB,hN,hc0,trivial⟩
   by_cases h:BlockSumsRectK 2 g∧NeighborRect g∧coreSum g≤ 0∧intCoreSet g=∅
   . rw [if_pos (hiff.mpr h),if_pos h]
   . rw [if_neg (mt hiff.mp h),if_neg h]
 rw [hcongr];exact validCountK_plain_eq (cE:=3) hm (by omega) (by omega) hcm
lemma evalK2a3_eq_of_spec (m:ℕ) (hm4:4≤ m) (tp:UnpFull)
   (FP:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (hNzP:UnpFullNzValid tp) (hpal:isPalindromicFull tp=true)
   (htmP:∀ cE,2≤ cE->cE≤ 3->TableMatches tp FP cE) :
   (2*(m-2:ℤ)*(m-3))*cornersFullSumFn FP FP FP FP 2+(2*(m-2:ℤ)*(m-4)+4*(m-3:ℤ) ^ 2)*cornersFullSumFn FP FP FP FP 3=(2*Int.ofNat (m-2)*Int.ofNat (m-3))*combine4C2 cornersD4C2 tp tp tp tp+(2*Int.ofNat (m-2)*Int.ofNat (m-4)+4*Int.ofNat (m-3)*Int.ofNat (m-3))*combine4K3 cornersD4C3 tp:=by
 have hpalP:=isPalindromicFull_spec hpal;rw [combine4C2_d4_eq tp hNzP hpalP,combine4K3_d4_eq tp hpalP,cornersFullSum_eq_fn tp tp tp tp _ _ _ _ 2 (by omega) (htmP 2 (by omega) (by omega)) (htmP 2 (by omega) (by omega)) (htmP 2 (by omega) (by omega)) (htmP 2 (by omega) (by omega)),cornersFullSum_eq_fn tp tp tp tp _ _ _ _ 3 (by omega) (htmP 3 (by omega) (by omega)) (htmP 3 (by omega) (by omega)) (htmP 3 (by omega) (by omega)) (htmP 3 (by omega) (by omega))];have h2:((m-2:ℕ):ℤ)=(m:ℤ)-2:=by omega
 have h3:((m-3:ℕ):ℤ)=(m:ℤ)-3:=by omega
 have h4:((m-4:ℕ):ℤ)=(m:ℤ)-4:=by omega
 have hc1:(2*(m-2:ℤ)*(m-3))=2*Int.ofNat (m-2)*Int.ofNat (m-3):=by
   simp only [Int.ofNat_eq_natCast,h2,h3]
 have hc2:(2*(m-2:ℤ)*(m-4)+4*(m-3:ℤ) ^ 2)=2*Int.ofNat (m-2)*Int.ofNat (m-4)+4*Int.ofNat (m-3)*Int.ofNat (m-3):=by
   simp only [Int.ofNat_eq_natCast,h2,h3,h4];ring
 rw [hc1,hc2]
lemma validCount_k2a3_m4_to_15_aux {m:ℕ} (hm4:4≤ m) (hm15:m≤ 15)
   (hcm:(List.range 65536).filter isValidCornerMask=validCornerMasks)
   (a:AllState) (hspec:∀ brL crL,rowStateSpec brL crL (m-2) (allStateGet a brL crL))
   (hpal:(evalK2a3 m a).2=true) :
   (2*(m-2:ℤ)*(m-3))*validCountK m 3 1 (fun g=>intCoreSet g=∅)+(2*(m-2:ℤ)*(m-4)+4*(m-3:ℤ) ^ 2)*validCountK m 2 0 (fun _=>True)=(evalK2a3 m a).1:=by
 rw [validCountK_plain_eq (cE:=2) hm4 (by omega) (by omega) hcm,validCountK_c3_true hm4 hcm];have hm_pow:∀ {d:ℕ} (k:ℕ),k≤ d->m ^ k≤ 15 ^ d:=fun {d} k hk=>
   calc m ^ k≤ 15 ^ k:=Nat.pow_le_pow_left hm15 k
     _≤ 15 ^ d:=Nat.pow_le_pow_right (by omega) hk
 have htmP:∀ cE,2≤ cE->cE≤ 3->TableMatches (buildUnpFull4 a (fun r=>finishFull7 r.vp)) (stripCount (modesPlain (m-2))) cE:=by
   intro cE hcE2 hcE3 brL brR crL crR a0 a1 ec ha hec _;refine buildUnpFull4_spec a (fun r=>finishFull7 r.vp) (stripCount (modesPlain (m-2)))
     (fun brL' brR' crL' crR'=>?_) (fun brL' brR' crL' crR' x y z hxyz=>?_)
     brL brR crL crR (by omega) (by omega)
   . rw [hspec brL' crL',finishFull7_arr3Get]
     exact congrArg encodeLvl6 (funext fun x=>funext fun y=>funext fun z=>semFinish_semSteps_eq_stripCount brL' brR' crL' crR' (modesPlain (m-2)) x y z)
   . rw [← semFinish_semSteps_eq_stripCount]
     calc semFinish (semSteps (modesPlain (m-2)) (semInit brL' crL')) brR' crR' x y z
        ≤ modesMaxWt (modesPlain (m-2))*((modesPlain (m-2)).length+2) ^ (x+y+z):=semFinish_semSteps_le ..
       _=1*m ^ (x+y+z):=by rw [modesMaxWt_plain,modesPlain_len,show m-2+2=m by omega]
       _≤ 1*15 ^ 3:=Nat.mul_le_mul_left 1 (hm_pow _ hxyz)
       _< B1:=by decide
 dsimp only [evalK2a3] at hpal ⊢;exact evalK2a3_eq_of_spec m hm4
   (buildUnpFull4 a (fun r=>finishFull7 r.vp))
   (stripCount (modesPlain (m-2)))
   (buildUnpFull4_nzValid a _) hpal htmP
lemma evalSweepK2a3_get (m k n:ℕ) (a:AllState) (hk:k< n) :
   (evalSweepK2a3 m n a)[k]?=some (evalK2a3 (m+k) (stepN k a)):=by
 induction n generalizing m k a with
 | zero=>omega
 | succ n ih=>
   cases k with
   | zero=>simp [evalSweepK2a3,stepN]
   | succ k=>
     have h:=ih (m+1) k (stepAll a) (by omega);rw [show m+1+k=m+(k+1) by omega] at h;simpa [evalSweepK2a3,stepN] using h
lemma validCount_k2a3_of_sweep {m0 j k n m:ℕ} {xs:List (ℤ × Bool)} {v:ℤ}
   (hm4:4≤ m) (hm15:m≤ 15) (hk:k< n) (hm:m0+k=m) (hs:j+k=m-3)
   (hsweep:evalSweepK2a3 m0 n (stepN j initAll)=xs) (hget:xs[k]?=some (v,true)) :
   (2*(m-2:ℤ)*(m-3))*validCountK m 3 1 (fun g=>intCoreSet g=∅)+(2*(m-2:ℤ)*(m-4)+4*(m-3:ℤ) ^ 2)*validCountK m 2 0 (fun _=>True)=v:=by
 have he:evalK2a3 m (stepN (m-3) initAll)=(v,true):=by
   rw [← hs,← hm];have h1:=evalSweepK2a3_get m0 k n (stepN j initAll) hk;rw [hsweep,hget,stepN_add] at h1;exact (Option.some.inj h1).symm
 have h1:=validCount_k2a3_m4_to_15_aux hm4 hm15 test_corners_complete (stepN (m-3) initAll)
   (fun brL crL=>by have h:=stepN_initAll_spec (m-3) brL crL;rwa [show m-3+1=m-2 by omega] at h)
   (congrArg Prod.snd he)
 rw [h1,he]
private theorem solution_aux:OMA.R_oeis_a146126_R2_H4_R1.H1:=by
 intro i;dsimp only;rw [natCard_eq_validCountK,natCard_eq_validCountK]
 have hred:validCountK (i.val+4) 3 1 (fun x=>∀ r c:Fin (i.val+4+4),3≤ r.val->r.val< i.val+4+1->3≤ c.val->c.val< i.val+4+1->x r c=false)=validCountK (i.val+4) 3 1 (fun g=>intCoreSet g=∅):=by
   classical
   unfold validCountK;refine sum_congr rfl fun g _=>?_
   by_cases h:BlockSumsRectK 3 g∧NeighborRect g∧coreSum g≤ 1∧intCoreSet g=∅
   . rw [if_pos ⟨h.1,h.2.1,h.2.2.1,(intCoreEmpty_iff_forall g).mp h.2.2.2⟩,if_pos h]
   . rw [if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,(intCoreEmpty_iff_forall g).mpr hx.2.2.2⟩),if_neg h]
 rw [hred]
 fin_cases i
 . exact validCount_k2a3_of_sweep (m0:=4) (j:=1) (k:=0) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m4to6 rfl
 . exact validCount_k2a3_of_sweep (m0:=4) (j:=1) (k:=1) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m4to6 rfl
 . exact validCount_k2a3_of_sweep (m0:=4) (j:=1) (k:=2) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m4to6 rfl
 . exact validCount_k2a3_of_sweep (m0:=7) (j:=4) (k:=0) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m7to9 rfl
 . exact validCount_k2a3_of_sweep (m0:=7) (j:=4) (k:=1) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m7to9 rfl
 . exact validCount_k2a3_of_sweep (m0:=7) (j:=4) (k:=2) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m7to9 rfl
 . exact validCount_k2a3_of_sweep (m0:=10) (j:=7) (k:=0) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m10to12 rfl
 . exact validCount_k2a3_of_sweep (m0:=10) (j:=7) (k:=1) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m10to12 rfl
 . exact validCount_k2a3_of_sweep (m0:=10) (j:=7) (k:=2) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m10to12 rfl
 . exact validCount_k2a3_of_sweep (m0:=13) (j:=10) (k:=0) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m13to15 rfl
 . exact validCount_k2a3_of_sweep (m0:=13) (j:=10) (k:=1) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m13to15 rfl
 . exact validCount_k2a3_of_sweep (m0:=13) (j:=10) (k:=2) (by omega) (by omega) (by omega) rfl rfl test_k2a3_m13to15 rfl
end OMA.P_oeis_a146126_R2_H4_R1_H1
theorem OMA.solution : OMA.R_oeis_a146126_R2_H4_R1.H1 := OMA.P_oeis_a146126_R2_H4_R1_H1.solution_aux
