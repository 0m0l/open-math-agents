import OMAReductions.R_oeis_a146126_R2_H3_R1

/-!
# Proof of `oeis-a146126.R2.H3.R1.H1` for OEIS A146126

Proves the exact `m = 2, 3` counts via verified transfer-matrix DP and
4-corner inclusion-exclusion.
-/

namespace OMA.P_oeis_a146126_R2_H3_R1_H1
open OMA.S_oeis_a146126 Finset
def B1:Nat:=1048576
def B6:Nat:=1329227995784915872903807060280344576
def B7:Nat:=1393796574908163946345982392040522594123776
structure bd where (l0 l1 l2 l3 l4 l5:Nat)
def bd.zero:bd:=⟨0,0,0,0,0,0⟩
def bd.add (a b:bd):bd:=⟨Nat.add a.l0 b.l0,Nat.add a.l1 b.l1,Nat.add a.l2 b.l2,Nat.add a.l3 b.l3,Nat.add a.l4 b.l4,Nat.add a.l5 b.l5⟩
def bd.scale (c:Nat) (a:bd):bd:=⟨Nat.mul c a.l0,Nat.mul c a.l1,Nat.mul c a.l2,Nat.mul c a.l3,Nat.mul c a.l4,Nat.mul c a.l5⟩
def bd.isZero (v:bd):Bool:=Nat.beq (Nat.add (Nat.add (Nat.add v.l0 v.l1) (Nat.add v.l2 v.l3)) (Nat.add v.l4 v.l5)) 0
def bd.sh0_1 (a:bd):bd:=⟨Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1,Nat.mul a.l4 B1,Nat.mul a.l5 B1⟩
def bd.sh0_2 (a:bd):bd:=⟨Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6,Nat.mul a.l4 B6,Nat.mul a.l5 B6⟩
def bd.sh0_3 (a:bd):bd:=⟨Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7,Nat.mul a.l4 B7,Nat.mul a.l5 B7⟩
def bd.sh1_0 (a:bd):bd:=⟨0,a.l0,a.l1,a.l2,a.l3,a.l4⟩
def bd.sh1_1 (a:bd):bd:=⟨0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1,Nat.mul a.l4 B1⟩
def bd.sh1_2 (a:bd):bd:=⟨0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6,Nat.mul a.l4 B6⟩
def bd.sh1_3 (a:bd):bd:=⟨0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7,Nat.mul a.l4 B7⟩
def bd.sh2_0 (a:bd):bd:=⟨0,0,a.l0,a.l1,a.l2,a.l3⟩
def bd.sh2_1 (a:bd):bd:=⟨0,0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1⟩
def bd.sh2_2 (a:bd):bd:=⟨0,0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6⟩
def bd.sh2_3 (a:bd):bd:=⟨0,0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7⟩
def bd.sh3_0 (a:bd):bd:=⟨0,0,0,a.l0,a.l1,a.l2⟩
def bd.sh3_1 (a:bd):bd:=⟨0,0,0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1⟩
def bd.sh3_2 (a:bd):bd:=⟨0,0,0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6⟩
def bd.sh3_3 (a:bd):bd:=⟨0,0,0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7⟩
abbrev lA:=bd.add
abbrev lS:=bd.scale
abbrev lZ:=bd.zero
abbrev kR:=bd.sh1_0
abbrev er:=bd.sh1_1
abbrev ev:=bd.sh1_2
abbrev j6:=bd.sh2_1
abbrev jq:=bd.sh2_2
abbrev iK:=bd.sh2_3
abbrev mh:=bd.sh3_3
abbrev nA:=Nat.add
abbrev nM:=Nat.mul
structure ej where (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16:bd)
def ej.zero:ej:=⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ⟩
structure lc (α:Type) where (x0 x1 x2:α)
structure kQ (α:Type) where (x0 x1 x2 x3 x4 x5:α)
def kQ.get {α:Type} (a:kQ α):Nat->α | 0=>a.x0 | 1=>a.x1 | 2=>a.x2 | 3=>a.x3 | 4=>a.x4 | _=>a.x5
structure gX (α:Type) where (x0 x1 x2 x3 x4 x5 x6:α)
def gX.get {α:Type} (a:gX α):Nat->α | 0=>a.x0 | 1=>a.x1 | 2=>a.x2 | 3=>a.x3 | 4=>a.x4 | 5=>a.x5 | _=>a.x6
structure cu (α:Type) where (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:α)
def cu.getA {α:Type} (a:cu α) (a0 a1:Nat):α:=match a0,a1 with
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
structure bD where (c0 c1 c2 c3:Nat)
def bD.zero:bD:=⟨0,0,0,0⟩
def bD.beq (a b:bD):Bool:=Nat.beq a.c0 b.c0&&Nat.beq a.c1 b.c1&&Nat.beq a.c2 b.c2&&Nat.beq a.c3 b.c3
def bD.sum4 (p:bD):Nat:=Nat.add (Nat.add p.c0 p.c1) (Nat.add p.c2 p.c3)
def cu.zeroPoly:cu bD:=⟨bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero⟩
structure bz where
 nz:Bool
 (m00 m01 m02 m10 m11 m12 m20 m21 m22:bD)
def bz.zero:bz:=⟨false,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero,bD.zero⟩
def bo (a00 a01 a02 a10 a11 a12 a20 a21 a22:bD):bz:=⟨!(Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add a00.sum4 a01.sum4) a02.sum4) a10.sum4) a11.sum4) a12.sum4) a20.sum4) a21.sum4) a22.sum4) 0),a00,a01,a02,a10,a11,a12,a20,a21,a22⟩
def bz.beqTrans (a b:bz):Bool:=a.m00.beq b.m00&&a.m01.beq b.m10&&a.m02.beq b.m20&&a.m10.beq b.m01&&a.m11.beq b.m11&&a.m12.beq b.m21&&a.m20.beq b.m02&&a.m21.beq b.m12&&a.m22.beq b.m22
def cu.zeroMat3:cu bz:=⟨bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero,bz.zero⟩
def cu.beqTransMat3 (a b:cu bz):Bool:=a.x0.beqTrans b.x0&&a.x1.beqTrans b.x1&&a.x2.beqTrans b.x2&&a.x3.beqTrans b.x3&&a.x4.beqTrans b.x4&&a.x5.beqTrans b.x5&&a.x6.beqTrans b.x6&&a.x7.beqTrans b.x7&&a.x8.beqTrans b.x8&&a.x9.beqTrans b.x9&&a.x10.beqTrans b.x10&&a.x11.beqTrans b.x11&&a.x12.beqTrans b.x12&&a.x13.beqTrans b.x13&&a.x14.beqTrans b.x14&&a.x15.beqTrans b.x15&&a.x16.beqTrans b.x16&&a.x17.beqTrans b.x17&&a.x18.beqTrans b.x18&&a.x19.beqTrans b.x19&&a.x20.beqTrans b.x20
def fC (r:Nat):Nat × Nat:=if Nat.beq r 0 then (0,0) else (Nat.mod r B1,Nat.div r B1)
def gh (r:Nat):Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0) else let t:=Nat.div r B1;(Nat.mod r B1,Nat.mod t B1,Nat.div t B1)
def gM (r:Nat):Nat × Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0,0) else let t1:=Nat.div r B1;let t2:=Nat.div t1 B1;(Nat.mod r B1,Nat.mod t1 B1,Nat.mod t2 B1,Nat.div t2 B1)
def iR (r:Nat):Nat × Nat × Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0,0,0) else let t1:=Nat.div r B1;let t2:=Nat.div t1 B1;let t3:=Nat.div t2 B1;(Nat.mod r B1,Nat.mod t1 B1,Nat.mod t2 B1,Nat.mod t3 B1,Nat.div t3 B1)
def jQ (r:Nat):Nat × Nat × Nat × Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0,0,0,0) else let t1:=Nat.div r B1;let t2:=Nat.div t1 B1;let t3:=Nat.div t2 B1;let t4:=Nat.div t3 B1;(Nat.mod r B1,Nat.mod t1 B1,Nat.mod t2 B1,Nat.mod t3 B1,Nat.mod t4 B1,Nat.div t4 B1)
def lk (x:Nat):Nat × Nat × Nat:=if Nat.beq x 0 then (0,0,0) else let r0:=fC (Nat.mod x B6);(r0.1,r0.2,Nat.div x B6)
def ll (x:Nat):kQ Nat:=if Nat.beq x 0 then ⟨0,0,0,0,0,0⟩ else let r0:=gh (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then ⟨r0.1,r0.2.1,r0.2.2,0,0,0⟩ else let r1:=fC (Nat.mod q1 B6);⟨r0.1,r0.2.1,r0.2.2,r1.1,r1.2,Nat.div q1 B6⟩
def lm (x:Nat):(Nat × Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat) × Nat:=if Nat.beq x 0 then ((0,0,0,0),(0,0,0),(0,0),0) else let r0:=gM (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then (r0,(0,0,0),(0,0),0) else let r1:=gh (Nat.mod q1 B6);let q2:=Nat.div q1 B6;if Nat.beq q2 0 then (r0,r1,(0,0),0) else let r2:=fC (Nat.mod q2 B6);(r0,r1,r2,Nat.div q2 B6)
def ln (x:Nat):(Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat) × Nat:=if Nat.beq x 0 then ((0,0,0,0,0),(0,0,0,0),(0,0,0),(0,0),0) else let r0:=iR (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then (r0,(0,0,0,0),(0,0,0),(0,0),0) else let r1:=gM (Nat.mod q1 B6);let q2:=Nat.div q1 B6;if Nat.beq q2 0 then (r0,r1,(0,0,0),(0,0),0) else let r2:=gh (Nat.mod q2 B6);let q3:=Nat.div q2 B6;if Nat.beq q3 0 then (r0,r1,r2,(0,0),0) else let r3:=fC (Nat.mod q3 B6);(r0,r1,r2,r3,Nat.div q3 B6)
def lo (x:Nat):(Nat × Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat) × Nat:=if Nat.beq x 0 then ((0,0,0,0,0,0),(0,0,0,0,0),(0,0,0,0),(0,0,0),(0,0),0) else let r0:=jQ (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then (r0,(0,0,0,0,0),(0,0,0,0),(0,0,0),(0,0),0) else let r1:=iR (Nat.mod q1 B6);let q2:=Nat.div q1 B6;if Nat.beq q2 0 then (r0,r1,(0,0,0,0),(0,0,0),(0,0),0) else let r2:=gM (Nat.mod q2 B6);let q3:=Nat.div q2 B6;if Nat.beq q3 0 then (r0,r1,r2,(0,0,0),(0,0),0) else let r3:=gh (Nat.mod q3 B6);let q4:=Nat.div q3 B6;if Nat.beq q4 0 then (r0,r1,r2,r3,(0,0),0) else let r4:=fC (Nat.mod q4 B6);(r0,r1,r2,r3,r4,Nat.div q4 B6)
def cw (v:bd):cu bD:=if v.isZero then cu.zeroPoly else let p1:=lk v.l1;let p2:=ll v.l2;let p3:=lm v.l3;let p4:=ln v.l4;let p5:=lo v.l5;⟨⟨v.l0,p1.1,p2.x0,p3.1.1⟩,⟨p1.2.1,p2.x1,p3.1.2.1,p4.1.2.1⟩,⟨p2.x2,p3.1.2.2.1,p4.1.2.2.1,p5.1.2.2.1⟩,⟨p3.1.2.2.2,p4.1.2.2.2.1,p5.1.2.2.2.1,0⟩,⟨p4.1.2.2.2.2,p5.1.2.2.2.2.1,0,0⟩,⟨p5.1.2.2.2.2.2,0,0,0⟩,⟨p1.2.2,p2.x3,p3.2.1.1,p4.2.1.1⟩,⟨p2.x4,p3.2.1.2.1,p4.2.1.2.1,p5.2.1.2.1⟩,⟨p3.2.1.2.2,p4.2.1.2.2.1,p5.2.1.2.2.1,0⟩,⟨p4.2.1.2.2.2,p5.2.1.2.2.2.1,0,0⟩,⟨p5.2.1.2.2.2.2,0,0,0⟩,⟨p2.x5,p3.2.2.1.1,p4.2.2.1.1,p5.2.2.1.1⟩,⟨p3.2.2.1.2,p4.2.2.1.2.1,p5.2.2.1.2.1,0⟩,⟨p4.2.2.1.2.2,p5.2.2.1.2.2.1,0,0⟩,⟨p5.2.2.1.2.2.2,0,0,0⟩,⟨p3.2.2.2,p4.2.2.2.1.1,p5.2.2.2.1.1,0⟩,⟨p4.2.2.2.1.2,p5.2.2.2.1.2.1,0,0⟩,⟨p5.2.2.2.1.2.2,0,0,0⟩,⟨p4.2.2.2.2,p5.2.2.2.2.1.1,0,0⟩,⟨p5.2.2.2.2.1.2,0,0,0⟩,⟨p5.2.2.2.2.2,0,0,0⟩⟩
def gZ (v:ej):ej:=⟨lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16,kR (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16),kR (lA (lA (lA (lA v.s0 v.s3) v.s5) v.s9) v.s15),er (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8),er (lA v.s0 v.s1),er (lA v.s15 v.s16),er (lA v.s9 v.s11),j6 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8),j6 (lA (lA (lA (lA v.s9 v.s11) v.s12) v.s15) v.s16),ev (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16),ev (lA (lA (lA v.s0 v.s1) v.s3) v.s7),jq (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16),jq (lA (lA v.s9 v.s10) v.s15),jq (lA (lA v.s1 v.s2) v.s7),jq (lA v.s0 v.s3),iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16),mh (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)⟩
def gr (v:ej):ej:=⟨lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16,kR (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16),lZ,er (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8),er (lA v.s0 v.s1),er (lA v.s15 v.s16),er (lA v.s9 v.s11),j6 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8),j6 (lA (lA (lA (lA v.s9 v.s11) v.s12) v.s15) v.s16),ev (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16),ev (lA (lA (lA v.s0 v.s1) v.s3) v.s7),jq (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16),lZ,jq (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7),lZ,iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16),mh (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)⟩
def fJ (v:ej):ej:=⟨lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16,lZ,lZ,er (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8),er (lA v.s0 v.s1),er (lA v.s15 v.s16),er (lA v.s9 v.s11),lZ,lZ,ev (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16),ev (lA (lA (lA v.s0 v.s1) v.s3) v.s7),lZ,lZ,lZ,lZ,iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16),lZ⟩
def cT (v:ej):gX (lc bd):=⟨⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8) v.s15) v.s16))) (ev (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (ev (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (ev (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (er (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8))) (ev (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (ev (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (ev (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (ev (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (ev (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (ev (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16)) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16))) (ev (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (ev (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (ev (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))⟩,⟨lA (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16)) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (er (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (ev (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (ev (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (er (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (ev (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16))) (iK (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩⟩
def d4 (brLi cc:Nat):ej:=match brLi,cc with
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
| _,_=>ej.zero
abbrev bW:=gX (gX (cu bz))
def cq (a0 a1 a2:lc bd):cu bz:=if a0.x0.isZero&&a0.x1.isZero&&a0.x2.isZero&&a1.x0.isZero&&a1.x1.isZero&&a1.x2.isZero&&a2.x0.isZero&&a2.x1.isZero&&a2.x2.isZero then cu.zeroMat3 else let u00:=cw a0.x0;let u01:=cw a0.x1;let u02:=cw a0.x2;let u10:=cw a1.x0;let u11:=cw a1.x1;let u12:=cw a1.x2;let u20:=cw a2.x0;let u21:=cw a2.x1;let u22:=cw a2.x2;⟨bo u00.x0 u01.x0 u02.x0 u10.x0 u11.x0 u12.x0 u20.x0 u21.x0 u22.x0,bo u00.x1 u01.x1 u02.x1 u10.x1 u11.x1 u12.x1 u20.x1 u21.x1 u22.x1,bo u00.x2 u01.x2 u02.x2 u10.x2 u11.x2 u12.x2 u20.x2 u21.x2 u22.x2,bo u00.x3 u01.x3 u02.x3 u10.x3 u11.x3 u12.x3 u20.x3 u21.x3 u22.x3,bo u00.x4 u01.x4 u02.x4 u10.x4 u11.x4 u12.x4 u20.x4 u21.x4 u22.x4,bo u00.x5 u01.x5 u02.x5 u10.x5 u11.x5 u12.x5 u20.x5 u21.x5 u22.x5,bo u00.x6 u01.x6 u02.x6 u10.x6 u11.x6 u12.x6 u20.x6 u21.x6 u22.x6,bo u00.x7 u01.x7 u02.x7 u10.x7 u11.x7 u12.x7 u20.x7 u21.x7 u22.x7,bo u00.x8 u01.x8 u02.x8 u10.x8 u11.x8 u12.x8 u20.x8 u21.x8 u22.x8,bo u00.x9 u01.x9 u02.x9 u10.x9 u11.x9 u12.x9 u20.x9 u21.x9 u22.x9,bo u00.x10 u01.x10 u02.x10 u10.x10 u11.x10 u12.x10 u20.x10 u21.x10 u22.x10,bo u00.x11 u01.x11 u02.x11 u10.x11 u11.x11 u12.x11 u20.x11 u21.x11 u22.x11,bo u00.x12 u01.x12 u02.x12 u10.x12 u11.x12 u12.x12 u20.x12 u21.x12 u22.x12,bo u00.x13 u01.x13 u02.x13 u10.x13 u11.x13 u12.x13 u20.x13 u21.x13 u22.x13,bo u00.x14 u01.x14 u02.x14 u10.x14 u11.x14 u12.x14 u20.x14 u21.x14 u22.x14,bo u00.x15 u01.x15 u02.x15 u10.x15 u11.x15 u12.x15 u20.x15 u21.x15 u22.x15,bo u00.x16 u01.x16 u02.x16 u10.x16 u11.x16 u12.x16 u20.x16 u21.x16 u22.x16,bo u00.x17 u01.x17 u02.x17 u10.x17 u11.x17 u12.x17 u20.x17 u21.x17 u22.x17,bo u00.x18 u01.x18 u02.x18 u10.x18 u11.x18 u12.x18 u20.x18 u21.x18 u22.x18,bo u00.x19 u01.x19 u02.x19 u10.x19 u11.x19 u12.x19 u20.x19 u21.x19 u22.x19,bo u00.x20 u01.x20 u02.x20 u10.x20 u11.x20 u12.x20 u20.x20 u21.x20 u22.x20⟩
def bJ (t:bW):Bool:=((t.get 0).get 0).beqTransMat3 ((t.get 0).get 0)&&((t.get 0).get 1).beqTransMat3 ((t.get 1).get 0)&&((t.get 0).get 2).beqTransMat3 ((t.get 2).get 0)&&((t.get 0).get 3).beqTransMat3 ((t.get 3).get 0)&&((t.get 0).get 4).beqTransMat3 ((t.get 4).get 0)&&((t.get 0).get 5).beqTransMat3 ((t.get 5).get 0)&&((t.get 0).get 6).beqTransMat3 ((t.get 6).get 0)&&((t.get 1).get 1).beqTransMat3 ((t.get 1).get 1)&&((t.get 1).get 2).beqTransMat3 ((t.get 2).get 1)&&((t.get 1).get 3).beqTransMat3 ((t.get 3).get 1)&&((t.get 1).get 4).beqTransMat3 ((t.get 4).get 1)&&((t.get 1).get 5).beqTransMat3 ((t.get 5).get 1)&&((t.get 1).get 6).beqTransMat3 ((t.get 6).get 1)&&((t.get 2).get 2).beqTransMat3 ((t.get 2).get 2)&&((t.get 2).get 3).beqTransMat3 ((t.get 3).get 2)&&((t.get 2).get 4).beqTransMat3 ((t.get 4).get 2)&&((t.get 2).get 5).beqTransMat3 ((t.get 5).get 2)&&((t.get 2).get 6).beqTransMat3 ((t.get 6).get 2)&&((t.get 3).get 3).beqTransMat3 ((t.get 3).get 3)&&((t.get 3).get 4).beqTransMat3 ((t.get 4).get 3)&&((t.get 3).get 5).beqTransMat3 ((t.get 5).get 3)&&((t.get 3).get 6).beqTransMat3 ((t.get 6).get 3)&&((t.get 4).get 4).beqTransMat3 ((t.get 4).get 4)&&((t.get 4).get 5).beqTransMat3 ((t.get 5).get 4)&&((t.get 4).get 6).beqTransMat3 ((t.get 6).get 4)&&((t.get 5).get 5).beqTransMat3 ((t.get 5).get 5)&&((t.get 5).get 6).beqTransMat3 ((t.get 6).get 5)&&((t.get 6).get 6).beqTransMat3 ((t.get 6).get 6)
def bZ (fn:Nat->Nat->gX (lc bd)):bW:=let row:=fun (i:Nat)=>let f0:=fn i 0;let f1:=fn i 1;let f2:=fn i 2;⟨cq f0.x0 f1.x0 f2.x0,cq f0.x1 f1.x1 f2.x1,cq f0.x2 f1.x2 f2.x2,cq f0.x3 f1.x3 f2.x3,cq f0.x4 f1.x4 f2.x4,cq f0.x5 f1.x5 f2.x5,cq f0.x6 f1.x6 f2.x6⟩;⟨row 0,row 1,row 2,row 3,row 4,row 5,row 6⟩
def gQ (t b l r:bz):Nat × Nat:=let mQ:=nM t.m00.c0 r.m00.c0;let m8:=nM b.m00.c0 l.m00.c0;let nc:=nM t.m02.c0 r.m20.c0;let mX:=nM b.m20.c0 l.m02.c0;let mH:=nA (nA (nA (nM t.m00.c0 r.m00.c1) (nM t.m00.c1 r.m00.c0)) (nM t.m02.c0 r.m10.c0)) (nM t.m01.c0 r.m20.c0);let mv:=nA (nA (nA (nM b.m00.c0 l.m00.c1) (nM b.m00.c1 l.m00.c0)) (nM b.m20.c0 l.m01.c0)) (nM b.m10.c0 l.m02.c0);let no:=nA (nM t.m02.c0 r.m20.c1) (nM t.m02.c1 r.m20.c0);let nw:=nA (nM b.m20.c0 l.m02.c1) (nM b.m20.c1 l.m02.c0);let nu:=nA (nA (nA (nA (nM t.m00.c0 r.m00.c2) (nM t.m00.c1 r.m00.c1)) (nM t.m00.c2 r.m00.c0)) (nA (nM t.m02.c0 r.m10.c1) (nM t.m02.c1 r.m10.c0))) (nA (nM t.m01.c0 r.m20.c1) (nM t.m01.c1 r.m20.c0));let nt:=nA (nA (nA (nA (nM b.m00.c0 l.m00.c2) (nM b.m00.c1 l.m00.c1)) (nM b.m00.c2 l.m00.c0)) (nA (nM b.m20.c0 l.m01.c1) (nM b.m20.c1 l.m01.c0))) (nA (nM b.m10.c0 l.m02.c1) (nM b.m10.c1 l.m02.c0));let a01:=nM t.m00.c0 r.m01.c0;let p01:=nA (nA (nA (nM t.m00.c0 r.m01.c1) (nM t.m00.c1 r.m01.c0)) (nM t.m02.c0 r.m11.c0)) (nM t.m01.c0 r.m21.c0);let n01:=nM t.m02.c0 r.m21.c0;let c01:=nM b.m02.c0 l.m00.c0;let q01:=nA (nA (nA (nM b.m02.c0 l.m00.c1) (nM b.m02.c1 l.m00.c0)) (nM b.m22.c0 l.m01.c0)) (nM b.m12.c0 l.m02.c0);let m01:=nM b.m22.c0 l.m02.c0;let a02:=nM t.m00.c0 r.m02.c0;let p02:=nA (nA (nA (nM t.m00.c0 r.m02.c1) (nM t.m00.c1 r.m02.c0)) (nM t.m02.c0 r.m12.c0)) (nM t.m01.c0 r.m22.c0);let n02:=nM t.m02.c0 r.m22.c0;let c02:=nM b.m01.c0 l.m00.c0;let q02:=nA (nA (nA (nM b.m01.c0 l.m00.c1) (nM b.m01.c1 l.m00.c0)) (nM b.m21.c0 l.m01.c0)) (nM b.m11.c0 l.m02.c0);let m02:=nM b.m21.c0 l.m02.c0;let a03:=nM t.m00.c0 r.m02.c0;let p03:=nA (nA (nA (nM t.m00.c0 r.m02.c1) (nM t.m00.c1 r.m02.c0)) (nM t.m02.c0 r.m12.c0)) (nM t.m01.c0 r.m22.c0);let n03:=nM t.m02.c0 r.m22.c0;let c03:=nM b.m02.c0 l.m00.c0;let q03:=nA (nA (nA (nM b.m02.c0 l.m00.c1) (nM b.m02.c1 l.m00.c0)) (nM b.m22.c0 l.m01.c0)) (nM b.m12.c0 l.m02.c0);let m03:=nM b.m22.c0 l.m02.c0;let a10:=nM t.m20.c0 r.m00.c0;let p10:=nA (nA (nA (nM t.m20.c0 r.m00.c1) (nM t.m20.c1 r.m00.c0)) (nM t.m22.c0 r.m10.c0)) (nM t.m21.c0 r.m20.c0);let n10:=nM t.m22.c0 r.m20.c0;let c10:=nM b.m00.c0 l.m10.c0;let q10:=nA (nA (nA (nM b.m00.c0 l.m10.c1) (nM b.m00.c1 l.m10.c0)) (nM b.m20.c0 l.m11.c0)) (nM b.m10.c0 l.m12.c0);let m10:=nM b.m20.c0 l.m12.c0;let a20:=nM t.m10.c0 r.m00.c0;let p20:=nA (nA (nA (nM t.m10.c0 r.m00.c1) (nM t.m10.c1 r.m00.c0)) (nM t.m12.c0 r.m10.c0)) (nM t.m11.c0 r.m20.c0);let n20:=nM t.m12.c0 r.m20.c0;let c20:=nM b.m00.c0 l.m20.c0;let q20:=nA (nA (nA (nM b.m00.c0 l.m20.c1) (nM b.m00.c1 l.m20.c0)) (nM b.m20.c0 l.m21.c0)) (nM b.m10.c0 l.m22.c0);let m20:=nM b.m20.c0 l.m22.c0;let a30:=nM t.m20.c0 r.m00.c0;let p30:=nA (nA (nA (nM t.m20.c0 r.m00.c1) (nM t.m20.c1 r.m00.c0)) (nM t.m22.c0 r.m10.c0)) (nM t.m21.c0 r.m20.c0);let n30:=nM t.m22.c0 r.m20.c0;let c30:=nM b.m00.c0 l.m20.c0;let q30:=nA (nA (nA (nM b.m00.c0 l.m20.c1) (nM b.m00.c1 l.m20.c0)) (nM b.m20.c0 l.m21.c0)) (nM b.m10.c0 l.m22.c0);let m30:=nM b.m20.c0 l.m22.c0;(nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nM mQ nt) (nM mH mv)) (nM nu m8)) (nM nc mX)) (nA (nM a01 q01) (nM p01 c01))) (nA (nM a02 q02) (nM p02 c02))) (nA (nM a03 m03) (nM n03 c03))) (nA (nM a10 q10) (nM p10 c10))) (nM (nM t.m20.c0 r.m01.c0) (nM b.m02.c0 l.m10.c0))) (nM (nM t.m20.c0 r.m02.c0) (nM b.m01.c0 l.m10.c0))) (nA (nM a20 q20) (nM p20 c20))) (nM (nM t.m10.c0 r.m01.c0) (nM b.m02.c0 l.m20.c0))) (nM (nM t.m10.c0 r.m02.c0) (nM b.m01.c0 l.m20.c0))) (nA (nM a30 m30) (nM n30 c30))) (nM (nM t.m20.c0 r.m02.c0) (nM b.m02.c0 l.m20.c0)),nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nM mQ nw) (nM mH mX)) (nM nc mv)) (nM no m8)) (nA (nM a01 m01) (nM n01 c01))) (nA (nM a02 m02) (nM n02 c02))) (nA (nM a03 q03) (nM p03 c03))) (nA (nM a10 m10) (nM n10 c10))) (nM (nM t.m20.c0 r.m02.c0) (nM b.m02.c0 l.m10.c0))) (nA (nM a20 m20) (nM n20 c20))) (nM (nM t.m10.c0 r.m02.c0) (nM b.m02.c0 l.m20.c0))) (nA (nM a30 q30) (nM p30 c30))) (nM (nM t.m20.c0 r.m01.c0) (nM b.m02.c0 l.m20.c0))) (nM (nM t.m20.c0 r.m02.c0) (nM b.m01.c0 l.m20.c0)))
def gR (t b l r:bz):Nat × Nat:=let mQ:=nM t.m00.c0 r.m00.c0;let m8:=nM b.m00.c0 l.m00.c0;let nc:=nM t.m02.c0 r.m20.c0;let mX:=nM b.m20.c0 l.m02.c0;let mH:=nA (nA (nA (nM t.m00.c0 r.m00.c1) (nM t.m00.c1 r.m00.c0)) (nM t.m02.c0 r.m10.c0)) (nM t.m01.c0 r.m20.c0);let mv:=nA (nA (nA (nM b.m00.c0 l.m00.c1) (nM b.m00.c1 l.m00.c0)) (nM b.m20.c0 l.m01.c0)) (nM b.m10.c0 l.m02.c0);let no:=nA (nM t.m02.c0 r.m20.c1) (nM t.m02.c1 r.m20.c0);let nw:=nA (nM b.m20.c0 l.m02.c1) (nM b.m20.c1 l.m02.c0);let nu:=nA (nA (nA (nA (nM t.m00.c0 r.m00.c2) (nM t.m00.c1 r.m00.c1)) (nM t.m00.c2 r.m00.c0)) (nA (nM t.m02.c0 r.m10.c1) (nM t.m02.c1 r.m10.c0))) (nA (nM t.m01.c0 r.m20.c1) (nM t.m01.c1 r.m20.c0));let nt:=nA (nA (nA (nA (nM b.m00.c0 l.m00.c2) (nM b.m00.c1 l.m00.c1)) (nM b.m00.c2 l.m00.c0)) (nA (nM b.m20.c0 l.m01.c1) (nM b.m20.c1 l.m01.c0))) (nA (nM b.m10.c0 l.m02.c1) (nM b.m10.c1 l.m02.c0));let ps:=nA (nA (nM t.m02.c0 r.m20.c2) (nM t.m02.c1 r.m20.c1)) (nM t.m02.c2 r.m20.c0);let pO:=nA (nA (nM b.m20.c0 l.m02.c2) (nM b.m20.c1 l.m02.c1)) (nM b.m20.c2 l.m02.c0);let pw:=nA (nA (nA (nA (nA (nM t.m00.c0 r.m00.c3) (nM t.m00.c1 r.m00.c2)) (nM t.m00.c2 r.m00.c1)) (nM t.m00.c3 r.m00.c0)) (nA (nA (nM t.m02.c0 r.m10.c2) (nM t.m02.c1 r.m10.c1)) (nM t.m02.c2 r.m10.c0))) (nA (nA (nM t.m01.c0 r.m20.c2) (nM t.m01.c1 r.m20.c1)) (nM t.m01.c2 r.m20.c0));let pu:=nA (nA (nA (nA (nA (nM b.m00.c0 l.m00.c3) (nM b.m00.c1 l.m00.c2)) (nM b.m00.c2 l.m00.c1)) (nM b.m00.c3 l.m00.c0)) (nA (nA (nM b.m20.c0 l.m01.c2) (nM b.m20.c1 l.m01.c1)) (nM b.m20.c2 l.m01.c0))) (nA (nA (nM b.m10.c0 l.m02.c2) (nM b.m10.c1 l.m02.c1)) (nM b.m10.c2 l.m02.c0));let oR:=nM t.m00.c0 r.m01.c0;let o7:=nM b.m02.c0 l.m00.c0;let oo:=nM t.m02.c0 r.m21.c0;let oA:=nM b.m22.c0 l.m02.c0;let oG:=nA (nA (nA (nM t.m00.c0 r.m01.c1) (nM t.m00.c1 r.m01.c0)) (nM t.m02.c0 r.m11.c0)) (nM t.m01.c0 r.m21.c0);let pg:=nA (nA (nA (nM b.m02.c0 l.m00.c1) (nM b.m02.c1 l.m00.c0)) (nM b.m22.c0 l.m01.c0)) (nM b.m12.c0 l.m02.c0);let qb:=nA (nM t.m02.c0 r.m21.c1) (nM t.m02.c1 r.m21.c0);let qk:=nA (nM b.m22.c0 l.m02.c1) (nM b.m22.c1 l.m02.c0);let qx:=nA (nA (nA (nA (nM t.m00.c0 r.m01.c2) (nM t.m00.c1 r.m01.c1)) (nM t.m00.c2 r.m01.c0)) (nA (nM t.m02.c0 r.m11.c1) (nM t.m02.c1 r.m11.c0))) (nA (nM t.m01.c0 r.m21.c1) (nM t.m01.c1 r.m21.c0));let pX:=nA (nA (nA (nA (nM b.m02.c0 l.m00.c2) (nM b.m02.c1 l.m00.c1)) (nM b.m02.c2 l.m00.c0)) (nA (nM b.m22.c0 l.m01.c1) (nM b.m22.c1 l.m01.c0))) (nA (nM b.m12.c0 l.m02.c1) (nM b.m12.c1 l.m02.c0));let o2:=nM t.m00.c0 r.m02.c0;let ph:=nM b.m01.c0 l.m00.c0;let oZ:=nM t.m02.c0 r.m22.c0;let pe:=nM b.m21.c0 l.m02.c0;let o0:=nA (nA (nA (nM t.m00.c0 r.m02.c1) (nM t.m00.c1 r.m02.c0)) (nM t.m02.c0 r.m12.c0)) (nM t.m01.c0 r.m22.c0);let ow:=nA (nA (nA (nM b.m01.c0 l.m00.c1) (nM b.m01.c1 l.m00.c0)) (nM b.m21.c0 l.m01.c0)) (nM b.m11.c0 l.m02.c0);let qv:=nA (nM t.m02.c0 r.m22.c1) (nM t.m02.c1 r.m22.c0);let qq:=nA (nM b.m21.c0 l.m02.c1) (nM b.m21.c1 l.m02.c0);let qp:=nA (nA (nA (nA (nM t.m00.c0 r.m02.c2) (nM t.m00.c1 r.m02.c1)) (nM t.m00.c2 r.m02.c0)) (nA (nM t.m02.c0 r.m12.c1) (nM t.m02.c1 r.m12.c0))) (nA (nM t.m01.c0 r.m22.c1) (nM t.m01.c1 r.m22.c0));let qd:=nA (nA (nA (nA (nM b.m01.c0 l.m00.c2) (nM b.m01.c1 l.m00.c1)) (nM b.m01.c2 l.m00.c0)) (nA (nM b.m21.c0 l.m01.c1) (nM b.m21.c1 l.m01.c0))) (nA (nM b.m11.c0 l.m02.c1) (nM b.m11.c1 l.m02.c0));let oU:=nM t.m00.c0 r.m02.c0;let oO:=nM b.m02.c0 l.m00.c0;let ol:=nM t.m02.c0 r.m22.c0;let on:=nM b.m22.c0 l.m02.c0;let ot:=nA (nA (nA (nM t.m00.c0 r.m02.c1) (nM t.m00.c1 r.m02.c0)) (nM t.m02.c0 r.m12.c0)) (nM t.m01.c0 r.m22.c0);let oE:=nA (nA (nA (nM b.m02.c0 l.m00.c1) (nM b.m02.c1 l.m00.c0)) (nM b.m22.c0 l.m01.c0)) (nM b.m12.c0 l.m02.c0);let p9:=nA (nM t.m02.c0 r.m22.c1) (nM t.m02.c1 r.m22.c0);let p6:=nA (nM b.m22.c0 l.m02.c1) (nM b.m22.c1 l.m02.c0);let qa:=nA (nA (nA (nA (nM t.m00.c0 r.m02.c2) (nM t.m00.c1 r.m02.c1)) (nM t.m00.c2 r.m02.c0)) (nA (nM t.m02.c0 r.m12.c1) (nM t.m02.c1 r.m12.c0))) (nA (nM t.m01.c0 r.m22.c1) (nM t.m01.c1 r.m22.c0));let pJ:=nA (nA (nA (nA (nM b.m02.c0 l.m00.c2) (nM b.m02.c1 l.m00.c1)) (nM b.m02.c2 l.m00.c0)) (nA (nM b.m22.c0 l.m01.c1) (nM b.m22.c1 l.m01.c0))) (nA (nM b.m12.c0 l.m02.c1) (nM b.m12.c1 l.m02.c0));let oe:=nM t.m20.c0 r.m00.c0;let oI:=nM b.m00.c0 l.m10.c0;let oj:=nM t.m22.c0 r.m20.c0;let oi:=nM b.m20.c0 l.m12.c0;let oN:=nA (nA (nA (nM t.m20.c0 r.m00.c1) (nM t.m20.c1 r.m00.c0)) (nM t.m22.c0 r.m10.c0)) (nM t.m21.c0 r.m20.c0);let oJ:=nA (nA (nA (nM b.m00.c0 l.m10.c1) (nM b.m00.c1 l.m10.c0)) (nM b.m20.c0 l.m11.c0)) (nM b.m10.c0 l.m12.c0);let pV:=nA (nM t.m22.c0 r.m20.c1) (nM t.m22.c1 r.m20.c0);let pM:=nA (nM b.m20.c0 l.m12.c1) (nM b.m20.c1 l.m12.c0);let pr:=nA (nA (nA (nA (nM t.m20.c0 r.m00.c2) (nM t.m20.c1 r.m00.c1)) (nM t.m20.c2 r.m00.c0)) (nA (nM t.m22.c0 r.m10.c1) (nM t.m22.c1 r.m10.c0))) (nA (nM t.m21.c0 r.m20.c1) (nM t.m21.c1 r.m20.c0));let qn:=nA (nA (nA (nA (nM b.m00.c0 l.m10.c2) (nM b.m00.c1 l.m10.c1)) (nM b.m00.c2 l.m10.c0)) (nA (nM b.m20.c0 l.m11.c1) (nM b.m20.c1 l.m11.c0))) (nA (nM b.m10.c0 l.m12.c1) (nM b.m10.c1 l.m12.c0));let a11:=nM t.m20.c0 r.m01.c0;let p11:=nA (nA (nA (nM t.m20.c0 r.m01.c1) (nM t.m20.c1 r.m01.c0)) (nM t.m22.c0 r.m11.c0)) (nM t.m21.c0 r.m21.c0);let n11:=nM t.m22.c0 r.m21.c0;let c11:=nM b.m02.c0 l.m10.c0;let q11:=nA (nA (nA (nM b.m02.c0 l.m10.c1) (nM b.m02.c1 l.m10.c0)) (nM b.m22.c0 l.m11.c0)) (nM b.m12.c0 l.m12.c0);let m11:=nM b.m22.c0 l.m12.c0;let a12:=nM t.m20.c0 r.m02.c0;let p12:=nA (nA (nA (nM t.m20.c0 r.m02.c1) (nM t.m20.c1 r.m02.c0)) (nM t.m22.c0 r.m12.c0)) (nM t.m21.c0 r.m22.c0);let n12:=nM t.m22.c0 r.m22.c0;let c12:=nM b.m01.c0 l.m10.c0;let q12:=nA (nA (nA (nM b.m01.c0 l.m10.c1) (nM b.m01.c1 l.m10.c0)) (nM b.m21.c0 l.m11.c0)) (nM b.m11.c0 l.m12.c0);let m12:=nM b.m21.c0 l.m12.c0;let a13:=nM t.m20.c0 r.m02.c0;let p13:=nA (nA (nA (nM t.m20.c0 r.m02.c1) (nM t.m20.c1 r.m02.c0)) (nM t.m22.c0 r.m12.c0)) (nM t.m21.c0 r.m22.c0);let n13:=nM t.m22.c0 r.m22.c0;let c13:=nM b.m02.c0 l.m10.c0;let q13:=nA (nA (nA (nM b.m02.c0 l.m10.c1) (nM b.m02.c1 l.m10.c0)) (nM b.m22.c0 l.m11.c0)) (nM b.m12.c0 l.m12.c0);let m13:=nM b.m22.c0 l.m12.c0;let oY:=nM t.m10.c0 r.m00.c0;let oM:=nM b.m00.c0 l.m20.c0;let pd:=nM t.m12.c0 r.m20.c0;let pi:=nM b.m20.c0 l.m22.c0;let og:=nA (nA (nA (nM t.m10.c0 r.m00.c1) (nM t.m10.c1 r.m00.c0)) (nM t.m12.c0 r.m10.c0)) (nM t.m11.c0 r.m20.c0);let ox:=nA (nA (nA (nM b.m00.c0 l.m20.c1) (nM b.m00.c1 l.m20.c0)) (nM b.m20.c0 l.m21.c0)) (nM b.m10.c0 l.m22.c0);let qD:=nA (nM t.m12.c0 r.m20.c1) (nM t.m12.c1 r.m20.c0);let pz:=nA (nM b.m20.c0 l.m22.c1) (nM b.m20.c1 l.m22.c0);let qz:=nA (nA (nA (nA (nM t.m10.c0 r.m00.c2) (nM t.m10.c1 r.m00.c1)) (nM t.m10.c2 r.m00.c0)) (nA (nM t.m12.c0 r.m10.c1) (nM t.m12.c1 r.m10.c0))) (nA (nM t.m11.c0 r.m20.c1) (nM t.m11.c1 r.m20.c0));let px:=nA (nA (nA (nA (nM b.m00.c0 l.m20.c2) (nM b.m00.c1 l.m20.c1)) (nM b.m00.c2 l.m20.c0)) (nA (nM b.m20.c0 l.m21.c1) (nM b.m20.c1 l.m21.c0))) (nA (nM b.m10.c0 l.m22.c1) (nM b.m10.c1 l.m22.c0));let a21:=nM t.m10.c0 r.m01.c0;let p21:=nA (nA (nA (nM t.m10.c0 r.m01.c1) (nM t.m10.c1 r.m01.c0)) (nM t.m12.c0 r.m11.c0)) (nM t.m11.c0 r.m21.c0);let n21:=nM t.m12.c0 r.m21.c0;let c21:=nM b.m02.c0 l.m20.c0;let q21:=nA (nA (nA (nM b.m02.c0 l.m20.c1) (nM b.m02.c1 l.m20.c0)) (nM b.m22.c0 l.m21.c0)) (nM b.m12.c0 l.m22.c0);let m21:=nM b.m22.c0 l.m22.c0;let a22:=nM t.m10.c0 r.m02.c0;let p22:=nA (nA (nA (nM t.m10.c0 r.m02.c1) (nM t.m10.c1 r.m02.c0)) (nM t.m12.c0 r.m12.c0)) (nM t.m11.c0 r.m22.c0);let n22:=nM t.m12.c0 r.m22.c0;let c22:=nM b.m01.c0 l.m20.c0;let q22:=nA (nA (nA (nM b.m01.c0 l.m20.c1) (nM b.m01.c1 l.m20.c0)) (nM b.m21.c0 l.m21.c0)) (nM b.m11.c0 l.m22.c0);let m22:=nM b.m21.c0 l.m22.c0;let a23:=nM t.m10.c0 r.m02.c0;let p23:=nA (nA (nA (nM t.m10.c0 r.m02.c1) (nM t.m10.c1 r.m02.c0)) (nM t.m12.c0 r.m12.c0)) (nM t.m11.c0 r.m22.c0);let n23:=nM t.m12.c0 r.m22.c0;let c23:=nM b.m02.c0 l.m20.c0;let q23:=nA (nA (nA (nM b.m02.c0 l.m20.c1) (nM b.m02.c1 l.m20.c0)) (nM b.m22.c0 l.m21.c0)) (nM b.m12.c0 l.m22.c0);let m23:=nM b.m22.c0 l.m22.c0;let of:=nM t.m20.c0 r.m00.c0;let os:=nM b.m00.c0 l.m20.c0;let o1:=nM t.m22.c0 r.m20.c0;let pp:=nM b.m20.c0 l.m22.c0;let oc:=nA (nA (nA (nM t.m20.c0 r.m00.c1) (nM t.m20.c1 r.m00.c0)) (nM t.m22.c0 r.m10.c0)) (nM t.m21.c0 r.m20.c0);let oK:=nA (nA (nA (nM b.m00.c0 l.m20.c1) (nM b.m00.c1 l.m20.c0)) (nM b.m20.c0 l.m21.c0)) (nM b.m10.c0 l.m22.c0);let qg:=nA (nM t.m22.c0 r.m20.c1) (nM t.m22.c1 r.m20.c0);let pQ:=nA (nM b.m20.c0 l.m22.c1) (nM b.m20.c1 l.m22.c0);let qy:=nA (nA (nA (nA (nM t.m20.c0 r.m00.c2) (nM t.m20.c1 r.m00.c1)) (nM t.m20.c2 r.m00.c0)) (nA (nM t.m22.c0 r.m10.c1) (nM t.m22.c1 r.m10.c0))) (nA (nM t.m21.c0 r.m20.c1) (nM t.m21.c1 r.m20.c0));let qe:=nA (nA (nA (nA (nM b.m00.c0 l.m20.c2) (nM b.m00.c1 l.m20.c1)) (nM b.m00.c2 l.m20.c0)) (nA (nM b.m20.c0 l.m21.c1) (nM b.m20.c1 l.m21.c0))) (nA (nM b.m10.c0 l.m22.c1) (nM b.m10.c1 l.m22.c0));let a31:=nM t.m20.c0 r.m01.c0;let p31:=nA (nA (nA (nM t.m20.c0 r.m01.c1) (nM t.m20.c1 r.m01.c0)) (nM t.m22.c0 r.m11.c0)) (nM t.m21.c0 r.m21.c0);let n31:=nM t.m22.c0 r.m21.c0;let c31:=nM b.m02.c0 l.m20.c0;let q31:=nA (nA (nA (nM b.m02.c0 l.m20.c1) (nM b.m02.c1 l.m20.c0)) (nM b.m22.c0 l.m21.c0)) (nM b.m12.c0 l.m22.c0);let m31:=nM b.m22.c0 l.m22.c0;let a32:=nM t.m20.c0 r.m02.c0;let p32:=nA (nA (nA (nM t.m20.c0 r.m02.c1) (nM t.m20.c1 r.m02.c0)) (nM t.m22.c0 r.m12.c0)) (nM t.m21.c0 r.m22.c0);let n32:=nM t.m22.c0 r.m22.c0;let c32:=nM b.m01.c0 l.m20.c0;let q32:=nA (nA (nA (nM b.m01.c0 l.m20.c1) (nM b.m01.c1 l.m20.c0)) (nM b.m21.c0 l.m21.c0)) (nM b.m11.c0 l.m22.c0);let m32:=nM b.m21.c0 l.m22.c0;let a33:=nM t.m20.c0 r.m02.c0;let p33:=nA (nA (nA (nM t.m20.c0 r.m02.c1) (nM t.m20.c1 r.m02.c0)) (nM t.m22.c0 r.m12.c0)) (nM t.m21.c0 r.m22.c0);let n33:=nM t.m22.c0 r.m22.c0;let c33:=nM b.m02.c0 l.m20.c0;let q33:=nA (nA (nA (nM b.m02.c0 l.m20.c1) (nM b.m02.c1 l.m20.c0)) (nM b.m22.c0 l.m21.c0)) (nM b.m12.c0 l.m22.c0);let m33:=nM b.m22.c0 l.m22.c0;(nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nM mQ pu) (nM mH nt)) (nM nu mv)) (nM pw m8)) (nM nc nw)) (nM no mX)) (nA (nA (nA (nM oR pX) (nM oG pg)) (nM qx o7)) (nM oo oA))) (nA (nA (nA (nM o2 qd) (nM o0 ow)) (nM qp ph)) (nM oZ pe))) (nA (nA (nA (nM oU p6) (nM ot on)) (nM ol oE)) (nM p9 oO))) (nA (nA (nA (nM oe qn) (nM oN oJ)) (nM pr oI)) (nM oj oi))) (nA (nM a11 q11) (nM p11 c11))) (nA (nM a12 q12) (nM p12 c12))) (nA (nM a13 m13) (nM n13 c13))) (nA (nA (nA (nM oY px) (nM og ox)) (nM qz oM)) (nM pd pi))) (nA (nM a21 q21) (nM p21 c21))) (nA (nM a22 q22) (nM p22 c22))) (nA (nM a23 m23) (nM n23 c23))) (nA (nA (nA (nM of pQ) (nM oc pp)) (nM o1 oK)) (nM qg os))) (nA (nM a31 m31) (nM n31 c31))) (nA (nM a32 m32) (nM n32 c32))) (nA (nM a33 q33) (nM p33 c33)),nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nM mQ pO) (nM mH nw)) (nM nu mX)) (nM nc nt)) (nM no mv)) (nM ps m8)) (nA (nA (nA (nM oR qk) (nM oG oA)) (nM oo pg)) (nM qb o7))) (nA (nA (nA (nM o2 qq) (nM o0 pe)) (nM oZ ow)) (nM qv ph))) (nA (nA (nA (nM oU pJ) (nM ot oE)) (nM qa oO)) (nM ol on))) (nA (nA (nA (nM oe pM) (nM oN oi)) (nM oj oJ)) (nM pV oI))) (nA (nM a11 m11) (nM n11 c11))) (nA (nM a12 m12) (nM n12 c12))) (nA (nM a13 q13) (nM p13 c13))) (nA (nA (nA (nM oY pz) (nM og pi)) (nM pd ox)) (nM qD oM))) (nA (nM a21 m21) (nM n21 c21))) (nA (nM a22 m22) (nM n22 c22))) (nA (nM a23 q23) (nM p23 c23))) (nA (nA (nA (nM of qe) (nM oc oK)) (nM qy os)) (nM o1 pp))) (nA (nM a31 q31) (nM p31 c31))) (nA (nM a32 q32) (nM p32 c32))) (nA (nM a33 m33) (nM n33 c33)))
def fy:Nat->Nat × Nat->(Nat->Nat × Nat->Nat × Nat)->Nat × Nat | 0,acc,_=>acc | k+1,acc,f=>fy k (f k acc) f
def ii:Nat->Nat->(Nat->Nat->Nat)->Nat | 0,acc,_=>acc | k+1,acc,f=>ii k (f k acc) f
structure aA where (s00 s01 i1 i2 j1 j2 k1 k2 l1 l2:Nat)
def aA.zero:aA:=⟨0,0,0,0,0,0,0,0,0,0⟩
def aA.add (a b:aA):aA:=⟨Nat.add a.s00 b.s00,Nat.add a.s01 b.s01,Nat.add a.i1 b.i1,Nat.add a.i2 b.i2,Nat.add a.j1 b.j1,Nat.add a.j2 b.j2,Nat.add a.k1 b.k1,Nat.add a.k2 b.k2,Nat.add a.l1 b.l1,Nat.add a.l2 b.l2⟩
def dL:Nat->aA->(Nat->aA->aA)->aA | 0,acc,_=>acc | k+1,acc,f=>dL k (f k acc) f
def dv (aT aB:cu bz) (dt0p dt1p u:Nat):aA:=dL (Nat.add u 1) aA.zero fun t0 acc=>let t1:=Nat.sub u t0;let b0p:=Nat.add t0 dt0p;let b1p:=Nat.add t1 dt1p;if Nat.ble b0p 4||Nat.ble 11 b0p||Nat.ble b1p 4||Nat.ble 11 b1p then acc else let b0:=Nat.sub b0p 5;let b1:=Nat.sub b1p 5;if Nat.ble 6 (Nat.add b0 b1) then acc else let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0;if !mt.nz||!mb.nz then acc else let t00:=mt.m00;let b00:=mb.m00;aA.add acc ⟨Nat.mul t00.c0 b00.c0,Nat.add (Nat.mul t00.c1 b00.c0) (Nat.mul t00.c0 b00.c1),Nat.mul mt.m10.c0 b00.c0,Nat.mul mt.m20.c0 b00.c0,Nat.mul mt.m01.c0 b00.c0,Nat.mul mt.m02.c0 b00.c0,Nat.mul t00.c0 mb.m01.c0,Nat.mul t00.c0 mb.m02.c0,Nat.mul t00.c0 mb.m10.c0,Nat.mul t00.c0 mb.m20.c0⟩
def du (aL aR:cu bz) (dl0p dl1p v:Nat):aA:=dL (Nat.add v 1) aA.zero fun l0 acc=>let l1:=Nat.sub v l0;let r0p:=Nat.add l0 dl0p;let r1p:=Nat.add l1 dl1p;if Nat.ble r0p 4||Nat.ble 11 r0p||Nat.ble r1p 4||Nat.ble 11 r1p then acc else let r0:=Nat.sub r0p 5;let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then acc else let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0;if !ml.nz||!mr.nz then acc else let l00:=ml.m00;let r00:=mr.m00;aA.add acc ⟨Nat.mul l00.c0 r00.c0,Nat.add (Nat.mul l00.c1 r00.c0) (Nat.mul l00.c0 r00.c1),Nat.mul ml.m10.c0 r00.c0,Nat.mul ml.m20.c0 r00.c0,Nat.mul l00.c0 mr.m10.c0,Nat.mul l00.c0 mr.m20.c0,Nat.mul l00.c0 mr.m01.c0,Nat.mul l00.c0 mr.m02.c0,Nat.mul ml.m01.c0 r00.c0,Nat.mul ml.m02.c0 r00.c0⟩
def ex (tb lr:aA):Nat × Nat:=(Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul tb.s01 lr.s00) (Nat.mul tb.s00 lr.s01)) (Nat.mul tb.i2 lr.i1)) (Nat.mul tb.i1 lr.i2)) (Nat.mul tb.j2 lr.j1)) (Nat.mul tb.j1 lr.j2)) (Nat.mul tb.k2 lr.k1)) (Nat.mul tb.k1 lr.k2)) (Nat.mul tb.l2 lr.l1)) (Nat.mul tb.l1 lr.l2),Nat.add (Nat.add (Nat.add (Nat.mul tb.i2 lr.i2) (Nat.mul tb.j2 lr.j2)) (Nat.mul tb.k2 lr.k2)) (Nat.mul tb.l2 lr.l2))
structure cx where
 pos:Bool
 (mult cs00 dt0p dt1p dl0p dl1p brTL brTR brBL brBR brLT brLB brRT brRB:Nat)
def mg (ad idx:Nat):Nat:=Nat.mod (Nat.div ad (2 ^ idx)) 2
def ab (ad r c:Nat):Nat:=mg ad (Nat.add (Nat.mul 4 r) c)
def ao (ad i j:Nat):Nat:=Nat.add (Nat.add (ab ad i j) (ab ad i (Nat.add j 1))) (Nat.add (ab ad (Nat.add i 1) j) (ab ad (Nat.add i 1) (Nat.add j 1)))
def ar (ad:Nat):Bool:=let c00:=ab ad 0 0;let c01:=ab ad 0 1;let c02:=ab ad 0 2;let c03:=ab ad 0 3;let c10:=ab ad 1 0;let c13:=ab ad 1 3;let c20:=ab ad 2 0;let c23:=ab ad 2 3;let c30:=ab ad 3 0;let c31:=ab ad 3 1;let c32:=ab ad 3 2;let c33:=ab ad 3 3;let s00:=ao ad 0 0;let s01:=ao ad 0 1;let s02:=ao ad 0 2;let s10:=ao ad 1 0;let s11:=ao ad 1 1;let s12:=ao ad 1 2;let s20:=ao ad 2 0;let s21:=ao ad 2 1;let s22:=ao ad 2 2;(Nat.beq c00 c01||Nat.beq c00 c10)&&(Nat.beq c03 c02||Nat.beq c03 c13)&&(Nat.beq c30 c31||Nat.beq c30 c20)&&(Nat.beq c33 c32||Nat.beq c33 c23)&&Nat.beq (Nat.add s11 s00) (Nat.add s10 s01)&&Nat.beq (Nat.add s12 s00) (Nat.add s10 s02)&&Nat.beq (Nat.add s21 s00) (Nat.add s20 s01)&&Nat.beq (Nat.add s22 s00) (Nat.add s20 s02)&&Nat.ble s00 5
def cF (b0 b1 req0 req1:Nat):Nat:=match b0,b1,req0,req1 with
 | 0,0,0,0=>0
 | 1,0,0,0=>1
 | 1,0,1,0=>2
 | 0,1,0,0=>3
 | 0,1,1,0=>4
 | 0,1,0,1=>5
 | 1,1,0,0=>6
 | _,_,_,_=>0
def da (a b:Bool):Bool:=match a,b with | true,true=>true | false,false=>true | _,_=>false
def bk (ad mult:Nat):List cx:=let c00:=ab ad 0 0;let c01:=ab ad 0 1;let c02:=ab ad 0 2;let c03:=ab ad 0 3;let c10:=ab ad 1 0;let c11:=ab ad 1 1;let c12:=ab ad 1 2;let c13:=ab ad 1 3;let c20:=ab ad 2 0;let c21:=ab ad 2 1;let c22:=ab ad 2 2;let c23:=ab ad 2 3;let c30:=ab ad 3 0;let c31:=ab ad 3 1;let c32:=ab ad 3 2;let c33:=ab ad 3 3;let s00:=ao ad 0 0;let s01:=ao ad 0 1;let s02:=ao ad 0 2;let s10:=ao ad 1 0;let s20:=ao ad 2 0;let dt0p:=Nat.sub (Nat.add 5 s00) s10;let dt1p:=Nat.sub (Nat.add 5 s10) s20;let dl0p:=Nat.sub (Nat.add 5 s00) s01;let dl1p:=Nat.sub (Nat.add 5 s01) s02;let ne:=fun v n1 n2=>if !Nat.beq v n1&&!Nat.beq v n2 then 1 else 0;let ne1:=fun v n1 n2=>Nat.beq v 1&&Nat.beq n1 0&&Nat.beq n2 0;let lX:=ne c01 c00 c11;let lV:=ne c02 c03 c12;let l8:=ne c31 c30 c21;let lY:=ne c32 c33 c22;let lW:=ne c10 c00 c11;let lU:=ne c20 c30 c21;let l6:=ne c13 c03 c12;let l9:=ne c23 c33 c22;let oTL:=if ne1 c11 c01 c10 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oTR:=if ne1 c12 c02 c13 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oBL:=if ne1 c21 c31 c20 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oBR:=if ne1 c22 c32 c23 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];oTL.flatMap fun (s1,tL1,lT1)=>oTR.flatMap fun (s2,tR1,rT1)=>oBL.flatMap fun (s3,bL1,lB1)=>oBR.map fun (s4,bR1,rB1)=>⟨da (da s1 s2) (da s3 s4),mult,s00,dt0p,dt1p,dl0p,dl1p,cF c01 c11 lX tL1,cF c02 c12 lV tR1,cF c31 c21 l8 bL1,cF c32 c22 lY bR1,cF c10 c11 lW lT1,cF c20 c21 lU lB1,cF c13 c12 l6 rT1,cF c23 c22 l9 rB1⟩
def aV:List Nat:=[0,15,80,85,95,160,170,175,240,255,337,427,497,507,514,519,599,674,771,851,931,1011,1028,1038,1108,1198,1280,1295,1360,1365,1375,1440,1450,1455,1520,1535,1542,1794,1799,1879,1954,2141,2216,2296,2301,2553,2560,2575,2640,2645,2655,2720,2730,2735,2800,2815,2897,2987,3057,3067,3084,3164,3244,3324,3421,3496,3576,3581,3588,3598,3668,3758,3840,3855,3920,3925,3935,4000,4010,4015,4080,4095,4369,4529,4539,4883,5043,5392,5397,5407,5552,5567,5911,6585,6929,7089,7099,7453,7608,7613,7952,7957,7967,8112,8127,8224,8239,8304,8309,8319,8738,8743,8823,9252,9262,9332,9766,10365,10784,10799,10864,10869,10879,11308,11388,11812,11822,11892,12336,12341,12351,12593,12855,13107,13364,13616,13621,13631,14135,14397,14896,14901,14911,15153,15420,15677,15924,16176,16181,16191,16448,16463,16608,16618,16623,16875,16962,16967,17122,17219,17379,17476,17486,17646,17728,17743,17888,17898,17903,17990,18242,18247,18402,20817,20907,20977,20987,21251,21331,21411,21491,21760,21775,21840,21845,21855,21920,21930,21935,22000,22015,22274,22279,22359,22434,24672,24687,25186,25191,25700,25710,26214,28704,28719,28784,28789,28799,29041,29218,29223,29303,29475,29555,29732,29742,29812,29984,29999,30064,30069,30079,30246,30498,30503,30583,34952,35032,35037,35289,35456,35466,35471,35536,35551,35723,35793,35803,35980,36060,36232,36312,36317,36494,36736,36746,36751,36816,36831,39321,39825,39835,40344,40349,40848,40863,43101,43176,43256,43261,43520,43535,43600,43605,43615,43680,43690,43695,43760,43775,44044,44124,44204,44284,44548,44558,44628,44718,47133,47288,47293,47545,47632,47637,47647,47792,47807,47889,48049,48059,48156,48316,48413,48568,48573,48660,48912,48917,48927,49072,49087,49344,49354,49359,49611,49858,50115,50382,50624,50634,50639,51138,51400,51904,51914,51919,52171,52428,52680,52942,53184,53194,53199,53643,53713,53723,54147,54227,54656,54666,54671,54736,54751,55170,55769,56203,56273,56283,56712,56792,56797,57216,57226,57231,57296,57311,57408,57423,57568,57578,57583,57922,57927,58082,58436,58446,58606,58950,59624,59968,59983,60128,60138,60143,60492,60652,60996,61006,61166,61440,61455,61520,61525,61535,61600,61610,61615,61680,61695,61777,61867,61937,61947,61954,61959,62039,62114,62211,62291,62371,62451,62468,62478,62548,62638,62720,62735,62800,62805,62815,62880,62890,62895,62960,62975,62982,63234,63239,63319,63394,63581,63656,63736,63741,63993,64000,64015,64080,64085,64095,64160,64170,64175,64240,64255,64337,64427,64497,64507,64524,64604,64684,64764,64861,64936,65016,65021,65028,65038,65108,65198,65280,65295,65360,65365,65375,65440,65450,65455,65520,65535]
def ee:List (Nat × Nat):=[(0,1),(15,4),(80,8),(85,8),(95,8),(240,4),(255,4),(337,8),(427,8),(497,8),(507,8),(599,8),(674,8),(931,8),(1011,8),(1295,8),(1360,4),(1365,8),(1375,8),(1440,4),(1450,8),(1455,8),(1520,8),(1535,8),(1879,4),(1954,8),(2553,4),(2897,8),(2987,8),(3057,8),(3067,8),(3855,4),(3925,8),(3935,8),(4080,2),(4095,4),(4529,8),(4539,8),(5043,8),(5407,4),(5567,8),(6585,8),(7089,4),(7099,8),(7453,8),(7608,4),(7613,8),(7957,8),(7967,8),(8127,8),(10365,8),(10869,8),(10879,8),(11892,2),(14397,8),(14911,8),(15420,4),(15677,8),(16191,8),(39321,2),(39835,8),(40863,4),(47133,2),(47293,8),(47807,8),(48059,4),(48573,4),(49087,8),(65535,1)]
def c9:List cx:=ee.flatMap fun p=>bk p.1 p.2
def ci (cs:List cx) (tbT tbB tbL tbR:bW) (ac:Nat):Int:=let ch:=Nat.sub 3 ac;let res:=cs.foldl (fun (acc:Nat × Nat) c=>if Nat.ble 6 (Nat.add c.cs00 ac) then acc else let az:=Nat.sub (Nat.sub 5 c.cs00) ac;let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR;let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB;let tb0:=dv aT aB c.dt0p c.dt1p 0;let tb1:=if Nat.ble 1 az then dv aT aB c.dt0p c.dt1p 1 else aA.zero;let tb2:=if Nat.ble 2 az then dv aT aB c.dt0p c.dt1p 2 else aA.zero;let tb3:=if Nat.ble 3 az then dv aT aB c.dt0p c.dt1p 3 else aA.zero;let tb4:=if Nat.ble 4 az then dv aT aB c.dt0p c.dt1p 4 else aA.zero;let tb5:=if Nat.ble 5 az then dv aT aB c.dt0p c.dt1p 5 else aA.zero;let lr0:=du aL aR c.dl0p c.dl1p 0;let lr1:=if Nat.ble 1 az then du aL aR c.dl0p c.dl1p 1 else aA.zero;let lr2:=if Nat.ble 2 az then du aL aR c.dl0p c.dl1p 2 else aA.zero;let lr3:=if Nat.ble 3 az then du aL aR c.dl0p c.dl1p 3 else aA.zero;let lr4:=if Nat.ble 4 az then du aL aR c.dl0p c.dl1p 4 else aA.zero;let lr5:=if Nat.ble 5 az then du aL aR c.dl0p c.dl1p 5 else aA.zero;let tbA:kQ aA:=⟨tb0,tb1,tb2,tb3,tb4,tb5⟩;let lrA:kQ aA:=⟨lr0,lr1,lr2,lr3,lr4,lr5⟩;let p0:=ii (Nat.add az 1) 0 fun u s=>Nat.add s (Nat.mul (tbA.get u).s00 (lrA.get (Nat.sub az u)).s00);let (p1,n1):=if Nat.ble 1 az&&Nat.ble 1 ch then fy az (p0,0) fun u s=>let (dp,dn):=ex (tbA.get u) (lrA.get (Nat.sub (Nat.sub az 1) u));(Nat.add s.1 dp,Nat.add s.2 dn) else (p0,0);let sub:=if Nat.ble 2 az&&Nat.ble 2 ch then let i4:=Nat.sub az 2;fy (Nat.add i4 1) (p1,n1) fun t0 s0=>let b0p:=Nat.add t0 c.dt0p;if Nat.ble b0p 4||Nat.ble 11 b0p then s0 else let b0:=Nat.sub b0p 5;fy (Nat.add (Nat.sub i4 t0) 1) s0 fun t1 s1=>let b1p:=Nat.add t1 c.dt1p;if Nat.ble b1p 4||Nat.ble 11 b1p then s1 else let b1:=Nat.sub b1p 5;if Nat.ble 6 (Nat.add b0 b1) then s1 else let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0;if !mt.nz||!mb.nz then s1 else fy (Nat.add (Nat.sub (Nat.sub i4 t0) t1) 1) s1 fun l0 s2=>let r0p:=Nat.add l0 c.dl0p;if Nat.ble r0p 4||Nat.ble 11 r0p then s2 else let r0:=Nat.sub r0p 5;fy (Nat.add (Nat.sub (Nat.sub (Nat.sub i4 t0) t1) l0) 1) s2 fun l1 s3=>let tc:=Nat.sub (Nat.sub (Nat.sub (Nat.sub az t0) t1) l0) l1;if Nat.ble (Nat.add ch 1) tc then s3 else let r1p:=Nat.add l1 c.dl1p;if Nat.ble r1p 4||Nat.ble 11 r1p then s3 else let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then s3 else let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0;if !ml.nz||!mr.nz then s3 else let (dp,dn):=if Nat.beq tc 2 then gQ mt mb ml mr else gR mt mb ml mr;(Nat.add s3.1 dp,Nat.add s3.2 dn) else (p1,n1);let sp:=Nat.mul c.mult sub.1;let sn:=Nat.mul c.mult sub.2;if c.pos then (Nat.add acc.1 sp,Nat.add acc.2 sn) else (Nat.add acc.1 sn,Nat.add acc.2 sp)) (0,0);Int.ofNat res.1-Int.ofNat res.2
def cI:Nat->Nat × Nat × Nat × Nat | 0=>(0,0,0,0) | 1=>(1,0,0,0) | 2=>(0,1,0,0) | 3=>(1,1,0,0) | 4=>(0,0,1,0) | 5=>(1,0,1,0) | 6=>(0,1,1,0) | 7=>(1,1,1,0) | 8=>(0,0,0,1) | 9=>(1,0,0,1) | 10=>(0,1,0,1) | 11=>(1,1,0,1) | 12=>(0,0,1,1) | 13=>(1,0,1,1) | 14=>(0,1,1,1) | _=>(1,1,1,1)
def gY (a b:Nat × Nat × Nat × Nat):Nat × Nat × Nat:=(Nat.add (Nat.add a.1 a.2.1) (Nat.add b.1 b.2.1),Nat.add (Nat.add a.2.1 a.2.2.1) (Nat.add b.2.1 b.2.2.1),Nat.add (Nat.add a.2.2.1 a.2.2.2) (Nat.add b.2.2.1 b.2.2.2))
def kT (r3 r2:Nat):Bool:=let a:=cI r3;let b:=cI r2;(Nat.beq a.1 a.2.1||Nat.beq a.1 b.1)&&(Nat.beq a.2.2.2 a.2.2.1||Nat.beq a.2.2.2 b.2.2.2)
def kU (r3 r2 r1:Nat):Bool:=let s2:=gY (cI r2) (cI r3);let s1:=gY (cI r1) (cI r2);Nat.beq (Nat.add s1.2.1 s2.1) (Nat.add s1.1 s2.2.1)&&Nat.beq (Nat.add s1.2.2 s2.1) (Nat.add s1.1 s2.2.2)
def mi (r3 r2 r1 r0:Nat):Bool:=let a:=cI r0;let b:=cI r1;let s0:=gY a b;let s1:=gY b (cI r2);let s2:=gY (cI r2) (cI r3);(Nat.beq a.1 a.2.1||Nat.beq a.1 b.1)&&(Nat.beq a.2.2.2 a.2.2.1||Nat.beq a.2.2.2 b.2.2.2)&&Nat.beq (Nat.add s1.2.1 s0.1) (Nat.add s1.1 s0.2.1)&&Nat.beq (Nat.add s1.2.2 s0.1) (Nat.add s1.1 s0.2.2)&&Nat.beq (Nat.add s2.2.1 s0.1) (Nat.add s2.1 s0.2.1)&&Nat.beq (Nat.add s2.2.2 s0.1) (Nat.add s2.1 s0.2.2)&&Nat.ble s0.1 5
def hO:List Nat:=(List.range 16).flatMap fun r3=>(List.range 16).flatMap fun r2=>if kT r3 r2 then (List.range 16).flatMap fun r1=>if kU r3 r2 r1 then ((List.range 16).filter fun r0=>mi r3 r2 r1 r0).map fun r0=>16*(16*(16*r3+r2)+r1)+r0 else [] else []
theorem j3:hO=aV:=by decide +kernel
def kt:Int × Bool:=let tp2:=bZ fun brLi cc=>cT (d4 brLi cc);(ci c9 tp2 tp2 tp2 tp2 0,bJ tp2)
def jM:Int × Bool:=let tp3:=bZ fun brLi cc=>cT (gZ (d4 brLi cc));(ci c9 tp3 tp3 tp3 tp3 0,bJ tp3)
def ie:Int × Bool:=let eH:=bZ fun brLi cc=>cT (gr (d4 brLi cc));(ci c9 eH eH eH eH 1,bJ eH)
def gK:Int × Bool:=let dE:=bZ fun brLi cc=>cT (fJ (d4 brLi cc));(ci c9 dE dE dE dE 1,bJ dE)
def jL:Int × Bool:=(jM.1+(ie.1-gK.1),jM.2&&ie.2&&gK.2)
theorem nd:kt=(9716,true):=by decide +kernel
theorem lT:jM=(40336,true):=by decide +kernel
theorem kY:ie=(7278,true):=by decide +kernel
theorem kG:gK=(4478,true):=by decide +kernel
theorem nf:jL=(43136,true):=by unfold jL;rw [lT,kY,kG];rfl
def bU {h w:ℕ} (p q:Fin h × Fin w):Prop:=(p.1=q.1∧(p.2.val+1=q.2.val∨q.2.val+1=p.2.val))∨(p.2=q.2∧(p.1.val+1=q.1.val∨q.1.val+1=p.1.val))
def aW {h w:ℕ} (x:Fin h->Fin w->Bool):Prop:=∀ r c:Fin 3,(univ.filter (fun p:Fin h × Fin w=>r.val≤ p.1.val∧p.1.val< r.val+(h-2)∧c.val≤ p.2.val∧p.2.val< c.val+(w-2)∧x p.1 p.2=true)).card=5
def bg {h w:ℕ} (x:Fin h->Fin w->Bool):Prop:=∀ p:Fin h × Fin w,∃ q:Fin h × Fin w,bU p q∧x q.1 q.2=x p.1 p.2
def ke (h w:ℕ):Type:={x:Fin h->Fin w->Bool // aW x∧bg x}
noncomputable instance (h w:ℕ):Fintype (ke h w):=by
 classical
 unfold ke;exact inferInstance
def bs {m:ℕ} (a b:Fin 3) (x:Fin (m+4)->Fin (m+4)->Bool):Finset (Fin (m+4) × Fin (m+4)):=univ.filter fun p=>a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧x p.1 p.2=true
lemma d5 {m:ℕ} {a b:Fin 3} {x:Fin (m+4)->Fin (m+4)->Bool} {p} :
   p∈bs a b x↔a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧x p.1 p.2=true:=by
 simp [bs]
def jp {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool):Finset (Fin (m+4) × Fin (m+4)):=univ.filter fun p=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧x p.1 p.2=true
def bQ {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool):ℕ:=(jp x).card
lemma eZ {m:ℕ} (hm:2≤ m) (x:Fin (m+4)->Fin (m+4)->Bool)
   (hB:aW x) (hT:∀ p:Fin (m+4) × Fin (m+4),x p.1 p.2=true->∃ q,bU p q∧x q.1 q.2=true)
   (i j:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2)
   (hj1:1≤ j.val) (hj2:j.val≤ m+2) (h0:x i j=false) :
   ∃ q:Fin (m+4) × Fin (m+4),bU (i,j) q∧x q.1 q.2=false:=by
 have hbc:∀ a b:Fin 3,(bs a b x).card=5:=fun a b=>by simpa [bs] using hB a b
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
   have:=hall pS (Or.inr ⟨rfl,Or.inl (by rfl)⟩)
   cases h:x pS.1 pS.2 <;> simp_all
 have hW:x pW.1 pW.2=true:=by
   have:=hall pW (Or.inl ⟨rfl,Or.inr (by show j.val-1+1=j.val;omega)⟩)
   cases h:x pW.1 pW.2 <;> simp_all
 have hE:x pE.1 pE.2=true:=by
   have:=hall pE (Or.inl ⟨rfl,Or.inl (by rfl)⟩)
   cases h:x pE.1 pE.2 <;> simp_all
 obtain ⟨qN,hadjN,hqN⟩:=hT pN hN;obtain ⟨qS,hadjS,hqS⟩:=hT pS hS;obtain ⟨qW,hadjW,hqW⟩:=hT pW hW;obtain ⟨qE,hadjE,hqE⟩:=hT pE hE
 have dB:∀ q,x q.1 q.2=true->(bU pN q∨bU pS q∨bU pW q∨bU pE q)->q ∉ ({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4)))∧q≠(i,j):=by
   intro q hqt hadj;constructor
   . simp only [mem_insert,mem_singleton,not_or]
     rcases hadj with h | h | h | h
     all_goals
       rcases h with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;>
       . refine ⟨?_,?_,?_,?_⟩ <;> intro heq <;>
         have h1':=congrArg (fun p:Fin (m+4) × Fin (m+4)=>p.1.val) heq <;>
         have h2':=congrArg (fun p:Fin (m+4) × Fin (m+4)=>p.2.val) heq <;>
         have ha:=congrArg Fin.val h1 <;>
         dsimp only [pN,pS,pW,pE] at*<;> omega
   . intro heq;subst heq;rw [h0] at hqt;exact Bool.noConfusion hqt
 let a:Fin 3:=if i.val=1 then 0 else if i.val=m+2 then 2 else 1
 let b:Fin 3:=if j.val=1 then 0 else if j.val=m+2 then 2 else 1
 have nL:({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4))).card=4:=by
   have h1:pN≠pS:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pS] at this;omega
   have h2:pN≠pW:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pW] at this;omega
   have h3:pN≠pE:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pE] at this;omega
   have h4:pS≠pW:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pS,pW] at this;omega
   have h5:pS≠pE:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pS,pE] at this;omega
   have h6:pW≠pE:=fun h=>by have:=congrArg (fun p=>p.2.val) h;dsimp [pW,pE] at this;omega
   simp [h1,h2,h3,h4,h5,h6]
 have oP:∀ (a' b':Fin 3),a'.val≤ i.val-1->i.val+1< a'.val+(m+2)->b'.val≤ j.val-1->j.val+1< b'.val+(m+2)->({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4)))⊆bs a' b' x:=by
   intro a' b' ha1 ha2 hb1 hb2 q hq;simp only [mem_insert,mem_singleton] at hq;simp only [bs,mem_filter,mem_univ,true_and];rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [pN,pS,pW,pE] <;>
     first | exact ⟨by omega,by omega,by omega,by omega,hN⟩ | exact ⟨by omega,by omega,by omega,by omega,hS⟩ | exact ⟨by omega,by omega,by omega,by omega,hW⟩ | exact ⟨by omega,by omega,by omega,by omega,hE⟩
 have d7:∀ (a' b':Fin 3) (u v:Fin (m+4) × Fin (m+4)),a'.val≤ i.val-1->i.val+1< a'.val+(m+2)->b'.val≤ j.val-1->j.val+1< b'.val+(m+2)->u∈bs a' b' x->v∈bs a' b' x->u ∉ ({pN,pS,pW,pE}:Finset _)->v ∉ ({pN,pS,pW,pE}:Finset _)->u≠v->False:=by
   intro a' b' u v ha1 ha2 hb1 hb2 hu hv hu4 hv4 huv
   have kc:insert u (insert v ({pN,pS,pW,pE}:Finset _))⊆bs a' b' x:=by
     intro w hw;rcases mem_insert.mp hw with rfl | hw
     . exact hu
     . rcases mem_insert.mp hw with rfl | hw
       . exact hv
       . exact oP a' b' ha1 ha2 hb1 hb2 hw
   have hc:=card_le_card kc;rw [card_insert_of_notMem (by simp [huv,hu4]),card_insert_of_notMem hv4,nL,hbc a' b'] at hc;omega
 have nl:∀ q,q≠(i,j)->bU pN q->bU pS q->False:=by
   intro q hne h1 h2;rcases h1 with ⟨a1,b1 | b1⟩ | ⟨a1,b1 | b1⟩ <;> rcases h2 with ⟨a2,b2 | b2⟩ | ⟨a2,b2 | b2⟩ <;>
   . have ha1:=congrArg Fin.val a1;have ha2:=congrArg Fin.val a2
     dsimp only [pN,pS] at *
     first | omega | exact hne (Prod.ext (Fin.ext (by dsimp only;omega)) (Fin.ext (by dsimp only;omega)))
 have nh:∀ q,q≠(i,j)->bU pW q->bU pE q->False:=by
   intro q hne h1 h2;rcases h1 with ⟨a1,b1 | b1⟩ | ⟨a1,b1 | b1⟩ <;> rcases h2 with ⟨a2,b2 | b2⟩ | ⟨a2,b2 | b2⟩ <;>
   . have ha1:=congrArg Fin.val a1;have ha2:=congrArg Fin.val a2
     dsimp only [pW,pE] at *
     first | omega | exact hne (Prod.ext (Fin.ext (by dsimp only;omega)) (Fin.ext (by dsimp only;omega)))
 have lO:a.val≤ i.val-1∧i.val+1< a.val+(m+2):=by
   dsimp only [a];split_ifs <;> simp <;> omega
 have lQ:b.val≤ j.val-1∧j.val+1< b.val+(m+2):=by
   dsimp only [b];split_ifs <;> simp <;> omega
 have dk:∀ q,x q.1 q.2=true->a.val≤ q.1.val->q.1.val< a.val+(m+2)->b.val≤ q.2.val->q.2.val< b.val+(m+2)->q∈bs a b x:=by
   intro q hq h1 h2 h3 h4;simp [bs,hq,h1,h2,h3,h4]
 have my:qN∈bs a b x∨(i.val=2∧qN=(⟨0,by omega⟩,j)):=by
   by_cases h:qN∈bs a b x
   . exact Or.inl h
   . right
     rcases hadjN with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply dk qN hqN
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
     . exfalso;apply h;apply dk qN hqN
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
     . exfalso;apply h;apply dk qN hqN
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
     . have hq2:qN.2=j:=h1.symm
       dsimp [pN] at h2
       have ha1:a.val≤ qN.1.val->False:=by
         intro hge;apply h;apply dk qN hqN hge (by omega) (by rw [hq2];omega) (by rw [hq2];omega)
       have jT:i.val=2∧qN.1.val=0:=by
         by_cases hc1:i.val=1
         . omega
         . by_cases hc2:i.val=m+2
           . have ha2:a.val=2:=by dsimp only [a];rw [if_neg hc1,if_pos hc2];rfl
             exfalso;exact ha1 (by omega)
           . have ha2:a.val=1:=by dsimp only [a];rw [if_neg hc1,if_neg hc2];rfl
             have hlt:qN.1.val< 1:=by by_contra hge;exact ha1 (by omega)
             omega
       exact ⟨jT.1,Prod.ext (Fin.ext jT.2) hq2⟩
 have mC:qS∈bs a b x∨(i.val=m+1∧qS=(⟨m+3,by omega⟩,j)):=by
   by_cases h:qS∈bs a b x
   . exact Or.inl h
   . right
     rcases hadjS with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply dk qS hqS
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
     . exfalso;apply h;apply dk qS hqS
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
     . have hq2:qS.2=j:=h1.symm
       dsimp [pS] at h2
       have ha2:qS.1.val< a.val+(m+2)->False:=by
         intro hlt;apply h;apply dk qS hqS (by omega) hlt (by rw [hq2];omega) (by rw [hq2];omega)
       have jT:i.val=m+1∧qS.1.val=m+3:=by
         by_cases hc1:i.val=1
         . have ha0:a.val=0:=by dsimp only [a];rw [if_pos hc1];rfl
           exfalso;exact ha2 (by omega)
         . by_cases hc2:i.val=m+2
           . have:=qS.1.isLt;omega
           . have ha1':a.val=1:=by dsimp only [a];rw [if_neg hc1,if_neg hc2];rfl
             have hge:m+3≤ qS.1.val:=by by_contra hlt;exact ha2 (by omega)
             have:=qS.1.isLt;omega
       exact ⟨jT.1,Prod.ext (Fin.ext jT.2) hq2⟩
     . exfalso;apply h;apply dk qS hqS
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
 have k5:qW∈bs a b x∨(j.val=2∧qW=(i,⟨0,by omega⟩)):=by
   by_cases h:qW∈bs a b x
   . exact Or.inl h
   . right
     rcases hadjW with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply dk qW hqW
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
     . have hq1:qW.1=i:=h1.symm
       dsimp [pW] at h2
       have hb1:b.val≤ qW.2.val->False:=by
         intro hge;apply h;apply dk qW hqW (by rw [hq1];omega) (by rw [hq1];omega) hge (by omega)
       have jX:j.val=2∧qW.2.val=0:=by
         by_cases hc1:j.val=1
         . omega
         . by_cases hc2:j.val=m+2
           . have hb2:b.val=2:=by dsimp only [b];rw [if_neg hc1,if_pos hc2];rfl
             exfalso;exact hb1 (by omega)
           . have hb2:b.val=1:=by dsimp only [b];rw [if_neg hc1,if_neg hc2];rfl
             have hlt:qW.2.val< 1:=by by_contra hge;exact hb1 (by omega)
             omega
       exact ⟨jX.1,Prod.ext hq1 (Fin.ext jX.2)⟩
     . exfalso;apply h;apply dk qW hqW
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
     . exfalso;apply h;apply dk qW hqW
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
 have k6:qE∈bs a b x∨(j.val=m+1∧qE=(i,⟨m+3,by omega⟩)):=by
   by_cases h:qE∈bs a b x
   . exact Or.inl h
   . right
     rcases hadjE with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . have hq1:qE.1=i:=h1.symm
       dsimp [pE] at h2
       have hb2:qE.2.val< b.val+(m+2)->False:=by
         intro hlt;apply h;apply dk qE hqE (by rw [hq1];omega) (by rw [hq1];omega) (by omega) hlt
       have jX:j.val=m+1∧qE.2.val=m+3:=by
         by_cases hc1:j.val=1
         . have hb0:b.val=0:=by dsimp only [b];rw [if_pos hc1];rfl
           exfalso;exact hb2 (by omega)
         . by_cases hc2:j.val=m+2
           . have:=qE.2.isLt;omega
           . have hb1':b.val=1:=by dsimp only [b];rw [if_neg hc1,if_neg hc2];rfl
             have hge:m+3≤ qE.2.val:=by by_contra hlt;exact hb2 (by omega)
             have:=qE.2.isLt;omega
       exact ⟨jX.1,Prod.ext hq1 (Fin.ext jX.2)⟩
     . exfalso;apply h;apply dk qE hqE
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
     . exfalso;apply h;apply dk qE hqE
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
     . exfalso;apply h;apply dk qE hqE
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
 have n5:qN∈bs a b x->qS∈bs a b x->False:=by
   intro h1 h2;have h1':=dB qN hqN (Or.inl hadjN);have h2':=dB qS hqS (Or.inr (Or.inl hadjS))
   by_cases heq:qN=qS
   . exact nl qN h1'.2 hadjN (heq ▸ hadjS)
   . exact d7 a b qN qS lO.1 lO.2 lQ.1 lQ.2 h1 h2 h1'.1 h2'.1 heq
 have mI:qW∈bs a b x->qE∈bs a b x->False:=by
   intro h1 h2;have h1':=dB qW hqW (Or.inr (Or.inr (Or.inl hadjW)));have h2':=dB qE hqE (Or.inr (Or.inr (Or.inr hadjE)))
   by_cases heq:qW=qE
   . exact nh qW h1'.2 hadjW (heq ▸ hadjE)
   . exact d7 a b qW qE lO.1 lO.2 lQ.1 lQ.2 h1 h2 h1'.1 h2'.1 heq
 rcases my with hNin | ⟨hi_2,hqN_eq⟩
 . rcases mC with hSin | ⟨hi_m1,hqS_eq⟩
   . exact n5 hNin hSin
   . rcases k5 with hWin | ⟨hj_2,hqW_eq⟩
     . rcases k6 with hEin | ⟨hj_m1,hqE_eq⟩
       . exact mI hWin hEin
       ·
         exact d7 2 2 qS qE (by show 2≤ _;omega) (by show _< 2+_;omega) (by show 2≤ _;omega) (by show _< 2+_;omega)
           (by simp only [bs,mem_filter,mem_univ,true_and,Fin.val_two];exact ⟨by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,hqS⟩)
           (by simp only [bs,mem_filter,mem_univ,true_and,Fin.val_two];exact ⟨by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,hqE⟩)
           (dB qS hqS (Or.inr (Or.inl hadjS))).1
           (dB qE hqE (Or.inr (Or.inr (Or.inr hadjE)))).1
           (by rw [hqS_eq,hqE_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
     ·
       exact d7 2 0 qS qW (by show 2≤ _;omega) (by show _< 2+_;omega) (by show 0≤ _;omega) (by show _< 0+_;omega)
         (by simp only [d5,Fin.val_two,Fin.val_zero];exact ⟨by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,Nat.zero_le _,by rw [hqS_eq];dsimp;omega,hqS⟩)
         (by simp only [d5,Fin.val_two,Fin.val_zero];exact ⟨by rw [hqW_eq];dsimp;omega,by rw [hqW_eq];dsimp;omega,Nat.zero_le _,by rw [hqW_eq];dsimp;omega,hqW⟩)
         (dB qS hqS (Or.inr (Or.inl hadjS))).1
         (dB qW hqW (Or.inr (Or.inr (Or.inl hadjW)))).1
         (by rw [hqS_eq,hqW_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
 . rcases k5 with hWin | ⟨hj_2,hqW_eq⟩
   . rcases k6 with hEin | ⟨hj_m1,hqE_eq⟩
     . exact mI hWin hEin
     ·
       exact d7 0 2 qN qE (by show 0≤ _;omega) (by show _< 0+_;omega) (by show 2≤ _;omega) (by show _< 2+_;omega)
         (by simp only [d5,Fin.val_zero,Fin.val_two];exact ⟨Nat.zero_le _,by rw [hqN_eq];dsimp;omega,by rw [hqN_eq];dsimp;omega,by rw [hqN_eq];dsimp;omega,hqN⟩)
         (by simp only [d5,Fin.val_zero,Fin.val_two];exact ⟨Nat.zero_le _,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,hqE⟩)
         (dB qN hqN (Or.inl hadjN)).1
         (dB qE hqE (Or.inr (Or.inr (Or.inr hadjE)))).1
         (by rw [hqN_eq,hqE_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
   ·
     exact d7 0 0 qN qW (by show 0≤ _;omega) (by show _< 0+_;omega) (by show 0≤ _;omega) (by show _< 0+_;omega)
       (by simp only [d5,Fin.val_zero];exact ⟨Nat.zero_le _,by rw [hqN_eq];dsimp;omega,Nat.zero_le _,by rw [hqN_eq];dsimp;omega,hqN⟩)
       (by simp only [d5,Fin.val_zero];exact ⟨Nat.zero_le _,by rw [hqW_eq];dsimp;omega,Nat.zero_le _,by rw [hqW_eq];dsimp;omega,hqW⟩)
       (dB qN hqN (Or.inl hadjN)).1
       (dB qW hqW (Or.inr (Or.inr (Or.inl hadjW)))).1
       (by rw [hqN_eq,hqW_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
def aq (r:ℕ) (f:ℕ->ℕ):ℕ:=∑ a1∈range (r+1),f a1*B1 ^ a1
def as (k:ℕ) (f:ℕ->ℕ->ℕ->ℕ):ℕ:=∑ a0∈range (k+1),aq (k-a0) (fun a1=>f a0 a1 (k-a0-a1))*B6 ^ a0
def ap (f:ℕ->ℕ->ℕ->ℕ):bd:=⟨as 0 f,as 1 f,as 2 f,as 3 f,as 4 f,as 5 f⟩
def bD.getC (p:bD):ℕ->ℕ
 | 0=>p.c0 | 1=>p.c1 | 2=>p.c2 | 3=>p.c3 | _=>0
def bz.getM (m:bz) (i j:Fin 3):bD:=match i.val,j.val with
 | 0,0=>m.m00 | 0,1=>m.m01 | 0,2=>m.m02
 | 1,0=>m.m10 | 1,1=>m.m11 | 1,2=>m.m12
 | 2,0=>m.m20 | 2,1=>m.m21 | _,_=>m.m22
lemma cf:0< B1:=by decide
lemma ob:B6=B1 ^ 6:=by decide
lemma me:B7=B6*B1:=by decide
lemma bf:0< B6:=by decide
lemma aS {a B:ℕ} (ha:a< B) (q:ℕ) :
   Nat.mod (a+q*B) B=a:=by
 change (a+q*B) % B=a;rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
lemma aF (a b:ℕ):Nat.add a b=a+b:=rfl
lemma aO {a B:ℕ} (hB:0< B) (ha:a< B) (q:ℕ) :
   Nat.div (a+q*B) B=q:=by
 change (a+q*B) / B=q;rw [Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt ha,Nat.zero_add]
lemma aw {a q B:ℕ} (hB:0< B) (h:a+q*B=0):a=0∧q=0:=by
 have ha:a=0:=by omega
 have hqB:q*B=0:=by omega
 exact ⟨ha,(Nat.mul_eq_zero.mp hqB).resolve_right (Nat.ne_of_gt hB)⟩
lemma iG:∀ (r:ℕ) (f:ℕ->ℕ),(∀ a ≤ r,f a< B1)->aq r f< B1 ^ (r+1)
 | 0,f,hf=>by
     unfold aq;simp only [Nat.zero_add,range_one,sum_singleton,pow_zero,mul_one,pow_one];exact hf 0 le_rfl
 | r+1,f,hf=>by
     unfold aq;rw [sum_range_succ];have ih:=iG r f (fun a ha=>hf a (by omega));have hr:f (r+1)+1≤ B1:=hf (r+1) le_rfl;have qf:B1 ^ (r+1+1)=B1*B1 ^ (r+1):=by rw [pow_succ']
     unfold aq at ih
     calc ∑ x∈range (r+1),f x*B1 ^ x+f (r+1)*B1 ^ (r+1)
        < B1 ^ (r+1)+f (r+1)*B1 ^ (r+1):=by omega
       _=(f (r+1)+1)*B1 ^ (r+1):=by ring
       _≤ B1*B1 ^ (r+1):=Nat.mul_le_mul_right _ hr
       _=B1 ^ (r+1+1):=qf.symm
lemma ba {r:ℕ} (hr:r≤ 5) {f:ℕ->ℕ} (hf:∀ a ≤ r,f a< B1) :
   aq r f< B6:=by
 rw [ob];exact lt_of_lt_of_le (iG r f hf) (Nat.pow_le_pow_right (by decide) (by omega))
lemma aM (r:ℕ) (f:ℕ->ℕ) :
   aq r f=0↔∀ a ≤ r,f a=0:=by
 unfold aq;rw [sum_eq_zero_iff];constructor
 . intro h a ha
   have h0:=h a (mem_range.mpr (by omega));exact (Nat.mul_eq_zero.mp h0).resolve_right (pow_ne_zero a (by decide))
 . intro h a ha
   rw [h a (by have:=mem_range.mp ha;omega),zero_mul]
lemma aZ (k:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   as k f=0↔∀ a0 a1,a0+a1≤ k->f a0 a1 (k-a0-a1)=0:=by
 unfold as;rw [sum_eq_zero_iff];constructor
 . intro h a0 a1 hle
   have h0:=h a0 (mem_range.mpr (by omega));have hr:aq (k-a0) (fun a1=>f a0 a1 (k-a0-a1))=0:=(Nat.mul_eq_zero.mp h0).resolve_right (pow_ne_zero a0 (by decide));exact (aM _ _).mp hr a1 (by omega)
 . intro h a0 ha0
   have ha0':a0≤ k:=by have:=mem_range.mp ha0;omega
   have hr:aq (k-a0) (fun a1=>f a0 a1 (k-a0-a1))=0:=(aM _ _).mpr (fun a1 ha1=>h a0 a1 (by omega));rw [hr,zero_mul]
lemma e9 {c0 c1:ℕ} (h0:c0< B1) :
   fC (c0+c1*B1)=(c0,c1):=by
 unfold fC
 by_cases hz:Nat.beq (c0+c1*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw cf hz with ⟨hc0,hc1⟩;rw [hc0,hc1]
 . rw [if_neg hz,aS h0,aO cf h0]
lemma dM {c0 c1 c2:ℕ} (h0:c0< B1) (h1:c1< B1) :
   gh (c0+(c1+c2*B1)*B1)=(c0,c1,c2):=by
 unfold gh
 by_cases hz:Nat.beq (c0+(c1+c2*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw cf hz with ⟨hc0,hq⟩;rcases aw cf hq with ⟨hc1,hc2⟩;rw [hc0,hc1,hc2]
 . rw [if_neg hz];dsimp only
   rw [aS h0,aO cf h0,aS h1,aO cf h1]
lemma dN {c0 c1 c2 c3:ℕ} (h0:c0< B1) (h1:c1< B1) (h2:c2< B1) :
   gM (c0+(c1+(c2+c3*B1)*B1)*B1)=(c0,c1,c2,c3):=by
 unfold gM
 by_cases hz:Nat.beq (c0+(c1+(c2+c3*B1)*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw cf hz with ⟨hc0,hq1⟩;rcases aw cf hq1 with ⟨hc1,hq2⟩;rcases aw cf hq2 with ⟨hc2,hc3⟩;rw [hc0,hc1,hc2,hc3]
 . rw [if_neg hz];dsimp only
   rw [aS h0,aO cf h0,aS h1,aO cf h1,aS h2,aO cf h2]
lemma fa {c0 c1 c2 c3 c4:ℕ} (h0:c0< B1) (h1:c1< B1) (h2:c2< B1) (h3:c3< B1) :
   iR (c0+(c1+(c2+(c3+c4*B1)*B1)*B1)*B1)=(c0,c1,c2,c3,c4):=by
 unfold iR
 by_cases hz:Nat.beq (c0+(c1+(c2+(c3+c4*B1)*B1)*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw cf hz with ⟨hc0,hq1⟩;rcases aw cf hq1 with ⟨hc1,hq2⟩;rcases aw cf hq2 with ⟨hc2,hq3⟩;rcases aw cf hq3 with ⟨hc3,hc4⟩;rw [hc0,hc1,hc2,hc3,hc4]
 . rw [if_neg hz];dsimp only
   rw [aS h0,aO cf h0,aS h1,aO cf h1,aS h2,aO cf h2,aS h3,aO cf h3]
lemma kV {c0 c1 c2 c3 c4 c5:ℕ}
   (h0:c0< B1) (h1:c1< B1) (h2:c2< B1) (h3:c3< B1) (h4:c4< B1) :
   jQ (c0+(c1+(c2+(c3+(c4+c5*B1)*B1)*B1)*B1)*B1)=(c0,c1,c2,c3,c4,c5):=by
 unfold jQ
 by_cases hz:Nat.beq (c0+(c1+(c2+(c3+(c4+c5*B1)*B1)*B1)*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw cf hz with ⟨hc0,hq1⟩;rcases aw cf hq1 with ⟨hc1,hq2⟩;rcases aw cf hq2 with ⟨hc2,hq3⟩;rcases aw cf hq3 with ⟨hc3,hq4⟩;rcases aw cf hq4 with ⟨hc4,hc5⟩;rw [hc0,hc1,hc2,hc3,hc4,hc5]
 . rw [if_neg hz];dsimp only
   rw [aS h0,aO cf h0,aS h1,aO cf h1,aS h2,aO cf h2,aS h3,aO cf h3,aS h4,aO cf h4]
lemma cG (f:ℕ->ℕ):aq 0 f=f 0:=by
 unfold aq;simp
lemma ck (f:ℕ->ℕ):aq 1 f=f 0+f 1*B1:=by
 unfold aq;simp [sum_range_succ]
lemma bX (f:ℕ->ℕ):aq 2 f=f 0+(f 1+f 2*B1)*B1:=by
 unfold aq;simp [sum_range_succ];ring
lemma cm (f:ℕ->ℕ):aq 3 f=f 0+(f 1+(f 2+f 3*B1)*B1)*B1:=by
 unfold aq;simp [sum_range_succ];ring
lemma dd (f:ℕ->ℕ) :
   aq 4 f=f 0+(f 1+(f 2+(f 3+f 4*B1)*B1)*B1)*B1:=by
 unfold aq;simp [sum_range_succ];ring
lemma iF (f:ℕ->ℕ) :
   aq 5 f=f 0+(f 1+(f 2+(f 3+(f 4+f 5*B1)*B1)*B1)*B1)*B1:=by
 unfold aq;simp [sum_range_succ];ring
lemma fg (f:ℕ->ℕ->ℕ->ℕ):as 0 f=f 0 0 0:=by
 unfold as;simp [cG]
lemma fh (f:ℕ->ℕ->ℕ->ℕ) :
   as 1 f=aq 1 (fun a1=>f 0 a1 (1-a1))+f 1 0 0*B6:=by
 unfold as;simp [sum_range_succ,cG]
lemma fi (f:ℕ->ℕ->ℕ->ℕ) :
   as 2 f=aq 2 (fun a1=>f 0 a1 (2-a1))+(aq 1 (fun a1=>f 1 a1 (1-a1))+f 2 0 0*B6)*B6:=by
 unfold as;simp [sum_range_succ,cG];ring
lemma g0 (f:ℕ->ℕ->ℕ->ℕ) :
   as 3 f=aq 3 (fun a1=>f 0 a1 (3-a1))+(aq 2 (fun a1=>f 1 a1 (2-a1))+(aq 1 (fun a1=>f 2 a1 (1-a1))+f 3 0 0*B6)*B6)*B6:=by
 unfold as;simp [sum_range_succ,cG];ring
lemma g1 (f:ℕ->ℕ->ℕ->ℕ) :
   as 4 f=aq 4 (fun a1=>f 0 a1 (4-a1))+(aq 3 (fun a1=>f 1 a1 (3-a1))+(aq 2 (fun a1=>f 2 a1 (2-a1))+(aq 1 (fun a1=>f 3 a1 (1-a1))+f 4 0 0*B6)*B6)*B6)*B6:=by
 unfold as;simp [sum_range_succ,cG];ring
lemma g2 (f:ℕ->ℕ->ℕ->ℕ) :
   as 5 f=aq 5 (fun a1=>f 0 a1 (5-a1))+(aq 4 (fun a1=>f 1 a1 (4-a1))+(aq 3 (fun a1=>f 2 a1 (3-a1))+(aq 2 (fun a1=>f 3 a1 (2-a1))+(aq 1 (fun a1=>f 4 a1 (1-a1))+f 5 0 0*B6)*B6)*B6)*B6)*B6:=by
 unfold as;simp [sum_range_succ,cG];ring
lemma im {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=1->f a0 a1 ec< B1) :
   lk (as 1 f)=(f 0 0 1,f 0 1 0,f 1 0 0):=by
 have hr0:aq 1 (fun a1=>f 0 a1 (1-a1))< B6:=ba (by omega) (fun a ha=>hb 0 a (1-a) (by omega));unfold lk
 by_cases hz:Nat.beq (as 1 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aZ] at hz
   rw [hz 0 0 (by omega),hz 0 1 (by omega),hz 1 0 (by omega)]
 . rw [if_neg hz,fh];dsimp only
   rw [aS hr0,aO bf hr0,ck,e9 (hb 0 0 1 rfl)]
lemma io {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=2->f a0 a1 ec< B1) :
   ll (as 2 f)=⟨f 0 0 2,f 0 1 1,f 0 2 0,f 1 0 1,f 1 1 0,f 2 0 0⟩:=by
 have hr0:aq 2 (fun a1=>f 0 a1 (2-a1))< B6:=ba (by omega) (fun a ha=>hb 0 a (2-a) (by omega));have hr1:aq 1 (fun a1=>f 1 a1 (1-a1))< B6:=ba (by omega) (fun a ha=>hb 1 a (1-a) (by omega));unfold ll
 by_cases hz:Nat.beq (as 2 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aZ] at hz
   rw [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 2 0 (by omega)]
 . rw [if_neg hz,fi];dsimp only
   rw [aS hr0,aO bf hr0,bX,dM (hb 0 0 2 rfl) (hb 0 1 1 rfl)];dsimp only;split_ifs with hq1
   . rw [Nat.beq_eq] at hq1;rcases aw bf hq1 with ⟨h1,h2⟩
     rw [aM] at h1;rw [h1 0 (by omega),h1 1 (by omega),h2]
   . rw [aS hr1,aO bf hr1,ck,e9 (hb 1 0 1 rfl)]
lemma ip {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=3->f a0 a1 ec< B1) :
   lm (as 3 f)=((f 0 0 3,f 0 1 2,f 0 2 1,f 0 3 0),(f 1 0 2,f 1 1 1,f 1 2 0),(f 2 0 1,f 2 1 0),f 3 0 0):=by
 have hr0:aq 3 (fun a1=>f 0 a1 (3-a1))< B6:=ba (by omega) (fun a ha=>hb 0 a (3-a) (by omega));have hr1:aq 2 (fun a1=>f 1 a1 (2-a1))< B6:=ba (by omega) (fun a ha=>hb 1 a (2-a) (by omega));have hr2:aq 1 (fun a1=>f 2 a1 (1-a1))< B6:=ba (by omega) (fun a ha=>hb 2 a (1-a) (by omega));unfold lm
 by_cases hz:Nat.beq (as 3 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aZ] at hz
   simp only [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 0 3 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 1 2 (by omega),hz 2 0 (by omega),hz 2 1 (by omega),hz 3 0 (by omega)]
 . rw [if_neg hz,g0];dsimp only
   rw [aS hr0,aO bf hr0,cm,dN (hb 0 0 3 rfl) (hb 0 1 2 rfl) (hb 0 2 1 rfl)];split_ifs with hq1 hq2
   . rw [Nat.beq_eq] at hq1;rcases aw bf hq1 with ⟨h1,hq⟩
     rcases aw bf hq with ⟨h2,h3⟩;rw [aM] at h1 h2;simp only [h1 0 (by omega),h1 1 (by omega),h1 2 (by omega),h2 0 (by omega),h2 1 (by omega),h3]
   . rw [aO bf hr1] at hq2
     rw [aS hr1,bX,dM (hb 1 0 2 rfl) (hb 1 1 1 rfl)];rw [Nat.beq_eq] at hq2;rcases aw bf hq2 with ⟨h2,h3⟩;rw [aM] at h2;simp only [h2 0 (by omega),h2 1 (by omega),h3]
   . rw [aS hr1,aO bf hr1,bX,dM (hb 1 0 2 rfl) (hb 1 1 1 rfl),aS hr2,aO bf hr2,ck,e9 (hb 2 0 1 rfl)]
lemma iq {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=4->f a0 a1 ec< B1) :
   ln (as 4 f)=((f 0 0 4,f 0 1 3,f 0 2 2,f 0 3 1,f 0 4 0),(f 1 0 3,f 1 1 2,f 1 2 1,f 1 3 0),(f 2 0 2,f 2 1 1,f 2 2 0),(f 3 0 1,f 3 1 0),f 4 0 0):=by
 have hr0:aq 4 (fun a1=>f 0 a1 (4-a1))< B6:=ba (by omega) (fun a ha=>hb 0 a (4-a) (by omega));have hr1:aq 3 (fun a1=>f 1 a1 (3-a1))< B6:=ba (by omega) (fun a ha=>hb 1 a (3-a) (by omega));have hr2:aq 2 (fun a1=>f 2 a1 (2-a1))< B6:=ba (by omega) (fun a ha=>hb 2 a (2-a) (by omega));have hr3:aq 1 (fun a1=>f 3 a1 (1-a1))< B6:=ba (by omega) (fun a ha=>hb 3 a (1-a) (by omega));unfold ln
 by_cases hz:Nat.beq (as 4 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aZ] at hz
   simp only [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 0 3 (by omega),hz 0 4 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 1 2 (by omega),hz 1 3 (by omega),hz 2 0 (by omega),hz 2 1 (by omega),hz 2 2 (by omega),hz 3 0 (by omega),hz 3 1 (by omega),hz 4 0 (by omega)]
 . rw [if_neg hz,g1];dsimp only
   rw [aS hr0,aO bf hr0,dd,fa (hb 0 0 4 rfl) (hb 0 1 3 rfl) (hb 0 2 2 rfl) (hb 0 3 1 rfl)];split_ifs with hq1 hq2 hq3
   . rw [Nat.beq_eq] at hq1;rcases aw bf hq1 with ⟨h1,hq1'⟩
     rcases aw bf hq1' with ⟨h2,hq2'⟩;rcases aw bf hq2' with ⟨h3,h4⟩;rw [aM] at h1 h2 h3;simp only [h1 0 (by omega),h1 1 (by omega),h1 2 (by omega),h1 3 (by omega),h2 0 (by omega),h2 1 (by omega),h2 2 (by omega),h3 0 (by omega),h3 1 (by omega),h4]
   . rw [aO bf hr1] at hq2
     rw [aS hr1,cm,dN (hb 1 0 3 rfl) (hb 1 1 2 rfl) (hb 1 2 1 rfl)];rw [Nat.beq_eq] at hq2;rcases aw bf hq2 with ⟨h2,hq2'⟩;rcases aw bf hq2' with ⟨h3,h4⟩;rw [aM] at h2 h3;simp only [h2 0 (by omega),h2 1 (by omega),h2 2 (by omega),h3 0 (by omega),h3 1 (by omega),h4]
   . rw [aO bf hr1,aO bf hr2] at hq3
     rw [aS hr1,aO bf hr1,cm,dN (hb 1 0 3 rfl) (hb 1 1 2 rfl) (hb 1 2 1 rfl),aS hr2,bX,dM (hb 2 0 2 rfl) (hb 2 1 1 rfl)];rw [Nat.beq_eq] at hq3;rcases aw bf hq3 with ⟨h3,h4⟩;rw [aM] at h3;simp only [h3 0 (by omega),h3 1 (by omega),h4]
   . rw [aS hr1,aO bf hr1,cm,dN (hb 1 0 3 rfl) (hb 1 1 2 rfl) (hb 1 2 1 rfl),aS hr2,aO bf hr2,bX,dM (hb 2 0 2 rfl) (hb 2 1 1 rfl),aS hr3,aO bf hr3,ck,e9 (hb 3 0 1 rfl)]
lemma ir {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=5->f a0 a1 ec< B1) :
   lo (as 5 f)=((f 0 0 5,f 0 1 4,f 0 2 3,f 0 3 2,f 0 4 1,f 0 5 0),(f 1 0 4,f 1 1 3,f 1 2 2,f 1 3 1,f 1 4 0),(f 2 0 3,f 2 1 2,f 2 2 1,f 2 3 0),(f 3 0 2,f 3 1 1,f 3 2 0),(f 4 0 1,f 4 1 0),f 5 0 0):=by
 have hr0:aq 5 (fun a1=>f 0 a1 (5-a1))< B6:=ba (by omega) (fun a ha=>hb 0 a (5-a) (by omega));have hr1:aq 4 (fun a1=>f 1 a1 (4-a1))< B6:=ba (by omega) (fun a ha=>hb 1 a (4-a) (by omega));have hr2:aq 3 (fun a1=>f 2 a1 (3-a1))< B6:=ba (by omega) (fun a ha=>hb 2 a (3-a) (by omega));have hr3:aq 2 (fun a1=>f 3 a1 (2-a1))< B6:=ba (by omega) (fun a ha=>hb 3 a (2-a) (by omega));have hr4:aq 1 (fun a1=>f 4 a1 (1-a1))< B6:=ba (by omega) (fun a ha=>hb 4 a (1-a) (by omega));unfold lo
 by_cases hz:Nat.beq (as 5 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aZ] at hz
   simp only [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 0 3 (by omega),hz 0 4 (by omega),hz 0 5 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 1 2 (by omega),hz 1 3 (by omega),hz 1 4 (by omega),hz 2 0 (by omega),hz 2 1 (by omega),hz 2 2 (by omega),hz 2 3 (by omega),hz 3 0 (by omega),hz 3 1 (by omega),hz 3 2 (by omega),hz 4 0 (by omega),hz 4 1 (by omega),hz 5 0 (by omega)]
 . rw [if_neg hz,g2];dsimp only
   rw [aS hr0,aO bf hr0,iF,kV (hb 0 0 5 rfl) (hb 0 1 4 rfl) (hb 0 2 3 rfl) (hb 0 3 2 rfl) (hb 0 4 1 rfl)];split_ifs with hq1 hq2 hq3 hq4
   . rw [Nat.beq_eq] at hq1;rcases aw bf hq1 with ⟨h1,hq1'⟩
     rcases aw bf hq1' with ⟨h2,hq2'⟩;rcases aw bf hq2' with ⟨h3,hq3'⟩;rcases aw bf hq3' with ⟨h4,h5⟩;rw [aM] at h1 h2 h3 h4;simp only [h1 0 (by omega),h1 1 (by omega),h1 2 (by omega),h1 3 (by omega),h1 4 (by omega),h2 0 (by omega),h2 1 (by omega),h2 2 (by omega),h2 3 (by omega),h3 0 (by omega),h3 1 (by omega),h3 2 (by omega),h4 0 (by omega),h4 1 (by omega),h5]
   . rw [aO bf hr1] at hq2
     rw [aS hr1,dd,fa (hb 1 0 4 rfl) (hb 1 1 3 rfl) (hb 1 2 2 rfl) (hb 1 3 1 rfl)];rw [Nat.beq_eq] at hq2;rcases aw bf hq2 with ⟨h2,hq2'⟩;rcases aw bf hq2' with ⟨h3,hq3'⟩;rcases aw bf hq3' with ⟨h4,h5⟩;rw [aM] at h2 h3 h4;simp only [h2 0 (by omega),h2 1 (by omega),h2 2 (by omega),h2 3 (by omega),h3 0 (by omega),h3 1 (by omega),h3 2 (by omega),h4 0 (by omega),h4 1 (by omega),h5]
   . rw [aO bf hr1,aO bf hr2] at hq3
     rw [aS hr1,aO bf hr1,dd,fa (hb 1 0 4 rfl) (hb 1 1 3 rfl) (hb 1 2 2 rfl) (hb 1 3 1 rfl),aS hr2,cm,dN (hb 2 0 3 rfl) (hb 2 1 2 rfl) (hb 2 2 1 rfl)];rw [Nat.beq_eq] at hq3;rcases aw bf hq3 with ⟨h3,hq3'⟩;rcases aw bf hq3' with ⟨h4,h5⟩;rw [aM] at h3 h4;simp only [h3 0 (by omega),h3 1 (by omega),h3 2 (by omega),h4 0 (by omega),h4 1 (by omega),h5]
   . rw [aO bf hr1,aO bf hr2,aO bf hr3] at hq4
     rw [aS hr1,aO bf hr1,dd,fa (hb 1 0 4 rfl) (hb 1 1 3 rfl) (hb 1 2 2 rfl) (hb 1 3 1 rfl),aS hr2,aO bf hr2,cm,dN (hb 2 0 3 rfl) (hb 2 1 2 rfl) (hb 2 2 1 rfl),aS hr3,bX,dM (hb 3 0 2 rfl) (hb 3 1 1 rfl)];rw [Nat.beq_eq] at hq4;rcases aw bf hq4 with ⟨h4,h5⟩;rw [aM] at h4;simp only [h4 0 (by omega),h4 1 (by omega),h5]
   . rw [aS hr1,aO bf hr1,dd,fa (hb 1 0 4 rfl) (hb 1 1 3 rfl) (hb 1 2 2 rfl) (hb 1 3 1 rfl),aS hr2,aO bf hr2,cm,dN (hb 2 0 3 rfl) (hb 2 1 2 rfl) (hb 2 2 1 rfl),aS hr3,aO bf hr3,bX,dM (hb 3 0 2 rfl) (hb 3 1 1 rfl),aS hr4,aO bf hr4,ck,e9 (hb 4 0 1 rfl)]
lemma fD {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec≤ 5->f a0 a1 ec< B1)
   {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 5) (hec:ec≤ 3) :
   ((cw (ap f)).getA a0 a1).getC ec=f a0 a1 ec:=by
 have ha0:a0≤ 5:=by omega
 have ha1:a1≤ 5:=by omega
 unfold cw
 by_cases hz:(ap f).isZero=true
 . rw [if_pos hz]
   unfold bd.isZero ap at hz;rw [Nat.beq_eq] at hz;change ((as 0 f+as 1 f)+(as 2 f+as 3 f))+(as 4 f+as 5 f)=0 at hz;have h0:as 0 f=0:=by omega
   have h1:as 1 f=0:=by omega
   have h2:as 2 f=0:=by omega
   have h3:as 3 f=0:=by omega
   have h4:as 4 f=0:=by omega
   have h5:as 5 f=0:=by omega
   rw [aZ] at h0 h1 h2 h3 h4 h5
   have hfe:f a0 a1 ec=0:=by
     have hk:a0+a1+ec=0∨a0+a1+ec=1∨a0+a1+ec=2∨a0+a1+ec=3∨a0+a1+ec=4∨a0+a1+ec=5:=by omega
     rcases hk with h | h | h | h | h | h
     . have:=h0 a0 a1 (by omega);rwa [show 0-a0-a1=ec by omega] at this
     . have:=h1 a0 a1 (by omega);rwa [show 1-a0-a1=ec by omega] at this
     . have:=h2 a0 a1 (by omega);rwa [show 2-a0-a1=ec by omega] at this
     . have:=h3 a0 a1 (by omega);rwa [show 3-a0-a1=ec by omega] at this
     . have:=h4 a0 a1 (by omega);rwa [show 4-a0-a1=ec by omega] at this
     . have:=h5 a0 a1 (by omega);rwa [show 5-a0-a1=ec by omega] at this
   rw [hfe]
   interval_cases a0 <;> interval_cases a1 <;> interval_cases ec <;> (try omega) <;> rfl
 . rw [if_neg hz];dsimp only [ap]
   rw [im (fun x y z h=>hb x y z (by omega)),io (fun x y z h=>hb x y z (by omega)),ip (fun x y z h=>hb x y z (by omega)),iq (fun x y z h=>hb x y z (by omega)),ir (fun x y z h=>hb x y z (by omega)),fg]
   interval_cases a0 <;> interval_cases a1 <;> interval_cases ec <;> (try omega) <;> rfl
def bz.NzValid (m:bz):Prop:=m.nz=false->∀ (i j:Fin 3) (ec:ℕ),ec≤ 3->(m.getM i j).getC ec=0
lemma bz.nzValid_zero:bz.zero.NzValid:=by
 intro _ i j ec _;fin_cases i <;> fin_cases j <;> interval_cases ec <;> rfl
lemma bz.nzValid_mkMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22:bD) :
   (bo a00 a01 a02 a10 a11 a12 a20 a21 a22).NzValid:=by
 intro hnz i j ec hec;unfold bo at hnz;simp only [Bool.not_eq_false',Nat.beq_eq,bD.sum4,aF] at hnz
 fin_cases i <;> fin_cases j <;> interval_cases ec <;> simp only [bz.getM,bD.getC,bo] <;> omega
lemma iw (a0 a1 ec:ℕ):(cu.zeroPoly.getA a0 a1).getC ec=0:=by
 unfold cu.zeroPoly cu.getA;have h0:bD.zero.getC ec=0:=by cases ec with | zero=>rfl | succ e=>cases e with | zero=>rfl | succ e=>cases e with | zero=>rfl | succ e=>cases e <;> rfl
 split <;> exact h0
lemma ia (a0 a1:ℕ):cu.zeroMat3.getA a0 a1=bz.zero:=by
 unfold cu.zeroMat3 cu.getA;split <;> rfl
lemma iy (u00 u01 u02 u10 u11 u12 u20 u21 u22:cu bD)
   (a0 a1:ℕ) (ha:a0+a1≤ 5) (i j:Fin 3) :
   let arr:cu bz:=⟨bo u00.x0 u01.x0 u02.x0 u10.x0 u11.x0 u12.x0 u20.x0 u21.x0 u22.x0,bo u00.x1 u01.x1 u02.x1 u10.x1 u11.x1 u12.x1 u20.x1 u21.x1 u22.x1,bo u00.x2 u01.x2 u02.x2 u10.x2 u11.x2 u12.x2 u20.x2 u21.x2 u22.x2,bo u00.x3 u01.x3 u02.x3 u10.x3 u11.x3 u12.x3 u20.x3 u21.x3 u22.x3,bo u00.x4 u01.x4 u02.x4 u10.x4 u11.x4 u12.x4 u20.x4 u21.x4 u22.x4,bo u00.x5 u01.x5 u02.x5 u10.x5 u11.x5 u12.x5 u20.x5 u21.x5 u22.x5,bo u00.x6 u01.x6 u02.x6 u10.x6 u11.x6 u12.x6 u20.x6 u21.x6 u22.x6,bo u00.x7 u01.x7 u02.x7 u10.x7 u11.x7 u12.x7 u20.x7 u21.x7 u22.x7,bo u00.x8 u01.x8 u02.x8 u10.x8 u11.x8 u12.x8 u20.x8 u21.x8 u22.x8,bo u00.x9 u01.x9 u02.x9 u10.x9 u11.x9 u12.x9 u20.x9 u21.x9 u22.x9,bo u00.x10 u01.x10 u02.x10 u10.x10 u11.x10 u12.x10 u20.x10 u21.x10 u22.x10,bo u00.x11 u01.x11 u02.x11 u10.x11 u11.x11 u12.x11 u20.x11 u21.x11 u22.x11,bo u00.x12 u01.x12 u02.x12 u10.x12 u11.x12 u12.x12 u20.x12 u21.x12 u22.x12,bo u00.x13 u01.x13 u02.x13 u10.x13 u11.x13 u12.x13 u20.x13 u21.x13 u22.x13,bo u00.x14 u01.x14 u02.x14 u10.x14 u11.x14 u12.x14 u20.x14 u21.x14 u22.x14,bo u00.x15 u01.x15 u02.x15 u10.x15 u11.x15 u12.x15 u20.x15 u21.x15 u22.x15,bo u00.x16 u01.x16 u02.x16 u10.x16 u11.x16 u12.x16 u20.x16 u21.x16 u22.x16,bo u00.x17 u01.x17 u02.x17 u10.x17 u11.x17 u12.x17 u20.x17 u21.x17 u22.x17,bo u00.x18 u01.x18 u02.x18 u10.x18 u11.x18 u12.x18 u20.x18 u21.x18 u22.x18,bo u00.x19 u01.x19 u02.x19 u10.x19 u11.x19 u12.x19 u20.x19 u21.x19 u22.x19,bo u00.x20 u01.x20 u02.x20 u10.x20 u11.x20 u12.x20 u20.x20 u21.x20 u22.x20⟩
   (arr.getA a0 a1).getM i j=(match i.val,j.val with
      | 0,0=>u00 | 0,1=>u01 | 0,2=>u02
      | 1,0=>u10 | 1,1=>u11 | 1,2=>u12
      | 2,0=>u20 | 2,1=>u21 | _,_=>u22).getA a0 a1∧(arr.getA a0 a1).NzValid:=by
 have ha0:a0≤ 5:=by omega
 have ha1:a1≤ 5:=by omega
 dsimp only
 interval_cases a0 <;> interval_cases a1 <;> (try omega) <;>
   exact ⟨by fin_cases i <;> fin_cases j <;> rfl,bz.nzValid_mkMat3 _ _ _ _ _ _ _ _ _⟩
lemma jm (v00 v01 v02 v10 v11 v12 v20 v21 v22:bd)
   (f:Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (hv:∀ i j:Fin 3,(match i.val,j.val with
     | 0,0=>v00 | 0,1=>v01 | 0,2=>v02
     | 1,0=>v10 | 1,1=>v11 | 1,2=>v12
     | 2,0=>v20 | 2,1=>v21 | _,_=>v22)=ap (f i j))
   (hb:∀ i j a0 a1 ec,a0+a1+ec≤ 5->f i j a0 a1 ec< B1)
   {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 5) (hec:ec≤ 3) (i j:Fin 3) :
   let c:=cq ⟨v00,v01,v02⟩ ⟨v10,v11,v12⟩ ⟨v20,v21,v22⟩
   ((c.getA a0 a1).getM i j).getC ec=f i j a0 a1 ec∧(c.getA a0 a1).NzValid:=by
 dsimp only;unfold cq
 by_cases hz:v00.isZero&&v01.isZero&&v02.isZero&&v10.isZero&&v11.isZero&&v12.isZero&&v20.isZero&&v21.isZero&&v22.isZero
 . rw [if_pos hz]
   have jR:(ap (f i j)).isZero=true:=by
     simp only [Bool.and_eq_true] at hz;rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,kR⟩,er⟩,ev⟩,h20⟩,j6⟩,jq⟩;have hvi:=hv i j
     fin_cases i <;> fin_cases j <;> (dsimp only at hvi;rw [← hvi];assumption)
   have oV:=fD (hb i j) ha hec
   have h0:((cw (ap (f i j))).getA a0 a1).getC ec=0:=by
     unfold cw;rw [if_pos jR,iw]
   rw [h0] at oV;rw [ia];exact ⟨by rw [← oV];exact bz.nzValid_zero rfl i j ec hec,bz.nzValid_zero⟩
 . rw [if_neg hz];dsimp only
   rcases iy (cw v00) (cw v01) (cw v02)
     (cw v10) (cw v11) (cw v12) (cw v20) (cw v21) (cw v22)
     a0 a1 (by omega) i j with ⟨hm,hnz⟩
   refine ⟨?_,hnz⟩;rw [hm];have hvi:=hv i j
   fin_cases i <;> fin_cases j <;>
     (simp only at hvi ⊢;rw [hvi];exact fD (hb _ _) ha hec)
lemma jK (r:ℕ):aq r (fun _=>0)=0:=by
 unfold aq;simp
lemma j4 (r:ℕ) (f g:ℕ->ℕ) :
   aq r (fun a=>f a+g a)=aq r f+aq r g:=by
 unfold aq;simp [add_mul,sum_add_distrib]
lemma i9 (k:ℕ):as k (fun _ _ _=>0)=0:=by
 unfold as;simp [jK]
lemma jw (k:ℕ) (f g:ℕ->ℕ->ℕ->ℕ) :
   as k (fun a0 a1 ec=>f a0 a1 ec+g a0 a1 ec)=as k f+as k g:=by
 unfold as;simp only [j4,add_mul,sum_add_distrib]
lemma gx:ap (fun _ _ _=>0)=bd.zero:=by
 simp [ap,bd.zero,i9]
lemma et (f g:ℕ->ℕ->ℕ->ℕ) :
   bd.add (ap f) (ap g)=ap (fun a0 a1 ec=>f a0 a1 ec+g a0 a1 ec):=by
 simp only [bd.add,ap,jw];rfl
def eD (b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ):ℕ->ℕ->ℕ->ℕ:=fun a0 a1 ec=>if b0≤ a0∧b1≤ a1∧dec≤ ec then f (a0-b0) (a1-b1) (ec-dec) else 0
lemma jx (r b1:ℕ) (f:ℕ->ℕ) :
   aq r (fun a1=>if b1≤ a1 then f (a1-b1) else 0)=if b1≤ r then aq (r-b1) f*B1 ^ b1 else 0:=by
 unfold aq;split_ifs with hle
 . rw [sum_mul]
   have jZ:∑ a1∈range (r+1),(if b1≤ a1 then f (a1-b1) else 0)*B1 ^ a1=∑ a1∈(range (r+1)).filter (fun a1=>b1≤ a1),f (a1-b1)*B1 ^ a1:=by
     rw [sum_filter];refine sum_congr rfl fun a _=>by split_ifs <;> simp
   rw [jZ];symm;refine sum_nbij' (fun a=>a+b1) (fun a=>a-b1) ?_ ?_ ?_ ?_ ?_
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a _;simp
   . intro a ha;simp only [mem_filter,mem_range] at ha;omega
   . intro a _;simp only [Nat.add_sub_cancel];rw [pow_add];ring
 . apply sum_eq_zero;intro a ha;simp only [mem_range] at ha
   dsimp only;rw [if_neg (by omega),zero_mul]
lemma jy (r m:ℕ) (hm:m≤ r) (f:ℕ->ℕ) :
   aq r (fun a1=>if a1≤ m then f a1 else 0)=aq m f:=by
 unfold aq
 have kc:range (m+1)⊆range (r+1):=by
   intro a ha;simp only [mem_range] at ha ⊢;omega
 rw [← sum_subset kc]
 . refine sum_congr rfl fun a ha=>?_
   simp only [mem_range] at ha;dsimp only;rw [if_pos (by omega)]
 . intro a ha hna;simp only [mem_range] at ha hna;dsimp only;rw [if_neg (by omega),zero_mul]
lemma iE (k b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   as k (eD b0 b1 dec f)=if b0+b1+dec≤ k then
       as (k-(b0+b1+dec)) f*(B6 ^ b0*B1 ^ b1)
     else 0:=by
 unfold as eD;split_ifs with hle
 . rw [sum_mul]
   have jZ:∑ a0∈range (k+1),aq (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
         then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)*B6 ^ a0=∑ a0∈(range (k+1)).filter (fun a0=>b0≤ a0∧a0+b1+dec≤ k),aq (k-a0-dec-b1) (fun a1=>f (a0-b0) a1 (k-a0-dec-b1-a1))*B1 ^ b1*B6 ^ a0:=by
     rw [sum_filter];refine sum_congr rfl fun a0 ha0=>?_;simp only [mem_range] at ha0;split_ifs with ha
     . have h1:aq (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
           then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=aq (k-a0) (fun a1=>if a1≤ k-a0-dec
             then (if b1≤ a1 then f (a0-b0) (a1-b1) (k-a0-dec-a1) else 0) else 0):=by
         unfold aq;refine sum_congr rfl fun a1 ha1=>?_;simp only [mem_range] at ha1;dsimp only
         by_cases h1:b1≤ a1 <;> by_cases h2:a1≤ k-a0-dec
         . rw [if_pos (by omega),if_pos h2,if_pos h1,show k-a0-a1-dec=k-a0-dec-a1 by omega]
         . rw [if_neg (by omega),if_neg h2]
         . rw [if_neg (by omega),if_pos h2,if_neg h1]
         . rw [if_neg (by omega),if_neg h2]
       have h2:aq (k-a0-dec) (fun a1=>if b1≤ a1
           then f (a0-b0) (a1-b1) (k-a0-dec-b1-(a1-b1)) else 0)=aq (k-a0-dec) (fun a1=>if b1≤ a1
             then f (a0-b0) (a1-b1) (k-a0-dec-a1) else 0):=by
         unfold aq;refine sum_congr rfl fun a1 _=>?_;dsimp only;split_ifs with hb1
         . rw [show k-a0-dec-b1-(a1-b1)=k-a0-dec-a1 by omega]
         . rfl
       rw [h1,jy (k-a0) (k-a0-dec) (by omega),← h2,jx (k-a0-dec) b1 (fun a1=>f (a0-b0) a1 (k-a0-dec-b1-a1)),if_pos (by omega)]
     . suffices aq (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
           then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=0 by rw [this,zero_mul]
       rw [aM];intro a1 ha1;rw [if_neg (by omega)]
   rw [jZ];symm;refine sum_nbij' (fun a=>a+b0) (fun a=>a-b0) ?_ ?_ ?_ ?_ ?_
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a _;simp
   . intro a ha;simp only [mem_filter,mem_range] at ha;omega
   . intro a ha;simp only [mem_range] at ha
     simp only [Nat.add_sub_cancel];rw [show k-(a+b0)-dec-b1=k-(b0+b1+dec)-a by omega,pow_add];ring
 . apply sum_eq_zero;intro a0 ha0;simp only [mem_range] at ha0
   suffices aq (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
       then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=0 by rw [this,zero_mul]
   rw [aM];intro a1 ha1;rw [if_neg (by omega)]
lemma cj (b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   ap (eD b0 b1 dec f)=⟨if b0+b1+dec≤ 0 then as (0-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 1 then as (1-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 2 then as (2-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 3 then as (3-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 4 then as (4-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 5 then as (5-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0⟩:=by
 simp only [ap,iE]
lemma f8 (f):bd.sh1_0 (ap f)=ap (eD 0 0 1 f):=by
 rw [cj];simp [bd.sh1_0,ap]
lemma dV (f):bd.sh1_1 (ap f)=ap (eD 0 1 0 f):=by
 rw [cj];simp [bd.sh1_1,ap]
lemma f9 (f):bd.sh2_1 (ap f)=ap (eD 0 1 1 f):=by
 rw [cj];simp [bd.sh2_1,ap]
lemma dW (f):bd.sh1_2 (ap f)=ap (eD 1 0 0 f):=by
 rw [cj];simp [bd.sh1_2,ap]
lemma ga (f):bd.sh2_2 (ap f)=ap (eD 1 0 1 f):=by
 rw [cj];simp [bd.sh2_2,ap]
lemma dX (f):bd.sh2_3 (ap f)=ap (eD 1 1 0 f):=by
 rw [cj];simp [bd.sh2_3,ap,← me]
lemma gb (f):bd.sh3_3 (ap f)=ap (eD 1 1 1 f):=by
 rw [cj];simp [bd.sh3_3,ap,← me]
def bC (i:Fin 17):Bool × Bool × Bool × Bool × Bool × Bool:=match i.val with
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
def bT (i:Fin 7):Bool × Bool × Bool × Bool:=match i.val with
 | 0=>(false,false,false,false)
 | 1=>(true,false,false,false)
 | 2=>(true,false,true,false)
 | 3=>(false,true,false,false)
 | 4=>(false,true,true,false)
 | 5=>(false,true,false,true)
 | _=>(true,true,false,false)
def aH (i:Fin 3):Bool × Bool:=match i.val with
 | 0=>(false,false)
 | 1=>(true,false)
 | _=>(true,true)
inductive aD
 | plain | intReq | int2zReq | twoRow | twoRowHit | intOpt | intZero
 deriving DecidableEq
def jA (i:Fin 17):ℕ:=(bC i).1.toNat
def jB (i:Fin 17):ℕ:=(bC i).2.1.toNat
def pq (i:Fin 17):ℕ:=(bC i).2.2.1.toNat
def el (mode:aD) (di:Fin 17):ℕ:=match mode with
 | .plain | .int2zReq | .intOpt=>pq di
 | .intReq | .twoRow | .twoRowHit | .intZero=>0
def i8 (mode:aD) (di:Fin 17):ℕ:=match mode with
 | .int2zReq=>if (bC di).2.2.1 then 1 else 2
 | _=>1
def d9 (mode:aD) (si di:Fin 17):Bool:=
 let (p0,p1,p2,nd0,nd1,nd2):=bC si
 let (b0,b1,b2,dn0,dn1,dn2):=bC di
 let eM:=(!nd0||b0==p0)&&(!nd1||b1==p1)
 match mode with
 | .twoRow=>!p2&&!nd2&&!b2&&eM&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1))&&!dn2
 | .twoRowHit=>!p2&&!nd2&&!b2&&!b1&&eM&&(dn0==!(b0==b1||b0==p0))&&!dn1&&!dn2
 | .plain=>eM&&(!nd2||b2)&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&(dn2==(b2&&!b1&&!p2))
 | .intReq=>eM&&(!nd2||b2)&&b2&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
 | .int2zReq | .intOpt=>eM&&(!nd2||b2)&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
 | .intZero=>eM&&(!nd2||b2)&&!b2&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
def eX (c6:Fin 7) (cY:Fin 3) (si:Fin 17) (b0 b1:Bool):Bool:=
 let (p0,p1,p2,nd0,nd1,nd2):=bC si
 let (r0,r1,reqR0,reqR1):=bT c6
 let (cR,reqCR):=aH cY
 let n0:=!(b0==b1||b0==p0)
 let n1:=b1&&!b0&&!p1&&!cR
 let cRs:=cR&&(b1||p2)
 (!nd0||b0==p0)&&(!nd1||b1==p1)&&(!nd2||cR)&&(!n0||b0==r0)&&(!n1||b1==r1)&&(!reqR0||b0==r0)&&(!reqR1||b1==r1)&&(!reqCR||cRs)
def kw (cA:Fin 7) (cc:Fin 3) (b0 b1:Bool) (si:Fin 17):Bool:=
 let (p0,p1,reqL0,reqL1):=bT cA
 let (cL,reqCL):=aH cc
 let (sb0,sb1,sb2,sn0,sn1,sn2):=bC si
 (!reqL0||b0==p0)&&(!reqL1||b1==p1)&&(sb0==b0)&&(sb1==b1)&&(sb2==cL)&&(sn0==!(b0==b1||b0==p0))&&(sn1==(b1&&!b0&&!p1&&!cL))&&(sn2==(reqCL&&!b1))
def dj (cA:Fin 7) (cc:Fin 3) (si:Fin 17) (a0 a1 ec:ℕ):ℕ:=∑ b0:Bool,∑ b1:Bool,if kw cA cc b0 b1 si&&(a0==b0.toNat)&&(a1==b1.toNat)&&(ec==0) then 1 else 0
def eU (mode:aD) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) (a0 a1 ec:ℕ):ℕ:=i8 mode di*eD (jA di) (jB di) (el mode di)
   (fun x y z=>∑ si:Fin 17,if d9 mode si di then f si x y z else 0) a0 a1 ec
def dr (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c6:Fin 7) (cY:Fin 3) (a0 a1 ec:ℕ):ℕ:=∑ b0:Bool,∑ b1:Bool,eD b0.toNat b1.toNat 0
     (fun x y z=>∑ si:Fin 17,if eX c6 cY si b0 b1 then f si x y z else 0) a0 a1 ec
def bL (f:Fin 17->ℕ->ℕ->ℕ->ℕ):ej:=⟨ap (f 0),ap (f 1),ap (f 2),ap (f 3),ap (f 4),ap (f 5),ap (f 6),ap (f 7),ap (f 8),ap (f 9),ap (f 10),ap (f 11),ap (f 12),ap (f 13),ap (f 14),ap (f 15),ap (f 16)⟩
def dH {α:Type} (g:α->ℕ):List α->ℕ
 | []=>0
 | x :: xs=>xs.foldl (fun acc y=>acc+g y) (g x)
lemma jN {α:Type} (g:α->ℕ) (L:List α) :
   dH g L=(L.map g).sum:=by
 cases L with
 | nil=>rfl
 | cons x xs=>
     simp only [dH,List.map_cons,List.sum_cons]
     have h:∀ (acc:ℕ) (ys:List α),ys.foldl (fun a y=>a+g y) acc=acc+(ys.map g).sum:=by
       intro acc ys;induction ys generalizing acc with
       | nil=>simp
       | cons y ys ih=>simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih];omega
     exact h (g x) xs
lemma gk {α:Type} [DecidableEq α] (P:α->Bool) (g:α->ℕ) :
   ∀ (L:List α),L.Nodup->(∑ x∈L.toFinset,if P x then g x else 0)=((L.filter P).map g).sum
 | [],_=>by simp
 | x :: xs,hnd=>by
     rw [List.nodup_cons] at hnd;rw [List.toFinset_cons,sum_insert (by simp [hnd.1]),gk P g xs hnd.2];rw [List.filter_cons]
     cases hP:P x <;> simp
def cK:List (Fin 17):=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
lemma j5:List.finRange 17=cK:=by decide
lemma gj (P:Fin 17->Bool) (g:Fin 17->ℕ) :
   (∑ si:Fin 17,if P si then g si else 0)=dH g (cK.filter P):=by
 rw [jN,← j5,← gk P g (List.finRange 17) (List.nodup_finRange 17),List.toFinset_finRange]
lemma lp (b0 b1 dec c:ℕ) (f:ℕ->ℕ->ℕ->ℕ) (a0 a1 ec:ℕ) :
   eD b0 b1 dec (fun x y z=>c*f x y z) a0 a1 ec=c*eD b0 b1 dec f a0 a1 ec:=by
 unfold eD;split_ifs <;> simp
lemma kn (b0 b1 dec a0 a1 ec:ℕ) :
   eD b0 b1 dec (fun _ _ _=>0) a0 a1 ec=0:=by
 unfold eD;split_ifs <;> rfl
lemma lM (f:ℕ->ℕ->ℕ->ℕ) (a0 a1 ec:ℕ) :
   eD 0 0 0 f a0 a1 ec=f a0 a1 ec:=by
 unfold eD;simp
lemma it (mode:aD) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) :
   eU mode f di=eD (jA di) (jB di) (el mode di)
       (fun x y z=>i8 mode di*dH (fun si=>f si x y z)
         (cK.filter (fun si=>d9 mode si di))):=by
 funext a0 a1 ec;simp only [eU,lp,gj]
lemma gO (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c6:Fin 7) (cY:Fin 3) :
   dr f c6 cY=fun a0 a1 ec=>((eD 0 0 0 (fun x y z=>dH (fun si=>f si x y z) (cK.filter (fun si=>eX c6 cY si false false))) a0 a1 ec+eD 0 1 0 (fun x y z=>dH (fun si=>f si x y z) (cK.filter (fun si=>eX c6 cY si false true))) a0 a1 ec)+eD 1 0 0 (fun x y z=>dH (fun si=>f si x y z) (cK.filter (fun si=>eX c6 cY si true false))) a0 a1 ec)+eD 1 1 0 (fun x y z=>dH (fun si=>f si x y z) (cK.filter (fun si=>eX c6 cY si true true))) a0 a1 ec:=by
 funext a0 a1 ec;unfold dr;simp only [Fintype.sum_bool,Bool.toNat_false,Bool.toNat_true,gj];omega
def kp (wt x:ℕ):ℕ:=if wt=1 then x else wt*x
def jE (b0 b1 dec:ℕ) (g:ℕ->ℕ->ℕ->ℕ):ℕ->ℕ->ℕ->ℕ:=if b0=0∧b1=0∧dec=0 then g else eD b0 b1 dec g
def iS (mode:aD) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17):ℕ->ℕ->ℕ->ℕ:=match cK.filter (fun si=>d9 mode si di) with
 | []=>fun _ _ _=>0
 | x :: xs=>jE (jA di) (jB di) (el mode di)
       (fun a0 a1 ec=>kp (i8 mode di)
         (xs.foldl (fun acc y=>acc+f y a0 a1 ec) (f x a0 a1 ec)))
lemma eK (mode:aD) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) :
   eU mode f di=iS mode f di:=by
 rw [it];unfold iS
 cases hL:cK.filter (fun si=>d9 mode si di) with
 | nil=>
     funext a0 a1 ec;simp only [dH,mul_zero,kn]
 | cons x xs=>
     funext a0 a1 ec;unfold jE;split_ifs with h0
     . rcases h0 with ⟨hb0,hb1,hd⟩
       simp only [hb0,hb1,hd,lM,kp,dH];split_ifs with hw
       . rw [hw,one_mul]
       . rfl
     . simp only [kp,dH]
       split_ifs with hw
       . simp only [hw,one_mul]
       . rfl
def fw (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c6:Fin 7) (cY:Fin 3) (b0 b1:Bool) :
   Option (ℕ->ℕ->ℕ->ℕ):=match cK.filter (fun si=>eX c6 cY si b0 b1) with
 | []=>none
 | x :: xs=>some (jE b0.toNat b1.toNat 0
       (fun a0 a1 ec=>xs.foldl (fun acc y=>acc+f y a0 a1 ec) (f x a0 a1 ec)))
def gL:Option (ℕ->ℕ->ℕ->ℕ)->Option (ℕ->ℕ->ℕ->ℕ)->Option (ℕ->ℕ->ℕ->ℕ)
 | none,y=>y
 | some x,none=>some x
 | some x,some y=>some (fun a0 a1 ec=>x a0 a1 ec+y a0 a1 ec)
def ep:Option (ℕ->ℕ->ℕ->ℕ)->ℕ->ℕ->ℕ->ℕ
 | none=>fun _ _ _=>0
 | some x=>x
lemma j8 (x y:Option (ℕ->ℕ->ℕ->ℕ)) (a0 a1 ec:ℕ) :
   ep (gL x y) a0 a1 ec=ep x a0 a1 ec+ep y a0 a1 ec:=by
 cases x <;> cases y <;> simp [gL,ep]
lemma g5 (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c6:Fin 7) (cY:Fin 3)
   (b0 b1:Bool) (a0 a1 ec:ℕ) :
   ep (fw f c6 cY b0 b1) a0 a1 ec=eD b0.toNat b1.toNat 0
       (fun x y z=>dH (fun si=>f si x y z) (cK.filter (fun si=>eX c6 cY si b0 b1)))
       a0 a1 ec:=by
 unfold fw
 cases cK.filter (fun si=>eX c6 cY si b0 b1) with
 | nil=>simp [ep,dH,kn]
 | cons x xs=>
     simp only [ep,jE,dH]
     cases b0 <;> cases b1 <;> simp [lM]
def gN (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c6:Fin 7) (cY:Fin 3):ℕ->ℕ->ℕ->ℕ:=ep (gL (gL (gL
   (fw f c6 cY false false) (fw f c6 cY false true))
   (fw f c6 cY true false)) (fw f c6 cY true true))
lemma is (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c6:Fin 7) (cY:Fin 3) :
   dr f c6 cY=gN f c6 cY:=by
 rw [gO];funext a0 a1 ec;simp only [gN,j8,g5,Bool.toNat_false,Bool.toNat_true]
lemma ej.mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8
   a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 a14 b14 a15 b15 a16 b16:bd}
   (h0:a0=b0) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4)
   (h5:a5=b5) (h6:a6=b6) (h7:a7=b7) (h8:a8=b8) (h9:a9=b9)
   (kR:a10=b10) (er:a11=b11) (ev:a12=b12) (h13:a13=b13)
   (h14:a14=b14) (h15:a15=b15) (h16:a16=b16) :
   ej.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16=ej.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16:=by
 subst_vars;rfl
lemma jh (f):gZ (bL f)=bL (eU .plain f):=by
 simp only [gZ,lA,kR,er,ev,j6,jq,iK,mh,bL,et,f8,dV,f9,dW,ga,dX,gb,eK];apply ej.mk_eq <;> exact congrArg ap rfl
lemma iU (f):gr (bL f)=bL (eU .intOpt f):=by
 simp only [gr,lA,lZ,kR,er,ev,j6,jq,iK,mh,bL,← gx,et,f8,dV,f9,dW,ga,dX,gb,eK];apply ej.mk_eq <;> exact congrArg ap rfl
lemma iu (f):fJ (bL f)=bL (eU .intZero f):=by
 simp only [fJ,lA,lZ,er,ev,iK,bL,← gx,et,dV,dW,dX,eK];apply ej.mk_eq <;> exact congrArg ap rfl
lemma ig (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c6:Fin 7) (cY:Fin 3) :
   let a:=(cT (bL f)).get c6.val
   (match cY.val with | 0=>a.x0 | 1=>a.x1 | _=>a.x2)=ap (dr f c6 cY):=by
 fin_cases c6 <;> fin_cases cY <;>
   (simp only [cT,lA,er,ev,iK,gX.get,bL,et,dV,dW,dX,is];
    exact congrArg ap rfl)
lemma gF {cA:Fin 7} {cc:Fin 3} {si:Fin 17} {a0 a1 ec:ℕ}
   (h:1< a0∨1< a1∨0< ec):dj cA cc si a0 a1 ec=0:=by
 unfold dj;refine sum_eq_zero fun b0 _=>sum_eq_zero fun b1 _=>?_
 cases b0 <;> cases b1 <;> (simp only [Bool.toNat_false,Bool.toNat_true];split_ifs with hc <;> [skip;rfl])
 all_goals (simp only [Bool.and_eq_true,beq_iff_eq] at hc;omega)
lemma id (cA:Fin 7) (cc:Fin 3) (si:Fin 17) :
   ap (dj cA cc si)=⟨dj cA cc si 0 0 0,dj cA cc si 0 1 0*B1+dj cA cc si 1 0 0*B6,dj cA cc si 1 1 0*B7,0,0,0⟩:=by
 have hz:∀ a0 a1 ec,1< a0∨1< a1∨0< ec->dj cA cc si a0 a1 ec=0:=fun _ _ _ h=>gF h;unfold ap
 congr 1
 . exact fg _
 . rw [fh,ck,hz 0 0 1 (by omega),zero_add]
 . rw [fi,bX,ck,hz 0 0 2 (by omega),hz 0 1 1 (by omega),hz 0 2 0 (by omega),hz 1 0 1 (by omega),hz 2 0 0 (by omega),me];ring
 . rw [aZ];intro a0 a1 hle;exact hz a0 a1 (3-a0-a1) (by omega)
 . rw [aZ];intro a0 a1 hle;exact hz a0 a1 (4-a0-a1) (by omega)
 . rw [aZ];intro a0 a1 hle;exact hz a0 a1 (5-a0-a1) (by omega)
lemma bd.mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5:ℕ}
   (h0:a0=b0) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4) (h5:a5=b5) :
   bd.mk a0 a1 a2 a3 a4 a5=bd.mk b0 b1 b2 b3 b4 b5:=by
 subst_vars;rfl
lemma gc (cA:Fin 7) (cc:Fin 3) :
   d4 cA.val cc.val=bL (dj cA cc):=by
 fin_cases cA <;> fin_cases cc
 all_goals
   simp only [d4,lZ,bL,id,bd.zero];apply ej.mk_eq <;> (apply bd.mk_eq <;> decide +kernel)
def ds:List aD->(Fin 17->ℕ->ℕ->ℕ->ℕ)->(Fin 17->ℕ->ℕ->ℕ->ℕ)
 | [],f=>f
 | m :: ms,f=>ds ms (eU m f)
lemma jz (ms1 ms2:List aD) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) :
   ds (ms1 ++ ms2) f=ds ms2 (ds ms1 f):=by
 induction ms1 generalizing f with
 | nil=>rfl
 | cons m ms ih=>exact ih (eU m f)
def eV (b0 b1 b2 n0 n1 n2:Bool):Fin 17:=match b0,b1,b2,n0,n1,n2 with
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
def ew (mode:aD) (si:Fin 17) (col:Bool × Bool × Bool):Option (Fin 17):=
 let (p0,p1,p2,nd0,nd1,nd2):=bC si
 let (b0,b1,b2):=col
 let eM:=(!nd0||b0==p0)&&(!nd1||b1==p1)
 match mode with
 | .twoRow=>if !p2&&!nd2&&!b2&&eM then
       some (eV b0 b1 false (!(b0==b1||b0==p0)) (b1&&!b0&&!p1) false)
     else none
 | .twoRowHit=>if !p2&&!nd2&&!b2&&!b1&&eM then
       some (eV b0 false false (!(b0==false||b0==p0)) false false)
     else none
 | .plain=>if eM&&(!nd2||b2) then
       some (eV b0 b1 b2 (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!b2) (b2&&!b1&&!p2))
     else none
 | .intReq=>if eM&&(!nd2||b2)&&b2 then
       some (eV b0 b1 true (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&false) false)
     else none
 | .int2zReq | .intOpt=>if eM&&(!nd2||b2) then
       some (eV b0 b1 b2 (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!b2) false)
     else none
 | .intZero=>if eM&&(!nd2||b2)&&!b2 then
       some (eV b0 b1 false (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&true) false)
     else none
def go (cA:Fin 7) (cc:Fin 3) (col:Bool × Bool × Bool):Option (Fin 17):=
 let (p0,p1,reqL0,reqL1):=bT cA
 let (cL,reqCL):=aH cc
 let (b0,b1,b2):=col
 if b2==cL&&(!reqL0||b0==p0)&&(!reqL1||b1==p1) then
   some (eV b0 b1 cL (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!cL) (reqCL&&!b1))
 else none
lemma gP (b0 b1 b2 n0 n1 n2:Bool) (di:Fin 17)
   (h0:b0=b1->n0=false)
   (h1:(b1=false∨b0=true∨b2=true)->n1=false)
   (h2:(b2=false∨b1=true)->n2=false) :
   eV b0 b1 b2 n0 n1 n2=di↔(bC di).1=b0∧(bC di).2.1=b1∧(bC di).2.2.1=b2∧(bC di).2.2.2.1=n0∧(bC di).2.2.2.2.1=n1∧(bC di).2.2.2.2.2=n2:=by
 have hst:∀ (d:Fin 17),eV (bC d).1 (bC d).2.1 (bC d).2.2.1 (bC d).2.2.2.1 (bC d).2.2.2.2.1 (bC d).2.2.2.2.2=d:=by
   decide
 have nF:∀ (a0 a1 a2 m0 m1 m2:Bool),(a0=a1->m0=false)->(a1=false∨a0=true∨a2=true->m1=false)->(a2=false∨a1=true->m2=false)->bC (eV a0 a1 a2 m0 m1 m2)=(a0,a1,a2,m0,m1,m2):=by
   intro a0 a1 a2 m0 m1 m2;cases a0 <;> cases a1 <;> cases a2 <;> cases m0 <;> cases m1 <;> cases m2 <;> decide
 constructor
 . rintro rfl;have:=nF b0 b1 b2 n0 n1 n2 h0 h1 h2;simp [this]
 . rintro ⟨e0,e1,e2,e3,e4,e5⟩;rw [← e0,← e1,← e2,← e3,← e4,← e5,hst di]
lemma dg (cA:Fin 7) (cc:Fin 3) (col:Bool × Bool × Bool) (si:Fin 17) :
   (go cA cc col=some si)↔(col.2.2=(aH cc).1∧kw cA cc col.1 col.2.1 si=true):=by
 rcases col with ⟨b0,b1,b2⟩;have hcr:(aH cc).1=false->(aH cc).2=false:=by fin_cases cc <;> decide
 unfold go kw
 generalize bT cA=bt;rcases bt with ⟨p0,p1,reqL0,reqL1⟩
 generalize aH cc=ct at hcr ⊢;rcases ct with ⟨cL,reqCL⟩
 dsimp only at hcr ⊢;split_ifs with dR
 . rw [Option.some.injEq,gP _ _ _ _ _ _ si
     (by intro h;subst h;simp)
     (by rintro (h | h | h) <;> simp_all)
     (by rintro (h | h) <;> simp_all)]
   simp only [Bool.and_eq_true,beq_iff_eq] at dR ⊢
   tauto
 . simp only [false_iff,Bool.and_eq_true,beq_iff_eq] at dR ⊢
   tauto
lemma dh (mode:aD) (si:Fin 17) (col:Bool × Bool × Bool) (di:Fin 17) :
   (ew mode si col=some di)↔(col=((bC di).1,(bC di).2.1,(bC di).2.2.1)∧d9 mode si di=true):=by
 rcases col with ⟨b0,b1,b2⟩
 cases mode
 all_goals unfold ew d9
 all_goals generalize bC si=ts
 all_goals rcases ts with ⟨p0,p1,p2,nd0,nd1,nd2⟩
 all_goals dsimp only
 all_goals split_ifs with dR
 all_goals first | (generalize bC di=td;rcases td with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [false_iff,Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at dR ⊢;rintro ⟨⟨rfl,rfl,rfl⟩,h⟩;tauto) | (rw [Option.some.injEq,gP _ _ _ _ _ _ di (by intro h;cases h;simp) (by rintro (h | h | h) <;> (try cases h) <;> simp) (by rintro (h | h) <;> (try cases h) <;> simp)];generalize bC di=td;rcases td with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at dR ⊢;exact ⟨fun ⟨e0,e1,e2,e3,e4,e5⟩=>by rw [e0,e1,e2,e3,e4,e5];simp_all;try (cases b1 <;> cases b2 <;> cases p1 <;> simp_all),fun ⟨⟨rfl,rfl,rfl⟩,h⟩=>by simp_all⟩)
def gJ (mode:aD) (col:Bool × Bool × Bool):ℕ:=match mode with
 | .plain | .int2zReq | .intOpt=>col.2.2.toNat
 | .intReq | .twoRow | .twoRowHit | .intZero=>0
def jJ (mode:aD) (col:Bool × Bool × Bool):ℕ:=match mode with
 | .int2zReq=>if col.2.2 then 1 else 2
 | _=>1
def aI (cA:Fin 7) (cc:Fin 3) (aa:List aD)
   (s:Fin (aa.length+1)->Bool × Bool × Bool) :
   (k:ℕ)->k≤ aa.length->Option (Fin 17)
 | 0,_=>go cA cc (s ⟨0,by omega⟩)
 | k+1,hk=>Option.bind (aI cA cc aa s k (by omega))
       (fun si=>ew (aa.get ⟨k,hk⟩) si (s ⟨k+1,by omega⟩))
lemma gi (cA:Fin 7) (cc:Fin 3) (aa:List aD) (m:aD)
   (s:Fin (aa.length+1)->Bool × Bool × Bool)
   (s':Fin ((aa ++ [m]).length+1)->Bool × Bool × Bool)
   (hs:∀ i:Fin (aa.length+1),s' ⟨i.val,by simp only [List.length_append,List.length_singleton];omega⟩=s i)
   (k:ℕ) (hk:k≤ aa.length) :
   aI cA cc (aa ++ [m]) s' k (by simp only [List.length_append,List.length_singleton];omega)=aI cA cc aa s k hk:=by
 induction k with
 | zero=>
     unfold aI;have h0:=hs ⟨0,by omega⟩;dsimp only at h0;rw [h0]
 | succ k ih=>
     unfold aI;rw [ih (by omega)]
     have jS:(aa ++ [m]).get ⟨k,by simp only [List.length_append,List.length_singleton];omega⟩=aa.get ⟨k,hk⟩:=by
       simp [List.get_eq_getElem,List.getElem_append_left hk]
     have hsk:=hs ⟨k+1,by omega⟩;dsimp only at hsk;rw [jS,hsk]
def am {L:ℕ} (s:Fin L->Bool × Bool × Bool):ℕ:=∑ i:Fin L,(s i).1.toNat
def ak {L:ℕ} (s:Fin L->Bool × Bool × Bool):ℕ:=∑ i:Fin L,(s i).2.1.toNat
def dD (aa:List aD) (s:Fin (aa.length+1)->Bool × Bool × Bool):ℕ:=∑ k:Fin aa.length,gJ (aa.get k) (s ⟨k.val+1,by omega⟩)
def ey (aa:List aD) (s:Fin (aa.length+1)->Bool × Bool × Bool):ℕ:=∏ k:Fin aa.length,jJ (aa.get k) (s ⟨k.val+1,by omega⟩)
def aj (aa:List aD) (s:Fin (aa.length+2)->Bool × Bool × Bool):ℕ:=∑ k:Fin aa.length,gJ (aa.get k) (s ⟨k.val+1,by omega⟩)
def au (aa:List aD) (s:Fin (aa.length+2)->Bool × Bool × Bool):ℕ:=∏ k:Fin aa.length,jJ (aa.get k) (s ⟨k.val+1,by omega⟩)
def af (cA c6:Fin 7) (cc cY:Fin 3) (aa:List aD)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Bool:=
 let last:=s ⟨aa.length+1,by omega⟩
 (last.2.2==(aH cY).1)&&match aI cA cc aa (fun i=>s ⟨i.val,by omega⟩) aa.length le_rfl with
 | none=>false
 | some si=>eX c6 cY si last.1 last.2.1
lemma ji {n:ℕ} {α:Type} [Fintype α] (F:(Fin (n+1)->α)->ℕ) :
   (∑ s:Fin (n+1)->α,F s)=∑ p:(Fin n->α) × α,F (Fin.snoc p.1 p.2):=by
 let e:(Fin n->α) × α ≃ (Fin (n+1)->α):={ toFun:=fun p=>Fin.snoc p.1 p.2,invFun:=fun s=>(Fin.init s,s (Fin.last n)),left_inv:=fun ⟨s,a⟩=>by ext i <;> simp [Fin.init,Fin.snoc],right_inv:=fun s=>Fin.snoc_init_self s }
 exact (Fintype.sum_equiv e _ _ (fun _=>rfl)).symm
lemma gq (cA:Fin 7) (cc:Fin 3) (aa:List aD) :
   ∀ (si:Fin 17) (a0 a1 ec:ℕ),ds aa (dj cA cc) si a0 a1 ec=∑ s:Fin (aa.length+1)->Bool × Bool × Bool,if aI cA cc aa s aa.length le_rfl=some si∧am s=a0∧ak s=a1∧dD aa s=ec
         then ey aa s else 0:=by
 induction aa using List.reverseRecOn with
 | nil=>
     intro si a0 a1 ec;simp only [ds,List.length_nil,aI,am,ak,dD,ey]
     let e:(Bool × Bool × Bool) ≃ (Fin 1->Bool × Bool × Bool):={ toFun:=fun x _=>x,invFun:=fun s=>s 0,left_inv:=fun _=>rfl,right_inv:=fun s=>by funext i;fin_cases i;rfl }
     rw [← Fintype.sum_equiv e _ _ (fun _=>rfl)];unfold dj;rw [Fintype.sum_prod_type]
     simp_rw [Fintype.sum_prod_type]
     refine sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>?_;simp only [Fintype.sum_bool,e,Equiv.coe_fn_mk,dg]
     cases hcr:(aH cc).1 <;>
       (simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,↓reduceIte,Nat.zero_add,Nat.add_zero];split_ifs with h1 h2 <;>
         simp_all [Bool.and_eq_true,beq_iff_eq])
 | append_singleton aa m ih=>
     intro di a0 a1 ec;rw [jz,ds];dsimp only [ds];unfold eU
     let N:=(aa ++ [m]).length
     have hN:N=aa.length+1:=by simp [N]
     let mG:(Fin (aa.length+1)->Bool × Bool × Bool) × (Bool × Bool × Bool) ≃
         (Fin (aa.length+2)->Bool × Bool × Bool):={ toFun:=fun p=>Fin.snoc p.1 p.2,invFun:=fun s=>(Fin.init s,s (Fin.last (aa.length+1))),left_inv:=fun ⟨s,a⟩=>by simp [Fin.init_snoc,Fin.snoc_last],right_inv:=fun s=>Fin.snoc_init_self s }
     let eN:(Fin (aa.length+1)->Bool × Bool × Bool) × (Bool × Bool × Bool) ≃
         (Fin (N+1)->Bool × Bool × Bool):=mG.trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _))
     symm;rw [← Fintype.sum_equiv eN _ _ (fun _=>rfl),Fintype.sum_prod_type];have mN:∀ (s:Fin (aa.length+1)->Bool × Bool × Bool) (col:Bool × Bool × Bool),
         let s':=eN (s,col)
         (if aI cA cc (aa ++ [m]) s' (aa ++ [m]).length le_rfl=some di∧am s'=a0∧ak s'=a1∧dD (aa ++ [m]) s'=ec
          then ey (aa ++ [m]) s' else 0)=(if col=((bC di).1,(bC di).2.1,(bC di).2.2.1)∧jA di≤ a0∧jB di≤ a1∧el m di≤ ec
          then i8 m di*∑ si:Fin 17,if d9 m si di then
            (if aI cA cc aa s aa.length le_rfl=some si∧am s=a0-jA di∧ak s=a1-jB di∧dD aa s=ec-el m di
             then ey aa s else 0) else 0
          else 0):=by
       intro s col;dsimp only
       have i5:∀ i:Fin (aa.length+1),eN (s,col) ⟨i.val,by simp only [N,List.length_append,List.length_singleton];omega⟩=s i:=by
         intro i;simp only [eN,mG,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.arrowCongr_apply,finCongr_symm];exact Fin.snoc_castSucc (α:=fun _=>Bool × Bool × Bool) col s i
       have iZ:eN (s,col) ⟨aa.length+1,by simp only [N,List.length_append,List.length_singleton];omega⟩=col:=by
         simp only [eN,mG,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.arrowCongr_apply,finCongr_symm];exact Fin.snoc_last (α:=fun _=>Bool × Bool × Bool) col s
       have kd:aI cA cc (aa ++ [m]) (eN (s,col)) (aa ++ [m]).length le_rfl=Option.bind (aI cA cc aa s aa.length le_rfl) (fun si=>ew m si col):=by
         have h1:∀ (k:ℕ) (hk:k≤ (aa ++ [m]).length),k=aa.length+1->aI cA cc (aa ++ [m]) (eN (s,col)) k hk=Option.bind (aI cA cc aa s aa.length le_rfl) (fun si=>ew m si col):=by
           intro k hk nv;subst nv;conv_lhs=>unfold aI
           rw [gi cA cc aa m s (eN (s,col)) i5 aa.length le_rfl]
           have jS:(aa ++ [m]).get ⟨aa.length,hk⟩=m:=by
             simp [List.get_eq_getElem]
           rw [jS,iZ]
         exact h1 _ le_rfl (by simp)
       have hA0:am (eN (s,col))=am s+col.1.toNat:=by
         unfold am;rw [← Equiv.sum_comp (finCongr (show aa.length+1+1=(aa ++ [m]).length+1 by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun i _=>congrArg (fun p=>p.1.toNat) (i5 i)
         . exact congrArg (fun p=>p.1.toNat) iZ
       have hA1:ak (eN (s,col))=ak s+col.2.1.toNat:=by
         unfold ak;rw [← Equiv.sum_comp (finCongr (show aa.length+1+1=(aa ++ [m]).length+1 by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun i _=>congrArg (fun p=>p.2.1.toNat) (i5 i)
         . exact congrArg (fun p=>p.2.1.toNat) iZ
       have hEC:dD (aa ++ [m]) (eN (s,col))=dD aa s+gJ m col:=by
         unfold dD;rw [← Equiv.sum_comp (finCongr (show aa.length+1=(aa ++ [m]).length by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun k _=>?_
           have jS:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc)=aa.get k:=by
             simp [List.get_eq_getElem,List.getElem_append_left k.isLt]
           have hs1:=i5 ⟨k.val+1,by omega⟩;have kM:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨k.val+1,by simp only [List.length_append,List.length_singleton];omega⟩:=Fin.ext rfl;rw [jS,kM,hs1]
         . have jS:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length))=m:=by
             simp [List.get_eq_getElem]
           have kM:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length)).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨aa.length+1,by simp⟩:=Fin.ext rfl;rw [jS,kM,iZ]
       have hWt:ey (aa ++ [m]) (eN (s,col))=ey aa s*jJ m col:=by
         unfold ey;rw [← Equiv.prod_comp (finCongr (show aa.length+1=(aa ++ [m]).length by simp)),Fin.prod_univ_castSucc]
         congr 1
         . refine prod_congr rfl fun k _=>?_
           have jS:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc)=aa.get k:=by
             simp [List.get_eq_getElem,List.getElem_append_left k.isLt]
           have hs1:=i5 ⟨k.val+1,by omega⟩;have kM:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨k.val+1,by simp only [List.length_append,List.length_singleton];omega⟩:=Fin.ext rfl;rw [jS,kM,hs1]
         . have jS:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length))=m:=by
             simp [List.get_eq_getElem]
           have kM:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length)).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨aa.length+1,by simp⟩:=Fin.ext rfl;rw [jS,kM,iZ]
       rw [kd,hA0,hA1,hEC,hWt]
       cases hopt:aI cA cc aa s aa.length le_rfl with
       | none=>
           simp only [Option.bind_none,reduceCtorEq,false_and,↓reduceIte,sum_const_zero,mul_zero,ite_self]
       | some si0=>
           simp only [Option.bind_some,dh,Option.some.injEq];have kJ:(∑ si:Fin 17,if d9 m si di=true then
               if si0=si∧am s=a0-jA di∧ak s=a1-jB di∧dD aa s=ec-el m di
               then ey aa s else 0 else 0)=if d9 m si0 di=true∧am s=a0-jA di∧ak s=a1-jB di∧dD aa s=ec-el m di then ey aa s else 0:=by
             rw [sum_eq_single si0]
             . split_ifs <;> tauto
             . intro si _ hne;split_ifs with h1 h2
               . exact absurd h2.1.symm hne
               . rfl
               . rfl
             . intro h;exact absurd (mem_univ si0) h
           rw [kJ]
           by_cases jV:col=((bC di).1,(bC di).2.1,(bC di).2.2.1)
           . subst jV
             have oC:gJ m ((bC di).1,(bC di).2.1,(bC di).2.2.1)=el m di:=by
               cases m <;> rfl
             have pC:jJ m ((bC di).1,(bC di).2.1,(bC di).2.2.1)=i8 m di:=by
               cases m <;> rfl
             rw [oC,pC];have qw:((bC di).1,(bC di).2.1,(bC di).2.2.1).1.toNat=jA di:=rfl;have pK:((bC di).1,(bC di).2.1,(bC di).2.2.1).2.1.toNat=jB di:=rfl;rw [qw,pK];simp only [true_and]
             by_cases h1:d9 m si0 di=true∧am s+jA di=a0∧ak s+jB di=a1∧dD aa s+el m di=ec
             . rw [if_pos h1,if_pos ⟨by omega,by omega,by omega⟩,if_pos ⟨h1.1,by omega,by omega,by omega⟩,mul_comm]
             . rw [if_neg h1]
               by_cases h2:jA di≤ a0∧jB di≤ a1∧el m di≤ ec
               . rw [if_pos h2,if_neg (fun h3=>h1 ⟨h3.1,by omega,by omega,by omega⟩),mul_zero]
               . rw [if_neg h2]
           . simp only [jV,false_and,↓reduceIte]
     simp_rw [mN]
     rw [sum_comm];rw [sum_eq_single ((bC di).1,(bC di).2.1,(bC di).2.2.1)]
     . unfold eD
       by_cases hle:jA di≤ a0∧jB di≤ a1∧el m di≤ ec
       . rw [if_pos hle]
         simp only [true_and,hle,↓reduceIte];rw [← mul_sum,sum_comm]
         exact congrArg (i8 m di*·) (sum_congr rfl fun si _=>by
           split_ifs with hok
           . exact (ih si (a0-jA di) (a1-jB di) (ec-el m di)).symm
           . simp)
       . rw [if_neg hle]
         simp only [true_and,hle,↓reduceIte,sum_const_zero,mul_zero]
     . intro col _ hne
       refine sum_eq_zero fun s _=>by rw [if_neg (by tauto)]
     . intro h;exact absurd (mem_univ _) h
lemma d8 (cA c6:Fin 7) (cc cY:Fin 3) (aa:List aD)
   (a0 a1 ec:ℕ) :
   dr (ds aa (dj cA cc)) c6 cY a0 a1 ec=∑ s:Fin (aa.length+2)->Bool × Bool × Bool,if af cA c6 cc cY aa s=true∧am s=a0∧ak s=a1∧aj aa s=ec
       then au aa s else 0:=by
 symm;rw [ji,Fintype.sum_prod_type];have mN:∀ (s:Fin (aa.length+1)->Bool × Bool × Bool) (col:Bool × Bool × Bool),(if af cA c6 cc cY aa (Fin.snoc s col)=true∧am (Fin.snoc s col)=a0∧ak (Fin.snoc s col)=a1∧aj aa (Fin.snoc s col)=ec
      then au aa (Fin.snoc s col) else 0)=(if col.2.2=(aH cY).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1
      then ∑ si:Fin 17,if eX c6 cY si col.1 col.2.1=true then
        (if aI cA cc aa s aa.length le_rfl=some si∧am s=a0-col.1.toNat∧ak s=a1-col.2.1.toNat∧dD aa s=ec
         then ey aa s else 0) else 0
      else 0):=by
   intro s col
   have oF:(fun i:Fin (aa.length+1)=>Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩)=s:=by
     funext i;have hi:(⟨i.val,Nat.lt_succ_of_lt i.isLt⟩:Fin (aa.length+2))=i.castSucc:=rfl;rw [hi,Fin.snoc_castSucc]
   have lP:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨aa.length+1,by omega⟩=col:=by
     have hl:(⟨aa.length+1,by omega⟩:Fin (aa.length+2))=Fin.last (aa.length+1):=rfl;rw [hl,Fin.snoc_last]
   have hA0:am (Fin.snoc s col)=am s+col.1.toNat:=by
     unfold am;rw [Fin.sum_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.snoc_last]
   have hA1:ak (Fin.snoc s col)=ak s+col.2.1.toNat:=by
     unfold ak;rw [Fin.sum_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.snoc_last]
   have hEC:aj aa (Fin.snoc s col)=dD aa s:=by
     unfold aj dD;refine sum_congr rfl fun k _=>?_;have hk:(⟨k.val+1,by omega⟩:Fin (aa.length+2))=(⟨k.val+1,by omega⟩:Fin (aa.length+1)).castSucc:=rfl
     have h1:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨k.val+1,by omega⟩=s ⟨k.val+1,by omega⟩:=by
       rw [hk,Fin.snoc_castSucc]
     exact congrArg (gJ _) h1
   have hWt:au aa (Fin.snoc s col)=ey aa s:=by
     unfold au ey;refine prod_congr rfl fun k _=>?_;have hk:(⟨k.val+1,by omega⟩:Fin (aa.length+2))=(⟨k.val+1,by omega⟩:Fin (aa.length+1)).castSucc:=rfl
     have h1:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨k.val+1,by omega⟩=s ⟨k.val+1,by omega⟩:=by
       rw [hk,Fin.snoc_castSucc]
     exact congrArg (jJ _) h1
   unfold af;dsimp only;rw [lP,oF,hA0,hA1,hEC,hWt]
   cases hopt:aI cA cc aa s aa.length le_rfl with
   | none=>simp
   | some si0=>
       have kJ:(∑ si:Fin 17,if eX c6 cY si col.1 col.2.1=true then
           if some si0=some si∧am s=a0-col.1.toNat∧ak s=a1-col.2.1.toNat∧dD aa s=ec then ey aa s else 0 else 0)=if eX c6 cY si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧ak s=a1-col.2.1.toNat∧dD aa s=ec then ey aa s else 0:=by
         rw [sum_eq_single si0]
         . split_ifs <;> tauto
         . intro si _ hne;split_ifs with h1 h2
           . exact absurd (Option.some.inj h2.1).symm hne
           . rfl
           . rfl
         . intro h;exact absurd (mem_univ si0) h
       rw [kJ]
       have dR:((col.2.2==(aH cY).1&&eX c6 cY si0 col.1 col.2.1)=true∧am s+col.1.toNat=a0∧ak s+col.2.1.toNat=a1∧dD aa s=ec)↔((col.2.2=(aH cY).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1)∧(eX c6 cY si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧ak s=a1-col.2.1.toNat∧dD aa s=ec)):=by
         simp only [Bool.and_eq_true,beq_iff_eq];constructor
         . rintro ⟨⟨h1,h2⟩,h3,h4,h5⟩
           exact ⟨⟨h1,by omega,by omega⟩,⟨h2,by omega,by omega,h5⟩⟩
         . rintro ⟨⟨h1,hle0,o6⟩,⟨h2,h3,h4,h5⟩⟩
           exact ⟨⟨h1,h2⟩,by omega,by omega,h5⟩
       by_cases hc1:col.2.2=(aH cY).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1
       . rw [if_pos hc1]
         by_cases hc2:eX c6 cY si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧ak s=a1-col.2.1.toNat∧dD aa s=ec
         . rw [if_pos (dR.mpr ⟨hc1,hc2⟩),if_pos hc2]
         . rw [if_neg (fun h=>hc2 (dR.mp h).2),if_neg hc2]
       . rw [if_neg (fun h=>hc1 (dR.mp h).1),if_neg hc1]
 simp_rw [mN]
 rw [sum_comm,Fintype.sum_prod_type];unfold dr eD;refine sum_congr rfl fun b0 _=>?_;rw [Fintype.sum_prod_type];refine sum_congr rfl fun b1 _=>?_;rw [Fintype.sum_bool]
 cases hcr:(aH cY).1 <;>
   (simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,↓reduceIte,sum_const_zero,Nat.zero_add,Nat.add_zero,Nat.zero_le,and_true,Nat.sub_zero];
    split_ifs with hle
    . rw [sum_comm];refine sum_congr rfl fun si _=>?_
      split_ifs with hok
      . exact (gq cA cc aa si (a0-b0.toNat) (a1-b1.toNat) ec).symm
      . simp
    . simp)
lemma dU:∀ (m k:ℕ),(univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=k)).card≤ m ^ k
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
       have mM:0< m:=Nat.pos_of_ne_zero hm0
       let g:(Fin m->Bool)->Fin m × (Fin m->Bool):=fun v=>if h:v∈S then
           let j:=Classical.choose (hex v h)
           (j,Function.update v j false)
         else (⟨0,mM⟩,v)
       have mw:∀ v∈S,g v∈(univ:Finset (Fin m)) ×ˢ T:=by
         intro v hv;simp only [g,dif_pos hv,mem_product,mem_univ,true_and,T,mem_filter];have hj:v (Classical.choose (hex v hv))=true:=Classical.choose_spec (hex v hv);have fe:=(mem_filter.mp hv).2
         have hupd:∑ i:Fin m,(Function.update v (Classical.choose (hex v hv)) false i).toNat+1=∑ i:Fin m,(v i).toNat:=by
           rw [← add_sum_erase _ _ (mem_univ (Classical.choose (hex v hv))),← add_sum_erase _ _ (mem_univ (Classical.choose (hex v hv)))];have h1:(Function.update v (Classical.choose (hex v hv)) false (Classical.choose (hex v hv))).toNat=0:=by simp
           have h2:(v (Classical.choose (hex v hv))).toNat=1:=by simp [hj]
           have po:∑ i∈univ.erase (Classical.choose (hex v hv)),(Function.update v (Classical.choose (hex v hv)) false i).toNat=∑ i∈univ.erase (Classical.choose (hex v hv)),(v i).toNat:=sum_congr rfl fun i hi=>by
               rw [Function.update_of_ne (ne_of_mem_erase hi)]
           rw [h1,h2,po];omega
         omega
       have nW:Set.InjOn g S:=by
         intro v hv w hw hvw;simp only [mem_coe] at hv hw;dsimp only [g] at hvw;rw [dif_pos hv,dif_pos hw] at hvw;rcases Prod.mk.inj hvw with ⟨hj_eq,hf_eq⟩;have hvj:v (Classical.choose (hex v hv))=true:=Classical.choose_spec (hex v hv);have hwj:w (Classical.choose (hex w hw))=true:=Classical.choose_spec (hex w hw);funext i
         by_cases hi:i=Classical.choose (hex v hv)
         . subst hi;rw [hvj,hj_eq,hwj]
         . have hiw:i≠Classical.choose (hex w hw):=by rw [← hj_eq];exact hi
           have:=congrFun hf_eq i;rwa [Function.update_of_ne hi,Function.update_of_ne hiw] at this
       calc S.card≤ ((univ:Finset (Fin m)) ×ˢ T).card:=card_le_card_of_injOn g mw nW
         _=m*T.card:=by simp [card_product]
         _≤ m*m ^ k:=Nat.mul_le_mul_left m (dU m k)
         _=m ^ (k+1):=by rw [pow_succ']
def cz (aa:List aD):ℕ:=(aa.map fun m=>match m with | .int2zReq=>2 | _=>1).prod
lemma gI (aa:List aD) (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   au aa s≤ cz aa:=by
 unfold au cz
 have fY:(aa.map fun m=>match m with | .int2zReq=>2 | _=>1).prod=∏ k:Fin aa.length,match aa.get k with | .int2zReq=>2 | _=>1:=by
   rw [← List.prod_ofFn];congr 1;apply List.ext_getElem <;> simp
 rw [fY];refine prod_le_prod' fun k _=>?_;unfold jJ;cases aa.get k <;> simp;split_ifs <;> omega
lemma eF (cA c6:Fin 7) (cc cY:Fin 3) (aa:List aD)
   (a0 a1 ec:ℕ) :
   dr (ds aa (dj cA cc)) c6 cY a0 a1 ec≤ cz aa*(aa.length+2) ^ (a0+a1+ec):=by
 rw [d8]
 let m:=aa.length+2
 let P:(Fin m->Bool × Bool × Bool)->Prop:=fun s=>af cA c6 cc cY aa s=true∧am s=a0∧ak s=a1∧aj aa s=ec
 have o6:(∑ s:Fin m->Bool × Bool × Bool,if P s then au aa s else 0)≤ (univ.filter (fun s=>P s)).card*cz aa:=by
   rw [← sum_filter]
   calc ∑ s∈univ.filter (fun s=>P s),au aa s
      ≤ ∑ _∈univ.filter (fun s=>P s),cz aa:=sum_le_sum fun s _=>gI aa s
     _=(univ.filter (fun s=>P s)).card*cz aa:=by simp
 let isEcPos (i:Fin m):Bool:=if h:0< i.val∧i.val-1< aa.length then
     match aa.get ⟨i.val-1,h.2⟩ with
     | .plain | .int2zReq | .intOpt=>true
     | _=>false
   else false
 let mq:(Fin m->Bool × Bool × Bool)->(Fin m->Bool) × (Fin m->Bool) × (Fin m->Bool):=fun s=>(fun i=>(s i).1,fun i=>(s i).2.1,fun i=>if isEcPos i then (s i).2.2 else false)
 have mK:∀ s,af cA c6 cc cY aa s=true->∀ i:Fin m,isEcPos i=false->(s i).2.2=if i.val=0 then (aH cc).1
         else if h:i.val-1< aa.length then
           match aa.get ⟨i.val-1,h⟩ with | .intReq=>true | _=>false
         else (aH cY).1:=by
   intro s hok i hne;unfold af at hok;dsimp only at hok;simp only [Bool.and_eq_true,beq_iff_eq] at hok
   cases hpref:aI cA cc aa (fun j=>s ⟨j.val,by omega⟩) aa.length le_rfl with
   | none=>simp [hpref] at hok
   | some siEnd=>
       have fF:∀ k (hk:k≤ aa.length),∃ si,aI cA cc aa (fun j=>s ⟨j.val,by omega⟩) k hk=some si:=by
         intro k hk
         have pn:∀ t,∀ (ht:t≤ aa.length),(∃ si,aI cA cc aa (fun j=>s ⟨j.val,by omega⟩) t ht=some si)->∀ u (hu:u≤ t),∃ si,aI cA cc aa (fun j=>s ⟨j.val,by omega⟩) u (by omega)=some si:=by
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
                 unfold aI at hsi
                 cases hprev:aI cA cc aa (fun j=>s ⟨j.val,by omega⟩) t (by omega) with
                 | none=>simp [hprev] at hsi
                 | some si'=>exact iht (by omega) ⟨si',hprev⟩ u (by omega)
         exact pn aa.length le_rfl ⟨siEnd,hpref⟩ k hk
       have nq:i.val< aa.length+2:=i.isLt
       by_cases hi0:i.val=0
       . rw [if_pos hi0]
         rcases fF 0 (Nat.zero_le _) with ⟨si0,hsi0⟩;unfold aI at hsi0;rw [dg] at hsi0;have k9:i=⟨0,by omega⟩:=Fin.ext hi0;rw [k9];exact hsi0.1
       . rw [if_neg hi0]
         by_cases him:i.val-1< aa.length
         . rw [dif_pos him]
           have k9:i=⟨(i.val-1)+1,by omega⟩:=Fin.ext (by dsimp only;omega);rcases fF (i.val-1+1) (by omega) with ⟨si1,hsi1⟩;unfold aI at hsi1
           cases hprev:aI cA cc aa (fun j=>s ⟨j.val,by omega⟩) (i.val-1) (by omega) with
           | none=>simp [hprev] at hsi1
           | some si0=>
               rw [hprev,Option.bind_some] at hsi1;rw [dh] at hsi1;simp only [isEcPos,show 0< i.val∧i.val-1< aa.length from ⟨by omega,him⟩] at hne;have oz:(s i).2.2=(s ⟨i.val-1+1,by omega⟩).2.2:=congrArg (fun x=>(s x).2.2) k9;rw [oz,show (s ⟨i.val-1+1,by omega⟩).2.2=(bC si1).2.2.1 from congrArg (fun p=>p.2.2) hsi1.1];have cW:=hsi1.2
               cases hmd:aa.get ⟨i.val-1,him⟩ <;> simp only [hmd] at hne cW ⊢
               all_goals try contradiction
               . unfold d9 at cW;simp only [Bool.and_eq_true] at cW;exact cW.1.1.1.2
               . unfold d9 at cW;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cW;tauto
               . unfold d9 at cW;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cW;tauto
               . unfold d9 at cW;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cW;tauto
         . rw [dif_neg him]
           have k9:i=⟨aa.length+1,by omega⟩:=Fin.ext (by dsimp only;omega);rw [k9];exact hok.1
 let F0:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=a0)
 let F1:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=a1)
 let F2:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=ec)
 have mw:∀ s∈univ.filter (fun s=>P s),mq s∈F0 ×ˢ (F1 ×ˢ F2):=by
   intro s hs;simp only [mem_filter,mem_univ,true_and,P] at hs;simp only [mq,mem_product,F0,F1,F2,mem_filter,mem_univ,true_and];refine ⟨hs.2.1,hs.2.2.1,?_⟩;rw [← hs.2.2.2];unfold aj
   have jZ:∑ j:Fin m,(if isEcPos j=true then (s j).2.2 else false).toNat=∑ j∈(univ:Finset (Fin m)).filter (fun j=>0< j.val∧j.val-1< aa.length),(if isEcPos j=true then (s j).2.2 else false).toNat:=by
     symm;refine sum_subset (filter_subset _ _) fun j _ hnj=>?_;simp only [mem_filter,mem_univ,true_and] at hnj;have hne:isEcPos j=false:=dif_neg hnj;rw [hne];rfl
   rw [jZ];symm;refine sum_bij (fun (k:Fin aa.length) _=>(⟨k.val+1,by omega⟩:Fin m)) ?_ ?_ ?_ ?_
   . intro k _;simp only [mem_filter,mem_univ,true_and];omega
   . intro k1 _ k2 _ h;apply Fin.ext;have:=congrArg Fin.val h;dsimp only at this;omega
   . intro j hj;simp only [mem_filter,mem_univ,true_and] at hj
     refine ⟨⟨j.val-1,hj.2⟩,mem_univ _,Fin.ext (by dsimp only;omega)⟩
   . intro k _
     have hk:0< (k.val+1)∧(k.val+1)-1< aa.length:=⟨by omega,by omega⟩;have nv:(⟨(k.val+1)-1,hk.2⟩:Fin aa.length)=k:=Fin.ext (by dsimp only;omega);simp only [isEcPos,dif_pos hk,nv,gJ]
     cases aa.get k <;> simp
 have nW:Set.InjOn mq (univ.filter (fun s=>P s)):=by
   intro s hs t ht hst;simp only [mem_coe,mem_filter,mem_univ,true_and,P] at hs ht;simp only [mq,Prod.mk.injEq] at hst;funext i;have h1:=congrFun hst.1 i;have h2:=congrFun hst.2.1 i;have h3:=congrFun hst.2.2 i
   cases mM:isEcPos i
   . have hs2:=mK s hs.1 i mM
     have ht2:=mK t ht.1 i mM;exact Prod.ext h1 (Prod.ext h2 (hs2.trans ht2.symm))
   . simp only [mM,↓reduceIte] at h3
     exact Prod.ext h1 (Prod.ext h2 h3)
 have fQ:(univ.filter (fun s=>P s)).card≤ m ^ (a0+a1+ec):=by
   calc (univ.filter (fun s=>P s)).card
      ≤ (F0 ×ˢ (F1 ×ˢ F2)).card:=card_le_card_of_injOn mq mw nW
     _=F0.card*(F1.card*F2.card):=by simp [card_product]
     _≤ m ^ a0*(m ^ a1*m ^ ec):=Nat.mul_le_mul (dU m a0) (Nat.mul_le_mul (dU m a1) (dU m ec))
     _=m ^ (a0+a1+ec):=by rw [← pow_add,← pow_add,add_assoc]
 calc (∑ s:Fin m->Bool × Bool × Bool,if P s then au aa s else 0)
    ≤ (univ.filter (fun s=>P s)).card*cz aa:=o6
   _≤ m ^ (a0+a1+ec)*cz aa:=Nat.mul_le_mul_right _ fQ
   _=cz aa*m ^ (a0+a1+ec):=mul_comm _ _
lemma cV (a b:ℕ):Nat.mul a b=a*b:=rfl
lemma bm (a b:ℕ):Nat.sub a b=a-b:=rfl
lemma ik (a b:ℕ):Nat.div a b=a / b:=rfl
lemma il (a b:ℕ):Nat.mod a b=a % b:=rfl
lemma lj (n acc:ℕ) (f:ℕ->ℕ) :
   ii n acc (fun k s=>Nat.add s (f k))=acc+∑ k∈range n,f k:=by
 induction n generalizing acc with
 | zero=>simp [ii]
 | succ n ih=>
     unfold ii;rw [ih,sum_range_succ];change (acc+f n)+_=_;omega
lemma eu (n:ℕ) (acc:ℕ × ℕ) (step:ℕ->ℕ × ℕ->ℕ × ℕ) (val:ℕ->ℤ)
   (fF:∀ k (s:ℕ × ℕ),k< n->((step k s).1:ℤ)-(step k s).2=(s.1:ℤ)-s.2+val k) :
   ((fy n acc step).1:ℤ)-(fy n acc step).2=(acc.1:ℤ)-acc.2+∑ k∈range n,val k:=by
 induction n generalizing acc with
 | zero=>simp [fy]
 | succ n ih=>
     unfold fy;rw [ih (step n acc) (fun k s hk=>fF k s (by omega)),fF n acc (by omega),sum_range_succ];ring
lemma gn (n:ℕ) (acc:aA) (f:ℕ->aA) :
   (dL n acc (fun k a=>aA.add a (f k))).s00=acc.s00+∑ k∈range n,(f k).s00∧(dL n acc (fun k a=>aA.add a (f k))).s01=acc.s01+∑ k∈range n,(f k).s01∧(dL n acc (fun k a=>aA.add a (f k))).i1 =acc.i1 +∑ k∈range n,(f k).i1 ∧(dL n acc (fun k a=>aA.add a (f k))).i2 =acc.i2 +∑ k∈range n,(f k).i2 ∧(dL n acc (fun k a=>aA.add a (f k))).j1 =acc.j1 +∑ k∈range n,(f k).j1 ∧(dL n acc (fun k a=>aA.add a (f k))).j2 =acc.j2 +∑ k∈range n,(f k).j2 ∧(dL n acc (fun k a=>aA.add a (f k))).k1 =acc.k1 +∑ k∈range n,(f k).k1 ∧(dL n acc (fun k a=>aA.add a (f k))).k2 =acc.k2 +∑ k∈range n,(f k).k2 ∧(dL n acc (fun k a=>aA.add a (f k))).l1 =acc.l1 +∑ k∈range n,(f k).l1 ∧(dL n acc (fun k a=>aA.add a (f k))).l2 =acc.l2 +∑ k∈range n,(f k).l2:=by
 induction n generalizing acc with
 | zero=>simp [dL]
 | succ n ih=>
     unfold dL;have h:=ih (aA.add acc (f n));simp only [aA.add,aF,sum_range_succ] at h ⊢;rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩;exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
lemma g3 (cs:List cx) (acc:ℕ × ℕ)
   (step:ℕ × ℕ->cx->ℕ × ℕ) (val:cx->ℤ)
   (fF:∀ s c,c∈cs->((step s c).1:ℤ)-(step s c).2=(s.1:ℤ)-s.2+val c) :
   ((cs.foldl step acc).1:ℤ)-(cs.foldl step acc).2=(acc.1:ℤ)-acc.2+(cs.map val).sum:=by
 induction cs generalizing acc with
 | nil=>simp
 | cons c cs ih=>
     simp only [List.foldl_cons,List.map_cons,List.sum_cons];rw [ih (step acc c) (fun s x hx=>fF s x (List.mem_cons_of_mem c hx)),fF acc c (List.mem_cons_self ..)];ring
def be (i:Fin 4):Fin 3:=match i.val with | 0=>0 | 1=>2 | 2=>1 | _=>2
def bh (i:Fin 4):Fin 3:=match i.val with | 0=>0 | 1=>1 | 2=>2 | _=>2
def bA (i:Fin 4):ℕ:=match i.val with | 0=>0 | _=>1
def cO (i:Fin 4):ℤ:=match i.val with | 3=>-1 | _=>1
lemma lE:be 0=0:=rfl
lemma lF:be 1=2:=rfl
lemma lG:be 2=1:=rfl
lemma lH:be 3=2:=rfl
lemma lI:bh 0=0:=rfl
lemma lJ:bh 1=1:=rfl
lemma lK:bh 2=2:=rfl
lemma lL:bh 3=2:=rfl
lemma kf:bA 0=0:=rfl
lemma kg:bA 1=1:=rfl
lemma kh:bA 2=1:=rfl
lemma ki:bA 3=1:=rfl
lemma kj:cO 0=1:=rfl
lemma kk:cO 1=1:=rfl
lemma kl:cO 2=1:=rfl
lemma km:cO 3=-1:=rfl
lemma iO (m:bz):m.getM 0 0=m.m00:=rfl
lemma kx (m:bz):m.getM 0 1=m.m01:=rfl
lemma ky (m:bz):m.getM 0 2=m.m02:=rfl
lemma kz (m:bz):m.getM 1 0=m.m10:=rfl
lemma kA (m:bz):m.getM 1 1=m.m11:=rfl
lemma kB (m:bz):m.getM 1 2=m.m12:=rfl
lemma kC (m:bz):m.getM 2 0=m.m20:=rfl
lemma kD (m:bz):m.getM 2 1=m.m21:=rfl
lemma kE (m:bz):m.getM 2 2=m.m22:=rfl
def dq (p q:bD) (d:ℕ):ℤ:=∑ r∈range (d+1),(p.getC r:ℤ)*(q.getC (d-r):ℤ)
def jr (mt mr:bz) (i0 i2:Fin 4) (d:ℕ):ℤ:=∑ i1:Fin 4,if bA i1≤ d then
   cO i1*dq (mt.getM (be i0) (be i1)) (mr.getM (bh i1) (bh i2)) (d-bA i1) else 0
def js (mb ml:bz) (i0 i2:Fin 4) (d:ℕ):ℤ:=∑ i3:Fin 4,if bA i3≤ d then
   cO i3*dq (mb.getM (be i3) (be i2)) (ml.getM (bh i0) (bh i3)) (d-bA i3) else 0
def bb (mt mb ml mr:bz) (tc:ℕ):ℤ:=∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cO i0*cO i1*cO i2*cO i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
       ((mt.getM (be i0) (be i1)).getC eT:ℤ)*((mb.getM (be i3) (be i2)).getC eB:ℤ)*((ml.getM (bh i0) (bh i3)).getC eL:ℤ)*((mr.getM (bh i1) (bh i2)).getC eR:ℤ)
     else 0
lemma cB {mt mb ml mr:bz} {tc:ℕ} (htc:tc≤ 3)
   (ht:mt.NzValid) (hb:mb.NzValid) (hl:ml.NzValid) (hr:mr.NzValid)
   (h:mt.nz=false∨mb.nz=false∨ml.nz=false∨mr.nz=false) :
   bb mt mb ml mr tc=0:=by
 unfold bb;refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_
 suffices h0:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
         ((mt.getM (be i0) (be i1)).getC eT:ℤ)*((mb.getM (be i3) (be i2)).getC eB:ℤ)*((ml.getM (bh i0) (bh i3)).getC eL:ℤ)*((mr.getM (bh i1) (bh i2)).getC eR:ℤ)
       else 0)=0 by rw [h0,mul_zero]
 refine sum_eq_zero fun eT heT=>sum_eq_zero fun eB heB=>sum_eq_zero fun eL heL=>sum_eq_zero fun eR heR=>?_;simp only [mem_range] at heT heB heL heR;split_ifs
 . rcases h with h' | h' | h' | h'
   . rw [ht h' _ _ eT (by omega)];simp
   . rw [hb h' _ _ eB (by omega)];simp
   . rw [hl h' _ _ eL (by omega)];simp
   . rw [hr h' _ _ eR (by omega)];simp
 . rfl
lemma df (mt mb ml mr:bz) (tc:ℕ) :
   bb mt mb ml mr tc=∑ i0:Fin 4,∑ i2:Fin 4,if bA i0+bA i2≤ tc then
         cO i0*cO i2*∑ d∈range (tc-bA i0-bA i2+1),jr mt mr i0 i2 d*js mb ml i0 i2 (tc-bA i0-bA i2-d)
       else 0:=by
 unfold bb;refine sum_congr rfl fun i0 _=>?_;rw [sum_comm];refine sum_congr rfl fun i2 _=>?_
 by_cases hle:bA i0+bA i2≤ tc
 . rw [if_pos hle]
   let rem:=tc-bA i0-bA i2
   have pI:∑ d∈range (rem+1),jr mt mr i0 i2 d*js mb ml i0 i2 (rem-d)=∑ i1:Fin 4,∑ i3:Fin 4,cO i1*cO i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
             ((mt.getM (be i0) (be i1)).getC eT:ℤ)*((mb.getM (be i3) (be i2)).getC eB:ℤ)*((ml.getM (bh i0) (bh i3)).getC eL:ℤ)*((mr.getM (bh i1) (bh i2)).getC eR:ℤ)
           else 0:=by
     have h1:∀ d∈range (rem+1),jr mt mr i0 i2 d*js mb ml i0 i2 (rem-d)=∑ i1:Fin 4,∑ i3:Fin 4,cO i1*cO i3*(if bA i1≤ d∧bA i3≤ rem-d then
             dq (mt.getM (be i0) (be i1)) (mr.getM (bh i1) (bh i2)) (d-bA i1)*dq (mb.getM (be i3) (be i2)) (ml.getM (bh i0) (bh i3)) (rem-d - bA i3)
            else 0):=by
       intro d _;unfold jr js;rw [sum_mul];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_
       by_cases hc1:bA i1≤ d <;> by_cases hc2:bA i3≤ rem-d
       . simp [hc1,hc2];ring
       . simp [hc1,hc2]
       . simp [hc1,hc2]
       . simp [hc1,hc2]
     rw [sum_congr rfl h1,sum_comm];refine sum_congr rfl fun i1 _=>?_;rw [sum_comm];refine sum_congr rfl fun i3 _=>?_;rw [← mul_sum];congr 1;have nH:∀ (pT pB pL pR:bD),(∑ d∈range (rem+1),if bA i1≤ d∧bA i3≤ rem-d then
             dq pT pR (d-bA i1)*dq pB pL (rem-d - bA i3)
           else 0)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
             (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC eL:ℤ)*(pR.getC eR:ℤ)
           else 0:=by
       intro pT pB pL pR;have fF:∀ d∈range (rem+1),(if bA i1≤ d∧bA i3≤ rem-d then
             dq pT pR (d-bA i1)*dq pB pL (rem-d - bA i3) else 0)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i1+eT+eR=d∧bA i3+eB+eL=rem-d then
               (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC eL:ℤ)*(pR.getC eR:ℤ)
             else 0:=by
         intro d hd;simp only [mem_range] at hd;split_ifs with hc
         . unfold dq
           rw [sum_mul];have h2:∑ eT∈range (d-bA i1+1),((pT.getC eT:ℤ)*(pR.getC (d-bA i1-eT):ℤ))*∑ eB∈range (rem-d - bA i3+1),(pB.getC eB:ℤ)*(pL.getC (rem-d - bA i3-eB):ℤ)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),if eT≤ d-bA i1∧eB≤ rem-d - bA i3 then
                   (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC (rem-d - bA i3-eB):ℤ)*(pR.getC (d-bA i1-eT):ℤ)
                 else 0:=by
             have pf:range (d-bA i1+1)⊆range (tc+1):=by
               intro x hx;simp only [mem_range] at hx ⊢;omega
             rw [← sum_subset pf]
             . refine sum_congr rfl fun eT heT=>?_
               simp only [mem_range] at heT;rw [mul_sum]
               have pb:range (rem-d - bA i3+1)⊆range (tc+1):=by
                 intro x hx;simp only [mem_range] at hx ⊢;omega
               rw [← sum_subset pb]
               . refine sum_congr rfl fun eB heB=>?_
                 simp only [mem_range] at heB;rw [if_pos (by omega)];ring
               . intro eB heB hne;simp only [mem_range] at heB hne;rw [if_neg (by omega)]
             . intro eT heT hne;simp only [mem_range] at heT hne
               refine sum_eq_zero fun eB _=>by rw [if_neg (by omega)]
           rw [h2];refine sum_congr rfl fun eT heT=>sum_congr rfl fun eB heB=>?_;simp only [mem_range] at heT heB
           by_cases htb:eT≤ d-bA i1∧eB≤ rem-d - bA i3
           . rw [if_pos htb];symm
             rw [sum_eq_single (rem-d - bA i3-eB)]
             . rw [sum_eq_single (d-bA i1-eT)]
               . rw [if_pos (by omega)]
               . intro eR _ hne;rw [if_neg (by omega)]
               . intro h;exact absurd (mem_range.mpr (by omega)) h
             . intro eL _ hne;refine sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
             . intro h;exact absurd (mem_range.mpr (by omega)) h
           . rw [if_neg htb];symm
             refine sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
         . symm;refine sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
       rw [sum_congr rfl fF];rw [sum_comm];refine sum_congr rfl fun eT heT=>?_;rw [sum_comm];refine sum_congr rfl fun eB heB=>?_;rw [sum_comm];refine sum_congr rfl fun eL heL=>?_;rw [sum_comm];refine sum_congr rfl fun eR heR=>?_
       by_cases heq:bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc
       . rw [if_pos heq,sum_eq_single (bA i1+eT+eR)]
         . rw [if_pos (by omega)]
         . intro d _ hne;rw [if_neg (by omega)]
         . intro h;exact absurd (mem_range.mpr (by omega)) h
       . rw [if_neg heq];refine sum_eq_zero fun d hd=>?_
         simp only [mem_range] at hd;rw [if_neg (by omega)]
     exact nH _ _ _ _
   rw [pI,mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>by ring
 . rw [if_neg hle]
   refine sum_eq_zero fun i1 _=>sum_eq_zero fun i3 _=>?_
   suffices h0:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
           ((mt.getM (be i0) (be i1)).getC eT:ℤ)*((mb.getM (be i3) (be i2)).getC eB:ℤ)*((ml.getM (bh i0) (bh i3)).getC eL:ℤ)*((mr.getM (bh i1) (bh i2)).getC eR:ℤ)
         else 0)=0 by rw [h0,mul_zero]
   refine sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
lemma kH (mt mb ml mr:bz) :
   bb mt mb ml mr 0=(mt.m00.c0:ℤ)*mb.m00.c0*ml.m00.c0*mr.m00.c0:=by
 rw [df];simp only [Fin.sum_univ_four,kf,kg,kh,ki,kj,kk,kl,km,jr,js,dq,lE,lF,lG,lH,lI,lJ,lK,lL,sum_range_one,iO,bD.getC,Nat.reduceAdd,Nat.sub_zero,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte];ring
lemma kI (mt mb ml mr:bz) :
   bb mt mb ml mr 1=(((mt.m00.c1:ℤ)*mb.m00.c0+mt.m00.c0*mb.m00.c1)*(ml.m00.c0*mr.m00.c0)+(mt.m00.c0*mb.m00.c0)*(ml.m00.c1*mr.m00.c0+ml.m00.c0*mr.m00.c1)+(mt.m20.c0*mb.m00.c0)*(ml.m10.c0*mr.m00.c0)+(mt.m10.c0*mb.m00.c0)*(ml.m20.c0*mr.m00.c0)+(mt.m02.c0*mb.m00.c0)*(ml.m00.c0*mr.m10.c0)+(mt.m01.c0*mb.m00.c0)*(ml.m00.c0*mr.m20.c0)+(mt.m00.c0*mb.m02.c0)*(ml.m00.c0*mr.m01.c0)+(mt.m00.c0*mb.m01.c0)*(ml.m00.c0*mr.m02.c0)+(mt.m00.c0*mb.m20.c0)*(ml.m01.c0*mr.m00.c0)+(mt.m00.c0*mb.m10.c0)*(ml.m02.c0*mr.m00.c0)) -
     ((mt.m20.c0*mb.m00.c0)*(ml.m20.c0*mr.m00.c0)+(mt.m02.c0*mb.m00.c0)*(ml.m00.c0*mr.m20.c0)+(mt.m00.c0*mb.m02.c0)*(ml.m00.c0*mr.m02.c0)+(mt.m00.c0*mb.m20.c0)*(ml.m02.c0*mr.m00.c0)):=by
 rw [df];simp only [Fin.sum_univ_four,kf,kg,kh,ki,kj,kk,kl,km,jr,js,dq,lE,lF,lG,lH,lI,lJ,lK,lL,sum_range_succ,range_zero,sum_empty,zero_add,iO,kx,ky,kz,kA,kB,kC,kD,kE,bD.getC,Nat.reduceAdd,Nat.reduceSub,Nat.sub_zero,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte];ring
def ku (mt mr:bz) (i0 i2:Fin 4):ℕ->ℕ
 | 0=>Nat.mul (mt.getM (be i0) 0).c0 (mr.getM 0 (bh i2)).c0
 | 1=>Nat.add (Nat.add (Nat.add (Nat.mul (mt.getM (be i0) 0).c0 (mr.getM 0 (bh i2)).c1)
          (Nat.mul (mt.getM (be i0) 0).c1 (mr.getM 0 (bh i2)).c0))
          (Nat.mul (mt.getM (be i0) 2).c0 (mr.getM 1 (bh i2)).c0))
          (Nat.mul (mt.getM (be i0) 1).c0 (mr.getM 2 (bh i2)).c0)
 | 2=>Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (mt.getM (be i0) 0).c0 (mr.getM 0 (bh i2)).c2)
          (Nat.mul (mt.getM (be i0) 0).c1 (mr.getM 0 (bh i2)).c1))
          (Nat.mul (mt.getM (be i0) 0).c2 (mr.getM 0 (bh i2)).c0))
          (Nat.add (Nat.mul (mt.getM (be i0) 2).c0 (mr.getM 1 (bh i2)).c1)
          (Nat.mul (mt.getM (be i0) 2).c1 (mr.getM 1 (bh i2)).c0)))
          (Nat.add (Nat.mul (mt.getM (be i0) 1).c0 (mr.getM 2 (bh i2)).c1)
          (Nat.mul (mt.getM (be i0) 1).c1 (mr.getM 2 (bh i2)).c0))
 | _=>Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (mt.getM (be i0) 0).c0 (mr.getM 0 (bh i2)).c3)
          (Nat.mul (mt.getM (be i0) 0).c1 (mr.getM 0 (bh i2)).c2))
          (Nat.mul (mt.getM (be i0) 0).c2 (mr.getM 0 (bh i2)).c1))
          (Nat.mul (mt.getM (be i0) 0).c3 (mr.getM 0 (bh i2)).c0))
          (Nat.add (Nat.add (Nat.mul (mt.getM (be i0) 2).c0 (mr.getM 1 (bh i2)).c2)
          (Nat.mul (mt.getM (be i0) 2).c1 (mr.getM 1 (bh i2)).c1))
          (Nat.mul (mt.getM (be i0) 2).c2 (mr.getM 1 (bh i2)).c0)))
          (Nat.add (Nat.add (Nat.mul (mt.getM (be i0) 1).c0 (mr.getM 2 (bh i2)).c2)
          (Nat.mul (mt.getM (be i0) 1).c1 (mr.getM 2 (bh i2)).c1))
          (Nat.mul (mt.getM (be i0) 1).c2 (mr.getM 2 (bh i2)).c0))
def ja (mt mr:bz) (i0 i2:Fin 4):ℕ->ℕ
 | 0=>0
 | 1=>Nat.mul (mt.getM (be i0) 2).c0 (mr.getM 2 (bh i2)).c0
 | 2=>Nat.add (Nat.mul (mt.getM (be i0) 2).c0 (mr.getM 2 (bh i2)).c1)
          (Nat.mul (mt.getM (be i0) 2).c1 (mr.getM 2 (bh i2)).c0)
 | _=>Nat.add (Nat.add (Nat.mul (mt.getM (be i0) 2).c0 (mr.getM 2 (bh i2)).c2)
          (Nat.mul (mt.getM (be i0) 2).c1 (mr.getM 2 (bh i2)).c1))
          (Nat.mul (mt.getM (be i0) 2).c2 (mr.getM 2 (bh i2)).c0)
def kv (mb ml:bz) (i0 i2:Fin 4):ℕ->ℕ
 | 0=>Nat.mul (mb.getM 0 (be i2)).c0 (ml.getM (bh i0) 0).c0
 | 1=>Nat.add (Nat.add (Nat.add (Nat.mul (mb.getM 0 (be i2)).c0 (ml.getM (bh i0) 0).c1)
          (Nat.mul (mb.getM 0 (be i2)).c1 (ml.getM (bh i0) 0).c0))
          (Nat.mul (mb.getM 2 (be i2)).c0 (ml.getM (bh i0) 1).c0))
          (Nat.mul (mb.getM 1 (be i2)).c0 (ml.getM (bh i0) 2).c0)
 | 2=>Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (mb.getM 0 (be i2)).c0 (ml.getM (bh i0) 0).c2)
          (Nat.mul (mb.getM 0 (be i2)).c1 (ml.getM (bh i0) 0).c1))
          (Nat.mul (mb.getM 0 (be i2)).c2 (ml.getM (bh i0) 0).c0))
          (Nat.add (Nat.mul (mb.getM 2 (be i2)).c0 (ml.getM (bh i0) 1).c1)
          (Nat.mul (mb.getM 2 (be i2)).c1 (ml.getM (bh i0) 1).c0)))
          (Nat.add (Nat.mul (mb.getM 1 (be i2)).c0 (ml.getM (bh i0) 2).c1)
          (Nat.mul (mb.getM 1 (be i2)).c1 (ml.getM (bh i0) 2).c0))
 | _=>Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (mb.getM 0 (be i2)).c0 (ml.getM (bh i0) 0).c3)
          (Nat.mul (mb.getM 0 (be i2)).c1 (ml.getM (bh i0) 0).c2))
          (Nat.mul (mb.getM 0 (be i2)).c2 (ml.getM (bh i0) 0).c1))
          (Nat.mul (mb.getM 0 (be i2)).c3 (ml.getM (bh i0) 0).c0))
          (Nat.add (Nat.add (Nat.mul (mb.getM 2 (be i2)).c0 (ml.getM (bh i0) 1).c2)
          (Nat.mul (mb.getM 2 (be i2)).c1 (ml.getM (bh i0) 1).c1))
          (Nat.mul (mb.getM 2 (be i2)).c2 (ml.getM (bh i0) 1).c0)))
          (Nat.add (Nat.add (Nat.mul (mb.getM 1 (be i2)).c0 (ml.getM (bh i0) 2).c2)
          (Nat.mul (mb.getM 1 (be i2)).c1 (ml.getM (bh i0) 2).c1))
          (Nat.mul (mb.getM 1 (be i2)).c2 (ml.getM (bh i0) 2).c0))
def jb (mb ml:bz) (i0 i2:Fin 4):ℕ->ℕ
 | 0=>0
 | 1=>Nat.mul (mb.getM 2 (be i2)).c0 (ml.getM (bh i0) 2).c0
 | 2=>Nat.add (Nat.mul (mb.getM 2 (be i2)).c0 (ml.getM (bh i0) 2).c1)
          (Nat.mul (mb.getM 2 (be i2)).c1 (ml.getM (bh i0) 2).c0)
 | _=>Nat.add (Nat.add (Nat.mul (mb.getM 2 (be i2)).c0 (ml.getM (bh i0) 2).c2)
          (Nat.mul (mb.getM 2 (be i2)).c1 (ml.getM (bh i0) 2).c1))
          (Nat.mul (mb.getM 2 (be i2)).c2 (ml.getM (bh i0) 2).c0)
lemma dy (mt mr:bz) (i0 i2:Fin 4) (d:ℕ) (hd:d≤ 3) :
   jr mt mr i0 i2 d=(ku mt mr i0 i2 d:ℤ)-(ja mt mr i0 i2 d:ℤ):=by
 interval_cases d <;>
   (unfold jr ku ja;
    simp [Fin.sum_univ_four,kf,kg,kh,ki,kj,kk,kl,km,lE,lF,lG,lH,lI,lJ,lK,lL,dq,sum_range_succ,bD.getC];
    try ring)
lemma dz (mb ml:bz) (i0 i2:Fin 4) (d:ℕ) (hd:d≤ 3) :
   js mb ml i0 i2 d=(kv mb ml i0 i2 d:ℤ)-(jb mb ml i0 i2 d:ℤ):=by
 interval_cases d <;>
   (unfold js kv jb;
    simp [Fin.sum_univ_four,kf,kg,kh,ki,kj,kk,kl,km,lE,lF,lG,lH,lI,lJ,lK,lL,dq,sum_range_succ,bD.getC];
    try ring)
lemma kZ (mt mb ml mr:bz) :
   ((gQ mt mb ml mr).1:ℤ)-(gQ mt mb ml mr).2=bb mt mb ml mr 2:=by
 rw [df];simp only [Fin.sum_univ_four,kf,kg,kh,ki,kj,kk,kl,km,sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_zero,Nat.reduceAdd,Nat.reduceSub,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte,dy _ _ _ _ 0 (by omega),dy _ _ _ _ 1 (by omega),dy _ _ _ _ 2 (by omega),dz _ _ _ _ 0 (by omega),dz _ _ _ _ 1 (by omega),dz _ _ _ _ 2 (by omega)]
 let aP:=ku mt mr;let aN:=ja mt mr;let bP:=kv mb ml;let bN:=jb mb ml
 have nb:gQ mt mb ml mr=(nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA
       (nM (aP 0 0 0) (bP 0 0 2)) (nM (aP 0 0 1) (bP 0 0 1)))
       (nM (aP 0 0 2) (bP 0 0 0))) (nM (aN 0 0 1) (bN 0 0 1)))
       (nA (nM (aP 0 1 0) (bP 0 1 1)) (nM (aP 0 1 1) (bP 0 1 0))))
       (nA (nM (aP 0 2 0) (bP 0 2 1)) (nM (aP 0 2 1) (bP 0 2 0))))
       (nA (nM (aP 0 3 0) (bN 0 3 1)) (nM (aN 0 3 1) (bP 0 3 0))))
       (nA (nM (aP 1 0 0) (bP 1 0 1)) (nM (aP 1 0 1) (bP 1 0 0))))
       (nM (aP 1 1 0) (bP 1 1 0)))
       (nM (aP 1 2 0) (bP 1 2 0)))
       (nA (nM (aP 2 0 0) (bP 2 0 1)) (nM (aP 2 0 1) (bP 2 0 0))))
       (nM (aP 2 1 0) (bP 2 1 0)))
       (nM (aP 2 2 0) (bP 2 2 0)))
       (nA (nM (aP 3 0 0) (bN 3 0 1)) (nM (aN 3 0 1) (bP 3 0 0))))
       (nM (aP 3 3 0) (bP 3 3 0)),nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA
       (nM (aP 0 0 0) (bN 0 0 2)) (nM (aP 0 0 1) (bN 0 0 1)))
       (nM (aN 0 0 1) (bP 0 0 1))) (nM (aN 0 0 2) (bP 0 0 0)))
       (nA (nM (aP 0 1 0) (bN 0 1 1)) (nM (aN 0 1 1) (bP 0 1 0))))
       (nA (nM (aP 0 2 0) (bN 0 2 1)) (nM (aN 0 2 1) (bP 0 2 0))))
       (nA (nM (aP 0 3 0) (bP 0 3 1)) (nM (aP 0 3 1) (bP 0 3 0))))
       (nA (nM (aP 1 0 0) (bN 1 0 1)) (nM (aN 1 0 1) (bP 1 0 0))))
       (nM (aP 1 3 0) (bP 1 3 0)))
       (nA (nM (aP 2 0 0) (bN 2 0 1)) (nM (aN 2 0 1) (bP 2 0 0))))
       (nM (aP 2 3 0) (bP 2 3 0)))
       (nA (nM (aP 3 0 0) (bP 3 0 1)) (nM (aP 3 0 1) (bP 3 0 0))))
       (nM (aP 3 1 0) (bP 3 1 0)))
       (nM (aP 3 2 0) (bP 3 2 0))):=rfl
 rw [nb];have h0:∀ i j,ja mt mr i j 0=0∧jb mb ml i j 0=0:=fun _ _=>⟨rfl,rfl⟩;simp only [nA,nM,aP,aN,bP,bN,h0,Nat.cast_zero,sub_zero,aF,cV,Nat.cast_add,Nat.cast_mul];ring
lemma k0 (mt mb ml mr:bz) :
   ((gR mt mb ml mr).1:ℤ)-(gR mt mb ml mr).2=bb mt mb ml mr 3:=by
 rw [df];simp only [Fin.sum_univ_four,kf,kg,kh,ki,kj,kk,kl,km,sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLeDiff,↓reduceIte,dy _ _ _ _ 0 (by omega),dy _ _ _ _ 1 (by omega),dy _ _ _ _ 2 (by omega),dy _ _ _ _ 3 (by omega),dz _ _ _ _ 0 (by omega),dz _ _ _ _ 1 (by omega),dz _ _ _ _ 2 (by omega),dz _ _ _ _ 3 (by omega)]
 let aP:=ku mt mr;let aN:=ja mt mr;let bP:=kv mb ml;let bN:=jb mb ml
 have nb:gR mt mb ml mr=(nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA
       (nM (aP 0 0 0) (bP 0 0 3)) (nM (aP 0 0 1) (bP 0 0 2)))
       (nM (aP 0 0 2) (bP 0 0 1))) (nM (aP 0 0 3) (bP 0 0 0)))
       (nM (aN 0 0 1) (bN 0 0 2))) (nM (aN 0 0 2) (bN 0 0 1)))
       (nA (nA (nA (nM (aP 0 1 0) (bP 0 1 2)) (nM (aP 0 1 1) (bP 0 1 1))) (nM (aP 0 1 2) (bP 0 1 0))) (nM (aN 0 1 1) (bN 0 1 1))))
       (nA (nA (nA (nM (aP 0 2 0) (bP 0 2 2)) (nM (aP 0 2 1) (bP 0 2 1))) (nM (aP 0 2 2) (bP 0 2 0))) (nM (aN 0 2 1) (bN 0 2 1))))
       (nA (nA (nA (nM (aP 0 3 0) (bN 0 3 2)) (nM (aP 0 3 1) (bN 0 3 1))) (nM (aN 0 3 1) (bP 0 3 1))) (nM (aN 0 3 2) (bP 0 3 0))))
       (nA (nA (nA (nM (aP 1 0 0) (bP 1 0 2)) (nM (aP 1 0 1) (bP 1 0 1))) (nM (aP 1 0 2) (bP 1 0 0))) (nM (aN 1 0 1) (bN 1 0 1))))
       (nA (nM (aP 1 1 0) (bP 1 1 1)) (nM (aP 1 1 1) (bP 1 1 0))))
       (nA (nM (aP 1 2 0) (bP 1 2 1)) (nM (aP 1 2 1) (bP 1 2 0))))
       (nA (nM (aP 1 3 0) (bN 1 3 1)) (nM (aN 1 3 1) (bP 1 3 0))))
       (nA (nA (nA (nM (aP 2 0 0) (bP 2 0 2)) (nM (aP 2 0 1) (bP 2 0 1))) (nM (aP 2 0 2) (bP 2 0 0))) (nM (aN 2 0 1) (bN 2 0 1))))
       (nA (nM (aP 2 1 0) (bP 2 1 1)) (nM (aP 2 1 1) (bP 2 1 0))))
       (nA (nM (aP 2 2 0) (bP 2 2 1)) (nM (aP 2 2 1) (bP 2 2 0))))
       (nA (nM (aP 2 3 0) (bN 2 3 1)) (nM (aN 2 3 1) (bP 2 3 0))))
       (nA (nA (nA (nM (aP 3 0 0) (bN 3 0 2)) (nM (aP 3 0 1) (bN 3 0 1))) (nM (aN 3 0 1) (bP 3 0 1))) (nM (aN 3 0 2) (bP 3 0 0))))
       (nA (nM (aP 3 1 0) (bN 3 1 1)) (nM (aN 3 1 1) (bP 3 1 0))))
       (nA (nM (aP 3 2 0) (bN 3 2 1)) (nM (aN 3 2 1) (bP 3 2 0))))
       (nA (nM (aP 3 3 0) (bP 3 3 1)) (nM (aP 3 3 1) (bP 3 3 0))),nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA
       (nM (aP 0 0 0) (bN 0 0 3)) (nM (aP 0 0 1) (bN 0 0 2)))
       (nM (aP 0 0 2) (bN 0 0 1))) (nM (aN 0 0 1) (bP 0 0 2)))
       (nM (aN 0 0 2) (bP 0 0 1))) (nM (aN 0 0 3) (bP 0 0 0)))
       (nA (nA (nA (nM (aP 0 1 0) (bN 0 1 2)) (nM (aP 0 1 1) (bN 0 1 1))) (nM (aN 0 1 1) (bP 0 1 1))) (nM (aN 0 1 2) (bP 0 1 0))))
       (nA (nA (nA (nM (aP 0 2 0) (bN 0 2 2)) (nM (aP 0 2 1) (bN 0 2 1))) (nM (aN 0 2 1) (bP 0 2 1))) (nM (aN 0 2 2) (bP 0 2 0))))
       (nA (nA (nA (nM (aP 0 3 0) (bP 0 3 2)) (nM (aP 0 3 1) (bP 0 3 1))) (nM (aP 0 3 2) (bP 0 3 0))) (nM (aN 0 3 1) (bN 0 3 1))))
       (nA (nA (nA (nM (aP 1 0 0) (bN 1 0 2)) (nM (aP 1 0 1) (bN 1 0 1))) (nM (aN 1 0 1) (bP 1 0 1))) (nM (aN 1 0 2) (bP 1 0 0))))
       (nA (nM (aP 1 1 0) (bN 1 1 1)) (nM (aN 1 1 1) (bP 1 1 0))))
       (nA (nM (aP 1 2 0) (bN 1 2 1)) (nM (aN 1 2 1) (bP 1 2 0))))
       (nA (nM (aP 1 3 0) (bP 1 3 1)) (nM (aP 1 3 1) (bP 1 3 0))))
       (nA (nA (nA (nM (aP 2 0 0) (bN 2 0 2)) (nM (aP 2 0 1) (bN 2 0 1))) (nM (aN 2 0 1) (bP 2 0 1))) (nM (aN 2 0 2) (bP 2 0 0))))
       (nA (nM (aP 2 1 0) (bN 2 1 1)) (nM (aN 2 1 1) (bP 2 1 0))))
       (nA (nM (aP 2 2 0) (bN 2 2 1)) (nM (aN 2 2 1) (bP 2 2 0))))
       (nA (nM (aP 2 3 0) (bP 2 3 1)) (nM (aP 2 3 1) (bP 2 3 0))))
       (nA (nA (nA (nM (aP 3 0 0) (bP 3 0 2)) (nM (aP 3 0 1) (bP 3 0 1))) (nM (aP 3 0 2) (bP 3 0 0))) (nM (aN 3 0 1) (bN 3 0 1))))
       (nA (nM (aP 3 1 0) (bP 3 1 1)) (nM (aP 3 1 1) (bP 3 1 0))))
       (nA (nM (aP 3 2 0) (bP 3 2 1)) (nM (aP 3 2 1) (bP 3 2 0))))
       (nA (nM (aP 3 3 0) (bN 3 3 1)) (nM (aN 3 3 1) (bP 3 3 0)))):=rfl
 rw [nb];have h0:∀ i j,ja mt mr i j 0=0∧jb mb ml i j 0=0:=fun _ _=>⟨rfl,rfl⟩;simp only [nA,nM,aP,aN,bP,bN,h0,Nat.cast_zero,sub_zero,aF,cV,Nat.cast_add,Nat.cast_mul];ring
def aY (t dtp:ℕ):Option ℕ:=
 let bp:=t+dtp
 if bp≤ 4∨11≤ bp then none else some (bp-5)
def br (t:bW):Prop:=∀ (i j:ℕ) (a0 a1:ℕ),(((t.get i).get j).getA a0 a1).NzValid
def bu (c:cx) (tbT tbB tbL tbR:bW) (ac:ℕ):ℤ:=if 6≤ c.cs00+ac then 0 else
 let rem:=5-c.cs00-ac
 let ch:=3-ac
 let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
 let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
 ∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ ch then
     match aY t0 c.dt0p,aY t1 c.dt1p,aY l0 c.dl0p,aY l1 c.dl1p with
     | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
           bb (aT.getA t0 t1) (aB.getA b1 b0) (aL.getA l0 l1) (aR.getA r1 r0)
             (rem-(t0+t1+l0+l1))
         else 0
     | _,_,_,_=>0
   else 0
def jj (aT aB:cu bz) (dt0p dt1p t0 t1:ℕ):aA:=match aY t0 dt0p,aY t1 dt1p with
 | some b0,some b1=>if b0+b1≤ 5 then
       let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0
       if !mt.nz||!mb.nz then aA.zero else
       let t00:=mt.m00;let b00:=mb.m00
       ⟨t00.c0*b00.c0,t00.c1*b00.c0+t00.c0*b00.c1,mt.m10.c0*b00.c0,mt.m20.c0*b00.c0,mt.m01.c0*b00.c0,mt.m02.c0*b00.c0,t00.c0*mb.m01.c0,t00.c0*mb.m02.c0,t00.c0*mb.m10.c0,t00.c0*mb.m20.c0⟩
     else aA.zero
 | _,_=>aA.zero
def jc (aL aR:cu bz) (dl0p dl1p l0 l1:ℕ):aA:=match aY l0 dl0p,aY l1 dl1p with
 | some r0,some r1=>if r0+r1≤ 5 then
       let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0
       if !ml.nz||!mr.nz then aA.zero else
       let l00:=ml.m00;let r00:=mr.m00
       ⟨l00.c0*r00.c0,l00.c1*r00.c0+l00.c0*r00.c1,ml.m10.c0*r00.c0,ml.m20.c0*r00.c0,l00.c0*mr.m10.c0,l00.c0*mr.m20.c0,l00.c0*mr.m01.c0,l00.c0*mr.m02.c0,ml.m01.c0*r00.c0,ml.m02.c0*r00.c0⟩
     else aA.zero
 | _,_=>aA.zero
lemma ce (a:aA):aA.add a aA.zero=a:=by
 cases a;simp [aA.add,aA.zero]
lemma hY (aT aB:cu bz) (dt0p dt1p u:ℕ) :
   dv aT aB dt0p dt1p u=dL (u+1) aA.zero (fun t0 acc=>aA.add acc (jj aT aB dt0p dt1p t0 (u-t0))):=by
 unfold dv
 congr 1;funext t0 acc
 unfold jj aY;simp only [aF,bm,cV,Bool.or_eq_true,Nat.ble_eq]
 by_cases h1:t0+dt0p≤ 4∨11≤ t0+dt0p
 . rw [if_pos (Or.inl (Or.inl h1)),if_pos h1];exact (ce acc).symm
 . by_cases h2:u-t0+dt1p≤ 4∨11≤ u-t0+dt1p
   . have ev:(((t0+dt0p≤ 4∨11≤ t0+dt0p)∨u-t0+dt1p≤ 4)∨11≤ u-t0+dt1p):=by tauto
     rw [if_pos ev,if_neg h1,if_pos h2];exact (ce acc).symm
   . have ev:¬ (((t0+dt0p≤ 4∨11≤ t0+dt0p)∨u-t0+dt1p≤ 4)∨11≤ u-t0+dt1p):=by tauto
     rw [if_neg ev,if_neg h1,if_neg h2];dsimp only
     by_cases h3:t0+dt0p-5+(u-t0+dt1p-5)≤ 5
     . rw [if_neg (by omega),if_pos h3]
       by_cases h4:(!(aT.getA t0 (u-t0)).nz||!(aB.getA (u-t0+dt1p-5) (t0+dt0p-5)).nz)=true
       . rw [if_pos (by simpa using h4),if_pos (by simpa using h4)];exact (ce acc).symm
       . rw [if_neg (by simpa using h4),if_neg (by simpa using h4)]
     . rw [if_pos (by omega),if_neg h3];exact (ce acc).symm
lemma hX (aL aR:cu bz) (dl0p dl1p v:ℕ) :
   du aL aR dl0p dl1p v=dL (v+1) aA.zero (fun l0 acc=>aA.add acc (jc aL aR dl0p dl1p l0 (v-l0))):=by
 unfold du
 congr 1;funext l0 acc
 unfold jc aY;simp only [aF,bm,cV,Bool.or_eq_true,Nat.ble_eq]
 by_cases h1:l0+dl0p≤ 4∨11≤ l0+dl0p
 . rw [if_pos (Or.inl (Or.inl h1)),if_pos h1];exact (ce acc).symm
 . by_cases h2:v-l0+dl1p≤ 4∨11≤ v-l0+dl1p
   . have ev:(((l0+dl0p≤ 4∨11≤ l0+dl0p)∨v-l0+dl1p≤ 4)∨11≤ v-l0+dl1p):=by tauto
     rw [if_pos ev,if_neg h1,if_pos h2];exact (ce acc).symm
   . have ev:¬ (((l0+dl0p≤ 4∨11≤ l0+dl0p)∨v-l0+dl1p≤ 4)∨11≤ v-l0+dl1p):=by tauto
     rw [if_neg ev,if_neg h1,if_neg h2];dsimp only
     by_cases h3:l0+dl0p-5+(v-l0+dl1p-5)≤ 5
     . rw [if_neg (by omega),if_pos h3]
       by_cases h4:(!(aL.getA l0 (v-l0)).nz||!(aR.getA (v-l0+dl1p-5) (l0+dl0p-5)).nz)=true
       . rw [if_pos (by simpa using h4),if_pos (by simpa using h4)];exact (ce acc).symm
       . rw [if_neg (by simpa using h4),if_neg (by simpa using h4)]
     . rw [if_pos (by omega),if_neg h3];exact (ce acc).symm
lemma iP (aT aB aL aR:cu bz) (dt0p dt1p dl0p dl1p u v:ℕ)
   (hT:∀ x y,(aT.getA x y).NzValid) (hB:∀ x y,(aB.getA x y).NzValid)
   (hL:∀ x y,(aL.getA x y).NzValid) (hR:∀ x y,(aR.getA x y).NzValid) :
   (((dv aT aB dt0p dt1p u).s00*(du aL aR dl0p dl1p v).s00:ℕ):ℤ)=∑ t0∈range (u+1),∑ l0∈range (v+1),match aY t0 dt0p,aY (u-t0) dt1p,aY l0 dl0p,aY (v-l0) dl1p with
       | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
             bb (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 0
           else 0
       | _,_,_,_=>0:=by
 rw [hY,hX];have htb:=(gn (u+1) aA.zero (fun t0=>jj aT aB dt0p dt1p t0 (u-t0))).1;have hlr:=(gn (v+1) aA.zero (fun l0=>jc aL aR dl0p dl1p l0 (v-l0))).1;rw [htb,hlr];simp only [aA.zero,Nat.zero_add,Nat.cast_mul,Nat.cast_sum];rw [sum_mul];refine sum_congr rfl fun t0 _=>?_;rw [mul_sum];refine sum_congr rfl fun l0 _=>?_;unfold jj jc
 cases aY t0 dt0p <;> cases aY (u-t0) dt1p <;> cases aY l0 dl0p <;> cases aY (v-l0) dl1p
 all_goals try (simp [aA.zero])
 rename_i b0 b1 r0 r1
 by_cases hbr:b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos hbr.1,if_pos hbr.2,if_pos hbr]
   by_cases hnz:((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false)∨((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false)
   . have jR:bb (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 0=0:=by
       apply cB (by omega) (hT _ _) (hB _ _) (hL _ _) (hR _ _)
       tauto
     rw [jR];rcases hnz with h1 | h2
     . rw [if_pos h1];simp
     . rw [if_pos h2];simp
   . have h1:¬ ((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false):=fun h=>hnz (Or.inl h)
     have h2:¬ ((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false):=fun h=>hnz (Or.inr h);rw [if_neg h1,if_neg h2];simp only [kH,Nat.cast_mul];ring
 . rw [if_neg hbr];by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5
   . exact absurd ⟨h1,h2⟩ hbr
   . simp [h1,h2]
   . simp [h1,h2]
   . simp [h1,h2]
lemma iQ (aT aB aL aR:cu bz) (dt0p dt1p dl0p dl1p u v:ℕ)
   (hT:∀ x y,(aT.getA x y).NzValid) (hB:∀ x y,(aB.getA x y).NzValid)
   (hL:∀ x y,(aL.getA x y).NzValid) (hR:∀ x y,(aR.getA x y).NzValid) :
   let d:=ex (dv aT aB dt0p dt1p u) (du aL aR dl0p dl1p v)
   (d.1:ℤ)-d.2=∑ t0∈range (u+1),∑ l0∈range (v+1),match aY t0 dt0p,aY (u-t0) dt1p,aY l0 dl0p,aY (v-l0) dl1p with
       | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
             bb (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 1
           else 0
       | _,_,_,_=>0:=by
 dsimp only;rw [hY,hX];have htb:=gn (u+1) aA.zero (fun t0=>jj aT aB dt0p dt1p t0 (u-t0));have hlr:=gn (v+1) aA.zero (fun l0=>jc aL aR dl0p dl1p l0 (v-l0));rcases htb with ⟨ht0,ht1,hti1,hti2,htj1,htj2,htk1,htk2,htl1,htl2⟩;rcases hlr with ⟨hl0,hl1,hli1,hli2,hlj1,hlj2,hlk1,hlk2,hll1,hll2⟩;unfold ex;dsimp only;rw [ht0,ht1,hti1,hti2,htj1,htj2,htk1,htk2,htl1,htl2,hl0,hl1,hli1,hli2,hlj1,hlj2,hlk1,hlk2,hll1,hll2];simp only [aA.zero,Nat.zero_add,aF,cV,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
 have o5:∀ (F G:ℕ->ℤ),(∑ t0∈range (u+1),F t0)*(∑ l0∈range (v+1),G l0)=∑ t0∈range (u+1),∑ l0∈range (v+1),F t0*G l0:=by
   intro F G;rw [sum_mul];refine sum_congr rfl fun t0 _=>mul_sum ..
 simp only [o5,← sum_add_distrib,← sum_sub_distrib];refine sum_congr rfl fun t0 _=>sum_congr rfl fun l0 _=>?_;unfold jj jc
 cases aY t0 dt0p <;> cases aY (u-t0) dt1p <;> cases aY l0 dl0p <;> cases aY (v-l0) dl1p
 all_goals try (simp [aA.zero])
 rename_i b0 b1 r0 r1
 by_cases hbr:b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos hbr.1,if_pos hbr.2,if_pos hbr]
   by_cases hnz:((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false)∨((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false)
   . have jR:bb (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 1=0:=by
       apply cB (by omega) (hT _ _) (hB _ _) (hL _ _) (hR _ _)
       tauto
     rw [jR];rcases hnz with h1 | h2
     . rw [if_pos h1];simp
     . rw [if_pos h2];simp
   . have h1:¬ ((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false):=fun h=>hnz (Or.inl h)
     have h2:¬ ((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false):=fun h=>hnz (Or.inr h);rw [if_neg h1,if_neg h2];simp only [kI,Nat.cast_add,Nat.cast_mul];try ring
 . rw [if_neg hbr];by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5
   . exact absurd ⟨h1,h2⟩ hbr
   . simp [h1,h2]
   . simp [h1,h2]
   . simp [h1,h2]
lemma iV (rem:ℕ) (f:ℕ->ℕ->ℕ->ℕ->ℤ) :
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
 have oT:(∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),∑ u∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)=∑ u∈range (rem+1),∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0:=by
   trans (∑ t0∈range (rem+1),∑ u∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
   . refine sum_congr rfl fun t0 _=>?_
     trans (∑ t1∈range (rem+1),∑ u∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
     . refine sum_congr rfl fun t1 _=>?_
       trans (∑ l0∈range (rem+1),∑ u∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
       . refine sum_congr rfl fun l0 _=>sum_comm
       . exact sum_comm
     . exact sum_comm
   . exact sum_comm
 rw [oT];refine sum_congr rfl fun u hu=>?_;simp only [mem_range] at hu;rw [← sum_subset (range_mono (show u+1≤ rem+1 by omega))]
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
lemma kW (hi:ℕ) (f:ℕ->ℕ->ℕ->ℕ->ℤ) :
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
def aC (c:cx) (tbT tbB tbL tbR:bW) (t0 t1 l0 l1 tc:ℕ):ℤ:=match aY t0 c.dt0p,aY t1 c.dt1p,aY l0 c.dl0p,aY l1 c.dl1p with
 | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
       bb (((tbT.get c.brTL).get c.brTR).getA t0 t1)
         (((tbB.get c.brBL).get c.brBR).getA b1 b0)
         (((tbL.get c.brLT).get c.brLB).getA l0 l1)
         (((tbR.get c.brRT).get c.brRB).getA r1 r0) tc
     else 0
 | _,_,_,_=>0
lemma iC (c:cx) (tbT tbB tbL tbR:bW) (ac:ℕ)
   (hcs:c.cs00+ac≤ 5) (hcE:ac≤ 3)
   (hT:br tbT) (hB:br tbB)
   (hL:br tbL) (hR:br tbR) :
   let rem:=5-c.cs00-ac
   let ch:=3-ac
   let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
   let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
   bu c tbT tbB tbL tbR ac=(∑ u∈range (rem+1),(((dv aT aB c.dt0p c.dt1p u).s00*(du aL aR c.dl0p c.dl1p (rem-u)).s00:ℕ):ℤ))+(if 1≤ rem∧1≤ ch then
       ∑ u∈range rem,
         let d:=ex (dv aT aB c.dt0p c.dt1p u) (du aL aR c.dl0p c.dl1p (rem-1 - u))
         (d.1:ℤ)-d.2
      else 0)+(if 2≤ rem∧2≤ ch then
       let hi:=rem-2
       ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
         let tc:=rem-t0-t1-l0-l1
         if tc≤ ch then aC c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
      else 0):=by
 dsimp only;unfold bu;rw [if_neg (by omega)];dsimp only
 set rem:=5-c.cs00-ac
 set ch:=3-ac
 set aT:=(tbT.get c.brTL).get c.brTR
 set aB:=(tbB.get c.brBL).get c.brBR
 set aL:=(tbL.get c.brLT).get c.brLB
 set aR:=(tbR.get c.brRT).get c.brRB
 have h0:(∑ u∈range (rem+1),(((dv aT aB c.dt0p c.dt1p u).s00*(du aL aR c.dl0p c.dl1p (rem-u)).s00:ℕ):ℤ))=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1=rem then aC c tbT tbB tbL tbR t0 t1 l0 l1 0 else 0:=by
   rw [iV rem (fun t0 t1 l0 l1=>aC c tbT tbB tbL tbR t0 t1 l0 l1 0)];refine sum_congr rfl fun u _=>?_;exact iP aT aB aL aR c.dt0p c.dt1p c.dl0p c.dl1p u (rem-u)
     (hT _ _) (hB _ _) (hL _ _) (hR _ _)
 have h1:(if 1≤ rem∧1≤ ch then
     ∑ u∈range rem,
       let d:=ex (dv aT aB c.dt0p c.dt1p u) (du aL aR c.dl0p c.dl1p (rem-1 - u))
       (d.1:ℤ)-d.2
     else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1+1=rem∧1≤ ch then
         aC c tbT tbB tbL tbR t0 t1 l0 l1 1 else 0:=by
   by_cases h1c:1≤ rem∧1≤ ch
   . rw [if_pos h1c]
     have hr:rem=(rem-1)+1:=by omega
     have kc:(∑ u∈range ((rem-1)+1),
         let d:=ex (dv aT aB c.dt0p c.dt1p u) (du aL aR c.dl0p c.dl1p (rem-1 - u))
         (d.1:ℤ)-d.2)=∑ t0∈range ((rem-1)+1),∑ t1∈range ((rem-1)+1),∑ l0∈range ((rem-1)+1),∑ l1∈range ((rem-1)+1),if t0+t1+l0+l1=rem-1 then aC c tbT tbB tbL tbR t0 t1 l0 l1 1 else 0:=by
       rw [iV (rem-1) (fun t0 t1 l0 l1=>aC c tbT tbB tbL tbR t0 t1 l0 l1 1)];refine sum_congr rfl fun u _=>?_;exact iQ aT aB aL aR c.dt0p c.dt1p c.dl0p c.dl1p u (rem-1 - u)
         (hT _ _) (hB _ _) (hL _ _) (hR _ _)
     rw [← hr] at kc;rw [kc];symm;rw [← sum_subset (range_mono (show rem≤ rem+1 by omega))]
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
 have h2:(if 2≤ rem∧2≤ ch then
     let hi:=rem-2
     ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
       let tc:=rem-t0-t1-l0-l1
       if tc≤ ch then aC c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
     else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1+2≤ rem∧rem-(t0+t1+l0+l1)≤ ch then
         aC c tbT tbB tbL tbR t0 t1 l0 l1 (rem-(t0+t1+l0+l1)) else 0:=by
   by_cases h2c:2≤ rem∧2≤ ch
   . rw [if_pos h2c]
     dsimp only;have fe:=kW (rem-2) (fun t0 t1 l0 l1=>if rem-t0-t1-l0-l1≤ ch then
         aC c tbT tbB tbL tbR t0 t1 l0 l1 (rem-t0-t1-l0-l1) else 0)
     have hr2:rem-2+3=rem+1:=by omega
     rw [hr2] at fe;rw [fe];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_;have nJ:rem-t0-t1-l0-l1=rem-(t0+t1+l0+l1):=by omega
     rw [nJ];split_ifs <;> first | rfl | omega
   . rw [if_neg h2c];symm
     refine sum_eq_zero fun t0 _=>sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 rw [h0,h1,h2];simp only [← sum_add_distrib];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_;change (if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ ch then
     aC c tbT tbB tbL tbR t0 t1 l0 l1 (rem-(t0+t1+l0+l1)) else 0)=_
 by_cases hle:t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ ch
 . rw [if_pos hle]
   rcases (show t0+t1+l0+l1=rem∨t0+t1+l0+l1+1=rem∨t0+t1+l0+l1+2≤ rem by omega) with
     heq | mF | h2le
   . have htc:rem-(t0+t1+l0+l1)=0:=by omega
     rw [htc,if_pos heq,if_neg (by omega),if_neg (by omega)];ring
   . have htc:rem-(t0+t1+l0+l1)=1:=by omega
     rw [htc,if_neg (by omega),if_pos ⟨mF,by omega⟩,if_neg (by omega)];ring
   . rw [if_neg (by omega),if_neg (by omega),if_pos ⟨h2le,hle.2⟩];ring
 . rw [if_neg hle,if_neg (by omega),if_neg (by omega),if_neg (by omega)];ring
lemma hK {α:Type} (f:ℕ->α) (z:α) (az u:ℕ)
   (hrem:az≤ 5) (hu:u≤ az) :
   (kQ.mk (f 0) (if Nat.ble 1 az then f 1 else z)
     (if Nat.ble 2 az then f 2 else z) (if Nat.ble 3 az then f 3 else z)
     (if Nat.ble 4 az then f 4 else z) (if Nat.ble 5 az then f 5 else z)).get u=f u:=by
 have hu5:u≤ 5:=by omega
 interval_cases u <;> simp [kQ.get,Nat.ble_eq] <;> omega
lemma jv (cs:List cx) (tbT tbB tbL tbR:bW) (ac:ℕ)
   (hcE:ac≤ 3)
   (hT:br tbT) (hB:br tbB)
   (hL:br tbL) (hR:br tbR) :
   ci cs tbT tbB tbL tbR ac=(cs.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bu c tbT tbB tbL tbR ac).sum:=by
 unfold ci;dsimp only;simp only [Int.ofNat_eq_natCast];rw [g3 cs (0,0) _ (fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bu c tbT tbB tbL tbR ac)]
 . simp
 intro acc c _
 by_cases h6:6≤ c.cs00+ac
 . have nT:Nat.ble 6 (Nat.add c.cs00 ac)=true:=Nat.ble_eq.mpr h6
   rw [if_pos nT];have hcz:bu c tbT tbB tbL tbR ac=0:=by unfold bu;rw [if_pos h6]
   rw [hcz];ring
 . have nT:Nat.ble 6 (Nat.add c.cs00 ac)=false:=by
     rw [Bool.eq_false_iff];intro h;exact h6 (Nat.ble_eq.mp h)
   rw [if_neg (by rw [nT];decide)]
   set az:=5-c.cs00-ac
   set ch:=3-ac
   set aT:=(tbT.get c.brTL).get c.brTR
   set aB:=(tbB.get c.brBL).get c.brBR
   set aL:=(tbL.get c.brLT).get c.brLB
   set aR:=(tbR.get c.brRT).get c.brRB
   have nD:az≤ 5:=by omega
   have hmax3:ch≤ 3:=by omega
   set tbA:kQ aA:=⟨dv aT aB c.dt0p c.dt1p 0,if Nat.ble 1 az then dv aT aB c.dt0p c.dt1p 1 else aA.zero,if Nat.ble 2 az then dv aT aB c.dt0p c.dt1p 2 else aA.zero,if Nat.ble 3 az then dv aT aB c.dt0p c.dt1p 3 else aA.zero,if Nat.ble 4 az then dv aT aB c.dt0p c.dt1p 4 else aA.zero,if Nat.ble 5 az then dv aT aB c.dt0p c.dt1p 5 else aA.zero⟩
   set lrA:kQ aA:=⟨du aL aR c.dl0p c.dl1p 0,if Nat.ble 1 az then du aL aR c.dl0p c.dl1p 1 else aA.zero,if Nat.ble 2 az then du aL aR c.dl0p c.dl1p 2 else aA.zero,if Nat.ble 3 az then du aL aR c.dl0p c.dl1p 3 else aA.zero,if Nat.ble 4 az then du aL aR c.dl0p c.dl1p 4 else aA.zero,if Nat.ble 5 az then du aL aR c.dl0p c.dl1p 5 else aA.zero⟩
   have oy:∀ u ≤ az,tbA.get u=dv aT aB c.dt0p c.dt1p u:=fun u hu=>hK (dv aT aB c.dt0p c.dt1p) aA.zero az u nD hu;have pc:∀ v ≤ az,lrA.get v=du aL aR c.dl0p c.dl1p v:=fun v hv=>hK (du aL aR c.dl0p c.dl1p) aA.zero az v nD hv
   set p0:=ii (Nat.add az 1) 0 fun u s=>Nat.add s (Nat.mul (tbA.get u).s00 (lrA.get (Nat.sub az u)).s00)
   have hp0:(p0:ℤ)=∑ u∈range (az+1),(((dv aT aB c.dt0p c.dt1p u).s00*(du aL aR c.dl0p c.dl1p (az-u)).s00:ℕ):ℤ):=by
     change (ii (az+1) 0 _:ℤ)=_;rw [lj,Nat.zero_add,Nat.cast_sum];refine sum_congr rfl fun u hu=>?_;simp only [mem_range] at hu;rw [cV,bm,oy u (by omega),pc (az-u) (by omega)]
   set pn1:=if Nat.ble 1 az&&Nat.ble 1 ch then
     fy az (p0,0) fun u s=>
       let (dp,dn):=ex (tbA.get u) (lrA.get (Nat.sub (Nat.sub az 1) u))
       (Nat.add s.1 dp,Nat.add s.2 dn)
     else (p0,0)
   have qu:(pn1.1:ℤ)-pn1.2=(p0:ℤ)+(if 1≤ az∧1≤ ch then
         ∑ u∈range az,
           let d:=ex (dv aT aB c.dt0p c.dt1p u) (du aL aR c.dl0p c.dl1p (az-1 - u))
           (d.1:ℤ)-d.2
        else 0):=by
     dsimp only [pn1]
     by_cases h1:1≤ az∧1≤ ch
     . rw [if_pos (by simp [Nat.ble_eq,h1]),if_pos h1]
       rw [eu az (p0,0) _ (fun u=>
         let d:=ex (dv aT aB c.dt0p c.dt1p u) (du aL aR c.dl0p c.dl1p (az-1 - u))
         (d.1:ℤ)-d.2)]
       . simp
       . intro u s hu
         dsimp only;rw [aF,aF,bm,bm,oy u (by omega),pc (az-1 - u) (by omega)];push_cast;ring
     . rw [if_neg (by simp [Nat.ble_eq,h1]),if_neg h1];simp
   set sub:=if Nat.ble 2 az&&Nat.ble 2 ch then
     let i4:=Nat.sub az 2
     fy (Nat.add i4 1) (pn1.1,pn1.2) fun t0 s0=>
       let b0p:=Nat.add t0 c.dt0p;if Nat.ble b0p 4||Nat.ble 11 b0p then s0 else
       let b0:=Nat.sub b0p 5
       fy (Nat.add (Nat.sub i4 t0) 1) s0 fun t1 s1=>
         let b1p:=Nat.add t1 c.dt1p;if Nat.ble b1p 4||Nat.ble 11 b1p then s1 else
         let b1:=Nat.sub b1p 5;if Nat.ble 6 (Nat.add b0 b1) then s1 else
         let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0;if !mt.nz||!mb.nz then s1 else
         fy (Nat.add (Nat.sub (Nat.sub i4 t0) t1) 1) s1 fun l0 s2=>
           let r0p:=Nat.add l0 c.dl0p;if Nat.ble r0p 4||Nat.ble 11 r0p then s2 else
           let r0:=Nat.sub r0p 5
           fy (Nat.add (Nat.sub (Nat.sub (Nat.sub i4 t0) t1) l0) 1) s2 fun l1 s3=>
             let tc:=Nat.sub (Nat.sub (Nat.sub (Nat.sub az t0) t1) l0) l1
             if Nat.ble (Nat.add ch 1) tc then s3 else
             let r1p:=Nat.add l1 c.dl1p;if Nat.ble r1p 4||Nat.ble 11 r1p then s3 else
             let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then s3 else
             let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0;if !ml.nz||!mr.nz then s3 else
             let (dp,dn):=if Nat.beq tc 2 then gQ mt mb ml mr else gR mt mb ml mr
             (Nat.add s3.1 dp,Nat.add s3.2 dn)
     else (pn1.1,pn1.2)
   have kc:(sub.1:ℤ)-sub.2=(pn1.1:ℤ)-pn1.2+(if 2≤ az∧2≤ ch then
         let hi:=az-2
         ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
           let tc:=az-t0-t1-l0-l1
           if tc≤ ch then aC c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
        else 0):=by
     dsimp only [sub]
     by_cases h2:2≤ az∧2≤ ch
     . rw [if_pos (by simp [Nat.ble_eq,h2]),if_pos h2]
       rw [show Nat.add (Nat.sub az 2) 1=az-2+1 from rfl];rw [eu (az-2+1) (pn1.1,pn1.2) _ (fun t0=>∑ t1∈range (az-2 - t0+1),∑ l0∈range (az-2 - t0-t1+1),∑ l1∈range (az-2 - t0-t1-l0+1),if az-t0-t1-l0-l1≤ ch then
             aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)]
       intro t0 s0 ht0
       by_cases hb0:t0+c.dt0p≤ 4∨11≤ t0+c.dt0p
       . rw [if_pos (by simp [Nat.ble_eq,hb0])]
         have hz:∀ t1 l0 l1,(if az-t0-t1-l0-l1≤ ch then
             aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)=0:=by
           intro t1 l0 l1;split_ifs
           . unfold aC aY;rw [if_pos hb0]
           . rfl
         simp only [hz,sum_const_zero,add_zero]
       . rw [if_neg (by simp [Nat.ble_eq,hb0])]
         have lb:aY t0 c.dt0p=some (t0+c.dt0p-5):=by unfold aY;rw [if_neg hb0]
         rw [show Nat.add (Nat.sub (Nat.sub az 2) t0) 1=az-2 - t0+1 from rfl];rw [eu (az-2 - t0+1) s0 _ (fun t1=>∑ l0∈range (az-2 - t0-t1+1),∑ l1∈range (az-2 - t0-t1-l0+1),if az-t0-t1-l0-l1≤ ch then
               aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)]
         intro t1 s1 ht1
         by_cases hb1:t1+c.dt1p≤ 4∨11≤ t1+c.dt1p
         . rw [if_pos (by simp [Nat.ble_eq,hb1])]
           have hz:∀ l0 l1,(if az-t0-t1-l0-l1≤ ch then
               aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)=0:=by
             intro l0 l1;split_ifs
             . unfold aC;rw [lb];unfold aY;rw [if_pos hb1]
             . rfl
           simp only [hz,sum_const_zero,add_zero]
         . rw [if_neg (by simp [Nat.ble_eq,hb1])]
           have lw:aY t1 c.dt1p=some (t1+c.dt1p-5):=by unfold aY;rw [if_neg hb1]
           by_cases pm:6≤ (t0+c.dt0p-5)+(t1+c.dt1p-5)
           . rw [if_pos (by simp [Nat.ble_eq,pm])]
             have hz:∀ l0 l1,(if az-t0-t1-l0-l1≤ ch then
                 aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)=0:=by
               intro l0 l1;split_ifs
               . unfold aC;rw [lb,lw]
                 cases aY l0 c.dl0p <;> cases aY l1 c.dl1p
                 all_goals try rfl
                 dsimp only;rw [if_neg (by omega)]
               . rfl
             simp only [hz,sum_const_zero,add_zero]
           . rw [if_neg (by simp [Nat.ble_eq,pm])]
             set mt:=aT.getA t0 t1;set mb:=aB.getA (t1+c.dt1p-5) (t0+c.dt0p-5)
             by_cases nQ:(!mt.nz||!mb.nz)=true
             . rw [if_pos (by simpa [aF,bm] using nQ)]
               have hz:∀ l0 l1,(if az-t0-t1-l0-l1≤ ch then
                   aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)=0:=by
                 intro l0 l1;split_ifs with htc
                 . unfold aC;rw [lb,lw]
                   cases aY l0 c.dl0p <;> cases aY l1 c.dl1p
                   all_goals try rfl
                   dsimp only;split_ifs
                   . apply cB (by omega) (hT _ _ _ _) (hB _ _ _ _) (hL _ _ _ _) (hR _ _ _ _)
                     simp only [Bool.or_eq_true,Bool.not_eq_true'] at nQ;tauto
                   . rfl
                 . rfl
               simp only [hz,sum_const_zero,add_zero]
             . rw [if_neg (by simpa [aF,bm] using nQ)]
               rw [show Nat.add (Nat.sub (Nat.sub (Nat.sub az 2) t0) t1) 1=az-2 - t0-t1+1 from rfl];rw [eu (az-2 - t0-t1+1) s1 _ (fun l0=>∑ l1∈range (az-2 - t0-t1-l0+1),if az-t0-t1-l0-l1≤ ch then
                     aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)]
               intro l0 s2 hl0
               by_cases hr0:l0+c.dl0p≤ 4∨11≤ l0+c.dl0p
               . rw [if_pos (by simp [Nat.ble_eq,hr0])]
                 have hz:∀ l1,(if az-t0-t1-l0-l1≤ ch then
                     aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)=0:=by
                   intro l1;split_ifs
                   . unfold aC;rw [lb,lw];unfold aY;rw [if_pos hr0]
                   . rfl
                 simp only [hz,sum_const_zero,add_zero]
               . rw [if_neg (by simp [Nat.ble_eq,hr0])]
                 have nj:aY l0 c.dl0p=some (l0+c.dl0p-5):=by unfold aY;rw [if_neg hr0]
                 rw [show Nat.add (Nat.sub (Nat.sub (Nat.sub (Nat.sub az 2) t0) t1) l0) 1=az-2 - t0-t1-l0+1 from rfl];rw [eu (az-2 - t0-t1-l0+1) s2 _ (fun l1=>if az-t0-t1-l0-l1≤ ch then
                     aC c tbT tbB tbL tbR t0 t1 l0 l1 (az-t0-t1-l0-l1) else 0)]
                 intro l1 s3 hl1
                 set tc:=az-t0-t1-l0-l1
                 have htc2:2≤ tc:=by omega
                 by_cases mD:tc≤ ch
                 . rw [if_neg (by simp [Nat.ble_eq];omega),if_pos mD]
                   by_cases hr1:l1+c.dl1p≤ 4∨11≤ l1+c.dl1p
                   . rw [if_pos (by simp [Nat.ble_eq,hr1])]
                     unfold aC;rw [lb,lw,nj];unfold aY;rw [if_pos hr1];ring
                   . rw [if_neg (by simp [Nat.ble_eq,hr1])]
                     have n7:aY l1 c.dl1p=some (l1+c.dl1p-5):=by unfold aY;rw [if_neg hr1]
                     by_cases oh:6≤ (l0+c.dl0p-5)+(l1+c.dl1p-5)
                     . rw [if_pos (by simp [Nat.ble_eq,oh])]
                       unfold aC;rw [lb,lw,nj,n7];dsimp only;rw [if_neg (by omega)];ring
                     . rw [if_neg (by simp [Nat.ble_eq,oh])]
                       set ml:=aL.getA l0 l1;set mr:=aR.getA (l1+c.dl1p-5) (l0+c.dl0p-5)
                       by_cases nP:(!ml.nz||!mr.nz)=true
                       . rw [if_pos (by simpa [aF,bm] using nP)]
                         unfold aC;rw [lb,lw,nj,n7];dsimp only;rw [if_pos (by omega)]
                         have hz0:bb mt mb ml mr tc=0:=by
                           apply cB (by omega) (hT _ _ _ _) (hB _ _ _ _) (hL _ _ _ _) (hR _ _ _ _);simp only [Bool.or_eq_true,Bool.not_eq_true'] at nP;tauto
                         rw [hz0];ring
                       . rw [if_neg (by simpa [aF,bm] using nP)]
                         unfold aC;rw [lb,lw,nj,n7];dsimp only;have hbr:(t0+c.dt0p-5)+(t1+c.dt1p-5)≤ 5∧(l0+c.dl0p-5)+(l1+c.dl1p-5)≤ 5:=by omega
                         rw [if_pos hbr];have oH:tc=2∨tc=3:=by omega
                         rcases oH with nk | h3eq
                         . have ok:((((az.sub t0).sub t1).sub l0).sub l1).beq 2=true:=by
                             rw [bm,bm,bm,bm];change tc.beq 2=true;rw [nk];rfl
                           rw [if_pos ok,nk];simp only [aF,bm,Nat.cast_add];have ht2:=kZ mt mb ml mr;linarith
                         . have oq:((((az.sub t0).sub t1).sub l0).sub l1).beq 2=false:=by
                             rw [bm,bm,bm,bm];change tc.beq 2=false;rw [h3eq];rfl
                           rw [if_neg (by rw [oq];decide),h3eq];simp only [aF,bm,Nat.cast_add];have ht3:=k0 mt mb ml mr;linarith
                 . rw [if_pos (by simp [Nat.ble_eq];omega),if_neg mD];ring
     . rw [if_neg (by simp [Nat.ble_eq,h2]),if_neg h2];simp
   have hce:=iC c tbT tbB tbL tbR ac (by omega) hcE hT hB hL hR;dsimp only at hce
   have ni:(sub.1:ℤ)-sub.2=bu c tbT tbB tbL tbR ac:=by
     rw [kc,qu,hp0,hce]
   change (let sp:=Nat.mul c.mult sub.1;let sn:=Nat.mul c.mult sub.2
     ((if c.pos then (Nat.add acc.1 sp,Nat.add acc.2 sn) else (Nat.add acc.1 sn,Nat.add acc.2 sp)).1:ℤ) -
     ((if c.pos then (Nat.add acc.1 sp,Nat.add acc.2 sn) else (Nat.add acc.1 sn,Nat.add acc.2 sp)).2:ℤ))=_
   dsimp only
   have hmul_sub:(c.mult:ℤ)*(sub.1:ℤ)-(c.mult:ℤ)*(sub.2:ℤ)=(c.mult:ℤ)*bu c tbT tbB tbL tbR ac:=by
     rw [← mul_sub,ni]
   cases c.pos
   . simp only [Bool.false_eq_true,↓reduceIte,aF,cV,Nat.cast_add,Nat.cast_mul]
     linarith
   . simp only [↓reduceIte,aF,cV,Nat.cast_add,Nat.cast_mul]
     linarith
def cJ (t:bW):Prop:=∀ (i j:ℕ),i< 7->j< 7->∀ (a0 a1:ℕ) (r c:Fin 3),(((t.get i).get j).getA a0 a1).getM r c=(((t.get j).get i).getA a0 a1).getM c r
lemma cS {a b:bD} (h:a.beq b=true):a=b:=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩;unfold bD.beq at h;simp only [Bool.and_eq_true,Nat.beq_eq] at h;rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩;rfl
lemma jd {a b:bz} (h:a.beqTrans b=true) (r c:Fin 3) :
   a.getM r c=b.getM c r:=by
 unfold bz.beqTrans at h;simp only [Bool.and_eq_true] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,kR⟩,er⟩,ev⟩,h20⟩,j6⟩,jq⟩
 fin_cases r <;> fin_cases c <;> simp only [bz.getM]
 . exact cS h00
 . exact cS h01
 . exact cS h02
 . exact cS kR
 . exact cS er
 . exact cS ev
 . exact cS h20
 . exact cS j6
 . exact cS jq
lemma kq {α β:Type} (P:α->β->Prop) (a:cu α) (b:cu β)
   (h0:P a.x0 b.x0) (h1:P a.x1 b.x1) (h2:P a.x2 b.x2) (h3:P a.x3 b.x3)
   (h4:P a.x4 b.x4) (h5:P a.x5 b.x5) (h6:P a.x6 b.x6) (h7:P a.x7 b.x7)
   (h8:P a.x8 b.x8) (h9:P a.x9 b.x9) (kR:P a.x10 b.x10) (er:P a.x11 b.x11)
   (ev:P a.x12 b.x12) (h13:P a.x13 b.x13) (h14:P a.x14 b.x14) (h15:P a.x15 b.x15)
   (h16:P a.x16 b.x16) (h17:P a.x17 b.x17) (h18:P a.x18 b.x18) (h19:P a.x19 b.x19)
   (h20:P a.x20 b.x20) (a0 a1:ℕ):P (a.getA a0 a1) (b.getA a0 a1):=by
 unfold cu.getA;rcases a0 with _ | _ | _ | _ | _ | _ | a0 <;> rcases a1 with _ | _ | _ | _ | _ | _ | a1 <;> assumption
lemma i6 {α:Type} (P:α->α->Prop) (pv:∀ x y,P x y->P y x) (t:gX (gX α))
   (h00:P t.x0.x0 t.x0.x0) (h01:P t.x0.x1 t.x1.x0) (h02:P t.x0.x2 t.x2.x0) (h03:P t.x0.x3 t.x3.x0)
   (h04:P t.x0.x4 t.x4.x0) (h05:P t.x0.x5 t.x5.x0) (h06:P t.x0.x6 t.x6.x0)
   (er:P t.x1.x1 t.x1.x1) (ev:P t.x1.x2 t.x2.x1) (h13:P t.x1.x3 t.x3.x1) (h14:P t.x1.x4 t.x4.x1)
   (h15:P t.x1.x5 t.x5.x1) (h16:P t.x1.x6 t.x6.x1)
   (jq:P t.x2.x2 t.x2.x2) (iK:P t.x2.x3 t.x3.x2) (h24:P t.x2.x4 t.x4.x2) (h25:P t.x2.x5 t.x5.x2)
   (h26:P t.x2.x6 t.x6.x2)
   (mh:P t.x3.x3 t.x3.x3) (h34:P t.x3.x4 t.x4.x3) (h35:P t.x3.x5 t.x5.x3) (h36:P t.x3.x6 t.x6.x3)
   (h44:P t.x4.x4 t.x4.x4) (h45:P t.x4.x5 t.x5.x4) (h46:P t.x4.x6 t.x6.x4)
   (h55:P t.x5.x5 t.x5.x5) (h56:P t.x5.x6 t.x6.x5) (h66:P t.x6.x6 t.x6.x6)
   {i j:ℕ} (hi:i< 7) (hj:j< 7):P ((t.get i).get j) ((t.get j).get i):=by
 interval_cases i <;> interval_cases j <;> simp only [gX.get]
 all_goals first | assumption | exact pv _ _ ‹_›
lemma an {a b:cu bz} (h:a.beqTransMat3 b=true) (a0 a1:ℕ) (r c:Fin 3) :
   (a.getA a0 a1).getM r c=(b.getA a0 a1).getM c r:=by
 unfold cu.beqTransMat3 at h;simp only [Bool.and_eq_true] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,kR⟩,er⟩,ev⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩;exact jd (kq (fun x y=>x.beqTrans y=true) a b
   h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 kR er ev h13 h14 h15 h16 h17 h18 h19 h20 a0 a1) r c
lemma cQ {t:bW} (h:bJ t=true):cJ t:=by
 unfold bJ at h;simp only [Bool.and_eq_true,gX.get] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h03⟩,h04⟩,h05⟩,h06⟩,er⟩,ev⟩,h13⟩,h14⟩,h15⟩,h16⟩,jq⟩,iK⟩,h24⟩,h25⟩,h26⟩,mh⟩,h34⟩,h35⟩,h36⟩,h44⟩,h45⟩,h46⟩,h55⟩,h56⟩,h66⟩;intro i j hi hj a0 a1 r c;exact i6 (fun A B=>∀ a0 a1 r c,(A.getA a0 a1).getM r c=(B.getA a0 a1).getM c r)
   (fun _ _ hab a0 a1 r c=>(hab a0 a1 c r).symm) t
   (an h00) (an h01) (an h02)
   (an h03) (an h04) (an h05)
   (an h06) (an er) (an ev)
   (an h13) (an h14) (an h15)
   (an h16) (an jq) (an iK)
   (an h24) (an h25) (an h26)
   (an mh) (an h34) (an h35)
   (an h36) (an h44) (an h45)
   (an h46) (an h55) (an h56)
   (an h66) hi hj a0 a1 r c
lemma jk (mt mt' mb mb' ml mr:bz) (tc:ℕ)
   (hmt:∀ r c,mt'.getM r c=mt.getM c r)
   (hmb:∀ r c,mb'.getM r c=mb.getM c r) :
   bb mt' mb' mr ml tc=bb mt mb ml mr tc:=by
 unfold bb;rw [sum_comm];refine sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>?_;rw [sum_comm];refine sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>?_;have pP:cO i1*cO i0*cO i3*cO i2=cO i0*cO i1*cO i2*cO i3:=by ring
 rw [pP];congr 1;refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>?_;rw [sum_comm];refine sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;rw [hmt,hmb];have dR:(bA i1+bA i0+bA i3+bA i2+eT+eB+eR+eL=tc)↔(bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc):=by omega
 by_cases hc:bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc
 . rw [if_pos (dR.mpr hc),if_pos hc];ring
 . rw [if_neg (fun h=>hc (dR.mp h)),if_neg hc]
def gs (i:Fin 4):Fin 4:=match i.val with | 0=>0 | 1=>2 | 2=>1 | _=>3
lemma mj:gs 0=0:=rfl
lemma mm:gs 1=2:=rfl
lemma mn:gs 2=1:=rfl
lemma mo:gs 3=3:=rfl
lemma lg (i:Fin 4):be (gs i)=bh i:=by fin_cases i <;> rfl
lemma li (i:Fin 4):bh (gs i)=be i:=by fin_cases i <;> rfl
lemma lf (i:Fin 4):bA (gs i)=bA i:=by fin_cases i <;> rfl
lemma lh (i:Fin 4):cO (gs i)=cO i:=by fin_cases i <;> rfl
lemma en (f:Fin 4->ℤ) :
   ∑ i:Fin 4,f (gs i)=∑ i:Fin 4,f i:=by
 simp only [Fin.sum_univ_four,mj,mm,mn,mo];ring
lemma jl (mt mb ml mr:bz) (tc:ℕ) :
   bb ml mr mt mb tc=bb mt mb ml mr tc:=by
 unfold bb;rw [← en];refine sum_congr rfl fun i0 _=>?_
 have ny:∀ (g:Fin 4->Fin 4->Fin 4->ℤ),(∑ a:Fin 4,∑ b:Fin 4,∑ c:Fin 4,g a b c)=∑ c:Fin 4,∑ b:Fin 4,∑ a:Fin 4,g a b c:=by
   intro g;trans (∑ a:Fin 4,∑ c:Fin 4,∑ b:Fin 4,g a b c)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
 rw [ny,← en];refine sum_congr rfl fun i1 _=>?_;rw [← en];refine sum_congr rfl fun i2 _=>?_;rw [← en];refine sum_congr rfl fun i3 _=>?_;simp only [lg,li,lf,lh];have hs:cO i0*cO i3*cO i2*cO i1=cO i0*cO i1*cO i2*cO i3:=by ring
 rw [hs];congr 1
 have nR:∀ (g:ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range (tc+1),∑ b∈range (tc+1),∑ c∈range (tc+1),∑ d∈range (tc+1),g a b c d)=∑ c∈range (tc+1),∑ d∈range (tc+1),∑ a∈range (tc+1),∑ b∈range (tc+1),g a b c d:=by
   intro g;trans (∑ a∈range (tc+1),∑ c∈range (tc+1),∑ b∈range (tc+1),∑ d∈range (tc+1),g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm]
     refine sum_congr rfl fun c _=>?_;trans (∑ a∈range (tc+1),∑ d∈range (tc+1),∑ b∈range (tc+1),g a b c d)
     . refine sum_congr rfl fun a _=>sum_comm
     . exact sum_comm
 rw [nR];refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;have dR:(bA i0+bA i3+bA i2+bA i1+eL+eR+eT+eB=tc)↔(bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc):=by omega
 by_cases hc:bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc
 . rw [if_pos (dR.mpr hc),if_pos hc];ring
 . rw [if_neg (fun h=>hc (dR.mp h)),if_neg hc]
lemma dQ (t d r:ℕ) :
   aY t d=some r↔r< 6∧t+d=r+5:=by
 unfold aY;dsimp only;split_ifs with h
 . constructor
   . intro h1;cases h1
   . intro ⟨hr,heq⟩;omega
 . constructor
   . intro h1;injection h1 with h2;omega
   . intro ⟨hr,heq⟩;congr 1;omega
lemma gB (c:cx) (tbT tbB tbL tbR:bW) (ac:ℕ) :
   bu c tbT tbB tbL tbR ac=∑ t0∈range 6,∑ t1∈range 6,∑ l0∈range 6,∑ l1∈range 6,if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac then
         aC c tbT tbB tbL tbR t0 t1 l0 l1 (5-(t0+t1+l0+l1+c.cs00+ac))
       else 0:=by
 unfold bu
 by_cases h6:6≤ c.cs00+ac
 . rw [if_pos h6];symm
   refine sum_eq_zero fun t0 _=>sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 . rw [if_neg h6];dsimp only
   set rem:=5-c.cs00-ac
   symm;rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
   . refine sum_congr rfl fun t0 _=>?_
     rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
     . refine sum_congr rfl fun t1 _=>?_
       rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
       . refine sum_congr rfl fun l0 _=>?_
         rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
         . refine sum_congr rfl fun l1 _=>?_
           have dR:(t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac)↔(t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-ac):=by omega
           have kc:5-(t0+t1+l0+l1+c.cs00+ac)=rem-(t0+t1+l0+l1):=by omega
           by_cases hc:t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-ac
           . rw [if_pos (dR.mpr hc),if_pos hc,kc];rfl
           . rw [if_neg (mt dR.mp hc),if_neg hc]
         . intro l1 _ hl1;simp only [mem_range] at hl1;rw [if_neg (by omega)]
       . intro l0 _ hl0;simp only [mem_range] at hl0
         refine sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
     . intro t1 _ ht1;simp only [mem_range] at ht1
       refine sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
   . intro t0 _ ht0;simp only [mem_range] at ht0
     refine sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
lemma cM (c:cx) (tbT tbB tbL tbR:bW) (ac:ℕ) :
   bu c tbT tbB tbL tbR ac=∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
         bb (((tbT.get c.brTL).get c.brTR).getA t0 t1)
           (((tbB.get c.brBL).get c.brBR).getA b1 b0)
           (((tbL.get c.brLT).get c.brLB).getA l0 l1)
           (((tbR.get c.brRT).get c.brRB).getA r1 r0)
           (5-(t0+t1+l0+l1+c.cs00+ac))
       else 0:=by
 rw [gB];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>?_;have l7:∀ l0 l1,(if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac then
       aC c tbT tbB tbL tbR t0 t1 l0 l1 (5-(t0+t1+l0+l1+c.cs00+ac))
      else 0)=∑ b0∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
         bb (((tbT.get c.brTL).get c.brTR).getA t0 t1)
           (((tbB.get c.brBL).get c.brBR).getA b1 b0)
           (((tbL.get c.brLT).get c.brLB).getA l0 l1)
           (((tbR.get c.brRT).get c.brRB).getA r1 r0)
           (5-(t0+t1+l0+l1+c.cs00+ac))
       else 0:=by
   intro l0 l1;unfold aC
   cases hb0:aY t0 c.dt0p with
   | none=>
       have hno:∀ b0< 6,t0+c.dt0p≠b0+5:=fun b0 hb0' heq=>by
         have:=(dQ t0 c.dt0p b0).mpr ⟨hb0',heq⟩;rw [hb0] at this;cases this
       simp only [ite_self];symm;refine sum_eq_zero fun b0 hb0'=>sum_eq_zero fun b1 _=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno b0 (mem_range.mp hb0') h.2.2.1)]
   | some b0=>
       have ⟨hb0lt,hb0eq⟩:=(dQ t0 c.dt0p b0).mp hb0;symm;rw [sum_eq_single b0]
       . cases hb1:aY t1 c.dt1p with
         | none=>
             have hno:∀ b1< 6,t1+c.dt1p≠b1+5:=fun b1 hb1' heq=>by
               have:=(dQ t1 c.dt1p b1).mpr ⟨hb1',heq⟩;rw [hb1] at this;cases this
             simp only [ite_self];refine sum_eq_zero fun b1 hb1'=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno b1 (mem_range.mp hb1') h.2.2.2.1)]
         | some b1=>
             have ⟨hb1lt,hb1eq⟩:=(dQ t1 c.dt1p b1).mp hb1;rw [sum_eq_single b1]
             . cases hr0:aY l0 c.dl0p with
               | none=>
                   have hno:∀ r0< 6,l0+c.dl0p≠r0+5:=fun r0 hr0' heq=>by
                     have:=(dQ l0 c.dl0p r0).mpr ⟨hr0',heq⟩;rw [hr0] at this;cases this
                   simp only [ite_self];refine sum_eq_zero fun r0 hr0'=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno r0 (mem_range.mp hr0') h.2.2.2.2.1)]
               | some r0=>
                   have ⟨hr0lt,hr0eq⟩:=(dQ l0 c.dl0p r0).mp hr0;rw [sum_eq_single r0]
                   . cases hr1:aY l1 c.dl1p with
                     | none=>
                         have hno:∀ r1< 6,l1+c.dl1p≠r1+5:=fun r1 hr1' heq=>by
                           have:=(dQ l1 c.dl1p r1).mpr ⟨hr1',heq⟩;rw [hr1] at this;cases this
                         simp only [ite_self];refine sum_eq_zero fun r1 hr1'=>?_;rw [if_neg (by intro h;exact hno r1 (mem_range.mp hr1') h.2.2.2.2.2.1)]
                     | some r1=>
                         have ⟨hr1lt,hr1eq⟩:=(dQ l1 c.dl1p r1).mp hr1;rw [sum_eq_single r1]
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
 simp_rw [l7]
 let G:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℤ:=fun b0 b1 l0 l1 r0 r1=>if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
     bb (((tbT.get c.brTL).get c.brTR).getA t0 t1)
       (((tbB.get c.brBL).get c.brBR).getA b1 b0)
       (((tbL.get c.brLT).get c.brLB).getA l0 l1)
       (((tbR.get c.brRT).get c.brRB).getA r1 r0)
       (5-(t0+t1+l0+l1+c.cs00+ac))
   else 0
 change (∑ l0∈range 6,∑ l1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)=∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1;trans (∑ l0∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)
 . refine sum_congr rfl fun l0 _=>?_
   trans (∑ b0∈range 6,∑ l1∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)
   . exact sum_comm
   . refine sum_congr rfl fun b0 _=>sum_comm
 . rw [sum_comm]
   refine sum_congr rfl fun b0 _=>sum_comm
lemma gC (c c':cx) (tbT tbB tbL tbR:bW) (ac:ℕ)
   (hT:cJ tbT) (hB:cJ tbB)
   (oL:c.brTL< 7∧c.brTR< 7) (oS:c.brBL< 7∧c.brBR< 7)
   (hbr:c'.brTL=c.brTR∧c'.brTR=c.brTL∧c'.brBL=c.brBR∧c'.brBR=c.brBL∧c'.brLT=c.brRT∧c'.brLB=c.brRB∧c'.brRT=c.brLT∧c'.brRB=c.brLB)
   (hdt:c'.dt0p=c.dt0p∧c'.dt1p=c.dt1p)
   (hdl:c.dl0p+c'.dl1p=10∧c.dl1p+c'.dl0p=10)
   (hcs:c'.cs00+c.dl0p+c.dl1p=c.cs00+10) :
   bu c' tbT tbB tbL tbR ac=bu c tbT tbB tbR tbL ac:=by
 rw [cM,cM];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>?_
 have n3:∀ (g:ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,g a b c d)=∑ d∈range 6,∑ c∈range 6,∑ b∈range 6,∑ a∈range 6,g a b c d:=by
   intro g;trans (∑ a∈range 6,∑ b∈range 6,∑ d∈range 6,∑ c∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_comm
   trans (∑ a∈range 6,∑ d∈range 6,∑ b∈range 6,∑ c∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   rw [sum_comm];refine sum_congr rfl fun d _=>?_;trans (∑ a∈range 6,∑ c∈range 6,∑ b∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
 rw [n3];refine sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;rcases hbr with ⟨hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩;rw [hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB,hdt.1,hdt.2];have hcond':(t0+t1+r1+r0+c'.cs00+ac≤ 5∧5-(t0+t1+r1+r0+c'.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧r1+c'.dl0p=l1+5∧r0+c'.dl1p=l0+5∧b0+b1≤ 5∧l1+l0≤ 5)↔(t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5):=by omega
 by_cases hc:t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos (hcond'.mpr hc),if_pos hc]
   have htc:5-(t0+t1+r1+r0+c'.cs00+ac)=5-(t0+t1+l0+l1+c.cs00+ac):=by omega
   rw [htc];exact jk _ _ _ _ _ _ _
     (fun r c0=>hT c.brTR c.brTL oL.2 oL.1 t0 t1 r c0)
     (fun r c0=>hB c.brBR c.brBL oS.2 oS.1 b1 b0 r c0)
 . rw [if_neg (mt hcond'.mp hc),if_neg hc]
lemma gD (c c':cx) (tbT tbB tbL tbR:bW) (ac:ℕ)
   (hbr:c'.brTL=c.brLT∧c'.brTR=c.brLB∧c'.brBL=c.brRT∧c'.brBR=c.brRB∧c'.brLT=c.brTL∧c'.brLB=c.brTR∧c'.brRT=c.brBL∧c'.brRB=c.brBR)
   (hdt:c'.dt0p=c.dl0p∧c'.dt1p=c.dl1p∧c'.dl0p=c.dt0p∧c'.dl1p=c.dt1p)
   (hcs:c'.cs00=c.cs00) :
   bu c' tbT tbB tbL tbR ac=bu c tbL tbR tbT tbB ac:=by
 rw [cM,cM]
 have n4:∀ (g:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,∑ e∈range 6,∑ f∈range 6,∑ p∈range 6,∑ q∈range 6,g a b c d e f p q)=∑ e∈range 6,∑ f∈range 6,∑ p∈range 6,∑ q∈range 6,∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,g a b c d e f p q:=by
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
 rw [n4];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;rcases hbr with ⟨hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩;rw [hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB,hdt.1,hdt.2.1,hdt.2.2.1,hdt.2.2.2,hcs];have dR:(l0+l1+t0+t1+c.cs00+ac≤ 5∧5-(l0+l1+t0+t1+c.cs00+ac)≤ 3-ac∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧r0+r1≤ 5∧b0+b1≤ 5)↔(t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5):=by omega
 by_cases hc:t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos (dR.mpr hc),if_pos hc]
   have htc:5-(l0+l1+t0+t1+c.cs00+ac)=5-(t0+t1+l0+l1+c.cs00+ac):=by omega
   rw [htc];exact jl _ _ _ _ _
 . rw [if_neg (mt dR.mp hc),if_neg hc]
def fq (f:ℕ->ℕ->ℕ):ℕ:=f 0 0+2*f 0 1+4*f 0 2+8*f 0 3+16*f 1 0+32*f 1 1+64*f 1 2+128*f 1 3+256*f 2 0+512*f 2 1+1024*f 2 2+2048*f 2 3+4096*f 3 0+8192*f 3 1+16384*f 3 2+32768*f 3 3
def bI (m:ℕ):ℕ:=fq fun r c=>ab m r (3-c)
def bB (m:ℕ):ℕ:=fq fun r c=>ab m c r
lemma db (m r c:ℕ):ab m r c≤ 1:=by
 unfold ab mg;exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
lemma fR {f:ℕ->ℕ->ℕ} (hf:∀ r< 4,∀ c< 4,f r c≤ 1)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   ab (fq f) r c=f r c:=by
 unfold ab mg fq;have h00:=hf 0 (by omega) 0 (by omega);have h01:=hf 0 (by omega) 1 (by omega);have h02:=hf 0 (by omega) 2 (by omega);have h03:=hf 0 (by omega) 3 (by omega);have kR:=hf 1 (by omega) 0 (by omega);have er:=hf 1 (by omega) 1 (by omega);have ev:=hf 1 (by omega) 2 (by omega);have h13:=hf 1 (by omega) 3 (by omega);have h20:=hf 2 (by omega) 0 (by omega);have j6:=hf 2 (by omega) 1 (by omega);have jq:=hf 2 (by omega) 2 (by omega);have iK:=hf 2 (by omega) 3 (by omega);have h30:=hf 3 (by omega) 0 (by omega);have h31:=hf 3 (by omega) 1 (by omega);have h32:=hf 3 (by omega) 2 (by omega);have mh:=hf 3 (by omega) 3 (by omega)
 interval_cases r <;> interval_cases c <;>
   (simp only [aF,cV,ik,il];omega)
lemma gv (m r c:ℕ) (hr:r< 4) (hc:c< 4) :
   ab (bI m) r c=ab m r (3-c):=fR (fun _ _ _ _=>db m _ _) hr hc
lemma gw (m r c:ℕ) (hr:r< 4) (hc:c< 4) :
   ab (bB m) r c=ab m c r:=fR (fun _ _ _ _=>db m _ _) hr hc
lemma co (b0 b1 r0 r1:ℕ):cF b0 b1 r0 r1< 7:=by
 rcases b0 with _ | _ | b0 <;> rcases b1 with _ | _ | b1 <;>
   rcases r0 with _ | _ | r0 <;> rcases r1 with _ | _ | r1 <;> simp [cF]
def bE (m:ℕ) (tbT tbB tbL tbR:bW) (ac:ℕ):ℤ:=((bk m 1).map fun c=>(if c.pos then (1:ℤ) else -1)*bu c tbT tbB tbL tbR ac).sum
lemma cy {α:Type} (l:List α) (f:α->List ℤ) :
   (l.flatMap f).sum=(l.map fun a=>(f a).sum).sum:=by
 induction l with | nil=>simp | cons a l ih=>simp [List.flatMap_cons,ih]
lemma dZ (k:ℤ) (l:List ℤ):k*l.sum=(l.map (k*·)).sum:=by
 induction l with | nil=>simp | cons a l ih=>simp [mul_add,ih]
lemma fS (m mult:ℕ) (tbT tbB tbL tbR:bW) (ac:ℕ) :
   ((bk m mult).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bu c tbT tbB tbL tbR ac).sum=(mult:ℤ)*bE m tbT tbB tbL tbR ac:=by
 unfold bE bk;dsimp only;simp only [List.map_flatMap,List.map_map,cy,Function.comp_def];rw [dZ,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s1,tL1,lT1⟩ _=>?_);dsimp only [Function.comp_def];rw [dZ,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s2,tR1,rT1⟩ _=>?_);dsimp only [Function.comp_def];rw [dZ,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s3,bL1,lB1⟩ _=>?_);dsimp only [Function.comp_def];rw [dZ,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s4,bR1,rB1⟩ _=>?_);dsimp only [Function.comp_def];rw [mul_comm _ (mult:ℤ),mul_assoc];rfl
lemma dC {α β:Type} (l1:List α) (l2:List β) (f:α->β->ℤ) :
   (l1.map fun a=>(l2.map fun b=>f a b).sum).sum=(l2.map fun b=>(l1.map fun a=>f a b).sum).sum:=by
 induction l1 with
 | nil=>simp
 | cons a l1 ih=>
     simp only [List.map_cons,List.sum_cons,ih];clear ih
     induction l2 with
     | nil=>simp
     | cons b l2 ih2=>
         simp only [List.map_cons,List.sum_cons];linarith
lemma iA (a b:Bool):da a b=da b a:=by
 cases a <;> cases b <;> rfl
lemma jH (a b c d:Bool) :
   da (da a c) (da b d)=da (da a b) (da c d):=by
 cases a <;> cases b <;> cases c <;> cases d <;> rfl
lemma bi (m i j:ℕ):ao m i j≤ 4:=by
 unfold ao;simp only [aF];have:=db m i j;have:=db m i (j+1);have:=db m (i+1) j;have:=db m (i+1) (j+1);omega
lemma eQ {m:ℕ} (hm:ar m=true)
   (tbT tbB tbL tbR:bW) (ac:ℕ)
   (hT:cJ tbT) (hB:cJ tbB) :
   bE (bI m) tbT tbB tbL tbR ac=bE m tbT tbB tbR tbL ac:=by
 have hgv:=gv m;have hs00le:=bi m 0 0;have hs01le:=bi m 0 1;have hs02le:=bi m 0 2;have hs10le:=bi m 1 0;have hs20le:=bi m 2 0
 have gU:ao m 1 2+ao m 0 0=ao m 1 0+ao m 0 2∧ao m 2 2+ao m 0 0=ao m 2 0+ao m 0 2:=by
   unfold ar at hm;simp only [Bool.and_eq_true,Nat.beq_eq,aF] at hm;exact ⟨hm.1.1.1.2,hm.1.2⟩
 have hs00':ao (bI m) 0 0=ao m 0 2:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 have hs01':ao (bI m) 0 1=ao m 0 1:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),Nat.reduceSub];omega
 have hs02':ao (bI m) 0 2=ao m 0 0:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),Nat.reduceSub];omega
 have hs10':ao (bI m) 1 0=ao m 1 2:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 have hs20':ao (bI m) 2 0=ao m 2 2:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 unfold bE bk;dsimp only;simp only [hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 2 2 (by omega) (by omega),hgv 2 3 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),hgv 3 2 (by omega) (by omega),hgv 3 3 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub,hs00',hs01',hs02',hs10',hs20'];simp only [List.map_flatMap,List.map_map,cy,Function.comp_def];rw [dC];refine congrArg List.sum (List.map_congr_left fun x1 _=>?_);refine congrArg List.sum (List.map_congr_left fun x2 _=>?_);rw [dC];refine congrArg List.sum (List.map_congr_left fun x3 _=>?_);refine congrArg List.sum (List.map_congr_left fun x4 _=>?_);rw [iA x2.1 x1.1,iA x4.1 x3.1]
 congr 1
 apply gC _ _ tbT tbB tbL tbR ac hT hB
 . exact ⟨co _ _ _ _,co _ _ _ _⟩
 . exact ⟨co _ _ _ _,co _ _ _ _⟩
 . exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
 . simp only [aF,bm];omega
 . simp only [aF,bm];omega
 . simp only [aF,bm];omega
lemma dI (b:Bool) (f:Bool × ℕ × ℕ->ℤ) :
   ((if b then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map
     fun x=>f (x.1,x.2.2,x.2.1)).sum=((if b then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map f).sum:=by
 cases b <;> (simp;try ring)
lemma fW (m:ℕ) (tbT tbB tbL tbR:bW) (ac:ℕ) :
   bE (bB m) tbT tbB tbL tbR ac=bE m tbL tbR tbT tbB ac:=by
 have hgv:=gw m
 have hs00':ao (bB m) 0 0=ao m 0 0:=by
   unfold ao;simp only [aF,Nat.zero_add,hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega)];omega
 have hs01':ao (bB m) 0 1=ao m 1 0:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega)];omega
 have hs02':ao (bB m) 0 2=ao m 2 0:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega)];omega
 have hs10':ao (bB m) 1 0=ao m 0 1:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega)];omega
 have hs20':ao (bB m) 2 0=ao m 0 2:=by
   unfold ao;simp only [aF,Nat.zero_add,Nat.reduceAdd,hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega)];omega
 have mc:∀ a b c:ℕ,(Nat.beq a 1&&Nat.beq b 0&&Nat.beq c 0)=(Nat.beq a 1&&Nat.beq c 0&&Nat.beq b 0):=fun a b c=>by
   cases Nat.beq a 1 <;> cases Nat.beq b 0 <;> cases Nat.beq c 0 <;> rfl
 unfold bE bk;dsimp only;simp only [hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 2 2 (by omega) (by omega),hgv 2 3 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),hgv 3 2 (by omega) (by omega),hgv 3 3 (by omega) (by omega),hs00',hs01',hs02',hs10',hs20'];simp only [mc,List.map_flatMap,List.map_map,cy,Function.comp_def];rw [← dI];refine congrArg List.sum (List.map_congr_left fun x1 _=>?_);rw [dC];rw [← dI];refine congrArg List.sum (List.map_congr_left fun x2 _=>?_);rw [← dI];refine congrArg List.sum (List.map_congr_left fun x3 _=>?_);rw [← dI];refine congrArg List.sum (List.map_congr_left fun x4 _=>?_);dsimp only;rw [jH x1.1 x2.1 x3.1 x4.1]
 congr 1
 exact gD _ _ tbT tbB tbL tbR ac
   ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
def eY (x:ℕ) (xs:List ℕ) (rec:List ℕ->List ℕ):List ℕ->List ℕ
 | []=>x :: xs
 | y :: ys=>if Nat.ble x y then x :: rec (y :: ys) else y :: eY x xs rec ys
def gf:List ℕ->List ℕ->List ℕ
 | [],ys=>ys
 | x :: xs,ys=>eY x xs (gf xs) ys
lemma hV:∀ (xs ys:List ℕ),(gf xs ys).Perm (xs ++ ys)
 | [],ys=>by simp [gf]
 | x :: xs,ys=>by
   have hgo:∀ zs,(eY x xs (gf xs) zs).Perm (x :: (xs ++ zs)):=by
     intro zs;induction zs with
     | nil=>simp [eY]
     | cons y ys ih=>
       unfold eY;split_ifs
       . exact (hV xs (y :: ys)).cons x
       . exact (ih.cons y).trans ((List.Perm.swap x y (xs ++ ys)).trans (List.perm_middle.symm.cons x))
   simpa [gf] using hgo ys
def fA:List (List ℕ)->List (List ℕ)
 | a :: b :: rest=>gf a b :: fA rest
 | xss=>xss
lemma gy:∀ (xss:List (List ℕ)),(fA xss).flatten.Perm xss.flatten
 | []=>List.Perm.refl _
 | [_]=>List.Perm.refl _
 | a :: b :: rest=>by
   simp only [fA,List.flatten_cons];rw [← List.append_assoc];exact (hV a b).append (gy rest)
def iB:ℕ->List (List ℕ)->List ℕ
 | 0,xss=>xss.flatten
 | k+1,xss=>match xss with
   | []=>[]
   | [xs]=>xs
   | _=>iB k (fA xss)
lemma hM:∀ (k:ℕ) (xss:List (List ℕ)),(iB k xss).Perm xss.flatten
 | 0,_=>List.Perm.refl _
 | _+1,[]=>List.Perm.refl _
 | _+1,[_]=>by simp [iB]
 | k+1,a :: b :: rest=>(hM k (fA (a :: b :: rest))).trans (gy (a :: b :: rest))
def mf (xs:List ℕ):List ℕ:=iB 12 (xs.map fun x=>[x])
lemma ld (xs:List ℕ):(mf xs).Perm xs:=by
 have h:=hM 12 (xs.map fun x=>[x])
 have hf:∀ l:List ℕ,(l.map fun x=>[x]).flatten=l:=fun l=>by
   induction l with | nil=>rfl | cons _ _ ih=>simp [ih]
 rwa [hf xs] at h
lemma g6 (L:List ℕ) (R:List (ℕ × ℕ)) (canon:ℕ->ℕ) (F:ℕ->ℤ)
   (nF:∀ m∈L,F m=F (canon m))
   (od:mf (L.map canon)=R.flatMap fun p=>List.replicate p.2 p.1) :
   (L.map F).sum=(R.map fun p=>(p.2:ℤ)*F p.1).sum:=by
 have h1:(L.map F).sum=((L.map canon).map F).sum:=by
   rw [List.map_map];exact congrArg List.sum (List.map_congr_left nF)
 have pl:(L.map canon).Perm (R.flatMap fun p=>List.replicate p.2 p.1):=by
   rw [← od];exact (ld (L.map canon)).symm
 have h2:((L.map canon).map F).sum=((R.flatMap fun p=>List.replicate p.2 p.1).map F).sum:=(pl.map F).sum_eq
 have h3:∀ S:List (ℕ × ℕ),((S.flatMap fun p=>List.replicate p.2 p.1).map F).sum=(S.map fun p=>(p.2:ℤ)*F p.1).sum:=fun S=>by
   induction S with
   | nil=>simp
   | cons p rest ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,ih]
 rw [h1,h2,h3]
def iD (a b:ℕ):ℕ:=if Nat.ble a b then a else b
def ks (m:ℕ):ℕ:=
 let m1:=bI m
 let m2:=bB m
 let m3:=bI m2
 let m4:=bB m1
 let m5:=bB m3
 let m6:=bI m4
 let m7:=bI m5
 iD (iD (iD m m1) (iD m2 m3)) (iD (iD m4 m5) (iD m6 m7))
lemma cn:aV.all ar=true:=by
 decide +kernel
lemma eo {m:ℕ} (hm:ar m=true) :
   ar (bI m)=true:=by
 have hg:=gv m
 have fe:∀ i< 3,∀ j< 3,ao (bI m) i j=ao m i (2-j):=fun i hi j hj=>by
   unfold ao;simp only [aF];rw [hg i j (by omega) (by omega),hg i (j+1) (by omega) (by omega),hg (i+1) j (by omega) (by omega),hg (i+1) (j+1) (by omega) (by omega)];rw [show 3-(j+1)=2-j by omega,show 3-j=(2-j)+1 by omega];omega
 have hle:=bi m 0 2;unfold ar at hm ⊢;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,aF] at hm ⊢;rw [hg 0 0 (by omega) (by omega),hg 0 1 (by omega) (by omega),hg 0 2 (by omega) (by omega),hg 0 3 (by omega) (by omega),hg 1 0 (by omega) (by omega),hg 1 3 (by omega) (by omega),hg 2 0 (by omega) (by omega),hg 2 3 (by omega) (by omega),hg 3 0 (by omega) (by omega),hg 3 1 (by omega) (by omega),hg 3 2 (by omega) (by omega),hg 3 3 (by omega) (by omega),fe 0 (by omega) 0 (by omega),fe 0 (by omega) 1 (by omega),fe 0 (by omega) 2 (by omega),fe 1 (by omega) 0 (by omega),fe 1 (by omega) 1 (by omega),fe 1 (by omega) 2 (by omega),fe 2 (by omega) 0 (by omega),fe 2 (by omega) 1 (by omega),fe 2 (by omega) 2 (by omega)];simp only [Nat.sub_zero,Nat.reduceSub];rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,_⟩;exact ⟨⟨⟨⟨⟨⟨⟨⟨h2,h1⟩,h4⟩,h3⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
lemma cH {m:ℕ} (hm:ar m=true) :
   ar (bB m)=true:=by
 have hg:=gw m
 have fe:∀ i< 3,∀ j< 3,ao (bB m) i j=ao m j i:=fun i hi j hj=>by
   unfold ao;simp only [aF];rw [hg i j (by omega) (by omega),hg i (j+1) (by omega) (by omega),hg (i+1) j (by omega) (by omega),hg (i+1) (j+1) (by omega) (by omega)];omega
 unfold ar at hm ⊢;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,aF] at hm ⊢;rw [hg 0 0 (by omega) (by omega),hg 0 1 (by omega) (by omega),hg 0 2 (by omega) (by omega),hg 0 3 (by omega) (by omega),hg 1 0 (by omega) (by omega),hg 1 3 (by omega) (by omega),hg 2 0 (by omega) (by omega),hg 2 3 (by omega) (by omega),hg 3 0 (by omega) (by omega),hg 3 1 (by omega) (by omega),hg 3 2 (by omega) (by omega),hg 3 3 (by omega) (by omega),fe 0 (by omega) 0 (by omega),fe 0 (by omega) 1 (by omega),fe 0 (by omega) 2 (by omega),fe 1 (by omega) 0 (by omega),fe 1 (by omega) 1 (by omega),fe 1 (by omega) 2 (by omega),fe 2 (by omega) 0 (by omega),fe 2 (by omega) 1 (by omega),fe 2 (by omega) 2 (by omega)];rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩;exact ⟨⟨⟨⟨⟨⟨⟨⟨h1.symm,h3.symm⟩,h2.symm⟩,h4.symm⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,h9⟩
lemma fd :
   aV.all (fun m=>ar (bB m))=true:=List.all_eq_true.mpr fun m hm=>cH (List.all_eq_true.mp cn m hm)
lemma fI :
   aV.all (fun m=>ar (bB (bI m)))=true:=List.all_eq_true.mpr fun m hm=>cH (eo (List.all_eq_true.mp cn m hm))
lemma fE :
   aV.all (fun m=>ar (bB (bI (bB m))))=true:=List.all_eq_true.mpr fun m hm=>cH (eo (cH (List.all_eq_true.mp cn m hm)))
lemma ic :
   mf (aV.map ks)=ee.flatMap (fun p=>List.replicate p.2 p.1):=by
 decide +kernel
def es (tbT tbB tbL tbR:bW) (ac:ℕ):ℤ:=(aV.map fun m=>bE m tbT tbB tbL tbR ac).sum
lemma gE (tp:bW) (ac:ℕ) (f5:cJ tp) :
   (c9.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bu c tp tp tp tp ac).sum=es tp tp tp tp ac:=by
 unfold c9 es;rw [List.map_flatMap,cy];have h1:(ee.map fun p=>((bk p.1 p.2).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bu c tp tp tp tp ac).sum).sum=(ee.map fun p=>(p.2:ℤ)*bE p.1 tp tp tp tp ac).sum:=congrArg List.sum (List.map_congr_left fun p _=>fS p.1 p.2 tp tp tp tp ac);rw [h1];symm;apply g6 aV ee ks
   (fun m=>bE m tp tp tp tp ac) _ ic
 intro m hm;have hv0:=List.all_eq_true.mp cn m hm;have hv2:=List.all_eq_true.mp fd m hm;have hv4:=List.all_eq_true.mp fI m hm;have hv5:=List.all_eq_true.mp fE m hm;have h1':bE (bI m) tp tp tp tp ac=bE m tp tp tp tp ac:=eQ hv0 tp tp tp tp ac f5 f5;have h2':bE (bB m) tp tp tp tp ac=bE m tp tp tp tp ac:=fW m tp tp tp tp ac
 have h3':bE (bI (bB m)) tp tp tp tp ac=bE m tp tp tp tp ac:=by
   rw [eQ hv2 tp tp tp tp ac f5 f5,h2']
 have h4':bE (bB (bI m)) tp tp tp tp ac=bE m tp tp tp tp ac:=by
   rw [fW,h1']
 have h5':bE (bB (bI (bB m))) tp tp tp tp ac=bE m tp tp tp tp ac:=by
   rw [fW,h3']
 have h6':bE (bI (bB (bI m))) tp tp tp tp ac=bE m tp tp tp tp ac:=by
   rw [eQ hv4 tp tp tp tp ac f5 f5,h4']
 have h7':bE (bI (bB (bI (bB m)))) tp tp tp tp ac=bE m tp tp tp tp ac:=by
   rw [eQ hv5 tp tp tp tp ac f5 f5,h5']
 have ly:∀ a b,bE m tp tp tp tp ac=bE a tp tp tp tp ac->bE m tp tp tp tp ac=bE b tp tp tp tp ac->bE m tp tp tp tp ac=bE (iD a b) tp tp tp tp ac:=by
   intro a b ha hb;unfold iD;split_ifs <;> assumption
 unfold ks;dsimp only;exact ly _ _ (ly _ _ (ly _ _ rfl h1'.symm) (ly _ _ h2'.symm h3'.symm))
   (ly _ _ (ly _ _ h4'.symm h5'.symm) (ly _ _ h6'.symm h7'.symm))
lemma dx (tp:bW) (ac:ℕ) (hcE:ac≤ 3)
   (hNz:br tp) (f5:cJ tp) :
   ci c9 tp tp tp tp ac=es tp tp tp tp ac:=by
 rw [jv c9 tp tp tp tp ac hcE hNz hNz hNz hNz,gE tp ac f5]
lemma cp (n:ℕ):n< n+2:=Nat.lt_succ_of_lt (Nat.lt_succ_self n)
lemma bY (n:ℕ):1< n+2:=Nat.succ_lt_succ (Nat.zero_lt_succ n)
lemma aG (n:ℕ):2< n+3:=Nat.succ_lt_succ (bY n)
lemma cb (n:ℕ):3< n+4:=Nat.succ_lt_succ (aG n)
lemma cg (n:ℕ):4< n+5:=Nat.succ_lt_succ (cb n)
lemma bS (n:ℕ):n+2< n+4:=Nat.lt_succ_of_lt (Nat.lt_succ_self (n+2))
lemma aX (n:ℕ):n+1< n+4:=Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (n+1)))
lemma jG {α:Type} {P:α->Prop} (a:cu α)
   (h:P a.x0∧P a.x1∧P a.x2∧P a.x3∧P a.x4∧P a.x5∧P a.x6∧P a.x7∧P a.x8∧P a.x9∧P a.x10∧P a.x11∧P a.x12∧P a.x13∧P a.x14∧P a.x15∧P a.x16∧P a.x17∧P a.x18∧P a.x19∧P a.x20)
   (x y:ℕ):P (a.getA x y):=by
 unfold cu.getA;rcases x with _ | _ | _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | _ | _ | y <;> tauto
lemma iz {α:Type} {P:α->Prop} (a:gX α)
   (h:P a.x0∧P a.x1∧P a.x2∧P a.x3∧P a.x4∧P a.x5∧P a.x6) (i:ℕ) :
   P (a.get i):=by
 unfold gX.get;rcases i with _ | _ | _ | _ | _ | _ | i <;> tauto
lemma g7 (a0 a1 a2:lc bd) (x y:ℕ) :
   ((cq a0 a1 a2).getA x y).NzValid:=by
 unfold cq;split_ifs
 . rw [ia];exact bz.nzValid_zero
 . extract_lets
   apply jG (P:=bz.NzValid);refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   all_goals exact bz.nzValid_mkMat3 _ _ _ _ _ _ _ _ _
lemma cP (fn:ℕ->ℕ->gX (lc bd)) :
   br (bZ fn):=by
 intro i j a0 a1;unfold bZ
 extract_lets row
 refine iz (P:=fun (r:gX (cu bz))=>((r.get j).getA a0 a1).NzValid) _ ?_ i;refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 all_goals
   dsimp only [row];refine iz (P:=fun (c:cu bz)=>(c.getA a0 a1).NzValid) _ ?_ j;refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   all_goals exact g7 _ _ _ _ _
def kr {α:Type} (a:lc α) (i:Fin 3):α:=match i.val with | 0=>a.x0 | 1=>a.x1 | _=>a.x2
lemma ib (fn:ℕ->ℕ->gX (lc bd)) (cA c6:Fin 7) :
   ((bZ fn).get cA.val).get c6.val=cq ((fn cA.val 0).get c6.val) ((fn cA.val 1).get c6.val) ((fn cA.val 2).get c6.val):=by
 fin_cases cA <;> fin_cases c6 <;> rfl
lemma ff (fn:ℕ->ℕ->gX (lc bd))
   (F:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (hfn:∀ cA c6 cc cY,kr ((fn cA.val cc.val).get c6.val) cY=ap (F cA c6 cc cY))
   (hb:∀ cA c6 cc cY a0 a1 ec,a0+a1+ec≤ 5->F cA c6 cc cY a0 a1 ec< B1)
   (cA c6:Fin 7) (cc cY:Fin 3) {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 5) (hec:ec≤ 3) :
   (((((bZ fn).get cA.val).get c6.val).getA a0 a1).getM cc cY).getC ec=F cA c6 cc cY a0 a1 ec:=by
 rw [ib]
 set r0:=(fn cA.val 0).get c6.val
 set r1:=(fn cA.val 1).get c6.val
 set r2:=(fn cA.val 2).get c6.val
 have hv:∀ i j:Fin 3,(match i.val,j.val with
     | 0,0=>r0.x0 | 0,1=>r0.x1 | 0,2=>r0.x2
     | 1,0=>r1.x0 | 1,1=>r1.x1 | 1,2=>r1.x2
     | 2,0=>r2.x0 | 2,1=>r2.x1 | _,_=>r2.x2)=ap (F cA c6 i j):=by
   intro i j;have h:=hfn cA c6 i j;unfold kr at h
   fin_cases i <;> fin_cases j <;> exact h
 exact (jm r0.x0 r0.x1 r0.x2 r1.x0 r1.x1 r1.x2 r2.x0 r2.x1 r2.x2
   (F cA c6) hv (hb cA c6) ha hec cc cY).1
lemma fj (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c6:Fin 7) (cY:Fin 3) :
   kr ((cT (bL f)).get c6.val) cY=ap (dr f c6 cY):=ig f c6 cY
def ax (aa:List aD) (cA c6:Fin 7) (cc cY:Fin 3) (a0 a1 ec:ℕ):ℕ:=∑ s:Fin (aa.length+2)->Bool × Bool × Bool,if af cA c6 cc cY aa s=true∧am s=a0∧ak s=a1∧aj aa s=ec
   then au aa s else 0
lemma bO (cA c6:Fin 7) (cc cY:Fin 3)
   (aa:List aD) (a0 a1 ec:ℕ) :
   dr (ds aa (dj cA cc)) c6 cY a0 a1 ec=ax aa cA c6 cc cY a0 a1 ec:=d8 cA c6 cc cY aa a0 a1 ec
lemma iJ (b0 b1 b2 n0 n1 n2:Bool)
   (h0:b0=b1->n0=false)
   (h1:n1=true->b0=false∧b1=true∧b2=false)
   (h2:n2=true->b1=false∧b2=true) :
   ∃ si:Fin 17,bC si=(b0,b1,b2,n0,n1,n2):=by
 revert b0 b1 b2 n0 n1 n2 h0 h1 h2;decide
lemma fc (i:Fin 3):(aH i).2=true->(aH i).1=true:=by
 revert i;decide
def aJ (md:aD) (b1 b2 prevB2 nextB2:Bool):Prop:=match md with
 | .plain=>b2=true->b1=true∨prevB2=true∨nextB2=true
 | .intReq=>b2=true
 | .int2zReq | .intOpt=>True
 | .intZero=>b2=false
 | .twoRow=>prevB2=false∧b2=false
 | .twoRowHit=>prevB2=false∧b2=false∧b1=false
def fs (cA c6:Fin 7) (cc cY:Fin 3) (aa:List aD)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Prop:=
 let (pL0,pL1,reqL0,reqL1):=bT cA
 let (pR0,pR1,reqR0,reqR1):=bT c6
 let (cL,reqCL):=aH cc
 let (cR,reqCR):=aH cY
 (s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.2=cR∧(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(reqR0=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).1=pR0)∧(reqR1=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=pR1)∧(reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true)∧(reqCR=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=true∨(s ⟨aa.length,cp _⟩).2.2=true)∧(∀ j:Fin (aa.length+2),
   let fH:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let k3:=if h:j.val+1=aa.length+2 then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fH∨(s j).1=k3)∧(∀ j:Fin (aa.length+2),(s j).2.1=true->
   let fG:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let k4:=if h:j.val+1=aa.length+2 then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fG=true∨k4=true∨(s j).2.2=true)∧(∀ k:Fin aa.length,aJ (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
     (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2)
lemma ef (p0 p1 fH b0:Bool) :
   (!(!(p0==p1||p0==fH))||(b0==p0))=true↔(p0=p1∨p0=fH∨p0=b0):=by
 revert p0 p1 fH b0;decide
lemma iL (p0 p1 fH r0:Bool) :
   (!(!(p0==p1||p0==fH))||(p0==r0))=true↔(p0=p1∨p0=fH∨p0=r0):=by
 revert p0 p1 fH r0;decide
lemma iM (p0 p1 p2 fG r1:Bool) :
   (!(p1&&!p0&&!fG&&!p2)||(p1==r1))=true↔(p1=true->p0=true∨fG=true∨r1=true∨p2=true):=by
 revert p0 p1 p2 fG r1;decide
lemma eg (p0 p1 p2 fG b1:Bool) :
   (!(p1&&!p0&&!fG&&!p2)||(b1==p1))=true↔(p1=true->p0=true∨fG=true∨b1=true∨p2=true):=by
 revert p0 p1 p2 fG b1;decide
lemma fz (p1 p2 prev2 b2:Bool) :
   (!(p2&&!p1&&!prev2)||b2)=true↔(p2=true->p1=true∨prev2=true∨b2=true):=by
 revert p1 p2 prev2 b2;decide
lemma fT (reqCL p1 b2:Bool) :
   (!(reqCL&&!p1)||b2)=true↔(reqCL=true->p1=true∨b2=true):=by
 revert reqCL p1 b2;decide
lemma jt (reqCR cR b1 p2:Bool) (h:reqCR=true->cR=true) :
   (!reqCR||(cR&&(b1||p2)))=true↔(reqCR=true->b1=true∨p2=true):=by
 revert reqCR cR b1 p2 h;decide
lemma iN (req b p:Bool) :
   (!req||(b==p))=true↔(req=true->b=p):=by
 revert req b p;decide
lemma eJ (cA:Fin 7) (cc:Fin 3) (aa:List aD)
   (s:Fin (aa.length+1)->Bool × Bool × Bool) :
   ∀ k (hk:k≤ aa.length) (si:Fin 17),aI cA cc aa s k hk=some si ↔
       let (pL0,pL1,reqL0,reqL1):=bT cA
       let (cL,reqCL):=aH cc
       let (sb0,sb1,sb2,sn0,sn1,sn2):=bC si
       let f7:=if _:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
       let fX:=if _:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
       sb0=(s ⟨k,by omega⟩).1∧sb1=(s ⟨k,by omega⟩).2.1∧sb2=(s ⟨k,by omega⟩).2.2∧sn0=!(sb0==sb1||sb0==f7)∧sn1=(sb1&&!sb0&&!fX&&!sb2)∧sn2=(if hk0:k=0 then reqCL&&!sb1
              else if aa.get ⟨k-1,by omega⟩=.plain then sb2&&!sb1&&!(s ⟨k-1,by omega⟩).2.2
              else false)∧(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(∀ j (hj:j< k),
         let fH:=if _:j=0 then pL0 else (s ⟨j-1,by omega⟩).1
         let fG:=if _:j=0 then pL1 else (s ⟨j-1,by omega⟩).2.1
         ((s ⟨j,by omega⟩).1=(s ⟨j,by omega⟩).2.1∨(s ⟨j,by omega⟩).1=fH∨(s ⟨j,by omega⟩).1=(s ⟨j+1,by omega⟩).1)∧((s ⟨j,by omega⟩).2.1=true->(s ⟨j,by omega⟩).1=true∨fG=true∨(s ⟨j+1,by omega⟩).2.1=true∨(s ⟨j,by omega⟩).2.2=true)∧(if hj0:j=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
          else aa.get ⟨j-1,by omega⟩=.plain->(s ⟨j,by omega⟩).2.2=true->(s ⟨j,by omega⟩).2.1=true∨(s ⟨j-1,by omega⟩).2.2=true∨(s ⟨j+1,by omega⟩).2.2=true))∧(∀ j (hj:j< k),match aa.get ⟨j,by omega⟩ with
         | .plain | .int2zReq | .intOpt=>True
         | .intReq=>(s ⟨j+1,by omega⟩).2.2=true
         | .intZero=>(s ⟨j+1,by omega⟩).2.2=false
         | .twoRow=>(s ⟨j,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.2=false
         | .twoRowHit=>(s ⟨j,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.1=false)
 | 0,_,si=>by
     unfold aI;rw [dg];unfold kw;simp only [Bool.and_eq_true,beq_iff_eq,iN,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,and_true,↓reduceDIte];rcases hst:bC si with ⟨sb0,sb1,sb2,sn0,sn1,sn2⟩;rcases hbr:bT cA with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hcr:aH cc with ⟨cL,reqCL⟩;dsimp only;constructor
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
     unfold aI;rw [Option.bind_eq_some_iff];have ih:=eJ cA cc aa s k (by omega)
     simp_rw [ih,dh]
     rcases hbr:bT cA with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hcr:aH cc with ⟨cL,reqCL⟩;rcases hdi:bC di with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,Nat.add_sub_cancel];have ko:∀ (hc0:(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL),
         let o8:=if hk0:k=0 then reqCL&&!(s ⟨k,by omega⟩).2.1
           else if aa.get ⟨k-1,by omega⟩=.plain then
             (s ⟨k,by omega⟩).2.2&&!(s ⟨k,by omega⟩).2.1&&!(s ⟨k-1,by omega⟩).2.2
           else false
         (o8=true->(s ⟨k,by omega⟩).2.1=false∧(s ⟨k,by omega⟩).2.2=true)∧((!o8||(s ⟨k+1,by omega⟩).2.2)=true↔if hk0:k=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
           else aa.get ⟨k-1,by omega⟩=.plain->(s ⟨k,by omega⟩).2.2=true->(s ⟨k,by omega⟩).2.1=true∨(s ⟨k-1,by omega⟩).2.2=true∨(s ⟨k+1,by omega⟩).2.2=true):=by
       intro hc0;dsimp only
       by_cases hk0:k=0
       . subst hk0
         simp only [↓reduceDIte];refine ⟨fun h=>?_,fT reqCL _ _⟩;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;have hc:=fc cc (by rw [hcr];exact h.1);rw [hcr] at hc;dsimp only at hc;exact ⟨h.2,hc0.trans hc⟩
       . simp only [hk0,↓reduceDIte]
         by_cases hpl:aa.get ⟨k-1,by omega⟩=.plain
         . simp only [hpl,↓reduceIte,forall_const]
           refine ⟨fun h=>?_,fz _ _ _ _⟩;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.2,h.1.1⟩
         . simp only [hpl,↓reduceIte,IsEmpty.forall_iff,iff_true]
           refine ⟨(fun h=>by cases h),?_⟩;rfl
     constructor
     . rintro ⟨si,⟨⟨hp0,hp1,hp2,hn0,hn1,hn2,hc0,hL0,hL1,hprev,hmdprev⟩,jV,hedge⟩⟩
       have gT:db0=(s ⟨k+1,by omega⟩).1:=by
         have:=congrArg Prod.fst jV;exact this.symm
       have fO:db1=(s ⟨k+1,by omega⟩).2.1:=by
         have:=congrArg (fun p=>p.2.1) jV;exact this.symm
       have eI:db2=(s ⟨k+1,by omega⟩).2.2:=by
         have:=congrArg (fun p=>p.2.2) jV;exact this.symm
       unfold d9 at hedge;rw [hdi] at hedge;rcases hsi:bC si with ⟨p0,p1,p2,n0,n1,n2⟩;rw [hsi] at hp0 hp1 hp2 hn0 hn1 hn2 hedge;dsimp only at hp0 hp1 hp2 hn0 hn1 hn2 hedge;have jn:=ko hc0;have dA:=jn.2;have fF :
           dn0=!(db0==db1||db0==(s ⟨k,by omega⟩).1)∧dn1=(db1&&!db0&&!(s ⟨k,by omega⟩).2.1&&!db2)∧dn2=(if aa.get ⟨k,hk⟩=.plain then db2&&!db1&&!(s ⟨k,by omega⟩).2.2 else false)∧((s ⟨k,by omega⟩).1=(s ⟨k,by omega⟩).2.1∨(s ⟨k,by omega⟩).1=(if h:k=0 then pL0 else (s ⟨k-1,by omega⟩).1)∨(s ⟨k,by omega⟩).1=(s ⟨k+1,by omega⟩).1)∧((s ⟨k,by omega⟩).2.1=true->(s ⟨k,by omega⟩).1=true∨(if h:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1)=true∨(s ⟨k+1,by omega⟩).2.1=true∨(s ⟨k,by omega⟩).2.2=true)∧(if hk0:k=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
            else aa.get ⟨k-1,by omega⟩=.plain->(s ⟨k,by omega⟩).2.2=true->(s ⟨k,by omega⟩).2.1=true∨(s ⟨k-1,by omega⟩).2.2=true∨(s ⟨k+1,by omega⟩).2.2=true)∧(match aa.get ⟨k,hk⟩ with
            | .plain | .int2zReq | .intOpt=>True
            | .intReq=>(s ⟨k+1,by omega⟩).2.2=true
            | .intZero=>(s ⟨k+1,by omega⟩).2.2=false
            | .twoRow=>(s ⟨k,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.2=false
            | .twoRowHit=>(s ⟨k,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.1=false):=by
         cases hmd:aa.get ⟨k,hk⟩ <;> rw [hmd] at hedge <;>
           simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hedge
         ·
           obtain ⟨⟨⟨⟨⟨ez,eA⟩,cW⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gT,ef] at ez;rw [hn1,hp0,hp1,hp2,fO,eg] at eA;rw [hn2,hp1,hp2,eI,dA] at cW;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2,hp2],ez,eA,cW,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨ez,eA⟩,cW⟩,hdb2⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gT,ef] at ez;rw [hn1,hp0,hp1,hp2,fO,eg] at eA;rw [hn2,hp1,hp2,eI,dA] at cW;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],ez,eA,cW,eI.symm.trans hdb2⟩
         ·
           obtain ⟨⟨⟨⟨⟨ez,eA⟩,cW⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gT,ef] at ez;rw [hn1,hp0,hp1,hp2,fO,eg] at eA;rw [hn2,hp1,hp2,eI,dA] at cW;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],ez,eA,cW,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨hp2f,lu⟩,hdb2f⟩,⟨ez,eA⟩⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gT,ef] at ez;rw [hn1,hp0,hp1,hp2,fO,eg] at eA;have cW:(!n2||(s ⟨k+1,by omega⟩).2.2)=true:=by simp [lu]
           rw [hn2,hp1,hp2,dA] at cW;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1,hdb2f];simp,by simp [hdn2],ez,eA,cW,⟨hp2.symm.trans hp2f,eI.symm.trans hdb2f⟩⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨⟨hp2f,lu⟩,hdb2f⟩,hdb1f⟩,⟨ez,eA⟩⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gT,ef] at ez;rw [hn1,hp0,hp1,hp2,fO,eg] at eA;have cW:(!n2||(s ⟨k+1,by omega⟩).2.2)=true:=by simp [lu]
           rw [hn2,hp1,hp2,dA] at cW;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hdb1f];simp,by simp [hdn2],ez,eA,cW,⟨hp2.symm.trans hp2f,eI.symm.trans hdb2f,fO.symm.trans hdb1f⟩⟩
         ·
           obtain ⟨⟨⟨⟨⟨ez,eA⟩,cW⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gT,ef] at ez;rw [hn1,hp0,hp1,hp2,fO,eg] at eA;rw [hn2,hp1,hp2,eI,dA] at cW;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],ez,eA,cW,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨ez,eA⟩,cW⟩,hdb2f⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gT,ef] at ez;rw [hn1,hp0,hp1,hp2,fO,eg] at eA;rw [hn2,hp1,hp2,eI,dA] at cW;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],ez,eA,cW,eI.symm.trans hdb2f⟩
       obtain ⟨hdn0,hdn1,hdn2,ez,eA,cW,iY⟩:=fF;refine ⟨gT,fO,eI,hdn0,hdn1,hdn2,hc0,hL0,hL1,?_,?_⟩
       . intro j hj
         by_cases hjk:j< k
         . exact hprev j hjk
         . have ix:j=k:=by omega
           subst ix;exact ⟨ez,eA,cW⟩
       . intro j hj
         by_cases hjk:j< k
         . exact hmdprev j hjk
         . have ix:j=k:=by omega
           subst ix;exact iY
     . rintro ⟨gT,fO,eI,hdn0,hdn1,hdn2,hc0,hL0,hL1,hall,hmdall⟩
       set p0:=(s ⟨k,by omega⟩).1
       set p1:=(s ⟨k,by omega⟩).2.1
       set p2:=(s ⟨k,by omega⟩).2.2
       set f7:=if h:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
       set fX:=if h:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
       set n0:=!(p0==p1||p0==f7)
       set n1:=p1&&!p0&&!fX&&!p2
       set n2:=if hk0:k=0 then reqCL&&!p1
                 else if aa.get ⟨k-1,by omega⟩=.plain then p2&&!p1&&!(s ⟨k-1,by omega⟩).2.2
                 else false
       have jn:=ko hc0;obtain ⟨si,hsi⟩:=iJ p0 p1 p2 n0 n1 n2
         (fun h=>by simp [n0,h])
         (fun h=>by simp only [n1,Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.1.2,h.1.1.1,h.2⟩)
         (fun h=>jn.1 h)
       refine ⟨si,?_,?_,?_⟩
       . rw [hsi];dsimp only
         exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc0,hL0,hL1,fun j hj=>hall j (by omega),fun j hj=>hmdall j (by omega)⟩
       . ext <;> [exact gT.symm;exact fO.symm;exact eI.symm]
       . unfold d9;rw [hsi,hdi];dsimp only
         obtain ⟨ez,eA,cW⟩:=hall k (by omega);have iY:=hmdall k (by omega)
         have hok0':(!n0||(db0==p0))=true:=by
           rw [gT];exact (ef p0 p1 f7 _).mpr ez
         have hok1':(!n1||(db1==p1))=true:=by
           rw [fO];exact (eg p0 p1 p2 fX _).mpr eA
         have hok2':(!n2||db2)=true:=by
           rw [eI];exact jn.2.mpr cW
         cases hmd:aa.get ⟨k,hk⟩ <;> rw [hmd] at hdn2 iY <;>
           simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,eI.trans iY⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . have lu:n2=false:=by
             by_contra hn2t;push Not at hn2t
             have ht:=jn.1 (by cases hn:n2 <;> simp_all)
             exact Bool.noConfusion (iY.1.symm.trans ht.2)
           exact ⟨⟨⟨⟨⟨⟨iY.1,lu⟩,eI.trans iY.2⟩,⟨hok0',hok1'⟩⟩,hdn0⟩,by rw [hdn1,eI.trans iY.2];simp⟩,by simpa using hdn2⟩
         . have lu:n2=false:=by
             by_contra hn2t;push Not at hn2t
             have ht:=jn.1 (by cases hn:n2 <;> simp_all)
             exact Bool.noConfusion (iY.1.symm.trans ht.2)
           exact ⟨⟨⟨⟨⟨⟨⟨iY.1,lu⟩,eI.trans iY.2.1⟩,fO.trans iY.2.2⟩,⟨hok0',hok1'⟩⟩,hdn0⟩,by rw [hdn1,fO.trans iY.2.2];simp⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,eI.trans iY⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
lemma fr (cA c6:Fin 7) (cc cY:Fin 3) (aa:List aD)
   (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   af cA c6 cc cY aa s=true↔fs cA c6 cc cY aa s:=by
 unfold af fs
 set sp:Fin (aa.length+1)->Bool × Bool × Bool:=fun i=>s ⟨i.val,by omega⟩
 set last:=s ⟨aa.length+1,Nat.lt_succ_self _⟩
 rcases hbrL:bT cA with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hbrR:bT c6 with ⟨pR0,pR1,reqR0,reqR1⟩;rcases hcrL:aH cc with ⟨cL,reqCL⟩;rcases hcrR:aH cY with ⟨cR,reqCR⟩
 have k7:reqCR=true->cR=true:=by
   intro h;have:=fc cY (by rw [hcrR];exact h);rw [hcrR] at this;exact this
 have mV:reqCL=true->cL=true:=by
   intro h;have:=fc cc (by rw [hcrL];exact h);rw [hcrL] at this;exact this
 dsimp only;constructor
 . intro h
   simp only [Bool.and_eq_true,beq_iff_eq] at h;obtain ⟨hlast2,hmatch⟩:=h
   cases kd:aI cA cc aa sp aa.length le_rfl with
   | none=>rw [kd] at hmatch;cases hmatch
   | some si=>
     rw [kd] at hmatch;dsimp only at hmatch;rw [eJ,hbrL,hcrL] at kd;rcases hsi:bC si with ⟨p0,p1,p2,n0,n1,n2⟩;rw [hsi] at kd;dsimp only at kd;obtain ⟨hp0,hp1,hp2,hn0,hn1,hn2,hc0,hL0,hL1,hprev,hmdprev⟩:=kd;unfold eX at hmatch;rw [hsi,hbrR,hcrR] at hmatch;dsimp only at hmatch;simp only [Bool.and_eq_true] at hmatch;obtain ⟨⟨⟨⟨⟨⟨⟨ez,eA⟩,cW⟩,jY⟩,jo⟩,hR0⟩,hR1⟩,hreqCR⟩:=hmatch;rw [hn0,hp0,hp1,ef] at ez;rw [hn1,hp0,hp1,hp2,eg] at eA;rw [iL] at jY;rw [iM] at jo;rw [iN] at hR0 hR1;rw [jt _ _ _ _ k7] at hreqCR;rw [hp0] at jY;rw [hp1] at jo;rw [hp2] at hreqCR;rw [← hlast2] at jo cW;refine ⟨hc0,hlast2,hL0,hL1,hR0,hR1,?_,hreqCR,?_,?_,?_⟩
     ·
       by_cases hm0:aa.length=0
       . rw [hn2,hp1] at cW;simp only [hm0,↓reduceDIte] at cW
         rw [fT] at cW;have h1:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨1,by omega⟩:=Fin.ext (by simp [hm0]);have h0:(⟨aa.length,cp _⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext (by simp [hm0]);simpa [sp,last,h0,h1] using cW
       . exact (hprev 0 (by omega)).2.2
     ·
       intro j;have mz:=j.isLt
       by_cases hj:j.val< aa.length
       . have:=(hprev j.val hj).1
         simp only [sp] at this;have hne:j.val+1≠aa.length+2:=by omega
         have hne':j.val≠aa.length+1:=by omega
         have ix:(⟨j.val,by omega⟩:Fin (aa.length+2))=j:=Fin.ext rfl;simpa [hne,hne',ix] using this
       . by_cases hjm:j.val=aa.length
         . have ix:j=⟨aa.length,cp _⟩:=Fin.ext hjm
           rw [ix];have hne:aa.length+1≠aa.length+2:=by omega
           have hne':aa.length≠aa.length+1:=by omega
           simpa [sp,last,hne,hne'] using ez
         . have ix:j=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega)
           rw [ix];have lD:aa.length+1≠0:=by omega
           simpa [sp,last,lD] using jY
     ·
       intro j;have mz:=j.isLt
       by_cases hj:j.val< aa.length
       . have:=(hprev j.val hj).2.1
         simp only [sp] at this;have hne:j.val+1≠aa.length+2:=by omega
         have hne':j.val≠aa.length+1:=by omega
         have ix:(⟨j.val,by omega⟩:Fin (aa.length+2))=j:=Fin.ext rfl;simpa [hne,hne',ix] using this
       . by_cases hjm:j.val=aa.length
         . have ix:j=⟨aa.length,cp _⟩:=Fin.ext hjm
           rw [ix];have hne:aa.length+1≠aa.length+2:=by omega
           have hne':aa.length≠aa.length+1:=by omega
           simpa [sp,last,hne,hne'] using eA
         . have ix:j=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega)
           rw [ix];have lD:aa.length+1≠0:=by omega
           simpa [sp,last,lD] using jo
     ·
       intro k;have qt:=k.isLt;unfold aJ;have hmk:=hmdprev k.val qt
       cases hmd:aa.get k <;> rw [hmd] at hmk
       ·
         by_cases hk1:k.val+1< aa.length
         . have h2:=(hprev (k.val+1) hk1).2.2
           simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,Nat.add_sub_cancel] at h2;exact h2 hmd
         . have nv:k.val+1=aa.length:=by omega
           have p7:aa.length≠0:=by omega
           rw [hn2,hp1,hp2] at cW;simp only [p7,↓reduceDIte] at cW;have kM:(⟨aa.length-1,by omega⟩:Fin aa.length)=k:=Fin.ext (by dsimp;omega);rw [kM,hmd,if_pos rfl,fz] at cW;have oB:(⟨aa.length,cp _⟩:Fin (aa.length+2))=⟨k.val+1,by omega⟩:=Fin.ext (by dsimp;omega);have om:(⟨aa.length-1,by omega⟩:Fin (aa.length+2))=⟨k.val,by omega⟩:=Fin.ext (by dsimp;omega);have ou:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨k.val+2,by omega⟩:=Fin.ext (by dsimp;omega);simpa [sp,last,oB,om,ou] using cW
       . exact hmk
       . trivial
       . exact hmk
       . exact hmk
       . trivial
       . exact hmk
 . rintro ⟨hc0,hlast2,hL0,hL1,hR0,hR1,hCL,hCR,hrow0,hrow1,hmodes⟩
   let k:=aa.length
   let p0:=(s ⟨k,by omega⟩).1
   let p1:=(s ⟨k,by omega⟩).2.1
   let p2:=(s ⟨k,by omega⟩).2.2
   let f7:=if _:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
   let fX:=if _:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
   let n0:=!(p0==p1||p0==f7)
   let n1:=p1&&!p0&&!fX&&!p2
   let n2:=if hk0:k=0 then reqCL&&!p1
             else if aa.get ⟨k-1,by omega⟩=.plain then p2&&!p1&&!(s ⟨k-1,by omega⟩).2.2
             else false
   have ns:n2=true->p1=false∧p2=true:=by
     dsimp only [n2];split_ifs with hk0 hpl
     . intro h;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
       have hct:=mV h.1;have nK:(⟨k,by omega⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hk0;have qo:p2=(s ⟨0,Nat.zero_lt_succ _⟩).2.2:=congrArg (fun i=>(s i).2.2) nK;exact ⟨h.2,qo.trans (hc0.trans hct)⟩
     . intro h;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.2,h.1.1⟩
     . intro h;cases h
   obtain ⟨si,hsi⟩:=iJ p0 p1 p2 n0 n1 n2
     (fun h=>by simp [n0,h])
     (fun h=>by simp only [n1,Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.1.2,h.1.1.1,h.2⟩)
     ns
   have kd:aI cA cc aa sp aa.length le_rfl=some si:=by
     rw [eJ,hbrL,hcrL,hsi];dsimp only [p0,p1,p2,f7,fX,n0,n1,n2,k];refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc0,hL0,hL1,?_,?_⟩
     . intro j hj
       refine ⟨?_,?_,?_⟩
       . have:=hrow0 ⟨j,by omega⟩
         have hne:j+1≠aa.length+2:=by omega
         have hne':j≠aa.length+1:=by omega
         simpa [sp,hne,hne'] using this
       . have:=hrow1 ⟨j,by omega⟩
         have hne:j+1≠aa.length+2:=by omega
         have hne':j≠aa.length+1:=by omega
         simpa [sp,hne,hne'] using this
       . split_ifs with hj0
         . exact hCL
         . intro hpl
           have hm:=hmodes ⟨j-1,by omega⟩;unfold aJ at hm;rw [hpl] at hm;have h1:(⟨j-1+1,by omega⟩:Fin (aa.length+2))=⟨j,by omega⟩:=Fin.ext (by dsimp;omega);have h2:(⟨j-1+2,by omega⟩:Fin (aa.length+2))=⟨j+1,by omega⟩:=Fin.ext (by dsimp;omega);simpa [sp,h1,h2] using hm
     . intro j hj
       have hm:=hmodes ⟨j,hj⟩;unfold aJ at hm
       cases hmd:aa.get ⟨j,hj⟩ <;> rw [hmd] at hm
       . trivial
       . exact hm
       . trivial
       . exact hm
       . exact hm
       . trivial
       . exact hm
   rw [kd];simp only [Bool.and_eq_true,beq_iff_eq];refine ⟨hlast2,?_⟩;unfold eX;rw [hsi,hbrR,hcrR];dsimp only;simp only [Bool.and_eq_true]
   have ez:p0=p1∨p0=f7∨p0=last.1:=by
     have:=hrow0 ⟨k,by omega⟩;have hne:k+1≠aa.length+2:=by omega
     have hne':k≠aa.length+1:=by omega
     simpa [p0,p1,f7,last,hne,hne'] using this
   have eA:p1=true->p0=true∨fX=true∨last.2.1=true∨p2=true:=by
     have:=hrow1 ⟨k,by omega⟩;have hne:k+1≠aa.length+2:=by omega
     have hne':k≠aa.length+1:=by omega
     simpa [p0,p1,p2,fX,last,hne,hne'] using this
   have jY:last.1=last.2.1∨last.1=p0∨last.1=pR0:=by
     have:=hrow0 ⟨aa.length+1,Nat.lt_succ_self _⟩;have lD:aa.length+1≠0:=by omega
     simpa [p0,last,k,lD] using this
   have jo:last.2.1=true->last.1=true∨p1=true∨pR1=true∨cR=true:=by
     have:=hrow1 ⟨aa.length+1,Nat.lt_succ_self _⟩;have lD:aa.length+1≠0:=by omega
     simpa [p1,last,k,lD,hlast2] using this
   have cW:(!n2||cR)=true:=by
     rw [← hlast2];dsimp only [n2];split_ifs with hk0 hpl
     . rw [fT]
       have nK:(⟨k,by omega⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hk0;have mF:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨1,by omega⟩:=Fin.ext (by simp [k] at hk0;simp [hk0]);simpa [p1,last,nK,mF] using hCL
     . rw [fz]
       have hm:=hmodes ⟨k-1,by omega⟩;unfold aJ at hm;rw [hpl] at hm;have mF:(⟨k-1+1,by omega⟩:Fin (aa.length+2))=⟨k,by omega⟩:=Fin.ext (by dsimp;omega);have nk:(⟨k-1+2,by omega⟩:Fin (aa.length+2))=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega);simpa [p1,p2,last,mF,nk] using hm
     . rfl
   exact ⟨⟨⟨⟨⟨⟨⟨(ef p0 p1 f7 last.1).mpr ez,(eg p0 p1 p2 fX last.2.1).mpr eA⟩,cW⟩,(iL last.1 last.2.1 p0 pR0).mpr jY⟩,(iM last.1 last.2.1 cR p1 pR1).mpr jo⟩,(iN reqR0 last.1 pR0).mpr hR0⟩,(iN reqR1 last.2.1 pR1).mpr hR1⟩,(jt reqCR cR last.2.1 p2 k7).mpr hCR⟩
def ai (n:ℕ):Fin 7:=if h:n< 7 then ⟨n,h⟩ else 0
lemma dK {n:ℕ} (hn:n< 7):(ai n).val=n:=by
 simp [ai,hn]
lemma jI (b0 b1 r0 r1:ℕ)
   (hb0:b0≤ 1) (hb1:b1≤ 1) (hr0le:r0≤ 1) (hr1le:r1≤ 1)
   (hr0:r0=1->b0≠b1) (hr1:r1=1->b0=0∧b1=1∧r0=0) :
   bT (ai (cF b0 b1 r0 r1))=(b0==1,b1==1,r0==1,r1==1):=by
 interval_cases b0 <;> interval_cases b1 <;> interval_cases r0 <;> interval_cases r1 <;>
   first | rfl | (exfalso;omega)
def bM (tb:bW) (F:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ):Prop:=∀ (cA c6:Fin 7) (cc cY:Fin 3) (a0 a1 ec:ℕ),a0+a1+ec≤ 5-ac->ec≤ 3-ac->(ac=3->cc=0∧cY=0)->((((tb.get cA.val).get c6.val).getA a0 a1).getM cc cY).getC ec=F cA c6 cc cY a0 a1 ec
def gu (FT FB FL FR:Fin 3->Fin 3->ℕ->ℕ) (tc:ℕ):ℤ:=∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cO i0*cO i1*cO i2*cO i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
       (FT (be i0) (be i1) eT:ℤ)*(FB (be i3) (be i2) eB:ℤ)*(FL (bh i0) (bh i3) eL:ℤ)*(FR (bh i1) (bh i2) eR:ℤ)
     else 0
def eP (c:cx)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ) (ac:ℕ):ℤ:=∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
     gu
       (fun cl cr ec=>FT (ai c.brTL) (ai c.brTR) cl cr t0 t1 ec)
       (fun cl cr ec=>FB (ai c.brBL) (ai c.brBR) cl cr b1 b0 ec)
       (fun cl cr ec=>FL (ai c.brLT) (ai c.brLB) cl cr l0 l1 ec)
       (fun cl cr ec=>FR (ai c.brRT) (ai c.brRB) cl cr r1 r0 ec)
       (5-(t0+t1+l0+l1+c.cs00+ac))
   else 0
def gd (m:ℕ) (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ):ℤ:=((bk m 1).map fun c=>(if c.pos then (1:ℤ) else -1)*eP c FT FB FL FR ac).sum
def bG (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ):ℤ:=(aV.map fun m=>gd m FT FB FL FR ac).sum
lemma ek (i:Fin 4) (h:bA i=0):be i=0∧bh i=0:=by
 fin_cases i <;> simp [bA,be,bh] at h ⊢
lemma j7 (m:ℕ) (tbT tbB tbL tbR:bW)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ) (hcE:ac≤ 3)
   (hT:bM tbT FT ac) (hB:bM tbB FB ac)
   (hL:bM tbL FL ac) (hR:bM tbR FR ac) :
   bE m tbT tbB tbL tbR ac=gd m FT FB FL FR ac:=by
 unfold bE gd;refine congrArg List.sum (List.map_congr_left fun c hc=>?_)
 congr 1
 have k8:c.cs00=ao m 0 0∧c.dt0p=5+ao m 0 0-ao m 1 0∧c.dt1p=5+ao m 1 0-ao m 2 0∧c.dl0p=5+ao m 0 0-ao m 0 1∧c.dl1p=5+ao m 0 1-ao m 0 2∧c.brTL< 7∧c.brTR< 7∧c.brBL< 7∧c.brBR< 7∧c.brLT< 7∧c.brLB< 7∧c.brRT< 7∧c.brRB< 7:=by
   unfold bk at hc;simp only [List.mem_flatMap,List.mem_map] at hc;rcases hc with ⟨⟨_,_,_⟩,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,rfl⟩;exact ⟨rfl,rfl,rfl,rfl,rfl,co ..,co ..,co ..,co ..,co ..,co ..,co ..,co ..⟩
 obtain ⟨hcs00,hdt0,hdt1,hdl0,hdl1,hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩:=k8;have nY:=bi m 0 0;have qh:=bi m 1 0;have qs:=bi m 2 0;have pZ:=bi m 0 1;have qi:=bi m 0 2;rw [cM];unfold eP;refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;split_ifs with dR
 . obtain ⟨hle5,htc3,htb0,htb1,hlr0,hlr1,_,_⟩:=dR
   unfold bb gu;refine sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>?_
   congr 1
   refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;split_ifs with heq
   . have h3:ac=3->be i0=0∧be i1=0∧be i3=0∧be i2=0∧bh i0=0∧bh i3=0∧bh i1=0∧bh i2=0:=fun hc3=>by
       have h0:=ek i0 (by omega);have h1:=ek i1 (by omega);have h2:=ek i2 (by omega);have h3':=ek i3 (by omega);exact ⟨h0.1,h1.1,h3'.1,h2.1,h0.2,h3'.2,h1.2,h2.2⟩
     have heT:=hT (ai c.brTL) (ai c.brTR) (be i0) (be i1) t0 t1 eT
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).1,(h3 hc3).2.1⟩)
     have heB:=hB (ai c.brBL) (ai c.brBR) (be i3) (be i2) b1 b0 eB
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.1,(h3 hc3).2.2.2.1⟩)
     have heL:=hL (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) l0 l1 eL
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.2.2.1,(h3 hc3).2.2.2.2.2.1⟩)
     have heR:=hR (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) r1 r0 eR
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.2.2.2.2.1,(h3 hc3).2.2.2.2.2.2.2⟩)
     rw [dK hTL,dK hTR] at heT;rw [dK hBL,dK hBR] at heB;rw [dK hLT,dK hLB] at heL;rw [dK hRT,dK hRB] at heR;rw [heT,heB,heL,heR]
   . rfl
 . rfl
lemma dc (tbT tbB tbL tbR:bW)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ) (hcE:ac≤ 3)
   (hT:bM tbT FT ac) (hB:bM tbB FB ac)
   (hL:bM tbL FL ac) (hR:bM tbR FR ac) :
   es tbT tbB tbL tbR ac=bG FT FB FL FR ac:=congrArg List.sum (List.map_congr_left fun m _=>j7 m tbT tbB tbL tbR FT FB FL FR ac hcE hT hB hL hR)
lemma fp (c11 c01 c10:ℕ) (P Q:Prop) [Decidable P] [Decidable Q]
   (er:c11≤ 1) (h01:c01≤ 1) (kR:c10≤ 1) :
   ((if (Nat.beq c11 1&&Nat.beq c01 0&&Nat.beq c10 0)=true then
       [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map
     fun (sg,r1,r2)=>(if sg then (1:ℤ) else -1)*(if (r1=1->P)∧(r2=1->Q) then 1 else 0)).sum=if (c11=1->c01=1∨c10=1∨P∨Q) then 1 else 0:=by
 interval_cases c11 <;> interval_cases c01 <;> interval_cases c10 <;>
   by_cases hP:P <;> by_cases hQ:Q <;> simp [hP,hQ]
lemma fo (bH bV:Bool) (P Q:Prop) [Decidable P] [Decidable Q] :
   (∑ i:Fin 4,if bH=(aH (be i)).1∧bV=(aH (bh i)).1∧((aH (be i)).2=true->P)∧((aH (bh i)).2=true->Q)
     then cO i else 0)=if bH=bV∧(bH=true->P∨Q) then 1 else 0:=by
 rw [Fin.sum_univ_four]
 cases bH <;> cases bV <;> by_cases hP:P <;> by_cases hQ:Q <;>
   simp [be,bh,cO,aH,hP,hQ]
lemma bK {i:Fin 4} {b:Bool} (h:b=(aH (be i)).1) :
   bA i=b.toNat:=by
 fin_cases i <;> simp [be,bA,aH] at h ⊢ <;> subst h <;> rfl
lemma de {α β:Type} [Fintype β] (l:List α) (f:α->β->ℤ) :
   (l.map fun a=>∑ x:β,f a x).sum=∑ x:β,(l.map fun a=>f a x).sum:=by
 induction l with
 | nil=>simp
 | cons a l ih=>simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]
lemma dY {α:Type} (k:ℤ) (l:List α) (f:α->ℤ) :
   k*(l.map f).sum=(l.map fun x=>k*f x).sum:=by
 rw [dZ,List.map_map];rfl
lemma fU {α β γ δ:Type}
   (l1:List α) (l2:List β) (l3:List γ) (l4:List δ)
   (f1:α->ℤ) (f2:β->ℤ) (f3:γ->ℤ) (f4:δ->ℤ) :
   ((l1.flatMap fun a=>l2.flatMap fun b=>l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=(l1.map f1).sum*(l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum:=by
 rw [cy]
 have n6:∀ a,((l2.flatMap fun b=>l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=f1 a*((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum):=fun a=>by
   rw [cy]
   have nI:∀ b,((l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=f2 b*(f1 a*((l3.map f3).sum*(l4.map f4).sum)):=fun b=>by
     rw [cy];have h3:(l3.map fun c=>(l4.map fun d=>f1 a*f2 b*f3 c*f4 d).sum).sum=(l3.map fun c=>(f1 a*f2 b*(l4.map f4).sum)*f3 c).sum:=congrArg List.sum (List.map_congr_left fun c _=>by rw [← dY];ring);rw [h3,← dY];ring
   rw [congrArg List.sum (List.map_congr_left fun b _=>nI b)];have h2':(l2.map fun b=>f2 b*(f1 a*((l3.map f3).sum*(l4.map f4).sum))).sum=(l2.map fun b=>(f1 a*((l3.map f3).sum*(l4.map f4).sum))*f2 b).sum:=congrArg List.sum (List.map_congr_left fun b _=>mul_comm _ _);rw [h2',← dY];ring
 rw [congrArg List.sum (List.map_congr_left fun a _=>n6 a)];have h1':(l1.map fun a=>f1 a*((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum)).sum=(l1.map fun a=>((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum)*f1 a).sum:=congrArg List.sum (List.map_congr_left fun a _=>mul_comm _ _);rw [h1',← dY];ring
lemma j0 (s1 s2 s3 s4:Bool) :
   (if da (da s1 s2) (da s3 s4)=true then (1:ℤ) else -1)=(if s1 then 1 else -1)*(if s2 then 1 else -1)*(if s3 then 1 else -1)*(if s4 then 1 else -1):=by
 cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> rfl
def aQ (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool) (aa:List aD)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Prop:=(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqR0=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).1=pR0)∧(∀ j:Fin (aa.length+2),
   let fH:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let k3:=if h:j.val+1=aa.length+2 then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fH∨(s j).1=k3)∧(∀ j:Fin (aa.length+2),(s j).2.1=true->
   let fG:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let k4:=if h:j.val+1=aa.length+2 then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fG=true∨k4=true∨(s j).2.2=true)∧(∀ k:Fin aa.length,aJ (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
     (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2)
lemma gH (cA c6:Fin 7) (cc cY:Fin 3) (aa:List aD)
   (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   fs cA c6 cc cY aa s ↔
     let (pL0,pL1,reqL0,reqL1):=bT cA
     let (pR0,pR1,reqR0,reqR1):=bT c6
     let (cL,reqCL):=aH cc
     let (cR,reqCR):=aH cY
     aQ pL0 pL1 reqL0 pR0 pR1 reqR0 aa s∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(reqR1=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=pR1)∧(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.2=cR∧(reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true)∧(reqCR=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=true∨(s ⟨aa.length,cp _⟩).2.2=true):=by
 unfold fs aQ;rcases bT cA with ⟨pL0,pL1,reqL0,reqL1⟩;rcases bT c6 with ⟨pR0,pR1,reqR0,reqR1⟩;rcases aH cc with ⟨cL,reqCL⟩;rcases aH cY with ⟨cR,reqCR⟩;dsimp only;tauto
def dJ (ad:ℕ) (mT mB mL mR:List aD)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool)
   (ac:ℕ):Prop:=
 let c00:=ab ad 0 0==1;let c01:=ab ad 0 1==1
 let c02:=ab ad 0 2==1;let c03:=ab ad 0 3==1
 let c10:=ab ad 1 0==1;let c11:=ab ad 1 1==1
 let c12:=ab ad 1 2==1;let c13:=ab ad 1 3==1
 let c20:=ab ad 2 0==1;let c21:=ab ad 2 1==1
 let c22:=ab ad 2 2==1;let c23:=ab ad 2 3==1
 let c30:=ab ad 3 0==1;let c31:=ab ad 3 1==1
 let c32:=ab ad 3 2==1;let c33:=ab ad 3 3==1
 let s00:=ao ad 0 0;let s01:=ao ad 0 1;let s02:=ao ad 0 2
 let s10:=ao ad 1 0;let s20:=ao ad 2 0
 let t0:=am sT;let t1:=ak sT
 let b1:=am sB;let b0:=ak sB
 let l0:=am sL;let l1:=ak sL
 let r1:=am sR;let r0:=ak sR
 let tc:=(sT ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+aj mT sT+aj mB sB+aj mL sL+aj mR sR
 ar ad=true∧t0+t1+l0+l1+s00+ac+tc=5∧tc≤ 3-ac∧t0+s00=b0+s10∧t1+s10=b1+s20∧l0+s00=r0+s01∧l1+s01=r1+s02∧aQ c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) mT sT∧aQ c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) mB sB∧aQ c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) mL sL∧aQ c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) mR sR∧(c11=true->c01=true∨c10=true∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cp _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cp _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cp _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cp _⟩).2.2=true)
lemma jP (v n1 n2:ℕ) (hv:v≤ 1) (h1:n1≤ 1) (h2:n2≤ 1) :
   ((if (!Nat.beq v n1&&!Nat.beq v n2)=true then 1 else 0)==1)=(!((v==1)==(n1==1))&&!((v==1)==(n2==1))):=by
 interval_cases v <;> interval_cases n1 <;> interval_cases n2 <;> rfl
lemma kX {α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (f:α->ℤ) (g:β->ℤ) (h:γ->ℤ) (k:δ->ℤ) :
   (∑ a,f a)*(∑ b,g b)*(∑ c,h c)*(∑ d,k d)=∑ a,∑ b,∑ c,∑ d,f a*g b*h c*k d:=by
 have h1:(∑ a,f a)*(∑ b,g b)=∑ a,∑ b,f a*g b:=by
   rw [sum_mul];refine sum_congr rfl fun a _=>mul_sum ..
 have h2:(∑ a,∑ b,f a*g b)*(∑ c,h c)=∑ a,∑ b,∑ c,f a*g b*h c:=by
   rw [sum_mul];refine sum_congr rfl fun a _=>?_;rw [sum_mul];refine sum_congr rfl fun b _=>mul_sum ..
 rw [h1,h2,sum_mul];refine sum_congr rfl fun a _=>?_;rw [sum_mul];refine sum_congr rfl fun b _=>?_;rw [sum_mul];refine sum_congr rfl fun c _=>mul_sum ..
lemma fu {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->α->β->γ->δ->ℤ) :
   (∑ i∈A,∑ a,∑ b,∑ c,∑ d,F i a b c d)=∑ a,∑ b,∑ c,∑ d,∑ i∈A,F i a b c d:=by
 rw [sum_comm];refine sum_congr rfl fun a _=>?_;rw [sum_comm];refine sum_congr rfl fun b _=>?_;rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
lemma fv {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->ι->ι->ι->α->β->γ->δ->ℤ) :
   (∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ i3∈A,∑ a,∑ b,∑ c,∑ d,F i0 i1 i2 i3 a b c d)=∑ a,∑ b,∑ c,∑ d,∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d:=by
 trans (∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ a,∑ b,∑ c,∑ d,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>fu A (F i0 i1 i2)
 trans (∑ i0∈A,∑ i1∈A,∑ a,∑ b,∑ c,∑ d,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>fu A (fun i2 a b c d=>∑ i3∈A,F i0 i1 i2 i3 a b c d)
 trans (∑ i0∈A,∑ a,∑ b,∑ c,∑ d,∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>fu A (fun i1 a b c d=>∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 exact fu A (fun i0 a b c d=>∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
lemma kF {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->ι->ι->ι->ι->ι->ι->ι->α->β->γ->δ->ℤ) :
   (∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,∑ a,∑ b,∑ c,∑ d,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)=∑ a,∑ b,∑ c,∑ d,∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d:=by
 trans (∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ a,∑ b,∑ c,∑ d,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)
 . exact sum_congr rfl fun x0 _=>sum_congr rfl fun x1 _=>sum_congr rfl fun x2 _=>sum_congr rfl fun x3 _=>fv A (F x0 x1 x2 x3)
 exact fv A (fun x0 x1 x2 x3 a b c d=>∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)
lemma jO {P0 P1 P2 P3:Prop} [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3] :
   (if P0 then (1:ℤ) else 0)*(if P1 then 1 else 0)*(if P2 then 1 else 0)*(if P3 then 1 else 0)=if P0∧P1∧P2∧P3 then 1 else 0:=by
 by_cases h0:P0 <;> by_cases h1:P1 <;> by_cases h2:P2 <;> by_cases h3:P3 <;>
   simp [h0,h1,h2,h3]
lemma fm (c:cx) (mT mB mL mR:List aD) (ac:ℕ) :
   eP c (ax mT) (ax mB) (ax mL) (ax mR) ac=∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*(let t0:=am sT;let t1:=ak sT
      let b1:=am sB;let b0:=ak sB
      let l0:=am sL;let l1:=ak sL
      let r1:=am sR;let r0:=ak sR
      if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
        let tc:=5-(t0+t1+l0+l1+c.cs00+ac)
        ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
          then cO i0*cO i1*cO i2*cO i3 else 0
      else 0):=by
 classical
 unfold eP gu ax;have o4:∀ (clT crT clB crB clL cc clR cY:Fin 3) (t0 t1 b0 b1 l0 l1 r0 r1 eT eB eL eR:ℕ),((∑ sT,if af (ai c.brTL) (ai c.brTR) clT crT mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT then au mT sT else 0:ℕ):ℤ)*((∑ sB,if af (ai c.brBL) (ai c.brBR) clB crB mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB then au mB sB else 0:ℕ):ℤ)*((∑ sL,if af (ai c.brLT) (ai c.brLB) clL cc mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL then au mL sL else 0:ℕ):ℤ)*((∑ sR,if af (ai c.brRT) (ai c.brRB) clR cY mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR then au mR sR else 0:ℕ):ℤ)=∑ sT,∑ sB,∑ sL,∑ sR,((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*if (af (ai c.brTL) (ai c.brTR) clT crT mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) clB crB mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) clL cc mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) clR cY mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR)
       then 1 else 0:=by
   intro clT crT clB crB clL cc clR cY t0 t1 b0 b1 l0 l1 r0 r1 eT eB eL eR;simp only [Nat.cast_sum];rw [kX];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
   by_cases h1:af (ai c.brTL) (ai c.brTR) clT crT mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT <;>
   by_cases h2:af (ai c.brBL) (ai c.brBR) clB crB mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB <;>
   by_cases h3:af (ai c.brLT) (ai c.brLB) clL cc mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL <;>
   by_cases h4:af (ai c.brRT) (ai c.brRB) clR cY mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR <;>
   simp [h1,h2,h3,h4]
 have mW:∀ t0 t1 b0 b1 l0 l1 r0 r1 tc,(∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cO i0*cO i1*cO i2*cO i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
           ((∑ sT,if af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT then au mT sT else 0:ℕ):ℤ)*((∑ sB,if af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB then au mB sB else 0:ℕ):ℤ)*((∑ sL,if af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL then au mL sL else 0:ℕ):ℤ)*((∑ sR,if af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR then au mR sR else 0:ℕ):ℤ)
         else 0)=∑ sT,∑ sB,∑ sL,∑ sR,((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*(if am sT=t0∧ak sT=t1∧am sB=b1∧ak sB=b0∧am sL=l0∧ak sL=l1∧am sR=r1∧ak sR=r0 then
         ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
           then cO i0*cO i1*cO i2*cO i3 else 0
        else 0):=by
   intro t0 t1 b0 b1 l0 l1 r0 r1 tc;have hi:∀ i0 i1 i2 i3:Fin 4,(cO i0*cO i1*cO i2*cO i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
           ((∑ sT,if af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT then au mT sT else 0:ℕ):ℤ)*((∑ sB,if af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB then au mB sB else 0:ℕ):ℤ)*((∑ sL,if af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL then au mL sL else 0:ℕ):ℤ)*((∑ sR,if af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR then au mR sR else 0:ℕ):ℤ)
         else 0)=∑ sT,∑ sB,∑ sL,∑ sR,((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*if am sT=t0∧ak sT=t1∧am sB=b1∧ak sB=b0∧am sL=l0∧ak sL=l1∧am sR=r1∧ak sR=r0∧bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
         then cO i0*cO i1*cO i2*cO i3 else 0:=by
     intro i0 i1 i2 i3;trans (cO i0*cO i1*cO i2*cO i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),∑ sT,∑ sB,∑ sL,∑ sR,if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc∧(af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR)
           then ((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ) else 0)
     . congr 1
       refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_
       by_cases heq:bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc
       . rw [if_pos heq,o4]
         refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
         by_cases hc4:(af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR)
         . rw [if_pos hc4,mul_one,if_pos ⟨heq,hc4⟩]
         . rw [if_neg hc4,mul_zero,if_neg (by tauto)]
       . rw [if_neg heq];symm
         exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg (by tauto)
     . rw [fv (range (tc+1)),mul_sum]
       refine sum_congr rfl fun sT _=>?_;rw [mul_sum];refine sum_congr rfl fun sB _=>?_;rw [mul_sum];refine sum_congr rfl fun sL _=>?_;rw [mul_sum];refine sum_congr rfl fun sR _=>?_
       by_cases hok:am sT=t0∧ak sT=t1∧am sB=b1∧ak sB=b0∧am sL=l0∧ak sL=l1∧am sR=r1∧ak sR=r0∧bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
       . rw [if_pos hok]
         have ov:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc∧(af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR)
               then ((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ) else 0)=((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ):=by
           rw [sum_eq_single (aj mT sT)]
           . rw [sum_eq_single (aj mB sB)]
             . rw [sum_eq_single (aj mL sL)]
               . rw [sum_eq_single (aj mR sR)]
                 . rw [if_pos];tauto
                 . intro eR _ hne;rw [if_neg];intro h;exact hne h.2.2.2.2.2.2.2.symm
                 . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
               . intro eL _ hne;refine sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.2.1.2.2.2.symm
               . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
             . intro eB _ hne;refine sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.1.2.2.2.symm
             . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
           . intro eT _ hne;refine sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.1.2.2.2.symm
           . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
         rw [ov];ring
       . rw [if_neg hok,mul_zero]
         have h0:∀ eT eB eL eR,(if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc∧(af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧am sT=t0∧ak sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧am sB=b1∧ak sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧am sL=l0∧ak sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true∧am sR=r1∧ak sR=r0∧aj mR sR=eR)
              then ((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ) else 0)=0:=by
           intro eT eB eL eR;rw [if_neg];intro h;apply hok;rcases h with ⟨heq,⟨rT,aT0,aT1,eT'⟩,⟨rB,aB0,aB1,eB'⟩,⟨rL,aL0,aL1,eL'⟩,⟨rR,aR0,aR1,eR'⟩⟩;subst eT' eB' eL' eR';exact ⟨aT0,aT1,aB0,aB1,aL0,aL1,aR0,aR1,heq,rT,rB,rL,rR⟩
         rw [sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>h0 eT eB eL eR,mul_zero]
   trans (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,∑ sT,∑ sB,∑ sL,∑ sR,((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*if am sT=t0∧ak sT=t1∧am sB=b1∧ak sB=b0∧am sL=l0∧ak sL=l1∧am sR=r1∧ak sR=r0∧bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
         then cO i0*cO i1*cO i2*cO i3 else 0)
   . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>hi i0 i1 i2 i3
   rw [fv (univ:Finset (Fin 4))];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
   by_cases hpa:am sT=t0∧ak sT=t1∧am sB=b1∧ak sB=b0∧am sL=l0∧ak sL=l1∧am sR=r1∧ak sR=r0
   . rw [if_pos hpa,mul_sum]
     refine sum_congr rfl fun i0 _=>?_;rw [mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i2 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_;simp [hpa]
   . rw [if_neg hpa,mul_zero]
     refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_;rw [if_neg (by tauto),mul_zero]
 let G8:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->(Fin (mT.length+2)->Bool × Bool × Bool)->(Fin (mB.length+2)->Bool × Bool × Bool)->(Fin (mL.length+2)->Bool × Bool × Bool)->(Fin (mR.length+2)->Bool × Bool × Bool)->ℤ:=fun t0 t1 b0 b1 l0 l1 r0 r1 sT sB sL sR=>if (t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5)∧(am sT=t0∧ak sT=t1∧am sB=b1∧ak sB=b0∧am sL=l0∧ak sL=l1∧am sR=r1∧ak sR=r0) then
       ((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=5-(t0+t1+l0+l1+c.cs00+ac)∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
         then cO i0*cO i1*cO i2*cO i3 else 0
     else 0
 trans (∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,∑ sT,∑ sB,∑ sL,∑ sR,G8 t0 t1 b0 b1 l0 l1 r0 r1 sT sB sL sR)
 . refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_
   by_cases h1:t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
   . rw [if_pos h1,mW]
     refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_;dsimp only [G8]
     by_cases h2:am sT=t0∧ak sT=t1∧am sB=b1∧ak sB=b0∧am sL=l0∧ak sL=l1∧am sR=r1∧ak sR=r0
     . rw [if_pos h2,if_pos ⟨h1,h2⟩]
     . rw [if_neg h2,mul_zero,if_neg (by tauto)]
   . rw [if_neg h1];symm
     exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg (by tauto)
 rw [kF (range 6) G8];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_;dsimp only [G8]
 by_cases hok:am sT< 6∧ak sT< 6∧ak sB< 6∧am sB< 6∧am sL< 6∧ak sL< 6∧ak sR< 6∧am sR< 6∧am sT+ak sT+am sL+ak sL+c.cs00+ac≤ 5∧5-(am sT+ak sT+am sL+ak sL+c.cs00+ac)≤ 3-ac∧am sT+c.dt0p=ak sB+5∧ak sT+c.dt1p=am sB+5∧am sL+c.dl0p=ak sR+5∧ak sL+c.dl1p=am sR+5∧ak sB+am sB≤ 5∧ak sR+am sR≤ 5
 . rw [if_pos hok]
   rw [sum_eq_single (am sT)]
   . rw [sum_eq_single (ak sT)]
     . rw [sum_eq_single (ak sB)]
       . rw [sum_eq_single (am sB)]
         . rw [sum_eq_single (am sL)]
           . rw [sum_eq_single (ak sL)]
             . rw [sum_eq_single (ak sR)]
               . rw [sum_eq_single (am sR)]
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
def dO (mT mB mL mR:List aD)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool):ℕ:=(sT ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+aj mT sT+aj mB sB+aj mL sL+aj mR sR
open scoped Classical in
lemma ij (mT mB mL mR:List aD)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool)
   (brTL brTR brBL brBR brLT brLB brRT brRB:Fin 7) (tc:ℕ) :
   (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af brTL brTR (be i0) (be i1) mT sT=true∧af brBL brBR (be i3) (be i2) mB sB=true∧af brLT brLB (bh i0) (bh i3) mL sL=true∧af brRT brRB (bh i1) (bh i2) mR sR=true
     then cO i0*cO i1*cO i2*cO i3 else 0)=(let (pTL0,pTL1,lX,rTL1):=bT brTL
    let (pTR0,pTR1,lV,rTR1):=bT brTR
    let (pBL0,pBL1,l8,rBL1):=bT brBL
    let (pBR0,pBR1,lY,rBR1):=bT brBR
    let (pLT0,pLT1,lW,rLT1):=bT brLT
    let (pLB0,pLB1,lU,rLB1):=bT brLB
    let (pRT0,pRT1,l6,rRT1):=bT brRT
    let (pRB0,pRB1,l9,rRB1):=bT brRB
    if dO mT mB mL mR sT sB sL sR=tc∧aQ pTL0 pTL1 lX pTR0 pTR1 lV mT sT∧aQ pBL0 pBL1 l8 pBR0 pBR1 lY mB sB∧aQ pLT0 pLT1 lW pLB0 pLB1 lU mL sL∧aQ pRT0 pRT1 l6 pRB0 pRB1 l9 mR sR∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cp _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cp _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cp _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cp _⟩).2.2=true)
    then 1 else 0):=by
 simp_rw [fr,gH]
 rcases bT brTL with ⟨pTL0,pTL1,lX,rTL1⟩;rcases bT brTR with ⟨pTR0,pTR1,lV,rTR1⟩;rcases bT brBL with ⟨pBL0,pBL1,l8,rBL1⟩;rcases bT brBR with ⟨pBR0,pBR1,lY,rBR1⟩;rcases bT brLT with ⟨pLT0,pLT1,lW,rLT1⟩;rcases bT brLB with ⟨pLB0,pLB1,lU,rLB1⟩;rcases bT brRT with ⟨pRT0,pRT1,l6,rRT1⟩;rcases bT brRB with ⟨pRB0,pRB1,l9,rRB1⟩;dsimp only
 by_cases dS:dO mT mB mL mR sT sB sL sR=tc∧aQ pTL0 pTL1 lX pTR0 pTR1 lV mT sT∧aQ pBL0 pBL1 l8 pBR0 pBR1 lY mB sB∧aQ pLT0 pLT1 lW pLB0 pLB1 lU mL sL∧aQ pRT0 pRT1 l6 pRB0 pRB1 l9 mR sR∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)
 . obtain ⟨htc,hmT,hmB,hmL,hmR,hrTL,hrTR,hrBL,hrBR,hrLT,hrLB,hrRT,hrRB⟩:=dS
   have pH:∀ i0 i1 i2 i3:Fin 4,(if bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧(aQ pTL0 pTL1 lX pTR0 pTR1 lV mT sT∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (be i0)).1∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aH (be i1)).1∧((aH (be i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aH (be i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cp _⟩).2.2=true))∧(aQ pBL0 pBL1 l8 pBR0 pBR1 lY mB sB∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (be i3)).1∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aH (be i2)).1∧((aH (be i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aH (be i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cp _⟩).2.2=true))∧(aQ pLT0 pLT1 lW pLB0 pLB1 lU mL sL∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (bh i0)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aH (bh i3)).1∧((aH (bh i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((aH (bh i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cp _⟩).2.2=true))∧(aQ pRT0 pRT1 l6 pRB0 pRB1 l9 mR sR∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (bh i1)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aH (bh i2)).1∧((aH (bh i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((aH (bh i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cp _⟩).2.2=true))
       then cO i0*cO i1*cO i2*cO i3 else 0)=(if (sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (be i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (bh i0)).1∧((aH (be i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aH (bh i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)
        then cO i0 else 0)*(if (sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aH (be i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (bh i1)).1∧((aH (be i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cp _⟩).2.2=true)∧((aH (bh i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)
        then cO i1 else 0)*(if (sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aH (be i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aH (bh i2)).1∧((aH (be i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cp _⟩).2.2=true)∧((aH (bh i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cp _⟩).2.2=true)
        then cO i2 else 0)*(if (sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (be i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aH (bh i3)).1∧((aH (be i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aH (bh i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cp _⟩).2.2=true)
        then cO i3 else 0):=by
     intro i0 i1 i2 i3
     by_cases h0:(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (be i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (bh i0)).1∧((aH (be i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aH (bh i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true) <;>
     by_cases h1:(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aH (be i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (bh i1)).1∧((aH (be i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cp _⟩).2.2=true)∧((aH (bh i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true) <;>
     by_cases h2:(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aH (be i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aH (bh i2)).1∧((aH (be i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cp _⟩).2.2=true)∧((aH (bh i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cp _⟩).2.2=true) <;>
     by_cases h3:(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (be i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aH (bh i3)).1∧((aH (be i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aH (bh i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cp _⟩).2.2=true)
     . have hd0:=bK h0.1;have hd1:=bK h1.1
       have hd2:=bK h2.1;have hd3:=bK h3.1;rw [if_pos h0,if_pos h1,if_pos h2,if_pos h3,if_pos];refine ⟨?_,?_,?_,?_,?_⟩
       . rw [hd0,hd1,hd2,hd3];exact htc
       . exact ⟨hmT,hrTL,hrTR,h0.1,h1.1,h0.2.2.1,h1.2.2.1⟩
       . exact ⟨hmB,hrBL,hrBR,h3.1,h2.1,h3.2.2.1,h2.2.2.1⟩
       . exact ⟨hmL,hrLT,hrLB,h0.2.1,h3.2.1,h0.2.2.2,h3.2.2.2⟩
       . exact ⟨hmR,hrRT,hrRB,h1.2.1,h2.2.1,h1.2.2.2,h2.2.2.2⟩
     all_goals
       simp only [h0,h1,h2,h3,↓reduceIte,mul_zero,zero_mul];rw [if_neg];rintro ⟨_,⟨_,_,_,aT0,aT1,bT0,bT1⟩,⟨_,_,_,aB0,aB1,bB0,bB1⟩,⟨_,_,_,aL0,aL1,bL0,bL1⟩,⟨_,_,_,aR0,aR1,bR0,bR1⟩⟩
       first | exact h0 ⟨aT0,aL0,bT0,bL0⟩ | exact h1 ⟨aT1,aR0,bT1,bR0⟩ | exact h2 ⟨aB1,aR1,bB1,bR1⟩ | exact h3 ⟨aB0,aL1,bB0,bL1⟩
   trans (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,(if (sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (be i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (bh i0)).1∧((aH (be i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aH (bh i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)
        then cO i0 else 0)*(if (sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aH (be i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (bh i1)).1∧((aH (be i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cp _⟩).2.2=true)∧((aH (bh i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)
        then cO i1 else 0)*(if (sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aH (be i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aH (bh i2)).1∧((aH (be i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cp _⟩).2.2=true)∧((aH (bh i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cp _⟩).2.2=true)
        then cO i2 else 0)*(if (sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aH (be i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aH (bh i3)).1∧((aH (be i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aH (bh i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cp _⟩).2.2=true)
        then cO i3 else 0))
   . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>pH i0 i1 i2 i3
   rw [← kX,fo,fo,fo,fo,jO];refine if_congr ?_ rfl rfl;exact ⟨fun ⟨a,b,c,d⟩=>⟨htc,hmT,hmB,hmL,hmR,hrTL,hrTR,hrBL,hrBR,hrLT,hrLB,hrRT,hrRB,a.1,fun h=>by simpa only [or_assoc] using a.2 h,b.1,fun h=>by simpa only [or_assoc] using b.2 h,c.1,fun h=>by simpa only [or_assoc] using c.2 h,d.1,fun h=>by simpa only [or_assoc] using d.2 h⟩,fun ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a1,a2,b1,b2,c1,c2,d1,d2⟩=>⟨⟨a1,fun h=>by simpa only [or_assoc] using a2 h⟩,⟨b1,fun h=>by simpa only [or_assoc] using b2 h⟩,⟨c1,fun h=>by simpa only [or_assoc] using c2 h⟩,⟨d1,fun h=>by simpa only [or_assoc] using d2 h⟩⟩⟩
 . rw [if_neg (by
     rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,_⟩;exact dS ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩)]
   refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_;rw [if_neg];rintro ⟨fe,⟨mT',rTL',rTR',cT0,cT1,_⟩,⟨mB',rBL',rBR',cB0,cB1,_⟩,⟨mL',rLT',rLB',_⟩,⟨mR',rRT',rRB',_⟩⟩;apply dS;have hd0:=bK cT0;have hd1:=bK cT1;have hd2:=bK cB1;have hd3:=bK cB0;have htc:dO mT mB mL mR sT sB sL sR=tc:=by unfold dO;rw [← hd0,← hd1,← hd2,← hd3];exact fe
   exact ⟨htc,mT',mB',mL',mR',rTL',rTR',rBL',rBR',rLT',rLB',rRT',rRB'⟩
open scoped Classical in
lemma fV (ad:ℕ) (gU:ar ad=true)
   (mT mB mL mR:List aD) (ac:ℕ) :
   gd ad (ax mT) (ax mB) (ax mL) (ax mR) ac=∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,if dJ ad mT mB mL mR sT sB sL sR ac then
         ((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)
       else 0:=by
 have cN:(ab ad 0 0=ab ad 0 1∨ab ad 0 0=ab ad 1 0)∧(ab ad 0 3=ab ad 0 2∨ab ad 0 3=ab ad 1 3)∧(ab ad 3 0=ab ad 3 1∨ab ad 3 0=ab ad 2 0)∧(ab ad 3 3=ab ad 3 2∨ab ad 3 3=ab ad 2 3):=by
   unfold ar at gU;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at gU;exact ⟨gU.1.1.1.1.1.1.1.1,gU.1.1.1.1.1.1.1.2,gU.1.1.1.1.1.1.2,gU.1.1.1.1.1.2⟩
 unfold gd;trans ((bk ad 1).map fun c=>∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,(if c.pos then (1:ℤ) else -1)*(((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*(let t0:=am sT;let t1:=ak sT
        let b1:=am sB;let b0:=ak sB
        let l0:=am sL;let l1:=ak sL
        let r1:=am sR;let r0:=ak sR
        if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
          let tc:=5-(t0+t1+l0+l1+c.cs00+ac)
          ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
            then cO i0*cO i1*cO i2*cO i3 else 0
        else 0))).sum
 . refine congrArg List.sum (List.map_congr_left fun c _=>?_)
   rw [fm,mul_sum];refine sum_congr rfl fun sT _=>?_;rw [mul_sum];refine sum_congr rfl fun sB _=>?_;rw [mul_sum];refine sum_congr rfl fun sL _=>?_;rw [mul_sum]
 rw [de];refine sum_congr rfl fun sT _=>?_;rw [de];refine sum_congr rfl fun sB _=>?_;rw [de];refine sum_congr rfl fun sL _=>?_;rw [de];refine sum_congr rfl fun sR _=>?_;have nY:=bi ad 0 0;have qh:=bi ad 1 0;have qs:=bi ad 2 0;have pZ:=bi ad 0 1;have qi:=bi ad 0 2
 have nm:∀ (F:cx->ℤ),((bk ad 1).map fun c=>(if c.pos then (1:ℤ) else -1)*(((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*F c)).sum=((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)*((bk ad 1).map fun c=>(if c.pos then (1:ℤ) else -1)*F c).sum:=fun F=>by
   rw [dZ,List.map_map];refine congrArg List.sum (List.map_congr_left fun c _=>?_);dsimp only [Function.comp_def];ring
 rw [nm]
 suffices hie:((bk ad 1).map fun c=>(if c.pos then (1:ℤ) else -1)*(let t0:=am sT;let t1:=ak sT
      let b1:=am sB;let b0:=ak sB
      let l0:=am sL;let l1:=ak sL
      let r1:=am sR;let r0:=ak sR
      if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
        let tc:=5-(t0+t1+l0+l1+c.cs00+ac)
        ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
          then cO i0*cO i1*cO i2*cO i3 else 0
      else 0)).sum=if dJ ad mT mB mL mR sT sB sL sR ac then 1 else 0 by
   rw [hie];split_ifs <;> ring
 set t0:=am sT;set t1:=ak sT
 set b1:=am sB;set b0:=ak sB
 set l0:=am sL;set l1:=ak sL
 set r1:=am sR;set r0:=ak sR
 let tcVal:=dO mT mB mL mR sT sB sL sR
 have mO:(t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+ao ad 0 0+ac≤ 5∧5-(t0+t1+l0+l1+ao ad 0 0+ac)≤ 3-ac∧t0+(Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 1 0))=b0+5∧t1+(Nat.sub (Nat.add 5 (ao ad 1 0)) (ao ad 2 0))=b1+5∧l0+(Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 0 1))=r0+5∧l1+(Nat.sub (Nat.add 5 (ao ad 0 1)) (ao ad 0 2))=r1+5∧b0+b1≤ 5∧r0+r1≤ 5)↔(t0+t1+l0+l1+ao ad 0 0+ac≤ 5∧5-(t0+t1+l0+l1+ao ad 0 0+ac)≤ 3-ac∧t0+ao ad 0 0=b0+ao ad 1 0∧t1+ao ad 1 0=b1+ao ad 2 0∧l0+ao ad 0 0=r0+ao ad 0 1∧l1+ao ad 0 1=r1+ao ad 0 2):=by
   simp only [aF,bm];omega
 unfold bk;dsimp only;simp only [List.map_flatMap,List.map_map,Function.comp_def];have aU:∀ r c,ab ad r c≤ 1:=fun r c=>db ad r c;have gW:∀ (c11 c01 c10:ℕ) (x:Bool × ℕ × ℕ),(c00_ok:c01=c10∨True)->x∈(if (Nat.beq c11 1&&Nat.beq c01 0&&Nat.beq c10 0)=true then
       [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)])->x.2.1≤ 1∧x.2.2≤ 1∧(x.2.1=1->c11=1∧c01=0∧c10=0)∧(x.2.2=1->c11=1∧c01=0∧c10=0):=by
   intro c11 c01 c10 ⟨sg,r1,r2⟩ _ hx;split_ifs at hx with h
   . simp only [Bool.and_eq_true,Nat.beq_eq] at h
     simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hx;rcases hx with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp [h.1.1,h.1.2,h.2]
   . simp only [List.mem_singleton,Prod.mk.injEq] at hx
     rcases hx with ⟨_,rfl,rfl⟩;simp
 have dl:∀ (c00 c01 c10 c11 r1:ℕ),c00≤ 1->c01≤ 1->c10≤ 1->c11≤ 1->r1≤ 1->(c00=c01∨c00=c10)->(r1=1->c11=1∧c01=0∧c10=0)->bT (ai (cF c01 c11 (if (!Nat.beq c01 c00&&!Nat.beq c01 c11)=true then 1 else 0) r1))=(c01==1,c11==1,!((c01==1)==(c00==1))&&!((c01==1)==(c11==1)),r1==1):=by
   intro c00 c01 c10 c11 r1 h00 h01 kR er hr1 oW hr1_imp;rw [jI c01 c11 _ r1 h01 er (by split_ifs <;> omega) hr1
     (fun h=>by split_ifs at h with hn;exact fun heq=>by simp [heq] at hn)
     (fun h=>by
       obtain ⟨h1,h2,h3⟩:=hr1_imp h;refine ⟨h2,h1,?_⟩;have hc00':c00=0:=by omega
       simp [h1,h2,hc00'])]
   rw [jP c01 c00 c11 h01 h00 er]
 have la:=ij mT mB mL mR sT sB sL sR
 set c00:=ab ad 0 0==1;set c01:=ab ad 0 1==1
 set c02:=ab ad 0 2==1;set c03:=ab ad 0 3==1
 set c10:=ab ad 1 0==1;set c11:=ab ad 1 1==1
 set c12:=ab ad 1 2==1;set c13:=ab ad 1 3==1
 set c20:=ab ad 2 0==1;set c21:=ab ad 2 1==1
 set c22:=ab ad 2 2==1;set c23:=ab ad 2 3==1
 set c30:=ab ad 3 0==1;set c31:=ab ad 3 1==1
 set c32:=ab ad 3 2==1;set c33:=ab ad 3 3==1
 set Pbase:Prop:=t0+t1+l0+l1+ao ad 0 0+ac+dO mT mB mL mR sT sB sL sR=5∧dO mT mB mL mR sT sB sL sR≤ 3-ac∧t0+ao ad 0 0=b0+ao ad 1 0∧t1+ao ad 1 0=b1+ao ad 2 0∧l0+ao ad 0 0=r0+ao ad 0 1∧l1+ao ad 0 1=r1+ao ad 0 2∧aQ c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) mT sT∧aQ c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) mB sB∧aQ c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) mL sL∧aQ c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) mR sR∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cp _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cp _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cp _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cp _⟩).2.2=true)
 set oTL:=if (Nat.beq (ab ad 1 1) 1&&Nat.beq (ab ad 0 1) 0&&Nat.beq (ab ad 1 0) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oTR:=if (Nat.beq (ab ad 1 2) 1&&Nat.beq (ab ad 0 2) 0&&Nat.beq (ab ad 1 3) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oBL:=if (Nat.beq (ab ad 2 1) 1&&Nat.beq (ab ad 3 1) 0&&Nat.beq (ab ad 2 0) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oBR:=if (Nat.beq (ab ad 2 2) 1&&Nat.beq (ab ad 3 2) 0&&Nat.beq (ab ad 2 3) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 let Fterm:(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->ℤ:=fun x1 x2 x3 x4=>
     let (s1,tL1,lT1):=x1;let (s2,tR1,rT1):=x2
        let (s3,bL1,lB1):=x3;let (s4,bR1,rB1):=x4
        let c:cx:=⟨da (da s1 s2) (da s3 s4),1,ao ad 0 0,Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 1 0),Nat.sub (Nat.add 5 (ao ad 1 0)) (ao ad 2 0),Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 0 1),Nat.sub (Nat.add 5 (ao ad 0 1)) (ao ad 0 2),cF (ab ad 0 1) (ab ad 1 1) (if (!Nat.beq (ab ad 0 1) (ab ad 0 0)&&!Nat.beq (ab ad 0 1) (ab ad 1 1))=true then 1 else 0) tL1,cF (ab ad 0 2) (ab ad 1 2) (if (!Nat.beq (ab ad 0 2) (ab ad 0 3)&&!Nat.beq (ab ad 0 2) (ab ad 1 2))=true then 1 else 0) tR1,cF (ab ad 3 1) (ab ad 2 1) (if (!Nat.beq (ab ad 3 1) (ab ad 3 0)&&!Nat.beq (ab ad 3 1) (ab ad 2 1))=true then 1 else 0) bL1,cF (ab ad 3 2) (ab ad 2 2) (if (!Nat.beq (ab ad 3 2) (ab ad 3 3)&&!Nat.beq (ab ad 3 2) (ab ad 2 2))=true then 1 else 0) bR1,cF (ab ad 1 0) (ab ad 1 1) (if (!Nat.beq (ab ad 1 0) (ab ad 0 0)&&!Nat.beq (ab ad 1 0) (ab ad 1 1))=true then 1 else 0) lT1,cF (ab ad 2 0) (ab ad 2 1) (if (!Nat.beq (ab ad 2 0) (ab ad 3 0)&&!Nat.beq (ab ad 2 0) (ab ad 2 1))=true then 1 else 0) lB1,cF (ab ad 1 3) (ab ad 1 2) (if (!Nat.beq (ab ad 1 3) (ab ad 0 3)&&!Nat.beq (ab ad 1 3) (ab ad 1 2))=true then 1 else 0) rT1,cF (ab ad 2 3) (ab ad 2 2) (if (!Nat.beq (ab ad 2 3) (ab ad 3 3)&&!Nat.beq (ab ad 2 3) (ab ad 2 2))=true then 1 else 0) rB1⟩
        (if c.pos then (1:ℤ) else -1)*if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
          ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=5-(t0+t1+l0+l1+c.cs00+ac)∧af (ai c.brTL) (ai c.brTR) (be i0) (be i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (be i3) (be i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bh i0) (bh i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bh i1) (bh i2) mR sR=true
            then cO i0*cO i1*cO i2*cO i3 else 0
        else 0
 rw [show _=(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>Fterm x1 x2 x3 x4).sum from rfl]
 by_cases hPb:Pbase
 . have mU:∀ x1∈oTL,∀ x2∈oTR,∀ x3∈oBL,∀ x4∈oBR,Fterm x1 x2 x3 x4=((if x1.1 then (1:ℤ) else -1)*if (x1.2.1=1->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x1.2.2=1->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x2.1 then (1:ℤ) else -1)*if (x2.2.1=1->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x2.2.2=1->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x3.1 then (1:ℤ) else -1)*if (x3.2.1=1->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x3.2.2=1->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)*((if x4.1 then (1:ℤ) else -1)*if (x4.2.1=1->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x4.2.2=1->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0):=by
     rintro ⟨s1,tL1,lT1⟩ hx1 ⟨s2,tR1,rT1⟩ hx2 ⟨s3,bL1,lB1⟩ hx3 ⟨s4,bR1,rB1⟩ hx4;have h1:=gW (ab ad 1 1) (ab ad 0 1) (ab ad 1 0) _ (Or.inr trivial) hx1;have h2:=gW (ab ad 1 2) (ab ad 0 2) (ab ad 1 3) _ (Or.inr trivial) hx2;have h3:=gW (ab ad 2 1) (ab ad 3 1) (ab ad 2 0) _ (Or.inr trivial) hx3;have h4:=gW (ab ad 2 2) (ab ad 3 2) (ab ad 2 3) _ (Or.inr trivial) hx4;dsimp only [Fterm];rw [if_pos (mO.mpr ⟨by omega,by omega,hPb.2.2.1,hPb.2.2.2.1,hPb.2.2.2.2.1,hPb.2.2.2.2.2.1⟩)];rw [la];rw [dl _ _ _ _ tL1 (aU 0 0) (aU 0 1) (aU 1 0) (aU 1 1) h1.1 cN.1 h1.2.2.1];rw [dl _ _ _ _ tR1 (aU 0 3) (aU 0 2) (aU 1 3) (aU 1 2) h2.1 cN.2.1 h2.2.2.1];rw [dl _ _ _ _ bL1 (aU 3 0) (aU 3 1) (aU 2 0) (aU 2 1) h3.1 cN.2.2.1 h3.2.2.1];rw [dl _ _ _ _ bR1 (aU 3 3) (aU 3 2) (aU 2 3) (aU 2 2) h4.1 cN.2.2.2 h4.2.2.1];rw [dl _ _ _ _ lT1 (aU 0 0) (aU 1 0) (aU 0 1) (aU 1 1) h1.2.1 cN.1.symm
       (fun h=>let ⟨a,b,c⟩:=h1.2.2.2 h;⟨a,c,b⟩)]
     rw [dl _ _ _ _ lB1 (aU 3 0) (aU 2 0) (aU 3 1) (aU 2 1) h3.2.1 cN.2.2.1.symm
       (fun h=>let ⟨a,b,c⟩:=h3.2.2.2 h;⟨a,c,b⟩)]
     rw [dl _ _ _ _ rT1 (aU 0 3) (aU 1 3) (aU 0 2) (aU 1 2) h2.2.1 cN.2.1.symm
       (fun h=>let ⟨a,b,c⟩:=h2.2.2.2 h;⟨a,c,b⟩)]
     rw [dl _ _ _ _ rB1 (aU 3 3) (aU 2 3) (aU 3 2) (aU 2 2) h4.2.1 cN.2.2.2.symm
       (fun h=>let ⟨a,b,c⟩:=h4.2.2.2 h;⟨a,c,b⟩)]
     dsimp only;rw [j0 s1 s2 s3 s4]
     have er:(tL1==1)=true->(ab ad 1 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h1.2.2.1 h).1]
     have ev:(tR1==1)=true->(ab ad 1 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h2.2.2.1 h).1]
     have j6:(bL1==1)=true->(ab ad 2 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h3.2.2.1 h).1]
     have jq:(bR1==1)=true->(ab ad 2 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h4.2.2.1 h).1]
     have h11':(lT1==1)=true->(ab ad 1 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h1.2.2.2 h).1]
     have h21':(lB1==1)=true->(ab ad 2 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h3.2.2.2 h).1]
     have h12':(rT1==1)=true->(ab ad 1 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h2.2.2.2 h).1]
     have h22':(rB1==1)=true->(ab ad 2 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h4.2.2.2 h).1]
     have lz:∀ (a1 a2 a3 a4 b1 b2 b3 b4:ℤ),(a1*b1)*(a2*b2)*(a3*b3)*(a4*b4)=(a1*a2*a3*a4)*(b1*b2*b3*b4):=by
       intros;ring
     rw [lz,jO]
     congr 1
     refine if_congr ?_ rfl rfl;constructor
     . rintro ⟨_,_,_,_,_,rTL,rTR,rBL,rBR,rLT,rLB,rRT,rRB,_⟩
       exact ⟨⟨fun e=>by have:=rTL (beq_iff_eq.mpr e);rwa [er (beq_iff_eq.mpr e)] at this,fun e=>by have:=rLT (beq_iff_eq.mpr e);rwa [h11' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rTR (beq_iff_eq.mpr e);rwa [ev (beq_iff_eq.mpr e)] at this,fun e=>by have:=rRT (beq_iff_eq.mpr e);rwa [h12' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rBL (beq_iff_eq.mpr e);rwa [j6 (beq_iff_eq.mpr e)] at this,fun e=>by have:=rLB (beq_iff_eq.mpr e);rwa [h21' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rBR (beq_iff_eq.mpr e);rwa [jq (beq_iff_eq.mpr e)] at this,fun e=>by have:=rRB (beq_iff_eq.mpr e);rwa [h22' (beq_iff_eq.mpr e)] at this⟩⟩
     . rintro ⟨hq1,hq2,hq3,hq4⟩
       exact ⟨by omega,hPb.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.2.1,fun h=>by rw [er h];exact hq1.1 (beq_iff_eq.mp h),fun h=>by rw [ev h];exact hq2.1 (beq_iff_eq.mp h),fun h=>by rw [j6 h];exact hq3.1 (beq_iff_eq.mp h),fun h=>by rw [jq h];exact hq4.1 (beq_iff_eq.mp h),fun h=>by rw [h11' h];exact hq1.2 (beq_iff_eq.mp h),fun h=>by rw [h21' h];exact hq3.2 (beq_iff_eq.mp h),fun h=>by rw [h12' h];exact hq2.2 (beq_iff_eq.mp h),fun h=>by rw [h22' h];exact hq4.2 (beq_iff_eq.mp h),hPb.2.2.2.2.2.2.2.2.2.2⟩
   have pa:(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>Fterm x1 x2 x3 x4)=(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>((if x1.1 then (1:ℤ) else -1)*if (x1.2.1=1->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x1.2.2=1->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x2.1 then (1:ℤ) else -1)*if (x2.2.1=1->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x2.2.2=1->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x3.1 then (1:ℤ) else -1)*if (x3.2.1=1->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x3.2.2=1->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)*((if x4.1 then (1:ℤ) else -1)*if (x4.2.1=1->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x4.2.2=1->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)):=by
     refine List.flatMap_congr fun x1 hx1=>List.flatMap_congr fun x2 hx2=>List.flatMap_congr fun x3 hx3=>List.map_congr_left fun x4 hx4=>mU x1 hx1 x2 hx2 x3 hx3 x4 hx4
   rw [pa,fU];rw [fp _ _ _ _ _ (aU 1 1) (aU 0 1) (aU 1 0)];rw [fp _ _ _ _ _ (aU 1 2) (aU 0 2) (aU 1 3)];rw [fp _ _ _ _ _ (aU 2 1) (aU 3 1) (aU 2 0)];rw [fp _ _ _ _ _ (aU 2 2) (aU 3 2) (aU 2 3)]
   have he1:(ab ad 1 1=1->ab ad 0 1=1∨ab ad 1 0=1∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true)↔(c11=true->c01=true∨c10=true∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true):=by
     simp [c11,c01,c10,beq_iff_eq]
   have he2:(ab ad 1 2=1->ab ad 0 2=1∨ab ad 1 3=1∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true)↔(c12=true->c02=true∨c13=true∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true):=by
     simp [c12,c02,c13,beq_iff_eq]
   have he3:(ab ad 2 1=1->ab ad 3 1=1∨ab ad 2 0=1∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true)↔(c21=true->c31=true∨c20=true∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true):=by
     simp [c21,c31,c20,beq_iff_eq]
   have he4:(ab ad 2 2=1->ab ad 3 2=1∨ab ad 2 3=1∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true)↔(c22=true->c32=true∨c23=true∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true):=by
     simp [c22,c32,c23,beq_iff_eq]
   simp only [he1,he2,he3,he4];unfold dJ;simp only [gU,true_and];rw [jO];refine if_congr ?_ rfl rfl;exact ⟨fun ⟨h1,h2,h3,h4⟩=>⟨hPb.1,hPb.2.1,hPb.2.2.1,hPb.2.2.2.1,hPb.2.2.2.2.1,hPb.2.2.2.2.2.1,hPb.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.2.1,h1,h2,h3,h4,hPb.2.2.2.2.2.2.2.2.2.2⟩,fun ⟨_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩=>⟨h1,h2,h3,h4⟩⟩
 ·
   have nx:¬ dJ ad mT mB mL mR sT sB sL sR ac:=by
     intro h;apply hPb;unfold dJ at h;rcases h with ⟨_,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,_,_,_,_,rest⟩;exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,rest⟩
   rw [if_neg nx]
   have jR:∀ x1∈oTL,∀ x2∈oTR,∀ x3∈oBL,∀ x4∈oBR,Fterm x1 x2 x3 x4=0:=by
     rintro ⟨s1,tL1,lT1⟩ hx1 ⟨s2,tR1,rT1⟩ hx2 ⟨s3,bL1,lB1⟩ hx3 ⟨s4,bR1,rB1⟩ hx4;have h1:=gW (ab ad 1 1) (ab ad 0 1) (ab ad 1 0) _ (Or.inr trivial) hx1;have h2:=gW (ab ad 1 2) (ab ad 0 2) (ab ad 1 3) _ (Or.inr trivial) hx2;have h3:=gW (ab ad 2 1) (ab ad 3 1) (ab ad 2 0) _ (Or.inr trivial) hx3;have h4:=gW (ab ad 2 2) (ab ad 3 2) (ab ad 2 3) _ (Or.inr trivial) hx4;dsimp only [Fterm]
     by_cases ha:t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+ao ad 0 0+ac≤ 5∧5-(t0+t1+l0+l1+ao ad 0 0+ac)≤ 3-ac∧t0+Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 1 0)=b0+5∧t1+Nat.sub (Nat.add 5 (ao ad 1 0)) (ao ad 2 0)=b1+5∧l0+Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 0 1)=r0+5∧l1+Nat.sub (Nat.add 5 (ao ad 0 1)) (ao ad 0 2)=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
     . rw [if_pos ha,la]
       rw [dl _ _ _ _ tL1 (aU 0 0) (aU 0 1) (aU 1 0) (aU 1 1) h1.1 cN.1 h1.2.2.1];rw [dl _ _ _ _ tR1 (aU 0 3) (aU 0 2) (aU 1 3) (aU 1 2) h2.1 cN.2.1 h2.2.2.1];rw [dl _ _ _ _ bL1 (aU 3 0) (aU 3 1) (aU 2 0) (aU 2 1) h3.1 cN.2.2.1 h3.2.2.1];rw [dl _ _ _ _ bR1 (aU 3 3) (aU 3 2) (aU 2 3) (aU 2 2) h4.1 cN.2.2.2 h4.2.2.1];rw [dl _ _ _ _ lT1 (aU 0 0) (aU 1 0) (aU 0 1) (aU 1 1) h1.2.1 cN.1.symm
         (fun h=>let ⟨a,b,c⟩:=h1.2.2.2 h;⟨a,c,b⟩)]
       rw [dl _ _ _ _ lB1 (aU 3 0) (aU 2 0) (aU 3 1) (aU 2 1) h3.2.1 cN.2.2.1.symm
         (fun h=>let ⟨a,b,c⟩:=h3.2.2.2 h;⟨a,c,b⟩)]
       rw [dl _ _ _ _ rT1 (aU 0 3) (aU 1 3) (aU 0 2) (aU 1 2) h2.2.1 cN.2.1.symm
         (fun h=>let ⟨a,b,c⟩:=h2.2.2.2 h;⟨a,c,b⟩)]
       rw [dl _ _ _ _ rB1 (aU 3 3) (aU 2 3) (aU 3 2) (aU 2 2) h4.2.1 cN.2.2.2.symm
         (fun h=>let ⟨a,b,c⟩:=h4.2.2.2 h;⟨a,c,b⟩)]
       dsimp only;have nS:(if dO mT mB mL mR sT sB sL sR=5-(t0+t1+l0+l1+ao ad 0 0+ac)∧aQ (ab ad 0 1==1) (ab ad 1 1==1)
             (!(ab ad 0 1==1)==(ab ad 0 0==1)&&!(ab ad 0 1==1)==(ab ad 1 1==1))
             (ab ad 0 2==1) (ab ad 1 2==1)
             (!(ab ad 0 2==1)==(ab ad 0 3==1)&&!(ab ad 0 2==1)==(ab ad 1 2==1)) mT sT∧aQ (ab ad 3 1==1) (ab ad 2 1==1)
             (!(ab ad 3 1==1)==(ab ad 3 0==1)&&!(ab ad 3 1==1)==(ab ad 2 1==1))
             (ab ad 3 2==1) (ab ad 2 2==1)
             (!(ab ad 3 2==1)==(ab ad 3 3==1)&&!(ab ad 3 2==1)==(ab ad 2 2==1)) mB sB∧aQ (ab ad 1 0==1) (ab ad 1 1==1)
             (!(ab ad 1 0==1)==(ab ad 0 0==1)&&!(ab ad 1 0==1)==(ab ad 1 1==1))
             (ab ad 2 0==1) (ab ad 2 1==1)
             (!(ab ad 2 0==1)==(ab ad 3 0==1)&&!(ab ad 2 0==1)==(ab ad 2 1==1)) mL sL∧aQ (ab ad 1 3==1) (ab ad 1 2==1)
             (!(ab ad 1 3==1)==(ab ad 0 3==1)&&!(ab ad 1 3==1)==(ab ad 1 2==1))
             (ab ad 2 3==1) (ab ad 2 2==1)
             (!(ab ad 2 3==1)==(ab ad 3 3==1)&&!(ab ad 2 3==1)==(ab ad 2 2==1)) mR sR∧((tL1==1)=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ad 1 1==1))∧((tR1==1)=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=(ab ad 1 2==1))∧((bL1==1)=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ad 2 1==1))∧((bR1==1)=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=(ab ad 2 2==1))∧((lT1==1)=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ad 1 1==1))∧((lB1==1)=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=(ab ad 2 1==1))∧((rT1==1)=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ad 1 2==1))∧((rB1==1)=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=(ab ad 2 2==1))∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cp _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cp _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cp _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cp _⟩).2.2=true)
           then (1:ℤ) else 0)=0:=by
         rw [if_neg];rintro ⟨htc',mT',mB',mL',mR',_,_,_,_,_,_,_,_,rest⟩;apply hPb;have ha':=mO.mp ha;exact ⟨by omega,by omega,ha'.2.2.1,ha'.2.2.2.1,ha'.2.2.2.2.1,ha'.2.2.2.2.2,mT',mB',mL',mR',rest⟩
       rw [nS,mul_zero]
     . rw [if_neg ha,mul_zero]
   have pj:∀ (L:List ℤ),(∀ x∈L,x=0)->L.sum=0:=by
     intro L hL;induction L with | nil=>rfl | cons a l ih=>simp [hL a (by simp),ih fun x hx=>hL x (by simp [hx])]
   apply pj;intro z hz;simp only [List.mem_flatMap,List.mem_map] at hz;rcases hz with ⟨x1,hx1,x2,hx2,x3,hx3,x4,hx4,rfl⟩;exact jR x1 hx1 x2 hx2 x3 hx3 x4 hx4
open scoped Classical in
lemma eC
   (hcm:(List.range 65536).filter ar=aV)
   (mT mB mL mR:List aD) (ac:ℕ) :
   bG (ax mT) (ax mB) (ax mL) (ax mR) ac=∑ ad∈range 65536,∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,if dJ ad mT mB mL mR sT sB sL sR ac then
         ((au mT sT*au mB sB*au mL sL*au mR sR:ℕ):ℤ)
       else 0:=by
 unfold bG;rw [← hcm]
 have np:∀ (l:List ℕ) (f:ℕ->ℤ),((l.filter ar).map f).sum=(l.map fun m=>if ar m=true then f m else 0).sum:=by
   intro l f;induction l with
   | nil=>simp
   | cons a l ih=>
       simp only [List.filter_cons,List.map_cons,List.sum_cons]
       cases ar a <;> simp [ih]
 rw [np]
 have oa:∀ (n:ℕ) (f:ℕ->ℤ),((List.range n).map f).sum=∑ m∈range n,f m:=by
   intro n f;induction n with
   | zero=>simp
   | succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp
 rw [oa];refine sum_congr rfl fun ad _=>?_
 by_cases hv:ar ad=true
 . rw [if_pos hv,fV ad hv mT mB mL mR ac]
 . rw [if_neg hv];symm
   refine sum_eq_zero fun sT _=>sum_eq_zero fun sB _=>sum_eq_zero fun sL _=>sum_eq_zero fun sR _=>?_;rw [if_neg];intro h;exact hv h.1
def ae {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   Fin a->Bool × Bool × Bool:=fun i=>s (Fin.cast h i)
lemma je {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   am (ae h s)=am s:=by
 unfold am ae;exact Fintype.sum_equiv (finCongr h) _ _ (fun _=>rfl)
lemma jf {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   ak (ae h s)=ak s:=by
 unfold ak ae;exact Fintype.sum_equiv (finCongr h) _ _ (fun _=>rfl)
def ag (m:ℕ) (i:Fin 4):Fin (m+4):=match i.val with
 | 0=>⟨0,by omega⟩
 | 1=>⟨1,by omega⟩
 | 2=>⟨m+2,bS m⟩
 | _=>⟨m+3,Nat.lt_succ_self _⟩
def al {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):ℕ:=fq fun r c=>if hr:r< 4 then if hc:c< 4 then (g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat else 0 else 0
lemma hU {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):al g< 65536:=by
 unfold al fq;dsimp only;have hb:∀ (r c:ℕ),(if hr:r< 4 then if hc:c< 4 then
     (g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat else 0 else 0)≤ 1:=by
   intro r c;split_ifs
   . cases g _ _ <;> decide
   . omega
   . omega
 have:=hb 0 0;have:=hb 0 1;have:=hb 0 2;have:=hb 0 3;have:=hb 1 0;have:=hb 1 1;have:=hb 1 2;have:=hb 1 3;have:=hb 2 0;have:=hb 2 1;have:=hb 2 2;have:=hb 2 3;have:=hb 3 0;have:=hb 3 1;have:=hb 3 2;have:=hb 3 3;omega
lemma dT {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   ab (al g) r c=(g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat:=by
 unfold al;rw [fR _ hr hc]
 . simp [hr,hc]
 . intro r' hr' c' hc';simp only [hr',hc',↓reduceDIte];cases g _ _ <;> decide
lemma ay {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   (ab (al g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=by
 rw [dT g hr hc]
 cases g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩) <;> rfl
lemma gg {ad:ℕ} (hm:ad< 65536) :
   fq (fun r c=>ab ad r c)=ad:=by
 unfold fq ab mg;simp only [aF,cV,ik,il];omega
def bj {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun j=>(g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+2,by omega⟩,g ⟨1,bY _⟩ ⟨j.val+2,by omega⟩,g ⟨2,aG _⟩ ⟨j.val+2,by omega⟩)
def bn {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun j=>(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val+2,by omega⟩,g ⟨m+2,bS m⟩ ⟨j.val+2,by omega⟩,g ⟨m+1,aX m⟩ ⟨j.val+2,by omega⟩)
def bq {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun i=>(g ⟨i.val+2,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩,g ⟨i.val+2,by omega⟩ ⟨1,bY _⟩,g ⟨i.val+2,by omega⟩ ⟨2,aG _⟩)
def bx {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun i=>(g ⟨i.val+2,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩,g ⟨i.val+2,by omega⟩ ⟨m+2,bS m⟩,g ⟨i.val+2,by omega⟩ ⟨m+1,aX m⟩)
def aK {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Finset (ℕ × ℕ):=(range (m-2) ×ˢ range (m-2)).filter fun p=>if h:p.1+3< m+4∧p.2+3< m+4 then g ⟨p.1+3,h.1⟩ ⟨p.2+3,h.2⟩=true else False
lemma bc {m:ℕ} {g:Fin (m+4)->Fin (m+4)->Bool} {p:ℕ × ℕ} :
   p∈aK g↔p.1< m-2∧p.2< m-2∧∃ (h1:p.1+3< m+4) (h2:p.2+3< m+4),g ⟨p.1+3,h1⟩ ⟨p.2+3,h2⟩=true:=by
 unfold aK;simp only [mem_filter,mem_product,mem_range];constructor
 . rintro ⟨⟨h1,h2⟩,hg⟩
   have hlt:p.1+3< m+4∧p.2+3< m+4:=by omega
   rw [dif_pos hlt] at hg;exact ⟨h1,h2,hlt.1,hlt.2,hg⟩
 . rintro ⟨h1,h2,hlt1,hlt2,hg⟩
   exact ⟨⟨h1,h2⟩,by rw [dif_pos ⟨hlt1,hlt2⟩];exact hg⟩
def eO {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool):ℕ:=(g ⟨2,aG _⟩ ⟨2,aG _⟩).toNat+(g ⟨2,aG _⟩ ⟨m+1,aX m⟩).toNat+(g ⟨m+1,aX m⟩ ⟨m+1,aX m⟩).toNat+(g ⟨m+1,aX m⟩ ⟨2,aG _⟩).toNat+(∑ k:Fin (m-2),(g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩).toNat)+(∑ k:Fin (m-2),(g ⟨m+1,aX m⟩ ⟨k.val+3,by omega⟩).toNat)+(∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩).toNat)+(∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨m+1,aX m⟩).toNat)
def bw (m:ℕ) (hm:2≤ m) (ad:ℕ)
   (sT sB sL sR:Fin m->Bool × Bool × Bool) (S:Finset (ℕ × ℕ)) :
   Fin (m+4)->Fin (m+4)->Bool:=fun r c=>if hr0:r.val=0 then
   if hc0:c.val=0 then ab ad 0 0==1
   else if hc1:c.val=1 then ab ad 0 1==1
   else if hc2:c.val=m+2 then ab ad 0 2==1
   else if hc3:c.val=m+3 then ab ad 0 3==1
   else (sT ⟨c.val-2,by omega⟩).1
 else if hr1:r.val=1 then
   if hc0:c.val=0 then ab ad 1 0==1
   else if hc1:c.val=1 then ab ad 1 1==1
   else if hc2:c.val=m+2 then ab ad 1 2==1
   else if hc3:c.val=m+3 then ab ad 1 3==1
   else (sT ⟨c.val-2,by omega⟩).2.1
 else if hr2:r.val=m+2 then
   if hc0:c.val=0 then ab ad 2 0==1
   else if hc1:c.val=1 then ab ad 2 1==1
   else if hc2:c.val=m+2 then ab ad 2 2==1
   else if hc3:c.val=m+3 then ab ad 2 3==1
   else (sB ⟨c.val-2,by omega⟩).2.1
 else if hr3:r.val=m+3 then
   if hc0:c.val=0 then ab ad 3 0==1
   else if hc1:c.val=1 then ab ad 3 1==1
   else if hc2:c.val=m+2 then ab ad 3 2==1
   else if hc3:c.val=m+3 then ab ad 3 3==1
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
lemma g4 {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   bw m hm (al g) (bj g) (bn g) (bq g) (bx g) (aK g)=g:=by
 funext r c;unfold bw bj bn bq bx;have hrlt:=r.isLt;have hclt:=c.isLt
 by_cases hr0:r.val=0
 . rw [dif_pos hr0]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr0])) (Fin.ext (by simp [ag,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr0])) (Fin.ext (by simp [ag,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr0])) (Fin.ext (by simp [ag,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr0])) (Fin.ext (by simp [ag,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr0];by_cases hr1:r.val=1
 . rw [dif_pos hr1]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr1])) (Fin.ext (by simp [ag,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr1])) (Fin.ext (by simp [ag,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr1])) (Fin.ext (by simp [ag,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr1])) (Fin.ext (by simp [ag,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext hr1.symm) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr1];by_cases hr2:r.val=m+2
 . rw [dif_pos hr2]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr2])) (Fin.ext (by simp [ag,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr2])) (Fin.ext (by simp [ag,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr2])) (Fin.ext (by simp [ag,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr2])) (Fin.ext (by simp [ag,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr2];by_cases hr3:r.val=m+3
 . rw [dif_pos hr3]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr3])) (Fin.ext (by simp [ag,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr3])) (Fin.ext (by simp [ag,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr3])) (Fin.ext (by simp [ag,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,ay g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr3])) (Fin.ext (by simp [ag,hc3]))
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
 . rw [hg,decide_eq_true_iff,bc]
   refine ⟨by omega,by omega,by omega,by omega,?_⟩
   convert hg using 2 <;> (ext;dsimp;omega)
 . have hgf:g r c=false:=by cases h:g r c <;> simp_all
   rw [hgf,decide_eq_false_iff_not,bc];rintro ⟨_,_,_,_,hgt⟩
   have:g r c=true:=by convert hgt using 2 <;> (ext;dsimp;omega)
   rw [hgf] at this;cases this
lemma cX {m:ℕ} (hm:2≤ m) {ad:ℕ} (o9:ad< 65536)
   (sT sB sL sR:Fin m->Bool × Bool × Bool) (S:Finset (ℕ × ℕ))
   (hS:∀ p∈S,p.1< m-2∧p.2< m-2)
   (hTL:(sT ⟨0,by omega⟩).2.2=(sL ⟨0,by omega⟩).2.2)
   (hTR:(sT ⟨m-1,by omega⟩).2.2=(sR ⟨0,by omega⟩).2.2)
   (hBR:(sB ⟨m-1,by omega⟩).2.2=(sR ⟨m-1,by omega⟩).2.2)
   (hBL:(sB ⟨0,by omega⟩).2.2=(sL ⟨m-1,by omega⟩).2.2) :
   let g:=bw m hm ad sT sB sL sR S
   al g=ad∧bj g=sT∧bn g=sB∧bq g=sL∧bx g=sR∧aK g=S:=by
 intro g
 have ed:∀ r< 4,∀ c< 4,ab (al g) r c=ab ad r c:=by
   intro r hr c hc;rw [dT g hr hc];have hle:=db ad r c
   have pU:g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)=(ab ad r c==1):=by
     have jV:∀ (a:ℕ) (c':Fin 4)
         (f:(ag m c').val≠0->(ag m c').val≠1->(ag m c').val≠m+2->(ag m c').val≠m+3->Bool),(if hc0:(ag m c').val=0 then ab ad a 0==1
          else if hc1:(ag m c').val=1 then ab ad a 1==1
          else if hc2:(ag m c').val=m+2 then ab ad a 2==1
          else if hc3:(ag m c').val=m+3 then ab ad a 3==1
          else f hc0 hc1 hc2 hc3)=(ab ad a c'.val==1):=by
       intro a c' f;rcases c' with ⟨cv,hcv⟩
       interval_cases cv
       . rw [dif_pos (by rfl)]
       . rw [dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
       . rw [dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
       . rw [dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
     dsimp only [g,bw]
     interval_cases r
     . rw [dif_pos (by rfl)];exact jV 0 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [ag];omega),dif_pos (by rfl)];exact jV 1 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
       exact jV 2 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
       exact jV 3 ⟨c,hc⟩ (fun _ _ _ _=>_)
   rw [pU];interval_cases (ab ad r c) <;> rfl
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 . rw [← gg (hU g),← gg o9]
   unfold fq;simp only [ed 0 (by omega) 0 (by omega),ed 0 (by omega) 1 (by omega),ed 0 (by omega) 2 (by omega),ed 0 (by omega) 3 (by omega),ed 1 (by omega) 0 (by omega),ed 1 (by omega) 1 (by omega),ed 1 (by omega) 2 (by omega),ed 1 (by omega) 3 (by omega),ed 2 (by omega) 0 (by omega),ed 2 (by omega) 1 (by omega),ed 2 (by omega) 2 (by omega),ed 2 (by omega) 3 (by omega),ed 3 (by omega) 0 (by omega),ed 3 (by omega) 1 (by omega),ed 3 (by omega) 2 (by omega),ed 3 (by omega) 3 (by omega)]
 . funext j;have hj:=j.isLt
   ext
   . dsimp only [bj,g,bw]
     rw [dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bj,g,bw]
     rw [dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bj,g,bw]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
 . funext j;have hj:=j.isLt
   ext
   . dsimp only [bn,g,bw]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bn,g,bw]
     rw [dif_neg (by omega),dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bn,g,bw]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
 . funext i;have hi:=i.isLt
   ext
   . dsimp only [bq,g,bw]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bq,g,bw]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bq,g,bw]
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
   . dsimp only [bx,g,bw]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bx,g,bw]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bx,g,bw]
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
   rw [bc];constructor
   . rintro ⟨hr,hc,h1,h2,hg⟩
     dsimp only [g,bw] at hg;rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)] at hg;simp only [decide_eq_true_iff,Nat.add_sub_cancel] at hg;exact hg
   . intro k8
     have ⟨hr,hc⟩:=hS (r,c) k8;refine ⟨hr,hc,by omega,by omega,?_⟩;dsimp only [g,bw];rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)];simp [k8]
lemma ft {m:ℕ} (f:Fin (m+4)->ℕ) :
   (∑ i:Fin (m+4),f i)=f ⟨0,by omega⟩+f ⟨1,by omega⟩+f ⟨m+2,bS m⟩+f ⟨m+3,Nat.lt_succ_self _⟩+∑ j:Fin m,f ⟨j.val+2,by omega⟩:=by
 have h1:(univ:Finset (Fin (m+4)))=insert ⟨0,by omega⟩ (insert ⟨1,by omega⟩ (insert ⟨m+2,bS m⟩ (insert ⟨m+3,Nat.lt_succ_self _⟩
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
lemma ju {m:ℕ} (hm:2≤ m) (f:Fin m->ℕ) :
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
lemma fx {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   bQ g=∑ i:Fin m,∑ j:Fin m,(g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat:=by
 unfold bQ jp
 have h1:(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧g p.1 p.2=true)).card=∑ p:Fin (m+4) × Fin (m+4),if 2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2 then (g p.1 p.2).toNat else 0:=by
   rw [card_filter];refine sum_congr rfl fun p _=>?_
   by_cases h:2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2
   . cases g p.1 p.2 <;> simp [h]
   . rw [if_neg h,if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)]
 rw [h1,Fintype.sum_prod_type];rw [ft];have h0f:∀ j:Fin (m+4),(if 2≤ (0:ℕ)∧0< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨0,Nat.zero_lt_succ _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h1f:∀ j:Fin (m+4),(if 2≤ (1:ℕ)∧1< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨1,bY _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h2f:∀ j:Fin (m+4),(if 2≤ m+2∧m+2< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨m+2,bS m⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h3f:∀ j:Fin (m+4),(if 2≤ m+3∧m+3< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨m+3,Nat.lt_succ_self _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);simp only [h0f,h1f,h2f,h3f,sum_const_zero,zero_add];refine sum_congr rfl fun i _=>?_;rw [ft];have hi:=i.isLt;rw [if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega)];simp only [zero_add];refine sum_congr rfl fun j _=>?_;have hj:=j.isLt;rw [if_pos (by omega)]
lemma cZ {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   bQ g=eO hm g+(aK g).card:=by
 rw [fx,ju hm]
 simp_rw [ju hm]
 have kN:(aK g).card=∑ r:Fin (m-2),∑ c:Fin (m-2),(g ⟨r.val+3,by omega⟩ ⟨c.val+3,by omega⟩).toNat:=by
   unfold aK
   have fQ:((range (m-2) ×ˢ range (m-2)).filter fun p=>if h:p.1+3< m+4∧p.2+3< m+4 then g ⟨p.1+3,h.1⟩ ⟨p.2+3,h.2⟩=true else False).card=(univ.filter fun p:Fin (m-2) × Fin (m-2)=>g ⟨p.1.val+3,by omega⟩ ⟨p.2.val+3,by omega⟩=true).card:=by
     refine card_bij (fun p hp=>⟨⟨p.1,(mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1)⟩,⟨p.2,(mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2)⟩⟩) ?_ ?_ ?_
     . intro p hp
       have h1:=(mem_filter.mp hp).1;have h2:=(mem_filter.mp hp).2;simp only [mem_product,mem_range] at h1;have hlt:p.1+3< m+4∧p.2+3< m+4:=by omega
       rw [dif_pos hlt] at h2;simpa using h2
     . intro p1 _ p2 _ heq
       exact Prod.ext (congrArg Fin.val (Prod.mk.inj heq).1) (congrArg Fin.val (Prod.mk.inj heq).2)
     . intro q hq
       simp only [mem_filter,mem_univ,true_and] at hq;refine ⟨(q.1.val,q.2.val),?_,by ext <;> rfl⟩
       simp only [mem_filter,mem_product,mem_range];exact ⟨⟨q.1.isLt,q.2.isLt⟩,by rw [dif_pos (by omega)];exact hq⟩
   rw [fQ,card_filter,Fintype.sum_prod_type];refine sum_congr rfl fun r _=>sum_congr rfl fun c _=>?_
   cases g ⟨r.val+3,by omega⟩ ⟨c.val+3,by omega⟩ <;> rfl
 rw [kN];simp only [sum_add_distrib];have hm1:m-1+2=m+1:=by omega
 have h02:(⟨0+2,by omega⟩:Fin (m+4))=⟨2,aG _⟩:=rfl;have hm1':(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aX m⟩:=Fin.ext hm1;have hk:∀ k:Fin (m-2),(⟨k.val+1+2,by omega⟩:Fin (m+4))=⟨k.val+3,by omega⟩:=fun _=>rfl;simp only [h02,hm1',hk];unfold eO;omega
lemma i7 {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (a b:Fin 3) :
   (bs a b g).card=ao (al g) a.val b.val+(match a.val with
      | 0=>am (bj g)+ak (bj g)
      | 1=>ak (bj g)+ak (bn g)
      | _=>ak (bn g)+am (bn g))+(match b.val with
      | 0=>am (bq g)+ak (bq g)
      | 1=>ak (bq g)+ak (bx g)
      | _=>ak (bx g)+am (bx g))+bQ g:=by
 unfold bs;have h1:(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧g p.1 p.2=true)).card=∑ p:Fin (m+4) × Fin (m+4),if a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)
       then (g p.1 p.2).toNat else 0:=by
   rw [card_filter];refine sum_congr rfl fun p _=>?_
   by_cases h:a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)
   . cases g p.1 p.2 <;> simp [h]
   . rw [if_neg h,if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)]
 rw [h1,Fintype.sum_prod_type,ft]
 simp_rw [ft]
 simp only [sum_add_distrib];rw [fx];unfold ao am ak bj bn bq bx;simp only [aF];have hcg:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),ab (al g) r c=(g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat:=fun r hr c hc=>dT g hr hc;have qA:(∑ i:Fin m,∑ j:Fin m,if a.val≤ i.val+2∧i.val+2< a.val+(m+2)∧b.val≤ j.val+2∧j.val+2< b.val+(m+2)
     then (g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat else 0)=∑ i:Fin m,∑ j:Fin m,(g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat:=by
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_;have:=a.isLt;have:=b.isLt;have:=i.isLt;have:=j.isLt;rw [if_pos (by omega)]
 rw [qA]
 fin_cases a <;> fin_cases b <;> (
   dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two];simp only [hcg 0 (by omega) 0 (by omega),hcg 0 (by omega) 1 (by omega),hcg 0 (by omega) 2 (by omega),hcg 0 (by omega) 3 (by omega),hcg 1 (by omega) 0 (by omega),hcg 1 (by omega) 1 (by omega),hcg 1 (by omega) 2 (by omega),hcg 1 (by omega) 3 (by omega),hcg 2 (by omega) 0 (by omega),hcg 2 (by omega) 1 (by omega),hcg 2 (by omega) 2 (by omega),hcg 2 (by omega) 3 (by omega),hcg 3 (by omega) 0 (by omega),hcg 3 (by omega) 1 (by omega),hcg 3 (by omega) 2 (by omega),hcg 3 (by omega) 3 (by omega),ag];simp only [Nat.zero_add,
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
lemma d6 (a b c x:Bool) :
   ((!(a==b)&&!(a==c))=true->x=a)↔(a=b∨a=c∨a=x):=by
 revert a b c x;decide
lemma aE {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i j:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2)
   (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bU (i,j) q∧g q.1 q.2=v)↔g ⟨i.val-1,by omega⟩ j=v∨g ⟨i.val+1,by omega⟩ j=v∨g i ⟨j.val-1,by omega⟩=v∨g i ⟨j.val+1,by omega⟩=v:=by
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
lemma c8 {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (j:Fin (m+4)) (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bU (⟨0,by omega⟩,j) q∧g q.1 q.2=v)↔g ⟨1,bY _⟩ j=v∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val-1,by omega⟩=v∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+1,by omega⟩=v:=by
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
lemma c7 {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (j:Fin (m+4)) (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bU (⟨m+3,Nat.lt_succ_self _⟩,j) q∧g q.1 q.2=v)↔g ⟨m+2,bS m⟩ j=v∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val-1,by omega⟩=v∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val+1,by omega⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . right;right;have hq:qr=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hc:qc=⟨j.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hc] at hgv;exact hgv
   . right;left;have hq:qr=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hc:qc=⟨j.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hc] at hgv;exact hgv
   . exfalso;have:=qr.isLt;omega
   . left;have hq:qc=j:=h1.symm;have hr:qr=⟨m+2,bS m⟩:=Fin.ext (by dsimp only at h2 ⊢;omega)
     rw [hq,hr] at hgv;exact hgv
 . rintro (h | h | h)
   . exact ⟨(⟨m+2,bS m⟩,j),Or.inr ⟨rfl,Or.inr rfl⟩,h⟩
   . exact ⟨(⟨m+3,Nat.lt_succ_self _⟩,⟨j.val-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨m+3,Nat.lt_succ_self _⟩,⟨j.val+1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h⟩
lemma cU {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2) (v:Bool) :
   (∃ q,bU (i,⟨0,by omega⟩) q∧g q.1 q.2=v)↔g i ⟨1,by omega⟩=v∨g ⟨i.val-1,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩=v∨g ⟨i.val+1,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩=v:=by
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
lemma cD {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2) (v:Bool) :
   (∃ q,bU (i,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=v)↔g i ⟨m+2,bS m⟩=v∨g ⟨i.val-1,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩=v∨g ⟨i.val+1,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=i:=h1.symm;have hc:qc=⟨m+2,bS m⟩:=Fin.ext (by dsimp only at h2 ⊢;omega)
     rw [hq,hc] at hgv;exact hgv
   . right;right;have hq:qc=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hr:qr=⟨i.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hr] at hgv;exact hgv
   . right;left;have hq:qc=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hr:qr=⟨i.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hr] at hgv;exact hgv
 . rintro (h | h | h)
   . exact ⟨(i,⟨m+2,bS m⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h⟩
   . exact ⟨(⟨i.val-1,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨i.val+1,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h⟩
def bF {m:ℕ} (hm:2≤ m) (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool)
   (s:Fin m->Bool × Bool × Bool):Prop:=(reqL0=true->(s ⟨0,by omega⟩).1=pL0)∧(reqR0=true->(s ⟨m-1,by omega⟩).1=pR0)∧(∀ j:Fin m,
   let fH:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let k3:=if h:j.val+1=m then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fH∨(s j).1=k3)∧(∀ j:Fin m,(s j).2.1=true->
   let fG:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let k4:=if h:j.val+1=m then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fG=true∨k4=true∨(s j).2.2=true)
lemma gG {m:ℕ} (hm:2≤ m)
   (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool) (aa:List aD) (fY:aa.length+2=m)
   (s:Fin m->Bool × Bool × Bool) :
   aQ pL0 pL1 reqL0 pR0 pR1 reqR0 aa (ae fY s)↔bF hm pL0 pL1 reqL0 pR0 pR1 reqR0 s∧(∀ k:Fin aa.length,aJ (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
         (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2):=by
 unfold aQ bF ae;have lP:(⟨aa.length+1,by omega⟩:Fin (aa.length+2)).cast fY=⟨m-1,by omega⟩:=Fin.ext (by dsimp;omega);constructor
 . rintro ⟨hL,hR,h0,h1,hmd⟩
   refine ⟨⟨hL,by simpa [lP] using hR,fun j=>?_,fun j=>?_⟩,fun k=>?_⟩
   . have:=h0 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;have heq:(j.val+1=aa.length+2)↔(j.val+1=m):=by omega
     split_ifs at this ⊢ <;> first | exact this | omega
   . have:=h1 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
   . exact hmd k
 . rintro ⟨⟨hL,hR,h0,h1⟩,hmd⟩
   refine ⟨hL,by simpa [lP] using hR,fun j=>?_,fun j=>?_,fun k=>hmd k⟩
   . have:=h0 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
   . have:=h1 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
def ca {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool):Prop:=
 let ad:=al g
 let sT:=bj g;let sB:=bn g;let sL:=bq g;let sR:=bx g
 let c00:=ab ad 0 0==1;let c01:=ab ad 0 1==1
 let c02:=ab ad 0 2==1;let c03:=ab ad 0 3==1
 let c10:=ab ad 1 0==1;let c11:=ab ad 1 1==1
 let c12:=ab ad 1 2==1;let c13:=ab ad 1 3==1
 let c20:=ab ad 2 0==1;let c21:=ab ad 2 1==1
 let c22:=ab ad 2 2==1;let c23:=ab ad 2 3==1
 let c30:=ab ad 3 0==1;let c31:=ab ad 3 1==1
 let c32:=ab ad 3 2==1;let c33:=ab ad 3 3==1
 ar ad=true∧am sT+ak sT+am sL+ak sL+ao ad 0 0+bQ g=5∧am sT+ao ad 0 0=ak sB+ao ad 1 0∧ak sT+ao ad 1 0=am sB+ao ad 2 0∧am sL+ao ad 0 0=ak sR+ao ad 0 1∧ak sL+ao ad 0 1=am sR+ao ad 0 2∧bF hm c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) sT∧bF hm c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) sB∧bF hm c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) sL∧bF hm c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) sR∧(c11=true->c01=true∨c10=true∨(sT ⟨0,by omega⟩).2.1=true∨(sL ⟨0,by omega⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨m-1,by omega⟩).2.1=true∨(sR ⟨0,by omega⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,by omega⟩).2.1=true∨(sL ⟨m-1,by omega⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-1,by omega⟩).2.1=true)∧((sT ⟨0,by omega⟩).2.2=true->(sT ⟨0,by omega⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,by omega⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((sT ⟨m-1,by omega⟩).2.2=true->(sT ⟨m-1,by omega⟩).2.1=true∨(sT ⟨m-2,by omega⟩).2.2=true∨(sR ⟨0,by omega⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((sB ⟨m-1,by omega⟩).2.2=true->(sB ⟨m-1,by omega⟩).2.1=true∨(sB ⟨m-2,by omega⟩).2.2=true∨(sR ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-2,by omega⟩).2.2=true)∧((sB ⟨0,by omega⟩).2.2=true->(sB ⟨0,by omega⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨m-1,by omega⟩).2.1=true∨(sL ⟨m-2,by omega⟩).2.2=true)
lemma fk {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   aW g↔ao (al g) 1 1+ao (al g) 0 0=ao (al g) 1 0+ao (al g) 0 1∧ao (al g) 1 2+ao (al g) 0 0=ao (al g) 1 0+ao (al g) 0 2∧ao (al g) 2 1+ao (al g) 0 0=ao (al g) 2 0+ao (al g) 0 1∧ao (al g) 2 2+ao (al g) 0 0=ao (al g) 2 0+ao (al g) 0 2∧am (bj g)+ak (bj g)+am (bq g)+ak (bq g)+ao (al g) 0 0+bQ g=5∧am (bj g)+ao (al g) 0 0=ak (bn g)+ao (al g) 1 0∧ak (bj g)+ao (al g) 1 0=am (bn g)+ao (al g) 2 0∧am (bq g)+ao (al g) 0 0=ak (bx g)+ao (al g) 0 1∧ak (bq g)+ao (al g) 0 1=am (bx g)+ao (al g) 0 2:=by
 have fQ:=fun a b=>i7 hm g a b
 have nN:aW g↔∀ a b:Fin 3,(bs a b g).card=5:=by
   unfold aW bs;rfl
 rw [nN];constructor
 . intro h
   have h00:=h 0 0;rw [fQ 0 0] at h00;have h01:=h 0 1;rw [fQ 0 1] at h01;have h02:=h 0 2;rw [fQ 0 2] at h02;have kR:=h 1 0;rw [fQ 1 0] at kR;have er:=h 1 1;rw [fQ 1 1] at er;have ev:=h 1 2;rw [fQ 1 2] at ev;have h20:=h 2 0;rw [fQ 2 0] at h20;have j6:=h 2 1;rw [fQ 2 1] at j6;have jq:=h 2 2;rw [fQ 2 2] at jq;simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h00 h01 h02 kR er ev h20 j6 jq;omega
 . rintro ⟨e11,e12,e21,e22,e00,et0,et1,el0,el1⟩ a b
   rw [fQ a b];rcases a with ⟨av,ha⟩;rcases b with ⟨bv,hb⟩;interval_cases av <;> interval_cases bv <;> simp only <;> omega
lemma fK {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bU (⟨0,by omega⟩,⟨0,by omega⟩) q∧g q.1 q.2=g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩)↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨1,bY _⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨1,bY _⟩ ⟨0,Nat.zero_lt_succ _⟩):=by
 have gV:0< m+4:=by omega
 have fZ:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fb:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have iX:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=⟨0,gV⟩:=h1.symm;have hc:qc=⟨1,fZ⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
   . right;have hc:qc=⟨0,gV⟩:=h1.symm;have hq:qr=⟨1,fZ⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
 . rintro (h | h)
   . exact ⟨(⟨0,gV⟩,⟨1,fZ⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h.symm⟩
   . exact ⟨(⟨1,fZ⟩,⟨0,gV⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h.symm⟩
lemma fL {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bU (⟨0,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩)↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+2,bS m⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨1,bY _⟩ ⟨m+3,Nat.lt_succ_self _⟩):=by
 have gV:0< m+4:=by omega
 have fZ:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fb:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have iX:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=⟨0,gV⟩:=h1.symm;have hc:qc=⟨m+2,ei⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . right;have hc:qc=⟨m+3,fb⟩:=h1.symm;have hq:qr=⟨1,fZ⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
 . rintro (h | h)
   . exact ⟨(⟨0,gV⟩,⟨m+2,ei⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h.symm⟩
   . exact ⟨(⟨1,fZ⟩,⟨m+3,fb⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h.symm⟩
lemma fM {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bU (⟨m+3,Nat.lt_succ_self _⟩,⟨0,by omega⟩) q∧g q.1 q.2=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩)↔(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨1,bY _⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+2,bS m⟩ ⟨0,Nat.zero_lt_succ _⟩):=by
 have gV:0< m+4:=by omega
 have fZ:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fb:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have iX:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=⟨m+3,fb⟩:=h1.symm;have hc:qc=⟨1,fZ⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
   . exfalso;have:=qr.isLt;omega
   . right;have hc:qc=⟨0,gV⟩:=h1.symm;have hq:qr=⟨m+2,ei⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
 . rintro (h | h)
   . exact ⟨(⟨m+3,fb⟩,⟨1,fZ⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h.symm⟩
   . exact ⟨(⟨m+2,ei⟩,⟨0,gV⟩),Or.inr ⟨rfl,Or.inr rfl⟩,h.symm⟩
lemma fN {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bU (⟨m+3,Nat.lt_succ_self _⟩,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩)↔(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+2,bS m⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+2,bS m⟩ ⟨m+3,Nat.lt_succ_self _⟩):=by
 have gV:0< m+4:=by omega
 have fZ:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fb:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have iX:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=⟨m+3,fb⟩:=h1.symm;have hc:qc=⟨m+2,ei⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;have:=qr.isLt;omega
   . right;have hc:qc=⟨m+3,fb⟩:=h1.symm;have hq:qr=⟨m+2,ei⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
 . rintro (h | h)
   . exact ⟨(⟨m+3,fb⟩,⟨m+2,ei⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h.symm⟩
   . exact ⟨(⟨m+2,ei⟩,⟨m+3,fb⟩),Or.inr ⟨rfl,Or.inr rfl⟩,h.symm⟩
lemma dt {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   ar (al g)=true↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨1,bY _⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨1,bY _⟩ ⟨0,Nat.zero_lt_succ _⟩)∧(g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+2,bS m⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨1,bY _⟩ ⟨m+3,Nat.lt_succ_self _⟩)∧(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨1,bY _⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+2,bS m⟩ ⟨0,Nat.zero_lt_succ _⟩)∧(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+2,bS m⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+2,bS m⟩ ⟨m+3,Nat.lt_succ_self _⟩)∧ao (al g) 1 1+ao (al g) 0 0=ao (al g) 1 0+ao (al g) 0 1∧ao (al g) 1 2+ao (al g) 0 0=ao (al g) 1 0+ao (al g) 0 2∧ao (al g) 2 1+ao (al g) 0 0=ao (al g) 2 0+ao (al g) 0 1∧ao (al g) 2 2+ao (al g) 0 0=ao (al g) 2 0+ao (al g) 0 2:=by
 have hcg:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),ab (al g) r c=(g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat:=fun r hr c hc=>dT g hr hc;have ls:∀ a b:Bool,a.toNat=b.toNat↔a=b:=fun a b=>by cases a <;> cases b <;> decide
 unfold ar;have nY:ao (al g) 0 0≤ 5:=le_trans (bi _ 0 0) (by omega);simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,aF,hcg 0 (by omega) 0 (by omega),hcg 0 (by omega) 1 (by omega),hcg 0 (by omega) 2 (by omega),hcg 0 (by omega) 3 (by omega),hcg 1 (by omega) 0 (by omega),hcg 1 (by omega) 3 (by omega),hcg 2 (by omega) 0 (by omega),hcg 2 (by omega) 3 (by omega),hcg 3 (by omega) 0 (by omega),hcg 3 (by omega) 1 (by omega),hcg 3 (by omega) 2 (by omega),hcg 3 (by omega) 3 (by omega),ag,ls,nY,and_true];exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h1⟩,h2⟩=>⟨a,b,c,d,e,f,h1,h2⟩,fun ⟨a,b,c,d,e,f,h1,h2⟩=>⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h1⟩,h2⟩⟩
lemma hJ {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bg g) :
   let ad:=al g
   let c00:=ab ad 0 0==1;let c01:=ab ad 0 1==1;let c02:=ab ad 0 2==1;let c03:=ab ad 0 3==1
   let c11:=ab ad 1 1==1;let c12:=ab ad 1 2==1
   bF hm c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) (bj g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (al g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>ay g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bF bj;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),ag,d6];refine ⟨?_,?_,fun j=>?_,fun j hj=>?_⟩
 . have h:=(c8 g ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ah rfl (by dsimp only;try omega)))
   . exact Or.inr (Or.inr (h.symm.trans (ah rfl (by dsimp only;try omega))))
 . have h:=(c8 g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ah rfl (by dsimp only;try omega))))
   . exact Or.inl (h.symm.trans (ah rfl (by dsimp only;try omega)))
 . have h:=(c8 g ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have mz:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact h.symm.trans (ah rfl (by dsimp only;try omega))
     . rw [dif_neg h0];exact h.symm.trans (ah rfl (by dsimp only;try omega))
   . right;right;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ah rfl (by dsimp only;try omega))
     . rw [dif_neg h1];exact h.symm.trans (ah rfl (by dsimp only;try omega))
 . have h:=(aE g ⟨1,bY _⟩ ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hj];exact hN _)
   have mz:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans h)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans h)))
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact (ah rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h0];exact (ah rfl (by dsimp only;try omega)).trans h
   . right;right;left;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact (ah rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h1];exact (ah rfl (by dsimp only;try omega)).trans h
lemma hh {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bg g) :
   let ad:=al g
   let c21:=ab ad 2 1==1;let c22:=ab ad 2 2==1
   let c30:=ab ad 3 0==1;let c31:=ab ad 3 1==1;let c32:=ab ad 3 2==1;let c33:=ab ad 3 3==1
   bF hm c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) (bn g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (al g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>ay g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bF bn;simp only [hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),ag,d6];refine ⟨?_,?_,fun j=>?_,fun j hj=>?_⟩
 . have h:=(c7 g ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ah rfl (by dsimp only;try omega)))
   . exact Or.inr (Or.inr (h.symm.trans (ah rfl (by dsimp only;try omega))))
 . have h:=(c7 g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ah rfl (by dsimp only;try omega))))
   . exact Or.inl (h.symm.trans (ah rfl (by dsimp only;try omega)))
 . have h:=(c7 g ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have mz:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact h.symm.trans (ah rfl (by dsimp only;try omega))
     . rw [dif_neg h0];exact h.symm.trans (ah rfl (by dsimp only;try omega))
   . right;right;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ah rfl (by dsimp only;try omega))
     . rw [dif_neg h1];exact h.symm.trans (ah rfl (by dsimp only;try omega))
 . have h:=(aE g ⟨m+2,bS m⟩ ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hj];exact hN _)
   have mz:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans h)))
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans h)
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact (ah rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h0];exact (ah rfl (by dsimp only;try omega)).trans h
   . right;right;left;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact (ah rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h1];exact (ah rfl (by dsimp only;try omega)).trans h
lemma ho {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bg g) :
   let ad:=al g
   let c00:=ab ad 0 0==1;let c10:=ab ad 1 0==1;let c11:=ab ad 1 1==1
   let c20:=ab ad 2 0==1;let c21:=ab ad 2 1==1;let c30:=ab ad 3 0==1
   bF hm c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) (bq g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (al g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>ay g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bF bq;simp only [hcb 0 (by omega) 0 (by omega),hcb 1 (by omega) 0 (by omega),hcb 2 (by omega) 0 (by omega),hcb 3 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 2 (by omega) 1 (by omega),ag,d6];refine ⟨?_,?_,fun i=>?_,fun i hi=>?_⟩
 . have h:=(cU g ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ah (by dsimp only;try omega) rfl))
   . exact Or.inr (Or.inr (h.symm.trans (ah (by dsimp only;try omega) rfl)))
 . have h:=(cU g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ah (by dsimp only;try omega) rfl)))
   . exact Or.inl (h.symm.trans (ah (by dsimp only;try omega) rfl))
 . have h:=(cU g ⟨i.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have nq:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
     . rw [dif_neg h0];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
   . right;right;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
     . rw [dif_neg h1];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
 . have h:=(aE g ⟨i.val+2,by omega⟩ ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hi];exact hN _)
   have nq:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact (ah (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h0];exact (ah (by dsimp only;try omega) rfl).trans h
   . right;right;left;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact (ah (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h1];exact (ah (by dsimp only;try omega) rfl).trans h
   . exact Or.inl ((ah rfl (by dsimp only;try omega)).trans h)
   . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans h)))
lemma hy {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bg g) :
   let ad:=al g
   let c03:=ab ad 0 3==1;let c12:=ab ad 1 2==1;let c13:=ab ad 1 3==1
   let c22:=ab ad 2 2==1;let c23:=ab ad 2 3==1;let c33:=ab ad 3 3==1
   bF hm c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) (bx g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (al g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>ay g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bF bx;simp only [hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 3 (by omega),hcb 1 (by omega) 2 (by omega),hcb 2 (by omega) 2 (by omega),ag,d6];refine ⟨?_,?_,fun i=>?_,fun i hi=>?_⟩
 . have h:=(cD g ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ah (by dsimp only;try omega) rfl))
   . exact Or.inr (Or.inr (h.symm.trans (ah (by dsimp only;try omega) rfl)))
 . have h:=(cD g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ah (by dsimp only;try omega) rfl)))
   . exact Or.inl (h.symm.trans (ah (by dsimp only;try omega) rfl))
 . have h:=(cD g ⟨i.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have nq:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
     . rw [dif_neg h0];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
   . right;right;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
     . rw [dif_neg h1];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
 . have h:=(aE g ⟨i.val+2,by omega⟩ ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hi];exact hN _)
   have nq:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact (ah (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h0];exact (ah (by dsimp only;try omega) rfl).trans h
   . right;right;left;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact (ah (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h1];exact (ah (by dsimp only;try omega) rfl).trans h
   . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans h)))
   . exact Or.inl ((ah rfl (by dsimp only;try omega)).trans h)
lemma gS {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bg g) :
   let ad:=al g;let sT:=bj g;let sB:=bn g;let sL:=bq g;let sR:=bx g
   let c01:=ab ad 0 1==1;let c02:=ab ad 0 2==1;let c10:=ab ad 1 0==1;let c11:=ab ad 1 1==1
   let c12:=ab ad 1 2==1;let c13:=ab ad 1 3==1;let c20:=ab ad 2 0==1;let c21:=ab ad 2 1==1
   let c22:=ab ad 2 2==1;let c23:=ab ad 2 3==1;let c31:=ab ad 3 1==1;let c32:=ab ad 3 2==1
   (c11=true->c01=true∨c10=true∨(sT ⟨0,by omega⟩).2.1=true∨(sL ⟨0,by omega⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨m-1,by omega⟩).2.1=true∨(sR ⟨0,by omega⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,by omega⟩).2.1=true∨(sL ⟨m-1,by omega⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-1,by omega⟩).2.1=true)∧((sT ⟨0,by omega⟩).2.2=true->(sT ⟨0,by omega⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,by omega⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((sT ⟨m-1,by omega⟩).2.2=true->(sT ⟨m-1,by omega⟩).2.1=true∨(sT ⟨m-2,by omega⟩).2.2=true∨(sR ⟨0,by omega⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((sB ⟨m-1,by omega⟩).2.2=true->(sB ⟨m-1,by omega⟩).2.1=true∨(sB ⟨m-2,by omega⟩).2.2=true∨(sR ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-2,by omega⟩).2.2=true)∧((sB ⟨0,by omega⟩).2.2=true->(sB ⟨0,by omega⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨m-1,by omega⟩).2.1=true∨(sL ⟨m-2,by omega⟩).2.2=true):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (al g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>ay g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·
   intro h;simp only [hcb 1 (by omega) 1 (by omega),hcb 0 (by omega) 1 (by omega),hcb 1 (by omega) 0 (by omega),ag,bj,bq] at h ⊢;have hn:=(aE g ⟨1,bY _⟩ ⟨1,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [hcb 1 (by omega) 2 (by omega),hcb 0 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),ag,bj,bx] at h ⊢
   have hn:=(aE g ⟨1,bY _⟩ ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d))
 . intro h;simp only [hcb 2 (by omega) 1 (by omega),hcb 3 (by omega) 1 (by omega),hcb 2 (by omega) 0 (by omega),ag,bn,bq] at h ⊢
   have hn:=(aE g ⟨m+2,bS m⟩ ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [hcb 2 (by omega) 2 (by omega),hcb 3 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),ag,bn,bx] at h ⊢
   have hn:=(aE g ⟨m+2,bS m⟩ ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d))
 ·
   intro h;simp only [bj,bq] at h ⊢;have hn:=(aE g ⟨2,aG _⟩ ⟨2,aG _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d))
 . intro h;simp only [bj,bx] at h ⊢
   have hgt:g ⟨2,aG _⟩ ⟨m+1,aX m⟩=true:=(ah rfl (by dsimp only;try omega)).trans h;have hn:=(aE g ⟨2,aG _⟩ ⟨m+1,aX m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← hgt];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [bn,bx] at h ⊢
   have hgt:g ⟨m+1,aX m⟩ ⟨m+1,aX m⟩=true:=(ah rfl (by dsimp only;try omega)).trans h;have hn:=(aE g ⟨m+1,aX m⟩ ⟨m+1,aX m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← hgt];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans b)
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
 . intro h;simp only [bn,bq] at h ⊢
   have hn:=(aE g ⟨m+1,aX m⟩ ⟨2,aG _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d))
lemma iW {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bg g) :
   (∀ k:Fin (m-2),(g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,cb _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aX m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aX m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aX m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,cb _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aX m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aX m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aX m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))∧(∀ p (hp:p∈aK g),∃ q,bU (⟨p.1+3,by have:=(bc.mp hp).1;omega⟩,⟨p.2+3,by have:=(bc.mp hp).2.1;omega⟩) q∧g q.1 q.2=true):=by
 have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);constructor
 ·
   intro k;have hk:=k.isLt;refine ⟨fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_⟩
   . have hn:=(aE g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
     . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
     . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(aE g ⟨m+1,aX m⟩ ⟨k.val+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
     . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
     . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
     . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(aE g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
     . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inl ((ah rfl (by dsimp only;try omega)).trans c)
     . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(aE g ⟨k.val+3,by omega⟩ ⟨m+1,aX m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
     . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c)))
     . exact Or.inl ((ah rfl (by dsimp only;try omega)).trans d)
 ·
   intro p hp;obtain ⟨_,_,_,_,hgt⟩:=bc.mp hp;have:=hN (⟨p.1+3,by omega⟩,⟨p.2+3,by omega⟩);rw [hgt] at this;exact this
lemma fl {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (h:ca hm g) :
   ∀ p:Fin (m+4) × Fin (m+4),(p.1.val=0∨p.1.val=m+3∨p.2.val=0∨p.2.val=m+3)->∃ q,bU p q∧g q.1 q.2=g p.1 p.2:=by
 rcases h with ⟨hvm,_,_,_,_,_,hST,hSB,hSL,hSR,_⟩;obtain ⟨oW,hc03,hc30,hc33,_,_,_,_⟩:=(dt g).mp hvm;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (al g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>ay g hr hc;have gV:0< m+4:=by omega
 have fZ:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fb:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have iX:m+1< m+4:=by omega
 have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bF at hST hSB hSL hSR;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 0 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),ag,d6,bj,bn,bq,bx] at hST hSB hSL hSR;rintro ⟨r,c⟩ mZ;dsimp only at mZ;have hr:=r.isLt;have hc:=c.isLt
 by_cases hr0:r.val=0
 . have jU:r=⟨0,gV⟩:=Fin.ext hr0;subst jU
   by_cases hc0:c.val=0
   . have:c=⟨0,gV⟩:=Fin.ext hc0;subst this;exact (fK g).mpr oW
   . by_cases hc1:c.val=1
     . have:c=⟨1,fZ⟩:=Fin.ext hc1;subst this
       rw [c8 g ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hST.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
     . by_cases hc2:c.val=m+2
       . have:c=⟨m+2,ei⟩:=Fin.ext hc2;subst this
         rw [c8 g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aX m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hST;rcases hST.2.1 with h | h | h
         . exact Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans h.symm))
         . exact Or.inl h.symm
         . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans h.symm))
       . by_cases hc3:c.val=m+3
         . have:c=⟨m+3,fb⟩:=Fin.ext hc3;subst this;exact (fL g).mpr hc03
         . rw [c8 g c (by omega) (by omega)]
           have hj:=hST.2.2.1 ⟨c.val-2,by omega⟩;have hce:(⟨c.val-2+2,by omega⟩:Fin (m+4))=c:=Fin.ext (by dsimp only;try omega);dsimp only at hj;rw [hce] at hj;rcases hj with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:c.val-2=0
             . rw [dif_pos h0] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
             . rw [dif_neg h0] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
           . right;right;by_cases h1:c.val-2+1=m
             . rw [dif_pos h1] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
             . rw [dif_neg h1] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
 . by_cases hr3:r.val=m+3
   . have jU:r=⟨m+3,fb⟩:=Fin.ext hr3;subst jU
     by_cases hc0:c.val=0
     . have:c=⟨0,gV⟩:=Fin.ext hc0;subst this;exact (fM g).mpr hc30
     . by_cases hc1:c.val=1
       . have:c=⟨1,fZ⟩:=Fin.ext hc1;subst this
         rw [c7 g ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSB.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hc2:c.val=m+2
         . have:c=⟨m+2,ei⟩:=Fin.ext hc2;subst this
           rw [c7 g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aX m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSB;rcases hSB.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans h.symm))
         . by_cases hc3:c.val=m+3
           . have:c=⟨m+3,fb⟩:=Fin.ext hc3;subst this;exact (fN g).mpr hc33
           . rw [c7 g c (by omega) (by omega)]
             have hj:=hSB.2.2.1 ⟨c.val-2,by omega⟩;have hce:(⟨c.val-2+2,by omega⟩:Fin (m+4))=c:=Fin.ext (by dsimp only;try omega);dsimp only at hj;rw [hce] at hj;rcases hj with h | h | h
             . exact Or.inl h.symm
             . right;left;by_cases h0:c.val-2=0
               . rw [dif_pos h0] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
               . rw [dif_neg h0] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
             . right;right;by_cases h1:c.val-2+1=m
               . rw [dif_pos h1] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
               . rw [dif_neg h1] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
   . by_cases hc0:c.val=0
     . have f6:c=⟨0,gV⟩:=Fin.ext hc0;subst f6
       by_cases hr1:r.val=1
       . have:r=⟨1,fZ⟩:=Fin.ext hr1;subst this
         rw [cU g ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSL.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hr2:r.val=m+2
         . have:r=⟨m+2,ei⟩:=Fin.ext hr2;subst this
           rw [cU g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aX m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSL;rcases hSL.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans h.symm))
         . rw [cU g r (by omega) (by omega)]
           have hi:=hSL.2.2.1 ⟨r.val-2,by omega⟩;have hre:(⟨r.val-2+2,by omega⟩:Fin (m+4))=r:=Fin.ext (by dsimp only;try omega);dsimp only at hi;rw [hre] at hi;rcases hi with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h0] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
           . right;right;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h1] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
     . have hc3:c.val=m+3:=by omega
       have f6:c=⟨m+3,fb⟩:=Fin.ext hc3;subst f6
       by_cases hr1:r.val=1
       . have:r=⟨1,fZ⟩:=Fin.ext hr1;subst this
         rw [cD g ⟨1,bY _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSR.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hr2:r.val=m+2
         . have:r=⟨m+2,ei⟩:=Fin.ext hr2;subst this
           rw [cD g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aX m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSR;rcases hSR.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans h.symm))
         . rw [cD g r (by omega) (by omega)]
           have hi:=hSR.2.2.1 ⟨r.val-2,by omega⟩;have hre:(⟨r.val-2+2,by omega⟩:Fin (m+4))=r:=Fin.ext (by dsimp only;try omega);dsimp only at hi;rw [hre] at hi;rcases hi with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h0] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
           . right;right;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h1] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
lemma iv {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool)
   (h:ca hm g)
   (fP:∀ k:Fin (m-2),(g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,cb _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aX m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aX m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aX m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,cb _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aX m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aX m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aX m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))
   (kN:∀ p (hp:p∈aK g),∃ q,bU (⟨p.1+3,by have:=(bc.mp hp).1;omega⟩,⟨p.2+3,by have:=(bc.mp hp).2.1;omega⟩) q∧g q.1 q.2=true) :
   ∀ p:Fin (m+4) × Fin (m+4),g p.1 p.2=true->∃ q,bU p q∧g q.1 q.2=true:=by
 have lB:=fl hm g h;rcases h with ⟨_,_,_,_,_,_,hST,hSB,hSL,hSR,er,ev,j6,jq,hcc0,hcc1,hcc2,hcc3⟩;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (al g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>ay g hr hc;have gV:0< m+4:=by omega
 have fZ:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fb:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have iX:m+1< m+4:=by omega
 have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bF at hST hSB hSL hSR;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 0 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),ag,d6,bj,bn,bq,bx] at hST hSB hSL hSR er ev j6 jq hcc0 hcc1 hcc2 hcc3;rintro ⟨r,c⟩ hgt;have hr:=r.isLt;have hc:=c.isLt
 by_cases mZ:r.val=0∨r.val=m+3∨c.val=0∨c.val=m+3
 . rw [← hgt];exact lB (r,c) mZ
 . rw [aE g r c (by omega) (by omega) (by omega) (by omega)]
   by_cases hr1:r.val=1
   . have jU:r=⟨1,fZ⟩:=Fin.ext hr1;subst jU
     by_cases hc1:c.val=1
     . have f6:c=⟨1,fZ⟩:=Fin.ext hc1;subst f6
       rcases er hgt with a | b | c' | d
       . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
       . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
       . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
       . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans d))
     . by_cases hc2:c.val=m+2
       . have f6:c=⟨m+2,ei⟩:=Fin.ext hc2;subst f6
         rcases ev hgt with a | b | c' | d
         . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
         . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans b)))
         . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c')))
         . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans d))
       . have hj:=hST.2.2.2 ⟨c.val-2,by omega⟩ ((ah rfl (by dsimp only;try omega)).trans hgt)
         dsimp only at hj;rcases hj with a | b | c' | d
         . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
         . right;right;left;by_cases h0:c.val-2=0
           . rw [dif_pos h0] at b;exact (ah rfl (by dsimp only;try omega)).trans b
           . rw [dif_neg h0] at b;exact (ah rfl (by dsimp only;try omega)).trans b
         . right;right;right;by_cases h1:c.val-2+1=m
           . rw [dif_pos h1] at c';exact (ah rfl (by dsimp only;try omega)).trans c'
           . rw [dif_neg h1] at c';exact (ah rfl (by dsimp only;try omega)).trans c'
         . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d))
   . by_cases hr2:r.val=m+2
     . have jU:r=⟨m+2,ei⟩:=Fin.ext hr2;subst jU
       by_cases hc1:c.val=1
       . have f6:c=⟨1,fZ⟩:=Fin.ext hc1;subst f6
         rcases j6 hgt with a | b | c' | d
         . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
         . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
         . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
         . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans d)
       . by_cases hc2:c.val=m+2
         . have f6:c=⟨m+2,ei⟩:=Fin.ext hc2;subst f6
           rcases jq hgt with a | b | c' | d
           . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
           . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans b)))
           . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c')))
           . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans d)
         . have hj:=hSB.2.2.2 ⟨c.val-2,by omega⟩ ((ah rfl (by dsimp only;try omega)).trans hgt)
           dsimp only at hj;rcases hj with a | b | c' | d
           . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
           . right;right;left;by_cases h0:c.val-2=0
             . rw [dif_pos h0] at b;exact (ah rfl (by dsimp only;try omega)).trans b
             . rw [dif_neg h0] at b;exact (ah rfl (by dsimp only;try omega)).trans b
           . right;right;right;by_cases h1:c.val-2+1=m
             . rw [dif_pos h1] at c';exact (ah rfl (by dsimp only;try omega)).trans c'
             . rw [dif_neg h1] at c';exact (ah rfl (by dsimp only;try omega)).trans c'
           . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)
     . by_cases hc1:c.val=1
       . have f6:c=⟨1,fZ⟩:=Fin.ext hc1;subst f6
         have hi:=hSL.2.2.2 ⟨r.val-2,by omega⟩ ((ah (by dsimp only;try omega) rfl).trans hgt);dsimp only at hi;rcases hi with a | b | c' | d
         . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
         . left;by_cases h0:r.val-2=0
           . rw [dif_pos h0] at b;exact (ah (by dsimp only;try omega) rfl).trans b
           . rw [dif_neg h0] at b;exact (ah (by dsimp only;try omega) rfl).trans b
         . right;left;by_cases h1:r.val-2+1=m
           . rw [dif_pos h1] at c';exact (ah (by dsimp only;try omega) rfl).trans c'
           . rw [dif_neg h1] at c';exact (ah (by dsimp only;try omega) rfl).trans c'
         . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
       . by_cases hc2:c.val=m+2
         . have f6:c=⟨m+2,ei⟩:=Fin.ext hc2;subst f6
           have hi:=hSR.2.2.2 ⟨r.val-2,by omega⟩ ((ah (by dsimp only;try omega) rfl).trans hgt);dsimp only at hi;rcases hi with a | b | c' | d
           . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
           . left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at b;exact (ah (by dsimp only;try omega) rfl).trans b
             . rw [dif_neg h0] at b;exact (ah (by dsimp only;try omega) rfl).trans b
           . right;left;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at c';exact (ah (by dsimp only;try omega) rfl).trans c'
             . rw [dif_neg h1] at c';exact (ah (by dsimp only;try omega) rfl).trans c'
           . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
         . by_cases hr2':r.val=2
           . have jU:r=⟨2,kL⟩:=Fin.ext hr2';subst jU
             by_cases hc2':c.val=2
             . have f6:c=⟨2,kL⟩:=Fin.ext hc2';subst f6
               rcases hcc0 hgt with a | b | c' | d
               . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
               . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans b)))
               . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c')))
               . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans d))
             . by_cases mx:c.val=m+1
               . have:c=⟨m+1,iX⟩:=Fin.ext mx;subst this
                 rcases hcc1 ((ah rfl (by dsimp only;try omega)).trans hgt) with a | b | c' | d
                 . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
                 . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
                 . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans d))
               . have hke:=(fP ⟨c.val-3,by omega⟩).1 ((ah rfl (by dsimp only;try omega)).trans hgt)
                 rcases hke with a | b | c' | d
                 . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
                 . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
                 . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d))
           . by_cases pA:r.val=m+1
             . have jU:r=⟨m+1,iX⟩:=Fin.ext pA;subst jU
               by_cases hc2':c.val=2
               . have:c=⟨2,kL⟩:=Fin.ext hc2';subst this
                 rcases hcc3 hgt with a | b | c' | d
                 . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
                 . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans c')))
                 . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans d)
               . by_cases mx:c.val=m+1
                 . have:c=⟨m+1,iX⟩:=Fin.ext mx;subst this
                   rcases hcc2 ((ah rfl (by dsimp only;try omega)).trans hgt) with a | b | c' | d
                   . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
                   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
                   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans c')))
                   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans d)
                 . have hke:=(fP ⟨c.val-3,by omega⟩).2.1 ((ah rfl (by dsimp only;try omega)).trans hgt)
                   rcases hke with a | b | c' | d
                   . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
                   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
                   . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
                   . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)
             . by_cases hc2':c.val=2
               . have f6:c=⟨2,kL⟩:=Fin.ext hc2';subst f6
                 have hke:=(fP ⟨r.val-3,by omega⟩).2.2.1 ((ah (by dsimp only;try omega) rfl).trans hgt);rcases hke with a | b | c' | d
                 . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
                 . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
                 . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans c'))
                 . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
               . by_cases mx:c.val=m+1
                 . have f6:c=⟨m+1,iX⟩:=Fin.ext mx;subst f6
                   have hke:=(fP ⟨r.val-3,by omega⟩).2.2.2 ((ah (by dsimp only;try omega) rfl).trans hgt);rcases hke with a | b | c' | d
                   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
                   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
                   . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans c'))
                   . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
                 . have k8:(r.val-3,c.val-3)∈aK g:=bc.mpr
                     ⟨by omega,by omega,by omega,by omega,(ah (by dsimp only;try omega) (by dsimp only;try omega)).trans hgt⟩
                   have hq:=kN (r.val-3,c.val-3) k8;rw [← aE g r c (by omega) (by omega) (by omega) (by omega)];have op:((⟨(r.val-3,c.val-3).1+3,by dsimp only;omega⟩,⟨(r.val-3,c.val-3).2+3,by dsimp only;omega⟩):Fin (m+4) × Fin (m+4))=(r,c):=Prod.ext (Fin.ext (by dsimp only;try omega)) (Fin.ext (by dsimp only;try omega));rwa [op] at hq
lemma eh {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   (aW g∧bg g)↔ca hm g∧(∀ k:Fin (m-2),(g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,cb _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aX m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aX m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aX m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,cb _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aX m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aX m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aX m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))∧(∀ p (hp:p∈aK g),∃ q,bU (⟨p.1+3,by have:=(bc.mp hp).1;omega⟩,⟨p.2+3,by have:=(bc.mp hp).2.1;omega⟩) q∧g q.1 q.2=true):=by
 constructor
 . rintro ⟨hB,hN⟩
   have kP:=(fk hm g).mp hB;have hvm:ar (al g)=true:=(dt g).mpr
     ⟨(fK g).mp (hN _),(fL g).mp (hN _),(fM g).mp (hN _),(fN g).mp (hN _),kP.1,kP.2.1,kP.2.2.1,kP.2.2.2.1⟩
   obtain ⟨er,ev,j6,jq,hcc0,hcc1,hcc2,hcc3⟩:=gS hm g hN;obtain ⟨fP,kN⟩:=iW hm g hN;exact ⟨⟨hvm,kP.2.2.2.2.1,kP.2.2.2.2.2.1,kP.2.2.2.2.2.2.1,kP.2.2.2.2.2.2.2.1,kP.2.2.2.2.2.2.2.2,hJ hm g hN,hh hm g hN,ho hm g hN,hy hm g hN,er,ev,j6,jq,hcc0,hcc1,hcc2,hcc3⟩,fP,kN⟩
 . rintro ⟨dS,fP,kN⟩
   have lB:=fl hm g dS;have nC:=iv hm g dS fP kN;obtain ⟨_,_,_,_,e11,e12,e21,e22⟩:=(dt g).mp dS.1;have hB:aW g:=(fk hm g).mpr ⟨e11,e12,e21,e22,dS.2.1,dS.2.2.1,dS.2.2.2.1,dS.2.2.2.2.1,dS.2.2.2.2.2.1⟩;refine ⟨hB,fun p=>?_⟩
   by_cases mZ:p.1.val=0∨p.1.val=m+3∨p.2.val=0∨p.2.val=m+3
   . exact lB p mZ
   . cases hg:g p.1 p.2
     . exact eZ hm g hB nC p.1 p.2 (by omega) (by omega) (by omega) (by omega) hg
     . exact nC p hg
lemma jC {β γ δ ε:Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
   (N:ℕ) (F:ℕ × β × γ × δ × ε->ℤ) :
   (∑ a∈range N,∑ b:β,∑ c:γ,∑ d:δ,∑ e:ε,F (a,b,c,d,e))=∑ x∈range N ×ˢ (univ:Finset β) ×ˢ (univ:Finset γ) ×ˢ
           (univ:Finset δ) ×ˢ (univ:Finset ε),F x:=by
 rw [sum_product];refine sum_congr rfl fun a _=>?_;rw [sum_product];refine sum_congr rfl fun b _=>?_;rw [sum_product];refine sum_congr rfl fun c _=>?_;rw [sum_product]
lemma cd {l m:ℕ} (h:l+2=m) (s:Fin (l+2)->Bool × Bool × Bool) :
   ae h (ae h.symm s)=s:=by funext i;simp [ae]
lemma dG {l m:ℕ} (h:l+2=m) (s:Fin m->Bool × Bool × Bool) :
   ae h.symm (ae h s)=s:=by funext i;simp [ae]
lemma dw {l m:ℕ} (h:l+2=m) {s1 s2:Fin (l+2)->Bool × Bool × Bool}
   (he:ae h.symm s1=ae h.symm s2):s1=s2:=by
 funext i;have:=congrFun he (i.cast h);simpa [ae] using this
lemma em {m:ℕ} (hm:2≤ m) {ad:ℕ}
   {mT mB mL mR:List aD}
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   {sT:Fin (mT.length+2)->Bool × Bool × Bool}
   {sB:Fin (mB.length+2)->Bool × Bool × Bool}
   {sL:Fin (mL.length+2)->Bool × Bool × Bool}
   {sR:Fin (mR.length+2)->Bool × Bool × Bool} {ac:ℕ}
   (hxs:dJ ad mT mB mL mR sT sB sL sR ac) :
   (ae hmT.symm sT ⟨0,by omega⟩).2.2=(ae hmL.symm sL ⟨0,by omega⟩).2.2∧(ae hmT.symm sT ⟨m-1,by omega⟩).2.2=(ae hmR.symm sR ⟨0,by omega⟩).2.2∧(ae hmB.symm sB ⟨m-1,by omega⟩).2.2=(ae hmR.symm sR ⟨m-1,by omega⟩).2.2∧(ae hmB.symm sB ⟨0,by omega⟩).2.2=(ae hmL.symm sL ⟨m-1,by omega⟩).2.2:=by
 rcases hxs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTL,_,hTR,_,hBR,_,hBL,_⟩;have hT1:(⟨m-1,by omega⟩:Fin m).cast hmT.symm=⟨mT.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hB1:(⟨m-1,by omega⟩:Fin m).cast hmB.symm=⟨mB.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hL1:(⟨m-1,by omega⟩:Fin m).cast hmL.symm=⟨mL.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hR1:(⟨m-1,by omega⟩:Fin m).cast hmR.symm=⟨mR.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);exact ⟨hTL,by simpa [ae,hT1] using hTR,by simpa [ae,hB1,hR1] using hBR,by simpa [ae,hL1] using hBL⟩
abbrev jD (mT mB mL mR:List aD):Type:=ℕ × (Fin (mT.length+2)->Bool × Bool × Bool) ×
   (Fin (mB.length+2)->Bool × Bool × Bool) ×
   (Fin (mL.length+2)->Bool × Bool × Bool) ×
   (Fin (mR.length+2)->Bool × Bool × Bool)
def jg (N:ℕ) (mT mB mL mR:List aD):Finset (jD mT mB mL mR):=range N ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ
lemma eS {N:ℕ} {mT mB mL mR:List aD} (x:jD mT mB mL mR) :
   x∈jg N mT mB mL mR↔x.1< N:=by
 rcases x with ⟨a,b,c,d,e⟩
 show (a,(b,c,d,e))∈range N ×ˢ _↔a< N
 rw [mem_product,mem_range];simp
open scoped Classical in
lemma iT {m:ℕ} (hm:2≤ m) (N:ℕ) (hN:N=65536)
   (mT mB mL mR:List aD)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   (ac:ℕ) (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,p.1< m-2∧p.2< m-2) :
   (∑ x∈(jg N mT mB mL mR).filter (fun x=>dJ x.1 mT mB mL mR x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ac),((au mT x.2.1*au mB x.2.2.1*au mL x.2.2.2.1*au mR x.2.2.2.2:ℕ):ℤ))=∑ g∈univ.filter (fun g:Fin (m+4)->Fin (m+4)->Bool=>aK g=S∧dJ (al g) mT mB mL mR
       (ae hmT (bj g)) (ae hmB (bn g))
       (ae hmL (bq g)) (ae hmR (bx g)) ac),((au mT (ae hmT (bj g))*au mB (ae hmB (bn g))*au mL (ae hmL (bq g))*au mR (ae hmR (bx g)):ℕ):ℤ):=by
 classical
 refine sum_bij
   (fun (x:jD mT mB mL mR) _=>bw m hm x.1
     (ae hmT.symm x.2.1) (ae hmB.symm x.2.2.1)
     (ae hmL.symm x.2.2.2.1) (ae hmR.symm x.2.2.2.2) S) ?_ ?_ ?_ ?_
 . intro x hx
   simp only [mem_filter,eS,mem_univ,true_and] at hx ⊢
   obtain ⟨hTL,hTR,hBR,hBL⟩:=em hm hmT hmB hmL hmR hx.2
   have hrt:=cX hm (hN ▸ hx.1) _ _ _ _ S hS hTL hTR hBR hBL
   rw [hrt.1,hrt.2.1,hrt.2.2.1,hrt.2.2.2.1,hrt.2.2.2.2.1,hrt.2.2.2.2.2,cd hmT,cd hmB,cd hmL,cd hmR]
   exact ⟨rfl,hx.2⟩
 . intro x1 hx1 x2 hx2 heq
   simp only [mem_filter,eS] at hx1 hx2
   obtain ⟨h1TL,h1TR,h1BR,h1BL⟩:=em hm hmT hmB hmL hmR hx1.2
   obtain ⟨h2TL,h2TR,h2BR,h2BL⟩:=em hm hmT hmB hmL hmR hx2.2
   have mS:=cX hm (hN ▸ hx1.1) (ae hmT.symm x1.2.1) (ae hmB.symm x1.2.2.1)
     (ae hmL.symm x1.2.2.2.1) (ae hmR.symm x1.2.2.2.2) S hS h1TL h1TR h1BR h1BL
   have na:=cX hm (hN ▸ hx2.1) (ae hmT.symm x2.2.1) (ae hmB.symm x2.2.2.1)
     (ae hmL.symm x2.2.2.2.1) (ae hmR.symm x2.2.2.2.2) S hS h2TL h2TR h2BR h2BL
   refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
   . rw [← mS.1,← na.1,heq]
   . exact dw hmT (by rw [← mS.2.1,← na.2.1,heq])
   . exact dw hmB (by rw [← mS.2.2.1,← na.2.2.1,heq])
   . exact dw hmL (by rw [← mS.2.2.2.1,← na.2.2.2.1,heq])
   . exact dw hmR (by rw [← mS.2.2.2.2.1,← na.2.2.2.2.1,heq])
 . intro g hg
   simp only [mem_filter,mem_univ,true_and] at hg
   refine ⟨(al g,ae hmT (bj g),ae hmB (bn g),ae hmL (bq g),ae hmR (bx g)),?_,?_⟩
   . simp only [mem_filter,eS];exact ⟨hN.symm ▸ hU g,hg.2⟩
   . rw [dG hmT,dG hmB,dG hmL,dG hmR,← hg.1]
     exact g4 hm g
 . intro x hx
   simp only [mem_filter,eS] at hx
   obtain ⟨hTL,hTR,hBR,hBL⟩:=em hm hmT hmB hmL hmR hx.2
   have hrt:=cX hm (hN ▸ hx.1) (ae hmT.symm x.2.1) (ae hmB.symm x.2.2.1)
     (ae hmL.symm x.2.2.2.1) (ae hmR.symm x.2.2.2.2) S hS hTL hTR hBR hBL
   rw [hrt.2.1,hrt.2.2.1,hrt.2.2.2.1,hrt.2.2.2.2.1,cd hmT,cd hmB,cd hmL,cd hmR]
open scoped Classical in
lemma eb {m:ℕ} (hm:2≤ m)
   (hcm:(List.range 65536).filter ar=aV)
   (mT mB mL mR:List aD)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   (ac:ℕ) (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,p.1< m-2∧p.2< m-2) :
   bG (ax mT) (ax mB) (ax mL) (ax mR) ac=∑ g:Fin (m+4)->Fin (m+4)->Bool,if aK g=S∧dJ (al g) mT mB mL mR
            (ae hmT (bj g)) (ae hmB (bn g))
            (ae hmL (bq g)) (ae hmR (bx g)) ac
       then ((au mT (ae hmT (bj g))*au mB (ae hmB (bn g))*au mL (ae hmL (bq g))*au mR (ae hmR (bx g)):ℕ):ℤ)
       else 0:=by
 classical
 rw [eC hcm mT mB mL mR ac]
 have pt:=jC 65536 (fun x:jD mT mB mL mR=>if dJ x.1 mT mB mL mR x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ac then
     ((au mT x.2.1*au mB x.2.2.1*au mL x.2.2.2.1*au mR x.2.2.2.2:ℕ):ℤ) else 0)
 change (∑ a∈range 65536,∑ b,∑ c,∑ d,∑ e,_)=_
 rw [pt]
 change (∑ x∈jg 65536 mT mB mL mR,_)=_
 rw [← sum_filter,← sum_filter]
 exact iT hm 65536 rfl mT mB mL mR hmT hmB hmL hmR ac S hS
lemma ea {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool)
   (mT mB mL mR:List aD)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m) (ac:ℕ) (hcE:ac≤ 3)
   (lN :
     (∀ k:Fin mT.length,aJ (mT.get k) (g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin mB.length,aJ (mB.get k) (g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aX m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aX m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aX m⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin mL.length,aJ (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩))->(∀ k:Fin mR.length,aJ (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aX m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aX m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aX m⟩))->bQ g=(g ⟨2,aG _⟩ ⟨2,aG _⟩).toNat+(g ⟨2,aG _⟩ ⟨m+1,aX m⟩).toNat+(g ⟨m+1,aX m⟩ ⟨m+1,aX m⟩).toNat+(g ⟨m+1,aX m⟩ ⟨2,aG _⟩).toNat+aj mT (ae hmT (bj g))+aj mB (ae hmB (bn g))+aj mL (ae hmL (bq g))+aj mR (ae hmR (bx g))+ac) :
   dJ (al g) mT mB mL mR
     (ae hmT (bj g)) (ae hmB (bn g))
     (ae hmL (bq g)) (ae hmR (bx g)) ac↔(ca hm g∧bQ g≤ 3∧(∀ k:Fin mT.length,aJ (mT.get k) (g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin mB.length,aJ (mB.get k) (g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aX m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aX m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aX m⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin mL.length,aJ (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩))∧(∀ k:Fin mR.length,aJ (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aX m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aX m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aX m⟩))):=by
 set tc:=(g ⟨2,aG _⟩ ⟨2,aG _⟩).toNat+(g ⟨2,aG _⟩ ⟨m+1,aX m⟩).toNat+(g ⟨m+1,aX m⟩ ⟨m+1,aX m⟩).toNat+(g ⟨m+1,aX m⟩ ⟨2,aG _⟩).toNat+aj mT (ae hmT (bj g))+aj mB (ae hmB (bn g))+aj mL (ae hmL (bq g))+aj mR (ae hmR (bx g))
 unfold dJ ca;simp only [je,jf,gG hm];have nV:(⟨mT.length+1,by omega⟩:Fin (mT.length+2)).cast hmT=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nZ:(⟨mB.length+1,by omega⟩:Fin (mB.length+2)).cast hmB=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nU:(⟨mL.length+1,by omega⟩:Fin (mL.length+2)).cast hmL=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nX:(⟨mR.length+1,by omega⟩:Fin (mR.length+2)).cast hmR=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have oX:(⟨mT.length,by omega⟩:Fin (mT.length+2)).cast hmT=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have oQ:(⟨mB.length,by omega⟩:Fin (mB.length+2)).cast hmB=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have pk:(⟨mL.length,by omega⟩:Fin (mL.length+2)).cast hmL=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have oD:(⟨mR.length,by omega⟩:Fin (mR.length+2)).cast hmR=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have h0T:(⟨0,by omega⟩:Fin (mT.length+2)).cast hmT=⟨0,by omega⟩:=rfl;have h0B:(⟨0,by omega⟩:Fin (mB.length+2)).cast hmB=⟨0,by omega⟩:=rfl;have h0L:(⟨0,by omega⟩:Fin (mL.length+2)).cast hmL=⟨0,by omega⟩:=rfl;have h0R:(⟨0,by omega⟩:Fin (mR.length+2)).cast hmR=⟨0,by omega⟩:=rfl;have h1T:(⟨1,by omega⟩:Fin (mT.length+2)).cast hmT=⟨1,by omega⟩:=rfl;have h1B:(⟨1,by omega⟩:Fin (mB.length+2)).cast hmB=⟨1,by omega⟩:=rfl;have h1L:(⟨1,by omega⟩:Fin (mL.length+2)).cast hmL=⟨1,by omega⟩:=rfl;have h1R:(⟨1,by omega⟩:Fin (mR.length+2)).cast hmR=⟨1,by omega⟩:=rfl;simp only [ae,nV,nZ,nU,nX,oX,oQ,pk,oD,h0T,h0B,h0L,h0R,h1T,h1B,h1L,h1R];have mu:(bj g ⟨0,by omega⟩).2.2=(bq g ⟨0,by omega⟩).2.2:=rfl
 have m9:(bj g ⟨m-1,by omega⟩).2.2=(bx g ⟨0,by omega⟩).2.2:=by
   simp only [bj,bx];exact congrArg₂ g (Fin.ext rfl) (Fin.ext (by dsimp only;try omega))
 have mY:(bn g ⟨m-1,by omega⟩).2.2=(bx g ⟨m-1,by omega⟩).2.2:=by
   simp only [bn,bx];exact congrArg₂ g (Fin.ext (by dsimp only;try omega)) (Fin.ext (by dsimp only;try omega))
 have mA:(bn g ⟨0,by omega⟩).2.2=(bq g ⟨m-1,by omega⟩).2.2:=by
   simp only [bn,bq];exact congrArg₂ g (Fin.ext (by dsimp only;try omega)) (Fin.ext rfl)
 have n8:(bj g ⟨0,by omega⟩).2.2.toNat+(bj g ⟨m-1,by omega⟩).2.2.toNat+(bn g ⟨m-1,by omega⟩).2.2.toNat+(bn g ⟨0,by omega⟩).2.2.toNat+aj mT (ae hmT (bj g))+aj mB (ae hmB (bn g))+aj mL (ae hmL (bq g))+aj mR (ae hmR (bx g))=tc:=by
   dsimp only [tc,bj,bn];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aX m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1]
 have ql:(∀ k:Fin mT.length,aJ (mT.get k) (bj g ⟨k.val+1,by omega⟩).2.1
     (bj g ⟨k.val+1,by omega⟩).2.2 (bj g ⟨k.val,by omega⟩).2.2 (bj g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mT.length,aJ (mT.get k) (g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩)):=Iff.rfl
 have pY:(∀ k:Fin mB.length,aJ (mB.get k) (bn g ⟨k.val+1,by omega⟩).2.1
     (bn g ⟨k.val+1,by omega⟩).2.2 (bn g ⟨k.val,by omega⟩).2.2 (bn g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mB.length,aJ (mB.get k) (g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aX m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aX m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aX m⟩ ⟨k.val+4,by omega⟩)):=Iff.rfl
 have qm:(∀ k:Fin mL.length,aJ (mL.get k) (bq g ⟨k.val+1,by omega⟩).2.1
     (bq g ⟨k.val+1,by omega⟩).2.2 (bq g ⟨k.val,by omega⟩).2.2 (bq g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mL.length,aJ (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩)):=Iff.rfl
 have pG:(∀ k:Fin mR.length,aJ (mR.get k) (bx g ⟨k.val+1,by omega⟩).2.1
     (bx g ⟨k.val+1,by omega⟩).2.2 (bx g ⟨k.val,by omega⟩).2.2 (bx g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mR.length,aJ (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aX m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aX m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aX m⟩)):=Iff.rfl
 simp only [n8];simp only [mu,m9,mY,mA,true_and,ql,pY,qm,pG];constructor
 . rintro ⟨h1,h2,h3,h4,h5,h6,h7,⟨h8a,h8b⟩,⟨h9a,h9b⟩,⟨h10a,h10b⟩,⟨h11a,h11b⟩,ev,h13,h14,h15,h16,h17,h18,h19⟩
   have hc:=lN h8b h9b h10b h11b;refine ⟨⟨h1,by omega,h4,h5,h6,h7,h8a,h9a,h10a,h11a,ev,h13,h14,h15,h16,h17,h18,h19⟩,by omega,h8b,h9b,h10b,h11b⟩
 . rintro ⟨⟨h1,h2,h4,h5,h6,h7,h8a,h9a,h10a,h11a,ev,h13,h14,h15,h16,h17,h18,h19⟩,hle3,h8b,h9b,h10b,h11b⟩
   have hc:=lN h8b h9b h10b h11b;refine ⟨h1,by omega,by omega,h4,h5,h6,h7,⟨h8a,h8b⟩,⟨h9a,h9b⟩,⟨h10a,h10b⟩,⟨h11a,h11b⟩,ev,h13,h14,h15,h16,h17,h18,h19⟩
open scoped Classical in
noncomputable def bR (m:ℕ) (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop):ℤ:=∑ g:Fin (m+4)->Fin (m+4)->Bool,if aW g∧bg g∧bQ g≤ 3∧P g then 1 else 0
lemma gm {m:ℕ} (P Q:(Fin (m+4)->Fin (m+4)->Bool)->Prop)
   (h:∀ g,aW g->bg g->bQ g≤ 3->(P g↔Q g)) :
   bR m P=bR m Q:=by
 classical
 unfold bR;refine sum_congr rfl fun g _=>?_
 by_cases dS:aW g∧bg g∧bQ g≤ 3
 . simp [dS,h g dS.1 dS.2.1 dS.2.2]
 . rw [if_neg (fun hx=>dS ⟨hx.1,hx.2.1,hx.2.2.1⟩),if_neg (fun hx=>dS ⟨hx.1,hx.2.1,hx.2.2.1⟩)]
lemma gl {m:ℕ} (P Q:(Fin (m+4)->Fin (m+4)->Bool)->Prop)
   (mP:∀ g,aW g->bg g->bQ g≤ 3->¬(P g∧Q g)) :
   bR m (fun g=>P g∨Q g)=bR m P+bR m Q:=by
 classical
 unfold bR;rw [← sum_add_distrib];refine sum_congr rfl fun g _=>?_
 by_cases hb:aW g∧bg g∧bQ g≤ 3
 . by_cases hP:P g <;> by_cases hQ:Q g
   . exfalso;exact mP g hb.1 hb.2.1 hb.2.2 ⟨hP,hQ⟩
   . simp [hb,hP,hQ]
   . simp [hb,hP,hQ]
   . simp [hb,hP,hQ]
 . rw [if_neg (fun hx=>hb ⟨hx.1,hx.2.1,hx.2.2.1⟩),if_neg (fun hx=>hb ⟨hx.1,hx.2.1,hx.2.2.1⟩),if_neg (fun hx=>hb ⟨hx.1,hx.2.1,hx.2.2.1⟩),add_zero]
def bl (k:ℕ):List aD:=List.replicate k .plain
lemma cC (k:ℕ):(bl k).length=k:=List.length_replicate
lemma fB (k:ℕ) (i:Fin (bl k).length):(bl k).get i=.plain:=by
 rw [List.get_eq_getElem];simp [bl]
lemma dP {aa:List aD} (h:∀ k:Fin aa.length,aa.get k≠.int2zReq)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):au aa s=1:=by
 unfold au;refine prod_eq_one fun k _=>?_;have hk:=h k
 cases hmd:aa.get k <;> simp_all [jJ]
lemma j9 (k:ℕ) (s:Fin ((bl k).length+2)->Bool × Bool × Bool) :
   au (bl k) s=1:=dP (fun i=>by rw [fB];decide) s
lemma eW {m:ℕ} (hm:2≤ m) (s:Fin m->Bool × Bool × Bool) :
   aj (bl (m-2)) (ae (by rw [cC];omega) s)=∑ k:Fin (m-2),(s ⟨k.val+1,by omega⟩).2.2.toNat:=by
 unfold aj ae;refine Fintype.sum_equiv (finCongr (cC (m-2))) _ _ fun k=>?_;rw [fB];rfl
lemma hZ {m:ℕ} (hm:2≤ m)
   (hcm:(List.range 65536).filter ar=aV) :
   bR m (fun g=>aK g=∅)=bG (ax (bl (m-2))) (ax (bl (m-2)))
       (ax (bl (m-2))) (ax (bl (m-2))) 0:=by
 classical
 have fY:(bl (m-2)).length+2=m:=by rw [cC];omega
 rw [eb hm hcm _ _ _ _ fY fY fY fY 0 ∅ (fun p hp=>by simp at hp)];unfold bR;refine sum_congr rfl fun g _=>?_;simp only [j9,mul_one,Nat.cast_one]
 by_cases lq:aK g=∅
 . have lN:bQ g=(g ⟨2,aG _⟩ ⟨2,aG _⟩).toNat+(g ⟨2,aG _⟩ ⟨m+1,aX m⟩).toNat+(g ⟨m+1,aX m⟩ ⟨m+1,aX m⟩).toNat+(g ⟨m+1,aX m⟩ ⟨2,aG _⟩).toNat+aj (bl (m-2)) (ae fY (bj g))+aj (bl (m-2)) (ae fY (bn g))+aj (bl (m-2)) (ae fY (bq g))+aj (bl (m-2)) (ae fY (bx g))+0:=by
     rw [cZ hm g,lq,card_empty,add_zero,add_zero];rw [eW hm,eW hm,eW hm,eW hm];rfl
   have mJ:(aW g∧bg g∧bQ g≤ 3∧aK g=∅)↔(aK g=∅∧dJ (al g) (bl (m-2)) (bl (m-2))
         (bl (m-2)) (bl (m-2)) (ae fY (bj g))
         (ae fY (bn g)) (ae fY (bq g)) (ae fY (bx g)) 0):=by
     rw [ea hm g _ _ _ _ fY fY fY fY 0 (by omega) (fun _ _ _ _=>lN)];rw [← and_assoc,eh hm g]
     have jF:∀ r c:ℕ,r< m-2->c< m-2->∀ (h1:r+3< m+4) (h2:c+3< m+4),g ⟨r+3,h1⟩ ⟨c+3,h2⟩=false:=by
       intro r c hr hc h1 h2
       cases hg:g ⟨r+3,h1⟩ ⟨c+3,h2⟩ with
       | false=>rfl
       | true=>
           exfalso;have:(r,c)∈aK g:=bc.mpr ⟨hr,hc,h1,h2,hg⟩;rw [lq] at this;exact notMem_empty _ this
     simp only [lq,true_and,and_true,notMem_empty,IsEmpty.forall_iff,fB,aJ];constructor
     . rintro ⟨⟨dS,hcb,_⟩,hc3⟩
       refine ⟨dS,hc3,?_,?_,?_,?_⟩
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=cC (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=jF 0 k.val (by omega) hk (by omega) (by omega);simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=cC (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=jF (m-3) k.val (by omega) hk (by omega) (by omega)
           have nO:(⟨m-3+3,by omega⟩:Fin (m+4))=⟨m,by omega⟩:=Fin.ext (by dsimp;omega);rw [nO] at this;simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=cC (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=jF k.val 0 hk (by omega) (by omega) (by omega);simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=cC (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.2 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=jF k.val (m-3) hk (by omega) (by omega) (by omega)
           have nO:(⟨m-3+3,by omega⟩:Fin (m+4))=⟨m,by omega⟩:=Fin.ext (by dsimp;omega);rw [nO] at this;simp [this] at d
     . rintro ⟨dS,hc3,hT,hB,hL,hR⟩
       refine ⟨⟨dS,fun k=>?_,fun _=>trivial⟩,hc3⟩;have hk:k.val< (bl (m-2)).length:=by rw [cC];exact k.isLt
       exact ⟨fun h=>by rcases hT ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hB ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hL ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hR ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c))⟩
   by_cases h:aW g∧bg g∧bQ g≤ 3∧aK g=∅
   . rw [if_pos h,if_pos (mJ.mp h)]
   . rw [if_neg h,if_neg (mt mJ.mpr h)]
 . rw [if_neg (fun h=>lq h.2.2.2),if_neg (fun h=>lq h.1)]
lemma iH (tp2:bW)
   (hnz:br tp2) (f5:bJ tp2=true)
   (htm:bM tp2 (ax []) 0) :
   bG (ax []) (ax []) (ax []) (ax []) 0=ci c9 tp2 tp2 tp2 tp2 0:=by
 rw [dx tp2 0 (by omega) hnz (cQ f5)];exact (dc tp2 tp2 tp2 tp2 _ _ _ _ 0 (by omega) htm htm htm htm).symm
lemma ka
   (hcm:(List.range 65536).filter ar=aV)
   (f5:kt.2=true) :
   bR 2 (fun _=>True)=kt.1:=by
 have lq:∀ g:Fin 6->Fin 6->Bool,aK g=∅:=fun g=>by
   ext p;simp [bc]
 rw [gm (fun _=>True) (fun g=>aK g=∅) (fun g _ _ _=>by simp [lq g])];rw [hZ (m:=2) (by omega) hcm,show bl (2-2)=[] from rfl]
 have htm:bM (bZ fun brLi cc=>cT (d4 brLi cc)) (ax []) 0:=by
   intro cA c6 cc cY a0 a1 ec ha hec _;refine ff (fun brLi cc=>cT (d4 brLi cc)) (ax [])
     (fun kK lv kO lC=>?_) (fun kK lv kO lC x y z hxyz=>?_) cA c6 cc cY ha hec
   . rw [gc kK kO,fj]
     exact congrArg ap (funext fun x=>funext fun y=>funext fun z=>bO kK lv kO lC [] x y z)
   . rw [← bO]
     calc dr (ds [] (dj kK kO)) lv lC x y z
        ≤ cz []*([].length+2) ^ (x+y+z):=eF ..
       _≤ 1*2 ^ 5:=by
           have:2 ^ (x+y+z)≤ 2 ^ 5:=Nat.pow_le_pow_right (by omega) hxyz;simpa [cz] using this
       _< B1:=by decide
 exact iH _ (cP _) f5 htm
lemma iI (tp3 eH dE:bW)
   (py:br tp3) (qB:br eH) (qC:br dE)
   (f5:(bJ tp3&&bJ eH&&bJ dE)=true)
   (ng:bM tp3 (ax [.plain]) 0)
   (nn:bM eH (ax [.intOpt]) 1)
   (nr:bM dE (ax [.intZero]) 1) :
   bG (ax [.plain]) (ax [.plain]) (ax [.plain]) (ax [.plain]) 0+(bG (ax [.intOpt]) (ax [.intOpt]) (ax [.intOpt]) (ax [.intOpt]) 1 -
      bG (ax [.intZero]) (ax [.intZero]) (ax [.intZero]) (ax [.intZero]) 1)=ci c9 tp3 tp3 tp3 tp3 0+(ci c9 eH eH eH eH 1 -
      ci c9 dE dE dE dE 1):=by
 simp only [Bool.and_eq_true] at f5;rw [dx tp3 0 (by omega) py (cQ f5.1.1),dx eH 1 (by omega) qB (cQ f5.1.2),dx dE 1 (by omega) qC (cQ f5.2),dc tp3 tp3 tp3 tp3 _ _ _ _ 0 (by omega) ng ng ng ng,dc eH eH eH eH _ _ _ _ 1 (by omega) nn nn nn nn,dc dE dE dE dE _ _ _ _ 1 (by omega) nr nr nr nr]
lemma kb
   (hcm:(List.range 65536).filter ar=aV)
   (f5:jL.2=true) :
   bR 3 (fun _=>True)=jL.1:=by
 classical
 have mP:∀ g:Fin 7->Fin 7->Bool,aW g->bg g->bQ g≤ 3->¬(aK g=∅∧aK g={(0,0)}):=fun g _ _ _ ⟨h1,h2⟩=>by
   rw [h1] at h2;exact empty_ne_singleton (0,0) h2
 have qj:∀ g:Fin 7->Fin 7->Bool,aK g=∅∨aK g={(0,0)}:=fun g=>by
   by_cases h:(0,0)∈aK g
   . right;ext p;simp only [mem_singleton]
     constructor
     . intro hp;have:=bc.mp hp;exact Prod.ext (by omega) (by omega)
     . rintro rfl;exact h
   . left;ext p;simp only [notMem_empty,iff_false]
     intro hp;have:=bc.mp hp;have:p=(0,0):=Prod.ext (by omega) (by omega);subst this;exact h hp
 rw [gm (fun _=>True) (fun g=>aK g=∅∨aK g={(0,0)})
   (fun g _ _ _=>by simp [qj g])]
 rw [gl _ _ mP,hZ (m:=3) (by omega) hcm];have gz:([aD.intOpt]).length+2=3:=rfl;have gA:([aD.intZero]).length+2=3:=rfl;have hk1:bR 3 (fun g=>aK g={(0,0)})=bG (ax [.intOpt]) (ax [.intOpt]) (ax [.intOpt]) (ax [.intOpt]) 1 -
     bG (ax [.intZero]) (ax [.intZero]) (ax [.intZero]) (ax [.intZero]) 1:=by
   rw [eb (m:=3) (by omega) hcm _ _ _ _ gz gz gz gz 1 {(0,0)} (by simp)];rw [eb (m:=3) (by omega) hcm _ _ _ _ gA gA gA gA 1 {(0,0)} (by simp)];rw [← sum_sub_distrib];unfold bR;refine sum_congr rfl fun g _=>?_;have pD:∀ s,au [aD.intOpt] s=1:=fun s=>dP (fun k=>by fin_cases k;decide) s;have pF:∀ s,au [aD.intZero] s=1:=fun s=>dP (fun k=>by fin_cases k;decide) s;simp only [pD,pF,mul_one,Nat.cast_one]
   by_cases hs:aK g={(0,0)}
   . have mh:g ⟨3,cb _⟩ ⟨3,cb _⟩=true:=by
       have k8:(0,0)∈aK g:=by rw [hs];simp
       exact (bc.mp k8).2.2.2.2
     have n9:bQ g=(g ⟨2,aG _⟩ ⟨2,aG _⟩).toNat+(g ⟨2,aG _⟩ ⟨4,cg _⟩).toNat+(g ⟨4,cg _⟩ ⟨4,cg _⟩).toNat+(g ⟨4,cg _⟩ ⟨2,aG _⟩).toNat+aj [.intOpt] (ae gz (bj g))+aj [.intOpt] (ae gz (bn g))+aj [.intOpt] (ae gz (bq g))+aj [.intOpt] (ae gz (bx g))+1:=by
       rw [cZ (m:=3) (by omega) g,hs,card_singleton];unfold eO aj ae bj bn bq bx gJ;simp
     have nG :
         (∀ k:Fin 1,aJ ([aD.intZero].get k) (g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin 1,aJ ([aD.intZero].get k) (g ⟨5,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+3,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+2,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin 1,aJ ([aD.intZero].get k) (g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩) (g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩))->(∀ k:Fin 1,aJ ([aD.intZero].get k) (g ⟨k.val+3,by omega⟩ ⟨5,by omega⟩) (g ⟨k.val+3,by omega⟩ ⟨4,cg _⟩) (g ⟨k.val+2,by omega⟩ ⟨4,cg _⟩) (g ⟨k.val+4,by omega⟩ ⟨4,cg _⟩))->bQ g=(g ⟨2,aG _⟩ ⟨2,aG _⟩).toNat+(g ⟨2,aG _⟩ ⟨4,cg _⟩).toNat+(g ⟨4,cg _⟩ ⟨4,cg _⟩).toNat+(g ⟨4,cg _⟩ ⟨2,aG _⟩).toNat+aj [.intZero] (ae gA (bj g))+aj [.intZero] (ae gA (bn g))+aj [.intZero] (ae gA (bq g))+aj [.intZero] (ae gA (bx g))+1:=by
       intro hT hB hL hR;have zT:g 2 3=false:=hT 0;have zB:g 4 3=false:=hB 0;have zL:g 3 2=false:=hL 0;have zR:g 3 4=false:=hR 0;rw [cZ (m:=3) (by omega) g,hs,card_singleton];unfold eO aj ae gJ;simp [zT,zB,zL,zR]
     rw [ea (m:=3) (by omega) g _ _ _ _ gz gz gz gz 1 (by omega) (fun _ _ _ _=>n9)];rw [ea (m:=3) (by omega) g _ _ _ _ gA gA gA gA 1 (by omega) nG];have nE:(∃ q,bU (⟨3,cb _⟩,⟨3,cb _⟩) q∧g q.1 q.2=true)↔(g ⟨2,aG _⟩ ⟨3,cb _⟩=true∨g ⟨4,cg _⟩ ⟨3,cb _⟩=true∨g ⟨3,cb _⟩ ⟨2,aG _⟩=true∨g ⟨3,cb _⟩ ⟨4,cg _⟩=true):=aE g ⟨3,cb _⟩ ⟨3,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true
     have nB:(¬(g ⟨2,aG _⟩ ⟨3,cb _⟩=true∨g ⟨4,cg _⟩ ⟨3,cb _⟩=true∨g ⟨3,cb _⟩ ⟨2,aG _⟩=true∨g ⟨3,cb _⟩ ⟨4,cg _⟩=true))↔(g ⟨2,aG _⟩ ⟨3,cb _⟩=false∧g ⟨4,cg _⟩ ⟨3,cb _⟩=false∧g ⟨3,cb _⟩ ⟨2,aG _⟩=false∧g ⟨3,cb _⟩ ⟨4,cg _⟩=false):=by
       cases g ⟨2,aG _⟩ ⟨3,cb _⟩ <;> cases g ⟨4,cg _⟩ ⟨3,cb _⟩ <;>
         cases g ⟨3,cb _⟩ ⟨2,aG _⟩ <;> cases g ⟨3,cb _⟩ ⟨4,cg _⟩ <;> decide
     have lx:(aW g∧bg g∧bQ g≤ 3∧aK g={(0,0)})↔(ca (by omega) g∧bQ g≤ 3∧(g ⟨2,aG _⟩ ⟨3,cb _⟩=true∨g ⟨4,cg _⟩ ⟨3,cb _⟩=true∨g ⟨3,cb _⟩ ⟨2,aG _⟩=true∨g ⟨3,cb _⟩ ⟨4,cg _⟩=true)):=by
       rw [← and_assoc,eh (m:=3) (by omega) g];constructor
       . rintro ⟨⟨hb,_,kN⟩,hc,_⟩
         have h00:(0,0)∈aK g:=by rw [hs];simp
         exact ⟨hb,hc,nE.mp (kN (0,0) h00)⟩
       . rintro ⟨hb,hc,hn⟩
         refine ⟨⟨hb,fun k=>?_,fun p hp=>?_⟩,hc,hs⟩
         . have hk0:k.val=0:=by have:=k.isLt;omega
           have h33':g ⟨3,cb _⟩ ⟨k.val+3,by omega⟩=true:=by convert mh using 2;ext;dsimp only;omega
           have h33'':g ⟨k.val+3,by omega⟩ ⟨3,cb _⟩=true:=by convert mh using 2;ext;dsimp only;omega
           exact ⟨fun _=>Or.inr (Or.inr (Or.inr h33')),fun _=>Or.inr (Or.inr (Or.inr h33')),fun _=>Or.inr (Or.inr (Or.inr h33'')),fun _=>Or.inr (Or.inr (Or.inr h33''))⟩
         . rw [hs,mem_singleton] at hp;subst hp
           exact nE.mpr hn
     have mE:(aK g={(0,0)}∧ca (by omega) g∧bQ g≤ 3∧(∀ k:Fin [aD.intOpt].length,aJ ([aD.intOpt].get k) (g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin [aD.intOpt].length,aJ ([aD.intOpt].get k) (g ⟨5,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+3,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+2,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin [aD.intOpt].length,aJ ([aD.intOpt].get k) (g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩) (g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩))∧(∀ k:Fin [aD.intOpt].length,aJ ([aD.intOpt].get k) (g ⟨k.val+3,by omega⟩ ⟨5,by omega⟩) (g ⟨k.val+3,by omega⟩ ⟨4,cg _⟩) (g ⟨k.val+2,by omega⟩ ⟨4,cg _⟩) (g ⟨k.val+4,by omega⟩ ⟨4,cg _⟩)))↔(ca (by omega) g∧bQ g≤ 3):=by
       constructor
       . rintro ⟨_,hb,hc,_⟩;exact ⟨hb,hc⟩
       . rintro ⟨hb,hc⟩
         exact ⟨hs,hb,hc,fun k=>by fin_cases k;trivial,fun k=>by fin_cases k;trivial,fun k=>by fin_cases k;trivial,fun k=>by fin_cases k;trivial⟩
     have ma:(aK g={(0,0)}∧ca (by omega) g∧bQ g≤ 3∧(∀ k:Fin [aD.intZero].length,aJ ([aD.intZero].get k) (g ⟨1,bY _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+2,by omega⟩) (g ⟨2,aG _⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin [aD.intZero].length,aJ ([aD.intZero].get k) (g ⟨5,by omega⟩ ⟨k.val+3,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+3,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+2,by omega⟩) (g ⟨4,cg _⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin [aD.intZero].length,aJ ([aD.intZero].get k) (g ⟨k.val+3,by omega⟩ ⟨1,bY _⟩) (g ⟨k.val+3,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aG _⟩) (g ⟨k.val+4,by omega⟩ ⟨2,aG _⟩))∧(∀ k:Fin [aD.intZero].length,aJ ([aD.intZero].get k) (g ⟨k.val+3,by omega⟩ ⟨5,by omega⟩) (g ⟨k.val+3,by omega⟩ ⟨4,cg _⟩) (g ⟨k.val+2,by omega⟩ ⟨4,cg _⟩) (g ⟨k.val+4,by omega⟩ ⟨4,cg _⟩)))↔(ca (by omega) g∧bQ g≤ 3∧g ⟨2,aG _⟩ ⟨3,cb _⟩=false∧g ⟨4,cg _⟩ ⟨3,cb _⟩=false∧g ⟨3,cb _⟩ ⟨2,aG _⟩=false∧g ⟨3,cb _⟩ ⟨4,cg _⟩=false):=by
       constructor
       . rintro ⟨_,hb,hc,hT,hB,hL,hR⟩
         exact ⟨hb,hc,hT 0,hB 0,hL 0,hR 0⟩
       . rintro ⟨hb,hc,zT,zB,zL,zR⟩
         exact ⟨hs,hb,hc,fun k=>by fin_cases k;exact zT,fun k=>by fin_cases k;exact zB,fun k=>by fin_cases k;exact zL,fun k=>by fin_cases k;exact zR⟩
     simp only [lx,mE,ma]
     by_cases hb:ca (by omega) g∧bQ g≤ 3
     . by_cases hn:g ⟨2,aG _⟩ ⟨3,cb _⟩=true∨g ⟨4,cg _⟩ ⟨3,cb _⟩=true∨g ⟨3,cb _⟩ ⟨2,aG _⟩=true∨g ⟨3,cb _⟩ ⟨4,cg _⟩=true
       . have hnf:=mt nB.mpr (not_not.mpr hn)
         rw [if_pos ⟨hb.1,hb.2,hn⟩,if_pos hb,if_neg (fun h=>hnf ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩)];ring
       . have hf:=nB.mp hn
         rw [if_neg (fun h=>hn h.2.2),if_pos hb,if_pos ⟨hb.1,hb.2,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2⟩];ring
     . rw [if_neg (fun h=>hb ⟨h.1,h.2.1⟩),if_neg hb,if_neg (fun h=>hb ⟨h.1,h.2.1⟩)];ring
   . rw [if_neg (fun h=>hs h.2.2.2),if_neg (fun h=>hs h.1),if_neg (fun h=>hs h.1)];ring
 rw [hk1,show bl (3-2)=[.plain] from rfl];have jW:∀ (md:aD) (stepFn:ej->ej)
     (fF:∀ f,stepFn (bL f)=bL (eU md f)) (o3:cz [md]=1) (cE:ℕ),bM (bZ fun brLi cc=>cT (stepFn (d4 brLi cc))) (ax [md]) cE:=by
   intro md stepFn fF o3 cE cA c6 cc cY a0 a1 ec ha hec _;refine ff _ (ax [md]) (fun kK lv kO lC=>?_)
     (fun kK lv kO lC x y z hxyz=>?_) cA c6 cc cY (by omega) (by omega)
   . rw [gc kK kO,fF,fj]
     exact congrArg ap (funext fun x=>funext fun y=>funext fun z=>bO kK lv kO lC [md] x y z)
   . rw [← bO]
     calc dr (ds [md] (dj kK kO)) lv lC x y z
        ≤ cz [md]*([md].length+2) ^ (x+y+z):=eF ..
       _≤ 1*3 ^ 5:=by
           rw [o3];have:3 ^ (x+y+z)≤ 3 ^ 5:=Nat.pow_le_pow_right (by omega) hxyz;simpa using this
       _< B1:=by decide
 exact iI _ _ _ (cP _) (cP _) (cP _) f5
   (jW .plain gZ jh rfl 0)
   (jW .intOpt gr iU rfl 1)
   (jW .intZero fJ iu rfl 1)
lemma kS {r3 r2 r1 r0:ℕ} (h3:r3< 16) (h2:r2< 16) (h1:r1< 16) (h0:r0< 16) :
   let ad:=16*(16*(16*r3+r2)+r1)+r0
   (ab ad 0 0,ab ad 0 1,ab ad 0 2,ab ad 0 3)=cI r0∧(ab ad 1 0,ab ad 1 1,ab ad 1 2,ab ad 1 3)=cI r1∧(ab ad 2 0,ab ad 2 1,ab ad 2 2,ab ad 2 3)=cI r2∧(ab ad 3 0,ab ad 3 1,ab ad 3 2,ab ad 3 3)=cI r3:=by
 have hb:∀ r< 16,cI r=(r % 2,r / 2 % 2,r / 4 % 2,r / 8 % 2):=by
   intro r hr;interval_cases r <;> rfl
 rw [hb r0 h0,hb r1 h1,hb r2 h2,hb r3 h3];unfold ab mg;simp only [aF,cV,ik,il,Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩⟩
lemma dm {r3 r2 r1 r0:ℕ} (h3:r3< 16) (h2:r2< 16) (h1:r1< 16) (h0:r0< 16) :
   ar (16*(16*(16*r3+r2)+r1)+r0)=(kT r3 r2&&kU r3 r2 r1&&mi r3 r2 r1 r0):=by
 have hc:=kS h3 h2 h1 h0;dsimp only at hc;obtain ⟨e0,e1,e2,e3⟩:=hc;unfold ar ao kT kU mi gY
 generalize cI r0=t0 at e0 ⊢
 generalize cI r1=t1 at e1 ⊢
 generalize cI r2=t2 at e2 ⊢
 generalize cI r3=t3 at e3 ⊢
 rcases t0 with ⟨a0,a1,a2,a3⟩;rcases t1 with ⟨b0,b1,b2,b3⟩;rcases t2 with ⟨c0,c1,c2,c3⟩;rcases t3 with ⟨d0,d1,d2,d3⟩;simp only [Prod.mk.injEq] at e0 e1 e2 e3;simp only [e0.1,e0.2.1,e0.2.2.1,e0.2.2.2,e1.1,e1.2.1,e1.2.2.1,e1.2.2.2,e2.1,e2.2.1,e2.2.2.1,e2.2.2.2,e3.1,e3.2.1,e3.2.2.1,e3.2.2.2];apply Bool.eq_iff_iff.mpr;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,aF];constructor
 . rintro ⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩
   exact ⟨⟨⟨hC,hD⟩,by omega,by omega⟩,⟨⟨⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩⟩
 . rintro ⟨⟨⟨hC,hD⟩,_,_⟩,⟨⟨⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩⟩
   exact ⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩
lemma gp (k:ℕ) :
   List.range (16*k)=(List.range k).flatMap fun q=>(List.range 16).map fun r=>16*q+r:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [Nat.mul_succ,List.range_add,ih,List.range_succ (n:=k),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
theorem eG:((List.range 65536).filter ar)=aV:=by
 rw [← j3]
 have h65:List.range 65536=(List.range 16).flatMap fun r3=>(List.range 16).flatMap fun r2=>(List.range 16).flatMap fun r1=>(List.range 16).map fun r0=>16*(16*(16*r3+r2)+r1)+r0:=by
   rw [show 65536=16*4096 by rfl,gp,
       show 4096=16*256 by rfl,gp,
       show 256=16*16 by rfl,gp]
   simp only [List.flatMap_assoc,List.flatMap_map]
 rw [h65,List.filter_flatMap];unfold hO;refine List.flatMap_congr fun r3 hr3=>?_;rw [List.mem_range] at hr3;rw [List.filter_flatMap];refine List.flatMap_congr fun r2 hr2=>?_;rw [List.mem_range] at hr2
 by_cases hb:kT r3 r2=true
 . rw [if_pos hb,List.filter_flatMap]
   refine List.flatMap_congr fun r1 hr1=>?_;rw [List.mem_range] at hr1
   by_cases hm:kU r3 r2 r1=true
   . rw [if_pos hm,List.filter_map]
     exact congrArg (List.map fun r0=>16*(16*(16*r3+r2)+r1)+r0)
       (List.filter_congr fun r0 hr0=>by
         rw [List.mem_range] at hr0;simp only [Function.comp_def,dm hr3 hr2 hr1 hr0,hb,hm,Bool.true_and])
   . have hmf:kU r3 r2 r1=false:=Bool.eq_false_iff.mpr hm
     rw [if_neg hm,List.filter_map]
     suffices h:List.filter (ar ∘ fun r0=>16*(16*(16*r3+r2)+r1)+r0) (List.range 16)=[] by
       rw [h];rfl
     rw [List.filter_eq_nil_iff];intro r0 hr0;rw [List.mem_range] at hr0;simp [dm hr3 hr2 hr1 hr0,hmf]
 . have hbf:kT r3 r2=false:=Bool.eq_false_iff.mpr hb
   rw [if_neg hb,List.filter_flatMap]
   suffices h:∀ r1∈List.range 16,((List.range 16).map fun r0=>16*(16*(16*r3+r2)+r1)+r0).filter ar=[] by
     rw [List.flatMap_eq_nil_iff];exact h
   intro r1 hr1;rw [List.mem_range] at hr1;rw [List.filter_map]
   suffices h0:List.filter (ar ∘ fun r0=>16*(16*(16*r3+r2)+r1)+r0) (List.range 16)=[] by
     rw [h0];rfl
   rw [List.filter_eq_nil_iff];intro r0 hr0;rw [List.mem_range] at hr0;simp [dm hr3 hr2 hr1 hr0,hbf]
lemma dF {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool) :
   aW x↔BlockSums (m+2) 5 (fun r c=>(x r c).toNat):=by
 have lR:∀ r c:ℕ,(∑ p∈univ.filter (fun p:Fin (m+4) × Fin (m+4)=>r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)),(x p.1 p.2).toNat)=(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)∧x p.1 p.2=true)).card:=by
   intro r c;rw [card_eq_sum_ones,sum_filter,sum_filter];refine sum_congr rfl fun p _=>?_
   by_cases hp:r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)
   . cases x p.1 p.2 <;> simp [hp]
   . have p8:¬(r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)∧x p.1 p.2=true):=fun h=>hp ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
     rw [if_neg hp,if_neg p8]
 constructor
 . intro h r c hr hc
   rw [lR];have h':=h ⟨r,by omega⟩ ⟨c,by omega⟩;rwa [show m+4-2=m+2 by omega] at h'
 . intro h r c
   rw [show m+4-2=m+2 by omega,← lR];exact h r.val c.val (by omega) (by omega)
lemma eE {m:ℕ} (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop) :
   (Nat.card {x:Fin (m+4)->Fin (m+4)->Bool //
     BlockSums (m+2) 5 (fun r c=>(x r c).toNat)∧(∀ p:Fin (m+4) × Fin (m+4),∃ q,Adj p q∧x q.1 q.2=x p.1 p.2)∧(univ.filter fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧x p.1 p.2=true).card≤ 3∧P x}:ℤ)=bR m P:=by
 classical
 rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum];unfold bR;refine sum_congr rfl fun g _=>?_;have mJ:(BlockSums (m+2) 5 (fun r c=>(g r c).toNat)∧(∀ p:Fin (m+4) × Fin (m+4),∃ q,Adj p q∧g q.1 q.2=g p.1 p.2)∧(univ.filter fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧g p.1 p.2=true).card≤ 3∧P g)↔(aW g∧bg g∧bQ g≤ 3∧P g):=⟨fun ⟨hB,hN,hc,hP⟩=>⟨(dF g).mpr hB,hN,hc,hP⟩,fun ⟨hB,hN,hc,hP⟩=>⟨(dF g).mp hB,hN,hc,hP⟩⟩
 by_cases h:aW g∧bg g∧bQ g≤ 3∧P g
 . rw [if_pos (mJ.mpr h),if_pos h];rfl
 . rw [if_neg (mt mJ.mp h),if_neg h];rfl
lemma g8 {v:ℤ} (he:kt=(v,true)) :
   bR 2 (fun _=>True)=v:=by
 have h:=ka eG (congrArg Prod.snd he);rw [h,he]
lemma g9 {v:ℤ} (he:jL=(v,true)) :
   bR 3 (fun _=>True)=v:=by
 have h:=kb eG (congrArg Prod.snd he);rw [h,he]
private theorem solution_aux:OMA.R_oeis_a146126_R2_H3_R1.H1:=by
 refine ⟨?_,?_⟩
 . dsimp only;rw [eE];exact g8 nd
 . dsimp only;rw [eE];exact g9 nf
end OMA.P_oeis_a146126_R2_H3_R1_H1
theorem OMA.solution : OMA.R_oeis_a146126_R2_H3_R1.H1 := OMA.P_oeis_a146126_R2_H3_R1_H1.solution_aux
