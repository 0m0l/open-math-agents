import OMAReductions.R_oeis_a146126_R2_H3_R1

/-!
# Proof of `oeis-a146126.R2.H3.R1.H4` for OEIS A146126

Proves the exact `k_int = 0` counts for `m = 4, ..., 15` via verified
transfer-matrix DP and 4-corner inclusion-exclusion.
-/

namespace OMA.P_oeis_a146126_R2_H3_R1_H4
open OMA.S_oeis_a146126 Finset
def B1:Nat:=1048576
def B6:Nat:=1329227995784915872903807060280344576
def B7:Nat:=1393796574908163946345982392040522594123776
structure bh where (l0 l1 l2 l3 l4 l5:Nat)
def bh.zero:bh:=⟨0,0,0,0,0,0⟩
def bh.add (a b:bh):bh:=⟨Nat.add a.l0 b.l0,Nat.add a.l1 b.l1,Nat.add a.l2 b.l2,Nat.add a.l3 b.l3,Nat.add a.l4 b.l4,Nat.add a.l5 b.l5⟩
def bh.scale (c:Nat) (a:bh):bh:=⟨Nat.mul c a.l0,Nat.mul c a.l1,Nat.mul c a.l2,Nat.mul c a.l3,Nat.mul c a.l4,Nat.mul c a.l5⟩
def bh.isZero (v:bh):Bool:=Nat.beq (Nat.add (Nat.add (Nat.add v.l0 v.l1) (Nat.add v.l2 v.l3)) (Nat.add v.l4 v.l5)) 0
def bh.sh0_1 (a:bh):bh:=⟨Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1,Nat.mul a.l4 B1,Nat.mul a.l5 B1⟩
def bh.sh0_2 (a:bh):bh:=⟨Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6,Nat.mul a.l4 B6,Nat.mul a.l5 B6⟩
def bh.sh0_3 (a:bh):bh:=⟨Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7,Nat.mul a.l4 B7,Nat.mul a.l5 B7⟩
def bh.sh1_0 (a:bh):bh:=⟨0,a.l0,a.l1,a.l2,a.l3,a.l4⟩
def bh.sh1_1 (a:bh):bh:=⟨0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1,Nat.mul a.l4 B1⟩
def bh.sh1_2 (a:bh):bh:=⟨0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6,Nat.mul a.l4 B6⟩
def bh.sh1_3 (a:bh):bh:=⟨0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7,Nat.mul a.l4 B7⟩
def bh.sh2_0 (a:bh):bh:=⟨0,0,a.l0,a.l1,a.l2,a.l3⟩
def bh.sh2_1 (a:bh):bh:=⟨0,0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1,Nat.mul a.l3 B1⟩
def bh.sh2_2 (a:bh):bh:=⟨0,0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6,Nat.mul a.l3 B6⟩
def bh.sh2_3 (a:bh):bh:=⟨0,0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7,Nat.mul a.l3 B7⟩
def bh.sh3_0 (a:bh):bh:=⟨0,0,0,a.l0,a.l1,a.l2⟩
def bh.sh3_1 (a:bh):bh:=⟨0,0,0,Nat.mul a.l0 B1,Nat.mul a.l1 B1,Nat.mul a.l2 B1⟩
def bh.sh3_2 (a:bh):bh:=⟨0,0,0,Nat.mul a.l0 B6,Nat.mul a.l1 B6,Nat.mul a.l2 B6⟩
def bh.sh3_3 (a:bh):bh:=⟨0,0,0,Nat.mul a.l0 B7,Nat.mul a.l1 B7,Nat.mul a.l2 B7⟩
abbrev lA:=bh.add
abbrev lS:=bh.scale
abbrev lZ:=bh.zero
abbrev k5:=bh.sh1_0
abbrev eQ:=bh.sh1_1
abbrev eC:=bh.sh1_2
abbrev kG:=bh.sh2_1
abbrev jJ:=bh.sh2_2
abbrev jw:=bh.sh2_3
abbrev n4:=bh.sh3_3
abbrev nA:=Nat.add
abbrev nM:=Nat.mul
structure fA where (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16:bh)
def fA.zero:fA:=⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ⟩
structure j6 (α:Type) where (x0 x1 x2:α)
structure kF (α:Type) where (x0 x1 x2 x3 x4 x5:α)
def kF.get {α:Type} (a:kF α):Nat->α | 0=>a.x0 | 1=>a.x1 | 2=>a.x2 | 3=>a.x3 | 4=>a.x4 | _=>a.x5
structure gu (α:Type) where (x0 x1 x2 x3 x4 x5 x6:α)
def gu.get {α:Type} (a:gu α):Nat->α | 0=>a.x0 | 1=>a.x1 | 2=>a.x2 | 3=>a.x3 | 4=>a.x4 | 5=>a.x5 | _=>a.x6
structure cn (α:Type) where (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:α)
def cn.getA {α:Type} (a:cn α) (a0 a1:Nat):α:=match a0,a1 with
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
structure bE where (c0 c1 c2 c3:Nat)
def bE.zero:bE:=⟨0,0,0,0⟩
def bE.beq (a b:bE):Bool:=Nat.beq a.c0 b.c0&&Nat.beq a.c1 b.c1&&Nat.beq a.c2 b.c2&&Nat.beq a.c3 b.c3
def bE.sum4 (p:bE):Nat:=Nat.add (Nat.add p.c0 p.c1) (Nat.add p.c2 p.c3)
def cn.zeroPoly:cn bE:=⟨bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero⟩
structure bx where
 nz:Bool
 (m00 m01 m02 m10 m11 m12 m20 m21 m22:bE)
def bx.zero:bx:=⟨false,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero,bE.zero⟩
def bn (a00 a01 a02 a10 a11 a12 a20 a21 a22:bE):bx:=⟨!(Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add a00.sum4 a01.sum4) a02.sum4) a10.sum4) a11.sum4) a12.sum4) a20.sum4) a21.sum4) a22.sum4) 0),a00,a01,a02,a10,a11,a12,a20,a21,a22⟩
def bx.beqTrans (a b:bx):Bool:=a.m00.beq b.m00&&a.m01.beq b.m10&&a.m02.beq b.m20&&a.m10.beq b.m01&&a.m11.beq b.m11&&a.m12.beq b.m21&&a.m20.beq b.m02&&a.m21.beq b.m12&&a.m22.beq b.m22
def cn.zeroMat3:cn bx:=⟨bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero,bx.zero⟩
def cn.beqTransMat3 (a b:cn bx):Bool:=a.x0.beqTrans b.x0&&a.x1.beqTrans b.x1&&a.x2.beqTrans b.x2&&a.x3.beqTrans b.x3&&a.x4.beqTrans b.x4&&a.x5.beqTrans b.x5&&a.x6.beqTrans b.x6&&a.x7.beqTrans b.x7&&a.x8.beqTrans b.x8&&a.x9.beqTrans b.x9&&a.x10.beqTrans b.x10&&a.x11.beqTrans b.x11&&a.x12.beqTrans b.x12&&a.x13.beqTrans b.x13&&a.x14.beqTrans b.x14&&a.x15.beqTrans b.x15&&a.x16.beqTrans b.x16&&a.x17.beqTrans b.x17&&a.x18.beqTrans b.x18&&a.x19.beqTrans b.x19&&a.x20.beqTrans b.x20
def fk (r:Nat):Nat × Nat:=if Nat.beq r 0 then (0,0) else (Nat.mod r B1,Nat.div r B1)
def fU (r:Nat):Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0) else let t:=Nat.div r B1;(Nat.mod r B1,Nat.mod t B1,Nat.div t B1)
def gy (r:Nat):Nat × Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0,0) else let t1:=Nat.div r B1;let t2:=Nat.div t1 B1;(Nat.mod r B1,Nat.mod t1 B1,Nat.mod t2 B1,Nat.div t2 B1)
def iH (r:Nat):Nat × Nat × Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0,0,0) else let t1:=Nat.div r B1;let t2:=Nat.div t1 B1;let t3:=Nat.div t2 B1;(Nat.mod r B1,Nat.mod t1 B1,Nat.mod t2 B1,Nat.mod t3 B1,Nat.div t3 B1)
def jM (r:Nat):Nat × Nat × Nat × Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0,0,0,0) else let t1:=Nat.div r B1;let t2:=Nat.div t1 B1;let t3:=Nat.div t2 B1;let t4:=Nat.div t3 B1;(Nat.mod r B1,Nat.mod t1 B1,Nat.mod t2 B1,Nat.mod t3 B1,Nat.mod t4 B1,Nat.div t4 B1)
def lc (x:Nat):Nat × Nat × Nat:=if Nat.beq x 0 then (0,0,0) else let r0:=fk (Nat.mod x B6);(r0.1,r0.2,Nat.div x B6)
def ld (x:Nat):kF Nat:=if Nat.beq x 0 then ⟨0,0,0,0,0,0⟩ else let r0:=fU (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then ⟨r0.1,r0.2.1,r0.2.2,0,0,0⟩ else let r1:=fk (Nat.mod q1 B6);⟨r0.1,r0.2.1,r0.2.2,r1.1,r1.2,Nat.div q1 B6⟩
def lf (x:Nat):(Nat × Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat) × Nat:=if Nat.beq x 0 then ((0,0,0,0),(0,0,0),(0,0),0) else let r0:=gy (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then (r0,(0,0,0),(0,0),0) else let r1:=fU (Nat.mod q1 B6);let q2:=Nat.div q1 B6;if Nat.beq q2 0 then (r0,r1,(0,0),0) else let r2:=fk (Nat.mod q2 B6);(r0,r1,r2,Nat.div q2 B6)
def lg (x:Nat):(Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat) × Nat:=if Nat.beq x 0 then ((0,0,0,0,0),(0,0,0,0),(0,0,0),(0,0),0) else let r0:=iH (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then (r0,(0,0,0,0),(0,0,0),(0,0),0) else let r1:=gy (Nat.mod q1 B6);let q2:=Nat.div q1 B6;if Nat.beq q2 0 then (r0,r1,(0,0,0),(0,0),0) else let r2:=fU (Nat.mod q2 B6);let q3:=Nat.div q2 B6;if Nat.beq q3 0 then (r0,r1,r2,(0,0),0) else let r3:=fk (Nat.mod q3 B6);(r0,r1,r2,r3,Nat.div q3 B6)
def lh (x:Nat):(Nat × Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat) × Nat:=if Nat.beq x 0 then ((0,0,0,0,0,0),(0,0,0,0,0),(0,0,0,0),(0,0,0),(0,0),0) else let r0:=jM (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then (r0,(0,0,0,0,0),(0,0,0,0),(0,0,0),(0,0),0) else let r1:=iH (Nat.mod q1 B6);let q2:=Nat.div q1 B6;if Nat.beq q2 0 then (r0,r1,(0,0,0,0),(0,0,0),(0,0),0) else let r2:=gy (Nat.mod q2 B6);let q3:=Nat.div q2 B6;if Nat.beq q3 0 then (r0,r1,r2,(0,0,0),(0,0),0) else let r3:=fU (Nat.mod q3 B6);let q4:=Nat.div q3 B6;if Nat.beq q4 0 then (r0,r1,r2,r3,(0,0),0) else let r4:=fk (Nat.mod q4 B6);(r0,r1,r2,r3,r4,Nat.div q4 B6)
def co (v:bh):cn bE:=if v.isZero then cn.zeroPoly else let p1:=lc v.l1;let p2:=ld v.l2;let p3:=lf v.l3;let p4:=lg v.l4;let p5:=lh v.l5;⟨⟨v.l0,p1.1,p2.x0,p3.1.1⟩,⟨p1.2.1,p2.x1,p3.1.2.1,p4.1.2.1⟩,⟨p2.x2,p3.1.2.2.1,p4.1.2.2.1,p5.1.2.2.1⟩,⟨p3.1.2.2.2,p4.1.2.2.2.1,p5.1.2.2.2.1,0⟩,⟨p4.1.2.2.2.2,p5.1.2.2.2.2.1,0,0⟩,⟨p5.1.2.2.2.2.2,0,0,0⟩,⟨p1.2.2,p2.x3,p3.2.1.1,p4.2.1.1⟩,⟨p2.x4,p3.2.1.2.1,p4.2.1.2.1,p5.2.1.2.1⟩,⟨p3.2.1.2.2,p4.2.1.2.2.1,p5.2.1.2.2.1,0⟩,⟨p4.2.1.2.2.2,p5.2.1.2.2.2.1,0,0⟩,⟨p5.2.1.2.2.2.2,0,0,0⟩,⟨p2.x5,p3.2.2.1.1,p4.2.2.1.1,p5.2.2.1.1⟩,⟨p3.2.2.1.2,p4.2.2.1.2.1,p5.2.2.1.2.1,0⟩,⟨p4.2.2.1.2.2,p5.2.2.1.2.2.1,0,0⟩,⟨p5.2.2.1.2.2.2,0,0,0⟩,⟨p3.2.2.2,p4.2.2.2.1.1,p5.2.2.2.1.1,0⟩,⟨p4.2.2.2.1.2,p5.2.2.2.1.2.1,0,0⟩,⟨p5.2.2.2.1.2.2,0,0,0⟩,⟨p4.2.2.2.2,p5.2.2.2.2.1.1,0,0⟩,⟨p5.2.2.2.2.1.2,0,0,0⟩,⟨p5.2.2.2.2.2,0,0,0⟩⟩
def gL (v:fA):fA:=⟨lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16,k5 (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16),k5 (lA (lA (lA (lA v.s0 v.s3) v.s5) v.s9) v.s15),eQ (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8),eQ (lA v.s0 v.s1),eQ (lA v.s15 v.s16),eQ (lA v.s9 v.s11),kG (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8),kG (lA (lA (lA (lA v.s9 v.s11) v.s12) v.s15) v.s16),eC (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16),eC (lA (lA (lA v.s0 v.s1) v.s3) v.s7),jJ (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16),jJ (lA (lA v.s9 v.s10) v.s15),jJ (lA (lA v.s1 v.s2) v.s7),jJ (lA v.s0 v.s3),jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16),n4 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)⟩
def dH (v:fA):gu (j6 bh):=⟨⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8) v.s15) v.s16))) (eC (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (eC (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (eC (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8))) (eC (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (eC (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (eC (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (eC (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (eC (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (eC (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16)) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16))) (eC (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (eC (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (eC (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))⟩,⟨lA (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16)) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (eQ (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (eC (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (eC (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eQ (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (eC (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16))) (jw (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩⟩
def i7 (brLi bO:Nat):fA:=match brLi,bO with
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
| _,_=>fA.zero
abbrev bX:=gu (gu (cn bx))
def cm (a0 a1 a2:j6 bh):cn bx:=if a0.x0.isZero&&a0.x1.isZero&&a0.x2.isZero&&a1.x0.isZero&&a1.x1.isZero&&a1.x2.isZero&&a2.x0.isZero&&a2.x1.isZero&&a2.x2.isZero then cn.zeroMat3 else let u00:=co a0.x0;let u01:=co a0.x1;let u02:=co a0.x2;let u10:=co a1.x0;let u11:=co a1.x1;let u12:=co a1.x2;let u20:=co a2.x0;let u21:=co a2.x1;let u22:=co a2.x2;⟨bn u00.x0 u01.x0 u02.x0 u10.x0 u11.x0 u12.x0 u20.x0 u21.x0 u22.x0,bn u00.x1 u01.x1 u02.x1 u10.x1 u11.x1 u12.x1 u20.x1 u21.x1 u22.x1,bn u00.x2 u01.x2 u02.x2 u10.x2 u11.x2 u12.x2 u20.x2 u21.x2 u22.x2,bn u00.x3 u01.x3 u02.x3 u10.x3 u11.x3 u12.x3 u20.x3 u21.x3 u22.x3,bn u00.x4 u01.x4 u02.x4 u10.x4 u11.x4 u12.x4 u20.x4 u21.x4 u22.x4,bn u00.x5 u01.x5 u02.x5 u10.x5 u11.x5 u12.x5 u20.x5 u21.x5 u22.x5,bn u00.x6 u01.x6 u02.x6 u10.x6 u11.x6 u12.x6 u20.x6 u21.x6 u22.x6,bn u00.x7 u01.x7 u02.x7 u10.x7 u11.x7 u12.x7 u20.x7 u21.x7 u22.x7,bn u00.x8 u01.x8 u02.x8 u10.x8 u11.x8 u12.x8 u20.x8 u21.x8 u22.x8,bn u00.x9 u01.x9 u02.x9 u10.x9 u11.x9 u12.x9 u20.x9 u21.x9 u22.x9,bn u00.x10 u01.x10 u02.x10 u10.x10 u11.x10 u12.x10 u20.x10 u21.x10 u22.x10,bn u00.x11 u01.x11 u02.x11 u10.x11 u11.x11 u12.x11 u20.x11 u21.x11 u22.x11,bn u00.x12 u01.x12 u02.x12 u10.x12 u11.x12 u12.x12 u20.x12 u21.x12 u22.x12,bn u00.x13 u01.x13 u02.x13 u10.x13 u11.x13 u12.x13 u20.x13 u21.x13 u22.x13,bn u00.x14 u01.x14 u02.x14 u10.x14 u11.x14 u12.x14 u20.x14 u21.x14 u22.x14,bn u00.x15 u01.x15 u02.x15 u10.x15 u11.x15 u12.x15 u20.x15 u21.x15 u22.x15,bn u00.x16 u01.x16 u02.x16 u10.x16 u11.x16 u12.x16 u20.x16 u21.x16 u22.x16,bn u00.x17 u01.x17 u02.x17 u10.x17 u11.x17 u12.x17 u20.x17 u21.x17 u22.x17,bn u00.x18 u01.x18 u02.x18 u10.x18 u11.x18 u12.x18 u20.x18 u21.x18 u22.x18,bn u00.x19 u01.x19 u02.x19 u10.x19 u11.x19 u12.x19 u20.x19 u21.x19 u22.x19,bn u00.x20 u01.x20 u02.x20 u10.x20 u11.x20 u12.x20 u20.x20 u21.x20 u22.x20⟩
def dD (t:bX):Bool:=((t.get 0).get 0).beqTransMat3 ((t.get 0).get 0)&&((t.get 0).get 1).beqTransMat3 ((t.get 1).get 0)&&((t.get 0).get 2).beqTransMat3 ((t.get 2).get 0)&&((t.get 0).get 3).beqTransMat3 ((t.get 3).get 0)&&((t.get 0).get 4).beqTransMat3 ((t.get 4).get 0)&&((t.get 0).get 5).beqTransMat3 ((t.get 5).get 0)&&((t.get 0).get 6).beqTransMat3 ((t.get 6).get 0)&&((t.get 1).get 1).beqTransMat3 ((t.get 1).get 1)&&((t.get 1).get 2).beqTransMat3 ((t.get 2).get 1)&&((t.get 1).get 3).beqTransMat3 ((t.get 3).get 1)&&((t.get 1).get 4).beqTransMat3 ((t.get 4).get 1)&&((t.get 1).get 5).beqTransMat3 ((t.get 5).get 1)&&((t.get 1).get 6).beqTransMat3 ((t.get 6).get 1)&&((t.get 2).get 2).beqTransMat3 ((t.get 2).get 2)&&((t.get 2).get 3).beqTransMat3 ((t.get 3).get 2)&&((t.get 2).get 4).beqTransMat3 ((t.get 4).get 2)&&((t.get 2).get 5).beqTransMat3 ((t.get 5).get 2)&&((t.get 2).get 6).beqTransMat3 ((t.get 6).get 2)&&((t.get 3).get 3).beqTransMat3 ((t.get 3).get 3)&&((t.get 3).get 4).beqTransMat3 ((t.get 4).get 3)&&((t.get 3).get 5).beqTransMat3 ((t.get 5).get 3)&&((t.get 3).get 6).beqTransMat3 ((t.get 6).get 3)&&((t.get 4).get 4).beqTransMat3 ((t.get 4).get 4)&&((t.get 4).get 5).beqTransMat3 ((t.get 5).get 4)&&((t.get 4).get 6).beqTransMat3 ((t.get 6).get 4)&&((t.get 5).get 5).beqTransMat3 ((t.get 5).get 5)&&((t.get 5).get 6).beqTransMat3 ((t.get 6).get 5)&&((t.get 6).get 6).beqTransMat3 ((t.get 6).get 6)
structure dw where (vp:fA)
def aK (brLi bO:Nat):dw:=⟨gL (i7 brLi bO)⟩
def aM (st:dw):dw:=⟨gL st.vp⟩
abbrev dh:=gu (j6 dw)
def cQ:dh:=⟨⟨aK 0 0,aK 0 1,aK 0 2⟩,⟨aK 1 0,aK 1 1,aK 1 2⟩,⟨aK 2 0,aK 2 1,aK 2 2⟩,⟨aK 3 0,aK 3 1,aK 3 2⟩,⟨aK 4 0,aK 4 1,aK 4 2⟩,⟨aK 5 0,aK 5 1,aK 5 2⟩,⟨aK 6 0,aK 6 1,aK 6 2⟩⟩
def jC (a:dh):dh:=⟨⟨aM a.x0.x0,aM a.x0.x1,aM a.x0.x2⟩,⟨aM a.x1.x0,aM a.x1.x1,aM a.x1.x2⟩,⟨aM a.x2.x0,aM a.x2.x1,aM a.x2.x2⟩,⟨aM a.x3.x0,aM a.x3.x1,aM a.x3.x2⟩,⟨aM a.x4.x0,aM a.x4.x1,aM a.x4.x2⟩,⟨aM a.x5.x0,aM a.x5.x1,aM a.x5.x2⟩,⟨aM a.x6.x0,aM a.x6.x1,aM a.x6.x2⟩⟩
def da (a:dh) (sel:dw->gu (j6 bh)):bX:=let row:=fun (r:j6 dw)=>let f0:=sel r.x0;let f1:=sel r.x1;let f2:=sel r.x2;⟨cm f0.x0 f1.x0 f2.x0,cm f0.x1 f1.x1 f2.x1,cm f0.x2 f1.x2 f2.x2,cm f0.x3 f1.x3 f2.x3,cm f0.x4 f1.x4 f2.x4,cm f0.x5 f1.x5 f2.x5,cm f0.x6 f1.x6 f2.x6⟩;⟨row a.x0,row a.x1,row a.x2,row a.x3,row a.x4,row a.x5,row a.x6⟩
def gD (t b l r:bx):Nat × Nat:=let mK:=nM t.m00.c0 r.m00.c0;let mV:=nM b.m00.c0 l.m00.c0;let mZ:=nM t.m02.c0 r.m20.c0;let mQ:=nM b.m20.c0 l.m02.c0;let mD:=nA (nA (nA (nM t.m00.c0 r.m00.c1) (nM t.m00.c1 r.m00.c0)) (nM t.m02.c0 r.m10.c0)) (nM t.m01.c0 r.m20.c0);let mm:=nA (nA (nA (nM b.m00.c0 l.m00.c1) (nM b.m00.c1 l.m00.c0)) (nM b.m20.c0 l.m01.c0)) (nM b.m10.c0 l.m02.c0);let nh:=nA (nM t.m02.c0 r.m20.c1) (nM t.m02.c1 r.m20.c0);let no:=nA (nM b.m20.c0 l.m02.c1) (nM b.m20.c1 l.m02.c0);let nm:=nA (nA (nA (nA (nM t.m00.c0 r.m00.c2) (nM t.m00.c1 r.m00.c1)) (nM t.m00.c2 r.m00.c0)) (nA (nM t.m02.c0 r.m10.c1) (nM t.m02.c1 r.m10.c0))) (nA (nM t.m01.c0 r.m20.c1) (nM t.m01.c1 r.m20.c0));let nl:=nA (nA (nA (nA (nM b.m00.c0 l.m00.c2) (nM b.m00.c1 l.m00.c1)) (nM b.m00.c2 l.m00.c0)) (nA (nM b.m20.c0 l.m01.c1) (nM b.m20.c1 l.m01.c0))) (nA (nM b.m10.c0 l.m02.c1) (nM b.m10.c1 l.m02.c0));let a01:=nM t.m00.c0 r.m01.c0;let p01:=nA (nA (nA (nM t.m00.c0 r.m01.c1) (nM t.m00.c1 r.m01.c0)) (nM t.m02.c0 r.m11.c0)) (nM t.m01.c0 r.m21.c0);let n01:=nM t.m02.c0 r.m21.c0;let c01:=nM b.m02.c0 l.m00.c0;let q01:=nA (nA (nA (nM b.m02.c0 l.m00.c1) (nM b.m02.c1 l.m00.c0)) (nM b.m22.c0 l.m01.c0)) (nM b.m12.c0 l.m02.c0);let m01:=nM b.m22.c0 l.m02.c0;let a02:=nM t.m00.c0 r.m02.c0;let p02:=nA (nA (nA (nM t.m00.c0 r.m02.c1) (nM t.m00.c1 r.m02.c0)) (nM t.m02.c0 r.m12.c0)) (nM t.m01.c0 r.m22.c0);let n02:=nM t.m02.c0 r.m22.c0;let c02:=nM b.m01.c0 l.m00.c0;let q02:=nA (nA (nA (nM b.m01.c0 l.m00.c1) (nM b.m01.c1 l.m00.c0)) (nM b.m21.c0 l.m01.c0)) (nM b.m11.c0 l.m02.c0);let m02:=nM b.m21.c0 l.m02.c0;let a03:=nM t.m00.c0 r.m02.c0;let p03:=nA (nA (nA (nM t.m00.c0 r.m02.c1) (nM t.m00.c1 r.m02.c0)) (nM t.m02.c0 r.m12.c0)) (nM t.m01.c0 r.m22.c0);let n03:=nM t.m02.c0 r.m22.c0;let c03:=nM b.m02.c0 l.m00.c0;let q03:=nA (nA (nA (nM b.m02.c0 l.m00.c1) (nM b.m02.c1 l.m00.c0)) (nM b.m22.c0 l.m01.c0)) (nM b.m12.c0 l.m02.c0);let m03:=nM b.m22.c0 l.m02.c0;let a10:=nM t.m20.c0 r.m00.c0;let p10:=nA (nA (nA (nM t.m20.c0 r.m00.c1) (nM t.m20.c1 r.m00.c0)) (nM t.m22.c0 r.m10.c0)) (nM t.m21.c0 r.m20.c0);let n10:=nM t.m22.c0 r.m20.c0;let c10:=nM b.m00.c0 l.m10.c0;let q10:=nA (nA (nA (nM b.m00.c0 l.m10.c1) (nM b.m00.c1 l.m10.c0)) (nM b.m20.c0 l.m11.c0)) (nM b.m10.c0 l.m12.c0);let m10:=nM b.m20.c0 l.m12.c0;let a20:=nM t.m10.c0 r.m00.c0;let p20:=nA (nA (nA (nM t.m10.c0 r.m00.c1) (nM t.m10.c1 r.m00.c0)) (nM t.m12.c0 r.m10.c0)) (nM t.m11.c0 r.m20.c0);let n20:=nM t.m12.c0 r.m20.c0;let c20:=nM b.m00.c0 l.m20.c0;let q20:=nA (nA (nA (nM b.m00.c0 l.m20.c1) (nM b.m00.c1 l.m20.c0)) (nM b.m20.c0 l.m21.c0)) (nM b.m10.c0 l.m22.c0);let m20:=nM b.m20.c0 l.m22.c0;let a30:=nM t.m20.c0 r.m00.c0;let p30:=nA (nA (nA (nM t.m20.c0 r.m00.c1) (nM t.m20.c1 r.m00.c0)) (nM t.m22.c0 r.m10.c0)) (nM t.m21.c0 r.m20.c0);let n30:=nM t.m22.c0 r.m20.c0;let c30:=nM b.m00.c0 l.m20.c0;let q30:=nA (nA (nA (nM b.m00.c0 l.m20.c1) (nM b.m00.c1 l.m20.c0)) (nM b.m20.c0 l.m21.c0)) (nM b.m10.c0 l.m22.c0);let m30:=nM b.m20.c0 l.m22.c0;(nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nM mK nl) (nM mD mm)) (nM nm mV)) (nM mZ mQ)) (nA (nM a01 q01) (nM p01 c01))) (nA (nM a02 q02) (nM p02 c02))) (nA (nM a03 m03) (nM n03 c03))) (nA (nM a10 q10) (nM p10 c10))) (nM (nM t.m20.c0 r.m01.c0) (nM b.m02.c0 l.m10.c0))) (nM (nM t.m20.c0 r.m02.c0) (nM b.m01.c0 l.m10.c0))) (nA (nM a20 q20) (nM p20 c20))) (nM (nM t.m10.c0 r.m01.c0) (nM b.m02.c0 l.m20.c0))) (nM (nM t.m10.c0 r.m02.c0) (nM b.m01.c0 l.m20.c0))) (nA (nM a30 m30) (nM n30 c30))) (nM (nM t.m20.c0 r.m02.c0) (nM b.m02.c0 l.m20.c0)),nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nM mK no) (nM mD mQ)) (nM mZ mm)) (nM nh mV)) (nA (nM a01 m01) (nM n01 c01))) (nA (nM a02 m02) (nM n02 c02))) (nA (nM a03 q03) (nM p03 c03))) (nA (nM a10 m10) (nM n10 c10))) (nM (nM t.m20.c0 r.m02.c0) (nM b.m02.c0 l.m10.c0))) (nA (nM a20 m20) (nM n20 c20))) (nM (nM t.m10.c0 r.m02.c0) (nM b.m02.c0 l.m20.c0))) (nA (nM a30 q30) (nM p30 c30))) (nM (nM t.m20.c0 r.m01.c0) (nM b.m02.c0 l.m20.c0))) (nM (nM t.m20.c0 r.m02.c0) (nM b.m01.c0 l.m20.c0)))
def gE (t b l r:bx):Nat × Nat:=let mK:=nM t.m00.c0 r.m00.c0;let mV:=nM b.m00.c0 l.m00.c0;let mZ:=nM t.m02.c0 r.m20.c0;let mQ:=nM b.m20.c0 l.m02.c0;let mD:=nA (nA (nA (nM t.m00.c0 r.m00.c1) (nM t.m00.c1 r.m00.c0)) (nM t.m02.c0 r.m10.c0)) (nM t.m01.c0 r.m20.c0);let mm:=nA (nA (nA (nM b.m00.c0 l.m00.c1) (nM b.m00.c1 l.m00.c0)) (nM b.m20.c0 l.m01.c0)) (nM b.m10.c0 l.m02.c0);let nh:=nA (nM t.m02.c0 r.m20.c1) (nM t.m02.c1 r.m20.c0);let no:=nA (nM b.m20.c0 l.m02.c1) (nM b.m20.c1 l.m02.c0);let nm:=nA (nA (nA (nA (nM t.m00.c0 r.m00.c2) (nM t.m00.c1 r.m00.c1)) (nM t.m00.c2 r.m00.c0)) (nA (nM t.m02.c0 r.m10.c1) (nM t.m02.c1 r.m10.c0))) (nA (nM t.m01.c0 r.m20.c1) (nM t.m01.c1 r.m20.c0));let nl:=nA (nA (nA (nA (nM b.m00.c0 l.m00.c2) (nM b.m00.c1 l.m00.c1)) (nM b.m00.c2 l.m00.c0)) (nA (nM b.m20.c0 l.m01.c1) (nM b.m20.c1 l.m01.c0))) (nA (nM b.m10.c0 l.m02.c1) (nM b.m10.c1 l.m02.c0));let pl:=nA (nA (nM t.m02.c0 r.m20.c2) (nM t.m02.c1 r.m20.c1)) (nM t.m02.c2 r.m20.c0);let pC:=nA (nA (nM b.m20.c0 l.m02.c2) (nM b.m20.c1 l.m02.c1)) (nM b.m20.c2 l.m02.c0);let pp:=nA (nA (nA (nA (nA (nM t.m00.c0 r.m00.c3) (nM t.m00.c1 r.m00.c2)) (nM t.m00.c2 r.m00.c1)) (nM t.m00.c3 r.m00.c0)) (nA (nA (nM t.m02.c0 r.m10.c2) (nM t.m02.c1 r.m10.c1)) (nM t.m02.c2 r.m10.c0))) (nA (nA (nM t.m01.c0 r.m20.c2) (nM t.m01.c1 r.m20.c1)) (nM t.m01.c2 r.m20.c0));let pn:=nA (nA (nA (nA (nA (nM b.m00.c0 l.m00.c3) (nM b.m00.c1 l.m00.c2)) (nM b.m00.c2 l.m00.c1)) (nM b.m00.c3 l.m00.c0)) (nA (nA (nM b.m20.c0 l.m01.c2) (nM b.m20.c1 l.m01.c1)) (nM b.m20.c2 l.m01.c0))) (nA (nA (nM b.m10.c0 l.m02.c2) (nM b.m10.c1 l.m02.c1)) (nM b.m10.c2 l.m02.c0));let oL:=nM t.m00.c0 r.m01.c0;let o0:=nM b.m02.c0 l.m00.c0;let oj:=nM t.m02.c0 r.m21.c0;let ov:=nM b.m22.c0 l.m02.c0;let oA:=nA (nA (nA (nM t.m00.c0 r.m01.c1) (nM t.m00.c1 r.m01.c0)) (nM t.m02.c0 r.m11.c0)) (nM t.m01.c0 r.m21.c0);let o9:=nA (nA (nA (nM b.m02.c0 l.m00.c1) (nM b.m02.c1 l.m00.c0)) (nM b.m22.c0 l.m01.c0)) (nM b.m12.c0 l.m02.c0);let pX:=nA (nM t.m02.c0 r.m21.c1) (nM t.m02.c1 r.m21.c0);let qa:=nA (nM b.m22.c0 l.m02.c1) (nM b.m22.c1 l.m02.c0);let qp:=nA (nA (nA (nA (nM t.m00.c0 r.m01.c2) (nM t.m00.c1 r.m01.c1)) (nM t.m00.c2 r.m01.c0)) (nA (nM t.m02.c0 r.m11.c1) (nM t.m02.c1 r.m11.c0))) (nA (nM t.m01.c0 r.m21.c1) (nM t.m01.c1 r.m21.c0));let pI:=nA (nA (nA (nA (nM b.m02.c0 l.m00.c2) (nM b.m02.c1 l.m00.c1)) (nM b.m02.c2 l.m00.c0)) (nA (nM b.m22.c0 l.m01.c1) (nM b.m22.c1 l.m01.c0))) (nA (nM b.m12.c0 l.m02.c1) (nM b.m12.c1 l.m02.c0));let oW:=nM t.m00.c0 r.m02.c0;let pa:=nM b.m01.c0 l.m00.c0;let oT:=nM t.m02.c0 r.m22.c0;let o7:=nM b.m21.c0 l.m02.c0;let oU:=nA (nA (nA (nM t.m00.c0 r.m02.c1) (nM t.m00.c1 r.m02.c0)) (nM t.m02.c0 r.m12.c0)) (nM t.m01.c0 r.m22.c0);let oq:=nA (nA (nA (nM b.m01.c0 l.m00.c1) (nM b.m01.c1 l.m00.c0)) (nM b.m21.c0 l.m01.c0)) (nM b.m11.c0 l.m02.c0);let ql:=nA (nM t.m02.c0 r.m22.c1) (nM t.m02.c1 r.m22.c0);let qh:=nA (nM b.m21.c0 l.m02.c1) (nM b.m21.c1 l.m02.c0);let qg:=nA (nA (nA (nA (nM t.m00.c0 r.m02.c2) (nM t.m00.c1 r.m02.c1)) (nM t.m00.c2 r.m02.c0)) (nA (nM t.m02.c0 r.m12.c1) (nM t.m02.c1 r.m12.c0))) (nA (nM t.m01.c0 r.m22.c1) (nM t.m01.c1 r.m22.c0));let pY:=nA (nA (nA (nA (nM b.m01.c0 l.m00.c2) (nM b.m01.c1 l.m00.c1)) (nM b.m01.c2 l.m00.c0)) (nA (nM b.m21.c0 l.m01.c1) (nM b.m21.c1 l.m01.c0))) (nA (nM b.m11.c0 l.m02.c1) (nM b.m11.c1 l.m02.c0));let oO:=nM t.m00.c0 r.m02.c0;let oI:=nM b.m02.c0 l.m00.c0;let og:=nM t.m02.c0 r.m22.c0;let oi:=nM b.m22.c0 l.m02.c0;let on:=nA (nA (nA (nM t.m00.c0 r.m02.c1) (nM t.m00.c1 r.m02.c0)) (nM t.m02.c0 r.m12.c0)) (nM t.m01.c0 r.m22.c0);let oz:=nA (nA (nA (nM b.m02.c0 l.m00.c1) (nM b.m02.c1 l.m00.c0)) (nM b.m22.c0 l.m01.c0)) (nM b.m12.c0 l.m02.c0);let pQ:=nA (nM t.m02.c0 r.m22.c1) (nM t.m02.c1 r.m22.c0);let pM:=nA (nM b.m22.c0 l.m02.c1) (nM b.m22.c1 l.m02.c0);let pU:=nA (nA (nA (nA (nM t.m00.c0 r.m02.c2) (nM t.m00.c1 r.m02.c1)) (nM t.m00.c2 r.m02.c0)) (nA (nM t.m02.c0 r.m12.c1) (nM t.m02.c1 r.m12.c0))) (nA (nM t.m01.c0 r.m22.c1) (nM t.m01.c1 r.m22.c0));let py:=nA (nA (nA (nA (nM b.m02.c0 l.m00.c2) (nM b.m02.c1 l.m00.c1)) (nM b.m02.c2 l.m00.c0)) (nA (nM b.m22.c0 l.m01.c1) (nM b.m22.c1 l.m01.c0))) (nA (nM b.m12.c0 l.m02.c1) (nM b.m12.c1 l.m02.c0));let n9:=nM t.m20.c0 r.m00.c0;let oC:=nM b.m00.c0 l.m10.c0;let oe:=nM t.m22.c0 r.m20.c0;let od:=nM b.m20.c0 l.m12.c0;let oH:=nA (nA (nA (nM t.m20.c0 r.m00.c1) (nM t.m20.c1 r.m00.c0)) (nM t.m22.c0 r.m10.c0)) (nM t.m21.c0 r.m20.c0);let oD:=nA (nA (nA (nM b.m00.c0 l.m10.c1) (nM b.m00.c1 l.m10.c0)) (nM b.m20.c0 l.m11.c0)) (nM b.m10.c0 l.m12.c0);let pH:=nA (nM t.m22.c0 r.m20.c1) (nM t.m22.c1 r.m20.c0);let pA:=nA (nM b.m20.c0 l.m12.c1) (nM b.m20.c1 l.m12.c0);let pk:=nA (nA (nA (nA (nM t.m20.c0 r.m00.c2) (nM t.m20.c1 r.m00.c1)) (nM t.m20.c2 r.m00.c0)) (nA (nM t.m22.c0 r.m10.c1) (nM t.m22.c1 r.m10.c0))) (nA (nM t.m21.c0 r.m20.c1) (nM t.m21.c1 r.m20.c0));let qe:=nA (nA (nA (nA (nM b.m00.c0 l.m10.c2) (nM b.m00.c1 l.m10.c1)) (nM b.m00.c2 l.m10.c0)) (nA (nM b.m20.c0 l.m11.c1) (nM b.m20.c1 l.m11.c0))) (nA (nM b.m10.c0 l.m12.c1) (nM b.m10.c1 l.m12.c0));let a11:=nM t.m20.c0 r.m01.c0;let p11:=nA (nA (nA (nM t.m20.c0 r.m01.c1) (nM t.m20.c1 r.m01.c0)) (nM t.m22.c0 r.m11.c0)) (nM t.m21.c0 r.m21.c0);let n11:=nM t.m22.c0 r.m21.c0;let c11:=nM b.m02.c0 l.m10.c0;let q11:=nA (nA (nA (nM b.m02.c0 l.m10.c1) (nM b.m02.c1 l.m10.c0)) (nM b.m22.c0 l.m11.c0)) (nM b.m12.c0 l.m12.c0);let m11:=nM b.m22.c0 l.m12.c0;let a12:=nM t.m20.c0 r.m02.c0;let p12:=nA (nA (nA (nM t.m20.c0 r.m02.c1) (nM t.m20.c1 r.m02.c0)) (nM t.m22.c0 r.m12.c0)) (nM t.m21.c0 r.m22.c0);let n12:=nM t.m22.c0 r.m22.c0;let c12:=nM b.m01.c0 l.m10.c0;let q12:=nA (nA (nA (nM b.m01.c0 l.m10.c1) (nM b.m01.c1 l.m10.c0)) (nM b.m21.c0 l.m11.c0)) (nM b.m11.c0 l.m12.c0);let m12:=nM b.m21.c0 l.m12.c0;let a13:=nM t.m20.c0 r.m02.c0;let p13:=nA (nA (nA (nM t.m20.c0 r.m02.c1) (nM t.m20.c1 r.m02.c0)) (nM t.m22.c0 r.m12.c0)) (nM t.m21.c0 r.m22.c0);let n13:=nM t.m22.c0 r.m22.c0;let c13:=nM b.m02.c0 l.m10.c0;let q13:=nA (nA (nA (nM b.m02.c0 l.m10.c1) (nM b.m02.c1 l.m10.c0)) (nM b.m22.c0 l.m11.c0)) (nM b.m12.c0 l.m12.c0);let m13:=nM b.m22.c0 l.m12.c0;let oS:=nM t.m10.c0 r.m00.c0;let oG:=nM b.m00.c0 l.m20.c0;let o6:=nM t.m12.c0 r.m20.c0;let pb:=nM b.m20.c0 l.m22.c0;let ob:=nA (nA (nA (nM t.m10.c0 r.m00.c1) (nM t.m10.c1 r.m00.c0)) (nM t.m12.c0 r.m10.c0)) (nM t.m11.c0 r.m20.c0);let os:=nA (nA (nA (nM b.m00.c0 l.m20.c1) (nM b.m00.c1 l.m20.c0)) (nM b.m20.c0 l.m21.c0)) (nM b.m10.c0 l.m22.c0);let qu:=nA (nM t.m12.c0 r.m20.c1) (nM t.m12.c1 r.m20.c0);let pr:=nA (nM b.m20.c0 l.m22.c1) (nM b.m20.c1 l.m22.c0);let qs:=nA (nA (nA (nA (nM t.m10.c0 r.m00.c2) (nM t.m10.c1 r.m00.c1)) (nM t.m10.c2 r.m00.c0)) (nA (nM t.m12.c0 r.m10.c1) (nM t.m12.c1 r.m10.c0))) (nA (nM t.m11.c0 r.m20.c1) (nM t.m11.c1 r.m20.c0));let pq:=nA (nA (nA (nA (nM b.m00.c0 l.m20.c2) (nM b.m00.c1 l.m20.c1)) (nM b.m00.c2 l.m20.c0)) (nA (nM b.m20.c0 l.m21.c1) (nM b.m20.c1 l.m21.c0))) (nA (nM b.m10.c0 l.m22.c1) (nM b.m10.c1 l.m22.c0));let a21:=nM t.m10.c0 r.m01.c0;let p21:=nA (nA (nA (nM t.m10.c0 r.m01.c1) (nM t.m10.c1 r.m01.c0)) (nM t.m12.c0 r.m11.c0)) (nM t.m11.c0 r.m21.c0);let n21:=nM t.m12.c0 r.m21.c0;let c21:=nM b.m02.c0 l.m20.c0;let q21:=nA (nA (nA (nM b.m02.c0 l.m20.c1) (nM b.m02.c1 l.m20.c0)) (nM b.m22.c0 l.m21.c0)) (nM b.m12.c0 l.m22.c0);let m21:=nM b.m22.c0 l.m22.c0;let a22:=nM t.m10.c0 r.m02.c0;let p22:=nA (nA (nA (nM t.m10.c0 r.m02.c1) (nM t.m10.c1 r.m02.c0)) (nM t.m12.c0 r.m12.c0)) (nM t.m11.c0 r.m22.c0);let n22:=nM t.m12.c0 r.m22.c0;let c22:=nM b.m01.c0 l.m20.c0;let q22:=nA (nA (nA (nM b.m01.c0 l.m20.c1) (nM b.m01.c1 l.m20.c0)) (nM b.m21.c0 l.m21.c0)) (nM b.m11.c0 l.m22.c0);let m22:=nM b.m21.c0 l.m22.c0;let a23:=nM t.m10.c0 r.m02.c0;let p23:=nA (nA (nA (nM t.m10.c0 r.m02.c1) (nM t.m10.c1 r.m02.c0)) (nM t.m12.c0 r.m12.c0)) (nM t.m11.c0 r.m22.c0);let n23:=nM t.m12.c0 r.m22.c0;let c23:=nM b.m02.c0 l.m20.c0;let q23:=nA (nA (nA (nM b.m02.c0 l.m20.c1) (nM b.m02.c1 l.m20.c0)) (nM b.m22.c0 l.m21.c0)) (nM b.m12.c0 l.m22.c0);let m23:=nM b.m22.c0 l.m22.c0;let oa:=nM t.m20.c0 r.m00.c0;let om:=nM b.m00.c0 l.m20.c0;let oV:=nM t.m22.c0 r.m20.c0;let pi:=nM b.m20.c0 l.m22.c0;let n7:=nA (nA (nA (nM t.m20.c0 r.m00.c1) (nM t.m20.c1 r.m00.c0)) (nM t.m22.c0 r.m10.c0)) (nM t.m21.c0 r.m20.c0);let oE:=nA (nA (nA (nM b.m00.c0 l.m20.c1) (nM b.m00.c1 l.m20.c0)) (nM b.m20.c0 l.m21.c0)) (nM b.m10.c0 l.m22.c0);let p7:=nA (nM t.m22.c0 r.m20.c1) (nM t.m22.c1 r.m20.c0);let pF:=nA (nM b.m20.c0 l.m22.c1) (nM b.m20.c1 l.m22.c0);let qq:=nA (nA (nA (nA (nM t.m20.c0 r.m00.c2) (nM t.m20.c1 r.m00.c1)) (nM t.m20.c2 r.m00.c0)) (nA (nM t.m22.c0 r.m10.c1) (nM t.m22.c1 r.m10.c0))) (nA (nM t.m21.c0 r.m20.c1) (nM t.m21.c1 r.m20.c0));let pZ:=nA (nA (nA (nA (nM b.m00.c0 l.m20.c2) (nM b.m00.c1 l.m20.c1)) (nM b.m00.c2 l.m20.c0)) (nA (nM b.m20.c0 l.m21.c1) (nM b.m20.c1 l.m21.c0))) (nA (nM b.m10.c0 l.m22.c1) (nM b.m10.c1 l.m22.c0));let a31:=nM t.m20.c0 r.m01.c0;let p31:=nA (nA (nA (nM t.m20.c0 r.m01.c1) (nM t.m20.c1 r.m01.c0)) (nM t.m22.c0 r.m11.c0)) (nM t.m21.c0 r.m21.c0);let n31:=nM t.m22.c0 r.m21.c0;let c31:=nM b.m02.c0 l.m20.c0;let q31:=nA (nA (nA (nM b.m02.c0 l.m20.c1) (nM b.m02.c1 l.m20.c0)) (nM b.m22.c0 l.m21.c0)) (nM b.m12.c0 l.m22.c0);let m31:=nM b.m22.c0 l.m22.c0;let a32:=nM t.m20.c0 r.m02.c0;let p32:=nA (nA (nA (nM t.m20.c0 r.m02.c1) (nM t.m20.c1 r.m02.c0)) (nM t.m22.c0 r.m12.c0)) (nM t.m21.c0 r.m22.c0);let n32:=nM t.m22.c0 r.m22.c0;let c32:=nM b.m01.c0 l.m20.c0;let q32:=nA (nA (nA (nM b.m01.c0 l.m20.c1) (nM b.m01.c1 l.m20.c0)) (nM b.m21.c0 l.m21.c0)) (nM b.m11.c0 l.m22.c0);let m32:=nM b.m21.c0 l.m22.c0;let a33:=nM t.m20.c0 r.m02.c0;let p33:=nA (nA (nA (nM t.m20.c0 r.m02.c1) (nM t.m20.c1 r.m02.c0)) (nM t.m22.c0 r.m12.c0)) (nM t.m21.c0 r.m22.c0);let n33:=nM t.m22.c0 r.m22.c0;let c33:=nM b.m02.c0 l.m20.c0;let q33:=nA (nA (nA (nM b.m02.c0 l.m20.c1) (nM b.m02.c1 l.m20.c0)) (nM b.m22.c0 l.m21.c0)) (nM b.m12.c0 l.m22.c0);let m33:=nM b.m22.c0 l.m22.c0;(nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nM mK pn) (nM mD nl)) (nM nm mm)) (nM pp mV)) (nM mZ no)) (nM nh mQ)) (nA (nA (nA (nM oL pI) (nM oA o9)) (nM qp o0)) (nM oj ov))) (nA (nA (nA (nM oW pY) (nM oU oq)) (nM qg pa)) (nM oT o7))) (nA (nA (nA (nM oO pM) (nM on oi)) (nM og oz)) (nM pQ oI))) (nA (nA (nA (nM n9 qe) (nM oH oD)) (nM pk oC)) (nM oe od))) (nA (nM a11 q11) (nM p11 c11))) (nA (nM a12 q12) (nM p12 c12))) (nA (nM a13 m13) (nM n13 c13))) (nA (nA (nA (nM oS pq) (nM ob os)) (nM qs oG)) (nM o6 pb))) (nA (nM a21 q21) (nM p21 c21))) (nA (nM a22 q22) (nM p22 c22))) (nA (nM a23 m23) (nM n23 c23))) (nA (nA (nA (nM oa pF) (nM n7 pi)) (nM oV oE)) (nM p7 om))) (nA (nM a31 m31) (nM n31 c31))) (nA (nM a32 m32) (nM n32 c32))) (nA (nM a33 q33) (nM p33 c33)),nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nM mK pC) (nM mD no)) (nM nm mQ)) (nM mZ nl)) (nM nh mm)) (nM pl mV)) (nA (nA (nA (nM oL qa) (nM oA ov)) (nM oj o9)) (nM pX o0))) (nA (nA (nA (nM oW qh) (nM oU o7)) (nM oT oq)) (nM ql pa))) (nA (nA (nA (nM oO py) (nM on oz)) (nM pU oI)) (nM og oi))) (nA (nA (nA (nM n9 pA) (nM oH od)) (nM oe oD)) (nM pH oC))) (nA (nM a11 m11) (nM n11 c11))) (nA (nM a12 m12) (nM n12 c12))) (nA (nM a13 q13) (nM p13 c13))) (nA (nA (nA (nM oS pr) (nM ob pb)) (nM o6 os)) (nM qu oG))) (nA (nM a21 m21) (nM n21 c21))) (nA (nM a22 m22) (nM n22 c22))) (nA (nM a23 q23) (nM p23 c23))) (nA (nA (nA (nM oa pZ) (nM n7 oE)) (nM qq om)) (nM oV pi))) (nA (nM a31 q31) (nM p31 c31))) (nA (nM a32 q32) (nM p32 c32))) (nA (nM a33 m33) (nM n33 c33)))
def fg:Nat->Nat × Nat->(Nat->Nat × Nat->Nat × Nat)->Nat × Nat | 0,acc,_=>acc | k+1,acc,f=>fg k (f k acc) f
def hM:Nat->Nat->(Nat->Nat->Nat)->Nat | 0,acc,_=>acc | k+1,acc,f=>hM k (f k acc) f
structure az where (s00 s01 i1 i2 j1 j2 k1 k2 l1 l2:Nat)
def az.zero:az:=⟨0,0,0,0,0,0,0,0,0,0⟩
def az.add (a b:az):az:=⟨Nat.add a.s00 b.s00,Nat.add a.s01 b.s01,Nat.add a.i1 b.i1,Nat.add a.i2 b.i2,Nat.add a.j1 b.j1,Nat.add a.j2 b.j2,Nat.add a.k1 b.k1,Nat.add a.k2 b.k2,Nat.add a.l1 b.l1,Nat.add a.l2 b.l2⟩
def dI:Nat->az->(Nat->az->az)->az | 0,acc,_=>acc | k+1,acc,f=>dI k (f k acc) f
def dq (aT aB:cn bx) (dt0p dt1p u:Nat):az:=dI (Nat.add u 1) az.zero fun t0 acc=>let t1:=Nat.sub u t0;let b0p:=Nat.add t0 dt0p;let b1p:=Nat.add t1 dt1p;if Nat.ble b0p 4||Nat.ble 11 b0p||Nat.ble b1p 4||Nat.ble 11 b1p then acc else let b0:=Nat.sub b0p 5;let b1:=Nat.sub b1p 5;if Nat.ble 6 (Nat.add b0 b1) then acc else let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0;if !mt.nz||!mb.nz then acc else let t00:=mt.m00;let b00:=mb.m00;az.add acc ⟨Nat.mul t00.c0 b00.c0,Nat.add (Nat.mul t00.c1 b00.c0) (Nat.mul t00.c0 b00.c1),Nat.mul mt.m10.c0 b00.c0,Nat.mul mt.m20.c0 b00.c0,Nat.mul mt.m01.c0 b00.c0,Nat.mul mt.m02.c0 b00.c0,Nat.mul t00.c0 mb.m01.c0,Nat.mul t00.c0 mb.m02.c0,Nat.mul t00.c0 mb.m10.c0,Nat.mul t00.c0 mb.m20.c0⟩
def dm (aL aR:cn bx) (dl0p dl1p v:Nat):az:=dI (Nat.add v 1) az.zero fun l0 acc=>let l1:=Nat.sub v l0;let r0p:=Nat.add l0 dl0p;let r1p:=Nat.add l1 dl1p;if Nat.ble r0p 4||Nat.ble 11 r0p||Nat.ble r1p 4||Nat.ble 11 r1p then acc else let r0:=Nat.sub r0p 5;let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then acc else let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0;if !ml.nz||!mr.nz then acc else let l00:=ml.m00;let r00:=mr.m00;az.add acc ⟨Nat.mul l00.c0 r00.c0,Nat.add (Nat.mul l00.c1 r00.c0) (Nat.mul l00.c0 r00.c1),Nat.mul ml.m10.c0 r00.c0,Nat.mul ml.m20.c0 r00.c0,Nat.mul l00.c0 mr.m10.c0,Nat.mul l00.c0 mr.m20.c0,Nat.mul l00.c0 mr.m01.c0,Nat.mul l00.c0 mr.m02.c0,Nat.mul ml.m01.c0 r00.c0,Nat.mul ml.m02.c0 r00.c0⟩
def ek (tb lr:az):Nat × Nat:=(Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul tb.s01 lr.s00) (Nat.mul tb.s00 lr.s01)) (Nat.mul tb.i2 lr.i1)) (Nat.mul tb.i1 lr.i2)) (Nat.mul tb.j2 lr.j1)) (Nat.mul tb.j1 lr.j2)) (Nat.mul tb.k2 lr.k1)) (Nat.mul tb.k1 lr.k2)) (Nat.mul tb.l2 lr.l1)) (Nat.mul tb.l1 lr.l2),Nat.add (Nat.add (Nat.add (Nat.mul tb.i2 lr.i2) (Nat.mul tb.j2 lr.j2)) (Nat.mul tb.k2 lr.k2)) (Nat.mul tb.l2 lr.l2))
structure cp where
 pos:Bool
 (mult cs00 dt0p dt1p dl0p dl1p brTL brTR brBL brBR brLT brLB brRT brRB:Nat)
def ma (ad idx:Nat):Nat:=Nat.mod (Nat.div ad (2 ^ idx)) 2
def ab (ad r c:Nat):Nat:=ma ad (Nat.add (Nat.mul 4 r) c)
def ao (ad i j:Nat):Nat:=Nat.add (Nat.add (ab ad i j) (ab ad i (Nat.add j 1))) (Nat.add (ab ad (Nat.add i 1) j) (ab ad (Nat.add i 1) (Nat.add j 1)))
def aq (ad:Nat):Bool:=let c00:=ab ad 0 0;let c01:=ab ad 0 1;let c02:=ab ad 0 2;let c03:=ab ad 0 3;let c10:=ab ad 1 0;let c13:=ab ad 1 3;let c20:=ab ad 2 0;let c23:=ab ad 2 3;let c30:=ab ad 3 0;let c31:=ab ad 3 1;let c32:=ab ad 3 2;let c33:=ab ad 3 3;let s00:=ao ad 0 0;let s01:=ao ad 0 1;let s02:=ao ad 0 2;let s10:=ao ad 1 0;let s11:=ao ad 1 1;let s12:=ao ad 1 2;let s20:=ao ad 2 0;let s21:=ao ad 2 1;let s22:=ao ad 2 2;(Nat.beq c00 c01||Nat.beq c00 c10)&&(Nat.beq c03 c02||Nat.beq c03 c13)&&(Nat.beq c30 c31||Nat.beq c30 c20)&&(Nat.beq c33 c32||Nat.beq c33 c23)&&Nat.beq (Nat.add s11 s00) (Nat.add s10 s01)&&Nat.beq (Nat.add s12 s00) (Nat.add s10 s02)&&Nat.beq (Nat.add s21 s00) (Nat.add s20 s01)&&Nat.beq (Nat.add s22 s00) (Nat.add s20 s02)&&Nat.ble s00 5
def cz (b0 b1 req0 req1:Nat):Nat:=match b0,b1,req0,req1 with
 | 0,0,0,0=>0
 | 1,0,0,0=>1
 | 1,0,1,0=>2
 | 0,1,0,0=>3
 | 0,1,1,0=>4
 | 0,1,0,1=>5
 | 1,1,0,0=>6
 | _,_,_,_=>0
def cV (a b:Bool):Bool:=match a,b with | true,true=>true | false,false=>true | _,_=>false
def bk (ad mult:Nat):List cp:=let c00:=ab ad 0 0;let c01:=ab ad 0 1;let c02:=ab ad 0 2;let c03:=ab ad 0 3;let c10:=ab ad 1 0;let c11:=ab ad 1 1;let c12:=ab ad 1 2;let c13:=ab ad 1 3;let c20:=ab ad 2 0;let c21:=ab ad 2 1;let c22:=ab ad 2 2;let c23:=ab ad 2 3;let c30:=ab ad 3 0;let c31:=ab ad 3 1;let c32:=ab ad 3 2;let c33:=ab ad 3 3;let s00:=ao ad 0 0;let s01:=ao ad 0 1;let s02:=ao ad 0 2;let s10:=ao ad 1 0;let s20:=ao ad 2 0;let dt0p:=Nat.sub (Nat.add 5 s00) s10;let dt1p:=Nat.sub (Nat.add 5 s10) s20;let dl0p:=Nat.sub (Nat.add 5 s00) s01;let dl1p:=Nat.sub (Nat.add 5 s01) s02;let ne:=fun v n1 n2=>if !Nat.beq v n1&&!Nat.beq v n2 then 1 else 0;let ne1:=fun v n1 n2=>Nat.beq v 1&&Nat.beq n1 0&&Nat.beq n2 0;let lR:=ne c01 c00 c11;let lP:=ne c02 c03 c12;let lX:=ne c31 c30 c21;let lT:=ne c32 c33 c22;let lQ:=ne c10 c00 c11;let lO:=ne c20 c30 c21;let lV:=ne c13 c03 c12;let l6:=ne c23 c33 c22;let oTL:=if ne1 c11 c01 c10 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oTR:=if ne1 c12 c02 c13 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oBL:=if ne1 c21 c31 c20 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oBR:=if ne1 c22 c32 c23 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];oTL.flatMap fun (s1,tL1,lT1)=>oTR.flatMap fun (s2,tR1,rT1)=>oBL.flatMap fun (s3,bL1,lB1)=>oBR.map fun (s4,bR1,rB1)=>⟨cV (cV s1 s2) (cV s3 s4),mult,s00,dt0p,dt1p,dl0p,dl1p,cz c01 c11 lR tL1,cz c02 c12 lP tR1,cz c31 c21 lX bL1,cz c32 c22 lT bR1,cz c10 c11 lQ lT1,cz c20 c21 lO lB1,cz c13 c12 lV rT1,cz c23 c22 l6 rB1⟩
def aY:List Nat:=[0,15,80,85,95,160,170,175,240,255,337,427,497,507,514,519,599,674,771,851,931,1011,1028,1038,1108,1198,1280,1295,1360,1365,1375,1440,1450,1455,1520,1535,1542,1794,1799,1879,1954,2141,2216,2296,2301,2553,2560,2575,2640,2645,2655,2720,2730,2735,2800,2815,2897,2987,3057,3067,3084,3164,3244,3324,3421,3496,3576,3581,3588,3598,3668,3758,3840,3855,3920,3925,3935,4000,4010,4015,4080,4095,4369,4529,4539,4883,5043,5392,5397,5407,5552,5567,5911,6585,6929,7089,7099,7453,7608,7613,7952,7957,7967,8112,8127,8224,8239,8304,8309,8319,8738,8743,8823,9252,9262,9332,9766,10365,10784,10799,10864,10869,10879,11308,11388,11812,11822,11892,12336,12341,12351,12593,12855,13107,13364,13616,13621,13631,14135,14397,14896,14901,14911,15153,15420,15677,15924,16176,16181,16191,16448,16463,16608,16618,16623,16875,16962,16967,17122,17219,17379,17476,17486,17646,17728,17743,17888,17898,17903,17990,18242,18247,18402,20817,20907,20977,20987,21251,21331,21411,21491,21760,21775,21840,21845,21855,21920,21930,21935,22000,22015,22274,22279,22359,22434,24672,24687,25186,25191,25700,25710,26214,28704,28719,28784,28789,28799,29041,29218,29223,29303,29475,29555,29732,29742,29812,29984,29999,30064,30069,30079,30246,30498,30503,30583,34952,35032,35037,35289,35456,35466,35471,35536,35551,35723,35793,35803,35980,36060,36232,36312,36317,36494,36736,36746,36751,36816,36831,39321,39825,39835,40344,40349,40848,40863,43101,43176,43256,43261,43520,43535,43600,43605,43615,43680,43690,43695,43760,43775,44044,44124,44204,44284,44548,44558,44628,44718,47133,47288,47293,47545,47632,47637,47647,47792,47807,47889,48049,48059,48156,48316,48413,48568,48573,48660,48912,48917,48927,49072,49087,49344,49354,49359,49611,49858,50115,50382,50624,50634,50639,51138,51400,51904,51914,51919,52171,52428,52680,52942,53184,53194,53199,53643,53713,53723,54147,54227,54656,54666,54671,54736,54751,55170,55769,56203,56273,56283,56712,56792,56797,57216,57226,57231,57296,57311,57408,57423,57568,57578,57583,57922,57927,58082,58436,58446,58606,58950,59624,59968,59983,60128,60138,60143,60492,60652,60996,61006,61166,61440,61455,61520,61525,61535,61600,61610,61615,61680,61695,61777,61867,61937,61947,61954,61959,62039,62114,62211,62291,62371,62451,62468,62478,62548,62638,62720,62735,62800,62805,62815,62880,62890,62895,62960,62975,62982,63234,63239,63319,63394,63581,63656,63736,63741,63993,64000,64015,64080,64085,64095,64160,64170,64175,64240,64255,64337,64427,64497,64507,64524,64604,64684,64764,64861,64936,65016,65021,65028,65038,65108,65198,65280,65295,65360,65365,65375,65440,65450,65455,65520,65535]
def d4:List (Nat × Nat):=[(0,1),(15,4),(80,8),(85,8),(95,8),(240,4),(255,4),(337,8),(427,8),(497,8),(507,8),(599,8),(674,8),(931,8),(1011,8),(1295,8),(1360,4),(1365,8),(1375,8),(1440,4),(1450,8),(1455,8),(1520,8),(1535,8),(1879,4),(1954,8),(2553,4),(2897,8),(2987,8),(3057,8),(3067,8),(3855,4),(3925,8),(3935,8),(4080,2),(4095,4),(4529,8),(4539,8),(5043,8),(5407,4),(5567,8),(6585,8),(7089,4),(7099,8),(7453,8),(7608,4),(7613,8),(7957,8),(7967,8),(8127,8),(10365,8),(10869,8),(10879,8),(11892,2),(14397,8),(14911,8),(15420,4),(15677,8),(16191,8),(39321,2),(39835,8),(40863,4),(47133,2),(47293,8),(47807,8),(48059,4),(48573,4),(49087,8),(65535,1)]
def fd:List cp:=d4.flatMap fun p=>bk p.1 p.2
def eg (cs:List cp) (tbT tbB tbL tbR:bX) (ac:Nat):Int:=let cb:=Nat.sub 3 ac;let res:=cs.foldl (fun (acc:Nat × Nat) c=>if Nat.ble 6 (Nat.add c.cs00 ac) then acc else let ay:=Nat.sub (Nat.sub 5 c.cs00) ac;let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR;let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB;let tb0:=dq aT aB c.dt0p c.dt1p 0;let tb1:=if Nat.ble 1 ay then dq aT aB c.dt0p c.dt1p 1 else az.zero;let tb2:=if Nat.ble 2 ay then dq aT aB c.dt0p c.dt1p 2 else az.zero;let tb3:=if Nat.ble 3 ay then dq aT aB c.dt0p c.dt1p 3 else az.zero;let tb4:=if Nat.ble 4 ay then dq aT aB c.dt0p c.dt1p 4 else az.zero;let tb5:=if Nat.ble 5 ay then dq aT aB c.dt0p c.dt1p 5 else az.zero;let lr0:=dm aL aR c.dl0p c.dl1p 0;let lr1:=if Nat.ble 1 ay then dm aL aR c.dl0p c.dl1p 1 else az.zero;let lr2:=if Nat.ble 2 ay then dm aL aR c.dl0p c.dl1p 2 else az.zero;let lr3:=if Nat.ble 3 ay then dm aL aR c.dl0p c.dl1p 3 else az.zero;let lr4:=if Nat.ble 4 ay then dm aL aR c.dl0p c.dl1p 4 else az.zero;let lr5:=if Nat.ble 5 ay then dm aL aR c.dl0p c.dl1p 5 else az.zero;let tbA:kF az:=⟨tb0,tb1,tb2,tb3,tb4,tb5⟩;let lrA:kF az:=⟨lr0,lr1,lr2,lr3,lr4,lr5⟩;let p0:=hM (Nat.add ay 1) 0 fun u s=>Nat.add s (Nat.mul (tbA.get u).s00 (lrA.get (Nat.sub ay u)).s00);let (p1,n1):=if Nat.ble 1 ay&&Nat.ble 1 cb then fg ay (p0,0) fun u s=>let (dp,dn):=ek (tbA.get u) (lrA.get (Nat.sub (Nat.sub ay 1) u));(Nat.add s.1 dp,Nat.add s.2 dn) else (p0,0);let sub:=if Nat.ble 2 ay&&Nat.ble 2 cb then let iQ:=Nat.sub ay 2;fg (Nat.add iQ 1) (p1,n1) fun t0 s0=>let b0p:=Nat.add t0 c.dt0p;if Nat.ble b0p 4||Nat.ble 11 b0p then s0 else let b0:=Nat.sub b0p 5;fg (Nat.add (Nat.sub iQ t0) 1) s0 fun t1 s1=>let b1p:=Nat.add t1 c.dt1p;if Nat.ble b1p 4||Nat.ble 11 b1p then s1 else let b1:=Nat.sub b1p 5;if Nat.ble 6 (Nat.add b0 b1) then s1 else let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0;if !mt.nz||!mb.nz then s1 else fg (Nat.add (Nat.sub (Nat.sub iQ t0) t1) 1) s1 fun l0 s2=>let r0p:=Nat.add l0 c.dl0p;if Nat.ble r0p 4||Nat.ble 11 r0p then s2 else let r0:=Nat.sub r0p 5;fg (Nat.add (Nat.sub (Nat.sub (Nat.sub iQ t0) t1) l0) 1) s2 fun l1 s3=>let tc:=Nat.sub (Nat.sub (Nat.sub (Nat.sub ay t0) t1) l0) l1;if Nat.ble (Nat.add cb 1) tc then s3 else let r1p:=Nat.add l1 c.dl1p;if Nat.ble r1p 4||Nat.ble 11 r1p then s3 else let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then s3 else let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0;if !ml.nz||!mr.nz then s3 else let (dp,dn):=if Nat.beq tc 2 then gD mt mb ml mr else gE mt mb ml mr;(Nat.add s3.1 dp,Nat.add s3.2 dn) else (p1,n1);let sp:=Nat.mul c.mult sub.1;let sn:=Nat.mul c.mult sub.2;if c.pos then (Nat.add acc.1 sp,Nat.add acc.2 sn) else (Nat.add acc.1 sn,Nat.add acc.2 sp)) (0,0);Int.ofNat res.1-Int.ofNat res.2
def er:Nat->dh->dh | 0,a=>a | k+1,a=>er k (jC a)
def cC:Nat->Nat × Nat × Nat × Nat | 0=>(0,0,0,0) | 1=>(1,0,0,0) | 2=>(0,1,0,0) | 3=>(1,1,0,0) | 4=>(0,0,1,0) | 5=>(1,0,1,0) | 6=>(0,1,1,0) | 7=>(1,1,1,0) | 8=>(0,0,0,1) | 9=>(1,0,0,1) | 10=>(0,1,0,1) | 11=>(1,1,0,1) | 12=>(0,0,1,1) | 13=>(1,0,1,1) | 14=>(0,1,1,1) | _=>(1,1,1,1)
def gK (a b:Nat × Nat × Nat × Nat):Nat × Nat × Nat:=(Nat.add (Nat.add a.1 a.2.1) (Nat.add b.1 b.2.1),Nat.add (Nat.add a.2.1 a.2.2.1) (Nat.add b.2.1 b.2.2.1),Nat.add (Nat.add a.2.2.1 a.2.2.2) (Nat.add b.2.2.1 b.2.2.2))
def kI (r3 r2:Nat):Bool:=let a:=cC r3;let b:=cC r2;(Nat.beq a.1 a.2.1||Nat.beq a.1 b.1)&&(Nat.beq a.2.2.2 a.2.2.1||Nat.beq a.2.2.2 b.2.2.2)
def kJ (r3 r2 r1:Nat):Bool:=let s2:=gK (cC r2) (cC r3);let s1:=gK (cC r1) (cC r2);Nat.beq (Nat.add s1.2.1 s2.1) (Nat.add s1.1 s2.2.1)&&Nat.beq (Nat.add s1.2.2 s2.1) (Nat.add s1.1 s2.2.2)
def mc (r3 r2 r1 r0:Nat):Bool:=let a:=cC r0;let b:=cC r1;let s0:=gK a b;let s1:=gK b (cC r2);let s2:=gK (cC r2) (cC r3);(Nat.beq a.1 a.2.1||Nat.beq a.1 b.1)&&(Nat.beq a.2.2.2 a.2.2.1||Nat.beq a.2.2.2 b.2.2.2)&&Nat.beq (Nat.add s1.2.1 s0.1) (Nat.add s1.1 s0.2.1)&&Nat.beq (Nat.add s1.2.2 s0.1) (Nat.add s1.1 s0.2.2)&&Nat.beq (Nat.add s2.2.1 s0.1) (Nat.add s2.1 s0.2.1)&&Nat.beq (Nat.add s2.2.2 s0.1) (Nat.add s2.1 s0.2.2)&&Nat.ble s0.1 5
def g4:List Nat:=(List.range 16).flatMap fun r3=>(List.range 16).flatMap fun r2=>if kI r3 r2 then (List.range 16).flatMap fun r1=>if kJ r3 r2 r1 then ((List.range 16).filter fun r0=>mc r3 r2 r1 r0).map fun r0=>16*(16*(16*r3+r2)+r1)+r0 else [] else []
theorem jV:g4=aY:=by decide +kernel
def dY (a:dh):Int × Bool:=let tp:=da a (fun r=>dH r.vp);(eg fd tp tp tp tp 0,dD tp)
theorem lj:dY (er 1 cQ)=(110756,true):=by decide +kernel
theorem lk:dY (er 2 cQ)=(247724,true):=by decide +kernel
theorem ll:dY (er 3 cQ)=(484828,true):=by decide +kernel
theorem lm:dY (er 4 cQ)=(862940,true):=by decide +kernel
theorem ln:dY (er 5 cQ)=(1430228,true):=by decide +kernel
theorem lo:dY (er 6 cQ)=(2242156,true):=by decide +kernel
theorem kN:dY (er 7 cQ)=(3361484,true):=by decide +kernel
theorem kO:dY (er 8 cQ)=(4858268,true):=by decide +kernel
theorem kP:dY (er 9 cQ)=(6809860,true):=by decide +kernel
theorem kQ:dY (er 10 cQ)=(9300908,true):=by decide +kernel
theorem kR:dY (er 11 cQ)=(12423356,true):=by decide +kernel
theorem kS:dY (er 12 cQ)=(16276444,true):=by decide +kernel
def bW {h w:ℕ} (p q:Fin h × Fin w):Prop:=(p.1=q.1∧(p.2.val+1=q.2.val∨q.2.val+1=p.2.val))∨(p.2=q.2∧(p.1.val+1=q.1.val∨q.1.val+1=p.1.val))
def bz {h w:ℕ} (x:Fin h->Fin w->Bool):Prop:=∀ r c:Fin 3,(univ.filter (fun p:Fin h × Fin w=>r.val≤ p.1.val∧p.1.val< r.val+(h-2)∧c.val≤ p.2.val∧p.2.val< c.val+(w-2)∧x p.1 p.2=true)).card=5
def bK {h w:ℕ} (x:Fin h->Fin w->Bool):Prop:=∀ p:Fin h × Fin w,∃ q:Fin h × Fin w,bW p q∧x q.1 q.2=x p.1 p.2
def j7 (h w:ℕ):Type:={x:Fin h->Fin w->Bool // bz x∧bK x}
noncomputable instance (h w:ℕ):Fintype (j7 h w):=by
 classical
 unfold j7;exact inferInstance
def bq {m:ℕ} (a b:Fin 3) (x:Fin (m+4)->Fin (m+4)->Bool):Finset (Fin (m+4) × Fin (m+4)):=univ.filter fun p=>a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧x p.1 p.2=true
lemma dT {m:ℕ} {a b:Fin 3} {x:Fin (m+4)->Fin (m+4)->Bool} {p} :
   p∈bq a b x↔a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧x p.1 p.2=true:=by
 simp [bq]
def jn {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool):Finset (Fin (m+4) × Fin (m+4)):=univ.filter fun p=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧x p.1 p.2=true
def dd {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool):ℕ:=(jn x).card
lemma eE {m:ℕ} (hm:2≤ m) (x:Fin (m+4)->Fin (m+4)->Bool)
   (hB:bz x) (hT:∀ p:Fin (m+4) × Fin (m+4),x p.1 p.2=true->∃ q,bW p q∧x q.1 q.2=true)
   (i j:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2)
   (hj1:1≤ j.val) (hj2:j.val≤ m+2) (h0:x i j=false) :
   ∃ q:Fin (m+4) × Fin (m+4),bW (i,j) q∧x q.1 q.2=false:=by
 have hbc:∀ a b:Fin 3,(bq a b x).card=5:=fun a b=>by simpa [bq] using hB a b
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
 have dv:∀ q,x q.1 q.2=true->(bW pN q∨bW pS q∨bW pW q∨bW pE q)->q ∉ ({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4)))∧q≠(i,j):=by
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
 have nB:({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4))).card=4:=by
   have h1:pN≠pS:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pS] at this;omega
   have h2:pN≠pW:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pW] at this;omega
   have h3:pN≠pE:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pE] at this;omega
   have h4:pS≠pW:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pS,pW] at this;omega
   have h5:pS≠pE:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pS,pE] at this;omega
   have h6:pW≠pE:=fun h=>by have:=congrArg (fun p=>p.2.val) h;dsimp [pW,pE] at this;omega
   simp [h1,h2,h3,h4,h5,h6]
 have oJ:∀ (a' b':Fin 3),a'.val≤ i.val-1->i.val+1< a'.val+(m+2)->b'.val≤ j.val-1->j.val+1< b'.val+(m+2)->({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4)))⊆bq a' b' x:=by
   intro a' b' ha1 ha2 hb1 hb2 q hq;simp only [mem_insert,mem_singleton] at hq;simp only [bq,mem_filter,mem_univ,true_and];rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [pN,pS,pW,pE] <;>
     first | exact ⟨by omega,by omega,by omega,by omega,hN⟩ | exact ⟨by omega,by omega,by omega,by omega,hS⟩ | exact ⟨by omega,by omega,by omega,by omega,hW⟩ | exact ⟨by omega,by omega,by omega,by omega,hE⟩
 have dV:∀ (a' b':Fin 3) (u v:Fin (m+4) × Fin (m+4)),a'.val≤ i.val-1->i.val+1< a'.val+(m+2)->b'.val≤ j.val-1->j.val+1< b'.val+(m+2)->u∈bq a' b' x->v∈bq a' b' x->u ∉ ({pN,pS,pW,pE}:Finset _)->v ∉ ({pN,pS,pW,pE}:Finset _)->u≠v->False:=by
   intro a' b' u v ha1 ha2 hb1 hb2 hu hv hu4 hv4 huv
   have j4:insert u (insert v ({pN,pS,pW,pE}:Finset _))⊆bq a' b' x:=by
     intro w hw;rcases mem_insert.mp hw with rfl | hw
     . exact hu
     . rcases mem_insert.mp hw with rfl | hw
       . exact hv
       . exact oJ a' b' ha1 ha2 hb1 hb2 hw
   have hc:=card_le_card j4;rw [card_insert_of_notMem (by simp [huv,hu4]),card_insert_of_notMem hv4,nB,hbc a' b'] at hc;omega
 have nc:∀ q,q≠(i,j)->bW pN q->bW pS q->False:=by
   intro q hne h1 h2;rcases h1 with ⟨a1,b1 | b1⟩ | ⟨a1,b1 | b1⟩ <;> rcases h2 with ⟨a2,b2 | b2⟩ | ⟨a2,b2 | b2⟩ <;>
   . have ha1:=congrArg Fin.val a1;have ha2:=congrArg Fin.val a2
     dsimp only [pN,pS] at *
     first | omega | exact hne (Prod.ext (Fin.ext (by dsimp only;omega)) (Fin.ext (by dsimp only;omega)))
 have m8:∀ q,q≠(i,j)->bW pW q->bW pE q->False:=by
   intro q hne h1 h2;rcases h1 with ⟨a1,b1 | b1⟩ | ⟨a1,b1 | b1⟩ <;> rcases h2 with ⟨a2,b2 | b2⟩ | ⟨a2,b2 | b2⟩ <;>
   . have ha1:=congrArg Fin.val a1;have ha2:=congrArg Fin.val a2
     dsimp only [pW,pE] at *
     first | omega | exact hne (Prod.ext (Fin.ext (by dsimp only;omega)) (Fin.ext (by dsimp only;omega)))
 have lK:a.val≤ i.val-1∧i.val+1< a.val+(m+2):=by
   dsimp only [a];split_ifs <;> simp <;> omega
 have lM:b.val≤ j.val-1∧j.val+1< b.val+(m+2):=by
   dsimp only [b];split_ifs <;> simp <;> omega
 have df:∀ q,x q.1 q.2=true->a.val≤ q.1.val->q.1.val< a.val+(m+2)->b.val≤ q.2.val->q.2.val< b.val+(m+2)->q∈bq a b x:=by
   intro q hq h1 h2 h3 h4;simp [bq,hq,h1,h2,h3,h4]
 have mu:qN∈bq a b x∨(i.val=2∧qN=(⟨0,by omega⟩,j)):=by
   by_cases h:qN∈bq a b x
   . exact Or.inl h
   . right
     rcases hadjN with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply df qN hqN
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
     . exfalso;apply h;apply df qN hqN
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
     . exfalso;apply h;apply df qN hqN
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
     . have hq2:qN.2=j:=h1.symm
       dsimp [pN] at h2
       have ha1:a.val≤ qN.1.val->False:=by
         intro hge;apply h;apply df qN hqN hge (by omega) (by rw [hq2];omega) (by rw [hq2];omega)
       have jO:i.val=2∧qN.1.val=0:=by
         by_cases hc1:i.val=1
         . omega
         . by_cases hc2:i.val=m+2
           . have ha2:a.val=2:=by dsimp only [a];rw [if_neg hc1,if_pos hc2];rfl
             exfalso;exact ha1 (by omega)
           . have ha2:a.val=1:=by dsimp only [a];rw [if_neg hc1,if_neg hc2];rfl
             have hlt:qN.1.val< 1:=by by_contra hge;exact ha1 (by omega)
             omega
       exact ⟨jO.1,Prod.ext (Fin.ext jO.2) hq2⟩
 have mx:qS∈bq a b x∨(i.val=m+1∧qS=(⟨m+3,by omega⟩,j)):=by
   by_cases h:qS∈bq a b x
   . exact Or.inl h
   . right
     rcases hadjS with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply df qS hqS
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
     . exfalso;apply h;apply df qS hqS
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
     . have hq2:qS.2=j:=h1.symm
       dsimp [pS] at h2
       have ha2:qS.1.val< a.val+(m+2)->False:=by
         intro hlt;apply h;apply df qS hqS (by omega) hlt (by rw [hq2];omega) (by rw [hq2];omega)
       have jO:i.val=m+1∧qS.1.val=m+3:=by
         by_cases hc1:i.val=1
         . have ha0:a.val=0:=by dsimp only [a];rw [if_pos hc1];rfl
           exfalso;exact ha2 (by omega)
         . by_cases hc2:i.val=m+2
           . have:=qS.1.isLt;omega
           . have ha1':a.val=1:=by dsimp only [a];rw [if_neg hc1,if_neg hc2];rfl
             have hge:m+3≤ qS.1.val:=by by_contra hlt;exact ha2 (by omega)
             have:=qS.1.isLt;omega
       exact ⟨jO.1,Prod.ext (Fin.ext jO.2) hq2⟩
     . exfalso;apply h;apply df qS hqS
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
 have kX:qW∈bq a b x∨(j.val=2∧qW=(i,⟨0,by omega⟩)):=by
   by_cases h:qW∈bq a b x
   . exact Or.inl h
   . right
     rcases hadjW with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply df qW hqW
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
     . have hq1:qW.1=i:=h1.symm
       dsimp [pW] at h2
       have hb1:b.val≤ qW.2.val->False:=by
         intro hge;apply h;apply df qW hqW (by rw [hq1];omega) (by rw [hq1];omega) hge (by omega)
       have jR:j.val=2∧qW.2.val=0:=by
         by_cases hc1:j.val=1
         . omega
         . by_cases hc2:j.val=m+2
           . have hb2:b.val=2:=by dsimp only [b];rw [if_neg hc1,if_pos hc2];rfl
             exfalso;exact hb1 (by omega)
           . have hb2:b.val=1:=by dsimp only [b];rw [if_neg hc1,if_neg hc2];rfl
             have hlt:qW.2.val< 1:=by by_contra hge;exact hb1 (by omega)
             omega
       exact ⟨jR.1,Prod.ext hq1 (Fin.ext jR.2)⟩
     . exfalso;apply h;apply df qW hqW
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
     . exfalso;apply h;apply df qW hqW
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
 have kY:qE∈bq a b x∨(j.val=m+1∧qE=(i,⟨m+3,by omega⟩)):=by
   by_cases h:qE∈bq a b x
   . exact Or.inl h
   . right
     rcases hadjE with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . have hq1:qE.1=i:=h1.symm
       dsimp [pE] at h2
       have hb2:qE.2.val< b.val+(m+2)->False:=by
         intro hlt;apply h;apply df qE hqE (by rw [hq1];omega) (by rw [hq1];omega) (by omega) hlt
       have jR:j.val=m+1∧qE.2.val=m+3:=by
         by_cases hc1:j.val=1
         . have hb0:b.val=0:=by dsimp only [b];rw [if_pos hc1];rfl
           exfalso;exact hb2 (by omega)
         . by_cases hc2:j.val=m+2
           . have:=qE.2.isLt;omega
           . have hb1':b.val=1:=by dsimp only [b];rw [if_neg hc1,if_neg hc2];rfl
             have hge:m+3≤ qE.2.val:=by by_contra hlt;exact hb2 (by omega)
             have:=qE.2.isLt;omega
       exact ⟨jR.1,Prod.ext hq1 (Fin.ext jR.2)⟩
     . exfalso;apply h;apply df qE hqE
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
     . exfalso;apply h;apply df qE hqE
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
     . exfalso;apply h;apply df qE hqE
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
 have nV:qN∈bq a b x->qS∈bq a b x->False:=by
   intro h1 h2;have h1':=dv qN hqN (Or.inl hadjN);have h2':=dv qS hqS (Or.inr (Or.inl hadjS))
   by_cases heq:qN=qS
   . exact nc qN h1'.2 hadjN (heq ▸ hadjS)
   . exact dV a b qN qS lK.1 lK.2 lM.1 lM.2 h1 h2 h1'.1 h2'.1 heq
 have mE:qW∈bq a b x->qE∈bq a b x->False:=by
   intro h1 h2;have h1':=dv qW hqW (Or.inr (Or.inr (Or.inl hadjW)));have h2':=dv qE hqE (Or.inr (Or.inr (Or.inr hadjE)))
   by_cases heq:qW=qE
   . exact m8 qW h1'.2 hadjW (heq ▸ hadjE)
   . exact dV a b qW qE lK.1 lK.2 lM.1 lM.2 h1 h2 h1'.1 h2'.1 heq
 rcases mu with hNin | ⟨hi_2,hqN_eq⟩
 . rcases mx with hSin | ⟨hi_m1,hqS_eq⟩
   . exact nV hNin hSin
   . rcases kX with hWin | ⟨hj_2,hqW_eq⟩
     . rcases kY with hEin | ⟨hj_m1,hqE_eq⟩
       . exact mE hWin hEin
       ·
         exact dV 2 2 qS qE (by show 2≤ _;omega) (by show _< 2+_;omega) (by show 2≤ _;omega) (by show _< 2+_;omega)
           (by simp only [bq,mem_filter,mem_univ,true_and,Fin.val_two];exact ⟨by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,hqS⟩)
           (by simp only [bq,mem_filter,mem_univ,true_and,Fin.val_two];exact ⟨by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,hqE⟩)
           (dv qS hqS (Or.inr (Or.inl hadjS))).1
           (dv qE hqE (Or.inr (Or.inr (Or.inr hadjE)))).1
           (by rw [hqS_eq,hqE_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
     ·
       exact dV 2 0 qS qW (by show 2≤ _;omega) (by show _< 2+_;omega) (by show 0≤ _;omega) (by show _< 0+_;omega)
         (by simp only [dT,Fin.val_two,Fin.val_zero];exact ⟨by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,Nat.zero_le _,by rw [hqS_eq];dsimp;omega,hqS⟩)
         (by simp only [dT,Fin.val_two,Fin.val_zero];exact ⟨by rw [hqW_eq];dsimp;omega,by rw [hqW_eq];dsimp;omega,Nat.zero_le _,by rw [hqW_eq];dsimp;omega,hqW⟩)
         (dv qS hqS (Or.inr (Or.inl hadjS))).1
         (dv qW hqW (Or.inr (Or.inr (Or.inl hadjW)))).1
         (by rw [hqS_eq,hqW_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
 . rcases kX with hWin | ⟨hj_2,hqW_eq⟩
   . rcases kY with hEin | ⟨hj_m1,hqE_eq⟩
     . exact mE hWin hEin
     ·
       exact dV 0 2 qN qE (by show 0≤ _;omega) (by show _< 0+_;omega) (by show 2≤ _;omega) (by show _< 2+_;omega)
         (by simp only [dT,Fin.val_zero,Fin.val_two];exact ⟨Nat.zero_le _,by rw [hqN_eq];dsimp;omega,by rw [hqN_eq];dsimp;omega,by rw [hqN_eq];dsimp;omega,hqN⟩)
         (by simp only [dT,Fin.val_zero,Fin.val_two];exact ⟨Nat.zero_le _,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,hqE⟩)
         (dv qN hqN (Or.inl hadjN)).1
         (dv qE hqE (Or.inr (Or.inr (Or.inr hadjE)))).1
         (by rw [hqN_eq,hqE_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
   ·
     exact dV 0 0 qN qW (by show 0≤ _;omega) (by show _< 0+_;omega) (by show 0≤ _;omega) (by show _< 0+_;omega)
       (by simp only [dT,Fin.val_zero];exact ⟨Nat.zero_le _,by rw [hqN_eq];dsimp;omega,Nat.zero_le _,by rw [hqN_eq];dsimp;omega,hqN⟩)
       (by simp only [dT,Fin.val_zero];exact ⟨Nat.zero_le _,by rw [hqW_eq];dsimp;omega,Nat.zero_le _,by rw [hqW_eq];dsimp;omega,hqW⟩)
       (dv qN hqN (Or.inl hadjN)).1
       (dv qW hqW (Or.inr (Or.inr (Or.inl hadjW)))).1
       (by rw [hqN_eq,hqW_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
def ap (r:ℕ) (f:ℕ->ℕ):ℕ:=∑ a1∈range (r+1),f a1*B1 ^ a1
def as (k:ℕ) (f:ℕ->ℕ->ℕ->ℕ):ℕ:=∑ a0∈range (k+1),ap (k-a0) (fun a1=>f a0 a1 (k-a0-a1))*B6 ^ a0
def au (f:ℕ->ℕ->ℕ->ℕ):bh:=⟨as 0 f,as 1 f,as 2 f,as 3 f,as 4 f,as 5 f⟩
def bE.getC (p:bE):ℕ->ℕ
 | 0=>p.c0 | 1=>p.c1 | 2=>p.c2 | 3=>p.c3 | _=>0
def bx.getM (m:bx) (i j:Fin 3):bE:=match i.val,j.val with
 | 0,0=>m.m00 | 0,1=>m.m01 | 0,2=>m.m02
 | 1,0=>m.m10 | 1,1=>m.m11 | 1,2=>m.m12
 | 2,0=>m.m20 | 2,1=>m.m21 | _,_=>m.m22
lemma ca:0< B1:=by decide
lemma n5:B6=B1 ^ 6:=by decide
lemma l8:B7=B6*B1:=by decide
lemma be:0< B6:=by decide
lemma aO {a B:ℕ} (ha:a< B) (q:ℕ) :
   Nat.mod (a+q*B) B=a:=by
 change (a+q*B) % B=a;rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
lemma aC (a b:ℕ):Nat.add a b=a+b:=rfl
lemma aH {a B:ℕ} (hB:0< B) (ha:a< B) (q:ℕ) :
   Nat.div (a+q*B) B=q:=by
 change (a+q*B) / B=q;rw [Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt ha,Nat.zero_add]
lemma aw {a q B:ℕ} (hB:0< B) (h:a+q*B=0):a=0∧q=0:=by
 have ha:a=0:=by omega
 have hqB:q*B=0:=by omega
 exact ⟨ha,(Nat.mul_eq_zero.mp hqB).resolve_right (Nat.ne_of_gt hB)⟩
lemma ix:∀ (r:ℕ) (f:ℕ->ℕ),(∀ a ≤ r,f a< B1)->ap r f< B1 ^ (r+1)
 | 0,f,hf=>by
     unfold ap;simp only [Nat.zero_add,range_one,sum_singleton,pow_zero,mul_one,pow_one];exact hf 0 le_rfl
 | r+1,f,hf=>by
     unfold ap;rw [sum_range_succ];have ih:=ix r f (fun a ha=>hf a (by omega));have hr:f (r+1)+1≤ B1:=hf (r+1) le_rfl;have p6:B1 ^ (r+1+1)=B1*B1 ^ (r+1):=by rw [pow_succ']
     unfold ap at ih
     calc ∑ x∈range (r+1),f x*B1 ^ x+f (r+1)*B1 ^ (r+1)
        < B1 ^ (r+1)+f (r+1)*B1 ^ (r+1):=by omega
       _=(f (r+1)+1)*B1 ^ (r+1):=by ring
       _≤ B1*B1 ^ (r+1):=Nat.mul_le_mul_right _ hr
       _=B1 ^ (r+1+1):=p6.symm
lemma aZ {r:ℕ} (hr:r≤ 5) {f:ℕ->ℕ} (hf:∀ a ≤ r,f a< B1) :
   ap r f< B6:=by
 rw [n5];exact lt_of_lt_of_le (ix r f hf) (Nat.pow_le_pow_right (by decide) (by omega))
lemma aG (r:ℕ) (f:ℕ->ℕ) :
   ap r f=0↔∀ a ≤ r,f a=0:=by
 unfold ap;rw [sum_eq_zero_iff];constructor
 . intro h a ha
   have h0:=h a (mem_range.mpr (by omega));exact (Nat.mul_eq_zero.mp h0).resolve_right (pow_ne_zero a (by decide))
 . intro h a ha
   rw [h a (by have:=mem_range.mp ha;omega),zero_mul]
lemma aX (k:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   as k f=0↔∀ a0 a1,a0+a1≤ k->f a0 a1 (k-a0-a1)=0:=by
 unfold as;rw [sum_eq_zero_iff];constructor
 . intro h a0 a1 hle
   have h0:=h a0 (mem_range.mpr (by omega));have hr:ap (k-a0) (fun a1=>f a0 a1 (k-a0-a1))=0:=(Nat.mul_eq_zero.mp h0).resolve_right (pow_ne_zero a0 (by decide));exact (aG _ _).mp hr a1 (by omega)
 . intro h a0 ha0
   have ha0':a0≤ k:=by have:=mem_range.mp ha0;omega
   have hr:ap (k-a0) (fun a1=>f a0 a1 (k-a0-a1))=0:=(aG _ _).mpr (fun a1 ha1=>h a0 a1 (by omega));rw [hr,zero_mul]
lemma eF {c0 c1:ℕ} (h0:c0< B1) :
   fk (c0+c1*B1)=(c0,c1):=by
 unfold fk
 by_cases hz:Nat.beq (c0+c1*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw ca hz with ⟨hc0,hc1⟩;rw [hc0,hc1]
 . rw [if_neg hz,aO h0,aH ca h0]
lemma dJ {c0 c1 c2:ℕ} (h0:c0< B1) (h1:c1< B1) :
   fU (c0+(c1+c2*B1)*B1)=(c0,c1,c2):=by
 unfold fU
 by_cases hz:Nat.beq (c0+(c1+c2*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw ca hz with ⟨hc0,hq⟩;rcases aw ca hq with ⟨hc1,hc2⟩;rw [hc0,hc1,hc2]
 . rw [if_neg hz];dsimp only
   rw [aO h0,aH ca h0,aO h1,aH ca h1]
lemma dK {c0 c1 c2 c3:ℕ} (h0:c0< B1) (h1:c1< B1) (h2:c2< B1) :
   gy (c0+(c1+(c2+c3*B1)*B1)*B1)=(c0,c1,c2,c3):=by
 unfold gy
 by_cases hz:Nat.beq (c0+(c1+(c2+c3*B1)*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw ca hz with ⟨hc0,hq1⟩;rcases aw ca hq1 with ⟨hc1,hq2⟩;rcases aw ca hq2 with ⟨hc2,hc3⟩;rw [hc0,hc1,hc2,hc3]
 . rw [if_neg hz];dsimp only
   rw [aO h0,aH ca h0,aO h1,aH ca h1,aO h2,aH ca h2]
lemma eG {c0 c1 c2 c3 c4:ℕ} (h0:c0< B1) (h1:c1< B1) (h2:c2< B1) (h3:c3< B1) :
   iH (c0+(c1+(c2+(c3+c4*B1)*B1)*B1)*B1)=(c0,c1,c2,c3,c4):=by
 unfold iH
 by_cases hz:Nat.beq (c0+(c1+(c2+(c3+c4*B1)*B1)*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw ca hz with ⟨hc0,hq1⟩;rcases aw ca hq1 with ⟨hc1,hq2⟩;rcases aw ca hq2 with ⟨hc2,hq3⟩;rcases aw ca hq3 with ⟨hc3,hc4⟩;rw [hc0,hc1,hc2,hc3,hc4]
 . rw [if_neg hz];dsimp only
   rw [aO h0,aH ca h0,aO h1,aH ca h1,aO h2,aH ca h2,aO h3,aH ca h3]
lemma kK {c0 c1 c2 c3 c4 c5:ℕ}
   (h0:c0< B1) (h1:c1< B1) (h2:c2< B1) (h3:c3< B1) (h4:c4< B1) :
   jM (c0+(c1+(c2+(c3+(c4+c5*B1)*B1)*B1)*B1)*B1)=(c0,c1,c2,c3,c4,c5):=by
 unfold jM
 by_cases hz:Nat.beq (c0+(c1+(c2+(c3+(c4+c5*B1)*B1)*B1)*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases aw ca hz with ⟨hc0,hq1⟩;rcases aw ca hq1 with ⟨hc1,hq2⟩;rcases aw ca hq2 with ⟨hc2,hq3⟩;rcases aw ca hq3 with ⟨hc3,hq4⟩;rcases aw ca hq4 with ⟨hc4,hc5⟩;rw [hc0,hc1,hc2,hc3,hc4,hc5]
 . rw [if_neg hz];dsimp only
   rw [aO h0,aH ca h0,aO h1,aH ca h1,aO h2,aH ca h2,aO h3,aH ca h3,aO h4,aH ca h4]
lemma cA (f:ℕ->ℕ):ap 0 f=f 0:=by
 unfold ap;simp
lemma cd (f:ℕ->ℕ):ap 1 f=f 0+f 1*B1:=by
 unfold ap;simp [sum_range_succ]
lemma bU (f:ℕ->ℕ):ap 2 f=f 0+(f 1+f 2*B1)*B1:=by
 unfold ap;simp [sum_range_succ];ring
lemma ce (f:ℕ->ℕ):ap 3 f=f 0+(f 1+(f 2+f 3*B1)*B1)*B1:=by
 unfold ap;simp [sum_range_succ];ring
lemma cX (f:ℕ->ℕ) :
   ap 4 f=f 0+(f 1+(f 2+(f 3+f 4*B1)*B1)*B1)*B1:=by
 unfold ap;simp [sum_range_succ];ring
lemma iw (f:ℕ->ℕ) :
   ap 5 f=f 0+(f 1+(f 2+(f 3+(f 4+f 5*B1)*B1)*B1)*B1)*B1:=by
 unfold ap;simp [sum_range_succ];ring
lemma eM (f:ℕ->ℕ->ℕ->ℕ):as 0 f=f 0 0 0:=by
 unfold as;simp [cA]
lemma eO (f:ℕ->ℕ->ℕ->ℕ) :
   as 1 f=ap 1 (fun a1=>f 0 a1 (1-a1))+f 1 0 0*B6:=by
 unfold as;simp [sum_range_succ,cA]
lemma eP (f:ℕ->ℕ->ℕ->ℕ) :
   as 2 f=ap 2 (fun a1=>f 0 a1 (2-a1))+(ap 1 (fun a1=>f 1 a1 (1-a1))+f 2 0 0*B6)*B6:=by
 unfold as;simp [sum_range_succ,cA];ring
lemma gM (f:ℕ->ℕ->ℕ->ℕ) :
   as 3 f=ap 3 (fun a1=>f 0 a1 (3-a1))+(ap 2 (fun a1=>f 1 a1 (2-a1))+(ap 1 (fun a1=>f 2 a1 (1-a1))+f 3 0 0*B6)*B6)*B6:=by
 unfold as;simp [sum_range_succ,cA];ring
lemma gN (f:ℕ->ℕ->ℕ->ℕ) :
   as 4 f=ap 4 (fun a1=>f 0 a1 (4-a1))+(ap 3 (fun a1=>f 1 a1 (3-a1))+(ap 2 (fun a1=>f 2 a1 (2-a1))+(ap 1 (fun a1=>f 3 a1 (1-a1))+f 4 0 0*B6)*B6)*B6)*B6:=by
 unfold as;simp [sum_range_succ,cA];ring
lemma gO (f:ℕ->ℕ->ℕ->ℕ) :
   as 5 f=ap 5 (fun a1=>f 0 a1 (5-a1))+(ap 4 (fun a1=>f 1 a1 (4-a1))+(ap 3 (fun a1=>f 2 a1 (3-a1))+(ap 2 (fun a1=>f 3 a1 (2-a1))+(ap 1 (fun a1=>f 4 a1 (1-a1))+f 5 0 0*B6)*B6)*B6)*B6)*B6:=by
 unfold as;simp [sum_range_succ,cA];ring
lemma hY {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=1->f a0 a1 ec< B1) :
   lc (as 1 f)=(f 0 0 1,f 0 1 0,f 1 0 0):=by
 have hr0:ap 1 (fun a1=>f 0 a1 (1-a1))< B6:=aZ (by omega) (fun a ha=>hb 0 a (1-a) (by omega));unfold lc
 by_cases hz:Nat.beq (as 1 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aX] at hz
   rw [hz 0 0 (by omega),hz 0 1 (by omega),hz 1 0 (by omega)]
 . rw [if_neg hz,eO];dsimp only
   rw [aO hr0,aH be hr0,cd,eF (hb 0 0 1 rfl)]
lemma hZ {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=2->f a0 a1 ec< B1) :
   ld (as 2 f)=⟨f 0 0 2,f 0 1 1,f 0 2 0,f 1 0 1,f 1 1 0,f 2 0 0⟩:=by
 have hr0:ap 2 (fun a1=>f 0 a1 (2-a1))< B6:=aZ (by omega) (fun a ha=>hb 0 a (2-a) (by omega));have hr1:ap 1 (fun a1=>f 1 a1 (1-a1))< B6:=aZ (by omega) (fun a ha=>hb 1 a (1-a) (by omega));unfold ld
 by_cases hz:Nat.beq (as 2 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aX] at hz
   rw [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 2 0 (by omega)]
 . rw [if_neg hz,eP];dsimp only
   rw [aO hr0,aH be hr0,bU,dJ (hb 0 0 2 rfl) (hb 0 1 1 rfl)];dsimp only;split_ifs with hq1
   . rw [Nat.beq_eq] at hq1;rcases aw be hq1 with ⟨h1,h2⟩
     rw [aG] at h1;rw [h1 0 (by omega),h1 1 (by omega),h2]
   . rw [aO hr1,aH be hr1,cd,eF (hb 1 0 1 rfl)]
lemma ia {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=3->f a0 a1 ec< B1) :
   lf (as 3 f)=((f 0 0 3,f 0 1 2,f 0 2 1,f 0 3 0),(f 1 0 2,f 1 1 1,f 1 2 0),(f 2 0 1,f 2 1 0),f 3 0 0):=by
 have hr0:ap 3 (fun a1=>f 0 a1 (3-a1))< B6:=aZ (by omega) (fun a ha=>hb 0 a (3-a) (by omega));have hr1:ap 2 (fun a1=>f 1 a1 (2-a1))< B6:=aZ (by omega) (fun a ha=>hb 1 a (2-a) (by omega));have hr2:ap 1 (fun a1=>f 2 a1 (1-a1))< B6:=aZ (by omega) (fun a ha=>hb 2 a (1-a) (by omega));unfold lf
 by_cases hz:Nat.beq (as 3 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aX] at hz
   simp only [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 0 3 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 1 2 (by omega),hz 2 0 (by omega),hz 2 1 (by omega),hz 3 0 (by omega)]
 . rw [if_neg hz,gM];dsimp only
   rw [aO hr0,aH be hr0,ce,dK (hb 0 0 3 rfl) (hb 0 1 2 rfl) (hb 0 2 1 rfl)];split_ifs with hq1 hq2
   . rw [Nat.beq_eq] at hq1;rcases aw be hq1 with ⟨h1,hq⟩
     rcases aw be hq with ⟨h2,h3⟩;rw [aG] at h1 h2;simp only [h1 0 (by omega),h1 1 (by omega),h1 2 (by omega),h2 0 (by omega),h2 1 (by omega),h3]
   . rw [aH be hr1] at hq2
     rw [aO hr1,bU,dJ (hb 1 0 2 rfl) (hb 1 1 1 rfl)];rw [Nat.beq_eq] at hq2;rcases aw be hq2 with ⟨h2,h3⟩;rw [aG] at h2;simp only [h2 0 (by omega),h2 1 (by omega),h3]
   . rw [aO hr1,aH be hr1,bU,dJ (hb 1 0 2 rfl) (hb 1 1 1 rfl),aO hr2,aH be hr2,cd,eF (hb 2 0 1 rfl)]
lemma ib {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=4->f a0 a1 ec< B1) :
   lg (as 4 f)=((f 0 0 4,f 0 1 3,f 0 2 2,f 0 3 1,f 0 4 0),(f 1 0 3,f 1 1 2,f 1 2 1,f 1 3 0),(f 2 0 2,f 2 1 1,f 2 2 0),(f 3 0 1,f 3 1 0),f 4 0 0):=by
 have hr0:ap 4 (fun a1=>f 0 a1 (4-a1))< B6:=aZ (by omega) (fun a ha=>hb 0 a (4-a) (by omega));have hr1:ap 3 (fun a1=>f 1 a1 (3-a1))< B6:=aZ (by omega) (fun a ha=>hb 1 a (3-a) (by omega));have hr2:ap 2 (fun a1=>f 2 a1 (2-a1))< B6:=aZ (by omega) (fun a ha=>hb 2 a (2-a) (by omega));have hr3:ap 1 (fun a1=>f 3 a1 (1-a1))< B6:=aZ (by omega) (fun a ha=>hb 3 a (1-a) (by omega));unfold lg
 by_cases hz:Nat.beq (as 4 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aX] at hz
   simp only [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 0 3 (by omega),hz 0 4 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 1 2 (by omega),hz 1 3 (by omega),hz 2 0 (by omega),hz 2 1 (by omega),hz 2 2 (by omega),hz 3 0 (by omega),hz 3 1 (by omega),hz 4 0 (by omega)]
 . rw [if_neg hz,gN];dsimp only
   rw [aO hr0,aH be hr0,cX,eG (hb 0 0 4 rfl) (hb 0 1 3 rfl) (hb 0 2 2 rfl) (hb 0 3 1 rfl)];split_ifs with hq1 hq2 hq3
   . rw [Nat.beq_eq] at hq1;rcases aw be hq1 with ⟨h1,hq1'⟩
     rcases aw be hq1' with ⟨h2,hq2'⟩;rcases aw be hq2' with ⟨h3,h4⟩;rw [aG] at h1 h2 h3;simp only [h1 0 (by omega),h1 1 (by omega),h1 2 (by omega),h1 3 (by omega),h2 0 (by omega),h2 1 (by omega),h2 2 (by omega),h3 0 (by omega),h3 1 (by omega),h4]
   . rw [aH be hr1] at hq2
     rw [aO hr1,ce,dK (hb 1 0 3 rfl) (hb 1 1 2 rfl) (hb 1 2 1 rfl)];rw [Nat.beq_eq] at hq2;rcases aw be hq2 with ⟨h2,hq2'⟩;rcases aw be hq2' with ⟨h3,h4⟩;rw [aG] at h2 h3;simp only [h2 0 (by omega),h2 1 (by omega),h2 2 (by omega),h3 0 (by omega),h3 1 (by omega),h4]
   . rw [aH be hr1,aH be hr2] at hq3
     rw [aO hr1,aH be hr1,ce,dK (hb 1 0 3 rfl) (hb 1 1 2 rfl) (hb 1 2 1 rfl),aO hr2,bU,dJ (hb 2 0 2 rfl) (hb 2 1 1 rfl)];rw [Nat.beq_eq] at hq3;rcases aw be hq3 with ⟨h3,h4⟩;rw [aG] at h3;simp only [h3 0 (by omega),h3 1 (by omega),h4]
   . rw [aO hr1,aH be hr1,ce,dK (hb 1 0 3 rfl) (hb 1 1 2 rfl) (hb 1 2 1 rfl),aO hr2,aH be hr2,bU,dJ (hb 2 0 2 rfl) (hb 2 1 1 rfl),aO hr3,aH be hr3,cd,eF (hb 3 0 1 rfl)]
lemma ic {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=5->f a0 a1 ec< B1) :
   lh (as 5 f)=((f 0 0 5,f 0 1 4,f 0 2 3,f 0 3 2,f 0 4 1,f 0 5 0),(f 1 0 4,f 1 1 3,f 1 2 2,f 1 3 1,f 1 4 0),(f 2 0 3,f 2 1 2,f 2 2 1,f 2 3 0),(f 3 0 2,f 3 1 1,f 3 2 0),(f 4 0 1,f 4 1 0),f 5 0 0):=by
 have hr0:ap 5 (fun a1=>f 0 a1 (5-a1))< B6:=aZ (by omega) (fun a ha=>hb 0 a (5-a) (by omega));have hr1:ap 4 (fun a1=>f 1 a1 (4-a1))< B6:=aZ (by omega) (fun a ha=>hb 1 a (4-a) (by omega));have hr2:ap 3 (fun a1=>f 2 a1 (3-a1))< B6:=aZ (by omega) (fun a ha=>hb 2 a (3-a) (by omega));have hr3:ap 2 (fun a1=>f 3 a1 (2-a1))< B6:=aZ (by omega) (fun a ha=>hb 3 a (2-a) (by omega));have hr4:ap 1 (fun a1=>f 4 a1 (1-a1))< B6:=aZ (by omega) (fun a ha=>hb 4 a (1-a) (by omega));unfold lh
 by_cases hz:Nat.beq (as 5 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,aX] at hz
   simp only [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 0 3 (by omega),hz 0 4 (by omega),hz 0 5 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 1 2 (by omega),hz 1 3 (by omega),hz 1 4 (by omega),hz 2 0 (by omega),hz 2 1 (by omega),hz 2 2 (by omega),hz 2 3 (by omega),hz 3 0 (by omega),hz 3 1 (by omega),hz 3 2 (by omega),hz 4 0 (by omega),hz 4 1 (by omega),hz 5 0 (by omega)]
 . rw [if_neg hz,gO];dsimp only
   rw [aO hr0,aH be hr0,iw,kK (hb 0 0 5 rfl) (hb 0 1 4 rfl) (hb 0 2 3 rfl) (hb 0 3 2 rfl) (hb 0 4 1 rfl)];split_ifs with hq1 hq2 hq3 hq4
   . rw [Nat.beq_eq] at hq1;rcases aw be hq1 with ⟨h1,hq1'⟩
     rcases aw be hq1' with ⟨h2,hq2'⟩;rcases aw be hq2' with ⟨h3,hq3'⟩;rcases aw be hq3' with ⟨h4,h5⟩;rw [aG] at h1 h2 h3 h4;simp only [h1 0 (by omega),h1 1 (by omega),h1 2 (by omega),h1 3 (by omega),h1 4 (by omega),h2 0 (by omega),h2 1 (by omega),h2 2 (by omega),h2 3 (by omega),h3 0 (by omega),h3 1 (by omega),h3 2 (by omega),h4 0 (by omega),h4 1 (by omega),h5]
   . rw [aH be hr1] at hq2
     rw [aO hr1,cX,eG (hb 1 0 4 rfl) (hb 1 1 3 rfl) (hb 1 2 2 rfl) (hb 1 3 1 rfl)];rw [Nat.beq_eq] at hq2;rcases aw be hq2 with ⟨h2,hq2'⟩;rcases aw be hq2' with ⟨h3,hq3'⟩;rcases aw be hq3' with ⟨h4,h5⟩;rw [aG] at h2 h3 h4;simp only [h2 0 (by omega),h2 1 (by omega),h2 2 (by omega),h2 3 (by omega),h3 0 (by omega),h3 1 (by omega),h3 2 (by omega),h4 0 (by omega),h4 1 (by omega),h5]
   . rw [aH be hr1,aH be hr2] at hq3
     rw [aO hr1,aH be hr1,cX,eG (hb 1 0 4 rfl) (hb 1 1 3 rfl) (hb 1 2 2 rfl) (hb 1 3 1 rfl),aO hr2,ce,dK (hb 2 0 3 rfl) (hb 2 1 2 rfl) (hb 2 2 1 rfl)];rw [Nat.beq_eq] at hq3;rcases aw be hq3 with ⟨h3,hq3'⟩;rcases aw be hq3' with ⟨h4,h5⟩;rw [aG] at h3 h4;simp only [h3 0 (by omega),h3 1 (by omega),h3 2 (by omega),h4 0 (by omega),h4 1 (by omega),h5]
   . rw [aH be hr1,aH be hr2,aH be hr3] at hq4
     rw [aO hr1,aH be hr1,cX,eG (hb 1 0 4 rfl) (hb 1 1 3 rfl) (hb 1 2 2 rfl) (hb 1 3 1 rfl),aO hr2,aH be hr2,ce,dK (hb 2 0 3 rfl) (hb 2 1 2 rfl) (hb 2 2 1 rfl),aO hr3,bU,dJ (hb 3 0 2 rfl) (hb 3 1 1 rfl)];rw [Nat.beq_eq] at hq4;rcases aw be hq4 with ⟨h4,h5⟩;rw [aG] at h4;simp only [h4 0 (by omega),h4 1 (by omega),h5]
   . rw [aO hr1,aH be hr1,cX,eG (hb 1 0 4 rfl) (hb 1 1 3 rfl) (hb 1 2 2 rfl) (hb 1 3 1 rfl),aO hr2,aH be hr2,ce,dK (hb 2 0 3 rfl) (hb 2 1 2 rfl) (hb 2 2 1 rfl),aO hr3,aH be hr3,bU,dJ (hb 3 0 2 rfl) (hb 3 1 1 rfl),aO hr4,aH be hr4,cd,eF (hb 4 0 1 rfl)]
lemma fl {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec≤ 5->f a0 a1 ec< B1)
   {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 5) (hec:ec≤ 3) :
   ((co (au f)).getA a0 a1).getC ec=f a0 a1 ec:=by
 have ha0:a0≤ 5:=by omega
 have ha1:a1≤ 5:=by omega
 unfold co
 by_cases hz:(au f).isZero=true
 . rw [if_pos hz]
   unfold bh.isZero au at hz;rw [Nat.beq_eq] at hz;change ((as 0 f+as 1 f)+(as 2 f+as 3 f))+(as 4 f+as 5 f)=0 at hz;have h0:as 0 f=0:=by omega
   have h1:as 1 f=0:=by omega
   have h2:as 2 f=0:=by omega
   have h3:as 3 f=0:=by omega
   have h4:as 4 f=0:=by omega
   have h5:as 5 f=0:=by omega
   rw [aX] at h0 h1 h2 h3 h4 h5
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
 . rw [if_neg hz];dsimp only [au]
   rw [hY (fun x y z h=>hb x y z (by omega)),hZ (fun x y z h=>hb x y z (by omega)),ia (fun x y z h=>hb x y z (by omega)),ib (fun x y z h=>hb x y z (by omega)),ic (fun x y z h=>hb x y z (by omega)),eM]
   interval_cases a0 <;> interval_cases a1 <;> interval_cases ec <;> (try omega) <;> rfl
def bx.NzValid (m:bx):Prop:=m.nz=false->∀ (i j:Fin 3) (ec:ℕ),ec≤ 3->(m.getM i j).getC ec=0
lemma bx.nzValid_zero:bx.zero.NzValid:=by
 intro _ i j ec _;fin_cases i <;> fin_cases j <;> interval_cases ec <;> rfl
lemma bx.nzValid_mkMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22:bE) :
   (bn a00 a01 a02 a10 a11 a12 a20 a21 a22).NzValid:=by
 intro hnz i j ec hec;unfold bn at hnz;simp only [Bool.not_eq_false',Nat.beq_eq,bE.sum4,aC] at hnz
 fin_cases i <;> fin_cases j <;> interval_cases ec <;> simp only [bx.getM,bE.getC,bn] <;> omega
lemma ij (a0 a1 ec:ℕ):(cn.zeroPoly.getA a0 a1).getC ec=0:=by
 unfold cn.zeroPoly cn.getA;have h0:bE.zero.getC ec=0:=by cases ec with | zero=>rfl | succ e=>cases e with | zero=>rfl | succ e=>cases e with | zero=>rfl | succ e=>cases e <;> rfl
 split <;> exact h0
lemma g9 (a0 a1:ℕ):cn.zeroMat3.getA a0 a1=bx.zero:=by
 unfold cn.zeroMat3 cn.getA;split <;> rfl
lemma io (u00 u01 u02 u10 u11 u12 u20 u21 u22:cn bE)
   (a0 a1:ℕ) (ha:a0+a1≤ 5) (i j:Fin 3) :
   let arr:cn bx:=⟨bn u00.x0 u01.x0 u02.x0 u10.x0 u11.x0 u12.x0 u20.x0 u21.x0 u22.x0,bn u00.x1 u01.x1 u02.x1 u10.x1 u11.x1 u12.x1 u20.x1 u21.x1 u22.x1,bn u00.x2 u01.x2 u02.x2 u10.x2 u11.x2 u12.x2 u20.x2 u21.x2 u22.x2,bn u00.x3 u01.x3 u02.x3 u10.x3 u11.x3 u12.x3 u20.x3 u21.x3 u22.x3,bn u00.x4 u01.x4 u02.x4 u10.x4 u11.x4 u12.x4 u20.x4 u21.x4 u22.x4,bn u00.x5 u01.x5 u02.x5 u10.x5 u11.x5 u12.x5 u20.x5 u21.x5 u22.x5,bn u00.x6 u01.x6 u02.x6 u10.x6 u11.x6 u12.x6 u20.x6 u21.x6 u22.x6,bn u00.x7 u01.x7 u02.x7 u10.x7 u11.x7 u12.x7 u20.x7 u21.x7 u22.x7,bn u00.x8 u01.x8 u02.x8 u10.x8 u11.x8 u12.x8 u20.x8 u21.x8 u22.x8,bn u00.x9 u01.x9 u02.x9 u10.x9 u11.x9 u12.x9 u20.x9 u21.x9 u22.x9,bn u00.x10 u01.x10 u02.x10 u10.x10 u11.x10 u12.x10 u20.x10 u21.x10 u22.x10,bn u00.x11 u01.x11 u02.x11 u10.x11 u11.x11 u12.x11 u20.x11 u21.x11 u22.x11,bn u00.x12 u01.x12 u02.x12 u10.x12 u11.x12 u12.x12 u20.x12 u21.x12 u22.x12,bn u00.x13 u01.x13 u02.x13 u10.x13 u11.x13 u12.x13 u20.x13 u21.x13 u22.x13,bn u00.x14 u01.x14 u02.x14 u10.x14 u11.x14 u12.x14 u20.x14 u21.x14 u22.x14,bn u00.x15 u01.x15 u02.x15 u10.x15 u11.x15 u12.x15 u20.x15 u21.x15 u22.x15,bn u00.x16 u01.x16 u02.x16 u10.x16 u11.x16 u12.x16 u20.x16 u21.x16 u22.x16,bn u00.x17 u01.x17 u02.x17 u10.x17 u11.x17 u12.x17 u20.x17 u21.x17 u22.x17,bn u00.x18 u01.x18 u02.x18 u10.x18 u11.x18 u12.x18 u20.x18 u21.x18 u22.x18,bn u00.x19 u01.x19 u02.x19 u10.x19 u11.x19 u12.x19 u20.x19 u21.x19 u22.x19,bn u00.x20 u01.x20 u02.x20 u10.x20 u11.x20 u12.x20 u20.x20 u21.x20 u22.x20⟩
   (arr.getA a0 a1).getM i j=(match i.val,j.val with
      | 0,0=>u00 | 0,1=>u01 | 0,2=>u02
      | 1,0=>u10 | 1,1=>u11 | 1,2=>u12
      | 2,0=>u20 | 2,1=>u21 | _,_=>u22).getA a0 a1∧(arr.getA a0 a1).NzValid:=by
 have ha0:a0≤ 5:=by omega
 have ha1:a1≤ 5:=by omega
 dsimp only
 interval_cases a0 <;> interval_cases a1 <;> (try omega) <;>
   exact ⟨by fin_cases i <;> fin_cases j <;> rfl,bx.nzValid_mkMat3 _ _ _ _ _ _ _ _ _⟩
lemma jj (v00 v01 v02 v10 v11 v12 v20 v21 v22:bh)
   (f:Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (hv:∀ i j:Fin 3,(match i.val,j.val with
     | 0,0=>v00 | 0,1=>v01 | 0,2=>v02
     | 1,0=>v10 | 1,1=>v11 | 1,2=>v12
     | 2,0=>v20 | 2,1=>v21 | _,_=>v22)=au (f i j))
   (hb:∀ i j a0 a1 ec,a0+a1+ec≤ 5->f i j a0 a1 ec< B1)
   {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 5) (hec:ec≤ 3) (i j:Fin 3) :
   let c:=cm ⟨v00,v01,v02⟩ ⟨v10,v11,v12⟩ ⟨v20,v21,v22⟩
   ((c.getA a0 a1).getM i j).getC ec=f i j a0 a1 ec∧(c.getA a0 a1).NzValid:=by
 dsimp only;unfold cm
 by_cases hz:v00.isZero&&v01.isZero&&v02.isZero&&v10.isZero&&v11.isZero&&v12.isZero&&v20.isZero&&v21.isZero&&v22.isZero
 . rw [if_pos hz]
   have jN:(au (f i j)).isZero=true:=by
     simp only [Bool.and_eq_true] at hz;rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,k5⟩,eQ⟩,eC⟩,h20⟩,kG⟩,jJ⟩;have hvi:=hv i j
     fin_cases i <;> fin_cases j <;> (dsimp only at hvi;rw [← hvi];assumption)
   have oP:=fl (hb i j) ha hec
   have h0:((co (au (f i j))).getA a0 a1).getC ec=0:=by
     unfold co;rw [if_pos jN,ij]
   rw [h0] at oP;rw [g9];exact ⟨by rw [← oP];exact bx.nzValid_zero rfl i j ec hec,bx.nzValid_zero⟩
 . rw [if_neg hz];dsimp only
   rcases io (co v00) (co v01) (co v02)
     (co v10) (co v11) (co v12) (co v20) (co v21) (co v22)
     a0 a1 (by omega) i j with ⟨hm,hnz⟩
   refine ⟨?_,hnz⟩;rw [hm];have hvi:=hv i j
   fin_cases i <;> fin_cases j <;>
     (simp only at hvi ⊢;rw [hvi];exact fl (hb _ _) ha hec)
lemma jW (r:ℕ) (f g:ℕ->ℕ) :
   ap r (fun a=>f a+g a)=ap r f+ap r g:=by
 unfold ap;simp [add_mul,sum_add_distrib]
lemma jt (k:ℕ) (f g:ℕ->ℕ->ℕ->ℕ) :
   as k (fun a0 a1 ec=>f a0 a1 ec+g a0 a1 ec)=as k f+as k g:=by
 unfold as;simp only [jW,add_mul,sum_add_distrib]
lemma gw (f g:ℕ->ℕ->ℕ->ℕ) :
   bh.add (au f) (au g)=au (fun a0 a1 ec=>f a0 a1 ec+g a0 a1 ec):=by
 simp only [bh.add,au,jt];rfl
def ep (b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ):ℕ->ℕ->ℕ->ℕ:=fun a0 a1 ec=>if b0≤ a0∧b1≤ a1∧dec≤ ec then f (a0-b0) (a1-b1) (ec-dec) else 0
lemma ju (r b1:ℕ) (f:ℕ->ℕ) :
   ap r (fun a1=>if b1≤ a1 then f (a1-b1) else 0)=if b1≤ r then ap (r-b1) f*B1 ^ b1 else 0:=by
 unfold ap;split_ifs with hle
 . rw [sum_mul]
   have jT:∑ a1∈range (r+1),(if b1≤ a1 then f (a1-b1) else 0)*B1 ^ a1=∑ a1∈(range (r+1)).filter (fun a1=>b1≤ a1),f (a1-b1)*B1 ^ a1:=by
     rw [sum_filter];refine sum_congr rfl fun a _=>by split_ifs <;> simp
   rw [jT];symm;refine sum_nbij' (fun a=>a+b1) (fun a=>a-b1) ?_ ?_ ?_ ?_ ?_
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a _;simp
   . intro a ha;simp only [mem_filter,mem_range] at ha;omega
   . intro a _;simp only [Nat.add_sub_cancel];rw [pow_add];ring
 . apply sum_eq_zero;intro a ha;simp only [mem_range] at ha
   dsimp only;rw [if_neg (by omega),zero_mul]
lemma jv (r m:ℕ) (hm:m≤ r) (f:ℕ->ℕ) :
   ap r (fun a1=>if a1≤ m then f a1 else 0)=ap m f:=by
 unfold ap
 have j4:range (m+1)⊆range (r+1):=by
   intro a ha;simp only [mem_range] at ha ⊢;omega
 rw [← sum_subset j4]
 . refine sum_congr rfl fun a ha=>?_
   simp only [mem_range] at ha;dsimp only;rw [if_pos (by omega)]
 . intro a ha hna;simp only [mem_range] at ha hna;dsimp only;rw [if_neg (by omega),zero_mul]
lemma iv (k b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   as k (ep b0 b1 dec f)=if b0+b1+dec≤ k then
       as (k-(b0+b1+dec)) f*(B6 ^ b0*B1 ^ b1)
     else 0:=by
 unfold as ep;split_ifs with hle
 . rw [sum_mul]
   have jT:∑ a0∈range (k+1),ap (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
         then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)*B6 ^ a0=∑ a0∈(range (k+1)).filter (fun a0=>b0≤ a0∧a0+b1+dec≤ k),ap (k-a0-dec-b1) (fun a1=>f (a0-b0) a1 (k-a0-dec-b1-a1))*B1 ^ b1*B6 ^ a0:=by
     rw [sum_filter];refine sum_congr rfl fun a0 ha0=>?_;simp only [mem_range] at ha0;split_ifs with ha
     . have h1:ap (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
           then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=ap (k-a0) (fun a1=>if a1≤ k-a0-dec
             then (if b1≤ a1 then f (a0-b0) (a1-b1) (k-a0-dec-a1) else 0) else 0):=by
         unfold ap;refine sum_congr rfl fun a1 ha1=>?_;simp only [mem_range] at ha1;dsimp only
         by_cases h1:b1≤ a1 <;> by_cases h2:a1≤ k-a0-dec
         . rw [if_pos (by omega),if_pos h2,if_pos h1,show k-a0-a1-dec=k-a0-dec-a1 by omega]
         . rw [if_neg (by omega),if_neg h2]
         . rw [if_neg (by omega),if_pos h2,if_neg h1]
         . rw [if_neg (by omega),if_neg h2]
       have h2:ap (k-a0-dec) (fun a1=>if b1≤ a1
           then f (a0-b0) (a1-b1) (k-a0-dec-b1-(a1-b1)) else 0)=ap (k-a0-dec) (fun a1=>if b1≤ a1
             then f (a0-b0) (a1-b1) (k-a0-dec-a1) else 0):=by
         unfold ap;refine sum_congr rfl fun a1 _=>?_;dsimp only;split_ifs with hb1
         . rw [show k-a0-dec-b1-(a1-b1)=k-a0-dec-a1 by omega]
         . rfl
       rw [h1,jv (k-a0) (k-a0-dec) (by omega),← h2,ju (k-a0-dec) b1 (fun a1=>f (a0-b0) a1 (k-a0-dec-b1-a1)),if_pos (by omega)]
     . suffices ap (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
           then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=0 by rw [this,zero_mul]
       rw [aG];intro a1 ha1;rw [if_neg (by omega)]
   rw [jT];symm;refine sum_nbij' (fun a=>a+b0) (fun a=>a-b0) ?_ ?_ ?_ ?_ ?_
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a _;simp
   . intro a ha;simp only [mem_filter,mem_range] at ha;omega
   . intro a ha;simp only [mem_range] at ha
     simp only [Nat.add_sub_cancel];rw [show k-(a+b0)-dec-b1=k-(b0+b1+dec)-a by omega,pow_add];ring
 . apply sum_eq_zero;intro a0 ha0;simp only [mem_range] at ha0
   suffices ap (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
       then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=0 by rw [this,zero_mul]
   rw [aG];intro a1 ha1;rw [if_neg (by omega)]
lemma cc (b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   au (ep b0 b1 dec f)=⟨if b0+b1+dec≤ 0 then as (0-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 1 then as (1-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 2 then as (2-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 3 then as (3-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 4 then as (4-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 5 then as (5-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0⟩:=by
 simp only [au,iv]
lemma iW (f):bh.sh1_0 (au f)=au (ep 0 0 1 f):=by
 rw [cc];simp [bh.sh1_0,au]
lemma fN (f):bh.sh1_1 (au f)=au (ep 0 1 0 f):=by
 rw [cc];simp [bh.sh1_1,au]
lemma iX (f):bh.sh2_1 (au f)=au (ep 0 1 1 f):=by
 rw [cc];simp [bh.sh2_1,au]
lemma fO (f):bh.sh1_2 (au f)=au (ep 1 0 0 f):=by
 rw [cc];simp [bh.sh1_2,au]
lemma iY (f):bh.sh2_2 (au f)=au (ep 1 0 1 f):=by
 rw [cc];simp [bh.sh2_2,au]
lemma fP (f):bh.sh2_3 (au f)=au (ep 1 1 0 f):=by
 rw [cc];simp [bh.sh2_3,au,← l8]
lemma iZ (f):bh.sh3_3 (au f)=au (ep 1 1 1 f):=by
 rw [cc];simp [bh.sh3_3,au,← l8]
def bD (i:Fin 17):Bool × Bool × Bool × Bool × Bool × Bool:=match i.val with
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
def aE (i:Fin 3):Bool × Bool:=match i.val with
 | 0=>(false,false)
 | 1=>(true,false)
 | _=>(true,true)
inductive aJ
 | plain | intReq | int2zReq | twoRow | twoRowHit | intOpt | intZero
 deriving DecidableEq
def jx (i:Fin 17):ℕ:=(bD i).1.toNat
def jy (i:Fin 17):ℕ:=(bD i).2.1.toNat
def pj (i:Fin 17):ℕ:=(bD i).2.2.1.toNat
def ea (mode:aJ) (di:Fin 17):ℕ:=match mode with
 | .plain | .int2zReq | .intOpt=>pj di
 | .intReq | .twoRow | .twoRowHit | .intZero=>0
def iV (mode:aJ) (di:Fin 17):ℕ:=match mode with
 | .int2zReq=>if (bD di).2.2.1 then 1 else 2
 | _=>1
def dX (mode:aJ) (si di:Fin 17):Bool:=
 let (p0,p1,p2,nd0,nd1,nd2):=bD si
 let (b0,b1,b2,dn0,dn1,dn2):=bD di
 let eu:=(!nd0||b0==p0)&&(!nd1||b1==p1)
 match mode with
 | .twoRow=>!p2&&!nd2&&!b2&&eu&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1))&&!dn2
 | .twoRowHit=>!p2&&!nd2&&!b2&&!b1&&eu&&(dn0==!(b0==b1||b0==p0))&&!dn1&&!dn2
 | .plain=>eu&&(!nd2||b2)&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&(dn2==(b2&&!b1&&!p2))
 | .intReq=>eu&&(!nd2||b2)&&b2&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
 | .int2zReq | .intOpt=>eu&&(!nd2||b2)&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
 | .intZero=>eu&&(!nd2||b2)&&!b2&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
def eA (c9:Fin 7) (cS:Fin 3) (si:Fin 17) (b0 b1:Bool):Bool:=
 let (p0,p1,p2,nd0,nd1,nd2):=bD si
 let (r0,r1,reqR0,reqR1):=bT c9
 let (cR,reqCR):=aE cS
 let n0:=!(b0==b1||b0==p0)
 let n1:=b1&&!b0&&!p1&&!cR
 let cRs:=cR&&(b1||p2)
 (!nd0||b0==p0)&&(!nd1||b1==p1)&&(!nd2||cR)&&(!n0||b0==r0)&&(!n1||b1==r1)&&(!reqR0||b0==r0)&&(!reqR1||b1==r1)&&(!reqCR||cRs)
def kp (bQ:Fin 7) (bO:Fin 3) (b0 b1:Bool) (si:Fin 17):Bool:=
 let (p0,p1,reqL0,reqL1):=bT bQ
 let (cL,reqCL):=aE bO
 let (sb0,sb1,sb2,sn0,sn1,sn2):=bD si
 (!reqL0||b0==p0)&&(!reqL1||b1==p1)&&(sb0==b0)&&(sb1==b1)&&(sb2==cL)&&(sn0==!(b0==b1||b0==p0))&&(sn1==(b1&&!b0&&!p1&&!cL))&&(sn2==(reqCL&&!b1))
def de (bQ:Fin 7) (bO:Fin 3) (si:Fin 17) (a0 a1 ec:ℕ):ℕ:=∑ b0:Bool,∑ b1:Bool,if kp bQ bO b0 b1 si&&(a0==b0.toNat)&&(a1==b1.toNat)&&(ec==0) then 1 else 0
def f8 (mode:aJ) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) (a0 a1 ec:ℕ):ℕ:=iV mode di*ep (jx di) (jy di) (ea mode di)
   (fun x y z=>∑ si:Fin 17,if dX mode si di then f si x y z else 0) a0 a1 ec
def dx (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c9:Fin 7) (cS:Fin 3) (a0 a1 ec:ℕ):ℕ:=∑ b0:Bool,∑ b1:Bool,ep b0.toNat b1.toNat 0
     (fun x y z=>∑ si:Fin 17,if eA c9 cS si b0 b1 then f si x y z else 0) a0 a1 ec
def cY (f:Fin 17->ℕ->ℕ->ℕ->ℕ):fA:=⟨au (f 0),au (f 1),au (f 2),au (f 3),au (f 4),au (f 5),au (f 6),au (f 7),au (f 8),au (f 9),au (f 10),au (f 11),au (f 12),au (f 13),au (f 14),au (f 15),au (f 16)⟩
def dC {α:Type} (g:α->ℕ):List α->ℕ
 | []=>0
 | x :: xs=>xs.foldl (fun acc y=>acc+g y) (g x)
lemma jI {α:Type} (g:α->ℕ) (L:List α) :
   dC g L=(L.map g).sum:=by
 cases L with
 | nil=>rfl
 | cons x xs=>
     simp only [dC,List.map_cons,List.sum_cons]
     have h:∀ (acc:ℕ) (ys:List α),ys.foldl (fun a y=>a+g y) acc=acc+(ys.map g).sum:=by
       intro acc ys;induction ys generalizing acc with
       | nil=>simp
       | cons y ys ih=>simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih];omega
     exact h (g x) xs
lemma fY {α:Type} [DecidableEq α] (P:α->Bool) (g:α->ℕ) :
   ∀ (L:List α),L.Nodup->(∑ x∈L.toFinset,if P x then g x else 0)=((L.filter P).map g).sum
 | [],_=>by simp
 | x :: xs,hnd=>by
     rw [List.nodup_cons] at hnd;rw [List.toFinset_cons,sum_insert (by simp [hnd.1]),fY P g xs hnd.2];rw [List.filter_cons]
     cases hP:P x <;> simp
def cE:List (Fin 17):=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
lemma jX:List.finRange 17=cE:=by decide
lemma fX (P:Fin 17->Bool) (g:Fin 17->ℕ) :
   (∑ si:Fin 17,if P si then g si else 0)=dC g (cE.filter P):=by
 rw [jI,← jX,← fY P g (List.finRange 17) (List.nodup_finRange 17),List.toFinset_finRange]
lemma li (b0 b1 dec c:ℕ) (f:ℕ->ℕ->ℕ->ℕ) (a0 a1 ec:ℕ) :
   ep b0 b1 dec (fun x y z=>c*f x y z) a0 a1 ec=c*ep b0 b1 dec f a0 a1 ec:=by
 unfold ep;split_ifs <;> simp
lemma kh (b0 b1 dec a0 a1 ec:ℕ) :
   ep b0 b1 dec (fun _ _ _=>0) a0 a1 ec=0:=by
 unfold ep;split_ifs <;> rfl
lemma lI (f:ℕ->ℕ->ℕ->ℕ) (a0 a1 ec:ℕ) :
   ep 0 0 0 f a0 a1 ec=f a0 a1 ec:=by
 unfold ep;simp
lemma ie (mode:aJ) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) :
   f8 mode f di=ep (jx di) (jy di) (ea mode di)
       (fun x y z=>iV mode di*dC (fun si=>f si x y z)
         (cE.filter (fun si=>dX mode si di))):=by
 funext a0 a1 ec;simp only [f8,li,fX]
lemma gA (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c9:Fin 7) (cS:Fin 3) :
   dx f c9 cS=fun a0 a1 ec=>((ep 0 0 0 (fun x y z=>dC (fun si=>f si x y z) (cE.filter (fun si=>eA c9 cS si false false))) a0 a1 ec+ep 0 1 0 (fun x y z=>dC (fun si=>f si x y z) (cE.filter (fun si=>eA c9 cS si false true))) a0 a1 ec)+ep 1 0 0 (fun x y z=>dC (fun si=>f si x y z) (cE.filter (fun si=>eA c9 cS si true false))) a0 a1 ec)+ep 1 1 0 (fun x y z=>dC (fun si=>f si x y z) (cE.filter (fun si=>eA c9 cS si true true))) a0 a1 ec:=by
 funext a0 a1 ec;unfold dx;simp only [Fintype.sum_bool,Bool.toNat_false,Bool.toNat_true,fX];omega
def kj (wt x:ℕ):ℕ:=if wt=1 then x else wt*x
def jB (b0 b1 dec:ℕ) (g:ℕ->ℕ->ℕ->ℕ):ℕ->ℕ->ℕ->ℕ:=if b0=0∧b1=0∧dec=0 then g else ep b0 b1 dec g
def iI (mode:aJ) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17):ℕ->ℕ->ℕ->ℕ:=match cE.filter (fun si=>dX mode si di) with
 | []=>fun _ _ _=>0
 | x :: xs=>jB (jx di) (jy di) (ea mode di)
       (fun a0 a1 ec=>kj (iV mode di)
         (xs.foldl (fun acc y=>acc+f y a0 a1 ec) (f x a0 a1 ec)))
lemma jd (mode:aJ) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) :
   f8 mode f di=iI mode f di:=by
 rw [ie];unfold iI
 cases hL:cE.filter (fun si=>dX mode si di) with
 | nil=>
     funext a0 a1 ec;simp only [dC,mul_zero,kh]
 | cons x xs=>
     funext a0 a1 ec;unfold jB;split_ifs with h0
     . rcases h0 with ⟨hb0,hb1,hd⟩
       simp only [hb0,hb1,hd,lI,kj,dC];split_ifs with hw
       . rw [hw,one_mul]
       . rfl
     . simp only [kj,dC]
       split_ifs with hw
       . simp only [hw,one_mul]
       . rfl
def fe (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c9:Fin 7) (cS:Fin 3) (b0 b1:Bool) :
   Option (ℕ->ℕ->ℕ->ℕ):=match cE.filter (fun si=>eA c9 cS si b0 b1) with
 | []=>none
 | x :: xs=>some (jB b0.toNat b1.toNat 0
       (fun a0 a1 ec=>xs.foldl (fun acc y=>acc+f y a0 a1 ec) (f x a0 a1 ec)))
def gx:Option (ℕ->ℕ->ℕ->ℕ)->Option (ℕ->ℕ->ℕ->ℕ)->Option (ℕ->ℕ->ℕ->ℕ)
 | none,y=>y
 | some x,none=>some x
 | some x,some y=>some (fun a0 a1 ec=>x a0 a1 ec+y a0 a1 ec)
def ef:Option (ℕ->ℕ->ℕ->ℕ)->ℕ->ℕ->ℕ->ℕ
 | none=>fun _ _ _=>0
 | some x=>x
lemma jZ (x y:Option (ℕ->ℕ->ℕ->ℕ)) (a0 a1 ec:ℕ) :
   ef (gx x y) a0 a1 ec=ef x a0 a1 ec+ef y a0 a1 ec:=by
 cases x <;> cases y <;> simp [gx,ef]
lemma gS (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c9:Fin 7) (cS:Fin 3)
   (b0 b1:Bool) (a0 a1 ec:ℕ) :
   ef (fe f c9 cS b0 b1) a0 a1 ec=ep b0.toNat b1.toNat 0
       (fun x y z=>dC (fun si=>f si x y z) (cE.filter (fun si=>eA c9 cS si b0 b1)))
       a0 a1 ec:=by
 unfold fe
 cases cE.filter (fun si=>eA c9 cS si b0 b1) with
 | nil=>simp [ef,dC,kh]
 | cons x xs=>
     simp only [ef,jB,dC]
     cases b0 <;> cases b1 <;> simp [lI]
def gz (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c9:Fin 7) (cS:Fin 3):ℕ->ℕ->ℕ->ℕ:=ef (gx (gx (gx
   (fe f c9 cS false false) (fe f c9 cS false true))
   (fe f c9 cS true false)) (fe f c9 cS true true))
lemma id (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c9:Fin 7) (cS:Fin 3) :
   dx f c9 cS=gz f c9 cS:=by
 rw [gA];funext a0 a1 ec;simp only [gz,jZ,gS,Bool.toNat_false,Bool.toNat_true]
lemma fA.mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8
   a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 a14 b14 a15 b15 a16 b16:bh}
   (h0:a0=b0) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4)
   (h5:a5=b5) (h6:a6=b6) (h7:a7=b7) (h8:a8=b8) (h9:a9=b9)
   (k5:a10=b10) (eQ:a11=b11) (eC:a12=b12) (h13:a13=b13)
   (h14:a14=b14) (h15:a15=b15) (h16:a16=b16) :
   fA.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16=fA.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16:=by
 subst_vars;rfl
lemma fW (f):gL (cY f)=cY (f8 .plain f):=by
 simp only [gL,lA,k5,eQ,eC,kG,jJ,jw,n4,cY,gw,iW,fN,iX,fO,iY,fP,iZ,jd];apply fA.mk_eq <;> exact congrArg au rfl
lemma hK (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c9:Fin 7) (cS:Fin 3) :
   let a:=(dH (cY f)).get c9.val
   (match cS.val with | 0=>a.x0 | 1=>a.x1 | _=>a.x2)=au (dx f c9 cS):=by
 fin_cases c9 <;> fin_cases cS <;>
   (simp only [dH,lA,eQ,eC,jw,gu.get,cY,gw,fN,fO,fP,id];
    exact congrArg au rfl)
lemma go {bQ:Fin 7} {bO:Fin 3} {si:Fin 17} {a0 a1 ec:ℕ}
   (h:1< a0∨1< a1∨0< ec):de bQ bO si a0 a1 ec=0:=by
 unfold de;refine sum_eq_zero fun b0 _=>sum_eq_zero fun b1 _=>?_
 cases b0 <;> cases b1 <;> (simp only [Bool.toNat_false,Bool.toNat_true];split_ifs with hc <;> [skip;rfl])
 all_goals (simp only [Bool.and_eq_true,beq_iff_eq] at hc;omega)
lemma hJ (bQ:Fin 7) (bO:Fin 3) (si:Fin 17) :
   au (de bQ bO si)=⟨de bQ bO si 0 0 0,de bQ bO si 0 1 0*B1+de bQ bO si 1 0 0*B6,de bQ bO si 1 1 0*B7,0,0,0⟩:=by
 have hz:∀ a0 a1 ec,1< a0∨1< a1∨0< ec->de bQ bO si a0 a1 ec=0:=fun _ _ _ h=>go h;unfold au
 congr 1
 . exact eM _
 . rw [eO,cd,hz 0 0 1 (by omega),zero_add]
 . rw [eP,bU,cd,hz 0 0 2 (by omega),hz 0 1 1 (by omega),hz 0 2 0 (by omega),hz 1 0 1 (by omega),hz 2 0 0 (by omega),l8];ring
 . rw [aX];intro a0 a1 hle;exact hz a0 a1 (3-a0-a1) (by omega)
 . rw [aX];intro a0 a1 hle;exact hz a0 a1 (4-a0-a1) (by omega)
 . rw [aX];intro a0 a1 hle;exact hz a0 a1 (5-a0-a1) (by omega)
lemma bh.mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5:ℕ}
   (h0:a0=b0) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4) (h5:a5=b5) :
   bh.mk a0 a1 a2 a3 a4 a5=bh.mk b0 b1 b2 b3 b4 b5:=by
 subst_vars;rfl
lemma i8 (bQ:Fin 7) (bO:Fin 3) :
   i7 bQ.val bO.val=cY (de bQ bO):=by
 fin_cases bQ <;> fin_cases bO
 all_goals
   simp only [i7,lZ,cY,hJ,bh.zero];apply fA.mk_eq <;> (apply bh.mk_eq <;> decide +kernel)
def c7:List aJ->(Fin 17->ℕ->ℕ->ℕ->ℕ)->(Fin 17->ℕ->ℕ->ℕ->ℕ)
 | [],f=>f
 | m :: ms,f=>c7 ms (f8 m f)
lemma gg (ms1 ms2:List aJ) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) :
   c7 (ms1 ++ ms2) f=c7 ms2 (c7 ms1 f):=by
 induction ms1 generalizing f with
 | nil=>rfl
 | cons m ms ih=>exact ih (f8 m f)
def ey (b0 b1 b2 n0 n1 n2:Bool):Fin 17:=match b0,b1,b2,n0,n1,n2 with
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
def ej (mode:aJ) (si:Fin 17) (col:Bool × Bool × Bool):Option (Fin 17):=
 let (p0,p1,p2,nd0,nd1,nd2):=bD si
 let (b0,b1,b2):=col
 let eu:=(!nd0||b0==p0)&&(!nd1||b1==p1)
 match mode with
 | .twoRow=>if !p2&&!nd2&&!b2&&eu then
       some (ey b0 b1 false (!(b0==b1||b0==p0)) (b1&&!b0&&!p1) false)
     else none
 | .twoRowHit=>if !p2&&!nd2&&!b2&&!b1&&eu then
       some (ey b0 false false (!(b0==false||b0==p0)) false false)
     else none
 | .plain=>if eu&&(!nd2||b2) then
       some (ey b0 b1 b2 (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!b2) (b2&&!b1&&!p2))
     else none
 | .intReq=>if eu&&(!nd2||b2)&&b2 then
       some (ey b0 b1 true (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&false) false)
     else none
 | .int2zReq | .intOpt=>if eu&&(!nd2||b2) then
       some (ey b0 b1 b2 (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!b2) false)
     else none
 | .intZero=>if eu&&(!nd2||b2)&&!b2 then
       some (ey b0 b1 false (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&true) false)
     else none
def f5 (bQ:Fin 7) (bO:Fin 3) (col:Bool × Bool × Bool):Option (Fin 17):=
 let (p0,p1,reqL0,reqL1):=bT bQ
 let (cL,reqCL):=aE bO
 let (b0,b1,b2):=col
 if b2==cL&&(!reqL0||b0==p0)&&(!reqL1||b1==p1) then
   some (ey b0 b1 cL (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!cL) (reqCL&&!b1))
 else none
lemma gB (b0 b1 b2 n0 n1 n2:Bool) (di:Fin 17)
   (h0:b0=b1->n0=false)
   (h1:(b1=false∨b0=true∨b2=true)->n1=false)
   (h2:(b2=false∨b1=true)->n2=false) :
   ey b0 b1 b2 n0 n1 n2=di↔(bD di).1=b0∧(bD di).2.1=b1∧(bD di).2.2.1=b2∧(bD di).2.2.2.1=n0∧(bD di).2.2.2.2.1=n1∧(bD di).2.2.2.2.2=n2:=by
 have hst:∀ (d:Fin 17),ey (bD d).1 (bD d).2.1 (bD d).2.2.1 (bD d).2.2.2.1 (bD d).2.2.2.2.1 (bD d).2.2.2.2.2=d:=by
   decide
 have nt:∀ (a0 a1 a2 m0 m1 m2:Bool),(a0=a1->m0=false)->(a1=false∨a0=true∨a2=true->m1=false)->(a2=false∨a1=true->m2=false)->bD (ey a0 a1 a2 m0 m1 m2)=(a0,a1,a2,m0,m1,m2):=by
   intro a0 a1 a2 m0 m1 m2;cases a0 <;> cases a1 <;> cases a2 <;> cases m0 <;> cases m1 <;> cases m2 <;> decide
 constructor
 . rintro rfl;have:=nt b0 b1 b2 n0 n1 n2 h0 h1 h2;simp [this]
 . rintro ⟨e0,e1,e2,e3,e4,e5⟩;rw [← e0,← e1,← e2,← e3,← e4,← e5,hst di]
lemma db (bQ:Fin 7) (bO:Fin 3) (col:Bool × Bool × Bool) (si:Fin 17) :
   (f5 bQ bO col=some si)↔(col.2.2=(aE bO).1∧kp bQ bO col.1 col.2.1 si=true):=by
 rcases col with ⟨b0,b1,b2⟩;have hcr:(aE bO).1=false->(aE bO).2=false:=by fin_cases bO <;> decide
 unfold f5 kp
 generalize bT bQ=bt;rcases bt with ⟨p0,p1,reqL0,reqL1⟩
 generalize aE bO=ct at hcr ⊢;rcases ct with ⟨cL,reqCL⟩
 dsimp only at hcr ⊢;split_ifs with dN
 . rw [Option.some.injEq,gB _ _ _ _ _ _ si
     (by intro h;subst h;simp)
     (by rintro (h | h | h) <;> simp_all)
     (by rintro (h | h) <;> simp_all)]
   simp only [Bool.and_eq_true,beq_iff_eq] at dN ⊢
   tauto
 . simp only [false_iff,Bool.and_eq_true,beq_iff_eq] at dN ⊢
   tauto
lemma dc (mode:aJ) (si:Fin 17) (col:Bool × Bool × Bool) (di:Fin 17) :
   (ej mode si col=some di)↔(col=((bD di).1,(bD di).2.1,(bD di).2.2.1)∧dX mode si di=true):=by
 rcases col with ⟨b0,b1,b2⟩
 cases mode
 all_goals unfold ej dX
 all_goals generalize bD si=ts
 all_goals rcases ts with ⟨p0,p1,p2,nd0,nd1,nd2⟩
 all_goals dsimp only
 all_goals split_ifs with dN
 all_goals first | (generalize bD di=td;rcases td with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [false_iff,Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at dN ⊢;rintro ⟨⟨rfl,rfl,rfl⟩,h⟩;tauto) | (rw [Option.some.injEq,gB _ _ _ _ _ _ di (by intro h;cases h;simp) (by rintro (h | h | h) <;> (try cases h) <;> simp) (by rintro (h | h) <;> (try cases h) <;> simp)];generalize bD di=td;rcases td with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at dN ⊢;exact ⟨fun ⟨e0,e1,e2,e3,e4,e5⟩=>by rw [e0,e1,e2,e3,e4,e5];simp_all;try (cases b1 <;> cases b2 <;> cases p1 <;> simp_all),fun ⟨⟨rfl,rfl,rfl⟩,h⟩=>by simp_all⟩)
def iU (mode:aJ) (col:Bool × Bool × Bool):ℕ:=match mode with
 | .plain | .int2zReq | .intOpt=>col.2.2.toNat
 | .intReq | .twoRow | .twoRowHit | .intZero=>0
def jH (mode:aJ) (col:Bool × Bool × Bool):ℕ:=match mode with
 | .int2zReq=>if col.2.2 then 1 else 2
 | _=>1
def aF (bQ:Fin 7) (bO:Fin 3) (aa:List aJ)
   (s:Fin (aa.length+1)->Bool × Bool × Bool) :
   (k:ℕ)->k≤ aa.length->Option (Fin 17)
 | 0,_=>f5 bQ bO (s ⟨0,by omega⟩)
 | k+1,hk=>Option.bind (aF bQ bO aa s k (by omega))
       (fun si=>ej (aa.get ⟨k,hk⟩) si (s ⟨k+1,by omega⟩))
lemma fV (bQ:Fin 7) (bO:Fin 3) (aa:List aJ) (m:aJ)
   (s:Fin (aa.length+1)->Bool × Bool × Bool)
   (s':Fin ((aa ++ [m]).length+1)->Bool × Bool × Bool)
   (hs:∀ i:Fin (aa.length+1),s' ⟨i.val,by simp only [List.length_append,List.length_singleton];omega⟩=s i)
   (k:ℕ) (hk:k≤ aa.length) :
   aF bQ bO (aa ++ [m]) s' k (by simp only [List.length_append,List.length_singleton];omega)=aF bQ bO aa s k hk:=by
 induction k with
 | zero=>
     unfold aF;have h0:=hs ⟨0,by omega⟩;dsimp only at h0;rw [h0]
 | succ k ih=>
     unfold aF;rw [ih (by omega)]
     have ik:(aa ++ [m]).get ⟨k,by simp only [List.length_append,List.length_singleton];omega⟩=aa.get ⟨k,hk⟩:=by
       simp [List.get_eq_getElem,List.getElem_append_left hk]
     have hsk:=hs ⟨k+1,by omega⟩;dsimp only at hsk;rw [ik,hsk]
def am {L:ℕ} (s:Fin L->Bool × Bool × Bool):ℕ:=∑ i:Fin L,(s i).1.toNat
def aj {L:ℕ} (s:Fin L->Bool × Bool × Bool):ℕ:=∑ i:Fin L,(s i).2.1.toNat
def dz (aa:List aJ) (s:Fin (aa.length+1)->Bool × Bool × Bool):ℕ:=∑ k:Fin aa.length,iU (aa.get k) (s ⟨k.val+1,by omega⟩)
def el (aa:List aJ) (s:Fin (aa.length+1)->Bool × Bool × Bool):ℕ:=∏ k:Fin aa.length,jH (aa.get k) (s ⟨k.val+1,by omega⟩)
def al (aa:List aJ) (s:Fin (aa.length+2)->Bool × Bool × Bool):ℕ:=∑ k:Fin aa.length,iU (aa.get k) (s ⟨k.val+1,by omega⟩)
def ar (aa:List aJ) (s:Fin (aa.length+2)->Bool × Bool × Bool):ℕ:=∏ k:Fin aa.length,jH (aa.get k) (s ⟨k.val+1,by omega⟩)
def ae (bQ c9:Fin 7) (bO cS:Fin 3) (aa:List aJ)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Bool:=
 let last:=s ⟨aa.length+1,by omega⟩
 (last.2.2==(aE cS).1)&&match aF bQ bO aa (fun i=>s ⟨i.val,by omega⟩) aa.length le_rfl with
 | none=>false
 | some si=>eA c9 cS si last.1 last.2.1
lemma jf {n:ℕ} {α:Type} [Fintype α] (F:(Fin (n+1)->α)->ℕ) :
   (∑ s:Fin (n+1)->α,F s)=∑ p:(Fin n->α) × α,F (Fin.snoc p.1 p.2):=by
 let e:(Fin n->α) × α ≃ (Fin (n+1)->α):={ toFun:=fun p=>Fin.snoc p.1 p.2,invFun:=fun s=>(Fin.init s,s (Fin.last n)),left_inv:=fun ⟨s,a⟩=>by ext i <;> simp [Fin.init,Fin.snoc],right_inv:=fun s=>Fin.snoc_init_self s }
 exact (Fintype.sum_equiv e _ _ (fun _=>rfl)).symm
lemma f9 (bQ:Fin 7) (bO:Fin 3) (aa:List aJ) :
   ∀ (si:Fin 17) (a0 a1 ec:ℕ),c7 aa (de bQ bO) si a0 a1 ec=∑ s:Fin (aa.length+1)->Bool × Bool × Bool,if aF bQ bO aa s aa.length le_rfl=some si∧am s=a0∧aj s=a1∧dz aa s=ec
         then el aa s else 0:=by
 induction aa using List.reverseRecOn with
 | nil=>
     intro si a0 a1 ec;simp only [c7,List.length_nil,aF,am,aj,dz,el]
     let e:(Bool × Bool × Bool) ≃ (Fin 1->Bool × Bool × Bool):={ toFun:=fun x _=>x,invFun:=fun s=>s 0,left_inv:=fun _=>rfl,right_inv:=fun s=>by funext i;fin_cases i;rfl }
     rw [← Fintype.sum_equiv e _ _ (fun _=>rfl)];unfold de;rw [Fintype.sum_prod_type]
     simp_rw [Fintype.sum_prod_type]
     refine sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>?_;simp only [Fintype.sum_bool,e,Equiv.coe_fn_mk,db]
     cases hcr:(aE bO).1 <;>
       (simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,↓reduceIte,Nat.zero_add,Nat.add_zero];split_ifs with h1 h2 <;>
         simp_all [Bool.and_eq_true,beq_iff_eq])
 | append_singleton aa m ih=>
     intro di a0 a1 ec;rw [gg,c7];dsimp only [c7];unfold f8
     let N:=(aa ++ [m]).length
     have hN:N=aa.length+1:=by simp [N]
     let mC:(Fin (aa.length+1)->Bool × Bool × Bool) × (Bool × Bool × Bool) ≃
         (Fin (aa.length+2)->Bool × Bool × Bool):={ toFun:=fun p=>Fin.snoc p.1 p.2,invFun:=fun s=>(Fin.init s,s (Fin.last (aa.length+1))),left_inv:=fun ⟨s,a⟩=>by simp [Fin.init_snoc,Fin.snoc_last],right_inv:=fun s=>Fin.snoc_init_self s }
     let eN:(Fin (aa.length+1)->Bool × Bool × Bool) × (Bool × Bool × Bool) ≃
         (Fin (N+1)->Bool × Bool × Bool):=mC.trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _))
     symm;rw [← Fintype.sum_equiv eN _ _ (fun _=>rfl),Fintype.sum_prod_type];have mI:∀ (s:Fin (aa.length+1)->Bool × Bool × Bool) (col:Bool × Bool × Bool),
         let s':=eN (s,col)
         (if aF bQ bO (aa ++ [m]) s' (aa ++ [m]).length le_rfl=some di∧am s'=a0∧aj s'=a1∧dz (aa ++ [m]) s'=ec
          then el (aa ++ [m]) s' else 0)=(if col=((bD di).1,(bD di).2.1,(bD di).2.2.1)∧jx di≤ a0∧jy di≤ a1∧ea m di≤ ec
          then iV m di*∑ si:Fin 17,if dX m si di then
            (if aF bQ bO aa s aa.length le_rfl=some si∧am s=a0-jx di∧aj s=a1-jy di∧dz aa s=ec-ea m di
             then el aa s else 0) else 0
          else 0):=by
       intro s col;dsimp only
       have iR:∀ i:Fin (aa.length+1),eN (s,col) ⟨i.val,by simp only [N,List.length_append,List.length_singleton];omega⟩=s i:=by
         intro i;simp only [eN,mC,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.arrowCongr_apply,finCongr_symm];exact Fin.snoc_castSucc (α:=fun _=>Bool × Bool × Bool) col s i
       have iP:eN (s,col) ⟨aa.length+1,by simp only [N,List.length_append,List.length_singleton];omega⟩=col:=by
         simp only [eN,mC,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.arrowCongr_apply,finCongr_symm];exact Fin.snoc_last (α:=fun _=>Bool × Bool × Bool) col s
       have j5:aF bQ bO (aa ++ [m]) (eN (s,col)) (aa ++ [m]).length le_rfl=Option.bind (aF bQ bO aa s aa.length le_rfl) (fun si=>ej m si col):=by
         have h1:∀ (k:ℕ) (hk:k≤ (aa ++ [m]).length),k=aa.length+1->aF bQ bO (aa ++ [m]) (eN (s,col)) k hk=Option.bind (aF bQ bO aa s aa.length le_rfl) (fun si=>ej m si col):=by
           intro k hk nn;subst nn;conv_lhs=>unfold aF
           rw [fV bQ bO aa m s (eN (s,col)) iR aa.length le_rfl]
           have ik:(aa ++ [m]).get ⟨aa.length,hk⟩=m:=by
             simp [List.get_eq_getElem]
           rw [ik,iP]
         exact h1 _ le_rfl (by simp)
       have hA0:am (eN (s,col))=am s+col.1.toNat:=by
         unfold am;rw [← Equiv.sum_comp (finCongr (show aa.length+1+1=(aa ++ [m]).length+1 by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun i _=>congrArg (fun p=>p.1.toNat) (iR i)
         . exact congrArg (fun p=>p.1.toNat) iP
       have hA1:aj (eN (s,col))=aj s+col.2.1.toNat:=by
         unfold aj;rw [← Equiv.sum_comp (finCongr (show aa.length+1+1=(aa ++ [m]).length+1 by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun i _=>congrArg (fun p=>p.2.1.toNat) (iR i)
         . exact congrArg (fun p=>p.2.1.toNat) iP
       have hEC:dz (aa ++ [m]) (eN (s,col))=dz aa s+iU m col:=by
         unfold dz;rw [← Equiv.sum_comp (finCongr (show aa.length+1=(aa ++ [m]).length by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun k _=>?_
           have ik:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc)=aa.get k:=by
             simp [List.get_eq_getElem,List.getElem_append_left k.isLt]
           have hs1:=iR ⟨k.val+1,by omega⟩;have kD:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨k.val+1,by simp only [List.length_append,List.length_singleton];omega⟩:=Fin.ext rfl;rw [ik,kD,hs1]
         . have ik:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length))=m:=by
             simp [List.get_eq_getElem]
           have kD:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length)).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨aa.length+1,by simp⟩:=Fin.ext rfl;rw [ik,kD,iP]
       have hWt:el (aa ++ [m]) (eN (s,col))=el aa s*jH m col:=by
         unfold el;rw [← Equiv.prod_comp (finCongr (show aa.length+1=(aa ++ [m]).length by simp)),Fin.prod_univ_castSucc]
         congr 1
         . refine prod_congr rfl fun k _=>?_
           have ik:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc)=aa.get k:=by
             simp [List.get_eq_getElem,List.getElem_append_left k.isLt]
           have hs1:=iR ⟨k.val+1,by omega⟩;have kD:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨k.val+1,by simp only [List.length_append,List.length_singleton];omega⟩:=Fin.ext rfl;rw [ik,kD,hs1]
         . have ik:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length))=m:=by
             simp [List.get_eq_getElem]
           have kD:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length)).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨aa.length+1,by simp⟩:=Fin.ext rfl;rw [ik,kD,iP]
       rw [j5,hA0,hA1,hEC,hWt]
       cases hopt:aF bQ bO aa s aa.length le_rfl with
       | none=>
           simp only [Option.bind_none,reduceCtorEq,false_and,↓reduceIte,sum_const_zero,mul_zero,ite_self]
       | some si0=>
           simp only [Option.bind_some,dc,Option.some.injEq];have kB:(∑ si:Fin 17,if dX m si di=true then
               if si0=si∧am s=a0-jx di∧aj s=a1-jy di∧dz aa s=ec-ea m di
               then el aa s else 0 else 0)=if dX m si0 di=true∧am s=a0-jx di∧aj s=a1-jy di∧dz aa s=ec-ea m di then el aa s else 0:=by
             rw [sum_eq_single si0]
             . split_ifs <;> tauto
             . intro si _ hne;split_ifs with h1 h2
               . exact absurd h2.1.symm hne
               . rfl
               . rfl
             . intro h;exact absurd (mem_univ si0) h
           rw [kB]
           by_cases jQ:col=((bD di).1,(bD di).2.1,(bD di).2.2.1)
           . subst jQ
             have ox:iU m ((bD di).1,(bD di).2.1,(bD di).2.2.1)=ea m di:=by
               cases m <;> rfl
             have pu:jH m ((bD di).1,(bD di).2.1,(bD di).2.2.1)=iV m di:=by
               cases m <;> rfl
             rw [ox,pu];have qo:((bD di).1,(bD di).2.1,(bD di).2.2.1).1.toNat=jx di:=rfl;have pz:((bD di).1,(bD di).2.1,(bD di).2.2.1).2.1.toNat=jy di:=rfl;rw [qo,pz];simp only [true_and]
             by_cases h1:dX m si0 di=true∧am s+jx di=a0∧aj s+jy di=a1∧dz aa s+ea m di=ec
             . rw [if_pos h1,if_pos ⟨by omega,by omega,by omega⟩,if_pos ⟨h1.1,by omega,by omega,by omega⟩,mul_comm]
             . rw [if_neg h1]
               by_cases h2:jx di≤ a0∧jy di≤ a1∧ea m di≤ ec
               . rw [if_pos h2,if_neg (fun h3=>h1 ⟨h3.1,by omega,by omega,by omega⟩),mul_zero]
               . rw [if_neg h2]
           . simp only [jQ,false_and,↓reduceIte]
     simp_rw [mI]
     rw [sum_comm];rw [sum_eq_single ((bD di).1,(bD di).2.1,(bD di).2.2.1)]
     . unfold ep
       by_cases hle:jx di≤ a0∧jy di≤ a1∧ea m di≤ ec
       . rw [if_pos hle]
         simp only [true_and,hle,↓reduceIte];rw [← mul_sum,sum_comm]
         exact congrArg (iV m di*·) (sum_congr rfl fun si _=>by
           split_ifs with hok
           . exact (ih si (a0-jx di) (a1-jy di) (ec-ea m di)).symm
           . simp)
       . rw [if_neg hle]
         simp only [true_and,hle,↓reduceIte,sum_const_zero,mul_zero]
     . intro col _ hne
       refine sum_eq_zero fun s _=>by rw [if_neg (by tauto)]
     . intro h;exact absurd (mem_univ _) h
lemma dW (bQ c9:Fin 7) (bO cS:Fin 3) (aa:List aJ)
   (a0 a1 ec:ℕ) :
   dx (c7 aa (de bQ bO)) c9 cS a0 a1 ec=∑ s:Fin (aa.length+2)->Bool × Bool × Bool,if ae bQ c9 bO cS aa s=true∧am s=a0∧aj s=a1∧al aa s=ec
       then ar aa s else 0:=by
 symm;rw [jf,Fintype.sum_prod_type];have mI:∀ (s:Fin (aa.length+1)->Bool × Bool × Bool) (col:Bool × Bool × Bool),(if ae bQ c9 bO cS aa (Fin.snoc s col)=true∧am (Fin.snoc s col)=a0∧aj (Fin.snoc s col)=a1∧al aa (Fin.snoc s col)=ec
      then ar aa (Fin.snoc s col) else 0)=(if col.2.2=(aE cS).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1
      then ∑ si:Fin 17,if eA c9 cS si col.1 col.2.1=true then
        (if aF bQ bO aa s aa.length le_rfl=some si∧am s=a0-col.1.toNat∧aj s=a1-col.2.1.toNat∧dz aa s=ec
         then el aa s else 0) else 0
      else 0):=by
   intro s col
   have mz:(fun i:Fin (aa.length+1)=>Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩)=s:=by
     funext i;have hi:(⟨i.val,Nat.lt_succ_of_lt i.isLt⟩:Fin (aa.length+2))=i.castSucc:=rfl;rw [hi,Fin.snoc_castSucc]
   have lL:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨aa.length+1,by omega⟩=col:=by
     have hl:(⟨aa.length+1,by omega⟩:Fin (aa.length+2))=Fin.last (aa.length+1):=rfl;rw [hl,Fin.snoc_last]
   have hA0:am (Fin.snoc s col)=am s+col.1.toNat:=by
     unfold am;rw [Fin.sum_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.snoc_last]
   have hA1:aj (Fin.snoc s col)=aj s+col.2.1.toNat:=by
     unfold aj;rw [Fin.sum_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.snoc_last]
   have hEC:al aa (Fin.snoc s col)=dz aa s:=by
     unfold al dz;refine sum_congr rfl fun k _=>?_;have hk:(⟨k.val+1,by omega⟩:Fin (aa.length+2))=(⟨k.val+1,by omega⟩:Fin (aa.length+1)).castSucc:=rfl
     have h1:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨k.val+1,by omega⟩=s ⟨k.val+1,by omega⟩:=by
       rw [hk,Fin.snoc_castSucc]
     exact congrArg (iU _) h1
   have hWt:ar aa (Fin.snoc s col)=el aa s:=by
     unfold ar el;refine prod_congr rfl fun k _=>?_;have hk:(⟨k.val+1,by omega⟩:Fin (aa.length+2))=(⟨k.val+1,by omega⟩:Fin (aa.length+1)).castSucc:=rfl
     have h1:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨k.val+1,by omega⟩=s ⟨k.val+1,by omega⟩:=by
       rw [hk,Fin.snoc_castSucc]
     exact congrArg (jH _) h1
   unfold ae;dsimp only;rw [lL,mz,hA0,hA1,hEC,hWt]
   cases hopt:aF bQ bO aa s aa.length le_rfl with
   | none=>simp
   | some si0=>
       have kB:(∑ si:Fin 17,if eA c9 cS si col.1 col.2.1=true then
           if some si0=some si∧am s=a0-col.1.toNat∧aj s=a1-col.2.1.toNat∧dz aa s=ec then el aa s else 0 else 0)=if eA c9 cS si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧aj s=a1-col.2.1.toNat∧dz aa s=ec then el aa s else 0:=by
         rw [sum_eq_single si0]
         . split_ifs <;> tauto
         . intro si _ hne;split_ifs with h1 h2
           . exact absurd (Option.some.inj h2.1).symm hne
           . rfl
           . rfl
         . intro h;exact absurd (mem_univ si0) h
       rw [kB]
       have dN:((col.2.2==(aE cS).1&&eA c9 cS si0 col.1 col.2.1)=true∧am s+col.1.toNat=a0∧aj s+col.2.1.toNat=a1∧dz aa s=ec)↔((col.2.2=(aE cS).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1)∧(eA c9 cS si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧aj s=a1-col.2.1.toNat∧dz aa s=ec)):=by
         simp only [Bool.and_eq_true,beq_iff_eq];constructor
         . rintro ⟨⟨h1,h2⟩,h3,h4,h5⟩
           exact ⟨⟨h1,by omega,by omega⟩,⟨h2,by omega,by omega,h5⟩⟩
         . rintro ⟨⟨h1,hle0,oZ⟩,⟨h2,h3,h4,h5⟩⟩
           exact ⟨⟨h1,h2⟩,by omega,by omega,h5⟩
       by_cases hc1:col.2.2=(aE cS).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1
       . rw [if_pos hc1]
         by_cases hc2:eA c9 cS si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧aj s=a1-col.2.1.toNat∧dz aa s=ec
         . rw [if_pos (dN.mpr ⟨hc1,hc2⟩),if_pos hc2]
         . rw [if_neg (fun h=>hc2 (dN.mp h).2),if_neg hc2]
       . rw [if_neg (fun h=>hc1 (dN.mp h).1),if_neg hc1]
 simp_rw [mI]
 rw [sum_comm,Fintype.sum_prod_type];unfold dx ep;refine sum_congr rfl fun b0 _=>?_;rw [Fintype.sum_prod_type];refine sum_congr rfl fun b1 _=>?_;rw [Fintype.sum_bool]
 cases hcr:(aE cS).1 <;>
   (simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,↓reduceIte,sum_const_zero,Nat.zero_add,Nat.add_zero,Nat.zero_le,and_true,Nat.sub_zero];
    split_ifs with hle
    . rw [sum_comm];refine sum_congr rfl fun si _=>?_
      split_ifs with hok
      . exact (f9 bQ bO aa si (a0-b0.toNat) (a1-b1.toNat) ec).symm
      . simp
    . simp)
lemma dQ:∀ (m k:ℕ),(univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=k)).card≤ m ^ k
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
       have mH:0< m:=Nat.pos_of_ne_zero hm0
       let g:(Fin m->Bool)->Fin m × (Fin m->Bool):=fun v=>if h:v∈S then
           let j:=Classical.choose (hex v h)
           (j,Function.update v j false)
         else (⟨0,mH⟩,v)
       have mo:∀ v∈S,g v∈(univ:Finset (Fin m)) ×ˢ T:=by
         intro v hv;simp only [g,dif_pos hv,mem_product,mem_univ,true_and,T,mem_filter];have hj:v (Classical.choose (hex v hv))=true:=Classical.choose_spec (hex v hv);have eK:=(mem_filter.mp hv).2
         have hupd:∑ i:Fin m,(Function.update v (Classical.choose (hex v hv)) false i).toNat+1=∑ i:Fin m,(v i).toNat:=by
           rw [← add_sum_erase _ _ (mem_univ (Classical.choose (hex v hv))),← add_sum_erase _ _ (mem_univ (Classical.choose (hex v hv)))];have h1:(Function.update v (Classical.choose (hex v hv)) false (Classical.choose (hex v hv))).toNat=0:=by simp
           have h2:(v (Classical.choose (hex v hv))).toNat=1:=by simp [hj]
           have ph:∑ i∈univ.erase (Classical.choose (hex v hv)),(Function.update v (Classical.choose (hex v hv)) false i).toNat=∑ i∈univ.erase (Classical.choose (hex v hv)),(v i).toNat:=sum_congr rfl fun i hi=>by
               rw [Function.update_of_ne (ne_of_mem_erase hi)]
           rw [h1,h2,ph];omega
         omega
       have nO:Set.InjOn g S:=by
         intro v hv w hw hvw;simp only [mem_coe] at hv hw;dsimp only [g] at hvw;rw [dif_pos hv,dif_pos hw] at hvw;rcases Prod.mk.inj hvw with ⟨hj_eq,hf_eq⟩;have hvj:v (Classical.choose (hex v hv))=true:=Classical.choose_spec (hex v hv);have hwj:w (Classical.choose (hex w hw))=true:=Classical.choose_spec (hex w hw);funext i
         by_cases hi:i=Classical.choose (hex v hv)
         . subst hi;rw [hvj,hj_eq,hwj]
         . have hiw:i≠Classical.choose (hex w hw):=by rw [← hj_eq];exact hi
           have:=congrFun hf_eq i;rwa [Function.update_of_ne hi,Function.update_of_ne hiw] at this
       calc S.card≤ ((univ:Finset (Fin m)) ×ˢ T).card:=card_le_card_of_injOn g mo nO
         _=m*T.card:=by simp [card_product]
         _≤ m*m ^ k:=Nat.mul_le_mul_left m (dQ m k)
         _=m ^ (k+1):=by rw [pow_succ']
def cu (aa:List aJ):ℕ:=(aa.map fun m=>match m with | .int2zReq=>2 | _=>1).prod
lemma gr (aa:List aJ) (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   ar aa s≤ cu aa:=by
 unfold ar cu
 have fJ:(aa.map fun m=>match m with | .int2zReq=>2 | _=>1).prod=∏ k:Fin aa.length,match aa.get k with | .int2zReq=>2 | _=>1:=by
   rw [← List.prod_ofFn];congr 1;apply List.ext_getElem <;> simp
 rw [fJ];refine prod_le_prod' fun k _=>?_;unfold jH;cases aa.get k <;> simp;split_ifs <;> omega
lemma gn (bQ c9:Fin 7) (bO cS:Fin 3) (aa:List aJ)
   (a0 a1 ec:ℕ) :
   dx (c7 aa (de bQ bO)) c9 cS a0 a1 ec≤ cu aa*(aa.length+2) ^ (a0+a1+ec):=by
 rw [dW]
 let m:=aa.length+2
 let P:(Fin m->Bool × Bool × Bool)->Prop:=fun s=>ae bQ c9 bO cS aa s=true∧am s=a0∧aj s=a1∧al aa s=ec
 have oZ:(∑ s:Fin m->Bool × Bool × Bool,if P s then ar aa s else 0)≤ (univ.filter (fun s=>P s)).card*cu aa:=by
   rw [← sum_filter]
   calc ∑ s∈univ.filter (fun s=>P s),ar aa s
      ≤ ∑ _∈univ.filter (fun s=>P s),cu aa:=sum_le_sum fun s _=>gr aa s
     _=(univ.filter (fun s=>P s)).card*cu aa:=by simp
 let isEcPos (i:Fin m):Bool:=if h:0< i.val∧i.val-1< aa.length then
     match aa.get ⟨i.val-1,h.2⟩ with
     | .plain | .int2zReq | .intOpt=>true
     | _=>false
   else false
 let mi:(Fin m->Bool × Bool × Bool)->(Fin m->Bool) × (Fin m->Bool) × (Fin m->Bool):=fun s=>(fun i=>(s i).1,fun i=>(s i).2.1,fun i=>if isEcPos i then (s i).2.2 else false)
 have mG:∀ s,ae bQ c9 bO cS aa s=true->∀ i:Fin m,isEcPos i=false->(s i).2.2=if i.val=0 then (aE bO).1
         else if h:i.val-1< aa.length then
           match aa.get ⟨i.val-1,h⟩ with | .intReq=>true | _=>false
         else (aE cS).1:=by
   intro s hok i hne;unfold ae at hok;dsimp only at hok;simp only [Bool.and_eq_true,beq_iff_eq] at hok
   cases hpref:aF bQ bO aa (fun j=>s ⟨j.val,by omega⟩) aa.length le_rfl with
   | none=>simp [hpref] at hok
   | some siEnd=>
       have fx:∀ k (hk:k≤ aa.length),∃ si,aF bQ bO aa (fun j=>s ⟨j.val,by omega⟩) k hk=some si:=by
         intro k hk
         have pg:∀ t,∀ (ht:t≤ aa.length),(∃ si,aF bQ bO aa (fun j=>s ⟨j.val,by omega⟩) t ht=some si)->∀ u (hu:u≤ t),∃ si,aF bQ bO aa (fun j=>s ⟨j.val,by omega⟩) u (by omega)=some si:=by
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
                 unfold aF at hsi
                 cases hprev:aF bQ bO aa (fun j=>s ⟨j.val,by omega⟩) t (by omega) with
                 | none=>simp [hprev] at hsi
                 | some si'=>exact iht (by omega) ⟨si',hprev⟩ u (by omega)
         exact pg aa.length le_rfl ⟨siEnd,hpref⟩ k hk
       have nj:i.val< aa.length+2:=i.isLt
       by_cases hi0:i.val=0
       . rw [if_pos hi0]
         rcases fx 0 (Nat.zero_le _) with ⟨si0,hsi0⟩;unfold aF at hsi0;rw [db] at hsi0;have k0:i=⟨0,by omega⟩:=Fin.ext hi0;rw [k0];exact hsi0.1
       . rw [if_neg hi0]
         by_cases him:i.val-1< aa.length
         . rw [dif_pos him]
           have k0:i=⟨(i.val-1)+1,by omega⟩:=Fin.ext (by dsimp only;omega);rcases fx (i.val-1+1) (by omega) with ⟨si1,hsi1⟩;unfold aF at hsi1
           cases hprev:aF bQ bO aa (fun j=>s ⟨j.val,by omega⟩) (i.val-1) (by omega) with
           | none=>simp [hprev] at hsi1
           | some si0=>
               rw [hprev,Option.bind_some] at hsi1;rw [dc] at hsi1;simp only [isEcPos,show 0< i.val∧i.val-1< aa.length from ⟨by omega,him⟩] at hne;have ou:(s i).2.2=(s ⟨i.val-1+1,by omega⟩).2.2:=congrArg (fun x=>(s x).2.2) k0;rw [ou,show (s ⟨i.val-1+1,by omega⟩).2.2=(bD si1).2.2.1 from congrArg (fun p=>p.2.2) hsi1.1];have cO:=hsi1.2
               cases hmd:aa.get ⟨i.val-1,him⟩ <;> simp only [hmd] at hne cO ⊢
               all_goals try contradiction
               . unfold dX at cO;simp only [Bool.and_eq_true] at cO;exact cO.1.1.1.2
               . unfold dX at cO;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cO;tauto
               . unfold dX at cO;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cO;tauto
               . unfold dX at cO;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cO;tauto
         . rw [dif_neg him]
           have k0:i=⟨aa.length+1,by omega⟩:=Fin.ext (by dsimp only;omega);rw [k0];exact hok.1
 let F0:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=a0)
 let F1:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=a1)
 let F2:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=ec)
 have mo:∀ s∈univ.filter (fun s=>P s),mi s∈F0 ×ˢ (F1 ×ˢ F2):=by
   intro s hs;simp only [mem_filter,mem_univ,true_and,P] at hs;simp only [mi,mem_product,F0,F1,F2,mem_filter,mem_univ,true_and];refine ⟨hs.2.1,hs.2.2.1,?_⟩;rw [← hs.2.2.2];unfold al
   have jT:∑ j:Fin m,(if isEcPos j=true then (s j).2.2 else false).toNat=∑ j∈(univ:Finset (Fin m)).filter (fun j=>0< j.val∧j.val-1< aa.length),(if isEcPos j=true then (s j).2.2 else false).toNat:=by
     symm;refine sum_subset (filter_subset _ _) fun j _ hnj=>?_;simp only [mem_filter,mem_univ,true_and] at hnj;have hne:isEcPos j=false:=dif_neg hnj;rw [hne];rfl
   rw [jT];symm;refine sum_bij (fun (k:Fin aa.length) _=>(⟨k.val+1,by omega⟩:Fin m)) ?_ ?_ ?_ ?_
   . intro k _;simp only [mem_filter,mem_univ,true_and];omega
   . intro k1 _ k2 _ h;apply Fin.ext;have:=congrArg Fin.val h;dsimp only at this;omega
   . intro j hj;simp only [mem_filter,mem_univ,true_and] at hj
     refine ⟨⟨j.val-1,hj.2⟩,mem_univ _,Fin.ext (by dsimp only;omega)⟩
   . intro k _
     have hk:0< (k.val+1)∧(k.val+1)-1< aa.length:=⟨by omega,by omega⟩;have nn:(⟨(k.val+1)-1,hk.2⟩:Fin aa.length)=k:=Fin.ext (by dsimp only;omega);simp only [isEcPos,dif_pos hk,nn,iU]
     cases aa.get k <;> simp
 have nO:Set.InjOn mi (univ.filter (fun s=>P s)):=by
   intro s hs t ht hst;simp only [mem_coe,mem_filter,mem_univ,true_and,P] at hs ht;simp only [mi,Prod.mk.injEq] at hst;funext i;have h1:=congrFun hst.1 i;have h2:=congrFun hst.2.1 i;have h3:=congrFun hst.2.2 i
   cases mH:isEcPos i
   . have hs2:=mG s hs.1 i mH
     have ht2:=mG t ht.1 i mH;exact Prod.ext h1 (Prod.ext h2 (hs2.trans ht2.symm))
   . simp only [mH,↓reduceIte] at h3
     exact Prod.ext h1 (Prod.ext h2 h3)
 have fz:(univ.filter (fun s=>P s)).card≤ m ^ (a0+a1+ec):=by
   calc (univ.filter (fun s=>P s)).card
      ≤ (F0 ×ˢ (F1 ×ˢ F2)).card:=card_le_card_of_injOn mi mo nO
     _=F0.card*(F1.card*F2.card):=by simp [card_product]
     _≤ m ^ a0*(m ^ a1*m ^ ec):=Nat.mul_le_mul (dQ m a0) (Nat.mul_le_mul (dQ m a1) (dQ m ec))
     _=m ^ (a0+a1+ec):=by rw [← pow_add,← pow_add,add_assoc]
 calc (∑ s:Fin m->Bool × Bool × Bool,if P s then ar aa s else 0)
    ≤ (univ.filter (fun s=>P s)).card*cu aa:=oZ
   _≤ m ^ (a0+a1+ec)*cu aa:=Nat.mul_le_mul_right _ fz
   _=cu aa*m ^ (a0+a1+ec):=mul_comm _ _
def cg (bQ:Fin 7) (bO:Fin 3) (t:ℕ) (st:dw):Prop:=st.vp=cY (c7 (List.replicate t .plain) (de bQ bO))
lemma iD (bQ:Fin 7) (bO:Fin 3) :
   cg bQ bO 1 (aK bQ.val bO.val):=by
 unfold cg aK;rw [i8 bQ bO];simp [fW,c7]
lemma iK {bQ:Fin 7} {bO:Fin 3} {t:ℕ} {st:dw}
   (hst:cg bQ bO t st) :
   cg bQ bO (t+1) (aM st):=by
 unfold cg at hst ⊢;unfold aM;rw [hst,fW,List.replicate_succ',gg];rfl
def bL (a:dh) (bQ:Fin 7) (bO:Fin 3):dw:=
 let r:=a.get bQ.val
 match bO.val with | 0=>r.x0 | 1=>r.x1 | _=>r.x2
lemma ig (k:ℕ) (bQ:Fin 7) (bO:Fin 3) :
   cg bQ bO (k+1) (bL (er k cQ) bQ bO):=by
 have ps:∀ (k t:ℕ) (a:dh),(∀ bQ bO,cg bQ bO t (bL a bQ bO))->∀ bQ bO,cg bQ bO (t+k) (bL (er k a) bQ bO):=by
   intro k;induction k with
   | zero=>intro t a ha bQ bO;simpa [er] using ha bQ bO
   | succ k ih=>
       intro t a ha bQ bO
       have fx:∀ bQ bO,cg bQ bO (t+1) (bL (jC a) bQ bO):=by
         intro br cr
         have ik:bL (jC a) br cr=aM (bL a br cr):=by
           fin_cases br <;> fin_cases cr <;> rfl
         rw [ik];exact iK (ha br cr)
       have nI:=ih (t+1) (jC a) fx bQ bO;rwa [show t+1+k=t+(k+1) by omega] at nI
 have mz:∀ bQ bO,cg bQ bO 1 (bL cQ bQ bO):=by
   intro br cr
   have ik:bL cQ br cr=aK br.val cr.val:=by
     fin_cases br <;> fin_cases cr <;> rfl
   rw [ik];exact iD br cr
 have nI:=ps k 1 cQ mz bQ bO;rwa [add_comm] at nI
lemma cM (a b:ℕ):Nat.mul a b=a*b:=rfl
lemma bm (a b:ℕ):Nat.sub a b=a-b:=rfl
lemma hV (a b:ℕ):Nat.div a b=a / b:=rfl
lemma hX (a b:ℕ):Nat.mod a b=a % b:=rfl
lemma lb (n acc:ℕ) (f:ℕ->ℕ) :
   hM n acc (fun k s=>Nat.add s (f k))=acc+∑ k∈range n,f k:=by
 induction n generalizing acc with
 | zero=>simp [hM]
 | succ n ih=>
     unfold hM;rw [ih,sum_range_succ];change (acc+f n)+_=_;omega
lemma ei (n:ℕ) (acc:ℕ × ℕ) (step:ℕ->ℕ × ℕ->ℕ × ℕ) (val:ℕ->ℤ)
   (fx:∀ k (s:ℕ × ℕ),k< n->((step k s).1:ℤ)-(step k s).2=(s.1:ℤ)-s.2+val k) :
   ((fg n acc step).1:ℤ)-(fg n acc step).2=(acc.1:ℤ)-acc.2+∑ k∈range n,val k:=by
 induction n generalizing acc with
 | zero=>simp [fg]
 | succ n ih=>
     unfold fg;rw [ih (step n acc) (fun k s hk=>fx k s (by omega)),fx n acc (by omega),sum_range_succ];ring
lemma fZ (n:ℕ) (acc:az) (f:ℕ->az) :
   (dI n acc (fun k a=>az.add a (f k))).s00=acc.s00+∑ k∈range n,(f k).s00∧(dI n acc (fun k a=>az.add a (f k))).s01=acc.s01+∑ k∈range n,(f k).s01∧(dI n acc (fun k a=>az.add a (f k))).i1 =acc.i1 +∑ k∈range n,(f k).i1 ∧(dI n acc (fun k a=>az.add a (f k))).i2 =acc.i2 +∑ k∈range n,(f k).i2 ∧(dI n acc (fun k a=>az.add a (f k))).j1 =acc.j1 +∑ k∈range n,(f k).j1 ∧(dI n acc (fun k a=>az.add a (f k))).j2 =acc.j2 +∑ k∈range n,(f k).j2 ∧(dI n acc (fun k a=>az.add a (f k))).k1 =acc.k1 +∑ k∈range n,(f k).k1 ∧(dI n acc (fun k a=>az.add a (f k))).k2 =acc.k2 +∑ k∈range n,(f k).k2 ∧(dI n acc (fun k a=>az.add a (f k))).l1 =acc.l1 +∑ k∈range n,(f k).l1 ∧(dI n acc (fun k a=>az.add a (f k))).l2 =acc.l2 +∑ k∈range n,(f k).l2:=by
 induction n generalizing acc with
 | zero=>simp [dI]
 | succ n ih=>
     unfold dI;have h:=ih (az.add acc (f n));simp only [az.add,aC,sum_range_succ] at h ⊢;rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩;exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
lemma gQ (cs:List cp) (acc:ℕ × ℕ)
   (step:ℕ × ℕ->cp->ℕ × ℕ) (val:cp->ℤ)
   (fx:∀ s c,c∈cs->((step s c).1:ℤ)-(step s c).2=(s.1:ℤ)-s.2+val c) :
   ((cs.foldl step acc).1:ℤ)-(cs.foldl step acc).2=(acc.1:ℤ)-acc.2+(cs.map val).sum:=by
 induction cs generalizing acc with
 | nil=>simp
 | cons c cs ih=>
     simp only [List.foldl_cons,List.map_cons,List.sum_cons];rw [ih (step acc c) (fun s x hx=>fx s x (List.mem_cons_of_mem c hx)),fx acc c (List.mem_cons_self ..)];ring
def bd (i:Fin 4):Fin 3:=match i.val with | 0=>0 | 1=>2 | 2=>1 | _=>2
def bf (i:Fin 4):Fin 3:=match i.val with | 0=>0 | 1=>1 | 2=>2 | _=>2
def bA (i:Fin 4):ℕ:=match i.val with | 0=>0 | _=>1
def cH (i:Fin 4):ℤ:=match i.val with | 3=>-1 | _=>1
lemma lz:bd 0=0:=rfl
lemma lB:bd 1=2:=rfl
lemma lC:bd 2=1:=rfl
lemma lD:bd 3=2:=rfl
lemma lE:bf 0=0:=rfl
lemma lF:bf 1=1:=rfl
lemma lG:bf 2=2:=rfl
lemma lH:bf 3=2:=rfl
lemma j8:bA 0=0:=rfl
lemma j9:bA 1=1:=rfl
lemma ka:bA 2=1:=rfl
lemma kb:bA 3=1:=rfl
lemma kc:cH 0=1:=rfl
lemma kd:cH 1=1:=rfl
lemma ke:cH 2=1:=rfl
lemma kf:cH 3=-1:=rfl
lemma iE (m:bx):m.getM 0 0=m.m00:=rfl
lemma kq (m:bx):m.getM 0 1=m.m01:=rfl
lemma kr (m:bx):m.getM 0 2=m.m02:=rfl
lemma ks (m:bx):m.getM 1 0=m.m10:=rfl
lemma kt (m:bx):m.getM 1 1=m.m11:=rfl
lemma ku (m:bx):m.getM 1 2=m.m12:=rfl
lemma kv (m:bx):m.getM 2 0=m.m20:=rfl
lemma kw (m:bx):m.getM 2 1=m.m21:=rfl
lemma kx (m:bx):m.getM 2 2=m.m22:=rfl
def dk (p q:bE) (d:ℕ):ℤ:=∑ r∈range (d+1),(p.getC r:ℤ)*(q.getC (d-r):ℤ)
def jo (mt mr:bx) (i0 i2:Fin 4) (d:ℕ):ℤ:=∑ i1:Fin 4,if bA i1≤ d then
   cH i1*dk (mt.getM (bd i0) (bd i1)) (mr.getM (bf i1) (bf i2)) (d-bA i1) else 0
def jp (mb ml:bx) (i0 i2:Fin 4) (d:ℕ):ℤ:=∑ i3:Fin 4,if bA i3≤ d then
   cH i3*dk (mb.getM (bd i3) (bd i2)) (ml.getM (bf i0) (bf i3)) (d-bA i3) else 0
def bb (mt mb ml mr:bx) (tc:ℕ):ℤ:=∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cH i0*cH i1*cH i2*cH i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
       ((mt.getM (bd i0) (bd i1)).getC eT:ℤ)*((mb.getM (bd i3) (bd i2)).getC eB:ℤ)*((ml.getM (bf i0) (bf i3)).getC eL:ℤ)*((mr.getM (bf i1) (bf i2)).getC eR:ℤ)
     else 0
lemma cx {mt mb ml mr:bx} {tc:ℕ} (htc:tc≤ 3)
   (ht:mt.NzValid) (hb:mb.NzValid) (hl:ml.NzValid) (hr:mr.NzValid)
   (h:mt.nz=false∨mb.nz=false∨ml.nz=false∨mr.nz=false) :
   bb mt mb ml mr tc=0:=by
 unfold bb;refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_
 suffices h0:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
         ((mt.getM (bd i0) (bd i1)).getC eT:ℤ)*((mb.getM (bd i3) (bd i2)).getC eB:ℤ)*((ml.getM (bf i0) (bf i3)).getC eL:ℤ)*((mr.getM (bf i1) (bf i2)).getC eR:ℤ)
       else 0)=0 by rw [h0,mul_zero]
 refine sum_eq_zero fun eT heT=>sum_eq_zero fun eB heB=>sum_eq_zero fun eL heL=>sum_eq_zero fun eR heR=>?_;simp only [mem_range] at heT heB heL heR;split_ifs
 . rcases h with h' | h' | h' | h'
   . rw [ht h' _ _ eT (by omega)];simp
   . rw [hb h' _ _ eB (by omega)];simp
   . rw [hl h' _ _ eL (by omega)];simp
   . rw [hr h' _ _ eR (by omega)];simp
 . rfl
lemma c8 (mt mb ml mr:bx) (tc:ℕ) :
   bb mt mb ml mr tc=∑ i0:Fin 4,∑ i2:Fin 4,if bA i0+bA i2≤ tc then
         cH i0*cH i2*∑ d∈range (tc-bA i0-bA i2+1),jo mt mr i0 i2 d*jp mb ml i0 i2 (tc-bA i0-bA i2-d)
       else 0:=by
 unfold bb;refine sum_congr rfl fun i0 _=>?_;rw [sum_comm];refine sum_congr rfl fun i2 _=>?_
 by_cases hle:bA i0+bA i2≤ tc
 . rw [if_pos hle]
   let rem:=tc-bA i0-bA i2
   have px:∑ d∈range (rem+1),jo mt mr i0 i2 d*jp mb ml i0 i2 (rem-d)=∑ i1:Fin 4,∑ i3:Fin 4,cH i1*cH i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
             ((mt.getM (bd i0) (bd i1)).getC eT:ℤ)*((mb.getM (bd i3) (bd i2)).getC eB:ℤ)*((ml.getM (bf i0) (bf i3)).getC eL:ℤ)*((mr.getM (bf i1) (bf i2)).getC eR:ℤ)
           else 0:=by
     have h1:∀ d∈range (rem+1),jo mt mr i0 i2 d*jp mb ml i0 i2 (rem-d)=∑ i1:Fin 4,∑ i3:Fin 4,cH i1*cH i3*(if bA i1≤ d∧bA i3≤ rem-d then
             dk (mt.getM (bd i0) (bd i1)) (mr.getM (bf i1) (bf i2)) (d-bA i1)*dk (mb.getM (bd i3) (bd i2)) (ml.getM (bf i0) (bf i3)) (rem-d - bA i3)
            else 0):=by
       intro d _;unfold jo jp;rw [sum_mul];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_
       by_cases hc1:bA i1≤ d <;> by_cases hc2:bA i3≤ rem-d
       . simp [hc1,hc2];ring
       . simp [hc1,hc2]
       . simp [hc1,hc2]
       . simp [hc1,hc2]
     rw [sum_congr rfl h1,sum_comm];refine sum_congr rfl fun i1 _=>?_;rw [sum_comm];refine sum_congr rfl fun i3 _=>?_;rw [← mul_sum];congr 1;have nu:∀ (pT pB pL pR:bE),(∑ d∈range (rem+1),if bA i1≤ d∧bA i3≤ rem-d then
             dk pT pR (d-bA i1)*dk pB pL (rem-d - bA i3)
           else 0)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
             (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC eL:ℤ)*(pR.getC eR:ℤ)
           else 0:=by
       intro pT pB pL pR;have fx:∀ d∈range (rem+1),(if bA i1≤ d∧bA i3≤ rem-d then
             dk pT pR (d-bA i1)*dk pB pL (rem-d - bA i3) else 0)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i1+eT+eR=d∧bA i3+eB+eL=rem-d then
               (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC eL:ℤ)*(pR.getC eR:ℤ)
             else 0:=by
         intro d hd;simp only [mem_range] at hd;split_ifs with hc
         . unfold dk
           rw [sum_mul];have h2:∑ eT∈range (d-bA i1+1),((pT.getC eT:ℤ)*(pR.getC (d-bA i1-eT):ℤ))*∑ eB∈range (rem-d - bA i3+1),(pB.getC eB:ℤ)*(pL.getC (rem-d - bA i3-eB):ℤ)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),if eT≤ d-bA i1∧eB≤ rem-d - bA i3 then
                   (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC (rem-d - bA i3-eB):ℤ)*(pR.getC (d-bA i1-eT):ℤ)
                 else 0:=by
             have o8:range (d-bA i1+1)⊆range (tc+1):=by
               intro x hx;simp only [mem_range] at hx ⊢;omega
             rw [← sum_subset o8]
             . refine sum_congr rfl fun eT heT=>?_
               simp only [mem_range] at heT;rw [mul_sum]
               have o4:range (rem-d - bA i3+1)⊆range (tc+1):=by
                 intro x hx;simp only [mem_range] at hx ⊢;omega
               rw [← sum_subset o4]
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
       rw [sum_congr rfl fx];rw [sum_comm];refine sum_congr rfl fun eT heT=>?_;rw [sum_comm];refine sum_congr rfl fun eB heB=>?_;rw [sum_comm];refine sum_congr rfl fun eL heL=>?_;rw [sum_comm];refine sum_congr rfl fun eR heR=>?_
       by_cases heq:bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc
       . rw [if_pos heq,sum_eq_single (bA i1+eT+eR)]
         . rw [if_pos (by omega)]
         . intro d _ hne;rw [if_neg (by omega)]
         . intro h;exact absurd (mem_range.mpr (by omega)) h
       . rw [if_neg heq];refine sum_eq_zero fun d hd=>?_
         simp only [mem_range] at hd;rw [if_neg (by omega)]
     exact nu _ _ _ _
   rw [px,mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>by ring
 . rw [if_neg hle]
   refine sum_eq_zero fun i1 _=>sum_eq_zero fun i3 _=>?_
   suffices h0:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
           ((mt.getM (bd i0) (bd i1)).getC eT:ℤ)*((mb.getM (bd i3) (bd i2)).getC eB:ℤ)*((ml.getM (bf i0) (bf i3)).getC eL:ℤ)*((mr.getM (bf i1) (bf i2)).getC eR:ℤ)
         else 0)=0 by rw [h0,mul_zero]
   refine sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
lemma kz (mt mb ml mr:bx) :
   bb mt mb ml mr 0=(mt.m00.c0:ℤ)*mb.m00.c0*ml.m00.c0*mr.m00.c0:=by
 rw [c8];simp only [Fin.sum_univ_four,j8,j9,ka,kb,kc,kd,ke,kf,jo,jp,dk,lz,lB,lC,lD,lE,lF,lG,lH,sum_range_one,iE,bE.getC,Nat.reduceAdd,Nat.sub_zero,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte];ring
lemma kA (mt mb ml mr:bx) :
   bb mt mb ml mr 1=(((mt.m00.c1:ℤ)*mb.m00.c0+mt.m00.c0*mb.m00.c1)*(ml.m00.c0*mr.m00.c0)+(mt.m00.c0*mb.m00.c0)*(ml.m00.c1*mr.m00.c0+ml.m00.c0*mr.m00.c1)+(mt.m20.c0*mb.m00.c0)*(ml.m10.c0*mr.m00.c0)+(mt.m10.c0*mb.m00.c0)*(ml.m20.c0*mr.m00.c0)+(mt.m02.c0*mb.m00.c0)*(ml.m00.c0*mr.m10.c0)+(mt.m01.c0*mb.m00.c0)*(ml.m00.c0*mr.m20.c0)+(mt.m00.c0*mb.m02.c0)*(ml.m00.c0*mr.m01.c0)+(mt.m00.c0*mb.m01.c0)*(ml.m00.c0*mr.m02.c0)+(mt.m00.c0*mb.m20.c0)*(ml.m01.c0*mr.m00.c0)+(mt.m00.c0*mb.m10.c0)*(ml.m02.c0*mr.m00.c0)) -
     ((mt.m20.c0*mb.m00.c0)*(ml.m20.c0*mr.m00.c0)+(mt.m02.c0*mb.m00.c0)*(ml.m00.c0*mr.m20.c0)+(mt.m00.c0*mb.m02.c0)*(ml.m00.c0*mr.m02.c0)+(mt.m00.c0*mb.m20.c0)*(ml.m02.c0*mr.m00.c0)):=by
 rw [c8];simp only [Fin.sum_univ_four,j8,j9,ka,kb,kc,kd,ke,kf,jo,jp,dk,lz,lB,lC,lD,lE,lF,lG,lH,sum_range_succ,range_zero,sum_empty,zero_add,iE,kq,kr,ks,kt,ku,kv,kw,kx,bE.getC,Nat.reduceAdd,Nat.reduceSub,Nat.sub_zero,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte];ring
def kn (mt mr:bx) (i0 i2:Fin 4):ℕ->ℕ
 | 0=>Nat.mul (mt.getM (bd i0) 0).c0 (mr.getM 0 (bf i2)).c0
 | 1=>Nat.add (Nat.add (Nat.add (Nat.mul (mt.getM (bd i0) 0).c0 (mr.getM 0 (bf i2)).c1)
          (Nat.mul (mt.getM (bd i0) 0).c1 (mr.getM 0 (bf i2)).c0))
          (Nat.mul (mt.getM (bd i0) 2).c0 (mr.getM 1 (bf i2)).c0))
          (Nat.mul (mt.getM (bd i0) 1).c0 (mr.getM 2 (bf i2)).c0)
 | 2=>Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (mt.getM (bd i0) 0).c0 (mr.getM 0 (bf i2)).c2)
          (Nat.mul (mt.getM (bd i0) 0).c1 (mr.getM 0 (bf i2)).c1))
          (Nat.mul (mt.getM (bd i0) 0).c2 (mr.getM 0 (bf i2)).c0))
          (Nat.add (Nat.mul (mt.getM (bd i0) 2).c0 (mr.getM 1 (bf i2)).c1)
          (Nat.mul (mt.getM (bd i0) 2).c1 (mr.getM 1 (bf i2)).c0)))
          (Nat.add (Nat.mul (mt.getM (bd i0) 1).c0 (mr.getM 2 (bf i2)).c1)
          (Nat.mul (mt.getM (bd i0) 1).c1 (mr.getM 2 (bf i2)).c0))
 | _=>Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (mt.getM (bd i0) 0).c0 (mr.getM 0 (bf i2)).c3)
          (Nat.mul (mt.getM (bd i0) 0).c1 (mr.getM 0 (bf i2)).c2))
          (Nat.mul (mt.getM (bd i0) 0).c2 (mr.getM 0 (bf i2)).c1))
          (Nat.mul (mt.getM (bd i0) 0).c3 (mr.getM 0 (bf i2)).c0))
          (Nat.add (Nat.add (Nat.mul (mt.getM (bd i0) 2).c0 (mr.getM 1 (bf i2)).c2)
          (Nat.mul (mt.getM (bd i0) 2).c1 (mr.getM 1 (bf i2)).c1))
          (Nat.mul (mt.getM (bd i0) 2).c2 (mr.getM 1 (bf i2)).c0)))
          (Nat.add (Nat.add (Nat.mul (mt.getM (bd i0) 1).c0 (mr.getM 2 (bf i2)).c2)
          (Nat.mul (mt.getM (bd i0) 1).c1 (mr.getM 2 (bf i2)).c1))
          (Nat.mul (mt.getM (bd i0) 1).c2 (mr.getM 2 (bf i2)).c0))
def i4 (mt mr:bx) (i0 i2:Fin 4):ℕ->ℕ
 | 0=>0
 | 1=>Nat.mul (mt.getM (bd i0) 2).c0 (mr.getM 2 (bf i2)).c0
 | 2=>Nat.add (Nat.mul (mt.getM (bd i0) 2).c0 (mr.getM 2 (bf i2)).c1)
          (Nat.mul (mt.getM (bd i0) 2).c1 (mr.getM 2 (bf i2)).c0)
 | _=>Nat.add (Nat.add (Nat.mul (mt.getM (bd i0) 2).c0 (mr.getM 2 (bf i2)).c2)
          (Nat.mul (mt.getM (bd i0) 2).c1 (mr.getM 2 (bf i2)).c1))
          (Nat.mul (mt.getM (bd i0) 2).c2 (mr.getM 2 (bf i2)).c0)
def ko (mb ml:bx) (i0 i2:Fin 4):ℕ->ℕ
 | 0=>Nat.mul (mb.getM 0 (bd i2)).c0 (ml.getM (bf i0) 0).c0
 | 1=>Nat.add (Nat.add (Nat.add (Nat.mul (mb.getM 0 (bd i2)).c0 (ml.getM (bf i0) 0).c1)
          (Nat.mul (mb.getM 0 (bd i2)).c1 (ml.getM (bf i0) 0).c0))
          (Nat.mul (mb.getM 2 (bd i2)).c0 (ml.getM (bf i0) 1).c0))
          (Nat.mul (mb.getM 1 (bd i2)).c0 (ml.getM (bf i0) 2).c0)
 | 2=>Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (mb.getM 0 (bd i2)).c0 (ml.getM (bf i0) 0).c2)
          (Nat.mul (mb.getM 0 (bd i2)).c1 (ml.getM (bf i0) 0).c1))
          (Nat.mul (mb.getM 0 (bd i2)).c2 (ml.getM (bf i0) 0).c0))
          (Nat.add (Nat.mul (mb.getM 2 (bd i2)).c0 (ml.getM (bf i0) 1).c1)
          (Nat.mul (mb.getM 2 (bd i2)).c1 (ml.getM (bf i0) 1).c0)))
          (Nat.add (Nat.mul (mb.getM 1 (bd i2)).c0 (ml.getM (bf i0) 2).c1)
          (Nat.mul (mb.getM 1 (bd i2)).c1 (ml.getM (bf i0) 2).c0))
 | _=>Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (mb.getM 0 (bd i2)).c0 (ml.getM (bf i0) 0).c3)
          (Nat.mul (mb.getM 0 (bd i2)).c1 (ml.getM (bf i0) 0).c2))
          (Nat.mul (mb.getM 0 (bd i2)).c2 (ml.getM (bf i0) 0).c1))
          (Nat.mul (mb.getM 0 (bd i2)).c3 (ml.getM (bf i0) 0).c0))
          (Nat.add (Nat.add (Nat.mul (mb.getM 2 (bd i2)).c0 (ml.getM (bf i0) 1).c2)
          (Nat.mul (mb.getM 2 (bd i2)).c1 (ml.getM (bf i0) 1).c1))
          (Nat.mul (mb.getM 2 (bd i2)).c2 (ml.getM (bf i0) 1).c0)))
          (Nat.add (Nat.add (Nat.mul (mb.getM 1 (bd i2)).c0 (ml.getM (bf i0) 2).c2)
          (Nat.mul (mb.getM 1 (bd i2)).c1 (ml.getM (bf i0) 2).c1))
          (Nat.mul (mb.getM 1 (bd i2)).c2 (ml.getM (bf i0) 2).c0))
def i5 (mb ml:bx) (i0 i2:Fin 4):ℕ->ℕ
 | 0=>0
 | 1=>Nat.mul (mb.getM 2 (bd i2)).c0 (ml.getM (bf i0) 2).c0
 | 2=>Nat.add (Nat.mul (mb.getM 2 (bd i2)).c0 (ml.getM (bf i0) 2).c1)
          (Nat.mul (mb.getM 2 (bd i2)).c1 (ml.getM (bf i0) 2).c0)
 | _=>Nat.add (Nat.add (Nat.mul (mb.getM 2 (bd i2)).c0 (ml.getM (bf i0) 2).c2)
          (Nat.mul (mb.getM 2 (bd i2)).c1 (ml.getM (bf i0) 2).c1))
          (Nat.mul (mb.getM 2 (bd i2)).c2 (ml.getM (bf i0) 2).c0)
lemma ds (mt mr:bx) (i0 i2:Fin 4) (d:ℕ) (hd:d≤ 3) :
   jo mt mr i0 i2 d=(kn mt mr i0 i2 d:ℤ)-(i4 mt mr i0 i2 d:ℤ):=by
 interval_cases d <;>
   (unfold jo kn i4;
    simp [Fin.sum_univ_four,j8,j9,ka,kb,kc,kd,ke,kf,lz,lB,lC,lD,lE,lF,lG,lH,dk,sum_range_succ,bE.getC];
    try ring)
lemma dt (mb ml:bx) (i0 i2:Fin 4) (d:ℕ) (hd:d≤ 3) :
   jp mb ml i0 i2 d=(ko mb ml i0 i2 d:ℤ)-(i5 mb ml i0 i2 d:ℤ):=by
 interval_cases d <;>
   (unfold jp ko i5;
    simp [Fin.sum_univ_four,j8,j9,ka,kb,kc,kd,ke,kf,lz,lB,lC,lD,lE,lF,lG,lH,dk,sum_range_succ,bE.getC];
    try ring)
lemma kT (mt mb ml mr:bx) :
   ((gD mt mb ml mr).1:ℤ)-(gD mt mb ml mr).2=bb mt mb ml mr 2:=by
 rw [c8];simp only [Fin.sum_univ_four,j8,j9,ka,kb,kc,kd,ke,kf,sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_zero,Nat.reduceAdd,Nat.reduceSub,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte,ds _ _ _ _ 0 (by omega),ds _ _ _ _ 1 (by omega),ds _ _ _ _ 2 (by omega),dt _ _ _ _ 0 (by omega),dt _ _ _ _ 1 (by omega),dt _ _ _ _ 2 (by omega)]
 let aP:=kn mt mr;let aN:=i4 mt mr;let bP:=ko mb ml;let bN:=i5 mb ml
 have mY:gD mt mb ml mr=(nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA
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
 rw [mY];have h0:∀ i j,i4 mt mr i j 0=0∧i5 mb ml i j 0=0:=fun _ _=>⟨rfl,rfl⟩;simp only [nA,nM,aP,aN,bP,bN,h0,Nat.cast_zero,sub_zero,aC,cM,Nat.cast_add,Nat.cast_mul];ring
lemma kU (mt mb ml mr:bx) :
   ((gE mt mb ml mr).1:ℤ)-(gE mt mb ml mr).2=bb mt mb ml mr 3:=by
 rw [c8];simp only [Fin.sum_univ_four,j8,j9,ka,kb,kc,kd,ke,kf,sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLeDiff,↓reduceIte,ds _ _ _ _ 0 (by omega),ds _ _ _ _ 1 (by omega),ds _ _ _ _ 2 (by omega),ds _ _ _ _ 3 (by omega),dt _ _ _ _ 0 (by omega),dt _ _ _ _ 1 (by omega),dt _ _ _ _ 2 (by omega),dt _ _ _ _ 3 (by omega)]
 let aP:=kn mt mr;let aN:=i4 mt mr;let bP:=ko mb ml;let bN:=i5 mb ml
 have mY:gE mt mb ml mr=(nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA (nA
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
 rw [mY];have h0:∀ i j,i4 mt mr i j 0=0∧i5 mb ml i j 0=0:=fun _ _=>⟨rfl,rfl⟩;simp only [nA,nM,aP,aN,bP,bN,h0,Nat.cast_zero,sub_zero,aC,cM,Nat.cast_add,Nat.cast_mul];ring
def aW (t dtp:ℕ):Option ℕ:=
 let bp:=t+dtp
 if bp≤ 4∨11≤ bp then none else some (bp-5)
def bR (t:bX):Prop:=∀ (i j:ℕ) (a0 a1:ℕ),(((t.get i).get j).getA a0 a1).NzValid
def bs (c:cp) (tbT tbB tbL tbR:bX) (ac:ℕ):ℤ:=if 6≤ c.cs00+ac then 0 else
 let rem:=5-c.cs00-ac
 let cb:=3-ac
 let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
 let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
 ∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ cb then
     match aW t0 c.dt0p,aW t1 c.dt1p,aW l0 c.dl0p,aW l1 c.dl1p with
     | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
           bb (aT.getA t0 t1) (aB.getA b1 b0) (aL.getA l0 l1) (aR.getA r1 r0)
             (rem-(t0+t1+l0+l1))
         else 0
     | _,_,_,_=>0
   else 0
def jg (aT aB:cn bx) (dt0p dt1p t0 t1:ℕ):az:=match aW t0 dt0p,aW t1 dt1p with
 | some b0,some b1=>if b0+b1≤ 5 then
       let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0
       if !mt.nz||!mb.nz then az.zero else
       let t00:=mt.m00;let b00:=mb.m00
       ⟨t00.c0*b00.c0,t00.c1*b00.c0+t00.c0*b00.c1,mt.m10.c0*b00.c0,mt.m20.c0*b00.c0,mt.m01.c0*b00.c0,mt.m02.c0*b00.c0,t00.c0*mb.m01.c0,t00.c0*mb.m02.c0,t00.c0*mb.m10.c0,t00.c0*mb.m20.c0⟩
     else az.zero
 | _,_=>az.zero
def i6 (aL aR:cn bx) (dl0p dl1p l0 l1:ℕ):az:=match aW l0 dl0p,aW l1 dl1p with
 | some r0,some r1=>if r0+r1≤ 5 then
       let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0
       if !ml.nz||!mr.nz then az.zero else
       let l00:=ml.m00;let r00:=mr.m00
       ⟨l00.c0*r00.c0,l00.c1*r00.c0+l00.c0*r00.c1,ml.m10.c0*r00.c0,ml.m20.c0*r00.c0,l00.c0*mr.m10.c0,l00.c0*mr.m20.c0,l00.c0*mr.m01.c0,l00.c0*mr.m02.c0,ml.m01.c0*r00.c0,ml.m02.c0*r00.c0⟩
     else az.zero
 | _,_=>az.zero
lemma bZ (a:az):az.add a az.zero=a:=by
 cases a;simp [az.add,az.zero]
lemma g8 (aT aB:cn bx) (dt0p dt1p u:ℕ) :
   dq aT aB dt0p dt1p u=dI (u+1) az.zero (fun t0 acc=>az.add acc (jg aT aB dt0p dt1p t0 (u-t0))):=by
 unfold dq
 congr 1;funext t0 acc
 unfold jg aW;simp only [aC,bm,cM,Bool.or_eq_true,Nat.ble_eq]
 by_cases h1:t0+dt0p≤ 4∨11≤ t0+dt0p
 . rw [if_pos (Or.inl (Or.inl h1)),if_pos h1];exact (bZ acc).symm
 . by_cases h2:u-t0+dt1p≤ 4∨11≤ u-t0+dt1p
   . have eC:(((t0+dt0p≤ 4∨11≤ t0+dt0p)∨u-t0+dt1p≤ 4)∨11≤ u-t0+dt1p):=by tauto
     rw [if_pos eC,if_neg h1,if_pos h2];exact (bZ acc).symm
   . have eC:¬ (((t0+dt0p≤ 4∨11≤ t0+dt0p)∨u-t0+dt1p≤ 4)∨11≤ u-t0+dt1p):=by tauto
     rw [if_neg eC,if_neg h1,if_neg h2];dsimp only
     by_cases h3:t0+dt0p-5+(u-t0+dt1p-5)≤ 5
     . rw [if_neg (by omega),if_pos h3]
       by_cases h4:(!(aT.getA t0 (u-t0)).nz||!(aB.getA (u-t0+dt1p-5) (t0+dt0p-5)).nz)=true
       . rw [if_pos (by simpa using h4),if_pos (by simpa using h4)];exact (bZ acc).symm
       . rw [if_neg (by simpa using h4),if_neg (by simpa using h4)]
     . rw [if_pos (by omega),if_neg h3];exact (bZ acc).symm
lemma g7 (aL aR:cn bx) (dl0p dl1p v:ℕ) :
   dm aL aR dl0p dl1p v=dI (v+1) az.zero (fun l0 acc=>az.add acc (i6 aL aR dl0p dl1p l0 (v-l0))):=by
 unfold dm
 congr 1;funext l0 acc
 unfold i6 aW;simp only [aC,bm,cM,Bool.or_eq_true,Nat.ble_eq]
 by_cases h1:l0+dl0p≤ 4∨11≤ l0+dl0p
 . rw [if_pos (Or.inl (Or.inl h1)),if_pos h1];exact (bZ acc).symm
 . by_cases h2:v-l0+dl1p≤ 4∨11≤ v-l0+dl1p
   . have eC:(((l0+dl0p≤ 4∨11≤ l0+dl0p)∨v-l0+dl1p≤ 4)∨11≤ v-l0+dl1p):=by tauto
     rw [if_pos eC,if_neg h1,if_pos h2];exact (bZ acc).symm
   . have eC:¬ (((l0+dl0p≤ 4∨11≤ l0+dl0p)∨v-l0+dl1p≤ 4)∨11≤ v-l0+dl1p):=by tauto
     rw [if_neg eC,if_neg h1,if_neg h2];dsimp only
     by_cases h3:l0+dl0p-5+(v-l0+dl1p-5)≤ 5
     . rw [if_neg (by omega),if_pos h3]
       by_cases h4:(!(aL.getA l0 (v-l0)).nz||!(aR.getA (v-l0+dl1p-5) (l0+dl0p-5)).nz)=true
       . rw [if_pos (by simpa using h4),if_pos (by simpa using h4)];exact (bZ acc).symm
       . rw [if_neg (by simpa using h4),if_neg (by simpa using h4)]
     . rw [if_pos (by omega),if_neg h3];exact (bZ acc).symm
lemma iF (aT aB aL aR:cn bx) (dt0p dt1p dl0p dl1p u v:ℕ)
   (hT:∀ x y,(aT.getA x y).NzValid) (hB:∀ x y,(aB.getA x y).NzValid)
   (hL:∀ x y,(aL.getA x y).NzValid) (hR:∀ x y,(aR.getA x y).NzValid) :
   (((dq aT aB dt0p dt1p u).s00*(dm aL aR dl0p dl1p v).s00:ℕ):ℤ)=∑ t0∈range (u+1),∑ l0∈range (v+1),match aW t0 dt0p,aW (u-t0) dt1p,aW l0 dl0p,aW (v-l0) dl1p with
       | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
             bb (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 0
           else 0
       | _,_,_,_=>0:=by
 rw [g8,g7];have htb:=(fZ (u+1) az.zero (fun t0=>jg aT aB dt0p dt1p t0 (u-t0))).1;have hlr:=(fZ (v+1) az.zero (fun l0=>i6 aL aR dl0p dl1p l0 (v-l0))).1;rw [htb,hlr];simp only [az.zero,Nat.zero_add,Nat.cast_mul,Nat.cast_sum];rw [sum_mul];refine sum_congr rfl fun t0 _=>?_;rw [mul_sum];refine sum_congr rfl fun l0 _=>?_;unfold jg i6
 cases aW t0 dt0p <;> cases aW (u-t0) dt1p <;> cases aW l0 dl0p <;> cases aW (v-l0) dl1p
 all_goals try (simp [az.zero])
 rename_i b0 b1 r0 r1
 by_cases hbr:b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos hbr.1,if_pos hbr.2,if_pos hbr]
   by_cases hnz:((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false)∨((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false)
   . have jN:bb (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 0=0:=by
       apply cx (by omega) (hT _ _) (hB _ _) (hL _ _) (hR _ _)
       tauto
     rw [jN];rcases hnz with h1 | h2
     . rw [if_pos h1];simp
     . rw [if_pos h2];simp
   . have h1:¬ ((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false):=fun h=>hnz (Or.inl h)
     have h2:¬ ((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false):=fun h=>hnz (Or.inr h);rw [if_neg h1,if_neg h2];simp only [kz,Nat.cast_mul];ring
 . rw [if_neg hbr];by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5
   . exact absurd ⟨h1,h2⟩ hbr
   . simp [h1,h2]
   . simp [h1,h2]
   . simp [h1,h2]
lemma iG (aT aB aL aR:cn bx) (dt0p dt1p dl0p dl1p u v:ℕ)
   (hT:∀ x y,(aT.getA x y).NzValid) (hB:∀ x y,(aB.getA x y).NzValid)
   (hL:∀ x y,(aL.getA x y).NzValid) (hR:∀ x y,(aR.getA x y).NzValid) :
   let d:=ek (dq aT aB dt0p dt1p u) (dm aL aR dl0p dl1p v)
   (d.1:ℤ)-d.2=∑ t0∈range (u+1),∑ l0∈range (v+1),match aW t0 dt0p,aW (u-t0) dt1p,aW l0 dl0p,aW (v-l0) dl1p with
       | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
             bb (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 1
           else 0
       | _,_,_,_=>0:=by
 dsimp only;rw [g8,g7];have htb:=fZ (u+1) az.zero (fun t0=>jg aT aB dt0p dt1p t0 (u-t0));have hlr:=fZ (v+1) az.zero (fun l0=>i6 aL aR dl0p dl1p l0 (v-l0));rcases htb with ⟨ht0,ht1,hti1,hti2,htj1,htj2,htk1,htk2,htl1,htl2⟩;rcases hlr with ⟨hl0,hl1,hli1,hli2,hlj1,hlj2,hlk1,hlk2,hll1,hll2⟩;unfold ek;dsimp only;rw [ht0,ht1,hti1,hti2,htj1,htj2,htk1,htk2,htl1,htl2,hl0,hl1,hli1,hli2,hlj1,hlj2,hlk1,hlk2,hll1,hll2];simp only [az.zero,Nat.zero_add,aC,cM,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
 have oY:∀ (F G:ℕ->ℤ),(∑ t0∈range (u+1),F t0)*(∑ l0∈range (v+1),G l0)=∑ t0∈range (u+1),∑ l0∈range (v+1),F t0*G l0:=by
   intro F G;rw [sum_mul];refine sum_congr rfl fun t0 _=>mul_sum ..
 simp only [oY,← sum_add_distrib,← sum_sub_distrib];refine sum_congr rfl fun t0 _=>sum_congr rfl fun l0 _=>?_;unfold jg i6
 cases aW t0 dt0p <;> cases aW (u-t0) dt1p <;> cases aW l0 dl0p <;> cases aW (v-l0) dl1p
 all_goals try (simp [az.zero])
 rename_i b0 b1 r0 r1
 by_cases hbr:b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos hbr.1,if_pos hbr.2,if_pos hbr]
   by_cases hnz:((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false)∨((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false)
   . have jN:bb (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 1=0:=by
       apply cx (by omega) (hT _ _) (hB _ _) (hL _ _) (hR _ _)
       tauto
     rw [jN];rcases hnz with h1 | h2
     . rw [if_pos h1];simp
     . rw [if_pos h2];simp
   . have h1:¬ ((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false):=fun h=>hnz (Or.inl h)
     have h2:¬ ((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false):=fun h=>hnz (Or.inr h);rw [if_neg h1,if_neg h2];simp only [kA,Nat.cast_add,Nat.cast_mul];try ring
 . rw [if_neg hbr];by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5
   . exact absurd ⟨h1,h2⟩ hbr
   . simp [h1,h2]
   . simp [h1,h2]
   . simp [h1,h2]
lemma iL (rem:ℕ) (f:ℕ->ℕ->ℕ->ℕ->ℤ) :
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
 have oN:(∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),∑ u∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)=∑ u∈range (rem+1),∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0:=by
   trans (∑ t0∈range (rem+1),∑ u∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
   . refine sum_congr rfl fun t0 _=>?_
     trans (∑ t1∈range (rem+1),∑ u∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
     . refine sum_congr rfl fun t1 _=>?_
       trans (∑ l0∈range (rem+1),∑ u∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
       . refine sum_congr rfl fun l0 _=>sum_comm
       . exact sum_comm
     . exact sum_comm
   . exact sum_comm
 rw [oN];refine sum_congr rfl fun u hu=>?_;simp only [mem_range] at hu;rw [← sum_subset (range_mono (show u+1≤ rem+1 by omega))]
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
lemma kL (hi:ℕ) (f:ℕ->ℕ->ℕ->ℕ->ℤ) :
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
def aA (c:cp) (tbT tbB tbL tbR:bX) (t0 t1 l0 l1 tc:ℕ):ℤ:=match aW t0 c.dt0p,aW t1 c.dt1p,aW l0 c.dl0p,aW l1 c.dl1p with
 | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
       bb (((tbT.get c.brTL).get c.brTR).getA t0 t1)
         (((tbB.get c.brBL).get c.brBR).getA b1 b0)
         (((tbL.get c.brLT).get c.brLB).getA l0 l1)
         (((tbR.get c.brRT).get c.brRB).getA r1 r0) tc
     else 0
 | _,_,_,_=>0
lemma it (c:cp) (tbT tbB tbL tbR:bX) (ac:ℕ)
   (hcs:c.cs00+ac≤ 5) (hcE:ac≤ 3)
   (hT:bR tbT) (hB:bR tbB)
   (hL:bR tbL) (hR:bR tbR) :
   let rem:=5-c.cs00-ac
   let cb:=3-ac
   let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
   let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
   bs c tbT tbB tbL tbR ac=(∑ u∈range (rem+1),(((dq aT aB c.dt0p c.dt1p u).s00*(dm aL aR c.dl0p c.dl1p (rem-u)).s00:ℕ):ℤ))+(if 1≤ rem∧1≤ cb then
       ∑ u∈range rem,
         let d:=ek (dq aT aB c.dt0p c.dt1p u) (dm aL aR c.dl0p c.dl1p (rem-1 - u))
         (d.1:ℤ)-d.2
      else 0)+(if 2≤ rem∧2≤ cb then
       let hi:=rem-2
       ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
         let tc:=rem-t0-t1-l0-l1
         if tc≤ cb then aA c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
      else 0):=by
 dsimp only;unfold bs;rw [if_neg (by omega)];dsimp only
 set rem:=5-c.cs00-ac
 set cb:=3-ac
 set aT:=(tbT.get c.brTL).get c.brTR
 set aB:=(tbB.get c.brBL).get c.brBR
 set aL:=(tbL.get c.brLT).get c.brLB
 set aR:=(tbR.get c.brRT).get c.brRB
 have h0:(∑ u∈range (rem+1),(((dq aT aB c.dt0p c.dt1p u).s00*(dm aL aR c.dl0p c.dl1p (rem-u)).s00:ℕ):ℤ))=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1=rem then aA c tbT tbB tbL tbR t0 t1 l0 l1 0 else 0:=by
   rw [iL rem (fun t0 t1 l0 l1=>aA c tbT tbB tbL tbR t0 t1 l0 l1 0)];refine sum_congr rfl fun u _=>?_;exact iF aT aB aL aR c.dt0p c.dt1p c.dl0p c.dl1p u (rem-u)
     (hT _ _) (hB _ _) (hL _ _) (hR _ _)
 have h1:(if 1≤ rem∧1≤ cb then
     ∑ u∈range rem,
       let d:=ek (dq aT aB c.dt0p c.dt1p u) (dm aL aR c.dl0p c.dl1p (rem-1 - u))
       (d.1:ℤ)-d.2
     else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1+1=rem∧1≤ cb then
         aA c tbT tbB tbL tbR t0 t1 l0 l1 1 else 0:=by
   by_cases h1c:1≤ rem∧1≤ cb
   . rw [if_pos h1c]
     have hr:rem=(rem-1)+1:=by omega
     have j4:(∑ u∈range ((rem-1)+1),
         let d:=ek (dq aT aB c.dt0p c.dt1p u) (dm aL aR c.dl0p c.dl1p (rem-1 - u))
         (d.1:ℤ)-d.2)=∑ t0∈range ((rem-1)+1),∑ t1∈range ((rem-1)+1),∑ l0∈range ((rem-1)+1),∑ l1∈range ((rem-1)+1),if t0+t1+l0+l1=rem-1 then aA c tbT tbB tbL tbR t0 t1 l0 l1 1 else 0:=by
       rw [iL (rem-1) (fun t0 t1 l0 l1=>aA c tbT tbB tbL tbR t0 t1 l0 l1 1)];refine sum_congr rfl fun u _=>?_;exact iG aT aB aL aR c.dt0p c.dt1p c.dl0p c.dl1p u (rem-1 - u)
         (hT _ _) (hB _ _) (hL _ _) (hR _ _)
     rw [← hr] at j4;rw [j4];symm;rw [← sum_subset (range_mono (show rem≤ rem+1 by omega))]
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
 have h2:(if 2≤ rem∧2≤ cb then
     let hi:=rem-2
     ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
       let tc:=rem-t0-t1-l0-l1
       if tc≤ cb then aA c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
     else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1+2≤ rem∧rem-(t0+t1+l0+l1)≤ cb then
         aA c tbT tbB tbL tbR t0 t1 l0 l1 (rem-(t0+t1+l0+l1)) else 0:=by
   by_cases h2c:2≤ rem∧2≤ cb
   . rw [if_pos h2c]
     dsimp only;have eK:=kL (rem-2) (fun t0 t1 l0 l1=>if rem-t0-t1-l0-l1≤ cb then
         aA c tbT tbB tbL tbR t0 t1 l0 l1 (rem-t0-t1-l0-l1) else 0)
     have hr2:rem-2+3=rem+1:=by omega
     rw [hr2] at eK;rw [eK];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_;have nw:rem-t0-t1-l0-l1=rem-(t0+t1+l0+l1):=by omega
     rw [nw];split_ifs <;> first | rfl | omega
   . rw [if_neg h2c];symm
     refine sum_eq_zero fun t0 _=>sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 rw [h0,h1,h2];simp only [← sum_add_distrib];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_;change (if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ cb then
     aA c tbT tbB tbL tbR t0 t1 l0 l1 (rem-(t0+t1+l0+l1)) else 0)=_
 by_cases hle:t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ cb
 . rw [if_pos hle]
   rcases (show t0+t1+l0+l1=rem∨t0+t1+l0+l1+1=rem∨t0+t1+l0+l1+2≤ rem by omega) with
     heq | mA | h2le
   . have htc:rem-(t0+t1+l0+l1)=0:=by omega
     rw [htc,if_pos heq,if_neg (by omega),if_neg (by omega)];ring
   . have htc:rem-(t0+t1+l0+l1)=1:=by omega
     rw [htc,if_neg (by omega),if_pos ⟨mA,by omega⟩,if_neg (by omega)];ring
   . rw [if_neg (by omega),if_neg (by omega),if_pos ⟨h2le,hle.2⟩];ring
 . rw [if_neg hle,if_neg (by omega),if_neg (by omega),if_neg (by omega)];ring
lemma g1 {α:Type} (f:ℕ->α) (z:α) (ay u:ℕ)
   (hrem:ay≤ 5) (hu:u≤ ay) :
   (kF.mk (f 0) (if Nat.ble 1 ay then f 1 else z)
     (if Nat.ble 2 ay then f 2 else z) (if Nat.ble 3 ay then f 3 else z)
     (if Nat.ble 4 ay then f 4 else z) (if Nat.ble 5 ay then f 5 else z)).get u=f u:=by
 have hu5:u≤ 5:=by omega
 interval_cases u <;> simp [kF.get,Nat.ble_eq] <;> omega
lemma js (cs:List cp) (tbT tbB tbL tbR:bX) (ac:ℕ)
   (hcE:ac≤ 3)
   (hT:bR tbT) (hB:bR tbB)
   (hL:bR tbL) (hR:bR tbR) :
   eg cs tbT tbB tbL tbR ac=(cs.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bs c tbT tbB tbL tbR ac).sum:=by
 unfold eg;dsimp only;simp only [Int.ofNat_eq_natCast];rw [gQ cs (0,0) _ (fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bs c tbT tbB tbL tbR ac)]
 . simp
 intro acc c _
 by_cases h6:6≤ c.cs00+ac
 . have nJ:Nat.ble 6 (Nat.add c.cs00 ac)=true:=Nat.ble_eq.mpr h6
   rw [if_pos nJ];have hcz:bs c tbT tbB tbL tbR ac=0:=by unfold bs;rw [if_pos h6]
   rw [hcz];ring
 . have nJ:Nat.ble 6 (Nat.add c.cs00 ac)=false:=by
     rw [Bool.eq_false_iff];intro h;exact h6 (Nat.ble_eq.mp h)
   rw [if_neg (by rw [nJ];decide)]
   set ay:=5-c.cs00-ac
   set cb:=3-ac
   set aT:=(tbT.get c.brTL).get c.brTR
   set aB:=(tbB.get c.brBL).get c.brBR
   set aL:=(tbL.get c.brLT).get c.brLB
   set aR:=(tbR.get c.brRT).get c.brRB
   have ns:ay≤ 5:=by omega
   have hmax3:cb≤ 3:=by omega
   set tbA:kF az:=⟨dq aT aB c.dt0p c.dt1p 0,if Nat.ble 1 ay then dq aT aB c.dt0p c.dt1p 1 else az.zero,if Nat.ble 2 ay then dq aT aB c.dt0p c.dt1p 2 else az.zero,if Nat.ble 3 ay then dq aT aB c.dt0p c.dt1p 3 else az.zero,if Nat.ble 4 ay then dq aT aB c.dt0p c.dt1p 4 else az.zero,if Nat.ble 5 ay then dq aT aB c.dt0p c.dt1p 5 else az.zero⟩
   set lrA:kF az:=⟨dm aL aR c.dl0p c.dl1p 0,if Nat.ble 1 ay then dm aL aR c.dl0p c.dl1p 1 else az.zero,if Nat.ble 2 ay then dm aL aR c.dl0p c.dl1p 2 else az.zero,if Nat.ble 3 ay then dm aL aR c.dl0p c.dl1p 3 else az.zero,if Nat.ble 4 ay then dm aL aR c.dl0p c.dl1p 4 else az.zero,if Nat.ble 5 ay then dm aL aR c.dl0p c.dl1p 5 else az.zero⟩
   have ot:∀ u ≤ ay,tbA.get u=dq aT aB c.dt0p c.dt1p u:=fun u hu=>g1 (dq aT aB c.dt0p c.dt1p) az.zero ay u ns hu;have o5:∀ v ≤ ay,lrA.get v=dm aL aR c.dl0p c.dl1p v:=fun v hv=>g1 (dm aL aR c.dl0p c.dl1p) az.zero ay v ns hv
   set p0:=hM (Nat.add ay 1) 0 fun u s=>Nat.add s (Nat.mul (tbA.get u).s00 (lrA.get (Nat.sub ay u)).s00)
   have hp0:(p0:ℤ)=∑ u∈range (ay+1),(((dq aT aB c.dt0p c.dt1p u).s00*(dm aL aR c.dl0p c.dl1p (ay-u)).s00:ℕ):ℤ):=by
     change (hM (ay+1) 0 _:ℤ)=_;rw [lb,Nat.zero_add,Nat.cast_sum];refine sum_congr rfl fun u hu=>?_;simp only [mem_range] at hu;rw [cM,bm,ot u (by omega),o5 (ay-u) (by omega)]
   set pn1:=if Nat.ble 1 ay&&Nat.ble 1 cb then
     fg ay (p0,0) fun u s=>
       let (dp,dn):=ek (tbA.get u) (lrA.get (Nat.sub (Nat.sub ay 1) u))
       (Nat.add s.1 dp,Nat.add s.2 dn)
     else (p0,0)
   have qk:(pn1.1:ℤ)-pn1.2=(p0:ℤ)+(if 1≤ ay∧1≤ cb then
         ∑ u∈range ay,
           let d:=ek (dq aT aB c.dt0p c.dt1p u) (dm aL aR c.dl0p c.dl1p (ay-1 - u))
           (d.1:ℤ)-d.2
        else 0):=by
     dsimp only [pn1]
     by_cases h1:1≤ ay∧1≤ cb
     . rw [if_pos (by simp [Nat.ble_eq,h1]),if_pos h1]
       rw [ei ay (p0,0) _ (fun u=>
         let d:=ek (dq aT aB c.dt0p c.dt1p u) (dm aL aR c.dl0p c.dl1p (ay-1 - u))
         (d.1:ℤ)-d.2)]
       . simp
       . intro u s hu
         dsimp only;rw [aC,aC,bm,bm,ot u (by omega),o5 (ay-1 - u) (by omega)];push_cast;ring
     . rw [if_neg (by simp [Nat.ble_eq,h1]),if_neg h1];simp
   set sub:=if Nat.ble 2 ay&&Nat.ble 2 cb then
     let iQ:=Nat.sub ay 2
     fg (Nat.add iQ 1) (pn1.1,pn1.2) fun t0 s0=>
       let b0p:=Nat.add t0 c.dt0p;if Nat.ble b0p 4||Nat.ble 11 b0p then s0 else
       let b0:=Nat.sub b0p 5
       fg (Nat.add (Nat.sub iQ t0) 1) s0 fun t1 s1=>
         let b1p:=Nat.add t1 c.dt1p;if Nat.ble b1p 4||Nat.ble 11 b1p then s1 else
         let b1:=Nat.sub b1p 5;if Nat.ble 6 (Nat.add b0 b1) then s1 else
         let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0;if !mt.nz||!mb.nz then s1 else
         fg (Nat.add (Nat.sub (Nat.sub iQ t0) t1) 1) s1 fun l0 s2=>
           let r0p:=Nat.add l0 c.dl0p;if Nat.ble r0p 4||Nat.ble 11 r0p then s2 else
           let r0:=Nat.sub r0p 5
           fg (Nat.add (Nat.sub (Nat.sub (Nat.sub iQ t0) t1) l0) 1) s2 fun l1 s3=>
             let tc:=Nat.sub (Nat.sub (Nat.sub (Nat.sub ay t0) t1) l0) l1
             if Nat.ble (Nat.add cb 1) tc then s3 else
             let r1p:=Nat.add l1 c.dl1p;if Nat.ble r1p 4||Nat.ble 11 r1p then s3 else
             let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then s3 else
             let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0;if !ml.nz||!mr.nz then s3 else
             let (dp,dn):=if Nat.beq tc 2 then gD mt mb ml mr else gE mt mb ml mr
             (Nat.add s3.1 dp,Nat.add s3.2 dn)
     else (pn1.1,pn1.2)
   have j4:(sub.1:ℤ)-sub.2=(pn1.1:ℤ)-pn1.2+(if 2≤ ay∧2≤ cb then
         let hi:=ay-2
         ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
           let tc:=ay-t0-t1-l0-l1
           if tc≤ cb then aA c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
        else 0):=by
     dsimp only [sub]
     by_cases h2:2≤ ay∧2≤ cb
     . rw [if_pos (by simp [Nat.ble_eq,h2]),if_pos h2]
       rw [show Nat.add (Nat.sub ay 2) 1=ay-2+1 from rfl];rw [ei (ay-2+1) (pn1.1,pn1.2) _ (fun t0=>∑ t1∈range (ay-2 - t0+1),∑ l0∈range (ay-2 - t0-t1+1),∑ l1∈range (ay-2 - t0-t1-l0+1),if ay-t0-t1-l0-l1≤ cb then
             aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)]
       intro t0 s0 ht0
       by_cases hb0:t0+c.dt0p≤ 4∨11≤ t0+c.dt0p
       . rw [if_pos (by simp [Nat.ble_eq,hb0])]
         have hz:∀ t1 l0 l1,(if ay-t0-t1-l0-l1≤ cb then
             aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)=0:=by
           intro t1 l0 l1;split_ifs
           . unfold aA aW;rw [if_pos hb0]
           . rfl
         simp only [hz,sum_const_zero,add_zero]
       . rw [if_neg (by simp [Nat.ble_eq,hb0])]
         have k4:aW t0 c.dt0p=some (t0+c.dt0p-5):=by unfold aW;rw [if_neg hb0]
         rw [show Nat.add (Nat.sub (Nat.sub ay 2) t0) 1=ay-2 - t0+1 from rfl];rw [ei (ay-2 - t0+1) s0 _ (fun t1=>∑ l0∈range (ay-2 - t0-t1+1),∑ l1∈range (ay-2 - t0-t1-l0+1),if ay-t0-t1-l0-l1≤ cb then
               aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)]
         intro t1 s1 ht1
         by_cases hb1:t1+c.dt1p≤ 4∨11≤ t1+c.dt1p
         . rw [if_pos (by simp [Nat.ble_eq,hb1])]
           have hz:∀ l0 l1,(if ay-t0-t1-l0-l1≤ cb then
               aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)=0:=by
             intro l0 l1;split_ifs
             . unfold aA;rw [k4];unfold aW;rw [if_pos hb1]
             . rfl
           simp only [hz,sum_const_zero,add_zero]
         . rw [if_neg (by simp [Nat.ble_eq,hb1])]
           have ls:aW t1 c.dt1p=some (t1+c.dt1p-5):=by unfold aW;rw [if_neg hb1]
           by_cases pf:6≤ (t0+c.dt0p-5)+(t1+c.dt1p-5)
           . rw [if_pos (by simp [Nat.ble_eq,pf])]
             have hz:∀ l0 l1,(if ay-t0-t1-l0-l1≤ cb then
                 aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)=0:=by
               intro l0 l1;split_ifs
               . unfold aA;rw [k4,ls]
                 cases aW l0 c.dl0p <;> cases aW l1 c.dl1p
                 all_goals try rfl
                 dsimp only;rw [if_neg (by omega)]
               . rfl
             simp only [hz,sum_const_zero,add_zero]
           . rw [if_neg (by simp [Nat.ble_eq,pf])]
             set mt:=aT.getA t0 t1;set mb:=aB.getA (t1+c.dt1p-5) (t0+c.dt0p-5)
             by_cases nF:(!mt.nz||!mb.nz)=true
             . rw [if_pos (by simpa [aC,bm] using nF)]
               have hz:∀ l0 l1,(if ay-t0-t1-l0-l1≤ cb then
                   aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)=0:=by
                 intro l0 l1;split_ifs with htc
                 . unfold aA;rw [k4,ls]
                   cases aW l0 c.dl0p <;> cases aW l1 c.dl1p
                   all_goals try rfl
                   dsimp only;split_ifs
                   . apply cx (by omega) (hT _ _ _ _) (hB _ _ _ _) (hL _ _ _ _) (hR _ _ _ _)
                     simp only [Bool.or_eq_true,Bool.not_eq_true'] at nF;tauto
                   . rfl
                 . rfl
               simp only [hz,sum_const_zero,add_zero]
             . rw [if_neg (by simpa [aC,bm] using nF)]
               rw [show Nat.add (Nat.sub (Nat.sub (Nat.sub ay 2) t0) t1) 1=ay-2 - t0-t1+1 from rfl];rw [ei (ay-2 - t0-t1+1) s1 _ (fun l0=>∑ l1∈range (ay-2 - t0-t1-l0+1),if ay-t0-t1-l0-l1≤ cb then
                     aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)]
               intro l0 s2 hl0
               by_cases hr0:l0+c.dl0p≤ 4∨11≤ l0+c.dl0p
               . rw [if_pos (by simp [Nat.ble_eq,hr0])]
                 have hz:∀ l1,(if ay-t0-t1-l0-l1≤ cb then
                     aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)=0:=by
                   intro l1;split_ifs
                   . unfold aA;rw [k4,ls];unfold aW;rw [if_pos hr0]
                   . rfl
                 simp only [hz,sum_const_zero,add_zero]
               . rw [if_neg (by simp [Nat.ble_eq,hr0])]
                 have na:aW l0 c.dl0p=some (l0+c.dl0p-5):=by unfold aW;rw [if_neg hr0]
                 rw [show Nat.add (Nat.sub (Nat.sub (Nat.sub (Nat.sub ay 2) t0) t1) l0) 1=ay-2 - t0-t1-l0+1 from rfl];rw [ei (ay-2 - t0-t1-l0+1) s2 _ (fun l1=>if ay-t0-t1-l0-l1≤ cb then
                     aA c tbT tbB tbL tbR t0 t1 l0 l1 (ay-t0-t1-l0-l1) else 0)]
                 intro l1 s3 hl1
                 set tc:=ay-t0-t1-l0-l1
                 have htc2:2≤ tc:=by omega
                 by_cases my:tc≤ cb
                 . rw [if_neg (by simp [Nat.ble_eq];omega),if_pos my]
                   by_cases hr1:l1+c.dl1p≤ 4∨11≤ l1+c.dl1p
                   . rw [if_pos (by simp [Nat.ble_eq,hr1])]
                     unfold aA;rw [k4,ls,na];unfold aW;rw [if_pos hr1];ring
                   . rw [if_neg (by simp [Nat.ble_eq,hr1])]
                     have nX:aW l1 c.dl1p=some (l1+c.dl1p-5):=by unfold aW;rw [if_neg hr1]
                     by_cases oc:6≤ (l0+c.dl0p-5)+(l1+c.dl1p-5)
                     . rw [if_pos (by simp [Nat.ble_eq,oc])]
                       unfold aA;rw [k4,ls,na,nX];dsimp only;rw [if_neg (by omega)];ring
                     . rw [if_neg (by simp [Nat.ble_eq,oc])]
                       set ml:=aL.getA l0 l1;set mr:=aR.getA (l1+c.dl1p-5) (l0+c.dl0p-5)
                       by_cases nE:(!ml.nz||!mr.nz)=true
                       . rw [if_pos (by simpa [aC,bm] using nE)]
                         unfold aA;rw [k4,ls,na,nX];dsimp only;rw [if_pos (by omega)]
                         have hz0:bb mt mb ml mr tc=0:=by
                           apply cx (by omega) (hT _ _ _ _) (hB _ _ _ _) (hL _ _ _ _) (hR _ _ _ _);simp only [Bool.or_eq_true,Bool.not_eq_true'] at nE;tauto
                         rw [hz0];ring
                       . rw [if_neg (by simpa [aC,bm] using nE)]
                         unfold aA;rw [k4,ls,na,nX];dsimp only;have hbr:(t0+c.dt0p-5)+(t1+c.dt1p-5)≤ 5∧(l0+c.dl0p-5)+(l1+c.dl1p-5)≤ 5:=by omega
                         rw [if_pos hbr];have oB:tc=2∨tc=3:=by omega
                         rcases oB with nb | h3eq
                         . have of:((((ay.sub t0).sub t1).sub l0).sub l1).beq 2=true:=by
                             rw [bm,bm,bm,bm];change tc.beq 2=true;rw [nb];rfl
                           rw [if_pos of,nb];simp only [aC,bm,Nat.cast_add];have ht2:=kT mt mb ml mr;linarith
                         . have ol:((((ay.sub t0).sub t1).sub l0).sub l1).beq 2=false:=by
                             rw [bm,bm,bm,bm];change tc.beq 2=false;rw [h3eq];rfl
                           rw [if_neg (by rw [ol];decide),h3eq];simp only [aC,bm,Nat.cast_add];have ht3:=kU mt mb ml mr;linarith
                 . rw [if_pos (by simp [Nat.ble_eq];omega),if_neg my];ring
     . rw [if_neg (by simp [Nat.ble_eq,h2]),if_neg h2];simp
   have hce:=it c tbT tbB tbL tbR ac (by omega) hcE hT hB hL hR;dsimp only at hce
   have m9:(sub.1:ℤ)-sub.2=bs c tbT tbB tbL tbR ac:=by
     rw [j4,qk,hp0,hce]
   change (let sp:=Nat.mul c.mult sub.1;let sn:=Nat.mul c.mult sub.2
     ((if c.pos then (Nat.add acc.1 sp,Nat.add acc.2 sn) else (Nat.add acc.1 sn,Nat.add acc.2 sp)).1:ℤ) -
     ((if c.pos then (Nat.add acc.1 sp,Nat.add acc.2 sn) else (Nat.add acc.1 sn,Nat.add acc.2 sp)).2:ℤ))=_
   dsimp only
   have hmul_sub:(c.mult:ℤ)*(sub.1:ℤ)-(c.mult:ℤ)*(sub.2:ℤ)=(c.mult:ℤ)*bs c tbT tbB tbL tbR ac:=by
     rw [← mul_sub,m9]
   cases c.pos
   . simp only [Bool.false_eq_true,↓reduceIte,aC,cM,Nat.cast_add,Nat.cast_mul]
     linarith
   . simp only [↓reduceIte,aC,cM,Nat.cast_add,Nat.cast_mul]
     linarith
def cD (t:bX):Prop:=∀ (i j:ℕ),i< 7->j< 7->∀ (a0 a1:ℕ) (r c:Fin 3),(((t.get i).get j).getA a0 a1).getM r c=(((t.get j).get i).getA a0 a1).getM c r
lemma cI {a b:bE} (h:a.beq b=true):a=b:=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩;unfold bE.beq at h;simp only [Bool.and_eq_true,Nat.beq_eq] at h;rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩;rfl
lemma i9 {a b:bx} (h:a.beqTrans b=true) (r c:Fin 3) :
   a.getM r c=b.getM c r:=by
 unfold bx.beqTrans at h;simp only [Bool.and_eq_true] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,k5⟩,eQ⟩,eC⟩,h20⟩,kG⟩,jJ⟩
 fin_cases r <;> fin_cases c <;> simp only [bx.getM]
 . exact cI h00
 . exact cI h01
 . exact cI h02
 . exact cI k5
 . exact cI eQ
 . exact cI eC
 . exact cI h20
 . exact cI kG
 . exact cI jJ
lemma kk {α β:Type} (P:α->β->Prop) (a:cn α) (b:cn β)
   (h0:P a.x0 b.x0) (h1:P a.x1 b.x1) (h2:P a.x2 b.x2) (h3:P a.x3 b.x3)
   (h4:P a.x4 b.x4) (h5:P a.x5 b.x5) (h6:P a.x6 b.x6) (h7:P a.x7 b.x7)
   (h8:P a.x8 b.x8) (h9:P a.x9 b.x9) (k5:P a.x10 b.x10) (eQ:P a.x11 b.x11)
   (eC:P a.x12 b.x12) (h13:P a.x13 b.x13) (h14:P a.x14 b.x14) (h15:P a.x15 b.x15)
   (h16:P a.x16 b.x16) (h17:P a.x17 b.x17) (h18:P a.x18 b.x18) (h19:P a.x19 b.x19)
   (h20:P a.x20 b.x20) (a0 a1:ℕ):P (a.getA a0 a1) (b.getA a0 a1):=by
 unfold cn.getA;rcases a0 with _ | _ | _ | _ | _ | _ | a0 <;> rcases a1 with _ | _ | _ | _ | _ | _ | a1 <;> assumption
lemma iS {α:Type} (P:α->α->Prop) (po:∀ x y,P x y->P y x) (t:gu (gu α))
   (h00:P t.x0.x0 t.x0.x0) (h01:P t.x0.x1 t.x1.x0) (h02:P t.x0.x2 t.x2.x0) (h03:P t.x0.x3 t.x3.x0)
   (h04:P t.x0.x4 t.x4.x0) (h05:P t.x0.x5 t.x5.x0) (h06:P t.x0.x6 t.x6.x0)
   (eQ:P t.x1.x1 t.x1.x1) (eC:P t.x1.x2 t.x2.x1) (h13:P t.x1.x3 t.x3.x1) (h14:P t.x1.x4 t.x4.x1)
   (h15:P t.x1.x5 t.x5.x1) (h16:P t.x1.x6 t.x6.x1)
   (jJ:P t.x2.x2 t.x2.x2) (jw:P t.x2.x3 t.x3.x2) (h24:P t.x2.x4 t.x4.x2) (h25:P t.x2.x5 t.x5.x2)
   (h26:P t.x2.x6 t.x6.x2)
   (n4:P t.x3.x3 t.x3.x3) (h34:P t.x3.x4 t.x4.x3) (h35:P t.x3.x5 t.x5.x3) (h36:P t.x3.x6 t.x6.x3)
   (h44:P t.x4.x4 t.x4.x4) (h45:P t.x4.x5 t.x5.x4) (h46:P t.x4.x6 t.x6.x4)
   (h55:P t.x5.x5 t.x5.x5) (h56:P t.x5.x6 t.x6.x5) (h66:P t.x6.x6 t.x6.x6)
   {i j:ℕ} (hi:i< 7) (hj:j< 7):P ((t.get i).get j) ((t.get j).get i):=by
 interval_cases i <;> interval_cases j <;> simp only [gu.get]
 all_goals first | assumption | exact po _ _ ‹_›
lemma an {a b:cn bx} (h:a.beqTransMat3 b=true) (a0 a1:ℕ) (r c:Fin 3) :
   (a.getA a0 a1).getM r c=(b.getA a0 a1).getM c r:=by
 unfold cn.beqTransMat3 at h;simp only [Bool.and_eq_true] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,k5⟩,eQ⟩,eC⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩;exact i9 (kk (fun x y=>x.beqTrans y=true) a b
   h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 k5 eQ eC h13 h14 h15 h16 h17 h18 h19 h20 a0 a1) r c
lemma f6 {t:bX} (h:dD t=true):cD t:=by
 unfold dD at h;simp only [Bool.and_eq_true,gu.get] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h03⟩,h04⟩,h05⟩,h06⟩,eQ⟩,eC⟩,h13⟩,h14⟩,h15⟩,h16⟩,jJ⟩,jw⟩,h24⟩,h25⟩,h26⟩,n4⟩,h34⟩,h35⟩,h36⟩,h44⟩,h45⟩,h46⟩,h55⟩,h56⟩,h66⟩;intro i j hi hj a0 a1 r c;exact iS (fun A B=>∀ a0 a1 r c,(A.getA a0 a1).getM r c=(B.getA a0 a1).getM c r)
   (fun _ _ hab a0 a1 r c=>(hab a0 a1 c r).symm) t
   (an h00) (an h01) (an h02)
   (an h03) (an h04) (an h05)
   (an h06) (an eQ) (an eC)
   (an h13) (an h14) (an h15)
   (an h16) (an jJ) (an jw)
   (an h24) (an h25) (an h26)
   (an n4) (an h34) (an h35)
   (an h36) (an h44) (an h45)
   (an h46) (an h55) (an h56)
   (an h66) hi hj a0 a1 r c
lemma jh (mt mt' mb mb' ml mr:bx) (tc:ℕ)
   (hmt:∀ r c,mt'.getM r c=mt.getM c r)
   (hmb:∀ r c,mb'.getM r c=mb.getM c r) :
   bb mt' mb' mr ml tc=bb mt mb ml mr tc:=by
 unfold bb;rw [sum_comm];refine sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>?_;rw [sum_comm];refine sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>?_;have pD:cH i1*cH i0*cH i3*cH i2=cH i0*cH i1*cH i2*cH i3:=by ring
 rw [pD];congr 1;refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>?_;rw [sum_comm];refine sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;rw [hmt,hmb];have dN:(bA i1+bA i0+bA i3+bA i2+eT+eB+eR+eL=tc)↔(bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc):=by omega
 by_cases hc:bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc
 . rw [if_pos (dN.mpr hc),if_pos hc];ring
 . rw [if_neg (fun h=>hc (dN.mp h)),if_neg hc]
def ga (i:Fin 4):Fin 4:=match i.val with | 0=>0 | 1=>2 | 2=>1 | _=>3
lemma me:ga 0=0:=rfl
lemma mf:ga 1=2:=rfl
lemma mg:ga 2=1:=rfl
lemma mh:ga 3=3:=rfl
lemma k8 (i:Fin 4):bd (ga i)=bf i:=by fin_cases i <;> rfl
lemma la (i:Fin 4):bf (ga i)=bd i:=by fin_cases i <;> rfl
lemma k7 (i:Fin 4):bA (ga i)=bA i:=by fin_cases i <;> rfl
lemma k9 (i:Fin 4):cH (ga i)=cH i:=by fin_cases i <;> rfl
lemma ed (f:Fin 4->ℤ) :
   ∑ i:Fin 4,f (ga i)=∑ i:Fin 4,f i:=by
 simp only [Fin.sum_univ_four,me,mf,mg,mh];ring
lemma ji (mt mb ml mr:bx) (tc:ℕ) :
   bb ml mr mt mb tc=bb mt mb ml mr tc:=by
 unfold bb;rw [← ed];refine sum_congr rfl fun i0 _=>?_
 have nq:∀ (g:Fin 4->Fin 4->Fin 4->ℤ),(∑ a:Fin 4,∑ b:Fin 4,∑ c:Fin 4,g a b c)=∑ c:Fin 4,∑ b:Fin 4,∑ a:Fin 4,g a b c:=by
   intro g;trans (∑ a:Fin 4,∑ c:Fin 4,∑ b:Fin 4,g a b c)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
 rw [nq,← ed];refine sum_congr rfl fun i1 _=>?_;rw [← ed];refine sum_congr rfl fun i2 _=>?_;rw [← ed];refine sum_congr rfl fun i3 _=>?_;simp only [k8,la,k7,k9];have hs:cH i0*cH i3*cH i2*cH i1=cH i0*cH i1*cH i2*cH i3:=by ring
 rw [hs];congr 1
 have nG:∀ (g:ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range (tc+1),∑ b∈range (tc+1),∑ c∈range (tc+1),∑ d∈range (tc+1),g a b c d)=∑ c∈range (tc+1),∑ d∈range (tc+1),∑ a∈range (tc+1),∑ b∈range (tc+1),g a b c d:=by
   intro g;trans (∑ a∈range (tc+1),∑ c∈range (tc+1),∑ b∈range (tc+1),∑ d∈range (tc+1),g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm]
     refine sum_congr rfl fun c _=>?_;trans (∑ a∈range (tc+1),∑ d∈range (tc+1),∑ b∈range (tc+1),g a b c d)
     . refine sum_congr rfl fun a _=>sum_comm
     . exact sum_comm
 rw [nG];refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;have dN:(bA i0+bA i3+bA i2+bA i1+eL+eR+eT+eB=tc)↔(bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc):=by omega
 by_cases hc:bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc
 . rw [if_pos (dN.mpr hc),if_pos hc];ring
 . rw [if_neg (fun h=>hc (dN.mp h)),if_neg hc]
lemma dM (t d r:ℕ) :
   aW t d=some r↔r< 6∧t+d=r+5:=by
 unfold aW;dsimp only;split_ifs with h
 . constructor
   . intro h1;cases h1
   . intro ⟨hr,heq⟩;omega
 . constructor
   . intro h1;injection h1 with h2;omega
   . intro ⟨hr,heq⟩;congr 1;omega
lemma gi (c:cp) (tbT tbB tbL tbR:bX) (ac:ℕ) :
   bs c tbT tbB tbL tbR ac=∑ t0∈range 6,∑ t1∈range 6,∑ l0∈range 6,∑ l1∈range 6,if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac then
         aA c tbT tbB tbL tbR t0 t1 l0 l1 (5-(t0+t1+l0+l1+c.cs00+ac))
       else 0:=by
 unfold bs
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
           have dN:(t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac)↔(t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-ac):=by omega
           have j4:5-(t0+t1+l0+l1+c.cs00+ac)=rem-(t0+t1+l0+l1):=by omega
           by_cases hc:t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-ac
           . rw [if_pos (dN.mpr hc),if_pos hc,j4];rfl
           . rw [if_neg (mt dN.mp hc),if_neg hc]
         . intro l1 _ hl1;simp only [mem_range] at hl1;rw [if_neg (by omega)]
       . intro l0 _ hl0;simp only [mem_range] at hl0
         refine sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
     . intro t1 _ ht1;simp only [mem_range] at ht1
       refine sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
   . intro t0 _ ht0;simp only [mem_range] at ht0
     refine sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
lemma cF (c:cp) (tbT tbB tbL tbR:bX) (ac:ℕ) :
   bs c tbT tbB tbL tbR ac=∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
         bb (((tbT.get c.brTL).get c.brTR).getA t0 t1)
           (((tbB.get c.brBL).get c.brBR).getA b1 b0)
           (((tbL.get c.brLT).get c.brLB).getA l0 l1)
           (((tbR.get c.brRT).get c.brRB).getA r1 r0)
           (5-(t0+t1+l0+l1+c.cs00+ac))
       else 0:=by
 rw [gi];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>?_;have lW:∀ l0 l1,(if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac then
       aA c tbT tbB tbL tbR t0 t1 l0 l1 (5-(t0+t1+l0+l1+c.cs00+ac))
      else 0)=∑ b0∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
         bb (((tbT.get c.brTL).get c.brTR).getA t0 t1)
           (((tbB.get c.brBL).get c.brBR).getA b1 b0)
           (((tbL.get c.brLT).get c.brLB).getA l0 l1)
           (((tbR.get c.brRT).get c.brRB).getA r1 r0)
           (5-(t0+t1+l0+l1+c.cs00+ac))
       else 0:=by
   intro l0 l1;unfold aA
   cases hb0:aW t0 c.dt0p with
   | none=>
       have hno:∀ b0< 6,t0+c.dt0p≠b0+5:=fun b0 hb0' heq=>by
         have:=(dM t0 c.dt0p b0).mpr ⟨hb0',heq⟩;rw [hb0] at this;cases this
       simp only [ite_self];symm;refine sum_eq_zero fun b0 hb0'=>sum_eq_zero fun b1 _=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno b0 (mem_range.mp hb0') h.2.2.1)]
   | some b0=>
       have ⟨hb0lt,hb0eq⟩:=(dM t0 c.dt0p b0).mp hb0;symm;rw [sum_eq_single b0]
       . cases hb1:aW t1 c.dt1p with
         | none=>
             have hno:∀ b1< 6,t1+c.dt1p≠b1+5:=fun b1 hb1' heq=>by
               have:=(dM t1 c.dt1p b1).mpr ⟨hb1',heq⟩;rw [hb1] at this;cases this
             simp only [ite_self];refine sum_eq_zero fun b1 hb1'=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno b1 (mem_range.mp hb1') h.2.2.2.1)]
         | some b1=>
             have ⟨hb1lt,hb1eq⟩:=(dM t1 c.dt1p b1).mp hb1;rw [sum_eq_single b1]
             . cases hr0:aW l0 c.dl0p with
               | none=>
                   have hno:∀ r0< 6,l0+c.dl0p≠r0+5:=fun r0 hr0' heq=>by
                     have:=(dM l0 c.dl0p r0).mpr ⟨hr0',heq⟩;rw [hr0] at this;cases this
                   simp only [ite_self];refine sum_eq_zero fun r0 hr0'=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno r0 (mem_range.mp hr0') h.2.2.2.2.1)]
               | some r0=>
                   have ⟨hr0lt,hr0eq⟩:=(dM l0 c.dl0p r0).mp hr0;rw [sum_eq_single r0]
                   . cases hr1:aW l1 c.dl1p with
                     | none=>
                         have hno:∀ r1< 6,l1+c.dl1p≠r1+5:=fun r1 hr1' heq=>by
                           have:=(dM l1 c.dl1p r1).mpr ⟨hr1',heq⟩;rw [hr1] at this;cases this
                         simp only [ite_self];refine sum_eq_zero fun r1 hr1'=>?_;rw [if_neg (by intro h;exact hno r1 (mem_range.mp hr1') h.2.2.2.2.2.1)]
                     | some r1=>
                         have ⟨hr1lt,hr1eq⟩:=(dM l1 c.dl1p r1).mp hr1;rw [sum_eq_single r1]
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
 simp_rw [lW]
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
lemma gj (c c':cp) (tbT tbB tbL tbR:bX) (ac:ℕ)
   (hT:cD tbT) (hB:cD tbB)
   (oF:c.brTL< 7∧c.brTR< 7) (oM:c.brBL< 7∧c.brBR< 7)
   (hbr:c'.brTL=c.brTR∧c'.brTR=c.brTL∧c'.brBL=c.brBR∧c'.brBR=c.brBL∧c'.brLT=c.brRT∧c'.brLB=c.brRB∧c'.brRT=c.brLT∧c'.brRB=c.brLB)
   (hdt:c'.dt0p=c.dt0p∧c'.dt1p=c.dt1p)
   (hdl:c.dl0p+c'.dl1p=10∧c.dl1p+c'.dl0p=10)
   (hcs:c'.cs00+c.dl0p+c.dl1p=c.cs00+10) :
   bs c' tbT tbB tbL tbR ac=bs c tbT tbB tbR tbL ac:=by
 rw [cF,cF];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>?_
 have nT:∀ (g:ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,g a b c d)=∑ d∈range 6,∑ c∈range 6,∑ b∈range 6,∑ a∈range 6,g a b c d:=by
   intro g;trans (∑ a∈range 6,∑ b∈range 6,∑ d∈range 6,∑ c∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_comm
   trans (∑ a∈range 6,∑ d∈range 6,∑ b∈range 6,∑ c∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   rw [sum_comm];refine sum_congr rfl fun d _=>?_;trans (∑ a∈range 6,∑ c∈range 6,∑ b∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
 rw [nT];refine sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;rcases hbr with ⟨hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩;rw [hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB,hdt.1,hdt.2];have hcond':(t0+t1+r1+r0+c'.cs00+ac≤ 5∧5-(t0+t1+r1+r0+c'.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧r1+c'.dl0p=l1+5∧r0+c'.dl1p=l0+5∧b0+b1≤ 5∧l1+l0≤ 5)↔(t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5):=by omega
 by_cases hc:t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos (hcond'.mpr hc),if_pos hc]
   have htc:5-(t0+t1+r1+r0+c'.cs00+ac)=5-(t0+t1+l0+l1+c.cs00+ac):=by omega
   rw [htc];exact jh _ _ _ _ _ _ _
     (fun r c0=>hT c.brTR c.brTL oF.2 oF.1 t0 t1 r c0)
     (fun r c0=>hB c.brBR c.brBL oM.2 oM.1 b1 b0 r c0)
 . rw [if_neg (mt hcond'.mp hc),if_neg hc]
lemma gk (c c':cp) (tbT tbB tbL tbR:bX) (ac:ℕ)
   (hbr:c'.brTL=c.brLT∧c'.brTR=c.brLB∧c'.brBL=c.brRT∧c'.brBR=c.brRB∧c'.brLT=c.brTL∧c'.brLB=c.brTR∧c'.brRT=c.brBL∧c'.brRB=c.brBR)
   (hdt:c'.dt0p=c.dl0p∧c'.dt1p=c.dl1p∧c'.dl0p=c.dt0p∧c'.dl1p=c.dt1p)
   (hcs:c'.cs00=c.cs00) :
   bs c' tbT tbB tbL tbR ac=bs c tbL tbR tbT tbB ac:=by
 rw [cF,cF]
 have nU:∀ (g:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,∑ e∈range 6,∑ f∈range 6,∑ p∈range 6,∑ q∈range 6,g a b c d e f p q)=∑ e∈range 6,∑ f∈range 6,∑ p∈range 6,∑ q∈range 6,∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,g a b c d e f p q:=by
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
 rw [nU];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;rcases hbr with ⟨hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩;rw [hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB,hdt.1,hdt.2.1,hdt.2.2.1,hdt.2.2.2,hcs];have dN:(l0+l1+t0+t1+c.cs00+ac≤ 5∧5-(l0+l1+t0+t1+c.cs00+ac)≤ 3-ac∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧r0+r1≤ 5∧b0+b1≤ 5)↔(t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5):=by omega
 by_cases hc:t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos (dN.mpr hc),if_pos hc]
   have htc:5-(l0+l1+t0+t1+c.cs00+ac)=5-(t0+t1+l0+l1+c.cs00+ac):=by omega
   rw [htc];exact ji _ _ _ _ _
 . rw [if_neg (mt dN.mp hc),if_neg hc]
def eY (f:ℕ->ℕ->ℕ):ℕ:=f 0 0+2*f 0 1+4*f 0 2+8*f 0 3+16*f 1 0+32*f 1 1+64*f 1 2+128*f 1 3+256*f 2 0+512*f 2 1+1024*f 2 2+2048*f 2 3+4096*f 3 0+8192*f 3 1+16384*f 3 2+32768*f 3 3
def bI (m:ℕ):ℕ:=eY fun r c=>ab m r (3-c)
def bB (m:ℕ):ℕ:=eY fun r c=>ab m c r
lemma cW (m r c:ℕ):ab m r c≤ 1:=by
 unfold ab ma;exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
lemma fB {f:ℕ->ℕ->ℕ} (hf:∀ r< 4,∀ c< 4,f r c≤ 1)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   ab (eY f) r c=f r c:=by
 unfold ab ma eY;have h00:=hf 0 (by omega) 0 (by omega);have h01:=hf 0 (by omega) 1 (by omega);have h02:=hf 0 (by omega) 2 (by omega);have h03:=hf 0 (by omega) 3 (by omega);have k5:=hf 1 (by omega) 0 (by omega);have eQ:=hf 1 (by omega) 1 (by omega);have eC:=hf 1 (by omega) 2 (by omega);have h13:=hf 1 (by omega) 3 (by omega);have h20:=hf 2 (by omega) 0 (by omega);have kG:=hf 2 (by omega) 1 (by omega);have jJ:=hf 2 (by omega) 2 (by omega);have jw:=hf 2 (by omega) 3 (by omega);have h30:=hf 3 (by omega) 0 (by omega);have h31:=hf 3 (by omega) 1 (by omega);have h32:=hf 3 (by omega) 2 (by omega);have n4:=hf 3 (by omega) 3 (by omega)
 interval_cases r <;> interval_cases c <;>
   (simp only [aC,cM,hV,hX];omega)
lemma gc (m r c:ℕ) (hr:r< 4) (hc:c< 4) :
   ab (bI m) r c=ab m r (3-c):=fB (fun _ _ _ _=>cW m _ _) hr hc
lemma gd (m r c:ℕ) (hr:r< 4) (hc:c< 4) :
   ab (bB m) r c=ab m c r:=fB (fun _ _ _ _=>cW m _ _) hr hc
lemma ci (b0 b1 r0 r1:ℕ):cz b0 b1 r0 r1< 7:=by
 rcases b0 with _ | _ | b0 <;> rcases b1 with _ | _ | b1 <;>
   rcases r0 with _ | _ | r0 <;> rcases r1 with _ | _ | r1 <;> simp [cz]
def bF (m:ℕ) (tbT tbB tbL tbR:bX) (ac:ℕ):ℤ:=((bk m 1).map fun c=>(if c.pos then (1:ℤ) else -1)*bs c tbT tbB tbL tbR ac).sum
lemma cq {α:Type} (l:List α) (f:α->List ℤ) :
   (l.flatMap f).sum=(l.map fun a=>(f a).sum).sum:=by
 induction l with | nil=>simp | cons a l ih=>simp [List.flatMap_cons,ih]
lemma dS (k:ℤ) (l:List ℤ):k*l.sum=(l.map (k*·)).sum:=by
 induction l with | nil=>simp | cons a l ih=>simp [mul_add,ih]
lemma fC (m mult:ℕ) (tbT tbB tbL tbR:bX) (ac:ℕ) :
   ((bk m mult).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bs c tbT tbB tbL tbR ac).sum=(mult:ℤ)*bF m tbT tbB tbL tbR ac:=by
 unfold bF bk;dsimp only;simp only [List.map_flatMap,List.map_map,cq,Function.comp_def];rw [dS,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s1,tL1,lT1⟩ _=>?_);dsimp only [Function.comp_def];rw [dS,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s2,tR1,rT1⟩ _=>?_);dsimp only [Function.comp_def];rw [dS,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s3,bL1,lB1⟩ _=>?_);dsimp only [Function.comp_def];rw [dS,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s4,bR1,rB1⟩ _=>?_);dsimp only [Function.comp_def];rw [mul_comm _ (mult:ℤ),mul_assoc];rfl
lemma dy {α β:Type} (l1:List α) (l2:List β) (f:α->β->ℤ) :
   (l1.map fun a=>(l2.map fun b=>f a b).sum).sum=(l2.map fun b=>(l1.map fun a=>f a b).sum).sum:=by
 induction l1 with
 | nil=>simp
 | cons a l1 ih=>
     simp only [List.map_cons,List.sum_cons,ih];clear ih
     induction l2 with
     | nil=>simp
     | cons b l2 ih2=>
         simp only [List.map_cons,List.sum_cons];linarith
lemma iq (a b:Bool):cV a b=cV b a:=by
 cases a <;> cases b <;> rfl
lemma jF (a b c d:Bool) :
   cV (cV a c) (cV b d)=cV (cV a b) (cV c d):=by
 cases a <;> cases b <;> cases c <;> cases d <;> rfl
lemma bi (m i j:ℕ):ao m i j≤ 4:=by
 unfold ao;simp only [aC];have:=cW m i j;have:=cW m i (j+1);have:=cW m (i+1) j;have:=cW m (i+1) (j+1);omega
lemma ew {m:ℕ} (hm:aq m=true)
   (tbT tbB tbL tbR:bX) (ac:ℕ)
   (hT:cD tbT) (hB:cD tbB) :
   bF (bI m) tbT tbB tbL tbR ac=bF m tbT tbB tbR tbL ac:=by
 have hgv:=gc m;have hs00le:=bi m 0 0;have hs01le:=bi m 0 1;have hs02le:=bi m 0 2;have hs10le:=bi m 1 0;have hs20le:=bi m 2 0
 have gH:ao m 1 2+ao m 0 0=ao m 1 0+ao m 0 2∧ao m 2 2+ao m 0 0=ao m 2 0+ao m 0 2:=by
   unfold aq at hm;simp only [Bool.and_eq_true,Nat.beq_eq,aC] at hm;exact ⟨hm.1.1.1.2,hm.1.2⟩
 have hs00':ao (bI m) 0 0=ao m 0 2:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 have hs01':ao (bI m) 0 1=ao m 0 1:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),Nat.reduceSub];omega
 have hs02':ao (bI m) 0 2=ao m 0 0:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),Nat.reduceSub];omega
 have hs10':ao (bI m) 1 0=ao m 1 2:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 have hs20':ao (bI m) 2 0=ao m 2 2:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 unfold bF bk;dsimp only;simp only [hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 2 2 (by omega) (by omega),hgv 2 3 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),hgv 3 2 (by omega) (by omega),hgv 3 3 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub,hs00',hs01',hs02',hs10',hs20'];simp only [List.map_flatMap,List.map_map,cq,Function.comp_def];rw [dy];refine congrArg List.sum (List.map_congr_left fun x1 _=>?_);refine congrArg List.sum (List.map_congr_left fun x2 _=>?_);rw [dy];refine congrArg List.sum (List.map_congr_left fun x3 _=>?_);refine congrArg List.sum (List.map_congr_left fun x4 _=>?_);rw [iq x2.1 x1.1,iq x4.1 x3.1]
 congr 1
 apply gj _ _ tbT tbB tbL tbR ac hT hB
 . exact ⟨ci _ _ _ _,ci _ _ _ _⟩
 . exact ⟨ci _ _ _ _,ci _ _ _ _⟩
 . exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
 . simp only [aC,bm];omega
 . simp only [aC,bm];omega
 . simp only [aC,bm];omega
lemma dE (b:Bool) (f:Bool × ℕ × ℕ->ℤ) :
   ((if b then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map
     fun x=>f (x.1,x.2.2,x.2.1)).sum=((if b then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map f).sum:=by
 cases b <;> (simp;try ring)
lemma fG (m:ℕ) (tbT tbB tbL tbR:bX) (ac:ℕ) :
   bF (bB m) tbT tbB tbL tbR ac=bF m tbL tbR tbT tbB ac:=by
 have hgv:=gd m
 have hs00':ao (bB m) 0 0=ao m 0 0:=by
   unfold ao;simp only [aC,Nat.zero_add,hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega)];omega
 have hs01':ao (bB m) 0 1=ao m 1 0:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega)];omega
 have hs02':ao (bB m) 0 2=ao m 2 0:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega)];omega
 have hs10':ao (bB m) 1 0=ao m 0 1:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega)];omega
 have hs20':ao (bB m) 2 0=ao m 0 2:=by
   unfold ao;simp only [aC,Nat.zero_add,Nat.reduceAdd,hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega)];omega
 have l7:∀ a b c:ℕ,(Nat.beq a 1&&Nat.beq b 0&&Nat.beq c 0)=(Nat.beq a 1&&Nat.beq c 0&&Nat.beq b 0):=fun a b c=>by
   cases Nat.beq a 1 <;> cases Nat.beq b 0 <;> cases Nat.beq c 0 <;> rfl
 unfold bF bk;dsimp only;simp only [hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 2 2 (by omega) (by omega),hgv 2 3 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),hgv 3 2 (by omega) (by omega),hgv 3 3 (by omega) (by omega),hs00',hs01',hs02',hs10',hs20'];simp only [l7,List.map_flatMap,List.map_map,cq,Function.comp_def];rw [← dE];refine congrArg List.sum (List.map_congr_left fun x1 _=>?_);rw [dy];rw [← dE];refine congrArg List.sum (List.map_congr_left fun x2 _=>?_);rw [← dE];refine congrArg List.sum (List.map_congr_left fun x3 _=>?_);rw [← dE];refine congrArg List.sum (List.map_congr_left fun x4 _=>?_);dsimp only;rw [jF x1.1 x2.1 x3.1 x4.1]
 congr 1
 exact gk _ _ tbT tbB tbL tbR ac
   ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
def eD (x:ℕ) (xs:List ℕ) (rec:List ℕ->List ℕ):List ℕ->List ℕ
 | []=>x :: xs
 | y :: ys=>if Nat.ble x y then x :: rec (y :: ys) else y :: eD x xs rec ys
def fR:List ℕ->List ℕ->List ℕ
 | [],ys=>ys
 | x :: xs,ys=>eD x xs (fR xs) ys
lemma g6:∀ (xs ys:List ℕ),(fR xs ys).Perm (xs ++ ys)
 | [],ys=>by simp [fR]
 | x :: xs,ys=>by
   have hgo:∀ zs,(eD x xs (fR xs) zs).Perm (x :: (xs ++ zs)):=by
     intro zs;induction zs with
     | nil=>simp [eD]
     | cons y ys ih=>
       unfold eD;split_ifs
       . exact (g6 xs (y :: ys)).cons x
       . exact (ih.cons y).trans ((List.Perm.swap x y (xs ++ ys)).trans (List.perm_middle.symm.cons x))
   simpa [fR] using hgo ys
def fi:List (List ℕ)->List (List ℕ)
 | a :: b :: rest=>fR a b :: fi rest
 | xss=>xss
lemma gf:∀ (xss:List (List ℕ)),(fi xss).flatten.Perm xss.flatten
 | []=>List.Perm.refl _
 | [_]=>List.Perm.refl _
 | a :: b :: rest=>by
   simp only [fi,List.flatten_cons];rw [← List.append_assoc];exact (g6 a b).append (gf rest)
def ir:ℕ->List (List ℕ)->List ℕ
 | 0,xss=>xss.flatten
 | k+1,xss=>match xss with
   | []=>[]
   | [xs]=>xs
   | _=>ir k (fi xss)
lemma g2:∀ (k:ℕ) (xss:List (List ℕ)),(ir k xss).Perm xss.flatten
 | 0,_=>List.Perm.refl _
 | _+1,[]=>List.Perm.refl _
 | _+1,[_]=>by simp [ir]
 | k+1,a :: b :: rest=>(g2 k (fi (a :: b :: rest))).trans (gf (a :: b :: rest))
def l9 (xs:List ℕ):List ℕ:=ir 12 (xs.map fun x=>[x])
lemma k6 (xs:List ℕ):(l9 xs).Perm xs:=by
 have h:=g2 12 (xs.map fun x=>[x])
 have hf:∀ l:List ℕ,(l.map fun x=>[x]).flatten=l:=fun l=>by
   induction l with | nil=>rfl | cons _ _ ih=>simp [ih]
 rwa [hf xs] at h
lemma gT (L:List ℕ) (R:List (ℕ × ℕ)) (canon:ℕ->ℕ) (F:ℕ->ℤ)
   (nt:∀ m∈L,F m=F (canon m))
   (n8:l9 (L.map canon)=R.flatMap fun p=>List.replicate p.2 p.1) :
   (L.map F).sum=(R.map fun p=>(p.2:ℤ)*F p.1).sum:=by
 have h1:(L.map F).sum=((L.map canon).map F).sum:=by
   rw [List.map_map];exact congrArg List.sum (List.map_congr_left nt)
 have pe:(L.map canon).Perm (R.flatMap fun p=>List.replicate p.2 p.1):=by
   rw [← n8];exact (k6 (L.map canon)).symm
 have h2:((L.map canon).map F).sum=((R.flatMap fun p=>List.replicate p.2 p.1).map F).sum:=(pe.map F).sum_eq
 have h3:∀ S:List (ℕ × ℕ),((S.flatMap fun p=>List.replicate p.2 p.1).map F).sum=(S.map fun p=>(p.2:ℤ)*F p.1).sum:=fun S=>by
   induction S with
   | nil=>simp
   | cons p rest ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,ih]
 rw [h1,h2,h3]
def iu (a b:ℕ):ℕ:=if Nat.ble a b then a else b
def km (m:ℕ):ℕ:=
 let m1:=bI m
 let m2:=bB m
 let m3:=bI m2
 let m4:=bB m1
 let m5:=bB m3
 let m6:=bI m4
 let m7:=bI m5
 iu (iu (iu m m1) (iu m2 m3)) (iu (iu m4 m5) (iu m6 m7))
lemma ch:aY.all aq=true:=by
 decide +kernel
lemma ee {m:ℕ} (hm:aq m=true) :
   aq (bI m)=true:=by
 have hg:=gc m
 have eK:∀ i< 3,∀ j< 3,ao (bI m) i j=ao m i (2-j):=fun i hi j hj=>by
   unfold ao;simp only [aC];rw [hg i j (by omega) (by omega),hg i (j+1) (by omega) (by omega),hg (i+1) j (by omega) (by omega),hg (i+1) (j+1) (by omega) (by omega)];rw [show 3-(j+1)=2-j by omega,show 3-j=(2-j)+1 by omega];omega
 have hle:=bi m 0 2;unfold aq at hm ⊢;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,aC] at hm ⊢;rw [hg 0 0 (by omega) (by omega),hg 0 1 (by omega) (by omega),hg 0 2 (by omega) (by omega),hg 0 3 (by omega) (by omega),hg 1 0 (by omega) (by omega),hg 1 3 (by omega) (by omega),hg 2 0 (by omega) (by omega),hg 2 3 (by omega) (by omega),hg 3 0 (by omega) (by omega),hg 3 1 (by omega) (by omega),hg 3 2 (by omega) (by omega),hg 3 3 (by omega) (by omega),eK 0 (by omega) 0 (by omega),eK 0 (by omega) 1 (by omega),eK 0 (by omega) 2 (by omega),eK 1 (by omega) 0 (by omega),eK 1 (by omega) 1 (by omega),eK 1 (by omega) 2 (by omega),eK 2 (by omega) 0 (by omega),eK 2 (by omega) 1 (by omega),eK 2 (by omega) 2 (by omega)];simp only [Nat.sub_zero,Nat.reduceSub];rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,_⟩;exact ⟨⟨⟨⟨⟨⟨⟨⟨h2,h1⟩,h4⟩,h3⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
lemma cB {m:ℕ} (hm:aq m=true) :
   aq (bB m)=true:=by
 have hg:=gd m
 have eK:∀ i< 3,∀ j< 3,ao (bB m) i j=ao m j i:=fun i hi j hj=>by
   unfold ao;simp only [aC];rw [hg i j (by omega) (by omega),hg i (j+1) (by omega) (by omega),hg (i+1) j (by omega) (by omega),hg (i+1) (j+1) (by omega) (by omega)];omega
 unfold aq at hm ⊢;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,aC] at hm ⊢;rw [hg 0 0 (by omega) (by omega),hg 0 1 (by omega) (by omega),hg 0 2 (by omega) (by omega),hg 0 3 (by omega) (by omega),hg 1 0 (by omega) (by omega),hg 1 3 (by omega) (by omega),hg 2 0 (by omega) (by omega),hg 2 3 (by omega) (by omega),hg 3 0 (by omega) (by omega),hg 3 1 (by omega) (by omega),hg 3 2 (by omega) (by omega),hg 3 3 (by omega) (by omega),eK 0 (by omega) 0 (by omega),eK 0 (by omega) 1 (by omega),eK 0 (by omega) 2 (by omega),eK 1 (by omega) 0 (by omega),eK 1 (by omega) 1 (by omega),eK 1 (by omega) 2 (by omega),eK 2 (by omega) 0 (by omega),eK 2 (by omega) 1 (by omega),eK 2 (by omega) 2 (by omega)];rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩;exact ⟨⟨⟨⟨⟨⟨⟨⟨h1.symm,h3.symm⟩,h2.symm⟩,h4.symm⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩,h9⟩
lemma eJ :
   aY.all (fun m=>aq (bB m))=true:=List.all_eq_true.mpr fun m hm=>cB (List.all_eq_true.mp ch m hm)
lemma fr :
   aY.all (fun m=>aq (bB (bI m)))=true:=List.all_eq_true.mpr fun m hm=>cB (ee (List.all_eq_true.mp ch m hm))
lemma fm :
   aY.all (fun m=>aq (bB (bI (bB m))))=true:=List.all_eq_true.mpr fun m hm=>cB (ee (cB (List.all_eq_true.mp ch m hm)))
lemma hy :
   l9 (aY.map km)=d4.flatMap (fun p=>List.replicate p.2 p.1):=by
 decide +kernel
def eh (tbT tbB tbL tbR:bX) (ac:ℕ):ℤ:=(aY.map fun m=>bF m tbT tbB tbL tbR ac).sum
lemma gl (tp:bX) (ac:ℕ) (im:cD tp) :
   (fd.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bs c tp tp tp tp ac).sum=eh tp tp tp tp ac:=by
 unfold fd eh;rw [List.map_flatMap,cq];have h1:(d4.map fun p=>((bk p.1 p.2).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bs c tp tp tp tp ac).sum).sum=(d4.map fun p=>(p.2:ℤ)*bF p.1 tp tp tp tp ac).sum:=congrArg List.sum (List.map_congr_left fun p _=>fC p.1 p.2 tp tp tp tp ac);rw [h1];symm;apply gT aY d4 km
   (fun m=>bF m tp tp tp tp ac) _ hy
 intro m hm;have hv0:=List.all_eq_true.mp ch m hm;have hv2:=List.all_eq_true.mp eJ m hm;have hv4:=List.all_eq_true.mp fr m hm;have hv5:=List.all_eq_true.mp fm m hm;have h1':bF (bI m) tp tp tp tp ac=bF m tp tp tp tp ac:=ew hv0 tp tp tp tp ac im im;have h2':bF (bB m) tp tp tp tp ac=bF m tp tp tp tp ac:=fG m tp tp tp tp ac
 have h3':bF (bI (bB m)) tp tp tp tp ac=bF m tp tp tp tp ac:=by
   rw [ew hv2 tp tp tp tp ac im im,h2']
 have h4':bF (bB (bI m)) tp tp tp tp ac=bF m tp tp tp tp ac:=by
   rw [fG,h1']
 have h5':bF (bB (bI (bB m))) tp tp tp tp ac=bF m tp tp tp tp ac:=by
   rw [fG,h3']
 have h6':bF (bI (bB (bI m))) tp tp tp tp ac=bF m tp tp tp tp ac:=by
   rw [ew hv4 tp tp tp tp ac im im,h4']
 have h7':bF (bI (bB (bI (bB m)))) tp tp tp tp ac=bF m tp tp tp tp ac:=by
   rw [ew hv5 tp tp tp tp ac im im,h5']
 have lv:∀ a b,bF m tp tp tp tp ac=bF a tp tp tp tp ac->bF m tp tp tp tp ac=bF b tp tp tp tp ac->bF m tp tp tp tp ac=bF (iu a b) tp tp tp tp ac:=by
   intro a b ha hb;unfold iu;split_ifs <;> assumption
 unfold km;dsimp only;exact lv _ _ (lv _ _ (lv _ _ rfl h1'.symm) (lv _ _ h2'.symm h3'.symm))
   (lv _ _ (lv _ _ h4'.symm h5'.symm) (lv _ _ h6'.symm h7'.symm))
lemma ho (tp:bX) (ac:ℕ) (hcE:ac≤ 3)
   (hNz:bR tp) (im:cD tp) :
   eg fd tp tp tp tp ac=eh tp tp tp tp ac:=by
 rw [js fd tp tp tp tp ac hcE hNz hNz hNz hNz,gl tp ac im]
lemma cj (n:ℕ):n< n+2:=Nat.lt_succ_of_lt (Nat.lt_succ_self n)
lemma ck (n:ℕ):1< n+2:=Nat.succ_lt_succ (Nat.zero_lt_succ n)
lemma bj (n:ℕ):2< n+3:=Nat.succ_lt_succ (ck n)
lemma kg (n:ℕ):3< n+4:=Nat.succ_lt_succ (bj n)
lemma bS (n:ℕ):n+2< n+4:=Nat.lt_succ_of_lt (Nat.lt_succ_self (n+2))
lemma aV (n:ℕ):n+1< n+4:=Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (n+1)))
lemma jE {α:Type} {P:α->Prop} (a:cn α)
   (h:P a.x0∧P a.x1∧P a.x2∧P a.x3∧P a.x4∧P a.x5∧P a.x6∧P a.x7∧P a.x8∧P a.x9∧P a.x10∧P a.x11∧P a.x12∧P a.x13∧P a.x14∧P a.x15∧P a.x16∧P a.x17∧P a.x18∧P a.x19∧P a.x20)
   (x y:ℕ):P (a.getA x y):=by
 unfold cn.getA;rcases x with _ | _ | _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | _ | _ | y <;> tauto
lemma ip {α:Type} {P:α->Prop} (a:gu α)
   (h:P a.x0∧P a.x1∧P a.x2∧P a.x3∧P a.x4∧P a.x5∧P a.x6) (i:ℕ) :
   P (a.get i):=by
 unfold gu.get;rcases i with _ | _ | _ | _ | _ | _ | i <;> tauto
lemma gW (a0 a1 a2:j6 bh) (x y:ℕ) :
   ((cm a0 a1 a2).getA x y).NzValid:=by
 unfold cm;split_ifs
 . rw [g9];exact bx.nzValid_zero
 . extract_lets
   apply jE (P:=bx.NzValid);refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   all_goals exact bx.nzValid_mkMat3 _ _ _ _ _ _ _ _ _
lemma gh (a:dh) (sel:dw->gu (j6 bh)) :
   bR (da a sel):=by
 intro i j a0 a1;unfold da
 extract_lets row
 refine ip (P:=fun (r:gu (cn bx))=>((r.get j).getA a0 a1).NzValid) _ ?_ i;refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 all_goals
   dsimp only [row];refine ip (P:=fun (c:cn bx)=>(c.getA a0 a1).NzValid) _ ?_ j;refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   all_goals exact gW _ _ _ _ _
def kl {α:Type} (a:j6 α) (i:Fin 3):α:=match i.val with | 0=>a.x0 | 1=>a.x1 | _=>a.x2
lemma is (a:dh) (sel:dw->gu (j6 bh)) (bQ c9:Fin 7) :
   ((da a sel).get bQ.val).get c9.val=cm ((sel (bL a bQ 0)).get c9.val)
       ((sel (bL a bQ 1)).get c9.val)
       ((sel (bL a bQ 2)).get c9.val):=by
 fin_cases bQ <;> fin_cases c9 <;> rfl
lemma hh (a:dh) (sel:dw->gu (j6 bh))
   (F:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (qn:∀ bQ c9 bO cS,kl ((sel (bL a bQ bO)).get c9.val) cS=au (F bQ c9 bO cS))
   (hb:∀ bQ c9 bO cS a0 a1 ec,a0+a1+ec≤ 5->F bQ c9 bO cS a0 a1 ec< B1)
   (bQ c9:Fin 7) (bO cS:Fin 3) {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 5) (hec:ec≤ 3) :
   (((((da a sel).get bQ.val).get c9.val).getA a0 a1).getM bO cS).getC ec=F bQ c9 bO cS a0 a1 ec:=by
 rw [is]
 set r0:=(sel (bL a bQ 0)).get c9.val
 set r1:=(sel (bL a bQ 1)).get c9.val
 set r2:=(sel (bL a bQ 2)).get c9.val
 have hv:∀ i j:Fin 3,(match i.val,j.val with
     | 0,0=>r0.x0 | 0,1=>r0.x1 | 0,2=>r0.x2
     | 1,0=>r1.x0 | 1,1=>r1.x1 | 1,2=>r1.x2
     | 2,0=>r2.x0 | 2,1=>r2.x1 | _,_=>r2.x2)=au (F bQ c9 i j):=by
   intro i j;have h:=qn bQ c9 i j;unfold kl at h
   fin_cases i <;> fin_cases j <;> exact h
 exact (jj r0.x0 r0.x1 r0.x2 r1.x0 r1.x1 r1.x2 r2.x0 r2.x1 r2.x2
   (F bQ c9) hv (hb bQ c9) ha hec bO cS).1
lemma gP (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (c9:Fin 7) (cS:Fin 3) :
   kl ((dH (cY f)).get c9.val) cS=au (dx f c9 cS):=hK f c9 cS
def ba (aa:List aJ) (bQ c9:Fin 7) (bO cS:Fin 3) (a0 a1 ec:ℕ):ℕ:=∑ s:Fin (aa.length+2)->Bool × Bool × Bool,if ae bQ c9 bO cS aa s=true∧am s=a0∧aj s=a1∧al aa s=ec
   then ar aa s else 0
lemma c6 (bQ c9:Fin 7) (bO cS:Fin 3)
   (aa:List aJ) (a0 a1 ec:ℕ) :
   dx (c7 aa (de bQ bO)) c9 cS a0 a1 ec=ba aa bQ c9 bO cS a0 a1 ec:=dW bQ c9 bO cS aa a0 a1 ec
lemma iz (b0 b1 b2 n0 n1 n2:Bool)
   (h0:b0=b1->n0=false)
   (h1:n1=true->b0=false∧b1=true∧b2=false)
   (h2:n2=true->b1=false∧b2=true) :
   ∃ si:Fin 17,bD si=(b0,b1,b2,n0,n1,n2):=by
 revert b0 b1 b2 n0 n1 n2 h0 h1 h2;decide
lemma eI (i:Fin 3):(aE i).2=true->(aE i).1=true:=by
 revert i;decide
def bg (md:aJ) (b1 b2 prevB2 nextB2:Bool):Prop:=match md with
 | .plain=>b2=true->b1=true∨prevB2=true∨nextB2=true
 | .intReq=>b2=true
 | .int2zReq | .intOpt=>True
 | .intZero=>b2=false
 | .twoRow=>prevB2=false∧b2=false
 | .twoRowHit=>prevB2=false∧b2=false∧b1=false
def e9 (bQ c9:Fin 7) (bO cS:Fin 3) (aa:List aJ)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Prop:=
 let (pL0,pL1,reqL0,reqL1):=bT bQ
 let (pR0,pR1,reqR0,reqR1):=bT c9
 let (cL,reqCL):=aE bO
 let (cR,reqCR):=aE cS
 (s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.2=cR∧(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(reqR0=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).1=pR0)∧(reqR1=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=pR1)∧(reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true)∧(reqCR=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=true∨(s ⟨aa.length,cj _⟩).2.2=true)∧(∀ j:Fin (aa.length+2),
   let fp:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let kV:=if h:j.val+1=aa.length+2 then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fp∨(s j).1=kV)∧(∀ j:Fin (aa.length+2),(s j).2.1=true->
   let fo:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let kW:=if h:j.val+1=aa.length+2 then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fo=true∨kW=true∨(s j).2.2=true)∧(∀ k:Fin aa.length,bg (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
     (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2)
lemma d6 (p0 p1 fp b0:Bool) :
   (!(!(p0==p1||p0==fp))||(b0==p0))=true↔(p0=p1∨p0=fp∨p0=b0):=by
 revert p0 p1 fp b0;decide
lemma iA (p0 p1 fp r0:Bool) :
   (!(!(p0==p1||p0==fp))||(p0==r0))=true↔(p0=p1∨p0=fp∨p0=r0):=by
 revert p0 p1 fp r0;decide
lemma iB (p0 p1 p2 fo r1:Bool) :
   (!(p1&&!p0&&!fo&&!p2)||(p1==r1))=true↔(p1=true->p0=true∨fo=true∨r1=true∨p2=true):=by
 revert p0 p1 p2 fo r1;decide
lemma d7 (p0 p1 p2 fo b1:Bool) :
   (!(p1&&!p0&&!fo&&!p2)||(b1==p1))=true↔(p1=true->p0=true∨fo=true∨b1=true∨p2=true):=by
 revert p0 p1 p2 fo b1;decide
lemma fh (p1 p2 prev2 b2:Bool) :
   (!(p2&&!p1&&!prev2)||b2)=true↔(p2=true->p1=true∨prev2=true∨b2=true):=by
 revert p1 p2 prev2 b2;decide
lemma fD (reqCL p1 b2:Bool) :
   (!(reqCL&&!p1)||b2)=true↔(reqCL=true->p1=true∨b2=true):=by
 revert reqCL p1 b2;decide
lemma jq (reqCR cR b1 p2:Bool) (h:reqCR=true->cR=true) :
   (!reqCR||(cR&&(b1||p2)))=true↔(reqCR=true->b1=true∨p2=true):=by
 revert reqCR cR b1 p2 h;decide
lemma iC (req b p:Bool) :
   (!req||(b==p))=true↔(req=true->b=p):=by
 revert req b p;decide
lemma et (bQ:Fin 7) (bO:Fin 3) (aa:List aJ)
   (s:Fin (aa.length+1)->Bool × Bool × Bool) :
   ∀ k (hk:k≤ aa.length) (si:Fin 17),aF bQ bO aa s k hk=some si ↔
       let (pL0,pL1,reqL0,reqL1):=bT bQ
       let (cL,reqCL):=aE bO
       let (sb0,sb1,sb2,sn0,sn1,sn2):=bD si
       let fM:=if _:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
       let fI:=if _:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
       sb0=(s ⟨k,by omega⟩).1∧sb1=(s ⟨k,by omega⟩).2.1∧sb2=(s ⟨k,by omega⟩).2.2∧sn0=!(sb0==sb1||sb0==fM)∧sn1=(sb1&&!sb0&&!fI&&!sb2)∧sn2=(if hk0:k=0 then reqCL&&!sb1
              else if aa.get ⟨k-1,by omega⟩=.plain then sb2&&!sb1&&!(s ⟨k-1,by omega⟩).2.2
              else false)∧(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(∀ j (hj:j< k),
         let fp:=if _:j=0 then pL0 else (s ⟨j-1,by omega⟩).1
         let fo:=if _:j=0 then pL1 else (s ⟨j-1,by omega⟩).2.1
         ((s ⟨j,by omega⟩).1=(s ⟨j,by omega⟩).2.1∨(s ⟨j,by omega⟩).1=fp∨(s ⟨j,by omega⟩).1=(s ⟨j+1,by omega⟩).1)∧((s ⟨j,by omega⟩).2.1=true->(s ⟨j,by omega⟩).1=true∨fo=true∨(s ⟨j+1,by omega⟩).2.1=true∨(s ⟨j,by omega⟩).2.2=true)∧(if hj0:j=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
          else aa.get ⟨j-1,by omega⟩=.plain->(s ⟨j,by omega⟩).2.2=true->(s ⟨j,by omega⟩).2.1=true∨(s ⟨j-1,by omega⟩).2.2=true∨(s ⟨j+1,by omega⟩).2.2=true))∧(∀ j (hj:j< k),match aa.get ⟨j,by omega⟩ with
         | .plain | .int2zReq | .intOpt=>True
         | .intReq=>(s ⟨j+1,by omega⟩).2.2=true
         | .intZero=>(s ⟨j+1,by omega⟩).2.2=false
         | .twoRow=>(s ⟨j,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.2=false
         | .twoRowHit=>(s ⟨j,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.1=false)
 | 0,_,si=>by
     unfold aF;rw [db];unfold kp;simp only [Bool.and_eq_true,beq_iff_eq,iC,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,and_true,↓reduceDIte];rcases hst:bD si with ⟨sb0,sb1,sb2,sn0,sn1,sn2⟩;rcases hbr:bT bQ with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hcr:aE bO with ⟨cL,reqCL⟩;dsimp only;constructor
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
     unfold aF;rw [Option.bind_eq_some_iff];have ih:=et bQ bO aa s k (by omega)
     simp_rw [ih,dc]
     rcases hbr:bT bQ with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hcr:aE bO with ⟨cL,reqCL⟩;rcases hdi:bD di with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,Nat.add_sub_cancel];have ki:∀ (hc0:(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL),
         let o1:=if hk0:k=0 then reqCL&&!(s ⟨k,by omega⟩).2.1
           else if aa.get ⟨k-1,by omega⟩=.plain then
             (s ⟨k,by omega⟩).2.2&&!(s ⟨k,by omega⟩).2.1&&!(s ⟨k-1,by omega⟩).2.2
           else false
         (o1=true->(s ⟨k,by omega⟩).2.1=false∧(s ⟨k,by omega⟩).2.2=true)∧((!o1||(s ⟨k+1,by omega⟩).2.2)=true↔if hk0:k=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
           else aa.get ⟨k-1,by omega⟩=.plain->(s ⟨k,by omega⟩).2.2=true->(s ⟨k,by omega⟩).2.1=true∨(s ⟨k-1,by omega⟩).2.2=true∨(s ⟨k+1,by omega⟩).2.2=true):=by
       intro hc0;dsimp only
       by_cases hk0:k=0
       . subst hk0
         simp only [↓reduceDIte];refine ⟨fun h=>?_,fD reqCL _ _⟩;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;have hc:=eI bO (by rw [hcr];exact h.1);rw [hcr] at hc;dsimp only at hc;exact ⟨h.2,hc0.trans hc⟩
       . simp only [hk0,↓reduceDIte]
         by_cases hpl:aa.get ⟨k-1,by omega⟩=.plain
         . simp only [hpl,↓reduceIte,forall_const]
           refine ⟨fun h=>?_,fh _ _ _ _⟩;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.2,h.1.1⟩
         . simp only [hpl,↓reduceIte,IsEmpty.forall_iff,iff_true]
           refine ⟨(fun h=>by cases h),?_⟩;rfl
     constructor
     . rintro ⟨si,⟨⟨hp0,hp1,hp2,hn0,hn1,hn2,hc0,hL0,hL1,hprev,hmdprev⟩,jQ,hedge⟩⟩
       have gG:db0=(s ⟨k+1,by omega⟩).1:=by
         have:=congrArg Prod.fst jQ;exact this.symm
       have fw:db1=(s ⟨k+1,by omega⟩).2.1:=by
         have:=congrArg (fun p=>p.2.1) jQ;exact this.symm
       have es:db2=(s ⟨k+1,by omega⟩).2.2:=by
         have:=congrArg (fun p=>p.2.2) jQ;exact this.symm
       unfold dX at hedge;rw [hdi] at hedge;rcases hsi:bD si with ⟨p0,p1,p2,n0,n1,n2⟩;rw [hsi] at hp0 hp1 hp2 hn0 hn1 hn2 hedge;dsimp only at hp0 hp1 hp2 hn0 hn1 hn2 hedge;have jl:=ki hc0;have du:=jl.2;have fx :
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
           obtain ⟨⟨⟨⟨⟨em,en⟩,cO⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gG,d6] at em;rw [hn1,hp0,hp1,hp2,fw,d7] at en;rw [hn2,hp1,hp2,es,du] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2,hp2],em,en,cO,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨em,en⟩,cO⟩,hdb2⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gG,d6] at em;rw [hn1,hp0,hp1,hp2,fw,d7] at en;rw [hn2,hp1,hp2,es,du] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],em,en,cO,es.symm.trans hdb2⟩
         ·
           obtain ⟨⟨⟨⟨⟨em,en⟩,cO⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gG,d6] at em;rw [hn1,hp0,hp1,hp2,fw,d7] at en;rw [hn2,hp1,hp2,es,du] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],em,en,cO,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨hp2f,lq⟩,hdb2f⟩,⟨em,en⟩⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gG,d6] at em;rw [hn1,hp0,hp1,hp2,fw,d7] at en;have cO:(!n2||(s ⟨k+1,by omega⟩).2.2)=true:=by simp [lq]
           rw [hn2,hp1,hp2,du] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1,hdb2f];simp,by simp [hdn2],em,en,cO,⟨hp2.symm.trans hp2f,es.symm.trans hdb2f⟩⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨⟨hp2f,lq⟩,hdb2f⟩,hdb1f⟩,⟨em,en⟩⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gG,d6] at em;rw [hn1,hp0,hp1,hp2,fw,d7] at en;have cO:(!n2||(s ⟨k+1,by omega⟩).2.2)=true:=by simp [lq]
           rw [hn2,hp1,hp2,du] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hdb1f];simp,by simp [hdn2],em,en,cO,⟨hp2.symm.trans hp2f,es.symm.trans hdb2f,fw.symm.trans hdb1f⟩⟩
         ·
           obtain ⟨⟨⟨⟨⟨em,en⟩,cO⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gG,d6] at em;rw [hn1,hp0,hp1,hp2,fw,d7] at en;rw [hn2,hp1,hp2,es,du] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],em,en,cO,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨em,en⟩,cO⟩,hdb2f⟩,hdn0⟩,hdn1⟩,hdn2⟩:=hedge;rw [hn0,hp0,hp1,gG,d6] at em;rw [hn1,hp0,hp1,hp2,fw,d7] at en;rw [hn2,hp1,hp2,es,du] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],em,en,cO,es.symm.trans hdb2f⟩
       obtain ⟨hdn0,hdn1,hdn2,em,en,cO,iO⟩:=fx;refine ⟨gG,fw,es,hdn0,hdn1,hdn2,hc0,hL0,hL1,?_,?_⟩
       . intro j hj
         by_cases hjk:j< k
         . exact hprev j hjk
         . have il:j=k:=by omega
           subst il;exact ⟨em,en,cO⟩
       . intro j hj
         by_cases hjk:j< k
         . exact hmdprev j hjk
         . have il:j=k:=by omega
           subst il;exact iO
     . rintro ⟨gG,fw,es,hdn0,hdn1,hdn2,hc0,hL0,hL1,hall,hmdall⟩
       set p0:=(s ⟨k,by omega⟩).1
       set p1:=(s ⟨k,by omega⟩).2.1
       set p2:=(s ⟨k,by omega⟩).2.2
       set fM:=if h:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
       set fI:=if h:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
       set n0:=!(p0==p1||p0==fM)
       set n1:=p1&&!p0&&!fI&&!p2
       set n2:=if hk0:k=0 then reqCL&&!p1
                 else if aa.get ⟨k-1,by omega⟩=.plain then p2&&!p1&&!(s ⟨k-1,by omega⟩).2.2
                 else false
       have jl:=ki hc0;obtain ⟨si,hsi⟩:=iz p0 p1 p2 n0 n1 n2
         (fun h=>by simp [n0,h])
         (fun h=>by simp only [n1,Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.1.2,h.1.1.1,h.2⟩)
         (fun h=>jl.1 h)
       refine ⟨si,?_,?_,?_⟩
       . rw [hsi];dsimp only
         exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc0,hL0,hL1,fun j hj=>hall j (by omega),fun j hj=>hmdall j (by omega)⟩
       . ext <;> [exact gG.symm;exact fw.symm;exact es.symm]
       . unfold dX;rw [hsi,hdi];dsimp only
         obtain ⟨em,en,cO⟩:=hall k (by omega);have iO:=hmdall k (by omega)
         have hok0':(!n0||(db0==p0))=true:=by
           rw [gG];exact (d6 p0 p1 fM _).mpr em
         have hok1':(!n1||(db1==p1))=true:=by
           rw [fw];exact (d7 p0 p1 p2 fI _).mpr en
         have hok2':(!n2||db2)=true:=by
           rw [es];exact jl.2.mpr cO
         cases hmd:aa.get ⟨k,hk⟩ <;> rw [hmd] at hdn2 iO <;>
           simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,es.trans iO⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . have lq:n2=false:=by
             by_contra hn2t;push Not at hn2t
             have ht:=jl.1 (by cases hn:n2 <;> simp_all)
             exact Bool.noConfusion (iO.1.symm.trans ht.2)
           exact ⟨⟨⟨⟨⟨⟨iO.1,lq⟩,es.trans iO.2⟩,⟨hok0',hok1'⟩⟩,hdn0⟩,by rw [hdn1,es.trans iO.2];simp⟩,by simpa using hdn2⟩
         . have lq:n2=false:=by
             by_contra hn2t;push Not at hn2t
             have ht:=jl.1 (by cases hn:n2 <;> simp_all)
             exact Bool.noConfusion (iO.1.symm.trans ht.2)
           exact ⟨⟨⟨⟨⟨⟨⟨iO.1,lq⟩,es.trans iO.2.1⟩,fw.trans iO.2.2⟩,⟨hok0',hok1'⟩⟩,hdn0⟩,by rw [hdn1,fw.trans iO.2.2];simp⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,es.trans iO⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
lemma eZ (bQ c9:Fin 7) (bO cS:Fin 3) (aa:List aJ)
   (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   ae bQ c9 bO cS aa s=true↔e9 bQ c9 bO cS aa s:=by
 unfold ae e9
 set sp:Fin (aa.length+1)->Bool × Bool × Bool:=fun i=>s ⟨i.val,by omega⟩
 set last:=s ⟨aa.length+1,Nat.lt_succ_self _⟩
 rcases hbrL:bT bQ with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hbrR:bT c9 with ⟨pR0,pR1,reqR0,reqR1⟩;rcases hcrL:aE bO with ⟨cL,reqCL⟩;rcases hcrR:aE cS with ⟨cR,reqCR⟩
 have kZ:reqCR=true->cR=true:=by
   intro h;have:=eI cS (by rw [hcrR];exact h);rw [hcrR] at this;exact this
 have mO:reqCL=true->cL=true:=by
   intro h;have:=eI bO (by rw [hcrL];exact h);rw [hcrL] at this;exact this
 dsimp only;constructor
 . intro h
   simp only [Bool.and_eq_true,beq_iff_eq] at h;obtain ⟨hlast2,hmatch⟩:=h
   cases j5:aF bQ bO aa sp aa.length le_rfl with
   | none=>rw [j5] at hmatch;cases hmatch
   | some si=>
     rw [j5] at hmatch;dsimp only at hmatch;rw [et,hbrL,hcrL] at j5;rcases hsi:bD si with ⟨p0,p1,p2,n0,n1,n2⟩;rw [hsi] at j5;dsimp only at j5;obtain ⟨hp0,hp1,hp2,hn0,hn1,hn2,hc0,hL0,hL1,hprev,hmdprev⟩:=j5;unfold eA at hmatch;rw [hsi,hbrR,hcrR] at hmatch;dsimp only at hmatch;simp only [Bool.and_eq_true] at hmatch;obtain ⟨⟨⟨⟨⟨⟨⟨em,en⟩,cO⟩,jS⟩,jm⟩,hR0⟩,hR1⟩,hreqCR⟩:=hmatch;rw [hn0,hp0,hp1,d6] at em;rw [hn1,hp0,hp1,hp2,d7] at en;rw [iA] at jS;rw [iB] at jm;rw [iC] at hR0 hR1;rw [jq _ _ _ _ kZ] at hreqCR;rw [hp0] at jS;rw [hp1] at jm;rw [hp2] at hreqCR;rw [← hlast2] at jm cO;refine ⟨hc0,hlast2,hL0,hL1,hR0,hR1,?_,hreqCR,?_,?_,?_⟩
     ·
       by_cases hm0:aa.length=0
       . rw [hn2,hp1] at cO;simp only [hm0,↓reduceDIte] at cO
         rw [fD] at cO;have h1:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨1,by omega⟩:=Fin.ext (by simp [hm0]);have h0:(⟨aa.length,cj _⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext (by simp [hm0]);simpa [sp,last,h0,h1] using cO
       . exact (hprev 0 (by omega)).2.2
     ·
       intro j;have mv:=j.isLt
       by_cases hj:j.val< aa.length
       . have:=(hprev j.val hj).1
         simp only [sp] at this;have hne:j.val+1≠aa.length+2:=by omega
         have hne':j.val≠aa.length+1:=by omega
         have il:(⟨j.val,by omega⟩:Fin (aa.length+2))=j:=Fin.ext rfl;simpa [hne,hne',il] using this
       . by_cases hjm:j.val=aa.length
         . have il:j=⟨aa.length,cj _⟩:=Fin.ext hjm
           rw [il];have hne:aa.length+1≠aa.length+2:=by omega
           have hne':aa.length≠aa.length+1:=by omega
           simpa [sp,last,hne,hne'] using em
         . have il:j=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega)
           rw [il];have ly:aa.length+1≠0:=by omega
           simpa [sp,last,ly] using jS
     ·
       intro j;have mv:=j.isLt
       by_cases hj:j.val< aa.length
       . have:=(hprev j.val hj).2.1
         simp only [sp] at this;have hne:j.val+1≠aa.length+2:=by omega
         have hne':j.val≠aa.length+1:=by omega
         have il:(⟨j.val,by omega⟩:Fin (aa.length+2))=j:=Fin.ext rfl;simpa [hne,hne',il] using this
       . by_cases hjm:j.val=aa.length
         . have il:j=⟨aa.length,cj _⟩:=Fin.ext hjm
           rw [il];have hne:aa.length+1≠aa.length+2:=by omega
           have hne':aa.length≠aa.length+1:=by omega
           simpa [sp,last,hne,hne'] using en
         . have il:j=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega)
           rw [il];have ly:aa.length+1≠0:=by omega
           simpa [sp,last,ly] using jm
     ·
       intro k;have qj:=k.isLt;unfold bg;have hmk:=hmdprev k.val qj
       cases hmd:aa.get k <;> rw [hmd] at hmk
       ·
         by_cases hk1:k.val+1< aa.length
         . have h2:=(hprev (k.val+1) hk1).2.2
           simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,Nat.add_sub_cancel] at h2;exact h2 hmd
         . have nn:k.val+1=aa.length:=by omega
           have pO:aa.length≠0:=by omega
           rw [hn2,hp1,hp2] at cO;simp only [pO,↓reduceDIte] at cO;have kD:(⟨aa.length-1,by omega⟩:Fin aa.length)=k:=Fin.ext (by dsimp;omega);rw [kD,hmd,if_pos rfl,fh] at cO;have ow:(⟨aa.length,cj _⟩:Fin (aa.length+2))=⟨k.val+1,by omega⟩:=Fin.ext (by dsimp;omega);have oh:(⟨aa.length-1,by omega⟩:Fin (aa.length+2))=⟨k.val,by omega⟩:=Fin.ext (by dsimp;omega);have oo:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨k.val+2,by omega⟩:=Fin.ext (by dsimp;omega);simpa [sp,last,ow,oh,oo] using cO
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
   let fM:=if _:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
   let fI:=if _:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
   let n0:=!(p0==p1||p0==fM)
   let n1:=p1&&!p0&&!fI&&!p2
   let n2:=if hk0:k=0 then reqCL&&!p1
             else if aa.get ⟨k-1,by omega⟩=.plain then p2&&!p1&&!(s ⟨k-1,by omega⟩).2.2
             else false
   have nk:n2=true->p1=false∧p2=true:=by
     dsimp only [n2];split_ifs with hk0 hpl
     . intro h;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
       have hct:=mO h.1;have nx:(⟨k,by omega⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hk0;have qf:p2=(s ⟨0,Nat.zero_lt_succ _⟩).2.2:=congrArg (fun i=>(s i).2.2) nx;exact ⟨h.2,qf.trans (hc0.trans hct)⟩
     . intro h;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.2,h.1.1⟩
     . intro h;cases h
   obtain ⟨si,hsi⟩:=iz p0 p1 p2 n0 n1 n2
     (fun h=>by simp [n0,h])
     (fun h=>by simp only [n1,Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.1.2,h.1.1.1,h.2⟩)
     nk
   have j5:aF bQ bO aa sp aa.length le_rfl=some si:=by
     rw [et,hbrL,hcrL,hsi];dsimp only [p0,p1,p2,fM,fI,n0,n1,n2,k];refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc0,hL0,hL1,?_,?_⟩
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
           have hm:=hmodes ⟨j-1,by omega⟩;unfold bg at hm;rw [hpl] at hm;have h1:(⟨j-1+1,by omega⟩:Fin (aa.length+2))=⟨j,by omega⟩:=Fin.ext (by dsimp;omega);have h2:(⟨j-1+2,by omega⟩:Fin (aa.length+2))=⟨j+1,by omega⟩:=Fin.ext (by dsimp;omega);simpa [sp,h1,h2] using hm
     . intro j hj
       have hm:=hmodes ⟨j,hj⟩;unfold bg at hm
       cases hmd:aa.get ⟨j,hj⟩ <;> rw [hmd] at hm
       . trivial
       . exact hm
       . trivial
       . exact hm
       . exact hm
       . trivial
       . exact hm
   rw [j5];simp only [Bool.and_eq_true,beq_iff_eq];refine ⟨hlast2,?_⟩;unfold eA;rw [hsi,hbrR,hcrR];dsimp only;simp only [Bool.and_eq_true]
   have em:p0=p1∨p0=fM∨p0=last.1:=by
     have:=hrow0 ⟨k,by omega⟩;have hne:k+1≠aa.length+2:=by omega
     have hne':k≠aa.length+1:=by omega
     simpa [p0,p1,fM,last,hne,hne'] using this
   have en:p1=true->p0=true∨fI=true∨last.2.1=true∨p2=true:=by
     have:=hrow1 ⟨k,by omega⟩;have hne:k+1≠aa.length+2:=by omega
     have hne':k≠aa.length+1:=by omega
     simpa [p0,p1,p2,fI,last,hne,hne'] using this
   have jS:last.1=last.2.1∨last.1=p0∨last.1=pR0:=by
     have:=hrow0 ⟨aa.length+1,Nat.lt_succ_self _⟩;have ly:aa.length+1≠0:=by omega
     simpa [p0,last,k,ly] using this
   have jm:last.2.1=true->last.1=true∨p1=true∨pR1=true∨cR=true:=by
     have:=hrow1 ⟨aa.length+1,Nat.lt_succ_self _⟩;have ly:aa.length+1≠0:=by omega
     simpa [p1,last,k,ly,hlast2] using this
   have cO:(!n2||cR)=true:=by
     rw [← hlast2];dsimp only [n2];split_ifs with hk0 hpl
     . rw [fD]
       have nx:(⟨k,by omega⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hk0;have mA:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨1,by omega⟩:=Fin.ext (by simp [k] at hk0;simp [hk0]);simpa [p1,last,nx,mA] using hCL
     . rw [fh]
       have hm:=hmodes ⟨k-1,by omega⟩;unfold bg at hm;rw [hpl] at hm;have mA:(⟨k-1+1,by omega⟩:Fin (aa.length+2))=⟨k,by omega⟩:=Fin.ext (by dsimp;omega);have nb:(⟨k-1+2,by omega⟩:Fin (aa.length+2))=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega);simpa [p1,p2,last,mA,nb] using hm
     . rfl
   exact ⟨⟨⟨⟨⟨⟨⟨(d6 p0 p1 fM last.1).mpr em,(d7 p0 p1 p2 fI last.2.1).mpr en⟩,cO⟩,(iA last.1 last.2.1 p0 pR0).mpr jS⟩,(iB last.1 last.2.1 cR p1 pR1).mpr jm⟩,(iC reqR0 last.1 pR0).mpr hR0⟩,(iC reqR1 last.2.1 pR1).mpr hR1⟩,(jq reqCR cR last.2.1 p2 kZ).mpr hCR⟩
def ah (n:ℕ):Fin 7:=if h:n< 7 then ⟨n,h⟩ else 0
lemma dG {n:ℕ} (hn:n< 7):(ah n).val=n:=by
 simp [ah,hn]
lemma jG (b0 b1 r0 r1:ℕ)
   (hb0:b0≤ 1) (hb1:b1≤ 1) (hr0le:r0≤ 1) (hr1le:r1≤ 1)
   (hr0:r0=1->b0≠b1) (hr1:r1=1->b0=0∧b1=1∧r0=0) :
   bT (ah (cz b0 b1 r0 r1))=(b0==1,b1==1,r0==1,r1==1):=by
 interval_cases b0 <;> interval_cases b1 <;> interval_cases r0 <;> interval_cases r1 <;>
   first | rfl | (exfalso;omega)
def cw (tb:bX) (F:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ):Prop:=∀ (bQ c9:Fin 7) (bO cS:Fin 3) (a0 a1 ec:ℕ),a0+a1+ec≤ 5-ac->ec≤ 3-ac->(ac=3->bO=0∧cS=0)->((((tb.get bQ.val).get c9.val).getA a0 a1).getM bO cS).getC ec=F bQ c9 bO cS a0 a1 ec
def gb (FT FB FL FR:Fin 3->Fin 3->ℕ->ℕ) (tc:ℕ):ℤ:=∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cH i0*cH i1*cH i2*cH i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
       (FT (bd i0) (bd i1) eT:ℤ)*(FB (bd i3) (bd i2) eB:ℤ)*(FL (bf i0) (bf i3) eL:ℤ)*(FR (bf i1) (bf i2) eR:ℤ)
     else 0
def ev (c:cp)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ) (ac:ℕ):ℤ:=∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
     gb
       (fun cl cr ec=>FT (ah c.brTL) (ah c.brTR) cl cr t0 t1 ec)
       (fun cl cr ec=>FB (ah c.brBL) (ah c.brBR) cl cr b1 b0 ec)
       (fun cl cr ec=>FL (ah c.brLT) (ah c.brLB) cl cr l0 l1 ec)
       (fun cl cr ec=>FR (ah c.brRT) (ah c.brRB) cl cr r1 r0 ec)
       (5-(t0+t1+l0+l1+c.cs00+ac))
   else 0
def fQ (m:ℕ) (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ):ℤ:=((bk m 1).map fun c=>(if c.pos then (1:ℤ) else -1)*ev c FT FB FL FR ac).sum
def cK (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ):ℤ:=(aY.map fun m=>fQ m FT FB FL FR ac).sum
lemma d9 (i:Fin 4) (h:bA i=0):bd i=0∧bf i=0:=by
 fin_cases i <;> simp [bA,bd,bf] at h ⊢
lemma jY (m:ℕ) (tbT tbB tbL tbR:bX)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ) (hcE:ac≤ 3)
   (hT:cw tbT FT ac) (hB:cw tbB FB ac)
   (hL:cw tbL FL ac) (hR:cw tbR FR ac) :
   bF m tbT tbB tbL tbR ac=fQ m FT FB FL FR ac:=by
 unfold bF fQ;refine congrArg List.sum (List.map_congr_left fun c hc=>?_)
 congr 1
 have lU:c.cs00=ao m 0 0∧c.dt0p=5+ao m 0 0-ao m 1 0∧c.dt1p=5+ao m 1 0-ao m 2 0∧c.dl0p=5+ao m 0 0-ao m 0 1∧c.dl1p=5+ao m 0 1-ao m 0 2∧c.brTL< 7∧c.brTR< 7∧c.brBL< 7∧c.brBR< 7∧c.brLT< 7∧c.brLB< 7∧c.brRT< 7∧c.brRB< 7:=by
   unfold bk at hc;simp only [List.mem_flatMap,List.mem_map] at hc;rcases hc with ⟨⟨_,_,_⟩,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,rfl⟩;exact ⟨rfl,rfl,rfl,rfl,rfl,ci ..,ci ..,ci ..,ci ..,ci ..,ci ..,ci ..,ci ..⟩
 obtain ⟨hcs00,hdt0,hdt1,hdl0,hdl1,hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩:=lU;have nR:=bi m 0 0;have p8:=bi m 1 0;have qi:=bi m 2 0;have pK:=bi m 0 1;have p9:=bi m 0 2;rw [cF];unfold ev;refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;split_ifs with dN
 . obtain ⟨hle5,htc3,htb0,htb1,hlr0,hlr1,_,_⟩:=dN
   unfold bb gb;refine sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>?_
   congr 1
   refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;split_ifs with heq
   . have h3:ac=3->bd i0=0∧bd i1=0∧bd i3=0∧bd i2=0∧bf i0=0∧bf i3=0∧bf i1=0∧bf i2=0:=fun hc3=>by
       have h0:=d9 i0 (by omega);have h1:=d9 i1 (by omega);have h2:=d9 i2 (by omega);have h3':=d9 i3 (by omega);exact ⟨h0.1,h1.1,h3'.1,h2.1,h0.2,h3'.2,h1.2,h2.2⟩
     have heT:=hT (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) t0 t1 eT
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).1,(h3 hc3).2.1⟩)
     have heB:=hB (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) b1 b0 eB
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.1,(h3 hc3).2.2.2.1⟩)
     have heL:=hL (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) l0 l1 eL
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.2.2.1,(h3 hc3).2.2.2.2.2.1⟩)
     have heR:=hR (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) r1 r0 eR
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.2.2.2.2.1,(h3 hc3).2.2.2.2.2.2.2⟩)
     rw [dG hTL,dG hTR] at heT;rw [dG hBL,dG hBR] at heB;rw [dG hLT,dG hLB] at heL;rw [dG hRT,dG hRB] at heR;rw [heT,heB,heL,heR]
   . rfl
 . rfl
lemma gv (tbT tbB tbL tbR:bX)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ac:ℕ) (hcE:ac≤ 3)
   (hT:cw tbT FT ac) (hB:cw tbB FB ac)
   (hL:cw tbL FL ac) (hR:cw tbR FR ac) :
   eh tbT tbB tbL tbR ac=cK FT FB FL FR ac:=congrArg List.sum (List.map_congr_left fun m _=>jY m tbT tbB tbL tbR FT FB FL FR ac hcE hT hB hL hR)
lemma eX (c11 c01 c10:ℕ) (P Q:Prop) [Decidable P] [Decidable Q]
   (eQ:c11≤ 1) (h01:c01≤ 1) (k5:c10≤ 1) :
   ((if (Nat.beq c11 1&&Nat.beq c01 0&&Nat.beq c10 0)=true then
       [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map
     fun (sg,r1,r2)=>(if sg then (1:ℤ) else -1)*(if (r1=1->P)∧(r2=1->Q) then 1 else 0)).sum=if (c11=1->c01=1∨c10=1∨P∨Q) then 1 else 0:=by
 interval_cases c11 <;> interval_cases c01 <;> interval_cases c10 <;>
   by_cases hP:P <;> by_cases hQ:Q <;> simp [hP,hQ]
lemma eW (bH bV:Bool) (P Q:Prop) [Decidable P] [Decidable Q] :
   (∑ i:Fin 4,if bH=(aE (bd i)).1∧bV=(aE (bf i)).1∧((aE (bd i)).2=true->P)∧((aE (bf i)).2=true->Q)
     then cH i else 0)=if bH=bV∧(bH=true->P∨Q) then 1 else 0:=by
 rw [Fin.sum_univ_four]
 cases bH <;> cases bV <;> by_cases hP:P <;> by_cases hQ:Q <;>
   simp [bd,bf,cH,aE,hP,hQ]
lemma bM {i:Fin 4} {b:Bool} (h:b=(aE (bd i)).1) :
   bA i=b.toNat:=by
 fin_cases i <;> simp [bd,bA,aE] at h ⊢ <;> subst h <;> rfl
lemma cZ {α β:Type} [Fintype β] (l:List α) (f:α->β->ℤ) :
   (l.map fun a=>∑ x:β,f a x).sum=∑ x:β,(l.map fun a=>f a x).sum:=by
 induction l with
 | nil=>simp
 | cons a l ih=>simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]
lemma dR {α:Type} (k:ℤ) (l:List α) (f:α->ℤ) :
   k*(l.map f).sum=(l.map fun x=>k*f x).sum:=by
 rw [dS,List.map_map];rfl
lemma fE {α β γ δ:Type}
   (l1:List α) (l2:List β) (l3:List γ) (l4:List δ)
   (f1:α->ℤ) (f2:β->ℤ) (f3:γ->ℤ) (f4:δ->ℤ) :
   ((l1.flatMap fun a=>l2.flatMap fun b=>l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=(l1.map f1).sum*(l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum:=by
 rw [cq]
 have nW:∀ a,((l2.flatMap fun b=>l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=f1 a*((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum):=fun a=>by
   rw [cq]
   have nv:∀ b,((l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=f2 b*(f1 a*((l3.map f3).sum*(l4.map f4).sum)):=fun b=>by
     rw [cq];have h3:(l3.map fun c=>(l4.map fun d=>f1 a*f2 b*f3 c*f4 d).sum).sum=(l3.map fun c=>(f1 a*f2 b*(l4.map f4).sum)*f3 c).sum:=congrArg List.sum (List.map_congr_left fun c _=>by rw [← dR];ring);rw [h3,← dR];ring
   rw [congrArg List.sum (List.map_congr_left fun b _=>nv b)];have h2':(l2.map fun b=>f2 b*(f1 a*((l3.map f3).sum*(l4.map f4).sum))).sum=(l2.map fun b=>(f1 a*((l3.map f3).sum*(l4.map f4).sum))*f2 b).sum:=congrArg List.sum (List.map_congr_left fun b _=>mul_comm _ _);rw [h2',← dR];ring
 rw [congrArg List.sum (List.map_congr_left fun a _=>nW a)];have h1':(l1.map fun a=>f1 a*((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum)).sum=(l1.map fun a=>((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum)*f1 a).sum:=congrArg List.sum (List.map_congr_left fun a _=>mul_comm _ _);rw [h1',← dR];ring
lemma jU (s1 s2 s3 s4:Bool) :
   (if cV (cV s1 s2) (cV s3 s4)=true then (1:ℤ) else -1)=(if s1 then 1 else -1)*(if s2 then 1 else -1)*(if s3 then 1 else -1)*(if s4 then 1 else -1):=by
 cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> rfl
def aI (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool) (aa:List aJ)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Prop:=(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqR0=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).1=pR0)∧(∀ j:Fin (aa.length+2),
   let fp:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let kV:=if h:j.val+1=aa.length+2 then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fp∨(s j).1=kV)∧(∀ j:Fin (aa.length+2),(s j).2.1=true->
   let fo:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let kW:=if h:j.val+1=aa.length+2 then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fo=true∨kW=true∨(s j).2.2=true)∧(∀ k:Fin aa.length,bg (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
     (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2)
lemma gq (bQ c9:Fin 7) (bO cS:Fin 3) (aa:List aJ)
   (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   e9 bQ c9 bO cS aa s ↔
     let (pL0,pL1,reqL0,reqL1):=bT bQ
     let (pR0,pR1,reqR0,reqR1):=bT c9
     let (cL,reqCL):=aE bO
     let (cR,reqCR):=aE cS
     aI pL0 pL1 reqL0 pR0 pR1 reqR0 aa s∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(reqR1=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=pR1)∧(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.2=cR∧(reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true)∧(reqCR=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=true∨(s ⟨aa.length,cj _⟩).2.2=true):=by
 unfold e9 aI;rcases bT bQ with ⟨pL0,pL1,reqL0,reqL1⟩;rcases bT c9 with ⟨pR0,pR1,reqR0,reqR1⟩;rcases aE bO with ⟨cL,reqCL⟩;rcases aE cS with ⟨cR,reqCR⟩;dsimp only;tauto
def dF (ad:ℕ) (mT mB mL mR:List aJ)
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
 let t0:=am sT;let t1:=aj sT
 let b1:=am sB;let b0:=aj sB
 let l0:=am sL;let l1:=aj sL
 let r1:=am sR;let r0:=aj sR
 let tc:=(sT ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+al mT sT+al mB sB+al mL sL+al mR sR
 aq ad=true∧t0+t1+l0+l1+s00+ac+tc=5∧tc≤ 3-ac∧t0+s00=b0+s10∧t1+s10=b1+s20∧l0+s00=r0+s01∧l1+s01=r1+s02∧aI c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) mT sT∧aI c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) mB sB∧aI c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) mL sL∧aI c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) mR sR∧(c11=true->c01=true∨c10=true∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cj _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cj _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cj _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cj _⟩).2.2=true)
lemma jL (v n1 n2:ℕ) (hv:v≤ 1) (h1:n1≤ 1) (h2:n2≤ 1) :
   ((if (!Nat.beq v n1&&!Nat.beq v n2)=true then 1 else 0)==1)=(!((v==1)==(n1==1))&&!((v==1)==(n2==1))):=by
 interval_cases v <;> interval_cases n1 <;> interval_cases n2 <;> rfl
lemma kM {α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (f:α->ℤ) (g:β->ℤ) (h:γ->ℤ) (k:δ->ℤ) :
   (∑ a,f a)*(∑ b,g b)*(∑ c,h c)*(∑ d,k d)=∑ a,∑ b,∑ c,∑ d,f a*g b*h c*k d:=by
 have h1:(∑ a,f a)*(∑ b,g b)=∑ a,∑ b,f a*g b:=by
   rw [sum_mul];refine sum_congr rfl fun a _=>mul_sum ..
 have h2:(∑ a,∑ b,f a*g b)*(∑ c,h c)=∑ a,∑ b,∑ c,f a*g b*h c:=by
   rw [sum_mul];refine sum_congr rfl fun a _=>?_;rw [sum_mul];refine sum_congr rfl fun b _=>mul_sum ..
 rw [h1,h2,sum_mul];refine sum_congr rfl fun a _=>?_;rw [sum_mul];refine sum_congr rfl fun b _=>?_;rw [sum_mul];refine sum_congr rfl fun c _=>mul_sum ..
lemma fb {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->α->β->γ->δ->ℤ) :
   (∑ i∈A,∑ a,∑ b,∑ c,∑ d,F i a b c d)=∑ a,∑ b,∑ c,∑ d,∑ i∈A,F i a b c d:=by
 rw [sum_comm];refine sum_congr rfl fun a _=>?_;rw [sum_comm];refine sum_congr rfl fun b _=>?_;rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
lemma fc {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->ι->ι->ι->α->β->γ->δ->ℤ) :
   (∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ i3∈A,∑ a,∑ b,∑ c,∑ d,F i0 i1 i2 i3 a b c d)=∑ a,∑ b,∑ c,∑ d,∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d:=by
 trans (∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ a,∑ b,∑ c,∑ d,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>fb A (F i0 i1 i2)
 trans (∑ i0∈A,∑ i1∈A,∑ a,∑ b,∑ c,∑ d,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>fb A (fun i2 a b c d=>∑ i3∈A,F i0 i1 i2 i3 a b c d)
 trans (∑ i0∈A,∑ a,∑ b,∑ c,∑ d,∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>fb A (fun i1 a b c d=>∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 exact fb A (fun i0 a b c d=>∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
lemma ky {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->ι->ι->ι->ι->ι->ι->ι->α->β->γ->δ->ℤ) :
   (∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,∑ a,∑ b,∑ c,∑ d,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)=∑ a,∑ b,∑ c,∑ d,∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d:=by
 trans (∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ a,∑ b,∑ c,∑ d,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)
 . exact sum_congr rfl fun x0 _=>sum_congr rfl fun x1 _=>sum_congr rfl fun x2 _=>sum_congr rfl fun x3 _=>fc A (F x0 x1 x2 x3)
 exact fc A (fun x0 x1 x2 x3 a b c d=>∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)
lemma jK {P0 P1 P2 P3:Prop} [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3] :
   (if P0 then (1:ℤ) else 0)*(if P1 then 1 else 0)*(if P2 then 1 else 0)*(if P3 then 1 else 0)=if P0∧P1∧P2∧P3 then 1 else 0:=by
 by_cases h0:P0 <;> by_cases h1:P1 <;> by_cases h2:P2 <;> by_cases h3:P3 <;>
   simp [h0,h1,h2,h3]
lemma eV (c:cp) (mT mB mL mR:List aJ) (ac:ℕ) :
   ev c (ba mT) (ba mB) (ba mL) (ba mR) ac=∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*(let t0:=am sT;let t1:=aj sT
      let b1:=am sB;let b0:=aj sB
      let l0:=am sL;let l1:=aj sL
      let r1:=am sR;let r0:=aj sR
      if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
        let tc:=5-(t0+t1+l0+l1+c.cs00+ac)
        ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
          then cH i0*cH i1*cH i2*cH i3 else 0
      else 0):=by
 classical
 unfold ev gb ba;have oX:∀ (clT crT clB crB clL bO clR cS:Fin 3) (t0 t1 b0 b1 l0 l1 r0 r1 eT eB eL eR:ℕ),((∑ sT,if ae (ah c.brTL) (ah c.brTR) clT crT mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT then ar mT sT else 0:ℕ):ℤ)*((∑ sB,if ae (ah c.brBL) (ah c.brBR) clB crB mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB then ar mB sB else 0:ℕ):ℤ)*((∑ sL,if ae (ah c.brLT) (ah c.brLB) clL bO mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL then ar mL sL else 0:ℕ):ℤ)*((∑ sR,if ae (ah c.brRT) (ah c.brRB) clR cS mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR then ar mR sR else 0:ℕ):ℤ)=∑ sT,∑ sB,∑ sL,∑ sR,((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*if (ae (ah c.brTL) (ah c.brTR) clT crT mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT)∧(ae (ah c.brBL) (ah c.brBR) clB crB mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB)∧(ae (ah c.brLT) (ah c.brLB) clL bO mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL)∧(ae (ah c.brRT) (ah c.brRB) clR cS mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR)
       then 1 else 0:=by
   intro clT crT clB crB clL bO clR cS t0 t1 b0 b1 l0 l1 r0 r1 eT eB eL eR;simp only [Nat.cast_sum];rw [kM];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
   by_cases h1:ae (ah c.brTL) (ah c.brTR) clT crT mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT <;>
   by_cases h2:ae (ah c.brBL) (ah c.brBR) clB crB mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB <;>
   by_cases h3:ae (ah c.brLT) (ah c.brLB) clL bO mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL <;>
   by_cases h4:ae (ah c.brRT) (ah c.brRB) clR cS mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR <;>
   simp [h1,h2,h3,h4]
 have mP:∀ t0 t1 b0 b1 l0 l1 r0 r1 tc,(∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cH i0*cH i1*cH i2*cH i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
           ((∑ sT,if ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT then ar mT sT else 0:ℕ):ℤ)*((∑ sB,if ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB then ar mB sB else 0:ℕ):ℤ)*((∑ sL,if ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL then ar mL sL else 0:ℕ):ℤ)*((∑ sR,if ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR then ar mR sR else 0:ℕ):ℤ)
         else 0)=∑ sT,∑ sB,∑ sL,∑ sR,((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*(if am sT=t0∧aj sT=t1∧am sB=b1∧aj sB=b0∧am sL=l0∧aj sL=l1∧am sR=r1∧aj sR=r0 then
         ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
           then cH i0*cH i1*cH i2*cH i3 else 0
        else 0):=by
   intro t0 t1 b0 b1 l0 l1 r0 r1 tc;have hi:∀ i0 i1 i2 i3:Fin 4,(cH i0*cH i1*cH i2*cH i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc then
           ((∑ sT,if ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT then ar mT sT else 0:ℕ):ℤ)*((∑ sB,if ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB then ar mB sB else 0:ℕ):ℤ)*((∑ sL,if ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL then ar mL sL else 0:ℕ):ℤ)*((∑ sR,if ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR then ar mR sR else 0:ℕ):ℤ)
         else 0)=∑ sT,∑ sB,∑ sL,∑ sR,((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*if am sT=t0∧aj sT=t1∧am sB=b1∧aj sB=b0∧am sL=l0∧aj sL=l1∧am sR=r1∧aj sR=r0∧bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
         then cH i0*cH i1*cH i2*cH i3 else 0:=by
     intro i0 i1 i2 i3;trans (cH i0*cH i1*cH i2*cH i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),∑ sT,∑ sB,∑ sL,∑ sR,if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc∧(ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT)∧(ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB)∧(ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL)∧(ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR)
           then ((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ) else 0)
     . congr 1
       refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_
       by_cases heq:bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc
       . rw [if_pos heq,oX]
         refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
         by_cases hc4:(ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT)∧(ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB)∧(ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL)∧(ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR)
         . rw [if_pos hc4,mul_one,if_pos ⟨heq,hc4⟩]
         . rw [if_neg hc4,mul_zero,if_neg (by tauto)]
       . rw [if_neg heq];symm
         exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg (by tauto)
     . rw [fc (range (tc+1)),mul_sum]
       refine sum_congr rfl fun sT _=>?_;rw [mul_sum];refine sum_congr rfl fun sB _=>?_;rw [mul_sum];refine sum_congr rfl fun sL _=>?_;rw [mul_sum];refine sum_congr rfl fun sR _=>?_
       by_cases hok:am sT=t0∧aj sT=t1∧am sB=b1∧aj sB=b0∧am sL=l0∧aj sL=l1∧am sR=r1∧aj sR=r0∧bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
       . rw [if_pos hok]
         have op:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc∧(ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT)∧(ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB)∧(ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL)∧(ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR)
               then ((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ) else 0)=((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ):=by
           rw [sum_eq_single (al mT sT)]
           . rw [sum_eq_single (al mB sB)]
             . rw [sum_eq_single (al mL sL)]
               . rw [sum_eq_single (al mR sR)]
                 . rw [if_pos];tauto
                 . intro eR _ hne;rw [if_neg];intro h;exact hne h.2.2.2.2.2.2.2.symm
                 . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
               . intro eL _ hne;refine sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.2.1.2.2.2.symm
               . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
             . intro eB _ hne;refine sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.2.1.2.2.2.symm
             . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
           . intro eT _ hne;refine sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg fun h=>hne h.2.1.2.2.2.symm
           . intro hnr;exfalso;apply hnr;simp only [mem_range];omega
         rw [op];ring
       . rw [if_neg hok,mul_zero]
         have h0:∀ eT eB eL eR,(if bA i0+bA i1+bA i2+bA i3+eT+eB+eL+eR=tc∧(ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧am sT=t0∧aj sT=t1∧al mT sT=eT)∧(ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧am sB=b1∧aj sB=b0∧al mB sB=eB)∧(ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧am sL=l0∧aj sL=l1∧al mL sL=eL)∧(ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true∧am sR=r1∧aj sR=r0∧al mR sR=eR)
              then ((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ) else 0)=0:=by
           intro eT eB eL eR;rw [if_neg];intro h;apply hok;rcases h with ⟨heq,⟨rT,aT0,aT1,eT'⟩,⟨rB,aB0,aB1,eB'⟩,⟨rL,aL0,aL1,eL'⟩,⟨rR,aR0,aR1,eR'⟩⟩;subst eT' eB' eL' eR';exact ⟨aT0,aT1,aB0,aB1,aL0,aL1,aR0,aR1,heq,rT,rB,rL,rR⟩
         rw [sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>h0 eT eB eL eR,mul_zero]
   trans (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,∑ sT,∑ sB,∑ sL,∑ sR,((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*if am sT=t0∧aj sT=t1∧am sB=b1∧aj sB=b0∧am sL=l0∧aj sL=l1∧am sR=r1∧aj sR=r0∧bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
         then cH i0*cH i1*cH i2*cH i3 else 0)
   . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>hi i0 i1 i2 i3
   rw [fc (univ:Finset (Fin 4))];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
   by_cases hpa:am sT=t0∧aj sT=t1∧am sB=b1∧aj sB=b0∧am sL=l0∧aj sL=l1∧am sR=r1∧aj sR=r0
   . rw [if_pos hpa,mul_sum]
     refine sum_congr rfl fun i0 _=>?_;rw [mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i2 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_;simp [hpa]
   . rw [if_neg hpa,mul_zero]
     refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_;rw [if_neg (by tauto),mul_zero]
 let G8:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->(Fin (mT.length+2)->Bool × Bool × Bool)->(Fin (mB.length+2)->Bool × Bool × Bool)->(Fin (mL.length+2)->Bool × Bool × Bool)->(Fin (mR.length+2)->Bool × Bool × Bool)->ℤ:=fun t0 t1 b0 b1 l0 l1 r0 r1 sT sB sL sR=>if (t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5)∧(am sT=t0∧aj sT=t1∧am sB=b1∧aj sB=b0∧am sL=l0∧aj sL=l1∧am sR=r1∧aj sR=r0) then
       ((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=5-(t0+t1+l0+l1+c.cs00+ac)∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
         then cH i0*cH i1*cH i2*cH i3 else 0
     else 0
 trans (∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,∑ sT,∑ sB,∑ sL,∑ sR,G8 t0 t1 b0 b1 l0 l1 r0 r1 sT sB sL sR)
 . refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_
   by_cases h1:t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
   . rw [if_pos h1,mP]
     refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_;dsimp only [G8]
     by_cases h2:am sT=t0∧aj sT=t1∧am sB=b1∧aj sB=b0∧am sL=l0∧aj sL=l1∧am sR=r1∧aj sR=r0
     . rw [if_pos h2,if_pos ⟨h1,h2⟩]
     . rw [if_neg h2,mul_zero,if_neg (by tauto)]
   . rw [if_neg h1];symm
     exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg (by tauto)
 rw [ky (range 6) G8];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_;dsimp only [G8]
 by_cases hok:am sT< 6∧aj sT< 6∧aj sB< 6∧am sB< 6∧am sL< 6∧aj sL< 6∧aj sR< 6∧am sR< 6∧am sT+aj sT+am sL+aj sL+c.cs00+ac≤ 5∧5-(am sT+aj sT+am sL+aj sL+c.cs00+ac)≤ 3-ac∧am sT+c.dt0p=aj sB+5∧aj sT+c.dt1p=am sB+5∧am sL+c.dl0p=aj sR+5∧aj sL+c.dl1p=am sR+5∧aj sB+am sB≤ 5∧aj sR+am sR≤ 5
 . rw [if_pos hok]
   rw [sum_eq_single (am sT)]
   . rw [sum_eq_single (aj sT)]
     . rw [sum_eq_single (aj sB)]
       . rw [sum_eq_single (am sB)]
         . rw [sum_eq_single (am sL)]
           . rw [sum_eq_single (aj sL)]
             . rw [sum_eq_single (aj sR)]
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
def dL (mT mB mL mR:List aJ)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool):ℕ:=(sT ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+al mT sT+al mB sB+al mL sL+al mR sR
open scoped Classical in
lemma hU (mT mB mL mR:List aJ)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool)
   (brTL brTR brBL brBR brLT brLB brRT brRB:Fin 7) (tc:ℕ) :
   (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧ae brTL brTR (bd i0) (bd i1) mT sT=true∧ae brBL brBR (bd i3) (bd i2) mB sB=true∧ae brLT brLB (bf i0) (bf i3) mL sL=true∧ae brRT brRB (bf i1) (bf i2) mR sR=true
     then cH i0*cH i1*cH i2*cH i3 else 0)=(let (pTL0,pTL1,lR,rTL1):=bT brTL
    let (pTR0,pTR1,lP,rTR1):=bT brTR
    let (pBL0,pBL1,lX,rBL1):=bT brBL
    let (pBR0,pBR1,lT,rBR1):=bT brBR
    let (pLT0,pLT1,lQ,rLT1):=bT brLT
    let (pLB0,pLB1,lO,rLB1):=bT brLB
    let (pRT0,pRT1,lV,rRT1):=bT brRT
    let (pRB0,pRB1,l6,rRB1):=bT brRB
    if dL mT mB mL mR sT sB sL sR=tc∧aI pTL0 pTL1 lR pTR0 pTR1 lP mT sT∧aI pBL0 pBL1 lX pBR0 pBR1 lT mB sB∧aI pLT0 pLT1 lQ pLB0 pLB1 lO mL sL∧aI pRT0 pRT1 lV pRB0 pRB1 l6 mR sR∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cj _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cj _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cj _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cj _⟩).2.2=true)
    then 1 else 0):=by
 simp_rw [eZ,gq]
 rcases bT brTL with ⟨pTL0,pTL1,lR,rTL1⟩;rcases bT brTR with ⟨pTR0,pTR1,lP,rTR1⟩;rcases bT brBL with ⟨pBL0,pBL1,lX,rBL1⟩;rcases bT brBR with ⟨pBR0,pBR1,lT,rBR1⟩;rcases bT brLT with ⟨pLT0,pLT1,lQ,rLT1⟩;rcases bT brLB with ⟨pLB0,pLB1,lO,rLB1⟩;rcases bT brRT with ⟨pRT0,pRT1,lV,rRT1⟩;rcases bT brRB with ⟨pRB0,pRB1,l6,rRB1⟩;dsimp only
 by_cases dO:dL mT mB mL mR sT sB sL sR=tc∧aI pTL0 pTL1 lR pTR0 pTR1 lP mT sT∧aI pBL0 pBL1 lX pBR0 pBR1 lT mB sB∧aI pLT0 pLT1 lQ pLB0 pLB1 lO mL sL∧aI pRT0 pRT1 lV pRB0 pRB1 l6 mR sR∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)
 . obtain ⟨htc,hmT,hmB,hmL,hmR,hrTL,hrTR,hrBL,hrBR,hrLT,hrLB,hrRT,hrRB⟩:=dO
   have pw:∀ i0 i1 i2 i3:Fin 4,(if bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧(aI pTL0 pTL1 lR pTR0 pTR1 lP mT sT∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bd i0)).1∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bd i1)).1∧((aE (bd i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aE (bd i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cj _⟩).2.2=true))∧(aI pBL0 pBL1 lX pBR0 pBR1 lT mB sB∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bd i3)).1∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bd i2)).1∧((aE (bd i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aE (bd i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cj _⟩).2.2=true))∧(aI pLT0 pLT1 lQ pLB0 pLB1 lO mL sL∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bf i0)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bf i3)).1∧((aE (bf i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((aE (bf i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cj _⟩).2.2=true))∧(aI pRT0 pRT1 lV pRB0 pRB1 l6 mR sR∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bf i1)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bf i2)).1∧((aE (bf i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((aE (bf i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cj _⟩).2.2=true))
       then cH i0*cH i1*cH i2*cH i3 else 0)=(if (sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bd i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bf i0)).1∧((aE (bd i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aE (bf i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)
        then cH i0 else 0)*(if (sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bd i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bf i1)).1∧((aE (bd i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cj _⟩).2.2=true)∧((aE (bf i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)
        then cH i1 else 0)*(if (sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bd i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bf i2)).1∧((aE (bd i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cj _⟩).2.2=true)∧((aE (bf i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cj _⟩).2.2=true)
        then cH i2 else 0)*(if (sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bd i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bf i3)).1∧((aE (bd i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aE (bf i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cj _⟩).2.2=true)
        then cH i3 else 0):=by
     intro i0 i1 i2 i3
     by_cases h0:(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bd i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bf i0)).1∧((aE (bd i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aE (bf i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true) <;>
     by_cases h1:(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bd i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bf i1)).1∧((aE (bd i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cj _⟩).2.2=true)∧((aE (bf i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true) <;>
     by_cases h2:(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bd i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bf i2)).1∧((aE (bd i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cj _⟩).2.2=true)∧((aE (bf i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cj _⟩).2.2=true) <;>
     by_cases h3:(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bd i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bf i3)).1∧((aE (bd i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aE (bf i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cj _⟩).2.2=true)
     . have hd0:=bM h0.1;have hd1:=bM h1.1
       have hd2:=bM h2.1;have hd3:=bM h3.1;rw [if_pos h0,if_pos h1,if_pos h2,if_pos h3,if_pos];refine ⟨?_,?_,?_,?_,?_⟩
       . rw [hd0,hd1,hd2,hd3];exact htc
       . exact ⟨hmT,hrTL,hrTR,h0.1,h1.1,h0.2.2.1,h1.2.2.1⟩
       . exact ⟨hmB,hrBL,hrBR,h3.1,h2.1,h3.2.2.1,h2.2.2.1⟩
       . exact ⟨hmL,hrLT,hrLB,h0.2.1,h3.2.1,h0.2.2.2,h3.2.2.2⟩
       . exact ⟨hmR,hrRT,hrRB,h1.2.1,h2.2.1,h1.2.2.2,h2.2.2.2⟩
     all_goals
       simp only [h0,h1,h2,h3,↓reduceIte,mul_zero,zero_mul];rw [if_neg];rintro ⟨_,⟨_,_,_,aT0,aT1,bT0,bT1⟩,⟨_,_,_,aB0,aB1,bB0,bB1⟩,⟨_,_,_,aL0,aL1,bL0,bL1⟩,⟨_,_,_,aR0,aR1,bR0,bR1⟩⟩
       first | exact h0 ⟨aT0,aL0,bT0,bL0⟩ | exact h1 ⟨aT1,aR0,bT1,bR0⟩ | exact h2 ⟨aB1,aR1,bB1,bR1⟩ | exact h3 ⟨aB0,aL1,bB0,bL1⟩
   trans (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,(if (sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bd i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bf i0)).1∧((aE (bd i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aE (bf i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)
        then cH i0 else 0)*(if (sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bd i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bf i1)).1∧((aE (bd i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cj _⟩).2.2=true)∧((aE (bf i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)
        then cH i1 else 0)*(if (sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bd i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bf i2)).1∧((aE (bd i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cj _⟩).2.2=true)∧((aE (bf i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cj _⟩).2.2=true)
        then cH i2 else 0)*(if (sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aE (bd i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aE (bf i3)).1∧((aE (bd i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aE (bf i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cj _⟩).2.2=true)
        then cH i3 else 0))
   . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>pw i0 i1 i2 i3
   rw [← kM,eW,eW,eW,eW,jK];refine if_congr ?_ rfl rfl;exact ⟨fun ⟨a,b,c,d⟩=>⟨htc,hmT,hmB,hmL,hmR,hrTL,hrTR,hrBL,hrBR,hrLT,hrLB,hrRT,hrRB,a.1,fun h=>by simpa only [or_assoc] using a.2 h,b.1,fun h=>by simpa only [or_assoc] using b.2 h,c.1,fun h=>by simpa only [or_assoc] using c.2 h,d.1,fun h=>by simpa only [or_assoc] using d.2 h⟩,fun ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a1,a2,b1,b2,c1,c2,d1,d2⟩=>⟨⟨a1,fun h=>by simpa only [or_assoc] using a2 h⟩,⟨b1,fun h=>by simpa only [or_assoc] using b2 h⟩,⟨c1,fun h=>by simpa only [or_assoc] using c2 h⟩,⟨d1,fun h=>by simpa only [or_assoc] using d2 h⟩⟩⟩
 . rw [if_neg (by
     rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,_⟩;exact dO ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩)]
   refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_;rw [if_neg];rintro ⟨eK,⟨mT',rTL',rTR',cT0,cT1,_⟩,⟨mB',rBL',rBR',cB0,cB1,_⟩,⟨mL',rLT',rLB',_⟩,⟨mR',rRT',rRB',_⟩⟩;apply dO;have hd0:=bM cT0;have hd1:=bM cT1;have hd2:=bM cB1;have hd3:=bM cB0;have htc:dL mT mB mL mR sT sB sL sR=tc:=by unfold dL;rw [← hd0,← hd1,← hd2,← hd3];exact eK
   exact ⟨htc,mT',mB',mL',mR',rTL',rTR',rBL',rBR',rLT',rLB',rRT',rRB'⟩
open scoped Classical in
lemma fF (ad:ℕ) (gH:aq ad=true)
   (mT mB mL mR:List aJ) (ac:ℕ) :
   fQ ad (ba mT) (ba mB) (ba mL) (ba mR) ac=∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,if dF ad mT mB mL mR sT sB sL sR ac then
         ((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)
       else 0:=by
 have cG:(ab ad 0 0=ab ad 0 1∨ab ad 0 0=ab ad 1 0)∧(ab ad 0 3=ab ad 0 2∨ab ad 0 3=ab ad 1 3)∧(ab ad 3 0=ab ad 3 1∨ab ad 3 0=ab ad 2 0)∧(ab ad 3 3=ab ad 3 2∨ab ad 3 3=ab ad 2 3):=by
   unfold aq at gH;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at gH;exact ⟨gH.1.1.1.1.1.1.1.1,gH.1.1.1.1.1.1.1.2,gH.1.1.1.1.1.1.2,gH.1.1.1.1.1.2⟩
 unfold fQ;trans ((bk ad 1).map fun c=>∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,(if c.pos then (1:ℤ) else -1)*(((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*(let t0:=am sT;let t1:=aj sT
        let b1:=am sB;let b0:=aj sB
        let l0:=am sL;let l1:=aj sL
        let r1:=am sR;let r0:=aj sR
        if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
          let tc:=5-(t0+t1+l0+l1+c.cs00+ac)
          ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
            then cH i0*cH i1*cH i2*cH i3 else 0
        else 0))).sum
 . refine congrArg List.sum (List.map_congr_left fun c _=>?_)
   rw [eV,mul_sum];refine sum_congr rfl fun sT _=>?_;rw [mul_sum];refine sum_congr rfl fun sB _=>?_;rw [mul_sum];refine sum_congr rfl fun sL _=>?_;rw [mul_sum]
 rw [cZ];refine sum_congr rfl fun sT _=>?_;rw [cZ];refine sum_congr rfl fun sB _=>?_;rw [cZ];refine sum_congr rfl fun sL _=>?_;rw [cZ];refine sum_congr rfl fun sR _=>?_;have nR:=bi ad 0 0;have p8:=bi ad 1 0;have qi:=bi ad 2 0;have pK:=bi ad 0 1;have p9:=bi ad 0 2
 have nd:∀ (F:cp->ℤ),((bk ad 1).map fun c=>(if c.pos then (1:ℤ) else -1)*(((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*F c)).sum=((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)*((bk ad 1).map fun c=>(if c.pos then (1:ℤ) else -1)*F c).sum:=fun F=>by
   rw [dS,List.map_map];refine congrArg List.sum (List.map_congr_left fun c _=>?_);dsimp only [Function.comp_def];ring
 rw [nd]
 suffices hie:((bk ad 1).map fun c=>(if c.pos then (1:ℤ) else -1)*(let t0:=am sT;let t1:=aj sT
      let b1:=am sB;let b0:=aj sB
      let l0:=am sL;let l1:=aj sL
      let r1:=am sR;let r0:=aj sR
      if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
        let tc:=5-(t0+t1+l0+l1+c.cs00+ac)
        ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=tc∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
          then cH i0*cH i1*cH i2*cH i3 else 0
      else 0)).sum=if dF ad mT mB mL mR sT sB sL sR ac then 1 else 0 by
   rw [hie];split_ifs <;> ring
 set t0:=am sT;set t1:=aj sT
 set b1:=am sB;set b0:=aj sB
 set l0:=am sL;set l1:=aj sL
 set r1:=am sR;set r0:=aj sR
 let tcVal:=dL mT mB mL mR sT sB sL sR
 have mJ:(t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+ao ad 0 0+ac≤ 5∧5-(t0+t1+l0+l1+ao ad 0 0+ac)≤ 3-ac∧t0+(Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 1 0))=b0+5∧t1+(Nat.sub (Nat.add 5 (ao ad 1 0)) (ao ad 2 0))=b1+5∧l0+(Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 0 1))=r0+5∧l1+(Nat.sub (Nat.add 5 (ao ad 0 1)) (ao ad 0 2))=r1+5∧b0+b1≤ 5∧r0+r1≤ 5)↔(t0+t1+l0+l1+ao ad 0 0+ac≤ 5∧5-(t0+t1+l0+l1+ao ad 0 0+ac)≤ 3-ac∧t0+ao ad 0 0=b0+ao ad 1 0∧t1+ao ad 1 0=b1+ao ad 2 0∧l0+ao ad 0 0=r0+ao ad 0 1∧l1+ao ad 0 1=r1+ao ad 0 2):=by
   simp only [aC,bm];omega
 unfold bk;dsimp only;simp only [List.map_flatMap,List.map_map,Function.comp_def];have aS:∀ r c,ab ad r c≤ 1:=fun r c=>cW ad r c;have gJ:∀ (c11 c01 c10:ℕ) (x:Bool × ℕ × ℕ),(c00_ok:c01=c10∨True)->x∈(if (Nat.beq c11 1&&Nat.beq c01 0&&Nat.beq c10 0)=true then
       [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)])->x.2.1≤ 1∧x.2.2≤ 1∧(x.2.1=1->c11=1∧c01=0∧c10=0)∧(x.2.2=1->c11=1∧c01=0∧c10=0):=by
   intro c11 c01 c10 ⟨sg,r1,r2⟩ _ hx;split_ifs at hx with h
   . simp only [Bool.and_eq_true,Nat.beq_eq] at h
     simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hx;rcases hx with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp [h.1.1,h.1.2,h.2]
   . simp only [List.mem_singleton,Prod.mk.injEq] at hx
     rcases hx with ⟨_,rfl,rfl⟩;simp
 have dg:∀ (c00 c01 c10 c11 r1:ℕ),c00≤ 1->c01≤ 1->c10≤ 1->c11≤ 1->r1≤ 1->(c00=c01∨c00=c10)->(r1=1->c11=1∧c01=0∧c10=0)->bT (ah (cz c01 c11 (if (!Nat.beq c01 c00&&!Nat.beq c01 c11)=true then 1 else 0) r1))=(c01==1,c11==1,!((c01==1)==(c00==1))&&!((c01==1)==(c11==1)),r1==1):=by
   intro c00 c01 c10 c11 r1 h00 h01 k5 eQ hr1 oQ hr1_imp;rw [jG c01 c11 _ r1 h01 eQ (by split_ifs <;> omega) hr1
     (fun h=>by split_ifs at h with hn;exact fun heq=>by simp [heq] at hn)
     (fun h=>by
       obtain ⟨h1,h2,h3⟩:=hr1_imp h;refine ⟨h2,h1,?_⟩;have hc00':c00=0:=by omega
       simp [h1,h2,hc00'])]
   rw [jL c01 c00 c11 h01 h00 eQ]
 have k3:=hU mT mB mL mR sT sB sL sR
 set c00:=ab ad 0 0==1;set c01:=ab ad 0 1==1
 set c02:=ab ad 0 2==1;set c03:=ab ad 0 3==1
 set c10:=ab ad 1 0==1;set c11:=ab ad 1 1==1
 set c12:=ab ad 1 2==1;set c13:=ab ad 1 3==1
 set c20:=ab ad 2 0==1;set c21:=ab ad 2 1==1
 set c22:=ab ad 2 2==1;set c23:=ab ad 2 3==1
 set c30:=ab ad 3 0==1;set c31:=ab ad 3 1==1
 set c32:=ab ad 3 2==1;set c33:=ab ad 3 3==1
 set Pbase:Prop:=t0+t1+l0+l1+ao ad 0 0+ac+dL mT mB mL mR sT sB sL sR=5∧dL mT mB mL mR sT sB sL sR≤ 3-ac∧t0+ao ad 0 0=b0+ao ad 1 0∧t1+ao ad 1 0=b1+ao ad 2 0∧l0+ao ad 0 0=r0+ao ad 0 1∧l1+ao ad 0 1=r1+ao ad 0 2∧aI c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) mT sT∧aI c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) mB sB∧aI c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) mL sL∧aI c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) mR sR∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cj _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cj _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cj _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cj _⟩).2.2=true)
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
        let c:cp:=⟨cV (cV s1 s2) (cV s3 s4),1,ao ad 0 0,Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 1 0),Nat.sub (Nat.add 5 (ao ad 1 0)) (ao ad 2 0),Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 0 1),Nat.sub (Nat.add 5 (ao ad 0 1)) (ao ad 0 2),cz (ab ad 0 1) (ab ad 1 1) (if (!Nat.beq (ab ad 0 1) (ab ad 0 0)&&!Nat.beq (ab ad 0 1) (ab ad 1 1))=true then 1 else 0) tL1,cz (ab ad 0 2) (ab ad 1 2) (if (!Nat.beq (ab ad 0 2) (ab ad 0 3)&&!Nat.beq (ab ad 0 2) (ab ad 1 2))=true then 1 else 0) tR1,cz (ab ad 3 1) (ab ad 2 1) (if (!Nat.beq (ab ad 3 1) (ab ad 3 0)&&!Nat.beq (ab ad 3 1) (ab ad 2 1))=true then 1 else 0) bL1,cz (ab ad 3 2) (ab ad 2 2) (if (!Nat.beq (ab ad 3 2) (ab ad 3 3)&&!Nat.beq (ab ad 3 2) (ab ad 2 2))=true then 1 else 0) bR1,cz (ab ad 1 0) (ab ad 1 1) (if (!Nat.beq (ab ad 1 0) (ab ad 0 0)&&!Nat.beq (ab ad 1 0) (ab ad 1 1))=true then 1 else 0) lT1,cz (ab ad 2 0) (ab ad 2 1) (if (!Nat.beq (ab ad 2 0) (ab ad 3 0)&&!Nat.beq (ab ad 2 0) (ab ad 2 1))=true then 1 else 0) lB1,cz (ab ad 1 3) (ab ad 1 2) (if (!Nat.beq (ab ad 1 3) (ab ad 0 3)&&!Nat.beq (ab ad 1 3) (ab ad 1 2))=true then 1 else 0) rT1,cz (ab ad 2 3) (ab ad 2 2) (if (!Nat.beq (ab ad 2 3) (ab ad 3 3)&&!Nat.beq (ab ad 2 3) (ab ad 2 2))=true then 1 else 0) rB1⟩
        (if c.pos then (1:ℤ) else -1)*if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ac≤ 5∧5-(t0+t1+l0+l1+c.cs00+ac)≤ 3-ac∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
          ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bA i0+bA i1+bA i2+bA i3+al mT sT+al mB sB+al mL sL+al mR sR=5-(t0+t1+l0+l1+c.cs00+ac)∧ae (ah c.brTL) (ah c.brTR) (bd i0) (bd i1) mT sT=true∧ae (ah c.brBL) (ah c.brBR) (bd i3) (bd i2) mB sB=true∧ae (ah c.brLT) (ah c.brLB) (bf i0) (bf i3) mL sL=true∧ae (ah c.brRT) (ah c.brRB) (bf i1) (bf i2) mR sR=true
            then cH i0*cH i1*cH i2*cH i3 else 0
        else 0
 rw [show _=(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>Fterm x1 x2 x3 x4).sum from rfl]
 by_cases hPb:Pbase
 . have mN:∀ x1∈oTL,∀ x2∈oTR,∀ x3∈oBL,∀ x4∈oBR,Fterm x1 x2 x3 x4=((if x1.1 then (1:ℤ) else -1)*if (x1.2.1=1->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x1.2.2=1->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x2.1 then (1:ℤ) else -1)*if (x2.2.1=1->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x2.2.2=1->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x3.1 then (1:ℤ) else -1)*if (x3.2.1=1->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x3.2.2=1->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)*((if x4.1 then (1:ℤ) else -1)*if (x4.2.1=1->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x4.2.2=1->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0):=by
     rintro ⟨s1,tL1,lT1⟩ hx1 ⟨s2,tR1,rT1⟩ hx2 ⟨s3,bL1,lB1⟩ hx3 ⟨s4,bR1,rB1⟩ hx4;have h1:=gJ (ab ad 1 1) (ab ad 0 1) (ab ad 1 0) _ (Or.inr trivial) hx1;have h2:=gJ (ab ad 1 2) (ab ad 0 2) (ab ad 1 3) _ (Or.inr trivial) hx2;have h3:=gJ (ab ad 2 1) (ab ad 3 1) (ab ad 2 0) _ (Or.inr trivial) hx3;have h4:=gJ (ab ad 2 2) (ab ad 3 2) (ab ad 2 3) _ (Or.inr trivial) hx4;dsimp only [Fterm];rw [if_pos (mJ.mpr ⟨by omega,by omega,hPb.2.2.1,hPb.2.2.2.1,hPb.2.2.2.2.1,hPb.2.2.2.2.2.1⟩)];rw [k3];rw [dg _ _ _ _ tL1 (aS 0 0) (aS 0 1) (aS 1 0) (aS 1 1) h1.1 cG.1 h1.2.2.1];rw [dg _ _ _ _ tR1 (aS 0 3) (aS 0 2) (aS 1 3) (aS 1 2) h2.1 cG.2.1 h2.2.2.1];rw [dg _ _ _ _ bL1 (aS 3 0) (aS 3 1) (aS 2 0) (aS 2 1) h3.1 cG.2.2.1 h3.2.2.1];rw [dg _ _ _ _ bR1 (aS 3 3) (aS 3 2) (aS 2 3) (aS 2 2) h4.1 cG.2.2.2 h4.2.2.1];rw [dg _ _ _ _ lT1 (aS 0 0) (aS 1 0) (aS 0 1) (aS 1 1) h1.2.1 cG.1.symm
       (fun h=>let ⟨a,b,c⟩:=h1.2.2.2 h;⟨a,c,b⟩)]
     rw [dg _ _ _ _ lB1 (aS 3 0) (aS 2 0) (aS 3 1) (aS 2 1) h3.2.1 cG.2.2.1.symm
       (fun h=>let ⟨a,b,c⟩:=h3.2.2.2 h;⟨a,c,b⟩)]
     rw [dg _ _ _ _ rT1 (aS 0 3) (aS 1 3) (aS 0 2) (aS 1 2) h2.2.1 cG.2.1.symm
       (fun h=>let ⟨a,b,c⟩:=h2.2.2.2 h;⟨a,c,b⟩)]
     rw [dg _ _ _ _ rB1 (aS 3 3) (aS 2 3) (aS 3 2) (aS 2 2) h4.2.1 cG.2.2.2.symm
       (fun h=>let ⟨a,b,c⟩:=h4.2.2.2 h;⟨a,c,b⟩)]
     dsimp only;rw [jU s1 s2 s3 s4]
     have eQ:(tL1==1)=true->(ab ad 1 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h1.2.2.1 h).1]
     have eC:(tR1==1)=true->(ab ad 1 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h2.2.2.1 h).1]
     have kG:(bL1==1)=true->(ab ad 2 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h3.2.2.1 h).1]
     have jJ:(bR1==1)=true->(ab ad 2 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h4.2.2.1 h).1]
     have h11':(lT1==1)=true->(ab ad 1 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h1.2.2.2 h).1]
     have h21':(lB1==1)=true->(ab ad 2 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h3.2.2.2 h).1]
     have h12':(rT1==1)=true->(ab ad 1 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h2.2.2.2 h).1]
     have h22':(rB1==1)=true->(ab ad 2 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h4.2.2.2 h).1]
     have lw:∀ (a1 a2 a3 a4 b1 b2 b3 b4:ℤ),(a1*b1)*(a2*b2)*(a3*b3)*(a4*b4)=(a1*a2*a3*a4)*(b1*b2*b3*b4):=by
       intros;ring
     rw [lw,jK]
     congr 1
     refine if_congr ?_ rfl rfl;constructor
     . rintro ⟨_,_,_,_,_,rTL,rTR,rBL,rBR,rLT,rLB,rRT,rRB,_⟩
       exact ⟨⟨fun e=>by have:=rTL (beq_iff_eq.mpr e);rwa [eQ (beq_iff_eq.mpr e)] at this,fun e=>by have:=rLT (beq_iff_eq.mpr e);rwa [h11' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rTR (beq_iff_eq.mpr e);rwa [eC (beq_iff_eq.mpr e)] at this,fun e=>by have:=rRT (beq_iff_eq.mpr e);rwa [h12' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rBL (beq_iff_eq.mpr e);rwa [kG (beq_iff_eq.mpr e)] at this,fun e=>by have:=rLB (beq_iff_eq.mpr e);rwa [h21' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rBR (beq_iff_eq.mpr e);rwa [jJ (beq_iff_eq.mpr e)] at this,fun e=>by have:=rRB (beq_iff_eq.mpr e);rwa [h22' (beq_iff_eq.mpr e)] at this⟩⟩
     . rintro ⟨hq1,hq2,hq3,hq4⟩
       exact ⟨by omega,hPb.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.2.1,fun h=>by rw [eQ h];exact hq1.1 (beq_iff_eq.mp h),fun h=>by rw [eC h];exact hq2.1 (beq_iff_eq.mp h),fun h=>by rw [kG h];exact hq3.1 (beq_iff_eq.mp h),fun h=>by rw [jJ h];exact hq4.1 (beq_iff_eq.mp h),fun h=>by rw [h11' h];exact hq1.2 (beq_iff_eq.mp h),fun h=>by rw [h21' h];exact hq3.2 (beq_iff_eq.mp h),fun h=>by rw [h12' h];exact hq2.2 (beq_iff_eq.mp h),fun h=>by rw [h22' h];exact hq4.2 (beq_iff_eq.mp h),hPb.2.2.2.2.2.2.2.2.2.2⟩
   have o3:(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>Fterm x1 x2 x3 x4)=(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>((if x1.1 then (1:ℤ) else -1)*if (x1.2.1=1->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x1.2.2=1->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x2.1 then (1:ℤ) else -1)*if (x2.2.1=1->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x2.2.2=1->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x3.1 then (1:ℤ) else -1)*if (x3.2.1=1->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x3.2.2=1->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)*((if x4.1 then (1:ℤ) else -1)*if (x4.2.1=1->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x4.2.2=1->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)):=by
     refine List.flatMap_congr fun x1 hx1=>List.flatMap_congr fun x2 hx2=>List.flatMap_congr fun x3 hx3=>List.map_congr_left fun x4 hx4=>mN x1 hx1 x2 hx2 x3 hx3 x4 hx4
   rw [o3,fE];rw [eX _ _ _ _ _ (aS 1 1) (aS 0 1) (aS 1 0)];rw [eX _ _ _ _ _ (aS 1 2) (aS 0 2) (aS 1 3)];rw [eX _ _ _ _ _ (aS 2 1) (aS 3 1) (aS 2 0)];rw [eX _ _ _ _ _ (aS 2 2) (aS 3 2) (aS 2 3)]
   have he1:(ab ad 1 1=1->ab ad 0 1=1∨ab ad 1 0=1∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true)↔(c11=true->c01=true∨c10=true∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true):=by
     simp [c11,c01,c10,beq_iff_eq]
   have he2:(ab ad 1 2=1->ab ad 0 2=1∨ab ad 1 3=1∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true)↔(c12=true->c02=true∨c13=true∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true):=by
     simp [c12,c02,c13,beq_iff_eq]
   have he3:(ab ad 2 1=1->ab ad 3 1=1∨ab ad 2 0=1∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true)↔(c21=true->c31=true∨c20=true∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true):=by
     simp [c21,c31,c20,beq_iff_eq]
   have he4:(ab ad 2 2=1->ab ad 3 2=1∨ab ad 2 3=1∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true)↔(c22=true->c32=true∨c23=true∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true):=by
     simp [c22,c32,c23,beq_iff_eq]
   simp only [he1,he2,he3,he4];unfold dF;simp only [gH,true_and];rw [jK];refine if_congr ?_ rfl rfl;exact ⟨fun ⟨h1,h2,h3,h4⟩=>⟨hPb.1,hPb.2.1,hPb.2.2.1,hPb.2.2.2.1,hPb.2.2.2.2.1,hPb.2.2.2.2.2.1,hPb.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.2.1,h1,h2,h3,h4,hPb.2.2.2.2.2.2.2.2.2.2⟩,fun ⟨_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩=>⟨h1,h2,h3,h4⟩⟩
 ·
   have np:¬ dF ad mT mB mL mR sT sB sL sR ac:=by
     intro h;apply hPb;unfold dF at h;rcases h with ⟨_,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,_,_,_,_,rest⟩;exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,rest⟩
   rw [if_neg np]
   have jN:∀ x1∈oTL,∀ x2∈oTR,∀ x3∈oBL,∀ x4∈oBR,Fterm x1 x2 x3 x4=0:=by
     rintro ⟨s1,tL1,lT1⟩ hx1 ⟨s2,tR1,rT1⟩ hx2 ⟨s3,bL1,lB1⟩ hx3 ⟨s4,bR1,rB1⟩ hx4;have h1:=gJ (ab ad 1 1) (ab ad 0 1) (ab ad 1 0) _ (Or.inr trivial) hx1;have h2:=gJ (ab ad 1 2) (ab ad 0 2) (ab ad 1 3) _ (Or.inr trivial) hx2;have h3:=gJ (ab ad 2 1) (ab ad 3 1) (ab ad 2 0) _ (Or.inr trivial) hx3;have h4:=gJ (ab ad 2 2) (ab ad 3 2) (ab ad 2 3) _ (Or.inr trivial) hx4;dsimp only [Fterm]
     by_cases ha:t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+ao ad 0 0+ac≤ 5∧5-(t0+t1+l0+l1+ao ad 0 0+ac)≤ 3-ac∧t0+Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 1 0)=b0+5∧t1+Nat.sub (Nat.add 5 (ao ad 1 0)) (ao ad 2 0)=b1+5∧l0+Nat.sub (Nat.add 5 (ao ad 0 0)) (ao ad 0 1)=r0+5∧l1+Nat.sub (Nat.add 5 (ao ad 0 1)) (ao ad 0 2)=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
     . rw [if_pos ha,k3]
       rw [dg _ _ _ _ tL1 (aS 0 0) (aS 0 1) (aS 1 0) (aS 1 1) h1.1 cG.1 h1.2.2.1];rw [dg _ _ _ _ tR1 (aS 0 3) (aS 0 2) (aS 1 3) (aS 1 2) h2.1 cG.2.1 h2.2.2.1];rw [dg _ _ _ _ bL1 (aS 3 0) (aS 3 1) (aS 2 0) (aS 2 1) h3.1 cG.2.2.1 h3.2.2.1];rw [dg _ _ _ _ bR1 (aS 3 3) (aS 3 2) (aS 2 3) (aS 2 2) h4.1 cG.2.2.2 h4.2.2.1];rw [dg _ _ _ _ lT1 (aS 0 0) (aS 1 0) (aS 0 1) (aS 1 1) h1.2.1 cG.1.symm
         (fun h=>let ⟨a,b,c⟩:=h1.2.2.2 h;⟨a,c,b⟩)]
       rw [dg _ _ _ _ lB1 (aS 3 0) (aS 2 0) (aS 3 1) (aS 2 1) h3.2.1 cG.2.2.1.symm
         (fun h=>let ⟨a,b,c⟩:=h3.2.2.2 h;⟨a,c,b⟩)]
       rw [dg _ _ _ _ rT1 (aS 0 3) (aS 1 3) (aS 0 2) (aS 1 2) h2.2.1 cG.2.1.symm
         (fun h=>let ⟨a,b,c⟩:=h2.2.2.2 h;⟨a,c,b⟩)]
       rw [dg _ _ _ _ rB1 (aS 3 3) (aS 2 3) (aS 3 2) (aS 2 2) h4.2.1 cG.2.2.2.symm
         (fun h=>let ⟨a,b,c⟩:=h4.2.2.2 h;⟨a,c,b⟩)]
       dsimp only;have nH:(if dL mT mB mL mR sT sB sL sR=5-(t0+t1+l0+l1+ao ad 0 0+ac)∧aI (ab ad 0 1==1) (ab ad 1 1==1)
             (!(ab ad 0 1==1)==(ab ad 0 0==1)&&!(ab ad 0 1==1)==(ab ad 1 1==1))
             (ab ad 0 2==1) (ab ad 1 2==1)
             (!(ab ad 0 2==1)==(ab ad 0 3==1)&&!(ab ad 0 2==1)==(ab ad 1 2==1)) mT sT∧aI (ab ad 3 1==1) (ab ad 2 1==1)
             (!(ab ad 3 1==1)==(ab ad 3 0==1)&&!(ab ad 3 1==1)==(ab ad 2 1==1))
             (ab ad 3 2==1) (ab ad 2 2==1)
             (!(ab ad 3 2==1)==(ab ad 3 3==1)&&!(ab ad 3 2==1)==(ab ad 2 2==1)) mB sB∧aI (ab ad 1 0==1) (ab ad 1 1==1)
             (!(ab ad 1 0==1)==(ab ad 0 0==1)&&!(ab ad 1 0==1)==(ab ad 1 1==1))
             (ab ad 2 0==1) (ab ad 2 1==1)
             (!(ab ad 2 0==1)==(ab ad 3 0==1)&&!(ab ad 2 0==1)==(ab ad 2 1==1)) mL sL∧aI (ab ad 1 3==1) (ab ad 1 2==1)
             (!(ab ad 1 3==1)==(ab ad 0 3==1)&&!(ab ad 1 3==1)==(ab ad 1 2==1))
             (ab ad 2 3==1) (ab ad 2 2==1)
             (!(ab ad 2 3==1)==(ab ad 3 3==1)&&!(ab ad 2 3==1)==(ab ad 2 2==1)) mR sR∧((tL1==1)=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ad 1 1==1))∧((tR1==1)=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=(ab ad 1 2==1))∧((bL1==1)=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ad 2 1==1))∧((bR1==1)=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=(ab ad 2 2==1))∧((lT1==1)=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ad 1 1==1))∧((lB1==1)=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=(ab ad 2 1==1))∧((rT1==1)=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ad 1 2==1))∧((rB1==1)=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=(ab ad 2 2==1))∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,cj _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,cj _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,cj _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,cj _⟩).2.2=true)
           then (1:ℤ) else 0)=0:=by
         rw [if_neg];rintro ⟨htc',mT',mB',mL',mR',_,_,_,_,_,_,_,_,rest⟩;apply hPb;have ha':=mJ.mp ha;exact ⟨by omega,by omega,ha'.2.2.1,ha'.2.2.2.1,ha'.2.2.2.2.1,ha'.2.2.2.2.2,mT',mB',mL',mR',rest⟩
       rw [nH,mul_zero]
     . rw [if_neg ha,mul_zero]
   have pc:∀ (L:List ℤ),(∀ x∈L,x=0)->L.sum=0:=by
     intro L hL;induction L with | nil=>rfl | cons a l ih=>simp [hL a (by simp),ih fun x hx=>hL x (by simp [hx])]
   apply pc;intro z hz;simp only [List.mem_flatMap,List.mem_map] at hz;rcases hz with ⟨x1,hx1,x2,hx2,x3,hx3,x4,hx4,rfl⟩;exact jN x1 hx1 x2 hx2 x3 hx3 x4 hx4
open scoped Classical in
lemma eo
   (hcm:(List.range 65536).filter aq=aY)
   (mT mB mL mR:List aJ) (ac:ℕ) :
   cK (ba mT) (ba mB) (ba mL) (ba mR) ac=∑ ad∈range 65536,∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,if dF ad mT mB mL mR sT sB sL sR ac then
         ((ar mT sT*ar mB sB*ar mL sL*ar mR sR:ℕ):ℤ)
       else 0:=by
 unfold cK;rw [← hcm]
 have ni:∀ (l:List ℕ) (f:ℕ->ℤ),((l.filter aq).map f).sum=(l.map fun m=>if aq m=true then f m else 0).sum:=by
   intro l f;induction l with
   | nil=>simp
   | cons a l ih=>
       simp only [List.filter_cons,List.map_cons,List.sum_cons]
       cases aq a <;> simp [ih]
 rw [ni]
 have n3:∀ (n:ℕ) (f:ℕ->ℤ),((List.range n).map f).sum=∑ m∈range n,f m:=by
   intro n f;induction n with
   | zero=>simp
   | succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp
 rw [n3];refine sum_congr rfl fun ad _=>?_
 by_cases hv:aq ad=true
 . rw [if_pos hv,fF ad hv mT mB mL mR ac]
 . rw [if_neg hv];symm
   refine sum_eq_zero fun sT _=>sum_eq_zero fun sB _=>sum_eq_zero fun sL _=>sum_eq_zero fun sR _=>?_;rw [if_neg];intro h;exact hv h.1
def ai {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   Fin a->Bool × Bool × Bool:=fun i=>s (Fin.cast h i)
lemma jb {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   am (ai h s)=am s:=by
 unfold am ai;exact Fintype.sum_equiv (finCongr h) _ _ (fun _=>rfl)
lemma jc {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   aj (ai h s)=aj s:=by
 unfold aj ai;exact Fintype.sum_equiv (finCongr h) _ _ (fun _=>rfl)
def af (m:ℕ) (i:Fin 4):Fin (m+4):=match i.val with
 | 0=>⟨0,by omega⟩
 | 1=>⟨1,by omega⟩
 | 2=>⟨m+2,bS m⟩
 | _=>⟨m+3,Nat.lt_succ_self _⟩
def ak {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):ℕ:=eY fun r c=>if hr:r< 4 then if hc:c< 4 then (g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩)).toNat else 0 else 0
lemma g5 {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):ak g< 65536:=by
 unfold ak eY;dsimp only;have hb:∀ (r c:ℕ),(if hr:r< 4 then if hc:c< 4 then
     (g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩)).toNat else 0 else 0)≤ 1:=by
   intro r c;split_ifs
   . cases g _ _ <;> decide
   . omega
   . omega
 have:=hb 0 0;have:=hb 0 1;have:=hb 0 2;have:=hb 0 3;have:=hb 1 0;have:=hb 1 1;have:=hb 1 2;have:=hb 1 3;have:=hb 2 0;have:=hb 2 1;have:=hb 2 2;have:=hb 2 3;have:=hb 3 0;have:=hb 3 1;have:=hb 3 2;have:=hb 3 3;omega
lemma dP {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   ab (ak g) r c=(g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩)).toNat:=by
 unfold ak;rw [fB _ hr hc]
 . simp [hr,hc]
 . intro r' hr' c' hc';simp only [hr',hc',↓reduceDIte];cases g _ _ <;> decide
lemma ax {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   (ab (ak g) r c==1)=g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩):=by
 rw [dP g hr hc]
 cases g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩) <;> rfl
lemma fS {ad:ℕ} (hm:ad< 65536) :
   eY (fun r c=>ab ad r c)=ad:=by
 unfold eY ab ma;simp only [aC,cM,hV,hX];omega
def bo {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun j=>(g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+2,by omega⟩,g ⟨1,ck _⟩ ⟨j.val+2,by omega⟩,g ⟨2,bj _⟩ ⟨j.val+2,by omega⟩)
def bw {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun j=>(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val+2,by omega⟩,g ⟨m+2,bS m⟩ ⟨j.val+2,by omega⟩,g ⟨m+1,aV m⟩ ⟨j.val+2,by omega⟩)
def bC {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun i=>(g ⟨i.val+2,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩,g ⟨i.val+2,by omega⟩ ⟨1,ck _⟩,g ⟨i.val+2,by omega⟩ ⟨2,bj _⟩)
def bJ {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun i=>(g ⟨i.val+2,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩,g ⟨i.val+2,by omega⟩ ⟨m+2,bS m⟩,g ⟨i.val+2,by omega⟩ ⟨m+1,aV m⟩)
def bl {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Finset (ℕ × ℕ):=(range (m-2) ×ˢ range (m-2)).filter fun p=>if h:p.1+3< m+4∧p.2+3< m+4 then g ⟨p.1+3,h.1⟩ ⟨p.2+3,h.2⟩=true else False
lemma bc {m:ℕ} {g:Fin (m+4)->Fin (m+4)->Bool} {p:ℕ × ℕ} :
   p∈bl g↔p.1< m-2∧p.2< m-2∧∃ (h1:p.1+3< m+4) (h2:p.2+3< m+4),g ⟨p.1+3,h1⟩ ⟨p.2+3,h2⟩=true:=by
 unfold bl;simp only [mem_filter,mem_product,mem_range];constructor
 . rintro ⟨⟨h1,h2⟩,hg⟩
   have hlt:p.1+3< m+4∧p.2+3< m+4:=by omega
   rw [dif_pos hlt] at hg;exact ⟨h1,h2,hlt.1,hlt.2,hg⟩
 . rintro ⟨h1,h2,hlt1,hlt2,hg⟩
   exact ⟨⟨h1,h2⟩,by rw [dif_pos ⟨hlt1,hlt2⟩];exact hg⟩
def g3 {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool):ℕ:=(g ⟨2,bj _⟩ ⟨2,bj _⟩).toNat+(g ⟨2,bj _⟩ ⟨m+1,aV m⟩).toNat+(g ⟨m+1,aV m⟩ ⟨m+1,aV m⟩).toNat+(g ⟨m+1,aV m⟩ ⟨2,bj _⟩).toNat+(∑ k:Fin (m-2),(g ⟨2,bj _⟩ ⟨k.val+3,by omega⟩).toNat)+(∑ k:Fin (m-2),(g ⟨m+1,aV m⟩ ⟨k.val+3,by omega⟩).toNat)+(∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨2,bj _⟩).toNat)+(∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨m+1,aV m⟩).toNat)
def bu (m:ℕ) (hm:2≤ m) (ad:ℕ)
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
lemma gR {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   bu m hm (ak g) (bo g) (bw g) (bC g) (bJ g) (bl g)=g:=by
 funext r c;unfold bu bo bw bC bJ;have hrlt:=r.isLt;have hclt:=c.isLt
 by_cases hr0:r.val=0
 . rw [dif_pos hr0]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr0])) (Fin.ext (by simp [af,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr0])) (Fin.ext (by simp [af,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr0])) (Fin.ext (by simp [af,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr0])) (Fin.ext (by simp [af,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr0];by_cases hr1:r.val=1
 . rw [dif_pos hr1]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr1])) (Fin.ext (by simp [af,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr1])) (Fin.ext (by simp [af,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr1])) (Fin.ext (by simp [af,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr1])) (Fin.ext (by simp [af,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext hr1.symm) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr1];by_cases hr2:r.val=m+2
 . rw [dif_pos hr2]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr2])) (Fin.ext (by simp [af,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr2])) (Fin.ext (by simp [af,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr2])) (Fin.ext (by simp [af,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr2])) (Fin.ext (by simp [af,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr2];by_cases hr3:r.val=m+3
 . rw [dif_pos hr3]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr3])) (Fin.ext (by simp [af,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr3])) (Fin.ext (by simp [af,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr3])) (Fin.ext (by simp [af,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,ax g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [af,hr3])) (Fin.ext (by simp [af,hc3]))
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
lemma cP {m:ℕ} (hm:2≤ m) {ad:ℕ} (o2:ad< 65536)
   (sT sB sL sR:Fin m->Bool × Bool × Bool) (S:Finset (ℕ × ℕ))
   (hS:∀ p∈S,p.1< m-2∧p.2< m-2)
   (hTL:(sT ⟨0,by omega⟩).2.2=(sL ⟨0,by omega⟩).2.2)
   (hTR:(sT ⟨m-1,by omega⟩).2.2=(sR ⟨0,by omega⟩).2.2)
   (hBR:(sB ⟨m-1,by omega⟩).2.2=(sR ⟨m-1,by omega⟩).2.2)
   (hBL:(sB ⟨0,by omega⟩).2.2=(sL ⟨m-1,by omega⟩).2.2) :
   let g:=bu m hm ad sT sB sL sR S
   ak g=ad∧bo g=sT∧bw g=sB∧bC g=sL∧bJ g=sR∧bl g=S:=by
 intro g
 have dZ:∀ r< 4,∀ c< 4,ab (ak g) r c=ab ad r c:=by
   intro r hr c hc;rw [dP g hr hc];have hle:=cW ad r c
   have pG:g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩)=(ab ad r c==1):=by
     have jQ:∀ (a:ℕ) (c':Fin 4)
         (f:(af m c').val≠0->(af m c').val≠1->(af m c').val≠m+2->(af m c').val≠m+3->Bool),(if hc0:(af m c').val=0 then ab ad a 0==1
          else if hc1:(af m c').val=1 then ab ad a 1==1
          else if hc2:(af m c').val=m+2 then ab ad a 2==1
          else if hc3:(af m c').val=m+3 then ab ad a 3==1
          else f hc0 hc1 hc2 hc3)=(ab ad a c'.val==1):=by
       intro a c' f;rcases c' with ⟨cv,hcv⟩
       interval_cases cv
       . rw [dif_pos (by rfl)]
       . rw [dif_neg (by simp only [af];omega),dif_pos (by rfl)]
       . rw [dif_neg (by simp only [af];omega),dif_neg (by simp only [af];omega),dif_pos (by rfl)]
       . rw [dif_neg (by simp only [af];omega),dif_neg (by simp only [af];omega),dif_neg (by simp only [af];omega),dif_pos (by rfl)]
     dsimp only [g,bu]
     interval_cases r
     . rw [dif_pos (by rfl)];exact jQ 0 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [af];omega),dif_pos (by rfl)];exact jQ 1 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [af];omega),dif_neg (by simp only [af];omega),dif_pos (by rfl)]
       exact jQ 2 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [af];omega),dif_neg (by simp only [af];omega),dif_neg (by simp only [af];omega),dif_pos (by rfl)]
       exact jQ 3 ⟨c,hc⟩ (fun _ _ _ _=>_)
   rw [pG];interval_cases (ab ad r c) <;> rfl
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 . rw [← fS (g5 g),← fS o2]
   unfold eY;simp only [dZ 0 (by omega) 0 (by omega),dZ 0 (by omega) 1 (by omega),dZ 0 (by omega) 2 (by omega),dZ 0 (by omega) 3 (by omega),dZ 1 (by omega) 0 (by omega),dZ 1 (by omega) 1 (by omega),dZ 1 (by omega) 2 (by omega),dZ 1 (by omega) 3 (by omega),dZ 2 (by omega) 0 (by omega),dZ 2 (by omega) 1 (by omega),dZ 2 (by omega) 2 (by omega),dZ 2 (by omega) 3 (by omega),dZ 3 (by omega) 0 (by omega),dZ 3 (by omega) 1 (by omega),dZ 3 (by omega) 2 (by omega),dZ 3 (by omega) 3 (by omega)]
 . funext j;have hj:=j.isLt
   ext
   . dsimp only [bo,g,bu]
     rw [dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bo,g,bu]
     rw [dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bo,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
 . funext j;have hj:=j.isLt
   ext
   . dsimp only [bw,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bw,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bw,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
 . funext i;have hi:=i.isLt
   ext
   . dsimp only [bC,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bC,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bC,g,bu]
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
   . dsimp only [bJ,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bJ,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bJ,g,bu]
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
     dsimp only [g,bu] at hg;rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)] at hg;simp only [decide_eq_true_iff,Nat.add_sub_cancel] at hg;exact hg
   . intro lU
     have ⟨hr,hc⟩:=hS (r,c) lU;refine ⟨hr,hc,by omega,by omega,?_⟩;dsimp only [g,bu];rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)];simp [lU]
lemma fa {m:ℕ} (f:Fin (m+4)->ℕ) :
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
lemma jr {m:ℕ} (hm:2≤ m) (f:Fin m->ℕ) :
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
lemma ff {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   dd g=∑ i:Fin m,∑ j:Fin m,(g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat:=by
 unfold dd jn
 have h1:(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧g p.1 p.2=true)).card=∑ p:Fin (m+4) × Fin (m+4),if 2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2 then (g p.1 p.2).toNat else 0:=by
   rw [card_filter];refine sum_congr rfl fun p _=>?_
   by_cases h:2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2
   . cases g p.1 p.2 <;> simp [h]
   . rw [if_neg h,if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)]
 rw [h1,Fintype.sum_prod_type];rw [fa];have h0f:∀ j:Fin (m+4),(if 2≤ (0:ℕ)∧0< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨0,Nat.zero_lt_succ _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h1f:∀ j:Fin (m+4),(if 2≤ (1:ℕ)∧1< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨1,ck _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h2f:∀ j:Fin (m+4),(if 2≤ m+2∧m+2< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨m+2,bS m⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h3f:∀ j:Fin (m+4),(if 2≤ m+3∧m+3< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨m+3,Nat.lt_succ_self _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);simp only [h0f,h1f,h2f,h3f,sum_const_zero,zero_add];refine sum_congr rfl fun i _=>?_;rw [fa];have hi:=i.isLt;rw [if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega)];simp only [zero_add];refine sum_congr rfl fun j _=>?_;have hj:=j.isLt;rw [if_pos (by omega)]
lemma fq {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   dd g=g3 hm g+(bl g).card:=by
 rw [ff,jr hm]
 simp_rw [jr hm]
 have lu:(bl g).card=∑ r:Fin (m-2),∑ c:Fin (m-2),(g ⟨r.val+3,by omega⟩ ⟨c.val+3,by omega⟩).toNat:=by
   unfold bl
   have fz:((range (m-2) ×ˢ range (m-2)).filter fun p=>if h:p.1+3< m+4∧p.2+3< m+4 then g ⟨p.1+3,h.1⟩ ⟨p.2+3,h.2⟩=true else False).card=(univ.filter fun p:Fin (m-2) × Fin (m-2)=>g ⟨p.1.val+3,by omega⟩ ⟨p.2.val+3,by omega⟩=true).card:=by
     refine card_bij (fun p hp=>⟨⟨p.1,(mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1)⟩,⟨p.2,(mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2)⟩⟩) ?_ ?_ ?_
     . intro p hp
       have h1:=(mem_filter.mp hp).1;have h2:=(mem_filter.mp hp).2;simp only [mem_product,mem_range] at h1;have hlt:p.1+3< m+4∧p.2+3< m+4:=by omega
       rw [dif_pos hlt] at h2;simpa using h2
     . intro p1 _ p2 _ heq
       exact Prod.ext (congrArg Fin.val (Prod.mk.inj heq).1) (congrArg Fin.val (Prod.mk.inj heq).2)
     . intro q hq
       simp only [mem_filter,mem_univ,true_and] at hq;refine ⟨(q.1.val,q.2.val),?_,by ext <;> rfl⟩
       simp only [mem_filter,mem_product,mem_range];exact ⟨⟨q.1.isLt,q.2.isLt⟩,by rw [dif_pos (by omega)];exact hq⟩
   rw [fz,card_filter,Fintype.sum_prod_type];refine sum_congr rfl fun r _=>sum_congr rfl fun c _=>?_
   cases g ⟨r.val+3,by omega⟩ ⟨c.val+3,by omega⟩ <;> rfl
 rw [lu];simp only [sum_add_distrib];have hm1:m-1+2=m+1:=by omega
 have h02:(⟨0+2,by omega⟩:Fin (m+4))=⟨2,bj _⟩:=rfl;have hm1':(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aV m⟩:=Fin.ext hm1;have hk:∀ k:Fin (m-2),(⟨k.val+1+2,by omega⟩:Fin (m+4))=⟨k.val+3,by omega⟩:=fun _=>rfl;simp only [h02,hm1',hk];unfold g3;omega
lemma iT {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (a b:Fin 3) :
   (bq a b g).card=ao (ak g) a.val b.val+(match a.val with
      | 0=>am (bo g)+aj (bo g)
      | 1=>aj (bo g)+aj (bw g)
      | _=>aj (bw g)+am (bw g))+(match b.val with
      | 0=>am (bC g)+aj (bC g)
      | 1=>aj (bC g)+aj (bJ g)
      | _=>aj (bJ g)+am (bJ g))+dd g:=by
 unfold bq;have h1:(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧g p.1 p.2=true)).card=∑ p:Fin (m+4) × Fin (m+4),if a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)
       then (g p.1 p.2).toNat else 0:=by
   rw [card_filter];refine sum_congr rfl fun p _=>?_
   by_cases h:a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)
   . cases g p.1 p.2 <;> simp [h]
   . rw [if_neg h,if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)]
 rw [h1,Fintype.sum_prod_type,fa]
 simp_rw [fa]
 simp only [sum_add_distrib];rw [ff];unfold ao am aj bo bw bC bJ;simp only [aC];have hcg:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),ab (ak g) r c=(g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩)).toNat:=fun r hr c hc=>dP g hr hc;have qt:(∑ i:Fin m,∑ j:Fin m,if a.val≤ i.val+2∧i.val+2< a.val+(m+2)∧b.val≤ j.val+2∧j.val+2< b.val+(m+2)
     then (g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat else 0)=∑ i:Fin m,∑ j:Fin m,(g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat:=by
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_;have:=a.isLt;have:=b.isLt;have:=i.isLt;have:=j.isLt;rw [if_pos (by omega)]
 rw [qt]
 fin_cases a <;> fin_cases b <;> (
   dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two];simp only [hcg 0 (by omega) 0 (by omega),hcg 0 (by omega) 1 (by omega),hcg 0 (by omega) 2 (by omega),hcg 0 (by omega) 3 (by omega),hcg 1 (by omega) 0 (by omega),hcg 1 (by omega) 1 (by omega),hcg 1 (by omega) 2 (by omega),hcg 1 (by omega) 3 (by omega),hcg 2 (by omega) 0 (by omega),hcg 2 (by omega) 1 (by omega),hcg 2 (by omega) 2 (by omega),hcg 2 (by omega) 3 (by omega),hcg 3 (by omega) 0 (by omega),hcg 3 (by omega) 1 (by omega),hcg 3 (by omega) 2 (by omega),hcg 3 (by omega) 3 (by omega),af];simp only [Nat.zero_add,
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
lemma dU (a b c x:Bool) :
   ((!(a==b)&&!(a==c))=true->x=a)↔(a=b∨a=c∨a=x):=by
 revert a b c x;decide
lemma aD {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i j:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2)
   (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bW (i,j) q∧g q.1 q.2=v)↔g ⟨i.val-1,by omega⟩ j=v∨g ⟨i.val+1,by omega⟩ j=v∨g i ⟨j.val-1,by omega⟩=v∨g i ⟨j.val+1,by omega⟩=v:=by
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
lemma cU {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (j:Fin (m+4)) (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bW (⟨0,by omega⟩,j) q∧g q.1 q.2=v)↔g ⟨1,ck _⟩ j=v∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val-1,by omega⟩=v∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+1,by omega⟩=v:=by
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
lemma cT {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (j:Fin (m+4)) (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bW (⟨m+3,Nat.lt_succ_self _⟩,j) q∧g q.1 q.2=v)↔g ⟨m+2,bS m⟩ j=v∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val-1,by omega⟩=v∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val+1,by omega⟩=v:=by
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
lemma cJ {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2) (v:Bool) :
   (∃ q,bW (i,⟨0,by omega⟩) q∧g q.1 q.2=v)↔g i ⟨1,by omega⟩=v∨g ⟨i.val-1,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩=v∨g ⟨i.val+1,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩=v:=by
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
lemma cy {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2) (v:Bool) :
   (∃ q,bW (i,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=v)↔g i ⟨m+2,bS m⟩=v∨g ⟨i.val-1,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩=v∨g ⟨i.val+1,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩=v:=by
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
def bG {m:ℕ} (hm:2≤ m) (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool)
   (s:Fin m->Bool × Bool × Bool):Prop:=(reqL0=true->(s ⟨0,by omega⟩).1=pL0)∧(reqR0=true->(s ⟨m-1,by omega⟩).1=pR0)∧(∀ j:Fin m,
   let fp:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let kV:=if h:j.val+1=m then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fp∨(s j).1=kV)∧(∀ j:Fin m,(s j).2.1=true->
   let fo:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let kW:=if h:j.val+1=m then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fo=true∨kW=true∨(s j).2.2=true)
lemma gp {m:ℕ} (hm:2≤ m)
   (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool) (aa:List aJ) (fJ:aa.length+2=m)
   (s:Fin m->Bool × Bool × Bool) :
   aI pL0 pL1 reqL0 pR0 pR1 reqR0 aa (ai fJ s)↔bG hm pL0 pL1 reqL0 pR0 pR1 reqR0 s∧(∀ k:Fin aa.length,bg (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
         (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2):=by
 unfold aI bG ai;have lL:(⟨aa.length+1,by omega⟩:Fin (aa.length+2)).cast fJ=⟨m-1,by omega⟩:=Fin.ext (by dsimp;omega);constructor
 . rintro ⟨hL,hR,h0,h1,hmd⟩
   refine ⟨⟨hL,by simpa [lL] using hR,fun j=>?_,fun j=>?_⟩,fun k=>?_⟩
   . have:=h0 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;have heq:(j.val+1=aa.length+2)↔(j.val+1=m):=by omega
     split_ifs at this ⊢ <;> first | exact this | omega
   . have:=h1 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
   . exact hmd k
 . rintro ⟨⟨hL,hR,h0,h1⟩,hmd⟩
   refine ⟨hL,by simpa [lL] using hR,fun j=>?_,fun j=>?_,fun k=>hmd k⟩
   . have:=h0 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
   . have:=h1 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
def d5 {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool):Prop:=
 let ad:=ak g
 let sT:=bo g;let sB:=bw g;let sL:=bC g;let sR:=bJ g
 let c00:=ab ad 0 0==1;let c01:=ab ad 0 1==1
 let c02:=ab ad 0 2==1;let c03:=ab ad 0 3==1
 let c10:=ab ad 1 0==1;let c11:=ab ad 1 1==1
 let c12:=ab ad 1 2==1;let c13:=ab ad 1 3==1
 let c20:=ab ad 2 0==1;let c21:=ab ad 2 1==1
 let c22:=ab ad 2 2==1;let c23:=ab ad 2 3==1
 let c30:=ab ad 3 0==1;let c31:=ab ad 3 1==1
 let c32:=ab ad 3 2==1;let c33:=ab ad 3 3==1
 aq ad=true∧am sT+aj sT+am sL+aj sL+ao ad 0 0+dd g=5∧am sT+ao ad 0 0=aj sB+ao ad 1 0∧aj sT+ao ad 1 0=am sB+ao ad 2 0∧am sL+ao ad 0 0=aj sR+ao ad 0 1∧aj sL+ao ad 0 1=am sR+ao ad 0 2∧bG hm c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) sT∧bG hm c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) sB∧bG hm c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) sL∧bG hm c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) sR∧(c11=true->c01=true∨c10=true∨(sT ⟨0,by omega⟩).2.1=true∨(sL ⟨0,by omega⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨m-1,by omega⟩).2.1=true∨(sR ⟨0,by omega⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,by omega⟩).2.1=true∨(sL ⟨m-1,by omega⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-1,by omega⟩).2.1=true)∧((sT ⟨0,by omega⟩).2.2=true->(sT ⟨0,by omega⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,by omega⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((sT ⟨m-1,by omega⟩).2.2=true->(sT ⟨m-1,by omega⟩).2.1=true∨(sT ⟨m-2,by omega⟩).2.2=true∨(sR ⟨0,by omega⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((sB ⟨m-1,by omega⟩).2.2=true->(sB ⟨m-1,by omega⟩).2.1=true∨(sB ⟨m-2,by omega⟩).2.2=true∨(sR ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-2,by omega⟩).2.2=true)∧((sB ⟨0,by omega⟩).2.2=true->(sB ⟨0,by omega⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨m-1,by omega⟩).2.1=true∨(sL ⟨m-2,by omega⟩).2.2=true)
lemma eS {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   bz g↔ao (ak g) 1 1+ao (ak g) 0 0=ao (ak g) 1 0+ao (ak g) 0 1∧ao (ak g) 1 2+ao (ak g) 0 0=ao (ak g) 1 0+ao (ak g) 0 2∧ao (ak g) 2 1+ao (ak g) 0 0=ao (ak g) 2 0+ao (ak g) 0 1∧ao (ak g) 2 2+ao (ak g) 0 0=ao (ak g) 2 0+ao (ak g) 0 2∧am (bo g)+aj (bo g)+am (bC g)+aj (bC g)+ao (ak g) 0 0+dd g=5∧am (bo g)+ao (ak g) 0 0=aj (bw g)+ao (ak g) 1 0∧aj (bo g)+ao (ak g) 1 0=am (bw g)+ao (ak g) 2 0∧am (bC g)+ao (ak g) 0 0=aj (bJ g)+ao (ak g) 0 1∧aj (bC g)+ao (ak g) 0 1=am (bJ g)+ao (ak g) 0 2:=by
 have fz:=fun a b=>iT hm g a b
 have nC:bz g↔∀ a b:Fin 3,(bq a b g).card=5:=by
   unfold bz bq;rfl
 rw [nC];constructor
 . intro h
   have h00:=h 0 0;rw [fz 0 0] at h00;have h01:=h 0 1;rw [fz 0 1] at h01;have h02:=h 0 2;rw [fz 0 2] at h02;have k5:=h 1 0;rw [fz 1 0] at k5;have eQ:=h 1 1;rw [fz 1 1] at eQ;have eC:=h 1 2;rw [fz 1 2] at eC;have h20:=h 2 0;rw [fz 2 0] at h20;have kG:=h 2 1;rw [fz 2 1] at kG;have jJ:=h 2 2;rw [fz 2 2] at jJ;simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h00 h01 h02 k5 eQ eC h20 kG jJ;omega
 . rintro ⟨e11,e12,e21,e22,e00,et0,et1,el0,el1⟩ a b
   rw [fz a b];rcases a with ⟨av,ha⟩;rcases b with ⟨bv,hb⟩;interval_cases av <;> interval_cases bv <;> simp only <;> omega
lemma fs {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bW (⟨0,by omega⟩,⟨0,by omega⟩) q∧g q.1 q.2=g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩)↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨1,ck _⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨1,ck _⟩ ⟨0,Nat.zero_lt_succ _⟩):=by
 have gI:0< m+4:=by omega
 have fK:1< m+4:=by omega
 have d8:m+2< m+4:=by omega
 have eH:m+3< m+4:=by omega
 have kC:2< m+4:=by omega
 have iN:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=⟨0,gI⟩:=h1.symm;have hc:qc=⟨1,fK⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
   . right;have hc:qc=⟨0,gI⟩:=h1.symm;have hq:qr=⟨1,fK⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
 . rintro (h | h)
   . exact ⟨(⟨0,gI⟩,⟨1,fK⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h.symm⟩
   . exact ⟨(⟨1,fK⟩,⟨0,gI⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h.symm⟩
lemma ft {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bW (⟨0,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩)↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+2,bS m⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨1,ck _⟩ ⟨m+3,Nat.lt_succ_self _⟩):=by
 have gI:0< m+4:=by omega
 have fK:1< m+4:=by omega
 have d8:m+2< m+4:=by omega
 have eH:m+3< m+4:=by omega
 have kC:2< m+4:=by omega
 have iN:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=⟨0,gI⟩:=h1.symm;have hc:qc=⟨m+2,d8⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . right;have hc:qc=⟨m+3,eH⟩:=h1.symm;have hq:qr=⟨1,fK⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
 . rintro (h | h)
   . exact ⟨(⟨0,gI⟩,⟨m+2,d8⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h.symm⟩
   . exact ⟨(⟨1,fK⟩,⟨m+3,eH⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h.symm⟩
lemma fu {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bW (⟨m+3,Nat.lt_succ_self _⟩,⟨0,by omega⟩) q∧g q.1 q.2=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩)↔(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨1,ck _⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+2,bS m⟩ ⟨0,Nat.zero_lt_succ _⟩):=by
 have gI:0< m+4:=by omega
 have fK:1< m+4:=by omega
 have d8:m+2< m+4:=by omega
 have eH:m+3< m+4:=by omega
 have kC:2< m+4:=by omega
 have iN:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=⟨m+3,eH⟩:=h1.symm;have hc:qc=⟨1,fK⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
   . exfalso;have:=qr.isLt;omega
   . right;have hc:qc=⟨0,gI⟩:=h1.symm;have hq:qr=⟨m+2,d8⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
 . rintro (h | h)
   . exact ⟨(⟨m+3,eH⟩,⟨1,fK⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h.symm⟩
   . exact ⟨(⟨m+2,d8⟩,⟨0,gI⟩),Or.inr ⟨rfl,Or.inr rfl⟩,h.symm⟩
lemma fv {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bW (⟨m+3,Nat.lt_succ_self _⟩,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩)↔(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+2,bS m⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+2,bS m⟩ ⟨m+3,Nat.lt_succ_self _⟩):=by
 have gI:0< m+4:=by omega
 have fK:1< m+4:=by omega
 have d8:m+2< m+4:=by omega
 have eH:m+3< m+4:=by omega
 have kC:2< m+4:=by omega
 have iN:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=⟨m+3,eH⟩:=h1.symm;have hc:qc=⟨m+2,d8⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;have:=qr.isLt;omega
   . right;have hc:qc=⟨m+3,eH⟩:=h1.symm;have hq:qr=⟨m+2,d8⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
 . rintro (h | h)
   . exact ⟨(⟨m+3,eH⟩,⟨m+2,d8⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h.symm⟩
   . exact ⟨(⟨m+2,d8⟩,⟨m+3,eH⟩),Or.inr ⟨rfl,Or.inr rfl⟩,h.symm⟩
lemma dl {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   aq (ak g)=true↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨1,ck _⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨1,ck _⟩ ⟨0,Nat.zero_lt_succ _⟩)∧(g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+2,bS m⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨1,ck _⟩ ⟨m+3,Nat.lt_succ_self _⟩)∧(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨1,ck _⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+2,bS m⟩ ⟨0,Nat.zero_lt_succ _⟩)∧(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+2,bS m⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+2,bS m⟩ ⟨m+3,Nat.lt_succ_self _⟩)∧ao (ak g) 1 1+ao (ak g) 0 0=ao (ak g) 1 0+ao (ak g) 0 1∧ao (ak g) 1 2+ao (ak g) 0 0=ao (ak g) 1 0+ao (ak g) 0 2∧ao (ak g) 2 1+ao (ak g) 0 0=ao (ak g) 2 0+ao (ak g) 0 1∧ao (ak g) 2 2+ao (ak g) 0 0=ao (ak g) 2 0+ao (ak g) 0 2:=by
 have hcg:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),ab (ak g) r c=(g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩)).toNat:=fun r hr c hc=>dP g hr hc;have lp:∀ a b:Bool,a.toNat=b.toNat↔a=b:=fun a b=>by cases a <;> cases b <;> decide
 unfold aq;have nR:ao (ak g) 0 0≤ 5:=le_trans (bi _ 0 0) (by omega);simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,aC,hcg 0 (by omega) 0 (by omega),hcg 0 (by omega) 1 (by omega),hcg 0 (by omega) 2 (by omega),hcg 0 (by omega) 3 (by omega),hcg 1 (by omega) 0 (by omega),hcg 1 (by omega) 3 (by omega),hcg 2 (by omega) 0 (by omega),hcg 2 (by omega) 3 (by omega),hcg 3 (by omega) 0 (by omega),hcg 3 (by omega) 1 (by omega),hcg 3 (by omega) 2 (by omega),hcg 3 (by omega) 3 (by omega),af,lp,nR,and_true];exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h1⟩,h2⟩=>⟨a,b,c,d,e,f,h1,h2⟩,fun ⟨a,b,c,d,e,f,h1,h2⟩=>⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h1⟩,h2⟩⟩
lemma g0 {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bK g) :
   let ad:=ak g
   let c00:=ab ad 0 0==1;let c01:=ab ad 0 1==1;let c02:=ab ad 0 2==1;let c03:=ab ad 0 3==1
   let c11:=ab ad 1 1==1;let c12:=ab ad 1 2==1
   bG hm c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) (bo g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩):=fun r hr c hc=>ax g hr hc;have ag:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bG bo;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),af,dU];refine ⟨?_,?_,fun j=>?_,fun j hj=>?_⟩
 . have h:=(cU g ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ag rfl (by dsimp only;try omega)))
   . exact Or.inr (Or.inr (h.symm.trans (ag rfl (by dsimp only;try omega))))
 . have h:=(cU g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ag rfl (by dsimp only;try omega))))
   . exact Or.inl (h.symm.trans (ag rfl (by dsimp only;try omega)))
 . have h:=(cU g ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have mv:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact h.symm.trans (ag rfl (by dsimp only;try omega))
     . rw [dif_neg h0];exact h.symm.trans (ag rfl (by dsimp only;try omega))
   . right;right;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ag rfl (by dsimp only;try omega))
     . rw [dif_neg h1];exact h.symm.trans (ag rfl (by dsimp only;try omega))
 . have h:=(aD g ⟨1,ck _⟩ ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hj];exact hN _)
   have mv:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans h)
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans h)))
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact (ag rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h0];exact (ag rfl (by dsimp only;try omega)).trans h
   . right;right;left;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact (ag rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h1];exact (ag rfl (by dsimp only;try omega)).trans h
lemma gX {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bK g) :
   let ad:=ak g
   let c21:=ab ad 2 1==1;let c22:=ab ad 2 2==1
   let c30:=ab ad 3 0==1;let c31:=ab ad 3 1==1;let c32:=ab ad 3 2==1;let c33:=ab ad 3 3==1
   bG hm c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) (bw g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩):=fun r hr c hc=>ax g hr hc;have ag:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bG bw;simp only [hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),af,dU];refine ⟨?_,?_,fun j=>?_,fun j hj=>?_⟩
 . have h:=(cT g ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ag rfl (by dsimp only;try omega)))
   . exact Or.inr (Or.inr (h.symm.trans (ag rfl (by dsimp only;try omega))))
 . have h:=(cT g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ag rfl (by dsimp only;try omega))))
   . exact Or.inl (h.symm.trans (ag rfl (by dsimp only;try omega)))
 . have h:=(cT g ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have mv:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact h.symm.trans (ag rfl (by dsimp only;try omega))
     . rw [dif_neg h0];exact h.symm.trans (ag rfl (by dsimp only;try omega))
   . right;right;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ag rfl (by dsimp only;try omega))
     . rw [dif_neg h1];exact h.symm.trans (ag rfl (by dsimp only;try omega))
 . have h:=(aD g ⟨m+2,bS m⟩ ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hj];exact hN _)
   have mv:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans h)))
   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans h)
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact (ag rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h0];exact (ag rfl (by dsimp only;try omega)).trans h
   . right;right;left;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact (ag rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h1];exact (ag rfl (by dsimp only;try omega)).trans h
lemma gY {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bK g) :
   let ad:=ak g
   let c00:=ab ad 0 0==1;let c10:=ab ad 1 0==1;let c11:=ab ad 1 1==1
   let c20:=ab ad 2 0==1;let c21:=ab ad 2 1==1;let c30:=ab ad 3 0==1
   bG hm c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) (bC g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩):=fun r hr c hc=>ax g hr hc;have ag:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bG bC;simp only [hcb 0 (by omega) 0 (by omega),hcb 1 (by omega) 0 (by omega),hcb 2 (by omega) 0 (by omega),hcb 3 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 2 (by omega) 1 (by omega),af,dU];refine ⟨?_,?_,fun i=>?_,fun i hi=>?_⟩
 . have h:=(cJ g ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ag (by dsimp only;try omega) rfl))
   . exact Or.inr (Or.inr (h.symm.trans (ag (by dsimp only;try omega) rfl)))
 . have h:=(cJ g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ag (by dsimp only;try omega) rfl)))
   . exact Or.inl (h.symm.trans (ag (by dsimp only;try omega) rfl))
 . have h:=(cJ g ⟨i.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have nj:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact h.symm.trans (ag (by dsimp only;try omega) rfl)
     . rw [dif_neg h0];exact h.symm.trans (ag (by dsimp only;try omega) rfl)
   . right;right;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ag (by dsimp only;try omega) rfl)
     . rw [dif_neg h1];exact h.symm.trans (ag (by dsimp only;try omega) rfl)
 . have h:=(aD g ⟨i.val+2,by omega⟩ ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hi];exact hN _)
   have nj:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact (ag (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h0];exact (ag (by dsimp only;try omega) rfl).trans h
   . right;right;left;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact (ag (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h1];exact (ag (by dsimp only;try omega) rfl).trans h
   . exact Or.inl ((ag rfl (by dsimp only;try omega)).trans h)
   . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans h)))
lemma gZ {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bK g) :
   let ad:=ak g
   let c03:=ab ad 0 3==1;let c12:=ab ad 1 2==1;let c13:=ab ad 1 3==1
   let c22:=ab ad 2 2==1;let c23:=ab ad 2 3==1;let c33:=ab ad 3 3==1
   bG hm c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) (bJ g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩):=fun r hr c hc=>ax g hr hc;have ag:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bG bJ;simp only [hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 3 (by omega),hcb 1 (by omega) 2 (by omega),hcb 2 (by omega) 2 (by omega),af,dU];refine ⟨?_,?_,fun i=>?_,fun i hi=>?_⟩
 . have h:=(cy g ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ag (by dsimp only;try omega) rfl))
   . exact Or.inr (Or.inr (h.symm.trans (ag (by dsimp only;try omega) rfl)))
 . have h:=(cy g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ag (by dsimp only;try omega) rfl)))
   . exact Or.inl (h.symm.trans (ag (by dsimp only;try omega) rfl))
 . have h:=(cy g ⟨i.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have nj:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact h.symm.trans (ag (by dsimp only;try omega) rfl)
     . rw [dif_neg h0];exact h.symm.trans (ag (by dsimp only;try omega) rfl)
   . right;right;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ag (by dsimp only;try omega) rfl)
     . rw [dif_neg h1];exact h.symm.trans (ag (by dsimp only;try omega) rfl)
 . have h:=(aD g ⟨i.val+2,by omega⟩ ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hi];exact hN _)
   have nj:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact (ag (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h0];exact (ag (by dsimp only;try omega) rfl).trans h
   . right;right;left;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact (ag (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h1];exact (ag (by dsimp only;try omega) rfl).trans h
   . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans h)))
   . exact Or.inl ((ag rfl (by dsimp only;try omega)).trans h)
lemma gF {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bK g) :
   let ad:=ak g;let sT:=bo g;let sB:=bw g;let sL:=bC g;let sR:=bJ g
   let c01:=ab ad 0 1==1;let c02:=ab ad 0 2==1;let c10:=ab ad 1 0==1;let c11:=ab ad 1 1==1
   let c12:=ab ad 1 2==1;let c13:=ab ad 1 3==1;let c20:=ab ad 2 0==1;let c21:=ab ad 2 1==1
   let c22:=ab ad 2 2==1;let c23:=ab ad 2 3==1;let c31:=ab ad 3 1==1;let c32:=ab ad 3 2==1
   (c11=true->c01=true∨c10=true∨(sT ⟨0,by omega⟩).2.1=true∨(sL ⟨0,by omega⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨m-1,by omega⟩).2.1=true∨(sR ⟨0,by omega⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,by omega⟩).2.1=true∨(sL ⟨m-1,by omega⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-1,by omega⟩).2.1=true)∧((sT ⟨0,by omega⟩).2.2=true->(sT ⟨0,by omega⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,by omega⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((sT ⟨m-1,by omega⟩).2.2=true->(sT ⟨m-1,by omega⟩).2.1=true∨(sT ⟨m-2,by omega⟩).2.2=true∨(sR ⟨0,by omega⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((sB ⟨m-1,by omega⟩).2.2=true->(sB ⟨m-1,by omega⟩).2.1=true∨(sB ⟨m-2,by omega⟩).2.2=true∨(sR ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-2,by omega⟩).2.2=true)∧((sB ⟨0,by omega⟩).2.2=true->(sB ⟨0,by omega⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨m-1,by omega⟩).2.1=true∨(sL ⟨m-2,by omega⟩).2.2=true):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩):=fun r hr c hc=>ax g hr hc;have ag:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·
   intro h;simp only [hcb 1 (by omega) 1 (by omega),hcb 0 (by omega) 1 (by omega),hcb 1 (by omega) 0 (by omega),af,bo,bC] at h ⊢;have hn:=(aD g ⟨1,ck _⟩ ⟨1,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [hcb 1 (by omega) 2 (by omega),hcb 0 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),af,bo,bJ] at h ⊢
   have hn:=(aD g ⟨1,ck _⟩ ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d))
 . intro h;simp only [hcb 2 (by omega) 1 (by omega),hcb 3 (by omega) 1 (by omega),hcb 2 (by omega) 0 (by omega),af,bw,bC] at h ⊢
   have hn:=(aD g ⟨m+2,bS m⟩ ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [hcb 2 (by omega) 2 (by omega),hcb 3 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),af,bw,bJ] at h ⊢
   have hn:=(aD g ⟨m+2,bS m⟩ ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d))
 ·
   intro h;simp only [bo,bC] at h ⊢;have hn:=(aD g ⟨2,bj _⟩ ⟨2,bj _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d))
 . intro h;simp only [bo,bJ] at h ⊢
   have hgt:g ⟨2,bj _⟩ ⟨m+1,aV m⟩=true:=(ag rfl (by dsimp only;try omega)).trans h;have hn:=(aD g ⟨2,bj _⟩ ⟨m+1,aV m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← hgt];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [bw,bJ] at h ⊢
   have hgt:g ⟨m+1,aV m⟩ ⟨m+1,aV m⟩=true:=(ag rfl (by dsimp only;try omega)).trans h;have hn:=(aD g ⟨m+1,aV m⟩ ⟨m+1,aV m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← hgt];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans b)
   . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
 . intro h;simp only [bw,bC] at h ⊢
   have hn:=(aD g ⟨m+1,aV m⟩ ⟨2,bj _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d))
lemma iM {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:bK g) :
   (∀ k:Fin (m-2),(g ⟨2,bj _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,ck _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,bj _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,bj _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,kg _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aV m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aV m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aV m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,bj _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,ck _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,bj _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,bj _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,kg _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aV m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aV m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aV m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))∧(∀ p (hp:p∈bl g),∃ q,bW (⟨p.1+3,by have:=(bc.mp hp).1;omega⟩,⟨p.2+3,by have:=(bc.mp hp).2.1;omega⟩) q∧g q.1 q.2=true):=by
 have ag:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);constructor
 ·
   intro k;have hk:=k.isLt;refine ⟨fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_⟩
   . have hn:=(aD g ⟨2,bj _⟩ ⟨k.val+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans a)
     . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c))
     . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(aD g ⟨m+1,aV m⟩ ⟨k.val+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans a)))
     . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans b)
     . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c))
     . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(aD g ⟨k.val+3,by omega⟩ ⟨2,bj _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans a))
     . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inl ((ag rfl (by dsimp only;try omega)).trans c)
     . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(aD g ⟨k.val+3,by omega⟩ ⟨m+1,aV m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans a))
     . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans c)))
     . exact Or.inl ((ag rfl (by dsimp only;try omega)).trans d)
 ·
   intro p hp;obtain ⟨_,_,_,_,hgt⟩:=bc.mp hp;have:=hN (⟨p.1+3,by omega⟩,⟨p.2+3,by omega⟩);rw [hgt] at this;exact this
lemma eU {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (h:d5 hm g) :
   ∀ p:Fin (m+4) × Fin (m+4),(p.1.val=0∨p.1.val=m+3∨p.2.val=0∨p.2.val=m+3)->∃ q,bW p q∧g q.1 q.2=g p.1 p.2:=by
 rcases h with ⟨hvm,_,_,_,_,_,hST,hSB,hSL,hSR,_⟩;obtain ⟨oQ,hc03,hc30,hc33,_,_,_,_⟩:=(dl g).mp hvm;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩):=fun r hr c hc=>ax g hr hc;have gI:0< m+4:=by omega
 have fK:1< m+4:=by omega
 have d8:m+2< m+4:=by omega
 have eH:m+3< m+4:=by omega
 have kC:2< m+4:=by omega
 have iN:m+1< m+4:=by omega
 have ag:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bG at hST hSB hSL hSR;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 0 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),af,dU,bo,bw,bC,bJ] at hST hSB hSL hSR;rintro ⟨r,c⟩ mU;dsimp only at mU;have hr:=r.isLt;have hc:=c.isLt
 by_cases hr0:r.val=0
 . have jP:r=⟨0,gI⟩:=Fin.ext hr0;subst jP
   by_cases hc0:c.val=0
   . have:c=⟨0,gI⟩:=Fin.ext hc0;subst this;exact (fs g).mpr oQ
   . by_cases hc1:c.val=1
     . have:c=⟨1,fK⟩:=Fin.ext hc1;subst this
       rw [cU g ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hST.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
     . by_cases hc2:c.val=m+2
       . have:c=⟨m+2,d8⟩:=Fin.ext hc2;subst this
         rw [cU g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aV m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hST;rcases hST.2.1 with h | h | h
         . exact Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans h.symm))
         . exact Or.inl h.symm
         . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans h.symm))
       . by_cases hc3:c.val=m+3
         . have:c=⟨m+3,eH⟩:=Fin.ext hc3;subst this;exact (ft g).mpr hc03
         . rw [cU g c (by omega) (by omega)]
           have hj:=hST.2.2.1 ⟨c.val-2,by omega⟩;have hce:(⟨c.val-2+2,by omega⟩:Fin (m+4))=c:=Fin.ext (by dsimp only;try omega);dsimp only at hj;rw [hce] at hj;rcases hj with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:c.val-2=0
             . rw [dif_pos h0] at h;exact (ag rfl (by dsimp only;try omega)).trans h.symm
             . rw [dif_neg h0] at h;exact (ag rfl (by dsimp only;try omega)).trans h.symm
           . right;right;by_cases h1:c.val-2+1=m
             . rw [dif_pos h1] at h;exact (ag rfl (by dsimp only;try omega)).trans h.symm
             . rw [dif_neg h1] at h;exact (ag rfl (by dsimp only;try omega)).trans h.symm
 . by_cases hr3:r.val=m+3
   . have jP:r=⟨m+3,eH⟩:=Fin.ext hr3;subst jP
     by_cases hc0:c.val=0
     . have:c=⟨0,gI⟩:=Fin.ext hc0;subst this;exact (fu g).mpr hc30
     . by_cases hc1:c.val=1
       . have:c=⟨1,fK⟩:=Fin.ext hc1;subst this
         rw [cT g ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSB.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hc2:c.val=m+2
         . have:c=⟨m+2,d8⟩:=Fin.ext hc2;subst this
           rw [cT g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aV m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSB;rcases hSB.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans h.symm))
         . by_cases hc3:c.val=m+3
           . have:c=⟨m+3,eH⟩:=Fin.ext hc3;subst this;exact (fv g).mpr hc33
           . rw [cT g c (by omega) (by omega)]
             have hj:=hSB.2.2.1 ⟨c.val-2,by omega⟩;have hce:(⟨c.val-2+2,by omega⟩:Fin (m+4))=c:=Fin.ext (by dsimp only;try omega);dsimp only at hj;rw [hce] at hj;rcases hj with h | h | h
             . exact Or.inl h.symm
             . right;left;by_cases h0:c.val-2=0
               . rw [dif_pos h0] at h;exact (ag rfl (by dsimp only;try omega)).trans h.symm
               . rw [dif_neg h0] at h;exact (ag rfl (by dsimp only;try omega)).trans h.symm
             . right;right;by_cases h1:c.val-2+1=m
               . rw [dif_pos h1] at h;exact (ag rfl (by dsimp only;try omega)).trans h.symm
               . rw [dif_neg h1] at h;exact (ag rfl (by dsimp only;try omega)).trans h.symm
   . by_cases hc0:c.val=0
     . have fL:c=⟨0,gI⟩:=Fin.ext hc0;subst fL
       by_cases hr1:r.val=1
       . have:r=⟨1,fK⟩:=Fin.ext hr1;subst this
         rw [cJ g ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSL.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hr2:r.val=m+2
         . have:r=⟨m+2,d8⟩:=Fin.ext hr2;subst this
           rw [cJ g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aV m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSL;rcases hSL.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans h.symm))
         . rw [cJ g r (by omega) (by omega)]
           have hi:=hSL.2.2.1 ⟨r.val-2,by omega⟩;have hre:(⟨r.val-2+2,by omega⟩:Fin (m+4))=r:=Fin.ext (by dsimp only;try omega);dsimp only at hi;rw [hre] at hi;rcases hi with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at h;exact (ag (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h0] at h;exact (ag (by dsimp only;try omega) rfl).trans h.symm
           . right;right;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at h;exact (ag (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h1] at h;exact (ag (by dsimp only;try omega) rfl).trans h.symm
     . have hc3:c.val=m+3:=by omega
       have fL:c=⟨m+3,eH⟩:=Fin.ext hc3;subst fL
       by_cases hr1:r.val=1
       . have:r=⟨1,fK⟩:=Fin.ext hr1;subst this
         rw [cy g ⟨1,ck _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSR.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hr2:r.val=m+2
         . have:r=⟨m+2,d8⟩:=Fin.ext hr2;subst this
           rw [cy g ⟨m+2,bS m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aV m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSR;rcases hSR.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ag (by dsimp only;try omega) rfl).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans h.symm))
         . rw [cy g r (by omega) (by omega)]
           have hi:=hSR.2.2.1 ⟨r.val-2,by omega⟩;have hre:(⟨r.val-2+2,by omega⟩:Fin (m+4))=r:=Fin.ext (by dsimp only;try omega);dsimp only at hi;rw [hre] at hi;rcases hi with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at h;exact (ag (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h0] at h;exact (ag (by dsimp only;try omega) rfl).trans h.symm
           . right;right;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at h;exact (ag (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h1] at h;exact (ag (by dsimp only;try omega) rfl).trans h.symm
lemma ii {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool)
   (h:d5 hm g)
   (fy:∀ k:Fin (m-2),(g ⟨2,bj _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,ck _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,bj _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,bj _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,kg _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aV m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aV m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aV m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,bj _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,ck _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,bj _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,bj _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,kg _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aV m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aV m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aV m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))
   (lu:∀ p (hp:p∈bl g),∃ q,bW (⟨p.1+3,by have:=(bc.mp hp).1;omega⟩,⟨p.2+3,by have:=(bc.mp hp).2.1;omega⟩) q∧g q.1 q.2=true) :
   ∀ p:Fin (m+4) × Fin (m+4),g p.1 p.2=true->∃ q,bW p q∧g q.1 q.2=true:=by
 have lx:=eU hm g h;rcases h with ⟨_,_,_,_,_,_,hST,hSB,hSL,hSR,eQ,eC,kG,jJ,hcc0,hcc1,hcc2,hcc3⟩;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (af m ⟨r,hr⟩) (af m ⟨c,hc⟩):=fun r hr c hc=>ax g hr hc;have gI:0< m+4:=by omega
 have fK:1< m+4:=by omega
 have d8:m+2< m+4:=by omega
 have eH:m+3< m+4:=by omega
 have kC:2< m+4:=by omega
 have iN:m+1< m+4:=by omega
 have ag:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bG at hST hSB hSL hSR;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 0 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),af,dU,bo,bw,bC,bJ] at hST hSB hSL hSR eQ eC kG jJ hcc0 hcc1 hcc2 hcc3;rintro ⟨r,c⟩ hgt;have hr:=r.isLt;have hc:=c.isLt
 by_cases mU:r.val=0∨r.val=m+3∨c.val=0∨c.val=m+3
 . rw [← hgt];exact lx (r,c) mU
 . rw [aD g r c (by omega) (by omega) (by omega) (by omega)]
   by_cases hr1:r.val=1
   . have jP:r=⟨1,fK⟩:=Fin.ext hr1;subst jP
     by_cases hc1:c.val=1
     . have fL:c=⟨1,fK⟩:=Fin.ext hc1;subst fL
       rcases eQ hgt with a | b | c' | d
       . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans a)
       . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans b)))
       . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans c')))
       . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans d))
     . by_cases hc2:c.val=m+2
       . have fL:c=⟨m+2,d8⟩:=Fin.ext hc2;subst fL
         rcases eC hgt with a | b | c' | d
         . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans a)
         . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans b)))
         . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c')))
         . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans d))
       . have hj:=hST.2.2.2 ⟨c.val-2,by omega⟩ ((ag rfl (by dsimp only;try omega)).trans hgt)
         dsimp only at hj;rcases hj with a | b | c' | d
         . exact Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
         . right;right;left;by_cases h0:c.val-2=0
           . rw [dif_pos h0] at b;exact (ag rfl (by dsimp only;try omega)).trans b
           . rw [dif_neg h0] at b;exact (ag rfl (by dsimp only;try omega)).trans b
         . right;right;right;by_cases h1:c.val-2+1=m
           . rw [dif_pos h1] at c';exact (ag rfl (by dsimp only;try omega)).trans c'
           . rw [dif_neg h1] at c';exact (ag rfl (by dsimp only;try omega)).trans c'
         . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d))
   . by_cases hr2:r.val=m+2
     . have jP:r=⟨m+2,d8⟩:=Fin.ext hr2;subst jP
       by_cases hc1:c.val=1
       . have fL:c=⟨1,fK⟩:=Fin.ext hc1;subst fL
         rcases kG hgt with a | b | c' | d
         . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans a))
         . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans b)))
         . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans c')))
         . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans d)
       . by_cases hc2:c.val=m+2
         . have fL:c=⟨m+2,d8⟩:=Fin.ext hc2;subst fL
           rcases jJ hgt with a | b | c' | d
           . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans a))
           . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans b)))
           . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c')))
           . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans d)
         . have hj:=hSB.2.2.2 ⟨c.val-2,by omega⟩ ((ag rfl (by dsimp only;try omega)).trans hgt)
           dsimp only at hj;rcases hj with a | b | c' | d
           . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
           . right;right;left;by_cases h0:c.val-2=0
             . rw [dif_pos h0] at b;exact (ag rfl (by dsimp only;try omega)).trans b
             . rw [dif_neg h0] at b;exact (ag rfl (by dsimp only;try omega)).trans b
           . right;right;right;by_cases h1:c.val-2+1=m
             . rw [dif_pos h1] at c';exact (ag rfl (by dsimp only;try omega)).trans c'
             . rw [dif_neg h1] at c';exact (ag rfl (by dsimp only;try omega)).trans c'
           . exact Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d)
     . by_cases hc1:c.val=1
       . have fL:c=⟨1,fK⟩:=Fin.ext hc1;subst fL
         have hi:=hSL.2.2.2 ⟨r.val-2,by omega⟩ ((ag (by dsimp only;try omega) rfl).trans hgt);dsimp only at hi;rcases hi with a | b | c' | d
         . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
         . left;by_cases h0:r.val-2=0
           . rw [dif_pos h0] at b;exact (ag (by dsimp only;try omega) rfl).trans b
           . rw [dif_neg h0] at b;exact (ag (by dsimp only;try omega) rfl).trans b
         . right;left;by_cases h1:r.val-2+1=m
           . rw [dif_pos h1] at c';exact (ag (by dsimp only;try omega) rfl).trans c'
           . rw [dif_neg h1] at c';exact (ag (by dsimp only;try omega) rfl).trans c'
         . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
       . by_cases hc2:c.val=m+2
         . have fL:c=⟨m+2,d8⟩:=Fin.ext hc2;subst fL
           have hi:=hSR.2.2.2 ⟨r.val-2,by omega⟩ ((ag (by dsimp only;try omega) rfl).trans hgt);dsimp only at hi;rcases hi with a | b | c' | d
           . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
           . left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at b;exact (ag (by dsimp only;try omega) rfl).trans b
             . rw [dif_neg h0] at b;exact (ag (by dsimp only;try omega) rfl).trans b
           . right;left;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at c';exact (ag (by dsimp only;try omega) rfl).trans c'
             . rw [dif_neg h1] at c';exact (ag (by dsimp only;try omega) rfl).trans c'
           . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
         . by_cases hr2':r.val=2
           . have jP:r=⟨2,kC⟩:=Fin.ext hr2';subst jP
             by_cases hc2':c.val=2
             . have fL:c=⟨2,kC⟩:=Fin.ext hc2';subst fL
               rcases hcc0 hgt with a | b | c' | d
               . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans a)
               . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans b)))
               . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans c')))
               . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans d))
             . by_cases mq:c.val=m+1
               . have:c=⟨m+1,iN⟩:=Fin.ext mq;subst this
                 rcases hcc1 ((ag rfl (by dsimp only;try omega)).trans hgt) with a | b | c' | d
                 . exact Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
                 . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans c')))
                 . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans d))
               . have hke:=(fy ⟨c.val-3,by omega⟩).1 ((ag rfl (by dsimp only;try omega)).trans hgt)
                 rcases hke with a | b | c' | d
                 . exact Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
                 . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans c')))
                 . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d))
           . by_cases pt:r.val=m+1
             . have jP:r=⟨m+1,iN⟩:=Fin.ext pt;subst jP
               by_cases hc2':c.val=2
               . have:c=⟨2,kC⟩:=Fin.ext hc2';subst this
                 rcases hcc3 hgt with a | b | c' | d
                 . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans a))
                 . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans c')))
                 . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans d)
               . by_cases mq:c.val=m+1
                 . have:c=⟨m+1,iN⟩:=Fin.ext mq;subst this
                   rcases hcc2 ((ag rfl (by dsimp only;try omega)).trans hgt) with a | b | c' | d
                   . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
                   . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans b)))
                   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans c')))
                   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans d)
                 . have hke:=(fy ⟨c.val-3,by omega⟩).2.1 ((ag rfl (by dsimp only;try omega)).trans hgt)
                   rcases hke with a | b | c' | d
                   . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
                   . exact Or.inr (Or.inr (Or.inl ((ag rfl (by dsimp only;try omega)).trans b)))
                   . exact Or.inr (Or.inr (Or.inr ((ag rfl (by dsimp only;try omega)).trans c')))
                   . exact Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d)
             . by_cases hc2':c.val=2
               . have fL:c=⟨2,kC⟩:=Fin.ext hc2';subst fL
                 have hke:=(fy ⟨r.val-3,by omega⟩).2.2.1 ((ag (by dsimp only;try omega) rfl).trans hgt);rcases hke with a | b | c' | d
                 . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
                 . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans b)
                 . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans c'))
                 . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
               . by_cases mq:c.val=m+1
                 . have fL:c=⟨m+1,iN⟩:=Fin.ext mq;subst fL
                   have hke:=(fy ⟨r.val-3,by omega⟩).2.2.2 ((ag (by dsimp only;try omega) rfl).trans hgt);rcases hke with a | b | c' | d
                   . exact Or.inr (Or.inr (Or.inr ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
                   . exact Or.inl ((ag (by dsimp only;try omega) rfl).trans b)
                   . exact Or.inr (Or.inl ((ag (by dsimp only;try omega) rfl).trans c'))
                   . exact Or.inr (Or.inr (Or.inl ((ag (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
                 . have lU:(r.val-3,c.val-3)∈bl g:=bc.mpr
                     ⟨by omega,by omega,by omega,by omega,(ag (by dsimp only;try omega) (by dsimp only;try omega)).trans hgt⟩
                   have hq:=lu (r.val-3,c.val-3) lU;rw [← aD g r c (by omega) (by omega) (by omega) (by omega)];have ok:((⟨(r.val-3,c.val-3).1+3,by dsimp only;omega⟩,⟨(r.val-3,c.val-3).2+3,by dsimp only;omega⟩):Fin (m+4) × Fin (m+4))=(r,c):=Prod.ext (Fin.ext (by dsimp only;try omega)) (Fin.ext (by dsimp only;try omega));rwa [ok] at hq
lemma fH {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   (bz g∧bK g)↔d5 hm g∧(∀ k:Fin (m-2),(g ⟨2,bj _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,ck _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,bj _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,bj _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,kg _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aV m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aV m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aV m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,bj _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,ck _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,bj _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,bj _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,kg _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aV m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aV m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aV m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))∧(∀ p (hp:p∈bl g),∃ q,bW (⟨p.1+3,by have:=(bc.mp hp).1;omega⟩,⟨p.2+3,by have:=(bc.mp hp).2.1;omega⟩) q∧g q.1 q.2=true):=by
 constructor
 . rintro ⟨hB,hN⟩
   have kE:=(eS hm g).mp hB;have hvm:aq (ak g)=true:=(dl g).mpr
     ⟨(fs g).mp (hN _),(ft g).mp (hN _),(fu g).mp (hN _),(fv g).mp (hN _),kE.1,kE.2.1,kE.2.2.1,kE.2.2.2.1⟩
   obtain ⟨eQ,eC,kG,jJ,hcc0,hcc1,hcc2,hcc3⟩:=gF hm g hN;obtain ⟨fy,lu⟩:=iM hm g hN;exact ⟨⟨hvm,kE.2.2.2.2.1,kE.2.2.2.2.2.1,kE.2.2.2.2.2.2.1,kE.2.2.2.2.2.2.2.1,kE.2.2.2.2.2.2.2.2,g0 hm g hN,gX hm g hN,gY hm g hN,gZ hm g hN,eQ,eC,kG,jJ,hcc0,hcc1,hcc2,hcc3⟩,fy,lu⟩
 . rintro ⟨dO,fy,lu⟩
   have lx:=eU hm g dO;have nr:=ii hm g dO fy lu;obtain ⟨_,_,_,_,e11,e12,e21,e22⟩:=(dl g).mp dO.1;have hB:bz g:=(eS hm g).mpr ⟨e11,e12,e21,e22,dO.2.1,dO.2.2.1,dO.2.2.2.1,dO.2.2.2.2.1,dO.2.2.2.2.2.1⟩;refine ⟨hB,fun p=>?_⟩
   by_cases mU:p.1.val=0∨p.1.val=m+3∨p.2.val=0∨p.2.val=m+3
   . exact lx p mU
   . cases hg:g p.1 p.2
     . exact eE hm g hB nr p.1 p.2 (by omega) (by omega) (by omega) (by omega) hg
     . exact nr p hg
lemma jz {β γ δ ε:Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
   (N:ℕ) (F:ℕ × β × γ × δ × ε->ℤ) :
   (∑ a∈range N,∑ b:β,∑ c:γ,∑ d:δ,∑ e:ε,F (a,b,c,d,e))=∑ x∈range N ×ˢ (univ:Finset β) ×ˢ (univ:Finset γ) ×ˢ
           (univ:Finset δ) ×ˢ (univ:Finset ε),F x:=by
 rw [sum_product];refine sum_congr rfl fun a _=>?_;rw [sum_product];refine sum_congr rfl fun b _=>?_;rw [sum_product];refine sum_congr rfl fun c _=>?_;rw [sum_product]
lemma bY {l m:ℕ} (h:l+2=m) (s:Fin (l+2)->Bool × Bool × Bool) :
   ai h (ai h.symm s)=s:=by funext i;simp [ai]
lemma dB {l m:ℕ} (h:l+2=m) (s:Fin m->Bool × Bool × Bool) :
   ai h.symm (ai h s)=s:=by funext i;simp [ai]
lemma dr {l m:ℕ} (h:l+2=m) {s1 s2:Fin (l+2)->Bool × Bool × Bool}
   (he:ai h.symm s1=ai h.symm s2):s1=s2:=by
 funext i;have:=congrFun he (i.cast h);simpa [ai] using this
lemma eb {m:ℕ} (hm:2≤ m) {ad:ℕ}
   {mT mB mL mR:List aJ}
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   {sT:Fin (mT.length+2)->Bool × Bool × Bool}
   {sB:Fin (mB.length+2)->Bool × Bool × Bool}
   {sL:Fin (mL.length+2)->Bool × Bool × Bool}
   {sR:Fin (mR.length+2)->Bool × Bool × Bool} {ac:ℕ}
   (hxs:dF ad mT mB mL mR sT sB sL sR ac) :
   (ai hmT.symm sT ⟨0,by omega⟩).2.2=(ai hmL.symm sL ⟨0,by omega⟩).2.2∧(ai hmT.symm sT ⟨m-1,by omega⟩).2.2=(ai hmR.symm sR ⟨0,by omega⟩).2.2∧(ai hmB.symm sB ⟨m-1,by omega⟩).2.2=(ai hmR.symm sR ⟨m-1,by omega⟩).2.2∧(ai hmB.symm sB ⟨0,by omega⟩).2.2=(ai hmL.symm sL ⟨m-1,by omega⟩).2.2:=by
 rcases hxs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTL,_,hTR,_,hBR,_,hBL,_⟩;have hT1:(⟨m-1,by omega⟩:Fin m).cast hmT.symm=⟨mT.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hB1:(⟨m-1,by omega⟩:Fin m).cast hmB.symm=⟨mB.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hL1:(⟨m-1,by omega⟩:Fin m).cast hmL.symm=⟨mL.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hR1:(⟨m-1,by omega⟩:Fin m).cast hmR.symm=⟨mR.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);exact ⟨hTL,by simpa [ai,hT1] using hTR,by simpa [ai,hB1,hR1] using hBR,by simpa [ai,hL1] using hBL⟩
abbrev jA (mT mB mL mR:List aJ):Type:=ℕ × (Fin (mT.length+2)->Bool × Bool × Bool) ×
   (Fin (mB.length+2)->Bool × Bool × Bool) ×
   (Fin (mL.length+2)->Bool × Bool × Bool) ×
   (Fin (mR.length+2)->Bool × Bool × Bool)
def je (N:ℕ) (mT mB mL mR:List aJ):Finset (jA mT mB mL mR):=range N ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ
lemma ex {N:ℕ} {mT mB mL mR:List aJ} (x:jA mT mB mL mR) :
   x∈je N mT mB mL mR↔x.1< N:=by
 rcases x with ⟨a,b,c,d,e⟩
 show (a,(b,c,d,e))∈range N ×ˢ _↔a< N
 rw [mem_product,mem_range];simp
open scoped Classical in
lemma iJ {m:ℕ} (hm:2≤ m) (N:ℕ) (hN:N=65536)
   (mT mB mL mR:List aJ)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   (ac:ℕ) (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,p.1< m-2∧p.2< m-2) :
   (∑ x∈(je N mT mB mL mR).filter (fun x=>dF x.1 mT mB mL mR x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ac),((ar mT x.2.1*ar mB x.2.2.1*ar mL x.2.2.2.1*ar mR x.2.2.2.2:ℕ):ℤ))=∑ g∈univ.filter (fun g:Fin (m+4)->Fin (m+4)->Bool=>bl g=S∧dF (ak g) mT mB mL mR
       (ai hmT (bo g)) (ai hmB (bw g))
       (ai hmL (bC g)) (ai hmR (bJ g)) ac),((ar mT (ai hmT (bo g))*ar mB (ai hmB (bw g))*ar mL (ai hmL (bC g))*ar mR (ai hmR (bJ g)):ℕ):ℤ):=by
 classical
 refine sum_bij
   (fun (x:jA mT mB mL mR) _=>bu m hm x.1
     (ai hmT.symm x.2.1) (ai hmB.symm x.2.2.1)
     (ai hmL.symm x.2.2.2.1) (ai hmR.symm x.2.2.2.2) S) ?_ ?_ ?_ ?_
 . intro x hx
   simp only [mem_filter,ex,mem_univ,true_and] at hx ⊢
   obtain ⟨hTL,hTR,hBR,hBL⟩:=eb hm hmT hmB hmL hmR hx.2
   have hrt:=cP hm (hN ▸ hx.1) _ _ _ _ S hS hTL hTR hBR hBL
   rw [hrt.1,hrt.2.1,hrt.2.2.1,hrt.2.2.2.1,hrt.2.2.2.2.1,hrt.2.2.2.2.2,bY hmT,bY hmB,bY hmL,bY hmR]
   exact ⟨rfl,hx.2⟩
 . intro x1 hx1 x2 hx2 heq
   simp only [mem_filter,ex] at hx1 hx2
   obtain ⟨h1TL,h1TR,h1BR,h1BL⟩:=eb hm hmT hmB hmL hmR hx1.2
   obtain ⟨h2TL,h2TR,h2BR,h2BL⟩:=eb hm hmT hmB hmL hmR hx2.2
   have mM:=cP hm (hN ▸ hx1.1) (ai hmT.symm x1.2.1) (ai hmB.symm x1.2.2.1)
     (ai hmL.symm x1.2.2.2.1) (ai hmR.symm x1.2.2.2.2) S hS h1TL h1TR h1BR h1BL
   have mX:=cP hm (hN ▸ hx2.1) (ai hmT.symm x2.2.1) (ai hmB.symm x2.2.2.1)
     (ai hmL.symm x2.2.2.2.1) (ai hmR.symm x2.2.2.2.2) S hS h2TL h2TR h2BR h2BL
   refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
   . rw [← mM.1,← mX.1,heq]
   . exact dr hmT (by rw [← mM.2.1,← mX.2.1,heq])
   . exact dr hmB (by rw [← mM.2.2.1,← mX.2.2.1,heq])
   . exact dr hmL (by rw [← mM.2.2.2.1,← mX.2.2.2.1,heq])
   . exact dr hmR (by rw [← mM.2.2.2.2.1,← mX.2.2.2.2.1,heq])
 . intro g hg
   simp only [mem_filter,mem_univ,true_and] at hg
   refine ⟨(ak g,ai hmT (bo g),ai hmB (bw g),ai hmL (bC g),ai hmR (bJ g)),?_,?_⟩
   . simp only [mem_filter,ex];exact ⟨hN.symm ▸ g5 g,hg.2⟩
   . rw [dB hmT,dB hmB,dB hmL,dB hmR,← hg.1]
     exact gR hm g
 . intro x hx
   simp only [mem_filter,ex] at hx
   obtain ⟨hTL,hTR,hBR,hBL⟩:=eb hm hmT hmB hmL hmR hx.2
   have hrt:=cP hm (hN ▸ hx.1) (ai hmT.symm x.2.1) (ai hmB.symm x.2.2.1)
     (ai hmL.symm x.2.2.2.1) (ai hmR.symm x.2.2.2.2) S hS hTL hTR hBR hBL
   rw [hrt.2.1,hrt.2.2.1,hrt.2.2.2.1,hrt.2.2.2.2.1,bY hmT,bY hmB,bY hmL,bY hmR]
open scoped Classical in
lemma gV {m:ℕ} (hm:2≤ m)
   (hcm:(List.range 65536).filter aq=aY)
   (mT mB mL mR:List aJ)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   (ac:ℕ) (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,p.1< m-2∧p.2< m-2) :
   cK (ba mT) (ba mB) (ba mL) (ba mR) ac=∑ g:Fin (m+4)->Fin (m+4)->Bool,if bl g=S∧dF (ak g) mT mB mL mR
            (ai hmT (bo g)) (ai hmB (bw g))
            (ai hmL (bC g)) (ai hmR (bJ g)) ac
       then ((ar mT (ai hmT (bo g))*ar mB (ai hmB (bw g))*ar mL (ai hmL (bC g))*ar mR (ai hmR (bJ g)):ℕ):ℤ)
       else 0:=by
 classical
 rw [eo hcm mT mB mL mR ac]
 have pm:=jz 65536 (fun x:jA mT mB mL mR=>if dF x.1 mT mB mL mR x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ac then
     ((ar mT x.2.1*ar mB x.2.2.1*ar mL x.2.2.2.1*ar mR x.2.2.2.2:ℕ):ℤ) else 0)
 change (∑ a∈range 65536,∑ b,∑ c,∑ d,∑ e,_)=_
 rw [pm]
 change (∑ x∈je 65536 mT mB mL mR,_)=_
 rw [← sum_filter,← sum_filter]
 exact iJ hm 65536 rfl mT mB mL mR hmT hmB hmL hmR ac S hS
lemma gU {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool)
   (mT mB mL mR:List aJ)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m) (ac:ℕ) (hcE:ac≤ 3)
   (lJ :
     (∀ k:Fin mT.length,bg (mT.get k) (g ⟨1,ck _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,bj _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,bj _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,bj _⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin mB.length,bg (mB.get k) (g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aV m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aV m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aV m⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin mL.length,bg (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,ck _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,bj _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,bj _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,bj _⟩))->(∀ k:Fin mR.length,bg (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aV m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aV m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aV m⟩))->dd g=(g ⟨2,bj _⟩ ⟨2,bj _⟩).toNat+(g ⟨2,bj _⟩ ⟨m+1,aV m⟩).toNat+(g ⟨m+1,aV m⟩ ⟨m+1,aV m⟩).toNat+(g ⟨m+1,aV m⟩ ⟨2,bj _⟩).toNat+al mT (ai hmT (bo g))+al mB (ai hmB (bw g))+al mL (ai hmL (bC g))+al mR (ai hmR (bJ g))+ac) :
   dF (ak g) mT mB mL mR
     (ai hmT (bo g)) (ai hmB (bw g))
     (ai hmL (bC g)) (ai hmR (bJ g)) ac↔(d5 hm g∧dd g≤ 3∧(∀ k:Fin mT.length,bg (mT.get k) (g ⟨1,ck _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,bj _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,bj _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,bj _⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin mB.length,bg (mB.get k) (g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aV m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aV m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aV m⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin mL.length,bg (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,ck _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,bj _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,bj _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,bj _⟩))∧(∀ k:Fin mR.length,bg (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aV m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aV m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aV m⟩))):=by
 set tc:=(g ⟨2,bj _⟩ ⟨2,bj _⟩).toNat+(g ⟨2,bj _⟩ ⟨m+1,aV m⟩).toNat+(g ⟨m+1,aV m⟩ ⟨m+1,aV m⟩).toNat+(g ⟨m+1,aV m⟩ ⟨2,bj _⟩).toNat+al mT (ai hmT (bo g))+al mB (ai hmB (bw g))+al mL (ai hmL (bC g))+al mR (ai hmR (bJ g))
 unfold dF d5;simp only [jb,jc,gp hm];have nN:(⟨mT.length+1,by omega⟩:Fin (mT.length+2)).cast hmT=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nS:(⟨mB.length+1,by omega⟩:Fin (mB.length+2)).cast hmB=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nK:(⟨mL.length+1,by omega⟩:Fin (mL.length+2)).cast hmL=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nQ:(⟨mR.length+1,by omega⟩:Fin (mR.length+2)).cast hmR=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have oR:(⟨mT.length,by omega⟩:Fin (mT.length+2)).cast hmT=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have oK:(⟨mB.length,by omega⟩:Fin (mB.length+2)).cast hmB=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have pd:(⟨mL.length,by omega⟩:Fin (mL.length+2)).cast hmL=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have oy:(⟨mR.length,by omega⟩:Fin (mR.length+2)).cast hmR=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have h0T:(⟨0,by omega⟩:Fin (mT.length+2)).cast hmT=⟨0,by omega⟩:=rfl;have h0B:(⟨0,by omega⟩:Fin (mB.length+2)).cast hmB=⟨0,by omega⟩:=rfl;have h0L:(⟨0,by omega⟩:Fin (mL.length+2)).cast hmL=⟨0,by omega⟩:=rfl;have h0R:(⟨0,by omega⟩:Fin (mR.length+2)).cast hmR=⟨0,by omega⟩:=rfl;have h1T:(⟨1,by omega⟩:Fin (mT.length+2)).cast hmT=⟨1,by omega⟩:=rfl;have h1B:(⟨1,by omega⟩:Fin (mB.length+2)).cast hmB=⟨1,by omega⟩:=rfl;have h1L:(⟨1,by omega⟩:Fin (mL.length+2)).cast hmL=⟨1,by omega⟩:=rfl;have h1R:(⟨1,by omega⟩:Fin (mR.length+2)).cast hmR=⟨1,by omega⟩:=rfl;simp only [ai,nN,nS,nK,nQ,oR,oK,pd,oy,h0T,h0B,h0L,h0R,h1T,h1B,h1L,h1R];have mj:(bo g ⟨0,by omega⟩).2.2=(bC g ⟨0,by omega⟩).2.2:=rfl
 have mW:(bo g ⟨m-1,by omega⟩).2.2=(bJ g ⟨0,by omega⟩).2.2:=by
   simp only [bo,bJ];exact congrArg₂ g (Fin.ext rfl) (Fin.ext (by dsimp only;try omega))
 have mS:(bw g ⟨m-1,by omega⟩).2.2=(bJ g ⟨m-1,by omega⟩).2.2:=by
   simp only [bw,bJ];exact congrArg₂ g (Fin.ext (by dsimp only;try omega)) (Fin.ext (by dsimp only;try omega))
 have mw:(bw g ⟨0,by omega⟩).2.2=(bC g ⟨m-1,by omega⟩).2.2:=by
   simp only [bw,bC];exact congrArg₂ g (Fin.ext (by dsimp only;try omega)) (Fin.ext rfl)
 have nY:(bo g ⟨0,by omega⟩).2.2.toNat+(bo g ⟨m-1,by omega⟩).2.2.toNat+(bw g ⟨m-1,by omega⟩).2.2.toNat+(bw g ⟨0,by omega⟩).2.2.toNat+al mT (ai hmT (bo g))+al mB (ai hmB (bw g))+al mL (ai hmL (bC g))+al mR (ai hmR (bJ g))=tc:=by
   dsimp only [tc,bo,bw];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aV m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1]
 have qb:(∀ k:Fin mT.length,bg (mT.get k) (bo g ⟨k.val+1,by omega⟩).2.1
     (bo g ⟨k.val+1,by omega⟩).2.2 (bo g ⟨k.val,by omega⟩).2.2 (bo g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mT.length,bg (mT.get k) (g ⟨1,ck _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,bj _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,bj _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,bj _⟩ ⟨k.val+4,by omega⟩)):=Iff.rfl
 have pJ:(∀ k:Fin mB.length,bg (mB.get k) (bw g ⟨k.val+1,by omega⟩).2.1
     (bw g ⟨k.val+1,by omega⟩).2.2 (bw g ⟨k.val,by omega⟩).2.2 (bw g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mB.length,bg (mB.get k) (g ⟨m+2,bS m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aV m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aV m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aV m⟩ ⟨k.val+4,by omega⟩)):=Iff.rfl
 have qd:(∀ k:Fin mL.length,bg (mL.get k) (bC g ⟨k.val+1,by omega⟩).2.1
     (bC g ⟨k.val+1,by omega⟩).2.2 (bC g ⟨k.val,by omega⟩).2.2 (bC g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mL.length,bg (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,ck _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,bj _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,bj _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,bj _⟩)):=Iff.rfl
 have pv:(∀ k:Fin mR.length,bg (mR.get k) (bJ g ⟨k.val+1,by omega⟩).2.1
     (bJ g ⟨k.val+1,by omega⟩).2.2 (bJ g ⟨k.val,by omega⟩).2.2 (bJ g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mR.length,bg (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bS m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aV m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aV m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aV m⟩)):=Iff.rfl
 simp only [nY];simp only [mj,mW,mS,mw,true_and,qb,pJ,qd,pv];constructor
 . rintro ⟨h1,h2,h3,h4,h5,h6,h7,⟨h8a,h8b⟩,⟨h9a,h9b⟩,⟨h10a,h10b⟩,⟨h11a,h11b⟩,eC,h13,h14,h15,h16,h17,h18,h19⟩
   have hc:=lJ h8b h9b h10b h11b;refine ⟨⟨h1,by omega,h4,h5,h6,h7,h8a,h9a,h10a,h11a,eC,h13,h14,h15,h16,h17,h18,h19⟩,by omega,h8b,h9b,h10b,h11b⟩
 . rintro ⟨⟨h1,h2,h4,h5,h6,h7,h8a,h9a,h10a,h11a,eC,h13,h14,h15,h16,h17,h18,h19⟩,hle3,h8b,h9b,h10b,h11b⟩
   have hc:=lJ h8b h9b h10b h11b;refine ⟨h1,by omega,by omega,h4,h5,h6,h7,⟨h8a,h8b⟩,⟨h9a,h9b⟩,⟨h10a,h10b⟩,⟨h11a,h11b⟩,eC,h13,h14,h15,h16,h17,h18,h19⟩
open scoped Classical in
noncomputable def cN (m:ℕ) (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop):ℤ:=∑ g:Fin (m+4)->Fin (m+4)->Bool,if bz g∧bK g∧dd g≤ 3∧P g then 1 else 0
lemma jk {m:ℕ} (P Q:(Fin (m+4)->Fin (m+4)->Bool)->Prop)
   (h:∀ g,bz g->bK g->dd g≤ 3->(P g↔Q g)) :
   cN m P=cN m Q:=by
 classical
 unfold cN;refine sum_congr rfl fun g _=>?_
 by_cases dO:bz g∧bK g∧dd g≤ 3
 . simp [dO,h g dO.1 dO.2.1 dO.2.2]
 . rw [if_neg (fun hx=>dO ⟨hx.1,hx.2.1,hx.2.2.1⟩),if_neg (fun hx=>dO ⟨hx.1,hx.2.1,hx.2.2.1⟩)]
def aQ (k:ℕ):List aJ:=List.replicate k .plain
lemma cf (k:ℕ):(aQ k).length=k:=List.length_replicate
lemma fj (k:ℕ) (i:Fin (aQ k).length):(aQ k).get i=.plain:=by
 rw [List.get_eq_getElem];simp [aQ]
lemma fT (k:ℕ) (md:aJ) (h:md≠.int2zReq) :
   cu (List.replicate k md)=1:=by
 induction k with
 | zero=>rfl
 | succ k ih=>unfold cu at ih ⊢;cases md <;> simp_all
lemma ja (k:ℕ):cu (aQ k)=1:=fT k .plain (by decide)
lemma gC {aa:List aJ} (h:∀ k:Fin aa.length,aa.get k≠.int2zReq)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):ar aa s=1:=by
 unfold ar;refine prod_eq_one fun k _=>?_;have hk:=h k
 cases hmd:aa.get k <;> simp_all [jH]
lemma j0 (k:ℕ) (s:Fin ((aQ k).length+2)->Bool × Bool × Bool) :
   ar (aQ k) s=1:=gC (fun i=>by rw [fj];decide) s
lemma ez {m:ℕ} (hm:2≤ m) (s:Fin m->Bool × Bool × Bool) :
   al (aQ (m-2)) (ai (by rw [cf];omega) s)=∑ k:Fin (m-2),(s ⟨k.val+1,by omega⟩).2.2.toNat:=by
 unfold al ai;refine Fintype.sum_equiv (finCongr (cf (m-2))) _ _ fun k=>?_;rw [fj];rfl
lemma j3 {m:ℕ} (hm:2≤ m)
   (hcm:(List.range 65536).filter aq=aY) :
   cN m (fun g=>bl g=∅)=cK (ba (aQ (m-2))) (ba (aQ (m-2)))
       (ba (aQ (m-2))) (ba (aQ (m-2))) 0:=by
 classical
 have fJ:(aQ (m-2)).length+2=m:=by rw [cf];omega
 rw [gV hm hcm _ _ _ _ fJ fJ fJ fJ 0 ∅ (fun p hp=>by simp at hp)];unfold cN;refine sum_congr rfl fun g _=>?_;simp only [j0,mul_one,Nat.cast_one]
 by_cases mn:bl g=∅
 . have lJ:dd g=(g ⟨2,bj _⟩ ⟨2,bj _⟩).toNat+(g ⟨2,bj _⟩ ⟨m+1,aV m⟩).toNat+(g ⟨m+1,aV m⟩ ⟨m+1,aV m⟩).toNat+(g ⟨m+1,aV m⟩ ⟨2,bj _⟩).toNat+al (aQ (m-2)) (ai fJ (bo g))+al (aQ (m-2)) (ai fJ (bw g))+al (aQ (m-2)) (ai fJ (bC g))+al (aQ (m-2)) (ai fJ (bJ g))+0:=by
     rw [fq hm g,mn,card_empty,add_zero,add_zero];rw [ez hm,ez hm,ez hm,ez hm];rfl
   have mF:(bz g∧bK g∧dd g≤ 3∧bl g=∅)↔(bl g=∅∧dF (ak g) (aQ (m-2)) (aQ (m-2))
         (aQ (m-2)) (aQ (m-2)) (ai fJ (bo g))
         (ai fJ (bw g)) (ai fJ (bC g)) (ai fJ (bJ g)) 0):=by
     rw [gU hm g _ _ _ _ fJ fJ fJ fJ 0 (by omega) (fun _ _ _ _=>lJ)];rw [← and_assoc,fH hm g]
     have jD:∀ r c:ℕ,r< m-2->c< m-2->∀ (h1:r+3< m+4) (h2:c+3< m+4),g ⟨r+3,h1⟩ ⟨c+3,h2⟩=false:=by
       intro r c hr hc h1 h2
       cases hg:g ⟨r+3,h1⟩ ⟨c+3,h2⟩ with
       | false=>rfl
       | true=>
           exfalso;have:(r,c)∈bl g:=bc.mpr ⟨hr,hc,h1,h2,hg⟩;rw [mn] at this;exact notMem_empty _ this
     simp only [mn,true_and,and_true,notMem_empty,IsEmpty.forall_iff,fj,bg];constructor
     . rintro ⟨⟨dO,hcb,_⟩,hc3⟩
       refine ⟨dO,hc3,?_,?_,?_,?_⟩
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=cf (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=jD 0 k.val (by omega) hk (by omega) (by omega);simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=cf (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=jD (m-3) k.val (by omega) hk (by omega) (by omega)
           have nD:(⟨m-3+3,by omega⟩:Fin (m+4))=⟨m,by omega⟩:=Fin.ext (by dsimp;omega);rw [nD] at this;simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=cf (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.1 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=jD k.val 0 hk (by omega) (by omega) (by omega);simp [this] at d
       . intro k hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=cf (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.2 hgt with a | b | c | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c)
         . exfalso;have:=jD k.val (m-3) hk (by omega) (by omega) (by omega)
           have nD:(⟨m-3+3,by omega⟩:Fin (m+4))=⟨m,by omega⟩:=Fin.ext (by dsimp;omega);rw [nD] at this;simp [this] at d
     . rintro ⟨dO,hc3,hT,hB,hL,hR⟩
       refine ⟨⟨dO,fun k=>?_,fun _=>trivial⟩,hc3⟩;have hk:k.val< (aQ (m-2)).length:=by rw [cf];exact k.isLt
       exact ⟨fun h=>by rcases hT ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hB ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hL ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c)),fun h=>by rcases hR ⟨k.val,hk⟩ h with a | b | c;exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c))⟩
   by_cases h:bz g∧bK g∧dd g≤ 3∧bl g=∅
   . rw [if_pos h,if_pos (mF.mp h)]
   . rw [if_neg h,if_neg (mt mF.mpr h)]
 . rw [if_neg (fun h=>mn h.2.2.2),if_neg (fun h=>mn h.1)]
lemma kH {r3 r2 r1 r0:ℕ} (h3:r3< 16) (h2:r2< 16) (h1:r1< 16) (h0:r0< 16) :
   let ad:=16*(16*(16*r3+r2)+r1)+r0
   (ab ad 0 0,ab ad 0 1,ab ad 0 2,ab ad 0 3)=cC r0∧(ab ad 1 0,ab ad 1 1,ab ad 1 2,ab ad 1 3)=cC r1∧(ab ad 2 0,ab ad 2 1,ab ad 2 2,ab ad 2 3)=cC r2∧(ab ad 3 0,ab ad 3 1,ab ad 3 2,ab ad 3 3)=cC r3:=by
 have hb:∀ r< 16,cC r=(r % 2,r / 2 % 2,r / 4 % 2,r / 8 % 2):=by
   intro r hr;interval_cases r <;> rfl
 rw [hb r0 h0,hb r1 h1,hb r2 h2,hb r3 h3];unfold ab ma;simp only [aC,cM,hV,hX,Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩⟩
lemma dj {r3 r2 r1 r0:ℕ} (h3:r3< 16) (h2:r2< 16) (h1:r1< 16) (h0:r0< 16) :
   aq (16*(16*(16*r3+r2)+r1)+r0)=(kI r3 r2&&kJ r3 r2 r1&&mc r3 r2 r1 r0):=by
 have hc:=kH h3 h2 h1 h0;dsimp only at hc;obtain ⟨e0,e1,e2,e3⟩:=hc;unfold aq ao kI kJ mc gK
 generalize cC r0=t0 at e0 ⊢
 generalize cC r1=t1 at e1 ⊢
 generalize cC r2=t2 at e2 ⊢
 generalize cC r3=t3 at e3 ⊢
 rcases t0 with ⟨a0,a1,a2,a3⟩;rcases t1 with ⟨b0,b1,b2,b3⟩;rcases t2 with ⟨c0,c1,c2,c3⟩;rcases t3 with ⟨d0,d1,d2,d3⟩;simp only [Prod.mk.injEq] at e0 e1 e2 e3;simp only [e0.1,e0.2.1,e0.2.2.1,e0.2.2.2,e1.1,e1.2.1,e1.2.2.1,e1.2.2.2,e2.1,e2.2.1,e2.2.2.1,e2.2.2.2,e3.1,e3.2.1,e3.2.2.1,e3.2.2.2];apply Bool.eq_iff_iff.mpr;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,aC];constructor
 . rintro ⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩
   exact ⟨⟨⟨hC,hD⟩,by omega,by omega⟩,⟨⟨⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩⟩
 . rintro ⟨⟨⟨hC,hD⟩,_,_⟩,⟨⟨⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩⟩
   exact ⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩
lemma f7 (k:ℕ) :
   List.range (16*k)=(List.range k).flatMap fun q=>(List.range 16).map fun r=>16*q+r:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [Nat.mul_succ,List.range_add,ih,List.range_succ (n:=k),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
theorem gs:((List.range 65536).filter aq)=aY:=by
 rw [← jV]
 have h65:List.range 65536=(List.range 16).flatMap fun r3=>(List.range 16).flatMap fun r2=>(List.range 16).flatMap fun r1=>(List.range 16).map fun r0=>16*(16*(16*r3+r2)+r1)+r0:=by
   rw [show 65536=16*4096 by rfl,f7,
       show 4096=16*256 by rfl,f7,
       show 256=16*16 by rfl,f7]
   simp only [List.flatMap_assoc,List.flatMap_map]
 rw [h65,List.filter_flatMap];unfold g4;refine List.flatMap_congr fun r3 hr3=>?_;rw [List.mem_range] at hr3;rw [List.filter_flatMap];refine List.flatMap_congr fun r2 hr2=>?_;rw [List.mem_range] at hr2
 by_cases hb:kI r3 r2=true
 . rw [if_pos hb,List.filter_flatMap]
   refine List.flatMap_congr fun r1 hr1=>?_;rw [List.mem_range] at hr1
   by_cases hm:kJ r3 r2 r1=true
   . rw [if_pos hm,List.filter_map]
     exact congrArg (List.map fun r0=>16*(16*(16*r3+r2)+r1)+r0)
       (List.filter_congr fun r0 hr0=>by
         rw [List.mem_range] at hr0;simp only [Function.comp_def,dj hr3 hr2 hr1 hr0,hb,hm,Bool.true_and])
   . have hmf:kJ r3 r2 r1=false:=Bool.eq_false_iff.mpr hm
     rw [if_neg hm,List.filter_map]
     suffices h:List.filter (aq ∘ fun r0=>16*(16*(16*r3+r2)+r1)+r0) (List.range 16)=[] by
       rw [h];rfl
     rw [List.filter_eq_nil_iff];intro r0 hr0;rw [List.mem_range] at hr0;simp [dj hr3 hr2 hr1 hr0,hmf]
 . have hbf:kI r3 r2=false:=Bool.eq_false_iff.mpr hb
   rw [if_neg hb,List.filter_flatMap]
   suffices h:∀ r1∈List.range 16,((List.range 16).map fun r0=>16*(16*(16*r3+r2)+r1)+r0).filter aq=[] by
     rw [List.flatMap_eq_nil_iff];exact h
   intro r1 hr1;rw [List.mem_range] at hr1;rw [List.filter_map]
   suffices h0:List.filter (aq ∘ fun r0=>16*(16*(16*r3+r2)+r1)+r0) (List.range 16)=[] by
     rw [h0];rfl
   rw [List.filter_eq_nil_iff];intro r0 hr0;rw [List.mem_range] at hr0;simp [dj hr3 hr2 hr1 hr0,hbf]
lemma dA {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool) :
   bz x↔BlockSums (m+2) 5 (fun r c=>(x r c).toNat):=by
 have lN:∀ r c:ℕ,(∑ p∈univ.filter (fun p:Fin (m+4) × Fin (m+4)=>r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)),(x p.1 p.2).toNat)=(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)∧x p.1 p.2=true)).card:=by
   intro r c;rw [card_eq_sum_ones,sum_filter,sum_filter];refine sum_congr rfl fun p _=>?_
   by_cases hp:r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)
   . cases x p.1 p.2 <;> simp [hp]
   . have pP:¬(r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)∧x p.1 p.2=true):=fun h=>hp ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
     rw [if_neg hp,if_neg pP]
 constructor
 . intro h r c hr hc
   rw [lN];have h':=h ⟨r,by omega⟩ ⟨c,by omega⟩;rwa [show m+4-2=m+2 by omega] at h'
 . intro h r c
   rw [show m+4-2=m+2 by omega,← lN];exact h r.val c.val (by omega) (by omega)
lemma gm {m:ℕ} (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop) :
   (Nat.card {x:Fin (m+4)->Fin (m+4)->Bool //
     BlockSums (m+2) 5 (fun r c=>(x r c).toNat)∧(∀ p:Fin (m+4) × Fin (m+4),∃ q,Adj p q∧x q.1 q.2=x p.1 p.2)∧(univ.filter fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧x p.1 p.2=true).card≤ 3∧P x}:ℤ)=cN m P:=by
 classical
 rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum];unfold cN;refine sum_congr rfl fun g _=>?_;have mF:(BlockSums (m+2) 5 (fun r c=>(g r c).toNat)∧(∀ p:Fin (m+4) × Fin (m+4),∃ q,Adj p q∧g q.1 q.2=g p.1 p.2)∧(univ.filter fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧g p.1 p.2=true).card≤ 3∧P g)↔(bz g∧bK g∧dd g≤ 3∧P g):=⟨fun ⟨hB,hN,hc,hP⟩=>⟨(dA g).mpr hB,hN,hc,hP⟩,fun ⟨hB,hN,hc,hP⟩=>⟨(dA g).mp hB,hN,hc,hP⟩⟩
 by_cases h:bz g∧bK g∧dd g≤ 3∧P g
 . rw [if_pos (mF.mpr h),if_pos h];rfl
 . rw [if_neg (mt mF.mp h),if_neg h];rfl
lemma hO {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (bl g).card=(univ.filter fun p:Fin (m+4) × Fin (m+4)=>3≤ p.1.val∧p.1.val< m+1∧3≤ p.2.val∧p.2.val< m+1∧g p.1 p.2=true).card:=by
 refine card_bij
   (fun p hp=>(⟨p.1+3,by have:=(bc.mp hp).1;omega⟩,⟨p.2+3,by have:=(bc.mp hp).2.1;omega⟩)) ?_ ?_ ?_
 . intro p hp
   obtain ⟨h1,h2,_,_,hg⟩:=bc.mp hp;simp only [mem_filter,mem_univ,true_and];exact ⟨by omega,by omega,by omega,by omega,hg⟩
 . intro p1 hp1 p2 hp2 heq
   have h1:=congrArg (fun q:Fin (m+4) × Fin (m+4)=>q.1.val) heq;have h2:=congrArg (fun q:Fin (m+4) × Fin (m+4)=>q.2.val) heq;dsimp only at h1 h2;exact Prod.ext (by omega) (by omega)
 . intro q hq
   simp only [mem_filter,mem_univ,true_and] at hq;refine ⟨(q.1.val-3,q.2.val-3),bc.mpr ⟨by omega,by omega,by omega,by omega,?_⟩,?_⟩
   . convert hq.2.2.2.2 using 2 <;> (ext;dsimp only;omega)
   . exact Prod.ext (Fin.ext (by dsimp only;omega)) (Fin.ext (by dsimp only;omega))
lemma iy (tp:bX)
   (FP:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (qm:bR tp) (im:dD tp=true)
   (lY:cw tp FP 0) :
   cK FP FP FP FP 0=eg fd tp tp tp tp 0:=by
 rw [ho tp 0 (by omega) qm (f6 im),gv tp tp tp tp _ _ _ _ 0 (by omega) lY lY lY lY]
lemma fn {m:ℕ} (hm4:4≤ m) (nP:m≤ 15)
   (hcm:(List.range 65536).filter aq=aY)
   (a:dh) (n6:∀ bQ bO,cg bQ bO (m-2) (bL a bQ bO))
   (im:(dY a).2=true) :
   cN m (fun g=>bl g=∅)=(dY a).1:=by
 rw [j3 (by omega) hcm];have ny:∀ {d:ℕ} (k:ℕ),k≤ d->m ^ k≤ 15 ^ d:=fun {d} k hk=>
   calc m ^ k≤ 15 ^ k:=Nat.pow_le_pow_left nP k
     _≤ 15 ^ d:=Nat.pow_le_pow_right (by omega) hk
 have lY:cw (da a (fun r=>dH r.vp)) (ba (aQ (m-2))) 0:=by
   intro bQ c9 bO cS a0 a1 ec ha hec _;refine hh a (fun r=>dH r.vp) (ba (aQ (m-2)))
     (fun nf nL ng nZ=>?_) (fun nf nL ng nZ x y z hxyz=>?_)
     bQ c9 bO cS (by omega) (by omega)
   . rw [n6 nf ng,gP]
     exact congrArg au (funext fun x=>funext fun y=>funext fun z=>c6 nf nL ng nZ (aQ (m-2)) x y z)
   . rw [← c6]
     calc dx (c7 (aQ (m-2)) (de nf ng)) nL nZ x y z
        ≤ cu (aQ (m-2))*((aQ (m-2)).length+2) ^ (x+y+z):=gn ..
       _=1*m ^ (x+y+z):=by rw [ja,cf,show m-2+2=m by omega]
       _≤ 1*15 ^ 5:=Nat.mul_le_mul_left 1 (ny _ hxyz)
       _< B1:=by decide
 dsimp only [dY] at im ⊢;exact iy
   (da a (fun r=>dH r.vp))
   (ba (aQ (m-2)))
   (gh a _) im lY
lemma aU {m j:ℕ} {v:ℤ}
   (hm4:4≤ m) (nP:m≤ 15) (hj:j=m-3)
   (he:dY (er j cQ)=(v,true)) :
   cN m (fun g=>bl g=∅)=v:=by
 rw [hj] at he;have h1:=fn hm4 nP gs (er (m-3) cQ)
   (fun bQ bO=>by have h:=ig (m-3) bQ bO;rwa [show m-3+1=m-2 by omega] at h)
   (congrArg Prod.snd he)
 rw [h1,he]
private theorem solution_aux:OMA.R_oeis_a146126_R2_H3_R1.H4:=by
 intro i;dsimp only;rw [gm];have pV:cN (i.val+4) (fun x=>(univ.filter fun p:Fin (i.val+4+4) × Fin (i.val+4+4)=>3≤ p.1.val∧p.1.val< i.val+4+1∧3≤ p.2.val∧p.2.val< i.val+4+1∧x p.1 p.2=true)=∅)=cN (i.val+4) (fun g=>bl g=∅):=jk _ _ fun g _ _ _=>by rw [← card_eq_zero,← hO,card_eq_zero]
 rw [pV]
 fin_cases i
 . exact aU (by omega) (by omega) rfl lj
 . exact aU (by omega) (by omega) rfl lk
 . exact aU (by omega) (by omega) rfl ll
 . exact aU (by omega) (by omega) rfl lm
 . exact aU (by omega) (by omega) rfl ln
 . exact aU (by omega) (by omega) rfl lo
 . exact aU (by omega) (by omega) rfl kN
 . exact aU (by omega) (by omega) rfl kO
 . exact aU (by omega) (by omega) rfl kP
 . exact aU (by omega) (by omega) rfl kQ
 . exact aU (by omega) (by omega) rfl kR
 . exact aU (by omega) (by omega) rfl kS
end OMA.P_oeis_a146126_R2_H3_R1_H4
theorem OMA.solution : OMA.R_oeis_a146126_R2_H3_R1.H4 := OMA.P_oeis_a146126_R2_H3_R1_H4.solution_aux
