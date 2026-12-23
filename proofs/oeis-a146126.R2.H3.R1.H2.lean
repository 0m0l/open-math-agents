import OMAReductions.R_oeis_a146126_R2_H3_R1

/-!
# Proof of `oeis-a146126.R2.H3.R1.H2` for OEIS A146126

Proves the exact canonical `k_int = 1` counts for `m = 4, ..., 15` via verified
transfer-matrix DP and 4-corner inclusion-exclusion.
-/

namespace OMA.P_oeis_a146126_R2_H3_R1_H2
open OMA.S_oeis_a146126 Finset
def B1:Nat:=1048576
def B6:Nat:=1329227995784915872903807060280344576
def B7:Nat:=1393796574908163946345982392040522594123776
structure bd where (l0 l1 l2 l3 l4 l5:Nat)
def bd.zero:bd:=⟨0,0,0,0,0,0⟩
def bd.add (a b:bd):bd:=⟨Nat.add a.l0 b.l0,Nat.add a.l1 b.l1,Nat.add a.l2 b.l2,Nat.add a.l3 b.l3,Nat.add a.l4 b.l4,Nat.add a.l5 b.l5⟩
def bd.scale (c:Nat) (a:bd):bd:=⟨Nat.mul c a.l0,Nat.mul c a.l1,Nat.mul c a.l2,Nat.mul c a.l3,Nat.mul c a.l4,Nat.mul c a.l5⟩
def bd.isZero4 (v:bd):Bool:=Nat.beq (Nat.add (Nat.add v.l0 v.l1) (Nat.add v.l2 v.l3)) 0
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
abbrev kM:=bd.sh1_0
abbrev eA:=bd.sh1_1
abbrev es:=bd.sh1_2
abbrev j8:=bd.sh2_1
abbrev jw:=bd.sh2_2
abbrev gY:=bd.sh2_3
abbrev ng:=bd.sh3_3
structure cU where (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16:bd)
def cU.zero:cU:=⟨lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ,lZ⟩
def cU.add (a b:cU):cU:=⟨lA a.s0 b.s0,lA a.s1 b.s1,lA a.s2 b.s2,lA a.s3 b.s3,lA a.s4 b.s4,lA a.s5 b.s5,lA a.s6 b.s6,lA a.s7 b.s7,lA a.s8 b.s8,lA a.s9 b.s9,lA a.s10 b.s10,lA a.s11 b.s11,lA a.s12 b.s12,lA a.s13 b.s13,lA a.s14 b.s14,lA a.s15 b.s15,lA a.s16 b.s16⟩
structure kh (α:Type) where (x0 x1 x2:α)
structure oZ (α:Type) where (x0 x1 x2 x3 x4 x5:α)
structure gH (α:Type) where (x0 x1 x2 x3 x4 x5 x6:α)
def gH.get {α:Type} (a:gH α):Nat->α | 0=>a.x0 | 1=>a.x1 | 2=>a.x2 | 3=>a.x3 | 4=>a.x4 | 5=>a.x5 | _=>a.x6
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
structure bh where (c0 c1 c2 c3:Nat)
def bh.zero:bh:=⟨0,0,0,0⟩
def bh.beq (a b:bh):Bool:=Nat.beq a.c0 b.c0&&Nat.beq a.c1 b.c1&&Nat.beq a.c2 b.c2&&Nat.beq a.c3 b.c3
def bh.sum4 (p:bh):Nat:=Nat.add (Nat.add p.c0 p.c1) (Nat.add p.c2 p.c3)
def cn.zeroPoly:cn bh:=⟨bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero⟩
structure be where
 nz:Bool
 (m00 m01 m02 m10 m11 m12 m20 m21 m22:bh)
def be.zero:be:=⟨false,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero⟩
def cN (a00 a01 a02 a10 a11 a12 a20 a21 a22:bh):be:=⟨!(Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add a00.sum4 a01.sum4) a02.sum4) a10.sum4) a11.sum4) a12.sum4) a20.sum4) a21.sum4) a22.sum4) 0),a00,a01,a02,a10,a11,a12,a20,a21,a22⟩
def be.beqTrans (a b:be):Bool:=a.m00.beq b.m00&&a.m01.beq b.m10&&a.m02.beq b.m20&&a.m10.beq b.m01&&a.m11.beq b.m11&&a.m12.beq b.m21&&a.m20.beq b.m02&&a.m21.beq b.m12&&a.m22.beq b.m22
def cn.zeroMat3:cn be:=⟨be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero,be.zero⟩
def cn.beqTransMat3 (a b:cn be):Bool:=a.x0.beqTrans b.x0&&a.x1.beqTrans b.x1&&a.x2.beqTrans b.x2&&a.x3.beqTrans b.x3&&a.x4.beqTrans b.x4&&a.x5.beqTrans b.x5&&a.x6.beqTrans b.x6&&a.x7.beqTrans b.x7&&a.x8.beqTrans b.x8&&a.x9.beqTrans b.x9&&a.x10.beqTrans b.x10&&a.x11.beqTrans b.x11&&a.x12.beqTrans b.x12&&a.x13.beqTrans b.x13&&a.x14.beqTrans b.x14&&a.x15.beqTrans b.x15&&a.x16.beqTrans b.x16&&a.x17.beqTrans b.x17&&a.x18.beqTrans b.x18&&a.x19.beqTrans b.x19&&a.x20.beqTrans b.x20
def gK (r:Nat):Nat × Nat:=if Nat.beq r 0 then (0,0) else (Nat.mod r B1,Nat.div r B1)
def iS (r:Nat):Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0) else let t:=Nat.div r B1;(Nat.mod r B1,Nat.mod t B1,Nat.div t B1)
def jT (r:Nat):Nat × Nat × Nat × Nat:=if Nat.beq r 0 then (0,0,0,0) else let t1:=Nat.div r B1;let t2:=Nat.div t1 B1;(Nat.mod r B1,Nat.mod t1 B1,Nat.mod t2 B1,Nat.div t2 B1)
def ld (x:Nat):Nat × Nat × Nat:=if Nat.beq x 0 then (0,0,0) else let r0:=gK (Nat.mod x B6);(r0.1,r0.2,Nat.div x B6)
def lf (x:Nat):oZ Nat:=if Nat.beq x 0 then ⟨0,0,0,0,0,0⟩ else let r0:=iS (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then ⟨r0.1,r0.2.1,r0.2.2,0,0,0⟩ else let r1:=gK (Nat.mod q1 B6);⟨r0.1,r0.2.1,r0.2.2,r1.1,r1.2,Nat.div q1 B6⟩
def lg (x:Nat):(Nat × Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat) × Nat:=if Nat.beq x 0 then ((0,0,0,0),(0,0,0),(0,0),0) else let r0:=jT (Nat.mod x B6);let q1:=Nat.div x B6;if Nat.beq q1 0 then (r0,(0,0,0),(0,0),0) else let r1:=iS (Nat.mod q1 B6);let q2:=Nat.div q1 B6;if Nat.beq q2 0 then (r0,r1,(0,0),0) else let r2:=gK (Nat.mod q2 B6);(r0,r1,r2,Nat.div q2 B6)
def co (v:bd):cn bh:=if v.isZero4 then cn.zeroPoly else let p1:=ld v.l1;let p2:=lf v.l2;let p3:=lg v.l3;⟨⟨v.l0,p1.1,0,0⟩,⟨p1.2.1,p2.x1,0,0⟩,⟨p2.x2,p3.1.2.2.1,0,0⟩,⟨p3.1.2.2.2,0,0,0⟩,bh.zero,bh.zero,⟨p1.2.2,p2.x3,0,0⟩,⟨p2.x4,p3.2.1.2.1,0,0⟩,⟨p3.2.1.2.2,0,0,0⟩,bh.zero,bh.zero,⟨p2.x5,p3.2.2.1.1,0,0⟩,⟨p3.2.2.1.2,0,0,0⟩,bh.zero,bh.zero,⟨p3.2.2.2,0,0,0⟩,bh.zero,bh.zero,bh.zero,bh.zero,bh.zero⟩
def eK (v:cU):cU:=⟨lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16,kM (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16),kM (lA (lA (lA (lA v.s0 v.s3) v.s5) v.s9) v.s15),eA (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8),eA (lA v.s0 v.s1),eA (lA v.s15 v.s16),eA (lA v.s9 v.s11),j8 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8),j8 (lA (lA (lA (lA v.s9 v.s11) v.s12) v.s15) v.s16),es (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16),es (lA (lA (lA v.s0 v.s1) v.s3) v.s7),jw (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16),jw (lA (lA v.s9 v.s10) v.s15),jw (lA (lA v.s1 v.s2) v.s7),jw (lA v.s0 v.s3),gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16),ng (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)⟩
def gv (v:cU):cU:=⟨lZ,lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16,lZ,lZ,lZ,lZ,lZ,eA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8),eA (lA (lA (lA (lA v.s9 v.s11) v.s12) v.s15) v.s16),lZ,lZ,es (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16),lZ,es (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7),lZ,lZ,gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)⟩
def gu (v:cU):cU:=⟨lS 2 (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16),kM (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16),lZ,eA (lS 2 (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8)),eA (lS 2 (lA v.s0 v.s1)),eA (lS 2 (lA v.s15 v.s16)),eA (lS 2 (lA v.s9 v.s11)),j8 (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8),j8 (lA (lA (lA (lA v.s9 v.s11) v.s12) v.s15) v.s16),es (lS 2 (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16)),es (lS 2 (lA (lA (lA v.s0 v.s1) v.s3) v.s7)),jw (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16),lZ,jw (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7),lZ,gY (lS 2 (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),ng (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)⟩
def bs (v:cU):gH (kh bd):=⟨⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8) v.s15) v.s16))) (es (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (es (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (es (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eA (lA (lA (lA (lA (lA v.s3 v.s4) v.s5) v.s6) v.s7) v.s8))) (es (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (es (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (es (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (es (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (es (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (es (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16)) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16))) (es (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s13) v.s15) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (es (lA (lA (lA (lA (lA (lA (lA v.s9 v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))) (es (lA (lA (lA (lA v.s11 v.s12) v.s13) v.s14) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16))⟩,⟨lA (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16)) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (eA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16)) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩,⟨lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (es (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s13) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s5) v.s7) v.s8) v.s9) v.s11) v.s12) v.s15) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (es (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16)),lA (lA (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s8) v.s11) v.s12) v.s16) (eA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s5) v.s6) v.s7) v.s8))) (es (lA (lA (lA (lA (lA (lA (lA v.s1 v.s2) v.s7) v.s11) v.s12) v.s13) v.s14) v.s16))) (gY (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA (lA v.s0 v.s1) v.s2) v.s3) v.s4) v.s7) v.s9) v.s10) v.s11) v.s12) v.s13) v.s14) v.s15) v.s16))⟩⟩
def jf (brLi bE:Nat):cU:=match brLi,bE with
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
| _,_=>cU.zero
abbrev bW:=gH (gH (cn be))
def cm (a0 a1 a2:kh bd):cn be:=if a0.x0.isZero4&&a0.x1.isZero4&&a0.x2.isZero4&&a1.x0.isZero4&&a1.x1.isZero4&&a1.x2.isZero4&&a2.x0.isZero4&&a2.x1.isZero4&&a2.x2.isZero4 then cn.zeroMat3 else let u00:=co a0.x0;let u01:=co a0.x1;let u02:=co a0.x2;let u10:=co a1.x0;let u11:=co a1.x1;let u12:=co a1.x2;let u20:=co a2.x0;let u21:=co a2.x1;let u22:=co a2.x2;⟨cN u00.x0 u01.x0 u02.x0 u10.x0 u11.x0 u12.x0 u20.x0 u21.x0 u22.x0,cN u00.x1 u01.x1 u02.x1 u10.x1 u11.x1 u12.x1 u20.x1 u21.x1 u22.x1,cN u00.x2 u01.x2 u02.x2 u10.x2 u11.x2 u12.x2 u20.x2 u21.x2 u22.x2,cN u00.x3 u01.x3 u02.x3 u10.x3 u11.x3 u12.x3 u20.x3 u21.x3 u22.x3,be.zero,be.zero,cN u00.x6 u01.x6 u02.x6 u10.x6 u11.x6 u12.x6 u20.x6 u21.x6 u22.x6,cN u00.x7 u01.x7 u02.x7 u10.x7 u11.x7 u12.x7 u20.x7 u21.x7 u22.x7,cN u00.x8 u01.x8 u02.x8 u10.x8 u11.x8 u12.x8 u20.x8 u21.x8 u22.x8,be.zero,be.zero,cN u00.x11 u01.x11 u02.x11 u10.x11 u11.x11 u12.x11 u20.x11 u21.x11 u22.x11,cN u00.x12 u01.x12 u02.x12 u10.x12 u11.x12 u12.x12 u20.x12 u21.x12 u22.x12,be.zero,be.zero,cN u00.x15 u01.x15 u02.x15 u10.x15 u11.x15 u12.x15 u20.x15 u21.x15 u22.x15,be.zero,be.zero,be.zero,be.zero,be.zero⟩
def cC (t:bW):Bool:=((t.get 0).get 0).beqTransMat3 ((t.get 0).get 0)&&((t.get 0).get 1).beqTransMat3 ((t.get 1).get 0)&&((t.get 0).get 2).beqTransMat3 ((t.get 2).get 0)&&((t.get 0).get 3).beqTransMat3 ((t.get 3).get 0)&&((t.get 0).get 4).beqTransMat3 ((t.get 4).get 0)&&((t.get 0).get 5).beqTransMat3 ((t.get 5).get 0)&&((t.get 0).get 6).beqTransMat3 ((t.get 6).get 0)&&((t.get 1).get 1).beqTransMat3 ((t.get 1).get 1)&&((t.get 1).get 2).beqTransMat3 ((t.get 2).get 1)&&((t.get 1).get 3).beqTransMat3 ((t.get 3).get 1)&&((t.get 1).get 4).beqTransMat3 ((t.get 4).get 1)&&((t.get 1).get 5).beqTransMat3 ((t.get 5).get 1)&&((t.get 1).get 6).beqTransMat3 ((t.get 6).get 1)&&((t.get 2).get 2).beqTransMat3 ((t.get 2).get 2)&&((t.get 2).get 3).beqTransMat3 ((t.get 3).get 2)&&((t.get 2).get 4).beqTransMat3 ((t.get 4).get 2)&&((t.get 2).get 5).beqTransMat3 ((t.get 5).get 2)&&((t.get 2).get 6).beqTransMat3 ((t.get 6).get 2)&&((t.get 3).get 3).beqTransMat3 ((t.get 3).get 3)&&((t.get 3).get 4).beqTransMat3 ((t.get 4).get 3)&&((t.get 3).get 5).beqTransMat3 ((t.get 5).get 3)&&((t.get 3).get 6).beqTransMat3 ((t.get 6).get 3)&&((t.get 4).get 4).beqTransMat3 ((t.get 4).get 4)&&((t.get 4).get 5).beqTransMat3 ((t.get 5).get 4)&&((t.get 4).get 6).beqTransMat3 ((t.get 6).get 4)&&((t.get 5).get 5).beqTransMat3 ((t.get 5).get 5)&&((t.get 5).get 6).beqTransMat3 ((t.get 6).get 5)&&((t.get 6).get 6).beqTransMat3 ((t.get 6).get 6)
structure dv where (vp vm1 vm2 vreq v2z:cU)
def aS (brLi bE:Nat):dv:=let v0:=jf brLi bE;⟨eK v0,cU.zero,cU.zero,gv v0,gu v0⟩
def aU (st:dv):dv:=⟨eK st.vp,eK (cU.add st.vm1 st.vm2),gv st.vp,eK st.vreq,eK st.v2z⟩
abbrev dd:=gH (kh dv)
def cS:dd:=⟨⟨aS 0 0,aS 0 1,aS 0 2⟩,⟨aS 1 0,aS 1 1,aS 1 2⟩,⟨aS 2 0,aS 2 1,aS 2 2⟩,⟨aS 3 0,aS 3 1,aS 3 2⟩,⟨aS 4 0,aS 4 1,aS 4 2⟩,⟨aS 5 0,aS 5 1,aS 5 2⟩,⟨aS 6 0,aS 6 1,aS 6 2⟩⟩
def jL (a:dd):dd:=⟨⟨aU a.x0.x0,aU a.x0.x1,aU a.x0.x2⟩,⟨aU a.x1.x0,aU a.x1.x1,aU a.x1.x2⟩,⟨aU a.x2.x0,aU a.x2.x1,aU a.x2.x2⟩,⟨aU a.x3.x0,aU a.x3.x1,aU a.x3.x2⟩,⟨aU a.x4.x0,aU a.x4.x1,aU a.x4.x2⟩,⟨aU a.x5.x0,aU a.x5.x1,aU a.x5.x2⟩,⟨aU a.x6.x0,aU a.x6.x1,aU a.x6.x2⟩⟩
def bm (a:dd) (sel:dv->gH (kh bd)):bW:=let row:=fun (r:kh dv)=>let f0:=sel r.x0;let f1:=sel r.x1;let f2:=sel r.x2;⟨cm f0.x0 f1.x0 f2.x0,cm f0.x1 f1.x1 f2.x1,cm f0.x2 f1.x2 f2.x2,cm f0.x3 f1.x3 f2.x3,cm f0.x4 f1.x4 f2.x4,cm f0.x5 f1.x5 f2.x5,cm f0.x6 f1.x6 f2.x6⟩;⟨row a.x0,row a.x1,row a.x2,row a.x3,row a.x4,row a.x5,row a.x6⟩
def ni:Nat->Nat->(Nat->Nat->Nat)->Nat | 0,acc,_=>acc | k+1,acc,f=>ni k (f k acc) f
structure aK where (s00 s01 i1 i2 j1 j2 k1 k2 l1 l2:Nat)
def aK.zero:aK:=⟨0,0,0,0,0,0,0,0,0,0⟩
def aK.add (a b:aK):aK:=⟨Nat.add a.s00 b.s00,Nat.add a.s01 b.s01,Nat.add a.i1 b.i1,Nat.add a.i2 b.i2,Nat.add a.j1 b.j1,Nat.add a.j2 b.j2,Nat.add a.k1 b.k1,Nat.add a.k2 b.k2,Nat.add a.l1 b.l1,Nat.add a.l2 b.l2⟩
def dH:Nat->aK->(Nat->aK->aK)->aK | 0,acc,_=>acc | k+1,acc,f=>dH k (f k acc) f
def dm (aT aB:cn be) (dt0p dt1p u:Nat):aK:=dH (Nat.add u 1) aK.zero fun t0 acc=>let t1:=Nat.sub u t0;let b0p:=Nat.add t0 dt0p;let b1p:=Nat.add t1 dt1p;if Nat.ble b0p 4||Nat.ble 11 b0p||Nat.ble b1p 4||Nat.ble 11 b1p then acc else let b0:=Nat.sub b0p 5;let b1:=Nat.sub b1p 5;if Nat.ble 6 (Nat.add b0 b1) then acc else let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0;if !mt.nz||!mb.nz then acc else let t00:=mt.m00;let b00:=mb.m00;aK.add acc ⟨Nat.mul t00.c0 b00.c0,Nat.add (Nat.mul t00.c1 b00.c0) (Nat.mul t00.c0 b00.c1),Nat.mul mt.m10.c0 b00.c0,Nat.mul mt.m20.c0 b00.c0,Nat.mul mt.m01.c0 b00.c0,Nat.mul mt.m02.c0 b00.c0,Nat.mul t00.c0 mb.m01.c0,Nat.mul t00.c0 mb.m02.c0,Nat.mul t00.c0 mb.m10.c0,Nat.mul t00.c0 mb.m20.c0⟩
def dl (aL aR:cn be) (dl0p dl1p v:Nat):aK:=dH (Nat.add v 1) aK.zero fun l0 acc=>let l1:=Nat.sub v l0;let r0p:=Nat.add l0 dl0p;let r1p:=Nat.add l1 dl1p;if Nat.ble r0p 4||Nat.ble 11 r0p||Nat.ble r1p 4||Nat.ble 11 r1p then acc else let r0:=Nat.sub r0p 5;let r1:=Nat.sub r1p 5;if Nat.ble 6 (Nat.add r0 r1) then acc else let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0;if !ml.nz||!mr.nz then acc else let l00:=ml.m00;let r00:=mr.m00;aK.add acc ⟨Nat.mul l00.c0 r00.c0,Nat.add (Nat.mul l00.c1 r00.c0) (Nat.mul l00.c0 r00.c1),Nat.mul ml.m10.c0 r00.c0,Nat.mul ml.m20.c0 r00.c0,Nat.mul l00.c0 mr.m10.c0,Nat.mul l00.c0 mr.m20.c0,Nat.mul l00.c0 mr.m01.c0,Nat.mul l00.c0 mr.m02.c0,Nat.mul ml.m01.c0 r00.c0,Nat.mul ml.m02.c0 r00.c0⟩
def cy (tb lr:aK):Nat × Nat:=(Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul tb.s01 lr.s00) (Nat.mul tb.s00 lr.s01)) (Nat.mul tb.i2 lr.i1)) (Nat.mul tb.i1 lr.i2)) (Nat.mul tb.j2 lr.j1)) (Nat.mul tb.j1 lr.j2)) (Nat.mul tb.k2 lr.k1)) (Nat.mul tb.k1 lr.k2)) (Nat.mul tb.l2 lr.l1)) (Nat.mul tb.l1 lr.l2),Nat.add (Nat.add (Nat.add (Nat.mul tb.i2 lr.i2) (Nat.mul tb.j2 lr.j2)) (Nat.mul tb.k2 lr.k2)) (Nat.mul tb.l2 lr.l2))
structure cg where
 pos:Bool
 (mult cs00 dt0p dt1p dl0p dl1p brTL brTR brBL brBR brLT brLB brRT brRB:Nat)
def lX (ac idx:Nat):Nat:=Nat.mod (Nat.div ac (2 ^ idx)) 2
def ab (ac r c:Nat):Nat:=lX ac (Nat.add (Nat.mul 4 r) c)
def aq (ac i j:Nat):Nat:=Nat.add (Nat.add (ab ac i j) (ab ac i (Nat.add j 1))) (Nat.add (ab ac (Nat.add i 1) j) (ab ac (Nat.add i 1) (Nat.add j 1)))
def ax (ac:Nat):Bool:=let c00:=ab ac 0 0;let c01:=ab ac 0 1;let c02:=ab ac 0 2;let c03:=ab ac 0 3;let c10:=ab ac 1 0;let c13:=ab ac 1 3;let c20:=ab ac 2 0;let c23:=ab ac 2 3;let c30:=ab ac 3 0;let c31:=ab ac 3 1;let c32:=ab ac 3 2;let c33:=ab ac 3 3;let s00:=aq ac 0 0;let s01:=aq ac 0 1;let s02:=aq ac 0 2;let s10:=aq ac 1 0;let s11:=aq ac 1 1;let s12:=aq ac 1 2;let s20:=aq ac 2 0;let s21:=aq ac 2 1;let s22:=aq ac 2 2;(Nat.beq c00 c01||Nat.beq c00 c10)&&(Nat.beq c03 c02||Nat.beq c03 c13)&&(Nat.beq c30 c31||Nat.beq c30 c20)&&(Nat.beq c33 c32||Nat.beq c33 c23)&&Nat.beq (Nat.add s11 s00) (Nat.add s10 s01)&&Nat.beq (Nat.add s12 s00) (Nat.add s10 s02)&&Nat.beq (Nat.add s21 s00) (Nat.add s20 s01)&&Nat.beq (Nat.add s22 s00) (Nat.add s20 s02)&&Nat.ble s00 5
def cB (b0 b1 req0 req1:Nat):Nat:=match b0,b1,req0,req1 with
 | 0,0,0,0=>0
 | 1,0,0,0=>1
 | 1,0,1,0=>2
 | 0,1,0,0=>3
 | 0,1,1,0=>4
 | 0,1,0,1=>5
 | 1,1,0,0=>6
 | _,_,_,_=>0
def er (a b:Bool):Bool:=match a,b with | true,true=>true | false,false=>true | _,_=>false
def bc (ac mult:Nat):List cg:=let c00:=ab ac 0 0;let c01:=ab ac 0 1;let c02:=ab ac 0 2;let c03:=ab ac 0 3;let c10:=ab ac 1 0;let c11:=ab ac 1 1;let c12:=ab ac 1 2;let c13:=ab ac 1 3;let c20:=ab ac 2 0;let c21:=ab ac 2 1;let c22:=ab ac 2 2;let c23:=ab ac 2 3;let c30:=ab ac 3 0;let c31:=ab ac 3 1;let c32:=ab ac 3 2;let c33:=ab ac 3 3;let s00:=aq ac 0 0;let s01:=aq ac 0 1;let s02:=aq ac 0 2;let s10:=aq ac 1 0;let s20:=aq ac 2 0;let dt0p:=Nat.sub (Nat.add 5 s00) s10;let dt1p:=Nat.sub (Nat.add 5 s10) s20;let dl0p:=Nat.sub (Nat.add 5 s00) s01;let dl1p:=Nat.sub (Nat.add 5 s01) s02;let ne:=fun v n1 n2=>if !Nat.beq v n1&&!Nat.beq v n2 then 1 else 0;let ne1:=fun v n1 n2=>Nat.beq v 1&&Nat.beq n1 0&&Nat.beq n2 0;let lO:=ne c01 c00 c11;let lK:=ne c02 c03 c12;let lN:=ne c31 c30 c21;let lR:=ne c32 c33 c22;let lL:=ne c10 c00 c11;let lT:=ne c20 c30 c21;let lU:=ne c13 c03 c12;let lP:=ne c23 c33 c22;let oTL:=if ne1 c11 c01 c10 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oTR:=if ne1 c12 c02 c13 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oBL:=if ne1 c21 c31 c20 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];let oBR:=if ne1 c22 c32 c23 then [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)];oTL.flatMap fun (s1,tL1,lT1)=>oTR.flatMap fun (s2,tR1,rT1)=>oBL.flatMap fun (s3,bL1,lB1)=>oBR.map fun (s4,bR1,rB1)=>⟨er (er s1 s2) (er s3 s4),mult,s00,dt0p,dt1p,dl0p,dl1p,cB c01 c11 lO tL1,cB c02 c12 lK tR1,cB c31 c21 lN bL1,cB c32 c22 lR bR1,cB c10 c11 lL lT1,cB c20 c21 lT lB1,cB c13 c12 lU rT1,cB c23 c22 lP rB1⟩
def bj:List Nat:=[0,15,80,85,95,160,170,175,240,255,337,427,497,507,514,519,599,674,771,851,931,1011,1028,1038,1108,1198,1280,1295,1360,1365,1375,1440,1450,1455,1520,1535,1542,1794,1799,1879,1954,2141,2216,2296,2301,2553,2560,2575,2640,2645,2655,2720,2730,2735,2800,2815,2897,2987,3057,3067,3084,3164,3244,3324,3421,3496,3576,3581,3588,3598,3668,3758,3840,3855,3920,3925,3935,4000,4010,4015,4080,4095,4369,4529,4539,4883,5043,5392,5397,5407,5552,5567,5911,6585,6929,7089,7099,7453,7608,7613,7952,7957,7967,8112,8127,8224,8239,8304,8309,8319,8738,8743,8823,9252,9262,9332,9766,10365,10784,10799,10864,10869,10879,11308,11388,11812,11822,11892,12336,12341,12351,12593,12855,13107,13364,13616,13621,13631,14135,14397,14896,14901,14911,15153,15420,15677,15924,16176,16181,16191,16448,16463,16608,16618,16623,16875,16962,16967,17122,17219,17379,17476,17486,17646,17728,17743,17888,17898,17903,17990,18242,18247,18402,20817,20907,20977,20987,21251,21331,21411,21491,21760,21775,21840,21845,21855,21920,21930,21935,22000,22015,22274,22279,22359,22434,24672,24687,25186,25191,25700,25710,26214,28704,28719,28784,28789,28799,29041,29218,29223,29303,29475,29555,29732,29742,29812,29984,29999,30064,30069,30079,30246,30498,30503,30583,34952,35032,35037,35289,35456,35466,35471,35536,35551,35723,35793,35803,35980,36060,36232,36312,36317,36494,36736,36746,36751,36816,36831,39321,39825,39835,40344,40349,40848,40863,43101,43176,43256,43261,43520,43535,43600,43605,43615,43680,43690,43695,43760,43775,44044,44124,44204,44284,44548,44558,44628,44718,47133,47288,47293,47545,47632,47637,47647,47792,47807,47889,48049,48059,48156,48316,48413,48568,48573,48660,48912,48917,48927,49072,49087,49344,49354,49359,49611,49858,50115,50382,50624,50634,50639,51138,51400,51904,51914,51919,52171,52428,52680,52942,53184,53194,53199,53643,53713,53723,54147,54227,54656,54666,54671,54736,54751,55170,55769,56203,56273,56283,56712,56792,56797,57216,57226,57231,57296,57311,57408,57423,57568,57578,57583,57922,57927,58082,58436,58446,58606,58950,59624,59968,59983,60128,60138,60143,60492,60652,60996,61006,61166,61440,61455,61520,61525,61535,61600,61610,61615,61680,61695,61777,61867,61937,61947,61954,61959,62039,62114,62211,62291,62371,62451,62468,62478,62548,62638,62720,62735,62800,62805,62815,62880,62890,62895,62960,62975,62982,63234,63239,63319,63394,63581,63656,63736,63741,63993,64000,64015,64080,64085,64095,64160,64170,64175,64240,64255,64337,64427,64497,64507,64524,64604,64684,64764,64861,64936,65016,65021,65028,65038,65108,65198,65280,65295,65360,65365,65375,65440,65450,65455,65520,65535]
def dw:List (Nat × Nat):=[(0,1),(15,1),(80,2),(85,2),(95,2),(240,1),(255,1),(337,2),(427,2),(497,2),(507,2),(514,2),(519,2),(599,2),(674,2),(771,2),(851,2),(931,2),(1011,2),(1280,2),(1295,2),(1360,2),(1365,2),(1375,2),(1440,2),(1450,2),(1455,2),(1520,2),(1535,2),(1542,1),(1794,2),(1799,2),(1879,2),(1954,2),(2553,1),(2897,2),(2987,2),(3057,2),(3067,2),(3840,1),(3855,1),(3920,2),(3925,2),(3935,2),(4080,1),(4095,1),(4369,2),(4529,2),(4539,2),(4883,2),(5043,2),(5392,2),(5397,2),(5407,2),(5552,2),(5567,2),(5911,2),(6585,2),(6929,2),(7089,2),(7099,2),(7453,2),(7608,2),(7613,2),(7952,2),(7957,2),(7967,2),(8112,2),(8127,2),(8224,2),(8239,2),(8304,2),(8309,2),(8319,2),(8738,2),(8743,2),(8823,2),(9252,2),(9262,2),(9332,2),(9766,2),(10365,2),(10784,2),(10799,2),(10864,2),(10869,2),(10879,2),(11308,2),(11388,2),(11812,2),(11822,2),(11892,2),(12336,2),(12341,2),(12351,2),(12593,2),(12855,2),(13107,2),(13364,2),(13616,2),(13621,2),(13631,2),(14135,2),(14397,2),(14896,2),(14901,2),(14911,2),(15153,2),(15420,2),(15677,2),(15924,2),(16176,2),(16181,2),(16191,2),(20817,2),(20907,2),(20977,2),(20987,2),(21251,2),(21331,2),(21411,2),(21491,2),(21760,2),(21775,2),(21840,2),(21845,2),(21855,2),(21920,2),(21930,2),(21935,2),(22000,2),(22015,2),(22274,2),(22279,2),(22359,2),(22434,2),(24672,1),(24687,1),(25186,2),(25191,2),(26214,1),(28704,2),(28719,2),(28784,2),(28789,2),(28799,2),(29041,2),(29218,2),(29223,2),(29303,2),(29475,2),(29555,2),(29732,2),(29742,2),(29812,2),(29984,2),(29999,2),(30064,2),(30069,2),(30079,2),(30246,2),(30498,2),(30503,2),(30583,2),(39321,1),(39825,2),(39835,2),(40848,1),(40863,1),(47133,2),(47288,2),(47293,2),(47545,2),(47632,2),(47637,2),(47647,2),(47792,2),(47807,2),(47889,2),(48049,2),(48059,2),(48156,2),(48316,2),(48413,2),(48568,2),(48573,2),(48660,2),(48912,2),(48917,2),(48927,2),(49072,2),(49087,2),(61440,1),(61455,1),(61520,2),(61525,2),(61535,2),(61680,1),(61695,1),(61777,2),(61867,2),(61937,2),(61947,2),(61954,2),(61959,2),(62039,2),(62114,2),(62211,2),(62291,2),(62371,2),(62451,2),(62720,2),(62735,2),(62800,2),(62805,2),(62815,2),(62880,2),(62890,2),(62895,2),(62960,2),(62975,2),(62982,1),(63234,2),(63239,2),(63319,2),(63394,2),(63993,1),(64337,2),(64427,2),(64497,2),(64507,2),(65280,1),(65295,1),(65360,2),(65365,2),(65375,2),(65520,1),(65535,1)]
def eV:List cg:=(dw.flatMap fun p=>bc p.1 p.2).filter fun c=>Nat.ble c.cs00 3
def fK:List cg:=bj.flatMap fun m=>bc m 1
def d8:List cg:=fK.filter fun c=>Nat.ble c.cs00 3
def dF (cs:List cg) (tbT tbB tbL tbR:bW):Int:=let res:=cs.foldl (fun (acc:Nat × Nat) c=>let nF:=Nat.sub 3 c.cs00;let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR;let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB;let tb0:=dm aT aB c.dt0p c.dt1p 0;let lr0:=dl aL aR c.dl0p c.dl1p 0;let (p,n):=match nF with | 0=>(Nat.mul tb0.s00 lr0.s00,0) | 1=>let tb1:=dm aT aB c.dt0p c.dt1p 1;let lr1:=dl aL aR c.dl0p c.dl1p 1;let p0:=Nat.add (Nat.mul tb0.s00 lr1.s00) (Nat.mul tb1.s00 lr0.s00);let d0:=cy tb0 lr0;(Nat.add p0 d0.1,d0.2) | 2=>let tb1:=dm aT aB c.dt0p c.dt1p 1;let tb2:=dm aT aB c.dt0p c.dt1p 2;let lr1:=dl aL aR c.dl0p c.dl1p 1;let lr2:=dl aL aR c.dl0p c.dl1p 2;let p0:=Nat.add (Nat.add (Nat.mul tb0.s00 lr2.s00) (Nat.mul tb1.s00 lr1.s00)) (Nat.mul tb2.s00 lr0.s00);let d0:=cy tb0 lr1;let d1:=cy tb1 lr0;(Nat.add (Nat.add p0 d0.1) d1.1,Nat.add d0.2 d1.2) | _=>let tb1:=dm aT aB c.dt0p c.dt1p 1;let tb2:=dm aT aB c.dt0p c.dt1p 2;let tb3:=dm aT aB c.dt0p c.dt1p 3;let lr1:=dl aL aR c.dl0p c.dl1p 1;let lr2:=dl aL aR c.dl0p c.dl1p 2;let lr3:=dl aL aR c.dl0p c.dl1p 3;let p0:=Nat.add (Nat.add (Nat.mul tb0.s00 lr3.s00) (Nat.mul tb1.s00 lr2.s00)) (Nat.add (Nat.mul tb2.s00 lr1.s00) (Nat.mul tb3.s00 lr0.s00));let d0:=cy tb0 lr2;let d1:=cy tb1 lr1;let d2:=cy tb2 lr0;(Nat.add (Nat.add (Nat.add p0 d0.1) d1.1) d2.1,Nat.add (Nat.add d0.2 d1.2) d2.2);let sp:=Nat.mul c.mult p;let sn:=Nat.mul c.mult n;if c.pos then (Nat.add acc.1 sp,Nat.add acc.2 sn) else (Nat.add acc.1 sn,Nat.add acc.2 sp)) (0,0);Int.ofNat res.1-Int.ofNat res.2
def eE:Nat->dd->dd | 0,a=>a | k+1,a=>eE k (jL a)
def cD:Nat->Nat × Nat × Nat × Nat | 0=>(0,0,0,0) | 1=>(1,0,0,0) | 2=>(0,1,0,0) | 3=>(1,1,0,0) | 4=>(0,0,1,0) | 5=>(1,0,1,0) | 6=>(0,1,1,0) | 7=>(1,1,1,0) | 8=>(0,0,0,1) | 9=>(1,0,0,1) | 10=>(0,1,0,1) | 11=>(1,1,0,1) | 12=>(0,0,1,1) | 13=>(1,0,1,1) | 14=>(0,1,1,1) | _=>(1,1,1,1)
def gZ (a b:Nat × Nat × Nat × Nat):Nat × Nat × Nat:=(Nat.add (Nat.add a.1 a.2.1) (Nat.add b.1 b.2.1),Nat.add (Nat.add a.2.1 a.2.2.1) (Nat.add b.2.1 b.2.2.1),Nat.add (Nat.add a.2.2.1 a.2.2.2) (Nat.add b.2.2.1 b.2.2.2))
def kO (r3 r2:Nat):Bool:=let a:=cD r3;let b:=cD r2;(Nat.beq a.1 a.2.1||Nat.beq a.1 b.1)&&(Nat.beq a.2.2.2 a.2.2.1||Nat.beq a.2.2.2 b.2.2.2)
def kP (r3 r2 r1:Nat):Bool:=let s2:=gZ (cD r2) (cD r3);let s1:=gZ (cD r1) (cD r2);Nat.beq (Nat.add s1.2.1 s2.1) (Nat.add s1.1 s2.2.1)&&Nat.beq (Nat.add s1.2.2 s2.1) (Nat.add s1.1 s2.2.2)
def lY (r3 r2 r1 r0:Nat):Bool:=let a:=cD r0;let b:=cD r1;let s0:=gZ a b;let s1:=gZ b (cD r2);let s2:=gZ (cD r2) (cD r3);(Nat.beq a.1 a.2.1||Nat.beq a.1 b.1)&&(Nat.beq a.2.2.2 a.2.2.1||Nat.beq a.2.2.2 b.2.2.2)&&Nat.beq (Nat.add s1.2.1 s0.1) (Nat.add s1.1 s0.2.1)&&Nat.beq (Nat.add s1.2.2 s0.1) (Nat.add s1.1 s0.2.2)&&Nat.beq (Nat.add s2.2.1 s0.1) (Nat.add s2.1 s0.2.1)&&Nat.beq (Nat.add s2.2.2 s0.1) (Nat.add s2.1 s0.2.2)&&Nat.ble s0.1 5
def hV:List Nat:=(List.range 16).flatMap fun r3=>(List.range 16).flatMap fun r2=>if kO r3 r2 then (List.range 16).flatMap fun r1=>if kP r3 r2 r1 then ((List.range 16).filter fun r0=>lY r3 r2 r1 r0).map fun r0=>16*(16*(16*r3+r2)+r1)+r0 else [] else []
theorem j5:hV=bj:=by decide +kernel
def d6 (a:dd):Int × Bool:=let tp:=bm a (fun r=>bs r.vp);let tm:=bm a (fun r=>bs r.vm1);let tq:=bm a (fun r=>bs r.vreq);let t2z:=bm a (fun r=>bs r.v2z);(4*dF eV tm tp tp tp+4*dF d8 tq tp t2z tp,cC tp&&cC tm)
theorem lk:d6 (eE 1 cS)=(8464,true):=by decide +kernel
theorem ll:d6 (eE 2 cS)=(18648,true):=by decide +kernel
theorem lm:d6 (eE 3 cS)=(34432,true):=by decide +kernel
theorem ln:d6 (eE 4 cS)=(57016,true):=by decide +kernel
theorem lo:d6 (eE 5 cS)=(87600,true):=by decide +kernel
theorem lp:d6 (eE 6 cS)=(127384,true):=by decide +kernel
theorem kV:d6 (eE 7 cS)=(177568,true):=by decide +kernel
theorem kW:d6 (eE 8 cS)=(239352,true):=by decide +kernel
theorem kX:d6 (eE 9 cS)=(313936,true):=by decide +kernel
theorem kY:d6 (eE 10 cS)=(402520,true):=by decide +kernel
theorem kZ:d6 (eE 11 cS)=(506304,true):=by decide +kernel
theorem k0:d6 (eE 12 cS)=(626488,true):=by decide +kernel
def bT {h w:ℕ} (p q:Fin h × Fin w):Prop:=(p.1=q.1∧(p.2.val+1=q.2.val∨q.2.val+1=p.2.val))∨(p.2=q.2∧(p.1.val+1=q.1.val∨q.1.val+1=p.1.val))
def aP {h w:ℕ} (x:Fin h->Fin w->Bool):Prop:=∀ r c:Fin 3,(univ.filter (fun p:Fin h × Fin w=>r.val≤ p.1.val∧p.1.val< r.val+(h-2)∧c.val≤ p.2.val∧p.2.val< c.val+(w-2)∧x p.1 p.2=true)).card=5
def aV {h w:ℕ} (x:Fin h->Fin w->Bool):Prop:=∀ p:Fin h × Fin w,∃ q:Fin h × Fin w,bT p q∧x q.1 q.2=x p.1 p.2
def gX (h w:ℕ):Type:={x:Fin h->Fin w->Bool // aP x∧aV x}
noncomputable instance (h w:ℕ):Fintype (gX h w):=by
 classical
 unfold gX;exact inferInstance
def fF {h w:ℕ}:gX h w ≃ gX w h where
 toFun x:=⟨fun i j=>x.1 j i,by
   refine ⟨fun r c=>?_,fun p=>?_⟩
   . have hb:=x.2.1 c r
     rw [← hb];refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
     . intro p hp;simp only [mem_filter,mem_univ,true_and] at hp ⊢;tauto
     . intro p1 _ p2 _ heq;exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
     . intro q hq;refine ⟨(q.2,q.1),?_,rfl⟩
       simp only [mem_filter,mem_univ,true_and] at hq ⊢;tauto
   . obtain ⟨q,hadj,hq⟩:=x.2.2 (p.2,p.1)
     refine ⟨(q.2,q.1),?_,hq⟩;rcases hadj with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact Or.inr ⟨h1,h2⟩
     . exact Or.inl ⟨h1,h2⟩⟩
 invFun x:=⟨fun i j=>x.1 j i,by
   refine ⟨fun r c=>?_,fun p=>?_⟩
   . have hb:=x.2.1 c r
     rw [← hb];refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
     . intro p hp;simp only [mem_filter,mem_univ,true_and] at hp ⊢;tauto
     . intro p1 _ p2 _ heq;exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
     . intro q hq;refine ⟨(q.2,q.1),?_,rfl⟩
       simp only [mem_filter,mem_univ,true_and] at hq ⊢;tauto
   . obtain ⟨q,hadj,hq⟩:=x.2.2 (p.2,p.1)
     refine ⟨(q.2,q.1),?_,hq⟩;rcases hadj with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . exact Or.inr ⟨h1,h2⟩
     . exact Or.inl ⟨h1,h2⟩⟩
 left_inv x:=Subtype.ext rfl
 right_inv x:=Subtype.ext rfl
def bq {m:ℕ} (a b:Fin 3) (x:Fin (m+4)->Fin (m+4)->Bool):Finset (Fin (m+4) × Fin (m+4)):=univ.filter fun p=>a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧x p.1 p.2=true
lemma dT {m:ℕ} {a b:Fin 3} {x:Fin (m+4)->Fin (m+4)->Bool} {p} :
   p∈bq a b x↔a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧x p.1 p.2=true:=by
 simp [bq]
def jv {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool):Finset (Fin (m+4) × Fin (m+4)):=univ.filter fun p=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧x p.1 p.2=true
def bX {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool):ℕ:=(jv x).card
lemma eZ {m:ℕ} (hm:2≤ m) (x:Fin (m+4)->Fin (m+4)->Bool)
   (hB:aP x) (hT:∀ p:Fin (m+4) × Fin (m+4),x p.1 p.2=true->∃ q,bT p q∧x q.1 q.2=true)
   (i j:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2)
   (hj1:1≤ j.val) (hj2:j.val≤ m+2) (h0:x i j=false) :
   ∃ q:Fin (m+4) × Fin (m+4),bT (i,j) q∧x q.1 q.2=false:=by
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
 have du:∀ q,x q.1 q.2=true->(bT pN q∨bT pS q∨bT pW q∨bT pE q)->q ∉ ({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4)))∧q≠(i,j):=by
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
 have ny:({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4))).card=4:=by
   have h1:pN≠pS:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pS] at this;omega
   have h2:pN≠pW:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pW] at this;omega
   have h3:pN≠pE:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pN,pE] at this;omega
   have h4:pS≠pW:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pS,pW] at this;omega
   have h5:pS≠pE:=fun h=>by have:=congrArg (fun p=>p.1.val) h;dsimp [pS,pE] at this;omega
   have h6:pW≠pE:=fun h=>by have:=congrArg (fun p=>p.2.val) h;dsimp [pW,pE] at this;omega
   simp [h1,h2,h3,h4,h5,h6]
 have oa:∀ (a' b':Fin 3),a'.val≤ i.val-1->i.val+1< a'.val+(m+2)->b'.val≤ j.val-1->j.val+1< b'.val+(m+2)->({pN,pS,pW,pE}:Finset (Fin (m+4) × Fin (m+4)))⊆bq a' b' x:=by
   intro a' b' ha1 ha2 hb1 hb2 q hq;simp only [mem_insert,mem_singleton] at hq;simp only [bq,mem_filter,mem_univ,true_and];rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [pN,pS,pW,pE] <;>
     first | exact ⟨by omega,by omega,by omega,by omega,hN⟩ | exact ⟨by omega,by omega,by omega,by omega,hS⟩ | exact ⟨by omega,by omega,by omega,by omega,hW⟩ | exact ⟨by omega,by omega,by omega,by omega,hE⟩
 have dX:∀ (a' b':Fin 3) (u v:Fin (m+4) × Fin (m+4)),a'.val≤ i.val-1->i.val+1< a'.val+(m+2)->b'.val≤ j.val-1->j.val+1< b'.val+(m+2)->u∈bq a' b' x->v∈bq a' b' x->u ∉ ({pN,pS,pW,pE}:Finset _)->v ∉ ({pN,pS,pW,pE}:Finset _)->u≠v->False:=by
   intro a' b' u v ha1 ha2 hb1 hb2 hu hv hu4 hv4 huv
   have kg:insert u (insert v ({pN,pS,pW,pE}:Finset _))⊆bq a' b' x:=by
     intro w hw;rcases mem_insert.mp hw with rfl | hw
     . exact hu
     . rcases mem_insert.mp hw with rfl | hw
       . exact hv
       . exact oa a' b' ha1 ha2 hb1 hb2 hw
   have hc:=card_le_card kg;rw [card_insert_of_notMem (by simp [huv,hu4]),card_insert_of_notMem hv4,ny,hbc a' b'] at hc;omega
 have mK:∀ q,q≠(i,j)->bT pN q->bT pS q->False:=by
   intro q hne h1 h2;rcases h1 with ⟨a1,b1 | b1⟩ | ⟨a1,b1 | b1⟩ <;> rcases h2 with ⟨a2,b2 | b2⟩ | ⟨a2,b2 | b2⟩ <;>
   . have ha1:=congrArg Fin.val a1;have ha2:=congrArg Fin.val a2
     dsimp only [pN,pS] at *
     first | omega | exact hne (Prod.ext (Fin.ext (by dsimp only;omega)) (Fin.ext (by dsimp only;omega)))
 have mU:∀ q,q≠(i,j)->bT pW q->bT pE q->False:=by
   intro q hne h1 h2;rcases h1 with ⟨a1,b1 | b1⟩ | ⟨a1,b1 | b1⟩ <;> rcases h2 with ⟨a2,b2 | b2⟩ | ⟨a2,b2 | b2⟩ <;>
   . have ha1:=congrArg Fin.val a1;have ha2:=congrArg Fin.val a2
     dsimp only [pW,pE] at *
     first | omega | exact hne (Prod.ext (Fin.ext (by dsimp only;omega)) (Fin.ext (by dsimp only;omega)))
 have lD:a.val≤ i.val-1∧i.val+1< a.val+(m+2):=by
   dsimp only [a];split_ifs <;> simp <;> omega
 have lE:b.val≤ j.val-1∧j.val+1< b.val+(m+2):=by
   dsimp only [b];split_ifs <;> simp <;> omega
 have dc:∀ q,x q.1 q.2=true->a.val≤ q.1.val->q.1.val< a.val+(m+2)->b.val≤ q.2.val->q.2.val< b.val+(m+2)->q∈bq a b x:=by
   intro q hq h1 h2 h3 h4;simp [bq,hq,h1,h2,h3,h4]
 have mE:qN∈bq a b x∨(i.val=2∧qN=(⟨0,by omega⟩,j)):=by
   by_cases h:qN∈bq a b x
   . exact Or.inl h
   . right
     rcases hadjN with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply dc qN hqN
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
     . exfalso;apply h;apply dc qN hqN
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
     . exfalso;apply h;apply dc qN hqN
       . dsimp [pN] at *;omega
       . dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pN] at *;omega
     . have hq2:qN.2=j:=h1.symm
       dsimp [pN] at h2
       have ha1:a.val≤ qN.1.val->False:=by
         intro hge;apply h;apply dc qN hqN hge (by omega) (by rw [hq2];omega) (by rw [hq2];omega)
       have jZ:i.val=2∧qN.1.val=0:=by
         by_cases hc1:i.val=1
         . omega
         . by_cases hc2:i.val=m+2
           . have ha2:a.val=2:=by dsimp only [a];rw [if_neg hc1,if_pos hc2];rfl
             exfalso;exact ha1 (by omega)
           . have ha2:a.val=1:=by dsimp only [a];rw [if_neg hc1,if_neg hc2];rfl
             have hlt:qN.1.val< 1:=by by_contra hge;exact ha1 (by omega)
             omega
       exact ⟨jZ.1,Prod.ext (Fin.ext jZ.2) hq2⟩
 have mj:qS∈bq a b x∨(i.val=m+1∧qS=(⟨m+3,by omega⟩,j)):=by
   by_cases h:qS∈bq a b x
   . exact Or.inl h
   . right
     rcases hadjS with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply dc qS hqS
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
     . exfalso;apply h;apply dc qS hqS
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
     . have hq2:qS.2=j:=h1.symm
       dsimp [pS] at h2
       have ha2:qS.1.val< a.val+(m+2)->False:=by
         intro hlt;apply h;apply dc qS hqS (by omega) hlt (by rw [hq2];omega) (by rw [hq2];omega)
       have jZ:i.val=m+1∧qS.1.val=m+3:=by
         by_cases hc1:i.val=1
         . have ha0:a.val=0:=by dsimp only [a];rw [if_pos hc1];rfl
           exfalso;exact ha2 (by omega)
         . by_cases hc2:i.val=m+2
           . have:=qS.1.isLt;omega
           . have ha1':a.val=1:=by dsimp only [a];rw [if_neg hc1,if_neg hc2];rfl
             have hge:m+3≤ qS.1.val:=by by_contra hlt;exact ha2 (by omega)
             have:=qS.1.isLt;omega
       exact ⟨jZ.1,Prod.ext (Fin.ext jZ.2) hq2⟩
     . exfalso;apply h;apply dc qS hqS
       . dsimp [pS] at *;omega
       . dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pS] at *;omega
 have la:qW∈bq a b x∨(j.val=2∧qW=(i,⟨0,by omega⟩)):=by
   by_cases h:qW∈bq a b x
   . exact Or.inl h
   . right
     rcases hadjW with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . exfalso;apply h;apply dc qW hqW
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
     . have hq1:qW.1=i:=h1.symm
       dsimp [pW] at h2
       have hb1:b.val≤ qW.2.val->False:=by
         intro hge;apply h;apply dc qW hqW (by rw [hq1];omega) (by rw [hq1];omega) hge (by omega)
       have jW:j.val=2∧qW.2.val=0:=by
         by_cases hc1:j.val=1
         . omega
         . by_cases hc2:j.val=m+2
           . have hb2:b.val=2:=by dsimp only [b];rw [if_neg hc1,if_pos hc2];rfl
             exfalso;exact hb1 (by omega)
           . have hb2:b.val=1:=by dsimp only [b];rw [if_neg hc1,if_neg hc2];rfl
             have hlt:qW.2.val< 1:=by by_contra hge;exact hb1 (by omega)
             omega
       exact ⟨jW.1,Prod.ext hq1 (Fin.ext jW.2)⟩
     . exfalso;apply h;apply dc qW hqW
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
     . exfalso;apply h;apply dc qW hqW
       . dsimp [pW] at *;omega
       . dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pW] at *;omega
 have k6:qE∈bq a b x∨(j.val=m+1∧qE=(i,⟨m+3,by omega⟩)):=by
   by_cases h:qE∈bq a b x
   . exact Or.inl h
   . right
     rcases hadjE with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
     . have hq1:qE.1=i:=h1.symm
       dsimp [pE] at h2
       have hb2:qE.2.val< b.val+(m+2)->False:=by
         intro hlt;apply h;apply dc qE hqE (by rw [hq1];omega) (by rw [hq1];omega) (by omega) hlt
       have jW:j.val=m+1∧qE.2.val=m+3:=by
         by_cases hc1:j.val=1
         . have hb0:b.val=0:=by dsimp only [b];rw [if_pos hc1];rfl
           exfalso;exact hb2 (by omega)
         . by_cases hc2:j.val=m+2
           . have:=qE.2.isLt;omega
           . have hb1':b.val=1:=by dsimp only [b];rw [if_neg hc1,if_neg hc2];rfl
             have hge:m+3≤ qE.2.val:=by by_contra hlt;exact hb2 (by omega)
             have:=qE.2.isLt;omega
       exact ⟨jW.1,Prod.ext hq1 (Fin.ext jW.2)⟩
     . exfalso;apply h;apply dc qE hqE
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
     . exfalso;apply h;apply dc qE hqE
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
     . exfalso;apply h;apply dc qE hqE
       . dsimp [pE] at *;omega
       . dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
       . have:=congrArg Fin.val h1;dsimp [pE] at *;omega
 have nI:qN∈bq a b x->qS∈bq a b x->False:=by
   intro h1 h2;have h1':=du qN hqN (Or.inl hadjN);have h2':=du qS hqS (Or.inr (Or.inl hadjS))
   by_cases heq:qN=qS
   . exact mK qN h1'.2 hadjN (heq ▸ hadjS)
   . exact dX a b qN qS lD.1 lD.2 lE.1 lE.2 h1 h2 h1'.1 h2'.1 heq
 have mc:qW∈bq a b x->qE∈bq a b x->False:=by
   intro h1 h2;have h1':=du qW hqW (Or.inr (Or.inr (Or.inl hadjW)));have h2':=du qE hqE (Or.inr (Or.inr (Or.inr hadjE)))
   by_cases heq:qW=qE
   . exact mU qW h1'.2 hadjW (heq ▸ hadjE)
   . exact dX a b qW qE lD.1 lD.2 lE.1 lE.2 h1 h2 h1'.1 h2'.1 heq
 rcases mE with hNin | ⟨hi_2,hqN_eq⟩
 . rcases mj with hSin | ⟨hi_m1,hqS_eq⟩
   . exact nI hNin hSin
   . rcases la with hWin | ⟨hj_2,hqW_eq⟩
     . rcases k6 with hEin | ⟨hj_m1,hqE_eq⟩
       . exact mc hWin hEin
       ·
         exact dX 2 2 qS qE (by show 2≤ _;omega) (by show _< 2+_;omega) (by show 2≤ _;omega) (by show _< 2+_;omega)
           (by simp only [bq,mem_filter,mem_univ,true_and,Fin.val_two];exact ⟨by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,hqS⟩)
           (by simp only [bq,mem_filter,mem_univ,true_and,Fin.val_two];exact ⟨by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,hqE⟩)
           (du qS hqS (Or.inr (Or.inl hadjS))).1
           (du qE hqE (Or.inr (Or.inr (Or.inr hadjE)))).1
           (by rw [hqS_eq,hqE_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
     ·
       exact dX 2 0 qS qW (by show 2≤ _;omega) (by show _< 2+_;omega) (by show 0≤ _;omega) (by show _< 0+_;omega)
         (by simp only [dT,Fin.val_two,Fin.val_zero];exact ⟨by rw [hqS_eq];dsimp;omega,by rw [hqS_eq];dsimp;omega,Nat.zero_le _,by rw [hqS_eq];dsimp;omega,hqS⟩)
         (by simp only [dT,Fin.val_two,Fin.val_zero];exact ⟨by rw [hqW_eq];dsimp;omega,by rw [hqW_eq];dsimp;omega,Nat.zero_le _,by rw [hqW_eq];dsimp;omega,hqW⟩)
         (du qS hqS (Or.inr (Or.inl hadjS))).1
         (du qW hqW (Or.inr (Or.inr (Or.inl hadjW)))).1
         (by rw [hqS_eq,hqW_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
 . rcases la with hWin | ⟨hj_2,hqW_eq⟩
   . rcases k6 with hEin | ⟨hj_m1,hqE_eq⟩
     . exact mc hWin hEin
     ·
       exact dX 0 2 qN qE (by show 0≤ _;omega) (by show _< 0+_;omega) (by show 2≤ _;omega) (by show _< 2+_;omega)
         (by simp only [dT,Fin.val_zero,Fin.val_two];exact ⟨Nat.zero_le _,by rw [hqN_eq];dsimp;omega,by rw [hqN_eq];dsimp;omega,by rw [hqN_eq];dsimp;omega,hqN⟩)
         (by simp only [dT,Fin.val_zero,Fin.val_two];exact ⟨Nat.zero_le _,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,by rw [hqE_eq];dsimp;omega,hqE⟩)
         (du qN hqN (Or.inl hadjN)).1
         (du qE hqE (Or.inr (Or.inr (Or.inr hadjE)))).1
         (by rw [hqN_eq,hqE_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
   ·
     exact dX 0 0 qN qW (by show 0≤ _;omega) (by show _< 0+_;omega) (by show 0≤ _;omega) (by show _< 0+_;omega)
       (by simp only [dT,Fin.val_zero];exact ⟨Nat.zero_le _,by rw [hqN_eq];dsimp;omega,Nat.zero_le _,by rw [hqN_eq];dsimp;omega,hqN⟩)
       (by simp only [dT,Fin.val_zero];exact ⟨Nat.zero_le _,by rw [hqW_eq];dsimp;omega,Nat.zero_le _,by rw [hqW_eq];dsimp;omega,hqW⟩)
       (du qN hqN (Or.inl hadjN)).1
       (du qW hqW (Or.inr (Or.inr (Or.inl hadjW)))).1
       (by rw [hqN_eq,hqW_eq];intro h;have:=congrArg (fun p=>p.1.val) h;dsimp at this;omega)
def aw (r:ℕ) (f:ℕ->ℕ):ℕ:=∑ a1∈range (r+1),f a1*B1 ^ a1
def ar (k:ℕ) (f:ℕ->ℕ->ℕ->ℕ):ℕ:=∑ a0∈range (k+1),aw (k-a0) (fun a1=>f a0 a1 (k-a0-a1))*B6 ^ a0
def an (f:ℕ->ℕ->ℕ->ℕ):bd:=⟨ar 0 f,ar 1 f,ar 2 f,ar 3 f,ar 4 f,ar 5 f⟩
def bh.getC (p:bh):ℕ->ℕ
 | 0=>p.c0 | 1=>p.c1 | 2=>p.c2 | 3=>p.c3 | _=>0
def be.getM (m:be) (i j:Fin 3):bh:=match i.val,j.val with
 | 0,0=>m.m00 | 0,1=>m.m01 | 0,2=>m.m02
 | 1,0=>m.m10 | 1,1=>m.m11 | 1,2=>m.m12
 | 2,0=>m.m20 | 2,1=>m.m21 | _,_=>m.m22
lemma fd:0< B1:=by decide
lemma nM:B6=B1 ^ 6:=by decide
lemma lV:B7=B6*B1:=by decide
lemma fA:0< B6:=by decide
lemma dg {a B:ℕ} (ha:a< B) (q:ℕ) :
   Nat.mod (a+q*B) B=a:=by
 change (a+q*B) % B=a;rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
lemma bf (a b:ℕ):Nat.add a b=a+b:=rfl
lemma de {a B:ℕ} (hB:0< B) (ha:a< B) (q:ℕ) :
   Nat.div (a+q*B) B=q:=by
 change (a+q*B) / B=q;rw [Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt ha,Nat.zero_add]
lemma bR {a q B:ℕ} (hB:0< B) (h:a+q*B=0):a=0∧q=0:=by
 have ha:a=0:=by omega
 have hqB:q*B=0:=by omega
 exact ⟨ha,(Nat.mul_eq_zero.mp hqB).resolve_right (Nat.ne_of_gt hB)⟩
lemma iI:∀ (r:ℕ) (f:ℕ->ℕ),(∀ a ≤ r,f a< B1)->aw r f< B1 ^ (r+1)
 | 0,f,hf=>by
     unfold aw;simp only [Nat.zero_add,range_one,sum_singleton,pow_zero,mul_one,pow_one];exact hf 0 le_rfl
 | r+1,f,hf=>by
     unfold aw;rw [sum_range_succ];have ih:=iI r f (fun a ha=>hf a (by omega));have hr:f (r+1)+1≤ B1:=hf (r+1) le_rfl;have ou:B1 ^ (r+1+1)=B1*B1 ^ (r+1):=by rw [pow_succ']
     unfold aw at ih
     calc ∑ x∈range (r+1),f x*B1 ^ x+f (r+1)*B1 ^ (r+1)
        < B1 ^ (r+1)+f (r+1)*B1 ^ (r+1):=by omega
       _=(f (r+1)+1)*B1 ^ (r+1):=by ring
       _≤ B1*B1 ^ (r+1):=Nat.mul_le_mul_right _ hr
       _=B1 ^ (r+1+1):=ou.symm
lemma cY {r:ℕ} (hr:r≤ 5) {f:ℕ->ℕ} (hf:∀ a ≤ r,f a< B1) :
   aw r f< B6:=by
 rw [nM];exact lt_of_lt_of_le (iI r f hf) (Nat.pow_le_pow_right (by decide) (by omega))
lemma bO (r:ℕ) (f:ℕ->ℕ) :
   aw r f=0↔∀ a ≤ r,f a=0:=by
 unfold aw;rw [sum_eq_zero_iff];constructor
 . intro h a ha
   have h0:=h a (mem_range.mpr (by omega));exact (Nat.mul_eq_zero.mp h0).resolve_right (pow_ne_zero a (by decide))
 . intro h a ha
   rw [h a (by have:=mem_range.mp ha;omega),zero_mul]
lemma bB (k:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   ar k f=0↔∀ a0 a1,a0+a1≤ k->f a0 a1 (k-a0-a1)=0:=by
 unfold ar;rw [sum_eq_zero_iff];constructor
 . intro h a0 a1 hle
   have h0:=h a0 (mem_range.mpr (by omega));have hr:aw (k-a0) (fun a1=>f a0 a1 (k-a0-a1))=0:=(Nat.mul_eq_zero.mp h0).resolve_right (pow_ne_zero a0 (by decide));exact (bO _ _).mp hr a1 (by omega)
 . intro h a0 ha0
   have ha0':a0≤ k:=by have:=mem_range.mp ha0;omega
   have hr:aw (k-a0) (fun a1=>f a0 a1 (k-a0-a1))=0:=(bO _ _).mpr (fun a1 ha1=>h a0 a1 (by omega));rw [hr,zero_mul]
lemma gL {c0 c1:ℕ} (h0:c0< B1) :
   gK (c0+c1*B1)=(c0,c1):=by
 unfold gK
 by_cases hz:Nat.beq (c0+c1*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases bR fd hz with ⟨hc0,hc1⟩;rw [hc0,hc1]
 . rw [if_neg hz,dg h0,de fd h0]
lemma gM {c0 c1 c2:ℕ} (h0:c0< B1) (h1:c1< B1) :
   iS (c0+(c1+c2*B1)*B1)=(c0,c1,c2):=by
 unfold iS
 by_cases hz:Nat.beq (c0+(c1+c2*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases bR fd hz with ⟨hc0,hq⟩;rcases bR fd hq with ⟨hc1,hc2⟩;rw [hc0,hc1,hc2]
 . rw [if_neg hz];dsimp only
   rw [dg h0,de fd h0,dg h1,de fd h1]
lemma kQ {c0 c1 c2 c3:ℕ} (h0:c0< B1) (h1:c1< B1) (h2:c2< B1) :
   jT (c0+(c1+(c2+c3*B1)*B1)*B1)=(c0,c1,c2,c3):=by
 unfold jT
 by_cases hz:Nat.beq (c0+(c1+(c2+c3*B1)*B1)*B1) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq] at hz
   rcases bR fd hz with ⟨hc0,hq1⟩;rcases bR fd hq1 with ⟨hc1,hq2⟩;rcases bR fd hq2 with ⟨hc2,hc3⟩;rw [hc0,hc1,hc2,hc3]
 . rw [if_neg hz];dsimp only
   rw [dg h0,de fd h0,dg h1,de fd h1,dg h2,de fd h2]
lemma dB (f:ℕ->ℕ):aw 0 f=f 0:=by
 unfold aw;simp
lemma cZ (f:ℕ->ℕ):aw 1 f=f 0+f 1*B1:=by
 unfold aw;simp [sum_range_succ]
lemma dC (f:ℕ->ℕ):aw 2 f=f 0+(f 1+f 2*B1)*B1:=by
 unfold aw;simp [sum_range_succ];ring
lemma iH (f:ℕ->ℕ):aw 3 f=f 0+(f 1+(f 2+f 3*B1)*B1)*B1:=by
 unfold aw;simp [sum_range_succ];ring
lemma fg (f:ℕ->ℕ->ℕ->ℕ):ar 0 f=f 0 0 0:=by
 unfold ar;simp [dB]
lemma fh (f:ℕ->ℕ->ℕ->ℕ) :
   ar 1 f=aw 1 (fun a1=>f 0 a1 (1-a1))+f 1 0 0*B6:=by
 unfold ar;simp [sum_range_succ,dB]
lemma fi (f:ℕ->ℕ->ℕ->ℕ) :
   ar 2 f=aw 2 (fun a1=>f 0 a1 (2-a1))+(aw 1 (fun a1=>f 1 a1 (1-a1))+f 2 0 0*B6)*B6:=by
 unfold ar;simp [sum_range_succ,dB];ring
lemma g1 (f:ℕ->ℕ->ℕ->ℕ) :
   ar 3 f=aw 3 (fun a1=>f 0 a1 (3-a1))+(aw 2 (fun a1=>f 1 a1 (2-a1))+(aw 1 (fun a1=>f 2 a1 (1-a1))+f 3 0 0*B6)*B6)*B6:=by
 unfold ar;simp [sum_range_succ,dB];ring
lemma ip {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=1->f a0 a1 ec< B1) :
   ld (ar 1 f)=(f 0 0 1,f 0 1 0,f 1 0 0):=by
 have hr0:aw 1 (fun a1=>f 0 a1 (1-a1))< B6:=cY (by omega) (fun a ha=>hb 0 a (1-a) (by omega));unfold ld
 by_cases hz:Nat.beq (ar 1 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,bB] at hz
   rw [hz 0 0 (by omega),hz 0 1 (by omega),hz 1 0 (by omega)]
 . rw [if_neg hz,fh];dsimp only
   rw [dg hr0,de fA hr0,cZ,gL (hb 0 0 1 rfl)]
lemma iq {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=2->f a0 a1 ec< B1) :
   lf (ar 2 f)=⟨f 0 0 2,f 0 1 1,f 0 2 0,f 1 0 1,f 1 1 0,f 2 0 0⟩:=by
 have hr0:aw 2 (fun a1=>f 0 a1 (2-a1))< B6:=cY (by omega) (fun a ha=>hb 0 a (2-a) (by omega));have hr1:aw 1 (fun a1=>f 1 a1 (1-a1))< B6:=cY (by omega) (fun a ha=>hb 1 a (1-a) (by omega));unfold lf
 by_cases hz:Nat.beq (ar 2 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,bB] at hz
   rw [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 2 0 (by omega)]
 . rw [if_neg hz,fi];dsimp only
   rw [dg hr0,de fA hr0,dC,gM (hb 0 0 2 rfl) (hb 0 1 1 rfl)];dsimp only;split_ifs with hq1
   . rw [Nat.beq_eq] at hq1;rcases bR fA hq1 with ⟨h1,h2⟩
     rw [bO] at h1;rw [h1 0 (by omega),h1 1 (by omega),h2]
   . rw [dg hr1,de fA hr1,cZ,gL (hb 1 0 1 rfl)]
lemma ir {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec=3->f a0 a1 ec< B1) :
   lg (ar 3 f)=((f 0 0 3,f 0 1 2,f 0 2 1,f 0 3 0),(f 1 0 2,f 1 1 1,f 1 2 0),(f 2 0 1,f 2 1 0),f 3 0 0):=by
 have hr0:aw 3 (fun a1=>f 0 a1 (3-a1))< B6:=cY (by omega) (fun a ha=>hb 0 a (3-a) (by omega));have hr1:aw 2 (fun a1=>f 1 a1 (2-a1))< B6:=cY (by omega) (fun a ha=>hb 1 a (2-a) (by omega));have hr2:aw 1 (fun a1=>f 2 a1 (1-a1))< B6:=cY (by omega) (fun a ha=>hb 2 a (1-a) (by omega));unfold lg
 by_cases hz:Nat.beq (ar 3 f) 0=true
 . rw [if_pos hz];rw [Nat.beq_eq,bB] at hz
   simp only [hz 0 0 (by omega),hz 0 1 (by omega),hz 0 2 (by omega),hz 0 3 (by omega),hz 1 0 (by omega),hz 1 1 (by omega),hz 1 2 (by omega),hz 2 0 (by omega),hz 2 1 (by omega),hz 3 0 (by omega)]
 . rw [if_neg hz,g1];dsimp only
   rw [dg hr0,de fA hr0,iH,kQ (hb 0 0 3 rfl) (hb 0 1 2 rfl) (hb 0 2 1 rfl)];split_ifs with hq1 hq2
   . rw [Nat.beq_eq] at hq1;rcases bR fA hq1 with ⟨h1,hq⟩
     rcases bR fA hq with ⟨h2,h3⟩;rw [bO] at h1 h2;simp only [h1 0 (by omega),h1 1 (by omega),h1 2 (by omega),h2 0 (by omega),h2 1 (by omega),h3]
   . rw [de fA hr1] at hq2
     rw [dg hr1,dC,gM (hb 1 0 2 rfl) (hb 1 1 1 rfl)];rw [Nat.beq_eq] at hq2;rcases bR fA hq2 with ⟨h2,h3⟩;rw [bO] at h2;simp only [h2 0 (by omega),h2 1 (by omega),h3]
   . rw [dg hr1,de fA hr1,dC,gM (hb 1 0 2 rfl) (hb 1 1 1 rfl),dg hr2,de fA hr2,cZ,gL (hb 2 0 1 rfl)]
lemma fD {f:ℕ->ℕ->ℕ->ℕ}
   (hb:∀ a0 a1 ec,a0+a1+ec≤ 3->f a0 a1 ec< B1)
   {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 3) (hec:ec≤ 1) :
   ((co (an f)).getA a0 a1).getC ec=f a0 a1 ec:=by
 have ha0:a0≤ 3:=by omega
 have ha1:a1≤ 3:=by omega
 unfold co
 by_cases hz:(an f).isZero4=true
 . rw [if_pos hz]
   unfold bd.isZero4 an at hz;rw [Nat.beq_eq] at hz;change (ar 0 f+ar 1 f)+(ar 2 f+ar 3 f)=0 at hz;have h0:ar 0 f=0:=by omega
   have h1:ar 1 f=0:=by omega
   have h2:ar 2 f=0:=by omega
   have h3:ar 3 f=0:=by omega
   rw [bB] at h0 h1 h2 h3
   have hfe:f a0 a1 ec=0:=by
     have hk:a0+a1+ec=0∨a0+a1+ec=1∨a0+a1+ec=2∨a0+a1+ec=3:=by omega
     rcases hk with h | h | h | h
     . have:=h0 a0 a1 (by omega);rwa [show 0-a0-a1=ec by omega] at this
     . have:=h1 a0 a1 (by omega);rwa [show 1-a0-a1=ec by omega] at this
     . have:=h2 a0 a1 (by omega);rwa [show 2-a0-a1=ec by omega] at this
     . have:=h3 a0 a1 (by omega);rwa [show 3-a0-a1=ec by omega] at this
   rw [hfe]
   interval_cases a0 <;> interval_cases a1 <;> interval_cases ec <;> (try omega) <;> rfl
 . rw [if_neg hz];dsimp only [an]
   rw [ip (fun x y z h=>hb x y z (by omega)),iq (fun x y z h=>hb x y z (by omega)),ir (fun x y z h=>hb x y z (by omega)),fg]
   interval_cases a0 <;> interval_cases a1 <;> interval_cases ec <;> (try omega) <;> rfl
def be.NzValid (m:be):Prop:=m.nz=false->∀ (i j:Fin 3) (ec:ℕ),ec≤ 3->(m.getM i j).getC ec=0
lemma be.nzValid_zero:be.zero.NzValid:=by
 intro _ i j ec _;fin_cases i <;> fin_cases j <;> interval_cases ec <;> rfl
lemma be.nzValid_mkMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22:bh) :
   (cN a00 a01 a02 a10 a11 a12 a20 a21 a22).NzValid:=by
 intro hnz i j ec hec;unfold cN at hnz;simp only [Bool.not_eq_false',Nat.beq_eq,bh.sum4,bf] at hnz
 fin_cases i <;> fin_cases j <;> interval_cases ec <;> simp only [be.getM,bh.getC,cN] <;> omega
lemma ix (a0 a1 ec:ℕ):(cn.zeroPoly.getA a0 a1).getC ec=0:=by
 unfold cn.zeroPoly cn.getA;have h0:bh.zero.getC ec=0:=by cases ec with | zero=>rfl | succ e=>cases e with | zero=>rfl | succ e=>cases e with | zero=>rfl | succ e=>cases e <;> rfl
 split <;> exact h0
lemma ic (a0 a1:ℕ):cn.zeroMat3.getA a0 a1=be.zero:=by
 unfold cn.zeroMat3 cn.getA;split <;> rfl
lemma g0 (u00 u01 u02 u10 u11 u12 u20 u21 u22:cn bh)
   (a0 a1:ℕ) (ha:a0+a1≤ 3) (i j:Fin 3) :
   let arr:cn be:=⟨cN u00.x0 u01.x0 u02.x0 u10.x0 u11.x0 u12.x0 u20.x0 u21.x0 u22.x0,cN u00.x1 u01.x1 u02.x1 u10.x1 u11.x1 u12.x1 u20.x1 u21.x1 u22.x1,cN u00.x2 u01.x2 u02.x2 u10.x2 u11.x2 u12.x2 u20.x2 u21.x2 u22.x2,cN u00.x3 u01.x3 u02.x3 u10.x3 u11.x3 u12.x3 u20.x3 u21.x3 u22.x3,be.zero,be.zero,cN u00.x6 u01.x6 u02.x6 u10.x6 u11.x6 u12.x6 u20.x6 u21.x6 u22.x6,cN u00.x7 u01.x7 u02.x7 u10.x7 u11.x7 u12.x7 u20.x7 u21.x7 u22.x7,cN u00.x8 u01.x8 u02.x8 u10.x8 u11.x8 u12.x8 u20.x8 u21.x8 u22.x8,be.zero,be.zero,cN u00.x11 u01.x11 u02.x11 u10.x11 u11.x11 u12.x11 u20.x11 u21.x11 u22.x11,cN u00.x12 u01.x12 u02.x12 u10.x12 u11.x12 u12.x12 u20.x12 u21.x12 u22.x12,be.zero,be.zero,cN u00.x15 u01.x15 u02.x15 u10.x15 u11.x15 u12.x15 u20.x15 u21.x15 u22.x15,be.zero,be.zero,be.zero,be.zero,be.zero⟩
   (arr.getA a0 a1).getM i j=(match i.val,j.val with
      | 0,0=>u00 | 0,1=>u01 | 0,2=>u02
      | 1,0=>u10 | 1,1=>u11 | 1,2=>u12
      | 2,0=>u20 | 2,1=>u21 | _,_=>u22).getA a0 a1∧(arr.getA a0 a1).NzValid:=by
 have ha0:a0≤ 3:=by omega
 have ha1:a1≤ 3:=by omega
 dsimp only
 interval_cases a0 <;> interval_cases a1 <;> (try omega) <;>
   exact ⟨by fin_cases i <;> fin_cases j <;> rfl,be.nzValid_mkMat3 _ _ _ _ _ _ _ _ _⟩
lemma jp (v00 v01 v02 v10 v11 v12 v20 v21 v22:bd)
   (f:Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (hv:∀ i j:Fin 3,(match i.val,j.val with
     | 0,0=>v00 | 0,1=>v01 | 0,2=>v02
     | 1,0=>v10 | 1,1=>v11 | 1,2=>v12
     | 2,0=>v20 | 2,1=>v21 | _,_=>v22)=an (f i j))
   (hb:∀ i j a0 a1 ec,a0+a1+ec≤ 3->f i j a0 a1 ec< B1)
   {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 3) (hec:ec≤ 1) (i j:Fin 3) :
   let c:=cm ⟨v00,v01,v02⟩ ⟨v10,v11,v12⟩ ⟨v20,v21,v22⟩
   ((c.getA a0 a1).getM i j).getC ec=f i j a0 a1 ec∧(c.getA a0 a1).NzValid:=by
 dsimp only;unfold cm
 by_cases hz:v00.isZero4&&v01.isZero4&&v02.isZero4&&v10.isZero4&&v11.isZero4&&v12.isZero4&&v20.isZero4&&v21.isZero4&&v22.isZero4
 . rw [if_pos hz]
   have j3:(an (f i j)).isZero4=true:=by
     simp only [Bool.and_eq_true] at hz;rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,kM⟩,eA⟩,es⟩,h20⟩,j8⟩,jw⟩;have hvi:=hv i j
     fin_cases i <;> fin_cases j <;> (dsimp only at hvi;rw [← hvi];assumption)
   have og:=fD (hb i j) ha hec
   have h0:((co (an (f i j))).getA a0 a1).getC ec=0:=by
     unfold co;rw [if_pos j3,ix]
   rw [h0] at og;rw [ic];exact ⟨by rw [← og];exact be.nzValid_zero rfl i j ec (by omega),be.nzValid_zero⟩
 . rw [if_neg hz];dsimp only
   rcases g0 (co v00) (co v01) (co v02)
     (co v10) (co v11) (co v12) (co v20) (co v21) (co v22)
     a0 a1 (by omega) i j with ⟨hm,hnz⟩
   refine ⟨?_,hnz⟩;rw [hm];have hvi:=hv i j
   fin_cases i <;> fin_cases j <;>
     (simp only at hvi ⊢;rw [hvi];exact fD (hb _ _) ha hec)
lemma jO (r:ℕ):aw r (fun _=>0)=0:=by
 unfold aw;simp
lemma j6 (r:ℕ) (f g:ℕ->ℕ) :
   aw r (fun a=>f a+g a)=aw r f+aw r g:=by
 unfold aw;simp [add_mul,sum_add_distrib]
lemma jC (r c:ℕ) (f:ℕ->ℕ) :
   aw r (fun a=>c*f a)=c*aw r f:=by
 unfold aw;rw [mul_sum];refine sum_congr rfl fun a _=>by ring
lemma jd (k:ℕ):ar k (fun _ _ _=>0)=0:=by
 unfold ar;simp [jO]
lemma jB (k:ℕ) (f g:ℕ->ℕ->ℕ->ℕ) :
   ar k (fun a0 a1 ec=>f a0 a1 ec+g a0 a1 ec)=ar k f+ar k g:=by
 unfold ar;simp only [j6,add_mul,sum_add_distrib]
lemma iF (k c:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   ar k (fun a0 a1 ec=>c*f a0 a1 ec)=c*ar k f:=by
 unfold ar;rw [mul_sum];refine sum_congr rfl fun a0 _=>?_;rw [jC];ring
lemma ff:an (fun _ _ _=>0)=bd.zero:=by
 simp [an,bd.zero,jd]
lemma dG (f g:ℕ->ℕ->ℕ->ℕ) :
   bd.add (an f) (an g)=an (fun a0 a1 ec=>f a0 a1 ec+g a0 a1 ec):=by
 simp only [bd.add,an,jB];rfl
lemma jc (c:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   bd.scale c (an f)=an (fun a0 a1 ec=>c*f a0 a1 ec):=by
 simp only [bd.scale,an,iF];rfl
def ee (b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ):ℕ->ℕ->ℕ->ℕ:=fun a0 a1 ec=>if b0≤ a0∧b1≤ a1∧dec≤ ec then f (a0-b0) (a1-b1) (ec-dec) else 0
lemma jD (r b1:ℕ) (f:ℕ->ℕ) :
   aw r (fun a1=>if b1≤ a1 then f (a1-b1) else 0)=if b1≤ r then aw (r-b1) f*B1 ^ b1 else 0:=by
 unfold aw;split_ifs with hle
 . rw [sum_mul]
   have fI:∑ a1∈range (r+1),(if b1≤ a1 then f (a1-b1) else 0)*B1 ^ a1=∑ a1∈(range (r+1)).filter (fun a1=>b1≤ a1),f (a1-b1)*B1 ^ a1:=by
     rw [sum_filter];refine sum_congr rfl fun a _=>by split_ifs <;> simp
   rw [fI];symm;refine sum_nbij' (fun a=>a+b1) (fun a=>a-b1) ?_ ?_ ?_ ?_ ?_
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a _;simp
   . intro a ha;simp only [mem_filter,mem_range] at ha;omega
   . intro a _;simp only [Nat.add_sub_cancel];rw [pow_add];ring
 . apply sum_eq_zero;intro a ha;simp only [mem_range] at ha
   dsimp only;rw [if_neg (by omega),zero_mul]
lemma jE (r m:ℕ) (hm:m≤ r) (f:ℕ->ℕ) :
   aw r (fun a1=>if a1≤ m then f a1 else 0)=aw m f:=by
 unfold aw
 have kg:range (m+1)⊆range (r+1):=by
   intro a ha;simp only [mem_range] at ha ⊢;omega
 rw [← sum_subset kg]
 . refine sum_congr rfl fun a ha=>?_
   simp only [mem_range] at ha;dsimp only;rw [if_pos (by omega)]
 . intro a ha hna;simp only [mem_range] at ha hna;dsimp only;rw [if_neg (by omega),zero_mul]
lemma iG (k b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   ar k (ee b0 b1 dec f)=if b0+b1+dec≤ k then
       ar (k-(b0+b1+dec)) f*(B6 ^ b0*B1 ^ b1)
     else 0:=by
 unfold ar ee;split_ifs with hle
 . rw [sum_mul]
   have fI:∑ a0∈range (k+1),aw (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
         then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)*B6 ^ a0=∑ a0∈(range (k+1)).filter (fun a0=>b0≤ a0∧a0+b1+dec≤ k),aw (k-a0-dec-b1) (fun a1=>f (a0-b0) a1 (k-a0-dec-b1-a1))*B1 ^ b1*B6 ^ a0:=by
     rw [sum_filter];refine sum_congr rfl fun a0 ha0=>?_;simp only [mem_range] at ha0;split_ifs with ha
     . have h1:aw (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
           then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=aw (k-a0) (fun a1=>if a1≤ k-a0-dec
             then (if b1≤ a1 then f (a0-b0) (a1-b1) (k-a0-dec-a1) else 0) else 0):=by
         unfold aw;refine sum_congr rfl fun a1 ha1=>?_;simp only [mem_range] at ha1;dsimp only
         by_cases h1:b1≤ a1 <;> by_cases h2:a1≤ k-a0-dec
         . rw [if_pos (by omega),if_pos h2,if_pos h1,show k-a0-a1-dec=k-a0-dec-a1 by omega]
         . rw [if_neg (by omega),if_neg h2]
         . rw [if_neg (by omega),if_pos h2,if_neg h1]
         . rw [if_neg (by omega),if_neg h2]
       have h2:aw (k-a0-dec) (fun a1=>if b1≤ a1
           then f (a0-b0) (a1-b1) (k-a0-dec-b1-(a1-b1)) else 0)=aw (k-a0-dec) (fun a1=>if b1≤ a1
             then f (a0-b0) (a1-b1) (k-a0-dec-a1) else 0):=by
         unfold aw;refine sum_congr rfl fun a1 _=>?_;dsimp only;split_ifs with hb1
         . rw [show k-a0-dec-b1-(a1-b1)=k-a0-dec-a1 by omega]
         . rfl
       rw [h1,jE (k-a0) (k-a0-dec) (by omega),← h2,jD (k-a0-dec) b1 (fun a1=>f (a0-b0) a1 (k-a0-dec-b1-a1)),if_pos (by omega)]
     . suffices aw (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
           then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=0 by rw [this,zero_mul]
       rw [bO];intro a1 ha1;rw [if_neg (by omega)]
   rw [fI];symm;refine sum_nbij' (fun a=>a+b0) (fun a=>a-b0) ?_ ?_ ?_ ?_ ?_
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a ha;simp only [mem_filter,mem_range] at ha ⊢;omega
   . intro a _;simp
   . intro a ha;simp only [mem_filter,mem_range] at ha;omega
   . intro a ha;simp only [mem_range] at ha
     simp only [Nat.add_sub_cancel];rw [show k-(a+b0)-dec-b1=k-(b0+b1+dec)-a by omega,pow_add];ring
 . apply sum_eq_zero;intro a0 ha0;simp only [mem_range] at ha0
   suffices aw (k-a0) (fun a1=>if b0≤ a0∧b1≤ a1∧dec≤ k-a0-a1
       then f (a0-b0) (a1-b1) (k-a0-a1-dec) else 0)=0 by rw [this,zero_mul]
   rw [bO];intro a1 ha1;rw [if_neg (by omega)]
lemma ch (b0 b1 dec:ℕ) (f:ℕ->ℕ->ℕ->ℕ) :
   an (ee b0 b1 dec f)=⟨if b0+b1+dec≤ 0 then ar (0-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 1 then ar (1-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 2 then ar (2-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 3 then ar (3-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 4 then ar (4-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0,if b0+b1+dec≤ 5 then ar (5-(b0+b1+dec)) f*(B6^b0*B1^b1) else 0⟩:=by
 simp only [an,iG]
lemma ga (f):bd.sh1_0 (an f)=an (ee 0 0 1 f):=by
 rw [ch];simp [bd.sh1_0,an]
lemma dP (f):bd.sh1_1 (an f)=an (ee 0 1 0 f):=by
 rw [ch];simp [bd.sh1_1,an]
lemma gb (f):bd.sh2_1 (an f)=an (ee 0 1 1 f):=by
 rw [ch];simp [bd.sh2_1,an]
lemma dQ (f):bd.sh1_2 (an f)=an (ee 1 0 0 f):=by
 rw [ch];simp [bd.sh1_2,an]
lemma gc (f):bd.sh2_2 (an f)=an (ee 1 0 1 f):=by
 rw [ch];simp [bd.sh2_2,an]
lemma dR (f):bd.sh2_3 (an f)=an (ee 1 1 0 f):=by
 rw [ch];simp [bd.sh2_3,an,← lV]
lemma gd (f):bd.sh3_3 (an f)=an (ee 1 1 1 f):=by
 rw [ch];simp [bd.sh3_3,an,← lV]
def bw (i:Fin 17):Bool × Bool × Bool × Bool × Bool × Bool:=match i.val with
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
def bU (i:Fin 7):Bool × Bool × Bool × Bool:=match i.val with
 | 0=>(false,false,false,false)
 | 1=>(true,false,false,false)
 | 2=>(true,false,true,false)
 | 3=>(false,true,false,false)
 | 4=>(false,true,true,false)
 | 5=>(false,true,false,true)
 | _=>(true,true,false,false)
def aF (i:Fin 3):Bool × Bool:=match i.val with
 | 0=>(false,false)
 | 1=>(true,false)
 | _=>(true,true)
inductive aC
 | plain | intReq | int2zReq | twoRow | twoRowHit | intOpt | intZero
 deriving DecidableEq
def jG (i:Fin 17):ℕ:=(bw i).1.toNat
def jH (i:Fin 17):ℕ:=(bw i).2.1.toNat
def os (i:Fin 17):ℕ:=(bw i).2.2.1.toNat
def el (mode:aC) (di:Fin 17):ℕ:=match mode with
 | .plain | .int2zReq | .intOpt=>os di
 | .intReq | .twoRow | .twoRowHit | .intZero=>0
def ig (mode:aC) (di:Fin 17):ℕ:=match mode with
 | .int2zReq=>if (bw di).2.2.1 then 1 else 2
 | _=>1
def d5 (mode:aC) (si di:Fin 17):Bool:=
 let (p0,p1,p2,nd0,nd1,nd2):=bw si
 let (b0,b1,b2,dn0,dn1,dn2):=bw di
 let eM:=(!nd0||b0==p0)&&(!nd1||b1==p1)
 match mode with
 | .twoRow=>!p2&&!nd2&&!b2&&eM&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1))&&!dn2
 | .twoRowHit=>!p2&&!nd2&&!b2&&!b1&&eM&&(dn0==!(b0==b1||b0==p0))&&!dn1&&!dn2
 | .plain=>eM&&(!nd2||b2)&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&(dn2==(b2&&!b1&&!p2))
 | .intReq=>eM&&(!nd2||b2)&&b2&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
 | .int2zReq | .intOpt=>eM&&(!nd2||b2)&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
 | .intZero=>eM&&(!nd2||b2)&&!b2&&(dn0==!(b0==b1||b0==p0))&&(dn1==(b1&&!b0&&!p1&&!b2))&&!dn2
def eW (cz:Fin 7) (cx:Fin 3) (si:Fin 17) (b0 b1:Bool):Bool:=
 let (p0,p1,p2,nd0,nd1,nd2):=bw si
 let (r0,r1,reqR0,reqR1):=bU cz
 let (cR,reqCR):=aF cx
 let n0:=!(b0==b1||b0==p0)
 let n1:=b1&&!b0&&!p1&&!cR
 let cRs:=cR&&(b1||p2)
 (!nd0||b0==p0)&&(!nd1||b1==p1)&&(!nd2||cR)&&(!n0||b0==r0)&&(!n1||b1==r1)&&(!reqR0||b0==r0)&&(!reqR1||b1==r1)&&(!reqCR||cRs)
def kq (bK:Fin 7) (bE:Fin 3) (b0 b1:Bool) (si:Fin 17):Bool:=
 let (p0,p1,reqL0,reqL1):=bU bK
 let (cL,reqCL):=aF bE
 let (sb0,sb1,sb2,sn0,sn1,sn2):=bw si
 (!reqL0||b0==p0)&&(!reqL1||b1==p1)&&(sb0==b0)&&(sb1==b1)&&(sb2==cL)&&(sn0==!(b0==b1||b0==p0))&&(sn1==(b1&&!b0&&!p1&&!cL))&&(sn2==(reqCL&&!b1))
def cu (bK:Fin 7) (bE:Fin 3) (si:Fin 17) (a0 a1 ec:ℕ):ℕ:=∑ b0:Bool,∑ b1:Bool,if kq bK bE b0 b1 si&&(a0==b0.toNat)&&(a1==b1.toNat)&&(ec==0) then 1 else 0
def cI (mode:aC) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) (a0 a1 ec:ℕ):ℕ:=ig mode di*ee (jG di) (jH di) (el mode di)
   (fun x y z=>∑ si:Fin 17,if d5 mode si di then f si x y z else 0) a0 a1 ec
def bD (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3) (a0 a1 ec:ℕ):ℕ:=∑ b0:Bool,∑ b1:Bool,ee b0.toNat b1.toNat 0
     (fun x y z=>∑ si:Fin 17,if eW cz cx si b0 b1 then f si x y z else 0) a0 a1 ec
def aQ (f:Fin 17->ℕ->ℕ->ℕ->ℕ):cU:=⟨an (f 0),an (f 1),an (f 2),an (f 3),an (f 4),an (f 5),an (f 6),an (f 7),an (f 8),an (f 9),an (f 10),an (f 11),an (f 12),an (f 13),an (f 14),an (f 15),an (f 16)⟩
def dD {α:Type} (g:α->ℕ):List α->ℕ
 | []=>0
 | x :: xs=>xs.foldl (fun acc y=>acc+g y) (g x)
lemma jP {α:Type} (g:α->ℕ) (L:List α) :
   dD g L=(L.map g).sum:=by
 cases L with
 | nil=>rfl
 | cons x xs=>
     simp only [dD,List.map_cons,List.sum_cons]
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
def cE:List (Fin 17):=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
lemma j7:List.finRange 17=cE:=by decide
lemma gj (P:Fin 17->Bool) (g:Fin 17->ℕ) :
   (∑ si:Fin 17,if P si then g si else 0)=dD g (cE.filter P):=by
 rw [jP,← j7,← gk P g (List.finRange 17) (List.nodup_finRange 17),List.toFinset_finRange]
lemma lh (b0 b1 dec c:ℕ) (f:ℕ->ℕ->ℕ->ℕ) (a0 a1 ec:ℕ) :
   ee b0 b1 dec (fun x y z=>c*f x y z) a0 a1 ec=c*ee b0 b1 dec f a0 a1 ec:=by
 unfold ee;split_ifs <;> simp
lemma kk (b0 b1 dec a0 a1 ec:ℕ) :
   ee b0 b1 dec (fun _ _ _=>0) a0 a1 ec=0:=by
 unfold ee;split_ifs <;> rfl
lemma lB (f:ℕ->ℕ->ℕ->ℕ) (a0 a1 ec:ℕ) :
   ee 0 0 0 f a0 a1 ec=f a0 a1 ec:=by
 unfold ee;simp
lemma it (mode:aC) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) :
   cI mode f di=ee (jG di) (jH di) (el mode di)
       (fun x y z=>ig mode di*dD (fun si=>f si x y z)
         (cE.filter (fun si=>d5 mode si di))):=by
 funext a0 a1 ec;simp only [cI,lh,gj]
lemma gO (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3) :
   bD f cz cx=fun a0 a1 ec=>((ee 0 0 0 (fun x y z=>dD (fun si=>f si x y z) (cE.filter (fun si=>eW cz cx si false false))) a0 a1 ec+ee 0 1 0 (fun x y z=>dD (fun si=>f si x y z) (cE.filter (fun si=>eW cz cx si false true))) a0 a1 ec)+ee 1 0 0 (fun x y z=>dD (fun si=>f si x y z) (cE.filter (fun si=>eW cz cx si true false))) a0 a1 ec)+ee 1 1 0 (fun x y z=>dD (fun si=>f si x y z) (cE.filter (fun si=>eW cz cx si true true))) a0 a1 ec:=by
 funext a0 a1 ec;unfold bD;simp only [Fintype.sum_bool,Bool.toNat_false,Bool.toNat_true,gj];omega
def kn (wt x:ℕ):ℕ:=if wt=1 then x else wt*x
def jK (b0 b1 dec:ℕ) (g:ℕ->ℕ->ℕ->ℕ):ℕ->ℕ->ℕ->ℕ:=if b0=0∧b1=0∧dec=0 then g else ee b0 b1 dec g
def iT (mode:aC) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17):ℕ->ℕ->ℕ->ℕ:=match cE.filter (fun si=>d5 mode si di) with
 | []=>fun _ _ _=>0
 | x :: xs=>jK (jG di) (jH di) (el mode di)
       (fun a0 a1 ec=>kn (ig mode di)
         (xs.foldl (fun acc y=>acc+f y a0 a1 ec) (f x a0 a1 ec)))
lemma eJ (mode:aC) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (di:Fin 17) :
   cI mode f di=iT mode f di:=by
 rw [it];unfold iT
 cases hL:cE.filter (fun si=>d5 mode si di) with
 | nil=>
     funext a0 a1 ec;simp only [dD,mul_zero,kk]
 | cons x xs=>
     funext a0 a1 ec;unfold jK;split_ifs with h0
     . rcases h0 with ⟨hb0,hb1,hd⟩
       simp only [hb0,hb1,hd,lB,kn,dD];split_ifs with hw
       . rw [hw,one_mul]
       . rfl
     . simp only [kn,dD]
       split_ifs with hw
       . simp only [hw,one_mul]
       . rfl
def fz (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3) (b0 b1:Bool) :
   Option (ℕ->ℕ->ℕ->ℕ):=match cE.filter (fun si=>eW cz cx si b0 b1) with
 | []=>none
 | x :: xs=>some (jK b0.toNat b1.toNat 0
       (fun a0 a1 ec=>xs.foldl (fun acc y=>acc+f y a0 a1 ec) (f x a0 a1 ec)))
def gJ:Option (ℕ->ℕ->ℕ->ℕ)->Option (ℕ->ℕ->ℕ->ℕ)->Option (ℕ->ℕ->ℕ->ℕ)
 | none,y=>y
 | some x,none=>some x
 | some x,some y=>some (fun a0 a1 ec=>x a0 a1 ec+y a0 a1 ec)
def eo:Option (ℕ->ℕ->ℕ->ℕ)->ℕ->ℕ->ℕ->ℕ
 | none=>fun _ _ _=>0
 | some x=>x
lemma kc (x y:Option (ℕ->ℕ->ℕ->ℕ)) (a0 a1 ec:ℕ) :
   eo (gJ x y) a0 a1 ec=eo x a0 a1 ec+eo y a0 a1 ec:=by
 cases x <;> cases y <;> simp [gJ,eo]
lemma g4 (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3)
   (b0 b1:Bool) (a0 a1 ec:ℕ) :
   eo (fz f cz cx b0 b1) a0 a1 ec=ee b0.toNat b1.toNat 0
       (fun x y z=>dD (fun si=>f si x y z) (cE.filter (fun si=>eW cz cx si b0 b1)))
       a0 a1 ec:=by
 unfold fz
 cases cE.filter (fun si=>eW cz cx si b0 b1) with
 | nil=>simp [eo,dD,kk]
 | cons x xs=>
     simp only [eo,jK,dD]
     cases b0 <;> cases b1 <;> simp [lB]
def gN (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3):ℕ->ℕ->ℕ->ℕ:=eo (gJ (gJ (gJ
   (fz f cz cx false false) (fz f cz cx false true))
   (fz f cz cx true false)) (fz f cz cx true true))
lemma is (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3) :
   bD f cz cx=gN f cz cx:=by
 rw [gO];funext a0 a1 ec;simp only [gN,kc,g4,Bool.toNat_false,Bool.toNat_true]
lemma gw (f g:Fin 17->ℕ->ℕ->ℕ->ℕ) :
   cU.add (aQ f) (aQ g)=aQ (fun si a0 a1 ec=>f si a0 a1 ec+g si a0 a1 ec):=by
 simp only [cU.add,lA,aQ,dG]
lemma gf :
   aQ (fun _ _ _ _=>0)=cU.zero:=by
 simp only [cU.zero,lZ,aQ,ff]
lemma cU.mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8
   a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 a14 b14 a15 b15 a16 b16:bd}
   (h0:a0=b0) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4)
   (h5:a5=b5) (h6:a6=b6) (h7:a7=b7) (h8:a8=b8) (h9:a9=b9)
   (kM:a10=b10) (eA:a11=b11) (es:a12=b12) (h13:a13=b13)
   (h14:a14=b14) (h15:a15=b15) (h16:a16=b16) :
   cU.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16=cU.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16:=by
 subst_vars;rfl
lemma cK (f):eK (aQ f)=aQ (cI .plain f):=by
 simp only [eK,lA,kM,eA,es,j8,jw,gY,ng,aQ,dG,ga,dP,gb,dQ,gc,dR,gd,eJ];apply cU.mk_eq <;> exact congrArg an rfl
lemma fN (f):gv (aQ f)=aQ (cI .intReq f):=by
 simp only [gv,lA,lZ,eA,es,gY,aQ,← ff,dG,dP,dQ,dR,eJ];apply cU.mk_eq <;> exact congrArg an rfl
lemma g6 (f):gu (aQ f)=aQ (cI .int2zReq f):=by
 simp only [gu,lA,lS,lZ,kM,eA,es,j8,jw,gY,ng,aQ,← ff,dG,jc,ga,dP,gb,dQ,gc,dR,gd,eJ];apply cU.mk_eq <;> exact congrArg an rfl
lemma ij (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3) :
   let a:=(bs (aQ f)).get cz.val
   (match cx.val with | 0=>a.x0 | 1=>a.x1 | _=>a.x2)=an (bD f cz cx):=by
 fin_cases cz <;> fin_cases cx <;>
   (simp only [bs,lA,eA,es,gY,gH.get,aQ,dG,dP,dQ,dR,is];
    exact congrArg an rfl)
lemma gC {bK:Fin 7} {bE:Fin 3} {si:Fin 17} {a0 a1 ec:ℕ}
   (h:1< a0∨1< a1∨0< ec):cu bK bE si a0 a1 ec=0:=by
 unfold cu;refine sum_eq_zero fun b0 _=>sum_eq_zero fun b1 _=>?_
 cases b0 <;> cases b1 <;> (simp only [Bool.toNat_false,Bool.toNat_true];split_ifs with hc <;> [skip;rfl])
 all_goals (simp only [Bool.and_eq_true,beq_iff_eq] at hc;omega)
lemma ii (bK:Fin 7) (bE:Fin 3) (si:Fin 17) :
   an (cu bK bE si)=⟨cu bK bE si 0 0 0,cu bK bE si 0 1 0*B1+cu bK bE si 1 0 0*B6,cu bK bE si 1 1 0*B7,0,0,0⟩:=by
 have hz:∀ a0 a1 ec,1< a0∨1< a1∨0< ec->cu bK bE si a0 a1 ec=0:=fun _ _ _ h=>gC h;unfold an
 congr 1
 . exact fg _
 . rw [fh,cZ,hz 0 0 1 (by omega),zero_add]
 . rw [fi,dC,cZ,hz 0 0 2 (by omega),hz 0 1 1 (by omega),hz 0 2 0 (by omega),hz 1 0 1 (by omega),hz 2 0 0 (by omega),lV];ring
 . rw [bB];intro a0 a1 hle;exact hz a0 a1 (3-a0-a1) (by omega)
 . rw [bB];intro a0 a1 hle;exact hz a0 a1 (4-a0-a1) (by omega)
 . rw [bB];intro a0 a1 hle;exact hz a0 a1 (5-a0-a1) (by omega)
lemma bd.mk_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5:ℕ}
   (h0:a0=b0) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4) (h5:a5=b5) :
   bd.mk a0 a1 a2 a3 a4 a5=bd.mk b0 b1 b2 b3 b4 b5:=by
 subst_vars;rfl
lemma jg (bK:Fin 7) (bE:Fin 3) :
   jf bK.val bE.val=aQ (cu bK bE):=by
 fin_cases bK <;> fin_cases bE
 all_goals
   simp only [jf,lZ,aQ,ii,bd.zero];apply cU.mk_eq <;> (apply bd.mk_eq <;> decide +kernel)
def bJ:List aC->(Fin 17->ℕ->ℕ->ℕ->ℕ)->(Fin 17->ℕ->ℕ->ℕ->ℕ)
 | [],f=>f
 | m :: ms,f=>bJ ms (cI m f)
lemma cF (ms1 ms2:List aC) (f:Fin 17->ℕ->ℕ->ℕ->ℕ) :
   bJ (ms1 ++ ms2) f=bJ ms2 (bJ ms1 f):=by
 induction ms1 generalizing f with
 | nil=>rfl
 | cons m ms ih=>exact ih (cI m f)
lemma iU (mode:aC):cI mode (fun _ _ _ _=>0)=fun _ _ _ _=>0:=by
 funext di a0 a1 ec;unfold cI ee;split_ifs <;> simp
lemma gP (mode:aC) (f g:Fin 17->ℕ->ℕ->ℕ->ℕ) :
   cI mode (fun si a0 a1 ec=>f si a0 a1 ec+g si a0 a1 ec)=fun di a0 a1 ec=>cI mode f di a0 a1 ec+cI mode g di a0 a1 ec:=by
 funext di a0 a1 ec;unfold cI ee;split_ifs
 . rw [← mul_add,← sum_add_distrib]
   exact congrArg (ig mode di*·) (sum_congr rfl fun si _=>by split_ifs <;> simp)
 . simp
lemma jy {ι:Type} [DecidableEq ι] (s:Finset ι) (mode:aC)
   (f:ι->Fin 17->ℕ->ℕ->ℕ->ℕ) :
   cI mode (fun si a0 a1 ec=>∑ x∈s,f x si a0 a1 ec)=fun di a0 a1 ec=>∑ x∈s,cI mode (f x) di a0 a1 ec:=by
 induction s using Finset.induction with
 | empty=>simp [iU]
 | insert a t ha ih=>
     have h1:(fun si a0 a1 ec=>∑ x∈insert a t,f x si a0 a1 ec)=fun si a0 a1 ec=>f a si a0 a1 ec+∑ x∈t,f x si a0 a1 ec:=by
       funext si a0 a1 ec;exact sum_insert ha
     rw [h1,gP,ih];funext di a0 a1 ec;exact (sum_insert (f:=fun x=>cI mode (f x) di a0 a1 ec) ha).symm
lemma jU (cz:Fin 7) (cx:Fin 3) :
   bD (fun _ _ _ _=>0) cz cx=fun _ _ _=>0:=by
 funext a0 a1 ec;unfold bD ee;refine sum_eq_zero fun b0 _=>sum_eq_zero fun b1 _=>?_;split_ifs <;> simp
lemma kd (f g:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3) :
   bD (fun si a0 a1 ec=>f si a0 a1 ec+g si a0 a1 ec) cz cx=fun a0 a1 ec=>bD f cz cx a0 a1 ec+bD g cz cx a0 a1 ec:=by
 funext a0 a1 ec;unfold bD ee;rw [← sum_add_distrib];refine sum_congr rfl fun b0 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun b1 _=>?_;split_ifs
 . rw [← sum_add_distrib]
   refine sum_congr rfl fun si _=>by split_ifs <;> simp
 . simp
lemma ke {ι:Type} [DecidableEq ι] (s:Finset ι) (f:ι->Fin 17->ℕ->ℕ->ℕ->ℕ)
   (cz:Fin 7) (cx:Fin 3) :
   bD (fun si a0 a1 ec=>∑ x∈s,f x si a0 a1 ec) cz cx=fun a0 a1 ec=>∑ x∈s,bD (f x) cz cx a0 a1 ec:=by
 induction s using Finset.induction with
 | empty=>simp [jU]
 | insert a t ha ih=>
     have h1:(fun si a0 a1 ec=>∑ x∈insert a t,f x si a0 a1 ec)=fun si a0 a1 ec=>f a si a0 a1 ec+∑ x∈t,f x si a0 a1 ec:=by
       funext si a0 a1 ec;exact sum_insert ha
     rw [h1,kd,ih];funext a0 a1 ec;exact (sum_insert (f:=fun x=>bD (f x) cz cx a0 a1 ec) ha).symm
def eS (b0 b1 b2 n0 n1 n2:Bool):Fin 17:=match b0,b1,b2,n0,n1,n2 with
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
def eu (mode:aC) (si:Fin 17) (col:Bool × Bool × Bool):Option (Fin 17):=
 let (p0,p1,p2,nd0,nd1,nd2):=bw si
 let (b0,b1,b2):=col
 let eM:=(!nd0||b0==p0)&&(!nd1||b1==p1)
 match mode with
 | .twoRow=>if !p2&&!nd2&&!b2&&eM then
       some (eS b0 b1 false (!(b0==b1||b0==p0)) (b1&&!b0&&!p1) false)
     else none
 | .twoRowHit=>if !p2&&!nd2&&!b2&&!b1&&eM then
       some (eS b0 false false (!(b0==false||b0==p0)) false false)
     else none
 | .plain=>if eM&&(!nd2||b2) then
       some (eS b0 b1 b2 (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!b2) (b2&&!b1&&!p2))
     else none
 | .intReq=>if eM&&(!nd2||b2)&&b2 then
       some (eS b0 b1 true (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&false) false)
     else none
 | .int2zReq | .intOpt=>if eM&&(!nd2||b2) then
       some (eS b0 b1 b2 (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!b2) false)
     else none
 | .intZero=>if eM&&(!nd2||b2)&&!b2 then
       some (eS b0 b1 false (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&true) false)
     else none
def gq (bK:Fin 7) (bE:Fin 3) (col:Bool × Bool × Bool):Option (Fin 17):=
 let (p0,p1,reqL0,reqL1):=bU bK
 let (cL,reqCL):=aF bE
 let (b0,b1,b2):=col
 if b2==cL&&(!reqL0||b0==p0)&&(!reqL1||b1==p1) then
   some (eS b0 b1 cL (!(b0==b1||b0==p0)) (b1&&!b0&&!p1&&!cL) (reqCL&&!b1))
 else none
lemma gQ (b0 b1 b2 n0 n1 n2:Bool) (di:Fin 17)
   (h0:b0=b1->n0=false)
   (h1:(b1=false∨b0=true∨b2=true)->n1=false)
   (h2:(b2=false∨b1=true)->n2=false) :
   eS b0 b1 b2 n0 n1 n2=di↔(bw di).1=b0∧(bw di).2.1=b1∧(bw di).2.2.1=b2∧(bw di).2.2.2.1=n0∧(bw di).2.2.2.2.1=n1∧(bw di).2.2.2.2.2=n2:=by
 have hst:∀ (d:Fin 17),eS (bw d).1 (bw d).2.1 (bw d).2.2.1 (bw d).2.2.2.1 (bw d).2.2.2.2.1 (bw d).2.2.2.2.2=d:=by
   decide
 have nL:∀ (a0 a1 a2 m0 m1 m2:Bool),(a0=a1->m0=false)->(a1=false∨a0=true∨a2=true->m1=false)->(a2=false∨a1=true->m2=false)->bw (eS a0 a1 a2 m0 m1 m2)=(a0,a1,a2,m0,m1,m2):=by
   intro a0 a1 a2 m0 m1 m2;cases a0 <;> cases a1 <;> cases a2 <;> cases m0 <;> cases m1 <;> cases m2 <;> decide
 constructor
 . rintro rfl;have:=nL b0 b1 b2 n0 n1 n2 h0 h1 h2;simp [this]
 . rintro ⟨e0,e1,e2,e3,e4,e5⟩;rw [← e0,← e1,← e2,← e3,← e4,← e5,hst di]
lemma c7 (bK:Fin 7) (bE:Fin 3) (col:Bool × Bool × Bool) (si:Fin 17) :
   (gq bK bE col=some si)↔(col.2.2=(aF bE).1∧kq bK bE col.1 col.2.1 si=true):=by
 rcases col with ⟨b0,b1,b2⟩;have hcr:(aF bE).1=false->(aF bE).2=false:=by fin_cases bE <;> decide
 unfold gq kq
 generalize bU bK=bt;rcases bt with ⟨p0,p1,reqL0,reqL1⟩
 generalize aF bE=ct at hcr ⊢;rcases ct with ⟨cL,reqCL⟩
 dsimp only at hcr ⊢;split_ifs with fc
 . rw [Option.some.injEq,gQ _ _ _ _ _ _ si
     (by intro h;subst h;simp)
     (by rintro (h | h | h) <;> simp_all)
     (by rintro (h | h) <;> simp_all)]
   simp only [Bool.and_eq_true,beq_iff_eq] at fc ⊢
   tauto
 . simp only [false_iff,Bool.and_eq_true,beq_iff_eq] at fc ⊢
   tauto
lemma c9 (mode:aC) (si:Fin 17) (col:Bool × Bool × Bool) (di:Fin 17) :
   (eu mode si col=some di)↔(col=((bw di).1,(bw di).2.1,(bw di).2.2.1)∧d5 mode si di=true):=by
 rcases col with ⟨b0,b1,b2⟩
 cases mode
 all_goals unfold eu d5
 all_goals generalize bw si=ts
 all_goals rcases ts with ⟨p0,p1,p2,nd0,nd1,nd2⟩
 all_goals dsimp only
 all_goals split_ifs with fc
 all_goals first | (generalize bw di=td;rcases td with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [false_iff,Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at fc ⊢;rintro ⟨⟨rfl,rfl,rfl⟩,h⟩;tauto) | (rw [Option.some.injEq,gQ _ _ _ _ _ _ di (by intro h;cases h;simp) (by rintro (h | h | h) <;> (try cases h) <;> simp) (by rintro (h | h) <;> (try cases h) <;> simp)];generalize bw di=td;rcases td with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at fc ⊢;exact ⟨fun ⟨e0,e1,e2,e3,e4,e5⟩=>by rw [e0,e1,e2,e3,e4,e5];simp_all;try (cases b1 <;> cases b2 <;> cases p1 <;> simp_all),fun ⟨⟨rfl,rfl,rfl⟩,h⟩=>by simp_all⟩)
def gI (mode:aC) (col:Bool × Bool × Bool):ℕ:=match mode with
 | .plain | .int2zReq | .intOpt=>col.2.2.toNat
 | .intReq | .twoRow | .twoRowHit | .intZero=>0
def ju (mode:aC) (col:Bool × Bool × Bool):ℕ:=match mode with
 | .int2zReq=>if col.2.2 then 1 else 2
 | _=>1
def aG (bK:Fin 7) (bE:Fin 3) (aa:List aC)
   (s:Fin (aa.length+1)->Bool × Bool × Bool) :
   (k:ℕ)->k≤ aa.length->Option (Fin 17)
 | 0,_=>gq bK bE (s ⟨0,by omega⟩)
 | k+1,hk=>Option.bind (aG bK bE aa s k (by omega))
       (fun si=>eu (aa.get ⟨k,hk⟩) si (s ⟨k+1,by omega⟩))
lemma gi (bK:Fin 7) (bE:Fin 3) (aa:List aC) (m:aC)
   (s:Fin (aa.length+1)->Bool × Bool × Bool)
   (s':Fin ((aa ++ [m]).length+1)->Bool × Bool × Bool)
   (hs:∀ i:Fin (aa.length+1),s' ⟨i.val,by simp only [List.length_append,List.length_singleton];omega⟩=s i)
   (k:ℕ) (hk:k≤ aa.length) :
   aG bK bE (aa ++ [m]) s' k (by simp only [List.length_append,List.length_singleton];omega)=aG bK bE aa s k hk:=by
 induction k with
 | zero=>
     unfold aG;have h0:=hs ⟨0,by omega⟩;dsimp only at h0;rw [h0]
 | succ k ih=>
     unfold aG;rw [ih (by omega)]
     have iz:(aa ++ [m]).get ⟨k,by simp only [List.length_append,List.length_singleton];omega⟩=aa.get ⟨k,hk⟩:=by
       simp [List.get_eq_getElem,List.getElem_append_left hk]
     have hsk:=hs ⟨k+1,by omega⟩;dsimp only at hsk;rw [iz,hsk]
def am {L:ℕ} (s:Fin L->Bool × Bool × Bool):ℕ:=∑ i:Fin L,(s i).1.toNat
def al {L:ℕ} (s:Fin L->Bool × Bool × Bool):ℕ:=∑ i:Fin L,(s i).2.1.toNat
def dy (aa:List aC) (s:Fin (aa.length+1)->Bool × Bool × Bool):ℕ:=∑ k:Fin aa.length,gI (aa.get k) (s ⟨k.val+1,by omega⟩)
def ev (aa:List aC) (s:Fin (aa.length+1)->Bool × Bool × Bool):ℕ:=∏ k:Fin aa.length,ju (aa.get k) (s ⟨k.val+1,by omega⟩)
def aj (aa:List aC) (s:Fin (aa.length+2)->Bool × Bool × Bool):ℕ:=∑ k:Fin aa.length,gI (aa.get k) (s ⟨k.val+1,by omega⟩)
def ap (aa:List aC) (s:Fin (aa.length+2)->Bool × Bool × Bool):ℕ:=∏ k:Fin aa.length,ju (aa.get k) (s ⟨k.val+1,by omega⟩)
def af (bK cz:Fin 7) (bE cx:Fin 3) (aa:List aC)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Bool:=
 let last:=s ⟨aa.length+1,by omega⟩
 (last.2.2==(aF cx).1)&&match aG bK bE aa (fun i=>s ⟨i.val,by omega⟩) aa.length le_rfl with
 | none=>false
 | some si=>eW cz cx si last.1 last.2.1
lemma jm {n:ℕ} {α:Type} [Fintype α] (F:(Fin (n+1)->α)->ℕ) :
   (∑ s:Fin (n+1)->α,F s)=∑ p:(Fin n->α) × α,F (Fin.snoc p.1 p.2):=by
 let e:(Fin n->α) × α ≃ (Fin (n+1)->α):={ toFun:=fun p=>Fin.snoc p.1 p.2,invFun:=fun s=>(Fin.init s,s (Fin.last n)),left_inv:=fun ⟨s,a⟩=>by ext i <;> simp [Fin.init,Fin.snoc],right_inv:=fun s=>Fin.snoc_init_self s }
 exact (Fintype.sum_equiv e _ _ (fun _=>rfl)).symm
lemma gs (bK:Fin 7) (bE:Fin 3) (aa:List aC) :
   ∀ (si:Fin 17) (a0 a1 ec:ℕ),bJ aa (cu bK bE) si a0 a1 ec=∑ s:Fin (aa.length+1)->Bool × Bool × Bool,if aG bK bE aa s aa.length le_rfl=some si∧am s=a0∧al s=a1∧dy aa s=ec
         then ev aa s else 0:=by
 induction aa using List.reverseRecOn with
 | nil=>
     intro si a0 a1 ec;simp only [bJ,List.length_nil,aG,am,al,dy,ev]
     let e:(Bool × Bool × Bool) ≃ (Fin 1->Bool × Bool × Bool):={ toFun:=fun x _=>x,invFun:=fun s=>s 0,left_inv:=fun _=>rfl,right_inv:=fun s=>by funext i;fin_cases i;rfl }
     rw [← Fintype.sum_equiv e _ _ (fun _=>rfl)];unfold cu;rw [Fintype.sum_prod_type]
     simp_rw [Fintype.sum_prod_type]
     refine sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>?_;simp only [Fintype.sum_bool,e,Equiv.coe_fn_mk,c7]
     cases hcr:(aF bE).1 <;>
       (simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,↓reduceIte,Nat.zero_add,Nat.add_zero];split_ifs with h1 h2 <;>
         simp_all [Bool.and_eq_true,beq_iff_eq])
 | append_singleton aa m ih=>
     intro di a0 a1 ec;rw [cF,bJ];dsimp only [bJ];unfold cI
     let N:=(aa ++ [m]).length
     have hN:N=aa.length+1:=by simp [N]
     let me:(Fin (aa.length+1)->Bool × Bool × Bool) × (Bool × Bool × Bool) ≃
         (Fin (aa.length+2)->Bool × Bool × Bool):={ toFun:=fun p=>Fin.snoc p.1 p.2,invFun:=fun s=>(Fin.init s,s (Fin.last (aa.length+1))),left_inv:=fun ⟨s,a⟩=>by simp [Fin.init_snoc,Fin.snoc_last],right_inv:=fun s=>Fin.snoc_init_self s }
     let eN:(Fin (aa.length+1)->Bool × Bool × Bool) × (Bool × Bool × Bool) ≃
         (Fin (N+1)->Bool × Bool × Bool):=me.trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _))
     symm;rw [← Fintype.sum_equiv eN _ _ (fun _=>rfl),Fintype.sum_prod_type];have mu:∀ (s:Fin (aa.length+1)->Bool × Bool × Bool) (col:Bool × Bool × Bool),
         let s':=eN (s,col)
         (if aG bK bE (aa ++ [m]) s' (aa ++ [m]).length le_rfl=some di∧am s'=a0∧al s'=a1∧dy (aa ++ [m]) s'=ec
          then ev (aa ++ [m]) s' else 0)=(if col=((bw di).1,(bw di).2.1,(bw di).2.2.1)∧jG di≤ a0∧jH di≤ a1∧el m di≤ ec
          then ig m di*∑ si:Fin 17,if d5 m si di then
            (if aG bK bE aa s aa.length le_rfl=some si∧am s=a0-jG di∧al s=a1-jH di∧dy aa s=ec-el m di
             then ev aa s else 0) else 0
          else 0):=by
       intro s col;dsimp only
       have i5:∀ i:Fin (aa.length+1),eN (s,col) ⟨i.val,by simp only [N,List.length_append,List.length_singleton];omega⟩=s i:=by
         intro i;simp only [eN,me,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.arrowCongr_apply,finCongr_symm];exact Fin.snoc_castSucc (α:=fun _=>Bool × Bool × Bool) col s i
       have i8:eN (s,col) ⟨aa.length+1,by simp only [N,List.length_append,List.length_singleton];omega⟩=col:=by
         simp only [eN,me,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.arrowCongr_apply,finCongr_symm];exact Fin.snoc_last (α:=fun _=>Bool × Bool × Bool) col s
       have kf:aG bK bE (aa ++ [m]) (eN (s,col)) (aa ++ [m]).length le_rfl=Option.bind (aG bK bE aa s aa.length le_rfl) (fun si=>eu m si col):=by
         have h1:∀ (k:ℕ) (hk:k≤ (aa ++ [m]).length),k=aa.length+1->aG bK bE (aa ++ [m]) (eN (s,col)) k hk=Option.bind (aG bK bE aa s aa.length le_rfl) (fun si=>eu m si col):=by
           intro k hk mP;subst mP;conv_lhs=>unfold aG
           rw [gi bK bE aa m s (eN (s,col)) i5 aa.length le_rfl]
           have iz:(aa ++ [m]).get ⟨aa.length,hk⟩=m:=by
             simp [List.get_eq_getElem]
           rw [iz,i8]
         exact h1 _ le_rfl (by simp)
       have hA0:am (eN (s,col))=am s+col.1.toNat:=by
         unfold am;rw [← Equiv.sum_comp (finCongr (show aa.length+1+1=(aa ++ [m]).length+1 by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun i _=>congrArg (fun p=>p.1.toNat) (i5 i)
         . exact congrArg (fun p=>p.1.toNat) i8
       have hA1:al (eN (s,col))=al s+col.2.1.toNat:=by
         unfold al;rw [← Equiv.sum_comp (finCongr (show aa.length+1+1=(aa ++ [m]).length+1 by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun i _=>congrArg (fun p=>p.2.1.toNat) (i5 i)
         . exact congrArg (fun p=>p.2.1.toNat) i8
       have hEC:dy (aa ++ [m]) (eN (s,col))=dy aa s+gI m col:=by
         unfold dy;rw [← Equiv.sum_comp (finCongr (show aa.length+1=(aa ++ [m]).length by simp)),Fin.sum_univ_castSucc]
         congr 1
         . refine sum_congr rfl fun k _=>?_
           have iz:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc)=aa.get k:=by
             simp [List.get_eq_getElem,List.getElem_append_left k.isLt]
           have hs1:=i5 ⟨k.val+1,by omega⟩;have kH:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨k.val+1,by simp only [List.length_append,List.length_singleton];omega⟩:=Fin.ext rfl;rw [iz,kH,hs1]
         . have iz:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length))=m:=by
             simp [List.get_eq_getElem]
           have kH:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length)).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨aa.length+1,by simp⟩:=Fin.ext rfl;rw [iz,kH,i8]
       have hWt:ev (aa ++ [m]) (eN (s,col))=ev aa s*ju m col:=by
         unfold ev;rw [← Equiv.prod_comp (finCongr (show aa.length+1=(aa ++ [m]).length by simp)),Fin.prod_univ_castSucc]
         congr 1
         . refine prod_congr rfl fun k _=>?_
           have iz:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc)=aa.get k:=by
             simp [List.get_eq_getElem,List.getElem_append_left k.isLt]
           have hs1:=i5 ⟨k.val+1,by omega⟩;have kH:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) k.castSucc).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨k.val+1,by simp only [List.length_append,List.length_singleton];omega⟩:=Fin.ext rfl;rw [iz,kH,hs1]
         . have iz:(aa ++ [m]).get (finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length))=m:=by
             simp [List.get_eq_getElem]
           have kH:(⟨(finCongr (show aa.length+1=(aa ++ [m]).length by simp) (Fin.last aa.length)).val+1,by omega⟩:Fin ((aa ++ [m]).length+1))=⟨aa.length+1,by simp⟩:=Fin.ext rfl;rw [iz,kH,i8]
       rw [kf,hA0,hA1,hEC,hWt]
       cases hopt:aG bK bE aa s aa.length le_rfl with
       | none=>
           simp only [Option.bind_none,reduceCtorEq,false_and,↓reduceIte,sum_const_zero,mul_zero,ite_self]
       | some si0=>
           simp only [Option.bind_some,c9,Option.some.injEq];have kF:(∑ si:Fin 17,if d5 m si di=true then
               if si0=si∧am s=a0-jG di∧al s=a1-jH di∧dy aa s=ec-el m di
               then ev aa s else 0 else 0)=if d5 m si0 di=true∧am s=a0-jG di∧al s=a1-jH di∧dy aa s=ec-el m di then ev aa s else 0:=by
             rw [sum_eq_single si0]
             . split_ifs <;> tauto
             . intro si _ hne;split_ifs with h1 h2
               . exact absurd h2.1.symm hne
               . rfl
               . rfl
             . intro h;exact absurd (mem_univ si0) h
           rw [kF]
           by_cases jX:col=((bw di).1,(bw di).2.1,(bw di).2.2.1)
           . subst jX
             have n8:gI m ((bw di).1,(bw di).2.1,(bw di).2.2.1)=el m di:=by
               cases m <;> rfl
             have oF:ju m ((bw di).1,(bw di).2.1,(bw di).2.2.1)=ig m di:=by
               cases m <;> rfl
             rw [n8,oF];have oU:((bw di).1,(bw di).2.1,(bw di).2.2.1).1.toNat=jG di:=rfl;have oQ:((bw di).1,(bw di).2.1,(bw di).2.2.1).2.1.toNat=jH di:=rfl;rw [oU,oQ];simp only [true_and]
             by_cases h1:d5 m si0 di=true∧am s+jG di=a0∧al s+jH di=a1∧dy aa s+el m di=ec
             . rw [if_pos h1,if_pos ⟨by omega,by omega,by omega⟩,if_pos ⟨h1.1,by omega,by omega,by omega⟩,mul_comm]
             . rw [if_neg h1]
               by_cases h2:jG di≤ a0∧jH di≤ a1∧el m di≤ ec
               . rw [if_pos h2,if_neg (fun h3=>h1 ⟨h3.1,by omega,by omega,by omega⟩),mul_zero]
               . rw [if_neg h2]
           . simp only [jX,false_and,↓reduceIte]
     simp_rw [mu]
     rw [sum_comm];rw [sum_eq_single ((bw di).1,(bw di).2.1,(bw di).2.2.1)]
     . unfold ee
       by_cases hle:jG di≤ a0∧jH di≤ a1∧el m di≤ ec
       . rw [if_pos hle]
         simp only [true_and,hle,↓reduceIte];rw [← mul_sum,sum_comm]
         exact congrArg (ig m di*·) (sum_congr rfl fun si _=>by
           split_ifs with hok
           . exact (ih si (a0-jG di) (a1-jH di) (ec-el m di)).symm
           . simp)
       . rw [if_neg hle]
         simp only [true_and,hle,↓reduceIte,sum_const_zero,mul_zero]
     . intro col _ hne
       refine sum_eq_zero fun s _=>by rw [if_neg (by tauto)]
     . intro h;exact absurd (mem_univ _) h
lemma dZ (bK cz:Fin 7) (bE cx:Fin 3) (aa:List aC)
   (a0 a1 ec:ℕ) :
   bD (bJ aa (cu bK bE)) cz cx a0 a1 ec=∑ s:Fin (aa.length+2)->Bool × Bool × Bool,if af bK cz bE cx aa s=true∧am s=a0∧al s=a1∧aj aa s=ec
       then ap aa s else 0:=by
 symm;rw [jm,Fintype.sum_prod_type];have mu:∀ (s:Fin (aa.length+1)->Bool × Bool × Bool) (col:Bool × Bool × Bool),(if af bK cz bE cx aa (Fin.snoc s col)=true∧am (Fin.snoc s col)=a0∧al (Fin.snoc s col)=a1∧aj aa (Fin.snoc s col)=ec
      then ap aa (Fin.snoc s col) else 0)=(if col.2.2=(aF cx).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1
      then ∑ si:Fin 17,if eW cz cx si col.1 col.2.1=true then
        (if aG bK bE aa s aa.length le_rfl=some si∧am s=a0-col.1.toNat∧al s=a1-col.2.1.toNat∧dy aa s=ec
         then ev aa s else 0) else 0
      else 0):=by
   intro s col
   have mF:(fun i:Fin (aa.length+1)=>Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩)=s:=by
     funext i;have hi:(⟨i.val,Nat.lt_succ_of_lt i.isLt⟩:Fin (aa.length+2))=i.castSucc:=rfl;rw [hi,Fin.snoc_castSucc]
   have lI:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨aa.length+1,by omega⟩=col:=by
     have hl:(⟨aa.length+1,by omega⟩:Fin (aa.length+2))=Fin.last (aa.length+1):=rfl;rw [hl,Fin.snoc_last]
   have hA0:am (Fin.snoc s col)=am s+col.1.toNat:=by
     unfold am;rw [Fin.sum_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.snoc_last]
   have hA1:al (Fin.snoc s col)=al s+col.2.1.toNat:=by
     unfold al;rw [Fin.sum_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.snoc_last]
   have hEC:aj aa (Fin.snoc s col)=dy aa s:=by
     unfold aj dy;refine sum_congr rfl fun k _=>?_;have hk:(⟨k.val+1,by omega⟩:Fin (aa.length+2))=(⟨k.val+1,by omega⟩:Fin (aa.length+1)).castSucc:=rfl
     have h1:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨k.val+1,by omega⟩=s ⟨k.val+1,by omega⟩:=by
       rw [hk,Fin.snoc_castSucc]
     exact congrArg (gI _) h1
   have hWt:ap aa (Fin.snoc s col)=ev aa s:=by
     unfold ap ev;refine prod_congr rfl fun k _=>?_;have hk:(⟨k.val+1,by omega⟩:Fin (aa.length+2))=(⟨k.val+1,by omega⟩:Fin (aa.length+1)).castSucc:=rfl
     have h1:Fin.snoc (α:=fun _=>Bool × Bool × Bool) s col ⟨k.val+1,by omega⟩=s ⟨k.val+1,by omega⟩:=by
       rw [hk,Fin.snoc_castSucc]
     exact congrArg (ju _) h1
   unfold af;dsimp only;rw [lI,mF,hA0,hA1,hEC,hWt]
   cases hopt:aG bK bE aa s aa.length le_rfl with
   | none=>simp
   | some si0=>
       have kF:(∑ si:Fin 17,if eW cz cx si col.1 col.2.1=true then
           if some si0=some si∧am s=a0-col.1.toNat∧al s=a1-col.2.1.toNat∧dy aa s=ec then ev aa s else 0 else 0)=if eW cz cx si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧al s=a1-col.2.1.toNat∧dy aa s=ec then ev aa s else 0:=by
         rw [sum_eq_single si0]
         . split_ifs <;> tauto
         . intro si _ hne;split_ifs with h1 h2
           . exact absurd (Option.some.inj h2.1).symm hne
           . rfl
           . rfl
         . intro h;exact absurd (mem_univ si0) h
       rw [kF]
       have fc:((col.2.2==(aF cx).1&&eW cz cx si0 col.1 col.2.1)=true∧am s+col.1.toNat=a0∧al s+col.2.1.toNat=a1∧dy aa s=ec)↔((col.2.2=(aF cx).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1)∧(eW cz cx si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧al s=a1-col.2.1.toNat∧dy aa s=ec)):=by
         simp only [Bool.and_eq_true,beq_iff_eq];constructor
         . rintro ⟨⟨h1,h2⟩,h3,h4,h5⟩
           exact ⟨⟨h1,by omega,by omega⟩,⟨h2,by omega,by omega,h5⟩⟩
         . rintro ⟨⟨h1,hle0,nP⟩,⟨h2,h3,h4,h5⟩⟩
           exact ⟨⟨h1,h2⟩,by omega,by omega,h5⟩
       by_cases hc1:col.2.2=(aF cx).1∧col.1.toNat≤ a0∧col.2.1.toNat≤ a1
       . rw [if_pos hc1]
         by_cases hc2:eW cz cx si0 col.1 col.2.1=true∧am s=a0-col.1.toNat∧al s=a1-col.2.1.toNat∧dy aa s=ec
         . rw [if_pos (fc.mpr ⟨hc1,hc2⟩),if_pos hc2]
         . rw [if_neg (fun h=>hc2 (fc.mp h).2),if_neg hc2]
       . rw [if_neg (fun h=>hc1 (fc.mp h).1),if_neg hc1]
 simp_rw [mu]
 rw [sum_comm,Fintype.sum_prod_type];unfold bD ee;refine sum_congr rfl fun b0 _=>?_;rw [Fintype.sum_prod_type];refine sum_congr rfl fun b1 _=>?_;rw [Fintype.sum_bool]
 cases hcr:(aF cx).1 <;>
   (simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,↓reduceIte,sum_const_zero,Nat.zero_add,Nat.add_zero,Nat.zero_le,and_true,Nat.sub_zero];
    split_ifs with hle
    . rw [sum_comm];refine sum_congr rfl fun si _=>?_
      split_ifs with hok
      . exact (gs bK bE aa si (a0-b0.toNat) (a1-b1.toNat) ec).symm
      . simp
    . simp)
lemma dO:∀ (m k:ℕ),(univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=k)).card≤ m ^ k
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
       have mq:0< m:=Nat.pos_of_ne_zero hm0
       let g:(Fin m->Bool)->Fin m × (Fin m->Bool):=fun v=>if h:v∈S then
           let j:=Classical.choose (hex v h)
           (j,Function.update v j false)
         else (⟨0,mq⟩,v)
       have mn:∀ v∈S,g v∈(univ:Finset (Fin m)) ×ˢ T:=by
         intro v hv;simp only [g,dif_pos hv,mem_product,mem_univ,true_and,T,mem_filter];have hj:v (Classical.choose (hex v hv))=true:=Classical.choose_spec (hex v hv);have ma:=(mem_filter.mp hv).2
         have hupd:∑ i:Fin m,(Function.update v (Classical.choose (hex v hv)) false i).toNat+1=∑ i:Fin m,(v i).toNat:=by
           rw [← add_sum_erase _ _ (mem_univ (Classical.choose (hex v hv))),← add_sum_erase _ _ (mem_univ (Classical.choose (hex v hv)))];have h1:(Function.update v (Classical.choose (hex v hv)) false (Classical.choose (hex v hv))).toNat=0:=by simp
           have h2:(v (Classical.choose (hex v hv))).toNat=1:=by simp [hj]
           have nS:∑ i∈univ.erase (Classical.choose (hex v hv)),(Function.update v (Classical.choose (hex v hv)) false i).toNat=∑ i∈univ.erase (Classical.choose (hex v hv)),(v i).toNat:=sum_congr rfl fun i hi=>by
               rw [Function.update_of_ne (ne_of_mem_erase hi)]
           rw [h1,h2,nS];omega
         omega
       have nH:Set.InjOn g S:=by
         intro v hv w hw hvw;simp only [mem_coe] at hv hw;dsimp only [g] at hvw;rw [dif_pos hv,dif_pos hw] at hvw;rcases Prod.mk.inj hvw with ⟨hj_eq,hf_eq⟩;have hvj:v (Classical.choose (hex v hv))=true:=Classical.choose_spec (hex v hv);have hwj:w (Classical.choose (hex w hw))=true:=Classical.choose_spec (hex w hw);funext i
         by_cases hi:i=Classical.choose (hex v hv)
         . subst hi;rw [hvj,hj_eq,hwj]
         . have hiw:i≠Classical.choose (hex w hw):=by rw [← hj_eq];exact hi
           have:=congrFun hf_eq i;rwa [Function.update_of_ne hi,Function.update_of_ne hiw] at this
       calc S.card≤ ((univ:Finset (Fin m)) ×ˢ T).card:=card_le_card_of_injOn g mn nH
         _=m*T.card:=by simp [card_product]
         _≤ m*m ^ k:=Nat.mul_le_mul_left m (dO m k)
         _=m ^ (k+1):=by rw [pow_succ']
def bb (aa:List aC):ℕ:=(aa.map fun m=>match m with | .int2zReq=>2 | _=>1).prod
lemma gF (aa:List aC) (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   ap aa s≤ bb aa:=by
 unfold ap bb
 have j0:(aa.map fun m=>match m with | .int2zReq=>2 | _=>1).prod=∏ k:Fin aa.length,match aa.get k with | .int2zReq=>2 | _=>1:=by
   rw [← List.prod_ofFn];congr 1;apply List.ext_getElem <;> simp
 rw [j0];refine prod_le_prod' fun k _=>?_;unfold ju;cases aa.get k <;> simp;split_ifs <;> omega
lemma cT (bK cz:Fin 7) (bE cx:Fin 3) (aa:List aC)
   (a0 a1 ec:ℕ) :
   bD (bJ aa (cu bK bE)) cz cx a0 a1 ec≤ bb aa*(aa.length+2) ^ (a0+a1+ec):=by
 rw [dZ]
 let m:=aa.length+2
 let P:(Fin m->Bool × Bool × Bool)->Prop:=fun s=>af bK cz bE cx aa s=true∧am s=a0∧al s=a1∧aj aa s=ec
 have nP:(∑ s:Fin m->Bool × Bool × Bool,if P s then ap aa s else 0)≤ (univ.filter (fun s=>P s)).card*bb aa:=by
   rw [← sum_filter]
   calc ∑ s∈univ.filter (fun s=>P s),ap aa s
      ≤ ∑ _∈univ.filter (fun s=>P s),bb aa:=sum_le_sum fun s _=>gF aa s
     _=(univ.filter (fun s=>P s)).card*bb aa:=by simp
 let isEcPos (i:Fin m):Bool:=if h:0< i.val∧i.val-1< aa.length then
     match aa.get ⟨i.val-1,h.2⟩ with
     | .plain | .int2zReq | .intOpt=>true
     | _=>false
   else false
 let mD:(Fin m->Bool × Bool × Bool)->(Fin m->Bool) × (Fin m->Bool) × (Fin m->Bool):=fun s=>(fun i=>(s i).1,fun i=>(s i).2.1,fun i=>if isEcPos i then (s i).2.2 else false)
 have mh:∀ s,af bK cz bE cx aa s=true->∀ i:Fin m,isEcPos i=false->(s i).2.2=if i.val=0 then (aF bE).1
         else if h:i.val-1< aa.length then
           match aa.get ⟨i.val-1,h⟩ with | .intReq=>true | _=>false
         else (aF cx).1:=by
   intro s hok i hne;unfold af at hok;dsimp only at hok;simp only [Bool.and_eq_true,beq_iff_eq] at hok
   cases hpref:aG bK bE aa (fun j=>s ⟨j.val,by omega⟩) aa.length le_rfl with
   | none=>simp [hpref] at hok
   | some siEnd=>
       have gS:∀ k (hk:k≤ aa.length),∃ si,aG bK bE aa (fun j=>s ⟨j.val,by omega⟩) k hk=some si:=by
         intro k hk
         have n7:∀ t,∀ (ht:t≤ aa.length),(∃ si,aG bK bE aa (fun j=>s ⟨j.val,by omega⟩) t ht=some si)->∀ u (hu:u≤ t),∃ si,aG bK bE aa (fun j=>s ⟨j.val,by omega⟩) u (by omega)=some si:=by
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
                 unfold aG at hsi
                 cases hprev:aG bK bE aa (fun j=>s ⟨j.val,by omega⟩) t (by omega) with
                 | none=>simp [hprev] at hsi
                 | some si'=>exact iht (by omega) ⟨si',hprev⟩ u (by omega)
         exact n7 aa.length le_rfl ⟨siEnd,hpref⟩ k hk
       have mH:i.val< aa.length+2:=i.isLt
       by_cases hi0:i.val=0
       . rw [if_pos hi0]
         rcases gS 0 (Nat.zero_le _) with ⟨si0,hsi0⟩;unfold aG at hsi0;rw [c7] at hsi0;have k8:i=⟨0,by omega⟩:=Fin.ext hi0;rw [k8];exact hsi0.1
       . rw [if_neg hi0]
         by_cases him:i.val-1< aa.length
         . rw [dif_pos him]
           have k8:i=⟨(i.val-1)+1,by omega⟩:=Fin.ext (by dsimp only;omega);rcases gS (i.val-1+1) (by omega) with ⟨si1,hsi1⟩;unfold aG at hsi1
           cases hprev:aG bK bE aa (fun j=>s ⟨j.val,by omega⟩) (i.val-1) (by omega) with
           | none=>simp [hprev] at hsi1
           | some si0=>
               rw [hprev,Option.bind_some] at hsi1;rw [c9] at hsi1;simp only [isEcPos,show 0< i.val∧i.val-1< aa.length from ⟨by omega,him⟩] at hne;have nQ:(s i).2.2=(s ⟨i.val-1+1,by omega⟩).2.2:=congrArg (fun x=>(s x).2.2) k8;rw [nQ,show (s ⟨i.val-1+1,by omega⟩).2.2=(bw si1).2.2.1 from congrArg (fun p=>p.2.2) hsi1.1];have cO:=hsi1.2
               cases hmd:aa.get ⟨i.val-1,him⟩ <;> simp only [hmd] at hne cO ⊢
               all_goals try contradiction
               . unfold d5 at cO;simp only [Bool.and_eq_true] at cO;exact cO.1.1.1.2
               . unfold d5 at cO;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cO;tauto
               . unfold d5 at cO;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cO;tauto
               . unfold d5 at cO;simp only [Bool.and_eq_true,Bool.not_eq_true'] at cO;tauto
         . rw [dif_neg him]
           have k8:i=⟨aa.length+1,by omega⟩:=Fin.ext (by dsimp only;omega);rw [k8];exact hok.1
 let F0:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=a0)
 let F1:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=a1)
 let F2:=univ.filter (fun v:Fin m->Bool=>(∑ j:Fin m,(v j).toNat)=ec)
 have mn:∀ s∈univ.filter (fun s=>P s),mD s∈F0 ×ˢ (F1 ×ˢ F2):=by
   intro s hs;simp only [mem_filter,mem_univ,true_and,P] at hs;simp only [mD,mem_product,F0,F1,F2,mem_filter,mem_univ,true_and];refine ⟨hs.2.1,hs.2.2.1,?_⟩;rw [← hs.2.2.2];unfold aj
   have fI:∑ j:Fin m,(if isEcPos j=true then (s j).2.2 else false).toNat=∑ j∈(univ:Finset (Fin m)).filter (fun j=>0< j.val∧j.val-1< aa.length),(if isEcPos j=true then (s j).2.2 else false).toNat:=by
     symm;refine sum_subset (filter_subset _ _) fun j _ hnj=>?_;simp only [mem_filter,mem_univ,true_and] at hnj;have hne:isEcPos j=false:=dif_neg hnj;rw [hne];rfl
   rw [fI];symm;refine sum_bij (fun (k:Fin aa.length) _=>(⟨k.val+1,by omega⟩:Fin m)) ?_ ?_ ?_ ?_
   . intro k _;simp only [mem_filter,mem_univ,true_and];omega
   . intro k1 _ k2 _ h;apply Fin.ext;have:=congrArg Fin.val h;dsimp only at this;omega
   . intro j hj;simp only [mem_filter,mem_univ,true_and] at hj
     refine ⟨⟨j.val-1,hj.2⟩,mem_univ _,Fin.ext (by dsimp only;omega)⟩
   . intro k _
     have hk:0< (k.val+1)∧(k.val+1)-1< aa.length:=⟨by omega,by omega⟩;have mP:(⟨(k.val+1)-1,hk.2⟩:Fin aa.length)=k:=Fin.ext (by dsimp only;omega);simp only [isEcPos,dif_pos hk,mP,gI]
     cases aa.get k <;> simp
 have nH:Set.InjOn mD (univ.filter (fun s=>P s)):=by
   intro s hs t ht hst;simp only [mem_coe,mem_filter,mem_univ,true_and,P] at hs ht;simp only [mD,Prod.mk.injEq] at hst;funext i;have h1:=congrFun hst.1 i;have h2:=congrFun hst.2.1 i;have h3:=congrFun hst.2.2 i
   cases mq:isEcPos i
   . have hs2:=mh s hs.1 i mq
     have ht2:=mh t ht.1 i mq;exact Prod.ext h1 (Prod.ext h2 (hs2.trans ht2.symm))
   . simp only [mq,↓reduceIte] at h3
     exact Prod.ext h1 (Prod.ext h2 h3)
 have fU:(univ.filter (fun s=>P s)).card≤ m ^ (a0+a1+ec):=by
   calc (univ.filter (fun s=>P s)).card
      ≤ (F0 ×ˢ (F1 ×ˢ F2)).card:=card_le_card_of_injOn mD mn nH
     _=F0.card*(F1.card*F2.card):=by simp [card_product]
     _≤ m ^ a0*(m ^ a1*m ^ ec):=Nat.mul_le_mul (dO m a0) (Nat.mul_le_mul (dO m a1) (dO m ec))
     _=m ^ (a0+a1+ec):=by rw [← pow_add,← pow_add,add_assoc]
 calc (∑ s:Fin m->Bool × Bool × Bool,if P s then ap aa s else 0)
    ≤ (univ.filter (fun s=>P s)).card*bb aa:=nP
   _≤ m ^ (a0+a1+ec)*bb aa:=Nat.mul_le_mul_right _ fU
   _=bb aa*m ^ (a0+a1+ec):=mul_comm _ _
def aI (t j:ℕ):List aC:=List.replicate j .plain ++ [.intReq] ++ List.replicate (t-1 - j) .plain
def ci (bK:Fin 7) (bE:Fin 3) (t:ℕ) (st:dv):Prop:=
 let init:=cu bK bE
 st.vp=aQ (bJ (List.replicate t .plain) init)∧st.vm2=aQ (if t≤ 1 then fun _ _ _ _=>0 else bJ (aI t (t-1)) init)∧st.vm1=aQ (fun si a0 a1 ec=>∑ j∈Ico 1 (t-1),bJ (aI t j) init si a0 a1 ec)∧st.vreq=aQ (bJ (.intReq :: List.replicate (t-1) .plain) init)∧st.v2z=aQ (bJ (.int2zReq :: List.replicate (t-1) .plain) init)
lemma iO (bK:Fin 7) (bE:Fin 3) :
   ci bK bE 1 (aS bK.val bE.val):=by
 unfold ci aS;rw [jg bK bE];refine ⟨?_,?_,?_,?_,?_⟩
 . simp [cK,bJ]
 . simp [gf]
 . simp [gf]
 . simp [fN,bJ]
 . simp [g6,bJ]
lemma iW {bK:Fin 7} {bE:Fin 3} {t:ℕ} (ht:1≤ t) {st:dv}
   (hst:ci bK bE t st) :
   ci bK bE (t+1) (aU st):=by
 rcases hst with ⟨hvp,hvm2,hvm1,hvreq,hv2z⟩;unfold ci aU;dsimp only;have mN:∀ (c:aC) (n:ℕ),List.replicate (n+1) c=List.replicate n c ++ [c]:=fun c n=>by rw [List.replicate_succ']
 refine ⟨?_,?_,?_,?_,?_⟩
 . rw [hvp,cK,mN,cF];rfl
 . rw [if_neg (by omega),hvp,fN]
   unfold aI;simp only [Nat.add_sub_cancel,Nat.sub_self,List.replicate_zero,List.append_nil,cF];rfl
 . have mM:∀ j∈Ico 1 (t-1),∀ si a0 a1 ec,cI .plain (bJ (aI t j) (cu bK bE)) si a0 a1 ec=bJ (aI (t+1) j) (cu bK bE) si a0 a1 ec:=by
     intro j hj si a0 a1 ec;simp only [mem_Ico] at hj
     have mo:aI (t+1) j=aI t j ++ [.plain]:=by
       unfold aI;have kg:t-j=(t-1 - j)+1:=by omega
       simp only [Nat.add_sub_cancel,kg,mN,List.append_assoc]
     rw [mo,cF];rfl
   by_cases ht1:t=1
   . subst ht1
     rw [if_pos le_rfl] at hvm2;rw [hvm1,hvm2,gw,cK,gP,jy,iU];apply congrArg aQ;funext si a0 a1 ec;simp
   . rw [if_neg (by omega)] at hvm2
     rw [hvm1,hvm2,gw,cK,gP,jy];apply congrArg aQ;funext si a0 a1 ec;simp only [Nat.add_sub_cancel]
     have ow:Ico 1 t=insert (t-1) (Ico 1 (t-1)):=by
       ext x;simp only [mem_Ico,mem_insert];omega
     rw [ow,sum_insert (by simp),add_comm]
     congr 1
     . have mo:aI (t+1) (t-1)=aI t (t-1) ++ [.plain]:=by
         unfold aI;simp only [Nat.add_sub_cancel];rw [show t-1 - (t-1)=0 by omega,show t-(t-1)=1 by omega];simp
       rw [mo,cF];rfl
     . exact sum_congr rfl fun j hj=>mM j hj si a0 a1 ec
 . rw [hvreq,cK];simp only [Nat.add_sub_cancel]
   have h1:aC.intReq :: List.replicate t aC.plain=(aC.intReq :: List.replicate (t-1) aC.plain) ++ [aC.plain]:=by
     have:t=(t-1)+1:=by omega
     conv_lhs=>rw [this,mN]
     rfl
   rw [h1,cF];rfl
 . rw [hv2z,cK];simp only [Nat.add_sub_cancel]
   have h1:aC.int2zReq :: List.replicate t aC.plain=(aC.int2zReq :: List.replicate (t-1) aC.plain) ++ [aC.plain]:=by
     have:t=(t-1)+1:=by omega
     conv_lhs=>rw [this,mN]
     rfl
   rw [h1,cF];rfl
def bL (a:dd) (bK:Fin 7) (bE:Fin 3):dv:=
 let r:=a.get bK.val
 match bE.val with | 0=>r.x0 | 1=>r.x1 | _=>r.x2
lemma iu (k:ℕ) (bK:Fin 7) (bE:Fin 3) :
   ci bK bE (k+1) (bL (eE k cS) bK bE):=by
 have oB:∀ (k t:ℕ) (ht:1≤ t) (a:dd),(∀ bK bE,ci bK bE t (bL a bK bE))->∀ bK bE,ci bK bE (t+k) (bL (eE k a) bK bE):=by
   intro k;induction k with
   | zero=>intro t _ a ha bK bE;simpa [eE] using ha bK bE
   | succ k ih=>
       intro t ht a ha bK bE
       have gS:∀ bK bE,ci bK bE (t+1) (bL (jL a) bK bE):=by
         intro br cr
         have iz:bL (jL a) br cr=aU (bL a br cr):=by
           fin_cases br <;> fin_cases cr <;> rfl
         rw [iz];exact iW ht (ha br cr)
       have nk:=ih (t+1) (by omega) (jL a) gS bK bE;rwa [show t+1+k=t+(k+1) by omega] at nk
 have mF:∀ bK bE,ci bK bE 1 (bL cS bK bE):=by
   intro br cr
   have iz:bL cS br cr=aS br.val cr.val:=by
     fin_cases br <;> fin_cases cr <;> rfl
   rw [iz];exact iO br cr
 have nk:=oB k 1 le_rfl cS mF bK bE;rwa [add_comm] at nk
lemma dI (a b:ℕ):Nat.mul a b=a*b:=rfl
lemma eH (a b:ℕ):Nat.sub a b=a-b:=rfl
lemma im (a b:ℕ):Nat.div a b=a / b:=rfl
lemma io (a b:ℕ):Nat.mod a b=a % b:=rfl
lemma gp (n:ℕ) (acc:aK) (f:ℕ->aK) :
   (dH n acc (fun k a=>aK.add a (f k))).s00=acc.s00+∑ k∈range n,(f k).s00∧(dH n acc (fun k a=>aK.add a (f k))).s01=acc.s01+∑ k∈range n,(f k).s01∧(dH n acc (fun k a=>aK.add a (f k))).i1 =acc.i1 +∑ k∈range n,(f k).i1 ∧(dH n acc (fun k a=>aK.add a (f k))).i2 =acc.i2 +∑ k∈range n,(f k).i2 ∧(dH n acc (fun k a=>aK.add a (f k))).j1 =acc.j1 +∑ k∈range n,(f k).j1 ∧(dH n acc (fun k a=>aK.add a (f k))).j2 =acc.j2 +∑ k∈range n,(f k).j2 ∧(dH n acc (fun k a=>aK.add a (f k))).k1 =acc.k1 +∑ k∈range n,(f k).k1 ∧(dH n acc (fun k a=>aK.add a (f k))).k2 =acc.k2 +∑ k∈range n,(f k).k2 ∧(dH n acc (fun k a=>aK.add a (f k))).l1 =acc.l1 +∑ k∈range n,(f k).l1 ∧(dH n acc (fun k a=>aK.add a (f k))).l2 =acc.l2 +∑ k∈range n,(f k).l2:=by
 induction n generalizing acc with
 | zero=>simp [dH]
 | succ n ih=>
     unfold dH;have h:=ih (aK.add acc (f n));simp only [aK.add,bf,sum_range_succ] at h ⊢;rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩;exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
lemma g2 (cs:List cg) (acc:ℕ × ℕ)
   (step:ℕ × ℕ->cg->ℕ × ℕ) (val:cg->ℤ)
   (gS:∀ s c,c∈cs->((step s c).1:ℤ)-(step s c).2=(s.1:ℤ)-s.2+val c) :
   ((cs.foldl step acc).1:ℤ)-(cs.foldl step acc).2=(acc.1:ℤ)-acc.2+(cs.map val).sum:=by
 induction cs generalizing acc with
 | nil=>simp
 | cons c cs ih=>
     simp only [List.foldl_cons,List.map_cons,List.sum_cons];rw [ih (step acc c) (fun s x hx=>gS s x (List.mem_cons_of_mem c hx)),gS acc c (List.mem_cons_self ..)];ring
def bQ (i:Fin 4):Fin 3:=match i.val with | 0=>0 | 1=>2 | 2=>1 | _=>2
def bS (i:Fin 4):Fin 3:=match i.val with | 0=>0 | 1=>1 | 2=>2 | _=>2
def bC (i:Fin 4):ℕ:=match i.val with | 0=>0 | _=>1
def cX (i:Fin 4):ℤ:=match i.val with | 3=>-1 | _=>1
lemma m3:bQ 0=0:=rfl
lemma m4:bQ 1=2:=rfl
lemma m5:bQ 2=1:=rfl
lemma m6:bQ 3=2:=rfl
lemma nb:bS 0=0:=rfl
lemma nc:bS 1=1:=rfl
lemma nd:bS 2=2:=rfl
lemma nf:bS 3=2:=rfl
lemma mW:bC 0=0:=rfl
lemma mX:bC 1=1:=rfl
lemma mY:bC 2=1:=rfl
lemma mZ:bC 3=1:=rfl
lemma m7:cX 0=1:=rfl
lemma m8:cX 1=1:=rfl
lemma m9:cX 2=1:=rfl
lemma na:cX 3=-1:=rfl
lemma iP (m:be):m.getM 0 0=m.m00:=rfl
lemma ks (m:be):m.getM 0 1=m.m01:=rfl
lemma kt (m:be):m.getM 0 2=m.m02:=rfl
lemma ku (m:be):m.getM 1 0=m.m10:=rfl
lemma kv (m:be):m.getM 1 1=m.m11:=rfl
lemma kw (m:be):m.getM 1 2=m.m12:=rfl
lemma kx (m:be):m.getM 2 0=m.m20:=rfl
lemma ky (m:be):m.getM 2 1=m.m21:=rfl
lemma kz (m:be):m.getM 2 2=m.m22:=rfl
def dJ (p q:bh) (d:ℕ):ℤ:=∑ r∈range (d+1),(p.getC r:ℤ)*(q.getC (d-r):ℤ)
def ki (mt mr:be) (i0 i2:Fin 4) (d:ℕ):ℤ:=∑ i1:Fin 4,if bC i1≤ d then
   cX i1*dJ (mt.getM (bQ i0) (bQ i1)) (mr.getM (bS i1) (bS i2)) (d-bC i1) else 0
def kj (mb ml:be) (i0 i2:Fin 4) (d:ℕ):ℤ:=∑ i3:Fin 4,if bC i3≤ d then
   cX i3*dJ (mb.getM (bQ i3) (bQ i2)) (ml.getM (bS i0) (bS i3)) (d-bC i3) else 0
def bF (mt mb ml mr:be) (tc:ℕ):ℤ:=∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cX i0*cX i1*cX i2*cX i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc then
       ((mt.getM (bQ i0) (bQ i1)).getC eT:ℤ)*((mb.getM (bQ i3) (bQ i2)).getC eB:ℤ)*((ml.getM (bS i0) (bS i3)).getC eL:ℤ)*((mr.getM (bS i1) (bS i2)).getC eR:ℤ)
     else 0
lemma eg {mt mb ml mr:be} {tc:ℕ} (htc:tc≤ 3)
   (ht:mt.NzValid) (hb:mb.NzValid) (hl:ml.NzValid) (hr:mr.NzValid)
   (h:mt.nz=false∨mb.nz=false∨ml.nz=false∨mr.nz=false) :
   bF mt mb ml mr tc=0:=by
 unfold bF;refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_
 suffices h0:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc then
         ((mt.getM (bQ i0) (bQ i1)).getC eT:ℤ)*((mb.getM (bQ i3) (bQ i2)).getC eB:ℤ)*((ml.getM (bS i0) (bS i3)).getC eL:ℤ)*((mr.getM (bS i1) (bS i2)).getC eR:ℤ)
       else 0)=0 by rw [h0,mul_zero]
 refine sum_eq_zero fun eT heT=>sum_eq_zero fun eB heB=>sum_eq_zero fun eL heL=>sum_eq_zero fun eR heR=>?_;simp only [mem_range] at heT heB heL heR;split_ifs
 . rcases h with h' | h' | h' | h'
   . rw [ht h' _ _ eT (by omega)];simp
   . rw [hb h' _ _ eB (by omega)];simp
   . rw [hl h' _ _ eL (by omega)];simp
   . rw [hr h' _ _ eR (by omega)];simp
 . rfl
lemma e9 (mt mb ml mr:be) (tc:ℕ) :
   bF mt mb ml mr tc=∑ i0:Fin 4,∑ i2:Fin 4,if bC i0+bC i2≤ tc then
         cX i0*cX i2*∑ d∈range (tc-bC i0-bC i2+1),ki mt mr i0 i2 d*kj mb ml i0 i2 (tc-bC i0-bC i2-d)
       else 0:=by
 unfold bF;refine sum_congr rfl fun i0 _=>?_;rw [sum_comm];refine sum_congr rfl fun i2 _=>?_
 by_cases hle:bC i0+bC i2≤ tc
 . rw [if_pos hle]
   let rem:=tc-bC i0-bC i2
   have oH:∑ d∈range (rem+1),ki mt mr i0 i2 d*kj mb ml i0 i2 (rem-d)=∑ i1:Fin 4,∑ i3:Fin 4,cX i1*cX i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc then
             ((mt.getM (bQ i0) (bQ i1)).getC eT:ℤ)*((mb.getM (bQ i3) (bQ i2)).getC eB:ℤ)*((ml.getM (bS i0) (bS i3)).getC eL:ℤ)*((mr.getM (bS i1) (bS i2)).getC eR:ℤ)
           else 0:=by
     have h1:∀ d∈range (rem+1),ki mt mr i0 i2 d*kj mb ml i0 i2 (rem-d)=∑ i1:Fin 4,∑ i3:Fin 4,cX i1*cX i3*(if bC i1≤ d∧bC i3≤ rem-d then
             dJ (mt.getM (bQ i0) (bQ i1)) (mr.getM (bS i1) (bS i2)) (d-bC i1)*dJ (mb.getM (bQ i3) (bQ i2)) (ml.getM (bS i0) (bS i3)) (rem-d - bC i3)
            else 0):=by
       intro d _;unfold ki kj;rw [sum_mul];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_
       by_cases hc1:bC i1≤ d <;> by_cases hc2:bC i3≤ rem-d
       . simp [hc1,hc2];ring
       . simp [hc1,hc2]
       . simp [hc1,hc2]
       . simp [hc1,hc2]
     rw [sum_congr rfl h1,sum_comm];refine sum_congr rfl fun i1 _=>?_;rw [sum_comm];refine sum_congr rfl fun i3 _=>?_;rw [← mul_sum];congr 1;have nm:∀ (pT pB pL pR:bh),(∑ d∈range (rem+1),if bC i1≤ d∧bC i3≤ rem-d then
             dJ pT pR (d-bC i1)*dJ pB pL (rem-d - bC i3)
           else 0)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc then
             (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC eL:ℤ)*(pR.getC eR:ℤ)
           else 0:=by
       intro pT pB pL pR;have gS:∀ d∈range (rem+1),(if bC i1≤ d∧bC i3≤ rem-d then
             dJ pT pR (d-bC i1)*dJ pB pL (rem-d - bC i3) else 0)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i1+eT+eR=d∧bC i3+eB+eL=rem-d then
               (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC eL:ℤ)*(pR.getC eR:ℤ)
             else 0:=by
         intro d hd;simp only [mem_range] at hd;split_ifs with hc
         . unfold dJ
           rw [sum_mul];have h2:∑ eT∈range (d-bC i1+1),((pT.getC eT:ℤ)*(pR.getC (d-bC i1-eT):ℤ))*∑ eB∈range (rem-d - bC i3+1),(pB.getC eB:ℤ)*(pL.getC (rem-d - bC i3-eB):ℤ)=∑ eT∈range (tc+1),∑ eB∈range (tc+1),if eT≤ d-bC i1∧eB≤ rem-d - bC i3 then
                   (pT.getC eT:ℤ)*(pB.getC eB:ℤ)*(pL.getC (rem-d - bC i3-eB):ℤ)*(pR.getC (d-bC i1-eT):ℤ)
                 else 0:=by
             have om:range (d-bC i1+1)⊆range (tc+1):=by
               intro x hx;simp only [mem_range] at hx ⊢;omega
             rw [← sum_subset om]
             . refine sum_congr rfl fun eT heT=>?_
               simp only [mem_range] at heT;rw [mul_sum]
               have on:range (rem-d - bC i3+1)⊆range (tc+1):=by
                 intro x hx;simp only [mem_range] at hx ⊢;omega
               rw [← sum_subset on]
               . refine sum_congr rfl fun eB heB=>?_
                 simp only [mem_range] at heB;rw [if_pos (by omega)];ring
               . intro eB heB hne;simp only [mem_range] at heB hne;rw [if_neg (by omega)]
             . intro eT heT hne;simp only [mem_range] at heT hne
               refine sum_eq_zero fun eB _=>by rw [if_neg (by omega)]
           rw [h2];refine sum_congr rfl fun eT heT=>sum_congr rfl fun eB heB=>?_;simp only [mem_range] at heT heB
           by_cases htb:eT≤ d-bC i1∧eB≤ rem-d - bC i3
           . rw [if_pos htb];symm
             rw [sum_eq_single (rem-d - bC i3-eB)]
             . rw [sum_eq_single (d-bC i1-eT)]
               . rw [if_pos (by omega)]
               . intro eR _ hne;rw [if_neg (by omega)]
               . intro h;exact absurd (mem_range.mpr (by omega)) h
             . intro eL _ hne;refine sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
             . intro h;exact absurd (mem_range.mpr (by omega)) h
           . rw [if_neg htb];symm
             refine sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
         . symm;refine sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
       rw [sum_congr rfl gS];rw [sum_comm];refine sum_congr rfl fun eT heT=>?_;rw [sum_comm];refine sum_congr rfl fun eB heB=>?_;rw [sum_comm];refine sum_congr rfl fun eL heL=>?_;rw [sum_comm];refine sum_congr rfl fun eR heR=>?_
       by_cases heq:bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc
       . rw [if_pos heq,sum_eq_single (bC i1+eT+eR)]
         . rw [if_pos (by omega)]
         . intro d _ hne;rw [if_neg (by omega)]
         . intro h;exact absurd (mem_range.mpr (by omega)) h
       . rw [if_neg heq];refine sum_eq_zero fun d hd=>?_
         simp only [mem_range] at hd;rw [if_neg (by omega)]
     exact nm _ _ _ _
   rw [oH,mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>by ring
 . rw [if_neg hle]
   refine sum_eq_zero fun i1 _=>sum_eq_zero fun i3 _=>?_
   suffices h0:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc then
           ((mt.getM (bQ i0) (bQ i1)).getC eT:ℤ)*((mb.getM (bQ i3) (bQ i2)).getC eB:ℤ)*((ml.getM (bS i0) (bS i3)).getC eL:ℤ)*((mr.getM (bS i1) (bS i2)).getC eR:ℤ)
         else 0)=0 by rw [h0,mul_zero]
   refine sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>by rw [if_neg (by omega)]
lemma kD (mt mb ml mr:be) :
   bF mt mb ml mr 0=(mt.m00.c0:ℤ)*mb.m00.c0*ml.m00.c0*mr.m00.c0:=by
 rw [e9];simp only [Fin.sum_univ_four,mW,mX,mY,mZ,m7,m8,m9,na,ki,kj,dJ,m3,m4,m5,m6,nb,nc,nd,nf,sum_range_one,iP,bh.getC,Nat.reduceAdd,Nat.sub_zero,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte];ring
lemma kE (mt mb ml mr:be) :
   bF mt mb ml mr 1=(((mt.m00.c1:ℤ)*mb.m00.c0+mt.m00.c0*mb.m00.c1)*(ml.m00.c0*mr.m00.c0)+(mt.m00.c0*mb.m00.c0)*(ml.m00.c1*mr.m00.c0+ml.m00.c0*mr.m00.c1)+(mt.m20.c0*mb.m00.c0)*(ml.m10.c0*mr.m00.c0)+(mt.m10.c0*mb.m00.c0)*(ml.m20.c0*mr.m00.c0)+(mt.m02.c0*mb.m00.c0)*(ml.m00.c0*mr.m10.c0)+(mt.m01.c0*mb.m00.c0)*(ml.m00.c0*mr.m20.c0)+(mt.m00.c0*mb.m02.c0)*(ml.m00.c0*mr.m01.c0)+(mt.m00.c0*mb.m01.c0)*(ml.m00.c0*mr.m02.c0)+(mt.m00.c0*mb.m20.c0)*(ml.m01.c0*mr.m00.c0)+(mt.m00.c0*mb.m10.c0)*(ml.m02.c0*mr.m00.c0)) -
     ((mt.m20.c0*mb.m00.c0)*(ml.m20.c0*mr.m00.c0)+(mt.m02.c0*mb.m00.c0)*(ml.m00.c0*mr.m20.c0)+(mt.m00.c0*mb.m02.c0)*(ml.m00.c0*mr.m02.c0)+(mt.m00.c0*mb.m20.c0)*(ml.m02.c0*mr.m00.c0)):=by
 rw [e9];simp only [Fin.sum_univ_four,mW,mX,mY,mZ,m7,m8,m9,na,ki,kj,dJ,m3,m4,m5,m6,nb,nc,nd,nf,sum_range_succ,range_zero,sum_empty,zero_add,iP,ks,kt,ku,kv,kw,kx,ky,kz,bh.getC,Nat.reduceAdd,Nat.reduceSub,Nat.sub_zero,Nat.le_refl,Nat.reduceLeDiff,↓reduceIte];ring
def bP (t dtp:ℕ):Option ℕ:=
 let bp:=t+dtp
 if bp≤ 4∨11≤ bp then none else some (bp-5)
def aW (t:bW):Prop:=∀ (i j:ℕ) (a0 a1:ℕ),(((t.get i).get j).getA a0 a1).NzValid
def bg (c:cg) (tbT tbB tbL tbR:bW) (ad:ℕ):ℤ:=if 6≤ c.cs00+ad then 0 else
 let rem:=5-c.cs00-ad
 let fp:=3-ad
 let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
 let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
 ∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ fp then
     match bP t0 c.dt0p,bP t1 c.dt1p,bP l0 c.dl0p,bP l1 c.dl1p with
     | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
           bF (aT.getA t0 t1) (aB.getA b1 b0) (aL.getA l0 l1) (aR.getA r1 r0)
             (rem-(t0+t1+l0+l1))
         else 0
     | _,_,_,_=>0
   else 0
def jn (aT aB:cn be) (dt0p dt1p t0 t1:ℕ):aK:=match bP t0 dt0p,bP t1 dt1p with
 | some b0,some b1=>if b0+b1≤ 5 then
       let mt:=aT.getA t0 t1;let mb:=aB.getA b1 b0
       if !mt.nz||!mb.nz then aK.zero else
       let t00:=mt.m00;let b00:=mb.m00
       ⟨t00.c0*b00.c0,t00.c1*b00.c0+t00.c0*b00.c1,mt.m10.c0*b00.c0,mt.m20.c0*b00.c0,mt.m01.c0*b00.c0,mt.m02.c0*b00.c0,t00.c0*mb.m01.c0,t00.c0*mb.m02.c0,t00.c0*mb.m10.c0,t00.c0*mb.m20.c0⟩
     else aK.zero
 | _,_=>aK.zero
def je (aL aR:cn be) (dl0p dl1p l0 l1:ℕ):aK:=match bP l0 dl0p,bP l1 dl1p with
 | some r0,some r1=>if r0+r1≤ 5 then
       let ml:=aL.getA l0 l1;let mr:=aR.getA r1 r0
       if !ml.nz||!mr.nz then aK.zero else
       let l00:=ml.m00;let r00:=mr.m00
       ⟨l00.c0*r00.c0,l00.c1*r00.c0+l00.c0*r00.c1,ml.m10.c0*r00.c0,ml.m20.c0*r00.c0,l00.c0*mr.m10.c0,l00.c0*mr.m20.c0,l00.c0*mr.m01.c0,l00.c0*mr.m02.c0,ml.m01.c0*r00.c0,ml.m02.c0*r00.c0⟩
     else aK.zero
 | _,_=>aK.zero
lemma cf (a:aK):aK.add a aK.zero=a:=by
 cases a;simp [aK.add,aK.zero]
lemma ib (aT aB:cn be) (dt0p dt1p u:ℕ) :
   dm aT aB dt0p dt1p u=dH (u+1) aK.zero (fun t0 acc=>aK.add acc (jn aT aB dt0p dt1p t0 (u-t0))):=by
 unfold dm
 congr 1;funext t0 acc
 unfold jn bP;simp only [bf,eH,dI,Bool.or_eq_true,Nat.ble_eq]
 by_cases h1:t0+dt0p≤ 4∨11≤ t0+dt0p
 . rw [if_pos (Or.inl (Or.inl h1)),if_pos h1];exact (cf acc).symm
 . by_cases h2:u-t0+dt1p≤ 4∨11≤ u-t0+dt1p
   . have es:(((t0+dt0p≤ 4∨11≤ t0+dt0p)∨u-t0+dt1p≤ 4)∨11≤ u-t0+dt1p):=by tauto
     rw [if_pos es,if_neg h1,if_pos h2];exact (cf acc).symm
   . have es:¬ (((t0+dt0p≤ 4∨11≤ t0+dt0p)∨u-t0+dt1p≤ 4)∨11≤ u-t0+dt1p):=by tauto
     rw [if_neg es,if_neg h1,if_neg h2];dsimp only
     by_cases h3:t0+dt0p-5+(u-t0+dt1p-5)≤ 5
     . rw [if_neg (by omega),if_pos h3]
       by_cases h4:(!(aT.getA t0 (u-t0)).nz||!(aB.getA (u-t0+dt1p-5) (t0+dt0p-5)).nz)=true
       . rw [if_pos (by simpa using h4),if_pos (by simpa using h4)];exact (cf acc).symm
       . rw [if_neg (by simpa using h4),if_neg (by simpa using h4)]
     . rw [if_pos (by omega),if_neg h3];exact (cf acc).symm
lemma ia (aL aR:cn be) (dl0p dl1p v:ℕ) :
   dl aL aR dl0p dl1p v=dH (v+1) aK.zero (fun l0 acc=>aK.add acc (je aL aR dl0p dl1p l0 (v-l0))):=by
 unfold dl
 congr 1;funext l0 acc
 unfold je bP;simp only [bf,eH,dI,Bool.or_eq_true,Nat.ble_eq]
 by_cases h1:l0+dl0p≤ 4∨11≤ l0+dl0p
 . rw [if_pos (Or.inl (Or.inl h1)),if_pos h1];exact (cf acc).symm
 . by_cases h2:v-l0+dl1p≤ 4∨11≤ v-l0+dl1p
   . have es:(((l0+dl0p≤ 4∨11≤ l0+dl0p)∨v-l0+dl1p≤ 4)∨11≤ v-l0+dl1p):=by tauto
     rw [if_pos es,if_neg h1,if_pos h2];exact (cf acc).symm
   . have es:¬ (((l0+dl0p≤ 4∨11≤ l0+dl0p)∨v-l0+dl1p≤ 4)∨11≤ v-l0+dl1p):=by tauto
     rw [if_neg es,if_neg h1,if_neg h2];dsimp only
     by_cases h3:l0+dl0p-5+(v-l0+dl1p-5)≤ 5
     . rw [if_neg (by omega),if_pos h3]
       by_cases h4:(!(aL.getA l0 (v-l0)).nz||!(aR.getA (v-l0+dl1p-5) (l0+dl0p-5)).nz)=true
       . rw [if_pos (by simpa using h4),if_pos (by simpa using h4)];exact (cf acc).symm
       . rw [if_neg (by simpa using h4),if_neg (by simpa using h4)]
     . rw [if_pos (by omega),if_neg h3];exact (cf acc).symm
lemma iQ (aT aB aL aR:cn be) (dt0p dt1p dl0p dl1p u v:ℕ)
   (hT:∀ x y,(aT.getA x y).NzValid) (hB:∀ x y,(aB.getA x y).NzValid)
   (hL:∀ x y,(aL.getA x y).NzValid) (hR:∀ x y,(aR.getA x y).NzValid) :
   (((dm aT aB dt0p dt1p u).s00*(dl aL aR dl0p dl1p v).s00:ℕ):ℤ)=∑ t0∈range (u+1),∑ l0∈range (v+1),match bP t0 dt0p,bP (u-t0) dt1p,bP l0 dl0p,bP (v-l0) dl1p with
       | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
             bF (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 0
           else 0
       | _,_,_,_=>0:=by
 rw [ib,ia];have htb:=(gp (u+1) aK.zero (fun t0=>jn aT aB dt0p dt1p t0 (u-t0))).1;have hlr:=(gp (v+1) aK.zero (fun l0=>je aL aR dl0p dl1p l0 (v-l0))).1;rw [htb,hlr];simp only [aK.zero,Nat.zero_add,Nat.cast_mul,Nat.cast_sum];rw [sum_mul];refine sum_congr rfl fun t0 _=>?_;rw [mul_sum];refine sum_congr rfl fun l0 _=>?_;unfold jn je
 cases bP t0 dt0p <;> cases bP (u-t0) dt1p <;> cases bP l0 dl0p <;> cases bP (v-l0) dl1p
 all_goals try (simp [aK.zero])
 rename_i b0 b1 r0 r1
 by_cases hbr:b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos hbr.1,if_pos hbr.2,if_pos hbr]
   by_cases hnz:((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false)∨((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false)
   . have j3:bF (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 0=0:=by
       apply eg (by omega) (hT _ _) (hB _ _) (hL _ _) (hR _ _)
       tauto
     rw [j3];rcases hnz with h1 | h2
     . rw [if_pos h1];simp
     . rw [if_pos h2];simp
   . have h1:¬ ((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false):=fun h=>hnz (Or.inl h)
     have h2:¬ ((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false):=fun h=>hnz (Or.inr h);rw [if_neg h1,if_neg h2];simp only [kD,Nat.cast_mul];ring
 . rw [if_neg hbr];by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5
   . exact absurd ⟨h1,h2⟩ hbr
   . simp [h1,h2]
   . simp [h1,h2]
   . simp [h1,h2]
lemma iR (aT aB aL aR:cn be) (dt0p dt1p dl0p dl1p u v:ℕ)
   (hT:∀ x y,(aT.getA x y).NzValid) (hB:∀ x y,(aB.getA x y).NzValid)
   (hL:∀ x y,(aL.getA x y).NzValid) (hR:∀ x y,(aR.getA x y).NzValid) :
   let d:=cy (dm aT aB dt0p dt1p u) (dl aL aR dl0p dl1p v)
   (d.1:ℤ)-d.2=∑ t0∈range (u+1),∑ l0∈range (v+1),match bP t0 dt0p,bP (u-t0) dt1p,bP l0 dl0p,bP (v-l0) dl1p with
       | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
             bF (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 1
           else 0
       | _,_,_,_=>0:=by
 dsimp only;rw [ib,ia];have htb:=gp (u+1) aK.zero (fun t0=>jn aT aB dt0p dt1p t0 (u-t0));have hlr:=gp (v+1) aK.zero (fun l0=>je aL aR dl0p dl1p l0 (v-l0));rcases htb with ⟨ht0,ht1,hti1,hti2,htj1,htj2,htk1,htk2,htl1,htl2⟩;rcases hlr with ⟨hl0,hl1,hli1,hli2,hlj1,hlj2,hlk1,hlk2,hll1,hll2⟩;unfold cy;dsimp only;rw [ht0,ht1,hti1,hti2,htj1,htj2,htk1,htk2,htl1,htl2,hl0,hl1,hli1,hli2,hlj1,hlj2,hlk1,hlk2,hll1,hll2];simp only [aK.zero,Nat.zero_add,bf,dI,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
 have nZ:∀ (F G:ℕ->ℤ),(∑ t0∈range (u+1),F t0)*(∑ l0∈range (v+1),G l0)=∑ t0∈range (u+1),∑ l0∈range (v+1),F t0*G l0:=by
   intro F G;rw [sum_mul];refine sum_congr rfl fun t0 _=>mul_sum ..
 simp only [nZ,← sum_add_distrib,← sum_sub_distrib];refine sum_congr rfl fun t0 _=>sum_congr rfl fun l0 _=>?_;unfold jn je
 cases bP t0 dt0p <;> cases bP (u-t0) dt1p <;> cases bP l0 dl0p <;> cases bP (v-l0) dl1p
 all_goals try (simp [aK.zero])
 rename_i b0 b1 r0 r1
 by_cases hbr:b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos hbr.1,if_pos hbr.2,if_pos hbr]
   by_cases hnz:((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false)∨((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false)
   . have j3:bF (aT.getA t0 (u-t0)) (aB.getA b1 b0) (aL.getA l0 (v-l0)) (aR.getA r1 r0) 1=0:=by
       apply eg (by omega) (hT _ _) (hB _ _) (hL _ _) (hR _ _)
       tauto
     rw [j3];rcases hnz with h1 | h2
     . rw [if_pos h1];simp
     . rw [if_pos h2];simp
   . have h1:¬ ((aT.getA t0 (u-t0)).nz=false∨(aB.getA b1 b0).nz=false):=fun h=>hnz (Or.inl h)
     have h2:¬ ((aL.getA l0 (v-l0)).nz=false∨(aR.getA r1 r0).nz=false):=fun h=>hnz (Or.inr h);rw [if_neg h1,if_neg h2];simp only [kE,Nat.cast_add,Nat.cast_mul];try ring
 . rw [if_neg hbr];by_cases h1:b0+b1≤ 5 <;> by_cases h2:r0+r1≤ 5
   . exact absurd ⟨h1,h2⟩ hbr
   . simp [h1,h2]
   . simp [h1,h2]
   . simp [h1,h2]
lemma iX (rem:ℕ) (f:ℕ->ℕ->ℕ->ℕ->ℤ) :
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
 have nT:(∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),∑ u∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)=∑ u∈range (rem+1),∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0:=by
   trans (∑ t0∈range (rem+1),∑ u∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
   . refine sum_congr rfl fun t0 _=>?_
     trans (∑ t1∈range (rem+1),∑ u∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
     . refine sum_congr rfl fun t1 _=>?_
       trans (∑ l0∈range (rem+1),∑ u∈range (rem+1),∑ l1∈range (rem+1),if t0+t1=u∧l0+l1=rem-u then f t0 t1 l0 l1 else 0)
       . refine sum_congr rfl fun l0 _=>sum_comm
       . exact sum_comm
     . exact sum_comm
   . exact sum_comm
 rw [nT];refine sum_congr rfl fun u hu=>?_;simp only [mem_range] at hu;rw [← sum_subset (range_mono (show u+1≤ rem+1 by omega))]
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
lemma kT (hi:ℕ) (f:ℕ->ℕ->ℕ->ℕ->ℤ) :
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
def bA (c:cg) (tbT tbB tbL tbR:bW) (t0 t1 l0 l1 tc:ℕ):ℤ:=match bP t0 c.dt0p,bP t1 c.dt1p,bP l0 c.dl0p,bP l1 c.dl1p with
 | some b0,some b1,some r0,some r1=>if b0+b1≤ 5∧r0+r1≤ 5 then
       bF (((tbT.get c.brTL).get c.brTR).getA t0 t1)
         (((tbB.get c.brBL).get c.brBR).getA b1 b0)
         (((tbL.get c.brLT).get c.brLB).getA l0 l1)
         (((tbR.get c.brRT).get c.brRB).getA r1 r0) tc
     else 0
 | _,_,_,_=>0
lemma iE (c:cg) (tbT tbB tbL tbR:bW) (ad:ℕ)
   (hcs:c.cs00+ad≤ 5) (hcE:ad≤ 3)
   (hT:aW tbT) (hB:aW tbB)
   (hL:aW tbL) (hR:aW tbR) :
   let rem:=5-c.cs00-ad
   let fp:=3-ad
   let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
   let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
   bg c tbT tbB tbL tbR ad=(∑ u∈range (rem+1),(((dm aT aB c.dt0p c.dt1p u).s00*(dl aL aR c.dl0p c.dl1p (rem-u)).s00:ℕ):ℤ))+(if 1≤ rem∧1≤ fp then
       ∑ u∈range rem,
         let d:=cy (dm aT aB c.dt0p c.dt1p u) (dl aL aR c.dl0p c.dl1p (rem-1 - u))
         (d.1:ℤ)-d.2
      else 0)+(if 2≤ rem∧2≤ fp then
       let hi:=rem-2
       ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
         let tc:=rem-t0-t1-l0-l1
         if tc≤ fp then bA c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
      else 0):=by
 dsimp only;unfold bg;rw [if_neg (by omega)];dsimp only
 set rem:=5-c.cs00-ad
 set fp:=3-ad
 set aT:=(tbT.get c.brTL).get c.brTR
 set aB:=(tbB.get c.brBL).get c.brBR
 set aL:=(tbL.get c.brLT).get c.brLB
 set aR:=(tbR.get c.brRT).get c.brRB
 have h0:(∑ u∈range (rem+1),(((dm aT aB c.dt0p c.dt1p u).s00*(dl aL aR c.dl0p c.dl1p (rem-u)).s00:ℕ):ℤ))=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1=rem then bA c tbT tbB tbL tbR t0 t1 l0 l1 0 else 0:=by
   rw [iX rem (fun t0 t1 l0 l1=>bA c tbT tbB tbL tbR t0 t1 l0 l1 0)];refine sum_congr rfl fun u _=>?_;exact iQ aT aB aL aR c.dt0p c.dt1p c.dl0p c.dl1p u (rem-u)
     (hT _ _) (hB _ _) (hL _ _) (hR _ _)
 have h1:(if 1≤ rem∧1≤ fp then
     ∑ u∈range rem,
       let d:=cy (dm aT aB c.dt0p c.dt1p u) (dl aL aR c.dl0p c.dl1p (rem-1 - u))
       (d.1:ℤ)-d.2
     else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1+1=rem∧1≤ fp then
         bA c tbT tbB tbL tbR t0 t1 l0 l1 1 else 0:=by
   by_cases h1c:1≤ rem∧1≤ fp
   . rw [if_pos h1c]
     have hr:rem=(rem-1)+1:=by omega
     have kg:(∑ u∈range ((rem-1)+1),
         let d:=cy (dm aT aB c.dt0p c.dt1p u) (dl aL aR c.dl0p c.dl1p (rem-1 - u))
         (d.1:ℤ)-d.2)=∑ t0∈range ((rem-1)+1),∑ t1∈range ((rem-1)+1),∑ l0∈range ((rem-1)+1),∑ l1∈range ((rem-1)+1),if t0+t1+l0+l1=rem-1 then bA c tbT tbB tbL tbR t0 t1 l0 l1 1 else 0:=by
       rw [iX (rem-1) (fun t0 t1 l0 l1=>bA c tbT tbB tbL tbR t0 t1 l0 l1 1)];refine sum_congr rfl fun u _=>?_;exact iR aT aB aL aR c.dt0p c.dt1p c.dl0p c.dl1p u (rem-1 - u)
         (hT _ _) (hB _ _) (hL _ _) (hR _ _)
     rw [← hr] at kg;rw [kg];symm;rw [← sum_subset (range_mono (show rem≤ rem+1 by omega))]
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
 have h2:(if 2≤ rem∧2≤ fp then
     let hi:=rem-2
     ∑ t0∈range (hi+1),∑ t1∈range (hi-t0+1),∑ l0∈range (hi-t0-t1+1),∑ l1∈range (hi-t0-t1-l0+1),
       let tc:=rem-t0-t1-l0-l1
       if tc≤ fp then bA c tbT tbB tbL tbR t0 t1 l0 l1 tc else 0
     else 0)=∑ t0∈range (rem+1),∑ t1∈range (rem+1),∑ l0∈range (rem+1),∑ l1∈range (rem+1),if t0+t1+l0+l1+2≤ rem∧rem-(t0+t1+l0+l1)≤ fp then
         bA c tbT tbB tbL tbR t0 t1 l0 l1 (rem-(t0+t1+l0+l1)) else 0:=by
   by_cases h2c:2≤ rem∧2≤ fp
   . rw [if_pos h2c]
     dsimp only;have ma:=kT (rem-2) (fun t0 t1 l0 l1=>if rem-t0-t1-l0-l1≤ fp then
         bA c tbT tbB tbL tbR t0 t1 l0 l1 (rem-t0-t1-l0-l1) else 0)
     have hr2:rem-2+3=rem+1:=by omega
     rw [hr2] at ma;rw [ma];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_;have nx:rem-t0-t1-l0-l1=rem-(t0+t1+l0+l1):=by omega
     rw [nx];split_ifs <;> first | rfl | omega
   . rw [if_neg h2c];symm
     refine sum_eq_zero fun t0 _=>sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 rw [h0,h1,h2];simp only [← sum_add_distrib];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>?_;change (if t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ fp then
     bA c tbT tbB tbL tbR t0 t1 l0 l1 (rem-(t0+t1+l0+l1)) else 0)=_
 by_cases hle:t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ fp
 . rw [if_pos hle]
   rcases (show t0+t1+l0+l1=rem∨t0+t1+l0+l1+1=rem∨t0+t1+l0+l1+2≤ rem by omega) with
     heq | l7 | h2le
   . have htc:rem-(t0+t1+l0+l1)=0:=by omega
     rw [htc,if_pos heq,if_neg (by omega),if_neg (by omega)];ring
   . have htc:rem-(t0+t1+l0+l1)=1:=by omega
     rw [htc,if_neg (by omega),if_pos ⟨l7,by omega⟩,if_neg (by omega)];ring
   . rw [if_neg (by omega),if_neg (by omega),if_pos ⟨h2le,hle.2⟩];ring
 . rw [if_neg hle,if_neg (by omega),if_neg (by omega),if_neg (by omega)];ring
lemma hU (cs:List cg) (tbT tbB tbL tbR:bW)
   (hcs:∀ c∈cs,c.cs00≤ 3)
   (hT:aW tbT) (hB:aW tbB)
   (hL:aW tbL) (hR:aW tbR) :
   dF cs tbT tbB tbL tbR=(cs.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bg c tbT tbB tbL tbR 2).sum:=by
 unfold dF;dsimp only;simp only [Int.ofNat_eq_natCast];rw [g2 cs (0,0) _ (fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bg c tbT tbB tbL tbR 2)]
 . simp
 intro acc c hc;have hc3:c.cs00≤ 3:=hcs c hc;have hce:=iE c tbT tbB tbL tbR 2 (by omega) (by omega) hT hB hL hR;dsimp only at hce;have mQ:5-c.cs00-2=3-c.cs00:=by omega
 rw [mQ] at hce;have mS:∀ pn,(match Nat.sub 3 c.cs00 with
     | 0=>(Nat.mul (dm ((tbT.get c.brTL).get c.brTR) ((tbB.get c.brBL).get c.brBR) c.dt0p c.dt1p 0).s00
             (dl ((tbL.get c.brLT).get c.brLB) ((tbR.get c.brRT).get c.brRB) c.dl0p c.dl1p 0).s00,0)
     | 1=>let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
            let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
            let tb0:=dm aT aB c.dt0p c.dt1p 0;let lr0:=dl aL aR c.dl0p c.dl1p 0
            let tb1:=dm aT aB c.dt0p c.dt1p 1;let lr1:=dl aL aR c.dl0p c.dl1p 1
            let p0:=Nat.add (Nat.mul tb0.s00 lr1.s00) (Nat.mul tb1.s00 lr0.s00)
            let d0:=cy tb0 lr0;(Nat.add p0 d0.1,d0.2)
     | 2=>let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
            let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
            let tb0:=dm aT aB c.dt0p c.dt1p 0;let lr0:=dl aL aR c.dl0p c.dl1p 0
            let tb1:=dm aT aB c.dt0p c.dt1p 1;let tb2:=dm aT aB c.dt0p c.dt1p 2
            let lr1:=dl aL aR c.dl0p c.dl1p 1;let lr2:=dl aL aR c.dl0p c.dl1p 2
            let p0:=Nat.add (Nat.add (Nat.mul tb0.s00 lr2.s00) (Nat.mul tb1.s00 lr1.s00)) (Nat.mul tb2.s00 lr0.s00)
            let d0:=cy tb0 lr1;let d1:=cy tb1 lr0
            (Nat.add (Nat.add p0 d0.1) d1.1,Nat.add d0.2 d1.2)
     | _=>let aT:=(tbT.get c.brTL).get c.brTR;let aB:=(tbB.get c.brBL).get c.brBR
            let aL:=(tbL.get c.brLT).get c.brLB;let aR:=(tbR.get c.brRT).get c.brRB
            let tb0:=dm aT aB c.dt0p c.dt1p 0;let lr0:=dl aL aR c.dl0p c.dl1p 0
            let tb1:=dm aT aB c.dt0p c.dt1p 1;let tb2:=dm aT aB c.dt0p c.dt1p 2
            let tb3:=dm aT aB c.dt0p c.dt1p 3;let lr1:=dl aL aR c.dl0p c.dl1p 1
            let lr2:=dl aL aR c.dl0p c.dl1p 2;let lr3:=dl aL aR c.dl0p c.dl1p 3
            let p0:=Nat.add (Nat.add (Nat.mul tb0.s00 lr3.s00) (Nat.mul tb1.s00 lr2.s00))
              (Nat.add (Nat.mul tb2.s00 lr1.s00) (Nat.mul tb3.s00 lr0.s00))
            let d0:=cy tb0 lr2;let d1:=cy tb1 lr1;let d2:=cy tb2 lr0
            (Nat.add (Nat.add (Nat.add p0 d0.1) d1.1) d2.1,Nat.add (Nat.add d0.2 d1.2) d2.2))=pn->(pn.1:ℤ)-pn.2=bg c tbT tbB tbL tbR 2:=by
   intro pn hpn;subst hpn;rw [hce];rw [show Nat.sub 3 c.cs00=3-c.cs00 from rfl]
   generalize hrm_eq:3-c.cs00=rm
   have hrm:rm≤ 3:=by omega
   interval_cases rm <;>
     simp [sum_range_succ] <;> ring
 set pn:=(match Nat.sub 3 c.cs00 with
     | 0=>_ | 1=>_ | 2=>_ | _=>_)
 have nn:(pn.1:ℤ)-pn.2=bg c tbT tbB tbL tbR 2:=mS pn rfl
 have hmul_sub:(c.mult:ℤ)*(pn.1:ℤ)-(c.mult:ℤ)*(pn.2:ℤ)=(c.mult:ℤ)*bg c tbT tbB tbL tbR 2:=by
   rw [← mul_sub,nn]
 cases c.pos
 . simp only [Bool.false_eq_true,↓reduceIte,bf,dI,Nat.cast_add,Nat.cast_mul];linarith
 . simp only [↓reduceIte,bf,dI,Nat.cast_add,Nat.cast_mul];linarith
lemma ew (cs:List cg) (tbT tbB tbL tbR:bW) (ad:ℕ)
   (hlim:ad≤ 5) :
   ((cs.filter fun c=>Nat.ble c.cs00 (5-ad)).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bg c tbT tbB tbL tbR ad).sum=(cs.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bg c tbT tbB tbL tbR ad).sum:=by
 induction cs with
 | nil=>simp
 | cons c cs ih=>
     simp only [List.filter_cons]
     by_cases h:c.cs00≤ 5-ad
     . simp only [Nat.ble_eq.mpr h,↓reduceIte,List.map_cons,List.sum_cons,ih]
     . have hbf:Nat.ble c.cs00 (5-ad)=false:=by
         rw [Bool.eq_false_iff];intro hb;exact h (Nat.ble_eq.mp hb)
       have hz:bg c tbT tbB tbL tbR ad=0:=by unfold bg;rw [if_pos (by omega)]
       simp only [hbf,Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons,ih,hz,mul_zero,zero_add]
def ca (t:bW):Prop:=∀ (i j:ℕ),i< 7->j< 7->∀ (a0 a1:ℕ) (r c:Fin 3),(((t.get i).get j).getA a0 a1).getM r c=(((t.get j).get i).getA a0 a1).getM c r
lemma cH {a b:bh} (h:a.beq b=true):a=b:=by
 rcases a with ⟨a0,a1,a2,a3⟩;rcases b with ⟨b0,b1,b2,b3⟩;unfold bh.beq at h;simp only [Bool.and_eq_true,Nat.beq_eq] at h;rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩;rfl
lemma jh {a b:be} (h:a.beqTrans b=true) (r c:Fin 3) :
   a.getM r c=b.getM c r:=by
 unfold be.beqTrans at h;simp only [Bool.and_eq_true] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,kM⟩,eA⟩,es⟩,h20⟩,j8⟩,jw⟩
 fin_cases r <;> fin_cases c <;> simp only [be.getM]
 . exact cH h00
 . exact cH h01
 . exact cH h02
 . exact cH kM
 . exact cH eA
 . exact cH es
 . exact cH h20
 . exact cH j8
 . exact cH jw
lemma ko {α β:Type} (P:α->β->Prop) (a:cn α) (b:cn β)
   (h0:P a.x0 b.x0) (h1:P a.x1 b.x1) (h2:P a.x2 b.x2) (h3:P a.x3 b.x3)
   (h4:P a.x4 b.x4) (h5:P a.x5 b.x5) (h6:P a.x6 b.x6) (h7:P a.x7 b.x7)
   (h8:P a.x8 b.x8) (h9:P a.x9 b.x9) (kM:P a.x10 b.x10) (eA:P a.x11 b.x11)
   (es:P a.x12 b.x12) (h13:P a.x13 b.x13) (h14:P a.x14 b.x14) (h15:P a.x15 b.x15)
   (h16:P a.x16 b.x16) (h17:P a.x17 b.x17) (h18:P a.x18 b.x18) (h19:P a.x19 b.x19)
   (h20:P a.x20 b.x20) (a0 a1:ℕ):P (a.getA a0 a1) (b.getA a0 a1):=by
 unfold cn.getA;rcases a0 with _ | _ | _ | _ | _ | _ | a0 <;> rcases a1 with _ | _ | _ | _ | _ | _ | a1 <;> assumption
lemma i9 {α:Type} (P:α->α->Prop) (ot:∀ x y,P x y->P y x) (t:gH (gH α))
   (h00:P t.x0.x0 t.x0.x0) (h01:P t.x0.x1 t.x1.x0) (h02:P t.x0.x2 t.x2.x0) (h03:P t.x0.x3 t.x3.x0)
   (h04:P t.x0.x4 t.x4.x0) (h05:P t.x0.x5 t.x5.x0) (h06:P t.x0.x6 t.x6.x0)
   (eA:P t.x1.x1 t.x1.x1) (es:P t.x1.x2 t.x2.x1) (h13:P t.x1.x3 t.x3.x1) (h14:P t.x1.x4 t.x4.x1)
   (h15:P t.x1.x5 t.x5.x1) (h16:P t.x1.x6 t.x6.x1)
   (jw:P t.x2.x2 t.x2.x2) (gY:P t.x2.x3 t.x3.x2) (h24:P t.x2.x4 t.x4.x2) (h25:P t.x2.x5 t.x5.x2)
   (h26:P t.x2.x6 t.x6.x2)
   (ng:P t.x3.x3 t.x3.x3) (h34:P t.x3.x4 t.x4.x3) (h35:P t.x3.x5 t.x5.x3) (h36:P t.x3.x6 t.x6.x3)
   (h44:P t.x4.x4 t.x4.x4) (h45:P t.x4.x5 t.x5.x4) (h46:P t.x4.x6 t.x6.x4)
   (h55:P t.x5.x5 t.x5.x5) (h56:P t.x5.x6 t.x6.x5) (h66:P t.x6.x6 t.x6.x6)
   {i j:ℕ} (hi:i< 7) (hj:j< 7):P ((t.get i).get j) ((t.get j).get i):=by
 interval_cases i <;> interval_cases j <;> simp only [gH.get]
 all_goals first | assumption | exact ot _ _ ‹_›
lemma ao {a b:cn be} (h:a.beqTransMat3 b=true) (a0 a1:ℕ) (r c:Fin 3) :
   (a.getA a0 a1).getM r c=(b.getA a0 a1).getM c r:=by
 unfold cn.beqTransMat3 at h;simp only [Bool.and_eq_true] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,kM⟩,eA⟩,es⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩;exact jh (ko (fun x y=>x.beqTrans y=true) a b
   h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 kM eA es h13 h14 h15 h16 h17 h18 h19 h20 a0 a1) r c
lemma et {t:bW} (h:cC t=true):ca t:=by
 unfold cC at h;simp only [Bool.and_eq_true,gH.get] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h03⟩,h04⟩,h05⟩,h06⟩,eA⟩,es⟩,h13⟩,h14⟩,h15⟩,h16⟩,jw⟩,gY⟩,h24⟩,h25⟩,h26⟩,ng⟩,h34⟩,h35⟩,h36⟩,h44⟩,h45⟩,h46⟩,h55⟩,h56⟩,h66⟩;intro i j hi hj a0 a1 r c;exact i9 (fun A B=>∀ a0 a1 r c,(A.getA a0 a1).getM r c=(B.getA a0 a1).getM c r)
   (fun _ _ hab a0 a1 r c=>(hab a0 a1 c r).symm) t
   (ao h00) (ao h01) (ao h02)
   (ao h03) (ao h04) (ao h05)
   (ao h06) (ao eA) (ao es)
   (ao h13) (ao h14) (ao h15)
   (ao h16) (ao jw) (ao gY)
   (ao h24) (ao h25) (ao h26)
   (ao ng) (ao h34) (ao h35)
   (ao h36) (ao h44) (ao h45)
   (ao h46) (ao h55) (ao h56)
   (ao h66) hi hj a0 a1 r c
lemma jo (mt mt' mb mb' ml mr:be) (tc:ℕ)
   (hmt:∀ r c,mt'.getM r c=mt.getM c r)
   (hmb:∀ r c,mb'.getM r c=mb.getM c r) :
   bF mt' mb' mr ml tc=bF mt mb ml mr tc:=by
 unfold bF;rw [sum_comm];refine sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>?_;rw [sum_comm];refine sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>?_;have oI:cX i1*cX i0*cX i3*cX i2=cX i0*cX i1*cX i2*cX i3:=by ring
 rw [oI];congr 1;refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>?_;rw [sum_comm];refine sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;rw [hmt,hmb];have fc:(bC i1+bC i0+bC i3+bC i2+eT+eB+eR+eL=tc)↔(bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc):=by omega
 by_cases hc:bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc
 . rw [if_pos (fc.mpr hc),if_pos hc];ring
 . rw [if_neg (fun h=>hc (fc.mp h)),if_neg hc]
lemma dM (t d r:ℕ) :
   bP t d=some r↔r< 6∧t+d=r+5:=by
 unfold bP;dsimp only;split_ifs with h
 . constructor
   . intro h1;cases h1
   . intro ⟨hr,heq⟩;omega
 . constructor
   . intro h1;injection h1 with h2;omega
   . intro ⟨hr,heq⟩;congr 1;omega
lemma gy (c:cg) (tbT tbB tbL tbR:bW) (ad:ℕ) :
   bg c tbT tbB tbL tbR ad=∑ t0∈range 6,∑ t1∈range 6,∑ l0∈range 6,∑ l1∈range 6,if t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad then
         bA c tbT tbB tbL tbR t0 t1 l0 l1 (5-(t0+t1+l0+l1+c.cs00+ad))
       else 0:=by
 unfold bg
 by_cases h6:6≤ c.cs00+ad
 . rw [if_pos h6];symm
   refine sum_eq_zero fun t0 _=>sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
 . rw [if_neg h6];dsimp only
   set rem:=5-c.cs00-ad
   symm;rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
   . refine sum_congr rfl fun t0 _=>?_
     rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
     . refine sum_congr rfl fun t1 _=>?_
       rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
       . refine sum_congr rfl fun l0 _=>?_
         rw [← sum_subset (range_mono (show rem+1≤ 6 by omega))]
         . refine sum_congr rfl fun l1 _=>?_
           have fc:(t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad)↔(t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-ad):=by omega
           have kg:5-(t0+t1+l0+l1+c.cs00+ad)=rem-(t0+t1+l0+l1):=by omega
           by_cases hc:t0+t1+l0+l1≤ rem∧rem-(t0+t1+l0+l1)≤ 3-ad
           . rw [if_pos (fc.mpr hc),if_pos hc,kg];rfl
           . rw [if_neg (mt fc.mp hc),if_neg hc]
         . intro l1 _ hl1;simp only [mem_range] at hl1;rw [if_neg (by omega)]
       . intro l0 _ hl0;simp only [mem_range] at hl0
         refine sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
     . intro t1 _ ht1;simp only [mem_range] at ht1
       refine sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
   . intro t0 _ ht0;simp only [mem_range] at ht0
     refine sum_eq_zero fun t1 _=>sum_eq_zero fun l0 _=>sum_eq_zero fun l1 _=>by rw [if_neg (by omega)]
lemma d4 (c:cg) (tbT tbB tbL tbR:bW) (ad:ℕ) :
   bg c tbT tbB tbL tbR ad=∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
         bF (((tbT.get c.brTL).get c.brTR).getA t0 t1)
           (((tbB.get c.brBL).get c.brBR).getA b1 b0)
           (((tbL.get c.brLT).get c.brLB).getA l0 l1)
           (((tbR.get c.brRT).get c.brRB).getA r1 r0)
           (5-(t0+t1+l0+l1+c.cs00+ad))
       else 0:=by
 rw [gy];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>?_;have lM:∀ l0 l1,(if t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad then
       bA c tbT tbB tbL tbR t0 t1 l0 l1 (5-(t0+t1+l0+l1+c.cs00+ad))
      else 0)=∑ b0∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
         bF (((tbT.get c.brTL).get c.brTR).getA t0 t1)
           (((tbB.get c.brBL).get c.brBR).getA b1 b0)
           (((tbL.get c.brLT).get c.brLB).getA l0 l1)
           (((tbR.get c.brRT).get c.brRB).getA r1 r0)
           (5-(t0+t1+l0+l1+c.cs00+ad))
       else 0:=by
   intro l0 l1;unfold bA
   cases hb0:bP t0 c.dt0p with
   | none=>
       have hno:∀ b0< 6,t0+c.dt0p≠b0+5:=fun b0 hb0' heq=>by
         have:=(dM t0 c.dt0p b0).mpr ⟨hb0',heq⟩;rw [hb0] at this;cases this
       simp only [ite_self];symm;refine sum_eq_zero fun b0 hb0'=>sum_eq_zero fun b1 _=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno b0 (mem_range.mp hb0') h.2.2.1)]
   | some b0=>
       have ⟨hb0lt,hb0eq⟩:=(dM t0 c.dt0p b0).mp hb0;symm;rw [sum_eq_single b0]
       . cases hb1:bP t1 c.dt1p with
         | none=>
             have hno:∀ b1< 6,t1+c.dt1p≠b1+5:=fun b1 hb1' heq=>by
               have:=(dM t1 c.dt1p b1).mpr ⟨hb1',heq⟩;rw [hb1] at this;cases this
             simp only [ite_self];refine sum_eq_zero fun b1 hb1'=>sum_eq_zero fun r0 _=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno b1 (mem_range.mp hb1') h.2.2.2.1)]
         | some b1=>
             have ⟨hb1lt,hb1eq⟩:=(dM t1 c.dt1p b1).mp hb1;rw [sum_eq_single b1]
             . cases hr0:bP l0 c.dl0p with
               | none=>
                   have hno:∀ r0< 6,l0+c.dl0p≠r0+5:=fun r0 hr0' heq=>by
                     have:=(dM l0 c.dl0p r0).mpr ⟨hr0',heq⟩;rw [hr0] at this;cases this
                   simp only [ite_self];refine sum_eq_zero fun r0 hr0'=>sum_eq_zero fun r1 _=>?_;rw [if_neg (by intro h;exact hno r0 (mem_range.mp hr0') h.2.2.2.2.1)]
               | some r0=>
                   have ⟨hr0lt,hr0eq⟩:=(dM l0 c.dl0p r0).mp hr0;rw [sum_eq_single r0]
                   . cases hr1:bP l1 c.dl1p with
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
 simp_rw [lM]
 let G:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℤ:=fun b0 b1 l0 l1 r0 r1=>if t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
     bF (((tbT.get c.brTL).get c.brTR).getA t0 t1)
       (((tbB.get c.brBL).get c.brBR).getA b1 b0)
       (((tbL.get c.brLT).get c.brLB).getA l0 l1)
       (((tbR.get c.brRT).get c.brRB).getA r1 r0)
       (5-(t0+t1+l0+l1+c.cs00+ad))
   else 0
 change (∑ l0∈range 6,∑ l1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)=∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1;trans (∑ l0∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)
 . refine sum_congr rfl fun l0 _=>?_
   trans (∑ b0∈range 6,∑ l1∈range 6,∑ b1∈range 6,∑ r0∈range 6,∑ r1∈range 6,G b0 b1 l0 l1 r0 r1)
   . exact sum_comm
   . refine sum_congr rfl fun b0 _=>sum_comm
 . rw [sum_comm]
   refine sum_congr rfl fun b0 _=>sum_comm
lemma gz (c c':cg) (tbT tbB tbL tbR:bW) (ad:ℕ)
   (hT:ca tbT) (hB:ca tbB)
   (op:c.brTL< 7∧c.brTR< 7) (od:c.brBL< 7∧c.brBR< 7)
   (hbr:c'.brTL=c.brTR∧c'.brTR=c.brTL∧c'.brBL=c.brBR∧c'.brBR=c.brBL∧c'.brLT=c.brRT∧c'.brLB=c.brRB∧c'.brRT=c.brLT∧c'.brRB=c.brLB)
   (hdt:c'.dt0p=c.dt0p∧c'.dt1p=c.dt1p)
   (hdl:c.dl0p+c'.dl1p=10∧c.dl1p+c'.dl0p=10)
   (hcs:c'.cs00+c.dl0p+c.dl1p=c.cs00+10) :
   bg c' tbT tbB tbL tbR ad=bg c tbT tbB tbR tbL ad:=by
 rw [d4,d4];refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>?_
 have nj:∀ (g:ℕ->ℕ->ℕ->ℕ->ℤ),(∑ a∈range 6,∑ b∈range 6,∑ c∈range 6,∑ d∈range 6,g a b c d)=∑ d∈range 6,∑ c∈range 6,∑ b∈range 6,∑ a∈range 6,g a b c d:=by
   intro g;trans (∑ a∈range 6,∑ b∈range 6,∑ d∈range 6,∑ c∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_comm
   trans (∑ a∈range 6,∑ d∈range 6,∑ b∈range 6,∑ c∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   rw [sum_comm];refine sum_congr rfl fun d _=>?_;trans (∑ a∈range 6,∑ c∈range 6,∑ b∈range 6,g a b c d)
   . refine sum_congr rfl fun a _=>sum_comm
   . rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
 rw [nj];refine sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;rcases hbr with ⟨hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩;rw [hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB,hdt.1,hdt.2];have hcond':(t0+t1+r1+r0+c'.cs00+ad≤ 5∧5-(t0+t1+r1+r0+c'.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧r1+c'.dl0p=l1+5∧r0+c'.dl1p=l0+5∧b0+b1≤ 5∧l1+l0≤ 5)↔(t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5):=by omega
 by_cases hc:t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
 . rw [if_pos (hcond'.mpr hc),if_pos hc]
   have htc:5-(t0+t1+r1+r0+c'.cs00+ad)=5-(t0+t1+l0+l1+c.cs00+ad):=by omega
   rw [htc];exact jo _ _ _ _ _ _ _
     (fun r c0=>hT c.brTR c.brTL op.2 op.1 t0 t1 r c0)
     (fun r c0=>hB c.brBR c.brBL od.2 od.1 b1 b0 r c0)
 . rw [if_neg (mt hcond'.mp hc),if_neg hc]
def fL (f:ℕ->ℕ->ℕ):ℕ:=f 0 0+2*f 0 1+4*f 0 2+8*f 0 3+16*f 1 0+32*f 1 1+64*f 1 2+128*f 1 3+256*f 2 0+512*f 2 1+1024*f 2 2+2048*f 2 3+4096*f 3 0+8192*f 3 1+16384*f 3 2+32768*f 3 3
def en (m:ℕ):ℕ:=fL fun r c=>ab m r (3-c)
lemma dp (m r c:ℕ):ab m r c≤ 1:=by
 unfold ab lX;exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
lemma hO {f:ℕ->ℕ->ℕ} (hf:∀ r< 4,∀ c< 4,f r c≤ 1)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   ab (fL f) r c=f r c:=by
 unfold ab lX fL;have h00:=hf 0 (by omega) 0 (by omega);have h01:=hf 0 (by omega) 1 (by omega);have h02:=hf 0 (by omega) 2 (by omega);have h03:=hf 0 (by omega) 3 (by omega);have kM:=hf 1 (by omega) 0 (by omega);have eA:=hf 1 (by omega) 1 (by omega);have es:=hf 1 (by omega) 2 (by omega);have h13:=hf 1 (by omega) 3 (by omega);have h20:=hf 2 (by omega) 0 (by omega);have j8:=hf 2 (by omega) 1 (by omega);have jw:=hf 2 (by omega) 2 (by omega);have gY:=hf 2 (by omega) 3 (by omega);have h30:=hf 3 (by omega) 0 (by omega);have h31:=hf 3 (by omega) 1 (by omega);have h32:=hf 3 (by omega) 2 (by omega);have ng:=hf 3 (by omega) 3 (by omega)
 interval_cases r <;> interval_cases c <;>
   (simp only [bf,dI,im,io];omega)
lemma jA (m r c:ℕ) (hr:r< 4) (hc:c< 4) :
   ab (en m) r c=ab m r (3-c):=hO (fun _ _ _ _=>dp m _ _) hr hc
lemma cj (b0 b1 r0 r1:ℕ):cB b0 b1 r0 r1< 7:=by
 rcases b0 with _ | _ | b0 <;> rcases b1 with _ | _ | b1 <;>
   rcases r0 with _ | _ | r0 <;> rcases r1 with _ | _ | r1 <;> simp [cB]
def eP (m:ℕ) (tbT tbB tbL tbR:bW) (ad:ℕ):ℤ:=((bc m 1).map fun c=>(if c.pos then (1:ℤ) else -1)*bg c tbT tbB tbL tbR ad).sum
lemma cp {α:Type} (l:List α) (f:α->List ℤ) :
   (l.flatMap f).sum=(l.map fun a=>(f a).sum).sum:=by
 induction l with | nil=>simp | cons a l ih=>simp [List.flatMap_cons,ih]
lemma c4 (k:ℤ) (l:List ℤ):k*l.sum=(l.map (k*·)).sum:=by
 induction l with | nil=>simp | cons a l ih=>simp [mul_add,ih]
lemma d9 (m mult:ℕ) (tbT tbB tbL tbR:bW) (ad:ℕ) :
   ((bc m mult).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bg c tbT tbB tbL tbR ad).sum=(mult:ℤ)*eP m tbT tbB tbL tbR ad:=by
 unfold eP bc;dsimp only;simp only [List.map_flatMap,List.map_map,cp,Function.comp_def];rw [c4,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s1,tL1,lT1⟩ _=>?_);dsimp only [Function.comp_def];rw [c4,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s2,tR1,rT1⟩ _=>?_);dsimp only [Function.comp_def];rw [c4,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s3,bL1,lB1⟩ _=>?_);dsimp only [Function.comp_def];rw [c4,List.map_map];refine congrArg List.sum (List.map_congr_left fun ⟨s4,bR1,rB1⟩ _=>?_);dsimp only [Function.comp_def];rw [mul_comm _ (mult:ℤ),mul_assoc];rfl
lemma eD {α β:Type} (l1:List α) (l2:List β) (f:α->β->ℤ) :
   (l1.map fun a=>(l2.map fun b=>f a b).sum).sum=(l2.map fun b=>(l1.map fun a=>f a b).sum).sum:=by
 induction l1 with
 | nil=>simp
 | cons a l1 ih=>
     simp only [List.map_cons,List.sum_cons,ih];clear ih
     induction l2 with
     | nil=>simp
     | cons b l2 ih2=>
         simp only [List.map_cons,List.sum_cons];linarith
lemma iB (a b:Bool):er a b=er b a:=by
 cases a <;> cases b <;> rfl
lemma bn (m i j:ℕ):aq m i j≤ 4:=by
 unfold aq;simp only [bf];have:=dp m i j;have:=dp m i (j+1);have:=dp m (i+1) j;have:=dp m (i+1) (j+1);omega
lemma ka {m:ℕ} (hm:ax m=true)
   (tbT tbB tbL tbR:bW) (ad:ℕ)
   (hT:ca tbT) (hB:ca tbB) :
   eP (en m) tbT tbB tbL tbR ad=eP m tbT tbB tbR tbL ad:=by
 have hgv:=jA m;have hs00le:=bn m 0 0;have hs01le:=bn m 0 1;have hs02le:=bn m 0 2;have hs10le:=bn m 1 0;have hs20le:=bn m 2 0
 have gV:aq m 1 2+aq m 0 0=aq m 1 0+aq m 0 2∧aq m 2 2+aq m 0 0=aq m 2 0+aq m 0 2:=by
   unfold ax at hm;simp only [Bool.and_eq_true,Nat.beq_eq,bf] at hm;exact ⟨hm.1.1.1.2,hm.1.2⟩
 have hs00':aq (en m) 0 0=aq m 0 2:=by
   unfold aq;simp only [bf,Nat.zero_add,Nat.reduceAdd,hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 have hs01':aq (en m) 0 1=aq m 0 1:=by
   unfold aq;simp only [bf,Nat.zero_add,Nat.reduceAdd,hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),Nat.reduceSub];omega
 have hs02':aq (en m) 0 2=aq m 0 0:=by
   unfold aq;simp only [bf,Nat.zero_add,Nat.reduceAdd,hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),Nat.reduceSub];omega
 have hs10':aq (en m) 1 0=aq m 1 2:=by
   unfold aq;simp only [bf,Nat.zero_add,Nat.reduceAdd,hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 have hs20':aq (en m) 2 0=aq m 2 2:=by
   unfold aq;simp only [bf,Nat.zero_add,Nat.reduceAdd,hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub];omega
 unfold eP bc;dsimp only;simp only [hgv 0 0 (by omega) (by omega),hgv 0 1 (by omega) (by omega),hgv 0 2 (by omega) (by omega),hgv 0 3 (by omega) (by omega),hgv 1 0 (by omega) (by omega),hgv 1 1 (by omega) (by omega),hgv 1 2 (by omega) (by omega),hgv 1 3 (by omega) (by omega),hgv 2 0 (by omega) (by omega),hgv 2 1 (by omega) (by omega),hgv 2 2 (by omega) (by omega),hgv 2 3 (by omega) (by omega),hgv 3 0 (by omega) (by omega),hgv 3 1 (by omega) (by omega),hgv 3 2 (by omega) (by omega),hgv 3 3 (by omega) (by omega),Nat.sub_zero,Nat.reduceSub,hs00',hs01',hs02',hs10',hs20'];simp only [List.map_flatMap,List.map_map,cp,Function.comp_def];rw [eD];refine congrArg List.sum (List.map_congr_left fun x1 _=>?_);refine congrArg List.sum (List.map_congr_left fun x2 _=>?_);rw [eD];refine congrArg List.sum (List.map_congr_left fun x3 _=>?_);refine congrArg List.sum (List.map_congr_left fun x4 _=>?_);rw [iB x2.1 x1.1,iB x4.1 x3.1]
 congr 1
 apply gz _ _ tbT tbB tbL tbR ad hT hB
 . exact ⟨cj _ _ _ _,cj _ _ _ _⟩
 . exact ⟨cj _ _ _ _,cj _ _ _ _⟩
 . exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
 . simp only [bf,eH];omega
 . simp only [bf,eH];omega
 . simp only [bf,eH];omega
def eX (x:ℕ) (xs:List ℕ) (rec:List ℕ->List ℕ):List ℕ->List ℕ
 | []=>x :: xs
 | y :: ys=>if Nat.ble x y then x :: rec (y :: ys) else y :: eX x xs rec ys
def gg:List ℕ->List ℕ->List ℕ
 | [],ys=>ys
 | x :: xs,ys=>eX x xs (gg xs) ys
lemma hY:∀ (xs ys:List ℕ),(gg xs ys).Perm (xs ++ ys)
 | [],ys=>by simp [gg]
 | x :: xs,ys=>by
   have hgo:∀ zs,(eX x xs (gg xs) zs).Perm (x :: (xs ++ zs)):=by
     intro zs;induction zs with
     | nil=>simp [eX]
     | cons y ys ih=>
       unfold eX;split_ifs
       . exact (hY xs (y :: ys)).cons x
       . exact (ih.cons y).trans ((List.Perm.swap x y (xs ++ ys)).trans (List.perm_middle.symm.cons x))
   simpa [gg] using hgo ys
def fC:List (List ℕ)->List (List ℕ)
 | a :: b :: rest=>gg a b :: fC rest
 | xss=>xss
lemma gx:∀ (xss:List (List ℕ)),(fC xss).flatten.Perm xss.flatten
 | []=>List.Perm.refl _
 | [_]=>List.Perm.refl _
 | a :: b :: rest=>by
   simp only [fC,List.flatten_cons];rw [← List.append_assoc];exact (hY a b).append (gx rest)
def iC:ℕ->List (List ℕ)->List ℕ
 | 0,xss=>xss.flatten
 | k+1,xss=>match xss with
   | []=>[]
   | [xs]=>xs
   | _=>iC k (fC xss)
lemma hM:∀ (k:ℕ) (xss:List (List ℕ)),(iC k xss).Perm xss.flatten
 | 0,_=>List.Perm.refl _
 | _+1,[]=>List.Perm.refl _
 | _+1,[_]=>by simp [iC]
 | k+1,a :: b :: rest=>(hM k (fC (a :: b :: rest))).trans (gx (a :: b :: rest))
def lW (xs:List ℕ):List ℕ:=iC 12 (xs.map fun x=>[x])
lemma lc (xs:List ℕ):(lW xs).Perm xs:=by
 have h:=hM 12 (xs.map fun x=>[x])
 have hf:∀ l:List ℕ,(l.map fun x=>[x]).flatten=l:=fun l=>by
   induction l with | nil=>rfl | cons _ _ ih=>simp [ih]
 rwa [hf xs] at h
lemma g5 (L:List ℕ) (R:List (ℕ × ℕ)) (canon:ℕ->ℕ) (F:ℕ->ℤ)
   (nL:∀ m∈L,F m=F (canon m))
   (ol:lW (L.map canon)=R.flatMap fun p=>List.replicate p.2 p.1) :
   (L.map F).sum=(R.map fun p=>(p.2:ℤ)*F p.1).sum:=by
 have h1:(L.map F).sum=((L.map canon).map F).sum:=by
   rw [List.map_map];exact congrArg List.sum (List.map_congr_left nL)
 have n6:(L.map canon).Perm (R.flatMap fun p=>List.replicate p.2 p.1):=by
   rw [← ol];exact (lc (L.map canon)).symm
 have h2:((L.map canon).map F).sum=((R.flatMap fun p=>List.replicate p.2 p.1).map F).sum:=(n6.map F).sum_eq
 have h3:∀ S:List (ℕ × ℕ),((S.flatMap fun p=>List.replicate p.2 p.1).map F).sum=(S.map fun p=>(p.2:ℤ)*F p.1).sum:=fun S=>by
   induction S with
   | nil=>simp
   | cons p rest ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,ih]
 rw [h1,h2,h3]
def kr (m:ℕ):ℕ:=
 let h:=en m
 if Nat.ble m h then m else h
lemma fE:bj.all ax=true:=by
 decide +kernel
lemma ik :
   lW (bj.map kr)=dw.flatMap (fun p=>List.replicate p.2 p.1):=by
 decide +kernel
def cM (tbT tbB tbL tbR:bW) (ad:ℕ):ℤ:=(bj.map fun m=>eP m tbT tbB tbL tbR ad).sum
lemma ie (tbT tbB tbL tbR:bW) (ad:ℕ) :
   (fK.map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bg c tbT tbB tbL tbR ad).sum=cM tbT tbB tbL tbR ad:=by
 unfold cM fK;rw [List.map_flatMap,cp];refine congrArg List.sum (List.map_congr_left fun m _=>?_);rw [d9];ring
lemma gA (tm tp:bW) (ad:ℕ)
   (k7:ca tm) (k9:ca tp) :
   ((dw.flatMap fun p=>bc p.1 p.2).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bg c tm tp tp tp ad).sum=cM tm tp tp tp ad:=by
 unfold cM;rw [List.map_flatMap,cp];have h1:(dw.map fun p=>((bc p.1 p.2).map fun c=>(if c.pos then (1:ℤ) else -1)*(c.mult:ℤ)*bg c tm tp tp tp ad).sum).sum=(dw.map fun p=>(p.2:ℤ)*eP p.1 tm tp tp tp ad).sum:=congrArg List.sum (List.map_congr_left fun p _=>d9 p.1 p.2 tm tp tp tp ad);rw [h1];symm;apply g5 bj dw kr
   (fun m=>eP m tm tp tp tp ad) _ ik
 intro m hm;have hv0:=List.all_eq_true.mp fE m hm;unfold kr;dsimp only;split_ifs
 . rfl
 . exact (ka hv0 tm tp tp tp ad k7 k9).symm
lemma jb (tm tp:bW)
   (np:aW tm) (lx:aW tp)
   (k7:ca tm) (k9:ca tp) :
   dF eV tm tp tp tp=cM tm tp tp tp 2:=by
 rw [hU eV tm tp tp tp
     (fun c hc=>Nat.ble_eq.mp (List.mem_filter.mp hc).2) np lx lx lx]
 unfold eV;rw [ew _ tm tp tp tp 2 (by omega),gA tm tp 2 k7 k9]
lemma id (tbT tbB tbL tbR:bW)
   (hT:aW tbT) (hB:aW tbB)
   (hL:aW tbL) (hR:aW tbR) :
   dF d8 tbT tbB tbL tbR=cM tbT tbB tbL tbR 2:=by
 rw [hU d8 tbT tbB tbL tbR
     (fun c hc=>Nat.ble_eq.mp (List.mem_filter.mp hc).2) hT hB hL hR]
 unfold d8;rw [ew fK tbT tbB tbL tbR 2 (by omega),ie tbT tbB tbL tbR 2]
lemma ck (n:ℕ):n< n+2:=Nat.lt_succ_of_lt (Nat.lt_succ_self n)
lemma cb (n:ℕ):1< n+2:=Nat.succ_lt_succ (Nat.zero_lt_succ n)
lemma aD (n:ℕ):2< n+3:=Nat.succ_lt_succ (cb n)
lemma cc (n:ℕ):3< n+4:=Nat.succ_lt_succ (aD n)
lemma bN (n:ℕ):n+2< n+4:=Nat.lt_succ_of_lt (Nat.lt_succ_self (n+2))
lemma aM (n:ℕ):n+1< n+4:=Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (n+1)))
lemma jM {α:Type} {P:α->Prop} (a:cn α)
   (h:P a.x0∧P a.x1∧P a.x2∧P a.x3∧P a.x4∧P a.x5∧P a.x6∧P a.x7∧P a.x8∧P a.x9∧P a.x10∧P a.x11∧P a.x12∧P a.x13∧P a.x14∧P a.x15∧P a.x16∧P a.x17∧P a.x18∧P a.x19∧P a.x20)
   (x y:ℕ):P (a.getA x y):=by
 unfold cn.getA;rcases x with _ | _ | _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | _ | _ | y <;> tauto
lemma iA {α:Type} {P:α->Prop} (a:gH α)
   (h:P a.x0∧P a.x1∧P a.x2∧P a.x3∧P a.x4∧P a.x5∧P a.x6) (i:ℕ) :
   P (a.get i):=by
 unfold gH.get;rcases i with _ | _ | _ | _ | _ | _ | i <;> tauto
lemma g8 (a0 a1 a2:kh bd) (x y:ℕ) :
   ((cm a0 a1 a2).getA x y).NzValid:=by
 unfold cm;split_ifs
 . rw [ic];exact be.nzValid_zero
 . extract_lets
   apply jM (P:=be.NzValid);refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   all_goals first | exact be.nzValid_mkMat3 _ _ _ _ _ _ _ _ _ | exact be.nzValid_zero
lemma cP (a:dd) (sel:dv->gH (kh bd)) :
   aW (bm a sel):=by
 intro i j a0 a1;unfold bm
 extract_lets row
 refine iA (P:=fun (r:gH (cn be))=>((r.get j).getA a0 a1).NzValid) _ ?_ i;refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 all_goals
   dsimp only [row];refine iA (P:=fun (c:cn be)=>(c.getA a0 a1).NzValid) _ ?_ j;refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   all_goals exact g8 _ _ _ _ _
def kp {α:Type} (a:kh α) (i:Fin 3):α:=match i.val with | 0=>a.x0 | 1=>a.x1 | _=>a.x2
lemma iD (a:dd) (sel:dv->gH (kh bd)) (bK cz:Fin 7) :
   ((bm a sel).get bK.val).get cz.val=cm ((sel (bL a bK 0)).get cz.val)
       ((sel (bL a bK 1)).get cz.val)
       ((sel (bL a bK 2)).get cz.val):=by
 fin_cases bK <;> fin_cases cz <;> rfl
lemma dn (a:dd) (sel:dv->gH (kh bd))
   (F:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (oX:∀ bK cz bE cx,kp ((sel (bL a bK bE)).get cz.val) cx=an (F bK cz bE cx))
   (hb:∀ bK cz bE cx a0 a1 ec,a0+a1+ec≤ 3->F bK cz bE cx a0 a1 ec< B1)
   (bK cz:Fin 7) (bE cx:Fin 3) {a0 a1 ec:ℕ} (ha:a0+a1+ec≤ 3) (hec:ec≤ 1) :
   (((((bm a sel).get bK.val).get cz.val).getA a0 a1).getM bE cx).getC ec=F bK cz bE cx a0 a1 ec:=by
 rw [iD]
 set r0:=(sel (bL a bK 0)).get cz.val
 set r1:=(sel (bL a bK 1)).get cz.val
 set r2:=(sel (bL a bK 2)).get cz.val
 have hv:∀ i j:Fin 3,(match i.val,j.val with
     | 0,0=>r0.x0 | 0,1=>r0.x1 | 0,2=>r0.x2
     | 1,0=>r1.x0 | 1,1=>r1.x1 | 1,2=>r1.x2
     | 2,0=>r2.x0 | 2,1=>r2.x1 | _,_=>r2.x2)=an (F bK cz i j):=by
   intro i j;have h:=oX bK cz i j;unfold kp at h
   fin_cases i <;> fin_cases j <;> exact h
 exact (jp r0.x0 r0.x1 r0.x2 r1.x0 r1.x1 r1.x2 r2.x0 r2.x1 r2.x2
   (F bK cz) hv (hb bK cz) ha hec bE cx).1
lemma da (f:Fin 17->ℕ->ℕ->ℕ->ℕ) (cz:Fin 7) (cx:Fin 3) :
   kp ((bs (aQ f)).get cz.val) cx=an (bD f cz cx):=ij f cz cx
def aE (aa:List aC) (bK cz:Fin 7) (bE cx:Fin 3) (a0 a1 ec:ℕ):ℕ:=∑ s:Fin (aa.length+2)->Bool × Bool × Bool,if af bK cz bE cx aa s=true∧am s=a0∧al s=a1∧aj aa s=ec
   then ap aa s else 0
lemma aN (bK cz:Fin 7) (bE cx:Fin 3)
   (aa:List aC) (a0 a1 ec:ℕ) :
   bD (bJ aa (cu bK bE)) cz cx a0 a1 ec=aE aa bK cz bE cx a0 a1 ec:=dZ bK cz bE cx aa a0 a1 ec
lemma iK (b0 b1 b2 n0 n1 n2:Bool)
   (h0:b0=b1->n0=false)
   (h1:n1=true->b0=false∧b1=true∧b2=false)
   (h2:n2=true->b1=false∧b2=true) :
   ∃ si:Fin 17,bw si=(b0,b1,b2,n0,n1,n2):=by
 revert b0 b1 b2 n0 n1 n2 h0 h1 h2;decide
lemma fe (i:Fin 3):(aF i).2=true->(aF i).1=true:=by
 revert i;decide
def aA (md:aC) (b1 b2 prevB2 nextB2:Bool):Prop:=match md with
 | .plain=>b2=true->b1=true∨prevB2=true∨nextB2=true
 | .intReq=>b2=true
 | .int2zReq | .intOpt=>True
 | .intZero=>b2=false
 | .twoRow=>prevB2=false∧b2=false
 | .twoRowHit=>prevB2=false∧b2=false∧b1=false
def fv (bK cz:Fin 7) (bE cx:Fin 3) (aa:List aC)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Prop:=
 let (pL0,pL1,reqL0,reqL1):=bU bK
 let (pR0,pR1,reqR0,reqR1):=bU cz
 let (cL,reqCL):=aF bE
 let (cR,reqCR):=aF cx
 (s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.2=cR∧(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(reqR0=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).1=pR0)∧(reqR1=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=pR1)∧(reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true)∧(reqCR=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=true∨(s ⟨aa.length,ck _⟩).2.2=true)∧(∀ j:Fin (aa.length+2),
   let fH:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let k5:=if h:j.val+1=aa.length+2 then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fH∨(s j).1=k5)∧(∀ j:Fin (aa.length+2),(s j).2.1=true->
   let fJ:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let k4:=if h:j.val+1=aa.length+2 then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fJ=true∨k4=true∨(s j).2.2=true)∧(∀ k:Fin aa.length,aA (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
     (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2)
lemma eb (p0 p1 fH b0:Bool) :
   (!(!(p0==p1||p0==fH))||(b0==p0))=true↔(p0=p1∨p0=fH∨p0=b0):=by
 revert p0 p1 fH b0;decide
lemma iL (p0 p1 fH r0:Bool) :
   (!(!(p0==p1||p0==fH))||(p0==r0))=true↔(p0=p1∨p0=fH∨p0=r0):=by
 revert p0 p1 fH r0;decide
lemma iM (p0 p1 p2 fJ r1:Bool) :
   (!(p1&&!p0&&!fJ&&!p2)||(p1==r1))=true↔(p1=true->p0=true∨fJ=true∨r1=true∨p2=true):=by
 revert p0 p1 p2 fJ r1;decide
lemma ed (p0 p1 p2 fJ b1:Bool) :
   (!(p1&&!p0&&!fJ&&!p2)||(b1==p1))=true↔(p1=true->p0=true∨fJ=true∨b1=true∨p2=true):=by
 revert p0 p1 p2 fJ b1;decide
lemma fB (p1 p2 prev2 b2:Bool) :
   (!(p2&&!p1&&!prev2)||b2)=true↔(p2=true->p1=true∨prev2=true∨b2=true):=by
 revert p1 p2 prev2 b2;decide
lemma fW (reqCL p1 b2:Bool) :
   (!(reqCL&&!p1)||b2)=true↔(reqCL=true->p1=true∨b2=true):=by
 revert reqCL p1 b2;decide
lemma jx (reqCR cR b1 p2:Bool) (h:reqCR=true->cR=true) :
   (!reqCR||(cR&&(b1||p2)))=true↔(reqCR=true->b1=true∨p2=true):=by
 revert reqCR cR b1 p2 h;decide
lemma iN (req b p:Bool) :
   (!req||(b==p))=true↔(req=true->b=p):=by
 revert req b p;decide
lemma eI (bK:Fin 7) (bE:Fin 3) (aa:List aC)
   (s:Fin (aa.length+1)->Bool × Bool × Bool) :
   ∀ k (hk:k≤ aa.length) (si:Fin 17),aG bK bE aa s k hk=some si ↔
       let (pL0,pL1,reqL0,reqL1):=bU bK
       let (cL,reqCL):=aF bE
       let (sb0,sb1,sb2,sn0,sn1,sn2):=bw si
       let f7:=if _:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
       let f6:=if _:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
       sb0=(s ⟨k,by omega⟩).1∧sb1=(s ⟨k,by omega⟩).2.1∧sb2=(s ⟨k,by omega⟩).2.2∧sn0=!(sb0==sb1||sb0==f7)∧sn1=(sb1&&!sb0&&!f6&&!sb2)∧sn2=(if hk0:k=0 then reqCL&&!sb1
              else if aa.get ⟨k-1,by omega⟩=.plain then sb2&&!sb1&&!(s ⟨k-1,by omega⟩).2.2
              else false)∧(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(∀ j (hj:j< k),
         let fH:=if _:j=0 then pL0 else (s ⟨j-1,by omega⟩).1
         let fJ:=if _:j=0 then pL1 else (s ⟨j-1,by omega⟩).2.1
         ((s ⟨j,by omega⟩).1=(s ⟨j,by omega⟩).2.1∨(s ⟨j,by omega⟩).1=fH∨(s ⟨j,by omega⟩).1=(s ⟨j+1,by omega⟩).1)∧((s ⟨j,by omega⟩).2.1=true->(s ⟨j,by omega⟩).1=true∨fJ=true∨(s ⟨j+1,by omega⟩).2.1=true∨(s ⟨j,by omega⟩).2.2=true)∧(if hj0:j=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
          else aa.get ⟨j-1,by omega⟩=.plain->(s ⟨j,by omega⟩).2.2=true->(s ⟨j,by omega⟩).2.1=true∨(s ⟨j-1,by omega⟩).2.2=true∨(s ⟨j+1,by omega⟩).2.2=true))∧(∀ j (hj:j< k),match aa.get ⟨j,by omega⟩ with
         | .plain | .int2zReq | .intOpt=>True
         | .intReq=>(s ⟨j+1,by omega⟩).2.2=true
         | .intZero=>(s ⟨j+1,by omega⟩).2.2=false
         | .twoRow=>(s ⟨j,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.2=false
         | .twoRowHit=>(s ⟨j,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.2=false∧(s ⟨j+1,by omega⟩).2.1=false)
 | 0,_,si=>by
     unfold aG;rw [c7];unfold kq;simp only [Bool.and_eq_true,beq_iff_eq,iN,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,and_true,↓reduceDIte];rcases hst:bw si with ⟨sb0,sb1,sb2,sn0,sn1,sn2⟩;rcases hbr:bU bK with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hcr:aF bE with ⟨cL,reqCL⟩;dsimp only;constructor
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
     unfold aG;rw [Option.bind_eq_some_iff];have ih:=eI bK bE aa s k (by omega)
     simp_rw [ih,c9]
     rcases hbr:bU bK with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hcr:aF bE with ⟨cL,reqCL⟩;rcases hdi:bw di with ⟨db0,db1,db2,dn0,dn1,dn2⟩;dsimp only;simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,Nat.add_sub_cancel];have kl:∀ (hc0:(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL),
         let oc:=if hk0:k=0 then reqCL&&!(s ⟨k,by omega⟩).2.1
           else if aa.get ⟨k-1,by omega⟩=.plain then
             (s ⟨k,by omega⟩).2.2&&!(s ⟨k,by omega⟩).2.1&&!(s ⟨k-1,by omega⟩).2.2
           else false
         (oc=true->(s ⟨k,by omega⟩).2.1=false∧(s ⟨k,by omega⟩).2.2=true)∧((!oc||(s ⟨k+1,by omega⟩).2.2)=true↔if hk0:k=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
           else aa.get ⟨k-1,by omega⟩=.plain->(s ⟨k,by omega⟩).2.2=true->(s ⟨k,by omega⟩).2.1=true∨(s ⟨k-1,by omega⟩).2.2=true∨(s ⟨k+1,by omega⟩).2.2=true):=by
       intro hc0;dsimp only
       by_cases hk0:k=0
       . subst hk0
         simp only [↓reduceDIte];refine ⟨fun h=>?_,fW reqCL _ _⟩;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;have hc:=fe bE (by rw [hcr];exact h.1);rw [hcr] at hc;dsimp only at hc;exact ⟨h.2,hc0.trans hc⟩
       . simp only [hk0,↓reduceDIte]
         by_cases hpl:aa.get ⟨k-1,by omega⟩=.plain
         . simp only [hpl,↓reduceIte,forall_const]
           refine ⟨fun h=>?_,fB _ _ _ _⟩;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.2,h.1.1⟩
         . simp only [hpl,↓reduceIte,IsEmpty.forall_iff,iff_true]
           refine ⟨(fun h=>by cases h),?_⟩;rfl
     constructor
     . rintro ⟨si,⟨⟨hp0,hp1,hp2,hn0,hn1,hn2,hc0,hL0,hL1,hprev,hmdprev⟩,jX,fG⟩⟩
       have gW:db0=(s ⟨k+1,by omega⟩).1:=by
         have:=congrArg Prod.fst jX;exact this.symm
       have fS:db1=(s ⟨k+1,by omega⟩).2.1:=by
         have:=congrArg (fun p=>p.2.1) jX;exact this.symm
       have eF:db2=(s ⟨k+1,by omega⟩).2.2:=by
         have:=congrArg (fun p=>p.2.2) jX;exact this.symm
       unfold d5 at fG;rw [hdi] at fG;rcases hsi:bw si with ⟨p0,p1,p2,n0,n1,n2⟩;rw [hsi] at hp0 hp1 hp2 hn0 hn1 hn2 fG;dsimp only at hp0 hp1 hp2 hn0 hn1 hn2 fG;have js:=kl hc0;have dt:=js.2;have gS :
           dn0=!(db0==db1||db0==(s ⟨k,by omega⟩).1)∧dn1=(db1&&!db0&&!(s ⟨k,by omega⟩).2.1&&!db2)∧dn2=(if aa.get ⟨k,hk⟩=.plain then db2&&!db1&&!(s ⟨k,by omega⟩).2.2 else false)∧((s ⟨k,by omega⟩).1=(s ⟨k,by omega⟩).2.1∨(s ⟨k,by omega⟩).1=(if h:k=0 then pL0 else (s ⟨k-1,by omega⟩).1)∨(s ⟨k,by omega⟩).1=(s ⟨k+1,by omega⟩).1)∧((s ⟨k,by omega⟩).2.1=true->(s ⟨k,by omega⟩).1=true∨(if h:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1)=true∨(s ⟨k+1,by omega⟩).2.1=true∨(s ⟨k,by omega⟩).2.2=true)∧(if hk0:k=0 then reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true
            else aa.get ⟨k-1,by omega⟩=.plain->(s ⟨k,by omega⟩).2.2=true->(s ⟨k,by omega⟩).2.1=true∨(s ⟨k-1,by omega⟩).2.2=true∨(s ⟨k+1,by omega⟩).2.2=true)∧(match aa.get ⟨k,hk⟩ with
            | .plain | .int2zReq | .intOpt=>True
            | .intReq=>(s ⟨k+1,by omega⟩).2.2=true
            | .intZero=>(s ⟨k+1,by omega⟩).2.2=false
            | .twoRow=>(s ⟨k,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.2=false
            | .twoRowHit=>(s ⟨k,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.2=false∧(s ⟨k+1,by omega⟩).2.1=false):=by
         cases hmd:aa.get ⟨k,hk⟩ <;> rw [hmd] at fG <;>
           simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at fG
         ·
           obtain ⟨⟨⟨⟨⟨ez,ey⟩,cO⟩,hdn0⟩,hdn1⟩,hdn2⟩:=fG;rw [hn0,hp0,hp1,gW,eb] at ez;rw [hn1,hp0,hp1,hp2,fS,ed] at ey;rw [hn2,hp1,hp2,eF,dt] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2,hp2],ez,ey,cO,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨ez,ey⟩,cO⟩,hdb2⟩,hdn0⟩,hdn1⟩,hdn2⟩:=fG;rw [hn0,hp0,hp1,gW,eb] at ez;rw [hn1,hp0,hp1,hp2,fS,ed] at ey;rw [hn2,hp1,hp2,eF,dt] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],ez,ey,cO,eF.symm.trans hdb2⟩
         ·
           obtain ⟨⟨⟨⟨⟨ez,ey⟩,cO⟩,hdn0⟩,hdn1⟩,hdn2⟩:=fG;rw [hn0,hp0,hp1,gW,eb] at ez;rw [hn1,hp0,hp1,hp2,fS,ed] at ey;rw [hn2,hp1,hp2,eF,dt] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],ez,ey,cO,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨hp2f,lv⟩,hdb2f⟩,⟨ez,ey⟩⟩,hdn0⟩,hdn1⟩,hdn2⟩:=fG;rw [hn0,hp0,hp1,gW,eb] at ez;rw [hn1,hp0,hp1,hp2,fS,ed] at ey;have cO:(!n2||(s ⟨k+1,by omega⟩).2.2)=true:=by simp [lv]
           rw [hn2,hp1,hp2,dt] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1,hdb2f];simp,by simp [hdn2],ez,ey,cO,⟨hp2.symm.trans hp2f,eF.symm.trans hdb2f⟩⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨⟨hp2f,lv⟩,hdb2f⟩,hdb1f⟩,⟨ez,ey⟩⟩,hdn0⟩,hdn1⟩,hdn2⟩:=fG;rw [hn0,hp0,hp1,gW,eb] at ez;rw [hn1,hp0,hp1,hp2,fS,ed] at ey;have cO:(!n2||(s ⟨k+1,by omega⟩).2.2)=true:=by simp [lv]
           rw [hn2,hp1,hp2,dt] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hdb1f];simp,by simp [hdn2],ez,ey,cO,⟨hp2.symm.trans hp2f,eF.symm.trans hdb2f,fS.symm.trans hdb1f⟩⟩
         ·
           obtain ⟨⟨⟨⟨⟨ez,ey⟩,cO⟩,hdn0⟩,hdn1⟩,hdn2⟩:=fG;rw [hn0,hp0,hp1,gW,eb] at ez;rw [hn1,hp0,hp1,hp2,fS,ed] at ey;rw [hn2,hp1,hp2,eF,dt] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],ez,ey,cO,trivial⟩
         ·
           obtain ⟨⟨⟨⟨⟨⟨ez,ey⟩,cO⟩,hdb2f⟩,hdn0⟩,hdn1⟩,hdn2⟩:=fG;rw [hn0,hp0,hp1,gW,eb] at ez;rw [hn1,hp0,hp1,hp2,fS,ed] at ey;rw [hn2,hp1,hp2,eF,dt] at cO;refine ⟨by rw [hdn0,hp0],by rw [hdn1,hp1],by simp [hdn2],ez,ey,cO,eF.symm.trans hdb2f⟩
       obtain ⟨hdn0,hdn1,hdn2,ez,ey,cO,i7⟩:=gS;refine ⟨gW,fS,eF,hdn0,hdn1,hdn2,hc0,hL0,hL1,?_,?_⟩
       . intro j hj
         by_cases hjk:j< k
         . exact hprev j hjk
         . have iy:j=k:=by omega
           subst iy;exact ⟨ez,ey,cO⟩
       . intro j hj
         by_cases hjk:j< k
         . exact hmdprev j hjk
         . have iy:j=k:=by omega
           subst iy;exact i7
     . rintro ⟨gW,fS,eF,hdn0,hdn1,hdn2,hc0,hL0,hL1,hall,hmdall⟩
       set p0:=(s ⟨k,by omega⟩).1
       set p1:=(s ⟨k,by omega⟩).2.1
       set p2:=(s ⟨k,by omega⟩).2.2
       set f7:=if h:k=0 then pL0 else (s ⟨k-1,by omega⟩).1
       set f6:=if h:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
       set n0:=!(p0==p1||p0==f7)
       set n1:=p1&&!p0&&!f6&&!p2
       set n2:=if hk0:k=0 then reqCL&&!p1
                 else if aa.get ⟨k-1,by omega⟩=.plain then p2&&!p1&&!(s ⟨k-1,by omega⟩).2.2
                 else false
       have js:=kl hc0;obtain ⟨si,hsi⟩:=iK p0 p1 p2 n0 n1 n2
         (fun h=>by simp [n0,h])
         (fun h=>by simp only [n1,Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.1.2,h.1.1.1,h.2⟩)
         (fun h=>js.1 h)
       refine ⟨si,?_,?_,?_⟩
       . rw [hsi];dsimp only
         exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc0,hL0,hL1,fun j hj=>hall j (by omega),fun j hj=>hmdall j (by omega)⟩
       . ext <;> [exact gW.symm;exact fS.symm;exact eF.symm]
       . unfold d5;rw [hsi,hdi];dsimp only
         obtain ⟨ez,ey,cO⟩:=hall k (by omega);have i7:=hmdall k (by omega)
         have hok0':(!n0||(db0==p0))=true:=by
           rw [gW];exact (eb p0 p1 f7 _).mpr ez
         have hok1':(!n1||(db1==p1))=true:=by
           rw [fS];exact (ed p0 p1 p2 f6 _).mpr ey
         have hok2':(!n2||db2)=true:=by
           rw [eF];exact js.2.mpr cO
         cases hmd:aa.get ⟨k,hk⟩ <;> rw [hmd] at hdn2 i7 <;>
           simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,eF.trans i7⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . have lv:n2=false:=by
             by_contra hn2t;push Not at hn2t
             have ht:=js.1 (by cases hn:n2 <;> simp_all)
             exact Bool.noConfusion (i7.1.symm.trans ht.2)
           exact ⟨⟨⟨⟨⟨⟨i7.1,lv⟩,eF.trans i7.2⟩,⟨hok0',hok1'⟩⟩,hdn0⟩,by rw [hdn1,eF.trans i7.2];simp⟩,by simpa using hdn2⟩
         . have lv:n2=false:=by
             by_contra hn2t;push Not at hn2t
             have ht:=js.1 (by cases hn:n2 <;> simp_all)
             exact Bool.noConfusion (i7.1.symm.trans ht.2)
           exact ⟨⟨⟨⟨⟨⟨⟨i7.1,lv⟩,eF.trans i7.2.1⟩,fS.trans i7.2.2⟩,⟨hok0',hok1'⟩⟩,hdn0⟩,by rw [hdn1,fS.trans i7.2.2];simp⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
         . exact ⟨⟨⟨⟨⟨⟨hok0',hok1'⟩,hok2'⟩,eF.trans i7⟩,hdn0⟩,hdn1⟩,by simpa using hdn2⟩
lemma fu (bK cz:Fin 7) (bE cx:Fin 3) (aa:List aC)
   (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   af bK cz bE cx aa s=true↔fv bK cz bE cx aa s:=by
 unfold af fv
 set sp:Fin (aa.length+1)->Bool × Bool × Bool:=fun i=>s ⟨i.val,by omega⟩
 set last:=s ⟨aa.length+1,Nat.lt_succ_self _⟩
 rcases hbrL:bU bK with ⟨pL0,pL1,reqL0,reqL1⟩;rcases hbrR:bU cz with ⟨pR0,pR1,reqR0,reqR1⟩;rcases hcrL:aF bE with ⟨cL,reqCL⟩;rcases hcrR:aF cx with ⟨cR,reqCR⟩
 have lb:reqCR=true->cR=true:=by
   intro h;have:=fe cx (by rw [hcrR];exact h);rw [hcrR] at this;exact this
 have mv:reqCL=true->cL=true:=by
   intro h;have:=fe bE (by rw [hcrL];exact h);rw [hcrL] at this;exact this
 dsimp only;constructor
 . intro h
   simp only [Bool.and_eq_true,beq_iff_eq] at h;obtain ⟨hlast2,hmatch⟩:=h
   cases kf:aG bK bE aa sp aa.length le_rfl with
   | none=>rw [kf] at hmatch;cases hmatch
   | some si=>
     rw [kf] at hmatch;dsimp only at hmatch;rw [eI,hbrL,hcrL] at kf;rcases hsi:bw si with ⟨p0,p1,p2,n0,n1,n2⟩;rw [hsi] at kf;dsimp only at kf;obtain ⟨hp0,hp1,hp2,hn0,hn1,hn2,hc0,hL0,hL1,hprev,hmdprev⟩:=kf;unfold eW at hmatch;rw [hsi,hbrR,hcrR] at hmatch;dsimp only at hmatch;simp only [Bool.and_eq_true] at hmatch;obtain ⟨⟨⟨⟨⟨⟨⟨ez,ey⟩,cO⟩,jV⟩,jr⟩,hR0⟩,hR1⟩,hreqCR⟩:=hmatch;rw [hn0,hp0,hp1,eb] at ez;rw [hn1,hp0,hp1,hp2,ed] at ey;rw [iL] at jV;rw [iM] at jr;rw [iN] at hR0 hR1;rw [jx _ _ _ _ lb] at hreqCR;rw [hp0] at jV;rw [hp1] at jr;rw [hp2] at hreqCR;rw [← hlast2] at jr cO;refine ⟨hc0,hlast2,hL0,hL1,hR0,hR1,?_,hreqCR,?_,?_,?_⟩
     ·
       by_cases hm0:aa.length=0
       . rw [hn2,hp1] at cO;simp only [hm0,↓reduceDIte] at cO
         rw [fW] at cO;have h1:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨1,by omega⟩:=Fin.ext (by simp [hm0]);have h0:(⟨aa.length,ck _⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext (by simp [hm0]);simpa [sp,last,h0,h1] using cO
       . exact (hprev 0 (by omega)).2.2
     ·
       intro j;have l9:=j.isLt
       by_cases hj:j.val< aa.length
       . have:=(hprev j.val hj).1
         simp only [sp] at this;have hne:j.val+1≠aa.length+2:=by omega
         have hne':j.val≠aa.length+1:=by omega
         have iy:(⟨j.val,by omega⟩:Fin (aa.length+2))=j:=Fin.ext rfl;simpa [hne,hne',iy] using this
       . by_cases hjm:j.val=aa.length
         . have iy:j=⟨aa.length,ck _⟩:=Fin.ext hjm
           rw [iy];have hne:aa.length+1≠aa.length+2:=by omega
           have hne':aa.length≠aa.length+1:=by omega
           simpa [sp,last,hne,hne'] using ez
         . have iy:j=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega)
           rw [iy];have lu:aa.length+1≠0:=by omega
           simpa [sp,last,lu] using jV
     ·
       intro j;have l9:=j.isLt
       by_cases hj:j.val< aa.length
       . have:=(hprev j.val hj).2.1
         simp only [sp] at this;have hne:j.val+1≠aa.length+2:=by omega
         have hne':j.val≠aa.length+1:=by omega
         have iy:(⟨j.val,by omega⟩:Fin (aa.length+2))=j:=Fin.ext rfl;simpa [hne,hne',iy] using this
       . by_cases hjm:j.val=aa.length
         . have iy:j=⟨aa.length,ck _⟩:=Fin.ext hjm
           rw [iy];have hne:aa.length+1≠aa.length+2:=by omega
           have hne':aa.length≠aa.length+1:=by omega
           simpa [sp,last,hne,hne'] using ey
         . have iy:j=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega)
           rw [iy];have lu:aa.length+1≠0:=by omega
           simpa [sp,last,lu] using jr
     ·
       intro k;have oJ:=k.isLt;unfold aA;have hmk:=hmdprev k.val oJ
       cases hmd:aa.get k <;> rw [hmd] at hmk
       ·
         by_cases hk1:k.val+1< aa.length
         . have h2:=(hprev (k.val+1) hk1).2.2
           simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceDIte,Nat.add_sub_cancel] at h2;exact h2 hmd
         . have mP:k.val+1=aa.length:=by omega
           have oW:aa.length≠0:=by omega
           rw [hn2,hp1,hp2] at cO;simp only [oW,↓reduceDIte] at cO;have kH:(⟨aa.length-1,by omega⟩:Fin aa.length)=k:=Fin.ext (by dsimp;omega);rw [kH,hmd,if_pos rfl,fB] at cO;have oo:(⟨aa.length,ck _⟩:Fin (aa.length+2))=⟨k.val+1,by omega⟩:=Fin.ext (by dsimp;omega);have ok:(⟨aa.length-1,by omega⟩:Fin (aa.length+2))=⟨k.val,by omega⟩:=Fin.ext (by dsimp;omega);have oe:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨k.val+2,by omega⟩:=Fin.ext (by dsimp;omega);simpa [sp,last,oo,ok,oe] using cO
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
   let f6:=if _:k=0 then pL1 else (s ⟨k-1,by omega⟩).2.1
   let n0:=!(p0==p1||p0==f7)
   let n1:=p1&&!p0&&!f6&&!p2
   let n2:=if hk0:k=0 then reqCL&&!p1
             else if aa.get ⟨k-1,by omega⟩=.plain then p2&&!p1&&!(s ⟨k-1,by omega⟩).2.2
             else false
   have mV:n2=true->p1=false∧p2=true:=by
     dsimp only [n2];split_ifs with hk0 hpl
     . intro h;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
       have hct:=mv h.1;have nw:(⟨k,by omega⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hk0;have oV:p2=(s ⟨0,Nat.zero_lt_succ _⟩).2.2:=congrArg (fun i=>(s i).2.2) nw;exact ⟨h.2,oV.trans (hc0.trans hct)⟩
     . intro h;simp only [Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.2,h.1.1⟩
     . intro h;cases h
   obtain ⟨si,hsi⟩:=iK p0 p1 p2 n0 n1 n2
     (fun h=>by simp [n0,h])
     (fun h=>by simp only [n1,Bool.and_eq_true,Bool.not_eq_true'] at h;exact ⟨h.1.1.2,h.1.1.1,h.2⟩)
     mV
   have kf:aG bK bE aa sp aa.length le_rfl=some si:=by
     rw [eI,hbrL,hcrL,hsi];dsimp only [p0,p1,p2,f7,f6,n0,n1,n2,k];refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc0,hL0,hL1,?_,?_⟩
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
           have hm:=hmodes ⟨j-1,by omega⟩;unfold aA at hm;rw [hpl] at hm;have h1:(⟨j-1+1,by omega⟩:Fin (aa.length+2))=⟨j,by omega⟩:=Fin.ext (by dsimp;omega);have h2:(⟨j-1+2,by omega⟩:Fin (aa.length+2))=⟨j+1,by omega⟩:=Fin.ext (by dsimp;omega);simpa [sp,h1,h2] using hm
     . intro j hj
       have hm:=hmodes ⟨j,hj⟩;unfold aA at hm
       cases hmd:aa.get ⟨j,hj⟩ <;> rw [hmd] at hm
       . trivial
       . exact hm
       . trivial
       . exact hm
       . exact hm
       . trivial
       . exact hm
   rw [kf];simp only [Bool.and_eq_true,beq_iff_eq];refine ⟨hlast2,?_⟩;unfold eW;rw [hsi,hbrR,hcrR];dsimp only;simp only [Bool.and_eq_true]
   have ez:p0=p1∨p0=f7∨p0=last.1:=by
     have:=hrow0 ⟨k,by omega⟩;have hne:k+1≠aa.length+2:=by omega
     have hne':k≠aa.length+1:=by omega
     simpa [p0,p1,f7,last,hne,hne'] using this
   have ey:p1=true->p0=true∨f6=true∨last.2.1=true∨p2=true:=by
     have:=hrow1 ⟨k,by omega⟩;have hne:k+1≠aa.length+2:=by omega
     have hne':k≠aa.length+1:=by omega
     simpa [p0,p1,p2,f6,last,hne,hne'] using this
   have jV:last.1=last.2.1∨last.1=p0∨last.1=pR0:=by
     have:=hrow0 ⟨aa.length+1,Nat.lt_succ_self _⟩;have lu:aa.length+1≠0:=by omega
     simpa [p0,last,k,lu] using this
   have jr:last.2.1=true->last.1=true∨p1=true∨pR1=true∨cR=true:=by
     have:=hrow1 ⟨aa.length+1,Nat.lt_succ_self _⟩;have lu:aa.length+1≠0:=by omega
     simpa [p1,last,k,lu,hlast2] using this
   have cO:(!n2||cR)=true:=by
     rw [← hlast2];dsimp only [n2];split_ifs with hk0 hpl
     . rw [fW]
       have nw:(⟨k,by omega⟩:Fin (aa.length+2))=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext hk0;have l7:(⟨aa.length+1,Nat.lt_succ_self _⟩:Fin (aa.length+2))=⟨1,by omega⟩:=Fin.ext (by simp [k] at hk0;simp [hk0]);simpa [p1,last,nw,l7] using hCL
     . rw [fB]
       have hm:=hmodes ⟨k-1,by omega⟩;unfold aA at hm;rw [hpl] at hm;have l7:(⟨k-1+1,by omega⟩:Fin (aa.length+2))=⟨k,by omega⟩:=Fin.ext (by dsimp;omega);have ov:(⟨k-1+2,by omega⟩:Fin (aa.length+2))=⟨aa.length+1,Nat.lt_succ_self _⟩:=Fin.ext (by dsimp;omega);simpa [p1,p2,last,l7,ov] using hm
     . rfl
   exact ⟨⟨⟨⟨⟨⟨⟨(eb p0 p1 f7 last.1).mpr ez,(ed p0 p1 p2 f6 last.2.1).mpr ey⟩,cO⟩,(iL last.1 last.2.1 p0 pR0).mpr jV⟩,(iM last.1 last.2.1 cR p1 pR1).mpr jr⟩,(iN reqR0 last.1 pR0).mpr hR0⟩,(iN reqR1 last.2.1 pR1).mpr hR1⟩,(jx reqCR cR last.2.1 p2 lb).mpr hCR⟩
def ai (n:ℕ):Fin 7:=if h:n< 7 then ⟨n,h⟩ else 0
lemma dE {n:ℕ} (hn:n< 7):(ai n).val=n:=by
 simp [ai,hn]
lemma jN (b0 b1 r0 r1:ℕ)
   (hb0:b0≤ 1) (hb1:b1≤ 1) (hr0le:r0≤ 1) (hr1le:r1≤ 1)
   (hr0:r0=1->b0≠b1) (hr1:r1=1->b0=0∧b1=1∧r0=0) :
   bU (ai (cB b0 b1 r0 r1))=(b0==1,b1==1,r0==1,r1==1):=by
 interval_cases b0 <;> interval_cases b1 <;> interval_cases r0 <;> interval_cases r1 <;>
   first | rfl | (exfalso;omega)
def bx (tb:bW) (F:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ad:ℕ):Prop:=∀ (bK cz:Fin 7) (bE cx:Fin 3) (a0 a1 ec:ℕ),a0+a1+ec≤ 5-ad->ec≤ 3-ad->(ad=3->bE=0∧cx=0)->((((tb.get bK.val).get cz.val).getA a0 a1).getM bE cx).getC ec=F bK cz bE cx a0 a1 ec
def cw (FT FB FL FR:Fin 3->Fin 3->ℕ->ℕ) (tc:ℕ):ℤ:=∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cX i0*cX i1*cX i2*cX i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc then
       (FT (bQ i0) (bQ i1) eT:ℤ)*(FB (bQ i3) (bQ i2) eB:ℤ)*(FL (bS i0) (bS i3) eL:ℤ)*(FR (bS i1) (bS i2) eR:ℤ)
     else 0
def bZ (c:cg)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ) (ad:ℕ):ℤ:=∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,if t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
     cw
       (fun cl cr ec=>FT (ai c.brTL) (ai c.brTR) cl cr t0 t1 ec)
       (fun cl cr ec=>FB (ai c.brBL) (ai c.brBR) cl cr b1 b0 ec)
       (fun cl cr ec=>FL (ai c.brLT) (ai c.brLB) cl cr l0 l1 ec)
       (fun cl cr ec=>FR (ai c.brRT) (ai c.brRB) cl cr r1 r0 ec)
       (5-(t0+t1+l0+l1+c.cs00+ad))
   else 0
def eG (m:ℕ) (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ad:ℕ):ℤ:=((bc m 1).map fun c=>(if c.pos then (1:ℤ) else -1)*bZ c FT FB FL FR ad).sum
def aJ (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ad:ℕ):ℤ:=(bj.map fun m=>eG m FT FB FL FR ad).sum
lemma ek (i:Fin 4) (h:bC i=0):bQ i=0∧bS i=0:=by
 fin_cases i <;> simp [bC,bQ,bS] at h ⊢
lemma j9 (m:ℕ) (tbT tbB tbL tbR:bW)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ad:ℕ) (hcE:ad≤ 3)
   (hT:bx tbT FT ad) (hB:bx tbB FB ad)
   (hL:bx tbL FL ad) (hR:bx tbR FR ad) :
   eP m tbT tbB tbL tbR ad=eG m FT FB FL FR ad:=by
 unfold eP eG;refine congrArg List.sum (List.map_congr_left fun c hc=>?_)
 congr 1
 have gT:c.cs00=aq m 0 0∧c.dt0p=5+aq m 0 0-aq m 1 0∧c.dt1p=5+aq m 1 0-aq m 2 0∧c.dl0p=5+aq m 0 0-aq m 0 1∧c.dl1p=5+aq m 0 1-aq m 0 2∧c.brTL< 7∧c.brTR< 7∧c.brBL< 7∧c.brBR< 7∧c.brLT< 7∧c.brLB< 7∧c.brRT< 7∧c.brRB< 7:=by
   unfold bc at hc;simp only [List.mem_flatMap,List.mem_map] at hc;rcases hc with ⟨⟨_,_,_⟩,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,rfl⟩;exact ⟨rfl,rfl,rfl,rfl,rfl,cj ..,cj ..,cj ..,cj ..,cj ..,cj ..,cj ..,cj ..⟩
 obtain ⟨hcs00,hdt0,hdt1,hdl0,hdl1,hTL,hTR,hBL,hBR,hLT,hLB,hRT,hRB⟩:=gT;have nq:=bn m 0 0;have oE:=bn m 1 0;have oG:=bn m 2 0;have oK:=bn m 0 1;have oP:=bn m 0 2;rw [d4];unfold bZ;refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_;split_ifs with fc
 . obtain ⟨hle5,htc3,htb0,htb1,hlr0,hlr1,_,_⟩:=fc
   unfold bF cw;refine sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>?_
   congr 1
   refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_;split_ifs with heq
   . have h3:ad=3->bQ i0=0∧bQ i1=0∧bQ i3=0∧bQ i2=0∧bS i0=0∧bS i3=0∧bS i1=0∧bS i2=0:=fun hc3=>by
       have h0:=ek i0 (by omega);have h1:=ek i1 (by omega);have h2:=ek i2 (by omega);have h3':=ek i3 (by omega);exact ⟨h0.1,h1.1,h3'.1,h2.1,h0.2,h3'.2,h1.2,h2.2⟩
     have heT:=hT (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) t0 t1 eT
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).1,(h3 hc3).2.1⟩)
     have heB:=hB (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) b1 b0 eB
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.1,(h3 hc3).2.2.2.1⟩)
     have heL:=hL (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) l0 l1 eL
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.2.2.1,(h3 hc3).2.2.2.2.2.1⟩)
     have heR:=hR (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) r1 r0 eR
       (by omega) (by omega) (fun hc3=>⟨(h3 hc3).2.2.2.2.2.2.1,(h3 hc3).2.2.2.2.2.2.2⟩)
     rw [dE hTL,dE hTR] at heT;rw [dE hBL,dE hBR] at heB;rw [dE hLT,dE hLB] at heL;rw [dE hRT,dE hRB] at heR;rw [heT,heB,heL,heR]
   . rfl
 . rfl
lemma eU (tbT tbB tbL tbR:bW)
   (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ad:ℕ) (hcE:ad≤ 3)
   (hT:bx tbT FT ad) (hB:bx tbB FB ad)
   (hL:bx tbL FL ad) (hR:bx tbR FR ad) :
   cM tbT tbB tbL tbR ad=aJ FT FB FL FR ad:=congrArg List.sum (List.map_congr_left fun m _=>j9 m tbT tbB tbL tbR FT FB FL FR ad hcE hT hB hL hR)
lemma gn (FT1 FT2 FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ad:ℕ) :
   aJ (fun a b c d e f g=>FT1 a b c d e f g+FT2 a b c d e f g) FB FL FR ad=aJ FT1 FB FL FR ad+aJ FT2 FB FL FR ad:=by
 have htr:∀ (f1 f2 fb fl fr:Fin 3->Fin 3->ℕ->ℕ) tc,cw (fun a b e=>f1 a b e+f2 a b e) fb fl fr tc=cw f1 fb fl fr tc+cw f2 fb fl fr tc:=by
   intro f1 f2 fb fl fr tc;unfold cw;rw [← sum_add_distrib];refine sum_congr rfl fun i0 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun i1 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun i2 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun i3 _=>?_;rw [← mul_add];congr 1;rw [← sum_add_distrib];refine sum_congr rfl fun eT _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun eB _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun eL _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun eR _=>?_;split_ifs
   . push_cast;ring
   . ring
 have hce:∀ c,bZ c (fun a b c d e f g=>FT1 a b c d e f g+FT2 a b c d e f g) FB FL FR ad=bZ c FT1 FB FL FR ad+bZ c FT2 FB FL FR ad:=by
   intro c;unfold bZ;rw [← sum_add_distrib];refine sum_congr rfl fun t0 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun t1 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun b0 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun b1 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun l0 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun l1 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun r0 _=>?_;rw [← sum_add_distrib];refine sum_congr rfl fun r1 _=>?_;split_ifs
   . exact htr ..
   . ring
 have km:∀ {α:Type} (l:List α) (f g:α->ℤ),(l.map fun x=>f x+g x).sum=(l.map f).sum+(l.map g).sum:=by
   intro α l f g;induction l with | nil=>simp | cons a l ih=>simp [ih];ring
 unfold aJ eG;rw [← km];refine congrArg List.sum (List.map_congr_left fun m _=>?_);rw [← km];refine congrArg List.sum (List.map_congr_left fun c _=>?_);rw [hce c];ring
lemma fV (k:ℕ) (FT FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ad:ℕ) :
   aJ (fun a b c d e f g=>k*FT a b c d e f g) FB FL FR ad=(k:ℤ)*aJ FT FB FL FR ad:=by
 have htr:∀ (f fb fl fr:Fin 3->Fin 3->ℕ->ℕ) tc,cw (fun a b e=>k*f a b e) fb fl fr tc=(k:ℤ)*cw f fb fl fr tc:=by
   intro f fb fl fr tc;unfold cw;rw [mul_sum];refine sum_congr rfl fun i0 _=>?_;rw [mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i2 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_;rw [mul_left_comm (k:ℤ)];congr 1;rw [mul_sum];refine sum_congr rfl fun eT _=>?_;rw [mul_sum];refine sum_congr rfl fun eB _=>?_;rw [mul_sum];refine sum_congr rfl fun eL _=>?_;rw [mul_sum];refine sum_congr rfl fun eR _=>?_;split_ifs
   . push_cast;ring
   . simp
 have hce:∀ c,bZ c (fun a b c d e f g=>k*FT a b c d e f g) FB FL FR ad=(k:ℤ)*bZ c FT FB FL FR ad:=by
   intro c;unfold bZ;rw [mul_sum];refine sum_congr rfl fun t0 _=>?_;rw [mul_sum];refine sum_congr rfl fun t1 _=>?_;rw [mul_sum];refine sum_congr rfl fun b0 _=>?_;rw [mul_sum];refine sum_congr rfl fun b1 _=>?_;rw [mul_sum];refine sum_congr rfl fun l0 _=>?_;rw [mul_sum];refine sum_congr rfl fun l1 _=>?_;rw [mul_sum];refine sum_congr rfl fun r0 _=>?_;rw [mul_sum];refine sum_congr rfl fun r1 _=>?_;split_ifs
   . exact htr ..
   . simp
 unfold aJ eG;rw [c4,List.map_map];refine congrArg List.sum (List.map_congr_left fun m _=>?_);dsimp only [Function.comp_def];rw [c4,List.map_map];refine congrArg List.sum (List.map_congr_left fun c _=>?_);dsimp only [Function.comp_def];rw [hce c];ring
lemma f9 (FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (ad:ℕ) :
   aJ (fun _ _ _ _ _ _ _=>0) FB FL FR ad=0:=by
 have h:=fV 0 (fun _ _ _ _ _ _ _=>0) FB FL FR ad;simpa using h
lemma go {ι:Type} [DecidableEq ι] (S:Finset ι)
   (FT:ι->Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (FB FL FR:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ) (ad:ℕ) :
   aJ (fun a b c d e f g=>∑ j∈S,FT j a b c d e f g) FB FL FR ad=∑ j∈S,aJ (FT j) FB FL FR ad:=by
 induction S using Finset.induction_on with
 | empty=>simp [f9]
 | insert a s ha ih=>
     simp only [sum_insert ha];rw [gn,ih]
lemma ft (c11 c01 c10:ℕ) (P Q:Prop) [Decidable P] [Decidable Q]
   (eA:c11≤ 1) (h01:c01≤ 1) (kM:c10≤ 1) :
   ((if (Nat.beq c11 1&&Nat.beq c01 0&&Nat.beq c10 0)=true then
       [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]).map
     fun (sg,r1,r2)=>(if sg then (1:ℤ) else -1)*(if (r1=1->P)∧(r2=1->Q) then 1 else 0)).sum=if (c11=1->c01=1∨c10=1∨P∨Q) then 1 else 0:=by
 interval_cases c11 <;> interval_cases c01 <;> interval_cases c10 <;>
   by_cases hP:P <;> by_cases hQ:Q <;> simp [hP,hQ]
lemma fs (bH bV:Bool) (P Q:Prop) [Decidable P] [Decidable Q] :
   (∑ i:Fin 4,if bH=(aF (bQ i)).1∧bV=(aF (bS i)).1∧((aF (bQ i)).2=true->P)∧((aF (bS i)).2=true->Q)
     then cX i else 0)=if bH=bV∧(bH=true->P∨Q) then 1 else 0:=by
 rw [Fin.sum_univ_four]
 cases bH <;> cases bV <;> by_cases hP:P <;> by_cases hQ:Q <;>
   simp [bQ,bS,cX,aF,hP,hQ]
lemma bM {i:Fin 4} {b:Bool} (h:b=(aF (bQ i)).1) :
   bC i=b.toNat:=by
 fin_cases i <;> simp [bQ,bC,aF] at h ⊢ <;> subst h <;> rfl
lemma c5 {α β:Type} [Fintype β] (l:List α) (f:α->β->ℤ) :
   (l.map fun a=>∑ x:β,f a x).sum=∑ x:β,(l.map fun a=>f a x).sum:=by
 induction l with
 | nil=>simp
 | cons a l ih=>simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]
lemma dS {α:Type} (k:ℤ) (l:List α) (f:α->ℤ) :
   k*(l.map f).sum=(l.map fun x=>k*f x).sum:=by
 rw [c4,List.map_map];rfl
lemma fX {α β γ δ:Type}
   (l1:List α) (l2:List β) (l3:List γ) (l4:List δ)
   (f1:α->ℤ) (f2:β->ℤ) (f3:γ->ℤ) (f4:δ->ℤ) :
   ((l1.flatMap fun a=>l2.flatMap fun b=>l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=(l1.map f1).sum*(l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum:=by
 rw [cp]
 have nC:∀ a,((l2.flatMap fun b=>l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=f1 a*((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum):=fun a=>by
   rw [cp]
   have nl:∀ b,((l3.flatMap fun c=>l4.map fun d=>f1 a*f2 b*f3 c*f4 d)).sum=f2 b*(f1 a*((l3.map f3).sum*(l4.map f4).sum)):=fun b=>by
     rw [cp];have h3:(l3.map fun c=>(l4.map fun d=>f1 a*f2 b*f3 c*f4 d).sum).sum=(l3.map fun c=>(f1 a*f2 b*(l4.map f4).sum)*f3 c).sum:=congrArg List.sum (List.map_congr_left fun c _=>by rw [← dS];ring);rw [h3,← dS];ring
   rw [congrArg List.sum (List.map_congr_left fun b _=>nl b)];have h2':(l2.map fun b=>f2 b*(f1 a*((l3.map f3).sum*(l4.map f4).sum))).sum=(l2.map fun b=>(f1 a*((l3.map f3).sum*(l4.map f4).sum))*f2 b).sum:=congrArg List.sum (List.map_congr_left fun b _=>mul_comm _ _);rw [h2',← dS];ring
 rw [congrArg List.sum (List.map_congr_left fun a _=>nC a)];have h1':(l1.map fun a=>f1 a*((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum)).sum=(l1.map fun a=>((l2.map f2).sum*(l3.map f3).sum*(l4.map f4).sum)*f1 a).sum:=congrArg List.sum (List.map_congr_left fun a _=>mul_comm _ _);rw [h1',← dS];ring
lemma j4 (s1 s2 s3 s4:Bool) :
   (if er (er s1 s2) (er s3 s4)=true then (1:ℤ) else -1)=(if s1 then 1 else -1)*(if s2 then 1 else -1)*(if s3 then 1 else -1)*(if s4 then 1 else -1):=by
 cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> rfl
def aO (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool) (aa:List aC)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):Prop:=(reqL0=true->(s ⟨0,Nat.zero_lt_succ _⟩).1=pL0)∧(reqR0=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).1=pR0)∧(∀ j:Fin (aa.length+2),
   let fH:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let k5:=if h:j.val+1=aa.length+2 then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fH∨(s j).1=k5)∧(∀ j:Fin (aa.length+2),(s j).2.1=true->
   let fJ:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let k4:=if h:j.val+1=aa.length+2 then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fJ=true∨k4=true∨(s j).2.2=true)∧(∀ k:Fin aa.length,aA (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
     (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2)
lemma gE (bK cz:Fin 7) (bE cx:Fin 3) (aa:List aC)
   (s:Fin (aa.length+2)->Bool × Bool × Bool) :
   fv bK cz bE cx aa s ↔
     let (pL0,pL1,reqL0,reqL1):=bU bK
     let (pR0,pR1,reqR0,reqR1):=bU cz
     let (cL,reqCL):=aF bE
     let (cR,reqCR):=aF cx
     aO pL0 pL1 reqL0 pR0 pR1 reqR0 aa s∧(reqL1=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=pL1)∧(reqR1=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=pR1)∧(s ⟨0,Nat.zero_lt_succ _⟩).2.2=cL∧(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.2=cR∧(reqCL=true->(s ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(s ⟨1,by omega⟩).2.2=true)∧(reqCR=true->(s ⟨aa.length+1,Nat.lt_succ_self _⟩).2.1=true∨(s ⟨aa.length,ck _⟩).2.2=true):=by
 unfold fv aO;rcases bU bK with ⟨pL0,pL1,reqL0,reqL1⟩;rcases bU cz with ⟨pR0,pR1,reqR0,reqR1⟩;rcases aF bE with ⟨cL,reqCL⟩;rcases aF cx with ⟨cR,reqCR⟩;dsimp only;tauto
def ds (ac:ℕ) (mT mB mL mR:List aC)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool)
   (ad:ℕ):Prop:=
 let c00:=ab ac 0 0==1;let c01:=ab ac 0 1==1
 let c02:=ab ac 0 2==1;let c03:=ab ac 0 3==1
 let c10:=ab ac 1 0==1;let c11:=ab ac 1 1==1
 let c12:=ab ac 1 2==1;let c13:=ab ac 1 3==1
 let c20:=ab ac 2 0==1;let c21:=ab ac 2 1==1
 let c22:=ab ac 2 2==1;let c23:=ab ac 2 3==1
 let c30:=ab ac 3 0==1;let c31:=ab ac 3 1==1
 let c32:=ab ac 3 2==1;let c33:=ab ac 3 3==1
 let s00:=aq ac 0 0;let s01:=aq ac 0 1;let s02:=aq ac 0 2
 let s10:=aq ac 1 0;let s20:=aq ac 2 0
 let t0:=am sT;let t1:=al sT
 let b1:=am sB;let b0:=al sB
 let l0:=am sL;let l1:=al sL
 let r1:=am sR;let r0:=al sR
 let tc:=(sT ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+aj mT sT+aj mB sB+aj mL sL+aj mR sR
 ax ac=true∧t0+t1+l0+l1+s00+ad+tc=5∧tc≤ 3-ad∧t0+s00=b0+s10∧t1+s10=b1+s20∧l0+s00=r0+s01∧l1+s01=r1+s02∧aO c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) mT sT∧aO c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) mB sB∧aO c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) mL sL∧aO c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) mR sR∧(c11=true->c01=true∨c10=true∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,ck _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,ck _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,ck _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,ck _⟩).2.2=true)
lemma jS (v n1 n2:ℕ) (hv:v≤ 1) (h1:n1≤ 1) (h2:n2≤ 1) :
   ((if (!Nat.beq v n1&&!Nat.beq v n2)=true then 1 else 0)==1)=(!((v==1)==(n1==1))&&!((v==1)==(n2==1))):=by
 interval_cases v <;> interval_cases n1 <;> interval_cases n2 <;> rfl
lemma kU {α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (f:α->ℤ) (g:β->ℤ) (h:γ->ℤ) (k:δ->ℤ) :
   (∑ a,f a)*(∑ b,g b)*(∑ c,h c)*(∑ d,k d)=∑ a,∑ b,∑ c,∑ d,f a*g b*h c*k d:=by
 have h1:(∑ a,f a)*(∑ b,g b)=∑ a,∑ b,f a*g b:=by
   rw [sum_mul];refine sum_congr rfl fun a _=>mul_sum ..
 have h2:(∑ a,∑ b,f a*g b)*(∑ c,h c)=∑ a,∑ b,∑ c,f a*g b*h c:=by
   rw [sum_mul];refine sum_congr rfl fun a _=>?_;rw [sum_mul];refine sum_congr rfl fun b _=>mul_sum ..
 rw [h1,h2,sum_mul];refine sum_congr rfl fun a _=>?_;rw [sum_mul];refine sum_congr rfl fun b _=>?_;rw [sum_mul];refine sum_congr rfl fun c _=>mul_sum ..
lemma fx {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->α->β->γ->δ->ℤ) :
   (∑ i∈A,∑ a,∑ b,∑ c,∑ d,F i a b c d)=∑ a,∑ b,∑ c,∑ d,∑ i∈A,F i a b c d:=by
 rw [sum_comm];refine sum_congr rfl fun a _=>?_;rw [sum_comm];refine sum_congr rfl fun b _=>?_;rw [sum_comm];refine sum_congr rfl fun c _=>sum_comm
lemma fy {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->ι->ι->ι->α->β->γ->δ->ℤ) :
   (∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ i3∈A,∑ a,∑ b,∑ c,∑ d,F i0 i1 i2 i3 a b c d)=∑ a,∑ b,∑ c,∑ d,∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d:=by
 trans (∑ i0∈A,∑ i1∈A,∑ i2∈A,∑ a,∑ b,∑ c,∑ d,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>fx A (F i0 i1 i2)
 trans (∑ i0∈A,∑ i1∈A,∑ a,∑ b,∑ c,∑ d,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>fx A (fun i2 a b c d=>∑ i3∈A,F i0 i1 i2 i3 a b c d)
 trans (∑ i0∈A,∑ a,∑ b,∑ c,∑ d,∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 . exact sum_congr rfl fun i0 _=>fx A (fun i1 a b c d=>∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
 exact fx A (fun i0 a b c d=>∑ i1∈A,∑ i2∈A,∑ i3∈A,F i0 i1 i2 i3 a b c d)
lemma kC {ι α β γ δ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
   (A:Finset ι) (F:ι->ι->ι->ι->ι->ι->ι->ι->α->β->γ->δ->ℤ) :
   (∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,∑ a,∑ b,∑ c,∑ d,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)=∑ a,∑ b,∑ c,∑ d,∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d:=by
 trans (∑ x0∈A,∑ x1∈A,∑ x2∈A,∑ x3∈A,∑ a,∑ b,∑ c,∑ d,∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)
 . exact sum_congr rfl fun x0 _=>sum_congr rfl fun x1 _=>sum_congr rfl fun x2 _=>sum_congr rfl fun x3 _=>fy A (F x0 x1 x2 x3)
 exact fy A (fun x0 x1 x2 x3 a b c d=>∑ x4∈A,∑ x5∈A,∑ x6∈A,∑ x7∈A,F x0 x1 x2 x3 x4 x5 x6 x7 a b c d)
lemma jQ {P0 P1 P2 P3:Prop} [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3] :
   (if P0 then (1:ℤ) else 0)*(if P1 then 1 else 0)*(if P2 then 1 else 0)*(if P3 then 1 else 0)=if P0∧P1∧P2∧P3 then 1 else 0:=by
 by_cases h0:P0 <;> by_cases h1:P1 <;> by_cases h2:P2 <;> by_cases h3:P3 <;>
   simp [h0,h1,h2,h3]
lemma fq (c:cg) (mT mB mL mR:List aC) (ad:ℕ) :
   bZ c (aE mT) (aE mB) (aE mL) (aE mR) ad=∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*(let t0:=am sT;let t1:=al sT
      let b1:=am sB;let b0:=al sB
      let l0:=am sL;let l1:=al sL
      let r1:=am sR;let r0:=al sR
      if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
        let tc:=5-(t0+t1+l0+l1+c.cs00+ad)
        ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
          then cX i0*cX i1*cX i2*cX i3 else 0
      else 0):=by
 classical
 unfold bZ cw aE;have nV:∀ (clT crT clB crB clL bE clR cx:Fin 3) (t0 t1 b0 b1 l0 l1 r0 r1 eT eB eL eR:ℕ),((∑ sT,if af (ai c.brTL) (ai c.brTR) clT crT mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT then ap mT sT else 0:ℕ):ℤ)*((∑ sB,if af (ai c.brBL) (ai c.brBR) clB crB mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB then ap mB sB else 0:ℕ):ℤ)*((∑ sL,if af (ai c.brLT) (ai c.brLB) clL bE mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL then ap mL sL else 0:ℕ):ℤ)*((∑ sR,if af (ai c.brRT) (ai c.brRB) clR cx mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR then ap mR sR else 0:ℕ):ℤ)=∑ sT,∑ sB,∑ sL,∑ sR,((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*if (af (ai c.brTL) (ai c.brTR) clT crT mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) clB crB mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) clL bE mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) clR cx mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR)
       then 1 else 0:=by
   intro clT crT clB crB clL bE clR cx t0 t1 b0 b1 l0 l1 r0 r1 eT eB eL eR;simp only [Nat.cast_sum];rw [kU];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
   by_cases h1:af (ai c.brTL) (ai c.brTR) clT crT mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT <;>
   by_cases h2:af (ai c.brBL) (ai c.brBR) clB crB mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB <;>
   by_cases h3:af (ai c.brLT) (ai c.brLB) clL bE mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL <;>
   by_cases h4:af (ai c.brRT) (ai c.brRB) clR cx mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR <;>
   simp [h1,h2,h3,h4]
 have mC:∀ t0 t1 b0 b1 l0 l1 r0 r1 tc,(∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,cX i0*cX i1*cX i2*cX i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc then
           ((∑ sT,if af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT then ap mT sT else 0:ℕ):ℤ)*((∑ sB,if af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB then ap mB sB else 0:ℕ):ℤ)*((∑ sL,if af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL then ap mL sL else 0:ℕ):ℤ)*((∑ sR,if af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR then ap mR sR else 0:ℕ):ℤ)
         else 0)=∑ sT,∑ sB,∑ sL,∑ sR,((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*(if am sT=t0∧al sT=t1∧am sB=b1∧al sB=b0∧am sL=l0∧al sL=l1∧am sR=r1∧al sR=r0 then
         ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
           then cX i0*cX i1*cX i2*cX i3 else 0
        else 0):=by
   intro t0 t1 b0 b1 l0 l1 r0 r1 tc;have hi:∀ i0 i1 i2 i3:Fin 4,(cX i0*cX i1*cX i2*cX i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc then
           ((∑ sT,if af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT then ap mT sT else 0:ℕ):ℤ)*((∑ sB,if af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB then ap mB sB else 0:ℕ):ℤ)*((∑ sL,if af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL then ap mL sL else 0:ℕ):ℤ)*((∑ sR,if af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR then ap mR sR else 0:ℕ):ℤ)
         else 0)=∑ sT,∑ sB,∑ sL,∑ sR,((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*if am sT=t0∧al sT=t1∧am sB=b1∧al sB=b0∧am sL=l0∧al sL=l1∧am sR=r1∧al sR=r0∧bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
         then cX i0*cX i1*cX i2*cX i3 else 0:=by
     intro i0 i1 i2 i3;trans (cX i0*cX i1*cX i2*cX i3*∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),∑ sT,∑ sB,∑ sL,∑ sR,if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc∧(af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR)
           then ((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ) else 0)
     . congr 1
       refine sum_congr rfl fun eT _=>sum_congr rfl fun eB _=>sum_congr rfl fun eL _=>sum_congr rfl fun eR _=>?_
       by_cases heq:bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc
       . rw [if_pos heq,nV]
         refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
         by_cases hc4:(af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR)
         . rw [if_pos hc4,mul_one,if_pos ⟨heq,hc4⟩]
         . rw [if_neg hc4,mul_zero,if_neg (by tauto)]
       . rw [if_neg heq];symm
         exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg (by tauto)
     . rw [fy (range (tc+1)),mul_sum]
       refine sum_congr rfl fun sT _=>?_;rw [mul_sum];refine sum_congr rfl fun sB _=>?_;rw [mul_sum];refine sum_congr rfl fun sL _=>?_;rw [mul_sum];refine sum_congr rfl fun sR _=>?_
       by_cases hok:am sT=t0∧al sT=t1∧am sB=b1∧al sB=b0∧am sL=l0∧al sL=l1∧am sR=r1∧al sR=r0∧bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
       . rw [if_pos hok]
         have nW:(∑ eT∈range (tc+1),∑ eB∈range (tc+1),∑ eL∈range (tc+1),∑ eR∈range (tc+1),if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc∧(af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR)
               then ((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ) else 0)=((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ):=by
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
         rw [nW];ring
       . rw [if_neg hok,mul_zero]
         have h0:∀ eT eB eL eR,(if bC i0+bC i1+bC i2+bC i3+eT+eB+eL+eR=tc∧(af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧am sT=t0∧al sT=t1∧aj mT sT=eT)∧(af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧am sB=b1∧al sB=b0∧aj mB sB=eB)∧(af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧am sL=l0∧al sL=l1∧aj mL sL=eL)∧(af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true∧am sR=r1∧al sR=r0∧aj mR sR=eR)
              then ((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ) else 0)=0:=by
           intro eT eB eL eR;rw [if_neg];intro h;apply hok;rcases h with ⟨heq,⟨rT,aT0,aT1,eT'⟩,⟨rB,aB0,aB1,eB'⟩,⟨rL,aL0,aL1,eL'⟩,⟨rR,aR0,aR1,eR'⟩⟩;subst eT' eB' eL' eR';exact ⟨aT0,aT1,aB0,aB1,aL0,aL1,aR0,aR1,heq,rT,rB,rL,rR⟩
         rw [sum_eq_zero fun eT _=>sum_eq_zero fun eB _=>sum_eq_zero fun eL _=>sum_eq_zero fun eR _=>h0 eT eB eL eR,mul_zero]
   trans (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,∑ sT,∑ sB,∑ sL,∑ sR,((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*if am sT=t0∧al sT=t1∧am sB=b1∧al sB=b0∧am sL=l0∧al sL=l1∧am sR=r1∧al sR=r0∧bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
         then cX i0*cX i1*cX i2*cX i3 else 0)
   . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>hi i0 i1 i2 i3
   rw [fy (univ:Finset (Fin 4))];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_
   by_cases hpa:am sT=t0∧al sT=t1∧am sB=b1∧al sB=b0∧am sL=l0∧al sL=l1∧am sR=r1∧al sR=r0
   . rw [if_pos hpa,mul_sum]
     refine sum_congr rfl fun i0 _=>?_;rw [mul_sum];refine sum_congr rfl fun i1 _=>?_;rw [mul_sum];refine sum_congr rfl fun i2 _=>?_;rw [mul_sum];refine sum_congr rfl fun i3 _=>?_;simp [hpa]
   . rw [if_neg hpa,mul_zero]
     refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_;rw [if_neg (by tauto),mul_zero]
 let G8:ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->ℕ->(Fin (mT.length+2)->Bool × Bool × Bool)->(Fin (mB.length+2)->Bool × Bool × Bool)->(Fin (mL.length+2)->Bool × Bool × Bool)->(Fin (mR.length+2)->Bool × Bool × Bool)->ℤ:=fun t0 t1 b0 b1 l0 l1 r0 r1 sT sB sL sR=>if (t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5)∧(am sT=t0∧al sT=t1∧am sB=b1∧al sB=b0∧am sL=l0∧al sL=l1∧am sR=r1∧al sR=r0) then
       ((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=5-(t0+t1+l0+l1+c.cs00+ad)∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
         then cX i0*cX i1*cX i2*cX i3 else 0
     else 0
 trans (∑ t0∈range 6,∑ t1∈range 6,∑ b0∈range 6,∑ b1∈range 6,∑ l0∈range 6,∑ l1∈range 6,∑ r0∈range 6,∑ r1∈range 6,∑ sT,∑ sB,∑ sL,∑ sR,G8 t0 t1 b0 b1 l0 l1 r0 r1 sT sB sL sR)
 . refine sum_congr rfl fun t0 _=>sum_congr rfl fun t1 _=>sum_congr rfl fun b0 _=>sum_congr rfl fun b1 _=>sum_congr rfl fun l0 _=>sum_congr rfl fun l1 _=>sum_congr rfl fun r0 _=>sum_congr rfl fun r1 _=>?_
   by_cases h1:t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
   . rw [if_pos h1,mC]
     refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_;dsimp only [G8]
     by_cases h2:am sT=t0∧al sT=t1∧am sB=b1∧al sB=b0∧am sL=l0∧al sL=l1∧am sR=r1∧al sR=r0
     . rw [if_pos h2,if_pos ⟨h1,h2⟩]
     . rw [if_neg h2,mul_zero,if_neg (by tauto)]
   . rw [if_neg h1];symm
     exact sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>sum_eq_zero fun _ _=>if_neg (by tauto)
 rw [kC (range 6) G8];refine sum_congr rfl fun sT _=>sum_congr rfl fun sB _=>sum_congr rfl fun sL _=>sum_congr rfl fun sR _=>?_;dsimp only [G8]
 by_cases hok:am sT< 6∧al sT< 6∧al sB< 6∧am sB< 6∧am sL< 6∧al sL< 6∧al sR< 6∧am sR< 6∧am sT+al sT+am sL+al sL+c.cs00+ad≤ 5∧5-(am sT+al sT+am sL+al sL+c.cs00+ad)≤ 3-ad∧am sT+c.dt0p=al sB+5∧al sT+c.dt1p=am sB+5∧am sL+c.dl0p=al sR+5∧al sL+c.dl1p=am sR+5∧al sB+am sB≤ 5∧al sR+am sR≤ 5
 . rw [if_pos hok]
   rw [sum_eq_single (am sT)]
   . rw [sum_eq_single (al sT)]
     . rw [sum_eq_single (al sB)]
       . rw [sum_eq_single (am sB)]
         . rw [sum_eq_single (am sL)]
           . rw [sum_eq_single (al sL)]
             . rw [sum_eq_single (al sR)]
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
def dK (mT mB mL mR:List aC)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool):ℕ:=(sT ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2.toNat+(sB ⟨0,Nat.zero_lt_succ _⟩).2.2.toNat+aj mT sT+aj mB sB+aj mL sL+aj mR sR
open scoped Classical in
lemma il (mT mB mL mR:List aC)
   (sT:Fin (mT.length+2)->Bool × Bool × Bool)
   (sB:Fin (mB.length+2)->Bool × Bool × Bool)
   (sL:Fin (mL.length+2)->Bool × Bool × Bool)
   (sR:Fin (mR.length+2)->Bool × Bool × Bool)
   (brTL brTR brBL brBR brLT brLB brRT brRB:Fin 7) (tc:ℕ) :
   (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af brTL brTR (bQ i0) (bQ i1) mT sT=true∧af brBL brBR (bQ i3) (bQ i2) mB sB=true∧af brLT brLB (bS i0) (bS i3) mL sL=true∧af brRT brRB (bS i1) (bS i2) mR sR=true
     then cX i0*cX i1*cX i2*cX i3 else 0)=(let (pTL0,pTL1,lO,rTL1):=bU brTL
    let (pTR0,pTR1,lK,rTR1):=bU brTR
    let (pBL0,pBL1,lN,rBL1):=bU brBL
    let (pBR0,pBR1,lR,rBR1):=bU brBR
    let (pLT0,pLT1,lL,rLT1):=bU brLT
    let (pLB0,pLB1,lT,rLB1):=bU brLB
    let (pRT0,pRT1,lU,rRT1):=bU brRT
    let (pRB0,pRB1,lP,rRB1):=bU brRB
    if dK mT mB mL mR sT sB sL sR=tc∧aO pTL0 pTL1 lO pTR0 pTR1 lK mT sT∧aO pBL0 pBL1 lN pBR0 pBR1 lR mB sB∧aO pLT0 pLT1 lL pLB0 pLB1 lT mL sL∧aO pRT0 pRT1 lU pRB0 pRB1 lP mR sR∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,ck _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,ck _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,ck _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,ck _⟩).2.2=true)
    then 1 else 0):=by
 simp_rw [fu,gE]
 rcases bU brTL with ⟨pTL0,pTL1,lO,rTL1⟩;rcases bU brTR with ⟨pTR0,pTR1,lK,rTR1⟩;rcases bU brBL with ⟨pBL0,pBL1,lN,rBL1⟩;rcases bU brBR with ⟨pBR0,pBR1,lR,rBR1⟩;rcases bU brLT with ⟨pLT0,pLT1,lL,rLT1⟩;rcases bU brLB with ⟨pLB0,pLB1,lT,rLB1⟩;rcases bU brRT with ⟨pRT0,pRT1,lU,rRT1⟩;rcases bU brRB with ⟨pRB0,pRB1,lP,rRB1⟩;dsimp only
 by_cases dj:dK mT mB mL mR sT sB sL sR=tc∧aO pTL0 pTL1 lO pTR0 pTR1 lK mT sT∧aO pBL0 pBL1 lN pBR0 pBR1 lR mB sB∧aO pLT0 pLT1 lL pLB0 pLB1 lT mL sL∧aO pRT0 pRT1 lU pRB0 pRB1 lP mR sR∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)
 . obtain ⟨htc,hmT,hmB,hmL,hmR,hrTL,hrTR,hrBL,hrBR,hrLT,hrLB,hrRT,hrRB⟩:=dj
   have oz:∀ i0 i1 i2 i3:Fin 4,(if bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧(aO pTL0 pTL1 lO pTR0 pTR1 lK mT sT∧(rTL1=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=pTL1)∧(rTR1=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=pTR1)∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bQ i0)).1∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bQ i1)).1∧((aF (bQ i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aF (bQ i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,ck _⟩).2.2=true))∧(aO pBL0 pBL1 lN pBR0 pBR1 lR mB sB∧(rBL1=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=pBL1)∧(rBR1=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=pBR1)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bQ i3)).1∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bQ i2)).1∧((aF (bQ i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aF (bQ i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,ck _⟩).2.2=true))∧(aO pLT0 pLT1 lL pLB0 pLB1 lT mL sL∧(rLT1=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=pLT1)∧(rLB1=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=pLB1)∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bS i0)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bS i3)).1∧((aF (bS i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((aF (bS i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,ck _⟩).2.2=true))∧(aO pRT0 pRT1 lU pRB0 pRB1 lP mR sR∧(rRT1=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=pRT1)∧(rRB1=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=pRB1)∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bS i1)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bS i2)).1∧((aF (bS i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((aF (bS i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,ck _⟩).2.2=true))
       then cX i0*cX i1*cX i2*cX i3 else 0)=(if (sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bQ i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bS i0)).1∧((aF (bQ i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aF (bS i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)
        then cX i0 else 0)*(if (sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bQ i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bS i1)).1∧((aF (bQ i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,ck _⟩).2.2=true)∧((aF (bS i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)
        then cX i1 else 0)*(if (sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bQ i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bS i2)).1∧((aF (bQ i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,ck _⟩).2.2=true)∧((aF (bS i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,ck _⟩).2.2=true)
        then cX i2 else 0)*(if (sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bQ i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bS i3)).1∧((aF (bQ i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aF (bS i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,ck _⟩).2.2=true)
        then cX i3 else 0):=by
     intro i0 i1 i2 i3
     by_cases h0:(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bQ i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bS i0)).1∧((aF (bQ i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aF (bS i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true) <;>
     by_cases h1:(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bQ i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bS i1)).1∧((aF (bQ i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,ck _⟩).2.2=true)∧((aF (bS i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true) <;>
     by_cases h2:(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bQ i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bS i2)).1∧((aF (bQ i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,ck _⟩).2.2=true)∧((aF (bS i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,ck _⟩).2.2=true) <;>
     by_cases h3:(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bQ i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bS i3)).1∧((aF (bQ i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aF (bS i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,ck _⟩).2.2=true)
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
   trans (∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,(if (sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bQ i0)).1∧(sL ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bS i0)).1∧((aF (bQ i0)).2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true)∧((aF (bS i0)).2=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)
        then cX i0 else 0)*(if (sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bQ i1)).1∧(sR ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bS i1)).1∧((aF (bQ i1)).2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,ck _⟩).2.2=true)∧((aF (bS i1)).2=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)
        then cX i1 else 0)*(if (sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bQ i2)).1∧(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bS i2)).1∧((aF (bQ i2)).2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,ck _⟩).2.2=true)∧((aF (bS i2)).2=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,ck _⟩).2.2=true)
        then cX i2 else 0)*(if (sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(aF (bQ i3)).1∧(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2=(aF (bS i3)).1∧((aF (bQ i3)).2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true)∧((aF (bS i3)).2=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,ck _⟩).2.2=true)
        then cX i3 else 0))
   . exact sum_congr rfl fun i0 _=>sum_congr rfl fun i1 _=>sum_congr rfl fun i2 _=>sum_congr rfl fun i3 _=>oz i0 i1 i2 i3
   rw [← kU,fs,fs,fs,fs,jQ];refine if_congr ?_ rfl rfl;exact ⟨fun ⟨a,b,c,d⟩=>⟨htc,hmT,hmB,hmL,hmR,hrTL,hrTR,hrBL,hrBR,hrLT,hrLB,hrRT,hrRB,a.1,fun h=>by simpa only [or_assoc] using a.2 h,b.1,fun h=>by simpa only [or_assoc] using b.2 h,c.1,fun h=>by simpa only [or_assoc] using c.2 h,d.1,fun h=>by simpa only [or_assoc] using d.2 h⟩,fun ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a1,a2,b1,b2,c1,c2,d1,d2⟩=>⟨⟨a1,fun h=>by simpa only [or_assoc] using a2 h⟩,⟨b1,fun h=>by simpa only [or_assoc] using b2 h⟩,⟨c1,fun h=>by simpa only [or_assoc] using c2 h⟩,⟨d1,fun h=>by simpa only [or_assoc] using d2 h⟩⟩⟩
 . rw [if_neg (by
     rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,_⟩;exact dj ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩)]
   refine sum_eq_zero fun i0 _=>sum_eq_zero fun i1 _=>sum_eq_zero fun i2 _=>sum_eq_zero fun i3 _=>?_;rw [if_neg];rintro ⟨ma,⟨mT',rTL',rTR',cT0,cT1,_⟩,⟨mB',rBL',rBR',cB0,cB1,_⟩,⟨mL',rLT',rLB',_⟩,⟨mR',rRT',rRB',_⟩⟩;apply dj;have hd0:=bM cT0;have hd1:=bM cT1;have hd2:=bM cB1;have hd3:=bM cB0;have htc:dK mT mB mL mR sT sB sL sR=tc:=by unfold dK;rw [← hd0,← hd1,← hd2,← hd3];exact ma
   exact ⟨htc,mT',mB',mL',mR',rTL',rTR',rBL',rBR',rLT',rLB',rRT',rRB'⟩
open scoped Classical in
lemma fY (ac:ℕ) (gV:ax ac=true)
   (mT mB mL mR:List aC) (ad:ℕ) :
   eG ac (aE mT) (aE mB) (aE mL) (aE mR) ad=∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,if ds ac mT mB mL mR sT sB sL sR ad then
         ((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)
       else 0:=by
 have cG:(ab ac 0 0=ab ac 0 1∨ab ac 0 0=ab ac 1 0)∧(ab ac 0 3=ab ac 0 2∨ab ac 0 3=ab ac 1 3)∧(ab ac 3 0=ab ac 3 1∨ab ac 3 0=ab ac 2 0)∧(ab ac 3 3=ab ac 3 2∨ab ac 3 3=ab ac 2 3):=by
   unfold ax at gV;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at gV;exact ⟨gV.1.1.1.1.1.1.1.1,gV.1.1.1.1.1.1.1.2,gV.1.1.1.1.1.1.2,gV.1.1.1.1.1.2⟩
 unfold eG;trans ((bc ac 1).map fun c=>∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,(if c.pos then (1:ℤ) else -1)*(((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*(let t0:=am sT;let t1:=al sT
        let b1:=am sB;let b0:=al sB
        let l0:=am sL;let l1:=al sL
        let r1:=am sR;let r0:=al sR
        if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
          let tc:=5-(t0+t1+l0+l1+c.cs00+ad)
          ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
            then cX i0*cX i1*cX i2*cX i3 else 0
        else 0))).sum
 . refine congrArg List.sum (List.map_congr_left fun c _=>?_)
   rw [fq,mul_sum];refine sum_congr rfl fun sT _=>?_;rw [mul_sum];refine sum_congr rfl fun sB _=>?_;rw [mul_sum];refine sum_congr rfl fun sL _=>?_;rw [mul_sum]
 rw [c5];refine sum_congr rfl fun sT _=>?_;rw [c5];refine sum_congr rfl fun sB _=>?_;rw [c5];refine sum_congr rfl fun sL _=>?_;rw [c5];refine sum_congr rfl fun sR _=>?_;have nq:=bn ac 0 0;have oE:=bn ac 1 0;have oG:=bn ac 2 0;have oK:=bn ac 0 1;have oP:=bn ac 0 2
 have mI:∀ (F:cg->ℤ),((bc ac 1).map fun c=>(if c.pos then (1:ℤ) else -1)*(((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*F c)).sum=((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)*((bc ac 1).map fun c=>(if c.pos then (1:ℤ) else -1)*F c).sum:=fun F=>by
   rw [c4,List.map_map];refine congrArg List.sum (List.map_congr_left fun c _=>?_);dsimp only [Function.comp_def];ring
 rw [mI]
 suffices hie:((bc ac 1).map fun c=>(if c.pos then (1:ℤ) else -1)*(let t0:=am sT;let t1:=al sT
      let b1:=am sB;let b0:=al sB
      let l0:=am sL;let l1:=al sL
      let r1:=am sR;let r0:=al sR
      if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
        let tc:=5-(t0+t1+l0+l1+c.cs00+ad)
        ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=tc∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
          then cX i0*cX i1*cX i2*cX i3 else 0
      else 0)).sum=if ds ac mT mB mL mR sT sB sL sR ad then 1 else 0 by
   rw [hie];split_ifs <;> ring
 set t0:=am sT;set t1:=al sT
 set b1:=am sB;set b0:=al sB
 set l0:=am sL;set l1:=al sL
 set r1:=am sR;set r0:=al sR
 let tcVal:=dK mT mB mL mR sT sB sL sR
 have l8:(t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+aq ac 0 0+ad≤ 5∧5-(t0+t1+l0+l1+aq ac 0 0+ad)≤ 3-ad∧t0+(Nat.sub (Nat.add 5 (aq ac 0 0)) (aq ac 1 0))=b0+5∧t1+(Nat.sub (Nat.add 5 (aq ac 1 0)) (aq ac 2 0))=b1+5∧l0+(Nat.sub (Nat.add 5 (aq ac 0 0)) (aq ac 0 1))=r0+5∧l1+(Nat.sub (Nat.add 5 (aq ac 0 1)) (aq ac 0 2))=r1+5∧b0+b1≤ 5∧r0+r1≤ 5)↔(t0+t1+l0+l1+aq ac 0 0+ad≤ 5∧5-(t0+t1+l0+l1+aq ac 0 0+ad)≤ 3-ad∧t0+aq ac 0 0=b0+aq ac 1 0∧t1+aq ac 1 0=b1+aq ac 2 0∧l0+aq ac 0 0=r0+aq ac 0 1∧l1+aq ac 0 1=r1+aq ac 0 2):=by
   simp only [bf,eH];omega
 unfold bc;dsimp only;simp only [List.map_flatMap,List.map_map,Function.comp_def];have aX:∀ r c,ab ac r c≤ 1:=fun r c=>dp ac r c;have gU:∀ (c11 c01 c10:ℕ) (x:Bool × ℕ × ℕ),(c00_ok:c01=c10∨True)->x∈(if (Nat.beq c11 1&&Nat.beq c01 0&&Nat.beq c10 0)=true then
       [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)])->x.2.1≤ 1∧x.2.2≤ 1∧(x.2.1=1->c11=1∧c01=0∧c10=0)∧(x.2.2=1->c11=1∧c01=0∧c10=0):=by
   intro c11 c01 c10 ⟨sg,r1,r2⟩ _ hx;split_ifs at hx with h
   . simp only [Bool.and_eq_true,Nat.beq_eq] at h
     simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hx;rcases hx with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp [h.1.1,h.1.2,h.2]
   . simp only [List.mem_singleton,Prod.mk.injEq] at hx
     rcases hx with ⟨_,rfl,rfl⟩;simp
 have db:∀ (c00 c01 c10 c11 r1:ℕ),c00≤ 1->c01≤ 1->c10≤ 1->c11≤ 1->r1≤ 1->(c00=c01∨c00=c10)->(r1=1->c11=1∧c01=0∧c10=0)->bU (ai (cB c01 c11 (if (!Nat.beq c01 c00&&!Nat.beq c01 c11)=true then 1 else 0) r1))=(c01==1,c11==1,!((c01==1)==(c00==1))&&!((c01==1)==(c11==1)),r1==1):=by
   intro c00 c01 c10 c11 r1 h00 h01 kM eA hr1 oq hr1_imp;rw [jN c01 c11 _ r1 h01 eA (by split_ifs <;> omega) hr1
     (fun h=>by split_ifs at h with hn;exact fun heq=>by simp [heq] at hn)
     (fun h=>by
       obtain ⟨h1,h2,h3⟩:=hr1_imp h;refine ⟨h2,h1,?_⟩;have hc00':c00=0:=by omega
       simp [h1,h2,hc00'])]
   rw [jS c01 c00 c11 h01 h00 eA]
 have k3:=il mT mB mL mR sT sB sL sR
 set c00:=ab ac 0 0==1;set c01:=ab ac 0 1==1
 set c02:=ab ac 0 2==1;set c03:=ab ac 0 3==1
 set c10:=ab ac 1 0==1;set c11:=ab ac 1 1==1
 set c12:=ab ac 1 2==1;set c13:=ab ac 1 3==1
 set c20:=ab ac 2 0==1;set c21:=ab ac 2 1==1
 set c22:=ab ac 2 2==1;set c23:=ab ac 2 3==1
 set c30:=ab ac 3 0==1;set c31:=ab ac 3 1==1
 set c32:=ab ac 3 2==1;set c33:=ab ac 3 3==1
 set Pbase:Prop:=t0+t1+l0+l1+aq ac 0 0+ad+dK mT mB mL mR sT sB sL sR=5∧dK mT mB mL mR sT sB sL sR≤ 3-ad∧t0+aq ac 0 0=b0+aq ac 1 0∧t1+aq ac 1 0=b1+aq ac 2 0∧l0+aq ac 0 0=r0+aq ac 0 1∧l1+aq ac 0 1=r1+aq ac 0 2∧aO c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) mT sT∧aO c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) mB sB∧aO c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) mL sL∧aO c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) mR sR∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,ck _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,ck _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,ck _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,ck _⟩).2.2=true)
 set oTL:=if (Nat.beq (ab ac 1 1) 1&&Nat.beq (ab ac 0 1) 0&&Nat.beq (ab ac 1 0) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oTR:=if (Nat.beq (ab ac 1 2) 1&&Nat.beq (ab ac 0 2) 0&&Nat.beq (ab ac 1 3) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oBL:=if (Nat.beq (ab ac 2 1) 1&&Nat.beq (ab ac 3 1) 0&&Nat.beq (ab ac 2 0) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 set oBR:=if (Nat.beq (ab ac 2 2) 1&&Nat.beq (ab ac 3 2) 0&&Nat.beq (ab ac 2 3) 0)=true then
     [(true,1,0),(true,0,1),(false,1,1)] else [(true,0,0)]
 let Fterm:(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->(Bool × ℕ × ℕ)->ℤ:=fun x1 x2 x3 x4=>
     let (s1,tL1,lT1):=x1;let (s2,tR1,rT1):=x2
        let (s3,bL1,lB1):=x3;let (s4,bR1,rB1):=x4
        let c:cg:=⟨er (er s1 s2) (er s3 s4),1,aq ac 0 0,Nat.sub (Nat.add 5 (aq ac 0 0)) (aq ac 1 0),Nat.sub (Nat.add 5 (aq ac 1 0)) (aq ac 2 0),Nat.sub (Nat.add 5 (aq ac 0 0)) (aq ac 0 1),Nat.sub (Nat.add 5 (aq ac 0 1)) (aq ac 0 2),cB (ab ac 0 1) (ab ac 1 1) (if (!Nat.beq (ab ac 0 1) (ab ac 0 0)&&!Nat.beq (ab ac 0 1) (ab ac 1 1))=true then 1 else 0) tL1,cB (ab ac 0 2) (ab ac 1 2) (if (!Nat.beq (ab ac 0 2) (ab ac 0 3)&&!Nat.beq (ab ac 0 2) (ab ac 1 2))=true then 1 else 0) tR1,cB (ab ac 3 1) (ab ac 2 1) (if (!Nat.beq (ab ac 3 1) (ab ac 3 0)&&!Nat.beq (ab ac 3 1) (ab ac 2 1))=true then 1 else 0) bL1,cB (ab ac 3 2) (ab ac 2 2) (if (!Nat.beq (ab ac 3 2) (ab ac 3 3)&&!Nat.beq (ab ac 3 2) (ab ac 2 2))=true then 1 else 0) bR1,cB (ab ac 1 0) (ab ac 1 1) (if (!Nat.beq (ab ac 1 0) (ab ac 0 0)&&!Nat.beq (ab ac 1 0) (ab ac 1 1))=true then 1 else 0) lT1,cB (ab ac 2 0) (ab ac 2 1) (if (!Nat.beq (ab ac 2 0) (ab ac 3 0)&&!Nat.beq (ab ac 2 0) (ab ac 2 1))=true then 1 else 0) lB1,cB (ab ac 1 3) (ab ac 1 2) (if (!Nat.beq (ab ac 1 3) (ab ac 0 3)&&!Nat.beq (ab ac 1 3) (ab ac 1 2))=true then 1 else 0) rT1,cB (ab ac 2 3) (ab ac 2 2) (if (!Nat.beq (ab ac 2 3) (ab ac 3 3)&&!Nat.beq (ab ac 2 3) (ab ac 2 2))=true then 1 else 0) rB1⟩
        (if c.pos then (1:ℤ) else -1)*if t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+c.cs00+ad≤ 5∧5-(t0+t1+l0+l1+c.cs00+ad)≤ 3-ad∧t0+c.dt0p=b0+5∧t1+c.dt1p=b1+5∧l0+c.dl0p=r0+5∧l1+c.dl1p=r1+5∧b0+b1≤ 5∧r0+r1≤ 5 then
          ∑ i0:Fin 4,∑ i1:Fin 4,∑ i2:Fin 4,∑ i3:Fin 4,if bC i0+bC i1+bC i2+bC i3+aj mT sT+aj mB sB+aj mL sL+aj mR sR=5-(t0+t1+l0+l1+c.cs00+ad)∧af (ai c.brTL) (ai c.brTR) (bQ i0) (bQ i1) mT sT=true∧af (ai c.brBL) (ai c.brBR) (bQ i3) (bQ i2) mB sB=true∧af (ai c.brLT) (ai c.brLB) (bS i0) (bS i3) mL sL=true∧af (ai c.brRT) (ai c.brRB) (bS i1) (bS i2) mR sR=true
            then cX i0*cX i1*cX i2*cX i3 else 0
        else 0
 rw [show _=(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>Fterm x1 x2 x3 x4).sum from rfl]
 by_cases hPb:Pbase
 . have mi:∀ x1∈oTL,∀ x2∈oTR,∀ x3∈oBL,∀ x4∈oBR,Fterm x1 x2 x3 x4=((if x1.1 then (1:ℤ) else -1)*if (x1.2.1=1->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x1.2.2=1->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x2.1 then (1:ℤ) else -1)*if (x2.2.1=1->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x2.2.2=1->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x3.1 then (1:ℤ) else -1)*if (x3.2.1=1->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x3.2.2=1->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)*((if x4.1 then (1:ℤ) else -1)*if (x4.2.1=1->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x4.2.2=1->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0):=by
     rintro ⟨s1,tL1,lT1⟩ hx1 ⟨s2,tR1,rT1⟩ hx2 ⟨s3,bL1,lB1⟩ hx3 ⟨s4,bR1,rB1⟩ hx4;have h1:=gU (ab ac 1 1) (ab ac 0 1) (ab ac 1 0) _ (Or.inr trivial) hx1;have h2:=gU (ab ac 1 2) (ab ac 0 2) (ab ac 1 3) _ (Or.inr trivial) hx2;have h3:=gU (ab ac 2 1) (ab ac 3 1) (ab ac 2 0) _ (Or.inr trivial) hx3;have h4:=gU (ab ac 2 2) (ab ac 3 2) (ab ac 2 3) _ (Or.inr trivial) hx4;dsimp only [Fterm];rw [if_pos (l8.mpr ⟨by omega,by omega,hPb.2.2.1,hPb.2.2.2.1,hPb.2.2.2.2.1,hPb.2.2.2.2.2.1⟩)];rw [k3];rw [db _ _ _ _ tL1 (aX 0 0) (aX 0 1) (aX 1 0) (aX 1 1) h1.1 cG.1 h1.2.2.1];rw [db _ _ _ _ tR1 (aX 0 3) (aX 0 2) (aX 1 3) (aX 1 2) h2.1 cG.2.1 h2.2.2.1];rw [db _ _ _ _ bL1 (aX 3 0) (aX 3 1) (aX 2 0) (aX 2 1) h3.1 cG.2.2.1 h3.2.2.1];rw [db _ _ _ _ bR1 (aX 3 3) (aX 3 2) (aX 2 3) (aX 2 2) h4.1 cG.2.2.2 h4.2.2.1];rw [db _ _ _ _ lT1 (aX 0 0) (aX 1 0) (aX 0 1) (aX 1 1) h1.2.1 cG.1.symm
       (fun h=>let ⟨a,b,c⟩:=h1.2.2.2 h;⟨a,c,b⟩)]
     rw [db _ _ _ _ lB1 (aX 3 0) (aX 2 0) (aX 3 1) (aX 2 1) h3.2.1 cG.2.2.1.symm
       (fun h=>let ⟨a,b,c⟩:=h3.2.2.2 h;⟨a,c,b⟩)]
     rw [db _ _ _ _ rT1 (aX 0 3) (aX 1 3) (aX 0 2) (aX 1 2) h2.2.1 cG.2.1.symm
       (fun h=>let ⟨a,b,c⟩:=h2.2.2.2 h;⟨a,c,b⟩)]
     rw [db _ _ _ _ rB1 (aX 3 3) (aX 2 3) (aX 3 2) (aX 2 2) h4.2.1 cG.2.2.2.symm
       (fun h=>let ⟨a,b,c⟩:=h4.2.2.2 h;⟨a,c,b⟩)]
     dsimp only;rw [j4 s1 s2 s3 s4]
     have eA:(tL1==1)=true->(ab ac 1 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h1.2.2.1 h).1]
     have es:(tR1==1)=true->(ab ac 1 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h2.2.2.1 h).1]
     have j8:(bL1==1)=true->(ab ac 2 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h3.2.2.1 h).1]
     have jw:(bR1==1)=true->(ab ac 2 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h4.2.2.1 h).1]
     have h11':(lT1==1)=true->(ab ac 1 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h1.2.2.2 h).1]
     have h21':(lB1==1)=true->(ab ac 2 1==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h3.2.2.2 h).1]
     have h12':(rT1==1)=true->(ab ac 1 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h2.2.2.2 h).1]
     have h22':(rB1==1)=true->(ab ac 2 2==1)=true:=fun h=>by
       rw [beq_iff_eq] at h;simp [(h4.2.2.2 h).1]
     have ls:∀ (a1 a2 a3 a4 b1 b2 b3 b4:ℤ),(a1*b1)*(a2*b2)*(a3*b3)*(a4*b4)=(a1*a2*a3*a4)*(b1*b2*b3*b4):=by
       intros;ring
     rw [ls,jQ]
     congr 1
     refine if_congr ?_ rfl rfl;constructor
     . rintro ⟨_,_,_,_,_,rTL,rTR,rBL,rBR,rLT,rLB,rRT,rRB,_⟩
       exact ⟨⟨fun e=>by have:=rTL (beq_iff_eq.mpr e);rwa [eA (beq_iff_eq.mpr e)] at this,fun e=>by have:=rLT (beq_iff_eq.mpr e);rwa [h11' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rTR (beq_iff_eq.mpr e);rwa [es (beq_iff_eq.mpr e)] at this,fun e=>by have:=rRT (beq_iff_eq.mpr e);rwa [h12' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rBL (beq_iff_eq.mpr e);rwa [j8 (beq_iff_eq.mpr e)] at this,fun e=>by have:=rLB (beq_iff_eq.mpr e);rwa [h21' (beq_iff_eq.mpr e)] at this⟩,⟨fun e=>by have:=rBR (beq_iff_eq.mpr e);rwa [jw (beq_iff_eq.mpr e)] at this,fun e=>by have:=rRB (beq_iff_eq.mpr e);rwa [h22' (beq_iff_eq.mpr e)] at this⟩⟩
     . rintro ⟨hq1,hq2,hq3,hq4⟩
       exact ⟨by omega,hPb.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.2.1,fun h=>by rw [eA h];exact hq1.1 (beq_iff_eq.mp h),fun h=>by rw [es h];exact hq2.1 (beq_iff_eq.mp h),fun h=>by rw [j8 h];exact hq3.1 (beq_iff_eq.mp h),fun h=>by rw [jw h];exact hq4.1 (beq_iff_eq.mp h),fun h=>by rw [h11' h];exact hq1.2 (beq_iff_eq.mp h),fun h=>by rw [h21' h];exact hq3.2 (beq_iff_eq.mp h),fun h=>by rw [h12' h];exact hq2.2 (beq_iff_eq.mp h),fun h=>by rw [h22' h];exact hq4.2 (beq_iff_eq.mp h),hPb.2.2.2.2.2.2.2.2.2.2⟩
   have nR:(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>Fterm x1 x2 x3 x4)=(oTL.flatMap fun x1=>oTR.flatMap fun x2=>oBL.flatMap fun x3=>oBR.map fun x4=>((if x1.1 then (1:ℤ) else -1)*if (x1.2.1=1->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x1.2.2=1->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x2.1 then (1:ℤ) else -1)*if (x2.2.1=1->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x2.2.2=1->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true) then 1 else 0)*((if x3.1 then (1:ℤ) else -1)*if (x3.2.1=1->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true)∧(x3.2.2=1->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)*((if x4.1 then (1:ℤ) else -1)*if (x4.2.1=1->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true)∧(x4.2.2=1->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true) then 1 else 0)):=by
     refine List.flatMap_congr fun x1 hx1=>List.flatMap_congr fun x2 hx2=>List.flatMap_congr fun x3 hx3=>List.map_congr_left fun x4 hx4=>mi x1 hx1 x2 hx2 x3 hx3 x4 hx4
   rw [nR,fX];rw [ft _ _ _ _ _ (aX 1 1) (aX 0 1) (aX 1 0)];rw [ft _ _ _ _ _ (aX 1 2) (aX 0 2) (aX 1 3)];rw [ft _ _ _ _ _ (aX 2 1) (aX 3 1) (aX 2 0)];rw [ft _ _ _ _ _ (aX 2 2) (aX 3 2) (aX 2 3)]
   have he1:(ab ac 1 1=1->ab ac 0 1=1∨ab ac 1 0=1∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true)↔(c11=true->c01=true∨c10=true∨(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true):=by
     simp [c11,c01,c10,beq_iff_eq]
   have he2:(ab ac 1 2=1->ab ac 0 2=1∨ab ac 1 3=1∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true)↔(c12=true->c02=true∨c13=true∨(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true):=by
     simp [c12,c02,c13,beq_iff_eq]
   have he3:(ab ac 2 1=1->ab ac 3 1=1∨ab ac 2 0=1∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true)↔(c21=true->c31=true∨c20=true∨(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true):=by
     simp [c21,c31,c20,beq_iff_eq]
   have he4:(ab ac 2 2=1->ab ac 3 2=1∨ab ac 2 3=1∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true)↔(c22=true->c32=true∨c23=true∨(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true):=by
     simp [c22,c32,c23,beq_iff_eq]
   simp only [he1,he2,he3,he4];unfold ds;simp only [gV,true_and];rw [jQ];refine if_congr ?_ rfl rfl;exact ⟨fun ⟨h1,h2,h3,h4⟩=>⟨hPb.1,hPb.2.1,hPb.2.2.1,hPb.2.2.2.1,hPb.2.2.2.2.1,hPb.2.2.2.2.2.1,hPb.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.1,hPb.2.2.2.2.2.2.2.2.2.1,h1,h2,h3,h4,hPb.2.2.2.2.2.2.2.2.2.2⟩,fun ⟨_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩=>⟨h1,h2,h3,h4⟩⟩
 ·
   have mJ:¬ ds ac mT mB mL mR sT sB sL sR ad:=by
     intro h;apply hPb;unfold ds at h;rcases h with ⟨_,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,_,_,_,_,rest⟩;exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,rest⟩
   rw [if_neg mJ]
   have j3:∀ x1∈oTL,∀ x2∈oTR,∀ x3∈oBL,∀ x4∈oBR,Fterm x1 x2 x3 x4=0:=by
     rintro ⟨s1,tL1,lT1⟩ hx1 ⟨s2,tR1,rT1⟩ hx2 ⟨s3,bL1,lB1⟩ hx3 ⟨s4,bR1,rB1⟩ hx4;have h1:=gU (ab ac 1 1) (ab ac 0 1) (ab ac 1 0) _ (Or.inr trivial) hx1;have h2:=gU (ab ac 1 2) (ab ac 0 2) (ab ac 1 3) _ (Or.inr trivial) hx2;have h3:=gU (ab ac 2 1) (ab ac 3 1) (ab ac 2 0) _ (Or.inr trivial) hx3;have h4:=gU (ab ac 2 2) (ab ac 3 2) (ab ac 2 3) _ (Or.inr trivial) hx4;dsimp only [Fterm]
     by_cases ha:t0< 6∧t1< 6∧b0< 6∧b1< 6∧l0< 6∧l1< 6∧r0< 6∧r1< 6∧t0+t1+l0+l1+aq ac 0 0+ad≤ 5∧5-(t0+t1+l0+l1+aq ac 0 0+ad)≤ 3-ad∧t0+Nat.sub (Nat.add 5 (aq ac 0 0)) (aq ac 1 0)=b0+5∧t1+Nat.sub (Nat.add 5 (aq ac 1 0)) (aq ac 2 0)=b1+5∧l0+Nat.sub (Nat.add 5 (aq ac 0 0)) (aq ac 0 1)=r0+5∧l1+Nat.sub (Nat.add 5 (aq ac 0 1)) (aq ac 0 2)=r1+5∧b0+b1≤ 5∧r0+r1≤ 5
     . rw [if_pos ha,k3]
       rw [db _ _ _ _ tL1 (aX 0 0) (aX 0 1) (aX 1 0) (aX 1 1) h1.1 cG.1 h1.2.2.1];rw [db _ _ _ _ tR1 (aX 0 3) (aX 0 2) (aX 1 3) (aX 1 2) h2.1 cG.2.1 h2.2.2.1];rw [db _ _ _ _ bL1 (aX 3 0) (aX 3 1) (aX 2 0) (aX 2 1) h3.1 cG.2.2.1 h3.2.2.1];rw [db _ _ _ _ bR1 (aX 3 3) (aX 3 2) (aX 2 3) (aX 2 2) h4.1 cG.2.2.2 h4.2.2.1];rw [db _ _ _ _ lT1 (aX 0 0) (aX 1 0) (aX 0 1) (aX 1 1) h1.2.1 cG.1.symm
         (fun h=>let ⟨a,b,c⟩:=h1.2.2.2 h;⟨a,c,b⟩)]
       rw [db _ _ _ _ lB1 (aX 3 0) (aX 2 0) (aX 3 1) (aX 2 1) h3.2.1 cG.2.2.1.symm
         (fun h=>let ⟨a,b,c⟩:=h3.2.2.2 h;⟨a,c,b⟩)]
       rw [db _ _ _ _ rT1 (aX 0 3) (aX 1 3) (aX 0 2) (aX 1 2) h2.2.1 cG.2.1.symm
         (fun h=>let ⟨a,b,c⟩:=h2.2.2.2 h;⟨a,c,b⟩)]
       rw [db _ _ _ _ rB1 (aX 3 3) (aX 2 3) (aX 3 2) (aX 2 2) h4.2.1 cG.2.2.2.symm
         (fun h=>let ⟨a,b,c⟩:=h4.2.2.2 h;⟨a,c,b⟩)]
       dsimp only;have nE:(if dK mT mB mL mR sT sB sL sR=5-(t0+t1+l0+l1+aq ac 0 0+ad)∧aO (ab ac 0 1==1) (ab ac 1 1==1)
             (!(ab ac 0 1==1)==(ab ac 0 0==1)&&!(ab ac 0 1==1)==(ab ac 1 1==1))
             (ab ac 0 2==1) (ab ac 1 2==1)
             (!(ab ac 0 2==1)==(ab ac 0 3==1)&&!(ab ac 0 2==1)==(ab ac 1 2==1)) mT sT∧aO (ab ac 3 1==1) (ab ac 2 1==1)
             (!(ab ac 3 1==1)==(ab ac 3 0==1)&&!(ab ac 3 1==1)==(ab ac 2 1==1))
             (ab ac 3 2==1) (ab ac 2 2==1)
             (!(ab ac 3 2==1)==(ab ac 3 3==1)&&!(ab ac 3 2==1)==(ab ac 2 2==1)) mB sB∧aO (ab ac 1 0==1) (ab ac 1 1==1)
             (!(ab ac 1 0==1)==(ab ac 0 0==1)&&!(ab ac 1 0==1)==(ab ac 1 1==1))
             (ab ac 2 0==1) (ab ac 2 1==1)
             (!(ab ac 2 0==1)==(ab ac 3 0==1)&&!(ab ac 2 0==1)==(ab ac 2 1==1)) mL sL∧aO (ab ac 1 3==1) (ab ac 1 2==1)
             (!(ab ac 1 3==1)==(ab ac 0 3==1)&&!(ab ac 1 3==1)==(ab ac 1 2==1))
             (ab ac 2 3==1) (ab ac 2 2==1)
             (!(ab ac 2 3==1)==(ab ac 3 3==1)&&!(ab ac 2 3==1)==(ab ac 2 2==1)) mR sR∧((tL1==1)=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ac 1 1==1))∧((tR1==1)=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=(ab ac 1 2==1))∧((bL1==1)=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ac 2 1==1))∧((bR1==1)=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=(ab ac 2 2==1))∧((lT1==1)=true->(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ac 1 1==1))∧((lB1==1)=true->(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=(ab ac 2 1==1))∧((rT1==1)=true->(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=(ab ac 1 2==1))∧((rB1==1)=true->(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=(ab ac 2 2==1))∧(sT ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sT ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨0,Nat.zero_lt_succ _⟩).2.2∧((sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.2=true->(sT ⟨mT.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sT ⟨mT.length,ck _⟩).2.2=true∨(sR ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.2=true->(sB ⟨mB.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sB ⟨mB.length,ck _⟩).2.2=true∨(sR ⟨mR.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sR ⟨mR.length,ck _⟩).2.2=true)∧(sB ⟨0,Nat.zero_lt_succ _⟩).2.2=(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.2∧((sB ⟨0,Nat.zero_lt_succ _⟩).2.2=true->(sB ⟨0,Nat.zero_lt_succ _⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨mL.length+1,Nat.lt_succ_self _⟩).2.1=true∨(sL ⟨mL.length,ck _⟩).2.2=true)
           then (1:ℤ) else 0)=0:=by
         rw [if_neg];rintro ⟨htc',mT',mB',mL',mR',_,_,_,_,_,_,_,_,rest⟩;apply hPb;have ha':=l8.mp ha;exact ⟨by omega,by omega,ha'.2.2.1,ha'.2.2.2.1,ha'.2.2.2.2.1,ha'.2.2.2.2.2,mT',mB',mL',mR',rest⟩
       rw [nE,mul_zero]
     . rw [if_neg ha,mul_zero]
   have oh:∀ (L:List ℤ),(∀ x∈L,x=0)->L.sum=0:=by
     intro L hL;induction L with | nil=>rfl | cons a l ih=>simp [hL a (by simp),ih fun x hx=>hL x (by simp [hx])]
   apply oh;intro z hz;simp only [List.mem_flatMap,List.mem_map] at hz;rcases hz with ⟨x1,hx1,x2,hx2,x3,hx3,x4,hx4,rfl⟩;exact j3 x1 hx1 x2 hx2 x3 hx3 x4 hx4
open scoped Classical in
lemma eC
   (hcm:(List.range 65536).filter ax=bj)
   (mT mB mL mR:List aC) (ad:ℕ) :
   aJ (aE mT) (aE mB) (aE mL) (aE mR) ad=∑ ac∈range 65536,∑ sT:Fin (mT.length+2)->Bool × Bool × Bool,∑ sB:Fin (mB.length+2)->Bool × Bool × Bool,∑ sL:Fin (mL.length+2)->Bool × Bool × Bool,∑ sR:Fin (mR.length+2)->Bool × Bool × Bool,if ds ac mT mB mL mR sT sB sL sR ad then
         ((ap mT sT*ap mB sB*ap mL sL*ap mR sR:ℕ):ℤ)
       else 0:=by
 unfold aJ;rw [← hcm]
 have mO:∀ (l:List ℕ) (f:ℕ->ℤ),((l.filter ax).map f).sum=(l.map fun m=>if ax m=true then f m else 0).sum:=by
   intro l f;induction l with
   | nil=>simp
   | cons a l ih=>
       simp only [List.filter_cons,List.map_cons,List.sum_cons]
       cases ax a <;> simp [ih]
 rw [mO]
 have nt:∀ (n:ℕ) (f:ℕ->ℤ),((List.range n).map f).sum=∑ m∈range n,f m:=by
   intro n f;induction n with
   | zero=>simp
   | succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp
 rw [nt];refine sum_congr rfl fun ac _=>?_
 by_cases hv:ax ac=true
 . rw [if_pos hv,fY ac hv mT mB mL mR ad]
 . rw [if_neg hv];symm
   refine sum_eq_zero fun sT _=>sum_eq_zero fun sB _=>sum_eq_zero fun sL _=>sum_eq_zero fun sR _=>?_;rw [if_neg];intro h;exact hv h.1
def ae {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   Fin a->Bool × Bool × Bool:=fun i=>s (Fin.cast h i)
lemma jj {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   am (ae h s)=am s:=by
 unfold am ae;exact Fintype.sum_equiv (finCongr h) _ _ (fun _=>rfl)
lemma jk {a b:ℕ} (h:a=b) (s:Fin b->Bool × Bool × Bool) :
   al (ae h s)=al s:=by
 unfold al ae;exact Fintype.sum_equiv (finCongr h) _ _ (fun _=>rfl)
def ag (m:ℕ) (i:Fin 4):Fin (m+4):=match i.val with
 | 0=>⟨0,by omega⟩
 | 1=>⟨1,by omega⟩
 | 2=>⟨m+2,bN m⟩
 | _=>⟨m+3,Nat.lt_succ_self _⟩
def ak {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):ℕ:=fL fun r c=>if hr:r< 4 then if hc:c< 4 then (g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat else 0 else 0
lemma hX {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):ak g< 65536:=by
 unfold ak fL;dsimp only;have hb:∀ (r c:ℕ),(if hr:r< 4 then if hc:c< 4 then
     (g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat else 0 else 0)≤ 1:=by
   intro r c;split_ifs
   . cases g _ _ <;> decide
   . omega
   . omega
 have:=hb 0 0;have:=hb 0 1;have:=hb 0 2;have:=hb 0 3;have:=hb 1 0;have:=hb 1 1;have:=hb 1 2;have:=hb 1 3;have:=hb 2 0;have:=hb 2 1;have:=hb 2 2;have:=hb 2 3;have:=hb 3 0;have:=hb 3 1;have:=hb 3 2;have:=hb 3 3;omega
lemma dN {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   ab (ak g) r c=(g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat:=by
 unfold ak;rw [hO _ hr hc]
 . simp [hr,hc]
 . intro r' hr' c' hc';simp only [hr',hc',↓reduceDIte];cases g _ _ <;> decide
lemma as {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   {r c:ℕ} (hr:r< 4) (hc:c< 4) :
   (ab (ak g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=by
 rw [dN g hr hc]
 cases g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩) <;> rfl
lemma gh {ac:ℕ} (hm:ac< 65536) :
   fL (fun r c=>ab ac r c)=ac:=by
 unfold fL ab lX;simp only [bf,dI,im,io];omega
def aZ {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun j=>(g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+2,by omega⟩,g ⟨1,cb _⟩ ⟨j.val+2,by omega⟩,g ⟨2,aD _⟩ ⟨j.val+2,by omega⟩)
def bi {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun j=>(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val+2,by omega⟩,g ⟨m+2,bN m⟩ ⟨j.val+2,by omega⟩,g ⟨m+1,aM m⟩ ⟨j.val+2,by omega⟩)
def bl {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun i=>(g ⟨i.val+2,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩,g ⟨i.val+2,by omega⟩ ⟨1,cb _⟩,g ⟨i.val+2,by omega⟩ ⟨2,aD _⟩)
def bo {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Fin m->Bool × Bool × Bool:=fun i=>(g ⟨i.val+2,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩,g ⟨i.val+2,by omega⟩ ⟨m+2,bN m⟩,g ⟨i.val+2,by omega⟩ ⟨m+1,aM m⟩)
def az {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool):Finset (ℕ × ℕ):=(range (m-2) ×ˢ range (m-2)).filter fun p=>if h:p.1+3< m+4∧p.2+3< m+4 then g ⟨p.1+3,h.1⟩ ⟨p.2+3,h.2⟩=true else False
lemma aY {m:ℕ} {g:Fin (m+4)->Fin (m+4)->Bool} {p:ℕ × ℕ} :
   p∈az g↔p.1< m-2∧p.2< m-2∧∃ (h1:p.1+3< m+4) (h2:p.2+3< m+4),g ⟨p.1+3,h1⟩ ⟨p.2+3,h2⟩=true:=by
 unfold az;simp only [mem_filter,mem_product,mem_range];constructor
 . rintro ⟨⟨h1,h2⟩,hg⟩
   have hlt:p.1+3< m+4∧p.2+3< m+4:=by omega
   rw [dif_pos hlt] at hg;exact ⟨h1,h2,hlt.1,hlt.2,hg⟩
 . rintro ⟨h1,h2,hlt1,hlt2,hg⟩
   exact ⟨⟨h1,h2⟩,by rw [dif_pos ⟨hlt1,hlt2⟩];exact hg⟩
def eO {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool):ℕ:=(g ⟨2,aD _⟩ ⟨2,aD _⟩).toNat+(g ⟨2,aD _⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨2,aD _⟩).toNat+(∑ k:Fin (m-2),(g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩).toNat)+(∑ k:Fin (m-2),(g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩).toNat)+(∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩).toNat)+(∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩).toNat)
def bu (m:ℕ) (hm:2≤ m) (ac:ℕ)
   (sT sB sL sR:Fin m->Bool × Bool × Bool) (S:Finset (ℕ × ℕ)) :
   Fin (m+4)->Fin (m+4)->Bool:=fun r c=>if hr0:r.val=0 then
   if hc0:c.val=0 then ab ac 0 0==1
   else if hc1:c.val=1 then ab ac 0 1==1
   else if hc2:c.val=m+2 then ab ac 0 2==1
   else if hc3:c.val=m+3 then ab ac 0 3==1
   else (sT ⟨c.val-2,by omega⟩).1
 else if hr1:r.val=1 then
   if hc0:c.val=0 then ab ac 1 0==1
   else if hc1:c.val=1 then ab ac 1 1==1
   else if hc2:c.val=m+2 then ab ac 1 2==1
   else if hc3:c.val=m+3 then ab ac 1 3==1
   else (sT ⟨c.val-2,by omega⟩).2.1
 else if hr2:r.val=m+2 then
   if hc0:c.val=0 then ab ac 2 0==1
   else if hc1:c.val=1 then ab ac 2 1==1
   else if hc2:c.val=m+2 then ab ac 2 2==1
   else if hc3:c.val=m+3 then ab ac 2 3==1
   else (sB ⟨c.val-2,by omega⟩).2.1
 else if hr3:r.val=m+3 then
   if hc0:c.val=0 then ab ac 3 0==1
   else if hc1:c.val=1 then ab ac 3 1==1
   else if hc2:c.val=m+2 then ab ac 3 2==1
   else if hc3:c.val=m+3 then ab ac 3 3==1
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
lemma g3 {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   bu m hm (ak g) (aZ g) (bi g) (bl g) (bo g) (az g)=g:=by
 funext r c;unfold bu aZ bi bl bo;have hrlt:=r.isLt;have hclt:=c.isLt
 by_cases hr0:r.val=0
 . rw [dif_pos hr0]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr0])) (Fin.ext (by simp [ag,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr0])) (Fin.ext (by simp [ag,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr0])) (Fin.ext (by simp [ag,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr0])) (Fin.ext (by simp [ag,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr0];by_cases hr1:r.val=1
 . rw [dif_pos hr1]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr1])) (Fin.ext (by simp [ag,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr1])) (Fin.ext (by simp [ag,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr1])) (Fin.ext (by simp [ag,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr1])) (Fin.ext (by simp [ag,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext hr1.symm) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr1];by_cases hr2:r.val=m+2
 . rw [dif_pos hr2]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr2])) (Fin.ext (by simp [ag,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr2])) (Fin.ext (by simp [ag,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr2])) (Fin.ext (by simp [ag,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr2])) (Fin.ext (by simp [ag,hc3]))
   rw [dif_neg hc3];dsimp only;exact congrArg₂ g (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
 rw [dif_neg hr2];by_cases hr3:r.val=m+3
 . rw [dif_pos hr3]
   by_cases hc0:c.val=0;· rw [dif_pos hc0,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr3])) (Fin.ext (by simp [ag,hc0]))
   rw [dif_neg hc0];by_cases hc1:c.val=1;· rw [dif_pos hc1,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr3])) (Fin.ext (by simp [ag,hc1]))
   rw [dif_neg hc1];by_cases hc2:c.val=m+2;· rw [dif_pos hc2,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr3])) (Fin.ext (by simp [ag,hc2]))
   rw [dif_neg hc2];by_cases hc3:c.val=m+3;· rw [dif_pos hc3,as g (by omega) (by omega)];exact congrArg₂ g (Fin.ext (by simp [ag,hr3])) (Fin.ext (by simp [ag,hc3]))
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
 . rw [hg,decide_eq_true_iff,aY]
   refine ⟨by omega,by omega,by omega,by omega,?_⟩
   convert hg using 2 <;> (ext;dsimp;omega)
 . have hgf:g r c=false:=by cases h:g r c <;> simp_all
   rw [hgf,decide_eq_false_iff_not,aY];rintro ⟨_,_,_,_,hgt⟩
   have:g r c=true:=by convert hgt using 2 <;> (ext;dsimp;omega)
   rw [hgf] at this;cases this
lemma cQ {m:ℕ} (hm:2≤ m) {ac:ℕ} (nX:ac< 65536)
   (sT sB sL sR:Fin m->Bool × Bool × Bool) (S:Finset (ℕ × ℕ))
   (hS:∀ p∈S,p.1< m-2∧p.2< m-2)
   (hTL:(sT ⟨0,by omega⟩).2.2=(sL ⟨0,by omega⟩).2.2)
   (hTR:(sT ⟨m-1,by omega⟩).2.2=(sR ⟨0,by omega⟩).2.2)
   (hBR:(sB ⟨m-1,by omega⟩).2.2=(sR ⟨m-1,by omega⟩).2.2)
   (hBL:(sB ⟨0,by omega⟩).2.2=(sL ⟨m-1,by omega⟩).2.2) :
   let g:=bu m hm ac sT sB sL sR S
   ak g=ac∧aZ g=sT∧bi g=sB∧bl g=sL∧bo g=sR∧az g=S:=by
 intro g
 have d7:∀ r< 4,∀ c< 4,ab (ak g) r c=ab ac r c:=by
   intro r hr c hc;rw [dN g hr hc];have hle:=dp ac r c
   have nn:g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)=(ab ac r c==1):=by
     have jX:∀ (a:ℕ) (c':Fin 4)
         (f:(ag m c').val≠0->(ag m c').val≠1->(ag m c').val≠m+2->(ag m c').val≠m+3->Bool),(if hc0:(ag m c').val=0 then ab ac a 0==1
          else if hc1:(ag m c').val=1 then ab ac a 1==1
          else if hc2:(ag m c').val=m+2 then ab ac a 2==1
          else if hc3:(ag m c').val=m+3 then ab ac a 3==1
          else f hc0 hc1 hc2 hc3)=(ab ac a c'.val==1):=by
       intro a c' f;rcases c' with ⟨cv,hcv⟩
       interval_cases cv
       . rw [dif_pos (by rfl)]
       . rw [dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
       . rw [dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
       . rw [dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
     dsimp only [g,bu]
     interval_cases r
     . rw [dif_pos (by rfl)];exact jX 0 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [ag];omega),dif_pos (by rfl)];exact jX 1 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
       exact jX 2 ⟨c,hc⟩ (fun _ _ _ _=>_)
     . rw [dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_neg (by simp only [ag];omega),dif_pos (by rfl)]
       exact jX 3 ⟨c,hc⟩ (fun _ _ _ _=>_)
   rw [nn];interval_cases (ab ac r c) <;> rfl
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 . rw [← gh (hX g),← gh nX]
   unfold fL;simp only [d7 0 (by omega) 0 (by omega),d7 0 (by omega) 1 (by omega),d7 0 (by omega) 2 (by omega),d7 0 (by omega) 3 (by omega),d7 1 (by omega) 0 (by omega),d7 1 (by omega) 1 (by omega),d7 1 (by omega) 2 (by omega),d7 1 (by omega) 3 (by omega),d7 2 (by omega) 0 (by omega),d7 2 (by omega) 1 (by omega),d7 2 (by omega) 2 (by omega),d7 2 (by omega) 3 (by omega),d7 3 (by omega) 0 (by omega),d7 3 (by omega) 1 (by omega),d7 3 (by omega) 2 (by omega),d7 3 (by omega) 3 (by omega)]
 . funext j;have hj:=j.isLt
   ext
   . dsimp only [aZ,g,bu]
     rw [dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [aZ,g,bu]
     rw [dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [aZ,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
 . funext j;have hj:=j.isLt
   ext
   . dsimp only [bi,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bi,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_pos rfl,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     congr 1
   . dsimp only [bi,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
 . funext i;have hi:=i.isLt
   ext
   . dsimp only [bl,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bl,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bl,g,bu]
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
   . dsimp only [bo,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bo,g,bu]
     rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
     congr 1
   . dsimp only [bo,g,bu]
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
   rw [aY];constructor
   . rintro ⟨hr,hc,h1,h2,hg⟩
     dsimp only [g,bu] at hg;rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)] at hg;simp only [decide_eq_true_iff,Nat.add_sub_cancel] at hg;exact hg
   . intro gT
     have ⟨hr,hc⟩:=hS (r,c) gT;refine ⟨hr,hc,by omega,by omega,?_⟩;dsimp only [g,bu];rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)];simp [gT]
lemma fw {m:ℕ} (f:Fin (m+4)->ℕ) :
   (∑ i:Fin (m+4),f i)=f ⟨0,by omega⟩+f ⟨1,by omega⟩+f ⟨m+2,bN m⟩+f ⟨m+3,Nat.lt_succ_self _⟩+∑ j:Fin m,f ⟨j.val+2,by omega⟩:=by
 have h1:(univ:Finset (Fin (m+4)))=insert ⟨0,by omega⟩ (insert ⟨1,by omega⟩ (insert ⟨m+2,bN m⟩ (insert ⟨m+3,Nat.lt_succ_self _⟩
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
lemma jz {m:ℕ} (hm:2≤ m) (f:Fin m->ℕ) :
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
lemma dr {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   bX g=∑ i:Fin m,∑ j:Fin m,(g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat:=by
 unfold bX jv
 have h1:(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧g p.1 p.2=true)).card=∑ p:Fin (m+4) × Fin (m+4),if 2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2 then (g p.1 p.2).toNat else 0:=by
   rw [card_filter];refine sum_congr rfl fun p _=>?_
   by_cases h:2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2
   . cases g p.1 p.2 <;> simp [h]
   . rw [if_neg h,if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)]
 rw [h1,Fintype.sum_prod_type];rw [fw];have h0f:∀ j:Fin (m+4),(if 2≤ (0:ℕ)∧0< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨0,Nat.zero_lt_succ _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h1f:∀ j:Fin (m+4),(if 2≤ (1:ℕ)∧1< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨1,cb _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h2f:∀ j:Fin (m+4),(if 2≤ m+2∧m+2< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨m+2,bN m⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);have h3f:∀ j:Fin (m+4),(if 2≤ m+3∧m+3< m+2∧2≤ j.val∧j.val< m+2 then (g ⟨m+3,Nat.lt_succ_self _⟩ j).toNat else 0)=0:=fun j=>if_neg (by omega);simp only [h0f,h1f,h2f,h3f,sum_const_zero,zero_add];refine sum_congr rfl fun i _=>?_;rw [fw];have hi:=i.isLt;rw [if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega),if_neg (by dsimp only;try omega)];simp only [zero_add];refine sum_congr rfl fun j _=>?_;have hj:=j.isLt;rw [if_pos (by omega)]
lemma dY {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   bX g=eO hm g+(az g).card:=by
 rw [dr,jz hm]
 simp_rw [jz hm]
 have kK:(az g).card=∑ r:Fin (m-2),∑ c:Fin (m-2),(g ⟨r.val+3,by omega⟩ ⟨c.val+3,by omega⟩).toNat:=by
   unfold az
   have fU:((range (m-2) ×ˢ range (m-2)).filter fun p=>if h:p.1+3< m+4∧p.2+3< m+4 then g ⟨p.1+3,h.1⟩ ⟨p.2+3,h.2⟩=true else False).card=(univ.filter fun p:Fin (m-2) × Fin (m-2)=>g ⟨p.1.val+3,by omega⟩ ⟨p.2.val+3,by omega⟩=true).card:=by
     refine card_bij (fun p hp=>⟨⟨p.1,(mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1)⟩,⟨p.2,(mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2)⟩⟩) ?_ ?_ ?_
     . intro p hp
       have h1:=(mem_filter.mp hp).1;have h2:=(mem_filter.mp hp).2;simp only [mem_product,mem_range] at h1;have hlt:p.1+3< m+4∧p.2+3< m+4:=by omega
       rw [dif_pos hlt] at h2;simpa using h2
     . intro p1 _ p2 _ heq
       exact Prod.ext (congrArg Fin.val (Prod.mk.inj heq).1) (congrArg Fin.val (Prod.mk.inj heq).2)
     . intro q hq
       simp only [mem_filter,mem_univ,true_and] at hq;refine ⟨(q.1.val,q.2.val),?_,by ext <;> rfl⟩
       simp only [mem_filter,mem_product,mem_range];exact ⟨⟨q.1.isLt,q.2.isLt⟩,by rw [dif_pos (by omega)];exact hq⟩
   rw [fU,card_filter,Fintype.sum_prod_type];refine sum_congr rfl fun r _=>sum_congr rfl fun c _=>?_
   cases g ⟨r.val+3,by omega⟩ ⟨c.val+3,by omega⟩ <;> rfl
 rw [kK];simp only [sum_add_distrib];have hm1:m-1+2=m+1:=by omega
 have h02:(⟨0+2,by omega⟩:Fin (m+4))=⟨2,aD _⟩:=rfl;have hm1':(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aM m⟩:=Fin.ext hm1;have hk:∀ k:Fin (m-2),(⟨k.val+1+2,by omega⟩:Fin (m+4))=⟨k.val+3,by omega⟩:=fun _=>rfl;simp only [h02,hm1',hk];unfold eO;omega
lemma ja {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (a b:Fin 3) :
   (bq a b g).card=aq (ak g) a.val b.val+(match a.val with
      | 0=>am (aZ g)+al (aZ g)
      | 1=>al (aZ g)+al (bi g)
      | _=>al (bi g)+am (bi g))+(match b.val with
      | 0=>am (bl g)+al (bl g)
      | 1=>al (bl g)+al (bo g)
      | _=>al (bo g)+am (bo g))+bX g:=by
 unfold bq;have h1:(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)∧g p.1 p.2=true)).card=∑ p:Fin (m+4) × Fin (m+4),if a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)
       then (g p.1 p.2).toNat else 0:=by
   rw [card_filter];refine sum_congr rfl fun p _=>?_
   by_cases h:a.val≤ p.1.val∧p.1.val< a.val+(m+2)∧b.val≤ p.2.val∧p.2.val< b.val+(m+2)
   . cases g p.1 p.2 <;> simp [h]
   . rw [if_neg h,if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩)]
 rw [h1,Fintype.sum_prod_type,fw]
 simp_rw [fw]
 simp only [sum_add_distrib];rw [dr];unfold aq am al aZ bi bl bo;simp only [bf];have hcg:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),ab (ak g) r c=(g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat:=fun r hr c hc=>dN g hr hc;have oD:(∑ i:Fin m,∑ j:Fin m,if a.val≤ i.val+2∧i.val+2< a.val+(m+2)∧b.val≤ j.val+2∧j.val+2< b.val+(m+2)
     then (g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat else 0)=∑ i:Fin m,∑ j:Fin m,(g ⟨i.val+2,by omega⟩ ⟨j.val+2,by omega⟩).toNat:=by
   refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_;have:=a.isLt;have:=b.isLt;have:=i.isLt;have:=j.isLt;rw [if_pos (by omega)]
 rw [oD]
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
lemma dV (a b c x:Bool) :
   ((!(a==b)&&!(a==c))=true->x=a)↔(a=b∨a=c∨a=x):=by
 revert a b c x;decide
lemma au {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i j:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2)
   (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bT (i,j) q∧g q.1 q.2=v)↔g ⟨i.val-1,by omega⟩ j=v∨g ⟨i.val+1,by omega⟩ j=v∨g i ⟨j.val-1,by omega⟩=v∨g i ⟨j.val+1,by omega⟩=v:=by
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
lemma cW {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (j:Fin (m+4)) (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bT (⟨0,by omega⟩,j) q∧g q.1 q.2=v)↔g ⟨1,cb _⟩ j=v∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val-1,by omega⟩=v∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+1,by omega⟩=v:=by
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
lemma cV {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (j:Fin (m+4)) (hj1:1≤ j.val) (hj2:j.val≤ m+2) (v:Bool) :
   (∃ q,bT (⟨m+3,Nat.lt_succ_self _⟩,j) q∧g q.1 q.2=v)↔g ⟨m+2,bN m⟩ j=v∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val-1,by omega⟩=v∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨j.val+1,by omega⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . right;right;have hq:qr=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hc:qc=⟨j.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hc] at hgv;exact hgv
   . right;left;have hq:qr=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hc:qc=⟨j.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hc] at hgv;exact hgv
   . exfalso;have:=qr.isLt;omega
   . left;have hq:qc=j:=h1.symm;have hr:qr=⟨m+2,bN m⟩:=Fin.ext (by dsimp only at h2 ⊢;omega)
     rw [hq,hr] at hgv;exact hgv
 . rintro (h | h | h)
   . exact ⟨(⟨m+2,bN m⟩,j),Or.inr ⟨rfl,Or.inr rfl⟩,h⟩
   . exact ⟨(⟨m+3,Nat.lt_succ_self _⟩,⟨j.val-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨m+3,Nat.lt_succ_self _⟩,⟨j.val+1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h⟩
lemma cJ {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2) (v:Bool) :
   (∃ q,bT (i,⟨0,by omega⟩) q∧g q.1 q.2=v)↔g i ⟨1,by omega⟩=v∨g ⟨i.val-1,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩=v∨g ⟨i.val+1,by omega⟩ ⟨0,Nat.zero_lt_succ _⟩=v:=by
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
lemma cA {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool)
   (i:Fin (m+4)) (hi1:1≤ i.val) (hi2:i.val≤ m+2) (v:Bool) :
   (∃ q,bT (i,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=v)↔g i ⟨m+2,bN m⟩=v∨g ⟨i.val-1,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩=v∨g ⟨i.val+1,by omega⟩ ⟨m+3,Nat.lt_succ_self _⟩=v:=by
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=i:=h1.symm;have hc:qc=⟨m+2,bN m⟩:=Fin.ext (by dsimp only at h2 ⊢;omega)
     rw [hq,hc] at hgv;exact hgv
   . right;right;have hq:qc=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hr:qr=⟨i.val+1,by omega⟩:=Fin.ext h2.symm
     rw [hq,hr] at hgv;exact hgv
   . right;left;have hq:qc=⟨m+3,Nat.lt_succ_self _⟩:=h1.symm;have hr:qr=⟨i.val-1,by omega⟩:=Fin.ext (by dsimp;omega)
     rw [hq,hr] at hgv;exact hgv
 . rintro (h | h | h)
   . exact ⟨(i,⟨m+2,bN m⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h⟩
   . exact ⟨(⟨i.val-1,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,h⟩
   . exact ⟨(⟨i.val+1,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h⟩
def bz {m:ℕ} (hm:2≤ m) (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool)
   (s:Fin m->Bool × Bool × Bool):Prop:=(reqL0=true->(s ⟨0,by omega⟩).1=pL0)∧(reqR0=true->(s ⟨m-1,by omega⟩).1=pR0)∧(∀ j:Fin m,
   let fH:=if h:j.val=0 then pL0 else (s ⟨j.val-1,by omega⟩).1
   let k5:=if h:j.val+1=m then pR0 else (s ⟨j.val+1,by omega⟩).1
   (s j).1=(s j).2.1∨(s j).1=fH∨(s j).1=k5)∧(∀ j:Fin m,(s j).2.1=true->
   let fJ:=if h:j.val=0 then pL1 else (s ⟨j.val-1,by omega⟩).2.1
   let k4:=if h:j.val+1=m then pR1 else (s ⟨j.val+1,by omega⟩).2.1
   (s j).1=true∨fJ=true∨k4=true∨(s j).2.2=true)
lemma gD {m:ℕ} (hm:2≤ m)
   (pL0 pL1 reqL0 pR0 pR1 reqR0:Bool) (aa:List aC) (j0:aa.length+2=m)
   (s:Fin m->Bool × Bool × Bool) :
   aO pL0 pL1 reqL0 pR0 pR1 reqR0 aa (ae j0 s)↔bz hm pL0 pL1 reqL0 pR0 pR1 reqR0 s∧(∀ k:Fin aa.length,aA (aa.get k) (s ⟨k.val+1,by omega⟩).2.1 (s ⟨k.val+1,by omega⟩).2.2
         (s ⟨k.val,by omega⟩).2.2 (s ⟨k.val+2,by omega⟩).2.2):=by
 unfold aO bz ae;have lI:(⟨aa.length+1,by omega⟩:Fin (aa.length+2)).cast j0=⟨m-1,by omega⟩:=Fin.ext (by dsimp;omega);constructor
 . rintro ⟨hL,hR,h0,h1,hmd⟩
   refine ⟨⟨hL,by simpa [lI] using hR,fun j=>?_,fun j=>?_⟩,fun k=>?_⟩
   . have:=h0 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;have heq:(j.val+1=aa.length+2)↔(j.val+1=m):=by omega
     split_ifs at this ⊢ <;> first | exact this | omega
   . have:=h1 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
   . exact hmd k
 . rintro ⟨⟨hL,hR,h0,h1⟩,hmd⟩
   refine ⟨hL,by simpa [lI] using hR,fun j=>?_,fun j=>?_,fun k=>hmd k⟩
   . have:=h0 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
   . have:=h1 ⟨j.val,by omega⟩
     dsimp only [Fin.cast] at this ⊢;split_ifs at this ⊢ <;> first | exact this | omega
def ea {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool):Prop:=
 let ac:=ak g
 let sT:=aZ g;let sB:=bi g;let sL:=bl g;let sR:=bo g
 let c00:=ab ac 0 0==1;let c01:=ab ac 0 1==1
 let c02:=ab ac 0 2==1;let c03:=ab ac 0 3==1
 let c10:=ab ac 1 0==1;let c11:=ab ac 1 1==1
 let c12:=ab ac 1 2==1;let c13:=ab ac 1 3==1
 let c20:=ab ac 2 0==1;let c21:=ab ac 2 1==1
 let c22:=ab ac 2 2==1;let c23:=ab ac 2 3==1
 let c30:=ab ac 3 0==1;let c31:=ab ac 3 1==1
 let c32:=ab ac 3 2==1;let c33:=ab ac 3 3==1
 ax ac=true∧am sT+al sT+am sL+al sL+aq ac 0 0+bX g=5∧am sT+aq ac 0 0=al sB+aq ac 1 0∧al sT+aq ac 1 0=am sB+aq ac 2 0∧am sL+aq ac 0 0=al sR+aq ac 0 1∧al sL+aq ac 0 1=am sR+aq ac 0 2∧bz hm c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) sT∧bz hm c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) sB∧bz hm c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) sL∧bz hm c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) sR∧(c11=true->c01=true∨c10=true∨(sT ⟨0,by omega⟩).2.1=true∨(sL ⟨0,by omega⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨m-1,by omega⟩).2.1=true∨(sR ⟨0,by omega⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,by omega⟩).2.1=true∨(sL ⟨m-1,by omega⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-1,by omega⟩).2.1=true)∧((sT ⟨0,by omega⟩).2.2=true->(sT ⟨0,by omega⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,by omega⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((sT ⟨m-1,by omega⟩).2.2=true->(sT ⟨m-1,by omega⟩).2.1=true∨(sT ⟨m-2,by omega⟩).2.2=true∨(sR ⟨0,by omega⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((sB ⟨m-1,by omega⟩).2.2=true->(sB ⟨m-1,by omega⟩).2.1=true∨(sB ⟨m-2,by omega⟩).2.2=true∨(sR ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-2,by omega⟩).2.2=true)∧((sB ⟨0,by omega⟩).2.2=true->(sB ⟨0,by omega⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨m-1,by omega⟩).2.1=true∨(sL ⟨m-2,by omega⟩).2.2=true)
lemma fn {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   aP g↔aq (ak g) 1 1+aq (ak g) 0 0=aq (ak g) 1 0+aq (ak g) 0 1∧aq (ak g) 1 2+aq (ak g) 0 0=aq (ak g) 1 0+aq (ak g) 0 2∧aq (ak g) 2 1+aq (ak g) 0 0=aq (ak g) 2 0+aq (ak g) 0 1∧aq (ak g) 2 2+aq (ak g) 0 0=aq (ak g) 2 0+aq (ak g) 0 2∧am (aZ g)+al (aZ g)+am (bl g)+al (bl g)+aq (ak g) 0 0+bX g=5∧am (aZ g)+aq (ak g) 0 0=al (bi g)+aq (ak g) 1 0∧al (aZ g)+aq (ak g) 1 0=am (bi g)+aq (ak g) 2 0∧am (bl g)+aq (ak g) 0 0=al (bo g)+aq (ak g) 0 1∧al (bl g)+aq (ak g) 0 1=am (bo g)+aq (ak g) 0 2:=by
 have fU:=fun a b=>ja hm g a b
 have no:aP g↔∀ a b:Fin 3,(bq a b g).card=5:=by
   unfold aP bq;rfl
 rw [no];constructor
 . intro h
   have h00:=h 0 0;rw [fU 0 0] at h00;have h01:=h 0 1;rw [fU 0 1] at h01;have h02:=h 0 2;rw [fU 0 2] at h02;have kM:=h 1 0;rw [fU 1 0] at kM;have eA:=h 1 1;rw [fU 1 1] at eA;have es:=h 1 2;rw [fU 1 2] at es;have h20:=h 2 0;rw [fU 2 0] at h20;have j8:=h 2 1;rw [fU 2 1] at j8;have jw:=h 2 2;rw [fU 2 2] at jw;simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h00 h01 h02 kM eA es h20 j8 jw;omega
 . rintro ⟨e11,e12,e21,e22,e00,et0,et1,el0,el1⟩ a b
   rw [fU a b];rcases a with ⟨av,ha⟩;rcases b with ⟨bv,hb⟩;interval_cases av <;> interval_cases bv <;> simp only <;> omega
lemma fO {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bT (⟨0,by omega⟩,⟨0,by omega⟩) q∧g q.1 q.2=g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩)↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨1,cb _⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨1,cb _⟩ ⟨0,Nat.zero_lt_succ _⟩):=by
 have fZ:0< m+4:=by omega
 have f8:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fa:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have i6:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=⟨0,fZ⟩:=h1.symm;have hc:qc=⟨1,f8⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
   . right;have hc:qc=⟨0,fZ⟩:=h1.symm;have hq:qr=⟨1,f8⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
 . rintro (h | h)
   . exact ⟨(⟨0,fZ⟩,⟨1,f8⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h.symm⟩
   . exact ⟨(⟨1,f8⟩,⟨0,fZ⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h.symm⟩
lemma fP {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bT (⟨0,by omega⟩,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩)↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+2,bN m⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨1,cb _⟩ ⟨m+3,Nat.lt_succ_self _⟩):=by
 have fZ:0< m+4:=by omega
 have f8:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fa:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have i6:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=⟨0,fZ⟩:=h1.symm;have hc:qc=⟨m+2,ei⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . right;have hc:qc=⟨m+3,fa⟩:=h1.symm;have hq:qr=⟨1,f8⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
 . rintro (h | h)
   . exact ⟨(⟨0,fZ⟩,⟨m+2,ei⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h.symm⟩
   . exact ⟨(⟨1,f8⟩,⟨m+3,fa⟩),Or.inr ⟨rfl,Or.inl rfl⟩,h.symm⟩
lemma fQ {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bT (⟨m+3,Nat.lt_succ_self _⟩,⟨0,by omega⟩) q∧g q.1 q.2=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩)↔(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨1,cb _⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+2,bN m⟩ ⟨0,Nat.zero_lt_succ _⟩):=by
 have fZ:0< m+4:=by omega
 have f8:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fa:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have i6:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . left;have hq:qr=⟨m+3,fa⟩:=h1.symm;have hc:qc=⟨1,f8⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;omega
   . exfalso;have:=qr.isLt;omega
   . right;have hc:qc=⟨0,fZ⟩:=h1.symm;have hq:qr=⟨m+2,ei⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
 . rintro (h | h)
   . exact ⟨(⟨m+3,fa⟩,⟨1,f8⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h.symm⟩
   . exact ⟨(⟨m+2,ei⟩,⟨0,fZ⟩),Or.inr ⟨rfl,Or.inr rfl⟩,h.symm⟩
lemma fR {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   (∃ q,bT (⟨m+3,Nat.lt_succ_self _⟩,⟨m+3,Nat.lt_succ_self _⟩) q∧g q.1 q.2=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩)↔(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+2,bN m⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+2,bN m⟩ ⟨m+3,Nat.lt_succ_self _⟩):=by
 have fZ:0< m+4:=by omega
 have f8:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fa:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have i6:m+1< m+4:=by omega
 constructor
 . rintro ⟨⟨qr,qc⟩,hadj,hgv⟩
   rcases hadj with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> dsimp only at h1 h2 hgv
   . exfalso;have:=qc.isLt;omega
   . left;have hq:qr=⟨m+3,fa⟩:=h1.symm;have hc:qc=⟨m+2,ei⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
   . exfalso;have:=qr.isLt;omega
   . right;have hc:qc=⟨m+3,fa⟩:=h1.symm;have hq:qr=⟨m+2,ei⟩:=Fin.ext (by dsimp only at h2 ⊢;omega);rw [hq,hc] at hgv;exact hgv.symm
 . rintro (h | h)
   . exact ⟨(⟨m+3,fa⟩,⟨m+2,ei⟩),Or.inl ⟨rfl,Or.inr rfl⟩,h.symm⟩
   . exact ⟨(⟨m+2,ei⟩,⟨m+3,fa⟩),Or.inr ⟨rfl,Or.inr rfl⟩,h.symm⟩
lemma dh {m:ℕ} (g:Fin (m+4)->Fin (m+4)->Bool) :
   ax (ak g)=true↔(g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨1,cb _⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨0,by omega⟩=g ⟨1,cb _⟩ ⟨0,Nat.zero_lt_succ _⟩)∧(g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+2,bN m⟩∨g ⟨0,Nat.zero_lt_succ _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨1,cb _⟩ ⟨m+3,Nat.lt_succ_self _⟩)∧(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨1,cb _⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨0,Nat.zero_lt_succ _⟩=g ⟨m+2,bN m⟩ ⟨0,Nat.zero_lt_succ _⟩)∧(g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+2,bN m⟩∨g ⟨m+3,Nat.lt_succ_self _⟩ ⟨m+3,Nat.lt_succ_self _⟩=g ⟨m+2,bN m⟩ ⟨m+3,Nat.lt_succ_self _⟩)∧aq (ak g) 1 1+aq (ak g) 0 0=aq (ak g) 1 0+aq (ak g) 0 1∧aq (ak g) 1 2+aq (ak g) 0 0=aq (ak g) 1 0+aq (ak g) 0 2∧aq (ak g) 2 1+aq (ak g) 0 0=aq (ak g) 2 0+aq (ak g) 0 1∧aq (ak g) 2 2+aq (ak g) 0 0=aq (ak g) 2 0+aq (ak g) 0 2:=by
 have hcg:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),ab (ak g) r c=(g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩)).toNat:=fun r hr c hc=>dN g hr hc;have lq:∀ a b:Bool,a.toNat=b.toNat↔a=b:=fun a b=>by cases a <;> cases b <;> decide
 unfold ax;have nq:aq (ak g) 0 0≤ 5:=le_trans (bn _ 0 0) (by omega);simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,bf,hcg 0 (by omega) 0 (by omega),hcg 0 (by omega) 1 (by omega),hcg 0 (by omega) 2 (by omega),hcg 0 (by omega) 3 (by omega),hcg 1 (by omega) 0 (by omega),hcg 1 (by omega) 3 (by omega),hcg 2 (by omega) 0 (by omega),hcg 2 (by omega) 3 (by omega),hcg 3 (by omega) 0 (by omega),hcg 3 (by omega) 1 (by omega),hcg 3 (by omega) 2 (by omega),hcg 3 (by omega) 3 (by omega),ag,lq,nq,and_true];exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h1⟩,h2⟩=>⟨a,b,c,d,e,f,h1,h2⟩,fun ⟨a,b,c,d,e,f,h1,h2⟩=>⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h1⟩,h2⟩⟩
lemma hy {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:aV g) :
   let ac:=ak g
   let c00:=ab ac 0 0==1;let c01:=ab ac 0 1==1;let c02:=ab ac 0 2==1;let c03:=ab ac 0 3==1
   let c11:=ab ac 1 1==1;let c12:=ab ac 1 2==1
   bz hm c01 c11 (!(c01==c00)&&!(c01==c11)) c02 c12 (!(c02==c03)&&!(c02==c12)) (aZ g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>as g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bz aZ;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),ag,dV];refine ⟨?_,?_,fun j=>?_,fun j hj=>?_⟩
 . have h:=(cW g ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ah rfl (by dsimp only;try omega)))
   . exact Or.inr (Or.inr (h.symm.trans (ah rfl (by dsimp only;try omega))))
 . have h:=(cW g ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ah rfl (by dsimp only;try omega))))
   . exact Or.inl (h.symm.trans (ah rfl (by dsimp only;try omega)))
 . have h:=(cW g ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have l9:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact h.symm.trans (ah rfl (by dsimp only;try omega))
     . rw [dif_neg h0];exact h.symm.trans (ah rfl (by dsimp only;try omega))
   . right;right;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ah rfl (by dsimp only;try omega))
     . rw [dif_neg h1];exact h.symm.trans (ah rfl (by dsimp only;try omega))
 . have h:=(au g ⟨1,cb _⟩ ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hj];exact hN _)
   have l9:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans h)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans h)))
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact (ah rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h0];exact (ah rfl (by dsimp only;try omega)).trans h
   . right;right;left;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact (ah rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h1];exact (ah rfl (by dsimp only;try omega)).trans h
lemma g9 {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:aV g) :
   let ac:=ak g
   let c21:=ab ac 2 1==1;let c22:=ab ac 2 2==1
   let c30:=ab ac 3 0==1;let c31:=ab ac 3 1==1;let c32:=ab ac 3 2==1;let c33:=ab ac 3 3==1
   bz hm c31 c21 (!(c31==c30)&&!(c31==c21)) c32 c22 (!(c32==c33)&&!(c32==c22)) (bi g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>as g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bz bi;simp only [hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),ag,dV];refine ⟨?_,?_,fun j=>?_,fun j hj=>?_⟩
 . have h:=(cV g ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ah rfl (by dsimp only;try omega)))
   . exact Or.inr (Or.inr (h.symm.trans (ah rfl (by dsimp only;try omega))))
 . have h:=(cV g ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ah rfl (by dsimp only;try omega))))
   . exact Or.inl (h.symm.trans (ah rfl (by dsimp only;try omega)))
 . have h:=(cV g ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have l9:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact h.symm.trans (ah rfl (by dsimp only;try omega))
     . rw [dif_neg h0];exact h.symm.trans (ah rfl (by dsimp only;try omega))
   . right;right;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ah rfl (by dsimp only;try omega))
     . rw [dif_neg h1];exact h.symm.trans (ah rfl (by dsimp only;try omega))
 . have h:=(au g ⟨m+2,bN m⟩ ⟨j.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hj];exact hN _)
   have l9:=j.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans h)))
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans h)
   . right;left;by_cases h0:j.val=0
     . rw [dif_pos h0];exact (ah rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h0];exact (ah rfl (by dsimp only;try omega)).trans h
   . right;right;left;by_cases h1:j.val+1=m
     . rw [dif_pos h1];exact (ah rfl (by dsimp only;try omega)).trans h
     . rw [dif_neg h1];exact (ah rfl (by dsimp only;try omega)).trans h
lemma hh {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:aV g) :
   let ac:=ak g
   let c00:=ab ac 0 0==1;let c10:=ab ac 1 0==1;let c11:=ab ac 1 1==1
   let c20:=ab ac 2 0==1;let c21:=ab ac 2 1==1;let c30:=ab ac 3 0==1
   bz hm c10 c11 (!(c10==c00)&&!(c10==c11)) c20 c21 (!(c20==c30)&&!(c20==c21)) (bl g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>as g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bz bl;simp only [hcb 0 (by omega) 0 (by omega),hcb 1 (by omega) 0 (by omega),hcb 2 (by omega) 0 (by omega),hcb 3 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 2 (by omega) 1 (by omega),ag,dV];refine ⟨?_,?_,fun i=>?_,fun i hi=>?_⟩
 . have h:=(cJ g ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ah (by dsimp only;try omega) rfl))
   . exact Or.inr (Or.inr (h.symm.trans (ah (by dsimp only;try omega) rfl)))
 . have h:=(cJ g ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ah (by dsimp only;try omega) rfl)))
   . exact Or.inl (h.symm.trans (ah (by dsimp only;try omega) rfl))
 . have h:=(cJ g ⟨i.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have mH:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
     . rw [dif_neg h0];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
   . right;right;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
     . rw [dif_neg h1];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
 . have h:=(au g ⟨i.val+2,by omega⟩ ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hi];exact hN _)
   have mH:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact (ah (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h0];exact (ah (by dsimp only;try omega) rfl).trans h
   . right;right;left;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact (ah (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h1];exact (ah (by dsimp only;try omega) rfl).trans h
   . exact Or.inl ((ah rfl (by dsimp only;try omega)).trans h)
   . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans h)))
lemma ho {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:aV g) :
   let ac:=ak g
   let c03:=ab ac 0 3==1;let c12:=ab ac 1 2==1;let c13:=ab ac 1 3==1
   let c22:=ab ac 2 2==1;let c23:=ab ac 2 3==1;let c33:=ab ac 3 3==1
   bz hm c13 c12 (!(c13==c03)&&!(c13==c12)) c23 c22 (!(c23==c33)&&!(c23==c22)) (bo g):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>as g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bz bo;simp only [hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 3 (by omega),hcb 1 (by omega) 2 (by omega),hcb 2 (by omega) 2 (by omega),ag,dV];refine ⟨?_,?_,fun i=>?_,fun i hi=>?_⟩
 . have h:=(cA g ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inl (h.symm.trans (ah (by dsimp only;try omega) rfl))
   . exact Or.inr (Or.inr (h.symm.trans (ah (by dsimp only;try omega) rfl)))
 . have h:=(cA g ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   dsimp only at h;rcases h with h | h | h
   . exact Or.inr (Or.inl h.symm)
   . exact Or.inr (Or.inr (h.symm.trans (ah (by dsimp only;try omega) rfl)))
   . exact Or.inl (h.symm.trans (ah (by dsimp only;try omega) rfl))
 . have h:=(cA g ⟨i.val+2,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) _).mp (hN _)
   have mH:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h
   . exact Or.inl h.symm
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
     . rw [dif_neg h0];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
   . right;right;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
     . rw [dif_neg h1];exact h.symm.trans (ah (by dsimp only;try omega) rfl)
 . have h:=(au g ⟨i.val+2,by omega⟩ ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp
     (by rw [← hi];exact hN _)
   have mH:=i.isLt;dsimp only at h ⊢;rcases h with h | h | h | h
   . right;left;by_cases h0:i.val=0
     . rw [dif_pos h0];exact (ah (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h0];exact (ah (by dsimp only;try omega) rfl).trans h
   . right;right;left;by_cases h1:i.val+1=m
     . rw [dif_pos h1];exact (ah (by dsimp only;try omega) rfl).trans h
     . rw [dif_neg h1];exact (ah (by dsimp only;try omega) rfl).trans h
   . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans h)))
   . exact Or.inl ((ah rfl (by dsimp only;try omega)).trans h)
lemma gR {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:aV g) :
   let ac:=ak g;let sT:=aZ g;let sB:=bi g;let sL:=bl g;let sR:=bo g
   let c01:=ab ac 0 1==1;let c02:=ab ac 0 2==1;let c10:=ab ac 1 0==1;let c11:=ab ac 1 1==1
   let c12:=ab ac 1 2==1;let c13:=ab ac 1 3==1;let c20:=ab ac 2 0==1;let c21:=ab ac 2 1==1
   let c22:=ab ac 2 2==1;let c23:=ab ac 2 3==1;let c31:=ab ac 3 1==1;let c32:=ab ac 3 2==1
   (c11=true->c01=true∨c10=true∨(sT ⟨0,by omega⟩).2.1=true∨(sL ⟨0,by omega⟩).2.1=true)∧(c12=true->c02=true∨c13=true∨(sT ⟨m-1,by omega⟩).2.1=true∨(sR ⟨0,by omega⟩).2.1=true)∧(c21=true->c31=true∨c20=true∨(sB ⟨0,by omega⟩).2.1=true∨(sL ⟨m-1,by omega⟩).2.1=true)∧(c22=true->c32=true∨c23=true∨(sB ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-1,by omega⟩).2.1=true)∧((sT ⟨0,by omega⟩).2.2=true->(sT ⟨0,by omega⟩).2.1=true∨(sT ⟨1,by omega⟩).2.2=true∨(sL ⟨0,by omega⟩).2.1=true∨(sL ⟨1,by omega⟩).2.2=true)∧((sT ⟨m-1,by omega⟩).2.2=true->(sT ⟨m-1,by omega⟩).2.1=true∨(sT ⟨m-2,by omega⟩).2.2=true∨(sR ⟨0,by omega⟩).2.1=true∨(sR ⟨1,by omega⟩).2.2=true)∧((sB ⟨m-1,by omega⟩).2.2=true->(sB ⟨m-1,by omega⟩).2.1=true∨(sB ⟨m-2,by omega⟩).2.2=true∨(sR ⟨m-1,by omega⟩).2.1=true∨(sR ⟨m-2,by omega⟩).2.2=true)∧((sB ⟨0,by omega⟩).2.2=true->(sB ⟨0,by omega⟩).2.1=true∨(sB ⟨1,by omega⟩).2.2=true∨(sL ⟨m-1,by omega⟩).2.1=true∨(sL ⟨m-2,by omega⟩).2.2=true):=by
 dsimp only;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>as g hr hc;have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·
   intro h;simp only [hcb 1 (by omega) 1 (by omega),hcb 0 (by omega) 1 (by omega),hcb 1 (by omega) 0 (by omega),ag,aZ,bl] at h ⊢;have hn:=(au g ⟨1,cb _⟩ ⟨1,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [hcb 1 (by omega) 2 (by omega),hcb 0 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),ag,aZ,bo] at h ⊢
   have hn:=(au g ⟨1,cb _⟩ ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d))
 . intro h;simp only [hcb 2 (by omega) 1 (by omega),hcb 3 (by omega) 1 (by omega),hcb 2 (by omega) 0 (by omega),ag,bi,bl] at h ⊢
   have hn:=(au g ⟨m+2,bN m⟩ ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [hcb 2 (by omega) 2 (by omega),hcb 3 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),ag,bi,bo] at h ⊢
   have hn:=(au g ⟨m+2,bN m⟩ ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d))
 ·
   intro h;simp only [aZ,bl] at h ⊢;have hn:=(au g ⟨2,aD _⟩ ⟨2,aD _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d))
 . intro h;simp only [aZ,bo] at h ⊢
   have hgt:g ⟨2,aD _⟩ ⟨m+1,aM m⟩=true:=(ah rfl (by dsimp only;try omega)).trans h;have hn:=(au g ⟨2,aD _⟩ ⟨m+1,aM m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← hgt];exact hN _);rcases hn with a | b | c | d
   . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
 . intro h;simp only [bi,bo] at h ⊢
   have hgt:g ⟨m+1,aM m⟩ ⟨m+1,aM m⟩=true:=(ah rfl (by dsimp only;try omega)).trans h;have hn:=(au g ⟨m+1,aM m⟩ ⟨m+1,aM m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← hgt];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans b)
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
   . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
 . intro h;simp only [bi,bl] at h ⊢
   have hn:=(au g ⟨m+1,aM m⟩ ⟨2,aD _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _);rcases hn with a | b | c | d
   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
   . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans c)))
   . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d))
lemma iZ {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (hN:aV g) :
   (∀ k:Fin (m-2),(g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,cb _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,aD _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,aD _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,cc _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bN m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aM m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aM m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,cb _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,aD _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,aD _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,cc _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bN m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aM m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aM m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))∧(∀ p (hp:p∈az g),∃ q,bT (⟨p.1+3,by have:=(aY.mp hp).1;omega⟩,⟨p.2+3,by have:=(aY.mp hp).2.1;omega⟩) q∧g q.1 q.2=true):=by
 have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);constructor
 ·
   intro k;have hk:=k.isLt;refine ⟨fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_⟩
   . have hn:=(au g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
     . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
     . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(au g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans a)))
     . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
     . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c))
     . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(au g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
     . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inl ((ah rfl (by dsimp only;try omega)).trans c)
     . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans d)))
   . have hn:=(au g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp (by rw [← h];exact hN _)
     rcases hn with a | b | c | d
     . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
     . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans b)))
     . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c)))
     . exact Or.inl ((ah rfl (by dsimp only;try omega)).trans d)
 ·
   intro p hp;obtain ⟨_,_,_,_,hgt⟩:=aY.mp hp;have:=hN (⟨p.1+3,by omega⟩,⟨p.2+3,by omega⟩);rw [hgt] at this;exact this
lemma fo {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) (h:ea hm g) :
   ∀ p:Fin (m+4) × Fin (m+4),(p.1.val=0∨p.1.val=m+3∨p.2.val=0∨p.2.val=m+3)->∃ q,bT p q∧g q.1 q.2=g p.1 p.2:=by
 rcases h with ⟨hvm,_,_,_,_,_,hST,hSB,hSL,hSR,_⟩;obtain ⟨oq,hc03,hc30,hc33,_,_,_,_⟩:=(dh g).mp hvm;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>as g hr hc;have fZ:0< m+4:=by omega
 have f8:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fa:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have i6:m+1< m+4:=by omega
 have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bz at hST hSB hSL hSR;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 0 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),ag,dV,aZ,bi,bl,bo] at hST hSB hSL hSR;rintro ⟨r,c⟩ mx;dsimp only at mx;have hr:=r.isLt;have hc:=c.isLt
 by_cases hr0:r.val=0
 . have jY:r=⟨0,fZ⟩:=Fin.ext hr0;subst jY
   by_cases hc0:c.val=0
   . have:c=⟨0,fZ⟩:=Fin.ext hc0;subst this;exact (fO g).mpr oq
   . by_cases hc1:c.val=1
     . have:c=⟨1,f8⟩:=Fin.ext hc1;subst this
       rw [cW g ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hST.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
     . by_cases hc2:c.val=m+2
       . have:c=⟨m+2,ei⟩:=Fin.ext hc2;subst this
         rw [cW g ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aM m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hST;rcases hST.2.1 with h | h | h
         . exact Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans h.symm))
         . exact Or.inl h.symm
         . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans h.symm))
       . by_cases hc3:c.val=m+3
         . have:c=⟨m+3,fa⟩:=Fin.ext hc3;subst this;exact (fP g).mpr hc03
         . rw [cW g c (by omega) (by omega)]
           have hj:=hST.2.2.1 ⟨c.val-2,by omega⟩;have hce:(⟨c.val-2+2,by omega⟩:Fin (m+4))=c:=Fin.ext (by dsimp only;try omega);dsimp only at hj;rw [hce] at hj;rcases hj with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:c.val-2=0
             . rw [dif_pos h0] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
             . rw [dif_neg h0] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
           . right;right;by_cases h1:c.val-2+1=m
             . rw [dif_pos h1] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
             . rw [dif_neg h1] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
 . by_cases hr3:r.val=m+3
   . have jY:r=⟨m+3,fa⟩:=Fin.ext hr3;subst jY
     by_cases hc0:c.val=0
     . have:c=⟨0,fZ⟩:=Fin.ext hc0;subst this;exact (fQ g).mpr hc30
     . by_cases hc1:c.val=1
       . have:c=⟨1,f8⟩:=Fin.ext hc1;subst this
         rw [cV g ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSB.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hc2:c.val=m+2
         . have:c=⟨m+2,ei⟩:=Fin.ext hc2;subst this
           rw [cV g ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aM m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSB;rcases hSB.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans h.symm))
         . by_cases hc3:c.val=m+3
           . have:c=⟨m+3,fa⟩:=Fin.ext hc3;subst this;exact (fR g).mpr hc33
           . rw [cV g c (by omega) (by omega)]
             have hj:=hSB.2.2.1 ⟨c.val-2,by omega⟩;have hce:(⟨c.val-2+2,by omega⟩:Fin (m+4))=c:=Fin.ext (by dsimp only;try omega);dsimp only at hj;rw [hce] at hj;rcases hj with h | h | h
             . exact Or.inl h.symm
             . right;left;by_cases h0:c.val-2=0
               . rw [dif_pos h0] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
               . rw [dif_neg h0] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
             . right;right;by_cases h1:c.val-2+1=m
               . rw [dif_pos h1] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
               . rw [dif_neg h1] at h;exact (ah rfl (by dsimp only;try omega)).trans h.symm
   . by_cases hc0:c.val=0
     . have f5:c=⟨0,fZ⟩:=Fin.ext hc0;subst f5
       by_cases hr1:r.val=1
       . have:r=⟨1,f8⟩:=Fin.ext hr1;subst this
         rw [cJ g ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSL.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hr2:r.val=m+2
         . have:r=⟨m+2,ei⟩:=Fin.ext hr2;subst this
           rw [cJ g ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aM m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSL;rcases hSL.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans h.symm))
         . rw [cJ g r (by omega) (by omega)]
           have hi:=hSL.2.2.1 ⟨r.val-2,by omega⟩;have hre:(⟨r.val-2+2,by omega⟩:Fin (m+4))=r:=Fin.ext (by dsimp only;try omega);dsimp only at hi;rw [hre] at hi;rcases hi with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h0] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
           . right;right;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h1] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
     . have hc3:c.val=m+3:=by omega
       have f5:c=⟨m+3,fa⟩:=Fin.ext hc3;subst f5
       by_cases hr1:r.val=1
       . have:r=⟨1,f8⟩:=Fin.ext hr1;subst this
         rw [cA g ⟨1,cb _⟩ (by dsimp only;try omega) (by dsimp only;try omega)];rcases hSR.1 with h | h | h <;> [exact Or.inr (Or.inl h.symm);exact Or.inl h.symm;exact Or.inr (Or.inr h.symm)]
       . by_cases hr2:r.val=m+2
         . have:r=⟨m+2,ei⟩:=Fin.ext hr2;subst this
           rw [cA g ⟨m+2,bN m⟩ (by dsimp only;try omega) (by dsimp only;try omega)];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aM m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1] at hSR;rcases hSR.2.1 with h | h | h
           . exact Or.inr (Or.inr ((ah (by dsimp only;try omega) rfl).trans h.symm))
           . exact Or.inl h.symm
           . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans h.symm))
         . rw [cA g r (by omega) (by omega)]
           have hi:=hSR.2.2.1 ⟨r.val-2,by omega⟩;have hre:(⟨r.val-2+2,by omega⟩:Fin (m+4))=r:=Fin.ext (by dsimp only;try omega);dsimp only at hi;rw [hre] at hi;rcases hi with h | h | h
           . exact Or.inl h.symm
           . right;left;by_cases h0:r.val-2=0
             . rw [dif_pos h0] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h0] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
           . right;right;by_cases h1:r.val-2+1=m
             . rw [dif_pos h1] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
             . rw [dif_neg h1] at h;exact (ah (by dsimp only;try omega) rfl).trans h.symm
lemma iw {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool)
   (h:ea hm g)
   (fT:∀ k:Fin (m-2),(g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,cb _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,aD _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,aD _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,cc _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bN m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aM m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aM m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,cb _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,aD _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,aD _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,cc _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bN m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aM m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aM m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))
   (kK:∀ p (hp:p∈az g),∃ q,bT (⟨p.1+3,by have:=(aY.mp hp).1;omega⟩,⟨p.2+3,by have:=(aY.mp hp).2.1;omega⟩) q∧g q.1 q.2=true) :
   ∀ p:Fin (m+4) × Fin (m+4),g p.1 p.2=true->∃ q,bT p q∧g q.1 q.2=true:=by
 have ly:=fo hm g h;rcases h with ⟨_,_,_,_,_,_,hST,hSB,hSL,hSR,eA,es,j8,jw,hcc0,hcc1,hcc2,hcc3⟩;have hcb:∀ (r:ℕ) (hr:r< 4) (c:ℕ) (hc:c< 4),(ab (ak g) r c==1)=g (ag m ⟨r,hr⟩) (ag m ⟨c,hc⟩):=fun r hr c hc=>as g hr hc;have fZ:0< m+4:=by omega
 have f8:1< m+4:=by omega
 have ei:m+2< m+4:=by omega
 have fa:m+3< m+4:=by omega
 have kL:2< m+4:=by omega
 have i6:m+1< m+4:=by omega
 have ah:∀ {r1 r2 c1 c2:Fin (m+4)},r1.val=r2.val->c1.val=c2.val->g r1 c1=g r2 c2:=fun hr hc=>congrArg₂ g (Fin.ext hr) (Fin.ext hc);unfold bz at hST hSB hSL hSR;simp only [hcb 0 (by omega) 0 (by omega),hcb 0 (by omega) 1 (by omega),hcb 0 (by omega) 2 (by omega),hcb 0 (by omega) 3 (by omega),hcb 1 (by omega) 0 (by omega),hcb 1 (by omega) 1 (by omega),hcb 1 (by omega) 2 (by omega),hcb 1 (by omega) 3 (by omega),hcb 2 (by omega) 0 (by omega),hcb 2 (by omega) 1 (by omega),hcb 2 (by omega) 2 (by omega),hcb 2 (by omega) 3 (by omega),hcb 3 (by omega) 0 (by omega),hcb 3 (by omega) 1 (by omega),hcb 3 (by omega) 2 (by omega),hcb 3 (by omega) 3 (by omega),ag,dV,aZ,bi,bl,bo] at hST hSB hSL hSR eA es j8 jw hcc0 hcc1 hcc2 hcc3;rintro ⟨r,c⟩ hgt;have hr:=r.isLt;have hc:=c.isLt
 by_cases mx:r.val=0∨r.val=m+3∨c.val=0∨c.val=m+3
 . rw [← hgt];exact ly (r,c) mx
 . rw [au g r c (by omega) (by omega) (by omega) (by omega)]
   by_cases hr1:r.val=1
   . have jY:r=⟨1,f8⟩:=Fin.ext hr1;subst jY
     by_cases hc1:c.val=1
     . have f5:c=⟨1,f8⟩:=Fin.ext hc1;subst f5
       rcases eA hgt with a | b | c' | d
       . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
       . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
       . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
       . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans d))
     . by_cases hc2:c.val=m+2
       . have f5:c=⟨m+2,ei⟩:=Fin.ext hc2;subst f5
         rcases es hgt with a | b | c' | d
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
     . have jY:r=⟨m+2,ei⟩:=Fin.ext hr2;subst jY
       by_cases hc1:c.val=1
       . have f5:c=⟨1,f8⟩:=Fin.ext hc1;subst f5
         rcases j8 hgt with a | b | c' | d
         . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
         . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
         . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
         . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans d)
       . by_cases hc2:c.val=m+2
         . have f5:c=⟨m+2,ei⟩:=Fin.ext hc2;subst f5
           rcases jw hgt with a | b | c' | d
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
       . have f5:c=⟨1,f8⟩:=Fin.ext hc1;subst f5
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
         . have f5:c=⟨m+2,ei⟩:=Fin.ext hc2;subst f5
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
           . have jY:r=⟨2,kL⟩:=Fin.ext hr2';subst jY
             by_cases hc2':c.val=2
             . have f5:c=⟨2,kL⟩:=Fin.ext hc2';subst f5
               rcases hcc0 hgt with a | b | c' | d
               . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans a)
               . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans b)))
               . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans c')))
               . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans d))
             . by_cases mg:c.val=m+1
               . have:c=⟨m+1,i6⟩:=Fin.ext mg;subst this
                 rcases hcc1 ((ah rfl (by dsimp only;try omega)).trans hgt) with a | b | c' | d
                 . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
                 . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
                 . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans d))
               . have hke:=(fT ⟨c.val-3,by omega⟩).1 ((ah rfl (by dsimp only;try omega)).trans hgt)
                 rcases hke with a | b | c' | d
                 . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)
                 . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
                 . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d))
           . by_cases oN:r.val=m+1
             . have jY:r=⟨m+1,i6⟩:=Fin.ext oN;subst jY
               by_cases hc2':c.val=2
               . have:c=⟨2,kL⟩:=Fin.ext hc2';subst this
                 rcases hcc3 hgt with a | b | c' | d
                 . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans a))
                 . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans b)))
                 . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans c')))
                 . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans d)
               . by_cases mg:c.val=m+1
                 . have:c=⟨m+1,i6⟩:=Fin.ext mg;subst this
                   rcases hcc2 ((ah rfl (by dsimp only;try omega)).trans hgt) with a | b | c' | d
                   . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
                   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
                   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans c')))
                   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans d)
                 . have hke:=(fT ⟨c.val-3,by omega⟩).2.1 ((ah rfl (by dsimp only;try omega)).trans hgt)
                   rcases hke with a | b | c' | d
                   . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a))
                   . exact Or.inr (Or.inr (Or.inl ((ah rfl (by dsimp only;try omega)).trans b)))
                   . exact Or.inr (Or.inr (Or.inr ((ah rfl (by dsimp only;try omega)).trans c')))
                   . exact Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)
             . by_cases hc2':c.val=2
               . have f5:c=⟨2,kL⟩:=Fin.ext hc2';subst f5
                 have hke:=(fT ⟨r.val-3,by omega⟩).2.2.1 ((ah (by dsimp only;try omega) rfl).trans hgt);rcases hke with a | b | c' | d
                 . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
                 . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
                 . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans c'))
                 . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
               . by_cases mg:c.val=m+1
                 . have f5:c=⟨m+1,i6⟩:=Fin.ext mg;subst f5
                   have hke:=(fT ⟨r.val-3,by omega⟩).2.2.2 ((ah (by dsimp only;try omega) rfl).trans hgt);rcases hke with a | b | c' | d
                   . exact Or.inr (Or.inr (Or.inr ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans a)))
                   . exact Or.inl ((ah (by dsimp only;try omega) rfl).trans b)
                   . exact Or.inr (Or.inl ((ah (by dsimp only;try omega) rfl).trans c'))
                   . exact Or.inr (Or.inr (Or.inl ((ah (by dsimp only;try omega) (by dsimp only;try omega)).trans d)))
                 . have gT:(r.val-3,c.val-3)∈az g:=aY.mpr
                     ⟨by omega,by omega,by omega,by omega,(ah (by dsimp only;try omega) (by dsimp only;try omega)).trans hgt⟩
                   have hq:=kK (r.val-3,c.val-3) gT;rw [← au g r c (by omega) (by omega) (by omega) (by omega)];have n4:((⟨(r.val-3,c.val-3).1+3,by dsimp only;omega⟩,⟨(r.val-3,c.val-3).2+3,by dsimp only;omega⟩):Fin (m+4) × Fin (m+4))=(r,c):=Prod.ext (Fin.ext (by dsimp only;try omega)) (Fin.ext (by dsimp only;try omega));rwa [n4] at hq
lemma eh {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool) :
   (aP g∧aV g)↔ea hm g∧(∀ k:Fin (m-2),(g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩=true->g ⟨1,cb _⟩ ⟨k.val+3,by omega⟩=true∨g ⟨2,aD _⟩ ⟨k.val+2,by omega⟩=true∨g ⟨2,aD _⟩ ⟨k.val+4,by omega⟩=true∨g ⟨3,cc _⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩=true->g ⟨m+2,bN m⟩ ⟨k.val+3,by omega⟩=true∨g ⟨m+1,aM m⟩ ⟨k.val+2,by omega⟩=true∨g ⟨m+1,aM m⟩ ⟨k.val+4,by omega⟩=true∨g ⟨m,by omega⟩ ⟨k.val+3,by omega⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩=true->g ⟨k.val+3,by omega⟩ ⟨1,cb _⟩=true∨g ⟨k.val+2,by omega⟩ ⟨2,aD _⟩=true∨g ⟨k.val+4,by omega⟩ ⟨2,aD _⟩=true∨g ⟨k.val+3,by omega⟩ ⟨3,cc _⟩=true)∧(g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩=true->g ⟨k.val+3,by omega⟩ ⟨m+2,bN m⟩=true∨g ⟨k.val+2,by omega⟩ ⟨m+1,aM m⟩=true∨g ⟨k.val+4,by omega⟩ ⟨m+1,aM m⟩=true∨g ⟨k.val+3,by omega⟩ ⟨m,by omega⟩=true))∧(∀ p (hp:p∈az g),∃ q,bT (⟨p.1+3,by have:=(aY.mp hp).1;omega⟩,⟨p.2+3,by have:=(aY.mp hp).2.1;omega⟩) q∧g q.1 q.2=true):=by
 constructor
 . rintro ⟨hB,hN⟩
   have kJ:=(fn hm g).mp hB;have hvm:ax (ak g)=true:=(dh g).mpr
     ⟨(fO g).mp (hN _),(fP g).mp (hN _),(fQ g).mp (hN _),(fR g).mp (hN _),kJ.1,kJ.2.1,kJ.2.2.1,kJ.2.2.2.1⟩
   obtain ⟨eA,es,j8,jw,hcc0,hcc1,hcc2,hcc3⟩:=gR hm g hN;obtain ⟨fT,kK⟩:=iZ hm g hN;exact ⟨⟨hvm,kJ.2.2.2.2.1,kJ.2.2.2.2.2.1,kJ.2.2.2.2.2.2.1,kJ.2.2.2.2.2.2.2.1,kJ.2.2.2.2.2.2.2.2,hy hm g hN,g9 hm g hN,hh hm g hN,ho hm g hN,eA,es,j8,jw,hcc0,hcc1,hcc2,hcc3⟩,fT,kK⟩
 . rintro ⟨dj,fT,kK⟩
   have ly:=fo hm g dj;have nh:=iw hm g dj fT kK;obtain ⟨_,_,_,_,e11,e12,e21,e22⟩:=(dh g).mp dj.1;have hB:aP g:=(fn hm g).mpr ⟨e11,e12,e21,e22,dj.2.1,dj.2.2.1,dj.2.2.2.1,dj.2.2.2.2.1,dj.2.2.2.2.2.1⟩;refine ⟨hB,fun p=>?_⟩
   by_cases mx:p.1.val=0∨p.1.val=m+3∨p.2.val=0∨p.2.val=m+3
   . exact ly p mx
   . cases hg:g p.1 p.2
     . exact eZ hm g hB nh p.1 p.2 (by omega) (by omega) (by omega) (by omega) hg
     . exact nh p hg
lemma jI {β γ δ ε:Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
   (N:ℕ) (F:ℕ × β × γ × δ × ε->ℤ) :
   (∑ a∈range N,∑ b:β,∑ c:γ,∑ d:δ,∑ e:ε,F (a,b,c,d,e))=∑ x∈range N ×ˢ (univ:Finset β) ×ˢ (univ:Finset γ) ×ˢ
           (univ:Finset δ) ×ˢ (univ:Finset ε),F x:=by
 rw [sum_product];refine sum_congr rfl fun a _=>?_;rw [sum_product];refine sum_congr rfl fun b _=>?_;rw [sum_product];refine sum_congr rfl fun c _=>?_;rw [sum_product]
lemma cd {l m:ℕ} (h:l+2=m) (s:Fin (l+2)->Bool × Bool × Bool) :
   ae h (ae h.symm s)=s:=by funext i;simp [ae]
lemma dA {l m:ℕ} (h:l+2=m) (s:Fin m->Bool × Bool × Bool) :
   ae h.symm (ae h s)=s:=by funext i;simp [ae]
lemma dq {l m:ℕ} (h:l+2=m) {s1 s2:Fin (l+2)->Bool × Bool × Bool}
   (he:ae h.symm s1=ae h.symm s2):s1=s2:=by
 funext i;have:=congrFun he (i.cast h);simpa [ae] using this
lemma em {m:ℕ} (hm:2≤ m) {ac:ℕ}
   {mT mB mL mR:List aC}
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   {sT:Fin (mT.length+2)->Bool × Bool × Bool}
   {sB:Fin (mB.length+2)->Bool × Bool × Bool}
   {sL:Fin (mL.length+2)->Bool × Bool × Bool}
   {sR:Fin (mR.length+2)->Bool × Bool × Bool} {ad:ℕ}
   (hxs:ds ac mT mB mL mR sT sB sL sR ad) :
   (ae hmT.symm sT ⟨0,by omega⟩).2.2=(ae hmL.symm sL ⟨0,by omega⟩).2.2∧(ae hmT.symm sT ⟨m-1,by omega⟩).2.2=(ae hmR.symm sR ⟨0,by omega⟩).2.2∧(ae hmB.symm sB ⟨m-1,by omega⟩).2.2=(ae hmR.symm sR ⟨m-1,by omega⟩).2.2∧(ae hmB.symm sB ⟨0,by omega⟩).2.2=(ae hmL.symm sL ⟨m-1,by omega⟩).2.2:=by
 rcases hxs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTL,_,hTR,_,hBR,_,hBL,_⟩;have hT1:(⟨m-1,by omega⟩:Fin m).cast hmT.symm=⟨mT.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hB1:(⟨m-1,by omega⟩:Fin m).cast hmB.symm=⟨mB.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hL1:(⟨m-1,by omega⟩:Fin m).cast hmL.symm=⟨mL.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have hR1:(⟨m-1,by omega⟩:Fin m).cast hmR.symm=⟨mR.length+1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);exact ⟨hTL,by simpa [ae,hT1] using hTR,by simpa [ae,hB1,hR1] using hBR,by simpa [ae,hL1] using hBL⟩
abbrev jJ (mT mB mL mR:List aC):Type:=ℕ × (Fin (mT.length+2)->Bool × Bool × Bool) ×
   (Fin (mB.length+2)->Bool × Bool × Bool) ×
   (Fin (mL.length+2)->Bool × Bool × Bool) ×
   (Fin (mR.length+2)->Bool × Bool × Bool)
def jl (N:ℕ) (mT mB mL mR:List aC):Finset (jJ mT mB mL mR):=range N ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ univ
lemma eQ {N:ℕ} {mT mB mL mR:List aC} (x:jJ mT mB mL mR) :
   x∈jl N mT mB mL mR↔x.1< N:=by
 rcases x with ⟨a,b,c,d,e⟩
 show (a,(b,c,d,e))∈range N ×ˢ _↔a< N
 rw [mem_product,mem_range];simp
open scoped Classical in
lemma iV {m:ℕ} (hm:2≤ m) (N:ℕ) (hN:N=65536)
   (mT mB mL mR:List aC)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   (ad:ℕ) (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,p.1< m-2∧p.2< m-2) :
   (∑ x∈(jl N mT mB mL mR).filter (fun x=>ds x.1 mT mB mL mR x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ad),((ap mT x.2.1*ap mB x.2.2.1*ap mL x.2.2.2.1*ap mR x.2.2.2.2:ℕ):ℤ))=∑ g∈univ.filter (fun g:Fin (m+4)->Fin (m+4)->Bool=>az g=S∧ds (ak g) mT mB mL mR
       (ae hmT (aZ g)) (ae hmB (bi g))
       (ae hmL (bl g)) (ae hmR (bo g)) ad),((ap mT (ae hmT (aZ g))*ap mB (ae hmB (bi g))*ap mL (ae hmL (bl g))*ap mR (ae hmR (bo g)):ℕ):ℤ):=by
 classical
 refine sum_bij
   (fun (x:jJ mT mB mL mR) _=>bu m hm x.1
     (ae hmT.symm x.2.1) (ae hmB.symm x.2.2.1)
     (ae hmL.symm x.2.2.2.1) (ae hmR.symm x.2.2.2.2) S) ?_ ?_ ?_ ?_
 . intro x hx
   simp only [mem_filter,eQ,mem_univ,true_and] at hx ⊢
   obtain ⟨hTL,hTR,hBR,hBL⟩:=em hm hmT hmB hmL hmR hx.2
   have hrt:=cQ hm (hN ▸ hx.1) _ _ _ _ S hS hTL hTR hBR hBL
   rw [hrt.1,hrt.2.1,hrt.2.2.1,hrt.2.2.2.1,hrt.2.2.2.2.1,hrt.2.2.2.2.2,cd hmT,cd hmB,cd hmL,cd hmR]
   exact ⟨rfl,hx.2⟩
 . intro x1 hx1 x2 hx2 heq
   simp only [mem_filter,eQ] at hx1 hx2
   obtain ⟨h1TL,h1TR,h1BR,h1BL⟩:=em hm hmT hmB hmL hmR hx1.2
   obtain ⟨h2TL,h2TR,h2BR,h2BL⟩:=em hm hmT hmB hmL hmR hx2.2
   have my:=cQ hm (hN ▸ hx1.1) (ae hmT.symm x1.2.1) (ae hmB.symm x1.2.2.1)
     (ae hmL.symm x1.2.2.2.1) (ae hmR.symm x1.2.2.2.2) S hS h1TL h1TR h1BR h1BL
   have mz:=cQ hm (hN ▸ hx2.1) (ae hmT.symm x2.2.1) (ae hmB.symm x2.2.2.1)
     (ae hmL.symm x2.2.2.2.1) (ae hmR.symm x2.2.2.2.2) S hS h2TL h2TR h2BR h2BL
   refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
   . rw [← my.1,← mz.1,heq]
   . exact dq hmT (by rw [← my.2.1,← mz.2.1,heq])
   . exact dq hmB (by rw [← my.2.2.1,← mz.2.2.1,heq])
   . exact dq hmL (by rw [← my.2.2.2.1,← mz.2.2.2.1,heq])
   . exact dq hmR (by rw [← my.2.2.2.2.1,← mz.2.2.2.2.1,heq])
 . intro g hg
   simp only [mem_filter,mem_univ,true_and] at hg
   refine ⟨(ak g,ae hmT (aZ g),ae hmB (bi g),ae hmL (bl g),ae hmR (bo g)),?_,?_⟩
   . simp only [mem_filter,eQ];exact ⟨hN.symm ▸ hX g,hg.2⟩
   . rw [dA hmT,dA hmB,dA hmL,dA hmR,← hg.1]
     exact g3 hm g
 . intro x hx
   simp only [mem_filter,eQ] at hx
   obtain ⟨hTL,hTR,hBR,hBL⟩:=em hm hmT hmB hmL hmR hx.2
   have hrt:=cQ hm (hN ▸ hx.1) (ae hmT.symm x.2.1) (ae hmB.symm x.2.2.1)
     (ae hmL.symm x.2.2.2.1) (ae hmR.symm x.2.2.2.2) S hS hTL hTR hBR hBL
   rw [hrt.2.1,hrt.2.2.1,hrt.2.2.2.1,hrt.2.2.2.2.1,cd hmT,cd hmB,cd hmL,cd hmR]
open scoped Classical in
lemma fm {m:ℕ} (hm:2≤ m)
   (hcm:(List.range 65536).filter ax=bj)
   (mT mB mL mR:List aC)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m)
   (ad:ℕ) (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,p.1< m-2∧p.2< m-2) :
   aJ (aE mT) (aE mB) (aE mL) (aE mR) ad=∑ g:Fin (m+4)->Fin (m+4)->Bool,if az g=S∧ds (ak g) mT mB mL mR
            (ae hmT (aZ g)) (ae hmB (bi g))
            (ae hmL (bl g)) (ae hmR (bo g)) ad
       then ((ap mT (ae hmT (aZ g))*ap mB (ae hmB (bi g))*ap mL (ae hmL (bl g))*ap mR (ae hmR (bo g)):ℕ):ℤ)
       else 0:=by
 classical
 rw [eC hcm mT mB mL mR ad]
 have oL:=jI 65536 (fun x:jJ mT mB mL mR=>if ds x.1 mT mB mL mR x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ad then
     ((ap mT x.2.1*ap mB x.2.2.1*ap mL x.2.2.2.1*ap mR x.2.2.2.2:ℕ):ℤ) else 0)
 change (∑ a∈range 65536,∑ b,∑ c,∑ d,∑ e,_)=_
 rw [oL]
 change (∑ x∈jl 65536 mT mB mL mR,_)=_
 rw [← sum_filter,← sum_filter]
 exact iV hm 65536 rfl mT mB mL mR hmT hmB hmL hmR ad S hS
lemma fk {m:ℕ} (hm:2≤ m) (g:Fin (m+4)->Fin (m+4)->Bool)
   (mT mB mL mR:List aC)
   (hmT:mT.length+2=m) (hmB:mB.length+2=m)
   (hmL:mL.length+2=m) (hmR:mR.length+2=m) (ad:ℕ) (hcE:ad≤ 3)
   (i4 :
     (∀ k:Fin mT.length,aA (mT.get k) (g ⟨1,cb _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aD _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,aD _⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin mB.length,aA (mB.get k) (g ⟨m+2,bN m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aM m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aM m⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin mL.length,aA (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,cb _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aD _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,aD _⟩))->(∀ k:Fin mR.length,aA (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bN m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aM m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aM m⟩))->bX g=(g ⟨2,aD _⟩ ⟨2,aD _⟩).toNat+(g ⟨2,aD _⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨2,aD _⟩).toNat+aj mT (ae hmT (aZ g))+aj mB (ae hmB (bi g))+aj mL (ae hmL (bl g))+aj mR (ae hmR (bo g))+ad) :
   ds (ak g) mT mB mL mR
     (ae hmT (aZ g)) (ae hmB (bi g))
     (ae hmL (bl g)) (ae hmR (bo g)) ad↔(ea hm g∧bX g≤ 3∧(∀ k:Fin mT.length,aA (mT.get k) (g ⟨1,cb _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aD _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,aD _⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin mB.length,aA (mB.get k) (g ⟨m+2,bN m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aM m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aM m⟩ ⟨k.val+4,by omega⟩))∧(∀ k:Fin mL.length,aA (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,cb _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aD _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,aD _⟩))∧(∀ k:Fin mR.length,aA (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bN m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aM m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aM m⟩))):=by
 set tc:=(g ⟨2,aD _⟩ ⟨2,aD _⟩).toNat+(g ⟨2,aD _⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨2,aD _⟩).toNat+aj mT (ae hmT (aZ g))+aj mB (ae hmB (bi g))+aj mL (ae hmL (bl g))+aj mR (ae hmR (bo g))
 unfold ds ea;simp only [jj,jk,gD hm];have nD:(⟨mT.length+1,by omega⟩:Fin (mT.length+2)).cast hmT=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nG:(⟨mB.length+1,by omega⟩:Fin (mB.length+2)).cast hmB=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nA:(⟨mL.length+1,by omega⟩:Fin (mL.length+2)).cast hmL=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have nB:(⟨mR.length+1,by omega⟩:Fin (mR.length+2)).cast hmR=⟨m-1,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have ob:(⟨mT.length,by omega⟩:Fin (mT.length+2)).cast hmT=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have oj:(⟨mB.length,by omega⟩:Fin (mB.length+2)).cast hmB=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have oi:(⟨mL.length,by omega⟩:Fin (mL.length+2)).cast hmL=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have n3:(⟨mR.length,by omega⟩:Fin (mR.length+2)).cast hmR=⟨m-2,by omega⟩:=Fin.ext (by simp only [Fin.val_cast];omega);have h0T:(⟨0,by omega⟩:Fin (mT.length+2)).cast hmT=⟨0,by omega⟩:=rfl;have h0B:(⟨0,by omega⟩:Fin (mB.length+2)).cast hmB=⟨0,by omega⟩:=rfl;have h0L:(⟨0,by omega⟩:Fin (mL.length+2)).cast hmL=⟨0,by omega⟩:=rfl;have h0R:(⟨0,by omega⟩:Fin (mR.length+2)).cast hmR=⟨0,by omega⟩:=rfl;have h1T:(⟨1,by omega⟩:Fin (mT.length+2)).cast hmT=⟨1,by omega⟩:=rfl;have h1B:(⟨1,by omega⟩:Fin (mB.length+2)).cast hmB=⟨1,by omega⟩:=rfl;have h1L:(⟨1,by omega⟩:Fin (mL.length+2)).cast hmL=⟨1,by omega⟩:=rfl;have h1R:(⟨1,by omega⟩:Fin (mR.length+2)).cast hmR=⟨1,by omega⟩:=rfl;simp only [ae,nD,nG,nA,nB,ob,oj,oi,n3,h0T,h0B,h0L,h0R,h1T,h1B,h1L,h1R];have mm:(aZ g ⟨0,by omega⟩).2.2=(bl g ⟨0,by omega⟩).2.2:=rfl
 have l6:(aZ g ⟨m-1,by omega⟩).2.2=(bo g ⟨0,by omega⟩).2.2:=by
   simp only [aZ,bo];exact congrArg₂ g (Fin.ext rfl) (Fin.ext (by dsimp only;try omega))
 have mG:(bi g ⟨m-1,by omega⟩).2.2=(bo g ⟨m-1,by omega⟩).2.2:=by
   simp only [bi,bo];exact congrArg₂ g (Fin.ext (by dsimp only;try omega)) (Fin.ext (by dsimp only;try omega))
 have mA:(bi g ⟨0,by omega⟩).2.2=(bl g ⟨m-1,by omega⟩).2.2:=by
   simp only [bi,bl];exact congrArg₂ g (Fin.ext (by dsimp only;try omega)) (Fin.ext rfl)
 have nr:(aZ g ⟨0,by omega⟩).2.2.toNat+(aZ g ⟨m-1,by omega⟩).2.2.toNat+(bi g ⟨m-1,by omega⟩).2.2.toNat+(bi g ⟨0,by omega⟩).2.2.toNat+aj mT (ae hmT (aZ g))+aj mB (ae hmB (bi g))+aj mL (ae hmL (bl g))+aj mR (ae hmR (bo g))=tc:=by
   dsimp only [tc,aZ,bi];have hm1:(⟨m-1+2,by omega⟩:Fin (m+4))=⟨m+1,aM m⟩:=Fin.ext (by dsimp only;try omega);rw [hm1]
 have oA:(∀ k:Fin mT.length,aA (mT.get k) (aZ g ⟨k.val+1,by omega⟩).2.1
     (aZ g ⟨k.val+1,by omega⟩).2.2 (aZ g ⟨k.val,by omega⟩).2.2 (aZ g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mT.length,aA (mT.get k) (g ⟨1,cb _⟩ ⟨k.val+3,by omega⟩)
       (g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aD _⟩ ⟨k.val+2,by omega⟩)
       (g ⟨2,aD _⟩ ⟨k.val+4,by omega⟩)):=Iff.rfl
 have oY:(∀ k:Fin mB.length,aA (mB.get k) (bi g ⟨k.val+1,by omega⟩).2.1
     (bi g ⟨k.val+1,by omega⟩).2.2 (bi g ⟨k.val,by omega⟩).2.2 (bi g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mB.length,aA (mB.get k) (g ⟨m+2,bN m⟩ ⟨k.val+3,by omega⟩)
       (g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aM m⟩ ⟨k.val+2,by omega⟩)
       (g ⟨m+1,aM m⟩ ⟨k.val+4,by omega⟩)):=Iff.rfl
 have ox:(∀ k:Fin mL.length,aA (mL.get k) (bl g ⟨k.val+1,by omega⟩).2.1
     (bl g ⟨k.val+1,by omega⟩).2.2 (bl g ⟨k.val,by omega⟩).2.2 (bl g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mL.length,aA (mL.get k) (g ⟨k.val+3,by omega⟩ ⟨1,cb _⟩)
       (g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩) (g ⟨k.val+2,by omega⟩ ⟨2,aD _⟩)
       (g ⟨k.val+4,by omega⟩ ⟨2,aD _⟩)):=Iff.rfl
 have oS:(∀ k:Fin mR.length,aA (mR.get k) (bo g ⟨k.val+1,by omega⟩).2.1
     (bo g ⟨k.val+1,by omega⟩).2.2 (bo g ⟨k.val,by omega⟩).2.2 (bo g ⟨k.val+2,by omega⟩).2.2)↔(∀ k:Fin mR.length,aA (mR.get k) (g ⟨k.val+3,by omega⟩ ⟨m+2,bN m⟩)
       (g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩) (g ⟨k.val+2,by omega⟩ ⟨m+1,aM m⟩)
       (g ⟨k.val+4,by omega⟩ ⟨m+1,aM m⟩)):=Iff.rfl
 simp only [nr];simp only [mm,l6,mG,mA,true_and,oA,oY,ox,oS];constructor
 . rintro ⟨h1,h2,h3,h4,h5,h6,h7,⟨h8a,h8b⟩,⟨h9a,h9b⟩,⟨h10a,h10b⟩,⟨h11a,h11b⟩,es,h13,h14,h15,h16,h17,h18,h19⟩
   have hc:=i4 h8b h9b h10b h11b;refine ⟨⟨h1,by omega,h4,h5,h6,h7,h8a,h9a,h10a,h11a,es,h13,h14,h15,h16,h17,h18,h19⟩,by omega,h8b,h9b,h10b,h11b⟩
 . rintro ⟨⟨h1,h2,h4,h5,h6,h7,h8a,h9a,h10a,h11a,es,h13,h14,h15,h16,h17,h18,h19⟩,hle3,h8b,h9b,h10b,h11b⟩
   have hc:=i4 h8b h9b h10b h11b;refine ⟨h1,by omega,by omega,h4,h5,h6,h7,⟨h8a,h8b⟩,⟨h9a,h9b⟩,⟨h10a,h10b⟩,⟨h11a,h11b⟩,es,h13,h14,h15,h16,h17,h18,h19⟩
open scoped Classical in
noncomputable def aH (m:ℕ) (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop):ℤ:=∑ g:Fin (m+4)->Fin (m+4)->Bool,if aP g∧aV g∧bX g≤ 3∧P g then 1 else 0
lemma dW {m:ℕ} (P Q:(Fin (m+4)->Fin (m+4)->Bool)->Prop)
   (h:∀ g,aP g->aV g->bX g≤ 3->(P g↔Q g)) :
   aH m P=aH m Q:=by
 classical
 unfold aH;refine sum_congr rfl fun g _=>?_
 by_cases dj:aP g∧aV g∧bX g≤ 3
 . simp [dj,h g dj.1 dj.2.1 dj.2.2]
 . rw [if_neg (fun hx=>dj ⟨hx.1,hx.2.1,hx.2.2.1⟩),if_neg (fun hx=>dj ⟨hx.1,hx.2.1,hx.2.2.1⟩)]
lemma ep {m:ℕ} (P Q:(Fin (m+4)->Fin (m+4)->Bool)->Prop)
   (nO:∀ g,aP g->aV g->bX g≤ 3->¬(P g∧Q g)) :
   aH m (fun g=>P g∨Q g)=aH m P+aH m Q:=by
 classical
 unfold aH;rw [← sum_add_distrib];refine sum_congr rfl fun g _=>?_
 by_cases hb:aP g∧aV g∧bX g≤ 3
 . by_cases hP:P g <;> by_cases hQ:Q g
   . exfalso;exact nO g hb.1 hb.2.1 hb.2.2 ⟨hP,hQ⟩
   . simp [hb,hP,hQ]
   . simp [hb,hP,hQ]
   . simp [hb,hP,hQ]
 . rw [if_neg (fun hx=>hb ⟨hx.1,hx.2.1,hx.2.2.1⟩),if_neg (fun hx=>hb ⟨hx.1,hx.2.1,hx.2.2.1⟩),if_neg (fun hx=>hb ⟨hx.1,hx.2.1,hx.2.2.1⟩),add_zero]
lemma jq {m:ℕ} (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop) :
   aH m (fun g=>P (fun i j=>g j i))=aH m P:=by
 classical
 unfold aH
 let e:(Fin (m+4)->Fin (m+4)->Bool) ≃ (Fin (m+4)->Fin (m+4)->Bool):={ toFun:=fun g i j=>g j i,invFun:=fun g i j=>g j i,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
 refine Fintype.sum_equiv e _ _ fun g=>?_
 have jt:(aP g∧aV g∧bX g≤ 3)↔(aP (e g)∧aV (e g)∧bX (e g)≤ 3):=by
   have i4:∀ g',bX (e g')=bX g':=fun g'=>by
     rw [dr,dr,sum_comm];rfl
   constructor
   . rintro ⟨hB,hN,hc⟩
     have hv:=(fF ⟨g,hB,hN⟩).2;exact ⟨hv.1,hv.2,by rw [i4];exact hc⟩
   . rintro ⟨hB,hN,hc⟩
     have hv:=(fF ⟨e g,hB,hN⟩).2;exact ⟨hv.1,hv.2,by rw [← i4];exact hc⟩
 by_cases hP:P (e g) <;> by_cases h1:aP g∧aV g∧bX g≤ 3
 . rw [if_pos ⟨h1.1,h1.2.1,h1.2.2,hP⟩,if_pos ⟨(jt.mp h1).1,(jt.mp h1).2.1,(jt.mp h1).2.2,hP⟩]
 . rw [if_neg (by tauto),if_neg (by intro h;exact h1 (jt.mpr ⟨h.1,h.2.1,h.2.2.1⟩))]
 . rw [if_neg (by tauto),if_neg (by tauto)]
 . rw [if_neg (by tauto),if_neg (by tauto)]
def ay (k:ℕ):List aC:=List.replicate k .plain
def bk (k:ℕ):List aC:=.intReq :: List.replicate (k-1) .plain
def bY (k:ℕ):List aC:=.int2zReq :: List.replicate (k-1) .plain
lemma bI (k:ℕ):(ay k).length=k:=List.length_replicate
lemma bG (k:ℕ) (i:Fin (ay k).length):(ay k).get i=.plain:=by
 rw [List.get_eq_getElem];simp [ay]
lemma cq {k j:ℕ} (hj:j< k):(aI k j).length=k:=by
 unfold aI;simp only [List.length_append,List.length_replicate,List.length_singleton];omega
lemma c6 {k:ℕ} (hk:1≤ k):(bk k).length=k:=by
 unfold bk;simp only [List.length_cons,List.length_replicate];omega
lemma dk {k:ℕ} (hk:1≤ k):(bY k).length=k:=by
 unfold bY;simp only [List.length_cons,List.length_replicate];omega
lemma ce (k:ℕ) (md:aC) (h:md≠.int2zReq) :
   bb (List.replicate k md)=1:=by
 induction k with
 | zero=>rfl
 | succ k ih=>unfold bb at ih ⊢;cases md <;> simp_all
lemma fM (l1 l2:List aC) :
   bb (l1 ++ l2)=bb l1*bb l2:=by
 simp [bb]
lemma ji (k:ℕ):bb (ay k)=1:=ce k .plain (by decide)
lemma jF (k j:ℕ):bb (aI k j)=1:=by
 unfold aI;rw [fM,fM,ce _ _ (by decide),ce _ _ (by decide)];rfl
lemma jR (k:ℕ):bb (bk k)=1:=by
 unfold bk bb;simp only [List.map_cons,List.prod_cons,one_mul];exact ce (k-1) .plain (by decide)
lemma kb (k:ℕ):bb (bY k)=2:=by
 unfold bY bb;simp only [List.map_cons,List.prod_cons];rw [show (List.map (fun m=>match m with | aC.int2zReq=>2 | _=>1) (List.replicate (k-1) aC.plain)).prod=bb (List.replicate (k-1) aC.plain) from rfl,ce (k-1) .plain (by decide),mul_one]
lemma dL {aa:List aC} (h:∀ k:Fin aa.length,aa.get k≠.int2zReq)
   (s:Fin (aa.length+2)->Bool × Bool × Bool):ap aa s=1:=by
 unfold ap;refine prod_eq_one fun k _=>?_;have hk:=h k
 cases hmd:aa.get k <;> simp_all [ju]
lemma hZ (k:ℕ) (s:Fin ((ay k).length+2)->Bool × Bool × Bool) :
   ap (ay k) s=1:=dL (fun i=>by rw [bG];decide) s
lemma ef {m:ℕ} (hm:2≤ m) (s:Fin m->Bool × Bool × Bool) :
   aj (ay (m-2)) (ae (by rw [bI];omega) s)=∑ k:Fin (m-2),(s ⟨k.val+1,by omega⟩).2.2.toNat:=by
 unfold aj ae;refine Fintype.sum_equiv (finCongr (bI (m-2))) _ _ fun k=>?_;rw [bG];rfl
lemma dx {k j:ℕ} (hj:j< k) (i:Fin (aI k j).length) :
   (aI k j).get i=if i.val=j then .intReq else .plain:=by
 have hi:i.val< k:=by have:=i.isLt;have:=cq hj;omega
 rw [List.get_eq_getElem];simp only [aI]
 by_cases hlt:i.val< j
 . rw [if_neg (by omega),List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp;omega)]
   simp
 . by_cases heq:i.val=j
   . rw [if_pos heq,List.getElem_append_left (by simp;omega),List.getElem_append_right (by simp;omega)]
     simp [heq]
   . rw [if_neg heq,List.getElem_append_right (by simp;omega)]
     simp
lemma dU {k:ℕ} (_hk:1≤ k) (i:Fin (bk k).length) :
   (bk k).get i=if i.val=0 then .intReq else .plain:=by
 rw [List.get_eq_getElem];rcases i with ⟨v,hv⟩
 cases v with
 | zero=>simp [bk]
 | succ v=>simp [bk]
lemma eY {k:ℕ} (_hk:1≤ k) (i:Fin (bY k).length) :
   (bY k).get i=if i.val=0 then .int2zReq else .plain:=by
 rw [List.get_eq_getElem];rcases i with ⟨v,hv⟩
 cases v with
 | zero=>simp [bY]
 | succ v=>simp [bY]
lemma kB {k j:ℕ} (hj:j< k) (s:Fin ((aI k j).length+2)->Bool × Bool × Bool) :
   ap (aI k j) s=1:=dL (fun i=>by rw [dx hj];split_ifs <;> decide) s
lemma kS {k:ℕ} (hk:1≤ k) (s:Fin ((bk k).length+2)->Bool × Bool × Bool) :
   ap (bk k) s=1:=dL (fun i=>by rw [dU hk];split_ifs <;> decide) s
lemma lj {m:ℕ} (hm:3≤ m) (s:Fin m->Bool × Bool × Bool) :
   ap (bY (m-2)) (ae (by rw [dk (by omega)];omega) s)=if (s ⟨1,by omega⟩).2.2 then 1 else 2:=by
 unfold ap ae;have j0:(bY (m-2)).length=m-2:=dk (by omega);have h0:(⟨0,by omega⟩:Fin (bY (m-2)).length)∈univ:=mem_univ _;rw [prod_eq_single ⟨0,by omega⟩]
 . rw [eY (by omega)];simp only [↓reduceIte,ju]
   congr 2
 . intro b _ hne
   rw [eY (by omega),if_neg (fun h=>hne (Fin.ext h))];rfl
 . intro h;exact absurd h0 h
lemma kA {m c:ℕ} (hm:3≤ m) (hc:c< m-2) (s:Fin m->Bool × Bool × Bool) :
   aj (aI (m-2) c) (ae (by rw [cq hc];omega) s)+(s ⟨c+1,by omega⟩).2.2.toNat=∑ k:Fin (m-2),(s ⟨k.val+1,by omega⟩).2.2.toNat:=by
 have j0:(aI (m-2) c).length=m-2:=cq hc;unfold aj ae
 have h1:(∑ k:Fin (aI (m-2) c).length,gI ((aI (m-2) c).get k) (s ((⟨k.val+1,by omega⟩:Fin ((aI (m-2) c).length+2)).cast (by rw [j0];omega))))=∑ k:Fin (m-2),if k.val=c then 0 else (s ⟨k.val+1,by omega⟩).2.2.toNat:=by
   refine Fintype.sum_equiv (finCongr j0) _ _ fun k=>?_;rw [dx hc];simp only [finCongr_apply,Fin.val_cast,Fin.cast_mk];split_ifs <;> rfl
 rw [h1];have fI:=add_sum_erase univ (fun k:Fin (m-2)=>(s ⟨k.val+1,by omega⟩).2.2.toNat)
   (mem_univ ⟨c,hc⟩)
 have kI:=add_sum_erase univ
   (fun k:Fin (m-2)=>if k.val=c then 0 else (s ⟨k.val+1,by omega⟩).2.2.toNat)
   (mem_univ ⟨c,hc⟩)
 rw [← kI,← fI];simp only [↓reduceIte,zero_add];rw [add_comm]
 congr 1
 refine sum_congr rfl fun k hk=>?_;have hne:k.val≠c:=fun h=>(mem_erase.mp hk).1 (Fin.ext h);rw [if_neg hne]
lemma kR {m:ℕ} (hm:3≤ m) (s:Fin m->Bool × Bool × Bool) :
   aj (bk (m-2)) (ae (by rw [c6 (by omega)];omega) s)+(s ⟨1,by omega⟩).2.2.toNat=∑ k:Fin (m-2),(s ⟨k.val+1,by omega⟩).2.2.toNat:=by
 have j0:(bk (m-2)).length=m-2:=c6 (by omega);unfold aj ae
 have h1:(∑ k:Fin (bk (m-2)).length,gI ((bk (m-2)).get k) (s ((⟨k.val+1,by omega⟩:Fin ((bk (m-2)).length+2)).cast (by rw [j0];omega))))=∑ k:Fin (m-2),if k.val=0 then 0 else (s ⟨k.val+1,by omega⟩).2.2.toNat:=by
   refine Fintype.sum_equiv (finCongr j0) _ _ fun k=>?_;rw [dU (by omega)];simp only [finCongr_apply,Fin.val_cast,Fin.cast_mk];split_ifs <;> rfl
 rw [h1];have fI:=add_sum_erase univ (fun k:Fin (m-2)=>(s ⟨k.val+1,by omega⟩).2.2.toNat)
   (mem_univ ⟨0,by omega⟩)
 have kI:=add_sum_erase univ
   (fun k:Fin (m-2)=>if k.val=0 then 0 else (s ⟨k.val+1,by omega⟩).2.2.toNat)
   (mem_univ ⟨0,by omega⟩)
 rw [← kI,← fI];simp only [↓reduceIte,zero_add];rw [add_comm]
 congr 1
 refine sum_congr rfl fun k hk=>?_;have hne:k.val≠0:=fun h=>(mem_erase.mp hk).1 (Fin.ext h);rw [if_neg hne]
lemma li {m:ℕ} (hm:3≤ m) (s:Fin m->Bool × Bool × Bool) :
   aj (bY (m-2)) (ae (by rw [dk (by omega)];omega) s)=∑ k:Fin (m-2),(s ⟨k.val+1,by omega⟩).2.2.toNat:=by
 unfold aj ae;refine Fintype.sum_equiv (finCongr (dk (by omega))) _ _ fun k=>?_;rw [eY (by omega)];split_ifs <;> rfl
lemma c8 {m r0 c0:ℕ} (hm:2≤ m) {g:Fin (m+4)->Fin (m+4)->Bool}
   (hs:az g={(r0,c0)}) (hr0:r0< m-2) (hc0:c0< m-2) :
   g ⟨r0+3,by omega⟩ ⟨c0+3,by omega⟩=true∧∀ r c:ℕ,r< m-2->c< m-2->(r,c)≠(r0,c0)->∀ (h1:r+3< m+4) (h2:c+3< m+4),g ⟨r+3,h1⟩ ⟨c+3,h2⟩=false:=by
 refine ⟨?_,?_⟩
 . have:(r0,c0)∈az g:=by rw [hs];simp
   exact (aY.mp this).2.2.2.2
 . intro r c hr hc hne h1 h2
   cases hg:g ⟨r+3,h1⟩ ⟨c+3,h2⟩ with
   | false=>rfl
   | true=>
       exfalso;have:(r,c)∈az g:=aY.mpr ⟨hr,hc,h1,h2,hg⟩;rw [hs,mem_singleton] at this;exact hne this
lemma iv {m c:ℕ} (hm:4≤ m) (hc1:1≤ c) (hc2:c< m-3)
   (hcm:(List.range 65536).filter ax=bj) :
   aH m (fun g=>az g={(0,c)})=aJ (aE (aI (m-2) c))
       (aE (ay (m-2)))
       (aE (ay (m-2)))
       (aE (ay (m-2))) 2:=by
 classical
 have hc:c< m-2:=by omega
 have lG:(aI (m-2) c).length+2=m:=by rw [cq hc];omega
 have ej:(ay (m-2)).length+2=m:=by rw [bI];omega
 rw [fm (by omega) hcm _ _ _ _ lG ej ej ej 2 {(0,c)} (by simp;omega)];unfold aH;refine sum_congr rfl fun g _=>?_;simp only [kB hc,hZ,mul_one,Nat.cast_one]
 by_cases hs:az g={(0,c)}
 . obtain ⟨hpt,hother⟩:=c8 (by omega) hs (by omega) hc
   have i4 :
       (∀ k:Fin (aI (m-2) c).length,aA ((aI (m-2) c).get k)
         (g ⟨1,cb _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩)
         (g ⟨2,aD _⟩ ⟨k.val+2,by omega⟩) (g ⟨2,aD _⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin (ay (m-2)).length,aA ((ay (m-2)).get k)
         (g ⟨m+2,bN m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩)
         (g ⟨m+1,aM m⟩ ⟨k.val+2,by omega⟩) (g ⟨m+1,aM m⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin (ay (m-2)).length,aA ((ay (m-2)).get k)
         (g ⟨k.val+3,by omega⟩ ⟨1,cb _⟩) (g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩)
         (g ⟨k.val+2,by omega⟩ ⟨2,aD _⟩) (g ⟨k.val+4,by omega⟩ ⟨2,aD _⟩))->(∀ k:Fin (ay (m-2)).length,aA ((ay (m-2)).get k)
         (g ⟨k.val+3,by omega⟩ ⟨m+2,bN m⟩) (g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩)
         (g ⟨k.val+2,by omega⟩ ⟨m+1,aM m⟩) (g ⟨k.val+4,by omega⟩ ⟨m+1,aM m⟩))->bX g=(g ⟨2,aD _⟩ ⟨2,aD _⟩).toNat+(g ⟨2,aD _⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨2,aD _⟩).toNat+aj (aI (m-2) c) (ae lG (aZ g))+aj (ay (m-2)) (ae ej (bi g))+aj (ay (m-2)) (ae ej (bl g))+aj (ay (m-2)) (ae ej (bo g))+2:=by
     intro hT _ _ _;have mw:c< (aI (m-2) c).length:=by rw [cq hc];exact hc
     have oO:g ⟨2,aD _⟩ ⟨c+3,by omega⟩=true:=by
       have:=hT ⟨c,mw⟩;rw [dx hc] at this;simpa [aA] using this
     have oy:=kA (by omega) hc (aZ g)
     have nK:(aZ g ⟨c+1,by omega⟩).2.2.toNat=1:=by
       dsimp only [aZ];rw [oO];rfl
     rw [dY (by omega) g,hs,card_singleton];rw [ef (by omega),ef (by omega),ef (by omega)];unfold eO;have nN:(∑ k:Fin (m-2),(aZ g ⟨k.val+1,by omega⟩).2.2.toNat)=∑ k:Fin (m-2),(g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩).toNat:=rfl;have nY:(∑ k:Fin (m-2),(bi g ⟨k.val+1,by omega⟩).2.2.toNat)=∑ k:Fin (m-2),(g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩).toNat:=rfl;have nU:(∑ k:Fin (m-2),(bl g ⟨k.val+1,by omega⟩).2.2.toNat)=∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩).toNat:=rfl;have of:(∑ k:Fin (m-2),(bo g ⟨k.val+1,by omega⟩).2.2.toNat)=∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩).toNat:=rfl;omega
   have jt:(aP g∧aV g∧bX g≤ 3∧az g={(0,c)})↔(az g={(0,c)}∧ds (ak g) (aI (m-2) c) (ay (m-2))
         (ay (m-2)) (ay (m-2)) (ae lG (aZ g))
         (ae ej (bi g)) (ae ej (bl g)) (ae ej (bo g)) 2):=by
     rw [fk (by omega) g _ _ _ _ lG ej ej ej 2 (by omega) i4];rw [← and_assoc,eh (by omega) g]
     have hnb:(∃ q,bT (⟨3,cc _⟩,⟨c+3,by omega⟩) q∧g q.1 q.2=true)↔g ⟨2,aD _⟩ ⟨c+3,by omega⟩=true:=by
       rw [au g ⟨3,cc _⟩ ⟨c+3,by omega⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true];have hf1:g ⟨4,by omega⟩ ⟨c+3,by omega⟩=false:=hother 1 c (by omega) hc (by simp) (by omega) (by omega)
       have hf2:g ⟨3,cc _⟩ ⟨c+2,by omega⟩=false:=by
         have:=hother 0 (c-1) (by omega) (by omega) (by simp;omega) (by omega) (by omega);exact (congrArg₂ g rfl (Fin.ext (by dsimp only;try omega))).trans this
       have hf3:g ⟨3,cc _⟩ ⟨c+4,by omega⟩=false:=hother 0 (c+1) (by omega) (by omega) (by simp) (by omega) (by omega);have h1:g ⟨3-1,by omega⟩ ⟨c+3,by omega⟩=g ⟨2,aD _⟩ ⟨c+3,by omega⟩:=rfl;have h2:g ⟨3+1,by omega⟩ ⟨c+3,by omega⟩=false:=hf1;have h3:g ⟨3,cc _⟩ ⟨c+3-1,by omega⟩=false:=(congrArg₂ g rfl (Fin.ext (by dsimp only;try omega))).trans hf2;have h4:g ⟨3,cc _⟩ ⟨c+3+1,by omega⟩=false:=hf3;simp only [h1,h2,h3,h4,Bool.false_eq_true,or_false]
     constructor
     . rintro ⟨⟨dj,hcb,kK⟩,hc3,_⟩
       have h0c:(0,c)∈az g:=by rw [hs];simp
       have ns:g ⟨2,aD _⟩ ⟨c+3,by omega⟩=true:=hnb.mp (kK (0,c) h0c);refine ⟨hs,dj,hc3,?_,?_,?_,?_⟩
       . intro k;rw [dx hc]
         have hk:k.val< m-2:=by have:=k.isLt;have:=cq hc;omega
         split_ifs with hkc
         . exact (congrArg₂ g rfl (Fin.ext (by dsimp only;try omega))).trans ns
         . intro hgt
           rcases (hcb ⟨k.val,hk⟩).1 hgt with a | b | c' | d
           . exact Or.inl a
           . exact Or.inr (Or.inl b)
           . exact Or.inr (Or.inr c')
           . exfalso
             have:=hother 0 k.val (by omega) hk (by simp [hkc]) (by omega) (by omega);simp [this] at d
       . intro k;simp only [bG,aA]
         intro hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=bI (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.1 hgt with a | b | c' | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c')
         . exfalso
           have:=hother (m-3) k.val (by omega) hk (by simp;omega) (by omega) (by omega);have lz:(⟨m-3+3,by omega⟩:Fin (m+4))=⟨m,by omega⟩:=Fin.ext (by dsimp only;try omega);rw [lz] at this;simp [this] at d
       . intro k;simp only [bG,aA]
         intro hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=bI (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.1 hgt with a | b | c' | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c')
         . exfalso
           have:=hother k.val 0 hk (by omega) (by simp;omega) (by omega) (by omega);simp [this] at d
       . intro k;simp only [bG,aA]
         intro hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=bI (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.2 hgt with a | b | c' | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c')
         . exfalso
           have:=hother k.val (m-3) hk (by omega) (by simp;omega) (by omega) (by omega);have lz:(⟨m-3+3,by omega⟩:Fin (m+4))=⟨m,by omega⟩:=Fin.ext (by dsimp only;try omega);rw [lz] at this;simp [this] at d
     . rintro ⟨_,dj,hc3,hT,hB,hL,hR⟩
       have mw:c< (aI (m-2) c).length:=by rw [cq hc];exact hc
       have ns:g ⟨2,aD _⟩ ⟨c+3,by omega⟩=true:=by
         have:=hT ⟨c,mw⟩;rw [dx hc] at this;simpa [aA] using this
       refine ⟨⟨dj,fun k=>?_,fun p hp=>?_⟩,hc3,hs⟩
       . have hkE:k.val< (aI (m-2) c).length:=by rw [cq hc];exact k.isLt
         have hkP:k.val< (ay (m-2)).length:=by rw [bI];exact k.isLt
         refine ⟨fun hgt=>?_,fun hgt=>by have:=hB ⟨k.val,hkP⟩;simp only [bG,aA] at this;rcases this hgt with a | b | c';exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c')),fun hgt=>by have:=hL ⟨k.val,hkP⟩;simp only [bG,aA] at this;rcases this hgt with a | b | c';exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c')),fun hgt=>by have:=hR ⟨k.val,hkP⟩;simp only [bG,aA] at this;rcases this hgt with a | b | c';exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c'))⟩
         by_cases hkc:k.val=c
         . exact Or.inr (Or.inr (Or.inr ((congrArg₂ g rfl (Fin.ext (by dsimp only;try omega))).trans hpt)))
         . have:=hT ⟨k.val,hkE⟩;rw [dx hc,if_neg hkc] at this
           rcases this hgt with a | b | c'
           . exact Or.inl a
           . exact Or.inr (Or.inl b)
           . exact Or.inr (Or.inr (Or.inl c'))
       . rw [hs,mem_singleton] at hp;subst hp
         exact hnb.mpr ns
   by_cases h:aP g∧aV g∧bX g≤ 3∧az g={(0,c)}
   . rw [if_pos h,if_pos (jt.mp h)]
   . rw [if_neg h,if_neg (mt jt.mpr h)]
 . rw [if_neg (fun h=>hs h.2.2.2),if_neg (fun h=>hs h.1)]
lemma iY {m:ℕ} (hm:4≤ m)
   (hcm:(List.range 65536).filter ax=bj) :
   aH m (fun g=>az g={(0,0)})=aJ (aE (bk (m-2)))
       (aE (ay (m-2)))
       (aE (bY (m-2)))
       (aE (ay (m-2))) 2:=by
 classical
 have lF:(bk (m-2)).length+2=m:=by rw [c6 (by omega)];omega
 have lC:(bY (m-2)).length+2=m:=by rw [dk (by omega)];omega
 have ej:(ay (m-2)).length+2=m:=by rw [bI];omega
 have n5:∀ g:Fin (m+4)->Fin (m+4)->Bool,aV g->az g={(0,0)}->g ⟨2,aD _⟩ ⟨3,cc _⟩=true∨g ⟨3,cc _⟩ ⟨2,aD _⟩=true:=by
   intro g hN hs;obtain ⟨hpt,hother⟩:=c8 (by omega) hs (by omega) (by omega);obtain ⟨q,hadj,hqt⟩:=hN (⟨3,cc _⟩,⟨3,cc _⟩);rw [hpt] at hqt;have h4:=(au g ⟨3,cc _⟩ ⟨3,cc _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true).mp ⟨q,hadj,hqt⟩;have hf1:g ⟨4,by omega⟩ ⟨3,cc _⟩=false:=hother 1 0 (by omega) (by omega) (by simp) (by omega) (by omega);have hf2:g ⟨3,cc _⟩ ⟨4,by omega⟩=false:=hother 0 1 (by omega) (by omega) (by simp) (by omega) (by omega);rcases h4 with a | b | c | d
   . exact Or.inl a
   . rw [hf1] at b;cases b
   . exact Or.inr c
   . rw [hf2] at d;cases d
 let PA:=fun g:Fin (m+4)->Fin (m+4)->Bool=>az g={(0,0)}∧g ⟨2,aD _⟩ ⟨3,cc _⟩=true∧g ⟨3,cc _⟩ ⟨2,aD _⟩=true
 let PB:=fun g:Fin (m+4)->Fin (m+4)->Bool=>az g={(0,0)}∧g ⟨2,aD _⟩ ⟨3,cc _⟩=true∧g ⟨3,cc _⟩ ⟨2,aD _⟩=false
 let PC:=fun g:Fin (m+4)->Fin (m+4)->Bool=>az g={(0,0)}∧g ⟨2,aD _⟩ ⟨3,cc _⟩=false∧g ⟨3,cc _⟩ ⟨2,aD _⟩=true
 have fI:aH m (fun g=>az g={(0,0)})=aH m PA+aH m PB+aH m PC:=by
   rw [← ep PA PB (fun g _ _ _ ⟨h1,h2⟩=>by dsimp only [PA,PB] at h1 h2;rw [h1.2.2] at h2;cases h2.2.2)]
   rw [← ep (fun g=>PA g∨PB g) PC (fun g _ _ _ ⟨h1,h2⟩=>by
     dsimp only [PA,PB,PC] at h1 h2;rcases h1 with h1 | h1 <;> (rw [h1.2.1] at h2;cases h2.2.1))]
   refine dW _ _ fun g _ hN _=>?_;constructor
   . intro hs;rcases n5 g hN hs with h1 | h2
     . cases h3:g ⟨3,cc _⟩ ⟨2,aD _⟩
       . exact Or.inl (Or.inr ⟨hs,h1,h3⟩)
       . exact Or.inl (Or.inl ⟨hs,h1,h3⟩)
     . cases h3:g ⟨2,aD _⟩ ⟨3,cc _⟩
       . exact Or.inr ⟨hs,h3,h2⟩
       . exact Or.inl (Or.inl ⟨hs,h3,h2⟩)
   . rintro ((h | h) | h) <;> exact h.1
 have hCB:aH m PC=aH m PB:=by
   have ht:=jq PB;rw [← ht];refine dW _ _ fun g _ _ _=>?_
   have htr:az (fun i j=>g j i)={(0,0)}↔az g={(0,0)}:=by
     constructor <;> intro h <;> ext ⟨r,c⟩
     . have h1:=congrArg (fun S=>(c,r)∈S) h
       simp only [aY,mem_singleton,Prod.mk.injEq] at h1 ⊢;exact ⟨fun ⟨h2,h3,h4,h5,h6⟩=>let ⟨ha,hb⟩:=h1.mp ⟨h3,h2,h5,h4,h6⟩;⟨hb,ha⟩,fun ⟨hr,hc⟩=>let ⟨h2,h3,h4,h5,h6⟩:=h1.mpr ⟨hc,hr⟩;⟨h3,h2,h5,h4,h6⟩⟩
     . have h1:=congrArg (fun S=>(c,r)∈S) h
       simp only [aY,mem_singleton,Prod.mk.injEq] at h1 ⊢;exact ⟨fun ⟨h2,h3,h4,h5,h6⟩=>let ⟨ha,hb⟩:=h1.mp ⟨h3,h2,h5,h4,h6⟩;⟨hb,ha⟩,fun ⟨hr,hc⟩=>let ⟨h2,h3,h4,h5,h6⟩:=h1.mpr ⟨hc,hr⟩;⟨h3,h2,h5,h4,h6⟩⟩
   dsimp only [PB,PC];exact ⟨fun ⟨h1,h2,h3⟩=>⟨htr.mpr h1,h3,h2⟩,fun ⟨h1,h2,h3⟩=>⟨htr.mp h1,h3,h2⟩⟩
 rw [fI,hCB];rw [fm (by omega) hcm _ _ _ _ lF ej lC ej 2 {(0,0)} (by simp;omega)];unfold aH;rw [← sum_add_distrib,← sum_add_distrib];refine sum_congr rfl fun g _=>?_;simp only [kS (k:=m-2) (by omega),hZ,lj (m:=m) (by omega),mul_one,one_mul];dsimp only [bl]
 by_cases hs:az g={(0,0)}
 . obtain ⟨hpt,hother⟩:=c8 (by omega) hs (by omega) (by omega)
   have i4 :
       (∀ k:Fin (bk (m-2)).length,aA ((bk (m-2)).get k)
         (g ⟨1,cb _⟩ ⟨k.val+3,by omega⟩) (g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩)
         (g ⟨2,aD _⟩ ⟨k.val+2,by omega⟩) (g ⟨2,aD _⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin (ay (m-2)).length,aA ((ay (m-2)).get k)
         (g ⟨m+2,bN m⟩ ⟨k.val+3,by omega⟩) (g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩)
         (g ⟨m+1,aM m⟩ ⟨k.val+2,by omega⟩) (g ⟨m+1,aM m⟩ ⟨k.val+4,by omega⟩))->(∀ k:Fin (bY (m-2)).length,aA ((bY (m-2)).get k)
         (g ⟨k.val+3,by omega⟩ ⟨1,cb _⟩) (g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩)
         (g ⟨k.val+2,by omega⟩ ⟨2,aD _⟩) (g ⟨k.val+4,by omega⟩ ⟨2,aD _⟩))->(∀ k:Fin (ay (m-2)).length,aA ((ay (m-2)).get k)
         (g ⟨k.val+3,by omega⟩ ⟨m+2,bN m⟩) (g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩)
         (g ⟨k.val+2,by omega⟩ ⟨m+1,aM m⟩) (g ⟨k.val+4,by omega⟩ ⟨m+1,aM m⟩))->bX g=(g ⟨2,aD _⟩ ⟨2,aD _⟩).toNat+(g ⟨2,aD _⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨m+1,aM m⟩).toNat+(g ⟨m+1,aM m⟩ ⟨2,aD _⟩).toNat+aj (bk (m-2)) (ae lF (aZ g))+aj (ay (m-2)) (ae ej (bi g))+aj (bY (m-2)) (ae lC (bl g))+aj (ay (m-2)) (ae ej (bo g))+2:=by
     intro hT _ _ _;have fZ:0< (bk (m-2)).length:=by rw [c6 (by omega)];omega
     have hT0:g ⟨2,aD _⟩ ⟨3,cc _⟩=true:=by
       have:=hT ⟨0,fZ⟩;rw [dU (by omega)] at this;simpa [aA] using this
     have oy:=kR (by omega) (aZ g);have nK:(aZ g ⟨1,by omega⟩).2.2.toNat=1:=by simp [aZ,hT0]
     rw [dY (by omega) g,hs,card_singleton];rw [ef (by omega),li (by omega),ef (by omega)];unfold eO;have nN:(∑ k:Fin (m-2),(aZ g ⟨k.val+1,by omega⟩).2.2.toNat)=∑ k:Fin (m-2),(g ⟨2,aD _⟩ ⟨k.val+3,by omega⟩).toNat:=rfl;have nY:(∑ k:Fin (m-2),(bi g ⟨k.val+1,by omega⟩).2.2.toNat)=∑ k:Fin (m-2),(g ⟨m+1,aM m⟩ ⟨k.val+3,by omega⟩).toNat:=rfl;have nU:(∑ k:Fin (m-2),(bl g ⟨k.val+1,by omega⟩).2.2.toNat)=∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨2,aD _⟩).toNat:=rfl;have of:(∑ k:Fin (m-2),(bo g ⟨k.val+1,by omega⟩).2.2.toNat)=∑ k:Fin (m-2),(g ⟨k.val+3,by omega⟩ ⟨m+1,aM m⟩).toNat:=rfl;omega
   have jt:(aP g∧aV g∧bX g≤ 3∧az g={(0,0)}∧g ⟨2,aD _⟩ ⟨3,cc _⟩=true)↔(az g={(0,0)}∧ds (ak g) (bk (m-2)) (ay (m-2))
         (bY (m-2)) (ay (m-2)) (ae lF (aZ g))
         (ae ej (bi g)) (ae lC (bl g)) (ae ej (bo g)) 2):=by
     rw [fk (by omega) g _ _ _ _ lF ej lC ej 2 (by omega) i4];rw [← and_assoc,eh (by omega) g]
     have hnb:(∃ q,bT (⟨3,cc _⟩,⟨3,cc _⟩) q∧g q.1 q.2=true)↔g ⟨2,aD _⟩ ⟨3,cc _⟩=true∨g ⟨3,cc _⟩ ⟨2,aD _⟩=true:=by
       rw [au g ⟨3,cc _⟩ ⟨3,cc _⟩ (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) (by dsimp only;try omega) true];have hf1:g ⟨4,by omega⟩ ⟨3,cc _⟩=false:=hother 1 0 (by omega) (by omega) (by simp) (by omega) (by omega);have hf2:g ⟨3,cc _⟩ ⟨4,by omega⟩=false:=hother 0 1 (by omega) (by omega) (by simp) (by omega) (by omega);simp [hf1,hf2]
     constructor
     . rintro ⟨⟨dj,hcb,_⟩,hc3,_,gY⟩
       refine ⟨hs,dj,hc3,?_,?_,?_,?_⟩
       . intro k;rw [dU (by omega)]
         have hk:k.val< m-2:=by have:=k.isLt;have:=c6 (k:=m-2) (by omega);omega
         split_ifs with hk0
         . exact (congrArg₂ g rfl (Fin.ext (by dsimp only;try omega))).trans gY
         . intro hgt
           rcases (hcb ⟨k.val,hk⟩).1 hgt with a | b | c' | d
           . exact Or.inl a
           . exact Or.inr (Or.inl b)
           . exact Or.inr (Or.inr c')
           . exfalso;have:=hother 0 k.val (by omega) hk (by simp [hk0]) (by omega) (by omega);simp [this] at d
       . intro k;simp only [bG,aA]
         intro hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=bI (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.1 hgt with a | b | c' | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c')
         . exfalso
           have:=hother (m-3) k.val (by omega) hk (by simp;omega) (by omega) (by omega);have lz:(⟨m-3+3,by omega⟩:Fin (m+4))=⟨m,by omega⟩:=Fin.ext (by dsimp only;try omega);rw [lz] at this;simp [this] at d
       . intro k;rw [eY (by omega)]
         have hk:k.val< m-2:=by have:=k.isLt;have:=dk (k:=m-2) (by omega);omega
         split_ifs with hk0
         . trivial
         . intro hgt
           rcases (hcb ⟨k.val,hk⟩).2.2.1 hgt with a | b | c' | d
           . exact Or.inl a
           . exact Or.inr (Or.inl b)
           . exact Or.inr (Or.inr c')
           . exfalso;have:=hother k.val 0 hk (by omega) (by simp [hk0]) (by omega) (by omega);simp [this] at d
       . intro k;simp only [bG,aA]
         intro hgt;have hk:k.val< m-2:=by have:=k.isLt;have:=bI (m-2);omega
         rcases (hcb ⟨k.val,hk⟩).2.2.2 hgt with a | b | c' | d
         . exact Or.inl a
         . exact Or.inr (Or.inl b)
         . exact Or.inr (Or.inr c')
         . exfalso
           have:=hother k.val (m-3) hk (by omega) (by simp;omega) (by omega) (by omega);have lz:(⟨m-3+3,by omega⟩:Fin (m+4))=⟨m,by omega⟩:=Fin.ext (by dsimp only;try omega);rw [lz] at this;simp [this] at d
     . rintro ⟨_,dj,hc3,hT,hB,hL,hR⟩
       have fZ:0< (bk (m-2)).length:=by rw [c6 (by omega)];omega
       have gY:g ⟨2,aD _⟩ ⟨3,cc _⟩=true:=by
         have:=hT ⟨0,fZ⟩;rw [dU (by omega)] at this;simpa [aA] using this
       refine ⟨⟨dj,fun k=>?_,fun p hp=>?_⟩,hc3,hs,gY⟩
       . have hkQ:k.val< (bk (m-2)).length:=by rw [c6 (by omega)];exact k.isLt
         have hk2:k.val< (bY (m-2)).length:=by rw [dk (by omega)];exact k.isLt
         have hkP:k.val< (ay (m-2)).length:=by rw [bI];exact k.isLt
         refine ⟨fun hgt=>?_,fun hgt=>by have:=hB ⟨k.val,hkP⟩;simp only [bG,aA] at this;rcases this hgt with a | b | c';exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c')),fun hgt=>?_,fun hgt=>by have:=hR ⟨k.val,hkP⟩;simp only [bG,aA] at this;rcases this hgt with a | b | c';exact Or.inl a;exact Or.inr (Or.inl b);exact Or.inr (Or.inr (Or.inl c'))⟩
         . by_cases hk0:k.val=0
           . exact Or.inr (Or.inr (Or.inr ((congrArg₂ g rfl (Fin.ext (by dsimp only;try omega))).trans hpt)))
           . have:=hT ⟨k.val,hkQ⟩;rw [dU (by omega),if_neg hk0] at this
             rcases this hgt with a | b | c'
             . exact Or.inl a
             . exact Or.inr (Or.inl b)
             . exact Or.inr (Or.inr (Or.inl c'))
         . by_cases hk0:k.val=0
           . exact Or.inr (Or.inr (Or.inr ((congrArg₂ g (Fin.ext (by dsimp only;try omega)) rfl).trans hpt)))
           . have:=hL ⟨k.val,hk2⟩;rw [eY (by omega),if_neg hk0] at this
             rcases this hgt with a | b | c'
             . exact Or.inl a
             . exact Or.inr (Or.inl b)
             . exact Or.inr (Or.inr (Or.inl c'))
       . rw [hs,mem_singleton] at hp;subst hp
         exact hnb.mpr (Or.inl gY)
   dsimp only [PA,PB]
   by_cases h:aP g∧aV g∧bX g≤ 3∧az g={(0,0)}∧g ⟨2,aD _⟩ ⟨3,cc _⟩=true
   . rw [if_pos (jt.mp h)]
     by_cases h32:g ⟨3,cc _⟩ ⟨2,aD _⟩=true
     . rw [if_pos ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,h32⟩,if_neg (fun hx=>by rw [h32] at hx;cases hx.2.2.2.2.2)]
       simp only [show g ⟨1+2,by omega⟩ ⟨2,aD _⟩=true from h32,↓reduceIte];norm_num
     . have n9:g ⟨3,cc _⟩ ⟨2,aD _⟩=false:=Bool.eq_false_iff.mpr h32
       rw [if_neg (fun hx=>h32 hx.2.2.2.2.2),if_pos ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,n9⟩];simp only [show g ⟨1+2,by omega⟩ ⟨2,aD _⟩=false from n9,Bool.false_eq_true,↓reduceIte];norm_num
   . rw [if_neg (mt jt.mpr h),if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1⟩),if_neg (fun hx=>h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1⟩)];ring
 . dsimp only [PA,PB];rw [if_neg (fun hx=>hs hx.2.2.2.1),if_neg (fun hx=>hs hx.2.2.2.1),if_neg (fun hx=>hs hx.1)];ring
lemma kN {r3 r2 r1 r0:ℕ} (h3:r3< 16) (h2:r2< 16) (h1:r1< 16) (h0:r0< 16) :
   let ac:=16*(16*(16*r3+r2)+r1)+r0
   (ab ac 0 0,ab ac 0 1,ab ac 0 2,ab ac 0 3)=cD r0∧(ab ac 1 0,ab ac 1 1,ab ac 1 2,ab ac 1 3)=cD r1∧(ab ac 2 0,ab ac 2 1,ab ac 2 2,ab ac 2 3)=cD r2∧(ab ac 3 0,ab ac 3 1,ab ac 3 2,ab ac 3 3)=cD r3:=by
 have hb:∀ r< 16,cD r=(r % 2,r / 2 % 2,r / 4 % 2,r / 8 % 2):=by
   intro r hr;interval_cases r <;> rfl
 rw [hb r0 h0,hb r1 h1,hb r2 h2,hb r3 h3];unfold ab lX;simp only [bf,dI,im,io,Prod.mk.injEq];exact ⟨⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩⟩
lemma df {r3 r2 r1 r0:ℕ} (h3:r3< 16) (h2:r2< 16) (h1:r1< 16) (h0:r0< 16) :
   ax (16*(16*(16*r3+r2)+r1)+r0)=(kO r3 r2&&kP r3 r2 r1&&lY r3 r2 r1 r0):=by
 have hc:=kN h3 h2 h1 h0;dsimp only at hc;obtain ⟨e0,e1,e2,e3⟩:=hc;unfold ax aq kO kP lY gZ
 generalize cD r0=t0 at e0 ⊢
 generalize cD r1=t1 at e1 ⊢
 generalize cD r2=t2 at e2 ⊢
 generalize cD r3=t3 at e3 ⊢
 rcases t0 with ⟨a0,a1,a2,a3⟩;rcases t1 with ⟨b0,b1,b2,b3⟩;rcases t2 with ⟨c0,c1,c2,c3⟩;rcases t3 with ⟨d0,d1,d2,d3⟩;simp only [Prod.mk.injEq] at e0 e1 e2 e3;simp only [e0.1,e0.2.1,e0.2.2.1,e0.2.2.2,e1.1,e1.2.1,e1.2.2.1,e1.2.2.2,e2.1,e2.2.1,e2.2.2.1,e2.2.2.2,e3.1,e3.2.1,e3.2.2.1,e3.2.2.2];apply Bool.eq_iff_iff.mpr;simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq,bf];constructor
 . rintro ⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩
   exact ⟨⟨⟨hC,hD⟩,by omega,by omega⟩,⟨⟨⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩⟩
 . rintro ⟨⟨⟨hC,hD⟩,_,_⟩,⟨⟨⟨⟨⟨⟨hA,hB⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩⟩
   exact ⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,hG⟩,hH⟩,hI⟩
lemma gr (k:ℕ) :
   List.range (16*k)=(List.range k).flatMap fun q=>(List.range 16).map fun r=>16*q+r:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
   rw [Nat.mul_succ,List.range_add,ih,List.range_succ (n:=k),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
theorem gG:((List.range 65536).filter ax)=bj:=by
 rw [← j5]
 have h65:List.range 65536=(List.range 16).flatMap fun r3=>(List.range 16).flatMap fun r2=>(List.range 16).flatMap fun r1=>(List.range 16).map fun r0=>16*(16*(16*r3+r2)+r1)+r0:=by
   rw [show 65536=16*4096 by rfl,gr,
       show 4096=16*256 by rfl,gr,
       show 256=16*16 by rfl,gr]
   simp only [List.flatMap_assoc,List.flatMap_map]
 rw [h65,List.filter_flatMap];unfold hV;refine List.flatMap_congr fun r3 hr3=>?_;rw [List.mem_range] at hr3;rw [List.filter_flatMap];refine List.flatMap_congr fun r2 hr2=>?_;rw [List.mem_range] at hr2
 by_cases hb:kO r3 r2=true
 . rw [if_pos hb,List.filter_flatMap]
   refine List.flatMap_congr fun r1 hr1=>?_;rw [List.mem_range] at hr1
   by_cases hm:kP r3 r2 r1=true
   . rw [if_pos hm,List.filter_map]
     exact congrArg (List.map fun r0=>16*(16*(16*r3+r2)+r1)+r0)
       (List.filter_congr fun r0 hr0=>by
         rw [List.mem_range] at hr0;simp only [Function.comp_def,df hr3 hr2 hr1 hr0,hb,hm,Bool.true_and])
   . have hmf:kP r3 r2 r1=false:=Bool.eq_false_iff.mpr hm
     rw [if_neg hm,List.filter_map]
     suffices h:List.filter (ax ∘ fun r0=>16*(16*(16*r3+r2)+r1)+r0) (List.range 16)=[] by
       rw [h];rfl
     rw [List.filter_eq_nil_iff];intro r0 hr0;rw [List.mem_range] at hr0;simp [df hr3 hr2 hr1 hr0,hmf]
 . have hbf:kO r3 r2=false:=Bool.eq_false_iff.mpr hb
   rw [if_neg hb,List.filter_flatMap]
   suffices h:∀ r1∈List.range 16,((List.range 16).map fun r0=>16*(16*(16*r3+r2)+r1)+r0).filter ax=[] by
     rw [List.flatMap_eq_nil_iff];exact h
   intro r1 hr1;rw [List.mem_range] at hr1;rw [List.filter_map]
   suffices h0:List.filter (ax ∘ fun r0=>16*(16*(16*r3+r2)+r1)+r0) (List.range 16)=[] by
     rw [h0];rfl
   rw [List.filter_eq_nil_iff];intro r0 hr0;rw [List.mem_range] at hr0;simp [df hr3 hr2 hr1 hr0,hbf]
lemma dz {m:ℕ} (x:Fin (m+4)->Fin (m+4)->Bool) :
   aP x↔BlockSums (m+2) 5 (fun r c=>(x r c).toNat):=by
 have lJ:∀ r c:ℕ,(∑ p∈univ.filter (fun p:Fin (m+4) × Fin (m+4)=>r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)),(x p.1 p.2).toNat)=(univ.filter (fun p:Fin (m+4) × Fin (m+4)=>r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)∧x p.1 p.2=true)).card:=by
   intro r c;rw [card_eq_sum_ones,sum_filter,sum_filter];refine sum_congr rfl fun p _=>?_
   by_cases hp:r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)
   . cases x p.1 p.2 <;> simp [hp]
   . have oR:¬(r≤ p.1.val∧p.1.val< r+(m+2)∧c≤ p.2.val∧p.2.val< c+(m+2)∧x p.1 p.2=true):=fun h=>hp ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
     rw [if_neg hp,if_neg oR]
 constructor
 . intro h r c hr hc
   rw [lJ];have h':=h ⟨r,by omega⟩ ⟨c,by omega⟩;rwa [show m+4-2=m+2 by omega] at h'
 . intro h r c
   rw [show m+4-2=m+2 by omega,← lJ];exact h r.val c.val (by omega) (by omega)
lemma gB {m:ℕ} (P:(Fin (m+4)->Fin (m+4)->Bool)->Prop) :
   (Nat.card {x:Fin (m+4)->Fin (m+4)->Bool //
     BlockSums (m+2) 5 (fun r c=>(x r c).toNat)∧(∀ p:Fin (m+4) × Fin (m+4),∃ q,Adj p q∧x q.1 q.2=x p.1 p.2)∧(univ.filter fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧x p.1 p.2=true).card≤ 3∧P x}:ℤ)=aH m P:=by
 classical
 rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum];unfold aH;refine sum_congr rfl fun g _=>?_;have jt:(BlockSums (m+2) 5 (fun r c=>(g r c).toNat)∧(∀ p:Fin (m+4) × Fin (m+4),∃ q,Adj p q∧g q.1 q.2=g p.1 p.2)∧(univ.filter fun p:Fin (m+4) × Fin (m+4)=>2≤ p.1.val∧p.1.val< m+2∧2≤ p.2.val∧p.2.val< m+2∧g p.1 p.2=true).card≤ 3∧P g)↔(aP g∧aV g∧bX g≤ 3∧P g):=⟨fun ⟨hB,hN,hc,hP⟩=>⟨(dz g).mpr hB,hN,hc,hP⟩,fun ⟨hB,hN,hc,hP⟩=>⟨(dz g).mp hB,hN,hc,hP⟩⟩
 by_cases h:aP g∧aV g∧bX g≤ 3∧P g
 . rw [if_pos (jt.mpr h),if_pos h];rfl
 . rw [if_neg (mt jt.mp h),if_neg h];rfl
lemma fj {m c:ℕ} (hm:4≤ m) (hc:c< m-2)
   (g:Fin (m+4)->Fin (m+4)->Bool) :
   (univ.filter fun p:Fin (m+4) × Fin (m+4)=>3≤ p.1.val∧p.1.val< m+1∧3≤ p.2.val∧p.2.val< m+1∧g p.1 p.2=true)={(⟨3,by omega⟩,⟨c+3,by omega⟩)}↔az g={(0,c)}:=by
 constructor
 . intro h;ext ⟨r,s⟩;rw [aY,mem_singleton,Prod.mk.injEq]
   constructor
   . rintro ⟨hr,hs,h1,h2,hgt⟩
     have gT:(⟨r+3,h1⟩,⟨s+3,h2⟩)∈univ.filter (fun p:Fin (m+4) × Fin (m+4)=>3≤ p.1.val∧p.1.val< m+1∧3≤ p.2.val∧p.2.val< m+1∧g p.1 p.2=true):=by
       simp only [mem_filter,mem_univ,true_and];exact ⟨by omega,by omega,by omega,by omega,hgt⟩
     rw [h,mem_singleton,Prod.mk.injEq] at gT;have e1:=congrArg Fin.val gT.1;have e2:=congrArg Fin.val gT.2;dsimp only at e1 e2;omega
   . rintro ⟨hr0,hsc⟩
     rw [hr0,hsc]
     have gT:(⟨3,by omega⟩,⟨c+3,by omega⟩)∈univ.filter (fun p:Fin (m+4) × Fin (m+4)=>3≤ p.1.val∧p.1.val< m+1∧3≤ p.2.val∧p.2.val< m+1∧g p.1 p.2=true):=by
       rw [h];simp
     simp only [mem_filter,mem_univ,true_and] at gT;exact ⟨by omega,hc,by omega,by omega,gT.2.2.2.2⟩
 . intro h;ext ⟨r,s⟩;simp only [mem_filter,mem_univ,true_and,mem_singleton,Prod.mk.injEq]
   constructor
   . rintro ⟨hr1,hr2,hs1,hs2,hgt⟩
     have gT:(r.val-3,s.val-3)∈az g:=aY.mpr
       ⟨by omega,by omega,by omega,by omega,by convert hgt using 2 <;> (ext;dsimp only;omega)⟩
     rw [h,mem_singleton,Prod.mk.injEq] at gT;exact ⟨Fin.ext (by dsimp;omega),Fin.ext (by dsimp;omega)⟩
   . rintro ⟨rfl,rfl⟩
     have gT:(0,c)∈az g:=by rw [h];simp
     exact ⟨by dsimp;omega,by dsimp;omega,by dsimp;omega,by dsimp;omega,(aY.mp gT).2.2.2.2⟩
lemma g7 {m:ℕ} (hm:4≤ m) (f:ℕ->ℤ) :
   (∑ j:Fin (m-4),f (j.val+1))=∑ c∈Ico 1 (m-3),f c:=by
 refine sum_bij (fun (j:Fin (m-4)) _=>j.val+1) ?_ ?_ ?_ ?_
 . intro j _;simp only [mem_Ico];have:=j.isLt;omega
 . intro a _ b _ h;exact Fin.ext (by omega)
 . intro b hb;simp only [mem_Ico] at hb;exact ⟨⟨b-1,by omega⟩,mem_univ _,by dsimp only;omega⟩
 . intro _ _;rfl
lemma iJ (tp tm tq t2z:bW)
   (FP FM FQ F2:Fin 7->Fin 7->Fin 3->Fin 3->ℕ->ℕ->ℕ->ℕ)
   (lx:aW tp) (np:aW tm) (oC:aW tq) (oM:aW t2z)
   (lQ:(cC tp&&cC tm)=true)
   (lw:bx tp FP 2)
   (nJ:bx tm FM 2)
   (nv:bx tq FQ 2)
   (mf:bx t2z F2 2) :
   4*aJ FM FP FP FP 2+4*aJ FQ FP F2 FP 2=4*dF eV tm tp tp tp+4*dF d8 tq tp t2z tp:=by
 simp only [Bool.and_eq_true] at lQ;have k9:=et lQ.1;have k7:=et lQ.2;rw [jb tm tp np lx k7 k9,id tq tp t2z tp oC lx oM lx,eU tm tp tp tp _ _ _ _ 2 (by omega) nJ lw lw lw,eU tq tp t2z tp _ _ _ _ 2 (by omega) nv lw mf lw]
lemma ex {m:ℕ} (hm4:4≤ m) (nu:m≤ 15)
   (hcm:(List.range 65536).filter ax=bj)
   (a:dd) (lH:∀ bK bE,ci bK bE (m-2) (bL a bK bE))
   (lQ:(d6 a).2=true) :
   4*(∑ c∈Ico 1 (m-3),aH m (fun g=>az g={(0,c)}))+4*aH m (fun g=>az g={(0,0)})=(d6 a).1:=by
 let Fm:=fun bK cz bE cx a0 a1 ec=>∑ j∈Ico 1 (m-3),aE (aI (m-2) j) bK cz bE cx a0 a1 ec
 have fG:(∑ c∈Ico 1 (m-3),aH m (fun g=>az g={(0,c)}))=aJ Fm (aE (ay (m-2))) (aE (ay (m-2))) (aE (ay (m-2))) 2:=by
   dsimp only [Fm];rw [go];refine sum_congr rfl fun c hc=>?_;simp only [mem_Ico] at hc;exact iv hm4 hc.1 hc.2 hcm
 rw [fG,iY hm4 hcm];have kG:∀ {d:ℕ} (k:ℕ),k≤ d->m ^ k≤ 15 ^ d:=fun {d} k hk=>
   calc m ^ k≤ 15 ^ k:=Nat.pow_le_pow_left nu k
     _≤ 15 ^ d:=Nat.pow_le_pow_right (by omega) hk
 have lw:bx (bm a (fun r=>bs r.vp)) (aE (ay (m-2))) 2:=by
   intro bK cz bE cx a0 a1 ec ha hec _;refine dn a (fun r=>bs r.vp) (aE (ay (m-2)))
     (fun gm hJ gl hK=>?_) (fun gm hJ gl hK x y z hxyz=>?_)
     bK cz bE cx (by omega) (by omega)
   . rw [(lH gm gl).1,da]
     exact congrArg an (funext fun x=>funext fun y=>funext fun z=>aN gm hJ gl hK (ay (m-2)) x y z)
   . rw [← aN]
     calc bD (bJ (ay (m-2)) (cu gm gl)) hJ hK x y z
        ≤ bb (ay (m-2))*((ay (m-2)).length+2) ^ (x+y+z):=cT ..
       _=1*m ^ (x+y+z):=by rw [ji,bI,show m-2+2=m by omega]
       _≤ 1*15 ^ 3:=Nat.mul_le_mul_left 1 (kG _ hxyz)
       _< B1:=by decide
 have nJ:bx (bm a (fun r=>bs r.vm1)) Fm 2:=by
   intro bK cz bE cx a0 a1 ec ha hec _;refine dn a (fun r=>bs r.vm1) Fm
     (fun gm hJ gl hK=>?_) (fun gm hJ gl hK x y z hxyz=>?_)
     bK cz bE cx (by omega) (by omega)
   . rw [(lH gm gl).2.2.1,da]
     apply congrArg an;funext x y z;rw [ke];exact sum_congr rfl fun j _=>aN gm hJ gl hK (aI (m-2) j) x y z
   . dsimp only [Fm]
     calc ∑ j∈Ico 1 (m-3),aE (aI (m-2) j) gm hJ gl hK x y z
        ≤ ∑ _j∈Ico 1 (m-3),15 ^ 3:=sum_le_sum fun j hj=>by
           simp only [mem_Ico] at hj;rw [← aN]
           calc bD (bJ (aI (m-2) j) (cu gm gl)) hJ hK x y z
              ≤ bb (aI (m-2) j)*((aI (m-2) j).length+2) ^ (x+y+z):=cT ..
             _=1*m ^ (x+y+z):=by rw [jF,cq (by omega),show m-2+2=m by omega]
             _≤ 15 ^ 3:=by simpa using kG _ hxyz
       _=(Ico 1 (m-3)).card*15 ^ 3:=by simp
       _≤ 12*15 ^ 3:=Nat.mul_le_mul_right _ (by simp;omega)
       _< B1:=by decide
 have nv:bx (bm a (fun r=>bs r.vreq)) (aE (bk (m-2))) 2:=by
   intro bK cz bE cx a0 a1 ec ha hec _;refine dn a (fun r=>bs r.vreq) (aE (bk (m-2)))
     (fun gm hJ gl hK=>?_) (fun gm hJ gl hK x y z hxyz=>?_)
     bK cz bE cx (by omega) (by omega)
   . rw [(lH gm gl).2.2.2.1,da]
     exact congrArg an (funext fun x=>funext fun y=>funext fun z=>aN gm hJ gl hK (bk (m-2)) x y z)
   . rw [← aN]
     calc bD (bJ (bk (m-2)) (cu gm gl)) hJ hK x y z
        ≤ bb (bk (m-2))*((bk (m-2)).length+2) ^ (x+y+z):=cT ..
       _=1*m ^ (x+y+z):=by rw [jR,c6 (by omega),show m-2+2=m by omega]
       _≤ 1*15 ^ 3:=Nat.mul_le_mul_left 1 (kG _ hxyz)
       _< B1:=by decide
 have mf:bx (bm a (fun r=>bs r.v2z)) (aE (bY (m-2))) 2:=by
   intro bK cz bE cx a0 a1 ec ha hec _;refine dn a (fun r=>bs r.v2z) (aE (bY (m-2)))
     (fun gm hJ gl hK=>?_) (fun gm hJ gl hK x y z hxyz=>?_)
     bK cz bE cx (by omega) (by omega)
   . rw [(lH gm gl).2.2.2.2,da]
     exact congrArg an (funext fun x=>funext fun y=>funext fun z=>aN gm hJ gl hK (bY (m-2)) x y z)
   . rw [← aN]
     calc bD (bJ (bY (m-2)) (cu gm gl)) hJ hK x y z
        ≤ bb (bY (m-2))*((bY (m-2)).length+2) ^ (x+y+z):=cT ..
       _=2*m ^ (x+y+z):=by rw [kb,dk (by omega),show m-2+2=m by omega]
       _≤ 2*15 ^ 3:=Nat.mul_le_mul_left 2 (kG _ hxyz)
       _< B1:=by decide
 dsimp only [d6] at lQ ⊢;exact iJ
   (bm a (fun r=>bs r.vp))
   (bm a (fun r=>bs r.vm1))
   (bm a (fun r=>bs r.vreq))
   (bm a (fun r=>bs r.v2z))
   (aE (ay (m-2))) Fm
   (aE (bk (m-2))) (aE (bY (m-2)))
   (cP a _) (cP a _)
   (cP a _) (cP a _)
   lQ lw nJ nv mf
lemma ba {m j:ℕ} {v:ℤ}
   (hm4:4≤ m) (nu:m≤ 15) (hj:j=m-3)
   (he:d6 (eE j cS)=(v,true)) :
   4*(∑ c∈Ico 1 (m-3),aH m (fun g=>az g={(0,c)}))+4*aH m (fun g=>az g={(0,0)})=v:=by
 rw [hj] at he;have h1:=ex hm4 nu gG (eE (m-3) cS)
   (fun bK bE=>by have h:=iu (m-3) bK bE;rwa [show m-3+1=m-2 by omega] at h)
   (congrArg Prod.snd he)
 rw [h1,he]
private theorem solution_aux:OMA.R_oeis_a146126_R2_H3_R1.H2:=by
 intro i;dsimp only
 simp_rw [gB]
 have oT:∀ (m:ℕ) (hm:4≤ m),4*(∑ j:Fin (m-4),aH m (fun x=>(univ.filter fun p:Fin (m+4) × Fin (m+4)=>3≤ p.1.val∧p.1.val< m+1∧3≤ p.2.val∧p.2.val< m+1∧x p.1 p.2=true)={(⟨3,by omega⟩,⟨j.val+4,by omega⟩)}))+4*aH m (fun x=>(univ.filter fun p:Fin (m+4) × Fin (m+4)=>3≤ p.1.val∧p.1.val< m+1∧3≤ p.2.val∧p.2.val< m+1∧x p.1 p.2=true)={(⟨3,by omega⟩,⟨3,by omega⟩)})=4*(∑ c∈Ico 1 (m-3),aH m (fun g=>az g={(0,c)}))+4*aH m (fun g=>az g={(0,0)}):=by
   intro m hm;have h0:aH m (fun x=>(univ.filter fun p:Fin (m+4) × Fin (m+4)=>3≤ p.1.val∧p.1.val< m+1∧3≤ p.2.val∧p.2.val< m+1∧x p.1 p.2=true)={(⟨3,by omega⟩,⟨3,by omega⟩)})=aH m (fun g=>az g={(0,0)}):=dW _ _ fun g _ _ _=>fj (c:=0) hm (by omega) g
   have he:(∑ j:Fin (m-4),aH m (fun x=>(univ.filter fun p:Fin (m+4) × Fin (m+4)=>3≤ p.1.val∧p.1.val< m+1∧3≤ p.2.val∧p.2.val< m+1∧x p.1 p.2=true)={(⟨3,by omega⟩,⟨j.val+4,by omega⟩)}))=∑ c∈Ico 1 (m-3),aH m (fun g=>az g={(0,c)}):=by
     rw [← g7 hm];refine sum_congr rfl fun j _=>?_;have hj:j.val+1< m-2:=by have:=j.isLt;omega
     refine dW _ _ fun g _ _ _=>?_;have:=fj (c:=j.val+1) hm hj g;simpa [show j.val+1+3=j.val+4 by omega] using this
   rw [h0,he]
 rw [oT (i.val+4) (by omega)]
 fin_cases i
 . exact ba (by omega) (by omega) rfl lk
 . exact ba (by omega) (by omega) rfl ll
 . exact ba (by omega) (by omega) rfl lm
 . exact ba (by omega) (by omega) rfl ln
 . exact ba (by omega) (by omega) rfl lo
 . exact ba (by omega) (by omega) rfl lp
 . exact ba (by omega) (by omega) rfl kV
 . exact ba (by omega) (by omega) rfl kW
 . exact ba (by omega) (by omega) rfl kX
 . exact ba (by omega) (by omega) rfl kY
 . exact ba (by omega) (by omega) rfl kZ
 . exact ba (by omega) (by omega) rfl k0
end OMA.P_oeis_a146126_R2_H3_R1_H2
theorem OMA.solution : OMA.R_oeis_a146126_R2_H3_R1.H2 := OMA.P_oeis_a146126_R2_H3_R1_H2.solution_aux
