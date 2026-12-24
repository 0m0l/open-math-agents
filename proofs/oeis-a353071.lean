import OMAStatements.S_oeis_a353071
namespace OMA.P_oeis_a353071
open OMA.S_oeis_a353071
open Polynomial
def pathAdj (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
 fun i j => if Nat.dist i.val j.val = 1 then 1 else 0
noncomputable def fibPoly : ℕ -> Polynomial (ZMod 2)
 | 0 => 0
 | 1 => 1
 | n + 2 => X * fibPoly (n + 1) + fibPoly n
noncomputable def fibG (r : ℕ) : Polynomial (ZMod 2) :=
 fibPoly (r + 1) + fibPoly r
noncomputable def shiftPoly (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
 p.comp (X + 1)
noncomputable def extRow (n : ℕ) (r0 : Fin n -> ZMod 2) (k : ℕ) : Fin n -> ZMod 2 :=
 (Polynomial.aeval (pathAdj n + 1) (fibPoly (k + 1))).mulVec r0
noncomputable def phiMap (n : ℕ) (hn : 0 < n) :
   Polynomial (ZMod 2) →ₗ[ZMod 2] (Fin n -> ZMod 2) where
 toFun p := (Polynomial.aeval (pathAdj n) p).mulVec (Pi.single ⟨0, hn⟩ 1)
 map_add' p q := by rw [map_add, Matrix.add_mulVec]
 map_smul' c p := by
   simp only [map_smul, RingHom.id_apply, Matrix.smul_mulVec]
def m1D (m i : ℕ) : Option (Fin m) :=
 let L := m + 1
 let q := i / L
 let r := i % L
 if h : r < m then
   some ⟨if q % 2 = 0 then r else m - 1 - r, by split_ifs <;> omega⟩
 else
   none
def lift1D (m n : ℕ) (f : Fin m -> ZMod 2) (i : Fin n) : ZMod 2 :=
 match m1D m i.val with
 | some a => f a
 | none => 0
def mL (m n : ℕ) (v : Cell m -> ZMod 2) (c : Cell n) : ZMod 2 :=
 match m1D m c.1.val, m1D m c.2.val with
 | some a, some b => v (a, b)
 | _, _ => 0
def tileCoord (m k n : ℕ) (hn : n + 1 = (m + 1) * k) (q : Fin k) (a : Fin m) : Fin n :=
 ⟨q.val * (m + 1) + if q.val % 2 = 0 then a.val else m - 1 - a.val, by
   have hq : q.val + 1 ≤ k := q.isLt
   have h1 : (q.val + 1) * (m + 1) ≤ k * (m + 1) := Nat.mul_le_mul_right (m + 1) hq
   have ha : (if q.val % 2 = 0 then a.val else m - 1 - a.val) < m := by split_ifs <;> omega
   nlinarith⟩
def tC (m k n : ℕ) (hn : n + 1 = (m + 1) * k) (t : Fin k × Fin k) (c : Cell m) : Cell n :=
 (tileCoord m k n hn t.1 c.1, tileCoord m k n hn t.2 c.2)
def zS (x : ZMod 2) : ℤ :=
 if x = 0 then 1 else -1
def colVec {m d : ℕ} (B : Fin d -> Cell m -> ZMod 2) (c : Cell m) : Fin d -> ZMod 2 :=
 fun r => B r c
def evalB {m d : ℕ} (B : Fin d -> Cell m -> ZMod 2) (v : Fin d -> ZMod 2) (c : Cell m) : ZMod 2 :=
 ∑ r : Fin d, v r * B r c
def chi {d : ℕ} (v x : Fin d -> ZMod 2) : ℤ :=
 zS (∑ r : Fin d, v r * x r)
def sN {α : Type} (x : Nat) (f : Nat -> α) : α :=
 match x with
 | 0 => f 0
 | n + 1 => f (n + 1)
def bitDotAux : Nat -> Nat -> Nat -> Bool
 | 0, _, _ => false
 | k + 1, v, x => xor (bitDotAux k v x) (v.testBit k && x.testBit k)
def bD (d v x : Nat) : Bool :=
 bitDotAux d v x
def bC (d v x : Nat) : ℤ :=
 if bD d v x then -1 else 1
def vOM {d : Nat} (m : Fin (2 ^ d)) : Fin d -> ZMod 2 :=
 fun r => if m.val.testBit r.val then 1 else 0
def mVA : ∀ d : Nat, (Fin d -> ZMod 2) -> Nat
 | 0, _ => 0
 | d + 1, v => mVA d (fun r => v r.castSucc) +
     if v (Fin.last d) = 0 then 0 else 2 ^ d
def bOB (m d : Nat) (bits : Fin d -> Nat) (r : Fin d) (c : Cell m) : ZMod 2 :=
 if (bits r).testBit (c.1.val * m + c.2.val) then 1 else 0
def checkKerCell (m b i j : Nat) : Bool :=
 let c0 := b.testBit (i * m + j)
 let cL := if 0 < j then b.testBit (i * m + (j - 1)) else false
 let cR := if j + 1 < m then b.testBit (i * m + (j + 1)) else false
 let cU := if 0 < i then b.testBit ((i - 1) * m + j) else false
 let cD := if i + 1 < m then b.testBit ((i + 1) * m + j) else false
 !(xor (xor (xor (xor c0 cL) cR) cU) cD)
def checkKerRow (m b i : Nat) : Nat -> Bool
 | 0 => true
 | j + 1 => checkKerCell m b i j && checkKerRow m b i j
def checkKerRows (m b : Nat) : Nat -> Bool
 | 0 => true
 | i + 1 => checkKerRow m b i m && checkKerRows m b i
def checkKerBoard (m b : Nat) : Bool :=
 checkKerRows m b m
def cmBA (m : Nat) : ∀ d : Nat, (Fin d -> Nat) -> Nat -> Nat -> Nat
 | 0, _, _, _ => 0
 | d + 1, bits, i, j =>
     cmBA m d (fun r => bits r.castSucc) i j +
     if (bits (Fin.last d)).testBit (i * m + j) then 2 ^ d else 0
def packHistRow (f : Nat -> Nat -> Nat) (i : Nat) : Nat -> Nat
 | 0 => 0
 | j + 1 => packHistRow f i j + (1 <<< (10 * f i j))
def packHistRows (f : Nat -> Nat -> Nat) (m : Nat) : Nat -> Nat
 | 0 => 0
 | i + 1 => packHistRows f m i + packHistRow f i m
def pH (m : Nat) (f : Nat -> Nat -> Nat) : Nat :=
 packHistRows f m m
def hG (h x : Nat) : Nat :=
 (h >>> (10 * x)) &&& 1023
def sLMA (cols : Nat -> Nat) (v : Nat) : Nat -> Nat
 | 0 => 0
 | k + 1 => sLMA cols v k +
     if bD 8 v (cols k) then 1 <<< (12 * k) else 0
def chkLS (lm : Nat -> Nat) : Nat -> Nat -> Nat -> Nat -> Nat × Nat × Nat
 | 0, s, sumC, packN => (sumC, packN, s)
 | fuel + 1, s, sumC, packN =>
   if Nat.beq (s &&& 1) 1 then
     sN (sumC + 1) fun sumC' =>
     sN (packN + lm ((s >>> 1) &&& 255)) fun packN' =>
     sN (s >>> 9) fun s' =>
     chkLS lm fuel s' sumC' packN'
   else if Nat.beq (s &&& 2) 2 then
     sN ((s >>> 2) &&& 15) fun cv =>
     sN (sumC + cv) fun sumC' =>
     sN (packN + cv * lm ((s >>> 6) &&& 255)) fun packN' =>
     sN (s >>> 14) fun s' =>
     chkLS lm fuel s' sumC' packN'
   else if Nat.beq (s &&& 4) 4 then
     sN ((s >>> 3) &&& 127) fun cv =>
     sN (sumC + cv) fun sumC' =>
     sN (packN + cv * lm ((s >>> 10) &&& 255)) fun packN' =>
     sN (s >>> 18) fun s' =>
     chkLS lm fuel s' sumC' packN'
   else (sumC, packN, s >>> 3)
def tLS : Nat -> Nat -> List (Nat × Nat)
 | 0, _ => []
 | fuel + 1, s =>
   if Nat.beq (s &&& 1) 1 then ((s >>> 1) &&& 255, 1) :: tLS fuel (s >>> 9)
   else if Nat.beq (s &&& 2) 2 then ((s >>> 6) &&& 255, (s >>> 2) &&& 15) :: tLS fuel (s >>> 14)
   else if Nat.beq (s &&& 4) 4 then ((s >>> 10) &&& 255, (s >>> 3) &&& 127) :: tLS fuel (s >>> 18)
   else []
def lT (sumC nj lb ub : Nat) : Nat :=
 sN nj fun n =>
 sN (n + n) fun t =>
 if Nat.ble t sumC then (sumC - t) * lb + 6 * n
 else (t - sumC) * (6 - ub) + 6 * (sumC - n)
def eL5 : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool
 | 0, thresh, _, _, _, _, acc => Nat.blt thresh acc
 | k + 1, thresh, sumC, packN, lb, ub, acc =>
   let t0 := lT sumC (packN &&& 4095) (lb &&& 7) (ub &&& 7)
   let t1 := lT sumC ((packN >>> 12) &&& 4095) ((lb >>> 3) &&& 7) ((ub >>> 3) &&& 7)
   let t2 := lT sumC ((packN >>> 24) &&& 4095) ((lb >>> 6) &&& 7) ((ub >>> 6) &&& 7)
   let t3 := lT sumC ((packN >>> 36) &&& 4095) ((lb >>> 9) &&& 7) ((ub >>> 9) &&& 7)
   let t4 := lT sumC ((packN >>> 48) &&& 4095) ((lb >>> 12) &&& 7) ((ub >>> 12) &&& 7)
   sN (packN >>> 60) fun packN' =>
   sN (lb >>> 15) fun lb' =>
   sN (ub >>> 15) fun ub' =>
   eL5 k thresh sumC packN' lb' ub' (acc + t0 + t1 + t2 + t3 + t4)
def sL3 (pack j val : Nat) : Nat :=
 let sh := 3 * j
 let old := (pack >>> sh) &&& 7
 (pack ^^^ (old <<< sh)) ||| (val <<< sh)
def chkCS (K : Nat) (lm : Nat -> Nat) : Nat -> Nat -> Nat -> Nat -> Nat
 | 0, _, _, _ => 0
 | fuel + 1, lb, ub, s =>
   if Nat.beq (s &&& 1) 1 then
     match chkLS lm 64 (s >>> 1) 0 0 with
     | (sumC, packN, rest) =>
       if Nat.blt sumC 4096 && eL5 (K / 5) ((3 * K + 6) * sumC) sumC packN lb ub 0
       then rest + 1 else 0
   else
     sN ((s >>> 1) &&& 63) fun j =>
     sN ((s >>> 7) &&& 7) fun fl =>
     sN ((ub >>> (3 * j)) &&& 7) fun oldU =>
     sN ((lb >>> (3 * j)) &&& 7) fun oldL =>
     if Nat.blt j K && Nat.ble oldL fl && Nat.ble (fl + 2) oldU && Nat.beq (oldL &&& 1) (fl &&& 1) then
       sN (sL3 ub j fl) fun ub' =>
       sN (sL3 lb j (fl + 2)) fun lb' =>
       sN (chkCS K lm fuel lb ub' (s >>> 10)) fun r1 =>
       if Nat.beq r1 0 then 0
       else chkCS K lm fuel lb' ub (r1 - 1)
     else 0
def vBnd (K : Nat) (cols : Fin K -> Nat) (lb ub : Nat) (W : Nat -> ℤ) : Prop :=
 ∀ j : Fin K,
   let lj := (lb >>> (3 * j.val)) &&& 7
   let uj := (ub >>> (3 * j.val)) &&& 7
   lj ≤ 6 /\ uj ≤ 6 ∧
   (lj : ℤ) - 3 ≤ W (cols j) /\ W (cols j) ≤ (uj : ℤ) - 3 ∧
   Even (W (cols j) - ((lj : ℤ) - 3))
def xorCombAux : Nat -> (Nat -> Nat) -> (Nat -> Bool) -> Nat
 | 0, _, _ => 0
 | k + 1, vecs, c => xorCombAux k vecs c ^^^ (if c k then vecs k else 0)
def applyMat8Aux (M : Fin 8 -> Nat) (x : Nat) : Nat -> Nat
 | 0 => 0
 | k + 1 =>
   let prev := applyMat8Aux M x k
   if h : k < 8 then
     if x.testBit k then prev ^^^ M ⟨k, h⟩ else prev
   else prev
def aM8 (M : Fin 8 -> Nat) (x : Nat) : Nat :=
 applyMat8Aux M x 8
def lAI : Nat -> (Nat -> Bool) -> Bool
 | 0, _ => true
 | k + 1, p => p k && lAI k p
def lAny : Nat -> (Nat -> Bool) -> Bool
 | 0, _ => false
 | k + 1, p => p k || lAny k p
def checkIndepTriple (suppMask : Nat) (S U P : List Nat) : Bool :=
 Nat.beq S.length U.length &&
 lAI S.length (fun i =>
   let xi := S.getD i 0
   Nat.blt xi 256 && suppMask.testBit xi &&
   Nat.blt (U.getD i 0) 256 &&
   lAI S.length (fun j =>
     (Nat.beq i j || !Nat.beq xi (S.getD j 0)) &&
     (bD 8 (U.getD i 0) (S.getD j 0) == Nat.beq i j))) &&
 lAI P.length (fun t =>
   Nat.blt (P.getD t 0) 256 &&
   lAI S.length (fun i => !bD 8 (P.getD t 0) (S.getD i 0))) &&
 lAI 256 (fun y =>
   !suppMask.testBit y ||
   lAny S.length (fun i => Nat.beq (S.getD i 0) y) ||
   lAny P.length (fun t => bD 8 (P.getD t 0) y))
def bits5 : Fin 2 -> Nat
 | ⟨0, _⟩ => 0xeaeeae
 | ⟨1, _⟩ => 0x15a82b5
def piv5 : Fin 2 -> Cell 5
 | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
 | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
def hist5Val : Nat := 0x200402005
def bits4 : Fin 4 -> Nat
 | ⟨0, _⟩ => 0xe531
 | ⟨1, _⟩ => 0xb872
 | ⟨2, _⟩ => 0xd1e4
 | ⟨3, _⟩ => 0x7ac8
def piv4 : Fin 4 -> Cell 4
 | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
 | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
 | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
 | ⟨3, _⟩ => (⟨0, by decide⟩, ⟨3, by decide⟩)
def hist4Val : Nat := 0x200401004010000200800004010040100800
def bits11 : Fin 6 -> Nat
 | ⟨0, _⟩ => 0x1bb822e0328358228bbb28236022835
 | ⟨1, _⟩ => 0x114769046c74436dd106c641076845
 | ⟨2, _⟩ => 0x1918f4c89c6d72145313c6c948f489d
 | ⟨3, _⟩ => 0x411c7451aaa4136d904aab145c7104
 | ⟨4, _⟩ => 0x133399603c6dd0a28999c6c36399217
 | ⟨5, _⟩ => 0x10531b5556c6504001416c75571b414
def piv11 : Fin 6 -> Cell 11
 | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨5, by decide⟩)
 | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨6, by decide⟩)
 | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨3, by decide⟩)
 | ⟨3, _⟩ => (⟨0, by decide⟩, ⟨8, by decide⟩)
 | ⟨4, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
 | ⟨5, _⟩ => (⟨0, by decide⟩, ⟨10, by decide⟩)
def hist11Val : Nat := 0x100001000000000000400008010000000000004000000000002000000040000000000000040000400000000080100000000010000000000000020040000800000000000000401000010080000401009
def bits9 : Fin 8 -> Nat
 | ⟨0, _⟩ => 0xa8d6228ee280d8200e02
 | ⟨1, _⟩ => 0x104c7545aa441d8501a05
 | ⟨2, _⟩ => 0x8aed82b80aa358883808
 | ⟨3, _⟩ => 0x556ad036b456c1047611
 | ⟨4, _⟩ => 0xa2dba800eaad6220e020
 | ⟨5, _⟩ => 0x140b01437044ab455c641
 | ⟨6, _⟩ => 0x2a35a8bb828d80838080
 | ⟨7, _⟩ => 0x101c1d15dc00775170701
def piv9 : Fin 8 -> Cell 9
 | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
 | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
 | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨3, by decide⟩)
 | ⟨3, _⟩ => (⟨0, by decide⟩, ⟨4, by decide⟩)
 | ⟨4, _⟩ => (⟨0, by decide⟩, ⟨5, by decide⟩)
 | ⟨5, _⟩ => (⟨0, by decide⟩, ⟨6, by decide⟩)
 | ⟨6, _⟩ => (⟨0, by decide⟩, ⟨7, by decide⟩)
 | ⟨7, _⟩ => (⟨0, by decide⟩, ⟨8, by decide⟩)
def hist9Val : Nat := 0x10000000000000000000000000000000000200000000010040000001000020000000000000000000000000000000000000400000000000000001000000000000000000000040000000000000000100000000010040200801004000000000002000010080000000000000000000000000000000000400000000000000001000020000000000000010000200000000000000000000000000000000000004020000000002008000000000000000000000000000000000000000000000000000000801000000080100000000000000000000004000080100000000010000000000000000000100000000000000000000000000000000002000010000000000000020000100000000020080000000000000040200000004020000100000000010000400800004020000100401
def bits16 : Fin 8 -> Nat
 | ⟨0, _⟩ => 0xd6ee1045ee0355413b600551363b4401d838405538ed15140d5b0454038d0105
 | ⟨1, _⟩ => 0xc6ab28a8ab0780226b70080a776baa02dc6ca0806dac20a21c1b0a8206dc0288
 | ⟨2, _⟩ => 0xee034504038d4055e3581411d5630105d6ee1140ed8e5115363b10450ed60454
 | ⟨3, _⟩ => 0x6dac8022addb20a2dc6c2a20b71ca88a1ac78aa0c077aa026b70222a1c1b080a
 | ⟨4, _⟩ => 0x38d05510ed6114035b65541e0d50454ee0341500d5b5010d563450438ed1045
 | ⟨5, _⟩ => 0x6b708828b71c0a82addbaa0206dca208b1c028a8dc6c222aab078aa071b720a2
 | ⟨6, _⟩ => 0x363b4150d5635444038d5115d83855410d5b4401e3581045dbb51140e0d54055
 | ⟨7, _⟩ => 0x1c1b2a20776b8828ab0720a2dab0222aaddb82aa6b700a8271b7a080c0778022
def piv16 : Fin 8 -> Cell 16
 | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨8, by decide⟩)
 | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨9, by decide⟩)
 | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨10, by decide⟩)
 | ⟨3, _⟩ => (⟨0, by decide⟩, ⟨11, by decide⟩)
 | ⟨4, _⟩ => (⟨0, by decide⟩, ⟨12, by decide⟩)
 | ⟨5, _⟩ => (⟨0, by decide⟩, ⟨13, by decide⟩)
 | ⟨6, _⟩ => (⟨0, by decide⟩, ⟨14, by decide⟩)
 | ⟨7, _⟩ => (⟨0, by decide⟩, ⟨15, by decide⟩)
def hist16Val : Nat := 0x140000c000000000000000000000400000000000000000000000000000000006000000000300c0000005000060000000000000000100000000000000000001400000000000000c0500000000000000000000014000000000000000040000000006010040000500000000000000400004000000000000000000000000000000000000000000000000000000300004000000000000003000060000000000000000000000c00000000000000003000000000401000000000000000000000000000000000000000000000000000000100300000018040000000000000000000000000014060000000c0500000000000000000005000040000000000000000140000000000050000500000000000000500c040000000004014000100000c00010040000001403000040000000003000060180000c040000301400
def piv29 : Fin 10 -> Cell 29
 | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨17, by decide⟩)
 | ⟨1, _⟩ => (⟨20, by decide⟩, ⟨2, by decide⟩)
 | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨23, by decide⟩)
 | ⟨3, _⟩ => (⟨8, by decide⟩, ⟨14, by decide⟩)
 | ⟨4, _⟩ => (⟨0, by decide⟩, ⟨5, by decide⟩)
 | ⟨5, _⟩ => (⟨20, by decide⟩, ⟨26, by decide⟩)
 | ⟨6, _⟩ => (⟨0, by decide⟩, ⟨11, by decide⟩)
 | ⟨7, _⟩ => (⟨20, by decide⟩, ⟨8, by decide⟩)
 | ⟨8, _⟩ => (⟨0, by decide⟩, ⟨9, by decide⟩)
 | ⟨9, _⟩ => (⟨4, by decide⟩, ⟨4, by decide⟩)
def hist29Val : Nat := 0x601800000000000000000000000000000000000000000000000018000000000000000060000000000000000000001800000000000000006000000000601804000020000000000000040000200000000000000000000000000000000000000000000000000000020000400000000000000200004000000000000000000000000000000000000000c000000000c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000200000000000000400002000000000c030000000000000000000000000000000000000000002000080300000000000020002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000040000000000000080000400000000000000000000000000000000000000000000000000000040000800000000000000400008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000400000000000000800004000000000000000000000000000000000000000000000000000000400010000000000000004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000000000000004000020000000000000000000000000000000000000000000000000000002000040000000000000020000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003006000000300600000000000000000000000000300600000000060000000000000000000000000000000000000000000000000000004000020000000000000040000200000000000000000000000000180c000000180c00000000000000200008000000180c000020182000000000000000000000000000000000000000000000900000000000000000000000000000000012000000000300c0000009000120000000000000000000000000000000000000c000000000000000030000000000000000000000c00000000000000003000000000300c02048010240000000000020000104800000000000000000000000000000000024000000000000000010000200000000000000100002000000000000000000000000000000000000240600000000060180000000000000000000000000000000000000000000000000000018030000001803000000000000000000000240001803000000000300000000000000000009000000000000000000000000000000000020000100000000000000200001000000000601800000000000000c060000000c06000090000000001000040180000c060000100c35
def B29 (r : Fin 10) (c : Cell 29) : ZMod 2 :=
 if h : r.val < 8 then mL 9 29 (bOB 9 8 bits9 ⟨r.val, h⟩) c
 else mL 5 29 (bOB 5 2 bits5 ⟨r.val - 8, by omega⟩) c
def colMask29 (i j : Nat) : Nat :=
 let lo := match m1D 9 i, m1D 9 j with
   | some a, some b => cmBA 9 8 bits9 a.val b.val
   | _, _ => 0
 let hi := match m1D 5 i, m1D 5 j with
   | some a, some b => cmBA 5 2 bits5 a.val b.val
   | _, _ => 0
 lo + 256 * hi
def sM9 : Nat := 0x40011940008100811f858002050500031800003300b101000505183345b6
def oM9 : Nat := 0x400019000081008119810002040400020000001100910100010100224426
def sM16 : Nat := 0x28040011940808300811d05000005050081180000330033014085071ab345b6
def oM16 : Nat := 0x280000019000083008001000000040400810000001000230100850608830426
def c9N (i : Nat) : Nat := (if Nat.blt i 27 then (if Nat.blt i 13 then (if Nat.blt i 6 then (if Nat.blt i 3 then (if Nat.blt i 1 then 1 else (if Nat.blt i 2 then 2 else 4)) else (if Nat.blt i 4 then 5 else (if Nat.blt i 5 then 7 else 8))) else (if Nat.blt i 9 then (if Nat.blt i 7 then 10 else (if Nat.blt i 8 then 14 else 16)) else (if Nat.blt i 11 then (if Nat.blt i 10 then 17 else 20) else (if Nat.blt i 12 then 21 else 27)))) else (if Nat.blt i 20 then (if Nat.blt i 16 then (if Nat.blt i 14 then 28 else (if Nat.blt i 15 then 32 else 34)) else (if Nat.blt i 18 then (if Nat.blt i 17 then 40 else 42) else (if Nat.blt i 19 then 56 else 64))) else (if Nat.blt i 23 then (if Nat.blt i 21 then 68 else (if Nat.blt i 22 then 69 else 71)) else (if Nat.blt i 25 then (if Nat.blt i 24 then 80 else 81) else (if Nat.blt i 26 then 84 else 85))))) else (if Nat.blt i 41 then (if Nat.blt i 34 then (if Nat.blt i 30 then (if Nat.blt i 28 then 107 else (if Nat.blt i 29 then 108 else 112)) else (if Nat.blt i 32 then (if Nat.blt i 31 then 113 else 128) else (if Nat.blt i 33 then 130 else 136))) else (if Nat.blt i 37 then (if Nat.blt i 35 then 138 else (if Nat.blt i 36 then 145 else 159)) else (if Nat.blt i 39 then (if Nat.blt i 38 then 160 else 162) else (if Nat.blt i 40 then 167 else 168)))) else (if Nat.blt i 48 then (if Nat.blt i 44 then (if Nat.blt i 42 then 169 else (if Nat.blt i 43 then 170 else 171)) else (if Nat.blt i 46 then (if Nat.blt i 45 then 172 else 176) else (if Nat.blt i 47 then 183 else 192))) else (if Nat.blt i 51 then (if Nat.blt i 49 then 199 else (if Nat.blt i 50 then 214 else 216)) else (if Nat.blt i 53 then (if Nat.blt i 52 then 219 else 220) else (if Nat.blt i 54 then 224 else 238))))))
def c16N (i : Nat) : Nat := (if Nat.blt i 30 then (if Nat.blt i 15 then (if Nat.blt i 7 then (if Nat.blt i 3 then (if Nat.blt i 1 then 1 else (if Nat.blt i 2 then 2 else 4)) else (if Nat.blt i 5 then (if Nat.blt i 4 then 5 else 7) else (if Nat.blt i 6 then 8 else 10))) else (if Nat.blt i 11 then (if Nat.blt i 9 then (if Nat.blt i 8 then 14 else 16) else (if Nat.blt i 10 then 17 else 20)) else (if Nat.blt i 13 then (if Nat.blt i 12 then 21 else 23) else (if Nat.blt i 14 then 25 else 27)))) else (if Nat.blt i 22 then (if Nat.blt i 18 then (if Nat.blt i 16 then 28 else (if Nat.blt i 17 then 32 else 33)) else (if Nat.blt i 20 then (if Nat.blt i 19 then 34 else 40) else (if Nat.blt i 21 then 42 else 47))) else (if Nat.blt i 26 then (if Nat.blt i 24 then (if Nat.blt i 23 then 54 else 56) else (if Nat.blt i 25 then 64 else 65)) else (if Nat.blt i 28 then (if Nat.blt i 27 then 68 else 69) else (if Nat.blt i 29 then 80 else 81))))) else (if Nat.blt i 45 then (if Nat.blt i 37 then (if Nat.blt i 33 then (if Nat.blt i 31 then 84 else (if Nat.blt i 32 then 85 else 107)) else (if Nat.blt i 35 then (if Nat.blt i 34 then 108 else 112) else (if Nat.blt i 36 then 119 else 128))) else (if Nat.blt i 41 then (if Nat.blt i 39 then (if Nat.blt i 38 then 130 else 136) else (if Nat.blt i 40 then 138 else 160)) else (if Nat.blt i 43 then (if Nat.blt i 42 then 162 else 168) else (if Nat.blt i 44 then 170 else 171)))) else (if Nat.blt i 52 then (if Nat.blt i 48 then (if Nat.blt i 46 then 172 else (if Nat.blt i 47 then 176 else 183)) else (if Nat.blt i 50 then (if Nat.blt i 49 then 192 else 193) else (if Nat.blt i 51 then 199 else 207))) else (if Nat.blt i 56 then (if Nat.blt i 54 then (if Nat.blt i 53 then 214 else 216) else (if Nat.blt i 55 then 219 else 220)) else (if Nat.blt i 58 then (if Nat.blt i 57 then 224 else 238) else (if Nat.blt i 59 then 247 else 249))))))
def cols9 (j : Fin 55) : Nat := c9N j.val
def cols16 (j : Fin 60) : Nat := c16N j.val
def mkWn (W : (Fin 8 -> ZMod 2) -> ℤ) (x : Nat) : ℤ := if h : x < 2 ^ 8 /\ x ≠ 0 then W (vOM (⟨x, h.1⟩ : Fin (2 ^ 8))) else 0
def w0List4 : List (Nat × Nat) := [(2,2),(3,4),(4,4),(5,2),(7,1),(10,2),(11,2),(12,2),(13,2)]
def w0List9 : List (Nat × Nat) := [(1,2),(2,2),(5,4),(10,4),(14,4),(17,2),(21,2),(32,2),(40,2),(56,2),(64,4),(68,4),(71,2),(80,4),(84,2),(113,2),(130,2),(138,2),(145,4),(160,4),(167,4),(168,2),(171,4),(172,2),(176,4),(183,2),(192,2),(199,2),(216,4),(219,2),(220,2),(238,2)]
def w0List16 : List (Nat × Nat) := [(1,2),(2,2),(5,4),(10,2),(16,2),(17,2),(23,2),(27,2),(33,4),(34,2),(40,2),(42,2),(47,2),(56,2),(64,2),(65,4),(69,4),(84,2),(112,4),(119,4),(130,4),(138,2),(168,2),(171,5),(183,4),(192,4),(193,2),(199,2),(216,4),(219,2),(220,2),(247,4),(249,2)]
def w0ValNat : List (Nat × Nat) -> Nat -> Nat
 | [], _ => 3
 | (y, val) :: rest, x => if Nat.beq x y then val else w0ValNat rest x
def w0Lookup (L : List (Nat × Nat)) (x : Nat) : ℤ :=
 (w0ValNat L x : ℤ) - 3
def w0SumShift (d v : Nat) : List (Nat × Nat) -> Nat
 | [] => 0
 | (y, val) :: rest => (if bD d v y then 6 - val else val) + w0SumShift d v rest
def checkW0List (d D histVal : Nat) (L : List (Nat × Nat)) : Bool :=
 lAI L.length (fun i =>
   let p := L.getD i (0, 3)
   Nat.blt 0 p.1 && Nat.blt p.1 (2 ^ d) && Nat.ble 1 p.2 && Nat.ble p.2 5 &&
   lAI L.length (fun j => Nat.beq i j || !Nat.beq p.1 (L.getD j (0, 3)).1)) &&
 lAI (2 ^ d) (fun x =>
   Nat.beq x 0 ||
   (let m := hG histVal x
    let v := w0ValNat L x
    let a := if Nat.ble v 3 then 3 - v else v - 3
    Nat.ble a m && Nat.beq ((m + v + 3) % 2) 0)) &&
 lAI (2 ^ d) (fun v => Nat.ble (w0SumShift d v L) (D + 3 * L.length))
def checkW0ListBoundsOnly (d histVal : Nat) (L : List (Nat × Nat)) : Bool :=
 lAI L.length (fun i =>
   let p := L.getD i (0, 3)
   Nat.blt 0 p.1 && Nat.blt p.1 (2 ^ d) && Nat.ble 1 p.2 && Nat.ble p.2 5 &&
   lAI L.length (fun j => Nat.beq i j || !Nat.beq p.1 (L.getD j (0, 3)).1)) &&
 lAI (2 ^ d) (fun x =>
   Nat.beq x 0 ||
   (let m := hG histVal x
    let v := w0ValNat L x
    let a := if Nat.ble v 3 then 3 - v else v - 3
    Nat.ble a m && Nat.beq ((m + v + 3) % 2) 0))
def checkIndepCover (suppMask oddMask minLen : Nat)
   (triples : List (List Nat × List Nat × List Nat)) : Bool :=
 triples.all (fun t =>
   checkIndepTriple suppMask t.1 t.2.1 t.2.2 &&
   Nat.ble minLen t.1.length &&
   lAI t.1.length (fun i => Nat.beq i 0 || oddMask.testBit (t.1.getD i 0))) &&
 lAI 256 (fun x =>
   !suppMask.testBit x ||
   triples.any (fun t =>
     Nat.beq (t.1.getD 0 0) x ||
     (oddMask.testBit x && oddMask.testBit (t.1.getD 0 0) &&
      lAny t.1.length (fun i => Nat.beq (t.1.getD i 0) x))))
def checkMat8Lin (suppMask oddMask : Nat) (M Minv MT : Fin 8 -> Nat) : Bool :=
 lAI 8 (fun i =>
   if hi : i < 8 then
     Nat.blt (M ⟨i, hi⟩) 256 && Nat.blt (Minv ⟨i, hi⟩) 256 && Nat.blt (MT ⟨i, hi⟩) 256 &&
     Nat.beq (aM8 Minv (M ⟨i, hi⟩)) (1 <<< i) &&
     Nat.beq (aM8 M (Minv ⟨i, hi⟩)) (1 <<< i) &&
     lAI 8 (fun j =>
       if hj : j < 8 then (Minv ⟨j, hj⟩).testBit i == (MT ⟨i, hi⟩).testBit j else false)
   else false) &&
 lAI 256 (fun x =>
   (suppMask.testBit (aM8 M x) == suppMask.testBit x) &&
   (oddMask.testBit (aM8 M x) == oddMask.testBit x))
def indep9 : List (List Nat × List Nat × List Nat) := [([4,2,145,167,219],[21,27,24,17,8],[49,72,129]),([7,1,10,145,238],[10,27,6,16,14],[46,78,158]),([8,1,64,172,219],[14,3,66,4,2],[18,36,134]),([16,2,145,172,216],[29,2,1,4,12],[36,76,137]),([20,2,56,113,183],[25,31,8,28,29],[41,92,157]),([27,1,2,64,167],[8,13,14,64,4],[24,36,132]),([28,1,2,56,64],[4,1,2,12,64],[24,44,128]),([34,1,64,145,172],[2,17,64,16,4],[12,38,148]),([42,1,14,176,199],[6,11,14,16,10],[54,74,154]),([69,10,145,167,176],[14,8,5,10,21],[63,78,154]),([81,2,167,199,216],[5,6,32,36,8],[29,105,140]),([85,2,14,56,192],[1,7,5,13,65],[28,45,193]),([107,1,2,145,167],[8,29,14,16,4],[44,72,148]),([108,1,2,64,145],[4,17,2,68,16],[12,36,144]),([112,2,21,84,238],[28,10,1,13,8],[52,89,136]),([128,1,167,176,216],[146,3,2,24,8],[6,58,72]),([136,1,64,145,167],[8,19,64,16,2],[6,34,154]),([159,1,2,176,199],[8,5,6,24,12],[56,76,156]),([162,1,64,145,199],[6,21,68,16,4],[8,38,146]),([169,10,21,84,219],[10,22,31,27,20],[42,79,158]),([170,5,14,56,192],[7,1,5,10,64],[26,45,199]),([214,1,2,64,176],[4,1,6,68,20],[8,52,144]),([224,1,40,172,219],[42,3,14,4,2],[18,104,172]),([1,2,14,56,64],[1,6,4,12,64],[28,44,128]),([5,10,56,68,192],[1,2,10,5,69],[26,42,197]),([17,2,14,56,80],[1,6,4,12,29],[44,93,128]),([21,2,56,113,172],[29,2,17,28,25],[52,92,153]),([32,1,14,56,64],[42,1,2,10,64],[6,26,128]),([40,1,14,64,219],[10,7,4,70,6],[22,42,134]),([71,1,10,56,183],[26,5,6,14,30],[48,90,158]),([84,2,14,113,176],[12,10,8,1,29],[60,77,157]),([130,1,14,56,64],[6,1,4,12,64],[28,44,134]),([138,1,14,56,64],[6,1,4,10,64],[26,42,134]),([145,1,2,64,167],[16,21,6,64,4],[8,36,148]),([160,1,14,56,192],[42,1,2,10,64],[6,26,234]),([168,5,14,56,68],[26,1,2,16,7],[42,71,154]),([171,5,10,56,113],[31,4,29,10,26],[47,90,159]),([199,1,2,14,56],[28,29,6,24,16],[48,92,156]),([216,1,10,64,183],[14,5,6,78,4],[26,36,138]),([220,1,2,14,56],[28,1,26,24,12],[44,92,156]),([238,1,2,145,183],[8,17,6,28,12],[36,72,152])]
def indep16 : List (List Nat × List Nat × List Nat) := [([4,2,33,183],[20,18,17,16],[8,33,64,144]),([7,1,10,56],[4,5,6,14],[30,46,64,128]),([8,1,23,112],[8,3,2,18],[6,50,82,128]),([14,1,2,112],[4,1,6,16],[12,48,80,128]),([20,2,33,199],[16,22,21,20],[8,53,84,148]),([21,10,33,119],[14,8,5,10],[20,47,74,128]),([25,1,10,112],[10,11,2,26],[4,58,90,128]),([28,1,2,47],[16,21,22,20],[12,52,64,128]),([32,5,23,27],[32,3,7,5],[13,18,64,128]),([54,1,2,199],[16,21,6,20],[8,48,84,148]),([68,2,33,183],[20,18,17,16],[8,33,84,144]),([80,2,33,183],[20,6,5,4],[8,33,84,132]),([81,2,47,119],[5,6,8,12],[25,36,73,128]),([85,2,33,192],[4,2,5,68],[8,20,37,196]),([107,1,2,247],[8,13,14,4],[20,44,76,132]),([108,1,2,247],[8,13,14,12],[28,36,68,140]),([128,1,23,27],[128,3,4,6],[14,18,32,64]),([136,1,23,27],[14,3,4,6],[18,32,64,142]),([160,1,27,47],[36,3,6,4],[10,22,64,164]),([162,1,23,27],[14,13,4,8],[28,46,64,142]),([170,5,23,27],[13,14,10,5],[31,45,64,141]),([171,2,16,47],[5,3,16,4],[9,33,64,133]),([172,1,2,56],[4,1,2,12],[28,40,64,132]),([176,1,2,47],[16,5,6,4],[12,52,64,144]),([207,1,2,112],[4,5,6,16],[12,48,84,132]),([214,1,2,112],[4,1,6,20],[8,52,80,132]),([224,1,2,112],[48,1,2,16],[4,8,96,176]),([238,1,2,112],[4,1,6,16],[12,52,84,132]),([1,2,47,112],[5,6,4,16],[12,52,80,128]),([5,10,23,112],[11,8,10,26],[5,58,90,128]),([16,2,33,183],[20,6,5,4],[8,33,64,132]),([17,2,33,183],[20,6,17,4],[8,53,64,132]),([27,1,23,40],[6,3,4,14],[18,46,64,128]),([34,1,23,199],[6,5,16,20],[8,38,84,148]),([42,1,23,27],[18,17,4,20],[14,50,64,128]),([56,1,2,112],[8,1,2,24],[4,48,88,128]),([64,2,33,199],[68,6,5,4],[8,16,37,132]),([65,2,33,183],[33,6,36,4],[8,20,97,132]),([69,2,33,183],[20,18,5,16],[8,53,84,144]),([84,2,47,112],[5,3,1,21],[9,52,80,128]),([119,1,2,47],[12,5,6,8],[28,36,76,128]),([130,1,23,27],[14,13,4,8],[28,32,64,142]),([138,1,23,27],[18,17,4,20],[14,32,64,146]),([168,1,23,27],[14,3,4,6],[18,46,64,142]),([192,2,16,33],[64,2,16,1],[4,8,33,192]),([193,2,16,112],[1,2,48,32],[4,8,97,129]),([216,1,10,119],[14,5,6,4],[26,36,74,142]),([219,1,10,47],[16,21,22,4],[10,36,80,144]),([220,1,2,47],[16,21,22,20],[12,52,80,144]),([247,1,2,112],[4,5,6,20],[8,48,80,132]),([249,1,2,119],[8,13,6,4],[28,44,76,136])]
def basis9 : Fin 8 -> Nat
 | ⟨0, _⟩ => 1
 | ⟨1, _⟩ => 2
 | ⟨2, _⟩ => 5
 | ⟨3, _⟩ => 10
 | ⟨4, _⟩ => 17
 | ⟨5, _⟩ => 32
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 130
def dual9 : Fin 8 -> Nat
 | ⟨0, _⟩ => 21
 | ⟨1, _⟩ => 138
 | ⟨2, _⟩ => 4
 | ⟨3, _⟩ => 8
 | ⟨4, _⟩ => 16
 | ⟨5, _⟩ => 32
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 128
def basis16 : Fin 8 -> Nat
 | ⟨0, _⟩ => 1
 | ⟨1, _⟩ => 17
 | ⟨2, _⟩ => 27
 | ⟨3, _⟩ => 34
 | ⟨4, _⟩ => 42
 | ⟨5, _⟩ => 47
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 168
def dual16 : Fin 8 -> Nat
 | ⟨0, _⟩ => 21
 | ⟨1, _⟩ => 178
 | ⟨2, _⟩ => 162
 | ⟨3, _⟩ => 138
 | ⟨4, _⟩ => 46
 | ⟨5, _⟩ => 4
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 128
def basis16_r1 : Fin 8 -> Nat
 | ⟨0, _⟩ => 1
 | ⟨1, _⟩ => 2
 | ⟨2, _⟩ => 5
 | ⟨3, _⟩ => 10
 | ⟨4, _⟩ => 16
 | ⟨5, _⟩ => 33
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 130
def dual16_r1 : Fin 8 -> Nat
 | ⟨0, _⟩ => 37
 | ⟨1, _⟩ => 138
 | ⟨2, _⟩ => 4
 | ⟨3, _⟩ => 8
 | ⟨4, _⟩ => 16
 | ⟨5, _⟩ => 32
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 128
def basis16_r2 : Fin 8 -> Nat
 | ⟨0, _⟩ => 2
 | ⟨1, _⟩ => 1
 | ⟨2, _⟩ => 5
 | ⟨3, _⟩ => 10
 | ⟨4, _⟩ => 16
 | ⟨5, _⟩ => 33
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 130
def dual16_r2 : Fin 8 -> Nat
 | ⟨0, _⟩ => 138
 | ⟨1, _⟩ => 37
 | ⟨2, _⟩ => 4
 | ⟨3, _⟩ => 8
 | ⟨4, _⟩ => 16
 | ⟨5, _⟩ => 32
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 128
def basis16_r5 : Fin 8 -> Nat
 | ⟨0, _⟩ => 5
 | ⟨1, _⟩ => 1
 | ⟨2, _⟩ => 2
 | ⟨3, _⟩ => 10
 | ⟨4, _⟩ => 16
 | ⟨5, _⟩ => 33
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 130
def dual16_r5 : Fin 8 -> Nat
 | ⟨0, _⟩ => 4
 | ⟨1, _⟩ => 37
 | ⟨2, _⟩ => 138
 | ⟨3, _⟩ => 8
 | ⟨4, _⟩ => 16
 | ⟨5, _⟩ => 32
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 128
def basis16_r17 : Fin 8 -> Nat
 | ⟨0, _⟩ => 17
 | ⟨1, _⟩ => 1
 | ⟨2, _⟩ => 2
 | ⟨3, _⟩ => 5
 | ⟨4, _⟩ => 10
 | ⟨5, _⟩ => 33
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 130
def dual16_r17 : Fin 8 -> Nat
 | ⟨0, _⟩ => 16
 | ⟨1, _⟩ => 53
 | ⟨2, _⟩ => 138
 | ⟨3, _⟩ => 4
 | ⟨4, _⟩ => 8
 | ⟨5, _⟩ => 32
 | ⟨6, _⟩ => 64
 | ⟨7, _⟩ => 128
def d4M : Fin 8 -> Fin 8 -> Nat
 | ⟨0, _⟩ => fun k => (0x8040201008040201 >>> (8 * k.val)) &&& 255
 | ⟨1, _⟩ => fun k => (0x51a8550a44a05422 >>> (8 * k.val)) &&& 255
 | ⟨2, _⟩ => fun k => (0x72f6cc1accf7738 >>> (8 * k.val)) &&& 255
 | ⟨3, _⟩ => fun k => (0xd6c719dbe06b211b >>> (8 * k.val)) &&& 255
 | ⟨4, _⟩ => fun k => (0xd611cf05e0551745 >>> (8 * k.val)) &&& 255
 | ⟨5, _⟩ => fun k => (0x7286b82ac20dc2a >>> (8 * k.val)) &&& 255
 | ⟨6, _⟩ => fun k => (0x51f904f7441941d8 >>> (8 * k.val)) &&& 255
 | ⟨7, _⟩ => fun k => (0x80c0a070086c8ab7 >>> (8 * k.val)) &&& 255
def d4Minv : Fin 8 -> Fin 8 -> Nat
 | ⟨0, _⟩ => fun k => (0x8040201008040201 >>> (8 * k.val)) &&& 255
 | ⟨1, _⟩ => fun k => (0x51a8550a44a05422 >>> (8 * k.val)) &&& 255
 | ⟨2, _⟩ => fun k => (0x72f6cc1accf7738 >>> (8 * k.val)) &&& 255
 | ⟨3, _⟩ => fun k => (0xd6c719dbe06b211b >>> (8 * k.val)) &&& 255
 | ⟨4, _⟩ => fun k => (0xd611cf05e0551745 >>> (8 * k.val)) &&& 255
 | ⟨5, _⟩ => fun k => (0x51f904f7441941d8 >>> (8 * k.val)) &&& 255
 | ⟨6, _⟩ => fun k => (0x7286b82ac20dc2a >>> (8 * k.val)) &&& 255
 | ⟨7, _⟩ => fun k => (0x80c0a070086c8ab7 >>> (8 * k.val)) &&& 255
def d4MT : Fin 8 -> Fin 8 -> Nat
 | ⟨0, _⟩ => fun k => (0x8040201008040201 >>> (8 * k.val)) &&& 255
 | ⟨1, _⟩ => fun k => (0x44aa45a2502a11a0 >>> (8 * k.val)) &&& 255
 | ⟨2, _⟩ => fun k => (0x1c366b036deec6d6 >>> (8 * k.val)) &&& 255
 | ⟨3, _⟩ => fun k => (0xd8dc0eb135c0d577 >>> (8 * k.val)) &&& 255
 | ⟨4, _⟩ => fun k => (0xa8ad08c620b7a277 >>> (8 * k.val)) &&& 255
 | ⟨5, _⟩ => fun k => (0x51db50d5453810d6 >>> (8 * k.val)) &&& 255
 | ⟨6, _⟩ => fun k => (0x1a226d026b8ab1a0 >>> (8 * k.val)) &&& 255
 | ⟨7, _⟩ => fun k => (0xe35435110e050301 >>> (8 * k.val)) &&& 255
def loMask9 (x : Nat) : Nat := (if Nat.beq (x &&& 8) 0 then (if Nat.beq (x &&& 4) 0 then (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x0 else 0x1000000001000001000000001000001000001000000001001000000000000001000000001001000001000001001000000000000000000000000001001000001000000000000001001000000001) else (if Nat.beq (x &&& 1) 0 then 0x1000000001000001001000001000000001001000000001001000001000001000001000000000000001000000000000001000000000000001000001000000001000000000000001001000001000000001000 else 0x1000000000000001000000000000000000001001000000001000000001001000001000001000000000001000001000000001000000000001000001000000000001000001000001001000000001000001001)) else (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1000001000000001001000001000001000000000000001000000001000000000000000000000001000001001000000001001001000000000000000000001000001001000000001000000001001001000000 else 0x1000001001000001000000000000001001000001000000000000000001000000000000001000001001000001001000000000001000000000000000000001001000001001000001000000000000001000001) else (if Nat.beq (x &&& 1) 0 then 0x1001000000000000000000001001001000000000001000000000001000001000000000001001001001000000000001001000000001000001000001001001001000000000001000000001001001000 else 0x1000000000001000001000001000001001000001001000001001001000001000001000001000000001001000001000001000000001000001000001000000001001000000001000001000001001001))) else (if Nat.beq (x &&& 4) 0 then (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1000001001001000000000000000001001001001001000000000001000001001000000000000001001000000000000000000000000001001001000000001001000000000000001001001000000000000000 else 0x1000001000001000001000001000001000001000001001000000000001001001000000001000001000001000001000001001000000001001001000000001000001000001000001001001001001000000001) else (if Nat.beq (x &&& 1) 0 then 0x1000001001001000001000001000000001001001001000000000000001001000000000001000000000000000001000000000001000001001000001000000000000000000000001001000000001000 else 0x1001001001000000000000001001000000001000001000001001000001001000001000001001001000001000000001000000001000001001000001001001000001000000000001000001000001001)) else (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001001001000001000000001001001001001000000000000001001000000000000000001001001000000001001001000001001001000000000001001001000000000001001001001001000000 else 0x1001000000000000000000001000001000000000001001001001000000001000000000000001001000000000001000001001001000000000000000001001000000001001000000001000001) else (if Nat.beq (x &&& 1) 0 then 0x1000000000001000000000000000000000000001001000001000001000000001001000000000000000001001000000000001001000001000001001000000000001001000000001000001000001001001000 else 0x1000000001001000001000001000000001000000001001001000000001000001001000001000000001000001001000001000001000001000001001000000001000001001000001000001001000001001001))))
def hiMask9 (x : Nat) : Nat := (if Nat.beq (x &&& 8) 0 then (if Nat.beq (x &&& 4) 0 then (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x0 else 0x1001001001000000001001000000000000000000000000001001000000000000001001000000001001001001000000000000001000000000000001001001001001001000000000000000000000000) else (if Nat.beq (x &&& 1) 0 then 0x1001000000000000000000001001001001001001001001001001000000000000000000001001001001000000000000000000000000001001001001001000000000000000000000000000000000000000000 else 0x1001001001001001000000000000001001001001001001001001001001000000000000000000001001001001001001000000000000000001001001001001001001001001001000000000000000000000000)) else (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001000000000000000000000000000000000000000000000000001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000 else 0x1001000000000000001001001001000000000000000000000000001001000000000000000000001001000000000000001001001001001000000000000001001001001001001000000000000000000000000) else (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001001001001001001001001001000000000000000000000000000000001001001001001001001001001001001001001000000000000000000000000000000000000000000 else 0x1001000000001001001001001001001001001001000000000000001001000000000000000000001001001001000001001001001001001001001001001000000000000000000000000))) else (if Nat.beq (x &&& 4) 0 then (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x1001000000000000001001000000001001001001001001001001000000001001001001001001000000001001001001000000000000001000000000000001001001001001001000000000000000000000000) else (if Nat.beq (x &&& 1) 0 then 0x1001001001001001000000000000000000000000000000001001001001001001001001001001000000000000000000000000001001001001001000000000000000000000000000000000000000000 else 0x1001001001000000000000000000000000000000001001001001000000001001001001001001000000000000000001001001001001001001001001001000000000000000000000000)) else (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000 else 0x1001001001000000000000001001001001001001001001000000001001001001000000001001000000000000001001001001001000000000000001001001001001001000000000000000000000000) else (if Nat.beq (x &&& 1) 0 then 0x1001000000000000000000000000000000000000000000000000001001001001001001000000000000001001001001001001001001001001001001001000000000000000000000000000000000000000000 else 0x1001001001001001000000001001000000000000000000000000000000001001001001001001000000000000000000001001001001000001001001001001001001001001001000000000000000000000000))))
def lM9 (v : Nat) : Nat := sN (v &&& 15) fun lo => sN (v >>> 4) fun hi => loMask9 lo ^^^ hiMask9 hi
def loMask16 (x : Nat) : Nat := (if Nat.beq (x &&& 8) 0 then (if Nat.beq (x &&& 4) 0 then (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x0 else 0x1001000000000001000000001001001000001000000001000000000000000000000000001000000001001000001000001000001000000000001000000000001000000001001001001000001000000000000001001000000001) else (if Nat.beq (x &&& 1) 0 then 0x1001000000001000001001001000000001000000001001000001000001000001000001000000001000000000000000000000000000001001001000001000000000001000001000000000000001001000001000000001000 else 0x1000001000000000000001000000001000000000000000001000001000001000001000000000000000001000001000001000001000000001000001000001001000000000001000001000001000001001000000001000001001)) else (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001000001000000001001001000000001000001000000000000000000000000000001000001000001001000000001001000000000001001000000000000000001000000001001001000000001000000001001001000000 else 0x1000001000001001000001000000001000000000001001000000000000000000000000000000001001000001001000000001001000000001000000000000001000001001001000000001001000001000000000000001000001) else (if Nat.beq (x &&& 1) 0 then 0x1001000000000000000000000000001001001000001000001000001000000000001001001001000000001001000000000000000001000001000000001001000000001001000000000001000000001001001000 else 0x1001000000001000000000001001001000001000001000001000001000001000001000001000001000000001001000000001001000000000001001000001001000001000001001000001001000000001000001000001001001))) else (if Nat.beq (x &&& 4) 0 then (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1000001000001001001000001000000000000000001001001001000000001001000000000000001001000000000000000000000000001000001001001000000000001001001000000000000000001001001000000000000000 else 0x1001000001000001000000001001000001000001000001001000000001001000000001000001000001000001000001000001000001000000001001000001000001000000001001000001000001001001001001000000001) else (if Nat.beq (x &&& 1) 0 then 0x1001000000001000001001000001000000001000001000000001001000000001001000001000001000000000000000000000000000001001000000001001000000001000001001000000000000000000001001000000001000 else 0x1001001001001000001000000000001001000001001000000001001000000000001001001000001000001000001000001001001000001001001000001001000000001000001000000000001000001000001001)) else (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001000000000001001001000001000000001000000001001001000000001001000000001000000001001001000000001001000000001001000001001000000000000001001001001001000000000001001001001001000000 else 0x1001001000001000000000000000001001000000001001000000000000000000000001001000000001001000001001001001001000001000000000000000000001001000000001001000000001000001) else (if Nat.beq (x &&& 1) 0 then 0x1000001000000000001000001000000000000000000000000001001000000001001000000000000000001001000000001001000000001000001000001001000000000000001000001001000000001000001000001001001000 else 0x1001000000001001000000001001000001000000001000001001000000001001000001000000001000001001000000001001000001000000000001001001000000001000001000001001000001000001001000001001001))))
def hiMask16 (x : Nat) : Nat := (if Nat.beq (x &&& 8) 0 then (if Nat.beq (x &&& 4) 0 then (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x0 else 0x1001000000001001001001000000000000001001000000000000000000000000000000001001000000001001001001000000000000001001000000000000000000001001001001001001001001000000000000000000000000) else (if Nat.beq (x &&& 1) 0 then 0x1001001001000000000000000000000000001001001001001001001001000000000000001001001001000000000000000000000000001001001001001001001001000000000000000000000000000000000000000000000000 else 0x1001001001001001000000000000000000001001001001001001000000000000000000001001001001001001000000000000000000001001001001001001001001001001001001001001000000000000000000000000)) else (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001001001001001000000000000000000000000000000000000001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000 else 0x1001000000000000001001001001001001000000000000000000000000000000000000001001000000000000001001001001001001000000000000000000001001001001001001001001000000000000000000000000) else (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001001001001001001001001001000000000000000000000000001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000 else 0x1001000000000000000000001001001001000000001001001001001001000000000000001001000000000000000000001001001001000000001001001001001001001001001001001001001001000000000000000000000000))) else (if Nat.beq (x &&& 4) 0 then (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x1001000000000000001001001001000000001001001001001001001001001001001001000000001001001001000000000000001001000000000000000000001001001001001001001001000000000000000000000000) else (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001000000000000000000000000001001001001001001001001000000000000000000000000001001001001001001001001000000000000000000000000000000000000000000000000 else 0x1001000000000000000000001001001001001001000000000000000000001001001001000000001001001001001001000000000000000000001001001001001001001001001001001001001001000000000000000000000000)) else (if Nat.beq (x &&& 2) 0 then (if Nat.beq (x &&& 1) 0 then 0x1001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000 else 0x1001000000001001001001000000000000000000001001001001001001001001001001000000001001000000000000001001001001001001000000000000000000001001001001001001001001000000000000000000000000) else (if Nat.beq (x &&& 1) 0 then 0x1001001001000000000000000000000000000000000000000000000000001001001001000000000000001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000 else 0x1001001001001001000000000000001001000000000000000000001001001001001001000000000000000000001001001001000000001001001001001001001001001001001001001001000000000000000000000000))))
def lM16 (v : Nat) : Nat := sN (v &&& 15) fun lo => sN (v >>> 4) fun hi => loMask16 lo ^^^ hiMask16 hi
def c_m9_0 : Nat := 0x4e66b2992874220d00c7eadf0777bdb44262ed8575a6d61557453474c2e925d47bd147a449508ce41108ea5352cc912a958a31205c687175451112543ce20e9683350c1182af02f404a600251f47a7c45d05e62a6984d65dfd6b15a17964b64e26924b647b19186a45319124e4226903138978d89a2dc4b312acb8509a103583c4e0eb88366a0c978306a0aa6811f033580bf5585686f969b45a6ced8e4a5b1e96a9581295c7a5694950f24f2531564b1b92866493b920a242218b672a9089c42242588a91e2a872421a34858d20ea2810e602c128c0299000cc8f4db88edc253692cd97b15ec43b08eb5212c0eae5a962a23a72a9a2a622944a496903122a28459d7e4e47129e4835101e342b0c62285820b40441008e009a900dc7b3e44c42330a6be412e26b65f2c8a4b09f2bae9fea60b490ca35a8825209a55b314e64578c722c590aa3c29e8a09c2447081a1e8d1283350474048a47d189e496d7588f61657c55c1d6c7e5a9b96074fed3056492d144642acd07a2abca672894a0f244c80b179a8515122083f10ebc32f02928093016d4a07415b49639588b614d7cd5c255094c3514544250ad422d04b3294bb5b7956a4428d0a246884a20487da1d786e3450cc408947da5f4d77d5bc76d4d8a562229845e5f5d71b5aa56086571d93074a9d149a42e509b4124e35345cb6462aaa88191a1d858714178486611543ef0e9b83470c9e810f5445415a5805768315849d4d23d10c7d9da35665584e25b2196a7557393c74ab5924ee489091d664524908424154da72c54aae222bc8871f48874f1a2485e7171c507a0d5f8327a0c1c205e035280a9e01551cb771159baae665d6a565515940ae4fdd30564a9591cd64520908d641158e2822c5c9056221586902141583c820d20832ae0c158208205dc0a56021594815816baec8e2a75218f4175b1461fddad8652d54e924031cb3714db2726a349906262a696472584d5d32521393534b51925345778c84e2a9c8a2d226f480be1d268729a12af84930f4283a720c9c827d07f41d304138049a47e939f446785dc47a6d359909e623d845597d61b5728944f4a9f928f4946914623c3cc9162ac689db201287a4e1d2c58b212343a9e0a3c1db0434804565165b05768315849d4d23d10d461ff17f35f317345cb96f15b876c9daad67b5905614d6dd5745509496522b47951c546e30a8a99d672b1c1784862101c3490cc50cc124820fc007a3972b6cad72b22f2b91ca82f254bc9323248bc916a39a8c3b2291c712f1b0bc5723154ec52c93b24a6920ec1a2f0511c084701b2abc357a1cc2b20ac22a54e924a431c946151453ede2e253214aa51ece4a38921428904355287f169f677395cc97175b24a68f3daccbb20ec5cb09ab6caa9a92752449c8e7515763c390e52253880ec1e386ae18d8519410283d60ae8219c063900968dfcb3cb4c23afcebe4b2eceae6aaa6a46a89dc92af244e4909a39f4884b1e667499c4cc6c3f1a1a6539190e562d1563c4f3f128e482d0f321839050cc133828e085d018e023aaf2b83eb2f92b360ad02b226c2252fe2bbdad994b54ab88ca52125554927923c848c43229f478b9c76702981a483f0f52392b0e11c246307b21758521c0ec8221c0625014fc8c8db0b6bb6a91a942724b691da39048d6a21a71d94f63f68f1a396895a152705360fd829a08352ae2503e8ae2ed7312c22ae36ba4ca9d24548951c7455fee364aaa4a54a28f4a218f440a0f842c0c547d25cc6e7125a08e665590b25fa2965a46a7fa92b5244e48e9523128a8a12fed3c138c152c24aae227198909166c42720d3c3090baa828a2079c8149044e80c901654b11656124179a0cc6126928884331e1d4dc672c940964235b05768315849d4d23d10d461e8b743db8569ada2b67ad70625b2d5c556ad4c5a503d38764d1532b4c552846491f91cb38e4abd229468621894589a055410c203540a5022c006247c45e85e74139b49685d9e966a5984e5da5706a5b1a950952254114e22925f44250b14213905f38a98c112aa9858f2125c2a9081381490440804955a1e057475d2d03b312c1dc15419f5a73307422507715980e55691258f144421115161d07661d76b5b354c54fad24d4114c87201c68718945910a9420704454b87afd3a3d0ddeeb3f9eb0148851614105544177a0cfe12692f8842f5185c6933980984b22908d6c561641d1b6fb5bcd629a979b596d626a57b55cd4f1a930ce4b1a92bb4a6d25b3ab4e8d289a895b1a6c509a12ec1902056c0ad0234046a001a91de42711098ae26127980425e42969b58b8960525697931564a9791e86473d106a42108ea862aa78a3221a17851a612908487101e83e420ea183950d3c224206558045e55a163aacae3a7d258d4075186f7172d8da8d2a3302c79adc5564558cb629498555afd645258ad5cc65219936664c2d2cb452790153afcb9f289989ab1d2c8688a142283c7a0a7c0a66017d1faf643d8a7261757fd552b948f4b2b92bd48bd1cae457501d3abcb9d289c880f1a3c60ca143c3dd0ebc32ae07ab80af00959541465b07d15e9772c5bfddbb416c2352dbeb42aa9149e5a5528e55200c4712f155a54294524a7910c43e2d0f7e30b890a208d1a8326a035c0b100251f257a75d05729b9c8d6f15a1b5a199655554e93c524c1292a464955204e4746908964174eaf38928c06a2ad480b1f44851d1219840d0e44354a0c9482856029b805d002194b0717678bb63ac1eaaba51e925a3b271b0554a449f3c7b3438a12207874a1a8864e0c83414a0478075706f7172d8da8d2a3302d6c155a4c76027d308d453519581fe57f5dc4566f45b6d6d15a9364358a6a5e189625e56c5551504d307a4b20929147451534444ea8a28b8850d6129184850d4422907a41902015c02500151cbe2e7f237fbc2ae36254c152a749580a4428e4a282894a142830a082a970b1d6657113892c7203a8c3d3ca57115a0567ecb54d4a9d24b473d1a53894c960297eaa51f1c732828963490cc51a084818aab037b8b96c6d4695198163678b96c55469b1e8163f7a85642584758a55c95266f2ad4534eb5c295524a38e923998494e19899c210f48320a7532155a4c76027d308d453561465b1241ff1743dca56d4d8c4e62ad79b594563b583d5854c1492a424a3524f486d1d345c513d4434ea462f92889f1cc4505a106c3290b92820f062c802b001591f577125b496659d8446601d7cf5e45644258355c4e4c1d2c94a939244e44ad10742acc8422f948aad2924905a224c6bb141c84bf0a938186a02b401347c45eab6e9db4466872cac83b1a2bfaacaab03a7d6988a4884892a21684291d5e686955a4ed923e3d28d5628a8956208ba4284606118053004d4b1281f537abdba4a6d4da06e613d82b604d54b523d2af491791c9e4410906b373cc0f2f9589042222787cb1abc3af0d1b82e66062c10f014c0135581f5167ad5b0c66131969559459529e52d54954fd5255483191c5246d5167a451e90e5243550b53acf8aa9e28d488c61ebb850c6101e83a7a0a9481e52065981150254045247e95f557815dcb7675d0b70989b09a646d8dd62ed846e5f9e978b592d93fd4b189209a47229164245350cb3a9d8d05a3254aa4e2515890b223d87ac212ac406e0f2c32ee0a9081882011a94b96c1d06a6d489907e635584b5e2d75225c2d6572571a93554b6c92a7e492d1d5422cebf352cc0b2ab8898f61efc51c6124883a6a042480922012491f46e725dc376d2d9a15659199052631997535a19964a650ed309e4a9a91c4a45fd0852415ceaa2304caab2262f8946e1edc6052141984cb121c83e820ef4189041f8088a006d1e0d70d5be76d1d9a046641d98d35d656a4e5a4d645258bd34f4c1692a6e47bd1646411cea422fecaa52262a894f202c6ad1414848aa0fc43cf0d3c14504168086e005d4f1201f4de7235c556ea99a092617568ba596d52524ff52b749179206a473e906f3accdc723074ab4c7923644650f923d390a3e2438818c1ff874841a4f05e209e823a044700b600aa3a26dd31304fcb45ac9aaf6a912983a493c909a39348dd9d6657a954944a270f484284882e1f5876a1a4864ec12482260658166042500a2002a990fa4f377ad0db0894b73ad16b2392c355751752466483d1cfe4174ea8e381cdcb3474c1b2c1cab3264494d242c88b21ea083e70e9483890d542890412808f016d579585a06c718aaed2654e8ec5151152293275308f14391a809d1c5d6d1b991d613796aa6571b9546e4dc59306e4245901d3af4bf16221b874a6187451d129b83dd0eb7821d02a9804a600f51f44a71139c356b959909611563f571a92a76471b914563f938f073a94c85e2acca45251087bb1d3c7251294835b0a1c26508228105e00954907ec59052631d625257653ed4a959253451290973ac4b072ae48111d647251a1c60714344ad0f343590c9c1ed06740b901654b132155a4c76027d308d453561464585e68331849a4a2210cc7a7437998b0512510cc556931d809f4c23514d465607e15ef97895e05676139a84e68659f9641597f95e179705521793494c1f92c945950f9431500563ab88a2da2054605143a81e5072418da045404d4787b3a9c8dfefb6454de6b2c532148051aca0e11861d4b8767234980bc5726114d46171a4ce602612c8a4235616c5914e
def c_m9_1 : Nat := 0x1e2d7735be5e6c2299e5262fd846a4fa293dd4ea9934d4ccd10d43750aae4226904ca3fb4ea9238948d09a2c9c88621c148689a14dc5052129434d0ca0830de021e800a6479f7f88557678a992a08e75b414b33528a2305021d5a06fa5b096af10ec22a7ca9e2a64a982a530a74134f17429a1265ac94914529126a7141c4850c2c29044a9e0df3b572cfba532534895218e2a3311f413cfa93cc4ea92c9caa52a5429a71c244ad12342ab089c210968212043a3912d54b33e54c87ae09495fa50f49253245290ba3928c2d2221482691fcf4754b194f44cf922e3c2d0e1dc2525092e152d0450c103502be0925020b404fa39104d53b33d44befae88c9f3125d295aa44c4883d208e475291a08465298a660b935e4c2d120843c88e1142421065e152104fa11a840b40a5822e047aa225c35484d271329ac82d27cb4954b246e8f47233a883920a27b59e7a7879d6d04232128c4d3014a1483d0e0dc25390922207865e152f050dc0d86128105023401a50355f4d25d33daca452feaaa7a908c947a490c903723dbc889f1f327a291e66655f130a4484f0fde39b8e13c3578b1e242b08aa2029061e154f0517c0e23024a8df65354ecd2533212cbf372d32a0ea619496ea55a4942b24e2924a40dc8f8d233a8a8a090c783b1bd2c674994dc648989a59893ca48470e15c283b09234202f051a4105b038a0a2f0217c042b237ca4d73b57a9169199909e5d254094c2d2a7e4a452442479c8f1537acd8d32968c452ce4aa42267490d204fe72718dc506212344130c2c2b1082418705241304c80168ea7b7decd74b492cc8552a9ea4fa60a495592510c8f4723094825320094783f1bca6d799584624965e54b933e482d11123f230f1e3978e2e3548a08c24b8810c1cb863e107f03fe0d7813ea8cae2d09e2483638bc42a79299c415098249e4a75b44d4a3494c612044a3bcad92b639bc42ac34b9e4a68a942a10a8249f6e05341cbe51a9454510143090ac11200c77d5b27a6c4dae4a6af5889e604d48b502d3d124d5532664ba528d45129105a421c905023a7ce08634308bf52290888d1ab085a5a1554535142c315a0a5409025461be56cf60ac8e2253cd4ce60e943a130513c5d0a683994a59ac4d4e29941c4918681608f5684f07fd5b276b9b9aa52691da2f653d884652553db4a3d2662486d1cb244919108a3d3cf2ce323cb352a54a2f221c7c71c1c487a101b82a620a6c1d504d4108a02bd1b256aa5a7ce3a50a933a3b14544250453e94f292c94ab4892342a7049411042a960e4ecf4a2cacb116bfdde933c94a4526d481d189444cde736595664298ac092d53e991224f67251c546a910457214282610946c25a6b691199ca2653d7f55a9d44d4bbd288e483d18464411905d32f4c8f3044aad242188af1f9c7331c1986a51a3c3fd0ac42550891811702554b12e4906f959b0b625d80b5a2d5eb4f1b932564bdd2042465d10b4290904823a5ce0b341b870421aac5cb1215840b0fac3970c208086e001591ffb6d6daa9a65269886a52ed3d024e9a935b4cda90ace4173901b3e9a8f3b3a6cd1022fec6b02156c486a106c31ce096c1db02ec09ce5641be466ae5a88e654697ff5f3548524c919306a4a2692732474d1a76441d0b3421cf2523a118c8522a11894d241488471cb470be1a1485c52102382bf0791810de0297808a64723dbe56aeda9f693d94b2641098455fbd284a49b091c4a469d911742dd08f3c9b8d0f32a4c8622fcca886211472421c245cf1214841f0c1a82a420a7c107e55a1feb6b909ab769179946e52154454c9528b49bd206e47159197441e90853edcf4f3c94c93312cc372fbc985e213c7af1c1284842102c3130aa08285079411302ac08b5161aa569f3b3397c963f15882a12fb60a41473248cc54a1287c131aaf69919a276717994b641d7e75d154a751153394b9c9287248351e5471191a5461191114214fc73c1cd153034aa6a245c717121583e509148225207ac1442042280855684b1244c956
def c_m9_2 : Nat := 0x2b35594c94fa71068062733594c943a11068063bfac5686eb3c542dee894228ba230a2aa72c83c8ed92b54ac76ac0b4aeaab5aa86a9aa9e4926124942d242a82291f56592921e3f78e523828d0c42e7893218f838a0ca8291c044100b200212b00dc6b35abcdae89cb2dac1a9e272536856a08d4536909a2e270a36242707b61b6863604d8009c8b6d867b298ec415052428723450c412018f62bc96d1e61584d5f16970625b2d645585d28742b504f2ab4a6522b484516158545e14144950cc5d6164856225051408700351dfd6d0e78a98c294c1599745e2250515539645815a1fe57c75eb9639c97cd5d22960757ad58d54453c4e4a17926b42998bd32eacb3d247c8591a94849f0dc431d089c147e0211800725501ea5771574b5a1560b572d3d94ae51285c2350472c948451ccc65328689121c8c4c2b0a4811e0258012a883e4ad52b3d6be7ae56a45a516927a2168559fca53292163878b9624585d6142829600aa3ffc593c75e6c9158463ecaf5de6cb278ac25f691458ac3e19022a960ff4bbf2d7cb29ac2dfe5749585d513531694ad5267ae94aa3da5f7944bc4858e723828baa2033062e167831a0aa80268f8f2eff4555a444a1fa589e0e2e76ff2764a44e62ba5cab0bed866b292a9243a018f8ee6c3296ca4492018f52b54ad16b28abaca98aa53a7a68fc29504f2a1490522b484518ac5d50dc59615482aeac8ac0ff7bf3ae723354acc53f301eba8b2e4acb8232d2aa23a7ba96ad2548c8f3f220ac7b3f1648c577921e42450fc8c2e78a20c2523081e132b04aa117828fc0823012cc8fff2f4cab8d1650a8e2a34a55a7d08a1f284a225041d5594e5a1241fff85bc96ee4b7caba5ac16ac4aa342d4c6531186c2b4fab3c94bf5d49668491fa46b2e923c3e90ec3201947c25e5f77219bf16c1d8935d65607e566550564d1d2862436504b3624d04e2fa4bb3272484821fec6a42171183e460ea422760624004e52e1f137a9f9e45a5d259669584d577541a93db4a5d0b7414cd86a241188c9216c7fb1a9885d312144090dbc3130aa415f022c95607acde51773d745e581595c4a4f2f928524295084a41138d87341cba72c54a9d4298fe7251ac4525141384990f9c3870c2682f0ac822088a0111801d5441fe6a7c229e48a722b9aaae671a975125855958464f22934464a339108a24228848a1f9a8704614228497a0aab8288a072b8188a05228108a0033917bbc232ebeb84ac0bcacd11393cf4be56a942a4928ec41190493fa4f4f3c44bf55d940e4c7923244a909e3f9a945d242f07ce0e270016abc3ffafd9be1c4e4433889cd79b5544d2213309cba7f2c0bca29a78f4903920ba6c2b1214442e8fcbc3a58b8e42835091641563050840a630191c04c808a002723e0d4e49b49eba3f2c084ad8aafaa621288ac9eca55a90c79510742a504423ecce353654bf52bf4abd2924905622248451fc46b3171384930af4144e021091f1b72199a495f6ebab9472daeb06a99aa4aa89a98ba55294aa48e906a20ac8469f766c25192a5549216444390b63f48d7624d86d2154702b6046a972bcac0ffebeb6f86b936dfdb572d24b292bdbae8acb021283e952a536902323b68539b3a52231209444c908943938a08c24d854ec0ec833a0938236007a3e0af55bb96d5ab3b2bf4aebeb09a7ce9ecb9d29b48638e8a4a09a7d29e225079208c3f38e2592888932178a9c24b064292083813a026a962889222c2c35994c44e2491c8063bb95a0c25eabd34886b20f83bc89cee5b9084df5734aed16b2a144a63127ae8c7b220ec828b1e9670211b1044827115ac42310fee3c3b0e0c429b861ec16710555c8f8f735a3b674574b5b9d56f541294d74d2d289467d0482382ca7508917a3fb8f0ac3838a5e182b058cc122812aa583d6ee82337dfcb03aa8ea68129a04a02f27d4c997f260ac8f7a30bc882520adc6c99526509921b442b8f1e43a290e6e385d061b416510550c123d03ce074b014dc042f00aa003923ffae8ef9099455ddd6fd531293f9efa3de8e2b2322883f2110c82811b2bd58a41c8784217d436520d18830620b2282a4209108208203f4084255a4c87f909f697745c896bc5a315e9a958955149504a49dd22f42ad086e41198a1927a4904222c48511c10869d10b435b0c1982c520aa429107ac1d306bc09b001d1fe6274159a2425ead7646573d585254154d1513d2a4242e09847449c1e6cf96225539392487916e4228f0ec3558952249860cc169854a1031024a08781e2049ab42a0ac0ff5bd4adb9b54ac03af0ab25abceac232abea89a889c9eca20c4865d2109c7529c0a45291264278e18435c8d1e1c3b0609c1431048a11a840a0223004a8f95bb2edb6b54ccca3af56ac452a884a221250a4936a21848661214a842a0a652e921645e9088c386f071541533052e124304660d2302a6015a920f58bc72eeeb550cbefaf16ace9288eca023254bc942923a288c7219dc859a090480f9612543949e4589096c38e70d4a434c873b4125b0451c104f02b6086814ac042b2b40e4e06ab1d70aa4fa358d1e06e8a9e2a4f0554a2cb8a1685140f8ff4bd72ea2b92ed5ab42ec02af6aba5529b29e45240e8e4a19a8229202e70b9692486913e42210e123528c122e49061a174856a14b84b20a510136a2cb22b0a728c2c35994c44e2491c8063d7c9ba2adf605516792942a331159a4490e208dc60a0e851408500151f657235be967700eb73ac3559eca151c5461d105415c6e0b2a249f4858f24850fc6ce1a2860a0882c00ea8cac0f2ab916dffb2bec4faf96b05ab96a13d280cc9e45267e884f217e843319165a5964f44ff9316353d0d0cc24587161829057e11f840f40e3d03160af80168f5353b91cdb3b328ac04af96b4292c1aa2512856a07a690c949a20c484b994ac5d8966a502f13924839114a35a8d1e243507cec1ce8448410b83b60c48289404ca960f5db7ceca272ea2b09a9745150453cb4c92930747ad10742ed0973a9ce15f8979e4ea43c82b201c6a5a12ac38708d421d072c1a9061381555321ea46754dd07676574465320948d504d3dd4d1d32d2d34b3d2a1c907229c88d211c8071acc69919346330c1c2b3069c146a044c08747ac299d566129949a5da574aa5b9d69f532b93c9a4cfd1f8e9a20948533210cc82f997661498125aa9653c582112164525112242f8d4f431d89094194860c4153b052e103302ab40888116ab4ac2c8900bed866b292a9243a018b4d7e43173b9047e09a9c3c4dcf05b552cc55afabcbc252ea6a23726a7494ea4268681215664594564c3710a640370d4dc2a8b0a094159848dc114103a74049808dc00eab20f2f8909dc57515c1164710ebe332d0a4b38ac0ea5d11493d9a57263219459d1046429d095d23132e4868d662427080a41fb873a11b8392c0c82128004e520169a8c863279208c41317da5cd606632a8ac3b5905d6d33d90974821504d4e56070713518cba5427918c7ae5e2567715bf16d9198a5622897ed5a269591e513492f14a15115a43118a29282888f5229d8844e1e94715a1a99861110643d10e53831b0a940856019791e35729dc0426fb5b676ad58a75a109667561a951b511092842443090c7379ca2d28108984e23b47c71c20849b0f1c385a0a938246a076c08d019d49078a5c156fbdb666621196a95715584a511d93a564dad2d54a151d8b7a21448647203e754940c44f311332384d0d4e34389238d20a1582486071c09f01bc05d00a5580704d9be4e625566c25793958ea54139449a4ea69109a43138ae762a1d8a0762613870ea169d8404e0fd4390e0c5424c2022694c87ffc4aea8b82adf2b6cad58b10eb94abdeacd43d20b4324e8732b4b492a24a1527d32220787ee1c38616042aa80b4d4643193c9046209ab0a70ff2d3ddaf13d3572beaab884a825288f49b5a6aa8a21218947979d0a643977a5c2967a5469436453909a3588c1a2ac853a12b8394c0d3820e05b80ee8f1fbb96d5292f9eb45abd6ae7aa1ea2ca7569aca30a8aca1b25d597165aa94d6455902a3078ab22458508c12f838b408aa960ee4738094c4392fe6b97ad3ab32f2ca6a8da7a29dca6f29a2f26628641210e5f397325af914e422f100cc35c8ab21f2d05124123b038bc0d38212c8e037310dcbf212f96b92b2cd6a2ba74dc9b212696975a5168f5a1884642117565a593d64859008438370a96242105104122103ae084129225c3fd6f55ba96e05af9b4a85a90cca23d28169f5a698c8a5a18a4825a011450a93d64758f3e344f0a91425a860f415584aa103d03964042923f56f15bb3eea293556cefb23ebeaabeaa95aa2aa43d2893c9daa6ea8a5a18f48029170f4504512164759116383d0d0f41f587aa183d050cc1229038a402aa3fcafd6bc5eecf53dabce5b22ebe6ae16b45abdaa22b27e69b6a18a480a9d565a3962654693de4c69128051c7c69312c79a1c48556122104611b021195a14e1e24676c5d536fa297d0a5cc55c9514d93894d2d92d3446d0d1a40138b5b2ca495f23a48856204c7771aa28684e153184910f14304e0a1882482082981d0206ed1fef78ddded76fab2df6b5caca292f90cbb6ae0aa88a8a049a372199c7a49548c518942a4f7910943bc8e0a353d0d362a31078941831054a122b0421ed071f80b15561ddd76b5c136da5aa564157c4a59a5545a512d938f4d36933866b20366899548450210d7a342f0a8ac28787ca1e27070a4182f0552123703da0e29010ec8f8e468b2565aacfe1fa48960f05bbcaea3537fabe252915c9a45253680471d0e6523174e583955650f93163958d362839078e1827054c412b84160fd836e0c6824a025aa2278ae0eafb7dad53d344ecf3b11abf3ad0ea84b29894a53a80f49e3a44e8c5d22be8237200e64697ce5c396b2546915143c510c1142c6891a1f3861ec163850c412fa3d52ea5b816d5ab47aca8afd2b54aa104a69a949c9f6a54a8c4f22b097411090052d1388db2074786618f461516144850f9430920b242bd0a14824904654a07ebdd45a6fbda29541694d752bd485a515d357461a9044a40168cb72ea4b4f283c8cf22a478861a7c62f0c2c82cf0a96821f07bd5705ce933b80984b62909d4e561645196c
def c_m9_3 : Nat := 0x7f76b6194b553a4900c5768315849d4d23d10d46169b596d5c6a4b139204e463514821d6c61b166c49b0f1383ad0e3432d02b404d00b4004e4701d88759255cf4b4d20b462d1593a9ca271ea4747121c431e88652105831605812c0075241e1773adb4b6cad8a425b2d657572093974d5d2eb4b1591482435d01738acc9728dca0b275c7482101083c960e90809701108025647825ce97325b2d6bf16eb6292b90ca32a72297fa589c947a4a68bba292c89b894c9528b4a17254e8ec2c4891a2021078d4103d03920c2702b202f8034907ef7e6dd5b5ced48b18ec59b096b3d94d604a571b93554bd5225646909146e4344e95521131a4ab90263a3b080dc1e4b075a13384160c881094022123f7eda293096c0aaccf4b2aab8f4a75a5cf494aa4be8d45228f4875a1aa75a9816555928cc4058e964203d0793c1d29042a0558113c02292942643c26e05137f2d73b18ec59b10dcb0932be6aee3268e947b24668d6a2b8c802b1c55c686975a553d13324a68f114397b0d0f42d98b3224c8812c1d9f041d40c3d0172026804dca88ae2d83e92e5fb752da2f33eec2272d96cb04ab6eaa632722923523e28aba162848a01271b9b126a4955144e8903e3f48c5230630b1ac1d45066208f811200ba3952dced45987639d85ad2aa8a9d2a722943a49a8fc52d0e54260327129a8a559920a4058d0a2c2875e1b286b2182820e06c814aaac3f9afa8be56e5ab722da9b516d0db332c23b022b6272b6aab8a816923b23e28c6a28847141155844a592122c4d081a1da83214b042280d547d7979855b6b72b922a471453014ab4a9ece63b14884321106d2e4907d919f2c67ba19ea6278919cd572919c59707dae4268356d5554f940d489191ca6453501138c4b172aa387c7e1e4c486210c43a8e0d378219061381482033880a62001a91f24279ddccb72adae42689098575bad54c2502d25748ad20b471b914b2c2caa821f1b85856101083ab0e5c346e032080ab005d1f4b7815cb5715dbe56eb5a29552d4174e3d22d476d151421ce292acc68f123442710243a420e468b4183834e0b28172004a902783e8ef93bdceb0aaa94ca6ba80bc9423239348a7a20e842120ba7141174e5545151250393ce4888f8f41d3869640c381884057aaf0e67b956cc453094cb5652a9f49f5a57e91792396c8a5d211a80798165821154844ee936e4ac90323e6f0d16c305875a1a83041740c782d60653014aca5c374ecc3b092aa2a80a952a48a915a3928a4a02e273694c1582954a3e28f4a3428c258510c74e1a284219054807529461fbd7dc5f5b6f45afd04b3e6cc2b178555c1196c7e5ad55cf56ea92a0ce1792cf4924921f464515f40c500938a38aa8e16408411044080d102f409f01751f4467625cc972cd8b3611a9709e5acd387e4925228e4524ddb32168ab3201a87a6a161683a460a24104603240b3011694b87876b9e55aed338748150364ad949d219045610702154807d119cc666f199b516be584f25d45709e5aa79389a491192332481b91f146b6919945308ea9e301caaba253288131874590210443aba0d7432560c642e90ac4207043280c7e02a38086e011d94c85aebb238a9d4863d05d465b1581fef779dbb566ed8c4662a5978f5a6d646e5518936464d28930f4b14924f433cea7353cbe7a2e1cae5228ec8e7203c7af18118506e101483af062f8027002891ee572f7bba5629554554e70a9a4a58a923a00a71b694be52614953d981432506140c700351ba4263358a9602578b5d45699593d527492d1c424044d5544946e4a791263d28b22285880a41d9868a19e8192ab4ac0db5b60dcd06b00ab4252c96b14abdaac8aa8fca7da78949bcd1f92c4a4a1e924d43fd00d3a9c98b252487a4e182985c42162450b0e938185e03138084a002e91f5b6d6d8db601f978625d6d688e591d955b477d1862455d0df4224d572d5cabb289288852094817187c5a5a167c51f12fc407e0eb5823f00151f46a6d35b1b602997915bb5685e597d631566d54b4e5d1e5e47751b3439f90c5405aa6682317eb4562b9caab2924a3122448171e928587142c484a102283ade081a80ad012d4f15a4a04f6632d908642a0902c7d76b8e558153d8e2a20e852a00a60aa94812a92470e1a485ca04c4b6431b8b8fc660902d6c56960163accae2271258e4071c1d52b1b5d7566ab499acb9d2cd4a95227482d1553554aa3479dcea6389814571eb815204580a2012a3feadaab18ccc5ab116c25b03eb13d2ba8c975a54cc8e5a3168aa3218f48429200a475a95ca4513d100a43ab7096a20a87d61eb70756142904aa10290091c005aad0f76b75ada6b676c86ac9ab1dabb6a44d270d49bda3b68a4121b680671d5a4d6933640d8c1d42cd87b61d4107361a27050d40f27007600da902d82ab498ec04fa611a8a6ac28c3e92ef2b752da2b152b28aa8a962125528d4a2ba753980e5fa8949c5252c7b3928a1625285ce10e83084062808e8e23b752d7e415625572555969a556912a2b280b69ca55149368f3a289561e486921088326024a3ebc5c62ac75d952a371473a94a54a9ecea3d102830a01d165187d229aece681a9813555e92cce491a9213476f9144640558d48a2a4c9446223c87d7a0d6f82ece083380d36024d1e8d731a9a7b6813954ea4aed24b648b51cb646b5144e30208aa6a26b47c821634504e0d26832d0bec289a061380c4e52c1cbdde87336874f6632b902a3b1b8a29c6ab4a2880e1d8d466210c282a085520169a9c86367b208cc135b0556931d809f4c23514d46561245385e68331849a4a2210cc7a7a3a1ccdd6e36da0cf6732584b894aa5161c490838031d0d72b5ae7667d947639d7735d456c464fdd3d949129227481d1584aa08e6c49822556912240b8f66ab18bc6071612836f0d1c2f508942070420800752e1f5d2e81599caddee8eb8db2d4b9fcf2539924a3f19872a12e35fa0246b3096344870d45ca1584440075285605de833f849a4be210bd461e1d4df66ac9409543b15da0c561275348f4435185c6933980984b22908d585b05e68331849a4a2210cc787537d9ab2502550ed6c15da0c561275348f4435187e909de8e6beda1b67aa998425c6d6cf6582695b5551a93ed4e33934aa494d9235429d0842401a8e25a301d8ab1a223480d1a5463b16638406a0eec2a42081d81476047380c7647ea5e17753db44a6ba5a44a68bd7775b12958f55254e94f92938824d1292ef491991b742a0900938a4c0ca2aa48971a5c59020aa08204a044094a0747334184be5626910d46171a4ce602612c8a4235b1585707a7437998b0512510cc5e68331849a4a2210cc556931d809f4c23514d585187bfde4b78fdd956d9daa4a68559ff646d8c75f949795502d36b4c7d2d5452d0ff322c80521ad46066142883e70a5424b08ec1cb062b810b011c00b45fef0ab9da1549a2cee6f30548150d80ba94c852894805142418955e171a4ce602612c8a4235605fe933780984ae290fd465b07a7437998b0512510cc5e68331849a4a2210cc556931d809f4c23514d58518787b3a9c8df6f365a4cd6632d80ba94a25141c410c38131d9c8df1564552668a962a02c14498945070a9418752e1d9c8d2602f15c984535185c6933980984b22908d585b15c53964
def c_m9_4 : Nat := 0x2c35994c44e2491c8062fb619aca4aa490e80638389a8c65d2a13c8c6a32d83eeaf9dbe22f74bd62ec4ba32e75b99ee5f21dbeb6e15af96665553541d4c864e452462479518f251490421f9d868721046cbc1af860e0a88189c054801648b0d5e531f3f9246e018f83bd6ee4eb45ac25b026bd5add2a84729ba936a31348a5a22a84fa0ae54394163f38f10c3429093e1c586be185105b61029000a4a8cad0ff213ece4f5333aa6e53939174df2936984bd392eb6b0392a97ca6ea50e4919a40a48f41223a845920325425140a488b11523c290e723498b0a42459075041b786a241829059e40c781be00d32a20df4b76adc3b6894d7ab45ecddb32ac26b00acbad865da945a4de927a43a8f27229e88ca18e8289f6e072e9490522bc7f3c470c322cc8910c1d29060bc10280144a942d35190c64f24118826b62b02c0aaed666b298cc04f2612a9247a39002a2c35794c7cfe491b8063fe2ea6b916df5b45ac42b02ab75ab22a83529aa9aaa5ca95aa4ce8c45209348069c2a553916a3c610c4e246870e185b05b6102701ce06d815a00aaa30b4d4643193c9046209ad8ac0fb5b9fcc572a5c096fb5b4968f40acde5158855d2d5c5546540b4b952d34a65209465c9851e7c75312644090ea430d0864187054c0d100651fbf707dbf56bad95f5d9d755576d5b1506d2ff4a129207a461787fb1e1287671d5472b101c83a70d9c224a087c1b50654145e031480bb001d4c87f95fa9704dbe76915a0d63cd7494be508c8f7a30948aaa1e7ab1e24489105c3cd0e9c391825040840a8819e008a3f4b4fa2be0ae76b6cad13b41acf2b126c22d2e89cb3bac26ae3a8084949a40e8ffa30cc8b394d250393523f48f1443b9614486e101083a560c11821b0534008247dad98b652d765581094d973a508c905a389c8c5a21e82695563f9f247a515492e2068708c1ac844e10582aa08833c01745f157055a6c329909614545124820900c70713518cba5427918d465b1565815a49078ddd4d7335cb7725dbea26d3588d60119608a5017934ce4bb5288a485d196a40178e172ddc9ad245c80d1e34607212228405e0f1c83a8a0e2d8365e0d34145e02918097003e91f6d7235c0d6f9199595b356ad5a35605e5065345e4bb5288e481791d9463a8e0d28349b91e34619121d840460f1183ad0e17836d0c642190523811902e4008e52448168161acca62271248e40317db0cd6525524874031c1c4d762ae9509d47b5196c161abca63e7f248dc031beaa6e139a2be5d2d6fd5b1595ab542894d950152a7249a5924f482d19a6452a908541518e3d274c90f622b3878c618ac60b121a838b0d93834ce0c3f82d3e02af8007a5461ffd7c25be6a6ead7a55d456f9581e95062535d3a54b9892bf4a129255481d188a454508b381a8d85e351e8b492ad4a5728549c82241088111217840b0d2c304a00259458751dc856fb594760157a75b9d6d55614955a6ba5e6946a4b68ec61d106a4144e24a36108c072a928a0d246c8ad1fcc79313880e1bf862a076800eab82c0aaed5650a8ec55c2d954a44f24918806a20b4d4643193c9046209ad8ac2bc2fb619aca4aa490e8063bb95a0c25eabd34886a30f1cb57aca2af8acaed155344e46151474364f293a44ae528448a920147851a4b522a290916122840e0ee834a0c281ca034801e8fbdba8d4d5db2b6c44d2f8d4a8da6934974d21b682da07679d9d3670d9753450350ab624d883612d84760e67037600352a80ea4b822ca4b1094c24af944b76ace69fcea534ae4bbd231483d0cd41168cb923c4804a1e74637164a8e41a8bbc2b90a2427508441c820694800f4704d95b621397eb5f38967358cd44d4d3393274b9d9205431090842406cf253a14cab262c8d1229c80461e947351a14860d152f82db095c233081181cca06c410b001395592e1abc4df153454be1aa1419514250e280f45878bdc0426575885e5f1094442504d3a564d229197433d093414cf24232bcba7a283c6931890848b105c3970acc22f084c1c6e06bc14b001094816c1ead7535b8ce68a0994826033974ea532d94bb4f409344e4ced1fb436d05823eecba4e2cba88b6a18c085c4e16a0837b0b4082a9a06a08151a47af5ddd75189a3d65139755532293cb4d189048a3eace06236188ba622c2c88b1aac63d182c5dd162c38b0aa6815d002d4587abda4f68bd94f5d1594c46529d3cf4d3d1e7461d04f363cbaf243c8af1f9c79518bc5cf10742c70ad414f003d1a5563d5744e559d3db4d5d2eb4a3518542ed02b2ed4915189c49b103436b0b142bb07341ab056c0175501ead2754da28e664d95165e9e9754a58254d064ffd3334bcd22f481691db4614904fe3e9a8f46a304cbb3281a8986a22b487916189a861b10ec40f60dbc2aba06c18146a04140cf002513f99c260a2d1086c2f1ea76ba5a27661d9555eb574d531d40d48551b8c6a08e7a397525869166409e34687189c587103435156834e0a681d2ac09e28c920b8d2e73033196456118fb2ba92df2ad0aae7aaceaa2aa1ea62729569f3a7335748ad18941118ea52d149a52314785a1a5c6110c1382a9041c091005d1f7eaef95afd2dd6a0ea63a90aa0cd1d23904a31682396a8d452900a3c48d0a3198460a16385520d3828e098415490751a9be426badaa4a68ed5442542c94caa52159405e4d249205e4636904be3844b44a236c8a6a206c790e1a158625e1810830da0b1082ac607d41a4a04d411b02c54f07addd536f95a2f655d7a9541494d352ed189e455509941179005232dcbaf2d94b57234c785a18dc58510943d50c2982c70a928284a095c21955a1bf3689899cd651c9885606d55a6ceed3974d1592f3485d189e431b90472406cfa7638dc0846c25174e45210f08c313d080941833054c414d8349c095823205805d529465b158590586b329889c4923900c7e7636990b45324104d6c1e256a9558951151094314eb74a8d4270912c9238900c031d8527165c0ae6aad88525ef5669257ad58f65565445a4e9493894ba892dd44378eaf38118ca462ba4986a251188191c4f86b5189c606a0e4682c90924227203a40af021e8004e52e1fe770119abd5be56935922959224d7d1d346109113643469008a2d24ae528d49eb265470e212d440b20fbc3c4e0e5683490a288249608f421f0011956946161acca62271248e4031f8f7d7dda5701dab562957f75a555c555149345648259144a43238d0422bd4124c991da38270b6e204870b4173858bc149846184a025c057001791fed7e15e07755dc156fa5a07652d8bf5d3d69957fd5d5567d41d4d10921947350d540128d092b918a05e266c7a561c6c4190eb4387609138155026401b5681c0966f929b64a5a129664a579295c4a4d4d20ba464d144a441290d32b928a04a27928984a102583e960f4c386e0c4c213064c086e014c0135205b144161acca62271248e4031b6466c75abd657d8915a1d5e74d1092f74a25205a467d104243228f453a74e16827194e576930bc3cd8e1e2a901883f30e16822460254005656c5285d6d33d90974821504c727035988b8552711cd46169a8c863279208c4135b158175a1cf6166b2e88c2b1e2f773daaf653d74f5632945d501593cf4abd10ca431590af421c905d3ef485d1c3286a561815838ca0a15824f089c820f06f402f46a9f99db5fa5591a55119489511694294d6d2fb4a919112a434a90a940168a3b211f8715e1a1f85090e5782d3094c228e0823819305240e46006d5707276caced0e832b883a10a70ad53ca359a470e1028074807ad5b676a9d95b5d55595515534b4c9d30b4b9d11b431290bb422cfb52f14a05262c8591c546a520e7c2252082c1af062c155002d4c9461fbf1ab562c83af8acb4d15d3d9a2d21b6853a04a7d29e6d07322c98d202c6bd1510840708f4210e23030a0a821404500c031e276779dd5f6aa09a135f11968757e5559527d4194f7d37f4d1d921f463514d43350a740b4fb93cb4d05e32b4988e20347b91aa6850d107c226a0617814d043408520134019478dde1d84b56aca9b14abf8afaebada3d4b9a2d24168c8a2b0d942a5017344cca72ec4b3512933a35961c511101083930bc42b124847a0ec811a009aad2883c4aea4b562ca5b237dbdd1253ad4de69686a9eaf3654976b95a6931a3c28b4a202870a152849a11283e1b008a3c4aee2bb4aea9b816db9b5504c87ae9eac2a88849d2f268ac97ba2ba863d194ac5ae95ca509932640e8b4ac2a2880a1c370488411b841e0d2831e0ae809e007a9628cb60bada67b212e9042a098ff2bd4ed5e8159515d1c94d3501293c5e4ee3b19842520ae8029f4a703964e455910e3868d5e30270b8ac2c9047161429044e0d3828bc0728031d5ced2602fd5a984535b07ac29baf68c099856016974d2563d54f4f3693b94722911f42ad047a402cfaf382f8cb92caca88a222088466173b84af0b2c28b081981882055991c85a6033976b5d3e96e62581693f34f4a93a54c9892e4a49dd1db44250c4a412d005a3e94e053294c042222f88491edc797189d85cae101283af0b1882970826818b6054880e552e173a4cee02612d8a4275b15c519585914e
def c_m16_r1 : Nat := 0x1e04a7625cad6c35a17665d8c465fdd7b95bdd684259755e4655555354e4d3494a1c9148a431d04938a4e1f37a4d492d7488821a998697184c5e9171c5a8a147c306e04178008247a75de975129b4be663588ba5fed6a525975609e572d564a542594b54f5d39d4b6d1588252012470291a0a65e9732502f13ba4435100c43f68d48c345b0bd2c2da8b13c2a28722183d028fc002d2b2070b4572893496462018f4f676381b2d567b0d9911e070b4572893496462018f4f676381b2d567b0d9909b070b4572893496462018f6fa7bfdbdaec70f83b2d86af539ece61f0b9903d7dbd8e06c7539cc25c2d150a44d259148661b0241d2d958a04c2511c8263c3d7e8f3f7395c6e26d35facd1e631d82c06640e8f2f238bacd0e330375b6d62813194c720986c1d2d958a04c2511c8263c3d1dce26db5d9ac1664074b6562813094472098f2f577b8db4d666301990aa0f5f572b81bad2e6b2174b5d7aa93b9243a098fef0f7ba9b1d763b097fb052a813097c6a21ad83f36f2273bb6ea6b836dc3535b6d26b289cb8dad89cae6aab6a4da59a92da389c84351d5a74351b0d4696971a58d9016c3168c0d42d68a0d41cd86104042723d36eb253a0ae09b792ca9b222c49b026b85ac1aac7a8929a4a60e906a30e824a00e7e69d226ca979e58aa34914078e9a3088bca288894841c8d3c19f021391f8b7a35d0f7325bc96e1d95c89b192c43ac36af252b0aa49a692907a3a68c2a1268099f9a7489b226b2984845e7962a8d244c804e1d346111454391a7831e047ab0238ba0783c3d1d0e46d35994c65d6db58a04c6531c8261b420b70e2eb69b2564a8482298fefd793c1d4e873b95bedd6934194c863b157c2990a502920a382880a142830aa9c3e399bec55f2913a876450fb4be8ef8cbc0acef273b1ae42b8bedafb3b6c6db10dcbebaf3eb28aa1aa65a488c9027229e88231cb26628fce3d230d4ec2f38b4dc292889e2123081e1c6851040e86fc193051c81046001391d8b6d757e4e5ed578b5bad6ab54554e6252f53dd4a752154555115415501d3e54f4b3c2ccd53274b4b281389dd255488b1d2c704e162c455107431d0a7418b00555807c753619cb25225900c7c78badc0df6a3218abe5cacd648d4521d0cc7778b3d92ae5425920cf01f5e2ea73378552952590c5622f968a85126a516482305064034a9ac8f0767334984b45224100c6a73b79a6a852a7122de64d86d70b7da6ae5127120c71f50acede6a34f9eb3d40a4a9c4b2471ad9a1f1dad3612d14a9b4530d8121fdfaeb74b7dbacb64ac960a65224920864234a07c7336184be5226900c76f83a9ccd4e932188b4d92a14896c82290cdf21b1c0de692a1489a4b30d87d77badc4df653258eb0542994a9246a1100c7776b85c0df64b218ab8572a94e9047a1904d460f964a8522692c8c4031edeeed70b79a4c86233216a1f5f7a109c69703dbc5a6b559442611d7df5d1195a7539d4cf523524d4819914d424cfc93b5d5e6ad9a5264f972a8422464805a1ccc619176459273893220386b60e29031a006a3fb6f62bd36eabb8d2e12b826dc4b50b4c0fafb6b34ac0aaf2ab2ea49a68b492da3be8849f927d99f1e6b29936602917a650d928a43a98e523228bae257882618b843e0cb8108cabc1e0d8e06f34950a44d25986d080fa5bc96eefb822d66b43ece2b126bcead1aa8ca78a9c9a28e883a1a2843a0967859c8a70f9b0e64897165a89388c4838eae22c88261c8853e086800e8fa2be26ee3b69ad29b38ec63af9abd4af0ab05aa9aa74a952a22a7328f491d10b405cf4b3744c852c540e4c7912a3a38de2346895220c87b214282b2abc38badb2c35c289208a63ebdddae76f3519cc45f2d15ca44ea5d1a8764547838b99bcc95c2bd2e8063e3c1d4e66cb519cc35c2d15ca24ea4114876f926c3e3dfe3eb6f357a7c9596b950a5c86311487e363a99ec95aecf2d90e680fae06f30d72a44d21d86c090fc2be3c1d8eb15a0566708ab0d51d3c5481d1588c259125ead14a94ea4500a3e9c49241188a1c1d0c3a3e0ae22b58ed4e77338455f1d559aca6431c54461b09703992b8528528a4438e8a20287a31148843a190a2aaf2303e8ae4f0753a1ce2af8aa4d0653218a29f0a64b0552a14828e0a2490452210c2aa72ecba2a8393c1d4e86e34194c6592c154a84f249108463f3c9d0e46934194c85e2c154a64924114886a20fce46eb1d78a64fa159143eba05626e8aa8d2952d8a2992b54e28fa6a51548a39148063fbd9cee36eb4596ca5cac158a84f2490a846af0fefe74b8dba2ae0a952a530574b053a993093944d0a2820a8eae96df5dadcd6530560ac4f64f248f442119691e078b0552993c92442118fef374b95b8d0653199909b0cae36bb4558aa4f2618fef3f4ba1bad6e6b2d63b055299299247a11bcc3f7cbd0e46e74394c65e2c158a04f2491c8261b0243f3d5d0e36bf458ec1d8ac34ea6cc2511c8263afcfd2e26eb598fc1ddac14ca04a2491e846730e8e4687036da6c920986c383b9bcc05b2a1308663fb6f2dba36e4db80d4dedb4b6d0db136bedaeb6b83525b6943523b68cda2367835190d46035151344cd8eb632d8a3624d87b60cd82b608350136b1c3f391a0ca5e29924886a20f8e66932160aa4f2119b43abc1deea6e3638cc2daec15faa4e2610c8263f0e4f42d371acae4159804257c559b5215944550153314c25295491d20524724fc53e108f153b5d6261898124e4931a4825100943048b8e2c210909c204868a1823040dc082aa20783c3d194c65e2c11c8261b4203fb95a3cbd86ab3c8463a3cde4e915a1cae46e35e5516871d8dc05b0a61aa534e409e4a2487081411b28bb0fa4b3e094ee353b4ace8f29b9a04a656591563249888e5d257086577d4174d5d2c5a4a1c918b407cf5331198b5d1f746f71a1e851f139684a9121c8437101683a760ac4210a85024f408d814b4016803151a0ce652d964ac5435803c582a94c9e4922108c7f7cbd1e4ee74395c6dc6d35da2cd65b1980cc88f07f95f9e6f295bc56e748eca2b10aba4ab344b4b1d1c5465e166cb034a85261478512943a50e4412083810a8fcf26531958a04c2519e0383add02b3b91bad66ab3592c2592b1542932813c924823c50463f0afa2b93a87621d85be2ac335982a5b1c74360ae073014b154a7532914028f0a248a440a0c851c1055645d87e269a55681d9904e621397c4e5d55604e5755544e5213934764c1392c4e4a1391c764213904764054f04e381d8c95303a8b952d54a8c22713898c224548151e1383c4e08138155041d8084e5604a9625d1545b92e
def c_m16_r2 : Nat := 0x69b2d22892d90c32018a9d2e23092d90c32018edf4f97c3cce4713813d9ccd6631c8c45221970297438cc45b6d344a062a7438cc24b64b088063b7d1cc2ad3639029a6cb49a04e66b1c8ae5c0f8f61db1cd2b3368756a550952a540b4eb531952a2708f40e00a6d39a0e653980e506920a4448e1a2168712188a4321090063b799a5c25a69121806395ee1eb50ec0aaf4eb93ab7aa93a80e9c7a54e8caa21e8179d4e687995e613913a3038b5e29a891e187845e0c7822a053a60278b20ec2b60ad4e01d7255a9d68756254254c352b8039d2d9582950a4ca04d162d38b12212864a18283600b45eec753a8d2e833990c66270b84b85a0a64ae5268b44984b23900d9e16badce61263298c40316bb0d6ea33b98c2e02d365a45125b218640319bc1d4e96d164864031ebd7a2ddab742d627656f550624ead38764cad2b5465509d40988d04e2eacb8b2c138a15267492b229388151c13869d182c595127443d02ac00b5f04da1c59034d96914496c861900c76f8799c0d46931385cc84b91816badce61263298c4031f157a3dcef6a3da4564958795fad7ab5d95625573d5054ebd14f423d0053e3cf0f36d4b85282c93523bc76b1abc62b171448b0c9422f06140194772dd51726dc07655d8115e5d7042576d52753dd4b7519d38b4b5d257485d151449090ab405cd042326c9472210870b1a2c5db1695848b109083970c2c28b06108147049c071001b96e92e153a5c46125b21864031c3cce2f0379b9d8e72cb48a25067b389ac632e070f034380b2d124b04c34592934596c861900c76f8799c0d4e971184cc8831641bfb6d17998560457ff5d656315745571542d4a52523d42b50453ef4e1d2994255004a3e7cdab34178ca5230acc11282c99f24bc89516ac4b110bc304a0a4420f0644085001191d9e0c4612934596c873c14e17ba5c86226b2d8c4031dfc2dfec3519dc9616d3449694430c8015165adcfe02612f8ec0b3596c0d164a4d165b21864031dbe1e670351a4c4e17321361abccd8ea2a1499a4b71dfc2dee9f4990c5626cb489c4b64315864036f92e4621c5785ee9721889acb63100c34d96914496c861900c5ced75ba1ce6431184cc85b05cec75ba5ce6531180bedd6d361ac5429944c54e871984b6d969140dbe4d92a17ba5c86226b2d8c40315ba5c4602d361a65131f3c8daea74398c8612e36db2d72a9409ec332f96c1c0566158055aed0eb16aa52a46a8529c2a51691c8150a9421d00b3a9ce0b3414ca73224c272a9ca8728248ad20347051094405062517bb1ce6425b2186403151a4c4e1673358c45323a0c153a5c46125b21864031dbe1e67037bb1ce642d365a451273358c4532e12a1dbc1deed74999c8e22f170b4d72a945904331c1ccd86a4a90c4612c9489a4b4a14864036e94e1c0761257655ab562d58255e5551553a75a926a18a52a905a3d6872a12a814a0227d29d667049b4a692996a645985e543942a48591e8af22348151a48640b00a400545f6a73b8a9c4be370cc8a061365d0722dc2b66bd9055e157355a655b950153b54c152ab483d125425502534acc8b269490f18ac5af14644ab105420b063c12f023c03944616bb1d4e972990c4612cb61a25025b21864031a9ccce612a1488c4031c1cdde6cb53a52a7f3988c2e12cb489ccde5b219046a330c80151f0b7675c45665584f5ef562556bd526253d54a464e9538b4cd5245483d1b946551246431509934918ca7e30bcaab241188ab223c82f205468f173c5a5162c4251011834f063c007e45e6e31988ba5c28940d620d365a45125b21864031dbe1e670353a5c46133224e8622415ba9c2602cb61a65231520c173b5cc6525b218640317bb1d4e973990c4612d365a45125b21864036786d7d98f5ea56af5a3d63f52fd485a50dd3ef4f5d3894d5d2af4725146a443d0af4024eb736bcd1f32dcc3f2e3ca09247c8af227c8091c7c5a4a1092830f065c017470119b4666c6d76b1d87559a97a976a121282e9e9a7129bcd2d227474d147244350913e2ceb53624d2f329b8c372e24a8f241a888761acb7e2c27062e14883520c801d4a854e97118496c861900c76f8799c0deec73990b4d9691449ccd63114cb855124539269516092836d86994094c961104c72f9393c8daed34a550953398c61510536db283409ecf25a5149423108214005472f8799c8d6e871980b6da6894094c961104d6c171b4d66833194c6602793094492391084413189c0d2e86a9509acc717bb9d7e973590c66227f3596ca63918854032285aeb731809ec962108d6c189c0d2e86a9509acc71a9d0daec6894092c875b072f738bc4daeb7598cb0d62834098ca65108c7472369add0e6300536532612992c720855ba8307ef134398b6d526308c74f97a0564157255aeb74254a630a80bc582b14ca0147b3c94c94a248e140855b44b87571f5f82bc5567b10c73f43718fbad0a551dcd6061364c873f2b5f82b2d225b00c74b5c8562356e758155a556154a750a53454c65f207469d1894424c251f9c7a51c146e5169c4ab12484e208fac30b0842120480c01e8f2abb3ae931384adc5b512c9ab21ac43f2f72badc154a4a509c940464d5d18964435004e2a50123f210d5043458caa30a8b4f42988948c1c5868cc15d840bc0d782a1092024400956a17fbddbeb74a54d64b21882a02c2526146b2d9494310428035819616badcc6027b25884235b07af9789c0dce974254a6431980b2d86a1409acc653258e410a00c72f8791c4d6e870980b6d86894092c861104d6c1d1c5dce874194c6e32db4098ca64b1c844131a1c8cc602a94c8e4131d9e9e6f22492182c0315ba8c6626cb60a250758074763599cb25524110c7e7337188b85026904d645d036d86994094c961104c74f9791c4d6e871980cc893a248620c4d9260db61a65025325844131d3e5e47135ba1c66033206e71773a0ac5067b24c7272369ad2a531980b0532612928421104dba1eb57855c84e70939bd56d559d5651d98b560556955055344e4c55195369387b51ad46351654524e129d84350a541b5041d8084e00551e196e2590b5bad6a95a2563356c54a8650929406e4d1c930947f51c5e463d148a40f4ea463a14da6a34158ca5e30938b17263c939245c887e214c8131e918533129c399042408425601b9c5dce82b1419ec931c9c8da6b4a94c6602c14c984a4a10844136e9544992415ba1c66025325844131d3e5e471373b5cc652db61a65027b318e4432e036d86994094c961104c74f9791c4d6e871980cc81eb97a55ca6270e5c156e2db5d6c2d9eb672d948a622d6af5095344e4c2d18b4074f193aacd8461e546b918ac5b514544a6210e43a50e5421904941062021a91cbf65756a4e58ec35ab52929484e50f53e74f668dc993a50a8bca28d4886a15e7849d7a6dc9b0ac65b0948b04a2a3c9af243c88b2114804a1e1c62714544b70e3c10d027d58036d86994094c961104c74f9791c4d6e871980cc8551264917453a549296e
def c_m16_r5 : Nat := 0x2fb61a8d3673258ac24e2692c90462290c8063b4aecf4788ace3b1384555154e55368b1d8a2a10e7d29a0a66b1540a4ea414893728b251202868a0e82400a8e5ed6ff016fa84d6158f82bbfb45629d8055f957ba53a80e9c2a431588bedeae350a794914438d4a2c28a8a21387e3050a4031f46a7b939e2576ddb1f6797988ce611c97f35e979547253cd48be509393fb4d1192846454d104e38208d46a27208906a22a6880561d4c6b3169a85092129440d60f143a50a918217062280135745106d70b7fa7bed963100c7d78b258aaed166b2dcf01dfc2d3e2acb4896c031ee577f6b9dc2dfeab4d922a2afb68b2540a489a945b1886403259628f07ffc8ef06b3ceca2b216c52b112c22b012af2ab8eac2aa9aa82a81e9a6a5f2a73f9cfad3d53164a3920e45591124028bd22c28952245881e1f8d242ab4448a077f0b4f8ab2d225b00c77f0b4f8ab2d225b00c7bf6b7f92bed426b18e10259128c85c6db5da0cd65319829e4c251248e4421104c7515ce57378b9dca2b10ead2ab351a22a38e84c114ee5365a2c052d149d44a0147a514144d2288141d0828131efe5ec7236fa1cf62af76da85127f2d8940b1f257c1a9e1177959ce4a72c5b5d69459b5664594764558d562d58875bb54114d1d04d405cf55301480b1e9386a561814544e12d448710dc3e4e0d1c297081414d04138084200751e1d2db955c5546772b8a2a0af56db2d80a50a79488515423580797b4ae54b60ad04b2b7e5552545a12a7ca9acb952854514de936d90a5a49629b409aca0e252880e1d2854e108214018f1f7f6b89bddae230178b85368b3f90c5215ac8ba4a83ffefafbc0a4ef253aaee53f369ed02133a6ca9b3116bf2b2eb2b7392d0f4ae2aac84aa252809c9a3f254fc943a29282392016c783f1c266d5b1b16652916325059322c447900a43d98d4cc2968a0fc2561086a20210412085f012e4a9c39f95afc15b681258463ffafd7bddef5ebc0eeaab9dee43b89edf7b688cd2eb39ec87b108cc03ae8eb77abba9aaa0ba7a79b8e60e961e4e3931e4078f4dc35e8b1e2a3895e24e86aa1031020ac047802a8ff8bc084eadb4894ca3b192bf292dd5caf5abaead6aa340b4d1c93114ae43e8e2522a6845a08ac7d251eb675331b6e682b18084585957a50d93964c2712a64433100a3048909c10a820d4ac03fe7cfa4ba16ce6293966e02b48a4d029328fcc825319eb7492d4ccb02129094a22a69a49737230dc824a018c78451d58c70d9b15c652990945849130ec484900dc3f330d4842837096e202506b6105f030940ab82084046d2ba12d1e0ff7bf4ef82bdcaf53b3cacaab216c5bb08eaf8aa8ea57a916a06a7de956a4127a69c264f49316483912640a8b8e2c58a9e282894a20c86b2154843112281fff2f3f4b6f9acbe0aeb6db05024b10844171cfd2e571f6fafd160aeb58aad027b3092c434605bed75fadcd66305809fcc251278ec4a1505c7d15ea9784ddf57395ca4a6f909b456915a04a67958a762257ed5d156a95a5d5e56553d3eb4d7d1e5453502563ab4e1936938cb12c6ca09201e86b519345b2998a09c21687561c2f061e14281da044800a8f2f8797bfc02aff5faacd150575b7daab558a54d6612888416018ff4bd56f06ba8ee74b77a07629d8075a6be69f8a6928c3a1128039dce7539bd26d59b1e5c495280b1abc65252876389082410f02ac018fd2bd5af02ba8ed03b2b8e7629d81b44abdaadcfbd3494214ea737db566c497eb892d1c845204f4a3528c0e25487625083816085002d490841ffeaeff2b6fafcd60ae165a85166b2d8c4031ebf2e971f6fafcd642df68aed226b2d85403330787bfcbdfed72b7fb5d56430b80ba94db58a0147b2f92c6a2108d6c5907a15e1eb3ba8ee74b94edfef7692d24b438a760957fb42abd6aa4a9529a7a28e854a04a7579b5a613961a54590163d38d522d94b44a50e343070834118249e26ca70fff979fa5b7cd65f0575b6d828125884220b8e7e972b8fb7d7e8b0575ac556813d9849621a303fd7cf5cbbf2e7cb811cd2cb291cba5f2bcbca4472811c9a472551c94472411c8f2f2291c80c9e0bc6d5f194bc612f160bc55c94323dc8f17c255f0932212f054bc14c8417c0c2f0228c042f239f95afc15b681258463fff5cfe56bf4f9ac9596c155a84f66b088063fc84f73b95ae07b4aed03b2884c53b0884b78ad6ab04a9c8ca423288ea06a5d294232152802f1e9e6f39b6a68b2d4ba92d1cb0d28549b1261187a461c1485ed149184ad0d5420d06bc147041793307f95dfe72b6baa569158055feeb6a557e80a9ac79d157d29e2ca52a149b4c2920a3d9894525101420904632b81afd2d6aa13f9aeda0f5f7f9fb5d2e06ff75b5c7e2b017dbc5d69b48a04f64a5081411ad8a30ff253e92f5f0cdc136fad94b60ad8115d1d62b583d5ef506692955a456909a3c848a29fef093bdd5e74a9b7a6a29a0a58995124d3928e42a01c7b318a44b50e9c215047409d47fbdeb17a2dd5b6acda9367a5951606fcaba6ac4aaf4a966a43a8169a232571e742bd08b3f9cf073bdd4e6d9987a5d2963a4d4928e42a03c7bd18a450712d4231085411302355a83c841325392e1fbcad7e62db5a9fc23229128c96e
def c_m16_r17 : Nat := 0x3efefc2e06ff7b8ac35fefb48a24e66b028063dfebdae16ff4f8ac45f6cb4aa44de6b18806930fbe16ff0d7da24e6018fbe16c7117da24de1d8f7e76cf1571a44d619bac930f7e76f70971a44ee059ac33b99cae470b81bfdeedf6bb3d8d329146a214813d9dce4a3598e33b99c6e270b81bfdeeef73b3d8d3295482912813d9ccde6a518eaa0643cf9dbbc35d6913d8063ef9db3c35f691358063df95bfc15c69939826440f7e16ff1571a24e619ad8c426d030fffef2b8dbbdbe0b0179bad0a813f9ec22098fff9f2b91b7dae3b0577bad32813d98c2a11a4c3ff95b3c35e699358063ffeff3e571b85bbc75e6993d9acc611048063c781bdc65d68939846602d83e7efcee06ef6b8cc15e6eb4ca04e66b0c8063ffe7cae34f66308826cf28c3ff95b3c35e699358062ff6bafd6e9f4b9a2a40a88c15d6e344a04fe7b399ac3215088063ff95bddced4ab1c6623098029e6eb71a6512813d97c963510846ee2d83ecaf53bc79c565158855f957a55ba563a5c81d1054125017dbc9cea5261490520147b399acc52253842185022400747d9398c4e5f9397a4e5d139729a5b9396a4e579395a4e4d13930ea47939149a44139004e3ea68e24e26138909a1f938744e1a9385a9a15138504e0f9383a4e07938144e04138089a48a1e7c6dfe2aeb409cc335b1465807af337380b8d227b04cda1d5e8e37136fb5cde66f160aa5327b2588c271cde4e572377b9cbe56e96cac50263298ec175d8321ffcad9e1af34c9ac031ffc6d9e2af3409ac331efc2dde3ae3449ec237696c1f3f7e770377b5c660af375a65027335864031fff3e571a7b3184413679461ffcad9e1af34c9ac031e7c6dde3aeb409ec231efcadfe0ae34c9cc132216c1e7c6dfeef6f8ec560afb79bad32914098c131ffced9e0ae3409ec3330079f1b7f8abad02730cd6c519601ebccdce02e3489ec13369368196e
def c_m16_m_0 : Nat := 0xadd5e3f133d9dc7e338deec733957ebc5b2d589ecde33133d9c4be559e03f3b1adc4db2913d8ce860d8e666b1d7eb54f2518dee6728a9fce663137ebc14d93b974b655b802b7518cc4cf6711c8ce862883739d9cc75e2d538956378ad8e615959fc6de2d53c9dce25d2a94ed60b6d167f173393c6a1d8deec733953e9c4b255bd0930deec733957ebc5b2d589dcde33153e9c4be539e036b919bc4dfad93f96e38aade7b626cc8b2a2b77ac8a9f2a6ee989a3ce8a23224e7e69f5e7839ce26e29b2a6a2988a5fa74f263a48e2672e21099e1f2879e0a7ad624ca3204ba0add5e3f133d9dc7e338d8e667b157eb54e2598dee56731178b64ea5d9803ba2e88b762dc3336e2cadb108cb88a7e29e4a7229b4a652988a3b68dda3368a2b1faa78471b09c6a2f0f923da8ecdc2ff8a49c2848548c098a363959bc4df2dd3f96e742dc373b18ec55bad53c9c637bb58cc45b2d13e9d6600f6eff6fb1a7c762b137ebc5dab52f94c9e178e6db796dc5b62acc5b296b62ace2a64a7ce9e8a6da8eaa2aa6c69aba62e93a63f9ecf123b58e263788c8a22487ee1b4868eb70930eeeb75edc3936decceb28e4c4eae3a9f2b270e4997a63a8eea37a8a391f8ac78651b3a6a390f5e3b490bde2e2b0b7a292b0a1e15e827a8d8e566f137cb74fe5b9d029b458ec54da651e8d637b99ca2a70a98c55faf05364e25c5156e024ca22043e1ee6eb77adbeb61ecc253293cae332a2e9eba709498ea3928c25228ac897a03a7e331e0cc6c331a8945c2516923fb8fae3b250e0cc3378bfa2d48a6e22787fa197855e047abb2e8b10f8ee6bb156ea54e2398dc2b60abeddee3559f3a2ca892a22dc535147f3c9d94732d38621f0c2a373999fc7de2d13b95e37bb1add5e3b1b8bc45bad13e9ecee711d8de3716d8ab3144ca332f96a9aa7d5c9c3a6b699da39689291f8f47c59e0f46af8eccc2f38b51c2c88ab629d871619583d6b103f3f1d8e66e0aadd6670a99c45f2d14ca44f659282872310c84e860df5b72edb5b6104cc7732884c4baf8acaa5aa4dc9f8b270ac9b5a38848b4b2215c7e411f0ac78411a9846858eddc384b0bcdc2d370b15c1cb86d6182103ee00ba36b9599c4dfadd3d96e6c0b6d3e6b17379346e158b3d167f1d3291c7a1fb1c932043b96da5b60acc7b2969e2a7569c5a29e8959faa7c29e166a59a0a3a28e562e78b56185aa33b0a20dc2b63959fcd6671d78b714d53c96cae518dee56631978b64fa5598032b89b62a6f318dc05e2ed3f994aa53042ab20fee56e31978a64fa15a5cb70dcec63f176cb44fe778dced760acc4b29abd2aa8a9fcf253854d1533892a20a7e49e126c39aab851d9470917cb9a2d28a614546c73b358cbf5a2792acf21fddce515539fcce36f05375327f2d95c6f5b9441b5cacce26fd6e9ecb73606e73b3f8dbc5aa7729c7f6dbdb6c1a999b652697bb5ded526a4fed386a4ded33b4c6d1db44ecf06a37268d5b2e1a87e6a1cec71b16b3857b066c146a5e81fdccdc62af14a9f4334b96c171a9cce22792d8ec334306f773b5d8b75b2d568c4fe671d889e4ea5b2bcf01b9826c2b99c82654097b75ddd5e56552b93f74e2b91773c4b8dd5635358b8561ddc705617208537145c3d70c208185644fe6f1b899e4e25d2acf05106d73b6da2af52a6526c59e9f358e9bc8e3d0ade84987f25f8f7c259c4665357b35ddd44b4a95227479d1b5451513b3facfc73d9cf253c54985256c7eb1f1c78b1dac71713144470e94385064c14d022d4b86c7337daace6631d8abf5aa7f3b96ca6310cc6f72b71acce6631d8abc5b27f3b96ca63d0ad6e589021fc97e6df19712dbef6dbd947564555151153ff4e1d3654d352a948a51b1459514544ecf0f37188d1d2e510a4038f323898b4a26787561b2503da0c582a6092810aa44bb2e8af0eabb7284d83b3395cca8b2f58cad3a758c9cba6da983a3ee8c9a29a8969e9446c3b162e4c98eee438b8b9a2da70a8e2973070e0a6825148d8e76671f7eb44fe5391c370ada4b33945646ef5a74e153654c628e8929f0e6e49aab14a9ea47738974b658515943d1ac6f7233f89bc5ba732fc8e1fdccdc62af14a9f4334b96c1f1dcd4632d14c9c4731d9c8d6e26f9589ec675b10c1b9dae77227d38964ab1d456f773b456c159dcce5153054514f8537147f3d9d945f2e28b65250f156b07f7e399ca9ecee1f09d2e1b9d8e772af978b75ab1ede2ee76bb1ce2b2b3998c762a7f3d9dce2672f964ae53278f42b7c1261b9d8e772af978b75ab1d45e6e1797eb5e155ef569093ee64edd38f4d9c93294c4d19744ae908f3da4dc8a3424be92f3cb07a203c7ef1db0870b16b58544a149e838b5f017bbbc7e26fd78a652b4b8652d7655bd56c5569556555154ef4fbd3d94cd530b47ad1d944e4f8f3d94f453c2cee53b2cd593364b0f272c715172c54b0dac15547b77f6e559a55e5531d3e94e9536947e2928949f8a7849dce6e4998a62497ab69261494913c3b7c926581021dc6a75409b9b661a97c6a5e1a975b5c4d93ece4e9a936ce4c9a919b451a912ce3e338f0ce376cb1b1dec5d3616ec54ce146c3e6a0f6c386a0dec1e6a06c08166a049a94887c1dd4d6e3a99cea654397f1a5eed73b571d95ad566d53b539a938f64c2092bb4493909b3fecfdb3decdc8e2e6cb142221c805a1dcd870761b9c67516b6857b153452aa116c1d5065414ce041d1b5d8e7732fd7cb55a313f9bc6e267938974ab7c07e7e0aec2b70ed8e71d985541d3eb4ee631a744acf873c1cd473424b13b58e0a2d38b23870cc30a09d0c1b5d8e7732fd7cb55a313f9bc6e267938974ab7c07c738aca2af73f8dc494fd7cbc4f27651c4b21f0ad2e1b5d8e7732fd7cb55a313f9bc6e267938974ab7c1264087c409be6e6d9b99c4a662e9944a5ecd54ba531b93c4a4e499309645499086e3f298f933c2cdc96351b8d0de2f178b0b1dae870de1b9b85eb16258525e0d9282a6e07a08186e04f55886e7639dcabe5e2dd6ac785dd576fadb8566dad386e4d95934424cdd317479b91ab44dd097371b8d4b2c5c8171e9b878b1dac70b1adc5c6e151585256141097c07c77394556e73338cbc5b8a5c9ece25109d0c1b9c8cf62af56e9c4b31fdeaee1db05656b3378fc515136e49a8a5828f67851c141d8deed673316cb44ba5598033b959ccc5f2f12e956a23803a8adc21339aca8b20ab73adaaa2cfed3854dc534d47ad13b3c6ce47375cd4b2dcf923898cd62d98ab626686ce0ea82a12546c72b318abe5ba792ecac4987c3dd476fd5b956dd55c4a55154554e11934b4c451f5462d145421d047401cdc52356cb07211c7b11dac70719d45af15ac54714e43eb0eec36b08bc14756240879770acadb66f2b80bc5b8a40994a64f04d641fdcadc632f14c9f42b4b96e489761ddcadc672f15c9742b5d16a
def c_m16_m_1 : Nat := 0x7776379add5e3b1588be52a7f39974723518c7776b519cb45725d1ac6d4d99c4e663a97f55e3a95b5559393c764755147644438fc4e3e3a8d04e25268904e1fd47751cd4713617d45d360e54344e07551ddcadc672f15c9742b5d12e5a87776b519cb45725d1ac77119b8466d3399c466622994ce60119788a5691956464fbc9366a499191aae44ab910ce3f118f9123c228dc8a35228a4461e1a876461c5e85d7a154c38460a118148a47fb5f7f9f735b27661d8135e1d70d531d3874735155449d117ebe3cf13331c9c725347f31db45c70a9c22d07c352093ab125c910d8e7673157eb44ea599e43b8adc2b68ed8e7730eb14ab4a9f5a7315893a2127d29f0a7b298124828e670b17cb9e1c4828a8eeeb689cd8eb3aaca272f2ab85ab96ab5a70ec98aa3aa8a4522568859f89c7c271e166ea9a09c4e58fc9c3be8e562e270b49c295868c40e58256ac43639d9cc55fad13a966790dce66e3519c2a28a78b44e0a2e287219a183b8ee22b70eda2b612bcdb954e54f95385471d14d3f1cf768399925fa4147d3b9c9c5c716c8ca1c8d2c178ee2b71eda253612ca2b3226bf7acd6b2bab4aa63328a69f2f27ae9cca6568e7a29e8879f8a7cc9ed67799cd2665938bc3b290bd62ec8b7a28b88cac22b87921c9868cca883639d9cc55fad13a966792043efd5dfee700abed6e7ce9dc5624e7cbc14dc71d94712e964aa22507c371dd16e15b4b671d9495c153e74e351a945e29a892a20a7e69f0e7869a926838f0a3b48e65d116c7ca1a6824aae8363959bc4df2dd3f96e740dce66e3539dce628a78b44e6712e28721ba1829f4d8bc54de6d1b8d63b8ace23b68dcd86b3beca6afa6b23729b29f4b270dc9b6a3728a6a24f48899f9447869a0f46638f1a3bc8e323638b91423c888c41f686ce1a6864ac0f2b03660a6ac72049124c373959bc6dead93d95e3a22e6ee1099cb654d89c04ae0eb14ab73f54d1532f46c51974544feb3e5e5278231ba664498ab34e28f523c48ece3888b9e2b88a650b0e4c00b46c72b3789be5ba7f2dce81f1dce5155b9ccce32f16e29727b38944274306f77395c8cfe671f89bc14dc51e4e25d2ad221fffbf77a12dc5b28ac02af33854d251f8e2a30e8a2a26f853c3cdcd274fca3b28b65728387ca1c88941b09d626387f7bbb856515358abc14dc52d52a7d2ec751a9b936671a990ce631a973b5b9a95bb4fed386a4dc0933b479a91cce44c08fe6a3d338f26a3c1a8dcce311a87ace1c4085db169a85502146c389a046c0c6a47d95d056e259a5641574557153f9c3a68a992a3f1c54662927869b9a3f48ee712b95145251447120d282ca8fff4109bf56e149937606f1abacac8eaed6953554cb51c56454cf933c128dd3311c9d3254c7f3be8b922dd8ae628687e61c98461a953c5886e72b378dbd5b27b2bc7355bd56e15b0565759155bd538b4c9391eb469512f3fbcf653c74ddd2a2ca2b1fd470b173c5ab15ac545142c08b002d1fe57715d176f269b9f6c459d365139905622695b14e453514ca091cae44dd1093fc4f693ca4f0b637158d0531268bf32cdc9c51fa0878461d3471716b4565142895387e6dbc9a6e1399db653a9906a54a693ed4e6d344e4cba91e4e476d1bb46139124e3f6cf14e373a89db1fb3879b1c1385c4e169a850ce0e1a835b5446387755d04e6e1d9944e5d1397154e139324e4713914763e54f09a371389d51fd477517545a4e159383e4e0e541b504d5589741b1cacc62af96e9e4bb2b10c40879770acad1e571d80bc5b8a409e4ca4f11d645b877773b496672b7e55dee4aadd467f387469516544db8a683970e3e9e4ea70917241d0a3823199cad76a33e54494fd789d945a50e46b1b916d1599d7652d9075fc57ad5dad50d53b53e54e10932b48b51ad45b512d3f9cf653c94ddb346cb9b201c7911d2c704e1716850711341cb054400755e5106e76bed8e67594b5eb5575541539b4c3520947251694555117cb9e0a6e49aa2685971a3f78ec8c3a971c5a46149c3450aa41cd47d4df056fc5bb36e45b6f6d279ab1672299a4a661697046541d93ed4e139178aca18e8439faa7c4f1ea678211ba26a4f1a15c38290bf61f2305ce118838a40d6800e8dceb6fada5b3baca5b27abcaab96ab5a7168959f09c7a59e2a6e271a9668a8ed62e5866a0e582d6a0c37114da5133964ccdb208cbcaae8dcaeaaa0dc9e7a74e9c7a248c7ea9f0f478451b88c6a4b1a0a43c38ef62ea8b4e2b387cc419d839e0d3102dea8c373b5cee45f2f56eb46af0ee4b37d04db41330a4ca4b2b9aaa2f2a0e49c43245048d27224e4882d218b480a9f8847c79e1746e2f1a95c5c330f09c3a350e49438350b9c42d887d6172d0550411aaba09fcde37133c9c4ba559e0910d8e767f137eb44e65f91c3e3b9aec55ba95388e636b999ec45f2d5389763e92dc2b61ece8b335cd55ea8e9cda3928b4a2aa89bf4cdc5352cd0d1f9c7671d5470716c4531f586560e38277c9741b9ccdc6a33e54494f1689d945a50e4331dc7737896df2b70ccdb2b6884ce292c89caaaa99ea2cfa53872471891a7459291073f54f1b3934d472276c9091d98871f169484d235888ac1f2b071a1b871d1b1cccf62af9689d4bb2b1024306d7333d88be5aa712ec7776b519cb45725d1ac7d1d9f0d6ffdb3368b59c8e6665948e5c655c5e5265391a461d17945499125e4064fcbe3e64f05e371a8d09a1f9187a71da0874a61c11863916a383f90cb42a46072f919c76672b907576a0e9c4a6928dc5e28a7e29f0a7848f27651d4be5c516cb0a2b94c7ce19d444b9f21b9ccdc6a33854514f1689c145c50e4331b9cecfe36f16a9dca7165a6ce6226f238cc377a1024316a499621f0466e2c99c46654f97e465b9195c8e569193e6a4cb49224646919126a3f918f6463c4cdcf62e118b48e1f4c7b31e23870b2174c5a46159a851313118108e001191f1dcd762add4a9c4731b8565153998c762af0537147f3b96ca71f937045bab6dad5d5561d5134fa534548cd1f147151a744918f493c24dc5365cd4920147e51f2c78b1c4c4110fc43b30dac33302bd4886e159454fe6b1b88bc14dc51e4e65d2bd5e1bdc8ce66b1f89bd5b27b3b974a3399741f1dcd762add4a9c4731bddce71577aed51535982a3ca8e2a36f578b5147d3c28eca2b28a63e70563739598c75ead93e9463f0ae82b78adc3b28ec82abb559c3a6928fc7630e8a3a26f0f373c7f3c28ece38969c57288f9c37092af9218ba2043739d9fc6de2d53b94e3e114dc9b33a6cadf3226ae89271e49b452608c8f2323268a232259c7c351e95c7899bb7c5c231688c58230fd143d98f08c3b350e1e42d570ae6283507c8c08452f40fef7770aca2a6b157829b8a5aa54fa5d8dce566f1b7ab64f6578f34b7d2dce7720abf2adcaae2a88a9ccca51e9471cf97829b964048fca3d28f2705174a5211482128dfee1d9dcae4255c54fe6b3398c7a51589c014f97abcde0e6e48fca3e28eca3328ba5270f955298e431021ddcadc672f15c9742b5d16a58879770acad1e571d80bc5b8a409e4ca4f11d645b976
def c_m16_m_2 : Nat := 0x171aece62a712e8e42b
def c_m16_m_3 : Nat := 0xb8d7673153897472158b7d9eb3515fadd12818fdf16e74d51a745615a5c3f92fa6be22eeabaaabf3af770b58955fab2aa1a9fcc951473f14b8d2b149892424772e387a61c486a20e383520c78292093a3f0ef89bbaaea2af8abd2ae8ab93adcab1d72556954153652ed71e53a853a951244b8a1f8e2c30b0ac3d60c2829a09dc01f0d77119d857545b495eb579b5d1d6ed55bd515466d1053424bcf2e5cb47283490d1fb476d1ca436f0c541ff069415099a2f375acd557ab14ea462fb71aed4572b54ca56f9288b10fc4be0dce03b328abf232f4ab9232b9349eaa609c8fda2b68929f9a7df9e0a6cf9aaa5c27167e4a2918ec3868a521f8873e1b8864a0c2828dc096a3fbddb8d456a951c8663eff057215bfbf2ab8aad2a2ca68ae14994228fe791b38621455c21c9e2d76a2af518ec6f4887e2df0ae771b9d442705d9c425fdd7242575d5656545d4eb2facbc422e158a6b251088cb202c78b1d5c3e420e1083570cdc1cb06908197051091a2b622d80f5fad7cb5e1d74b571d585543cfef3e14f253c14dc7351436b0c942a5081c1c5062c087004d1f7eacae12ab449dcab7c07f7e3d9eadf6f757a8af562994a8dc621d0dc7e15d9eaf1157e55e6e75facafd68a59a214351986428a09c88499181ddeadeee6bd5a86c271f1ecdfef375aed5ea2bd5cac53295488dc3f761621ddbd2aef71a7ce666b95aa04ba510f84955d16a579761f1ee2bab75aec662afd78ae5223850c42b1f1b7315c1b65157ed5ce55c4a55953cd4c4d1ed4662928929f927d69e0a6c69a9a5cb965a57a8d30a46c90270514943ed0e9438b0d9415f5761fdfdd79d5dac2aaceaad46170253dd7ebc52e568e59ac4ba55098294018ee8baa2e88b012bede9d76b5c2562d571550f4ac4d912e3cb4f262488b211c8051da43ef0e34307099c08b5b81fdeedc6a2b54a8e4331fc57c4dd0f72701ebf2afa2bb4ae96b93abaead3a46be92e4ca29281499d1fa470916c54e0ac825606dc24b87efe35dabae5661f0ac78fbb6fa8a9d322b0ac7715d5e9ddee35a52e1495498f943718d3c1f05771dda57515d1bdddedf63aed4572b54ca5512851f287a3850d9431092a3f4ef5f45dc85712dbe55dd56eb58b55d956ad596e297d65dae3cb4f2abc98525548113983160958134f1361e3eedbea2a74c8ac2b1fdf7c35d05670257e465f357ad5d99974465ca570765b9562557555a5e47a4b86e2cb49c56261d897b25138925e1e243e460a9426d07a41a9051194f07c7bb7dbdde6ef73abad53e9b4ca55223f09c7e95f0572788ebdddad72558955c95214be92e14ae526528e482900a1589c34a092818aa789b25cdc24c3f8af82ad0aaed6eacaa72a68e99a614945171457288fc722a509941455445787979377adab5023f09d645b94e17ba8cce32712d8e4274307c15dc576f2b5b8ab6d2a5b1f282a12547df93c455f1d7bbb2adcab1d715507521519893964e4c4918e4028b8e2b8fc72270a3800aa0c3e3c5bdddee0ab7d8955c756ea31e52f94b94ca51c8c5204a0a158642a138eee4eecaaed695136eae1494524cba13a0c9e0f8f56e7575ca74761f8f8ee6af1f68a64ee3f8fc5d3e114ee5d3aaee06b69ed8dafb7b75e2576425bc56a557bd5c7656a54d14fa5335f27166a56894664c4928b448b8f2e3bc8b8a1f5879e1c35061840a5b026a047aba3582ff579bc7cea5d1e8562f3739dcc5f6f15cace3f8af85bb92eadeeef75b8d6955654c94bf5eae5669451f9438b0c141d0c282928fcf56fb515aa64621d9e4af2183ffe5f1f71d7a75d955fad2a64a7e2970a5a3928a488c45a2b093aba0f62bb92ea4afb79badc6992a02a7ca9b29e8a5f3976b75938a8a15484ca11283ca092a912d43b8adce06cb5da82972b45204ca5d1c2a2bb519ecc5b2d55cad63efc9bdd15668d1f8063fbf9f82bbfdbec3bab7e55f155c954a53d99ae14b558593e953c9dc74e1c8da41495361fc57e7bbd9eadfef773aed6eb2b958292e95498dc60a0f85151ebe2ddeb2bb4a89c134d93c1ddead6ea6bf5b8e4632e8757937bb3ac55a1f01c7f7abb5ced7e7a752e95c7e370ac777ab59a8ae5623d1ac7e55f0467ab5e5f76189d5172357c55dc57255c3d5c8e569d547a549546f4fccbc6e2d2cb2d256c8db201685d30fac38960da4307e07ac15d5c0431445915e1e5dbd966eef5e9bc7b1eddfdbe7ae75a9946f769264607e7e39dca9e4e21d0ad2e5d877773519ab456a5d1cc5d6bb3d8abf5aab54ec7f7ef5ba8afd6a1909c7c7bbdbeadf6f771aaac53e994a8fc72310ac7f35f7d79fb3ae42b6f7a95e256faed62d56554953eb4a9cf95e296ab0f264eca39687ae1c8dac2a70994230a7827204d061fe77ea5f09752db875eee8eb8aacd6af5ab4eac5aa969dcdbcfa72fb4bc92e24b558692ae3f48e521f5860e15583628eef67a4abadc6b8a5c292a911e8e46caa0c9e3702db61aed4572b544a16bb0f2edecf3577af4da3f8f6efedf3d73ad4ca37bb4932bc8c0fb2b3b95be3ae8aae2aacaaacf15347479d1d8bbf14f452f94bd5a9f9c76915c7ce1b283e14545d6bb3d8abf5aab54ec7e7bb7fadac52a3709c7f7e37bbcddeeb5da8ae56a9d4ca55221f09de81fdeedc6a2b54a8e4331f055f1579b8dbeb8a98ae1498525522651b8515709265790c4b96244102177adcfe26f16eae52b5b132
def c_m16_m_4 : Nat := 0x2e35d9cc54e25d1c8563bbd1dced4b6571f8ce3fbf7bcdcd36910f8563f6afa273e6af8413b984e66b9084bf272f49cb93ae09cb7aaadaa8da289c896969044e21119a40a8f49c3b687cd41c35068e103838e0c4102cd4094700ea003a3fbfbfbfc43e190a84e3fff877d7e0ee62afceb93ae0eb7d71d4d5f39729c5251c9072014351186a41470063f0aeef595d1bcdd53a911c8d464a0e2a833703f7d1dce4ce25b1986686278cb0faf76f3515ca446a1d8ee2ba0abbdc1d5c756e3f198ac4d70a5a28fe793b9c47e38705c28a08d6e1f9f8df6ea9d4a86423301021fbfbf278a2b138642b5792e1f1eeee72a772d8fc271fdeedc6a2b54a8e4331f05777b3d055fef35c956e631452e147d3d96c7a391b8d1c330a2824ab843e0aee4ba12da2b639875e9576d5c2d6fae4ab56aa8aa6d492e3cb53d287ce1e886ca198c1c1e90624150978135d07f7ebd9e8ae5629d4acf01fdeedc6a2b54a8e4331f09a771a9d9b7426999b5f6d77b573395bb4c6d146a356cb8ce2d6c7db1e9a83db0e6c349a0cec1fb051a8126a5c24087f7f7f7f8f7fb3d5e98f476371887c321509d5e17bbbc7e267b3b87c274b96c4607c7bbb9ca9dcb63f09c7f7ebf1eef57a371a8ae5323d1c8d43a190ac7f15f877c35dcb761dd075deb96a7d268ca5c3968a4a5871a1a2860e15284e210f852c11b803fbfbfc2beff077a7cbdc57278b7e55dee35c556ea33b9ba5148c520145d288f470e1a2866310f861414704955907f199fa727cddf07e79919dcce5e22974d5c5d6e5e572595a8a5517950753dd48464fb530462e1f8b466271c8951222348046159783a460cb882a720991819105258125e47c7a377abae5323f0fcd81d1ccdc6b7519cc6626f15c9ece6531d8cc374307e959f7979d5dcba7412971b5bd5649589295c725697959755199513512d3892e298b5f2c1a8994a3d119244b90ba2f487cac1cd86cec19285494093923e3d5bbd4d729d1f86e740fbfce8b4146a247e3b8fd3becef9f0ef0aba3a9b485511d418c2a28a7c294a9c92652123f2854e1338461f0d85e3f8efc3be0eee2bacae9df9d75b83abb5a52e14b14e292e9490ec6e32707c36187051c11aec9e0fd2befcfbc2aeb4da4d1680e8e39f2a45275329471c942a70994138fcfc25dc576eff765575729b4a287e38507428a092abb0f7f46c75d55a544e19a789b0fdfdef3754ea443e13974970bbd767f153e95c6a1f8fdbbceef2f72db4b653578d591d63aedaa34cb514d307453d12d3924c512e549c42252c9137d8cce1d686ee19284ca11879c1ad04951f657b9550553153f9cc7e3ac45275326650fc76371a854273690c499021fcf7ef5f777ca5f1d7a159e47272129c5766159764a5c255dd5699957d552530f45158fc723c749c92512890f231c8809214bc3e720ebc3970da432560bdc22907bc19704dd5907e919f6467c65c9971119b936d1a980d5e17976525c2095c9a544d3f34e4cb87627178987251a8884621346ed17645bf15b450520fcc3a460db433309b41f305148124655e5896c51132
def c_m16_m_5 : Nat := 0x3e3dddce54ee5b1f84e3bbd1b5d9ebf539fccd76b72c9547235068063f0af8f76fb77b8d56a7518e296a994a28e0a1f8e141d0d8563e3d1bed7572991a8566125c3e3d5b8d55729d1c8763f09cf8273b8ece8aaf49cbb272bc9cae272a49c8daa2ea5c271609c4ca928ec3ea8e2a1fa8709c1a27066a0ea8289c08aad60acd463f173c9c47e37a44bb0ff5be96f95be2aee3b2f8b4bd3b2e1eadaab32abeaa9ea95aa3aa45a5568f5a38a8c297ba5c2d168b44e793164a530e2a24586961945037a09a80168f8f46ef575ca647e1f9b03f3ddbeddee359aad4ea0a8c297ab4526520a38287e38506e3e3d1bed7572991a856610f2f26e35d56a047215ac8b70b8d6673117cb456299abc3f3f1dc2af4ab8d4ea0a9ccc9518544de0a6c29a0a5cac530a4828e25b1c86e862c42ff73add5d7ab14ca563e3d5bbd4d729d1f86e740bedd677332e9543613a443d7e3bfdeeef73a7d1d72b146a250a810e8563f3f097715d475e6e0aab2aaabc52e530a4a8f9439192838a0d282b1f1ecdd6babd4a8e423301225d87c15d095f1d7a75dee35dadd59d51804978a5d296ca4c2910a3d28e0a192844a0e4834a8f8f515a3b92ab7097caad30a298f9401b103fbd5b8d656a9d1c8463f8afc2be0eee2ba8ae8dd9d7055b955255466b335dadd6a994a2910a2a94c7ca1c383920d382a118f8f46fb5d5ca646a159842f375aed457ab14ca56b1358930eaf26b74758ab47e23ac8b70eee56fb7bb8d268b337dae56ab346a04ba15ae8b52c03fcacfe2b3e4ecf8433dc8cf18bba74e48b8a2da8af4ccbb8d2e194ae232b4aca96529c8ca4232008c5c7d1614c4adf118cc4488ec8c24887df41c6503f20e3b0308c082b001948fefe15f5f84bdfdcf7478b7655c2554754690a9cc4d76b852d9494b1f4ae3eb0e1432509c34e0c38260d002a910f8f46fb5d5ca646a159843fbddbdd6d6a951984e3fcf4feabecefa3d3e094f1abb96e8b7390a4e2fb6b6d9252feabb7f2e0bca2fa38e8d3a0166e3d172145af9319c3da87d5c1c2f03ccc0e2902d0c083818f4055800f4bb03fcefebbea2f95be0eee4ba16bbbae12adaa9d2a46a89a9f6a712996954a4cc92924078b8e2bd87c8c1c4869a19685a1a705ac111032c0a55441fcc67ea5dcee7655d04a7235b195de5717a573395895510953153b51f1451891254024dcd2e1b8b692d2d8b052253f87c7e1db454d0f92838fe06278149e04940c9019401547c7a37daeae532350acc21fcbe7c7ddaf1f41b9bd16ef63a09661c97715c6d599553d53553cd48d511539783916da582b1310c4af9009c2af87c8c1e8e7c34b0ccc0cf02ea22303cbc9bbd6d5a811f84eb22dc2ef5b9fc4de2dd5ca56b00b8d6e73133d9446619a18b60eee56bb157ead4fa358fcfd7e0aee3ba37dbdddee35c55414b872d53a94524470a1a283a1b0b8463f3f5e4f16bf59aad4d52a54ca547e391a8ce440eef46ff7dbadc6b7515cad472330e8642e15ad43e1ecee513b11ceafb92adcaafaabd5aed6cb8512b8a4aa332a4cca8aa9ea8afa2565e3317144583315aa4a8f0e0a42f58b161f510719c0e3d034f40c5827e00aa3e3d5bcd757a991a846610ee2b60abe3af77075b6a8aa9d25a8a5c286e3050b43e187051c09ae88c0fafc7bbd95eae52a919e0860eee56bb157ead4fa358eeeb9aee229379edc2b616ae2ab484ab2aa0aa67a89e9f2a7669c7a6ca9a7a65676b9c8844ce929e48b8dde33b83ae0d283160b28288409ea3c92ee6ba16e65b7b99cadebd76b5bad66955e9f1ab46628e8979c8e62697565c696d627288a61c7868e19386120ea8331ee4e77269c44e6d939984e5f1397a4e5c1d96e4e5b18965d571395a4e531391c624522913544138c552e268b49a251d877519ba84e6211f44550fb5837d0cd41a7605d4129a5627710c498777a370557151f89ae56a7b3b8e1414556e1fddadf66add4a9742b1fdeedeeb6b54a8cc271f1eed8e9eb94a8ac0f1fe57f1df877c1dd1d731d7775c1d5ed5615487511d427449cb872dacb4d2a9c9971c1c3f70e3410b033400747ff5fd77e15f07278f5ddf741b9c856e1d76aa5c1c95e55745584e551d446e4e4d1c72e1c8b042272c9892251c88491f1c5b70faa838420594813103640bd00655896e7610c1fddadf66add4a9742b1fcf7c159dcf743dcd5713dc076e1597a75dd56ef599b95cf511593ef471b8e4562e749862251886ef137445d0f9583b50d918187051c0c7001191cddbd963eef4a91c7b2e90c4987c15dc56e76b7bbbb75a2b8525141f09c7979377adab5023f09d6e5905f6ef3f9a97caa1d0bc777ab79b8ae5621d0ac767a37dbaaf56a1908cc04307573b779fbd57a570fc7f2dfab7dadf157b2ddc467415b856c959555e9576556d54ef513d18b3b94e59312cbeb2f14b84e2dacb4b2c3c1e5073c175051413504151ec5775dd577475c5b671d98b5f157b35ddd71d5b9d4534fbd38f4db4cc4e2e118b512c5c98d253c6710fcc38f0d14327079c1c42053c1275b8431261f05771dd9eaed159dbede6e0e9cbe5a0a5eae1cb14a28ba1d0c851d1e5e4ddeb6ad408fc275b9645a95e1fc57efe1af64bcfe457515d056e157a55e6ecab2d6b5505532546551251252d94aa5262494b223c8051d945650fbc3470c94287089c1c70063fb9dabcddea952f8fe3fbd5bfd5d62991986e3fd2fb4be0ecf6f765d95671d985656fb7b15dad70757655b355d55295144f872f4cb8422520888d1c1c3f50e5c34d0cd422707241ab04451f9d7c629ecb77219d85e712d9dd65757dd5dad704e574b956b5575505e502d37344ccf8862f1c8bab2e138a6b261789552224c70b154c3e4e0e38834be0cac1bd04179489c04307f73b579bbd52a5f1fc7f7ab79a8ac532350ec7f35f1b7b25dc75da57475ca571aeaab66a3d167f3492f1c98b257488d152c3f10e4c351985b412504257010c1d5e4d7682b1568e44b5916e5387d72b559abf53a5d1ec7f2df8d7c15dcf6c157695c2d585556a56a74a90a8fad34b14c492924878ee5a50fb43b1c586ca0e819400947d7a37dacae53a310acc21f9eedeeef5fa9cd622b14a9fcb6391b874275787f9df9d7d9df457cb5f04a7bb5dd95d9d7195ab5673579d5d9562d557549cbd3281c99d254491f23348130fb438520d441d3051280875641f9fafc7bb7655c6bf5baad494b852c538a4a29223f1d8e43b1f1e8df6bab94c8d42b3096c1f917d2df1f2f75dd095c155fad4ab351a43a8968dbc57d2592944a4ca53c911d6870a1b985521384b40c547c7ab77a9ae53a3f0dce81f897d1df1f2f715d5bedc6d4ab3d7eb0aaa2aa4a5dab54e9c7265212408f94391b386a1a50542609ac83fbf857d1ddc9746e0eb5d76b4aaad167f338a29faf15fa8d3a94917143a50e1c36707c24e06c7c7ab77a9ae53a3f0dce85b0566ab1b8b9f4e23f19d764890c1f5cad566afd4e9747b1e5d8d3e36ed5c91c271f0f7775ccf6f3d7af5dbd70f59bd5cf563d44f4e3d34f271c98725118915133c45d0fd43a70e743670d3c3275b8431261e5eedc692b9408b42b5a97451102
def c_m16_m_6 : Nat := 0x171aece62a712e8e42b
def c_m16_m_7 : Nat := 0x78d5dc466aada8f6995a276811998b65157855a1d627523d465501d365441d0b5422d005233d4c551b9986c7191185cf142c4c70b128275049291d0d7195aa5a6a2da156655944a646f0ab15ab96a49a8129cc2b5098021189a5c68e4e37270c9042eb8b7e282899616684fa0c85354f0797dddf6b35aa566a159a07e5fa579f5a19962aa571194c551d5404e4ffd3ad4a9191c946119105642d5095402a8fa463d998f1133fcc55a2fc4b86e289588d1e21fc6c9193285db13242cd067d58079159e2b6a9099842655d8cb605d68b58dd5c4256ad486e512d3eb4cdd00563f2cf77392cc4b2e1588c56201086f7192085cb141582c6e0aac06b47a6de4766b35aa9a661a994c262357e4e5e3562d539d492a515540d4db532764ab522d402d8f69a3c108c5b2e1a88cce201686fb193a85d516d4508e136c47b0b3382bb099d4b8789b9add6a9b9a06e6637994a6597551d501b938a64a1b921d4575086e4074fdd3c298ec6e31378b9d232986e6e192985d16141b8266e562510526870b809bcca2d13d5e1e257755d8972129b276b65ab16825988865ed576f59c562753a5487e48129145a449a90a4e422a9010a3f34f653c138ec963524c4f61dac6e7a1b258651a16c450f0b32826460617814504ad1f0f7b2de2466b3daa76661999496621294e5524694374d92933d4a97920545179087a402f8faf3dbcf07a3b128e77355cc4622e3c8c761dac6e621b3c651e174c5b3142782d0a09d551118
def c_m16_m_8 : Nat := 0x7635c9966358195e4d72d547547950352b3483518d42179027311188d920347ad1c1c6c7191c59914744ed0b1c24708cc193041c0b30065173a8cae127b2c88c03179adc860671298a4172e9101c85672d80b5c9565a82a98aa34a8169d2a5528c2a12e62791963668c962d28a8a28289d2114830a0a580ca00c79229c156e149b0f677d72825912940864e97930524ae518744ad08563efcf04239ccc4b2e248b2d1c1186c8a19644ff132c3990b208257089c1ab062c13f00154405e6c8ab1d6e8caa0cee60a95c6624a849b946c514144e50e46626506c30a08d6c1edccd3672c5589942336879979e4866ab59a27a675598726412981b592894cca504b9308e4aed18ae449d088e406cf0b396cc5262e3288d061ba886c7219cb85ab13ec44a20e2b83270bac2cb0a9481b10497958879733658cbb5226d08c9a4987b269c84e6e65a4ca6725807e5bfd65f532a940ba4a97908da41238c44e231b87791b45867f191b852913ae845f0b1b82b109368224e01aa91e46e604d7335bcd686e59179633572d4134d9292cb4a9b919345750f3422590333e928ec6e399b8c4962fcc8cde204c65d17742cb0574006e46b6d9db5ced6fb596d4db501a92a6a499a919b451a913b4226903b3f6cfbb3decf06a312688c6a1b1a8646a139a82c6a096c15b52e5805a68321849b48a2506c7715c5d18b3a6cc4a9f49a3d0253ab4ae28a8499ece73b714c5327148c71e946eb1b4ce652a68a1e0681400e8e23b338dc5d1e832c545150983b914dd67b1148c5164a245063a9b0df4b54cccc8b2884c87b1094c02f2ba6a74a98aca04a6ea926a2ba87ba11e8079b8e622b13a63d88ec843948dcac322f0b962c58a094276888cc062901668e4eb8d2d43333084c6db1084c08a9daa64f280e8a3121fe846a04a6e698934432b100ac3b58d9633270c962cd8a9628c89d223c888e06d80eea0c9e0f3f3767a85677338c5626dca952a2b017bb994e552a8cf4a3699145522285a018dc2b54ad4e3700eb7d1e430853958e873b28ce64513a44515c7b747a0562156595b9d526f362888a10ce84f06a7478bc09b4ce4f22c7925e056ac5a11631d88b601d4654862b0372b3d5a6ef1b146531649e4c5119c4470ba42a747bf5fa1c8cde12fb629bcca5d13d3c6585368f09819b4ce2911d064d87bfcfb9d89bcce3918c7b7cb9dc89b4ca190ad9a4987b929aaf6a1c9a26664558c66601296e7597d5c7531d4054b7d1d94044e45229449c71fbc76f1b9486c719a6864714444e66119182e5209ac07147b95e056a9da2768258dc03ac4ea0c82d02b3b24ce51ba46c719a44ef0bb42700c6aa5a8964158a5621585c02ad8ab2cab5087415cca7249b8a62a9146d3348c9227388ca2248172386b15aaf6a15a5d15b10bcb62ac8ab19a43a84ba0484762d1cca726959236e8cc9c3291bc4570bbc29132a830d1e06570972b1cda4f9682df4d9bc54da4f1a85e2cb479ec7cce451f8764724c35fabd3e8f30aa62a54a8a2988a3f9ecee7327288ca132a97230b10f6f975fa7369945e27a4488264398ae2213432ce213316ca2b1bac5213026a82a9d6a3ea82696ea432843d203272c9b96677988ac4678dcbc3698cb228989c84223902b20728189c039a35dad52b3b90f60156455769daa0cdbd23904a1226e79aac4920147a71bac64514244e5115415067a9e0d12b38acc2a9b4796c9e10a6228dca3699ca8a28281a078e65b8a2d431330aca3b320acc33129daa63a8c8ca04f26ca914a4128473205e6ea9b0a462291194c3bd8d8c43368c8a42c789de26b889240a3818c405ba9e20c29f4784c04de67148863ccae6ec95a856895a05636df2b8a29bad966a34de6c51914552891142a746af372389b95aa6d2ec7976bae76a5da5d02b1b815593d2a5499523853a00a725998a4638f26f3658ca226a88a2164a357a3c4e04de67269163c9ed4eb49ed0313396c55afd6b62a58a855a0d681e9d8a67e98965628d8ec32230b962858896165849eb3437fbbda2b639bb62acf645535dacf66b11c3f0e86c2a1308c7979b3f89add366d22df0499181b2f6bbdaa4669bda4f689da0f62bd6dd593d0874054edd3974d4f33bccd531546e719d42fd093d10b84c0e026f3699ccb3c1625905368f09819b4ce2911d064d86a158c56025647531547962a572791c8150873b14e49235126f36289ca2691342c50940f51122149a0c26026d328b44b19dc0c5612f9729c4db1edd6ea95a8d631564953e40a87c0950053b14cc72b948d3799b464511242f102a347a185c258ec5379b65a2c83dfe7ddecc9a450c84639bc5cce44de671d8cedc24c35cad47b238cd605565351e78a963a552913a4228479d9e72d91963828dca36389d626488884166aa22643dc8ce22b5f2d4ab416ca2b22ac05a9969b7a4de84e9d9672a9a8a685989e5558ede3658cea32a8b1626785aa1328496062a9b27829f4784c04de67148863dcad12b40ec03a44a90c5150177bb14d8533cdce36289e4c508151e4b6c909aa566a1099cb641098a42595d4ab4f2d2a96421b90773bace46e37108c4421f1086656191085ab142c4eb112582cb095c0ab58e1e656f9d90762eddab4d93d4734e353674c63d28c49cab4527149a51b4cde32289e4cb113c3ad0b435a0a5a3cb9bb2cf5deb7378466c24c353a395c85dee53699e375ed047339ec629314a4c48ac914954f22aa842920f6815a012c76c9b08c6a799ce62690d8e3328caa274f099142259058dc127aee0e6ef6df4da2cd6631362ad4ce4d228f4721b8f63b656ce2b28ac83ad96b2fa9fea39a74e983a308c89a960e4c78d88c332308ba1f2877e1b3831e08aacd24c8c24437f9595c05e2db3293eb20d43934dad1553412cc9b18ccb62d2ca6a32325b295ea2a6896a10bc835a04a48049d8e72371bbe3d48dcfc362d0cd6c285898cc223d058b4134848b4a0c2cb4d96c14da45128363ddaf22b5d2d57b522d18b416c6eb04eb2ca572914a1ca84c044ee5395cc732b9486b1b546646139084570b4c25073a3d96f3eb25a7d14b2381a6d1e54a844a02ed6eb124ad3758ce64b1344921028176f9321ee76bf50ad02b20aa6cd950873e94c47204d8a3399145c509c44aa6c9e2dc882ec2934184c04da65168962ff63a7d066f2b84c1deee562297ead462a992c0b6204390ac02abb498ac04de652893c5a270c81e3d7e1d4e8cde651689e880a4d061301369945a258ec7ba8ee4bb70ac82b03eb96aa084a25a54a8caa24a84da04a7d29e4a7829a2cd531449892344817194b650520b45520cf81ca042a3b12d02b016bd2ae5eb1d61d51994a552848a01e7c79e0a726970e4c9e9c6cb19cca50b0aac27104810e00c747577981bcd125b10cba179a8c8612712c8a4031f1ecea702f968a85137006e7477bb92adb5a554674a992a54a842a04a8039f6f053b5b8e68a01464714944e50e1423042ab72c8353a3bcdcdf6f1158863f3f194c8552a13c9c67825c882643b3c9d4e06f34984c05e2e556a04ca5116886b60ece8959c751674a842a02f6533588a449b94507056388d4d63b352ecebb292c835300d4ae3529d5ca43d2893c872321164806b19a0c632318904562f11904442b10ca44135103e32690b8f42a2d09ce10b82baa782934184c04da65168962df459fce95158229eef2537598a53a3633b818ac25f2e5389b6353a385c05dee52691e3d8ad621351ec39b00f4bb2ade6b3212c8ab12a76e944524d6912b242e872a16e7229bae663718fa6298fca374f0c95c27985e613332dc0d63b50ad2e02564953e8f26548950a93b94e453194af53a3146e919144c7111c2c544a6470b80bbdcacd63c7b25b9d69b52ed15b032b27a57209472d0d844a02fd7cb924d053324c4d2b14a6d234dee32f8b64cf11c4f6f9625d96419dc0c5612f9729c4db1ed76b3da8f623d809593d30940128eef3b3ce49333c8971912854909bd183c0c2e12e7729bcdb2d0761dac76a35a475e9d4e751353a74a9d267481090953e9cf073354c5b299ca071b1c4e7116c2cd061d4b96446042e130380bbddae772c6b2588561958055bcd66f4b1528f499520f43a4cc53194c451bdc665196c2cf09cd1c856b74b91b9db956596c2602d146a14ee6e519942c5094435d9b81abd1c2602cd629bccf1ecf6b4da84e681399455dad6ed59552ad43e50a4a422d0373b44e513614c6562b346c5e1923854b0b3c24d08b40e559a1abd1db6cb0b84c0e02ed729bcda67328ac47589221b9d1cc656dd639549f5906b15a275fecb28546e170073b94dd6328fe6f323898a132a353a185c0d9ac53799e600e4e86872b62ab49e27a30970f62b73a3cee31581a12a5528029f2e473758e84519144e909955116e4f1321d936a658cd606d78b5c14964f58a5384e4c252d953522a6893a1cb48421203e7c2b1eccc78a9dda722d199a63291589c44c8dca322f0a3216a84d6ad8880a4d061301369945a258f64b512c52a8caa22a54a932a412826a04a8029dd672299d266698aa74638c96278b44ca03c7945a45e689594564258056537d2a4e421490193dde8e78b9118dd68b394ccf317cac7299484f1ba46c6e193c4e4a0b5c07b6830379a7d1e5b0983c05e2e567aad1e6f3289eb60e25b216c08aeeea63b26d1499aa556935a30948a3a1da845120367f471f62772b1c8a6837198a6231157a40b8ee23738c88416884ce118a9e264390a4dc8b4a2bb2ac4a4a625290c4a3b5272a9b2125a2938a13148321205a80471f327849c8dc624f158a446290da44324f0bb22b28a92167f0462c0c2a8326c812c03da6f59bc0ee42337dad99b45ace6b21ac02329cea66a8cea06a31a8a6a11a8069e0e7238dcbc3668c88c28e89da16c84cbc0ce825a8a4d061301369945a258f6f96331177b9c36138b7d9e773366b153291b70388ec82b300dcb1392b5ea73d293ea34a83e9cda6cac95332251484d9e2272411b8fc66a971658c9597c4ca8dcbc3658c8e428d89d616b83de09aab6264b00f58bceee42b339ac8432f52b9dac7ea7aa936a333289e9e5a60dc842b2012c7d49d9a722b198a627970b458791aa3b68dd043628c8d42d48a0e279899a165d04ca0c310288c8a4d061301369945a258f83bd92f52bc8ae48b7d2d96b3b905604d4c55166718533147671bc4647142c4e713143a50b1c26d06c30e0a3825203c7b78ba9c0d368b3a54ce471385bb5c8a66298ab14c9b4ca1b09c7b109e6568cd9135b2d4c5519544b4c9792a5e46cd0334074ef73b3ce5d374ccc4231198b13264c6c5193c4e5131419d4797234f9db35726709c9e5b87b7cb1b89b358a3b19cdc581324887275c57674d9175910962b53ad48b4e4d30f48ad1ab452d08b40128f0b3b148e532e14b131bcc653144c4d70b17819704cd5b1764995e
def c_m16_m_9 : Nat := 0x772d989653d48b5125085402cd1663988a5ca9518a4048f0a399bcc8a2e48b0a2828361090314078f4f8f57a13699c5e25a203c8a4d67b56abd3d2911ca2aa87e9c8a653497ca2d23883a1aa85fa11280591f767b291e1666b9898c5c2515ea29232586c9192285d50fc42c5e09341cb00451dc7741099842651d76425c1d647539d4876519d3e6a4e1d3354a1d09b402a8fc73eb4f66a3c168ee733b4cc4231138be4e2e138a27235486d20346db096d5b1601e477895b056b1daa5682d985654d88f5e9d49f51354254c9d12542b508f407cf073b4cc532e1ca05234c7a51dac7091b3c64461614525111c2dd0a9d1e4d7435abb699da15661d9945a622097075935489a4f939387456d127426d008e3decf06a3b108e6735138c472fb4b872b1688151e9c705a1b1d8665a196c58d139c44420b6c0cd56c460526870b809bcca2d13d5e
def c_m16_m_10 : Nat := 0xeebb9d2e53b492ce3b30eca2931e2c029293aa34a88a4964a57a926a10a480451c8846ee99ce663312ae47a1347ad1b10865d13948445e07340c46019091dd76a9899c7652e9819592d5d7539d4852511293e4e4cad2ab496500fa3fc4dc5355cccc2211a87b11dac665a197c588e1549c8c22e838c40668172a783b89cd32b448ccedb297cc04a9104a32328b69f9a67e842320d2805f1e5a6ed9a26664d1292442710b63d230ed2362b0cda2c230a88c223505120ef818ac034a3ba34e42f338bccabb30cbca48d2897c942f2117c80bb1d8bc6e471a0bc6675129d442c900bc3b2f0c8bc2c2f0ab2272f089d40ec81a8c032f29e20c3d3e3d5e84da67178962934184c04da651689633b818ac25f2e5389b6353a395c85dee53699e2dceb6d9150a9422506540e01e72299d266498925028d8a239145629122aee0d4db492d1fb3b7fb7aad8ea3ca9d231452d09f41c50153cace53375989436330cf623a87e2e70a9c25101e832c8990d63535534c0412c8d4a6352549c9027218d48527200d476211c8b4662718cd462d9588453d94aa363b0cd6c322109f623685aa123a353a3b4d8e532384c0ddee5379949e4517896442783d8ef4cbc4ad6ab54ac03329aaa2aa733196ba556942a44a909a10a47629c8e466c91b23b28d8942993a4467111282f122d044aa8835babc02adb6795c81d0b843a00a7629cee4733146c719c8e4515896350ad14b10ab74ac74494b650e90c22502d3b94e4933d1e6e71b4ce64b13a44450bc50e114a440d52b40ab3d964f25902a10a762988a379b49ca22285e2d8d6ea15a25621580559954f93c8250f845a02ec93914c471b2c66513c89216284b4193c1abc1c8612e5669bc8f2587b7cbabd39b4ca2f11d221ac56a95a05532548f51252c54a9528f48551453d94cd7315cacd293447225844aa5c2df4d9bc54da4f1a85e2cf459fc75cec55fa764724c3c4ed64b55ad44b426ca9ad8eb2aa8b2d54abd2042421e90153c9cec4639118d8f334cc45223746d319b44f2227059612d764605a68309809b4ca2506c79f4f6f97ca150053b5c8a66295a6512c6b109a2b643d80f5b9694a951ed3494a26920f43750a54212900863f14f293bdce49a33218c5d2b14880b1f947691996865d13cc25b01951abc1ca602e56699c9f1ec56b15a27591d4d9dcaad20b43e11e8029d9e7229bac5323146d32289ca232844e03dbe4887bf8f3d8abb58a3f0bc5969b378f99c9e350ed944993c4c86df136fa2ce951582bdde6dd66a9d127b22c6f7431584b658a7136c7b35bfd66b55ecc2b126b25a9f365491521d42250474094f853ba4ed7331cc4723146c519d4592a289e45b0b94271268471a3c0cae12e5639b49f2d079f234d9dbbd324519c7b7274f98bb5264f18dc0499444f118165a6cb60a6d228941b1bc76955a2768189907629598955b556a74c9d0073e1cf4f3b958edd399cccf311b82e7093c06747971741942a430d80bbdcacd62295a6506c7974b6f97ca950053b5c8a67295a6713c78f476994c8150a53b94cd62291a4703cba5d84ae4309819b4ce4f22d187c0791595b7db69f3f98c7626ef76b353e91339146a1b0ac7b9565a6cf66ca8ab11467278fc38a0bdf24987b909acb6aeda05651580553453654cd52af483d1d5462d0cd3faceeb393cd553464c512b14a8521246c51990858513ac24508dc0e553c4c85368f09819b4ce2911d064d86fbdb936915a3366259515b956cb571d4d75166e296da5668e6a122802f1e367729d9a6ea998e6298fda3688ce232c8a6e27b88921f384ba114ab22dc357a7b6d968ca922a10a8029dae53628cca27285ce11d6c58071109ab56a149a5768bd985601697655915615539548f5135253452d088a40198e47a33248ac56299476b1bb46c8619b4645614944490b5c2af091414547b55e4427235ac766a939a4768939a1b5bb56c4e51139284e4320909b40b5006a391a8cc82311a8ac4e216c6fb1b108666a192384ed0b542ad091d91e7dbec9da7d1e36dcaa2cae28a8029dadc53314a54428fe7a71b488a12c719daa96a25a2b602d6e7592528f4963b0cd42601277b93cd166798ca622959e3728cd632689d6003a357a3b7d9e1b0b82c0ddae53628c8a1789e358ad4e995a25681d89c0db156494a150854014ee53194ac52a946eb19ac4e711c48abb03ce2f2eef70ed53b522ca6b11eb77a38e8c2a03e727999a63396ca3728dae3368cb6278e9c1e9062416547b55bc56e15b0768ada07605544d4da52874615147429d0933b14e473354c6f2eac6ed1b1c644211143c70c941eb05e6124c387abd12b434474ae532454714cc73114ac51e944e51144e21a5c8c0f6f975fa7369945e27a443339184c05fef73799e3dbadd5e06cb2591c25dee562a94da67268b6353a385c059ac737996f3244390adfbb58ad59b4eec1252c884a7ba548484ba009476b9c9662b95a638b8dfa332909cbc222859610e81caa30bb0d1e4e630176b74fe4fac82cb4fa42a4b0f8029dacc531d5a87422ab02782934184c04da6516896353a3c5e04da67279163cbaa726925a076661d90b5bb56d1591d1474212906d40dd009391cdd133118c4d2954223d38dd24323308de22685e26d09156586ff2b2b80bc5b66527d6416da42a8f2d83c014e567b314a547a115581321a2d5b3548f51e5287471d09b40bd00d391cccd2b1c7a71bcdb233c8ca28d094472033a830f74b89edf5b5faa968359075ded92b22a6ca993a3928c2a19e8459fce7c29dd6686989e564954a4a9db46c519ac649161422f03254f1365b16e149a0c26026d328b44b19dc0c5612f9729c4db1add2db6cb0854014ef739b146450bc4f1edd42b00e9bca9521723998a4494c9ca22dc01ec77995b9da2acb3c54c5dee452ecd8a338f943450ce3dcadb2ad92b35a9b3e94e667158928dd232289d222286e30507241b0b2823399261abb6925a0564158a5624d849607d6cd59954c54014f453ba4edb39a4e44633dc6450ba424908951ebc0cde570b842a00e72a3cde6c5191c5327df01edf2ee7626f338ec671e7e2eff3a6d278d42f2e9261b8b622d80b5b5566554954cf522d475509539d4d950c542188e4b1d9186cf19bc58b119182c50a5423d049406f0095419365905b68b2586b959aad42d604c87b55af969958135b2d65a4aa8a29ccccd21342b508b41bd017e29cb666994e63748dba32b8b254f0bec2a509d54885368b2d9293c8e2f13d2e1e897925dcb6e15ac5e677d80aa531c944764fa53c74a1c9224243219004e392c8cc6e2f24adf212c6c86192085e91714524213e445f0bbc2ab092081d8f38b552d32b40ac82b18ac02ac92a52a576909a1701b3b64e493714ccd31b46c719bc4cf119c2cd08140ad47995a86e6892998960bd8195b35646a4fa5289496d227a421b9069403cf653c94ee463b2ce4663514cd722346e5a1b1085251394846d111b82f70a5c24d58819dc0cd652f9729449b1abd0e4717819ecae430053cddae56628da672e9348f1ef36d9db296a139a2d641d8b7601096cd591292cb4a55245a48a090ad421190693c9cee7e391f8d4d1b96864b139b844820b9a829126ac42c8353a3b62a9b46548950d843a02e5669bcd8a339948ca142844a03d061ef16bbda85643d4c94ce5323147450853bacec53924d4734348091dcda66d19145c916142c5099c24508e9e26cb60f6abc534d62b559cd49b47ace9b32ecabad894b26ac0e4a46a89e9cba54e93ca421484931d94c727d1a0a46649108c42b8ecac374f0da233588a44167f056613da8c2ec3db91c62a9344550953854d654a8029f2e45214c8a2e389ca16284ca10c78adb9b6915a39651197655b455cb52109475513536b4b552a7a47450cd40228f0b3b918e5137118ac51da46c719b4649a162453d139783f10b942c4a0992822b5645b94457910
def c_m16_m_11 : Nat := 0x3b8ee65b4d2d1e7731ab75a7da9dca9d147421d058049ece7959cd66e2998e5328f4a3638a9622587ce12380168b2d365b05369144a0d8cee062b097cb94e26d8dc3b50ed15aca2a55a42e84d9b8e66398d636d88ae17580228d4e86170366b14de679803d0ad63b10ac07abb4c552e8f3b9bca9d22548250893f5dce7259a2cc52350e6c913a444f0cc492a883592d52b5395c44b09ab2232c5ea77a8ce983a58a95fa46e83da00a7f29f2f773b91ccd636958e36210cca27f888841738492062d000aad8b20e6ab58acca9b12ac0cab9ea77a992a2aa64e953a19e859a11a813a01266498f2622111be434908e4148c8ac2c95544ef117c1cf03351add1d969721842a02ef639b1465228bc4f1ec76b25a0b623d81b3d195419b3a672b5429d02f3e1cee73958d26298cda3248aa4f508940cb5c01e9178b5b876b4d88960756ed593d4c94d65da959a18e8529200c47c29e4a77f9c8c46e38d8ac33f8cae26285e2122d01b1ec6e6b369a46e68929a06e621296e9a5928944f4bdd2ae249949229a4246900f63b488e4d231af86ce219ca84ebe1310844920baf8265093f9189c0c2e06ef739b4cb2e86e15a3cacde54a80bc5b8a63994a64e55644607979bbc56c7336e75b68ca9a2a673177bb56ca59ac4d8a3393c88a1f28661b8f3eeecf3b72ae4ca3993c930e6eb69f2f63a9c8a25a5cbb22035b6d16b19ac4db0b6b24d2c76a72728c9c955b244d4876a0d048069dda72d98f662695b6364d0cc9c274d0890417d84b6065b001aad8b72649e0f2f375b85369144a0d8b2d365b05369144a0d8e7e068b4054a150a74014e653394c4723948b278063c94cd23f3412ce2133381f5bb53f9d212565490832117c834a04fc803d1ddf472651b8946737199f4625f118e3d250dbe27f888c406380cf400cacb0b3d367b1777b156a9f8f6f973395369943a11b34930b82ac62a7ba8fe967a56e892a12a838a009c7f39cce72b99ee623956a25222c6dd19cc4e90d142f50a44a6064ab60f7eb748ab72a8ce9e2a10a82c014e45339c8d4028e0a3393942c5096bb0f2e9e8b0766a3cda2f8f23b9cae65b48acc4b012a38a7d696c561228039e126e29b2d473358a2462915a429ec9de222802a8f2eaf036d97c8e40a85c21d0053bdd8e72299ac451b4ce6514896880c4e0654a85c0e00a77b9dc8a6728da65bd0383a1a5cad9eaf22896972ec912643df95bbd3153654c950d8429fca77b414c452a94953b8369e2c029b4784c0cda671488e8326c2934184c04da651689635084d09b3395c44b00a4b8da9567a7d245145421190193954cc422b24a051dce0a36330c8a4299144245011d1e656cf479c5667127f3d28de552280151ce467145a5368559c5622d4734a4d18542109065240108e5333bccc6a311688e7212c73379b13854714144f06f809e005a3cbcfd1e24da47158063c8ad4eb496d0cb14ab77acd6862a112835a04a80499d65028dde36b8cee324899622785de135ab62209b0d5e8f1381369949e47974b70f2e9e8b0766a3cda2fa4437164d65b44a4d08b3296c8ab18a4c4293022cb15a9ccc8a33227e8145200a477331998c63598aa56330ee2c378b0d8cc323d0b0f4273d09be065a37babd4e26531d85c25cad163b14e26732916470f69bc8ae2bb55ed47b452d0eb112c04a912a2ba7de997a1c8483ca0528079f127249989c62c8f5236250c8942e7899e17984f2114819e024a910d52b53a3ca2a170166b1cde665194b0aac89e0d83b58ed53b526d1e84d905637178095aad65a23a00e7739c966e29a8e67499aa6298c8e1789c4a0eb0362170981c04de6d33996f80db3b50acd23b44ecd0bb389ccc3b22ec63b136c05adc84993a10dc83ba06e8059e567289b166a5998843db8dee364b0cd1c2ab89ae222b00c848f6ef15a9d02b1b80542950166b1947051b1467329314078d43b47945621d83b72a44a8729dca722908a37991c58513c88e9103dcee25b296c85ad8eb3bac4a995a456845a0e68169fd67769c8a36e8cd62e58b1611581ae04680caa6c9e20c388adcbb688cd48b48aca3b10eb6aa54a912a2ce863a16a842a008c6eb9a3a6648de63678ce632250b1e293888a162811a033ab20e4f0753a1269145a25a5cbb0f62b57a8562f10ab3d1e44a902a0ca77399ecc52394673291c88e10806349ed14b412c87b196c045298aa2aa54d4907a39684f9e8a7369c8e46e58dd2362b0c9628589d0422785f2b683ca2e76b5aed53b38ec43b036a63a896973a19672a998a533919a4228da23268a4e27388aa163854e125a33b818ac25f2e5389b634b8dc42b00ab6d15d8a73b914cf1781e3d7819bcae17085401ce5479bcd8a3238a64fbe03d92f32b992e22b6b9c565358ab60154e951e8b3e54e9530b422d0053bb4e4f2c146d1132444d0f9c34d07c2168f7f925ce77115b05672d9bc8db6cf399a29d8a73397ca4a28dca2791243a706941674e6499641cde2eb74a4d228b44b4b96c5d879f9ba3cee67133f9dbdde66f2a9448a2b00c6e15a4568f3a6c43b00ab14a99aa32b284a9f9a4ca91ca13e8349ce636310b2e2b28a5e22985ae14284e224203254d9061a9c0c8e16ef639949b19dc0c5612f9729c4db1adc42b0b8055969aef7629c8a6389c1f1edc0cde54a842a00e72a24d8a3238a64e55f0149a1cae424f228b44f4b9644607b1dac7689da0965720ac44b00ab23a57285491d1d73b914d1663918e3738d922e28b24c5113c0474e81abca2b2367a6cce46ff77aad02672e96154d93c1ec626e748fcd1e772904c85b1aec46b30174a72528f2a1272648c9583247683da00ac7cd9e49c772b1c9046e25158c4364f0cfa32590a92273509944224f05961329018c4adca2264303ebb7ad9ab37a9dea42d28529f3f26ea999a55291c36509f419d009e3e5e48477391cb66ec9a084662f16ce56c94e644690aa36f8caa2a484aa0a4a27f238ec05e6ef68b36348ace2b2bac03aec9ca74a9094a225285695fa13a80c9fea7939dee4933108c55bab5caab29eca0b2644955224e0a36d8ce6591548a2c70ab54612e5815e
def c_m16_m_12 : Nat := 0x5268309809b4ca2d12c5cea32b849ecb22300c5e6b721819c4a62905cba1c956e15abf629581b5e92949a12a656853a13005e3e14f2f3bdcba68295699477909a3868cb22e389c8415784560c2803578764dd076acda0d641d8075e6e35ad539d2a7423d0153b9ce4d341c8871ecc707191c5928489ce226864e147846610c76fa3a9d1964a62b10cbe1d0768457955c10962550b53314afd20544e15a846a04a80b9fe27c69e6e51369cd133394ac72394895202c7b3696544f50a1c247005d5816c1f077a3dd096ac5a2b683d70756cd527544d2af449d09b40cd00f3e54f31391ccc92aaca091654525139284690924107029c067006d1d1c4de6e77195ca642d1449ecb0a1180156e0767a7a9d1dea54854c950093e5e689419ece65c5164a22b1328460900c7efb3a3c0bcda2ab44cba5787e329d0d66e139a136613995962199804e5ec59704e561092a4e48a990aa64213901523e228f37a3734c64e2235870ee1b1f8587e151384590ce4288a089680abe002591f85678add096a939a05a625d82b606d7b9565d4394fad2b744e162847a00d47fbbbce44a337cc6522ad456443110564038f66382d0cb62c2b052612b80de92c3a22e43b31ec02af3593523d2ab422501d3cdb8a68b91263f9e94765169c58715144ed092422901b401145eee32991964a60b00c7a15d1d52b477a55e6b0a85c024f3722910a409e9470516c522450895799101ecd6db5abd68b5a07661d95364b58255ee5711561193874a9d08d40188f853cccec73474886e1efc719199c54713e44590ccc22502ad461625d87c2dd05e727da3f684580525ea8971b522d946a250ad38664ca390b54228900ae3ffcf3f376cccb2b6cabf2254765e1b3386751626852720b7c284a08c48135037c065e53641932165a4d1683398ec662a7136994a239188b41b1b1c8dbe9eef678c42312b91c26026d3293c8f3c07b45e077315a0562158075c3d645522d4455067d299ba2668129c96663989e5d29328e51eac6cb191450b13c70e1758372082818ea442df459cc4cce4d1886e3d97cf2db308cca9b20ccb7daca2a7312912a34a86e9fba64e48c8a276842d1f12722b1988c632d1712592d130ac38f8d98c3248408c085901beb343c8ed03b20ec42b016bc2ae4ab33ac7525521d4674ca51c7461d12d3e3ccd58295a98b1b64667174b24c511943850c9c127031d4d9064c85be8b398999c9a310dc7b309986a657d90a2601296e4a591a94ede509d93ef4cb0930f4abd18b2449a908ce40308ec6a39428dd7331a8b0f265c705a1b6a866f192885c860e968385a0c242476045096687215c0767159475e957255ba56bb2d3ad485516873294a95225469d18544b4f377b91cb8726147111b49a222285a21284554b87b78b318cb959a3908cc05d8684599ca9addab6232b0ea7ba9345a13a80a9f9a67e987a3968cc495111427d0053e4ce56cb33c704219c46531191845d0ec439f06dc0cf002d1ecf792d9195bad645a522d46b517d38524d2d18464054e4f332cb8b263c7ab1b3c67f192c4d511d438b0cac2b50694810f01ad1f0b7b159e2b6aada1d6419970b591c9485a5122938764d1530b462190954074e5b3374c592e64985e1ee46c66199f84fd11743a4e0c1382cb06e412b0440cb4a30f92c4373b3a6d1d76b1279163c89ce28b716d48b3134cabadd2b29ac7aa66528cd49d3126569847254f490212322844d2011c7c59a0e66411898c3d38dfa36850cc94323109cd422f870f4195305ce12b82174b703cbc476e1da856873b99be3af4ab82a933854c95098079e2d073324b072b4d8e3268b24e5062c125046338ecc5b2b90d601d4c5523546551453ed4ee670a740108d09334c8471b3c66d193c58714944e91214450cb824e06c7abde44e78bdb84e673d4d951953154415015343c6f91b11865513143850cf42cf0a9424f06bc12b04151e4d6e25985642580953cd4c5525d46464e3530f4aa5117405cccd2c14ac91bb46d3191184e5135c4450e4c32460bbc1ad45969b338d9bc8e3908cd85b07c35ebb796de3b6e169b155e9394db526d44d4e1d33b4c1d2bb486d004e3b54e471c1386c5a195452d139a838d0c9a82c6a0ab425b049391785521530540146d32964a22d12864231edd8d3e26ed5893c271e5e2ee73391b8cae42cd3d9bcda671c8c956e1325b1184405eee34fa42a8f3b9ccc950053bda0a66ac55aa74c9948a390cd605115e59126
def c_m16_m_13 : Nat := 0x7b7936da4a95022500c5268309809b4ca2d12c76149d4b74139c89a601d7915cad71154554e5e5355484a5012919b42249005e3cacd04e31acb272b4c99f2224869201787b2c290a562829058ac1529048f411980e6004723dbc9b2d055a89128063cbe3e92adf4b9dc65e6d153a0c5a2b0d2a3cfe077115b255e1565b1d3954852c14ad55a1948051e942f143818aad85a2203e12f47bcbae47b8bad44b01ebd7af12b12b29dea67a91ea37a4128479f1255e942e477915e447901e3848c9e2c7858ac14480fa00ea3dbc1b2d25428d14816790f26ba92e8f23d77b94ad12b1d6a54fa17a5626d2964e56495564248a1a1c285a229082c1506a8031e1e6da68aad40894133c96e1ebf4f3f8b79b6d96a348548612a0522502732d8bc5a230328031fbd7915cf3724da2b603d79b4dac9aaeca912a12a8268c2a02b1d2b4ca45222c85b201c7b516ca4e288b4449c07281a0a701cd5b9624d9326b0797bb71a4ae5022d0ad74149a0c26026d328b44b1f7f3f67923f178440317fb7d4682b753a651358079f9365a5ab5062f00c7978b69a4ab51a2100c7b2de8b7935e277535d077255c44e5bd569559dd65558f5607539d4874334ac8229b488d214480b1d9c6c70c9c227071c0f102988005a47bfcb6bb0a25060d03c961edf5d96c6874083c13519c21e5e63b922e22b84ad52afb7855ced0eb22a9ce8029e0a63295eac92924a0921c58e11283e110580351f7578c5c91671369c09a6b4da2425ea196566589d4ef52119404e41ccc45e2b578a8a629c4a2728178951206c65313942a5a0910822d0719819505140cfa001896f92e1edf1d3e8289438ac4b511c04f07b79f65a3aad122300c791b9e2b7575c957015a455ea57295b9d68f58e54d95295484a4034dc52e14ac92ab4a750d9089440e8fca364858ac15785120e8836206480ea8f8353ca6cf1dbaa6ce44d328d4b7dad934b5352d36b3dac76a63529334a2d970d458351576509b10a6c404d0d8d416b5053611d8399c0d3501b6033528c0f26b3c15cee7b9114e2572ff6be7af2ebb5ac9ab15d29cf4a47d2812966a0e28029b9a58371597c50b929242271021c3d88d8a173d059141441018fc052d00d5cad8da0f2f16d34956a3442018f8abd8ecf2273aaae727392abcaacaab14d2baaa327282a5f271609c44271013416270549c07270109c032723e0af6f97a8ae72b90ee0d96c4ea5d268d2a03a12be52b94ad5229468b4038ca2cb0a94265061408552e1ebf22b9fc85596c4aa42a82ac529500e1628560f032ab1384a326c990f2f76e3495ca045a15ae8810f7fb7cbe3e4f1733913699456270c8441a018bfdee8b415bacd1a898f6313c5ae4292e2ab74ad62b24ac4cca74d294ea4aa8a6a16a7768d9a312636989a5d49709c593957e53d90d1c41a06c6c719542c90aa42466075409002729e0f2613916bdbae6eb72b2c8eb17129eea627296ea46728d6ca28a75699372356892120104672b18ae5d2b162e5639556c53b91d1c46890a240670d904322b059ac125838ac092b0116a6cb00a4d061301369945a258f6f26db4952a044a018f66bd3e5174791acc3af76db56ac9ab05a916a05a72a6639612565942994aa14c8133389de1f8cb41a5033407100351e5b7425c85a70169769591694f3521a94646512543b4e6d105a2c6cac7e28249932024665a13ec3e90b9a82db0acc24908ec1a4601cd4b87b7cb90559154da2d0151852e5628851bcda67328b141b09c7b75e47e721d9c48e6e269905a5bc568b593696246541d4c965197940b646751132c258ac82281088d9222c880721bbc6c7e193c4e9a0c9982c660aa0826b065414704d40f301f5591466b1321e5eedc692b9408b42b5d1621e5e0d9682ad448b4132b126
def c_m16_m_14 : Nat := 0x3bbabbfd215098029ee813228aa2c508e3d3e3eeeaf4395a4c05928137994ba2d1385634389b1d2617098029dac5379b4c8a1681e3d26d5db40b4ca252f4ab49ac66a43127e699fa4668c9a2494889a1494849a01bc7ed9f6e7b3119894643b188a44098ee6373b0da632510b8a162d054a0e25030aa5c3c7abcce56933f99c05f6f764a04c65d288aea20f2f8f57a09651d8855e9568552454274fa53314a95185429d08540108fd7d69ed6762998a64a9896542901e3628c9e3128b8a2893143850b142b1087155b878a5aa9653d7ef5f25764a527545d50a53e4a4dbd34942a508f4074fc93d928cd73174be4a2f24b4f2312880f1b2464f173c2c9072414950258126
def c_m16_m_15 : Nat := 0x2d34184c04da6512836353a385c059ec53699e3572d03133a2c84afceb7d0e7ce945a13281ca02e7a39dce72b724cdf3258ae37290c8a4288899615871c018dfbb54d4d42d340b4cc4b292c84b00d4b17a9de997a39e85fa11280351b9268b99be62b98123f78ed23978dcf4324b0c522c489de262d08ae117815ea78cb0dfe8f3b81399bca24da8c373a87689580559612e4537598e6328da01895c8e1301369949e479e0391edc3b54ed4db44ed021338ec83b02ab47ac4aa4fa84a99da30a84fa06280399aa6078f4e3b28dbe3488ce23188b962bf89a2238852e11b80e2a6c830df3b552d441344a4cacb166c04f2fc8cbb7ac4ea23a80a9f7a15680371e9e772b1c9146ec9994462a8fd23668cda32f8996134838a40a3814e895c2607013699cca4f9e037fa3cee04e66f28936a30fe2bc66eebbacaea2b7dad54b512d16b38aca3aed2bada64528039ace66390963f68ee5d116ac547131c2b30934230a680168faea6eb296ea04ba018fe6bbaaeb3b556d1ab41ec0eafca4a44a466854a10a7f295924478fea3338c962b210ab227384721028148c003acf2d83cfb856a15a296772f95b2d11528547610a8059dedc53314c671b2467325898e1f8d43a158f6e568f3f66ad4ce1f980930f23ba8edf5b51ed15b39abbdac4aa35a88a9f5a71a8ac21490373d24ccd314c7c91da46c4619d45cb15bc28908bc1d105c40c55361bfd1e770273379449b519064093213f91c7602f377b459b1d5d1dfe12dd559dc031f7c0d7656ff44954473005a68329809949a2506c6895a1c0dbec7218cc5604a80bbd9ecc51ecee6f36289e0d00c6af50ace2b172a54a1d0874014e65391ccc5311c673228a0a23c8e1a8568f40ac03adf6390c662b038029decc71bcd8e3228c64f262832158d55b522c43acdaa53a562948a38e886a14e84a9cd67259b9a63398b65538cd632b8a0e233810e023a47278990d43b3aec8fadcab47a9dea33a85e955a108480251fda7b89e4e775968e4448df633e8c96316899e248b3420f05355d87265be76aa5a89668979a196711980da5a4544424c9892bd489d0a940a5005239198dc9331a8c0b2a9086c761a2464a6151584cd212643fb05440ba442d34194c04ca4d128363509cd1ab396c8ab17ac0272fd6b75a9568059eaa77e9c8c46e59989c6058c961558296005a350c4d12933aac83b022bf2ada6b1fa84e9f4a50e8421202672311b9a663918aa6038f62379b4462711ac2a7072414501e40135061bf96a119804a5b9d64958ed4c752bd3274acd211471d14542d50874064ef13a3ce45e33178c5f30547671bb46515384220ea829e073a37dedc7b50dcd1eb00acb1ea11e722b1b9e663718fa6078d9e0e780dea0c9e2642170981c04de6d33996782c4350ac02ac7419c2a571d8ac05eee4537592c15fa74c8a262ab624ca32c02d36184c04d261048063556c83b14ac03ad5eb12a84a84aa03a7a39d0a72399ce6428daa32e840a077800a8c4e06570376b94ce4f9803f8eea4b50ad1e0157855c955f852a10a8039ece7929b8a54a2247a51d9455152844a0580151d3c4d6606f1559ec432586870369a4c2150253a5926c519942100c6a7472b80b358e6527ce64985b6cf09819b4ce0901d36419321a1c0df6bf0980b7d126f3295c0317faaca606772e8841726879f9fbc76d1d89c0dbe9f4454ae11281c024ef664988e5bad4de6c719946490f141d0bc7b72b6d8ab953a650ec9a4986fd5aa5606577559ad5cb53ad34b4a91909540118fef3bacd4531547e51bac675195454513938215075414b53c149a0c26026d328b44b1d5d5dde12f744954571a3c4dfeaaab409dcbb3985becf1d8a9bcce1d0ac79f8bbfcebbd9ab74acba4993216da3c26066d3388c134d9064086a74349a0c2e130380b25826c519142b11c7f7b8aeacb68ad58b44ebadb256ba43a892a04a7e29b5a1166e39aacd33157d25b895a6f33991c5d115242a7099c22b079416501254092215faac26065d2b82c031d4562157fbbcae467d3a9714291080156e079939ab5683a99c4e623a980c25a939484e4ad50a4e42139015a3b438d04e31d46d36199d86536131d8484e0ad421502d4064e00551edf36b88ede3b556d08b3a2ca3b01ab2d3952a542e036765999a36a8cde32a89a222387da0e782caa04350ed12b30ac42b0780548e10e77b914c53728d8a3238a8a279115221261d5d5dde12f744954571ddd4dd602d5509f4133986ab5a0d64158a560256a950e14a81c034ec53314ca520146cb19ac64b17144f262890e1082c071a8968f416c45a44a8c2a11281bb94d4533d892379b2c649112d2207372b6d9abb56a4d0ac79f8bbfce99c8a3f0ed8e4085b68f09819b4ce2304d06499361e1e4ea70265268b40b5185a6c309809bcce0f03d621a15602d6cb5a956655813942b4fbd32548ad0ab422d00623caceeb3a74dc53414c55282c884621146dd12540954727676b9dcae28a80bd94e36cb25125115c7af534f84b1d026310c726dc476a139947622d8042571d4e7529d40742c508740108e87371cd07332cc4730dc837191386071313848702c401145becb2b809949e0b00c6af53a3d0e270369b1bb14e764b1d862104d0612b84c0e026d339949f7c1104893c1a0767158a5601d4654a952180bb5cca66aa946c71994505131d1c876a45a2b68358875a1d2a7453509d40ad00d3bb4e4d3634ceb315c8071b946cd1a1c651189c2275881aa5651563a4cce32fb68aad0262517154f1365185b6cb0980bb5ca8940d6c169b0c2602e970a250358865157c95dc567b0d2353f54d3d23854a13029406cf2d3bb4e4b3724d453344bcb25509a3e28d8e329714545072414503151abd1c2602cd629bccf1a9d0e772b7fbbc2e066c519145d2a8742b6685f6eb69b0cf66b09809b4ca5d2a8742a0d02c6ff54ac02aef65ae2a3ca852a130053fda8a3748cca32289a371085151a9c02aecabad79d2a542e130273bddadd622956894128ece2e2812018fe2bab89bfd5eab22548610a7fb5daaa13e28aa20502940993c3f8ef34bc8ecacadf6c953252b347c508b40b50073bd4ec5371ccc931946c719dc6510dac1cf05451ec57377caced995659ac514e762296a974a9bcda4d0f87153c9261d5e2eff0377b3cde12ff77aad2a5d2688c3b4d9064c93c16db2c2602ed72a25035894613998c2602ed72b75ab5b102581761c9d4e815458cc5612cd62295a7d389b4434b9181be96e55b456a179a3d65179805a5f7d77b521694714dcd2a42421a900ba3c7cdc7a33138c492b14ab5281286f91b18869519a464ca189452713f4491071418b051281275641e1cee015499c2a6af57429125d2828431fcb7b2de0b689d81f5f9d5c755554e7512d4294f9d34564c95085401cee73b1ce53371c94522746cb1713856514144e70f9c3db0b14271051d4086e72b6daecde570053c5ba64514c9e3904d641b9cee01548b51e856a0cab5287403cf97229ba64f13b44c70b2c26b094474b944
def c_m16_m_16 : Nat := 0xcee062b097cb94e26d8a4d061301369945a258f14b98ad94b396cc4b10eb52a7ca952a2b0073dde4a713998a5128fde3d28d6509101400d472754ad44b30ac02a932385c024e85331c6f3328c922a289a47102a3478194c2dcac7379365a2783c3aa56a7478a5601d3f91c294e4533146e51b4c8a2c91144300c6a3da13641d889604d6ad4a3d20d42250133d1cee9399ce4733a4c8d229c6ef19b464713d4473001d3606f95aa765720ac02a80a90c7617097fb04e66e519946531974b0e2788954f07a1de5eeec15a8d682d905621d80f58bd4cb5195239471508b332c6d91a34632b588f62128516113838a049a8326c390ad43b439dcae015425429500539146f3528ce62516ca64c50a142055761a8560153b91c4e16f572b759a6d329348b4886a9da8f64158bc09ac8aa54a130073d14ef72999ce6678da6470ba400544a6470b809bcca4d23cf01e656af4380552952a7482d1c542950093b14e853914d05332cc73628cca2691c54a002a3c56d533351ecd1513315cca7b276c18b01a4a429250d49125211a480d9c9446e251a1e66330ee6ed21b746af1944862b152584e8a112784390a3c239002d6207a15bfd4e8f40ec03af36cd525546d50e716992a44e902a13e8039a2cc91d9c6f36a8ce629171c47310c51a11c82e06f536419621ffeee8f027f2e88c0317daec8602752a8a4133c879f2b459bb357e6f0ec7bcdec5791dcdd47b44ace9b009cbe5accaa66a91e9eaa4568e9a02e59372ccd32dbcacf252c6f31b4cca32f88aa0e282b6bb4930f79bcdef1bb816d15b38bcca9b016bf3aeca4ae8a54e855a1268039fc84722979a503919244490ae3f58eca37290ce62b788a28508141d30511800b5761dc97515b496a7da296725804a5fad4cd4da52a548dd12942c4f4b3bdc966e899925baaa46d9195c549135c45b0fc416902951abd1d76aadd6a8ac471ddeacae46ab51974ab3c05969b3d8a9b48a350ec7b78b3f8bb959a370fdc049875757459fb356e5d11c7b7b92ea3b70ad56b462ce4b24ec04afb4c5512522747151654014e566297a6e51b3c64d174454913c8ca22287d6116838a8eaea152384c05bacc51948e018d1e06530b72b1cde4d9683cdadb6b536d1db389cca6b01ab2da9daa66a45a84da03676d999a4ad8d8cc3327099a223307f60f6a3dfcc56d72cab2cfdcabf379194350e2a4b24c38ba85656ef6c557154da3cd64528ec22ce4533146c7199456711c8a3714482ca01d365b17641962489021bfd1e770273379449b5184fe471d80bcdded166c5969f21859bc8a2b00c6e1dabd45b4799c0dac4aa4d09d23d441d08463f5d0e72c9b96664990e36250d64d23c85620700151a9d1c2e02cd639bccb799061aa96a5d90562f036b15a99e84c024f453bdcb667499ae36992428f01ad12b91c26026d3293c8f3c07077f91c0d366f1984bfdded1559ccc65d11d3c4d86a7470b80bbdca4d23c7715b5cee29d8175fa53c74a9d28d48b52074560127259b8a67399a66238eca3758da64f15144470f941c95b81a9d1e7703579fc8e10a80bcdcacc51dcd8a239147f4186a9da2b659594560157e95da54a54d152854515093404cfc73d5dca6e4998a6228da632b898a22285e270e5828e8d4e06470b72b34de47b802ef4d9bc25fec55fa069b2788128c2ef63aed595499fcae2b0a5405fca6e2944a4028e4a172a2c5aa7d19d3e54aa51c5469d14544df0a7249c4a6e4992c15f2958a4ea55012a4cb62c0393c5d42b00ab8c21501722998a56a84d8a328563cd2db4b64ad13b38ecc4b10ab52a88a9d2a54e8abc94e36eb3148891eb46b2a78892152800a8ecf215c4d709599ca8b112c08a9d6a4ea41a85ea12280271d9274f9bad053364c79224482b2034655181c59100551ec56a95a1c0ca9521852a02ed73299ac651b4cca2688151a8768f28ac43b0780548950853b94e451bcd8a3238b0a27911d6207b78fa3c49949e2b00c7b149e956a1e982525ad5627a4e9492a7a42d5089e40278ec7a3945876521a9486652189484f50bd42a5208948205256c1abd1e27026d3293c8f2e878f076180ba5126b05d76589104f07df477fa2cfe56dd66add125500c7df537f90b5d125f00c757137795bdd565504ce81efdad9e7ac74e93c2b1edf3ef72b458eb352a6f328d43b6f9264f07dfdfc856a73b9455feecaa3cf6430980bddc8a6baf148d409b945e50943a1500d761dc7751dc9ce2b292c42b03445501d085405b8e4a3912812e95144c511241c703251fc5772dd456a15a2b602d76755152ab421cee7391cd452a948871f145cb152c285089420700151f7eaeaf137faec8e02773a95caa2b1482c133c87b7cbbfdb9348a1f0bc5b6cf3d9b9bcca3f1adb8499101f69752dc5db5b55ed14b04ec0d76ab3eb4de412846a00a7639b9a66896e6e719b454b113c3ed0ac3d2ac4912043d56f33bc1eec7b92adf25366ad45b46ace8b30ec03b2b8ea63a6ca903a10a762910a37450c8e3138bce2ed8b4a282f09de132504160aa810a002aa30b5d86170174b8d12838f32b44ece3b30aa02a74a95c55e4a71b7510a3728d654714142a547625c4d654588d60654f35212920f42909097401a8ecd3a128d0933108c642225c831204464461644017468f076ba5c8150853bdd26c511142710c7b710ac03a6f218529d8a7239126e514c8b7007a55e0f6a1d81d5a9d62f53bd36f4a9d21d427500f3e3cecf3a9ce4563274ab520746950a1c20f56c4413c5187571377a4cf953585c014f377bb5cadd6bb357ab742c5deaf2b85bf5baa140c6a7477fbaa25065f2ac881c5dad962acd5e9b43b1edced367ae54a9146b76926519025806af1763a1c215005385826c519142904c7af50ac03a6f0a5405c8e66291e6e5194a770077f7f80555e6f0853914dd5e9b14551ac7d9da8768959c762155474f9d2ab48350053d1ce65351cccb1b944e711443c7071d399021ebd52b00e9bc2150172399ca479b146529c68f136ba0ca950053859664513942901ce61e05677178075feaf3d95c86170073b5cee566397a6c519945c50740ca8ef7bbbaeabb7fada4b53ad1eb13ac0ba7de8a7a12e72251a9e372b0d922fb8aba27788ba1f486de1a2b2c42043d0af0eaf00ab5ca9520542950073bdc9271b39cc8522500a3480e36a6be5aecab65ad72b27ac52aedaaeea74a6cb495ca1368079fee7359c926a2319ae5f796f256a92b644210bd222b809aa04b02d8344ac44b012bb3ace2ab3a916a3d0953e54f2d3854db512742650053e24e4937146dd189c5cf1594527109c36d0a2c08501c062a0c3dfc5dfeaf2b905606ef5da42a6ca8429f6ee534554a4a28ee625171c22553c4d8526872b9093c8a2d13d2e511184c964
def c_m16_m_17 : Nat := 0x2934184c04da651689636094d5753456ca8b00dcbf7ac884b16a95b49057229e848b2052807d1eb672e9a22676d1996629981e5288fea3b28da34328509d2224d05d6c0e7800bc8dc3b50ed1ab38eb1aa98e90da109c7c39b8e66398ea362708b614380eaa0c353a185c0d9ac53799e600fbe8ebb097faacaa018eae06ff2b6ea24ee23b70353a0967714eb12a7f19842a02e565b14f4a3b9b9c6b224800a8dfab54b4d427341acaab236c43b011cb53ac8ab16a9e290ea31a85ba109c8039f5a72d998843b270dd1c33d8cae3038b36272895a2247042205ba9e0d42d344f4d02133884cc5b212c4232c7e9fca10fc81aa0367349c9a7139988c643988943dd8ee63788d92c3558cf628988cac22688560e680268e4f1f512cae47034da4c5610e81c014cc731d84a409dcda667194b0a05824031e896e751ed06adf2a5423d0093914cc9319cc49284ee6e51b2466718a42095104f10616fb3c762a6f338742b4086af4789c09b4ca4f23cba4986a2d9895fc5626653f54ba3fa7ca952124168a6a24a85c26d0113db4e4523744cc93134c0f2f94b692b7cab125513a40f8d9a3328c24f222818eac0b62643baae83b54ed1ab00abcd8ad5cd4f9d37956a4168a7a06fd7c29e0e6e598a65f396eaab1f4d8a2c68aa6153845e0658171e85792db256afda8568a5813592d4cf523541f4ffd3b34dc5205453d0b140a4c852313cc092dcc6c461994653176458f114c3e5089181e905c5499221c1d44b38acae0257f95c8950894024fa53ddc926649466c919244922283b1ef76a5da2f65458115fdd6846539494a951e78e986a40a4884a112c802b1eda72b998c44068fd23bb8dc943538cc8c31888cbc142104aa0eb800bc8eae8eff096eaacee018bad76470b3e954560398039cae62b952e49b816d04b3b2cc2b29ec03329084a39a54bc902a10bc812a0174722b19ca4662119166298dca36b8d3a322f09ccc0e782b208280fa00ba35494cee64d95d53c541b4ecd3654aa514b4415085240168fe7361cd4f3414cd1311287291bcc6711910862f182c5d513ac1db02c54f06c9da276671099516045484e51dd4074f9d3a4248dd144e421d9004e376cd97345ccc62312c72b1bac6c561ac46971990854b11c4444207108147019c037471bdc456a1c9951609494c4252682e9b2a409c8453204ac80d9a8a6647191662350d8e4332d0c9e3148c0a275888840ea814bc0338052a78830a4d061301369945a258db6b559cd48d345ac0d12fd6b23b29544a09a54e8a7a10a480451cb447069a8e675119a646088ee6ed1b1186492112c3e50ba3828f08d41d90010912185c26066f3699c8b3c0677031384be5ca7736c6e750eb2c815098129bacc71b4cca2228031a3c0cae12e5639b49f2d16414da3c26066d338a4474d9064c910499225885268309809b4ca2d12c677031584be5ca7136c6d9dabb6a239a2d68559842651d80425aed635541cec7399ce442386cdc73554d1533198c8d3154c070c9c09b005512b90c26066d3393c8b7c07d7437f95b7d165500c5be9b378a99c8a3f0ed261ddeae2702ff7baad47165a3cf63e6d278d42f498ba1b6b67458975ff55734f4d2246451509740ccf6423994dd6648dd236f8cca2e7888a41f586d20e782de0ad061beb6aada1ca2aed6ae4a9b2ad48351e542a5085401cfb76b52ccd6258dd63368a92275888e1a5838a0a82151f476af45ad09b30ac13b02abb6a996a42a462906a2a6849a06e8049f9676a9a8e66210ece37e8d88c27a869e1485140c502404e8d5ab526ce4b29ac48afd6bb6abb3654add0b1421090333d94e773924dc93358d662997e7cb1b3c67b1954545115c1cd052d639064f1021abd4e8f439dcac815087405dae56cb459ac5379b1467222ab12c899230bb0f4e773380751e80a95c8150893f5f2e47234d9227911424508ea20f26bc48cee2f3472cecb00bcb7232d0ecb26ac5a9f23271a9b2f210bc80471dcec74231cb26ec900bc323b0c5a2b230a0ec1fc84720ec818ec052322d34190c24da4512836357a3d02b3391c43b036bb1bb1ce972b85bad562281201895c8613033699c9e45be029b4585c0cda651588e910c5e26070177bb4ce658db2b45ad031331ac84b02eb58a94e953b242e8425201a7929c88470b544c8b311386c4a1ab44e76115c287021c00b46dc5a1d677212c4313012b1d0bd3f9d4a562919a29684252048c7929d88473d9c0a6e59b1e6a3990a6248f5a36230d5233e89962223051e00d066d068f076ba5c8150853a5926c511142100c687132b81bb58a6727dc01c1ddea95947606cf63a6cde64a8cc25fce68b0554a409dccca2c389209a6c9e0f14b7d6dded9daa5651568b58255875566b0934054ed72b644d45202c7a51ab4671189c4450fa40a901a5589761e8626af40a4c44b2e348524ca530464ae5086240a5006a3b7ce44e38da8b4602316eab445900e36370ce2302d09e62290ac29f081c004a56c1c9ce5b222c44b012a64a826902a3308d40ad016e4900a3d58d963368c0e2e4895a238224011478159ab568fda072671d967644d88aa601596a75a352a948109187421b902d40278ecd23ae4e7531646cae1ab4667e191b85d914344b9119c2a56084d4407835ab1683d9c764158a9623d8134aa5205461d0874024ed339d81a36a8cee3248b8a2b38a0e27388d2046a9b0d42d346ad0293308cc4312c6aa75a7ce9423229e8445204b47c89dea72a9a9662450fca3bc8dcdc32310c6a27230888c147828a008a4409bcae2b097db9db2c5ac03556d15ac4aa04a7f3ad4de64a952a0526459892609b14645173c5528289ca114814aa44344ad03b10ac03a4720545150377bb14d8533cdca363898e222a354ed4eb43aceeb15ec4ab01e95aa108c73a9c9e62a8d8ac3338cba2978a1e22232c70e43b816d45b20ac4cb022a73a9569b2a54a848a04a8079da26e29862415900a32a8c0e282899e2428896057800e8d5e8f43885606d7637629d2e563b14420f895c8613033699c9e45be0880f52b88addeaf20a9b4a330873fdf4e6ab114c13b98cba59112810aa6c9e09bcae2b097db9db2c5ac03c7be56ded365a8c21d0053b5c2d87201c6b33287f5897651857eab0981974ae0b00c757137795b55127715db816fa6cde2a67228fc3b1e7ced963eef4a9b42f2e926409324606e72b6daecde570053c5ba64514c9e3904d64169a0c861261248a4031e8978919a27668259c4e66357f55ba54154f953a4e4a9f915f40958f6d3cd4e31371d8c9b31248911ea46b519958515139584510fd4006e47735c89a666d9482601a9486a501392bb486d19b4213903b401a8e86a376cc84e31ecc4d30b486d201a877b196c54d141a84e4e12341cd031380a4e006d1e936e7da2ae682b980665b93962a24d9692aae4832902e240138f85a3ba58e84e331f8c6662b1c77f1b2b8653184c4f46131982e4e0a93823f00651e8f6afda09643d884a601d6454afd28b473d0b34234f2b3a34e733944c73314ca8f1c4cfe32b8a9a2391340b91c38fa3a2c859aa9278aeb10f425378ad5213432cc2acaeb14a90e95ca53091403cf853d94e571a98f2603958a54a23c8151b3c6530a89f2143847210d6c1abd1e27026f339348b1ec77815a8b68259dc8ca14c251b1464b174a24e50a1420759a1b9c4cae02f7639949f5907a7c3abd19a4c22b11d2214ba0cae42c961aa54758070f474190b25524b15d625185cea32b849ecb22300c7ffefddd52b037855d6430253fde4a51a25027c517c40a05cba1e3dc2b439c55a1543952a10a8039fca792986813528cca31939420747a55c957015ab9681399d1653569b1aa96a9533245a8f6a0527ce9d2663c988e616958e51290e1a36a8c96277890e20c84aa109a3d3e3d5e0cd6611182e3dbc7d5e8cca4f1588e354ad12ac4aa52a53207421d0174298ca3638ca4d22385ca102a357a05676cb2a74094f976b114665139c23b80b628c3dbabd02acb28548ddec452a4ce4c50863d3c896a95a316873b4795ba41a89c29508540e01e7fbb2ce8b395b2cc731ccc49191c4f508b57985b6cb2384bb5caab40d6c58162489261b9d1cc656dd639549f591764413c4c85268309809b4ca2d12c72f83abd0924862911c6af1346548e04a80bbd9ca66a2946722c7215a25681b991352ad3f9dca94929548630a849a01e7ab9c8a6233181a3f28d9a32589c9426c851eb6834363a32a572384c05cacf60aad126d278a6b60f4ead5a135f954bf502532d4a97922f429d02463d5dd272499f6644989a60b954e5149166d32b8ba54913a44cf10242a50a1c22f04154886a95a1c52b034a54a952180bb59ac0528146d33289a4654689a943b4ced2ace4a1a923b486d19b456d086a40ed009a3f9a8ee6a39268d9b33a68c9b3133865b139a823b5885886ff2b2b80bc5b66527d645806f95aa5668b5a1b673591160156856529193a54aaa9204e4615084640fcfa93d6cce663111865f189385091399848911fc41f0aa423b001591aad6855987657016b16a8169fcadd1580d9ca66e399224458d963438c9a28389f2222851600c6a7472b90b3d8a4d23cbe5b06ff2b2b80bc5b66527d645186f95ab9654d907591563152e80a9b2a64e957a31e843a0167f69f5a62398164068ee66d192c627173458f1394487089c0a953c4c85368f09819b4ce2911d064d87ffab2384bddba2b00c7715d456a95a3d672d8055fcd76f5d4d5cf55cd2a5e484d15d423d02b4014ff7373cc4b202c7dd1dcc5cb1392845d0a2c2242077416b001579879fb92d5ab47aca232df2b2232c52a69a8cc4a23a812953923de8a3521228049df66e4989a5b893be36330ccc4272509be22987e2128844a40e2102e14547373b4d8eb152a450acda499024b96e
def c_m16_m_18 : Nat := 0x5268309809b4ca2d12c7b1c9e4ae78bdd5d743dc9d5ebd6c565a95965d58f54e56521c901d2c3cac562abc88ae213c80721b742ef09158225607741af019c8007247772b4980b752a4900c792b9e3372119c06a5dcd6a6a589194e6a5222947350cd3f34acd00462dccac7a2aeca7323ec88561f4c6c6a0bcc2c460926823b01958007a478fbbabb8d2682ad52a54fe2d11c7915e35701576b5b3d4eb523d3eb402caaf239488b1dac6ab0fac24b089406f002d5d96244071f834fa4ab5562511d3c4b9321e5eedc692b9408b42b5d07df475d84bfd565500c7735d46a7215c4968a57f75e156e55a15629526d41f4acd209426d017377cbe52a9489f204477b175c5450e142c460aa42650911823108140135b81e5eedc692b9408b42b5d05268309809b4ca2d12c7c7bb65a4ae52a2d00c7b7c8ae8f2157fb7d8e9f4052cd54a47a1142d10283a0d00c7f15e5e42b8b69b12a9b47a1ac94ad44a1d062c508418a00d061ebf1d2682ad5283c0f1e7ecdfe82b3468ac2b1ede42b876e559696ad43a15022711884174f07955e0b73939c8b71556d55a5563d532d46b502cacb29548cb227481d0b2c2a4e08ac20b01f51ebeadce9abf4089c334f1366e1621ea579957fb93a9f43842918a4028dca168843a1450463cbc5b4d255a8d108063d9ef2293c3ee44f2e5eb44ac88cb1eabaaa42a8c9ca02d228a84b971e576958a4516930a42f900cc32b8c4a1633054d413282aa07e81ae05680f709225d87879b69a2ab5022504cf21e5eedde9eb9408ac275d16e1e1e2da69aad44894031edf22b9369b12a9b2a54814c452a51a4e50b41206500151eca67565c87a6fbda2f67701ab76ad16b25ac54cae2a9a2a33928b408642968acb29158a05e271c997234484762034645a18c44fd0bac2c5a0aa681eb0494086201dd5787b25e9f22bc0aea3b91ab25ac52add29546b5035145421cb1564948a502910e4068d0a3238662e70b342a709c3ce09831c08556c1ec6e7acde4ba72579c4826f929646e58c995ca656cd51d53cd47025012908962e4cacba289b8a09623178813a1acc646e17cc4130c9282f30b3782b26062c14a603a595d9c21e9f2df6e28d408642b5d1644c9265187a79365a2a85022d06cc2
def c_m16_m_19 : Nat := 0x797dce42713dabd685591f5ea570e25bec9a4ad4a9cea621288849c95260bc964a54948cfa109c7f39efa67899b2552d100843e78dd636a8d123278ba342a4309c9415a8508411e8421d10538800c247b7dccf71bdc4f64bd78f5c3496cf591e94c5a51fd445a4e4a9305a4b7d185a443d0896403cf65a337caaf1f7c6cf1a7c645a1734854b20abc285a08968205a071681496027c009647e4dd93725daa56a7d92625edd70d25b11964ee531c94686511c939664c2191872441508a640168f6623324ab329dc897205c7c721dbc6e91b27865f175f8545a13cc4d30aa4287208a582052074c1522021400ae5764187479fc9e22b30ac82b0365a7d31547a22a7318544e23085371ccd63a2148071dcb8a2a389e2b0a834120074741b9cd57225c4aa6e6da4566289909a5ca565753e991ca4fa89549d6a72e8c4722494856a10bc6e6d198cc642988a50a910dc406d0ee62e570a9b415b84d20e6828cc07a8192004f2910f2f1673197eb7442018f2f3e631b7fb5456018e7e6ecb317faacaa018f3233c8f4d82b3226c0232f0d4b74ac8d4a72328a69dda708c999a31148599ff67bd9e8ac5b35141244490363f350f8d43b48da632989e6155f0112003d2da0f63bcaaedf39dc8d6af45ace3b01eb44a8529c4a30e8979fce7438ee63568c4e2d38a8e24387e2b3083c0af003d1eff22b70accd9626f7409f4eca1528171e4427745d5173adb876aada27671d9bb651d81153dd3573d2c88b1d9c6d1171c5642152c4f10a9581c7056c00b47f35e6b711db296c2da45673d73b24a8928249fce55294e9e7221c7eb1f2466d172c3eb0a2c06b48e579021f07791d9cd644d7f35b9564753fd46950c5358ac24d00563fc4f6f371ccfb2d3caa728513240230d66339854e0e3828e8f6f99dce5669d91bd2ae4ab2ea74a9caa5528c49eda7a49c9255a93ca3e38ee5c515242a505140b007a912c0bb0f6f96cca9dcce30a7ebd4fca1588c00a8f2f3f47893691c56018f2db9dae2db736c06addaa7332636906a24cc7ed9dda6e4d1409c403309da14d801aac03cba3a2c0d9a8b368ae9117439f9ba3c4dba892a8063c92e22b70ed8db6cb3a54e14f65371cd5502900a2f2854a04806da0fafc7dbe5f1ee15abd42aa34da3c6e2f137f29ece553946a1279248a1d0a2a3cbee4cb8b2cabb016bf6af66bb6a8ce9e2a76e989a56e916a36e7f59fa66ec99d66659956553940e4098ee23a98c621a6855a14f845a0e382b2b703dcaf12b9d2e23b65ad52b31acadf1551a73a9aaa33a88a9c2a60a8fc4ad10b4014f653744c555494124078fe63b58be54713c90a157845e0a3ab125cbb2c8f40f7f915b85666cb137ba04fa7650a940b8b2d8e8f419dcae330971b0556893b954520b8f2baedeb86addab2da98a9f4a6ca982a552904a2be899a0267bb9e2672d98925b2954a4a7915244290263eb869e144802e8add26732b6eb3d7ead908810b6d1e570172b3d4689aecb00b2d3e57013293c56018fdf945b2b6a259055eee16b52aa74ed4e3d087401cfe53e5eada9305556443900e3f38f676d1aca8a153841a004a3dbb9b2cc5eaa13e8a6610f6f9f73b37fbd556a18f23b9fae2cb7399c08ad56b33ac62a3d16709c99aa6169559fd27a29c6dc46321cc07284c7f11dcd163095242bf0811800d5b84986e7674fa2aad425d2bc7b7c9ae7eb8b6cae42580b5fad765599d4494fb5384a4c9d3134a94f4b3bdb8b4676942a3f38f9e2a4869e15b842600badc2043d884f23bc3d9eaeb9cedc2b54b4b25a936a34a8929fea65e95c2918f5f3759a260d96f6555940a4448d9632d8a9e15f844ac003a910f3e868f0167a24de298bfdde57232e95412018e6ecedb4e54c15136ea8cfa5650a14039743c96e23b716cc3af4eb13a9ca993a54e8929fce7b2980e5b3954a4438f8e2e5840e005a2cb479cc6cee55158267924c3dbb9b3ccdfeab3a8863ccef2bba9ae2db736c8aad8ab25a9e29f6a72a954a34e8429ed27a211bb65b6940843e38d9a2f38b8e1525010a005ada204910f2e6e9f316aaacfe018e7ece8b396ea84ae2bbe4b12ec3d92eacb9f2e2ab726d96b232c54af3abb4ac52a23a6ce96c51d0a740168fef3d918e4d33bcaad2213880f1713850f0abc26d089c1fb001d1fbeaed74777b2cae02ff78afd126f2e8ac436587879fc5dced72365a7d0673318abd94dd5f295662517454ea4ca326caf2d8e10b2d3e57013293c56018f2e6e9f316aaacfe018f84bd9ee78b40ac0baf22b2cab5e9cea332844a04e7f49eaa7959b6aaf222c813dd8ed22d28aa21021000948b9d4e530938944560b91c29f458cc4cba57058062df659ccccfa7715886dc2043dbe5d5e8ef0a8329e0a4728da651588e910f6ebccbcdceb496d0252f56b72b2c8dcac3a88e9c2b266a98ca5ce898a10e8139ed67939c966e331456442d10a24038d8942ea8b162a330549405a800f48e7ec6db137fa04ba239cc3dbbbb7ce5eaa33b8863d8ad82b20ab72ac8a9929fef755a8d10a3e28ba5504806c728c3f3f1d0e46e4aa7d1e5ca91c4dfecf55a8cfa70513458a0e856972ec3db91a7ccd8ab93386e3d96f25b9cee6bb70ed8badc9cb23a8ce9c8a64e983a24ac7f89ea272896164c88db62eb856210270222b2c3cfcd9cc4deadf158063cb9da3cfd9eb736856cd204930b2d1673193b95c560bac4389edc7b49eb87acc8ca6232608c8daa25e7f7955e4078f1e3a38dde2fa8aba1c785de157844e043801e8f2f115b856668f3b7bb714a0522caa29b343dfb3b2ce5faa13b8ae3cbcfdfee6e36d98c05eef155a04fe4f1f88eb72c4b23e49b2183cbb85606c8aa7cadcaaa5204eca278ae9e0f6ece9b137fa84be018f6f9788adc2ac8aa7d36773854c624a7bb714d750a24ece2e8a9428508c036e053e8b1989974ae0b00c5becb39999f4ee2b10db81e7f25b8bb8d656e0eb6d19d459dce66f31952a33097bb734aa52850123f9f4f2772c939c2b113828e04d645b9064407b15e46a7735d097315bad6d95b056a9598525bb56c5595d4eb4e5d32944ad08d4034fc523db4dc93614c512e349c52018876b1b14669173c54d0abc2090514095004d1e477375ba1cc2af34f89c05f8a64b15528071dcca2b0ed2e1f9779229c45e6e179aa5e5eb570a25b11966d53979448a4e4993246441790c4641918f7737178c88a28dc808a1d9786e5e174f82a460833814e20211802d55e5d132
def c_m16_m_20 : Nat := 0xf24ba894e429389ece533288cb74a993ca38a88dc8f8a3aa8c2d22ae84ea01279b734d09e3124ac92ad32a44331008c3d78f2238c8c8a2ea8b1e2ae8a16272898a248859a11b82a20328015c8b3d1677193f97446018cee569f4755a8cf2719743ff81aec8dbaa33f8063efa3bfcadfeab3b88ef30bfdde57232e95412018eef5713817fbdd56a39748129c3ffa3aec05fea32e8062f773a6d165b258ec54f0a38285a2b1288edc0dfe76df4d79b4446018f6f967b3554a84f2719e0992183d8ece3b28eba3adcea66a68e942a40a8c2a20a793974e5038f1a3628c8a2e28a8a113801a8b4d167b1132924621d91c3dbe5b7d9e7f378ec55f6f33c9c456230480633b95a7d1d56a33c9c65d2642cb4f9bc74f253158063db2f29b388cca8adfab38a9b2a39a7f29c3a6ce8c3a2be8839f4a79231a0e55f940e483900e3cf8e3e3638c9a2d3847e0d6812e008af3218930f62bcbadce2b28abfdeeef73a72a8ca9aca952784c05c8a552944a3c58e0a2e2848a1182400e8f69bc96cedb2a6b76accab28a9d2a66a94aa36a7da9b2a60a952a3a28a4a10a7989c9a5e2970a558950a50490123c2b0e2e202846a0438036a4cbb0bfd7647013f97446018fff7747817fb7546819743f3f1df2a98a85c0de4a54a84b653002a2f77394c84f2711588edc0dfe8efb6fa6d16532154a84ee712791c56238fbabdaef32bcb2df23358ed22b3a2ca4aff6ef5315459e6a19e794908a3f88f2e3b48e3e2d4855214284921123018a03480328f6e56cb1d78a24f2018ce2ad8aa63a8f44547e30a8a39f2f3682956a1442900a3f28e0a112af30dfe76df4d79b4446018f6f967b3554a84f2719e0a72c0bb204860dfe76df4d79b4446018f6f967b3554a84f2719e037fa3bedbe9b458ec553a953b9c49e471588e3efec57afc8af1ef95a3ce2b28a3f9e147051acc62b112838a002a2df459bc75f6d151a262db4da3d167f3d9ac55a2cd5aaa4ca5b11876f32c0bb20437f9db7d35e6d1118063dbe59ecd552a13c9c678218932c43d89cf2ab59ad13b3b2ca272f96bb6adc8cb65accea7ea9b46d515d3e54f5537f49e3128a2d212fd7db9ece79e965255c9408c4488f08c384f0d8e3292442a4a08dc131021391ec6a721a9be6a652697db5ded6db539a94c6a513393c9a4aed189a451a90db3eb4f7b3c938d9b2a138a0b61fb4764e1c4d863b14ec4fb0b1382ace0934226a049a958918440795daa5674d94f5f7d64565769a6a25a7ca9caa6968e7a31a86c074fa53da4d853324a97203c7a51e12870f19645db0b44520c9821e042800bc8f2eb69f0764a04c62b8f28bb924d62b562d09b39eca2d2efea72b299ea37a7ee8e5a19a855a00ac7959e09c682998e622117124522944e4068f0843938c88431888e6152f04660c68266002aa72643c8dcee473912ca752fa2b62f2cc9ca747289549fca6d28c2f229b4862f2009c7d551efe7649b1255c950bc402f0f0bc38750d923388c9231270ba22448592159b032209470132a303df95a2cfdf681288aea20e7e769f1d78a8ce223928ba0f79b88dcdf2534494ce3732a6b25d29d2ca39a7c948e25228947c99e12c6d371549440250f4dc289898941598509411370012c8e2e71597b22a9f465471cf853c5467b3c285222500154187bf8b378ea8d127b28cf01c4d6e5db31691da27675d987645d78465c3564725394946524fc52a7471190874074ff13e34f1d3744aa722348171ef4784617118591121c2ad0a1c227e081c008a47bfcfd9e8cfe6f0980aad4689409ece65928cf00f96ea9502792e894031edcad963af1449e4031c5ced362af9509c4531ecb73209a282672d90825bab964425395946ee5130938b4d1092c82479b91d02455cf4b2aa0880b1eab86eb1b158648216dc5096132c28b08db8086e56e1e6d73189c5f6e15a47a67656c42592495c75390946724f9d38464c552a5471e91b9451b8f8722ab480561f3c7191b9085c56147c4d50be4284a08a180056576799c8408711f9a3f6736995163258095e25749594d94e9a51a693ff4745915f4044f8aa3d24f09a2afc81f1e9f878ba14444c5e0ac4287e08b680c9004191c48a6d1da242674a994625fcd71b595794eca535d46d64fd52c7475a91452435500f3e398f7786d19aaa4a28d008c3d3d0f25c3278a08c26d85ea15d850fc1238463c0d3831200a92b20f6f963b1544a04f2719e0a70b3d167f1d3d96446018b7d366f15399445609a8c398ae22b70ace2adb64b53e8f3f9c2a6f1c7455f0a782960a4028f4a282898a222850a112830a002abb0b2d1e731b3291c721b974932183ccbce22f355ad36b3dace6b288cc96aec8cb62f29cbca32326cbc966a29a47c231e08c64c954bc442f0f9a3d2f0e0bc2c2f089a152f045a10c8332096810bca3039b9fa3c55f2ab398863cbaba7c059e81328ae3dcae63b53a3ce2b2b6db23a9caa3cf951cb3e14f0534d44a4038f27337994a0e158a444a003a3dfdc77325c496af40ecee56ecab27ac4ea38a7ca9c7a3b68a3a0ef8f3c24c951290123c58ee725172c572828992163851a11883212900254d9061e5cadb69ca8ec514f1409e4e0a152813461b45d16c
def c_m16_m_21 : Nat := 0x3dbe5cee569b4584c05b2d144a04da65048063d8af22bc7dddf2b479dca2adb5d9cc24eca3828ca632d94c722a70541200547b35e456f95a295dedeab28a9b49a23a7969b9a6b1c942a5098029f527939c6dd68596ea1447904e3648c8e2d28a5a27385561128112009a3da6f29ba92dfaadeab64ad0ab28a90a9e7a6c849a5a38a8489f567a29e567129b5268a980a5b4940a44c8d922e28b522988556113811a002129b0f2e76db157ca04e2099cc2df459fc55f6d155a063dbe5f1eff3b95bbdb9d67b2cfe7b378ac2602fa53c9cbd55a8510a4028e26d3197412018f6e7157c55bad651581d54b4f253874dc52b86c26070073e94f2d2d94aab24d027851c4da645172c55244870e15874112006a3ecedbe5158855b6caaae5a9caa22a833f14c1d1654034fa53ad64a5538f2a3638ba21888c41d042801e9583d8ab3d9154d9f2a7b36545de4a6c2954a3c94c4609002a2df4d9ec7de6d150a0e5a2649120c2cb4d9bc7de6db50a264a0b6d96130176b951281ac4bb0b1d767f01319747e018b2d5e730b77b7566819743dbe5dbe56cf4584c05f6d944a04da65158268c2e8b00f69bccaf2fbb8ae92b9cadf9b73b696b2da27672594d5b3d64f57153914db509809e9476b1c4c6e5193c62716d45350e343250b142bb08c12e00da3dbe5cee56f773b72acca9ecee6b3384c05f4a792976b344a04da652d94c10a002a2cb4f95c04ca4f158063f2ef6673c88cdc2f312ebdbad944b32f2c8e4a2ba7dc49b7123d1485b9f514795b1ccbc68b964bc5523144e43c5b0e11415390454404b8016ca0c3d8ad1e06f4ab7d6154d9ccd15218dc0df4a6c2946a05204f0a3b95444a002a3dbe4f6aa589bcdc9d6ef5b1564754254494f253854dc53254ae3ca895a06f2f346caaf22a48911c145cf15456093001d6387b35e4d5e3572d59b559b533546d51353e4e4f3536d453508d40938fbb3cb4d04e2a93880d1e13870d0aec23b006d165a6cde3ef36da85132514e1ecd7935be953ad4c54615169449cf293c1cec539d64a555944a2a86c10e006a2df679dcccda651c8c6dc0f62bc8ae72b6cace5adeab67ac8aa6ea89e9e7a649c8c5a2ea7d59f0a7979e1e6227177a5c5942a45791163828c961c5800a8f66bcbbe565156ef5b1565a6ba8929ccdc53454cc51e944acfa53944d1333d7565cac9caaf204f0a3848d961c2860e1148116bd0a724c3e2ef22537e6d57ad9eb39ac4a9c5a6e69a5a6669159f7a7229b26685988a5c5964a55594564028f1e3678b8a1c5858a157811e009a3dbb7b2cfdb681298265f2e89b0f2e76df177da0ce20992c910f6f975ba5b7d9e7b3536994b6531689412018b3d366b1f3c94c56018f6f96db659f2a6ca7dbcdb2d155a8c1201b34912043dbe5dfedcb653048062db659ccc4fe771588edc0f6f977fb72d94c12018b6d9673313f9dc5623b70810f6f977fb72d94c12018b62acf659fcf668a78b4552893d96446018b7db6c8a9e2a6f357cb654281399445609a8cdc29c3d9ef2eb70b4b75acf2b23129faa65a8ba9e5a73a9b2726aa992a3ba8ca9f49c7859cca68a99aa5c59648c58e93164058d8b432e8a7a1c7854ec00ea2db479fc54e25b118267324c2db6584c05dae544a06bb2c4b0218880f75bd96f25b8bede5136d6d8ab03ebbaad91cb35aca64b12929d6a65a8d69f67270a49b5a28a484331e3e72f9119c40290e1636330b8a42d510b1442ba8a0a418a85aa13a8116013d001c48e62b388acceeb28e4c6bb012b77ad9eb2eabbaa77a91ea23328129c7a6de8e2b228ac897a1128049bba6ce989260b910cc40410f5e3378b0e42857031e09781ae057810ac002522df659ecdcb253058063d8c4f32537eada413292c06aed6b6fac90ca2cfd538b4dfd08d4044f913cc4eed372cd1f2acc8882205c7b31b4466d161085328e871615881609f007d5787975b77b22ac75d9f2a70a80bc5726f31971451198ac1a00547777f6583b8d025b1ccba1e476f2595b64a9f4494de10e812a02f16c2910a4038de6c519cc8a2d964a22b104810aa30ba2202db479ac7cf65111826732dc3bb6e6353899cdedb70d4ce4d32a04b6672c99ca6352936a3da8b69fda3b68a6720134784d1bb6663518b6449b1020439d8bb62c9b0a2040cd81b605d81134004d23d8af3f97c7dddbe895a1cee26c8a9fc05eec94428f66e51b4a24515285215002a3ddaf6fbc8edf35379ada352edab63b2cd1cb23b2c5a9f41278d480c9f667c997da405f0f9a3d68d9a3468b13429410a08c15f8526049804a4002f29b0f2edecb376da24b6099283ddef27b8aadf3b56ad47b00eb67acaaa73a98e9fea6ce8a79a0e4038cfa3238b7a2ca89ce157844e10e811e00ea2fb6db22a7b398ac04e2652e9643209002a3c92e23b1364d531548f4b1d0c542350153b24ea538948851b2c65118142cd0ac512112840a02802d17db2d569b3d9ccd6625d2c954a2311486403629441edeeeaf3b76555e9b3d95c2e02fc535da2a052014712e884171ee57a7bbd476d15a87651564758e9f3e542e00a7ebc5a4a4439026931979c5870ac44e04809d6207f7efeff2eff6b0b80bf5ee592982c120300c7765d4b6a4d8135dc56d3599d6554fe537342350073f3cdcd35b4d4d34cc884a201185a51654571528462043adc2043dcef69bb8adf2b70adaea95a9ce6acdab24a79a9bc8151d7c39a0a5c2910e3b28e6705192c58b14a422d024056007a3dfedf22b7bb9d53b2b77a7ae5027739991c5b15284621ae83cfb5b6cfda6812c82e5a0f6253c894e22b68ad421328abb5ad9eb3292cb2b15a9a69f4b279e9b25211e8059f5269e8df233c8c562e58b522c410a1e1b5857a11584160429001748dbe76cb4f55a04f2539742db6584c05dae544a06b12ec93264832783dbe5dfedcb65304806300ab62acf6474fe7b36522147b389b9459288a4460900db81ee5767a3b7d9e672a6f3394142b13834131ee5797bba656672b6db3cfe02fd78ae5027939994a22b108615731744307b15b4d6c95a855fef8abb4adb6b38ac88ca3cf909399b5a29e845a0d27d59f127b29e267359c4e6dae34aaf22648191a4ca5c516ac5950e4520135601e5dcdbed8aaed166ca95c014dd40991452513c72210582155b9105916c
def c_m16_m_22 : Nat := 0x3f144f47bc8e4c45b053cc02af54cbb4ae1ab6252c62ae4aa1249155240948efa14d484fa00f4765d1a4d468291be448900c439870e0942e88b0bc154f0125401801f91f3c4d6e42d1559e4072e87e329e85660bc97ab6571d506e53149493519092a748ac9219471f90a864054ec7634a18c732b34a252282c8c62202c734e1c1585a420c942a9608ac08de002091f3c4dc616fb409e4072e87255c4f6acd88f5ef576b5c254e5652152b34817915944e16f0f355a2656894663998e162d93d444560a97818b03a4087009c0135184b87fbdf8727c1de5b745daa826616988560456c8658f559754cd2282477518544918fa663b14d8d3544d046311caa5291ca15241480ba1dd4726e171784710cac277023194d87e109e4567245b856845925622498375dfd705256bd435471490ab406cf1f3b188d0f2b44a95245c867201a87e71e21872b193c507083c12703bc0a5026c02f56e1fff44bc92db3b64ad52aaf4ed471d16745620a7d29e1673297165528b4e21901c13044804e00c7b7474d81bbd424f00c7a7574985b9d4a4702d8e1e9d0d2602ed529340b1efd5d3e16e75191c072e96c1eff52b68ad5d3e94a85c014ea539548a509394450a28031e89799de3570770ad54b51ed04b0361abd3a521844a02f673b14e756494ca26389247510a40c5024c06700c00eb7c3dcaf1ee69caa1c662ca8029f6ec53814a25284b61850062974985c248e4503816472c03d3e3e42b812df4b67abc12ac8aa8d3954874a950a7401cfb7649c8a70aa9ca2b122c4070da419032807489761eff2c6e22ed73864274314a1fff2c6e02f77684c135b87a2ddc52732dc8b71c59486625576b5b6d6755894944b4f92923f482d1df3eace8b367cd27327c90b202687a521e4471f18ac48b0c9482a5e022c00b47a4ddcf73119c8466518989960ad7795b28967d58bd48b4f9f93446489591c4e34acd092324c984e201587af1e3c726a1c4c633124c4330aa182190274007255e1dc56722b9c0566540988565bf56ce6599c965d58a495c564fb992a56483991c72453cfbd361c8c8ae2055878721cb986256141c840920c9c82b02087419d0224801d5461e85702594d6215825521522547151b88c29d00b3b14c89272c9748291a8720286ca04880528f42bb8ae49b8cee2f0adc196515889604d76558d55c5559d50953d548f47601e76c9ba6687991e56590ea31789da24b88e2215812294038dade3b10ac05ad4ab18a40e8e39d56712950e4e3928e276884e045800a8e0e26c72b60a24c62b8dbe26d8ab2d8953a54ad5a873628c8e1f8c95169b0cae4669308ac47300707756b64ad0eb3d8bd2294715085409cd15fa0247671b4d0a339714489119408d01ad4d99a488719594f622d7695b6d6ad589396094a959239471cdc52a149144590123848de6c71a1c6472123c3ed0cc588c062802a8e05b10ab55ad0eb32ac8a9b6a44e90599164028f4e3728d8a31587ce1538516123a790b4d8613013598c1603ac4bb0c07ad4c4b2eac56b05a47a8e3a20e8527210a4478fce3938dca36e8d563228c49c167855e042808a012b000a8b6dae6f313298c7e39adcaf0f44b8f99c44b036455895225485dae5703922894048d8a359245a2a545b6d73798994c63f1cd6e1c0762704eb63ad5eb12a6728d48950853b5d0a51a31c6c519346290ec54a13384168f6e270367b02a7f2372a250273379a45a2bb802db6794c8c9a470480e9b0b6dae6f313298c7e39adcaf28838dade3b10ac05ad4ab18a40e8e39d56712950e4e3928e276884e045800a8e44b80ed43b337a75dec4a954a4567d29cec67289c7651c490a2328592142848e04c71bdc0b6a95985653d8895a6d631581092b748c521f3414ccd3124a9328149c91dcd49431250662c90aa429908a41d072811a8b6d9653213799c56239b03d3e25719dc0f6615889593d63152252b348b52173b44e4b24148c91aac4e7121c46911242d30a9429508ad51162195b62ac72a5224e667328bc431e2b719f9c06a6510976b5aaa966425924962b581a92abe48ce920d23b108c8be2b2ca951f2c72421bb986656189584f50b1f82a420a538207e029097c87f95c056e95aa5651d6d359ad62d571d46548ed1c94244faf204c76f1a491a23a851a04a80e0295365b1761c896a95a8560ad6cd58f560d521538b4ae5238e5989254292164628e52389b5c62f18342b10a1425708e3d10ce37b82acc17af5ebb352d13cb25d2c7695c5246449091239e7679990c646b18d0c5678fca43b78db6344f0c9ac1fd85d0c164f0550c11b90153cb58381edf7b562b6eacd2b1aab9ea63a8ce9131239a8c29a9e5f790263658d122e289262327084a162846a0e58136a6c3d0ee3f01d83b22ac74ba4caad2254824ed7229c6c87234d8a2491942c70ac50a115aa20e4e56ef2b64a54ee2ba30910e3eaedb6ba5c8952162aa4de692488c40a8e0e26d763b02a5728548dd2a13228c4a162854a8e6f278fc5b2d8e9f4956290e81158a446218d46b2cac87b04ec0cad72b26ac56953a50cc9149240e8e3a15a7699b9e6839989463b980e3928dca432290c5a256858a15b8462155d05b1c21c9cadde56c94a9dc574605b6cf29919348e0901d365787015bfca6b278895da570b5b356295768ca958a452632958e4e6900e3f48f123b28c9a31389ce1f28552114810aadc97220a50f2f378bc05661d9295bedb66b47151b8cc4dd964ca4248c51e146e5191c39192862198e64938eae22b3636cc4532494c44ae26b6cad4eb3392c8eb16a7de914a3b1b3461891393c3cecc634d4b892b3490c6231c80f1b938646e139c4d90e1b8327a026b60e3f1770ac92ad8ab33acb3854694ec52614934899144c51194331886155790c6e1261ddcad762ac5469141b1cdf71d5c47703dac7624d62f522d147432d0af41bd01d3b1cd933554d0f313cac7272c9071c9c5cb111c1e7064c14f049c09d4cc1e93771dcd5651b9885260dd817571595646534d49151cd44f49cd227451d0933f54ec73654ac5275c985246c8db21fc81d164c4e6e134c446a0cf42b042801ea88391ae2cb316cabb11ac39b0781151753e948c51d744350cd42f506b3b1cd0d314cacb2a1c9c7265c945231284dd0dc414f039408460194031004d1dcb272229c6f711b9c2b651c9807e5ba5664258b55c9563d545a5399944f6489a91df45550193b54dc5e36148d6523564d0862b1688c5e206c6f9171184e5e132d846c2053c08de5a01e8d734dc47a661598c562704ac0352cdab12aabea74a91aa22723be8ada1b68029da26e4915a24e692aa4327102a39d89da2635089e0435008a01a801ead839389aac55a291268364f2bc3c8adc2ac75d9fc05bad146a04de5d198062ef5595c24ee55158263f2af6ab8fadc5b696d6eacaab15a47a84a9cba5258fd63958cea2ca899616a8549c135802a8f2e0ecf2776ab4de09bcc3c8abbdbe6f2f8029d8a3f99c7e27042ab72182ef5595c24ee55158263d96e3eb1d7675b9567b22ac73797c8ad08b3f5d8a73b92cd7524910a429fcd8e298aac0074797076793bb55a6f04de61f9f24b24ac4dda571b7d9ec73674be572791c01cf1766960a5629027e91e4a63e503c116adc862c08c0faea6ef2b7ea84fe238b3d367f153996456018fcf979bac767157fbbdbebb4e751952a5499d165319ca751391a7891c489216891c18747d78f67a62a7f1d8a2a1af9769e4e4a198a942500d625d87378fadd393c8a2f12c7e15e8571b5ac95d9d66f531d2e54a9526748c50c93f5da67329c8a66298d656594a24b28b8a156818a8f4ea6c72372a94de2f910b00fc6bc8adc2b58ad4e1b56f3599d5c75315273481d1853b44a571e2c76f1bcb64470b454e1228460890194058f4f195bdd62b436fb2d8955d9149faed72ab548e399bc98a228b454e8f2e96cf2776ab4de2f9ccb628ca50b3d367f153996456018fee76ef4fa3cbe4f1763a9cf0a2289430a8f7edecf4da2cfe3b157ca84f27250a9421ac4bb0f2f195add42acf62753e57227435dec652b14a7379949a4650b140874797c7c7dc2b1276511c5a2b04c6b750ad0d9ec4aa6bb5c8a638b942b13c7dfd2ae36b84ab32a832a749a523b4324ec72b44a5b1fcde6334899623285a2a55f05b071f0f62553644a86bb14e556294a6f17c7a15c656a1566b5368b3395c99d0893b14e4b3194ac52a14a544a14fe6f15384f23960588721dc656e750ad12af7765591562542ad0053924d756494e7451ba46515482a0054793dc7d64af4abbd8e98e94c9a522d3f5d9e5248e4a3293488e175855a8f6e96cf2f72ab4de279e43f0ab6d965f2a549dc8a269146ca0781ebb28891294af0f27b896d55afd6b37ac6ea6ca58a912923b2865a0d276c94963cb8eca3778ba47d0e459614c845e0e822c0795361f5e22b5babc1deeef6655264f2254862afb76295aa451fce24e511454e0c8268c2183f3a5bbcade2ad3f88eb725c3eaaf2333916e3ab896df5b70cccafadeab3592caaa2aa44a48e6d22aa7e59d98c4e592d144658f163b290dca4275888cc1f2906ca415a832a043323ebaf28b3996e33738904de37330dcbb5ad894b38b2c494916f23b4c8a531f8bc7899db944e592d744a58fd63c98de2c26e88ba1f3706e61a3706494152504c940a4b01174ad8932203fff7eeeaf1381aac8deedd6aaad46813f82638a2d62b566c47b0b6e959755a555e9ce968a270a54194ec53514cc92b554a532949651490163828d9232589ea23381920380451c4ae705dab56661b99456622d6596582d5a6e53ad0ad63e9b8ed735dcd4b2aa08a77289b89cb2040870421b958648213c583970b2c0242001595d87925dc7707572ca3b0a6b2cab4aab2a9de96caa5265495da651791a6434900e38389ee237888a1c5868a16d441c44a6b3dab760657cf59d565158c54f9495d1b145bd15854a0d26ef9a4e569955651294363c58dc9c32b88ee0727011e022804e004a3df81a7c85de8127886a20f76b89ad56b19ac46b09ac0dafb6b62729c9c922720da7769cda55d94da516919a4068eb632d89ccc0333238b8db2cb5dea72781e3efc9dfe06db4f92c1dcec557a34f2471883eed0e22b1b81b23a58a91bb5caaa513144707280b5b07170f6593bb55e4d07d765187370b6596bbd4e4707cc2488717576585b9d124714c8e57869f0b6da7abd1a6523cda1fed7ba5dde23b566c22ad9eb36ac5eae9aad6965a4f225e4744d5d2fd55251a02c70f191c5c913d44750e1c2d30210806d009d4d90c1c5dfdb62ee74e93c6b4987ff136d8dbdd026509d6e2e902
def c_m16_m_23 : Nat := 0x2cb4f95c04ca4f158063dfe457715c4570733945621d6c55ae9169fc89d2054724ef687958a4648ee4e5112c18503404a005a3f7c5dfe06cf5d91c65b2d54ea449a450480638a54dfdb576ccdb136c06d2c534ae472a104a4da35a8caa2a347d351e1a7669b3668d98aa5fd9549c48d9199c40a8e4d432270b8ec27d899041b270549c0c2d010d4bb0a30e4e668b1568a04ba0d9849b0b2d3e57013293c56018f7f06671d7db544e098f7eaeef3362a04ba198fffbfa3c11b89c32098f7cbcaae25b7d6ddab57ecacb00a4bb5acde955a46a905a39e7d29daa6a59a16555900a3b58e48c3758caa27a89be2258656155815604232e80ff3bdfef2db826df5b55aca9acc94b28ac4bcae8a7e2994a56a91352408c8ea9f48c762f1a9268f9888456aa998a57245c8111b9c4e460a9c0f10364084a5606787fcdee9714dbef6012967f58255c5539548948ed20942b4ee53b4ce533414acd2adca0d202472d1bb464f13b44c50acc1970395579c04d9101e517355c1df6b55eca7aed2b86addab5d91563158656e8e5a14a80b9e0a7659a22624959655690263978caa27b87e18905340ed025400547ff5e5d733d94f623d80565bbd6bd573d48f511b92a5648f51dd4074fa563b74aaf201b8646e139b84cf0c95826f08740fd023d5116e
def c_m16_m_24 : Nat := 0x1c5dfdbec75d95c814d15593944519834031fde42b7fb5c03ac8aaecadcaac524cf671273866005479a5c89e715dbfd6e2580ca5dbd6e6659dd64d6589295c4a53bd36f4d252ae6481991dd45128f3d3bdcecf392b8dc934198ace62a92892662212864f169284f02025c01024721f9b95672d80925dad6e4a59d564b2574556753ad4cb4aa99215475515f3f2cf6b3cd4e4923454ac7e2a928a07264493122548151e2c72b13ae844b002994b9601fc5272599bf56e55b4c660629653e572794d5511493e524dd52a9e48148ec5239278dd534278ad662a9e8a1524a7878521c14859513e28325208d400ee5221c9e22b7fb9c6e01563aeb914d1562956a14c9dc934d95e
def c_m16_m_25 : Nat := 0x1fbb6fcdbdb623d80465da56d759259586254bd36524d1532948988ee9364cab72a18888d20347bf1c118669169185371414838f0aa40a50211800524799de456d95b1cae0156e55b1565aed667f1e74714f17229a4a413900e3d38f0a2d94470a052810a968373b1b6d95dae51c8c63cfe59bcd556a93d9e67824c3fbec57915be56d9565a72a3f158329e0a77b9572ad40969452503410a002a3fe2fe2bd92ca2d31884c22aee2b73d2d914b3352c8849f3d26d29a45264a47759c9e682955a546911e415900843d4d0f3a38490d9e33d89da1cc864d415c84c9405d811a8ee2b892df2b28ac64b0cab7aad92b2ca7d69ecdad34b49b4ee53624ac520447a71e1c7651c9c713348a1a274859a15484d2048aa33703dbbfb6cfda681298063cdaf25b99adf3b79ac6dbb56c9591194e74dcd3494cbd1ed4764f053b9cecb3924d872554713199c5b113ac4cd0e2c3710c44e09b0045651264087945bf96f728ec08ae76f1597d62753cd4494ca52f918a3f1d33bdd9e55b90363d98ece3888ca5ab142c4f10ec55213484608f003d16db2c762a7938824031cdcad1e3ef1549ec471c7ced3e2af1559e4471fc467d919cc8e714db7365119808e5934946f64f9a93446474f91733e2c8f28e2a2c8a33204c7b31e34876461c1184c460e9182a4608b48086a001196f95e70073109c6f6f770aceab20c4b73b2c904a72128eaa223265048fca39348c2a29a7c2f151e4c2900ec3c4b0e1a2d389de263508cd4113f034c40843000a8f2efedf3578aacf62192c9320c3fbf0d7b72884bb2ac96b15a9eaa223259a95c8e3f28ec64d097829d9a55c93123d2b0f123b28e2623484ee109825a046a8c25c3f7f9f1e2158055ba564756153999ca95298039c8a6eaa53280519245b28389a0d054800e8fdfc653236cb4c16018fce8ee32b79aa4f621b7c970fd7bf3ee82b06ec06ad1ea99aa1e95ba52e8979f526c49a926999892556951a4068f48c3c28a4a284859209481520348008c8e82b40ac42ae3625569d587546572254815185425b2d354394670b169459272864a1328420a5026ca0fd5b3f1ee47b71ec0752e09cb42b2c8eb13f2b1e4957a51ac91ea25e847a013c725b1b9e6a39a4e5c39594c557908e41a8f10c38750c9e284904fa1043014ac047923f381a9cadb2a13982e600e4e86872b62ab49e27a5caf2303f4b4fcbba26d0bb12ac03b2d08cb25ac49cacfa64e94ea44c48c49e1a76d9c8846a7959a55271532528901a3dc8e0e42d88a0a274858a138810cc03ba9b0e4e06c72b72ab49e078ddec69f455cacc9a478b7d9673333699c76318e68b3926e3673736d8cb40dcc49ad494b2da9d049c2b2665495c75d1b3466236762f199a63698af45c77130a3928e2637210c8ac27210758c1843058a4137840ac0cc7378f99c9dbecb4fa2ce153253b1490513c98a228ec60ea88970fd3d3a0b4e02d37564d87b40b4b74b2d9eb47ac9eb1fa9cb4a42d271e9977255e943d233e7259188f45c950efe3869098f4232d071e184b0592c133d011ea6cdc2e8930e4f06db6556a9412018f4f26df4f50a044e078ff3bc92f1f22dc7e23b812d0d9256294014acd1d946f188b1c2a903c18e054810a02809c01bb03926e3db8b2e0cb7d2dd9adcab6d9e564d589d4f8f3a3168a39dab556d93a6527289ae238878a1d686d618884e0d302f401347b95e45711db89652d65158a54e7523d32947e32ee53114b559aba4a85291498f25246eb113c3e50cc1d2042808a910930ff2bf62fb6bdcef52bd16f29bc56e42138d2b58a9e6a45a896a15a64a92295a2424900843b28cca1f8866216884da128840a06e802a8fe2bda2f45bcaee65b91ee2f02d8055b1558d55154e5521d4472aa4994a3924a412901a2728723470bac2a709bc22b08240b101c54887eedeada793d9e25272439c4f70af96e52593d62a2571b951b53ca9466e5114921b2b368a8da206c865b0f9b8306e0b2f826da091b820f032f8086e001491ec57915c857178369b2d2682af56a1d022b1388c420f0682c07489465107af8363a4ab50e2507c7efe36e55a6c8ab1d7152653b94ac52994994a29260b00c5aecf4fa1aa54a8d40d741ec56792b9dd7745dc856701596f75a209677592b9608253ab948825120922563b158af72b208aad62a5ca656265c957219588256202b82a5608ab80cae02dc07747b78763a6abd022107c79793c5e0da6cb61a2ab556a94389c1a0b04d8e1fcb7c1ded9796dc8b601569d5912963a77a9a6a4ea896a0c9fceff3b14b252bbcadb2a94a2b261c9472190880520abc26b089421b03d551146489e8581c01b9c0cae26e56e9dc9f1e3d02b10eb72ac70874024ec73114873638c9205280f1ec7793dad3681d89d602d6eb5b2d667581558751152eb4a2d0d94064ef3394cc552b3ca6f1b4c679191183e703bc06f46c758ec0db256474a61128079dce72b54d9232789a2670225189c0c2e06ed729bccf3006b15a8b621d84d603564553bd28d4761f0133b3ce453454ca3738da66f193c4e91334451689ac0f8d0e26570377b1cca4d92c2d36184c04de670781eb10f32bc8ee6eb716c93a8ce995a34e8a79dca76798aa593961632587660f3838e8b3d3e6b1d3791c7a15bd0930e2e0ecb2376aac9a0ba44bb0b62ad4ab3d9648a912a1b0b7739dae452b14a65215075816c1edd6eaf436594c9646ef62294a6726285b1b7d0e2156d852a00e7629a6c53728c8e04de65195e1ec96f4dacb6ab59456214983d601696474d1d284e491d2380b9dba722b158a3d38e2e3628cda32e89fe262d08a613832406547b757885596470053bdd8a5499cc8a10c60f032b94b9dca4f26cb45806b7076bb2ca152180bbdce6526288a2707c627032b91bb5ca4f23dc0519441be96eadac666abda0b602997675be564a253ad32b4ab49233471500a63b908ed7391f8c552f9caa421fbc76d1b3c66f192585a713bf82656032c09f4797136c558e532381bb502672691c10a03d064d86b747a1c42b036bb2bbdd8a72b1d8a2707c7378f2a54a6470052a54664513944d23df01add1e8710ac0daecaef7629cac76289c1f1cde3ca952991c014a95199144e51348f7c1461ff76fad9ba7268229945e6011966a2533532464add28e249979224646229005e3edcf973b9c8ed735118c5122e5c768a1c2285c7216dc4cfa11dc245e08b4084647b9b9c536f129a0de644d884a604d644a4c9292c4a4a129233471291933fccf84a3bccec4a35128c4962a9b88131dcc724a191284cba099295b1361c9d0d0e56c55693c4f4612e5d1d04094a
def c_m16_m_26 : Nat := 0x7f7035f91b55527705c7ffefd7c4e0f035d84bfd567f3b9d4420900c7f95ddd03afcab74abb4254d152a5481d0053fde2ee53714d3622956a5503910e43974aca1082155807fb5fc5e7db5e45e77449c85e6f979aa4668b5a17623580d5711954724aa29228a40b88f4b639178dc8a352d8aa4628a888371e978565e0ac982246085c0c5e5222587f75f67721dbef60159687595563d4ad51953a1ce4462b3caa7265492f1ebc77512540af0075165a7cae0265278ac031abcac8e3abf408dc131ffe0dde92eb6a98cbb281361fdf7aa5e49a719b9bcba672595065d9396e8a5b2a962ba577d45f4d2e922ca472a91493c418ea4e2a45898aa20247ae6189f85a5e143d83b10a938204e02498005e45be8b378e9eca22304c794dc896fddb65682d7675b3568b591d5591ca02ed33a2caa928d480b1c5c5a71224411d58566aec910f22b98ae02b78ad52b42ab4eac9eb1272549c8c5a28a81798d662295ba3d58ed632a8c562423016a0458009c8b1d767f01319747e018f0e86d72b76ab4ce278f4333c8ef17b28ac4db0494b5aac62a75a916992a44ec76a9d3e715984e545904ec335890bc1f2864a125818e04a8022b103d8ef2213c16e33b122c03ad22b1da56e948a409c76d9d0e735985654b8c62265882216385620421002e8f4f86572376b0c4e098d4e86d76356a94de679b0b628c3d96f4dbc8ed04b2b88d5a9d685589d5054acd2393b3ce6b3834c2520dc4c9123c3670aa426d0814087001d489181e496e959455b256a958b546950e6728b48dd0253b24aa520147651b145d264891223687a3716384ca04a80caa6ca20d4e871381bbdbecf6376ba5cac71d8214018f6f915e1e4f0654a94c8e1301562950a50a0cde665194c64d9e03d8ab5d8e64a95c8dc8a2490474a04806910fe3be3e45783d89c03ad4e9f4a64a9179dd27629d1e492900a2e28923b1b585a2b1388410ea88af0e3e86c72374aa49a2b8f22aff6b9fcae00a7628ee631b88c10a9cc344ed0cb23889606e76ed5aad687589d48551154254c952381c05db274698da548e9427308ac1d046a3d92f2373992e4f1959bdb5a9d6272521d4074c9292a7a4899901539acac4e2a298a0d209787cb1eec624e17644c9211b408f5f05805de932b8a9dc922b0ad181f9e42b80ad0e7157655c956bb1d0952ab48a51576ba58ce54a8944c7122c2c5071414904155d92e163aecfe02632e8fc031bdd8dbec6a9529ecef1c656f1589c0daec4e8c29d6e3542948a3d28eca048063db83a6c8dda832688e3d0ef24bc3c7dee26d763993a55680bf14e8539dc925428fe671b8a9c269026c70dddb6d34391c2502772491c4e09a6c912888c0e32b87885606d76254a644a7629c6ac528496465021d1edf2e27026d32824031e9e12b0763a4cfe672380bb5d25d289345626503151e1d0dae56e95498c473a16c1c65681d6fb63ad74195c224ec52a1c673238c649113800a8b5da6cb4854a647218029dae85281c6f318ac4f7c87b72f4999be5065d13d445812257878a5d256f95689571d58555668a845a01e7649c8a4428d4e3348c4e1f387521b580caaec3ca2e0bb576d0212dd6b55ad0eb25ac6e95da30e8a39da264398e2568950845158f4e3b38c9631d89161188162043a3d16e33b04ab15a98e946a40e842a00e74398d65628c4e26584ca103811a003a3c8ef1f195a07626d7645526832a748a4ecb3955aa8718944e5104556112ae00a6d1e53232691c5223a6c3d22f24bc4ae36b7cac13ac8ea65a90e954a51a918a4128069dae7439c965248c5226886ce15d84e23502c0f489441c7d0d8e46e954934571e4b60ed52b1d2e55690c662b0053b2cc756aa4c5611483a11043a730dddb1569b1d1e532254250277269248ca11821407a6c398ee35b81ed55b04eb64ad3eb25a9aea4ca56691fa392853a00b476311d2e522f14123d48c894264857a112b2912c0387a3a4ca59aad2389e3d26f22b8c8cdc3b426b54ac6aa46a66a943a4528e3a03e742118ce5638c8e31a898841dd86ce157845e04c800a8e1e86cf2376aa4922b980393c3d4e8c9a471689ea32ec2934194c859ac556a9638ced0aadbab1aa99ea1ea55e9123231e8079d9e74a952a50e8dde31e89aa1d7856a117a3cb6a559e974599ca9d0853a5c8a63aa1c673289941191cbb0b6d9e53232691c1203a6cb02bc393a1a1cad8aad2789e8c25cb1294832e83fbef63bcb6de292dd34b6aac8eae5a8aa9b8a68bc95aa52a8eaa2be7659c8cc5f896e25a58f963bf8cc94328898a41ff87a21b2f02aa04a802a8fe2d3cb2de2333aaca5afdabbdbb29664653254ba2fa68ac952325328e39228947dbbd4e6539158b472a2c971251c8d40c8ecec333309fa262708de1ff86cc40ec8290c04ca3f9af64b99ee36b7dade232ec8cb7432cf5cd536896c9b6a692953b23da8e3b228fc7669c88c5aa92b63e2f0eda3648c8ec265507c9c1b39044ec0e2102b6a4439bc5de2afcab72a88a952a38e8ab9149d4a9d944c71146ca112828aad8972043edaf43b90ee36b7cec4ab00eb72ad4eb32ac4ea43a68e946a38a8a59c62545940a3db89ce255884a186840e04380368fb3bdcae63b7dedbe5700eb62ac8aa72a88e9f3a3ca6ca89c8051c4c5b28389ce1c3854e102814a012a910dbe76cb4f55a04f253aec3c4ae44b6cad53b10ec06a50e85ab94aa528d28a4099144e5109420702a406500e393c1b6d95d6e32791e502943b92e64b9174e2fb80a4dfdb6d2d9db54fcc42b01f4b24729ca9529d4fc5f25165e519931e40350d0a2b489dcc2543040ec052804ec002aa30e4e06d32171aac860b9b439bc5dfedc9e471e8d6810ff3bedae34b7cedecadeeb42aceeb18abca942a42a8f7a3ba7879df27189a6654893324a9901e3d38a1e252841e052800a8b6d9154e55167f2054795177729b2d155a8d00a38944560ba4437f9db6d3d46813894ebb0e4eaed30b71a0486218f1f371381b6d0e532177b1556a73293c1607bb02db6a559657238a29dae5712956a34e2ab60b6d963f1777b9d3a95a0438babb2c2dde8127886390adfe03d6c55a5d63a75a90e90ca3f138029d5e7149aac852ac4a2f2714807192c46b03a57687376f658fbbd2a471ed025194a5806ff54acae0156c5596c4aae2a9f2252fd54a4aa0147651949e48511940855362e926
def c_m16_m_27 : Nat := 0x1c9dce01565ae2a2add56a494712728031d05687134454a602d852a5024c5084135d07b35d197315c84e71b594d62149805a5915962553cd48b506d1c66462d1514054ec52371cc45a26178924220ac8091e9464d151451513d44c4a11940b7026c006247435cc5722f994a6625d81b5bcd6446567d4f3511791cd46229093407cec46371e8c53266c92462022867317245056131e8473041180a460224006a5761c85601577a72a8b338c2a02c8520147b2828923f068195349261cdf72539c05e65269887a60269671577d59f5426944f24c9791df46539007a3bc4d8b6343c8c512bc4989a241e8807a1dc4631172d84df122d847f0b1e8085e01fc014e47272b498ab451a5106c9e1efe2eaf0377aecce32dd62a65025d22864031fa427badc86e715dbeb6ead9496625d81758dd486e472d18b44dd00b352c98b205c7a561cac6242142584d70cdc277031b80a5601dd6785d956c5592d62b571552553cd48b4c952af48ad1cb461514f44acee53b14dd33494c4f2aac98b2514817144c0d35605b1361d4f7365c897135bfdee55d8cd623d80b5ba55d755699aa2ea6ca8f3a388c8a99b966cb9a1a626932e4a6924a40b8f6773828a09c27388d2226844e06a8136007a3bb6e493328f4c46b00fcb72b2c9aa745284dca027265149537238f48c4a2b280271dde6e351aa66259158a54c949e4cd90de40310c8a2e38a244272b09a6112b01a8c04380cac8eaf373b89aed162b016eb152a812a9343a099e43a9ee42d3816ca4b108cc0aaeeab52329f2a2ea86a9b35257a8e5a28e894a06a6a5988ec566955a4ce90da3828ba508a13998209051c0c9a027406b5181d5cad0602d94c9341b1d1e46b11ac0d72544750151cd451cdc5312c94721148051f9450b13943650324065006c70e6f25d895602d77ba4acb4555012928b47129187452d016eb51cc55271c994aa8fd23da89e226888d613884520768196039a972c4a50fe4b9bae44b89adf4b38eca213022b73ac96aecaab47a2ca4da8e21229e8049b926c251a1a4c7929a494908a40b8eca2d949451913b44cb11340cf021080134727036395b955a4f03c72759dd6513990f622d97f95d9196af58955cf53a194662513d42b4cf52b340138eeb3b2cdc4635138c6b311f8804e192c5c4e131881c5051f8105031c809d001f91cdcad6602d9409342b1d1c4d163ac54e94413239625d0747931980a750a5526cf01cc57278b59aa2aa32e54ae471e744dbad4534498e228fc6ce05819d4894a5d902
def c_m16_m_28 : Nat := 0xeeeb6c71372a54b62b8fef2787c1d52b00ab22aab4f9f3a2ae569ae147b3896c9e47228b142b0380151f68e77169bc6a6dedb13672998846601c964fe58a794f66524d3e724e1e923b42328e292e118a48e257c89f1dce870721b9a85aa6124c46ae111a82aa6081a81c62021a800e247d95f117725d0b6c35a8f671d9936475646258f558b54e9d149fba7094915a3168427172e52591163b410e4a38210b7e27988cb418d8549c069812600332860f6dbbaee85b91ae3bb8884cc25313ac0292ca2a82a90bc9f5a4628a3f1f1a6a9998a4978e0943778ba62db89d2262d08d222286e2195855e11581f6052301120321003e8f68bb9ae42b6e2c42aca2b15a9ce9f2a46e8a3a25a7c29ca2522944a3888d8e2e68b4e272857a113835a075a88244ca0e4e06c8aa7cfe571572ab4e25b278ac00a8bdd66a75194c8e430b6cb4d52a33896c5601872b257295389745a018ee3b3922e32b380ecdb3b36134d54b122c0dad4acb34ac954b13b2b12a79f29229f2b270ac998a45548f4a2954893b21628089d8ec6c8970ec46d8bb62d888d9415872e424cba0ee2b572c0aacaab13f2b4aa74d29329f352556912a34a8a272249c76a9c88c6e2d1a5e563b1496515938a43a900c438310b7a232860a15e8016ad8b00deedf00ab3d91d54542602bf5aa2146f3638b8a048063ba2e44b8dee07b792d56b45ec07aff6b2eabf4e96531d226647dd145244908f953d5a9a66a956253a934a2f254f923b370e0e37888cdc1668552c113838ac006a970fe3bb8ace43b7a2d5db00bcb2692c4aa75d2933f74e1d2b748dd1fb471d14524064e57375a8845fe956653d92a23b490dcc42d689a2232108ae1b3855040623012e002d2b60fe3538f6d5db136c04d2c934a76727f69a3525768ad9db6723517f651d92b646350ecd42e3509f622350553400352a20ee2b8fc5cee02567b22a9daa43a7f22547e29a84b514d166ae5328c71c146e51b4b92223854e138340d2002a3e3ad52b301eb2332c5ea72527ccc8ab9c9e627973a56794de3be8e2e3778c9e2db85ba154819e00ba3e094d5ab00fcb2412bcaa94a9d3c9f4b2556914a2aa77a9d9e69ae148a4f28d1b23b350e322e48b6627c898a22c85a2a5609d40642003d510731dc73711db876aa580959654ed4fbd38747b51493bb4ec7399ce472e24ac7299c933b689ce266888e1b6861a168a9c0c701e9322086204eb0ee2b88ee0eff77aa559ecb62753e7f22547630e8ab914d453414b852a947651c4b64650b142b062810a00c70757805591563ae2a9ca9fce15238ab557eaa51d9c485119437158214018f6273c934ee273609cc0752c89cb1272a89ca94d2909c9f4d2249c84751f534764d11934404d0e09c364d0b49c274d0666c15270009c8f74bd8af22bb8ac42b08ab23ac4aa7cf9d2694561127d29d8a72298924048ee6c51749ca1b285a0c9019c0055021aa55f9563a73a98a9fc89512720147651c4ba4e511943250b454a00d2e1fc567e9dc5d6b3daa56027966f5911959f539393e74e7d33348e5145433cef3391d8b852af49876251c775169c51f134c46560e9c3650b142bf09d409d01955790c51136
def c_m16_m_29 : Nat := 0xdeededf657dbc452238f22bbbcdb2cfe471c545572a94028f0a3896c8e01be03df6f26b99d4de2736dad0db3934cadb1b6bcdadc9cb6dac99ca62727cd48e811f13478351cb65141102343d68e4d43868b7628810510403d8016cad839bbfb7d9155c551153e548951c7345467851ccb4a232870a102800e8b6d1e7f153896c46099cc3de6e64b38a6db9b6894ce372d894b3252c8dca39a7e69425239747c4b1c89451251012c3d98f262d98a174152504094049800dcad8af0f2ed6cb357caa4f229910373b1b6d95dae51c8c63c894e72b9badb5b60ace4addeb62acaea78a88a9f4a73e99ba3be8a79c965cd951a4d4903a3c210e2e289899a232306161568352009af824c3cb89b6d915579f2a3b1776a04f2732d286609002a3f16f9cbcaac47af5ebc7ad8ab22aa5ea85a8d69523242a8e7a2d68a7a02a7da9f2a687954a5058f0b439c8e0a1523053201c803e8cfe769f4d51a84e67192833b95b6d95f2f1048063dfe5a72a3b178a2916813c9cce0a152af80f92bca6db7b5b2ce2b11eb69ace6a75a996a33127d6927a3ba8b2a29e7c29c966659448c46c8f0c439e8dca235889e1778548c1178016a0c8125c3dcaf27b656d82b316b69acd6b27a99ea3ca7fa9c2a34e8b3a29e8879f4e7c39cca5c5954a483900a3ce8e0e37a88ea222871e19785660d280328f72bc9ae73b73b6d672d987599d649539d4c55267128e59e0e7239b4a662972a2f26a48d4528e563838c8e2d38723050a9409003a4a24c3cb89b2d3e8f1c5405da813c28ca2b11806b72c837f945626d8ab2d569ca8a29e0a76b6ce0a188a9408500636c94d07b1094c03af5ebb7ad88cb28ac4aaa4aa48c9b6a54a946a471453ea4f133b44e69363cb8f28b48851e4472f161c52f143c47195858a152701084007a830f6f963b1544a04f2719e03dbb7a7c55e2ab298263dfaf2eb9faca8b2dfab68b2cfab25328ba9f3726dbc8a531f7a78e9b7a446f103a3de8f3a39e8e22c2d370a3a156f011bc00eadc0f22b6cad62b2b6db33a88a9fcde5ed852a5468c71e145323385608547b159e6f6f25b64a635d884a61257695b3c9644a552553d4fdd36724a929144a3c128e572e24a266221987a4a1c92870f1ba458f15a4526611bc4570b7408ae001295b1064086e7636db2bb5ca3918c7b7cb3998ae5626d32cf01edf3f91dcfdc2b60eccdbed92b3cf953693b5cee4733d71258a64e0a3799ca4a154828a8b6d3e63133693c62139748124c3f9afcdbcb6e66b31aca412edab64d2cdaa74d26da96da4768e6a296c8969e104766971a566951a4c6919a4468f1a3968e1d423270553409d81134a5c8c0f8373d32ee6bb55cdb3d3615cd551301ab22b2c5bcac3aa58ca75127cc49c6a5174914b243285c9c9446c5d19ce5c6f150e526945bc3d630e114286308d2c167b0560401ca3f4af84b10abcdcec4aadd4e5728b48950053914d8928947a71e4a0a1588414a048194007462f0359a9aa5467b38cbe179a9ca6067b288ac031dbe8e871371acca646f16caa5465b28884132507e7435980b65027910d76173b8cae52532882c13239185b87cddf136af32ec44f2e0eb6252c5eb04ab66a825257a9425247a85ba01e7839c8945521149e503111923d250f0d439489d2227866e15480494003d23f3f395c85b6d10480e5f0f9fbfcbcdbd2adb5ba9d4688a72b694d13d9c146f329394459403f7af97bd3ac437300acbdead7aa97aa0dc9537241e80e9f5e76e98ba547948dc507901e3c610e5e287855e0145001e8f8e2eb7216ca8ce609928a30f92f3d2adc2b312c4412f48cb6272c76a85a92695272448c903a392894a02e76d9cca45249452502b11aa3c3f0e48c2eb88d215b80c9401290022a0c3f0ad0e26d8a94c05e0a54a04c8a10826b72c83e0af22b9fc056ef712d52acb1172a44e0a37289ce1d8c943050b151e5e6f115c056c1daa5666c8a8829d8e67ae548a4d9bcca4e50ec70a18c73f776f8db95224518cda1ee57a2de5b7035b176ab5987602565753d5397486cedf399ce4733aca4f26cc907232446b11743b1ca860a15caa22d839c84e22b382edc2b3656d85ad8c4a78a88849cda6568dda22e852b1d8e723719c9c5c8937648b8dd6272108c8422b876e184104ee00ba3cbcdd8e64de471d84ecb2bc377b1a7d1572b32691e39eae64d397ae05b60eccaaadeab2272709c9927253a91599d662310e6a37a8caa27a88ea222707584182705ba135802ab703cbee75b992e4cb709cd97b42acc2b296b8db656b956e56e80a9e224d9901e3778ca6272f08f2224871e19785a275082412901f55916e1f857cede917965e3173169c84a7115b8466c989b07a62456d354e4668979daa5c495a7a421d9186f519144cf119a84510e94838460cc42c5a09dc1909b80f4187c15e537215c1b6c1b9aa55eeddab235289295ba26688da00a77bb1b8e4533bcc472baca4b26cc993244c8cb1c244e4e0e1491cddddbe32e74891467368737636d88bb5224d18c5be8b3989b959eb34cd8816da2ce622e767acd371eff22b70ad8db15659dcc14ef722974a589b94651d8c156587115b3d8d1e8b10533d9a98513143b1cc791dced6e556dd5a9d4eb4e152a748b51b1441ce55281c907231c6e7192c47111343170a9c18704ad7692e1e4d73a5b8962256d35aa566751352b146bd10b4024ee53944ce531149a9231480d1bcc9e27488da1c2841a0c58256072ab72c8af0fc2b91edc2ade2b6facdeb19a57e919a3b1a5463d1294444ecf39fce5b2b24a4528c499f1e48ee1f2871e03ba830d53ae16b62d2d76b2bac4d4a9aa9ea9fda70ac95ea3768aba24ac7b211e0947669c8f45c5958f452893ba4de8e1a32d88da1cd861a003ab62c0930b2d3e57013293c56018f7f9717813799416018f22bb4ad5e971f813c288ca1688c12078e5f0757a9b6d9e470772b3d4aa1379145e0d8f8eb6ff237ca94ee2b8e73b8bc1d52b40eb1caddae4529514a37288a2b028063cb8bb7c059ea1228ae6e0e7f175fa52691c5a27abc3dbce56a748ab3d915238029caa1379b144c50a9c0454f2591461a5d02b1f6fb52a8aec53959e2f13280b1e5eef295c197cae44a80ab14a45284fe6f2691157c07395a7d03adb6bb42ac4a952a0f0176295ea95228dca322898a132808aa8c3f3a5bbcade2ad3f88eb22dc3ddaf2233966d69b166c04afcea83a9a6a56a8f2963a562912b242a7839c9e67d94b24028ece37989ea222505f2162854ac00fa3e3adbfc8df2a53b8ae3c8eefeb71b81a6c9e4aec5294fe67228b942d00c739b9a84e685d8a55e9d6b95994963a3cbb523544603e72211489c5038eca3928dc8c262108ee15e853200232f90e7e868b2b72a2cde018f22bc38b91c05dacf228bc54abb8912c8af0f2f2f438db5d16532376b955a81269145e258e7e96db6ba6cbe532167a949a44509c0e018f22739eae52b496d0232dcab55a8caa07a58a957a4728059daa72299ea54c8dfa26588ca225858a15e84fa025ae028cb7288b625c3e0ae72b60ac728fe792a94c5a2b038063dfe457395b5d52b41ac23ad8ab53aab4854add9272299d637914763515284d60238075b1181e4773919cd5713dc076f15b8f6d2db0565b3d2a7472d14b3b14e59339cb8726bc4c5119184590fd43af0e5436f099d4987b7c8ee72b58a95c8e00a52291281379b4ce652691454a9e03c914edab816c7292dd6b5aacd14aaaa88a497452558c915a216865a02a76f9c98c6da99d1462595914523d142a46a8fea3b5856a00452394ad06b176cf59d55c554152b1481500d3b14e452914a14568f4a3b289aa235855a008a3b52e73b80ed8db59ab7aad7665591d5446512d3e54e152e54aad26b48e4e5133dcbe72e5ca5d1dc46e7176c507119c2c90a9091e4973a56eb5aec745975a54e933a2b0093b2ce4d33a4b5542948e509945a2b13381204756e620739d9c476b356e825b3564d541392a4e499390a5a41b5005a3c138e44e33a08aed2a9ca5b28b4a0421b9086550a93805b00b401b473cdb0562e56e95b4d6a4258a5505512d2fd4aad2174024fa53b24e69392cce9291588c51d9464b133c444203cc06500751e4778edf67b1d3e5b2a5489d2186bb1ce4533d528d23285a2a70115701441e9ee3b54ed47aff6a959ed51a27a56a8e3a1128249cb662694aa45f8fce39974a0e224855e91c3f16f25b9cada2b2b8e75dd55054b1d2ab4054f0f3b2cae529149b409fb464d0f9c3870a9426502455b96451873f436f80b95164515cda1e5d8dbed8ab5d2688a9fca95178ac414ef73b914ce72d14ad4d29228d328de932c09b0fcfdfc8af14bb8ee45b6dec49aeceb78a896973a54e8a3a21a80bb2ce673944ac92994a2b232c7e71e1c765192c4670b3c2ab0194005479139c956b1398875b90966d516d2e74ab522d43350ad406cecd39ece4d361ca3b261c8cd1f90877b11b43f50dec2bb053533079239e266621497d55dad6cc259ad62ae5214932b4bd52a664a5527548ad91c4a467d17544978ecb6392cc55292c8df1e1c876ae11bd839f0b238091201b594d87a4ddc76b1d88f5b1d6bb13129129531246e7b231c90c6ee958ec529947e4e78fe63d290dcac288888cc1f3877a1b9869216899180c4e0112800747cf9bb3c6daeab2b8acc81f2b7965947621198495db56c8e589a94954b1292b748a6912b3b138acf2974a271f447a71d9c72b1bd44db119e844b0b1c0c902218067a5361e59735dbd56e15b736cadb0766456d95915626652253e94a939229455ed67629cbe562914924e6929637f899e23c88a21ea8652134828a098a932d8830d5e264b0751a045a0f8f1f01dabc43ad8ab22a9ca9629dca73b155ea65234c8a23481cab40380adfedf1381b62acb4f9cc4ddee757a9d38a329394471884e930e0e26c32977a9c9e078f9db9a04d56b4c9cc46b0a34c0dae1ab6752a49ca7412736924d200d4553511363cd8e9a38d8c9042b689e04235b08b61ad85b614d81cd4064d00d9cbb43c7cde22b4f8c562700ab62a9f4992c8d54a3699144e91145e06b47bf4f6596bbd4e6516cc24887ba5cc971399aa5a6331989b592895a5a4b1f913b3dcca24a204c789191685a915a44ea2134c468e0f6c2db039a8067e014c0335461a7c2db69eaf469948f3687bf9bb7ca9948e3d0fd26188565b50964e6569a952b253b19385e4b2292ab2492f9227e45959065e406cf0723ba98ec6a39a98dc736eccc5631298be6a2b2f8aa4229398a2da2717881b1b15864560c159165a3ce636f76aaad135d9605b0ba4094a
def c_m16_m_30 : Nat := 0x1ffc4d7656d5519dc031ffd5d5602f751974131ddc4dde46d5409fc576e15e1f5c0d5642dd549f4133687f95e4d7895c8d6f9db856da5b056af2b885604f0a3b68c4a2d288ca20287ce16485560a801d1e5e4da68aa1468b4031e3db2b338855ae22f3449f947b2028031e5b73739eb63ad36b3ca934294f3d3514a7d22947a51493e908f09389cd8b2aaca1f1e1c63716c912218ac4087001191e4b773dc0f6810988425ea56a958a52a94a1522f471d0af4054ef7394cca71f4f1a3b58c62274891223e870a142300328f2eaf40ac42adb2377a84d8a33911429a3035789b42a50a91c05dee0533540a33916b12949b3a02d36395c85d6e154a8ea30f35b91ace4b10ab73acceb24a9d2a3d1684e9f6a54e948a28a8079d167379c4e6c7950e51494223d48e66e710142ab0824011479179b4f671296f15a199666e50e53db4e45286e489d1e7471514423e958f0423914e27383cd892a958a052264488b1e44626216c44870abc20f0214006a53616fb42ac4aa73a54a903a00e77494123798944f162842018eef225b9c46af4ab7fad12b16a84849cca7523345250193b5ce7738bcd8b32540c446d8f27671bc99a23285a600d061c876c73b6a55a688a942a270a7391cb1449a14512328562670440b2394a1bfdadb6cf4454f94ab509e4e65a508151e2b721db7ce4b12ab6cace6a34a87e9f6a556943a3b28089d227339c6a543946a042224479b1cb462b14242b3081c090180354186715887606d8a95ca25238029c8a55a8d412442828a04801d1ddb722d9c0d5bed6cce5ab5669a58939446a509a921b3b34ebb392d8e3b286c7fb1b9a869b139384db129a8464e102692814a5915e1e4578b5c976d95a2f62556c42594d459503d3e4a4ecd36d4ad4fad3a3ce6b38bcdd5364cd052a5ca246281089c51c3c4150acc01347977f68559954da22a7ca9b2a50a8bbedc0a6c2954a512942793896c562300d361a255ba562750954074e9522740950073b94e053314a0926148c51b1c4e70b1c0f8f2e26d12b32a896954a5320542a4e7724990a6229552522914e32288e2b002a3c8ece4273116b6ead7ab4eacd699aa57a9431244ec88aa15676e9cd14643b165654e943a2e588fa15e826a04580c9c00ea8331ca50b6d96572376b9556a3aec912c03d4ef2233baae63136c8cb7aacc8cb27a89e9f3a7ba9a7a54e8f2b228c48079dcdc723716aa4e3918e3fa8d88c2d388ea1f7878c41b31055e0ae800e8f2f2780ed54b3b67b13a9d2a6d167ce9cc7e29672597ca52291a773848de5a711c6e2c90a9c0054794ddd37395ccbe6c7594465bbd6c72511893594acd1e86452b8ee46392f8ceb2d649c4e1f9387cb192c4e5134c464e0f2b836720514006256e4b877229cc467225b6de6221977d5bae9679512b9425e4f90938b4a2d235475d14d644a4e7726b173a5a29151651d938cc46b8f95c3c2f098d424488d5c1e4506d1416c855e04a801ea0c3e92f2cb83bff6d1399c55f156c725a9d675589d4d953a45e8bba29a80b9fce45271d88cf1fcf1e3b58dd227b8889c1f8855e11854c00747d6de44e726dbed6d1a9886a5b3a9664e51353c4e4db51ed459a915b3c6ce7b39138bed272688db1dec6fb1b6c4e4e111a82a6a052d9461644087bf98acfe5156c559154f9f3a28a783954a409c945a51444208500151fdb78adcc427255bc426dc588765b33966f573d4e5509093e824e7d2b9476d1693c1d8e4d38c4c95cc9451c5058f723c48e4dc24288c942129064c4152843a047800ec8e6db90edbab416c44ada2b53ad08cb3232c8a9f2a57e8e23229e8049c5a649951651e8f663c98e663148a1e235885210381320127002e8fe2bdc94e66b916db253132b6332c66aeeaadaa7ba7cac95ea44848af9f5a7889d5a73b971a5125101a39390aca28c88fe215880a1c6865a153304360c281368fef89dcdf6f65b696d1d8995bad6c625a4d5da16a7e6959a50e8e8a29a78271526512310123c28e6631e8a32235885210e824a04b805a002ab7288a30e6ed6db1572a748a3da04830b2d3e57013293c56018d52adf68553e570b5028ca62511442018f5f35dc9d59b40dcb64ad72b48ac4d4a5c835153406cf07395926552514b24058e563798d0ac33589e6212851605b8096016aec0f94b9cae55b612d02b116c09adcab57ac66a42a7ca94c84ceb92a2ca4d271494920147e913dc4b21481201747bfcbaa558952b90b9148b4093c8a2c546871369b1badc22900c7a7cbe054ae50a90ab94ab4099946327cf016db2c2602ed72a25035887fd5c89a7055aa4e682696f55a1396354a268e44e2bd4a551dd44e76102682a4e09938204e001391e5c4d0152b90b851a4f228a153987d7cbbe55d9551a0ca952053c149d4693944450e1c29ac8970b62ac72b91c55d6e452ad469dac0b72eca20e6ed6db1572a748a3da043dfe5e6f2edb6ba7d0d4aa144a045227028063926e09b5494d03731174c09ad92cb59a5094913722094859a0094775d1c92c504b0ec9437250cc9432989494223705a614252e80e6ed6db1572a748a3da043f4d4f58b918cda3f338eb6dac4e4a35a4768a432018c783f1c99c553944e4e390d10c3258a0e265878e41659056a103828e078aa32bc39bc9b6da54aa102806390acd58b3422cccead14cb16f255e9137217a808b1c8dc7079aba662b190dc552b141bc37e8d8dc34970c8ac2245057a11781de05ea354ecd04d312ab6272d09cb127252a9127216a80271caa66a9909c55a940ec37270daa34270c89c223b016a00aa3c3b5d0da6832b8ac05b2c9559e4d2651382ea32dce80e6ed6db1572a748a3da043e3b1b1c8dfebf368b63c3a055b6c74191c55ded957a35026d278be3c8d4e43b54b4c43ad5ab4da66a956a51a7238faa32d88da2221055a13270149c023ac70b6d965723269141603aec2d8aa0cde5723722992bf55a8eb02dc39bb5b6c55ca9d228f6810f7ebca2ee2b77aa4e62957855b16962950653e54a9d29d489091494014e4523224be5293c8c52064685195c5c713744711146de1578448405cab10f24b556c4d8ad4054ce54e8aba94e452fd48a4ca0146c9139c2c509c46218f7f2740ab6da1d227485c0a5528ca44510454a0782e6d0b6d965723269141603aec39bb5b6c55ca9d228f6812303e96f4f977cad52b10eb62ac4aa83a8337953a41278bb5cee4538149c922d00a27388961f8e2c2c55641e5d5db646e5559b4471ee5731dbfd02b036db34ac33254ae5127749cad55058f24490cc54a0782953087875c8626f95b4f60456d950752ad48c51a9457d01b3aace4623724c8d2fdc9cb201469d192c4cf0d942df0ab427707bc0f014aa32bca22449b0f1f267f157bb7456018fbf76570171b247e159a43e8af2353c62da2b41aca6b1134bb212da2cb157290e49c3525574915523ae8aea26ec9228a689dd1f24784e1da1869113244742111442d0e442cd09b4090e01b594d9065296c1edcad1e7edb519c4131cfdbd963af94094c57588789dc076e15b7cae0156e55a954854834ec537d9ca62acd50e4528e248b0fc0d68f1cb81edc2b292c43b032b02329f48950bd3eb4a3d235472ce9138a4caf2b1389e51f947131abc4770f9c2b1282158018f1f395c1d4e2f00a76b994cf54294e858b72ac34395c81509379348ca12821407b2ca30e0e2ec32b74a8c92038d1e06d74956a3cca47bb4391ae05b6cac56ad96b4d82d4254ab522b44950073a24e4f2a9ca2b19145c5122440b0f942c50a9c0e700ad5d87e79fb7c09c48e3f04c707176b90b8d524901c68f036bb02a932a53a14ad51291e6523dc21e3cad7656db56994275b9605912257872f036195ba5464304cc21cfdbdbe2ee74f91c7f4087a78b65a4ab5022106c72909b6f651d88d5ad54874f9d2b3489d138039d9e7179b4e6aa8ec712490ec3ed0d1c06f47015bd36d95b2426a9c9a1762c09809e5a9b9609522e942b4ad2900ca3dcce2ae353cd0533b28ac5228a2894f1e946e66194b84e8211a484256009795787a65e24e6f15b336a989a04e62a8988b601196a4e52752aca481190133d94ed938a18d4f339c8c592b138a8b289c87a51b958649a1198843902140335467407177b658ebb52a4d1ad025b07dfc7c1dbe2156c5589549953a44a76b8d9eac528cfe6523387e08501954194a2f926
def c_m16_m_31 : Nat := 0x73f036595b95564f00c58ebb2b8a9c49e3903c7db5c8f6e764ace2b00ab77ad96b42ac4e9b2a4528e3a30e8a5a25a7c29c926e7972b35358f923d78f2773928cca1c28321304580de007a37bb7b4d8d5aa73c9ce393b5b7c4dbaa13d81ecb2c83fbf794c8ddae71c8ce3ecae4e26c75654a9d1d8ab914d94c9ec9a451c28660655961fcb7da5c876e73b80d5b6ace9bcaa5205475f2e5537558e4c58f25322287121938135794476906
def c_m16_m_32 : Nat := 0x2cb4f95c04ca4f158063b92e8db9a2e4fb676ca4af5abb7addeb64a5528e6a31e8a2322268049c526eb9b2264b989a53d94523d88df620481d204d80e2022800ac8e6f21589a2c615016ab414912e86400a8f9f315c917115b25661d88560156bb12ab4aa46a54a8a4a0266e29a8a686990e5969469c51ec45070ec31a032801aad8e620c39395a4c55ba812e8063bb81aec05929524856690e85539d14e6613923ce2373622c4db036bd4ad88ca4da38fc8d8a30ec8a69224ec853b2015478d9b8ec6c511a24c672b18974523314223d48dcec0c5d018ac042f00ccc02d802f4a183a3c8762156c959ec75da4c8951d8c2a28e8929bad0531500a3c28ee732e9248ca0c2818a0481940075064d8777dcdf72139c452627d80f5f1d5c4e52252254717916d451d9019376cd933574d1933acc4462d14a6b281495b1bcc6d2ea89ca242828a406e8126033800d48ee5b9bc8b711595bb2abb1c74662ca8a7a00a72b75b2d0933d896539b9c2d072819a0481c08a002a393c45701589a4c7628e80b75b0a68293a5d0a83140900ccc431021c8560156faec9e2ae568ab5324f2481c031e7e42b8b91c03ab8aa6d1e5714544dc8a6e295a9947a24f659279147223002ab60f2453b8ace69b8094db6b310ccadb125cc0632ba0ca7fa996a47928d6a231246e8a7722568459d88c6c531aae67c946e489711964454901443d410b8d42c5898c422af071a19485ae032f0012c8e2e26bb116aa649a018eedb88d4ccdb019caa352a36a735290d49fda4768eda2b680d9bb668351313446350a36263508cd4223506f615d81134bb4af0cae26b3454ea04a24d8e6e06ab196ea448a099b4390ae2e5710ac05ab354b53ad4454fe64a95c7600a6e29a298b201c505133446b0fc56265021d5787915c8566728ec4e06a349a22a3b0178bb5bad956293a8071e4ca5126834135916e5d144
def c_m16_m_33 : Nat := 0x1cfc0d9656e55593c031c8771158a5621580f593d5cb5525505516731c5463d1473bdb8a6db454e98b25149271f347051449ca26488ca2228722d06821401147d95cfe4e2f036454a95198abbdc8e56aacfa711c2800a8fe5bed0cf62b7f2dcab38ac02ad8eb45ac9b4ae8a909c9c9a66295fa522914a30fc8aaa008c772b1d9672e95a649250f9143ba8e0ac3328bba28489921c35060a16984de1128408c04680114a78880e1ea6cb5c753647218ec014cd539e4c8a2391470e14806390a4e15b7ead9faed6b75ad8a4b3aac16ae6d291695aa41dc8e5a32a8a291b966b59a3e56a955653a8f163af8e6a3658a56235889dc1c7701be04f803ea30b220c3996caab12ab65ac8a4ae2aa9ea42928969c5a5168e5a3328a5a20a80a9a164ca902a3ea8e2a32a8baa285899e22785be065810a002d23c7abb62ad3645586b8aa43a732874895198a2a00a75a8cfa7a5191c5d24388a3050b14205002d171b6d92559a4ce65318745623013e38f271329449a3116864120094791567b23abb589541548551670e943a4528e2a30a88c05d8a3d48e0a282898a224870e184858a15881409003a3f7f7dd2b54ab8db6d365a9d3e70a9429eeeb59a89c70519145b238e143110cba5110c1fe97da5bc5681594d62357c55a6d60b573d54952453854d352b946a45a8e8a2b0053ba4e692fc4a311efc71519144c9114c3c70dcc34508410a00ea3fdef77b6ca4d5cb10ccb7352c99cae352a90ca423288dc9a49244a4907a38cc8a5b1eda6279689c54271289c3e7b0eda38230c8cc2e4b099041e37059a410481aa00552eb0be2ad8ab23aa92a44a8b3494a1d1c7451d0071e4e8a3838c8e2e4898e1e48592108514085001d578797de356b7d6c5a5a14967f5931944fa4f99939f4d2d2c464a15245248d5219462790c823bd4e7f2afc7c661c1e86482175454521320844520b4282452031b8099003491ff37ecd693592094d3524d44ca4f9292dd494d189643209004a399287d31c1b86d3192985d3154c44b0e1282cca09cc2330374006e479156db25a90aa22a70a9acb648a8c2a2b058029d8a3e38e0a3297498e16584a08500255d96216db2cb64a4d228340b5b10c4091016db2c762a793882403169b0c26026d328340b17db2d869b4994c863311809d4da652e914722d04814031fe77025aa762157c55e156cb592d605523d40548b51d1452d1094024f673324a2725147ad1d4e1e36992c44b0b1c28f062c0cd01355b070179aa5e5b239685e59979605e573a94d9523a93994a6520ea4765145e44239088e402f8cc5e289787c8e1e2387591b97864be115182cea0946818ea002f95d878f1371b6d76832b8ec5622c5559e147732894321506d6e4b94a16db2c762a79388240315daacae464f238e463300586b8aa4ca640a809949a4450e142d02d4a511641cc7726595f621196c75a7d6452576548a65117938464a1d1d3461d14b240148d9f2434806a1c238646a171485046137c2cb206340c5e001791e53734dbe466d9196e8e5b2396446572c948b24e11934464a4d228e454f8f0462a1a88131f11870f6191185a46142384d311918386a0c1182cb208118088e001191e5dedb66afb519cc573607eade4b78b79cab6eadaa5e62ad6c4a5a1b9645e5237939d4ab79206e4517900a63c178ef33b2cce822bcca44a272c655e171284c4a0b4e8273011b800ba47897988425b25686e59519639561b9490a51109387e4aa792842481f918da4517913940238f64236449c421f3a8650a17108571141084cca119383790b51826420224047e006194187f9de39626d0ccb2cac4eaa8a910c9ccd252b94a12920b451e908740158ed75b988e439f4ece382f0c8d42e889e4c4a0f1c3710b208247083c0c56012c004247fdde4b789b9c6b6aad68425995964a2523d944b4e1d2a6e4a1592056461b91462425d00d63b908ec56395c80b1f10876b1c18866b193b85d113ac4c560e5c2d62091080842003891fa57095ba55b25645658955a5527d38d4c152c94a95291481d1974560267b29d8a4028faa3928c9e2e58a0e26888a61c2860a168848a10781960288032ad8860dd3b54ab6da15659589559a6d2654454e6556943a40a8f3a3128a2a01a4058f8e3838caa2e38a8e28389ca26686e2d9089404700451e2426da5aa425a15647e58dd48924e253254abd29748952094610914d40198edd3994aab21f47d91c446482171c54f14144c420b2d822f022404b007d419224f14a4407115887606d8ab22ab8aa44a40a8ec51d105365a28c5201478519145c513488e162830a004a2db67b2d715559fc8151d8ac34f0a3992488a1c8c45619002a3ffb7b2cb5c6ab3c8c65d0f12b54ab6da1d64758a55da42a70a954a4168cc5622ff7da9d466c5191c5c713144490b24250c8314047001d1aa55b6d3649586bb48750670e904a28a84a9947251b94652e389a4470e45920480255885869329809949a2d02d5e529101fef7d9dc8a271129944a5c1896df575492bf482391df465d147e40438f6f3c1f8ec52361cc4f2aaca97299478461cac64fa1524529142c4e9131584470e5483150b13826b09242290518809f015d5b96451974
def c_m16_m_34 : Nat := 0xe7e06cb2b72aac9e018f6f977381b62ac8a99cc6571972b7512813e95caa4f042800a8fbdb9b6dcdb20d4c0dac8d4a73528f6a24d254d48c671cb66ed954d451d93363f350f9343bd89b623d8453410d800d48e9ab9eee49b8884dc29326ac0dab52a87a9a2a3312896962d25528e7a37193449d10d372f8a6728dca0d257482920145c516344ef121784550890821305340cd029401d47db5f0d79a5e4d735dc65716db89e64dd7055b2565b543d47f514d38d4d9530d4b5d2ad48251c5465cf65a37168c652dbcaa62286c94d1f9187891ddc4cd125c4450f9438d0a4c226a0225441644b9061e5e6f177789c0d3e88a8c2a22dc5355168051fc9a4510824031e6d7945d1f732b9c596e15995f64f590f621396c7656455075390944ca4e3d2714915239463b913d4464f6f37378d45e2716880de1ff45c66159c54f147c4cf1264479116422f0815814b022b8009650614fa2c66265d2b82c0316fb2ce6667d3b8ac436e07bade47e733dbe56e1c98915c957115b17950b51bd44f4b65568eda35e8c5a20948089f967d79ec847839d6dd72ad39640410fe23c58e89432e899e1fa8536112d013aac839bbbb72adb4454c951b8c29ee813e28ae545081c08547b79b398cbd5aa2100c79f77b0559154fa22a73338cb5550a449f14772e95c54a10d8e58879f636599bfd527d15c8e1e57732dc4b6e2d98b651d8875c1d6c4e512d31748ad18b44ad10b3f2cf6b3c1cec7372caab205c7eb1dac55713ac2ab082c147021395911844174
def c_m16_m_35 : Nat := 0x3fb89aeca5aaa13a8063ff89aecadaaa33b8063eb81aac85baa93e8266d0fbe06ab236eaacfe09abced0e2e66fb64752670e90c55eeab3b971c491585400e8f7ece9f137ea84ba018f2f12a9c0d6622994d601d6db3472c884b12f29d2a6cf9393a8a4e13921545a4fd7129bba667990cc5539469d1251588151fe4765a1d1468519345c8e0a9a829908dc00924711dc076e259c96625669591d62753a54ba33a7ce9c3a471a5449ce57039b8a554944e4058fd23b48ea5cb12144050fb437005abb0e2e66cf3b6aa24ee2ba303cbc5dce66cb4d9cc45bad544a04eca152ab13709924c3f08cf94bc8ed92b55accab016b23f2b66a82a9eea6fa8d29c392476908a35689291bba68b946a1d203c7e461e147451c9385c820afc2970240600ba47e45e497315c5f666d8915c656cf599d645256a558554754eb4e1992a424875124244614e7c211b0a6aa940ac3f38efa3968e0a2e3b0b72282855614210108c017800f49cc3dcedc8b39ecc5ac9eca7fa98e4a32b27ca49c3524ce8e25237e8bfa22e723944e505902e3c330e4cc38a8dde2e3909f6237889e203870a41921054a4006b23cb9db6c55f28138826730d9e66cf4d7fb5456018fc2bc8ee24b712cc3aca6a63a8ce9caa44a8d2a27105371caa52894a07271490520147e71da4752e989ca222854e008af8294930f22b38bacc7acdeb23729faa6ea7de9c45238ac8bea0fa7e79f3a6ee901e3c78efa3978e1e2e78b1e27e854ac14784ba006123cbc59cc65fadd108063de6f24b7d2dc25368ace2b3312b64acd2b24f29faa62928d29f9a716967a2ae89ba2167b29e166e594d65229456505900f43f48f0bc39250b904227857a115800e4b84a30dce66cb4550a04fa5d9843cbbfa3c75f2a32d806388acdcbb315ccabad904b3baca5ca72b29aea32b27cac9c4124d048eba28ac86b9a0ac50b91ae442b100ac3c410ed043ab8e6e37b8b95c242b08ae156b04ae00812dc0f74bc8ee2eb6d2ce4b31eb69ac964a72329969f7a72e963a4ca491ea35a8b3a292883a1a276e9ba250b90123f9e1585c4e1649d624e88b6153300c8401b800e4a44bb0f27b736ce7b30eb3dac99ca723298f4a3da7ca49c3124ce8e29236a8b2322b6723940e4e390363c230ef639290df62e3109ce223d07ea1ca86f6152903aa005122cb479cc6cca471c86e5d24c3cbc59cc65fadd108063e3b9b22a9b3995c45ba953a9749e29002a3dfe4573773b3cc2ac8a9cc45fad54028fa772e285609002a3f66f75bda6f24b38904dc37367acc9b226b67acbaa72a9ba9c5724a68d2a23a6e5312a63f58efa3a210b9042bb89e6152f04e6115842e0425004a0065237399b2d1542813e976612bc3dfc5d9e64ee5d158063f08cf2353726cc232cd64b24729cd4a64728e69d9a71a4969a48d48d232248c88471fc8c7e351b8d46a591451c50993a64a99188c43230fe637230c88c2e47054d4049801ecb3cb02e8e10b6d9637133f9dc12018fcf3f8bb9c02ac8aadd3153854495117229baab50a74eca3a97143f142800a8d9e66cf4d7fb5456018fcbbdfaf22b3992e2eb33ab227299aa36a70f499ba49e914a366882720efcf373caad289289cb253c8cf2294804a1f95877b1d145c8a13444690ab4006e5f01efd9d3622ff51974031e446713d986e641d8cf5b9d6cf59d5649a543d4e7519d38a64cf51073f118dc7351c94f233c80621ff4755172984cf0af422f002696e1465d14416fa3ce622752e88c17301361efd9d3e9b478dc4e22e55c97144f0980151e477155b87665567559754cf519d3a74e751cf469d14f3f1ce47351ccc7273c94f1dbc7471b1c64f17544470e3c2bd00756e1261f1e27b71accaaf56b36acb2a82a9d6a3aa736938a36a8929fda6bb1d46a4629027ed1da4753748b8ac22387de1628492002923cbc5d9e895985626d8ab26a98ea33a712883a00e7bbb544a4448fce3b38de5c7139c4515580168f7ece9f137ea84ba018e2e66c8aa6ce15116aa24eca2e8a9401b709e2c43c8edc4b38ac9db2567b23a9f4da33a70a983a34a8a29fad76aa894945221c7e51d94745171c4e511142a7071400947195c4f6f95b8b673d98b59bd644253cd4cf4e7d278e5a356893a22f7139d71655294164ea5948d4028fce3b78dda2e789e46f11443f50c1c0900faf424c3f1af82b9d2e2ab722c09acb2ae7a99a9cea60a962a4d28989fda7b29c8a6ee949250a910a3f28eda2eb89d222287ce1a4858a144800948fc6bc8ecc7af52bb2aceeb2faa34f351ed384a49d522546f51353e94e45351ca2720247fb1d446ef171b83e50b1c29109341c70514085001d91efccd9154fa62a70e8829aaa33b28ea5c50a9403002a38bb1b2c45fa892e8a6472c4ba0f79b89edcdb336ca7accc4b23529aea32927b69c2923a68dda29e8829cb66a297f64af920a4028fde3bb8dca42e3108fe224873e15983920a28010c8f2f395c5dced259fce2acd6b23a9f4c74e2d1c73994e5672944e4e391276717cb8a27288ce1b8d1c1c70015251264d87e6dc44266656d9592895ba65a8e29c3b25b2a54993922d46d516b449d118679d9e72d9b8a6a5998e50893923f38f163b38ea22e4908b21fb8572072100ee00472912eca52043b3d1e2ee6b351a2ce6572991c85f6f778a24f6773882c10a018063f3ef99bc9edc5b66ecccb136c07ada6b3212cbaac4aa5ea87a9de9c272672ab482d10d422d00f35188d132a958a1b227c7ab1ddc71117cb88c2c2b0549c003b2ee0f72bd9ef2db8aedb2b62eca252d88cb3212c8fc9ffa70ec905a3928d4a19a7e211c9a6eb95a2442b100a3b9c545c4216ac584e14ac4ef0a9c08500dc00c24791b9c46e6e4d986e5b129673591b94e4a4ecd386e4c129184a43128fc4a39928d44a2a928884a1d9b85c4a151b82a6e024c064a002591f9f2f478bb0d61256cd59353b9ccc64b1386bb24ac5223c813e9dcbe5d2c28a9a064800aad83db6f229373ed95b09ac07ad9eb3232c9aac232a4aa7da712499c9e41686291b90c555941e422b0e2232310bae2ad8a5627287da15e80de01802391e44e711d9b84e6c5571559d5644e53d538c249138dc9a3554ac4e28545c76131383f500d400c256c5794a1b9ccd968aa1409f4bb309021cd37175b8b6c2d985e5b2d66b592d513524d4534ead153444d0d33774d532512888b204c76b17128484a0aac08b001791e5dcd9ec8a9dce14ed589dcba4515864034405b69f31899b49e3109cba498717336db2d3954996c8624a88bf5427651d49245168a940900d2e165add469f3995c8626793b9ccba2b0480c031f1e27b73b276c1d6e95b2d664e5910950f53ad2d149c51846449090cb411cfc73e9ce76ea3248871fec78b1dceb63658ba627588d6166856e07e8052002d23caee22937399559d5644e56ad4e625194944524ea7938524c2d2d149959125e3fc4fc93dccef7679cad544b8f123b2b0e8c436993c5c7a151c4ef0b1582bb03c4088a002991c576e4db255914951b539a94db516d385a4c1a92db49cd13f3e94f13235c7ff1e14767e1b245c52154c4e90b242a6203bc09f0096801b5625107b2dd8b73119c4826e919b8f5b1e9645a539193b94e3d3194b5526b467d125a447d0eb3f64f6463c2ce55372cd55292ca0b227c7f51da28759173c44b0a91808aa017c007a47171b6596b955a4506c7bbdec5799dc51664d8cf597556f554d4fd4ecd38f4c352c4a49bd137e99ed26a694ae44290123b78e922e25099e229857213784208f017402d5745116c4085b6cf198997caa2b10cdc1e5e2ce632fd6e884031ed171159b91661596db59c5648253f53cf4ead3994d9d3054b1526f451d8fa73d9cf1b3b54a1b22448111e3c7691c5c5c6616ac49111bc38b0a918137027c004e47bf9bc5dcecf336588b55427d3b974560900c7b35e6d73d5c856c919b05604566556b550953dd38f44d51053f24ec935249a924148b11df44eb111183cd0e443690cc58a15aa3e1ef6f93dd89731dc476e733eb23a9cea3da8969d8a716953a4228989ca23f9d9c7471ba464917644d311243cf0ec7321858552108524087005d1ef379cde5373cdc496ccd988a60256446541194c7a511a9388a4c1592a9484d13b39158a1b2711876561bcc5c6a15ec4fb11ec45b0e95838560a9e813300cc0135626587e919efb7b6dc48a6e25b29664d9256606d646a539a93bb4e119306a482512463f118f693b6c9131d9a85c7a139184d3116c3a90e2436460ccc2bb086c18904a4088a001194f1441ccb727892cc3adf2b37ac884add46d4eb4eb53074af5187e44b4fd13b6ce7b356cbe52ad4764ec922246a21c7671d1c4530e3430f005514fa2cee627d3b8240716db3d9154e54ee631854494fd6ea8502772e91143850ac03771361c4726e25980425b3596672593295b954654eb2511c93a724e2c9306648b520744b8910a63d9f8ee4e3b1cdc663564bb928298987e25648842201c76a61d1385cbe1310844b20de42aee066408d6001d57960529c2499464610c
lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
lemma zmod2_add_eq_zero : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
lemma zmod2_neg_eq : ∀ x : ZMod 2, -x = x := by decide
lemma zmod2_eq_one_of_ne_zero : ∀ c : ZMod 2, c ≠ 0 -> c = 1 := by decide
lemma zmod2_eq_zero_of_ne_one : ∀ c : ZMod 2, c ≠ 1 -> c = 0 := by decide
lemma zmod2_poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
 ext n
 simpa using zmod2_add_self (p.coeff n)
lemma zmod2_poly_sub_eq_add (p q : Polynomial (ZMod 2)) : p - q = p + q := by
 ext n
 simp [sub_eq_add_neg]
lemma zmod2_poly_sq_add (p q : Polynomial (ZMod 2)) :
   (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
 have h : p * q + p * q = 0 := zmod2_poly_add_self (p * q)
 calc
   (p + q) ^ 2 = p ^ 2 + (p * q + p * q) + q ^ 2 := by ring
   _ = p ^ 2 + q ^ 2 := by rw [h, add_zero]
lemma fibPoly_zero : fibPoly 0 = 0 := rfl
lemma fibPoly_one : fibPoly 1 = 1 := rfl
lemma fibPoly_two : fibPoly 2 = X := by simp [fibPoly]
lemma fibPoly_add_two (n : ℕ) :
   fibPoly (n + 2) = X * fibPoly (n + 1) + fibPoly n := rfl
lemma fibPoly_monic_and_deg (k : ℕ) :
   (fibPoly (k + 1)).Monic /\ (fibPoly (k + 1)).natDegree = k := by
 induction k using Nat.strong_induction_on with
 | h k ih =>
   match k with
   | 0 => simp [fibPoly]
   | 1 => simp [fibPoly]
   | m + 2 =>
     have h1 := ih (m + 1) (by omega)
     have h0 := ih m (by omega)
     have hlt : (fibPoly (m + 1)).natDegree < (X * fibPoly (m + 2)).natDegree := by
       rw [Polynomial.natDegree_X_mul h1.1.ne_zero, h1.2, h0.2]
       omega
     rw [fibPoly_add_two (m + 1)]
     constructor
     . exact (Polynomial.monic_X.mul h1.1).add_of_left (Polynomial.degree_lt_degree hlt)
     . rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
           Polynomial.natDegree_X_mul h1.1.ne_zero, h1.2]
lemma fibPoly_monic (k : ℕ) : (fibPoly (k + 1)).Monic :=
 (fibPoly_monic_and_deg k).1
lemma fibPoly_natDegree (k : ℕ) : (fibPoly (k + 1)).natDegree = k :=
 (fibPoly_monic_and_deg k).2
lemma fibPoly_ne_zero {m : ℕ} (hm : 0 < m) : fibPoly m ≠ 0 := by
 obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
 exact (fibPoly_monic k).ne_zero
lemma fibPoly_add_succ (a b : ℕ) :
   fibPoly (a + b + 1) = fibPoly (a + 1) * fibPoly (b + 1) + fibPoly a * fibPoly b := by
 induction a using Nat.strong_induction_on with
 | h a ih =>
   match a with
   | 0 => simp [fibPoly]
   | 1 =>
     rw [show 1 + b + 1 = b + 2 by omega, fibPoly_add_two]
     simp [fibPoly]
   | k + 2 =>
     have h1 := ih (k + 1) (by omega)
     have h0 := ih k (by omega)
     rw [show k + 2 + b + 1 = (k + b + 1) + 2 by omega, fibPoly_add_two]
     rw [show k + b + 1 + 1 = k + 1 + b + 1 by omega, h1, h0]
     rw [fibPoly_add_two (k + 1), fibPoly_add_two k]
     ring
lemma fibPoly_two_mul_add_one (m : ℕ) :
   fibPoly (2 * m + 1) = (fibG m) ^ 2 := by
 have h := fibPoly_add_succ m m
 rw [show m + m + 1 = 2 * m + 1 by omega] at h
 rw [h, fibG, zmod2_poly_sq_add]
 ring
lemma fibPoly_two_mul (m : ℕ) :
   fibPoly (2 * m) = X * (fibPoly m) ^ 2 := by
 cases m with
 | zero => simp [fibPoly]
 | succ k =>
   have h := fibPoly_add_succ (k + 1) k
   rw [show k + 1 + k + 1 = 2 * (k + 1) by omega] at h
   rw [h, fibPoly_add_two k]
   have hc : fibPoly (k + 1) * fibPoly k + fibPoly (k + 1) * fibPoly k = 0 :=
     zmod2_poly_add_self _
   calc
     (X * fibPoly (k + 1) + fibPoly k) * fibPoly (k + 1) + fibPoly (k + 1) * fibPoly k
       = X * (fibPoly (k + 1)) ^ 2 + (fibPoly (k + 1) * fibPoly k + fibPoly (k + 1) * fibPoly k) := by ring
     _ = X * (fibPoly (k + 1)) ^ 2 := by rw [hc, add_zero]
lemma fibPoly_pow_two_mul (a u : ℕ) :
   fibPoly (2 ^ a * u) = X ^ (2 ^ a - 1) * (fibPoly u) ^ (2 ^ a) := by
 induction a with
 | zero => simp
 | succ a ih =>
   rw [pow_succ', mul_assoc, fibPoly_two_mul, ih, mul_pow, <- pow_mul, <- pow_mul, <- mul_assoc]
   congr 1
   . rw [<- pow_succ']
     congr 1
     have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
     omega
   . rw [mul_comm (2 ^ a) 2, <- pow_succ']
lemma isCoprime_fibPoly_succ (m : ℕ) :
   IsCoprime (fibPoly m) (fibPoly (m + 1)) := by
 induction m with
 | zero =>
   rw [fibPoly_zero, fibPoly_one]
   exact isCoprime_one_right
 | succ m ih =>
   rw [fibPoly_add_two]
   rcases ih with ⟨a, b, hab⟩
   exact ⟨b - a * X, a, by linear_combination hab⟩
lemma fibPoly_dvd_of_dvd {a b : ℕ} (h : a ∣ b) : fibPoly a ∣ fibPoly b := by
 rcases h with ⟨k, rfl⟩
 induction k with
 | zero => simp [fibPoly]
 | succ k ih =>
   cases a with
   | zero => simp [fibPoly]
   | succ a' =>
     rw [Nat.mul_succ]
     cases k with
     | zero => simp
     | succ k' =>
       have hadd := fibPoly_add_succ ((a' + 1) * (k' + 1)) a'
       rw [show (a' + 1) * (k' + 1) + a' + 1 = (a' + 1) * (k' + 1) + (a' + 1) by omega] at hadd
       rw [hadd]
       exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
lemma fibPoly_dvd_add_iff {a b : ℕ} (ha : 0 < a) :
   ∀ d : Polynomial (ZMod 2), d ∣ fibPoly a -> (d ∣ fibPoly (a + b) ↔ d ∣ fibPoly b) := by
 intro d hda
 cases a with
 | zero => omega
 | succ a' =>
   have hadd := fibPoly_add_succ a' b
   rw [show a' + b + 1 = a' + 1 + b by omega] at hadd
   have hcopd : IsCoprime d (fibPoly a') := by
     rcases (isCoprime_fibPoly_succ a') with ⟨u, v, huv⟩
     rcases hda with ⟨q, hq⟩
     exact ⟨v * q, u, by linear_combination huv - v * hq⟩
   rw [hadd]
   constructor
   . intro h
     have h1 : d ∣ fibPoly a' * fibPoly b := by
       rcases h with ⟨r, hr⟩
       rcases hda with ⟨q, hq⟩
       exact ⟨r - q * fibPoly (b + 1), by linear_combination hr - hq * fibPoly (b + 1)⟩
     exact hcopd.dvd_of_dvd_mul_left h1
   . intro h
     exact dvd_add (dvd_mul_of_dvd_left hda _) (dvd_mul_of_dvd_right h _)
lemma fibPoly_dvd_mod {a b : ℕ} (ha : 0 < a) (d : Polynomial (ZMod 2))
   (hda : d ∣ fibPoly a) : d ∣ fibPoly b ↔ d ∣ fibPoly (b % a) := by
 induction b using Nat.strong_induction_on with
 | h b ih =>
   by_cases hlt : b < a
   . rw [Nat.mod_eq_of_lt hlt]
   . have hle : a ≤ b := Nat.le_of_not_lt hlt
     obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
     rw [Nat.add_mod_left, fibPoly_dvd_add_iff ha d hda]
     exact ih r (by omega)
lemma fibPoly_dvd_gcd_iff (a b : ℕ) (d : Polynomial (ZMod 2)) :
   (d ∣ fibPoly a /\ d ∣ fibPoly b) ↔ d ∣ fibPoly (Nat.gcd a b) := by
 induction a, b using Nat.gcd.induction with
 | H0 b => simp [fibPoly]
 | H1 a b ha ih =>
   rw [Nat.gcd_rec, <- ih]
   constructor
   . rintro ⟨hda, hdb⟩
     exact ⟨(fibPoly_dvd_mod ha d hda).mp hdb, hda⟩
   . rintro ⟨hdm, hda⟩
     exact ⟨hda, (fibPoly_dvd_mod ha d hda).mpr hdm⟩
lemma poly_sq_derivative (p : Polynomial (ZMod 2)) :
   (p ^ 2).derivative = 0 := by
 rw [Polynomial.derivative_pow]
 have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
 rw [h2, map_zero, zero_mul, zero_mul]
lemma fibPoly_odd_derivative (m : ℕ) :
   (fibPoly (2 * m + 1)).derivative = 0 := by
 rw [fibPoly_two_mul_add_one]
 exact poly_sq_derivative _
lemma X_mul_fibPoly_even_derivative (m : ℕ) :
   X * (fibPoly (2 * m)).derivative = fibPoly (2 * m) := by
 rw [fibPoly_two_mul, Polynomial.derivative_mul, Polynomial.derivative_X, poly_sq_derivative]
 simp
lemma isCoprime_fibG_deriv (r : ℕ) :
   IsCoprime (fibG r) (fibG r).derivative := by
 have hX : IsCoprime (fibG r) (X * (fibG r).derivative) := by
   rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
   . rw [show k + k = 2 * k by omega]
     have hd : X * (fibG (2 * k)).derivative = fibPoly (2 * k) := by
       rw [fibG, Polynomial.derivative_add, fibPoly_odd_derivative, zero_add,
           X_mul_fibPoly_even_derivative]
     rw [hd, fibG]
     rcases isCoprime_fibPoly_succ (2 * k) with ⟨a, b, hab⟩
     exact ⟨b, a - b, by linear_combination hab⟩
   . have hd : X * (fibG (2 * k + 1)).derivative = fibPoly (2 * k + 2) := by
       rw [fibG, Polynomial.derivative_add, fibPoly_odd_derivative, add_zero,
           show 2 * k + 1 + 1 = 2 * (k + 1) by omega, X_mul_fibPoly_even_derivative]
     rw [hd, fibG, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
     rcases isCoprime_fibPoly_succ (2 * k + 1) with ⟨a, b, hab⟩
     rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hab
     exact ⟨a, b - a, by linear_combination hab⟩
 exact hX.of_mul_right_right
lemma squarefree_fibG (r : ℕ) : Squarefree (fibG r) := by
 intro d hd
 have hdv : d ∣ (fibG r).derivative := by
   rcases hd with ⟨q, hq⟩
   rw [hq, Polynomial.derivative_mul, Polynomial.derivative_mul]
   have h1 : d ∣ d.derivative * d * q + d * d.derivative * q := by
     have hz := zmod2_poly_add_self (d * d.derivative * q)
     have heq : d.derivative * d * q + d * d.derivative * q = 0 := by
       rw [mul_comm d.derivative d]; exact hz
     rw [heq]; exact dvd_zero d
   have h2 : d ∣ d * d * q.derivative := by
     rw [mul_assoc]; exact dvd_mul_right d _
   simpa [add_mul, mul_assoc, add_assoc] using dvd_add h1 h2
 have h1 : d ∣ (1 : Polynomial (ZMod 2)) := by
   rcases isCoprime_fibG_deriv r with ⟨a, b, hab⟩
   rw [<- hab]
   exact dvd_add (dvd_mul_of_dvd_right (dvd_of_mul_left_dvd hd) a)
     (dvd_mul_of_dvd_right hdv b)
 exact isUnit_of_dvd_one h1
lemma fibPoly_eval_zero (m : ℕ) :
   (fibPoly m).eval 0 = if Odd m then 1 else 0 := by
 induction m using Nat.strong_induction_on with
 | h m ih =>
   match m with
   | 0 => simp [fibPoly]
   | 1 => simp [fibPoly]
   | k + 2 =>
     rw [fibPoly_add_two, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
         zero_mul, zero_add, ih k (by omega)]
     have hiff : Odd (k + 2) ↔ Odd k := by
       constructor <;> rintro ⟨t, ht⟩
       . exact ⟨t - 1, by omega⟩
       . exact ⟨t + 1, by omega⟩
     simp [hiff]
lemma not_X_dvd_fibG (r : ℕ) : ¬ X ∣ fibG r := by
 intro h
 have h0 : (fibG r).eval 0 = 0 := by rcases h with ⟨q, hq⟩; simp [hq]
 have h1 : (fibG r).eval 0 = 1 := by
   rw [fibG, Polynomial.eval_add, fibPoly_eval_zero, fibPoly_eval_zero]
   rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
   . have h1 : Odd (k + k + 1) := ⟨k, by omega⟩
     have h2 : ¬ Odd (k + k) := by rintro ⟨t, ht⟩; omega
     simp [h1, h2]
   . have h1 : ¬ Odd (2 * k + 1 + 1) := by rintro ⟨t, ht⟩; omega
     have h2 : Odd (2 * k + 1) := ⟨k, rfl⟩
     simp [h1, h2]
 rw [h0] at h1
 exact zero_ne_one h1
lemma natDegree_X_add_one : (X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by
 rw [<- map_one C, Polynomial.natDegree_X_add_C]
lemma prime_X_add_one : Prime (X + 1 : Polynomial (ZMod 2)) := by
 have heq : (X + 1 : Polynomial (ZMod 2)) = X - C (1 : ZMod 2) := by
   rw [zmod2_poly_sub_eq_add]; simp
 rw [heq]
 exact Polynomial.prime_X_sub_C 1
lemma fibPoly_three : fibPoly 3 = (X + 1) ^ 2 := by
 rw [fibPoly_add_two 1, fibPoly_two, fibPoly_one, zmod2_poly_sq_add]
 ring
lemma X_add_one_dvd_fibG_iff (r : ℕ) :
   (X + 1) ∣ fibG r ↔ 3 ∣ (2 * r + 1) := by
 have hiff1 : (X + 1) ∣ fibG r ↔ (X + 1) ∣ fibPoly (2 * r + 1) := by
   rw [fibPoly_two_mul_add_one]
   constructor
   . intro h; exact dvd_pow h (by decide)
   . intro h; exact prime_X_add_one.dvd_of_dvd_pow h
 rw [hiff1]
 constructor
 . intro h
   have h3 : (X + 1) ∣ fibPoly 3 := by rw [fibPoly_three]; exact dvd_pow_self _ (by decide)
   have hg : (X + 1) ∣ fibPoly (Nat.gcd 3 (2 * r + 1)) :=
     (fibPoly_dvd_gcd_iff 3 (2 * r + 1) (X + 1)).mp ⟨h3, h⟩
   have hne : Nat.gcd 3 (2 * r + 1) ≠ 1 := by
     intro heq
     rw [heq, fibPoly_one] at hg
     have hdeg := Polynomial.natDegree_le_of_dvd hg one_ne_zero
     rw [Polynomial.natDegree_one, natDegree_X_add_one] at hdeg
     omega
   rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (Nat.gcd_dvd_left 3 (2 * r + 1)) with h1 | h3'
   . exact absurd h1 hne
   . rw [<- h3']; exact Nat.gcd_dvd_right 3 (2 * r + 1)
 . intro h
   exact dvd_trans (by rw [fibPoly_three]; exact dvd_pow_self _ (by decide)) (fibPoly_dvd_of_dvd h)
lemma shiftPoly_invol (p : Polynomial (ZMod 2)) :
   shiftPoly (shiftPoly p) = p := by
 simp only [shiftPoly, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
   Polynomial.one_comp]
 have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := zmod2_poly_add_self 1
 rw [add_assoc, h11, add_zero, Polynomial.comp_X]
lemma shiftPoly_add (p q : Polynomial (ZMod 2)) :
   shiftPoly (p + q) = shiftPoly p + shiftPoly q :=
 Polynomial.add_comp
lemma shiftPoly_mul (p q : Polynomial (ZMod 2)) :
   shiftPoly (p * q) = shiftPoly p * shiftPoly q :=
 Polynomial.mul_comp p q (X + 1)
lemma shiftPoly_pow (p : Polynomial (ZMod 2)) (k : ℕ) :
   shiftPoly (p ^ k) = (shiftPoly p) ^ k :=
 Polynomial.pow_comp p (X + 1) k
lemma shiftPoly_natDegree (p : Polynomial (ZMod 2)) :
   (shiftPoly p).natDegree = p.natDegree := by
 rw [shiftPoly, Polynomial.natDegree_comp, natDegree_X_add_one, mul_one]
lemma shiftPoly_dvd_iff {p q : Polynomial (ZMod 2)} :
   shiftPoly p ∣ shiftPoly q ↔ p ∣ q := by
 constructor
 . rintro ⟨r, hr⟩
   refine ⟨shiftPoly r, ?_⟩
   have := congrArg shiftPoly hr
   simpa [shiftPoly_invol, shiftPoly_mul] using this
 . rintro ⟨r, rfl⟩
   exact ⟨shiftPoly r, shiftPoly_mul p r⟩
lemma shiftPoly_X_add_one : shiftPoly (X + 1) = X := by
 simp only [shiftPoly, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
 have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := zmod2_poly_add_self 1
 rw [add_assoc, h11, add_zero]
lemma shiftPoly_X : shiftPoly X = X + 1 := by
 simp [shiftPoly]
lemma shiftPoly_X_sq_add_X : shiftPoly (X ^ 2 + X) = X ^ 2 + X := by
 rw [shiftPoly_add, shiftPoly_pow, shiftPoly_X, zmod2_poly_sq_add]
 have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := zmod2_poly_add_self 1
 calc
   X ^ 2 + 1 ^ 2 + (X + 1) = X ^ 2 + X + (1 + 1) := by ring
   _ = X ^ 2 + X := by rw [h11, add_zero]
lemma coeff_X_add_one_pow_sub_one (d : ℕ) (hd : 0 < d) :
   ((X + 1 : Polynomial (ZMod 2)) ^ d).coeff (d - 1) = (d : ZMod 2) := by
 rw [add_comm, Polynomial.coeff_one_add_X_pow]
 have hchoose : Nat.choose d (d - 1) = d := by
   cases d with
   | zero => omega
   | succ k => simp [Nat.choose_succ_self_right]
 rw [hchoose]
lemma shift_invariant_comp_quad (Q : Polynomial (ZMod 2))
   (hQ : shiftPoly Q = Q) :
   ∃ R : Polynomial (ZMod 2), Q = R.comp (X ^ 2 + X) := by
 induction hdeg : Q.natDegree using Nat.strong_induction_on generalizing Q with
 | h d ih =>
   by_cases h0 : d = 0
   . subst h0
     refine ⟨C (Q.coeff 0), ?_⟩
     rw [Polynomial.C_comp]
     exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
   . have hpos : 0 < d := Nat.pos_of_ne_zero h0
     have hQne : Q ≠ 0 := by intro hz; rw [hz] at hdeg; simp at hdeg; omega
     have hlc : Q.coeff d = 1 := by
       have hne : Q.coeff d ≠ 0 := by
         have := Polynomial.leadingCoeff_ne_zero.mpr hQne
         rwa [Polynomial.leadingCoeff, hdeg] at this
       exact zmod2_eq_one_of_ne_zero _ hne
     have hcoeff : (shiftPoly Q).coeff (d - 1) = Q.coeff (d - 1) + (d : ZMod 2) := by
       rw [shiftPoly, Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
       have hsupp : Q.support ⊆ Finset.range (d + 1) := by
         intro i hi
         rw [Finset.mem_range]
         have := Polynomial.le_natDegree_of_mem_supp i hi
         omega
       rw [Finset.sum_subset hsupp (fun i _ hi => by
         rw [Polynomial.notMem_support_iff.mp hi]; simp)]
       rw [Finset.sum_range_succ]
       have hd1 : d = (d - 1) + 1 := by omega
       conv_lhs => rw [hd1, Finset.sum_range_succ, <- hd1]
       have hlow : ∑ x ∈ Finset.range (d - 1), (C (Q.coeff x) * (X + 1) ^ x).coeff (d - 1) = 0 := by
         apply Finset.sum_eq_zero
         intro x hx
         rw [Finset.mem_range] at hx
         apply Polynomial.coeff_eq_zero_of_natDegree_lt
         calc
           (C (Q.coeff x) * (X + 1) ^ x).natDegree
             ≤ (C (Q.coeff x)).natDegree + ((X + 1 : Polynomial (ZMod 2)) ^ x).natDegree :=
               Polynomial.natDegree_mul_le
           _ ≤ 0 + x := by
               have h1 : ((X + 1 : Polynomial (ZMod 2)) ^ x).natDegree = x := by
                 rw [Polynomial.natDegree_pow, natDegree_X_add_one, mul_one]
               simp [h1]
           _ < d - 1 := by omega
       rw [hlow, zero_add]
       have hmid : (C (Q.coeff (d - 1)) * (X + 1) ^ (d - 1)).coeff (d - 1) = Q.coeff (d - 1) := by
         rw [Polynomial.coeff_C_mul]
         have hmon : ((X + 1 : Polynomial (ZMod 2)) ^ (d - 1)).Monic := by
           rw [<- map_one C]; exact (Polynomial.monic_X_add_C 1).pow _
         have hdg : ((X + 1 : Polynomial (ZMod 2)) ^ (d - 1)).natDegree = d - 1 := by
           rw [Polynomial.natDegree_pow, natDegree_X_add_one, mul_one]
         have hlc1 : ((X + 1 : Polynomial (ZMod 2)) ^ (d - 1)).coeff (d - 1) = 1 := by
           have := hmon.coeff_natDegree
           rwa [hdg] at this
         rw [hlc1, mul_one]
       have htop : (C (Q.coeff d) * (X + 1) ^ d).coeff (d - 1) = (d : ZMod 2) := by
         rw [hlc, map_one, one_mul, coeff_X_add_one_pow_sub_one d hpos]
       rw [hmid, htop]
     have hd_even : Even d := by
       rw [hQ] at hcoeff
       have hdz : (d : ZMod 2) = 0 := by
         have := congrArg (fun z => Q.coeff (d - 1) + z) hcoeff
         simp only [<- add_assoc, zmod2_add_self, zero_add] at this
         exact this.symm
       rw [ZMod.natCast_eq_zero_iff] at hdz
       exact even_iff_two_dvd.mpr hdz
     rcases hd_even with ⟨k, rfl⟩
     have hP_shift : shiftPoly ((X ^ 2 + X : Polynomial (ZMod 2)) ^ k) = (X ^ 2 + X) ^ k := by
       rw [shiftPoly_pow, shiftPoly_X_sq_add_X]
     let Q' := Q + (X ^ 2 + X) ^ k
     have hQ'_shift : shiftPoly Q' = Q' := by
       rw [shiftPoly_add, hQ, hP_shift]
     have hq_monic : (X ^ 2 + X : Polynomial (ZMod 2)).Monic := by
       apply (Polynomial.monic_X_pow 2).add_of_left
       rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide
     have hq_deg : (X ^ 2 + X : Polynomial (ZMod 2)).natDegree = 2 := by
       rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
     have hP_deg : ((X ^ 2 + X : Polynomial (ZMod 2)) ^ k).natDegree = k + k := by
       rw [hq_monic.natDegree_pow, hq_deg]; omega
     have hP_lc : ((X ^ 2 + X : Polynomial (ZMod 2)) ^ k).coeff (k + k) = 1 := by
       rw [<- hP_deg]; exact (hq_monic.pow k).coeff_natDegree
     have hQ'_deg_lt : Q'.natDegree < k + k := by
       by_cases hQz : Q' = 0
       . rw [hQz]; simp; omega
       . have hle : Q'.natDegree ≤ k + k := by
           refine le_trans (Polynomial.natDegree_add_le _ _) ?_
           rw [hdeg, hP_deg]; exact max_le le_rfl le_rfl
         have hne : Q'.natDegree ≠ k + k := by
           intro heq
           have h0c : Q'.coeff (k + k) = 0 := by
             simp [Q', hlc, hP_lc, zmod2_add_self]
           have hnec : Q'.coeff (k + k) ≠ 0 := by
             have := Polynomial.leadingCoeff_ne_zero.mpr hQz
             rwa [Polynomial.leadingCoeff, heq] at this
           exact hnec h0c
         omega
     obtain ⟨R', hR'⟩ := ih Q'.natDegree hQ'_deg_lt Q' hQ'_shift rfl
     refine ⟨X ^ k + R', ?_⟩
     rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, <- hR']
     have hz := zmod2_poly_add_self ((X ^ 2 + X : Polynomial (ZMod 2)) ^ k)
     calc
       Q = Q + ((X ^ 2 + X) ^ k + (X ^ 2 + X) ^ k) := by rw [hz, add_zero]
       _ = (X ^ 2 + X) ^ k + Q' := by ring
lemma comp_quad_natDegree (R : Polynomial (ZMod 2)) :
   (R.comp (X ^ 2 + X)).natDegree = 2 * R.natDegree := by
 rw [Polynomial.natDegree_comp]
 have hqd : (X ^ 2 + X : Polynomial (ZMod 2)).natDegree = 2 := by
   rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
 rw [hqd, mul_comm]
lemma shift_invariant_deg_two (Q : Polynomial (ZMod 2))
   (hQ : shiftPoly Q = Q) (hdeg : Q.natDegree = 2) (hX : ¬ X ∣ Q) :
   Q = X ^ 2 + X + 1 := by
 obtain ⟨R, rfl⟩ := shift_invariant_comp_quad Q hQ
 have hRd : R.natDegree = 1 := by
   rw [comp_quad_natDegree] at hdeg; omega
 have hRne : R ≠ 0 := by intro hz; rw [hz] at hRd; simp at hRd
 have hR1 : R.coeff 1 = 1 := by
   have hne : R.coeff 1 ≠ 0 := by
     have := Polynomial.leadingCoeff_ne_zero.mpr hRne
     rwa [Polynomial.leadingCoeff, hRd] at this
   exact zmod2_eq_one_of_ne_zero _ hne
 have hR0 : R.coeff 0 = 1 := by
   apply zmod2_eq_one_of_ne_zero
   intro hz
   apply hX
   rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
   have h00 : (X ^ 2 + X : Polynomial (ZMod 2)).eval 0 = 0 := by simp
   rw [h00, <- Polynomial.coeff_zero_eq_eval_zero, hz]
 have hReq : R = X + 1 := by
   ext i
   match i with
   | 0 => simp [hR0]
   | 1 => simp [hR1, Polynomial.coeff_one]
   | n + 2 =>
     rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
     simp [Polynomial.coeff_X, Polynomial.coeff_one]
 rw [hReq]
 simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
lemma natDegree_quad_one : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
 have h1 : (X ^ 2 + (X + 1) : Polynomial (ZMod 2)).natDegree = 2 := by
   rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
   . simp
   . rw [natDegree_X_add_one]; simp
 simpa [add_assoc] using h1
lemma natDegree_quart_one : (X ^ 4 + X + 1 : Polynomial (ZMod 2)).natDegree = 4 := by
 have h1 : (X ^ 4 + (X + 1) : Polynomial (ZMod 2)).natDegree = 4 := by
   rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
   . simp
   . rw [natDegree_X_add_one]; simp
 simpa [add_assoc] using h1
lemma shift_invariant_deg_four (Q : Polynomial (ZMod 2))
   (hQ : shiftPoly Q = Q) (hdeg : Q.natDegree = 4) (hX : ¬ X ∣ Q) (hsq : Squarefree Q) :
   Q = X ^ 4 + X + 1 := by
 obtain ⟨R, rfl⟩ := shift_invariant_comp_quad Q hQ
 have hRd : R.natDegree = 2 := by
   rw [comp_quad_natDegree] at hdeg; omega
 have hRne : R ≠ 0 := by intro hz; rw [hz] at hRd; simp at hRd
 have hR2 : R.coeff 2 = 1 := by
   have hne : R.coeff 2 ≠ 0 := by
     have := Polynomial.leadingCoeff_ne_zero.mpr hRne
     rwa [Polynomial.leadingCoeff, hRd] at this
   exact zmod2_eq_one_of_ne_zero _ hne
 have hR0 : R.coeff 0 = 1 := by
   apply zmod2_eq_one_of_ne_zero
   intro hz
   apply hX
   rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
   have h00 : (X ^ 2 + X : Polynomial (ZMod 2)).eval 0 = 0 := by simp
   rw [h00, <- Polynomial.coeff_zero_eq_eval_zero, hz]
 have hR1 : R.coeff 1 = 1 := by
   by_contra hne
   have hz : R.coeff 1 = 0 := zmod2_eq_zero_of_ne_one _ hne
   have hReq : R = (X + 1) ^ 2 := by
     rw [zmod2_poly_sq_add]
     ext i
     match i with
     | 0 => simp [hR0]
     | 1 => simp [hz, Polynomial.coeff_one]
     | 2 => simp [hR2, Polynomial.coeff_one]
     | n + 3 =>
       rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
       simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
   have hcomp : R.comp (X ^ 2 + X) = (X ^ 2 + X + 1) * (X ^ 2 + X + 1) := by
     rw [hReq, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sq]
   have hu : IsUnit (X ^ 2 + X + 1 : Polynomial (ZMod 2)) := hsq _ (by rw [hcomp])
   have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
   have hd2 := natDegree_quad_one
   omega
 have hReq : R = X ^ 2 + X + 1 := by
   ext i
   match i with
   | 0 => simp [hR0]
   | 1 => simp [hR1, Polynomial.coeff_one]
   | 2 => simp [hR2, Polynomial.coeff_X, Polynomial.coeff_one]
   | n + 3 =>
     rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
     simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
 rw [hReq]
 simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
 rw [zmod2_poly_sq_add]
 have hx2 : (X ^ 2 : Polynomial (ZMod 2)) + X ^ 2 = 0 := zmod2_poly_add_self _
 calc
   (X ^ 2) ^ 2 + X ^ 2 + (X ^ 2 + X) + 1
     = X ^ 4 + (X ^ 2 + X ^ 2) + X + 1 := by ring
   _ = X ^ 4 + X + 1 := by rw [hx2, add_zero]
lemma fibPoly_five : fibPoly 5 = (X ^ 2 + X + 1) ^ 2 := by
 rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, fibPoly_two_mul_add_one, fibG, fibPoly_add_two 1,
     fibPoly_two, fibPoly_one]
 ring
lemma quad_dvd_fibPoly_imp_five_dvd {u : ℕ} (h : (X ^ 2 + X + 1) ∣ fibPoly u) :
   5 ∣ u := by
 have h5 : (X ^ 2 + X + 1) ∣ fibPoly 5 := by
   rw [fibPoly_five]; exact dvd_pow_self _ (by decide)
 have hg : (X ^ 2 + X + 1) ∣ fibPoly (Nat.gcd 5 u) :=
   (fibPoly_dvd_gcd_iff 5 u _).mp ⟨h5, h⟩
 have hne : Nat.gcd 5 u ≠ 1 := by
   intro heq
   rw [heq, fibPoly_one] at hg
   have hdeg := Polynomial.natDegree_le_of_dvd hg one_ne_zero
   rw [Polynomial.natDegree_one, natDegree_quad_one] at hdeg
   omega
 rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (Nat.gcd_dvd_left 5 u) with h1 | h5'
 . exact absurd h1 hne
 . rw [<- h5']; exact Nat.gcd_dvd_right 5 u
lemma fibG_eight_eq : fibG 8 = (X ^ 4 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
 have h1 : fibPoly 1 = 1 := rfl
 have h2 : fibPoly 2 = X := by simp [fibPoly]
 have h3 : fibPoly 3 = X ^ 2 + 1 := by simp [fibPoly]; ring
 have h4 : fibPoly 4 = X ^ 3 := by
   rw [fibPoly_add_two 2, h3, h2]
   have hx := zmod2_poly_add_self (X : Polynomial (ZMod 2))
   calc X * (X ^ 2 + 1) + X = X ^ 3 + (X + X) := by ring
     _ = X ^ 3 := by rw [hx, add_zero]
 have h5 : fibPoly 5 = X ^ 4 + X ^ 2 + 1 := by
   rw [fibPoly_add_two 3, h4, h3]; ring
 have h6 : fibPoly 6 = X ^ 5 + X := by
   rw [fibPoly_add_two 4, h5, h4]
   have hx := zmod2_poly_add_self (X ^ 3 : Polynomial (ZMod 2))
   calc X * (X ^ 4 + X ^ 2 + 1) + X ^ 3 = X ^ 5 + (X ^ 3 + X ^ 3) + X := by ring
     _ = X ^ 5 + X := by rw [hx, add_zero]
 have h7 : fibPoly 7 = X ^ 6 + X ^ 4 + 1 := by
   rw [fibPoly_add_two 5, h6, h5]
   have hx := zmod2_poly_add_self (X ^ 2 : Polynomial (ZMod 2))
   calc X * (X ^ 5 + X) + (X ^ 4 + X ^ 2 + 1) = X ^ 6 + X ^ 4 + (X ^ 2 + X ^ 2) + 1 := by ring
     _ = X ^ 6 + X ^ 4 + 1 := by rw [hx, add_zero]
 have h8 : fibPoly 8 = X ^ 7 := by
   rw [fibPoly_two_mul 4, h4]; ring
 have h9 : fibPoly 9 = X ^ 8 + X ^ 6 + X ^ 4 + 1 := by
   rw [fibPoly_add_two 7, h8, h7]; ring
 rw [fibG, h9, h8]
 have h5z := zmod2_poly_add_self (X ^ 5 : Polynomial (ZMod 2))
 have h4z := zmod2_poly_add_self (X ^ 4 : Polynomial (ZMod 2))
 have h3z := zmod2_poly_add_self (X ^ 3 : Polynomial (ZMod 2))
 have h2z := zmod2_poly_add_self (X ^ 2 : Polynomial (ZMod 2))
 have h1z := zmod2_poly_add_self (X : Polynomial (ZMod 2))
 calc
   X ^ 8 + X ^ 6 + X ^ 4 + 1 + X ^ 7
     = X ^ 8 + X ^ 7 + X ^ 6 + (X ^ 5 + X ^ 5) + X ^ 4 + (X ^ 4 + X ^ 4) +
       (X ^ 3 + X ^ 3) + (X ^ 2 + X ^ 2) + (X + X) + 1 := by
         rw [h5z, h4z, h3z, h2z, h1z]; ring
   _ = (X ^ 4 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
lemma quart_dvd_fibPoly_imp_seventeen_dvd {u : ℕ} (h : (X ^ 4 + X + 1) ∣ fibPoly u) :
   17 ∣ u := by
 have h17 : (X ^ 4 + X + 1) ∣ fibPoly 17 := by
   rw [show (17 : ℕ) = 2 * 8 + 1 by rfl, fibPoly_two_mul_add_one, fibG_eight_eq]
   exact dvd_pow (dvd_mul_right _ _) (by decide)
 have hg : (X ^ 4 + X + 1) ∣ fibPoly (Nat.gcd 17 u) :=
   (fibPoly_dvd_gcd_iff 17 u _).mp ⟨h17, h⟩
 have hne : Nat.gcd 17 u ≠ 1 := by
   intro heq
   rw [heq, fibPoly_one] at hg
   have hdeg := Polynomial.natDegree_le_of_dvd hg one_ne_zero
   rw [Polynomial.natDegree_one, natDegree_quart_one] at hdeg
   omega
 rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp (Nat.gcd_dvd_left 17 u) with h1 | h17'
 . exact absurd h1 hne
 . rw [<- h17']; exact Nat.gcd_dvd_right 17 u
lemma associated_eq_of_zmod2 {p q : Polynomial (ZMod 2)} (h : Associated p q) : p = q := by
 rcases h with ⟨u, rfl⟩
 rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨c, hc, hcu⟩
 have hc1 : c = 1 := zmod2_eq_one_of_ne_zero c (isUnit_iff_ne_zero.mp hc)
 have hu1 : (u : Polynomial (ZMod 2)) = 1 := by rw [<- hcu, hc1, map_one]
 rw [hu1, mul_one]
lemma gcd_eq_of_dvd_iff {p q g : Polynomial (ZMod 2)}
   (hg : ∀ d, d ∣ g ↔ d ∣ p /\ d ∣ q) : EuclideanDomain.gcd p q = g := by
 apply associated_eq_of_zmod2
 apply associated_of_dvd_dvd
 . exact (hg _).mpr ⟨EuclideanDomain.gcd_dvd_left p q, EuclideanDomain.gcd_dvd_right p q⟩
 . exact EuclideanDomain.dvd_gcd ((hg g).mp (dvd_refl g)).1 ((hg g).mp (dvd_refl g)).2
lemma isCoprime_of_gcd_eq_one {p q : Polynomial (ZMod 2)}
   (h : EuclideanDomain.gcd p q = 1) : IsCoprime p q := by
 refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
 have := EuclideanDomain.gcd_eq_gcd_ab p q
 rw [h] at this
 linear_combination -this
lemma gcd_eq_one_of_isCoprime {p q : Polynomial (ZMod 2)}
   (h : IsCoprime p q) : EuclideanDomain.gcd p q = 1 := by
 apply gcd_eq_of_dvd_iff
 intro d
 constructor
 . intro hd; exact ⟨dvd_trans hd (one_dvd _), dvd_trans hd (one_dvd _)⟩
 . rintro ⟨hdp, hdq⟩
   rcases h with ⟨a, b, hab⟩
   rw [<- hab]
   exact dvd_add (dvd_mul_of_dvd_right hdp a) (dvd_mul_of_dvd_right hdq b)
lemma isCoprime_of_prime_not_dvd {p q : Polynomial (ZMod 2)}
   (hp : Prime p) (hnd : ¬ p ∣ q) : IsCoprime p q := by
 apply isCoprime_of_gcd_eq_one
 rcases EuclideanDomain.gcd_dvd_left p q with ⟨r, hr⟩
 rcases hp.irreducible.isUnit_or_isUnit hr with hu | hr_u
 . exact associated_eq_of_zmod2 (associated_one_iff_isUnit.mpr hu)
 . exfalso
   have hpd : p ∣ EuclideanDomain.gcd p q := by
     rcases hr_u with ⟨u, hu⟩
     refine ⟨(u⁻¹ : (Polynomial (ZMod 2))ˣ), ?_⟩
     calc
       EuclideanDomain.gcd p q = EuclideanDomain.gcd p q * (u * u⁻¹) := by simp
       _ = (EuclideanDomain.gcd p q * r) * u⁻¹ := by rw [<- hu, mul_assoc]
       _ = p * u⁻¹ := by rw [<- hr]
   exact hnd (dvd_trans hpd (EuclideanDomain.gcd_dvd_right p q))
lemma gcd_mul_left_of_isCoprime {a b c : Polynomial (ZMod 2)}
   (h : IsCoprime a b) :
   EuclideanDomain.gcd (a * b) c = EuclideanDomain.gcd a c * EuclideanDomain.gcd b c := by
 apply associated_eq_of_zmod2
 apply associated_of_dvd_dvd
 . have h1 := EuclideanDomain.gcd_eq_gcd_ab a c
   have h2 := EuclideanDomain.gcd_eq_gcd_ab b c
   have hgab : EuclideanDomain.gcd (a * b) c ∣ a * b := EuclideanDomain.gcd_dvd_left _ _
   have hgc : EuclideanDomain.gcd (a * b) c ∣ c := EuclideanDomain.gcd_dvd_right _ _
   rw [h1, h2]
   have hexp :
       (a * EuclideanDomain.gcdA a c + c * EuclideanDomain.gcdB a c) *
       (b * EuclideanDomain.gcdA b c + c * EuclideanDomain.gcdB b c) =
       (a * b) * (EuclideanDomain.gcdA a c * EuclideanDomain.gcdA b c) +
       c * (a * EuclideanDomain.gcdA a c * EuclideanDomain.gcdB b c +
            b * EuclideanDomain.gcdB a c * EuclideanDomain.gcdA b c +
            c * EuclideanDomain.gcdB a c * EuclideanDomain.gcdB b c) := by ring
   rw [hexp]
   exact dvd_add (dvd_mul_of_dvd_left hgab _) (dvd_mul_of_dvd_left hgc _)
 . have hcop : IsCoprime (EuclideanDomain.gcd a c) (EuclideanDomain.gcd b c) := by
     rcases h with ⟨u, v, huv⟩
     rcases EuclideanDomain.gcd_dvd_left a c with ⟨ra, hra⟩
     rcases EuclideanDomain.gcd_dvd_left b c with ⟨rb, hrb⟩
     exact ⟨u * ra, v * rb, by linear_combination huv - u * hra - v * hrb⟩
   exact EuclideanDomain.dvd_gcd
     (mul_dvd_mul (EuclideanDomain.gcd_dvd_left a c) (EuclideanDomain.gcd_dvd_left b c))
     (hcop.mul_dvd (EuclideanDomain.gcd_dvd_right a c) (EuclideanDomain.gcd_dvd_right b c))
lemma gcd_comm_zmod2 (a b : Polynomial (ZMod 2)) :
   EuclideanDomain.gcd a b = EuclideanDomain.gcd b a := by
 apply gcd_eq_of_dvd_iff
 intro d
 exact ⟨fun h => ⟨dvd_trans h (EuclideanDomain.gcd_dvd_right _ _),
     dvd_trans h (EuclideanDomain.gcd_dvd_left _ _)⟩,
   fun h => EuclideanDomain.dvd_gcd h.2 h.1⟩
lemma gcd_mul_right_of_isCoprime {a b c : Polynomial (ZMod 2)}
   (h : IsCoprime b c) :
   EuclideanDomain.gcd a (b * c) = EuclideanDomain.gcd a b * EuclideanDomain.gcd a c := by
 rw [gcd_comm_zmod2, gcd_mul_left_of_isCoprime h, gcd_comm_zmod2 b a, gcd_comm_zmod2 c a]
lemma gcd_pow_eq_pow_gcd (a b : Polynomial (ZMod 2)) (k : ℕ) :
   EuclideanDomain.gcd (a ^ k) (b ^ k) = (EuclideanDomain.gcd a b) ^ k := by
 by_cases ha : a = 0
 . subst ha
   cases k with
   | zero =>
     apply gcd_eq_of_dvd_iff; intro d; simp
   | succ k =>
     have h0 : EuclideanDomain.gcd (0 : Polynomial (ZMod 2)) b = b := by
       apply gcd_eq_of_dvd_iff; intro e; simp
     rw [zero_pow (Nat.succ_ne_zero k), h0]
     apply gcd_eq_of_dvd_iff; intro d; simp
 . set g := EuclideanDomain.gcd a b with hg_def
   have hgne : g ≠ 0 := by
     intro hz
     have hda : g ∣ a := EuclideanDomain.gcd_dvd_left a b
     rw [hz, zero_dvd_iff] at hda
     exact ha hda
   obtain ⟨a', ha'⟩ : ∃ a', a = g * a' := EuclideanDomain.gcd_dvd_left a b
   obtain ⟨b', hb'⟩ : ∃ b', b = g * b' := EuclideanDomain.gcd_dvd_right a b
   have hcop : IsCoprime a' b' := by
     have hbez : g = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
       EuclideanDomain.gcd_eq_gcd_ab a b
     refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
     apply mul_left_cancel₀ hgne
     calc
       g * (EuclideanDomain.gcdA a b * a' + EuclideanDomain.gcdB a b * b')
         = (g * a') * EuclideanDomain.gcdA a b + (g * b') * EuclideanDomain.gcdB a b := by ring
       _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [<- ha', <- hb']
       _ = g := hbez.symm
       _ = g * 1 := (mul_one g).symm
   have hcopk : IsCoprime (a' ^ k) (b' ^ k) := (hcop.pow_left).pow_right
   have hgk : EuclideanDomain.gcd (a' ^ k) (b' ^ k) = 1 := gcd_eq_one_of_isCoprime hcopk
   apply associated_eq_of_zmod2
   apply associated_of_dvd_dvd
   . have h1 := EuclideanDomain.gcd_eq_gcd_ab (a' ^ k) (b' ^ k)
     rw [hgk] at h1
     have hmul : g ^ k = a ^ k * EuclideanDomain.gcdA (a' ^ k) (b' ^ k) +
         b ^ k * EuclideanDomain.gcdB (a' ^ k) (b' ^ k) := by
       rw [ha', hb', mul_pow, mul_pow]
       linear_combination g ^ k * h1
     rw [hmul]
     exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
       (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
   . exact EuclideanDomain.dvd_gcd
       (pow_dvd_pow_of_dvd (EuclideanDomain.gcd_dvd_left a b) k)
       (pow_dvd_pow_of_dvd (EuclideanDomain.gcd_dvd_right a b) k)
lemma gcd_prime_pow_left {p q : Polynomial (ZMod 2)} (hp : Prime p)
   (hnd : ¬ p ∣ q) (m : ℕ) : EuclideanDomain.gcd (p ^ m) q = 1 :=
 gcd_eq_one_of_isCoprime (isCoprime_of_prime_not_dvd hp hnd).pow_left
lemma gcd_prime_pow_prime_pow {p : Polynomial (ZMod 2)} (m k : ℕ) :
   EuclideanDomain.gcd (p ^ m) (p ^ k) = p ^ (min m k) := by
 apply gcd_eq_of_dvd_iff
 intro d
 constructor
 . intro hd
   exact ⟨dvd_trans hd (pow_dvd_pow p (min_le_left m k)),
          dvd_trans hd (pow_dvd_pow p (min_le_right m k))⟩
 . rintro ⟨h1, h2⟩
   rcases le_total m k with hle | hle
   . rwa [min_eq_left hle]
   . rwa [min_eq_right hle]
lemma shiftPoly_gcd (p q : Polynomial (ZMod 2)) :
   shiftPoly (EuclideanDomain.gcd p q) = EuclideanDomain.gcd (shiftPoly p) (shiftPoly q) := by
 symm
 apply gcd_eq_of_dvd_iff
 intro d
 have h1 : d = shiftPoly (shiftPoly d) := (shiftPoly_invol d).symm
 rw [h1, shiftPoly_dvd_iff, shiftPoly_dvd_iff, shiftPoly_dvd_iff]
 exact ⟨fun h => ⟨dvd_trans h (EuclideanDomain.gcd_dvd_left _ _),
     dvd_trans h (EuclideanDomain.gcd_dvd_right _ _)⟩,
   fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩
lemma mulVec_pathAdj (n : ℕ) (v : Fin n -> ZMod 2) (j : Fin n) :
   ((pathAdj n).mulVec v) j =
     (if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) +
     (if h : j.val + 1 < n then v ⟨j.val + 1, h⟩ else 0) := by
 simp only [Matrix.mulVec, dotProduct, pathAdj]
 have hsplit : ∀ k : Fin n,
     (if Nat.dist j.val k.val = 1 then (1 : ZMod 2) else 0) * v k =
     (if k.val + 1 = j.val then v k else 0) + (if k.val = j.val + 1 then v k else 0) := by
   intro k
   by_cases h1 : k.val + 1 = j.val
   . have h2 : k.val ≠ j.val + 1 := by omega
     have hd : Nat.dist j.val k.val = 1 := by rw [Nat.dist]; omega
     simp [h1, h2, hd]
   . by_cases h2 : k.val = j.val + 1
     . have hd : Nat.dist j.val k.val = 1 := by rw [Nat.dist]; omega
       rw [hd, if_pos rfl, if_neg h1, if_pos h2, one_mul, zero_add]
     . have hd : Nat.dist j.val k.val ≠ 1 := by rw [Nat.dist]; omega
       rw [if_neg hd, if_neg h1, if_neg h2, zero_mul, add_zero]
 simp_rw [hsplit, Finset.sum_add_distrib]
 congr 1
 . by_cases hj : 0 < j.val
   . rw [dif_pos hj, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
     . simp [show j.val - 1 + 1 = j.val by omega]
     . intro k _ hk
       have : k.val + 1 ≠ j.val := by intro heq; apply hk; apply Fin.ext; dsimp; omega
       simp [this]
     . intro h; exact absurd (Finset.mem_univ _) h
   . rw [dif_neg hj]
     apply Finset.sum_eq_zero; intro k _
     have : k.val + 1 ≠ j.val := by omega
     simp [this]
 . by_cases hj : j.val + 1 < n
   . rw [dif_pos hj, Finset.sum_eq_single ⟨j.val + 1, hj⟩]
     . simp
     . intro k _ hk
       have : k.val ≠ j.val + 1 := by intro heq; apply hk; ext; exact heq
       simp [this]
     . intro h; exact absurd (Finset.mem_univ _) h
   . rw [dif_neg hj]
     apply Finset.sum_eq_zero; intro k _
     have : k.val ≠ j.val + 1 := by omega
     simp [this]
lemma mulVec_toggleMatrix (n : ℕ) (v : Cell n -> ZMod 2) (i j : Fin n) :
   ((toggleMatrix n).mulVec v) (i, j) =
     (((pathAdj n + 1).mulVec (fun j' => v (i, j'))) j) +
     (if h : 0 < i.val then v (⟨i.val - 1, by omega⟩, j) else 0) +
     (if h : i.val + 1 < n then v (⟨i.val + 1, h⟩, j) else 0) := by
 rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, mulVec_pathAdj]
 simp only [Matrix.mulVec, dotProduct, toggleMatrix, Fintype.sum_prod_type]
 have hrow : ∀ i' : Fin n,
     (∑ j' : Fin n, (if Nat.dist i.val i'.val + Nat.dist j.val j'.val ≤ 1 then (1 : ZMod 2) else 0) * v (i', j')) =
     (if i' = i then v (i, j) + (if h : 0 < j.val then v (i, ⟨j.val - 1, by omega⟩) else 0) +
         (if h : j.val + 1 < n then v (i, ⟨j.val + 1, h⟩) else 0) else 0) +
     (if i'.val + 1 = i.val then v (i', j) else 0) +
     (if i'.val = i.val + 1 then v (i', j) else 0) := by
   intro i'
   by_cases heq : i' = i
   . subst i'
     have h1 : i.val + 1 ≠ i.val := by omega
     have h2 : i.val ≠ i.val + 1 := by omega
     simp only [ite_true, h1, h2, ite_false, add_zero, Nat.dist_self, zero_add]
     have hsp : ∀ j' : Fin n,
         (if Nat.dist j.val j'.val ≤ 1 then (1 : ZMod 2) else 0) * v (i, j') =
         (if j' = j then v (i, j') else 0) +
         (if j'.val + 1 = j.val then v (i, j') else 0) +
         (if j'.val = j.val + 1 then v (i, j') else 0) := by
       intro j'
       by_cases hj0 : j' = j
       . subst j'; simp [Nat.dist_self]
       . by_cases hj1 : j'.val + 1 = j.val
         . have hj2 : j'.val ≠ j.val + 1 := by omega
           have hd : Nat.dist j.val j'.val ≤ 1 := by rw [Nat.dist]; omega
           rw [if_pos hd, if_neg hj0, if_pos hj1, if_neg hj2, one_mul, zero_add, add_zero]
         . by_cases hj2 : j'.val = j.val + 1
           . have hd : Nat.dist j.val j'.val ≤ 1 := by rw [Nat.dist]; omega
             rw [if_pos hd, if_neg hj0, if_neg hj1, if_pos hj2, one_mul, zero_add, zero_add]
           . have hd : ¬ Nat.dist j.val j'.val ≤ 1 := by
               rw [Nat.dist]; intro hle
               apply hj0; ext; omega
             rw [if_neg hd, if_neg hj0, if_neg hj1, if_neg hj2, zero_mul, add_zero, add_zero]
     simp_rw [hsp, Finset.sum_add_distrib]
     congr 1
     . congr 1
       . simp
       . by_cases hj : 0 < j.val
         . rw [dif_pos hj, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
           . simp [show j.val - 1 + 1 = j.val by omega]
           . intro k _ hk; have : k.val + 1 ≠ j.val := by intro h; apply hk; apply Fin.ext; dsimp; omega
             simp [this]
           . intro h; exact absurd (Finset.mem_univ _) h
         . rw [dif_neg hj]; apply Finset.sum_eq_zero; intro k _
           have : k.val + 1 ≠ j.val := by omega
           simp [this]
     . by_cases hj : j.val + 1 < n
       . rw [dif_pos hj, Finset.sum_eq_single ⟨j.val + 1, hj⟩]
         . simp
         . intro k _ hk; have : k.val ≠ j.val + 1 := by intro h; apply hk; ext; exact h
           simp [this]
         . intro h; exact absurd (Finset.mem_univ _) h
       . rw [dif_neg hj]; apply Finset.sum_eq_zero; intro k _
         have : k.val ≠ j.val + 1 := by omega
         simp [this]
   . by_cases h1 : i'.val + 1 = i.val
     . have h2 : i'.val ≠ i.val + 1 := by omega
       have hd : Nat.dist i.val i'.val = 1 := by rw [Nat.dist]; omega
       simp only [heq, h1, h2, ite_true, ite_false, zero_add, add_zero, hd]
       rw [Finset.sum_eq_single j]
       . simp [Nat.dist_self]
       . intro k _ hk
         have : ¬ 1 + Nat.dist j.val k.val ≤ 1 := by
           rw [Nat.dist]; intro hle; apply hk; ext; omega
         simp [this]
       . intro h; exact absurd (Finset.mem_univ _) h
     . by_cases h2 : i'.val = i.val + 1
       . have hd : Nat.dist i.val i'.val = 1 := by rw [Nat.dist]; omega
         rw [if_neg heq, if_neg h1, if_pos h2, zero_add, zero_add]
         rw [Finset.sum_eq_single j]
         . rw [hd, Nat.dist_self, add_zero, if_pos le_rfl, one_mul]
         . intro k _ hk
           have : ¬ 1 + Nat.dist j.val k.val ≤ 1 := by
             rw [Nat.dist]; intro hle; apply hk; ext; omega
           rw [hd, if_neg this, zero_mul]
         . intro h; exact absurd (Finset.mem_univ _) h
       . have hd : 2 ≤ Nat.dist i.val i'.val := by
           rw [Nat.dist]
           have hne : i'.val ≠ i.val := fun h => heq (Fin.ext h)
           omega
         simp only [heq, h1, h2, ite_false, add_zero]
         apply Finset.sum_eq_zero; intro k _
         have : ¬ Nat.dist i.val i'.val + Nat.dist j.val k.val ≤ 1 := by omega
         simp [this]
 simp_rw [hrow, Finset.sum_add_distrib]
 have s0 : (∑ i' : Fin n, if i' = i then
     v (i, j) + (if h : 0 < j.val then v (i, ⟨j.val - 1, by omega⟩) else 0) +
     (if h : j.val + 1 < n then v (i, ⟨j.val + 1, h⟩) else 0) else 0) =
     v (i, j) + (if h : 0 < j.val then v (i, ⟨j.val - 1, by omega⟩) else 0) +
     (if h : j.val + 1 < n then v (i, ⟨j.val + 1, h⟩) else 0) := by simp
 have s1 : (∑ i' : Fin n, if i'.val + 1 = i.val then v (i', j) else 0) =
     if h : 0 < i.val then v (⟨i.val - 1, by omega⟩, j) else 0 := by
   by_cases hi : 0 < i.val
   . rw [dif_pos hi, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
     . simp [show i.val - 1 + 1 = i.val by omega]
     . intro k _ hk; have : k.val + 1 ≠ i.val := by intro h; apply hk; apply Fin.ext; dsimp; omega
       simp [this]
     . intro h; exact absurd (Finset.mem_univ _) h
   . rw [dif_neg hi]; apply Finset.sum_eq_zero; intro k _
     have : k.val + 1 ≠ i.val := by omega
     simp [this]
 have s2 : (∑ i' : Fin n, if i'.val = i.val + 1 then v (i', j) else 0) =
     if h : i.val + 1 < n then v (⟨i.val + 1, h⟩, j) else 0 := by
   by_cases hi : i.val + 1 < n
   . rw [dif_pos hi, Finset.sum_eq_single ⟨i.val + 1, hi⟩]
     . simp
     . intro k _ hk; have : k.val ≠ i.val + 1 := by intro h; apply hk; ext; exact h
       simp [this]
     . intro h; exact absurd (Finset.mem_univ _) h
   . rw [dif_neg hi]; apply Finset.sum_eq_zero; intro k _
     have : k.val ≠ i.val + 1 := by omega
     simp [this]
 rw [s0, s1, s2]
 ring
lemma extRow_zero (n : ℕ) (r0 : Fin n -> ZMod 2) : extRow n r0 0 = r0 := by
 simp [extRow, fibPoly]
lemma extRow_one (n : ℕ) (r0 : Fin n -> ZMod 2) :
   extRow n r0 1 = (pathAdj n + 1).mulVec r0 := by
 simp [extRow, fibPoly]
lemma extRow_add_two (n : ℕ) (r0 : Fin n -> ZMod 2) (k : ℕ) :
   extRow n r0 (k + 2) = (pathAdj n + 1).mulVec (extRow n r0 (k + 1)) + extRow n r0 k := by
 simp only [extRow, fibPoly_add_two (k + 1), map_add, map_mul, Polynomial.aeval_X,
   Matrix.add_mulVec, Matrix.mulVec_mulVec]
lemma ker_toggle_eq_extRow {n : ℕ} (hn : 0 < n) {v : Cell n -> ZMod 2}
   (hv : (toggleMatrix n).mulVec v = 0) :
   (∀ i : Fin n, (fun j => v (i, j)) = extRow n (fun j => v (⟨0, hn⟩, j)) i.val) ∧
   extRow n (fun j => v (⟨0, hn⟩, j)) n = 0 := by
 let r0 : Fin n -> ZMod 2 := fun j => v (⟨0, hn⟩, j)
 have hrow : ∀ k (hk : k < n), (fun j => v (⟨k, hk⟩, j)) = extRow n r0 k := by
   intro k
   induction k using Nat.strong_induction_on with
   | h k ih =>
     intro hk
     match k with
     | 0 => simp [r0, extRow_zero]
     | 1 =>
       ext j
       have h0 := congrFun hv (⟨0, hn⟩, j)
       rw [mulVec_toggleMatrix] at h0
       simp only [Pi.zero_apply, lt_self_iff_false, dite_false, add_zero, zero_add, hk,
         dite_true] at h0
       have heq := (zmod2_add_eq_zero _ _).mp h0
       rw [<- heq, extRow_one]
     | m + 2 =>
       ext j
       have hm1 : m + 1 < n := by omega
       have hm : m < n := by omega
       have hprev := congrFun hv (⟨m + 1, hm1⟩, j)
       rw [mulVec_toggleMatrix] at hprev
       simp only [Pi.zero_apply, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel, hk] at hprev
       have heq := (zmod2_add_eq_zero _ _).mp hprev
       rw [<- heq, extRow_add_two, Pi.add_apply, <- ih (m + 1) (by omega) hm1,
           <- ih m (by omega) hm]
 refine ⟨fun i => hrow i.val i.isLt, ?_⟩
 ext j
 have hlast := congrFun hv (⟨n - 1, by omega⟩, j)
 rw [mulVec_toggleMatrix] at hlast
 have hnot : ¬ (n - 1) + 1 < n := by omega
 simp only [Pi.zero_apply, hnot, dite_false, add_zero] at hlast
 by_cases hn1 : n = 1
 . subst hn1
   simp only [Nat.sub_self, lt_self_iff_false, dite_false, add_zero] at hlast
   rw [extRow_one]
   exact hlast
 . have hpos : 0 < n - 1 := by omega
   simp only [hpos, dite_true] at hlast
   have h1 : (fun j' => v (⟨n - 1, by omega⟩, j')) = extRow n r0 (n - 1) :=
     hrow (n - 1) (by omega)
   have h0 : (fun j' => v (⟨n - 1 - 1, by omega⟩, j')) = extRow n r0 (n - 2) :=
     hrow (n - 2) (by omega)
   have hstep := congrFun (extRow_add_two n r0 (n - 2)) j
   rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega, Pi.add_apply] at hstep
   rw [hstep, <- h1, <- h0]
   exact hlast
lemma mulVec_toggle_of_extRow {n : ℕ} (r0 : Fin n -> ZMod 2)
   (h0 : extRow n r0 n = 0) :
   (toggleMatrix n).mulVec (fun p => extRow n r0 p.1.val p.2) = 0 := by
 ext ⟨i, j⟩
 rw [mulVec_toggleMatrix]
 simp only [Pi.zero_apply]
 by_cases hi0 : 0 < i.val
 . by_cases hi1 : i.val + 1 < n
   . rw [dif_pos hi0, dif_pos hi1]
     have hrec := congrFun (extRow_add_two n r0 (i.val - 1)) j
     rw [show i.val - 1 + 2 = i.val + 1 by omega, show i.val - 1 + 1 = i.val by omega,
         Pi.add_apply] at hrec
     rw [hrec]
     have := zmod2_add_self (((pathAdj n + 1).mulVec (extRow n r0 i.val)) j +
       extRow n r0 (i.val - 1) j)
     simpa [add_assoc] using this
   . rw [dif_pos hi0, dif_neg hi1, add_zero]
     have heq : i.val + 1 = n := by omega
     have hrec := congrFun (extRow_add_two n r0 (i.val - 1)) j
     rw [show i.val - 1 + 2 = n by omega, show i.val - 1 + 1 = i.val by omega,
         h0, Pi.zero_apply, Pi.add_apply] at hrec
     exact hrec.symm
 . have hiz : i.val = 0 := by omega
   rw [dif_neg hi0, add_zero, hiz]
   by_cases hi1 : 0 + 1 < n
   . rw [dif_pos hi1]
     have h1 : extRow n r0 1 = (pathAdj n + 1).mulVec (extRow n r0 0) := by
       rw [extRow_one, extRow_zero]
     rw [h1]
     exact zmod2_add_self _
   . rw [dif_neg hi1, add_zero]
     have hn1 : n = 1 := by omega
     rw [extRow_zero, <- extRow_one, <- hn1, h0, Pi.zero_apply]
noncomputable def kerToggleEquiv (n : ℕ) (hn : 0 < n) :
   LinearMap.ker (toggleMatrix n).toLin' ≃ₗ[ZMod 2]
     LinearMap.ker (Polynomial.aeval (pathAdj n + 1) (fibPoly (n + 1))).toLin' where
 toFun v :=
   ⟨fun j => v.1 (⟨0, hn⟩, j), by
     change (Polynomial.aeval (pathAdj n + 1) (fibPoly (n + 1))).mulVec _ = 0
     exact (ker_toggle_eq_extRow hn v.2).2⟩
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
 invFun r :=
   ⟨fun p => extRow n r.1 p.1.val p.2, by
     change (toggleMatrix n).mulVec _ = 0
     exact mulVec_toggle_of_extRow r.1 r.2⟩
 left_inv v := by
   ext ⟨i, j⟩
   exact (congrFun ((ker_toggle_eq_extRow hn v.2).1 i) j).symm
 right_inv r := by
   ext j
   exact congrFun (extRow_zero n r.1) j
lemma phiMap_fibPoly {n : ℕ} (hn : 0 < n) :
   (∀ k (hk : k < n), phiMap n hn (fibPoly (k + 1)) = Pi.single ⟨k, hk⟩ 1) ∧
   phiMap n hn (fibPoly (n + 1)) = 0 := by
 have hlt : ∀ k (hk : k < n), phiMap n hn (fibPoly (k + 1)) = Pi.single ⟨k, hk⟩ 1 := by
   intro k
   induction k using Nat.strong_induction_on with
   | h k ih =>
     intro hk
     match k with
     | 0 =>
       simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, fibPoly, map_one, Matrix.one_mulVec]
     | 1 =>
       ext j
       have h1eq : phiMap n hn (fibPoly (1 + 1)) j = ((pathAdj n).mulVec (Pi.single ⟨0, hn⟩ 1)) j := by
         simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, show (1 : ℕ) + 1 = 2 by rfl,
           fibPoly_two, Polynomial.aeval_X]
       rw [h1eq, mulVec_pathAdj]
       by_cases hj0 : 0 < j.val
       . rw [dif_pos hj0]
         by_cases hj1 : j.val = 1
         . have h1 : j = ⟨1, hk⟩ := Fin.ext hj1
           have h0 : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
           rw [h0, Pi.single_eq_same]
           have hrhs : (Pi.single (⟨1, hk⟩ : Fin n) (1 : ZMod 2) : Fin n -> ZMod 2) j = 1 := by
             rw [h1, Pi.single_eq_same]
           rw [hrhs]
           by_cases h2 : j.val + 1 < n
           . rw [dif_pos h2, Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega), add_zero]
           . rw [dif_neg h2, add_zero]
         . have hne1 : (⟨j.val - 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := by
             intro h; have := congrArg Fin.val h; dsimp at this; omega
           have hne2 : ∀ h : j.val + 1 < n, (⟨j.val + 1, h⟩ : Fin n) ≠ ⟨0, hn⟩ := by
             intro h heq; have := congrArg Fin.val heq; dsimp at this; omega
           have hnej : j ≠ ⟨1, hk⟩ := by intro h; exact hj1 (congrArg Fin.val h)
           rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hnej, zero_add]
           by_cases h2 : j.val + 1 < n
           . rw [dif_pos h2, Pi.single_eq_of_ne (hne2 h2)]
           . rw [dif_neg h2]
       . have hjz : j = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
         rw [hjz]
         have hne1 : (⟨0, hn⟩ : Fin n) ≠ ⟨1, hk⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
         have hne2 : (⟨1, hk⟩ : Fin n) ≠ ⟨0, hn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
         rw [dif_neg (by simp), zero_add, dif_pos (by dsimp; exact hk),
             Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
     | m + 2 =>
       have hm1_lt : m + 1 < n := by omega
       have hm_lt : m < n := by omega
       have hm1 := ih (m + 1) (by omega) hm1_lt
       have hm := ih m (by omega) hm_lt
       have hstep : phiMap n hn (fibPoly (m + 3)) =
           (pathAdj n).mulVec (phiMap n hn (fibPoly (m + 2))) + phiMap n hn (fibPoly (m + 1)) := by
         simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, fibPoly_add_two (m + 1),
           map_add, map_mul, Polynomial.aeval_X, Matrix.mulVec_mulVec]
       rw [hstep, hm1, hm]
       ext j
       rw [Pi.add_apply, mulVec_pathAdj]
       by_cases hj : j.val = m + 2
       . have hjeq : j = ⟨m + 2, hk⟩ := Fin.ext hj
         rw [hjeq]
         have hpos : 0 < m + 2 := by omega
         rw [dif_pos hpos]
         have h1 : (⟨m + 2 - 1, by omega⟩ : Fin n) = ⟨m + 1, hm1_lt⟩ := Fin.ext rfl
         have h2 : (⟨m + 2, hk⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := by
           intro h; have := congrArg Fin.val h; dsimp at this; omega
         rw [h1, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne h2, add_zero]
         by_cases hhi : m + 2 + 1 < n
         . rw [dif_pos hhi, Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega), add_zero]
         . rw [dif_neg hhi, add_zero]
       . have hnej : j ≠ ⟨m + 2, hk⟩ := fun h => hj (congrArg Fin.val h)
         rw [Pi.single_eq_of_ne hnej]
         by_cases hjm : j.val = m
         . have hjeq : j = ⟨m, hm_lt⟩ := Fin.ext hjm
           rw [hjeq]
           have hhi : m + 1 < n := hm1_lt
           rw [dif_pos hhi, Pi.single_eq_same, Pi.single_eq_same]
           by_cases hlo : 0 < m
           . rw [dif_pos hlo, Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega), zero_add]
             exact zmod2_add_self 1
           . rw [dif_neg hlo, zero_add]
             exact zmod2_add_self 1
         . have hnem : j ≠ ⟨m, hm_lt⟩ := fun h => hjm (congrArg Fin.val h)
           rw [Pi.single_eq_of_ne hnem, add_zero]
           have t1 : (if h : 0 < j.val then (Pi.single (M := fun _ : Fin n => ZMod 2) ⟨m + 1, hm1_lt⟩ (1 : ZMod 2)) ⟨j.val - 1, by omega⟩ else 0) = 0 := by
             by_cases hlo : 0 < j.val
             . rw [dif_pos hlo, Pi.single_eq_of_ne]; intro h; have := congrArg Fin.val h; dsimp at this; omega
             . rw [dif_neg hlo]
           have t2 : (if h : j.val + 1 < n then (Pi.single (M := fun _ : Fin n => ZMod 2) ⟨m + 1, hm1_lt⟩ (1 : ZMod 2)) ⟨j.val + 1, h⟩ else 0) = 0 := by
             by_cases hhi : j.val + 1 < n
             . rw [dif_pos hhi, Pi.single_eq_of_ne]; intro h; have := congrArg Fin.val h; dsimp at this; omega
             . rw [dif_neg hhi]
           rw [t1, t2, add_zero]
 refine ⟨hlt, ?_⟩
 by_cases hn1 : n = 1
 . subst hn1
   ext j
   have h1eq : phiMap 1 hn (fibPoly 2) j = ((pathAdj 1).mulVec (Pi.single ⟨0, hn⟩ 1)) j := by
     simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, fibPoly_two, Polynomial.aeval_X]
   rw [h1eq, mulVec_pathAdj, Pi.zero_apply]
   have hj : j.val = 0 := by omega
   rw [dif_neg (by omega), dif_neg (by omega), add_zero]
 . have hm1_lt : n - 1 < n := by omega
   have hm_lt : n - 2 < n := by omega
   have hm1 := hlt (n - 1) hm1_lt
   have hm := hlt (n - 2) hm_lt
   have hstep : phiMap n hn (fibPoly (n + 1)) =
       (pathAdj n).mulVec (phiMap n hn (fibPoly n)) + phiMap n hn (fibPoly (n - 1)) := by
     have hfib := fibPoly_add_two (n - 1)
     rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hfib
     simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, hfib, map_add, map_mul,
       Polynomial.aeval_X, Matrix.mulVec_mulVec]
   rw [show n - 1 + 1 = n by omega] at hm1
   rw [show n - 2 + 1 = n - 1 by omega] at hm
   rw [hstep, hm1, hm]
   ext j
   rw [Pi.add_apply, Pi.zero_apply, mulVec_pathAdj]
   by_cases hjm : j.val = n - 2
   . have hjeq : j = ⟨n - 2, hm_lt⟩ := Fin.ext hjm
     rw [hjeq]
     have hhi : n - 2 + 1 < n := by omega
     rw [dif_pos hhi]
     have h1 : (⟨n - 2 + 1, hhi⟩ : Fin n) = ⟨n - 1, hm1_lt⟩ := Fin.ext (by dsimp; omega)
     rw [h1, Pi.single_eq_same, Pi.single_eq_same]
     by_cases hlo : 0 < n - 2
     . rw [dif_pos hlo, Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega), zero_add]
       exact zmod2_add_self 1
     . rw [dif_neg hlo, zero_add]; exact zmod2_add_self 1
   . have hnem : j ≠ ⟨n - 2, hm_lt⟩ := fun h => hjm (congrArg Fin.val h)
     rw [Pi.single_eq_of_ne hnem, add_zero]
     have t1 : (if h : 0 < j.val then (Pi.single (M := fun _ : Fin n => ZMod 2) ⟨n - 1, hm1_lt⟩ (1 : ZMod 2)) ⟨j.val - 1, by omega⟩ else 0) = 0 := by
       by_cases hlo : 0 < j.val
       . rw [dif_pos hlo, Pi.single_eq_of_ne]; intro h; have := congrArg Fin.val h; dsimp at this; omega
       . rw [dif_neg hlo]
     have t2 : (if h : j.val + 1 < n then (Pi.single (M := fun _ : Fin n => ZMod 2) ⟨n - 1, hm1_lt⟩ (1 : ZMod 2)) ⟨j.val + 1, h⟩ else 0) = 0 := by
       by_cases hhi : j.val + 1 < n
       . rw [dif_pos hhi, Pi.single_eq_of_ne]; intro h; have := congrArg Fin.val h; dsimp at this; omega
       . rw [dif_neg hhi]
     rw [t1, t2, add_zero]
lemma phiMap_surjective (n : ℕ) (hn : 0 < n) : Function.Surjective (phiMap n hn) := by
 intro v
 refine ⟨∑ k : Fin n, C (v k) * fibPoly (k.val + 1), ?_⟩
 rw [map_sum]
 ext j
 rw [Finset.sum_apply]
 have hterm : ∀ k : Fin n,
     phiMap n hn (C (v k) * fibPoly (k.val + 1)) j = if k = j then v k else 0 := by
   intro k
   rw [<- Polynomial.smul_eq_C_mul, map_smul, (phiMap_fibPoly hn).1 k.val k.isLt, Pi.smul_apply]
   by_cases hkj : k = j
   . subst hkj; simp
   . rw [Pi.single_eq_of_ne (Ne.symm hkj)]; simp [hkj]
 simp [hterm]
lemma phiMap_mul (n : ℕ) (hn : 0 < n) (p q : Polynomial (ZMod 2)) :
   phiMap n hn (p * q) = (Polynomial.aeval (pathAdj n) p).mulVec (phiMap n hn q) := by
 simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Matrix.mulVec_mulVec]
lemma phiMap_support_bound {n : ℕ} (hn : 0 < n) :
   ∀ d (hd : d < n) (r : Polynomial (ZMod 2)), r.natDegree ≤ d →
     (∀ j : Fin n, d < j.val -> phiMap n hn r j = 0) ∧
     (r ≠ 0 -> r.natDegree = d -> phiMap n hn r ⟨d, hd⟩ = 1) := by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro hd r hr
   by_cases hrz : r = 0
   . subst hrz; simp
   . by_cases hlt : r.natDegree < d
     . have hsub := ih r.natDegree hlt (by omega) r le_rfl
       refine ⟨fun j hj => hsub.1 j (by omega), fun _ heq => by omega⟩
     . have heq : r.natDegree = d := by omega
       have hlc : r.coeff d = 1 := by
         have hne : r.coeff d ≠ 0 := by
           have := Polynomial.leadingCoeff_ne_zero.mpr hrz
           rwa [Polynomial.leadingCoeff, heq] at this
         exact zmod2_eq_one_of_ne_zero _ hne
       let r' := r + fibPoly (d + 1)
       have hfd : (fibPoly (d + 1)).natDegree = d := fibPoly_natDegree d
       have hflc : (fibPoly (d + 1)).coeff d = 1 := by
         have := (fibPoly_monic d).coeff_natDegree
         rwa [hfd] at this
       have hr_eq : r = fibPoly (d + 1) + r' := by
         have hz := zmod2_poly_add_self (fibPoly (d + 1))
         calc r = r + (fibPoly (d + 1) + fibPoly (d + 1)) := by rw [hz, add_zero]
           _ = fibPoly (d + 1) + r' := by ring
       have hr'_zero_or_lt : r' = 0 \/ r'.natDegree < d := by
         by_cases hz' : r' = 0
         . exact Or.inl hz'
         . right
           have hle : r'.natDegree ≤ d := by
             refine le_trans (Polynomial.natDegree_add_le _ _) ?_
             rw [heq, hfd]; exact max_le le_rfl le_rfl
           have hne : r'.natDegree ≠ d := by
             intro hde
             have hc0 : r'.coeff d = 0 := by simp [r', hlc, hflc, zmod2_add_self]
             have hcne : r'.coeff d ≠ 0 := by
               have := Polynomial.leadingCoeff_ne_zero.mpr hz'
               rwa [Polynomial.leadingCoeff, hde] at this
             exact hcne hc0
           omega
       have hr'_vanish : ∀ j : Fin n, d ≤ j.val -> phiMap n hn r' j = 0 := by
         intro j hj
         rcases hr'_zero_or_lt with hz' | hlt'
         . rw [hz', map_zero]; rfl
         . exact (ih r'.natDegree hlt' (by omega) r' le_rfl).1 j (by omega)
       constructor
       . intro j hj
         rw [hr_eq, map_add, Pi.add_apply, (phiMap_fibPoly hn).1 d hd,
             Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
             hr'_vanish j (by omega), add_zero]
       . intro _ _
         rw [hr_eq, map_add, Pi.add_apply, (phiMap_fibPoly hn).1 d hd,
             Pi.single_eq_same, hr'_vanish ⟨d, hd⟩ le_rfl, add_zero]
lemma phiMap_eq_zero_iff {n : ℕ} (hn : 0 < n) (p : Polynomial (ZMod 2)) :
   phiMap n hn p = 0 ↔ fibPoly (n + 1) ∣ p := by
 constructor
 . intro hp
   have hmon : (fibPoly (n + 1)).Monic := fibPoly_monic n
   let r := p %ₘ fibPoly (n + 1)
   have hdiv : p = fibPoly (n + 1) * (p /ₘ fibPoly (n + 1)) + r :=
     (Polynomial.modByMonic_add_div p (fibPoly (n + 1))).symm.trans (add_comm _ _)
   have hr0 : phiMap n hn r = 0 := by
     have h1 : phiMap n hn (fibPoly (n + 1) * (p /ₘ fibPoly (n + 1))) = 0 := by
       rw [mul_comm, phiMap_mul, (phiMap_fibPoly hn).2, Matrix.mulVec_zero]
     have h2 := congrArg (phiMap n hn) hdiv
     rw [hp, map_add, h1, zero_add] at h2
     exact h2.symm
   have hr_deg : r.natDegree < n := by
     by_cases hrz : r = 0
     . rw [hrz]; simp [hn]
     . have hlt := Polynomial.degree_modByMonic_lt p hmon
       rw [Polynomial.degree_eq_natDegree hrz, Polynomial.degree_eq_natDegree hmon.ne_zero,
           fibPoly_natDegree] at hlt
       exact WithBot.coe_lt_coe.mp hlt
   have hrz : r = 0 := by
     by_contra hne
     have h1 := (phiMap_support_bound hn r.natDegree hr_deg r le_rfl).2 hne rfl
     rw [hr0, Pi.zero_apply] at h1
     exact zero_ne_one h1
   exact ⟨p /ₘ fibPoly (n + 1), by conv_lhs => rw [hdiv, hrz, add_zero]⟩
 . rintro ⟨q, rfl⟩
   rw [mul_comm, phiMap_mul, (phiMap_fibPoly hn).2, Matrix.mulVec_zero]
lemma aeval_add_one_eq_shiftPoly (n : ℕ) (q : Polynomial (ZMod 2)) :
   Polynomial.aeval (pathAdj n + 1) q = Polynomial.aeval (pathAdj n) (shiftPoly q) := by
 rw [shiftPoly, Polynomial.aeval_comp]
 simp
lemma sum_C_mul_X_pow_natDegree_lt {d : ℕ} (c : Fin d -> ZMod 2)
   (hne : (∑ i : Fin d, C (c i) * X ^ i.val) ≠ 0) :
   (∑ i : Fin d, C (c i) * X ^ i.val).natDegree < d := by
 by_contra hge
 have hge' : d ≤ (∑ i : Fin d, C (c i) * X ^ i.val).natDegree := Nat.le_of_not_lt hge
 set p := ∑ i : Fin d, C (c i) * X ^ i.val
 have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
 have hc : ∀ k, p.coeff k = ∑ i : Fin d, if k = i.val then c i else 0 := by
   intro k
   change (∑ i : Fin d, C (c i) * X ^ i.val).coeff k = _
   simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
 have hc0 : p.coeff p.natDegree = 0 := by
   rw [hc]
   apply Finset.sum_eq_zero; intro i _
   rw [if_neg (by omega)]
 exact hlc hc0
lemma nullity_eq_gcd_natDegree (n : ℕ) (hn : 0 < n) :
   nullity n = (EuclideanDomain.gcd (fibPoly (n + 1)) (shiftPoly (fibPoly (n + 1)))).natDegree := by
 rw [nullity, LinearEquiv.finrank_eq (kerToggleEquiv n hn)]
 set f := fibPoly (n + 1)
 set g := shiftPoly f
 set h := EuclideanDomain.gcd f g
 have hfne : f ≠ 0 := fibPoly_ne_zero (by omega)
 have hhne : h ≠ 0 := by
   intro hz
   have h1 : h ∣ f := EuclideanDomain.gcd_dvd_left f g
   rw [hz, zero_dvd_iff] at h1
   exact hfne h1
 obtain ⟨f', hf'⟩ : ∃ f', f = h * f' := EuclideanDomain.gcd_dvd_left f g
 obtain ⟨g', hg'⟩ : ∃ g', g = h * g' := EuclideanDomain.gcd_dvd_right f g
 have hcop : IsCoprime f' g' := by
   refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
   apply mul_left_cancel₀ hhne
   have hbez : h = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
     EuclideanDomain.gcd_eq_gcd_ab f g
   calc
     h * (EuclideanDomain.gcdA f g * f' + EuclideanDomain.gcdB f g * g')
       = (h * f') * EuclideanDomain.gcdA f g + (h * g') * EuclideanDomain.gcdB f g := by ring
     _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by rw [<- hf', <- hg']
     _ = h := hbez.symm
     _ = h * 1 := (mul_one h).symm
 have hmem_iff : ∀ p : Polynomial (ZMod 2),
     phiMap n hn p ∈ LinearMap.ker (Polynomial.aeval (pathAdj n + 1) f).toLin' ↔ f' ∣ p := by
   intro p
   change (Polynomial.aeval (pathAdj n + 1) f).mulVec (phiMap n hn p) = 0 ↔ f' ∣ p
   rw [aeval_add_one_eq_shiftPoly, <- phiMap_mul, phiMap_eq_zero_iff hn]
   change f ∣ g * p ↔ f' ∣ p
   constructor
   . intro hdvd
     rw [hf', hg'] at hdvd
     have h1 : f' ∣ g' * p := by
       rcases hdvd with ⟨q, hq⟩
       refine ⟨q, ?_⟩
       apply mul_left_cancel₀ hhne
       linear_combination hq
     exact hcop.dvd_of_dvd_mul_left h1
   . rintro ⟨q, rfl⟩
     rw [hf', hg']
     exact ⟨g' * q, by ring⟩
 let polyOf : (Fin h.natDegree -> ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2) :=
   { toFun := fun c => ∑ i : Fin h.natDegree, C (c i) * X ^ i.val
     map_add' := fun a b => by
       simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
     map_smul' := fun s a => by
       simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
         Finset.mul_sum, mul_assoc] }
 have hpolyOf_deg : ∀ c : Fin h.natDegree -> ZMod 2,
     polyOf c = 0 \/ (polyOf c).natDegree < h.natDegree := by
   intro c
   by_cases hz : polyOf c = 0
   . exact Or.inl hz
   . exact Or.inr (sum_C_mul_X_pow_natDegree_lt c hz)
 have hpolyOf_inj : Function.Injective polyOf := by
   intro a b hab
   ext i
   have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i.val) hab
   have hc : ∀ c : Fin h.natDegree -> ZMod 2, (polyOf c).coeff i.val = c i := by
     intro c
     simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
       Polynomial.coeff_C_mul_X_pow]
     rw [Finset.sum_eq_single i]
     . simp
     . intro j _ hji; simp [show i.val ≠ j.val from fun heq => hji (Fin.ext heq.symm)]
     . intro hi; exact absurd (Finset.mem_univ i) hi
   rwa [hc a, hc b] at hcoeff
 let mapL : (Fin h.natDegree -> ZMod 2) →ₗ[ZMod 2]
     LinearMap.ker (Polynomial.aeval (pathAdj n + 1) f).toLin' :=
   { toFun := fun c => ⟨phiMap n hn (f' * polyOf c), (hmem_iff _).mpr (dvd_mul_right f' _)⟩
     map_add' := fun a b => by ext j; simp [mul_add]
     map_smul' := fun s a => by
       ext j
       simp only [map_smul, mul_smul_comm, Submodule.coe_smul_of_tower, RingHom.id_apply] }
 have hinj : Function.Injective mapL := by
   intro a b hab
   have h0 : phiMap n hn (f' * (polyOf a - polyOf b)) = 0 := by
     have hsub := congrArg Subtype.val hab
     change phiMap n hn (f' * polyOf a) = phiMap n hn (f' * polyOf b) at hsub
     rw [mul_sub, map_sub, hsub, sub_self]
   rw [phiMap_eq_zero_iff hn] at h0
   change f ∣ f' * (polyOf a - polyOf b) at h0
   rw [hf'] at h0
   have hdvd : h ∣ polyOf (a - b) := by
     rw [map_sub]
     rcases h0 with ⟨q, hq⟩
     have hf'ne : f' ≠ 0 := by intro hz; rw [hz, mul_zero] at hf'; exact hfne hf'
     refine ⟨q, ?_⟩
     apply mul_left_cancel₀ hf'ne
     linear_combination hq
   have hzero : polyOf (a - b) = 0 := by
     by_contra hz
     rcases hpolyOf_deg (a - b) with hz' | hlt
     . exact hz hz'
     . have hle := Polynomial.natDegree_le_of_dvd hdvd hz
       omega
   have hab0 : a - b = 0 := hpolyOf_inj (by rw [hzero, map_zero])
   exact sub_eq_zero.mp hab0
 have hsurj : Function.Surjective mapL := by
   rintro ⟨v, hv⟩
   obtain ⟨p, rfl⟩ := phiMap_surjective n hn v
   have hfp : f' ∣ p := (hmem_iff p).mp hv
   rcases hfp with ⟨q, rfl⟩
   have hmon : h.Monic := by
     have hlc : h.leadingCoeff = 1 :=
       zmod2_eq_one_of_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hhne)
     exact hlc
   let r := q %ₘ h
   have hr_deg : ∀ j, h.natDegree ≤ j -> r.coeff j = 0 := by
     intro j hj
     by_cases hrz : r = 0
     . rw [hrz]; simp
     . apply Polynomial.coeff_eq_zero_of_natDegree_lt
       have hlt := Polynomial.degree_modByMonic_lt q hmon
       rw [Polynomial.degree_eq_natDegree hrz, Polynomial.degree_eq_natDegree hhne] at hlt
       have hlt' : r.natDegree < h.natDegree := by exact_mod_cast hlt
       omega
   let c : Fin h.natDegree -> ZMod 2 := fun i => r.coeff i.val
   have hpc : polyOf c = r := by
     ext j
     simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
       Polynomial.coeff_C_mul_X_pow]
     by_cases hj : j < h.natDegree
     . rw [Finset.sum_eq_single ⟨j, hj⟩]
       . simp [c]
       . intro i _ hi; simp [show j ≠ i.val from fun heq => hi (Fin.ext heq.symm)]
       . intro hmem; exact absurd (Finset.mem_univ _) hmem
     . rw [hr_deg j (by omega)]
       apply Finset.sum_eq_zero; intro i _
       simp [show j ≠ i.val by omega]
   refine ⟨c, ?_⟩
   apply Subtype.ext
   change phiMap n hn (f' * polyOf c) = phiMap n hn (f' * q)
   rw [hpc]
   have hmod := Polynomial.modByMonic_add_div q h
   have hdiff : f' * q = f' * r + f * (q /ₘ h) := by
     rw [hf']; linear_combination f' * hmod.symm
   rw [hdiff, map_add, (phiMap_eq_zero_iff hn _).mpr (dvd_mul_right f _), add_zero]
 let e := LinearEquiv.ofBijective mapL ⟨hinj, hsurj⟩
 rw [<- LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
lemma nat_eq_pow_two_mul_odd {m : ℕ} (hm : 0 < m) :
   ∃ a r : ℕ, m = 2 ^ a * (2 * r + 1) := by
 induction m using Nat.strong_induction_on with
 | h m ih =>
   rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨r, rfl⟩
   . have hk : 0 < k := by omega
     obtain ⟨a, r, har⟩ := ih k (by omega) hk
     exact ⟨a + 1, r, by rw [pow_succ', mul_assoc, <- har]; omega⟩
   . exact ⟨0, r, by simp⟩
lemma nullity_formula {n a r : ℕ} (hn : n + 1 = 2 ^ a * (2 * r + 1)) :
   ∃ (H Q : Polynomial (ZMod 2)),
     fibG r = (if 3 ∣ (2 * r + 1) then X + 1 else 1) * H ∧
     ¬ X ∣ H /\ ¬ (X + 1) ∣ H /\ Squarefree H ∧
     Q = EuclideanDomain.gcd H (shiftPoly H) ∧
     shiftPoly Q = Q /\ ¬ X ∣ Q /\ Squarefree Q ∧
     nullity n = (if 3 ∣ (2 * r + 1) then 2 * (2 ^ a - 1) else 0) + 2 ^ (a + 1) * Q.natDegree := by
 have hn_pos : 0 < n \/ n = 0 := Nat.eq_zero_or_pos n |>.symm
 let u := 2 * r + 1
 have hsqG : Squarefree (fibG r) := squarefree_fibG r
 have hXG : ¬ X ∣ fibG r := not_X_dvd_fibG r
 have h3_iff : (X + 1) ∣ fibG r ↔ 3 ∣ u := X_add_one_dvd_fibG_iff r
 have hH_ex : ∃ H : Polynomial (ZMod 2),
     fibG r = (if 3 ∣ u then X + 1 else 1) * H /\ ¬ X ∣ H /\ ¬ (X + 1) ∣ H /\ Squarefree H := by
   by_cases h3 : 3 ∣ u
   . obtain ⟨H, hH⟩ := h3_iff.mpr h3
     refine ⟨H, by simp [h3, hH], fun hX => hXG (by rw [hH]; exact dvd_mul_of_dvd_right hX _),
       fun h1 => ?_, fun d hd => hsqG d (by rw [hH]; exact dvd_mul_of_dvd_right hd _)⟩
     have hsq1 : (X + 1) * (X + 1) ∣ fibG r := by
       rcases h1 with ⟨q, hq⟩
       exact ⟨q, by rw [hH, hq]; ring⟩
     have hu1 := hsqG (X + 1) hsq1
     have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
     rw [natDegree_X_add_one] at hd0; omega
   . refine ⟨fibG r, by simp [h3], hXG, fun h1 => h3 (h3_iff.mp h1), hsqG⟩
 obtain ⟨H, hGeq, hXH, hX1H, hsqH⟩ := hH_ex
 let Q := EuclideanDomain.gcd H (shiftPoly H)
 have hQ_shift : shiftPoly Q = Q := by
   dsimp only [Q]
   rw [shiftPoly_gcd, shiftPoly_invol, gcd_comm_zmod2]
 have hXQ : ¬ X ∣ Q := fun h => hXH (dvd_trans h (EuclideanDomain.gcd_dvd_left _ _))
 have hsqQ : Squarefree Q := fun d hd => hsqH d (dvd_trans hd (EuclideanDomain.gcd_dvd_left _ _))
 refine ⟨H, Q, hGeq, hXH, hX1H, hsqH, rfl, hQ_shift, hXQ, hsqQ, ?_⟩
 by_cases hn0 : n = 0
 . subst hn0
   have ha0 : a = 0 := by
     by_contra hne
     have : 2 ≤ 2 ^ a := by
       cases a with | zero => contradiction | succ k => exact le_mul_of_one_le_left (by decide) (Nat.one_le_pow k 2 (by decide))
     nlinarith
   have hr0 : r = 0 := by subst ha0; simp at hn; omega
   subst ha0; subst hr0
   have hG0 : fibG 0 = 1 := by simp [fibG, fibPoly]
   have hH1 : H = 1 := by simp [hG0] at hGeq; exact hGeq.symm
   have hQ1 : Q = 1 := by
     dsimp only [Q]; rw [hH1]
     apply gcd_eq_of_dvd_iff; intro d; simp [shiftPoly]
   have hnull0 : nullity 0 = 0 := by
     rw [nullity]
     have : Subsingleton (LinearMap.ker (toggleMatrix 0).toLin') := inferInstance
     exact Module.finrank_zero_of_subsingleton
   simp [hnull0, hQ1]
 have hn_gt : 0 < n := Nat.pos_of_ne_zero hn0
 rw [nullity_eq_gcd_natDegree n hn_gt, hn, fibPoly_pow_two_mul, fibPoly_two_mul_add_one,
     <- pow_mul, show 2 * 2 ^ a = 2 ^ (a + 1) by rw [pow_succ']]
 have hX_prime : Prime (X : Polynomial (ZMod 2)) := Polynomial.prime_X
 have hX1_prime : Prime (X + 1 : Polynomial (ZMod 2)) := prime_X_add_one
 have hX_nd_X1 : ¬ (X : Polynomial (ZMod 2)) ∣ (X + 1) := by
   rw [Polynomial.X_dvd_iff]; simp
 have hX1_nd_X : ¬ (X + 1 : Polynomial (ZMod 2)) ∣ X := by
   intro h; have h1 := shiftPoly_dvd_iff.mpr h
   rw [shiftPoly_X_add_one, shiftPoly_X] at h1; exact hX_nd_X1 h1
 have hX_nd_sH : ¬ X ∣ shiftPoly H := by
   intro h; rw [<- shiftPoly_X_add_one, shiftPoly_dvd_iff] at h; exact hX1H h
 have hX1_nd_sH : ¬ (X + 1) ∣ shiftPoly H := by
   intro h; rw [<- shiftPoly_X, shiftPoly_dvd_iff] at h; exact hXH h
 have hcop_X_X1 : IsCoprime (X : Polynomial (ZMod 2)) (X + 1) :=
   isCoprime_of_prime_not_dvd hX_prime hX_nd_X1
 have hcop_X_H : IsCoprime X H := isCoprime_of_prime_not_dvd hX_prime hXH
 have hcop_X1_H : IsCoprime (X + 1) H := isCoprime_of_prime_not_dvd hX1_prime hX1H
 have hcop_X_sH : IsCoprime X (shiftPoly H) := isCoprime_of_prime_not_dvd hX_prime hX_nd_sH
 have hcop_X1_sH : IsCoprime (X + 1) (shiftPoly H) := isCoprime_of_prime_not_dvd hX1_prime hX1_nd_sH
 by_cases h3 : 3 ∣ u
 . simp only [h3, ite_true] at hGeq ⊢
   rw [hGeq, mul_pow, shiftPoly_mul, shiftPoly_mul, shiftPoly_pow, shiftPoly_pow, shiftPoly_pow,
       shiftPoly_X, shiftPoly_X_add_one]
   have hcopL1 : IsCoprime (X ^ (2 ^ a - 1)) ((X + 1) ^ 2 ^ (a + 1) * H ^ 2 ^ (a + 1)) :=
     (hcop_X_X1.pow_right.mul_right hcop_X_H.pow_right).pow_left
   have hcopL2 : IsCoprime ((X + 1) ^ 2 ^ (a + 1)) (H ^ 2 ^ (a + 1)) :=
     hcop_X1_H.pow_left.pow_right
   have hcopR1 : IsCoprime ((X + 1) ^ (2 ^ a - 1)) (X ^ 2 ^ (a + 1) * (shiftPoly H) ^ 2 ^ (a + 1)) :=
     (hcop_X_X1.symm.pow_right.mul_right hcop_X1_sH.pow_right).pow_left
   have hcopR2 : IsCoprime (X ^ 2 ^ (a + 1)) ((shiftPoly H) ^ 2 ^ (a + 1)) :=
     hcop_X_sH.pow_left.pow_right
   rw [gcd_mul_left_of_isCoprime hcopL1, gcd_mul_left_of_isCoprime hcopL2]
   rw [gcd_mul_right_of_isCoprime hcopR1, gcd_mul_right_of_isCoprime hcopR2,
       gcd_mul_right_of_isCoprime hcopR1, gcd_mul_right_of_isCoprime hcopR2,
       gcd_mul_right_of_isCoprime hcopR1, gcd_mul_right_of_isCoprime hcopR2]
   rw [gcd_eq_one_of_isCoprime hcop_X_X1.pow_left.pow_right,
       gcd_prime_pow_prime_pow,
       gcd_eq_one_of_isCoprime hcop_X_sH.pow_left.pow_right,
       gcd_prime_pow_prime_pow,
       gcd_eq_one_of_isCoprime hcop_X_X1.symm.pow_left.pow_right,
       gcd_eq_one_of_isCoprime hcop_X1_sH.pow_left.pow_right,
       gcd_eq_one_of_isCoprime hcop_X1_H.symm.pow_left.pow_right,
       gcd_eq_one_of_isCoprime hcop_X_H.symm.pow_left.pow_right,
       gcd_pow_eq_pow_gcd]
   have hmin1 : min (2 ^ a - 1) (2 ^ (a + 1)) = 2 ^ a - 1 := by
     apply min_eq_left; rw [pow_succ']; have := Nat.one_le_pow a 2 (by decide); omega
   have hmin2 : min (2 ^ (a + 1)) (2 ^ a - 1) = 2 ^ a - 1 := by
     rw [min_comm, hmin1]
   rw [hmin1, hmin2]
   simp only [one_mul, mul_one]
   have hHne : H ≠ 0 := by
     intro hz; rw [hz, mul_zero] at hGeq
     have hne : fibPoly u ≠ 0 := fibPoly_ne_zero (by omega)
     rw [fibPoly_two_mul_add_one, hGeq, zero_pow (by decide)] at hne; exact hne rfl
   have hQne : Q ≠ 0 := by
     intro hz; have hd : Q ∣ H := EuclideanDomain.gcd_dvd_left H (shiftPoly H)
     rw [hz, zero_dvd_iff] at hd; exact hHne hd
   have hQeq_def : EuclideanDomain.gcd H (shiftPoly H) = Q := rfl
   rw [hQeq_def,
       Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
         (mul_ne_zero (pow_ne_zero _ hX1_prime.ne_zero) (pow_ne_zero _ hQne)),
       Polynomial.natDegree_mul (pow_ne_zero _ hX1_prime.ne_zero) (pow_ne_zero _ hQne),
       Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
       Polynomial.natDegree_X, natDegree_X_add_one, mul_one]
   have h3' : 3 ∣ 2 * r + 1 := h3
   simp only [h3', ite_true]
   omega
 . simp only [h3, ite_false, one_mul] at hGeq ⊢
   rw [hGeq, shiftPoly_mul, shiftPoly_pow, shiftPoly_pow, shiftPoly_X]
   have hcopL : IsCoprime (X ^ (2 ^ a - 1)) (H ^ 2 ^ (a + 1)) := hcop_X_H.pow_left.pow_right
   have hcopR : IsCoprime ((X + 1) ^ (2 ^ a - 1)) ((shiftPoly H) ^ 2 ^ (a + 1)) :=
     hcop_X1_sH.pow_left.pow_right
   rw [gcd_mul_left_of_isCoprime hcopL, gcd_mul_right_of_isCoprime hcopR,
       gcd_mul_right_of_isCoprime hcopR]
   rw [gcd_eq_one_of_isCoprime hcop_X_X1.pow_left.pow_right,
       gcd_eq_one_of_isCoprime hcop_X_sH.pow_left.pow_right,
       gcd_eq_one_of_isCoprime hcop_X1_H.symm.pow_left.pow_right,
       gcd_pow_eq_pow_gcd]
   simp only [one_mul, mul_one]
   rw [Polynomial.natDegree_pow]
   have h3' : ¬ 3 ∣ 2 * r + 1 := h3
   simp only [h3', ite_false, zero_add]
   rfl
lemma odd_mul_of_dvd {u p : ℕ} (hu : Odd u) (hp : p ∣ u) :
   ∃ k : ℕ, Odd k /\ u = p * k := by
 rcases hp with ⟨k, rfl⟩
 exact ⟨k, (Nat.odd_mul.mp hu).2, rfl⟩
lemma H1_thm : ∀ n : ℕ, 0 < n →
   (nullity n = 2 -> ∃ k, Odd k /\ n + 1 = 6 * k) ∧
   (nullity n = 4 -> ∃ k, Odd k /\ n + 1 = 5 * k) ∧
   (nullity n = 6 -> ∃ k, Odd k /\ n + 1 = 12 * k) ∧
   (nullity n = 8 -> (∃ k, Odd k /\ n + 1 = 10 * k /\ ¬ 17 ∣ n + 1) ∨
     (∃ k, Odd k /\ n + 1 = 17 * k /\ ¬ 10 ∣ n + 1)) ∧
   (nullity n = 10 -> ∃ k, Odd k /\ n + 1 = 30 * k) := by
 intro n _
 obtain ⟨a, r, har0⟩ := nat_eq_pow_two_mul_odd (Nat.succ_pos n)
 have har : n + 1 = 2 ^ a * (2 * r + 1) := har0
 obtain ⟨H, Q, hGeq, hXH, hX1H, hsqH, hQeq, hQshift, hXQ, hsqQ, hnull⟩ := nullity_formula har
 obtain ⟨R, hQR⟩ := shift_invariant_comp_quad Q hQshift
 have hQdeg_even : Q.natDegree = 2 * R.natDegree := by rw [hQR, comp_quad_natDegree]
 have hQ_dvd_fib : Q ∣ fibPoly (2 * r + 1) := by
   rw [fibPoly_two_mul_add_one, hGeq]
   have hQH : Q ∣ H := by rw [hQeq]; exact EuclideanDomain.gcd_dvd_left _ _
   exact dvd_pow (dvd_mul_of_dvd_right hQH _) (by decide)
 have hu_odd : Odd (2 * r + 1) := ⟨r, rfl⟩
 have h2a_ge : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
 have hpow_step : ∀ m : ℕ, 3 ≤ m -> 14 ≤ 2 * (2 ^ m - 1) := by
   intro m hm
   have : 8 ≤ 2 ^ m := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
   omega
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 . -- nullity n = 2
   intro h2
   rw [h2] at hnull
   have h3 : 3 ∣ (2 * r + 1) := by
     by_contra hn3
     simp only [hn3, ite_false, zero_add, hQdeg_even] at hnull
     have : 4 ∣ 2 ^ (a + 1) * (2 * R.natDegree) := by
       rw [pow_succ']
       exact ⟨2 ^ a * R.natDegree, by ring⟩
     omega
   simp only [h3, ite_true, hQdeg_even] at hnull
   have ha1 : a = 1 := by
     by_contra hne
     rcases lt_or_gt_of_ne hne with hlt | hgt
     . have ha0 : a = 0 := by omega
       subst ha0; simp at hnull
     . have ha2 : 2 ≤ a := by omega
       have : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
       omega
   subst ha1
   obtain ⟨k, hk, hu3⟩ := odd_mul_of_dvd hu_odd h3
   exact ⟨k, hk, by rw [har, hu3]; ring⟩
 . -- nullity n = 4
   intro h4
   rw [h4] at hnull
   have ha0 : a = 0 := by
     by_contra hne
     have hge1 : 1 ≤ a := by omega
     have h4dvd : 4 ∣ 2 ^ (a + 1) * (2 * R.natDegree) := by
       rw [pow_succ']; exact ⟨2 ^ a * R.natDegree, by ring⟩
     by_cases h3 : 3 ∣ (2 * r + 1)
     . simp only [h3, ite_true, hQdeg_even] at hnull
       have h2a_even : 2 ∣ 2 ^ a := by
         cases a with | zero => omega | succ k => rw [pow_succ']; exact dvd_mul_right 2 _
       rcases h2a_even with ⟨t, ht⟩
       have : 2 * (2 ^ a - 1) % 4 = 2 := by omega
       omega
     . simp only [h3, ite_false, zero_add, hQdeg_even] at hnull
       have h8dvd : 8 ∣ 2 ^ (a + 1) * (2 * R.natDegree) := by
         cases a with
         | zero => omega
         | succ k => rw [pow_succ', pow_succ']; exact ⟨2 ^ k * R.natDegree, by ring⟩
       omega
   subst ha0
   simp only [pow_zero, Nat.sub_self, mul_zero, ite_self, zero_add, zero_add, pow_one] at hnull
   have hQd2 : Q.natDegree = 2 := by omega
   have hQeq2 : Q = X ^ 2 + X + 1 := shift_invariant_deg_two Q hQshift hQd2 hXQ
   have h5 : 5 ∣ (2 * r + 1) := quad_dvd_fibPoly_imp_five_dvd (hQeq2 ▸ hQ_dvd_fib)
   obtain ⟨k, hk, hu5⟩ := odd_mul_of_dvd hu_odd h5
   exact ⟨k, hk, by rw [har, hu5]; simp⟩
 . -- nullity n = 6
   intro h6
   rw [h6] at hnull
   have h3 : 3 ∣ (2 * r + 1) := by
     by_contra hn3
     simp only [hn3, ite_false, zero_add, hQdeg_even] at hnull
     have : 4 ∣ 2 ^ (a + 1) * (2 * R.natDegree) := by
       rw [pow_succ']; exact ⟨2 ^ a * R.natDegree, by ring⟩
     omega
   simp only [h3, ite_true, hQdeg_even] at hnull
   have ha2 : a = 2 := by
     match a with
     | 0 => simp at hnull; omega
     | 1 => simp at hnull; omega
     | 2 => rfl
     | m + 3 => have := hpow_step (m + 3) (by omega); omega
   subst ha2
   obtain ⟨k, hk, hu3⟩ := odd_mul_of_dvd hu_odd h3
   exact ⟨k, hk, by rw [har, hu3]; ring⟩
 . -- nullity n = 8
   intro h8
   rw [h8] at hnull
   have hcase : (a = 1 /\ ¬ 3 ∣ (2 * r + 1) /\ Q.natDegree = 2) \/ (a = 0 /\ Q.natDegree = 4) := by
     match a with
     | 0 =>
       simp only [pow_zero, Nat.sub_self, mul_zero, ite_self, zero_add, pow_one] at hnull
       exact Or.inr ⟨rfl, by omega⟩
     | 1 =>
       by_cases h3 : 3 ∣ (2 * r + 1)
       . simp only [h3, ite_true, hQdeg_even] at hnull; omega
       . simp only [h3, ite_false, zero_add] at hnull
         exact Or.inl ⟨rfl, h3, by omega⟩
     | 2 =>
       by_cases h3 : 3 ∣ (2 * r + 1)
       . simp only [h3, ite_true, hQdeg_even] at hnull; omega
       . simp only [h3, ite_false, zero_add, hQdeg_even] at hnull; omega
     | m + 3 =>
       by_cases h3 : 3 ∣ (2 * r + 1)
       . simp only [h3, ite_true] at hnull; have := hpow_step (m + 3) (by omega); omega
       . simp only [h3, ite_false, zero_add, hQdeg_even] at hnull
         have h16 : 16 ∣ 2 ^ (m + 3 + 1) * (2 * R.natDegree) := by
           rw [show m + 3 + 1 = m + 4 by omega, pow_add]
           exact ⟨2 ^ m * (2 * R.natDegree), by ring⟩
         omega
   rcases hcase with ⟨rfl, hnot3, hQd2⟩ | ⟨rfl, hQd4⟩
   . left
     have hQeq2 : Q = X ^ 2 + X + 1 := shift_invariant_deg_two Q hQshift hQd2 hXQ
     have h5 : 5 ∣ (2 * r + 1) := quad_dvd_fibPoly_imp_five_dvd (hQeq2 ▸ hQ_dvd_fib)
     obtain ⟨k, hk, hu5⟩ := odd_mul_of_dvd hu_odd h5
     refine ⟨k, hk, by rw [har, hu5]; ring, ?_⟩
     intro h17n
     have h17u : 17 ∣ (2 * r + 1) := by
       rw [har] at h17n
       exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 17 2) h17n)
     have h17fib : (X ^ 4 + X + 1) ∣ fibPoly (2 * r + 1) := by
       have h17 : (X ^ 4 + X + 1) ∣ fibPoly 17 := by
         rw [show (17 : ℕ) = 2 * 8 + 1 by rfl, fibPoly_two_mul_add_one, fibG_eight_eq]
         exact dvd_pow (dvd_mul_right _ _) (by decide)
       exact dvd_trans h17 (fibPoly_dvd_of_dvd h17u)
     have h17G : (X ^ 4 + X + 1) ∣ fibG r := by
       have hsq17 : Squarefree (X ^ 4 + X + 1 : Polynomial (ZMod 2)) := by
         intro d hd
         have hd' : (X ^ 4 + X + 1 : Polynomial (ZMod 2)).derivative = 1 := by
           simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
             Polynomial.derivative_one, mul_one, add_zero]
           rw [show ((4 : ℕ) : ZMod 2) = 0 by decide, map_zero, zero_mul, zero_add]
         have hdv : d ∣ (X ^ 4 + X + 1 : Polynomial (ZMod 2)).derivative := by
           rcases hd with ⟨q, hq⟩
           rw [hq, Polynomial.derivative_mul, Polynomial.derivative_mul]
           have h1 : d ∣ d.derivative * d * q + d * d.derivative * q := by
             have hz := zmod2_poly_add_self (d * d.derivative * q)
             have heq : d.derivative * d * q + d * d.derivative * q = 0 := by
               rw [mul_comm d.derivative d]; exact hz
             rw [heq]; exact dvd_zero d
           simpa [add_mul, mul_assoc, add_assoc] using
             dvd_add h1 (dvd_mul_right d (d * q.derivative))
         rw [hd'] at hdv
         exact isUnit_of_dvd_one hdv
       rw [fibPoly_two_mul_add_one] at h17fib
       set d := EuclideanDomain.gcd (X ^ 4 + X + 1) (fibG r)
       obtain ⟨a', ha'⟩ : ∃ a', X ^ 4 + X + 1 = d * a' := EuclideanDomain.gcd_dvd_left _ _
       obtain ⟨b', hb'⟩ : ∃ b', fibG r = d * b' := EuclideanDomain.gcd_dvd_right _ _
       have hne17 : (X ^ 4 + X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
         intro hz; have := natDegree_quart_one; rw [hz] at this; simp at this
       have hdne : d ≠ 0 := by
         intro hz; rw [hz, zero_mul] at ha'; exact hne17 ha'
       have hcop_ab : IsCoprime a' b' := by
         refine ⟨EuclideanDomain.gcdA (X ^ 4 + X + 1) (fibG r),
                 EuclideanDomain.gcdB (X ^ 4 + X + 1) (fibG r), ?_⟩
         apply mul_left_cancel₀ hdne
         have hbez : d = (X ^ 4 + X + 1) * EuclideanDomain.gcdA (X ^ 4 + X + 1) (fibG r) +
             fibG r * EuclideanDomain.gcdB (X ^ 4 + X + 1) (fibG r) :=
           EuclideanDomain.gcd_eq_gcd_ab (X ^ 4 + X + 1) (fibG r)
         calc
           d * (EuclideanDomain.gcdA (X ^ 4 + X + 1) (fibG r) * a' +
                EuclideanDomain.gcdB (X ^ 4 + X + 1) (fibG r) * b')
             = (d * a') * EuclideanDomain.gcdA (X ^ 4 + X + 1) (fibG r) +
               (d * b') * EuclideanDomain.gcdB (X ^ 4 + X + 1) (fibG r) := by ring
           _ = (X ^ 4 + X + 1) * EuclideanDomain.gcdA (X ^ 4 + X + 1) (fibG r) +
               fibG r * EuclideanDomain.gcdB (X ^ 4 + X + 1) (fibG r) := by
               rw [<- ha', <- hb']
           _ = d * 1 := by rw [<- hbez, mul_one]
       have ha'_dvd_d : a' ∣ d := by
         rw [ha', hb', mul_pow] at h17fib
         have h1 : a' ∣ d * b' ^ 2 := by
           rcases h17fib with ⟨q, hq⟩
           refine ⟨q, ?_⟩
           apply mul_left_cancel₀ hdne
           linear_combination hq
         exact (hcop_ab.pow_right (n := 2)).dvd_of_dvd_mul_right h1
       have ha'_sq : a' * a' ∣ (X ^ 4 + X + 1) := by
         rcases ha'_dvd_d with ⟨q, hq⟩
         exact ⟨q, by rw [ha', hq]; ring⟩
       have ha'_u : IsUnit a' := hsq17 a' ha'_sq
       rcases ha'_u with ⟨u', hu'⟩
       refine ⟨((u'⁻¹ : (Polynomial (ZMod 2))ˣ) : Polynomial (ZMod 2)) * b', ?_⟩
       calc
         fibG r = d * b' := hb'
         _ = (d * (u' : Polynomial (ZMod 2))) *
             (((u'⁻¹ : (Polynomial (ZMod 2))ˣ) : Polynomial (ZMod 2)) * b') := by
           simp [mul_assoc]
         _ = (X ^ 4 + X + 1) * (((u'⁻¹ : (Polynomial (ZMod 2))ˣ) : Polynomial (ZMod 2)) * b') := by
           rw [hu', <- ha']
     have h17H : (X ^ 4 + X + 1) ∣ H := by
       simp only [hnot3, ite_false, one_mul] at hGeq
       rwa [<- hGeq]
     have h17shift : shiftPoly (X ^ 4 + X + 1) = X ^ 4 + X + 1 := by
       rw [shiftPoly_add, shiftPoly_add, shiftPoly_pow, shiftPoly_X, show shiftPoly 1 = 1 by simp [shiftPoly]]
       have h4 : ((X + 1 : Polynomial (ZMod 2)) ^ 4) = X ^ 4 + 1 := by
         rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, zmod2_poly_sq_add, zmod2_poly_sq_add]; ring
       rw [h4]
       have h11 := zmod2_poly_add_self (1 : Polynomial (ZMod 2))
       calc X ^ 4 + 1 + (X + 1) + 1 = X ^ 4 + X + (1 + 1) + 1 := by ring
         _ = X ^ 4 + X + 1 := by rw [h11, add_zero]
     have h17Q : (X ^ 4 + X + 1) ∣ Q := by
       rw [hQeq]
       exact EuclideanDomain.dvd_gcd h17H (by rw [<- h17shift]; exact shiftPoly_dvd_iff.mpr h17H)
     have hQne : Q ≠ 0 := by intro hz; rw [hz] at hQd2; simp at hQd2
     have hle := Polynomial.natDegree_le_of_dvd h17Q hQne
     rw [natDegree_quart_one, hQd2] at hle
     omega
   . right
     have hQeq4 : Q = X ^ 4 + X + 1 := shift_invariant_deg_four Q hQshift hQd4 hXQ hsqQ
     have h17 : 17 ∣ (2 * r + 1) := quart_dvd_fibPoly_imp_seventeen_dvd (hQeq4 ▸ hQ_dvd_fib)
     obtain ⟨k, hk, hu17⟩ := odd_mul_of_dvd hu_odd h17
     refine ⟨k, hk, by rw [har, hu17]; simp, ?_⟩
     intro h10
     rw [har] at h10
     simp only [pow_zero, one_mul] at h10
     have h2 : 2 ∣ (2 * r + 1) := dvd_trans (by decide : 2 ∣ 10) h10
     omega
 . -- nullity n = 10
   intro h10
   rw [h10] at hnull
   have h3 : 3 ∣ (2 * r + 1) := by
     by_contra hn3
     simp only [hn3, ite_false, zero_add, hQdeg_even] at hnull
     have : 4 ∣ 2 ^ (a + 1) * (2 * R.natDegree) := by
       rw [pow_succ']; exact ⟨2 ^ a * R.natDegree, by ring⟩
     omega
   simp only [h3, ite_true] at hnull
   have ha1 : a = 1 := by
     match a with
     | 0 => simp [hQdeg_even] at hnull; omega
     | 1 => rfl
     | 2 => simp [hQdeg_even] at hnull; omega
     | m + 3 => have := hpow_step (m + 3) (by omega); omega
   subst ha1
   have hQd2 : Q.natDegree = 2 := by simp at hnull; omega
   have hQeq2 : Q = X ^ 2 + X + 1 := shift_invariant_deg_two Q hQshift hQd2 hXQ
   have h5 : 5 ∣ (2 * r + 1) := quad_dvd_fibPoly_imp_five_dvd (hQeq2 ▸ hQ_dvd_fib)
   have h15 : 15 ∣ (2 * r + 1) := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
   obtain ⟨k, hk, hu15⟩ := odd_mul_of_dvd hu_odd h15
   exact ⟨k, hk, by rw [har, hu15]; ring⟩
lemma zmod2_add_self' (x : ZMod 2) : x + x = 0 := by
 fin_cases x <;> decide
lemma toggleMatrix_mulVec_five (n : ℕ) (v : Cell n -> ZMod 2) (i j : Fin n) :
   ((toggleMatrix n).mulVec v) (i, j) =
     v (i, j) +
     (if h : 0 < j.val then v (i, ⟨j.val - 1, by omega⟩) else 0) +
     (if h : j.val + 1 < n then v (i, ⟨j.val + 1, h⟩) else 0) +
     (if h : 0 < i.val then v (⟨i.val - 1, by omega⟩, j) else 0) +
     (if h : i.val + 1 < n then v (⟨i.val + 1, h⟩, j) else 0) := by
 simp only [Matrix.mulVec, dotProduct, toggleMatrix, Fintype.sum_prod_type]
 have hrow : ∀ i' : Fin n,
     (∑ j' : Fin n, (if Nat.dist i.val i'.val + Nat.dist j.val j'.val ≤ 1 then (1 : ZMod 2) else 0) * v (i', j')) =
     (if i' = i then
         v (i, j) +
         (if h : 0 < j.val then v (i, ⟨j.val - 1, by omega⟩) else 0) +
         (if h : j.val + 1 < n then v (i, ⟨j.val + 1, h⟩) else 0)
      else 0) +
     (if i'.val + 1 = i.val then v (i', j) else 0) +
     (if i'.val = i.val + 1 then v (i', j) else 0) := by
   intro i'
   by_cases heq : i' = i
   . subst i'
     have h1 : i.val + 1 ≠ i.val := by omega
     have h2 : i.val ≠ i.val + 1 := by omega
     simp only [ite_true, h1, h2, ite_false, add_zero, Nat.dist_self, zero_add]
     have hsp : ∀ j' : Fin n,
         (if Nat.dist j.val j'.val ≤ 1 then (1 : ZMod 2) else 0) * v (i, j') =
         (if j' = j then v (i, j') else 0) +
         (if j'.val + 1 = j.val then v (i, j') else 0) +
         (if j'.val = j.val + 1 then v (i, j') else 0) := by
       intro j'
       by_cases hj0 : j' = j
       . subst j'; simp [Nat.dist_self]
       . by_cases hj1 : j'.val + 1 = j.val
         . have hj2 : j'.val ≠ j.val + 1 := by omega
           have hd : Nat.dist j.val j'.val ≤ 1 := by rw [Nat.dist]; omega
           rw [if_pos hd, if_neg hj0, if_pos hj1, if_neg hj2, one_mul, zero_add, add_zero]
         . by_cases hj2 : j'.val = j.val + 1
           . have hd : Nat.dist j.val j'.val ≤ 1 := by rw [Nat.dist]; omega
             rw [if_pos hd, if_neg hj0, if_neg hj1, if_pos hj2, one_mul, zero_add, zero_add]
           . have hd : ¬ Nat.dist j.val j'.val ≤ 1 := by
               rw [Nat.dist]; intro hle; apply hj0; ext; omega
             rw [if_neg hd, if_neg hj0, if_neg hj1, if_neg hj2, zero_mul, add_zero, add_zero]
     simp_rw [hsp, Finset.sum_add_distrib]
     congr 1
     . congr 1
       . simp
       . by_cases hj : 0 < j.val
         . rw [dif_pos hj, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
           . simp [show j.val - 1 + 1 = j.val by omega]
           . intro k _ hk; have : k.val + 1 ≠ j.val := by intro h; apply hk; apply Fin.ext; dsimp; omega
             simp [this]
           . intro h; exact absurd (Finset.mem_univ _) h
         . rw [dif_neg hj]; apply Finset.sum_eq_zero; intro k _
           have : k.val + 1 ≠ j.val := by omega
           simp [this]
     . by_cases hj : j.val + 1 < n
       . rw [dif_pos hj, Finset.sum_eq_single ⟨j.val + 1, hj⟩]
         . simp
         . intro k _ hk; have : k.val ≠ j.val + 1 := by intro h; apply hk; ext; exact h
           simp [this]
         . intro h; exact absurd (Finset.mem_univ _) h
       . rw [dif_neg hj]; apply Finset.sum_eq_zero; intro k _
         have : k.val ≠ j.val + 1 := by omega
         simp [this]
   . by_cases h1 : i'.val + 1 = i.val
     . have h2 : i'.val ≠ i.val + 1 := by omega
       have hd : Nat.dist i.val i'.val = 1 := by rw [Nat.dist]; omega
       rw [if_neg heq, if_pos h1, if_neg h2, zero_add, add_zero]
       rw [Finset.sum_eq_single j]
       . rw [hd, Nat.dist_self, add_zero, if_pos le_rfl, one_mul]
       . intro k _ hk
         have : ¬ 1 + Nat.dist j.val k.val ≤ 1 := by
           rw [Nat.dist]; intro hle; apply hk; ext; omega
         rw [hd, if_neg this, zero_mul]
       . intro h; exact absurd (Finset.mem_univ _) h
     . by_cases h2 : i'.val = i.val + 1
       . have hd : Nat.dist i.val i'.val = 1 := by rw [Nat.dist]; omega
         rw [if_neg heq, if_neg h1, if_pos h2, zero_add, zero_add]
         rw [Finset.sum_eq_single j]
         . rw [hd, Nat.dist_self, add_zero, if_pos le_rfl, one_mul]
         . intro k _ hk
           have : ¬ 1 + Nat.dist j.val k.val ≤ 1 := by
             rw [Nat.dist]; intro hle; apply hk; ext; omega
           rw [hd, if_neg this, zero_mul]
         . intro h; exact absurd (Finset.mem_univ _) h
       . have hd : 2 ≤ Nat.dist i.val i'.val := by
           rw [Nat.dist]
           have hne : i'.val ≠ i.val := fun h => heq (Fin.ext h)
           omega
         rw [if_neg heq, if_neg h1, if_neg h2, add_zero, add_zero]
         apply Finset.sum_eq_zero; intro k _
         have : ¬ Nat.dist i.val i'.val + Nat.dist j.val k.val ≤ 1 := by omega
         rw [if_neg this, zero_mul]
 simp_rw [hrow, Finset.sum_add_distrib]
 have s0 : (∑ i' : Fin n, if i' = i then
     v (i, j) + (if h : 0 < j.val then v (i, ⟨j.val - 1, by omega⟩) else 0) +
     (if h : j.val + 1 < n then v (i, ⟨j.val + 1, h⟩) else 0) else 0) =
     v (i, j) + (if h : 0 < j.val then v (i, ⟨j.val - 1, by omega⟩) else 0) +
     (if h : j.val + 1 < n then v (i, ⟨j.val + 1, h⟩) else 0) := by simp
 have s1 : (∑ i' : Fin n, if i'.val + 1 = i.val then v (i', j) else 0) =
     if h : 0 < i.val then v (⟨i.val - 1, by omega⟩, j) else 0 := by
   by_cases hi : 0 < i.val
   . rw [dif_pos hi, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
     . simp [show i.val - 1 + 1 = i.val by omega]
     . intro k _ hk; have : k.val + 1 ≠ i.val := by intro h; apply hk; apply Fin.ext; dsimp; omega
       simp [this]
     . intro h; exact absurd (Finset.mem_univ _) h
   . rw [dif_neg hi]; apply Finset.sum_eq_zero; intro k _
     have : k.val + 1 ≠ i.val := by omega
     simp [this]
 have s2 : (∑ i' : Fin n, if i'.val = i.val + 1 then v (i', j) else 0) =
     if h : i.val + 1 < n then v (⟨i.val + 1, h⟩, j) else 0 := by
   by_cases hi : i.val + 1 < n
   . rw [dif_pos hi, Finset.sum_eq_single ⟨i.val + 1, hi⟩]
     . simp
     . intro k _ hk; have : k.val ≠ i.val + 1 := by intro h; apply hk; ext; exact h
       simp [this]
     . intro h; exact absurd (Finset.mem_univ _) h
   . rw [dif_neg hi]; apply Finset.sum_eq_zero; intro k _
     have : k.val ≠ i.val + 1 := by omega
     simp [this]
 rw [s0, s1, s2]
lemma mirror1D_eq_some_of_lt {m i : ℕ} (hi : i < m) :
   m1D m i = some ⟨i, hi⟩ := by
 have hq : i / (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
 have hr : i % (m + 1) = i := Nat.mod_eq_of_lt (by omega)
 simp only [m1D, hq, hr, hi, dite_true, Nat.zero_mod, ite_true]
lemma mirror1D_tileCoord {m k n : ℕ} (hn : n + 1 = (m + 1) * k)
   (q : Fin k) (a : Fin m) :
   m1D m (tileCoord m k n hn q a).val = some a := by
 have hval : (tileCoord m k n hn q a).val =
     (if q.val % 2 = 0 then a.val else m - 1 - a.val) + (m + 1) * q.val := by
   simp only [tileCoord]; ring
 set r := if q.val % 2 = 0 then a.val else m - 1 - a.val
 have hr_lt : r < m := by dsimp only [r]; split_ifs <;> omega
 have hdiv : (r + (m + 1) * q.val) / (m + 1) = q.val := by
   rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), zero_add]
 have hmod : (r + (m + 1) * q.val) % (m + 1) = r := by
   rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
 simp only [m1D, hval, hdiv, hmod, hr_lt, dite_true]
 congr 1; apply Fin.ext; dsimp only [r]
 split_ifs <;> omega
lemma tileCoord_div {m k n : ℕ} (hn : n + 1 = (m + 1) * k)
   (q : Fin k) (a : Fin m) :
   (tileCoord m k n hn q a).val / (m + 1) = q.val := by
 have hval : (tileCoord m k n hn q a).val =
     (if q.val % 2 = 0 then a.val else m - 1 - a.val) + (m + 1) * q.val := by
   simp only [tileCoord]; ring
 set r := if q.val % 2 = 0 then a.val else m - 1 - a.val
 have hr_lt : r < m := by dsimp only [r]; split_ifs <;> omega
 rw [hval, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), zero_add]
lemma tileCoord_injective {m k n : ℕ} (hn : n + 1 = (m + 1) * k) :
   Function.Injective (fun p : Fin k × Fin m => tileCoord m k n hn p.1 p.2) := by
 rintro ⟨q1, a1⟩ ⟨q2, a2⟩ h
 have hq : q1 = q2 := by
   apply Fin.ext
   have := congrArg (fun x : Fin n => x.val / (m + 1)) h
   simpa only [tileCoord_div] using this
 have ha : a1 = a2 := by
   have := congrArg (fun x : Fin n => m1D m x.val) h
   simp only [mirror1D_tileCoord, Option.some.injEq] at this
   exact this
 exact Prod.ext hq ha
lemma tileCell_injective {m k n : ℕ} (hn : n + 1 = (m + 1) * k) :
   Function.Injective (fun p : (Fin k × Fin k) × Cell m => tC m k n hn p.1 p.2) := by
 rintro ⟨⟨q1, q2⟩, ⟨a1, a2⟩⟩ ⟨⟨q1', q2'⟩, ⟨a1', a2'⟩⟩ h
 have h1 : (q1, a1) = (q1', a1') :=
   tileCoord_injective hn (show tileCoord m k n hn q1 a1 = tileCoord m k n hn q1' a1' from congrArg Prod.fst h)
 have h2 : (q2, a2) = (q2', a2') :=
   tileCoord_injective hn (show tileCoord m k n hn q2 a2 = tileCoord m k n hn q2' a2' from congrArg Prod.snd h)
 cases h1; cases h2; rfl
lemma exists_tileCoord_of_mirror1D_some {m k n : ℕ} (hn : n + 1 = (m + 1) * k)
   (i : Fin n) (a : Fin m) (h : m1D m i.val = some a) :
   ∃ q : Fin k, tileCoord m k n hn q a = i := by
 have hq_lt : i.val / (m + 1) < k := by
   have hi : i.val < (m + 1) * k := by omega
   exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (by rw [mul_comm]; exact hi)
 refine ⟨⟨i.val / (m + 1), hq_lt⟩, ?_⟩
 apply Fin.ext
 dsimp only [tileCoord]
 by_cases hlt : i.val % (m + 1) < m
 . simp only [m1D, hlt, dite_true, Option.some.injEq] at h
   have ha : a.val = if (i.val / (m + 1)) % 2 = 0 then i.val % (m + 1) else m - 1 - i.val % (m + 1) :=
     congrArg Fin.val h.symm
   have hdiv : (i.val / (m + 1)) * (m + 1) + i.val % (m + 1) = i.val := by
     rw [mul_comm]; exact Nat.div_add_mod i.val (m + 1)
   rw [ha]
   split_ifs <;> omega
 . simp only [m1D, hlt, dite_false] at h
   cases h
lemma lift1D_neighbors_none {m k n : ℕ} (hm : 0 < m) (hn : n + 1 = (m + 1) * k)
   (f : Fin m -> ZMod 2) (i : Fin n) (hnone : m1D m i.val = none) :
   (if h : 0 < i.val then lift1D m n f ⟨i.val - 1, by omega⟩ else 0) +
   (if h : i.val + 1 < n then lift1D m n f ⟨i.val + 1, h⟩ else 0) = 0 := by
 have hr : i.val % (m + 1) = m := by
   by_cases hlt : i.val % (m + 1) < m
   . simp only [m1D, hlt, dite_true] at hnone; cases hnone
   . have hlt' : i.val % (m + 1) < m + 1 := Nat.mod_lt i.val (Nat.succ_pos m)
     omega
 have hdiv : (m + 1) * (i.val / (m + 1)) + i.val % (m + 1) = i.val := Nat.div_add_mod i.val (m + 1)
 set q := i.val / (m + 1)
 have hi_eq : i.val = (m + 1) * q + m := by omega
 have hi_pos : 0 < i.val := by omega
 have hi_hi : i.val + 1 < n := by
   have hlt : i.val < n := i.isLt
   have hne : i.val + 1 ≠ n := by
     intro heq
     have h1 : (m + 1) * (q + 1) + 1 = (m + 1) * k := by linarith
     have hdvd : (m + 1) ∣ 1 := by
       refine ⟨k - (q + 1), ?_⟩
       have hle : q + 1 ≤ k := by nlinarith
       zify [hle] at h1 ⊢; linarith
     have := Nat.le_of_dvd (by decide) hdvd; omega
   omega
 rw [dif_pos hi_pos, dif_pos hi_hi]
 have hprev_eq : i.val - 1 = (m - 1) + (m + 1) * q := by omega
 have hnext_eq : i.val + 1 = 0 + (m + 1) * (q + 1) := by linarith
 have hprev_div : (i.val - 1) / (m + 1) = q := by
   rw [hprev_eq, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), zero_add]
 have hprev_mod : (i.val - 1) % (m + 1) = m - 1 := by
   rw [hprev_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
 have hnext_div : (i.val + 1) / (m + 1) = q + 1 := by
   rw [hnext_eq, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), zero_add]
 have hnext_mod : (i.val + 1) % (m + 1) = 0 := by
   rw [hnext_eq, Nat.add_mul_mod_self_left, Nat.zero_mod]
 have hmir : m1D m (i.val - 1) = m1D m (i.val + 1) := by
   simp only [m1D, hprev_div, hprev_mod, hnext_div, hnext_mod]
   rw [dif_pos (by omega), dif_pos hm]
   congr 1; apply Fin.ext; dsimp
   by_cases hq : q % 2 = 0
   . have hq1 : (q + 1) % 2 ≠ 0 := by omega
     simp [hq, hq1]
   . have hq1 : (q + 1) % 2 = 0 := by omega
     simp [hq, hq1]
 simp only [lift1D, hmir]
 exact zmod2_add_self' _
lemma lift1D_neighbors_some {m k n : ℕ} (_hm : 0 < m) (hn : n + 1 = (m + 1) * k)
   (f : Fin m -> ZMod 2) (i : Fin n) (a : Fin m) (hsome : m1D m i.val = some a) :
   (if h : 0 < i.val then lift1D m n f ⟨i.val - 1, by omega⟩ else 0) +
   (if h : i.val + 1 < n then lift1D m n f ⟨i.val + 1, h⟩ else 0) =
   (if h : 0 < a.val then f ⟨a.val - 1, by omega⟩ else 0) +
   (if h : a.val + 1 < m then f ⟨a.val + 1, h⟩ else 0) := by
 have hdiv : (m + 1) * (i.val / (m + 1)) + i.val % (m + 1) = i.val := Nat.div_add_mod i.val (m + 1)
 set q := i.val / (m + 1)
 set r := i.val % (m + 1)
 have hi_eq : i.val = r + (m + 1) * q := by omega
 have hr_lt : r < m := by
   by_cases hlt : r < m
   . exact hlt
   . simp only [m1D, show ¬ i.val % (m + 1) < m from hlt, dite_false] at hsome
     cases hsome
 have ha_eq : a.val = if q % 2 = 0 then r else m - 1 - r := by
   simp only [m1D, show i.val % (m + 1) < m from hr_lt, dite_true, Option.some.injEq] at hsome
   exact congrArg Fin.val hsome.symm
 have hprev : (if h : 0 < i.val then lift1D m n f ⟨i.val - 1, by omega⟩ else 0) =
     if h : 0 < r then f ⟨if q % 2 = 0 then r - 1 else m - 1 - (r - 1), by split_ifs <;> omega⟩ else 0 := by
   by_cases hr0 : 0 < r
   . have hi_pos : 0 < i.val := by omega
     rw [dif_pos hi_pos, dif_pos hr0]
     have hpe : i.val - 1 = (r - 1) + (m + 1) * q := by omega
     have hpd : (i.val - 1) / (m + 1) = q := by
       rw [hpe, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), zero_add]
     have hpm : (i.val - 1) % (m + 1) = r - 1 := by
       rw [hpe, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
     simp only [lift1D, m1D, hpd, hpm, show r - 1 < m by omega, dite_true]
   . rw [dif_neg hr0]
     by_cases hi_pos : 0 < i.val
     . rw [dif_pos hi_pos]
       have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
         rw [hq0, mul_zero, add_zero] at hi_eq; omega
       have hpe : i.val - 1 = m + (m + 1) * (q - 1) := by
         have : (m + 1) * q = (m + 1) * (q - 1) + (m + 1) := by
           rw [<- Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
         omega
       have hpm : (i.val - 1) % (m + 1) = m := by
         rw [hpe, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
       simp only [lift1D, m1D, hpm, lt_self_iff_false, dite_false]
     . rw [dif_neg hi_pos]
 have hnext : (if h : i.val + 1 < n then lift1D m n f ⟨i.val + 1, h⟩ else 0) =
     if h : r + 1 < m then f ⟨if q % 2 = 0 then r + 1 else m - 1 - (r + 1), by split_ifs <;> omega⟩ else 0 := by
   by_cases hr1 : r + 1 < m
   . have hi_hi : i.val + 1 < n := by
       have hq_lt : q < k := by
         have : i.val < (m + 1) * k := by omega
         exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (by rw [mul_comm]; exact this)
       have h1 : (q + 1) * (m + 1) ≤ k * (m + 1) := Nat.mul_le_mul_right (m + 1) hq_lt
       nlinarith
     rw [dif_pos hi_hi, dif_pos hr1]
     have hne : i.val + 1 = (r + 1) + (m + 1) * q := by omega
     have hnd : (i.val + 1) / (m + 1) = q := by
       rw [hne, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), zero_add]
     have hnm : (i.val + 1) % (m + 1) = r + 1 := by
       rw [hne, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
     simp only [lift1D, m1D, hnd, hnm, hr1, dite_true]
   . rw [dif_neg hr1]
     by_cases hi_hi : i.val + 1 < n
     . rw [dif_pos hi_hi]
       have hne : i.val + 1 = m + (m + 1) * q := by omega
       have hnm : (i.val + 1) % (m + 1) = m := by
         rw [hne, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
       simp only [lift1D, m1D, hnm, lt_self_iff_false, dite_false]
     . rw [dif_neg hi_hi]
 rw [hprev, hnext]
 by_cases hq : q % 2 = 0
 . have ha_r : a.val = r := by simpa only [hq, ite_true] using ha_eq
   congr 1
   . by_cases h0 : 0 < r
     . have h0a : 0 < a.val := by omega
       simp only [h0, h0a, dite_true]
       exact congrArg f (Fin.ext (by simp [hq, ha_r]))
     . have h0a : ¬ 0 < a.val := by omega
       simp only [h0, h0a, dite_false]
   . by_cases h1 : r + 1 < m
     . have h1a : a.val + 1 < m := by omega
       simp only [h1, h1a, dite_true]
       exact congrArg f (Fin.ext (by simp [hq, ha_r]))
     . have h1a : ¬ a.val + 1 < m := by omega
       simp only [h1, h1a, dite_false]
 . have ha_r : a.val = m - 1 - r := by simpa only [hq, ite_false] using ha_eq
   rw [add_comm]
   congr 1
   . by_cases h1 : r + 1 < m
     . have h0a : 0 < a.val := by omega
       simp only [h1, h0a, dite_true]
       exact congrArg f (Fin.ext (by simp only [hq, ite_false]; omega))
     . have h0a : ¬ 0 < a.val := by omega
       simp only [h1, h0a, dite_false]
   . by_cases h0 : 0 < r
     . have h1a : a.val + 1 < m := by omega
       simp only [h0, h1a, dite_true]
       exact congrArg f (Fin.ext (by simp only [hq, ite_false]; omega))
     . have h1a : ¬ a.val + 1 < m := by omega
       simp only [h0, h1a, dite_false]
lemma mirrorLift_mem_ker {m k n : ℕ} (hm : 0 < m) (hn : n + 1 = (m + 1) * k)
   {v : Cell m -> ZMod 2} (hv : (toggleMatrix m).mulVec v = 0) :
   (toggleMatrix n).mulVec (mL m n v) = 0 := by
 ext ⟨i, j⟩
 rw [toggleMatrix_mulVec_five, Pi.zero_apply]
 cases hi : m1D m i.val with
 | none =>
   have hself : mL m n v (i, j) = 0 := by simp [mL, hi]
   have hleft : (if h : 0 < j.val then mL m n v (i, ⟨j.val - 1, by omega⟩) else 0) = 0 := by
     split_ifs <;> simp [mL, hi]
   have hright : (if h : j.val + 1 < n then mL m n v (i, ⟨j.val + 1, h⟩) else 0) = 0 := by
     split_ifs <;> simp [mL, hi]
   rw [hself, hleft, hright, add_zero, add_zero, zero_add]
   cases hj : m1D m j.val with
   | none =>
     have hup : (if h : 0 < i.val then mL m n v (⟨i.val - 1, by omega⟩, j) else 0) = 0 := by
       split_ifs <;> simp [mL, hj]
     have hdn : (if h : i.val + 1 < n then mL m n v (⟨i.val + 1, h⟩, j) else 0) = 0 := by
       split_ifs <;> simp [mL, hj]
     rw [hup, hdn, add_zero]
   | some b =>
     have hcol : ∀ i' : Fin n, mL m n v (i', j) = lift1D m n (fun a => v (a, b)) i' := by
       intro i'; simp only [mL, lift1D, hj]; cases m1D m i'.val <;> rfl
     simp_rw [hcol]
     exact lift1D_neighbors_none hm hn (fun a => v (a, b)) i hi
 | some a =>
   cases hj : m1D m j.val with
   | none =>
     have hself : mL m n v (i, j) = 0 := by simp [mL, hi, hj]
     have hup : (if h : 0 < i.val then mL m n v (⟨i.val - 1, by omega⟩, j) else 0) = 0 := by
       split_ifs <;> simp [mL, hj]
     have hdn : (if h : i.val + 1 < n then mL m n v (⟨i.val + 1, h⟩, j) else 0) = 0 := by
       split_ifs <;> simp [mL, hj]
     rw [hself, hup, hdn, add_zero, add_zero, zero_add]
     have hrow : ∀ j' : Fin n, mL m n v (i, j') = lift1D m n (fun b => v (a, b)) j' := by
       intro j'; simp only [mL, lift1D, hi]; cases m1D m j'.val <;> rfl
     simp_rw [hrow]
     exact lift1D_neighbors_none hm hn (fun b => v (a, b)) j hj
   | some b =>
     have hself : mL m n v (i, j) = v (a, b) := by simp [mL, hi, hj]
     have hrow : ∀ j' : Fin n, mL m n v (i, j') = lift1D m n (fun b' => v (a, b')) j' := by
       intro j'; simp only [mL, lift1D, hi]; cases m1D m j'.val <;> rfl
     have hcol : ∀ i' : Fin n, mL m n v (i', j) = lift1D m n (fun a' => v (a', b)) i' := by
       intro i'; simp only [mL, lift1D, hj]; cases m1D m i'.val <;> rfl
     have hH := lift1D_neighbors_some hm hn (fun b' => v (a, b')) j b hj
     have hV := lift1D_neighbors_some hm hn (fun a' => v (a', b)) i a hi
     have htarget := congrFun hv (a, b)
     rw [toggleMatrix_mulVec_five, Pi.zero_apply] at htarget
     rw [hself]
     simp_rw [hrow, hcol]
     calc
       v (a, b) + (if h : 0 < j.val then lift1D m n (fun b' => v (a, b')) ⟨j.val - 1, by omega⟩ else 0) +
         (if h : j.val + 1 < n then lift1D m n (fun b' => v (a, b')) ⟨j.val + 1, h⟩ else 0) +
         (if h : 0 < i.val then lift1D m n (fun a' => v (a', b)) ⟨i.val - 1, by omega⟩ else 0) +
         (if h : i.val + 1 < n then lift1D m n (fun a' => v (a', b)) ⟨i.val + 1, h⟩ else 0)
         = v (a, b) +
           ((if h : 0 < j.val then lift1D m n (fun b' => v (a, b')) ⟨j.val - 1, by omega⟩ else 0) +
            (if h : j.val + 1 < n then lift1D m n (fun b' => v (a, b')) ⟨j.val + 1, h⟩ else 0)) +
           ((if h : 0 < i.val then lift1D m n (fun a' => v (a', b)) ⟨i.val - 1, by omega⟩ else 0) +
            (if h : i.val + 1 < n then lift1D m n (fun a' => v (a', b)) ⟨i.val + 1, h⟩ else 0)) := by ring
       _ = v (a, b) +
           ((if h : 0 < b.val then v (a, ⟨b.val - 1, by omega⟩) else 0) +
            (if h : b.val + 1 < m then v (a, ⟨b.val + 1, h⟩) else 0)) +
           ((if h : 0 < a.val then v (⟨a.val - 1, by omega⟩, b) else 0) +
            (if h : a.val + 1 < m then v (⟨a.val + 1, h⟩, b) else 0)) := by rw [hH, hV]
       _ = 0 := by linear_combination htarget
lemma mirrorLift_injective {m n : ℕ} (hmn : m ≤ n) :
   Function.Injective (mL m n) := by
 intro v1 v2 h
 ext ⟨a, b⟩
 have heq := congrFun h (⟨a.val, by omega⟩, ⟨b.val, by omega⟩)
 simpa only [mL, mirror1D_eq_some_of_lt a.isLt, mirror1D_eq_some_of_lt b.isLt] using heq
lemma mirrorLift_sum {m n d : ℕ} (f : Fin d -> Cell m -> ZMod 2) :
   mL m n (fun c => ∑ r : Fin d, f r c) = fun p => ∑ r : Fin d, mL m n (f r) p := by
 ext ⟨i, j⟩
 simp only [mL]
 cases m1D m i.val <;> cases m1D m j.val <;> simp
lemma mirrorLift_smul {m n : ℕ} (s : ZMod 2) (v : Cell m -> ZMod 2) :
   mL m n (s • v) = s • mL m n v := by
 ext ⟨i, j⟩
 simp only [mL, Pi.smul_apply, smul_eq_mul]
 cases m1D m i.val <;> cases m1D m j.val <;> simp
lemma mirrorLift_evalB_tileCell {m k n d : ℕ} (hn : n + 1 = (m + 1) * k)
   (B : Fin d -> Cell m -> ZMod 2) (v : Fin d -> ZMod 2) (t : Fin k × Fin k) (c : Cell m) :
   mL m n (evalB B v) (tC m k n hn t c) = evalB B v c := by
 simp only [mL, tC, mirror1D_tileCoord]
lemma linearIndependent_of_pivots {m d : ℕ} (B : Fin d -> Cell m -> ZMod 2)
   (piv : Fin d -> Cell m) (hpiv : ∀ r s, B r (piv s) = if r = s then 1 else 0) :
   LinearIndependent (ZMod 2) B := by
 rw [Fintype.linearIndependent_iff]
 intro g hg s
 have h1 := congrFun hg (piv s)
 simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hpiv] at h1
 rw [Finset.sum_eq_single s] at h1
 . simpa using h1
 . intro r _ hrs; simp [hrs]
 . intro hs; exact absurd (Finset.mem_univ s) hs
lemma ker_eq_range_mirrorLift_evalB {m k n d : ℕ} (hm : 0 < m) (hk : 0 < k)
   (hn : n + 1 = (m + 1) * k) (hnull : nullity n = d)
   (B : Fin d -> Cell m -> ZMod 2)
   (hB_ker : ∀ r, (toggleMatrix m).mulVec (B r) = 0)
   (hB_indep : LinearIndependent (ZMod 2) B) :
   ∀ w : Cell n -> ZMod 2, (toggleMatrix n).mulVec w = 0 ↔
     ∃ v : Fin d -> ZMod 2, w = mL m n (evalB B v) := by
 have hmn : m ≤ n := by nlinarith
 let Bn : Fin d -> LinearMap.ker (toggleMatrix n).toLin' :=
   fun r => ⟨mL m n (B r), mirrorLift_mem_ker hm hn (hB_ker r)⟩
 have hBn_indep : LinearIndependent (ZMod 2) Bn := by
   rw [Fintype.linearIndependent_iff]
   intro g hg
   have hval : ∑ r : Fin d, g r • mL m n (B r) = 0 := by
     have := congrArg Subtype.val hg
     simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using this
   have hpull : mL m n (∑ r : Fin d, g r • B r) = mL m n 0 := by
     have h0 : mL m n 0 = 0 := by ext ⟨i, j⟩; simp only [mL, Pi.zero_apply]; cases m1D m i.val <;> cases m1D m j.val <;> rfl
     rw [h0, <- hval]
     ext p
     have h1 : (∑ r : Fin d, g r • B r) = fun c => ∑ r : Fin d, g r * B r c := by
       ext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
     rw [h1, mirrorLift_sum]
     simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
     congr 1; ext r
     exact congrFun (mirrorLift_smul (g r) (B r)) p
   have hzero := mirrorLift_injective hmn hpull
   exact Fintype.linearIndependent_iff.mp hB_indep g hzero
 have hcard : Module.finrank (ZMod 2) (LinearMap.ker (toggleMatrix n).toLin') = Fintype.card (Fin d) := by
   rw [Fintype.card_fin]; exact hnull
 have hspan : Submodule.span (ZMod 2) (Set.range Bn) = ⊤ := by
   apply Submodule.eq_top_of_finrank_eq
   rw [finrank_span_eq_card hBn_indep, hcard]
 intro w
 constructor
 . intro hw
   let w' : LinearMap.ker (toggleMatrix n).toLin' := ⟨w, hw⟩
   have hmem : w' ∈ Submodule.span (ZMod 2) (Set.range Bn) := by rw [hspan]; trivial
   obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
   refine ⟨v, ?_⟩
   have hval : (∑ r : Fin d, v r • (Bn r).1) = w := by
     have := congrArg Subtype.val hv
     simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
   rw [<- hval]
   ext p
   rw [show evalB B v = fun c => ∑ r : Fin d, v r * B r c from rfl, mirrorLift_sum]
   simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
   congr 1; ext r
   exact (congrFun (mirrorLift_smul (v r) (B r)) p).symm
 . rintro ⟨v, rfl⟩
   have hvker : (toggleMatrix m).mulVec (evalB B v) = 0 := by
     have heq : evalB B v = ∑ r : Fin d, v r • B r := by
       ext c; simp only [evalB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
     rw [heq, Matrix.mulVec_sum]
     apply Finset.sum_eq_zero; intro r _
     rw [Matrix.mulVec_smul, hB_ker r, smul_zero]
   exact mirrorLift_mem_ker hm hn hvker
lemma worstCost_le (n N : ℕ)
   (h : ∀ a : Cell n -> ZMod 2, ∃ w : Cell n -> ZMod 2,
     (toggleMatrix n).mulVec w = 0 /\ weight (a + w) ≤ N) :
   worstCost n ≤ N := by
 rw [worstCost]
 apply csSup_le (Set.range_nonempty _)
 rintro _ ⟨a, rfl⟩
 obtain ⟨w, hw, hle⟩ := h a
 have hmem : weight (a + w) ∈ {t : ℕ | ∃ b : Cell n -> ZMod 2,
     (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a /\ weight b = t} := by
   refine ⟨a + w, ?_, rfl⟩
   rw [Matrix.mulVec_add, hw, add_zero]
 exact le_trans (Nat.sInf_le hmem) hle
lemma le_worstCost (n N : ℕ) (a : Cell n -> ZMod 2)
   (h : ∀ w : Cell n -> ZMod 2, (toggleMatrix n).mulVec w = 0 -> N ≤ weight (a + w)) :
   N ≤ worstCost n := by
 rw [worstCost]
 let f : (Cell n -> ZMod 2) -> ℕ := fun a =>
   sInf {t : ℕ | ∃ b : Cell n -> ZMod 2,
     (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a /\ weight b = t}
 have hbdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
 refine le_trans ?_ (le_csSup hbdd (Set.mem_range_self a))
 have hne : {t : ℕ | ∃ b : Cell n -> ZMod 2,
     (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a /\ weight b = t}.Nonempty :=
   ⟨weight a, a, rfl, rfl⟩
 apply le_csInf hne
 rintro t ⟨b, hb, rfl⟩
 have hw : (toggleMatrix n).mulVec (b + a) = 0 := by
   rw [Matrix.mulVec_add, hb]
   ext c; exact zmod2_add_self' _
 have hab : a + (b + a) = b := by
   ext c; simp only [Pi.add_apply]
   have := zmod2_add_self' (a c)
   calc a c + (b c + a c) = b c + (a c + a c) := by ring
     _ = b c := by rw [this, add_zero]
 have hle := h (b + a) hw
 rwa [hab] at hle
lemma two_mul_weight_eq_sign_sum {n : ℕ} (a w : Cell n -> ZMod 2) :
   (2 * weight (a + w) : ℤ) =
     ∑ p : Cell n, (1 - zS (a p) * zS (w p)) := by
 have hcell : ∀ x y : ZMod 2,
     (if x + y ≠ 0 then (2 : ℤ) else 0) = 1 - zS x * zS y := by
   intro x y; fin_cases x <;> fin_cases y <;> decide
 have hw : (2 * weight (a + w) : ℤ) =
     ∑ p : Cell n, if (a + w) p ≠ 0 then (2 : ℤ) else 0 := by
   simp only [weight, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
   ring
 rw [hw]
 congr 1; ext p
 exact hcell (a p) (w p)
lemma exists_sign_assign_of_card {α : Type*} [DecidableEq α] (S : Finset α)
   (w : ℤ) (hb : |w| ≤ (S.card : ℤ)) (hp : Even ((S.card : ℤ) - w)) :
   ∃ f : α -> ZMod 2, ∑ c ∈ S, zS (f c) = w := by
 rcases hp with ⟨r, hr⟩
 have hr0 : 0 ≤ r := by
   have := (abs_le.mp hb).2; omega
 have hr_le : r.toNat ≤ S.card := by
   have := (abs_le.mp hb).1; omega
 obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr_le
 refine ⟨fun c => if c ∈ T then 1 else 0, ?_⟩
 have hsum : ∑ c ∈ S, zS (if c ∈ T then (1 : ZMod 2) else 0) =
     ∑ c ∈ S, if c ∈ T then (-1 : ℤ) else 1 := by
   congr 1; ext c; by_cases hc : c ∈ T <;> simp [hc, zS]
 rw [hsum, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTS]
 simp only [Finset.sum_const, nsmul_eq_mul, mul_neg_one, mul_one]
 have hcomp : (S.filter (fun x => x ∉ T)).card + T.card = S.card := by
   have := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ∈ T)
   rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTS] at this
   omega
 omega
lemma sign_sum_tile_odd {k : ℕ} (hk : Odd k) (f : Fin k × Fin k -> ZMod 2) :
   Odd (∑ t : Fin k × Fin k, zS (f t)) := by
 have hodd_card : Odd (k * k) := hk.mul hk
 have hparity : Even ((∑ t : Fin k × Fin k, zS (f t)) - (k * k : ℤ)) := by
   have hcard : (k * k : ℤ) = ∑ _t : Fin k × Fin k, (1 : ℤ) := by
     simp [Fintype.card_prod]
   rw [hcard, <- Finset.sum_sub_distrib]
   have hft : ∀ x : ZMod 2, zS x - 1 = 2 * (if x = 0 then (0 : ℤ) else -1) := by
     intro x; fin_cases x <;> decide
   have hterm : ∀ t : Fin k × Fin k, zS (f t) - 1 = 2 * (if f t = 0 then (0 : ℤ) else -1) :=
     fun t => hft (f t)
   simp_rw [hterm, <- Finset.mul_sum]
   exact even_two_mul _
 rcases hodd_card with ⟨m, hm⟩
 rcases hparity with ⟨r, hr⟩
 exact ⟨r + m, by omega⟩
lemma worstCost_of_basis
   {m d u D n k : ℕ} (hm : 0 < m) (hk : Odd k) (hn : n + 1 = (m + 1) * k)
   (hnull : nullity n = d) (heven : Even (k ^ 2 * u + D))
   (B : Fin d -> Cell m -> ZMod 2)
   (hB_ker : ∀ r, (toggleMatrix m).mulVec (B r) = 0)
   (hB_indep : LinearIndependent (ZMod 2) B)
   (hu : (Finset.univ.filter (fun c : Cell m => colVec B c ≠ 0)).card = u)
   (W0 : (Fin d -> ZMod 2) -> ℤ)
   (hW0_bound : ∀ x, x ≠ 0 -> |W0 x| ≤ ((Finset.univ.filter (fun c : Cell m => colVec B c = x)).card : ℤ))
   (hW0_par : ∀ x, x ≠ 0 -> Even (((Finset.univ.filter (fun c : Cell m => colVec B c = x)).card : ℤ) - W0 x))
   (hW0_max : ∀ v : Fin d -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2), W0 x * chi v x ≤ (D : ℤ))
   (hDefect : ∀ W : (Fin d -> ZMod 2) -> ℤ,
     (∀ x, x ≠ 0 -> (Finset.univ.filter (fun c : Cell m => colVec B c = x)).card = 0 -> W x = 0) →
     (∀ x, x ≠ 0 -> Even (W x - ((Finset.univ.filter (fun c : Cell m => colVec B c = x)).card : ℤ))) →
     ∃ v : Fin d -> ZMod 2,
       (D : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2), W x * chi v x) :
   2 * worstCost n + k ^ 2 * u + D = 2 * n ^ 2 := by
 have hk_pos : 0 < k := by rcases hk with ⟨t, rfl⟩; omega
 have hker := ker_eq_range_mirrorLift_evalB hm hk_pos hn hnull B hB_ker hB_indep
 let Um : Finset (Cell m) := Finset.univ.filter (fun c : Cell m => colVec B c ≠ 0)
 have hUm_card : Um.card = u := hu
 let activePairs : Finset ((Fin k × Fin k) × Cell m) := Finset.univ ×ˢ Um
 let activeCells : Finset (Cell n) := activePairs.image (fun p => tC m k n hn p.1 p.2)
 let zeroCells : Finset (Cell n) := Finset.univ \ activeCells
 have hactive_card : activeCells.card = k ^ 2 * u := by
   rw [Finset.card_image_of_injective _ (tileCell_injective hn), Finset.card_product,
       Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hUm_card, sq]
 have hzero_card : zeroCells.card + k ^ 2 * u = n ^ 2 := by
   have hdisj : Disjoint zeroCells activeCells := disjoint_sdiff_self_left
   have hunion : zeroCells ∪ activeCells = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
   have hcard := Finset.card_union_of_disjoint hdisj
   rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, <- sq, hactive_card] at hcard
   exact hcard.symm
 have hzero_eval : ∀ p ∈ zeroCells, ∀ v : Fin d -> ZMod 2,
     mL m n (evalB B v) p = 0 := by
   intro ⟨i, j⟩ hp v
   simp only [mL]
   cases hi : m1D m i.val with
   | none => rfl
   | some a =>
     cases hj : m1D m j.val with
     | none => rfl
     | some b =>
       have hnot : (a, b) ∉ Um := by
         intro hmem
         obtain ⟨qi, hqi⟩ := exists_tileCoord_of_mirror1D_some hn i a hi
         obtain ⟨qj, hqj⟩ := exists_tileCoord_of_mirror1D_some hn j b hj
         have hact : (i, j) ∈ activeCells := by
           refine Finset.mem_image.mpr ⟨((qi, qj), (a, b)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩, ?_⟩
           exact Prod.ext hqi hqj
         exact (Finset.mem_sdiff.mp hp).2 hact
       have hcol0 : colVec B (a, b) = 0 := by
         simp only [Um, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
         exact hnot
       simp only [evalB]
       apply Finset.sum_eq_zero; intro r _
       have hr0 : B r (a, b) = 0 := congrFun hcol0 r
       rw [hr0, mul_zero]
 have hweight_id : ∀ (a : Cell n -> ZMod 2) (v : Fin d -> ZMod 2),
     (2 * weight (a + mL m n (evalB B v)) : ℤ) =
       2 * ((zeroCells.filter (fun p => a p ≠ 0)).card : ℤ) + (k ^ 2 * u : ℤ) -
       ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
         (∑ c ∈ Finset.univ.filter (fun c : Cell m => colVec B c = x),
           ∑ t : Fin k × Fin k, zS (a (tC m k n hn t c))) * chi v x := by
   intro a v
   rw [two_mul_weight_eq_sign_sum]
   have hpart : (∑ p : Cell n, (1 - zS (a p) * zS (mL m n (evalB B v) p))) =
       (∑ p ∈ zeroCells, (1 - zS (a p) * zS (mL m n (evalB B v) p))) +
       (∑ p ∈ activeCells, (1 - zS (a p) * zS (mL m n (evalB B v) p))) := by
     rw [<- Finset.sum_union disjoint_sdiff_self_left,
         Finset.sdiff_union_of_subset (Finset.subset_univ _)]
   rw [hpart]
   have hsum_zero : ∑ p ∈ zeroCells, (1 - zS (a p) * zS (mL m n (evalB B v) p)) =
       2 * ((zeroCells.filter (fun p => a p ≠ 0)).card : ℤ) := by
     have h1 : ∀ p ∈ zeroCells,
         (1 - zS (a p) * zS (mL m n (evalB B v) p)) =
         if a p ≠ 0 then (2 : ℤ) else 0 := by
       intro p hp
       rw [hzero_eval p hp v]
       have hz : zS 0 = 1 := rfl
       rw [hz, mul_one]
       by_cases ha : a p = 0
       . simp [ha, zS]
       . simp [ha, zS]
     rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
         Finset.sum_const_zero, add_zero]
     ring
   have hsum_act : ∑ p ∈ activeCells, (1 - zS (a p) * zS (mL m n (evalB B v) p)) =
       (k ^ 2 * u : ℤ) -
       ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
         (∑ c ∈ Finset.univ.filter (fun c : Cell m => colVec B c = x),
           ∑ t : Fin k × Fin k, zS (a (tC m k n hn t c))) * chi v x := by
     rw [Finset.sum_image (fun p1 _ p2 _ h => tileCell_injective hn h)]
     rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
     have hcard_act : (activePairs.card : ℤ) = (k ^ 2 * u : ℤ) := by
       simp only [activePairs, Finset.card_product, Finset.card_univ, Fintype.card_prod,
         Fintype.card_fin, hUm_card, sq]
       push_cast; ring
     rw [hcard_act]
     congr 1
     have hterm : ∀ p : (Fin k × Fin k) × Cell m,
         zS (a (tC m k n hn p.1 p.2)) *
           zS (mL m n (evalB B v) (tC m k n hn p.1 p.2)) =
         zS (a (tC m k n hn p.1 p.2)) * chi v (colVec B p.2) := by
       intro ⟨t, c⟩
       rw [mirrorLift_evalB_tileCell]
       rfl
     simp_rw [hterm]
     rw [Finset.sum_product_right]
     have hgroup : ∀ c ∈ Um,
         (∑ t : Fin k × Fin k, zS (a (tC m k n hn t c)) * chi v (colVec B c)) =
         (∑ t : Fin k × Fin k, zS (a (tC m k n hn t c))) * chi v (colVec B c) := by
       intro c _; rw [Finset.sum_mul]
     rw [Finset.sum_congr rfl hgroup]
     have hfiber := Finset.sum_fiberwise_of_maps_to (s := Um) (t := Finset.univ.erase (0 : Fin d -> ZMod 2))
       (g := colVec B)
       (fun c hc => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2, Finset.mem_univ _⟩)
       (fun c => (∑ t : Fin k × Fin k, zS (a (tC m k n hn t c))) * chi v (colVec B c))
     rw [<- hfiber]
     apply Finset.sum_congr rfl
     intro x hx
     have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
     have hfilt : Um.filter (fun c => colVec B c = x) = Finset.univ.filter (fun c => colVec B c = x) := by
       ext c; simp only [Um, Finset.mem_filter, Finset.mem_univ, true_and]
       exact ⟨fun h => h.2, fun h => ⟨h ▸ hx0, h⟩⟩
     rw [hfilt, Finset.sum_mul]
     apply Finset.sum_congr rfl
     intro c hc
     rw [(Finset.mem_filter.mp hc).2]
   rw [hsum_zero, hsum_act]; ring
 have hupper : 2 * worstCost n + k ^ 2 * u + D ≤ 2 * n ^ 2 := by
   have hstep : ∀ a : Cell n -> ZMod 2, ∃ w : Cell n -> ZMod 2,
       (toggleMatrix n).mulVec w = 0 ∧
       (2 * weight (a + w) + k ^ 2 * u + D : ℕ) ≤ 2 * n ^ 2 := by
     intro a
     let Wa : (Fin d -> ZMod 2) -> ℤ := fun x =>
       ∑ c ∈ Finset.univ.filter (fun c : Cell m => colVec B c = x),
         ∑ t : Fin k × Fin k, zS (a (tC m k n hn t c))
     have hWa_supp : ∀ x, x ≠ 0 →
         (Finset.univ.filter (fun c : Cell m => colVec B c = x)).card = 0 -> Wa x = 0 := by
       intro x _ hc0
       simp only [Wa, Finset.card_eq_zero.mp hc0, Finset.sum_empty]
     have hWa_par : ∀ x, x ≠ 0 →
         Even (Wa x - ((Finset.univ.filter (fun c : Cell m => colVec B c = x)).card : ℤ)) := by
       intro x _
       have hcard : ((Finset.univ.filter (fun c : Cell m => colVec B c = x)).card : ℤ) =
           ∑ _c ∈ Finset.univ.filter (fun c : Cell m => colVec B c = x), (1 : ℤ) := by simp
       simp only [Wa]
       rw [hcard, <- Finset.sum_sub_distrib]
       have heven_term : ∀ c, Even ((∑ t : Fin k × Fin k, zS (a (tC m k n hn t c))) - 1) := by
         intro c
         rcases sign_sum_tile_odd hk (fun t => a (tC m k n hn t c)) with ⟨r, hr⟩
         exact ⟨r, by omega⟩
       exact Finset.even_sum _ (fun c _ => heven_term c)
     obtain ⟨v, hv⟩ := hDefect Wa hWa_supp hWa_par
     refine ⟨mL m n (evalB B v), (hker _).mpr ⟨v, rfl⟩, ?_⟩
     have hid := hweight_id a v
     have hzle : (zeroCells.filter (fun p => a p ≠ 0)).card ≤ zeroCells.card := Finset.card_filter_le _ _
     zify at hzero_card hzle ⊢
     linarith
   obtain ⟨w0, _, hw0⟩ := hstep 0
   have hle_total : k ^ 2 * u + D ≤ 2 * n ^ 2 := by omega
   rcases heven with ⟨E, hE⟩
   have hwc : worstCost n ≤ n ^ 2 - E := by
     apply worstCost_le
     intro a
     obtain ⟨w, hw, hle⟩ := hstep a
     exact ⟨w, hw, by omega⟩
   omega
 have hlower : 2 * n ^ 2 ≤ 2 * worstCost n + k ^ 2 * u + D := by
   have ha0_ex : ∃ a0 : Cell m -> ZMod 2,
       ∀ x : Fin d -> ZMod 2, x ≠ 0 →
         ∑ c ∈ Finset.univ.filter (fun c : Cell m => colVec B c = x), zS (a0 c) = W0 x := by
     have hfib : ∀ x : Fin d -> ZMod 2, ∃ f : Cell m -> ZMod 2,
         x ≠ 0 -> ∑ c ∈ Finset.univ.filter (fun c : Cell m => colVec B c = x), zS (f c) = W0 x := by
       intro x
       by_cases hx : x = 0
       . exact ⟨0, fun h => absurd hx h⟩
       . obtain ⟨f, hf⟩ := exists_sign_assign_of_card
           (Finset.univ.filter (fun c : Cell m => colVec B c = x)) (W0 x) (hW0_bound x hx) (hW0_par x hx)
         exact ⟨f, fun _ => hf⟩
     choose F hF using hfib
     refine ⟨fun c => F (colVec B c) c, ?_⟩
     intro x hx
     rw [<- hF x hx]
     apply Finset.sum_congr rfl
     intro c hc
     dsimp only
     rw [(Finset.mem_filter.mp hc).2]
   obtain ⟨a0, ha0⟩ := ha0_ex
   let half : ℕ := (k * k - 1) / 2
   have hkk_odd : Odd (k * k) := hk.mul hk
   have h2half : 2 * half + 1 = k * k := by
     rcases hkk_odd with ⟨r, hr⟩; omega
   let tileSignVal : Fin k × Fin k -> ZMod 2 := fun t =>
     if t.1.val * k + t.2.val = 0 then 0
     else if t.1.val * k + t.2.val ≤ half then 0
     else 1
   let a : Cell n -> ZMod 2 := fun p =>
     match m1D m p.1.val, m1D m p.2.val with
     | some c1, some c2 =>
       if colVec B (c1, c2) = 0 then 1
       else
         let qi := p.1.val / (m + 1)
         let qj := p.2.val / (m + 1)
         if qi * k + qj = 0 then a0 (c1, c2)
         else if qi * k + qj ≤ half then 0
         else 1
     | _, _ => 1
   have ha_zero : ∀ p ∈ zeroCells, a p = 1 := by
     intro ⟨i, j⟩ hp
     simp only [a]
     cases hi : m1D m i.val with
     | none => rfl
     | some c1 =>
       cases hj : m1D m j.val with
       | none => rfl
       | some c2 =>
         have hnot : (c1, c2) ∉ Um := by
           intro hmem
           obtain ⟨qi, hqi⟩ := exists_tileCoord_of_mirror1D_some hn i c1 hi
           obtain ⟨qj, hqj⟩ := exists_tileCoord_of_mirror1D_some hn j c2 hj
           have hact : (i, j) ∈ activeCells := by
             refine Finset.mem_image.mpr ⟨((qi, qj), (c1, c2)), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩, ?_⟩
             exact Prod.ext hqi hqj
           exact (Finset.mem_sdiff.mp hp).2 hact
         have hcol0 : colVec B (c1, c2) = 0 := by
           simp only [Um, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
           exact hnot
         simp [hcol0]
   have ha_zero_card : (zeroCells.filter (fun p => a p ≠ 0)).card = zeroCells.card := by
     rw [Finset.filter_eq_self.mpr]
     intro p hp; rw [ha_zero p hp]; decide
   have ha_tile : ∀ (t : Fin k × Fin k) (c : Cell m), colVec B c ≠ 0 →
       a (tC m k n hn t c) =
         if t.1.val * k + t.2.val = 0 then a0 c
         else if t.1.val * k + t.2.val ≤ half then 0
         else 1 := by
     intro ⟨qi, qj⟩ ⟨c1, c2⟩ hc
     simp only [a, tC, mirror1D_tileCoord, tileCoord_div, hc, ite_false]
   have htile_sum : ∀ c : Cell m, colVec B c ≠ 0 →
       ∑ t : Fin k × Fin k, zS (a (tC m k n hn t c)) = zS (a0 c) := by
     intro c hc
     have heq : ∀ t : Fin k × Fin k,
         zS (a (tC m k n hn t c)) =
           if t.1.val * k + t.2.val = 0 then zS (a0 c)
           else if t.1.val * k + t.2.val ≤ half then 1
           else -1 := by
       intro t
       rw [ha_tile t c hc]
       split_ifs <;> rfl
     simp_rw [heq]
     let e : Fin k × Fin k ≃ Fin (k * k) :=
       { toFun := fun t => ⟨t.1.val * k + t.2.val, by
           have h1 : (t.1.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k t.1.isLt
           nlinarith [t.2.isLt]⟩
         invFun := fun idx => (⟨idx.val / k, (Nat.div_lt_iff_lt_mul hk_pos).mpr idx.isLt⟩,
                               ⟨idx.val % k, Nat.mod_lt idx.val hk_pos⟩)
         left_inv := fun ⟨a, b⟩ => by
           apply Prod.ext <;> apply Fin.ext <;> dsimp only
           . rw [mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt b.isLt, add_zero]
           . rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
         right_inv := fun idx => by
           apply Fin.ext; dsimp only
           rw [mul_comm]; exact Nat.div_add_mod idx.val k }
     have hreidx : ∑ t : Fin k × Fin k,
         (if t.1.val * k + t.2.val = 0 then zS (a0 c)
          else if t.1.val * k + t.2.val ≤ half then (1 : ℤ) else -1) =
         ∑ idx : Fin (k * k),
         (if idx.val = 0 then zS (a0 c)
          else if idx.val ≤ half then (1 : ℤ) else -1) :=
       Fintype.sum_equiv e _ _ (fun _ => rfl)
     rw [hreidx]
     have h0 : (⟨0, by nlinarith⟩ : Fin (k * k)) ∈ (Finset.univ : Finset (Fin (k * k))) := Finset.mem_univ _
     rw [<- Finset.add_sum_erase _ _ h0]
     simp only [ite_true]
     have hrest : ∑ idx ∈ Finset.univ.erase (⟨0, by nlinarith⟩ : Fin (k * k)),
         (if idx.val = 0 then zS (a0 c)
          else if idx.val ≤ half then (1 : ℤ) else -1) = 0 := by
       have hpos : ∀ idx ∈ Finset.univ.erase (⟨0, by nlinarith⟩ : Fin (k * k)),
           (if idx.val = 0 then zS (a0 c) else if idx.val ≤ half then (1 : ℤ) else -1) =
           if idx.val ≤ half then (1 : ℤ) else -1 := by
         intro idx hidx
         have hne : idx.val ≠ 0 := fun h => (Finset.mem_erase.mp hidx).1 (Fin.ext h)
         rw [if_neg hne]
       rw [Finset.sum_congr rfl hpos, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
           nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one]
       let S1 := (Finset.univ.erase (⟨0, by nlinarith⟩ : Fin (k * k))).filter (fun idx => idx.val ≤ half)
       let S2 := (Finset.univ.erase (⟨0, by nlinarith⟩ : Fin (k * k))).filter (fun idx => ¬ idx.val ≤ half)
       have hcard_S1 : S1.card = half := by
         have hbij : S1 = (Finset.Icc 1 half).attach.image (fun x => ⟨x.1, by
             have hx := Finset.mem_Icc.mp x.2; omega⟩) := by
           ext idx
           simp only [S1, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
             Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
           constructor
           . rintro ⟨hne, hle⟩
             have hne' : idx.val ≠ 0 := fun h => hne (Fin.ext h)
             exact ⟨idx.val, ⟨by omega, hle⟩, Fin.ext rfl⟩
           . rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
             exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hx2⟩
         rw [hbij, Finset.card_image_of_injective]
         . simp
         . intro x y h; exact Subtype.ext (congrArg Fin.val h)
       have hcard_tot : S1.card + S2.card = k * k - 1 := by
         have h1 := Finset.card_filter_add_card_filter_not
           (s := Finset.univ.erase (⟨0, by nlinarith⟩ : Fin (k * k))) (p := fun idx => idx.val ≤ half)
         rw [Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin] at h1
         exact h1
       have hcard_eq : S1.card = S2.card := by omega
       change (S1.card : ℤ) + -(S2.card : ℤ) = 0
       rw [hcard_eq]; ring
     rw [hrest, add_zero]
   rcases heven with ⟨E, hE⟩
   by_cases hbig : 2 * n ^ 2 ≤ k ^ 2 * u + D
   . omega
   . have hEn : E ≤ n ^ 2 := by omega
     have hwc : n ^ 2 - E ≤ worstCost n := by
       apply le_worstCost n (n ^ 2 - E) a
       intro w hw
       obtain ⟨v, rfl⟩ := (hker w).mp hw
       have hid := hweight_id a v
       rw [ha_zero_card] at hid
       have hWa_eq : ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
           (∑ c ∈ Finset.univ.filter (fun c : Cell m => colVec B c = x),
             ∑ t : Fin k × Fin k, zS (a (tC m k n hn t c))) * chi v x =
           ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2), W0 x * chi v x := by
         apply Finset.sum_congr rfl
         intro x hx
         have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
         congr 1
         rw [<- ha0 x hx0]
         apply Finset.sum_congr rfl
         intro c hc
         exact htile_sum c ((Finset.mem_filter.mp hc).2 ▸ hx0)
       rw [hWa_eq] at hid
       have hmax := hW0_max v
       zify [hEn] at hzero_card hE ⊢
       linarith
     omega
 omega
lemma zmod2_cases (x : ZMod 2) : x = 0 \/ x = 1 := by
 fin_cases x
 . exact Or.inl rfl
 . exact Or.inr rfl
lemma strictNat_eq {α : Type} (x : Nat) (f : Nat -> α) : sN x f = f x := by
 cases x <;> rfl
lemma listAllIdx_iff (n : Nat) (p : Nat -> Bool) :
   lAI n p = true ↔ ∀ i < n, p i = true := by
 induction n with
 | zero => simp [lAI]
 | succ n ih =>
   simp only [lAI, Bool.and_eq_true, ih]
   constructor
   . rintro ⟨hp, hall⟩ i hi
     by_cases hin : i = n
     . subst hin; exact hp
     . exact hall i (by omega)
   . intro hall
     exact ⟨hall n (by omega), fun i hi => hall i (by omega)⟩
lemma listAnyIdx_iff (n : Nat) (p : Nat -> Bool) :
   lAny n p = true ↔ ∃ i < n, p i = true := by
 induction n with
 | zero => simp [lAny]
 | succ n ih =>
   simp only [lAny, Bool.or_eq_true, ih]
   constructor
   . rintro (hp | ⟨i, hi, hp⟩)
     . exact ⟨n, by omega, hp⟩
     . exact ⟨i, by omega, hp⟩
   . rintro ⟨i, hi, hp⟩
     by_cases hin : i = n
     . subst hin; exact Or.inl hp
     . exact Or.inr ⟨i, by omega, hp⟩
lemma maskOfVecAux_lt : ∀ (d : Nat) (v : Fin d -> ZMod 2), mVA d v < 2 ^ d
 | 0, _ => by simp [mVA]
 | d + 1, v => by
   simp only [mVA, pow_succ]
   have ih := maskOfVecAux_lt d (fun r => v r.castSucc)
   split_ifs <;> omega
lemma maskOfVecAux_testBit : ∀ (d : Nat) (v : Fin d -> ZMod 2) (r : Nat),
   (mVA d v).testBit r = if h : r < d then v ⟨r, h⟩ != 0 else false
 | 0, _, r => by simp [mVA]
 | d + 1, v, r => by
   simp only [mVA]
   have hlt := maskOfVecAux_lt d (fun s => v s.castSucc)
   have hadd : ∀ (a : Nat) (flag : Bool), a < 2 ^ d →
       (a + if flag then 2 ^ d else 0).testBit r =
       if r = d then flag else a.testBit r := by
     intro a flag ha
     cases flag with
     | false =>
       simp only [Bool.false_eq_true, ite_false, add_zero]
       by_cases hrd : r = d
       . subst hrd; rw [if_pos rfl]; exact Nat.testBit_lt_two_pow ha
       . rw [if_neg hrd]
     | true =>
       simp only [ite_true]
       have hdisj : a + 2 ^ d = a ||| 2 ^ d := by
         rw [Nat.add_comm, Nat.or_comm]
         simpa using Nat.two_pow_add_eq_or_of_lt ha 1
       rw [hdisj, Nat.testBit_or, Nat.testBit_two_pow]
       by_cases hrd : r = d
       . subst hrd; simp
       . have : d ≠ r := Ne.symm hrd
         simp [hrd, this]
   by_cases hv : v (Fin.last d) = 0
   . rw [if_pos hv]
     have h0 := hadd (mVA d (fun s => v s.castSucc)) false hlt
     simp only [Bool.false_eq_true, ite_false] at h0
     rw [h0]
     by_cases hrd : r = d
     . subst hrd
       have hlt' : r < r + 1 := Nat.lt_succ_self r
       rw [if_pos rfl, dif_pos hlt']
       have hlast : (⟨r, hlt'⟩ : Fin (r + 1)) = Fin.last r := rfl
       rw [hlast, hv]; rfl
     . rw [if_neg hrd, maskOfVecAux_testBit]
       by_cases hr : r < d
       . have hr' : r < d + 1 := by omega
         rw [dif_pos hr, dif_pos hr']; rfl
       . have hr' : ¬ r < d + 1 := by omega
         rw [dif_neg hr, dif_neg hr']
   . rw [if_neg hv]
     have h1 := hadd (mVA d (fun s => v s.castSucc)) true hlt
     simp only [ite_true] at h1
     rw [h1]
     by_cases hrd : r = d
     . subst hrd
       have hlt' : r < r + 1 := Nat.lt_succ_self r
       rw [if_pos rfl, dif_pos hlt']
       have hlast : (⟨r, hlt'⟩ : Fin (r + 1)) = Fin.last r := rfl
       rw [hlast]
       rcases zmod2_cases (v (Fin.last r)) with h0 | h1'
       . exact absurd h0 hv
       . rw [h1']; rfl
     . rw [if_neg hrd, maskOfVecAux_testBit]
       by_cases hr : r < d
       . have hr' : r < d + 1 := by omega
         rw [dif_pos hr, dif_pos hr']; rfl
       . have hr' : ¬ r < d + 1 := by omega
         rw [dif_neg hr, dif_neg hr']
lemma zmod2_eq_ite (x : ZMod 2) : x = if x != 0 then 1 else 0 := by
 fin_cases x <;> rfl
noncomputable def vME (d : Nat) : (Fin d -> ZMod 2) ≃ Fin (2 ^ d) where
 toFun v := ⟨mVA d v, maskOfVecAux_lt d v⟩
 invFun m := vOM m
 left_inv v := by
   ext r
   simp only [vOM, maskOfVecAux_testBit, r.isLt, dite_true]
   exact (zmod2_eq_ite (v r)).symm
 right_inv m := by
   apply Fin.ext
   apply Nat.eq_of_testBit_eq
   intro r
   rw [maskOfVecAux_testBit]
   by_cases hr : r < d
   . simp only [hr, dite_true, vOM]
     cases m.val.testBit r <;> rfl
   . simp only [hr, dite_false]
     have hge : 2 ^ d ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
     exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le m.isLt hge)).symm
lemma vecMaskEquiv_zero (d : Nat) : (vME d 0).val = 0 := by
 apply Nat.eq_of_testBit_eq
 intro r
 change (mVA d 0).testBit r = (0 : Nat).testBit r
 rw [maskOfVecAux_testBit]
 by_cases hr : r < d <;> simp [hr]
lemma bitDotAux_eq_sum : ∀ (k : Nat) (v x : Nat),
   (if bitDotAux k v x then (1 : ZMod 2) else 0) =
     ∑ r : Fin k, (if v.testBit r.val then (1 : ZMod 2) else 0) *
                  (if x.testBit r.val then (1 : ZMod 2) else 0)
 | 0, _, _ => by simp [bitDotAux]
 | k + 1, v, x => by
   rw [Fin.sum_univ_castSucc]
   simp only [Fin.val_castSucc, Fin.val_last]
   rw [<- bitDotAux_eq_sum k v x]
   simp only [bitDotAux]
   by_cases h1 : bitDotAux k v x = true <;>
     by_cases h2 : v.testBit k = true <;>
     by_cases h3 : x.testBit k = true <;>
     . simp [h1, h2, h3]; try decide
lemma bitChi_eq_chi {d : Nat} (v x : Fin (2 ^ d)) :
   bC d v.val x.val =
     (if (∑ r : Fin d, vOM v r * vOM x r) = 0 then (1 : ℤ) else -1) := by
 have h := bitDotAux_eq_sum d v.val x.val
 simp only [bC, bD, vOM, <- h]
 by_cases hb : bitDotAux d v.val x.val = true <;> simp [hb]
lemma colMaskOfBitsAux_eq (m : Nat) : ∀ (d : Nat) (bits : Fin d -> Nat) (i j : Fin m),
   cmBA m d bits i.val j.val =
     mVA d (fun r => bOB m d bits r (i, j))
 | 0, _, _, _ => rfl
 | d + 1, bits, i, j => by
   simp only [cmBA, mVA, bOB]
   rw [colMaskOfBitsAux_eq m d (fun r => bits r.castSucc) i j]
   congr 1
   by_cases h : (bits (Fin.last d)).testBit (i.val * m + j.val) = true
   . simp [h]
   . simp [h]
lemma zmod2_bool_xor_five (a b c d e : Bool) :
   ((if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
    (if d then 1 else 0) + (if e then 1 else 0) = 0) ↔
   !(xor (xor (xor (xor a b) c) d) e) = true := by
 cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
lemma checkKerRow_sound (m b i : Nat) : ∀ (k : Nat),
   checkKerRow m b i k = true -> ∀ j < k, checkKerCell m b i j = true
 | 0, _, _, hj => by omega
 | k + 1, h, j, hj => by
   simp only [checkKerRow, Bool.and_eq_true] at h
   by_cases hjk : j = k
   . subst hjk; exact h.1
   . exact checkKerRow_sound m b i k h.2 j (by omega)
lemma checkKerRows_sound (m b : Nat) : ∀ (k : Nat),
   checkKerRows m b k = true -> ∀ i < k, ∀ j < m, checkKerCell m b i j = true
 | 0, _, _, hi, _, _ => by omega
 | k + 1, h, i, hi, j, hj => by
   simp only [checkKerRows, Bool.and_eq_true] at h
   by_cases hik : i = k
   . subst hik; exact checkKerRow_sound m b i m h.1 j hj
   . exact checkKerRows_sound m b k h.2 i (by omega) j hj
lemma add_shiftLeft_10_lane (h y x : Nat)
   (hy_no_carry : ((h >>> (10 * y)) &&& 1023) + 1 < 1024) :
   (((h + (1 <<< (10 * y))) >>> (10 * x)) &&& 1023) =
     ((h >>> (10 * x)) &&& 1023) + if y = x then 1 else 0 := by
 have h1 : 1 <<< (10 * y) = 2 ^ (10 * y) := by rw [Nat.shiftLeft_eq, one_mul]
 rw [h1]
 have hlane : ∀ n k, (n >>> k) &&& 1023 = (n / 2 ^ k) % 1024 := by
   intro n k
   rw [Nat.shiftRight_eq_div_pow, show (1023 : Nat) = 2 ^ 10 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
 rw [hlane, hlane]
 rw [hlane] at hy_no_carry
 by_cases hxy : y = x
 . subst hxy
   simp only [ite_true]
   rw [Nat.add_div_right _ (Nat.two_pow_pos (10 * y))]
   have hmod_lt : (h / 2 ^ (10 * y)) % 1024 + 1 < 1024 := hy_no_carry
   have hdiv_mod := Nat.div_add_mod (h / 2 ^ (10 * y)) 1024
   have heq : h / 2 ^ (10 * y) + 1 = 1024 * (h / 2 ^ (10 * y) / 1024) + ((h / 2 ^ (10 * y)) % 1024 + 1) := by omega
   rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
 . simp only [hxy, ite_false, add_zero]
   rcases lt_or_gt_of_ne hxy with hlt | hgt
   . have hle : 10 * y + 10 ≤ 10 * x := by omega
     have hstep : (h + 2 ^ (10 * y)) / 2 ^ (10 * y + 10) = h / 2 ^ (10 * y + 10) := by
       rw [pow_add, <- Nat.div_div_eq_div_mul, <- Nat.div_div_eq_div_mul,
           Nat.add_div_right _ (Nat.two_pow_pos (10 * y))]
       have hdm := Nat.div_add_mod (h / 2 ^ (10 * y)) 1024
       have heq : h / 2 ^ (10 * y) + 1 = ((h / 2 ^ (10 * y)) % 1024 + 1) + 1024 * (h / 2 ^ (10 * y) / 1024) := by omega
       rw [show (2 : Nat) ^ 10 = 1024 by rfl, heq,
           Nat.add_mul_div_left _ _ (by decide : 0 < 1024), Nat.div_eq_of_lt hy_no_carry, zero_add]
     have hxsplit : 2 ^ (10 * x) = 2 ^ (10 * y + 10) * 2 ^ (10 * x - (10 * y + 10)) := by
       rw [<- pow_add, Nat.add_sub_cancel' hle]
     rw [hxsplit, <- Nat.div_div_eq_div_mul, <- Nat.div_div_eq_div_mul, hstep]
   . have hle : 10 * x + 10 ≤ 10 * y := by omega
     have hysplit : 2 ^ (10 * y) = 2 ^ (10 * x) * (1024 * 2 ^ (10 * y - (10 * x + 10))) := by
       rw [show (1024 : Nat) = 2 ^ 10 by rfl, <- pow_add, <- pow_add]
       congr 1; omega
     rw [hysplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (10 * x)), Nat.add_mul_mod_self_left]
lemma packHist_lane (m : Nat) (f : Nat -> Nat -> Nat) (hm : m * m < 1024) (x : Nat) :
   hG (pH m f) x =
     (Finset.univ.filter (fun c : Cell m => f c.1.val c.2.val = x)).card := by
 have hrow : ∀ (i k : Nat) (hacc : Nat),
     (∀ x, hG hacc x + k < 1024) →
     ∀ x, hG (hacc + packHistRow f i k) x =
          hG hacc x + ((Finset.range k).filter (fun j => f i j = x)).card := by
   intro i k
   induction k with
   | zero => intro hacc _ x; simp [packHistRow]
   | succ k ih =>
     intro hacc hlt x
     simp only [packHistRow, <- add_assoc]
     have hlt' : ∀ y, hG hacc y + k < 1024 := fun y => by have := hlt y; omega
     have hmid := ih hacc hlt'
     have hnc : hG (hacc + packHistRow f i k) (f i k) + 1 < 1024 := by
       rw [hmid (f i k)]
       have hle : ((Finset.range k).filter (fun j => f i j = f i k)).card ≤ k :=
         le_trans (Finset.card_filter_le _ _) (by simp)
       have := hlt (f i k); omega
     have hstep : hG (hacc + packHistRow f i k + (1 <<< (10 * f i k))) x =
         hG (hacc + packHistRow f i k) x + if f i k = x then 1 else 0 :=
       add_shiftLeft_10_lane (hacc + packHistRow f i k) (f i k) x hnc
     rw [hstep, hmid x, Finset.range_add_one, Finset.filter_insert]
     by_cases hfx : f i k = x
     . have hnot : k ∉ (Finset.range k).filter (fun j => f i j = x) := by
         simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and, not_false_eq_true]
       rw [if_pos hfx, if_pos hfx, Finset.card_insert_of_notMem hnot]
       omega
     . rw [if_neg hfx, if_neg hfx, add_zero]
 have hrows : ∀ (r : Nat), r ≤ m →
     ∀ x, hG (packHistRows f m r) x =
          ((Finset.range r ×ˢ Finset.range m).filter (fun p => f p.1 p.2 = x)).card := by
   intro r
   induction r with
   | zero => intro _ x; simp [packHistRows, hG]
   | succ r ih =>
     intro hrm x
     simp only [packHistRows]
     have hlt : ∀ y, hG (packHistRows f m r) y + m < 1024 := by
       intro y
       rw [ih (by omega) y]
       have hle : ((Finset.range r ×ˢ Finset.range m).filter (fun p => f p.1 p.2 = y)).card ≤ r * m := by
         refine le_trans (Finset.card_filter_le _ _) ?_
         simp [Finset.card_product]
       have hmul : (r + 1) * m ≤ m * m := Nat.mul_le_mul_right m hrm
       nlinarith
     rw [hrow r m (packHistRows f m r) hlt x, ih (by omega) x]
     have hsplit : (Finset.range (r + 1) ×ˢ Finset.range m) =
         (Finset.range r ×ˢ Finset.range m) ∪ (Finset.range m).image (fun j => (r, j)) := by
       ext ⟨a, b⟩
       simp only [Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_image]
       constructor
       . rintro ⟨ha, hb⟩
         by_cases har : a = r
         . right; exact ⟨b, hb, Prod.ext har.symm rfl⟩
         . left; exact ⟨by omega, hb⟩
       . rintro (⟨ha, hb⟩ | ⟨j, hj, h⟩)
         . exact ⟨by omega, hb⟩
         . have h1 := Prod.mk.inj h
           exact ⟨by omega, by omega⟩
     have hdisj : Disjoint ((Finset.range r ×ˢ Finset.range m).filter (fun p => f p.1 p.2 = x))
         (((Finset.range m).image (fun j => (r, j))).filter (fun p => f p.1 p.2 = x)) := by
       rw [Finset.disjoint_left]
       intro p hp1 hp2
       have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
       have h2 := Finset.mem_image.mp (Finset.mem_filter.mp hp2).1
       rcases h2 with ⟨j, _, hj⟩
       rw [<- hj] at h1; simp at h1
     rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
     congr 1
     have himg : (((Finset.range m).image (fun j => (r, j))).filter (fun p => f p.1 p.2 = x)) =
         ((Finset.range m).filter (fun j => f r j = x)).image (fun j => (r, j)) := by
       ext ⟨a, b⟩
       simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
       constructor
       . rintro ⟨⟨j, hj, h⟩, hfx⟩
         rcases Prod.mk.inj h with ⟨rfl, rfl⟩
         exact ⟨j, ⟨hj, hfx⟩, rfl⟩
       . rintro ⟨j, ⟨hj, hfx⟩, h⟩
         rcases Prod.mk.inj h with ⟨rfl, rfl⟩
         exact ⟨⟨j, hj, rfl⟩, hfx⟩
     rw [himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
 rw [pH, hrows m le_rfl x]
 let e : Cell m -> Nat × Nat := fun c => (c.1.val, c.2.val)
 have he_inj : Function.Injective e := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h =>
   Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
 have heq : (Finset.range m ×ˢ Finset.range m).filter (fun p => f p.1 p.2 = x) =
     (Finset.univ.filter (fun c : Cell m => f c.1.val c.2.val = x)).image e := by
   ext ⟨a, b⟩
   simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
     Finset.mem_univ, true_and, e]
   constructor
   . rintro ⟨⟨ha, hb⟩, hfx⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hfx, rfl⟩
   . rintro ⟨⟨a', b'⟩, hfx, h⟩
     rcases Prod.mk.inj h with ⟨rfl, rfl⟩
     exact ⟨⟨a'.isLt, b'.isLt⟩, hfx⟩
 rw [heq, Finset.card_image_of_injective _ he_inj]
lemma sum_chi_eq_zero {d : Nat} {x : Fin d -> ZMod 2} (hx : x ≠ 0) :
   ∑ v : Fin d -> ZMod 2, (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) = 0 := by
 have hex : ∃ r0 : Fin d, x r0 ≠ 0 := by
   by_contra hall; apply hx; ext r; by_contra hne; exact hall ⟨r, hne⟩
 obtain ⟨r0, hr0⟩ := hex
 have hr0_one : x r0 = 1 := by
   rcases zmod2_cases (x r0) with h | h
   . exact absurd h hr0
   . exact h
 have hadd_self : ∀ z : ZMod 2, z + z = 0 := fun z => by
   rcases zmod2_cases z with rfl | rfl <;> decide
 let e_r0 : Fin d -> ZMod 2 := Pi.single r0 (1 : ZMod 2)
 let flip : (Fin d -> ZMod 2) ≃ (Fin d -> ZMod 2) :=
   { toFun := fun v => v + e_r0
     invFun := fun v => v + e_r0
     left_inv := fun v => by
       ext r; simp only [Pi.add_apply]
       calc v r + e_r0 r + e_r0 r = v r + (e_r0 r + e_r0 r) := by ring
         _ = v r := by rw [hadd_self, add_zero]
     right_inv := fun v => by
       ext r; simp only [Pi.add_apply]
       calc v r + e_r0 r + e_r0 r = v r + (e_r0 r + e_r0 r) := by ring
         _ = v r := by rw [hadd_self, add_zero] }
 have hneg : ∀ v : Fin d -> ZMod 2,
     (if (∑ r : Fin d, (flip v) r * x r) = 0 then (1 : ℤ) else -1) =
     -(if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) := by
   intro v
   have hdot : (∑ r : Fin d, (flip v) r * x r) = (∑ r : Fin d, v r * x r) + 1 := by
     simp only [flip, Equiv.coe_fn_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib]
     congr 1
     rw [Finset.sum_eq_single r0]
     . simp [e_r0, hr0_one]
     . intro r _ hne; simp [e_r0, Pi.single_eq_of_ne hne]
     . intro h; exact absurd (Finset.mem_univ r0) h
   rw [hdot]
   rcases zmod2_cases (∑ r : Fin d, v r * x r) with h | h <;> rw [h] <;> decide
 set S := ∑ v : Fin d -> ZMod 2, (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1)
 have hS : S = -S := by
   calc S = ∑ v : Fin d -> ZMod 2, (if (∑ r : Fin d, (flip v) r * x r) = 0 then (1 : ℤ) else -1) :=
         (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
     _ = ∑ v : Fin d -> ZMod 2, -(if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) :=
         Finset.sum_congr rfl (fun v _ => hneg v)
     _ = -S := by rw [Finset.sum_neg_distrib]
 omega
lemma sum_S_eq_zero {d : Nat} (W : (Fin d -> ZMod 2) -> ℤ) :
   ∑ v : Fin d -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
       W x * (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) = 0 := by
 rw [Finset.sum_comm]
 apply Finset.sum_eq_zero
 intro x hx
 rw [<- Finset.mul_sum, sum_chi_eq_zero (Finset.mem_erase.mp hx).1, mul_zero]
lemma defect_zero {d : Nat} (W : (Fin d -> ZMod 2) -> ℤ) :
   ∃ v : Fin d -> ZMod 2,
     (0 : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
       W x * (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) := by
 by_contra hall
 have hneg : ∀ v : Fin d -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
       W x * (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) < 0 := by
   intro v; by_contra h; exact hall ⟨v, le_of_not_gt h⟩
 have hsum : ∑ v : Fin d -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
       W x * (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) < 0 :=
   Finset.sum_neg (fun v _ => hneg v) (Finset.univ_nonempty)
 rw [sum_S_eq_zero] at hsum
 omega
lemma chi_mul_chi {d : Nat} (v x y : Fin d -> ZMod 2) :
   (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) *
   (if (∑ r : Fin d, v r * y r) = 0 then (1 : ℤ) else -1) =
   (if (∑ r : Fin d, v r * (x + y) r) = 0 then (1 : ℤ) else -1) := by
 have hdot : (∑ r : Fin d, v r * (x + y) r) = (∑ r : Fin d, v r * x r) + (∑ r : Fin d, v r * y r) := by
   simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
 rw [hdot]
 rcases zmod2_cases (∑ r : Fin d, v r * x r) with h1 | h1 <;>
   rcases zmod2_cases (∑ r : Fin d, v r * y r) with h2 | h2 <;>
   rw [h1, h2] <;> decide
lemma defect_two_of_odd {d : Nat} (W : (Fin d -> ZMod 2) -> ℤ)
   (heven_sum : Even (∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2), W x))
   (hodd_ex : ∃ x0 : Fin d -> ZMod 2, x0 ≠ 0 /\ Odd (W x0)) :
   ∃ v : Fin d -> ZMod 2,
     (2 : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
       W x * (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) := by
 let S : (Fin d -> ZMod 2) -> ℤ := fun v =>
   ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2),
     W x * (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1)
 have hS_even : ∀ v, Even (S v) := by
   intro v
   have hdiff : Even (S v - ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2), W x) := by
     simp only [S, <- Finset.sum_sub_distrib]
     apply Finset.even_sum; intro x _
     by_cases h0 : (∑ r : Fin d, v r * x r) = 0
     . simp [h0]
     . simp only [h0, ite_false, mul_neg_one]
       exact ⟨-W x, by ring⟩
   rcases heven_sum with ⟨a, ha⟩
   rcases hdiff with ⟨b, hb⟩
   exact ⟨a + b, by omega⟩
 by_contra hall
 have hle0 : ∀ v, S v ≤ 0 := by
   intro v
   have hlt2 : S v < 2 := lt_of_not_ge (fun h => hall ⟨v, h⟩)
   rcases hS_even v with ⟨k, hk⟩
   omega
 have hzero : ∀ v, S v = 0 := by
   intro v
   by_contra hne
   have hlt0 : S v < 0 := lt_of_le_of_ne (hle0 v) hne
   have hsum_neg : ∑ u : Fin d -> ZMod 2, S u < 0 := by
     rw [<- Finset.add_sum_erase _ _ (Finset.mem_univ v)]
     have hrest : ∑ u ∈ Finset.univ.erase v, S u ≤ 0 :=
       Finset.sum_nonpos (fun u _ => hle0 u)
     omega
   have := sum_S_eq_zero W
   change ∑ u : Fin d -> ZMod 2, S u = 0 at this
   omega
 obtain ⟨x0, hx0_ne, hx0_odd⟩ := hodd_ex
 have hinv : ∑ v : Fin d -> ZMod 2,
     S v * (if (∑ r : Fin d, v r * x0 r) = 0 then (1 : ℤ) else -1) =
     ((2 ^ d : Nat) : ℤ) * W x0 := by
   simp only [S, Finset.sum_mul]
   rw [Finset.sum_comm]
   rw [Finset.sum_eq_single x0]
   . have hterm : ∀ v : Fin d -> ZMod 2,
         W x0 * (if (∑ r : Fin d, v r * x0 r) = 0 then (1 : ℤ) else -1) *
         (if (∑ r : Fin d, v r * x0 r) = 0 then (1 : ℤ) else -1) = W x0 := by
       intro v; rw [mul_assoc, chi_mul_chi]
       have hz : x0 + x0 = 0 := by
         ext r; rcases zmod2_cases (x0 r) with h | h <;> simp [h]; decide
       rw [hz]; simp
     rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_const, nsmul_eq_mul,
         Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
   . intro x hx hne
     have hterm : ∀ v : Fin d -> ZMod 2,
         W x * (if (∑ r : Fin d, v r * x r) = 0 then (1 : ℤ) else -1) *
         (if (∑ r : Fin d, v r * x0 r) = 0 then (1 : ℤ) else -1) =
         W x * (if (∑ r : Fin d, v r * (x + x0) r) = 0 then (1 : ℤ) else -1) := by
       intro v; rw [mul_assoc, chi_mul_chi]
     rw [Finset.sum_congr rfl (fun v _ => hterm v), <- Finset.mul_sum]
     have hxx0 : x + x0 ≠ 0 := by
       intro hz; apply hne; ext r
       have := congrFun hz r; simp only [Pi.add_apply, Pi.zero_apply] at this
       rcases zmod2_cases (x r) with h1 | h1 <;> rcases zmod2_cases (x0 r) with h2 | h2 <;>
         simp_all
     rw [sum_chi_eq_zero hxx0, mul_zero]
   . intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hx0_ne, Finset.mem_univ x0⟩) hmem
 have hlhs0 : ∑ v : Fin d -> ZMod 2,
     S v * (if (∑ r : Fin d, v r * x0 r) = 0 then (1 : ℤ) else -1) = 0 := by
   apply Finset.sum_eq_zero; intro v _; rw [hzero v, zero_mul]
 rw [hlhs0] at hinv
 have hpow : (0 : ℤ) < ((2 ^ d : Nat) : ℤ) := by exact_mod_cast Nat.two_pow_pos d
 have hW0 : W x0 = 0 := by nlinarith
 rcases hx0_odd with ⟨r, hr⟩
 omega
lemma bitDot_xor_left (v1 v2 x : Nat) :
   bD 8 (v1 ^^^ v2) x = xor (bD 8 v1 x) (bD 8 v2 x) := by
 have h : ∀ k, bitDotAux k (v1 ^^^ v2) x = xor (bitDotAux k v1 x) (bitDotAux k v2 x) := by
   intro k
   induction k with
   | zero => rfl
   | succ k ih =>
     simp only [bitDotAux, ih, Nat.testBit_xor]
     cases bitDotAux k v1 x <;> cases bitDotAux k v2 x <;>
       cases v1.testBit k <;> cases v2.testBit k <;> cases x.testBit k <;> rfl
 exact h 8
lemma bitChi_xor_left (v1 v2 x : Nat) :
   bC 8 (v1 ^^^ v2) x = bC 8 v1 x * bC 8 v2 x := by
 simp only [bC, bitDot_xor_left]
 cases bD 8 v1 x <;> cases bD 8 v2 x <;> rfl
lemma xor_lt_256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
 Nat.xor_lt_two_pow (n := 8) ha hb
lemma xorCombAux_lt_256 (vecs : Nat -> Nat) (c : Nat -> Bool) :
   ∀ k, (∀ i < k, vecs i < 256) -> xorCombAux k vecs c < 256
 | 0, _ => by simp [xorCombAux]
 | k + 1, h => by
   simp only [xorCombAux]
   apply xor_lt_256 (xorCombAux_lt_256 vecs c k (fun i hi => h i (by omega)))
   split_ifs
   . exact h k (by omega)
   . decide
lemma bitDot_zero_left (y : Nat) : bD 8 0 y = false := by
 simp [bD, bitDotAux]
lemma bitDot_xorComb_zero (vecs : Nat -> Nat) (c : Nat -> Bool) (y : Nat) :
   ∀ k, (∀ i < k, bD 8 (vecs i) y = false) -> bD 8 (xorCombAux k vecs c) y = false
 | 0, _ => bitDot_zero_left y
 | k + 1, h => by
   simp only [xorCombAux, bitDot_xor_left, bitDot_xorComb_zero vecs c y k (fun i hi => h i (by omega))]
   cases c k
   . simp [bitDot_zero_left]
   . simp [h k (by omega)]
lemma bitDot_xorComb_single (vecs : Nat -> Nat) (c : Nat -> Bool) (y : Nat) (j : Nat) :
   ∀ k, j < k -> (∀ i < k, bD 8 (vecs i) y = decide (i = j)) →
     bD 8 (xorCombAux k vecs c) y = c j
 | 0, hj, _ => by omega
 | k + 1, hj, h => by
   simp only [xorCombAux, bitDot_xor_left]
   by_cases hjk : j = k
   . subst hjk
     have h0 : bD 8 (xorCombAux j vecs c) y = false :=
       bitDot_xorComb_zero vecs c y j (fun i hi => by rw [h i (by omega)]; simp [Nat.ne_of_lt hi])
     rw [h0, Bool.false_xor]
     cases hc : c j
     . simp [bitDot_zero_left]
     . simpa using h j (by omega)
   . have hj' : j < k := by omega
     rw [bitDot_xorComb_single vecs c y j k hj' (fun i hi => h i (by omega))]
     have hk : bD 8 (vecs k) y = false := by
       rw [h k (by omega)]; simp [Ne.symm hjk]
     cases c k
     . simp [bitDot_zero_left]
     . simp [hk]
lemma sum_bitChi_xorComb_zero {m : Nat} (vecs : Nat -> Nat) (y : Nat)
   (t0 : Fin m) (ht0 : bD 8 (vecs t0.val) y = true) :
   ∑ c : Fin m -> Bool,
     bC 8 (xorCombAux m vecs (fun i => if h : i < m then c ⟨i, h⟩ else false)) y = 0 := by
 let flip : (Fin m -> Bool) ≃ (Fin m -> Bool) :=
   { toFun := fun c t => if t = t0 then !(c t) else c t
     invFun := fun c t => if t = t0 then !(c t) else c t
     left_inv := fun c => by ext t; by_cases ht : t = t0 <;> simp [ht]
     right_inv := fun c => by ext t; by_cases ht : t = t0 <;> simp [ht] }
 have hflip_dot : ∀ (k : Nat) (c : Fin m -> Bool),
     bD 8 (xorCombAux k vecs (fun i => if h : i < m then (flip c) ⟨i, h⟩ else false)) y =
       xor (bD 8 (xorCombAux k vecs (fun i => if h : i < m then c ⟨i, h⟩ else false)) y)
           (if t0.val < k then true else false) := by
   intro k c
   induction k with
   | zero => simp [xorCombAux, bitDot_zero_left]
   | succ k ih =>
     simp only [xorCombAux, bitDot_xor_left, ih]
     by_cases hk : k < m
     . simp only [hk, dite_true]
       by_cases hkt : (⟨k, hk⟩ : Fin m) = t0
       . have hval : t0.val = k := (congrArg Fin.val hkt).symm
         have h1 : ¬ t0.val < k := by omega
         have h2 : t0.val < k + 1 := by omega
         simp only [flip, Equiv.coe_fn_mk, hkt, ite_true, h1, h2, ite_false, Bool.xor_false]
         rw [<- hval]
         cases c t0 <;> simp [ht0, bitDot_zero_left]
       . have hne : t0.val ≠ k := fun h => hkt (Fin.ext h.symm)
         have hiff : (t0.val < k + 1) ↔ (t0.val < k) := by omega
         simp only [flip, Equiv.coe_fn_mk, hkt, ite_false, hiff]
         cases bD 8 (xorCombAux k vecs fun i => if h : i < m then c ⟨i, h⟩ else false) y <;>
           cases (if t0.val < k then true else false) <;>
           cases (if c ⟨k, hk⟩ = true then vecs k else 0) <;>
           simp [Bool.xor_comm]
     . have h1 : t0.val < k := by omega
       have h2 : t0.val < k + 1 := by omega
       simp [hk, h1, h2]
 have hneg : ∀ c : Fin m -> Bool,
     bC 8 (xorCombAux m vecs (fun i => if h : i < m then (flip c) ⟨i, h⟩ else false)) y =
     -bC 8 (xorCombAux m vecs (fun i => if h : i < m then c ⟨i, h⟩ else false)) y := by
   intro c
   simp only [bC, hflip_dot m c, t0.isLt, ite_true]
   cases bD 8 (xorCombAux m vecs fun i => if h : i < m then c ⟨i, h⟩ else false) y <;> rfl
 set S := ∑ c : Fin m -> Bool,
     bC 8 (xorCombAux m vecs (fun i => if h : i < m then c ⟨i, h⟩ else false)) y
 have hS : S = -S := by
   calc S = ∑ c : Fin m -> Bool,
         bC 8 (xorCombAux m vecs (fun i => if h : i < m then (flip c) ⟨i, h⟩ else false)) y :=
         (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
     _ = ∑ c : Fin m -> Bool,
         -bC 8 (xorCombAux m vecs (fun i => if h : i < m then c ⟨i, h⟩ else false)) y :=
         Finset.sum_congr rfl (fun c _ => hneg c)
     _ = -S := by rw [Finset.sum_neg_distrib]
 omega
lemma indep_triple_sound (suppMask : Nat) (S U P : List Nat)
   (hok : checkIndepTriple suppMask S U P = true)
   (W : Nat -> ℤ)
   (hsupp : ∀ y < 256, suppMask.testBit y = false -> W y = 0)
   (hS : ∀ v < 256, (∑ y ∈ Finset.range 256, W y * bC 8 v y) ≤ 6) :
   (∑ i : Fin S.length, |W (S.getD i.val 0)|) ≤ 6 := by
 simp only [checkIndepTriple, Bool.and_eq_true, Nat.beq_eq, listAllIdx_iff] at hok
 rcases hok with ⟨⟨⟨hSU_len, hS_ok⟩, hP_ok⟩, hall_y⟩
 let v0 : Nat := xorCombAux S.length (fun i => U.getD i 0) (fun i => decide (W (S.getD i 0) < 0))
 have hv0_lt : v0 < 256 := by
   apply xorCombAux_lt_256
   intro i hi
   have h1 := hS_ok i hi
   simp only [Nat.blt_eq] at h1
   exact h1.1.2
 have hP_lt : ∀ t < P.length, P.getD t 0 < 256 := by
   intro t ht
   have h1 := hP_ok t ht
   simp only [Nat.blt_eq] at h1
   exact h1.1
 let wOf : (Fin P.length -> Bool) -> Nat := fun c =>
   xorCombAux P.length (fun t => P.getD t 0) (fun t => if h : t < P.length then c ⟨t, h⟩ else false)
 have hw_lt : ∀ c, wOf c < 256 := fun c => xorCombAux_lt_256 _ _ P.length hP_lt
 have hsum_le : ∑ c : Fin P.length -> Bool,
     ∑ y ∈ Finset.range 256, W y * bC 8 (v0 ^^^ wOf c) y ≤
     ((2 ^ P.length : Nat) : ℤ) * 6 := by
   have h1 : ∑ c : Fin P.length -> Bool,
       ∑ y ∈ Finset.range 256, W y * bC 8 (v0 ^^^ wOf c) y ≤
       ∑ _c : Fin P.length -> Bool, (6 : ℤ) :=
     Finset.sum_le_sum (fun c _ => hS (v0 ^^^ wOf c) (xor_lt_256 hv0_lt (hw_lt c)))
   simpa [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin] using h1
 have hswap : ∑ c : Fin P.length -> Bool,
     ∑ y ∈ Finset.range 256, W y * bC 8 (v0 ^^^ wOf c) y =
     ∑ y ∈ Finset.range 256, W y * bC 8 v0 y * (∑ c : Fin P.length -> Bool, bC 8 (wOf c) y) := by
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl; intro y _
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl; intro c _
   rw [bitChi_xor_left]; ring
 let Sset : Finset Nat := Finset.univ.image (fun i : Fin S.length => S.getD i.val 0)
 have hS_inj : Function.Injective (fun i : Fin S.length => S.getD i.val 0) := by
   intro i j hij
   have h1 := hS_ok i.val i.isLt
   have h2 := h1.2 j.val j.isLt
   simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h2
   rcases h2.1 with heq | hne
   . exact Fin.ext heq
   . exfalso
     dsimp only at hij
     rw [hij] at hne
     exact Bool.false_ne_true (hne.symm.trans (Nat.beq_eq.mpr rfl))
 have hS_sub : Sset ⊆ Finset.range 256 := by
   intro y hy
   rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
   rw [Finset.mem_range]
   have h1 := hS_ok i.val i.isLt
   simp only [Nat.blt_eq] at h1
   exact h1.1.1.1
 have hout : ∀ y ∈ Finset.range 256, y ∉ Sset →
     W y * bC 8 v0 y * (∑ c : Fin P.length -> Bool, bC 8 (wOf c) y) = 0 := by
   intro y hy hyS
   rw [Finset.mem_range] at hy
   by_cases hsup : suppMask.testBit y = false
   . rw [hsupp y hy hsup, zero_mul, zero_mul]
   . have hsup_t : suppMask.testBit y = true := by cases h : suppMask.testBit y <;> simp_all
     have hy_ok := hall_y y hy
     simp only [Bool.or_eq_true, Bool.not_eq_true', hsup_t, listAnyIdx_iff, Nat.beq_eq] at hy_ok
     rcases hy_ok with (hfalse | ⟨i, hi, heq⟩) | ⟨t, ht, hdot⟩
     . cases hfalse
     . exfalso; exact hyS (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, heq⟩)
     . rw [sum_bitChi_xorComb_zero (fun t => P.getD t 0) y ⟨t, ht⟩ hdot, mul_zero]
 have hsum_eq : ∑ y ∈ Finset.range 256, W y * bC 8 v0 y * (∑ c : Fin P.length -> Bool, bC 8 (wOf c) y) =
     ((2 ^ P.length : Nat) : ℤ) * ∑ i : Fin S.length, |W (S.getD i.val 0)| := by
   rw [<- Finset.sum_subset hS_sub hout, Finset.sum_image (fun _ _ _ _ h => hS_inj h), Finset.mul_sum]
   apply Finset.sum_congr rfl; intro i _
   have hP0 : ∀ c : Fin P.length -> Bool, bC 8 (wOf c) (S.getD i.val 0) = 1 := by
     intro c
     have hdot0 : bD 8 (wOf c) (S.getD i.val 0) = false := by
       apply bitDot_xorComb_zero
       intro t ht
       have h1 := hP_ok t ht
       have h2 := h1.2 i.val i.isLt
       cases hb : bD 8 (P.getD t 0) (S.getD i.val 0) <;> simp_all
     simp only [bC, hdot0, Bool.false_eq_true, ite_false]
   have hPsum : ∑ c : Fin P.length -> Bool, bC 8 (wOf c) (S.getD i.val 0) = ((2 ^ P.length : Nat) : ℤ) := by
     rw [Finset.sum_congr rfl (fun c _ => hP0 c), Finset.sum_const, nsmul_eq_mul, mul_one,
         Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
     simp
   have hv0_dot : bD 8 v0 (S.getD i.val 0) = decide (W (S.getD i.val 0) < 0) := by
     apply bitDot_xorComb_single _ _ _ i.val S.length i.isLt
     intro k hk
     have h1 := hS_ok k hk
     have h2 := (h1.2 i.val i.isLt).2
     rw [beq_iff_eq] at h2
     rw [h2]
     by_cases hki : k = i.val
     . rw [Nat.beq_eq.mpr hki, decide_eq_true hki]
     . have hne : Nat.beq k i.val = false := by
         cases hb : Nat.beq k i.val
         . rfl
         . exact absurd (Nat.beq_eq.mp hb) hki
       rw [hne, decide_eq_false hki]
   have hWabs : W (S.getD i.val 0) * bC 8 v0 (S.getD i.val 0) = |W (S.getD i.val 0)| := by
     simp only [bC, hv0_dot]
     by_cases hlt : W (S.getD i.val 0) < 0
     . rw [decide_eq_true hlt, if_pos rfl, mul_neg_one, abs_of_neg hlt]
     . rw [decide_eq_false hlt, if_neg Bool.false_ne_true, mul_one, abs_of_nonneg (le_of_not_gt hlt)]
   rw [hWabs, hPsum]; ring
 rw [hswap, hsum_eq] at hsum_le
 have hpow : (0 : ℤ) < ((2 ^ P.length : Nat) : ℤ) := by exact_mod_cast Nat.two_pow_pos P.length
 nlinarith
lemma sign_flip_wlog (basis dual : Fin 8 -> Nat)
   (hdual_lt : ∀ i : Fin 8, dual i < 256)
   (hdual : ∀ i j : Fin 8, bD 8 (dual i) (basis j) = decide (i = j))
   (W : Nat -> ℤ)
   (hS : ∀ v < 256, (∑ x ∈ Finset.range 256, W x * bC 8 v x) ≤ 6) :
   ∃ W' : Nat -> ℤ,
     (∀ x, |W' x| = |W x|) ∧
     (∀ x, Even (W' x - W x)) ∧
     (∀ x, W x = 0 -> W' x = 0) ∧
     (∀ i : Fin 8, 0 ≤ W' (basis i)) ∧
     (∀ v < 256, (∑ x ∈ Finset.range 256, W' x * bC 8 v x) ≤ 6) := by
 let w : Nat := xorCombAux 8 (fun i => if h : i < 8 then dual ⟨i, h⟩ else 0)
   (fun i => if h : i < 8 then decide (W (basis ⟨i, h⟩) < 0) else false)
 have hw_lt : w < 256 := by
   apply xorCombAux_lt_256
   intro i hi; simp [hi, hdual_lt ⟨i, hi⟩]
 let W' : Nat -> ℤ := fun x => bC 8 w x * W x
 refine ⟨W', ?_, ?_, ?_, ?_, ?_⟩
 . intro x; simp only [W', bC]
   cases bD 8 w x <;> simp
 . intro x; simp only [W', bC]
   by_cases hb : bD 8 w x = true
   . rw [if_pos hb]; exact ⟨-W x, by ring⟩
   . rw [if_neg hb]; simp
 . intro x hx; simp [W', hx]
 . intro i
   have hdot : bD 8 w (basis i) = decide (W (basis i) < 0) := by
     have h1 := bitDot_xorComb_single (fun k => if h : k < 8 then dual ⟨k, h⟩ else 0)
       (fun k => if h : k < 8 then decide (W (basis ⟨k, h⟩) < 0) else false)
       (basis i) i.val 8 i.isLt (fun k hk => by
         simp only [hk, dite_true, hdual ⟨k, hk⟩ i]
         by_cases hki : k = i.val
         . simp [hki]
         . simp [hki, show (⟨k, hk⟩ : Fin 8) ≠ i from fun h => hki (congrArg Fin.val h)])
     simpa [w, i.isLt] using h1
   simp only [W', bC, hdot]
   by_cases hlt : W (basis i) < 0
   . simp [hlt]; omega
   . simp [hlt]; omega
 . intro v hv
   have heq : ∑ x ∈ Finset.range 256, W' x * bC 8 v x =
       ∑ x ∈ Finset.range 256, W x * bC 8 (v ^^^ w) x := by
     apply Finset.sum_congr rfl; intro x _
     simp only [W', bitChi_xor_left]; ring
   rw [heq]
   exact hS (v ^^^ w) (xor_lt_256 hv hw_lt)
lemma apply_lin_sym_sound (suppMask oddMask : Nat) (M M_inv MT : Fin 8 -> Nat)
   (hM_lt : ∀ x < 256, aM8 M x < 256)
   (hMinv_lt : ∀ x < 256, aM8 M_inv x < 256)
   (hMT_lt : ∀ v < 256, aM8 MT v < 256)
   (hMinv_M : ∀ x < 256, aM8 M_inv (aM8 M x) = x)
   (hM_Minv : ∀ x < 256, aM8 M (aM8 M_inv x) = x)
   (hdot_adj : ∀ v < 256, ∀ y < 256, bD 8 v (aM8 M_inv y) = bD 8 (aM8 MT v) y)
   (hsupp_M : ∀ x < 256, suppMask.testBit (aM8 M x) = suppMask.testBit x)
   (hodd_M : ∀ x < 256, oddMask.testBit (aM8 M x) = oddMask.testBit x)
   (W : Nat -> ℤ)
   (hW_supp : ∀ x < 256, suppMask.testBit x = false -> W x = 0)
   (hW_par : ∀ x < 256, Even (W x - if oddMask.testBit x then 1 else 0))
   (hS : ∀ v < 256, (∑ x ∈ Finset.range 256, W x * bC 8 v x) ≤ 6) :
   let W' := fun x => W (aM8 M x)
   (∀ x < 256, suppMask.testBit x = false -> W' x = 0) ∧
   (∀ x < 256, Even (W' x - if oddMask.testBit x then 1 else 0)) ∧
   (∀ v < 256, (∑ x ∈ Finset.range 256, W' x * bC 8 v x) ≤ 6) := by
 refine ⟨?_, ?_, ?_⟩
 . intro x hx hsup
   exact hW_supp (aM8 M x) (hM_lt x hx) (by rw [hsupp_M x hx, hsup])
 . intro x hx
   simpa [hodd_M x hx] using hW_par (aM8 M x) (hM_lt x hx)
 . intro v hv
   have heq : ∑ x ∈ Finset.range 256, W (aM8 M x) * bC 8 v x =
       ∑ y ∈ Finset.range 256, W y * bC 8 (aM8 MT v) y := by
     refine Finset.sum_bij (fun x _ => aM8 M x) ?_ ?_ ?_ ?_
     . intro x hx; rw [Finset.mem_range] at hx ⊢; exact hM_lt x hx
     . intro x1 hx1 x2 hx2 h
       rw [Finset.mem_range] at hx1 hx2
       have := congrArg (aM8 M_inv) h
       rwa [hMinv_M x1 hx1, hMinv_M x2 hx2] at this
     . intro y hy; rw [Finset.mem_range] at hy
       exact ⟨aM8 M_inv y, Finset.mem_range.mpr (hMinv_lt y hy), hM_Minv y hy⟩
     . intro x hx; rw [Finset.mem_range] at hx
       congr 1; simp only [bC]
       rw [<- hdot_adj v hv (aM8 M x) (hM_lt x hx), hMinv_M x hx]
   rw [heq]
   exact hS (aM8 MT v) (hMT_lt v hv)
lemma defect_m29_of_m9
   (mult9 : (Fin 8 -> ZMod 2) -> Nat) (mult29 : (Fin 10 -> ZMod 2) -> Nat)
   (hproj_supp : ∀ x : Fin 8 -> ZMod 2, x ≠ 0 -> mult9 x = 0 →
     mult29 (fun r => if h : r.val < 8 then x ⟨r.val, h⟩ else 0) = 0)
   (hproj_par : ∀ x : Fin 8 -> ZMod 2, x ≠ 0 →
     Even ((mult29 (fun r => if h : r.val < 8 then x ⟨r.val, h⟩ else 0) : ℤ) - (mult9 x : ℤ)))
   (hDefect9 : ∀ W9 : (Fin 8 -> ZMod 2) -> ℤ,
     (∀ x, x ≠ 0 -> mult9 x = 0 -> W9 x = 0) →
     (∀ x, x ≠ 0 -> Even (W9 x - (mult9 x : ℤ))) →
     ∃ v : Fin 8 -> ZMod 2, (8 : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2),
       W9 x * (if (∑ r : Fin 8, v r * x r) = 0 then (1 : ℤ) else -1))
   (W : (Fin 10 -> ZMod 2) -> ℤ)
   (hW_supp : ∀ x, x ≠ 0 -> mult29 x = 0 -> W x = 0)
   (hW_par : ∀ x, x ≠ 0 -> Even (W x - (mult29 x : ℤ))) :
   ∃ v : Fin 10 -> ZMod 2, (8 : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin 10 -> ZMod 2),
     W x * (if (∑ r : Fin 10, v r * x r) = 0 then (1 : ℤ) else -1) := by
 let emb : (Fin 8 -> ZMod 2) -> (Fin 10 -> ZMod 2) :=
   fun x r => if h : r.val < 8 then x ⟨r.val, h⟩ else 0
 let W9 : (Fin 8 -> ZMod 2) -> ℤ := fun x => W (emb x)
 have hemb_ne : ∀ x : Fin 8 -> ZMod 2, x ≠ 0 -> emb x ≠ 0 := by
   intro x hx hz; apply hx; ext r
   have := congrFun hz ⟨r.val, by omega⟩
   simpa [emb, r.isLt] using this
 have hW9_supp : ∀ x, x ≠ 0 -> mult9 x = 0 -> W9 x = 0 := fun x hx h0 =>
   hW_supp (emb x) (hemb_ne x hx) (hproj_supp x hx h0)
 have hW9_par : ∀ x, x ≠ 0 -> Even (W9 x - (mult9 x : ℤ)) := by
   intro x hx
   rcases hW_par (emb x) (hemb_ne x hx) with ⟨a, ha⟩
   have hp : Even ((mult29 (emb x) : ℤ) - (mult9 x : ℤ)) := hproj_par x hx
   rcases hp with ⟨b, hb⟩
   exact ⟨a + b, by change W (emb x) - (mult9 x : ℤ) = _; omega⟩
 obtain ⟨v0, hv0⟩ := hDefect9 W9 hW9_supp hW9_par
 let mergeV : (Fin 2 -> ZMod 2) -> (Fin 10 -> ZMod 2) :=
   fun v1 r => if h : r.val < 8 then v0 ⟨r.val, h⟩ else v1 ⟨r.val - 8, by omega⟩
 have hdot_split : ∀ (v1 : Fin 2 -> ZMod 2) (x : Fin 10 -> ZMod 2),
     (∑ r : Fin 10, mergeV v1 r * x r) =
     (∑ r : Fin 8, v0 r * x ⟨r.val, by omega⟩) +
     (∑ s : Fin 2, v1 s * x ⟨s.val + 8, by omega⟩) := by
   intro v1 x
   have h10 : 10 = 8 + 2 := rfl
   have heq : ∑ r : Fin 10, mergeV v1 r * x r =
       ∑ r : Fin (8 + 2), mergeV v1 ⟨r.val, by omega⟩ * x ⟨r.val, by omega⟩ :=
     Fintype.sum_equiv (finCongr h10) _ _ (fun _ => rfl)
   rw [heq, Fin.sum_univ_add]
   congr 1
 have havg : ∑ v1 : Fin 2 -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin 10 -> ZMod 2),
       W x * (if (∑ r : Fin 10, mergeV v1 r * x r) = 0 then (1 : ℤ) else -1) =
     4 * ∑ x ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2),
       W9 x * (if (∑ r : Fin 8, v0 r * x r) = 0 then (1 : ℤ) else -1) := by
   rw [Finset.sum_comm]
   have hterm : ∀ x : Fin 10 -> ZMod 2,
       (∑ v1 : Fin 2 -> ZMod 2, W x * (if (∑ r : Fin 10, mergeV v1 r * x r) = 0 then (1 : ℤ) else -1)) =
       W x * (if (∑ r : Fin 8, v0 r * x ⟨r.val, by omega⟩) = 0 then (1 : ℤ) else -1) *
       (∑ v1 : Fin 2 -> ZMod 2, if (∑ s : Fin 2, v1 s * x ⟨s.val + 8, by omega⟩) = 0 then (1 : ℤ) else -1) := by
     intro x
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl; intro v1 _
     rw [hdot_split v1 x, mul_assoc]
     congr 1
     rcases zmod2_cases (∑ r : Fin 8, v0 r * x ⟨r.val, by omega⟩) with h1 | h1 <;>
       rcases zmod2_cases (∑ s : Fin 2, v1 s * x ⟨s.val + 8, by omega⟩) with h2 | h2 <;>
       rw [h1, h2] <;> decide
   rw [Finset.sum_congr rfl (fun x _ => hterm x)]
   let Eset : Finset (Fin 10 -> ZMod 2) := (Finset.univ.erase (0 : Fin 8 -> ZMod 2)).image emb
   have hemb_inj : Function.Injective emb := by
     intro x y h; ext r
     have := congrFun h ⟨r.val, by omega⟩
     simpa [emb, r.isLt] using this
   have hEsub : Eset ⊆ Finset.univ.erase (0 : Fin 10 -> ZMod 2) := by
     intro x hx
     rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
     exact Finset.mem_erase.mpr ⟨hemb_ne x0 (Finset.mem_erase.mp hx0).1, Finset.mem_univ _⟩
   have hout : ∀ x ∈ Finset.univ.erase (0 : Fin 10 -> ZMod 2), x ∉ Eset →
       W x * (if (∑ r : Fin 8, v0 r * x ⟨r.val, by omega⟩) = 0 then (1 : ℤ) else -1) *
       (∑ v1 : Fin 2 -> ZMod 2, if (∑ s : Fin 2, v1 s * x ⟨s.val + 8, by omega⟩) = 0 then (1 : ℤ) else -1) = 0 := by
     intro x hx hxE
     have hhi_ne : (fun s : Fin 2 => x ⟨s.val + 8, by omega⟩) ≠ 0 := by
       intro hz
       apply hxE
       let x0 : Fin 8 -> ZMod 2 := fun r => x ⟨r.val, by omega⟩
       have hx0_eq : emb x0 = x := by
         ext r
         by_cases hr : r.val < 8
         . simp [emb, x0, hr]
         . simp only [emb, hr, dite_false]
           have h1 := congrFun hz ⟨r.val - 8, by omega⟩
           simp only [Pi.zero_apply] at h1
           have hidx : (⟨r.val - 8 + 8, by omega⟩ : Fin 10) = r := Fin.ext (by dsimp; omega)
           rw [hidx] at h1; exact h1.symm
       have hx0_ne : x0 ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (by rw [<- hx0_eq, h0]; ext r; simp [emb])
       exact Finset.mem_image.mpr ⟨x0, Finset.mem_erase.mpr ⟨hx0_ne, Finset.mem_univ _⟩, hx0_eq⟩
     rw [sum_chi_eq_zero hhi_ne, mul_zero]
   rw [<- Finset.sum_subset hEsub hout, Finset.sum_image (fun _ _ _ _ h => hemb_inj h), Finset.mul_sum]
   apply Finset.sum_congr rfl; intro x0 _
   have hhi0 : ∀ s : Fin 2, emb x0 ⟨s.val + 8, by omega⟩ = 0 := by
     intro s; simp [emb, show ¬ (s.val + 8 < 8) by omega]
   have hlo : ∀ r : Fin 8, emb x0 ⟨r.val, by omega⟩ = x0 r := by
     intro r; simp [emb, r.isLt]
   simp_rw [hhi0, hlo, mul_zero, Finset.sum_const_zero, ite_true]
   have hcard4 : ∑ _v1 : Fin 2 -> ZMod 2, (1 : ℤ) = 4 := by
     rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
         Fintype.card_fin, ZMod.card]; decide
   rw [hcard4]; ring
 by_contra hall
 have hlt : ∀ v1 : Fin 2 -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin 10 -> ZMod 2),
       W x * (if (∑ r : Fin 10, mergeV v1 r * x r) = 0 then (1 : ℤ) else -1) ≤ 7 := by
   intro v1
   by_contra h
   exact hall ⟨mergeV v1, by omega⟩
 have hsum_le : ∑ v1 : Fin 2 -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin 10 -> ZMod 2),
       W x * (if (∑ r : Fin 10, mergeV v1 r * x r) = 0 then (1 : ℤ) else -1) ≤ 28 := by
   have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2 -> ZMod 2))) (fun v1 _ => hlt v1)
   have hcard : ∑ _v1 : Fin 2 -> ZMod 2, (7 : ℤ) = 28 := by
     rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]; decide
   linarith
 linarith
lemma setLane3_get (pack j val i : Nat) (hval : val < 8) :
   ((sL3 pack j val) >>> (3 * i)) &&& 7 =
     if i = j then val else (pack >>> (3 * i)) &&& 7 := by
 apply Nat.eq_of_testBit_eq
 intro b
 simp only [sL3, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_xor,
   Nat.testBit_shiftLeft]
 by_cases hb : b < 3
 . have h7 : (7 : Nat).testBit b = true := by
     have : b = 0 \/ b = 1 \/ b = 2 := by omega
     rcases this with rfl | rfl | rfl <;> decide
   by_cases hij : i = j
   . subst hij
     have hge : 3 * i ≤ 3 * i + b := by omega
     have hsub : 3 * i + b - 3 * i = b := by omega
     simp only [ite_true, h7, Bool.and_true, hge, decide_true, hsub, Bool.true_and]
     cases pack.testBit (3 * i + b) <;> cases val.testBit b <;> rfl
   . simp only [hij, ite_false, h7, Bool.and_true]
     by_cases hge : 3 * j ≤ 3 * i + b
     . have hgt : 3 ≤ 3 * i + b - 3 * j := by omega
       have h7hi : (7 : Nat).testBit (3 * i + b - 3 * j) = false :=
         Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
           (Nat.pow_le_pow_right (by decide : 0 < 2) hgt))
       have hvhi : val.testBit (3 * i + b - 3 * j) = false :=
         Nat.testBit_lt_two_pow (lt_of_lt_of_le hval
           (Nat.pow_le_pow_right (by decide : 0 < 2) hgt))
       simp [hge, h7hi, hvhi, h7]
     . simp [hge, h7]
 . have h7 : (7 : Nat).testBit b = false :=
     Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
       (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ b by omega)))
   by_cases hij : i = j
   . subst hij
     have hv : val.testBit b = false :=
       Nat.testBit_lt_two_pow (lt_of_lt_of_le hval
         (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ b by omega)))
     simp [h7, hv]
   . simp [hij, h7]
lemma laneTerm_sound (sumC nj lb ub : Nat) (w : ℤ)
   (hnj : nj ≤ sumC) (_hlb6 : lb ≤ 6) (hub6 : ub ≤ 6)
   (hlo : (lb : ℤ) - 3 ≤ w) (hhi : w ≤ (ub : ℤ) - 3) :
   (lT sumC nj lb ub : ℤ) - 3 * (sumC : ℤ) ≤ w * ((sumC : ℤ) - 2 * (nj : ℤ)) := by
 simp only [lT, strictNat_eq]
 by_cases hle : nj + nj ≤ sumC
 . have hble : Nat.ble (nj + nj) sumC = true := Nat.ble_eq.mpr hle
   rw [if_pos hble]
   zify [hle]
   nlinarith
 . have hble : Nat.ble (nj + nj) sumC = false := by
     cases h : Nat.ble (nj + nj) sumC
     . rfl
     . exact absurd (Nat.ble_eq.mp h) hle
   rw [if_neg (by rw [hble]; decide)]
   have hgt : sumC ≤ nj + nj := by omega
   zify [hgt, hub6, hnj]
   nlinarith
lemma evalLanes5_eq (q thresh sumC packN lb ub acc : Nat) :
   eL5 q thresh sumC packN lb ub acc = true ↔
     thresh < acc + ∑ j : Fin (5 * q),
       lT sumC
         ((packN >>> (12 * j.val)) &&& 4095)
         ((lb >>> (3 * j.val)) &&& 7)
         ((ub >>> (3 * j.val)) &&& 7) := by
 induction q generalizing packN lb ub acc with
 | zero =>
   simp [eL5, Nat.blt_eq]
 | succ q ih =>
   simp only [eL5, strictNat_eq]
   rw [ih]
   have hsplit : ∑ j : Fin (5 * (q + 1)),
       lT sumC ((packN >>> (12 * j.val)) &&& 4095)
         ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7) =
       (lT sumC (packN &&& 4095) (lb &&& 7) (ub &&& 7) +
        lT sumC ((packN >>> 12) &&& 4095) ((lb >>> 3) &&& 7) ((ub >>> 3) &&& 7) +
        lT sumC ((packN >>> 24) &&& 4095) ((lb >>> 6) &&& 7) ((ub >>> 6) &&& 7) +
        lT sumC ((packN >>> 36) &&& 4095) ((lb >>> 9) &&& 7) ((ub >>> 9) &&& 7) +
        lT sumC ((packN >>> 48) &&& 4095) ((lb >>> 12) &&& 7) ((ub >>> 12) &&& 7)) +
       ∑ j : Fin (5 * q),
         lT sumC (((packN >>> 60) >>> (12 * j.val)) &&& 4095)
           (((lb >>> 15) >>> (3 * j.val)) &&& 7) (((ub >>> 15) >>> (3 * j.val)) &&& 7) := by
     have h5 : 5 * (q + 1) = 5 + 5 * q := by omega
     let F : Nat -> Nat := fun idx =>
       lT sumC ((packN >>> (12 * idx)) &&& 4095)
         ((lb >>> (3 * idx)) &&& 7) ((ub >>> (3 * idx)) &&& 7)
     change ∑ j : Fin (5 * (q + 1)), F j.val = _
     have hfin : ∑ j : Fin (5 * (q + 1)), F j.val =
         (∑ j : Fin 5, F j.val) + (∑ j : Fin (5 * q), F (5 + j.val)) := by
       calc ∑ j : Fin (5 * (q + 1)), F j.val
           = ∑ j : Fin (5 + 5 * q), F j.val := Fintype.sum_equiv (finCongr h5) _ _ (fun _ => rfl)
         _ = (∑ j : Fin 5, F j.val) + (∑ j : Fin (5 * q), F (5 + j.val)) := Fin.sum_univ_add _
     rw [hfin]
     congr 1
     . simp [Fin.sum_univ_five, F]
     . apply Finset.sum_congr rfl; intro j _
       simp only [F]
       rw [<- Nat.shiftRight_add, <- Nat.shiftRight_add, <- Nat.shiftRight_add]
       have h1 : 12 * (5 + j.val) = 60 + 12 * j.val := by omega
       have h2 : 3 * (5 + j.val) = 15 + 3 * j.val := by omega
       rw [h1, h2]
   rw [hsplit]
   have hassoc : acc + lT sumC (packN &&& 4095) (lb &&& 7) (ub &&& 7) +
       lT sumC ((packN >>> 12) &&& 4095) ((lb >>> 3) &&& 7) ((ub >>> 3) &&& 7) +
       lT sumC ((packN >>> 24) &&& 4095) ((lb >>> 6) &&& 7) ((ub >>> 6) &&& 7) +
       lT sumC ((packN >>> 36) &&& 4095) ((lb >>> 9) &&& 7) ((ub >>> 9) &&& 7) +
       lT sumC ((packN >>> 48) &&& 4095) ((lb >>> 12) &&& 7) ((ub >>> 12) &&& 7) +
       ∑ j : Fin (5 * q),
         lT sumC (((packN >>> 60) >>> (12 * j.val)) &&& 4095)
           (((lb >>> 15) >>> (3 * j.val)) &&& 7) (((ub >>> 15) >>> (3 * j.val)) &&& 7) =
       acc + ((lT sumC (packN &&& 4095) (lb &&& 7) (ub &&& 7) +
         lT sumC ((packN >>> 12) &&& 4095) ((lb >>> 3) &&& 7) ((ub >>> 3) &&& 7) +
         lT sumC ((packN >>> 24) &&& 4095) ((lb >>> 6) &&& 7) ((ub >>> 6) &&& 7) +
         lT sumC ((packN >>> 36) &&& 4095) ((lb >>> 9) &&& 7) ((ub >>> 9) &&& 7) +
         lT sumC ((packN >>> 48) &&& 4095) ((lb >>> 12) &&& 7) ((ub >>> 12) &&& 7)) +
         ∑ j : Fin (5 * q),
           lT sumC (((packN >>> 60) >>> (12 * j.val)) &&& 4095)
             (((lb >>> 15) >>> (3 * j.val)) &&& 7) (((ub >>> 15) >>> (3 * j.val)) &&& 7)) := by
     omega
   rw [hassoc]
lemma specLaneMaskAux_eq_sum (cols : Nat -> Nat) (v : Nat) : ∀ K : Nat,
   sLMA cols v K =
     ∑ j : Fin K, (if bD 8 v (cols j.val) then 1 else 0) * 2 ^ (12 * j.val)
 | 0 => by simp [sLMA]
 | K + 1 => by
   rw [Fin.sum_univ_castSucc]
   simp only [Fin.val_castSucc, Fin.val_last]
   rw [<- specLaneMaskAux_eq_sum cols v K]
   simp only [sLMA, Nat.shiftLeft_eq]
   by_cases h : bD 8 v (cols K) = true <;> simp [h]
lemma packed12_extract {K : Nat} (N : Fin K -> Nat) (hN : ∀ j, N j < 4096) (j0 : Fin K) :
   ((∑ j : Fin K, N j * 2 ^ (12 * j.val)) >>> (12 * j0.val)) &&& 4095 = N j0 := by
 have hlane : ∀ n k, (n >>> k) &&& 4095 = (n / 2 ^ k) % 4096 := by
   intro n k
   rw [Nat.shiftRight_eq_div_pow, show (4095 : Nat) = 2 ^ 12 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
 rw [hlane]
 let lo := ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < j0.val), N j * 2 ^ (12 * j.val)
 let hi := ∑ j ∈ Finset.univ.filter (fun j : Fin K => j0.val < j.val), N j * 2 ^ (12 * j.val)
 have hsum : (∑ j : Fin K, N j * 2 ^ (12 * j.val)) = lo + N j0 * 2 ^ (12 * j0.val) + hi := by
   have h1 : (Finset.univ : Finset (Fin K)) =
       (Finset.univ.filter (fun j : Fin K => j.val < j0.val)) ∪
       ({j0} ∪ Finset.univ.filter (fun j : Fin K => j0.val < j.val)) := by
     ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
       true_and, true_iff]
     rcases lt_trichotomy j.val j0.val with h | h | h
     . exact Or.inl h
     . exact Or.inr (Or.inl (Fin.ext h))
     . exact Or.inr (Or.inr h)
   have hd1 : Disjoint (Finset.univ.filter (fun j : Fin K => j.val < j0.val))
       ({j0} ∪ Finset.univ.filter (fun j : Fin K => j0.val < j.val)) := by
     rw [Finset.disjoint_left]; intro j h1 h2
     simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton] at h1 h2
     rcases h2 with rfl | h2 <;> omega
   have hd2 : Disjoint ({j0} : Finset (Fin K)) (Finset.univ.filter (fun j : Fin K => j0.val < j.val)) := by
     rw [Finset.disjoint_singleton_left]; simp
   conv_lhs => rw [h1]
   rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
   omega
 have hlo_lt : lo < 2 ^ (12 * j0.val) := by
   have hbound : ∀ m : Nat, (∑ j ∈ Finset.range m, 4095 * 2 ^ (12 * j)) < 2 ^ (12 * m) := by
     intro m; induction m with
     | zero => simp
     | succ m ih =>
       rw [Finset.sum_range_succ, show 12 * (m + 1) = 12 * m + 12 by omega, pow_add,
           show (2 : Nat) ^ 12 = 4096 by rfl]
       omega
   have hle1 : lo ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < j0.val), 4095 * 2 ^ (12 * j.val) := by
     apply Finset.sum_le_sum; intro j _
     have := hN j; exact Nat.mul_le_mul_right _ (by omega)
   have hle2 : (∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < j0.val), 4095 * 2 ^ (12 * j.val)) =
       ∑ j ∈ Finset.range j0.val, 4095 * 2 ^ (12 * j) := by
     have himg : Finset.range j0.val =
         (Finset.univ.filter (fun j : Fin K => j.val < j0.val)).image Fin.val := by
       ext r; simp only [Finset.mem_range, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
       exact ⟨fun hr => ⟨⟨r, by omega⟩, hr, rfl⟩, fun ⟨j, hj, h⟩ => h ▸ hj⟩
     rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
   rw [hle2] at hle1
   exact lt_of_le_of_lt hle1 (hbound j0.val)
 have hhi_dvd : ∃ q : Nat, hi = 2 ^ (12 * j0.val) * (4096 * q) := by
   have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin K => j0.val < j.val),
       2 ^ (12 * j0.val) * 4096 ∣ N j * 2 ^ (12 * j.val) := by
     intro j hj
     have hgt : j0.val < j.val := (Finset.mem_filter.mp hj).2
     have hpow : 2 ^ (12 * j0.val) * 4096 ∣ 2 ^ (12 * j.val) := by
       rw [show (4096 : Nat) = 2 ^ 12 by rfl, <- pow_add]
       exact Nat.pow_dvd_pow 2 (by omega)
     exact dvd_mul_of_dvd_right hpow _
   rcases Finset.dvd_sum hterm with ⟨q, hq⟩
   exact ⟨q, by dsimp only [hi]; rw [hq]; ring⟩
 rcases hhi_dvd with ⟨q, hq⟩
 rw [hsum, hq]
 have hrearr : lo + N j0 * 2 ^ (12 * j0.val) + 2 ^ (12 * j0.val) * (4096 * q) =
     lo + 2 ^ (12 * j0.val) * (N j0 + 4096 * q) := by ring
 rw [hrearr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, zero_add,
     Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hN j0)]
lemma checkLeafStream_spec {K : Nat} (cols : Fin K -> Nat) (lm : Nat -> Nat)
   (hlm : ∀ v < 256, lm v = ∑ j : Fin K, (if bD 8 v (cols j) then 1 else 0) * 2 ^ (12 * j.val)) :
   ∀ (fuel s sumC packN : Nat),
     (chkLS lm fuel s sumC packN).1 = sumC + ((tLS fuel s).map Prod.snd).sum ∧
     (chkLS lm fuel s sumC packN).2.1 =
        packN + ∑ j : Fin K,
          ((tLS fuel s).map (fun p => p.2 * if bD 8 p.1 (cols j) then 1 else 0)).sum *
            2 ^ (12 * j.val)
 | 0, s, sumC, packN => by simp [chkLS, tLS]
 | fuel + 1, s, sumC, packN => by
   have hstep : ∀ (v cv s' : Nat), v < 256 →
       (sumC + cv + ((tLS fuel s').map Prod.snd).sum =
         sumC + (cv + ((tLS fuel s').map Prod.snd).sum)) ∧
       (packN + cv * lm v + ∑ j : Fin K,
          ((tLS fuel s').map (fun p => p.2 * if bD 8 p.1 (cols j) then 1 else 0)).sum * 2 ^ (12 * j.val) =
        packN + ∑ j : Fin K,
          (cv * (if bD 8 v (cols j) then 1 else 0) +
           ((tLS fuel s').map (fun p => p.2 * if bD 8 p.1 (cols j) then 1 else 0)).sum) * 2 ^ (12 * j.val)) := by
     intro v cv s' hv
     refine ⟨by omega, ?_⟩
     rw [hlm v hv, Finset.mul_sum, add_assoc, <- Finset.sum_add_distrib]
     congr 1; apply Finset.sum_congr rfl; intro j _; ring
   have hand255 : ∀ z : Nat, z &&& 255 < 256 := fun z => by
     rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
     exact Nat.mod_lt _ (by decide)
   simp only [chkLS, tLS, strictNat_eq]
   by_cases h1 : Nat.beq (s &&& 1) 1 = true
   . rw [if_pos h1, if_pos h1]
     obtain ⟨ih1, ih2⟩ := checkLeafStream_spec cols lm hlm fuel (s >>> 9) (sumC + 1) (packN + lm ((s >>> 1) &&& 255))
     simp only [List.map_cons, List.sum_cons]
     have hs := hstep ((s >>> 1) &&& 255) 1 (s >>> 9) (hand255 _)
     exact ⟨ih1.trans hs.1, ih2.trans (by simpa [one_mul] using hs.2)⟩
   . rw [if_neg h1, if_neg h1]
     by_cases h2 : Nat.beq (s &&& 2) 2 = true
     . rw [if_pos h2, if_pos h2]
       obtain ⟨ih1, ih2⟩ := checkLeafStream_spec cols lm hlm fuel (s >>> 14) (sumC + ((s >>> 2) &&& 15))
         (packN + ((s >>> 2) &&& 15) * lm ((s >>> 6) &&& 255))
       simp only [List.map_cons, List.sum_cons]
       have hs := hstep ((s >>> 6) &&& 255) ((s >>> 2) &&& 15) (s >>> 14) (hand255 _)
       exact ⟨ih1.trans hs.1, ih2.trans hs.2⟩
     . rw [if_neg h2, if_neg h2]
       by_cases h4 : Nat.beq (s &&& 4) 4 = true
       . rw [if_pos h4, if_pos h4]
         obtain ⟨ih1, ih2⟩ := checkLeafStream_spec cols lm hlm fuel (s >>> 18) (sumC + ((s >>> 3) &&& 127))
           (packN + ((s >>> 3) &&& 127) * lm ((s >>> 10) &&& 255))
         simp only [List.map_cons, List.sum_cons]
         have hs := hstep ((s >>> 10) &&& 255) ((s >>> 3) &&& 127) (s >>> 18) (hand255 _)
         exact ⟨ih1.trans hs.1, ih2.trans hs.2⟩
       . rw [if_neg h4, if_neg h4]; simp
lemma termsListStream_v_lt : ∀ (fuel s : Nat) (p : Nat × Nat),
   p ∈ tLS fuel s -> p.1 < 256
 | 0, _, _, hp => by simp [tLS] at hp
 | fuel + 1, s, p, hp => by
   have hand255 : ∀ z : Nat, z &&& 255 < 256 := fun z => by
     rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
     exact Nat.mod_lt _ (by decide)
   simp only [tLS] at hp
   by_cases h1 : Nat.beq (s &&& 1) 1 = true
   . rw [if_pos h1, List.mem_cons] at hp
     rcases hp with rfl | hp'
     . exact hand255 _
     . exact termsListStream_v_lt fuel (s >>> 9) p hp'
   . rw [if_neg h1] at hp
     by_cases h2 : Nat.beq (s &&& 2) 2 = true
     . rw [if_pos h2, List.mem_cons] at hp
       rcases hp with rfl | hp'
       . exact hand255 _
       . exact termsListStream_v_lt fuel (s >>> 14) p hp'
     . rw [if_neg h2] at hp
       by_cases h4 : Nat.beq (s &&& 4) 4 = true
       . rw [if_pos h4, List.mem_cons] at hp
         rcases hp with rfl | hp'
         . exact hand255 _
         . exact termsListStream_v_lt fuel (s >>> 18) p hp'
       . rw [if_neg h4] at hp; simp at hp
lemma checkLeaf_sound {K q : Nat} (hKq : K = 5 * q) (cols : Fin K -> Nat) (lm : Nat -> Nat)
   (hlm : ∀ v < 256, lm v = ∑ j : Fin K, (if bD 8 v (cols j) then 1 else 0) * 2 ^ (12 * j.val))
   (W : Nat -> ℤ)
   (hS : ∀ v < 256, (∑ j : Fin K, W (cols j) * bC 8 v (cols j)) ≤ 6)
   (lb ub s : Nat) (hval : vBnd K cols lb ub W)
   (hsumC_lt : (chkLS lm 64 s 0 0).1 < 4096)
   (heval : eL5 (K / 5) ((3 * K + 6) * (chkLS lm 64 s 0 0).1)
     (chkLS lm 64 s 0 0).1 (chkLS lm 64 s 0 0).2.1 lb ub 0 = true) : False := by
 obtain ⟨hs1, hs2⟩ := checkLeafStream_spec cols lm hlm 64 s 0 0
 rw [zero_add] at hs1 hs2
 rw [hs1, hs2] at heval
 rw [hs1] at hsumC_lt
 set L := tLS 64 s
 set sumC := (L.map Prod.snd).sum
 let N : Fin K -> Nat := fun j =>
   (L.map (fun p => p.2 * if bD 8 p.1 (cols j) then 1 else 0)).sum
 have hN_le : ∀ j : Fin K, N j ≤ sumC := by
   intro j
   have haux : ∀ xs : List (Nat × Nat),
       (xs.map (fun p => p.2 * if bD 8 p.1 (cols j) then 1 else 0)).sum ≤ (xs.map Prod.snd).sum := by
     intro xs; induction xs with
     | nil => simp
     | cons p xs ih =>
       simp only [List.map_cons, List.sum_cons]
       by_cases h : bD 8 p.1 (cols j) = true
       . rw [if_pos h, mul_one]; omega
       . rw [if_neg h, mul_zero, zero_add]; omega
   exact haux L
 have hN_lt : ∀ j : Fin K, N j < 4096 := fun j => lt_of_le_of_lt (hN_le j) hsumC_lt
 have hdiv5 : K / 5 = q := by rw [hKq, Nat.mul_div_cancel_left q (by decide)]
 rw [hdiv5, evalLanes5_eq, zero_add] at heval
 have hsum_lanes : (3 * K + 6) * sumC <
     ∑ j : Fin K, lT sumC (N j) ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7) := by
   have heq : ∑ j : Fin (5 * q),
       lT sumC
         (((∑ j' : Fin K, N j' * 2 ^ (12 * j'.val)) >>> (12 * j.val)) &&& 4095)
         ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7) =
       ∑ j : Fin K, lT sumC (N j) ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7) := by
     refine Fintype.sum_equiv (finCongr hKq.symm) _ _ (fun j => ?_)
     have hidx : (finCongr hKq.symm j).val = j.val := rfl
     rw [<- hidx, packed12_extract N hN_lt (finCongr hKq.symm j)]
   rwa [heq] at heval
 have hlow : ∑ j : Fin K, ((lT sumC (N j) ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7) : ℤ) - 3 * (sumC : ℤ)) ≤
     ∑ j : Fin K, W (cols j) * ((sumC : ℤ) - 2 * (N j : ℤ)) := by
   apply Finset.sum_le_sum; intro j _
   obtain ⟨hl6, hu6, hlo, hhi, _⟩ := hval j
   exact laneTerm_sound sumC (N j) _ _ (W (cols j)) (hN_le j) hl6 hu6 hlo hhi
 have hrhs_eq : ∑ j : Fin K, W (cols j) * ((sumC : ℤ) - 2 * (N j : ℤ)) =
     (L.map (fun p => (p.2 : ℤ) * ∑ j : Fin K, W (cols j) * bC 8 p.1 (cols j))).sum := by
   have haux : ∀ xs : List (Nat × Nat),
       (xs.map (fun p => (p.2 : ℤ) * ∑ j : Fin K, W (cols j) * bC 8 p.1 (cols j))).sum =
       ∑ j : Fin K, W (cols j) * (((xs.map Prod.snd).sum : ℤ) -
         2 * (((xs.map (fun p => p.2 * if bD 8 p.1 (cols j) then 1 else 0)).sum : Nat) : ℤ)) := by
     intro xs; induction xs with
     | nil => simp
     | cons p xs ih =>
       simp only [List.map_cons, List.sum_cons]
       rw [ih, Finset.mul_sum, <- Finset.sum_add_distrib]
       apply Finset.sum_congr rfl; intro j _
       simp only [bC]
       by_cases h : bD 8 p.1 (cols j) = true
       . rw [if_pos h, if_pos h, mul_one, Nat.cast_add, Nat.cast_add]; ring
       . rw [if_neg h, if_neg h, mul_zero, zero_add, Nat.cast_add]; ring
   exact (haux L).symm
 have hupp : (L.map (fun p => (p.2 : ℤ) * ∑ j : Fin K, W (cols j) * bC 8 p.1 (cols j))).sum ≤
     6 * (sumC : ℤ) := by
   have haux : ∀ xs : List (Nat × Nat), (∀ p ∈ xs, p.1 < 256) →
       (xs.map (fun p => (p.2 : ℤ) * ∑ j : Fin K, W (cols j) * bC 8 p.1 (cols j))).sum ≤
       6 * ((xs.map Prod.snd).sum : ℤ) := by
     intro xs; induction xs with
     | nil => intro _; simp
     | cons p xs ih =>
       intro hp
       simp only [List.map_cons, List.sum_cons, Nat.cast_add]
       have h1 : (p.2 : ℤ) * (∑ j : Fin K, W (cols j) * bC 8 p.1 (cols j)) ≤ (p.2 : ℤ) * 6 := by
         have := hS p.1 (hp p (List.mem_cons_self ..))
         exact mul_le_mul_of_nonneg_left this (Int.natCast_nonneg p.2)
       have h2 := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
       linarith
   exact haux L (fun p hp => termsListStream_v_lt 64 s p hp)
 have hsum_sub : ∑ j : Fin K, ((lT sumC (N j) ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7) : ℤ) - 3 * (sumC : ℤ)) =
     (∑ j : Fin K, (lT sumC (N j) ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7) : ℤ)) -
     3 * (K : ℤ) * (sumC : ℤ) := by
   rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
   ring
 rw [hsum_sub, hrhs_eq] at hlow
 have hstrict : (3 * (K : ℤ) + 6) * (sumC : ℤ) <
     ∑ j : Fin K, (lT sumC (N j) ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7) : ℤ) := by
   have h1 : (((3 * K + 6) * sumC : Nat) : ℤ) <
       (((∑ j : Fin K, lT sumC (N j) ((lb >>> (3 * j.val)) &&& 7) ((ub >>> (3 * j.val)) &&& 7)) : Nat) : ℤ) := by
     exact_mod_cast hsum_lanes
   simpa [Nat.cast_sum] using h1
 linarith
lemma branch_step {K : Nat} (cols : Fin K -> Nat) (W : Nat -> ℤ)
   (lb ub : Nat) (j fl : Nat) (hj : j < K)
   (hlo_ok : ((lb >>> (3 * j)) &&& 7) ≤ fl)
   (hhi_ok : fl + 2 ≤ ((ub >>> (3 * j)) &&& 7))
   (hpar_ok : (((lb >>> (3 * j)) &&& 7) &&& 1) = (fl &&& 1))
   (hlo : vBnd K cols lb (sL3 ub j fl) W -> False)
   (hhi : vBnd K cols (sL3 lb j (fl + 2)) ub W -> False)
   (hval : vBnd K cols lb ub W) : False := by
 obtain ⟨hl6, hu6, hloW, hhiW, hparW⟩ := hval ⟨j, hj⟩
 dsimp only at hl6 hu6 hloW hhiW hparW
 have hfl_lt8 : fl < 8 := by omega
 have hfl2_lt8 : fl + 2 < 8 := by omega
 have hfl_par : Even ((fl : ℤ) - (((lb >>> (3 * j)) &&& 7 : Nat) : ℤ)) := by
   have hm1 : (((lb >>> (3 * j)) &&& 7) % 2) = (fl % 2) := by
     have ha : ∀ n, n &&& 1 = n % 2 := fun n => by
       rw [show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
     rw [<- ha, <- ha]; exact hpar_ok
   have : 2 ∣ (fl - ((lb >>> (3 * j)) &&& 7)) := by omega
   rcases this with ⟨t, ht⟩
   exact ⟨(t : ℤ), by omega⟩
 by_cases hcase : W (cols ⟨j, hj⟩) ≤ (fl : ℤ) - 3
 . apply hlo
   intro i
   rw [setLane3_get ub j fl i.val hfl_lt8]
   obtain ⟨il6, iu6, ilo, ihi, ipar⟩ := hval i
   by_cases hij : i.val = j
   . simp only [hij, ite_true]
     have hieq : i = ⟨j, hj⟩ := Fin.ext hij
     rw [hieq] at il6 ilo ipar ⊢
     exact ⟨il6, by omega, ilo, hcase, ipar⟩
   . simp only [hij, ite_false]
     exact ⟨il6, iu6, ilo, ihi, ipar⟩
 . have hge : ((fl + 2 : Nat) : ℤ) - 3 ≤ W (cols ⟨j, hj⟩) := by
     rcases hparW with ⟨r1, hr1⟩
     rcases hfl_par with ⟨r2, hr2⟩
     omega
   apply hhi
   intro i
   rw [setLane3_get lb j (fl + 2) i.val hfl2_lt8]
   obtain ⟨il6, iu6, ilo, ihi, ipar⟩ := hval i
   by_cases hij : i.val = j
   . simp only [hij, ite_true]
     have hieq : i = ⟨j, hj⟩ := Fin.ext hij
     rw [hieq] at iu6 ihi ipar ⊢
     dsimp only at ipar
     refine ⟨by omega, iu6, hge, ihi, ?_⟩
     rcases ipar with ⟨r1, hr1⟩
     rcases hfl_par with ⟨r2, hr2⟩
     exact ⟨r1 - r2 - 1, by omega⟩
   . simp only [hij, ite_false]
     exact ⟨il6, iu6, ilo, ihi, ipar⟩
lemma checkCertStream_sound {K q : Nat} (hKq : K = 5 * q) (cols : Fin K -> Nat) (lm : Nat -> Nat)
   (hlm : ∀ v < 256, lm v = ∑ j : Fin K, (if bD 8 v (cols j) then 1 else 0) * 2 ^ (12 * j.val))
   (W : Nat -> ℤ)
   (hS : ∀ v < 256, (∑ j : Fin K, W (cols j) * bC 8 v (cols j)) ≤ 6) :
   ∀ (fuel lb ub s : Nat), vBnd K cols lb ub W -> Nat.blt 0 (chkCS K lm fuel lb ub s) = true -> False
 | 0, _, _, _, _, hok => by simp [chkCS] at hok
 | fuel + 1, lb, ub, s, hval, hok => by
   simp only [chkCS, strictNat_eq] at hok
   by_cases hleaf : Nat.beq (s &&& 1) 1 = true
   . rw [if_pos hleaf] at hok
     have hcond : (Nat.blt (chkLS lm 64 (s >>> 1) 0 0).1 4096 &&
         eL5 (K / 5) ((3 * K + 6) * (chkLS lm 64 (s >>> 1) 0 0).1)
           (chkLS lm 64 (s >>> 1) 0 0).1 (chkLS lm 64 (s >>> 1) 0 0).2.1 lb ub 0) = true := by
       cases hc : (Nat.blt (chkLS lm 64 (s >>> 1) 0 0).1 4096 &&
           eL5 (K / 5) ((3 * K + 6) * (chkLS lm 64 (s >>> 1) 0 0).1)
             (chkLS lm 64 (s >>> 1) 0 0).1 (chkLS lm 64 (s >>> 1) 0 0).2.1 lb ub 0)
       . rw [if_neg (by rw [hc]; decide)] at hok; simp at hok
       . rfl
     simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
     exact checkLeaf_sound hKq cols lm hlm W hS lb ub (s >>> 1) hval hcond.1 hcond.2
   . rw [if_neg hleaf] at hok
     set j := (s >>> 1) &&& 63
     set fl := (s >>> 7) &&& 7
     set oldU := (ub >>> (3 * j)) &&& 7
     set oldL := (lb >>> (3 * j)) &&& 7
     have hguard : (Nat.blt j K && Nat.ble oldL fl && Nat.ble (fl + 2) oldU && Nat.beq (oldL &&& 1) (fl &&& 1)) = true := by
       cases hg : (Nat.blt j K && Nat.ble oldL fl && Nat.ble (fl + 2) oldU && Nat.beq (oldL &&& 1) (fl &&& 1))
       . rw [if_neg (by rw [hg]; decide)] at hok; simp at hok
       . rfl
     rw [if_pos hguard] at hok
     set r1 := chkCS K lm fuel lb (sL3 ub j fl) (s >>> 10)
     have hr1_ne0 : Nat.beq r1 0 = false := by
       cases hr : Nat.beq r1 0
       . rfl
       . rw [if_pos hr] at hok; simp at hok
     rw [if_neg (by rw [hr1_ne0]; decide)] at hok
     have hr1_pos : Nat.blt 0 r1 = true := by
       rw [Nat.blt_eq]
       have : r1 ≠ 0 := fun h0 => by rw [Nat.beq_eq.mpr h0] at hr1_ne0; cases hr1_ne0
       omega
     simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hguard
     rcases hguard with ⟨⟨⟨hj, hlo_ok⟩, hhi_ok⟩, hpar_ok⟩
     exact branch_step cols W lb ub j fl hj hlo_ok hhi_ok hpar_ok
       (fun h => checkCertStream_sound hKq cols lm hlm W hS fuel lb (sL3 ub j fl) (s >>> 10) h hr1_pos)
       (fun h => checkCertStream_sound hKq cols lm hlm W hS fuel (sL3 lb j (fl + 2)) ub (r1 - 1) h hok)
       hval
lemma checkKerBoard_sound (m b : Nat) (h : checkKerBoard m b = true) :
   (toggleMatrix m).mulVec (fun c => if b.testBit (c.1.val * m + c.2.val) then 1 else 0) = 0 := by
 have hall := checkKerRows_sound m b m h
 ext ⟨i, j⟩
 rw [toggleMatrix_mulVec_five, Pi.zero_apply]
 have hc := hall i.val i.isLt j.val j.isLt
 simp only [checkKerCell] at hc
 have hL : (if h : 0 < j.val then (if b.testBit (i.val * m + (j.val - 1)) then (1 : ZMod 2) else 0) else 0) =
     if (if 0 < j.val then b.testBit (i.val * m + (j.val - 1)) else false) then 1 else 0 := by
   by_cases h0 : 0 < j.val <;> simp [h0]
 have hR : (if h : j.val + 1 < m then (if b.testBit (i.val * m + (j.val + 1)) then (1 : ZMod 2) else 0) else 0) =
     if (if j.val + 1 < m then b.testBit (i.val * m + (j.val + 1)) else false) then 1 else 0 := by
   by_cases h0 : j.val + 1 < m <;> simp [h0]
 have hU : (if h : 0 < i.val then (if b.testBit ((i.val - 1) * m + j.val) then (1 : ZMod 2) else 0) else 0) =
     if (if 0 < i.val then b.testBit ((i.val - 1) * m + j.val) else false) then 1 else 0 := by
   by_cases h0 : 0 < i.val <;> simp [h0]
 have hD : (if h : i.val + 1 < m then (if b.testBit ((i.val + 1) * m + j.val) then (1 : ZMod 2) else 0) else 0) =
     if (if i.val + 1 < m then b.testBit ((i.val + 1) * m + j.val) else false) then 1 else 0 := by
   by_cases h0 : i.val + 1 < m <;> simp [h0]
 rw [hL, hR, hU, hD]
 exact (zmod2_bool_xor_five _ _ _ _ _).mpr (by simpa using hc)
lemma basis_ker_of_bits (m d : Nat) (bits : Fin d -> Nat)
   (h : lAI d (fun r => if hr : r < d then checkKerBoard m (bits ⟨r, hr⟩) else false) = true) :
   ∀ r : Fin d, (toggleMatrix m).mulVec (bOB m d bits r) = 0 := by
 intro r
 have hr := (listAllIdx_iff d _).mp h r.val r.isLt
 simp only [r.isLt, dite_true] at hr
 exact checkKerBoard_sound m (bits r) hr
lemma basis_indep_of_bits_piv (m d : Nat) (B : Fin d -> Cell m -> ZMod 2) (piv : Fin d -> Cell m)
   (h : lAI d (fun r => lAI d (fun s =>
     if hr : r < d then if hs : s < d then
       decide (B ⟨r, hr⟩ (piv ⟨s, hs⟩) = if r = s then 1 else 0)
     else false else false)) = true) :
   LinearIndependent (ZMod 2) B := by
 apply linearIndependent_of_pivots B piv
 intro r s
 have h1 := (listAllIdx_iff d _).mp h r.val r.isLt
 have h2 := (listAllIdx_iff d _).mp h1 s.val s.isLt
 simp only [r.isLt, s.isLt, dite_true, decide_eq_true_eq] at h2
 by_cases hrs : r = s
 . subst hrs; simpa using h2
 . have hne : r.val ≠ s.val := fun heq => hrs (Fin.ext heq)
   simpa [hrs, hne] using h2
lemma mult_eq_histGet {m d : Nat} (hm : m * m < 1024)
   (B : Fin d -> Cell m -> ZMod 2) (colMask : Nat -> Nat -> Nat) (histVal : Nat)
   (hmask : ∀ c : Cell m, mVA d (colVec B c) = colMask c.1.val c.2.val)
   (hhist : pH m colMask = histVal) (x : Fin d -> ZMod 2) :
   (Finset.univ.filter (fun c : Cell m => colVec B c = x)).card =
     hG histVal (mVA d x) := by
 rw [<- hhist, packHist_lane m colMask hm]
 congr 1; ext c
 simp only [Finset.mem_filter, Finset.mem_univ, true_and, <- hmask c]
 constructor
 . intro h; rw [h]
 . intro h
   have heq : vME d (colVec B c) = vME d x := Fin.ext h
   exact (vME d).injective heq
lemma nonzero_card_eq_histGet {m d : Nat} (hm : m * m < 1024)
   (B : Fin d -> Cell m -> ZMod 2) (colMask : Nat -> Nat -> Nat) (histVal : Nat)
   (hmask : ∀ c : Cell m, mVA d (colVec B c) = colMask c.1.val c.2.val)
   (hhist : pH m colMask = histVal) :
   (Finset.univ.filter (fun c : Cell m => colVec B c ≠ 0)).card =
     m * m - hG histVal 0 := by
 have h0 := mult_eq_histGet hm B colMask histVal hmask hhist 0
 have hz : mVA d (0 : Fin d -> ZMod 2) = 0 := vecMaskEquiv_zero d
 rw [hz] at h0
 have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cell m))) (p := fun c => colVec B c = 0)
 simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ne_eq] at htot ⊢
 omega
lemma colMask29_eq (c : Cell 29) :
   mVA 10 (colVec B29 c) = colMask29 c.1.val c.2.val := by
 apply Nat.eq_of_testBit_eq
 intro r
 rw [maskOfVecAux_testBit]
 simp only [colMask29]
 set lo := match m1D 9 c.1.val, m1D 9 c.2.val with
   | some a, some b => cmBA 9 8 bits9 a.val b.val
   | _, _ => 0
 set hi := match m1D 5 c.1.val, m1D 5 c.2.val with
   | some a, some b => cmBA 5 2 bits5 a.val b.val
   | _, _ => 0
 have hlo_lt : lo < 2 ^ 8 := by
   dsimp only [lo]
   cases m1D 9 c.1.val with
   | none => dsimp only; decide
   | some a =>
     cases m1D 9 c.2.val with
     | none => dsimp only; decide
     | some b => dsimp only; rw [colMaskOfBitsAux_eq]; exact maskOfVecAux_lt 8 _
 have hhi_lt : hi < 2 ^ 2 := by
   dsimp only [hi]
   cases m1D 5 c.1.val with
   | none => dsimp only; decide
   | some a =>
     cases m1D 5 c.2.val with
     | none => dsimp only; decide
     | some b => dsimp only; rw [colMaskOfBitsAux_eq]; exact maskOfVecAux_lt 2 _
 have hdisj : lo + 256 * hi = lo ||| (hi <<< 8) := by
   rw [Nat.add_comm, Nat.or_comm, show 256 * hi = 2 ^ 8 * hi by rfl,
       Nat.two_pow_add_eq_or_of_lt hlo_lt hi, Nat.shiftLeft_eq, mul_comm]
 rw [hdisj, Nat.testBit_or, Nat.testBit_shiftLeft]
 by_cases hr8 : r < 8
 . have hr10 : r < 10 := by omega
   have hnot : ¬ (8 ≤ r) := by omega
   simp only [hr10, dite_true, hnot, decide_false, Bool.false_and, Bool.or_false, colVec, B29, hr8, mL]
   dsimp only [lo]
   cases h1 : m1D 9 c.1.val with
   | none => simp
   | some a =>
     cases h2 : m1D 9 c.2.val with
     | none => simp
     | some b =>
       dsimp only
       rw [colMaskOfBitsAux_eq, maskOfVecAux_testBit, dif_pos hr8]
 . by_cases hr10 : r < 10
   . have hge8 : 8 ≤ r := by omega
     have hlo_bit : lo.testBit r = false :=
       Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hge8))
     simp only [hr10, dite_true, hlo_bit, hge8, decide_true, Bool.true_and, Bool.false_or, colVec, B29, hr8, dite_false, mL]
     dsimp only [hi]
     cases h1 : m1D 5 c.1.val with
     | none => simp
     | some a =>
       cases h2 : m1D 5 c.2.val with
       | none => simp
       | some b =>
         dsimp only
         rw [colMaskOfBitsAux_eq, maskOfVecAux_testBit, dif_pos (by omega : r - 8 < 2)]
   . have hge8 : 8 ≤ r := by omega
     have hlo_bit : lo.testBit r = false :=
       Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hge8))
     have hhi_bit : hi.testBit (r - 8) = false :=
       Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
     simp [hr10, hlo_bit, hhi_bit]
lemma w0ValNat_mem_range (L : List (Nat × Nat))
   (hL : ∀ i < L.length, 1 ≤ (L.getD i (0, 3)).2 /\ (L.getD i (0, 3)).2 ≤ 5) (x : Nat) :
   1 ≤ w0ValNat L x /\ w0ValNat L x ≤ 5 := by
 induction L with
 | nil => simp [w0ValNat]
 | cons p rest ih =>
   simp only [w0ValNat]
   by_cases hxy : Nat.beq x p.1 = true
   . rw [if_pos hxy]
     simpa using hL 0 (by simp)
   . rw [if_neg hxy]
     exact ih (fun i hi => by simpa using hL (i + 1) (by simp; omega))
lemma w0ValNat_eq_three_of_not_mem (L : List (Nat × Nat)) (x : Nat)
   (hnot : ∀ i < L.length, (L.getD i (0, 3)).1 ≠ x) :
   w0ValNat L x = 3 := by
 induction L with
 | nil => rfl
 | cons p rest ih =>
   simp only [w0ValNat]
   have hne : Nat.beq x p.1 = false := by
     cases hb : Nat.beq x p.1
     . rfl
     . exfalso; exact hnot 0 (by simp) (Nat.beq_eq.mp hb).symm
   rw [if_neg (by rw [hne]; decide)]
   exact ih (fun i hi => by simpa using hnot (i + 1) (by simp; omega))
lemma w0ValNat_getD (L : List (Nat × Nat))
   (huniq : ∀ i < L.length, ∀ j < L.length, (L.getD i (0, 3)).1 = (L.getD j (0, 3)).1 -> i = j)
   (i : Nat) (hi : i < L.length) :
   w0ValNat L (L.getD i (0, 3)).1 = (L.getD i (0, 3)).2 := by
 induction L generalizing i with
 | nil => simp at hi
 | cons p rest ih =>
   cases i with
   | zero => simp [w0ValNat]
   | succ i =>
     simp only [List.getD_cons_succ, w0ValNat]
     have hne : Nat.beq (rest.getD i (0, 3)).1 p.1 = false := by
       cases hb : Nat.beq (rest.getD i (0, 3)).1 p.1
       . rfl
       . exfalso
         have heq := huniq (i + 1) hi 0 (by simp) (Nat.beq_eq.mp hb)
         omega
     rw [if_neg (by rw [hne]; decide)]
     exact ih (fun a ha b hb hab => by
       have := huniq (a + 1) (by simp; omega) (b + 1) (by simp; omega) (by simpa using hab)
       omega) i (by simp at hi; omega)
lemma w0SumShift_eq (d v : Nat) (L : List (Nat × Nat))
   (hL : ∀ i < L.length, 1 ≤ (L.getD i (0, 3)).2 /\ (L.getD i (0, 3)).2 ≤ 5) :
   (w0SumShift d v L : ℤ) =
     (∑ i : Fin L.length, (((L.getD i.val (0, 3)).2 : ℤ) - 3) * bC d v (L.getD i.val (0, 3)).1) +
     3 * (L.length : ℤ) := by
 induction L with
 | nil => simp [w0SumShift]
 | cons p rest ih =>
   simp only [w0SumShift, List.length_cons, Nat.cast_add, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
     List.getD_cons_zero, List.getD_cons_succ]
   have hp := hL 0 (by simp)
   simp only [List.getD_cons_zero] at hp
   have ih' := ih (fun i hi => by simpa using hL (i + 1) (by simp; omega))
   rw [ih']
   simp only [bC]
   by_cases hb : bD d v p.1 = true
   . rw [if_pos hb, if_pos hb]
     have hp6 : p.2 ≤ 6 := by omega
     zify [hp6]; ring
   . rw [if_neg hb, if_neg hb]; push_cast; ring
lemma checkW0ListBoundsOnly_sound {d histVal : Nat} {L : List (Nat × Nat)}
   (hok : checkW0ListBoundsOnly d histVal L = true) :
   (∀ x : Fin d -> ZMod 2, x ≠ 0 →
     |w0Lookup L (mVA d x)| ≤ (hG histVal (mVA d x) : ℤ)) ∧
   (∀ x : Fin d -> ZMod 2, x ≠ 0 →
     Even ((hG histVal (mVA d x) : ℤ) - w0Lookup L (mVA d x))) := by
 simp only [checkW0ListBoundsOnly, Bool.and_eq_true, listAllIdx_iff] at hok
 rcases hok with ⟨_, hall_x⟩
 have hmain : ∀ x : Fin d -> ZMod 2, x ≠ 0 →
     let m := hG histVal (mVA d x)
     let v := w0ValNat L (mVA d x)
     |((v : ℤ) - 3)| ≤ (m : ℤ) /\ Even ((m : ℤ) - ((v : ℤ) - 3)) := by
   intro x hx
   have hlt := maskOfVecAux_lt d x
   have hx_ne : mVA d x ≠ 0 := by
     intro hz; apply hx
     exact (vME d).injective (Fin.ext (by rw [vecMaskEquiv_zero]; exact hz))
   have h1 := hall_x (mVA d x) hlt
   simp only [Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.ble_eq] at h1
   rcases h1 with hz | ⟨hle, hpar⟩
   . exact absurd hz hx_ne
   . refine ⟨?_, ?_⟩
     . by_cases hv3 : w0ValNat L (mVA d x) ≤ 3
       . simp only [hv3, ite_true] at hle
         rw [abs_of_nonpos (by omega)]; omega
       . simp only [hv3, ite_false] at hle
         rw [abs_of_nonneg (by omega)]; omega
     . exact ⟨((hG histVal (mVA d x) : ℤ) - ((w0ValNat L (mVA d x) : ℤ) - 3)) / 2, by omega⟩
 exact ⟨fun x hx => (hmain x hx).1, fun x hx => (hmain x hx).2⟩
lemma checkW0List_sound {d D histVal : Nat} {L : List (Nat × Nat)}
   (hok : checkW0List d D histVal L = true) :
   (∀ x : Fin d -> ZMod 2, x ≠ 0 →
     |w0Lookup L (mVA d x)| ≤ (hG histVal (mVA d x) : ℤ)) ∧
   (∀ x : Fin d -> ZMod 2, x ≠ 0 →
     Even ((hG histVal (mVA d x) : ℤ) - w0Lookup L (mVA d x))) ∧
   (∀ v : Fin d -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2), w0Lookup L (mVA d x) * chi v x ≤ (D : ℤ)) := by
 simp only [checkW0List, Bool.and_eq_true, listAllIdx_iff] at hok
 rcases hok with ⟨⟨hL_ok, hall_x⟩, hall_v⟩
 have hbo : checkW0ListBoundsOnly d histVal L = true := by
   simp only [checkW0ListBoundsOnly, Bool.and_eq_true, listAllIdx_iff]
   exact ⟨hL_ok, hall_x⟩
 obtain ⟨hb, hp⟩ := checkW0ListBoundsOnly_sound hbo
 refine ⟨hb, hp, ?_⟩
 have hL_range : ∀ i < L.length, 1 ≤ (L.getD i (0, 3)).2 /\ (L.getD i (0, 3)).2 ≤ 5 := by
   intro i hi; have h1 := hL_ok i hi
   simp only [Nat.ble_eq] at h1
   exact ⟨h1.1.1.2, h1.1.2⟩
 have hL_xlt : ∀ i < L.length, 0 < (L.getD i (0, 3)).1 /\ (L.getD i (0, 3)).1 < 2 ^ d := by
   intro i hi; have h1 := hL_ok i hi
   simp only [Nat.blt_eq] at h1
   exact ⟨h1.1.1.1.1, h1.1.1.1.2⟩
 have hL_uniq : ∀ i < L.length, ∀ j < L.length, (L.getD i (0, 3)).1 = (L.getD j (0, 3)).1 -> i = j := by
   intro i hi j hj hij
   have h2 := (hL_ok i hi).2 j hj
   simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h2
   rcases h2 with heq | hne
   . exact heq
   . exfalso; rw [hij] at hne; exact Bool.false_ne_true (hne.symm.trans (Nat.beq_eq.mpr rfl))
 intro v
 let vm := vME d v
 have hreidx : ∑ x ∈ Finset.univ.erase (0 : Fin d -> ZMod 2), w0Lookup L (mVA d x) * chi v x =
     ∑ y ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d)), w0Lookup L y.val * bC d vm.val y.val := by
   refine Finset.sum_bij (fun x _ => vME d x) ?_ ?_ ?_ ?_
   . intro x hx
     refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
     intro h0; apply (Finset.mem_erase.mp hx).1
     exact (vME d).injective (h0.trans (Fin.ext (vecMaskEquiv_zero d).symm))
   . intro x1 _ x2 _ h; exact (vME d).injective h
   . intro y hy
     refine ⟨(vME d).symm y, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, (vME d).apply_symm_apply y⟩
     intro h0; apply (Finset.mem_erase.mp hy).1
     have := congrArg (vME d) h0
     rw [(vME d).apply_symm_apply] at this
     exact this.trans (Fin.ext (vecMaskEquiv_zero d))
   . intro x _
     have hv_eq : v = vOM vm := ((vME d).symm_apply_apply v).symm
     have hx_eq : x = vOM (vME d x) := ((vME d).symm_apply_apply x).symm
     have hchi : chi v x = bC d vm.val (vME d x).val := by
       conv_lhs => rw [hv_eq, hx_eq]
       exact (bitChi_eq_chi vm (vME d x)).symm
     rw [hchi]; rfl
 rw [hreidx]
 let Lset : Finset (Fin (2 ^ d)) := Finset.univ.image (fun i : Fin L.length => ⟨(L.getD i.val (0, 3)).1, (hL_xlt i.val i.isLt).2⟩)
 have hLset_sub : Lset ⊆ Finset.univ.erase (⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d)) := by
   intro y hy
   rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
   refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
   intro h0; have := congrArg Fin.val h0; dsimp at this; have := (hL_xlt i.val i.isLt).1; omega
 have hLset_inj : Function.Injective (fun i : Fin L.length => (⟨(L.getD i.val (0, 3)).1, (hL_xlt i.val i.isLt).2⟩ : Fin (2 ^ d))) := by
   intro i j hij; exact Fin.ext (hL_uniq i.val i.isLt j.val j.isLt (congrArg Fin.val hij))
 have hout : ∀ y ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d)), y ∉ Lset →
     w0Lookup L y.val * bC d vm.val y.val = 0 := by
   intro y _ hyL
   have hnot : ∀ i < L.length, (L.getD i (0, 3)).1 ≠ y.val := by
     intro i hi heq; apply hyL
     exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext heq⟩
   simp [w0Lookup, w0ValNat_eq_three_of_not_mem L y.val hnot]
 rw [<- Finset.sum_subset hLset_sub hout, Finset.sum_image (fun _ _ _ _ h => hLset_inj h)]
 have hsum_eq : ∑ i : Fin L.length, w0Lookup L (L.getD i.val (0, 3)).1 * bC d vm.val (L.getD i.val (0, 3)).1 =
     ∑ i : Fin L.length, (((L.getD i.val (0, 3)).2 : ℤ) - 3) * bC d vm.val (L.getD i.val (0, 3)).1 := by
   apply Finset.sum_congr rfl; intro i _
   simp only [w0Lookup, w0ValNat_getD L hL_uniq i.val i.isLt]
 rw [hsum_eq]
 have hle := hall_v vm.val vm.isLt
 rw [Nat.ble_eq] at hle
 have hshift := w0SumShift_eq d vm.val L hL_range
 have hleZ : (w0SumShift d vm.val L : ℤ) ≤ ((D + 3 * L.length : Nat) : ℤ) := by exact_mod_cast hle
 push_cast at hleZ
 linarith
lemma bound_of_indep_cover (suppMask oddMask minLen : Nat) (hmin : 0 < minLen)
   (triples : List (List Nat × List Nat × List Nat))
   (hok : checkIndepCover suppMask oddMask minLen triples = true)
   (W : Nat -> ℤ)
   (hsupp : ∀ y < 256, suppMask.testBit y = false -> W y = 0)
   (hpar : ∀ y < 256, Even (W y - if oddMask.testBit y then 1 else 0))
   (hS : ∀ v < 256, (∑ y ∈ Finset.range 256, W y * bC 8 v y) ≤ 6) :
   ∀ x < 256, suppMask.testBit x = true -> |W x| ≤ 7 - (minLen : ℤ) := by
 simp only [checkIndepCover, Bool.and_eq_true, List.all_eq_true, listAllIdx_iff] at hok
 rcases hok with ⟨htriples, hcov⟩
 intro x hx hsup
 have hodd_ge1 : ∀ y < 256, oddMask.testBit y = true -> (1 : ℤ) ≤ |W y| := by
   intro y hy hodd
   have hp := hpar y hy
   simp only [hodd, ite_true] at hp
   rcases hp with ⟨r, hr⟩
   by_cases hw : W y ≥ 0
   . rw [abs_of_nonneg hw]; omega
   . rw [abs_of_neg (by omega)]; omega
 have h1 := hcov x hx
 simp only [Bool.or_eq_true, Bool.not_eq_true', hsup, List.any_eq_true] at h1
 rcases h1 with hfalse | ⟨t, ht_mem, ht_hit⟩
 . cases hfalse
 . have ht_ok := htriples t ht_mem
   simp only [Nat.ble_eq] at ht_ok
   rcases ht_ok with ⟨⟨ht_ind, ht_len⟩, ht_odd_tail⟩
   have hbound := indep_triple_sound suppMask t.1 t.2.1 t.2.2 ht_ind W hsupp hS
   have hS_lt : ∀ i : Fin t.1.length, t.1.getD i.val 0 < 256 := by
     intro i
     simp only [checkIndepTriple, Bool.and_eq_true, listAllIdx_iff] at ht_ind
     have hi := ht_ind.1.1.2 i.val i.isLt
     simp only [Nat.blt_eq] at hi
     exact hi.1.1.1
   simp only [Bool.and_eq_true, Nat.beq_eq, listAnyIdx_iff] at ht_hit
   rcases ht_hit with hx0 | ⟨⟨hx_odd, h0_odd⟩, ⟨i0, hi0, hxi0⟩⟩
   . have h0lt : 0 < t.1.length := by omega
     have hsplit : ∑ i : Fin t.1.length, |W (t.1.getD i.val 0)| =
         |W x| + ∑ i ∈ Finset.univ.erase (⟨0, h0lt⟩ : Fin t.1.length), |W (t.1.getD i.val 0)| := by
       rw [<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, h0lt⟩ : Fin t.1.length)), hx0]
     have htail : ((t.1.length - 1 : Nat) : ℤ) ≤
         ∑ i ∈ Finset.univ.erase (⟨0, h0lt⟩ : Fin t.1.length), |W (t.1.getD i.val 0)| := by
       have h1 : ∑ _i ∈ Finset.univ.erase (⟨0, h0lt⟩ : Fin t.1.length), (1 : ℤ) ≤
           ∑ i ∈ Finset.univ.erase (⟨0, h0lt⟩ : Fin t.1.length), |W (t.1.getD i.val 0)| := by
         apply Finset.sum_le_sum; intro i hi
         have hne0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
         have hodd_i := ht_odd_tail i.val i.isLt
         simp only [Bool.or_eq_true, Nat.beq_eq] at hodd_i
         rcases hodd_i with h0 | hodd_i
         . exact absurd h0 hne0
         . exact hodd_ge1 (t.1.getD i.val 0) (hS_lt i) hodd_i
       simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
         Finset.card_univ, Fintype.card_fin] at h1
       exact h1
     omega
   . let ifin : Fin t.1.length := ⟨i0, hi0⟩
     have hsplit : ∑ i : Fin t.1.length, |W (t.1.getD i.val 0)| =
         |W x| + ∑ i ∈ Finset.univ.erase ifin, |W (t.1.getD i.val 0)| := by
       rw [<- Finset.add_sum_erase _ _ (Finset.mem_univ ifin), hxi0]
     have htail : ((t.1.length - 1 : Nat) : ℤ) ≤
         ∑ i ∈ Finset.univ.erase ifin, |W (t.1.getD i.val 0)| := by
       have h1 : ∑ _i ∈ Finset.univ.erase ifin, (1 : ℤ) ≤
           ∑ i ∈ Finset.univ.erase ifin, |W (t.1.getD i.val 0)| := by
         apply Finset.sum_le_sum; intro i _
         by_cases hi_zero : i.val = 0
         . rw [hi_zero]; exact hodd_ge1 (t.1.getD 0 0) (by simpa [hi_zero] using hS_lt i) h0_odd
         . have hodd_i := ht_odd_tail i.val i.isLt
           simp only [Bool.or_eq_true, Nat.beq_eq] at hodd_i
           rcases hodd_i with h0 | hodd_i
           . exact absurd h0 hi_zero
           . exact hodd_ge1 (t.1.getD i.val 0) (hS_lt i) hodd_i
       simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
         Finset.card_univ, Fintype.card_fin] at h1
       exact h1
     omega
lemma applyMat8Aux_lt_256 (M : Fin 8 -> Nat) (hM : ∀ i : Fin 8, M i < 256) (x : Nat) :
   ∀ k, applyMat8Aux M x k < 256
 | 0 => by simp [applyMat8Aux]
 | k + 1 => by
   simp only [applyMat8Aux]
   have ih := applyMat8Aux_lt_256 M hM x k
   split_ifs with hk hx
   . exact xor_lt_256 ih (hM ⟨k, hk⟩)
   . exact ih
   . exact ih
lemma applyMat8Aux_xor (M : Fin 8 -> Nat) (x y : Nat) :
   ∀ k, applyMat8Aux M (x ^^^ y) k = applyMat8Aux M x k ^^^ applyMat8Aux M y k
 | 0 => by simp [applyMat8Aux]
 | k + 1 => by
   simp only [applyMat8Aux, applyMat8Aux_xor M x y k, Nat.testBit_xor]
   by_cases hk : k < 8
   . simp only [hk, dite_true]
     apply Nat.eq_of_testBit_eq; intro b
     cases x.testBit k <;> cases y.testBit k <;>
       simp [Nat.testBit_xor, Bool.xor_comm, Bool.xor_left_comm]
   . simp [hk]
lemma applyMat8_xor (M : Fin 8 -> Nat) (x y : Nat) :
   aM8 M (x ^^^ y) = aM8 M x ^^^ aM8 M y :=
 applyMat8Aux_xor M x y 8
lemma applyMat8_unit (M : Fin 8 -> Nat) (j : Fin 8) :
   aM8 M (1 <<< j.val) = M j := by
 have haux : ∀ k ≤ 8, applyMat8Aux M (1 <<< j.val) k = if j.val < k then M j else 0 := by
   intro k hk
   induction k with
   | zero => simp [applyMat8Aux]
   | succ k ih =>
     simp only [applyMat8Aux, show k < 8 by omega, dite_true, ih (by omega)]
     have htb : (1 <<< j.val).testBit k = decide (j.val = k) := by
       rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
     rw [htb]
     by_cases hjk : j.val = k
     . subst hjk; simp
     . have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
       simp [hjk, hiff]
 simpa [aM8, j.isLt] using haux 8 le_rfl
lemma nat_eq_xor_bits8 (x : Nat) (hx : x < 256) :
   x = xorCombAux 8 (fun k => 1 <<< k) (fun k => x.testBit k) := by
 apply Nat.eq_of_testBit_eq; intro b
 have htb : ∀ m, (xorCombAux m (fun k => 1 <<< k) (fun k => x.testBit k)).testBit b =
     if b < m then x.testBit b else false := by
   intro m; induction m with
   | zero => simp [xorCombAux]
   | succ m ih =>
     simp only [xorCombAux, Nat.testBit_xor, ih]
     by_cases hbm : b = m
     . subst hbm
       have hlt : ¬ b < b := lt_irrefl b
       have hlt1 : b < b + 1 := Nat.lt_succ_self b
       simp only [hlt, hlt1, ite_false, ite_true, Bool.false_xor]
       cases h : x.testBit b
       . simp
       . simp [Nat.shiftLeft_eq]
     . have hiff : (b < m + 1) ↔ (b < m) := by omega
       have hbit : (if x.testBit m = true then 1 <<< m else 0).testBit b = false := by
         cases x.testBit m
         . simp
         . simp [Nat.shiftLeft_eq, Ne.symm hbm]
       simp [hiff, hbit]
 rw [htb 8]
 by_cases hb : b < 8
 . simp [hb]
 . simp only [hb, ite_false]
   exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2 ^ 8 from hx) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ b)))
lemma checkMat8Lin_sound (suppMask oddMask : Nat) (M Minv MT : Fin 8 -> Nat)
   (hok : checkMat8Lin suppMask oddMask M Minv MT = true) :
   (∀ x < 256, aM8 M x < 256) ∧
   (∀ x < 256, aM8 Minv x < 256) ∧
   (∀ v < 256, aM8 MT v < 256) ∧
   (∀ x < 256, aM8 Minv (aM8 M x) = x) ∧
   (∀ x < 256, aM8 M (aM8 Minv x) = x) ∧
   (∀ v < 256, ∀ y < 256, bD 8 v (aM8 Minv y) = bD 8 (aM8 MT v) y) ∧
   (∀ x < 256, suppMask.testBit (aM8 M x) = suppMask.testBit x) ∧
   (∀ x < 256, oddMask.testBit (aM8 M x) = oddMask.testBit x) := by
 simp only [checkMat8Lin, Bool.and_eq_true, listAllIdx_iff] at hok
 rcases hok with ⟨hlin, hpres⟩
 have hM_lt : ∀ i : Fin 8, M i < 256 := fun i => by
   have h := hlin i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, Nat.blt_eq] at h
   exact h.1.1.1.1.1
 have hMinv_lt : ∀ i : Fin 8, Minv i < 256 := fun i => by
   have h := hlin i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, Nat.blt_eq] at h
   exact h.1.1.1.1.2
 have hMT_lt : ∀ i : Fin 8, MT i < 256 := fun i => by
   have h := hlin i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, Nat.blt_eq] at h
   exact h.1.1.1.2
 have hMM : ∀ i : Fin 8, aM8 Minv (M i) = 1 <<< i.val := fun i => by
   have h := hlin i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, Nat.beq_eq] at h
   exact h.1.1.2
 have hMM' : ∀ i : Fin 8, aM8 M (Minv i) = 1 <<< i.val := fun i => by
   have h := hlin i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, Nat.beq_eq] at h
   exact h.1.2
 have hT : ∀ i j : Fin 8, (Minv j).testBit i.val = (MT i).testBit j.val := fun i j => by
   have h := hlin i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, listAllIdx_iff] at h
   have hj := h.2 j.val j.isLt
   simp only [j.isLt, dite_true, beq_iff_eq] at hj
   exact hj
 have hlin_id : ∀ (A B : Fin 8 -> Nat), (∀ i : Fin 8, aM8 A (B i) = 1 <<< i.val) →
     ∀ x < 256, aM8 A (aM8 B x) = x := by
   intro A B hAB x hx
   conv_lhs => rw [nat_eq_xor_bits8 x hx]
   conv_rhs => rw [nat_eq_xor_bits8 x hx]
   have haux : ∀ k ≤ 8, aM8 A (aM8 B (xorCombAux k (fun r => 1 <<< r) (fun r => x.testBit r))) =
       xorCombAux k (fun r => 1 <<< r) (fun r => x.testBit r) := by
     intro k hk; induction k with
     | zero => simp [xorCombAux, aM8, applyMat8Aux]
     | succ k ih =>
       simp only [xorCombAux, applyMat8_xor, ih (by omega)]
       congr 1
       by_cases htb : x.testBit k = true
       . rw [if_pos htb, applyMat8_unit B ⟨k, by omega⟩, hAB ⟨k, by omega⟩]
       . rw [if_neg htb, show aM8 B 0 = 0 from rfl]; rfl
   exact haux 8 le_rfl
 have hdot_sym : ∀ v y : Nat, bD 8 v y = bD 8 y v := by
   intro v y
   have haux : ∀ k, bitDotAux k v y = bitDotAux k y v := by
     intro k; induction k with
     | zero => rfl
     | succ k ih => simp [bitDotAux, ih, Bool.and_comm]
   exact haux 8
 have hdot_unit : ∀ (i : Fin 8) (y : Nat), bD 8 (1 <<< i.val) y = y.testBit i.val := by
   intro i y
   have haux : ∀ k ≤ 8, bitDotAux k (1 <<< i.val) y = if i.val < k then y.testBit i.val else false := by
     intro k hk; induction k with
     | zero => rfl
     | succ k ih =>
       rw [bitDotAux, ih (by omega), Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
       by_cases hik : i.val = k
       . rw [<- hik]; simp
       . have hne : i.val ≠ k := hik
         have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
         simp [hne, hiff]
   simpa [bD, i.isLt] using haux 8 le_rfl
 have hdot_adj : ∀ v < 256, ∀ y < 256, bD 8 v (aM8 Minv y) = bD 8 (aM8 MT v) y := by
   intro v hv y hy
   rw [nat_eq_xor_bits8 v hv, nat_eq_xor_bits8 y hy]
   have haux_v : ∀ kv ≤ 8, ∀ ky ≤ 8,
       bD 8 (xorCombAux kv (fun r => 1 <<< r) (fun r => v.testBit r))
         (aM8 Minv (xorCombAux ky (fun r => 1 <<< r) (fun r => y.testBit r))) =
       bD 8 (aM8 MT (xorCombAux kv (fun r => 1 <<< r) (fun r => v.testBit r)))
         (xorCombAux ky (fun r => 1 <<< r) (fun r => y.testBit r)) := by
     intro kv hkv; induction kv with
     | zero =>
       intro ky _
       have h0 : aM8 MT 0 = 0 := rfl
       simp [xorCombAux, h0, bitDot_zero_left]
     | succ kv ihv =>
       intro ky hky
       simp only [xorCombAux, applyMat8_xor, bitDot_xor_left, ihv (by omega) ky hky]
       congr 1
       by_cases hvk : v.testBit kv = true
       . rw [if_pos hvk, applyMat8_unit MT ⟨kv, by omega⟩]
         induction ky with
         | zero =>
           have h0 : aM8 Minv 0 = 0 := rfl
           simp [xorCombAux, h0, hdot_sym, bitDot_zero_left]
         | succ ky ihy =>
           simp only [xorCombAux, applyMat8_xor]
           rw [hdot_sym (1 <<< kv), bitDot_xor_left, hdot_sym _ (1 <<< kv), hdot_sym _ (1 <<< kv)]
           rw [hdot_sym (MT ⟨kv, by omega⟩), bitDot_xor_left, hdot_sym _ (MT ⟨kv, by omega⟩), hdot_sym _ (MT ⟨kv, by omega⟩)]
           rw [ihy (by omega)]
           congr 1
           by_cases hyk : y.testBit ky = true
           . rw [if_pos hyk, applyMat8_unit Minv ⟨ky, by omega⟩, hdot_unit ⟨kv, by omega⟩,
                 hdot_sym (MT ⟨kv, by omega⟩), hdot_unit ⟨ky, by omega⟩, hT ⟨kv, by omega⟩ ⟨ky, by omega⟩]
           . rw [if_neg hyk]
             have h0 : aM8 Minv 0 = 0 := rfl
             rw [h0, hdot_sym _ 0, hdot_sym _ 0, bitDot_zero_left, bitDot_zero_left]
       . rw [if_neg hvk]
         have h0 : aM8 MT 0 = 0 := rfl
         rw [h0, bitDot_zero_left, bitDot_zero_left]
   exact haux_v 8 le_rfl 8 le_rfl
 refine ⟨fun x _ => applyMat8Aux_lt_256 M hM_lt x 8,
         fun x _ => applyMat8Aux_lt_256 Minv hMinv_lt x 8,
         fun v _ => applyMat8Aux_lt_256 MT hMT_lt v 8,
         hlin_id Minv M hMM, hlin_id M Minv hMM', hdot_adj,
         fun x hx => beq_iff_eq.mp (hpres x hx).1,
         fun x hx => beq_iff_eq.mp (hpres x hx).2⟩
lemma sum_vec8_eq_range256 (W : (Fin 8 -> ZMod 2) -> ℤ) (v : Fin (2 ^ 8)) :
   ∑ x ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2), W x * chi (vOM v) x =
     ∑ x ∈ Finset.range 256, mkWn W x * bC 8 v.val x := by
 have h1 : ∑ x ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2), W x * chi (vOM v) x =
     ∑ y ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos 8⟩ : Fin (2 ^ 8)), W (vOM y) * bC 8 v.val y.val := by
   refine Finset.sum_bij (fun x _ => vME 8 x) ?_ ?_ ?_ ?_
   . intro x hx
     refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
     intro h0; apply (Finset.mem_erase.mp hx).1
     exact (vME 8).injective (h0.trans (Fin.ext (vecMaskEquiv_zero 8).symm))
   . intro x1 _ x2 _ h; exact (vME 8).injective h
   . intro y hy
     refine ⟨(vME 8).symm y, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, (vME 8).apply_symm_apply y⟩
     intro h0; apply (Finset.mem_erase.mp hy).1
     have := congrArg (vME 8) h0
     rw [(vME 8).apply_symm_apply] at this
     exact this.trans (Fin.ext (vecMaskEquiv_zero 8))
   . intro x _
     have hx : x = vOM (vME 8 x) := ((vME 8).symm_apply_apply x).symm
     have hchi : chi (vOM v) x = bC 8 v.val (vME 8 x).val := by
       conv_lhs => rw [hx]
       exact (bitChi_eq_chi v (vME 8 x)).symm
     rw [hchi]; exact congrArg (fun a => W a * bC 8 v.val (vME 8 x).val) hx
 rw [h1]
 have h2 : ∑ x ∈ Finset.range 256, mkWn W x * bC 8 v.val x =
     ∑ y : Fin (2 ^ 8), mkWn W y.val * bC 8 v.val y.val := by
   refine Finset.sum_bij (fun x hx => ⟨x, Finset.mem_range.mp hx⟩) ?_ ?_ ?_ ?_
   . intro _ _; exact Finset.mem_univ _
   . intro _ _ _ _ h; exact congrArg Fin.val h
   . intro y _; exact ⟨y.val, Finset.mem_range.mpr y.isLt, Fin.ext rfl⟩
   . intro _ _; rfl
 rw [h2, <- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.two_pow_pos 8⟩ : Fin (2 ^ 8)))]
 have h0 : mkWn W 0 = 0 := by simp [mkWn]
 rw [h0, zero_mul, zero_add]
 apply Finset.sum_congr rfl; intro y hy
 have hy0 : y.val ≠ 0 := fun h => (Finset.mem_erase.mp hy).1 (Fin.ext h)
 simp [mkWn, hy0]
lemma sum_range256_eq_cols {K : Nat} (cols : Fin K -> Nat) (suppMask : Nat)
   (hcols_lt : ∀ j : Fin K, cols j < 256)
   (hcols_inj : Function.Injective cols)
   (hcols_cover : ∀ x < 256, suppMask.testBit x = true -> ∃ j : Fin K, cols j = x)
   (W : Nat -> ℤ) (hsupp : ∀ x < 256, suppMask.testBit x = false -> W x = 0) (v : Nat) :
   ∑ x ∈ Finset.range 256, W x * bC 8 v x =
     ∑ j : Fin K, W (cols j) * bC 8 v (cols j) := by
 let Cset : Finset Nat := Finset.univ.image cols
 have hsub : Cset ⊆ Finset.range 256 := by
   intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
   exact Finset.mem_range.mpr (hcols_lt j)
 have hout : ∀ x ∈ Finset.range 256, x ∉ Cset -> W x * bC 8 v x = 0 := by
   intro x hx hxC
   rw [Finset.mem_range] at hx
   by_cases hsup : suppMask.testBit x = false
   . rw [hsupp x hx hsup, zero_mul]
   . have hsup_t : suppMask.testBit x = true := by cases h : suppMask.testBit x <;> simp_all
     obtain ⟨j, hj⟩ := hcols_cover x hx hsup_t
     exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩) hxC
 rw [<- Finset.sum_subset hsub hout, Finset.sum_image (fun _ _ _ _ h => hcols_inj h)]
lemma S_even_of_even_oddMask (oddMask : Nat)
   (heven_cnt : Even ((Finset.range 256).filter (fun x => oddMask.testBit x = true)).card)
   (W : Nat -> ℤ) (hpar : ∀ x < 256, Even (W x - if oddMask.testBit x then 1 else 0)) (v : Nat) :
   Even (∑ x ∈ Finset.range 256, W x * bC 8 v x) := by
 have hsumW : Even (∑ x ∈ Finset.range 256, W x) := by
   have hdiff : Even ((∑ x ∈ Finset.range 256, W x) -
       ((Finset.range 256).filter (fun x => oddMask.testBit x = true)).card) := by
     have hcard : (((Finset.range 256).filter (fun x => oddMask.testBit x = true)).card : ℤ) =
         ∑ x ∈ Finset.range 256, if oddMask.testBit x = true then (1 : ℤ) else 0 := by
       simp
     rw [hcard, <- Finset.sum_sub_distrib]
     exact Finset.even_sum _ (fun x hx => hpar x (Finset.mem_range.mp hx))
   rcases heven_cnt with ⟨a, ha⟩
   rcases hdiff with ⟨b, hb⟩
   exact ⟨(a : ℤ) + b, by omega⟩
 have hdiff2 : Even ((∑ x ∈ Finset.range 256, W x * bC 8 v x) - (∑ x ∈ Finset.range 256, W x)) := by
   rw [<- Finset.sum_sub_distrib]
   apply Finset.even_sum; intro x _
   simp only [bC]
   by_cases hb : bD 8 v x = true
   . rw [if_pos hb]; exact ⟨-W x, by ring⟩
   . rw [if_neg hb]; simp
 rcases hsumW with ⟨a, ha⟩
 rcases hdiff2 with ⟨b, hb⟩
 exact ⟨a + b, by omega⟩
lemma card_filter_range_eq_countP (n : Nat) (p : Nat -> Bool) :
   ((Finset.range n).filter (fun x => p x = true)).card = (List.range n).countP p := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append]
   by_cases h : p n = true
   . have hnm : n ∉ (Finset.range n).filter (fun x => p x = true) := by simp
     rw [if_pos h, Finset.card_insert_of_notMem hnm, ih]; simp [h]
   . simp [h, ih]
lemma specLaneMaskAux_lt (cols : Nat -> Nat) (v : Nat) :
   ∀ K, sLMA cols v K < 2 ^ (12 * K)
 | 0 => by simp [sLMA]
 | K + 1 => by
   have ih := specLaneMaskAux_lt cols v K
   simp only [sLMA, Nat.shiftLeft_eq, one_mul, show 12 * (K + 1) = 12 * K + 12 by omega, pow_add,
     show (2 : Nat) ^ 12 = 4096 by rfl]
   split_ifs <;> omega
lemma specLaneMaskAux_testBit (cols : Nat -> Nat) (v r : Nat) :
   ∀ K, (sLMA cols v K).testBit r =
     if r % 12 = 0 /\ r / 12 < K then bD 8 v (cols (r / 12)) else false
 | 0 => by simp [sLMA]
 | K + 1 => by
   have ih := specLaneMaskAux_testBit cols v r K
   have hlt := specLaneMaskAux_lt cols v K
   simp only [sLMA]
   by_cases hb : bD 8 v (cols K) = true
   . rw [if_pos hb]
     have hdisj : sLMA cols v K + (1 <<< (12 * K)) =
         sLMA cols v K ||| (1 <<< (12 * K)) := by
       rw [Nat.add_comm, Nat.or_comm, Nat.shiftLeft_eq, one_mul]
       simpa using Nat.two_pow_add_eq_or_of_lt hlt 1
     rw [hdisj, Nat.testBit_or, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
     by_cases hr : r = 12 * K
     . subst hr
       have h0 : (12 * K) % 12 = 0 := by omega
       have h1 : (12 * K) / 12 = K := by omega
       simp [h0, h1, hb]
     . have hne : 12 * K ≠ r := Ne.symm hr
       have hiff : (r % 12 = 0 /\ r / 12 < K + 1) ↔ (r % 12 = 0 /\ r / 12 < K) := by omega
       simp only [hne, decide_false, Bool.or_false, hiff]
   . rw [if_neg hb, add_zero, ih]
     by_cases hr : r = 12 * K
     . subst hr
       have h0 : (12 * K) % 12 = 0 := by omega
       have h1 : (12 * K) / 12 = K := by omega
       have hbf : bD 8 v (cols K) = false := by cases h : bD 8 v (cols K) <;> simp_all
       simp [h0, h1, hbf]
     . have hiff : (r % 12 = 0 /\ r / 12 < K + 1) ↔ (r % 12 = 0 /\ r / 12 < K) := by omega
       simp only [hiff]
lemma specLaneMaskAux_xor (cols : Nat -> Nat) (v1 v2 K : Nat) :
   sLMA cols (v1 ^^^ v2) K = sLMA cols v1 K ^^^ sLMA cols v2 K := by
 apply Nat.eq_of_testBit_eq; intro r
 rw [Nat.testBit_xor, specLaneMaskAux_testBit, specLaneMaskAux_testBit, specLaneMaskAux_testBit]
 split_ifs
 . exact bitDot_xor_left v1 v2 _
 . rfl
lemma nibble_laneMask_eq (cols : Nat -> Nat) (loM hiM : Nat -> Nat) (K : Nat)
   (hlo : ∀ a < 16, loM a = sLMA cols a K)
   (hhi : ∀ b < 16, hiM b = sLMA cols (b <<< 4) K)
   (v : Nat) (hv : v < 256) :
   loM (v &&& 15) ^^^ hiM (v >>> 4) = sLMA cols v K := by
 have hlo_lt : v &&& 15 < 16 := by
   rw [show (15 : Nat) = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
 have hhi_lt : v >>> 4 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
 have hv_eq : (v &&& 15) ^^^ ((v >>> 4) <<< 4) = v := by
   apply Nat.eq_of_testBit_eq; intro r
   rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
   by_cases hr4 : r < 4
   . have h15 : (15 : Nat).testBit r = true := by interval_cases r <;> decide
     have hnot : ¬ (4 ≤ r) := by omega
     simp [h15, hnot]
   . have h15 : (15 : Nat).testBit r = false :=
       Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
     have hge : 4 ≤ r := by omega
     simp [h15, hge, show 4 + (r - 4) = r by omega]
 rw [hlo _ hlo_lt, hhi _ hhi_lt, <- specLaneMaskAux_xor, hv_eq]
lemma brDec {K : Nat} (cols : Fin K -> Nat) (W : Nat -> ℤ)
   (lb ub j fl : Nat)
   (p1 : vBnd K cols lb (sL3 ub j fl) W -> False)
   (p2 : vBnd K cols (sL3 lb j (fl + 2)) ub W -> False)
   (hval : vBnd K cols lb ub W)
   (h1 : j < K := by decide)
   (h2 : ((lb >>> (3 * j)) &&& 7) ≤ fl := by decide)
   (h3 : fl + 2 ≤ ((ub >>> (3 * j)) &&& 7) := by decide)
   (h4 : ((lb >>> (3 * j)) &&& 7) &&& 1 = fl &&& 1 := by decide) : False :=
 branch_step cols W lb ub j fl h1 h2 h3 h4 p1 p2 hval
lemma ker5_ok : lAI 2 (fun r => if hr : r < 2 then checkKerBoard 5 (bits5 ⟨r, hr⟩) else false) = true := by decide +kernel
lemma piv5_ok : lAI 2 (fun r => lAI 2 (fun s => if hr : r < 2 then if hs : s < 2 then decide (bOB 5 2 bits5 ⟨r, hr⟩ (piv5 ⟨s, hs⟩) = if r = s then 1 else 0) else false else false)) = true := by decide +kernel
lemma hist5_eq : pH 5 (cmBA 5 2 bits5) = hist5Val := by decide +kernel
lemma ker4_ok : lAI 4 (fun r => if hr : r < 4 then checkKerBoard 4 (bits4 ⟨r, hr⟩) else false) = true := by decide +kernel
lemma piv4_ok : lAI 4 (fun r => lAI 4 (fun s => if hr : r < 4 then if hs : s < 4 then decide (bOB 4 4 bits4 ⟨r, hr⟩ (piv4 ⟨s, hs⟩) = if r = s then 1 else 0) else false else false)) = true := by decide +kernel
lemma hist4_eq : pH 4 (cmBA 4 4 bits4) = hist4Val := by decide +kernel
lemma ker11_ok : lAI 6 (fun r => if hr : r < 6 then checkKerBoard 11 (bits11 ⟨r, hr⟩) else false) = true := by decide +kernel
lemma piv11_ok : lAI 6 (fun r => lAI 6 (fun s => if hr : r < 6 then if hs : s < 6 then decide (bOB 11 6 bits11 ⟨r, hr⟩ (piv11 ⟨s, hs⟩) = if r = s then 1 else 0) else false else false)) = true := by decide +kernel
lemma hist11_eq : pH 11 (cmBA 11 6 bits11) = hist11Val := by decide +kernel
lemma ker9_ok : lAI 8 (fun r => if hr : r < 8 then checkKerBoard 9 (bits9 ⟨r, hr⟩) else false) = true := by decide +kernel
lemma piv9_ok : lAI 8 (fun r => lAI 8 (fun s => if hr : r < 8 then if hs : s < 8 then decide (bOB 9 8 bits9 ⟨r, hr⟩ (piv9 ⟨s, hs⟩) = if r = s then 1 else 0) else false else false)) = true := by decide +kernel
lemma hist9_eq : pH 9 (cmBA 9 8 bits9) = hist9Val := by decide +kernel
lemma ker16_ok : lAI 8 (fun r => if hr : r < 8 then checkKerBoard 16 (bits16 ⟨r, hr⟩) else false) = true := by decide +kernel
lemma piv16_ok : lAI 8 (fun r => lAI 8 (fun s => if hr : r < 8 then if hs : s < 8 then decide (bOB 16 8 bits16 ⟨r, hr⟩ (piv16 ⟨s, hs⟩) = if r = s then 1 else 0) else false else false)) = true := by decide +kernel
lemma hist16_eq : pH 16 (cmBA 16 8 bits16) = hist16Val := by decide +kernel
lemma piv29_ok : lAI 10 (fun r => lAI 10 (fun s => if hr : r < 10 then if hs : s < 10 then decide (B29 ⟨r, hr⟩ (piv29 ⟨s, hs⟩) = if r = s then 1 else 0) else false else false)) = true := by decide +kernel
lemma hist29_eq : pH 29 colMask29 = hist29Val := by decide +kernel
lemma m5_even_ok : lAI 4 (fun x => Nat.beq x 0 || Nat.beq (hG hist5Val x % 2) 0) = true := by decide +kernel
lemma m11_even_ok : lAI 64 (fun x => Nat.beq x 0 || Nat.beq (hG hist11Val x % 2) 0) = true := by decide +kernel
lemma m4_w0_ok : checkW0List 4 2 hist4Val w0List4 = true := by decide +kernel
lemma m4_odd_sum_ok : (Nat.beq (((List.range 16).filter (fun x => !Nat.beq x 0 && Nat.beq (hG hist4Val x % 2) 1)).length % 2) 0 && Nat.beq (hG hist4Val 2 % 2) 1) = true := by decide +kernel
lemma m9_w0_ok : checkW0List 8 8 hist9Val w0List9 = true := by decide +kernel
lemma m16_w0_ok : checkW0List 8 8 hist16Val w0List16 = true := by decide +kernel
lemma m29_w0_ok : checkW0ListBoundsOnly 10 hist29Val w0List9 = true := by decide +kernel
lemma m29_proj_ok : lAI 256 (fun x => Nat.beq x 0 || ((!Nat.beq (hG hist9Val x) 0 || Nat.beq (hG hist29Val x) 0) && Nat.beq ((hG hist29Val x + hG hist9Val x) % 2) 0)) = true := by decide +kernel
lemma m9_meta_ok :
   (lAI 256 (fun x =>
     Nat.beq x 0 ||
     ((!Nat.beq (hG hist9Val x) 0 == sM9.testBit x) &&
      (Nat.beq (hG hist9Val x % 2) 1 == oM9.testBit x))) &&
   !sM9.testBit 0 && !oM9.testBit 0 &&
   lAI 55 (fun i => Nat.blt (c9N i) 256 && sM9.testBit (c9N i) &&
     lAI 55 (fun j => Nat.beq i j || !Nat.beq (c9N i) (c9N j))) &&
   lAI 256 (fun x => !sM9.testBit x || lAny 55 (fun j => Nat.beq (c9N j) x)) &&
   lAI 16 (fun a => Nat.beq (loMask9 a) (sLMA c9N a 55)) &&
   lAI 16 (fun b => Nat.beq (hiMask9 b) (sLMA c9N (b <<< 4) 55)) &&
   lAI 8 (fun i => if hi : i < 8 then Nat.blt (dual9 ⟨i, hi⟩) 256 &&
     lAI 8 (fun j => if hj : j < 8 then bD 8 (dual9 ⟨i, hi⟩) (basis9 ⟨j, hj⟩) == Nat.beq i j else false) else false) &&
   Nat.beq ((List.range 256).countP (fun x => oM9.testBit x)) 32) = true := by decide +kernel
lemma m9_indep_ok : checkIndepCover sM9 oM9 5 indep9 = true := by decide +kernel
lemma m9_init_bounds_ok :
   lAI 55 (fun j =>
     let lj := (0x8a48a49244a45148c28925148a88a309461509864 >>> (3 * j)) &&& 7
     let uj := (0x12c92c92496c96592cb2db6592c92cb2d96592d964 >>> (3 * j)) &&& 7
     let x := c9N j
     let isOdd := oM9.testBit x
     let isBas := lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis9 ⟨i, hi⟩) x else false)
     Nat.ble lj 6 && Nat.ble uj 6 &&
     (if isOdd then
       (if isBas then Nat.beq lj 4 && Nat.beq uj 4 else Nat.beq lj 2 && Nat.beq uj 4)
      else Nat.beq lj 1 && Nat.beq uj 5)) = true := by decide +kernel
lemma m16_meta_ok :
   (lAI 256 (fun x =>
     Nat.beq x 0 ||
     ((!Nat.beq (hG hist16Val x) 0 == sM16.testBit x) &&
      (Nat.beq (hG hist16Val x % 2) 1 == oM16.testBit x))) &&
   !sM16.testBit 0 && !oM16.testBit 0 &&
   lAI 60 (fun i => Nat.blt (c16N i) 256 && sM16.testBit (c16N i) &&
     lAI 60 (fun j => Nat.beq i j || !Nat.beq (c16N i) (c16N j))) &&
   lAI 256 (fun x => !sM16.testBit x || lAny 60 (fun j => Nat.beq (c16N j) x)) &&
   lAI 16 (fun a => Nat.beq (loMask16 a) (sLMA c16N a 60)) &&
   lAI 16 (fun b => Nat.beq (hiMask16 b) (sLMA c16N (b <<< 4) 60)) &&
   lAI 8 (fun i => if hi : i < 8 then Nat.blt (dual16 ⟨i, hi⟩) 256 &&
     lAI 8 (fun j => if hj : j < 8 then bD 8 (dual16 ⟨i, hi⟩) (basis16 ⟨j, hj⟩) == Nat.beq i j else false) else false) &&
   Nat.beq ((List.range 256).countP (fun x => oM16.testBit x)) 32) = true := by decide +kernel
lemma m16_indep_ok : checkIndepCover sM16 oM16 4 indep16 = true := by decide +kernel
lemma m16_d4_ok :
   (lAI 8 (fun g => if hg : g < 8 then checkMat8Lin sM16 oM16 (d4M ⟨g, hg⟩) (d4Minv ⟨g, hg⟩) (d4MT ⟨g, hg⟩) else false) &&
   lAI 256 (fun x => !oM16.testBit x ||
     lAny 8 (fun g => if hg : g < 8 then
       Nat.beq (aM8 (d4M ⟨g, hg⟩) 1) x || Nat.beq (aM8 (d4M ⟨g, hg⟩) 2) x ||
       Nat.beq (aM8 (d4M ⟨g, hg⟩) 5) x || Nat.beq (aM8 (d4M ⟨g, hg⟩) 17) x
     else false))) = true := by decide +kernel
lemma m16_r1_meta_ok :
   (lAI 8 (fun i => if hi : i < 8 then Nat.blt (dual16_r1 ⟨i, hi⟩) 256 &&
     lAI 8 (fun j => if hj : j < 8 then bD 8 (dual16_r1 ⟨i, hi⟩) (basis16_r1 ⟨j, hj⟩) == Nat.beq i j else false) else false) &&
   Nat.beq (basis16_r1 ⟨0, by decide⟩) 1 &&
   lAI 60 (fun j =>
     let lj := (0x9001200049209061009209044040021208244309866 >>> (3 * j)) &&& 7
     let uj := (0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 >>> (3 * j)) &&& 7
     let x := c16N j
     let isOdd := oM16.testBit x
     let isBas := lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis16_r1 ⟨i, hi⟩) x else false)
     Nat.ble lj 6 && Nat.ble uj 6 &&
     (if Nat.beq x 1 then Nat.beq lj 6 && Nat.beq uj 6
      else if isOdd then
       (if isBas then Nat.beq lj 4 && Nat.beq uj 6 else Nat.beq lj 0 && Nat.beq uj 6)
      else Nat.beq lj 1 && Nat.beq uj 5))) = true := by decide +kernel
lemma m16_r2_meta_ok :
   (lAI 8 (fun i => if hi : i < 8 then Nat.blt (dual16_r2 ⟨i, hi⟩) 256 &&
     lAI 8 (fun j => if hj : j < 8 then bD 8 (dual16_r2 ⟨i, hi⟩) (basis16_r2 ⟨j, hj⟩) == Nat.beq i j else false) else false) &&
   Nat.beq (basis16_r2 ⟨0, by decide⟩) 2 &&
   lAI 60 (fun j =>
     let lj := (0x9001200049209061009209044040021208244309874 >>> (3 * j)) &&& 7
     let uj := (0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 >>> (3 * j)) &&& 7
     let x := c16N j
     let isOdd := oM16.testBit x
     let isBas := lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis16_r2 ⟨i, hi⟩) x else false)
     Nat.ble lj 6 && Nat.ble uj 6 &&
     (if Nat.beq x 2 then Nat.beq lj 6 && Nat.beq uj 6
      else if isOdd then
       (if isBas then Nat.beq lj 4 && Nat.beq uj 6 else Nat.beq lj 0 && Nat.beq uj 6)
      else Nat.beq lj 1 && Nat.beq uj 5))) = true := by decide +kernel
lemma m16_r5_meta_ok :
   (lAI 8 (fun i => if hi : i < 8 then Nat.blt (dual16_r5 ⟨i, hi⟩) 256 &&
     lAI 8 (fun j => if hj : j < 8 then bD 8 (dual16_r5 ⟨i, hi⟩) (basis16_r5 ⟨j, hj⟩) == Nat.beq i j else false) else false) &&
   Nat.beq (basis16_r5 ⟨0, by decide⟩) 5 &&
   lAI 60 (fun j =>
     let lj := (0x9001200049209061009209044040021208244309c64 >>> (3 * j)) &&& 7
     let uj := (0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 >>> (3 * j)) &&& 7
     let x := c16N j
     let isOdd := oM16.testBit x
     let isBas := lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis16_r5 ⟨i, hi⟩) x else false)
     Nat.ble lj 6 && Nat.ble uj 6 &&
     (if Nat.beq x 5 then Nat.beq lj 6 && Nat.beq uj 6
      else if isOdd then
       (if isBas then Nat.beq lj 4 && Nat.beq uj 6 else Nat.beq lj 0 && Nat.beq uj 6)
      else Nat.beq lj 1 && Nat.beq uj 5))) = true := by decide +kernel
lemma m16_r17_meta_ok :
   (lAI 8 (fun i => if hi : i < 8 then Nat.blt (dual16_r17 ⟨i, hi⟩) 256 &&
     lAI 8 (fun j => if hj : j < 8 then bD 8 (dual16_r17 ⟨i, hi⟩) (basis16_r17 ⟨j, hj⟩) == Nat.beq i j else false) else false) &&
   Nat.beq (basis16_r17 ⟨0, by decide⟩) 17 &&
   lAI 60 (fun j =>
     let lj := (0x9001200049209061009209044040021208270309864 >>> (3 * j)) &&& 7
     let uj := (0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 >>> (3 * j)) &&& 7
     let x := c16N j
     let isOdd := oM16.testBit x
     let isBas := lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis16_r17 ⟨i, hi⟩) x else false)
     Nat.ble lj 6 && Nat.ble uj 6 &&
     (if Nat.beq x 17 then Nat.beq lj 6 && Nat.beq uj 6
      else if isOdd then
       (if isBas then Nat.beq lj 4 && Nat.beq uj 6 else Nat.beq lj 0 && Nat.beq uj 6)
      else Nat.beq lj 1 && Nat.beq uj 5))) = true := by decide +kernel
lemma m16_main_bounds_ok :
   lAI 60 (fun j =>
     let lj := (0x48949129244930945148928945446451130a262289454 >>> (3 * j)) &&& 7
     let uj := (0x92d925b2496db2d96592db2d964964925b2cb64b2d964 >>> (3 * j)) &&& 7
     let x := c16N j
     let isOdd := oM16.testBit x
     let isBas := lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis16 ⟨i, hi⟩) x else false)
     Nat.ble lj 6 && Nat.ble uj 6 &&
     (if isOdd then
       (if isBas then Nat.beq lj 4 && Nat.beq uj 4 else Nat.beq lj 2 && Nat.beq uj 4)
      else Nat.beq lj 1 && Nat.beq uj 5)) = true := by decide +kernel
lemma ok_c_m9_0 : Nat.blt 0 (chkCS 55 lM9 32 0x8a48a49244a45148c28925148a88a309461509864 0x12c52c92496c96592cb2db6592c92cb2d96552d964 c_m9_0) = true := by decide +kernel
lemma ok_c_m9_1 : Nat.blt 0 (chkCS 55 lM9 32 0x8a88a49244a45148c28925148a88a309461509864 0x12c92c92496c95592cb2db6592c92cb2d96552d964 c_m9_1) = true := by decide +kernel
lemma ok_c_m9_2 : Nat.blt 0 (chkCS 55 lM9 32 0x8a88a49244a46148c28925148a88a309461509864 0x12c92c92496c96592cb2db6592c92cb2d96552d964 c_m9_2) = true := by decide +kernel
lemma ok_c_m9_3 : Nat.blt 0 (chkCS 55 lM9 32 0x8a48a49244a45148c28925148a88a309461909864 0x12c52c92496c96592cb2db6592c92cb2d96592d964 c_m9_3) = true := by decide +kernel
lemma ok_c_m9_4 : Nat.blt 0 (chkCS 55 lM9 32 0x8a88a49244a45148c28925148a88a309461909864 0x12c92c92496c96592cb2db6592c92cb2d96592d964 c_m9_4) = true := by decide +kernel
lemma ok_c_m16_r1 : Nat.blt 0 (chkCS 60 lM16 32 0x9001200049209061009209044040021208244309866 0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 c_m16_r1) = true := by decide +kernel
lemma ok_c_m16_r2 : Nat.blt 0 (chkCS 60 lM16 32 0x9001200049209061009209044040021208244309874 0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 c_m16_r2) = true := by decide +kernel
lemma ok_c_m16_r5 : Nat.blt 0 (chkCS 60 lM16 32 0x9001200049209061009209044040021208244309c64 0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 c_m16_r5) = true := by decide +kernel
lemma ok_c_m16_r17 : Nat.blt 0 (chkCS 60 lM16 32 0x9001200049209061009209044040021208270309864 0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 c_m16_r17) = true := by decide +kernel
lemma ok_c_m16_m_0 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930945148928945446451130a262289454 0x92d925b2496db2b96592db2d954964925b2ab64b0d964 c_m16_m_0) = true := by decide +kernel
lemma ok_c_m16_m_1 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930945148928945446451130c262289454 0x92d925b2496db2b96592db2d954964925b2cb64b0d964 c_m16_m_1) = true := by decide +kernel
lemma ok_c_m16_m_2 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930945148928946446451130a262289454 0x92d925b2496db2b96592db2d964964925b2cb64b0d964 c_m16_m_2) = true := by decide +kernel
lemma ok_c_m16_m_3 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930d45148928945446451130a262289454 0x92d925b2296db2d96552db2d964964925b2cb64b0d964 c_m16_m_3) = true := by decide +kernel
lemma ok_c_m16_m_4 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129444930d45148928945446451130a262289454 0x92d925b2496db2d96552db2d964964925b2cb64b0d964 c_m16_m_4) = true := by decide +kernel
lemma ok_c_m16_m_5 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930d45188928945446451130a262289454 0x92d925b2496db2d96592db2d954964925b2cb64b0d964 c_m16_m_5) = true := by decide +kernel
lemma ok_c_m16_m_6 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930d45188928946446451130a262289454 0x92d925b2496db2d96592db2d964964925b2cb64b0d964 c_m16_m_6) = true := by decide +kernel
lemma ok_c_m16_m_7 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930945148928945446451130a262299454 0x8ad915b2496db2b55552db2d964964925b2cb64aad964 c_m16_m_7) = true := by decide +kernel
lemma ok_c_m16_m_8 : Nat.blt 0 (chkCS 60 lM16 32 0x50949129244930945148928945446451130a262299454 0x92d915b2496db2b55552db2d964964925b2cb64aad964 c_m16_m_8) = true := by decide +kernel
lemma ok_c_m16_m_9 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930945188928945446451130a262299454 0x8ad915b2496db2b55592db2d964964925b2cb64aad964 c_m16_m_9) = true := by decide +kernel
lemma ok_c_m16_m_10 : Nat.blt 0 (chkCS 60 lM16 32 0x50949129244930945188928945446451130a262299454 0x92d915b1496db2b55592db2d964964925b2cb64aad954 c_m16_m_10) = true := by decide +kernel
lemma ok_c_m16_m_11 : Nat.blt 0 (chkCS 60 lM16 32 0x5094912a244930945188928945446451130a262299454 0x92d915b2496db2b55592db2d964964925b2cb64aad954 c_m16_m_11) = true := by decide +kernel
lemma ok_c_m16_m_12 : Nat.blt 0 (chkCS 60 lM16 32 0x50949129244930945188928945446451130a262299464 0x92d915b2496db2b55592db2d964964925b2cb64aad964 c_m16_m_12) = true := by decide +kernel
lemma ok_c_m16_m_13 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930d45148928945446451130a262299454 0x92d915b2496db2d55592db2d964964925b2cb64aad964 c_m16_m_13) = true := by decide +kernel
lemma ok_c_m16_m_14 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930945148928945446451130a262319454 0x8ad915b2496db2b55592db2d964964925b2cb64b2d964 c_m16_m_14) = true := by decide +kernel
lemma ok_c_m16_m_15 : Nat.blt 0 (chkCS 60 lM16 32 0x50949129244930945148928945446451130a262319454 0x92d515b2456db2b55592db2d964964925b2cb64b2d964 c_m16_m_15) = true := by decide +kernel
lemma ok_c_m16_m_16 : Nat.blt 0 (chkCS 60 lM16 32 0x50989129244930945148928945446451130a262319454 0x92d915b2456db2b55592db2d964964925b2cb64b2d964 c_m16_m_16) = true := by decide +kernel
lemma ok_c_m16_m_17 : Nat.blt 0 (chkCS 60 lM16 32 0x50949129284930945148928945446451130a262319454 0x92d915b2496db2b55592db2d964964925b2cb64b2d964 c_m16_m_17) = true := by decide +kernel
lemma ok_c_m16_m_18 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930d45148928945446451130a262319454 0x92d915b2496db2d55592db2d964964925b2cb64b2d964 c_m16_m_18) = true := by decide +kernel
lemma ok_c_m16_m_19 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930985148928945446451130a262299454 0x92d915b2496db2d95592db2d964964925b2cb64b2d964 c_m16_m_19) = true := by decide +kernel
lemma ok_c_m16_m_20 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930946148928945446451130a262299454 0x92d915b2496db2d96592db2d964564925b2cb64b2d964 c_m16_m_20) = true := by decide +kernel
lemma ok_c_m16_m_21 : Nat.blt 0 (chkCS 60 lM16 32 0x48949129244930946148928945486451130a262299454 0x92d915b2496db2d96592db2d964964925b2cb64b2d964 c_m16_m_21) = true := by decide +kernel
lemma ok_c_m16_m_22 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a129244930945148928945446451130a262299454 0x8ad925aa496db2d56592daad954964925b2cb64b2d564 c_m16_m_22) = true := by decide +kernel
lemma ok_c_m16_m_23 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a129244930945148928945446451130a262299854 0x8ad925aa496db2d56592daad954964925b2cb64b2d964 c_m16_m_23) = true := by decide +kernel
lemma ok_c_m16_m_24 : Nat.blt 0 (chkCS 60 lM16 32 0x5094a129244930945148928945446451130a262299454 0x92d925aa496db2d56592daad954964925b2cb64b2d964 c_m16_m_24) = true := by decide +kernel
lemma ok_c_m16_m_25 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a131244930945148928945446451130a262299454 0x92d525b2496db2d56592daad954964925b2cb62aad964 c_m16_m_25) = true := by decide +kernel
lemma ok_c_m16_m_26 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a131244930945148928945446451130a262319454 0x92d525b2496db2d56592daad954964925b2cb62b2d964 c_m16_m_26) = true := by decide +kernel
lemma ok_c_m16_m_27 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a131244930945148928945446451130a264299454 0x92d525b2496db2d56592daad954964925b2cb64b2d964 c_m16_m_27) = true := by decide +kernel
lemma ok_c_m16_m_28 : Nat.blt 0 (chkCS 60 lM16 32 0x4898a131244930945148928945446451130a262299454 0x92d925b2496db2d56592daad954964925b2cb64b2d964 c_m16_m_28) = true := by decide +kernel
lemma ok_c_m16_m_29 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a129244930945148930945446451130a262299454 0x8ad925b2496db2d56592db2d954964925b2cb62aad964 c_m16_m_29) = true := by decide +kernel
lemma ok_c_m16_m_30 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a129244930945148930945446451130a262319454 0x8ad925b2496db2d56592db2d954964925b2cb62b2d964 c_m16_m_30) = true := by decide +kernel
lemma ok_c_m16_m_31 : Nat.blt 0 (chkCS 60 lM16 32 0x5094a129244930945148930945446451130a262299454 0x92d925b2496db2d56592db2d954964925b2cb62b2d964 c_m16_m_31) = true := by decide +kernel
lemma ok_c_m16_m_32 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a129244930945148930945446451130a264299454 0x92d925b2496db2d56592db2d954964925b2cb64b2d964 c_m16_m_32) = true := by decide +kernel
lemma ok_c_m16_m_33 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a129244930945148928946446451130a262299454 0x92d925b2496db2d56592db2d964964925b2cb64b2d964 c_m16_m_33) = true := by decide +kernel
lemma ok_c_m16_m_34 : Nat.blt 0 (chkCS 60 lM16 32 0x4894a129244930985148928945446451130a262299454 0x92d525b2496db2d96592db2d964964925b2cb64b2d964 c_m16_m_34) = true := by decide +kernel
lemma ok_c_m16_m_35 : Nat.blt 0 (chkCS 60 lM16 32 0x4898a129244930985148928945446451130a262299454 0x92d925b2496db2d96592db2d964964925b2cb64b2d964 c_m16_m_35) = true := by decide +kernel
lemma defect8_setup {m K : Nat} (hm : m * m < 1024)
   (bits : Fin 8 -> Nat) (histVal suppMask oddMask : Nat)
   (colsNat : Nat -> Nat) (cols : Fin K -> Nat) (hcols_def : ∀ j : Fin K, cols j = colsNat j.val)
   (loM hiM lm : Nat -> Nat) (hlm_def : ∀ v, lm v = loM (v &&& 15) ^^^ hiM (v >>> 4))
   (basis dual : Fin 8 -> Nat)
   (hhist : pH m (cmBA m 8 bits) = histVal)
   (hmeta : (lAI 256 (fun x =>
     Nat.beq x 0 ||
     ((!Nat.beq (hG histVal x) 0 == suppMask.testBit x) &&
      (Nat.beq (hG histVal x % 2) 1 == oddMask.testBit x))) &&
     !suppMask.testBit 0 && !oddMask.testBit 0 &&
     lAI K (fun i => Nat.blt (colsNat i) 256 && suppMask.testBit (colsNat i) &&
       lAI K (fun j => Nat.beq i j || !Nat.beq (colsNat i) (colsNat j))) &&
     lAI 256 (fun x => !suppMask.testBit x || lAny K (fun j => Nat.beq (colsNat j) x)) &&
     lAI 16 (fun a => Nat.beq (loM a) (sLMA colsNat a K)) &&
     lAI 16 (fun b => Nat.beq (hiM b) (sLMA colsNat (b <<< 4) K)) &&
     lAI 8 (fun i => if hi : i < 8 then Nat.blt (dual ⟨i, hi⟩) 256 &&
       lAI 8 (fun j => if hj : j < 8 then bD 8 (dual ⟨i, hi⟩) (basis ⟨j, hj⟩) == Nat.beq i j else false) else false) &&
     Nat.beq ((List.range 256).countP (fun x => oddMask.testBit x)) 32) = true)
   (W : (Fin 8 -> ZMod 2) -> ℤ)
   (hW_supp : ∀ x, x ≠ 0 -> (Finset.univ.filter (fun c : Cell m => colVec (bOB m 8 bits) c = x)).card = 0 -> W x = 0)
   (hW_par : ∀ x, x ≠ 0 -> Even (W x - ((Finset.univ.filter (fun c : Cell m => colVec (bOB m 8 bits) c = x)).card : ℤ)))
   (hall : ¬ ∃ v : Fin 8 -> ZMod 2, (8 : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2), W x * chi v x) :
   (∀ x < 256, suppMask.testBit x = false -> mkWn W x = 0) ∧
   (∀ x < 256, Even (mkWn W x - if oddMask.testBit x then 1 else 0)) ∧
   (∀ v < 256, (∑ x ∈ Finset.range 256, mkWn W x * bC 8 v x) ≤ 6) ∧
   (∀ j : Fin K, cols j < 256) ∧
   (∀ j : Fin K, suppMask.testBit (cols j) = true) ∧
   Function.Injective cols ∧
   (∀ x < 256, suppMask.testBit x = true -> ∃ j : Fin K, cols j = x) ∧
   (∀ v < 256, lm v = ∑ j : Fin K, (if bD 8 v (cols j) then 1 else 0) * 2 ^ (12 * j.val)) ∧
   (∀ i : Fin 8, dual i < 256) ∧
   (∀ i j : Fin 8, bD 8 (dual i) (basis j) = decide (i = j)) := by
 simp only [Bool.and_eq_true, listAllIdx_iff] at hmeta
 rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨hhist_m, _hsup0⟩, hodd0⟩, hcols_ok⟩, hcols_cov⟩, hlo_ok⟩, hhi_ok⟩, hdual_ok⟩, hodd_cnt⟩
 rw [Nat.beq_eq] at hodd_cnt
 have hmask : ∀ c : Cell m, mVA 8 (colVec (bOB m 8 bits) c) = cmBA m 8 bits c.1.val c.2.val :=
   fun c => (colMaskOfBitsAux_eq m 8 bits c.1 c.2).symm
 have hvec_mask : ∀ (x : Nat) (hx : x < 2 ^ 8), mVA 8 (vOM (⟨x, hx⟩ : Fin (2 ^ 8))) = x :=
   fun x hx => congrArg Fin.val ((vME 8).apply_symm_apply ⟨x, hx⟩)
 have hvec_ne : ∀ (x : Nat) (hx : x < 2 ^ 8), x ≠ 0 -> vOM (⟨x, hx⟩ : Fin (2 ^ 8)) ≠ 0 := by
   intro x hx hx0 hz; apply hx0
   have := congrArg (fun v => (vME 8 v).val) hz
   rw [vecMaskEquiv_zero] at this
   have h1 := hvec_mask x hx
   exact (h1.symm.trans this)
 have hWn_supp : ∀ x < 256, suppMask.testBit x = false -> mkWn W x = 0 := by
   intro x hx hsup
   by_cases hx0 : x = 0
   . simp [mkWn, hx0]
   . have hx' : x < 2 ^ 8 := hx
     rw [mkWn, dif_pos ⟨hx', hx0⟩]
     have hm1 := hhist_m x hx
     simp only [Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, beq_iff_eq] at hm1
     rcases hm1 with h0 | ⟨hsup_eq, _⟩
     . exact absurd h0 hx0
     . have hzero : hG histVal x = 0 := by
         rw [hsup] at hsup_eq
         cases hb : Nat.beq (hG histVal x) 0
         . simp [hb] at hsup_eq
         . exact Nat.beq_eq.mp hb
       apply hW_supp _ (hvec_ne x hx' hx0)
       rw [mult_eq_histGet hm _ _ histVal hmask hhist, hvec_mask x hx', hzero]
 have hWn_par : ∀ x < 256, Even (mkWn W x - if oddMask.testBit x then 1 else 0) := by
   intro x hx
   by_cases hx0 : x = 0
   . subst hx0; have h0 : oddMask.testBit 0 = false := by cases h : oddMask.testBit 0 <;> simp_all
     simp [mkWn, h0]
   . have hx' : x < 2 ^ 8 := hx
     rw [mkWn, dif_pos ⟨hx', hx0⟩]
     have hm1 := hhist_m x hx
     simp only [Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, beq_iff_eq] at hm1
     rcases hm1 with h0 | ⟨_, hodd_eq⟩
     . exact absurd h0 hx0
     . have hp := hW_par _ (hvec_ne x hx' hx0)
       rw [mult_eq_histGet hm _ _ histVal hmask hhist, hvec_mask x hx'] at hp
       rcases hp with ⟨r, hr⟩
       by_cases hodd : oddMask.testBit x = true
       . rw [if_pos hodd]
         have hm_odd : hG histVal x % 2 = 1 := Nat.beq_eq.mp (hodd_eq.trans hodd)
         exact ⟨r + (hG histVal x / 2 : Nat), by omega⟩
       . have hodd_f : oddMask.testBit x = false := by cases h : oddMask.testBit x <;> simp_all
         rw [if_neg (by rw [hodd_f]; decide)]
         have hm_ev : hG histVal x % 2 = 0 := by
           have : Nat.beq (hG histVal x % 2) 1 = false := hodd_eq.trans hodd_f
           have hne : hG histVal x % 2 ≠ 1 := fun h => by rw [Nat.beq_eq.mpr h] at this; cases this
           omega
         exact ⟨r + (hG histVal x / 2 : Nat), by omega⟩
 have hS6 : ∀ v < 256, (∑ x ∈ Finset.range 256, mkWn W x * bC 8 v x) ≤ 6 := by
   intro v hv
   have hlt8 : ∑ x ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2), W x * chi (vOM (⟨v, hv⟩ : Fin (2 ^ 8))) x < 8 :=
     lt_of_not_ge (fun h => hall ⟨vOM (⟨v, hv⟩ : Fin (2 ^ 8)), h⟩)
   rw [sum_vec8_eq_range256 W (⟨v, hv⟩ : Fin (2 ^ 8))] at hlt8
   dsimp only at hlt8
   have heven_cnt : Even ((Finset.range 256).filter (fun x => oddMask.testBit x = true)).card := by
     rw [card_filter_range_eq_countP, hodd_cnt]; exact ⟨16, rfl⟩
   rcases S_even_of_even_oddMask oddMask heven_cnt (mkWn W) hWn_par v with ⟨k, hk⟩
   omega
 have hcols_lt : ∀ j : Fin K, cols j < 256 := fun j => by
   rw [hcols_def j]; have h := hcols_ok j.val j.isLt
   simp only [Nat.blt_eq] at h; exact h.1.1
 have hcols_sup : ∀ j : Fin K, suppMask.testBit (cols j) = true := fun j => by
   rw [hcols_def j]; exact (hcols_ok j.val j.isLt).1.2
 have hcols_inj : Function.Injective cols := fun i j hij => by
   have hj := (hcols_ok i.val i.isLt).2 j.val j.isLt
   simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hj
   rcases hj with heq | hne
   . exact Fin.ext heq
   . exfalso; rw [hcols_def i, hcols_def j] at hij
     rw [hij] at hne; exact Bool.false_ne_true (hne.symm.trans (Nat.beq_eq.mpr rfl))
 have hcols_cov' : ∀ x < 256, suppMask.testBit x = true -> ∃ j : Fin K, cols j = x := by
   intro x hx hsup
   have h := hcols_cov x hx
   simp only [Bool.or_eq_true, Bool.not_eq_true', hsup, listAnyIdx_iff, Nat.beq_eq] at h
   rcases h with hf | ⟨j, hj, heq⟩
   . cases hf
   . exact ⟨⟨j, hj⟩, (hcols_def ⟨j, hj⟩).trans heq⟩
 have hlm : ∀ v < 256, lm v = ∑ j : Fin K, (if bD 8 v (cols j) then 1 else 0) * 2 ^ (12 * j.val) := by
   intro v hv
   rw [hlm_def v, nibble_laneMask_eq colsNat loM hiM K (fun a ha => Nat.beq_eq.mp (hlo_ok a ha))
     (fun b hb => Nat.beq_eq.mp (hhi_ok b hb)) v hv, specLaneMaskAux_eq_sum colsNat v K]
   apply Finset.sum_congr rfl; intro j _; rw [hcols_def j]
 have hdual_lt : ∀ i : Fin 8, dual i < 256 := fun i => by
   have h := hdual_ok i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, Nat.blt_eq] at h; exact h.1
 have hdual_dot : ∀ i j : Fin 8, bD 8 (dual i) (basis j) = decide (i = j) := fun i j => by
   have h := hdual_ok i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, listAllIdx_iff] at h
   have hj := h.2 j.val j.isLt
   simp only [j.isLt, dite_true, beq_iff_eq] at hj
   rw [hj]
   by_cases hij : i = j
   . subst hij; simp
   . have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
     have hf : Nat.beq i.val j.val = false := by
       cases hb : Nat.beq i.val j.val
       . rfl
       . exact absurd (Nat.beq_eq.mp hb) hne
     simp [hij, hf]
 exact ⟨hWn_supp, hWn_par, hS6, hcols_lt, hcols_sup, hcols_inj, hcols_cov', hlm, hdual_lt, hdual_dot⟩
lemma defect_m9 :
   ∀ W : (Fin 8 -> ZMod 2) -> ℤ,
     (∀ x, x ≠ 0 -> (Finset.univ.filter (fun c : Cell 9 => colVec (bOB 9 8 bits9) c = x)).card = 0 -> W x = 0) →
     (∀ x, x ≠ 0 -> Even (W x - ((Finset.univ.filter (fun c : Cell 9 => colVec (bOB 9 8 bits9) c = x)).card : ℤ))) →
     ∃ v : Fin 8 -> ZMod 2, (8 : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2), W x * chi v x := by
 intro W hW_supp hW_par
 by_contra hall
 obtain ⟨hWn_supp, hWn_par, hS6, hcols_lt, hcols_sup, hcols_inj, hcols_cov', hlm9, hdual_lt, hdual_dot⟩ :=
   defect8_setup (by decide) bits9 hist9Val sM9 oM9 c9N cols9 (fun _ => rfl)
     loMask9 hiMask9 lM9 (fun v => by simp [lM9, strictNat_eq]) basis9 dual9 hist9_eq m9_meta_ok W hW_supp hW_par hall
 have hbound := bound_of_indep_cover sM9 oM9 5 (by decide) indep9 m9_indep_ok (mkWn W) hWn_supp hWn_par hS6
 obtain ⟨W', hW'abs, hW'par, hW'zero, hW'pos, hW'S⟩ := sign_flip_wlog basis9 dual9 hdual_lt hdual_dot (mkWn W) hS6
 have hW'_supp : ∀ x < 256, sM9.testBit x = false -> W' x = 0 :=
   fun x hx hs => hW'zero x (hWn_supp x hx hs)
 have hS'_cols : ∀ v < 256, (∑ j : Fin 55, W' (cols9 j) * bC 8 v (cols9 j)) ≤ 6 := by
   intro v hv
   rw [<- sum_range256_eq_cols cols9 sM9 hcols_lt hcols_inj hcols_cov' W' hW'_supp v]
   exact hW'S v hv
 have hvb9 : vBnd 55 cols9 0x8a48a49244a45148c28925148a88a309461509864 0x12c92c92496c96592cb2db6592c92cb2d96592d964 W' := by
   intro j
   have hinit := (listAllIdx_iff 55 _).mp m9_init_bounds_ok j.val j.isLt
   simp only [Bool.and_eq_true, Nat.ble_eq] at hinit
   rcases hinit with ⟨⟨hl6, hu6⟩, hspec⟩
   have hxj_lt := hcols_lt j
   have hxj_sup := hcols_sup j
   have habs : |W' (cols9 j)| ≤ 2 := by rw [hW'abs]; have := hbound (cols9 j) hxj_lt hxj_sup; omega
   have hbd := abs_le.mp habs
   have hpar' : Even (W' (cols9 j) - if oM9.testBit (cols9 j) then 1 else 0) := by
     rcases hW'par (cols9 j) with ⟨a, ha⟩
     rcases hWn_par (cols9 j) hxj_lt with ⟨b, hb⟩
     exact ⟨a + b, by omega⟩
   refine ⟨hl6, hu6, ?_⟩
   by_cases hodd : oM9.testBit (cols9 j) = true
   . have hodd' : oM9.testBit (c9N j.val) = true := hodd
     simp only [hodd', ite_true] at hspec
     simp only [hodd, ite_true] at hpar'
     rcases hpar' with ⟨r, hr⟩
     by_cases hbas : lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis9 ⟨i, hi⟩) (c9N j.val) else false) = true
     . simp only [hbas, ite_true, Bool.and_eq_true, Nat.beq_eq] at hspec
       rcases (listAnyIdx_iff 8 _).mp hbas with ⟨i, hi, hbi⟩
       simp only [hi, dite_true, Nat.beq_eq] at hbi
       have hbi' : basis9 ⟨i, hi⟩ = cols9 j := hbi
       have hpos : 0 ≤ W' (cols9 j) := hbi' ▸ hW'pos ⟨i, hi⟩
       rw [hspec.1, hspec.2]
       refine ⟨by omega, by omega, ⟨r, by omega⟩⟩
     . simp only [hbas, Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.beq_eq] at hspec
       rw [hspec.1, hspec.2]
       refine ⟨by omega, by omega, ⟨r + 1, by omega⟩⟩
   . have hodd_f : oM9.testBit (c9N j.val) = false := by cases h : oM9.testBit (cols9 j) <;> simp_all [cols9]
     have hodd_f' : oM9.testBit (cols9 j) = false := hodd_f
     simp only [hodd_f, Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.beq_eq] at hspec
     simp only [hodd_f', Bool.false_eq_true, ite_false] at hpar'
     rcases hpar' with ⟨r, hr⟩
     rw [hspec.1, hspec.2]
     refine ⟨by omega, by omega, ⟨r + 1, by omega⟩⟩
 let lf (lb ub s : Nat) (hok : Nat.blt 0 (chkCS 55 lM9 32 lb ub s) = true)
     (hv : vBnd 55 cols9 lb ub W') : False :=
   checkCertStream_sound (q := 11) rfl cols9 lM9 hlm9 W' hS'_cols 32 lb ub s hv hok
 exact (fun hv => brDec cols9 W' 0x8a48a49244a45148c28925148a88a309461509864 0x12c92c92496c96592cb2db6592c92cb2d96592d964 7 2 (fun hv => brDec cols9 W' 0x8a48a49244a45148c28925148a88a309461509864 0x12c92c92496c96592cb2db6592c92cb2d96552d964 51 2 (lf _ _ _ ok_c_m9_0) (fun hv => brDec cols9 W' 0x8a88a49244a45148c28925148a88a309461509864 0x12c92c92496c96592cb2db6592c92cb2d96552d964 37 2 (lf _ _ _ ok_c_m9_1) (lf _ _ _ ok_c_m9_2) hv) hv) (fun hv => brDec cols9 W' 0x8a48a49244a45148c28925148a88a309461909864 0x12c92c92496c96592cb2db6592c92cb2d96592d964 51 2 (lf _ _ _ ok_c_m9_3) (lf _ _ _ ok_c_m9_4) hv) hv) hvb9
lemma no_three_at_rep16 (rep : Nat) (basis dual : Fin 8 -> Nat) (lb ub s : Nat)
   (hmeta : (lAI 8 (fun i => if hi : i < 8 then Nat.blt (dual ⟨i, hi⟩) 256 &&
     lAI 8 (fun j => if hj : j < 8 then bD 8 (dual ⟨i, hi⟩) (basis ⟨j, hj⟩) == Nat.beq i j else false) else false) &&
     Nat.beq (basis ⟨0, by decide⟩) rep &&
     lAI 60 (fun j =>
       let lj := (lb >>> (3 * j)) &&& 7
       let uj := (ub >>> (3 * j)) &&& 7
       let x := c16N j
       let isOdd := oM16.testBit x
       let isBas := lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis ⟨i, hi⟩) x else false)
       Nat.ble lj 6 && Nat.ble uj 6 &&
       (if Nat.beq x rep then Nat.beq lj 6 && Nat.beq uj 6
        else if isOdd then
         (if isBas then Nat.beq lj 4 && Nat.beq uj 6 else Nat.beq lj 0 && Nat.beq uj 6)
        else Nat.beq lj 1 && Nat.beq uj 5))) = true)
   (hcert : Nat.blt 0 (chkCS 60 lM16 32 lb ub s) = true)
   (hcols_lt : ∀ j : Fin 60, cols16 j < 256)
   (hcols_sup : ∀ j : Fin 60, sM16.testBit (cols16 j) = true)
   (hcols_inj : Function.Injective cols16)
   (hcols_cov : ∀ x < 256, sM16.testBit x = true -> ∃ j : Fin 60, cols16 j = x)
   (hlm16 : ∀ v < 256, lM16 v = ∑ j : Fin 60, (if bD 8 v (cols16 j) then 1 else 0) * 2 ^ (12 * j.val))
   (W : Nat -> ℤ)
   (hW_supp : ∀ x < 256, sM16.testBit x = false -> W x = 0)
   (hW_par : ∀ x < 256, Even (W x - if oM16.testBit x then 1 else 0))
   (hW_S : ∀ v < 256, (∑ x ∈ Finset.range 256, W x * bC 8 v x) ≤ 6)
   (hW_bd : ∀ x < 256, sM16.testBit x = true -> |W x| ≤ 3)
   (hrep3 : |W rep| = 3) : False := by
 simp only [Bool.and_eq_true, listAllIdx_iff, Nat.beq_eq] at hmeta
 rcases hmeta with ⟨⟨hdual_ok, hbas0⟩, hinit_ok⟩
 have hdual_lt : ∀ i : Fin 8, dual i < 256 := fun i => by
   have h := hdual_ok i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, Nat.blt_eq] at h; exact h.1
 have hdual_dot : ∀ i j : Fin 8, bD 8 (dual i) (basis j) = decide (i = j) := fun i j => by
   have h := hdual_ok i.val i.isLt
   simp only [i.isLt, dite_true, Bool.and_eq_true, listAllIdx_iff] at h
   have hj := h.2 j.val j.isLt
   simp only [j.isLt, dite_true, beq_iff_eq] at hj
   rw [hj]
   by_cases hij : i = j
   . subst hij; simp
   . have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
     have hf : Nat.beq i.val j.val = false := by
       cases hb : Nat.beq i.val j.val
       . rfl
       . exact absurd (Nat.beq_eq.mp hb) hne
     simp [hij, hf]
 obtain ⟨W', hW'abs, hW'par, hW'zero, hW'pos, hW'S⟩ := sign_flip_wlog basis dual hdual_lt hdual_dot W hW_S
 have hW'_supp : ∀ x < 256, sM16.testBit x = false -> W' x = 0 :=
   fun x hx hs => hW'zero x (hW_supp x hx hs)
 have hS'_cols : ∀ v < 256, (∑ j : Fin 60, W' (cols16 j) * bC 8 v (cols16 j)) ≤ 6 := by
   intro v hv
   rw [<- sum_range256_eq_cols cols16 sM16 hcols_lt hcols_inj hcols_cov W' hW'_supp v]
   exact hW'S v hv
 have hvb : vBnd 60 cols16 lb ub W' := by
   intro j
   have hinit := hinit_ok j.val j.isLt
   simp only [Nat.ble_eq] at hinit
   rcases hinit with ⟨⟨hl6, hu6⟩, hspec⟩
   have hxj_lt := hcols_lt j
   have hxj_sup := hcols_sup j
   have habs : |W' (cols16 j)| ≤ 3 := by rw [hW'abs]; exact hW_bd (cols16 j) hxj_lt hxj_sup
   have hbd := abs_le.mp habs
   have hpar' : Even (W' (cols16 j) - if oM16.testBit (cols16 j) then 1 else 0) := by
     rcases hW'par (cols16 j) with ⟨a, ha⟩
     rcases hW_par (cols16 j) hxj_lt with ⟨b, hb⟩
     exact ⟨a + b, by omega⟩
   refine ⟨hl6, hu6, ?_⟩
   by_cases hxj_rep : cols16 j = rep
   . have hbeq : c16N j.val = rep := hxj_rep
     simp only [hbeq, ite_true, Bool.and_eq_true, Nat.beq_eq] at hspec
     have hpos : 0 ≤ W' rep := hbas0 ▸ hW'pos ⟨0, by decide⟩
     have habs3 : |W' rep| = 3 := by rw [hW'abs, hrep3]
     have hW3 : W' (cols16 j) = 3 := by rw [hxj_rep]; rw [abs_of_nonneg hpos] at habs3; exact habs3
     rw [hspec.1, hspec.2, hW3]
     exact ⟨by omega, by omega, ⟨0, by omega⟩⟩
   . have hbeq : c16N j.val ≠ rep := hxj_rep
     simp only [hbeq, ite_false] at hspec
     by_cases hodd : oM16.testBit (cols16 j) = true
     . have hodd' : oM16.testBit (c16N j.val) = true := hodd
       simp only [hodd', ite_true] at hspec
       simp only [hodd, ite_true] at hpar'
       rcases hpar' with ⟨r, hr⟩
       by_cases hbas : lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis ⟨i, hi⟩) (c16N j.val) else false) = true
       . simp only [hbas, ite_true, Bool.and_eq_true, Nat.beq_eq] at hspec
         rcases (listAnyIdx_iff 8 _).mp hbas with ⟨i, hi, hbi⟩
         simp only [hi, dite_true, Nat.beq_eq] at hbi
         have hbi' : basis ⟨i, hi⟩ = cols16 j := hbi
         have hpos : 0 ≤ W' (cols16 j) := hbi' ▸ hW'pos ⟨i, hi⟩
         rw [hspec.1, hspec.2]
         exact ⟨by omega, by omega, ⟨r, by omega⟩⟩
       . simp only [hbas, Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.beq_eq] at hspec
         rw [hspec.1, hspec.2]
         exact ⟨by omega, by omega, ⟨r + 2, by omega⟩⟩
     . have hodd_f : oM16.testBit (c16N j.val) = false := by cases h : oM16.testBit (cols16 j) <;> simp_all [cols16]
       have hodd_f' : oM16.testBit (cols16 j) = false := hodd_f
       simp only [hodd_f, Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.beq_eq] at hspec
       simp only [hodd_f', Bool.false_eq_true, ite_false] at hpar'
       rcases hpar' with ⟨r, hr⟩
       rw [hspec.1, hspec.2]
       exact ⟨by omega, by omega, ⟨r + 1, by omega⟩⟩
 exact checkCertStream_sound (q := 12) rfl cols16 lM16 hlm16 W' hS'_cols 32 lb ub s hvb hcert
lemma defect_m16 :
   ∀ W : (Fin 8 -> ZMod 2) -> ℤ,
     (∀ x, x ≠ 0 -> (Finset.univ.filter (fun c : Cell 16 => colVec (bOB 16 8 bits16) c = x)).card = 0 -> W x = 0) →
     (∀ x, x ≠ 0 -> Even (W x - ((Finset.univ.filter (fun c : Cell 16 => colVec (bOB 16 8 bits16) c = x)).card : ℤ))) →
     ∃ v : Fin 8 -> ZMod 2, (8 : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2), W x * chi v x := by
 intro W hW_supp hW_par
 by_contra hall
 obtain ⟨hWn_supp, hWn_par, hS6, hcols_lt, hcols_sup, hcols_inj, hcols_cov', hlm16, hdual_lt, hdual_dot⟩ :=
   defect8_setup (by decide) bits16 hist16Val sM16 oM16 c16N cols16 (fun _ => rfl)
     loMask16 hiMask16 lM16 (fun v => by simp [lM16, strictNat_eq]) basis16 dual16 hist16_eq m16_meta_ok W hW_supp hW_par hall
 have hbound3 := bound_of_indep_cover sM16 oM16 4 (by decide) indep16 m16_indep_ok (mkWn W) hWn_supp hWn_par hS6
 have hno3_all : ∀ x < 256, oM16.testBit x = true -> |mkWn W x| ≠ 3 := by
   intro x hx hodd h3
   have hd4 := m16_d4_ok
   simp only [Bool.and_eq_true, listAllIdx_iff] at hd4
   rcases hd4 with ⟨hd4_lin, hd4_cov⟩
   have hcov_x := hd4_cov x hx
   simp only [Bool.or_eq_true, Bool.not_eq_true', hodd, listAnyIdx_iff] at hcov_x
   rcases hcov_x with hf | ⟨g, hg, hhit⟩
   . cases hf
   . simp only [hg, dite_true, Bool.or_eq_true, Nat.beq_eq] at hhit
     have hglin := hd4_lin g hg
     simp only [hg, dite_true] at hglin
     obtain ⟨hM_lt, hMinv_lt, hMT_lt, hMM, hMM', hdot, hsupM, hoddM⟩ :=
       checkMat8Lin_sound sM16 oM16 (d4M ⟨g, hg⟩) (d4Minv ⟨g, hg⟩) (d4MT ⟨g, hg⟩) hglin
     obtain ⟨hW1_supp, hW1_par, hW1_S⟩ :=
       apply_lin_sym_sound sM16 oM16 (d4M ⟨g, hg⟩) (d4Minv ⟨g, hg⟩) (d4MT ⟨g, hg⟩)
         hM_lt hMinv_lt hMT_lt hMM hMM' hdot hsupM hoddM (mkWn W) hWn_supp hWn_par hS6
     have hW1_bd := bound_of_indep_cover sM16 oM16 4 (by decide) indep16 m16_indep_ok _ hW1_supp hW1_par hW1_S
     rcases hhit with ((h1 | h2) | h5) | h17
     . exact no_three_at_rep16 1 basis16_r1 dual16_r1 0x9001200049209061009209044040021208244309866 0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 c_m16_r1
         m16_r1_meta_ok ok_c_m16_r1 hcols_lt hcols_sup hcols_inj hcols_cov' hlm16 _ hW1_supp hW1_par hW1_S
         (fun y hy hs => by have := hW1_bd y hy hs; omega) (by rw [h1]; exact h3)
     . exact no_three_at_rep16 2 basis16_r2 dual16_r2 0x9001200049209061009209044040021208244309874 0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 c_m16_r2
         m16_r2_meta_ok ok_c_m16_r2 hcols_lt hcols_sup hcols_inj hcols_cov' hlm16 _ hW1_supp hW1_par hW1_S
         (fun y hy hs => by have := hW1_bd y hy hs; omega) (by rw [h2]; exact h3)
     . exact no_three_at_rep16 5 basis16_r5 dual16_r5 0x9001200049209061009209044040021208244309c64 0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 c_m16_r5
         m16_r5_meta_ok ok_c_m16_r5 hcols_lt hcols_sup hcols_inj hcols_cov' hlm16 _ hW1_supp hW1_par hW1_S
         (fun y hy hs => by have := hW1_bd y hy hs; omega) (by rw [h5]; exact h3)
     . exact no_three_at_rep16 17 basis16_r17 dual16_r17 0x9001200049209061009209044040021208270309864 0xdaddb5bb6d6dbadd75dadbadd76d76db5baeb76badd76 c_m16_r17
         m16_r17_meta_ok ok_c_m16_r17 hcols_lt hcols_sup hcols_inj hcols_cov' hlm16 _ hW1_supp hW1_par hW1_S
         (fun y hy hs => by have := hW1_bd y hy hs; omega) (by rw [h17]; exact h3)
 obtain ⟨W', hW'abs, hW'par, hW'zero, hW'pos, hW'S⟩ := sign_flip_wlog basis16 dual16 hdual_lt hdual_dot (mkWn W) hS6
 have hW'_supp : ∀ x < 256, sM16.testBit x = false -> W' x = 0 :=
   fun x hx hs => hW'zero x (hWn_supp x hx hs)
 have hS'_cols : ∀ v < 256, (∑ j : Fin 60, W' (cols16 j) * bC 8 v (cols16 j)) ≤ 6 := by
   intro v hv
   rw [<- sum_range256_eq_cols cols16 sM16 hcols_lt hcols_inj hcols_cov' W' hW'_supp v]
   exact hW'S v hv
 have hvb16 : vBnd 60 cols16 0x48949129244930945148928945446451130a262289454 0x92d925b2496db2d96592db2d964964925b2cb64b2d964 W' := by
   intro j
   have hinit := (listAllIdx_iff 60 _).mp m16_main_bounds_ok j.val j.isLt
   simp only [Bool.and_eq_true, Nat.ble_eq] at hinit
   rcases hinit with ⟨⟨hl6, hu6⟩, hspec⟩
   have hxj_lt := hcols_lt j
   have hxj_sup := hcols_sup j
   have habs3 : |W' (cols16 j)| ≤ 3 := by rw [hW'abs]; have := hbound3 (cols16 j) hxj_lt hxj_sup; omega
   have hpar' : Even (W' (cols16 j) - if oM16.testBit (cols16 j) then 1 else 0) := by
     rcases hW'par (cols16 j) with ⟨a, ha⟩
     rcases hWn_par (cols16 j) hxj_lt with ⟨b, hb⟩
     exact ⟨a + b, by omega⟩
   refine ⟨hl6, hu6, ?_⟩
   by_cases hodd : oM16.testBit (cols16 j) = true
   . have hodd' : oM16.testBit (c16N j.val) = true := hodd
     simp only [hodd', ite_true] at hspec
     simp only [hodd, ite_true] at hpar'
     rcases hpar' with ⟨r, hr⟩
     have hne3 : |W' (cols16 j)| ≠ 3 := by rw [hW'abs]; exact hno3_all (cols16 j) hxj_lt hodd
     have hlt3 : |W' (cols16 j)| ≤ 2 := by omega
     have hbd2 := abs_le.mp hlt3
     by_cases hbas : lAny 8 (fun i => if hi : i < 8 then Nat.beq (basis16 ⟨i, hi⟩) (c16N j.val) else false) = true
     . simp only [hbas, ite_true, Bool.and_eq_true, Nat.beq_eq] at hspec
       rcases (listAnyIdx_iff 8 _).mp hbas with ⟨i, hi, hbi⟩
       simp only [hi, dite_true, Nat.beq_eq] at hbi
       have hbi' : basis16 ⟨i, hi⟩ = cols16 j := hbi
       have hpos : 0 ≤ W' (cols16 j) := hbi' ▸ hW'pos ⟨i, hi⟩
       rw [hspec.1, hspec.2]
       refine ⟨by omega, by omega, ⟨r, by omega⟩⟩
     . simp only [hbas, Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.beq_eq] at hspec
       rw [hspec.1, hspec.2]
       refine ⟨by omega, by omega, ⟨r + 1, by omega⟩⟩
   . have hodd_f : oM16.testBit (c16N j.val) = false := by cases h : oM16.testBit (cols16 j) <;> simp_all [cols16]
     have hodd_f' : oM16.testBit (cols16 j) = false := hodd_f
     simp only [hodd_f, Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.beq_eq] at hspec
     simp only [hodd_f', Bool.false_eq_true, ite_false] at hpar'
     rcases hpar' with ⟨r, hr⟩
     have hbd3 := abs_le.mp habs3
     rw [hspec.1, hspec.2]
     refine ⟨by omega, by omega, ⟨r + 1, by omega⟩⟩
 let lf (lb ub s : Nat) (hok : Nat.blt 0 (chkCS 60 lM16 32 lb ub s) = true)
     (hv : vBnd 60 cols16 lb ub W') : False :=
   checkCertStream_sound (q := 12) rfl cols16 lM16 hlm16 W' hS'_cols 32 lb ub s hv hok
 exact (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262289454 0x92d925b2496db2d96592db2d964964925b2cb64b2d964 5 1 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262289454 0x92d925b2496db2d96592db2d964964925b2cb64b0d964 40 3 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262289454 0x92d925b2496db2b96592db2d964964925b2cb64b0d964 25 2 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262289454 0x92d925b2496db2b96592db2d954964925b2cb64b0d964 12 2 (lf _ _ _ ok_c_m16_m_0) (lf _ _ _ ok_c_m16_m_1) hv) (lf _ _ _ ok_c_m16_m_2) hv) (fun hv => brDec cols16 W' 0x48949129244930d45148928945446451130a262289454 0x92d925b2496db2d96592db2d964964925b2cb64b0d964 35 2 (fun hv => brDec cols16 W' 0x48949129244930d45148928945446451130a262289454 0x92d925b2496db2d96552db2d964964925b2cb64b0d964 48 2 (lf _ _ _ ok_c_m16_m_3) (lf _ _ _ ok_c_m16_m_4) hv) (fun hv => brDec cols16 W' 0x48949129244930d45188928945446451130a262289454 0x92d925b2496db2d96592db2d964964925b2cb64b0d964 25 2 (lf _ _ _ ok_c_m16_m_5) (lf _ _ _ ok_c_m16_m_6) hv) hv) hv) (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262299454 0x92d925b2496db2d96592db2d964964925b2cb64b2d964 53 2 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262299454 0x92d915b2496db2d96592db2d964964925b2cb64b2d964 37 2 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262299454 0x92d915b2496db2d95592db2d964964925b2cb64b2d964 39 2 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262299454 0x92d915b2496db2d55592db2d964964925b2cb64b2d964 6 2 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262299454 0x92d915b2496db2d55592db2d964964925b2cb64aad964 40 3 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262299454 0x92d915b2496db2b55592db2d964964925b2cb64aad964 35 2 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262299454 0x92d915b2496db2b55552db2d964964925b2cb64aad964 58 2 (lf _ _ _ ok_c_m16_m_7) (lf _ _ _ ok_c_m16_m_8) hv) (fun hv => brDec cols16 W' 0x48949129244930945188928945446451130a262299454 0x92d915b2496db2b55592db2d964964925b2cb64aad964 58 2 (lf _ _ _ ok_c_m16_m_9) (fun hv => brDec cols16 W' 0x50949129244930945188928945446451130a262299454 0x92d915b2496db2b55592db2d964964925b2cb64aad964 1 2 (fun hv => brDec cols16 W' 0x50949129244930945188928945446451130a262299454 0x92d915b2496db2b55592db2d964964925b2cb64aad954 49 2 (lf _ _ _ ok_c_m16_m_10) (lf _ _ _ ok_c_m16_m_11) hv) (lf _ _ _ ok_c_m16_m_12) hv) hv) hv) (lf _ _ _ ok_c_m16_m_13) hv) (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262319454 0x92d915b2496db2d55592db2d964964925b2cb64b2d964 40 3 (fun hv => brDec cols16 W' 0x48949129244930945148928945446451130a262319454 0x92d915b2496db2b55592db2d964964925b2cb64b2d964 58 2 (lf _ _ _ ok_c_m16_m_14) (fun hv => brDec cols16 W' 0x50949129244930945148928945446451130a262319454 0x92d915b2496db2b55592db2d964964925b2cb64b2d964 47 2 (fun hv => brDec cols16 W' 0x50949129244930945148928945446451130a262319454 0x92d915b2456db2b55592db2d964964925b2cb64b2d964 55 2 (lf _ _ _ ok_c_m16_m_15) (lf _ _ _ ok_c_m16_m_16) hv) (lf _ _ _ ok_c_m16_m_17) hv) hv) (lf _ _ _ ok_c_m16_m_18) hv) hv) (lf _ _ _ ok_c_m16_m_19) hv) (fun hv => brDec cols16 W' 0x48949129244930946148928945446451130a262299454 0x92d915b2496db2d96592db2d964964925b2cb64b2d964 23 2 (lf _ _ _ ok_c_m16_m_20) (lf _ _ _ ok_c_m16_m_21) hv) hv) (fun hv => brDec cols16 W' 0x4894a129244930945148928945446451130a262299454 0x92d925b2496db2d96592db2d964964925b2cb64b2d964 39 2 (fun hv => brDec cols16 W' 0x4894a129244930945148928945446451130a262299454 0x92d925b2496db2d56592db2d964964925b2cb64b2d964 25 2 (fun hv => brDec cols16 W' 0x4894a129244930945148928945446451130a262299454 0x92d925b2496db2d56592db2d954964925b2cb64b2d964 30 2 (fun hv => brDec cols16 W' 0x4894a129244930945148928945446451130a262299454 0x92d925b2496db2d56592daad954964925b2cb64b2d964 50 2 (fun hv => brDec cols16 W' 0x4894a129244930945148928945446451130a262299454 0x92d925aa496db2d56592daad954964925b2cb64b2d964 58 2 (fun hv => brDec cols16 W' 0x4894a129244930945148928945446451130a262299454 0x8ad925aa496db2d56592daad954964925b2cb64b2d964 3 2 (lf _ _ _ ok_c_m16_m_22) (lf _ _ _ ok_c_m16_m_23) hv) (lf _ _ _ ok_c_m16_m_24) hv) (fun hv => brDec cols16 W' 0x4894a131244930945148928945446451130a262299454 0x92d925b2496db2d56592daad954964925b2cb64b2d964 55 2 (fun hv => brDec cols16 W' 0x4894a131244930945148928945446451130a262299454 0x92d525b2496db2d56592daad954964925b2cb64b2d964 8 2 (fun hv => brDec cols16 W' 0x4894a131244930945148928945446451130a262299454 0x92d525b2496db2d56592daad954964925b2cb62b2d964 6 2 (lf _ _ _ ok_c_m16_m_25) (lf _ _ _ ok_c_m16_m_26) hv) (lf _ _ _ ok_c_m16_m_27) hv) (lf _ _ _ ok_c_m16_m_28) hv) hv) (fun hv => brDec cols16 W' 0x4894a129244930945148930945446451130a262299454 0x92d925b2496db2d56592db2d954964925b2cb64b2d964 8 2 (fun hv => brDec cols16 W' 0x4894a129244930945148930945446451130a262299454 0x92d925b2496db2d56592db2d954964925b2cb62b2d964 58 2 (fun hv => brDec cols16 W' 0x4894a129244930945148930945446451130a262299454 0x8ad925b2496db2d56592db2d954964925b2cb62b2d964 6 2 (lf _ _ _ ok_c_m16_m_29) (lf _ _ _ ok_c_m16_m_30) hv) (lf _ _ _ ok_c_m16_m_31) hv) (lf _ _ _ ok_c_m16_m_32) hv) hv) (lf _ _ _ ok_c_m16_m_33) hv) (fun hv => brDec cols16 W' 0x4894a129244930985148928945446451130a262299454 0x92d925b2496db2d96592db2d964964925b2cb64b2d964 55 2 (lf _ _ _ ok_c_m16_m_34) (lf _ _ _ ok_c_m16_m_35) hv) hv) hv) hv) hvb16
lemma case_m5 (n k : Nat) (hk : Odd k) (hn : n + 1 = 6 * k) (hnull : nullity n = 2) :
   worstCost n = 26 * k ^ 2 - 12 * k + 1 := by
 have hmask : ∀ c : Cell 5, mVA 2 (colVec (bOB 5 2 bits5) c) = cmBA 5 2 bits5 c.1.val c.2.val :=
   fun c => (colMaskOfBitsAux_eq 5 2 bits5 c.1 c.2).symm
 have hu : (Finset.univ.filter (fun c : Cell 5 => colVec (bOB 5 2 bits5) c ≠ 0)).card = 20 := by
   rw [nonzero_card_eq_histGet (by decide) _ _ hist5Val hmask hist5_eq]; decide
 have hform := worstCost_of_basis (m := 5) (d := 2) (u := 20) (D := 0) (by decide) hk hn hnull
   ⟨10 * k ^ 2, by ring⟩ (bOB 5 2 bits5)
   (basis_ker_of_bits 5 2 bits5 ker5_ok)
   (basis_indep_of_bits_piv 5 2 _ piv5 piv5_ok) hu (fun _ => 0)
   (fun _ _ => by simp)
   (fun x hx => by
     rw [sub_zero, mult_eq_histGet (by decide) _ _ hist5Val hmask hist5_eq]
     have h1 := (listAllIdx_iff 4 _).mp m5_even_ok (mVA 2 x) (maskOfVecAux_lt 2 x)
     simp only [Bool.or_eq_true, Nat.beq_eq] at h1
     rcases h1 with hz | hev
     . exfalso; apply hx; exact (vME 2).injective (Fin.ext (by rw [vecMaskEquiv_zero]; exact hz))
     . exact ⟨(hG hist5Val (mVA 2 x) / 2 : Nat), by omega⟩)
   (fun _ => by simp)
   (fun W _ _ => defect_zero W)
 have hk1 : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
 have hsq : k ≤ k ^ 2 := by nlinarith
 have hbig : 12 * k ≤ 26 * k ^ 2 := by omega
 have hnsq := congrArg (fun t : Nat => t ^ 2) hn
 zify [hbig] at hform hnsq ⊢
 nlinarith
lemma case_m4 (n k : Nat) (hk : Odd k) (hn : n + 1 = 5 * k) (hnull : nullity n = 4) :
   worstCost n = 17 * k ^ 2 - 10 * k := by
 have hmask : ∀ c : Cell 4, mVA 4 (colVec (bOB 4 4 bits4) c) = cmBA 4 4 bits4 c.1.val c.2.val :=
   fun c => (colMaskOfBitsAux_eq 4 4 bits4 c.1 c.2).symm
 have hu : (Finset.univ.filter (fun c : Cell 4 => colVec (bOB 4 4 bits4) c ≠ 0)).card = 16 := by
   rw [nonzero_card_eq_histGet (by decide) _ _ hist4Val hmask hist4_eq]; decide
 obtain ⟨hW0_b, hW0_p, hW0_m⟩ := checkW0List_sound m4_w0_ok
 have hform := worstCost_of_basis (m := 4) (d := 4) (u := 16) (D := 2) (by decide) hk hn hnull
   ⟨8 * k ^ 2 + 1, by ring⟩ (bOB 4 4 bits4)
   (basis_ker_of_bits 4 4 bits4 ker4_ok)
   (basis_indep_of_bits_piv 4 4 _ piv4 piv4_ok) hu
   (fun x => w0Lookup w0List4 (mVA 4 x))
   (fun x hx => by rw [mult_eq_histGet (by decide) _ _ hist4Val hmask hist4_eq]; exact hW0_b x hx)
   (fun x hx => by rw [mult_eq_histGet (by decide) _ _ hist4Val hmask hist4_eq]; exact hW0_p x hx)
   hW0_m
   (fun W _ hW_par => by
     apply defect_two_of_odd W
     . have hdiff : Even ((∑ x ∈ Finset.univ.erase (0 : Fin 4 -> ZMod 2), W x) -
           (∑ x ∈ Finset.univ.erase (0 : Fin 4 -> ZMod 2),
             ((Finset.univ.filter (fun c : Cell 4 => colVec (bOB 4 4 bits4) c = x)).card : ℤ))) := by
         rw [<- Finset.sum_sub_distrib]
         exact Finset.even_sum _ (fun x hx => hW_par x (Finset.mem_erase.mp hx).1)
       have hsum_mult : ∑ x ∈ Finset.univ.erase (0 : Fin 4 -> ZMod 2),
           ((Finset.univ.filter (fun c : Cell 4 => colVec (bOB 4 4 bits4) c = x)).card : ℤ) = 16 := by
         have hfib := Finset.card_eq_sum_card_fiberwise
           (f := colVec (bOB 4 4 bits4))
           (s := Finset.univ.filter (fun c : Cell 4 => colVec (bOB 4 4 bits4) c ≠ 0))
           (t := Finset.univ.erase (0 : Fin 4 -> ZMod 2))
           (fun c hc => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2, Finset.mem_univ _⟩)
         have heq : ∑ x ∈ Finset.univ.erase (0 : Fin 4 -> ZMod 2),
             ((Finset.univ.filter (fun c : Cell 4 => colVec (bOB 4 4 bits4) c = x)).card) = 16 := by
           rw [<- hu, hfib]
           apply Finset.sum_congr rfl; intro x hx
           refine congrArg Finset.card ?_
           ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
           exact ⟨fun h => ⟨h ▸ (Finset.mem_erase.mp hx).1, h⟩, fun h => h.2⟩
         exact_mod_cast heq
       rw [hsum_mult] at hdiff
       rcases hdiff with ⟨r, hr⟩; exact ⟨r + 8, by omega⟩
     . let x1 : Fin 4 -> ZMod 2 := vOM (⟨2, by decide⟩ : Fin (2 ^ 4))
       have hx1_ne : x1 ≠ 0 := by
         intro h0; have := congrFun h0 ⟨1, by decide⟩; simp [x1, vOM] at this; exact absurd this (by decide)
       have hp1 := hW_par x1 hx1_ne
       rw [mult_eq_histGet (by decide) _ _ hist4Val hmask hist4_eq] at hp1
       have hm1 : mVA 4 x1 = 2 :=
         show mVA 4 (vOM (⟨2, by decide⟩ : Fin (2 ^ 4))) = 2 from
           congrArg Fin.val ((vME 4).apply_symm_apply (⟨2, by decide⟩ : Fin (2 ^ 4)))
       rw [hm1] at hp1
       have hodd1 : hG hist4Val 2 % 2 = 1 := by
         have := m4_odd_sum_ok; simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact this.2
       rcases hp1 with ⟨r, hr⟩
       exact ⟨x1, hx1_ne, ⟨r + (hG hist4Val 2 / 2 : Nat), by omega⟩⟩)
 have hk1 : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
 have hsq : k ≤ k ^ 2 := by nlinarith
 have hbig : 10 * k ≤ 17 * k ^ 2 := by omega
 have hnsq := congrArg (fun t : Nat => t ^ 2) hn
 zify [hbig] at hform hnsq ⊢
 nlinarith
lemma case_m11 (n k : Nat) (hk : Odd k) (hn : n + 1 = 12 * k) (hnull : nullity n = 6) :
   worstCost n = 88 * k ^ 2 - 24 * k + 1 := by
 have hmask : ∀ c : Cell 11, mVA 6 (colVec (bOB 11 6 bits11) c) = cmBA 11 6 bits11 c.1.val c.2.val :=
   fun c => (colMaskOfBitsAux_eq 11 6 bits11 c.1 c.2).symm
 have hu : (Finset.univ.filter (fun c : Cell 11 => colVec (bOB 11 6 bits11) c ≠ 0)).card = 112 := by
   rw [nonzero_card_eq_histGet (by decide) _ _ hist11Val hmask hist11_eq]; decide
 have hform := worstCost_of_basis (m := 11) (d := 6) (u := 112) (D := 0) (by decide) hk hn hnull
   ⟨56 * k ^ 2, by ring⟩ (bOB 11 6 bits11)
   (basis_ker_of_bits 11 6 bits11 ker11_ok)
   (basis_indep_of_bits_piv 11 6 _ piv11 piv11_ok) hu (fun _ => 0)
   (fun _ _ => by simp)
   (fun x hx => by
     rw [sub_zero, mult_eq_histGet (by decide) _ _ hist11Val hmask hist11_eq]
     have h1 := (listAllIdx_iff 64 _).mp m11_even_ok (mVA 6 x) (maskOfVecAux_lt 6 x)
     simp only [Bool.or_eq_true, Nat.beq_eq] at h1
     rcases h1 with hz | hev
     . exfalso; apply hx; exact (vME 6).injective (Fin.ext (by rw [vecMaskEquiv_zero]; exact hz))
     . exact ⟨(hG hist11Val (mVA 6 x) / 2 : Nat), by omega⟩)
   (fun _ => by simp)
   (fun W _ _ => defect_zero W)
 have hk1 : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
 have hsq : k ≤ k ^ 2 := by nlinarith
 have hbig : 24 * k ≤ 88 * k ^ 2 := by omega
 have hnsq := congrArg (fun t : Nat => t ^ 2) hn
 zify [hbig] at hform hnsq ⊢
 nlinarith
lemma case_m9 (n k : Nat) (hk : Odd k) (hn : n + 1 = 10 * k) (hnull : nullity n = 8) :
   worstCost n = 60 * k ^ 2 - 20 * k - 3 := by
 have hmask : ∀ c : Cell 9, mVA 8 (colVec (bOB 9 8 bits9) c) = cmBA 9 8 bits9 c.1.val c.2.val :=
   fun c => (colMaskOfBitsAux_eq 9 8 bits9 c.1 c.2).symm
 have hu : (Finset.univ.filter (fun c : Cell 9 => colVec (bOB 9 8 bits9) c ≠ 0)).card = 80 := by
   rw [nonzero_card_eq_histGet (by decide) _ _ hist9Val hmask hist9_eq]; decide
 obtain ⟨hW0_b, hW0_p, hW0_m⟩ := checkW0List_sound m9_w0_ok
 have hform := worstCost_of_basis (m := 9) (d := 8) (u := 80) (D := 8) (by decide) hk hn hnull
   ⟨40 * k ^ 2 + 4, by ring⟩ (bOB 9 8 bits9)
   (basis_ker_of_bits 9 8 bits9 ker9_ok)
   (basis_indep_of_bits_piv 9 8 _ piv9 piv9_ok) hu
   (fun x => w0Lookup w0List9 (mVA 8 x))
   (fun x hx => by rw [mult_eq_histGet (by decide) _ _ hist9Val hmask hist9_eq]; exact hW0_b x hx)
   (fun x hx => by rw [mult_eq_histGet (by decide) _ _ hist9Val hmask hist9_eq]; exact hW0_p x hx)
   hW0_m defect_m9
 have hk1 : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
 have hsq : k ≤ k ^ 2 := by nlinarith
 have hbig : 20 * k ≤ 60 * k ^ 2 := by omega
 have htail : 3 ≤ 60 * k ^ 2 - 20 * k := by omega
 have hnsq := congrArg (fun t : Nat => t ^ 2) hn
 zify [hbig, htail] at hform hnsq ⊢
 nlinarith
lemma case_m16 (n k : Nat) (hk : Odd k) (hn : n + 1 = 17 * k) (hnull : nullity n = 8) :
   worstCost n = 161 * k ^ 2 - 34 * k - 3 := by
 have hmask : ∀ c : Cell 16, mVA 8 (colVec (bOB 16 8 bits16) c) = cmBA 16 8 bits16 c.1.val c.2.val :=
   fun c => (colMaskOfBitsAux_eq 16 8 bits16 c.1 c.2).symm
 have hu : (Finset.univ.filter (fun c : Cell 16 => colVec (bOB 16 8 bits16) c ≠ 0)).card = 256 := by
   rw [nonzero_card_eq_histGet (by decide) _ _ hist16Val hmask hist16_eq]; decide
 obtain ⟨hW0_b, hW0_p, hW0_m⟩ := checkW0List_sound m16_w0_ok
 have hform := worstCost_of_basis (m := 16) (d := 8) (u := 256) (D := 8) (by decide) hk hn hnull
   ⟨128 * k ^ 2 + 4, by ring⟩ (bOB 16 8 bits16)
   (basis_ker_of_bits 16 8 bits16 ker16_ok)
   (basis_indep_of_bits_piv 16 8 _ piv16 piv16_ok) hu
   (fun x => w0Lookup w0List16 (mVA 8 x))
   (fun x hx => by rw [mult_eq_histGet (by decide) _ _ hist16Val hmask hist16_eq]; exact hW0_b x hx)
   (fun x hx => by rw [mult_eq_histGet (by decide) _ _ hist16Val hmask hist16_eq]; exact hW0_p x hx)
   hW0_m defect_m16
 have hk1 : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
 have hsq : k ≤ k ^ 2 := by nlinarith
 have hbig : 34 * k ≤ 161 * k ^ 2 := by omega
 have htail : 3 ≤ 161 * k ^ 2 - 34 * k := by omega
 have hnsq := congrArg (fun t : Nat => t ^ 2) hn
 zify [hbig, htail] at hform hnsq ⊢
 nlinarith
lemma case_m29 (n k : Nat) (hk : Odd k) (hn : n + 1 = 30 * k) (hnull : nullity n = 10) :
   worstCost n = 506 * k ^ 2 - 60 * k - 3 := by
 have hu : (Finset.univ.filter (fun c : Cell 29 => colVec B29 c ≠ 0)).card = 788 := by
   rw [nonzero_card_eq_histGet (by decide) B29 colMask29 hist29Val colMask29_eq hist29_eq]; decide
 have hB29_ker : ∀ r : Fin 10, (toggleMatrix 29).mulVec (B29 r) = 0 := by
   intro r
   by_cases hr : r.val < 8
   . have heq : B29 r = mL 9 29 (bOB 9 8 bits9 ⟨r.val, hr⟩) := by
       ext c; simp [B29, hr]
     rw [heq]
     exact mirrorLift_mem_ker (m := 9) (k := 3) (by decide) rfl
       (basis_ker_of_bits 9 8 bits9 ker9_ok ⟨r.val, hr⟩)
   . have heq : B29 r = mL 5 29 (bOB 5 2 bits5 ⟨r.val - 8, by omega⟩) := by
       ext c; simp [B29, hr]
     rw [heq]
     exact mirrorLift_mem_ker (m := 5) (k := 5) (by decide) rfl
       (basis_ker_of_bits 5 2 bits5 ker5_ok ⟨r.val - 8, by omega⟩)
 obtain ⟨hW0_b, hW0_p⟩ := checkW0ListBoundsOnly_sound m29_w0_ok
 obtain ⟨_, _, hW0_m9⟩ := checkW0List_sound m9_w0_ok
 have hW0_m29 : ∀ v : Fin 10 -> ZMod 2,
     ∑ x ∈ Finset.univ.erase (0 : Fin 10 -> ZMod 2), w0Lookup w0List9 (mVA 10 x) * chi v x ≤ 8 := by
   intro v
   let emb : (Fin 8 -> ZMod 2) -> (Fin 10 -> ZMod 2) := fun x r => if h : r.val < 8 then x ⟨r.val, h⟩ else 0
   have hemb_mask : ∀ x : Fin 8 -> ZMod 2, mVA 10 (emb x) = mVA 8 x := by
     intro x; apply Nat.eq_of_testBit_eq; intro r
     rw [maskOfVecAux_testBit, maskOfVecAux_testBit]
     by_cases hr8 : r < 8
     . simp [emb, hr8, show r < 10 by omega]
     . by_cases hr10 : r < 10
       . simp [emb, hr8, hr10]
       . simp [hr8, hr10]
   have hemb_inj : Function.Injective emb := fun x y h => by
     ext r; have := congrFun h ⟨r.val, by omega⟩; simpa [emb, r.isLt] using this
   let Eset : Finset (Fin 10 -> ZMod 2) := (Finset.univ.erase (0 : Fin 8 -> ZMod 2)).image emb
   have hEsub : Eset ⊆ Finset.univ.erase (0 : Fin 10 -> ZMod 2) := by
     intro x hx; rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
     refine Finset.mem_erase.mpr ⟨fun hz => (Finset.mem_erase.mp hx0).1 (by
       ext r; have := congrFun hz ⟨r.val, by omega⟩; simpa [emb, r.isLt] using this), Finset.mem_univ _⟩
   have hout : ∀ x ∈ Finset.univ.erase (0 : Fin 10 -> ZMod 2), x ∉ Eset →
       w0Lookup w0List9 (mVA 10 x) * chi v x = 0 := by
     intro x hx hxE
     have hge256 : 256 ≤ mVA 10 x := by
       by_contra hlt
       have hlt256 : mVA 10 x < 256 := by omega
       apply hxE
       let x0 : Fin 8 -> ZMod 2 := fun r => x ⟨r.val, by omega⟩
       have hx_eq : emb x0 = x := by
         ext r; by_cases hr8 : r.val < 8
         . simp [emb, x0, hr8]
         . simp only [emb, hr8, dite_false]
           have htb := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt256 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ r.val)))
           rw [maskOfVecAux_testBit, dif_pos r.isLt] at htb
           rcases zmod2_cases (x r) with h0 | h1
           . exact h0.symm
           . rw [h1] at htb; simp at htb
       have hx0_ne : x0 ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (by rw [<- hx_eq, h0]; ext r; simp [emb])
       exact Finset.mem_image.mpr ⟨x0, Finset.mem_erase.mpr ⟨hx0_ne, Finset.mem_univ _⟩, hx_eq⟩
     have hnot : ∀ i < w0List9.length, (w0List9.getD i (0, 3)).1 ≠ mVA 10 x := by
       intro i hi heq
       have h1 := m9_w0_ok
       simp only [checkW0List, Bool.and_eq_true, listAllIdx_iff] at h1
       have h2 := h1.1.1 i hi
       simp only [Nat.blt_eq] at h2
       have := h2.1.1.1.2; omega
     simp [w0Lookup, w0ValNat_eq_three_of_not_mem w0List9 _ hnot]
   rw [<- Finset.sum_subset hEsub hout, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
   let v0 : Fin 8 -> ZMod 2 := fun r => v ⟨r.val, by omega⟩
   have hsum_eq : ∑ x0 ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2), w0Lookup w0List9 (mVA 10 (emb x0)) * chi v (emb x0) =
       ∑ x0 ∈ Finset.univ.erase (0 : Fin 8 -> ZMod 2), w0Lookup w0List9 (mVA 8 x0) * chi v0 x0 := by
     apply Finset.sum_congr rfl; intro x0 _
     rw [hemb_mask x0]
     refine congrArg (w0Lookup w0List9 (mVA 8 x0) * ·) ?_
     simp only [chi, zS]
     have hdot : (∑ r : Fin 10, v r * emb x0 r) = ∑ r : Fin 8, v0 r * x0 r := by
       have h10 : 10 = 8 + 2 := rfl
       have h1 : (∑ r : Fin 10, v r * emb x0 r) =
           ∑ r : Fin (8 + 2), v ⟨r.val, by omega⟩ * emb x0 ⟨r.val, by omega⟩ :=
         Fintype.sum_equiv (finCongr h10) _ _ (fun _ => rfl)
       rw [h1, Fin.sum_univ_add]
       have htail0 : ∑ s : Fin 2, v ⟨(Fin.natAdd 8 s).val, by omega⟩ * emb x0 ⟨(Fin.natAdd 8 s).val, by omega⟩ = 0 := by
         apply Finset.sum_eq_zero; intro s _
         have hnot : ¬ (8 + s.val < 8) := by omega
         simp [emb, Fin.natAdd, hnot]
       rw [htail0, add_zero]
       apply Finset.sum_congr rfl; intro r _
       simp [emb, v0, Fin.castAdd, r.isLt]
     rw [hdot]
   rw [hsum_eq]
   exact hW0_m9 v0
 have hmask9 : ∀ c : Cell 9, mVA 8 (colVec (bOB 9 8 bits9) c) = cmBA 9 8 bits9 c.1.val c.2.val :=
   fun c => (colMaskOfBitsAux_eq 9 8 bits9 c.1 c.2).symm
 have hDefect29 : ∀ W : (Fin 10 -> ZMod 2) -> ℤ,
     (∀ x, x ≠ 0 -> (Finset.univ.filter (fun c : Cell 29 => colVec B29 c = x)).card = 0 -> W x = 0) →
     (∀ x, x ≠ 0 -> Even (W x - ((Finset.univ.filter (fun c : Cell 29 => colVec B29 c = x)).card : ℤ))) →
     ∃ v : Fin 10 -> ZMod 2, (8 : ℤ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin 10 -> ZMod 2), W x * chi v x := by
   intro W hWs hWp
   let m9 := fun x : Fin 8 -> ZMod 2 => (Finset.univ.filter (fun c : Cell 9 => colVec (bOB 9 8 bits9) c = x)).card
   let m29 := fun x : Fin 10 -> ZMod 2 => (Finset.univ.filter (fun c : Cell 29 => colVec B29 c = x)).card
   have hemb_m : ∀ x : Fin 8 -> ZMod 2,
       mVA 10 (fun r => if h : r.val < 8 then x ⟨r.val, h⟩ else 0) = mVA 8 x := by
     intro x; apply Nat.eq_of_testBit_eq; intro r
     rw [maskOfVecAux_testBit, maskOfVecAux_testBit]
     by_cases hr8 : r < 8
     . simp [hr8, show r < 10 by omega]
     . by_cases hr10 : r < 10
       . simp [hr8, hr10]
       . simp [hr8, hr10]
   exact defect_m29_of_m9 m9 m29
     (fun x hx h0 => by
       dsimp only [m9, m29] at h0 ⊢
       rw [mult_eq_histGet (by decide) _ _ hist9Val hmask9 hist9_eq] at h0
       rw [mult_eq_histGet (by decide) B29 colMask29 hist29Val colMask29_eq hist29_eq, hemb_m x]
       have hp := (listAllIdx_iff 256 _).mp m29_proj_ok (mVA 8 x) (maskOfVecAux_lt 8 x)
       simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hp
       rcases hp with hz | ⟨himp, _⟩
       . exfalso; apply hx; exact (vME 8).injective (Fin.ext (by rw [vecMaskEquiv_zero]; exact hz))
       . rcases himp with hne | h29
         . exfalso; rw [h0] at hne; exact Bool.false_ne_true (hne.symm.trans (Nat.beq_eq.mpr rfl))
         . exact h29)
     (fun x hx => by
       dsimp only [m9, m29]
       rw [mult_eq_histGet (by decide) _ _ hist9Val hmask9 hist9_eq,
           mult_eq_histGet (by decide) B29 colMask29 hist29Val colMask29_eq hist29_eq, hemb_m x]
       have hp := (listAllIdx_iff 256 _).mp m29_proj_ok (mVA 8 x) (maskOfVecAux_lt 8 x)
       simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hp
       rcases hp with hz | ⟨_, hpar⟩
       . exfalso; apply hx; exact (vME 8).injective (Fin.ext (by rw [vecMaskEquiv_zero]; exact hz))
       . exact ⟨((hG hist29Val (mVA 8 x) : ℤ) - (hG hist9Val (mVA 8 x) : ℤ)) / 2, by omega⟩)
     defect_m9 W hWs hWp
 have hform := worstCost_of_basis (m := 29) (d := 10) (u := 788) (D := 8) (by decide) hk hn hnull
   ⟨394 * k ^ 2 + 4, by ring⟩ B29 hB29_ker
   (basis_indep_of_bits_piv 29 10 B29 piv29 piv29_ok) hu
   (fun x => w0Lookup w0List9 (mVA 10 x))
   (fun x hx => by rw [mult_eq_histGet (by decide) B29 colMask29 hist29Val colMask29_eq hist29_eq]; exact hW0_b x hx)
   (fun x hx => by rw [mult_eq_histGet (by decide) B29 colMask29 hist29Val colMask29_eq hist29_eq]; exact hW0_p x hx)
   hW0_m29 hDefect29
 have hk1 : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
 have hsq : k ≤ k ^ 2 := by nlinarith
 have hbig : 60 * k ≤ 506 * k ^ 2 := by omega
 have htail : 3 ≤ 506 * k ^ 2 - 60 * k := by omega
 have hnsq := congrArg (fun t : Nat => t ^ 2) hn
 zify [hbig, htail] at hform hnsq ⊢
 nlinarith
theorem main_proof : type_of% @OMA.S_oeis_a353071.main := by
 intro n hn
 obtain ⟨h2, h4, h6, h8, h10⟩ := H1_thm n hn
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 . intro hd
   obtain ⟨k, hk, hsz⟩ := h2 hd
   exact ⟨k, hsz, case_m5 n k hk hsz hd⟩
 . intro hd
   obtain ⟨k, hk, hsz⟩ := h4 hd
   exact ⟨k, hsz, case_m4 n k hk hsz hd⟩
 . intro hd
   obtain ⟨k, hk, hsz⟩ := h6 hd
   exact ⟨k, hsz, case_m11 n k hk hsz hd⟩
 . intro hd
   rcases h8 hd with ⟨k, hk, hsz, hno17⟩ | ⟨k, hk, hsz, hno10⟩
   . refine ⟨Or.inl ⟨k, hsz⟩, ?_, ?_⟩
     . intro j hj
       have hjk : j = k := by omega
       rw [hjk]
       exact case_m9 n k hk hsz hd
     . intro j hj
       exact False.elim (hno17 ⟨j, hj⟩)
   . refine ⟨Or.inr ⟨k, hsz⟩, ?_, ?_⟩
     . intro j hj
       exact False.elim (hno10 ⟨j, hj⟩)
     . intro j hj
       have hjk : j = k := by omega
       rw [hjk]
       exact case_m16 n k hk hsz hd
 . intro hd
   obtain ⟨k, hk, hsz⟩ := h10 hd
   exact ⟨k, hsz, case_m29 n k hk hsz hd⟩
end OMA.P_oeis_a353071
theorem OMA.solution : type_of% @OMA.S_oeis_a353071.main :=
  OMA.P_oeis_a353071.main_proof
