import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
Source: https://mathoverflow.net/questions/223515

Little-endian polynomial coordinates. The flat modulus is 0x1002d; the
byte modulus is 0x11d. A tower word packs a+bY as the low byte a and
high byte b, where Y²=3Y+1. The two matrices below convert arbitrary
coordinate vectors by XOR. In tower coordinates the flat generator is
0x01a6. Its 257th power is the byte generator raised to 128.
Consequently the exponent e=257q+r uses a byte-table exponent and one
of 257 residual powers. A byte logarithm j recovers q as 2j modulo 255.
-/
namespace OMA.S_mo_223515

abbrev Word := BitVec 16
abbrev Byte := BitVec 8
abbrev Mat := Matrix (Fin 16) (Fin 16) (ZMod 2)

def byteStep (a : Byte) : Byte :=
  (a <<< 1) ^^^ (if a.getLsbD 7 then 0x1d else 0)

def timesA6 (a : Byte) : Byte :=
  byteStep a ^^^ byteStep^[2] a ^^^ byteStep^[5] a ^^^ byteStep^[7] a

def towerStep (a : Word) : Word :=
  let lo := a.truncate 8
  let hi := (a >>> 8).truncate 8
  (lo ^^^ timesA6 hi ^^^ byteStep hi ^^^ hi) ++ (timesA6 lo ^^^ hi)

def flatStep (a : Word) : Word :=
  (a <<< 1) ^^^ (if a.getLsbD 15 then 0x2d else 0)

def baseStep (a : Word) : Word :=
  byteStep ((a >>> 8).truncate 8) ++ byteStep (a.truncate 8)

def cols (c : Fin 16 → Word) : Mat :=
  fun i j => if (c j).getLsbD i.val then 1 else 0

def stepMatrix (f : Word → Word) : Mat := cols fun i => f (1 <<< i.val)

def toFlat : Mat := cols ![0x1,0x189,0x406c,0x17b6,0xc40a,0xf87a,0x6a5d,0x4379,
  0xfae4,0xad44,0x3a52,0x968c,0xf6b9,0xb143,0xc067,0x8411]

def toTower : Mat := cols ![0x1,0x1a6,0x372,0x806b,0xfa5,0xb88b,0x35ef,0x7f4b,
  0xff23,0xf371,0x4e6c,0xe63e,0x8887,0xa224,0xe79,0xc1c8]

theorem main :
    toFlat * toTower = 1 ∧ toTower * toFlat = 1 ∧
    (∀ e : ℕ, toTower * (stepMatrix flatStep)^e = (stepMatrix towerStep)^e * toTower) ∧
    (∀ e : ℕ, e < 65535 →
      (stepMatrix towerStep)^e =
        (stepMatrix baseStep)^((128*(e/257))%255) * (stepMatrix towerStep)^(e%257) ∧
      257*((2*((128*(e/257))%255))%255) + e%257 = e) := by
  sorry

end OMA.S_mo_223515
