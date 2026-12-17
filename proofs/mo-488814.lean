import OMAStatements.S_mo_488814
import Mathlib

namespace CircularPacking16

open OMA.S_mo_488814
open scoped BigOperators

def shiftWord (x k : ℕ) : ℕ :=
  let z := x % 65536
  let r := k % 16
  z / 2^r + (z * 2^(16-r)) % 65536

def flipWord (x i : ℕ) : ℕ :=
  (BitVec.ofNat 16 x ^^^ BitVec.twoPow 16 i).toNat

def orbitWords (x : ℕ) : List ℕ := (List.range 16).map (shiftWord x)

def representative (x : ℕ) : ℕ :=
  (orbitWords x).min (by simp [orbitWords])

def ballWords (x : ℕ) : List ℕ :=
  ((List.range 17).map (fun i => representative (flipWord x i))).dedup

def ball (x : ℕ) : Finset ℕ := (ballWords x).toFinset

-- Assign additional weight to the indicated rotation classes.
def bonuses : List (ℕ × ℕ) :=
  [
    (1, 15), (7, 2), (63, 2), (65, 2), (85, 2), (273, 3),
    (511, 2), (517, 2), (779, 2), (803, 6), (1293, 8), (1815, 8),
    (2147, 2), (2345, 8), (2709, 2), (2831, 8), (4095, 2), (4369, 1),
    (4371, 6), (4377, 2), (4421, 2), (4681, 2), (4915, 9), (5011, 8),
    (5461, 8), (5525, 8), (6375, 2), (6427, 8), (7455, 8), (9435, 2),
    (11567, 8), (13107, 1), (13115, 2), (13685, 6), (13749, 2), (14199, 8),
    (14831, 2), (15227, 8), (15679, 8), (21845, 4), (21847, 2), (21931, 2),
    (22015, 2), (23391, 8), (23927, 2), (24255, 2), (28087, 2), (30583, 4),
    (32255, 2), (32767, 15)]

def unitMass (x : ℕ) : ℕ := 1 + ((bonuses.lookup x).getD 0)

def canonical (x : ℕ) : Bool :=
  (List.range 16).all (fun k => decide (x ≤ shiftWord x k))

def mass (x : ℕ) : ℕ := if canonical x then unitMass x else 0

def dropTwo (v : BitVec 16) : BitVec 16 :=
  let u := v &&& (v - 1)
  u &&& (u - 1)

def regular (x : ℕ) : Bool :=
  let y := BitVec.ofNat 16 x
  (List.range 15).all (fun k => dropTwo (y ^^^ BitVec.ofNat 16 (shiftWord x (k + 1))) != 0)

def good (x : ℕ) : Bool :=
  if canonical x then
    if regular x then true else decide (17 ≤ ((ballWords x).map unitMass).sum)
  else true

def checked (start len total : ℕ) : Prop :=
  ((List.range' start len).all good = true) ∧
    ((List.range' start len).map mass).sum = total

theorem checked_append {s l r c d : ℕ}
    (h₁ : checked s l c) (h₂ : checked (s + l) r d) :
    checked s (l + r) (c + d) := by
  unfold checked at *
  rw [← List.range'_append_1, List.all_append, List.map_append,
    List.sum_append, h₁.1, h₂.1, h₁.2, h₂.2]
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 8192 in
theorem block0 : checked 0 128 88 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block1 : checked 128 128 64 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block2 : checked 256 128 67 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block3 : checked 384 128 66 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block4 : checked 512 128 64 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block5 : checked 640 128 63 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block6 : checked 768 128 71 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block7 : checked 896 128 63 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block8 : checked 1024 128 55 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block9 : checked 1152 128 62 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block10 : checked 1280 128 69 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block11 : checked 1408 128 62 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block12 : checked 1536 128 57 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block13 : checked 1664 128 61 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block14 : checked 1792 128 68 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block15 : checked 1920 128 61 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block16 : checked 2048 128 32 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block17 : checked 2176 128 59 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block18 : checked 2304 128 65 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block19 : checked 2432 128 59 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block20 : checked 2560 128 51 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block21 : checked 2688 128 60 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block22 : checked 2816 128 64 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block23 : checked 2944 128 58 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block24 : checked 3072 128 37 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block25 : checked 3200 128 57 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block26 : checked 3328 128 54 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block27 : checked 3456 128 57 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block28 : checked 3584 128 46 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block29 : checked 3712 128 56 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block30 : checked 3840 128 53 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block31 : checked 3968 128 58 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block32 : checked 4096 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block33 : checked 4224 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block34 : checked 4352 128 60 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block35 : checked 4480 128 52 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block36 : checked 4608 128 42 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block37 : checked 4736 128 51 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block38 : checked 4864 128 57 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block39 : checked 4992 128 59 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block40 : checked 5120 128 21 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block41 : checked 5248 128 50 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block42 : checked 5376 128 54 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block43 : checked 5504 128 58 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block44 : checked 5632 128 35 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block45 : checked 5760 128 49 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block46 : checked 5888 128 45 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block47 : checked 6016 128 49 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block48 : checked 6144 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block49 : checked 6272 128 27 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block50 : checked 6400 128 50 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block51 : checked 6528 128 47 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block52 : checked 6656 128 31 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block53 : checked 6784 128 46 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block54 : checked 6912 128 41 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block55 : checked 7040 128 46 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block56 : checked 7168 128 7 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block57 : checked 7296 128 45 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block58 : checked 7424 128 47 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block59 : checked 7552 128 45 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block60 : checked 7680 128 26 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block61 : checked 7808 128 44 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block62 : checked 7936 128 38 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block63 : checked 8064 128 44 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block64 : checked 8192 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block65 : checked 8320 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block66 : checked 8448 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block67 : checked 8576 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block68 : checked 8704 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block69 : checked 8832 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block70 : checked 8960 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block71 : checked 9088 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block72 : checked 9216 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block73 : checked 9344 128 39 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block74 : checked 9472 128 31 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block75 : checked 9600 128 37 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block76 : checked 9728 128 19 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block77 : checked 9856 128 36 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block78 : checked 9984 128 30 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block79 : checked 10112 128 36 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block80 : checked 10240 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block81 : checked 10368 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block82 : checked 10496 128 19 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block83 : checked 10624 128 34 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block84 : checked 10752 128 15 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block85 : checked 10880 128 33 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block86 : checked 11008 128 28 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block87 : checked 11136 128 33 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block88 : checked 11264 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block89 : checked 11392 128 24 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block90 : checked 11520 128 34 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block91 : checked 11648 128 32 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block92 : checked 11776 128 12 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block93 : checked 11904 128 31 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block94 : checked 12032 128 25 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block95 : checked 12160 128 31 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block96 : checked 12288 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block97 : checked 12416 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block98 : checked 12544 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block99 : checked 12672 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block100 : checked 12800 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block101 : checked 12928 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block102 : checked 13056 128 25 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block103 : checked 13184 128 28 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block104 : checked 13312 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block105 : checked 13440 128 14 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block106 : checked 13568 128 26 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block107 : checked 13696 128 29 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block108 : checked 13824 128 7 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block109 : checked 13952 128 26 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block110 : checked 14080 128 27 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block111 : checked 14208 128 26 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block112 : checked 14336 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block113 : checked 14464 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block114 : checked 14592 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block115 : checked 14720 128 16 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block116 : checked 14848 128 5 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block117 : checked 14976 128 23 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block118 : checked 15104 128 25 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block119 : checked 15232 128 23 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block120 : checked 15360 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block121 : checked 15488 128 5 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block122 : checked 15616 128 23 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block123 : checked 15744 128 22 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block124 : checked 15872 128 2 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block125 : checked 16000 128 21 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block126 : checked 16128 128 14 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block127 : checked 16256 128 21 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block128 : checked 16384 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block129 : checked 16512 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block130 : checked 16640 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block131 : checked 16768 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block132 : checked 16896 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block133 : checked 17024 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block134 : checked 17152 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block135 : checked 17280 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block136 : checked 17408 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block137 : checked 17536 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block138 : checked 17664 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block139 : checked 17792 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block140 : checked 17920 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block141 : checked 18048 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block142 : checked 18176 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block143 : checked 18304 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block144 : checked 18432 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block145 : checked 18560 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block146 : checked 18688 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block147 : checked 18816 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block148 : checked 18944 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block149 : checked 19072 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block150 : checked 19200 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block151 : checked 19328 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block152 : checked 19456 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block153 : checked 19584 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block154 : checked 19712 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block155 : checked 19840 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block156 : checked 19968 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block157 : checked 20096 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block158 : checked 20224 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block159 : checked 20352 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block160 : checked 20480 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block161 : checked 20608 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block162 : checked 20736 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block163 : checked 20864 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block164 : checked 20992 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block165 : checked 21120 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block166 : checked 21248 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block167 : checked 21376 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block168 : checked 21504 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block169 : checked 21632 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block170 : checked 21760 128 15 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block171 : checked 21888 128 17 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block172 : checked 22016 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block173 : checked 22144 128 12 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block174 : checked 22272 128 8 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block175 : checked 22400 128 12 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block176 : checked 22528 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block177 : checked 22656 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block178 : checked 22784 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block179 : checked 22912 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block180 : checked 23040 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block181 : checked 23168 128 7 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block182 : checked 23296 128 14 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block183 : checked 23424 128 11 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block184 : checked 23552 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block185 : checked 23680 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block186 : checked 23808 128 5 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block187 : checked 23936 128 10 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block188 : checked 24064 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block189 : checked 24192 128 9 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block190 : checked 24320 128 5 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block191 : checked 24448 128 9 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block192 : checked 24576 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block193 : checked 24704 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block194 : checked 24832 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block195 : checked 24960 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block196 : checked 25088 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block197 : checked 25216 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block198 : checked 25344 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block199 : checked 25472 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block200 : checked 25600 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block201 : checked 25728 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block202 : checked 25856 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block203 : checked 25984 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block204 : checked 26112 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block205 : checked 26240 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block206 : checked 26368 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block207 : checked 26496 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block208 : checked 26624 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block209 : checked 26752 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block210 : checked 26880 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block211 : checked 27008 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block212 : checked 27136 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block213 : checked 27264 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block214 : checked 27392 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block215 : checked 27520 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block216 : checked 27648 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block217 : checked 27776 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block218 : checked 27904 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block219 : checked 28032 128 8 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block220 : checked 28160 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block221 : checked 28288 128 4 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block222 : checked 28416 128 3 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block223 : checked 28544 128 5 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block224 : checked 28672 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block225 : checked 28800 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block226 : checked 28928 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block227 : checked 29056 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block228 : checked 29184 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block229 : checked 29312 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block230 : checked 29440 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block231 : checked 29568 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block232 : checked 29696 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block233 : checked 29824 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block234 : checked 29952 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block235 : checked 30080 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block236 : checked 30208 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block237 : checked 30336 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block238 : checked 30464 128 6 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block239 : checked 30592 128 4 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block240 : checked 30720 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block241 : checked 30848 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block242 : checked 30976 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block243 : checked 31104 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block244 : checked 31232 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block245 : checked 31360 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block246 : checked 31488 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block247 : checked 31616 128 2 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block248 : checked 31744 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block249 : checked 31872 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block250 : checked 32000 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block251 : checked 32128 128 3 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block252 : checked 32256 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block253 : checked 32384 128 1 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block254 : checked 32512 128 1 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block255 : checked 32640 128 16 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block256 : checked 32768 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block257 : checked 32896 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block258 : checked 33024 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block259 : checked 33152 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block260 : checked 33280 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block261 : checked 33408 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block262 : checked 33536 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block263 : checked 33664 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block264 : checked 33792 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block265 : checked 33920 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block266 : checked 34048 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block267 : checked 34176 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block268 : checked 34304 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block269 : checked 34432 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block270 : checked 34560 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block271 : checked 34688 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block272 : checked 34816 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block273 : checked 34944 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block274 : checked 35072 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block275 : checked 35200 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block276 : checked 35328 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block277 : checked 35456 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block278 : checked 35584 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block279 : checked 35712 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block280 : checked 35840 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block281 : checked 35968 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block282 : checked 36096 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block283 : checked 36224 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block284 : checked 36352 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block285 : checked 36480 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block286 : checked 36608 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block287 : checked 36736 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block288 : checked 36864 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block289 : checked 36992 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block290 : checked 37120 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block291 : checked 37248 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block292 : checked 37376 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block293 : checked 37504 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block294 : checked 37632 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block295 : checked 37760 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block296 : checked 37888 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block297 : checked 38016 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block298 : checked 38144 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block299 : checked 38272 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block300 : checked 38400 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block301 : checked 38528 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block302 : checked 38656 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block303 : checked 38784 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block304 : checked 38912 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block305 : checked 39040 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block306 : checked 39168 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block307 : checked 39296 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block308 : checked 39424 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block309 : checked 39552 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block310 : checked 39680 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block311 : checked 39808 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block312 : checked 39936 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block313 : checked 40064 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block314 : checked 40192 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block315 : checked 40320 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block316 : checked 40448 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block317 : checked 40576 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block318 : checked 40704 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block319 : checked 40832 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block320 : checked 40960 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block321 : checked 41088 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block322 : checked 41216 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block323 : checked 41344 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block324 : checked 41472 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block325 : checked 41600 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block326 : checked 41728 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block327 : checked 41856 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block328 : checked 41984 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block329 : checked 42112 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block330 : checked 42240 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block331 : checked 42368 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block332 : checked 42496 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block333 : checked 42624 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block334 : checked 42752 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block335 : checked 42880 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block336 : checked 43008 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block337 : checked 43136 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block338 : checked 43264 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block339 : checked 43392 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block340 : checked 43520 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block341 : checked 43648 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block342 : checked 43776 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block343 : checked 43904 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block344 : checked 44032 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block345 : checked 44160 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block346 : checked 44288 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block347 : checked 44416 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block348 : checked 44544 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block349 : checked 44672 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block350 : checked 44800 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block351 : checked 44928 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block352 : checked 45056 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block353 : checked 45184 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block354 : checked 45312 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block355 : checked 45440 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block356 : checked 45568 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block357 : checked 45696 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block358 : checked 45824 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block359 : checked 45952 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block360 : checked 46080 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block361 : checked 46208 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block362 : checked 46336 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block363 : checked 46464 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block364 : checked 46592 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block365 : checked 46720 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block366 : checked 46848 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block367 : checked 46976 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block368 : checked 47104 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block369 : checked 47232 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block370 : checked 47360 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block371 : checked 47488 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block372 : checked 47616 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block373 : checked 47744 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block374 : checked 47872 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block375 : checked 48000 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block376 : checked 48128 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block377 : checked 48256 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block378 : checked 48384 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block379 : checked 48512 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block380 : checked 48640 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block381 : checked 48768 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block382 : checked 48896 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block383 : checked 49024 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block384 : checked 49152 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block385 : checked 49280 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block386 : checked 49408 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block387 : checked 49536 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block388 : checked 49664 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block389 : checked 49792 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block390 : checked 49920 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block391 : checked 50048 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block392 : checked 50176 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block393 : checked 50304 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block394 : checked 50432 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block395 : checked 50560 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block396 : checked 50688 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block397 : checked 50816 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block398 : checked 50944 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block399 : checked 51072 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block400 : checked 51200 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block401 : checked 51328 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block402 : checked 51456 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block403 : checked 51584 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block404 : checked 51712 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block405 : checked 51840 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block406 : checked 51968 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block407 : checked 52096 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block408 : checked 52224 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block409 : checked 52352 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block410 : checked 52480 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block411 : checked 52608 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block412 : checked 52736 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block413 : checked 52864 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block414 : checked 52992 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block415 : checked 53120 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block416 : checked 53248 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block417 : checked 53376 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block418 : checked 53504 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block419 : checked 53632 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block420 : checked 53760 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block421 : checked 53888 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block422 : checked 54016 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block423 : checked 54144 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block424 : checked 54272 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block425 : checked 54400 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block426 : checked 54528 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block427 : checked 54656 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block428 : checked 54784 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block429 : checked 54912 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block430 : checked 55040 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block431 : checked 55168 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block432 : checked 55296 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block433 : checked 55424 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block434 : checked 55552 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block435 : checked 55680 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block436 : checked 55808 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block437 : checked 55936 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block438 : checked 56064 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block439 : checked 56192 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block440 : checked 56320 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block441 : checked 56448 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block442 : checked 56576 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block443 : checked 56704 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block444 : checked 56832 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block445 : checked 56960 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block446 : checked 57088 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block447 : checked 57216 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block448 : checked 57344 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block449 : checked 57472 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block450 : checked 57600 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block451 : checked 57728 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block452 : checked 57856 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block453 : checked 57984 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block454 : checked 58112 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block455 : checked 58240 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block456 : checked 58368 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block457 : checked 58496 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block458 : checked 58624 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block459 : checked 58752 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block460 : checked 58880 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block461 : checked 59008 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block462 : checked 59136 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block463 : checked 59264 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block464 : checked 59392 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block465 : checked 59520 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block466 : checked 59648 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block467 : checked 59776 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block468 : checked 59904 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block469 : checked 60032 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block470 : checked 60160 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block471 : checked 60288 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block472 : checked 60416 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block473 : checked 60544 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block474 : checked 60672 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block475 : checked 60800 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block476 : checked 60928 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block477 : checked 61056 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block478 : checked 61184 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block479 : checked 61312 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block480 : checked 61440 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block481 : checked 61568 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block482 : checked 61696 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block483 : checked 61824 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block484 : checked 61952 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block485 : checked 62080 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block486 : checked 62208 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block487 : checked 62336 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block488 : checked 62464 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block489 : checked 62592 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block490 : checked 62720 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block491 : checked 62848 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block492 : checked 62976 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block493 : checked 63104 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block494 : checked 63232 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block495 : checked 63360 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block496 : checked 63488 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block497 : checked 63616 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block498 : checked 63744 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block499 : checked 63872 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block500 : checked 64000 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block501 : checked 64128 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block502 : checked 64256 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block503 : checked 64384 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block504 : checked 64512 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block505 : checked 64640 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block506 : checked 64768 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block507 : checked 64896 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block508 : checked 65024 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block509 : checked 65152 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block510 : checked 65280 128 0 := by constructor <;> decide +kernel
set_option maxRecDepth 8192 in
theorem block511 : checked 65408 128 1 := by constructor <;> decide +kernel

set_option maxRecDepth 8192 in
theorem section0 : checked 0 2048 1041 :=
  (@checked_append 0 1024 1024 546 495
    (@checked_append 0 512 512 285 261
      (@checked_append 0 256 256 152 133
        (@checked_append 0 128 128 88 64
          block0
          block1)
        (@checked_append 256 128 128 67 66
          block2
          block3))
      (@checked_append 512 256 256 127 134
        (@checked_append 512 128 128 64 63
          block4
          block5)
        (@checked_append 768 128 128 71 63
          block6
          block7)))
    (@checked_append 1024 512 512 248 247
      (@checked_append 1024 256 256 117 131
        (@checked_append 1024 128 128 55 62
          block8
          block9)
        (@checked_append 1280 128 128 69 62
          block10
          block11))
      (@checked_append 1536 256 256 118 129
        (@checked_append 1536 128 128 57 61
          block12
          block13)
        (@checked_append 1792 128 128 68 61
          block14
          block15))))

set_option maxRecDepth 8192 in
theorem section1 : checked 2048 2048 866 :=
  (@checked_append 2048 1024 1024 448 418
    (@checked_append 2048 512 512 215 233
      (@checked_append 2048 256 256 91 124
        (@checked_append 2048 128 128 32 59
          block16
          block17)
        (@checked_append 2304 128 128 65 59
          block18
          block19))
      (@checked_append 2560 256 256 111 122
        (@checked_append 2560 128 128 51 60
          block20
          block21)
        (@checked_append 2816 128 128 64 58
          block22
          block23)))
    (@checked_append 3072 512 512 205 213
      (@checked_append 3072 256 256 94 111
        (@checked_append 3072 128 128 37 57
          block24
          block25)
        (@checked_append 3328 128 128 54 57
          block26
          block27))
      (@checked_append 3584 256 256 102 111
        (@checked_append 3584 128 128 46 56
          block28
          block29)
        (@checked_append 3840 128 128 53 58
          block30
          block31))))

set_option maxRecDepth 8192 in
theorem section2 : checked 4096 2048 682 :=
  (@checked_append 4096 1024 1024 321 361
    (@checked_append 4096 512 512 112 209
      (@checked_append 4096 256 256 0 112
        (@checked_append 4096 128 128 0 0
          block32
          block33)
        (@checked_append 4352 128 128 60 52
          block34
          block35))
      (@checked_append 4608 256 256 93 116
        (@checked_append 4608 128 128 42 51
          block36
          block37)
        (@checked_append 4864 128 128 57 59
          block38
          block39)))
    (@checked_append 5120 512 512 183 178
      (@checked_append 5120 256 256 71 112
        (@checked_append 5120 128 128 21 50
          block40
          block41)
        (@checked_append 5376 128 128 54 58
          block42
          block43))
      (@checked_append 5632 256 256 84 94
        (@checked_append 5632 128 128 35 49
          block44
          block45)
        (@checked_append 5888 128 128 45 49
          block46
          block47))))

set_option maxRecDepth 8192 in
theorem section3 : checked 6144 2048 584 :=
  (@checked_append 6144 1024 1024 288 296
    (@checked_append 6144 512 512 124 164
      (@checked_append 6144 256 256 27 97
        (@checked_append 6144 128 128 0 27
          block48
          block49)
        (@checked_append 6400 128 128 50 47
          block50
          block51))
      (@checked_append 6656 256 256 77 87
        (@checked_append 6656 128 128 31 46
          block52
          block53)
        (@checked_append 6912 128 128 41 46
          block54
          block55)))
    (@checked_append 7168 512 512 144 152
      (@checked_append 7168 256 256 52 92
        (@checked_append 7168 128 128 7 45
          block56
          block57)
        (@checked_append 7424 128 128 47 45
          block58
          block59))
      (@checked_append 7680 256 256 70 82
        (@checked_append 7680 128 128 26 44
          block60
          block61)
        (@checked_append 7936 128 128 38 44
          block62
          block63))))

set_option maxRecDepth 8192 in
theorem section4 : checked 8192 2048 228 :=
  (@checked_append 8192 1024 1024 0 228
    (@checked_append 8192 512 512 0 0
      (@checked_append 8192 256 256 0 0
        (@checked_append 8192 128 128 0 0
          block64
          block65)
        (@checked_append 8448 128 128 0 0
          block66
          block67))
      (@checked_append 8704 256 256 0 0
        (@checked_append 8704 128 128 0 0
          block68
          block69)
        (@checked_append 8960 128 128 0 0
          block70
          block71)))
    (@checked_append 9216 512 512 107 121
      (@checked_append 9216 256 256 39 68
        (@checked_append 9216 128 128 0 39
          block72
          block73)
        (@checked_append 9472 128 128 31 37
          block74
          block75))
      (@checked_append 9728 256 256 55 66
        (@checked_append 9728 128 128 19 36
          block76
          block77)
        (@checked_append 9984 128 128 30 36
          block78
          block79))))

set_option maxRecDepth 8192 in
theorem section5 : checked 10240 2048 351 :=
  (@checked_append 10240 1024 1024 162 189
    (@checked_append 10240 512 512 53 109
      (@checked_append 10240 256 256 0 53
        (@checked_append 10240 128 128 0 0
          block80
          block81)
        (@checked_append 10496 128 128 19 34
          block82
          block83))
      (@checked_append 10752 256 256 48 61
        (@checked_append 10752 128 128 15 33
          block84
          block85)
        (@checked_append 11008 128 128 28 33
          block86
          block87)))
    (@checked_append 11264 512 512 90 99
      (@checked_append 11264 256 256 24 66
        (@checked_append 11264 128 128 0 24
          block88
          block89)
        (@checked_append 11520 128 128 34 32
          block90
          block91))
      (@checked_append 11776 256 256 43 56
        (@checked_append 11776 128 128 12 31
          block92
          block93)
        (@checked_append 12032 128 128 25 31
          block94
          block95))))

set_option maxRecDepth 8192 in
theorem section6 : checked 12288 2048 208 :=
  (@checked_append 12288 1024 1024 53 155
    (@checked_append 12288 512 512 0 53
      (@checked_append 12288 256 256 0 0
        (@checked_append 12288 128 128 0 0
          block96
          block97)
        (@checked_append 12544 128 128 0 0
          block98
          block99))
      (@checked_append 12800 256 256 0 53
        (@checked_append 12800 128 128 0 0
          block100
          block101)
        (@checked_append 13056 128 128 25 28
          block102
          block103)))
    (@checked_append 13312 512 512 69 86
      (@checked_append 13312 256 256 14 55
        (@checked_append 13312 128 128 0 14
          block104
          block105)
        (@checked_append 13568 128 128 26 29
          block106
          block107))
      (@checked_append 13824 256 256 33 53
        (@checked_append 13824 128 128 7 26
          block108
          block109)
        (@checked_append 14080 128 128 27 26
          block110
          block111))))

set_option maxRecDepth 8192 in
theorem section7 : checked 14336 2048 200 :=
  (@checked_append 14336 1024 1024 92 108
    (@checked_append 14336 512 512 16 76
      (@checked_append 14336 256 256 0 16
        (@checked_append 14336 128 128 0 0
          block112
          block113)
        (@checked_append 14592 128 128 0 16
          block114
          block115))
      (@checked_append 14848 256 256 28 48
        (@checked_append 14848 128 128 5 23
          block116
          block117)
        (@checked_append 15104 128 128 25 23
          block118
          block119)))
    (@checked_append 15360 512 512 50 58
      (@checked_append 15360 256 256 5 45
        (@checked_append 15360 128 128 0 5
          block120
          block121)
        (@checked_append 15616 128 128 23 22
          block122
          block123))
      (@checked_append 15872 256 256 23 35
        (@checked_append 15872 128 128 2 21
          block124
          block125)
        (@checked_append 16128 128 128 14 21
          block126
          block127))))

set_option maxRecDepth 8192 in
theorem section8 : checked 16384 2048 0 :=
  (@checked_append 16384 1024 1024 0 0
    (@checked_append 16384 512 512 0 0
      (@checked_append 16384 256 256 0 0
        (@checked_append 16384 128 128 0 0
          block128
          block129)
        (@checked_append 16640 128 128 0 0
          block130
          block131))
      (@checked_append 16896 256 256 0 0
        (@checked_append 16896 128 128 0 0
          block132
          block133)
        (@checked_append 17152 128 128 0 0
          block134
          block135)))
    (@checked_append 17408 512 512 0 0
      (@checked_append 17408 256 256 0 0
        (@checked_append 17408 128 128 0 0
          block136
          block137)
        (@checked_append 17664 128 128 0 0
          block138
          block139))
      (@checked_append 17920 256 256 0 0
        (@checked_append 17920 128 128 0 0
          block140
          block141)
        (@checked_append 18176 128 128 0 0
          block142
          block143))))

set_option maxRecDepth 8192 in
theorem section9 : checked 18432 2048 0 :=
  (@checked_append 18432 1024 1024 0 0
    (@checked_append 18432 512 512 0 0
      (@checked_append 18432 256 256 0 0
        (@checked_append 18432 128 128 0 0
          block144
          block145)
        (@checked_append 18688 128 128 0 0
          block146
          block147))
      (@checked_append 18944 256 256 0 0
        (@checked_append 18944 128 128 0 0
          block148
          block149)
        (@checked_append 19200 128 128 0 0
          block150
          block151)))
    (@checked_append 19456 512 512 0 0
      (@checked_append 19456 256 256 0 0
        (@checked_append 19456 128 128 0 0
          block152
          block153)
        (@checked_append 19712 128 128 0 0
          block154
          block155))
      (@checked_append 19968 256 256 0 0
        (@checked_append 19968 128 128 0 0
          block156
          block157)
        (@checked_append 20224 128 128 0 0
          block158
          block159))))

set_option maxRecDepth 8192 in
theorem section10 : checked 20480 2048 64 :=
  (@checked_append 20480 1024 1024 0 64
    (@checked_append 20480 512 512 0 0
      (@checked_append 20480 256 256 0 0
        (@checked_append 20480 128 128 0 0
          block160
          block161)
        (@checked_append 20736 128 128 0 0
          block162
          block163))
      (@checked_append 20992 256 256 0 0
        (@checked_append 20992 128 128 0 0
          block164
          block165)
        (@checked_append 21248 128 128 0 0
          block166
          block167)))
    (@checked_append 21504 512 512 32 32
      (@checked_append 21504 256 256 0 32
        (@checked_append 21504 128 128 0 0
          block168
          block169)
        (@checked_append 21760 128 128 15 17
          block170
          block171))
      (@checked_append 22016 256 256 12 20
        (@checked_append 22016 128 128 0 12
          block172
          block173)
        (@checked_append 22272 128 128 8 12
          block174
          block175))))

set_option maxRecDepth 8192 in
theorem section11 : checked 22528 2048 70 :=
  (@checked_append 22528 1024 1024 32 38
    (@checked_append 22528 512 512 0 32
      (@checked_append 22528 256 256 0 0
        (@checked_append 22528 128 128 0 0
          block176
          block177)
        (@checked_append 22784 128 128 0 0
          block178
          block179))
      (@checked_append 23040 256 256 7 25
        (@checked_append 23040 128 128 0 7
          block180
          block181)
        (@checked_append 23296 128 128 14 11
          block182
          block183)))
    (@checked_append 23552 512 512 15 23
      (@checked_append 23552 256 256 0 15
        (@checked_append 23552 128 128 0 0
          block184
          block185)
        (@checked_append 23808 128 128 5 10
          block186
          block187))
      (@checked_append 24064 256 256 9 14
        (@checked_append 24064 128 128 0 9
          block188
          block189)
        (@checked_append 24320 128 128 5 9
          block190
          block191))))

set_option maxRecDepth 8192 in
theorem section12 : checked 24576 2048 0 :=
  (@checked_append 24576 1024 1024 0 0
    (@checked_append 24576 512 512 0 0
      (@checked_append 24576 256 256 0 0
        (@checked_append 24576 128 128 0 0
          block192
          block193)
        (@checked_append 24832 128 128 0 0
          block194
          block195))
      (@checked_append 25088 256 256 0 0
        (@checked_append 25088 128 128 0 0
          block196
          block197)
        (@checked_append 25344 128 128 0 0
          block198
          block199)))
    (@checked_append 25600 512 512 0 0
      (@checked_append 25600 256 256 0 0
        (@checked_append 25600 128 128 0 0
          block200
          block201)
        (@checked_append 25856 128 128 0 0
          block202
          block203))
      (@checked_append 26112 256 256 0 0
        (@checked_append 26112 128 128 0 0
          block204
          block205)
        (@checked_append 26368 128 128 0 0
          block206
          block207))))

set_option maxRecDepth 8192 in
theorem section13 : checked 26624 2048 20 :=
  (@checked_append 26624 1024 1024 0 20
    (@checked_append 26624 512 512 0 0
      (@checked_append 26624 256 256 0 0
        (@checked_append 26624 128 128 0 0
          block208
          block209)
        (@checked_append 26880 128 128 0 0
          block210
          block211))
      (@checked_append 27136 256 256 0 0
        (@checked_append 27136 128 128 0 0
          block212
          block213)
        (@checked_append 27392 128 128 0 0
          block214
          block215)))
    (@checked_append 27648 512 512 8 12
      (@checked_append 27648 256 256 0 8
        (@checked_append 27648 128 128 0 0
          block216
          block217)
        (@checked_append 27904 128 128 0 8
          block218
          block219))
      (@checked_append 28160 256 256 4 8
        (@checked_append 28160 128 128 0 4
          block220
          block221)
        (@checked_append 28416 128 128 3 5
          block222
          block223))))

set_option maxRecDepth 8192 in
theorem section14 : checked 28672 2048 10 :=
  (@checked_append 28672 1024 1024 0 10
    (@checked_append 28672 512 512 0 0
      (@checked_append 28672 256 256 0 0
        (@checked_append 28672 128 128 0 0
          block224
          block225)
        (@checked_append 28928 128 128 0 0
          block226
          block227))
      (@checked_append 29184 256 256 0 0
        (@checked_append 29184 128 128 0 0
          block228
          block229)
        (@checked_append 29440 128 128 0 0
          block230
          block231)))
    (@checked_append 29696 512 512 0 10
      (@checked_append 29696 256 256 0 0
        (@checked_append 29696 128 128 0 0
          block232
          block233)
        (@checked_append 29952 128 128 0 0
          block234
          block235))
      (@checked_append 30208 256 256 0 10
        (@checked_append 30208 128 128 0 0
          block236
          block237)
        (@checked_append 30464 128 128 6 4
          block238
          block239))))

set_option maxRecDepth 8192 in
theorem section15 : checked 30720 2048 23 :=
  (@checked_append 30720 1024 1024 2 21
    (@checked_append 30720 512 512 0 2
      (@checked_append 30720 256 256 0 0
        (@checked_append 30720 128 128 0 0
          block240
          block241)
        (@checked_append 30976 128 128 0 0
          block242
          block243))
      (@checked_append 31232 256 256 0 2
        (@checked_append 31232 128 128 0 0
          block244
          block245)
        (@checked_append 31488 128 128 0 2
          block246
          block247)))
    (@checked_append 31744 512 512 3 18
      (@checked_append 31744 256 256 0 3
        (@checked_append 31744 128 128 0 0
          block248
          block249)
        (@checked_append 32000 128 128 0 3
          block250
          block251))
      (@checked_append 32256 256 256 1 17
        (@checked_append 32256 128 128 0 1
          block252
          block253)
        (@checked_append 32512 128 128 1 16
          block254
          block255))))

set_option maxRecDepth 8192 in
theorem section16 : checked 32768 2048 0 :=
  (@checked_append 32768 1024 1024 0 0
    (@checked_append 32768 512 512 0 0
      (@checked_append 32768 256 256 0 0
        (@checked_append 32768 128 128 0 0
          block256
          block257)
        (@checked_append 33024 128 128 0 0
          block258
          block259))
      (@checked_append 33280 256 256 0 0
        (@checked_append 33280 128 128 0 0
          block260
          block261)
        (@checked_append 33536 128 128 0 0
          block262
          block263)))
    (@checked_append 33792 512 512 0 0
      (@checked_append 33792 256 256 0 0
        (@checked_append 33792 128 128 0 0
          block264
          block265)
        (@checked_append 34048 128 128 0 0
          block266
          block267))
      (@checked_append 34304 256 256 0 0
        (@checked_append 34304 128 128 0 0
          block268
          block269)
        (@checked_append 34560 128 128 0 0
          block270
          block271))))

set_option maxRecDepth 8192 in
theorem section17 : checked 34816 2048 0 :=
  (@checked_append 34816 1024 1024 0 0
    (@checked_append 34816 512 512 0 0
      (@checked_append 34816 256 256 0 0
        (@checked_append 34816 128 128 0 0
          block272
          block273)
        (@checked_append 35072 128 128 0 0
          block274
          block275))
      (@checked_append 35328 256 256 0 0
        (@checked_append 35328 128 128 0 0
          block276
          block277)
        (@checked_append 35584 128 128 0 0
          block278
          block279)))
    (@checked_append 35840 512 512 0 0
      (@checked_append 35840 256 256 0 0
        (@checked_append 35840 128 128 0 0
          block280
          block281)
        (@checked_append 36096 128 128 0 0
          block282
          block283))
      (@checked_append 36352 256 256 0 0
        (@checked_append 36352 128 128 0 0
          block284
          block285)
        (@checked_append 36608 128 128 0 0
          block286
          block287))))

set_option maxRecDepth 8192 in
theorem section18 : checked 36864 2048 0 :=
  (@checked_append 36864 1024 1024 0 0
    (@checked_append 36864 512 512 0 0
      (@checked_append 36864 256 256 0 0
        (@checked_append 36864 128 128 0 0
          block288
          block289)
        (@checked_append 37120 128 128 0 0
          block290
          block291))
      (@checked_append 37376 256 256 0 0
        (@checked_append 37376 128 128 0 0
          block292
          block293)
        (@checked_append 37632 128 128 0 0
          block294
          block295)))
    (@checked_append 37888 512 512 0 0
      (@checked_append 37888 256 256 0 0
        (@checked_append 37888 128 128 0 0
          block296
          block297)
        (@checked_append 38144 128 128 0 0
          block298
          block299))
      (@checked_append 38400 256 256 0 0
        (@checked_append 38400 128 128 0 0
          block300
          block301)
        (@checked_append 38656 128 128 0 0
          block302
          block303))))

set_option maxRecDepth 8192 in
theorem section19 : checked 38912 2048 0 :=
  (@checked_append 38912 1024 1024 0 0
    (@checked_append 38912 512 512 0 0
      (@checked_append 38912 256 256 0 0
        (@checked_append 38912 128 128 0 0
          block304
          block305)
        (@checked_append 39168 128 128 0 0
          block306
          block307))
      (@checked_append 39424 256 256 0 0
        (@checked_append 39424 128 128 0 0
          block308
          block309)
        (@checked_append 39680 128 128 0 0
          block310
          block311)))
    (@checked_append 39936 512 512 0 0
      (@checked_append 39936 256 256 0 0
        (@checked_append 39936 128 128 0 0
          block312
          block313)
        (@checked_append 40192 128 128 0 0
          block314
          block315))
      (@checked_append 40448 256 256 0 0
        (@checked_append 40448 128 128 0 0
          block316
          block317)
        (@checked_append 40704 128 128 0 0
          block318
          block319))))

set_option maxRecDepth 8192 in
theorem section20 : checked 40960 2048 0 :=
  (@checked_append 40960 1024 1024 0 0
    (@checked_append 40960 512 512 0 0
      (@checked_append 40960 256 256 0 0
        (@checked_append 40960 128 128 0 0
          block320
          block321)
        (@checked_append 41216 128 128 0 0
          block322
          block323))
      (@checked_append 41472 256 256 0 0
        (@checked_append 41472 128 128 0 0
          block324
          block325)
        (@checked_append 41728 128 128 0 0
          block326
          block327)))
    (@checked_append 41984 512 512 0 0
      (@checked_append 41984 256 256 0 0
        (@checked_append 41984 128 128 0 0
          block328
          block329)
        (@checked_append 42240 128 128 0 0
          block330
          block331))
      (@checked_append 42496 256 256 0 0
        (@checked_append 42496 128 128 0 0
          block332
          block333)
        (@checked_append 42752 128 128 0 0
          block334
          block335))))

set_option maxRecDepth 8192 in
theorem section21 : checked 43008 2048 0 :=
  (@checked_append 43008 1024 1024 0 0
    (@checked_append 43008 512 512 0 0
      (@checked_append 43008 256 256 0 0
        (@checked_append 43008 128 128 0 0
          block336
          block337)
        (@checked_append 43264 128 128 0 0
          block338
          block339))
      (@checked_append 43520 256 256 0 0
        (@checked_append 43520 128 128 0 0
          block340
          block341)
        (@checked_append 43776 128 128 0 0
          block342
          block343)))
    (@checked_append 44032 512 512 0 0
      (@checked_append 44032 256 256 0 0
        (@checked_append 44032 128 128 0 0
          block344
          block345)
        (@checked_append 44288 128 128 0 0
          block346
          block347))
      (@checked_append 44544 256 256 0 0
        (@checked_append 44544 128 128 0 0
          block348
          block349)
        (@checked_append 44800 128 128 0 0
          block350
          block351))))

set_option maxRecDepth 8192 in
theorem section22 : checked 45056 2048 0 :=
  (@checked_append 45056 1024 1024 0 0
    (@checked_append 45056 512 512 0 0
      (@checked_append 45056 256 256 0 0
        (@checked_append 45056 128 128 0 0
          block352
          block353)
        (@checked_append 45312 128 128 0 0
          block354
          block355))
      (@checked_append 45568 256 256 0 0
        (@checked_append 45568 128 128 0 0
          block356
          block357)
        (@checked_append 45824 128 128 0 0
          block358
          block359)))
    (@checked_append 46080 512 512 0 0
      (@checked_append 46080 256 256 0 0
        (@checked_append 46080 128 128 0 0
          block360
          block361)
        (@checked_append 46336 128 128 0 0
          block362
          block363))
      (@checked_append 46592 256 256 0 0
        (@checked_append 46592 128 128 0 0
          block364
          block365)
        (@checked_append 46848 128 128 0 0
          block366
          block367))))

set_option maxRecDepth 8192 in
theorem section23 : checked 47104 2048 0 :=
  (@checked_append 47104 1024 1024 0 0
    (@checked_append 47104 512 512 0 0
      (@checked_append 47104 256 256 0 0
        (@checked_append 47104 128 128 0 0
          block368
          block369)
        (@checked_append 47360 128 128 0 0
          block370
          block371))
      (@checked_append 47616 256 256 0 0
        (@checked_append 47616 128 128 0 0
          block372
          block373)
        (@checked_append 47872 128 128 0 0
          block374
          block375)))
    (@checked_append 48128 512 512 0 0
      (@checked_append 48128 256 256 0 0
        (@checked_append 48128 128 128 0 0
          block376
          block377)
        (@checked_append 48384 128 128 0 0
          block378
          block379))
      (@checked_append 48640 256 256 0 0
        (@checked_append 48640 128 128 0 0
          block380
          block381)
        (@checked_append 48896 128 128 0 0
          block382
          block383))))

set_option maxRecDepth 8192 in
theorem section24 : checked 49152 2048 0 :=
  (@checked_append 49152 1024 1024 0 0
    (@checked_append 49152 512 512 0 0
      (@checked_append 49152 256 256 0 0
        (@checked_append 49152 128 128 0 0
          block384
          block385)
        (@checked_append 49408 128 128 0 0
          block386
          block387))
      (@checked_append 49664 256 256 0 0
        (@checked_append 49664 128 128 0 0
          block388
          block389)
        (@checked_append 49920 128 128 0 0
          block390
          block391)))
    (@checked_append 50176 512 512 0 0
      (@checked_append 50176 256 256 0 0
        (@checked_append 50176 128 128 0 0
          block392
          block393)
        (@checked_append 50432 128 128 0 0
          block394
          block395))
      (@checked_append 50688 256 256 0 0
        (@checked_append 50688 128 128 0 0
          block396
          block397)
        (@checked_append 50944 128 128 0 0
          block398
          block399))))

set_option maxRecDepth 8192 in
theorem section25 : checked 51200 2048 0 :=
  (@checked_append 51200 1024 1024 0 0
    (@checked_append 51200 512 512 0 0
      (@checked_append 51200 256 256 0 0
        (@checked_append 51200 128 128 0 0
          block400
          block401)
        (@checked_append 51456 128 128 0 0
          block402
          block403))
      (@checked_append 51712 256 256 0 0
        (@checked_append 51712 128 128 0 0
          block404
          block405)
        (@checked_append 51968 128 128 0 0
          block406
          block407)))
    (@checked_append 52224 512 512 0 0
      (@checked_append 52224 256 256 0 0
        (@checked_append 52224 128 128 0 0
          block408
          block409)
        (@checked_append 52480 128 128 0 0
          block410
          block411))
      (@checked_append 52736 256 256 0 0
        (@checked_append 52736 128 128 0 0
          block412
          block413)
        (@checked_append 52992 128 128 0 0
          block414
          block415))))

set_option maxRecDepth 8192 in
theorem section26 : checked 53248 2048 0 :=
  (@checked_append 53248 1024 1024 0 0
    (@checked_append 53248 512 512 0 0
      (@checked_append 53248 256 256 0 0
        (@checked_append 53248 128 128 0 0
          block416
          block417)
        (@checked_append 53504 128 128 0 0
          block418
          block419))
      (@checked_append 53760 256 256 0 0
        (@checked_append 53760 128 128 0 0
          block420
          block421)
        (@checked_append 54016 128 128 0 0
          block422
          block423)))
    (@checked_append 54272 512 512 0 0
      (@checked_append 54272 256 256 0 0
        (@checked_append 54272 128 128 0 0
          block424
          block425)
        (@checked_append 54528 128 128 0 0
          block426
          block427))
      (@checked_append 54784 256 256 0 0
        (@checked_append 54784 128 128 0 0
          block428
          block429)
        (@checked_append 55040 128 128 0 0
          block430
          block431))))

set_option maxRecDepth 8192 in
theorem section27 : checked 55296 2048 0 :=
  (@checked_append 55296 1024 1024 0 0
    (@checked_append 55296 512 512 0 0
      (@checked_append 55296 256 256 0 0
        (@checked_append 55296 128 128 0 0
          block432
          block433)
        (@checked_append 55552 128 128 0 0
          block434
          block435))
      (@checked_append 55808 256 256 0 0
        (@checked_append 55808 128 128 0 0
          block436
          block437)
        (@checked_append 56064 128 128 0 0
          block438
          block439)))
    (@checked_append 56320 512 512 0 0
      (@checked_append 56320 256 256 0 0
        (@checked_append 56320 128 128 0 0
          block440
          block441)
        (@checked_append 56576 128 128 0 0
          block442
          block443))
      (@checked_append 56832 256 256 0 0
        (@checked_append 56832 128 128 0 0
          block444
          block445)
        (@checked_append 57088 128 128 0 0
          block446
          block447))))

set_option maxRecDepth 8192 in
theorem section28 : checked 57344 2048 0 :=
  (@checked_append 57344 1024 1024 0 0
    (@checked_append 57344 512 512 0 0
      (@checked_append 57344 256 256 0 0
        (@checked_append 57344 128 128 0 0
          block448
          block449)
        (@checked_append 57600 128 128 0 0
          block450
          block451))
      (@checked_append 57856 256 256 0 0
        (@checked_append 57856 128 128 0 0
          block452
          block453)
        (@checked_append 58112 128 128 0 0
          block454
          block455)))
    (@checked_append 58368 512 512 0 0
      (@checked_append 58368 256 256 0 0
        (@checked_append 58368 128 128 0 0
          block456
          block457)
        (@checked_append 58624 128 128 0 0
          block458
          block459))
      (@checked_append 58880 256 256 0 0
        (@checked_append 58880 128 128 0 0
          block460
          block461)
        (@checked_append 59136 128 128 0 0
          block462
          block463))))

set_option maxRecDepth 8192 in
theorem section29 : checked 59392 2048 0 :=
  (@checked_append 59392 1024 1024 0 0
    (@checked_append 59392 512 512 0 0
      (@checked_append 59392 256 256 0 0
        (@checked_append 59392 128 128 0 0
          block464
          block465)
        (@checked_append 59648 128 128 0 0
          block466
          block467))
      (@checked_append 59904 256 256 0 0
        (@checked_append 59904 128 128 0 0
          block468
          block469)
        (@checked_append 60160 128 128 0 0
          block470
          block471)))
    (@checked_append 60416 512 512 0 0
      (@checked_append 60416 256 256 0 0
        (@checked_append 60416 128 128 0 0
          block472
          block473)
        (@checked_append 60672 128 128 0 0
          block474
          block475))
      (@checked_append 60928 256 256 0 0
        (@checked_append 60928 128 128 0 0
          block476
          block477)
        (@checked_append 61184 128 128 0 0
          block478
          block479))))

set_option maxRecDepth 8192 in
theorem section30 : checked 61440 2048 0 :=
  (@checked_append 61440 1024 1024 0 0
    (@checked_append 61440 512 512 0 0
      (@checked_append 61440 256 256 0 0
        (@checked_append 61440 128 128 0 0
          block480
          block481)
        (@checked_append 61696 128 128 0 0
          block482
          block483))
      (@checked_append 61952 256 256 0 0
        (@checked_append 61952 128 128 0 0
          block484
          block485)
        (@checked_append 62208 128 128 0 0
          block486
          block487)))
    (@checked_append 62464 512 512 0 0
      (@checked_append 62464 256 256 0 0
        (@checked_append 62464 128 128 0 0
          block488
          block489)
        (@checked_append 62720 128 128 0 0
          block490
          block491))
      (@checked_append 62976 256 256 0 0
        (@checked_append 62976 128 128 0 0
          block492
          block493)
        (@checked_append 63232 128 128 0 0
          block494
          block495))))

set_option maxRecDepth 8192 in
theorem section31 : checked 63488 2048 1 :=
  (@checked_append 63488 1024 1024 0 1
    (@checked_append 63488 512 512 0 0
      (@checked_append 63488 256 256 0 0
        (@checked_append 63488 128 128 0 0
          block496
          block497)
        (@checked_append 63744 128 128 0 0
          block498
          block499))
      (@checked_append 64000 256 256 0 0
        (@checked_append 64000 128 128 0 0
          block500
          block501)
        (@checked_append 64256 128 128 0 0
          block502
          block503)))
    (@checked_append 64512 512 512 0 1
      (@checked_append 64512 256 256 0 0
        (@checked_append 64512 128 128 0 0
          block504
          block505)
        (@checked_append 64768 128 128 0 0
          block506
          block507))
      (@checked_append 65024 256 256 0 1
        (@checked_append 65024 128 128 0 0
          block508
          block509)
        (@checked_append 65280 128 128 0 1
          block510
          block511))))

set_option maxRecDepth 8192 in
theorem census : checked 0 65536 4348 :=
  (@checked_append 0 32768 32768 4347 1
    (@checked_append 0 16384 16384 4160 187
      (@checked_append 0 8192 8192 3173 987
        (@checked_append 0 4096 4096 1907 1266
          (@checked_append 0 2048 2048 1041 866
            section0
            section1)
          (@checked_append 4096 2048 2048 682 584
            section2
            section3))
        (@checked_append 8192 4096 4096 579 408
          (@checked_append 8192 2048 2048 228 351
            section4
            section5)
          (@checked_append 12288 2048 2048 208 200
            section6
            section7)))
      (@checked_append 16384 8192 8192 134 53
        (@checked_append 16384 4096 4096 0 134
          (@checked_append 16384 2048 2048 0 0
            section8
            section9)
          (@checked_append 20480 2048 2048 64 70
            section10
            section11))
        (@checked_append 24576 4096 4096 20 33
          (@checked_append 24576 2048 2048 0 20
            section12
            section13)
          (@checked_append 28672 2048 2048 10 23
            section14
            section15))))
    (@checked_append 32768 16384 16384 0 1
      (@checked_append 32768 8192 8192 0 0
        (@checked_append 32768 4096 4096 0 0
          (@checked_append 32768 2048 2048 0 0
            section16
            section17)
          (@checked_append 36864 2048 2048 0 0
            section18
            section19))
        (@checked_append 40960 4096 4096 0 0
          (@checked_append 40960 2048 2048 0 0
            section20
            section21)
          (@checked_append 45056 2048 2048 0 0
            section22
            section23)))
      (@checked_append 49152 8192 8192 0 1
        (@checked_append 49152 4096 4096 0 0
          (@checked_append 49152 2048 2048 0 0
            section24
            section25)
          (@checked_append 53248 2048 2048 0 0
            section26
            section27))
        (@checked_append 57344 4096 4096 0 1
          (@checked_append 57344 2048 2048 0 0
            section28
            section29)
          (@checked_append 61440 2048 2048 0 1
            section30
            section31)))))


theorem or_split (n a b : ℕ) (ha : a < 2^n) :
    a ||| (b * 2^n) = a + b * 2^n := by
  induction n generalizing a with
  | zero =>
    have h : a = 0 := by simpa using ha
    simp [h]
  | succ n ih =>
    have hlo : a / 2 < 2^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa only [pow_succ] using ha
    have hbit : Nat.bit (a.testBit 0) (a/2) = a := by
      simpa [Nat.shiftRight_eq_div_pow] using Nat.bit_testBit_zero_shiftRight_one a
    have hhi : Nat.bit false (b * 2^n) = b * 2^(n+1) := by
      simp [Nat.bit, pow_succ] <;> ac_rfl
    calc
      _ = Nat.bit (a.testBit 0) (a/2) ||| Nat.bit false (b * 2^n) := by rw [hbit, hhi]
      _ = Nat.bit (a.testBit 0) ((a/2) ||| (b * 2^n)) := by rw [Nat.lor_bit, Bool.or_false]
      _ = Nat.bit (a.testBit 0) (a/2 + b * 2^n) := by rw [ih _ hlo]
      _ = _ := by
        rw [← hbit, ← hhi]
        cases a.testBit 0 <;> simp [Nat.bit] <;> omega

theorem shiftWord_spec (x k : ℕ) :
    shiftWord x k = ((BitVec.ofNat 16 x).rotateRight k).toNat := by
  rw [BitVec.toNat_rotateRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq_mul_pow]
  change shiftWord x k =
    (x % 65536 / 2^(k%16)) ||| ((x % 65536 * 2^(16-k%16)) % 65536)
  let q := k%16
  let z := x%65536
  have qlt : q < 16 := Nat.mod_lt _ (by decide)
  have hpow : 2^(16-q) * 2^q = 65536 := by
    rw [← pow_add, show 16-q+q = 16 by omega]
    rfl
  have hlo : z / 2^q < 2^(16-q) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [hpow]
    exact Nat.mod_lt _ (by decide)
  have hhi : z * 2^(16-q) % 65536 = (z % 2^q) * 2^(16-q) := by
    rw [← hpow, Nat.mul_comm z, Nat.mul_mod_mul_left, Nat.mul_comm]
  change z / 2^q + (z * 2^(16-q) % 65536) =
    (z / 2^q) ||| (z * 2^(16-q) % 65536)
  rw [hhi, or_split _ _ _ hlo]

def index (i : ℕ) : Fin 16 := ⟨i % 16, Nat.mod_lt _ (by decide)⟩

def decode (x : ℕ) (i : Fin 16) : Bool := (BitVec.ofNat 16 x).getLsbD i.val

def encodeBits (w : Fin 16 → Bool) : BitVec 16 :=
  (BitVec.ofBoolListLE (List.ofFn w)).cast (by simp)

theorem decode_encode (w : Fin 16 → Bool) : decode (encodeBits w).toNat = w := by
  funext i
  simp only [decode, BitVec.ofNat_toNat, BitVec.getLsbD_setWidth, decide_eq_true_eq.mpr i.isLt, Bool.true_and,
    encodeBits, BitVec.getLsbD_cast,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos i.isLt, Option.getD_some]

theorem decode_inj {x y : ℕ} (hx : x < 65536) (hy : y < 65536)
    (h : decode x = decode y) : x = y := by
  have hbits : BitVec.ofNat 16 x = BitVec.ofNat 16 y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact congrFun h ⟨i, hi⟩
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using
    congrArg BitVec.toNat hbits

theorem shift_lt (x k : ℕ) : shiftWord x k < 65536 := by
  rw [shiftWord_spec]
  exact ((BitVec.ofNat 16 x).rotateRight k).isLt

theorem flip_lt (x i : ℕ) : flipWord x i < 65536 :=
  (BitVec.ofNat 16 x ^^^ BitVec.twoPow 16 i).isLt

theorem decode_shift (x k : ℕ) (i : Fin 16) :
    decode (shiftWord x k) i = decode x (index (i.val + k)) := by
  simp only [decode, shiftWord_spec, BitVec.ofNat_toNat, BitVec.getLsbD_setWidth,
    decide_eq_true_eq.mpr i.isLt, Bool.true_and, BitVec.getLsbD_rotateRight]
  by_cases h : i.val < 16 - k % 16
  · simp only [decide_eq_true_eq.mpr h, Bool.cond_true]
    congr 1
    have hi := i.isLt
    change k % 16 + i.val = (i.val + k) % 16
    omega
  · simp only [decide_eq_false_iff_not.mpr h, Bool.cond_false]
    congr 1
    have hi := i.isLt
    change i.val - (16 - k % 16) = (i.val + k) % 16
    omega

theorem decode_flip (x j : ℕ) (i : Fin 16) (h : i.val ≠ j) :
    decode (flipWord x j) i = decode x i := by
  simp only [decode, flipWord, BitVec.ofNat_toNat, BitVec.getLsbD_setWidth,
    decide_eq_true_eq.mpr i.isLt, Bool.true_and, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow,
    decide_eq_false_iff_not.mpr (Ne.symm h), Bool.and_false, Bool.xor_false]

theorem shift_add (x a b : ℕ) :
    shiftWord (shiftWord x a) b = shiftWord x ((a + b) % 16) := by
  apply decode_inj (shift_lt ..) (shift_lt ..)
  funext i
  simp only [decode_shift]
  congr 1
  apply Fin.ext
  change ((i.val + b) % 16 + a) % 16 = (i.val + (a + b) % 16) % 16
  omega

theorem shift_zero (x : ℕ) (hx : x < 65536) : shiftWord x 0 = x := by
  apply decode_inj (shift_lt ..) hx
  funext i
  rw [decode_shift]
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem mem_orbit (x w : ℕ) :
    w ∈ orbitWords x ↔ ∃ k < 16, shiftWord x k = w := by
  simp [orbitWords]

theorem representative_mem (x : ℕ) : representative x ∈ orbitWords x :=
  List.min_mem _

theorem representative_le {x y : ℕ} (h : y ∈ orbitWords x) :
    representative x ≤ y :=
  List.min_le_of_mem h

theorem representative_lt (x : ℕ) : representative x < 65536 := by
  obtain ⟨k, _, hk⟩ := (mem_orbit ..).mp (representative_mem x)
  exact hk ▸ shift_lt x k

theorem representative_shift (x k : ℕ) (hk : k < 16) :
    representative (shiftWord x k) = representative x := by
  apply Nat.le_antisymm
  · apply representative_le
    obtain ⟨a, ha, he⟩ := (mem_orbit ..).mp (representative_mem x)
    apply (mem_orbit ..).mpr
    refine ⟨(a + 16 - k) % 16, Nat.mod_lt _ (by decide), ?_⟩
    rw [shift_add, ← he]
    congr 1
    omega
  · apply representative_le
    obtain ⟨a, _, he⟩ := (mem_orbit ..).mp (representative_mem (shiftWord x k))
    apply (mem_orbit ..).mpr
    exact ⟨(k + a) % 16, Nat.mod_lt _ (by decide), (shift_add x k a).symm.trans he⟩

theorem representative_idem (x : ℕ) : representative (representative x) = representative x := by
  obtain ⟨k, hk, he⟩ := (mem_orbit ..).mp (representative_mem x)
  exact (congrArg representative he.symm).trans (representative_shift x k hk)

theorem relative_shift {x y : ℕ} (hx : x < 65536)
    (h : representative x = representative y) :
    ∃ k < 16, x = shiftWord y k := by
  obtain ⟨a, ha, ea⟩ := (mem_orbit ..).mp (representative_mem x)
  obtain ⟨b, hb, eb⟩ := (mem_orbit ..).mp (representative_mem y)
  refine ⟨(b + 16 - a) % 16, Nat.mod_lt _ (by decide), ?_⟩
  have he : shiftWord x a = shiftWord y b := ea.trans (h.trans eb.symm)
  have h' := congrArg (fun z => shiftWord z (16 - a)) he
  simp only [shift_add] at h'
  rw [show (a + (16 - a)) % 16 = 0 by omega, shift_zero x hx,
    show (b + (16 - a)) % 16 = (b + 16 - a) % 16 by omega] at h'
  exact h'

theorem mem_ball {x z : ℕ} :
    z ∈ ball x ↔ ∃ i < 17, representative (flipWord x i) = z := by
  simp [ball, ballWords]

theorem overlap {a b z : ℕ} (ha : z ∈ ball (representative a))
    (hb : z ∈ ball (representative b)) :
    ∃ k : Fin 16, weight (bxor (decode a) (rot k.val (decode b))) ≤ 2 := by
  obtain ⟨i, hi, ei⟩ := mem_ball.mp ha
  obtain ⟨j, hj, ej⟩ := mem_ball.mp hb
  obtain ⟨r, hr, er⟩ := relative_shift (flip_lt ..) (ei.trans ej.symm)
  obtain ⟨p, hp, ep⟩ := (mem_orbit ..).mp (representative_mem a)
  obtain ⟨q, hq, eq⟩ := (mem_orbit ..).mp (representative_mem b)
  let k := index (r + q + 16 - p)
  refine ⟨k, ?_⟩
  let u := index (i + p)
  let v := index (j + p + 16 - r)
  have hs : (Finset.univ.filter (fun s => bxor (decode a) (rot k.val (decode b)) s = true))
      ⊆ ({u, v} : Finset (Fin 16)) := by
    intro s h
    by_contra hn
    have hsu : s ≠ u := fun he => hn (by simp [he])
    have hsv : s ≠ v := fun he => hn (by simp [he])
    let t := index (s.val + 16 - p)
    have ht : t.val ≠ i := by
      intro he
      apply hsu
      apply Fin.ext
      have hslt := s.isLt
      change (s.val + 16 - p) % 16 = i at he
      change s.val = (i + p) % 16
      omega
    have ht' : (index (t.val + r)).val ≠ j := by
      intro he
      apply hsv
      apply Fin.ext
      have hslt := s.isLt
      change ((s.val + 16 - p) % 16 + r) % 16 = j at he
      change s.val = (j + p + 16 - r) % 16
      omega
    have h₁ : index (t.val + p) = s := by
      apply Fin.ext
      have hslt := s.isLt
      change ((s.val + 16 - p) % 16 + p) % 16 = s.val
      omega
    have h₂ : index ((index (t.val + r)).val + q) = index (s.val + k.val) := by
      apply Fin.ext
      change (((s.val + 16 - p) % 16 + r) % 16 + q) % 16 =
        (s.val + (r + q + 16 - p) % 16) % 16
      omega
    have he := congrArg (fun w => decode w t) er
    change decode (flipWord (representative a) i) t =
      decode (shiftWord (flipWord (representative b) j) r) t at he
    rw [decode_shift, decode_flip _ _ _ ht, decode_flip _ _ _ ht', ← ep, ← eq,
      decode_shift, decode_shift, h₁, h₂] at he
    have he' : decode a s = decode b (index (s.val + k.val)) := he
    have hm := (Finset.mem_filter.mp h).2
    change (decode a s ^^ decode b (index (s.val + k.val))) = true at hm
    simp [he'] at hm
  calc
    _ ≤ ({u, v} : Finset (Fin 16)).card := Finset.card_le_card hs
    _ ≤ 2 := by
      by_cases huv : u = v <;> simp [huv]

theorem census_capacity (h : checked 0 65536 4348) :
    ∑ z ∈ Finset.range 65536, mass z = 4348 := by
  have he : (List.range' 0 65536).toFinset = Finset.range 65536 := by
    ext z
    simp [List.mem_range'_1]
  rw [← he, List.sum_toFinset _ List.nodup_range']
  exact h.2

theorem canonical_rep (x : ℕ) : canonical (representative x) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply decide_eq_true_eq.mpr
  have hle : representative (representative x) ≤ shiftWord (representative x) k :=
    representative_le (List.mem_map.mpr ⟨k, hk, rfl⟩)
  rwa [representative_idem] at hle

theorem length_le_mass (l : List ℕ) : l.length ≤ (l.map unitMass).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, unitMass]
      omega

theorem xor_move {a b u v : BitVec 16} (h : a ^^^ u = b ^^^ v) :
    a ^^^ b = u ^^^ v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  have he := congrArg (fun x : BitVec 16 => x.getLsbD k) h
  simp only [BitVec.getLsbD_xor] at *
  have aux (p q r s : Bool) (hh : (p ^^ r) = (q ^^ s)) : (p ^^ q) = (r ^^ s) := by
    cases p <;> cases q <;> cases r <;> cases s <;> simp_all
  exact aux _ _ _ _ he

set_option maxRecDepth 4096 in
theorem masks_sparse_check :
    (List.range 17).all (fun i => (List.range 17).all (fun j =>
      dropTwo (BitVec.twoPow 16 i ^^^ BitVec.twoPow 16 j) == 0)) = true := by
  decide +kernel

theorem masks_sparse (i j : ℕ) (hi : i < 17) (hj : j < 17) :
    dropTwo (BitVec.twoPow 16 i ^^^ BitVec.twoPow 16 j) = 0 := by
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp masks_sparse_check i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj))

theorem masks_inj (i j : ℕ) (hi : i < 17) (hj : j < 17)
    (he : BitVec.twoPow 16 i = BitVec.twoPow 16 j) : i = j := by
  by_contra hn
  by_cases h : i < 16
  · have h' := congrArg (fun x : BitVec 16 => x.getLsbD i) he
    simp only [BitVec.getLsbD_twoPow, decide_eq_true_eq.mpr h,
      decide_eq_false_iff_not.mpr (Ne.symm hn),
      Bool.true_and, Bool.and_false] at h'
    contradiction
  · have h' := congrArg (fun x : BitVec 16 => x.getLsbD j) he
    have hj' : j < 16 := by omega
    simp only [BitVec.getLsbD_twoPow, decide_eq_false_iff_not.mpr h, Bool.false_and,
      decide_eq_true_eq.mpr hj', Bool.true_and] at h'
    contradiction

theorem rotate_xor (x y : BitVec 16) (r : ℕ) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor,
    decide_eq_true_eq.mpr hk, Bool.true_and]
  by_cases h : k < 16 - r % 16 <;> simp [h]

theorem rotate_mask (j r : ℕ) (hr : r < 16) :
    (BitVec.twoPow 16 j).rotateRight r =
      BitVec.twoPow 16 (if j < 16 then (j + 16 - r) % 16 else 16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_twoPow,
    Nat.mod_eq_of_lt hr, decide_eq_true_eq.mpr hk, Bool.true_and]
  by_cases hj : j < 16
  · rw [if_pos hj]
    have hh : (j + 16 - r) % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [decide_eq_true_eq.mpr hj, decide_eq_true_eq.mpr hh, Bool.true_and]
    by_cases hc : k < 16 - r
    · simp only [decide_eq_true_eq.mpr hc, Bool.cond_true]
      have hh' : j = r + k ↔ (j + 16 - r) % 16 = k := by omega
      simp only [hh']
    · simp only [decide_eq_false_iff_not.mpr hc, Bool.cond_false]
      have hh' : j = k - (16 - r) ↔ (j + 16 - r) % 16 = k := by omega
      simp only [hh']
  · rw [if_neg hj]
    simp only [decide_eq_false_iff_not.mpr hj, Bool.false_and]
    cases (decide (k < 16 - r)) <;> rfl

theorem regular_length {x : ℕ} (h : regular x = true) : 17 ≤ (ballWords x).length := by
  let y := BitVec.ofNat 16 x
  have hinj : ∀ i ∈ List.range 17, ∀ j ∈ List.range 17,
      representative (flipWord x i) = representative (flipWord x j) → i = j := by
    intro i hi j hj he
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    obtain ⟨r, hr, eq⟩ := relative_shift (flip_lt ..) he
    have hh := congrArg (BitVec.ofNat 16) eq
    rw [shiftWord_spec] at hh
    change BitVec.ofNat 16 (y ^^^ BitVec.twoPow 16 i).toNat =
        BitVec.ofNat 16
          ((BitVec.ofNat 16 (y ^^^ BitVec.twoPow 16 j).toNat).rotateRight r).toNat at hh
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, rotate_xor] at hh
    by_cases hzero : r = 0
    · subst r
      have hk : BitVec.twoPow 16 i = BitVec.twoPow 16 j := by
        rw [shift_zero _ (flip_lt ..)] at eq
        have h' := congrArg (BitVec.ofNat 16) eq
        simp only [flipWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h'
        simpa using congrArg (fun t => y ^^^ t) h' 
      exact masks_inj i j hi' hj' hk
    · have pos : r - 1 < 15 := by omega
      have test := List.all_eq_true.mp h (r-1) (List.mem_range.mpr pos)
      have er : r - 1 + 1 = r := by omega
      change (dropTwo (y ^^^ BitVec.ofNat 16 (shiftWord x (r - 1 + 1))) != 0) = true at test
      rw [er, shiftWord_spec, BitVec.ofNat_toNat, BitVec.setWidth_eq, xor_move hh, rotate_mask j r hr] at test
      let q := if j < 16 then (j + 16 - r) % 16 else 16
      have hq : q ≤ 16 := by dsimp only [q]; split <;> omega
      have hmask := masks_sparse i q hi' (by omega)
      change (dropTwo (BitVec.twoPow 16 i ^^^ BitVec.twoPow 16 q) != 0) = true at test
      simp [hmask] at test
  have hn := (List.nodup_map_iff_inj_on List.nodup_range).mpr hinj
  simp [ballWords, List.dedup_eq_self.mpr hn]

theorem census_ball (h : checked 0 65536 4348) (x : ℕ) :
    17 ≤ ∑ z ∈ ball (representative x), mass z := by
  have hr := representative_lt x
  have hg := List.all_eq_true.mp h.1 _ (List.mem_range'_1.mpr ⟨Nat.zero_le _, hr⟩)
  have hh : 17 ≤ ((ballWords (representative x)).map unitMass).sum := by
    unfold good at hg
    rw [if_pos (canonical_rep x)] at hg
    split at hg
    · exact le_trans (regular_length ‹regular (representative x) = true›) (length_le_mass _)
    · exact of_decide_eq_true hg
  have he : ∑ z ∈ ball (representative x), mass z =
      ∑ z ∈ ball (representative x), unitMass z := by
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨i, _, rfl⟩ := (mem_ball (x := representative x)).mp hz
    rw [mass, if_pos (canonical_rep _)]
  rw [he]
  unfold ball
  have hn : (ballWords (representative x)).Nodup := List.nodup_dedup _
  rw [List.sum_toFinset unitMass hn]
  exact hh

end CircularPacking16

open CircularPacking16 OMA.S_mo_488814

set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488814.main) := by
  intro H
  obtain ⟨g, _, hg⟩ := H 8 (by decide)
  let S : Finset (Fin 8 → Bool) := Finset.univ
  let B (x : Fin 8 → Bool) := ball (representative (encodeBits (g x)).toNat)
  have hd : Set.PairwiseDisjoint (↑S) B := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨k, hk⟩ := overlap hz hz'
    rw [decode_encode, decode_encode] at hk
    have hm : circDist (by decide : 0 < 16) (g x) (g y) ≤
        weight (bxor (g x) (rot k.val (g y))) := by
      unfold circDist
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    exact (not_lt_of_ge (hm.trans hk)) (hg x y hxy)
  have hsub : S.biUnion B ⊆ Finset.range 65536 := by
    intro z hz
    have hz' : ∃ x ∈ S, z ∈ B x := (Finset.mem_biUnion (s := S) (t := B)).mp hz
    rcases hz' with ⟨x, _, hx⟩
    change z ∈ ball (representative (encodeBits (g x)).toNat) at hx
    obtain ⟨i, _, hi⟩ := (mem_ball (x := representative (encodeBits (g x)).toNat)).mp hx
    have hlt := representative_lt (flipWord (representative (encodeBits (g x)).toNat) i)
    exact Finset.mem_range.mpr (hi ▸ hlt)
  have hsize : S.card = 256 := by
    simp [S]
  have hb : 256 * 17 ≤ 4348 := calc
    256 * 17 = ∑ _x ∈ S, (17 : ℕ) := by simp [hsize]
    _ ≤ ∑ x ∈ S, ∑ z ∈ B x, mass z :=
      Finset.sum_le_sum fun x _ => census_ball census _
    _ = ∑ z ∈ S.biUnion B, mass z := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ z ∈ Finset.range 65536, mass z := Finset.sum_le_sum_of_subset hsub
    _ = 4348 := census_capacity census
  omega
