import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin

-- Step sync-avoiding-word-2n-2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction sync-avoiding-word-2n-2.R1.H1.R1.H1.R1
-- Credit: @natejohn86nh

namespace Sync5H1


private def pow2 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | _ => 0

private def bit (m k : Nat) : Bool := (m / pow2 k) % 2 == 1

private def pop8 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) +
  ((m / 16) % 2) + ((m / 32) % 2) + ((m / 64) % 2) + ((m / 128) % 2)

private def pop16 (m : Nat) : Nat := pop8 (m % 256) + pop8 (m / 256)

private def isDown8 (m : Nat) : Bool :=
  (!bit m 1 || bit m 0) &&
  (!bit m 2 || bit m 0) &&
  (!bit m 3 || (bit m 1 && bit m 2)) &&
  (!bit m 4 || bit m 0) &&
  (!bit m 5 || (bit m 1 && bit m 4)) &&
  (!bit m 6 || (bit m 2 && bit m 4)) &&
  (!bit m 7 || (bit m 3 && bit m 5 && bit m 6))

private def sub8 (a b : Nat) : Bool :=
  (!bit a 0 || bit b 0) && (!bit a 1 || bit b 1) && (!bit a 2 || bit b 2) && (!bit a 3 || bit b 3) &&
  (!bit a 4 || bit b 4) && (!bit a 5 || bit b 5) && (!bit a 6 || bit b 6) && (!bit a 7 || bit b 7)

private def sub16 (a b : Nat) : Bool := sub8 (a % 256) (b % 256) && sub8 (a / 256) (b / 256)

private def down8Lit : List Nat := [0, 1, 3, 5, 7, 15, 17, 19, 21, 23, 31, 51, 55, 63, 85, 87, 95, 119, 127, 255]

private def down16Lit : List Nat := [0, 1, 257, 3, 259, 771, 5, 261, 1285, 7, 263, 775, 1287, 1799, 15, 271, 783, 1295, 1807, 3855, 17, 273, 4369, 19, 275, 787, 4371, 4883, 21, 277, 1301, 4373, 5397, 23, 279, 791, 1303, 1815, 4375, 4887, 5399, 5911, 31, 287, 799, 1311, 1823, 3871, 4383, 4895, 5407, 5919, 7967, 51, 307, 819, 4403, 4915, 13107, 55, 311, 823, 1335, 1847, 4407, 4919, 5431, 5943, 13111, 14135, 63, 319, 831, 1343, 1855, 3903, 4415, 4927, 5439, 5951, 7999, 13119, 14143, 16191, 85, 341, 1365, 4437, 5461, 21845, 87, 343, 855, 1367, 1879, 4439, 4951, 5463, 5975, 21847, 22359, 95, 351, 863, 1375, 1887, 3935, 4447, 4959, 5471, 5983, 8031, 21855, 22367, 24415, 119, 375, 887, 1399, 1911, 4471, 4983, 5495, 6007, 13175, 14199, 21879, 22391, 30583, 127, 383, 895, 1407, 1919, 3967, 4479, 4991, 5503, 6015, 8063, 13183, 14207, 16255, 21887, 22399, 24447, 30591, 32639, 255, 511, 1023, 1535, 2047, 4095, 4607, 5119, 5631, 6143, 8191, 13311, 14335, 16383, 22015, 22527, 24575, 30719, 32767, 65535]

private def h1InitsLit : List Nat := [4383, 4895, 5407, 63, 319, 831, 1343, 4415, 4447, 127, 383]

private abbrev F5 := Nat × Nat × Nat × Nat × Nat

private def candFLit : List F5 := [(0,0,1,2,3), (0,0,1,2,4), (0,0,1,3,2), (0,0,1,3,4), (0,0,1,4,2), (0,0,1,4,3), (0,0,2,1,3), (0,0,2,1,4), (0,0,2,3,1), (0,0,2,3,4), (0,0,2,4,1), (0,0,2,4,3), (0,0,3,1,2), (0,0,3,1,4), (0,0,3,2,1), (0,0,3,2,4), (0,0,3,4,1), (0,0,3,4,2), (0,0,4,1,2), (0,0,4,1,3), (0,0,4,2,1), (0,0,4,2,3), (0,0,4,3,1), (0,0,4,3,2), (0,1,0,2,3), (0,1,0,2,4), (0,1,0,3,2), (0,1,0,3,4), (0,1,0,4,2), (0,1,0,4,3), (0,1,1,2,3), (0,1,1,2,4), (0,1,1,3,2), (0,1,1,3,4), (0,1,1,4,2), (0,1,1,4,3), (0,1,2,0,3), (0,1,2,0,4), (0,1,2,1,3), (0,1,2,1,4), (0,1,2,2,3), (0,1,2,2,4), (0,1,2,3,0), (0,1,2,3,1), (0,1,2,3,2), (0,1,2,3,3), (0,1,2,3,4), (0,1,2,4,0), (0,1,2,4,1), (0,1,2,4,2), (0,1,2,4,3), (0,1,2,4,4), (0,1,3,0,2), (0,1,3,0,4), (0,1,3,1,2), (0,1,3,1,4), (0,1,3,2,0), (0,1,3,2,1), (0,1,3,2,2), (0,1,3,2,3), (0,1,3,2,4), (0,1,3,3,2), (0,1,3,3,4), (0,1,3,4,0), (0,1,3,4,1), (0,1,3,4,2), (0,1,3,4,3), (0,1,3,4,4), (0,1,4,0,2), (0,1,4,0,3), (0,1,4,1,2), (0,1,4,1,3), (0,1,4,2,0), (0,1,4,2,1), (0,1,4,2,2), (0,1,4,2,3), (0,1,4,2,4), (0,1,4,3,0), (0,1,4,3,1), (0,1,4,3,2), (0,1,4,3,3), (0,1,4,3,4), (0,1,4,4,2), (0,1,4,4,3), (0,2,0,1,3), (0,2,0,1,4), (0,2,0,3,1), (0,2,0,3,4), (0,2,0,4,1), (0,2,0,4,3), (0,2,1,0,3), (0,2,1,0,4), (0,2,1,1,3), (0,2,1,1,4), (0,2,1,2,3), (0,2,1,2,4), (0,2,1,3,0), (0,2,1,3,1), (0,2,1,3,2), (0,2,1,3,3), (0,2,1,3,4), (0,2,1,4,0), (0,2,1,4,1), (0,2,1,4,2), (0,2,1,4,3), (0,2,1,4,4), (0,2,2,1,3), (0,2,2,1,4), (0,2,2,3,1), (0,2,2,3,4), (0,2,2,4,1), (0,2,2,4,3), (0,2,3,0,1), (0,2,3,0,4), (0,2,3,1,0), (0,2,3,1,1), (0,2,3,1,2), (0,2,3,1,3), (0,2,3,1,4), (0,2,3,2,1), (0,2,3,2,4), (0,2,3,3,1), (0,2,3,3,4), (0,2,3,4,0), (0,2,3,4,1), (0,2,3,4,2), (0,2,3,4,3), (0,2,3,4,4), (0,2,4,0,1), (0,2,4,0,3), (0,2,4,1,0), (0,2,4,1,1), (0,2,4,1,2), (0,2,4,1,3), (0,2,4,1,4), (0,2,4,2,1), (0,2,4,2,3), (0,2,4,3,0), (0,2,4,3,1), (0,2,4,3,2), (0,2,4,3,3), (0,2,4,3,4), (0,2,4,4,1), (0,2,4,4,3), (0,3,0,1,2), (0,3,0,1,4), (0,3,0,2,1), (0,3,0,2,4), (0,3,0,4,1), (0,3,0,4,2), (0,3,1,0,2), (0,3,1,0,4), (0,3,1,1,2), (0,3,1,1,4), (0,3,1,2,0), (0,3,1,2,1), (0,3,1,2,2), (0,3,1,2,3), (0,3,1,2,4), (0,3,1,3,2), (0,3,1,3,4), (0,3,1,4,0), (0,3,1,4,1), (0,3,1,4,2), (0,3,1,4,3), (0,3,1,4,4), (0,3,2,0,1), (0,3,2,0,4), (0,3,2,1,0), (0,3,2,1,1), (0,3,2,1,2), (0,3,2,1,3), (0,3,2,1,4), (0,3,2,2,1), (0,3,2,2,4), (0,3,2,3,1), (0,3,2,3,4), (0,3,2,4,0), (0,3,2,4,1), (0,3,2,4,2), (0,3,2,4,3), (0,3,2,4,4), (0,3,3,1,2), (0,3,3,1,4), (0,3,3,2,1), (0,3,3,2,4), (0,3,3,4,1), (0,3,3,4,2), (0,3,4,0,1), (0,3,4,0,2), (0,3,4,1,0), (0,3,4,1,1), (0,3,4,1,2), (0,3,4,1,3), (0,3,4,1,4), (0,3,4,2,0), (0,3,4,2,1), (0,3,4,2,2), (0,3,4,2,3), (0,3,4,2,4), (0,3,4,3,1), (0,3,4,3,2), (0,3,4,4,1), (0,3,4,4,2), (0,4,0,1,2), (0,4,0,1,3), (0,4,0,2,1), (0,4,0,2,3), (0,4,0,3,1), (0,4,0,3,2), (0,4,1,0,2), (0,4,1,0,3), (0,4,1,1,2), (0,4,1,1,3), (0,4,1,2,0), (0,4,1,2,1), (0,4,1,2,2), (0,4,1,2,3), (0,4,1,2,4), (0,4,1,3,0), (0,4,1,3,1), (0,4,1,3,2), (0,4,1,3,3), (0,4,1,3,4), (0,4,1,4,2), (0,4,1,4,3), (0,4,2,0,1), (0,4,2,0,3), (0,4,2,1,0), (0,4,2,1,1), (0,4,2,1,2), (0,4,2,1,3), (0,4,2,1,4), (0,4,2,2,1), (0,4,2,2,3), (0,4,2,3,0), (0,4,2,3,1), (0,4,2,3,2), (0,4,2,3,3), (0,4,2,3,4), (0,4,2,4,1), (0,4,2,4,3), (0,4,3,0,1), (0,4,3,0,2), (0,4,3,1,0), (0,4,3,1,1), (0,4,3,1,2), (0,4,3,1,3), (0,4,3,1,4), (0,4,3,2,0), (0,4,3,2,1), (0,4,3,2,2), (0,4,3,2,3), (0,4,3,2,4), (0,4,3,3,1), (0,4,3,3,2), (0,4,3,4,1), (0,4,3,4,2), (0,4,4,1,2), (0,4,4,1,3), (0,4,4,2,1), (0,4,4,2,3), (0,4,4,3,1), (0,4,4,3,2), (1,0,0,2,3), (1,0,0,2,4), (1,0,0,3,2), (1,0,0,3,4), (1,0,0,4,2), (1,0,0,4,3), (1,0,2,0,3), (1,0,2,0,4), (1,0,2,3,0), (1,0,2,4,0), (1,0,3,0,2), (1,0,3,0,4), (1,0,3,2,0), (1,0,3,4,0), (1,0,4,0,2), (1,0,4,0,3), (1,0,4,2,0), (1,0,4,3,0), (1,2,0,0,3), (1,2,0,0,4), (1,2,0,3,0), (1,2,0,4,0), (1,2,3,0,0), (1,2,4,0,0), (1,3,0,0,2), (1,3,0,0,4), (1,3,0,2,0), (1,3,0,4,0), (1,3,2,0,0), (1,3,4,0,0), (1,4,0,0,2), (1,4,0,0,3), (1,4,0,2,0), (1,4,0,3,0), (1,4,2,0,0), (1,4,3,0,0), (2,0,0,1,3), (2,0,0,1,4), (2,0,0,3,1), (2,0,0,3,4), (2,0,0,4,1), (2,0,0,4,3), (2,0,1,0,3), (2,0,1,0,4), (2,0,1,3,0), (2,0,1,4,0), (2,0,3,0,1), (2,0,3,0,4), (2,0,3,1,0), (2,0,3,4,0), (2,0,4,0,1), (2,0,4,0,3), (2,0,4,1,0), (2,0,4,3,0), (2,1,0,0,3), (2,1,0,0,4), (2,1,0,3,0), (2,1,0,4,0), (2,1,3,0,0), (2,1,4,0,0), (2,3,0,0,1), (2,3,0,0,4), (2,3,0,1,0), (2,3,0,4,0), (2,3,1,0,0), (2,3,4,0,0), (2,4,0,0,1), (2,4,0,0,3), (2,4,0,1,0), (2,4,0,3,0), (2,4,1,0,0), (2,4,3,0,0), (3,0,0,1,2), (3,0,0,1,4), (3,0,0,2,1), (3,0,0,2,4), (3,0,0,4,1), (3,0,0,4,2), (3,0,1,0,2), (3,0,1,0,4), (3,0,1,2,0), (3,0,1,4,0), (3,0,2,0,1), (3,0,2,0,4), (3,0,2,1,0), (3,0,2,4,0), (3,0,4,0,1), (3,0,4,0,2), (3,0,4,1,0), (3,0,4,2,0), (3,1,0,0,2), (3,1,0,0,4), (3,1,0,2,0), (3,1,0,4,0), (3,1,2,0,0), (3,1,4,0,0), (3,2,0,0,1), (3,2,0,0,4), (3,2,0,1,0), (3,2,0,4,0), (3,2,1,0,0), (3,2,4,0,0), (3,4,0,0,1), (3,4,0,0,2), (3,4,0,1,0), (3,4,0,2,0), (3,4,1,0,0), (3,4,2,0,0), (4,0,0,1,2), (4,0,0,1,3), (4,0,0,2,1), (4,0,0,2,3), (4,0,0,3,1), (4,0,0,3,2), (4,0,1,0,2), (4,0,1,0,3), (4,0,1,2,0), (4,0,1,3,0), (4,0,2,0,1), (4,0,2,0,3), (4,0,2,1,0), (4,0,2,3,0), (4,0,3,0,1), (4,0,3,0,2), (4,0,3,1,0), (4,0,3,2,0), (4,1,0,0,2), (4,1,0,0,3), (4,1,0,2,0), (4,1,0,3,0), (4,1,2,0,0), (4,1,3,0,0), (4,2,0,0,1), (4,2,0,0,3), (4,2,0,1,0), (4,2,0,3,0), (4,2,1,0,0), (4,2,3,0,0), (4,3,0,0,1), (4,3,0,0,2), (4,3,0,1,0), (4,3,0,2,0), (4,3,1,0,0), (4,3,2,0,0)]

private def imgK (f : F5) (k : Nat) : Nat :=
  let (a, b, c, d, e) := f
  let b0 := k % 2 == 1
  let b1 := (k / 2) % 2 == 1
  let b2 := (k / 4) % 2 == 1
  let b3 := (k / 8) % 2 == 1
  let h0 := (a == 0) || (b0 && b == 0) || (b1 && c == 0) || (b2 && d == 0) || (b3 && e == 0)
  if !h0 then 0
  else
    (if (a == 1) || (b0 && b == 1) || (b1 && c == 1) || (b2 && d == 1) || (b3 && e == 1) then 1 else 0) +
    (if (a == 2) || (b0 && b == 2) || (b1 && c == 2) || (b2 && d == 2) || (b3 && e == 2) then 2 else 0) +
    (if (a == 3) || (b0 && b == 3) || (b1 && c == 3) || (b2 && d == 3) || (b3 && e == 3) then 4 else 0) +
    (if (a == 4) || (b0 && b == 4) || (b1 && c == 4) || (b2 && d == 4) || (b3 && e == 4) then 8 else 0) + 1

private def preBitF (f : F5) (src k : Nat) : Bool :=
  let t := imgK f k
  t == 0 || bit src (t - 1)

private def preSubF (f : F5) (src dst : Nat) : Bool :=
  (bit dst 0 || !preBitF f src 0) &&
  (bit dst 1 || !preBitF f src 1) &&
  (bit dst 2 || !preBitF f src 2) &&
  (bit dst 3 || !preBitF f src 3) &&
  (bit dst 4 || !preBitF f src 4) &&
  (bit dst 5 || !preBitF f src 5) &&
  (bit dst 6 || !preBitF f src 6) &&
  (bit dst 7 || !preBitF f src 7) &&
  (bit dst 8 || !preBitF f src 8) &&
  (bit dst 9 || !preBitF f src 9) &&
  (bit dst 10 || !preBitF f src 10) &&
  (bit dst 11 || !preBitF f src 11) &&
  (bit dst 12 || !preBitF f src 12) &&
  (bit dst 13 || !preBitF f src 13) &&
  (bit dst 14 || !preBitF f src 14) &&
  (bit dst 15 || !preBitF f src 15)

private def validOnChain (f : F5) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => preSubF f a b && validOnChain f (b :: rest)

private inductive Cert
  | fail (t k : Nat)
  | branch (children : List (Nat × Cert))

private def lookupCert : List (Nat × Cert) → Nat → Option Cert
  | [], _ => none
  | (m, c) :: rest, x => if m == x then some c else lookupCert rest x

private def verifyCert (target : Nat) : Nat → List Nat → Cert → Bool
  | _, ch, Cert.fail t k =>
    match ch[t]?, ch[t + 1]? with
    | some a, some b =>
      bit b k && !bit a k &&
      candFLit.all fun f => !preBitF f a k || !validOnChain f ch
    | _, _ => false
  | 0, _, Cert.branch _ => false
  | fuel + 1, ch, Cert.branch children =>
    let last := ch.getLast!
    let cap := 7 + (target - fuel)
    down16Lit.all fun m =>
      if pop16 m <= cap && m != last && sub16 last m then
        match lookupCert children m with
        | none => false
        | some sub => verifyCert target fuel (ch ++ [m]) sub
      else true

-- Finite enumeration lemmas via O(N) list equality (each < 0.05s in kernel!)

set_option maxRecDepth 4096 in
private theorem down8Lit_eq : down8Lit = (List.range 256).filter isDown8 := by decide

private theorem mem_down8Lit (m : Fin 256) (h : isDown8 m.val = true) : m.val ∈ down8Lit := by
  rw [down8Lit_eq, List.mem_filter]
  exact ⟨List.mem_range.mpr m.isLt, h⟩

set_option maxRecDepth 4096 in
private theorem down16Lit_eq :
    down16Lit = down8Lit.flatMap fun lo =>
      (down8Lit.filter fun hi => sub8 hi lo).map fun hi => lo + 256 * hi := by
  decide

private theorem down16Lit_complete :
    ∀ lo ∈ down8Lit, ∀ hi ∈ down8Lit, sub8 hi lo = true → lo + 256 * hi ∈ down16Lit := by
  intro lo hlo hi hhi hsub
  rw [down16Lit_eq, List.mem_flatMap]
  exact ⟨lo, hlo, List.mem_map.mpr ⟨hi, List.mem_filter.mpr ⟨hhi, hsub⟩, rfl⟩⟩

set_option maxRecDepth 4096 in
private theorem h1InitsLit_eq :
    h1InitsLit = down16Lit.filter fun m =>
      decide (pop16 m ≤ 8) && bit m 3 && (bit m 5 || bit m 12) &&
      !bit m 7 && !bit m 11 && !bit m 13 && !bit m 14 && !bit m 15 := by
  decide

private theorem h1InitsLit_complete :
    ∀ m ∈ down16Lit,
      pop16 m ≤ 8 → bit m 3 = true → (bit m 5 = true ∨ bit m 12 = true) →
      bit m 7 = false → bit m 11 = false → bit m 13 = false → bit m 14 = false → bit m 15 = false →
      m ∈ h1InitsLit := by
  intro m hm hpop h3 h512 h7 h11 h13 h14 h15
  rw [h1InitsLit_eq, List.mem_filter]
  refine ⟨hm, ?_⟩
  have h512b : (bit m 5 || bit m 12) = true := by rcases h512 with h | h <;> simp [h]
  simp [hpop, h3, h512b, h7, h11, h13, h14, h15]

private def rank4 (a b c d e : Fin 5) : Bool :=
  let c0 := if a == 0 || b == 0 || c == 0 || d == 0 || e == 0 then 1 else 0
  let c1 := if a == 1 || b == 1 || c == 1 || d == 1 || e == 1 then 1 else 0
  let c2 := if a == 2 || b == 2 || c == 2 || d == 2 || e == 2 then 1 else 0
  let c3 := if a == 3 || b == 3 || c == 3 || d == 3 || e == 3 then 1 else 0
  let c4 := if a == 4 || b == 4 || c == 4 || d == 4 || e == 4 then 1 else 0
  c0 + c1 + c2 + c3 + c4 >= 4

private def zeros4 (b c d e : Fin 5) : Nat :=
  (if b == 0 then 1 else 0) + (if c == 0 then 1 else 0) +
  (if d == 0 then 1 else 0) + (if e == 0 then 1 else 0)

private def rank4N (a b c d e : Nat) : Bool :=
  let c0 := if a == 0 || b == 0 || c == 0 || d == 0 || e == 0 then 1 else 0
  let c1 := if a == 1 || b == 1 || c == 1 || d == 1 || e == 1 then 1 else 0
  let c2 := if a == 2 || b == 2 || c == 2 || d == 2 || e == 2 then 1 else 0
  let c3 := if a == 3 || b == 3 || c == 3 || d == 3 || e == 3 then 1 else 0
  let c4 := if a == 4 || b == 4 || c == 4 || d == 4 || e == 4 then 1 else 0
  c0 + c1 + c2 + c3 + c4 >= 4

private def zeros4N (b c d e : Nat) : Nat :=
  (if b == 0 then 1 else 0) + (if c == 0 then 1 else 0) +
  (if d == 0 then 1 else 0) + (if e == 0 then 1 else 0)

private def candFGen : List F5 :=
  [0,1,2,3,4].flatMap fun a =>
  [0,1,2,3,4].flatMap fun b =>
  [0,1,2,3,4].flatMap fun c =>
  [0,1,2,3,4].flatMap fun d =>
  ([0,1,2,3,4].filter fun e =>
    rank4N a b c d e && (a == 0 || (a != 0 && zeros4N b c d e == 2))).map fun e =>
    (a, b, c, d, e)

set_option maxRecDepth 4096 in
private theorem candFLit_eq : candFLit = candFGen := by decide

private theorem fin5_val_mem (x : Fin 5) : x.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by
  fin_cases x <;> decide

private theorem candFLit_complete :
    ∀ a b c d e : Fin 5,
      rank4 a b c d e = true →
      (a = 0 ∨ (a ≠ 0 ∧ zeros4 b c d e = 2)) →
      (a.val, b.val, c.val, d.val, e.val) ∈ candFLit := by
  intro a b c d e hr hz
  rw [candFLit_eq]
  unfold candFGen
  rw [List.mem_flatMap]; refine ⟨a.val, fin5_val_mem a, ?_⟩
  rw [List.mem_flatMap]; refine ⟨b.val, fin5_val_mem b, ?_⟩
  rw [List.mem_flatMap]; refine ⟨c.val, fin5_val_mem c, ?_⟩
  rw [List.mem_flatMap]; refine ⟨d.val, fin5_val_mem d, ?_⟩
  rw [List.mem_map]; refine ⟨e.val, List.mem_filter.mpr ⟨fin5_val_mem e, ?_⟩, rfl⟩
  have h0 : ∀ x : Fin 5, (x.val == 0) = (x == 0) := fun x => by fin_cases x <;> rfl
  have h1 : ∀ x : Fin 5, (x.val == 1) = (x == 1) := fun x => by fin_cases x <;> rfl
  have h2 : ∀ x : Fin 5, (x.val == 2) = (x == 2) := fun x => by fin_cases x <;> rfl
  have h3 : ∀ x : Fin 5, (x.val == 3) = (x == 3) := fun x => by fin_cases x <;> rfl
  have h4 : ∀ x : Fin 5, (x.val == 4) = (x == 4) := fun x => by fin_cases x <;> rfl
  have hrN : rank4N a.val b.val c.val d.val e.val = true := by
    unfold rank4N; unfold rank4 at hr
    rw [h0 a, h0 b, h0 c, h0 d, h0 e,
        h1 a, h1 b, h1 c, h1 d, h1 e,
        h2 a, h2 b, h2 c, h2 d, h2 e,
        h3 a, h3 b, h3 c, h3 d, h3 e,
        h4 a, h4 b, h4 c, h4 d, h4 e]
    exact hr
  have hzN : (a.val == 0 || (a.val != 0 && zeros4N b.val c.val d.val e.val == 2)) = true := by
    rcases hz with rfl | ⟨ha, hz2'⟩
    · rfl
    · have ha0 : (a.val != 0) = true := by
        cases a with | mk v hv =>
        have hv0 : v ≠ 0 := fun h => ha (Fin.ext h)
        simp [bne, hv0]
      have hz2 : zeros4N b.val c.val d.val e.val = 2 := by
        unfold zeros4N; unfold zeros4 at hz2'
        rw [h0 b, h0 c, h0 d, h0 e]
        exact hz2'
      simp [ha0, hz2]
  simp [hrN, hzN]

-- Bridge between Finset (Fin 5) containing 0 and k : Fin 16 / Nat < 16

private def setOfK (k : Nat) : Finset (Fin 5) :=
  {0} ∪
  (if bit k 0 then {1} else ∅) ∪
  (if bit k 1 then {2} else ∅) ∪
  (if bit k 2 then {3} else ∅) ∪
  (if bit k 3 then {4} else ∅)

private def kOfSet (S : Finset (Fin 5)) : Nat :=
  (if (1 : Fin 5) ∈ S then 1 else 0) +
  (if (2 : Fin 5) ∈ S then 2 else 0) +
  (if (3 : Fin 5) ∈ S then 4 else 0) +
  (if (4 : Fin 5) ∈ S then 8 else 0)

private theorem zero_mem_setOfK (k : Nat) : (0 : Fin 5) ∈ setOfK k := by
  simp [setOfK]

private theorem kOfSet_lt (S : Finset (Fin 5)) : kOfSet S < 16 := by
  unfold kOfSet; split_ifs <;> omega

private theorem setOfK_kOfSet (S : Finset (Fin 5)) (h0 : (0 : Fin 5) ∈ S) :
    setOfK (kOfSet S) = S := by
  ext x
  fin_cases x <;> simp [setOfK, kOfSet, bit, pow2, h0] <;> split_ifs <;> simp_all

private theorem kOfSet_setOfK (k : Fin 16) : kOfSet (setOfK k.val) = k.val := by
  revert k; decide

private def maskOf (L : Finset (Finset (Fin 5))) : Nat :=
  (List.range 16).foldl (fun acc k => if setOfK k ∈ L then acc + pow2 k else acc) 0

private theorem maskOf_lt (L : Finset (Finset (Fin 5))) : maskOf L < 65536 := by
  unfold maskOf
  have h : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun a k => if setOfK k ∈ L then a + pow2 k else a) acc ≤
      acc + (l.map pow2).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs
      · have := ih (acc + pow2 x); omega
      · have := ih acc; omega
  have h2 := h (List.range 16) 0
  have hsum : ((List.range 16).map pow2).sum = 65535 := by decide
  omega

private theorem pow2_eq (k : Nat) (hk : k < 16) : pow2 k = 2 ^ k := by
  interval_cases k <;> rfl

private theorem foldl_range_lt (L : Finset (Finset (Fin 5))) :
    ∀ n ≤ 16, (List.range n).foldl (fun acc k => if setOfK k ∈ L then acc + pow2 k else acc) 0 < 2 ^ n := by
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (by omega)
    rw [pow2_eq m (by omega)]
    split_ifs <;> rw [Nat.pow_succ] <;> omega

private theorem bit_foldl_range (L : Finset (Finset (Fin 5))) :
    ∀ n ≤ 16, ∀ k < n,
      bit ((List.range n).foldl (fun acc j => if setOfK j ∈ L then acc + pow2 j else acc) 0) k =
      decide (setOfK k ∈ L) := by
  intro n hn
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range m).foldl (fun a j => if setOfK j ∈ L then a + pow2 j else a) 0
    have hacc_lt : acc < 2 ^ m := foldl_range_lt L m (by omega)
    rw [pow2_eq m (by omega)]
    by_cases hkm : k = m
    · subst hkm
      unfold bit
      rw [pow2_eq k (by omega)]
      split_ifs with hmem
      · have hdiv : (acc + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hacc_lt]
        simp [hdiv, hmem]
      · have hdiv : acc / 2 ^ k = 0 := Nat.div_eq_of_lt hacc_lt
        simp [hdiv, hmem]
    · have hklt : k < m := by omega
      have hih := ih (by omega) k hklt
      unfold bit at hih ⊢
      rw [pow2_eq k (by omega)] at hih ⊢
      split_ifs with hmem
      · have hdvd : 2 ^ (k + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        have hq' : 2 ^ m = 2 ^ k * (2 * q) := by rw [hq, Nat.pow_succ]; ring
        have hmod : ((acc + 2 ^ m) / 2 ^ k) % 2 = (acc / 2 ^ k) % 2 := by
          rw [hq', Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
          omega
        simpa [hmod] using hih
      · exact hih

private theorem bit_foldl_pow2 (L : Finset (Finset (Fin 5))) :
    ∀ k : Fin 16, bit (maskOf L) k.val = decide (setOfK k.val ∈ L) := fun k =>
  bit_foldl_range L 16 (le_refl 16) k.val k.isLt

private theorem bit_maskOf (L : Finset (Finset (Fin 5))) (k : Nat) (hk : k < 16) :
    bit (maskOf L) k = true ↔ setOfK k ∈ L := by
  have := bit_foldl_pow2 L ⟨k, hk⟩
  simpa using congrArg (· = true) this

private theorem mem_setOfK_iff (k : Nat) (x : Fin 5) :
    x ∈ setOfK k ↔
      x = 0 ∨ (x = 1 ∧ bit k 0 = true) ∨ (x = 2 ∧ bit k 1 = true) ∨
      (x = 3 ∧ bit k 2 = true) ∨ (x = 4 ∧ bit k 3 = true) := by
  fin_cases x <;> simp [setOfK] <;> split_ifs <;> simp_all

private theorem pop16_maskOf (L : Finset (Finset (Fin 5))) :
    pop16 (maskOf L) = (L.filter fun S => (0 : Fin 5) ∈ S).card := by
  have hcard : (L.filter fun S => (0 : Fin 5) ∈ S).card =
      ((Finset.univ : Finset (Fin 16)).filter fun k => setOfK k.val ∈ L).card := by
    refine Finset.card_bij (fun S _ => ⟨kOfSet S, kOfSet_lt S⟩) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rw [setOfK_kOfSet S hS.2]; exact hS.1
    · intro S1 hS1 S2 hS2 heq
      simp only [Finset.mem_filter] at hS1 hS2
      have hk : kOfSet S1 = kOfSet S2 := congrArg Fin.val heq
      rw [← setOfK_kOfSet S1 hS1.2, ← setOfK_kOfSet S2 hS2.2, hk]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨setOfK k.val, by simp [hk, zero_mem_setOfK], Fin.ext (kOfSet_setOfK k)⟩
  rw [hcard]
  have hmod2 : ∀ n : Nat, (if (n % 2 == 1) = true then 1 else 0) = n % 2 := by
    intro n; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hlo : ∀ m k, k < 8 → (m % 256 / pow2 k) % 2 = (m / pow2 k) % 2 := by
    intro m k hk; interval_cases k <;> simp [pow2] <;> omega
  have hhi : ∀ m k, k < 8 → (m / 256 / pow2 k) % 2 = (m / pow2 (k + 8)) % 2 := by
    intro m k hk; interval_cases k <;> simp [pow2] <;> omega
  have hsum : pop16 (maskOf L) =
      ∑ k : Fin 16, if bit (maskOf L) k.val = true then 1 else 0 := by
    set m := maskOf L
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, bit, add_zero]
    simp only [pop16, pop8]
    have a0 := hlo m 0 (by omega); have a1 := hlo m 1 (by omega)
    have a2 := hlo m 2 (by omega); have a3 := hlo m 3 (by omega)
    have a4 := hlo m 4 (by omega); have a5 := hlo m 5 (by omega)
    have a6 := hlo m 6 (by omega); have a7 := hlo m 7 (by omega)
    have b0 := hhi m 0 (by omega); have b1 := hhi m 1 (by omega)
    have b2 := hhi m 2 (by omega); have b3 := hhi m 3 (by omega)
    have b4 := hhi m 4 (by omega); have b5 := hhi m 5 (by omega)
    have b6 := hhi m 6 (by omega); have b7 := hhi m 7 (by omega)
    simp only [pow2, Nat.div_one] at a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 ⊢
    rw [a0, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7]
    simp only [hmod2]
    ring
  rw [hsum, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bit_foldl_pow2 L k]
  by_cases h : setOfK k.val ∈ L <;> simp [h]

private theorem maskOf_D0 {L : Finset (Finset (Fin 5))} (h0 : ∀ S, S ∈ L ↔ (0 : Fin 5) ∉ S) :
    maskOf L = 0 := by
  unfold maskOf
  have hnot : ∀ k : Nat, setOfK k ∉ L := fun k => by rw [h0]; simp [zero_mem_setOfK]
  have hfold : ∀ (l : List Nat),
      l.foldl (fun acc k => if setOfK k ∈ L then acc + pow2 k else acc) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [hnot x, ih]
  exact hfold (List.range 16)

private theorem card_D0 {L : Finset (Finset (Fin 5))} (h0 : ∀ S, S ∈ L ↔ (0 : Fin 5) ∉ S) :
    L.card = 16 := by
  have hL : L = Finset.univ.filter (fun S : Finset (Fin 5) => (0 : Fin 5) ∉ S) := by
    ext S; simp [h0]
  rw [hL]
  decide

private theorem pop16_le_of_card {L0 L : Finset (Finset (Fin 5))}
    (h0 : ∀ S, S ∈ L0 ↔ (0 : Fin 5) ∉ S)
    (hsub : L0 ⊆ L) (hc : L.card ≤ 23 + n) :
    pop16 (maskOf L) ≤ 7 + n := by
  rw [pop16_maskOf]
  have hdisj : Disjoint L0 (L.filter fun S => (0 : Fin 5) ∈ S) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [h0] at hS1
    exact hS1 (Finset.mem_filter.mp hS2).2
  have hunion : L0 ∪ (L.filter fun S => (0 : Fin 5) ∈ S) ⊆ L := by
    intro S hS
    rcases Finset.mem_union.mp hS with h | h
    · exact hsub h
    · exact (Finset.mem_filter.mp h).1
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_D0 h0] at hle
  omega

private theorem mem_down16Lit_of_down {L : Finset (Finset (Fin 5))}
    (hdown : ∀ S ∈ L, ∀ T, T ⊆ S → T ∈ L) :
    maskOf L ∈ down16Lit := by
  have hlt := maskOf_lt L
  set m := maskOf L
  have hm : m = m % 256 + 256 * (m / 256) := by omega
  have hsub_set : ∀ a b : Fin 16,
      (∀ i : Fin 4, bit a.val i.val = true → bit b.val i.val = true) →
      setOfK a.val ⊆ setOfK b.val := by
    intro a b hab x hx
    rw [mem_setOfK_iff] at hx ⊢
    rcases hx with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · left; rfl
    · right; left; exact ⟨rfl, hab 0 h⟩
    · right; right; left; exact ⟨rfl, hab 1 h⟩
    · right; right; right; left; exact ⟨rfl, hab 2 h⟩
    · right; right; right; right; exact ⟨rfl, hab 3 h⟩
  have hstep : ∀ a b : Fin 16,
      (∀ i : Fin 4, bit a.val i.val = true → bit b.val i.val = true) →
      bit m b.val = true → bit m a.val = true := by
    intro a b hab hb
    rw [bit_maskOf L a.val a.isLt]
    rw [bit_maskOf L b.val b.isLt] at hb
    exact hdown _ hb _ (hsub_set a b hab)
  have hbit_lo : ∀ k < 8, bit (m % 256) k = bit m k := by
    intro k hk; interval_cases k <;> simp [bit, pow2] <;> omega
  have hbit_hi : ∀ k < 8, bit (m / 256) k = bit m (k + 8) := by
    intro k hk; interval_cases k <;> simp [bit, pow2] <;> omega
  have hlo_down : isDown8 (m % 256) = true := by
    simp only [isDown8, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hbit_lo 1 (by omega), hbit_lo 0 (by omega)]; by_cases h : bit m 1 = true
      · right; exact hstep 0 1 (by decide) h
      · left; simpa using h
    · rw [hbit_lo 2 (by omega), hbit_lo 0 (by omega)]; by_cases h : bit m 2 = true
      · right; exact hstep 0 2 (by decide) h
      · left; simpa using h
    · rw [hbit_lo 3 (by omega), hbit_lo 1 (by omega), hbit_lo 2 (by omega)]; by_cases h : bit m 3 = true
      · right; exact ⟨hstep 1 3 (by decide) h, hstep 2 3 (by decide) h⟩
      · left; simpa using h
    · rw [hbit_lo 4 (by omega), hbit_lo 0 (by omega)]; by_cases h : bit m 4 = true
      · right; exact hstep 0 4 (by decide) h
      · left; simpa using h
    · rw [hbit_lo 5 (by omega), hbit_lo 1 (by omega), hbit_lo 4 (by omega)]; by_cases h : bit m 5 = true
      · right; exact ⟨hstep 1 5 (by decide) h, hstep 4 5 (by decide) h⟩
      · left; simpa using h
    · rw [hbit_lo 6 (by omega), hbit_lo 2 (by omega), hbit_lo 4 (by omega)]; by_cases h : bit m 6 = true
      · right; exact ⟨hstep 2 6 (by decide) h, hstep 4 6 (by decide) h⟩
      · left; simpa using h
    · rw [hbit_lo 7 (by omega), hbit_lo 3 (by omega), hbit_lo 5 (by omega), hbit_lo 6 (by omega)]
      by_cases h : bit m 7 = true
      · right; exact ⟨⟨hstep 3 7 (by decide) h, hstep 5 7 (by decide) h⟩, hstep 6 7 (by decide) h⟩
      · left; simpa using h
  have hhi_down : isDown8 (m / 256) = true := by
    simp only [isDown8, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hbit_hi 1 (by omega), hbit_hi 0 (by omega)]; by_cases h : bit m 9 = true
      · right; exact hstep 8 9 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 2 (by omega), hbit_hi 0 (by omega)]; by_cases h : bit m 10 = true
      · right; exact hstep 8 10 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 3 (by omega), hbit_hi 1 (by omega), hbit_hi 2 (by omega)]; by_cases h : bit m 11 = true
      · right; exact ⟨hstep 9 11 (by decide) h, hstep 10 11 (by decide) h⟩
      · left; simpa using h
    · rw [hbit_hi 4 (by omega), hbit_hi 0 (by omega)]; by_cases h : bit m 12 = true
      · right; exact hstep 8 12 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 5 (by omega), hbit_hi 1 (by omega), hbit_hi 4 (by omega)]; by_cases h : bit m 13 = true
      · right; exact ⟨hstep 9 13 (by decide) h, hstep 12 13 (by decide) h⟩
      · left; simpa using h
    · rw [hbit_hi 6 (by omega), hbit_hi 2 (by omega), hbit_hi 4 (by omega)]; by_cases h : bit m 14 = true
      · right; exact ⟨hstep 10 14 (by decide) h, hstep 12 14 (by decide) h⟩
      · left; simpa using h
    · rw [hbit_hi 7 (by omega), hbit_hi 3 (by omega), hbit_hi 5 (by omega), hbit_hi 6 (by omega)]
      by_cases h : bit m 15 = true
      · right; exact ⟨⟨hstep 11 15 (by decide) h, hstep 13 15 (by decide) h⟩, hstep 14 15 (by decide) h⟩
      · left; simpa using h
  have hsub_hi_lo : sub8 (m / 256) (m % 256) = true := by
    simp only [sub8, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hbit_hi 0 (by omega), hbit_lo 0 (by omega)]; by_cases h : bit m 8 = true
      · right; exact hstep 0 8 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 1 (by omega), hbit_lo 1 (by omega)]; by_cases h : bit m 9 = true
      · right; exact hstep 1 9 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 2 (by omega), hbit_lo 2 (by omega)]; by_cases h : bit m 10 = true
      · right; exact hstep 2 10 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 3 (by omega), hbit_lo 3 (by omega)]; by_cases h : bit m 11 = true
      · right; exact hstep 3 11 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 4 (by omega), hbit_lo 4 (by omega)]; by_cases h : bit m 12 = true
      · right; exact hstep 4 12 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 5 (by omega), hbit_lo 5 (by omega)]; by_cases h : bit m 13 = true
      · right; exact hstep 5 13 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 6 (by omega), hbit_lo 6 (by omega)]; by_cases h : bit m 14 = true
      · right; exact hstep 6 14 (by decide) h
      · left; simpa using h
    · rw [hbit_hi 7 (by omega), hbit_lo 7 (by omega)]; by_cases h : bit m 15 = true
      · right; exact hstep 7 15 (by decide) h
      · left; simpa using h
  rw [hm]
  exact down16Lit_complete _ (mem_down8Lit ⟨m % 256, by omega⟩ hlo_down)
    _ (mem_down8Lit ⟨m / 256, by omega⟩ hhi_down) hsub_hi_lo

private theorem sub16_of_subset {L1 L2 : Finset (Finset (Fin 5))} (hsub : L1 ⊆ L2) :
    sub16 (maskOf L1) (maskOf L2) = true := by
  have hpair : ∀ k < 16, bit (maskOf L1) k = false ∨ bit (maskOf L2) k = true := by
    intro k hk
    by_cases h1 : bit (maskOf L1) k = true
    · right; rw [bit_maskOf L1 k hk] at h1; rw [bit_maskOf L2 k hk]; exact hsub h1
    · left; simpa using h1
  have hlo : ∀ m k, k < 8 → bit (m % 256) k = bit m k := by
    intro m k hk; interval_cases k <;> simp [bit, pow2] <;> omega
  have hhi : ∀ m k, k < 8 → bit (m / 256) k = bit m (k + 8) := by
    intro m k hk; interval_cases k <;> simp [bit, pow2] <;> omega
  simp only [sub16, sub8, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · exact ⟨⟨⟨⟨⟨⟨⟨by rw [hlo _ 0 (by omega), hlo _ 0 (by omega)]; exact hpair 0 (by omega),
                  by rw [hlo _ 1 (by omega), hlo _ 1 (by omega)]; exact hpair 1 (by omega)⟩,
                by rw [hlo _ 2 (by omega), hlo _ 2 (by omega)]; exact hpair 2 (by omega)⟩,
              by rw [hlo _ 3 (by omega), hlo _ 3 (by omega)]; exact hpair 3 (by omega)⟩,
            by rw [hlo _ 4 (by omega), hlo _ 4 (by omega)]; exact hpair 4 (by omega)⟩,
          by rw [hlo _ 5 (by omega), hlo _ 5 (by omega)]; exact hpair 5 (by omega)⟩,
        by rw [hlo _ 6 (by omega), hlo _ 6 (by omega)]; exact hpair 6 (by omega)⟩,
      by rw [hlo _ 7 (by omega), hlo _ 7 (by omega)]; exact hpair 7 (by omega)⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨by rw [hhi _ 0 (by omega), hhi _ 0 (by omega)]; exact hpair 8 (by omega),
                  by rw [hhi _ 1 (by omega), hhi _ 1 (by omega)]; exact hpair 9 (by omega)⟩,
                by rw [hhi _ 2 (by omega), hhi _ 2 (by omega)]; exact hpair 10 (by omega)⟩,
              by rw [hhi _ 3 (by omega), hhi _ 3 (by omega)]; exact hpair 11 (by omega)⟩,
            by rw [hhi _ 4 (by omega), hhi _ 4 (by omega)]; exact hpair 12 (by omega)⟩,
          by rw [hhi _ 5 (by omega), hhi _ 5 (by omega)]; exact hpair 13 (by omega)⟩,
        by rw [hhi _ 6 (by omega), hhi _ 6 (by omega)]; exact hpair 14 (by omega)⟩,
      by rw [hhi _ 7 (by omega), hhi _ 7 (by omega)]; exact hpair 15 (by omega)⟩

private theorem maskOf_ne_of_ssubset {L0 L1 L2 : Finset (Finset (Fin 5))}
    (h0 : ∀ S, S ∈ L0 ↔ (0 : Fin 5) ∉ S)
    (h01 : L0 ⊆ L1) (h12 : L1 ⊂ L2) :
    maskOf L1 ≠ maskOf L2 := by
  obtain ⟨S, hS2, hS1⟩ := Finset.exists_of_ssubset h12
  have h0S : (0 : Fin 5) ∈ S := by
    by_contra h
    exact hS1 (h01 ((h0 S).mpr h))
  intro heq
  have hk := kOfSet_lt S
  have h2 : bit (maskOf L2) (kOfSet S) = true := by
    rw [bit_maskOf L2 _ hk, setOfK_kOfSet S h0S]; exact hS2
  rw [← heq, bit_maskOf L1 _ hk, setOfK_kOfSet S h0S] at h2
  exact hS1 h2

-- Function bridge: f : Fin 5 → Fin 5 to F5

private def f5Of (f : Fin 5 → Fin 5) : F5 :=
  ((f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val)

private theorem mem_image_setOfK_iff (f : Fin 5 → Fin 5) (k : Nat) (y : Fin 5) :
    y ∈ (setOfK k).image f ↔
      (f 0 = y) ∨ (bit k 0 = true ∧ f 1 = y) ∨ (bit k 1 = true ∧ f 2 = y) ∨
      (bit k 2 = true ∧ f 3 = y) ∨ (bit k 3 = true ∧ f 4 = y) := by
  simp only [Finset.mem_image, mem_setOfK_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))
  · rintro (h | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩)
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, hb⟩), h⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩)), h⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb⟩))), h⟩
    · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hb⟩))), h⟩

private theorem imgCond_eq_decide (f : Fin 5 → Fin 5) (k : Fin 16) (y : Fin 5) :
    (((f 0).val == y.val) || (bit k.val 0 && ((f 1).val == y.val)) ||
     (bit k.val 1 && ((f 2).val == y.val)) || (bit k.val 2 && ((f 3).val == y.val)) ||
     (bit k.val 3 && ((f 4).val == y.val))) = decide (y ∈ (setOfK k.val).image f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    mem_image_setOfK_iff, Fin.ext_iff]
  tauto

private theorem imgK_eq_zero_iff (f : Fin 5 → Fin 5) (k : Fin 16) :
    imgK (f5Of f) k.val = 0 ↔ (0 : Fin 5) ∉ (setOfK k.val).image f := by
  have hb0 : (k.val % 2 == 1) = bit k.val 0 := by fin_cases k <;> decide
  have hb1 : ((k.val / 2) % 2 == 1) = bit k.val 1 := by fin_cases k <;> decide
  have hb2 : ((k.val / 4) % 2 == 1) = bit k.val 2 := by fin_cases k <;> decide
  have hb3 : ((k.val / 8) % 2 == 1) = bit k.val 3 := by fin_cases k <;> decide
  have c0 := imgCond_eq_decide f k 0
  unfold imgK f5Of
  simp only [hb0, hb1, hb2, hb3]
  change (if !(((f 0).val == (0 : Fin 5).val) || (bit k.val 0 && ((f 1).val == (0 : Fin 5).val)) ||
    (bit k.val 1 && ((f 2).val == (0 : Fin 5).val)) || (bit k.val 2 && ((f 3).val == (0 : Fin 5).val)) ||
    (bit k.val 3 && ((f 4).val == (0 : Fin 5).val))) then 0 else _ + 1) = 0 ↔ _
  rw [c0]
  by_cases h : (0 : Fin 5) ∈ (setOfK k.val).image f <;> simp [h]

private theorem imgK_pos_eq (f : Fin 5 → Fin 5) (k : Fin 16)
    (h0 : (0 : Fin 5) ∈ (setOfK k.val).image f) :
    imgK (f5Of f) k.val = kOfSet ((setOfK k.val).image f) + 1 := by
  have hb0 : (k.val % 2 == 1) = bit k.val 0 := by fin_cases k <;> decide
  have hb1 : ((k.val / 2) % 2 == 1) = bit k.val 1 := by fin_cases k <;> decide
  have hb2 : ((k.val / 4) % 2 == 1) = bit k.val 2 := by fin_cases k <;> decide
  have hb3 : ((k.val / 8) % 2 == 1) = bit k.val 3 := by fin_cases k <;> decide
  have c0 := imgCond_eq_decide f k 0
  have c1 := imgCond_eq_decide f k 1
  have c2 := imgCond_eq_decide f k 2
  have c3 := imgCond_eq_decide f k 3
  have c4 := imgCond_eq_decide f k 4
  unfold imgK f5Of kOfSet
  simp only [hb0, hb1, hb2, hb3]
  change (if !(((f 0).val == (0 : Fin 5).val) || (bit k.val 0 && ((f 1).val == (0 : Fin 5).val)) ||
    (bit k.val 1 && ((f 2).val == (0 : Fin 5).val)) || (bit k.val 2 && ((f 3).val == (0 : Fin 5).val)) ||
    (bit k.val 3 && ((f 4).val == (0 : Fin 5).val))) then 0 else
    (if (((f 0).val == (1 : Fin 5).val) || (bit k.val 0 && ((f 1).val == (1 : Fin 5).val)) ||
    (bit k.val 1 && ((f 2).val == (1 : Fin 5).val)) || (bit k.val 2 && ((f 3).val == (1 : Fin 5).val)) ||
    (bit k.val 3 && ((f 4).val == (1 : Fin 5).val))) then 1 else 0) +
    (if (((f 0).val == (2 : Fin 5).val) || (bit k.val 0 && ((f 1).val == (2 : Fin 5).val)) ||
    (bit k.val 1 && ((f 2).val == (2 : Fin 5).val)) || (bit k.val 2 && ((f 3).val == (2 : Fin 5).val)) ||
    (bit k.val 3 && ((f 4).val == (2 : Fin 5).val))) then 2 else 0) +
    (if (((f 0).val == (3 : Fin 5).val) || (bit k.val 0 && ((f 1).val == (3 : Fin 5).val)) ||
    (bit k.val 1 && ((f 2).val == (3 : Fin 5).val)) || (bit k.val 2 && ((f 3).val == (3 : Fin 5).val)) ||
    (bit k.val 3 && ((f 4).val == (3 : Fin 5).val))) then 4 else 0) +
    (if (((f 0).val == (4 : Fin 5).val) || (bit k.val 0 && ((f 1).val == (4 : Fin 5).val)) ||
    (bit k.val 1 && ((f 2).val == (4 : Fin 5).val)) || (bit k.val 2 && ((f 3).val == (4 : Fin 5).val)) ||
    (bit k.val 3 && ((f 4).val == (4 : Fin 5).val))) then 8 else 0) + 1) = _
  rw [c0, c1, c2, c3, c4]
  simp [h0]

private theorem preBitF_iff {L0 L : Finset (Finset (Fin 5))}
    (h0 : ∀ S, S ∈ L0 ↔ (0 : Fin 5) ∉ S) (hsub : L0 ⊆ L)
    (f : Fin 5 → Fin 5) (k : Fin 16) :
    preBitF (f5Of f) (maskOf L) k.val = true ↔ (setOfK k.val).image f ∈ L := by
  unfold preBitF
  by_cases h : (0 : Fin 5) ∈ (setOfK k.val).image f
  · dsimp only; rw [imgK_pos_eq f k h]
    have hne : (kOfSet ((setOfK k.val).image f) + 1 == 0) = false := by simp
    rw [hne, Bool.false_or, Nat.add_sub_cancel, bit_maskOf L _ (kOfSet_lt _), setOfK_kOfSet _ h]
  · have hz : imgK (f5Of f) k.val = 0 := (imgK_eq_zero_iff f k).mpr h
    rw [hz]
    simp only [beq_self_eq_true, Bool.true_or, true_iff]
    exact hsub ((h0 _).mpr h)

private theorem preSubF_of_step {L0 L1 L2 : Finset (Finset (Fin 5))}
    (h0 : ∀ S, S ∈ L0 ↔ (0 : Fin 5) ∉ S) (h01 : L0 ⊆ L1)
    (f : Fin 5 → Fin 5)
    (hf : ∀ T : Finset (Fin 5), T.image f ∈ L1 → T ∈ L2) :
    preSubF (f5Of f) (maskOf L1) (maskOf L2) = true := by
  have hk : ∀ k : Fin 16,
      (bit (maskOf L2) k.val || !preBitF (f5Of f) (maskOf L1) k.val) = true := by
    intro k
    by_cases hp : preBitF (f5Of f) (maskOf L1) k.val = true
    · rw [preBitF_iff h0 h01 f k] at hp
      have h2 := hf (setOfK k.val) hp
      rw [← bit_maskOf L2 k.val k.isLt] at h2
      simp [h2]
    · simp [hp]
  unfold preSubF
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩, hk 4⟩, hk 5⟩, hk 6⟩, hk 7⟩,
    hk 8⟩, hk 9⟩, hk 10⟩, hk 11⟩, hk 12⟩, hk 13⟩, hk 14⟩, hk 15⟩

private theorem f5Of_mem_candFLit {D0 D1 : Finset (Finset (Fin 5))}
    (h0 : ∀ S, S ∈ D0 ↔ (0 : Fin 5) ∉ S)
    (h1le : ∀ S ∈ D1, (0 : Fin 5) ∈ S → S.card ≤ 3)
    (f : Fin 5 → Fin 5)
    (hrank : 4 ≤ (Finset.univ.image f).card)
    (hstep : ∀ T : Finset (Fin 5), T.image f ∈ D0 → T ∈ D1) :
    f5Of f ∈ candFLit := by
  have hr4 : rank4 (f 0) (f 1) (f 2) (f 3) (f 4) = true := by
    have hcard : (Finset.univ.image f).card =
        (if f 0 = 0 ∨ f 1 = 0 ∨ f 2 = 0 ∨ f 3 = 0 ∨ f 4 = 0 then 1 else 0) +
        (if f 0 = 1 ∨ f 1 = 1 ∨ f 2 = 1 ∨ f 3 = 1 ∨ f 4 = 1 then 1 else 0) +
        (if f 0 = 2 ∨ f 1 = 2 ∨ f 2 = 2 ∨ f 3 = 2 ∨ f 4 = 2 then 1 else 0) +
        (if f 0 = 3 ∨ f 1 = 3 ∨ f 2 = 3 ∨ f 3 = 3 ∨ f 4 = 3 then 1 else 0) +
        (if f 0 = 4 ∨ f 1 = 4 ∨ f 2 = 4 ∨ f 3 = 4 ∨ f 4 = 4 then 1 else 0) := by
      have hu : (Finset.univ.image f).card =
          ∑ y : Fin 5, if y ∈ Finset.univ.image f then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext y; simp
      rw [hu, Fin.sum_univ_five]
      have hex : ∀ y : Fin 5, (y ∈ Finset.univ.image f) ↔
          (f 0 = y ∨ f 1 = y ∨ f 2 = y ∨ f 3 = y ∨ f 4 = y) := by
        intro y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx⟩
          fin_cases x
          · exact Or.inl hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (Or.inl hx))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
        · rintro (h | h | h | h | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
          · exact ⟨4, h⟩
      simp only [hex]
    unfold rank4
    simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, or_assoc]
    omega
  apply candFLit_complete (f 0) (f 1) (f 2) (f 3) (f 4) hr4
  by_cases hf0 : f 0 = 0
  · left; exact hf0
  · right; refine ⟨hf0, ?_⟩
    set Z : Finset (Fin 5) := Finset.univ.filter (fun x => f x = 0)
    have hZcard : Z.card = zeros4 (f 1) (f 2) (f 3) (f 4) := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp [zeros4, hf0]
    rw [← hZcard]
    set S : Finset (Fin 5) := Finset.univ \ Z
    have h0S : (0 : Fin 5) ∈ S := by simp [S, Z, hf0]
    have hnot0 : (0 : Fin 5) ∉ S.image f := by
      simp only [Finset.mem_image, S, Z, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and, not_exists, not_and]
      intro x hx; exact hx
    have hSD1 : S ∈ D1 := hstep S ((h0 _).mpr hnot0)
    have hSle3 : S.card ≤ 3 := h1le S hSD1 h0S
    have hZge2 : 2 ≤ Z.card := by
      have hs : S.card + Z.card = 5 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
        simpa [S] using this
      omega
    have hZle2 : Z.card ≤ 2 := by
      by_contra hgt
      have hZge3 : 3 ≤ Z.card := by omega
      have hSle2 : S.card ≤ 2 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
        have : S.card + Z.card = 5 := by simpa [S] using this
        omega
      have himg : Finset.univ.image f ⊆ {0} ∪ S.image f := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hx : x ∈ Z
        · simp [Z] at hx; simp [hx]
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, by simp [S, hx], rfl⟩)
      have hc := Finset.card_le_card himg
      have hu := Finset.card_union_le ({0} : Finset (Fin 5)) (S.image f)
      have hs := Finset.card_image_le (f := f) (s := S)
      simp only [Finset.card_singleton] at hu
      omega
    omega

-- Soundness of verifyCert!

private def maskAt (D : Fin 6 → Finset (Finset (Fin 5))) (j : Nat) : Nat :=
  if h : j < 6 then maskOf (D ⟨j, h⟩) else 0

private theorem maskAt_eq (D : Fin 6 → Finset (Finset (Fin 5))) (j : Nat) (hj : j < 6) :
    maskAt D j = maskOf (D ⟨j, hj⟩) := dif_pos hj

private theorem validOnChain_of_D {D : Fin 6 → Finset (Finset (Fin 5))}
    (hD0 : ∀ S, S ∈ D 0 ↔ (0 : Fin 5) ∉ S)
    (hDinc : ∀ i : Fin 5, D i.castSucc ⊂ D i.succ)
    (f : Fin 5 → Fin 5)
    (hf : ∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ) :
    ∀ (k : Nat) (_hk : k ≤ 5),
      validOnChain (f5Of f) ((List.range (k + 1)).map (maskAt D)) = true := by
  have hD0_sub : ∀ i : Fin 6, D 0 ⊆ D i := by
    intro i; obtain ⟨n, hn⟩ := i
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ m ih => exact (ih (by omega)).trans (hDinc ⟨m, by omega⟩).subset
  have hsnoc : ∀ (l : List Nat) (x y : Nat),
      validOnChain (f5Of f) (l ++ [x]) = true →
      preSubF (f5Of f) x y = true →
      validOnChain (f5Of f) (l ++ [x, y]) = true := by
    intro l
    induction l with
    | nil => intro x y _ hxy; simp [validOnChain, hxy]
    | cons a tl ihl =>
      intro x y h1 hxy
      cases tl with
      | nil =>
        simp only [List.cons_append, List.nil_append, validOnChain, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, hxy, trivial⟩
      | cons b tl' =>
        simp only [List.cons_append, validOnChain, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, ihl x y h1.2 hxy⟩
  intro k hk
  induction k with
  | zero => simp [validOnChain]
  | succ m ih =>
    have hprev := ih (by omega)
    have hlast : preSubF (f5Of f) (maskAt D m) (maskAt D (m + 1)) = true := by
      rw [maskAt_eq D m (by omega), maskAt_eq D (m + 1) (by omega)]
      exact preSubF_of_step hD0 (hD0_sub ⟨m, by omega⟩) f (hf ⟨m, by omega⟩)
    have heq1 : (List.range (m + 1)).map (maskAt D) =
        (List.range m).map (maskAt D) ++ [maskAt D m] := by
      rw [List.range_succ, List.map_append]; rfl
    have heq2 : (List.range (m + 2)).map (maskAt D) =
        (List.range m).map (maskAt D) ++ [maskAt D m, maskAt D (m + 1)] := by
      rw [List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]; rfl
    rw [heq2]
    exact hsnoc _ _ _ (heq1 ▸ hprev) hlast

private theorem verifyCert_sound
    (D : Fin 6 → Finset (Finset (Fin 5)))
    (hD0 : ∀ S, S ∈ D 0 ↔ (0 : Fin 5) ∉ S)
    (hDcard : ∀ i, (D i).card ≤ 23 + i.val)
    (hDdown : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (hDinc : ∀ i : Fin 5, D i.castSucc ⊂ D i.succ)
    (hDwit : ∀ i : Fin 5, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : Fin 5 → Fin 5, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D i.castSucc ∧
        ∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ)
    (hD1le : ∀ S ∈ D 1, (0 : Fin 5) ∈ S → S.card ≤ 3) :
    ∀ (fuel : Nat) (ch : List Nat) (c : Cert),
      verifyCert 5 fuel ch c = true →
      1 ≤ ch.length →
      fuel + ch.length = 6 →
      ch = (List.range ch.length).map (maskAt D) →
      False := by
  have hD0_sub : ∀ i : Fin 6, D 0 ⊆ D i := by
    intro i; obtain ⟨n, hn⟩ := i
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ m ih => exact (ih (by omega)).trans (hDinc ⟨m, by omega⟩).subset
  intro fuel
  induction fuel with
  | zero =>
    intro ch c hver _ hlen hch
    cases c with
    | branch children => simp [verifyCert] at hver
    | fail t k =>
      simp only [verifyCert] at hver
      split at hver
      · rename_i a b ha hb
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hver
        rcases hver with ⟨⟨hbk, hak⟩, hall⟩
        have ht : t + 1 < ch.length := by
          by_contra h
          have := List.getElem?_eq_none (by omega : ch.length ≤ t + 1)
          rw [this] at hb; cases hb
        have ha_eq : a = maskOf (D ⟨t, by omega⟩) := by
          have h1 : ch[t]? = some (maskAt D t) := by
            conv_lhs => rw [hch]
            simp [List.getElem?_map, List.getElem?_range (by omega : t < ch.length)]
          rw [h1, maskAt_eq D t (by omega)] at ha; exact Option.some.inj ha.symm
        have hb_eq : b = maskOf (D ⟨t + 1, by omega⟩) := by
          have h1 : ch[t + 1]? = some (maskAt D (t + 1)) := by
            conv_lhs => rw [hch]
            simp [List.getElem?_map, List.getElem?_range ht]
          rw [h1, maskAt_eq D (t + 1) (by omega)] at hb; exact Option.some.inj hb.symm
        have hk16 : k < 16 := by
          by_contra hge
          have : pow2 k = 0 := by match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => omega | _ + 16 => rfl
          simp [bit, this] at hbk
        have hSin : setOfK k ∈ D ⟨t + 1, by omega⟩ := by
          rw [← bit_maskOf _ k hk16, ← hb_eq]; exact hbk
        have hSnot : setOfK k ∉ D ⟨t, by omega⟩ := by
          rw [← bit_maskOf _ k hk16, ← ha_eq]; simp [hak]
        obtain ⟨f, hrank, hfimg, hfstep⟩ := hDwit ⟨t, by omega⟩ (setOfK k) hSin hSnot
        have hfmem : f5Of f ∈ candFLit := f5Of_mem_candFLit hD0 hD1le f hrank (hfstep 0)
        have hfpre : preBitF (f5Of f) a k = true := by
          rw [ha_eq]
          exact (preBitF_iff hD0 (hD0_sub ⟨t, by omega⟩) f ⟨k, hk16⟩).mpr hfimg
        have hfval : validOnChain (f5Of f) ch = true := by
          have hch' : ch = (List.range ((ch.length - 1) + 1)).map (maskAt D) := by
            have : (ch.length - 1) + 1 = ch.length := by omega
            rw [this]; exact hch
          rw [hch']
          exact validOnChain_of_D hD0 hDinc f hfstep (ch.length - 1) (by omega)
        have hbad := hall (f5Of f) hfmem
        simp [hfpre, hfval] at hbad
      · cases hver
  | succ fuel' ih =>
    intro ch c hver hlen_pos hlen hch
    cases c with
    | fail t k =>
      simp only [verifyCert] at hver
      split at hver
      · rename_i a b ha hb
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hver
        rcases hver with ⟨⟨hbk, hak⟩, hall⟩
        have ht : t + 1 < ch.length := by
          by_contra h
          have := List.getElem?_eq_none (by omega : ch.length ≤ t + 1)
          rw [this] at hb; cases hb
        have ha_eq : a = maskOf (D ⟨t, by omega⟩) := by
          have h1 : ch[t]? = some (maskAt D t) := by
            conv_lhs => rw [hch]
            simp [List.getElem?_map, List.getElem?_range (by omega : t < ch.length)]
          rw [h1, maskAt_eq D t (by omega)] at ha; exact Option.some.inj ha.symm
        have hb_eq : b = maskOf (D ⟨t + 1, by omega⟩) := by
          have h1 : ch[t + 1]? = some (maskAt D (t + 1)) := by
            conv_lhs => rw [hch]
            simp [List.getElem?_map, List.getElem?_range ht]
          rw [h1, maskAt_eq D (t + 1) (by omega)] at hb; exact Option.some.inj hb.symm
        have hk16 : k < 16 := by
          by_contra hge
          have : pow2 k = 0 := by match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => omega | _ + 16 => rfl
          simp [bit, this] at hbk
        have hSin : setOfK k ∈ D ⟨t + 1, by omega⟩ := by
          rw [← bit_maskOf _ k hk16, ← hb_eq]; exact hbk
        have hSnot : setOfK k ∉ D ⟨t, by omega⟩ := by
          rw [← bit_maskOf _ k hk16, ← ha_eq]; simp [hak]
        obtain ⟨f, hrank, hfimg, hfstep⟩ := hDwit ⟨t, by omega⟩ (setOfK k) hSin hSnot
        have hfmem : f5Of f ∈ candFLit := f5Of_mem_candFLit hD0 hD1le f hrank (hfstep 0)
        have hfpre : preBitF (f5Of f) a k = true := by
          rw [ha_eq]
          exact (preBitF_iff hD0 (hD0_sub ⟨t, by omega⟩) f ⟨k, hk16⟩).mpr hfimg
        have hfval : validOnChain (f5Of f) ch = true := by
          have hch' : ch = (List.range ((ch.length - 1) + 1)).map (maskAt D) := by
            have : (ch.length - 1) + 1 = ch.length := by omega
            rw [this]; exact hch
          rw [hch']
          exact validOnChain_of_D hD0 hDinc f hfstep (ch.length - 1) (by omega)
        have hbad := hall (f5Of f) hfmem
        simp [hfpre, hfval] at hbad
      · cases hver
    | branch children =>
      simp only [verifyCert, List.all_eq_true] at hver
      set step := ch.length - 1
      have hstep_lt : step < 5 := by omega
      have hlast : ch.getLast! = maskOf (D ⟨step, by omega⟩) := by
        have hget : ch.getLast! = ch[step] := by
          have hne : ch ≠ [] := by intro h; simp [h] at hlen_pos
          have h1 : ch.getLast! = ch.getLast hne := by
            cases ch with | nil => exact absurd rfl hne | cons a l => rfl
          rw [h1, List.getLast_eq_getElem]
        rw [hget]
        have h1 : ch[step]? = some (maskAt D step) := by
          conv_lhs => rw [hch]
          simp [List.getElem?_map, List.getElem?_range (by omega : step < ch.length)]
        have h2 : ch[step]? = some ch[step] := List.getElem?_eq_getElem (by omega)
        rw [h2, maskAt_eq D step (by omega)] at h1; exact Option.some.inj h1
      set m := maskOf (D ⟨step + 1, by omega⟩)
      have hm_down : m ∈ down16Lit := mem_down16Lit_of_down (hDdown ⟨step + 1, by omega⟩)
      have hm_pop : pop16 m ≤ 7 + (5 - fuel') := by
        have h1 := pop16_le_of_card hD0 (hD0_sub ⟨step + 1, by omega⟩) (hDcard ⟨step + 1, by omega⟩)
        have h2 : 5 - fuel' = step + 1 := by omega
        rw [h2]; exact h1
      have hm_ne : m ≠ ch.getLast! := by
        rw [hlast]
        exact (maskOf_ne_of_ssubset hD0 (hD0_sub ⟨step, by omega⟩) (hDinc ⟨step, hstep_lt⟩)).symm
      have hm_sub : sub16 ch.getLast! m = true := by
        rw [hlast]
        exact sub16_of_subset (hDinc ⟨step, hstep_lt⟩).subset
      have hspec := hver m hm_down
      have hcond : (decide (pop16 m ≤ 7 + (5 - fuel')) && (m != ch.getLast!) && sub16 ch.getLast! m) = true := by
        simp only [decide_eq_true hm_pop, bne_iff_ne.mpr hm_ne, hm_sub, Bool.and_true]
      rw [hcond] at hspec
      simp only [↓reduceIte] at hspec
      cases hlook : lookupCert children m with
      | none => rw [hlook] at hspec; cases hspec
      | some sub =>
        rw [hlook] at hspec
        refine ih (ch ++ [m]) sub hspec (by simp) (by simp; omega) ?_
        have hlen2 : (ch ++ [m]).length = step + 2 := by simp [step]; omega
        rw [hlen2, List.range_succ, List.map_append]
        have heq1 : ch = (List.range (step + 1)).map (maskAt D) := by
          have : step + 1 = ch.length := by omega
          rw [this]; exact hch
        rw [← heq1, List.map_singleton, maskAt_eq D (step + 1) (by omega)]

-- The 11 certified refutations (each checked in ~2s by kernel decide!)
private def h1Cert_0 : Cert := Cert.branch [(4895, Cert.fail 1 9), (5407, Cert.fail 1 10), (5919, Cert.fail 1 9), (4415, Cert.fail 1 5), (4927, Cert.fail 1 5), (5439, Cert.branch [(5951, Cert.fail 0 0), (5503, Cert.fail 0 0)]), (4447, Cert.fail 1 6), (4959, Cert.branch [(5983, Cert.fail 0 0), (4991, Cert.fail 0 0)]), (5471, Cert.fail 1 6), (4479, Cert.fail 1 5)]
private def h1Cert_1 : Cert := Cert.branch [(5919, Cert.fail 0 9), (4927, Cert.fail 0 9), (4959, Cert.branch [(5983, Cert.fail 0 0), (4991, Cert.fail 0 0)])]
private def h1Cert_2 : Cert := Cert.branch [(5919, Cert.fail 0 10), (5439, Cert.branch [(5951, Cert.fail 0 0), (5503, Cert.fail 0 0)]), (5471, Cert.fail 0 10)]
private def h1Cert_3 : Cert := Cert.branch [(319, Cert.branch [(831, Cert.fail 0 0), (1343, Cert.fail 0 2), (1855, Cert.fail 0 2), (3903, Cert.fail 0 2), (4415, Cert.fail 0 4), (4927, Cert.fail 0 4), (5439, Cert.branch [(5951, Cert.fail 0 0), (7999, Cert.fail 0 2), (14143, Cert.fail 0 4), (5503, Cert.fail 0 0), (6015, Cert.fail 0 0), (21887, Cert.fail 1 8), (5631, Cert.fail 0 0)]), (5951, Cert.branch [(7999, Cert.fail 0 0), (14143, Cert.fail 0 0), (6015, Cert.fail 0 0)]), (13119, Cert.fail 0 4), (383, Cert.fail 0 0), (895, Cert.fail 0 0), (1407, Cert.fail 0 2), (1919, Cert.fail 0 2), (4479, Cert.fail 0 4), (4991, Cert.fail 0 4), (5503, Cert.branch [(6015, Cert.fail 0 0), (21887, Cert.fail 1 8), (5631, Cert.fail 0 0)]), (511, Cert.fail 0 0), (1023, Cert.fail 0 0), (1535, Cert.fail 0 2), (4607, Cert.fail 0 4)]), (831, Cert.branch [(1855, Cert.fail 0 2), (3903, Cert.fail 0 2), (4927, Cert.fail 0 4), (5951, Cert.branch [(7999, Cert.fail 0 0), (14143, Cert.fail 0 0), (6015, Cert.fail 0 0)]), (13119, Cert.fail 0 4), (895, Cert.fail 0 0), (1919, Cert.fail 0 2), (4991, Cert.fail 0 4), (1023, Cert.fail 0 0)]), (1343, Cert.branch [(1855, Cert.fail 0 2), (3903, Cert.fail 0 2), (5439, Cert.branch [(5951, Cert.fail 0 0), (7999, Cert.fail 0 2), (14143, Cert.fail 0 4), (5503, Cert.fail 0 0), (6015, Cert.fail 0 0), (21887, Cert.branch [(22399, Cert.fail 1 8), (22015, Cert.fail 1 8)]), (5631, Cert.fail 0 0)]), (5951, Cert.fail 2 9), (1407, Cert.fail 0 2), (1919, Cert.fail 0 2), (5503, Cert.fail 2 6), (1535, Cert.fail 0 2)]), (1855, Cert.branch [(3903, Cert.fail 0 2), (5951, Cert.fail 0 2), (1919, Cert.fail 0 2)]), (4415, Cert.branch [(4927, Cert.fail 0 4), (5439, Cert.branch [(5951, Cert.fail 0 0), (7999, Cert.fail 0 2), (14143, Cert.fail 0 4), (5503, Cert.fail 0 0), (6015, Cert.fail 0 0), (21887, Cert.branch [(22399, Cert.fail 1 8), (22015, Cert.fail 1 8)]), (5631, Cert.fail 0 0)]), (5951, Cert.fail 2 9), (13119, Cert.fail 0 4), (4479, Cert.fail 0 4), (4991, Cert.fail 0 4), (5503, Cert.fail 2 6), (4607, Cert.fail 0 4)]), (4927, Cert.branch [(5951, Cert.fail 0 4), (13119, Cert.fail 0 4), (4991, Cert.fail 0 4)]), (5439, Cert.branch [(5951, Cert.fail 0 0), (5503, Cert.fail 0 0)]), (127, Cert.branch [(383, Cert.fail 2 8), (895, Cert.fail 2 8), (1407, Cert.fail 2 8), (1919, Cert.fail 2 8), (4479, Cert.fail 2 8), (4991, Cert.fail 2 8), (5503, Cert.fail 2 8), (255, Cert.branch [(511, Cert.fail 3 8), (1023, Cert.fail 3 8), (1535, Cert.fail 3 8), (2047, Cert.fail 3 8), (4607, Cert.fail 3 8), (5119, Cert.fail 3 8), (5631, Cert.fail 3 8)]), (511, Cert.fail 2 8), (1023, Cert.fail 2 8), (1535, Cert.fail 2 8), (4607, Cert.fail 2 8)]), (383, Cert.branch [(895, Cert.fail 0 0), (1407, Cert.fail 0 2), (1919, Cert.fail 0 2), (4479, Cert.fail 0 4), (4991, Cert.fail 0 4), (5503, Cert.branch [(6015, Cert.fail 0 0), (21887, Cert.fail 1 6), (5631, Cert.fail 0 0)]), (511, Cert.fail 0 0), (1023, Cert.fail 0 0), (1535, Cert.fail 0 2), (4607, Cert.fail 0 4)]), (895, Cert.branch [(1919, Cert.fail 0 2), (4991, Cert.fail 0 4), (1023, Cert.fail 0 0)]), (1407, Cert.branch [(1919, Cert.fail 0 2), (5503, Cert.branch [(6015, Cert.fail 0 0), (21887, Cert.fail 1 6), (5631, Cert.fail 0 0)]), (1535, Cert.fail 0 2)]), (4479, Cert.branch [(4991, Cert.fail 0 4), (5503, Cert.branch [(6015, Cert.fail 0 0), (21887, Cert.fail 1 6), (5631, Cert.fail 0 0)]), (4607, Cert.fail 0 4)]), (255, Cert.branch [(511, Cert.fail 2 8), (1023, Cert.fail 2 8), (1535, Cert.fail 2 8), (4607, Cert.fail 2 8)]), (511, Cert.branch [(1023, Cert.fail 0 0), (1535, Cert.fail 0 2), (4607, Cert.fail 0 4)])]
private def h1Cert_4 : Cert := Cert.fail 0 8
private def h1Cert_5 : Cert := Cert.branch [(1855, Cert.fail 0 2), (4927, Cert.fail 0 4), (895, Cert.fail 0 2)]
private def h1Cert_6 : Cert := Cert.branch [(1855, Cert.fail 0 3), (5439, Cert.branch [(5951, Cert.fail 0 0), (5503, Cert.fail 0 0)]), (1407, Cert.fail 0 3)]
private def h1Cert_7 : Cert := Cert.branch [(4927, Cert.fail 0 5), (5439, Cert.branch [(5951, Cert.fail 0 0), (5503, Cert.fail 0 0)]), (4479, Cert.fail 0 5)]
private def h1Cert_8 : Cert := Cert.branch [(4959, Cert.branch [(5983, Cert.fail 0 0), (4991, Cert.fail 0 0)]), (5471, Cert.fail 0 6), (4479, Cert.fail 0 6)]
private def h1Cert_9 : Cert := Cert.branch [(383, Cert.fail 1 8), (895, Cert.branch [(1919, Cert.fail 0 3), (4991, Cert.fail 0 5), (1023, Cert.fail 0 1)]), (1407, Cert.branch [(1919, Cert.fail 0 3), (5503, Cert.fail 0 6), (1535, Cert.fail 0 2)]), (4479, Cert.branch [(4991, Cert.fail 0 5), (5503, Cert.fail 0 6), (4607, Cert.fail 0 4)]), (255, Cert.branch [(511, Cert.fail 2 8), (1023, Cert.fail 2 8), (1535, Cert.fail 2 8), (4607, Cert.fail 2 8)]), (511, Cert.fail 1 8)]
private def h1Cert_10 : Cert := Cert.fail 0 8

set_option maxRecDepth 4096 in
private theorem h1Cert_ok_0 : verifyCert 5 4 [0, 4383] h1Cert_0 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_1 : verifyCert 5 4 [0, 4895] h1Cert_1 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_2 : verifyCert 5 4 [0, 5407] h1Cert_2 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_3 : verifyCert 5 4 [0, 63] h1Cert_3 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_4 : verifyCert 5 4 [0, 319] h1Cert_4 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_5 : verifyCert 5 4 [0, 831] h1Cert_5 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_6 : verifyCert 5 4 [0, 1343] h1Cert_6 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_7 : verifyCert 5 4 [0, 4415] h1Cert_7 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_8 : verifyCert 5 4 [0, 4447] h1Cert_8 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_9 : verifyCert 5 4 [0, 127] h1Cert_9 = true := by decide
set_option maxRecDepth 4096 in
private theorem h1Cert_ok_10 : verifyCert 5 4 [0, 383] h1Cert_10 = true := by decide

private theorem h1_normalized
    (D : Fin 6 → Finset (Finset (Fin 5)))
    (hD0 : ∀ S, S ∈ D 0 ↔ (0 : Fin 5) ∉ S)
    (hDcard : ∀ i, (D i).card ≤ 23 + i.val)
    (hDdown : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (hDinc : ∀ i : Fin 5, D i.castSucc ⊂ D i.succ)
    (hDwit : ∀ i : Fin 5, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : Fin 5 → Fin 5, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D i.castSucc ∧
        ∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ)
    (hD1le : ∀ S ∈ D 1, (0 : Fin 5) ∈ S → S.card ≤ 3)
    (hA : ({0, 1, 2} : Finset (Fin 5)) ∈ D 1)
    (hB : ({0, 1, 3} : Finset (Fin 5)) ∈ D 1 ∨ ({0, 3, 4} : Finset (Fin 5)) ∈ D 1) :
    False := by
  have hm0 : maskOf (D 0) = 0 := maskOf_D0 hD0
  set m1 := maskOf (D 1)
  have hm1_down : m1 ∈ down16Lit := mem_down16Lit_of_down (hDdown 1)
  have hm1_pop : pop16 m1 ≤ 8 := pop16_le_of_card hD0 (hDinc 0).subset (hDcard 1)
  have hm1_3 : bit m1 3 = true := by
    rw [bit_maskOf (D 1) 3 (by omega)]
    have : setOfK 3 = {0, 1, 2} := by decide
    rw [this]; exact hA
  have hm1_5_12 : bit m1 5 = true ∨ bit m1 12 = true := by
    rcases hB with hB1 | hB2
    · left; rw [bit_maskOf (D 1) 5 (by omega)]
      have : setOfK 5 = {0, 1, 3} := by decide
      rw [this]; exact hB1
    · right; rw [bit_maskOf (D 1) 12 (by omega)]
      have : setOfK 12 = {0, 3, 4} := by decide
      rw [this]; exact hB2
  have hno4 : ∀ k : Fin 16, (setOfK k.val).card ≥ 4 → bit m1 k.val = false := by
    intro k hk
    by_contra h
    have ht : bit m1 k.val = true := by simpa using h
    rw [bit_maskOf (D 1) k.val k.isLt] at ht
    have hle := hD1le _ ht (zero_mem_setOfK _)
    omega
  have hm1_mem : m1 ∈ h1InitsLit :=
    h1InitsLit_complete m1 hm1_down hm1_pop hm1_3 hm1_5_12
      (hno4 7 (by decide)) (hno4 11 (by decide)) (hno4 13 (by decide))
      (hno4 14 (by decide)) (hno4 15 (by decide))
  have hch_eq : [0, m1] = (List.range 2).map (maskAt D) := by
    simp [List.range_succ, maskAt_eq, hm0, m1]
  simp only [h1InitsLit, List.mem_cons, List.not_mem_nil, or_false] at hm1_mem
  rcases hm1_mem with h | h | h | h | h | h | h | h | h | h | h
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 4383] h1Cert_0 h1Cert_ok_0 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 4895] h1Cert_1 h1Cert_ok_1 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 5407] h1Cert_2 h1Cert_ok_2 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 63] h1Cert_3 h1Cert_ok_3 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 319] h1Cert_4 h1Cert_ok_4 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 831] h1Cert_5 h1Cert_ok_5 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 1343] h1Cert_6 h1Cert_ok_6 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 4415] h1Cert_7 h1Cert_ok_7 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 4447] h1Cert_8 h1Cert_ok_8 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 127] h1Cert_9 h1Cert_ok_9 (by decide) rfl (h ▸ hch_eq)
  · exact verifyCert_sound D hD0 hDcard hDdown hDinc hDwit hD1le 4 [0, 383] h1Cert_10 h1Cert_ok_10 (by decide) rfl (h ▸ hch_eq)

-- Symmetry reduction: find σ : Equiv.Perm (Fin 5) normalizing (q, A, B)

set_option maxRecDepth 2048 in
private theorem exists_perm_normalize (q : Fin 5) (A B : Finset (Fin 5))
    (hqA : q ∈ A) (hAc : A.card = 3) (hqB : q ∈ B) (hBc : B.card = 3) (hAB : A ≠ B) :
    ∃ σ : Equiv.Perm (Fin 5),
      σ 0 = q ∧
      ({0, 1, 2} : Finset (Fin 5)).image σ = A ∧
      (({0, 1, 3} : Finset (Fin 5)).image σ = B ∨ ({0, 3, 4} : Finset (Fin 5)).image σ = B) := by
  have hAe : (A.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqA, hAc]
  have hBe : (B.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqB, hBc]
  obtain ⟨a, b, hab, hAeq⟩ := Finset.card_eq_two.mp hAe
  have haA : a ∈ A.erase q := by rw [hAeq]; simp
  have hbA : b ∈ A.erase q := by rw [hAeq]; simp
  have hqa : q ≠ a := (Finset.mem_erase.mp haA).1.symm
  have hqb : q ≠ b := (Finset.mem_erase.mp hbA).1.symm
  have hAfull : A = {q, a, b} := by
    rw [← Finset.insert_erase hqA, hAeq]
  have hABe : A.erase q ≠ B.erase q := by
    intro h; apply hAB
    rw [← Finset.insert_erase hqA, ← Finset.insert_erase hqB, h]
  -- Helper: given 5 pairwise distinct elements of Fin 5, build Equiv.Perm (Fin 5)
  have mkPerm : ∀ (x0 x1 x2 x3 x4 : Fin 5),
      x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 →
      x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 →
      x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
      ∃ σ : Equiv.Perm (Fin 5), σ 0 = x0 ∧ σ 1 = x1 ∧ σ 2 = x2 ∧ σ 3 = x3 ∧ σ 4 = x4 := by
    intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let g : Fin 5 → Fin 5 := ![x0, x1, x2, x3, x4]
    have hinj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;>
      first | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 | exact absurd hij h04
            | exact absurd hij.symm h01 | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14
            | exact absurd hij.symm h02 | exact absurd hij.symm h12 | exact absurd hij h23 | exact absurd hij h24
            | exact absurd hij.symm h03 | exact absurd hij.symm h13 | exact absurd hij.symm h23 | exact absurd hij h34
            | exact absurd hij.symm h04 | exact absurd hij.symm h14 | exact absurd hij.symm h24 | exact absurd hij.symm h34
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl, rfl⟩
  -- Case split on whether a ∈ B.erase q or b ∈ B.erase q or neither
  by_cases haB : a ∈ B.erase q
  · have hbB : b ∉ B.erase q := by
      intro hbB
      apply hABe
      apply Finset.eq_of_subset_of_card_le
      · rw [hAeq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · omega
    have hBe1 : ((B.erase q).erase a).card = 1 := by rw [Finset.card_erase_of_mem haB, hBe]
    obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hBe1
    have hcB : c ∈ (B.erase q).erase a := by rw [hcEq]; simp
    have hca : c ≠ a := (Finset.mem_erase.mp hcB).1
    have hcq : c ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hcB).2).1
    have hcb : c ≠ b := fun h => hbB (h ▸ (Finset.mem_erase.mp hcB).2)
    have hBfull : B = {q, a, c} := by
      rw [← Finset.insert_erase hqB, ← Finset.insert_erase haB, hcEq]
    -- Pick 5th element d ∉ {q, a, b, c}
    have h4lt : ({q, a, b, c} : Finset (Fin 5)).card < 5 := by
      have := Finset.card_le_four (a := q) (b := a) (c := b) (d := c)
      omega
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({q, a, b, c} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card by simpa using h4lt)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    obtain ⟨hdq, hda, hdb, hdc⟩ := hd
    obtain ⟨σ, h0, h1, h2, h3, h4⟩ :=
      mkPerm q a b c d hqa hqb hcq.symm (Ne.symm hdq) hab hca.symm (Ne.symm hda) hcb.symm (Ne.symm hdb) (Ne.symm hdc)
    refine ⟨σ, h0, ?_, Or.inl ?_⟩
    · simp [Finset.image_insert, h0, h1, h2, hAfull]
    · simp [Finset.image_insert, h0, h1, h3, hBfull]
  · by_cases hbB : b ∈ B.erase q
    · have hBe1 : ((B.erase q).erase b).card = 1 := by rw [Finset.card_erase_of_mem hbB, hBe]
      obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hBe1
      have hcB : c ∈ (B.erase q).erase b := by rw [hcEq]; simp
      have hcb : c ≠ b := (Finset.mem_erase.mp hcB).1
      have hcq : c ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hcB).2).1
      have hca : c ≠ a := fun h => haB (h ▸ (Finset.mem_erase.mp hcB).2)
      have hBfull : B = {q, b, c} := by
        rw [← Finset.insert_erase hqB, ← Finset.insert_erase hbB, hcEq]
      have h4lt : ({q, b, a, c} : Finset (Fin 5)).card < 5 := by
        have := Finset.card_le_four (a := q) (b := b) (c := a) (d := c)
        omega
      obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({q, b, a, c} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card by simpa using h4lt)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      obtain ⟨hdq, hdb, hda, hdc⟩ := hd
      obtain ⟨σ, h0, h1, h2, h3, h4⟩ :=
        mkPerm q b a c d hqb hqa hcq.symm (Ne.symm hdq) hab.symm hcb.symm (Ne.symm hdb) hca.symm (Ne.symm hda) (Ne.symm hdc)
      refine ⟨σ, h0, ?_, Or.inl ?_⟩
      · simp [Finset.image_insert, h0, h1, h2, hAfull]; ext x; simp; tauto
      · simp [Finset.image_insert, h0, h1, h3, hBfull]
    · obtain ⟨c, d, hcd, hBeq⟩ := Finset.card_eq_two.mp hBe
      have hcB : c ∈ B.erase q := by rw [hBeq]; simp
      have hdB : d ∈ B.erase q := by rw [hBeq]; simp
      have hqc : q ≠ c := (Finset.mem_erase.mp hcB).1.symm
      have hqd : q ≠ d := (Finset.mem_erase.mp hdB).1.symm
      have hac : a ≠ c := fun h => haB (h ▸ hcB)
      have had : a ≠ d := fun h => haB (h ▸ hdB)
      have hbc : b ≠ c := fun h => hbB (h ▸ hcB)
      have hbd : b ≠ d := fun h => hbB (h ▸ hdB)
      have hBfull : B = {q, c, d} := by rw [← Finset.insert_erase hqB, hBeq]
      obtain ⟨σ, h0, h1, h2, h3, h4⟩ :=
        mkPerm q a b c d hqa hqb hqc hqd hab hac had hbc hbd hcd
      refine ⟨σ, h0, ?_, Or.inr ?_⟩
      · simp [Finset.image_insert, h0, h1, h2, hAfull]
      · simp [Finset.image_insert, h0, h3, h4, hBfull]

end Sync5H1

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H1_R1.H1 := by
  intro q D hD0 hDcard hDdown hDinc hDwit hD1le A hAD1 hqA hAc B hBD1 hqB hBc
  by_contra hAB
  obtain ⟨σ, hσ0, hσA, hσB⟩ := Sync5H1.exists_perm_normalize q A B hqA hAc hqB hBc hAB
  let D' : Fin 6 → Finset (Finset (Fin 5)) :=
    fun i => Finset.univ.filter fun S => S.image σ ∈ D i
  have hmem : ∀ i S, S ∈ D' i ↔ S.image σ ∈ D i := fun i S => by simp [D']
  have hD'0 : ∀ S, S ∈ D' 0 ↔ (0 : Fin 5) ∉ S := by
    intro S
    rw [hmem, hD0]
    constructor
    · intro h h0; exact h (Finset.mem_image.mpr ⟨0, h0, hσ0⟩)
    · intro h0 hq; obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq
      have : x = 0 := σ.injective (hxq.trans hσ0.symm)
      exact h0 (this ▸ hx)
  have hD'card : ∀ i, (D' i).card ≤ 23 + i.val := by
    intro i
    have hbij : (D' i).card = (D i).card := by
      refine Finset.card_bij (fun S _ => S.image σ) ?_ ?_ ?_
      · intro S hS; exact (hmem i S).mp hS
      · intro S1 _ S2 _ heq
        ext x
        have := Finset.ext_iff.mp heq (σ x)
        simp only [Finset.mem_image] at this
        constructor
        · intro hx
          obtain ⟨y, hy, hyx⟩ := this.mp ⟨x, hx, rfl⟩
          exact (σ.injective hyx) ▸ hy
        · intro hx
          obtain ⟨y, hy, hyx⟩ := this.mpr ⟨x, hx, rfl⟩
          exact (σ.injective hyx) ▸ hy
      · intro T hT
        refine ⟨T.image σ.symm, ?_, ?_⟩
        · rw [hmem, Finset.image_image]; simpa using hT
        · rw [Finset.image_image]; simp
    rw [hbij]; exact hDcard i
  have hD'down : ∀ i, ∀ S ∈ D' i, ∀ T, T ⊆ S → T ∈ D' i := by
    intro i S hS T hTS
    rw [hmem] at hS ⊢
    exact hDdown i _ hS _ (Finset.image_subset_image hTS)
  have hD'inc : ∀ i : Fin 5, D' i.castSucc ⊂ D' i.succ := by
    intro i
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun S hS => (hmem _ _).mpr ((hDinc i).subset ((hmem _ _).mp hS)), ?_⟩
    intro heq
    obtain ⟨T, hT2, hT1⟩ := Finset.exists_of_ssubset (hDinc i)
    have h1 : T.image σ.symm ∈ D' i.succ := by
      rw [hmem, Finset.image_image]; simpa using hT2
    rw [← heq, hmem, Finset.image_image] at h1
    exact hT1 (by simpa using h1)
  have hD'wit : ∀ i : Fin 5, ∀ S ∈ D' i.succ, S ∉ D' i.castSucc →
      ∃ f : Fin 5 → Fin 5, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D' i.castSucc ∧
        ∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D' j.castSucc → T ∈ D' j.succ := by
    intro i S hS2 hS1
    rw [hmem] at hS2 hS1
    obtain ⟨f, hrank, hfimg, hfstep⟩ := hDwit i (S.image σ) hS2 hS1
    let f' : Fin 5 → Fin 5 := fun x => σ.symm (f (σ x))
    refine ⟨f', ?_, ?_, ?_⟩
    · have himg : (Finset.univ.image f') = (Finset.univ.image f).image σ.symm := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, f']
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨f (σ x), ⟨σ x, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨w, rfl⟩, rfl⟩; exact ⟨σ.symm w, by simp⟩
      rw [himg, Finset.card_image_of_injective _ σ.symm.injective]
      exact hrank
    · rw [hmem, Finset.image_image]
      have hcomp : (σ ∘ f') = f ∘ σ := by ext x; simp [f']
      rw [hcomp, ← Finset.image_image]
      exact hfimg
    · intro j T hT
      rw [hmem] at hT ⊢
      rw [Finset.image_image] at hT
      have hcomp : (σ ∘ f') = f ∘ σ := by ext x; simp [f']
      rw [hcomp, ← Finset.image_image] at hT
      exact hfstep j (T.image σ) hT
  have hD'1le : ∀ S ∈ D' 1, (0 : Fin 5) ∈ S → S.card ≤ 3 := by
    intro S hS h0S
    rw [hmem] at hS
    have hq : q ∈ S.image σ := Finset.mem_image.mpr ⟨0, h0S, hσ0⟩
    have hle := hD1le (S.image σ) hS hq
    rwa [Finset.card_image_of_injective _ σ.injective] at hle
  have hA' : ({0, 1, 2} : Finset (Fin 5)) ∈ D' 1 := by rw [hmem, hσA]; exact hAD1
  have hB' : ({0, 1, 3} : Finset (Fin 5)) ∈ D' 1 ∨ ({0, 3, 4} : Finset (Fin 5)) ∈ D' 1 := by
    rcases hσB with h1 | h2
    · left; rw [hmem, h1]; exact hBD1
    · right; rw [hmem, h2]; exact hBD1
  exact Sync5H1.h1_normalized D' hD'0 hD'card hD'down hD'inc hD'wit hD'1le hA' hB'
