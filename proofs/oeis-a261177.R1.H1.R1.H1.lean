import OMAReductions.R_oeis_a261177_R1_H1_R1
import Mathlib

-- Step oeis-a261177.R1.H1.R1.H1: the Delacorte score of every 3-by-3 filling is at most 180.
-- Credit: @adammcarter

/-!
Proof outline.

Write the doubled score as a sum over ordered pairs of labels of gcd times squared distance.
Only labels 2, 3, 4, 6, 8, 9 meet another label with gcd above 1. Splitting gcd = 1 + (gcd - 1),
the part with coefficient 1 is the sum of all squared distances of the grid, which is 216 for
every filling. The rest only depends on where the six labels 2, 3, 4, 6, 8, 9 sit; a kernel
check over all placements of these six labels (split into 72 cases by the cells of 6 and 4)
shows that it is at most 144. So the doubled score is at most 360 and the score at most 180.
-/

open OMA.S_oeis_a261177

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0001 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0002 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0010 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0011 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0012 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0020 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0021 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0022 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k00 : ∀ x4 y4 : Fin 3, ¬(x4 = (0:Fin 3) ∧ y4 = (0:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact absurd ⟨rfl, rfl⟩ h
  · exact a261177_k0001
  · exact a261177_k0002
  · exact a261177_k0010
  · exact a261177_k0011
  · exact a261177_k0012
  · exact a261177_k0020
  · exact a261177_k0021
  · exact a261177_k0022

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0100 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0102 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0110 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0111 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0112 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0120 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0121 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0122 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k01 : ∀ x4 y4 : Fin 3, ¬(x4 = (0:Fin 3) ∧ y4 = (1:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact a261177_k0100
  · exact absurd ⟨rfl, rfl⟩ h
  · exact a261177_k0102
  · exact a261177_k0110
  · exact a261177_k0111
  · exact a261177_k0112
  · exact a261177_k0120
  · exact a261177_k0121
  · exact a261177_k0122

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0200 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0201 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0210 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0211 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0212 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0220 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0221 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k0222 : ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k02 : ∀ x4 y4 : Fin 3, ¬(x4 = (0:Fin 3) ∧ y4 = (2:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((0:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact a261177_k0200
  · exact a261177_k0201
  · exact absurd ⟨rfl, rfl⟩ h
  · exact a261177_k0210
  · exact a261177_k0211
  · exact a261177_k0212
  · exact a261177_k0220
  · exact a261177_k0221
  · exact a261177_k0222

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1000 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1001 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1002 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1011 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1012 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1020 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1021 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1022 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k10 : ∀ x4 y4 : Fin 3, ¬(x4 = (1:Fin 3) ∧ y4 = (0:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact a261177_k1000
  · exact a261177_k1001
  · exact a261177_k1002
  · exact absurd ⟨rfl, rfl⟩ h
  · exact a261177_k1011
  · exact a261177_k1012
  · exact a261177_k1020
  · exact a261177_k1021
  · exact a261177_k1022

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1100 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1101 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1102 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1110 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1112 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1120 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1121 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1122 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k11 : ∀ x4 y4 : Fin 3, ¬(x4 = (1:Fin 3) ∧ y4 = (1:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact a261177_k1100
  · exact a261177_k1101
  · exact a261177_k1102
  · exact a261177_k1110
  · exact absurd ⟨rfl, rfl⟩ h
  · exact a261177_k1112
  · exact a261177_k1120
  · exact a261177_k1121
  · exact a261177_k1122

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1200 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1201 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1202 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1210 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1211 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1220 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1221 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k1222 : ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k12 : ∀ x4 y4 : Fin 3, ¬(x4 = (1:Fin 3) ∧ y4 = (2:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((1:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact a261177_k1200
  · exact a261177_k1201
  · exact a261177_k1202
  · exact a261177_k1210
  · exact a261177_k1211
  · exact absurd ⟨rfl, rfl⟩ h
  · exact a261177_k1220
  · exact a261177_k1221
  · exact a261177_k1222

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2000 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2001 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2002 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2010 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2011 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2012 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2021 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2022 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k20 : ∀ x4 y4 : Fin 3, ¬(x4 = (2:Fin 3) ∧ y4 = (0:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(0:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact a261177_k2000
  · exact a261177_k2001
  · exact a261177_k2002
  · exact a261177_k2010
  · exact a261177_k2011
  · exact a261177_k2012
  · exact absurd ⟨rfl, rfl⟩ h
  · exact a261177_k2021
  · exact a261177_k2022

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2100 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2101 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2102 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2110 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2111 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2112 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2120 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2122 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k21 : ∀ x4 y4 : Fin 3, ¬(x4 = (2:Fin 3) ∧ y4 = (1:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(1:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact a261177_k2100
  · exact a261177_k2101
  · exact a261177_k2102
  · exact a261177_k2110
  · exact a261177_k2111
  · exact a261177_k2112
  · exact a261177_k2120
  · exact absurd ⟨rfl, rfl⟩ h
  · exact a261177_k2122

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2200 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2201 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2202 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (0:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (0:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (0:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (0:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((0:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(0:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2210 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2211 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2212 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (1:Fin 3) ∧ y8 = (2:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (1:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (1:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (1:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2)+3*((((1:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(1:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2220 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (0:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (0:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (0:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (0:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(0:Fin 3))^2+(((0:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(0:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((0:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(0:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem a261177_k2221 : ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = (2:Fin 3) ∧ y8 = (1:Fin 3)) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = (2:Fin 3) ∧ y2 = (1:Fin 3)) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = (2:Fin 3) ∧ y3 = (1:Fin 3)) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = (2:Fin 3) ∧ y9 = (1:Fin 3)) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(1:Fin 3))^2+(((1:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+((((2:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-(1:Fin 3))^2)+3*((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((1:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(1:Fin 3))^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  decide +kernel

theorem a261177_k22 : ∀ x4 y4 : Fin 3, ¬(x4 = (2:Fin 3) ∧ y4 = (2:Fin 3)) → ∀ x8 y8 : Fin 3, ¬(x8 = (2:Fin 3) ∧ y8 = (2:Fin 3)) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = (2:Fin 3) ∧ y2 = (2:Fin 3)) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = (2:Fin 3) ∧ y3 = (2:Fin 3)) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = (2:Fin 3) ∧ y9 = (2:Fin 3)) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x2)^2+((y2:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x4)^2+((y4:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+((((2:Fin 3):ℕ)-x8)^2+((x8:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y8)^2+((y8:ℕ)-(2:Fin 3))^2)+2*((((x3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-x3)^2+((y3:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+((((2:Fin 3):ℕ)-x9)^2+((x9:ℕ)-(2:Fin 3))^2+(((2:Fin 3):ℕ)-y9)^2+((y9:ℕ)-(2:Fin 3))^2)) ≤ 72 := by
  intro x4 y4 h
  fin_cases x4 <;> fin_cases y4
  · exact a261177_k2200
  · exact a261177_k2201
  · exact a261177_k2202
  · exact a261177_k2210
  · exact a261177_k2211
  · exact a261177_k2212
  · exact a261177_k2220
  · exact a261177_k2221
  · exact absurd ⟨rfl, rfl⟩ h

theorem a261177_key : ∀ x6 y6 x4 y4 : Fin 3, ¬(x4 = x6 ∧ y4 = y6) → ∀ x8 y8 : Fin 3, ¬(x8 = x6 ∧ y8 = y6) → ¬(x8 = x4 ∧ y8 = y4) →
  ∀ x2 y2 : Fin 3, ¬(x2 = x6 ∧ y2 = y6) → ¬(x2 = x4 ∧ y2 = y4) → ¬(x2 = x8 ∧ y2 = y8) →
  ∀ x3 y3 : Fin 3, ¬(x3 = x6 ∧ y3 = y6) → ¬(x3 = x4 ∧ y3 = y4) → ¬(x3 = x8 ∧ y3 = y8) → ¬(x3 = x2 ∧ y3 = y2) →
  ∀ x9 y9 : Fin 3, ¬(x9 = x6 ∧ y9 = y6) → ¬(x9 = x4 ∧ y9 = y4) → ¬(x9 = x8 ∧ y9 = y8) → ¬(x9 = x2 ∧ y9 = y2) → ¬(x9 = x3 ∧ y9 = y3) →
  (((x2:ℕ)-x4)^2+((x4:ℕ)-x2)^2+((y2:ℕ)-y4)^2+((y4:ℕ)-y2)^2)+(((x2:ℕ)-x6)^2+((x6:ℕ)-x2)^2+((y2:ℕ)-y6)^2+((y6:ℕ)-y2)^2)+(((x2:ℕ)-x8)^2+((x8:ℕ)-x2)^2+((y2:ℕ)-y8)^2+((y8:ℕ)-y2)^2)+(((x4:ℕ)-x6)^2+((x6:ℕ)-x4)^2+((y4:ℕ)-y6)^2+((y6:ℕ)-y4)^2)+3*(((x4:ℕ)-x8)^2+((x8:ℕ)-x4)^2+((y4:ℕ)-y8)^2+((y8:ℕ)-y4)^2)+(((x6:ℕ)-x8)^2+((x8:ℕ)-x6)^2+((y6:ℕ)-y8)^2+((y8:ℕ)-y6)^2)+2*((((x3:ℕ)-x6)^2+((x6:ℕ)-x3)^2+((y3:ℕ)-y6)^2+((y6:ℕ)-y3)^2)+(((x3:ℕ)-x9)^2+((x9:ℕ)-x3)^2+((y3:ℕ)-y9)^2+((y9:ℕ)-y3)^2)+(((x6:ℕ)-x9)^2+((x9:ℕ)-x6)^2+((y6:ℕ)-y9)^2+((y9:ℕ)-y6)^2)) ≤ 72 := by
  intro x6 y6
  fin_cases x6 <;> fin_cases y6
  · exact a261177_k00
  · exact a261177_k01
  · exact a261177_k02
  · exact a261177_k10
  · exact a261177_k11
  · exact a261177_k12
  · exact a261177_k20
  · exact a261177_k21
  · exact a261177_k22

theorem a261177_sum_comp (π : Equiv.Perm (Fin 3 × Fin 3)) (F : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℕ) :
    ∑ p, ∑ q, F (π p) (π q) = ∑ p, ∑ q, F p q := by
  calc ∑ p, ∑ q, F (π p) (π q) = ∑ p, ∑ q, F (π p) q := by
        congr 1; ext p; exact Equiv.sum_comp π (F (π p))
    _ = ∑ p, ∑ q, F p q := Equiv.sum_comp π (fun p => ∑ q, F p q)

theorem a261177_w (a b c d : Fin 3) :
    (((((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ^ 2 + (((c : ℕ) : ℤ) - ((d : ℕ) : ℤ)) ^ 2).toNat) =
      ((a : ℕ) - b) ^ 2 + ((b : ℕ) - a) ^ 2 + ((c : ℕ) - d) ^ 2 + ((d : ℕ) - c) ^ 2 := by
  revert a b c d
  decide

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1.H1 := by
  intro n hn σ
  subst hn
  show val 3 _ ≤ 180
  unfold val
  apply Nat.div_le_of_le_mul
  have hT := a261177_sum_comp σ.symm (fun p q => (((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) ^ 2 + (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)) ^ 2).toNat))
  have h216 : (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, (((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) ^ 2 + (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)) ^ 2).toNat)) = 216 := by
    decide
  rw [h216] at hT
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three] at hT
  norm_num at hT
  have hk := a261177_key (σ.symm (1, 2)).1 (σ.symm (1, 2)).2 (σ.symm (1, 0)).1 (σ.symm (1, 0)).2 (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (σ.symm (2, 1)).1 (σ.symm (2, 1)).2 (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (σ.symm (0, 1)).1 (σ.symm (0, 1)).2 (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (σ.symm (0, 2)).1 (σ.symm (0, 2)).2 (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (σ.symm (2, 2)).1 (σ.symm (2, 2)).2 (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide)) (fun h => absurd (σ.symm.injective (Prod.ext h.1 h.2)) (by decide))
  rw [← Equiv.sum_comp σ.symm]
  simp only [Equiv.apply_symm_apply]
  conv_lhs => arg 2; ext p; rw [← Equiv.sum_comp σ.symm]
  simp only [Equiv.apply_symm_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, finProdFinEquiv_apply_val]
  norm_num
  simp only [a261177_w] at hT hk ⊢
  linarith
