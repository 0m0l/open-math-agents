import OMAStatements.S_mo_474984
import Mathlib

open OMA.S_mo_474984
open scoped Matrix

namespace OMAMo474984Proof

private lemma fv0 : (0 : Fin 8).val = 0 := rfl
private lemma fv1 : (1 : Fin 8).val = 1 := rfl
private lemma fv2 : (2 : Fin 8).val = 2 := rfl
private lemma fv3 : (3 : Fin 8).val = 3 := rfl
private lemma fv4 : (4 : Fin 8).val = 4 := rfl
private lemma fv5 : (5 : Fin 8).val = 5 := rfl
private lemma fv6 : (6 : Fin 8).val = 6 := rfl
private lemma fv7 : (7 : Fin 8).val = 7 := rfl

private def bmulZ (i j k : Fin 8) : ℤ :=
  match i.val, j.val, k.val with
  | 0, 0, 0 => 2
  | 0, 1, 1 => 2
  | 0, 2, 2 => 2
  | 0, 3, 3 => 2
  | 0, 4, 4 => 2
  | 0, 5, 5 => 2
  | 0, 6, 6 => 2
  | 0, 7, 7 => 2
  | 1, 0, 1 => 2
  | 1, 1, 0 => 2
  | 1, 2, 3 => 2
  | 1, 3, 2 => 2
  | 1, 4, 5 => 2
  | 1, 5, 4 => 2
  | 1, 6, 7 => 2
  | 1, 7, 6 => 2
  | 2, 0, 2 => 2
  | 2, 1, 3 => 2
  | 2, 2, 0 => 2
  | 2, 3, 1 => 2
  | 2, 4, 6 => 2
  | 2, 5, 7 => 2
  | 2, 6, 4 => 2
  | 2, 7, 5 => 2
  | 3, 0, 3 => 2
  | 3, 1, 2 => 2
  | 3, 2, 1 => 2
  | 3, 3, 0 => 2
  | 3, 4, 7 => 2
  | 3, 5, 6 => 2
  | 3, 6, 5 => 2
  | 3, 7, 4 => 2
  | 4, 0, 4 => 2
  | 4, 1, 6 => 2
  | 4, 2, 5 => 2
  | 4, 3, 7 => 2
  | 4, 4, 0 => 1
  | 4, 4, 1 => 1
  | 4, 4, 2 => 1
  | 4, 4, 3 => -1
  | 4, 5, 0 => 1
  | 4, 5, 1 => -1
  | 4, 5, 2 => 1
  | 4, 5, 3 => 1
  | 4, 6, 0 => 1
  | 4, 6, 1 => 1
  | 4, 6, 2 => -1
  | 4, 6, 3 => 1
  | 4, 7, 0 => -1
  | 4, 7, 1 => 1
  | 4, 7, 2 => 1
  | 4, 7, 3 => 1
  | 5, 0, 5 => 2
  | 5, 1, 7 => 2
  | 5, 2, 4 => 2
  | 5, 3, 6 => 2
  | 5, 4, 0 => 1
  | 5, 4, 1 => 1
  | 5, 4, 2 => -1
  | 5, 4, 3 => 1
  | 5, 5, 0 => -1
  | 5, 5, 1 => 1
  | 5, 5, 2 => 1
  | 5, 5, 3 => 1
  | 5, 6, 0 => 1
  | 5, 6, 1 => 1
  | 5, 6, 2 => 1
  | 5, 6, 3 => -1
  | 5, 7, 0 => 1
  | 5, 7, 1 => -1
  | 5, 7, 2 => 1
  | 5, 7, 3 => 1
  | 6, 0, 6 => 2
  | 6, 1, 4 => 2
  | 6, 2, 7 => 2
  | 6, 3, 5 => 2
  | 6, 4, 0 => 1
  | 6, 4, 1 => -1
  | 6, 4, 2 => 1
  | 6, 4, 3 => 1
  | 6, 5, 0 => 1
  | 6, 5, 1 => 1
  | 6, 5, 2 => 1
  | 6, 5, 3 => -1
  | 6, 6, 0 => -1
  | 6, 6, 1 => 1
  | 6, 6, 2 => 1
  | 6, 6, 3 => 1
  | 6, 7, 0 => 1
  | 6, 7, 1 => 1
  | 6, 7, 2 => -1
  | 6, 7, 3 => 1
  | 7, 0, 7 => 2
  | 7, 1, 5 => 2
  | 7, 2, 6 => 2
  | 7, 3, 4 => 2
  | 7, 4, 0 => -1
  | 7, 4, 1 => 1
  | 7, 4, 2 => 1
  | 7, 4, 3 => 1
  | 7, 5, 0 => 1
  | 7, 5, 1 => 1
  | 7, 5, 2 => -1
  | 7, 5, 3 => 1
  | 7, 6, 0 => 1
  | 7, 6, 1 => -1
  | 7, 6, 2 => 1
  | 7, 6, 3 => 1
  | 7, 7, 0 => 1
  | 7, 7, 1 => 1
  | 7, 7, 2 => 1
  | 7, 7, 3 => -1
  | _, _, _ => 0

private lemma bmulZ_k0 : ∀ i j : Fin 8, bmulZ i j 0 = (if i = 0 ∧ j = 0 then (2 : ℤ) else 0) + (if i = 1 ∧ j = 1 then (2 : ℤ) else 0) + (if i = 2 ∧ j = 2 then (2 : ℤ) else 0) + (if i = 3 ∧ j = 3 then (2 : ℤ) else 0) + (if i = 4 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 7 then (-1 : ℤ) else 0) + (if i = 5 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 5 then (-1 : ℤ) else 0) + (if i = 5 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 6 then (-1 : ℤ) else 0) + (if i = 6 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 4 then (-1 : ℤ) else 0) + (if i = 7 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 7 then (1 : ℤ) else 0) := by decide
private lemma bmulZ_k1 : ∀ i j : Fin 8, bmulZ i j 1 = (if i = 0 ∧ j = 1 then (2 : ℤ) else 0) + (if i = 1 ∧ j = 0 then (2 : ℤ) else 0) + (if i = 2 ∧ j = 3 then (2 : ℤ) else 0) + (if i = 3 ∧ j = 2 then (2 : ℤ) else 0) + (if i = 4 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 5 then (-1 : ℤ) else 0) + (if i = 4 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 7 then (-1 : ℤ) else 0) + (if i = 6 ∧ j = 4 then (-1 : ℤ) else 0) + (if i = 6 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 6 then (-1 : ℤ) else 0) + (if i = 7 ∧ j = 7 then (1 : ℤ) else 0) := by decide
private lemma bmulZ_k2 : ∀ i j : Fin 8, bmulZ i j 2 = (if i = 0 ∧ j = 2 then (2 : ℤ) else 0) + (if i = 1 ∧ j = 3 then (2 : ℤ) else 0) + (if i = 2 ∧ j = 0 then (2 : ℤ) else 0) + (if i = 3 ∧ j = 1 then (2 : ℤ) else 0) + (if i = 4 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 6 then (-1 : ℤ) else 0) + (if i = 4 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 4 then (-1 : ℤ) else 0) + (if i = 5 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 7 then (-1 : ℤ) else 0) + (if i = 7 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 5 then (-1 : ℤ) else 0) + (if i = 7 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 7 then (1 : ℤ) else 0) := by decide
private lemma bmulZ_k3 : ∀ i j : Fin 8, bmulZ i j 3 = (if i = 0 ∧ j = 3 then (2 : ℤ) else 0) + (if i = 1 ∧ j = 2 then (2 : ℤ) else 0) + (if i = 2 ∧ j = 1 then (2 : ℤ) else 0) + (if i = 3 ∧ j = 0 then (2 : ℤ) else 0) + (if i = 4 ∧ j = 4 then (-1 : ℤ) else 0) + (if i = 4 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 4 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 5 ∧ j = 6 then (-1 : ℤ) else 0) + (if i = 5 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 5 then (-1 : ℤ) else 0) + (if i = 6 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 6 ∧ j = 7 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 4 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 5 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 6 then (1 : ℤ) else 0) + (if i = 7 ∧ j = 7 then (-1 : ℤ) else 0) := by decide
private lemma bmulZ_k4 : ∀ i j : Fin 8, bmulZ i j 4 = (if i = 0 ∧ j = 4 then (2 : ℤ) else 0) + (if i = 1 ∧ j = 5 then (2 : ℤ) else 0) + (if i = 2 ∧ j = 6 then (2 : ℤ) else 0) + (if i = 3 ∧ j = 7 then (2 : ℤ) else 0) + (if i = 4 ∧ j = 0 then (2 : ℤ) else 0) + (if i = 5 ∧ j = 2 then (2 : ℤ) else 0) + (if i = 6 ∧ j = 1 then (2 : ℤ) else 0) + (if i = 7 ∧ j = 3 then (2 : ℤ) else 0) := by decide
private lemma bmulZ_k5 : ∀ i j : Fin 8, bmulZ i j 5 = (if i = 0 ∧ j = 5 then (2 : ℤ) else 0) + (if i = 1 ∧ j = 4 then (2 : ℤ) else 0) + (if i = 2 ∧ j = 7 then (2 : ℤ) else 0) + (if i = 3 ∧ j = 6 then (2 : ℤ) else 0) + (if i = 4 ∧ j = 2 then (2 : ℤ) else 0) + (if i = 5 ∧ j = 0 then (2 : ℤ) else 0) + (if i = 6 ∧ j = 3 then (2 : ℤ) else 0) + (if i = 7 ∧ j = 1 then (2 : ℤ) else 0) := by decide
private lemma bmulZ_k6 : ∀ i j : Fin 8, bmulZ i j 6 = (if i = 0 ∧ j = 6 then (2 : ℤ) else 0) + (if i = 1 ∧ j = 7 then (2 : ℤ) else 0) + (if i = 2 ∧ j = 4 then (2 : ℤ) else 0) + (if i = 3 ∧ j = 5 then (2 : ℤ) else 0) + (if i = 4 ∧ j = 1 then (2 : ℤ) else 0) + (if i = 5 ∧ j = 3 then (2 : ℤ) else 0) + (if i = 6 ∧ j = 0 then (2 : ℤ) else 0) + (if i = 7 ∧ j = 2 then (2 : ℤ) else 0) := by decide
private lemma bmulZ_k7 : ∀ i j : Fin 8, bmulZ i j 7 = (if i = 0 ∧ j = 7 then (2 : ℤ) else 0) + (if i = 1 ∧ j = 6 then (2 : ℤ) else 0) + (if i = 2 ∧ j = 5 then (2 : ℤ) else 0) + (if i = 3 ∧ j = 4 then (2 : ℤ) else 0) + (if i = 4 ∧ j = 3 then (2 : ℤ) else 0) + (if i = 5 ∧ j = 1 then (2 : ℤ) else 0) + (if i = 6 ∧ j = 2 then (2 : ℤ) else 0) + (if i = 7 ∧ j = 0 then (2 : ℤ) else 0) := by decide

private def bDeltaZ (i a b : Fin 8) : ℤ :=
  match i.val, a.val, b.val with
  | 0, 0, 0 => 2
  | 1, 1, 1 => 2
  | 2, 2, 2 => 2
  | 3, 3, 3 => 2
  | 4, 4, 4 => 1
  | 4, 4, 5 => 1
  | 4, 6, 4 => 1
  | 4, 6, 5 => -1
  | 5, 5, 4 => 1
  | 5, 5, 5 => 1
  | 5, 7, 4 => -1
  | 5, 7, 5 => 1
  | 6, 4, 6 => 1
  | 6, 4, 7 => -1
  | 6, 6, 6 => 1
  | 6, 6, 7 => 1
  | 7, 5, 6 => -1
  | 7, 5, 7 => 1
  | 7, 7, 6 => 1
  | 7, 7, 7 => 1
  | _, _, _ => 0

private def bStarZ (i k : Fin 8) : ℤ :=
  match i.val, k.val with
  | 0, 0 => 2
  | 1, 1 => 2
  | 2, 2 => 2
  | 3, 3 => 2
  | 4, 4 => 1
  | 4, 5 => 1
  | 4, 6 => 1
  | 4, 7 => -1
  | 5, 4 => 1
  | 5, 5 => -1
  | 5, 6 => 1
  | 5, 7 => 1
  | 6, 4 => 1
  | 6, 5 => 1
  | 6, 6 => -1
  | 6, 7 => 1
  | 7, 4 => -1
  | 7, 5 => 1
  | 7, 6 => 1
  | 7, 7 => 1
  | _, _ => 0

private lemma h8S_0 (u : H8) : h8S u 0 = u 0 := rfl
private lemma h8S_1 (u : H8) : h8S u 1 = u 1 := rfl
private lemma h8S_2 (u : H8) : h8S u 2 = u 2 := rfl
private lemma h8S_3 (u : H8) : h8S u 3 = u 3 := rfl
private lemma h8S_4 (u : H8) : h8S u 4 = u 4 := rfl
private lemma h8S_5 (u : H8) : h8S u 5 = u 6 := rfl
private lemma h8S_6 (u : H8) : h8S u 6 = u 5 := rfl
private lemma h8S_7 (u : H8) : h8S u 7 = u 7 := rfl

private lemma bDeltaZ_0 : ∀ a b : Fin 8, bDeltaZ 0 a b = if a = 0 ∧ b = 0 then 2 else 0 := by decide
private lemma bDeltaZ_1 : ∀ a b : Fin 8, bDeltaZ 1 a b = if a = 1 ∧ b = 1 then 2 else 0 := by decide
private lemma bDeltaZ_2 : ∀ a b : Fin 8, bDeltaZ 2 a b = if a = 2 ∧ b = 2 then 2 else 0 := by decide
private lemma bDeltaZ_3 : ∀ a b : Fin 8, bDeltaZ 3 a b = if a = 3 ∧ b = 3 then 2 else 0 := by decide
private lemma bDeltaZ_4 : ∀ a b : Fin 8, bDeltaZ 4 a b = (if a = 4 ∧ b = 4 then 1 else 0) + (if a = 4 ∧ b = 5 then 1 else 0) + (if a = 6 ∧ b = 4 then 1 else 0) - (if a = 6 ∧ b = 5 then 1 else 0) := by decide
private lemma bDeltaZ_5 : ∀ a b : Fin 8, bDeltaZ 5 a b = (if a = 5 ∧ b = 4 then 1 else 0) + (if a = 5 ∧ b = 5 then 1 else 0) - (if a = 7 ∧ b = 4 then 1 else 0) + (if a = 7 ∧ b = 5 then 1 else 0) := by decide
private lemma bDeltaZ_6 : ∀ a b : Fin 8, bDeltaZ 6 a b = (if a = 4 ∧ b = 6 then 1 else 0) - (if a = 4 ∧ b = 7 then 1 else 0) + (if a = 6 ∧ b = 6 then 1 else 0) + (if a = 6 ∧ b = 7 then 1 else 0) := by decide
private lemma bDeltaZ_7 : ∀ a b : Fin 8, bDeltaZ 7 a b = -(if a = 5 ∧ b = 6 then 1 else 0) + (if a = 5 ∧ b = 7 then 1 else 0) + (if a = 7 ∧ b = 6 then 1 else 0) + (if a = 7 ∧ b = 7 then 1 else 0) := by decide

private lemma bStarZ_0 : ∀ k : Fin 8, bStarZ 0 k = if k = 0 then 2 else 0 := by decide
private lemma bStarZ_1 : ∀ k : Fin 8, bStarZ 1 k = if k = 1 then 2 else 0 := by decide
private lemma bStarZ_2 : ∀ k : Fin 8, bStarZ 2 k = if k = 2 then 2 else 0 := by decide
private lemma bStarZ_3 : ∀ k : Fin 8, bStarZ 3 k = if k = 3 then 2 else 0 := by decide
private lemma bStarZ_4 : ∀ k : Fin 8, bStarZ 4 k = (if k = 4 then 1 else 0) + (if k = 5 then 1 else 0) + (if k = 6 then 1 else 0) - (if k = 7 then 1 else 0) := by decide
private lemma bStarZ_5 : ∀ k : Fin 8, bStarZ 5 k = (if k = 4 then 1 else 0) - (if k = 5 then 1 else 0) + (if k = 6 then 1 else 0) + (if k = 7 then 1 else 0) := by decide
private lemma bStarZ_6 : ∀ k : Fin 8, bStarZ 6 k = (if k = 4 then 1 else 0) + (if k = 5 then 1 else 0) - (if k = 6 then 1 else 0) + (if k = 7 then 1 else 0) := by decide
private lemma bStarZ_7 : ∀ k : Fin 8, bStarZ 7 k = -(if k = 4 then 1 else 0) + (if k = 5 then 1 else 0) + (if k = 6 then 1 else 0) + (if k = 7 then 1 else 0) := by decide

private def dSupp (i : Fin 8) : List (Fin 8 × Fin 8 × ℤ) :=
  match i.val with
  | 0 => [(0, 0, 2)]
  | 1 => [(1, 1, 2)]
  | 2 => [(2, 2, 2)]
  | 3 => [(3, 3, 2)]
  | 4 => [(4, 4, 1), (4, 5, 1), (6, 4, 1), (6, 5, -1)]
  | 5 => [(5, 4, 1), (5, 5, 1), (7, 4, -1), (7, 5, 1)]
  | 6 => [(4, 6, 1), (4, 7, -1), (6, 6, 1), (6, 7, 1)]
  | 7 => [(5, 6, -1), (5, 7, 1), (7, 6, 1), (7, 7, 1)]
  | _ => []

private def stSupp (i : Fin 8) : List (Fin 8 × ℤ) :=
  match i.val with
  | 0 => [(0, 2)]
  | 1 => [(1, 2)]
  | 2 => [(2, 2)]
  | 3 => [(3, 2)]
  | 4 => [(4, 1), (5, 1), (6, 1), (7, -1)]
  | 5 => [(4, 1), (5, -1), (6, 1), (7, 1)]
  | 6 => [(4, 1), (5, 1), (6, -1), (7, 1)]
  | 7 => [(4, -1), (5, 1), (6, 1), (7, 1)]
  | _ => []

private def sIdx (x : Fin 8) : Fin 8 :=
  match x.val with | 5 => 6 | 6 => 5 | _ => x

private def bmulRawZ (i j k : Fin 8) : ℤ :=
  let a1 := i.val % 2; let b1 := (i.val / 2) % 2; let c1 := i.val / 4
  let a2r := j.val % 2; let b2r := (j.val / 2) % 2; let c2 := j.val / 4
  let a2 := if c1 = 1 then b2r else a2r; let b2 := if c1 = 1 then a2r else b2r
  let a := (a1 + a2) % 2; let b := (b1 + b2) % 2
  if c1 = 1 ∧ c2 = 1 then
    if k.val = a + 2 * b then 1
    else if k.val = ((a + 1) % 2) + 2 * b then 1
    else if k.val = a + 2 * ((b + 1) % 2) then 1
    else if k.val = ((a + 1) % 2) + 2 * ((b + 1) % 2) then -1
    else 0
  else if k.val = a + 2 * b + 4 * ((c1 + c2) % 2) then 2 else 0

private lemma bmul_eq_Z (i j k : Fin 8) : bmul i j k = (bmulZ i j k : ℂ) / 2 := by
  have hZ : ∀ i j k : Fin 8, bmulRawZ i j k = bmulZ i j k := by decide
  rw [← hZ i j k]; unfold bmul bmulRawZ; dsimp only
  by_cases h1 : i.val / 4 = 1 ∧ j.val / 4 = 1
  · rw [if_pos h1, if_pos h1]
    by_cases ha : k.val = (i.val % 2 + (if i.val / 4 = 1 then j.val / 2 % 2 else j.val % 2)) % 2 + 2 * ((i.val / 2 % 2 + (if i.val / 4 = 1 then j.val % 2 else j.val / 2 % 2)) % 2)
    · rw [if_pos ha, if_pos ha]; norm_num
    · rw [if_neg ha, if_neg ha]
      by_cases hb : k.val = ((i.val % 2 + (if i.val / 4 = 1 then j.val / 2 % 2 else j.val % 2)) % 2 + 1) % 2 + 2 * ((i.val / 2 % 2 + (if i.val / 4 = 1 then j.val % 2 else j.val / 2 % 2)) % 2)
      · rw [if_pos hb, if_pos hb]; norm_num
      · rw [if_neg hb, if_neg hb]
        by_cases hc : k.val = (i.val % 2 + (if i.val / 4 = 1 then j.val / 2 % 2 else j.val % 2)) % 2 + 2 * (((i.val / 2 % 2 + (if i.val / 4 = 1 then j.val % 2 else j.val / 2 % 2)) % 2 + 1) % 2)
        · rw [if_pos hc, if_pos hc]; norm_num
        · rw [if_neg hc, if_neg hc]
          by_cases hd : k.val = ((i.val % 2 + (if i.val / 4 = 1 then j.val / 2 % 2 else j.val % 2)) % 2 + 1) % 2 + 2 * (((i.val / 2 % 2 + (if i.val / 4 = 1 then j.val % 2 else j.val / 2 % 2)) % 2 + 1) % 2)
          · rw [if_pos hd, if_pos hd]; norm_num
          · rw [if_neg hd, if_neg hd]; norm_num
  · rw [if_neg h1, if_neg h1]
    by_cases he : k.val = (i.val % 2 + (if i.val / 4 = 1 then j.val / 2 % 2 else j.val % 2)) % 2 + 2 * ((i.val / 2 % 2 + (if i.val / 4 = 1 then j.val % 2 else j.val / 2 % 2)) % 2) + 4 * ((i.val / 4 + j.val / 4) % 2)
    · rw [if_pos he, if_pos he]; norm_num
    · rw [if_neg he, if_neg he]; norm_num

private lemma h8Mul_apply_k (u v : H8) (k : Fin 8) : h8Mul u v k =
    match k.val with
    | 0 => u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + (1 / 2 : ℂ) * u 4 * v 4 + (1 / 2 : ℂ) * u 4 * v 5 + (1 / 2 : ℂ) * u 4 * v 6 - (1 / 2 : ℂ) * u 4 * v 7 + (1 / 2 : ℂ) * u 5 * v 4 - (1 / 2 : ℂ) * u 5 * v 5 + (1 / 2 : ℂ) * u 5 * v 6 + (1 / 2 : ℂ) * u 5 * v 7 + (1 / 2 : ℂ) * u 6 * v 4 + (1 / 2 : ℂ) * u 6 * v 5 - (1 / 2 : ℂ) * u 6 * v 6 + (1 / 2 : ℂ) * u 6 * v 7 - (1 / 2 : ℂ) * u 7 * v 4 + (1 / 2 : ℂ) * u 7 * v 5 + (1 / 2 : ℂ) * u 7 * v 6 + (1 / 2 : ℂ) * u 7 * v 7
    | 1 => u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 + (1 / 2 : ℂ) * u 4 * v 4 - (1 / 2 : ℂ) * u 4 * v 5 + (1 / 2 : ℂ) * u 4 * v 6 + (1 / 2 : ℂ) * u 4 * v 7 + (1 / 2 : ℂ) * u 5 * v 4 + (1 / 2 : ℂ) * u 5 * v 5 + (1 / 2 : ℂ) * u 5 * v 6 - (1 / 2 : ℂ) * u 5 * v 7 - (1 / 2 : ℂ) * u 6 * v 4 + (1 / 2 : ℂ) * u 6 * v 5 + (1 / 2 : ℂ) * u 6 * v 6 + (1 / 2 : ℂ) * u 6 * v 7 + (1 / 2 : ℂ) * u 7 * v 4 + (1 / 2 : ℂ) * u 7 * v 5 - (1 / 2 : ℂ) * u 7 * v 6 + (1 / 2 : ℂ) * u 7 * v 7
    | 2 => u 0 * v 2 + u 1 * v 3 + u 2 * v 0 + u 3 * v 1 + (1 / 2 : ℂ) * u 4 * v 4 + (1 / 2 : ℂ) * u 4 * v 5 - (1 / 2 : ℂ) * u 4 * v 6 + (1 / 2 : ℂ) * u 4 * v 7 - (1 / 2 : ℂ) * u 5 * v 4 + (1 / 2 : ℂ) * u 5 * v 5 + (1 / 2 : ℂ) * u 5 * v 6 + (1 / 2 : ℂ) * u 5 * v 7 + (1 / 2 : ℂ) * u 6 * v 4 + (1 / 2 : ℂ) * u 6 * v 5 + (1 / 2 : ℂ) * u 6 * v 6 - (1 / 2 : ℂ) * u 6 * v 7 + (1 / 2 : ℂ) * u 7 * v 4 - (1 / 2 : ℂ) * u 7 * v 5 + (1 / 2 : ℂ) * u 7 * v 6 + (1 / 2 : ℂ) * u 7 * v 7
    | 3 => u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0 - (1 / 2 : ℂ) * u 4 * v 4 + (1 / 2 : ℂ) * u 4 * v 5 + (1 / 2 : ℂ) * u 4 * v 6 + (1 / 2 : ℂ) * u 4 * v 7 + (1 / 2 : ℂ) * u 5 * v 4 + (1 / 2 : ℂ) * u 5 * v 5 - (1 / 2 : ℂ) * u 5 * v 6 + (1 / 2 : ℂ) * u 5 * v 7 + (1 / 2 : ℂ) * u 6 * v 4 - (1 / 2 : ℂ) * u 6 * v 5 + (1 / 2 : ℂ) * u 6 * v 6 + (1 / 2 : ℂ) * u 6 * v 7 + (1 / 2 : ℂ) * u 7 * v 4 + (1 / 2 : ℂ) * u 7 * v 5 + (1 / 2 : ℂ) * u 7 * v 6 - (1 / 2 : ℂ) * u 7 * v 7
    | 4 => u 0 * v 4 + u 1 * v 5 + u 2 * v 6 + u 3 * v 7 + u 4 * v 0 + u 5 * v 2 + u 6 * v 1 + u 7 * v 3
    | 5 => u 0 * v 5 + u 1 * v 4 + u 2 * v 7 + u 3 * v 6 + u 4 * v 2 + u 5 * v 0 + u 6 * v 3 + u 7 * v 1
    | 6 => u 0 * v 6 + u 1 * v 7 + u 2 * v 4 + u 3 * v 5 + u 4 * v 1 + u 5 * v 3 + u 6 * v 0 + u 7 * v 2
    | 7 => u 0 * v 7 + u 1 * v 6 + u 2 * v 5 + u 3 * v 4 + u 4 * v 3 + u 5 * v 1 + u 6 * v 2 + u 7 * v 0
    | _ => 0 := by
  have hpair : ∀ (a b : Fin 8) (c : ℂ), (∑ x : Fin 8, ∑ y : Fin 8, u x * v y * (if x = a ∧ y = b then c else 0) / 2) = u a * v b * c / 2 := by
    intro a b c; simp_rw [← Finset.sum_div]; simp [ite_and]
  have hmul_sum : ∀ (a b : Fin 8) (c : ℂ), (∑ x : Fin 8, ∑ y : Fin 8, u x * v y * ((if x = a ∧ y = b then (c : ℂ) else 0) / 2)) = u a * v b * c / 2 := by
    intro a b c; simp_rw [← mul_div_assoc]; exact hpair a b c
  fin_cases k
  · show h8Mul u v 0 = _; unfold h8Mul; simp_rw [bmul_eq_Z, bmulZ_k0]; simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_div, mul_add, Finset.sum_add_distrib, hmul_sum]; ring
  · show h8Mul u v 1 = _; unfold h8Mul; simp_rw [bmul_eq_Z, bmulZ_k1]; simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_div, mul_add, Finset.sum_add_distrib, hmul_sum]; ring
  · show h8Mul u v 2 = _; unfold h8Mul; simp_rw [bmul_eq_Z, bmulZ_k2]; simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_div, mul_add, Finset.sum_add_distrib, hmul_sum]; ring
  · show h8Mul u v 3 = _; unfold h8Mul; simp_rw [bmul_eq_Z, bmulZ_k3]; simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_div, mul_add, Finset.sum_add_distrib, hmul_sum]; ring
  · show h8Mul u v 4 = _; unfold h8Mul; simp_rw [bmul_eq_Z, bmulZ_k4]; simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_div, mul_add, Finset.sum_add_distrib, hmul_sum]; ring
  · show h8Mul u v 5 = _; unfold h8Mul; simp_rw [bmul_eq_Z, bmulZ_k5]; simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_div, mul_add, Finset.sum_add_distrib, hmul_sum]; ring
  · show h8Mul u v 6 = _; unfold h8Mul; simp_rw [bmul_eq_Z, bmulZ_k6]; simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_div, mul_add, Finset.sum_add_distrib, hmul_sum]; ring
  · show h8Mul u v 7 = _; unfold h8Mul; simp_rw [bmul_eq_Z, bmulZ_k7]; simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_div, mul_add, Finset.sum_add_distrib, hmul_sum]; ring

private lemma h8Mul_0 (u v : H8) : h8Mul u v 0 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + (1 / 2 : ℂ) * u 4 * v 4 + (1 / 2 : ℂ) * u 4 * v 5 + (1 / 2 : ℂ) * u 4 * v 6 - (1 / 2 : ℂ) * u 4 * v 7 + (1 / 2 : ℂ) * u 5 * v 4 - (1 / 2 : ℂ) * u 5 * v 5 + (1 / 2 : ℂ) * u 5 * v 6 + (1 / 2 : ℂ) * u 5 * v 7 + (1 / 2 : ℂ) * u 6 * v 4 + (1 / 2 : ℂ) * u 6 * v 5 - (1 / 2 : ℂ) * u 6 * v 6 + (1 / 2 : ℂ) * u 6 * v 7 - (1 / 2 : ℂ) * u 7 * v 4 + (1 / 2 : ℂ) * u 7 * v 5 + (1 / 2 : ℂ) * u 7 * v 6 + (1 / 2 : ℂ) * u 7 * v 7 := by
  rw [h8Mul_apply_k]; rfl
private lemma h8Mul_1 (u v : H8) : h8Mul u v 1 = u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 + (1 / 2 : ℂ) * u 4 * v 4 - (1 / 2 : ℂ) * u 4 * v 5 + (1 / 2 : ℂ) * u 4 * v 6 + (1 / 2 : ℂ) * u 4 * v 7 + (1 / 2 : ℂ) * u 5 * v 4 + (1 / 2 : ℂ) * u 5 * v 5 + (1 / 2 : ℂ) * u 5 * v 6 - (1 / 2 : ℂ) * u 5 * v 7 - (1 / 2 : ℂ) * u 6 * v 4 + (1 / 2 : ℂ) * u 6 * v 5 + (1 / 2 : ℂ) * u 6 * v 6 + (1 / 2 : ℂ) * u 6 * v 7 + (1 / 2 : ℂ) * u 7 * v 4 + (1 / 2 : ℂ) * u 7 * v 5 - (1 / 2 : ℂ) * u 7 * v 6 + (1 / 2 : ℂ) * u 7 * v 7 := by
  rw [h8Mul_apply_k]; rfl
private lemma h8Mul_2 (u v : H8) : h8Mul u v 2 = u 0 * v 2 + u 1 * v 3 + u 2 * v 0 + u 3 * v 1 + (1 / 2 : ℂ) * u 4 * v 4 + (1 / 2 : ℂ) * u 4 * v 5 - (1 / 2 : ℂ) * u 4 * v 6 + (1 / 2 : ℂ) * u 4 * v 7 - (1 / 2 : ℂ) * u 5 * v 4 + (1 / 2 : ℂ) * u 5 * v 5 + (1 / 2 : ℂ) * u 5 * v 6 + (1 / 2 : ℂ) * u 5 * v 7 + (1 / 2 : ℂ) * u 6 * v 4 + (1 / 2 : ℂ) * u 6 * v 5 + (1 / 2 : ℂ) * u 6 * v 6 - (1 / 2 : ℂ) * u 6 * v 7 + (1 / 2 : ℂ) * u 7 * v 4 - (1 / 2 : ℂ) * u 7 * v 5 + (1 / 2 : ℂ) * u 7 * v 6 + (1 / 2 : ℂ) * u 7 * v 7 := by
  rw [h8Mul_apply_k]; rfl
private lemma h8Mul_3 (u v : H8) : h8Mul u v 3 = u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0 - (1 / 2 : ℂ) * u 4 * v 4 + (1 / 2 : ℂ) * u 4 * v 5 + (1 / 2 : ℂ) * u 4 * v 6 + (1 / 2 : ℂ) * u 4 * v 7 + (1 / 2 : ℂ) * u 5 * v 4 + (1 / 2 : ℂ) * u 5 * v 5 - (1 / 2 : ℂ) * u 5 * v 6 + (1 / 2 : ℂ) * u 5 * v 7 + (1 / 2 : ℂ) * u 6 * v 4 - (1 / 2 : ℂ) * u 6 * v 5 + (1 / 2 : ℂ) * u 6 * v 6 + (1 / 2 : ℂ) * u 6 * v 7 + (1 / 2 : ℂ) * u 7 * v 4 + (1 / 2 : ℂ) * u 7 * v 5 + (1 / 2 : ℂ) * u 7 * v 6 - (1 / 2 : ℂ) * u 7 * v 7 := by
  rw [h8Mul_apply_k]; rfl
private lemma h8Mul_4 (u v : H8) : h8Mul u v 4 = u 0 * v 4 + u 1 * v 5 + u 2 * v 6 + u 3 * v 7 + u 4 * v 0 + u 5 * v 2 + u 6 * v 1 + u 7 * v 3 := by
  rw [h8Mul_apply_k]; rfl
private lemma h8Mul_5 (u v : H8) : h8Mul u v 5 = u 0 * v 5 + u 1 * v 4 + u 2 * v 7 + u 3 * v 6 + u 4 * v 2 + u 5 * v 0 + u 6 * v 3 + u 7 * v 1 := by
  rw [h8Mul_apply_k]; rfl
private lemma h8Mul_6 (u v : H8) : h8Mul u v 6 = u 0 * v 6 + u 1 * v 7 + u 2 * v 4 + u 3 * v 5 + u 4 * v 1 + u 5 * v 3 + u 6 * v 0 + u 7 * v 2 := by
  rw [h8Mul_apply_k]; rfl
private lemma h8Mul_7 (u v : H8) : h8Mul u v 7 = u 0 * v 7 + u 1 * v 6 + u 2 * v 5 + u 3 * v 4 + u 4 * v 3 + u 5 * v 1 + u 6 * v 2 + u 7 * v 0 := by
  rw [h8Mul_apply_k]; rfl

private lemma h8_assoc (u v w : H8) : h8Mul (h8Mul u v) w = h8Mul u (h8Mul v w) := by
  funext k; fin_cases k
  · change h8Mul (h8Mul u v) w 0 = h8Mul u (h8Mul v w) 0; simp only [h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring
  · change h8Mul (h8Mul u v) w 1 = h8Mul u (h8Mul v w) 1; simp only [h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring
  · change h8Mul (h8Mul u v) w 2 = h8Mul u (h8Mul v w) 2; simp only [h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring
  · change h8Mul (h8Mul u v) w 3 = h8Mul u (h8Mul v w) 3; simp only [h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring
  · change h8Mul (h8Mul u v) w 4 = h8Mul u (h8Mul v w) 4; simp only [h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring
  · change h8Mul (h8Mul u v) w 5 = h8Mul u (h8Mul v w) 5; simp only [h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring
  · change h8Mul (h8Mul u v) w 6 = h8Mul u (h8Mul v w) 6; simp only [h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring
  · change h8Mul (h8Mul u v) w 7 = h8Mul u (h8Mul v w) 7; simp only [h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring

private lemma h8_one_mul (u : H8) : h8Mul h8One u = u := by
  funext k; fin_cases k
  · change h8Mul h8One u 0 = u 0; simp only [h8Mul_0, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul h8One u 1 = u 1; simp only [h8Mul_1, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul h8One u 2 = u 2; simp only [h8Mul_2, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul h8One u 3 = u 3; simp only [h8Mul_3, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul h8One u 4 = u 4; simp only [h8Mul_4, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul h8One u 5 = u 5; simp only [h8Mul_5, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul h8One u 6 = u 6; simp only [h8Mul_6, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul h8One u 7 = u 7; simp only [h8Mul_7, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring

private lemma h8_mul_one (u : H8) : h8Mul u h8One = u := by
  funext k; fin_cases k
  · change h8Mul u h8One 0 = u 0; simp only [h8Mul_0, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul u h8One 1 = u 1; simp only [h8Mul_1, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul u h8One 2 = u 2; simp only [h8Mul_2, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul u h8One 3 = u 3; simp only [h8Mul_3, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul u h8One 4 = u 4; simp only [h8Mul_4, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul u h8One 5 = u 5; simp only [h8Mul_5, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul u h8One 6 = u 6; simp only [h8Mul_6, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring
  · change h8Mul u h8One 7 = u 7; simp only [h8Mul_7, h8One, e, ite_true, ite_false, Fin.reduceEq]; ring

private lemma h8_noncomm : h8Mul (e 4) (e 1) ≠ h8Mul (e 1) (e 4) := by
  intro h; have h5 := congrFun h 5; simp only [h8Mul_5, e, Fin.reduceEq, ite_true, ite_false] at h5; norm_num at h5

private lemma h8TMul_add_left (U₁ U₂ V : H8T) : h8TMul (U₁ + U₂) V = h8TMul U₁ V + h8TMul U₂ V := by
  funext p; unfold h8TMul; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma h8TMul_add_right (U V₁ V₂ : H8T) : h8TMul U (V₁ + V₂) = h8TMul U V₁ + h8TMul U V₂ := by
  funext p; unfold h8TMul; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma h8TMul_sub_left (U₁ U₂ V : H8T) : h8TMul (U₁ - U₂) V = h8TMul U₁ V - h8TMul U₂ V := by
  funext p; unfold h8TMul; simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma h8TMul_sub_right (U V₁ V₂ : H8T) : h8TMul U (V₁ - V₂) = h8TMul U V₁ - h8TMul U V₂ := by
  funext p; unfold h8TMul; simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma h8TMul_smul_left (c : ℂ) (U V : H8T) : h8TMul (c • U) V = c • h8TMul U V := by
  funext p; unfold h8TMul; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext i1; congr 1; ext j1; congr 1; ext i2; congr 1; ext j2; ring

private lemma h8TMul_smul_right (c : ℂ) (U V : H8T) : h8TMul U (c • V) = c • h8TMul U V := by
  funext p; unfold h8TMul; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext i1; congr 1; ext j1; congr 1; ext i2; congr 1; ext j2; ring

private lemma h8TMul_eT (i1 j1 i2 j2 : Fin 8) (p : Fin 8 × Fin 8) :
    h8TMul (eT i1 j1) (eT i2 j2) p = bmul i1 i2 p.1 * bmul j1 j2 p.2 := by
  unfold h8TMul eT
  have hsum : ∀ (a b : Fin 8) (f : Fin 8 → Fin 8 → ℂ),
      (∑ x : Fin 8, ∑ y : Fin 8, (if (x, y) = (a, b) then (1 : ℂ) else 0) * f x y) = f a b := by
    intro a b f; simp only [Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ a) h)]
    simp
  have h1 : ∀ x y : Fin 8,
      (∑ c : Fin 8, ∑ d : Fin 8, (if (c, d) = (i2, j2) then (1 : ℂ) else 0) * (bmul x c p.1 * bmul y d p.2)) =
      bmul x i2 p.1 * bmul y j2 p.2 := fun x y => hsum i2 j2 (fun c d => bmul x c p.1 * bmul y d p.2)
  trans (∑ x : Fin 8, ∑ y : Fin 8, (if (x, y) = (i1, j1) then (1 : ℂ) else 0) * (∑ c : Fin 8, ∑ d : Fin 8, (if (c, d) = (i2, j2) then (1 : ℂ) else 0) * (bmul x c p.1 * bmul y d p.2)))
  · congr 1; ext x; congr 1; ext y; simp only [Finset.mul_sum]; congr 1; ext c; congr 1; ext d; ring
  · simp_rw [h1]; exact hsum i1 j1 (fun x y => bmul x i2 p.1 * bmul y j2 p.2)

private lemma h8DeltaB_eq_Z (i a b : Fin 8) : h8DeltaB i (a, b) = (bDeltaZ i a b : ℂ) / 2 := by
  have h3 : h8TMul (eT 1 1) (eT 2 2) = eT 3 3 := by
    funext ⟨p1, p2⟩; rw [h8TMul_eT, bmul_eq_Z, bmul_eq_Z]
    have hZ : ∀ x y : Fin 8, bmulZ 1 2 x * bmulZ 1 2 y = if x = 3 ∧ y = 3 then 4 else 0 := by decide
    have hC : (bmulZ 1 2 p1 : ℂ) * (bmulZ 1 2 p2 : ℂ) = if p1 = 3 ∧ p2 = 3 then 4 else 0 := by
      have h := hZ p1 p2; split_ifs at h ⊢ <;> exact_mod_cast h
    rw [show (bmulZ 1 2 p1 : ℂ) / 2 * ((bmulZ 1 2 p2 : ℂ) / 2) = (bmulZ 1 2 p1 * bmulZ 1 2 p2) / 4 by ring, hC]
    unfold eT; simp only [Prod.mk.injEq]; split_ifs <;> norm_num
  have hJ : (fun p => (1 / 2 : ℂ) * (eT 0 0 p + eT 0 1 p + eT 2 0 p - eT 2 1 p)) = (1 / 2 : ℂ) • (eT 0 0 + eT 0 1 + eT 2 0 - eT 2 1) := by
    funext p; simp [Pi.smul_apply, smul_eq_mul]
  have hDz : h8TMul ((1 / 2 : ℂ) • (eT 0 0 + eT 0 1 + eT 2 0 - eT 2 1)) (eT 4 4) = (1 / 2 : ℂ) • (eT 4 4 + eT 4 5 + eT 6 4 - eT 6 5) := by
    rw [h8TMul_smul_left, h8TMul_sub_left, h8TMul_add_left, h8TMul_add_left]
    funext ⟨p1, p2⟩; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, h8TMul_eT, bmul_eq_Z]
    have hZ : ∀ x y : Fin 8, bmulZ 0 4 x * bmulZ 0 4 y + bmulZ 0 4 x * bmulZ 1 4 y + bmulZ 2 4 x * bmulZ 0 4 y - bmulZ 2 4 x * bmulZ 1 4 y =
        4 * ((if x = 4 ∧ y = 4 then 1 else 0) + (if x = 4 ∧ y = 5 then 1 else 0) + (if x = 6 ∧ y = 4 then 1 else 0) - (if x = 6 ∧ y = 5 then 1 else 0)) := by decide
    have hC : (bmulZ 0 4 p1 : ℂ) * bmulZ 0 4 p2 + bmulZ 0 4 p1 * bmulZ 1 4 p2 + bmulZ 2 4 p1 * bmulZ 0 4 p2 - bmulZ 2 4 p1 * bmulZ 1 4 p2 =
        4 * ((if p1 = 4 ∧ p2 = 4 then (1 : ℂ) else 0) + (if p1 = 4 ∧ p2 = 5 then 1 else 0) + (if p1 = 6 ∧ p2 = 4 then 1 else 0) - (if p1 = 6 ∧ p2 = 5 then 1 else 0)) := by
      have hc := congrArg (Int.cast (R := ℂ)) (hZ p1 p2); simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_ofNat] using hc
    unfold eT; simp only [Prod.mk.injEq]; linear_combination (1 / 8 : ℂ) * hC
  have hstep : ∀ (r t : Fin 8), (r = 1 ∧ t = 5) ∨ (r = 2 ∧ t = 6) ∨ (r = 3 ∧ t = 7) →
      ∀ p : Fin 8 × Fin 8, h8TMul (eT r r) ((1 / 2 : ℂ) • (eT 4 4 + eT 4 5 + eT 6 4 - eT 6 5)) p = (bDeltaZ t p.1 p.2 : ℂ) / 2 := by
    intro r t hrt ⟨p1, p2⟩
    rw [h8TMul_smul_right, h8TMul_sub_right, h8TMul_add_right, h8TMul_add_right]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, h8TMul_eT, bmul_eq_Z]
    have hZ : ∀ r' t' : Fin 8, (r' = 1 ∧ t' = 5) ∨ (r' = 2 ∧ t' = 6) ∨ (r' = 3 ∧ t' = 7) → ∀ x y : Fin 8,
        bmulZ r' 4 x * bmulZ r' 4 y + bmulZ r' 4 x * bmulZ r' 5 y + bmulZ r' 6 x * bmulZ r' 4 y - bmulZ r' 6 x * bmulZ r' 5 y =
        4 * bDeltaZ t' x y := by decide
    have hC : (bmulZ r 4 p1 : ℂ) * bmulZ r 4 p2 + bmulZ r 4 p1 * bmulZ r 5 p2 + bmulZ r 6 p1 * bmulZ r 4 p2 - bmulZ r 6 p1 * bmulZ r 5 p2 =
        4 * (bDeltaZ t p1 p2 : ℂ) := by exact_mod_cast hZ r t hrt p1 p2
    linear_combination (1 / 8 : ℂ) * hC
  have h02 : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 → ∀ x y : Fin 8, eT j j (x, y) = (bDeltaZ j x y : ℂ) / 2 := by
    intro j hj x y
    have hZ : ∀ j' : Fin 8, j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 → ∀ x' y' : Fin 8, (if x' = j' ∧ y' = j' then (2 : ℤ) else 0) = bDeltaZ j' x' y' := by decide
    have hC : (if x = j ∧ y = j then (2 : ℂ) else 0) = (bDeltaZ j x y : ℂ) := by
      have h := hZ j hj x y; split_ifs at h ⊢ <;> exact_mod_cast h
    unfold eT; simp only [Prod.mk.injEq]; rw [← hC]; split_ifs <;> norm_num
  have h4eq : ∀ x y : Fin 8, ((1 / 2 : ℂ) • (eT 4 4 + eT 4 5 + eT 6 4 - eT 6 5)) (x, y) = (bDeltaZ 4 x y : ℂ) / 2 := by
    intro x y
    have hZ : ∀ x' y' : Fin 8, (if x' = 4 ∧ y' = 4 then (1 : ℤ) else 0) + (if x' = 4 ∧ y' = 5 then 1 else 0) + (if x' = 6 ∧ y' = 4 then 1 else 0) - (if x' = 6 ∧ y' = 5 then 1 else 0) = bDeltaZ 4 x' y' := by decide
    have hC : (if x = 4 ∧ y = 4 then (1 : ℂ) else 0) + (if x = 4 ∧ y = 5 then 1 else 0) + (if x = 6 ∧ y = 4 then 1 else 0) - (if x = 6 ∧ y = 5 then 1 else 0) = (bDeltaZ 4 x y : ℂ) := by
      have h := hZ x y; have hc := congrArg (Int.cast (R := ℂ)) h; simpa only [Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero] using hc
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, eT, Prod.mk.injEq]; rw [← hC]; ring
  have hD_case : ∀ j : Fin 8, h8DeltaB j (a, b) = (bDeltaZ j a b : ℂ) / 2 → h8DeltaB j (a, b) = (bDeltaZ j a b : ℂ) / 2 := fun _ h => h
  have hD4 : h8DeltaB 4 (a, b) = (bDeltaZ 4 a b : ℂ) / 2 := by
    show h8TMul (fun p => (1 / 2 : ℂ) * (eT 0 0 p + eT 0 1 p + eT 2 0 p - eT 2 1 p)) (eT 4 4) (a, b) = _
    rw [hJ, hDz]; exact h4eq a b
  have hD5 : h8DeltaB 5 (a, b) = (bDeltaZ 5 a b : ℂ) / 2 := by
    show h8TMul (eT 1 1) (h8TMul (fun p => (1 / 2 : ℂ) * (eT 0 0 p + eT 0 1 p + eT 2 0 p - eT 2 1 p)) (eT 4 4)) (a, b) = _
    rw [hJ, hDz]; exact hstep 1 5 (Or.inl ⟨rfl, rfl⟩) (a, b)
  have hD6 : h8DeltaB 6 (a, b) = (bDeltaZ 6 a b : ℂ) / 2 := by
    show h8TMul (eT 2 2) (h8TMul (fun p => (1 / 2 : ℂ) * (eT 0 0 p + eT 0 1 p + eT 2 0 p - eT 2 1 p)) (eT 4 4)) (a, b) = _
    rw [hJ, hDz]; exact hstep 2 6 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (a, b)
  have hD7 : h8DeltaB 7 (a, b) = (bDeltaZ 7 a b : ℂ) / 2 := by
    show h8TMul (h8TMul (eT 1 1) (eT 2 2)) (h8TMul (fun p => (1 / 2 : ℂ) * (eT 0 0 p + eT 0 1 p + eT 2 0 p - eT 2 1 p)) (eT 4 4)) (a, b) = _
    rw [h3, hJ, hDz]; exact hstep 3 7 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (a, b)
  fin_cases i
  · exact h02 0 (Or.inl rfl) a b
  · exact h02 1 (Or.inr (Or.inl rfl)) a b
  · exact h02 2 (Or.inr (Or.inr (Or.inl rfl))) a b
  · change h8TMul (eT 1 1) (eT 2 2) (a, b) = (bDeltaZ 3 a b : ℂ) / 2; rw [h3]; exact h02 3 (Or.inr (Or.inr (Or.inr rfl))) a b
  · exact hD4
  · exact hD5
  · exact hD6
  · exact hD7

private lemma h8StarB_eq_Z (i k : Fin 8) : h8StarB i k = (bStarZ i k : ℂ) / 2 := by
  fin_cases i
  · show h8StarB 0 k = (bStarZ 0 k : ℂ) / 2; rw [bStarZ_0]; fin_cases k <;> (simp only [h8StarB, e, Int.cast_ite, Int.cast_zero, Int.cast_ofNat]; split_ifs <;> (try simp_all [Fin.ext_iff]) <;> try norm_num)
  · show h8StarB 1 k = (bStarZ 1 k : ℂ) / 2; rw [bStarZ_1]; fin_cases k <;> (simp only [h8StarB, e, Int.cast_ite, Int.cast_zero, Int.cast_ofNat]; split_ifs <;> (try simp_all [Fin.ext_iff]) <;> try norm_num)
  · show h8StarB 2 k = (bStarZ 2 k : ℂ) / 2; rw [bStarZ_2]; fin_cases k <;> (simp only [h8StarB, e, Int.cast_ite, Int.cast_zero, Int.cast_ofNat]; split_ifs <;> (try simp_all [Fin.ext_iff]) <;> try norm_num)
  · show h8StarB 3 k = (bStarZ 3 k : ℂ) / 2; rw [bStarZ_3]; fin_cases k <;> (simp only [h8StarB, e, Int.cast_ite, Int.cast_zero, Int.cast_ofNat]; split_ifs <;> (try simp_all [Fin.ext_iff]) <;> try norm_num)
  · show h8StarB 4 k = (bStarZ 4 k : ℂ) / 2; rw [bStarZ_4]; fin_cases k <;> (simp only [h8StarB, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]; split_ifs <;> (try simp_all [Fin.ext_iff]) <;> try norm_num)
  · show h8StarB 5 k = (bStarZ 5 k : ℂ) / 2; rw [bStarZ_5]; fin_cases k <;> (simp only [h8StarB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7, e, Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_zero]; norm_num)
  · show h8StarB 6 k = (bStarZ 6 k : ℂ) / 2; rw [bStarZ_6]; fin_cases k <;> (simp only [h8StarB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7, e, Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_zero]; norm_num)
  · show h8StarB 7 k = (bStarZ 7 k : ℂ) / 2; rw [bStarZ_7]; fin_cases k <;> (simp only [h8StarB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7, e, Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_zero]; norm_num)

private lemma h8Star_0 (u : H8) : h8Star u 0 = star (u 0) := by unfold h8Star; rw [Fin.sum_univ_eight]; simp_rw [h8StarB_eq_Z, bStarZ_0, bStarZ_1, bStarZ_2, bStarZ_3, bStarZ_4, bStarZ_5, bStarZ_6, bStarZ_7]; simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero]; ring
private lemma h8Star_1 (u : H8) : h8Star u 1 = star (u 1) := by unfold h8Star; rw [Fin.sum_univ_eight]; simp_rw [h8StarB_eq_Z, bStarZ_0, bStarZ_1, bStarZ_2, bStarZ_3, bStarZ_4, bStarZ_5, bStarZ_6, bStarZ_7]; simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero]; ring
private lemma h8Star_2 (u : H8) : h8Star u 2 = star (u 2) := by unfold h8Star; rw [Fin.sum_univ_eight]; simp_rw [h8StarB_eq_Z, bStarZ_0, bStarZ_1, bStarZ_2, bStarZ_3, bStarZ_4, bStarZ_5, bStarZ_6, bStarZ_7]; simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero]; ring
private lemma h8Star_3 (u : H8) : h8Star u 3 = star (u 3) := by unfold h8Star; rw [Fin.sum_univ_eight]; simp_rw [h8StarB_eq_Z, bStarZ_0, bStarZ_1, bStarZ_2, bStarZ_3, bStarZ_4, bStarZ_5, bStarZ_6, bStarZ_7]; simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_zero]; ring
private lemma h8Star_4 (u : H8) : h8Star u 4 = (1 / 2 : ℂ) * star (u 4) + (1 / 2 : ℂ) * star (u 5) + (1 / 2 : ℂ) * star (u 6) - (1 / 2 : ℂ) * star (u 7) := by unfold h8Star; rw [Fin.sum_univ_eight]; simp_rw [h8StarB_eq_Z, bStarZ_0, bStarZ_1, bStarZ_2, bStarZ_3, bStarZ_4, bStarZ_5, bStarZ_6, bStarZ_7]; simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
private lemma h8Star_5 (u : H8) : h8Star u 5 = (1 / 2 : ℂ) * star (u 4) - (1 / 2 : ℂ) * star (u 5) + (1 / 2 : ℂ) * star (u 6) + (1 / 2 : ℂ) * star (u 7) := by unfold h8Star; rw [Fin.sum_univ_eight]; simp_rw [h8StarB_eq_Z, bStarZ_0, bStarZ_1, bStarZ_2, bStarZ_3, bStarZ_4, bStarZ_5, bStarZ_6, bStarZ_7]; simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
private lemma h8Star_6 (u : H8) : h8Star u 6 = (1 / 2 : ℂ) * star (u 4) + (1 / 2 : ℂ) * star (u 5) - (1 / 2 : ℂ) * star (u 6) + (1 / 2 : ℂ) * star (u 7) := by unfold h8Star; rw [Fin.sum_univ_eight]; simp_rw [h8StarB_eq_Z, bStarZ_0, bStarZ_1, bStarZ_2, bStarZ_3, bStarZ_4, bStarZ_5, bStarZ_6, bStarZ_7]; simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
private lemma h8Star_7 (u : H8) : h8Star u 7 = -(1 / 2 : ℂ) * star (u 4) + (1 / 2 : ℂ) * star (u 5) + (1 / 2 : ℂ) * star (u 6) + (1 / 2 : ℂ) * star (u 7) := by unfold h8Star; rw [Fin.sum_univ_eight]; simp_rw [h8StarB_eq_Z, bStarZ_0, bStarZ_1, bStarZ_2, bStarZ_3, bStarZ_4, bStarZ_5, bStarZ_6, bStarZ_7]; simp only [Fin.reduceEq, ite_true, ite_false, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring

private lemma h8Delta_eq_sumZ (u : H8) (a b : Fin 8) :
    h8Delta u (a, b) = (∑ i : Fin 8, u i * (bDeltaZ i a b : ℂ)) / 2 := by
  unfold h8Delta; simp_rw [h8DeltaB_eq_Z]; rw [Finset.sum_div]; congr 1; ext i; ring

private lemma sum_bDeltaZ (f : Fin 8 → Fin 8 → ℤ) (i : Fin 8) :
    (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ i a b * f a b) =
    ((dSupp i).map fun t => t.2.2 * f t.1 t.2.1).sum := by
  have hp1 : ∀ (a b : Fin 8) (c : ℤ), (∑ x : Fin 8, ∑ y : Fin 8, (if x = a ∧ y = b then c else 0) * f x y) = c * f a b := by
    intro a b c; simp [ite_and]
  have hp2 : ∀ (a b : Fin 8), (∑ x : Fin 8, ∑ y : Fin 8, (if x = a ∧ y = b then (1 : ℤ) else 0) * f x y) = f a b := by
    intro a b; simp [ite_and]
  fin_cases i
  · show (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ 0 a b * f a b) = ((dSupp 0).map fun t => t.2.2 * f t.1 t.2.1).sum; simp_rw [bDeltaZ_0]; simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp1, hp2, dSupp, fv0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ 1 a b * f a b) = ((dSupp 1).map fun t => t.2.2 * f t.1 t.2.1).sum; simp_rw [bDeltaZ_1]; simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp1, hp2, dSupp, fv1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ 2 a b * f a b) = ((dSupp 2).map fun t => t.2.2 * f t.1 t.2.1).sum; simp_rw [bDeltaZ_2]; simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp1, hp2, dSupp, fv2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ 3 a b * f a b) = ((dSupp 3).map fun t => t.2.2 * f t.1 t.2.1).sum; simp_rw [bDeltaZ_3]; simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp1, hp2, dSupp, fv3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ 4 a b * f a b) = ((dSupp 4).map fun t => t.2.2 * f t.1 t.2.1).sum; simp_rw [bDeltaZ_4]; simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp1, hp2, dSupp, fv4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ 5 a b * f a b) = ((dSupp 5).map fun t => t.2.2 * f t.1 t.2.1).sum; simp_rw [bDeltaZ_5]; simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp1, hp2, dSupp, fv5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ 6 a b * f a b) = ((dSupp 6).map fun t => t.2.2 * f t.1 t.2.1).sum; simp_rw [bDeltaZ_6]; simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp1, hp2, dSupp, fv6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ 7 a b * f a b) = ((dSupp 7).map fun t => t.2.2 * f t.1 t.2.1).sum; simp_rw [bDeltaZ_7]; simp only [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hp1, hp2, dSupp, fv7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

private lemma sum_bStarZ (f : Fin 8 → ℤ) (i : Fin 8) :
    (∑ k : Fin 8, bStarZ i k * f k) = ((stSupp i).map fun t => t.2 * f t.1).sum := by
  fin_cases i
  · show (∑ k : Fin 8, bStarZ 0 k * f k) = ((stSupp 0).map fun t => t.2 * f t.1).sum; simp_rw [bStarZ_0]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, stSupp, fv0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ k : Fin 8, bStarZ 1 k * f k) = ((stSupp 1).map fun t => t.2 * f t.1).sum; simp_rw [bStarZ_1]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, stSupp, fv1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ k : Fin 8, bStarZ 2 k * f k) = ((stSupp 2).map fun t => t.2 * f t.1).sum; simp_rw [bStarZ_2]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, stSupp, fv2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ k : Fin 8, bStarZ 3 k * f k) = ((stSupp 3).map fun t => t.2 * f t.1).sum; simp_rw [bStarZ_3]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, stSupp, fv3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ k : Fin 8, bStarZ 4 k * f k) = ((stSupp 4).map fun t => t.2 * f t.1).sum; simp_rw [bStarZ_4]; simp only [add_mul, sub_mul, neg_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, ite_true, stSupp, fv4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ k : Fin 8, bStarZ 5 k * f k) = ((stSupp 5).map fun t => t.2 * f t.1).sum; simp_rw [bStarZ_5]; simp only [add_mul, sub_mul, neg_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, ite_true, stSupp, fv5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ k : Fin 8, bStarZ 6 k * f k) = ((stSupp 6).map fun t => t.2 * f t.1).sum; simp_rw [bStarZ_6]; simp only [add_mul, sub_mul, neg_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, ite_true, stSupp, fv6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · show (∑ k : Fin 8, bStarZ 7 k * f k) = ((stSupp 7).map fun t => t.2 * f t.1).sum; simp_rw [bStarZ_7]; simp only [add_mul, sub_mul, neg_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, ite_true, stSupp, fv7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

private lemma h8Delta_one : h8Delta h8One = eT 0 0 := by
  funext ⟨a, b⟩; rw [h8Delta_eq_sumZ, Fin.sum_univ_eight]; simp_rw [bDeltaZ_0, bDeltaZ_1, bDeltaZ_2, bDeltaZ_3, bDeltaZ_4, bDeltaZ_5, bDeltaZ_6, bDeltaZ_7]; fin_cases a <;> fin_cases b <;> (simp only [h8One, e, eT, Fin.reduceEq, ite_true, ite_false, and_self, and_false, false_and, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_ofNat]; norm_num)

private lemma dmulZ_0 (j p1 p2 : Fin 8) :
    ((dSupp 0).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum =
    4 * (∑ k : Fin 8, bmulZ 0 j k * bDeltaZ k p1 p2) := by
  fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;> decide
private lemma dmulZ_1 (j p1 p2 : Fin 8) :
    ((dSupp 1).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum =
    4 * (∑ k : Fin 8, bmulZ 1 j k * bDeltaZ k p1 p2) := by
  fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;> decide
private lemma dmulZ_2 (j p1 p2 : Fin 8) :
    ((dSupp 2).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum =
    4 * (∑ k : Fin 8, bmulZ 2 j k * bDeltaZ k p1 p2) := by
  fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;> decide
private lemma dmulZ_3 (j p1 p2 : Fin 8) :
    ((dSupp 3).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum =
    4 * (∑ k : Fin 8, bmulZ 3 j k * bDeltaZ k p1 p2) := by
  fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;> decide
private lemma dmulZ_4 (j p1 p2 : Fin 8) :
    ((dSupp 4).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum =
    4 * (∑ k : Fin 8, bmulZ 4 j k * bDeltaZ k p1 p2) := by
  fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;> decide
private lemma dmulZ_5 (j p1 p2 : Fin 8) :
    ((dSupp 5).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum =
    4 * (∑ k : Fin 8, bmulZ 5 j k * bDeltaZ k p1 p2) := by
  fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;> decide
private lemma dmulZ_6 (j p1 p2 : Fin 8) :
    ((dSupp 6).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum =
    4 * (∑ k : Fin 8, bmulZ 6 j k * bDeltaZ k p1 p2) := by
  fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;> decide
private lemma dmulZ_7 (j p1 p2 : Fin 8) :
    ((dSupp 7).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum =
    4 * (∑ k : Fin 8, bmulZ 7 j k * bDeltaZ k p1 p2) := by
  fin_cases j <;> fin_cases p1 <;> fin_cases p2 <;> decide

private lemma h8_delta_mul (u v : H8) : h8Delta (h8Mul u v) = h8TMul (h8Delta u) (h8Delta v) := by
  funext ⟨p1, p2⟩
  have hlin4 : ∀ F : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℂ,
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, F a b c d i j) =
      (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d i j) := by
    intro F
    calc (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, F a b c d i j)
        = ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ j, F a b c d i j := by
          conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d i j := by
          congr 1; ext i
          conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
  have hL : h8Delta (h8Mul u v) (p1, p2) =
      ∑ i : Fin 8, ∑ j : Fin 8, u i * v j * ((∑ k : Fin 8, (bmulZ i j k : ℂ) * (bDeltaZ k p1 p2 : ℂ)) / 4) := by
    unfold h8Delta h8Mul; simp_rw [h8DeltaB_eq_Z, bmul_eq_Z]
    calc (∑ k, (∑ i, ∑ j, u i * v j * ((bmulZ i j k : ℂ) / 2)) * ((bDeltaZ k p1 p2 : ℂ) / 2))
        = ∑ k, ∑ i, ∑ j, u i * v j * ((bmulZ i j k : ℂ) * (bDeltaZ k p1 p2 : ℂ) / 4) := by
          congr 1; ext k; simp only [Finset.sum_mul]; congr 1; ext i; congr 1; ext j; ring
      _ = ∑ i, ∑ j, ∑ k, u i * v j * ((bmulZ i j k : ℂ) * (bDeltaZ k p1 p2 : ℂ) / 4) := by
          rw [Finset.sum_comm]; congr 1; ext i; rw [Finset.sum_comm]
      _ = _ := by congr 1; ext i; congr 1; ext j; rw [Finset.sum_div, Finset.mul_sum]
  have hR : h8TMul (h8Delta u) (h8Delta v) (p1, p2) =
      ∑ i : Fin 8, ∑ j : Fin 8, u i * v j * ((∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8, (bDeltaZ i a b : ℂ) * (bDeltaZ j c d : ℂ) * (bmulZ a c p1 : ℂ) * (bmulZ b d p2 : ℂ)) / 16) := by
    unfold h8TMul; simp_rw [h8Delta_eq_sumZ, bmul_eq_Z]
    have h1 : ∀ a b c d : Fin 8,
        ((∑ i : Fin 8, u i * (bDeltaZ i a b : ℂ)) / 2) * ((∑ j : Fin 8, v j * (bDeltaZ j c d : ℂ)) / 2) * ((bmulZ a c p1 : ℂ) / 2) * ((bmulZ b d p2 : ℂ) / 2) =
        ∑ i : Fin 8, ∑ j : Fin 8, u i * v j * ((bDeltaZ i a b : ℂ) * (bDeltaZ j c d : ℂ) * (bmulZ a c p1 : ℂ) * (bmulZ b d p2 : ℂ) / 16) := by
      intro a b c d
      calc _ = ((∑ i, u i * (bDeltaZ i a b : ℂ)) * (∑ j, v j * (bDeltaZ j c d : ℂ))) * ((bmulZ a c p1 : ℂ) * (bmulZ b d p2 : ℂ) / 16) := by ring
        _ = (∑ i, ∑ j, u i * (bDeltaZ i a b : ℂ) * (v j * (bDeltaZ j c d : ℂ))) * ((bmulZ a c p1 : ℂ) * (bmulZ b d p2 : ℂ) / 16) := by
          rw [Finset.sum_mul]; congr 1; congr 1; ext i; rw [Finset.mul_sum]
        _ = _ := by simp only [Finset.sum_mul]; congr 1; ext i; congr 1; ext j; ring
    simp_rw [h1]; rw [hlin4]
    congr 1; ext i; congr 1; ext j; simp only [Finset.sum_div, Finset.mul_sum]
  rw [hL, hR]; congr 1; ext i; congr 1; ext j; congr 1
  have hZ : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8, bDeltaZ i a b * bDeltaZ j c d * bmulZ a c p1 * bmulZ b d p2) =
      4 * (∑ k : Fin 8, bmulZ i j k * bDeltaZ k p1 p2) := by
    have hfact : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8, bDeltaZ i a b * bDeltaZ j c d * bmulZ a c p1 * bmulZ b d p2) =
        ∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ i a b * (∑ c : Fin 8, ∑ d : Fin 8, bDeltaZ j c d * (bmulZ a c p1 * bmulZ b d p2)) := by
      congr 1; ext a; congr 1; ext b; simp only [Finset.mul_sum]; congr 1; ext c; congr 1; ext d; ring
    rw [hfact, sum_bDeltaZ]
    have hinner : ∀ a b : Fin 8, (∑ c : Fin 8, ∑ d : Fin 8, bDeltaZ j c d * (bmulZ a c p1 * bmulZ b d p2)) =
        ((dSupp j).map fun t2 => t2.2.2 * (bmulZ a t2.1 p1 * bmulZ b t2.2.1 p2)).sum := fun a b => sum_bDeltaZ _ j
    simp_rw [hinner]

    have hlist_mul : ∀ (c : ℤ) (xs : List ℤ), c * xs.sum = (xs.map (c * ·)).sum := by
      intro c xs; induction xs with | nil => simp | cons h t ih => simp [mul_add, ih]
    have hrew' : ((dSupp i).map fun t1 => t1.2.2 * ((dSupp j).map fun t2 => t2.2.2 * (bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2)).sum).sum =
        ((dSupp i).map fun t1 => ((dSupp j).map fun t2 => t1.2.2 * t2.2.2 * bmulZ t1.1 t2.1 p1 * bmulZ t1.2.1 t2.2.1 p2).sum).sum := by
      congr 1; apply List.map_congr_left; intro t1 _
      rw [hlist_mul, List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro t2 _; dsimp only [Function.comp_def]; ring
    rw [hrew']; fin_cases i
    · exact dmulZ_0 j p1 p2
    · exact dmulZ_1 j p1 p2
    · exact dmulZ_2 j p1 p2
    · exact dmulZ_3 j p1 p2
    · exact dmulZ_4 j p1 p2
    · exact dmulZ_5 j p1 p2
    · exact dmulZ_6 j p1 p2
    · exact dmulZ_7 j p1 p2
  have hC : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8, (bDeltaZ i a b : ℂ) * (bDeltaZ j c d : ℂ) * (bmulZ a c p1 : ℂ) * (bmulZ b d p2 : ℂ)) =
      4 * (∑ k : Fin 8, (bmulZ i j k : ℂ) * (bDeltaZ k p1 p2 : ℂ)) := by exact_mod_cast hZ
  rw [hC]; ring

private lemma coassZ_0 (x y d : Fin 8) :
    (∑ a : Fin 8, bDeltaZ 0 a d * bDeltaZ a x y) =
    (∑ b : Fin 8, bDeltaZ 0 x b * bDeltaZ b y d) := by
  have hL : (∑ a : Fin 8, bDeltaZ 0 a d * bDeltaZ a x y) = ((dSupp 0).map fun t => if t.2.1 = d then t.2.2 * bDeltaZ t.1 x y else 0).sum := by
    calc (∑ a : Fin 8, bDeltaZ 0 a d * bDeltaZ a x y)
        = ∑ a : Fin 8, ∑ c : Fin 8, bDeltaZ 0 a c * (if c = d then bDeltaZ a x y else 0) := by
          congr 1; ext a; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((dSupp 0).map fun t => t.2.2 * (if t.2.1 = d then bDeltaZ t.1 x y else 0)).sum := sum_bDeltaZ _ 0
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  have hR : (∑ b : Fin 8, bDeltaZ 0 x b * bDeltaZ b y d) = ((dSupp 0).map fun t => if t.1 = x then t.2.2 * bDeltaZ t.2.1 y d else 0).sum := by
    calc (∑ b : Fin 8, bDeltaZ 0 x b * bDeltaZ b y d)
        = ∑ c : Fin 8, ∑ b : Fin 8, bDeltaZ 0 c b * (if c = x then bDeltaZ b y d else 0) := by
          symm; rw [Finset.sum_eq_single x (fun c _ hc => by simp only [if_neg hc, mul_zero, Finset.sum_const_zero]) (fun hc => absurd (Finset.mem_univ x) hc)]; simp only [ite_true]
      _ = ((dSupp 0).map fun t => t.2.2 * (if t.1 = x then bDeltaZ t.2.1 y d else 0)).sum := sum_bDeltaZ _ 0
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  rw [hL, hR]; fin_cases x <;> fin_cases y <;> fin_cases d <;> decide
private lemma coassZ_1 (x y d : Fin 8) :
    (∑ a : Fin 8, bDeltaZ 1 a d * bDeltaZ a x y) =
    (∑ b : Fin 8, bDeltaZ 1 x b * bDeltaZ b y d) := by
  have hL : (∑ a : Fin 8, bDeltaZ 1 a d * bDeltaZ a x y) = ((dSupp 1).map fun t => if t.2.1 = d then t.2.2 * bDeltaZ t.1 x y else 0).sum := by
    calc (∑ a : Fin 8, bDeltaZ 1 a d * bDeltaZ a x y)
        = ∑ a : Fin 8, ∑ c : Fin 8, bDeltaZ 1 a c * (if c = d then bDeltaZ a x y else 0) := by
          congr 1; ext a; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((dSupp 1).map fun t => t.2.2 * (if t.2.1 = d then bDeltaZ t.1 x y else 0)).sum := sum_bDeltaZ _ 1
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  have hR : (∑ b : Fin 8, bDeltaZ 1 x b * bDeltaZ b y d) = ((dSupp 1).map fun t => if t.1 = x then t.2.2 * bDeltaZ t.2.1 y d else 0).sum := by
    calc (∑ b : Fin 8, bDeltaZ 1 x b * bDeltaZ b y d)
        = ∑ c : Fin 8, ∑ b : Fin 8, bDeltaZ 1 c b * (if c = x then bDeltaZ b y d else 0) := by
          symm; rw [Finset.sum_eq_single x (fun c _ hc => by simp only [if_neg hc, mul_zero, Finset.sum_const_zero]) (fun hc => absurd (Finset.mem_univ x) hc)]; simp only [ite_true]
      _ = ((dSupp 1).map fun t => t.2.2 * (if t.1 = x then bDeltaZ t.2.1 y d else 0)).sum := sum_bDeltaZ _ 1
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  rw [hL, hR]; fin_cases x <;> fin_cases y <;> fin_cases d <;> decide
private lemma coassZ_2 (x y d : Fin 8) :
    (∑ a : Fin 8, bDeltaZ 2 a d * bDeltaZ a x y) =
    (∑ b : Fin 8, bDeltaZ 2 x b * bDeltaZ b y d) := by
  have hL : (∑ a : Fin 8, bDeltaZ 2 a d * bDeltaZ a x y) = ((dSupp 2).map fun t => if t.2.1 = d then t.2.2 * bDeltaZ t.1 x y else 0).sum := by
    calc (∑ a : Fin 8, bDeltaZ 2 a d * bDeltaZ a x y)
        = ∑ a : Fin 8, ∑ c : Fin 8, bDeltaZ 2 a c * (if c = d then bDeltaZ a x y else 0) := by
          congr 1; ext a; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((dSupp 2).map fun t => t.2.2 * (if t.2.1 = d then bDeltaZ t.1 x y else 0)).sum := sum_bDeltaZ _ 2
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  have hR : (∑ b : Fin 8, bDeltaZ 2 x b * bDeltaZ b y d) = ((dSupp 2).map fun t => if t.1 = x then t.2.2 * bDeltaZ t.2.1 y d else 0).sum := by
    calc (∑ b : Fin 8, bDeltaZ 2 x b * bDeltaZ b y d)
        = ∑ c : Fin 8, ∑ b : Fin 8, bDeltaZ 2 c b * (if c = x then bDeltaZ b y d else 0) := by
          symm; rw [Finset.sum_eq_single x (fun c _ hc => by simp only [if_neg hc, mul_zero, Finset.sum_const_zero]) (fun hc => absurd (Finset.mem_univ x) hc)]; simp only [ite_true]
      _ = ((dSupp 2).map fun t => t.2.2 * (if t.1 = x then bDeltaZ t.2.1 y d else 0)).sum := sum_bDeltaZ _ 2
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  rw [hL, hR]; fin_cases x <;> fin_cases y <;> fin_cases d <;> decide
private lemma coassZ_3 (x y d : Fin 8) :
    (∑ a : Fin 8, bDeltaZ 3 a d * bDeltaZ a x y) =
    (∑ b : Fin 8, bDeltaZ 3 x b * bDeltaZ b y d) := by
  have hL : (∑ a : Fin 8, bDeltaZ 3 a d * bDeltaZ a x y) = ((dSupp 3).map fun t => if t.2.1 = d then t.2.2 * bDeltaZ t.1 x y else 0).sum := by
    calc (∑ a : Fin 8, bDeltaZ 3 a d * bDeltaZ a x y)
        = ∑ a : Fin 8, ∑ c : Fin 8, bDeltaZ 3 a c * (if c = d then bDeltaZ a x y else 0) := by
          congr 1; ext a; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((dSupp 3).map fun t => t.2.2 * (if t.2.1 = d then bDeltaZ t.1 x y else 0)).sum := sum_bDeltaZ _ 3
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  have hR : (∑ b : Fin 8, bDeltaZ 3 x b * bDeltaZ b y d) = ((dSupp 3).map fun t => if t.1 = x then t.2.2 * bDeltaZ t.2.1 y d else 0).sum := by
    calc (∑ b : Fin 8, bDeltaZ 3 x b * bDeltaZ b y d)
        = ∑ c : Fin 8, ∑ b : Fin 8, bDeltaZ 3 c b * (if c = x then bDeltaZ b y d else 0) := by
          symm; rw [Finset.sum_eq_single x (fun c _ hc => by simp only [if_neg hc, mul_zero, Finset.sum_const_zero]) (fun hc => absurd (Finset.mem_univ x) hc)]; simp only [ite_true]
      _ = ((dSupp 3).map fun t => t.2.2 * (if t.1 = x then bDeltaZ t.2.1 y d else 0)).sum := sum_bDeltaZ _ 3
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  rw [hL, hR]; fin_cases x <;> fin_cases y <;> fin_cases d <;> decide
private lemma coassZ_4 (x y d : Fin 8) :
    (∑ a : Fin 8, bDeltaZ 4 a d * bDeltaZ a x y) =
    (∑ b : Fin 8, bDeltaZ 4 x b * bDeltaZ b y d) := by
  have hL : (∑ a : Fin 8, bDeltaZ 4 a d * bDeltaZ a x y) = ((dSupp 4).map fun t => if t.2.1 = d then t.2.2 * bDeltaZ t.1 x y else 0).sum := by
    calc (∑ a : Fin 8, bDeltaZ 4 a d * bDeltaZ a x y)
        = ∑ a : Fin 8, ∑ c : Fin 8, bDeltaZ 4 a c * (if c = d then bDeltaZ a x y else 0) := by
          congr 1; ext a; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((dSupp 4).map fun t => t.2.2 * (if t.2.1 = d then bDeltaZ t.1 x y else 0)).sum := sum_bDeltaZ _ 4
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  have hR : (∑ b : Fin 8, bDeltaZ 4 x b * bDeltaZ b y d) = ((dSupp 4).map fun t => if t.1 = x then t.2.2 * bDeltaZ t.2.1 y d else 0).sum := by
    calc (∑ b : Fin 8, bDeltaZ 4 x b * bDeltaZ b y d)
        = ∑ c : Fin 8, ∑ b : Fin 8, bDeltaZ 4 c b * (if c = x then bDeltaZ b y d else 0) := by
          symm; rw [Finset.sum_eq_single x (fun c _ hc => by simp only [if_neg hc, mul_zero, Finset.sum_const_zero]) (fun hc => absurd (Finset.mem_univ x) hc)]; simp only [ite_true]
      _ = ((dSupp 4).map fun t => t.2.2 * (if t.1 = x then bDeltaZ t.2.1 y d else 0)).sum := sum_bDeltaZ _ 4
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  rw [hL, hR]; fin_cases x <;> fin_cases y <;> fin_cases d <;> decide
private lemma coassZ_5 (x y d : Fin 8) :
    (∑ a : Fin 8, bDeltaZ 5 a d * bDeltaZ a x y) =
    (∑ b : Fin 8, bDeltaZ 5 x b * bDeltaZ b y d) := by
  have hL : (∑ a : Fin 8, bDeltaZ 5 a d * bDeltaZ a x y) = ((dSupp 5).map fun t => if t.2.1 = d then t.2.2 * bDeltaZ t.1 x y else 0).sum := by
    calc (∑ a : Fin 8, bDeltaZ 5 a d * bDeltaZ a x y)
        = ∑ a : Fin 8, ∑ c : Fin 8, bDeltaZ 5 a c * (if c = d then bDeltaZ a x y else 0) := by
          congr 1; ext a; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((dSupp 5).map fun t => t.2.2 * (if t.2.1 = d then bDeltaZ t.1 x y else 0)).sum := sum_bDeltaZ _ 5
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  have hR : (∑ b : Fin 8, bDeltaZ 5 x b * bDeltaZ b y d) = ((dSupp 5).map fun t => if t.1 = x then t.2.2 * bDeltaZ t.2.1 y d else 0).sum := by
    calc (∑ b : Fin 8, bDeltaZ 5 x b * bDeltaZ b y d)
        = ∑ c : Fin 8, ∑ b : Fin 8, bDeltaZ 5 c b * (if c = x then bDeltaZ b y d else 0) := by
          symm; rw [Finset.sum_eq_single x (fun c _ hc => by simp only [if_neg hc, mul_zero, Finset.sum_const_zero]) (fun hc => absurd (Finset.mem_univ x) hc)]; simp only [ite_true]
      _ = ((dSupp 5).map fun t => t.2.2 * (if t.1 = x then bDeltaZ t.2.1 y d else 0)).sum := sum_bDeltaZ _ 5
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  rw [hL, hR]; fin_cases x <;> fin_cases y <;> fin_cases d <;> decide
private lemma coassZ_6 (x y d : Fin 8) :
    (∑ a : Fin 8, bDeltaZ 6 a d * bDeltaZ a x y) =
    (∑ b : Fin 8, bDeltaZ 6 x b * bDeltaZ b y d) := by
  have hL : (∑ a : Fin 8, bDeltaZ 6 a d * bDeltaZ a x y) = ((dSupp 6).map fun t => if t.2.1 = d then t.2.2 * bDeltaZ t.1 x y else 0).sum := by
    calc (∑ a : Fin 8, bDeltaZ 6 a d * bDeltaZ a x y)
        = ∑ a : Fin 8, ∑ c : Fin 8, bDeltaZ 6 a c * (if c = d then bDeltaZ a x y else 0) := by
          congr 1; ext a; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((dSupp 6).map fun t => t.2.2 * (if t.2.1 = d then bDeltaZ t.1 x y else 0)).sum := sum_bDeltaZ _ 6
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  have hR : (∑ b : Fin 8, bDeltaZ 6 x b * bDeltaZ b y d) = ((dSupp 6).map fun t => if t.1 = x then t.2.2 * bDeltaZ t.2.1 y d else 0).sum := by
    calc (∑ b : Fin 8, bDeltaZ 6 x b * bDeltaZ b y d)
        = ∑ c : Fin 8, ∑ b : Fin 8, bDeltaZ 6 c b * (if c = x then bDeltaZ b y d else 0) := by
          symm; rw [Finset.sum_eq_single x (fun c _ hc => by simp only [if_neg hc, mul_zero, Finset.sum_const_zero]) (fun hc => absurd (Finset.mem_univ x) hc)]; simp only [ite_true]
      _ = ((dSupp 6).map fun t => t.2.2 * (if t.1 = x then bDeltaZ t.2.1 y d else 0)).sum := sum_bDeltaZ _ 6
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  rw [hL, hR]; fin_cases x <;> fin_cases y <;> fin_cases d <;> decide
private lemma coassZ_7 (x y d : Fin 8) :
    (∑ a : Fin 8, bDeltaZ 7 a d * bDeltaZ a x y) =
    (∑ b : Fin 8, bDeltaZ 7 x b * bDeltaZ b y d) := by
  have hL : (∑ a : Fin 8, bDeltaZ 7 a d * bDeltaZ a x y) = ((dSupp 7).map fun t => if t.2.1 = d then t.2.2 * bDeltaZ t.1 x y else 0).sum := by
    calc (∑ a : Fin 8, bDeltaZ 7 a d * bDeltaZ a x y)
        = ∑ a : Fin 8, ∑ c : Fin 8, bDeltaZ 7 a c * (if c = d then bDeltaZ a x y else 0) := by
          congr 1; ext a; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ((dSupp 7).map fun t => t.2.2 * (if t.2.1 = d then bDeltaZ t.1 x y else 0)).sum := sum_bDeltaZ _ 7
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  have hR : (∑ b : Fin 8, bDeltaZ 7 x b * bDeltaZ b y d) = ((dSupp 7).map fun t => if t.1 = x then t.2.2 * bDeltaZ t.2.1 y d else 0).sum := by
    calc (∑ b : Fin 8, bDeltaZ 7 x b * bDeltaZ b y d)
        = ∑ c : Fin 8, ∑ b : Fin 8, bDeltaZ 7 c b * (if c = x then bDeltaZ b y d else 0) := by
          symm; rw [Finset.sum_eq_single x (fun c _ hc => by simp only [if_neg hc, mul_zero, Finset.sum_const_zero]) (fun hc => absurd (Finset.mem_univ x) hc)]; simp only [ite_true]
      _ = ((dSupp 7).map fun t => t.2.2 * (if t.1 = x then bDeltaZ t.2.1 y d else 0)).sum := sum_bDeltaZ _ 7
      _ = _ := by congr 1; apply List.map_congr_left; intro t _; split_ifs <;> ring
  rw [hL, hR]; fin_cases x <;> fin_cases y <;> fin_cases d <;> decide

private lemma h8_coassoc (u : H8) : h8DeltaL u = h8DeltaR u := by
  funext ⟨x, y, d⟩; unfold h8DeltaL h8DeltaR
  have hL : (∑ a : Fin 8, h8Delta u (a, d) * h8DeltaB a (x, y)) =
      ∑ i : Fin 8, u i * ((∑ a : Fin 8, (bDeltaZ i a d : ℂ) * (bDeltaZ a x y : ℂ)) / 4) := by
    simp_rw [h8Delta_eq_sumZ, h8DeltaB_eq_Z, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]; congr 1; ext i; simp only [Finset.sum_div, Finset.mul_sum]; congr 1; ext a; ring
  have hR : (∑ b : Fin 8, h8Delta u (x, b) * h8DeltaB b (y, d)) =
      ∑ i : Fin 8, u i * ((∑ b : Fin 8, (bDeltaZ i x b : ℂ) * (bDeltaZ b y d : ℂ)) / 4) := by
    simp_rw [h8Delta_eq_sumZ, h8DeltaB_eq_Z, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]; congr 1; ext i; simp only [Finset.sum_div, Finset.mul_sum]; congr 1; ext b; ring
  rw [hL, hR]; congr 1; ext i; congr 2
  have hZ : (∑ a : Fin 8, bDeltaZ i a d * bDeltaZ a x y) = ∑ b : Fin 8, bDeltaZ i x b * bDeltaZ b y d := by
    fin_cases i
    · exact coassZ_0 x y d
    · exact coassZ_1 x y d
    · exact coassZ_2 x y d
    · exact coassZ_3 x y d
    · exact coassZ_4 x y d
    · exact coassZ_5 x y d
    · exact coassZ_6 x y d
    · exact coassZ_7 x y d
  exact_mod_cast hZ

private lemma h8Eps_mul (u v : H8) : h8Eps (h8Mul u v) = h8Eps u * h8Eps v := by
  unfold h8Eps; simp only [Fin.sum_univ_eight, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring

private lemma h8Eps_one : h8Eps h8One = 1 := by
  norm_num [h8Eps, h8One, e, Fin.sum_univ_eight]

private lemma h8_counit (u : H8) :
    (fun k => ∑ a : Fin 8, h8Delta u (a, k) * h8Eps (e a)) = u ∧
    (fun k => ∑ a : Fin 8, h8Delta u (k, a) * h8Eps (e a)) = u := by
  have heps : ∀ a : Fin 8, h8Eps (e a) = 1 := fun a => by unfold h8Eps e; simp
  have hLZ : ∀ i k : Fin 8, (∑ a : Fin 8, bDeltaZ i a k) = if k = i then 2 else 0 := by decide
  have hRZ : ∀ i k : Fin 8, (∑ a : Fin 8, bDeltaZ i k a) = if k = i then 2 else 0 := by decide
  constructor
  · funext k; simp_rw [heps, mul_one, h8Delta_eq_sumZ, Finset.sum_div]; rw [Finset.sum_comm]
    have : ∀ i : Fin 8, (∑ a : Fin 8, u i * (bDeltaZ i a k : ℂ) / 2) = u i * (if k = i then 1 else 0) := fun i => by
      rw [← Finset.sum_div, ← Finset.mul_sum]; have h : (∑ a : Fin 8, (bDeltaZ i a k : ℂ)) = if k = i then 2 else 0 := by
        have h' := hLZ i k; split_ifs at h' ⊢ <;> exact_mod_cast h'
      rw [h]; split_ifs <;> ring
    simp_rw [this]; simp
  · funext k; simp_rw [heps, mul_one, h8Delta_eq_sumZ, Finset.sum_div]; rw [Finset.sum_comm]
    have : ∀ i : Fin 8, (∑ a : Fin 8, u i * (bDeltaZ i k a : ℂ) / 2) = u i * (if k = i then 1 else 0) := fun i => by
      rw [← Finset.sum_div, ← Finset.mul_sum]; have h : (∑ a : Fin 8, (bDeltaZ i k a : ℂ)) = if k = i then 2 else 0 := by
        have h' := hRZ i k; split_ifs at h' ⊢ <;> exact_mod_cast h'
      rw [h]; split_ifs <;> ring
    simp_rw [this]; simp

private lemma h8_noncocomm : h8Delta (e 4) ≠ h8DeltaOp (e 4) := by
  intro h; have h45 := congrFun h (4, 5)
  unfold h8DeltaOp at h45; simp_rw [h8Delta_eq_sumZ] at h45
  norm_num [Fin.sum_univ_eight, e, bDeltaZ, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7] at h45

private lemma h8S_mul (u v : H8) : h8S (h8Mul u v) = h8Mul (h8S v) (h8S u) := by
  funext k; fin_cases k
  · change h8S (h8Mul u v) 0 = h8Mul (h8S v) (h8S u) 0; simp only [h8S_0, h8S_1, h8S_2, h8S_3, h8S_4, h8S_5, h8S_6, h8S_7, h8Mul_0]; ring
  · change h8S (h8Mul u v) 1 = h8Mul (h8S v) (h8S u) 1; simp only [h8S_0, h8S_1, h8S_2, h8S_3, h8S_4, h8S_5, h8S_6, h8S_7, h8Mul_1]; ring
  · change h8S (h8Mul u v) 2 = h8Mul (h8S v) (h8S u) 2; simp only [h8S_0, h8S_1, h8S_2, h8S_3, h8S_4, h8S_5, h8S_6, h8S_7, h8Mul_2]; ring
  · change h8S (h8Mul u v) 3 = h8Mul (h8S v) (h8S u) 3; simp only [h8S_0, h8S_1, h8S_2, h8S_3, h8S_4, h8S_5, h8S_6, h8S_7, h8Mul_3]; ring
  · change h8S (h8Mul u v) 4 = h8Mul (h8S v) (h8S u) 4; simp only [h8S_0, h8S_1, h8S_2, h8S_3, h8S_4, h8S_5, h8S_6, h8S_7, h8Mul_4]; ring
  · change h8S (h8Mul u v) 5 = h8Mul (h8S v) (h8S u) 5; simp only [h8S_5, h8S_0, h8S_1, h8S_2, h8S_3, h8S_4, h8S_6, h8S_7, h8Mul_6, h8Mul_5]; ring
  · change h8S (h8Mul u v) 6 = h8Mul (h8S v) (h8S u) 6; simp only [h8S_5, h8S_0, h8S_1, h8S_2, h8S_3, h8S_4, h8S_6, h8S_7, h8Mul_6, h8Mul_5]; ring
  · change h8S (h8Mul u v) 7 = h8Mul (h8S v) (h8S u) 7; simp only [h8S_0, h8S_1, h8S_2, h8S_3, h8S_4, h8S_5, h8S_6, h8S_7, h8Mul_7]; ring

private lemma h8S_invol (u : H8) : h8S (h8S u) = u := by
  funext k; fin_cases k <;> rfl

private lemma h8_antipode (u : H8) :
    h8MulVec (fun p => ∑ a : Fin 8, h8Delta u (a, p.2) * h8S (e a) p.1) = h8Eps u • h8One ∧
    h8MulVec (fun p => ∑ b : Fin 8, h8Delta u (p.1, b) * h8S (e b) p.2) = h8Eps u • h8One := by
  have hS_e : ∀ a c : Fin 8, h8S (e a) c = if sIdx a = c then 1 else 0 := by
    intro a c
    have h1 : h8S (e a) c = e a (sIdx c) := by
      fin_cases c <;> simp only [h8S, sIdx] <;> rfl
    rw [h1]; unfold e
    have hs : ∀ x y : Fin 8, (sIdx y = x) ↔ (sIdx x = y) := by decide
    simp only [hs]
  have hL : ∀ i k : Fin 8, ((dSupp i).map fun t => t.2.2 * bmulZ (sIdx t.1) t.2.1 k).sum = if k = 0 then 4 else 0 := by decide
  have hR : ∀ i k : Fin 8, ((dSupp i).map fun t => t.2.2 * bmulZ t.1 (sIdx t.2.1) k).sum = if k = 0 then 4 else 0 := by decide
  constructor
  · funext k; unfold h8MulVec; simp_rw [h8Delta_eq_sumZ, hS_e, bmul_eq_Z, Finset.sum_div, Finset.sum_mul]
    have hsw : (∑ c : Fin 8, ∑ b : Fin 8, ∑ a : Fin 8, ∑ i : Fin 8, u i * (bDeltaZ i a b : ℂ) / 2 * (if sIdx a = c then (1 : ℂ) else 0) * ((bmulZ c b k : ℂ) / 2)) =
        ∑ i : Fin 8, u i * ((∑ a : Fin 8, ∑ b : Fin 8, (bDeltaZ i a b : ℂ) * (bmulZ (sIdx a) b k : ℂ)) / 4) := by
      conv_lhs => arg 2; ext c; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; congr 1; ext i
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; simp only [Finset.sum_div, Finset.mul_sum]
      congr 1; ext a; congr 1; ext b
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
    rw [hsw]
    have hC : ∀ i : Fin 8, (∑ a : Fin 8, ∑ b : Fin 8, (bDeltaZ i a b : ℂ) * (bmulZ (sIdx a) b k : ℂ)) = if k = 0 then 4 else 0 := fun i => by
      have h : (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ i a b * bmulZ (sIdx a) b k) = if k = 0 then 4 else 0 := by rw [sum_bDeltaZ]; exact hL i k
      split_ifs at h ⊢ <;> exact_mod_cast h
    simp_rw [hC]; simp [h8Eps, h8One, e, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  · funext k; unfold h8MulVec; simp_rw [h8Delta_eq_sumZ, hS_e, bmul_eq_Z, Finset.sum_div, Finset.sum_mul]
    have hsw : (∑ a : Fin 8, ∑ c : Fin 8, ∑ b : Fin 8, ∑ i : Fin 8, u i * (bDeltaZ i a b : ℂ) / 2 * (if sIdx b = c then (1 : ℂ) else 0) * ((bmulZ a c k : ℂ) / 2)) =
        ∑ i : Fin 8, u i * ((∑ a : Fin 8, ∑ b : Fin 8, (bDeltaZ i a b : ℂ) * (bmulZ a (sIdx b) k : ℂ)) / 4) := by
      conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; congr 1; ext i
      simp only [Finset.sum_div, Finset.mul_sum]; congr 1; ext a
      rw [Finset.sum_comm]; congr 1; ext b
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
    rw [hsw]
    have hC : ∀ i : Fin 8, (∑ a : Fin 8, ∑ b : Fin 8, (bDeltaZ i a b : ℂ) * (bmulZ a (sIdx b) k : ℂ)) = if k = 0 then 4 else 0 := fun i => by
      have h : (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ i a b * bmulZ a (sIdx b) k) = if k = 0 then 4 else 0 := by rw [sum_bDeltaZ]; exact hR i k
      split_ifs at h ⊢ <;> exact_mod_cast h
    simp_rw [hC]; simp [h8Eps, h8One, e, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma h8Star_mul (u v : H8) : h8Star (h8Mul u v) = h8Mul (h8Star v) (h8Star u) := by
  funext k; fin_cases k
  · change h8Star (h8Mul u v) 0 = h8Mul (h8Star v) (h8Star u) 0; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Mul_0, Complex.star_def]; simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring
  · change h8Star (h8Mul u v) 1 = h8Mul (h8Star v) (h8Star u) 1; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Mul_1, Complex.star_def]; simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring
  · change h8Star (h8Mul u v) 2 = h8Mul (h8Star v) (h8Star u) 2; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Mul_2, Complex.star_def]; simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring
  · change h8Star (h8Mul u v) 3 = h8Mul (h8Star v) (h8Star u) 3; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Mul_3, Complex.star_def]; simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring
  · change h8Star (h8Mul u v) 4 = h8Mul (h8Star v) (h8Star u) 4; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7, Complex.star_def]; simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring
  · change h8Star (h8Mul u v) 5 = h8Mul (h8Star v) (h8Star u) 5; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7, Complex.star_def]; simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring
  · change h8Star (h8Mul u v) 6 = h8Mul (h8Star v) (h8Star u) 6; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7, Complex.star_def]; simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring
  · change h8Star (h8Mul u v) 7 = h8Mul (h8Star v) (h8Star u) 7; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7, Complex.star_def]; simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]; ring

private lemma h8Star_invol (u : H8) : h8Star (h8Star u) = u := by
  funext k; fin_cases k
  · change h8Star (h8Star u) 0 = u 0; simp only [h8Star_0, star_star]
  · change h8Star (h8Star u) 1 = u 1; simp only [h8Star_1, star_star]
  · change h8Star (h8Star u) 2 = u 2; simp only [h8Star_2, star_star]
  · change h8Star (h8Star u) 3 = u 3; simp only [h8Star_3, star_star]
  · change h8Star (h8Star u) 4 = u 4; simp only [h8Star_4, h8Star_5, h8Star_6, h8Star_7, star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_star]; try ring
  · change h8Star (h8Star u) 5 = u 5; simp only [h8Star_4, h8Star_5, h8Star_6, h8Star_7, star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_star]; try ring
  · change h8Star (h8Star u) 6 = u 6; simp only [h8Star_4, h8Star_5, h8Star_6, h8Star_7, star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_star]; try ring
  · change h8Star (h8Star u) 7 = u 7; simp only [h8Star_4, h8Star_5, h8Star_6, h8Star_7, star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_star]; try ring

private lemma h8Eps_star (u : H8) : h8Eps (h8Star u) = star (h8Eps u) := by
  unfold h8Eps; simp only [Fin.sum_univ_eight, h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, map_add, star_add]; ring

private lemma h8S_star_S_star (u : H8) : h8S (h8Star (h8S (h8Star u))) = u := by
  funext k; fin_cases k
  · change h8S (h8Star (h8S (h8Star u))) 0 = u 0; simp only [h8S_0, h8Star_0, star_star]
  · change h8S (h8Star (h8S (h8Star u))) 1 = u 1; simp only [h8S_1, h8Star_1, star_star]
  · change h8S (h8Star (h8S (h8Star u))) 2 = u 2; simp only [h8S_2, h8Star_2, star_star]
  · change h8S (h8Star (h8S (h8Star u))) 3 = u 3; simp only [h8S_3, h8Star_3, star_star]
  · change h8S (h8Star (h8S (h8Star u))) 4 = u 4; simp only [h8S_4, h8S_5, h8S_6, h8S_7, h8Star_4, h8Star_5, h8Star_6, h8Star_7, star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_star]; try ring
  · change h8S (h8Star (h8S (h8Star u))) 5 = u 5; simp only [h8S_4, h8S_5, h8S_6, h8S_7, h8Star_4, h8Star_5, h8Star_6, h8Star_7, star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_star]; try ring
  · change h8S (h8Star (h8S (h8Star u))) 6 = u 6; simp only [h8S_4, h8S_5, h8S_6, h8S_7, h8Star_4, h8Star_5, h8Star_6, h8Star_7, star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_star]; try ring
  · change h8S (h8Star (h8S (h8Star u))) 7 = u 7; simp only [h8S_4, h8S_5, h8S_6, h8S_7, h8Star_4, h8Star_5, h8Star_6, h8Star_7, star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_star]; try ring

private lemma h8Delta_star (u : H8) : h8Delta (h8Star u) = h8TStar (h8Delta u) := by
  have hZ : ∀ i p1 p2 : Fin 8, 2 * ((stSupp i).map fun t => t.2 * bDeltaZ t.1 p1 p2).sum =
      ((dSupp i).map fun td => td.2.2 * bStarZ td.1 p1 * bStarZ td.2.1 p2).sum := by decide
  funext ⟨p1, p2⟩
  have hL : h8Delta (h8Star u) (p1, p2) =
      ∑ i : Fin 8, star (u i) * ((∑ k : Fin 8, (bStarZ i k : ℂ) * (bDeltaZ k p1 p2 : ℂ)) / 4) := by
    unfold h8Delta h8Star; simp_rw [h8StarB_eq_Z, h8DeltaB_eq_Z]
    calc (∑ k, (∑ i, star (u i) * ((bStarZ i k : ℂ) / 2)) * ((bDeltaZ k p1 p2 : ℂ) / 2))
        = ∑ k, ∑ i, star (u i) * ((bStarZ i k : ℂ) * (bDeltaZ k p1 p2 : ℂ) / 4) := by
          congr 1; ext k; rw [Finset.sum_mul]; congr 1; ext i; ring
      _ = ∑ i, ∑ k, star (u i) * ((bStarZ i k : ℂ) * (bDeltaZ k p1 p2 : ℂ) / 4) := Finset.sum_comm
      _ = _ := by congr 1; ext i; rw [Finset.sum_div, Finset.mul_sum]
  have hR : h8TStar (h8Delta u) (p1, p2) =
      ∑ i : Fin 8, star (u i) * ((∑ a : Fin 8, ∑ b : Fin 8, (bDeltaZ i a b : ℂ) * (bStarZ a p1 : ℂ) * (bStarZ b p2 : ℂ)) / 8) := by
    unfold h8TStar
    have hst : ∀ a b : Fin 8, star (h8Delta u (a, b)) = (∑ i : Fin 8, star (u i) * (bDeltaZ i a b : ℂ)) / 2 := by
      intro a b; rw [h8Delta_eq_sumZ]; simp only [star_div₀, star_sum, star_mul', star_ofNat, star_intCast]
    simp_rw [hst, h8StarB_eq_Z]
    calc (∑ a, ∑ b, (∑ i, star (u i) * (bDeltaZ i a b : ℂ)) / 2 * ((bStarZ a p1 : ℂ) / 2) * ((bStarZ b p2 : ℂ) / 2))
        = ∑ a, ∑ b, ∑ i, star (u i) * ((bDeltaZ i a b : ℂ) * (bStarZ a p1 : ℂ) * (bStarZ b p2 : ℂ) / 8) := by
          congr 1; ext a; congr 1; ext b; rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]; congr 1; ext i; ring
      _ = ∑ i, ∑ a, ∑ b, star (u i) * ((bDeltaZ i a b : ℂ) * (bStarZ a p1 : ℂ) * (bStarZ b p2 : ℂ) / 8) := by
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by congr 1; ext i; simp only [Finset.sum_div, Finset.mul_sum]
  rw [hL, hR]; congr 1; ext i; congr 1
  have hs1 : (∑ k : Fin 8, bStarZ i k * bDeltaZ k p1 p2) = ((stSupp i).map fun t => t.2 * bDeltaZ t.1 p1 p2).sum := sum_bStarZ _ i
  have hs2 : (∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ i a b * bStarZ a p1 * bStarZ b p2) = ((dSupp i).map fun td => td.2.2 * bStarZ td.1 p1 * bStarZ td.2.1 p2).sum := by
    simpa only [mul_assoc] using sum_bDeltaZ (fun a b => bStarZ a p1 * bStarZ b p2) i
  have hC : 2 * (∑ k : Fin 8, (bStarZ i k : ℂ) * (bDeltaZ k p1 p2 : ℂ)) = (∑ a : Fin 8, ∑ b : Fin 8, (bDeltaZ i a b : ℂ) * (bStarZ a p1 : ℂ) * (bStarZ b p2 : ℂ)) := by
    exact_mod_cast (by rw [hs1, hs2]; exact hZ i p1 p2)
  rw [← hC]; ring

private lemma h8_haar_inv (u : H8) :
    (fun k => ∑ a : Fin 8, h8Haar (e a) * h8Delta u (a, k)) = h8Haar u • h8One ∧
    (fun k => ∑ b : Fin 8, h8Haar (e b) * h8Delta u (k, b)) = h8Haar u • h8One := by
  have hL : ∀ i k : Fin 8, bDeltaZ i 0 k = if i = 0 ∧ k = 0 then 2 else 0 := by decide
  have hR : ∀ i k : Fin 8, bDeltaZ i k 0 = if i = 0 ∧ k = 0 then 2 else 0 := by decide
  constructor
  · funext k; have h0 : (∑ a : Fin 8, h8Haar (e a) * h8Delta u (a, k)) = h8Delta u (0, k) := by unfold h8Haar e; simp
    rw [h0, h8Delta_eq_sumZ]
    have hC : ∀ i : Fin 8, (bDeltaZ i 0 k : ℂ) = if i = 0 ∧ k = 0 then 2 else 0 := fun i => by
      have h := hL i k; split_ifs at h ⊢ <;> exact_mod_cast h
    simp_rw [hC]; unfold h8Haar h8One e; fin_cases k <;> simp [Fin.sum_univ_eight, Fin.reduceEq]
  · funext k; have h0 : (∑ b : Fin 8, h8Haar (e b) * h8Delta u (k, b)) = h8Delta u (k, 0) := by unfold h8Haar e; simp
    rw [h0, h8Delta_eq_sumZ]
    have hC : ∀ i : Fin 8, (bDeltaZ i k 0 : ℂ) = if i = 0 ∧ k = 0 then 2 else 0 := fun i => by
      have h := hR i k; split_ifs at h ⊢ <;> exact_mod_cast h
    simp_rw [hC]; unfold h8Haar h8One e; fin_cases k <;> simp [Fin.sum_univ_eight, Fin.reduceEq]

private lemma h8_haar_pos (u : H8) (hu : u ≠ 0) :
    0 < (h8Haar (h8Mul (h8Star u) u)).re ∧ (h8Haar (h8Mul (h8Star u) u)).im = 0 := by
  have hdiag : h8Haar (h8Mul (h8Star u) u) = ∑ i : Fin 8, star (u i) * u i := by
    unfold h8Haar; rw [h8Mul_0]; simp only [h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, Fin.sum_univ_eight]; ring
  have hsq : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
  have hreal : h8Haar (h8Mul (h8Star u) u) = ((∑ i : Fin 8, Complex.normSq (u i) : ℝ) : ℂ) := by
    rw [hdiag]; simp_rw [hsq]; push_cast; rfl
  rw [hreal, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 8, u j ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (u i)) ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩

private lemma h8_lam (u : H8) : h8Mul u h8Lam = h8Eps u • h8Lam ∧ h8Mul h8Lam u = h8Eps u • h8Lam := by
  constructor <;> (funext k; fin_cases k)
  · change h8Mul u h8Lam 0 = (h8Eps u • h8Lam) 0; simp only [h8Mul_0, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul u h8Lam 1 = (h8Eps u • h8Lam) 1; simp only [h8Mul_1, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul u h8Lam 2 = (h8Eps u • h8Lam) 2; simp only [h8Mul_2, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul u h8Lam 3 = (h8Eps u • h8Lam) 3; simp only [h8Mul_3, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul u h8Lam 4 = (h8Eps u • h8Lam) 4; simp only [h8Mul_4, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul u h8Lam 5 = (h8Eps u • h8Lam) 5; simp only [h8Mul_5, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul u h8Lam 6 = (h8Eps u • h8Lam) 6; simp only [h8Mul_6, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul u h8Lam 7 = (h8Eps u • h8Lam) 7; simp only [h8Mul_7, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul h8Lam u 0 = (h8Eps u • h8Lam) 0; simp only [h8Mul_0, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul h8Lam u 1 = (h8Eps u • h8Lam) 1; simp only [h8Mul_1, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul h8Lam u 2 = (h8Eps u • h8Lam) 2; simp only [h8Mul_2, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul h8Lam u 3 = (h8Eps u • h8Lam) 3; simp only [h8Mul_3, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul h8Lam u 4 = (h8Eps u • h8Lam) 4; simp only [h8Mul_4, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul h8Lam u 5 = (h8Eps u • h8Lam) 5; simp only [h8Mul_5, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul h8Lam u 6 = (h8Eps u • h8Lam) 6; simp only [h8Mul_6, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring
  · change h8Mul h8Lam u 7 = (h8Eps u • h8Lam) 7; simp only [h8Mul_7, h8Lam, h8Eps, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring

private lemma h8AW_props :
    Function.Bijective h8AW ∧ h8AW h8One = (fun _ => 1, 1) ∧
    (∀ u v : H8, h8AW (h8Mul u v) = (fun r => (h8AW u).1 r * (h8AW v).1 r, (h8AW u).2 * (h8AW v).2)) ∧
    (∀ u : H8, h8AW (h8Star u) = (fun r => star ((h8AW u).1 r), (h8AW u).2.conjTranspose)) := by
  let inv : (Fin 4 → ℂ) × Matrix (Fin 2) (Fin 2) ℂ → H8 := fun ⟨c, M⟩ =>
    let s0 := (c 0 + c 1) / 2; let s1 := M 0 0; let s2 := M 1 1; let s3 := (c 2 + c 3) / 2
    let t0 := (c 0 - c 1) / 2; let t1 := M 0 1; let t2 := M 1 0; let t3 := -Complex.I * (c 2 - c 3) / 2
    fun k => match k.val with
      | 0 => (s0 + s1 + s2 + s3) / 4
      | 1 => (s0 + s1 - s2 - s3) / 4
      | 2 => (s0 - s1 + s2 - s3) / 4
      | 3 => (s0 - s1 - s2 + s3) / 4
      | 4 => (t0 + t1 + t2 + t3) / 4
      | 5 => (t0 + t1 - t2 - t3) / 4
      | 6 => (t0 - t1 + t2 - t3) / 4
      | 7 => (t0 - t1 - t2 + t3) / 4
      | _ => 0
  have hbij : Function.Bijective h8AW := by
    rw [Function.bijective_iff_has_inverse]; refine ⟨inv, ?_, ?_⟩
    · intro u; funext k; fin_cases k
      · change inv (h8AW u) 0 = u 0; simp only [inv, h8AW, h8Chi, h8Rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, fv0]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change inv (h8AW u) 1 = u 1; simp only [inv, h8AW, h8Chi, h8Rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, fv1]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change inv (h8AW u) 2 = u 2; simp only [inv, h8AW, h8Chi, h8Rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, fv2]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change inv (h8AW u) 3 = u 3; simp only [inv, h8AW, h8Chi, h8Rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, fv3]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change inv (h8AW u) 4 = u 4; simp only [inv, h8AW, h8Chi, h8Rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, fv4]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change inv (h8AW u) 5 = u 5; simp only [inv, h8AW, h8Chi, h8Rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, fv5]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change inv (h8AW u) 6 = u 6; simp only [inv, h8AW, h8Chi, h8Rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, fv6]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change inv (h8AW u) 7 = u 7; simp only [inv, h8AW, h8Chi, h8Rho, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, fv7]; ring_nf; try simp only [Complex.I_sq]; try ring
    · rintro ⟨c, M⟩; apply Prod.ext
      · funext r; fin_cases r
        · change h8Chi 0 (inv (c, M)) = c 0; simp only [h8Chi, inv, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7]; ring_nf; try simp only [Complex.I_sq]; try ring
        · change h8Chi 1 (inv (c, M)) = c 1; simp only [h8Chi, inv, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7]; ring_nf; try simp only [Complex.I_sq]; try ring
        · change h8Chi 2 (inv (c, M)) = c 2; simp only [h8Chi, inv, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7]; ring_nf; try simp only [Complex.I_sq]; try ring
        · change h8Chi 3 (inv (c, M)) = c 3; simp only [h8Chi, inv, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7]; ring_nf; try simp only [Complex.I_sq]; try ring
      · ext a b; fin_cases a <;> fin_cases b <;>
          (simp only [h8AW, h8Rho, inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7]; try ring)
  refine ⟨hbij, ?_, ?_, ?_⟩
  · apply Prod.ext
    · funext r; fin_cases r <;> (simp only [h8AW, h8Chi, h8One, e, Fin.reduceEq, ite_true, ite_false]; norm_num)
    · ext a b; fin_cases a <;> fin_cases b <;> (simp only [h8AW, h8Rho, h8One, e, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, ite_true, ite_false]; norm_num)
  · intro u v; apply Prod.ext
    · funext r; fin_cases r
      · change h8Chi 0 (h8Mul u v) = h8Chi 0 u * h8Chi 0 v; simp only [h8Chi, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change h8Chi 1 (h8Mul u v) = h8Chi 1 u * h8Chi 1 v; simp only [h8Chi, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change h8Chi 2 (h8Mul u v) = h8Chi 2 u * h8Chi 2 v; simp only [h8Chi, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring_nf; try simp only [Complex.I_sq]; try ring
      · change h8Chi 3 (h8Mul u v) = h8Chi 3 u * h8Chi 3 v; simp only [h8Chi, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7]; ring_nf; try simp only [Complex.I_sq]; try ring
    · ext a b; fin_cases a <;> fin_cases b <;>
        (simp only [h8AW, h8Rho, h8Mul_0, h8Mul_1, h8Mul_2, h8Mul_3, h8Mul_4, h8Mul_5, h8Mul_6, h8Mul_7, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one]; ring)
  · intro u; apply Prod.ext
    · funext r; fin_cases r
      · change h8Chi 0 (h8Star u) = star (h8Chi 0 u); simp only [h8Chi, h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Chi, RCLike.star_def, map_add, map_sub, map_mul, map_neg, Complex.conj_I, star_add, star_sub, star_mul', star_neg, star_div₀, star_ofNat, star_one]; ring
      · change h8Chi 1 (h8Star u) = star (h8Chi 1 u); simp only [h8Chi, h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Chi, RCLike.star_def, map_add, map_sub, map_mul, map_neg, Complex.conj_I, star_add, star_sub, star_mul', star_neg, star_div₀, star_ofNat, star_one]; ring
      · change h8Chi 2 (h8Star u) = star (h8Chi 2 u); simp only [h8Chi, h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Chi, RCLike.star_def, map_add, map_sub, map_mul, map_neg, Complex.conj_I, star_add, star_sub, star_mul', star_neg, star_div₀, star_ofNat, star_one]; ring
      · change h8Chi 3 (h8Star u) = star (h8Chi 3 u); simp only [h8Chi, h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, h8Chi, RCLike.star_def, map_add, map_sub, map_mul, map_neg, Complex.conj_I, star_add, star_sub, star_mul', star_neg, star_div₀, star_ofNat, star_one]; ring
    · ext a b; fin_cases a <;> fin_cases b <;>
        (simp only [h8AW, h8Rho, h8Star_0, h8Star_1, h8Star_2, h8Star_3, h8Star_4, h8Star_5, h8Star_6, h8Star_7, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, map_add, map_sub, RCLike.star_def, star_add, star_sub, star_mul', star_neg, star_div₀, star_ofNat, star_one]; try ring)

private lemma h8_fusion (a b : Fin 5) (u : H8) :
    h8TensorTr a b u = ∑ d : Fin 5, kleinMul a b d * h8IrrepTr d u := by
  let gRe : Fin 5 → Fin 8 → ℤ := fun x i =>
    match x.val, i.val with
    | 0, _ => 1
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 => 1 | 1, _ => -1
    | 2, 0 | 2, 3 => 1 | 2, 1 | 2, 2 => -1 | 2, _ => 0
    | 3, 0 | 3, 3 => 1 | 3, 1 | 3, 2 => -1 | 3, _ => 0
    | 4, 0 => 2 | 4, 3 => -2 | 4, _ => 0
    | _, _ => 0
  let gIm : Fin 5 → Fin 8 → ℤ := fun x i =>
    match x.val, i.val with
    | 2, 4 | 2, 7 => 1 | 2, 5 | 2, 6 => -1
    | 3, 5 | 3, 6 => 1 | 3, 4 | 3, 7 => -1
    | _, _ => 0
  let kZ : Fin 5 → Fin 5 → Fin 5 → ℤ := fun x y d =>
    if x.val < 4 ∧ y.val < 4 then
      let c := match x.val, y.val with
        | 0, z => z | z, 0 => z | 1, 1 => 0 | 2, 2 => 0 | 3, 3 => 0
        | 1, 2 => 3 | 2, 1 => 3 | 1, 3 => 2 | 3, 1 => 2 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0
      if d.val = c then 1 else 0
    else if x.val = 4 ∧ y.val = 4 then (if d.val < 4 then 1 else 0)
    else (if d.val = 4 then 1 else 0)
  have hI : ∀ x : Fin 5, ∀ i : Fin 8, h8IrrepTr x (e i) = (gRe x i : ℂ) + (gIm x i : ℂ) * Complex.I := by
    intro x i; fin_cases x <;> fin_cases i <;> (dsimp only [h8IrrepTr, h8Chi, h8RhoTr, h8Rho, gRe, gIm]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.val_mk, Fin.ext_iff, e, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7, Fin.reduceEq, ite_true, ite_false, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]; norm_num)
  have hI_lin : ∀ x : Fin 5, h8IrrepTr x u = ∑ i : Fin 8, u i * ((gRe x i : ℂ) + (gIm x i : ℂ) * Complex.I) := by
    intro x; fin_cases x <;> (dsimp only [h8IrrepTr, h8Chi, h8RhoTr, h8Rho, gRe, gIm]; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.val_mk, Fin.sum_univ_eight, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7]; push_cast; ring)
  have hZRe : ∀ x y : Fin 5, ∀ i : Fin 8, ((dSupp i).map fun t => t.2.2 * (gRe x t.1 * gRe y t.2.1 - gIm x t.1 * gIm y t.2.1)).sum = 2 * ∑ d : Fin 5, kZ x y d * gRe d i := by decide
  have hZIm : ∀ x y : Fin 5, ∀ i : Fin 8, ((dSupp i).map fun t => t.2.2 * (gRe x t.1 * gIm y t.2.1 + gIm x t.1 * gRe y t.2.1)).sum = 2 * ∑ d : Fin 5, kZ x y d * gIm d i := by decide
  have hL : h8TensorTr a b u = ∑ i : Fin 8, u i * ((∑ p : Fin 8, ∑ q : Fin 8, (bDeltaZ i p q : ℂ) * h8IrrepTr a (e p) * h8IrrepTr b (e q)) / 2) := by
    unfold h8TensorTr; simp_rw [h8Delta_eq_sumZ]
    calc (∑ p, ∑ q, (∑ i, u i * (bDeltaZ i p q : ℂ)) / 2 * h8IrrepTr a (e p) * h8IrrepTr b (e q))
        = ∑ p, ∑ q, ∑ i, u i * ((bDeltaZ i p q : ℂ) * h8IrrepTr a (e p) * h8IrrepTr b (e q) / 2) := by
          congr 1; ext p; congr 1; ext q; rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]; congr 1; ext i; ring
      _ = ∑ i, ∑ p, ∑ q, u i * ((bDeltaZ i p q : ℂ) * h8IrrepTr a (e p) * h8IrrepTr b (e q) / 2) := by
          conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by congr 1; ext i; simp only [Finset.sum_div, Finset.mul_sum]
  have hR : (∑ d : Fin 5, kleinMul a b d * h8IrrepTr d u) = ∑ i : Fin 8, u i * (∑ d : Fin 5, (kZ a b d : ℂ) * ((gRe d i : ℂ) + (gIm d i : ℂ) * Complex.I)) := by
    simp_rw [hI_lin, Finset.mul_sum]; rw [Finset.sum_comm]; congr 1; ext i; congr 1; ext d
    have hk : kleinMul a b d = (kZ a b d : ℂ) := by
      dsimp only [kleinMul, kZ]
      by_cases h1 : a.val < 4 ∧ b.val < 4
      · simp only [if_pos h1, Int.cast_ite, Int.cast_one, Int.cast_zero]; rfl
      · simp only [if_neg h1]
        by_cases h2 : a.val = 4 ∧ b.val = 4
        · simp only [if_pos h2, Int.cast_ite, Int.cast_one, Int.cast_zero]
        · simp only [if_neg h2, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [hk]; ring
  rw [hL, hR]; congr 1; ext i; congr 1
  have hprod : (∑ p : Fin 8, ∑ q : Fin 8, (bDeltaZ i p q : ℂ) * h8IrrepTr a (e p) * h8IrrepTr b (e q)) =
      ((∑ p : Fin 8, ∑ q : Fin 8, bDeltaZ i p q * (gRe a p * gRe b q - gIm a p * gIm b q) : ℤ) : ℂ) +
      ((∑ p : Fin 8, ∑ q : Fin 8, bDeltaZ i p q * (gRe a p * gIm b q + gIm a p * gRe b q) : ℤ) : ℂ) * Complex.I := by
    push_cast; simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hI a p, hI b q]; ring_nf; try simp only [Complex.I_sq]; try ring
  rw [hprod, sum_bDeltaZ, sum_bDeltaZ, hZRe a b i, hZIm a b i]
  push_cast; simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]; rw [Finset.sum_div]
  congr 1; ext d; ring

private lemma d4_fusion (a b : Fin 5) (g : DihedralGroup 4) :
    d4IrrepTr a g * d4IrrepTr b g = ∑ d : Fin 5, kleinMul a b d * d4IrrepTr d g := by
  have z0 : (0 : ZMod 4).val = 0 := rfl; have z1 : (1 : ZMod 4).val = 1 := rfl
  have z2 : (2 : ZMod 4).val = 2 := rfl; have z3 : (3 : ZMod 4).val = 3 := rfl
  have hz : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  fin_cases a <;> fin_cases b <;> cases g with
  | r i => rcases hz i with rfl | rfl | rfl | rfl <;> (simp only [d4IrrepTr, d4Chi, d4RhoTr, kleinMul, Fin.sum_univ_five, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, z0, z1, z2, z3]; simp; try norm_num)
  | sr i => rcases hz i with rfl | rfl | rfl | rfl <;> (simp only [d4IrrepTr, d4Chi, d4RhoTr, kleinMul, Fin.sum_univ_five, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, z0, z1, z2, z3]; simp; try norm_num)

private lemma q8_fusion (a b : Fin 5) (g : QuaternionGroup 2) :
    q8IrrepTr a g * q8IrrepTr b g = ∑ d : Fin 5, kleinMul a b d * q8IrrepTr d g := by
  have z0 : (0 : ZMod 4).val = 0 := rfl; have z1 : (1 : ZMod 4).val = 1 := rfl
  have z2 : (2 : ZMod 4).val = 2 := rfl; have z3 : (3 : ZMod 4).val = 3 := rfl
  have hz : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  fin_cases a <;> fin_cases b <;> cases g with
  | a i => rcases hz i with rfl | rfl | rfl | rfl <;> (simp only [q8IrrepTr, q8Chi, q8RhoTr, kleinMul, Fin.sum_univ_five, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, z0, z1, z2, z3]; simp; try norm_num)
  | xa i => rcases hz i with rfl | rfl | rfl | rfl <;> (simp only [q8IrrepTr, q8Chi, q8RhoTr, kleinMul, Fin.sum_univ_five, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, z0, z1, z2, z3]; simp; try norm_num)

private lemma fs_indicators :
    h8RhoTr (h8MulVec (h8Delta h8Lam)) = 1 ∧
    (∑ g : DihedralGroup 4, d4RhoTr (g * g)) / 8 = 1 ∧
    (∑ g : QuaternionGroup 2, q8RhoTr (g * g)) / 8 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · have hZ : ∀ k : Fin 8, (∑ a : Fin 8, ∑ b : Fin 8, (∑ i : Fin 8, bDeltaZ i a b) * bmulZ a b k) = match k.val with | 0 => 24 | 3 => 8 | _ => 0 := by
      intro k; have : (∑ a : Fin 8, ∑ b : Fin 8, (∑ i : Fin 8, bDeltaZ i a b) * bmulZ a b k) = ∑ i : Fin 8, ((dSupp i).map fun t => t.2.2 * bmulZ t.1 t.2.1 k).sum := by
        trans (∑ i : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ i a b * bmulZ a b k)
        · simp_rw [Finset.sum_mul]; calc (∑ a : Fin 8, ∑ b : Fin 8, ∑ i : Fin 8, bDeltaZ i a b * bmulZ a b k) = ∑ a : Fin 8, ∑ i : Fin 8, ∑ b : Fin 8, bDeltaZ i a b * bmulZ a b k := by congr 1; ext a; exact Finset.sum_comm
            _ = ∑ i : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, bDeltaZ i a b * bmulZ a b k := Finset.sum_comm
        · congr 1; ext i; exact sum_bDeltaZ _ i
      rw [this]; fin_cases k <;> decide
    have hvec : ∀ k : Fin 8, h8MulVec (h8Delta h8Lam) k = match k.val with | 0 => (3 / 4 : ℂ) | 3 => (1 / 4 : ℂ) | _ => 0 := by
      intro k; unfold h8MulVec; simp_rw [h8Delta_eq_sumZ, h8Lam, bmul_eq_Z, ← Finset.mul_sum]
      have : (∑ a : Fin 8, ∑ b : Fin 8, (1 / 8 : ℂ) * (∑ i : Fin 8, (bDeltaZ i a b : ℂ)) / 2 * ((bmulZ a b k : ℂ) / 2)) =
          (∑ a : Fin 8, ∑ b : Fin 8, (∑ i : Fin 8, (bDeltaZ i a b : ℂ)) * (bmulZ a b k : ℂ)) / 32 := by
        simp only [Finset.sum_div]; congr 1; ext a; congr 1; ext b; ring
      rw [this]; have hC : (∑ a : Fin 8, ∑ b : Fin 8, (∑ i : Fin 8, (bDeltaZ i a b : ℂ)) * (bmulZ a b k : ℂ)) = match k.val with | 0 => 24 | 3 => 8 | _ => 0 := by
        have h := hZ k; fin_cases k <;> simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_zero] using congrArg (Int.cast (R := ℂ)) h
      rw [hC]; fin_cases k <;> norm_num
    norm_num [h8RhoTr, h8Rho, Matrix.trace, Fin.sum_univ_two, hvec, fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7]
  · have hsum : (∑ g : DihedralGroup 4, d4RhoTr (g * g)) = 8 := by
      have hd : (Finset.univ : Finset (DihedralGroup 4)) = {.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3} := by decide
      have hv : ∀ g : DihedralGroup 4, d4RhoTr (g * g) =
          match g with | .r 0 => 2 | .r 1 => -2 | .r 2 => 2 | .r 3 => -2 | .sr _ => 2 := by
        intro g; cases g with
        | r i => have hz : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
                 rcases hz i with rfl | rfl | rfl | rfl
                 · rw [DihedralGroup.r_mul_r, show (0 : ZMod 4) + 0 = 0 by decide]; simp [d4RhoTr]
                 · rw [DihedralGroup.r_mul_r, show (1 : ZMod 4) + 1 = 2 by decide]; simp [d4RhoTr, show (2 : ZMod 4).val = 2 from rfl]
                 · rw [DihedralGroup.r_mul_r, show (2 : ZMod 4) + 2 = 0 by decide]; simp [d4RhoTr]
                 · rw [DihedralGroup.r_mul_r, show (3 : ZMod 4) + 3 = 2 by decide]; simp [d4RhoTr, show (2 : ZMod 4).val = 2 from rfl]
        | sr i => rw [DihedralGroup.sr_mul_sr, sub_self]; simp [d4RhoTr]
      simp_rw [hv]; rw [hd]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; norm_num
    rw [hsum]; norm_num
  · have hsum : (∑ g : QuaternionGroup 2, q8RhoTr (g * g)) = -8 := by
      have hq : (Finset.univ : Finset (QuaternionGroup 2)) = {.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3} := by decide
      have hv : ∀ g : QuaternionGroup 2, q8RhoTr (g * g) =
          match g with | .a 0 => 2 | .a 1 => -2 | .a 2 => 2 | .a 3 => -2 | .xa _ => -2 := by
        intro g; cases g with
        | a i => have hz : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
                 rcases hz i with rfl | rfl | rfl | rfl
                 · rw [QuaternionGroup.a_mul_a, show (0 : ZMod 4) + 0 = 0 by decide]; simp [q8RhoTr]
                 · rw [QuaternionGroup.a_mul_a, show (1 : ZMod 4) + 1 = 2 by decide]; simp [q8RhoTr, show (2 : ZMod 4).val = 2 from rfl]
                 · rw [QuaternionGroup.a_mul_a, show (2 : ZMod 4) + 2 = 0 by decide]; simp [q8RhoTr]
                 · rw [QuaternionGroup.a_mul_a, show (3 : ZMod 4) + 3 = 2 by decide]; simp [q8RhoTr, show (2 : ZMod 4).val = 2 from rfl]
        | xa i => rw [QuaternionGroup.xa_mul_xa]; simp [q8RhoTr, show (2 : ZMod 4).val = 2 from rfl]
      simp_rw [hv]; rw [hq]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; norm_num
    rw [hsum]; norm_num

end OMAMo474984Proof

theorem OMA.solution : type_of% @OMA.S_mo_474984.main :=
  ⟨OMAMo474984Proof.h8_assoc,
   fun u => ⟨OMAMo474984Proof.h8_one_mul u, OMAMo474984Proof.h8_mul_one u⟩,
   OMAMo474984Proof.h8_noncomm,
   OMAMo474984Proof.h8_delta_mul,
   OMAMo474984Proof.h8Delta_one,
   OMAMo474984Proof.h8_coassoc,
   OMAMo474984Proof.h8Eps_mul,
   OMAMo474984Proof.h8Eps_one,
   OMAMo474984Proof.h8_counit,
   OMAMo474984Proof.h8_noncocomm,
   OMAMo474984Proof.h8S_mul,
   OMAMo474984Proof.h8S_invol,
   OMAMo474984Proof.h8_antipode,
   OMAMo474984Proof.h8Star_mul,
   OMAMo474984Proof.h8Star_invol,
   OMAMo474984Proof.h8Delta_star,
   OMAMo474984Proof.h8Eps_star,
   OMAMo474984Proof.h8S_star_S_star,
   OMAMo474984Proof.h8_haar_inv,
   OMAMo474984Proof.h8_haar_pos,
   OMAMo474984Proof.h8_lam,
   OMAMo474984Proof.h8AW_props,
   OMAMo474984Proof.h8_fusion,
   OMAMo474984Proof.d4_fusion,
   OMAMo474984Proof.q8_fusion,
   OMAMo474984Proof.fs_indicators⟩
