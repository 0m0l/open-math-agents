import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-- Order-A t = 3 key interval (ge 5003 and lt 5005) for m0 with alpha = 9. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    let nb := fun (I : Finset (Fin 23)) (x : Fin 23) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 23)) (x y : Fin 23) => 1000 * (((nb I x).card) + ((nb I y).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((nb I x).card) ((nb I y).card) * (max ((nb I x).card) ((nb I y).card) + 1)) / 2 + min ((nb I x).card) ((nb I y).card)) * 5 + ((nb I x ∩ nb I y).card)) 0
    ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = 3 → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
        J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
        V.card = 3 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
        u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
        (nb J u).card ≤ 4 → (nb J v).card ≤ 4 →
        key I x y ≤ key J u v) →
      5003 ≤ key I x y →
      key I x y < 5005 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-A t = 3 key interval (ge 5005 and lt 6001) for m0 with alpha = 9. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    let nb := fun (I : Finset (Fin 23)) (x : Fin 23) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 23)) (x y : Fin 23) => 1000 * (((nb I x).card) + ((nb I y).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((nb I x).card) ((nb I y).card) * (max ((nb I x).card) ((nb I y).card) + 1)) / 2 + min ((nb I x).card) ((nb I y).card)) * 5 + ((nb I x ∩ nb I y).card)) 0
    ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = 3 → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
        J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
        V.card = 3 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
        u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
        (nb J u).card ≤ 4 → (nb J v).card ≤ 4 →
        key I x y ≤ key J u v) →
      5005 ≤ key I x y →
      key I x y < 6001 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-A t = 3 key interval (ge 6001 and lt 6004) for m0 with alpha = 9. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    let nb := fun (I : Finset (Fin 23)) (x : Fin 23) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 23)) (x y : Fin 23) => 1000 * (((nb I x).card) + ((nb I y).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((nb I x).card) ((nb I y).card) * (max ((nb I x).card) ((nb I y).card) + 1)) / 2 + min ((nb I x).card) ((nb I y).card)) * 5 + ((nb I x ∩ nb I y).card)) 0
    ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = 3 → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
        J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
        V.card = 3 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
        u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
        (nb J u).card ≤ 4 → (nb J v).card ≤ 4 →
        key I x y ≤ key J u v) →
      6001 ≤ key I x y →
      key I x y < 6004 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-A t = 3 key interval (ge 6004 and lt 6005) for m0 with alpha = 9. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    let nb := fun (I : Finset (Fin 23)) (x : Fin 23) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 23)) (x y : Fin 23) => 1000 * (((nb I x).card) + ((nb I y).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((nb I x).card) ((nb I y).card) * (max ((nb I x).card) ((nb I y).card) + 1)) / 2 + min ((nb I x).card) ((nb I y).card)) * 5 + ((nb I x ∩ nb I y).card)) 0
    ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = 3 → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
        J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
        V.card = 3 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
        u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
        (nb J u).card ≤ 4 → (nb J v).card ≤ 4 →
        key I x y ≤ key J u v) →
      6004 ≤ key I x y →
      key I x y < 6005 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 C hC hM hmax hno
  dsimp only
  intro I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin hlo hhi
  by_cases hk0 : 1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0 < 5005
  · exact h1 C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin hlo hk0
  · by_cases hk1 : 1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0 < 6001
    · exact h2 C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin (not_lt.mp hk0) hk1
    · by_cases hk2 : 1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0 < 6004
      · exact h3 C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin (not_lt.mp hk1) hk2
      · exact h4 C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin (not_lt.mp hk2) hhi

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
