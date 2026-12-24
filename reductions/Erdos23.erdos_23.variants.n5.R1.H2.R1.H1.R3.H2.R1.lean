import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset SimpleGraph
open scoped Classical
namespace PackedSmallCuts

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem classify_mask :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  ∀ s : Fin 5 → Bool,
    (∃ j, s j = true) →
    (∀ j k, cycleAdj j k → ¬ (s j = true ∧ s k = true)) →
    (∃ i, s = singleSig i) ∨ (∃ i, s = doubleSig i) := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  change ∀ s : Fin 5 → Bool,
    (∃ j, s j = true) →
    (∀ j k, cycleAdj j k → ¬ (s j = true ∧ s k = true)) →
    (∃ i, s = singleSig i) ∨ (∃ i, s = doubleSig i)
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem disjoint_double_iff :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  ∀ i j : Fin 5,
    (∀ k, ¬(doubleSig i k = true ∧ doubleSig j k = true)) ↔ cycleAdj i j := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  change ∀ i j : Fin 5,
    (∀ k, ¬(doubleSig i k = true ∧ doubleSig j k = true)) ↔ cycleAdj i j
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem disjoint_single_double_iff :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  ∀ i j : Fin 5,
    (∀ k, ¬(singleSig i k = true ∧ doubleSig j k = true)) ↔ ¬ cycleAdj i j := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  change ∀ i j : Fin 5,
    (∀ k, ¬(singleSig i k = true ∧ doubleSig j k = true)) ↔ ¬ cycleAdj i j
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem nested_neighborhoods_are_equal :
  ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (sat : ∀ {x y}, x ≠ y → ¬ A x y → ∃ z, A x z ∧ A y z)
    {x y : V} (h : ∀ z, A x z → A y z), ∀ z, A y z → A x z := by
  change ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (sat : ∀ {x y}, x ≠ y → ¬ A x y → ∃ z, A x z ∧ A y z)
    {x y : V} (h : ∀ z, A x z → A y z), ∀ z, A y z → A x z
  intro V A symm noTriangle sat x y h
  intro z hyz
  by_contra hxz
  have hxne : x ≠ z := by
    intro he
    subst z
    have hxy := symm hyz
    have haa := h y hxy
    exact noTriangle haa haa haa
  obtain ⟨w,hxw,hzw⟩ := sat hxne hxz
  exact noTriangle hyz hzw (h w hxw)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem no_common_double :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  ∀ i j k : Fin 5, cycleAdj i j →
    cycleAdj i k → ¬ cycleAdj j k := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  change ∀ i j k : Fin 5, cycleAdj i j →
    cycleAdj i k → ¬ cycleAdj j k
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem adjacent_double_nonedge_has_single :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (sat : ∀ {x y}, x ≠ y → ¬ A x y → ∃ z, A x z ∧ A y z)
    (tag : V → Option (Fin 5))
    (compatible : ∀ {a b i j}, A a b → tag a = some i → tag b = some j →
      cycleAdj i j)
    {a b : V} {i j : Fin 5} (hne : a ≠ b) (ha : tag a = some i)
    (hb : tag b = some j) (hc : cycleAdj i j) (hn : ¬ A a b), ∃ z, tag z = none ∧ A a z ∧ A b z := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  change ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (sat : ∀ {x y}, x ≠ y → ¬ A x y → ∃ z, A x z ∧ A y z)
    (tag : V → Option (Fin 5))
    (compatible : ∀ {a b i j}, A a b → tag a = some i → tag b = some j →
      cycleAdj i j)
    {a b : V} {i j : Fin 5} (hne : a ≠ b) (ha : tag a = some i)
    (hb : tag b = some j) (hc : cycleAdj i j) (hn : ¬ A a b), ∃ z, tag z = none ∧ A a z ∧ A b z
  intro V A symm sat tag compatible a b i j hne ha hb hc hn
  have no_common_double : ∀ i j k : Fin 5, cycleAdj i j →
    cycleAdj i k → ¬ cycleAdj j k := @PackedSmallCuts.no_common_double
  obtain ⟨z,haz,hbz⟩ := sat hne hn
  refine ⟨z,?_ ,haz,hbz⟩
  cases ht : tag z with
  | none => rfl
  | some k => exact (no_common_double i j k hc (compatible haz ha ht) (compatible hbz hb ht)).elim

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem classify_neighbors :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (v : Fin 5 → V) (hc : ∀ i, A (v i) (v (i+1))) (x : V)
    (hx : ∃ i, A x (v i)), (∃ i, ∀ j, A x (v j) ↔ j=i) ∨
    (∃ i, ∀ j, A x (v j) ↔ cycleAdj i j) := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  change ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (v : Fin 5 → V) (hc : ∀ i, A (v i) (v (i+1))) (x : V)
    (hx : ∃ i, A x (v i)), (∃ i, ∀ j, A x (v j) ↔ j=i) ∨
    (∃ i, ∀ j, A x (v j) ↔ cycleAdj i j)
  intro V A symm noTriangle v hc x hx
  have classify_mask : ∀ s : Fin 5 → Bool,
    (∃ j, s j = true) →
    (∀ j k, cycleAdj j k → ¬ (s j = true ∧ s k = true)) →
    (∃ i, s = singleSig i) ∨ (∃ i, s = doubleSig i) := @PackedSmallCuts.classify_mask
  classical
  let sig (j : Fin 5) : Bool := decide (A x (v j))
  have independent : ∀ j k, cycleAdj j k → ¬(sig j = true ∧ sig k = true) := by
    intro j k h h'
    have hj : A x (v j) := of_decide_eq_true h'.1
    have hk : A x (v k) := of_decide_eq_true h'.2
    rcases h with he | he
    · exact noTriangle hj (he ▸ hc j) hk
    · exact noTriangle hk (he ▸ hc k) hj
  obtain ⟨i,hi⟩ := hx
  rcases classify_mask sig ⟨i,decide_eq_true hi⟩ independent with ⟨j,hj⟩|⟨j,hj⟩
  · left
    refine ⟨j,fun k => ?_⟩
    have h := congrFun hj k
    simpa [sig,singleSig] using h
  · right
    refine ⟨j,fun k => ?_⟩
    have h := congrFun hj k
    simpa [sig,doubleSig] using h

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem adjacency_iff_no_single_common :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (sat : ∀ {x y}, x ≠ y → ¬ A x y → ∃ z, A x z ∧ A y z)
    (tag : V → Option (Fin 5))
    (compatible : ∀ {a b i j}, A a b → tag a = some i → tag b = some j →
      cycleAdj i j)
    {a b : V} {i j : Fin 5} (hne : a ≠ b) (ha : tag a = some i)
    (hb : tag b = some j) (hc : cycleAdj i j), A a b ↔ ¬∃ z, tag z = none ∧ A a z ∧ A b z := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  change ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (sat : ∀ {x y}, x ≠ y → ¬ A x y → ∃ z, A x z ∧ A y z)
    (tag : V → Option (Fin 5))
    (compatible : ∀ {a b i j}, A a b → tag a = some i → tag b = some j →
      cycleAdj i j)
    {a b : V} {i j : Fin 5} (hne : a ≠ b) (ha : tag a = some i)
    (hb : tag b = some j) (hc : cycleAdj i j), A a b ↔ ¬∃ z, tag z = none ∧ A a z ∧ A b z
  intro V A symm noTriangle sat tag compatible a b i j hne ha hb hc
  have adjacent_double_nonedge_has_single : ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (sat : ∀ {x y}, x ≠ y → ¬ A x y → ∃ z, A x z ∧ A y z)
    (tag : V → Option (Fin 5))
    (compatible : ∀ {a b i j}, A a b → tag a = some i → tag b = some j →
      cycleAdj i j)
    {a b : V} {i j : Fin 5} (hne : a ≠ b) (ha : tag a = some i)
    (hb : tag b = some j) (hc : cycleAdj i j) (hn : ¬ A a b), ∃ z, tag z = none ∧ A a z ∧ A b z := @PackedSmallCuts.adjacent_double_nonedge_has_single
  constructor
  · intro hab he
    obtain ⟨z,_,haz,hbz⟩ := he
    exact noTriangle hab hbz haz
  · intro hh
    by_contra h
    exact hh (adjacent_double_nonedge_has_single A symm sat tag compatible hne ha hb hc h)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem cut_frequency :
  let rimOrRung (a b : Fin 8) : Prop :=
    a+1=b ∨ b+1=a ∨ a+4=b
  letI __inst5 (a b : Fin 8) : Decidable (rimOrRung a b) := by unfold rimOrRung; infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  ∀ a b : Fin 8, rimOrRung a b →
    (∑ j : Fin 10, if cutColor j a = cutColor j b then (1:ℕ) else 0) = 2 := by
  let rimOrRung (a b : Fin 8) : Prop :=
    a+1=b ∨ b+1=a ∨ a+4=b
  letI __inst5 (a b : Fin 8) : Decidable (rimOrRung a b) := by unfold rimOrRung; infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  change ∀ a b : Fin 8, rimOrRung a b →
    (∑ j : Fin 10, if cutColor j a = cutColor j b then (1:ℕ) else 0) = 2
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem mobius_cut :
  let rimOrRung (a b : Fin 8) : Prop :=
    a+1=b ∨ b+1=a ∨ a+4=b
  letI __inst5 (a b : Fin 8) : Decidable (rimOrRung a b) := by unfold rimOrRung; infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  ∀ {ι : Type} (E : Finset ι) (left right : ι → Fin 8)
    (he : ∀ e ∈ E, rimOrRung (left e) (right e)), ∃ j : Fin 10, 5 * (∑ e ∈ E, if cutColor j (left e) = cutColor j (right e)
      then (1:ℕ) else 0) ≤ E.card := by
  let rimOrRung (a b : Fin 8) : Prop :=
    a+1=b ∨ b+1=a ∨ a+4=b
  letI __inst5 (a b : Fin 8) : Decidable (rimOrRung a b) := by unfold rimOrRung; infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  change ∀ {ι : Type} (E : Finset ι) (left right : ι → Fin 8)
    (he : ∀ e ∈ E, rimOrRung (left e) (right e)), ∃ j : Fin 10, 5 * (∑ e ∈ E, if cutColor j (left e) = cutColor j (right e)
      then (1:ℕ) else 0) ≤ E.card
  intro ι E left right he
  have cut_frequency : ∀ a b : Fin 8, rimOrRung a b →
    (∑ j : Fin 10, if cutColor j a = cutColor j b then (1:ℕ) else 0) = 2 := @PackedSmallCuts.cut_frequency
  let f (j : Fin 10) (e : ι) := if cutColor j (left e) = cutColor j (right e)
    then (1:ℕ) else 0
  have hsum : (∑ j : Fin 10, ∑ e ∈ E, f j e) = E.card * 2 := by
    rw [sum_comm]
    calc
      _ = ∑ _e ∈ E, (2:ℕ) := sum_congr rfl fun e hm => cut_frequency _ _ (he e hm)
      _ = _ := by simp
  change ∃ j : Fin 10, 5 * (∑ e ∈ E, f j e) ≤ E.card
  by_contra! h
  have hall : ∀ j : Fin 10, E.card + 1 ≤ 5 * (∑ e ∈ E, f j e) := by
    intro j
    have := h j
    omega
  have H := sum_le_sum (s := (univ : Finset (Fin 10))) (fun j _ => hall j)
  rw [← mul_sum,hsum,sum_const] at H
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem one_single_template :
  let rimOrRung (a b : Fin 8) : Prop :=
    a+1=b ∨ b+1=a ∨ a+4=b
  letI __inst5 (a b : Fin 8) : Decidable (rimOrRung a b) := by unfold rimOrRung; infer_instance
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  ∀ a b, oneSingleAllowed a b → rimOrRung a b := by
  let rimOrRung (a b : Fin 8) : Prop :=
    a+1=b ∨ b+1=a ∨ a+4=b
  letI __inst5 (a b : Fin 8) : Decidable (rimOrRung a b) := by unfold rimOrRung; infer_instance
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  change ∀ a b, oneSingleAllowed a b → rimOrRung a b
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem one_single_cut24 :
  let rimOrRung (a b : Fin 8) : Prop :=
    a+1=b ∨ b+1=a ∨ a+4=b
  letI __inst5 (a b : Fin 8) : Decidable (rimOrRung a b) := by unfold rimOrRung; infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  ∀ {ι : Type} (E : Finset ι) (left right : ι → Fin 8)
    (hm : E.card ≤ 123) (he : ∀ e ∈ E, oneSingleAllowed (left e) (right e)), ∃ j : Fin 10,
      (∑ e ∈ E, if cutColor j (left e) = cutColor j (right e) then (1:ℕ) else 0) ≤ 24 := by
  let rimOrRung (a b : Fin 8) : Prop :=
    a+1=b ∨ b+1=a ∨ a+4=b
  letI __inst5 (a b : Fin 8) : Decidable (rimOrRung a b) := by unfold rimOrRung; infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  change ∀ {ι : Type} (E : Finset ι) (left right : ι → Fin 8)
    (hm : E.card ≤ 123) (he : ∀ e ∈ E, oneSingleAllowed (left e) (right e)), ∃ j : Fin 10,
      (∑ e ∈ E, if cutColor j (left e) = cutColor j (right e) then (1:ℕ) else 0) ≤ 24
  intro ι E left right hm he
  have mobius_cut : ∀ {ι : Type} (E : Finset ι) (left right : ι → Fin 8)
    (he : ∀ e ∈ E, rimOrRung (left e) (right e)), ∃ j : Fin 10, 5 * (∑ e ∈ E, if cutColor j (left e) = cutColor j (right e)
      then (1:ℕ) else 0) ≤ E.card := @PackedSmallCuts.mobius_cut
  have one_single_template : ∀ a b, oneSingleAllowed a b → rimOrRung a b := @PackedSmallCuts.one_single_template
  obtain ⟨j,hj⟩ := mobius_cut E left right (fun e h => one_single_template _ _ (he e h))
  exact ⟨j,by omega⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem dbl_dbl_table :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  let dblLabel (i : Fin 5) (b : Bool) : Fin 8 :=
    if i=0 then 0 else if i=1 then 1 else if i=2 then (if b then 5 else 2)
    else if i=3 then (if b then 3 else 6) else 7
  ∀ i j (b d : Bool), cycleAdj i j →
    ¬(b=true ∧ d=true) → oneSingleAllowed (dblLabel i b) (dblLabel j d) := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  let dblLabel (i : Fin 5) (b : Bool) : Fin 8 :=
    if i=0 then 0 else if i=1 then 1 else if i=2 then (if b then 5 else 2)
    else if i=3 then (if b then 3 else 6) else 7
  change ∀ i j (b d : Bool), cycleAdj i j →
    ¬(b=true ∧ d=true) → oneSingleAllowed (dblLabel i b) (dblLabel j d)
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem single_dbl_table :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  let dblLabel (i : Fin 5) (b : Bool) : Fin 8 :=
    if i=0 then 0 else if i=1 then 1 else if i=2 then (if b then 5 else 2)
    else if i=3 then (if b then 3 else 6) else 7
  ∀ i (b : Bool), ¬cycleAdj 0 i → b=true →
    oneSingleAllowed 4 (dblLabel i b) ∧ oneSingleAllowed (dblLabel i b) 4 := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  let dblLabel (i : Fin 5) (b : Bool) : Fin 8 :=
    if i=0 then 0 else if i=1 then 1 else if i=2 then (if b then 5 else 2)
    else if i=3 then (if b then 3 else 6) else 7
  change ∀ i (b : Bool), ¬cycleAdj 0 i → b=true →
    oneSingleAllowed 4 (dblLabel i b) ∧ oneSingleAllowed (dblLabel i b) 4
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem twin_cut24 :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  let dblLabel (i : Fin 5) (b : Bool) : Fin 8 :=
    if i=0 then 0 else if i=1 then 1 else if i=2 then (if b then 5 else 2)
    else if i=3 then (if b then 3 else 6) else 7
  ∀ {V E : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (stem : V) (hst : tag stem = none)
    (hTwin : ∀ s, tag s = none → ∀ t, A s t ↔ A stem t)
    (hDD : ∀ {a b i j}, A a b → tag a = some i → tag b = some j → cycleAdj i j)
    (hSD : ∀ {b j}, A stem b → tag b = some j → ¬ cycleAdj 0 j)
    (edges : Finset E) (u v : E → V)
    (hE : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24 := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  let dblLabel (i : Fin 5) (b : Bool) : Fin 8 :=
    if i=0 then 0 else if i=1 then 1 else if i=2 then (if b then 5 else 2)
    else if i=3 then (if b then 3 else 6) else 7
  change ∀ {V E : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (stem : V) (hst : tag stem = none)
    (hTwin : ∀ s, tag s = none → ∀ t, A s t ↔ A stem t)
    (hDD : ∀ {a b i j}, A a b → tag a = some i → tag b = some j → cycleAdj i j)
    (hSD : ∀ {b j}, A stem b → tag b = some j → ¬ cycleAdj 0 j)
    (edges : Finset E) (u v : E → V)
    (hE : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24
  intro V E A symm noTriangle tag stem hst hTwin hDD hSD edges u v hE hm
  have one_single_cut24 : ∀ {ι : Type} (E : Finset ι) (left right : ι → Fin 8)
    (hm : E.card ≤ 123) (he : ∀ e ∈ E, oneSingleAllowed (left e) (right e)), ∃ j : Fin 10,
      (∑ e ∈ E, if cutColor j (left e) = cutColor j (right e) then (1:ℕ) else 0) ≤ 24 := @PackedSmallCuts.one_single_cut24
  have dbl_dbl_table : ∀ i j (b d : Bool), cycleAdj i j →
    ¬(b=true ∧ d=true) → oneSingleAllowed (dblLabel i b) (dblLabel j d) := @PackedSmallCuts.dbl_dbl_table
  have single_dbl_table : ∀ i (b : Bool), ¬cycleAdj 0 i → b=true →
    oneSingleAllowed 4 (dblLabel i b) ∧ oneSingleAllowed (dblLabel i b) 4 := @PackedSmallCuts.single_dbl_table
  classical
  let label (x : V) : Fin 8 :=
    match tag x with
    | none => 4
    | some i => dblLabel i (decide (A stem x))
  have hadj : ∀ {a b}, A a b → oneSingleAllowed (label a) (label b) := by
    intro a b hab
    cases ha : tag a with
    | none =>
      cases hb : tag b with
      | none =>
        have hs₁ : A stem b := (hTwin a ha b).mp hab
        have hs₂ : A stem stem := (hTwin b hb stem).mp (symm hs₁)
        exact (noTriangle hs₂ hs₂ hs₂).elim
      | some j =>
        have hs := (hTwin a ha b).mp hab
        simpa only [label,ha,hb] using
          (single_dbl_table j (decide (A stem b)) (hSD hs hb) (decide_eq_true hs)).1
    | some i =>
      cases hb : tag b with
      | none =>
        have hs := (hTwin b hb a).mp (symm hab)
        simpa only [label,ha,hb] using
          (single_dbl_table i (decide (A stem a)) (hSD hs ha) (decide_eq_true hs)).2
      | some j =>
        have hd : ¬(decide (A stem a)=true ∧ decide (A stem b)=true) := by
          rintro ⟨hsa,hsb⟩
          exact noTriangle (of_decide_eq_true hsa) hab (of_decide_eq_true hsb)
        simpa only [label,ha,hb] using dbl_dbl_table i j _ _ (hDD hab ha hb) hd
  obtain ⟨j,hj⟩ := one_single_cut24 edges (label ∘ u) (label ∘ v) hm
    (fun e he => hadj (hE e he))
  exact ⟨cutColor j ∘ label,hj⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem allBlocksChecked :
  let s2Range (n : ℕ) := (List.range n).map (·+1)
  let s2Profiles (a : ℕ) : List (List ℕ) := do
    let b ← s2Range (20-a)
    let c ← s2Range (21-a-b)
    let d ← s2Range (22-a-b-c)
    pure [a,b,c,d,23-a-b-c-d]
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let smallCutRaw (n : List Nat) (j t x y z w : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! - max (if t=2 then x*y else 0)
      (if r=2 then z*w else 0) + fee t x y + fee r z w +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let crudeCut (n : List Nat) (j t : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! + fee t (n[2]!-1) (n[3]!-1) +
       fee r (n[(j+2)%5]!-1) (n[(j+3)%5]!-1) +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let residualCheck (n : List Nat) (j : Nat) : Bool :=
    (List.range n[2]!).all fun x =>
    (List.range n[3]!).all fun y =>
    (List.range n[(j+2)%5]!).all fun z =>
    (List.range n[(j+3)%5]!).all fun w =>
      (List.range 5).any fun t => smallCutRaw n j t x y z w ≤ 24
  let blockCheck (a : Nat) : Bool :=
    (s2Profiles a).all fun n => (List.range 5).all fun j =>
      ((List.range 5).any fun t => crudeCut n j t ≤ 24) || residualCheck n j
  ∀ a : Fin 19, blockCheck (a.val+1) = true := by
  let s2Range (n : ℕ) := (List.range n).map (·+1)
  let s2Profiles (a : ℕ) : List (List ℕ) := do
    let b ← s2Range (20-a)
    let c ← s2Range (21-a-b)
    let d ← s2Range (22-a-b-c)
    pure [a,b,c,d,23-a-b-c-d]
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let smallCutRaw (n : List Nat) (j t x y z w : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! - max (if t=2 then x*y else 0)
      (if r=2 then z*w else 0) + fee t x y + fee r z w +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let crudeCut (n : List Nat) (j t : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! + fee t (n[2]!-1) (n[3]!-1) +
       fee r (n[(j+2)%5]!-1) (n[(j+3)%5]!-1) +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let residualCheck (n : List Nat) (j : Nat) : Bool :=
    (List.range n[2]!).all fun x =>
    (List.range n[3]!).all fun y =>
    (List.range n[(j+2)%5]!).all fun z =>
    (List.range n[(j+3)%5]!).all fun w =>
      (List.range 5).any fun t => smallCutRaw n j t x y z w ≤ 24
  let blockCheck (a : Nat) : Bool :=
    (s2Profiles a).all fun n => (List.range 5).all fun j =>
      ((List.range 5).any fun t => crudeCut n j t ≤ 24) || residualCheck n j
  change ∀ a : Fin 19, blockCheck (a.val+1) = true
  intro a
  fin_cases a <;> decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem fee_mono :
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  ∀ {r a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ y), fee r a b ≤ fee r x y := by
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  change ∀ {r a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ y), fee r a b ≤ fee r x y
  intro r a b x y ha hb
  unfold fee
  split <;> first | exact le_rfl | (split <;> assumption)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem raw_le_crude :
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let smallCutRaw (n : List Nat) (j t x y z w : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! - max (if t=2 then x*y else 0)
      (if r=2 then z*w else 0) + fee t x y + fee r z w +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let crudeCut (n : List Nat) (j t : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! + fee t (n[2]!-1) (n[3]!-1) +
       fee r (n[(j+2)%5]!-1) (n[(j+3)%5]!-1) +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  ∀ (n : List ℕ) (j t x y z w : ℕ)
    (hx : x < n[2]!) (hy : y < n[3]!) (hz : z < n[(j+2)%5]!) (hw : w < n[(j+3)%5]!), smallCutRaw n j t x y z w ≤ crudeCut n j t := by
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let smallCutRaw (n : List Nat) (j t x y z w : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! - max (if t=2 then x*y else 0)
      (if r=2 then z*w else 0) + fee t x y + fee r z w +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let crudeCut (n : List Nat) (j t : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! + fee t (n[2]!-1) (n[3]!-1) +
       fee r (n[(j+2)%5]!-1) (n[(j+3)%5]!-1) +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  change ∀ (n : List ℕ) (j t x y z w : ℕ)
    (hx : x < n[2]!) (hy : y < n[3]!) (hz : z < n[(j+2)%5]!) (hw : w < n[(j+3)%5]!), smallCutRaw n j t x y z w ≤ crudeCut n j t
  intro n j t x y z w hx hy hz hw
  have fee_mono : ∀ {r a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ y), fee r a b ≤ fee r x y := @PackedSmallCuts.fee_mono
  dsimp [smallCutRaw,crudeCut]
  have h1 := fee_mono (r := t) (a := x) (b := y)
    (x := n[2]!-1) (y := n[3]!-1) (by omega) (by omega)
  have h2 := fee_mono (r := (t+5-j)%5) (a := z) (b := w)
    (x := n[(j+2)%5]!-1) (y := n[(j+3)%5]!-1) (by omega) (by omega)
  omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem profile_mem :
  let s2Range (n : ℕ) := (List.range n).map (·+1)
  let s2Profiles (a : ℕ) : List (List ℕ) := do
    let b ← s2Range (20-a)
    let c ← s2Range (21-a-b)
    let d ← s2Range (22-a-b-c)
    pure [a,b,c,d,23-a-b-c-d]
  ∀ (a b c d e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hS : a+b+c+d+e=23), [a,b,c,d,e] ∈ s2Profiles a := by
  let s2Range (n : ℕ) := (List.range n).map (·+1)
  let s2Profiles (a : ℕ) : List (List ℕ) := do
    let b ← s2Range (20-a)
    let c ← s2Range (21-a-b)
    let d ← s2Range (22-a-b-c)
    pure [a,b,c,d,23-a-b-c-d]
  change ∀ (a b c d e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hS : a+b+c+d+e=23), [a,b,c,d,e] ∈ s2Profiles a
  intro a b c d e ha hb hc hd he hS
  have mem (x N : ℕ) (h0 : 0 < x) (hN : x ≤ N) : x ∈ s2Range N :=
    List.mem_map.mpr ⟨x-1,List.mem_range.mpr (by omega),by omega⟩
  unfold s2Profiles
  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def, List.mem_singleton]
  refine ⟨b,mem b _ hb (by omega),c,mem c _ hc (by omega),d,mem d _ hd (by omega),?_⟩
  have h : 23-a-b-c-d=e := by omega
  rw [h]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem two_single_arithmetic :
  let s2Range (n : ℕ) := (List.range n).map (·+1)
  let s2Profiles (a : ℕ) : List (List ℕ) := do
    let b ← s2Range (20-a)
    let c ← s2Range (21-a-b)
    let d ← s2Range (22-a-b-c)
    pure [a,b,c,d,23-a-b-c-d]
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let smallCutRaw (n : List Nat) (j t x y z w : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! - max (if t=2 then x*y else 0)
      (if r=2 then z*w else 0) + fee t x y + fee r z w +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let crudeCut (n : List Nat) (j t : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! + fee t (n[2]!-1) (n[3]!-1) +
       fee r (n[(j+2)%5]!-1) (n[(j+3)%5]!-1) +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let residualCheck (n : List Nat) (j : Nat) : Bool :=
    (List.range n[2]!).all fun x =>
    (List.range n[3]!).all fun y =>
    (List.range n[(j+2)%5]!).all fun z =>
    (List.range n[(j+3)%5]!).all fun w =>
      (List.range 5).any fun t => smallCutRaw n j t x y z w ≤ 24
  let blockCheck (a : Nat) : Bool :=
    (s2Profiles a).all fun n => (List.range 5).all fun j =>
      ((List.range 5).any fun t => crudeCut n j t ≤ 24) || residualCheck n j
  ∀ (a b c d e j x y z w : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hS : a+b+c+d+e=23) (hj : j < 5), let n := [a,b,c,d,e]
    x < n[2]! → y < n[3]! → z < n[(j+2)%5]! → w < n[(j+3)%5]! →
    ∃ t < 5, smallCutRaw n j t x y z w ≤ 24 := by
  let s2Range (n : ℕ) := (List.range n).map (·+1)
  let s2Profiles (a : ℕ) : List (List ℕ) := do
    let b ← s2Range (20-a)
    let c ← s2Range (21-a-b)
    let d ← s2Range (22-a-b-c)
    pure [a,b,c,d,23-a-b-c-d]
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let smallCutRaw (n : List Nat) (j t x y z w : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! - max (if t=2 then x*y else 0)
      (if r=2 then z*w else 0) + fee t x y + fee r z w +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let crudeCut (n : List Nat) (j t : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! + fee t (n[2]!-1) (n[3]!-1) +
       fee r (n[(j+2)%5]!-1) (n[(j+3)%5]!-1) +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let residualCheck (n : List Nat) (j : Nat) : Bool :=
    (List.range n[2]!).all fun x =>
    (List.range n[3]!).all fun y =>
    (List.range n[(j+2)%5]!).all fun z =>
    (List.range n[(j+3)%5]!).all fun w =>
      (List.range 5).any fun t => smallCutRaw n j t x y z w ≤ 24
  let blockCheck (a : Nat) : Bool :=
    (s2Profiles a).all fun n => (List.range 5).all fun j =>
      ((List.range 5).any fun t => crudeCut n j t ≤ 24) || residualCheck n j
  change ∀ (a b c d e j x y z w : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hS : a+b+c+d+e=23) (hj : j < 5), let n := [a,b,c,d,e]
    x < n[2]! → y < n[3]! → z < n[(j+2)%5]! → w < n[(j+3)%5]! →
    ∃ t < 5, smallCutRaw n j t x y z w ≤ 24
  intro a b c d e j x y z w ha hb hc hd he hS hj
  have allBlocksChecked : ∀ a : Fin 19, blockCheck (a.val+1) = true := @PackedSmallCuts.allBlocksChecked
  have raw_le_crude : ∀ (n : List ℕ) (j t x y z w : ℕ)
    (hx : x < n[2]!) (hy : y < n[3]!) (hz : z < n[(j+2)%5]!) (hw : w < n[(j+3)%5]!), smallCutRaw n j t x y z w ≤ crudeCut n j t := @PackedSmallCuts.raw_le_crude
  have profile_mem : ∀ (a b c d e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hS : a+b+c+d+e=23), [a,b,c,d,e] ∈ s2Profiles a := @PackedSmallCuts.profile_mem
  dsimp only
  intro hx hy hz hw
  let n := [a,b,c,d,e]
  have h := allBlocksChecked ⟨a-1, by omega⟩
  change blockCheck (a-1+1) = true at h
  rw [show a-1+1=a by omega] at h
  have hm : n ∈ s2Profiles a := profile_mem a b c d e ha hb hc hd he hS
  have H := List.all_eq_true.mp (List.all_eq_true.mp h n hm) j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true] at H
  rcases H with hC | hR
  · obtain ⟨t,ht,htc⟩ := List.any_eq_true.mp hC
    exact ⟨t,List.mem_range.mp ht,(raw_le_crude _ _ _ _ _ _ _ hx hy hz hw).trans (of_decide_eq_true htc)⟩
  · obtain ⟨t,ht,htc⟩ := List.any_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hR x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy))
        z (List.mem_range.mpr hz)) w (List.mem_range.mpr hw))
    exact ⟨t,List.mem_range.mp ht,of_decide_eq_true htc⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem rectangle_nonedge_bound :
  ∀ {V : Type} [DecidableEq V]
    (X Y L R : Finset V) (F : Finset (V × V))
    (hL : L ⊆ X) (hR : R ⊆ Y)
    (hF : F ⊆ X ×ˢ Y) (hDisj : Disjoint F (L ×ˢ R)), F.card ≤ X.card * Y.card - L.card * R.card := by
  change ∀ {V : Type} [DecidableEq V]
    (X Y L R : Finset V) (F : Finset (V × V))
    (hL : L ⊆ X) (hR : R ⊆ Y)
    (hF : F ⊆ X ×ˢ Y) (hDisj : Disjoint F (L ×ˢ R)), F.card ≤ X.card * Y.card - L.card * R.card
  intro V _ X Y L R F hL hR hF hDisj
  have hp : L ×ˢ R ⊆ X ×ˢ Y := by
    intro ab hab
    rw [mem_product] at hab ⊢
    exact ⟨hL hab.1,hR hab.2⟩
  have hU := card_le_card (union_subset hF hp)
  rw [card_union_of_disjoint hDisj,card_product,card_product] at hU
  omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem two_rectangles_bound :
  ∀ {V : Type} [DecidableEq V]
    (X Y L₀ R₀ L₁ R₁ : Finset V) (F : Finset (V × V))
    (hL₀ : L₀ ⊆ X) (hR₀ : R₀ ⊆ Y)
    (hL₁ : L₁ ⊆ X) (hR₁ : R₁ ⊆ Y)
    (hF : F ⊆ X ×ˢ Y) (h₀ : Disjoint F (L₀ ×ˢ R₀))
    (h₁ : Disjoint F (L₁ ×ˢ R₁)), F.card ≤ X.card * Y.card - max (L₀.card * R₀.card) (L₁.card * R₁.card) := by
  change ∀ {V : Type} [DecidableEq V]
    (X Y L₀ R₀ L₁ R₁ : Finset V) (F : Finset (V × V))
    (hL₀ : L₀ ⊆ X) (hR₀ : R₀ ⊆ Y)
    (hL₁ : L₁ ⊆ X) (hR₁ : R₁ ⊆ Y)
    (hF : F ⊆ X ×ˢ Y) (h₀ : Disjoint F (L₀ ×ˢ R₀))
    (h₁ : Disjoint F (L₁ ×ˢ R₁)), F.card ≤ X.card * Y.card - max (L₀.card * R₀.card) (L₁.card * R₁.card)
  intro V _ X Y L₀ R₀ L₁ R₁ F hL₀ hR₀ hL₁ hR₁ hF h₀ h₁
  have rectangle_nonedge_bound : ∀ {V : Type} [DecidableEq V]
    (X Y L R : Finset V) (F : Finset (V × V))
    (hL : L ⊆ X) (hR : R ⊆ Y)
    (hF : F ⊆ X ×ˢ Y) (hDisj : Disjoint F (L ×ˢ R)), F.card ≤ X.card * Y.card - L.card * R.card := @PackedSmallCuts.rectangle_nonedge_bound
  rcases le_total (L₀.card*R₀.card) (L₁.card*R₁.card) with h | h
  · rw [max_eq_right h]
    exact rectangle_nonedge_bound X Y L₁ R₁ F hL₁ hR₁ hF h₁
  · rw [max_eq_left h]
    exact rectangle_nonedge_bound X Y L₀ R₀ F hL₀ hR₀ hF h₀

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem double_class_nonedges :
  ∀ {V : Type} [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A]
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (symm : ∀ {x y}, A x y → A y x)
    (X Y : Finset V) (s₀ s₁ : V) (b₀ b₁ : Bool), let F := (X ×ˢ Y).filter (fun p => A p.1 p.2)
    F.card ≤ X.card * Y.card -
      max (if b₀ then (X.filter (A s₀)).card * (Y.filter (A s₀)).card else 0)
          (if b₁ then (X.filter (A s₁)).card * (Y.filter (A s₁)).card else 0) := by
  change ∀ {V : Type} [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A]
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (symm : ∀ {x y}, A x y → A y x)
    (X Y : Finset V) (s₀ s₁ : V) (b₀ b₁ : Bool), let F := (X ×ˢ Y).filter (fun p => A p.1 p.2)
    F.card ≤ X.card * Y.card -
      max (if b₀ then (X.filter (A s₀)).card * (Y.filter (A s₀)).card else 0)
          (if b₁ then (X.filter (A s₁)).card * (Y.filter (A s₁)).card else 0)
  intro V _ A _ noTriangle symm X Y s₀ s₁ b₀ b₁
  have two_rectangles_bound : ∀ {V : Type} [DecidableEq V]
    (X Y L₀ R₀ L₁ R₁ : Finset V) (F : Finset (V × V))
    (hL₀ : L₀ ⊆ X) (hR₀ : R₀ ⊆ Y)
    (hL₁ : L₁ ⊆ X) (hR₁ : R₁ ⊆ Y)
    (hF : F ⊆ X ×ˢ Y) (h₀ : Disjoint F (L₀ ×ˢ R₀))
    (h₁ : Disjoint F (L₁ ×ˢ R₁)), F.card ≤ X.card * Y.card - max (L₀.card * R₀.card) (L₁.card * R₁.card) := @PackedSmallCuts.two_rectangles_bound
  let W (b : Bool) (s : V) (Z : Finset V) : Finset V :=
    if b then Z.filter (A s) else ∅
  let F := (X ×ˢ Y).filter (fun p => A p.1 p.2)
  have hW (b : Bool) (s : V) (Z : Finset V) : W b s Z ⊆ Z := by
    cases b <;> simp [W, filter_subset]
  have hD (b : Bool) (s : V) : Disjoint F (W b s X ×ˢ W b s Y) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hE := (mem_filter.mp hp).2
    cases b
    · simp [W] at hq
    · simp only [W, if_true, mem_product, mem_filter] at hq
      exact noTriangle (symm hq.1.2) hq.2.2 hE
  have h := two_rectangles_bound X Y (W b₀ s₀ X) (W b₀ s₀ Y)
    (W b₁ s₁ X) (W b₁ s₁ Y) F
    (hW _ _ _) (hW _ _ _) (hW _ _ _) (hW _ _ _)
    (filter_subset _ _) (hD _ _) (hD _ _)
  cases b₀ <;> cases b₁ <;> simpa [W,F] using h

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem one_mono_double_pair :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  ∀ t i j : Fin 5, cycleAdj i j →
    cutClass t i = cutClass t j →
      (i=t ∧ j=t+1) ∨ (j=t ∧ i=t+1) := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  change ∀ t i j : Fin 5, cycleAdj i j →
    cutClass t i = cutClass t j →
      (i=t ∧ j=t+1) ∨ (j=t ∧ i=t+1)
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem single_double_pair :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  ∀ a i : Fin 5, ¬cycleAdj a i →
    i ≠ a → i = a+2 ∨ i = a+3 := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  change ∀ a i : Fin 5, ¬cycleAdj a i →
    i ≠ a → i = a+2 ∨ i = a+3
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem single_left_color :
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  ∀ (t a : Fin 5),
    ((! cutClass t a) = cutClass t (a+2)) ↔ (t.val+5-a.val)%5 < 2 := by
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  change ∀ (t a : Fin 5),
    ((! cutClass t a) = cutClass t (a+2)) ↔ (t.val+5-a.val)%5 < 2
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem single_right_color :
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  ∀ (t a : Fin 5),
    ((! cutClass t a) = cutClass t (a+3)) ↔ 2 < (t.val+5-a.val)%5 := by
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  change ∀ (t a : Fin 5),
    ((! cutClass t a) = cutClass t (a+3)) ↔ 2 < (t.val+5-a.val)%5
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem single_fee_bound :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  ∀ {V : Type} [DecidableEq V]
    (tag : V → Fin 5) (S L R : Finset V) (t a : Fin 5)
    (hEdge : ∀ v ∈ S, ¬cycleAdj a (tag v))
    (hColor : ∀ v ∈ S, (! cutClass t a) = cutClass t (tag v))
    (hL : ∀ v ∈ S, tag v = a+2 → v ∈ L)
    (hR : ∀ v ∈ S, tag v = a+3 → v ∈ R), S.card ≤ fee ((t.val+5-a.val)%5) L.card R.card := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  change ∀ {V : Type} [DecidableEq V]
    (tag : V → Fin 5) (S L R : Finset V) (t a : Fin 5)
    (hEdge : ∀ v ∈ S, ¬cycleAdj a (tag v))
    (hColor : ∀ v ∈ S, (! cutClass t a) = cutClass t (tag v))
    (hL : ∀ v ∈ S, tag v = a+2 → v ∈ L)
    (hR : ∀ v ∈ S, tag v = a+3 → v ∈ R), S.card ≤ fee ((t.val+5-a.val)%5) L.card R.card
  intro V _ tag S L R t a hEdge hColor hL hR
  have single_double_pair : ∀ a i : Fin 5, ¬cycleAdj a i →
    i ≠ a → i = a+2 ∨ i = a+3 := @PackedSmallCuts.single_double_pair
  have single_left_color : ∀ (t a : Fin 5),
    ((! cutClass t a) = cutClass t (a+2)) ↔ (t.val+5-a.val)%5 < 2 := @PackedSmallCuts.single_left_color
  have single_right_color : ∀ (t a : Fin 5),
    ((! cutClass t a) = cutClass t (a+3)) ↔ 2 < (t.val+5-a.val)%5 := @PackedSmallCuts.single_right_color
  have hpos (v : V) (hv : v ∈ S) : tag v = a+2 ∨ tag v = a+3 := by
    have hn : tag v ≠ a := by
      intro h
      have hc := hColor v hv
      rw [h] at hc
      cases hk : cutClass t a <;> simp [hk] at hc
    exact single_double_pair a _ (hEdge v hv) hn
  have hl (v : V) (hv : v ∈ S) (h : tag v = a+2) :
      (t.val+5-a.val)%5 < 2 :=
    (single_left_color t a).mp (h ▸ hColor v hv)
  have hr (v : V) (hv : v ∈ S) (h : tag v = a+3) :
      2 < (t.val+5-a.val)%5 :=
    (single_right_color t a).mp (h ▸ hColor v hv)
  by_cases h2 : (t.val+5-a.val)%5 = 2
  · simp only [fee,if_pos h2]
    have em : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      rcases hpos v hv with h | h
      · have := hl v hv h; omega
      · have := hr v hv h; omega
    simp [em]
  · simp only [fee,if_neg h2]
    split
    · rename_i ht
      apply card_le_card
      intro v hv
      rcases hpos v hv with h | h
      · exact hL v hv h
      · have := hr v hv h; omega
    · rename_i ht
      apply card_le_card
      intro v hv
      rcases hpos v hv with h | h
      · exact (ht (hl v hv h)).elim
      · exact hR v hv h

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem oriented_edge_bound :
  ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (F : Finset (V × V))
    (hF : ∀ e ∈ S, (u e,v e) ∈ F ∨ (v e,u e) ∈ F), S.card ≤ F.card := by
  change ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (F : Finset (V × V))
    (hF : ∀ e ∈ S, (u e,v e) ∈ F ∨ (v e,u e) ∈ F), S.card ≤ F.card
  intro E V _ S u v hInject F hF
  classical
  let orient (e : E) : V×V := if (u e,v e) ∈ F then (u e,v e) else (v e,u e)
  apply card_le_card_of_injOn orient
  · intro e he
    change orient e ∈ F
    unfold orient
    split
    · assumption
    · exact (hF e he).resolve_left (by assumption)
  · intro e he f hf hef
    apply hInject e he f hf
    unfold orient at hef
    split at hef <;> split at hef <;> simp only [Prod.mk.injEq] at hef
    · exact Or.inl hef
    · exact Or.inr hef
    · exact Or.inr ⟨hef.2,hef.1⟩
    · exact Or.inl ⟨hef.2,hef.1⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem incident_edge_bound :
  ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (s : V) (U : Finset V)
    (hU : ∀ e ∈ S, (u e=s ∧ v e ∈ U) ∨ (v e=s ∧ u e ∈ U)), S.card ≤ U.card := by
  change ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (s : V) (U : Finset V)
    (hU : ∀ e ∈ S, (u e=s ∧ v e ∈ U) ∨ (v e=s ∧ u e ∈ U)), S.card ≤ U.card
  intro E V _ S u v hInject s U hU
  have oriented_edge_bound : ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (F : Finset (V × V))
    (hF : ∀ e ∈ S, (u e,v e) ∈ F ∨ (v e,u e) ∈ F), S.card ≤ F.card := @PackedSmallCuts.oriented_edge_bound
  have h := oriented_edge_bound S u v hInject ({s} ×ˢ U) (by
    intro e he
    simpa only [mem_product, mem_singleton, Prod.fst, Prod.snd] using hU e he)
  simpa [card_product] using h

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem four_class_count :
  ∀ {E : Type} [DecidableEq E]
    (S A B C D : Finset E) (h : S ⊆ A ∪ B ∪ C ∪ D), S.card ≤ A.card+B.card+C.card+D.card := by
  change ∀ {E : Type} [DecidableEq E]
    (S A B C D : Finset E) (h : S ⊆ A ∪ B ∪ C ∪ D), S.card ≤ A.card+B.card+C.card+D.card
  intro E _ S A B C D h
  have hAB := card_union_le A B
  have hABC := card_union_le (A ∪ B) C
  have hABCD := card_union_le (A ∪ B ∪ C) D
  have hS := card_le_card h
  omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem two_single_edge_cover :
  ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (F : Finset (V × V)) (s₀ s₁ : V) (U₀ U₁ : Finset V) (b : Prop)
    (h : ∀ e ∈ S,
      ((u e,v e) ∈ F ∨ (v e,u e) ∈ F) ∨
      ((u e=s₀ ∧ v e ∈ U₀) ∨ (v e=s₀ ∧ u e ∈ U₀)) ∨
      ((u e=s₁ ∧ v e ∈ U₁) ∨ (v e=s₁ ∧ u e ∈ U₁)) ∨
      (b ∧ ((u e=s₀ ∧ v e=s₁) ∨ (v e=s₀ ∧ u e=s₁)))), S.card ≤ F.card + U₀.card + U₁.card + (@ite ℕ b (Classical.propDecidable b) 1 0) := by
  change ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (F : Finset (V × V)) (s₀ s₁ : V) (U₀ U₁ : Finset V) (b : Prop)
    (h : ∀ e ∈ S,
      ((u e,v e) ∈ F ∨ (v e,u e) ∈ F) ∨
      ((u e=s₀ ∧ v e ∈ U₀) ∨ (v e=s₀ ∧ u e ∈ U₀)) ∨
      ((u e=s₁ ∧ v e ∈ U₁) ∨ (v e=s₁ ∧ u e ∈ U₁)) ∨
      (b ∧ ((u e=s₀ ∧ v e=s₁) ∨ (v e=s₀ ∧ u e=s₁)))), S.card ≤ F.card + U₀.card + U₁.card + (@ite ℕ b (Classical.propDecidable b) 1 0)
  intro E V _ S u v hInject F s₀ s₁ U₀ U₁ b h
  have oriented_edge_bound : ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (F : Finset (V × V))
    (hF : ∀ e ∈ S, (u e,v e) ∈ F ∨ (v e,u e) ∈ F), S.card ≤ F.card := @PackedSmallCuts.oriented_edge_bound
  have incident_edge_bound : ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (s : V) (U : Finset V)
    (hU : ∀ e ∈ S, (u e=s ∧ v e ∈ U) ∨ (v e=s ∧ u e ∈ U)), S.card ≤ U.card := @PackedSmallCuts.incident_edge_bound
  have four_class_count : ∀ {E : Type} [DecidableEq E]
    (S A B C D : Finset E) (h : S ⊆ A ∪ B ∪ C ∪ D), S.card ≤ A.card+B.card+C.card+D.card := @PackedSmallCuts.four_class_count
  classical
  let A := S.filter (fun e => (u e,v e) ∈ F ∨ (v e,u e) ∈ F)
  let B := S.filter (fun e => (u e=s₀ ∧ v e ∈ U₀) ∨ (v e=s₀ ∧ u e ∈ U₀))
  let C := S.filter (fun e => (u e=s₁ ∧ v e ∈ U₁) ∨ (v e=s₁ ∧ u e ∈ U₁))
  let D := S.filter (fun e => b ∧ ((u e=s₀ ∧ v e=s₁) ∨ (v e=s₀ ∧ u e=s₁)))
  have hAll : S ⊆ A ∪ B ∪ C ∪ D := by
    intro e he
    have hh := h e he
    simp only [A,B,C,D,mem_union,mem_filter,he,true_and]
    tauto
  have a := oriented_edge_bound A u v
    (fun e he f hf => hInject e (mem_filter.mp he).1 f (mem_filter.mp hf).1)
    F (fun e he => (mem_filter.mp he).2)
  have c₀ := incident_edge_bound B u v
    (fun e he f hf => hInject e (mem_filter.mp he).1 f (mem_filter.mp hf).1)
    s₀ U₀ (fun e he => (mem_filter.mp he).2)
  have c₁ := incident_edge_bound C u v
    (fun e he f hf => hInject e (mem_filter.mp he).1 f (mem_filter.mp hf).1)
    s₁ U₁ (fun e he => (mem_filter.mp he).2)
  have d : D.card ≤ (@ite ℕ b (Classical.propDecidable b) 1 0) := by
    by_cases hb : b
    · rw [if_pos hb]
      have hd := incident_edge_bound D u v
        (fun e he f hf => hInject e (mem_filter.mp he).1 f (mem_filter.mp hf).1)
        s₀ {s₁} (fun e he => by
          simpa only [mem_singleton] using (mem_filter.mp he).2.2)
      simpa only [card_singleton] using hd
    · simp [D,hb]
  have hac := four_class_count S A B C D hAll
  omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem nonmono_self_anchor :
  ∀ (b : Bool), (!b) ≠ b := by
  change ∀ (b : Bool), (!b) ≠ b
  intro b
  cases b <;> decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem two_single_cut_graph :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  let profileColor {V : Type} [DecidableEq V] (tag : V → Option (Fin 5))
      (s : V) (j t : Fin 5) (v : V) : Bool :=
    match tag v with
    | some i => cutClass t i
    | none => if v=s then !cutClass t 0 else !cutClass t j
  ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j t : Fin 5)
    (hne : s ≠ q) (hs : tag s = none) (hq : tag q = none)
    (hNone : ∀ x, tag x = none → x=s ∨ x=q)
    (hDD : ∀ {x y i k}, A x y → tag x = some i → tag y = some k → cycleAdj i k)
    (hSD : ∀ {x k}, A s x → tag x = some k → ¬cycleAdj 0 k)
    (hQD : ∀ {x k}, A q x → tag x = some k → ¬cycleAdj j k)
    (hSS : A s q → j ≠ 0)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), let D : Fin 5 → Finset V := fun i => univ.filter fun w => tag w=some i
    let B : V → Fin 5 → Finset V := fun w i => (D i).filter (A w)
    let c := profileColor tag s j t
    let r := (t.val+5-j.val)%5
    (edges.filter fun e => c (u e) = c (v e)).card ≤
      (D t).card*(D (t+1)).card -
         max (if t=2 then (B s t).card*(B s (t+1)).card else 0)
             (if t=j+2 then (B q t).card*(B q (t+1)).card else 0) +
      fee t.val (B s 2).card (B s 3).card +
      fee r (B q (j+2)).card (B q (j+3)).card +
      (if j≠0 ∧ cutClass t 0 = cutClass t j then 1 else 0) := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  let profileColor {V : Type} [DecidableEq V] (tag : V → Option (Fin 5))
      (s : V) (j t : Fin 5) (v : V) : Bool :=
    match tag v with
    | some i => cutClass t i
    | none => if v=s then !cutClass t 0 else !cutClass t j
  change ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j t : Fin 5)
    (hne : s ≠ q) (hs : tag s = none) (hq : tag q = none)
    (hNone : ∀ x, tag x = none → x=s ∨ x=q)
    (hDD : ∀ {x y i k}, A x y → tag x = some i → tag y = some k → cycleAdj i k)
    (hSD : ∀ {x k}, A s x → tag x = some k → ¬cycleAdj 0 k)
    (hQD : ∀ {x k}, A q x → tag x = some k → ¬cycleAdj j k)
    (hSS : A s q → j ≠ 0)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), let D : Fin 5 → Finset V := fun i => univ.filter fun w => tag w=some i
    let B : V → Fin 5 → Finset V := fun w i => (D i).filter (A w)
    let c := profileColor tag s j t
    let r := (t.val+5-j.val)%5
    (edges.filter fun e => c (u e) = c (v e)).card ≤
      (D t).card*(D (t+1)).card -
         max (if t=2 then (B s t).card*(B s (t+1)).card else 0)
             (if t=j+2 then (B q t).card*(B q (t+1)).card else 0) +
      fee t.val (B s 2).card (B s 3).card +
      fee r (B q (j+2)).card (B q (j+3)).card +
      (if j≠0 ∧ cutClass t 0 = cutClass t j then 1 else 0)
  intro V E _ _ _ A _ symm anti tag s q j t hne hs hq hNone hDD hSD hQD hSS edges u v hA hI
  have double_class_nonedges : ∀ {V : Type} [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A]
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (symm : ∀ {x y}, A x y → A y x)
    (X Y : Finset V) (s₀ s₁ : V) (b₀ b₁ : Bool), let F := (X ×ˢ Y).filter (fun p => A p.1 p.2)
    F.card ≤ X.card * Y.card -
      max (if b₀ then (X.filter (A s₀)).card * (Y.filter (A s₀)).card else 0)
          (if b₁ then (X.filter (A s₁)).card * (Y.filter (A s₁)).card else 0) := @PackedSmallCuts.double_class_nonedges
  have one_mono_double_pair : ∀ t i j : Fin 5, cycleAdj i j →
    cutClass t i = cutClass t j →
      (i=t ∧ j=t+1) ∨ (j=t ∧ i=t+1) := @PackedSmallCuts.one_mono_double_pair
  have single_fee_bound : ∀ {V : Type} [DecidableEq V]
    (tag : V → Fin 5) (S L R : Finset V) (t a : Fin 5)
    (hEdge : ∀ v ∈ S, ¬cycleAdj a (tag v))
    (hColor : ∀ v ∈ S, (! cutClass t a) = cutClass t (tag v))
    (hL : ∀ v ∈ S, tag v = a+2 → v ∈ L)
    (hR : ∀ v ∈ S, tag v = a+3 → v ∈ R), S.card ≤ fee ((t.val+5-a.val)%5) L.card R.card := @PackedSmallCuts.single_fee_bound
  have two_single_edge_cover : ∀ {E V : Type} [DecidableEq V]
    (S : Finset E) (u v : E → V)
    (hInject : ∀ e ∈ S, ∀ f ∈ S,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f)
    (F : Finset (V × V)) (s₀ s₁ : V) (U₀ U₁ : Finset V) (b : Prop)
    (h : ∀ e ∈ S,
      ((u e,v e) ∈ F ∨ (v e,u e) ∈ F) ∨
      ((u e=s₀ ∧ v e ∈ U₀) ∨ (v e=s₀ ∧ u e ∈ U₀)) ∨
      ((u e=s₁ ∧ v e ∈ U₁) ∨ (v e=s₁ ∧ u e ∈ U₁)) ∨
      (b ∧ ((u e=s₀ ∧ v e=s₁) ∨ (v e=s₀ ∧ u e=s₁)))), S.card ≤ F.card + U₀.card + U₁.card + (@ite ℕ b (Classical.propDecidable b) 1 0) := @PackedSmallCuts.two_single_edge_cover
  intro D B c r
  let F := (D t ×ˢ D (t+1)).filter (fun p => A p.1 p.2)
  let S := edges.filter fun e => c (u e) = c (v e)
  let U (w : V) (a : Fin 5) := univ.filter fun x =>
    A w x ∧ ∃ k, tag x = some k ∧ (! cutClass t a) = cutClass t k
  have hD (x : V) (i : Fin 5) (h : tag x=some i) : x ∈ D i := by simp [D,h]
  have hcD (x : V) (i : Fin 5) (h : tag x=some i) : c x = cutClass t i := by simp [c,profileColor,h]
  have hcs : c s = (! cutClass t 0) := by simp [c,profileColor,hs]
  have hcq : c q = (! cutClass t j) := by simp [c,profileColor,hq,Ne.symm hne]
  have cs (w : V) (a : Fin 5)
      (hw : ∀ {x k}, A w x → tag x=some k → ¬cycleAdj a k) :
      (U w a).card ≤ fee ((t.val+5-a.val)%5) (B w (a+2)).card (B w (a+3)).card := by
    let f (x : V) := (tag x).getD 0
    have hh (x : V) (hx : x ∈ U w a) :
        A w x ∧ tag x = some (f x) ∧ (! cutClass t a) = cutClass t (f x) := by
      obtain ⟨_,hx',k,hk,hc⟩ := mem_filter.mp hx
      simpa [f,hk] using (show A w x ∧ tag x = some k ∧ (! cutClass t a) = cutClass t k from ⟨hx',hk,hc⟩)
    apply single_fee_bound f (U w a) (B w (a+2)) (B w (a+3)) t a
    · intro x hx
      exact hw (hh x hx).1 (hh x hx).2.1
    · exact fun x hx => (hh x hx).2.2
    · intro x hx h
      exact mem_filter.mpr ⟨h ▸ hD x _ (hh x hx).2.1,(hh x hx).1⟩
    · intro x hx h
      exact mem_filter.mpr ⟨h ▸ hD x _ (hh x hx).2.1,(hh x hx).1⟩
  have hc0 := cs s 0 hSD
  have hc1 := cs q j hQD
  have hss' (x y : V) (hxy : A x y) (hx : tag x=none) (hy : tag y=none)
      (hcol : c x=c y) :
      (j≠0 ∧ cutClass t 0 = cutClass t j) ∧
      ((x=s ∧ y=q) ∨ (y=s ∧ x=q)) := by
    rcases hNone x hx with rfl | rfl <;> rcases hNone y hy with rfl | rfl
    · exact (anti hxy hxy hxy).elim
    · rw [hcs,hcq] at hcol
      exact ⟨⟨hSS hxy,by simpa using congrArg Bool.not hcol⟩,Or.inl ⟨rfl,rfl⟩⟩
    · rw [hcs,hcq] at hcol
      exact ⟨⟨hSS (symm hxy),by simpa using congrArg Bool.not hcol.symm⟩,Or.inr ⟨rfl,rfl⟩⟩
    · exact (anti hxy hxy hxy).elim
  have hu (w x : V) (a k : Fin 5) (h : A w x) (hx : tag x=some k)
      (hw : c w=(! cutClass t a)) (hcx : c w=c x) : x ∈ U w a := by
    exact mem_filter.mpr ⟨mem_univ _,h,k,hx,hw.symm.trans (hcx.trans (hcD x k hx))⟩
  have hcover := two_single_edge_cover S u v
    (fun e he f hf => hI e (mem_filter.mp he).1 f (mem_filter.mp hf).1)
    F s q (U s 0) (U q j) (j≠0 ∧ cutClass t 0 = cutClass t j) (by
    intro e he
    obtain ⟨hee,hcol⟩ := mem_filter.mp he
    have h := hA e hee
    cases hx : tag (u e) with
    | none =>
      cases hy : tag (v e) with
      | none => exact Or.inr (Or.inr (Or.inr (hss' _ _ h hx hy hcol)))
      | some k =>
        rcases hNone _ hx with hh | hh
        · exact Or.inr (Or.inl (Or.inl ⟨hh,hu s _ 0 k (hh ▸ h) hy hcs (hh ▸ hcol)⟩))
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hh,hu q _ j k (hh ▸ h) hy hcq (hh ▸ hcol)⟩)))
    | some k =>
      cases hy : tag (v e) with
      | none =>
        rcases hNone _ hy with hh | hh
        · exact Or.inr (Or.inl (Or.inr ⟨hh,hu s _ 0 k (hh ▸ symm h) hx hcs (hh ▸ hcol.symm)⟩))
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hh,hu q _ j k (hh ▸ symm h) hx hcq (hh ▸ hcol.symm)⟩)))
      | some l =>
        apply Or.inl
        rcases one_mono_double_pair t k l (hDD h hx hy)
          ((hcD _ _ hx).symm.trans (hcol.trans (hcD _ _ hy))) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hD _ _ hx,hD _ _ hy⟩,h⟩)
        · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hD _ _ hy,hD _ _ hx⟩,symm h⟩))
  have hf := double_class_nonedges A anti symm (D t) (D (t+1)) s q
    (decide (t=2)) (decide (t=j+2))
  dsimp at hf
  simp only [decide_eq_true_eq] at hf
  change F.card ≤ (D t).card * (D (t+1)).card -
    max (if t=2 then (B s t).card*(B s (t+1)).card else 0)
      (if t=j+2 then (B q t).card*(B q (t+1)).card else 0) at hf
  change S.card ≤ _
  simp only [r] at *
  have hmod : (t.val+5-0)%5 = t.val := by omega
  simp only [Fin.val_zero,hmod,zero_add] at hc0
  by_cases hh : j≠0 ∧ cutClass t 0 = cutClass t j
  · simp only [if_pos hh] at hcover ⊢
    omega
  · simp only [if_neg hh] at hcover ⊢
    omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem wIdx :
  ∀ a : Fin 5,
    (a+1 : Fin 5).val=(a.val+1)%5 ∧
    (a+2 : Fin 5).val=(a.val+2)%5 ∧
    (a+3 : Fin 5).val=(a.val+3)%5 := by
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem wRel :
  ∀ t j : Fin 5, (t.val+5-j.val)%5 = 2 ↔ t=j+2 := by
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem listIdx :
  ∀ (n : Fin 5 → ℕ) (a : Fin 5), [n 0,n 1,n 2,n 3,n 4][a.val]! = n a := by
  change ∀ (n : Fin 5 → ℕ) (a : Fin 5), [n 0,n 1,n 2,n 3,n 4][a.val]! = n a
  intro n a
  fin_cases a <;> rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem two_single_join :
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let smallCutRaw (n : List Nat) (j t x y z w : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! - max (if t=2 then x*y else 0)
      (if r=2 then z*w else 0) + fee t x y + fee r z w +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  ∀ (n : Fin 5 → ℕ) (j : Fin 5) (x y z w : ℕ)
    (hpos : ∀ i, 0 < n i) (hn : n 0 + n 1 + n 2 + n 3 + n 4 =23)
    (hx : x < n 2) (hy : y < n 3) (hz : z < n (j+2)) (hw : w < n (j+3))
    (C : Fin 5 → ℕ)
    (hC : ∀ t,
      let r := (t.val+5-j.val)%5
      C t ≤ n t*n (t+1) -
         max (if t=2 then x*y else 0) (if t=j+2 then z*w else 0) +
      fee t.val x y + fee r z w +
      (if j≠0 ∧ cutClass t 0 = cutClass t j then 1 else 0)), ∃ t, C t ≤ 24 := by
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let smallCutRaw (n : List Nat) (j t x y z w : Nat) : Nat :=
    let r := (t+5-j)%5
    n[t]! * n[(t+1)%5]! - max (if t=2 then x*y else 0)
      (if r=2 then z*w else 0) + fee t x y + fee r z w +
      (if j≠0 ∧ sepColor t 0 = sepColor t j then 1 else 0)
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  change ∀ (n : Fin 5 → ℕ) (j : Fin 5) (x y z w : ℕ)
    (hpos : ∀ i, 0 < n i) (hn : n 0 + n 1 + n 2 + n 3 + n 4 =23)
    (hx : x < n 2) (hy : y < n 3) (hz : z < n (j+2)) (hw : w < n (j+3))
    (C : Fin 5 → ℕ)
    (hC : ∀ t,
      let r := (t.val+5-j.val)%5
      C t ≤ n t*n (t+1) -
         max (if t=2 then x*y else 0) (if t=j+2 then z*w else 0) +
      fee t.val x y + fee r z w +
      (if j≠0 ∧ cutClass t 0 = cutClass t j then 1 else 0)), ∃ t, C t ≤ 24
  intro n j x y z w hpos hn hx hy hz hw C hC
  have two_single_arithmetic : ∀ (a b c d e j x y z w : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hS : a+b+c+d+e=23) (hj : j < 5), let n := [a,b,c,d,e]
    x < n[2]! → y < n[3]! → z < n[(j+2)%5]! → w < n[(j+3)%5]! →
    ∃ t < 5, smallCutRaw n j t x y z w ≤ 24 := @PackedSmallCuts.two_single_arithmetic
  have wIdx : ∀ a : Fin 5,
    (a+1 : Fin 5).val=(a.val+1)%5 ∧
    (a+2 : Fin 5).val=(a.val+2)%5 ∧
    (a+3 : Fin 5).val=(a.val+3)%5 := @PackedSmallCuts.wIdx
  have wRel : ∀ t j : Fin 5, (t.val+5-j.val)%5 = 2 ↔ t=j+2 := @PackedSmallCuts.wRel
  have listIdx : ∀ (n : Fin 5 → ℕ) (a : Fin 5), [n 0,n 1,n 2,n 3,n 4][a.val]! = n a := @PackedSmallCuts.listIdx
  have hZ : z < [n 0,n 1,n 2,n 3,n 4][(j.val+2)%5]! := by
    rwa [← (wIdx j).2.1,listIdx]
  have hW : w < [n 0,n 1,n 2,n 3,n 4][(j.val+3)%5]! := by
    rwa [← (wIdx j).2.2,listIdx]
  obtain ⟨t,ht,hupper⟩ := two_single_arithmetic _ _ _ _ _ j.val x y z w
    (hpos 0) (hpos 1) (hpos 2) (hpos 3) (hpos 4) hn j.isLt hx hy hZ hW
  let T : Fin 5 := ⟨t,ht⟩
  refine ⟨T,(hC T).trans ?_⟩
  have ht0 : t=2 ↔ T=(2:Fin 5) := by
    constructor
    · exact fun h => Fin.ext h
    · exact congrArg Fin.val
  have hj0 : j.val ≠ 0 ↔ j ≠ 0 := by
    constructor <;> intro h h'
    · exact h (congrArg Fin.val h')
    · exact h (Fin.ext h')
  change smallCutRaw [n 0,n 1,n 2,n 3,n 4] j.val T.val x y z w ≤ 24 at hupper
  unfold smallCutRaw at hupper
  dsimp only at hupper
  rw [← (wIdx T).1, listIdx, listIdx] at hupper
  have ht0' : T.val=2 ↔ T=(2:Fin 5) := ht0
  simp only [ht0', hj0, wRel T j] at hupper
  exact hupper

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem profile_sum23 :
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (tag : V → Option (Fin 5)) (s q : V) (hsq : s ≠ q)
    (h25 : Fintype.card V = 25)
    (hN : ∀ v, tag v=none ↔ v=s ∨ v=q), ∑ i : Fin 5, (univ.filter fun v => tag v = some i).card = 23 := by
  change ∀ {V : Type} [Fintype V] [DecidableEq V]
    (tag : V → Option (Fin 5)) (s q : V) (hsq : s ≠ q)
    (h25 : Fintype.card V = 25)
    (hN : ∀ v, tag v=none ↔ v=s ∨ v=q), ∑ i : Fin 5, (univ.filter fun v => tag v = some i).card = 23
  intro V _ _ tag s q hsq h25 hN
  classical
  let tt := (univ : Finset (Fin 5)).image Option.some
  have he : (univ : Finset V).filter (fun v => tag v ∈ tt) = (univ.erase s).erase q := by
    ext v
    simp only [tt,mem_filter,mem_univ,true_and,mem_image,mem_erase]
    cases hv : tag v with
    | none =>
      obtain h | h := (hN v).mp hv <;> simp [h]
    | some k =>
      have hv' : ¬(v=s ∨ v=q) := fun h => by simpa [hv] using (hN v).mpr h
      have hvs : v ≠ s := fun h => hv' (Or.inl h)
      have hvq : v ≠ q := fun h => hv' (Or.inr h)
      simp [hvs,hvq]
  have hF := sum_card_fiberwise_eq_card_filter (univ : Finset V) tt tag
  dsimp only [tt] at hF
  rw [sum_image (fun a _ b _ h => Option.some.inj h), he] at hF
  rw [card_erase_of_mem (by simp [hsq.symm]),card_erase_of_mem (mem_univ s),card_univ,h25] at hF
  exact hF

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem labeled_two_single_exists :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  let profileColor {V : Type} [DecidableEq V] (tag : V → Option (Fin 5))
      (s : V) (j t : Fin 5) (v : V) : Bool :=
    match tag v with
    | some i => cutClass t i
    | none => if v=s then !cutClass t 0 else !cutClass t j
  ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j : Fin 5)
    (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (hNone : ∀ x, tag x = none ↔ x=s ∨ x=q)
    (hDD : ∀ {x y i k}, A x y → tag x = some i → tag y = some k → cycleAdj i k)
    (hSD : ∀ {x k}, A s x → tag x = some k → ¬cycleAdj 0 k)
    (hQD : ∀ {x k}, A q x → tag x = some k → ¬cycleAdj j k)
    (hSS : A s q → j ≠ 0)
    (rep : Fin 5 → V) (hrep : ∀ i, tag (rep i)=some i)
    (hsrep : ∀ i, i ≠ 0 → ¬ A s (rep i))
    (hqrep : ∀ i, i ≠ j → ¬ A q (rep i))
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24 := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let sepColor (t k : Nat) : Bool :=
    (k+5-t)%5 == 2 || (k+5-t)%5 == 4
  let fee (r l q : Nat) : Nat := if r=2 then 0 else if r<2 then l else q
  let cutClass (t i : Fin 5) : Bool := sepColor t.val i.val
  let profileColor {V : Type} [DecidableEq V] (tag : V → Option (Fin 5))
      (s : V) (j t : Fin 5) (v : V) : Bool :=
    match tag v with
    | some i => cutClass t i
    | none => if v=s then !cutClass t 0 else !cutClass t j
  change ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j : Fin 5)
    (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (hNone : ∀ x, tag x = none ↔ x=s ∨ x=q)
    (hDD : ∀ {x y i k}, A x y → tag x = some i → tag y = some k → cycleAdj i k)
    (hSD : ∀ {x k}, A s x → tag x = some k → ¬cycleAdj 0 k)
    (hQD : ∀ {x k}, A q x → tag x = some k → ¬cycleAdj j k)
    (hSS : A s q → j ≠ 0)
    (rep : Fin 5 → V) (hrep : ∀ i, tag (rep i)=some i)
    (hsrep : ∀ i, i ≠ 0 → ¬ A s (rep i))
    (hqrep : ∀ i, i ≠ j → ¬ A q (rep i))
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24
  intro V E _ _ _ A _ symm anti tag s q j hne h25 hNone hDD hSD hQD hSS rep hrep hsrep hqrep edges u v hA hI
  have two_single_cut_graph : ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j t : Fin 5)
    (hne : s ≠ q) (hs : tag s = none) (hq : tag q = none)
    (hNone : ∀ x, tag x = none → x=s ∨ x=q)
    (hDD : ∀ {x y i k}, A x y → tag x = some i → tag y = some k → cycleAdj i k)
    (hSD : ∀ {x k}, A s x → tag x = some k → ¬cycleAdj 0 k)
    (hQD : ∀ {x k}, A q x → tag x = some k → ¬cycleAdj j k)
    (hSS : A s q → j ≠ 0)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), let D : Fin 5 → Finset V := fun i => univ.filter fun w => tag w=some i
    let B : V → Fin 5 → Finset V := fun w i => (D i).filter (A w)
    let c := profileColor tag s j t
    let r := (t.val+5-j.val)%5
    (edges.filter fun e => c (u e) = c (v e)).card ≤
      (D t).card*(D (t+1)).card -
         max (if t=2 then (B s t).card*(B s (t+1)).card else 0)
             (if t=j+2 then (B q t).card*(B q (t+1)).card else 0) +
      fee t.val (B s 2).card (B s 3).card +
      fee r (B q (j+2)).card (B q (j+3)).card +
      (if j≠0 ∧ cutClass t 0 = cutClass t j then 1 else 0) := @PackedSmallCuts.two_single_cut_graph
  have two_single_join : ∀ (n : Fin 5 → ℕ) (j : Fin 5) (x y z w : ℕ)
    (hpos : ∀ i, 0 < n i) (hn : n 0 + n 1 + n 2 + n 3 + n 4 =23)
    (hx : x < n 2) (hy : y < n 3) (hz : z < n (j+2)) (hw : w < n (j+3))
    (C : Fin 5 → ℕ)
    (hC : ∀ t,
      let r := (t.val+5-j.val)%5
      C t ≤ n t*n (t+1) -
         max (if t=2 then x*y else 0) (if t=j+2 then z*w else 0) +
      fee t.val x y + fee r z w +
      (if j≠0 ∧ cutClass t 0 = cutClass t j then 1 else 0)), ∃ t, C t ≤ 24 := @PackedSmallCuts.two_single_join
  have profile_sum23 : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (tag : V → Option (Fin 5)) (s q : V) (hsq : s ≠ q)
    (h25 : Fintype.card V = 25)
    (hN : ∀ v, tag v=none ↔ v=s ∨ v=q), ∑ i : Fin 5, (univ.filter fun v => tag v = some i).card = 23 := @PackedSmallCuts.profile_sum23
  let D : Fin 5 → Finset V := fun i => univ.filter fun w => tag w=some i
  let B : V → Fin 5 → Finset V := fun w i => (D i).filter (A w)
  let n := fun i => (D i).card
  have hRep (i : Fin 5) : rep i ∈ D i := mem_filter.mpr ⟨mem_univ _,hrep i⟩
  have hPos (i : Fin 5) : 0 < n i := card_pos.mpr ⟨_,hRep i⟩
  have hN : n 0 + n 1 + n 2 + n 3 + n 4 = 23 := by
    have h : ∑ i, n i = 23 := profile_sum23 tag s q hne h25 hNone
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
    change n 0 + (n 1 + (n 2 + (n 3 + (n 4 + 0)))) = 23 at h
    omega
  have hB (w : V) (i : Fin 5) (h : ¬ A w (rep i)) : (B w i).card < n i := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro e
    have hm := (mem_filter.mp (e.symm ▸ hRep i)).2
    exact h hm
  have a2 : ∀ a : Fin 5, a+2 ≠ a := by decide +kernel +revert
  have a3 : ∀ a : Fin 5, a+3 ≠ a := by decide +kernel +revert
  let C (t : Fin 5) := (edges.filter fun e => profileColor tag s j t (u e) =
      profileColor tag s j t (v e)).card
  obtain ⟨t,ht⟩ := two_single_join n j (B s 2).card (B s 3).card (B q (j+2)).card (B q (j+3)).card
    hPos hN (hB s 2 (hsrep _ (by decide))) (hB s 3 (hsrep _ (by decide)))
    (hB q _ (hqrep _ (a2 j))) (hB q _ (hqrep _ (a3 j))) C (by
    intro t
    have h := two_single_cut_graph A symm anti tag s q j t hne
      ((hNone s).mpr (Or.inl rfl)) ((hNone q).mpr (Or.inr rfl))
      (fun x => (hNone x).mp) hDD hSD hQD hSS edges u v hA hI
    change C t ≤ _ at h
    change C t ≤ _
    have m1 : ∀ a : Fin 5, a+2+1=a+3 := by decide +kernel +revert
    have the1 : (if t=2 then (B s t).card*(B s (t+1)).card else 0) =
          if t=2 then (B s 2).card*(B s 3).card else 0 := by
      split <;> rename_i e
      · subst t; rfl
      · simp
    have the2 : (if t=j+2 then (B q t).card*(B q (t+1)).card else 0) =
          if t=j+2 then (B q (j+2)).card*(B q (j+3)).card else 0 := by
      split <;> rename_i e
      · subst t; simp [m1]
      · simp
    rw [the1,the2] at h
    exact h)
  exact ⟨_,ht⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem two_single_cycle_cut :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j : Fin 5)
    (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (hNone : ∀ x, tag x = none ↔ x=s ∨ x=q)
    (rep : Fin 5 → V) (hrep : ∀ i, tag (rep i)=some i)
    (sigS : ∀ i, A s (rep i) ↔ i=0)
    (sigQ : ∀ i, A q (rep i) ↔ i=j)
    (sigD : ∀ {x k}, tag x=some k → ∀ i, A x (rep i) ↔ cycleAdj k i)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24 := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  change ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j : Fin 5)
    (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (hNone : ∀ x, tag x = none ↔ x=s ∨ x=q)
    (rep : Fin 5 → V) (hrep : ∀ i, tag (rep i)=some i)
    (sigS : ∀ i, A s (rep i) ↔ i=0)
    (sigQ : ∀ i, A q (rep i) ↔ i=j)
    (sigD : ∀ {x k}, tag x=some k → ∀ i, A x (rep i) ↔ cycleAdj k i)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24
  intro V E _ _ _ A _ symm anti tag s q j hne h25 hNone rep hrep sigS sigQ sigD edges u v hA hI
  have disjoint_double_iff : ∀ i j : Fin 5,
    (∀ k, ¬(doubleSig i k = true ∧ doubleSig j k = true)) ↔ cycleAdj i j := @PackedSmallCuts.disjoint_double_iff
  have disjoint_single_double_iff : ∀ i j : Fin 5,
    (∀ k, ¬(singleSig i k = true ∧ doubleSig j k = true)) ↔ ¬ cycleAdj i j := @PackedSmallCuts.disjoint_single_double_iff
  have labeled_two_single_exists : ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j : Fin 5)
    (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (hNone : ∀ x, tag x = none ↔ x=s ∨ x=q)
    (hDD : ∀ {x y i k}, A x y → tag x = some i → tag y = some k → cycleAdj i k)
    (hSD : ∀ {x k}, A s x → tag x = some k → ¬cycleAdj 0 k)
    (hQD : ∀ {x k}, A q x → tag x = some k → ¬cycleAdj j k)
    (hSS : A s q → j ≠ 0)
    (rep : Fin 5 → V) (hrep : ∀ i, tag (rep i)=some i)
    (hsrep : ∀ i, i ≠ 0 → ¬ A s (rep i))
    (hqrep : ∀ i, i ≠ j → ¬ A q (rep i))
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24 := @PackedSmallCuts.labeled_two_single_exists
  apply labeled_two_single_exists A symm anti tag s q j hne h25 hNone
    _ _ _ _ rep hrep _ _ edges u v hA hI
  · intro x y i k h hx hy
    apply (disjoint_double_iff i k).mp
    intro a ha
    have hi : cycleAdj i a := by simpa [doubleSig] using ha.1
    have hk : cycleAdj k a := by simpa [doubleSig] using ha.2
    exact anti h ((sigD hy a).mpr hk) ((sigD hx a).mpr hi)
  · intro x i h hx
    apply (disjoint_single_double_iff 0 i).mp
    intro a ha
    have h0 : a=0 := by simpa [singleSig] using ha.1
    have hi : cycleAdj i a := by simpa [doubleSig] using ha.2
    exact anti h ((sigD hx a).mpr hi) ((sigS a).mpr h0)
  · intro x i h hx
    apply (disjoint_single_double_iff j i).mp
    intro a ha
    have hj : a=j := by simpa [singleSig] using ha.1
    have hi : cycleAdj i a := by simpa [doubleSig] using ha.2
    exact anti h ((sigD hx a).mpr hi) ((sigQ a).mpr hj)
  · intro h hj
    exact anti h ((sigQ 0).mpr hj.symm) ((sigS 0).mpr rfl)
  · intro i h
    exact fun ha => h ((sigS i).mp ha)
  · intro i h
    exact fun ha => h ((sigQ i).mp ha)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem distinct_double_masks :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  ∀ a b : Fin 5, doubleSig a=doubleSig b → a=b := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  change ∀ a b : Fin 5, doubleSig a=doubleSig b → a=b
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem distinct_single_double :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  ∀ a b : Fin 5, singleSig a ≠ doubleSig b := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  change ∀ a b : Fin 5, singleSig a ≠ doubleSig b
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem rotation_edge :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  ∀ a i j : Fin 5, cycleAdj (a+i) (a+j) ↔ cycleAdj i j := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  change ∀ a i j : Fin 5, cycleAdj (a+i) (a+j) ↔ cycleAdj i j
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem rotation_anchors :
  ∀ a i j : Fin 5, a+i=j ↔ i=j-a := by
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem chord_common :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  ∀ i j : Fin 5, i ≠ j → ¬cycleAdj i j →
    ∃ a, cycleAdj i a ∧ cycleAdj j a := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  change ∀ i j : Fin 5, i ≠ j → ¬cycleAdj i j →
    ∃ a, cycleAdj i a ∧ cycleAdj j a
  decide +kernel +revert

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem cycle_rep_double :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let DoubleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ cycleAdj a i
  ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (rep : Fin 5 → V) (hr : ∀ i, A (rep i) (rep (i+1))), ∀ i, DoubleAt A rep (rep i) i := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let DoubleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ cycleAdj a i
  change ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (rep : Fin 5 → V) (hr : ∀ i, A (rep i) (rep (i+1))), ∀ i, DoubleAt A rep (rep i) i
  intro V A symm anti rep hr
  have chord_common : ∀ i j : Fin 5, i ≠ j → ¬cycleAdj i j →
    ∃ a, cycleAdj i a ∧ cycleAdj j a := @PackedSmallCuts.chord_common
  have hAdj (i j : Fin 5) (h : cycleAdj i j) : A (rep i) (rep j) := by
    rcases h with he | he
    · exact he ▸ hr i
    · exact symm (he ▸ hr j)
  intro i j
  refine ⟨?_,hAdj _ _⟩
  intro h
  by_contra! hne
  by_cases hS : i=j
  · subst j
    exact anti h h h
  · obtain ⟨a,hai,haj⟩ := chord_common i j hS hne
    exact anti h (hAdj _ _ haj) (hAdj _ _ hai)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem dominating_two_singles :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  let DoubleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ cycleAdj a i
  ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (s q : V) (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (old : Fin 5 → V) (hr : ∀ i, A (old i) (old (i+1)))
    (hDom : ∀ x, ∃ i, A x (old i))
    (hTwo : ∀ x, (∃ i, SingleAt A old x i) ↔ x=s ∨ x=q)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24 := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  let DoubleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ cycleAdj a i
  change ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (s q : V) (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (old : Fin 5 → V) (hr : ∀ i, A (old i) (old (i+1)))
    (hDom : ∀ x, ∃ i, A x (old i))
    (hTwo : ∀ x, (∃ i, SingleAt A old x i) ↔ x=s ∨ x=q)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24
  intro V E _ _ _ A _ symm anti s q hne h25 old hr hDom hTwo edges u v hA hI
  have classify_neighbors : ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (v : Fin 5 → V) (hc : ∀ i, A (v i) (v (i+1))) (x : V)
    (hx : ∃ i, A x (v i)), (∃ i, ∀ j, A x (v j) ↔ j=i) ∨
    (∃ i, ∀ j, A x (v j) ↔ cycleAdj i j) := @PackedSmallCuts.classify_neighbors
  have two_single_cycle_cut : ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (s q : V) (j : Fin 5)
    (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (hNone : ∀ x, tag x = none ↔ x=s ∨ x=q)
    (rep : Fin 5 → V) (hrep : ∀ i, tag (rep i)=some i)
    (sigS : ∀ i, A s (rep i) ↔ i=0)
    (sigQ : ∀ i, A q (rep i) ↔ i=j)
    (sigD : ∀ {x k}, tag x=some k → ∀ i, A x (rep i) ↔ cycleAdj k i)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24 := @PackedSmallCuts.two_single_cycle_cut
  have distinct_double_masks : ∀ a b : Fin 5, doubleSig a=doubleSig b → a=b := @PackedSmallCuts.distinct_double_masks
  have distinct_single_double : ∀ a b : Fin 5, singleSig a ≠ doubleSig b := @PackedSmallCuts.distinct_single_double
  have rotation_anchors : ∀ a i j : Fin 5, a+i=j ↔ i=j-a := @PackedSmallCuts.rotation_anchors
  have cycle_rep_double : ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (rep : Fin 5 → V) (hr : ∀ i, A (rep i) (rep (i+1))), ∀ i, DoubleAt A rep (rep i) i := @PackedSmallCuts.cycle_rep_double
  classical
  obtain ⟨a,ha⟩ := (hTwo s).mpr (Or.inl rfl)
  obtain ⟨b,hb⟩ := (hTwo q).mpr (Or.inr rfl)
  let rep (i : Fin 5) := old (a+i)
  have hS : SingleAt A rep s 0 := by
    intro i
    simpa [rep,rotation_anchors] using ha (a+i)
  have hQ : SingleAt A rep q (b-a) := by
    intro i
    simpa [rep,rotation_anchors] using hb (a+i)
  have hc : ∀ i, A (rep i) (rep (i+1)) := by
    intro i
    simpa [rep,add_assoc] using hr (a+i)
  have hD (x : V) : ∃ i, A x (rep i) := by
    obtain ⟨i,hi⟩ := hDom x
    have he : ∀ a i : Fin 5, a+(i-a)=i := by decide +kernel +revert
    exact ⟨i-a,by simpa [rep,he] using hi⟩
  have hTwo' (x : V) : (∃ i, SingleAt A rep x i) ↔ x=s ∨ x=q := by
    constructor
    · rintro ⟨i,hi⟩
      apply (hTwo x).mp
      refine ⟨a+i,fun k => ?_⟩
      have he : ∀ a k : Fin 5, a+(k-a)=k := by decide +kernel +revert
      have heq : ∀ a k i : Fin 5, k-a=i ↔ k=a+i := by decide +kernel +revert
      simpa [rep,he,heq] using hi (k-a)
    · rintro (rfl | rfl)
      · exact ⟨_,hS⟩
      · exact ⟨_,hQ⟩
  have hdis (x : V) (i k : Fin 5) (hs : SingleAt A rep x i)
      (hd : DoubleAt A rep x k) : False := by
    apply distinct_single_double i k
    funext v'
    have ee := (hs v').symm.trans (hd v')
    exact decide_eq_decide.mpr ee
  have huniq (x : V) (i k : Fin 5) (h₁ : DoubleAt A rep x i)
      (h₂ : DoubleAt A rep x k) : i=k := by
    apply distinct_double_masks
    funext v'
    exact decide_eq_decide.mpr ((h₁ v').symm.trans (h₂ v'))
  let tag (x : V) : Option (Fin 5) :=
    if hd : ∃ i, DoubleAt A rep x i then some (Classical.choose hd) else none
  have tSpec (x : V) (i : Fin 5) : tag x=some i ↔ DoubleAt A rep x i := by
    unfold tag
    split
    · rename_i hd
      constructor
      · intro h
        rw [← Option.some.inj h]
        exact Classical.choose_spec hd
      · intro h
        rw [huniq x _ _ (Classical.choose_spec hd) h]
    · rename_i hd
      exact iff_of_false (by simp) (fun h => hd ⟨i,h⟩)
  have tNone (x : V) : tag x=none ↔ x=s ∨ x=q := by
    rw [← hTwo']
    constructor
    · intro hn
      rcases classify_neighbors A symm anti rep hc x (hD x) with hh | ⟨i,hi⟩
      · exact hh
      · have := (tSpec x i).mpr hi
        simp [hn] at this
    · rintro ⟨i,hi⟩
      unfold tag
      split
      · rename_i h
        obtain ⟨k,hk⟩ := h
        exact (hdis x i k hi hk).elim
      · rfl
  exact two_single_cycle_cut A symm anti tag s q (b-a) hne h25 tNone rep
    (fun i => (tSpec (rep i) i).mpr (cycle_rep_double A symm anti rep hc i))
    hS hQ (fun {x k} h => (tSpec x k).mp h) edges u v hA hI

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem iff_unique :
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  ∀ {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V), (∃ i, SingleAt A rep x i) ↔ (∃! i, A x (rep i)) := by
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  change ∀ {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V), (∃ i, SingleAt A rep x i) ↔ (∃! i, A x (rep i))
  intro V A rep x
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(hi i).mpr rfl,fun j => (hi j).mp⟩
  · rintro ⟨i,hi,hu⟩
    exact ⟨i,fun j => ⟨hu j,fun h => h.symm ▸ hi⟩⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem same_side_sympair :
  ∀ {V : Type} (S : Finset V) (a b : V), (∀ x ∈ s(a,b), ∀ y ∈ s(a,b), (x∈S ↔ y∈S)) ↔ (a∈S ↔ b∈S) := by
  change ∀ {V : Type} (S : Finset V) (a b : V), (∀ x ∈ s(a,b), ∀ y ∈ s(a,b), (x∈S ↔ y∈S)) ↔ (a∈S ↔ b∈S)
  intro V S a b
  constructor
  · intro h
    exact h a (Sym2.mem_iff.mpr (Or.inl rfl)) b (Sym2.mem_iff.mpr (Or.inr rfl))
  · intro h x hx y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem two_single_official_cut :
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 5 → Fin 25)
    (cycle : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i))
    (p q : Fin 25) (hpq : p ≠ q)
    (exceptions : ∀ x, (∃! i, G.Adj x (v i)) ↔ x=p ∨ x=q), ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 24 := by
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  change ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 5 → Fin 25)
    (cycle : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i))
    (p q : Fin 25) (hpq : p ≠ q)
    (exceptions : ∀ x, (∃! i, G.Adj x (v i)) ↔ x=p ∨ x=q), ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 24
  intro G _ tri v cycle dom p q hpq exceptions
  have dominating_two_singles : ∀ {V E : Type}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (A : V → V → Prop) [DecidableRel A]
    (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (s q : V) (hne : s ≠ q) (h25 : Fintype.card V = 25)
    (old : Fin 5 → V) (hr : ∀ i, A (old i) (old (i+1)))
    (hDom : ∀ x, ∃ i, A x (old i))
    (hTwo : ∀ x, (∃ i, SingleAt A old x i) ↔ x=s ∨ x=q)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e))
    (hI : ∀ e ∈ edges, ∀ f ∈ edges,
      ((u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f)) → e = f), ∃ col : V → Bool, (edges.filter fun e => col (u e) = col (v e)).card ≤ 24 := @PackedSmallCuts.dominating_two_singles
  have iff_unique : ∀ {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V), (∃ i, SingleAt A rep x i) ↔ (∃! i, A x (rep i)) := @PackedSmallCuts.iff_unique
  have same_side_sympair : ∀ {V : Type} (S : Finset V) (a b : V), (∀ x ∈ s(a,b), ∀ y ∈ s(a,b), (x∈S ↔ y∈S)) ↔ (a∈S ↔ b∈S) := @PackedSmallCuts.same_side_sympair
  classical
  let E : Finset (Fin 25 × Fin 25) := univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2
  have eu (e : Fin 25 × Fin 25) (he : e ∈ E) : e.1 < e.2 ∧ G.Adj e.1 e.2 :=
    (mem_filter.mp he).2
  have hInject (a : Fin 25 × Fin 25) (ha : a ∈ E)
      (b : Fin 25 × Fin 25) (hb : b ∈ E) :
      (a.1=b.1 ∧ a.2=b.2) ∨ (a.1=b.2 ∧ a.2=b.1) → a=b := by
    rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact Prod.ext h₁ h₂
    · have ha' := (eu a ha).1
      have hb' := (eu b hb).1
      rw [h₁,h₂] at ha'
      exact (lt_asymm ha' hb').elim
  obtain ⟨f,hf⟩ := dominating_two_singles G.Adj (fun h => h.symm)
    (fun hx hy hz => tri _ (is3Clique_triple_iff.mpr ⟨hx,hz,hy⟩))
    p q hpq (by decide) v cycle dom
    (fun x => (iff_unique G.Adj v x).trans (exceptions x))
    E Prod.fst Prod.snd (fun e he => (eu e he).2) hInject
  let S := univ.filter fun x => f x = true
  let F : Finset (Fin 25 × Fin 25) := E.filter fun e => f e.1 = f e.2
  let pair (e : Fin 25 × Fin 25) := s(e.1,e.2)
  have hIm : F.image pair =
      G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S)) := by
    ext z
    induction z using Sym2.ind with
    | h a b =>
      simp only [F, mem_image, mem_filter, mem_edgeFinset, mem_edgeSet, same_side_sympair]
      have hc : (a ∈ S ↔ b ∈ S) ↔ f a = f b := by
        cases aa : f a <;> cases bb : f b <;> simp [S,aa,bb]
      rw [hc]
      constructor
      · rintro ⟨e,⟨he,hec⟩,hpair⟩
        rcases Sym2.eq_iff.mp hpair with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · simpa [h₁,h₂] using And.intro (eu e he).2 hec
        · simpa [h₁,h₂] using And.intro (eu e he).2.symm hec.symm
      · rintro ⟨hab,hc⟩
        rcases lt_or_gt_of_ne (G.ne_of_adj hab) with h | h
        · exact ⟨(a,b),⟨mem_filter.mpr ⟨mem_univ _,h,hab⟩,hc⟩,rfl⟩
        · exact ⟨(b,a),⟨mem_filter.mpr ⟨mem_univ _,h,hab.symm⟩,hc.symm⟩,Sym2.eq_swap⟩
  exact ⟨S,by rw [←hIm]; exact (card_image_le).trans hf⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem remove_two_from_residual :
  let DomCycle (G : SimpleGraph (Fin 25)) (v : Fin 5 → Fin 25) : Prop :=
    (∀ i, G.Adj (v i) (v (i+1))) ∧ (∀ x, ∃ i, G.Adj x (v i))
  let HasTwo (G : SimpleGraph (Fin 25)) : Prop :=
    ∃ (v : Fin 5 → Fin 25) (p q : Fin 25),
      DomCycle G v ∧ p ≠ q ∧ (∀ x, (∃! i, G.Adj x (v i)) ↔ x=p ∨ x=q)
  let SmallerCut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Prop :=
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 25
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (rest : ¬HasTwo G → SmallerCut G), SmallerCut G := by
  let DomCycle (G : SimpleGraph (Fin 25)) (v : Fin 5 → Fin 25) : Prop :=
    (∀ i, G.Adj (v i) (v (i+1))) ∧ (∀ x, ∃ i, G.Adj x (v i))
  let HasTwo (G : SimpleGraph (Fin 25)) : Prop :=
    ∃ (v : Fin 5 → Fin 25) (p q : Fin 25),
      DomCycle G v ∧ p ≠ q ∧ (∀ x, (∃! i, G.Adj x (v i)) ↔ x=p ∨ x=q)
  let SmallerCut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Prop :=
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 25
  change ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (rest : ¬HasTwo G → SmallerCut G), SmallerCut G
  intro G _ tri rest
  have two_single_official_cut : ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 5 → Fin 25)
    (cycle : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i))
    (p q : Fin 25) (hpq : p ≠ q)
    (exceptions : ∀ x, (∃! i, G.Adj x (v i)) ↔ x=p ∨ x=q), ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 24 := @PackedSmallCuts.two_single_official_cut
  classical
  by_cases h : HasTwo G
  · obtain ⟨v,p,q,hv,hpq,ex⟩ := h
    obtain ⟨S,hs⟩ := two_single_official_cut G tri v hv.1 hv.2 p q hpq ex
    exact ⟨S,hs.trans (by decide)⟩
  · exact rest h

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem small_single_labeled :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  let dblLabel (i : Fin 5) (b : Bool) : Fin 8 :=
    if i=0 then 0 else if i=1 then 1 else if i=2 then (if b then 5 else 2)
    else if i=3 then (if b then 3 else 6) else 7
  ∀ {V E : Type}
    (A : V → V → Prop) (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5))
    (hSingle : ∀ x y, tag x=none → tag y=none → x=y)
    (hDD : ∀ {x y i j}, A x y → tag x=some i → tag y=some j → cycleAdj i j)
    (hSD : ∀ {x y j}, A x y → tag x=none → tag y=some j → ¬ cycleAdj 0 j)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24 := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let cutColor (j : Fin 10) (a : Fin 8) : Bool :=
    if j.val < 2 then a.val % 2 == 0
    else let i := (a.val + (j.val - 2)) % 8; i == 0 || i == 2 || i == 3 || i == 5
  let signatureCenter (a : Fin 8) : Fin 5 :=
    if a=0 then 0 else if a=1 then 1 else if a=2 ∨ a=5 then 2 else
    if a=3 ∨ a=6 then 3 else if a=7 then 4 else 0
  let oneSingleAllowed (a b : Fin 8) : Prop :=
    if a=4 then b=0 ∨ b=3 ∨ b=5
    else if b=4 then a=0 ∨ a=3 ∨ a=5
    else (signatureCenter a + 1 = signatureCenter b ∨
          signatureCenter b + 1 = signatureCenter a) ∧
          ¬(a=3 ∧ b=5) ∧ ¬(a=5 ∧ b=3)
  letI __inst9 (a b : Fin 8) : Decidable (oneSingleAllowed a b) := by
    unfold oneSingleAllowed
    infer_instance
  let dblLabel (i : Fin 5) (b : Bool) : Fin 8 :=
    if i=0 then 0 else if i=1 then 1 else if i=2 then (if b then 5 else 2)
    else if i=3 then (if b then 3 else 6) else 7
  change ∀ {V E : Type}
    (A : V → V → Prop) (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5))
    (hSingle : ∀ x y, tag x=none → tag y=none → x=y)
    (hDD : ∀ {x y i j}, A x y → tag x=some i → tag y=some j → cycleAdj i j)
    (hSD : ∀ {x y j}, A x y → tag x=none → tag y=some j → ¬ cycleAdj 0 j)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24
  intro V E A symm anti tag hSingle hDD hSD edges u v hA hm
  have one_single_cut24 : ∀ {ι : Type} (E : Finset ι) (left right : ι → Fin 8)
    (hm : E.card ≤ 123) (he : ∀ e ∈ E, oneSingleAllowed (left e) (right e)), ∃ j : Fin 10,
      (∑ e ∈ E, if cutColor j (left e) = cutColor j (right e) then (1:ℕ) else 0) ≤ 24 := @PackedSmallCuts.one_single_cut24
  have dbl_dbl_table : ∀ i j (b d : Bool), cycleAdj i j →
    ¬(b=true ∧ d=true) → oneSingleAllowed (dblLabel i b) (dblLabel j d) := @PackedSmallCuts.dbl_dbl_table
  have twin_cut24 : ∀ {V E : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5)) (stem : V) (hst : tag stem = none)
    (hTwin : ∀ s, tag s = none → ∀ t, A s t ↔ A stem t)
    (hDD : ∀ {a b i j}, A a b → tag a = some i → tag b = some j → cycleAdj i j)
    (hSD : ∀ {b j}, A stem b → tag b = some j → ¬ cycleAdj 0 j)
    (edges : Finset E) (u v : E → V)
    (hE : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24 := @PackedSmallCuts.twin_cut24
  classical
  by_cases h : ∃ x, tag x=none
  · obtain ⟨s,hs⟩ := h
    exact twin_cut24 A symm anti tag s hs
      (fun x hx y => by rw [hSingle x s hx hs]) hDD (fun h hy => hSD h hs hy)
      edges u v hA hm
  · let lab (x : V) := dblLabel ((tag x).getD 0) false
    have hR : ∀ e ∈ edges, oneSingleAllowed (lab (u e)) (lab (v e)) := by
      intro e he
      cases hu : tag (u e) with
      | none => exact (h ⟨_,hu⟩).elim
      | some i =>
        cases hv : tag (v e) with
        | none => exact (h ⟨_,hv⟩).elim
        | some j =>
          simpa [lab,hu,hv] using (dbl_dbl_table i j false false (hDD (hA e he) hu hv) (by decide))
    obtain ⟨i,hi⟩ := one_single_cut24 edges (lab ∘ u) (lab ∘ v) hm hR
    exact ⟨cutColor i ∘ lab,hi⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem dominating_small_singles :
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  let DoubleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ cycleAdj a i
  ∀ {V E : Type}
    (A : V → V → Prop) (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (old : Fin 5 → V) (hr : ∀ i, A (old i) (old (i+1)))
    (hDom : ∀ x, ∃ i, A x (old i))
    (hSmall : ∀ x y, (∃ i, SingleAt A old x i) → (∃ i, SingleAt A old y i) → x=y)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24 := by
  let cycleAdj (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
  letI __inst1 (i j : Fin 5) : Decidable (cycleAdj i j) := by
    unfold cycleAdj
    infer_instance
  let singleSig (i j : Fin 5) : Bool := decide (j=i)
  let doubleSig (i j : Fin 5) : Bool := decide (cycleAdj i j)
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  let DoubleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ cycleAdj a i
  change ∀ {V E : Type}
    (A : V → V → Prop) (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (old : Fin 5 → V) (hr : ∀ i, A (old i) (old (i+1)))
    (hDom : ∀ x, ∃ i, A x (old i))
    (hSmall : ∀ x y, (∃ i, SingleAt A old x i) → (∃ i, SingleAt A old y i) → x=y)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24
  intro V E A symm anti old hr hDom hSmall edges u v hA hm
  have disjoint_double_iff : ∀ i j : Fin 5,
    (∀ k, ¬(doubleSig i k = true ∧ doubleSig j k = true)) ↔ cycleAdj i j := @PackedSmallCuts.disjoint_double_iff
  have disjoint_single_double_iff : ∀ i j : Fin 5,
    (∀ k, ¬(singleSig i k = true ∧ doubleSig j k = true)) ↔ ¬ cycleAdj i j := @PackedSmallCuts.disjoint_single_double_iff
  have classify_neighbors : ∀ {V : Type} (A : V → V → Prop)
    (symm : ∀ {x y}, A x y → A y x)
    (noTriangle : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (v : Fin 5 → V) (hc : ∀ i, A (v i) (v (i+1))) (x : V)
    (hx : ∃ i, A x (v i)), (∃ i, ∀ j, A x (v j) ↔ j=i) ∨
    (∃ i, ∀ j, A x (v j) ↔ cycleAdj i j) := @PackedSmallCuts.classify_neighbors
  have rotation_anchors : ∀ a i j : Fin 5, a+i=j ↔ i=j-a := @PackedSmallCuts.rotation_anchors
  have small_single_labeled : ∀ {V E : Type}
    (A : V → V → Prop) (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (tag : V → Option (Fin 5))
    (hSingle : ∀ x y, tag x=none → tag y=none → x=y)
    (hDD : ∀ {x y i j}, A x y → tag x=some i → tag y=some j → cycleAdj i j)
    (hSD : ∀ {x y j}, A x y → tag x=none → tag y=some j → ¬ cycleAdj 0 j)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24 := @PackedSmallCuts.small_single_labeled
  classical
  let a : Fin 5 := if h : ∃ i x, SingleAt A old x i then Classical.choose h else 0
  let rep (i : Fin 5) := old (a+i)
  have hrot : ∀ i, a+(i-a)=i := by
    have aux : ∀ a i : Fin 5, a+(i-a)=i := by decide +kernel +revert
    exact aux a
  have hc (i : Fin 5) : A (rep i) (rep (i+1)) := by
    simpa [rep,add_assoc] using hr (a+i)
  have hD (x : V) : ∃ i, A x (rep i) := by
    obtain ⟨i,hi⟩ := hDom x
    exact ⟨i-a,by simpa [rep,hrot] using hi⟩
  have hOld (x : V) (i : Fin 5) (h : SingleAt A rep x i) : SingleAt A old x (a+i) := by
    intro k
    have he : ∀ a k i : Fin 5, k-a=i ↔ k=a+i := by decide +kernel +revert
    simpa [rep,hrot,he] using h (k-a)
  have hAt0 (x : V) (i : Fin 5) (h : SingleAt A rep x i) : SingleAt A rep x 0 := by
    have hex : ∃ i x, SingleAt A old x i := ⟨_,x,hOld x i h⟩
    have ha : ∃ y, SingleAt A old y a := by
      simpa only [a,dif_pos hex] using Classical.choose_spec hex
    obtain ⟨y,hy⟩ := ha
    have hx : x=y := hSmall x y ⟨_,hOld x i h⟩ ⟨_,hy⟩
    intro k
    simpa [rep,hx,rotation_anchors] using hy (a+k)
  let tag (x : V) : Option (Fin 5) :=
    if h : ∃ i, DoubleAt A rep x i then some (Classical.choose h) else none
  have ts (x : V) (i : Fin 5) (h : tag x=some i) : DoubleAt A rep x i := by
    unfold tag at h
    split at h
    · rename_i hd
      rw [←Option.some.inj h]
      exact Classical.choose_spec hd
    · simp at h
  have tn (x : V) (h : tag x=none) : SingleAt A rep x 0 := by
    rcases classify_neighbors A symm anti rep hc x (hD x) with ⟨i,hi⟩ | hd
    · exact hAt0 x i hi
    · change ∃ i, DoubleAt A rep x i at hd
      simp [tag,hd] at h
  apply small_single_labeled A symm anti tag _ _ _ edges u v hA hm
  · intro x y hx hy
    exact hSmall x y ⟨_,hOld x 0 (tn x hx)⟩ ⟨_,hOld y 0 (tn y hy)⟩
  · intro x y i j h hx hy
    apply (disjoint_double_iff i j).mp
    intro k hk
    have hi : cycleAdj i k := by simpa [doubleSig] using hk.1
    have hj : cycleAdj j k := by simpa [doubleSig] using hk.2
    exact anti h ((ts y j hy k).mpr hj) ((ts x i hx k).mpr hi)
  · intro x y i h hx hy
    apply (disjoint_single_double_iff 0 i).mp
    intro k hk
    have h0 : k=0 := by simpa [singleSig] using hk.1
    have hi : cycleAdj i k := by simpa [doubleSig] using hk.2
    exact anti h ((ts y i hy k).mpr hi) ((tn x hx k).mpr h0)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem orderedEdges_mem :
  let orderedEdges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Finset (Fin 25 × Fin 25) :=
    univ.filter fun e => e.1<e.2 ∧ G.Adj e.1 e.2
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (e : Fin 25 × Fin 25) (he : e ∈ orderedEdges G), e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  let orderedEdges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Finset (Fin 25 × Fin 25) :=
    univ.filter fun e => e.1<e.2 ∧ G.Adj e.1 e.2
  change ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (e : Fin 25 × Fin 25) (he : e ∈ orderedEdges G), e.1 < e.2 ∧ G.Adj e.1 e.2
  intro G _ e he
  exact (mem_filter.mp he).2

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem orderedEdges_card :
  let orderedEdges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Finset (Fin 25 × Fin 25) :=
    univ.filter fun e => e.1<e.2 ∧ G.Adj e.1 e.2
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], (orderedEdges G).card = G.edgeFinset.card := by
  let orderedEdges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Finset (Fin 25 × Fin 25) :=
    univ.filter fun e => e.1<e.2 ∧ G.Adj e.1 e.2
  change ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], (orderedEdges G).card = G.edgeFinset.card
  intro G _
  have orderedEdges_mem : ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (e : Fin 25 × Fin 25) (he : e ∈ orderedEdges G), e.1 < e.2 ∧ G.Adj e.1 e.2 := @PackedSmallCuts.orderedEdges_mem
  classical
  let pair (e : Fin 25 × Fin 25) := s(e.1,e.2)
  have hI : Set.InjOn pair (orderedEdges G) := by
    intro a ha b hb hpair
    rcases Sym2.eq_iff.mp hpair with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · have h := (orderedEdges_mem G a ha).1
      rw [h₁,h₂] at h
      exact (lt_asymm h (orderedEdges_mem G b hb).1).elim
  rw [← card_image_of_injOn hI]
  congr 1
  ext z
  induction z using Sym2.ind with
  | h a b =>
    simp only [mem_image,mem_edgeFinset,mem_edgeSet]
    constructor
    · rintro ⟨e,he,hpair⟩
      rcases Sym2.eq_iff.mp hpair with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · simpa [h₁,h₂] using (orderedEdges_mem G e he).2
      · simpa [h₁,h₂] using (orderedEdges_mem G e he).2.symm
    · intro hab
      rcases lt_or_gt_of_ne (G.ne_of_adj hab) with h | h
      · exact ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h,hab⟩,rfl⟩
      · exact ⟨(b,a),mem_filter.mpr ⟨mem_univ _,h,hab.symm⟩,Sym2.eq_swap⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem small_single_official_cut :
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  let orderedEdges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Finset (Fin 25 × Fin 25) :=
    univ.filter fun e => e.1<e.2 ∧ G.Adj e.1 e.2
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 5 → Fin 25)
    (cycle : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i))
    (few : ∀ x y, (∃! i, G.Adj x (v i)) → (∃! i, G.Adj y (v i)) → x=y)
    (hm : G.edgeFinset.card ≤ 123), ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 24 := by
  let SingleAt {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V) (a : Fin 5) :=
    ∀ i, A x (rep i) ↔ i=a
  let orderedEdges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Finset (Fin 25 × Fin 25) :=
    univ.filter fun e => e.1<e.2 ∧ G.Adj e.1 e.2
  change ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 5 → Fin 25)
    (cycle : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i))
    (few : ∀ x y, (∃! i, G.Adj x (v i)) → (∃! i, G.Adj y (v i)) → x=y)
    (hm : G.edgeFinset.card ≤ 123), ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 24
  intro G _ tri v cycle dom few hm
  have iff_unique : ∀ {V : Type} (A : V → V → Prop) (rep : Fin 5 → V) (x : V), (∃ i, SingleAt A rep x i) ↔ (∃! i, A x (rep i)) := @PackedSmallCuts.iff_unique
  have same_side_sympair : ∀ {V : Type} (S : Finset V) (a b : V), (∀ x ∈ s(a,b), ∀ y ∈ s(a,b), (x∈S ↔ y∈S)) ↔ (a∈S ↔ b∈S) := @PackedSmallCuts.same_side_sympair
  have dominating_small_singles : ∀ {V E : Type}
    (A : V → V → Prop) (symm : ∀ {x y}, A x y → A y x)
    (anti : ∀ {x y z}, A x y → A y z → ¬ A x z)
    (old : Fin 5 → V) (hr : ∀ i, A (old i) (old (i+1)))
    (hDom : ∀ x, ∃ i, A x (old i))
    (hSmall : ∀ x y, (∃ i, SingleAt A old x i) → (∃ i, SingleAt A old y i) → x=y)
    (edges : Finset E) (u v : E → V)
    (hA : ∀ e ∈ edges, A (u e) (v e)) (hm : edges.card ≤ 123), ∃ col : V → Bool, (∑ e ∈ edges, if col (u e) = col (v e) then (1:ℕ) else 0) ≤ 24 := @PackedSmallCuts.dominating_small_singles
  have orderedEdges_mem : ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (e : Fin 25 × Fin 25) (he : e ∈ orderedEdges G), e.1 < e.2 ∧ G.Adj e.1 e.2 := @PackedSmallCuts.orderedEdges_mem
  have orderedEdges_card : ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], (orderedEdges G).card = G.edgeFinset.card := @PackedSmallCuts.orderedEdges_card
  classical
  let E := orderedEdges G
  have eu (e : Fin 25 × Fin 25) (he : e ∈ E) : e.1 < e.2 ∧ G.Adj e.1 e.2 :=
    orderedEdges_mem G e he
  have he : E.card ≤ 123 := (orderedEdges_card G).trans_le hm
  obtain ⟨f,hf₀⟩ := dominating_small_singles G.Adj (fun h => h.symm)
    (fun hx hy hz => tri _ (is3Clique_triple_iff.mpr ⟨hx,hz,hy⟩)) v cycle dom
    (fun x y hx hy => few x y ((iff_unique G.Adj v x).mp hx) ((iff_unique G.Adj v y).mp hy))
    E Prod.fst Prod.snd (fun e he => (eu e he).2) he
  have hf : (E.filter fun e => f e.1 = f e.2).card ≤ 24 := by
    simpa [sum_boole] using hf₀
  let S := univ.filter fun x => f x = true
  let F : Finset (Fin 25 × Fin 25) := E.filter fun e => f e.1 = f e.2
  let pair (e : Fin 25 × Fin 25) := s(e.1,e.2)
  have hIm : F.image pair =
      G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S)) := by
    ext z
    induction z using Sym2.ind with
    | h a b =>
      simp only [F, mem_image, mem_filter, mem_edgeFinset, mem_edgeSet, same_side_sympair]
      have hc : (a ∈ S ↔ b ∈ S) ↔ f a = f b := by
        cases aa : f a <;> cases bb : f b <;> simp [S,aa,bb]
      rw [hc]
      constructor
      · rintro ⟨e,⟨he,hec⟩,hpair⟩
        rcases Sym2.eq_iff.mp hpair with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · simpa [h₁,h₂] using And.intro (eu e he).2 hec
        · simpa [h₁,h₂] using And.intro (eu e he).2.symm hec.symm
      · rintro ⟨hab,hc⟩
        rcases lt_or_gt_of_ne (G.ne_of_adj hab) with h | h
        · exact ⟨(a,b),⟨mem_filter.mpr ⟨mem_univ _,h,hab⟩,hc⟩,rfl⟩
        · exact ⟨(b,a),⟨mem_filter.mpr ⟨mem_univ _,h,hab.symm⟩,hc.symm⟩,Sym2.eq_swap⟩
  exact ⟨S,by rw [←hIm]; exact (card_image_le).trans hf⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 60000 in
private theorem bipartize_by_four_or_more :
  let SmallerCut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Prop :=
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 25
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (hm : G.edgeFinset.card ≤ 123)
    (v : Fin 5 → Fin 25) (cycle : ∀ i, G.Adj (v i) (v (i+1)))
    (dom : ∀ x, ∃ i, G.Adj x (v i))
    (no3 : ∀ p q r : Fin 25, p≠q → r≠p → r≠q →
      ¬∀ x, (∃! k,G.Adj x (v k)) ↔ x=p ∨ x=q ∨ x=r)
    (four : (univ.filter (fun x => ∃! k,G.Adj x (v k))).card = 4 → SmallerCut G)
    (five : 5 ≤ (univ.filter (fun x => ∃! k,G.Adj x (v k))).card → SmallerCut G), SmallerCut G := by
  let SmallerCut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] : Prop :=
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 25
  change ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (hm : G.edgeFinset.card ≤ 123)
    (v : Fin 5 → Fin 25) (cycle : ∀ i, G.Adj (v i) (v (i+1)))
    (dom : ∀ x, ∃ i, G.Adj x (v i))
    (no3 : ∀ p q r : Fin 25, p≠q → r≠p → r≠q →
      ¬∀ x, (∃! k,G.Adj x (v k)) ↔ x=p ∨ x=q ∨ x=r)
    (four : (univ.filter (fun x => ∃! k,G.Adj x (v k))).card = 4 → SmallerCut G)
    (five : 5 ≤ (univ.filter (fun x => ∃! k,G.Adj x (v k))).card → SmallerCut G), SmallerCut G
  intro G _ tri hm v cycle dom no3 four five
  have two_single_official_cut : ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 5 → Fin 25)
    (cycle : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i))
    (p q : Fin 25) (hpq : p ≠ q)
    (exceptions : ∀ x, (∃! i, G.Adj x (v i)) ↔ x=p ∨ x=q), ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 24 := @PackedSmallCuts.two_single_official_cut
  have small_single_official_cut : ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 5 → Fin 25)
    (cycle : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i))
    (few : ∀ x y, (∃! i, G.Adj x (v i)) → (∃! i, G.Adj y (v i)) → x=y)
    (hm : G.edgeFinset.card ≤ 123), ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x∈S ↔ y∈S))).card ≤ 24 := @PackedSmallCuts.small_single_official_cut
  classical
  let X : Finset (Fin 25) := univ.filter (fun x => ∃! k,G.Adj x (v k))
  have hx (x : Fin 25) : x ∈ X ↔ ∃! k,G.Adj x (v k) := by simp [X]
  by_cases h₄ : X.card = 4
  · exact four h₄
  by_cases h₅ : 5 ≤ X.card
  · exact five h₅
  by_cases hS : X.card ≤ 1
  · obtain ⟨S,hs⟩ := small_single_official_cut G tri v cycle dom
      (fun x y h₁ h₂ => (card_le_one.mp hS x ((hx x).mpr h₁) y ((hx y).mpr h₂))) hm
    exact ⟨S,hs.trans (by decide)⟩
  by_cases h₂ : X.card = 2
  · obtain ⟨p,q,hpq,hX⟩ := card_eq_two.mp h₂
    have ex (x : Fin 25) : (∃! k,G.Adj x (v k)) ↔ x=p ∨ x=q := by
      rw [← hx, hX]
      simp
    obtain ⟨S,hs⟩ := two_single_official_cut G tri v cycle dom p q hpq ex
    exact ⟨S,hs.trans (by decide)⟩
  have h₃ : X.card = 3 := by omega
  obtain ⟨p,q,r,hpq,hpr,hqr,hX⟩ := card_eq_three.mp h₃
  refine (no3 p q r hpq hpr.symm hqr.symm (fun x => ?_)).elim
  rw [← hx,hX]
  simp

end PackedSmallCuts

/-! A reduction of the remaining dominating-pentagon case.
    Zero, one and two exceptions are handled here. Three are already
    excluded by the parent; the two substantive children are four and
    at least five. All finite checks use the kernel. -/

open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R3_H2_R1

/-- The closure remains to be shown for a dominating pentagon with
exactly four single-neighbor vertices. The previous cuts remove all
cases with up to three from the parent problem. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 → (∀ v, G.degree v ≤ 12) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∀ v : Fin 5 → Fin 25, (∀ i,G.Adj (v i) (v (i+1))) → (∀ x,∃ i,G.Adj x (v i)) →
    (univ.filter (fun x => ∃! i, G.Adj x (v i))).card = 4 →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

/-- The remaining larger-exception case: any dominating pentagon
witness under the parent assumptions, all with at least five singles. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 → (∀ v, G.degree v ≤ 12) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∀ v : Fin 5 → Fin 25, (∀ i,G.Adj (v i) (v (i+1))) → (∀ x,∃ i,G.Adj x (v i)) →
    5 ≤ (univ.filter (fun x => ∃! i, G.Adj x (v i))).card →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R3.H2 := by
  classical
  intro Hfour Hfive G inst tri maximal diameter lo hi degree neighborhoods edges pentagon noThree
  obtain ⟨v,cyc,dom⟩ := pentagon
  exact PackedSmallCuts.bipartize_by_four_or_more G tri hi v cyc dom (noThree v cyc dom)
    (Hfour G tri maximal diameter lo hi degree neighborhoods edges v cyc dom)
    (Hfive G tri maximal diameter lo hi degree neighborhoods edges v cyc dom)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R3_H2_R1
