import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! Mixed three-vertex attachment gate for an independent eight-set.
The first two vertices attach to one or two points; the third to three.
Sorted attachment patterns satisfy an additional union condition, avoid
the degree-five star, and have a singleton, disjoint low attachments, or
two private high attachments. All 114 eligible models embed into the
allowed-edge mask by explicit finite kernel-checked witnesses. -/
open Finset SimpleGraph
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem closed_cert_0 :
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 8 then
      if j < 8 then false else (l[i]!).testBit (j-8)
    else if j < 8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && e.testBit (pairBit (i-8) (j-8))
  
  let valid (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup && f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
      !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
      !adjB l e f[i]! f[j]!))
  
  let count (l : List Nat) (i : Nat) : Nat := (l.filter fun a=>a.testBit i).length
  
  let cap (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide (count l i≤(if i=2 then 3 else 2))
  
  let genMix : Nat → Nat → List (List Nat) := Nat.rec (fun _=>[[]])
      (fun _ pre lo=> ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((pre a).map (List.cons a)).filter cap)
  let extra (l : List Nat) (e : Nat) : Bool :=
    decide (1≤count l 0 ∧ 1≤count l 1 ∧ count l 2=3 ∧
      2≤(l.filter (fun a=>a.testBit 0 || a.testBit 1)).length ∧
      (count l 0=1 ∨ count l 1=1 ∨
       (l.filter (fun a=>a.testBit 0 && a.testBit 1)).length=0 ∨
        2≤(l.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length)) &&
    !(e.testBit 1 && e.testBit 2)
  
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 4, 5, 6] => [6, 10, 5, 8, 7, 9, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 4, 5, 7] => [8, 7, 9, 6, 10, 5, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 4, 6, 7] => [9, 7, 8, 6, 10, 5, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 5, 5, 6] => [5, 10, 6, 8, 7, 9, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 0, 5, 6, 6] => [6, 10, 7, 9, 5, 8, 0, 1, 2, 3, 4]
    | [0, 0, 0, 0, 1, 4, 4, 6] => [7, 10, 5, 9, 4, 8, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 1, 4, 4, 7] => [9, 7, 0, 5, 10, 6, 4, 8, 1, 2, 3]
    | [0, 0, 0, 0, 1, 4, 5, 6] => [6, 10, 4, 8, 7, 9, 0, 5, 1, 2, 3]
    | [0, 0, 0, 0, 1, 4, 6, 6] => [6, 10, 7, 9, 4, 8, 0, 5, 1, 2, 3]
    | [0, 0, 0, 0, 1, 5, 6, 6] => [6, 10, 7, 9, 5, 8, 4, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 4, 4, 5] => [7, 10, 5, 8, 4, 9, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 2, 4, 4, 7] => [8, 7, 0, 5, 10, 6, 4, 9, 1, 2, 3]
    | [0, 0, 0, 0, 2, 4, 5, 5] => [6, 10, 7, 8, 4, 9, 0, 5, 1, 2, 3]
    | [0, 0, 0, 0, 2, 4, 5, 6] => [6, 10, 5, 8, 7, 9, 4, 0, 1, 2, 3]
    | [0, 0, 0, 0, 2, 5, 5, 6] => [5, 10, 6, 8, 7, 9, 4, 0, 1, 2, 3]
    | [0, 0, 0, 0, 3, 4, 4, 5] => [7, 10, 5, 8, 4, 9, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 3, 4, 4, 6] => [7, 10, 5, 9, 4, 8, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 3, 4, 4, 7] => [8, 7, 9, 4, 0, 1, 5, 10, 6, 2, 3]
    | [0, 0, 0, 1, 1, 4, 4, 6] => [7, 10, 5, 9, 3, 8, 4, 6, 0, 1, 2]
    | [0, 0, 0, 1, 1, 4, 6, 6] => [6, 10, 7, 9, 3, 8, 4, 5, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 4] => [3, 10, 5, 8, 6, 4, 9, 7, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 5] => [7, 10, 3, 8, 5, 4, 9, 6, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 6] => [7, 10, 4, 9, 5, 3, 8, 6, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 7] => [8, 7, 0, 3, 9, 4, 5, 10, 6, 1, 2]
    | [0, 0, 0, 1, 2, 4, 5, 6] => [6, 10, 3, 8, 7, 9, 4, 5, 0, 1, 2]
    | [0, 0, 0, 1, 3, 4, 4, 4] => [5, 10, 6, 9, 4, 8, 3, 7, 0, 1, 2]
    | [0, 0, 0, 1, 3, 4, 4, 6] => [7, 10, 5, 9, 4, 8, 3, 6, 0, 1, 2]
    | [0, 0, 0, 2, 2, 4, 4, 5] => [7, 10, 5, 8, 3, 9, 4, 6, 0, 1, 2]
    | [0, 0, 0, 2, 2, 4, 5, 5] => [6, 10, 7, 8, 3, 9, 4, 5, 0, 1, 2]
    | [0, 0, 0, 2, 3, 4, 4, 4] => [5, 10, 6, 8, 4, 9, 3, 7, 0, 1, 2]
    | [0, 0, 0, 2, 3, 4, 4, 5] => [7, 10, 5, 8, 4, 9, 3, 6, 0, 1, 2]
    | [0, 0, 0, 3, 3, 4, 4, 4] => [5, 10, 6, 0, 7, 3, 8, 4, 9, 1, 2]
    | [0, 0, 1, 1, 2, 4, 4, 4] => [5, 10, 6, 2, 8, 3, 0, 7, 4, 9, 1]
    | [0, 0, 1, 1, 2, 4, 4, 6] => [7, 10, 4, 9, 5, 8, 2, 6, 3, 0, 1]
    | [0, 0, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 3, 9, 4, 0, 7, 2, 8, 1]
    | [0, 0, 1, 2, 2, 4, 4, 5] => [7, 10, 2, 8, 5, 9, 3, 6, 4, 0, 1]
    | [0, 0, 1, 2, 3, 4, 4, 4] => [5, 10, 6, 2, 8, 4, 0, 7, 9, 3, 1]
    | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 1, 7, 3, 2, 8, 9, 4, 0]
    | _ => []
  (genMix 8 0).all (fun l=> !(feasible l 0) || !(extra l 0) || valid l 0 (f l))=true := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem closed_cert_1 :
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 8 then
      if j < 8 then false else (l[i]!).testBit (j-8)
    else if j < 8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && e.testBit (pairBit (i-8) (j-8))
  
  let valid (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup && f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
      !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
      !adjB l e f[i]! f[j]!))
  
  let count (l : List Nat) (i : Nat) : Nat := (l.filter fun a=>a.testBit i).length
  
  let cap (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide (count l i≤(if i=2 then 3 else 2))
  
  let genMix : Nat → Nat → List (List Nat) := Nat.rec (fun _=>[[]])
      (fun _ pre lo=> ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((pre a).map (List.cons a)).filter cap)
  let extra (l : List Nat) (e : Nat) : Bool :=
    decide (1≤count l 0 ∧ 1≤count l 1 ∧ count l 2=3 ∧
      2≤(l.filter (fun a=>a.testBit 0 || a.testBit 1)).length ∧
      (count l 0=1 ∨ count l 1=1 ∨
       (l.filter (fun a=>a.testBit 0 && a.testBit 1)).length=0 ∨
        2≤(l.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length)) &&
    !(e.testBit 1 && e.testBit 2)
  
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 0, 4, 5, 6] => [5, 10, 0, 1, 6, 8, 9, 7, 2, 3, 4]
    | [0, 0, 0, 0, 0, 5, 5, 6] => [0, 5, 1, 6, 8, 9, 7, 10, 2, 3, 4]
    | [0, 0, 0, 0, 0, 5, 6, 6] => [0, 6, 1, 7, 9, 8, 5, 10, 2, 3, 4]
    | [0, 0, 0, 0, 1, 4, 4, 6] => [7, 10, 5, 9, 8, 4, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 1, 4, 5, 6] => [4, 8, 0, 1, 6, 10, 7, 9, 5, 2, 3]
    | [0, 0, 0, 0, 1, 4, 6, 6] => [6, 9, 7, 10, 8, 4, 0, 5, 1, 2, 3]
    | [0, 0, 0, 0, 1, 5, 6, 6] => [4, 8, 0, 1, 5, 10, 6, 9, 7, 2, 3]
    | [0, 0, 0, 0, 2, 4, 4, 5] => [7, 10, 5, 8, 9, 4, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 2, 4, 5, 5] => [6, 8, 7, 10, 9, 4, 0, 5, 1, 2, 3]
    | [0, 0, 0, 0, 2, 4, 5, 6] => [4, 9, 0, 1, 7, 10, 6, 8, 5, 2, 3]
    | [0, 0, 0, 0, 2, 5, 5, 6] => [0, 5, 1, 6, 8, 9, 7, 10, 4, 2, 3]
    | [0, 0, 0, 1, 1, 4, 4, 6] => [3, 8, 4, 0, 5, 10, 7, 9, 6, 1, 2]
    | [0, 0, 0, 1, 1, 4, 6, 6] => [3, 8, 4, 0, 5, 10, 6, 9, 7, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 4] => [5, 10, 6, 3, 8, 9, 4, 7, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 5] => [9, 8, 3, 4, 7, 10, 5, 0, 6, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 6] => [8, 9, 4, 3, 7, 10, 5, 0, 6, 1, 2]
    | [0, 0, 0, 1, 2, 4, 5, 6] => [3, 8, 0, 4, 9, 7, 1, 6, 10, 5, 2]
    | [0, 0, 0, 2, 2, 4, 4, 5] => [3, 9, 4, 0, 5, 10, 7, 8, 6, 1, 2]
    | [0, 0, 0, 2, 2, 4, 5, 5] => [6, 8, 7, 10, 5, 0, 3, 9, 4, 1, 2]
    | [0, 0, 1, 1, 2, 4, 4, 4] => [9, 8, 2, 4, 5, 10, 6, 3, 7, 0, 1]
    | [0, 0, 1, 1, 2, 4, 4, 6] => [2, 8, 3, 7, 9, 4, 5, 10, 6, 0, 1]
    | [0, 0, 1, 2, 2, 4, 4, 4] => [8, 9, 3, 2, 5, 10, 6, 4, 7, 0, 1]
    | [0, 0, 1, 2, 2, 4, 4, 5] => [3, 9, 4, 7, 8, 2, 5, 10, 6, 0, 1]
    | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 1, 7, 3, 2, 8, 9, 4, 0]
    | _ => []
  (genMix 8 0).all (fun l=> !(feasible l 1) || !(extra l 1) || valid l 1 (f l))=true := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem closed_cert_2 :
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 8 then
      if j < 8 then false else (l[i]!).testBit (j-8)
    else if j < 8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && e.testBit (pairBit (i-8) (j-8))
  
  let valid (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup && f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
      !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
      !adjB l e f[i]! f[j]!))
  
  let count (l : List Nat) (i : Nat) : Nat := (l.filter fun a=>a.testBit i).length
  
  let cap (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide (count l i≤(if i=2 then 3 else 2))
  
  let genMix : Nat → Nat → List (List Nat) := Nat.rec (fun _=>[[]])
      (fun _ pre lo=> ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((pre a).map (List.cons a)).filter cap)
  let extra (l : List Nat) (e : Nat) : Bool :=
    decide (1≤count l 0 ∧ 1≤count l 1 ∧ count l 2=3 ∧
      2≤(l.filter (fun a=>a.testBit 0 || a.testBit 1)).length ∧
      (count l 0=1 ∨ count l 1=1 ∨
       (l.filter (fun a=>a.testBit 0 && a.testBit 1)).length=0 ∨
        2≤(l.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length)) &&
    !(e.testBit 1 && e.testBit 2)
  
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 1, 4, 4, 6] => [7, 10, 5, 9, 8, 4, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 1, 4, 6, 6] => [6, 10, 7, 9, 8, 4, 0, 5, 1, 2, 3]
    | [0, 0, 0, 0, 3, 4, 4, 6] => [5, 10, 6, 0, 8, 4, 9, 7, 1, 2, 3]
    | [0, 0, 0, 1, 1, 4, 4, 6] => [5, 10, 6, 3, 8, 4, 9, 7, 0, 1, 2]
    | [0, 0, 0, 1, 1, 4, 6, 6] => [6, 10, 7, 9, 5, 0, 3, 8, 4, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 4] => [8, 10, 5, 3, 6, 4, 9, 7, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 6] => [8, 10, 5, 3, 7, 9, 4, 6, 0, 1, 2]
    | [0, 0, 0, 1, 3, 4, 4, 4] => [5, 10, 6, 3, 8, 4, 9, 7, 0, 1, 2]
    | [0, 0, 0, 1, 3, 4, 4, 6] => [5, 10, 6, 3, 8, 4, 9, 7, 0, 1, 2]
    | [0, 0, 0, 2, 3, 4, 4, 4] => [5, 10, 6, 0, 8, 4, 1, 7, 9, 3, 2]
    | [0, 0, 0, 3, 3, 4, 4, 4] => [5, 10, 6, 0, 7, 9, 3, 8, 4, 1, 2]
    | [0, 0, 1, 1, 2, 4, 4, 4] => [5, 10, 6, 2, 8, 3, 0, 7, 4, 9, 1]
    | [0, 0, 1, 1, 2, 4, 4, 6] => [5, 10, 6, 2, 8, 3, 0, 7, 9, 4, 1]
    | [0, 0, 1, 2, 2, 4, 4, 4] => [8, 10, 5, 2, 6, 9, 3, 7, 4, 0, 1]
    | [0, 0, 1, 2, 3, 4, 4, 4] => [5, 10, 6, 2, 8, 4, 0, 7, 9, 3, 1]
    | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 1, 7, 3, 2, 8, 9, 4, 0]
    | _ => []
  (genMix 8 0).all (fun l=> !(feasible l 2) || !(extra l 2) || valid l 2 (f l))=true := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem closed_cert_3 :
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 8 then
      if j < 8 then false else (l[i]!).testBit (j-8)
    else if j < 8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && e.testBit (pairBit (i-8) (j-8))
  
  let valid (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup && f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
      !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
      !adjB l e f[i]! f[j]!))
  
  let count (l : List Nat) (i : Nat) : Nat := (l.filter fun a=>a.testBit i).length
  
  let cap (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide (count l i≤(if i=2 then 3 else 2))
  
  let genMix : Nat → Nat → List (List Nat) := Nat.rec (fun _=>[[]])
      (fun _ pre lo=> ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((pre a).map (List.cons a)).filter cap)
  let extra (l : List Nat) (e : Nat) : Bool :=
    decide (1≤count l 0 ∧ 1≤count l 1 ∧ count l 2=3 ∧
      2≤(l.filter (fun a=>a.testBit 0 || a.testBit 1)).length ∧
      (count l 0=1 ∨ count l 1=1 ∨
       (l.filter (fun a=>a.testBit 0 && a.testBit 1)).length=0 ∨
        2≤(l.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length)) &&
    !(e.testBit 1 && e.testBit 2)
  
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 1, 4, 4, 6] => [7, 10, 5, 9, 8, 4, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 1, 4, 6, 6] => [6, 10, 7, 9, 8, 4, 0, 5, 1, 2, 3]
    | [0, 0, 0, 1, 1, 4, 4, 6] => [9, 8, 3, 7, 4, 0, 5, 10, 6, 1, 2]
    | [0, 0, 0, 1, 1, 4, 6, 6] => [6, 10, 7, 9, 5, 0, 3, 8, 4, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 4] => [5, 10, 6, 3, 8, 9, 4, 7, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 6] => [3, 8, 0, 7, 9, 4, 5, 10, 6, 1, 2]
    | [0, 0, 1, 1, 2, 4, 4, 4] => [2, 8, 3, 5, 9, 4, 6, 10, 7, 0, 1]
    | [0, 0, 1, 1, 2, 4, 4, 6] => [2, 8, 3, 7, 9, 4, 5, 10, 6, 0, 1]
    | [0, 0, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 2, 8, 9, 3, 7, 4, 0, 1]
    | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 1, 7, 3, 2, 8, 9, 4, 0]
    | _ => []
  (genMix 8 0).all (fun l=> !(feasible l 3) || !(extra l 3) || valid l 3 (f l))=true := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem closed_cert_4 :
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 8 then
      if j < 8 then false else (l[i]!).testBit (j-8)
    else if j < 8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && e.testBit (pairBit (i-8) (j-8))
  
  let valid (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup && f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
      !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
      !adjB l e f[i]! f[j]!))
  
  let count (l : List Nat) (i : Nat) : Nat := (l.filter fun a=>a.testBit i).length
  
  let cap (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide (count l i≤(if i=2 then 3 else 2))
  
  let genMix : Nat → Nat → List (List Nat) := Nat.rec (fun _=>[[]])
      (fun _ pre lo=> ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((pre a).map (List.cons a)).filter cap)
  let extra (l : List Nat) (e : Nat) : Bool :=
    decide (1≤count l 0 ∧ 1≤count l 1 ∧ count l 2=3 ∧
      2≤(l.filter (fun a=>a.testBit 0 || a.testBit 1)).length ∧
      (count l 0=1 ∨ count l 1=1 ∨
       (l.filter (fun a=>a.testBit 0 && a.testBit 1)).length=0 ∨
        2≤(l.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length)) &&
    !(e.testBit 1 && e.testBit 2)
  
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 2, 4, 4, 5] => [7, 10, 5, 8, 9, 4, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 2, 4, 5, 5] => [6, 10, 7, 8, 9, 4, 0, 5, 1, 2, 3]
    | [0, 0, 0, 0, 3, 4, 4, 5] => [5, 10, 6, 0, 9, 4, 8, 7, 1, 2, 3]
    | [0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 5, 4, 6, 3, 8, 7, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 5, 4, 7, 8, 3, 6, 0, 1, 2]
    | [0, 0, 0, 1, 3, 4, 4, 4] => [5, 10, 6, 0, 9, 4, 1, 7, 8, 3, 2]
    | [0, 0, 0, 2, 2, 4, 4, 5] => [5, 10, 6, 3, 9, 4, 8, 7, 0, 1, 2]
    | [0, 0, 0, 2, 2, 4, 5, 5] => [6, 10, 7, 8, 5, 0, 3, 9, 4, 1, 2]
    | [0, 0, 0, 2, 3, 4, 4, 4] => [5, 10, 6, 3, 9, 4, 8, 7, 0, 1, 2]
    | [0, 0, 0, 2, 3, 4, 4, 5] => [5, 10, 6, 3, 9, 4, 8, 7, 0, 1, 2]
    | [0, 0, 0, 3, 3, 4, 4, 4] => [5, 10, 6, 0, 7, 8, 3, 9, 4, 1, 2]
    | [0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 5, 4, 6, 8, 2, 7, 3, 0, 1]
    | [0, 0, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 3, 9, 4, 0, 7, 2, 8, 1]
    | [0, 0, 1, 2, 2, 4, 4, 5] => [5, 10, 6, 3, 9, 4, 0, 7, 8, 2, 1]
    | [0, 0, 1, 2, 3, 4, 4, 4] => [5, 10, 6, 3, 9, 4, 0, 7, 8, 2, 1]
    | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 3, 7, 1, 4, 9, 8, 2, 0]
    | _ => []
  (genMix 8 0).all (fun l=> !(feasible l 4) || !(extra l 4) || valid l 4 (f l))=true := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem closed_cert_5 :
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 8 then
      if j < 8 then false else (l[i]!).testBit (j-8)
    else if j < 8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && e.testBit (pairBit (i-8) (j-8))
  
  let valid (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup && f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
      !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
      !adjB l e f[i]! f[j]!))
  
  let count (l : List Nat) (i : Nat) : Nat := (l.filter fun a=>a.testBit i).length
  
  let cap (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide (count l i≤(if i=2 then 3 else 2))
  
  let genMix : Nat → Nat → List (List Nat) := Nat.rec (fun _=>[[]])
      (fun _ pre lo=> ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((pre a).map (List.cons a)).filter cap)
  let extra (l : List Nat) (e : Nat) : Bool :=
    decide (1≤count l 0 ∧ 1≤count l 1 ∧ count l 2=3 ∧
      2≤(l.filter (fun a=>a.testBit 0 || a.testBit 1)).length ∧
      (count l 0=1 ∨ count l 1=1 ∨
       (l.filter (fun a=>a.testBit 0 && a.testBit 1)).length=0 ∨
        2≤(l.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length)) &&
    !(e.testBit 1 && e.testBit 2)
  
  let f : List Nat → List Nat := fun
    | [0, 0, 0, 0, 2, 4, 4, 5] => [7, 10, 5, 8, 9, 4, 0, 6, 1, 2, 3]
    | [0, 0, 0, 0, 2, 4, 5, 5] => [6, 10, 7, 8, 9, 4, 0, 5, 1, 2, 3]
    | [0, 0, 0, 1, 2, 4, 4, 4] => [5, 10, 6, 4, 9, 8, 3, 7, 0, 1, 2]
    | [0, 0, 0, 1, 2, 4, 4, 5] => [4, 9, 0, 7, 8, 3, 5, 10, 6, 1, 2]
    | [0, 0, 0, 2, 2, 4, 4, 5] => [8, 9, 3, 7, 4, 0, 5, 10, 6, 1, 2]
    | [0, 0, 0, 2, 2, 4, 5, 5] => [6, 10, 7, 8, 5, 0, 3, 9, 4, 1, 2]
    | [0, 0, 1, 1, 2, 4, 4, 4] => [5, 10, 6, 4, 9, 8, 2, 7, 3, 0, 1]
    | [0, 0, 1, 2, 2, 4, 4, 4] => [3, 9, 4, 5, 8, 2, 6, 10, 7, 0, 1]
    | [0, 0, 1, 2, 2, 4, 4, 5] => [3, 9, 4, 7, 8, 2, 5, 10, 6, 0, 1]
    | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 3, 7, 1, 4, 9, 8, 2, 0]
    | _ => []
  (genMix 8 0).all (fun l=> !(feasible l 5) || !(extra l 5) || valid l 5 (f l))=true := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem closed_cert_6 :
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j
  
  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))
  
  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 8 then
      if j < 8 then false else (l[i]!).testBit (j-8)
    else if j < 8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && e.testBit (pairBit (i-8) (j-8))
  
  let valid (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup && f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
      !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
      !adjB l e f[i]! f[j]!))
  
  let count (l : List Nat) (i : Nat) : Nat := (l.filter fun a=>a.testBit i).length
  
  let cap (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide (count l i≤(if i=2 then 3 else 2))
  
  let genMix : Nat → Nat → List (List Nat) := Nat.rec (fun _=>[[]])
      (fun _ pre lo=> ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((pre a).map (List.cons a)).filter cap)
  let extra (l : List Nat) (e : Nat) : Bool :=
    decide (1≤count l 0 ∧ 1≤count l 1 ∧ count l 2=3 ∧
      2≤(l.filter (fun a=>a.testBit 0 || a.testBit 1)).length ∧
      (count l 0=1 ∨ count l 1=1 ∨
       (l.filter (fun a=>a.testBit 0 && a.testBit 1)).length=0 ∨
        2≤(l.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length)) &&
    !(e.testBit 1 && e.testBit 2)
  
  let f : List Nat → List Nat := fun
    | _ => []
  (genMix 8 0).all (fun l=> !(feasible l 6) || !(extra l 6) || valid l 6 (f l))=true := by decide

theorem closed_tag_bound :
  let tag (p : Fin 3 → Bool) : Nat :=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  ∀ p : Fin 3→Bool, tag p<8 := by decide

theorem closed_tag_bit :
  let tag (p : Fin 3 → Bool) : Nat :=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  ∀ (p : Fin 3→Bool) (i : Fin 3), (tag p).testBit i.val=p i := by decide

theorem closed_tag_seven :
  let tag (p : Fin 3 → Bool) : Nat :=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)
  ∀ p : Fin 3→Bool, tag p=7 → p 0=true ∧ p 1=true ∧ p 2=true := by decide

open scoped Classical

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mixed_embeds (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=8) (hi : C.IsIndepSet (S : Set (Fin 21)))
    (x : Fin 3 ↪ Fin 21) (hx : ∀ i,x i∉S)
    (h0 : 1≤(S.filter (C.Adj (x 0))).card ∧ (S.filter (C.Adj (x 0))).card≤2)
    (h1 : 1≤(S.filter (C.Adj (x 1))).card ∧ (S.filter (C.Adj (x 1))).card≤2)
    (h2 : (S.filter (C.Adj (x 2))).card=3)
    (hUnion : 2≤(S.filter (fun u=>C.Adj (x 0) u ∨ C.Adj (x 1) u)).card)
    (hNoStar : ¬(C.Adj (x 0) (x 2) ∧ C.Adj (x 1) (x 2)))
    (hShape : (S.filter (C.Adj (x 0))).card=1 ∨ (S.filter (C.Adj (x 1))).card=1 ∨
      (S.filter (fun u=>C.Adj (x 0) u ∧ C.Adj (x 1) u)).card=0 ∨
      2≤(S.filter (fun u=>C.Adj (x 2) u ∧ ¬C.Adj (x 0) u ∧ ¬C.Adj (x 1) u)).card) :
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ := by
  let target : SimpleGraph (Fin 11) := ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11))
  let pairBit (i j : Nat) : Nat := max i j*(max i j-1)/2+min i j

  let feasible (l : List Nat) (e : Nat) : Bool :=
    (List.range 3).all fun i=> (List.range 3).all fun j=>
      !(decide (i<j) && e.testBit (pairBit i j)) ||
      l.all (fun a=> !(a.testBit i && a.testBit j))

  let adjB (l : List Nat) (e i j : Nat) : Bool :=
    if i < 8 then
      if j < 8 then false else (l[i]!).testBit (j-8)
    else if j < 8 then (l[j]!).testBit (i-8)
    else decide (i≠j) && e.testBit (pairBit (i-8) (j-8))

  let valid (l : List Nat) (e : Nat) (f : List Nat) : Bool :=
    decide (f.length=11) && decide f.Nodup && f.all (fun i=>decide (i<11)) &&
    (List.range 11).all (fun i=>(List.range 11).all (fun j=>
      !(decide (i≠j) && !(158495020111019088292975255562 : Nat).testBit (min i j*11+max i j)) ||
      !adjB l e f[i]! f[j]!))

  let count (l : List Nat) (i : Nat) : Nat := (l.filter fun a=>a.testBit i).length

  let cap (l : List Nat) : Bool :=
    (List.range 3).all fun i=>decide (count l i≤(if i=2 then 3 else 2))

  let genMix : Nat → Nat → List (List Nat) := Nat.rec (fun _=>[[]])
      (fun _ pre lo=> ((List.range 8).filter (fun a=>decide (lo≤a))).flatMap fun a=>
        ((pre a).map (List.cons a)).filter cap)
  let extra (l : List Nat) (e : Nat) : Bool :=
    decide (1≤count l 0 ∧ 1≤count l 1 ∧ count l 2=3 ∧
      2≤(l.filter (fun a=>a.testBit 0 || a.testBit 1)).length ∧
      (count l 0=1 ∨ count l 1=1 ∨
       (l.filter (fun a=>a.testBit 0 && a.testBit 1)).length=0 ∨
        2≤(l.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length)) &&
    !(e.testBit 1 && e.testBit 2)

  have gen_complete (l : List Nat) (lo : Nat)
      (hs : l.Pairwise (·≤·)) (hr : ∀ a∈l,lo≤a ∧ a<8)
      (hw : cap l=true) : l∈genMix l.length lo := by
    induction l generalizing lo with
    | nil => simp [genMix]
    | cons a l ih =>
      have ha := hr a (by simp)
      have hs' := List.pairwise_cons.mp hs
      have hw' : cap l=true := by
        unfold cap at hw ⊢
        apply List.all_eq_true.mpr
        intro i hi
        have h := List.all_eq_true.mp hw i hi
        apply decide_eq_true
        have hh := of_decide_eq_true h
        change ((a::l).filter (fun a=>a.testBit i)).length ≤ (if i=2 then 3 else 2) at hh
        change (l.filter (fun a=>a.testBit i)).length ≤ (if i=2 then 3 else 2)
        simp only [List.filter_cons] at hh
        split at hh <;> simp_all <;> omega
      have hL : l∈genMix l.length a := ih a hs'.2
        (fun b hb=>⟨hs'.1 b hb,(hr b (by simp [hb])).2⟩) hw'
      simp only [List.length_cons,genMix,List.mem_flatMap,List.mem_filter, List.mem_map]
      exact ⟨a,⟨List.mem_range.mpr ha.2,decide_eq_true ha.1⟩,⟨l,hL,rfl⟩,hw⟩

  have complete (l : List Nat) (e : Fin 7) (hl : l∈genMix 8 0) (hf : feasible l e.val=true)
      (he : extra l e.val=true) : ∃ f : List Nat, valid l e.val f=true := by
    fin_cases e
    · let f : List Nat → List Nat := fun
      | [0, 0, 0, 0, 0, 4, 5, 6] => [6, 10, 5, 8, 7, 9, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 0, 4, 5, 7] => [8, 7, 9, 6, 10, 5, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 0, 4, 6, 7] => [9, 7, 8, 6, 10, 5, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 0, 5, 5, 6] => [5, 10, 6, 8, 7, 9, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 0, 5, 6, 6] => [6, 10, 7, 9, 5, 8, 0, 1, 2, 3, 4]
      | [0, 0, 0, 0, 1, 4, 4, 6] => [7, 10, 5, 9, 4, 8, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 1, 4, 4, 7] => [9, 7, 0, 5, 10, 6, 4, 8, 1, 2, 3]
      | [0, 0, 0, 0, 1, 4, 5, 6] => [6, 10, 4, 8, 7, 9, 0, 5, 1, 2, 3]
      | [0, 0, 0, 0, 1, 4, 6, 6] => [6, 10, 7, 9, 4, 8, 0, 5, 1, 2, 3]
      | [0, 0, 0, 0, 1, 5, 6, 6] => [6, 10, 7, 9, 5, 8, 4, 0, 1, 2, 3]
      | [0, 0, 0, 0, 2, 4, 4, 5] => [7, 10, 5, 8, 4, 9, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 2, 4, 4, 7] => [8, 7, 0, 5, 10, 6, 4, 9, 1, 2, 3]
      | [0, 0, 0, 0, 2, 4, 5, 5] => [6, 10, 7, 8, 4, 9, 0, 5, 1, 2, 3]
      | [0, 0, 0, 0, 2, 4, 5, 6] => [6, 10, 5, 8, 7, 9, 4, 0, 1, 2, 3]
      | [0, 0, 0, 0, 2, 5, 5, 6] => [5, 10, 6, 8, 7, 9, 4, 0, 1, 2, 3]
      | [0, 0, 0, 0, 3, 4, 4, 5] => [7, 10, 5, 8, 4, 9, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 3, 4, 4, 6] => [7, 10, 5, 9, 4, 8, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 3, 4, 4, 7] => [8, 7, 9, 4, 0, 1, 5, 10, 6, 2, 3]
      | [0, 0, 0, 1, 1, 4, 4, 6] => [7, 10, 5, 9, 3, 8, 4, 6, 0, 1, 2]
      | [0, 0, 0, 1, 1, 4, 6, 6] => [6, 10, 7, 9, 3, 8, 4, 5, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 4] => [3, 10, 5, 8, 6, 4, 9, 7, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 5] => [7, 10, 3, 8, 5, 4, 9, 6, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 6] => [7, 10, 4, 9, 5, 3, 8, 6, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 7] => [8, 7, 0, 3, 9, 4, 5, 10, 6, 1, 2]
      | [0, 0, 0, 1, 2, 4, 5, 6] => [6, 10, 3, 8, 7, 9, 4, 5, 0, 1, 2]
      | [0, 0, 0, 1, 3, 4, 4, 4] => [5, 10, 6, 9, 4, 8, 3, 7, 0, 1, 2]
      | [0, 0, 0, 1, 3, 4, 4, 6] => [7, 10, 5, 9, 4, 8, 3, 6, 0, 1, 2]
      | [0, 0, 0, 2, 2, 4, 4, 5] => [7, 10, 5, 8, 3, 9, 4, 6, 0, 1, 2]
      | [0, 0, 0, 2, 2, 4, 5, 5] => [6, 10, 7, 8, 3, 9, 4, 5, 0, 1, 2]
      | [0, 0, 0, 2, 3, 4, 4, 4] => [5, 10, 6, 8, 4, 9, 3, 7, 0, 1, 2]
      | [0, 0, 0, 2, 3, 4, 4, 5] => [7, 10, 5, 8, 4, 9, 3, 6, 0, 1, 2]
      | [0, 0, 0, 3, 3, 4, 4, 4] => [5, 10, 6, 0, 7, 3, 8, 4, 9, 1, 2]
      | [0, 0, 1, 1, 2, 4, 4, 4] => [5, 10, 6, 2, 8, 3, 0, 7, 4, 9, 1]
      | [0, 0, 1, 1, 2, 4, 4, 6] => [7, 10, 4, 9, 5, 8, 2, 6, 3, 0, 1]
      | [0, 0, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 3, 9, 4, 0, 7, 2, 8, 1]
      | [0, 0, 1, 2, 2, 4, 4, 5] => [7, 10, 2, 8, 5, 9, 3, 6, 4, 0, 1]
      | [0, 0, 1, 2, 3, 4, 4, 4] => [5, 10, 6, 2, 8, 4, 0, 7, 9, 3, 1]
      | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 1, 7, 3, 2, 8, 9, 4, 0]
      | _ => []
      have hc : (genMix 8 0).all (fun l=> !(feasible l 0) || !(extra l 0) || valid l 0 (f l))=true := closed_cert_0
      have hh := List.all_eq_true.mp hc l hl
      have hf' : feasible l 0=true := hf
      have he' : extra l 0=true := he
      simp only [hf',he',Bool.not_true,Bool.false_or] at hh
      exact ⟨f l,hh⟩
    · let f : List Nat → List Nat := fun
      | [0, 0, 0, 0, 0, 4, 5, 6] => [5, 10, 0, 1, 6, 8, 9, 7, 2, 3, 4]
      | [0, 0, 0, 0, 0, 5, 5, 6] => [0, 5, 1, 6, 8, 9, 7, 10, 2, 3, 4]
      | [0, 0, 0, 0, 0, 5, 6, 6] => [0, 6, 1, 7, 9, 8, 5, 10, 2, 3, 4]
      | [0, 0, 0, 0, 1, 4, 4, 6] => [7, 10, 5, 9, 8, 4, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 1, 4, 5, 6] => [4, 8, 0, 1, 6, 10, 7, 9, 5, 2, 3]
      | [0, 0, 0, 0, 1, 4, 6, 6] => [6, 9, 7, 10, 8, 4, 0, 5, 1, 2, 3]
      | [0, 0, 0, 0, 1, 5, 6, 6] => [4, 8, 0, 1, 5, 10, 6, 9, 7, 2, 3]
      | [0, 0, 0, 0, 2, 4, 4, 5] => [7, 10, 5, 8, 9, 4, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 2, 4, 5, 5] => [6, 8, 7, 10, 9, 4, 0, 5, 1, 2, 3]
      | [0, 0, 0, 0, 2, 4, 5, 6] => [4, 9, 0, 1, 7, 10, 6, 8, 5, 2, 3]
      | [0, 0, 0, 0, 2, 5, 5, 6] => [0, 5, 1, 6, 8, 9, 7, 10, 4, 2, 3]
      | [0, 0, 0, 1, 1, 4, 4, 6] => [3, 8, 4, 0, 5, 10, 7, 9, 6, 1, 2]
      | [0, 0, 0, 1, 1, 4, 6, 6] => [3, 8, 4, 0, 5, 10, 6, 9, 7, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 4] => [5, 10, 6, 3, 8, 9, 4, 7, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 5] => [9, 8, 3, 4, 7, 10, 5, 0, 6, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 6] => [8, 9, 4, 3, 7, 10, 5, 0, 6, 1, 2]
      | [0, 0, 0, 1, 2, 4, 5, 6] => [3, 8, 0, 4, 9, 7, 1, 6, 10, 5, 2]
      | [0, 0, 0, 2, 2, 4, 4, 5] => [3, 9, 4, 0, 5, 10, 7, 8, 6, 1, 2]
      | [0, 0, 0, 2, 2, 4, 5, 5] => [6, 8, 7, 10, 5, 0, 3, 9, 4, 1, 2]
      | [0, 0, 1, 1, 2, 4, 4, 4] => [9, 8, 2, 4, 5, 10, 6, 3, 7, 0, 1]
      | [0, 0, 1, 1, 2, 4, 4, 6] => [2, 8, 3, 7, 9, 4, 5, 10, 6, 0, 1]
      | [0, 0, 1, 2, 2, 4, 4, 4] => [8, 9, 3, 2, 5, 10, 6, 4, 7, 0, 1]
      | [0, 0, 1, 2, 2, 4, 4, 5] => [3, 9, 4, 7, 8, 2, 5, 10, 6, 0, 1]
      | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 1, 7, 3, 2, 8, 9, 4, 0]
      | _ => []
      have hc : (genMix 8 0).all (fun l=> !(feasible l 1) || !(extra l 1) || valid l 1 (f l))=true := closed_cert_1
      have hh := List.all_eq_true.mp hc l hl
      have hf' : feasible l 1=true := hf
      have he' : extra l 1=true := he
      simp only [hf',he',Bool.not_true,Bool.false_or] at hh
      exact ⟨f l,hh⟩
    · let f : List Nat → List Nat := fun
      | [0, 0, 0, 0, 1, 4, 4, 6] => [7, 10, 5, 9, 8, 4, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 1, 4, 6, 6] => [6, 10, 7, 9, 8, 4, 0, 5, 1, 2, 3]
      | [0, 0, 0, 0, 3, 4, 4, 6] => [5, 10, 6, 0, 8, 4, 9, 7, 1, 2, 3]
      | [0, 0, 0, 1, 1, 4, 4, 6] => [5, 10, 6, 3, 8, 4, 9, 7, 0, 1, 2]
      | [0, 0, 0, 1, 1, 4, 6, 6] => [6, 10, 7, 9, 5, 0, 3, 8, 4, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 4] => [8, 10, 5, 3, 6, 4, 9, 7, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 6] => [8, 10, 5, 3, 7, 9, 4, 6, 0, 1, 2]
      | [0, 0, 0, 1, 3, 4, 4, 4] => [5, 10, 6, 3, 8, 4, 9, 7, 0, 1, 2]
      | [0, 0, 0, 1, 3, 4, 4, 6] => [5, 10, 6, 3, 8, 4, 9, 7, 0, 1, 2]
      | [0, 0, 0, 2, 3, 4, 4, 4] => [5, 10, 6, 0, 8, 4, 1, 7, 9, 3, 2]
      | [0, 0, 0, 3, 3, 4, 4, 4] => [5, 10, 6, 0, 7, 9, 3, 8, 4, 1, 2]
      | [0, 0, 1, 1, 2, 4, 4, 4] => [5, 10, 6, 2, 8, 3, 0, 7, 4, 9, 1]
      | [0, 0, 1, 1, 2, 4, 4, 6] => [5, 10, 6, 2, 8, 3, 0, 7, 9, 4, 1]
      | [0, 0, 1, 2, 2, 4, 4, 4] => [8, 10, 5, 2, 6, 9, 3, 7, 4, 0, 1]
      | [0, 0, 1, 2, 3, 4, 4, 4] => [5, 10, 6, 2, 8, 4, 0, 7, 9, 3, 1]
      | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 1, 7, 3, 2, 8, 9, 4, 0]
      | _ => []
      have hc : (genMix 8 0).all (fun l=> !(feasible l 2) || !(extra l 2) || valid l 2 (f l))=true := closed_cert_2
      have hh := List.all_eq_true.mp hc l hl
      have hf' : feasible l 2=true := hf
      have he' : extra l 2=true := he
      simp only [hf',he',Bool.not_true,Bool.false_or] at hh
      exact ⟨f l,hh⟩
    · let f : List Nat → List Nat := fun
      | [0, 0, 0, 0, 1, 4, 4, 6] => [7, 10, 5, 9, 8, 4, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 1, 4, 6, 6] => [6, 10, 7, 9, 8, 4, 0, 5, 1, 2, 3]
      | [0, 0, 0, 1, 1, 4, 4, 6] => [9, 8, 3, 7, 4, 0, 5, 10, 6, 1, 2]
      | [0, 0, 0, 1, 1, 4, 6, 6] => [6, 10, 7, 9, 5, 0, 3, 8, 4, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 4] => [5, 10, 6, 3, 8, 9, 4, 7, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 6] => [3, 8, 0, 7, 9, 4, 5, 10, 6, 1, 2]
      | [0, 0, 1, 1, 2, 4, 4, 4] => [2, 8, 3, 5, 9, 4, 6, 10, 7, 0, 1]
      | [0, 0, 1, 1, 2, 4, 4, 6] => [2, 8, 3, 7, 9, 4, 5, 10, 6, 0, 1]
      | [0, 0, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 2, 8, 9, 3, 7, 4, 0, 1]
      | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 1, 7, 3, 2, 8, 9, 4, 0]
      | _ => []
      have hc : (genMix 8 0).all (fun l=> !(feasible l 3) || !(extra l 3) || valid l 3 (f l))=true := closed_cert_3
      have hh := List.all_eq_true.mp hc l hl
      have hf' : feasible l 3=true := hf
      have he' : extra l 3=true := he
      simp only [hf',he',Bool.not_true,Bool.false_or] at hh
      exact ⟨f l,hh⟩
    · let f : List Nat → List Nat := fun
      | [0, 0, 0, 0, 2, 4, 4, 5] => [7, 10, 5, 8, 9, 4, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 2, 4, 5, 5] => [6, 10, 7, 8, 9, 4, 0, 5, 1, 2, 3]
      | [0, 0, 0, 0, 3, 4, 4, 5] => [5, 10, 6, 0, 9, 4, 8, 7, 1, 2, 3]
      | [0, 0, 0, 1, 2, 4, 4, 4] => [9, 10, 5, 4, 6, 3, 8, 7, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 5] => [9, 10, 5, 4, 7, 8, 3, 6, 0, 1, 2]
      | [0, 0, 0, 1, 3, 4, 4, 4] => [5, 10, 6, 0, 9, 4, 1, 7, 8, 3, 2]
      | [0, 0, 0, 2, 2, 4, 4, 5] => [5, 10, 6, 3, 9, 4, 8, 7, 0, 1, 2]
      | [0, 0, 0, 2, 2, 4, 5, 5] => [6, 10, 7, 8, 5, 0, 3, 9, 4, 1, 2]
      | [0, 0, 0, 2, 3, 4, 4, 4] => [5, 10, 6, 3, 9, 4, 8, 7, 0, 1, 2]
      | [0, 0, 0, 2, 3, 4, 4, 5] => [5, 10, 6, 3, 9, 4, 8, 7, 0, 1, 2]
      | [0, 0, 0, 3, 3, 4, 4, 4] => [5, 10, 6, 0, 7, 8, 3, 9, 4, 1, 2]
      | [0, 0, 1, 1, 2, 4, 4, 4] => [9, 10, 5, 4, 6, 8, 2, 7, 3, 0, 1]
      | [0, 0, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 3, 9, 4, 0, 7, 2, 8, 1]
      | [0, 0, 1, 2, 2, 4, 4, 5] => [5, 10, 6, 3, 9, 4, 0, 7, 8, 2, 1]
      | [0, 0, 1, 2, 3, 4, 4, 4] => [5, 10, 6, 3, 9, 4, 0, 7, 8, 2, 1]
      | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 3, 7, 1, 4, 9, 8, 2, 0]
      | _ => []
      have hc : (genMix 8 0).all (fun l=> !(feasible l 4) || !(extra l 4) || valid l 4 (f l))=true := closed_cert_4
      have hh := List.all_eq_true.mp hc l hl
      have hf' : feasible l 4=true := hf
      have he' : extra l 4=true := he
      simp only [hf',he',Bool.not_true,Bool.false_or] at hh
      exact ⟨f l,hh⟩
    · let f : List Nat → List Nat := fun
      | [0, 0, 0, 0, 2, 4, 4, 5] => [7, 10, 5, 8, 9, 4, 0, 6, 1, 2, 3]
      | [0, 0, 0, 0, 2, 4, 5, 5] => [6, 10, 7, 8, 9, 4, 0, 5, 1, 2, 3]
      | [0, 0, 0, 1, 2, 4, 4, 4] => [5, 10, 6, 4, 9, 8, 3, 7, 0, 1, 2]
      | [0, 0, 0, 1, 2, 4, 4, 5] => [4, 9, 0, 7, 8, 3, 5, 10, 6, 1, 2]
      | [0, 0, 0, 2, 2, 4, 4, 5] => [8, 9, 3, 7, 4, 0, 5, 10, 6, 1, 2]
      | [0, 0, 0, 2, 2, 4, 5, 5] => [6, 10, 7, 8, 5, 0, 3, 9, 4, 1, 2]
      | [0, 0, 1, 1, 2, 4, 4, 4] => [5, 10, 6, 4, 9, 8, 2, 7, 3, 0, 1]
      | [0, 0, 1, 2, 2, 4, 4, 4] => [3, 9, 4, 5, 8, 2, 6, 10, 7, 0, 1]
      | [0, 0, 1, 2, 2, 4, 4, 5] => [3, 9, 4, 7, 8, 2, 5, 10, 6, 0, 1]
      | [0, 1, 1, 2, 2, 4, 4, 4] => [5, 10, 6, 3, 7, 1, 4, 9, 8, 2, 0]
      | _ => []
      have hc : (genMix 8 0).all (fun l=> !(feasible l 5) || !(extra l 5) || valid l 5 (f l))=true := closed_cert_5
      have hh := List.all_eq_true.mp hc l hl
      have hf' : feasible l 5=true := hf
      have he' : extra l 5=true := he
      simp only [hf',he',Bool.not_true,Bool.false_or] at hh
      exact ⟨f l,hh⟩
    · let f : List Nat → List Nat := fun
      | _ => []
      have hc : (genMix 8 0).all (fun l=> !(feasible l 6) || !(extra l 6) || valid l 6 (f l))=true := closed_cert_6
      have hh := List.all_eq_true.mp hc l hl
      have hf' : feasible l 6=true := hf
      have he' : extra l 6=true := he
      simp only [hf',he',Bool.not_true,Bool.false_or] at hh
      exact ⟨f l,hh⟩
  let tag (p : Fin 3 → Bool) : Nat :=
    (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)

  have tag_bound (p : Fin 3 → Bool) : tag p < 8 := by
    exact closed_tag_bound p

  have tag_bit (p : Fin 3 → Bool) (i : Fin 3) : (tag p).testBit i.val=p i := by
    exact closed_tag_bit p i

  have tag_seven (p : Fin 3→Bool) : tag p=7 → p 0=true ∧ p 1=true ∧ p 2=true := by
    exact closed_tag_seven p

  let code (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) (u : Fin 21) : Nat :=
    tag fun i=>decide (C.Adj (x i) u)

  let edge (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) : Nat :=
    tag ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 1) (x 2))]

  have edge_bound (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3) (x : Fin 3 ↪ Fin 21) :
      edge C x < 7 := by
    classical
    have h := tag_bound (![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 1) (x 2))] : Fin 3 → Bool)
    change edge C x < 8 at h
    by_contra h'
    have he : edge C x=7 := by omega
    obtain ⟨h01,h02,h12⟩:=tag_seven _ he
    change decide (C.Adj (x 0) (x 1))=true at h01
    change decide (C.Adj (x 0) (x 2))=true at h02
    change decide (C.Adj (x 1) (x 2))=true at h12
    exact (C.isIndepSet_neighborSet_of_triangleFree ht (x 0))
      (of_decide_eq_true h01) (of_decide_eq_true h02) (x.injective.ne (by decide)) (of_decide_eq_true h12)

  have edge_bit (C : SimpleGraph (Fin 21)) (x : Fin 3 ↪ Fin 21) (i j : Fin 3) (hne : i≠j) :
      (edge C x).testBit (pairBit i.val j.val)=decide (C.Adj (x i) (x j)) := by
    classical
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact tag_bit _ 0
    · exact tag_bit _ 1
    · change (edge C x).testBit 0=decide (C.Adj (x 1) (x 0))
      rw [C.adj_comm (x 1) (x 0)]
      exact tag_bit _ 0
    · exact (hne rfl).elim
    · exact tag_bit _ 2
    · change (edge C x).testBit 1=decide (C.Adj (x 2) (x 0))
      rw [C.adj_comm (x 2) (x 0)]
      exact tag_bit _ 1
    · change (edge C x).testBit 2=decide (C.Adj (x 2) (x 1))
      rw [C.adj_comm (x 2) (x 1)]
      exact tag_bit _ 2
    · exact (hne rfl).elim

  have valid_graph (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
      (hi : C.IsIndepSet (S : Set (Fin 21)))
      (x : Fin 3 ↪ Fin 21) (hx : ∀ i,x i∉S)
      (l : List (Fin 21)) (hl : l.length=8) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
      (m : List Nat) (hm : m=l.map (code C x))
      (f : List Nat) (hf : valid m (edge C x) f=true) : target ⊑ Cᶜ := by
    classical
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
    obtain ⟨⟨⟨hfl,hfn⟩,hfr⟩,hcheck⟩:=hf
    let g (i : Fin 11) := if h : i.val<8 then l[i.val]'(by omega)
      else x ⟨i.val-8,by omega⟩
    have gS (i : Fin 11) (h : i.val<8) : g i∈S := by
      simp only [g,dif_pos h]
      exact hs _ (List.getElem_mem _)
    have gNot (i : Fin 11) (h : ¬i.val<8) : g i∉S := by
      simp only [g,dif_neg h]
      exact hx _
    have gInj : Function.Injective g := by
      intro i j heq
      by_cases h1 : i.val<8 <;> by_cases h2 : j.val<8
      · simp only [g,dif_pos h1,dif_pos h2] at heq
        exact Fin.ext (hn.getElem_inj_iff.mp heq)
      · exact (gNot j h2 (heq ▸ gS i h1)).elim
      · exact (gNot i h1 (heq.symm ▸ gS j h2)).elim
      · simp only [g,dif_neg h1,dif_neg h2] at heq
        have he := congrArg Fin.val (x.injective heq)
        change i.val-8=j.val-8 at he
        apply Fin.ext; omega
    have lowHigh (i j : Fin 11) (hil : i.val<8) (hjl : ¬j.val<8)
        (ha : C.Adj (g i) (g j)) :
        (m[i.val]!).testBit (j.val-8)=true := by
      have hml : m.length=8 := by simp [hm,hl]
      rw [hm,getElem!_pos _ _ (by simp [hl]; omega),List.getElem_map]
      change (tag (fun k=>decide (C.Adj (x k) l[i.val]))).testBit (j.val-8)=true
      have hh : C.Adj (x ⟨j.val-8,by omega⟩) l[i.val] := by simpa [g,hil,hjl] using ha.symm
      exact (tag_bit (fun k=>decide (C.Adj (x k) l[i.val])) ⟨j.val-8,by omega⟩).trans (decide_eq_true hh)
    have sound (i j : Fin 11) (ha : C.Adj (g i) (g j)) :
        adjB m (edge C x) i.val j.val=true := by
      by_cases hil : i.val<8 <;> by_cases hjl : j.val<8
      · exact (hi (gS i hil) (gS j hjl) ha.ne ha).elim
      · simpa [adjB,hil,hjl] using lowHigh i j hil hjl ha
      · simpa [adjB,hil,hjl] using lowHigh j i hjl hil ha.symm
      · have hne : i.val≠j.val := fun h=>ha.ne (congrArg g (Fin.ext h))
        have hne' : (⟨i.val-8,by omega⟩ : Fin 3)≠⟨j.val-8,by omega⟩ :=
          fun h=>hne (by have he := congrArg Fin.val h; change i.val-8=j.val-8 at he; omega)
        have hh : C.Adj (x ⟨i.val-8,by omega⟩) (x ⟨j.val-8,by omega⟩) := by
          simpa [g,hil,hjl] using ha
        have he := edge_bit C x _ _ hne'
        change (edge C x).testBit (pairBit (i.val-8) (j.val-8)) =
          decide (C.Adj (x ⟨i.val-8,by omega⟩) (x ⟨j.val-8,by omega⟩)) at he
        simp [adjB,hil,hjl,hne,he,hh]
    let idx (i : Fin 11) : Fin 11 :=
      ⟨f[i.val]!,by apply hfr; rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _⟩
    have idxInj : Function.Injective idx := by
      intro i j h
      apply Fin.ext
      have hh := congrArg Fin.val h
      change f[i.val]! = f[j.val]! at hh
      rw [getElem!_pos _ _ (by omega),getElem!_pos _ _ (by omega)] at hh
      exact hfn.getElem_inj_iff.mp hh
    let F := g ∘ idx
    refine ⟨⟨⟨F,?_⟩,gInj.comp idxInj⟩⟩
    intro i j h
    apply (compl_adj C _ _).mpr
    refine ⟨fun he=>h.1 (idxInj (gInj he)),?_⟩
    intro ha
    have hs' := sound _ _ ha
    have hc := hcheck _ (List.mem_range.mpr i.isLt) _ (List.mem_range.mpr j.isLt)
    have hn' : i.val≠j.val := fun he=>h.1 (Fin.ext he)
    change adjB m (edge C x) f[i.val]! f[j.val]! = true at hs'
    have htb : (158495020111019088292975255562 : Nat).testBit (min i.val j.val*11+max i.val j.val) =false := by simpa using h.2
    rw [htb,hs'] at hc
    simp [hn'] at hc

  /- If the three low attachments fail to embed, every core vertex sees an even
  number of the three exterior vertices. -/
  have list_card (S : Finset (Fin 21)) (p : Fin 21→Prop)
      [DecidablePred p] : (S.toList.filter (fun x=>decide (p x))).length=(S.filter p).card := by
    have hEq : (S.toList.filter (fun x=>decide (p x))).toFinset=S.filter p := by
      ext x
      simp
    rw [←hEq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]

  classical
  let l := S.toList.mergeSort (fun a b=>decide (code C x a≤code C x b))
  let m := l.map (code C x)
  have hp : l.Perm S.toList := List.mergeSort_perm _ _
  have hl : l.length=8 := hp.length_eq.trans (by simp [hS])
  have hn : l.Nodup := hp.nodup_iff.mpr S.nodup_toList
  have hs (u : Fin 21) : u∈l ↔ u∈S := hp.mem_iff.trans Finset.mem_toList
  have hml : m.length=8 := by simp [m,hl]
  have hms : m.Pairwise (·≤·) := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort
      (le := fun a b : Fin 21=>decide (code C x a≤code C x b))
      (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b=>by rcases le_total (code C x a) (code C x b) with h|h <;> simp [h]) _).imp
    exact fun h=>of_decide_eq_true h
  have hmr : ∀ a∈m, 0≤a ∧ a<8 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
    exact ⟨Nat.zero_le _,tag_bound (fun i=>decide (C.Adj (x i) v))⟩
  have hfilter (p : Nat→Bool) (q : Fin 21→Prop) [DecidablePred q]
      (he : ∀ u, p (code C x u)=decide (q u)) :
      (m.filter p).length=(S.filter q).card := by
    rw [show m=l.map (code C x) from rfl,List.filter_map,List.length_map]
    change (l.filter (fun u=>p (code C x u))).length=_
    rw [show (fun u=>p (code C x u))=(fun u=>decide (q u)) from funext he,
      (hp.filter _).length_eq]
    exact list_card S q
  have hcnt (i : Fin 3) : count m i.val=(S.filter (C.Adj (x i))).card :=
    hfilter (fun a=>a.testBit i.val) (C.Adj (x i)) (fun u=>tag_bit (fun j=>decide (C.Adj (x j) u)) i)
  have hrow (j : Fin 3) : count m j.val≤(if j.val=2 then 3 else 2) := by
    rw [hcnt]
    fin_cases j
    · exact h0.2
    · exact h1.2
    · exact h2.le
  have hcap : cap m=true := by
    unfold cap
    apply List.all_eq_true.mpr
    intro i hi'
    apply decide_eq_true
    exact hrow ⟨i,List.mem_range.mp hi'⟩
  have hgen := gen_complete m 0 hms hmr hcap
  rw [hml] at hgen
  let e : Fin 7 := ⟨edge C x,edge_bound C ht x⟩
  have heq : e.val=edge C x := rfl
  have hfeas : feasible m e.val=true := by
    unfold feasible
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hij : i<j
    · by_cases hb : e.val.testBit (pairBit i j)=true
      · simp only [hij,decide_true,Bool.true_and,hb,Bool.not_true,Bool.false_or]
        apply List.all_eq_true.mpr
        intro a ha
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
        let a : Fin 3 := ⟨i,List.mem_range.mp hi⟩
        let b : Fin 3 := ⟨j,List.mem_range.mp hj⟩
        have hne : a≠b := fun h=>Nat.ne_of_lt hij (congrArg Fin.val h)
        have hbit := edge_bit C x a b hne
        change e.val.testBit (pairBit i j)=decide (C.Adj (x a) (x b)) at hbit
        have hab : C.Adj (x a) (x b) := of_decide_eq_true (hbit.symm.trans hb)
        have haBit : (code C x u).testBit i=decide (C.Adj (x a) u) := tag_bit (fun k=>decide (C.Adj (x k) u)) a
        have hbBit : (code C x u).testBit j=decide (C.Adj (x b) u) := tag_bit (fun k=>decide (C.Adj (x k) u)) b
        rw [haBit,hbBit]
        by_cases hA : C.Adj (x a) u
        · have hB : ¬ C.Adj (x b) u := fun hB=>(C.isIndepSet_neighborSet_of_triangleFree ht u)
            hA.symm hB.symm (x.injective.ne hne) hab
          simp [hB]
        · simp [hA]
      · have hbf : e.val.testBit (pairBit i j)=false := Bool.eq_false_iff.mpr hb
        simp [hbf]
    · simp [hij]
  have hU : (m.filter (fun a=>a.testBit 0 || a.testBit 1)).length =
      (S.filter (fun u=>C.Adj (x 0) u ∨ C.Adj (x 1) u)).card := by
    apply hfilter
    intro u
    rw [show (code C x u).testBit 0 = decide (C.Adj (x 0) u) from tag_bit (fun k=>decide (C.Adj (x k) u)) 0,
      show (code C x u).testBit 1 = decide (C.Adj (x 1) u) from tag_bit (fun k=>decide (C.Adj (x k) u)) 1]
    simp
  have hI' : (m.filter (fun a=>a.testBit 0 && a.testBit 1)).length =
      (S.filter (fun u=>C.Adj (x 0) u ∧ C.Adj (x 1) u)).card := by
    apply hfilter
    intro u
    rw [show (code C x u).testBit 0 = decide (C.Adj (x 0) u) from tag_bit (fun k=>decide (C.Adj (x k) u)) 0,
      show (code C x u).testBit 1 = decide (C.Adj (x 1) u) from tag_bit (fun k=>decide (C.Adj (x k) u)) 1]
    simp
  have hP : (m.filter (fun a=>a.testBit 2 && !a.testBit 0 && !a.testBit 1)).length =
      (S.filter (fun u=>C.Adj (x 2) u ∧ ¬C.Adj (x 0) u ∧ ¬C.Adj (x 1) u)).card := by
    apply hfilter
    intro u
    rw [show (code C x u).testBit 2 = decide (C.Adj (x 2) u) from tag_bit (fun k=>decide (C.Adj (x k) u)) 2,
      show (code C x u).testBit 0 = decide (C.Adj (x 0) u) from tag_bit (fun k=>decide (C.Adj (x k) u)) 0,
      show (code C x u).testBit 1 = decide (C.Adj (x 1) u) from tag_bit (fun k=>decide (C.Adj (x k) u)) 1]
    simp [Bool.and_assoc]
  have hnstar : (!(e.val.testBit 1 && e.val.testBit 2))=true := by
    have h01 := edge_bit C x 0 2 (by decide)
    have h12 := edge_bit C x 1 2 (by decide)
    change e.val.testBit 1=decide (C.Adj (x 0) (x 2)) at h01
    change e.val.testBit 2=decide (C.Adj (x 1) (x 2)) at h12
    rw [h01,h12]
    by_cases ha : C.Adj (x 0) (x 2)
    · have hb : ¬C.Adj (x 1) (x 2) := fun hb=>hNoStar ⟨ha,hb⟩
      simp [ha,hb]
    · simp [ha]
  have hE : extra m e.val=true := by
    simp only [extra,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨?_,hnstar⟩
    have h0c:=hcnt 0
    have h1c:=hcnt 1
    have h2c:=hcnt 2
    change count m 0=_ at h0c
    change count m 1=_ at h1c
    change count m 2=_ at h2c
    rw [h0c,h1c,h2c,hU,hI',hP]
    exact ⟨h0.1,h1.1,h2,hUnion,hShape⟩
  obtain ⟨f,hv⟩ := complete m e hgen hfeas hE
  exact valid_graph C S hi x hx l hl hn (fun u hu=>(hs u).mp hu) m rfl f hv


/- At most one low attachment at every independent eight-set. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ S : Finset (Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) → ((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card≤1) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

/- Some independent eight-set has two or three low attachments; the mixed gate is absent. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, (univ.filter (C.Adj v)).card≤9) →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤8) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21))) →
    (∀ S : Finset (Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) → ((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card≤3) →
    (∃ S : Finset (Fin 21), S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ 2≤((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card) →
    (∀ (S : Finset (Fin 21)) (x : Fin 3 ↪ Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) →
      (∀ i, x i∉S) →
      (1≤(S.filter (C.Adj (x 0))).card ∧ (S.filter (C.Adj (x 0))).card≤2) →
      (1≤(S.filter (C.Adj (x 1))).card ∧ (S.filter (C.Adj (x 1))).card≤2) →
      (S.filter (C.Adj (x 2))).card=3 →
      2≤(S.filter (fun u=>C.Adj (x 0) u ∨ C.Adj (x 1) u)).card →
      ¬(C.Adj (x 0) (x 2) ∧ C.Adj (x 1) (x 2)) →
      ((S.filter (C.Adj (x 0))).card=1 ∨ (S.filter (C.Adj (x 1))).card=1 ∨
       (S.filter (fun u=>C.Adj (x 0) u ∧ C.Adj (x 1) u)).card=0 ∨
       2≤(S.filter (fun u=>C.Adj (x 2) u ∧ ¬C.Adj (x 0) u ∧ ¬C.Adj (x 1) u)).card) → False) →
    ({ Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 11)) ⊑ Cᶜ

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 C ht hd ha he hlow
  by_cases hg : ∃ (S : Finset (Fin 21)) (x : Fin 3 ↪ Fin 21),
      S.card=8 ∧ C.IsIndepSet (S : Set (Fin 21)) ∧ (∀ i, x i∉S) ∧
      (1≤(S.filter (C.Adj (x 0))).card ∧ (S.filter (C.Adj (x 0))).card≤2) ∧
      (1≤(S.filter (C.Adj (x 1))).card ∧ (S.filter (C.Adj (x 1))).card≤2) ∧
      (S.filter (C.Adj (x 2))).card=3 ∧
      2≤(S.filter (fun u=>C.Adj (x 0) u ∨ C.Adj (x 1) u)).card ∧
      ¬(C.Adj (x 0) (x 2) ∧ C.Adj (x 1) (x 2)) ∧
      ((S.filter (C.Adj (x 0))).card=1 ∨ (S.filter (C.Adj (x 1))).card=1 ∨
       (S.filter (fun u=>C.Adj (x 0) u ∧ C.Adj (x 1) u)).card=0 ∨
       2≤(S.filter (fun u=>C.Adj (x 2) u ∧ ¬C.Adj (x 0) u ∧ ¬C.Adj (x 1) u)).card)
  · obtain ⟨S,x,hS,hI,hx,h0,h1,h2,hu,hn,hs⟩:=hg
    exact mixed_embeds C ht S hS hI x hx h0 h1 h2 hu hn hs
  by_cases h1low : ∀ S : Finset (Fin 21), S.card=8 → C.IsIndepSet (S : Set (Fin 21)) → ((univ \ S).filter (fun x=>(S.filter (C.Adj x)).card≤2)).card≤1
  · exact h1 C ht hd ha he h1low
  push Not at h1low
  obtain ⟨S,hS,hI,hc⟩:=h1low
  apply h2 C ht hd ha he hlow ⟨S,hS,hI,by omega⟩
  intro T x hT hTI hx h0 h1' h2' hu hn hs
  exact hg ⟨T,x,hT,hTI,hx,h0,h1',h2',hu,hn,hs⟩
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
