import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Independent-set and two-attachment pruning of the four order-twelve masks.
The parent is by @CharlesDardaman. The finite table is a list of explicit embeddings; every provision is checked by kernel reduction. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1
theorem tagged_partition {α : Type*} (l : List α) (p q : α→Bool) :
    ((l.filter (fun u=>p u && !q u)) ++ (l.filter (fun u=>!p u && q u)) ++
      (l.filter (fun u=>p u && q u)) ++ (l.filter (fun u=>!p u && !q u))).Perm l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    let A := l.filter (fun u=>p u && !q u)
    let B := l.filter (fun u=>!p u && q u)
    let D := l.filter (fun u=>p u && q u)
    let E := l.filter (fun u=>!p u && !q u)
    have hi : (A++B++D++E).Perm l := ih
    cases hp : p u <;> cases hq : q u
    · have h := (List.perm_middle (a:=u) (l₁:=A++B++D) (l₂:=E)).trans (List.Perm.cons u hi)
      simpa [List.filter_cons,hp,hq,A,B,D,E,List.append_assoc] using h
    · have hmid := List.perm_middle (a:=u) (l₁:=A) (l₂:=B++D++E)
      have hh : (u::(A++(B++D++E))).Perm (u::l) := by simpa [List.append_assoc] using List.Perm.cons u hi
      simpa [List.filter_cons,hp,hq,A,B,D,E,List.append_assoc] using hmid.trans hh
    · simpa [List.filter_cons,hp,hq,A,B,D,E,List.append_assoc] using List.Perm.cons u hi
    · have hmid := List.perm_middle (a:=u) (l₁:=A++B) (l₂:=D++E)
      have hh : (u::((A++B)++(D++E))).Perm (u::l) := by simpa [List.append_assoc] using List.Perm.cons u hi
      simpa [List.filter_cons,hp,hq,A,B,D,E,List.append_assoc] using hmid.trans hh

theorem map_constant_filter {α : Type*} (l : List α) (p : α→Bool) (t : α→Nat) (n : Nat)
    (h : ∀ x, p x=true → t x=n) :
    (l.filter p).map t=List.replicate (l.filter p).length n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hx : p x
    · simp [hx,ih]
    · simp [hx,ih,h x hx,List.replicate_succ]


theorem tag_bit0 (p q : Bool) : ((fun (p q : Bool) => (if p then (1:Nat) else 0)+(if q then 2 else 0)) p q).testBit 0=p := by cases p <;> cases q <;> decide
theorem tag_bit1 (p q : Bool) : ((fun (p q : Bool) => (if p then (1:Nat) else 0)+(if q then 2 else 0)) p q).testBit 1=q := by cases p <;> cases q <;> decide

theorem ordered_tags {α : Type*} (l : List α) (p q : α→Bool) (hl : l.length=10) :
    let A := l.filter (fun u=>p u && !q u)
    let B := l.filter (fun u=>!p u && q u)
    let D := l.filter (fun u=>p u && q u)
    let E := l.filter (fun u=>!p u && !q u)
    (A++B++D++E).map (fun u=>(fun (p q : Bool) => (if p then (1:Nat) else 0)+(if q then 2 else 0)) (p u) (q u))=(fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) A.length B.length D.length := by
  dsimp
  have hperm := tagged_partition l p q
  have hh := hperm.length_eq
  simp only [List.length_append,hl] at hh
  simp only [List.map_append]
  rw [map_constant_filter l _ _ 1, map_constant_filter l _ _ 2,
      map_constant_filter l _ _ 3, map_constant_filter l _ _ 0]
  · congr 1
    congr 1
    omega
  all_goals intro x hx; cases hp : p x <;> cases hq : q x <;> simp_all


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem cert0_exists (a b d : Fin 11) (e : Bool)
    (h : a.val+b.val+d.val≤10) (hc : e=true → d.val=0)
    (hg : (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e) :
    ∃ f : List Nat, (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) 0 a.val b.val d.val e f=true := by
  let f : Nat → Nat → Nat → Bool → List Nat := fun
    | 0, 0, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 1, false => [10, 0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 2, false => [10, 0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 3, false => [10, 0, 11, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    | 0, 0, 4, false => [0, 4, 1, 10, 2, 11, 3, 5, 6, 7, 8, 9]
    | 0, 0, 5, false => [0, 5, 1, 10, 2, 11, 3, 4, 6, 7, 8, 9]
    | 0, 1, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 1, false => [10, 1, 11, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 2, false => [10, 1, 11, 2, 3, 0, 4, 5, 6, 7, 8, 9]
    | 0, 1, 3, false => [10, 1, 11, 2, 4, 3, 5, 6, 7, 8, 9, 0]
    | 0, 1, 4, false => [1, 5, 2, 10, 3, 11, 4, 0, 6, 7, 8, 9]
    | 0, 2, 0, false => [10, 11, 0, 2, 1, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2, 0, true => [10, 11, 0, 2, 1, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2, 1, false => [10, 2, 11, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 0, 2, 2, false => [10, 2, 11, 3, 4, 0, 5, 6, 7, 8, 9, 1]
    | 0, 2, 3, false => [2, 10, 3, 11, 4, 5, 0, 1, 6, 7, 8, 9]
    | 0, 3, 0, false => [10, 0, 11, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    | 0, 3, 0, true => [10, 3, 0, 11, 1, 4, 2, 5, 6, 7, 8, 9]
    | 0, 3, 1, false => [10, 3, 11, 0, 4, 1, 5, 6, 7, 8, 9, 2]
    | 0, 3, 2, false => [3, 10, 4, 11, 0, 5, 1, 2, 6, 7, 8, 9]
    | 0, 4, 0, false => [10, 0, 11, 1, 4, 2, 5, 6, 7, 8, 9, 3]
    | 0, 4, 0, true => [10, 4, 0, 11, 1, 5, 2, 3, 6, 7, 8, 9]
    | 0, 4, 1, false => [4, 10, 0, 11, 1, 5, 2, 3, 6, 7, 8, 9]
    | 0, 5, 0, false => [0, 10, 1, 11, 2, 5, 3, 4, 6, 7, 8, 9]
    | 1, 0, 0, false => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 0, true => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 1, false => [10, 1, 11, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 2, false => [10, 1, 11, 2, 3, 0, 4, 5, 6, 7, 8, 9]
    | 1, 0, 3, false => [11, 1, 10, 2, 4, 3, 5, 6, 7, 8, 9, 0]
    | 1, 0, 4, false => [1, 5, 2, 10, 3, 11, 4, 0, 6, 7, 8, 9]
    | 1, 1, 0, false => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 0, true => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 1, false => [10, 2, 11, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 1, 1, 2, false => [10, 2, 11, 3, 4, 0, 5, 6, 7, 8, 9, 1]
    | 1, 1, 3, false => [5, 2, 10, 3, 11, 4, 6, 7, 8, 9, 1, 0]
    | 1, 2, 0, false => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 2, 0, true => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 2, 1, false => [10, 3, 11, 0, 4, 1, 5, 6, 7, 8, 9, 2]
    | 1, 2, 2, false => [10, 0, 5, 3, 6, 4, 7, 11, 1, 2, 8, 9]
    | 1, 3, 0, false => [10, 0, 11, 1, 4, 2, 5, 6, 7, 8, 9, 3]
    | 1, 3, 0, true => [10, 0, 1, 11, 2, 4, 3, 5, 6, 7, 8, 9]
    | 1, 3, 1, false => [10, 0, 5, 4, 6, 1, 7, 11, 2, 3, 8, 9]
    | 1, 4, 0, false => [10, 0, 1, 11, 2, 5, 3, 4, 6, 7, 8, 9]
    | 1, 4, 0, true => [10, 0, 1, 11, 2, 5, 3, 4, 6, 7, 8, 9]
    | 2, 0, 0, false => [10, 11, 2, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 0, 0, true => [10, 11, 2, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 0, 1, false => [10, 2, 11, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 0, 2, false => [11, 2, 10, 3, 4, 1, 5, 6, 7, 8, 9, 0]
    | 2, 0, 3, false => [2, 11, 3, 10, 4, 5, 0, 1, 6, 7, 8, 9]
    | 2, 1, 0, false => [10, 11, 2, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 1, 0, true => [10, 11, 2, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 1, 1, false => [10, 3, 11, 0, 4, 1, 5, 6, 7, 8, 9, 2]
    | 2, 1, 2, false => [5, 3, 10, 4, 11, 1, 6, 7, 8, 9, 2, 0]
    | 2, 2, 0, false => [10, 11, 2, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 2, 0, true => [10, 11, 2, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 2, 1, false => [10, 0, 5, 4, 6, 1, 7, 11, 2, 3, 8, 9]
    | 2, 3, 0, false => [10, 0, 2, 11, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 3, 0, true => [10, 0, 2, 11, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 3, 1, false => [6, 0, 10, 5, 7, 2, 8, 11, 3, 4, 9, 1]
    | 2, 4, 0, false => [10, 0, 2, 11, 3, 1, 4, 5, 6, 7, 8, 9]
    | 2, 4, 0, true => [10, 0, 2, 11, 3, 1, 4, 5, 6, 7, 8, 9]
    | 3, 0, 0, false => [10, 0, 11, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    | 3, 0, 0, true => [3, 11, 10, 0, 4, 1, 5, 6, 7, 8, 9, 2]
    | 3, 0, 1, false => [11, 3, 10, 1, 4, 2, 5, 6, 7, 8, 9, 0]
    | 3, 0, 2, false => [3, 11, 4, 10, 2, 5, 0, 1, 6, 7, 8, 9]
    | 3, 1, 0, false => [10, 0, 11, 1, 4, 2, 5, 6, 7, 8, 9, 3]
    | 3, 1, 0, true => [3, 11, 10, 0, 4, 1, 5, 6, 7, 8, 9, 2]
    | 3, 1, 1, false => [5, 4, 10, 1, 11, 2, 6, 7, 8, 9, 3, 0]
    | 3, 2, 0, false => [10, 0, 5, 1, 6, 2, 7, 11, 3, 4, 8, 9]
    | 3, 2, 0, true => [3, 11, 10, 0, 4, 1, 5, 6, 7, 8, 9, 2]
    | 3, 2, 1, false => [6, 0, 10, 5, 7, 2, 8, 11, 3, 4, 9, 1]
    | 3, 3, 0, false => [0, 10, 1, 3, 2, 4, 6, 11, 5, 7, 8, 9]
    | 3, 3, 0, true => [3, 0, 10, 11, 4, 1, 5, 6, 7, 8, 9, 2]
    | 3, 4, 0, false => [0, 10, 1, 3, 2, 4, 7, 11, 5, 6, 8, 9]
    | 3, 4, 0, true => [3, 0, 10, 11, 4, 1, 5, 6, 7, 8, 9, 2]
    | 4, 0, 0, false => [11, 1, 10, 2, 4, 3, 5, 6, 7, 8, 9, 0]
    | 4, 0, 0, true => [11, 4, 0, 10, 1, 5, 2, 3, 6, 7, 8, 9]
    | 4, 0, 1, false => [4, 11, 2, 10, 3, 5, 0, 1, 6, 7, 8, 9]
    | 4, 1, 0, false => [5, 1, 10, 2, 11, 3, 6, 7, 8, 9, 4, 0]
    | 4, 1, 0, true => [11, 4, 0, 10, 1, 5, 2, 3, 6, 7, 8, 9]
    | 4, 2, 0, false => [6, 0, 10, 2, 7, 3, 8, 11, 4, 5, 9, 1]
    | 4, 2, 0, true => [11, 4, 0, 10, 1, 5, 2, 3, 6, 7, 8, 9]
    | 4, 3, 0, false => [0, 4, 11, 10, 1, 5, 2, 3, 7, 8, 9, 6]
    | 4, 3, 0, true => [0, 4, 11, 10, 1, 5, 2, 3, 7, 8, 9, 6]
    | 5, 0, 0, false => [2, 11, 3, 10, 4, 5, 0, 1, 6, 7, 8, 9]
    | _, _, _, _ => []
  have hh : ∀ a b d : Fin 11, ∀ e : Bool, a.val+b.val+d.val≤10 →
      (e=true → d.val=0) → (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e →
      (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) 0 a.val b.val d.val e (f a.val b.val d.val e)=true := by decide
  exact ⟨_,hh a b d e h hc hg⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem cert1_exists (a b d : Fin 11) (e : Bool)
    (h : a.val+b.val+d.val≤10) (hc : e=true → d.val=0)
    (hg : (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e) :
    ∃ f : List Nat, (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) 1 a.val b.val d.val e f=true := by
  let f : Nat → Nat → Nat → Bool → List Nat := fun
    | 0, 0, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 1, false => [10, 0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 2, false => [10, 0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 3, false => [0, 10, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 4, false => [4, 0, 10, 1, 11, 2, 5, 6, 7, 3, 8, 9]
    | 0, 0, 5, false => [5, 0, 10, 1, 11, 2, 6, 7, 8, 3, 4, 9]
    | 0, 1, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 1, false => [10, 1, 11, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 2, false => [10, 1, 11, 2, 3, 0, 4, 5, 6, 7, 8, 9]
    | 0, 1, 3, false => [1, 10, 2, 11, 3, 4, 0, 5, 6, 7, 8, 9]
    | 0, 1, 4, false => [5, 1, 10, 2, 11, 3, 6, 7, 8, 4, 0, 9]
    | 0, 2, 0, false => [10, 11, 0, 2, 1, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2, 0, true => [10, 11, 0, 2, 1, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2, 1, false => [10, 2, 11, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 0, 2, 2, false => [10, 2, 11, 3, 4, 0, 5, 6, 7, 1, 8, 9]
    | 0, 2, 3, false => [2, 10, 3, 11, 4, 5, 0, 1, 6, 7, 8, 9]
    | 0, 3, 0, false => [10, 0, 11, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    | 0, 3, 0, true => [10, 3, 0, 11, 1, 4, 2, 5, 6, 7, 8, 9]
    | 0, 3, 1, false => [10, 3, 11, 0, 4, 1, 5, 6, 7, 2, 8, 9]
    | 0, 3, 2, false => [10, 3, 11, 4, 5, 0, 6, 7, 8, 1, 2, 9]
    | 0, 4, 0, false => [10, 0, 11, 1, 4, 2, 5, 6, 7, 3, 8, 9]
    | 0, 4, 0, true => [10, 4, 0, 11, 1, 5, 2, 3, 6, 7, 8, 9]
    | 0, 4, 1, false => [10, 4, 11, 0, 5, 1, 6, 7, 8, 2, 3, 9]
    | 0, 5, 0, false => [10, 0, 11, 1, 5, 2, 6, 7, 8, 3, 4, 9]
    | 1, 0, 0, false => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 0, true => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 1, false => [10, 1, 11, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 2, false => [1, 10, 2, 11, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 3, false => [4, 1, 10, 2, 11, 3, 5, 6, 7, 0, 8, 9]
    | 1, 0, 4, false => [5, 1, 10, 2, 11, 3, 6, 7, 8, 4, 0, 9]
    | 1, 1, 0, false => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 0, true => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 1, false => [10, 2, 11, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 1, 1, 2, false => [2, 10, 3, 11, 0, 4, 1, 5, 6, 7, 8, 9]
    | 1, 1, 3, false => [5, 2, 10, 3, 11, 4, 6, 7, 8, 0, 1, 9]
    | 1, 2, 0, false => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 2, 0, true => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 1, 2, 1, false => [10, 3, 11, 0, 4, 1, 5, 6, 7, 2, 8, 9]
    | 1, 2, 2, false => [3, 10, 4, 11, 0, 5, 1, 2, 6, 7, 8, 9]
    | 1, 3, 0, false => [10, 0, 11, 1, 4, 2, 5, 6, 7, 3, 8, 9]
    | 1, 3, 0, true => [10, 0, 1, 11, 2, 4, 3, 5, 6, 7, 8, 9]
    | 1, 3, 1, false => [10, 4, 11, 0, 5, 1, 6, 7, 8, 2, 3, 9]
    | 1, 4, 0, false => [10, 0, 11, 1, 5, 2, 6, 7, 8, 3, 4, 9]
    | 1, 4, 0, true => [10, 0, 1, 11, 2, 5, 3, 4, 6, 7, 8, 9]
    | 2, 0, 0, false => [10, 0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 2, 0, 0, true => [11, 10, 0, 2, 1, 3, 4, 5, 6, 7, 8, 9]
    | 2, 0, 1, false => [2, 10, 0, 11, 1, 3, 4, 5, 6, 7, 8, 9]
    | 2, 0, 2, false => [11, 2, 10, 3, 4, 0, 5, 6, 7, 1, 8, 9]
    | 2, 0, 3, false => [5, 2, 10, 3, 11, 4, 6, 7, 8, 0, 1, 9]
    | 2, 1, 0, false => [10, 0, 11, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    | 2, 1, 0, true => [11, 10, 0, 2, 1, 3, 4, 5, 6, 7, 8, 9]
    | 2, 1, 1, false => [3, 10, 0, 11, 1, 4, 2, 5, 6, 7, 8, 9]
    | 2, 1, 2, false => [5, 3, 10, 4, 11, 0, 6, 7, 8, 1, 2, 9]
    | 2, 2, 0, false => [10, 0, 11, 1, 4, 2, 5, 6, 7, 3, 8, 9]
    | 2, 2, 0, true => [0, 10, 11, 2, 1, 3, 4, 5, 6, 7, 8, 9]
    | 2, 2, 1, false => [4, 10, 0, 11, 1, 5, 2, 3, 6, 7, 8, 9]
    | 2, 3, 0, false => [10, 0, 11, 1, 5, 2, 6, 7, 8, 3, 4, 9]
    | 2, 3, 0, true => [0, 10, 11, 2, 1, 3, 5, 6, 7, 4, 8, 9]
    | 2, 3, 1, false => [6, 2, 11, 5, 7, 1, 8, 10, 0, 3, 4, 9]
    | 2, 4, 0, false => [10, 0, 2, 1, 3, 11, 4, 5, 6, 7, 8, 9]
    | 2, 4, 0, true => [0, 10, 11, 2, 1, 3, 6, 7, 8, 4, 5, 9]
    | 3, 0, 0, false => [0, 10, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9]
    | 3, 0, 0, true => [3, 11, 10, 0, 4, 1, 5, 6, 7, 2, 8, 9]
    | 3, 0, 1, false => [11, 3, 10, 4, 5, 0, 6, 7, 8, 1, 2, 9]
    | 3, 0, 2, false => [11, 3, 10, 4, 5, 0, 6, 7, 8, 1, 2, 9]
    | 3, 1, 0, false => [0, 10, 1, 11, 2, 4, 3, 5, 6, 7, 8, 9]
    | 3, 1, 0, true => [3, 11, 10, 0, 4, 1, 5, 6, 7, 2, 8, 9]
    | 3, 1, 1, false => [11, 4, 10, 3, 5, 0, 6, 7, 8, 1, 2, 9]
    | 3, 2, 0, false => [0, 10, 1, 11, 2, 5, 3, 4, 6, 7, 8, 9]
    | 3, 2, 0, true => [3, 11, 10, 0, 4, 1, 5, 6, 7, 2, 8, 9]
    | 3, 2, 1, false => [6, 0, 10, 5, 7, 3, 8, 11, 4, 1, 2, 9]
    | 3, 3, 0, false => [0, 10, 1, 3, 2, 4, 6, 11, 5, 7, 8, 9]
    | 3, 3, 0, true => [3, 0, 10, 11, 4, 1, 5, 6, 7, 2, 8, 9]
    | 3, 4, 0, false => [3, 0, 10, 11, 4, 1, 5, 6, 7, 2, 8, 9]
    | 3, 4, 0, true => [3, 0, 10, 11, 4, 1, 5, 6, 7, 2, 8, 9]
    | 4, 0, 0, false => [11, 3, 10, 4, 5, 0, 6, 7, 8, 1, 2, 9]
    | 4, 0, 0, true => [4, 11, 10, 0, 5, 1, 6, 7, 8, 2, 3, 9]
    | 4, 0, 1, false => [11, 4, 10, 3, 5, 0, 6, 7, 8, 1, 2, 9]
    | 4, 1, 0, false => [11, 3, 10, 4, 5, 0, 6, 7, 8, 1, 2, 9]
    | 4, 1, 0, true => [4, 11, 10, 0, 5, 1, 6, 7, 8, 2, 3, 9]
    | 4, 2, 0, false => [4, 11, 10, 0, 5, 1, 6, 7, 8, 2, 3, 9]
    | 4, 2, 0, true => [4, 11, 10, 0, 5, 1, 6, 7, 8, 2, 3, 9]
    | 4, 3, 0, false => [4, 0, 10, 11, 5, 1, 6, 7, 8, 2, 3, 9]
    | 4, 3, 0, true => [4, 0, 10, 11, 5, 1, 6, 7, 8, 2, 3, 9]
    | 5, 0, 0, false => [11, 3, 10, 4, 5, 0, 6, 7, 8, 1, 2, 9]
    | _, _, _, _ => []
  have hh : ∀ a b d : Fin 11, ∀ e : Bool, a.val+b.val+d.val≤10 →
      (e=true → d.val=0) → (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e →
      (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) 1 a.val b.val d.val e (f a.val b.val d.val e)=true := by decide
  exact ⟨_,hh a b d e h hc hg⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem cert2_exists (a b d : Fin 11) (e : Bool)
    (h : a.val+b.val+d.val≤10) (hc : e=true → d.val=0)
    (hg : (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e) :
    ∃ f : List Nat, (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) 2 a.val b.val d.val e f=true := by
  let f : Nat → Nat → Nat → Bool → List Nat := fun
    | 0, 0, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 1, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 2, false => [10, 0, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 3, false => [10, 0, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 4, false => [10, 0, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 5, false => [10, 0, 1, 11, 2, 3, 5, 4, 6, 7, 8, 9]
    | 0, 1, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 1, false => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 2, false => [10, 1, 2, 11, 0, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 3, false => [10, 1, 2, 11, 3, 0, 4, 5, 6, 7, 8, 9]
    | 0, 1, 4, false => [10, 1, 2, 11, 3, 4, 5, 0, 6, 7, 8, 9]
    | 0, 2, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2, 1, false => [10, 11, 2, 0, 3, 4, 5, 6, 1, 7, 8, 9]
    | 0, 2, 2, false => [10, 2, 3, 11, 0, 1, 4, 5, 6, 7, 8, 9]
    | 0, 2, 3, false => [10, 2, 3, 11, 4, 0, 5, 1, 6, 7, 8, 9]
    | 0, 3, 0, false => [10, 11, 0, 1, 3, 4, 5, 6, 2, 7, 8, 9]
    | 0, 3, 0, true => [10, 11, 0, 1, 3, 4, 5, 6, 2, 7, 8, 9]
    | 0, 3, 1, false => [10, 3, 11, 0, 4, 5, 1, 6, 7, 2, 8, 9]
    | 0, 3, 2, false => [10, 3, 4, 11, 0, 1, 5, 2, 6, 7, 8, 9]
    | 0, 4, 0, false => [10, 0, 11, 1, 4, 5, 2, 6, 7, 3, 8, 9]
    | 0, 4, 0, true => [10, 0, 11, 1, 4, 5, 2, 6, 7, 3, 8, 9]
    | 0, 4, 1, false => [10, 4, 0, 11, 1, 2, 5, 3, 6, 7, 8, 9]
    | 0, 5, 0, false => [10, 0, 1, 11, 2, 3, 5, 4, 6, 7, 8, 9]
    | 1, 0, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 1, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 2, false => [10, 1, 2, 11, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 3, false => [10, 1, 2, 11, 3, 0, 4, 5, 6, 7, 8, 9]
    | 1, 0, 4, false => [10, 1, 2, 11, 3, 4, 5, 0, 6, 7, 8, 9]
    | 1, 1, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 1, false => [10, 11, 2, 1, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 2, false => [10, 2, 3, 11, 0, 1, 4, 5, 6, 7, 8, 9]
    | 1, 1, 3, false => [10, 2, 3, 11, 4, 0, 5, 1, 6, 7, 8, 9]
    | 1, 2, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 2, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 2, 1, false => [10, 11, 3, 1, 0, 4, 5, 6, 2, 7, 8, 9]
    | 1, 2, 2, false => [10, 3, 4, 11, 0, 1, 5, 2, 6, 7, 8, 9]
    | 1, 3, 0, false => [10, 11, 1, 2, 0, 4, 5, 6, 3, 7, 8, 9]
    | 1, 3, 0, true => [10, 11, 1, 2, 0, 4, 5, 6, 3, 7, 8, 9]
    | 1, 3, 1, false => [10, 4, 11, 1, 0, 5, 2, 6, 7, 3, 8, 9]
    | 1, 4, 0, false => [10, 1, 11, 2, 0, 5, 3, 6, 7, 4, 8, 9]
    | 1, 4, 0, true => [10, 1, 11, 2, 0, 5, 3, 6, 7, 4, 8, 9]
    | 2, 0, 0, false => [10, 11, 2, 3, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 0, 0, true => [10, 11, 2, 3, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 0, 1, false => [10, 11, 2, 3, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 0, 2, false => [10, 2, 3, 11, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 0, 3, false => [10, 2, 3, 11, 4, 0, 5, 1, 6, 7, 8, 9]
    | 2, 1, 0, false => [10, 11, 2, 3, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 1, 0, true => [10, 11, 2, 3, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 1, 1, false => [10, 11, 3, 2, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 1, 2, false => [10, 3, 4, 11, 0, 1, 5, 2, 6, 7, 8, 9]
    | 2, 2, 0, false => [10, 11, 2, 3, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 2, 0, true => [10, 11, 2, 3, 0, 1, 4, 5, 6, 7, 8, 9]
    | 2, 2, 1, false => [10, 11, 4, 2, 0, 1, 5, 6, 3, 7, 8, 9]
    | 2, 3, 0, false => [10, 11, 2, 3, 0, 1, 5, 6, 4, 7, 8, 9]
    | 2, 3, 0, true => [10, 11, 2, 3, 0, 1, 5, 6, 4, 7, 8, 9]
    | 2, 3, 1, false => [10, 5, 11, 2, 0, 1, 3, 6, 7, 4, 8, 9]
    | 2, 4, 0, false => [10, 2, 11, 3, 0, 1, 4, 6, 7, 5, 8, 9]
    | 2, 4, 0, true => [10, 2, 11, 3, 0, 1, 4, 6, 7, 5, 8, 9]
    | 3, 0, 0, false => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 0, 0, true => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 0, 1, false => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 0, 2, false => [10, 3, 4, 11, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 1, 0, false => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 1, 0, true => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 1, 1, false => [10, 11, 4, 3, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 2, 0, false => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 2, 0, true => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 3, 2, 1, false => [10, 11, 5, 3, 0, 1, 6, 2, 4, 7, 8, 9]
    | 3, 3, 0, false => [10, 11, 3, 4, 0, 1, 6, 2, 5, 7, 8, 9]
    | 3, 3, 0, true => [10, 11, 3, 4, 0, 1, 6, 2, 5, 7, 8, 9]
    | 3, 4, 0, false => [10, 3, 11, 4, 0, 1, 5, 2, 7, 6, 8, 9]
    | 3, 4, 0, true => [10, 3, 11, 4, 0, 1, 5, 2, 7, 6, 8, 9]
    | 4, 0, 0, false => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 4, 0, 0, true => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 4, 0, 1, false => [10, 4, 0, 11, 1, 2, 5, 3, 6, 7, 8, 9]
    | 4, 1, 0, false => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 4, 1, 0, true => [10, 11, 3, 4, 0, 1, 5, 2, 6, 7, 8, 9]
    | 4, 2, 0, false => [10, 11, 3, 4, 0, 1, 6, 2, 5, 7, 8, 9]
    | 4, 2, 0, true => [10, 11, 3, 4, 0, 1, 6, 2, 5, 7, 8, 9]
    | 4, 3, 0, false => [10, 3, 11, 4, 0, 1, 5, 2, 7, 6, 8, 9]
    | 4, 3, 0, true => [10, 3, 11, 4, 0, 1, 5, 2, 7, 6, 8, 9]
    | 5, 0, 0, false => [10, 0, 1, 11, 2, 3, 5, 4, 6, 7, 8, 9]
    | _, _, _, _ => []
  have hh : ∀ a b d : Fin 11, ∀ e : Bool, a.val+b.val+d.val≤10 →
      (e=true → d.val=0) → (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e →
      (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) 2 a.val b.val d.val e (f a.val b.val d.val e)=true := by decide
  exact ⟨_,hh a b d e h hc hg⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 40000 in
theorem cert3_exists (a b d : Fin 11) (e : Bool)
    (h : a.val+b.val+d.val≤10) (hc : e=true → d.val=0)
    (hg : (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e) :
    ∃ f : List Nat, (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) 3 a.val b.val d.val e f=true := by
  let f : Nat → Nat → Nat → Bool → List Nat := fun
    | 0, 0, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 1, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 2, false => [10, 0, 11, 2, 1, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 3, false => [10, 0, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 4, false => [0, 10, 1, 2, 11, 3, 4, 5, 6, 7, 8, 9]
    | 0, 0, 5, false => [0, 10, 1, 2, 11, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 1, false => [10, 11, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 2, false => [10, 1, 11, 0, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 1, 3, false => [10, 1, 2, 11, 3, 4, 5, 6, 7, 8, 9, 0]
    | 0, 1, 4, false => [1, 10, 2, 3, 11, 4, 0, 5, 6, 7, 8, 9]
    | 0, 2, 0, false => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2, 0, true => [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    | 0, 2, 1, false => [10, 11, 2, 0, 3, 1, 4, 5, 6, 7, 8, 9]
    | 0, 2, 2, false => [10, 2, 11, 0, 3, 4, 5, 1, 6, 7, 8, 9]
    | 0, 2, 3, false => [2, 10, 3, 4, 11, 0, 1, 5, 6, 7, 8, 9]
    | 0, 3, 0, false => [10, 11, 0, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    | 0, 3, 0, true => [10, 11, 0, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    | 0, 3, 1, false => [10, 11, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 0, 3, 2, false => [10, 3, 5, 6, 4, 7, 11, 0, 1, 8, 2, 9]
    | 0, 4, 0, false => [10, 11, 0, 1, 4, 2, 3, 5, 6, 7, 8, 9]
    | 0, 4, 0, true => [10, 11, 0, 1, 4, 2, 3, 5, 6, 7, 8, 9]
    | 0, 4, 1, false => [10, 4, 5, 6, 0, 7, 11, 1, 2, 8, 3, 9]
    | 0, 5, 0, false => [10, 0, 5, 6, 1, 7, 11, 2, 3, 8, 4, 9]
    | 1, 0, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 1, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 2, false => [10, 1, 2, 11, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 0, 3, false => [1, 10, 2, 3, 11, 0, 4, 5, 6, 7, 8, 9]
    | 1, 0, 4, false => [1, 10, 2, 3, 11, 4, 0, 5, 6, 7, 8, 9]
    | 1, 1, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 1, false => [10, 11, 2, 1, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 1, 2, false => [10, 2, 3, 11, 0, 4, 5, 6, 7, 8, 9, 1]
    | 1, 1, 3, false => [2, 10, 3, 4, 11, 0, 1, 5, 6, 7, 8, 9]
    | 1, 2, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 2, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 2, 1, false => [10, 11, 3, 1, 0, 2, 4, 5, 6, 7, 8, 9]
    | 1, 2, 2, false => [10, 3, 0, 5, 4, 6, 11, 1, 2, 7, 8, 9]
    | 1, 3, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 3, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 3, 1, false => [10, 11, 4, 1, 0, 2, 3, 5, 6, 7, 8, 9]
    | 1, 4, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 1, 4, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 0, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 0, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 0, 1, false => [10, 2, 0, 11, 1, 3, 4, 5, 6, 7, 8, 9]
    | 2, 0, 2, false => [2, 10, 11, 3, 4, 0, 1, 5, 6, 7, 8, 9]
    | 2, 0, 3, false => [2, 10, 3, 4, 11, 0, 1, 5, 6, 7, 8, 9]
    | 2, 1, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 1, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 1, 1, false => [10, 3, 0, 11, 1, 4, 5, 6, 7, 8, 9, 2]
    | 2, 1, 2, false => [3, 10, 11, 4, 2, 0, 1, 5, 6, 7, 8, 9]
    | 2, 2, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 2, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 2, 1, false => [10, 4, 0, 5, 1, 6, 11, 2, 3, 7, 8, 9]
    | 2, 3, 0, false => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 3, 0, true => [10, 11, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9]
    | 2, 3, 1, false => [10, 5, 0, 6, 1, 7, 11, 2, 3, 8, 4, 9]
    | 2, 4, 0, false => [10, 1, 0, 6, 2, 7, 11, 3, 4, 8, 5, 9]
    | 2, 4, 0, true => [2, 10, 11, 3, 4, 0, 1, 5, 6, 7, 8, 9]
    | 3, 0, 0, false => [10, 0, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9]
    | 3, 0, 0, true => [11, 10, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 3, 0, 1, false => [11, 10, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 3, 0, 2, false => [3, 10, 4, 0, 11, 1, 2, 5, 6, 7, 8, 9]
    | 3, 1, 0, false => [10, 0, 1, 11, 2, 4, 5, 6, 7, 8, 9, 3]
    | 3, 1, 0, true => [11, 10, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 3, 1, 1, false => [11, 10, 4, 0, 3, 1, 2, 5, 6, 7, 8, 9]
    | 3, 2, 0, false => [10, 1, 0, 5, 2, 6, 11, 3, 4, 7, 8, 9]
    | 3, 2, 0, true => [11, 10, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 3, 2, 1, false => [5, 10, 11, 2, 3, 0, 1, 4, 6, 7, 8, 9]
    | 3, 3, 0, false => [10, 1, 0, 6, 2, 7, 11, 3, 4, 8, 5, 9]
    | 3, 3, 0, true => [2, 10, 11, 3, 4, 0, 1, 5, 6, 7, 8, 9]
    | 3, 4, 0, false => [0, 10, 1, 2, 3, 7, 11, 4, 5, 8, 6, 9]
    | 3, 4, 0, true => [0, 10, 1, 2, 3, 7, 11, 4, 5, 8, 6, 9]
    | 4, 0, 0, false => [11, 10, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 4, 0, 0, true => [11, 10, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 4, 0, 1, false => [4, 10, 0, 1, 11, 2, 3, 5, 6, 7, 8, 9]
    | 4, 1, 0, false => [11, 10, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 4, 1, 0, true => [11, 10, 3, 0, 4, 1, 2, 5, 6, 7, 8, 9]
    | 4, 2, 0, false => [2, 10, 11, 3, 4, 0, 1, 5, 6, 7, 8, 9]
    | 4, 2, 0, true => [2, 10, 11, 3, 4, 0, 1, 5, 6, 7, 8, 9]
    | 4, 3, 0, false => [0, 10, 1, 2, 4, 3, 11, 5, 6, 7, 8, 9]
    | 4, 3, 0, true => [0, 10, 1, 2, 4, 3, 11, 5, 6, 7, 8, 9]
    | 5, 0, 0, false => [0, 10, 1, 2, 11, 3, 4, 5, 6, 7, 8, 9]
    | _, _, _, _ => []
  have hh : ∀ a b d : Fin 11, ∀ e : Bool, a.val+b.val+d.val≤10 →
      (e=true → d.val=0) → (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e →
      (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) 3 a.val b.val d.val e (f a.val b.val d.val e)=true := by decide
  exact ⟨_,hh a b d e h hc hg⟩

theorem cert_exists (m : Fin 4) (a b d : Fin 11) (e : Bool)
    (h : a.val+b.val+d.val≤10) (hc : e=true → d.val=0)
    (hg : (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (a.val+d.val) (b.val+d.val) d.val e) :
    ∃ f : List Nat, (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) m a.val b.val d.val e f=true := by
  fin_cases m
  · exact cert0_exists a b d e h hc hg
  · exact cert1_exists a b d e h hc hg
  · exact cert2_exists a b d e h hc hg
  · exact cert3_exists a b d e h hc hg
theorem list_card {α : Type*} [DecidableEq α] (S : Finset α) (p : α→Prop)
    [DecidablePred p] : (S.toList.filter (fun x=>decide (p x))).length=(S.filter p).card := by
  have hEq : (S.toList.filter (fun x=>decide (p x))).toFinset=S.filter p := by
    ext x
    simp
  rw [←hEq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]

theorem valid_graph (m : Fin 4) (C : SimpleGraph (Fin 23)) (S : Finset (Fin 23)) (hS : S.card=10)
    (hI : C.IsIndepSet (S : Set (Fin 23))) (x y : Fin 23) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
    (l : List (Fin 23)) (hl : l.length=10) (hn : l.Nodup) (hs : ∀ u∈l,u∈S)
    (a b d : Nat)
    (hcat : l.map (fun u=>(fun (p q : Bool) => (if p then (1:Nat) else 0)+(if q then 2 else 0)) (decide (C.Adj x u)) (decide (C.Adj y u)))=(fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)
    (f : List Nat) (hf : (fun (m : Fin 4) (a b d : Nat) (adj : Bool) (f : List Nat) => decide (f.length=12) && decide f.Nodup && f.all (fun i=>decide (i<12)) && (List.range 12).all (fun i=>(List.range 12).all (fun j=> !(decide (i≠j) && !((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i j*12+max i j)) || !(fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d adj f[i]! f[j]!))) m a b d (decide (C.Adj x y)) f=true) : (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
  classical
  dsimp only at hf
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hfl,hfn⟩,hfr⟩,hcheck⟩:=hf
  let g (i : Fin 12) := if hi : i.val<10 then l[i.val]'(by omega) else if i.val=10 then x else y
  have gS (i : Fin 12) (hi : i.val<10) : g i∈S := by
    simp only [g,dif_pos hi]
    exact hs _ (List.getElem_mem _)
  have gNot (i : Fin 12) (hi : ¬i.val<10) : g i∉S := by
    simp only [g,dif_neg hi]
    split <;> assumption
  have gInj : Function.Injective g := by
    intro i j heq
    by_cases hi : i.val<10 <;> by_cases hj : j.val<10
    · simp only [g,dif_pos hi,dif_pos hj] at heq
      exact Fin.ext (hn.getElem_inj_iff.mp heq)
    · exact (gNot j hj (heq ▸ gS i hi)).elim
    · exact (gNot i hi (heq.symm ▸ gS j hj)).elim
    · simp only [g,dif_neg hi,dif_neg hj] at heq
      by_cases hi10 : i.val=10 <;> by_cases hj10 : j.val=10
      · exact Fin.ext (by omega)
      · simp [hi10,hj10] at heq; exact (hxy heq).elim
      · simp [hi10,hj10] at heq; exact (hxy heq.symm).elim
      · exact Fin.ext (by omega)
  have lowHigh (i j : Fin 12) (hi : i.val<10) (hj : ¬j.val<10) (ha : C.Adj (g i) (g j)) :
      (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i.val]!).testBit (j.val-10)=true := by
    have hl' : i.val<l.length := by omega
    have hcl : i.val<((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d).length := by rw [←hcat,List.length_map]; omega
    rw [←hcat,getElem!_pos _ _ (by simp [hl']),List.getElem_map]
    have he : (j.val-10=0 ∨ j.val-10=1) := by omega
    rcases he with he|he
    · rw [he,tag_bit0]
      have hj10 : j.val=10 := by omega
      simpa [g,hi,hj,hj10,C.adj_comm] using ha
    · rw [he,tag_bit1]
      have hj10 : j.val≠10 := by omega
      simpa [g,hi,hj,hj10,C.adj_comm] using ha
  have sound (i j : Fin 12) (ha : C.Adj (g i) (g j)) : (fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d (decide (C.Adj x y)) i.val j.val=true := by
    by_cases hi : i.val<10 <;> by_cases hj : j.val<10
    · exact (hI (gS i hi) (gS j hj) ha.ne ha).elim
    · simpa [hi,hj] using lowHigh i j hi hj ha
    · simpa [hi,hj] using lowHigh j i hj hi ha.symm
    · have hne : i≠j := fun h=>ha.ne (congrArg g h)
      have hval : i.val≠j.val := fun h=>hne (Fin.ext h)
      have hxy' : C.Adj x y := by
        by_cases hi10 : i.val=10 <;> by_cases hj10 : j.val=10
        · omega
        · simpa [g,hi,hj,hi10,hj10] using ha
        · simpa [g,hi,hj,hi10,hj10,C.adj_comm] using ha
        · omega
      simp [hi,hj,hval,hxy']
  let idx (i : Fin 12) : Fin 12 :=
    ⟨f[i.val]!,by apply hfr; rw [getElem!_pos f i.val (by omega)]; exact List.getElem_mem _⟩
  have idxInj : Function.Injective idx := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change f[i.val]! = f[j.val]! at hh
    rw [getElem!_pos f i.val (by omega),getElem!_pos f j.val (by omega)] at hh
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
  change (fun (a b d : Nat) (adj : Bool) (i j : Nat) => if i<10 then if j<10 then false else (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[i]!).testBit (j-10) else if j<10 then (((fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) a b d)[j]!).testBit (i-10) else (decide (i≠j)) && adj) a b d (decide (C.Adj x y)) f[i.val]! f[j.val]! = true at hs'
  have htb : ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit (min i.val j.val*12+max i.val j.val)=false := by simpa using h.2
  dsimp only at hs'
  rw [htb,hs'] at hc
  simp [hn'] at hc

theorem two_small_attachments (m : Fin 4) (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 23)) (hS : S.card=10) (hI : C.IsIndepSet (S : Set (Fin 23)))
    (x y : Fin 23) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
    (hgate : (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
        (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))) : (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
  classical
  let p (u : Fin 23) := decide (C.Adj x u)
  let q (u : Fin 23) := decide (C.Adj y u)
  let l0 := S.toList
  let A := l0.filter (fun u=>p u && !q u)
  let B := l0.filter (fun u=>!p u && q u)
  let D := l0.filter (fun u=>p u && q u)
  let E := l0.filter (fun u=>!p u && !q u)
  let l := A++B++D++E
  have hperm : l.Perm l0 := tagged_partition l0 p q
  have hl : l.length=10 := hperm.length_eq.trans (by simp [l0,hS])
  have hn : l.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hs : ∀ u∈l,u∈S := fun u hu=>Finset.mem_toList.mp (hperm.mem_iff.mp hu)
  have hcat : l.map (fun u=>(fun (p q : Bool) => (if p then (1:Nat) else 0)+(if q then 2 else 0)) (p u) (q u))=(fun (a b d : Nat) => List.replicate a 1 ++ List.replicate b 2 ++ List.replicate d 3 ++ List.replicate (10-a-b-d) 0) A.length B.length D.length :=
    ordered_tags l0 p q (by simp [l0,hS])
  have hsum : A.length+B.length+D.length≤10 := by
    simp only [l,List.length_append] at hl
    omega
  have hP : (S.filter (C.Adj x)).card=A.length+D.length := by
    rw [←list_card]
    change (l0.filter p).length=_
    rw [←(hperm.filter p).length_eq]
    unfold l A B D E
    simp only [List.filter_append,List.filter_filter,List.length_append]
    have hp1 : (fun u=>p u && (p u && !q u)) = (fun u=>p u && !q u) := by funext u; cases p u <;> cases q u <;> rfl
    have hp2 : (fun u=>p u && (!p u && q u)) = (fun _ : Fin 23=>false) := by funext u; cases p u <;> cases q u <;> rfl
    have hp3 : (fun u=>p u && (p u && q u)) = (fun u=>p u && q u) := by funext u; cases p u <;> cases q u <;> rfl
    have hp4 : (fun u=>p u && (!p u && !q u)) = (fun _ : Fin 23=>false) := by funext u; cases p u <;> cases q u <;> rfl
    rw [hp1,hp2,hp3,hp4]
    simp
  have hQ : (S.filter (C.Adj y)).card=B.length+D.length := by
    rw [←list_card]
    change (l0.filter q).length=_
    rw [←(hperm.filter q).length_eq]
    unfold l A B D E
    simp only [List.filter_append,List.filter_filter,List.length_append]
    have hp1 : (fun u=>q u && (p u && !q u)) = (fun _ : Fin 23=>false) := by funext u; cases p u <;> cases q u <;> rfl
    have hp2 : (fun u=>q u && (!p u && q u)) = (fun u=>!p u && q u) := by funext u; cases p u <;> cases q u <;> rfl
    have hp3 : (fun u=>q u && (p u && q u)) = (fun u=>p u && q u) := by funext u; cases p u <;> cases q u <;> rfl
    have hp4 : (fun u=>q u && (!p u && !q u)) = (fun _ : Fin 23=>false) := by funext u; cases p u <;> cases q u <;> rfl
    rw [hp1,hp2,hp3,hp4]
    simp
  have hc : decide (C.Adj x y)=true → D.length=0 := by
    intro he
    have hxy' := of_decide_eq_true he
    have hD : D=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      have h := (List.mem_filter.mp hu).2
      simp only [Bool.and_eq_true] at h
      have h1 : C.Adj x u := of_decide_eq_true h.1
      have h2 : C.Adj y u := of_decide_eq_true h.2
      exact (C.isIndepSet_neighborSet_of_triangleFree ht u) h1.symm h2.symm hxy hxy'
    simp [hD]
  have hDcount : (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card=D.length := by
    rw [←list_card]
    unfold D l0 p q
    congr 1
    congr 1
    funext u
    simp
  have hg : (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (A.length+D.length) (B.length+D.length) D.length (decide (C.Adj x y)) := by
    simpa [hP,hQ,hDcount] using hgate
  obtain ⟨f,hv⟩ := cert_exists m ⟨A.length,by omega⟩ ⟨B.length,by omega⟩ ⟨D.length,by omega⟩
    (decide (C.Adj x y)) hsum hc hg
  exact valid_graph m C S hS hI x y hx hy hxy l hl hn hs A.length B.length D.length hcat f hv

theorem independent_copy {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (C : SimpleGraph W) (S : Finset W)
    (hS : C.IsIndepSet (S : Set W)) (hc : Fintype.card V ≤ S.card) :
    G ⊑ Cᶜ := by
  classical
  obtain ⟨T,hT,hcard⟩:=exists_subset_card_eq hc
  let eq : V ≃ T := Fintype.equivOfCardEq (by simp [hcard])
  let f : V → W := fun x => (eq x).val
  have hf : Function.Injective f := fun x y h=>eq.injective (Subtype.ext h)
  exact ⟨⟨⟨f,fun h => (compl_adj C _ _).mpr
    ⟨fun he=>h.ne (hf he),fun he=>hS (hT (eq _).property) (hT (eq _).property) (fun hh=>h.ne (hf hh)) he⟩⟩,hf⟩⟩

theorem large_independent (m : Fin 4) (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
    (S₀ : Finset (Fin 23)) (hc : 11≤S₀.card) (hi : C.IsIndepSet (S₀ : Set (Fin 23))) :
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
  classical
  obtain ⟨S,hsub,hS⟩:=exists_subset_card_eq hc
  have hI : C.IsIndepSet (S : Set (Fin 23)) := hi.mono hsub
  let T := (univ : Finset (Fin 23)) \ S
  have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ S),hS]
  by_cases hTI : C.IsIndepSet (T : Set (Fin 23))
  · apply independent_copy _ C T hTI
    simp [hT]
  · rw [SimpleGraph.isIndepSet_iff,Set.Pairwise] at hTI
    push Not at hTI
    obtain ⟨x,hx,y,hy,_,hxy⟩:=hTI
    have hxS : x∉S := (mem_sdiff.mp hx).2
    have hyS : y∉S := (mem_sdiff.mp hy).2
    have hd : Disjoint (S.filter (C.Adj x)) (S.filter (C.Adj y)) := by
      apply Finset.disjoint_left.mpr
      intro z hzx hzy
      exact (C.isIndepSet_neighborSet_of_triangleFree ht z)
        (mem_filter.mp hzx).2.symm (mem_filter.mp hzy).2.symm hxy.ne hxy
    have hb : (S.filter (C.Adj x)).card+(S.filter (C.Adj y)).card≤11 := by
      rw [←card_union_of_disjoint hd,←hS]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hex : ∃ v, v∉S ∧ (S.filter (C.Adj v)).card≤5 := by
      by_cases h : (S.filter (C.Adj x)).card≤5
      · exact ⟨x,hxS,h⟩
      · exact ⟨y,hyS,by omega⟩
    obtain ⟨v,hvS,hv⟩ := hex
    have hnon : ∃ u∈S, ¬C.Adj v u := by
      by_contra hh
      push Not at hh
      have he : S.filter (C.Adj v)=S := filter_true_of_mem hh
      rw [he,hS] at hv
      omega
    obtain ⟨u,hu,huv⟩:=hnon
    let U := S.erase u
    have hU : U.card=10 := by simp [U,card_erase_of_mem hu,hS]
    have hUI : C.IsIndepSet (U : Set (Fin 23)) := hI.mono (erase_subset _ _)
    have huU : u∉U := by simp [U]
    have hvU : v∉U := fun h=>hvS (erase_subset _ _ h)
    have hne : u≠v := fun h=>hvS (h ▸ hu)
    have h0 : U.filter (C.Adj u)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw,had⟩:=mem_filter.mp hw
      exact hI hu (erase_subset _ _ hw) had.ne had
    have hd0 : U.filter (fun w=>C.Adj u w ∧ C.Adj v w)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hh : w∈U.filter (C.Adj u) := mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
      simp [h0] at hh
    have hV : (U.filter (C.Adj v)).card≤5 :=
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hv
    apply two_small_attachments m C ht U hU hUI u v huU hvU hne
    rw [h0,hd0]
    simp [show ¬C.Adj u v from fun h=>huv h.symm,hV]

def H1 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤9) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

def H2 : Prop :=
  ∀ m : Fin 4, ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card≤10) →
    (∃ (S : Finset (Fin 23)), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23)) ∧
      ∀ x y : Fin 23, x∉S → y∉S → x≠y →
        ¬ (((S.filter (C.Adj x)).card≤3 ∧ (S.filter (C.Adj y)).card≤4) ∨
          ((S.filter (C.Adj y)).card≤3 ∧ (S.filter (C.Adj x)).card≤4) ∨
          (¬C.Adj x y ∧
           ((min (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card =
              (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card ∧
             max (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card≤5) ∨
            ((S.filter (C.Adj x)).card=4 ∧ (S.filter (C.Adj y)).card=4 ∧
              3≤(S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card))))) →
    (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ

theorem reduce (h1 : H1) (h2 : H2) (m : Fin 4) (C : SimpleGraph (Fin 23))
    (ht : C.CliqueFree 3) : (fun m : Fin 4 => ({ Adj := fun i j => i ≠ j ∧ ((![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] : Fin 4 → Nat) m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12))) m ⊑ Cᶜ := by
  classical
  by_cases hlarge : ∃ S : Finset (Fin 23), 11≤S.card ∧ C.IsIndepSet (S : Set (Fin 23))
  · obtain ⟨S,hS,hI⟩:=hlarge
    exact large_independent m C ht S hS hI
  have hbound (S : Finset (Fin 23)) (hI : C.IsIndepSet (S : Set (Fin 23))) : S.card≤10 := by
    by_contra h
    exact hlarge ⟨S,by omega,hI⟩
  by_cases htens : ∃ S : Finset (Fin 23), S.card=10 ∧ C.IsIndepSet (S : Set (Fin 23))
  · obtain ⟨S,hS,hI⟩:=htens
    by_cases hgate : ∃ (x y : Fin 23), x∉S ∧ y∉S ∧ x≠y ∧
        (fun (a b d : Nat) (e : Bool) => ((a≤3 ∧ b≤4) ∨ (b≤3 ∧ a≤4)) ∨ (e=false ∧ ((min a b=d ∧ max a b≤5) ∨ (a=4 ∧ b=4 ∧ 3≤d)))) (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
          (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))
    · obtain ⟨x,y,hx,hy,hxy,hg⟩:=hgate
      exact two_small_attachments m C ht S hS hI x y hx hy hxy hg
    · apply h2 m C ht hbound
      refine ⟨S,hS,hI,?_⟩
      intro x y hx hy hxy hg
      apply hgate
      refine ⟨x,y,hx,hy,hxy,?_⟩
      simpa [or_assoc] using hg
  · apply h1 m C ht
    intro S hI
    have h := hbound S hI
    by_contra h'
    exact htens ⟨S,by omega,hI⟩

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1.H4 := by
  intro h1 h2 m hm C ht
  simp at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact reduce h1 h2 0 C ht
  · exact reduce h1 h2 1 C ht
  · exact reduce h1 h2 2 C ht
  · exact reduce h1 h2 3 C ht
end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1
