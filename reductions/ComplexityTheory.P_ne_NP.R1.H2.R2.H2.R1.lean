import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2

/-! Schaefer (1978) polynomial-time Karp reduction from explicit signed-unary NAE-3SAT
to explicit signed-unary 3-SAT: every 3-clause `(a, b, c)` is paired with its negated
copy `(¬a, ¬b, ¬c)`, and malformed encodings map to a fixed unsatisfiable 3-SAT instance.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1

open ComplexityTheory

def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1+1,p.2)) else some (0,r))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: r => (unary r).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun s => do
    let (a,r) ← lit s; let (b,r) ← lit r; let (c,r) ← lit r; some ((a,b,c),r)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (c,r) ← clause s; let cs ← prev r; some (c::cs))
  let bnd := fun (n : ℕ) (cs : List Clause) =>
    cs.all (fun c => decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n))
  let R3 := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        bnd (p.1.length+1) cs && cs.all (fun c => v c.1 || v c.2.1 || v c.2.2)
  let L3 := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R3 (x,w) = true) (Classical.propDecidable _)
  let RN := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        bnd (p.1.length+1) cs &&
          cs.all (fun c => (v c.1 || v c.2.1 || v c.2.2) && (!(v c.1) || !(v c.2.1) || !(v c.2.2)))
  let LN := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ RN (x,w) = true) (Classical.propDecidable _)
  IsPolyTime L3 → IsPolyTime LN

def H2 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1+1,p.2)) else some (0,r))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: r => (unary r).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun s => do
    let (a,r) ← lit s; let (b,r) ← lit r; let (c,r) ← lit r; some ((a,b,c),r)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (c,r) ← clause s; let cs ← prev r; some (c::cs))
  let bnd := fun (n : ℕ) (cs : List Clause) =>
    cs.all (fun c => decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n))
  let RN := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        bnd (p.1.length+1) cs &&
          cs.all (fun c => (v c.1 || v c.2.1 || v c.2.2) && (!(v c.1) || !(v c.2.1) || !(v c.2.2)))
  let LN := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ RN (x,w) = true) (Classical.propDecidable _)
  ¬ IsPolyTime LN

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H2 :=
  fun h1 h2 hp => h2 (h1 hp)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1
