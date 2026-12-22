import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open ComplexityTheory

/- Incidence encoding of restricted exact cover by 3-sets (Gonzalez, 1985).
Rows name the three sets containing each element. Selected columns form a
packing if each row meets at most one of them. Each column covers three
rows, so reaching the cardinality threshold forces exact coverage.
H3 is a promise lower bound. No behaviour on malformed inputs is required. -/

def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let triple : List Bool → Option ((ℕ × ℕ × ℕ) × List Bool) := fun s => do
    let (a, r) ← unary s; let (b, r) ← unary r; let (c, r) ← unary r; some ((a, b, c), r)
  let clauses : ℕ → List Bool → Option (List (ℕ × ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (t, r) ← triple s; let ts ← prev r; some (t :: ts))
  let enc := fun (cs : List (ℕ × ℕ × ℕ)) =>
    let u := fun n => List.replicate n true ++ [false]
    cs.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2
  ∀ cs, clauses (enc cs).length (enc cs) = some cs

def H2 : Prop :=
  let row := fun (t : ℕ × ℕ × ℕ) => ({t.1, t.2.1, t.2.2} : Finset ℕ)
  let cubic := fun (cs : List (ℕ × ℕ × ℕ)) =>
    (∀ t ∈ cs, (row t).card = 3 ∧ row t ⊆ Finset.range cs.length) ∧
    ∀ j < cs.length, (cs.filter fun t => decide (j ∈ row t)).length = 3
  let packing := fun (cs : List (ℕ × ℕ × ℕ)) =>
    ∃ S : Finset ℕ, S ⊆ Finset.range cs.length ∧ cs.length ≤ 3 * S.card ∧
      ∀ t ∈ cs, (row t ∩ S).card ≤ 1
  ∀ cs, cubic cs →
    ((∃ f : ℕ → Bool, ∀ t ∈ cs,
        ((f t.1 && !f t.2.1 && !f t.2.2) ||
         (!f t.1 && f t.2.1 && !f t.2.2) ||
         (!f t.1 && !f t.2.1 && f t.2.2)) = true) ↔ packing cs)

def H3 : Prop :=
  let enc := fun (cs : List (ℕ × ℕ × ℕ)) =>
    let u := fun n => List.replicate n true ++ [false]
    cs.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2
  let row := fun (t : ℕ × ℕ × ℕ) => ({t.1, t.2.1, t.2.2} : Finset ℕ)
  let cubic := fun (cs : List (ℕ × ℕ × ℕ)) =>
    (∀ t ∈ cs, (row t).card = 3 ∧ row t ⊆ Finset.range cs.length) ∧
    ∀ j < cs.length, (cs.filter fun t => decide (j ∈ row t)).length = 3
  let packing := fun (cs : List (ℕ × ℕ × ℕ)) =>
    ∃ S : Finset ℕ, S ⊆ Finset.range cs.length ∧ cs.length ≤ 3 * S.card ∧
      ∀ t ∈ cs, (row t ∩ S).card ≤ 1
  ¬ ∃ D : List Bool → Bool, IsPolyTime D ∧
    ∀ cs, cubic cs → (D (enc cs) = true ↔ packing cs)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro parse count lower
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let triple : List Bool → Option ((ℕ × ℕ × ℕ) × List Bool) := fun s => do
    let (a, r) ← unary s; let (b, r) ← unary r; let (c, r) ← unary r; some ((a, b, c), r)
  let clauses : ℕ → List Bool → Option (List (ℕ × ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (t, r) ← triple s; let ts ← prev r; some (t :: ts))
  let LPos1in3 : List Bool → Bool := fun x =>
    match clauses x.length x with
    | none => false
    | some cs =>
      @decide (∃ f : ℕ → Bool, ∀ t ∈ cs,
        ((f t.1 && !f t.2.1 && !f t.2.2) ||
         (!f t.1 && f t.2.1 && !f t.2.2) ||
         (!f t.1 && !f t.2.1 && f t.2.2)) = true) (Classical.propDecidable _)
  intro fast
  apply lower
  refine ⟨LPos1in3, fast, ?_⟩
  intro cs hcs
  rw [← count cs hcs]
  unfold LPos1in3
  have hparse := parse cs
  dsimp only at hparse
  dsimp only [clauses, triple, unary]
  rw [hparse]
  exact decide_eq_true_iff

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
