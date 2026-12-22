import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.NP_ne_coNP.R4 of NP ≠ coNP
-- Credit: @Sy-Zhang
-- The language and its verifier are those of reduction ComplexityTheory.P_ne_NP.R1.H2.R2 (credit @NotoriousPyro).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.lean
-- Hypothesis H2 is word for word hypothesis H2 of the reduction below (credit @TheWaler); it is proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R1.lean

/-!
# NP ≠ coNP, Cook-Levin form: explicit 3-UNSAT does not reduce to explicit 3-SAT

`L` is the explicit signed-unary 3-SAT language of the `P ≠ NP` tree (reduction
`ComplexityTheory.P_ne_NP.R1.H2.R2`): an input is a list of clauses of three signed literals, a
literal is its polarity followed by the unary index of its variable, a witness is an assignment
of length `x.length + 1`, and `L x = true` exactly when some witness satisfies every clause.

* `H1`: the verifier `R` of `L` runs in polynomial time. Word for word the statement of the step
  `ComplexityTheory.P_ne_NP.R1.H2.R2.H1`, which is proved on main.
* `H2`: Cook-Levin for CNF with unary variable indices: every `NP` language reduces in
  polynomial time to satisfiability of such formulas. Word for word hypothesis `H2` of the
  reduction `DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R1`,
  which is proved on main.
* `H3`: that CNF format converts to `L` in polynomial time. It is stated after an arbitrary
  polynomial-time map `f`, so that `main` needs no machine composition: for every
  polynomial-time `f` there is a polynomial-time `h` with `L (h x) = true` exactly when `f x`
  is the code of a satisfiable CNF. This is clause splitting plus a change of bit format.
* `H4`: no polynomial-time `f` has `L (f x) = !L x` for all `x`, that is, explicit 3-UNSAT does
  not many-one reduce to explicit 3-SAT. This is the open part.

`main` uses all four: under `NP = coNP` the complement of `L` is in `NP` by `H1`, so `H2` and
`H3` reduce it to `L`, against `H4`. The lemma `cook_levin` records what `H2` and `H3` give on
their own: every `NP` language reduces to `L` in polynomial time, which is the Cook-Levin
theorem for this encoding.

How strong is `H4`? With `H1`, `H2` and `H3` it is equivalent to the target: `main` is one
direction, and the other one (the target gives `H4`, because `NP` is closed under
polynomial-time many-one reductions) is kernel-checked in the proof file of `H3`. So this
reduction does not move the difficulty of the target; it certifies that the concrete statement
about `L` is exactly the target, and likewise for the step `L ∉ coNP` of reduction
`ComplexityTheory.NP_ne_coNP.R3` and for the step `¬ IsPolyTime L` of the `P ≠ NP` tree.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R4

open ComplexityTheory

def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  IsPolyTime R

def H2 : Prop :=
  ∀ A ∈ NP, ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, A x = true ↔
      ∃ (formula : List (List (Bool × ℕ))) (assignment : ℕ → Bool),
        (f x) = formula.flatMap (fun clause =>
          clause.flatMap (fun lit => [true, lit.1] ++ List.replicate lit.2 true ++ [false]) ++ [false]) ∧
        ∀ clause ∈ formula, ∃ lit ∈ clause, assignment lit.2 = lit.1

def H3 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  ∀ f : List Bool → List Bool, IsPolyTime f → ∃ h : List Bool → List Bool, IsPolyTime h ∧
    ∀ x, L (h x) = true ↔ ∃ (F : List (List (Bool × ℕ))) (a : ℕ → Bool),
      f x = F.flatMap (fun c => c.flatMap (fun t => [true, t.1] ++ List.replicate t.2 true ++ [false]) ++ [false]) ∧
      ∀ c ∈ F, ∃ t ∈ c, a t.2 = t.1

def H4 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  ¬ ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L (f x) = !L x

/-- Cook-Levin for the explicit encoding: with `H2` and `H3`, every `NP` language reduces to `L`
in polynomial time. -/
theorem cook_levin : H2 → H3 →
    (let Lit := Bool × ℕ
    let Clause := Lit × Lit × Lit
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b rest more =>
        bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
    let lit : List Bool → Option (Lit × List Bool)
      | [] => none
      | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
    let clause : List Bool → Option (Clause × List Bool) := fun bits => do
      let (a,rest) ← lit bits
      let (b,rest) ← lit rest
      let (c,rest) ← lit rest
      some ((a,b,c),rest)
    let formula : ℕ → List Bool → Option (List Clause) :=
      Nat.rec (fun bits => if bits.isEmpty then some [] else none)
        (fun _ previous bits => if bits.isEmpty then some [] else do
          let (c,rest) ← clause bits
          let cs ← previous rest
          some (c::cs))
    let R := fun (p : List Bool × List Bool) =>
      decide (p.2.length = p.1.length+1) &&
        match formula p.1.length p.1 with
        | none => false
        | some cs =>
          let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
          cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
            decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
            cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
    let L := fun (x : List Bool) =>
      @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
      ∀ A ∈ NP, ∃ h : List Bool → List Bool, IsPolyTime h ∧ ∀ x, A x = L (h x)) := by
  intro hcook hconv Lit Clause unary lit clause formula R L A hA
  obtain ⟨f, hf, hfA⟩ := hcook A hA
  obtain ⟨h, hh, hhA⟩ := hconv f hf
  exact ⟨h, hh, fun x => Bool.eq_iff_iff.mpr ((hfA x).trans (hhA x).symm)⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @ComplexityTheory.NP_ne_coNP := by
  intro hverify hcook hconv hopen eq
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  have hNP : L ∈ NP := by
    refine ⟨Polynomial.X + 1, R, hverify, fun x => ?_⟩
    simp only [L, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hR⟩
      exact ⟨w, by simp [hw], hR⟩
    · rintro ⟨w, -, hR⟩
      have hle : w.length = x.length+1 := by
        change (decide (w.length = x.length+1) && _) = true at hR
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
        exact hR.1
      exact ⟨w, hle, hR⟩
  have hco : Lᶜ ∈ NP := (show L ∈ coNP from eq ▸ hNP)
  obtain ⟨f, hf, hfA⟩ := hcook Lᶜ hco
  obtain ⟨h, hh, hhA⟩ := hconv f hf
  exact hopen ⟨h, hh, fun x => Bool.eq_iff_iff.mpr ((hhA x).trans (hfA x).symm)⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R4
