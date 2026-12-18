import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2

open ComplexityTheory

private lemma preserve (R : List Bool → Prop) (p t : List Bool) (b : Bool)
    (h : R (p ++ b :: t)) : ∃ u, R ((p ++ [b]) ++ u) := by
  exact ⟨t,by simpa using h⟩

private lemma finish (p t : List Bool) (h : (p ++ t).length = p.length) : t = [] := by
  simpa using h

private lemma search (D : List Bool → Bool) (n : ℕ) (R : List Bool → Prop)
    (start : ∃ v : List Bool, v.length = n ∧ R v)
    (oracle : ∀ w : List Bool, w.length ≤ n →
      (D w = true ↔ ∃ t : List Bool, (w ++ t).length = n ∧ R (w ++ t))) :
    let step := fun w : List Bool => w ++ [!(D (w ++ [false]))]
    (step^[n] []).length = n ∧ R (step^[n] []) := by
  let step := fun w : List Bool => w ++ [!(D (w ++ [false]))]
  let ok := fun w : List Bool => w.length = n ∧ R w
  have go (k : ℕ) (hk : k ≤ n) :
      (step^[k] []).length = k ∧ ∃ t, ok (step^[k] [] ++ t) := by
    induction k with
    | zero => simpa [ok] using start
    | succ k ih =>
      obtain ⟨len,t,ht⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      let w := step^[k] []
      have lw : w.length = k := len
      refine ⟨by simp [step,len],?_⟩
      have spec := oracle (w ++ [false]) (by simpa [lw] using hk)
      cases e : D (w ++ [false]) with
      | true =>
        change ∃ u, ok (step w ++ u)
        simp only [step,e,Bool.not_true]
        exact spec.mp e
      | false =>
        change ∃ u, ok (step w ++ u)
        simp only [step,e,Bool.not_false]
        cases t with
        | nil =>
          have hn : w.length = n := by simpa using ht.1
          omega
        | cons b t =>
          cases b
          · exact False.elim (Bool.false_ne_true (e.symm.trans (spec.mpr (preserve ok w t false ht))))
          · exact preserve ok w t true ht
  obtain ⟨length,t,ht⟩ := go n le_rfl
  have emp := finish _ _ (ht.1.trans length.symm)
  subst t
  simpa only [List.append_nil] using ht

/- Search only on positive instances. There is no requirement on malformed or
unsatisfiable strings. A possible prefix test appends unit clauses (each literal
repeated three times). The original input is promised satisfiable, so changing
the encoding length cannot rescue an out-of-range index in that input. -/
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
  let L := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length+1 ∧ R (x,w) = true) (Classical.propDecidable _)
  ¬ ∃ W : List Bool → List Bool, IsPolyTime W ∧
    ∀ x, L x = true → (W x).length = x.length + 1 ∧ R (x,W x) = true

def H2 : Prop :=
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
  ∃ pin : List Bool × List Bool → List Bool, IsPolyTime pin ∧
    ∀ x w : List Bool, L x = true → w.length ≤ x.length + 1 →
      (L (pin (x,w)) = true ↔ ∃ t : List Bool,
        (w ++ t).length = x.length + 1 ∧ R (x,w ++ t) = true)

def H3 : Prop :=
  ∀ (D : List Bool → Bool) (pin : List Bool × List Bool → List Bool),
    IsPolyTime D → IsPolyTime pin →
    IsPolyTime (fun x : List Bool =>
      let step := fun w : List Bool => w ++ [!(D (pin (x,w ++ [false])))]
      step^[x.length + 1] [])

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2.H2 := by
  intro hard pins time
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
  change ¬ IsPolyTime L
  intro fast
  obtain ⟨pin,tp,oracle⟩ := pins
  apply hard
  refine ⟨_,time L pin fast tp,?_⟩
  intro x hx
  classical
  have yes : ∃ v : List Bool, v.length = x.length + 1 ∧ R (x,v) = true :=
    of_decide_eq_true hx
  exact search (fun w => L (pin (x,w))) (x.length+1) (fun w => R (x,w) = true)
    yes (fun w h => oracle x w hx h)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2
