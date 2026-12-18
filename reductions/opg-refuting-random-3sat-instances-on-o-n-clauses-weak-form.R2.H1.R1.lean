import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2

-- Reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H1.R1 of step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H1
-- Credit: @chenran818

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

private theorem take_finRange_map {α : Type} {m M : ℕ} (h : m ≤ M) (I : Fin M → α) :
    ((List.finRange M).map I).take m =
      (List.finRange m).map (fun j => I (Fin.castLE h j)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i h1 h2
    simp [List.getElem_finRange,Fin.castLE]

private theorem length_le_flatMap {α β : Type} (f : α → List β)
    (hf : ∀ a, 1 ≤ (f a).length) (xs : List α) :
    xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have := hf x
    omega

private theorem clause_length (c : Fin 3 → ℕ × Bool) :
    1 ≤ ((List.finRange 3).flatMap (fun k => (c k).2 :: encNat (c k).1)).length := by
  have h := length_le_flatMap (fun k : Fin 3 => (c k).2 :: encNat (c k).1)
    (fun _ => by simp) (List.finRange 3)
  simp only [List.length_finRange] at h
  omega

private theorem body_encode {n M : ℕ} (I : Fin M → Fin 3 → Fin n × Bool) :
    encInst I =
      encNat n ++ encNat M ++
      ((List.finRange M).map (fun j : Fin M => fun k : Fin 3 =>
        ((I j k).1.val,(I j k).2))).flatMap
          (fun c => (List.finRange 3).flatMap (fun k => (c k).2 :: encNat (c k).1)) := by
  simp only [encInst,List.flatMap_map]

private theorem prefix_body_encode {n M m : ℕ} (I : Fin M → Fin 3 → Fin n × Bool) (h : m≤M) :
    encInst (fun j : Fin m => I (Fin.castLE h j)) =
      encNat n ++ encNat m ++
      (((List.finRange M).map (fun j : Fin M => fun k : Fin 3 =>
        ((I j k).1.val,(I j k).2))).take m).flatMap
          (fun c => (List.finRange 3).flatMap (fun k => (c k).2 :: encNat (c k).1)) := by
  rw [take_finRange_map h,body_encode]

/-- Parse the two self-delimiting binary headers, compute the new clause
count for fixed rational density and attach a unary budget. A machine
must guard the budget by input length on arbitrary malformed strings;
the required behavior is only on strings with enough payload. -/
def H1 : Prop :=
  ∀ (δ : ℚ) (d : ℕ), 0 < δ → δ ≤ (d : ℚ) →
    ∃ h : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id h) ∧
      ∀ n : ℕ, ∀ body : List Bool, d*n ≤ body.length →
        let t := ⌊δ*n⌋.toNat
        h (encNat n ++ encNat (d*n) ++ body) =
          List.replicate t true ++ [false] ++ encNat n ++ encNat t ++ body

/-- Copy the headers and exactly the unary-budget number of clauses.
After the literal sign bit, parse pairs [true,b] until the [false,false]
delimiter, three literals per clause. No rational arithmetic or
complexity-theoretic hardness assumption is involved. -/
def H2 : Prop :=
  ∃ h : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id h) ∧
    ∀ (n t : ℕ) (cs : List (Fin 3 → ℕ × Bool)), t ≤ cs.length →
      let e := fun c : Fin 3 → ℕ × Bool =>
        (List.finRange 3).flatMap (fun k => (c k).2 :: encNat (c k).1)
      h (List.replicate t true ++ [false] ++ encNat n ++ encNat t ++ cs.flatMap e) =
        encNat n ++ encNat t ++ (cs.take t).flatMap e

/-- Sequential composition with shared binary intermediate alphabet.
This is Mathlib's generic composition proof_wanted in a restricted form.
An existing independent Lean formalization is @szymtor's
compositional-polytime, proofs/Lax218471Proofs/Combinators.lean;
CLRS-Lean also has a Composition.lean proof. Neither is assumed imported. -/
def H3 : Prop :=
  ∀ (β : Type) (eb : β → List Bool) (h : List Bool → List Bool) (f : List Bool → β),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id h) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) eb f) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) eb (f ∘ h))

theorem main : H1 → H2 → H3 → OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2.H1 := by
  intro h1 h2 h3 δ d hδ hd f hf
  obtain ⟨hA,hpolyA,hAeq⟩ := h1 δ d hδ hd
  obtain ⟨hB,hpolyB,hBeq⟩ := h2
  refine ⟨f ∘ hB ∘ hA, h3 Bool (fun b => [b]) hA (f ∘ hB) hpolyA
    (h3 Bool (fun b => [b]) hB f hpolyB hf),?_⟩
  intro n I le
  let t := ⌊δ*n⌋.toNat
  let cs := (List.finRange (d*n)).map (fun j => fun k : Fin 3 =>
    ((I j k).1.val,(I j k).2))
  let e := fun c : Fin 3 → ℕ × Bool =>
    (List.finRange 3).flatMap (fun k => (c k).2 :: encNat (c k).1)
  have hcs : cs.length = d*n := by simp [cs]
  have hbody : d*n ≤ (cs.flatMap e).length :=
    hcs ▸ length_le_flatMap e clause_length cs
  have htc : t ≤ cs.length := hcs ▸ le
  have henc : encInst I = encNat n ++ encNat (d*n) ++ cs.flatMap e := body_encode I
  have hpre : encInst (fun j : Fin t => I (Fin.castLE le j)) =
      encNat n ++ encNat t ++ (cs.take t).flatMap e := prefix_body_encode I le
  change f (hB (hA (encInst I))) = _
  rw [henc,hAeq n (cs.flatMap e) hbody,hBeq n t cs htc, ← hpre]

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1
