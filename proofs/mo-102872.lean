import OMAStatements.S_mo_102872
import Mathlib

/-!
Close the designated set under chosen witnesses indexed by parameters,
formulas and finite membership patterns. Every finite tuple occurs at
one stage. Apply the original extension and then reflect back into the trace.
-/

open OMA.S_mo_102872 FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mo_102872.main := by
  classical
  intro L M _ hL n A B hAB D hD
  let F : Bool → Fin n → Set M := fun t => if t then A else B
  let Good := fun (t : Bool) (p q : ℕ) (φ : L.Formula (Fin p ⊕ Fin q))
      (a : Fin p → M) (R : Fin q → Set (Fin n)) (b : Fin q → M) =>
    φ.Realize (Sum.elim a b) ∧ ∀ j i, i ∈ R j → b j ∈ F t i
  let W := fun t p q φ a R (h : ∃ b, Good t p q φ a R b) => h.choose
  let step := fun S : Set M => S ∪
    ⋃ (t : Bool) (p : ℕ) (q : ℕ) (φ : L.Formula (Fin p ⊕ Fin q))
      (a : Fin p → S) (R : Fin q → Set (Fin n))
      (h : ∃ b, Good t p q φ (fun i => a i) R b),
      Set.range (W t p q φ (fun i => a i) R h)
  let T : ℕ → Set M := Nat.rec D (fun _ S => step S)
  have mono : Monotone T := monotone_nat_of_le_succ fun _ _ h => Or.inl h
  have ct (k : ℕ) : (T k).Countable := by
    induction k with
    | zero => exact hD
    | succ k ih =>
      have := ih.to_subtype
      apply ih.union
      exact Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
        Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
        Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
        Set.countable_iUnion fun _ => Set.countable_range _
  let C := ⋃ k, T k
  have tv (t : Bool) : TupleTV (L := L) (OMA.S_mo_102872.trace (F t) C) (F t) := by
    refine ⟨fun _ _ h => h.1, ?_⟩
    intro p q φ a b ha _ hb
    have hc (j : Fin p) : ∃ k, a j ∈ T k := Set.mem_iUnion.mp (ha j).choose_spec.2
    choose k hk using hc
    let m := Finset.univ.sup k
    let a' : Fin p → T m := fun j =>
      ⟨a j, mono (Finset.le_sup (f := k) (Finset.mem_univ j)) (hk j)⟩
    let R := fun j => {i | b j ∈ F t i}
    have he : ∃ y, Good t p q φ a R y := ⟨b, hb, fun _ _ h => h⟩
    refine ⟨he.choose, he.choose_spec.1, fun j i h => ⟨he.choose_spec.2 j i h, ?_⟩⟩
    apply Set.mem_iUnion.mpr
    refine ⟨m + 1, Or.inr ?_⟩
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q,
      Set.mem_iUnion.mpr ⟨φ, Set.mem_iUnion.mpr ⟨a', Set.mem_iUnion.mpr ⟨R,
      Set.mem_iUnion.mpr ⟨he, j, rfl⟩⟩⟩⟩⟩⟩⟩
  refine ⟨C, Set.subset_iUnion T 0, Set.countable_iUnion ct, tv true, tv false,
    fun i _ h => ⟨hAB.1 i h.1, h.2⟩, ?_⟩
  intro p q φ a b ha hb h
  obtain ⟨b', h', hm⟩ := hAB.2 p q φ a b
    (fun j => ⟨_, (ha j).choose_spec.1⟩) (fun j => ⟨_, (hb j).choose_spec.1⟩) h
  obtain ⟨c, hc, hn⟩ := (tv true).2 p q φ a b' ha
    (fun j => ⟨_, hm j _ (hb j).choose_spec.1⟩) h'
  exact ⟨c, hc, fun j i hi => hn j i (hm j i hi.1)⟩
