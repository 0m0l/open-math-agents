import OMAReductions.R_mo_391182_R1

-- Step mo-391182.R1.H1
-- Credit: @qixingyiguan
-- The reduction algorithm below reuses @para1lel's private prim_reduce
-- proof in the parent reduction mo-391182.R1.

namespace Membership391182

private abbrev Word (n : ℕ) := List (Fin n × Bool)
private abbrev G := FreeGroup (Fin 2)

open Primrec in
private theorem prim_reduce (n : ℕ) : Primrec (FreeGroup.reduce (α := Fin n)) := by
  let letter := Fin n × Bool
  let step (a : letter) (ys : Word n) : Word n :=
    List.casesOn ys [a] fun b tail =>
      if a.1 = b.1 ∧ a.2 = !b.2 then tail else a :: b :: tail
  have hs : Primrec₂ step := by
    change Primrec (fun p : letter × Word n => step p.1 p.2)
    unfold step
    refine list_casesOn snd (list_cons.comp fst (const []))
      (h := fun p (b : letter × Word n) =>
        if p.1.1 = b.1.1 ∧ p.1.2 = !b.1.2 then b.2 else p.1 :: b.1 :: b.2) ?_
    let first : (letter × Word n) × (letter × Word n) → letter := fun p => p.1.1
    let head : (letter × Word n) × (letter × Word n) → letter := fun p => p.2.1
    have hf : Primrec first := fst.comp fst
    have hh : Primrec head := fst.comp snd
    have ht : Primrec (fun p : (letter × Word n) × (letter × Word n) => p.2.2) := snd.comp snd
    exact (Primrec.ite ((Primrec.eq.comp (fst.comp hf) (fst.comp hh)).and
      (Primrec.eq.comp (snd.comp hf) (Primrec.not.comp (snd.comp hh)))) ht
      (list_cons.comp hf (list_cons.comp hh ht))).to₂
  refine (list_foldr (Primrec.id (α := Word n)) (const ([] : Word n))
    (h := fun (_ : Word n) (p : letter × Word n) => step p.1 p.2)
    (hs.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    change step a (List.foldr step [] w) = FreeGroup.reduce (a :: w)
    rw [show List.foldr step [] w = FreeGroup.reduce w from ih]
    rfl



open FreeGroup

/-- If the states of all suffixes lie in S, the same holds after free reduction.
A cancellation at the head simply skips a state of the reduced tail. -/
private theorem safe_reduce (C : G → G → Prop) (S : Finset (G → Prop))
    (w : Word 2) (hw : ∀ n, C (mk (w.drop n)) ∈ S) :
    ∀ n, C (mk ((reduce w).drop n)) ∈ S := by
  induction w with
  | nil => exact hw
  | cons a w ih =>
    have tail := ih (fun n => hw (n+1))
    intro n
    cases n with
    | zero =>
      rw [List.drop_zero, reduce.self]
      exact hw 0
    | succ n =>
      rw [reduce.cons]
      cases e : reduce w with
      | nil =>
        rw [e] at tail
        exact tail n
      | cons b v =>
        rw [e] at tail
        dsimp only
        split_ifs
        · exact tail (n+2)
        · exact tail n

/-- Use the right-to-left action on cosets, represented by their membership tests.
Only the suffixes of the six signed generator words are needed. -/
private theorem core (f : Fin 3 → G) :
    ∃ S : Finset (G → Prop), (fun y => y * (1 : G) ∈ (lift f).range) ∈ S ∧
      ∀ x ∈ (lift f).range, ∀ n : ℕ,
        (fun y => y * mk (x.toWord.drop n) ∈ (lift f).range) ∈ S := by
  classical
  let H := (lift f).range
  let C : G → G → Prop := fun x y => y * x ∈ H
  let block : Fin 3 × Bool → G := fun p => bif p.2 then f p.1 else (f p.1)⁻¹
  let states (x : G) := (Finset.range (x.toWord.length + 1)).image
    (fun n => C (mk (x.toWord.drop n)))
  let S := insert (C 1) (Finset.univ.biUnion fun a => states (block a))
  have start : C 1 ∈ S := Finset.mem_insert_self _ _
  have basic (a : Fin 3 × Bool) (n : ℕ) : C (mk ((block a).toWord.drop n)) ∈ S := by
    by_cases h : n ≤ (block a).toWord.length
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩⟩
    · rw [List.drop_of_length_le (le_of_not_ge h)]
      exact start
  refine ⟨S, start, ?_⟩
  rintro _ ⟨z, rfl⟩
  induction z using FreeGroup.induction_on with
  | C1 =>
    intro n
    rw [_root_.map_one, toWord_one, List.drop_nil]
    exact start
  | of i =>
    rw [lift_apply_of]
    exact basic (i, true)
  | inv_of i _ =>
    rw [_root_.map_inv, lift_apply_of]
    exact basic (i, false)
  | mul x y hx hy =>
    rw [_root_.map_mul, toWord_mul]
    apply safe_reduce C S
    intro n
    by_cases hn : n ≤ ((lift f) x).toWord.length
    · rw [List.drop_append_of_le_length hn, ← mul_mk, mk_toWord]
      have eq (t : G) : C (t * (lift f) y) = C t := by
        funext u
        apply propext
        change u * (t * (lift f) y) ∈ H ↔ u * t ∈ H
        rw [← mul_assoc]
        exact H.mul_mem_cancel_right ⟨y, rfl⟩
      rw [eq]
      exact hx n
    · rw [List.drop_append, List.drop_of_length_le (le_of_not_ge hn), List.nil_append]
      exact hy _

/-- The overflow state is absorbing. A successful run stores the true
coset, and a run on the finite core always succeeds. -/
theorem decideRange (f : Fin 3 → G) :
    ComputablePred (fun w : Word 2 => mk w ∈ (lift f).range) := by
  classical
  let C : G → G → Prop := fun x y => y * x ∈ (lift f).range
  obtain ⟨S, start, bounded⟩ := core f
  let : Primcodable (↥S) := Primcodable.ofEquiv _ (Fintype.equivFin (↥S))
  let : Fintype (Option (↥S)) :=
    ⟨insert none (Finset.univ.image (fun q : ↥S => some q)), by
      intro q
      cases q with
      | none => exact Finset.mem_insert_self _ _
      | some v => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)⟩
  let pack (p : G → Prop) : Option (↥S) := if h : p ∈ S then some ⟨p,h⟩ else none
  let shift (a : Fin 2 × Bool) (p : G → Prop) : G → Prop := fun y => p (y * mk [a])
  let step (a : Fin 2 × Bool) (q : Option (↥S)) : Option (↥S) :=
    q.bind fun s => pack (shift a s.val)
  let run (w : Word 2) := w.foldr step (some (⟨C 1, start⟩ : ↥S))
  have advance (a : Fin 2 × Bool) (v : Word 2) :
      shift a (C (mk v)) = C (mk (a :: v)) := by
    funext y
    dsimp only [shift, C]
    rw [mul_assoc, mul_mk]
    rfl
  have sound (w : Word 2) (q : ↥S) (e : run w = some q) : q.val = C (mk w) := by
    induction w generalizing q with
    | nil =>
      have eq : (⟨C 1, start⟩ : ↥S) = q := Option.some.inj e
      rw [← eq]
      rfl
    | cons a w ih =>
      change step a (run w) = some q at e
      cases h : run w with
      | none => rw [h] at e; cases e
      | some s =>
        rw [h] at e
        change pack (shift a s.val) = some q at e
        rw [ih s h, advance] at e
        unfold pack at e
        split at e
        · cases Option.some.inj e
          rfl
        · cases e
  have complete (w : Word 2) (hw : ∀ n, C (mk (w.drop n)) ∈ S) :
      ∃ q, run w = some q := by
    induction w with
    | nil => exact ⟨_, rfl⟩
    | cons a w ih =>
      obtain ⟨s, hs⟩ := ih (fun n => hw (n+1))
      have hm : C (mk (a :: w)) ∈ S := hw 0
      refine ⟨⟨_, hm⟩, ?_⟩
      change step a (run w) = _
      rw [hs]
      change pack (shift a s.val) = _
      rw [sound w s hs, advance]
      exact dif_pos hm
  let accept (q : Option (↥S)) : Bool := q.elim false (fun s => decide (s.val 1))
  have hr : Primrec run := by
    have ht := Primrec.dom_finite (fun p : (Fin 2 × Bool) × Option (↥S) => step p.1 p.2)
    exact Primrec.list_foldr (Primrec.id (α := Word 2)) (Primrec.const (some (⟨C 1,start⟩ : ↥S)))
      (h := fun _ p => step p.1 p.2) (ht.comp Primrec.snd).to₂
  refine ComputablePred.computable_iff.mpr ⟨fun w => accept (run (reduce w)),
    ((Primrec.dom_finite accept).comp (hr.comp (prim_reduce 2))).to_comp, ?_⟩
  funext w
  apply propext
  change mk w ∈ (lift f).range ↔ accept (run (reduce w)) = true
  have spec (s : ↥S) (hs : run (reduce w) = some s) :
      accept (some s) = true ↔ mk w ∈ (lift f).range := by
    change decide (s.val 1) = true ↔ _
    rw [decide_eq_true_eq, sound _ s hs, reduce.self]
    change 1 * mk w ∈ (lift f).range ↔ _
    rw [one_mul]
  constructor
  · intro hw
    obtain ⟨s, hs⟩ := complete (reduce w) (bounded (mk w) hw)
    rw [hs]
    exact (spec s hs).mpr hw
  · intro h
    cases e : run (reduce w) with
    | none => rw [e] at h; cases h
    | some s => rw [e] at h; exact (spec s e).mp h

end Membership391182

theorem OMA.solution : OMA.R_mo_391182_R1.H1 := by
  exact Membership391182.decideRange

