import OMAStatements.S_mo_252397
import Mathlib.Data.Set.Finite.Lemmas

open OMA.S_mo_252397 Finset

section
variable {n : ℕ}

private theorem principal (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∃ q : Colour n, Built q ∧ ∀ B, B ∈ q.val ↔ ∀ i ∈ s, i ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨input i, Built.leaf i, fun B => by simp [input]⟩
    · obtain ⟨q, hq, eq⟩ := ih hs
      refine ⟨update .joint (input i) q, Built.cross .joint (Built.leaf i) hq, ?_⟩
      intro B
      change (i ∈ B ∧ B ∈ q.val) ↔ _
      simp [eq, Finset.forall_mem_insert]

private theorem generated (q : Colour n) : Built q := by
  classical
  have join (s : Finset (Set (Fin n))) (hs : s.Nonempty)
      (h : ∀ A ∈ s, A ∈ q.val) :
      ∃ r : Colour n, Built r ∧ ∀ B, B ∈ r.val ↔ ∃ A ∈ s, A ⊆ B := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert A s hA ih =>
      have hmem := h A (Finset.mem_insert_self _ _)
      have hn : A.Nonempty := Set.nonempty_iff_ne_empty.mpr
        (fun e => q.property.1 (e ▸ hmem))
      obtain ⟨i, hi⟩ := hn
      obtain ⟨a, ha, ea⟩ := principal (Finset.univ.filter (· ∈ A))
        ⟨i, by simp [hi]⟩
      have pa (B : Set (Fin n)) : B ∈ a.val ↔ A ⊆ B := by
        simpa [Set.subset_def] using ea B
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, ha, fun B => by simpa using pa B⟩
      · obtain ⟨b, hb, eb⟩ := ih hs (fun C hC => h C (Finset.mem_insert_of_mem hC))
        refine ⟨update .redundant a b, Built.cross .redundant ha hb, ?_⟩
        intro B
        change (B ∈ a.val ∨ B ∈ b.val) ↔ _
        rw [pa, eb]
        simp only [Finset.mem_insert]
        aesop
  obtain ⟨r, hr, er⟩ := join (Finset.univ.filter (· ∈ q.val))
    ⟨Set.univ, by simp [q.property.2.1]⟩ (fun _ h => (Finset.mem_filter.mp h).2)
  have e : r = q := by
    apply Subtype.ext
    ext B
    rw [er]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨A, hA, e⟩ => q.property.2.2 A B hA e, fun h => ⟨B, h, le_rfl⟩⟩
  exact e ▸ hr

private theorem finiteFix {α : Type*} [PartialOrder α] [Finite α] (f : α → α)
    (h : ∀ a, f a ≤ a) (hf : Function.Injective f) : ∀ a, f a = a := by
  intro a
  refine (Finite.to_wellFoundedLT.wf : WellFounded (fun x y : α => x < y)).induction (C := fun x => f x = x) a ?_
  intro a ih
  by_contra hn
  exact hn (hf (ih (f a) (lt_of_le_of_ne (h a) hn)))

private theorem uniqueRead (R : Colour n → ℝ) : ∃! atoms, reads R atoms := by
  classical
  let wf : WellFounded (fun b a : Colour n => a < b) := Finite.to_wellFoundedGT.wf
  let atoms : Colour n → ℝ := wf.fix fun a rec =>
    R a - ∑ b : {b : Colour n // a < b}, rec b.val b.property
  have split (f : Colour n → ℝ) (a : Colour n) :
      (∑ b : Colour n with a.val ⊆ b.val, f b) =
        f a + ∑ b : {b : Colour n // a < b}, f b.val := by
    have e : (Finset.univ.filter fun b : Colour n => a.val ⊆ b.val) =
        insert a (Finset.univ.filter fun b : Colour n => a < b) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change a ≤ b ↔ b = a ∨ a < b
      rw [le_iff_lt_or_eq, or_comm, eq_comm]
    rw [e, Finset.sum_insert (by simp)]
    congr 1
    exact Finset.sum_subtype (p := fun b : Colour n => a < b) (Finset.univ.filter fun b => a < b) (by simp) f
  have eq (a : Colour n) :
      atoms a = R a - ∑ b : {b : Colour n // a < b}, atoms b.val := by
    unfold atoms
    rw [WellFounded.fix_eq]
  refine ⟨atoms, ?_, ?_⟩
  · intro a _
    rw [split, eq a, sub_add_cancel]
  · intro other ho
    funext a
    induction a using wf.induction with
    | h a ih =>
      have h := ho a (generated a)
      rw [split] at h
      rw [eq a, eq_sub_iff_add_eq]
      rw [h]
      congr 1
      exact Finset.sum_congr rfl (fun b _ => (ih b.val b.property).symm)

theorem OMA.solution : type_of% @OMA.S_mo_252397.main := by
  intro n
  refine ⟨?_, fun _ => rfl, ?_, ?_, generated, uniqueRead, ?_, ?_, ?_⟩
  · intro a b
    letI : WellFoundedLT (Set (Fin n)) := Finite.to_wellFoundedLT
    constructor
    · intro h B hB
      obtain ⟨A, hAB, hA⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ a.val) B (h hB.1)
      exact ⟨A, hA, hAB⟩
    · intro h B hB
      obtain ⟨C, hCB, hC⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ b.val) B hB
      obtain ⟨A, hA, hAC⟩ := h C hC
      exact a.property.2.2 A B hA.1 (hAC.trans hCB)
  · intro g a
    cases g <;> apply Subtype.ext <;> ext B <;>
      simp [update, Set.mem_union, Set.mem_inter_iff]
  · intro g h a b c
    cases g <;> cases h <;> apply Subtype.ext <;> ext B <;>
      simp only [update, Set.mem_union, Set.mem_inter_iff] <;> tauto
  · intro m p info
    exact uniqueRead (minimumInfo p info)
  · intro f h hf a b
    rcases h with h | h
    · exact finiteFix (α := (Colour n)ᵒᵈ) (fun a => f a b) (fun a => h a b) (hf b) a
    · exact finiteFix (fun a => f a b) (fun a => h a b) (hf b) a
  · intro hn g
    constructor
    · intro ⟨undo, hu⟩
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have hij : i ≠ j := by
        intro e
        have hv := congrArg Fin.val e
        change (0 : ℕ) = 1 at hv
        omega
      have fixed (a b : Colour n) : update g a b = a := by
        have e : update g (update g a b) b = update g a b := by
          cases g <;> apply Subtype.ext <;> ext B <;>
            simp only [update, Set.mem_union, Set.mem_inter_iff] <;> tauto
        exact (hu _ _).symm.trans ((congrArg (fun c => undo c b) e).trans (hu _ _))
      have mem (A : Set (Fin n)) :=
        Set.ext_iff.mp (congrArg Subtype.val (fixed (input i) (input j))) A
      cases g with
      | keep => rfl
      | joint => simpa [update, input, hij.symm] using mem ({i} : Set (Fin n))
      | redundant => simpa [update, input, hij] using mem ({j} : Set (Fin n))
    · rintro rfl
      exact ⟨fun a _ => a, fun _ _ => rfl⟩

end
