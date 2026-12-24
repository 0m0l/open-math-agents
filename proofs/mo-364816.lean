import OMAStatements.S_mo_364816
import Mathlib

-- Credit: @Oceanswave
-- Every finite table occurs in the nested tuple enumeration. The isomorphism
-- relation is an equivalence, so equivalent queries find the same first
-- candidate; filtering for these fixed points chooses one table per class.
open OMA.S_mo_364816
namespace LatticeTables

private theorem tuples_complete {α : Type} (values : List α) (all : ∀ a, a ∈ values)
    (n : ℕ) (t : Fin n → α) : t ∈ tuples values n := by
  induction n with
  | zero =>
    have he : t=Fin.elim0 := funext (fun i => i.elim0)
    simp [tuples,he]
  | succ n ih =>
    rw [tuples,List.mem_flatMap]
    refine ⟨t 0,all _,List.mem_map.mpr ⟨Fin.tail t,ih _,?_⟩⟩
    exact Fin.cons_self_tail t

private lemma candidates_iff {n} (R : Relation n) (t : Table n) : t ∈ candidates R ↔ Valid R t := by
  have h := tuples_complete (tuples [false,true] n)
    (tuples_complete [false,true] (fun b => by cases b <;> simp) n) n t
  simp [candidates,h]

private theorem iso_equiv {n} (R : Relation n) (d : Bool) : Equivalence (Isomorphic R d) := by
  constructor
  · intro a;exact ⟨Equiv.refl _,fun _ _ => rfl,fun _ _ _ _ _ => Iff.rfl⟩
  · rintro a b ⟨s,ht,hr⟩
    refine ⟨s.symm,fun x y => ?_,fun hd a b j m => ?_⟩
    · simpa using (ht (s.symm x) (s.symm y)).symm
    · simpa using (hr hd (s.symm a) (s.symm b) (s.symm j) (s.symm m)).symm
  · rintro a b f ⟨s,h₁,k₁⟩ ⟨t,h₂,k₂⟩
    exact ⟨s.trans t,fun x y => (h₁ x y).trans (h₂ _ _),
      fun hd x y j m => (k₁ hd x y j m).trans (k₂ hd _ _ _ _)⟩

private theorem first_complete {α : Type} (xs : List α) (p : α → Bool)
    (x : α) (mem : x ∈ xs) (good : p x=true) :
    ∃ u, xs.find? p=some u ∧ u∈xs ∧ p u=true := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    by_cases h : p a=true
    · exact ⟨a,by simp [h],List.mem_cons_self,h⟩
    · have tail : x ∈ xs := (List.mem_cons.mp mem).resolve_left (fun e => h (e ▸ good))
      obtain ⟨u,found,hu,hit⟩ := ih tail
      exact ⟨u,by simpa [h] using found,List.mem_cons_of_mem _ hu,hit⟩

theorem enumerate_correct (n : ℕ) (R : Relation n) (d : Bool) :
    let reps := enumerate R d
    reps.Nodup ∧ (∀ t∈reps,Valid R t) ∧ (∀ t,Valid R t → ∃ u∈reps,Isomorphic R d t u) ∧
    (∀ t∈reps,∀ u∈reps,Isomorphic R d t u → t=u) := by
  let first (t : Table n) := (candidates R).find? (fun u => decide (Isomorphic R d t u))
  have eqv := iso_equiv R d
  have same (t u : Table n) (h : Isomorphic R d t u) : first t=first u := by
    apply congrArg ((candidates R).find?)
    funext v
    have e : Isomorphic R d t v ↔ Isomorphic R d u v :=
      ⟨fun hv => eqv.trans (eqv.symm h) hv,fun hv => eqv.trans h hv⟩
    simp only [e]
  have member (t : Table n) : t∈enumerate R d ↔ t∈candidates R ∧ first t=some t := by
    simp [enumerate,first]
  refine ⟨List.nodup_dedup _,fun t ht => (candidates_iff R t).mp ((member t).mp ht).1,?_,?_⟩
  · intro t ht
    have query := first_complete (candidates R) (fun u => decide (Isomorphic R d t u)) t
      ((candidates_iff _ _).mpr ht) (by simpa using eqv.refl t)
    obtain ⟨u,found,hu,hit⟩ := query
    have iso : Isomorphic R d t u := of_decide_eq_true hit
    exact ⟨u,(member u).mpr ⟨hu,(same t u iso).symm.trans found⟩,iso⟩
  · intro t ht u hu iso
    exact Option.some.inj (((member t).mp ht).2.symm.trans ((same t u iso).trans ((member u).mp hu).2))

end LatticeTables
theorem OMA.solution : type_of% @OMA.S_mo_364816.main := LatticeTables.enumerate_correct
