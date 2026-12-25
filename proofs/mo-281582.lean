import OMAStatements.S_mo_281582
import Mathlib

open OMA.S_mo_281582

theorem OMA.solution : type_of% @OMA.S_mo_281582.main := by
  classical
  intro d k hk V inst T compat nodes cover h
  have zero_ne : (0 : Fin (k+1)) ≠ top k := by
    intro e
    have := congrArg Fin.val e
    change 0 = k at this
    omega
  have commute (a : Grid d k) (i j : Fin d) :
      reset (reset a i) j = reset (reset a j) i := by
    funext l
    simp only [reset]
    split_ifs <;> rfl
  have extend (s : List (Fin d)) : ∃ f : Grid d k → V,
      (∀ i ∈ s, ∀ a, a i = top k → f a = T i a (f (reset a i))) ∧
      (∀ a ha, f a = h ⟨a, ha⟩) := by
    induction s with
    | nil =>
      refine ⟨fun a => if ha : ∀ i, a i ≠ top k then h ⟨a, ha⟩ else Classical.choice inst,
        by simp, ?_⟩
      intro a ha
      simp [ha]
    | cons j s ih =>
      obtain ⟨f, hf, hb⟩ := ih
      refine ⟨fun a => if a j = top k then T j a (f (reset a j)) else f a, ?_, ?_⟩
      · intro i hi a ai
        by_cases e : i = j
        · subst i
          simp [ai, reset, zero_ne]
        have mem := (List.mem_cons.mp hi).resolve_left e
        have rj : reset a i j = a j := by simp [reset, Ne.symm e]
        simp only [rj]
        by_cases aj : a j = top k
        · have ri : reset a j i = top k := by simp [reset, e, ai]
          rw [if_pos aj, if_pos aj, hf i mem _ ri, commute a j i, compat i j a e ai aj]
        · simpa only [if_neg aj] using hf i mem a ai
      · intro a ha
        simp [ha j, hb a ha]
  obtain ⟨f, hf, hb⟩ := extend nodes
  refine ⟨f, fun i => hf i (cover i), hb, ?_⟩
  intro g hg gb
  have agree (s : List (Fin d)) (a : Grid d k)
      (hs : ∀ i, a i = top k → i ∈ s) : g a = f a := by
    induction s generalizing a with
    | nil =>
      have ha : ∀ i, a i ≠ top k := fun i hi => List.not_mem_nil (hs i hi)
      rw [gb a ha, hb a ha]
    | cons j s ih =>
      by_cases aj : a j = top k
      · rw [hg j a aj, hf j (cover j) a aj]
        congr 1
        apply ih
        intro i hi
        by_cases e : i = j
        · subst i
          simp [reset, zero_ne] at hi
        · exact (List.mem_cons.mp (hs i (by simpa [reset, e] using hi))).resolve_left e
      · apply ih
        intro i hi
        exact (List.mem_cons.mp (hs i hi)).resolve_left (by rintro rfl; contradiction)
  funext a
  exact agree nodes a (fun i _ => cover i)
