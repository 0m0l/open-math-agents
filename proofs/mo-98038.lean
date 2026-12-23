import OMAStatements.S_mo_98038

open OMA.S_mo_98038

namespace OMA.P_mo_98038

lemma fixed_root {r : ℕ} (p : Parents r) (w : List (Edges r)) :
    run p w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp [run, letter, Ne.symm (Fin.succ_ne_zero j), ih]

lemma fixed_child {r : ℕ} (p : Parents r) (w : List (Edges r)) (i : Edges r)
    (h : i ∉ w) : run p w i.succ = i.succ := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hn : i ≠ j := fun e => h (by simp [e])
    have hs : i.succ ≠ j.succ := fun e => hn (Fin.succ_injective r e)
    exact (by simpa [run, letter, hs] using ih (fun hi => h (List.mem_cons_of_mem j hi)))

lemma all_mem {r : ℕ} (p : Parents r) (kept : Finset (Edges r))
    (w : List (Edges r)) (hw : resets p kept w) (i : Edges r) : i ∈ w := by
  by_contra h
  have he := hw.2 i.succ
  rw [fixed_child p w i h, fixed_root] at he
  exact Fin.succ_ne_zero i he

lemma build_word {r : ℕ} (p : Parents r)
    (hp : ∀ i, (p i).val < i.succ.val) :
    ∀ k : ℕ, k ≤ r → ∃ w : List (Edges r),
      w.length = k ∧ ∀ x : States r, x.val ≤ k → run p w x = 0 := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨[], rfl, ?_⟩
    intro x hx
    change x = 0
    exact Fin.ext (by simpa using hx)
  | succ k ih =>
    intro hk
    obtain ⟨w, hw, hr⟩ := ih (by omega)
    let i : Edges r := ⟨k, by omega⟩
    refine ⟨i :: w, by simp [hw], ?_⟩
    intro x hx
    change run p w (letter p i x) = 0
    apply hr
    unfold letter
    split
    · have hh := hp i
      change (p i).val < k + 1 at hh
      omega
    · rename_i hne
      have hn : x.val ≠ k + 1 := fun e => hne (Fin.ext e)
      omega

end OMA.P_mo_98038

open OMA.P_mo_98038

theorem OMA.solution : type_of% @OMA.S_mo_98038.main := by
  classical
  intro r parent hp
  obtain ⟨w, hw, hr⟩ := build_word parent hp r le_rfl
  have hreset : resets parent Finset.univ w := by
    refine ⟨by simp, ?_⟩
    intro x
    rw [fixed_root]
    exact hr x (by have := x.isLt; omega)
  have hequiv : ∀ kept : Finset (Edges r),
      (∃ v, resets parent kept v) ↔ kept = Finset.univ := by
    intro kept
    constructor
    · rintro ⟨v, hv⟩
      ext i
      simp only [Finset.mem_univ, iff_true]
      exact hv.1 i (all_mem parent kept v hv i)
    · rintro rfl
      exact ⟨w, hreset⟩
  refine ⟨hequiv, ?_, ?_⟩
  · intro kept
    by_cases hk : kept = Finset.univ
    · subst kept
      rw [if_pos rfl]
      unfold shortest
      apply IsLeast.csInf_eq
      constructor
      · exact ⟨w, hreset, by rw [hw]⟩
      · rintro l ⟨v, hv, rfl⟩
        have hvset : v.toFinset = Finset.univ := by
          ext i
          simp [all_mem parent Finset.univ v hv i]
        have hc := v.toFinset_card_le
        rw [hvset, Finset.card_fin] at hc
        exact_mod_cast hc
    · rw [if_neg hk]
      unfold shortest
      have hempty : {l : WithTop ℕ | ∃ v, resets parent kept v ∧
        (v.length : WithTop ℕ) = l} = ∅ := by
        ext l
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨v, hv, _⟩
        exact hk ((hequiv kept).mp ⟨v, hv⟩)
      rw [hempty, WithTop.sInf_empty]
  · have hout : outcomes parent = {Finset.univ} := by
      ext kept
      simp [outcomes, hequiv]
    simp [probability, hout, Fintype.card_finset]
