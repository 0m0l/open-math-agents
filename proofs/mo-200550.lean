import OMAStatements.S_mo_200550
import Mathlib

theorem helperPad : ∀ (l : List Bool) (n : ℕ), l.length ≤ n →
    (List.ofFn (fun i : Fin n => l[i.1]?)).reduceOption = l := by
  intro l
  induction l with
  | nil =>
    intro n _
    induction n with
    | zero => simp
    | succ m ih => simp [List.ofFn_succ, ih]
  | cons a l ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ m =>
      simp only [List.length_cons] at hn
      simp [List.ofFn_succ, ih m (by omega)]

open OMA.S_mo_200550 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  intro data ⟨c0, hc0⟩
  refine ⟨?_, ?_⟩
  · intro b c hc x hx
    simp only [search, Finset.mem_filter] at hc
    have := hc.2 hx
    simp only [Finset.mem_image] at this
    obtain ⟨w, _, hw⟩ := this
    exact ⟨_, hw⟩
  · classical
    choose! w hw using hc0
    set S : ℕ := ∑ i, ∑ j, (c0 i j).natAbs with hS
    set L : ℕ := ∑ x ∈ data, (w x).length with hL
    refine ⟨S + L, c0, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]
      intro i j
      have h1 : (c0 i j).natAbs ≤ S := by
        calc (c0 i j).natAbs ≤ ∑ j, (c0 i j).natAbs :=
              Finset.single_le_sum (f := fun j => (c0 i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          _ ≤ S := Finset.single_le_sum (f := fun i => ∑ j, (c0 i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      refine ⟨(c0 i j + (S + L : ℕ)).toNat, ?_, ?_⟩
      · omega
      · omega
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have h2 : (w x).length ≤ L :=
        Finset.single_le_sum (f := fun x => (w x).length) (fun _ _ => Nat.zero_le _) hx
      refine ⟨fun i => (w x)[i.1]?, ?_⟩
      rw [helperPad _ _ (by omega)]
      exact hw x hx
