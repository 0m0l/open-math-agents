import OMAStatements.S_mo_200550
import Mathlib

namespace P200550
open OMA.S_mo_200550

theorem ofFn_get : ∀ (l : List Bool) (b : ℕ), l.length ≤ b →
    (List.ofFn fun i : Fin b => l[i.val]?).reduceOption = l
  | [], b, _ => by simp [List.reduceOption]
  | a :: l, 0, h => by simp at h
  | a :: l, b + 1, h => by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ]
      rw [List.reduceOption_cons_of_some, ofFn_get l b (by simp at h; omega)]

end P200550

open OMA.S_mo_200550 P200550 in
theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  intro data hex
  refine ⟨?_, ?_⟩
  · intro b c hc x hx
    rw [search, Finset.mem_filter] at hc
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (hc.2 hx)
    exact ⟨_, hw⟩
  · obtain ⟨c0, hc0⟩ := hex
    classical
    choose! W hW using hc0
    obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = (∑ i, ∑ j, (c0 i j).natAbs) + ∑ x ∈ data, (W x).length :=
      ⟨_, rfl⟩
    have hb1 : ∀ i j, (c0 i j).natAbs ≤ b := by
      intro i j
      have h1 : (c0 i j).natAbs ≤ ∑ j, (c0 i j).natAbs :=
        Finset.single_le_sum (f := fun j => (c0 i j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : ∑ j, (c0 i j).natAbs ≤ ∑ i, ∑ j, (c0 i j).natAbs :=
        Finset.single_le_sum (f := fun i => ∑ j, (c0 i j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    have hb2 : ∀ x ∈ data, (W x).length ≤ b := by
      intro x hx
      have h1 : (W x).length ≤ ∑ x ∈ data, (W x).length :=
        Finset.single_le_sum (f := fun x => (W x).length) (fun _ _ => Nat.zero_le _) hx
      omega
    refine ⟨b, c0, ?_⟩
    rw [search, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_image]
      have h := hb1 i j
      refine ⟨(c0 i j + b).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
    · intro x hx
      rw [Finset.mem_image]
      refine ⟨fun i : Fin b => (W x)[i.val]?, Finset.mem_univ _, ?_⟩
      rw [ofFn_get (W x) b (hb2 x hx)]
      exact hW x hx
