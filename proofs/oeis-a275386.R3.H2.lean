import OMAReductions.R_oeis_a275386_R3
import Mathlib

-- Credit: @pankajarm. A missing target has finitely many visited prime predecessors.
open OMA.S_oeis_a275386

/- The finite-predecessor argument is due to @wzwzwz9394 (desk #2453387)
and @TheBeems (PR #272645). The prefix membership lemma adapts
@brendan-sherrin (PR #277264). Here first occurrence times bound all
predecessors without any assumption of continued positive selection. -/
private lemma absent_mem (x k : ℕ) : x ∈ terms k ↔ ∃ j ≤ k, a (j+1) = x := by
  induction k with
  | zero => simp [terms, a, eq_comm]
  | succ k ih =>
    change x ∈ a (k+2) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, hjx⟩)
      · exact ⟨k+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, hjx⟩
    · rintro ⟨j, hj, hjx⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact Or.inl hjx.symm
      · exact Or.inr ⟨j, by omega, hjx⟩

theorem OMA.solution : OMA.R_oeis_a275386_R3.H2 := by
  classical
  intro m hm hmiss
  let first := fun y : ℕ =>
    if h : ∃ i : ℕ, a (i+1) = y then Nat.find h else 0
  let K := (Finset.range (m+1)).sup first
  let B := (Finset.range K).sup (fun j => a (j+1))
  refine ⟨max m B, ?_⟩
  rintro x hx hp j rfl
  have hK : K ≤ j := by
    by_contra! h
    have : a (j+1) ≤ B := Finset.le_sup (f := fun k => a (k+1)) (Finset.mem_range.mpr h)
    omega
  let S : Set ℕ := {y : ℕ | 0 < y ∧ y ∉ terms j ∧
    (cat (Int.natAbs ((a (j+1) : ℤ) - y)) y).Prime}
  have hs : m ∈ S := by
    have hdiff : Int.natAbs ((a (j+1) : ℤ) - m) = a (j+1) - m := by omega
    refine ⟨hm, ?_, by rwa [hdiff]⟩
    intro hmem
    obtain ⟨i, _, hi⟩ := (absent_mem m j).mp hmem
    exact hmiss i hi
  have hex : ∃ i : ℕ, a (i+1) = sInf S := ⟨j+1, rfl⟩
  have heq : a (first (sInf S)+1) = sInf S := by
    simp only [first, dif_pos hex]
    exact Nat.find_spec hex
  have hle : first (sInf S) ≤ K :=
    Finset.le_sup (f := first) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sInf_le hs)))
  have hfresh : sInf S ∉ terms j := (Nat.sInf_mem (show S.Nonempty from ⟨m, hs⟩)).2.1
  exact hfresh ((absent_mem _ _).mpr ⟨_, hle.trans hK, heq⟩)
