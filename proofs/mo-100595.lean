import OMAStatements.S_mo_100595
import Mathlib

open Set Topology OMA.S_mo_100595 in
theorem OMA.solution : type_of% @OMA.S_mo_100595.main := by
  intro R
  classical
  let tag : ℕ → Baire → ℕ := fun n y => y (Nat.pair n 0)
  let proj : ℕ → Baire → Baire := fun n y m => y (Nat.pair n (m + 1))
  let U : Set Baire := {y | ∃ n, (tag n y = 0 ∧ proj n y ∈ R) ∨ (tag n y ≠ 0 ∧ proj n y ∉ R)}
  have hc : ∀ A : ℕ → Set Baire, (∀ n, WEq (A n) R) → WRed (⋃ n, A n) U := by
    intro A hA
    choose f hf hor using fun n => (hA n).1
    let b : ℕ → ℕ := fun n => if f n ⁻¹' R = A n then 0 else 1
    let F : Baire → Baire := fun z k =>
      if (Nat.unpair k).2 = 0 then b (Nat.unpair k).1
      else f (Nat.unpair k).1 z ((Nat.unpair k).2 - 1)
    have hFc : Continuous F := by fun_prop
    have htag : ∀ n z, tag n (F z) = b n := by aesop
    have hproj : ∀ n z, proj n (F z) = f n z := by aesop
    refine ⟨F, hFc, Or.inl ?_⟩
    ext z
    simp only [mem_preimage, mem_iUnion, U, mem_setOf_eq, htag, hproj]
    apply exists_congr
    intro n
    by_cases hn : f n ⁻¹' R = A n
    · grind
    · grind
  refine ⟨⟨U, fun A B hA hB => ?_⟩, ⟨U, hc⟩⟩
  have := hc (fun n => if n = 0 then A else B) (fun n => by
    by_cases h : n = 0
    · simp only [h, if_true]; exact hA
    · simp only [h, if_false]; exact hB)
  have e : (⋃ n, (fun n => if n = 0 then A else B) n) = A ∪ B := by
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · grind
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  rw [e] at this
  exact this
