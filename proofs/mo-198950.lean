import OMAStatements.S_mo_198950
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Fintype.Card

open OMA.S_mo_198950

theorem OMA.solution : type_of% @OMA.S_mo_198950.main := by
  classical
  intro _ X hx
  rintro ⟨S, ⟨e⟩, hS⟩
  letI : Infinite X := not_finite_iff_infinite.mp fun h => by
    letI : Finite X := h
    obtain ⟨l, _, hl⟩ := Finite.exists_univ_list X
    obtain ⟨x, hxl⟩ := hx l
    exact hxl (hl x)
  have encodable (A : S) : ∃ p : Option (X × X),
      match p with
      | none => A.val = ∅
      | some (x, y) => x ∈ A.val ∧ y ∈ A.val ∧ (x = y → A.val = {x}) := by
    by_cases hA : A.val.Nonempty
    · rcases hA.exists_eq_singleton_or_nontrivial with ⟨x, h⟩ | ⟨x, hx, y, hy, hxy⟩
      · have hm : x ∈ A.val := by simp [h]
        exact ⟨some (x, x), hm, hm, fun _ => h⟩
      · exact ⟨some (x, y), hx, hy, fun h => (hxy h).elim⟩
    · exact ⟨none, Set.not_nonempty_iff_eq_empty.mp hA⟩
  choose code hcode using encodable
  have hinj : Function.Injective code := by
    intro A B he
    apply Subtype.ext
    have hA := hcode A
    have hB := hcode B
    rw [← he] at hB
    generalize code A = p at hA hB
    rcases p with _ | ⟨x, y⟩
    · exact hA.trans hB.symm
    · obtain ⟨hxA, hyA, hsA⟩ := hA
      obtain ⟨hxB, hyB, hsB⟩ := hB
      by_cases hxy : x = y
      · exact (hsA hxy).trans (hsB hxy).symm
      · by_contra hne
        exact hxy (hS A.val A.property B.val B.property hne ⟨hxA, hxB⟩ ⟨hyA, hyB⟩)
  have hX := Cardinal.aleph0_le_mk X
  have hcard : Cardinal.mk (Option (X × X)) = Cardinal.mk X := by
    rw [Cardinal.mk_option, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hX,
      Cardinal.add_one_eq hX]
  have hle := Cardinal.mk_le_of_injective hinj
  rw [← Cardinal.mk_congr e, hcard, Cardinal.mk_set] at hle
  exact (not_le_of_gt (Cardinal.cantor (Cardinal.mk X))) hle
