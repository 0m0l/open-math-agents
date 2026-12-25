import OMAReductions.R_mo_350448_R2_H2_R1
import Mathlib

/-!
# The upper bound for Sidon sets in arbitrary finite groups

Source https://mathoverflow.net/questions/350448, statement by @Dugongue.
Reductions by @dogaozden and @green1052.
The maximizer and disjoint-product arguments below are adapted from
@Dolcruz, https://github.com/lefttosolve2/open-math-agents/pull/29019
(reductions/mo-350448.R1.lean), located via the reuse wiki.
Working with natural numbers gives the sharper bound |S|² ≤ 4|G| + 1
by keeping both part sizes in the odd case.
-/
-- Credit: @pankajarm

open OMA.S_mo_350448 Finset

private lemma attained_sizes_bounded (G : Type) [Group G] [Fintype G] :
    {k : ℕ | ∃ S : Finset G, S.card = k ∧ IsSidonSubset S} ⊆ Set.Iic (Fintype.card G) := by
  rintro _ ⟨S, rfl, _⟩
  exact S.card_le_univ

private lemma exists_maximizer (G : Type) [Group G] [Fintype G] :
    ∃ S : Finset G, S.card = Sid G ∧ IsSidonSubset S := by
  let sizes := {k : ℕ | ∃ S : Finset G, S.card = k ∧ IsSidonSubset S}
  have hn : sizes.Nonempty := ⟨0, ∅, rfl, by simp [IsSidonSubset]⟩
  exact hn.csSup_mem ((Set.finite_Iic _).subset (attained_sizes_bounded G))

private lemma cross_product_bound {G : Type} [Group G] [Fintype G] {S A B : Finset G}
    (hs : IsSidonSubset S) (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B) :
    A.card * B.card ≤ Fintype.card G := by
  classical
  let f (p : A × B) : G := p.1.val * p.2.val
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change a.val * b.val = c.val * d.val at h
    by_cases ac : a.val = c.val
    · have bd : b.val = d.val := mul_left_cancel (ac ▸ h)
      exact Prod.ext (Subtype.ext ac) (Subtype.ext bd)
    by_cases bd : b.val = d.val
    · exact (ac (mul_right_cancel (bd ▸ h))).elim
    have diff (u : A) (v : B) : u.val ≠ v.val :=
      fun eq => Finset.disjoint_left.mp hd u.property (eq ▸ v.property)
    exact (hs a (ha a.property) b (hb b.property) c (ha c.property) d (hb d.property)
      (diff a b) ac (diff a d) (diff c b).symm bd (diff c d) h).elim
  simpa using Fintype.card_le_of_injective f inj

private lemma sid_square (G : Type) [Group G] [Fintype G] :
    Sid G ^ 2 ≤ 4 * Fintype.card G + 1 := by
  classical
  obtain ⟨S, hsize, hs⟩ := exists_maximizer G
  obtain ⟨A, ha, hhalf⟩ := exists_subset_card_eq (s := S) (Nat.div_le_self S.card 2)
  have hcross := cross_product_bound hs ha (sdiff_subset (s := S) (t := A)) disjoint_sdiff
  rw [card_sdiff_of_subset ha] at hcross
  let b := S.card - A.card
  have hprod : A.card * b ≤ Fintype.card G := hcross
  have hadd : Sid G = A.card + b := by dsimp [b]; omega
  have hcases : b = A.card ∨ b = A.card + 1 := by dsimp [b]; omega
  rw [hadd]
  rcases hcases with h | h <;> rw [h] at hprod ⊢ <;> nlinarith

theorem OMA.solution : OMA.R_mo_350448_R2_H2_R1.H1 := by
  refine ⟨3, by decide, ?_⟩
  intro G _ _
  have h := sid_square G
  have hp := Fintype.card_pos (α := G)
  norm_num
  omega
