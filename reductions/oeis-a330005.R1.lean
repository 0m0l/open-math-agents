import OMAStatements.S_oeis_a330005

-- Credit: @TheBeems
-- Fixed-length chain interpretation: desk #476517 and #493575.
namespace OMA.R_oeis_a330005_R1

open OMA.S_oeis_a330005

def H1 : Prop :=
  ∀ n : ℕ, a (n + 2) = OMA.S_oeis_a330005.next (terms (n + 1))

def H2 : Prop :=
  ∀ b : ℕ, ∃ n : ℕ, ∃ S : Finset ℕ, b ≤ S.card ∧
    ∀ L ∈ S, EndsWithSquare (terms (n + 1)) L

def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ a n ≤ a j + 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a330005.main := by
  intro h1 h2 h3 m
  have lower (w : List ℕ) (S : Finset ℕ)
      (hs : ∀ L ∈ S, EndsWithSquare w L) :
      S.card ≤ OMA.S_oeis_a330005.next w := by
    unfold OMA.S_oeis_a330005.next
    apply Finset.card_le_card_of_injOn (fun L => (L, 1))
    · intro L hL
      have h := hs L hL
      have hp := h.1
      have hl := h.2.1
      have hLw : L ≤ w.length := by omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hLw⟩,
        Finset.mem_Icc.mpr ⟨le_rfl, hp.trans hLw⟩⟩, ?_⟩
      change EndsWithChain w L 1
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [List.rdrop] using h
    · intro x _ y _ he
      exact congrArg Prod.fst he
  have hex : ∃ n : ℕ, 1 ≤ n ∧ m ≤ a n := by
    obtain ⟨n, S, hb, hs⟩ := h2 m
    refine ⟨n + 2, by omega, ?_⟩
    rw [h1 n]
    exact hb.trans (lower _ S hs)
  have hn := Nat.find_spec hex
  refine ⟨Nat.find hex, hn.1, le_antisymm ?_ hn.2⟩
  have hp := hn.1
  by_cases he : Nat.find hex = 1
  · rw [he, show a 1 = 0 from rfl]
    exact Nat.zero_le _
  obtain ⟨j, hj, hjn, hjv⟩ := h3 (Nat.find hex) (by omega)
  have hlt : a j < m := lt_of_not_ge (fun h => Nat.find_min hex hjn ⟨hj, h⟩)
  omega

end OMA.R_oeis_a330005_R1
