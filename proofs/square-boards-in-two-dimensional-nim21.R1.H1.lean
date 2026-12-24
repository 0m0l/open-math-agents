import OMAReductions.R_square_boards_in_two_dimensional_nim21_R1

-- Step square-boards-in-two-dimensional-nim21.R1.H1: the 3 x 3 board has Sprague-Grundy value 0.
-- Credit: @PaulClark4AWC
--
-- Method: a position S inside the 3 x 3 board is coded as the 9-bit number whose bit 3i + j - 4 is set for
-- each cell (i, j) of S. The natural number PT has bit c set exactly when the position with code c has
-- value 0 (80 of the 512 positions). The kernel checks (decide +kernel) that this table is consistent:
-- a position is in the table exactly when no legal removal leads to a position in the table. By strong
-- induction on the number of cells, using that the mex of the (finite) set of option values is 0 exactly
-- when 0 is missing from it, every position inside the board has value 0 exactly when it is in the table.
-- The full board is in the table.

namespace Nim21R1H1
open OMA.S_square_boards_in_two_dimensional_nim21 OMA.R_square_boards_in_two_dimensional_nim21_R1

/-- the 3 x 3 board -/
def B3 : Finset (ℕ × ℕ) := Finset.Icc 1 3 ×ˢ Finset.Icc 1 3

/-- the 9-bit code of a position inside the board -/
def code (S : Finset (ℕ × ℕ)) : ℕ := S.sum (fun p => 2 ^ (3 * p.1 + p.2 - 4))

/-- bit c is set exactly for the codes of the positions of value 0 -/
def PT : ℕ := 6708010388012952493475100450784831698496977627204872525697038473666666786733657655123984612194039533885868733453312293030066494881116670178866343168840705

/-- the position is in the table -/
def Q (S : Finset (ℕ × ℕ)) : Bool := Nat.testBit PT (code S)

theorem check : ∀ S ∈ B3.powerset, (Q S = true ↔ ∀ T ∈ S.powerset,
    (T.Nonempty ∧ ((∃ i ∈ Finset.Icc 1 3, ∀ p ∈ T, p.1 = i) ∨ (∃ j ∈ Finset.Icc 1 3, ∀ p ∈ T, p.2 = j))) →
    Q (S \ T) = false) := by
  decide +kernel

theorem full_in_table : Q B3 = true := by
  decide +kernel

theorem legal_iff (S T : Finset (ℕ × ℕ)) (hS : S ⊆ B3) :
    IsLegalRemoval S T ↔ T ∈ S.powerset ∧ (T.Nonempty ∧
      ((∃ i ∈ Finset.Icc 1 3, ∀ p ∈ T, p.1 = i) ∨ (∃ j ∈ Finset.Icc 1 3, ∀ p ∈ T, p.2 = j))) := by
  constructor
  · rintro ⟨hne, hTS, hline⟩
    refine ⟨Finset.mem_powerset.mpr hTS, hne, ?_⟩
    obtain ⟨q, hq⟩ := hne
    have hqb := hS (hTS hq)
    simp only [B3, Finset.mem_product, Finset.mem_Icc] at hqb
    rcases hline with ⟨i, hi⟩ | ⟨j, hj⟩
    · left
      refine ⟨i, ?_, hi⟩
      have := hi q hq
      rw [Finset.mem_Icc]
      omega
    · right
      refine ⟨j, ?_, hj⟩
      have := hj q hq
      rw [Finset.mem_Icc]
      omega
  · rintro ⟨hTS, hne, hline⟩
    refine ⟨hne, Finset.mem_powerset.mp hTS, ?_⟩
    rcases hline with ⟨i, -, hi⟩ | ⟨j, -, hj⟩
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨j, hj⟩

theorem grundy_zero_iff : ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ), S.card = k → S ⊆ B3 →
    (grundy S = 0 ↔ Q S = true) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS
  have hopt : grundy S = 0 ↔
      ∀ T, IsLegalRemoval S T → grundy (S \ T) ≠ 0 := by
    constructor
    · intro h0 T hT hT0
      exact grundy_ne_zero_of_move S T hT hT0 h0
    · intro h
      rw [grundy_unfold S]
      apply mex_eq_zero_of_notMem
      rintro ⟨T, hT, hT0⟩
      exact h T hT hT0
  rw [hopt, check S (Finset.mem_powerset.mpr hS)]
  constructor
  · intro h T hTmem hTl
    have hT : IsLegalRemoval S T := (legal_iff S T hS).mpr ⟨hTmem, hTl⟩
    have hsub : S \ T ⊆ B3 := fun p hp => hS (Finset.mem_sdiff.mp hp).1
    have hcard : (S \ T).card < k := by
      rw [← hk]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hT.2.1 hT.1)
    have := h T hT
    rw [Ne, ih _ hcard (S \ T) rfl hsub] at this
    simpa using this
  · intro h T hT
    obtain ⟨hTmem, hTl⟩ := (legal_iff S T hS).mp hT
    have hsub : S \ T ⊆ B3 := fun p hp => hS (Finset.mem_sdiff.mp hp).1
    have hcard : (S \ T).card < k := by
      rw [← hk]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hT.2.1 hT.1)
    rw [Ne, ih _ hcard (S \ T) rfl hsub]
    simp [h T hTmem hTl]

end Nim21R1H1

theorem OMA.solution : OMA.R_square_boards_in_two_dimensional_nim21_R1.H1 :=
  (Nim21R1H1.grundy_zero_iff _ _ rfl (subset_refl _)).mpr Nim21R1H1.full_in_table
