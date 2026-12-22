import OMAStatements.S_mo_129276
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_129276.main := by
  intro n
  let d : ℝ := 2 ^ n
  have hd : 0 < d := by dsimp [d]; positivity
  let b : ℤ := ⌊Real.pi * d⌋
  have hb : 0 ≤ b := Int.floor_nonneg.2 (mul_nonneg Real.pi_pos.le hd.le)
  let C (i : ℤ) := Ico ((i : ℝ) / d) (((i : ℝ) + 1) / d)
  let J := Icc (0 : ℝ) Real.pi
  have hi (i : ℤ) : (i : ℝ) / d < ((i : ℝ) + 1) / d :=
    div_lt_div_of_pos_right (by linarith) hd
  have hmeet : {i : ℤ | (C i ∩ J).Nonempty} = Icc 0 b := by
    ext i
    change (C i ∩ J).Nonempty ↔ 0 ≤ i ∧ i ≤ b
    constructor
    · rintro ⟨x, ⟨hx₁, hx₂⟩, ⟨hx₀, hx₃⟩⟩
      have hpos : 0 < (i : ℝ) + 1 := by simpa using (lt_div_iff₀ hd).1 (hx₀.trans_lt hx₂)
      have hleft : 0 ≤ i := by
        have h : (0 : ℤ) < i + 1 := by exact_mod_cast hpos
        omega
      have hright : (i : ℝ) ≤ Real.pi * d := (div_le_iff₀ hd).1 (hx₁.trans hx₃)
      exact ⟨hleft, Int.le_floor.2 hright⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨(i : ℝ) / d, ⟨le_rfl, hi i⟩,
        ⟨div_nonneg (by exact_mod_cast h₁) hd.le, (div_le_iff₀ hd).2 (Int.le_floor.1 h₂)⟩⟩
  have hsubset : {i : ℤ | C i ⊆ J} = Ico 0 b := by
    ext i
    change C i ⊆ J ↔ 0 ≤ i ∧ i < b
    constructor
    · intro h
      have hleft := h (show (i : ℝ) / d ∈ C i from ⟨le_rfl, hi i⟩)
      have h₁ : 0 ≤ i := by
        have hh : (0 : ℝ) ≤ i := by
          simpa using (le_div_iff₀ hd).1 hleft.1
        exact_mod_cast hh
      have h₂ : (((i : ℝ) + 1) / d) ≤ Real.pi := by
        by_contra! he
        let a := max ((i : ℝ) / d) Real.pi
        have ha : a < ((i : ℝ) + 1) / d := max_lt (hi i) he
        let x := (a + ((i : ℝ) + 1) / d) / 2
        have hax : a < x := by dsimp [x]; linarith
        have hx : x ∈ C i := ⟨(le_max_left _ _).trans hax.le, by dsimp [x]; linarith⟩
        exact (not_lt_of_ge (h hx).2) ((le_max_right _ _).trans_lt hax)
      have ht : (i + 1 : ℤ) ≤ b := Int.le_floor.2 (by
        push_cast
        exact (div_le_iff₀ hd).1 h₂)
      exact ⟨h₁, by omega⟩
    · rintro ⟨h₁, h₂⟩ x ⟨hx₁, hx₂⟩
      have hb' : (i + 1 : ℤ) ≤ b := by omega
      have ht := Int.le_floor.1 hb'
      push_cast at ht
      exact ⟨(div_nonneg (by exact_mod_cast h₁) hd.le).trans hx₁,
        hx₂.le.trans ((div_le_iff₀ hd).2 ht)⟩
  change ({i : ℤ | (C i ∩ J).Nonempty}.ncard : ℤ) -
      ({i : ℤ | C i ⊆ J}.ncard : ℤ) = 1
  rw [hmeet, hsubset, ← Finset.coe_Icc, ← Finset.coe_Ico,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Int.card_Icc_of_le (a := 0) (b := b) (by omega),
    Int.card_Ico_of_le 0 b hb]
  omega
