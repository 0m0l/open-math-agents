import OMAReductions.R_wp_1_3_2_3_conjecture_R3
import Mathlib

/-!
# The 1/3-2/3 conjecture on at most four elements

A partial order on `Fin n` is recorded by the Boolean matrix of its relation `≤`.
For `n = 2, 3, 4` every reflexive, antisymmetric, transitive, non-total Boolean matrix
is checked by the kernel: some pair of distinct points `i, j` has
`e ≤ 3 b ≤ 2 e` with `e > 0`, where `e` counts the permutations of `Fin n` that are
linear extensions and `b` counts those that put `i` before `j`.
For `n ≤ 1` every order is total. The general order is then read off its matrix.
-/

namespace OMA.FairPairSmall

open Finset

/-- Permutations of `Fin n` that order every strict relation of the matrix `r`. -/
def ext (n : ℕ) (r : Fin n → Fin n → Bool) : Finset (Fin n ≃ Fin n) :=
  univ.filter (fun σ => ∀ a b, r a b = true ∧ r b a = false → σ a < σ b)

/-- A fair pair exists for the order with matrix `r`, provided it is a non-total order. -/
abbrev Good (n : ℕ) (r : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, r i j = true → r j i = true → i = j) →
  (∀ i j k, r i j = true → r j k = true → r i k = true) →
  (¬ ∀ i j, r i j = true ∨ r j i = true) →
  ∃ i j, i ≠ j ∧ 0 < (ext n r).card ∧
    (ext n r).card ≤ 3 * ((ext n r).filter (fun σ => σ i < σ j)).card ∧
    3 * ((ext n r).filter (fun σ => σ i < σ j)).card ≤ 2 * (ext n r).card

def mk2 (b01 b10 : Bool) : Fin 2 → Fin 2 → Bool :=
  ![![true, b01], ![b10, true]]

def mk3 (b01 b02 b10 b12 b20 b21 : Bool) : Fin 3 → Fin 3 → Bool :=
  ![![true, b01, b02], ![b10, true, b12], ![b20, b21, true]]

def mk4 (b01 b02 b03 b10 b12 b13 b20 b21 b23 b30 b31 b32 : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![true, b01, b02, b03], ![b10, true, b12, b13], ![b20, b21, true, b23],
    ![b30, b31, b32, true]]

theorem core2 : ∀ b01 b10 : Bool, Good 2 (mk2 b01 b10) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem core3 : ∀ b01 b02 b10 b12 b20 b21 : Bool, Good 3 (mk3 b01 b02 b10 b12 b20 b21) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem core4 : ∀ b01 b02 b03 b10 b12 b13 b20 b21 b23 b30 b31 b32 : Bool,
    Good 4 (mk4 b01 b02 b03 b10 b12 b13 b20 b21 b23 b30 b31 b32) := by
  decide +kernel

theorem good_small (n : ℕ) (hn : n ≤ 4) (r : Fin n → Fin n → Bool)
    (hr : ∀ i, r i i = true) : Good n r := by
  interval_cases n
  · intro _ _ h
    exact absurd (fun i => i.elim0) h
  · intro _ _ h
    exfalso
    apply h
    intro i j
    left
    rw [Subsingleton.elim i j]
    exact hr j
  · have e : r = mk2 (r 0 1) (r 1 0) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [mk2, hr]
    rw [e]
    exact core2 _ _
  · have e : r = mk3 (r 0 1) (r 0 2) (r 1 0) (r 1 2) (r 2 0) (r 2 1) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [mk3, hr]
    rw [e]
    exact core3 _ _ _ _ _ _
  · have e : r = mk4 (r 0 1) (r 0 2) (r 0 3) (r 1 0) (r 1 2) (r 1 3) (r 2 0) (r 2 1) (r 2 3)
        (r 3 0) (r 3 1) (r 3 2) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [mk4, hr]
    rw [e]
    exact core4 _ _ _ _ _ _ _ _ _ _ _ _

end OMA.FairPairSmall

open OMA.FairPairSmall in
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R3.H1 := by
  intro n hn po hnt
  classical
  let r : Fin n → Fin n → Bool := fun i j => decide (@LE.le (Fin n) po.toLE i j)
  have hle : ∀ i j, r i j = true ↔ @LE.le (Fin n) po.toLE i j := fun i j => by simp [r]
  have hrefl : ∀ i, r i i = true := fun i => (hle i i).2 (@le_refl _ po.toPreorder i)
  obtain ⟨i, j, hij, hpos, h1, h2⟩ := good_small n hn r hrefl
    (fun i j h h' => @le_antisymm _ po i j ((hle i j).1 h) ((hle j i).1 h'))
    (fun i j k h h' => (hle i k).2 (@le_trans _ po.toPreorder i j k ((hle i j).1 h) ((hle j k).1 h')))
    (fun hall => hnt fun i j => (hall i j).imp (hle i j).1 (hle j i).1)
  refine ⟨i, j, hij, ?_⟩
  have hext : (Finset.univ.filter (fun rank : Fin n ≃ Fin n =>
      ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)) = ext n r := by
    unfold ext
    apply Finset.filter_congr
    intro σ _
    constructor
    · rintro h a b ⟨hab, hba⟩
      apply h
      rw [@lt_iff_le_not_ge _ po.toPreorder]
      refine ⟨(hle a b).1 hab, fun h' => ?_⟩
      have := (hle b a).2 h'
      rw [hba] at this
      exact Bool.false_ne_true this
    · intro h a b hlt
      rw [@lt_iff_le_not_ge _ po.toPreorder] at hlt
      apply h
      refine ⟨(hle a b).2 hlt.1, ?_⟩
      cases hb : r b a
      · rfl
      · exact absurd ((hle b a).1 hb) hlt.2
  simp only
  rw [hext]
  have hposq : (0 : ℚ) < ((ext n r).card : ℚ) := by exact_mod_cast hpos
  have h1q : ((ext n r).card : ℚ) ≤ 3 * (((ext n r).filter (fun σ => σ i < σ j)).card : ℚ) := by
    exact_mod_cast h1
  have h2q : 3 * (((ext n r).filter (fun σ => σ i < σ j)).card : ℚ) ≤ 2 * ((ext n r).card : ℚ) := by
    exact_mod_cast h2
  constructor
  · rw [le_div_iff₀ hposq]
    convert (by linarith : (1 : ℚ) / 3 * ((ext n r).card : ℚ) ≤
      (((ext n r).filter (fun σ => σ i < σ j)).card : ℚ)) using 4
  · rw [div_le_iff₀ hposq]
    convert (by linarith : (((ext n r).filter (fun σ => σ i < σ j)).card : ℚ) ≤
      2 / 3 * ((ext n r).card : ℚ)) using 4
