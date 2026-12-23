import OMAStatements.S_mo_327547
import Mathlib

namespace OMA.MO327547

open OMA.S_mo_327547

open OMA.S_mo_327547

theorem main' : 
    (∀ A B : Int,
      1728 * weierDelta A B = weierC4 A ^ 3 - weierC6 B ^ 2 ∧
      ((weierC4 A = 0 ∧ weierC6 B = 0) ↔ (A = 0 ∧ B = 0)) ∧
      ((weierC4 A = 0 ∧ weierDelta A B = 0) ↔ (A = 0 ∧ B = 0))) ∧
    (∀ (m : Nat) (x : Int),
      gaSeries m x = (m : Int) * x ∧
      1 + gmSeries m x = (1 + x) ^ m) ∧
    (∀ p : Nat, 2 ≤ p →
      HasFiniteHeightAt p (gmPSeriesCoeff p) ∧
      ¬ HasFiniteHeightAt p (gaPSeriesCoeff p))
    := by
  have hb0 : ∀ n k : ℕ, n < k → OMA.S_mo_327547.binom n k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ j => simp [OMA.S_mo_327547.binom]
    | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ j =>
        simp only [OMA.S_mo_327547.binom]
        rw [ih j (by omega), ih (j + 1) (by omega)]
  have hb1 : ∀ n : ℕ, OMA.S_mo_327547.binom n n = 1 := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_327547.binom]
    | succ n ih =>
      simp only [OMA.S_mo_327547.binom]
      rw [ih, hb0 n (n + 1) (by omega)]
  refine ⟨fun A B => ⟨?_, ?_, ?_⟩, fun m x => ?_, fun p hp => ⟨?_, ?_⟩⟩
  · simp only [OMA.S_mo_327547.weierDelta, OMA.S_mo_327547.weierC4, OMA.S_mo_327547.weierC6]
    ring
  · simp only [OMA.S_mo_327547.weierC4, OMA.S_mo_327547.weierC6]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> omega
    · rintro ⟨rfl, rfl⟩
      constructor <;> norm_num
  · simp only [OMA.S_mo_327547.weierC4, OMA.S_mo_327547.weierDelta]
    constructor
    · rintro ⟨h1, h2⟩
      have hA : A = 0 := by omega
      subst hA
      have hB : B = 0 := by simpa using h2
      exact ⟨rfl, hB⟩
    · rintro ⟨rfl, rfl⟩
      constructor <;> norm_num
  · induction m with
    | zero => simp [OMA.S_mo_327547.gaSeries, OMA.S_mo_327547.gmSeries]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · simp only [OMA.S_mo_327547.gaSeries, h1]
        push_cast
        ring
      · have h3 : 1 + OMA.S_mo_327547.gmSeries (k + 1) x
            = (1 + OMA.S_mo_327547.gmSeries k x) * (1 + x) := by
          simp only [OMA.S_mo_327547.gmSeries]
          ring
        rw [h3, h2, pow_succ]
  · unfold OMA.S_mo_327547.HasFiniteHeightAt
    refine ⟨1, le_refl 1, ?_⟩
    have hp0 : p ≠ 0 := by omega
    simp only [OMA.S_mo_327547.gmPSeriesCoeff, pow_one, if_neg hp0, hb1 p]
    intro h
    have h4 : p ∣ 1 := by exact_mod_cast h
    have h5 := Nat.le_of_dvd Nat.one_pos h4
    omega
  · rintro ⟨k, -, h⟩
    apply h
    unfold OMA.S_mo_327547.gaPSeriesCoeff
    split_ifs
    · exact dvd_refl _
    · exact dvd_zero _

end OMA.MO327547

theorem OMA.solution : type_of% @OMA.S_mo_327547.main := by
  exact OMA.MO327547.main'
