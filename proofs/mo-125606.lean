import OMAStatements.S_mo_125606
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_125606.rec_aux (n : ℕ) (a b : Fin (n+1) → ℕ) (ha : StrictMono a) :
    OMA.S_mo_125606.binomSchur a b = (OMA.S_mo_125606.V (a ∘ Fin.succ) / OMA.S_mo_125606.V a) *
      ∑ j : Fin (n+1), (-1 : ℚ)^j.val * ((a 0).choose (b j) : ℚ) *
        OMA.S_mo_125606.binomSchur (a ∘ Fin.succ) (b ∘ j.succAbove) := by
  have hV : OMA.S_mo_125606.V (a ∘ Fin.succ) ≠ 0 := by
    unfold OMA.S_mo_125606.V
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro x y h
    exact (ha.comp (Fin.strictMono_succ)).injective (Nat.cast_injective (R := ℚ) h)
  unfold OMA.S_mo_125606.binomSchur
  rw [Matrix.det_succ_row_zero, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (OMA.S_mo_125606.B a b).submatrix Fin.succ j.succAbove =
      OMA.S_mo_125606.B (a ∘ Fin.succ) (b ∘ j.succAbove) := by
    ext r s; rfl
  rw [this]
  simp only [OMA.S_mo_125606.B, Matrix.of_apply]
  field_simp

theorem OMA.S_mo_125606.zero_aux : ∀ (n : ℕ) (a b : Fin n → ℕ), StrictMono a → StrictMono b →
    (∃ i, a i < b i) → OMA.S_mo_125606.binomSchur a b = 0 := by
  intro n
  induction n with
  | zero => intro a b _ _ h; obtain ⟨i, -⟩ := h; exact i.elim0
  | succ n ih =>
    intro a b ha hb ⟨i, hi⟩
    rw [OMA.S_mo_125606.rec_aux n a b ha]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    cases i using Fin.cases with
    | zero =>
      have : (a 0).choose (b j) = 0 :=
        Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hi (hb.monotone (Fin.zero_le j)))
      simp [this]
    | succ k =>
      by_cases hjk : j ≤ k.castSucc
      · rw [ih _ _ (ha.comp Fin.strictMono_succ) (hb.comp (Fin.strictMono_succAbove j))
          ⟨k, ?_⟩, mul_zero]
        simp only [Function.comp_apply]
        rw [Fin.succAbove_of_le_castSucc _ _ hjk]
        exact hi
      · push Not at hjk
        have h1 : a 0 < b j := by
          calc a 0 ≤ a k.succ := ha.monotone (Fin.zero_le _)
            _ < b k.succ := hi
            _ ≤ b j := hb.monotone (Fin.castSucc_lt_iff_succ_le.mp hjk)
        simp [Nat.choose_eq_zero_of_lt h1]

theorem OMA.solution : type_of% @OMA.S_mo_125606.main := by
  refine ⟨fun n a b ha hb => ⟨OMA.S_mo_125606.zero_aux n a b ha hb, ?_⟩,
    fun n a b ha _ => OMA.S_mo_125606.rec_aux n a b ha⟩
  unfold OMA.S_mo_125606.binomSchur OMA.S_mo_125606.shifted OMA.S_mo_125606.B
  have : (Matrix.of fun i j => ((a i).choose (b j) : ℚ)) =
      Matrix.of fun i j => (((b j).factorial : ℚ))⁻¹ * ((a i).descFactorial (b j) : ℚ) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  have h2 := Matrix.det_mul_row (fun j => ((b j).factorial : ℚ)⁻¹)
    (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ))
  simp only [Matrix.of_apply] at h2
  rw [this, h2, Finset.prod_inv_distrib]
  ring
