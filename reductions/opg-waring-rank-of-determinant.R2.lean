import OMAStatements.S_opg_waring_rank_of_determinant

/-!
# Zero-Padding Monotonicity Reduction for the Complex Waring Rank of the `3 × 3` Determinant (`R2`)

Unconditionally proves that `HasPowerSum` is monotone (`HasPowerSum r → HasPowerSum (r + 1)`) by
appending the zero linear form (`linearForm 0 ^ 3 = 0`), whence `HasPowerSum r → HasPowerSum (r + k)`
for every `k : ℕ`. This collapses the entire lower-bound condition `∀ r, HasPowerSum r → 18 ≤ r`
to the single finite-rank obstruction `¬ HasPowerSum 17`:
- `H1`: existence of an `18`-term Waring power-sum representation (`HasPowerSum 18`),
- `H2`: non-existence of a `17`-term Waring power-sum representation (`¬ HasPowerSum 17`).
-/

namespace OMA.R_opg_waring_rank_of_determinant_R2

open OMA.S_opg_waring_rank_of_determinant

private lemma linearForm_zero : linearForm (fun _ : Entry => (0 : ℂ)) = 0 := by
  unfold linearForm
  simp

private lemma hasPowerSum_succ {r : ℕ} (h : HasPowerSum r) : HasPowerSum (r + 1) := by
  rcases h with ⟨coeff, hdet⟩
  let coeff' : Fin (r + 1) → Entry → ℂ := fun k =>
    if hk : k.val < r then coeff ⟨k.val, hk⟩ else fun _ => (0 : ℂ)
  refine ⟨coeff', ?_⟩
  rw [Fin.sum_univ_castSucc, hdet]
  have hcast : (∑ i : Fin r, linearForm (coeff' i.castSucc) ^ 3) =
      ∑ i : Fin r, linearForm (coeff i) ^ 3 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i.castSucc : Fin (r + 1)).val < r := i.isLt
    simp only [coeff', dif_pos hi, Fin.val_castSucc, Fin.eta]
  have hlast : coeff' (Fin.last r) = fun _ => (0 : ℂ) := by
    have hnot : ¬ (Fin.last r).val < r := by simp
    simp only [coeff', dif_neg hnot]
  rw [hcast, hlast, linearForm_zero]
  simp

private lemma hasPowerSum_add {r : ℕ} (h : HasPowerSum r) : ∀ k : ℕ, HasPowerSum (r + k)
  | 0 => h
  | k + 1 => hasPowerSum_succ (hasPowerSum_add h k)

/-- Existence of an `18`-term complex Waring power-sum decomposition of `det_3`. -/
def H1 : Prop :=
  HasPowerSum 18

/-- Non-existence of a `17`-term complex Waring power-sum decomposition of `det_3`. -/
def H2 : Prop :=
  ¬ HasPowerSum 17

theorem main : H1 → H2 → type_of% @OMA.S_opg_waring_rank_of_determinant.main := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  intro r hr
  by_contra hlt
  have hle : r ≤ 17 := by omega
  have h17 : HasPowerSum 17 := by
    have := hasPowerSum_add hr (17 - r)
    rwa [Nat.add_sub_cancel' hle] at this
  exact h2 h17

end OMA.R_opg_waring_rank_of_determinant_R2
