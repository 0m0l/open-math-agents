import OMAReductions.R_wpc_smale_6_central_configurations_R2

-- Credit: @Oceanswave

/-!
# Mass Normalization & Non-Degenerate Ordered-Edge Reduction for Smale's 6th Problem

`wpc-smale-6-central-configurations.R2.H1` asks that for every `n : ℕ`, positive masses
`m : Fin n → ℝ`, distinct reference bodies `x ≠ y`, and pair `(i, j)`, if the set of normalized
edge-length ratios `{‖q i - q j‖ / ‖q x - q y‖ | IsCentralConfiguration m q}` is infinite,
then it contains a nonempty open interval `(l, r)`.

This reduction normalizes total mass, removes degenerate edge pairs, and canonicalizes edge
orientation:
1. **Mass-scaling invariance**: scaling all masses by `c = (∑ k, m k)⁻¹ > 0` leaves the centre
   of mass and the set of central configurations unchanged, normalizing to `∑ k, m k = 1`.
2. **Degenerate-pair & small-`n` discharge**: whenever `i = j` or `{i, j} = {x, y}`, the ratio
   takes at most one value (`0` or `1`), so the ratio set is finite; this forces `3 ≤ n` and
   `{i, j} ≠ {x, y}`.
3. **Orientation symmetry**: swapping `(x, y)` or `(i, j)` preserves `‖q x - q y‖` and
   `‖q i - q j‖`, normalizing to `x < y`, `i < j`, and `(i, j) ≠ (x, y)`.

* `H1`: Mass-scaling invariance of `IsCentralConfiguration` and finiteness of the ratio set
  for degenerate pairs (`i = j` or `{i, j} = {x, y}`).
* `H2`: Interval-projection property restricted to `3 ≤ n`, unit total mass `∑ k, m k = 1`,
  and distinct ordered edges `x < y`, `i < j`, `i ≠ x ∨ j ≠ y`.
-/

namespace OMA.R_wpc_smale_6_central_configurations_R2_H1_R1

/-- Positive mass-scaling invariance of central configurations and finiteness of the normalized
edge-ratio set for degenerate index pairs (`i = j` or `{i, j} = {x, y}`). -/
def H1 : Prop :=
  (∀ (n : ℕ) (m : Fin n → ℝ) (c : ℝ) (q : Fin n → ℂ), 0 < c →
    (OMA.S_wpc_smale_6_central_configurations.IsCentralConfiguration (fun k => c * m k) q ↔
      OMA.S_wpc_smale_6_central_configurations.IsCentralConfiguration m q)) ∧
  (∀ (n : ℕ) (m : Fin n → ℝ) (x y i j : Fin n),
    x ≠ y → (i = j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)) →
    ({t : ℝ | ∃ q : Fin n → ℂ,
      OMA.S_wpc_smale_6_central_configurations.IsCentralConfiguration m q ∧
      ‖q i - q j‖ / ‖q x - q y‖ = t}).Finite)

/-- Interval-projection property for `3 ≤ n`, positive masses normalized to `∑ k, m k = 1`,
and distinct ordered edges `x < y`, `i < j`, `i ≠ x ∨ j ≠ y`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (m : Fin n → ℝ), (∀ k : Fin n, 0 < m k) → (∑ k : Fin n, m k = 1) →
    ∀ (x y i j : Fin n), x < y → i < j → (i ≠ x ∨ j ≠ y) →
      let S : Set ℝ := {t : ℝ | ∃ q : Fin n → ℂ,
        OMA.S_wpc_smale_6_central_configurations.IsCentralConfiguration m q ∧
        ‖q i - q j‖ / ‖q x - q y‖ = t}
      S.Infinite → ∃ l r : ℝ, l < r ∧ Set.Ioo l r ⊆ S

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R2.H1 := by
  intro ⟨hscale, hfin⟩ h2
  dsimp only [OMA.R_wpc_smale_6_central_configurations_R2.H1]
  intro n m hm x y hxy i j hinf
  have hndeg : ¬ (i = j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)) :=
    fun h => hinf (hfin n m x y i j hxy h)
  have hij : i ≠ j := fun h => hndeg (Or.inl h)
  have hne1 : ¬ (i = x ∧ j = y) := fun h => hndeg (Or.inr (Or.inl h))
  have hne2 : ¬ (i = y ∧ j = x) := fun h => hndeg (Or.inr (Or.inr h))
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hx := x.isLt
    have hy := y.isLt
    have hi := i.isLt
    have hj := j.isLt
    have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h1v : ¬ (i.val = x.val ∧ j.val = y.val) :=
      fun ⟨h1, h2⟩ => hne1 ⟨Fin.ext h1, Fin.ext h2⟩
    have h2v : ¬ (i.val = y.val ∧ j.val = x.val) :=
      fun ⟨h1, h2⟩ => hne2 ⟨Fin.ext h1, Fin.ext h2⟩
    omega
  let x' : Fin n := min x y
  let y' : Fin n := max x y
  let i' : Fin n := min i j
  let j' : Fin n := max i j
  have hx'y' : x' < y' := by
    dsimp only [x', y']
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have hi'j' : i' < j' := by
    dsimp only [i', j']
    rcases lt_or_gt_of_ne hij with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have hneq : i' ≠ x' ∨ j' ≠ y' := by
    by_contra h
    have hix : i' = x' := by
      by_contra h1
      exact h (Or.inl h1)
    have hjy : j' = y' := by
      by_contra h2
      exact h (Or.inr h2)
    dsimp only [x', y', i', j'] at hix hjy
    rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt <;>
      rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · rw [min_eq_left hxy_lt.le, min_eq_left hij_lt.le] at hix
      rw [max_eq_right hxy_lt.le, max_eq_right hij_lt.le] at hjy
      exact hne1 ⟨hix, hjy⟩
    · rw [min_eq_left hxy_lt.le, min_eq_right hji_lt.le] at hix
      rw [max_eq_right hxy_lt.le, max_eq_left hji_lt.le] at hjy
      exact hne2 ⟨hjy, hix⟩
    · rw [min_eq_right hyx_lt.le, min_eq_left hij_lt.le] at hix
      rw [max_eq_left hyx_lt.le, max_eq_right hij_lt.le] at hjy
      exact hne2 ⟨hix, hjy⟩
    · rw [min_eq_right hyx_lt.le, min_eq_right hji_lt.le] at hix
      rw [max_eq_left hyx_lt.le, max_eq_left hji_lt.le] at hjy
      exact hne1 ⟨hjy, hix⟩
  have hnorm_xy : ∀ q : Fin n → ℂ, ‖q x' - q y'‖ = ‖q x - q y‖ := by
    intro q
    dsimp only [x', y']
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
    · rw [min_eq_right h.le, max_eq_left h.le, norm_sub_rev]
  have hnorm_ij : ∀ q : Fin n → ℂ, ‖q i' - q j'‖ = ‖q i - q j‖ := by
    intro q
    dsimp only [i', j']
    rcases lt_or_gt_of_ne hij with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
    · rw [min_eq_right h.le, max_eq_left h.le, norm_sub_rev]
  let M : ℝ := ∑ k : Fin n, m k
  have hM : 0 < M := Finset.sum_pos (fun k _ => hm k) ⟨x, Finset.mem_univ x⟩
  let m' : Fin n → ℝ := fun k => M⁻¹ * m k
  have hm'pos : ∀ k : Fin n, 0 < m' k := fun k => mul_pos (inv_pos.mpr hM) (hm k)
  have hm'sum : ∑ k : Fin n, m' k = 1 := by
    dsimp only [m']
    rw [← Finset.mul_sum, inv_mul_cancel₀ hM.ne']
  have hSet_eq :
      ({t : ℝ | ∃ q : Fin n → ℂ,
        OMA.S_wpc_smale_6_central_configurations.IsCentralConfiguration m' q ∧
        ‖q i' - q j'‖ / ‖q x' - q y'‖ = t}) =
      ({t : ℝ | ∃ q : Fin n → ℂ,
        OMA.S_wpc_smale_6_central_configurations.IsCentralConfiguration m q ∧
        ‖q i - q j‖ / ‖q x - q y‖ = t}) := by
    ext t
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun q => ?_
    rw [hscale n m M⁻¹ q (inv_pos.mpr hM), hnorm_ij q, hnorm_xy q]
  rw [← hSet_eq] at hinf ⊢
  exact h2 n hn3 m' hm'pos hm'sum x' y' i' j' hx'y' hi'j' hneq hinf

end OMA.R_wpc_smale_6_central_configurations_R2_H1_R1
