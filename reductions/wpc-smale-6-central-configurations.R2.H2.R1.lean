import OMAReductions.R_wpc_smale_6_central_configurations_R2

-- Reduction wpc-smale-6-central-configurations.R2.H2.R1 of step wpc-smale-6-central-configurations.R2.H2

/-!
# Complex-Affine Gauge Fixing and Non-Degeneracy Reduction for Albouy–Chenciner Equations

Reduces `wpc-smale-6-central-configurations.R2.H2` (excluding an edge ratio `d i j ∈ (l, r)` in
every open interval for planar solutions of the homogeneous Albouy–Chenciner distance equations)
to gauge-fixed configurations `q x = 0, q y = 1` on positive intervals `0 < l < r` with `3 ≤ n`
and non-degenerate edge pairs `i ≠ j`, `{i, j} ≠ {x, y}`:

* `H1`:
  1. Complex-affine gauge fixing `q u = (p u - p x) / (p y - p x)` maps any injective planar
     solution `p` of the normalized Albouy–Chenciner equations to an injective configuration `q`
     with `q x = 0`, `q y = 1`, `‖q u - q v‖ = ‖p u - p v‖ / ‖p x - p y‖`, clearing all divisions
     by `‖p x - p y‖` and the factor `d x y ^ 2 = 1`.
  2. Degenerate regimes (`r ≤ 0`, `i = j`, or `{i, j} = {x, y}`) are ruled out unconditionally by
     picking `t ∈ (l, r)` avoiding `0` or `1` (or taking negative `t`).
* `H2`: gauge-fixed Albouy–Chenciner exclusion on positive intervals `0 < l < r` for `3 ≤ n` and
  non-degenerate target edges `i ≠ j`, `{i, j} ≠ {x, y}`.
-/

namespace OMA.R_wpc_smale_6_central_configurations_R2_H2_R1

/-- Complex-affine gauge fixing (`q x = 0, q y = 1`) for the planar Albouy–Chenciner equations
and unconditional elimination of degenerate intervals (`r ≤ 0`) and edges (`i = j` or
`{i, j} = {x, y}`). -/
def H1 : Prop :=
  (∀ (n : ℕ) (m : Fin n → ℝ) (x y : Fin n), x ≠ y →
    ∀ (p : Fin n → ℂ), Function.Injective p →
    let d := fun u v => ‖p u - p v‖ / ‖p x - p y‖
    let U := fun u v => ∑ k ∈ Finset.univ.erase u,
      m k / d k u ^ 3 * (d k v ^ 2 - d k u ^ 2 - d u v ^ 2)
    (∀ u v, (U u v + U v u) * d x y ^ 2 = (U x y + U y x) * d u v ^ 2) →
    ∃ q : Fin n → ℂ, Function.Injective q ∧ q x = 0 ∧ q y = 1 ∧
      (∀ u v, ‖q u - q v‖ = d u v) ∧
      let V := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
      ∀ u v, V u v + V v u = (V x y + V y x) * ‖q u - q v‖ ^ 2) ∧
  (∀ (n : ℕ) (x y i j : Fin n) (l r : ℝ), x ≠ y → l < r →
    (r ≤ 0 ∨ i = j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)) →
    ∃ t ∈ Set.Ioo l r, ∀ p : Fin n → ℂ, Function.Injective p →
      ‖p i - p j‖ / ‖p x - p y‖ ≠ t)

/-- Gauge-fixed Albouy–Chenciner exclusion for `n ≥ 3` on positive intervals `0 < l < r` and
non-degenerate target edges (`i ≠ j`, `{i, j} ≠ {x, y}`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ x y : Fin n, x ≠ y → ∀ i j : Fin n, i ≠ j →
      ¬ (i = x ∧ j = y) → ¬ (i = y ∧ j = x) →
      ∀ l r : ℝ, 0 < l → l < r →
        ∃ t ∈ Set.Ioo l r, ∀ q : Fin n → ℂ, Function.Injective q → q x = 0 → q y = 1 →
          let V := fun u v => ∑ k ∈ Finset.univ.erase u,
            m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
          ‖q i - q j‖ = t → ¬ ∀ u v, V u v + V v u = (V x y + V y x) * ‖q u - q v‖ ^ 2

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R2.H2 := by
  intro hgauge hexcl n m hm x y hxy i j l r hlr
  by_cases hdeg : r ≤ 0 ∨ i = j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  · obtain ⟨t, ht, hne⟩ := hgauge.2 n x y i j l r hxy hlr hdeg
    exact ⟨t, ht, fun p hp hdij _ => hne p hp hdij⟩
  · have hrpos : 0 < r := lt_of_not_ge (fun h => hdeg (Or.inl h))
    have hij : i ≠ j := fun h => hdeg (Or.inr (Or.inl h))
    have hnot1 : ¬ (i = x ∧ j = y) := fun h => hdeg (Or.inr (Or.inr (Or.inl h)))
    have hnot2 : ¬ (i = y ∧ j = x) := fun h => hdeg (Or.inr (Or.inr (Or.inr h)))
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have hn2 : n ≤ 2 := by omega
      have hxlt := x.isLt
      have hylt := y.isLt
      have hilt := i.isLt
      have hjlt := j.isLt
      have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hcases : (i.val = x.val ∧ j.val = y.val) ∨ (i.val = y.val ∧ j.val = x.val) := by omega
      rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact hnot1 ⟨Fin.ext hi, Fin.ext hj⟩
      · exact hnot2 ⟨Fin.ext hi, Fin.ext hj⟩
    let l' : ℝ := max l (r / 2)
    have hl'pos : 0 < l' := lt_of_lt_of_le (half_pos hrpos) (le_max_right l (r / 2))
    have hl'lt : l' < r := max_lt hlr (half_lt_self hrpos)
    obtain ⟨t, ht', hbad⟩ := hexcl n hn3 m hm x y hxy i j hij hnot1 hnot2 l' r hl'pos hl'lt
    refine ⟨t, ⟨lt_of_le_of_lt (le_max_left l (r / 2)) ht'.1, ht'.2⟩, fun p hp hdij hac => ?_⟩
    obtain ⟨q, hqinj, hqx, hqy, hqdist, hqac⟩ := hgauge.1 n m x y hxy p hp hac
    exact hbad q hqinj hqx hqy ((hqdist i j).trans hdij) hqac

end OMA.R_wpc_smale_6_central_configurations_R2_H2_R1
