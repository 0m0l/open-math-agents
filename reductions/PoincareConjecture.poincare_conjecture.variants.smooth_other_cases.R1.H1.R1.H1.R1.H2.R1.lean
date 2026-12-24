import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1.H2`

Proves unconditionally that `4 ∣ |bP_{4k}|` for `k ≥ 2`, evaluates `|bP_8| = 28`, and proves exact
orientation-reversal orbit separation in `ZMod |bP_{4k}|` on `Fin (|bP_{4k}| / 2 + 1)`, reducing
unoriented smooth-structure realization on arbitrary topological `(4k - 1)`-spheres to oriented
cyclic `bP_{4k}` realization split into Milnor's 7-sphere case (`k = 2`) and `k ≥ 3`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1_H2_R1

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

/-- For every `k ≥ 2`, `4` divides the Kervaire-Milnor order `|bP_{4k}|`, hence it is even. -/
private theorem four_dvd_bPOrder (k : ℕ) (hk : 2 ≤ k) :
    4 ∣ 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
      (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs := by
  have hpow : 4 ∣ 2 ^ (2 * k - 2) := by
    have hge : 2 ≤ 2 * k - 2 := by omega
    exact Nat.pow_dvd_pow 2 hge
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _

/-- Exact evaluation `|bP_8| = 28` (Milnor's 28 oriented smooth 7-spheres). -/
private theorem bPOrder_two :
    2 ^ (2 * 2 - 2) * (2 ^ (2 * 2 - 1) - 1) *
      (|4 * bernoulli (2 * 2) / ((2 : ℕ) : ℚ)|).num.natAbs = 28 := by
  have hb4 : bernoulli 4 = -1 / 30 := by
    norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli']
  change 2 ^ (2 * 2 - 2) * (2 ^ (2 * 2 - 1) - 1) *
      (|4 * bernoulli 4 / (2 : ℚ)|).num.natAbs = 28
  rw [hb4]
  norm_num

/-- Orientation-reversal orbit injection: for any even `M`, distinct indices in
`Fin (M / 2 + 1)` have distinct images modulo `±1` in `ZMod M`. -/
private theorem zmod_orbit_sep (M : ℕ) (heven : 2 ∣ M) (i j : Fin (M / 2 + 1)) (hij : i ≠ j) :
    (i.val : ZMod M) ≠ (j.val : ZMod M) ∧ (i.val : ZMod M) ≠ -(j.val : ZMod M) := by
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have hi := i.isLt
    have hj := j.isLt
    have : i.val = j.val := by omega
    exact hij (Fin.ext this)
  have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hiM : i.val < M := by omega
  have hjM : j.val < M := by omega
  have hsum_pos : 0 < i.val + j.val := by omega
  have hsum_lt : i.val + j.val < M := by
    obtain ⟨m, rfl⟩ := heven
    omega
  constructor
  · intro heq
    rw [ZMod.natCast_eq_natCast_iff'] at heq
    rw [Nat.mod_eq_of_lt hiM, Nat.mod_eq_of_lt hjM] at heq
    exact hne_val heq
  · intro heq
    have hzero : ((i.val + j.val : ℕ) : ZMod M) = 0 := by
      push_cast
      rw [heq]
      ring
    rw [ZMod.natCast_eq_zero_iff] at hzero
    exact absurd (Nat.le_of_dvd hsum_pos hzero) (by omega)

private theorem unoriented_of_oriented (k : ℕ) (hk : 2 ≤ k)
    (h : let M := 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
          (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k - 1 + 1))) 1
      ∃ (c : ZMod M → ChartedSpace (EuclideanSpace ℝ (Fin (4 * k - 1))) S)
        (_ : ∀ a : ZMod M, letI := c a; IsManifold (𝓡 (4 * k - 1)) ∞ S),
        ∀ a b : ZMod M, a ≠ b → a ≠ -b →
          IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (4 * k - 1)) (𝓡 (4 * k - 1))
            S _ (c a) S _ (c b) ∞)) :
    let N := 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
      (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs / 2 + 1
    ∃ (M : Fin N → Type) (_ : ∀ i, TopologicalSpace (M i))
      (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (4 * k - 1))) (M i))
      (_ : ∀ i, IsManifold (𝓡 (4 * k - 1)) ∞ (M i))
      (_ : ∀ i, M i ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k - 1 + 1))) 1),
      ∀ i j : Fin N, i ≠ j →
        IsEmpty (M i ≃ₘ⟮𝓡 (4 * k - 1), 𝓡 (4 * k - 1)⟯ M j) := by
  dsimp only at h ⊢
  obtain ⟨c, s, hnd⟩ := h
  have heven : 2 ∣ 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
      (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs :=
    dvd_trans (by decide : 2 ∣ 4) (four_dvd_bPOrder k hk)
  refine ⟨fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k - 1 + 1))) 1,
    fun _ => inferInstance,
    fun i => c (i.val : ZMod _), fun i => s (i.val : ZMod _),
    fun _ => Homeomorph.refl _, ?_⟩
  intro i j hij
  obtain ⟨hne, hneg⟩ := zmod_orbit_sep _ heven i j hij
  exact hnd (i.val : ZMod _) (j.val : ZMod _) hne hneg

/-- Milnor's 7-sphere realization (`k = 2`, `|bP_8| = 28`, yielding 15 unoriented 7-spheres). -/
def H1 : Prop :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1
  ∃ (c : ZMod 28 → ChartedSpace (EuclideanSpace ℝ (Fin 7)) S)
    (_ : ∀ a : ZMod 28, letI := c a; IsManifold (𝓡 7) ∞ S),
    ∀ a b : ZMod 28, a ≠ b → a ≠ -b →
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 7) (𝓡 7) S _ (c a) S _ (c b) ∞)

/-- Higher-dimensional Kervaire-Milnor oriented `bP_{4k}` realization (`k ≥ 3`). -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let M := 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
      (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k - 1 + 1))) 1
    ∃ (c : ZMod M → ChartedSpace (EuclideanSpace ℝ (Fin (4 * k - 1))) S)
      (_ : ∀ a : ZMod M, letI := c a; IsManifold (𝓡 (4 * k - 1)) ∞ S),
      ∀ a b : ZMod M, a ≠ b → a ≠ -b →
        IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (4 * k - 1)) (𝓡 (4 * k - 1))
          S _ (c a) S _ (c b) ∞)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · subst hk2
    apply unoriented_of_oriented 2 (by omega)
    dsimp only
    rw [bPOrder_two]
    exact h1
  · exact unoriented_of_oriented k hk (h2 k (by omega))

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1_H2_R1
