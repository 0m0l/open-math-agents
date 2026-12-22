import OMAStatements.S_mse_3040258
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mse_3040258_R2

open Filter Topology

/-- Any sequence converging pointwise to the indicator of the negative diagonal
union a set in the positive quadrant has unbounded rank, as witnessed by
nonzero determinants of arbitrarily large finite submatrices. -/
def H1 : Prop :=
  ∀ (A : Set (ℝ × ℝ)), A ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) →
    ∀ (S : ℕ → ℝ → ℝ → ℝ),
      (∀ x y : ℝ, Tendsto (fun N => S N x y) atTop
        (nhds (Set.indicator (A ∪ {p | p.1 = p.2 ∧ p.1 < 0})
          (fun _ => (1 : ℝ)) (x, y)))) →
      ∀ k : ℕ, ∃ (N : ℕ) (a b : Fin (k + 1) → ℝ),
        (Matrix.of fun i j => S N (a i) (b j)).det ≠ 0

theorem bounded_rank_obstruction : H1 := by
  intro A hA S hS k
  classical
  let a : Fin (k + 1) → ℝ := fun i => -((i.val : ℝ) + 1)
  have ha (i : Fin (k + 1)) : a i < 0 := by
    dsimp [a]
    exact neg_neg_of_pos (by positivity)
  have hinj : Function.Injective a := by
    intro i j hij
    apply Fin.ext
    have hcast : (i.val : ℝ) = (j.val : ℝ) := by
      dsimp [a] at hij
      linarith
    exact_mod_cast hcast
  have hval (i j : Fin (k + 1)) :
      Set.indicator (A ∪ {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 < 0})
        (fun _ => (1 : ℝ)) (a i, a j) = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i j := by
    by_cases hij : i = j
    · subst j
      have hmem : (a i, a i) ∈ A ∪ {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 < 0} :=
        Or.inr ⟨rfl, ha i⟩
      rw [Set.indicator_of_mem hmem]
      simp
    · have hout : (a i, a j) ∉ A ∪ {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 < 0} := by
        rintro (hmem | hdiag)
        · exact (not_lt_of_ge (ha i).le) (hA hmem).1
        · exact hij (hinj hdiag.1)
      rw [Set.indicator_of_notMem hout, Matrix.one_apply_ne hij]
  let M : ℕ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun N => Matrix.of fun i j => S N (a i) (a j)
  have hM : Tendsto M atTop (nhds 1) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    rw [← hval i j]
    exact hS (a i) (a j)
  have hcont : Continuous (fun m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => m.det) :=
    continuous_id.matrix_det
  have hd : Tendsto (fun N => (M N).det) atTop (nhds (1 : ℝ)) := by
    simpa only [Function.comp_def, Matrix.det_one] using (hcont.tendsto 1).comp hM
  by_contra! hz
  have hz' (N : ℕ) : (M N).det = 0 := hz N a a
  have hd0 : Tendsto (fun N => (M N).det) atTop (nhds (0 : ℝ)) := by
    simpa only [hz'] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  exact one_ne_zero (tendsto_nhds_unique hd hd0)

/-- Open remainder: choose the positive-quadrant set so that a series with
unbounded ranks of its partial sums cannot converge to the indicator. -/
def H2 : Prop :=
  ∃ (A : Set (ℝ × ℝ)), A ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    ∀ (g h : ℕ → ℝ → ℝ),
      (∀ k : ℕ, ∃ (N : ℕ) (a b : Fin (k + 1) → ℝ),
        (Matrix.of fun i j => ∑ n ∈ Finset.range N, g n (a i) * h n (b j)).det ≠ 0) →
      ¬ ∀ x y : ℝ,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n x * h n y) atTop
          (nhds (Set.indicator (A ∪ {p | p.1 = p.2 ∧ p.1 < 0})
            (fun _ => (1 : ℝ)) (x, y)))

/-- A purported series would have unbounded ranks by the fixed negative
diagonal, and the choice of the positive-quadrant set excludes that case. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_3040258.main := by
  intro h₁ h₂
  obtain ⟨A, hA, hno⟩ := h₂
  refine ⟨fun x y => Set.indicator (A ∪ {p | p.1 = p.2 ∧ p.1 < 0})
    (fun _ => (1 : ℝ)) (x, y), ?_⟩
  rintro ⟨g, h, hlim⟩
  exact hno g h (h₁ A hA (fun N x y => ∑ n ∈ Finset.range N, g n x * h n y) hlim) hlim

end OMA.R_mse_3040258_R2
