import OMAStatements.S_arxiv_2410_16830
import Mathlib

/-!
Use a single moving window for all temperatures. The central length is
the square root of the kernel size times the typical chain length, with
the kernel restricted to scales between one and the full graph.
-/

namespace OMA.R_arxiv_2410_16830_R2
open Filter MeasureTheory
open scoped Topology Classical

/-- Turn the two power bounds into control of the truncated exponent. -/
def H1 : Prop :=
  let a := fun (n : ℕ) (b : ℝ) =>
    max (1/3:ℝ) (min (1/2) (1 - Real.log (max 1 b) / (2 * Real.log (n:ℝ))))
  ∀ β : ℕ → ℝ,
    let near := fun x : ℝ => ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, x - ε ≤ a n (β n) ∧ a n (β n) ≤ x + ε
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, β n ≤ (n:ℝ) ^ ((1:ℝ) + ε)) →
      near (1/2)) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/3 →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ ((1+γ)-ε) ≤ β n) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, β n ≤ (n:ℝ) ^ ((1+γ)+ε)) →
      near (1/2-γ/2)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ ((4:ℝ)/3-ε) ≤ β n) →
      near (1/3))

/-- Monotonicity and upper bound for the integrated Gibbs weight. -/
def H2 : Prop :=
  let avg := fun (n : ℕ) (b : ℝ) (P : SimpleGraph (Fin n) → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
    ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
      (∑ T ∈ trees.filter P, w ω T) / (∑ T ∈ trees, w ω T)
  ∀ (n : ℕ) (b : ℝ) (P Q : SimpleGraph (Fin n) → Prop),
    (∀ T, P T → Q T) → avg n b P ≤ avg n b Q ∧ avg n b Q ≤ 1

/-- The random graph estimate with a moving center. -/
def H3 : Prop :=
  let avg := fun (n : ℕ) (b : ℝ) (P : SimpleGraph (Fin n) → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
    ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
      (∑ T ∈ trees.filter P, w ω T) / (∑ T ∈ trees, w ω T)
  let a := fun (n : ℕ) (b : ℝ) =>
    max (1/3:ℝ) (min (1/2) (1 - Real.log (max 1 b) / (2 * Real.log (n:ℝ))))
  ∀ β : ℕ → ℝ, (∀ n, 0 ≤ β n) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => avg n (β n) (fun T =>
      (n:ℝ) ^ (a n (β n) - ε) ≤ (T.diam:ℝ) ∧
      (T.diam:ℝ) ≤ (n:ℝ) ^ (a n (β n) + ε))) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2410_16830.main := by
  intro scales mono weights β hb
  let avg := fun (n : ℕ) (b : ℝ) (P : SimpleGraph (Fin n) → Prop) =>
    let trees := (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
    let w := fun (ω : Sym2 (Fin n) → ℝ) (T : SimpleGraph (Fin n)) =>
      Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
    ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
      (∑ T ∈ trees.filter P, w ω T) / (∑ T ∈ trees, w ω T)
  let a := fun (n : ℕ) (b : ℝ) =>
    max (1/3:ℝ) (min (1/2) (1 - Real.log (max 1 b) / (2 * Real.log (n:ℝ))))
  have liftWindow (x : ℝ) (hx : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, x - ε ≤ a n (β n) ∧ a n (β n) ≤ x + ε)
      (ε : ℝ) (he : 0 < ε) :
      Tendsto (fun n : ℕ => avg n (β n) (fun T =>
        (n:ℝ) ^ (x - ε) ≤ (T.diam:ℝ) ∧ (T.diam:ℝ) ≤ (n:ℝ) ^ (x + ε))) atTop (𝓝 1) := by
    let band := fun (n : ℕ) (T : SimpleGraph (Fin n)) =>
      (n:ℝ) ^ (a n (β n) - ε/2) ≤ (T.diam:ℝ) ∧
      (T.diam:ℝ) ≤ (n:ℝ) ^ (a n (β n) + ε/2)
    let wide := fun (n : ℕ) (T : SimpleGraph (Fin n)) =>
      (n:ℝ) ^ (x - ε) ≤ (T.diam:ℝ) ∧ (T.diam:ℝ) ≤ (n:ℝ) ^ (x + ε)
    have hcomp : ∀ᶠ n : ℕ in atTop,
        avg n (β n) (band n) ≤ avg n (β n) (wide n) ∧ avg n (β n) (wide n) ≤ 1 := by
      filter_upwards [hx _ (half_pos he),eventually_ge_atTop 1] with n hh hn
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      apply mono n (β n) (band n) (wide n)
      rintro T ⟨hl,hu⟩
      exact ⟨(Real.rpow_le_rpow_of_exponent_le h1 (by linarith : x-ε ≤ a n (β n)-ε/2)).trans hl,
        hu.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (weights β hb _ (half_pos he)) tendsto_const_nhds
      (hcomp.mono fun _ h => h.1) (hcomp.mono fun _ h => h.2)
  obtain ⟨low,mid,high⟩ := scales β
  exact ⟨fun h => liftWindow _ (low h),fun γ h k l u => liftWindow _ (mid γ h k l u),
    fun h => liftWindow _ (high h)⟩

end OMA.R_arxiv_2410_16830_R2
