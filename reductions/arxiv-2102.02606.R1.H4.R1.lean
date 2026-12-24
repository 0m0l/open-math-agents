import OMAReductions.R_arxiv_2102_02606_R1
import Mathlib

/-!
A path down the schedule of prerequisite boxes has nearest-neighbor
locations in its stride class. Right steps increase the normalized
height parameter by at least nine. Left steps can only lose height
in a deep trap or near the right boundary. Only a first visit can be
charged more than the buffered time. Split this deterministic path
calculation and the passage from moments to exponents from the
probabilistic construction of the schedule.
-/

namespace OMA.R_arxiv_2102_02606_R1_H4_R1
open OMA.S_arxiv_2102_02606 Finset Filter
open scoped Topology

/-- Amortize all charges along a single path of prerequisite boxes. -/
def H1 : Prop := ∀ (N K n : ℕ) (g : ℝ) (W : ℕ → ℝ)
    (x : ℕ → ℕ) (h v : ℕ → ℝ), 0 ≤ g → (∀ i < N, 0 ≤ W i) →
    ((∀ t ≤ n, x t < N ∧ 0 ≤ h t ∧ h t ≤ K ∧ v t ≤ W (x t)) ∧
    (∀ s t, s < t → t ≤ n → x s = x t → v t ≤ g) ∧
    (∀ t < n, (x (t+1) = x t + 1 ∧ h t + 9 ≤ h (t+1)) ∨
      (x t = x (t+1) + 1 ∧ h t ≤ h (t+1) + 1 ∧
        (h (t+1) < h t → g ≤ W (x t) ∨ N ≤ x t + K)))) →
    ∑ t ∈ range (n+1), v t ≤ 8 * ((∑ i ∈ range N, W i) + K*g)

/-- Convert a power sum and a maximal trap charge to the target exponent. -/
def H2 : Prop := ∀ (q : ℝ), 0 < q → ∀ (k : ℕ → ℕ) (β : ℝ),
    (∀ᶠ N in atTop, 1 ≤ k N ∧ 2 * k N ≤ N) →
    Tendsto (fun N : ℕ => Real.log (k N) / Real.log N) atTop (𝓝 β) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ᶠ N in atTop, ∀ (K : ℕ) (g : ℝ) (W : ℕ → ℝ) (t : ℝ),
    K ≤ (k N : ℝ) * (N:ℝ)^δ → 0 ≤ g → (∀ i < N, 0 ≤ W i) →
    g ^ (2*q) ≤ (N:ℝ)^(1+δ) →
    (∑ i ∈ range N, (W i)^q) ≤ (N:ℝ)^(1+δ) →
    0 < t → t ≤ 8 * ((∑ i ∈ range N, W i) + K*g) →
    Real.log t / Real.log N < max 1 (max (1 / q) (β + 1 / (2 * q))) + ε

/-- Construct the comparison boxes and extract a longest path.
The loss in the input moment exponent is chosen smaller than the output slack. -/
def H3 : Prop := ∀ (α q : ℝ), 0 < α → 0 < q →
    ∀ (k : ℕ → ℕ), (∀ᶠ N in atTop, 1 ≤ k N ∧ 2 * k N ≤ N) →
    ∀ η : ℝ, 0 < η → η < 1 →
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∃ (m : ℕ → ℕ) (S : ∀ N, Fin (m N) → Finset (Fin N)),
      ∀ᶠ N in atTop, ∀ ω : Fin N → ℝ,
      ((∀ i, ω i ∈ Set.Icc α (1-α)) ∧
        ∀ x y : Fin N, Real.log N ^ 2 ≤ ((y.val - x.val : ℕ) : ℝ) →
          (N:ℝ) ^ A * ∏ i ∈ Finset.Ico x y, Real.rpow (rateRatio (ω i)) (q/2) ≤ 1) →
      ¬ ((m N : ℝ) * (N:ℝ) ^ δ <
        ∑ j : Fin (m N), ∏ i ∈ S N j, Real.rpow (rateRatio (ω i)) q) →
      ∃ (K n : ℕ) (g : ℝ) (W : ℕ → ℝ) (x : ℕ → ℕ) (h v : ℕ → ℝ),
      K ≤ (k N : ℝ) * (N:ℝ)^η ∧ 0 ≤ g ∧ (∀ i < N, 0 ≤ W i) ∧
      g ^ (2*q) ≤ (N:ℝ)^(1+η) ∧
      (∑ i ∈ range N, (W i)^q) ≤ (N:ℝ)^(1+η) ∧
      0 < mixingTime (k N) ω ∧ mixingTime (k N) ω ≤ ∑ t ∈ range (n+1), v t ∧
      ((∀ t ≤ n, x t < N ∧ 0 ≤ h t ∧ h t ≤ K ∧ v t ≤ W (x t)) ∧
    (∀ s t, s < t → t ≤ n → x s = x t → v t ≤ g) ∧
    (∀ t < n, (x (t+1) = x t + 1 ∧ h t + 9 ≤ h (t+1)) ∨
      (x t = x (t+1) + 1 ∧ h t ≤ h (t+1) + 1 ∧
        (h (t+1) < h t → g ≤ W (x t) ∨ N ≤ x t + K))))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2102_02606_R1.H4 := by
  intro path scales boxes α q ha hq k β hk hb ε he
  obtain ⟨η,hη,hη',h⟩ := scales q hq k β hk hb ε he
  obtain ⟨A,δ,hA,hδ,m,S,hs⟩ := boxes α q ha hq k hk η hη hη'
  refine ⟨A,δ,hA,hδ,m,S,?_⟩
  filter_upwards [h,hs] with N hn hall ω hw hd
  obtain ⟨K,n,g,W,x,r,v,hK,hg,hW,hgq,hWq,ht,hu,hp⟩ := hall ω hw hd
  exact hn K g W _ hK hg hW hgq hWq ht (hu.trans (path N K n g W x r v hg hW hp))

end OMA.R_arxiv_2102_02606_R1_H4_R1
