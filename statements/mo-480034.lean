import Mathlib

/-!
# Limiting block Gram moments for uniformly random two-regular graphs

Source: https://mathoverflow.net/questions/480034
Credit: @romechenko

Take the first k rows and the first m eigenvectors of the adjacency
matrix in decreasing eigenvalue order. The positive normalized trace
moments are computed by a Toeplitz matrix with the Fourier coefficients
of the arc of length 2πλ, restricted by independent Bernoulli row
selection with parameter κ. Here λ and κ are the limiting column and
row fractions. The row and column Gram matrices have the same positive
unnormalized trace moments and use different normalizations.
-/

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_480034

def TwoRegular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (G.neighborSet v).ncard = 2

noncomputable def adj {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

def IsOrderedEigenbasis {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ d : Fin n → ℝ, X.transpose * X = 1 ∧ adj G * X = X * Matrix.diagonal d ∧ Antitone d

def block {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  X.submatrix (Fin.castLE hk) (Fin.castLE hm)

noncomputable def meanTrace {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    (chooseBasis : SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite (SimpleGraph (Fin n))
  let graphs := Finset.univ.filter (fun G : SimpleGraph (Fin n) => TwoRegular G)
  exact (∑ G ∈ graphs, let W := block hk hm (chooseBasis G); ((W.transpose * W) ^ j).trace) /
    graphs.card

noncomputable def arcKernel (lam : ℝ) (z : ℤ) : ℝ :=
  if z = 0 then lam else Real.sin (Real.pi * lam * (z : ℝ)) / (Real.pi * (z : ℝ))

noncomputable def maskedKernel (lam : ℝ) {L : ℕ} (S : Finset (Fin L)) :
    Matrix (Fin L) (Fin L) ℝ :=
  fun i j => if i ∈ S ∧ j ∈ S then arcKernel lam ((i.val : ℤ) - j.val) else 0

noncomputable def bernoulliTrace (κ lam : ℝ) (L j : ℕ) : ℝ :=
  (∑ S : Finset (Fin L),
    κ ^ S.card * (1 - κ) ^ (L - S.card) * ((maskedKernel lam S) ^ j).trace) / L

def SupportedProbability (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1)ᶜ = 0

theorem main :
    ∀ κ lam : ℝ, 0 < κ → κ < 1 → 0 < lam → lam < 1 →
      ∃ μcol μrow : Measure ℝ, SupportedProbability μcol ∧ SupportedProbability μrow ∧
      (∀ j : ℕ, 0 < j →
        Tendsto (fun L : ℕ => bernoulliTrace κ lam L j / lam) atTop
          (𝓝 (∫ x, x ^ j ∂μcol)) ∧
        Tendsto (fun L : ℕ => bernoulliTrace κ lam L j / κ) atTop
          (𝓝 (∫ x, x ^ j ∂μrow))) ∧
      (∀ (k m : ℕ → ℕ) (hk : ∀ n, k n ≤ n) (hm : ∀ n, m n ≤ n),
        Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 κ) →
        Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) →
        ∀ X : (n : ℕ) → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ,
          (∀ n G, TwoRegular G → IsOrderedEigenbasis G (X n G)) →
          ∀ j : ℕ, 0 < j →
            Tendsto (fun n : ℕ => meanTrace (hk n) (hm n) (X n) j / (m n : ℝ))
              atTop (𝓝 (∫ x, x ^ j ∂μcol)) ∧
            Tendsto (fun n : ℕ => meanTrace (hk n) (hm n) (X n) j / (k n : ℝ))
              atTop (𝓝 (∫ x, x ^ j ∂μrow))) := by
  sorry

end OMA.S_mo_480034
