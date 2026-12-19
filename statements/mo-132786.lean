import Mathlib

/- Source: https://mathoverflow.net/questions/132786
   The common-slope two-intercept least-squares scan needs only residual
   orderings from the intervals between pairwise crossings. This gives
   polynomially many candidate subsets. The null distribution can be
   computed using unit Gaussian errors, since an affine null mean and
   a common positive scale leave the normalized scan unchanged.
   Both upper-tail calibration and finite Monte Carlo calibration are
   level-correct in the presence of ties. -/

namespace OMA.S_mo_132786

open MeasureTheory ProbabilityTheory

noncomputable def crossingSlopes {n : ℕ} (x y : Fin n → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ x ij.1 ≠ x ij.2).image
    fun ij => (y ij.1 - y ij.2) / (x ij.1 - x ij.2)

noncomputable def intervalSamples (c : Finset ℝ) : Finset ℝ := by
  classical
  exact if h : c.Nonempty then
    insert (c.min' h - 1) (c.image fun a =>
      let larger := c.filter fun b => a < b
      if h' : larger.Nonempty then (a + larger.min' h') / 2 else a + 1)
  else {0}

noncomputable def rank {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin n =>
    y j - s * x j < y i - s * x i ∨
    (y j - s * x j = y i - s * x i ∧ j < i)).card

noncomputable def candidates {n : ℕ} (x y : Fin n → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact (intervalSamples (crossingSlopes x y)).biUnion fun s =>
    (Finset.Icc 1 (n-1)).image fun k => Finset.univ.filter fun i => rank x y s i < k

noncomputable def loss {n : ℕ} (x y : Fin n → ℝ) (S : Finset (Fin n))
    (s a b : ℝ) : ℝ :=
  ∑ i, (y i - (s * x i + if i ∈ S then a else b))^2

noncomputable def nullRSS {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sInf {v | ∃ s a : ℝ, v = loss x y ∅ s a a}

noncomputable def alternativeRSS {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sInf {v | ∃ S ∈ candidates x y, ∃ s a b : ℝ, v = loss x y S s a b}

noncomputable def gain {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  if nullRSS x y = 0 then 0 else 1 - alternativeRSS x y / nullRSS x y

noncomputable def standardErrors (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

noncomputable def pValue {n : ℕ} (x y : Fin n → ℝ) : ENNReal :=
  standardErrors n {z | gain x y ≤ gain x z}

noncomputable def monteCarloP {n B : ℕ} (x y : Fin n → ℝ)
    (z : Fin B → Fin n → ℝ) : ENNReal := by
  classical
  exact ((1 + (Finset.univ.filter fun i => gain x y ≤ gain x (z i)).card : ℕ) : ENNReal) /
    ((B + 1 : ℕ) : ENNReal)

theorem main :
    ∀ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n →
      (∀ y : Fin n → ℝ,
        (candidates x y).card ≤ (n * (n - 1) / 2 + 1) * (n - 1) ∧
        (∀ S ∈ candidates x y, S.Nonempty ∧ S ≠ Finset.univ) ∧
        ∃ S ∈ candidates x y, ∃ s a b : ℝ,
          alternativeRSS x y = loss x y S s a b ∧
          ∀ (T : Finset (Fin n)) (s' a' b' : ℝ), T.Nonempty → T ≠ Finset.univ →
            loss x y S s a b ≤ loss x y T s' a' b') ∧
      Measurable (gain x) ∧
      (∀ (a s σ : ℝ), 0 < σ → ∀ (u : Fin n → ℝ),
        gain x (fun i => a + s * x i + σ * u i) = gain x u) ∧
      (∀ (a s σ : ℝ), 0 < σ → ∀ α : ENNReal, α ≤ 1 →
        standardErrors n {u | pValue x (fun i => a + s * x i + σ * u i) ≤ α} ≤ α) ∧
      (∀ (B : ℕ) (a s σ : ℝ), 0 < σ → ∀ α : ENNReal, α ≤ 1 →
        (Measure.pi (fun _ : Fin (B+1) => standardErrors n)) {u |
          monteCarloP x (fun i => a + s * x i + σ * u 0 i) (fun k => u k.succ) ≤ α} ≤ α) := by
  sorry

end OMA.S_mo_132786
