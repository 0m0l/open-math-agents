import OMAStatements.S_arxiv_2002_06221
import Mathlib

namespace OMA.R_arxiv_2002_06221_R2
open Finset MeasureTheory OMA.S_arxiv_2002_06221

private noncomputable def decay (i j : ℕ) : ℝ :=
  if i ≤ j then (1/2 : ℝ)^(j-i) else 0

private noncomputable def portion {d : ℕ} (a b : Fin d → ℝ) (ψ : ℕ+ → ℝ)
    (u v : ℝ) (N : ℕ) : ℝ :=
  (volume (Set.Ioo u v ∩ {t : ℝ | ∃ q : ℕ+, N ≤ (q : ℕ) ∧
    ∃ p : Fin d → ℤ, ∀ i, |((q : ℕ) : ℝ) * (a i * t + b i) - (p i : ℝ)| < ψ q})).toReal / (v-u)

/-- Select distinct bins and bound the second moment using their geometric spacing. -/
def H1 : Prop :=
  ∀ (I : Finset ℕ) (b : ℕ → ℕ) (e : ℕ → ℝ) (C : ℝ) (P : ℕ → ℕ → ℝ),
    (∀ i ∈ I, 0 ≤ e i) → 8 ≤ ∑ i ∈ I, e i → 0 < C →
    (∀ i ∈ I, ∀ j ∈ I, i ≤ j → b i = b j → e j ≤ 4 * (1/2 : ℝ)^(j-i) * e i) →
    (∀ i ∈ I, ∀ j ∈ I, P i j ≤ C *
      (e i * e j + decay (b i) (b j) * e j + decay (b j) (b i) * e i)) →
    ∃ S ⊆ I, 1 ≤ ∑ i ∈ S, e i ∧
      (∑ i ∈ S, ∑ j ∈ S, P i j) ≤ C * ((∑ i ∈ S, e i)^2 + 4 * ∑ i ∈ S, e i)

/-- Test the selected levels against a common support of small measure. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ) (w : Fin m → ℝ) (F : ℕ → Fin m → ℝ)
    (e : ℕ → ℝ) (c C : ℝ), (∀ x, 0 ≤ w x) → 0 < c → 0 < C →
    1 ≤ ∑ i ∈ S, e i →
    (∀ i ∈ S, c * e i ≤ ∑ x, w x * F i x) →
    (∑ i ∈ S, ∑ j ∈ S, ∑ x, w x * F i x * F j x) ≤
      C * ((∑ i ∈ S, e i)^2 + 4 * ∑ i ∈ S, e i) →
    c^2 ≤ 5 * C * ∑ x, w x

/-- A uniform proportion on intervals in every parametrized line
implies the full Hausdorff measure assertion by density and slicing. -/
def H3 : Prop :=
  ∀ (d : ℕ) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    0 < Module.finrank ℝ L.direction →
    ∀ ψ : ℕ+ → ℝ,
    (∀ a b : Fin d → ℝ, a ≠ 0 → ∃ h : ℝ, 0 < h ∧
      ∀ u v : ℝ, u < v → ∀ N, h ≤ portion a b ψ u v N) →
    Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ Approximable ψ x} = 0

/-- Finite local input for each line and tail of denominators.
The weights are normalized lengths of atoms of the union of small intervals. -/
def H4 : Prop :=
  ∀ (d : ℕ) (ψ : ℕ+ → ℝ), (∀ q, 0 < ψ q) → Antitone ψ →
    ¬ Summable (fun q : ℕ+ => (ψ q) ^ d) →
    ∀ a z : Fin d → ℝ, a ≠ 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ u v : ℝ, u < v → ∀ N : ℕ,
    ∃ (I : Finset ℕ) (b : ℕ → ℕ) (e : ℕ → ℝ) (m : ℕ)
      (w : Fin m → ℝ) (F : ℕ → Fin m → ℝ),
      (∀ x, 0 ≤ w x) ∧ (∑ x, w x) ≤ portion a z ψ u v N ∧
      (∀ i ∈ I, 0 ≤ e i) ∧ 8 ≤ ∑ i ∈ I, e i ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≤ j → b i = b j → e j ≤ 4 * (1/2 : ℝ)^(j-i) * e i) ∧
      (∀ i ∈ I, c * e i ≤ ∑ x, w x * F i x) ∧
      (∀ i ∈ I, ∀ j ∈ I, (∑ x, w x * F i x * F j x) ≤ C *
        (e i * e j + decay (b i) (b j) * e j + decay (b j) (b i) * e i))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2002_06221.main := by
  intro select support slice boxes d L pos ψ hp mono div
  apply slice d L pos ψ
  intro a z ha
  obtain ⟨c,C,cp,Cp,localData⟩ := boxes d ψ hp mono div a z ha
  refine ⟨c^2 / (5*C), by positivity, ?_⟩
  intro u v uv N
  obtain ⟨I,b,e,m,w,F,wn,size,nn,large,same,first,pairs⟩ := localData u v uv N
  obtain ⟨S,sub,mass,total⟩ := select I b e C (fun i j => ∑ x, w x * F i x * F j x)
    nn large Cp same pairs
  have lower := support S m w F e c C wn cp Cp mass
    (fun i hi => first i (sub hi)) total
  exact le_trans ((div_le_iff₀ (by positivity : 0 < 5*C)).mpr
    (by rw [mul_comm]; exact lower)) size

end OMA.R_arxiv_2002_06221_R2
