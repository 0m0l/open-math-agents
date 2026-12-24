import FormalConjectures.ErdosProblems.«1002»
import Mathlib
-- Problem: Erdős Problem 1002: the distribution of the sums of 1/2 - {αk}, k ≤ n, divided by log n
-- Reduction Erdos1002.erdos_1002.R3 of Erdos1002.erdos_1002
-- Credit: @gearashi
-- Source: https://github.com/ronut01/erdos1002-lean/tree/60c60f2af44d6d57f8ec80889ae834064e0c7b72
-- Source: https://github.com/ShouqiaoW/erdos/tree/d28713ac8245ca86a686b8c67370a8d19d81b242
/-!
# The sums of 1/2 - {αk} divided by log n have a limit law: four parts

The proof follows Sangyoon Kwon's proof that the limit law is the centered Cauchy law of scale 1/(2π), in the public Lean
development erdos1002-lean (Apache License 2.0, first source above; it includes files by Shouqiao Wang under the MIT
License, second source, notice below). In one file that proof is far above the size limit, so it is cut at the places where
few notions are needed. The four statements below use no private definitions.

* `H1`: large deviations of the continuants.
* `H2`: mixing along the bulk indices, from the bound in `H1`: a factorization of means and a mean square bound.
* `H3`: the main term converges to the Cauchy law, from `H1`'s bound and the factorization.
* `H4`: the remainder is negligible, from `H1`'s bound and the mean square bound.

`main` proves the reciprocity formula that writes the sum of 1/2 - {αk} over k ≤ n as an alternating sum over the continued
fraction digits of α, compares the random number of its terms with the bulk by `H1`, and puts the parts together.
The private definitions are used only in that proof.

Changes to the sources: ported to this Mathlib version, only the parts needed here, flattened to one file.

Notice for the parts from the second source: MIT License, Copyright (c) 2026 Shouqiao Wang. Permission is hereby granted,
free of charge, to any person obtaining a copy of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do
so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software. THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR
OTHER DEALINGS IN THE SOFTWARE.
-/

namespace OMA.R_Erdos1002_erdos_1002_R3

open Filter Finset MeasureTheory Real Set Topology in
/-- Large deviations of the continuants. `G x j` is the j-th iterate of the Gauss map y ↦ {1/y} at x, `d x j` the
(j+1)-st continued fraction digit of x and `q x j` the pair (q_j, q_{j+1}) of denominators of convergents. Then log q_r is
within v of its typical value λ r, with Lévy's constant λ = π²/(12 log 2), outside a set of measure at most
C exp (-c min (v²/r, v/(1 + log (r+1))²)). -/
def H1 : Prop :=
  let G : ℝ → ℕ → ℝ := fun x j ↦ (fun y : ℝ ↦ Int.fract y⁻¹)^[j] x
  let d : ℝ → ℕ → ℕ := fun x j ↦ ⌊(G x j)⁻¹⌋.toNat
  let q : ℝ → ℕ → ℕ × ℕ := fun x j ↦ Nat.rec (1, d x 0) (fun i p ↦ (p.2, d x (i + 1) * p.2 + p.1)) j
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧ v < |log (q x r).1 - π ^ 2 / (12 * log 2) * r|}).toReal ≤
      C * exp (-c * min (v ^ 2 / r) (v / (1 + log (r + 1)) ^ 2))

open Filter Finset MeasureTheory Real Set Topology in
/-- Mixing along the bulk, from the large deviation bound. Here `t x n j` = {n β_{j-1}(x)} with β_{j-1} = G x 0 ⋯ G x (j-1),
`e y` = exp (2πiy), `m n` = ⌊log n / λ⌋, `h n` = 200 (log n)^(3/4) and `J n` is the set of bulk indices h n ≤ j ≤ m n - h n.
First part (factorization): for indices j_0 < j_1 < … in the bulk that are h n apart and avoid the resonances
j_l = (m n + j_i)/2, and for functions F_l of the digit and the phase with finitely many frequencies and total Fourier mass
at most a power of log n, the mean of the product is the product of the means under the Gauss measure times the uniform
measure, up to C (log n)^(-A). Second part: alternating averages over the bulk of a function of the 2R digits around j and
the two phases at j, with finite support and frequencies at most K, are o(log n) in mean square. -/
def H2 : Prop :=
  let G : ℝ → ℕ → ℝ := fun x j ↦ (fun y : ℝ ↦ Int.fract y⁻¹)^[j] x
  let d : ℝ → ℕ → ℕ := fun x j ↦ ⌊(G x j)⁻¹⌋.toNat
  let q : ℝ → ℕ → ℕ × ℕ := fun x j ↦ Nat.rec (1, d x 0) (fun i p ↦ (p.2, d x (i + 1) * p.2 + p.1)) j
  let t : ℝ → ℕ → ℕ → ℝ := fun x n j ↦ Int.fract (n * ∏ i ∈ range j, G x i)
  let e : ℝ → ℂ := fun y ↦ Complex.exp (2 * π * Complex.I * y)
  let m : ℕ → ℕ := fun n ↦ ⌊log n / (π ^ 2 / (12 * log 2))⌋₊
  let h : ℕ → ℝ := fun n ↦ 200 * log n ^ (3 / 4 : ℝ)
  let J : ℕ → Finset ℕ := fun n ↦ {j ∈ range (m n + 1) | h n ≤ j ∧ (j : ℝ) ≤ m n - h n}
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧ v < |log (q x r).1 - π ^ 2 / (12 * log 2) * r|}).toReal ≤
      C * exp (-c * min (v ^ 2 / r) (v / (1 + log (r + 1)) ^ 2))) →
  (∀ (r : ℕ) (D A : ℝ), 0 < D → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ → ℕ,
    (∀ l < r, j l ∈ J n) → (∀ l, l + 1 < r → h n ≤ (j (l + 1) : ℝ) - j l) →
    (∀ i l, i < l → l < r → h n ≤ |(j l : ℝ) - (m n + j i) / 2|) →
    ∀ F : ℕ → ℕ → ℝ → ℂ, (∀ l < r, ∃ c : ℕ → ℤ → ℂ,
      (∀ (a : ℕ) (v : ℤ), log n ^ D < a ∨ log n ^ D < |(v : ℝ)| → c a v = 0) ∧
      ∑' p : ℕ × ℤ, ‖c p.1 p.2‖ ≤ log n ^ D ∧ ∀ a y, F l a y = ∑' v : ℤ, c a v * e (v * y)) →
    ‖(∫ x in Set.Ioo (0 : ℝ) 1, ∏ l ∈ range r, F l (d x (j l)) (t x n (j l + 1))) -
      ∏ l ∈ range r, (∫ x in Set.Ioo (0 : ℝ) 1, (∫ y in Set.Ioo (0 : ℝ) 1, F l (d x 0) y) / (1 + x)) / log 2‖ ≤
      C * log n ^ (-A)) ∧
  ∀ (R K : ℕ) (c : (Fin (2 * R) → ℕ) → ℤ → ℤ → ℂ), {w | c w ≠ 0}.Finite →
    (∀ w r s, K < r.natAbs + s.natAbs → c w r s = 0) →
    Tendsto (fun n : ℕ ↦ (∫ x in Set.Ioo (0 : ℝ) 1, (∑ j ∈ J n, (-1) ^ j *
      (∑ r ∈ Finset.Icc (-K : ℤ) K, ∑ s ∈ Finset.Icc (-K : ℤ) K, c (fun i ↦ d x (j + i - R)) r s *
        e (r * t x n j + s * t x n (j + 1))).re) ^ 2) / log n ^ 2) atTop (𝓝 0)

open Filter Finset MeasureTheory Real Set Topology in
/-- The main term. `N n x j` are the heights N_0 = n, N_{i+1} = ⌊N_i G x i⌋. From the large deviation bound and the
factorization: the alternating sum over all j before the heights reach 0 of a_{j+1} θ (1 - θ)/2, where a_{j+1} is the digit
and θ = {n β_j} the phase, divided by log n and centered by numbers b n, converges in distribution to the Cauchy law with
distribution function 1/2 + arctan (2πy)/π. -/
def H3 : Prop :=
  let G : ℝ → ℕ → ℝ := fun x j ↦ (fun y : ℝ ↦ Int.fract y⁻¹)^[j] x
  let d : ℝ → ℕ → ℕ := fun x j ↦ ⌊(G x j)⁻¹⌋.toNat
  let q : ℝ → ℕ → ℕ × ℕ := fun x j ↦ Nat.rec (1, d x 0) (fun i p ↦ (p.2, d x (i + 1) * p.2 + p.1)) j
  let N : ℕ → ℝ → ℕ → ℕ := fun n x j ↦ Nat.rec (motive := fun _ ↦ ℕ) n (fun i k ↦ ⌊k * G x i⌋.toNat) j
  let t : ℝ → ℕ → ℕ → ℝ := fun x n j ↦ Int.fract (n * ∏ i ∈ range j, G x i)
  let e : ℝ → ℂ := fun y ↦ Complex.exp (2 * π * Complex.I * y)
  let m : ℕ → ℕ := fun n ↦ ⌊log n / (π ^ 2 / (12 * log 2))⌋₊
  let h : ℕ → ℝ := fun n ↦ 200 * log n ^ (3 / 4 : ℝ)
  let J : ℕ → Finset ℕ := fun n ↦ {j ∈ range (m n + 1) | h n ≤ j ∧ (j : ℝ) ≤ m n - h n}
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧ v < |log (q x r).1 - π ^ 2 / (12 * log 2) * r|}).toReal ≤
      C * exp (-c * min (v ^ 2 / r) (v / (1 + log (r + 1)) ^ 2))) →
  (∀ (r : ℕ) (D A : ℝ), 0 < D → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ → ℕ,
    (∀ l < r, j l ∈ J n) → (∀ l, l + 1 < r → h n ≤ (j (l + 1) : ℝ) - j l) →
    (∀ i l, i < l → l < r → h n ≤ |(j l : ℝ) - (m n + j i) / 2|) →
    ∀ F : ℕ → ℕ → ℝ → ℂ, (∀ l < r, ∃ c : ℕ → ℤ → ℂ,
      (∀ (a : ℕ) (v : ℤ), log n ^ D < a ∨ log n ^ D < |(v : ℝ)| → c a v = 0) ∧
      ∑' p : ℕ × ℤ, ‖c p.1 p.2‖ ≤ log n ^ D ∧ ∀ a y, F l a y = ∑' v : ℤ, c a v * e (v * y)) →
    ‖(∫ x in Set.Ioo (0 : ℝ) 1, ∏ l ∈ range r, F l (d x (j l)) (t x n (j l + 1))) -
      ∏ l ∈ range r, (∫ x in Set.Ioo (0 : ℝ) 1, (∫ y in Set.Ioo (0 : ℝ) 1, F l (d x 0) y) / (1 + x)) / log 2‖ ≤
      C * log n ^ (-A)) →
  ∃ b : ℕ → ℝ, ∀ y : ℝ, Tendsto (fun n : ℕ ↦ (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧
      ∑ j ∈ range (sInf {j | N n x j = 0}), (-1) ^ j * (d x j * (t x n (j + 1) * (1 - t x n (j + 1)) / 2)) / log n -
        b n ≤ y}).toReal) atTop (𝓝 (1 / 2 + arctan (2 * π * y) / π))

open Filter Finset MeasureTheory Real Set Topology in
/-- The remainder. `u n x j` = {N_j G x j} is the carry, and `B n j x` is the difference between the j-th term
u(1-u)/(2 G x j) - u/2 of the reciprocity formula for the rotation sum and the main term of `H3`. From the large deviation
bound and the mean square bound for alternating averages: the alternating bulk sum of B n j, centered by its means and
divided by log n, tends to 0 in measure. -/
def H4 : Prop :=
  let G : ℝ → ℕ → ℝ := fun x j ↦ (fun y : ℝ ↦ Int.fract y⁻¹)^[j] x
  let d : ℝ → ℕ → ℕ := fun x j ↦ ⌊(G x j)⁻¹⌋.toNat
  let q : ℝ → ℕ → ℕ × ℕ := fun x j ↦ Nat.rec (1, d x 0) (fun i p ↦ (p.2, d x (i + 1) * p.2 + p.1)) j
  let N : ℕ → ℝ → ℕ → ℕ := fun n x j ↦ Nat.rec (motive := fun _ ↦ ℕ) n (fun i k ↦ ⌊k * G x i⌋.toNat) j
  let t : ℝ → ℕ → ℕ → ℝ := fun x n j ↦ Int.fract (n * ∏ i ∈ range j, G x i)
  let e : ℝ → ℂ := fun y ↦ Complex.exp (2 * π * Complex.I * y)
  let m : ℕ → ℕ := fun n ↦ ⌊log n / (π ^ 2 / (12 * log 2))⌋₊
  let h : ℕ → ℝ := fun n ↦ 200 * log n ^ (3 / 4 : ℝ)
  let J : ℕ → Finset ℕ := fun n ↦ {j ∈ range (m n + 1) | h n ≤ j ∧ (j : ℝ) ≤ m n - h n}
  let u : ℕ → ℝ → ℕ → ℝ := fun n x j ↦ Int.fract (N n x j * G x j)
  let B : ℕ → ℕ → ℝ → ℝ := fun n j x ↦ u n x j * (1 - u n x j) / (2 * G x j) - u n x j / 2 -
    d x j * (t x n (j + 1) * (1 - t x n (j + 1)) / 2)
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧ v < |log (q x r).1 - π ^ 2 / (12 * log 2) * r|}).toReal ≤
      C * exp (-c * min (v ^ 2 / r) (v / (1 + log (r + 1)) ^ 2))) →
  (∀ (R K : ℕ) (c : (Fin (2 * R) → ℕ) → ℤ → ℤ → ℂ), {w | c w ≠ 0}.Finite →
    (∀ w r s, K < r.natAbs + s.natAbs → c w r s = 0) →
    Tendsto (fun n : ℕ ↦ (∫ x in Set.Ioo (0 : ℝ) 1, (∑ j ∈ J n, (-1) ^ j *
      (∑ r ∈ Finset.Icc (-K : ℤ) K, ∑ s ∈ Finset.Icc (-K : ℤ) K, c (fun i ↦ d x (j + i - R)) r s *
        e (r * t x n j + s * t x n (j + 1))).re) ^ 2) / log n ^ 2) atTop (𝓝 0)) →
  ∀ ε > 0, Tendsto (fun n : ℕ ↦ (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧
    ε ≤ |(∑ j ∈ J n, (-1) ^ j * (B n j x - ∫ y in Set.Ioo (0 : ℝ) 1, B n j y)) / log n|}).toReal) atTop (𝓝 0)

noncomputable section
namespace K
section
open Filter MeasureTheory Set
open scoped Topology
private def sawtooth (x : ℝ) : ℝ := (1 : ℝ) / 2 - Int.fract x
private def rotationSum (N : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, sawtooth ((k : ℝ) * α)
private def normalizedRotationSum (N : ℕ) (α : ℝ) : ℝ :=
  rotationSum N α / Real.log (N : ℝ)
private def distributionValue (N : ℕ) (c : ℝ) : ℝ :=
  (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α ≤ c}).toReal
private def cauchyLimitCDF (c : ℝ) : ℝ :=
  (1 : ℝ) / 2 + (1 / Real.pi) * Real.arctan (2 * Real.pi * c)
private def Erdos1002Conclusion : Prop :=
  ∀ c : ℝ, Tendsto (fun N : ℕ => distributionValue N c) atTop (𝓝 (cauchyLimitCDF c))
private def Erdos1002Official : Prop :=
  ∃ g : ℝ → ℝ, Monotone g ∧ Tendsto g atBot (𝓝 0) ∧ Tendsto g atTop (𝓝 1) ∧
    ∀ c : ℝ, Tendsto (fun N : ℕ => distributionValue N c) atTop (𝓝 (g c))
lemma monotone_cauchyLimitCDF : Monotone cauchyLimitCDF := by
  intro a b hab
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have : Real.arctan (2 * Real.pi * a) ≤ Real.arctan (2 * Real.pi * b) :=
    Real.arctan_mono (by nlinarith)
  have hinv : (0 : ℝ) < 1 / Real.pi := by positivity
  unfold cauchyLimitCDF
  nlinarith [this, hinv]
lemma tendsto_cauchyLimitCDF_atBot : Tendsto cauchyLimitCDF atBot (𝓝 0) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h : Tendsto (fun c : ℝ => 2 * Real.pi * c) atBot atBot :=
    Filter.Tendsto.const_mul_atBot (by positivity) Filter.tendsto_id
  have harc : Tendsto (fun c : ℝ => Real.arctan (2 * Real.pi * c)) atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h
  have hlim := (tendsto_const_nhds (x := (1 : ℝ) / 2) (f := atBot)).add
    (harc.const_mul (1 / Real.pi))
  have hval : (1 : ℝ) / 2 + (1 / Real.pi) * (-(Real.pi / 2)) = 0 := by
    field_simp; ring
  rw [hval] at hlim
  exact hlim
lemma tendsto_cauchyLimitCDF_atTop : Tendsto cauchyLimitCDF atTop (𝓝 1) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h : Tendsto (fun c : ℝ => 2 * Real.pi * c) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
  have harc : Tendsto (fun c : ℝ => Real.arctan (2 * Real.pi * c)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h
  have hlim := (tendsto_const_nhds (x := (1 : ℝ) / 2) (f := atTop)).add
    (harc.const_mul (1 / Real.pi))
  have hval : (1 : ℝ) / 2 + (1 / Real.pi) * (Real.pi / 2) = 1 := by
    field_simp; ring
  rw [hval] at hlim
  exact hlim
theorem official_of_conclusion (h : Erdos1002Conclusion) : Erdos1002Official :=
  ⟨cauchyLimitCDF, monotone_cauchyLimitCDF,
    tendsto_cauchyLimitCDF_atBot, tendsto_cauchyLimitCDF_atTop, h⟩
end
section
open Set
private def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹
private def gaussIter (α : ℝ) (j : ℕ) : ℝ := gaussMap^[j] α
private def digit (α : ℝ) (j : ℕ) : ℕ := ⌊(gaussIter α j)⁻¹⌋.toNat
@[simp] lemma gaussIter_zero (α : ℝ) : gaussIter α 0 = α := rfl
lemma gaussIter_succ (α : ℝ) (j : ℕ) :
    gaussIter α (j + 1) = gaussMap (gaussIter α j) := by
  simp [gaussIter, Function.iterate_succ_apply']
lemma gaussMap_irrational {x : ℝ} (hirr : Irrational x) :
    Irrational (gaussMap x) := by
  have h : gaussMap x = x⁻¹ - (⌊x⁻¹⌋ : ℝ) := rfl
  rw [h]
  exact Irrational.sub_intCast (Irrational.inv hirr) ⌊x⁻¹⌋
lemma gaussIter_irrational {α : ℝ} (hirr : Irrational α) (j : ℕ) :
    Irrational (gaussIter α j) := by
  induction j with
  | zero => simpa using hirr
  | succ j ih => rw [gaussIter_succ]; exact gaussMap_irrational ih
lemma gaussMap_mem_Ioo {x : ℝ} (hirr : Irrational x) :
    gaussMap x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨(Int.fract_nonneg _).lt_of_ne' ?_, Int.fract_lt_one _⟩
  intro h0
  have hd : x⁻¹ - (⌊x⁻¹⌋ : ℝ) = 0 := h0
  exact (hirr.inv.ne_int ⌊x⁻¹⌋) (by linarith)
lemma gaussIter_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (j : ℕ) : gaussIter α j ∈ Ioo (0 : ℝ) 1 := by
  cases j with
  | zero => simpa using hα
  | succ j =>
    rw [gaussIter_succ]
    exact gaussMap_mem_Ioo (gaussIter_irrational hirr j)
lemma one_le_digit {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (j : ℕ) : 1 ≤ digit α j := by
  have hj := gaussIter_mem_Ioo hα hirr j
  have h1 : (1 : ℝ) ≤ (gaussIter α j)⁻¹ := by
    rw [le_inv_comm₀ one_pos hj.1]
    simpa using hj.2.le
  have hfl : (1 : ℤ) ≤ ⌊(gaussIter α j)⁻¹⌋ := by
    exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h1)
  simpa [digit] using Int.toNat_le_toNat hfl
lemma inv_gaussIter_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (j : ℕ) :
    (gaussIter α j)⁻¹ = (digit α j : ℝ) + gaussIter α (j + 1) := by
  have hj := gaussIter_mem_Ioo hα hirr j
  have hfl : (0 : ℤ) ≤ ⌊(gaussIter α j)⁻¹⌋ :=
    Int.floor_nonneg.mpr (inv_nonneg.mpr hj.1.le)
  have hcast : ((⌊(gaussIter α j)⁻¹⌋.toNat : ℕ) : ℝ)
      = ((⌊(gaussIter α j)⁻¹⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl
  rw [gaussIter_succ]
  unfold gaussMap digit
  rw [hcast]
  unfold Int.fract
  ring
end
section
open Filter Set
private def heightSeq (α : ℝ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => ⌊(heightSeq α n j : ℝ) * gaussIter α j⌋.toNat
private def carry (α : ℝ) (n : ℕ) (j : ℕ) : ℝ :=
  Int.fract ((heightSeq α n j : ℝ) * gaussIter α j)
private def stoppingTime (α : ℝ) (n : ℕ) : ℕ := sInf {j | heightSeq α n j = 0}
private def Phi (x u : ℝ) : ℝ := u * (1 - u) / (2 * x) - u / 2
private def betaProd (α : ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range (j + 1), gaussIter α i
private def theta (α : ℝ) (n : ℕ) (j : ℕ) : ℝ := Int.fract ((n : ℝ) * betaProd α j)
private def heightError (α : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (n : ℝ) * betaProd α j - (heightSeq α n (j + 1) : ℝ)
private def Estar : ℝ := ∑' ℓ : ℕ, ((Nat.fib (ℓ + 1) : ℝ))⁻¹
private def W (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2
private def Czero : ℝ := Estar / 2 + 5 / 8
lemma sum_Icc_id_real (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring
lemma rotationSum_eq_floor_sum (n : ℕ) (y : ℝ) :
    rotationSum n y
      = (n : ℝ) / 2 - y * ((n : ℝ) * ((n : ℝ) + 1)) / 2
        + ∑ k ∈ Finset.Icc 1 n, (⌊(k : ℝ) * y⌋ : ℝ) := by
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      sawtooth ((k : ℝ) * y) = ((1 : ℝ) / 2 - (k : ℝ) * y) + (⌊(k : ℝ) * y⌋ : ℝ) := by
    intro k _
    unfold sawtooth Int.fract
    ring
  unfold rotationSum
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_Icc_id_real]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring
lemma floor_div_split (x : ℝ) (j : ℕ) :
    (⌊(j : ℝ) / x⌋ : ℝ) = (j : ℝ) * ((⌊x⁻¹⌋ : ℤ) : ℝ) + (⌊(j : ℝ) * gaussMap x⌋ : ℝ) := by
  have key : (j : ℝ) / x = (j : ℝ) * gaussMap x + ((j * ⌊x⁻¹⌋ : ℤ) : ℝ) := by
    unfold gaussMap Int.fract
    push_cast
    ring
  rw [key, Int.floor_add_intCast]
  push_cast
  ring
lemma sum_floor_div_split (x : ℝ) (m N : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ((N : ℝ) - (⌊(j : ℝ) / x⌋ : ℝ))
      = (m : ℝ) * (N : ℝ)
        - (((⌊x⁻¹⌋ : ℤ) : ℝ) * ((m : ℝ) * ((m : ℝ) + 1) / 2)
          + ∑ j ∈ Finset.Icc 1 m, (⌊(j : ℝ) * gaussMap x⌋ : ℝ)) := by
  have hdiv : ∀ j ∈ Finset.Icc 1 m, (⌊(j : ℝ) / x⌋ : ℝ)
      = (j : ℝ) * ((⌊x⁻¹⌋ : ℤ) : ℝ) + (⌊(j : ℝ) * gaussMap x⌋ : ℝ) :=
    fun j _ => floor_div_split x j
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hdiv, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_Icc_id_real]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring
lemma count_j (x : ℝ) (hx0 : 0 < x) (hirr : Irrational x) (N k : ℕ)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ j ∈ Finset.Icc 1 (⌊(N : ℝ) * x⌋.toNat),
        (if (j : ℝ) < (k : ℝ) * x then (1 : ℝ) else 0)
      = (⌊(k : ℝ) * x⌋ : ℝ) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hkx_pos : 0 < (k : ℝ) * x := mul_pos hkR hx0
  have hfl_nonneg : (0 : ℤ) ≤ ⌊(k : ℝ) * x⌋ := Int.floor_nonneg.mpr hkx_pos.le
  have hmono : ⌊(k : ℝ) * x⌋ ≤ ⌊(N : ℝ) * x⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) hx0.le)
  have hirr_kx : Irrational ((k : ℝ) * x) := hirr.natCast_mul (by omega)
  have hset : (Finset.Icc 1 (⌊(N : ℝ) * x⌋.toNat)).filter
        (fun j : ℕ => (j : ℝ) < (k : ℝ) * x)
      = Finset.Icc 1 (⌊(k : ℝ) * x⌋.toNat) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, hjlt⟩
      have h1 : (j : ℤ) ≤ ⌊(k : ℝ) * x⌋ := Int.le_floor.mpr (by exact_mod_cast hjlt.le)
      exact ⟨hj1, by omega⟩
    · rintro ⟨hj1, hjK⟩
      have h1 : (j : ℤ) ≤ ⌊(k : ℝ) * x⌋ := by omega
      have h2 : (j : ℝ) ≤ ((⌊(k : ℝ) * x⌋ : ℤ) : ℝ) := by exact_mod_cast h1
      have h3 : (j : ℝ) ≤ (k : ℝ) * x := h2.trans (Int.floor_le _)
      have h4 : (j : ℝ) ≠ (k : ℝ) * x := fun h => hirr_kx.ne_nat j h.symm
      exact ⟨⟨hj1, by omega⟩, lt_of_le_of_ne h3 h4⟩
  rw [← Finset.sum_filter, hset]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
lemma count_k (x : ℝ) (hx0 : 0 < x) (N j : ℕ)
    (hj1 : 1 ≤ j) (hjm : j ≤ ⌊(N : ℝ) * x⌋.toNat) :
    ∑ k ∈ Finset.Icc 1 N, (if (j : ℝ) < (k : ℝ) * x then (1 : ℝ) else 0)
      = (N : ℝ) - (⌊(j : ℝ) / x⌋ : ℝ) := by
  have hj0 : 0 < j := by omega
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
  have ha_nonneg : (0 : ℤ) ≤ ⌊(j : ℝ) / x⌋ := Int.floor_nonneg.mpr (div_pos hjR hx0).le
  have hNx_nonneg : (0 : ℤ) ≤ ⌊(N : ℝ) * x⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) hx0.le)
  have hjNx : (j : ℝ) ≤ (N : ℝ) * x := by
    have h1 : (j : ℤ) ≤ ⌊(N : ℝ) * x⌋ := by omega
    have h2 : (j : ℝ) ≤ ((⌊(N : ℝ) * x⌋ : ℤ) : ℝ) := by exact_mod_cast h1
    exact h2.trans (Int.floor_le _)
  have haN : ⌊(j : ℝ) / x⌋ ≤ (N : ℤ) := by
    have h := Int.floor_le_floor ((div_le_iff₀ hx0).mpr hjNx)
    rwa [Int.floor_natCast] at h
  have hkey : ∀ k : ℕ, ((j : ℝ) < (k : ℝ) * x ↔ ⌊(j : ℝ) / x⌋ < (k : ℤ)) := by
    intro k
    rw [Int.floor_lt, div_lt_iff₀ hx0]
    norm_cast
  have hset : (Finset.Icc 1 N).filter (fun k : ℕ => (j : ℝ) < (k : ℝ) * x)
      = Finset.Icc (⌊(j : ℝ) / x⌋.toNat + 1) N := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hkey k]
    omega
  rw [← Finset.sum_filter, hset]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have e1 : N + 1 - (⌊(j : ℝ) / x⌋.toNat + 1) = N - ⌊(j : ℝ) / x⌋.toNat := by omega
  have hcast : ((⌊(j : ℝ) / x⌋.toNat : ℕ) : ℝ) = ((⌊(j : ℝ) / x⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg ha_nonneg
  rw [e1, Nat.cast_sub (by omega), hcast]
lemma floor_sum_swap (x : ℝ) (hx0 : 0 < x) (hirr : Irrational x) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (⌊(k : ℝ) * x⌋ : ℝ)
      = ∑ j ∈ Finset.Icc 1 (⌊(N : ℝ) * x⌋.toNat), ((N : ℝ) - (⌊(j : ℝ) / x⌋ : ℝ)) := by
  calc ∑ k ∈ Finset.Icc 1 N, (⌊(k : ℝ) * x⌋ : ℝ)
      = ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (⌊(N : ℝ) * x⌋.toNat),
          (if (j : ℝ) < (k : ℝ) * x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        exact (count_j x hx0 hirr N k hk.1 hk.2).symm
    _ = ∑ j ∈ Finset.Icc 1 (⌊(N : ℝ) * x⌋.toNat), ∑ k ∈ Finset.Icc 1 N,
          (if (j : ℝ) < (k : ℝ) * x then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 (⌊(N : ℝ) * x⌋.toNat), ((N : ℝ) - (⌊(j : ℝ) / x⌋ : ℝ)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact count_k x hx0 N j hj.1 hj.2
lemma reciprocity_assembly (x u Nr mr A T S' SN ST : ℝ) (hx : x ≠ 0)
    (hA : A = x⁻¹ - T) (hm : mr = Nr * x - u)
    (h1 : SN = Nr / 2 - x * (Nr * (Nr + 1)) / 2
        + (mr * Nr - (A * (mr * (mr + 1) / 2) + ST)))
    (h2 : S' = mr / 2 - T * (mr * (mr + 1)) / 2 + ST) :
    SN = -S' + (u * (1 - u) / (2 * x) - u / 2) := by
  subst hA hm h1 h2
  field_simp
  ring
theorem reciprocity (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hirr : Irrational x)
    (N : ℕ) (hN : 1 ≤ N) :
    rotationSum N x =
      -rotationSum (⌊(N : ℝ) * x⌋.toNat) (gaussMap x)
        + Phi x (Int.fract ((N : ℝ) * x)) := by
  obtain ⟨hx0, -⟩ := hx
  have hNx_nonneg : (0 : ℝ) ≤ (N : ℝ) * x := mul_nonneg (Nat.cast_nonneg N) hx0.le
  have hfl_nonneg : (0 : ℤ) ≤ ⌊(N : ℝ) * x⌋ := Int.floor_nonneg.mpr hNx_nonneg
  have hmr : ((⌊(N : ℝ) * x⌋.toNat : ℕ) : ℝ) = ((⌊(N : ℝ) * x⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
  have hmu : ((⌊(N : ℝ) * x⌋.toNat : ℕ) : ℝ) = (N : ℝ) * x - Int.fract ((N : ℝ) * x) := by
    rw [hmr, Int.self_sub_fract]
  have hA : ((⌊x⁻¹⌋ : ℤ) : ℝ) = x⁻¹ - gaussMap x := by
    unfold gaussMap
    rw [Int.self_sub_fract]
  have h1 : rotationSum N x
      = (N : ℝ) / 2 - x * ((N : ℝ) * ((N : ℝ) + 1)) / 2
        + (((⌊(N : ℝ) * x⌋.toNat : ℕ) : ℝ) * (N : ℝ)
          - (((⌊x⁻¹⌋ : ℤ) : ℝ)
              * (((⌊(N : ℝ) * x⌋.toNat : ℕ) : ℝ) * (((⌊(N : ℝ) * x⌋.toNat : ℕ) : ℝ) + 1) / 2)
            + ∑ j ∈ Finset.Icc 1 (⌊(N : ℝ) * x⌋.toNat), (⌊(j : ℝ) * gaussMap x⌋ : ℝ))) := by
    rw [rotationSum_eq_floor_sum N x, floor_sum_swap x hx0 hirr N,
      sum_floor_div_split x (⌊(N : ℝ) * x⌋.toNat) N]
  have h2 := rotationSum_eq_floor_sum (⌊(N : ℝ) * x⌋.toNat) (gaussMap x)
  unfold Phi
  exact reciprocity_assembly x (Int.fract ((N : ℝ) * x)) (N : ℝ)
    ((⌊(N : ℝ) * x⌋.toNat : ℕ) : ℝ) ((⌊x⁻¹⌋ : ℤ) : ℝ) (gaussMap x)
    (rotationSum (⌊(N : ℝ) * x⌋.toNat) (gaussMap x)) (rotationSum N x)
    (∑ j ∈ Finset.Icc 1 (⌊(N : ℝ) * x⌋.toNat), (⌊(j : ℝ) * gaussMap x⌋ : ℝ))
    hx0.ne' hA hmu h1 h2
lemma heightSeq_zero_eq (α : ℝ) (n : ℕ) : heightSeq α n 0 = n := rfl
lemma heightSeq_succ_eq (α : ℝ) (n j : ℕ) :
    heightSeq α n (j + 1) = ⌊(heightSeq α n j : ℝ) * gaussIter α j⌋.toNat := rfl
lemma gaussIter_shift (α : ℝ) (j : ℕ) :
    gaussIter α (j + 1) = gaussIter (gaussMap α) j := by
  unfold gaussIter
  rw [Function.iterate_succ_apply]
lemma heightSeq_shift (α : ℝ) (n : ℕ) (j : ℕ) :
    heightSeq α n (j + 1) = heightSeq (gaussMap α) (heightSeq α n 1) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [heightSeq_succ_eq α n (j + 1), heightSeq_succ_eq (gaussMap α) (heightSeq α n 1) j,
      ih, gaussIter_shift]
lemma carry_shift (α : ℝ) (n : ℕ) (j : ℕ) :
    carry α n (j + 1) = carry (gaussMap α) (heightSeq α n 1) j := by
  unfold carry
  rw [heightSeq_shift, gaussIter_shift]
lemma heightSeq_succ_of_eq_zero (α : ℝ) (n j : ℕ) (h : heightSeq α n j = 0) :
    heightSeq α n (j + 1) = 0 := by
  rw [heightSeq_succ_eq, h]
  simp
lemma heightSeq_succ_lt (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (n j : ℕ) (h : heightSeq α n j ≠ 0) :
    heightSeq α n (j + 1) < heightSeq α n j := by
  have hx := gaussIter_mem_Ioo hα hirr j
  have hNpos : (0 : ℝ) < (heightSeq α n j : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have hlt : (heightSeq α n j : ℝ) * gaussIter α j < (heightSeq α n j : ℝ) :=
    mul_lt_of_lt_one_right hNpos hx.2
  have hfl : ⌊(heightSeq α n j : ℝ) * gaussIter α j⌋ < (heightSeq α n j : ℤ) :=
    Int.floor_lt.mpr (by exact_mod_cast hlt)
  have hnn : (0 : ℤ) ≤ ⌊(heightSeq α n j : ℝ) * gaussIter α j⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hx.1.le)
  rw [heightSeq_succ_eq]
  omega
lemma heightSeq_eq_zero_or_le (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n j : ℕ) :
    heightSeq α n j = 0 ∨ heightSeq α n j + j ≤ n := by
  induction j with
  | zero => right; simp [heightSeq_zero_eq]
  | succ j ih =>
    by_cases h : heightSeq α n j = 0
    · exact Or.inl (heightSeq_succ_of_eq_zero α n j h)
    · rcases ih with h0 | h2
      · exact absurd h0 h
      · have h1 := heightSeq_succ_lt α hα hirr n j h
        right
        omega
lemma heightSeq_self_eq_zero (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n : ℕ) : heightSeq α n n = 0 := by
  rcases heightSeq_eq_zero_or_le α hα hirr n n with h | h
  · exact h
  · omega
lemma stoppingTime_zero (α : ℝ) : stoppingTime α 0 = 0 := by
  have h0 : (0 : ℕ) ∈ {j | heightSeq α 0 j = 0} := heightSeq_zero_eq α 0
  exact Nat.sInf_eq_zero.mpr (Or.inl h0)
lemma stoppingTime_succ_eq (α : ℝ) (_hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n : ℕ) (hn : 1 ≤ n) :
    stoppingTime α n = stoppingTime (gaussMap α) (heightSeq α n 1) + 1 := by
  have hαg : gaussMap α ∈ Ioo (0 : ℝ) 1 := gaussMap_mem_Ioo hirr
  have hirrg : Irrational (gaussMap α) := gaussMap_irrational hirr
  have hne : {j | heightSeq (gaussMap α) (heightSeq α n 1) j = 0}.Nonempty :=
    ⟨heightSeq α n 1, heightSeq_self_eq_zero (gaussMap α) hαg hirrg _⟩
  have hkmem : heightSeq (gaussMap α) (heightSeq α n 1)
      (stoppingTime (gaussMap α) (heightSeq α n 1)) = 0 := Nat.sInf_mem hne
  have hmem : (stoppingTime (gaussMap α) (heightSeq α n 1) + 1) ∈
      {j | heightSeq α n j = 0} := by
    show heightSeq α n _ = 0
    rw [heightSeq_shift]
    exact hkmem
  have hne2 : {j | heightSeq α n j = 0}.Nonempty := ⟨_, hmem⟩
  have h2 : heightSeq α n (sInf {j | heightSeq α n j = 0}) = 0 := Nat.sInf_mem hne2
  have hlt : ∀ i, i < stoppingTime (gaussMap α) (heightSeq α n 1) + 1 →
      heightSeq α n i ≠ 0 := by
    intro i hi
    cases i with
    | zero =>
      rw [heightSeq_zero_eq]
      omega
    | succ i =>
      have hi' : i < stoppingTime (gaussMap α) (heightSeq α n 1) := by omega
      have hnotmem : i ∉ {j | heightSeq (gaussMap α) (heightSeq α n 1) j = 0} :=
        Nat.notMem_of_lt_sInf hi'
      rw [heightSeq_shift]
      exact hnotmem
  have h1 : sInf {j | heightSeq α n j = 0}
      ≤ stoppingTime (gaussMap α) (heightSeq α n 1) + 1 := Nat.sInf_le hmem
  have h3 : stoppingTime (gaussMap α) (heightSeq α n 1) + 1
      ≤ sInf {j | heightSeq α n j = 0} := by
    by_contra hc
    push_neg at hc
    exact hlt _ hc h2
  exact le_antisymm h1 h3
lemma rotationSum_eq_alternating_sum_aux (n : ℕ) :
    ∀ α : ℝ, α ∈ Ioo (0 : ℝ) 1 → Irrational α →
      rotationSum n α =
        ∑ j ∈ Finset.range (stoppingTime α n),
          (-1 : ℝ) ^ j * Phi (gaussIter α j) (carry α n j) := by
  induction n using Nat.strongRecOn with
  | ind n IH =>
    intro α hα hirr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    ·
      rw [stoppingTime_zero]
      unfold rotationSum
      rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) from Finset.Icc_eq_empty (by omega)]
      simp
    ·
      have hn1 : 1 ≤ n := hn
      have hαg : gaussMap α ∈ Ioo (0 : ℝ) 1 := gaussMap_mem_Ioo hirr
      have hirrg : Irrational (gaussMap α) := gaussMap_irrational hirr
      have hm1 : heightSeq α n 1 = ⌊(n : ℝ) * α⌋.toNat := rfl
      have hmlt : heightSeq α n 1 < n := by
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt : (n : ℝ) * α < (n : ℝ) := mul_lt_of_lt_one_right hnpos hα.2
        have hfl : ⌊(n : ℝ) * α⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
        have hnn : (0 : ℤ) ≤ ⌊(n : ℝ) * α⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hα.1.le)
        rw [hm1]
        omega
      have hIH := IH (heightSeq α n 1) hmlt (gaussMap α) hαg hirrg
      have hrec := reciprocity α hα hirr n hn1
      rw [← hm1] at hrec
      have hpt : ∀ j : ℕ,
          (-1 : ℝ) ^ (j + 1) * Phi (gaussIter α (j + 1)) (carry α n (j + 1))
            = -((-1 : ℝ) ^ j * Phi (gaussIter (gaussMap α) j)
                (carry (gaussMap α) (heightSeq α n 1) j)) := by
        intro j
        rw [gaussIter_shift, carry_shift, pow_succ]
        ring
      have hs : ∑ j ∈ Finset.range (stoppingTime (gaussMap α) (heightSeq α n 1)),
            (-1 : ℝ) ^ (j + 1) * Phi (gaussIter α (j + 1)) (carry α n (j + 1))
          = ∑ j ∈ Finset.range (stoppingTime (gaussMap α) (heightSeq α n 1)),
            -((-1 : ℝ) ^ j * Phi (gaussIter (gaussMap α) j)
              (carry (gaussMap α) (heightSeq α n 1) j)) :=
        Finset.sum_congr rfl fun j _ => hpt j
      rw [stoppingTime_succ_eq α hα hirr n hn1]
      simp only [Finset.sum_range_succ']
      rw [hs, Finset.sum_neg_distrib, ← hIH, hrec]
      simp [carry, heightSeq_zero_eq]
theorem rotationSum_eq_alternating_sum (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n : ℕ) (hn : 1 ≤ n) :
    rotationSum n α =
      ∑ j ∈ Finset.range (stoppingTime α n),
        (-1 : ℝ) ^ j * Phi (gaussIter α j) (carry α n j) :=
  rotationSum_eq_alternating_sum_aux n α hα hirr
lemma heightError_zero_eqD (α : ℝ) (n : ℕ) : heightError α n 0 = 0 := rfl
lemma heightError_succ_eqD (α : ℝ) (n j : ℕ) :
    heightError α n (j + 1) = (n : ℝ) * betaProd α j - (heightSeq α n (j + 1) : ℝ) := rfl
lemma betaProd_zero_eqD (α : ℝ) : betaProd α 0 = gaussIter α 0 := by
  unfold betaProd
  rw [Finset.prod_range_one]
lemma betaProd_succD (α : ℝ) (j : ℕ) :
    betaProd α (j + 1) = betaProd α j * gaussIter α (j + 1) := by
  unfold betaProd
  rw [Finset.prod_range_succ]
lemma heightSeq_cast_succD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (n j : ℕ) :
    ((heightSeq α n (j + 1) : ℕ) : ℝ)
      = (heightSeq α n j : ℝ) * gaussIter α j - carry α n j := by
  have hx := gaussIter_mem_Ioo hα hirr j
  have hnn : (0 : ℤ) ≤ ⌊(heightSeq α n j : ℝ) * gaussIter α j⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hx.1.le)
  rw [heightSeq_succ_eq]
  have hc : ((⌊(heightSeq α n j : ℝ) * gaussIter α j⌋.toNat : ℕ) : ℝ)
      = ((⌊(heightSeq α n j : ℝ) * gaussIter α j⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hc]
  unfold carry Int.fract
  ring
lemma heightError_recD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (n j : ℕ) :
    heightError α n (j + 1) = gaussIter α j * heightError α n j + carry α n j := by
  cases j with
  | zero =>
    rw [heightError_succ_eqD α n 0, heightError_zero_eqD,
      heightSeq_cast_succD α hα hirr n 0, heightSeq_zero_eq, betaProd_zero_eqD]
    ring
  | succ k =>
    rw [heightError_succ_eqD α n (k + 1), heightError_succ_eqD α n k,
      heightSeq_cast_succD α hα hirr n (k + 1), betaProd_succD α k]
    ring
lemma heightError_nonnegD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (n j : ℕ) :
    0 ≤ heightError α n j := by
  induction j with
  | zero => simp [heightError_zero_eqD]
  | succ j ih =>
    rw [heightError_recD α hα hirr n j]
    have hx := gaussIter_mem_Ioo hα hirr j
    have hu : 0 ≤ carry α n j := by
      unfold carry
      exact Int.fract_nonneg _
    have := mul_nonneg hx.1.le ih
    linarith
private def consecProdD (α : ℝ) (r ℓ : ℕ) : ℝ := ∏ k ∈ Finset.range ℓ, gaussIter α (r + k)
lemma consecProdD_zeroD (α : ℝ) (r : ℕ) : consecProdD α r 0 = 1 := by
  unfold consecProdD
  rw [Finset.range_zero, Finset.prod_empty]
lemma consecProdD_succD (α : ℝ) (r ℓ : ℕ) :
    consecProdD α r (ℓ + 1) = consecProdD α r ℓ * gaussIter α (r + ℓ) := by
  unfold consecProdD
  rw [Finset.prod_range_succ]
lemma consecProdD_nonnegD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (r ℓ : ℕ) :
    0 ≤ consecProdD α r ℓ := by
  unfold consecProdD
  exact Finset.prod_nonneg fun k _ => (gaussIter_mem_Ioo hα hirr _).1.le
lemma gauss_step_leD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (k : ℕ) :
    gaussIter α k * (1 + gaussIter α (k + 1)) ≤ 1 := by
  have hx := gaussIter_mem_Ioo hα hirr k
  have hd : (1 : ℝ) ≤ (digit α k : ℝ) := by
    exact_mod_cast one_le_digit hα hirr k
  have hinv := inv_gaussIter_eq hα hirr k
  have h1 : (1 : ℝ) + gaussIter α (k + 1) ≤ (gaussIter α k)⁻¹ := by
    rw [hinv]; linarith
  calc gaussIter α k * (1 + gaussIter α (k + 1))
      ≤ gaussIter α k * (gaussIter α k)⁻¹ := mul_le_mul_of_nonneg_left h1 hx.1.le
    _ = 1 := mul_inv_cancel₀ hx.1.ne'
lemma fib_consecProdD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (r ℓ : ℕ) :
    (Nat.fib (ℓ + 1) : ℝ) * consecProdD α r ℓ
      + (Nat.fib ℓ : ℝ) * consecProdD α r (ℓ + 1) ≤ 1 := by
  induction ℓ with
  | zero =>
    rw [consecProdD_zeroD]
    norm_num
  | succ ℓ ih =>
    have hA : 0 ≤ consecProdD α r ℓ := consecProdD_nonnegD α hα hirr r ℓ
    have hfib1 : (0 : ℝ) ≤ (Nat.fib (ℓ + 1) : ℝ) := Nat.cast_nonneg _
    have hkey : gaussIter α (r + ℓ) * (1 + gaussIter α (r + ℓ + 1)) ≤ 1 :=
      gauss_step_leD α hα hirr (r + ℓ)
    have h1 : (Nat.fib (ℓ + 1) : ℝ)
          * (consecProdD α r ℓ * (gaussIter α (r + ℓ) * (1 + gaussIter α (r + ℓ + 1))))
        ≤ (Nat.fib (ℓ + 1) : ℝ) * (consecProdD α r ℓ * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey hA) hfib1
    have hcast : ((Nat.fib (ℓ + 1 + 1) : ℕ) : ℝ)
        = (Nat.fib ℓ : ℝ) + (Nat.fib (ℓ + 1) : ℝ) := by
      have h2 : Nat.fib (ℓ + 1 + 1) = Nat.fib ℓ + Nat.fib (ℓ + 1) := Nat.fib_add_two
      rw [h2]
      push_cast
      ring
    rw [consecProdD_succD α r ℓ] at ih
    rw [consecProdD_succD α r (ℓ + 1), consecProdD_succD α r ℓ, ← Nat.add_assoc r ℓ 1, hcast]
    linarith
lemma consecProdD_le_inv_fibD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (r ℓ : ℕ) :
    consecProdD α r ℓ ≤ ((Nat.fib (ℓ + 1) : ℝ))⁻¹ := by
  have h := fib_consecProdD α hα hirr r ℓ
  have h2 : 0 ≤ (Nat.fib ℓ : ℝ) * consecProdD α r (ℓ + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (consecProdD_nonnegD α hα hirr r (ℓ + 1))
  have hpos : (0 : ℝ) < (Nat.fib (ℓ + 1) : ℝ) := by
    have : 0 < Nat.fib (ℓ + 1) := Nat.fib_pos.mpr (Nat.succ_pos ℓ)
    exact_mod_cast this
  rw [← one_div, le_div_iff₀ hpos]
  linarith
lemma fib_ge_powD (ℓ : ℕ) :
    ((3 : ℝ) / 2) ^ ℓ ≤ (Nat.fib (ℓ + 2) : ℝ)
      ∧ ((3 : ℝ) / 2) ^ (ℓ + 1) ≤ (Nat.fib (ℓ + 3) : ℝ) := by
  induction ℓ with
  | zero =>
    have h3 : Nat.fib 3 = 2 := rfl
    refine ⟨by norm_num, by norm_num [h3]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have hcast : ((Nat.fib (k + 1 + 3) : ℕ) : ℝ)
        = ((Nat.fib (k + 2) : ℕ) : ℝ) + ((Nat.fib (k + 3) : ℕ) : ℝ) := by
      have hf : Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      rw [hf]
      push_cast
      ring
    have hp : (0 : ℝ) < ((3 : ℝ) / 2) ^ k := by positivity
    have e1 : ((3 : ℝ) / 2) ^ (k + 1) = ((3 : ℝ) / 2) ^ k * (3 / 2) := by rw [pow_succ]
    have e2 : ((3 : ℝ) / 2) ^ (k + 1 + 1) = ((3 : ℝ) / 2) ^ k * (3 / 2) * (3 / 2) := by
      rw [pow_succ, pow_succ]
    rw [e1] at h2
    rw [hcast, e2]
    linarith
lemma fib_succ_geD (ℓ : ℕ) : (2 / 3 : ℝ) * ((3 : ℝ) / 2) ^ ℓ ≤ (Nat.fib (ℓ + 1) : ℝ) := by
  cases ℓ with
  | zero => norm_num
  | succ k =>
    have h := (fib_ge_powD k).1
    have e : ((Nat.fib (k + 1 + 1) : ℕ) : ℝ) = ((Nat.fib (k + 2) : ℕ) : ℝ) := rfl
    have e2 : (2 / 3 : ℝ) * ((3 : ℝ) / 2) ^ (k + 1) = ((3 : ℝ) / 2) ^ k := by
      rw [pow_succ]; ring
    rw [e, e2]
    exact h
lemma inv_fib_le_geomD (ℓ : ℕ) :
    ((Nat.fib (ℓ + 1) : ℝ))⁻¹ ≤ (3 / 2 : ℝ) * ((2 : ℝ) / 3) ^ ℓ := by
  have hpos : (0 : ℝ) < (Nat.fib (ℓ + 1) : ℝ) := by
    have : 0 < Nat.fib (ℓ + 1) := Nat.fib_pos.mpr (Nat.succ_pos ℓ)
    exact_mod_cast this
  have hg : (0 : ℝ) < (3 / 2 : ℝ) * ((2 : ℝ) / 3) ^ ℓ := by positivity
  have hlb := fib_succ_geD ℓ
  have hmul := mul_le_mul_of_nonneg_right hlb hg.le
  have hone : ((2 : ℝ) / 3 * ((3 : ℝ) / 2) ^ ℓ) * ((3 / 2 : ℝ) * ((2 : ℝ) / 3) ^ ℓ) = 1 := by
    rw [show ((2 : ℝ) / 3 * ((3 : ℝ) / 2) ^ ℓ) * ((3 / 2 : ℝ) * ((2 : ℝ) / 3) ^ ℓ)
        = ((2 : ℝ) / 3 * (3 / 2 : ℝ)) * (((3 : ℝ) / 2) ^ ℓ * ((2 : ℝ) / 3) ^ ℓ) from by ring,
      ← mul_pow]
    norm_num
  rw [← one_div, div_le_iff₀ hpos]
  nlinarith [hmul, hone]
lemma summable_inv_fibD : Summable (fun ℓ : ℕ => ((Nat.fib (ℓ + 1) : ℝ))⁻¹) := by
  refine Summable.of_nonneg_of_le (f := fun ℓ : ℕ => (3 / 2 : ℝ) * ((2 : ℝ) / 3) ^ ℓ)
    (fun b => ?_) (fun b => inv_fib_le_geomD b) ?_
  · positivity
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
lemma partial_le_EstarD (m : ℕ) :
    ∑ ℓ ∈ Finset.range m, ((Nat.fib (ℓ + 1) : ℝ))⁻¹ ≤ Estar := by
  unfold Estar
  exact Summable.sum_le_tsum (Finset.range m) (fun i _ => by positivity) summable_inv_fibD
lemma heightError_eq_sumD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (n m : ℕ) :
    heightError α n m
      = ∑ i ∈ Finset.range m,
          (∏ k ∈ Finset.Ico (i + 1) m, gaussIter α k) * carry α n i := by
  induction m with
  | zero => simp [heightError_zero_eqD]
  | succ m ih =>
    rw [heightError_recD α hα hirr n m, ih, Finset.sum_range_succ, Finset.mul_sum]
    have hlast : (∏ k ∈ Finset.Ico (m + 1) (m + 1), gaussIter α k) * carry α n m
        = carry α n m := by simp
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Finset.prod_Ico_succ_top (show i + 1 ≤ m by omega)]
    ring
lemma heightError_le_partialD (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (n m : ℕ) :
    heightError α n m ≤ ∑ ℓ ∈ Finset.range m, ((Nat.fib (ℓ + 1) : ℝ))⁻¹ := by
  rw [heightError_eq_sumD α hα hirr n m]
  have step : ∀ i ∈ Finset.range m,
      (∏ k ∈ Finset.Ico (i + 1) m, gaussIter α k) * carry α n i
        ≤ ((Nat.fib (m - i) : ℝ))⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hprod_eq : (∏ k ∈ Finset.Ico (i + 1) m, gaussIter α k)
        = consecProdD α (i + 1) (m - (i + 1)) := by
      rw [Finset.prod_Ico_eq_prod_range]
      rfl
    have hb : consecProdD α (i + 1) (m - (i + 1))
        ≤ ((Nat.fib (m - (i + 1) + 1) : ℝ))⁻¹ :=
      consecProdD_le_inv_fibD α hα hirr (i + 1) (m - (i + 1))
    have hidx : m - (i + 1) + 1 = m - i := by omega
    rw [hidx] at hb
    have hnn : 0 ≤ (∏ k ∈ Finset.Ico (i + 1) m, gaussIter α k) :=
      Finset.prod_nonneg fun k _ => (gaussIter_mem_Ioo hα hirr k).1.le
    have hu1 : carry α n i ≤ 1 := by
      unfold carry
      exact (Int.fract_lt_one _).le
    calc (∏ k ∈ Finset.Ico (i + 1) m, gaussIter α k) * carry α n i
        ≤ (∏ k ∈ Finset.Ico (i + 1) m, gaussIter α k) * 1 :=
          mul_le_mul_of_nonneg_left hu1 hnn
      _ = consecProdD α (i + 1) (m - (i + 1)) := by rw [mul_one, hprod_eq]
      _ ≤ ((Nat.fib (m - i) : ℝ))⁻¹ := hb
  calc ∑ i ∈ Finset.range m, (∏ k ∈ Finset.Ico (i + 1) m, gaussIter α k) * carry α n i
      ≤ ∑ i ∈ Finset.range m, ((Nat.fib (m - i) : ℝ))⁻¹ := Finset.sum_le_sum step
    _ = ∑ i ∈ Finset.range m, ((Nat.fib (m - 1 - i + 1) : ℝ))⁻¹ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have h : m - i = m - 1 - i + 1 := by omega
        rw [h]
    _ = ∑ ℓ ∈ Finset.range m, ((Nat.fib (ℓ + 1) : ℝ))⁻¹ :=
        Finset.sum_range_reflect (fun ℓ => ((Nat.fib (ℓ + 1) : ℝ))⁻¹) m
theorem heightError_mem_Icc (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n j : ℕ) :
    heightError α n j ∈ Icc (0 : ℝ) Estar :=
  Set.mem_Icc.mpr
    ⟨heightError_nonnegD α hα hirr n j,
      le_trans (heightError_le_partialD α hα hirr n j) (partial_le_EstarD j)⟩
lemma W_nonneg (t : ℝ) : 0 ≤ W t := by
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  have h3 : 0 ≤ Int.fract t * (1 - Int.fract t) := mul_nonneg h1 (by linarith)
  unfold W
  linarith
lemma W_le_eighth (t : ℝ) : W t ≤ 1 / 8 := by
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  unfold W
  nlinarith [sq_nonneg (Int.fract t - 1 / 2)]
lemma W_add_int (t : ℝ) (k : ℤ) : W (t + (k : ℝ)) = W t := by
  unfold W
  rw [Int.fract_add_intCast]
lemma W_eq_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : W s = s * (1 - s) / 2 := by
  unfold W
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
lemma W_shift_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {d : ℝ} (hd : |d| < 1 / 4) :
    |W (s + d) - W s| ≤ |d| / 2 := by
  have hd1 : -(1 / 4 : ℝ) < d := (abs_lt.mp hd).1
  have hd2 : d < 1 / 4 := (abs_lt.mp hd).2
  have hWs : W s = s * (1 - s) / 2 := W_eq_of_mem hs0 hs1
  rcases lt_or_ge (s + d) 0 with hneg | hnn'
  ·
    have hd0 : d < 0 := by linarith
    have he0 : (0 : ℝ) ≤ s + d + 1 := by linarith
    have he1 : s + d + 1 < 1 := by linarith
    have h2 : W (s + d) = W (s + d + 1) := by
      have h3 : s + d + 1 = (s + d) + ((1 : ℤ) : ℝ) := by push_cast; ring
      rw [h3, W_add_int]
    have hW : W (s + d) = (s + d + 1) * (1 - (s + d + 1)) / 2 := by
      rw [h2]; exact W_eq_of_mem he0 he1
    have hA1 : 0 ≤ W (s + d) := W_nonneg _
    have hA2 : W (s + d) ≤ -d / 2 := by rw [hW]; nlinarith [sq_nonneg (s + d)]
    have hB1 : 0 ≤ W s := W_nonneg _
    have hB2 : W s ≤ -d / 2 := by rw [hWs]; nlinarith [sq_nonneg s]
    rw [abs_of_neg hd0, abs_le]
    constructor <;> linarith
  · have hnn : (0 : ℝ) ≤ s + d := hnn'
    rcases lt_or_ge (s + d) 1 with hlt | hge
    ·
      have hW : W (s + d) = (s + d) * (1 - (s + d)) / 2 := W_eq_of_mem hnn hlt
      rw [hW, hWs]
      rcases lt_or_ge d 0 with hd0 | hd0'
      · have hdn : (0 : ℝ) ≤ -d := by linarith
        rw [abs_of_neg hd0, abs_le]
        refine ⟨?_, ?_⟩
        · nlinarith [mul_nonneg hdn (show (0:ℝ) ≤ 2 * s + d by linarith)]
        · nlinarith [mul_nonneg hdn (show (0:ℝ) ≤ 2 - 2 * s - d by linarith)]
      · have hd0 : (0 : ℝ) ≤ d := hd0'
        rw [abs_of_nonneg hd0, abs_le]
        refine ⟨?_, ?_⟩
        · nlinarith [mul_nonneg hd0 (show (0:ℝ) ≤ 2 - 2 * s - d by linarith)]
        · nlinarith [mul_nonneg hd0 (show (0:ℝ) ≤ 2 * s + d by linarith)]
    ·
      have hd0 : 0 < d := by linarith
      have he0 : (0 : ℝ) ≤ s + d - 1 := by linarith
      have he1 : s + d - 1 < 1 := by linarith
      have h2 : W (s + d) = W (s + d - 1) := by
        have h3 : s + d - 1 = (s + d) + ((-1 : ℤ) : ℝ) := by push_cast; ring
        rw [h3, W_add_int]
      have hW : W (s + d) = (s + d - 1) * (1 - (s + d - 1)) / 2 := by
        rw [h2]; exact W_eq_of_mem he0 he1
      have hA1 : 0 ≤ W (s + d) := W_nonneg _
      have hA2 : W (s + d) ≤ d / 2 := by rw [hW]; nlinarith [sq_nonneg (s + d - 1)]
      have hB1 : 0 ≤ W s := W_nonneg _
      have hB2 : W s ≤ d / 2 := by rw [hWs]; nlinarith [sq_nonneg (1 - s)]
      rw [abs_of_pos hd0, abs_le]
      constructor <;> linarith
lemma W_sub_le (b d : ℝ) : |W (b + d) - W b| ≤ |d| / 2 := by
  rcases lt_or_ge |d| (1 / 4 : ℝ) with hd | hd
  · have hs0 : 0 ≤ Int.fract b := Int.fract_nonneg b
    have hs1 : Int.fract b < 1 := Int.fract_lt_one b
    have hb : W b = W (Int.fract b) := by
      unfold W
      rw [Int.fract_fract]
    have hbd : W (b + d) = W (Int.fract b + d) := by
      have h : Int.fract b + d = (b + d) + ((-⌊b⌋ : ℤ) : ℝ) := by
        unfold Int.fract
        push_cast
        ring
      rw [h, W_add_int]
    rw [hb, hbd]
    exact W_shift_le hs0 hs1 hd
  · have h1 := W_nonneg (b + d)
    have h2 := W_le_eighth (b + d)
    have h3 := W_nonneg b
    have h4 := W_le_eighth b
    have hd' : (1 / 4 : ℝ) ≤ |d| := hd
    rw [abs_le]
    constructor <;> linarith
lemma carry_nonneg (α : ℝ) (n j : ℕ) : 0 ≤ carry α n j := Int.fract_nonneg _
lemma carry_lt_one (α : ℝ) (n j : ℕ) : carry α n j < 1 := Int.fract_lt_one _
lemma nat_floor_fract (y : ℝ) (hy : 0 ≤ y) :
    ((⌊y⌋.toNat : ℕ) : ℝ) + Int.fract y = y := by
  have h : (0 : ℤ) ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy
  have hc : ((⌊y⌋.toNat : ℕ) : ℝ) = ((⌊y⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h
  rw [hc]
  exact Int.floor_add_fract y
lemma betaProd_zero (α : ℝ) : betaProd α 0 = gaussIter α 0 := by
  unfold betaProd
  simp
lemma betaProd_succ (α : ℝ) (j : ℕ) :
    betaProd α (j + 1) = betaProd α j * gaussIter α (j + 1) := by
  unfold betaProd
  rw [Finset.prod_range_succ]
lemma heightError_zero_eq (α : ℝ) (n : ℕ) : heightError α n 0 = 0 := rfl
lemma heightError_succ_eq (α : ℝ) (n j : ℕ) :
    heightError α n (j + 1)
      = (n : ℝ) * betaProd α j - (heightSeq α n (j + 1) : ℝ) := rfl
lemma height_step (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (n j : ℕ) :
    (heightSeq α n j : ℝ) * gaussIter α j
      = (heightSeq α n (j + 1) : ℝ) + carry α n j := by
  have hx := gaussIter_mem_Ioo hα hirr j
  have hy : (0 : ℝ) ≤ (heightSeq α n j : ℝ) * gaussIter α j :=
    mul_nonneg (Nat.cast_nonneg _) hx.1.le
  unfold carry
  rw [heightSeq_succ_eq]
  exact (nat_floor_fract _ hy).symm
lemma key_ten (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (n j : ℕ) :
    (n : ℝ) * betaProd α j
      = (heightSeq α n (j + 1) : ℝ) + carry α n j
        + gaussIter α j * heightError α n j := by
  cases j with
  | zero =>
    have h := height_step α hα hirr n 0
    rw [heightSeq_zero_eq] at h
    rw [betaProd_zero, heightError_zero_eq]
    linear_combination h
  | succ j =>
    have h := height_step α hα hirr n (j + 1)
    rw [betaProd_succ, heightError_succ_eq]
    linear_combination h
lemma theta_eq (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (n j : ℕ) :
    theta α n j = Int.fract (carry α n j + gaussIter α j * heightError α n j) := by
  unfold theta
  refine Int.fract_eq_fract.mpr ⟨(heightSeq α n (j + 1) : ℤ), ?_⟩
  rw [key_ten α hα hirr n j]
  push_cast
  ring
lemma carry_sub_theta (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (n j : ℕ) :
    ∃ k : ℤ, carry α n j
      = theta α n j + -(gaussIter α j * heightError α n j) + (k : ℝ) := by
  refine ⟨⌊carry α n j + gaussIter α j * heightError α n j⌋, ?_⟩
  rw [theta_eq α hα hirr n j]
  unfold Int.fract
  ring
lemma W_carry_sub_W_theta (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n j : ℕ) :
    |W (carry α n j) - W (theta α n j)|
      ≤ |gaussIter α j * heightError α n j| / 2 := by
  obtain ⟨k, hk⟩ := carry_sub_theta α hα hirr n j
  have h1 : W (carry α n j)
      = W (theta α n j + -(gaussIter α j * heightError α n j)) := by
    rw [hk, W_add_int]
  rw [h1]
  have h2 := W_sub_le (theta α n j) (-(gaussIter α j * heightError α n j))
  rwa [abs_neg] at h2
lemma principal_bound (x x' u θ a E Es : ℝ)
    (hx : 0 < x) (hx'0 : 0 < x') (hx'1 : x' < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (ha : 0 ≤ a)
    (hinv : x⁻¹ = a + x')
    (hE0 : 0 ≤ E) (hEs : E ≤ Es)
    (hWu : W u = u * (1 - u) / 2)
    (hd : |W u - W θ| ≤ x * E / 2) :
    |Phi x u - a * W θ| ≤ Es / 2 + 5 / 8 := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have ha' : a = x⁻¹ - x' := by linarith
  have hax_eq : a * x = 1 - x' * x := by
    rw [ha', sub_mul, inv_mul_cancel₀ hxne]
  have hax : a * x ≤ 1 := by linarith [mul_pos hx'0 hx]
  have h1 : u * (1 - u) / (2 * x) = u * (1 - u) / 2 * x⁻¹ := by
    rw [← div_div, div_eq_mul_inv]
  have hPhi : Phi x u = W u * (a + x') - u / 2 := by
    unfold Phi
    rw [h1, hWu, ← hinv]
  have hdec : Phi x u - a * W θ = a * (W u - W θ) + x' * W u - u / 2 := by
    rw [hPhi]; ring
  have hWu0 : 0 ≤ W u := W_nonneg u
  have hWu8 : W u ≤ 1 / 8 := W_le_eighth u
  have hA : |a * (W u - W θ)| ≤ Es / 2 := by
    rw [abs_mul, abs_of_nonneg ha]
    have s1 : a * |W u - W θ| ≤ a * (x * E / 2) := mul_le_mul_of_nonneg_left hd ha
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - a * x by linarith) hE0]
  have hB : |x' * W u| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg hx'0.le, abs_of_nonneg hWu0]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - x' by linarith) hWu0]
  have hC : |u / 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ u / 2)]
    linarith
  obtain ⟨ha1, ha2⟩ := abs_le.mp hA
  obtain ⟨hb1, hb2⟩ := abs_le.mp hB
  obtain ⟨hc1, hc2⟩ := abs_le.mp hC
  rw [hdec, abs_le]
  constructor <;> linarith
theorem principal_term (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n j : ℕ) :
    |Phi (gaussIter α j) (carry α n j) - (digit α j : ℝ) * W (theta α n j)|
      ≤ Czero := by
  have hx := gaussIter_mem_Ioo hα hirr j
  have hx' := gaussIter_mem_Ioo hα hirr (j + 1)
  have hu0 := carry_nonneg α n j
  have hu1 := carry_lt_one α n j
  have hE := heightError_mem_Icc α hα hirr n j
  have hd : |W (carry α n j) - W (theta α n j)|
      ≤ gaussIter α j * heightError α n j / 2 := by
    have h := W_carry_sub_W_theta α hα hirr n j
    rwa [abs_of_nonneg (mul_nonneg hx.1.le hE.1)] at h
  have hmain := principal_bound (gaussIter α j) (gaussIter α (j + 1))
    (carry α n j) (theta α n j) (digit α j : ℝ) (heightError α n j) Estar
    hx.1 hx'.1 hx'.2 hu0 hu1 (Nat.cast_nonneg _)
    (inv_gaussIter_eq hα hirr j) hE.1 hE.2 (W_eq_of_mem hu0 hu1) hd
  have hCz : Czero = Estar / 2 + 5 / 8 := rfl
  rw [hCz]
  exact hmain
end
private def denom (α : ℝ) : ℕ → ℕ
  | 0 => 1
  | 1 => digit α 0
  | j + 2 => digit α (j + 1) * denom α (j + 1) + denom α j
section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace CF
private def unitClamp (x : ℝ) : ℝ := max 0 (min x 1)
theorem unitClamp_nonneg (x : ℝ) : 0 ≤ unitClamp x := by
  exact le_max_left _ _
theorem unitClamp_mono : Monotone unitClamp := by
  intro x y hxy
  unfold unitClamp
  exact max_le_max_left 0 (min_le_min_right 1 hxy)
theorem unitClamp_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitClamp x = x := by
  simp [unitClamp, hx.1, hx.2]
theorem unitClamp_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) :
    unitClamp x = 0 := by
  simp [unitClamp, hx]
theorem unitClamp_eq_one_of_le {x : ℝ} (hx : 1 ≤ x) :
    unitClamp x = 1 := by
  simp [unitClamp, hx]
private def gaussCDF (x : ℝ) : ℝ :=
  Real.log (1 + unitClamp x) / Real.log 2
theorem continuous_gaussCDF : Continuous gaussCDF := by
  unfold gaussCDF
  have hc : Continuous (fun x : ℝ ↦ 1 + unitClamp x) := by
    unfold unitClamp
    fun_prop
  exact (hc.log (fun x ↦ ne_of_gt (by
    linarith [unitClamp_nonneg x]))).div_const _
theorem gaussCDF_mono : Monotone gaussCDF := by
  intro x y hxy
  have hclamp : unitClamp x ≤ unitClamp y := unitClamp_mono hxy
  have hxpos : 0 < 1 + unitClamp x := by
    linarith [unitClamp_nonneg x]
  have hypos : 0 < 1 + unitClamp y := by
    linarith [unitClamp_nonneg y]
  have hlog : Real.log (1 + unitClamp x) ≤
      Real.log (1 + unitClamp y) := by
    exact (Real.strictMonoOn_log.le_iff_le
      (a := 1 + unitClamp x) (b := 1 + unitClamp y) hxpos hypos).mpr
        (by linarith)
  exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
private def gaussStieltjes : StieltjesFunction ℝ where
  toFun := gaussCDF
  mono' := gaussCDF_mono
  right_continuous' := fun _ ↦ continuous_gaussCDF.continuousWithinAt
theorem gaussCDF_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) :
    gaussCDF x = 0 := by
  rw [gaussCDF, unitClamp_eq_zero_of_le hx]
  simp
theorem gaussCDF_eq_one_of_le {x : ℝ} (hx : 1 ≤ x) :
    gaussCDF x = 1 := by
  rw [gaussCDF, unitClamp_eq_one_of_le hx]
  norm_num
theorem tendsto_gaussCDF_atBot : Tendsto gaussCDF atBot (nhds 0) := by
  have h : gaussCDF =ᶠ[atBot] fun _ ↦ 0 := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact gaussCDF_eq_zero_of_le hx
  rw [tendsto_congr' h]
  exact tendsto_const_nhds
theorem tendsto_gaussCDF_atTop : Tendsto gaussCDF atTop (nhds 1) := by
  have h : gaussCDF =ᶠ[atTop] fun _ ↦ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact gaussCDF_eq_one_of_le hx
  rw [tendsto_congr' h]
  exact tendsto_const_nhds
private def gaussMeasure : Measure ℝ := gaussStieltjes.measure
private instance gaussMeasure_isProbabilityMeasure : IsProbabilityMeasure gaussMeasure where
  measure_univ := by
    rw [gaussMeasure, gaussStieltjes.measure_univ
      tendsto_gaussCDF_atBot tendsto_gaussCDF_atTop]
    norm_num
theorem gaussMeasure_real_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ioc a b) =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hdiff : 0 ≤ gaussCDF b - gaussCDF a :=
    sub_nonneg.mpr (gaussCDF_mono hab)
  rw [measureReal_def, gaussMeasure, gaussStieltjes.measure_Ioc,
    show ((gaussStieltjes : ℝ → ℝ) b - (gaussStieltjes : ℝ → ℝ) a) =
      gaussCDF b - gaussCDF a by rfl,
    ENNReal.toReal_ofReal hdiff]
  rw [gaussCDF, gaussCDF, unitClamp_eq_of_mem_Icc haI,
    unitClamp_eq_of_mem_Icc hbI]
  ring
private def firstDigitCylinder (q : ℕ) : Set ℝ :=
  Ioc (1 / ((q + 1 : ℕ) : ℝ)) (1 / (q : ℝ))
private def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹
private def gaussFirstDigit (x : ℝ) : ℤ := ⌊x⁻¹⌋
private def gaussInverseBranch (q : ℕ) (y : ℝ) : ℝ :=
  1 / ((q : ℝ) + y)
theorem measurable_gaussMap : Measurable gaussMap := by
  exact measurable_inv.fract
theorem gaussFirstDigit_eq_iff_mem_firstDigitCylinder
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussFirstDigit x = (q : ℤ) ↔ x ∈ firstDigitCylinder q := by
  have hx0 : 0 < x := hx.1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1R : (0 : ℝ) < (q + 1 : ℕ) := by positivity
  rw [gaussFirstDigit, Int.floor_eq_iff]
  constructor
  · rintro ⟨hl, hu⟩
    rw [firstDigitCylinder]
    constructor
    · apply (one_div_lt hq1R hx0).2
      simpa only [one_div, Nat.cast_add, Nat.cast_one, Int.cast_natCast] using hu
    · apply (le_one_div hx0 hqR).2
      simpa only [one_div, Int.cast_natCast] using hl
  · rintro ⟨hl, hu⟩
    constructor
    · have h := (le_one_div hx0 hqR).1 hu
      simpa only [one_div, Int.cast_natCast] using h
    · have h := (one_div_lt hq1R hx0).1 hl
      simpa only [one_div, Nat.cast_add, Nat.cast_one, Int.cast_natCast] using h
theorem firstDigitCylinder_subset_unit (q : ℕ) (hq : 0 < q) :
    firstDigitCylinder q ⊆ Ioc (0 : ℝ) 1 := by
  intro x hx
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq_one : (1 : ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((q + 1 : ℕ) : ℝ)) hx.1.le
  · exact hx.2.trans ((div_le_one hqR).2 hq_one)
theorem gaussInverseBranch_mem_firstDigitCylinder
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q y ∈ firstDigitCylinder q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) + y := add_pos_of_pos_of_nonneg hqR hy.1
  rw [gaussInverseBranch, firstDigitCylinder]
  constructor
  · apply one_div_lt_one_div_of_lt hden
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith [hy.2]
  · exact one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hy.1)
theorem gaussMap_gaussInverseBranch
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussMap (gaussInverseBranch q y) = y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : (q : ℝ) + y ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hqR hy.1)
  rw [gaussMap, gaussInverseBranch]
  simp only [one_div, inv_inv]
  rw [Int.fract_natCast_add]
  exact Int.fract_eq_self.mpr hy
theorem gaussInverseBranch_gaussMap
    {x : ℝ} {q : ℕ} (hq : 0 < q) (hx : x ∈ firstDigitCylinder q) :
    gaussInverseBranch q (gaussMap x) = x := by
  have hxunit := firstDigitCylinder_subset_unit q hq hx
  have hdigit :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit q hq).2 hx
  have hxne : x ≠ 0 := ne_of_gt hxunit.1
  change ⌊x⁻¹⌋ = (q : ℤ) at hdigit
  unfold gaussInverseBranch gaussMap
  rw [Int.fract, hdigit]
  norm_num only [Int.cast_natCast]
  field_simp
  ring
theorem gaussMap_preimage_inter_firstDigitCylinder
    (s : Set ℝ) (q : ℕ) (hq : 0 < q) :
    gaussMap ⁻¹' s ∩ firstDigitCylinder q =
      gaussInverseBranch q '' (s ∩ Ico (0 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨hxs, hxcyl⟩
    refine ⟨gaussMap x, ⟨hxs, Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    exact gaussInverseBranch_gaussMap hq hxcyl
  · rintro ⟨y, ⟨hys, hyunit⟩, rfl⟩
    exact ⟨by simpa [gaussMap_gaussInverseBranch hyunit q hq] using hys,
      gaussInverseBranch_mem_firstDigitCylinder hyunit q hq⟩
theorem strictAntiOn_gaussInverseBranch (q : ℕ) (hq : 0 < q) :
    StrictAntiOn (gaussInverseBranch q) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  unfold gaussInverseBranch
  apply one_div_lt_one_div_of_lt
  · exact add_pos_of_pos_of_nonneg hqR ha.1
  · linarith
theorem gaussInverseBranch_image_Ioc
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q '' Ioc a b =
      Ico (gaussInverseBranch q b) (gaussInverseBranch q a) := by
  have hanti := strictAntiOn_gaussInverseBranch q hq
  have hab_unit : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨ha.trans hy.1, hy.2.trans hb.le⟩
  apply le_antisymm
  · exact (hanti.mono hab_unit).image_Ioc_subset
  · intro x hx
    have ha_unit : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb.le⟩
    have hb_unit : b ∈ Ico (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
    have hb_cyl := gaussInverseBranch_mem_firstDigitCylinder hb_unit q hq
    have hba : gaussInverseBranch q a ≤ gaussInverseBranch q 0 :=
      hanti.antitoneOn (by simp) ha_unit ha
    have hba' : gaussInverseBranch q a ≤ 1 / (q : ℝ) := by
      simpa [gaussInverseBranch] using hba
    have hxcyl : x ∈ firstDigitCylinder q := by
      rw [firstDigitCylinder] at hb_cyl ⊢
      constructor
      · exact hb_cyl.1.trans_le hx.1
      · exact hx.2.le.trans hba'
    let y := gaussMap x
    have hy_unit : y ∈ Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hy_unit_cc : y ∈ Icc (0 : ℝ) 1 := ⟨hy_unit.1, hy_unit.2.le⟩
    have hb_unit_cc : b ∈ Icc (0 : ℝ) 1 := ⟨hb_unit.1, hb_unit.2.le⟩
    have hbranch : gaussInverseBranch q y = x :=
      gaussInverseBranch_gaussMap hq hxcyl
    refine ⟨y, ?_, hbranch⟩
    constructor
    · by_contra hay
      have hya : y ≤ a := le_of_not_gt hay
      have hle : gaussInverseBranch q a ≤ gaussInverseBranch q y :=
        hanti.antitoneOn hy_unit_cc ha_unit hya
      rw [hbranch] at hle
      exact (not_le_of_gt hx.2) hle
    · by_contra hyb
      have hby : b < y := lt_of_not_ge hyb
      have hlt : gaussInverseBranch q y < gaussInverseBranch q b :=
        hanti hb_unit_cc hy_unit_cc hby
      rw [hbranch] at hlt
      exact (not_lt_of_ge hx.1) hlt
theorem gaussInverseBranch_image_Icc_zero
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q '' Icc (0 : ℝ) b =
      Icc (gaussInverseBranch q b) (gaussInverseBranch q 0) := by
  have hle : gaussInverseBranch q b ≤ gaussInverseBranch q 0 := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simpa [gaussInverseBranch] using
      (one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hb0))
  rw [← Ioc_insert_left hb0, Set.image_insert_eq,
    gaussInverseBranch_image_Ioc (a := 0) (b := b) (by positivity) hb0 hb1 q hq,
    Ico_insert_right hle]
theorem pairwise_disjoint_firstDigitCylinder :
    Pairwise fun m n : ℕ =>
      Disjoint (firstDigitCylinder (m + 1)) (firstDigitCylinder (n + 1)) := by
  intro m n hmn
  apply Set.disjoint_left.2
  intro x hxm hxn
  have hxm_unit := firstDigitCylinder_subset_unit (m + 1) (by omega) hxm
  have hdm :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxm_unit (m + 1) (by omega)).2 hxm
  have hdn :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxm_unit (n + 1) (by omega)).2 hxn
  apply hmn
  exact Nat.add_right_cancel (by exact_mod_cast hdm.symm.trans hdn)
theorem iUnion_firstDigitCylinder :
    (⋃ n : ℕ, firstDigitCylinder (n + 1)) = Ioc (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro hx
    rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
    exact firstDigitCylinder_subset_unit (n + 1) (by omega) hn
  · intro hx
    have hxinv : (1 : ℝ) ≤ x⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hx.1]
      simpa only [inv_one] using hx.2
    have hz1 : (1 : ℤ) ≤ ⌊x⁻¹⌋ := by
      apply Int.le_floor.mpr
      simpa only [Int.cast_one] using hxinv
    have hz0 : (0 : ℤ) ≤ ⌊x⁻¹⌋ := zero_le_one.trans hz1
    let k : ℕ := ⌊x⁻¹⌋.toNat
    have hk1 : 1 ≤ k := by
      rw [← Int.ofNat_le]
      simpa only [k, Int.toNat_of_nonneg hz0, Nat.cast_one] using hz1
    have hkcast : (k : ℤ) = ⌊x⁻¹⌋ := Int.toNat_of_nonneg hz0
    apply Set.mem_iUnion.2
    refine ⟨k - 1, ?_⟩
    have hksucc : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hksucc]
    apply (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hx k (by omega)).1
    exact hkcast.symm
theorem gaussMap_preimage_inter_unit (s : Set ℝ) :
    gaussMap ⁻¹' s ∩ Ioc (0 : ℝ) 1 =
      ⋃ n : ℕ, gaussInverseBranch (n + 1) '' (s ∩ Ico (0 : ℝ) 1) := by
  rw [← iUnion_firstDigitCylinder, inter_iUnion]
  congr 1
  funext n
  exact gaussMap_preimage_inter_firstDigitCylinder s (n + 1) (by omega)
theorem gaussMap_preimage_Iic_inter_unit
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1 =
      ⋃ n : ℕ, Icc (gaussInverseBranch (n + 1) b)
        (gaussInverseBranch (n + 1) 0) := by
  rw [gaussMap_preimage_inter_unit]
  have hinter : Iic b ∩ Ico (0 : ℝ) 1 = Icc 0 b := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
    constructor
    · rintro ⟨hyb, hy0, -⟩
      exact ⟨hy0, hyb⟩
    · rintro ⟨hy0, hyb⟩
      exact ⟨hyb, hy0, hyb.trans_lt hb1⟩
  rw [hinter]
  congr 1
  funext n
  exact gaussInverseBranch_image_Icc_zero hb0 hb1 (n + 1) (by omega)
theorem gaussLog_telescope (b : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ((Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) -
       (Real.log ((k : ℝ) + b + 2) - Real.log ((k : ℝ) + b + 1)))) =
      (Real.log ((n : ℝ) + 1) - Real.log 1) -
       (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1)) := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) n
  have h₂ := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + b + 1)) n
  have h₁' : (∑ k ∈ Finset.range n,
      (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1))) =
      Real.log ((n : ℝ) + 1) - Real.log 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc, add_comm, add_left_comm,
      one_add_one_eq_two, zero_add] using h₁
  have h₂' : (∑ k ∈ Finset.range n,
      (Real.log ((k : ℝ) + b + 2) - Real.log ((k : ℝ) + b + 1))) =
      Real.log ((n : ℝ) + b + 1) - Real.log (b + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc, add_comm, add_left_comm,
      one_add_one_eq_two, zero_add] using h₂
  rw [h₁', h₂']
theorem gaussMeasure_singleton (x : ℝ) : gaussMeasure {x} = 0 := by
  rw [gaussMeasure, gaussStieltjes.measure_singleton]
  have hleft : Function.leftLim gaussCDF x = gaussCDF x :=
    continuous_gaussCDF.continuousAt.continuousWithinAt.leftLim_eq
  change ENNReal.ofReal (gaussCDF x - Function.leftLim gaussCDF x) = 0
  rw [hleft, sub_self, ENNReal.ofReal_zero]
theorem gaussMeasure_real_Icc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Icc a b) =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  rw [← Ioc_insert_left hab, insert_eq, measureReal_union
    (disjoint_singleton_left.2 fun h => (lt_irrefl a h.1)) measurableSet_Ioc]
  rw [measureReal_def, gaussMeasure_singleton, ENNReal.toReal_zero, zero_add]
  exact gaussMeasure_real_Ioc ha hab hb
theorem gaussMeasure_real_inverseBranch_Icc
    {b : ℝ} (hb0 : 0 ≤ b) (q : ℕ) (hq : 0 < q) :
    gaussMeasure.real
        (Icc (gaussInverseBranch q b) (gaussInverseBranch q 0)) =
      ((Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)) -
        (Real.log ((q : ℝ) + b + 1) - Real.log ((q : ℝ) + b))) /
        Real.log 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqb : 0 < (q : ℝ) + b := add_pos_of_pos_of_nonneg hqR hb0
  have habr : gaussInverseBranch q b ≤ gaussInverseBranch q 0 := by
    simpa [gaussInverseBranch] using
      (one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hb0))
  rw [gaussMeasure_real_Icc (by simp [gaussInverseBranch, hqb.le]) habr (by
    simp only [gaussInverseBranch, add_zero]
    exact (div_le_one hqR).2 (by exact_mod_cast hq))]
  have h₁ : 1 + gaussInverseBranch q 0 = ((q : ℝ) + 1) / (q : ℝ) := by
    simp only [gaussInverseBranch, add_zero]
    field_simp
  have h₂ : 1 + gaussInverseBranch q b =
      ((q : ℝ) + b + 1) / ((q : ℝ) + b) := by
    unfold gaussInverseBranch
    field_simp
  rw [h₁, h₂, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
private theorem inverseBranch_Icc_subset_firstDigitCylinder
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (q : ℕ) (hq : 0 < q) :
    Icc (gaussInverseBranch q b) (gaussInverseBranch q 0) ⊆
      firstDigitCylinder q := by
  intro x hx
  have hbmem : b ∈ Ico (0 : ℝ) 1 := ⟨hb0, hb1⟩
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by simp
  have hbcyl := gaussInverseBranch_mem_firstDigitCylinder hbmem q hq
  have h0cyl := gaussInverseBranch_mem_firstDigitCylinder h0mem q hq
  rw [firstDigitCylinder] at hbcyl h0cyl ⊢
  exact ⟨hbcyl.1.trans_le hx.1, hx.2.trans h0cyl.2⟩
private theorem pairwise_disjoint_inverseBranch_Icc
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Pairwise fun m n : ℕ => Disjoint
      (Icc (gaussInverseBranch (m + 1) b) (gaussInverseBranch (m + 1) 0))
      (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)) := by
  intro m n hmn
  exact (pairwise_disjoint_firstDigitCylinder hmn).mono
    (inverseBranch_Icc_subset_firstDigitCylinder hb0 hb1 (m + 1) (by omega))
    (inverseBranch_Icc_subset_firstDigitCylinder hb0 hb1 (n + 1) (by omega))
theorem gaussMeasure_real_preimage_Iic_inter_unit
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
      ∑' n : ℕ, gaussMeasure.real
        (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)) := by
  rw [gaussMap_preimage_Iic_inter_unit hb0 hb1, measureReal_def,
    measure_iUnion (pairwise_disjoint_inverseBranch_Icc hb0 hb1)
      (fun _ => measurableSet_Icc), ENNReal.tsum_toReal_eq (fun _ => by finiteness)]
  rfl
theorem gaussMeasure_real_preimage_Iic_inter_unit_eq
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
      Real.log (1 + b) / Real.log 2 := by
  rw [gaussMeasure_real_preimage_Iic_inter_unit hb0 hb1]
  have hsum : HasSum (fun n : ℕ => gaussMeasure.real
      (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)))
      (Real.log (1 + b) / Real.log 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => measureReal_nonneg)]
    have hpartial (n : ℕ) :
        (∑ k ∈ Finset.range n, gaussMeasure.real
          (Icc (gaussInverseBranch (k + 1) b) (gaussInverseBranch (k + 1) 0))) =
        ((Real.log ((n : ℝ) + 1) - Real.log 1) -
          (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1))) / Real.log 2 := by
      calc
        _ = ∑ k ∈ Finset.range n,
            (((Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ)) -
              (Real.log (((k + 1 : ℕ) : ℝ) + b + 1) -
                Real.log (((k + 1 : ℕ) : ℝ) + b))) / Real.log 2) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact gaussMeasure_real_inverseBranch_Icc hb0 (k + 1) (by omega)
        _ = _ := by
          rw [← Finset.sum_div]
          congr 1
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm,
            one_add_one_eq_two] using gaussLog_telescope b n
    simp_rw [hpartial]
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hlog := (Real.tendsto_log_comp_add_sub_log b).comp hn
    have hmain : Tendsto (fun n : ℕ =>
        ((Real.log ((n : ℝ) + 1) - Real.log 1) -
          (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1))))
        atTop (𝓝 (Real.log (1 + b))) := by
      convert hlog.neg.add_const (Real.log (b + 1)) using 1
      · funext n
        simp only [Function.comp_apply, Real.log_one, sub_zero]
        ring_nf
      · simp [add_comm]
    exact hmain.div_const (Real.log 2)
  exact hsum.tsum_eq
theorem gaussMeasure_unit : gaussMeasure (Ioc (0 : ℝ) 1) = 1 := by
  have hreal := gaussMeasure_real_Ioc (a := 0) (b := 1)
    (by positivity) (by norm_num) (by norm_num)
  rw [measureReal_def] at hreal
  norm_num at hreal
  exact (ENNReal.toReal_eq_one_iff _).mp hreal
theorem gaussMeasure_unit_ae : ∀ᵐ x ∂gaussMeasure, x ∈ Ioc (0 : ℝ) 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_Ioc).2 gaussMeasure_unit
theorem gaussCDF_nonneg (x : ℝ) : 0 ≤ gaussCDF x := by
  unfold gaussCDF
  exact div_nonneg (Real.log_nonneg (by linarith [unitClamp_nonneg x]))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
theorem gaussMeasure_real_Iic_eq_gaussCDF (x : ℝ) :
    gaussMeasure.real (Iic x) = gaussCDF x := by
  rw [measureReal_def, gaussMeasure,
    gaussStieltjes.measure_Iic tendsto_gaussCDF_atBot]
  change (ENNReal.ofReal (gaussCDF x - 0)).toReal = gaussCDF x
  rw [sub_zero, ENNReal.toReal_ofReal (gaussCDF_nonneg x)]
theorem gaussMeasure_real_preimage_Iic_eq_gaussCDF (b : ℝ) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b) = gaussCDF b := by
  rcases lt_trichotomy b 0 with hbneg | hbzero | hbpos
  · have hempty : gaussMap ⁻¹' Iic b = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, gaussMap]
      exact not_le_of_gt (hbneg.trans_le (Int.fract_nonneg x⁻¹))
    rw [hempty, measureReal_empty, gaussCDF_eq_zero_of_le hbneg.le]
  · subst b
    have hrestrict := gaussMeasure_real_preimage_Iic_inter_unit_eq
      (b := 0) (by positivity) (by norm_num)
    have hinter : gaussMeasure (gaussMap ⁻¹' Iic 0 ∩ Ioc (0 : ℝ) 1) =
        gaussMeasure (gaussMap ⁻¹' Iic 0) := by
      simpa [inter_comm] using
        (Measure.measure_inter_eq_of_ae (s := gaussMap ⁻¹' Iic 0) gaussMeasure_unit_ae)
    rw [measureReal_def, hinter] at hrestrict
    rw [measureReal_def, gaussCDF,
      unitClamp_eq_of_mem_Icc (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
    simpa using hrestrict
  · by_cases hb1 : b < 1
    · have hrestrict := gaussMeasure_real_preimage_Iic_inter_unit_eq hbpos.le hb1
      have hinter : gaussMeasure (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
          gaussMeasure (gaussMap ⁻¹' Iic b) := by
        simpa [inter_comm] using
          (Measure.measure_inter_eq_of_ae (s := gaussMap ⁻¹' Iic b) gaussMeasure_unit_ae)
      rw [measureReal_def, hinter] at hrestrict
      rw [measureReal_def, gaussCDF,
        unitClamp_eq_of_mem_Icc ⟨hbpos.le, hb1.le⟩]
      exact hrestrict
    · have hb1' : 1 ≤ b := le_of_not_gt hb1
      have huniv : gaussMap ⁻¹' Iic b = Set.univ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (Int.fract_lt_one x⁻¹).le.trans hb1'
      rw [huniv, gaussCDF_eq_one_of_le hb1']
      exact probReal_univ
theorem map_gaussMap_gaussMeasure :
    Measure.map gaussMap gaussMeasure = gaussMeasure := by
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.map_apply measurable_gaussMap measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change gaussMeasure.real (gaussMap ⁻¹' Iic b) = gaussMeasure.real (Iic b)
  rw [gaussMeasure_real_preimage_Iic_eq_gaussCDF,
    gaussMeasure_real_Iic_eq_gaussCDF]
end CF
end
section
open Filter Set
private def Lnorm (n : ℕ) : ℝ := Real.log (n : ℝ)
private def Hscale (n : ℕ) : ℝ := (Lnorm n) ^ (3 / 4 : ℝ)
private def mark (α : ℝ) (n j : ℕ) : ℝ := (digit α j : ℝ) * W (theta α n j)
private def signedMark (α : ℝ) (n j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * mark α n j / Lnorm n
private def bulkIndices (c : ℝ) (α : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (stoppingTime α n)).filter (fun j => c * Hscale n ≤ (j : ℝ))
private def bulkSum (c : ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ bulkIndices c α n, signedMark α n j
end
section
open MeasureTheory Set Filter
open scoped Topology
private def torusChar (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
private def lyapunov : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
private def mIndex (n : ℕ) : ℕ := ⌊Lnorm n / lyapunov⌋₊
private def bulkJ (n : ℕ) : Finset ℕ :=
  (Finset.range (mIndex n + 1)).filter
    (fun j => 200 * Hscale n ≤ (j : ℝ) ∧ (j : ℝ) ≤ (mIndex n : ℝ) - 200 * Hscale n)
lemma betaProd_one_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) :
    betaProd α 1 = 1 - (digit α 0 : ℝ) * betaProd α 0 := by
  have h := inv_gaussIter_eq hα hirr 0
  have hx : gaussIter α 0 ≠ 0 := ne_of_gt (gaussIter_mem_Ioo hα hirr 0).1
  have h2 : gaussIter α 1 = (gaussIter α 0)⁻¹ - (digit α 0 : ℝ) := by rw [h]; ring
  rw [betaProd_succ α 0, betaProd_zero, h2, mul_sub, mul_inv_cancel₀ hx]
  ring
lemma betaProd_add_two {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (k : ℕ) :
    betaProd α (k + 2) = betaProd α k - (digit α (k + 1) : ℝ) * betaProd α (k + 1) := by
  have h := inv_gaussIter_eq hα hirr (k + 1)
  have hx : gaussIter α (k + 1) ≠ 0 := ne_of_gt (gaussIter_mem_Ioo hα hirr (k + 1)).1
  have h2 : gaussIter α (k + 2) = (gaussIter α (k + 1))⁻¹ - (digit α (k + 1) : ℝ) := by
    rw [h]; ring
  have hb : betaProd α (k + 2) = betaProd α (k + 1) * gaussIter α (k + 2) :=
    betaProd_succ α (k + 1)
  rw [hb, h2, betaProd_succ α k, mul_sub, mul_assoc, mul_inv_cancel₀ hx]
  ring
private def numer (α : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j + 2 => digit α (j + 1) * numer α (j + 1) + numer α j
lemma betaProd_eq_convergent {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (k : ℕ) :
    betaProd α k = (-1 : ℝ) ^ k * ((denom α k : ℝ) * α - (numer α k : ℝ)) := by
  have key : ∀ k : ℕ,
      (betaProd α k = (-1 : ℝ) ^ k * ((denom α k : ℝ) * α - (numer α k : ℝ)))
      ∧ (betaProd α (k + 1)
          = (-1 : ℝ) ^ (k + 1) * ((denom α (k + 1) : ℝ) * α - (numer α (k + 1) : ℝ))) := by
    intro k
    induction k with
    | zero =>
      have hd0 : denom α 0 = 1 := rfl
      have hn0 : numer α 0 = 0 := rfl
      have hd1 : denom α 1 = digit α 0 := rfl
      have hn1 : numer α 1 = 1 := rfl
      refine ⟨?_, ?_⟩
      · have : betaProd α 0 = α := by rw [betaProd_zero]; rfl
        rw [this, hd0, hn0]
        push_cast
        ring
      · have hb : betaProd α 0 = α := by rw [betaProd_zero]; rfl
        rw [betaProd_one_eq hα hirr, hb, hd1, hn1]
        push_cast
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hd : denom α (k + 2) = digit α (k + 1) * denom α (k + 1) + denom α k := rfl
      have hn : numer α (k + 2) = digit α (k + 1) * numer α (k + 1) + numer α k := rfl
      rw [show k + 1 + 1 = k + 2 from rfl, betaProd_add_two hα hirr k, ih.1, ih.2, hd, hn]
      push_cast
      ring
  exact (key k).1
private def Bremainder (α : ℝ) (n j : ℕ) : ℝ :=
  Phi (gaussIter α j) (carry α n j) - (digit α j : ℝ) * W (theta α n j)
end
section
open Filter MeasureTheory Set
open scoped Topology
namespace CF
private def gaussFirstDigitNat (x : ℝ) : ℕ :=
  (gaussFirstDigit x).toNat
theorem gaussFirstDigit_pos_of_mem_unit
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < gaussFirstDigit x := by
  have hxinv : (1 : ℝ) ≤ x⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hx.1]
    simpa only [inv_one] using hx.2
  have hfloor : (1 : ℤ) ≤ ⌊x⁻¹⌋ := Int.le_floor.mpr (by simpa using hxinv)
  simpa only [gaussFirstDigit] using lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hfloor
theorem gaussFirstDigitNat_cast
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (gaussFirstDigitNat x : ℤ) = gaussFirstDigit x := by
  unfold gaussFirstDigitNat
  exact Int.toNat_of_nonneg (gaussFirstDigit_pos_of_mem_unit hx).le
theorem gaussFirstDigitNat_pos
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < gaussFirstDigitNat x := by
  rw [← Int.ofNat_lt]
  simpa only [Int.ofNat_zero, gaussFirstDigitNat_cast hx] using
    gaussFirstDigit_pos_of_mem_unit hx
end CF
end
section
open Filter MeasureTheory Set
open scoped ENNReal Topology Interval
namespace CF
private def gaussDensityReal (x : ℝ) : ℝ :=
  1 / (Real.log 2 * (1 + x))
private def gaussDensityCore (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussDensityReal x)
private def gaussDensity (x : ℝ) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator gaussDensityCore x
private def lebesgueOverGaussDensityReal (x : ℝ) : ℝ :=
  Real.log 2 * (1 + x)
private def lebesgueOverGaussDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lebesgueOverGaussDensityReal x)
theorem measurable_gaussDensityReal : Measurable gaussDensityReal := by
  unfold gaussDensityReal
  fun_prop
theorem measurable_gaussDensity : Measurable gaussDensity := by
  unfold gaussDensity gaussDensityCore
  exact measurable_gaussDensityReal.ennreal_ofReal.indicator measurableSet_Ioc
theorem continuous_lebesgueOverGaussDensityReal :
    Continuous lebesgueOverGaussDensityReal := by
  unfold lebesgueOverGaussDensityReal
  fun_prop
theorem measurable_lebesgueOverGaussDensityReal :
    Measurable lebesgueOverGaussDensityReal :=
  continuous_lebesgueOverGaussDensityReal.measurable
theorem measurable_lebesgueOverGaussDensity :
    Measurable lebesgueOverGaussDensity := by
  exact measurable_lebesgueOverGaussDensityReal.ennreal_ofReal
theorem lebesgueOverGaussDensityReal_bounds {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.log 2 ≤ lebesgueOverGaussDensityReal x ∧
      lebesgueOverGaussDensityReal x ≤ 2 * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold lebesgueOverGaussDensityReal
  constructor <;> nlinarith [hx.1, hx.2]
theorem gaussDensityReal_nonneg_on_unit {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : 0 ≤ gaussDensityReal x := by
  unfold gaussDensityReal
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < Real.log 2 * (1 + x) := mul_pos hlog (by linarith [hx.1])
  exact (one_div_nonneg.mpr hden.le)
private theorem integral_gaussDensityReal_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, gaussDensityReal x =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  unfold gaussDensityReal
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  calc
    ∫ x in a..b, 1 / (Real.log 2 * (1 + x))
        = (Real.log 2)⁻¹ * ∫ x in a..b, (1 + x)⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr
            intro x _
            field_simp
    _ = (Real.log 2)⁻¹ *
        (Real.log (1 + b) - Real.log (1 + a)) := by
          rw [intervalIntegral.integral_comp_add_left,
            integral_inv_of_pos]
          · rw [Real.log_div (ne_of_gt (by linarith))
              (ne_of_gt (by linarith))]
          · linarith
          · linarith
    _ = (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
          field_simp
private theorem intervalIntegrable_gaussDensityReal {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable gaussDensityReal volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold gaussDensityReal
  have hxpos : 0 < 1 + x := by linarith [ha, hx.1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : Real.log 2 * (1 + x) ≠ 0 := ne_of_gt (mul_pos hlog hxpos)
  exact continuousAt_const.div
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) hden
private theorem lintegral_gaussDensityCore_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫⁻ x in Ioc a b, gaussDensityCore x ∂volume =
      ENNReal.ofReal
        ((Real.log (1 + b) - Real.log (1 + a)) / Real.log 2) := by
  have hint : IntegrableOn gaussDensityReal (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_gaussDensityReal ha hab)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] gaussDensityReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply gaussDensityReal_nonneg_on_unit
    exact ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  unfold gaussDensityCore
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le hab,
    integral_gaussDensityReal_Ioc ha hab]
private theorem gaussMeasure_Iic_eq_ofReal_gaussCDF (x : ℝ) :
    gaussMeasure (Iic x) = ENNReal.ofReal (gaussCDF x) := by
  rw [gaussMeasure, gaussStieltjes.measure_Iic tendsto_gaussCDF_atBot]
  change ENNReal.ofReal (gaussCDF x - 0) = ENNReal.ofReal (gaussCDF x)
  simp
theorem gaussMeasure_eq_volume_withDensity :
    gaussMeasure = volume.withDensity gaussDensity := by
  rw [show volume.withDensity gaussDensity =
      (volume.restrict (Ioc (0 : ℝ) 1)).withDensity gaussDensityCore by
    exact MeasureTheory.withDensity_indicator measurableSet_Ioc gaussDensityCore]
  apply Measure.ext_of_Iic
  intro x
  rw [gaussMeasure_Iic_eq_ofReal_gaussCDF,
    MeasureTheory.withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hy
      linarith
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure,
      gaussCDF_eq_zero_of_le hx.le, ENNReal.ofReal_zero]
  · have hinter : Iic (0 : ℝ) ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hy
      exact (not_lt_of_ge hy.1) hy.2.1
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure,
      gaussCDF_eq_zero_of_le (le_refl 0), ENNReal.ofReal_zero]
  · by_cases hx1 : x < 1
    · have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 x := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · intro hy
          exact ⟨hy.2.1, hy.1⟩
        · intro hy
          exact ⟨hy.2, hy.1, (hy.2.trans_lt hx1).le⟩
      rw [hinter, lintegral_gaussDensityCore_Ioc (a := 0) (b := x)
        (by norm_num) hx.le hx1.le]
      unfold gaussCDF
      rw [unitClamp_eq_of_mem_Icc ⟨hx.le, hx1.le⟩]
      simp
    · have hx1' : 1 ≤ x := le_of_not_gt hx1
      have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · exact fun hy ↦ hy.2
        · intro hy
          exact ⟨hy.2.trans hx1', hy⟩
      rw [hinter, lintegral_gaussDensityCore_Ioc (a := 0) (b := 1)
        (by norm_num) (by norm_num) (by norm_num), gaussCDF_eq_one_of_le hx1']
      norm_num
theorem gaussDensity_eq_ofReal_on_unit {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    gaussDensity x = ENNReal.ofReal (1 / (Real.log 2 * (1 + x))) := by
  simp [gaussDensity, gaussDensityCore, gaussDensityReal, hx]
private theorem gaussDensity_mul_lebesgueOverGaussDensity :
    gaussDensity * lebesgueOverGaussDensity =
      (Ioc (0 : ℝ) 1).indicator 1 := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [Pi.mul_apply, gaussDensity, indicator_of_mem hx,
      gaussDensityCore, lebesgueOverGaussDensity]
    rw [← ENNReal.ofReal_mul (gaussDensityReal_nonneg_on_unit hx)]
    have hprod :
        gaussDensityReal x * lebesgueOverGaussDensityReal x = 1 := by
      unfold gaussDensityReal lebesgueOverGaussDensityReal
      have hxp : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
      field_simp [hxp]
    rw [hprod]
    simp
  · simp [gaussDensity, hx]
theorem gaussMeasure_withDensity_lebesgueOverGaussDensity :
    gaussMeasure.withDensity lebesgueOverGaussDensity =
      volume.restrict (Ioc (0 : ℝ) 1) := by
  calc
    gaussMeasure.withDensity lebesgueOverGaussDensity =
        (volume.withDensity gaussDensity).withDensity
          lebesgueOverGaussDensity := by
            rw [gaussMeasure_eq_volume_withDensity]
    _ = volume.withDensity
        (gaussDensity * lebesgueOverGaussDensity) := by
          exact (MeasureTheory.withDensity_mul volume measurable_gaussDensity
            measurable_lebesgueOverGaussDensity).symm
    _ = volume.withDensity ((Ioc (0 : ℝ) 1).indicator 1) := by
          rw [gaussDensity_mul_lebesgueOverGaussDensity]
    _ = volume.restrict (Ioc (0 : ℝ) 1) := by
          exact MeasureTheory.withDensity_indicator_one measurableSet_Ioc
end CF
end
section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace CF
private def gaussBranchRatio (q : ℕ) (y : ℝ) : ℝ :=
  (1 + y) / (((q : ℝ) + y) * ((q : ℝ) + y + 1))
theorem measurable_gaussBranchRatio (q : ℕ) :
    Measurable (gaussBranchRatio q) := by
  unfold gaussBranchRatio
  fun_prop
theorem measurable_ofReal_gaussBranchRatio (q : ℕ) :
    Measurable fun y => ENNReal.ofReal (gaussBranchRatio q y) :=
  (measurable_gaussBranchRatio q).ennreal_ofReal
theorem one_div_digit_succ_mul_succ_le_gaussBranchRatio
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) ≤ gaussBranchRatio q y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hq2 : 0 < (q : ℝ) + 2 := by positivity
  have hqy : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hqy1 : 0 < (q : ℝ) + y + 1 := by linarith
  have hqy_sq : 0 ≤ (q : ℝ) ^ 2 * y := mul_nonneg (sq_nonneg _) hy.1
  have hqy_mul : 0 ≤ (q : ℝ) * y := mul_nonneg hqR.le hy.1
  have hyone : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (by linarith [hy.2])
  unfold gaussBranchRatio
  rw [div_le_div_iff₀ (mul_pos hq1 hq2) (mul_pos hqy hqy1)]
  nlinarith
theorem gaussBranchRatio_le_two_div_digit_mul_succ
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤ 2 / ((q : ℝ) * ((q : ℝ) + 1)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hqy : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hqy1 : 0 < (q : ℝ) + y + 1 := by linarith
  have hq_sq_one : 0 ≤ (q : ℝ) ^ 2 * (1 - y) :=
    mul_nonneg (sq_nonneg _) (by linarith [hy.2])
  have hqy_mul : 0 ≤ (q : ℝ) * y := mul_nonneg hqR.le hy.1
  have hy_sq : 0 ≤ y ^ 2 := sq_nonneg y
  unfold gaussBranchRatio
  rw [div_le_div_iff₀ (mul_pos hqy hqy1) (mul_pos hqR hq1)]
  nlinarith
theorem two_div_digit_mul_succ_le_six_div_succ_mul_succ
    {q : ℕ} (hq : 0 < q) :
    2 / ((q : ℝ) * ((q : ℝ) + 1)) ≤
      6 * (1 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hq2 : 0 < (q : ℝ) + 2 := by positivity
  have h : 2 / ((q : ℝ) * ((q : ℝ) + 1)) ≤
      6 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) := by
    rw [div_le_div_iff₀ (mul_pos hqR hq1) (mul_pos hq1 hq2)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (q : ℝ) + 1)
      (by linarith : 0 ≤ 2 * (q : ℝ) - 2)]
  simpa only [div_eq_mul_inv, one_mul] using h
theorem gaussBranchRatio_le_six_mul
    {q : ℕ} (hq : 0 < q) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤ 6 * gaussBranchRatio q z := by
  calc
    gaussBranchRatio q y ≤
        2 / ((q : ℝ) * ((q : ℝ) + 1)) :=
      gaussBranchRatio_le_two_div_digit_mul_succ hq hy
    _ ≤ 6 * (1 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) :=
      two_div_digit_mul_succ_le_six_div_succ_mul_succ hq
    _ ≤ 6 * gaussBranchRatio q z := by
      gcongr
      exact one_div_digit_succ_mul_succ_le_gaussBranchRatio hq hz
private def gaussBranchDensityReal (q : ℕ) (y : ℝ) : ℝ :=
  1 / (Real.log 2 * ((q : ℝ) + y) * ((q : ℝ) + y + 1))
theorem gaussBranchDensityReal_eq_ratio_mul_gaussDensityReal
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchDensityReal q y =
      gaussBranchRatio q y * gaussDensityReal y := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hqy : (q : ℝ) + y ≠ 0 := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    linarith [hy.1]
  have hqy1 : (q : ℝ) + y + 1 ≠ 0 := by linarith [hy.1]
  have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
  unfold gaussBranchDensityReal gaussBranchRatio gaussDensityReal
  field_simp
theorem hasDerivAt_gaussInverseBranch
    {q : ℕ} {y : ℝ} (hden : (q : ℝ) + y ≠ 0) :
    HasDerivAt (gaussInverseBranch q)
      (-1 / (((q : ℝ) + y) ^ 2)) y := by
  unfold gaussInverseBranch
  convert! (hasDerivAt_const y (1 : ℝ)).div
    ((hasDerivAt_const y (q : ℝ)).add (hasDerivAt_id y)) hden using 1
  simp only [Pi.add_apply, id_eq]
  field_simp [hden]
  ring
theorem antitoneOn_gaussInverseBranch_of_subset_unit
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    AntitoneOn (gaussInverseBranch q) s :=
  (strictAntiOn_gaussInverseBranch q hq).antitoneOn.mono hs
theorem inverseBranchJacobian_mul_gaussDensityReal
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / (((q : ℝ) + y) ^ 2) *
        gaussDensityReal (gaussInverseBranch q y) =
      gaussBranchDensityReal q y := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqy : (q : ℝ) + y ≠ 0 := by linarith [hy.1]
  have hqy1 : (q : ℝ) + y + 1 ≠ 0 := by linarith [hy.1]
  unfold gaussDensityReal gaussInverseBranch gaussBranchDensityReal
  field_simp
theorem gaussInverseBranch_image_subset_unit
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussInverseBranch q '' s ⊆ Ioc (0 : ℝ) 1 := by
  rintro _ ⟨y, hy, rfl⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) + y := by linarith [(hs hy).1]
  unfold gaussInverseBranch
  constructor
  · exact one_div_pos.mpr hden
  · exact (div_le_one hden).2 (by linarith [(hs hy).1])
theorem measurableSet_gaussInverseBranch_image
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    MeasurableSet (gaussInverseBranch q '' s) :=
  hsM.image_of_antitoneOn
    (antitoneOn_gaussInverseBranch_of_subset_unit hq hs)
theorem gaussMeasure_gaussInverseBranch_image
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure (gaussInverseBranch q '' s) =
      ∫⁻ y in s, ENNReal.ofReal (gaussBranchDensityReal q y) ∂volume := by
  have himageM := measurableSet_gaussInverseBranch_image hq hsM hs
  have himage := gaussInverseBranch_image_subset_unit hq hs
  rw [gaussMeasure_eq_volume_withDensity,
    MeasureTheory.withDensity_apply _ himageM]
  calc
    (∫⁻ x in gaussInverseBranch q '' s, gaussDensity x ∂volume) =
        ∫⁻ x in gaussInverseBranch q '' s,
          ENNReal.ofReal (gaussDensityReal x) ∂volume := by
      apply setLIntegral_congr_fun himageM
      intro x hx
      exact gaussDensity_eq_ofReal_on_unit (himage hx)
    _ = ∫⁻ y in s,
        ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
          ENNReal.ofReal (gaussDensityReal (gaussInverseBranch q y))
          ∂volume := by
      have hchange :=
        lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
          (f := gaussInverseBranch q)
          (f' := fun y : ℝ => -1 / (((q : ℝ) + y) ^ 2)) hsM
          (fun y hy => by
            have hqR : (0 : ℝ) < q := by exact_mod_cast hq
            exact (hasDerivAt_gaussInverseBranch
              (q := q) (y := y) (by linarith [(hs hy).1])).hasDerivWithinAt)
          (antitoneOn_gaussInverseBranch_of_subset_unit hq hs)
          (fun x => ENNReal.ofReal (gaussDensityReal x))
      simpa only [neg_div, neg_neg] using hchange
    _ = ∫⁻ y in s, ENNReal.ofReal (gaussBranchDensityReal q y) ∂volume := by
      apply setLIntegral_congr_fun hsM
      intro y hy
      have hycc : y ∈ Icc (0 : ℝ) 1 := hs hy
      change ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
        ENNReal.ofReal (gaussDensityReal (gaussInverseBranch q y)) =
          ENNReal.ofReal (gaussBranchDensityReal q y)
      rw [← ENNReal.ofReal_mul (by positivity :
        0 ≤ 1 / (((q : ℝ) + y) ^ 2))]
      congr 1
      exact inverseBranchJacobian_mul_gaussDensityReal hq hycc
theorem gaussMeasure_Ico_unit :
    gaussMeasure (Ico (0 : ℝ) 1) = 1 := by
  have h0 : ∀ᵐ x ∂gaussMeasure, x ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_singleton 0)
  have h1 : ∀ᵐ x ∂gaussMeasure, x ∉ ({1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_singleton 1)
  calc
    gaussMeasure (Ico (0 : ℝ) 1) = gaussMeasure (Ioc (0 : ℝ) 1) := by
      apply measure_congr
      filter_upwards [h0, h1] with x hx0 hx1
      simp only [mem_singleton_iff] at hx0 hx1
      apply propext
      constructor
      · intro hx
        exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2.le⟩
      · intro hx
        exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hx1⟩
    _ = 1 := gaussMeasure_unit
theorem gaussInverseBranch_image_Ico_eq_firstDigitCylinder
    {q : ℕ} (hq : 0 < q) :
    gaussInverseBranch q '' Ico (0 : ℝ) 1 = firstDigitCylinder q := by
  simpa using
    (gaussMap_preimage_inter_firstDigitCylinder univ q hq).symm
theorem gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure (gaussInverseBranch q '' s) =
      ∫⁻ y in s, ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
  rw [gaussMeasure_gaussInverseBranch_image hq hsM hs,
    gaussMeasure_eq_volume_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      measurable_gaussDensity (measurable_ofReal_gaussBranchRatio q) hsM]
  have hzero : volume.restrict s ({0} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null inter_subset_left (measure_singleton 0)
  have hae0 : ∀ᵐ y ∂volume.restrict s, y ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hzero
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hsM, hae0] with y hy hy0
  have hycc : y ∈ Icc (0 : ℝ) 1 := hs hy
  have hyne : y ≠ 0 := by simpa only [mem_singleton_iff] using hy0
  have hyunit : y ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hycc.1 (Ne.symm hyne), hycc.2⟩
  change ENNReal.ofReal (gaussBranchDensityReal q y) =
    gaussDensity y * ENNReal.ofReal (gaussBranchRatio q y)
  rw [gaussDensity_eq_ofReal_on_unit hyunit]
  change ENNReal.ofReal (gaussBranchDensityReal q y) =
    ENNReal.ofReal (gaussDensityReal y) *
      ENNReal.ofReal (gaussBranchRatio q y)
  rw [← ENNReal.ofReal_mul (gaussDensityReal_nonneg_on_unit
    hyunit)]
  congr 1
  rw [gaussBranchDensityReal_eq_ratio_mul_gaussDensityReal hq hycc]
  ring
theorem gaussMeasure_firstDigitCylinder_eq_ratio_lintegral
    {q : ℕ} (hq : 0 < q) :
    gaussMeasure (firstDigitCylinder q) =
      ∫⁻ y in Ico (0 : ℝ) 1,
        ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
  rw [← gaussInverseBranch_image_Ico_eq_firstDigitCylinder hq]
  exact gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral hq
    measurableSet_Ico (fun y hy => ⟨hy.1, hy.2.le⟩)
theorem ofReal_gaussBranchRatio_le_six_mul_firstDigitMeasure
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (gaussBranchRatio q y) ≤
      6 * gaussMeasure (firstDigitCylinder q) := by
  calc
    ENNReal.ofReal (gaussBranchRatio q y) =
        ∫⁻ _z in Ico (0 : ℝ) 1,
          ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
      simp [gaussMeasure_Ico_unit]
    _ ≤ ∫⁻ z in Ico (0 : ℝ) 1,
        6 * ENNReal.ofReal (gaussBranchRatio q z) ∂gaussMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
      have hzcc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.le⟩
      rw [show (6 : ℝ≥0∞) = ENNReal.ofReal (6 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      exact ENNReal.ofReal_le_ofReal (gaussBranchRatio_le_six_mul hq hy hzcc)
    _ = 6 * (∫⁻ z in Ico (0 : ℝ) 1,
        ENNReal.ofReal (gaussBranchRatio q z) ∂gaussMeasure) := by
      rw [lintegral_const_mul]
      exact measurable_ofReal_gaussBranchRatio q
    _ = 6 * gaussMeasure (firstDigitCylinder q) := by
      rw [gaussMeasure_firstDigitCylinder_eq_ratio_lintegral hq]
theorem gaussMeasure_gaussInverseBranch_image_le
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure (gaussInverseBranch q '' s) ≤
      6 * gaussMeasure (firstDigitCylinder q) * gaussMeasure s := by
  rw [gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral hq hsM hs]
  calc
    (∫⁻ y in s, ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure) ≤
        ∫⁻ _y in s,
          6 * gaussMeasure (firstDigitCylinder q) ∂gaussMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hsM] with y hy
      exact ofReal_gaussBranchRatio_le_six_mul_firstDigitMeasure hq (hs hy)
    _ = 6 * gaussMeasure (firstDigitCylinder q) * gaussMeasure s := by
      simp
theorem gaussMeasure_firstDigitCylinder_inter_preimage_le
    {q : ℕ} (hq : 0 < q) {B : Set ℝ} (hBM : MeasurableSet B) :
    gaussMeasure (firstDigitCylinder q ∩ gaussMap ⁻¹' B) ≤
      6 * gaussMeasure (firstDigitCylinder q) * gaussMeasure B := by
  rw [inter_comm, gaussMap_preimage_inter_firstDigitCylinder B q hq]
  calc
    gaussMeasure (gaussInverseBranch q '' (B ∩ Ico (0 : ℝ) 1)) ≤
        6 * gaussMeasure (firstDigitCylinder q) *
          gaussMeasure (B ∩ Ico (0 : ℝ) 1) := by
      apply gaussMeasure_gaussInverseBranch_image_le hq
      · exact hBM.inter measurableSet_Ico
      · exact fun _ hy => ⟨hy.2.1, hy.2.2.le⟩
    _ ≤ 6 * gaussMeasure (firstDigitCylinder q) * gaussMeasure B := by
      gcongr
      exact inter_subset_left
private def selectedGaussDigitCylinder (digits : Set ℕ) (n : ℕ) : Set ℝ :=
  by
    classical
    exact if n + 1 ∈ digits then firstDigitCylinder (n + 1) else ∅
theorem measurableSet_selectedGaussDigitCylinder
    (digits : Set ℕ) (n : ℕ) :
    MeasurableSet (selectedGaussDigitCylinder digits n) := by
  unfold selectedGaussDigitCylinder
  split_ifs
  · exact measurableSet_Ioc
  · exact MeasurableSet.empty
theorem pairwise_disjoint_selectedGaussDigitCylinder (digits : Set ℕ) :
    Pairwise fun m n : ℕ =>
      Disjoint (selectedGaussDigitCylinder digits m)
        (selectedGaussDigitCylinder digits n) := by
  intro m n hmn
  unfold selectedGaussDigitCylinder
  split_ifs
  · exact pairwise_disjoint_firstDigitCylinder hmn
  all_goals simp
theorem iUnion_selectedGaussDigitCylinder (digits : Set ℕ) :
    (⋃ n : ℕ, selectedGaussDigitCylinder digits n) =
      Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hmem : n + 1 ∈ digits := by
      by_contra hnot
      simp [selectedGaussDigitCylinder, hnot] at hn
    have hxcyl : x ∈ firstDigitCylinder (n + 1) := by
      simpa [selectedGaussDigitCylinder, hmem] using hn
    have hxunit := firstDigitCylinder_subset_unit (n + 1) (by omega) hxcyl
    have hdigitInt :=
      (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit (n + 1)
        (by omega)).2 hxcyl
    have hdigitNat : gaussFirstDigitNat x = n + 1 := by
      have hcast := gaussFirstDigitNat_cast hxunit
      exact_mod_cast hcast.trans hdigitInt
    exact ⟨hxunit, by simpa [hdigitNat] using hmem⟩
  · rintro ⟨hxunit, hxdigit⟩
    have hq : 0 < gaussFirstDigitNat x := gaussFirstDigitNat_pos hxunit
    let n := gaussFirstDigitNat x - 1
    have hnq : n + 1 = gaussFirstDigitNat x := by
      dsimp [n]
      omega
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    have hmem : n + 1 ∈ digits := by simpa [hnq] using hxdigit
    simp only [selectedGaussDigitCylinder, if_pos hmem]
    apply (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit (n + 1)
      (by omega)).1
    rw [hnq, gaussFirstDigitNat_cast hxunit]
theorem gaussMeasure_oneDigitEvent_eq_tsum (digits : Set ℕ) :
    gaussMeasure (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) =
      ∑' n : ℕ, gaussMeasure (selectedGaussDigitCylinder digits n) := by
  rw [← iUnion_selectedGaussDigitCylinder digits,
    measure_iUnion (pairwise_disjoint_selectedGaussDigitCylinder digits)
      (measurableSet_selectedGaussDigitCylinder digits)]
theorem gaussMeasure_selectedDigitCylinder_inter_preimage_le
    (digits : Set ℕ) (n : ℕ) {B : Set ℝ} (hBM : MeasurableSet B) :
    gaussMeasure
        (selectedGaussDigitCylinder digits n ∩ gaussMap ⁻¹' B) ≤
      6 * gaussMeasure (selectedGaussDigitCylinder digits n) *
        gaussMeasure B := by
  classical
  unfold selectedGaussDigitCylinder
  split_ifs with hmem
  · exact gaussMeasure_firstDigitCylinder_inter_preimage_le (by omega) hBM
  · simp
theorem gaussMeasure_oneDigitEvent_inter_preimage_le
    (digits : Set ℕ) {B : Set ℝ} (hBM : MeasurableSet B) :
    gaussMeasure
        ((Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) ∩
          gaussMap ⁻¹' B) ≤
      6 * gaussMeasure
          (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) *
        gaussMeasure B := by
  have hset :
      (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) ∩
          gaussMap ⁻¹' B =
        ⋃ n : ℕ, selectedGaussDigitCylinder digits n ∩ gaussMap ⁻¹' B := by
    rw [← iUnion_selectedGaussDigitCylinder digits, iUnion_inter]
  rw [hset, measure_iUnion]
  · calc
      (∑' n : ℕ, gaussMeasure
          (selectedGaussDigitCylinder digits n ∩ gaussMap ⁻¹' B)) ≤
          ∑' n : ℕ, 6 * gaussMeasure
            (selectedGaussDigitCylinder digits n) * gaussMeasure B :=
        ENNReal.tsum_le_tsum fun n =>
          gaussMeasure_selectedDigitCylinder_inter_preimage_le digits n hBM
      _ = 6 * (∑' n : ℕ,
          gaussMeasure (selectedGaussDigitCylinder digits n)) *
            gaussMeasure B := by
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ = 6 * gaussMeasure
          (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) *
            gaussMeasure B := by
        rw [gaussMeasure_oneDigitEvent_eq_tsum digits]
  · intro m n hmn
    exact (pairwise_disjoint_selectedGaussDigitCylinder digits hmn).mono
      inter_subset_left inter_subset_left
  · intro n
    exact (measurableSet_selectedGaussDigitCylinder digits n).inter
      (hBM.preimage measurable_gaussMap)
end CF
end
section
open MeasureTheory Set
open scoped ENNReal
lemma gaussIter_succ' (x : ℝ) (j : ℕ) :
    gaussIter x (j + 1) = gaussIter (CF.gaussMap x) j :=
  Function.iterate_succ_apply gaussMap j x
lemma digit_succ' (x : ℝ) (j : ℕ) :
    digit x (j + 1) = digit (CF.gaussMap x) j := by
  unfold digit
  rw [gaussIter_succ']
lemma measurable_digit_real (j : ℕ) :
    Measurable (fun x : ℝ => (digit x j : ℝ)) := by
  have h1 : Measurable (fun x : ℝ => gaussIter x j) :=
    CF.measurable_gaussMap.iterate j
  have h2 : Measurable (fun x : ℝ => ⌊(gaussIter x j)⁻¹⌋) := h1.inv.floor
  exact (measurable_of_countable (fun n : ℤ => (n.toNat : ℝ))).comp h2
private def digitEvent (f : ℕ → ℝ) (J : Finset ℕ) : Set ℝ :=
  {x : ℝ | ∀ j ∈ J, f j ≤ (digit x j : ℝ)}
lemma measurableSet_digitEvent (f : ℕ → ℝ) (J : Finset ℕ) :
    MeasurableSet (digitEvent f J) := by
  have h : digitEvent f J = ⋂ j ∈ (J : Set ℕ), {x : ℝ | f j ≤ (digit x j : ℝ)} := by
    ext x; simp [digitEvent]
  rw [h]
  exact MeasurableSet.biInter J.countable_toSet
    (fun j _ => measurableSet_le measurable_const (measurable_digit_real j))
lemma gaussMeasure_firstDigit_ge_le {c : ℝ} (hc : 1 ≤ c) :
    CF.gaussMeasure
        (Ioc (0 : ℝ) 1 ∩ CF.gaussFirstDigitNat ⁻¹' {m : ℕ | c ≤ (m : ℝ)})
      ≤ ENNReal.ofReal (2 * c⁻¹) := by
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
  have hcinv_pos : (0 : ℝ) < c⁻¹ := inv_pos.mpr hc0
  have hcinv_le : c⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact hc
  have hsub :
      Ioc (0 : ℝ) 1 ∩ CF.gaussFirstDigitNat ⁻¹' {m : ℕ | c ≤ (m : ℝ)}
        ⊆ Ioc (0 : ℝ) c⁻¹ := by
    rintro x ⟨hx, hdx⟩
    have hdx' : c ≤ ((CF.gaussFirstDigitNat x : ℕ) : ℝ) := hdx
    have hnat : 1 ≤ CF.gaussFirstDigitNat x := by
      by_contra hcon
      have h0 : CF.gaussFirstDigitNat x = 0 := by omega
      rw [h0] at hdx'
      simp at hdx'
      linarith
    have hint : (1 : ℤ) ≤ ⌊x⁻¹⌋ := by
      have : CF.gaussFirstDigitNat x = (⌊x⁻¹⌋).toNat := rfl
      omega
    have hcast : ((CF.gaussFirstDigitNat x : ℕ) : ℝ) = ((⌊x⁻¹⌋ : ℤ) : ℝ) := by
      have h : ((CF.gaussFirstDigitNat x : ℕ) : ℤ) = ⌊x⁻¹⌋ := by
        have : CF.gaussFirstDigitNat x = (⌊x⁻¹⌋).toNat := rfl
        omega
      exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) h
    have hle : c ≤ x⁻¹ := by
      rw [hcast] at hdx'
      exact hdx'.trans (Int.floor_le _)
    exact ⟨hx.1, (le_inv_comm₀ hc0 hx.1).mp hle⟩
  refine le_trans (measure_mono hsub) ?_
  have hfin : CF.gaussMeasure (Ioc (0 : ℝ) c⁻¹) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : (CF.gaussMeasure (Ioc (0 : ℝ) c⁻¹)).toReal
      = (Real.log (1 + c⁻¹) - Real.log (1 + 0)) / Real.log 2 :=
    CF.gaussMeasure_real_Ioc le_rfl hcinv_pos.le hcinv_le
  rw [hval]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogle : Real.log (1 + c⁻¹) ≤ c⁻¹ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + c⁻¹)
    linarith
  rw [show (1 : ℝ) + 0 = 1 by ring, Real.log_one, sub_zero,
    div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
  nlinarith [hcinv_pos]
lemma gaussMeasure_preimage (A : Set ℝ) (hA : MeasurableSet A) :
    CF.gaussMeasure (CF.gaussMap ⁻¹' A)
      = CF.gaussMeasure A := by
  conv_rhs => rw [← CF.map_gaussMap_gaussMeasure]
  rw [Measure.map_apply CF.measurable_gaussMap hA]
lemma gaussMeasure_compl_unit : CF.gaussMeasure ((Ioc (0 : ℝ) 1)ᶜ) = 0 := by
  rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), CF.gaussMeasure_unit,
    measure_univ, tsub_self]
lemma gaussMeasure_digitEvent_le :
    ∀ (n : ℕ) (J : Finset ℕ) (f : ℕ → ℝ), (∀ j ∈ J, j < n) → (∀ j, 1 ≤ f j) →
      CF.gaussMeasure (digitEvent f J)
        ≤ ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) := by
  intro n
  induction n with
  | zero =>
    intro J f hJ _
    have hempty : J = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun j hj => ?_)
      exact absurd (hJ j hj) (by omega)
    subst hempty
    have huniv : digitEvent f ∅ = univ := by ext x; simp [digitEvent]
    rw [huniv, Finset.prod_empty, measure_univ]
  | succ n ih =>
    intro J f hJ hf
    set J₁ : Finset ℕ := (J.erase 0).image (fun j => j - 1) with hJ₁def
    set f₁ : ℕ → ℝ := fun k => f (k + 1) with hf₁def
    set B : Set ℝ := digitEvent f₁ J₁ with hBdef
    have hBM : MeasurableSet B := measurableSet_digitEvent _ _
    have hJ₁lt : ∀ k ∈ J₁, k < n := by
      intro k hk
      rw [hJ₁def, Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have hjJ : j ∈ J := Finset.mem_of_mem_erase hj
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have := hJ j hjJ
      omega
    have hIH := ih J₁ f₁ hJ₁lt (fun k => hf (k + 1))
    have hshift : digitEvent f (J.erase 0) = CF.gaussMap ⁻¹' B := by
      ext x
      simp only [hBdef, digitEvent, mem_setOf_eq, mem_preimage, hJ₁def, hf₁def,
        Finset.mem_image]
      constructor
      · rintro h k ⟨j, hj, rfl⟩
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hjj : j - 1 + 1 = j := by omega
        rw [← digit_succ' x (j - 1), hjj]
        exact h j hj
      · intro h j hj
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hjj : j - 1 + 1 = j := by omega
        have hmem : ∃ a ∈ J.erase 0, a - 1 = j - 1 := ⟨j, hj, rfl⟩
        have := h (j - 1) hmem
        rw [← digit_succ' x (j - 1), hjj] at this
        exact this
    have hprodshift : ∏ k ∈ J₁, ENNReal.ofReal (12 * (f₁ k)⁻¹)
        = ∏ j ∈ J.erase 0, ENNReal.ofReal (12 * (f j)⁻¹) := by
      rw [hJ₁def, Finset.prod_image ?inj]
      case inj =>
        intro a ha b hb hab
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
        have hab' : a - 1 = b - 1 := hab
        omega
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hjj : j - 1 + 1 = j := by omega
      rw [hf₁def]
      simp only [hjj]
    by_cases h0 : (0 : ℕ) ∈ J
    ·
      set digits : Set ℕ := {m : ℕ | f 0 ≤ (m : ℝ)} with hdigitsdef
      set G : Set ℝ := Ioc (0 : ℝ) 1 ∩ CF.gaussFirstDigitNat ⁻¹' digits with hGdef
      have hsub : digitEvent f J ⊆ (G ∩ CF.gaussMap ⁻¹' B) ∪ (Ioc (0 : ℝ) 1)ᶜ := by
        intro x hx
        by_cases hxu : x ∈ Ioc (0 : ℝ) 1
        · left
          refine ⟨⟨hxu, ?_⟩, ?_⟩
          · show f 0 ≤ ((CF.gaussFirstDigitNat x : ℕ) : ℝ)
            exact hx 0 h0
          · have hx' : x ∈ digitEvent f (J.erase 0) :=
              fun j hj => hx j (Finset.mem_of_mem_erase hj)
            rw [hshift] at hx'
            exact hx'
        · right; exact hxu
      have hGle : CF.gaussMeasure G ≤ ENNReal.ofReal (2 * (f 0)⁻¹) :=
        gaussMeasure_firstDigit_ge_le (hf 0)
      calc CF.gaussMeasure (digitEvent f J)
          ≤ CF.gaussMeasure
              ((G ∩ CF.gaussMap ⁻¹' B) ∪ (Ioc (0 : ℝ) 1)ᶜ) := measure_mono hsub
        _ ≤ CF.gaussMeasure (G ∩ CF.gaussMap ⁻¹' B)
              + CF.gaussMeasure ((Ioc (0 : ℝ) 1)ᶜ) := measure_union_le _ _
        _ = CF.gaussMeasure (G ∩ CF.gaussMap ⁻¹' B) := by
              rw [gaussMeasure_compl_unit, add_zero]
        _ ≤ 6 * CF.gaussMeasure G * CF.gaussMeasure B :=
              CF.gaussMeasure_oneDigitEvent_inter_preimage_le digits hBM
        _ ≤ 6 * ENNReal.ofReal (2 * (f 0)⁻¹)
              * ∏ k ∈ J₁, ENNReal.ofReal (12 * (f₁ k)⁻¹) :=
              mul_le_mul' (mul_le_mul' le_rfl hGle) hIH
        _ = ENNReal.ofReal (12 * (f 0)⁻¹)
              * ∏ j ∈ J.erase 0, ENNReal.ofReal (12 * (f j)⁻¹) := by
              rw [hprodshift]
              congr 1
              rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp,
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
              congr 1
              ring
        _ = ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) :=
              Finset.mul_prod_erase J (fun j => ENNReal.ofReal (12 * (f j)⁻¹)) h0
    ·
      have herase : J.erase 0 = J := Finset.erase_eq_of_notMem h0
      have heq : digitEvent f J = CF.gaussMap ⁻¹' B := by
        rw [← herase]; exact hshift
      rw [heq, gaussMeasure_preimage B hBM, hBdef]
      calc CF.gaussMeasure (digitEvent f₁ J₁)
          ≤ ∏ k ∈ J₁, ENNReal.ofReal (12 * (f₁ k)⁻¹) := hIH
        _ = ∏ j ∈ J.erase 0, ENNReal.ofReal (12 * (f j)⁻¹) := hprodshift
        _ = ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) := by rw [herase]
theorem digit_tail_product :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (js : Fin s → ℕ) (A : Fin s → ℝ),
      Function.Injective js → (∀ i, 1 ≤ A i) →
      (MeasureTheory.volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ i, A i ≤ (digit α (js i) : ℝ)}).toReal
        ≤ C ^ s * ∏ i, (A i)⁻¹ := by
  refine ⟨24, by norm_num, ?_⟩
  intro s js A hinj hA
  have hApos : ∀ i, (0 : ℝ) < A i := fun i => lt_of_lt_of_le zero_lt_one (hA i)
  have hprodnn : (0 : ℝ) ≤ ∏ i, (A i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => (inv_pos.mpr (hApos i)).le)
  set S : Set ℝ := {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, A i ≤ (digit α (js i) : ℝ)} with hSdef
  rcases Nat.eq_zero_or_pos s with hs | hs
  ·
    subst hs
    have hsub : S ⊆ Ioo (0 : ℝ) 1 := fun x hx => hx.1
    have : volume S ≤ 1 := by
      refine le_trans (measure_mono hsub) ?_
      rw [Real.volume_Ioo]
      simp
    calc (volume S).toReal ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono (by simp) this
      _ = 1 := by simp
      _ ≤ (24 : ℝ) ^ 0 * ∏ i : Fin 0, (A i)⁻¹ := by simp
  set J : Finset ℕ := Finset.image js Finset.univ with hJdef
  set f : ℕ → ℝ := Function.extend js A (fun _ => 1) with hfdef
  have hfjs : ∀ i, f (js i) = A i := fun i => hinj.extend_apply A (fun _ => 1) i
  have hf1 : ∀ j, 1 ≤ f j := by
    intro j
    by_cases h : ∃ i, js i = j
    · obtain ⟨i, rfl⟩ := h
      rw [hfjs i]; exact hA i
    · rw [hfdef, Function.extend_apply' _ _ _ h]
  set E : Set ℝ := Ioc (0 : ℝ) 1 ∩ digitEvent f J with hEdef
  have hEM : MeasurableSet E := measurableSet_Ioc.inter (measurableSet_digitEvent _ _)
  have hEsub : E ⊆ Ioc (0 : ℝ) 1 := inter_subset_left
  have hSE : S ⊆ E := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨⟨hx1.1, hx1.2.le⟩, ?_⟩
    intro j hj
    rw [hJdef, Finset.mem_image] at hj
    obtain ⟨i, -, rfl⟩ := hj
    rw [hfjs i]
    exact hx2 i
  have hgauss : CF.gaussMeasure E ≤ ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) := by
    refine le_trans (measure_mono inter_subset_right) ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ j ∈ J, j < n := by
      refine ⟨(J.sup id) + 1, fun j hj => ?_⟩
      have h := Finset.le_sup (f := id) hj
      simp only [id_eq] at h
      omega
    exact gaussMeasure_digitEvent_le n J f hn hf1
  have hae : ∀ᵐ x ∂(CF.gaussMeasure.restrict E),
      CF.lebesgueOverGaussDensity x ≤ 2 := by
    refine (ae_restrict_iff' hEM).mpr (Filter.Eventually.of_forall (fun x hx => ?_))
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨(hEsub hx).1.le, (hEsub hx).2⟩
    have hb := (CF.lebesgueOverGaussDensityReal_bounds hx1).2
    have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    calc CF.lebesgueOverGaussDensity x
        = ENNReal.ofReal (CF.lebesgueOverGaussDensityReal x) := rfl
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 := by simp
  have hleb : volume E ≤ 2 * CF.gaussMeasure E := by
    have h1 : volume E = (volume.restrict (Ioc (0 : ℝ) 1)) E := by
      rw [Measure.restrict_apply hEM, inter_eq_self_of_subset_left hEsub]
    rw [h1, ← CF.gaussMeasure_withDensity_lebesgueOverGaussDensity,
      withDensity_apply _ hEM]
    calc ∫⁻ x in E, CF.lebesgueOverGaussDensity x ∂CF.gaussMeasure
        ≤ ∫⁻ _ in E, 2 ∂CF.gaussMeasure := lintegral_mono_ae hae
      _ = 2 * CF.gaussMeasure E := setLIntegral_const _ _
  have hprodJ : ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹)
      = ∏ i, ENNReal.ofReal (12 * (A i)⁻¹) := by
    rw [hJdef, Finset.prod_image (fun a _ b _ hab => hinj hab)]
    exact Finset.prod_congr rfl (fun i _ => by rw [hfjs i])
  have hprodReal : ∏ i, ENNReal.ofReal (12 * (A i)⁻¹)
      = ENNReal.ofReal (12 ^ s * ∏ i, (A i)⁻¹) := by
    rw [← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => by have := hApos i; positivity), Finset.prod_mul_distrib,
      Finset.prod_const]
    simp
  have hfinal : volume S ≤ ENNReal.ofReal (2 * (12 ^ s * ∏ i, (A i)⁻¹)) := by
    calc volume S ≤ volume E := measure_mono hSE
      _ ≤ 2 * CF.gaussMeasure E := hleb
      _ ≤ 2 * ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) := by
            exact mul_le_mul' le_rfl hgauss
      _ = 2 * ENNReal.ofReal (12 ^ s * ∏ i, (A i)⁻¹) := by rw [hprodJ, hprodReal]
      _ = ENNReal.ofReal (2 * (12 ^ s * ∏ i, (A i)⁻¹)) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have htoReal : (volume S).toReal ≤ 2 * (12 ^ s * ∏ i, (A i)⁻¹) := by
    refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal) ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  refine le_trans htoReal ?_
  have h2 : (2 : ℝ) ≤ 2 ^ s := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hpow : (2 : ℝ) * 12 ^ s ≤ 24 ^ s := by
    have h12 : (0 : ℝ) < 12 ^ s := by positivity
    calc (2 : ℝ) * 12 ^ s ≤ 2 ^ s * 12 ^ s := by nlinarith
      _ = 24 ^ s := by rw [← mul_pow]; norm_num
  calc 2 * (12 ^ s * ∏ i, (A i)⁻¹) = (2 * 12 ^ s) * ∏ i, (A i)⁻¹ := by ring
    _ ≤ 24 ^ s * ∏ i, (A i)⁻¹ := by
        exact mul_le_mul_of_nonneg_right hpow hprodnn
end
section
open Set MeasureTheory Filter
namespace LargeDeviation
lemma one_lt_lyapunov : 1 < lyapunov := by
  have hpi : 3.141592 < Real.pi := Real.pi_gt_d6
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [lyapunov, lt_div_iff₀ (by positivity)]
  nlinarith
lemma lyapunov_lt_two : lyapunov < 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rw [lyapunov, div_lt_iff₀ (by positivity)]
  nlinarith
lemma lyapunov_pos' : 0 < lyapunov := lt_trans one_pos one_lt_lyapunov
end LargeDeviation
end
section
open Set
namespace LargeDeviation
lemma numer_denom_det (α : ℝ) (k : ℕ) :
    (numer α (k + 1) : ℤ) * (denom α k : ℤ)
      - (numer α k : ℤ) * (denom α (k + 1) : ℤ) = (-1) ^ k := by
  induction k with
  | zero =>
    show (numer α 1 : ℤ) * (denom α 0 : ℤ)
        - (numer α 0 : ℤ) * (denom α 1 : ℤ) = (-1) ^ 0
    have h1 : numer α 1 = 1 := rfl
    have h0 : numer α 0 = 0 := rfl
    have hd0 : denom α 0 = 1 := rfl
    rw [h1, h0, hd0]
    norm_num
  | succ k ih =>
    show (numer α (k + 2) : ℤ) * (denom α (k + 1) : ℤ)
        - (numer α (k + 1) : ℤ) * (denom α (k + 2) : ℤ) = (-1) ^ (k + 1)
    have hn : numer α (k + 2) = digit α (k + 1) * numer α (k + 1) + numer α k := rfl
    have hd : denom α (k + 2) = digit α (k + 1) * denom α (k + 1) + denom α k := rfl
    rw [hn, hd]
    push_cast
    linear_combination (-1 : ℤ) * ih
lemma one_le_denom {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (j : ℕ) : 1 ≤ denom α j := by
  have key : ∀ j : ℕ, 1 ≤ denom α j ∧ 1 ≤ denom α (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨(rfl : denom α 0 = 1).ge, ?_⟩
      have h1 : denom α 1 = digit α 0 := rfl
      rw [h1]
      exact one_le_digit hα hirr 0
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      show 1 ≤ denom α (j + 2)
      have h : denom α (j + 2) = digit α (j + 1) * denom α (j + 1) + denom α j := rfl
      rw [h]
      exact le_trans ih.1 (Nat.le_add_left _ _)
  exact (key j).1
lemma denom_le_denom_succ {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (j : ℕ) : denom α j ≤ denom α (j + 1) := by
  cases j with
  | zero =>
    show denom α 0 ≤ denom α 1
    have h0 : denom α 0 = 1 := rfl
    have h1 : denom α 1 = digit α 0 := rfl
    rw [h0, h1]
    exact one_le_digit hα hirr 0
  | succ j =>
    show denom α (j + 1) ≤ denom α (j + 2)
    have h : denom α (j + 2) = digit α (j + 1) * denom α (j + 1) + denom α j := rfl
    rw [h]
    have ha := one_le_digit hα hirr (j + 1)
    exact le_trans (le_mul_of_one_le_left (Nat.zero_le _) ha) (Nat.le_add_right _ _)
lemma betaProd_pos {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (k : ℕ) : 0 < betaProd α k := by
  have h : betaProd α k = ∏ i ∈ Finset.range (k + 1), gaussIter α i := rfl
  rw [h]
  exact Finset.prod_pos fun i _ => (gaussIter_mem_Ioo hα hirr i).1
lemma denom_mul_betaProd_identity {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (k : ℕ) :
    (denom α (k + 1) : ℝ) * betaProd α k
      + (denom α k : ℝ) * betaProd α (k + 1) = 1 := by
  have hb1 := betaProd_eq_convergent hα hirr k
  have hb2 := betaProd_eq_convergent hα hirr (k + 1)
  have hdetR : (numer α (k + 1) : ℝ) * (denom α k : ℝ)
      - (numer α k : ℝ) * (denom α (k + 1) : ℝ) = (-1) ^ k := by
    exact_mod_cast numer_denom_det α k
  have hpow : ((-1 : ℝ)) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hb1, hb2]
  linear_combination ((-1 : ℝ)) ^ k * hdetR + hpow
lemma betaProd_le_inv_denom {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (k : ℕ) :
    betaProd α k ≤ 1 / (denom α (k + 1) : ℝ) := by
  have hid := denom_mul_betaProd_identity hα hirr k
  have hq1 : (1 : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast one_le_denom hα hirr (k + 1)
  have hqpos : (0 : ℝ) < (denom α (k + 1) : ℝ) := lt_of_lt_of_le one_pos hq1
  have hnn : 0 ≤ (denom α k : ℝ) * betaProd α (k + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (betaProd_pos hα hirr (k + 1)).le
  rw [le_div_iff₀ hqpos]
  nlinarith [hid, hnn]
lemma inv_denom_le_betaProd {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (k : ℕ) :
    1 / (2 * (denom α (k + 1) : ℝ)) ≤ betaProd α k := by
  have hid := denom_mul_betaProd_identity hα hirr k
  have hq1 : (1 : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast one_le_denom hα hirr (k + 1)
  have hqpos : (0 : ℝ) < (denom α (k + 1) : ℝ) := lt_of_lt_of_le one_pos hq1
  have hqle : (denom α k : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast denom_le_denom_succ hα hirr k
  have hbpos := betaProd_pos hα hirr k
  have hx := gaussIter_mem_Ioo hα hirr (k + 1)
  have hble : betaProd α (k + 1) ≤ betaProd α k := by
    rw [betaProd_succ α k]
    nlinarith [hx.2, hbpos]
  have h2 : 1 ≤ 2 * (denom α (k + 1) : ℝ) * betaProd α k := by
    nlinarith [hid, mul_nonneg (sub_nonneg.mpr hqle) hbpos.le,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (denom α k : ℝ)) (sub_nonneg.mpr hble)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h2]
end LargeDeviation
end
section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace P42Cases
private def Display20 (C δ c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ 2 * mIndex n →
    volume.real {α ∈ Ioo (0 : ℝ) 1 |
        ¬ (Real.exp (lyapunov * (j : ℝ) - δ * Hscale n) ≤ (denom α j : ℝ)
            ∧ (denom α j : ℝ) ≤ Real.exp (lyapunov * (j : ℝ) + δ * Hscale n))}
      ≤ C * Real.exp (-c * Real.sqrt (Lnorm n))
end P42Cases
end
section
open Set MeasureTheory Filter
namespace LargeDeviation
lemma one_le_denom_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    1 ≤ denom α j := by
  have hd0 : 1 ≤ digit α 0 := by
    have h1 : (1 : ℝ) < α⁻¹ := by
      rw [lt_inv_comm₀ one_pos hα.1]
      simpa using hα.2
    have hfl : (1 : ℤ) ≤ ⌊α⁻¹⌋ :=
      Int.le_floor.mpr (by exact_mod_cast h1.le)
    have hd : digit α 0 = ⌊α⁻¹⌋.toNat := rfl
    rw [hd]
    omega
  have key : ∀ j : ℕ, 1 ≤ denom α j ∧ 1 ≤ denom α (j + 1) := by
    intro j
    induction j with
    | zero =>
      exact ⟨le_refl _, by rw [show denom α 1 = digit α 0 from rfl]; exact hd0⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have h : denom α (j + 2) = digit α (j + 1) * denom α (j + 1) + denom α j := rfl
      rw [h]
      exact le_trans ih.1 (Nat.le_add_left _ _)
  exact (key j).1
private lemma log_le_rpow_sixteenth {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 16 * y ^ ((1 : ℝ) / 16) := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hr0 : 0 < y ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hy0 _
  have h1 : Real.log (y ^ ((1 : ℝ) / 16)) ≤ y ^ ((1 : ℝ) / 16) - 1 :=
    Real.log_le_sub_one_of_pos hr0
  have h2 : Real.log (y ^ ((1 : ℝ) / 16)) = (1 / 16) * Real.log y :=
    Real.log_rpow hy0 _
  nlinarith
theorem display20_of_deviation
    (hLD : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
      (volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
          v < |Real.log (denom α r : ℝ) - lyapunov * r|}).toReal
        ≤ C * Real.exp (-c * min (v ^ 2 / r) (v / (1 + Real.log (r + 1)) ^ 2)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ P42Cases.Display20 C δ c := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hLD
  refine ⟨C, c * min (δ ^ 2 / 2) 1, hC, by positivity, ?_⟩
  unfold P42Cases.Display20
  have hLtend : Tendsto (fun n : ℕ => Lnorm n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, max 1 ((2500 / δ) ^ (8 : ℕ)) ≤ Lnorm n :=
    hLtend.eventually_ge_atTop _
  filter_upwards [hev] with n hLn
  have hL1 : 1 ≤ Lnorm n := le_trans (le_max_left _ _) hLn
  have hL0 : 0 < Lnorm n := lt_of_lt_of_le one_pos hL1
  have hLth : (2500 / δ) ^ (8 : ℕ) ≤ Lnorm n := le_trans (le_max_right _ _) hLn
  have hHval : Hscale n = Lnorm n ^ ((3 : ℝ) / 4) := rfl
  have hH0 : 0 < Hscale n := by
    rw [hHval]; exact Real.rpow_pos_of_pos hL0 _
  have hsqrt : Real.sqrt (Lnorm n) = Lnorm n ^ ((1 : ℝ) / 2) :=
    Real.sqrt_eq_rpow (Lnorm n)
  have hsqrt0 : 0 < Real.sqrt (Lnorm n) := Real.sqrt_pos.mpr hL0
  intro j hj
  have hm : (mIndex n : ℝ) ≤ Lnorm n := by
    have h1 : (mIndex n : ℝ) ≤ Lnorm n / lyapunov := by
      rw [show mIndex n = ⌊Lnorm n / lyapunov⌋₊ from rfl]
      exact Nat.floor_le (div_nonneg hL0.le lyapunov_pos'.le)
    have h2 : Lnorm n / lyapunov ≤ Lnorm n := by
      rw [div_le_iff₀ lyapunov_pos']
      nlinarith [one_lt_lyapunov]
    exact le_trans h1 h2
  have hjL : (j : ℝ) ≤ 2 * Lnorm n := by
    have h1 : (j : ℝ) ≤ 2 * (mIndex n : ℝ) := by exact_mod_cast hj
    linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  ·
    have hδH : 0 ≤ δ * Hscale n := by positivity
    have h0 : ∀ α : ℝ, α ∈ Ioo (0 : ℝ) 1 →
        (Real.exp (lyapunov * ((0 : ℕ) : ℝ) - δ * Hscale n) ≤ (denom α 0 : ℝ)
          ∧ (denom α 0 : ℝ) ≤ Real.exp (lyapunov * ((0 : ℕ) : ℝ) + δ * Hscale n)) := by
      intro α _
      have hd : (denom α 0 : ℝ) = 1 := by
        rw [show denom α 0 = 1 from rfl]; norm_num
      rw [hd]
      constructor
      · rw [Real.exp_le_one_iff]
        simp only [Nat.cast_zero, mul_zero, zero_sub]
        linarith
      · rw [show (1 : ℝ) = Real.exp 0 from (Real.exp_zero).symm]
        apply Real.exp_le_exp.mpr
        simp only [Nat.cast_zero, mul_zero, zero_add]
        linarith
    refine le_trans (le_of_eq ?_) (by positivity)
    rw [measureReal_def,
      measure_mono_null (fun α hα => (hα.2 (h0 α hα.1)).elim) measure_empty]
    simp
  ·
    have hv0 : 0 < δ * Hscale n := mul_pos hδ hH0
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hsub : {α ∈ Ioo (0 : ℝ) 1 |
        ¬ (Real.exp (lyapunov * (j : ℝ) - δ * Hscale n) ≤ (denom α j : ℝ)
            ∧ (denom α j : ℝ) ≤ Real.exp (lyapunov * (j : ℝ) + δ * Hscale n))}
        ⊆ {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
            δ * Hscale n < |Real.log (denom α j : ℝ) - lyapunov * j|} := by
      intro α hα
      obtain ⟨hαI, hnot⟩ := hα
      refine ⟨hαI, ?_⟩
      have hq1 : (1 : ℝ) ≤ (denom α j : ℝ) := by
        exact_mod_cast one_le_denom_of_mem_Ioo hαI j
      have hq0 : (0 : ℝ) < (denom α j : ℝ) := lt_of_lt_of_le one_pos hq1
      rw [not_and_or] at hnot
      rw [lt_abs]
      rcases hnot with h | h
      · push_neg at h
        have hlog : Real.log (denom α j : ℝ) < lyapunov * (j : ℝ) - δ * Hscale n := by
          have h2 := (Real.log_lt_log_iff hq0 (Real.exp_pos _)).mpr h
          rwa [Real.log_exp] at h2
        right
        linarith
      · push_neg at h
        have hlog : lyapunov * (j : ℝ) + δ * Hscale n < Real.log (denom α j : ℝ) := by
          have h2 := (Real.log_lt_log_iff (Real.exp_pos _) hq0).mpr h
          rwa [Real.log_exp] at h2
        left
        linarith
    have hL32 : Lnorm n ^ ((3 : ℝ) / 2) = Lnorm n * Real.sqrt (Lnorm n) := by
      rw [hsqrt, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hL0,
        Real.rpow_one]
    have hv2 : (δ * Hscale n) ^ 2 = δ ^ 2 * (Lnorm n * Real.sqrt (Lnorm n)) := by
      rw [mul_pow, hHval, ← Real.rpow_natCast (Lnorm n ^ ((3 : ℝ) / 4)) 2,
        ← Real.rpow_mul hL0.le, ← hL32]
      norm_num
    have hbranch1 : (δ ^ 2 / 2) * Real.sqrt (Lnorm n)
        ≤ (δ * Hscale n) ^ 2 / (j : ℝ) := by
      rw [le_div_iff₀ hj0, hv2]
      calc δ ^ 2 / 2 * Real.sqrt (Lnorm n) * (j : ℝ)
          ≤ δ ^ 2 / 2 * Real.sqrt (Lnorm n) * (2 * Lnorm n) :=
            mul_le_mul_of_nonneg_left hjL (by positivity)
        _ = δ ^ 2 * (Lnorm n * Real.sqrt (Lnorm n)) := by ring
    have hbranch2 : Real.sqrt (Lnorm n)
        ≤ (δ * Hscale n) / (1 + Real.log ((j : ℝ) + 1)) ^ 2 := by
      have hlog0 : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hden0 : 0 < (1 + Real.log ((j : ℝ) + 1)) ^ 2 := by positivity
      rw [le_div_iff₀ hden0]
      have h3L1 : (1 : ℝ) ≤ 3 * Lnorm n := by linarith
      have hlogle : Real.log ((j : ℝ) + 1) ≤ Real.log (3 * Lnorm n) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog3L : Real.log (3 * Lnorm n) ≤ 16 * (3 * Lnorm n) ^ ((1 : ℝ) / 16) :=
        log_le_rpow_sixteenth h3L1
      have hL16pos : 0 < Lnorm n ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hL0 _
      have h316 : (3 * Lnorm n) ^ ((1 : ℝ) / 16) ≤ 3 * Lnorm n ^ ((1 : ℝ) / 16) := by
        rw [Real.mul_rpow (by norm_num) hL0.le]
        have h3 : (3 : ℝ) ^ ((1 : ℝ) / 16) ≤ 3 := by
          calc (3 : ℝ) ^ ((1 : ℝ) / 16)
              ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        nlinarith
      have hL16one : (1 : ℝ) ≤ Lnorm n ^ ((1 : ℝ) / 16) := by
        have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hL1
          (by norm_num : (0:ℝ) ≤ 1/16)
        rwa [Real.one_rpow] at h
      have hsq : (1 + Real.log ((j : ℝ) + 1)) ^ 2 ≤ 2500 * Lnorm n ^ ((1 : ℝ) / 8) := by
        have hup : 1 + Real.log ((j : ℝ) + 1) ≤ 50 * Lnorm n ^ ((1 : ℝ) / 16) := by
          calc 1 + Real.log ((j : ℝ) + 1)
              ≤ 1 + Real.log (3 * Lnorm n) := by linarith
            _ ≤ 1 + 16 * (3 * Lnorm n) ^ ((1 : ℝ) / 16) := by linarith
            _ ≤ 1 + 48 * Lnorm n ^ ((1 : ℝ) / 16) := by linarith
            _ ≤ 50 * Lnorm n ^ ((1 : ℝ) / 16) := by linarith
        have hL8 : (Lnorm n ^ ((1 : ℝ) / 16)) ^ 2 = Lnorm n ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast (Lnorm n ^ ((1 : ℝ) / 16)) 2,
            ← Real.rpow_mul hL0.le]
          norm_num
        calc (1 + Real.log ((j : ℝ) + 1)) ^ 2
            ≤ (50 * Lnorm n ^ ((1 : ℝ) / 16)) ^ 2 := by nlinarith
          _ = 2500 * Lnorm n ^ ((1 : ℝ) / 8) := by rw [mul_pow, hL8]; norm_num
      have hth : 2500 ≤ δ * Lnorm n ^ ((1 : ℝ) / 8) := by
        have h8 : 2500 / δ ≤ Lnorm n ^ ((1 : ℝ) / 8) := by
          have hpos : (0 : ℝ) ≤ 2500 / δ := by positivity
          have h := Real.rpow_le_rpow (by positivity) hLth
            (by norm_num : (0:ℝ) ≤ 1/8)
          rwa [← Real.rpow_natCast ((2500 / δ)) 8, ← Real.rpow_mul hpos,
            show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h
        rw [div_le_iff₀ hδ] at h8
        linarith
      have e1 : Real.sqrt (Lnorm n) * (2500 * Lnorm n ^ ((1 : ℝ) / 8))
          = 2500 * Lnorm n ^ ((5 : ℝ) / 8) := by
        rw [hsqrt, show (5 : ℝ) / 8 = 1 / 2 + 1 / 8 by norm_num,
          Real.rpow_add hL0]
        ring
      have e2 : δ * Hscale n = (δ * Lnorm n ^ ((1 : ℝ) / 8)) * Lnorm n ^ ((5 : ℝ) / 8) := by
        rw [hHval, show (3 : ℝ) / 4 = 1 / 8 + 5 / 8 by norm_num, Real.rpow_add hL0]
        ring
      calc Real.sqrt (Lnorm n) * (1 + Real.log ((j : ℝ) + 1)) ^ 2
          ≤ Real.sqrt (Lnorm n) * (2500 * Lnorm n ^ ((1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hsq hsqrt0.le
        _ = 2500 * Lnorm n ^ ((5 : ℝ) / 8) := e1
        _ ≤ (δ * Lnorm n ^ ((1 : ℝ) / 8)) * Lnorm n ^ ((5 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right hth (Real.rpow_pos_of_pos hL0 _).le
        _ = δ * Hscale n := e2.symm
    have hmin : (c * min (δ ^ 2 / 2) 1) * Real.sqrt (Lnorm n)
        ≤ c * min ((δ * Hscale n) ^ 2 / (j : ℝ))
            ((δ * Hscale n) / (1 + Real.log ((j : ℝ) + 1)) ^ 2) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply le_min
      · calc min (δ ^ 2 / 2) 1 * Real.sqrt (Lnorm n)
            ≤ (δ ^ 2 / 2) * Real.sqrt (Lnorm n) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hsqrt0.le
          _ ≤ (δ * Hscale n) ^ 2 / (j : ℝ) := hbranch1
      · calc min (δ ^ 2 / 2) 1 * Real.sqrt (Lnorm n)
            ≤ 1 * Real.sqrt (Lnorm n) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hsqrt0.le
          _ = Real.sqrt (Lnorm n) := one_mul _
          _ ≤ (δ * Hscale n) / (1 + Real.log ((j : ℝ) + 1)) ^ 2 := hbranch2
    have hfin := hbound j hj1 (δ * Hscale n) hv0
    calc volume.real {α ∈ Ioo (0 : ℝ) 1 |
          ¬ (Real.exp (lyapunov * (j : ℝ) - δ * Hscale n) ≤ (denom α j : ℝ)
              ∧ (denom α j : ℝ) ≤ Real.exp (lyapunov * (j : ℝ) + δ * Hscale n))}
        ≤ (volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
            δ * Hscale n < |Real.log (denom α j : ℝ) - lyapunov * j|}).toReal := by
          rw [measureReal_def]
          apply ENNReal.toReal_mono
          · refine ne_of_lt (lt_of_le_of_lt
              (measure_mono (fun α hα => hα.1)) ?_)
            rw [Real.volume_Ioo]
            norm_num
          · exact measure_mono hsub
      _ ≤ C * Real.exp (-c * min ((δ * Hscale n) ^ 2 / (j : ℝ))
            ((δ * Hscale n) / (1 + Real.log ((j : ℝ) + 1)) ^ 2)) := hfin
      _ ≤ C * Real.exp (-(c * min (δ ^ 2 / 2) 1) * Real.sqrt (Lnorm n)) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply Real.exp_le_exp.mpr
          nlinarith [hmin]
end LargeDeviation
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace TupleMeasure
section
lemma tendsto_Lnorm_atTop : Tendsto (fun n : ℕ => Lnorm n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
end
end TupleMeasure
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
namespace StopWin
lemma heightSeq_eq_zero_of_stoppingTime_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n j : ℕ) (h : stoppingTime α n ≤ j) :
    heightSeq α n j = 0 := by
  have hne : {j | heightSeq α n j = 0}.Nonempty :=
    ⟨n, heightSeq_self_eq_zero α hα hirr n⟩
  have hmem : heightSeq α n (stoppingTime α n) = 0 := Nat.sInf_mem hne
  have key : ∀ k : ℕ, heightSeq α n (stoppingTime α n + k) = 0 := by
    intro k
    induction k with
    | zero => simpa using hmem
    | succ k ih =>
      have : stoppingTime α n + (k + 1) = (stoppingTime α n + k) + 1 := by omega
      rw [this]
      exact heightSeq_succ_of_eq_zero α n _ ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact key k
lemma one_le_Estar : (1 : ℝ) ≤ Estar := by
  have h := partial_le_EstarD 1
  simpa using h
lemma Estar_pos : (0 : ℝ) < Estar := lt_of_lt_of_le one_pos one_le_Estar
lemma heightSeq_eq_zero_of_lt_denom {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n j : ℕ) (hj : 1 ≤ j) (h : (n : ℝ) < (denom α j : ℝ)) :
    heightSeq α n j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hq1 : (1 : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast LargeDeviation.one_le_denom hα hirr (k + 1)
  have hqpos : (0 : ℝ) < (denom α (k + 1) : ℝ) := lt_of_lt_of_le one_pos hq1
  have hE : 0 ≤ heightError α n (k + 1) :=
    (Set.mem_Icc.mp (heightError_mem_Icc α hα hirr n (k + 1))).1
  have hrec : heightError α n (k + 1)
      = (n : ℝ) * betaProd α k - (heightSeq α n (k + 1) : ℝ) := heightError_succ_eq α n k
  have hbeta : betaProd α k ≤ 1 / (denom α (k + 1) : ℝ) :=
    LargeDeviation.betaProd_le_inv_denom hα hirr k
  have hnnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hlt : (heightSeq α n (k + 1) : ℝ) < 1 := by
    have h1 : (heightSeq α n (k + 1) : ℝ) ≤ (n : ℝ) * betaProd α k := by linarith
    have h2 : (n : ℝ) * betaProd α k ≤ (n : ℝ) * (1 / (denom α (k + 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left hbeta hnnn
    have h3 : (n : ℝ) * (1 / (denom α (k + 1) : ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one hqpos]; exact h
    linarith
  have : heightSeq α n (k + 1) < 1 := by exact_mod_cast hlt
  omega
lemma le_denom_of_heightSeq_eq_zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (n j : ℕ) (hj : 1 ≤ j) (h : heightSeq α n j = 0) :
    (n : ℝ) ≤ 2 * Estar * (denom α j : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hq1 : (1 : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast LargeDeviation.one_le_denom hα hirr (k + 1)
  have hqpos : (0 : ℝ) < (denom α (k + 1) : ℝ) := lt_of_lt_of_le one_pos hq1
  have hE : heightError α n (k + 1) ≤ Estar :=
    (Set.mem_Icc.mp (heightError_mem_Icc α hα hirr n (k + 1))).2
  have hrec : heightError α n (k + 1)
      = (n : ℝ) * betaProd α k - (heightSeq α n (k + 1) : ℝ) := heightError_succ_eq α n k
  have hzero : (heightSeq α n (k + 1) : ℝ) = 0 := by rw [h]; norm_num
  have hnb : (n : ℝ) * betaProd α k ≤ Estar := by rw [hrec, hzero] at hE; linarith
  have hbeta : 1 / (2 * (denom α (k + 1) : ℝ)) ≤ betaProd α k :=
    LargeDeviation.inv_denom_le_betaProd hα hirr k
  have hnnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have h2 : (n : ℝ) * (1 / (2 * (denom α (k + 1) : ℝ))) ≤ Estar :=
    le_trans (mul_le_mul_of_nonneg_left hbeta hnnn) hnb
  rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
  linarith
private def trimAmt (n : ℕ) : ℕ :=
  ⌈(Hscale n + Real.log (2 * Estar) + 2 * lyapunov) / lyapunov⌉₊
lemma log_two_Estar_pos : 0 < Real.log (2 * Estar) := by
  have h := one_le_Estar
  exact Real.log_pos (by linarith)
private def trimConst : ℝ := Real.log (2 * Estar) + 2 * lyapunov + 1
lemma le_lyapunov_mul_trimAmt (n : ℕ) :
    Hscale n + Real.log (2 * Estar) + 2 * lyapunov ≤ lyapunov * (trimAmt n : ℝ) := by
  have hlam := LargeDeviation.lyapunov_pos'
  have h := Nat.le_ceil ((Hscale n + Real.log (2 * Estar) + 2 * lyapunov) / lyapunov)
  rw [← trimAmt] at h
  rw [mul_comm lyapunov ((trimAmt n : ℕ) : ℝ)]
  exact (div_le_iff₀ hlam).mp h
lemma trimAmt_le (n : ℕ) (hH : 0 ≤ Hscale n) :
    (trimAmt n : ℝ) ≤ Hscale n + trimConst := by
  have hlam1 := LargeDeviation.one_lt_lyapunov
  have hlam := LargeDeviation.lyapunov_pos'
  have hE0 := log_two_Estar_pos
  have hnum : 0 ≤ Hscale n + Real.log (2 * Estar) + 2 * lyapunov := by linarith
  have hdiv : (Hscale n + Real.log (2 * Estar) + 2 * lyapunov) / lyapunov
      ≤ Hscale n + Real.log (2 * Estar) + 2 * lyapunov := by
    rw [div_le_iff₀ hlam]
    nlinarith
  have hceil : (trimAmt n : ℝ)
      < (Hscale n + Real.log (2 * Estar) + 2 * lyapunov) / lyapunov + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [trimConst]
  linarith
theorem stoppingTime_sandwich {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    {n : ℕ} (hn : 1 ≤ n) (hA : trimAmt n ≤ mIndex n) (hone : 1 ≤ mIndex n - trimAmt n)
    (hup : Real.exp (lyapunov * ((mIndex n + trimAmt n : ℕ) : ℝ) - 1 * Hscale n)
        ≤ (denom α (mIndex n + trimAmt n) : ℝ))
    (hdown : (denom α (mIndex n - trimAmt n) : ℝ)
        ≤ Real.exp (lyapunov * ((mIndex n - trimAmt n : ℕ) : ℝ) + 1 * Hscale n)) :
    mIndex n - trimAmt n < stoppingTime α n ∧ stoppingTime α n ≤ mIndex n + trimAmt n := by
  have hlam := LargeDeviation.lyapunov_pos'
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hexpL : Real.exp (Lnorm n) = (n : ℝ) := Real.exp_log hn0
  have hL0 : 0 ≤ Lnorm n := Real.log_nonneg hnR
  have hEc := le_lyapunov_mul_trimAmt n
  have hEc0 := log_two_Estar_pos
  have hmle : lyapunov * (mIndex n : ℝ) ≤ Lnorm n := by
    have h : (mIndex n : ℝ) ≤ Lnorm n / lyapunov :=
      Nat.floor_le (div_nonneg hL0 hlam.le)
    rw [← le_div_iff₀' hlam]; exact h
  have hmgt : Lnorm n - lyapunov < lyapunov * (mIndex n : ℝ) := by
    have h : Lnorm n / lyapunov < (mIndex n : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hlam] at h
    nlinarith
  constructor
  ·
    by_contra hcon
    push_neg at hcon
    have hz : heightSeq α n (mIndex n - trimAmt n) = 0 :=
      heightSeq_eq_zero_of_stoppingTime_le hα hirr n _ hcon
    have hkey := le_denom_of_heightSeq_eq_zero hα hirr n _ hone hz
    have hcast : ((mIndex n - trimAmt n : ℕ) : ℝ) = (mIndex n : ℝ) - (trimAmt n : ℝ) :=
      Nat.cast_sub hA
    have hchain : lyapunov * ((mIndex n - trimAmt n : ℕ) : ℝ) + 1 * Hscale n
        ≤ Lnorm n - Real.log (2 * Estar) - 2 * lyapunov := by
      rw [hcast, mul_sub]
      nlinarith
    have hq : (denom α (mIndex n - trimAmt n) : ℝ)
        ≤ Real.exp (Lnorm n - Real.log (2 * Estar) - 2 * lyapunov) :=
      le_trans hdown (Real.exp_le_exp.mpr hchain)
    have hEpos : (0 : ℝ) < 2 * Estar := by linarith [Estar_pos]
    have hexpE : Real.exp (Real.log (2 * Estar)) = 2 * Estar := Real.exp_log hEpos
    have hfinal : 2 * Estar * (denom α (mIndex n - trimAmt n) : ℝ)
        ≤ Real.exp (Lnorm n - 2 * lyapunov) := by
      calc 2 * Estar * (denom α (mIndex n - trimAmt n) : ℝ)
          ≤ 2 * Estar * Real.exp (Lnorm n - Real.log (2 * Estar) - 2 * lyapunov) :=
            mul_le_mul_of_nonneg_left hq hEpos.le
        _ = Real.exp (Real.log (2 * Estar))
              * Real.exp (Lnorm n - Real.log (2 * Estar) - 2 * lyapunov) := by rw [hexpE]
        _ = Real.exp (Lnorm n - 2 * lyapunov) := by rw [← Real.exp_add]; ring_nf
    have hlt : Real.exp (Lnorm n - 2 * lyapunov) < (n : ℝ) := by
      rw [← hexpL]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  ·
    have hcast : ((mIndex n + trimAmt n : ℕ) : ℝ) = (mIndex n : ℝ) + (trimAmt n : ℝ) := by
      push_cast; ring
    have hchain : Lnorm n
        < lyapunov * ((mIndex n + trimAmt n : ℕ) : ℝ) - 1 * Hscale n := by
      rw [hcast, mul_add]
      nlinarith
    have hbig : (n : ℝ) < (denom α (mIndex n + trimAmt n) : ℝ) := by
      refine lt_of_lt_of_le ?_ hup
      rw [← hexpL]
      exact Real.exp_lt_exp.mpr hchain
    have h1 : 1 ≤ mIndex n + trimAmt n := by omega
    exact Nat.sInf_le (heightSeq_eq_zero_of_lt_denom hα hirr n _ h1 hbig)
private def bdryLen (c : ℝ) (n : ℕ) : ℕ := max ⌈c * Hscale n⌉₊ ⌈200 * Hscale n⌉₊
private def diffWindow (c : ℝ) (n : ℕ) : Finset ℕ :=
  Finset.range (bdryLen c n)
    ∪ Finset.Ico (mIndex n - (trimAmt n + bdryLen c n)) (mIndex n + trimAmt n + 1)
lemma card_diffWindow_le (c : ℝ) (n : ℕ) :
    (diffWindow c n).card ≤ 2 * bdryLen c n + 2 * trimAmt n + 1 := by
  refine le_trans (Finset.card_union_le _ _) ?_
  rw [Finset.card_range, Nat.card_Ico]
  omega
private lemma nat_sub_le_of_cast_lt {M D j : ℕ} (h : (M : ℝ) - (D : ℝ) < (j : ℝ)) :
    M - D ≤ j := by
  have h1 : (M : ℝ) < (j : ℝ) + (D : ℝ) := by linarith
  have h2 : M < j + D := by exact_mod_cast h1
  omega
theorem sdiff_subset_diffWindow {α : ℝ} (c : ℝ) (n : ℕ) (hH : 0 ≤ Hscale n)
    (hlow : mIndex n - trimAmt n < stoppingTime α n)
    (hhigh : stoppingTime α n ≤ mIndex n + trimAmt n) :
    bulkIndices c α n \ bulkJ n ⊆ diffWindow c n
      ∧ bulkJ n \ bulkIndices c α n ⊆ diffWindow c n := by
  classical
  have hc200 : ⌈200 * Hscale n⌉₊ ≤ bdryLen c n := le_max_right _ _
  have hcc : ⌈c * Hscale n⌉₊ ≤ bdryLen c n := le_max_left _ _
  have h200R : 200 * Hscale n ≤ (bdryLen c n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hc200)
  constructor
  · intro j hj
    rw [Finset.mem_sdiff, bulkIndices, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨⟨hjt, hjc⟩, hjQ⟩ := hj
    rw [diffWindow, Finset.mem_union]
    by_cases hlt : (j : ℝ) < 200 * Hscale n
    · left
      rw [Finset.mem_range]
      have : (j : ℝ) < (bdryLen c n : ℝ) := lt_of_lt_of_le hlt h200R
      exact_mod_cast this
    · right
      push_neg at hlt
      rw [bulkJ, Finset.mem_filter, Finset.mem_range] at hjQ
      push_neg at hjQ
      have hgt : (mIndex n : ℝ) - 200 * Hscale n < (j : ℝ) := by
        by_cases hjm : j < mIndex n + 1
        · exact hjQ hjm hlt
        · have : (mIndex n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.not_lt.mp hjm
          linarith
      have hge : mIndex n - bdryLen c n ≤ j :=
        nat_sub_le_of_cast_lt (by linarith)
      rw [Finset.mem_Ico]
      have hle : j ≤ mIndex n + trimAmt n := by omega
      omega
  · intro j hj
    rw [Finset.mem_sdiff, bulkJ, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨⟨hjm, _h200, hjup⟩, hjP⟩ := hj
    rw [diffWindow, Finset.mem_union]
    by_cases hlt : (j : ℝ) < c * Hscale n
    · left
      rw [Finset.mem_range]
      have hcR : c * Hscale n ≤ (bdryLen c n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hcc)
      have : (j : ℝ) < (bdryLen c n : ℝ) := lt_of_lt_of_le hlt hcR
      exact_mod_cast this
    · right
      push_neg at hlt
      rw [bulkIndices, Finset.mem_filter, Finset.mem_range] at hjP
      push_neg at hjP
      have hjt : stoppingTime α n ≤ j :=
        Nat.not_lt.mp (fun h => absurd (hjP h) (not_lt.mpr hlt))
      rw [Finset.mem_Ico]
      omega
private lemma cast_ceil_le (x : ℝ) : (⌈x⌉₊ : ℝ) ≤ |x| + 1 := by
  by_cases hx : 0 ≤ x
  · have h := Nat.ceil_lt_add_one hx
    have : |x| = x := abs_of_nonneg hx
    linarith
  · push_neg at hx
    have : ⌈x⌉₊ = 0 := by
      rw [Nat.ceil_eq_zero]; exact hx.le
    rw [this]
    have := abs_nonneg x
    simp only [Nat.cast_zero]
    linarith
lemma bdryLen_le (c : ℝ) (n : ℕ) (hH : 0 ≤ Hscale n) :
    (bdryLen c n : ℝ) ≤ (|c| + 200) * Hscale n + 1 := by
  have h1 : (⌈c * Hscale n⌉₊ : ℝ) ≤ |c| * Hscale n + 1 := by
    refine le_trans (cast_ceil_le _) ?_
    rw [abs_mul, abs_of_nonneg hH]
  have h2 : (⌈200 * Hscale n⌉₊ : ℝ) ≤ 200 * Hscale n + 1 := by
    refine le_trans (cast_ceil_le _) ?_
    rw [abs_mul, abs_of_nonneg hH]
    norm_num
  have habs : (0 : ℝ) ≤ |c| := abs_nonneg c
  rw [bdryLen, Nat.cast_max]
  refine max_le ?_ ?_ <;> nlinarith
lemma tendsto_inv_Lnorm : Tendsto (fun n : ℕ => 1 / Lnorm n) atTop (𝓝 0) := by
  simpa [Pi.inv_def] using TupleMeasure.tendsto_Lnorm_atTop.inv_tendsto_atTop
lemma tendsto_Hscale_div_Lnorm :
    Tendsto (fun n : ℕ => Hscale n / Lnorm n) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun x : ℝ => x ^ (-((1 : ℝ) / 4))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  refine (hrpow.comp TupleMeasure.tendsto_Lnorm_atTop).congr' ?_
  filter_upwards [TupleMeasure.tendsto_Lnorm_atTop.eventually_gt_atTop (0 : ℝ)] with n hL
  simp only [Function.comp_apply]
  have h1 : Lnorm n ^ ((3 : ℝ) / 4) / Lnorm n ^ ((1 : ℝ)) = Lnorm n ^ ((3 : ℝ) / 4 - 1) :=
    (Real.rpow_sub hL _ _).symm
  rw [Real.rpow_one] at h1
  rw [Hscale, h1]
  norm_num
lemma eventually_stop_room : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < Lnorm n ∧ 0 ≤ Hscale n
    ∧ trimAmt n ≤ mIndex n ∧ 1 ≤ mIndex n - trimAmt n
    ∧ mIndex n + trimAmt n ≤ 2 * mIndex n := by
  have hzero : Tendsto (fun n : ℕ =>
      Hscale n / Lnorm n + (trimConst + 2) * (1 / Lnorm n)) atTop (𝓝 0) := by
    simpa using tendsto_Hscale_div_Lnorm.add (tendsto_inv_Lnorm.const_mul (trimConst + 2))
  filter_upwards [eventually_ge_atTop 1,
    TupleMeasure.tendsto_Lnorm_atTop.eventually_gt_atTop (0 : ℝ),
    hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hL0 hsmall
  have hlam := LargeDeviation.lyapunov_pos'
  have hlam2 := LargeDeviation.lyapunov_lt_two
  have hH0 : (0 : ℝ) ≤ Hscale n := by rw [Hscale]; exact Real.rpow_nonneg hL0.le _
  have hA := trimAmt_le n hH0
  have hroom : Hscale n + (trimConst + 2) < Lnorm n / 2 := by
    have h1 : (Hscale n / Lnorm n + (trimConst + 2) * (1 / Lnorm n)) * Lnorm n
        = Hscale n + (trimConst + 2) := by field_simp
    nlinarith [mul_lt_mul_of_pos_right hsmall hL0]
  have hm : Lnorm n / lyapunov - 1 < (mIndex n : ℝ) := by
    have h : Lnorm n / lyapunov < (mIndex n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hhalf : Lnorm n / 2 ≤ Lnorm n / lyapunov :=
    div_le_div_of_nonneg_left hL0.le hlam (by linarith)
  have hkey : (trimAmt n : ℝ) + 1 ≤ (mIndex n : ℝ) := by linarith
  have hcast : trimAmt n + 1 ≤ mIndex n := by exact_mod_cast hkey
  exact ⟨hn, hL0, hH0, by omega, by omega, by omega⟩
private def stopBad (n : ℕ) : Set ℝ :=
  {α ∈ Ioo (0 : ℝ) 1 | ¬ (Irrational α ∧
      (mIndex n - trimAmt n < stoppingTime α n ∧ stoppingTime α n ≤ mIndex n + trimAmt n))}
end StopWin
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
namespace Master
lemma continuous_cauchyLimitCDF : Continuous cauchyLimitCDF := by
  unfold cauchyLimitCDF
  fun_prop
lemma cauchyLimitCDF_pos_iff (y : ℝ) : 1 / 2 < cauchyLimitCDF y ↔ 0 < y := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hinv : (0 : ℝ) < 1 / Real.pi := by positivity
  constructor
  · intro h
    unfold cauchyLimitCDF at h
    have h1 : 0 < (1 / Real.pi) * Real.arctan (2 * Real.pi * y) := by linarith
    have h2 : 0 < Real.arctan (2 * Real.pi * y) := by
      by_contra hc
      push_neg at hc
      nlinarith
    have h3 : (0 : ℝ) < 2 * Real.pi * y := by
      by_contra hc
      push_neg at hc
      have := Real.arctan_mono hc
      rw [Real.arctan_zero] at this
      linarith
    nlinarith
  · intro h
    unfold cauchyLimitCDF
    have h3 : (0 : ℝ) < 2 * Real.pi * y := by positivity
    have h2 : 0 < Real.arctan (2 * Real.pi * y) := by
      have := Real.arctan_strictMono (a := (0:ℝ)) (b := 2 * Real.pi * y) h3
      rwa [Real.arctan_zero] at this
    nlinarith
lemma cauchyLimitCDF_neg_iff (y : ℝ) : cauchyLimitCDF y < 1 / 2 ↔ y < 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hinv : (0 : ℝ) < 1 / Real.pi := by positivity
  constructor
  · intro h
    unfold cauchyLimitCDF at h
    have h1 : (1 / Real.pi) * Real.arctan (2 * Real.pi * y) < 0 := by linarith
    have h2 : Real.arctan (2 * Real.pi * y) < 0 := by
      by_contra hc
      push_neg at hc
      nlinarith
    have h3 : (2 * Real.pi * y) < 0 := by
      by_contra hc
      push_neg at hc
      have := Real.arctan_mono hc
      rw [Real.arctan_zero] at this
      linarith
    nlinarith
  · intro h
    unfold cauchyLimitCDF
    have h3 : (2 * Real.pi * y) < 0 := by nlinarith
    have h2 : Real.arctan (2 * Real.pi * y) < 0 := by
      have := Real.arctan_strictMono (a := 2 * Real.pi * y) (b := (0:ℝ)) h3
      rwa [Real.arctan_zero] at this
    nlinarith
lemma ae_irrational : ∀ᵐ α : ℝ, Irrational α := by
  have hc : (Set.range ((↑) : ℚ → ℝ)).Countable := Set.countable_range _
  have h0 : volume (Set.range ((↑) : ℚ → ℝ)) = 0 := hc.measure_zero volume
  have hset : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
    ext x; simp [Irrational]
  rw [ae_iff, hset]; exact h0
lemma sawtooth_one_sub {α : ℝ} (hirr : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    sawtooth ((k : ℝ) * (1 - α)) = -sawtooth ((k : ℝ) * α) := by
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hirrk : Irrational ((k : ℝ) * α) := by
    simpa using hirr.natCast_mul (by omega : k ≠ 0)
  have hfr : Int.fract ((k : ℝ) * α) ≠ 0 := by
    intro h
    have : ((k : ℝ) * α) = (⌊(k : ℝ) * α⌋ : ℤ) := by
      have := Int.fract_add_floor ((k : ℝ) * α)
      rw [h] at this; linarith [this]
    exact hirrk.ne_int _ this
  have hrw : (k : ℝ) * (1 - α) = ((k : ℤ) : ℝ) + (-((k : ℝ) * α)) := by
    push_cast; ring
  unfold sawtooth
  rw [hrw, Int.fract_intCast_add, Int.fract_neg hfr]
  ring
lemma rotationSum_one_sub {α : ℝ} (hirr : Irrational α) (N : ℕ) :
    rotationSum N (1 - α) = -rotationSum N α := by
  unfold rotationSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact sawtooth_one_sub hirr (Finset.mem_Icc.mp hk).1
lemma normalizedRotationSum_one_sub {α : ℝ} (hirr : Irrational α) (N : ℕ) :
    normalizedRotationSum N (1 - α) = -normalizedRotationSum N α := by
  unfold normalizedRotationSum
  rw [rotationSum_one_sub hirr N, neg_div]
lemma measurable_normalizedRotationSum (N : ℕ) :
    Measurable (fun α : ℝ => normalizedRotationSum N α) := by
  unfold normalizedRotationSum rotationSum sawtooth
  refine Measurable.div_const ?_ _
  exact Finset.measurable_sum _ fun k _ =>
    measurable_const.sub (measurable_fract.comp (measurable_id.const_mul _))
private def cut (N : ℕ) (S : Set ℝ) : Set ℝ :=
  Ioo (0 : ℝ) 1 ∩ (fun α : ℝ => normalizedRotationSum N α) ⁻¹' S
lemma measurableSet_cut (N : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (cut N S) :=
  measurableSet_Ioo.inter ((measurable_normalizedRotationSum N) hS)
lemma cut_le_eq (N : ℕ) (y : ℝ) :
    {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α ≤ y} = cut N (Iic y) := by
  ext α; simp [cut, and_comm]
lemma volume_cut_le_one (N : ℕ) (S : Set ℝ) : volume (cut N S) ≤ 1 := by
  have h := measure_mono (μ := volume) (Set.inter_subset_left (s := Ioo (0 : ℝ) 1)
    (t := (fun α : ℝ => normalizedRotationSum N α) ⁻¹' S))
  simpa [cut, Real.volume_Ioo] using h
lemma volume_cut_ne_top (N : ℕ) (S : Set ℝ) : volume (cut N S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (volume_cut_le_one N S)
lemma volume_cut_neg (N : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    volume (cut N (-S)) = volume (cut N S) := by
  have hmp : MeasurePreserving (fun α : ℝ => 1 - α) volume volume :=
    volume.measurePreserving_sub_left 1
  have hpre : (fun α : ℝ => 1 - α) ⁻¹' (cut N S) =ᵐ[volume] cut N (-S) := by
    filter_upwards [ae_irrational] with α hirr
    have h1 : (1 : ℝ) - α ∈ Ioo (0 : ℝ) 1 ↔ α ∈ Ioo (0 : ℝ) 1 := by
      simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have h2 : normalizedRotationSum N (1 - α) = -normalizedRotationSum N α :=
      normalizedRotationSum_one_sub hirr N
    show ((1 : ℝ) - α ∈ cut N S) = (α ∈ cut N (-S))
    have hS' : ∀ x : ℝ, (-x ∈ S) ↔ (x ∈ -S) := by
      intro x; simp [Set.mem_neg]
    simp only [cut, Set.mem_inter_iff, Set.mem_preimage, h2, eq_iff_iff]
    rw [h1, hS' (normalizedRotationSum N α)]
  rw [← measure_congr hpre, hmp.measure_preimage (measurableSet_cut N hS).nullMeasurableSet]
lemma half_le_distributionValue_zero (N : ℕ) :
    (1 : ℝ) / 2 ≤ distributionValue N 0 := by
  have hsym : volume (cut N (Ici (0 : ℝ))) = volume (cut N (Iic (0 : ℝ))) := by
    have h : (-(Iic (0 : ℝ))) = Ici (0 : ℝ) := by
      simp [Set.neg_Iic]
    rw [← h]
    exact volume_cut_neg N measurableSet_Iic
  have hcover : Ioo (0 : ℝ) 1 ⊆ cut N (Iic (0 : ℝ)) ∪ cut N (Ici (0 : ℝ)) := by
    intro α hα
    rcases le_or_gt (normalizedRotationSum N α) 0 with h | h
    · exact Or.inl ⟨hα, h⟩
    · exact Or.inr ⟨hα, h.le⟩
  have h1 : (1 : ℝ≥0∞) ≤ volume (cut N (Iic (0 : ℝ))) + volume (cut N (Ici (0 : ℝ))) := by
    calc (1 : ℝ≥0∞) = volume (Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
      _ ≤ volume (cut N (Iic (0 : ℝ)) ∪ cut N (Ici (0 : ℝ))) := measure_mono hcover
      _ ≤ _ := measure_union_le _ _
  rw [hsym] at h1
  have h2 : (1 : ℝ≥0∞) ≤ 2 * volume (cut N (Iic (0 : ℝ))) := by
    rw [two_mul]; exact h1
  have hfin := volume_cut_ne_top N (Iic (0 : ℝ))
  have h3 : (1 : ℝ) ≤ 2 * (volume (cut N (Iic (0 : ℝ)))).toReal := by
    have := ENNReal.toReal_mono (by finiteness) h2
    simpa [ENNReal.toReal_mul] using this
  unfold distributionValue
  rw [cut_le_eq]
  linarith
lemma distributionValue_le_half_of_neg (N : ℕ) {y : ℝ} (hy : y < 0) :
    distributionValue N y ≤ (1 : ℝ) / 2 := by
  have hsym : volume (cut N (Ici (-y))) = volume (cut N (Iic y)) := by
    have h : (-(Iic y)) = Ici (-y) := Set.neg_Iic y
    rw [← h]; exact volume_cut_neg N measurableSet_Iic
  have hdisj : Disjoint (cut N (Iic y)) (cut N (Ici (-y))) := by
    rw [Set.disjoint_left]
    rintro α ⟨_, hle⟩ ⟨_, hge⟩
    simp only [Set.mem_preimage, mem_Iic] at hle
    simp only [Set.mem_preimage, mem_Ici] at hge
    linarith
  have hsub : cut N (Iic y) ∪ cut N (Ici (-y)) ⊆ Ioo (0 : ℝ) 1 := by
    rintro α (h | h) <;> exact h.1
  have h1 : volume (cut N (Iic y)) + volume (cut N (Ici (-y))) ≤ 1 := by
    rw [← measure_union hdisj (measurableSet_cut N measurableSet_Ici)]
    calc volume (cut N (Iic y) ∪ cut N (Ici (-y))) ≤ volume (Ioo (0 : ℝ) 1) :=
          measure_mono hsub
      _ = 1 := by simp [Real.volume_Ioo]
  rw [hsym] at h1
  have h2 : 2 * volume (cut N (Iic y)) ≤ 1 := by rw [two_mul]; exact h1
  have h3 : 2 * (volume (cut N (Iic y))).toReal ≤ 1 := by
    have := ENNReal.toReal_mono (by finiteness) h2
    simpa [ENNReal.toReal_mul] using this
  unfold distributionValue
  rw [cut_le_eq]
  linarith
lemma monotone_distributionValue (N : ℕ) : Monotone (distributionValue N) := by
  intro a b hab
  unfold distributionValue
  refine ENNReal.toReal_mono ?_ (measure_mono ?_)
  · exact (cut_le_eq N b) ▸ volume_cut_ne_top N (Iic b)
  · rintro α ⟨hα, h⟩; exact ⟨hα, h.trans hab⟩
lemma half_le_distributionValue_of_nonneg (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 : ℝ) / 2 ≤ distributionValue N y :=
  le_trans (half_le_distributionValue_zero N) (monotone_distributionValue N hy)
private def ShiftedCauchyLimit (cs : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, Tendsto (fun N : ℕ =>
      (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α - cs N ≤ x}).toReal)
    atTop (𝓝 (cauchyLimitCDF x))
lemma shifted_eq_distributionValue (cs : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α - cs N ≤ x}).toReal
      = distributionValue N (x + cs N) := by
  unfold distributionValue
  have hset : {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α - cs N ≤ x}
      = {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α ≤ x + cs N} := by
    ext α
    simp only [Set.mem_setOf_eq, and_congr_right_iff]
    intro _
    constructor <;> intro h <;> linarith
  rw [hset]
theorem tendsto_center_zero {cs : ℕ → ℝ} (h : ShiftedCauchyLimit cs) :
    Tendsto cs atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  ·
    set y : ℝ := a / 2 with hy
    have hy0 : 0 < -y := by simp only [hy]; linarith
    have hlim := h (-y)
    have hgt : (1 : ℝ) / 2 < cauchyLimitCDF (-y) := (cauchyLimitCDF_pos_iff (-y)).mpr hy0
    have hev : ∀ᶠ N in atTop,
        (1 : ℝ) / 2 < (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
          normalizedRotationSum N α - cs N ≤ -y}).toReal :=
      hlim.eventually (eventually_gt_nhds hgt)
    filter_upwards [hev] with N hN
    rw [shifted_eq_distributionValue] at hN
    by_contra hc
    push_neg at hc
    have : -y + cs N < 0 := by simp only [hy] at hc ⊢; linarith
    exact absurd hN (not_lt.mpr (distributionValue_le_half_of_neg N this))
  ·
    set y : ℝ := -(a / 2) with hy
    have hy0 : y < 0 := by simp only [hy]; linarith
    have hlim := h y
    have hlt : cauchyLimitCDF y < (1 : ℝ) / 2 := (cauchyLimitCDF_neg_iff y).mpr hy0
    have hev : ∀ᶠ N in atTop,
        (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
          normalizedRotationSum N α - cs N ≤ y}).toReal < (1 : ℝ) / 2 :=
      hlim.eventually (eventually_lt_nhds hlt)
    filter_upwards [hev] with N hN
    rw [shifted_eq_distributionValue] at hN
    by_contra hc
    push_neg at hc
    have h0 : 0 ≤ y + cs N := by simp only [hy] at hc ⊢; linarith
    exact absurd hN (not_lt.mpr (half_le_distributionValue_of_nonneg N h0))
theorem erdos1002Conclusion_of_shifted {cs : ℕ → ℝ} (h : ShiftedCauchyLimit cs) :
    Erdos1002Conclusion := by
  have hcs := tendsto_center_zero h
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁F⟩ := Metric.continuous_iff.mp continuous_cauchyLimitCDF x (ε / 2) (by linarith)
  set δ : ℝ := δ₁ / 2 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  have hδlt : δ < δ₁ := by rw [hδdef]; linarith
  have hFup : |cauchyLimitCDF (x + δ) - cauchyLimitCDF x| < ε / 2 := by
    have hd : dist (x + δ) x < δ₁ := by
      rw [Real.dist_eq, show x + δ - x = δ by ring, abs_of_pos hδ0]; exact hδlt
    simpa [Real.dist_eq] using hδ₁F (x + δ) hd
  have hFdn : |cauchyLimitCDF (x - δ) - cauchyLimitCDF x| < ε / 2 := by
    have hd : dist (x - δ) x < δ₁ := by
      rw [Real.dist_eq, show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ0]; exact hδlt
    simpa [Real.dist_eq] using hδ₁F (x - δ) hd
  have hup := (h (x + δ)).eventually
    (Metric.ball_mem_nhds (cauchyLimitCDF (x + δ)) (by linarith : (0:ℝ) < ε / 2))
  have hdn := (h (x - δ)).eventually
    (Metric.ball_mem_nhds (cauchyLimitCDF (x - δ)) (by linarith : (0:ℝ) < ε / 2))
  have hcsev := (Metric.tendsto_atTop.mp hcs) δ hδ0
  obtain ⟨N₃, hN₃⟩ := hcsev
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hup
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hdn
  refine ⟨max N₃ (max N₁ N₂), fun N hN => ?_⟩
  have hN3 : N₃ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right N₃ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right N₃ _)) hN
  have hcsN : |cs N| < δ := by
    have := hN₃ N hN3; rwa [Real.dist_eq, sub_zero] at this
  have h1 : |distributionValue N ((x + δ) + cs N) - cauchyLimitCDF (x + δ)| < ε / 2 := by
    have := hN₁ N hN1
    rw [Real.dist_eq, shifted_eq_distributionValue] at this
    exact this
  have h2 : |distributionValue N ((x - δ) + cs N) - cauchyLimitCDF (x - δ)| < ε / 2 := by
    have := hN₂ N hN2
    rw [Real.dist_eq, shifted_eq_distributionValue] at this
    exact this
  have hmono1 : distributionValue N x ≤ distributionValue N ((x + δ) + cs N) :=
    monotone_distributionValue N (by cases abs_lt.mp hcsN; linarith)
  have hmono2 : distributionValue N ((x - δ) + cs N) ≤ distributionValue N x :=
    monotone_distributionValue N (by cases abs_lt.mp hcsN; linarith)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := (abs_lt.mp h2).1
    have := (abs_lt.mp hFdn).1
    linarith
  · have := (abs_lt.mp h1).2
    have := (abs_lt.mp hFup).2
    linarith
lemma vol_ne_top {A : Set ℝ} (h : A ⊆ Ioo (0 : ℝ) 1) : volume A ≠ ⊤ := by
  have hle : volume A ≤ 1 := by
    calc volume A ≤ volume (Ioo (0 : ℝ) 1) := measure_mono h
      _ = 1 := by simp [Real.volume_Ioo]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
lemma toReal_le_of_subset_union {A B C : Set ℝ} (hsub : A ⊆ B ∪ C)
    (hB : B ⊆ Ioo (0 : ℝ) 1) (hC : C ⊆ Ioo (0 : ℝ) 1) :
    (volume A).toReal ≤ (volume B).toReal + (volume C).toReal := by
  have hA : A ⊆ Ioo (0 : ℝ) 1 := hsub.trans (Set.union_subset hB hC)
  have h1 : volume A ≤ volume B + volume C :=
    le_trans (measure_mono hsub) (measure_union_le _ _)
  have htop : volume B + volume C ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨vol_ne_top hB, vol_ne_top hC⟩
  have h2 := ENNReal.toReal_mono htop h1
  rwa [ENNReal.toReal_add (vol_ne_top hB) (vol_ne_top hC)] at h2
private def gapSet (X V : ℕ → ℝ → ℝ) (n : ℕ) (ε : ℝ) : Set ℝ :=
  {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ ε ≤ |X n α - V n α|}
theorem tendsto_cdf_of_perturbation (X V : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (hV : ∀ x : ℝ, Tendsto (fun n : ℕ =>
        (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ V n α ≤ x}).toReal) atTop (𝓝 (F x)))
    (hsmall : ∀ ε > 0, Tendsto (fun n : ℕ => (volume (gapSet X V n ε)).toReal) atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun n : ℕ => (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ X n α ≤ x}).toReal)
      atTop (𝓝 (F x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁F⟩ := Metric.continuous_iff.mp hF x (ε / 4) (by linarith)
  set δ : ℝ := δ₁ / 2 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; linarith
  have hδlt : δ < δ₁ := by rw [hδdef]; linarith
  have hFup : |F (x + δ) - F x| < ε / 4 := by
    have hd : dist (x + δ) x < δ₁ := by
      rw [Real.dist_eq, show x + δ - x = δ by ring, abs_of_pos hδ0]; exact hδlt
    simpa [Real.dist_eq] using hδ₁F (x + δ) hd
  have hFdn : |F (x - δ) - F x| < ε / 4 := by
    have hd : dist (x - δ) x < δ₁ := by
      rw [Real.dist_eq, show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ0]; exact hδlt
    simpa [Real.dist_eq] using hδ₁F (x - δ) hd
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hV (x + δ)).eventually (Metric.ball_mem_nhds (F (x + δ)) (by linarith : (0:ℝ) < ε / 4)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((hV (x - δ)).eventually (Metric.ball_mem_nhds (F (x - δ)) (by linarith : (0:ℝ) < ε / 4)))
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hsmall δ hδ0) (ε / 4) (by linarith)
  refine ⟨max N₃ (max N₁ N₂), fun n hn => ?_⟩
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right N₃ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right N₃ _)) hn
  have hg : (volume (gapSet X V n δ)).toReal < ε / 4 := by
    have := hN₃ n hn3
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
  have h1 : |(volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ V n α ≤ x + δ}).toReal - F (x + δ)| < ε / 4 := by
    have := hN₁ n hn1; rwa [Real.dist_eq] at this
  have h2 : |(volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ V n α ≤ x - δ}).toReal - F (x - δ)| < ε / 4 := by
    have := hN₂ n hn2; rwa [Real.dist_eq] at this
  have hsubA : {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ X n α ≤ x}
      ⊆ {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ V n α ≤ x + δ} ∪ gapSet X V n δ := by
    rintro α ⟨hα, hle⟩
    by_cases hd : δ ≤ |X n α - V n α|
    · exact Or.inr ⟨hα, hd⟩
    · push_neg at hd
      refine Or.inl ⟨hα, ?_⟩
      have := (abs_lt.mp hd).1
      linarith
  have hsubB : {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ V n α ≤ x - δ}
      ⊆ {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ X n α ≤ x} ∪ gapSet X V n δ := by
    rintro α ⟨hα, hle⟩
    by_cases hd : δ ≤ |X n α - V n α|
    · exact Or.inr ⟨hα, hd⟩
    · push_neg at hd
      refine Or.inl ⟨hα, ?_⟩
      have := (abs_lt.mp hd).2
      linarith
  have hIoo : ∀ (W : ℕ → ℝ → ℝ) (y : ℝ),
      {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ W n α ≤ y} ⊆ Ioo (0 : ℝ) 1 := fun W y α hα => hα.1
  have hgIoo : gapSet X V n δ ⊆ Ioo (0 : ℝ) 1 := fun α hα => hα.1
  have hA := toReal_le_of_subset_union hsubA (hIoo V (x + δ)) hgIoo
  have hB := toReal_le_of_subset_union hsubB (hIoo X x) hgIoo
  rw [Real.dist_eq, abs_lt]
  have e1 := (abs_lt.mp h1).2
  have e2 := (abs_lt.mp h2).1
  have f1 := (abs_lt.mp hFup).2
  have f2 := (abs_lt.mp hFdn).1
  constructor <;> linarith
private def endTerms (c α : ℝ) (n : ℕ) : ℝ :=
  (1 / Lnorm n) *
    ∑ j ∈ (Finset.range (stoppingTime α n)).filter (fun j : ℕ => ¬ (c * Hscale n ≤ (j : ℝ))),
      (-1 : ℝ) ^ j * Phi (gaussIter α j) (carry α n j)
private def randRemainderSum (c α : ℝ) (n : ℕ) : ℝ :=
  (1 / Lnorm n) * ∑ j ∈ bulkIndices c α n, (-1 : ℝ) ^ j * Bremainder α n j
private def detRemainderSum (α : ℝ) (n : ℕ) : ℝ :=
  (1 / Lnorm n) * ∑ j ∈ bulkJ n, (-1 : ℝ) ^ j * Bremainder α n j
private def detRemainderCenter (n : ℕ) : ℝ :=
  (1 / Lnorm n) * ∑ j ∈ bulkJ n,
    (-1 : ℝ) ^ j * ∫ β in Ioo (0 : ℝ) 1, Bremainder β n j
lemma phi_eq_mark_add_remainder (α : ℝ) (n j : ℕ) :
    Phi (gaussIter α j) (carry α n j) = mark α n j + Bremainder α n j := by
  unfold Bremainder mark
  ring
theorem normalizedRotationSum_decomp (c : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    normalizedRotationSum n α
      = bulkSum c α n + randRemainderSum c α n + endTerms c α n := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (stoppingTime α n))
    (fun j : ℕ => c * Hscale n ≤ (j : ℝ))
    (fun j => (-1 : ℝ) ^ j * Phi (gaussIter α j) (carry α n j))
  have hbulk : (Finset.range (stoppingTime α n)).filter (fun j : ℕ => c * Hscale n ≤ (j : ℝ))
      = bulkIndices c α n := rfl
  rw [hbulk] at hsplit
  have hterm : ∀ j ∈ bulkIndices c α n,
      (-1 : ℝ) ^ j * Phi (gaussIter α j) (carry α n j)
        = (-1 : ℝ) ^ j * mark α n j + (-1 : ℝ) ^ j * Bremainder α n j := by
    intro j _
    rw [phi_eq_mark_add_remainder]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at hsplit
  have hrot : rotationSum n α
      = (∑ j ∈ bulkIndices c α n, (-1 : ℝ) ^ j * mark α n j)
        + (∑ j ∈ bulkIndices c α n, (-1 : ℝ) ^ j * Bremainder α n j)
        + ∑ j ∈ (Finset.range (stoppingTime α n)).filter (fun j : ℕ => ¬ (c * Hscale n ≤ (j : ℝ))),
            (-1 : ℝ) ^ j * Phi (gaussIter α j) (carry α n j) := by
    rw [rotationSum_eq_alternating_sum α hα hirr n hn]
    linarith [hsplit]
  have hbs : bulkSum c α n
      = (1 / Lnorm n) * ∑ j ∈ bulkIndices c α n, (-1 : ℝ) ^ j * mark α n j := by
    unfold bulkSum signedMark
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [normalizedRotationSum, hrot, hbs]
  simp only [endTerms, randRemainderSum, Lnorm]
  ring
private def PrincipalCauchyLaw (c : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, ∀ x : ℝ,
    Tendsto
      (fun n : ℕ =>
        (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ bulkSum c α n - b n ≤ x}).toReal)
      atTop (𝓝 (cauchyLimitCDF x))
private def Prop64Statement : Prop :=
  ∀ ε > 0,
    Tendsto
      (fun n : ℕ => (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α : ℝ | ε ≤ |(1 / Lnorm n) *
          ∑ j ∈ bulkJ n, (-1 : ℝ) ^ j *
            (Bremainder α n j - ∫ β in Ioo (0 : ℝ) 1, Bremainder β n j)|})
      atTop (𝓝 0)
private def s7Set (c : ℝ) (n : ℕ) (ε : ℝ) : Set ℝ :=
  {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
    ε ≤ |endTerms c α n + (randRemainderSum c α n - detRemainderSum α n)|}
private def Section7EndTerms (c : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n : ℕ => (volume (s7Set c n ε)).toReal) atTop (𝓝 0)
lemma detRemainder_centered_eq (α : ℝ) (n : ℕ) :
    detRemainderSum α n - detRemainderCenter n
      = (1 / Lnorm n) * ∑ j ∈ bulkJ n, (-1 : ℝ) ^ j *
          (Bremainder α n j - ∫ β in Ioo (0 : ℝ) 1, Bremainder β n j) := by
  unfold detRemainderSum detRemainderCenter
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
private def p64Set (n : ℕ) (ε : ℝ) : Set ℝ :=
  {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ ε ≤ |detRemainderSum α n - detRemainderCenter n|}
lemma prop64_form (n : ℕ) (ε : ℝ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α : ℝ | ε ≤ |(1 / Lnorm n) *
          ∑ j ∈ bulkJ n, (-1 : ℝ) ^ j *
            (Bremainder α n j - ∫ β in Ioo (0 : ℝ) 1, Bremainder β n j)|}
      = (volume (p64Set n ε)).toReal := by
  have hset : {α : ℝ | ε ≤ |(1 / Lnorm n) *
        ∑ j ∈ bulkJ n, (-1 : ℝ) ^ j *
          (Bremainder α n j - ∫ β in Ioo (0 : ℝ) 1, Bremainder β n j)|} ∩ Ioo (0 : ℝ) 1
      = p64Set n ε := by
    ext α
    simp only [p64Set, Set.mem_inter_iff, Set.mem_setOf_eq, detRemainder_centered_eq]
    exact and_comm
  unfold Measure.real
  rw [Measure.restrict_apply' measurableSet_Ioo, hset]
lemma vol_nonIrrational_zero : volume {x : ℝ | ¬ Irrational x} = 0 := by
  have hc : (Set.range ((↑) : ℚ → ℝ)).Countable := Set.countable_range _
  have hset : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
    ext x; simp [Irrational]
  rw [hset]; exact hc.measure_zero volume
theorem erdos1002Conclusion_of (c : ℝ) (hprincipal : PrincipalCauchyLaw c)
    (hprop64 : Prop64Statement) (hstop : Section7EndTerms c) :
    Erdos1002Conclusion := by
  obtain ⟨b, hb⟩ := hprincipal
  set cs : ℕ → ℝ := fun n => b n + detRemainderCenter n with hcsdef
  refine erdos1002Conclusion_of_shifted (cs := cs) ?_
  set X : ℕ → ℝ → ℝ := fun n α => normalizedRotationSum n α - cs n with hXdef
  set V : ℕ → ℝ → ℝ := fun n α => bulkSum c α n - b n with hVdef
  have hsmall : ∀ ε > 0, Tendsto (fun n : ℕ => (volume (gapSet X V n ε)).toReal)
      atTop (𝓝 0) := by
    intro ε hε
    have hp := hprop64 (ε / 2) (by linarith)
    simp only [prop64_form] at hp
    have hs := hstop (ε / 2) (by linarith)
    refine squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_
      (by simpa using hp.add hs)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : gapSet X V n ε
        ⊆ p64Set n (ε / 2) ∪ s7Set c n (ε / 2) ∪ {x : ℝ | ¬ Irrational x} := by
      rintro α ⟨hα, hgap⟩
      by_cases hirr : Irrational α
      · have hdec := normalizedRotationSum_decomp c hα hirr hn
        have hXV : X n α - V n α
            = (detRemainderSum α n - detRemainderCenter n)
              + (endTerms c α n + (randRemainderSum c α n - detRemainderSum α n)) := by
          simp only [hXdef, hVdef, hcsdef]
          rw [hdec]; ring
        rw [hXV] at hgap
        have htri := abs_add_le (detRemainderSum α n - detRemainderCenter n)
          (endTerms c α n + (randRemainderSum c α n - detRemainderSum α n))
        rcases le_or_gt (ε / 2) |detRemainderSum α n - detRemainderCenter n| with h | h
        · exact Or.inl (Or.inl ⟨hα, h⟩)
        · refine Or.inl (Or.inr ⟨hα, ?_⟩)
          linarith
      · exact Or.inr hirr
    have hfin : volume (p64Set n (ε / 2)) + volume (s7Set c n (ε / 2)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨vol_ne_top fun α hα => hα.1, vol_ne_top fun α hα => hα.1⟩
    have hle : volume (gapSet X V n ε)
        ≤ volume (p64Set n (ε / 2)) + volume (s7Set c n (ε / 2)) := by
      calc volume (gapSet X V n ε)
          ≤ volume (p64Set n (ε / 2) ∪ s7Set c n (ε / 2) ∪ {x : ℝ | ¬ Irrational x}) :=
            measure_mono hsub
        _ ≤ volume (p64Set n (ε / 2) ∪ s7Set c n (ε / 2))
              + volume {x : ℝ | ¬ Irrational x} := measure_union_le _ _
        _ = volume (p64Set n (ε / 2) ∪ s7Set c n (ε / 2)) := by
            rw [vol_nonIrrational_zero, add_zero]
        _ ≤ _ := measure_union_le _ _
    have := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_add (vol_ne_top fun α hα => hα.1)
      (vol_ne_top fun α hα => hα.1)] at this
  exact fun x => tendsto_cdf_of_perturbation X V cauchyLimitCDF continuous_cauchyLimitCDF
    (fun y => hb y) hsmall x
theorem erdos1002Official_of (c : ℝ) (hprincipal : PrincipalCauchyLaw c)
    (hprop64 : Prop64Statement) (hstop : Section7EndTerms c) :
    Erdos1002Official :=
  official_of_conclusion (erdos1002Conclusion_of c hprincipal hprop64 hstop)
lemma abs_Phi_le {x u : ℝ} (hx : 0 < x) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Phi x u| ≤ 1 / (8 * x) + 1 / 2 := by
  have hnum0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have hnum1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h2x : (0 : ℝ) < 2 * x := by linarith
  have h8x : (0 : ℝ) < 8 * x := by linarith
  have hupper : u * (1 - u) / (2 * x) ≤ 1 / (8 * x) := by
    rw [div_le_div_iff₀ h2x h8x]
    nlinarith
  have hlower : 0 ≤ u * (1 - u) / (2 * x) := by positivity
  have hinv : (0 : ℝ) < 1 / (8 * x) := by positivity
  rw [abs_le]
  constructor
  · unfold Phi; linarith
  · unfold Phi; linarith
lemma abs_Phi_orbit_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (n j : ℕ) :
    |Phi (gaussIter α j) (carry α n j)| ≤ (digit α j : ℝ) / 8 + 5 / 8 := by
  have hx := gaussIter_mem_Ioo hα hirr j
  have hu0 : 0 ≤ carry α n j := Int.fract_nonneg _
  have hu1 : carry α n j ≤ 1 := (Int.fract_lt_one _).le
  have h := abs_Phi_le hx.1 hu0 hu1
  have hsplit := inv_gaussIter_eq hα hirr j
  have hnext := gaussIter_mem_Ioo hα hirr (j + 1)
  have hcap : 1 / (8 * gaussIter α j) ≤ ((digit α j : ℝ) + 1) / 8 := by
    have hinv : 1 / (8 * gaussIter α j) = (gaussIter α j)⁻¹ / 8 := by
      field_simp
    rw [hinv, hsplit]
    have := hnext.2
    linarith
  linarith
private def trimIndices (c α : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (stoppingTime α n)).filter (fun j : ℕ => ¬ (c * Hscale n ≤ (j : ℝ)))
lemma endTerms_eq (c α : ℝ) (n : ℕ) :
    endTerms c α n = (1 / Lnorm n) *
      ∑ j ∈ trimIndices c α n, (-1 : ℝ) ^ j * Phi (gaussIter α j) (carry α n j) := rfl
lemma card_trimIndices_le (c α : ℝ) (n : ℕ) (hc : 0 ≤ c * Hscale n) :
    (((trimIndices c α n).card : ℕ) : ℝ) ≤ c * Hscale n + 1 := by
  classical
  have hsub : trimIndices c α n ⊆ Finset.range ⌈c * Hscale n⌉₊ := by
    intro j hj
    simp only [trimIndices, Finset.mem_filter, Finset.mem_range, not_le] at hj
    rw [Finset.mem_range]
    have h2 : c * Hscale n ≤ (⌈c * Hscale n⌉₊ : ℝ) := Nat.le_ceil _
    exact_mod_cast lt_of_lt_of_le hj.2 h2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hcast : (((trimIndices c α n).card : ℕ) : ℝ) ≤ ((⌈c * Hscale n⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hceil : ((⌈c * Hscale n⌉₊ : ℕ) : ℝ) < c * Hscale n + 1 := Nat.ceil_lt_add_one hc
  linarith
theorem abs_endTerms_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (c : ℝ) (n : ℕ) (hL : 0 < Lnorm n) (hc : 0 ≤ c * Hscale n) :
    |endTerms c α n|
      ≤ (1 / Lnorm n) *
          ((1 / 8) * ∑ j ∈ trimIndices c α n, (digit α j : ℝ)
            + (5 / 8) * (c * Hscale n + 1)) := by
  classical
  rw [endTerms_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Lnorm n)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hstep : |∑ j ∈ trimIndices c α n, (-1 : ℝ) ^ j * Phi (gaussIter α j) (carry α n j)|
      ≤ ∑ j ∈ trimIndices c α n, ((digit α j : ℝ) / 8 + 5 / 8) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_Phi_orbit_le hα hirr n j
  refine hstep.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard := card_trimIndices_le c α n hc
  have hdig : ∑ j ∈ trimIndices c α n, (digit α j : ℝ) / 8
      = (1 / 8) * ∑ j ∈ trimIndices c α n, (digit α j : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hdig]
  have : (((trimIndices c α n).card : ℕ) : ℝ) * (5 / 8) ≤ (5 / 8) * (c * Hscale n + 1) := by
    nlinarith
  linarith
lemma tendsto_Lnorm_atTop : Tendsto (fun n : ℕ => Lnorm n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem tendsto_trim_deterministic (c : ℝ) :
    Tendsto (fun n : ℕ => (1 / Lnorm n) * ((5 / 8) * (c * Hscale n + 1))) atTop (𝓝 0) := by
  have hLtop : Tendsto (fun n : ℕ => Lnorm n) atTop atTop := tendsto_Lnorm_atTop
  have hHL : Tendsto (fun n : ℕ => Hscale n / Lnorm n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (Lnorm n) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hLtop
    refine h0.congr' ?_
    filter_upwards [hLtop.eventually_gt_atTop 0] with n hn
    have h : Hscale n / Lnorm n = (Lnorm n) ^ ((3 / 4 : ℝ) - 1) := by
      rw [Real.rpow_sub hn, Real.rpow_one, Hscale]
    rw [h]
    norm_num
  have hinv : Tendsto (fun n : ℕ => 1 / Lnorm n) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hLtop
  have hsum : Tendsto
      (fun n : ℕ => (5 / 8) * c * (Hscale n / Lnorm n) + (5 / 8) * (1 / Lnorm n))
      atTop (𝓝 0) := by
    have h1 := hHL.const_mul ((5 / 8) * c)
    have h2 := hinv.const_mul (5 / 8 : ℝ)
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [hLtop.eventually_gt_atTop 0] with n hn
  field_simp
private def digitTailConst : ℝ := Classical.choose digit_tail_product
lemma digitTailConst_pos : 0 < digitTailConst :=
  (Classical.choose_spec digit_tail_product).1
lemma measurable_digit_nat (j : ℕ) : Measurable (fun x : ℝ => digit x j) := by
  have h1 : Measurable (fun x : ℝ => gaussIter x j) :=
    CF.measurable_gaussMap.iterate j
  have h2 : Measurable (fun x : ℝ => ⌊(gaussIter x j)⁻¹⌋) := h1.inv.floor
  exact (measurable_of_countable (fun n : ℤ => n.toNat)).comp h2
lemma measurableSet_digit_ge (j : ℕ) (t : ℝ) :
    MeasurableSet {α : ℝ | t ≤ (digit α j : ℝ)} :=
  measurableSet_le measurable_const (measurable_digit_real j)
lemma volume_digit_ge_le (j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ t ≤ (digit α j : ℝ)}).toReal
      ≤ digitTailConst / t := by
  have h := (Classical.choose_spec digit_tail_product).2
      1 (fun _ => j) (fun _ => t) (fun a b _ => Subsingleton.elim a b) (fun _ => ht)
  have hset : {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ i : Fin 1, ((fun _ => t) i) ≤ ((digit α ((fun _ => j) i) : ℕ) : ℝ)}
      = {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ t ≤ ((digit α j : ℕ) : ℝ)} := by
    ext α; simp
  rw [hset] at h
  simpa [digitTailConst, pow_one, Fin.prod_univ_one, div_eq_mul_inv] using h
lemma volume_digit_ge_le' (j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ t ≤ (digit α j : ℝ)}
      ≤ ENNReal.ofReal (digitTailConst / t) := by
  have hfin : volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ t ≤ (digit α j : ℝ)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (volume_digit_ge_le j ht)
lemma min_eq_card_filter (a T : ℕ) :
    min a T = ((Finset.range T).filter (fun k => k + 1 ≤ a)).card := by
  classical
  have hfil : (Finset.range T).filter (fun k => k + 1 ≤ a) = Finset.range (min T a) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    omega
  rw [hfil, Finset.card_range, Nat.min_comm]
lemma min_digit_eq_sum_indicator (j T : ℕ) (α : ℝ) :
    ((min (digit α j) T : ℕ) : ℝ≥0∞)
      = ∑ k ∈ Finset.range T,
          Set.indicator {β : ℝ | ((k : ℝ) + 1) ≤ (digit β j : ℝ)} (fun _ => (1 : ℝ≥0∞)) α := by
  classical
  have hind : ∀ k : ℕ,
      Set.indicator {β : ℝ | ((k : ℝ) + 1) ≤ (digit β j : ℝ)} (fun _ => (1 : ℝ≥0∞)) α
        = if k + 1 ≤ digit α j then (1 : ℝ≥0∞) else 0 := by
    intro k
    rw [Set.indicator_apply]
    have hiff : (α ∈ {β : ℝ | ((k : ℝ) + 1) ≤ (digit β j : ℝ)}) ↔ k + 1 ≤ digit α j := by
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h; exact_mod_cast (by push_cast at h ⊢; linarith : ((k + 1 : ℕ) : ℝ) ≤ (digit α j : ℝ))
      · intro h
        have : ((k + 1 : ℕ) : ℝ) ≤ ((digit α j : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at this
        linarith
    by_cases h : k + 1 ≤ digit α j
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
  simp only [hind]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    mul_one, min_eq_card_filter]
lemma lintegral_min_digit_le (j T : ℕ) (_hT : 1 ≤ T) :
    ∫⁻ α, ((min (digit α j) T : ℕ) : ℝ≥0∞) ∂(volume.restrict (Ioo (0 : ℝ) 1))
      ≤ ENNReal.ofReal (digitTailConst * (1 + Real.log T)) := by
  classical
  have hmeas : ∀ k : ℕ, MeasurableSet {β : ℝ | ((k : ℝ) + 1) ≤ (digit β j : ℝ)} :=
    fun k => measurableSet_digit_ge j _
  calc ∫⁻ α, ((min (digit α j) T : ℕ) : ℝ≥0∞) ∂(volume.restrict (Ioo (0 : ℝ) 1))
      = ∫⁻ α, (∑ k ∈ Finset.range T,
            Set.indicator {β : ℝ | ((k : ℝ) + 1) ≤ (digit β j : ℝ)} (fun _ => (1 : ℝ≥0∞)) α)
          ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
        exact lintegral_congr (fun α => min_digit_eq_sum_indicator j T α)
    _ = ∑ k ∈ Finset.range T,
          (volume.restrict (Ioo (0 : ℝ) 1)) {β : ℝ | ((k : ℝ) + 1) ≤ (digit β j : ℝ)} := by
        rw [lintegral_finset_sum _ (fun k _ => (measurable_const.indicator (hmeas k)))]
        exact Finset.sum_congr rfl fun k _ => by
          rw [lintegral_indicator_const (hmeas k), one_mul]
    _ ≤ ∑ k ∈ Finset.range T, ENNReal.ofReal (digitTailConst / ((k : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
          have h := (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))
          linarith
        rw [Measure.restrict_apply (hmeas k)]
        have hset : {β : ℝ | ((k : ℝ) + 1) ≤ (digit β j : ℝ)} ∩ Ioo (0 : ℝ) 1
            = {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ ((k : ℝ) + 1) ≤ (digit α j : ℝ)} := by
          ext α; simp [and_comm]
        rw [hset]
        exact volume_digit_ge_le' j hk
    _ ≤ ENNReal.ofReal (digitTailConst * (1 + Real.log T)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun k _ => div_nonneg digitTailConst_pos.le (by positivity))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum : ∑ k ∈ Finset.range T, digitTailConst / ((k : ℝ) + 1)
            = digitTailConst * ∑ k ∈ Finset.range T, ((k : ℝ) + 1)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]
        have hharm : ((harmonic T : ℚ) : ℝ) = ∑ k ∈ Finset.range T, ((k : ℝ) + 1)⁻¹ := by
          rw [harmonic, Rat.cast_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast
          ring
        rw [hsum, ← hharm]
        exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T) digitTailConst_pos.le
private def trimLen (c : ℝ) (n : ℕ) : ℕ := ⌈c * Hscale n⌉₊
lemma trimIndices_subset (c α : ℝ) (n : ℕ) :
    trimIndices c α n ⊆ Finset.range (trimLen c n) := by
  intro j hj
  simp only [trimIndices, Finset.mem_filter, Finset.mem_range, not_le] at hj
  rw [Finset.mem_range, trimLen]
  have h2 : c * Hscale n ≤ (⌈c * Hscale n⌉₊ : ℝ) := Nat.le_ceil _
  exact_mod_cast lt_of_lt_of_le hj.2 h2
lemma sum_trimIndices_le_window (c α : ℝ) (n : ℕ) :
    ∑ j ∈ trimIndices c α n, (digit α j : ℝ)
      ≤ ∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ) :=
  Finset.sum_le_sum_of_subset_of_nonneg (trimIndices_subset c α n)
    (fun _ _ _ => Nat.cast_nonneg _)
private def cappedDigitSum (c : ℝ) (n T : ℕ) (α : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (trimLen c n), ((min (digit α j) T : ℕ) : ℝ≥0∞)
lemma measurable_cappedDigitSum (c : ℝ) (n T : ℕ) :
    Measurable (cappedDigitSum c n T) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp
    ((measurable_digit_nat j).min measurable_const)
lemma lintegral_cappedDigitSum_le (c : ℝ) (n T : ℕ) (hT : 1 ≤ T) :
    ∫⁻ α, cappedDigitSum c n T α ∂(volume.restrict (Ioo (0 : ℝ) 1))
      ≤ (trimLen c n : ℝ≥0∞) * ENNReal.ofReal (digitTailConst * (1 + Real.log T)) := by
  have hmeas : ∀ j ∈ Finset.range (trimLen c n),
      Measurable (fun α : ℝ => ((min (digit α j) T : ℕ) : ℝ≥0∞)) := fun j _ =>
    (measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp
      ((measurable_digit_nat j).min measurable_const)
  calc ∫⁻ α, cappedDigitSum c n T α ∂(volume.restrict (Ioo (0 : ℝ) 1))
      = ∑ j ∈ Finset.range (trimLen c n),
          ∫⁻ α, ((min (digit α j) T : ℕ) : ℝ≥0∞) ∂(volume.restrict (Ioo (0 : ℝ) 1)) :=
        lintegral_finset_sum _ hmeas
    _ ≤ ∑ _j ∈ Finset.range (trimLen c n),
          ENNReal.ofReal (digitTailConst * (1 + Real.log T)) :=
        Finset.sum_le_sum fun j _ => lintegral_min_digit_le j T hT
    _ = (trimLen c n : ℝ≥0∞) * ENNReal.ofReal (digitTailConst * (1 + Real.log T)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
lemma meas_cappedDigitSum_ge (c : ℝ) (n T : ℕ) (hT : 1 ≤ T) {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hrtop : r ≠ ⊤) :
    (volume.restrict (Ioo (0 : ℝ) 1)) {α : ℝ | r ≤ cappedDigitSum c n T α}
      ≤ ((trimLen c n : ℝ≥0∞)
          * ENNReal.ofReal (digitTailConst * (1 + Real.log T))) / r := by
  refine le_trans
    (meas_ge_le_lintegral_div (measurable_cappedDigitSum c n T).aemeasurable hr0 hrtop) ?_
  exact ENNReal.div_le_div_right (lintegral_cappedDigitSum_le c n T hT) r
private def bigDigitSet (c : ℝ) (n T : ℕ) : Set ℝ :=
  {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
    ∃ j ∈ Finset.range (trimLen c n), (T : ℝ) ≤ (digit α j : ℝ)}
lemma volume_bigDigitSet_le (c : ℝ) (n T : ℕ) (hT : 1 ≤ T) :
    volume (bigDigitSet c n T)
      ≤ (trimLen c n : ℝ≥0∞) * ENNReal.ofReal (digitTailConst / T) := by
  have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsub : bigDigitSet c n T ⊆ ⋃ j ∈ Finset.range (trimLen c n),
      {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ (T : ℝ) ≤ (digit α j : ℝ)} := by
    rintro α ⟨hα, j, hj, hdj⟩
    exact Set.mem_biUnion hj ⟨hα, hdj⟩
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  calc ∑ j ∈ Finset.range (trimLen c n),
        volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ (T : ℝ) ≤ (digit α j : ℝ)}
      ≤ ∑ _j ∈ Finset.range (trimLen c n), ENNReal.ofReal (digitTailConst / T) :=
        Finset.sum_le_sum fun j _ => volume_digit_ge_le' j hT'
    _ = (trimLen c n : ℝ≥0∞) * ENNReal.ofReal (digitTailConst / T) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem volume_window_digitSum_ge_le (c : ℝ) (n T : ℕ) (hT : 1 ≤ T) {r : ℝ} (hr : 0 < r) :
    (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
        r ≤ ∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ)}).toReal
      ≤ (trimLen c n : ℝ) * digitTailConst / T
        + (trimLen c n : ℝ) * digitTailConst * (1 + Real.log T) / r := by
  classical
  have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one hT'
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT'
  have hCpos := digitTailConst_pos
  set A : Set ℝ := {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
      r ≤ ∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ)} with hAdef
  set D : Set ℝ := {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
      ENNReal.ofReal r ≤ cappedDigitSum c n T α} with hDdef
  have hsub : A ⊆ bigDigitSet c n T ∪ D := by
    intro α hα
    by_cases hb : α ∈ bigDigitSet c n T
    · exact Or.inl hb
    · refine Or.inr ⟨hα.1, ?_⟩
      have hmin : ∀ j ∈ Finset.range (trimLen c n), min (digit α j) T = digit α j := by
        intro j hj
        have hlt : (digit α j : ℝ) < (T : ℝ) := by
          by_contra hcon
          exact hb ⟨hα.1, j, hj, not_lt.mp hcon⟩
        have : digit α j < T := by exact_mod_cast hlt
        omega
      have hcap : cappedDigitSum c n T α
          = ENNReal.ofReal (∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ)) := by
        rw [cappedDigitSum,
          ENNReal.ofReal_sum_of_nonneg (fun j _ => Nat.cast_nonneg _)]
        exact Finset.sum_congr rfl fun j hj => by
          rw [hmin j hj, ENNReal.ofReal_natCast]
      rw [hcap]
      exact ENNReal.ofReal_le_ofReal hα.2
  have hBle : volume (bigDigitSet c n T)
      ≤ ENNReal.ofReal ((trimLen c n : ℝ) * digitTailConst / T) := by
    refine le_trans (volume_bigDigitSet_le c n T hT) ?_
    rw [← ENNReal.ofReal_natCast (trimLen c n),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]
  have hSmeas : MeasurableSet {α : ℝ | ENNReal.ofReal r ≤ cappedDigitSum c n T α} :=
    measurableSet_le measurable_const (measurable_cappedDigitSum c n T)
  have hDle : volume D
      ≤ ENNReal.ofReal ((trimLen c n : ℝ) * digitTailConst * (1 + Real.log T) / r) := by
    have hDeq : volume D
        = (volume.restrict (Ioo (0 : ℝ) 1))
            {α : ℝ | ENNReal.ofReal r ≤ cappedDigitSum c n T α} := by
      rw [Measure.restrict_apply hSmeas]
      congr 1
      ext α
      simp only [hDdef, Set.mem_setOf_eq, Set.mem_inter_iff]
      exact and_comm
    rw [hDeq]
    refine le_trans (meas_cappedDigitSum_ge c n T hT
      (by simpa using hr) ENNReal.ofReal_ne_top) ?_
    rw [← ENNReal.ofReal_natCast (trimLen c n),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_div_of_pos hr, ← mul_assoc]
  have hXnn : (0 : ℝ) ≤ (trimLen c n : ℝ) * digitTailConst / T :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hCpos.le) hTpos.le
  have hYnn : (0 : ℝ) ≤ (trimLen c n : ℝ) * digitTailConst * (1 + Real.log T) / r :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCpos.le) (by linarith)) hr.le
  have hfin : volume A ≤ ENNReal.ofReal
      ((trimLen c n : ℝ) * digitTailConst / T
        + (trimLen c n : ℝ) * digitTailConst * (1 + Real.log T) / r) := by
    refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
    rw [ENNReal.ofReal_add hXnn hYnn]
    exact add_le_add hBle hDle
  calc (volume A).toReal
      ≤ (ENNReal.ofReal ((trimLen c n : ℝ) * digitTailConst / T
          + (trimLen c n : ℝ) * digitTailConst * (1 + Real.log T) / r)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    _ = _ := ENNReal.toReal_ofReal (by linarith)
lemma tendsto_Hscale_log_div_Lnorm :
    Tendsto (fun n : ℕ => Hscale n * Real.log (Lnorm n) / Lnorm n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hL : Tendsto (fun n : ℕ => Lnorm n) atTop atTop := tendsto_Lnorm_atTop
  refine (hlog.comp hL).congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have h1 : Hscale n / Lnorm n = (Lnorm n) ^ ((3 / 4 : ℝ) - 1) := by
    rw [Real.rpow_sub hn, Real.rpow_one, Hscale]
  have h2 : (Lnorm n) ^ ((3 / 4 : ℝ) - 1) = ((Lnorm n) ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [show (3 / 4 : ℝ) - 1 = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hn.le]
  simp only [Function.comp_apply]
  rw [div_eq_mul_inv (Real.log (Lnorm n)) ((Lnorm n) ^ ((1 : ℝ) / 4)), ← h2, ← h1]
  ring
theorem tendsto_window_digitSum (c : ℝ) (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
        (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
          ε ≤ (1 / Lnorm n) * ∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ)}).toReal)
      atTop (𝓝 0) := by
  have hCpos := digitTailConst_pos
  set K : ℝ := (c + 1) * digitTailConst * (1 + 4 / ε) with hKdef
  have hmaj : Tendsto (fun n : ℕ => K * (Hscale n * Real.log (Lnorm n) / Lnorm n))
      atTop (𝓝 0) := by
    simpa using tendsto_Hscale_log_div_Lnorm.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_ hmaj
  filter_upwards [tendsto_Lnorm_atTop.eventually_ge_atTop (8 : ℝ)] with n hn
  have hL0 : (0 : ℝ) < Lnorm n := by linarith
  have hL1 : (1 : ℝ) ≤ Lnorm n := by linarith
  have hH1 : (1 : ℝ) ≤ Hscale n := by
    have h := Real.rpow_le_rpow zero_le_one hL1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rwa [Real.one_rpow, ← Hscale] at h
  have hH0 : (0 : ℝ) ≤ Hscale n := by linarith
  have hlogL : (1 : ℝ) ≤ Real.log (Lnorm n) := by
    have he : Real.exp 1 ≤ Lnorm n :=
      le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    exact (Real.le_log_iff_exp_le hL0).mpr he
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  set T : ℕ := ⌈Lnorm n * Lnorm n⌉₊ with hTdef
  have hTge : Lnorm n * Lnorm n ≤ (T : ℝ) := Nat.le_ceil _
  have hTlt : (T : ℝ) < Lnorm n * Lnorm n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hLT : Lnorm n ≤ (T : ℝ) := by nlinarith
  have hT1' : (1 : ℝ) ≤ (T : ℝ) := by linarith
  have hT1 : 1 ≤ T := by exact_mod_cast hT1'
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hsetEq : {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
        ε ≤ (1 / Lnorm n) * ∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ)}
      = {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
        ε * Lnorm n ≤ ∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ)} := by
    ext α
    simp only [Set.mem_setOf_eq, and_congr_right_iff]
    intro _
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hL0]
  rw [hsetEq]
  have hr : (0 : ℝ) < ε * Lnorm n := by positivity
  refine le_trans (volume_window_digitSum_ge_le c n T hT1 hr) ?_
  have hM : (trimLen c n : ℝ) ≤ (c + 1) * Hscale n := by
    have h0 : (0 : ℝ) ≤ c * Hscale n := mul_nonneg hc hH0
    have hMlt : (trimLen c n : ℝ) < c * Hscale n + 1 := by
      rw [trimLen]; exact Nat.ceil_lt_add_one h0
    nlinarith
  have hlogTle : Real.log T ≤ 1 + 2 * Real.log (Lnorm n) := by
    have hle : (T : ℝ) ≤ 2 * (Lnorm n * Lnorm n) := by nlinarith
    have h1 := Real.log_le_log hTpos hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hL0.ne' hL0.ne'] at h1
    linarith
  have hcapLog : 1 + Real.log T ≤ 4 * Real.log (Lnorm n) := by linarith
  have hcapNN : (0 : ℝ) ≤ 1 + Real.log T := by
    have := Real.log_nonneg hT1'
    linarith
  have hdivL : ∀ a b : ℝ, a ≤ b → a / Lnorm n ≤ b / Lnorm n := by
    intro a b h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hL0.le)
  have hdivT : ∀ a : ℝ, 0 ≤ a → a / (T : ℝ) ≤ a / Lnorm n := by
    intro a ha
    have h := one_div_le_one_div_of_le hL0 hLT
    rw [one_div, one_div] at h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h ha
  have hdivEL : ∀ a b : ℝ, a ≤ b → a / (ε * Lnorm n) ≤ b / (ε * Lnorm n) := by
    intro a b h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hr.le)
  set Y : ℝ := Hscale n * Real.log (Lnorm n) / Lnorm n with hYdef
  have hCHnn : (0 : ℝ) ≤ (c + 1) * Hscale n * digitTailConst :=
    mul_nonneg (mul_nonneg (by linarith) hH0) hCpos.le
  have hn1 : (trimLen c n : ℝ) * digitTailConst ≤ (c + 1) * Hscale n * digitTailConst :=
    mul_le_mul_of_nonneg_right hM hCpos.le
  have hterm1 : ((c + 1) * Hscale n * digitTailConst * Real.log (Lnorm n)) / Lnorm n
      = (c + 1) * digitTailConst * Y := by
    rw [hYdef]; field_simp
  have h1 : (trimLen c n : ℝ) * digitTailConst / T ≤ (c + 1) * digitTailConst * Y := by
    refine le_trans (hdivT _ (mul_nonneg (Nat.cast_nonneg _) hCpos.le)) ?_
    refine le_trans (hdivL _ _ hn1) ?_
    rw [← hterm1]
    exact hdivL _ _ (le_mul_of_one_le_right hCHnn hlogL)
  have hn3 : (trimLen c n : ℝ) * digitTailConst * (1 + Real.log T)
      ≤ (c + 1) * Hscale n * digitTailConst * (4 * Real.log (Lnorm n)) :=
    mul_le_mul hn1 hcapLog hcapNN hCHnn
  have hterm2 : ((c + 1) * Hscale n * digitTailConst * (4 * Real.log (Lnorm n)))
        / (ε * Lnorm n)
      = (c + 1) * digitTailConst * (4 / ε) * Y := by
    rw [hYdef]; field_simp
  have h2 : (trimLen c n : ℝ) * digitTailConst * (1 + Real.log T) / (ε * Lnorm n)
      ≤ (c + 1) * digitTailConst * (4 / ε) * Y := by
    rw [← hterm2]
    exact hdivEL _ _ hn3
  have hKY : K * Y
      = (c + 1) * digitTailConst * Y + (c + 1) * digitTailConst * (4 / ε) * Y := by
    rw [hKdef]; ring
  rw [hKY]
  linarith
theorem tendsto_endTerms_prob (c : ℝ) (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
        (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ ε ≤ |endTerms c α n|}).toReal)
      atTop (𝓝 0) := by
  have hkey := tendsto_window_digitSum c hc (show (0 : ℝ) < 4 * ε by linarith)
  refine squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_ hkey
  have hdet := (tendsto_trim_deterministic c).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
  filter_upwards [tendsto_Lnorm_atTop.eventually_gt_atTop (0 : ℝ), hdet] with n hL0 hdetn
  have hH0 : (0 : ℝ) ≤ c * Hscale n :=
    mul_nonneg hc (Real.rpow_nonneg (le_of_lt hL0) _)
  set B : Set ℝ := {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
      4 * ε ≤ (1 / Lnorm n) * ∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ)} with hBdef
  have hsub : {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ ε ≤ |endTerms c α n|}
      ⊆ B ∪ {x : ℝ | ¬ Irrational x} := by
    rintro α ⟨hα, hεα⟩
    by_cases hirr : Irrational α
    · refine Or.inl ⟨hα, ?_⟩
      have hbd := abs_endTerms_le hα hirr c n hL0 hH0
      have hwin := sum_trimIndices_le_window c α n
      have hinv : (0 : ℝ) < 1 / Lnorm n := by positivity
      have hstep : (1 / Lnorm n) *
            ((1 / 8) * ∑ j ∈ trimIndices c α n, (digit α j : ℝ)
              + (5 / 8) * (c * Hscale n + 1))
          ≤ (1 / 8) * ((1 / Lnorm n)
              * ∑ j ∈ Finset.range (trimLen c n), (digit α j : ℝ))
            + (1 / Lnorm n) * ((5 / 8) * (c * Hscale n + 1)) := by
        nlinarith [hwin, hinv]
      nlinarith [hbd, hstep, hεα, hdetn]
    · exact Or.inr hirr
  have hBfin : volume B ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  refine ENNReal.toReal_mono hBfin ?_
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_union_le _ _) ?_
  rw [vol_nonIrrational_zero, add_zero]
private def Section7Bridge (c : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n : ℕ => (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
      ε ≤ |randRemainderSum c α n - detRemainderSum α n|}).toReal) atTop (𝓝 0)
theorem section7EndTerms_of_bridge (c : ℝ) (hc : 0 ≤ c) (hbridge : Section7Bridge c) :
    Section7EndTerms c := by
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  have h1 := tendsto_endTerms_prob c hc hε2
  have h2 := hbridge (ε / 2) hε2
  have hmaj : Tendsto (fun n : ℕ =>
      (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ ε / 2 ≤ |endTerms c α n|}).toReal
        + (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
            ε / 2 ≤ |randRemainderSum c α n - detRemainderSum α n|}).toReal)
      atTop (𝓝 0) := by simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_ hmaj
  refine Eventually.of_forall fun n => ?_
  set A : Set ℝ := {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ ε / 2 ≤ |endTerms c α n|} with hAdef
  set B : Set ℝ := {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
      ε / 2 ≤ |randRemainderSum c α n - detRemainderSum α n|} with hBdef
  have hsub : s7Set c n ε ⊆ A ∪ B := by
    rintro α ⟨hα, hle⟩
    have htri : |endTerms c α n + (randRemainderSum c α n - detRemainderSum α n)|
        ≤ |endTerms c α n| + |randRemainderSum c α n - detRemainderSum α n| :=
      abs_add_le _ _
    by_cases h : ε / 2 ≤ |endTerms c α n|
    · exact Or.inl ⟨hα, h⟩
    · exact Or.inr ⟨hα, by push_neg at h; linarith⟩
  have hAfin : volume A ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hBfin : volume B ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  calc (volume (s7Set c n ε)).toReal
      ≤ (volume A + volume B).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAfin, hBfin⟩)
          (le_trans (measure_mono hsub) (measure_union_le _ _))
    _ = (volume A).toReal + (volume B).toReal := ENNReal.toReal_add hAfin hBfin
end Master
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
namespace Section7
lemma Czero_nonneg : (0 : ℝ) ≤ Czero := by
  have := StopWin.Estar_pos
  rw [Czero]; linarith
theorem abs_remainderSum_diff_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (c : ℝ) (n : ℕ) (hH : 0 ≤ Hscale n) (hL : 0 < Lnorm n)
    (hlow : mIndex n - StopWin.trimAmt n < stoppingTime α n)
    (hhigh : stoppingTime α n ≤ mIndex n + StopWin.trimAmt n) :
    |Master.randRemainderSum c α n - Master.detRemainderSum α n|
      ≤ (1 / Lnorm n) * (2 * Czero * (2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1)) := by
  classical
  set g : ℕ → ℝ := fun j => (-1 : ℝ) ^ j * Bremainder α n j with hg
  set P : Finset ℕ := bulkIndices c α n with hP
  set Q : Finset ℕ := bulkJ n with hQ
  obtain ⟨hPQ, hQP⟩ := StopWin.sdiff_subset_diffWindow (α := α) c n hH hlow hhigh
  have hgb : ∀ j : ℕ, |g j| ≤ Czero := by
    intro j
    rw [hg]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa [Bremainder] using principal_term α hα hirr n j
  have hbound : ∀ S : Finset ℕ, S ⊆ StopWin.diffWindow c n →
      |∑ j ∈ S, g j| ≤ Czero * (2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1) := by
    intro S hS
    have h1 : |∑ j ∈ S, g j| ≤ ∑ j ∈ S, |g j| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ j ∈ S, |g j| ≤ (S.card : ℝ) * Czero := by
      calc ∑ j ∈ S, |g j| ≤ ∑ _j ∈ S, Czero := Finset.sum_le_sum fun j _ => hgb j
        _ = (S.card : ℝ) * Czero := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : S.card ≤ 2 * StopWin.bdryLen c n + 2 * StopWin.trimAmt n + 1 :=
      le_trans (Finset.card_le_card hS) (StopWin.card_diffWindow_le c n)
    have h4 : (S.card : ℝ) ≤ 2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1 := by
      exact_mod_cast h3
    have h5 : (S.card : ℝ) * Czero
        ≤ (2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1) * Czero :=
      mul_le_mul_of_nonneg_right h4 Czero_nonneg
    calc |∑ j ∈ S, g j| ≤ (S.card : ℝ) * Czero := le_trans h1 h2
      _ ≤ (2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1) * Czero := h5
      _ = Czero * (2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1) := by ring
  have hsplit : ∑ j ∈ P, g j - ∑ j ∈ Q, g j
      = ∑ j ∈ P \ Q, g j - ∑ j ∈ Q \ P, g j := by
    have h1 := Finset.sum_inter_add_sum_sdiff P Q g
    have h2 := Finset.sum_inter_add_sum_sdiff Q P g
    rw [Finset.inter_comm Q P] at h2
    linarith
  have hdiff : Master.randRemainderSum c α n - Master.detRemainderSum α n
      = (1 / Lnorm n) * (∑ j ∈ P, g j - ∑ j ∈ Q, g j) := by
    simp only [Master.randRemainderSum, Master.detRemainderSum, hP, hQ, hg]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Lnorm n)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hsplit]
  have hA := abs_le.mp (hbound _ hPQ)
  have hB := abs_le.mp (hbound _ hQP)
  rw [abs_le]
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
theorem tendsto_bridgeBound (c : ℝ) :
    Tendsto (fun n : ℕ =>
        (1 / Lnorm n) * (2 * Czero * (2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1)))
      atTop (𝓝 0) := by
  set K1 : ℝ := 2 * Czero * (2 * |c| + 402) with hK1
  set K2 : ℝ := 2 * Czero * (3 + 2 * StopWin.trimConst) with hK2
  have hmaj : Tendsto (fun n : ℕ => K1 * (Hscale n / Lnorm n) + K2 * (1 / Lnorm n))
      atTop (𝓝 0) := by
    simpa using (StopWin.tendsto_Hscale_div_Lnorm.const_mul K1).add (StopWin.tendsto_inv_Lnorm.const_mul K2)
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [Master.tendsto_Lnorm_atTop.eventually_gt_atTop (0 : ℝ)] with n hL
    have hC := Czero_nonneg
    positivity
  · filter_upwards [Master.tendsto_Lnorm_atTop.eventually_gt_atTop (0 : ℝ)] with n hL
    have hH0 : (0 : ℝ) ≤ Hscale n := by rw [Hscale]; exact Real.rpow_nonneg hL.le _
    have hC := Czero_nonneg
    have hD := StopWin.bdryLen_le c n hH0
    have hA := StopWin.trimAmt_le n hH0
    have hkey : 2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1
        ≤ (2 * |c| + 402) * Hscale n + (3 + 2 * StopWin.trimConst) := by
      have := abs_nonneg c
      nlinarith
    have hstep : 2 * Czero * (2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1)
        ≤ K1 * Hscale n + K2 := by
      rw [hK1, hK2]
      nlinarith
    have hnn : (0 : ℝ) ≤ 1 / Lnorm n := by positivity
    have hfinal : (1 / Lnorm n) * (2 * Czero * (2 * (StopWin.bdryLen c n : ℝ) + 2 * (StopWin.trimAmt n : ℝ) + 1))
        ≤ (1 / Lnorm n) * (K1 * Hscale n + K2) := mul_le_mul_of_nonneg_left hstep hnn
    have hexp : (1 / Lnorm n) * (K1 * Hscale n + K2)
        = K1 * (Hscale n / Lnorm n) + K2 * (1 / Lnorm n) := by field_simp
    linarith [hfinal, hexp.le, hexp.ge]
lemma tendsto_exp_neg_sqrt_Lnorm {cd : ℝ} (hcd : 0 < cd) (K : ℝ) :
    Tendsto (fun n : ℕ => K * Real.exp (-cd * Real.sqrt (Lnorm n))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => Real.sqrt (Lnorm n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Master.tendsto_Lnorm_atTop
  have hbot : Tendsto (fun n : ℕ => -cd * Real.sqrt (Lnorm n)) atTop atBot :=
    hsq.const_mul_atTop_of_neg (by linarith)
  have hexp : Tendsto (fun n : ℕ => Real.exp (-cd * Real.sqrt (Lnorm n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  simpa using hexp.const_mul K
end Section7
end
section
open Real Set Filter Finset MeasureTheory Topology
namespace FormalConjectures
theorem fc_statistic_eq (α : ℝ) (n : ℕ) :
    (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
      = normalizedRotationSum n α := by
  unfold normalizedRotationSum rotationSum sawtooth
  rw [one_div, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
end FormalConjectures
end
section
open Filter MeasureTheory Set
open scoped Topology
lemma zdenom (x : ℝ) (j : ℕ) : (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, digit x 0)
    (fun i p ↦ (p.2, digit x (i + 1) * p.2 + p.1)) j : ℕ × ℕ) = (denom x j, denom x (j + 1)) := by
  induction j with
  | zero => rfl
  | succ i ih => simp only [ih]; rfl
lemma zheight (x : ℝ) (n j : ℕ) : (Nat.rec (motive := fun _ ↦ ℕ) n
    (fun i k ↦ ⌊(k : ℝ) * gaussIter x i⌋.toNat) j : ℕ) = heightSeq x n j := by
  induction j with
  | zero => rfl
  | succ i ih => simp only [ih]; rfl
private def LDS : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        v < |Real.log (denom α r : ℝ) - lyapunov * r|}).toReal
      ≤ C * Real.exp (-c * min (v ^ 2 / r) (v / (1 + Real.log (r + 1)) ^ 2))
private def ZLD : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧ v < |Real.log ((Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, digit x 0)
      (fun i p ↦ (p.2, digit x (i + 1) * p.2 + p.1)) r : ℕ × ℕ).1 : ℝ) -
        Real.pi ^ 2 / (12 * Real.log 2) * r|}).toReal ≤
      C * Real.exp (-c * min (v ^ 2 / r) (v / (1 + Real.log (r + 1)) ^ 2))
lemma zLD : ZLD ↔ LDS := by
  unfold ZLD LDS lyapunov
  simp only [zdenom]
lemma zB (x : ℝ) (n j : ℕ) : Bremainder x n j =
    Int.fract ((Nat.rec (motive := fun _ ↦ ℕ) n (fun i k ↦ ⌊(k : ℝ) * gaussIter x i⌋.toNat) j : ℕ) * gaussIter x j) *
      (1 - Int.fract ((Nat.rec (motive := fun _ ↦ ℕ) n (fun i k ↦ ⌊(k : ℝ) * gaussIter x i⌋.toNat) j : ℕ) * gaussIter x j)) /
        (2 * gaussIter x j) -
      Int.fract ((Nat.rec (motive := fun _ ↦ ℕ) n (fun i k ↦ ⌊(k : ℝ) * gaussIter x i⌋.toNat) j : ℕ) * gaussIter x j) / 2 -
    digit x j * (Int.fract (n * ∏ i ∈ Finset.range (j + 1), gaussIter x i) *
      (1 - Int.fract (n * ∏ i ∈ Finset.range (j + 1), gaussIter x i)) / 2) := by
  simp only [zheight]
  unfold Bremainder Phi carry W theta betaProd
  simp only [Int.fract_fract]
private def ZP64 : Prop :=
  ∀ ε > 0, Tendsto (fun n : ℕ ↦ (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧
    ε ≤ |(∑ j ∈ bulkJ n, (-1) ^ j * (Bremainder x n j - ∫ y in Set.Ioo (0 : ℝ) 1, Bremainder y n j)) /
      Real.log n|}).toReal) atTop (𝓝 0)
lemma zP64 : ZP64 ↔ Master.Prop64Statement := by
  unfold ZP64 Master.Prop64Statement
  refine forall₂_congr fun ε _ => ?_
  have h : ∀ n : ℕ, (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α : ℝ | ε ≤ |(1 / Lnorm n) * ∑ j ∈ bulkJ n, (-1 : ℝ) ^ j *
            (Bremainder α n j - ∫ β in Ioo (0 : ℝ) 1, Bremainder β n j)|} =
      (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧
        ε ≤ |(∑ j ∈ bulkJ n, (-1) ^ j * (Bremainder x n j - ∫ y in Set.Ioo (0 : ℝ) 1, Bremainder y n j)) /
          Real.log n|}).toReal := fun n => by
    rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo, inter_comm]
    simp only [one_div, inv_mul_eq_div]
    rfl
  simp only [h]
private def ZPCL : Prop :=
  ∃ b : ℕ → ℝ, ∀ y : ℝ, Tendsto (fun n : ℕ ↦ (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧
      ∑ j ∈ Finset.range (sInf {j | (Nat.rec (motive := fun _ ↦ ℕ) n
          (fun i k ↦ ⌊(k : ℝ) * gaussIter x i⌋.toNat) j : ℕ) = 0}),
        (-1) ^ j * (digit x j * (Int.fract (n * ∏ i ∈ Finset.range (j + 1), gaussIter x i) *
          (1 - Int.fract (n * ∏ i ∈ Finset.range (j + 1), gaussIter x i)) / 2)) / Real.log n -
        b n ≤ y}).toReal) atTop (𝓝 (1 / 2 + Real.arctan (2 * Real.pi * y) / Real.pi))
lemma zbulk (x : ℝ) (n : ℕ) : bulkSum 0 x n =
    ∑ j ∈ Finset.range (sInf {j | heightSeq x n j = 0}),
      (-1) ^ j * (digit x j * (Int.fract (n * ∏ i ∈ Finset.range (j + 1), gaussIter x i) *
        (1 - Int.fract (n * ∏ i ∈ Finset.range (j + 1), gaussIter x i)) / 2)) / Real.log n := by
  unfold bulkSum bulkIndices
  rw [Finset.filter_true_of_mem fun j _ => by simp]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold signedMark mark W theta betaProd Lnorm
  simp only [Int.fract_fract]
lemma zPCL : ZPCL ↔ Master.PrincipalCauchyLaw 0 := by
  have h : ∀ y : ℝ, cauchyLimitCDF y = 1 / 2 + Real.arctan (2 * Real.pi * y) / Real.pi := fun y => by
    unfold cauchyLimitCDF; ring
  unfold ZPCL Master.PrincipalCauchyLaw
  simp only [zheight, zbulk, h]
end
variable [Fact LDS]
section
open Set MeasureTheory Filter
namespace LargeDeviation
theorem continuant_large_deviation : LDS := Fact.out
end LargeDeviation
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
namespace StopWin
theorem stopBad_measure_le :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
      (volume (stopBad n)).toReal ≤ C * Real.exp (-c₀ * Real.sqrt (Lnorm n)) := by
  classical
  obtain ⟨Cd, cd, hCd, hcd, h20⟩ :=
    LargeDeviation.display20_of_deviation LargeDeviation.continuant_large_deviation 1 one_pos
  refine ⟨2 * Cd, cd, by linarith, hcd, ?_⟩
  filter_upwards [h20, eventually_stop_room] with n h20n hroom
  obtain ⟨hn, hL0, hH0, hAm, hone, hle2m⟩ := hroom
  set jd : ℕ := mIndex n - trimAmt n with hjd
  set ju : ℕ := mIndex n + trimAmt n with hju
  set Bd : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 |
      ¬ (Real.exp (lyapunov * (jd : ℝ) - 1 * Hscale n) ≤ (denom α jd : ℝ)
          ∧ (denom α jd : ℝ) ≤ Real.exp (lyapunov * (jd : ℝ) + 1 * Hscale n))} with hBd
  set Bu : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 |
      ¬ (Real.exp (lyapunov * (ju : ℝ) - 1 * Hscale n) ≤ (denom α ju : ℝ)
          ∧ (denom α ju : ℝ) ≤ Real.exp (lyapunov * (ju : ℝ) + 1 * Hscale n))} with hBu
  have hBdle : (volume Bd).toReal ≤ Cd * Real.exp (-cd * Real.sqrt (Lnorm n)) :=
    h20n jd (by omega)
  have hBule : (volume Bu).toReal ≤ Cd * Real.exp (-cd * Real.sqrt (Lnorm n)) :=
    h20n ju (by omega)
  have hsub : stopBad n ⊆ Bd ∪ Bu ∪ {x : ℝ | ¬ Irrational x} := by
    rintro α ⟨hα, hbad⟩
    by_cases hirr : Irrational α
    · by_cases hd : α ∈ Bd
      · exact Or.inl (Or.inl hd)
      · by_cases hu : α ∈ Bu
        · exact Or.inl (Or.inr hu)
        · exfalso
          have hwd : Real.exp (lyapunov * (jd : ℝ) - 1 * Hscale n) ≤ (denom α jd : ℝ)
              ∧ (denom α jd : ℝ) ≤ Real.exp (lyapunov * (jd : ℝ) + 1 * Hscale n) := by
            by_contra hcon; exact hd ⟨hα, hcon⟩
          have hwu : Real.exp (lyapunov * (ju : ℝ) - 1 * Hscale n) ≤ (denom α ju : ℝ)
              ∧ (denom α ju : ℝ) ≤ Real.exp (lyapunov * (ju : ℝ) + 1 * Hscale n) := by
            by_contra hcon; exact hu ⟨hα, hcon⟩
          exact hbad ⟨hirr, stoppingTime_sandwich hα hirr hn hAm hone hwu.1 hwd.2⟩
    · exact Or.inr hirr
  have hBdfin : volume Bd ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hBufin : volume Bu ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hmeas : volume (stopBad n) ≤ volume Bd + volume Bu := by
    refine le_trans (measure_mono hsub) ?_
    refine le_trans (measure_union_le _ _) ?_
    have hQnull : volume {x : ℝ | ¬ Irrational x} = 0 := by
      have hset : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
        ext x; simp [Irrational]
      rw [hset]
      exact (Set.countable_range _).measure_zero _
    rw [hQnull, add_zero]
    exact measure_union_le _ _
  calc (volume (stopBad n)).toReal
      ≤ (volume Bd + volume Bu).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hBdfin, hBufin⟩) hmeas
    _ = (volume Bd).toReal + (volume Bu).toReal := ENNReal.toReal_add hBdfin hBufin
    _ ≤ 2 * Cd * Real.exp (-cd * Real.sqrt (Lnorm n)) := by linarith
end StopWin
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
namespace Section7
theorem section7Bridge_holds (c : ℝ) : Master.Section7Bridge c := by
  classical
  intro ε hε
  obtain ⟨Cs, cs, hCs, hcs, hbad⟩ := StopWin.stopBad_measure_le
  refine squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_
    (tendsto_exp_neg_sqrt_Lnorm hcs Cs)
  filter_upwards [hbad, StopWin.eventually_stop_room,
    (tendsto_bridgeBound c).eventually (gt_mem_nhds hε)] with n hbadn hroom hsmall
  obtain ⟨hn, hL0, hH0, hAm, hone, hle2m⟩ := hroom
  have hsub : {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
      ε ≤ |Master.randRemainderSum c α n - Master.detRemainderSum α n|}
      ⊆ StopWin.stopBad n := by
    rintro α ⟨hα, hbig⟩
    by_contra hgood
    have hsand : Irrational α ∧
        (mIndex n - StopWin.trimAmt n < stoppingTime α n
          ∧ stoppingTime α n ≤ mIndex n + StopWin.trimAmt n) := by
      by_contra hcon
      exact hgood ⟨hα, hcon⟩
    have hle := abs_remainderSum_diff_le hα hsand.1 c n hH0 hL0 hsand.2.1 hsand.2.2
    linarith
  have hfin : volume (StopWin.stopBad n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  exact le_trans (ENNReal.toReal_mono hfin (measure_mono hsub)) hbadn
theorem section7EndTerms_holds (c : ℝ) (hc : 0 ≤ c) : Master.Section7EndTerms c :=
  Master.section7EndTerms_of_bridge c hc (section7Bridge_holds c)
theorem erdos1002Official_of_principal_and_prop64 (c : ℝ) (hc : 0 ≤ c)
    (hprincipal : Master.PrincipalCauchyLaw c) (hprop64 : Master.Prop64Statement) :
    Erdos1002Official :=
  Master.erdos1002Official_of c hprincipal hprop64 (section7EndTerms_holds c hc)
end Section7
end
section
open Filter MeasureTheory Set
open scoped Topology
theorem z5 (h3 : ZPCL) (h4 : ZP64) :
    ∃ g : ℝ → ℝ, Monotone g ∧
    Tendsto g atBot (𝓝 0) ∧
    Tendsto g atTop (𝓝 1) ∧
    letI f :=  fun (α : ℝ) (n : ℕ) ↦
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
    ∀ c : ℝ, Tendsto (fun (n : ℕ) ↦ (volume { α | α ∈ Ioo (0 : ℝ) 1 ∧ f α n ≤ c }).toReal)
      atTop (𝓝 (g c)) := by
  obtain ⟨g, hmono, hbot, htop, hlim⟩ :=
    Section7.erdos1002Official_of_principal_and_prop64 0 le_rfl (zPCL.1 h3) (zP64.1 h4)
  refine ⟨g, hmono, hbot, htop, ?_⟩
  intro c
  simp only [FormalConjectures.fc_statistic_eq]
  exact hlim c
end
end K
end

open K in
theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos1002.erdos_1002 := by
  intro h1 h2 h3 h4
  haveI : Fact LDS := ⟨zLD.1 h1⟩
  obtain ⟨h5, h6⟩ := h2 h1
  have h7 : ZPCL := h3 h1 h5
  have h8 : ZP64 := by
    have h := h4 h1 h6
    unfold ZP64
    simp only [zB]
    exact h
  exact z5 h7 h8

end OMA.R_Erdos1002_erdos_1002_R3
