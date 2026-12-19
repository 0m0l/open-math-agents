import Mathlib

/-!
# A block differential equation for both Fredholm kernels

Source: https://mathoverflow.net/questions/159285

The value `n = 100` gives the source interval. On each closed block the
kernel is `min s t * A i s * B i j t`. The closed-block representation is
valid for a continuous kernel, since the formulas on the interiors extend
continuously to the boundaries. With positive geometric bases, the real
powers are exponentials of their real logarithms. A nonzero eigenvalue of
the continuous-kernel integral operator has a continuous eigenfunction
representative, obtained by applying the operator and dividing by it.

The Volterra series below computes the two moment coordinates on each block.
The other coordinates carry the trial endpoint data unchanged. The matching
matrix is obtained by evaluating the endpoint residual on the coordinate
vectors. The same procedure and factorial estimate apply to both affine and
geometric blocks. The affine products are quadratic in time, and the
geometric products are single exponentials. The determinant and the
reconstructed functions give the spectral data for a covariance kernel.
The final equivalence includes the normalization of the covariance modes.
-/

open Set MeasureTheory BigOperators
open scoped Interval

noncomputable section

namespace OMA.S_mo_159285

def left {n : ℕ} (i : Fin n) : ℝ := i.val

def right {n : ℕ} (i : Fin n) : ℝ := left i + 1

def cell {n : ℕ} (i : Fin n) : Set ℝ := Icc (left i) (right i)

structure Factors (n : ℕ) where
  a : Fin n → ℝ → ℝ
  b : Fin n → Fin n → ℝ → ℝ
  continuousA : ∀ i, Continuous (a i)
  continuousB : ∀ i j, Continuous (b i j)

def affineFactors {n : ℕ} (a b : Fin n → ℝ) (c d : Fin n → Fin n → ℝ) : Factors n where
  a i s := a i + b i * (s - left i)
  b i j t := c i j + d i j * (t - left i - left j)
  continuousA i := by fun_prop
  continuousB i j := by fun_prop

def geometricFactors {n : ℕ} (a b : Fin n → ℝ) (c d : Fin n → Fin n → ℝ)
    (hb : ∀ i, 0 < b i) (hd : ∀ i j, 0 < d i j) : Factors n where
  a i s := a i * b i ^ (s - left i)
  b i j t := c i j * d i j ^ (t - left i - left j)
  continuousA i := by
    simp only [Real.rpow_def_of_pos (hb i)]
    fun_prop
  continuousB i j := by
    simp only [Real.rpow_def_of_pos (hd i j)]
    fun_prop

def KernelOnBlocks {n : ℕ} (F : Factors n) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ i j, ∀ s ∈ cell i, ∀ t ∈ cell j, K s t = min s t * F.a i s * F.b i j t

def Fredholm (n : ℕ) (K : ℝ → ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) (n : ℝ), (∫ s in (0 : ℝ)..(n : ℝ), K s t * f s) = lam * f t

def blockValue {n : ℕ} (p q : Fin n → ℝ → ℝ) (i j : Fin n) (t : ℝ) : ℝ :=
  if i < j then p i (right i)
  else if j < i then t * q i (left i)
  else p i t + t * q i t

def DifferentialSystem {n : ℕ} (F : Factors n) (lam : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p q : Fin n → ℝ → ℝ,
    (∀ i, p i (left i) = 0 ∧ q i (right i) = 0) ∧
    ∀ j, ∀ t ∈ cell j,
      HasDerivWithinAt (p j) (t * (F.a j t * f t)) (cell j) t ∧
      HasDerivWithinAt (q j) (-(F.a j t * f t)) (cell j) t ∧
      (∑ i, blockValue p q i j t * F.b i j t) = lam * f t

def response {n : ℕ} (F : Factors n) (lam : ℝ) (u v : Fin n → ℝ) (j : Fin n)
    (t p q : ℝ) : ℝ :=
  (∑ i, (if i < j then u i else if j < i then t * v i else p + t * q) * F.b i j t) / lam

def InitialValueMatching {n : ℕ} (F : Factors n) (lam : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (u v : Fin n → ℝ) (p q : Fin n → ℝ → ℝ),
    (∀ j, p j (left j) = 0 ∧ q j (left j) = v j ∧
      p j (right j) = u j ∧ q j (right j) = 0) ∧
    ∀ j, ∀ t ∈ cell j,
      let phi := response F lam u v j t (p j t) (q j t)
      HasDerivWithinAt (p j) (t * (F.a j t * phi)) (cell j) t ∧
      HasDerivWithinAt (q j) (-(F.a j t * phi)) (cell j) t ∧ f t = phi

abbrev Endpoints (n : ℕ) := Sum (Fin n) (Fin n) → ℝ
abbrev State (n : ℕ) := (ℝ × ℝ) × Endpoints n

def initial {n : ℕ} (j : Fin n) (x : Endpoints n) : State n :=
  ((0, x (.inr j)), x)

open ContinuousLinearMap in
def momentCoeff {n : ℕ} (i j : Fin n) (t : ℝ) : State n →L[ℝ] ℝ :=
  if i < j then (proj (.inl i)).comp (snd ℝ (ℝ × ℝ) (Endpoints n))
  else if j < i then t • (proj (.inr i)).comp (snd ℝ (ℝ × ℝ) (Endpoints n))
  else (fst ℝ ℝ ℝ + t • snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (Endpoints n))

def weightCoeff {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (t : ℝ) :
    State n →L[ℝ] ℝ :=
  (F.a j t / lam) • ∑ i, F.b i j t • momentCoeff i j t

def field {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (t : ℝ) :
    State n →L[ℝ] State n :=
  let L := weightCoeff F lam j t
  ((t • L).prod (-L)).prod 0

def term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ → E →L[ℝ] E) (a : ℝ) (x : E) : ℕ → ℝ → E
  | 0 => fun _ => x
  | m + 1 => fun t => ∫ s in a..t, M s (term M a x m s)

def flow {n : ℕ} (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n) (t : ℝ) : State n :=
  ∑' m, term (field F lam j) (left j) (initial j x) m t

def trial {n : ℕ} (F : Factors n) (lam : ℝ) (x : Endpoints n) (j : Fin n) (t : ℝ) : ℝ :=
  response F lam (fun i => x (.inl i)) (fun i => x (.inr i)) j t
    (flow F lam j x t).1.1 (flow F lam j x t).1.2

def endpointResidual {n : ℕ} (F : Factors n) (lam : ℝ) (x : Endpoints n) : Endpoints n
  | .inl j => (flow F lam j x (right j)).1.1 - x (.inl j)
  | .inr j => (flow F lam j x (right j)).1.2

def matchingMatrix {n : ℕ} (F : Factors n) (lam : ℝ) :
    Matrix (Sum (Fin n) (Fin n)) (Sum (Fin n) (Fin n)) ℝ :=
  fun i k => endpointResidual F lam (Pi.single k 1) i

def Eigenfunction {n : ℕ} (K : ℝ → ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc (0 : ℝ) n) ∧ Fredholm n K lam f ∧
    ∃ t ∈ Icc (0 : ℝ) n, f t ≠ 0

def AffineProductForm (n : ℕ) : Prop :=
  ∀ (a b : Fin n → ℝ) (c d : Fin n → Fin n → ℝ) (i j : Fin n), ∀ t : ℝ,
    let F := affineFactors a b c d
    let A := a j - b j * left j
    let B := c i j - d i j * (left i + left j)
    F.a j t * F.b i j t = A * B + (A * d i j + b j * B) * t + (b j * d i j) * t ^ 2

def GeometricProductForm (n : ℕ) : Prop :=
  ∀ (a b : Fin n → ℝ) (c d : Fin n → Fin n → ℝ)
    (hb : ∀ i, 0 < b i) (hd : ∀ i j, 0 < d i j) (i j : Fin n), ∀ t : ℝ,
    let F := geometricFactors a b c d hb hd
    F.a j t * F.b i j t = a j * c i j *
      Real.exp (-(Real.log (b j) * left j + Real.log (d i j) * (left i + left j))) *
      Real.exp ((Real.log (b j) + Real.log (d i j)) * t)

theorem main : ∀ {n : ℕ} (hn : 0 < n) (F : Factors n) (K : ℝ → ℝ → ℝ)
    (hK : KernelOnBlocks F K) (lam : ℝ),
    AffineProductForm n ∧ GeometricProductForm n ∧
    (∀ f, ContinuousOn f (Icc (0 : ℝ) n) →
      (Fredholm n K lam f ↔ DifferentialSystem F lam f)) ∧
    (lam ≠ 0 →
      (∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x m t, t ∈ cell j →
        ‖term (field F lam j) (left j) (initial j x) m t‖ ≤
          ‖initial j x‖ * (C * (t - left j)) ^ m / (m.factorial : ℝ)) ∧
      (∀ j x t, t ∈ cell j →
        HasSum (fun m => term (field F lam j) (left j) (initial j x) m t)
          (flow F lam j x t)) ∧
      (∀ j x, flow F lam j x (left j) = initial j x ∧
        (∀ t ∈ cell j, HasDerivWithinAt (flow F lam j x)
          (field F lam j t (flow F lam j x t)) (cell j) t) ∧
        ∀ z : ℝ → State n, z (left j) = initial j x →
          (∀ t ∈ cell j, HasDerivWithinAt z (field F lam j t (z t)) (cell j) t) →
          EqOn z (flow F lam j x) (cell j)) ∧
      (∀ x, (matchingMatrix F lam).mulVec x = endpointResidual F lam x) ∧
      (∀ f, ContinuousOn f (Icc (0 : ℝ) n) →
        (Fredholm n K lam f ↔ ∃! x : Endpoints n,
          (matchingMatrix F lam).mulVec x = 0 ∧ ∀ j t, t ∈ cell j → f t = trial F lam x j t)) ∧
      (∀ x : Endpoints n, (matchingMatrix F lam).mulVec x = 0 →
        ∃ f : ℝ → ℝ, ContinuousOn f (Icc (0 : ℝ) n) ∧ Fredholm n K lam f ∧
          (∀ j t, t ∈ cell j → f t = trial F lam x j t) ∧
          (x ≠ 0 ↔ ∃ t ∈ Icc (0 : ℝ) n, f t ≠ 0)) ∧
      ((matchingMatrix F lam).det = 0 ↔ ∃ f, Eigenfunction (n := n) K lam f) ∧
      ((matchingMatrix F lam).det = 0 ↔
        ∃ f, Eigenfunction (n := n) K lam f ∧ (∫ t in (0 : ℝ)..(n : ℝ), (f t) ^ 2) = 1)) := by
  sorry

end OMA.S_mo_159285
