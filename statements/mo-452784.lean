import Mathlib

/-!
Source: https://mathoverflow.net/questions/452784
Credit: @kent234535

Scope: can the specified traction solution fail to preserve the Levi-Civita
connection or the Riemann curvature tensor, and can it be a gradient beyond
Euclidean domains? The example is the compact cylinder [1,2] × (ℝ/ℤ)
with metric dt² + t¹² dθ². Tensors are written in the global frame
∂t, ∂θ. All coefficients are independent of θ, so they descend to the
circle. At either boundary the unit outward normal is ±∂t, which explains
the equivalent traction condition on the first row of the metric variation.
The equation is div(L_u g) = 0, equivalently 2 Def* Def u = 0.
-/

open Set

namespace OMA.S_mo_452784

abbrev Index := Fin 2
abbrev Coeff := ℝ → ℝ
abbrev TensorTwo := Index → Index → Coeff
abbrev Cylinder := Icc (1 : ℝ) 2 × AddCircle (1 : ℝ)

noncomputable section

def coordDerivative (i : Index) (f : Coeff) (t : ℝ) : ℝ :=
  if i = 0 then deriv f t else 0

def metric (i j : Index) (t : ℝ) : ℝ :=
  if i ≠ j then 0 else if i = 0 then 1 else t ^ 12

def inverseMetric (i j : Index) (t : ℝ) : ℝ :=
  if i ≠ j then 0 else if i = 0 then 1 else (t ^ 12)⁻¹

def christoffel (k i j : Index) (t : ℝ) : ℝ :=
  if k = 0 ∧ i = 1 ∧ j = 1 then -6 * t ^ 11
  else if k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then 6 / t
  else 0

def leviCivitaFormula (k i j : Index) (t : ℝ) : ℝ :=
  (∑ m, inverseMetric k m t *
    (coordDerivative i (metric m j) t + coordDerivative j (metric i m) t -
      coordDerivative m (metric i j) t)) / 2

def field (f : Coeff) (i : Index) (t : ℝ) : ℝ :=
  if i = 0 then f t else 0

def lieMetric (f : Coeff) (i j : Index) (t : ℝ) : ℝ :=
  ∑ m, (field f m t * coordDerivative m (metric i j) t +
    metric m j t * coordDerivative i (field f m) t +
    metric i m t * coordDerivative j (field f m) t)

def covariantTwo (s : TensorTwo) (j k i : Index) (t : ℝ) : ℝ :=
  coordDerivative j (s k i) t -
    ∑ m, (christoffel m j k t * s m i t + christoffel m j i t * s k m t)

def divergence (s : TensorTwo) (i : Index) (t : ℝ) : ℝ :=
  ∑ j, ∑ k, inverseMetric j k t * covariantTwo s j k i t

def lieConnection (f : Coeff) (k i j : Index) (t : ℝ) : ℝ :=
  (∑ m, (field f m t * coordDerivative m (christoffel k i j) t -
    christoffel m i j t * coordDerivative m (field f k) t +
    christoffel k m j t * coordDerivative i (field f m) t +
    christoffel k i m t * coordDerivative j (field f m) t)) +
    coordDerivative i (coordDerivative j (field f k)) t

def curvature (k l i j : Index) (t : ℝ) : ℝ :=
  coordDerivative i (christoffel k j l) t - coordDerivative j (christoffel k i l) t +
    ∑ m, (christoffel k i m t * christoffel m j l t -
      christoffel k j m t * christoffel m i l t)

def lieCurvature (f : Coeff) (k l i j : Index) (t : ℝ) : ℝ :=
  ∑ m, (field f m t * coordDerivative m (curvature k l i j) t -
    curvature m l i j t * coordDerivative m (field f k) t +
    curvature k m i j t * coordDerivative l (field f m) t +
    curvature k l m j t * coordDerivative i (field f m) t +
    curvature k l i m t * coordDerivative j (field f m) t)

theorem main :
    CompactSpace Cylinder ∧
    (∀ t ∈ Icc (1 : ℝ) 2, (0 < metric 0 0 t ∧ 0 < metric 1 1 t) ∧
      (∀ k j, (∑ m, inverseMetric k m t * metric m j t) =
        if k = j then 1 else 0) ∧
      ∀ k i j, christoffel k i j t = leviCivitaFormula k i j t) ∧
    ∃ f potential : Coeff,
      ContDiffOn ℝ ⊤ f (Ioi 0) ∧ ContDiffOn ℝ ⊤ potential (Ioi 0) ∧
      (∀ t ∈ Ioi (0 : ℝ), ∀ i,
        field f i t = ∑ j, inverseMetric i j t * coordDerivative j potential t) ∧
      (∀ t ∈ Ioo (1 : ℝ) 2, ∀ i, divergence (lieMetric f) i t = 0) ∧
      (∀ t : ℝ, t = 1 ∨ t = 2 → ∀ j, lieMetric f 0 j t = metric 0 j t) ∧
      ∃ t ∈ Ioo (1 : ℝ) 2,
        lieConnection f 0 0 0 t ≠ 0 ∧ lieCurvature f 1 0 1 0 t ≠ 0 := by
  sorry

end

end OMA.S_mo_452784
