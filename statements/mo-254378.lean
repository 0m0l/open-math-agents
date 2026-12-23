import Mathlib

/-!
For the two-component transport equation of MO 254378, the two scalar
characteristic flows are explicit. Repeated integration along them gives
a series for the coupled problem, even for a nondiagonal reaction matrix.
On any interval avoiding coefficient poles we extend the coefficients
and the initial data by endpoint values to define the integrals on the
line. On every compact region closed under backward characteristics and
contained in the interval, any classical solution agrees with the series.
For continuous initial data the series solves the differential equation
along each characteristic. Thus no spatial derivative of rough initial
data is required. When neither speed vanishes, a second series gives
classical separated solutions of any real time exponent and any two
prescribed component values at a spatial reference point.

Source: https://mathoverflow.net/questions/254378
Credit: @dzako.
-/

namespace OMA.S_mo_254378

noncomputable section

abbrev I := Fin 2
abbrev Field := I → ℝ × ℝ → ℝ
abbrev Coeff := I → I → ℝ → ℝ
abbrev Trace := I → ℝ → ℝ

def clip (l r x : ℝ) : ℝ := max l (min r x)

def velo (a p : ℝ) (i : I) (x : ℝ) : ℝ :=
  if i=0 then -(1+a)*x else p-x

def flow (a p : ℝ) (i : I) (t x : ℝ) : ℝ :=
  if i=0 then Real.exp (-(1+a)*t)*x else p+Real.exp (-t)*(x-p)

def rationalCoeff (b c d e : I → I → ℝ) : Coeff := fun i j x ↦
  (x^2 + b i j * x + c i j) / (d i j * x + e i j)

def row (A : Coeff) (U : Field) (i : I) (z : ℝ × ℝ) : ℝ :=
  A i 0 z.2 * U 0 z + A i 1 z.2 * U 1 z

def term (a p : ℝ) (A : Coeff) (g : Trace) : ℕ → Field
  | 0, i, (t,x) => g i (flow a p i (-t) x)
  | n+1, i, (t,x) =>
    ∫ s in 0..t, row A (term a p A g n) i (s,flow a p i (s-t) x)

def series (a p : ℝ) (A : Coeff) (g : Trace) : Field := fun i z ↦
  ∑' n, term a p A g n i z

def modeTerm (B : Coeff) (v : I → ℝ) : ℕ → I → ℝ → ℝ
  | 0, i, _ => v i
  | n+1, i, x =>
    ∫ s in 0..x, B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s

theorem main : ∀ (a p l r : ℝ) (b c d e : I → I → ℝ) (g : Trace), l ≤ r →
    (∀ i j x, x ∈ Set.Icc l r → d i j*x+e i j ≠ 0) →
    (∀ i, ContinuousOn (g i) (Set.Icc l r)) →
    let A₀ := rationalCoeff b c d e
    let A : Coeff := fun i j x ↦ A₀ i j (clip l r x)
    let G : Trace := fun i x ↦ g i (clip l r x)
    let S := series a p A G
    (∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ n i t x,
      ‖term a p A G n i (t,x)‖ ≤ (K * |t|)^n / (n.factorial : ℝ) * C) ∧
    (∀ i z, Summable (fun n ↦ term a p A G n i z)) ∧
    (∀ i, Continuous (S i)) ∧
    (∀ i x, S i (0,x) = G i x) ∧
    (∀ i ξ t, HasDerivAt (fun s ↦ S i (s,flow a p i s ξ))
      (row A S i (t,flow a p i t ξ)) t) ∧
    (∀ i t x, x ∈ Set.Icc l r → DifferentiableAt ℝ (S i) (t,x) →
      fderiv ℝ (S i) (t,x) (1,velo a p i x) = row A₀ S i (t,x)) ∧
    (∀ (D : Set (ℝ × ℝ)), IsCompact D →
      (∀ z ∈ D, 0 ≤ z.1 ∧ z.2 ∈ Set.Icc l r) →
      (∀ z ∈ D, ∀ i s, s ∈ Set.Icc 0 z.1 →
        (s,flow a p i (s-z.1) z.2) ∈ D) →
      ∀ U : Field, (∀ i, Continuous (U i)) →
      (∀ i x, (0,x) ∈ D → U i (0,x) = g i x) →
      (∀ z ∈ D, ∀ i, DifferentiableAt ℝ (U i) z ∧
        fderiv ℝ (U i) z (1,velo a p i z.2) = row A₀ U i z) →
      ∀ i z, z ∈ D → U i z = S i z) ∧
    (∀ (σ ξ : ℝ) (v : I → ℝ), ξ ∈ Set.Icc l r →
      (∀ i x, x ∈ Set.Icc l r → velo a p i x ≠ 0) →
      let B : Coeff := fun i j s ↦
        (A₀ i j (clip l r (ξ+s)) - (if i=j then σ else 0)) /
          velo a p i (clip l r (ξ+s))
      let V : Field := fun i z ↦ Real.exp (σ*z.1) * ∑' n, modeTerm B v n i (z.2-ξ)
      (∀ i x, Summable (fun n ↦ modeTerm B v n i (x-ξ))) ∧
      (∀ i, V i (0,ξ) = v i) ∧
      (∀ i t x, x ∈ Set.Icc l r → DifferentiableAt ℝ (V i) (t,x) ∧
        fderiv ℝ (V i) (t,x) (1,velo a p i x) = row A₀ V i (t,x))) := by
  sorry

end

end OMA.S_mo_254378
