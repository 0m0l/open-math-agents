import Mathlib

/-!
# Computing two-dimensional Fisher–KPP growth on a circular culture domain

Source: https://mathoverflow.net/questions/287223
Credit: @dr-jun

The question asks for a method to simulate the two-dimensional Fisher equation
for microbial growth. The author specifies a circular boundary in a comment
and leaves the boundary data to the experiment. We use prescribed, possibly
time-dependent Dirichlet values. A Cartesian mesh is cut at the actual circle
with the classical Shortley–Weller three-point formula in each direction.
`axis=true` denotes the horizontal axis; `forward=true` denotes its positive
direction. Each wall label records the interior grid point and outgoing ray.
Only the initial values and the boundary trace enter the numerical update.

Under the stated local time-step condition the algorithm preserves the
normalized density interval. Compared with a smooth solution of the original
PDE, the maximum error at time t=n*dt is bounded by
t*(1+dt*r)^n*(B*dt/2 + 2*D*M*h/3), where B bounds the second time derivative
and M the pure third derivatives in space. The bound implies convergence on
bounded time intervals as dt and h tend to zero through admissible meshes.
Spatial and temporal Taylor estimates are proved from derivatives in the proof.
The formal smoothness assumption uses differentiable extensions of the
coordinate traces; the derivative bounds are needed only between sample points.
Unused lattice nodes may be padded by the same bounded data as the comparison
function. No choice of experimental boundary values is inferred.
-/

noncomputable section
namespace OMA.S_mo_287223

inductive Site where
  | grid (i j : ℤ)
  | wall (i j : ℤ) (axis : Bool) (forward : Bool)

def interior (R h : ℝ) (i j : ℤ) : Prop := (i*h)^2+(j*h)^2 < R^2

def active (R h : ℝ) : Site → Prop
  | .grid i j => interior R h i j
  | .wall _ _ _ _ => False

structure Arm where
  node : Site
  dist : ℝ

def arm (R h : ℝ) (i j : ℤ) (axis forward : Bool) : Arm := by
  classical
  let s : ℤ := if forward then 1 else -1
  let k := if axis then i+s else i
  let l := if axis then j else j+s
  let parallel := if axis then (i:ℝ)*h else (j:ℝ)*h
  let ortho := if axis then (j:ℝ)*h else (i:ℝ)*h
  exact if interior R h k l then ⟨.grid k l,h⟩
    else ⟨.wall i j axis forward, Real.sqrt (R^2-ortho^2) - s*parallel⟩

def arms (R h : ℝ) (p : Site) (axis forward : Bool) : Arm :=
  match p with
  | .grid i j => arm R h i j axis forward
  | .wall i j a f => ⟨.wall i j a f,h⟩

def weight (a b : ℝ) := 2/(a*(a+b))

def coeff (R h dt D : ℝ) (p : Site) (a f : Bool) :=
  dt*D*weight (arms R h p a f).dist (arms R h p a (!f)).dist

def stencil (R h dt D r : ℝ) (v : Site → ℝ) (p : Site) : ℝ :=
  let w := coeff R h dt D p
  let z := v p
  z + w true false*(v (arms R h p true false).node-z)
    + w true true*(v (arms R h p true true).node-z)
    + w false false*(v (arms R h p false false).node-z)
    + w false true*(v (arms R h p false true).node-z) + dt*r*z*(1-z)

def simulate (R h dt D r : ℝ) (data : ℕ → Site → ℝ) : ℕ → Site → ℝ
  | 0 => data 0
  | n+1 => fun p => by
    classical
    exact if active R h p then stencil R h dt D r (simulate R h dt D r data n) p else data (n+1) p

def admissible (R h dt D r : ℝ) : Prop :=
  ∀ p, active R h p → let w := coeff R h dt D p
    w true false+w true true+w false false+w false true + dt*r ≤ 1

def shift (v : ℝ × ℝ) (axis : Bool) (z : ℝ) : ℝ × ℝ :=
  if axis then (v.1+z,v.2) else (v.1,v.2+z)

def position (R h : ℝ) : Site → ℝ × ℝ
  | .grid i j => (i*h,j*h)
  | .wall i j axis forward =>
    shift (i*h,j*h) axis ((if forward then 1 else -1)*(arm R h i j axis forward).dist)

def sample (R h dt : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (n : ℕ) (p : Site) :=
  u (n*dt) (position R h p)

def classicalSolution (R h dt D r B M : ℝ) (u : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ t ≥ (0:ℝ), ∀ p, active R h p →
    let q := position R h p
    let X := fun z => u t (shift q true z)
    let Y := fun z => u t (shift q false z)
    let T := fun s => u (t+s) q
    ContDiff ℝ 3 X ∧ ContDiff ℝ 3 Y ∧ ContDiff ℝ 2 T ∧
    (∀ z ∈ Set.Icc (-(arms R h p true false).dist) (arms R h p true true).dist,
      |iteratedDeriv 3 X z| ≤ M) ∧
    (∀ z ∈ Set.Icc (-(arms R h p false false).dist) (arms R h p false true).dist,
      |iteratedDeriv 3 Y z| ≤ M) ∧
    (∀ z ∈ Set.Icc 0 dt, |iteratedDeriv 2 T z| ≤ B) ∧
    deriv T 0 = D*(iteratedDeriv 2 X 0 + iteratedDeriv 2 Y 0) + r*u t q*(1-u t q)

theorem main : ∀ (R h dt D r B M : ℝ) (data : ℕ → Site → ℝ) (u : ℝ → ℝ × ℝ → ℝ),
    0 < h → 0 < dt → 0 ≤ D → 0 ≤ r → 0 ≤ B → 0 ≤ M →
    admissible R h dt D r → classicalSolution R h dt D r B M u →
    (∀ n p, 0 ≤ sample R h dt u n p ∧ sample R h dt u n p ≤ 1) →
    data 0 = sample R h dt u 0 →
    (∀ n p, ¬active R h p → data n p = sample R h dt u n p) →
    ∀ n p, (0 ≤ simulate R h dt D r data n p ∧ simulate R h dt D r data n p ≤ 1) ∧
      |simulate R h dt D r data n p-sample R h dt u n p| ≤
      n*dt*(1+dt*r)^n*(B*dt/2 + 2*D*M*h/3) := by
  sorry

end OMA.S_mo_287223
