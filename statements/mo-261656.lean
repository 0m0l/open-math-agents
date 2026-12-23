import Mathlib.Init

/-!
# Proper Regular Semistable Compactification of `Spec(Z_p[x_0, ..., x_d]/(x_0 ... x_d - p))` (mo-261656)

This file formalizes MathOverflow question `mo-261656`:
Given the regular semistable affine scheme
`U_d = Spec(Z_p[x_0, ..., x_d] / (x_0 * ... * x_d - p))` over `Z_p` (or any DVR `(R, π)`),
how does one construct a proper, regular, semistable `Z_p`-scheme `X_d` containing `U_d`
as an affine open subscheme, and why does naive homogenization fail for `d > 1`?

We formalize from first principles (pure `Mathlib.Init`):
1. **Obstruction to Naive Homogenization (`d = 1` vs `d ≥ 2`)**:
   On the affine chart `X_0 = 1` of the naive projective closure
   `Proj R[X_0, ..., X_d, T] / (X_0 * ... * X_d - π * T^{d+1})`, the defining equation is
   `F_d(u_1, ..., u_d, t, π) = u_1 * ... * u_d - π * t^{d+1}`.
   At the point `P = (0, ..., 0)` at infinity in the special fiber, `F_1 ∉ m^2` (regular),
   whereas for every `d ≥ 2`, `F_d ∈ m^2` (singular: all first partial derivatives vanish).
2. **General Proper, Regular, Semistable Toric Compactification for Every `d ≥ 1`**:
   In the lattice `N_d = Z^{d+1}` with height functional `h(v) = v_d`, starting from the
   base fan of `P^d_R` and performing `d` successive star subdivisions along the
   2-faces `(e_0, r_k)` (`k = 0, ..., d-1`) — geometrically, blowing up `d` smooth
   codimension-2 centers in the special fiber of `P^d_R` — yields a finite fan `fan` of
   unimodular cones (`UnimodularCone d`) such that:
   - Every cone is unimodular and semistable (all rays have height in `{0, 1}`, at least
     one has height `1`), giving regular affine charts `R[y_0, ..., y_d] / (∏_{h(v_i)=1} y_i - π)`
     whose special fiber is a reduced strict normal crossings divisor (`ChartEqIsSNC`);
   - `fan` covers the entire upper half-space `{x ∈ Z^{d+1} : h(x) ≥ 0}` (`FanComplete`),
     giving properness over `Spec(R)`;
   - Any two cones in `fan` intersect along a common face (`FanCompatible`), giving a
     separated toric gluing;
   - The standard cone `standardURays d` (with chart `R[x_0, ..., x_d]/(x_0 ... x_d - π)`)
     is a maximal cone of `fan`, so `U_d ↪ X(fan)` is an affine open immersion.
3. **Explicit `d = 2` Compactification of `Z_p[x, y, z] / (x*y*z - p)`**:
   Exhibits the 7-cone unimodular semistable complete fan `fan2` whose special fiber has
   exactly 3 irreducible components (corresponding to `(0,0,1)`, `(1,0,1)`, `(0,1,1)`, all
   of multiplicity `1`), with `U_2` as the unique triple-intersection chart.
-/

namespace OMA.S_mo_261656

/-! ## Section 1: Finite Sums and Multivariate Polynomials for Naive Homogenization -/

/-- Inclusive finite sum `∑_{i=0}^{n-1} f i` over `Fin n` in `Int`. -/
def finSum {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

/-- Finite sum over `Fin n` in `Nat`. -/
def finSumNat {n : Nat} (f : Fin n → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => finSumNat (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

/-- A monomial term `(coeff, exponent vector)` in `n` variables over `Int`. -/
structure PolyTerm (n : Nat) where
  coeff : Int
  exp : Fin n → Nat

/-- A multivariate polynomial in `n` variables represented as a list of monomial terms. -/
abbrev MPoly (n : Nat) : Type := List (PolyTerm n)

/-- Total degree of an exponent vector. -/
def totalDeg {n : Nat} (e : Fin n → Nat) : Nat :=
  finSumNat e

/-- Membership in the square of the maximal ideal `m^2 = (v_0, ..., v_{n-1})^2` at the origin:
every nonzero term has total degree `≥ 2` (equivalently, constant and linear parts vanish). -/
def InMaxIdealSq {n : Nat} (p : MPoly n) : Prop :=
  ∀ t ∈ p, t.coeff ≠ 0 → 2 ≤ totalDeg t.exp

/-- Defining equation `F_d(u_1, ..., u_d, t, π) = u_1 * ... * u_d - π * t^{d+1}` on the
affine chart `X_0 = 1` of the naive projective closure `Proj R[X_0,...,X_d,T]/(X_0...X_d - π T^{d+1})`.
Variables: indices `0 .. d-1` are `u_1 .. u_d`, index `d` is `t`, index `d+1` is `π`. -/
def naiveHomogChart (d : Nat) : MPoly (d + 2) :=
  [ { coeff := 1
      exp := fun i => if i.val < d then 1 else 0 },
    { coeff := -1
      exp := fun i => if i.val = d then d + 1 else if i.val = d + 1 then 1 else 0 } ]

/-! ## Section 2: Lattice Geometry, Unimodular Cones, and Semistable Toric Fans -/

/-- Lattice vector in `N_d = Z^{d+1}`; the last coordinate `v ⟨d, _⟩` is the height `h(v)`. -/
abbrev Vec (d : Nat) : Type := Fin (d + 1) → Int

/-- Standard pairing (dot product) on `Z^{d+1}`. -/
def dot {d : Nat} (u v : Vec d) : Int :=
  finSum (fun k : Fin (d + 1) => u k * v k)

/-- Height functional `h(v) = v_d` on `N_d = Z^{d+1}`. -/
def height {d : Nat} (v : Vec d) : Int :=
  v ⟨d, Nat.lt_succ_self d⟩

/-- Dual height functional `h^* = (0, ..., 0, 1) ∈ M_d` corresponding to the uniformizer `π`. -/
def heightDual (d : Nat) : Vec d :=
  fun k => if k.val = d then 1 else 0

/-- A `(d+1)`-dimensional unimodular simplicial cone in `N_d = Z^{d+1}`, equipped with its
explicit ray generators `rays` and dual `Z`-basis `dual` satisfying `dual * rays = I`
and `rays * dual = I`. -/
structure UnimodularCone (d : Nat) where
  rays : Fin (d + 1) → Vec d
  dual : Fin (d + 1) → Vec d
  dual_rays : ∀ i j : Fin (d + 1), dot (dual i) (rays j) = if i = j then 1 else 0
  rays_dual : ∀ k m : Fin (d + 1),
    finSum (fun i : Fin (d + 1) => rays i k * dual i m) = if k = m then 1 else 0

/-- Membership of a lattice point `x ∈ Z^{d+1}` in a unimodular cone `σ`:
all dual coordinates `⟨w_i, x⟩` are non-negative. -/
def InCone (d : Nat) (σ : UnimodularCone d) (x : Vec d) : Prop :=
  ∀ i : Fin (d + 1), 0 ≤ dot (σ.dual i) x

/-- Semistability (reduced strict normal crossings) condition on a unimodular cone `σ`:
every ray has height `0` or `1`, and at least one ray has height `1`. -/
def ConeSemistable (d : Nat) (σ : UnimodularCone d) : Prop :=
  (∀ i : Fin (d + 1), height (σ.rays i) = 0 ∨ height (σ.rays i) = 1) ∧
  (∃ i : Fin (d + 1), height (σ.rays i) = 1)

/-- Strict normal crossings chart equation in dual coordinates:
the uniformizer `h^* = (0, ..., 0, 1)` equals the sum of those dual basis vectors `w_i`
for which `h(v_i) = 1`, corresponding to `R[y_0, ..., y_d] / (∏_{h(v_i)=1} y_i - π)`. -/
def ChartEqIsSNC (d : Nat) (σ : UnimodularCone d) : Prop :=
  ∀ k : Fin (d + 1),
    finSum (fun i : Fin (d + 1) => if height (σ.rays i) = 1 then σ.dual i k else 0) =
    heightDual d k

/-- Completeness (properness over `Spec(R)`) of a finite fan `fan`:
every lattice vector `x ∈ Z^{d+1}` with non-negative height `h(x) ≥ 0` lies in some cone of `fan`. -/
def FanComplete (d : Nat) (fan : List (UnimodularCone d)) : Prop :=
  ∀ x : Vec d, 0 ≤ height x → ∃ σ ∈ fan, InCone d σ x

/-- Common-face intersection property of a unimodular simplicial fan `fan`:
if `x ∈ σ_1 ∩ σ_2`, then every ray of `σ_1` with strictly positive coordinate in `x`
appears as a ray of `σ_2` with the exact same coordinate (so `σ_1 ∩ σ_2` is a common face). -/
def FanCompatible (d : Nat) (fan : List (UnimodularCone d)) : Prop :=
  ∀ σ1 ∈ fan, ∀ σ2 ∈ fan, ∀ x : Vec d,
    InCone d σ1 x → InCone d σ2 x →
    ∀ i : Fin (d + 1), 0 < dot (σ1.dual i) x →
      ∃ j : Fin (d + 1), σ2.rays j = σ1.rays i ∧ dot (σ2.dual j) x = dot (σ1.dual i) x

/-- Standard height-1 origin ray `e_0 = (0, ..., 0, 1) ∈ N_d`. -/
def e0 (d : Nat) : Vec d :=
  fun k => if k.val = d then 1 else 0

/-- Standard height-1 unit-step ray `e_{j+1} = (0, ..., 1, ..., 0, 1) ∈ N_d` for `j : Fin d`. -/
def ePos (d : Nat) (j : Fin d) : Vec d :=
  fun k => (if k.val = j.val then 1 else 0) + (if k.val = d then 1 else 0)

/-- The ray tuple `(e_1, ..., e_d, e_0)` of the standard affine chart cone `σ_0`
for `U_d = Spec(R[x_0, ..., x_d] / (x_0 * ... * x_d - π))`. -/
def standardURays (d : Nat) : Fin (d + 1) → Vec d :=
  fun i => if h : i.val < d then ePos d ⟨i.val, h⟩ else e0 d

/--
Main theorem for `mo-261656`:
1. Naive homogenization `u_1 ... u_d - π t^{d+1}` is regular at `(0,...,0)` for `d = 1`,
   and singular (`∈ m^2`) for every `d ≥ 2`.
2. For every `d ≥ 1`, there exists a finite complete compatible fan `fan` of unimodular
   semistable cones over `Z^{d+1}_{≥ 0}` whose charts satisfy the strict normal crossings
   equation `ChartEqIsSNC` and which contains `standardURays d` as a maximal cone (so
   `U_d = Spec(Z_p[x_0, ..., x_d] / (x_0 * ... * x_d - p))` embeds as an affine open in a
   proper, regular, semistable `Z_p`-scheme `X(fan)`).
3. For `d = 2` (`Z_p[x, y, z] / (x*y*z - p)`), there exists an explicit 7-cone unimodular
   semistable complete compatible fan `fan2` whose special fiber has 3 multiplicity-1
   components (`e_0`, `e_1`, `e_2`), with `U_2` as the unique triple-intersection chart.
-/
theorem main :
    -- Part 1: Naive homogenization succeeds at d = 1 and fails (singular) for all d ≥ 2
    (¬ InMaxIdealSq (naiveHomogChart 1) ∧
      ∀ d : Nat, 2 ≤ d → InMaxIdealSq (naiveHomogChart d)) ∧
    -- Part 2: General proper regular semistable toric compactification for all d ≥ 1
    (∀ d : Nat, 1 ≤ d →
      ∃ fan : List (UnimodularCone d),
        (∀ σ ∈ fan, ConeSemistable d σ) ∧
        (∀ σ ∈ fan, ChartEqIsSNC d σ) ∧
        FanComplete d fan ∧
        FanCompatible d fan ∧
        (∃ σ ∈ fan, σ.rays = standardURays d)) ∧
    -- Part 3: Explicit 7-cone compactification for d = 2: Z_p[x, y, z] / (x*y*z - p)
    (∃ fan2 : List (UnimodularCone 2),
      fan2.length = 7 ∧
      (∀ σ ∈ fan2, ConeSemistable 2 σ) ∧
      (∀ σ ∈ fan2, ChartEqIsSNC 2 σ) ∧
      FanComplete 2 fan2 ∧
      FanCompatible 2 fan2 ∧
      (∃ σ ∈ fan2, σ.rays = standardURays 2) ∧
      (∀ σ ∈ fan2, ∀ i : Fin 3, height (σ.rays i) = 1 →
        σ.rays i = e0 2 ∨
        σ.rays i = ePos 2 ⟨0, by decide⟩ ∨
        σ.rays i = ePos 2 ⟨1, by decide⟩) ∧
      (∀ σ ∈ fan2, (∀ i : Fin 3, height (σ.rays i) = 1) →
        ∀ i : Fin 3, ∃ j : Fin 3, σ.rays i = standardURays 2 j)) := by
  sorry

end OMA.S_mo_261656
