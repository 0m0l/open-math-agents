import OMAStatements.S_mo_154900

/-!
# Convex Polyhedra Jammed in `k` Disjoint Holes (MathOverflow #154900)

Complete resolution of Joseph O'Rourke's MathOverflow question #154900 (including Wlodek
Kuperberg's affine-invariant variant) for convex polytopes and convex bodies in `R^n` (`n >= 2`)
and in complete detail for `R^3`:

1. Boundary/solid cap equivalence, attainment, vertex dichotomy, and ball Tammes formula.
2. Concave 1D hypercube separation duality, 4-cycle fiber bounds, and exact `k = 2, 2^(n-1), 2^n`.
3. Full 3-cube spectrum: `d(C, 2) = 1`, `d(C, 3) = d(C, 4) = 2/3`, chiral `Z_2 -> C_1` breaking at
   `k = 5`, unique equatorial rational 6-cycles `d(C, 6) = 2/(3 * sqrt 3)`, algebraic degree-12
   `S_3 -> Z_2` breaking at `k = 7`, unique cuboctahedron `d(C, 8) = 1/3`, and `0` for `k >= 9`.
4. Regular `n`-simplex depths, universal polyhedral attainment of `d_n^*(k)`, exact simplex and
   Radon-Rankin cross-polytope rigidity (`k <= 2 * n`), strict drop (`k >= 2 * n + 1`), and sharp
   `Theta_n(k^(-2/(n-1)))` scaling (`1/(8 * k) <= d_3^*(k) <= 108/k`).
5. Affine-invariant depth: simplex characterization and sharp ellipsoid minimality at `k = 3`.
-/

namespace Mathoverflow154900

/-- Euclidean `n`-space `R^n` equipped with the standard `L^2` inner product and norm. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Support height `h_P(u) = sup_{x in P} <u, x>` of a set `P` in direction `u`. -/
noncomputable def supportHeight {n : ℕ} (P : Set (Euc n)) (u : Euc n) : ℝ :=
  sSup ((fun x : Euc n => @inner ℝ (Euc n) _ u x) '' P)

/-- Directional width `w_P(u) = h_P(u) + h_P(-u)` between parallel supporting hyperplanes. -/
noncomputable def directionalWidth {n : ℕ} (P : Set (Euc n)) (u : Euc n) : ℝ :=
  supportHeight P u + supportHeight P (-u)

/-- Open solid truncation cap `{x in P | h_P(u) - d < <u, x>}` of depth `d` in direction `u`. -/
def solidCap {n : ℕ} (P : Set (Euc n)) (u : Euc n) (d : ℝ) : Set (Euc n) :=
  {x : Euc n | x ∈ P ∧ supportHeight P u - d < @inner ℝ (Euc n) _ u x}

/-- Open surface truncation disk `{x in frontier P | h_P(u) - d < <u, x>}` of depth `d`. -/
def surfaceCap {n : ℕ} (P : Set (Euc n)) (u : Euc n) (d : ℝ) : Set (Euc n) :=
  {x : Euc n | x ∈ frontier P ∧ supportHeight P u - d < @inner ℝ (Euc n) _ u x}

/-- Admissible `k`-hole configuration of depth `d`: unit outer normals `u_i`, proper cutting depth
`0 < d < w_P(u_i)`, and pairwise disjoint open surface truncation disks `surfaceCap P (u_i) d`. -/
def IsAdmissibleHoleConfig {n k : ℕ} (P : Set (Euc n)) (u : Fin k → Euc n) (d : ℝ) : Prop :=
  0 < d ∧
    (∀ i : Fin k, ‖u i‖ = 1 ∧ d < directionalWidth P (u i)) ∧
    Pairwise (fun i j : Fin k => Disjoint (surfaceCap P (u i) d) (surfaceCap P (u j) d))

/-- Optimal `k`-hole jamming depth `d(P, k)` (`0` when no positive depth is admissible). -/
noncomputable def jammingDepth {n : ℕ} (P : Set (Euc n)) (k : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ u : Fin k → Euc n, IsAdmissibleHoleConfig P u d}

/-- A `k`-tuple of unit directions attains the optimal positive jamming depth `d(P, k)`. -/
def IsOptimalHoleConfig {n k : ℕ} (P : Set (Euc n)) (u : Fin k → Euc n) : Prop :=
  IsAdmissibleHoleConfig P u (jammingDepth P k)

/-- A convex body in `R^n`: a compact convex subset with nonempty interior. -/
def IsConvexBody {n : ℕ} (P : Set (Euc n)) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- Full-dimensional convex polytope in `R^n`: finite convex hull with nonempty interior. -/
def IsConvexPolytope {n : ℕ} (P : Set (Euc n)) : Prop :=
  (∃ V : Finset (Euc n), P = convexHull ℝ (V : Set (Euc n))) ∧ (interior P).Nonempty

/-- `P` has a minimal circumscribed Euclidean ball of radius exactly `1`. -/
def HasMinCircumradiusOne {n : ℕ} (P : Set (Euc n)) : Prop :=
  (∃ c : Euc n, P ⊆ Metric.closedBall c 1) ∧
    ∀ (c : Euc n) (r : ℝ), P ⊆ Metric.closedBall c r → 1 ≤ r

/-- A compact convex body in `R^n` of minimal circumradius `1`. -/
def IsUnitCircumradiusBody {n : ℕ} (P : Set (Euc n)) : Prop :=
  IsConvexBody P ∧ HasMinCircumradiusOne P

/-- A full-dimensional convex polytope in `R^n` of minimal circumradius `1`. -/
def IsUnitCircumradiusPolytope {n : ℕ} (P : Set (Euc n)) : Prop :=
  IsConvexPolytope P ∧ HasMinCircumradiusOne P

/-- Extremal `k`-hole jamming depth `d_n^*(k)` over unit-circumradius polytopes in `R^n`. -/
noncomputable def extremalDepth (n k : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ P : Set (Euc n), IsUnitCircumradiusPolytope P ∧ d = jammingDepth P k}

/-- Extreme point of `P`: not a strict convex combination of distinct points of `P`. -/
def IsExtremePoint {n : ℕ} (P : Set (Euc n)) (v : Euc n) : Prop :=
  v ∈ P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ,
    0 < t → t < 1 → (1 - t) • x + t • y = v → x = v ∧ y = v

/-- The axis-aligned `n`-cube `C_n = [-1/sqrt(n), 1/sqrt(n)]^n` inscribed in the unit sphere. -/
def unitHypercube (n : ℕ) : Set (Euc n) :=
  {x : Euc n | ∀ r : Fin n, |x r| ≤ 1 / Real.sqrt (n : ℝ)}

/-- The axis-aligned 3-cube `C = [-1/sqrt(3), 1/sqrt(3)]^3` inscribed in the unit sphere. -/
abbrev unitCube : Set (Euc 3) := unitHypercube 3

/-- A sign vector in `{-1, 1}^n`. -/
def IsSignVector {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ r : Fin n, s r = 1 ∨ s r = -1

/-- Unit corner vector `(1/sqrt(n)) * s` in `R^n` associated with a sign vector `s`. -/
noncomputable def cornerNormal {n : ℕ} (s : Fin n → ℝ) : Euc n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun r : Fin n => s r / Real.sqrt (n : ℝ))

/-- Predicate that `u` is one of the `2^n` unit corner normals `(+-1/sqrt n, ..., +-1/sqrt n)`. -/
def IsCornerNormal {n : ℕ} (u : Euc n) : Prop :=
  ∃ s : Fin n → ℝ, IsSignVector s ∧ u = cornerNormal s

/-- Predicate that `u` is a unit corner normal of prescribed sign parity `p in {-1, 1}`. -/
def IsParityCornerNormal {n : ℕ} (p : ℝ) (u : Euc n) : Prop :=
  ∃ s : Fin n → ℝ, IsSignVector s ∧ (∏ r : Fin n, s r) = p ∧ u = cornerNormal s

/-- Minimax pairwise separation `2 * sup_{t in [0,1]} sum_{u_r v_r < 0} min(t|u_r|, (1-t)|v_r|)`
governing disjointness of truncation caps on `unitHypercube n`. -/
noncomputable def cubePairSep {n : ℕ} (u v : Euc n) : ℝ :=
  2 * sSup ((fun t : ℝ =>
    ∑ r : Fin n,
      if u r * v r < 0 then min (t * |u r|) ((1 - t) * |v r|) else 0) '' Set.Icc 0 1)

/-- Action of a hyperoctahedral symmetry `(s, sigma)` in `{-1, 1}^n x S_n` on `R^n`. -/
def cubeSymm {n : ℕ} (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (u : Euc n) : Euc n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun r : Fin n => s r * u (σ r))

/-- Equatorial rational 6-cycle on `unitCube`: omitting `{s, -s}`, the six distinct unit vectors
with coordinates `+-2/3, +-2/3, -+1/3` on the remaining six sign orthants. -/
def IsEquatorialSixCycle (u : Fin 6 → Euc 3) : Prop :=
  ∃ s : Fin 3 → ℝ, IsSignVector s ∧ Function.Injective u ∧
    ∀ i : Fin 6, ∃ (p : ℝ) (r₀ : Fin 3), (p = 1 ∨ p = -1) ∧
      u i r₀ = -(p * s r₀) * (1 / 3) ∧
      ∀ r : Fin 3, r ≠ r₀ → u i r = p * s r * (2 / 3)

/-- `Z_2`-symmetric 5-hole configuration on an induced `P_5` of `unitCube` (up to `B_3` and
relabeling), with canonical signs invariant under `(x, y, z) |-> (y, x, z)`. -/
def IsZ2SymmetricP5Config (u : Fin 5 → Euc 3) : Prop :=
  (∀ i : Fin 5, ‖u i‖ = 1) ∧
    ∃ (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (pm : Equiv.Perm (Fin 5)),
      IsSignVector s ∧
      (let w : Fin 5 → Euc 3 := fun i => cubeSymm s σ (u (pm i))
       w 0 0 ≤ 0 ∧ 0 ≤ w 0 1 ∧ 0 ≤ w 0 2 ∧
       w 1 0 ≤ 0 ∧ 0 ≤ w 1 1 ∧ w 1 2 ≤ 0 ∧
       w 2 0 ≤ 0 ∧ w 2 1 ≤ 0 ∧ w 2 2 ≤ 0 ∧
       w 4 0 = w 0 1 ∧ w 4 1 = w 0 0 ∧ w 4 2 = w 0 2 ∧
       w 3 0 = w 1 1 ∧ w 3 1 = w 1 0 ∧ w 3 2 = w 1 2 ∧
       w 2 1 = w 2 0)

/-- `S_3`-symmetric 7-hole configuration on a punctured 3-cube (up to `B_3` and relabeling),
omitting `(+,+,+)` and invariant under coordinate permutations in `S_3`. -/
def IsS3SymmetricK7Config (u : Fin 7 → Euc 3) : Prop :=
  (∀ i : Fin 7, ‖u i‖ = 1) ∧
    ∃ (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (pm : Equiv.Perm (Fin 7))
      (x₀ a b c d : ℝ),
      IsSignVector s ∧ 0 ≤ x₀ ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      (let w : Fin 7 → Euc 3 := fun i => cubeSymm s σ (u (pm i))
       w 0 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-x₀, -x₀, -x₀] ∧
       w 1 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![b, -a, -a] ∧
       w 2 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-a, b, -a] ∧
       w 3 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-a, -a, b] ∧
       w 4 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-c, d, d] ∧
       w 5 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![d, -c, d] ∧
       w 6 = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![d, d, -c])

/-- Degree-12 integer polynomial for the optimal `S_3`-symmetric 7-hole depth on `unitCube`. -/
def cubeSevenSymPoly (s : ℝ) : ℝ :=
  1024 - 6144 * s + 4608 * s ^ 2 + 36864 * s ^ 3 - 84672 * s ^ 4 + 31104 * s ^ 5 +
    70848 * s ^ 6 - 67392 * s ^ 7 + 19440 * s ^ 9 + 5832 * s ^ 10 - 17496 * s ^ 11 +
    6561 * s ^ 12

/-- A regular `n`-simplex inscribed in the unit sphere of `R^n` (centered at the origin). -/
def IsRegularUnitSimplex {n : ℕ} (P : Set (Euc n)) : Prop :=
  ∃ v : Fin (n + 1) → Euc n,
    (∀ i : Fin (n + 1), ‖v i‖ = 1) ∧
    (∀ i j : Fin (n + 1), i ≠ j → @inner ℝ (Euc n) _ (v i) (v j) = -(1 / (n : ℝ))) ∧
    P = convexHull ℝ (Set.range v)

/-- Regular unit-circumradius tetrahedron in `R^3` (even-parity vertices of `unitCube`). -/
noncomputable def regularTetrahedron : Set (Euc 3) :=
  convexHull ℝ (Set.range fun i : Fin 4 =>
    cornerNormal (match i with
      | 0 => ![1, 1, 1]
      | 1 => ![1, -1, -1]
      | 2 => ![-1, 1, -1]
      | 3 => ![-1, -1, 1]))

/-- Standard regular unit cross-polytope `conv(+-e_1, ..., +-e_n)` in `R^n`. -/
noncomputable def standardCrossPolytope (n : ℕ) : Set (Euc n) :=
  convexHull ℝ {x : Euc n |
    ∃ r : Fin n, x = EuclideanSpace.single r (1 : ℝ) ∨ x = -EuclideanSpace.single r (1 : ℝ)}

/-- A unit-circumradius congruent copy of the regular cross-polytope in `R^n`. -/
def IsRegularUnitCrossPolytope {n : ℕ} (P : Set (Euc n)) : Prop :=
  ∃ (c : Euc n) (e : Fin n → Euc n),
    Orthonormal ℝ e ∧
    P = convexHull ℝ {x : Euc n | ∃ r : Fin n, x = c + e r ∨ x = c - e r}

/-- Unit-circumradius equilateral triangular bipyramid in `R^3` with poles `(0, 0, +-1)`. -/
noncomputable def unitTriangularBipyramid : Set (Euc 3) :=
  convexHull ℝ (Set.range fun i : Fin 5 =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (match i with
      | 0 => ![1, 0, 0]
      | 1 => ![-1 / 2, Real.sqrt 3 / 2, 0]
      | 2 => ![-1 / 2, -(Real.sqrt 3 / 2), 0]
      | 3 => ![0, 0, 1]
      | 4 => ![0, 0, -1]))

/-- An `n`-simplex in `R^n`: the convex hull of `n + 1` affinely independent points. -/
def IsSimplex {n : ℕ} (P : Set (Euc n)) : Prop :=
  ∃ v : Fin (n + 1) → Euc n, AffineIndependent ℝ v ∧ P = convexHull ℝ (Set.range v)

/-- Central symmetry of a subset of `R^n` about some point `c`. -/
def IsCentrallySymmetric {n : ℕ} (P : Set (Euc n)) : Prop :=
  ∃ c : Euc n, ∀ x : Euc n, c + x ∈ P ↔ c - x ∈ P

/-- Affine-invariant `k`-hole depth `d_aff(P, k)` with cap depths `r * w_P(u_i)`, `r in (0, 1)`. -/
noncomputable def affineJammingDepth {n : ℕ} (P : Set (Euc n)) (k : ℕ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ u : Fin k → Euc n,
    (∀ i : Fin k, ‖u i‖ = 1) ∧
    Pairwise (fun i j : Fin k =>
      Disjoint (surfaceCap P (u i) (r * directionalWidth P (u i)))
        (surfaceCap P (u j) (r * directionalWidth P (u j))))}

/-! ### Section 1: General Convex-Body Foundations, Vertex Dichotomy, and Ball Formula -/

section Helpers

open Real

open scoped RealInnerProductSpace

open Finset Submodule Metric Filter
private abbrev iA {n} := @IsAdmissibleHoleConfig n
private abbrev iB {n} := @IsConvexBody n
private abbrev iP {n} := @IsConvexPolytope n
private abbrev iU {n} := @IsUnitCircumradiusPolytope n
private abbrev iY {n} := @IsUnitCircumradiusBody n
private abbrev iE {n} := @IsExtremePoint n
private abbrev iM {n} := @HasMinCircumradiusOne n
private abbrev iR {n} := @IsRegularUnitSimplex n
private abbrev iX {n} := @IsRegularUnitCrossPolytope n
private abbrev iS {n} := @IsSimplex n
private abbrev iC {n} := @IsCentrallySymmetric n
private abbrev iZ := IsZ2SymmetricP5Config
private abbrev i7 := IsS3SymmetricK7Config
private abbrev i6 := IsEquatorialSixCycle
private abbrev iK {n} := @IsCornerNormal n
private abbrev iQ {n} := @IsParityCornerNormal n
private abbrev iV {n} := @IsSignVector n
private abbrev uH := unitHypercube
private abbrev uC := unitCube
private abbrev sX := standardCrossPolytope
private abbrev uT := unitTriangularBipyramid
private abbrev rT := regularTetrahedron
private abbrev cH {E : Type*} [AddCommGroup E] [Module ℝ E] := @convexHull ℝ E _ _ _
private abbrev cB {α : Type*} [PseudoMetricSpace α] := @closedBall α _
private noncomputable abbrev eS {n} (i : Fin n) (a : ℝ) : Euc n := EuclideanSpace.single i a
private abbrev sR {α : Type*} {ι : Sort*} := @Set.range α ι
private abbrev fI {α β : Sort*} := @Function.Injective α β
private abbrev wSA {n} := (WithLp.equiv 2 (Fin n → ℝ)).symm
private abbrev sIC := @Set.Icc ℝ _
private lemma sCH {E : Type*} [AddCommGroup E] [Module ℝ E] (t : Set E) : t ⊆ cH t :=
  subset_convexHull ℝ t
private lemma cCH {E : Type*} [AddCommGroup E] [Module ℝ E] (t : Set E) : Convex ℝ (cH t) :=
  convex_convexHull ℝ t
private alias rI := real_inner_self_eq_norm_sq
private alias rC := real_inner_comm
private alias rN := real_inner_le_norm
private alias iAR := inner_add_right
private alias iSR := inner_smul_right
private alias iSL := inner_smul_left
private alias iBR := inner_sub_right
private alias iBL := inner_sub_left
private alias iNR := inner_neg_right
private alias iNL := inner_neg_left
private alias cJ := RCLike.conj_to_real
private alias mU := Finset.mem_univ
private alias mF := Finset.mem_filter
private alias mCB := Metric.mem_closedBall
private alias nSR := norm_sub_sq_real
private alias nAR := norm_add_sq_real
private alias sAD := Finset.sum_add_distrib
private alias sSD := Finset.sum_sub_distrib
private alias fC := Finset.card_univ
private alias fF := Fintype.card_fin
private alias sC := Finset.sum_const
private alias sG := Finset.sum_congr
private alias sL := Finset.sum_le_sum
private alias sN := Finset.sum_nonneg
private alias mD := div_mul_cancel₀
private alias mL := mul_le_mul_of_nonneg_left
private alias mR := mul_le_mul_of_nonneg_right
private alias dJ := Set.disjoint_left
private alias aE := Finset.add_sum_erase
private alias uN := Function.update_of_ne
private alias uS := Function.update_self
private alias f3 := Fin.sum_univ_three
private alias nA := Real.norm_eq_abs
private alias lA := le_antisymm
private alias lT := le_trans
private alias aN := abs_nonneg
private alias aP := abs_of_pos
private alias pL := pow_le_pow_left₀
private alias aG := abs_of_nonneg
private alias aO := abs_of_neg
private alias sQ := sq_nonneg
private alias cA := congr_arg
private alias cK := convex_closedBall
private alias cM := convexHull_min
private alias nS := norm_smul
private alias nG := norm_nonneg
private alias nP := norm_pos_iff
private alias dP := div_pos
private alias dN := div_nonneg
private alias mP := mul_pos
private alias mN := mul_nonneg
private alias oD := one_div_pos
private alias oC := one_div_mul_cancel
private alias sP := sq_pos_of_pos
private alias nU := nsmul_eq_mul
private alias bN := sub_nonneg
private alias bP := sub_pos
private alias lG := le_of_not_gt
private alias iI := isCompact_Icc
private alias iD := isCompact_closedBall
private alias rP := Real.sqrt_pos
private alias dR := div_le_div_of_nonneg_right
private alias pF := mul_lt_mul_of_pos_left
private alias pG := mul_lt_mul_of_pos_right
private alias nE := Set.not_nonempty_iff_eq_empty
private alias cC := continuous_const
private alias cI := continuous_id
private alias dZ := dist_zero_right
private alias dE := dist_eq_norm
private alias lL := lt_of_lt_of_le
private alias lE := lt_of_le_of_lt
private alias eQ := eq_div_iff
private alias lD := le_div_iff₀
private alias dI := div_le_iff₀
private alias pA := PiLp.add_apply
private alias pS := PiLp.sub_apply
private alias pM := PiLp.smul_apply
private alias pZ := PiLp.zero_apply
private alias p1 := PiLp.single_apply
private alias sE := smul_eq_mul
private alias mX := isMaxOn_iff
private alias sU := le_csSup
private alias uL := csSup_le
private alias fE := finrank_euclideanSpace
private alias mS := Real.mul_self_sqrt
private alias sS := Real.sq_sqrt
private alias nC := Nat.cast_pos
private alias nW := Nat.cast_nonneg
private alias nO := Nat.cast_one
private alias nB := Nat.cast_sub
private alias oP := one_pow
private alias oM := one_mul
private alias mO := mul_one
private alias zM := zero_mul
private alias m0 := mul_zero
private alias a0 := add_zero
private alias zA := zero_add
private alias sB := sub_self
private alias vP := div_pow
private alias wP := mul_pow
private alias eZ := eq_zero_of_pow_eq_zero
private alias eN := norm_eq_zero
private alias sZ := sub_eq_zero
private alias sI := sum_inner
private alias iW := inner_sum
private alias fJ := Finset.card_image_of_injective
private alias sO := Finset.sum_le_sum_of_subset_of_nonneg
private alias eI := Finset.mem_image
private alias eE := Finset.mem_erase
private alias eS0 := Finset.mem_singleton
private alias cE := Finset.card_erase_of_mem
private alias nR := Finset.ne_of_mem_erase
private alias sV := Finset.subset_univ
private alias mK := Finset.mul_sum
private alias sK := Finset.sum_pair
private alias iS0 := interior_subset
private alias iO0 := isOpen_interior
private alias mH := Metric.mem_nhds_iff
private alias aL := abs_le
private alias sA := sq_abs
private lemma qN1 {x : ℝ} (h0 : 0 ≤ x) (h : x ^ 2 = 1) : x = 1 :=
 (sq_eq_one_iff.mp h).resolve_right (by linarith)
private lemma qN2 {x : ℝ} (h : x ^ 2 ≤ 1) : x ≤ 1 :=
 (abs_le_of_sq_le_sq' (by rwa [oP]) zero_le_one).2
private alias kH := if_neg
private alias kI := if_pos
private alias kJ := Finset.sum_filter
private alias kK := Finset.sum_image
private alias kL := Finset.eq_of_subset_of_card_le
private alias kM := Classical.choose_spec
private alias kO := Classical.not_not
private alias kP := le_rfl
private alias kQ := continuous_apply
private alias kR := mem_of_mem_erase
private alias kS := mul_nonneg_of_nonpos_of_nonpos
private alias kT := mem_insert
private alias kU := mem_interior_iff_mem_nhds
private alias kV := card_eq_one
private alias kW := Fintype.linearIndependent_iff
private alias kX := div_le_one
private alias kY := lt_trichotomy
private alias kZ := Nat.cast_ofNat
private alias j0 := mul_assoc
private alias j1 := mem_orthogonal_singleton_iff_inner_right
private alias j2 := subset_span
private alias j3 := not_lt
private alias j4 := Finset.mem_sdiff
private alias k0 := congr_fun
private alias k1 := card_filter_add_card_filter_not
private alias k2 := lt_of_le_of_ne
private alias k3 := single_le_sum
private alias k4 := add_sub_cancel_left
private alias k5 := half_pos
private alias k6 := sum_eq_zero_iff_of_nonneg
private alias k7 := lt_or_gt_of_ne
private alias k8 := Fintype.equivFinOfCardEq
private alias k9 := Fintype.card_fun
private alias kA := Fintype.card_bool
private alias kB := affineIndependent_iff_linearIndependent_vsub
private alias kC := mul_one_div_cancel
private alias kD := abs_mul
private alias kE := abs_neg
private alias kF := Real.sSup_empty
private alias kG := eq_univ_of_card
private alias sX0 := sq_le_sq'
private alias fD := sum_div
private alias aR := add_sub_cancel_right
private alias mI := min_le_left
private alias mJ := min_le_right
private alias oI := Or.inl
private alias oR := Or.inr
private alias lO := lt_of_not_ge
private abbrev qG {n : ℕ} (f : Fin n → ℝ) : Euc n := (@wSA n) f
private lemma qn {n : ℕ} (f : Fin n → ℝ) (r : Fin n) : qG f r = f r := rfl
private lemma qh {n : ℕ} (x y : Euc n) : ⟪x, y⟫ = ∑ r : Fin n, x r * y r := by
 rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
private lemma q9 {n : ℕ} (x : Euc n) : ‖x‖ ^ 2 = ∑ r : Fin n, x r ^ 2 := by
 rw [EuclideanSpace.norm_eq, sS (sN fun r _ => sQ _)]; simp
private lemma qo {n : ℕ} (x : Euc n) (r : Fin n) : |x r| ≤ ‖x‖ := by
 have h1 : x r ^ 2 ≤ ‖x‖ ^ 2 := by rw [q9]; exact k3 (fun i _ => sQ (x i)) (mU r)
 have h2 : |x r| ^ 2 ≤ ‖x‖ ^ 2 := (by rwa [sA]); nlinarith [aN (x r), nG x]
private lemma q15 {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P) (u : Euc n) :
  BddAbove ((fun x : Euc n => ⟪u, x⟫) '' P) := (hP.image (cC.inner cI)).bddAbove
private lemma q4 {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P) (u : Euc n)
  {x : Euc n} (hx : x ∈ P) : ⟪u, x⟫ ≤ supportHeight P u := sU (q15 hP u) ⟨x, hx, rfl⟩
private lemma q8 {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P)
  (hne : P.Nonempty) (u : Euc n) : ∃ x ∈ P, ⟪u, x⟫ = supportHeight P u :=
  (hP.image (cC.inner cI)).sSup_mem (hne.image _)
private lemma qa {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P)
  (z0 : P.Nonempty) (u : Euc n) (c : ℝ) : supportHeight P u ≤ c ↔ ∀ x ∈ P, ⟪u, x⟫ ≤ c := by
 constructor
 · exact fun h x hx => (q4 hP u hx).trans h
 · exact fun h => uL (z0.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
private lemma q0E {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P)
  (u : Euc n) {x : Euc n} (hx : x ∈ P) : -supportHeight P (-u) ≤ ⟪u, x⟫ := by
 have h : ⟪-u, x⟫ ≤ supportHeight P (-u) := q4 hP (-u) hx; rw [iNL] at h; linarith
private lemma qE {n : ℕ} {P : Set (Euc n)} (hB : iB P)
  {u : Euc n} (hu : ‖u‖ = 1) : 0 < directionalWidth P u := by
 rcases hB with ⟨hP, _, x0, hx0⟩; rcases mH.mp (IsOpen.mem_nhds iO0 hx0) with ⟨ε, hε, z0⟩
 have z2 : x0 + (ε / 2) • u ∈ P := by
  apply iS0 (z0 _)
  rw [mem_ball, dE, k4, nS, hu, nA, aP (k5 hε)]; linarith
 have z1 : x0 - (ε / 2) • u ∈ P := by
  apply iS0 (z0 _)
  rw [mem_ball, dE, sub_sub_cancel_left, norm_neg, nS, hu, nA, aP (k5 hε)]; linarith
 have h1 : ⟪u, x0 + (ε / 2) • u⟫ ≤ supportHeight P u := q4 hP u z2
 have h2 : ⟪-u, x0 - (ε / 2) • u⟫ ≤ supportHeight P (-u) := q4 hP (-u) z1
 rw [iAR, iSR, rI, hu] at h1; rw [iNL, iBR, iSR, rI, hu] at h2; unfold directionalWidth; linarith
private lemma q1t {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P)
  (z1 : P.Nonempty) {c : Euc n} {r : ℝ} (z0 : P ⊆ cB c r)
  {u : Euc n} (hu : ‖u‖ = 1) : directionalWidth P u ≤ 2 * r := by
 rcases q8 hP z1 u with ⟨x, hx, hxu⟩; rcases q8 hP z1 (-u) with ⟨y, hy, z2⟩
 have h1 : ⟪u, x - c⟫ ≤ r := by
  calc ⟪u, x - c⟫ ≤ ‖u‖ * ‖x - c‖ := rN u (x - c)
    _ = ‖x - c‖ := by rw [hu, oM]
    _ ≤ r := mCB.mp (z0 hx)
 have h2 : ⟪-u, y - c⟫ ≤ r := by
  calc ⟪-u, y - c⟫ ≤ ‖-u‖ * ‖y - c‖ := rN (-u) (y - c)
    _ = ‖y - c‖ := by rw [norm_neg, hu, oM]
    _ ≤ r := mCB.mp (z0 hy)
 rw [iBR] at h1 h2; rw [iNL, iNL] at h2; rw [iNL] at z2; unfold directionalWidth; linarith
private lemma q14 {n : ℕ} (hn : 2 ≤ n) {u1 u2 : Euc n} (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) :
  ∃ w : Euc n, w ≠ 0 ∧ 0 ≤ ⟪u1, w⟫ ∧ 0 ≤ ⟪u2, w⟫ := by
 by_cases h : u1 + u2 = 0
 · have hu2 : u2 = -u1 := eq_neg_of_add_eq_zero_right h
   let i0 : Fin n := ⟨0, by omega⟩
   let i1 : Fin n := ⟨1, by omega⟩
   have z3 : i0 ≠ i1 := fun h => by simpa [i0, i1] using cA Fin.val h
   by_cases z0 : u1 i0 = 0 ∧ u1 i1 = 0
   · let w : Euc n := eS i0 (1 : ℝ)
     have z1 : w ≠ 0 := by
      intro hw; have : w i0 = 0 := by simp [hw]
      simp [w] at this
     have h0 : ⟪u1, w⟫ = 0 := by rw [qh]; simp [w, z0.1]
     refine ⟨w, z1, h0.symm.le, ?_⟩
     rw [hu2, iNL, h0, neg_zero]
   · let w : Euc n := qG fun r => if r = i0 then u1 i1 else if r = i1 then -u1 i0 else 0
     have z1 : w ≠ 0 := by
      intro hw; apply z0
      have ha : w i0 = 0 := (by simp [hw]); have hb : w i1 = 0 := (by simp [hw])
      simp only [w, qn, ↓reduceIte, kH z3.symm, neg_eq_zero] at ha hb; exact ⟨hb, ha⟩
     have h0 : ⟪u1, w⟫ = 0 := by
      rw [qh]; rw [← sum_subset (sV ({i0, i1} : Finset (Fin n)))]
      · rw [sK z3]; simp only [w, qn, ↓reduceIte, kH z3.symm]; ring
      · intro r _ hr; have z5 : r ≠ i0 := fun h => hr (by simp [h])
        have z4 : r ≠ i1 := fun h => hr (by simp [h]); simp [w, z5, z4]
     refine ⟨w, z1, h0.symm.le, ?_⟩
     rw [hu2, iNL, h0, neg_zero]
 · refine ⟨u1 + u2, h, ?_, ?_⟩
   · have z2 : ⟪u1, -u2⟫ ≤ 1 := by
      calc ⟪u1, -u2⟫ ≤ ‖u1‖ * ‖-u2‖ := rN u1 (-u2)
        _ = 1 := by rw [norm_neg, h1, h2, oM]
     rw [iNR] at z2; rw [iAR, rI, h1]; linarith
   · have z2 : ⟪u2, -u1⟫ ≤ 1 := by
      calc ⟪u2, -u1⟫ ≤ ‖u2‖ * ‖-u1‖ := rN u2 (-u1)
        _ = 1 := by rw [norm_neg, h1, h2, oM]
     rw [iNR] at z2; rw [iAR, rI, h2, add_comm]; linarith
private lemma q1w {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P)
  {x0 w : Euc n} (hx0 : x0 ∈ P) (hw : w ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ x0 + t • w ∈ frontier P := by
 rcases hP.isBounded.subset_closedBall x0 with ⟨R, hR⟩; have z8 : 0 < ‖w‖ := nP.mpr hw
 let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ x0 + t • w ∈ P}
 have z7 : T.Nonempty := ⟨0, kP, by simpa using hx0⟩
 have z2 : BddAbove T := by
  refine ⟨max 0 (R / ‖w‖), ?_⟩
  rintro t ⟨ht, z5⟩; have hd : ‖x0 + t • w - x0‖ ≤ R := mCB.mp (hR z5)
  rw [k4, nS, nA, aG ht] at hd; exact lT ((lD z8).mpr hd) (le_max_right _ _)
 have z1 : IsClosed T := isClosed_Ici.inter (hP.isClosed.preimage (cC.add (cI.smul cC)))
 have z0 : sSup T ∈ T := z1.csSup_mem z7 z2
 refine ⟨sSup T, z0.1, subset_closure z0.2, ?_⟩
 intro z6; rcases mH.mp (IsOpen.mem_nhds iO0 z6) with ⟨ε, hε, z4⟩
 let δ : ℝ := ε / (2 * ‖w‖)
 have hδ : 0 < δ := dP hε (mP two_pos z8)
 have z3 : sSup T + δ ∈ T := by
  refine ⟨by linarith [z0.1], iS0 (z4 ?_)⟩
  rw [mem_ball, dE]
  have z9 : x0 + (sSup T + δ) • w - (x0 + sSup T • w) = δ • w := by rw [add_smul]; abel
  rw [z9, nS, nA, aP hδ]; have : δ * ‖w‖ = ε / 2 := (by simp only [δ]; field_simp)
  linarith
 linarith [sU z2 z3]
private lemma q3 {n : ℕ} (hn : 2 ≤ n) {P : Set (Euc n)}
  (hP : IsCompact P) {u1 u2 : Euc n} (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (d1 d2 : ℝ) :
  Disjoint (surfaceCap P u1 d1) (surfaceCap P u2 d2) ↔
  Disjoint (solidCap P u1 d1) (solidCap P u2 d2) := by
 constructor
 · intro z0; rw [dJ] at z0 ⊢; intro x0 hx1 hx2; rcases q14 hn h1 h2 with ⟨w, z3, hwu1, hwu2⟩
   rcases q1w hP hx1.1 z3 with ⟨t, ht, z1⟩
   have hs1 : x0 + t • w ∈ surfaceCap P u1 d1 := by
    refine ⟨z1, ?_⟩
    rw [iAR, iSR]; nlinarith [hx1.2]
   have hs2 : x0 + t • w ∈ surfaceCap P u2 d2 := by
    refine ⟨z1, ?_⟩
    rw [iAR, iSR]; nlinarith [hx2.2]
   exact z0 hs1 hs2
 · intro z0; have z2 : frontier P ⊆ P := fun x hx => hP.isClosed.closure_subset hx.1
   exact dJ.mpr fun x hx1 hx2 => dJ.mp z0 ⟨z2 hx1.1, hx1.2⟩ ⟨z2 hx2.1, hx2.2⟩
private lemma qO {n : ℕ} {P : Set (Euc n)} (z1 : Convex ℝ P) {u1 u2 : Euc n} {d : ℝ} (hd : 0 < d)
  (z0 : Disjoint (solidCap P u1 d) (solidCap P u2 d)) {v1 v2 : Euc n} (hv1 : v1 ∈ P) (hv2 : v2 ∈ P)
  (hm1 : ⟪u1, v1⟫ = supportHeight P u1) (hm2 : ⟪u2, v2⟫ = supportHeight P u2) :
    let a1 : ℝ := ⟪u1, v1 - v2⟫
    let a2 : ℝ := ⟪u2, v2 - v1⟫
    d ≤ a1 ∧ d ≤ a2 ∧ d * (a1 + a2) ≤ a1 * a2 := by
 intro a1 a2
 have ha1 : d ≤ a1 := by
  by_contra z3
  have g4 : v2 ∈ solidCap P u1 d := by
   refine ⟨hv2, ?_⟩
   have : a1 = ⟪u1, v1⟫ - ⟪u1, v2⟫ := iBR u1 v1 v2; linarith
  have g6 : v2 ∈ solidCap P u2 d := ⟨hv2, by linarith⟩; exact dJ.mp z0 g4 g6
 have ha2 : d ≤ a2 := by
  by_contra z3
  have g3 : v1 ∈ solidCap P u2 d := by
   refine ⟨hv1, ?_⟩
   have : a2 = ⟪u2, v2⟫ - ⟪u2, v1⟫ := iBR u2 v2 v1; linarith
  have g5 : v1 ∈ solidCap P u1 d := ⟨hv1, by linarith⟩; exact dJ.mp z0 g5 g3
 refine ⟨ha1, ha2, ?_⟩
 have g8 : 0 < a1 := lL hd ha1; have g7 : 0 < a2 := lL hd ha2; by_contra z3
 have z5 : d / a1 + d / a2 > 1 := by
  rw [div_add_div _ _ g8.ne' g7.ne', gt_iff_lt, one_lt_div (mP g8 g7)]; linarith
 have hd1 : d / a1 ≤ 1 := (kX g8).mpr ha1
 have hd2 : 0 ≤ 1 - d / a2 := bN.mpr ((kX g7).mpr ha2)
 let t : ℝ := ((1 - d / a2) + d / a1) / 2
 have z4 : 0 ≤ t := (by positivity); have ht1 : t ≤ 1 := (by simp only [t]; linarith)
 have hta1 : t * a1 < d := by
  have : t < d / a1 := by simp only [t]; linarith
  exact (lt_div_iff₀ g8).mp this
 have hta2 : (1 - t) * a2 < d := by
  have : 1 - t < d / a2 := by simp only [t]; linarith
  exact (lt_div_iff₀ g7).mp this
 let z : Euc n := (1 - t) • v1 + t • v2
 have z2 : z ∈ P := z1 hv1 hv2 (by linarith) z4 (by linarith)
 have hz1 : z ∈ solidCap P u1 d := by
  refine ⟨z2, ?_⟩
  have z6 : ⟪u1, z⟫ = ⟪u1, v1⟫ - t * a1 := by simp only [z, a1, iAR, iSR, iBR]; ring
  linarith
 have hz2 : z ∈ solidCap P u2 d := by
  refine ⟨z2, ?_⟩
  have z6 : ⟪u2, z⟫ = ⟪u2, v2⟫ - (1 - t) * a2 := by simp only [z, a2, iAR, iSR, iBR]; ring
  linarith
 exact dJ.mp z0 hz1 hz2
private lemma q1o {a1 a2 d : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2)
  (h : d * (a1 + a2) ≤ a1 * a2) : 4 * d ≤ a1 + a2 := by
 nlinarith [sQ (a1 - a2)]
private lemma q0r {n : ℕ} {P : Set (Euc n)}
  (hB : iB P) {u1 u2 : Euc n} (h₁ : ‖u1‖ = 1) {d : ℝ} (hd : 0 < d)
  (z1 : Disjoint (solidCap P u1 d) (solidCap P u2 d)) : d < directionalWidth P u1 := by
 by_contra z9
 have z7 : directionalWidth P u1 ≤ d := lG z9; rcases hB with ⟨hP, z2, x0, hx0⟩
 rcases q8 hP ⟨x0, iS0 hx0⟩ u2 with ⟨v2, hv2, hmv2⟩
 have hx₀_gt : -supportHeight P (-u1) < ⟪u1, x0⟫ := by
  rcases mH.mp (IsOpen.mem_nhds iO0 hx0) with ⟨ε, hε, z3⟩
  have hm : x0 - (ε / 2) • u1 ∈ P := by
   apply iS0 (z3 _)
   rw [mem_ball, dE, sub_sub_cancel_left, norm_neg, nS, h₁, nA, aP (k5 hε)]; linarith
  have h2 := q0E hP u1 hm; rw [iBR, iSR, rI, h₁] at h2; linarith
 have hv₂_ge : -supportHeight P (-u1) ≤ ⟪u1, v2⟫ := q0E hP u1 hv2
 let z0 : ℝ := |⟪u2, v2 - x0⟫| + 1
 let s : ℝ := min (1 / 2) (d / (2 * z0))
 have z6 : 0 < s := lt_min (by norm_num) (dP hd (by positivity))
 have hs1 : s < 1 := lE (mI _ _) (by norm_num)
 let z : Euc n := (1 - s) • v2 + s • x0
 have z4 : z ∈ P := z2 hv2 (iS0 hx0) (by linarith) z6.le (by linarith)
 have hz1 : z ∈ solidCap P u1 d := by
  refine ⟨z4, ?_⟩
  rw [iAR, iSR, iSR]; unfold directionalWidth at z7; nlinarith
 have hz2 : z ∈ solidCap P u2 d := by
  refine ⟨z4, ?_⟩
  have heq : ⟪u2, z⟫ = supportHeight P u2 - s * ⟪u2, v2 - x0⟫ := by
   simp only [z, iAR, iSR, iBR, hmv2]; ring
  have z5 : s * z0 ≤ d / 2 := by
   have h1 : s ≤ d / (2 * z0) := mJ _ _; have z8 : 0 < z0 := (by positivity)
   calc s * z0 ≤ (d / (2 * z0)) * z0 := mR h1 z8.le
     _ = d / 2 := by field_simp
  have za : ⟪u2, v2 - x0⟫ ≤ z0 := lT (le_abs_self _) (by simp [z0]); nlinarith
 exact dJ.mp z1 hz1 hz2
private lemma qd {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
  {P : Set (Euc n)} (hB : iB P) (u : Fin k → Euc n) (d : ℝ) : iA P u d ↔
  0 < d ∧ (∀ i : Fin k, ‖u i‖ = 1) ∧
  Pairwise (fun i j : Fin k => Disjoint (solidCap P (u i) d) (solidCap P (u j) d)) := by
 constructor
 · rintro ⟨hd, hu, z0⟩
   refine ⟨hd, fun i => (hu i).1, fun i j z1 => ?_⟩
   exact (q3 hn hB.1 (hu i).1 (hu j).1 d d).mp (z0 z1)
 · rintro ⟨hd, hu, z0⟩
   refine ⟨hd, fun i => ⟨hu i, ?_⟩, fun i j z1 => ?_⟩
   · have hj : ∃ j : Fin k, j ≠ i := by
      by_cases h0 : (⟨0, by omega⟩ : Fin k) = i
      · refine ⟨⟨1, by omega⟩, fun h1 => ?_⟩
        simpa using cA Fin.val (h0.trans h1.symm)
      · exact ⟨⟨0, by omega⟩, h0⟩
     rcases hj with ⟨j, z2⟩; exact q0r hB (hu i) hd (z0 z2.symm)
   · exact (q3 hn hB.1 (hu i) (hu j) d d).mpr (z0 z1)
private lemma q0J {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
  {P : Set (Euc n)} (hB : iB P) {u : Fin k → Euc n} {d : ℝ} (z0 : iA P u d) : 2 * d ≤ diam P := by
 have z1 := (qd hn hk hB u d).mp z0
 let i0 : Fin k := ⟨0, by omega⟩
 let i1 : Fin k := ⟨1, by omega⟩
 have z3 : i0 ≠ i1 := fun h => by simpa [i0, i1] using cA Fin.val h
 have z6 : P.Nonempty := hB.2.2.mono iS0; rcases q8 hB.1 z6 (u i0) with ⟨v0, z5, z9⟩
 rcases q8 hB.1 z6 (u i1) with ⟨v1, z4, z8⟩; have z2 := qO hB.2.1 z0.1 (z1.2.2 z3) z5 z4 z9 z8
 have h4 := q1o (lL z0.1 z2.1) (lL z0.1 z2.2.1) z2.2.2
 have ha0 : ⟪u i0, v0 - v1⟫ ≤ ‖v0 - v1‖ := by
  calc ⟪u i0, v0 - v1⟫ ≤ ‖u i0‖ * ‖v0 - v1‖ := rN _ _
    _ = ‖v0 - v1‖ := by rw [z1.2.1 i0, oM]
 have ha1 : ⟪u i1, v1 - v0⟫ ≤ ‖v0 - v1‖ := by
  calc ⟪u i1, v1 - v0⟫ ≤ ‖u i1‖ * ‖v1 - v0‖ := rN _ _
    _ = ‖v0 - v1‖ := by rw [z1.2.1 i1, oM, norm_sub_rev]
 have z7 : ‖v0 - v1‖ ≤ diam P := by rw [← dE]; exact dist_le_diam_of_mem hB.1.isBounded z5 z4
 linarith
private lemma q0s {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P) {k : ℕ} (hk : 1 ≤ k) :
  BddAbove {d : ℝ | ∃ u : Fin k → Euc n, iA P u d} := by
 refine ⟨max 0 (diam P), ?_⟩
 rintro d ⟨u, _, hu, _⟩
 let h0 : Fin k := ⟨0, hk⟩
 by_cases z0 : P.Nonempty
 · rcases q8 hP z0 (u h0) with ⟨x, hx, hxu⟩; rcases q8 hP z0 (-u h0) with ⟨y, hy, z2⟩
   have hw : directionalWidth P (u h0) ≤ diam P := by
    have h1 : ⟪u h0, x - y⟫ ≤ ‖x - y‖ := by
     calc ⟪u h0, x - y⟫ ≤ ‖u h0‖ * ‖x - y‖ := rN _ _
       _ = ‖x - y‖ := by rw [(hu h0).1, oM]
    have h2 : ‖x - y‖ ≤ diam P := by rw [← dE]; exact dist_le_diam_of_mem hP.isBounded hx hy
    rw [iBR] at h1; rw [iNL] at z2; unfold directionalWidth; linarith
   exact lT (hu h0).2.le (lT hw (le_max_right _ _))
 · have z1 : P = ∅ := nE.mp z0
   have hw0 : directionalWidth P (u h0) = 0 := by simp [z1, directionalWidth, supportHeight]
   exact lT (by linarith [(hu h0).2] : d ≤ 0) (le_max_left _ _)
private lemma q05 {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P)
  (z0 : P.Nonempty) : Continuous (supportHeight P) := by
 rcases hP.isBounded.subset_closedBall 0 with ⟨R, hR⟩
 have hR0 : 0 ≤ R := by rcases z0 with ⟨x, hx⟩; exact lT (nG _) (by simpa using mCB.mp (hR hx))
 refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε / (R + 1), dP hε (by linarith), ?_⟩
 intro v hvu; rw [Real.dist_eq, abs_lt]
 have z1 : ∀ a b : Euc n, supportHeight P a ≤ supportHeight P b + ‖a - b‖ * R := fun a b =>
  (qa hP z0 a _).mpr fun x hx => by
   have h1 : ⟪a, x⟫ = ⟪b, x⟫ + ⟪a - b, x⟫ := by rw [iBL]; ring
   have h2 : ⟪a - b, x⟫ ≤ ‖a - b‖ * R := by
    calc ⟪a - b, x⟫ ≤ ‖a - b‖ * ‖x‖ := rN _ _
      _ ≤ ‖a - b‖ * R := mL
          (by simpa using mCB.mp (hR hx)) (nG _)
   linarith [q4 hP b hx]
 have z3 : ‖v - u‖ < ε / (R + 1) := by rwa [← dE]
 have z2 : ‖v - u‖ * R < ε := by
  have h1 : ‖v - u‖ * (R + 1) < ε := (lt_div_iff₀ (by linarith)).mp z3; nlinarith [nG (v - u)]
 have hmul' : ‖u - v‖ * R < ε := by rwa [norm_sub_rev]
 exact ⟨by linarith [z1 u v], by linarith [z1 v u]⟩
private lemma q0t {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P)
  {k : ℕ} (hk : 1 ≤ k) : 0 ≤ jammingDepth P k := by
 unfold jammingDepth
 by_cases z1 : {d : ℝ | ∃ u : Fin k → Euc n, iA P u d}.Nonempty
 · rcases z1 with ⟨d, u, z0⟩; exact lT z0.1.le (sU (q0s hP hk) ⟨u, z0⟩)
 · rw [nE.mp z1, kF]
private lemma qe {n k : ℕ} (hk : 1 ≤ k) {P : Set (Euc n)} (hP : IsCompact P)
  {u : Fin k → Euc n} {d : ℝ} (hadm : iA P u d) : d ≤ jammingDepth P k := sU (q0s hP hk) ⟨u, hadm⟩
private lemma qm {n k : ℕ} {P : Set (Euc n)} {B : ℝ} (hB : 0 ≤ B)
  (h : ∀ (u : Fin k → Euc n) (d : ℝ), iA P u d → d ≤ B) : jammingDepth P k ≤ B := by
 unfold jammingDepth
 by_cases z0 : {d : ℝ | ∃ u : Fin k → Euc n, iA P u d}.Nonempty
 · exact uL z0 (by rintro d ⟨u, hu⟩; exact h u d hu)
 · rw [nE.mp z0, kF]; exact hB
private lemma q0F {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
  {P : Set (Euc n)} (hB : iB P) (z4 : 0 < jammingDepth P k) : ∃ u : Fin k → Euc n,
    IsOptimalHoleConfig P u := by
 let D : ℝ := jammingDepth P k
 let S : Set ℝ := {d : ℝ | ∃ u : Fin k → Euc n, iA P u d}
 have z5 : ∀ m : ℕ, ∃ u : Fin k → Euc n, iA P u (D - D / ((m : ℝ) + 2)) := by
  intro m; have zj : D - D / ((m : ℝ) + 2) < D := sub_lt_self D (dP z4 (by positivity))
  have z3 : 0 < D - D / ((m : ℝ) + 2) := by
   have h1 : D / ((m : ℝ) + 2) ≤ D / 2 :=
    div_le_div_of_nonneg_left z4.le two_pos (by linarith [nW (α := ℝ) m])
   linarith
  have zg : S.Nonempty := by
   by_contra z9
   have : D = 0 := (by simp only [D, jammingDepth, S, nE.mp z9, kF]); linarith
  rcases exists_lt_of_lt_csSup zg zj with ⟨d, ⟨u, hu⟩, hmd⟩; have z1 := (qd hn hk hB u d).mp hu
  refine ⟨u, (qd hn hk hB u _).mpr ⟨z3, z1.2.1, fun i j z8 => ?_⟩⟩
  exact dJ.mpr fun x hx1 hx2 => dJ.mp (z1.2.2 z8)
    ⟨hx1.1, by linarith [hx1.2]⟩ ⟨hx2.1, by linarith [hx2.2]⟩
 choose useq huseq using z5
 let K : Set (Fin k → Euc n) := Set.univ.pi fun _ => sphere (0 : Euc n) 1
 have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_sphere 0 1
 have z7 : ∀ m : ℕ, useq m ∈ K := fun m i _ => by simpa [mem_sphere] using ((huseq m).2.1 i).1
 rcases hK.tendsto_subseq z7 with ⟨u, zf, φ, hφmono, hφtend⟩
 have z2 : ∀ i : Fin k, ‖u i‖ = 1 := fun i => by simpa [mem_sphere] using zf i (Set.mem_univ i)
 refine ⟨u, (qd hn hk hB u D).mpr ⟨z4, z2, fun i j z8 => ?_⟩⟩
 refine dJ.mpr fun x zb za => ?_
 have z0 : Continuous (supportHeight P) := q05 hB.1 (hB.2.2.mono iS0)
 have zd : Tendsto (fun m => useq (φ m) i) atTop (nhds (u i)) :=
  (kQ i).continuousAt.tendsto.comp hφtend
 have zc : Tendsto (fun m => useq (φ m) j) atTop (nhds (u j)) :=
  (kQ j).continuousAt.tendsto.comp hφtend
 have ze : Tendsto (fun m : ℕ => D - D / (((φ m : ℕ) : ℝ) + 2)) atTop (nhds D) := by
  have z6 : Tendsto (fun m : ℕ => (((φ m : ℕ) : ℝ) + 2)) atTop atTop :=
   Filter.tendsto_atTop.mpr fun B =>
    Filter.eventually_atTop.mpr ⟨Nat.ceil B, fun m hm => by
     have h1 : B ≤ (m : ℝ) := lT (Nat.le_ceil B) (Nat.cast_le.mpr hm)
     have h2 : (m : ℝ) ≤ ((φ m : ℕ) : ℝ) := Nat.cast_le.mpr (hφmono.id_le m)
     linarith⟩
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop z6)
 have zl : Tendsto (fun m => ⟪useq (φ m) i, x⟫ - (supportHeight P (useq (φ m) i) -
   (D - D / (((φ m : ℕ) : ℝ) + 2))))
  atTop (nhds (⟪u i, x⟫ - (supportHeight P (u i) - D))) :=
  (zd.inner tendsto_const_nhds).sub ((z0.continuousAt.tendsto.comp zd).sub ze)
 have zk : Tendsto (fun m => ⟪useq (φ m) j, x⟫ - (supportHeight P (useq (φ m) j) -
   (D - D / (((φ m : ℕ) : ℝ) + 2))))
  atTop (nhds (⟪u j, x⟫ - (supportHeight P (u j) - D))) :=
  (zc.inner tendsto_const_nhds).sub ((z0.continuousAt.tendsto.comp zc).sub ze)
 rcases (((tendsto_order.mp zl).1 0 (bP.mpr zb.2)).and
  ((tendsto_order.mp zk).1 0 (bP.mpr za.2))).exists with ⟨m, zi, zh⟩
 have z1 := (qd hn hk hB (useq (φ m)) _).mp (huseq (φ m))
 exact dJ.mp (z1.2.2 z8) ⟨zb.1, bP.mp zi⟩ ⟨za.1, bP.mp zh⟩
private lemma qR {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P)
  {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (z2 : k₁ ≤ k₂) : jammingDepth P k₂ ≤ jammingDepth P k₁ := by
 refine qm (q0t hP hk1) fun u d hu => ?_
 let z1 : Fin k₁ → Fin k₂ := fun i => ⟨i.1, lL i.2 z2⟩
 have z0 : fI z1 := fun i j h => Fin.ext (by simpa [z1] using h)
 exact qe hk1 hP ⟨hu.1, fun i => hu.2.1 (z1 i), fun _ _ z3 => hu.2.2 (z0.ne z3)⟩
private lemma q0c {n : ℕ} (hn : 2 ≤ n) {P : Set (Euc n)}
  (hB : iB P) : jammingDepth P 2 = diam P / 2 := by
 apply lA
 · refine qm (dN Metric.diam_nonneg two_pos.le) fun u d hu => ?_
   linarith [q0J hn kP hB hu]
 · have z6 : P.Nonempty := hB.2.2.mono iS0
   let zb : Euc n × Euc n → ℝ := fun p => dist p.1 p.2
   rcases (hB.1.prod hB.1).exists_isMaxOn (z6.prod z6)
    (continuous_fst.dist continuous_snd).continuousOn with ⟨⟨x, y⟩, ⟨hx, hy⟩, z4⟩
   have g3 : ∀ p ∈ P ×ˢ P, zb p ≤ zb (x, y) := mX.mp z4
   have za : dist x y = diam P := lA (dist_le_diam_of_mem hB.1.isBounded hx hy)
     (Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb => g3 (a, b) ⟨ha, hb⟩)
   have z0 : 0 < diam P := by
    rcases hB.2.2 with ⟨x0, hx0⟩; rcases mH.mp (IsOpen.mem_nhds iO0 hx0) with ⟨ε, hε, z3⟩
    let e0 : Euc n := eS ⟨0, by omega⟩ (1 : ℝ)
    have z8 : ‖e0‖ = 1 := by simp [e0]
    have hz : x0 + (ε / 2) • e0 ∈ P := iS0 (z3 (by
     rw [mem_ball, dE, k4, nS, z8, nA, aP (k5 hε)]; linarith))
    have hd : ε / 2 ≤ diam P := by
     calc ε / 2 = dist (x0 + (ε / 2) • e0) x0 := by
           rw [dE, k4, nS, z8, mO, nA, aP (k5 hε)]
       _ ≤ diam P := dist_le_diam_of_mem hB.1.isBounded hz (iS0 hx0)
    linarith
   have z1 : ‖x - y‖ = diam P := by rwa [← dE]
   let u0 : Euc n := (1 / diam P) • (x - y)
   have hu0 : ‖u0‖ = 1 := by rw [nS, z1, nA, aP (oD.mpr z0)]; field_simp
   let u : Fin 2 → Euc n := ![u0, -u0]
   refine qe (by omega) hB.1
     ((qd hn kP hB u (diam P / 2)).mpr ?_)
   refine ⟨k5 z0, fun i => by fin_cases i <;> simp [u, hu0], ?_⟩
   have ze : ⟪u0, x⟫ ≤ supportHeight P u0 := q4 hB.1 u0 hx
   have z5 : ⟪-u0, y⟫ ≤ supportHeight P (-u0) := q4 hB.1 (-u0) hy
   have z9 : ⟪u0, x⟫ - ⟪u0, y⟫ = diam P := by rw [← iBR, iSL, rI, z1]; simp; field_simp
   have z2 : Disjoint (solidCap P u0 (diam P / 2)) (solidCap P (-u0) (diam P / 2)) :=
    dJ.mpr fun z zd zc => by have h1 := zd.2; have h2 := zc.2; rw [iNL] at h2 z5; linarith
   intro i j z7
   fin_cases i <;> fin_cases j
   · exact (z7 rfl).elim
   · exact z2
   · exact z2.symm
   · exact (z7 rfl).elim
/-- **Theorem 1**: Surface/solid cap equivalence, attainment, and `d(P, 2) = diam(P) / 2`. -/
theorem surfaceCap_disjoint_iff_and_attainment {n : ℕ} (hn : 2 ≤ n) {P : Set (Euc n)}
    (hB : IsConvexBody P) :
    (∀ (u₁ u₂ : Euc n) (d₁ d₂ : ℝ), ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      (Disjoint (surfaceCap P u₁ d₁) (surfaceCap P u₂ d₂) ↔
        Disjoint (solidCap P u₁ d₁) (solidCap P u₂ d₂))) ∧
    (∀ (k : ℕ) (u : Fin k → Euc n) (d : ℝ), 2 ≤ k →
      (IsAdmissibleHoleConfig P u d ↔
        0 < d ∧ (∀ i : Fin k, ‖u i‖ = 1) ∧
          Pairwise (fun i j : Fin k => Disjoint (solidCap P (u i) d) (solidCap P (u j) d)))) ∧
    (∀ k : ℕ, 2 ≤ k → 0 < jammingDepth P k → ∃ u : Fin k → Euc n, IsOptimalHoleConfig P u) ∧
    (∀ k : ℕ, 1 ≤ k → jammingDepth P (k + 1) ≤ jammingDepth P k) ∧
    jammingDepth P 2 = Metric.diam P / 2 :=
  ⟨fun _ _ d₁ d₂ h₁ h₂ => q3 hn hB.1 h₁ h₂ d₁ d₂,
   fun _ u d hk => qd hn hk hB u d,
   fun _ hk hpos => q0F hn hk hB hpos,
   fun _ hk => qR hB.1 hk (Nat.le_succ _),
   q0c hn hB⟩
private alias tA1 := surfaceCap_disjoint_iff_and_attainment
private lemma qf {n : ℕ} {V : Finset (Euc n)} (x : Euc n) : x ∈ cH (V : Set (Euc n)) ↔
  ∃ w : Euc n → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ (∑ v ∈ V, w v) = 1 ∧ (∑ v ∈ V, w v • v) = x := by
 rw [Finset.convexHull_eq]
 exact ⟨fun ⟨w, z2, z0, z1⟩ => ⟨w, z2, z0, by simpa [Finset.centerMass, z0] using z1⟩,
  fun ⟨w, z2, z0, z1⟩ => ⟨w, z2, z0, by simpa [Finset.centerMass, z0] using z1⟩⟩
private lemma qw {n : ℕ} (V : Finset (Euc n)) : IsCompact (cH (V : Set (Euc n))) := by
 let S : Set ({v // v ∈ V} → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ (∑ i : {v // v ∈ V}, w i) = 1}
 have z1 : S ⊆ Set.univ.pi fun _ => sIC (0 : ℝ) 1 := fun w hw i _ =>
  ⟨hw.1 i, by rw [← hw.2]; exact k3 (fun j _ => hw.1 j) (mU i)⟩
 have z5 : S = (⋂ i : {v // v ∈ V}, {w | 0 ≤ w i}) ∩
  {w | (∑ i : {v // v ∈ V}, w i) = 1} := by ext w; simp [S]
 have z6 : IsClosed S := z5 ▸ (isClosed_iInter fun i => isClosed_le cC (kQ i)).inter
   (isClosed_eq (continuous_finsetSum _ fun i _ => kQ i) cC)
 have z0 : IsCompact S := (isCompact_univ_pi fun _ => iI).of_isClosed_subset z6 z1
 let φ : ({v // v ∈ V} → ℝ) → Euc n := fun w => ∑ i : {v // v ∈ V}, w i • i.1
 have hφ : Continuous φ := continuous_finsetSum _ fun i _ => (kQ i).smul cC
 have z4 : φ '' S = cH (V : Set (Euc n)) := by
  ext x; rw [qf]
  constructor
  · rintro ⟨w, ⟨z3, z2⟩, rfl⟩
    refine ⟨fun v => if h : v ∈ V then w ⟨v, h⟩ else 0, fun v hv => by simp [hv, z3], ?_, ?_⟩
    · rw [← Finset.sum_attach V]; exact (sG rfl fun i _ => dif_pos i.2).trans z2
    · rw [← Finset.sum_attach V]; exact sG rfl fun i _ => by simp [i.2]
  · rintro ⟨w, z3, z2, rfl⟩
    refine ⟨fun i => w i.1, ⟨fun i => z3 i.1 i.2, ?_⟩, ?_⟩
    · simpa using (Finset.sum_attach V w).trans z2
    · simpa [φ] using Finset.sum_attach V (fun v => w v • v)
 rw [← z4]; exact z0.image hφ
private lemma q1 {n : ℕ} {P : Set (Euc n)} (hP : iP P) : iB P := by
 rcases hP with ⟨⟨V, rfl⟩, z0⟩; exact ⟨qw V, cCH _, z0⟩
private lemma q0G {n : ℕ} {V : Finset (Euc n)} (z4 : V.Nonempty) (u : Euc n) :
  ∃ v ∈ V, ⟪u, v⟫ = supportHeight (cH (V : Set (Euc n))) u := by
 obtain ⟨v, hv, z1⟩ := V.exists_max_image (fun x : Euc n => ⟪u, x⟫) z4
 have z0 : IsCompact (cH (V : Set (Euc n))) := qw V
 refine ⟨v, hv, lA (q4 z0 u (sCH _ hv)) ?_⟩
 refine (qa z0 ⟨v, sCH _ hv⟩ u _).mpr fun x hx => ?_
 rcases (qf x).mp hx with ⟨w, z3, z2, rfl⟩; rw [iW]
 calc ∑ y ∈ V, ⟪u, w y • y⟫ = ∑ y ∈ V, w y * ⟪u, y⟫ :=
       sG rfl fun y _ => by rw [iSR]
   _ ≤ ∑ y ∈ V, w y * ⟪u, v⟫ :=
       sL fun y hy => mL (z1 y hy) (z3 y hy)
   _ = ⟪u, v⟫ := by rw [← sum_mul, z2, oM]
private lemma q0A {n : ℕ} {V : Finset (Euc n)} {v0 : Euc n} (z5 : iE (cH (V : Set (Euc n))) v0) :
  v0 ∉ cH ((V.erase v0 : Finset (Euc n)) : Set (Euc n)) := by
 intro z8; rcases (qf v0).mp z8 with ⟨w, z1, ze, z2⟩
 have zf : ∃ v1 ∈ V.erase v0, 0 < w v1 := by
  by_contra zb
  have h0 : ∑ v ∈ V.erase v0, w v = 0 := sum_eq_zero fun v hv =>
   lA (lG fun hp => zb ⟨v, hv, hp⟩) (z1 v hv)
  linarith
 rcases zf with ⟨v1, hv1, hwv1⟩; have g4 : v1 ≠ v0 := (eE.mp hv1).1
 have g3 : v1 ∈ cH (V : Set (Euc n)) := sCH _ (kR hv1)
 have z9 : w v1 ≤ 1 := by rw [← ze]; exact k3 (fun v hv => z1 v hv) hv1
 rcases lt_or_eq_of_le z9 with z4 | za
 · let t : ℝ := w v1
   let S : Finset (Euc n) := (V.erase v0).erase v1
   have z7 : ∑ v ∈ S, w v = 1 - t := by have := aE (V.erase v0) w hv1; linarith
   have zc : 0 < 1 - t := bP.mpr z4
   let y : Euc n := ∑ v ∈ S, (w v / (1 - t)) • v
   have z0 : y ∈ cH (V : Set (Euc n)) := by
    have zd : y ∈ cH (S : Set (Euc n)) := (qf y).mpr ⟨fun v => w v / (1 - t),
      fun v hv => dN (z1 v (kR hv)) zc.le,
      by rw [← fD, z7, div_self zc.ne'], rfl⟩
    exact convexHull_mono (fun v hv => kR (kR hv)) zd
   have z6 : (1 - t) • y + t • v1 = v0 := by
    have h1 : (1 - t) • y = ∑ v ∈ S, w v • v := by
     simp only [y, smul_sum]; exact sG rfl fun v _ => by rw [smul_smul, mul_div_cancel₀ _ zc.ne']
    rw [h1, add_comm]; simpa [S, t] using (aE (V.erase v0) (fun v => w v • v) hv1).trans z2
   exact g4 (z5.2 y z0 v1 g3 t hwv1 z4 z6).2
 · have z3 : ∀ v ∈ (V.erase v0).erase v1, w v = 0 := fun v hv => by
    have zg := aE (V.erase v0) w hv1
    have h0 : ∑ u ∈ (V.erase v0).erase v1, w u = 0 := by linarith
    exact lA (lT (k3 (fun u hu => z1 u (kR hu)) hv) h0.le)
     (z1 v (kR hv))
   have g5 : w v1 • v1 + ∑ v ∈ (V.erase v0).erase v1, w v • v = v0 :=
    (aE (V.erase v0) (fun v => w v • v) hv1).trans z2
   rw [sum_eq_zero fun v hv => by simp [z3 v hv], za, one_smul, a0] at g5
   exact g4 g5
private lemma q0L {n : ℕ} {V : Finset (Euc n)} {v0 : Euc n} (hv0 : v0 ∈ V) (za : 2 ≤ V.card)
  (z2 : iE (cH (V : Set (Euc n))) v0) : ∃ (u : Euc n) (δ : ℝ), ‖u‖ = 1 ∧ 0 < δ ∧
  ∀ v ∈ V, v ≠ v0 → ⟪u, v⟫ ≤ ⟪u, v0⟫ - δ := by
 let W : Finset (Euc n) := V.erase v0
 have z7 : W.Nonempty := card_pos.mp (by rw [cE hv0]; omega)
 let Q : Set (Euc n) := cH (W : Set (Euc n))
 have z1 : IsCompact Q := qw W; have z0 : Convex ℝ Q := cCH _
 have z8 : Q.Nonempty := by rcases z7 with ⟨y, hy⟩; exact ⟨y, sCH _ hy⟩
 rcases z1.exists_isMinOn z8 (show ContinuousOn (fun y : Euc n => dist v0 y) Q from
   (cC.dist cI).continuousOn) with ⟨q₀, hq0, z5⟩
 have ze : v0 ≠ q₀ := fun h => q0A z2 (by simpa [Q, W, h] using hq0)
 let δ : ℝ := ‖v0 - q₀‖
 have hδ : 0 < δ := nP.mpr (sub_ne_zero.mpr ze)
 let u : Euc n := (1 / δ) • (v0 - q₀)
 have hu : ‖u‖ = 1 := by rw [nS, nA, aP (oD.mpr hδ)]; simp [δ, hδ.ne']
 refine ⟨u, δ, hu, hδ, fun v hv hvv0 => ?_⟩
 have zc : v ∈ Q := sCH _ (eE.mpr ⟨hvv0, hv⟩)
 have z6 : ⟪v0 - q₀, v - q₀⟫ ≤ 0 := by
  by_contra z4
  have hp : 0 < ⟪v0 - q₀, v - q₀⟫ := lO z4
  let M : ℝ := ‖v - q₀‖ ^ 2 + 1
  let t : ℝ := min (1 / 2) (⟪v0 - q₀, v - q₀⟫ / M)
  have z9 : 0 < t := lt_min (by norm_num) (dP hp (by positivity))
  have ht1 : t < 1 := lE (mI _ _) (by norm_num)
  let q : Euc n := (1 - t) • q₀ + t • v
  have zf : ‖v0 - q₀‖ ≤ ‖v0 - q‖ := by
   simpa [dE] using isMinOn_iff.mp z5 _ (z0 hq0 zc (by linarith) z9.le (by linarith))
  have hsq : ‖v0 - q₀‖ ^ 2 ≤ ‖v0 - q‖ ^ 2 := sX0 (by linarith [nG (v0 - q₀)]) zf
  have z3 : v0 - q = (v0 - q₀) - t • (v - q₀) := by simp only [q]; module
  have zg : ‖v0 - q‖ ^ 2 = ‖v0 - q₀‖ ^ 2 - 2 * t * ⟪v0 - q₀, v - q₀⟫ + t ^ 2 * ‖v - q₀‖ ^ 2 := by
   rw [z3, nSR, nS, iSR, nA, aP z9]; ring
  have zd : t * M ≤ ⟪v0 - q₀, v - q₀⟫ := by
   have zb : 0 < M := by positivity
   calc t * M ≤ (⟪v0 - q₀, v - q₀⟫ / M) * M :=
         mR (mJ _ _) zb.le
     _ = ⟪v0 - q₀, v - q₀⟫ := mD _ zb.ne'
  have : t * ‖v - q₀‖ ^ 2 < t * M := by simp only [M]; nlinarith
  nlinarith
 have h1 : δ ^ 2 ≤ ⟪v0 - q₀, v0 - v⟫ := by
  have : v0 - v = (v0 - q₀) - (v - q₀) := (by abel); rw [this, iBR, rI]; linarith
 have h2 : ⟪u, v0⟫ - ⟪u, v⟫ = (1 / δ) * ⟪v0 - q₀, v0 - v⟫ := by rw [← iBR, iSL]; simp
 have h3 : δ ≤ (1 / δ) * ⟪v0 - q₀, v0 - v⟫ := by rw [one_div, le_inv_mul_iff₀ hδ]; nlinarith
 linarith
private lemma qV {n : ℕ} (hn : 2 ≤ n) {V : Finset (Euc n)}
  (z0 : (interior (cH (V : Set (Euc n)))).Nonempty) {k : ℕ} (hk : V.card < k) :
  jammingDepth (cH (V : Set (Euc n))) k = 0 := by
 let P : Set (Euc n) := cH (V : Set (Euc n))
 have hB : iB P := q1 ⟨⟨V, rfl⟩, z0⟩
 have z4 : V.Nonempty := by
  by_contra z7
  rw [Finset.not_nonempty_iff_eq_empty.mp z7] at z0; simp at z0
 have zc : 2 ≤ k := by have := z4.card_pos; omega
 apply lA _ (q0t hB.1 (by omega))
 refine qm kP fun u d z1 => ?_
 exfalso
 have z5 := (qd hn zc hB u d).mp z1
 have z2 : ∀ i : Fin k, ∃ v : {x // x ∈ V}, ⟪u i, v.1⟫ = supportHeight P (u i) := fun i => by
  rcases q0G z4 (u i) with ⟨v, hv, zb⟩; exact ⟨⟨v, hv⟩, zb⟩
 choose f hf using z2
 have z6 : fI f := fun i j zd => by
  by_contra za
  have z9 : (f i).1 ∈ solidCap P (u i) d := ⟨sCH _ (f i).2, by linarith [hf i, z1.1]⟩
  have z8 : (f i).1 ∈ solidCap P (u j) d := ⟨sCH _ (f i).2, by rw [zd]; linarith [hf j, z1.1]⟩
  exact dJ.mp (z5.2.2 za) z9 z8
 have z3 := Fintype.card_le_of_injective f z6; simp only [fF, Fintype.card_coe] at z3; omega
private lemma q0D {n : ℕ} (hn : 2 ≤ n) {V : Finset (Euc n)}
  (z3 : (interior (cH (V : Set (Euc n)))).Nonempty) (z5 : ∀ v ∈ V, iE (cH (V : Set (Euc n))) v)
  {k : ℕ} (zu : 1 ≤ k) (zh : k ≤ V.card) : 0 < jammingDepth (cH (V : Set (Euc n))) k := by
 let P : Set (Euc n) := cH (V : Set (Euc n))
 have hB : iB P := q1 ⟨⟨V, rfl⟩, z3⟩
 have zv : 2 ≤ V.card := by
  by_contra hlt
  have ze : ∀ a ∈ V, ∀ b ∈ V, a = b := fun a ha b hb =>
   Finset.card_le_one_iff.mp (show V.card ≤ 1 by omega) ha hb
  rcases z3 with ⟨x0, hx0⟩; rcases mH.mp (IsOpen.mem_nhds iO0 hx0) with ⟨ε, hε, z8⟩
  let e0 : Euc n := eS ⟨0, by omega⟩ (1 : ℝ)
  have z6 : ‖e0‖ = 1 := (by simp [e0]); have zn : x0 ∈ P := iS0 hx0
  have zq : x0 + (ε / 2) • e0 ∈ P := iS0 (z8 (by
   rw [mem_ball, dE, k4, nS, z6, nA, aP (k5 hε)]; linarith))
  rcases (qf x0).mp zn with ⟨w1, zb, zr, _⟩
  have zj : ∃ v0 ∈ V, 0 < w1 v0 := by
   by_contra h
   have : ∑ v ∈ V, w1 v = 0 := sum_eq_zero fun v hv =>
    lA (lG fun p => h ⟨v, hv, p⟩) (zb v hv)
   linarith
  rcases zj with ⟨v0, hv0, _⟩
  have zk : V = {v0} := Finset.ext fun v => ⟨fun hv => eS0.mpr (ze v hv v0 hv0),
    fun hv => (eS0.mp hv) ▸ hv0⟩
  have z9 : P = {v0} := (by simp [P, zk]); have h1 : x0 = v0 := (by simpa [z9] using zn)
  have h2 : x0 + (ε / 2) • e0 = v0 := by simpa [z9] using zq
  have h3 : (ε / 2) • e0 = 0 := by have := cA (· - v0) h2; simpa [h1] using this
  have : ‖(ε / 2) • e0‖ = 0 := (by simp [h3]); rw [nS, z6, mO, nA, aP (k5 hε)] at this
  linarith
 by_cases z0 : k = 1
 · subst z0
   let e0 : Euc n := eS ⟨0, by omega⟩ (1 : ℝ)
   have z6 : ‖e0‖ = 1 := (by simp [e0]); have hw : 0 < directionalWidth P e0 := qE hB z6
   refine lL (k5 hw) (qe (u := fun _ : Fin 1 => e0) kP hB.1 ?_)
   exact ⟨k5 hw, fun _ => ⟨z6, half_lt_self hw⟩,
    fun i j zi => (zi (Subsingleton.elim i j)).elim⟩
 · have zt : 2 ≤ k := by omega
   have zf : ∀ v : {x // x ∈ V}, ∃ (u : Euc n) (δ : ℝ),
    ‖u‖ = 1 ∧ 0 < δ ∧ ∀ y ∈ V, y ≠ v.1 → ⟪u, y⟫ ≤ ⟪u, v.1⟫ - δ :=
    fun v => q0L v.2 zv (z5 v.1 v.2)
   choose uV δV huV hδV hgapV using zf
   let eV : Fin V.card ≃ {x // x ∈ V} := (k8 (by simp)).symm
   let f : Fin k → {x // x ∈ V} := fun i => eV ⟨i.1, lL i.2 zh⟩
   have z4 : fI f := fun i j h => Fin.ext (by simpa using cA Fin.val (eV.injective h))
   obtain ⟨i_min, _, zg⟩ := univ.exists_min_image (fun i : Fin k => δV (f i)) ⟨⟨0, by omega⟩, mU _⟩
   let d : ℝ := δV (f i_min) / 3
   have hd : 0 < d := dP (hδV (f i_min)) (by norm_num)
   let u : Fin k → Euc n := fun i => uV (f i)
   have zd : ∀ i : Fin k, supportHeight P (u i) = ⟪u i, (f i).1⟫ := fun i => by
    apply lA _ (q4 hB.1 (u i) (sCH _ (f i).2))
    refine (qa hB.1 ⟨(f i).1, sCH _ (f i).2⟩ (u i) _).mpr ?_
    intro x hx; rcases (qf x).mp hx with ⟨w, za, zc, rfl⟩; rw [iW]
    calc ∑ y ∈ V, ⟪u i, w y • y⟫ = ∑ y ∈ V, w y * ⟪u i, y⟫ :=
          sG rfl fun y _ => by rw [iSR]
      _ ≤ ∑ y ∈ V, w y * ⟪u i, (f i).1⟫ := sL fun y hy => by
          by_cases zl : y = (f i).1
          · subst zl; exact kP
          · exact mL (by linarith [hgapV (f i) y hy zl, hδV (f i)]) (za y hy)
      _ = ⟪u i, (f i).1⟫ := by rw [← sum_mul, zc, oM]
   refine lL hd (qe zu hB.1 ((qd hn zt hB u d).mpr ⟨hd, fun i => huV (f i), fun i j zi => ?_⟩))
   refine dJ.mpr fun x zm zp => ?_
   rcases (qf x).mp zm.1 with ⟨w, za, zc, rfl⟩
   have z7 : ∀ a : Fin k,
    supportHeight P (u a) - d < ⟪u a, ∑ y ∈ V, w y • y⟫ → 1 / 2 < w (f a).1 := by
    intro a ha; rw [zd a, iW] at ha
    have h1 : ∑ y ∈ V, ⟪u a, w y • y⟫ =
     w (f a).1 * ⟪u a, (f a).1⟫ + ∑ y ∈ V.erase (f a).1, w y * ⟪u a, y⟫ := by
     rw [← aE V (fun y => ⟪u a, w y • y⟫) (f a).2, iSR]
     congr 1; exact sG rfl fun y _ => by rw [iSR]
    have h2 : ∑ y ∈ V.erase (f a).1, w y * ⟪u a, y⟫ ≤
     ∑ y ∈ V.erase (f a).1, w y * (⟪u a, (f a).1⟫ - δV (f a)) :=
     sL fun y hy => mL (hgapV (f a) y (kR hy) (eE.mp hy).1)
      (za y (kR hy))
    have h3 : ∑ y ∈ V.erase (f a).1, w y = 1 - w (f a).1 := by have := aE V w (f a).2; linarith
    rw [← sum_mul, h3] at h2; have zo : d ≤ δV (f a) / 3 := dR (zg a (mU a)) (by norm_num)
    nlinarith [hδV (f a)]
   have hwi := z7 i zm.2; have hwj := z7 j zp.2
   have z2 : (f i).1 ≠ (f j).1 := fun h => zi (z4 (Subtype.ext h))
   have z1 : ({(f i).1, (f j).1} : Finset (Euc n)) ⊆ V := fun y hy => by
    rcases kT.mp hy with rfl | hy'
    · exact (f i).2
    · exact (eS0.mp hy') ▸ (f j).2
   have hle : w (f i).1 + w (f j).1 ≤ 1 := by rw [← sK z2, ← zc]; exact sO z1 fun y hy _ => za y hy
   linarith
private lemma q07 {n : ℕ} {P : Set (Euc n)} (z0 : P ⊆ cB 0 1) {v : Euc n} (hv : ‖v‖ = 1)
  (z2 : v ∈ P) (z3 : -v ∈ P) : iM P := by
 refine ⟨⟨0, z0⟩, fun c r z1 => ?_⟩
 have h1 : ‖v - c‖ ≤ r := mCB.mp (z1 z2); have h2 : ‖-v - c‖ ≤ r := mCB.mp (z1 z3)
 have h3 : (2 : ℝ) = ‖(v - c) - (-v - c)‖ := by
  have : (v - c) - (-v - c) = (2 : ℝ) • v := (by module); rw [this, nS, hv, nA]; norm_num
 linarith [norm_sub_le (v - c) (-v - c)]
private lemma qg {n : ℕ} (hn : 1 ≤ n) : iY (cB (0 : Euc n) 1) := by
 refine ⟨⟨iD 0 1, cK 0 1,
  ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (by simp)⟩⟩, ?_⟩
 let e0 : Euc n := eS ⟨0, hn⟩ (1 : ℝ)
 have z0 : ‖e0‖ = 1 := (by simp [e0]); exact q07 Set.Subset.rfl z0 (by simp [z0]) (by simp [z0])
private lemma qp {n : ℕ} {u : Euc n} (hu : ‖u‖ = 1) : supportHeight (cB (0 : Euc n) 1) u = 1 := by
 have z0 : IsCompact (cB (0 : Euc n) 1) := iD 0 1; apply lA
 · refine (qa z0 ⟨0, by simp⟩ u 1).mpr fun x hx => ?_
   calc ⟪u, x⟫ ≤ ‖u‖ * ‖x‖ := rN u x
     _ ≤ 1 := by rw [hu, oM]; simpa using mCB.mp hx
 · have := q4 z0 u (show u ∈ cB 0 1 by simp [hu]); rwa [rI, hu, oP] at this
private lemma qP {n : ℕ} {u v : Euc n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {d : ℝ} (hd1 : d ≤ 1) :
  Disjoint (solidCap (cB (0 : Euc n) 1) u d) (solidCap (cB (0 : Euc n) 1) v d) ↔
  d ≤ 1 - sqrt ((1 + ⟪u, v⟫) / 2) := by
 have hcs : -1 ≤ ⟪u, v⟫ := by have := rN (-u) v; rw [iNL, norm_neg, hu, hv, oM] at this; linarith
 have z7 : 0 ≤ (1 + ⟪u, v⟫) / 2 := by linarith
 have z0 : ‖u + v‖ = 2 * sqrt ((1 + ⟪u, v⟫) / 2) := by
  have hsq : ‖u + v‖ ^ 2 = (2 * sqrt ((1 + ⟪u, v⟫) / 2)) ^ 2 := by
   rw [nAR, hu, hv, wP, sS z7]; ring
  nlinarith [nG (u + v), Real.sqrt_nonneg ((1 + ⟪u, v⟫) / 2)]
 constructor
 · intro z3; by_contra hlt
   have z1 : 0 < sqrt ((1 + ⟪u, v⟫) / 2) := (by linarith); have z2 : 0 < ‖u + v‖ := (by linarith)
   let x : Euc n := (1 / ‖u + v‖) • (u + v)
   have z6 : x ∈ cB (0 : Euc n) 1 := by
    simp only [mCB, dZ, x, nS, nA, aP (oD.mpr z2)]; rw [oC z2.ne']
   have z4 : 1 + ⟪u, v⟫ = 2 * sqrt ((1 + ⟪u, v⟫) / 2) ^ 2 := by rw [sS z7]; ring
   set s := sqrt ((1 + ⟪u, v⟫) / 2)
   have z9 : ⟪u, x⟫ = s := by
    rw [show x = (1 / ‖u + v‖) • (u + v) from rfl, iSR, iAR, rI, hu, oP, z0, z4]
    have z5 : 2 * s ≠ 0 := mul_ne_zero two_ne_zero z1.ne'; field_simp [z5]
   have z8 : ⟪v, x⟫ = s := by
    rw [show x = (1 / ‖u + v‖) • (u + v) from rfl, iSR, iAR, rI, hv, oP, rC, add_comm ⟪u, v⟫ 1,
     z0, z4]
    have z5 : 2 * s ≠ 0 := mul_ne_zero two_ne_zero z1.ne'; field_simp [z5]
   exact dJ.mp z3 ⟨z6, by rw [qp hu, z9]; linarith⟩
    ⟨z6, by rw [qp hv, z8]; linarith⟩
 · intro hle
   refine dJ.mpr fun x hx1 hx2 => ?_
   have h1 := hx1.2; rw [qp hu] at h1; have h2 := hx2.2; rw [qp hv] at h2
   have za : 2 * (1 - d) < ⟪u + v, x⟫ := by rw [inner_add_left]; linarith
   have hup : ⟪u + v, x⟫ ≤ 2 * sqrt ((1 + ⟪u, v⟫) / 2) := by
    calc ⟪u + v, x⟫ ≤ ‖u + v‖ * ‖x‖ := rN _ _
      _ ≤ ‖u + v‖ * 1 := mL
          (by simpa using mCB.mp hx1.1) (nG _)
      _ = 2 * sqrt ((1 + ⟪u, v⟫) / 2) := by rw [mO, z0]
   linarith
private lemma q00 {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
  0 < jammingDepth (cB (0 : Euc n) 1) k := by
 let B : Set (Euc n) := cB (0 : Euc n) 1
 have hB : iB B := (qg (by omega)).1
 by_cases ze : k = 1
 · subst ze
   let e0 : Euc n := eS ⟨0, by omega⟩ (1 : ℝ)
   have z5 : ‖e0‖ = 1 := by simp [e0]
   have hw : directionalWidth B e0 = 2 := by
    unfold directionalWidth; rw [qp z5, qp (by simpa using z5)]; norm_num
   refine lL one_pos (qe kP hB.1 (u := fun _ : Fin 1 => e0) ?_)
   exact ⟨one_pos, fun _ => ⟨z5, by linarith⟩, fun i j zf => (zf (Subsingleton.elim i j)).elim⟩
 · have zd : 2 ≤ k := by omega
   let i0 : Fin n := ⟨0, by omega⟩
   let i1 : Fin n := ⟨1, by omega⟩
   have z8 : i0 ≠ i1 := fun h => by simpa [i0, i1] using cA Fin.val h
   let t : Fin k → ℝ := fun a => (a.1 : ℝ) / (2 * (k : ℝ))
   let u : Fin k → Euc n := fun a => qG fun r =>
    if r = i0 then t a else if r = i1 then sqrt (1 - t a ^ 2) else 0
   have z1 : ∀ a : Fin k, 0 ≤ t a ∧ t a ≤ 1 / 2 := fun a => by
    refine ⟨by positivity, ?_⟩
    simp only [t]; rw [div_le_div_iff₀ (by positivity) two_pos]
    have : (a.1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr a.2.le; linarith
   have z0 : ∀ a : Fin k, ‖u a‖ = 1 := fun a => by
    have hsq : ‖u a‖ ^ 2 = 1 := by
     rw [q9, ← sum_subset (sV ({i0, i1} : Finset (Fin n)))]
     · rw [sK z8]; simp only [u, qn, ↓reduceIte, kH z8.symm]
       rw [sS (by nlinarith only [(z1 a).1, (z1 a).2])]; ring
     · intro r _ hr; have zb : r ≠ i0 := fun h => hr (by simp [h])
       have za : r ≠ i1 := fun h => hr (by simp [h]); simp [u, zb, za]
    exact qN1 (nG (u a)) hsq
   let d : ℝ := 1 / (32 * (k : ℝ) ^ 2)
   have z7 : 0 < d := by positivity
   have zg : d ≤ 1 := by
    simp only [d]; rw [kX (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); nlinarith only [this]
   refine lL z7 (qe hk hB.1 ((qd hn zd hB u d).mpr ⟨z7, z0, fun a b zh => ?_⟩))
   refine (qP (z0 a) (z0 b) zg).mpr ?_
   have z9 : 1 / (2 * (k : ℝ)) ≤ |t a - t b| := by
    simp only [t, ← sub_div, abs_div, aP (show (0 : ℝ) < 2 * k by positivity)]
    refine dR ?_ (by positivity)
    have zc : (a.1 : ℤ) ≠ (b.1 : ℤ) := fun h => zh (Fin.ext (Int.ofNat.inj h))
    have h1 : (1 : ℝ) ≤ |((a.1 : ℤ) - (b.1 : ℤ) : ℝ)| := by
     exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr zc)
    simpa using h1
   have z2 : 1 / (4 * (k : ℝ) ^ 2) ≤ ‖u a - u b‖ ^ 2 := by
    have h1 : (u a i0 - u b i0) ^ 2 ≤ ‖u a - u b‖ ^ 2 := by
     rw [q9]; exact k3 (fun r _ => sQ ((u a - u b) r)) (mU i0)
    have h2 : (1 / (2 * (k : ℝ))) ^ 2 ≤ |t a - t b| ^ 2 := by
     have hnn : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := (by positivity); nlinarith
    rw [sA] at h2; have h3 : u a i0 - u b i0 = t a - t b := (by simp [u]); rw [h3] at h1
    calc 1 / (4 * (k : ℝ) ^ 2) = (1 / (2 * (k : ℝ))) ^ 2 := by ring
      _ ≤ ‖u a - u b‖ ^ 2 := lT h2 h1
   have z4 : ⟪u a, u b⟫ ≤ 1 - 1 / (8 * (k : ℝ) ^ 2) := by
    have z6 := nSR (u a) (u b); rw [z0 a, z0 b] at z6; norm_num at z6
    have h2 : 2 * ⟪u a, u b⟫ ≤ 2 - 1 / (4 * (k : ℝ) ^ 2) := by linarith
    have he : (2 - 1 / (4 * (k : ℝ) ^ 2)) / 2 = 1 - 1 / (8 * (k : ℝ) ^ 2) := (by ring); linarith
   have z3 : (1 + ⟪u a, u b⟫) / 2 ≤ (1 - d) ^ 2 := by
    have he : (1 - d) ^ 2 - (1 + (1 - 1 / (8 * (k : ℝ) ^ 2))) / 2 = d ^ 2 := by simp only [d]; ring
    nlinarith [sQ d]
   linarith [sqrt_le_iff.mpr ⟨by linarith, z3⟩]
/-- **Theorem 2**: Polyhedral vertex threshold dichotomy and Euclidean ball Tammes formula. -/
theorem polytope_vertex_dichotomy_and_ball_pos {n : ℕ} (hn : 2 ≤ n) :
    (∀ V : Finset (Euc n),
      (interior (convexHull ℝ (V : Set (Euc n)))).Nonempty →
      (∀ v ∈ V, IsExtremePoint (convexHull ℝ (V : Set (Euc n))) v) →
      (∀ k : ℕ, 1 ≤ k →
        (0 < jammingDepth (convexHull ℝ (V : Set (Euc n))) k ↔ k ≤ V.card)) ∧
      (∀ k : ℕ, V.card < k → jammingDepth (convexHull ℝ (V : Set (Euc n))) k = 0)) ∧
    IsUnitCircumradiusBody (Metric.closedBall (0 : Euc n) 1) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < jammingDepth (Metric.closedBall (0 : Euc n) 1) k) ∧
    (∀ (k : ℕ) (u : Fin k → Euc n) (d : ℝ), 2 ≤ k → d ≤ 1 →
      (IsAdmissibleHoleConfig (Metric.closedBall (0 : Euc n) 1) u d ↔
        0 < d ∧ (∀ i : Fin k, ‖u i‖ = 1) ∧
          ∀ i j : Fin k, i ≠ j → d ≤ 1 - Real.sqrt ((1 + ⟪u i, u j⟫) / 2))) := by
 refine ⟨fun V z0 z1 => ⟨fun k hk => ?_, fun _ hk => qV hn z0 hk⟩, qg (by omega),
  fun _ hk => q00 hn hk,
  fun _ u d hk z5 => ?_⟩
 · refine ⟨fun z6 => ?_, q0D hn z0 z1 hk⟩
   by_contra z8
   linarith [qV hn z0 (Nat.lt_of_not_ge z8)]
 · have hB := (qg (n := n) (by omega)).1; change iA (cB 0 1) u d ↔ _; rw [qd hn hk hB u d]
   exact ⟨fun ⟨z4, hu, z2⟩ => ⟨z4, hu, fun i j z3 => (qP (hu i) (hu j) z5).mp (z2 z3)⟩,
    fun ⟨z4, hu, z7⟩ => ⟨z4, hu, fun i j z3 => (qP (hu i) (hu j) z5).mpr (z7 i j z3)⟩⟩
private def q6 (b : Bool) : ℝ := if b then 1 else -1
private lemma qC {n : ℕ} (b : Fin n → Bool) : iV (fun r => q6 (b r)) := fun r => by
  cases h : b r
  · exact oR (by simp [q6, h])
  · exact oI (by simp [q6, h])
private lemma q1H {x : ℝ} (hx : x = 1 ∨ x = -1) : x ^ 2 = 1 := by
 rcases hx with rfl | rfl <;> norm_num
private lemma q1C {x : ℝ} (hx : x = 1 ∨ x = -1) : |x| = 1 := by
 rcases hx with rfl | rfl <;> norm_num
private lemma qj {n : ℕ} (s : Fin n → ℝ) (r : Fin n) : cornerNormal s r = s r / sqrt (n : ℝ) := rfl
private lemma qH {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : iV s) : ‖cornerNormal s‖ = 1 := by
 have z0 : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega)
 have hsq : ‖cornerNormal s‖ ^ 2 = 1 := by
  rw [q9]
  have : ∀ r : Fin n, cornerNormal s r ^ 2 = 1 / (n : ℝ) := fun r => by
   rw [qj, vP, q1H (hs r), sS z0.le]
  simp [this, z0.ne']
 exact qN1 (nG (cornerNormal s)) hsq
private lemma qk {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : iV s) : cornerNormal s ∈ uH n := by
 have z0 : 0 < sqrt (n : ℝ) := rP.mpr (by exact_mod_cast hn); intro r
 rw [qj, abs_div, q1C (hs r), aP z0]
private lemma q0R {n : ℕ} : ∀ x : Fin n → ℝ, (∀ r : Fin n, |x r| ≤ 1) → x ∈ cH
  (sR fun b : Fin n → Bool => fun r : Fin n => q6 (b r)) := by
 induction n with
 | zero =>
  intro x _; exact sCH _ ⟨fun r => Fin.elim0 r, funext fun r => Fin.elim0 r⟩
 | succ m ih =>
  intro x hx
  let x' : Fin m → ℝ := fun r => x r.succ
  have hx' := ih x' fun r => hx r.succ
  have z1 : ∀ c : Bool, Fin.cons (q6 c) x' ∈ cH
   (sR fun b : Fin (m + 1) → Bool => fun r : Fin (m + 1) => q6 (b r)) := by
   intro c
   let S : Finset (Fin m → ℝ) := univ.image fun b : Fin m → Bool => fun r : Fin m => q6 (b r)
   have hS : (S : Set (Fin m → ℝ)) = sR fun b : Fin m → Bool => fun r : Fin m => q6 (b r) := by
    ext z; simp [S]
   have z7 : x' ∈ cH (S : Set (Fin m → ℝ)) := hS.symm ▸ hx'; rw [Finset.convexHull_eq] at z7
   rcases z7 with ⟨w, z9, z5, z8⟩
   have z6 : ∑ y ∈ S, w y • y = x' := by simpa [Finset.centerMass, z5] using z8
   let fc : (Fin m → ℝ) → Fin (m + 1) → ℝ := fun y => Fin.cons (q6 c) y
   have z0 : fI fc := fun a b h => funext fun i => by simpa [fc] using k0 h i.succ
   let T : Finset (Fin (m + 1) → ℝ) := S.image fc
   let wT : (Fin (m + 1) → ℝ) → ℝ := fun z => ∑ y ∈ S, if fc y = z then w y else 0
   have z2 : ∑ z ∈ T, wT z = 1 := by
    simp only [T, wT, kK (fun a _ b _ h => z0 h), z0.eq_iff]
    exact (sG rfl fun y hy => by simp [hy]).trans z5
   have z3 : fc x' ∈ cH (T : Set (Fin (m + 1) → ℝ)) := by
    rw [Finset.convexHull_eq]
    refine ⟨wT, fun z _ => sN fun y hy => by
     split_ifs <;> [exact z9 y hy; exact kP], z2, ?_⟩
    simp only [Finset.centerMass, z2, inv_one, one_smul, id_eq, T, wT,
     kK (fun a _ b _ h => z0 h), z0.eq_iff]
    have he : (∑ y ∈ S, (∑ y' ∈ S, if y' = y then w y' else 0) • fc y) =
     ∑ y ∈ S, w y • fc y := sG rfl fun y hy => by simp [hy]
    rw [he, ← z6]; ext r; refine Fin.cases ?_ (fun _ => ?_) r
    · simp [fc, ← sum_mul, z5]
    · simp [fc]
   refine convexHull_mono ?_ z3
   intro z hz; rcases eI.mp (mem_coe.mp hz) with ⟨y, hy, rfl⟩; rcases eI.mp hy with ⟨b, _, rfl⟩
   exact ⟨Fin.cons c b, by ext r; refine Fin.cases ?_ (fun _ => ?_) r <;> simp [fc]⟩
  have h0 := aL.mp (hx 0)
  let t : ℝ := (1 + x 0) / 2
  have z4 := (cCH _ (z1 false) (z1 true) (show 0 ≤ 1 - t by simp only [t]; linarith)
   (show 0 ≤ t by simp only [t]; linarith) (by ring))
  have za : (1 - t) • Fin.cons (q6 false) x' + t • Fin.cons (q6 true) x' = x := by
   ext r; refine Fin.cases ?_ (fun _ => ?_) r
   · simp [t, q6]; ring
   · simp [x']; ring
  rwa [za] at z4
private noncomputable def qI (n : ℕ) : Finset (Euc n) :=
  univ.image fun b : Fin n → Bool => cornerNormal (fun r => q6 (b r))
private lemma q1d (n : ℕ) (hn : 1 ≤ n) : (qI n).card = 2 ^ n := by
 have z0 : 0 < sqrt (n : ℝ) := rP.mpr (by exact_mod_cast hn); unfold qI; rw [fJ]
 · simp
 · intro b1 b2 h; funext r
   have hs := (div_left_inj' z0.ne').mp (cA (fun u : Euc n => u r) h)
   cases h1 : b1 r <;> cases h2 : b2 r <;> simp [h1, h2, q6] at hs ⊢ <;> linarith
private lemma q0m {n : ℕ} (hn : 1 ≤ n) : uH n = cH (qI n : Set (Euc n)) := by
 have z2 : 0 < sqrt (n : ℝ) := rP.mpr (by exact_mod_cast hn); apply Set.Subset.antisymm
 · intro x hx
   let y : Fin n → ℝ := fun r => sqrt (n : ℝ) * x r
   have hy : ∀ r : Fin n, |y r| ≤ 1 := fun r => by
    rw [kD, aP z2]; linarith [(lD z2).mp (hx r)]
   let S : Finset (Fin n → ℝ) := univ.image fun b : Fin n → Bool => fun r : Fin n => q6 (b r)
   have hS : (S : Set (Fin n → ℝ)) =
    sR fun b : Fin n → Bool => fun r : Fin n => q6 (b r) := by ext z; simp [S]
   have z1 : y ∈ cH (S : Set (Fin n → ℝ)) := hS.symm ▸ q0R y hy; rw [Finset.convexHull_eq] at z1
   rcases z1 with ⟨w, z8, z5, z7⟩
   have z3 : ∑ z ∈ S, w z • z = y := by simpa [Finset.centerMass, z5] using z7
   let g : (Fin n → ℝ) → Euc n := fun z => qG fun r => z r / sqrt (n : ℝ)
   have z0 : fI g := fun a b h => funext fun r =>
    (div_left_inj' z2.ne').mp (cA (fun u : Euc n => u r) h)
   have z4 : S.image g ⊆ qI n := fun u hu => by
    rcases eI.mp hu with ⟨z, hz, rfl⟩; rcases eI.mp hz with ⟨b, _, rfl⟩
    exact eI.mpr ⟨b, mU b, rfl⟩
   refine convexHull_mono (Finset.coe_subset.mpr z4) ((qf x).mpr ?_)
   refine ⟨fun u => ∑ z ∈ S, if g z = u then w z else 0,
    fun u _ => sN fun z hz => by split_ifs <;> [exact z8 z hz; exact kP],
    ?_, ?_⟩
   · simp only [kK (fun a _ b _ h => z0 h), z0.eq_iff]
     exact (sG rfl fun z hz => by simp [hz]).trans z5
   · simp only [kK (fun a _ b _ h => z0 h), z0.eq_iff]
     have he : (∑ z ∈ S, (∑ z' ∈ S, if z' = z then w z' else 0) • g z) = ∑ z ∈ S, w z • g z :=
      sG rfl fun z hz => by simp [hz]
     rw [he]; ext r
     have z6 : (∑ z ∈ S, w z * z r) = sqrt (n : ℝ) * x r := by simpa [y] using k0 z3 r
     calc (∑ z ∈ S, w z • g z) r = (∑ z ∈ S, w z * z r) / sqrt (n : ℝ) := by
           simp [g, fD, mul_div_assoc]
       _ = x r := by rw [z6, mul_div_cancel_left₀ _ z2.ne']
 · refine cM ?_ fun x hx y hy a b ha hb z9 r => ?_
   · intro x hx; rcases eI.mp (mem_coe.mp hx) with ⟨b, _, rfl⟩; exact qk hn (qC b)
   · change |a * x r + b * y r| ≤ 1 / sqrt (n : ℝ)
     calc |a * x r + b * y r| ≤ |a * x r| + |b * y r| := abs_add_le _ _
       _ = a * |x r| + b * |y r| := by
           rw [kD, kD, aG ha, aG hb]
       _ ≤ a * (1 / sqrt (n : ℝ)) + b * (1 / sqrt (n : ℝ)) :=
           add_le_add (mL (hx r) ha) (mL (hy r) hb)
       _ = 1 / sqrt (n : ℝ) := by rw [← add_mul, z9, oM]
private lemma q0d {n : ℕ} (hn : 1 ≤ n) : uH n ⊆ cB 0 1 := by
 have z0 : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega); have z1 : 0 < sqrt (n : ℝ) := rP.mpr z0
 intro x hx; rw [mCB, dZ]
 have hsq : ‖x‖ ^ 2 ≤ 1 := by
  rw [q9]
  calc ∑ r : Fin n, x r ^ 2 ≤ ∑ _r : Fin n, (1 / sqrt (n : ℝ)) ^ 2 :=
        sL fun r _ => by
         rw [← sA (x r)]; exact sX0 (by linarith [aN (x r), oD.mpr z1]) (hx r)
    _ = 1 := by
        simp only [one_div, inv_pow, sS z0.le, sC, fC, fF, nU]; exact mul_inv_cancel₀ z0.ne'
 exact qN2 hsq
private lemma qb {n : ℕ} (hn : 1 ≤ n) : iU (uH n) := by
 have z2 : 0 < sqrt (n : ℝ) := rP.mpr (by exact_mod_cast hn)
 refine ⟨⟨⟨qI n, q0m hn⟩, ?_⟩, ?_⟩
 · refine ⟨0, kU.mpr ?_⟩
   exact mem_of_superset (ball_mem_nhds 0 (oD.mpr z2)) fun x hx r =>
    lT (qo x r) (by simpa using (mem_ball.mp hx).le)
 · let s1 : Fin n → ℝ := fun _ => 1
   have z1 : iV s1 := fun _ => oI rfl
   have z0 : -cornerNormal s1 = cornerNormal (fun _ => -1) := by
    ext r; simp [cornerNormal, s1, neg_div]
   exact q07 (q0d hn) (qH hn z1) (qk hn z1) (z0 ▸ qk hn (fun _ => oR rfl))
private lemma q11 {n : ℕ} (hn : 1 ≤ n) : ∀ v ∈ qI n, iE (uH n) v := by
 intro v hv; rcases eI.mp hv with ⟨b, _, rfl⟩
 refine ⟨qk hn (qC b), fun x hx y hy t ht0 ht1 z1 => ?_⟩
 have z0 : ∀ r : Fin n, x r = cornerNormal (fun i => q6 (b i)) r ∧
  y r = cornerNormal (fun i => q6 (b i)) r := fun r => by
  have z2 : (1 - t) * x r + t * y r = q6 (b r) / sqrt (n : ℝ) := by
   simpa [cornerNormal] using cA (fun z : Euc n => z r) z1
  have hxr := aL.mp (hx r); have hyr := aL.mp (hy r); cases hb : b r
  · simp only [hb, q6, Bool.false_eq_true, ↓reduceIte, qj] at z2 ⊢
    have : (-1 : ℝ) / sqrt (n : ℝ) = -(1 / sqrt (n : ℝ)) := by ring
    constructor <;> nlinarith
  · simp only [hb, q6, ↓reduceIte, qj] at z2 ⊢
    constructor <;> nlinarith
 exact ⟨by ext r; exact (z0 r).1, by ext r; exact (z0 r).2⟩
private lemma qF {n : ℕ} (hn : 1 ≤ n) (u : Euc n) :
  supportHeight (uH n) u = (∑ r : Fin n, |u r|) / sqrt (n : ℝ) := by
 have hB := q1 (qb hn).1; apply lA
 · refine (qa hB.1 ⟨0, fun _ => by simp⟩ u _).mpr fun x hx => ?_
   rw [qh, fD]
   refine sL fun r _ => ?_
   calc u r * x r ≤ |u r * x r| := le_abs_self _
     _ = |u r| * |x r| := kD _ _
     _ ≤ |u r| * (1 / sqrt (n : ℝ)) := mL (hx r) (aN _)
     _ = |u r| / sqrt (n : ℝ) := mul_one_div _ _
 · let s : Fin n → ℝ := fun r => if 0 ≤ u r then 1 else -1
   have hs : iV s := fun r => by simp only [s]; split_ifs <;> [exact oI rfl; exact oR rfl]
   have z0 : ⟪u, cornerNormal s⟫ = (∑ r : Fin n, |u r|) / sqrt (n : ℝ) := by
    rw [qh, fD]
    refine sG rfl fun r _ => ?_
    simp only [qj, s]
    split_ifs with h
    · rw [aG h, mul_one_div]
    · rw [aO (lO h)]; ring
   rw [← z0]; exact q4 hB.1 u (qk hn hs)
private noncomputable def qi {n : ℕ} (u v : Euc n) (t : ℝ) : ℝ :=
  ∑ r : Fin n, if u r * v r < 0 then min (t * |u r|) ((1 - t) * |v r|) else 0
private lemma q0w {n : ℕ} (u v : Euc n) : Continuous (qi u v) := by
 unfold qi
 refine continuous_finsetSum _ fun r _ => ?_
 by_cases h : u r * v r < 0
 · simp only [kI h]
   exact (cI.mul cC).min
    ((cC.sub cI).mul cC)
 · simp only [kH h]; exact cC
private lemma q1k {n : ℕ} (u v : Euc n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ qi u v t :=
  sN fun _ _ => by
    split_ifs
    · exact le_min (mN ht0 (aN _)) (mN (by linarith) (aN _))
    · exact kP
private lemma qx {n : ℕ} (u v : Euc n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
  2 * qi u v t ≤ cubePairSep u v := mL (sU (iI.image (q0w u v)).bddAbove ⟨t, ⟨ht0, ht1⟩, rfl⟩)
  two_pos.le
private lemma qr {n : ℕ} (u v : Euc n) : ∃ t ∈ sIC (0 : ℝ) 1, cubePairSep u v = 2 * qi u v t := by
 have z1 : (sIC (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
 rcases iI.exists_isMaxOn z1 (q0w u v).continuousOn with ⟨t, ht, z0⟩
 refine ⟨t, ht, cA (2 * ·) (lA ?_ ?_)⟩
 · exact uL (z1.image _) (by rintro _ ⟨s, hs, rfl⟩; exact z0 hs)
 · exact sU (iI.image (q0w u v)).bddAbove ⟨t, ht, rfl⟩
private lemma q0e {n : ℕ} (u v : Euc n) (c : ℝ) :
  cubePairSep u v ≤ c ↔ ∀ t ∈ sIC (0 : ℝ) 1, 2 * qi u v t ≤ c :=
  ⟨fun h _ ht => lT (qx u v ht.1 ht.2) h,
  fun h => by rcases qr u v with ⟨t, ht, heq⟩; rw [heq]; exact h t ht⟩
private lemma qL {n : ℕ} (hn : 1 ≤ n) (u v : Euc n) : ∀ d : ℝ, 0 < d →
  (Disjoint (solidCap (uH n) u d) (solidCap (uH n) v d) ↔ sqrt (n : ℝ) * d ≤ cubePairSep u v) := by
 intro d _; have z7 : 0 < sqrt (n : ℝ) := rP.mpr (by exact_mod_cast hn)
 constructor
 · intro zu; rcases qr u v with ⟨t0, ⟨ht₀0, ht₀1⟩, hmax_eq⟩
   have zr : ∀ t ∈ sIC (0 : ℝ) 1, qi u v t ≤ qi u v t0 := fun t ht => by
    linarith [qx u v ht.1 ht.2]
   by_contra hlt
   have hgt : 2 * qi u v t0 < sqrt (n : ℝ) * d := by linarith
   let D : Finset (Fin n) := univ.filter fun r => u r * v r < 0
   have zj : ∀ t : ℝ, qi u v t = ∑ r ∈ D, min (t * |u r|) ((1 - t) * |v r|) :=
    fun t => by simp [qi, D, kJ]
   let Lt : Finset (Fin n) := D.filter fun r => t0 * |u r| < (1 - t0) * |v r|
   let Eq : Finset (Fin n) := D.filter fun r => t0 * |u r| = (1 - t0) * |v r|
   let Gt : Finset (Fin n) := D.filter fun r => (1 - t0) * |v r| < t0 * |u r|
   let z2 : ℝ → ℝ := fun z0 => ∑ r ∈ Lt, |u r| + z0 * ∑ r ∈ Eq, |u r|
   let z3 : ℝ → ℝ := fun z0 => ∑ r ∈ Gt, |v r| + (1 - z0) * ∑ r ∈ Eq, |v r|
   have z1 : ∀ z0 : ℝ, t0 * z2 z0 + (1 - t0) * z3 z0 = qi u v t0 := fun z0 => by
    rw [zj t0]; simp only [z2, z3, Lt, Eq, Gt, kJ, mul_add, mK, ← sAD]
    refine sG rfl fun r _ => ?_
    rcases kY (t0 * |u r|) ((1 - t0) * |v r|) with h1 | h1 | h1
    · simp [h1, h1.ne, j3.mpr h1.le, min_eq_left h1.le]
    · have y6 : z0 * (t0 * |u r|) = z0 * ((1 - t0) * |v r|) := cA (z0 * ·) h1
      simp only [h1, lt_self_iff_false, ↓reduceIte, min_self]; linarith
    · simp [h1, h1.ne', j3.mpr h1.le, min_eq_right h1.le]
   have z8 : t0 < 1 → z2 0 ≤ z3 0 := fun zG => by
    by_contra y4
    have z5 : ∃ ε : ℝ, 0 < ε ∧ t0 + ε ≤ 1 ∧
     ∀ r ∈ Lt, (t0 + ε) * |u r| ≤ (1 - (t0 + ε)) * |v r| := by
     by_cases zx : Lt.Nonempty
     · have z9 : ∀ r ∈ Lt, 0 < ((1 - t0) * |v r| - t0 * |u r|) / (|u r| + |v r| + 1) :=
        fun r hr => dP (bP.mpr (mF.mp hr).2) (by positivity)
       obtain ⟨r0, hr0, zk⟩ := Lt.exists_min_image
        (fun r => ((1 - t0) * |v r| - t0 * |u r|) / (|u r| + |v r| + 1)) zx
       let g0 := ((1 - t0) * |v r0| - t0 * |u r0|) / (|u r0| + |v r0| + 1)
       let ε := min (1 - t0) g0
       refine ⟨ε, lt_min (bP.mpr zG) (z9 r0 hr0),
        by linarith [mI (1 - t0) g0], fun r hr => ?_⟩
       have zC := lT (mJ (1 - t0) g0) (zk r hr)
       have zJ := (lD (show 0 < |u r| + |v r| + 1 by positivity)).mp zC
       have hε0 : 0 ≤ ε := le_min (bP.mpr zG).le (z9 r0 hr0).le; nlinarith only [zJ, hε0]
     · exact ⟨1 - t0, bP.mpr zG, by linarith, fun r hr => (zx ⟨r, hr⟩).elim⟩
    rcases z5 with ⟨ε, hε, htε1, hLε⟩
    have zp : qi u v (t0 + ε) = (t0 + ε) * z2 0 + (1 - (t0 + ε)) * z3 0 := by
     rw [zj (t0 + ε)]
     simp only [z2, z3, Lt, Eq, Gt, zM, a0, sub_zero, oM, kJ, mul_add, mK, ← sAD]
     refine sG rfl fun r hr => ?_
     rcases kY (t0 * |u r|) ((1 - t0) * |v r|) with h1 | h1 | h1
     · simp [h1, h1.ne, j3.mpr h1.le, min_eq_left (hLε r (mF.mpr ⟨hr, h1⟩))]
     · have g3 : (1 - (t0 + ε)) * |v r| ≤ (t0 + ε) * |u r| := by
        nlinarith only [h1, hε, aN (u r), aN (v r)]
       simp [h1, min_eq_right g3]
     · have g3 : (1 - (t0 + ε)) * |v r| ≤ (t0 + ε) * |u r| := by
        nlinarith only [h1, hε, aN (u r), aN (v r)]
       simp [h1, h1.ne', j3.mpr h1.le, min_eq_right g3]
    nlinarith [z1 0, zr (t0 + ε) ⟨by linarith, htε1⟩]
   have zh : 0 < t0 → z3 1 ≤ z2 1 := fun zo => by
    by_contra y3
    have z5 : ∃ ε : ℝ, 0 < ε ∧ 0 ≤ t0 - ε ∧
     ∀ r ∈ Gt, (1 - (t0 - ε)) * |v r| ≤ (t0 - ε) * |u r| := by
     by_cases zy : Gt.Nonempty
     · have z9 : ∀ r ∈ Gt, 0 < (t0 * |u r| - (1 - t0) * |v r|) / (|u r| + |v r| + 1) :=
        fun r hr => dP (bP.mpr (mF.mp hr).2) (by positivity)
       obtain ⟨r0, hr0, zk⟩ := Gt.exists_min_image
        (fun r => (t0 * |u r| - (1 - t0) * |v r|) / (|u r| + |v r| + 1)) zy
       let g0 := (t0 * |u r0| - (1 - t0) * |v r0|) / (|u r0| + |v r0| + 1)
       let ε := min t0 g0
       refine ⟨ε, lt_min zo (z9 r0 hr0),
        by linarith [mI t0 g0], fun r hr => ?_⟩
       have zC := lT (mJ t0 g0) (zk r hr)
       have zJ := (lD (show 0 < |u r| + |v r| + 1 by positivity)).mp zC
       have hε0 : 0 ≤ ε := le_min zo.le (z9 r0 hr0).le; nlinarith only [zJ, hε0]
     · exact ⟨t0, zo, by linarith, fun r hr => (zy ⟨r, hr⟩).elim⟩
    rcases z5 with ⟨ε, hε, htε0, hGε⟩
    have zp : qi u v (t0 - ε) = (t0 - ε) * z2 1 + (1 - (t0 - ε)) * z3 1 := by
     rw [zj (t0 - ε)]
     simp only [z2, z3, Lt, Eq, Gt, oM, sB, zM, a0, kJ, mul_add, mK, ← sAD]
     refine sG rfl fun r hr => ?_
     rcases kY (t0 * |u r|) ((1 - t0) * |v r|) with h1 | h1 | h1
     · have g4 : (t0 - ε) * |u r| ≤ (1 - (t0 - ε)) * |v r| := by
        nlinarith only [h1, hε, aN (u r), aN (v r)]
       simp [h1, h1.ne, j3.mpr h1.le, min_eq_left g4]
     · have g4 : (t0 - ε) * |u r| ≤ (1 - (t0 - ε)) * |v r| := by
        nlinarith only [h1, hε, aN (u r), aN (v r)]
       simp [h1, min_eq_left g4]
     · simp [h1, h1.ne', j3.mpr h1.le, min_eq_right (hGε r (mF.mpr ⟨hr, h1⟩))]
    nlinarith [z1 1, zr (t0 - ε) ⟨htε0, by linarith⟩]
   have za : ∃ z0 ∈ sIC (0 : ℝ) 1, z2 z0 ≤ qi u v t0 ∧ z3 z0 ≤ qi u v t0 := by
    rcases eq_or_lt_of_le ht₀0 with rfl | zH
    · have zY : z3 0 = 0 := by
       have y8 : Gt = ∅ := Finset.filter_eq_empty_iff.mpr fun r _ => by
        simp only [zM, sub_zero, oM, j3]; exact aN _
       have zL : Eq = ∅ := Finset.filter_eq_empty_iff.mpr fun r hr => by
        have zB : v r ≠ 0 := fun h => by have := (mF.mp hr).2; simp [h] at this
        simp only [zM, sub_zero, oM]; exact (abs_pos.mpr zB).ne
       simp [z3, y8, zL]
      have zg := q1k u v kP zero_le_one
      exact ⟨0, ⟨kP, zero_le_one⟩, ((z8 zero_lt_one).trans zY.le).trans zg, zY.le.trans zg⟩
    · rcases eq_or_lt_of_le ht₀1 with rfl | zF
      · have y0 : z2 1 = 0 := by
         have y7 : Lt = ∅ := Finset.filter_eq_empty_iff.mpr fun r _ => by
          simp only [oM, sB, zM, j3]; exact aN _
         have zL : Eq = ∅ := Finset.filter_eq_empty_iff.mpr fun r hr => by
          have zi : u r ≠ 0 := fun h => by have := (mF.mp hr).2; simp [h] at this
          simp only [oM, sB, zM]; exact (abs_pos.mpr zi).ne'
         simp [z2, y7, zL]
        have zf := q1k u v zero_le_one kP
        exact ⟨1, ⟨zero_le_one, kP⟩, y0.le.trans zf, ((zh zero_lt_one).trans y0.le).trans zf⟩
      · let d0 : ℝ := z3 0 - z2 0
        let d1 : ℝ := z2 1 - z3 1
        have zW : 0 ≤ d0 := bN.mpr (z8 zF); have hd1 : 0 ≤ d1 := bN.mpr (zh zH)
        by_cases zv : d0 + d1 = 0
        · have zt : z2 0 = z3 0 := by simp only [d0] at zW zv; linarith
          have zn := z1 0; rw [← zt] at zn; have zw : z2 0 = qi u v t0 := (by linarith)
          exact ⟨0, ⟨kP, zero_le_one⟩, zw.le, (zt.symm.trans zw).le⟩
        · have zV : 0 < d0 + d1 := k2 (by linarith) (Ne.symm zv)
          let z0 : ℝ := d0 / (d0 + d1)
          have y5 : z2 z0 - z3 z0 = (1 - z0) * (-d0) + z0 * d1 := by
           simp only [z2, z3, d0, d1]; ring
          have zN : (1 - z0) * (-d0) + z0 * d1 = 0 := by simp only [z0]; field_simp; ring
          have zS : z2 z0 = z3 z0 := (by linarith); have zn := z1 z0; rw [← zS] at zn
          have zq : z2 z0 = qi u v t0 := by linarith
          exact ⟨z0, ⟨dN zW zV.le, (kX zV).mpr (by linarith)⟩,
            zq.le, (zS.symm.trans zq).le⟩
   rcases za with ⟨z0, ⟨zU, zT⟩, zZ, zX⟩
   let z6 : Fin n → ℝ := fun r =>
    if 0 < u r then 1 else if u r < 0 then -1 else if 0 ≤ v r then 1 else -1
   let z : Fin n → ℝ := fun r => if r ∈ Lt then 1 else if r ∈ Eq then z0 else 0
   let y : Fin n → ℝ := fun r => if u r * v r < 0 then z6 r * (1 - 2 * z r) else z6 r
   let x : Euc n := qG fun r => y r / sqrt (n : ℝ)
   have ze : ∀ r : Fin n, |z6 r| = 1 := fun r => by simp only [z6]; split_ifs <;> norm_num
   have zd : ∀ r : Fin n, 0 ≤ z r ∧ z r ≤ 1 := fun r => by
    simp only [z]; split_ifs <;> constructor <;> linarith
   have zP : x ∈ uH n := fun r => by
    simp only [x, qn, abs_div, aP z7]
    refine dR ?_ z7.le
    simp only [y]; split_ifs
    · rw [kD, ze r, oM, aL]; exact ⟨by linarith [(zd r).2], by linarith [(zd r).1]⟩
    · rw [ze r]
   have zc : ∑ r : Fin n, (|u r| - u r * y r) = 2 * z2 z0 := by
    have z4 : ∀ r : Fin n, |u r| - u r * y r =
     if u r * v r < 0 then 2 * |u r| * z r else 0 := fun r => by
     have zQ : u r * z6 r = |u r| := by
      simp only [z6]; rcases kY (u r) 0 with h1 | h1 | h1
      · simp [j3.mpr h1.le, h1, aO h1]
      · simp [h1]
      · simp [h1, aP h1]
     simp only [y]; split_ifs
     · calc |u r| - u r * (z6 r * (1 - 2 * z r)) = |u r| - u r * z6 r * (1 - 2 * z r) := by ring
        _ = 2 * |u r| * z r := by rw [zQ]; ring
     · rw [zQ, sB]
    simp only [z4, ← kJ]; change ∑ r ∈ D, 2 * |u r| * z r = 2 * z2 z0
    simp only [z2, Lt, Eq, kJ, mul_add, mK, ← sAD]
    refine sG rfl fun r hr => ?_
    simp only [z, Lt, Eq, mF, hr, true_and]
    rcases kY (t0 * |u r|) ((1 - t0) * |v r|) with h1 | h1 | h1
    · simp [h1, h1.ne]
    · simp [h1]; ring
    · simp [j3.mpr h1.le, h1.ne']
   have zb : ∑ r : Fin n, (|v r| - v r * y r) = 2 * z3 z0 := by
    have z4 : ∀ r : Fin n, |v r| - v r * y r =
     if u r * v r < 0 then 2 * |v r| * (1 - z r) else 0 := fun r => by
     simp only [y]; split_ifs with h
     · have zE : v r * z6 r = -|v r| := by
        simp only [z6]; rcases kY (u r) 0 with h1 | h1 | h1
        · simp [j3.mpr h1.le, h1, aP (by nlinarith only [h, h1] : 0 < v r)]
        · simp [h1] at h
        · simp [h1, aO (by nlinarith only [h, h1] : v r < 0)]
       calc |v r| - v r * (z6 r * (1 - 2 * z r))
             = |v r| - v r * z6 r * (1 - 2 * z r) := by ring
         _ = 2 * |v r| * (1 - z r) := by rw [zE]; ring
     · have zE : v r * z6 r = |v r| := by
        simp only [z6]; rcases kY (u r) 0 with h1 | h1 | h1
        · simp [j3.mpr h1.le, h1, abs_of_nonpos (by nlinarith only [h, h1] : v r ≤ 0)]
        · simp only [h1, lt_self_iff_false, ↓reduceIte]
          split_ifs with zB
          · simp [aG zB]
          · simp [aO (lO zB)]
        · simp [h1, aG (by nlinarith only [h, h1] : 0 ≤ v r)]
       rw [zE, sB]
    simp only [z4, ← kJ]; change ∑ r ∈ D, 2 * |v r| * (1 - z r) = 2 * z3 z0
    simp only [z3, Gt, Eq, kJ, mul_add, mK, ← sAD]
    refine sG rfl fun r hr => ?_
    simp only [z, Lt, Eq, mF, hr, true_and]
    rcases kY (t0 * |u r|) ((1 - t0) * |v r|) with h1 | h1 | h1
    · simp [h1, h1.ne, j3.mpr h1.le]
    · simp [h1]; ring
    · simp [h1, h1.ne', j3.mpr h1.le]
   have zz : x ∈ solidCap (uH n) u d := by
    refine ⟨zP, ?_⟩
    rw [qF hn u, qh]
    have h1 : (∑ r : Fin n, |u r|) / sqrt (n : ℝ) - ∑ r : Fin n, u r * x r =
     2 * z2 z0 / sqrt (n : ℝ) := by
     rw [show 2 * z2 z0 / sqrt (n : ℝ) = (∑ r, (|u r| - u r * y r)) / sqrt (n : ℝ)
      from by rw [zc], fD, fD, ← sSD]
     exact sG rfl fun r _ => by simp only [x, qn]; ring
    linarith [(div_lt_iff₀ z7).mpr (show 2 * z2 z0 < d * sqrt (n : ℝ) by linarith)]
   have zD : x ∈ solidCap (uH n) v d := by
    refine ⟨zP, ?_⟩
    rw [qF hn v, qh]
    have h1 : (∑ r : Fin n, |v r|) / sqrt (n : ℝ) - ∑ r : Fin n, v r * x r =
     2 * z3 z0 / sqrt (n : ℝ) := by
     rw [show 2 * z3 z0 / sqrt (n : ℝ) = (∑ r, (|v r| - v r * y r)) / sqrt (n : ℝ)
      from by rw [zb], fD, fD, ← sSD]
     exact sG rfl fun r _ => by simp only [x, qn]; ring
    linarith [(div_lt_iff₀ z7).mpr (show 2 * z3 z0 < d * sqrt (n : ℝ) by linarith)]
   exact dJ.mp zu zz zD
 · intro zC; rcases qr u v with ⟨t, ⟨zo, zG⟩, heq⟩
   refine dJ.mpr fun x zz zD => ?_
   have y2 := zz.2; rw [qF hn u, qh] at y2; have y1 := zD.2; rw [qF hn v, qh] at y1
   have hdu : ∑ r : Fin n, (|u r| - sqrt (n : ℝ) * (u r * x r)) < sqrt (n : ℝ) * d := by
    rw [sSD, ← mK]
    have h2 := pF (show (∑ r, |u r|) / sqrt (n : ℝ) - ∑ r, u r * x r < d by linarith) z7
    rwa [mul_sub, mul_div_cancel₀ _ z7.ne'] at h2
   have hdv : ∑ r : Fin n, (|v r| - sqrt (n : ℝ) * (v r * x r)) < sqrt (n : ℝ) * d := by
    rw [sSD, ← mK]
    have h2 := pF (show (∑ r, |v r|) / sqrt (n : ℝ) - ∑ r, v r * x r < d by linarith) z7
    rwa [mul_sub, mul_div_cancel₀ _ z7.ne'] at h2
   have z4 : ∀ r : Fin n, (if u r * v r < 0 then 2 * min (t * |u r|) ((1 - t) * |v r|) else 0) ≤
    t * (|u r| - sqrt (n : ℝ) * (u r * x r)) +
     (1 - t) * (|v r| - sqrt (n : ℝ) * (v r * x r)) := fun r => by
    let yr : ℝ := sqrt (n : ℝ) * x r
    have hy : |yr| ≤ 1 := by
     rw [show |yr| = sqrt (n : ℝ) * |x r| by simp [yr, aP z7]]
     calc sqrt (n : ℝ) * |x r| ≤ sqrt (n : ℝ) * (1 / sqrt (n : ℝ)) :=
           mL (zz.1 r) z7.le
       _ = 1 := kC z7.ne'
    have zO := aL.mp hy
    split_ifs with h
    · have hm1 := mI (t * |u r|) ((1 - t) * |v r|)
      have hm2 := mJ (t * |u r|) ((1 - t) * |v r|)
      rcases kY (u r) 0 with zi | zi | zi
      · have zm : |u r| - sqrt (n : ℝ) * (u r * x r) = |u r| * (1 + yr) := by
         simp only [aO zi, yr]; ring
        have zl : |v r| - sqrt (n : ℝ) * (v r * x r) = |v r| * (1 - yr) := by
         simp only [aP (by nlinarith only [h, zi] : 0 < v r), yr]; ring
        rw [zm, zl]; nlinarith only [(aL.mp hy).1, (aL.mp hy).2,
         min_le_left (t * |u r|) ((1 - t) * |v r|), min_le_right (t * |u r|) ((1 - t) * |v r|)]
      · simp [zi] at h
      · have zm : |u r| - sqrt (n : ℝ) * (u r * x r) = |u r| * (1 - yr) := by
         simp only [aP zi, yr]; ring
        have zl : |v r| - sqrt (n : ℝ) * (v r * x r) = |v r| * (1 + yr) := by
         simp only [aO (by nlinarith only [h, zi] : v r < 0), yr]; ring
        rw [zm, zl]; nlinarith only [(aL.mp hy).1, (aL.mp hy).2,
         min_le_left (t * |u r|) ((1 - t) * |v r|), min_le_right (t * |u r|) ((1 - t) * |v r|)]
    · have h1 : sqrt (n : ℝ) * (u r * x r) ≤ |u r| := by
       calc sqrt (n : ℝ) * (u r * x r) ≤ |u r * yr| := by
             simpa [yr, mul_left_comm, mul_comm] using le_abs_self (u r * yr)
         _ = |u r| * |yr| := kD _ _
         _ ≤ |u r| * 1 := mL hy (aN _)
         _ = |u r| := mO _
      have h2 : sqrt (n : ℝ) * (v r * x r) ≤ |v r| := by
       calc sqrt (n : ℝ) * (v r * x r) ≤ |v r * yr| := by
             simpa [yr, mul_left_comm, mul_comm] using le_abs_self (v r * yr)
         _ = |v r| * |yr| := kD _ _
         _ ≤ |v r| * 1 := mL hy (aN _)
         _ = |v r| := mO _
      nlinarith only [h1, h2, zo, zG]
   have zI := sL fun r (_ : r ∈ univ) => z4 r
   have zK : (∑ r : Fin n, if u r * v r < 0 then 2 * min (t * |u r|) ((1 - t) * |v r|) else 0) =
    2 * qi u v t := by
    simp only [qi, mK]; exact sG rfl fun r _ => by split_ifs <;> ring
   rw [zK, sAD, ← mK, ← mK] at zI
   by_cases zR : t = 0
   · subst zR; linarith
   · have htp : 0 < t := k2 zo (Ne.symm zR); nlinarith only [zC, zI, hdu, hdv, htp, zG, heq]
private lemma q7 {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (u : Fin k → Euc n) (d : ℝ) : iA (uH n) u d ↔
  0 < d ∧ (∀ i : Fin k, ‖u i‖ = 1) ∧
  ∀ i j : Fin k, i ≠ j → sqrt (n : ℝ) * d ≤ cubePairSep (u i) (u j) := by
 have hB := q1 (qb (show 1 ≤ n by omega)).1; rw [qd hn hk hB u d]
 exact ⟨fun ⟨hd, hu, z0⟩ => ⟨hd, hu, fun i j z1 => (qL (by omega) (u i) (u j) d hd).mp (z0 z1)⟩,
  fun ⟨hd, hu, z2⟩ => ⟨hd, hu, fun i j z1 => (qL (by omega) (u i) (u j) d hd).mpr (z2 i j z1)⟩⟩
/-- **Theorem 3**: Concave 1D separation duality and breakpoint formula on `unitHypercube n`. -/
theorem hypercube_cap_disjoint_iff {n : ℕ} (hn : 2 ≤ n) :
    IsUnitCircumradiusPolytope (unitHypercube n) ∧
    ∀ (u v : Euc n) (d : ℝ), ‖u‖ = 1 → ‖v‖ = 1 → 0 < d →
      (Disjoint (surfaceCap (unitHypercube n) u d) (surfaceCap (unitHypercube n) v d) ↔
        Real.sqrt (n : ℝ) * d ≤ cubePairSep u v) := by
 have hP := qb (n := n) (by omega); have hB := q1 hP.1
 exact ⟨hP, fun u v d hu hv hd => (q3 hn hB.1 hu hv d d).trans (qL (by omega) u v d hd)⟩

/-! #### Harmonic-mean bounds, 4-cycle quadratic envelope, and exact hypercube regimes -/
private noncomputable def hm (a b : ℝ) : ℝ := if a + b = 0 then 0 else 2 * a * b / (a + b)
private lemma q0u {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
  2 * min (t * a) ((1 - t) * b) ≤ hm a b := by
 unfold hm; split_ifs with h
 · have z1 : a = 0 := (by linarith); have z0 : b = 0 := (by linarith); subst z1 z0; simp
 · rw [lD (k2 (by linarith) (Ne.symm h))]
   have h1 := mL (mI (t * a) ((1 - t) * b)) hb
   have h2 := mL (mJ (t * a) ((1 - t) * b)) ha; linarith
private lemma q0k {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ hm a b := by
 unfold hm; split_ifs
 · exact kP
 · exact dN (by positivity) (by linarith)
private lemma q16 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : hm a b ≤ (a + b) / 2 := by
 unfold hm; split_ifs with h
 · linarith
 · rw [div_le_div_iff₀ (k2 (by linarith) (Ne.symm h)) two_pos]; nlinarith [sQ (a - b)]
private lemma q09 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * hm a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
 nlinarith [q16 ha hb, q0k ha hb, sQ (a - b)]
private lemma q02 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
  2 * hm a b ^ 2 = a ^ 2 + b ^ 2 ↔ a = b := by
 refine ⟨fun heq => ?_, fun h => ?_⟩
 · have z0 : (a - b) ^ 2 = 0 := by
    nlinarith [q16 ha hb, q0k ha hb, sQ (a - b)]
   linarith [sq_eq_zero_iff.mp z0]
 · subst h; unfold hm; split_ifs with h
   · have : a = 0 := (by linarith); subst this; norm_num
   · field_simp [h]; ring
private lemma q03 {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z1 : 0 < m)
  (z2 : m ≤ hm a b) : m < 2 * b ∧ m * b / (2 * b - m) ≤ a := by
 unfold hm at z2; split_ifs at z2 with hs
 · linarith
 · have z0 := (lD (k2 (by linarith) (Ne.symm hs))).mp z2
   have hap : 0 < a := by
    by_contra z4
    have z6 : a = 0 := lA (lG z4) ha; rw [z6, zA, m0, zM] at z0
    exact hs (by linarith [nonpos_of_mul_nonpos_right z0 z1])
   have hbp : 0 < b := by
    by_contra z3
    have z5 : b = 0 := lA (lG z3) hb; rw [z5] at z0; nlinarith
   have z7 : m < 2 * b := (by nlinarith); exact ⟨z7, (dI (by linarith)).mpr (by linarith)⟩
private lemma qB {n : ℕ} {u v : Euc n} (h : ∀ r : Fin n, 0 ≤ u r * v r) : cubePairSep u v = 0 := by
 rcases qr u v with ⟨t, _, z0⟩
 rw [z0, show qi u v t = 0 from sum_eq_zero fun r _ => kH (j3.mpr (h r)), m0]
private noncomputable def q0 {n : ℕ} (u : Euc n) : Fin n → Bool :=
  fun r => if 0 ≤ u r then true else false
private lemma qc {n : ℕ} {u v : Euc n} {r : Fin n} (h : q0 u r = q0 v r) : 0 ≤ u r * v r := by
 by_cases hu : 0 ≤ u r <;> by_cases hv : 0 ≤ v r
 · exact mN hu hv
 · simp [q0, hu, hv] at h
 · simp [q0, hu, hv] at h
 · exact kS (le_of_not_ge hu) (le_of_not_ge hv)
private lemma qy {n k : ℕ} {u : Fin k → Euc n} {m : ℝ} (hm_pos : 0 < m)
  (hsep : ∀ i j : Fin k, i ≠ j → m ≤ cubePairSep (u i) (u j)) :
  fI (fun i => q0 (u i)) := fun i j hij => by
  by_contra hne
  have h0 := qB fun r => qc (k0 hij r); linarith [hsep i j hne]
private lemma qS {n : ℕ} {u v : Euc n} (r0 : Fin n) (z0 : ∀ r : Fin n, r ≠ r0 → 0 ≤ u r * v r) :
  cubePairSep u v = if u r0 * v r0 < 0 then hm |u r0| |v r0| else 0 := by
 have z1 : ∀ t : ℝ, qi u v t =
  if u r0 * v r0 < 0 then min (t * |u r0|) ((1 - t) * |v r0|) else 0 := fun t =>
  sum_eq_single r0 (fun r _ hr => kH (j3.mpr (z0 r hr))) (fun h => (h (mU r0)).elim)
 split_ifs with z2
 · apply lA
   · refine (q0e u v _).mpr fun t _ => ?_
     rw [z1 t, kI z2]; exact q0u (aN _) (aN _)
   · have z8 : 0 < |u r0| := abs_pos.mpr fun h => by simp [h] at z2
     have z6 : 0 < |v r0| := abs_pos.mpr fun h => by simp [h] at z2
     have z3 : 0 < |u r0| + |v r0| := add_pos z8 z6
     let t : ℝ := |v r0| / (|u r0| + |v r0|)
     have z7 := qx u v (dN z6.le z3.le) ((kX z3).mpr (by linarith))
     rw [z1 t, kI z2] at z7
     have z5 : t * |u r0| = |u r0| * |v r0| / (|u r0| + |v r0|) := by simp only [t]; ring
     have z4 : (1 - t) * |v r0| = |u r0| * |v r0| / (|u r0| + |v r0|) := by
      simp only [t]; field_simp; ring
     rw [z5, z4, min_self] at z7
     have hhm : hm |u r0| |v r0| = 2 * (|u r0| * |v r0| / (|u r0| + |v r0|)) := by
      simp only [hm, kH z3.ne']; ring
     linarith
 · exact qB fun r => if hr : r = r0 then hr ▸ lG z2 else z0 r hr
private lemma q06 {n : ℕ} {u v : Euc n} {r0 : Fin n} {m : ℝ} (z2 : 0 ≤ m)
  (z1 : ∀ r : Fin n, r ≠ r0 → q0 u r = q0 v r) (z0 : m ≤ cubePairSep u v) :
  2 * m ^ 2 ≤ u r0 ^ 2 + v r0 ^ 2 := by
 rw [qS r0 fun r hr => qc (z1 r hr)] at z0
 have hle : m ≤ hm |u r0| |v r0| := by
  split_ifs at z0
  · exact z0
  · exact lT z0 (q0k (aN _) (aN _))
 have h2 := q09 (aN (u r0)) (aN (v r0)); rw [sA, sA] at h2; nlinarith
private lemma q1p {n : ℕ} {u v : Euc n} {r1 r2 : Fin n} (hr : r1 ≠ r2) {m : ℝ} (z6 : 0 ≤ m)
  (z0 : ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 u r = q0 v r) (z5 : m ≤ cubePairSep u v) :
  m ^ 2 ≤ u r1 ^ 2 + u r2 ^ 2 + v r1 ^ 2 + v r2 ^ 2 ∧
  (m ^ 2 = u r1 ^ 2 + u r2 ^ 2 + v r1 ^ 2 + v r2 ^ 2 →
        |u r1| = |v r1| ∧ |u r2| = |v r2| ∧ |u r1| = |u r2|) := by
 have hle : m ≤ hm |u r1| |v r1| + hm |u r2| |v r2| := by
  refine lT z5 ((q0e u v _).mpr fun t _ => ?_)
  have z4 : qi u v t = (if u r1 * v r1 < 0 then min (t * |u r1|) ((1 - t) * |v r1|) else 0) +
   (if u r2 * v r2 < 0 then min (t * |u r2|) ((1 - t) * |v r2|) else 0) := by
   unfold qi; rw [← sum_subset (sV ({r1, r2} : Finset (Fin n))), sK hr]; intro r _ z1
   exact kH (j3.mpr (qc (z0 r (fun h => z1 (by simp [h])) (fun h => z1 (by simp [h])))))
  rw [z4]
  have hb1 : 2 * (if u r1 * v r1 < 0 then min (t * |u r1|) ((1 - t) * |v r1|) else 0) ≤
   hm |u r1| |v r1| := by
   split_ifs
   · exact q0u (aN _) (aN _)
   · simpa using q0k (aN (u r1)) (aN (v r1))
  have hb2 : 2 * (if u r2 * v r2 < 0 then min (t * |u r2|) ((1 - t) * |v r2|) else 0) ≤
   hm |u r2| |v r2| := by
   split_ifs
   · exact q0u (aN _) (aN _)
   · simpa using q0k (aN (u r2)) (aN (v r2))
  linarith
 set h₁ := hm |u r1| |v r1|
 set h₂ := hm |u r2| |v r2|
 have hh1 := q09 (aN (u r1)) (aN (v r1)); have hh2 := q09 (aN (u r2)) (aN (v r2))
 rw [sA, sA] at hh1 hh2; have h1 : m ^ 2 ≤ (h₁ + h₂) ^ 2 := pL z6 hle 2
 have h2 : (h₁ + h₂) ^ 2 ≤ 2 * h₁ ^ 2 + 2 * h₂ ^ 2 := by linarith only [sQ (h₁ - h₂)]
 refine ⟨by linarith only [h1, h2, hh1, hh2], fun heq => ?_⟩
 have z3 : 2 * h₁ ^ 2 = |u r1| ^ 2 + |v r1| ^ 2 := by
  rw [sA, sA]; linarith only [h1, h2, hh1, hh2, heq]
 have z2 : 2 * h₂ ^ 2 = |u r2| ^ 2 + |v r2| ^ 2 := by
  rw [sA, sA]; linarith only [h1, h2, hh1, hh2, heq]
 have z8 := (q02 (aN _) (aN _)).mp z3; have z7 := (q02 (aN _) (aN _)).mp z2
 have zb : h₁ = h₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h1, h2, hh1, hh2, heq]))
 have za : h₁ = |u r1| := (sq_eq_sq₀ (q0k (aN _) (aN _)) (aN _)).mp (
  by rw [← z8] at z3; linarith only [z3])
 have z9 : h₂ = |u r2| := (sq_eq_sq₀ (q0k (aN _) (aN _)) (aN _)).mp (
  by rw [← z7] at z2; linarith only [z2])
 exact ⟨z8, z7, by linarith only [zb, za, z9]⟩
private def qZ : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 4
  | _ => 8
private lemma qW (q : ℕ) (hq : q ≤ 4) : (q : ℝ) - 1 ≤ qZ q := by
 interval_cases q <;> norm_num [qZ]
private lemma q0K (q : ℕ) (hq : q ≤ 4) : qZ q = (q : ℝ) - 1 ↔ q = 1 ∨ q = 2 := by
 interval_cases q <;> norm_num [qZ]
private lemma q1y (q : ℕ) (hq : q ≤ 4) : 3 * (q : ℝ) - 5 ≤ qZ q := by
 interval_cases q <;> norm_num [qZ]
private lemma q17 (q : ℕ) (hq : q ≤ 4) : 4 * (q : ℝ) - 8 ≤ qZ q := by
 interval_cases q <;> norm_num [qZ]
private lemma qz {n k : ℕ} {u : Fin k → Euc n} {m : ℝ} (z2 : 0 < m)
  (z4 : ∀ i j : Fin k, i ≠ j → m ≤ cubePairSep (u i) (u j))
  {r1 r2 : Fin n} (hr : r1 ≠ r2) (base : Fin n → Bool) :
    let F : Finset (Fin k) := univ.filter fun i =>
      ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u i) r = base r
  F.card ≤ 4 ∧
  qZ F.card * m ^ 2 ≤ ∑ i ∈ F, (u i r1 ^ 2 + u i r2 ^ 2) ∧ (F.card = 2 → (∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧
  (q0 (u i) r1 = q0 (u j) r1 ∨ q0 (u i) r2 = q0 (u j) r2)) →
  2 * m ^ 2 ≤ ∑ i ∈ F, (u i r1 ^ 2 + u i r2 ^ 2)) := by
 intro F; have zr := qy z2 z4
 let proj : Fin k → Bool × Bool := fun i => (q0 (u i) r1, q0 (u i) r2)
 have z3 : Set.InjOn proj (F : Set (Fin k)) := fun i hi j hj hp => zr (funext fun r =>
  if h1 : r = r1 then h1 ▸ cA Prod.fst hp
  else if h2 : r = r2 then h2 ▸ cA Prod.snd hp
  else ((mF.mp hi).2 r h1 h2).trans ((mF.mp hj).2 r h1 h2).symm)
 have zi : F.card ≤ 4 := by
  have h1 := (Finset.card_image_of_injOn z3).symm
  have h2 : (F.image proj).card ≤ Fintype.card (Bool × Bool) := card_le_univ _
  simp at h2; omega
 have z0 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
  (q0 (u i) r1 = q0 (u j) r1 → 2 * m ^ 2 ≤ u i r2 ^ 2 + u j r2 ^ 2) ∧
  (q0 (u i) r2 = q0 (u j) r2 → 2 * m ^ 2 ≤ u i r1 ^ 2 + u j r1 ^ 2) := by
  intro i hi j hj z6
  have z5 : ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u i) r = q0 (u j) r :=
   fun r h1 h2 => ((mF.mp hi).2 r h1 h2).trans ((mF.mp hj).2 r h1 h2).symm
  exact ⟨fun zv => q06 z2.le (fun r zj => if zk : r = r1 then zk ▸ zv else z5 r zk zj) (z4 i j z6),
   fun zu => q06 z2.le (fun r zk => if zj : r = r2 then zj ▸ zu else z5 r zk zj) (z4 i j z6)⟩
 refine ⟨zi, ?_, fun _ ⟨i, hi, j, hj, z6, zE⟩ => ?_⟩
 · have zh : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 ∨ F.card = 4 := by omega
   rcases zh with hc | hc | hc | hc | hc
   · rw [hc, qZ, zM]; exact sN fun _ _ => by positivity
   · rw [hc, qZ, zM]; exact sN fun _ _ => by positivity
   · rw [hc, qZ, oM]; rcases card_eq_two.mp hc with ⟨i, j, z6, z7⟩
     have hi : i ∈ F := (by simp [z7]); have hj : j ∈ F := (by simp [z7])
     have z5 : ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u i) r = q0 (u j) r :=
      fun r h1 h2 => ((mF.mp hi).2 r h1 h2).trans ((mF.mp hj).2 r h1 h2).symm
     rw [z7, sK z6]; linarith [(q1p hr z2.le z5 (z4 i j z6)).1]
   · rw [hc, qZ]
     have zg : ((univ : Finset (Bool × Bool)) \ F.image proj).card = 1 := by
      rw [Finset.card_sdiff_of_subset (sV _), Finset.card_image_of_injOn z3, hc]; simp
     rcases kV.mp zg with ⟨⟨c1, c2⟩, hceq⟩
     have z1 : ∀ p : Bool × Bool, p ≠ (c1, c2) → ∃ x ∈ F, proj x = p := fun p hp => by
      refine eI.mp ?_
      by_contra zq
      have : p ∈ (univ : Finset (Bool × Bool)) \ F.image proj := by simp [zq]
      rw [hceq, eS0] at this; exact hp this
     rcases z1 (!c1, !c2) (by cases c1 <;> simp) with ⟨i0, zw, zl⟩
     rcases z1 (!c1, c2) (by cases c1 <;> simp) with ⟨i1, zG, zp⟩
     rcases z1 (c1, !c2) (by cases c2 <;> simp) with ⟨i2, zF, zo⟩
     have zD : i0 ≠ i1 := fun h => by have := zl.symm.trans (h ▸ zp); cases c2 <;> simp at this
     have zC : i0 ≠ i2 := fun h => by have := zl.symm.trans (h ▸ zo); cases c1 <;> simp at this
     have zL : i1 ≠ i2 := fun h => by have := zp.symm.trans (h ▸ zo); cases c1 <;> simp at this
     have zI := (z0 i0 zw i1 zG zD).1 ((cA Prod.fst zl).trans (cA Prod.fst zp).symm)
     have zH := (z0 i0 zw i2 zF zC).2 ((cA Prod.snd zl).trans (cA Prod.snd zo).symm)
     have zb : ({i0, i1, i2} : Finset (Fin k)) ⊆ F := fun x hx => by
      simp only [kT, eS0] at hx; rcases hx with rfl | rfl | rfl <;> assumption
     have z9 := sO zb (f := fun x => u x r1 ^ 2 + u x r2 ^ 2) fun _ _ _ => by positivity
     rw [Finset.sum_insert (by simp [zD, zC]), sK zL] at z9; nlinarith [sQ (u i1 r1), sQ (u i2 r2)]
   · rw [hc]; change 8 * m ^ 2 ≤ _
     have zt : F.image proj = univ := kG _
      (by rw [Finset.card_image_of_injOn z3, hc, Fintype.card_prod, kA])
     have z1 : ∀ p : Bool × Bool, ∃ x ∈ F, proj x = p := fun p => eI.mp (by simp [zt])
     rcases z1 (false, false) with ⟨a, ha, zf⟩; rcases z1 (false, true) with ⟨b, hb, ze⟩
     rcases z1 (true, false) with ⟨c, hc', zd⟩; rcases z1 (true, true) with ⟨d, hd, zc⟩
     have zB : a ≠ b := fun h => by have := zf.symm.trans (h ▸ ze); simp at this
     have zz : a ≠ c := fun h => by have := zf.symm.trans (h ▸ zd); simp at this
     have zK : a ≠ d := fun h => by have := zf.symm.trans (h ▸ zc); simp at this
     have zJ : b ≠ c := fun h => by have := ze.symm.trans (h ▸ zd); simp at this
     have zy : b ≠ d := fun h => by have := ze.symm.trans (h ▸ zc); simp at this
     have zx : c ≠ d := fun h => by have := zd.symm.trans (h ▸ zc); simp at this
     have h1 := (z0 a ha b hb zB).1 ((cA Prod.fst zf).trans (cA Prod.fst ze).symm)
     have h2 := (z0 c hc' d hd zx).1 ((cA Prod.fst zd).trans (cA Prod.fst zc).symm)
     have h3 := (z0 a ha c hc' zz).2 ((cA Prod.snd zf).trans (cA Prod.snd zd).symm)
     have h4 := (z0 b hb d hd zy).2 ((cA Prod.snd ze).trans (cA Prod.snd zc).symm)
     have za : ({a, b, c, d} : Finset (Fin k)) ⊆ F := fun x hx => by
      simp only [kT, eS0] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
     have z8 := sO za (f := fun x => u x r1 ^ 2 + u x r2 ^ 2) fun _ _ _ => by positivity
     rw [Finset.sum_insert (by simp [zB, zz, zK]),
       Finset.sum_insert (by simp [zJ, zy]), sK zx] at z8
     linarith
 · have zn : ({i, j} : Finset (Fin k)) ⊆ F := fun x hx => by
    rcases kT.mp hx with rfl | hx'
    · exact hi
    · exact (eS0.mp hx') ▸ hj
   have zm := sO zn (f := fun x => u x r1 ^ 2 + u x r2 ^ 2) fun _ _ _ => by positivity
   rw [sK z6] at zm; rcases zE with zv | zu
   · nlinarith [(z0 i hi j hj z6).1 zv, sQ (u i r1), sQ (u j r1)]
   · nlinarith [(z0 i hi j hj z6).2 zu, sQ (u i r2), sQ (u j r2)]
private lemma q0M {n k : ℕ} (hn : 2 ≤ n) (u : Fin k → Euc n) {r1 r2 : Fin n} (hr : r1 ≠ r2) :
    let z0 : Finset (Fin n → Bool) :=
      univ.filter fun b => b r1 = false ∧ b r2 = false
    let z1 : (Fin n → Bool) → Finset (Fin k) := fun b =>
      univ.filter fun i => ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u i) r = b r
  z0.card = 2 ^ (n - 2) ∧
  (∑ b ∈ z0, ((z1 b).card : ℝ)) = (k : ℝ) ∧ (∑ b ∈ z0, ∑ i ∈ z1 b, (u i r1 ^ 2 + u i r2 ^ 2)) =
  ∑ i : Fin k, (u i r1 ^ 2 + u i r2 ^ 2) := by
 intro z0 z1
 have z3 : z0.card = 2 ^ (n - 2) := by
  let z6 : Bool × Bool × {b // b ∈ z0} ≃ (Fin n → Bool) :=
   { toFun := fun ⟨c1, c2, b⟩ => Function.update (Function.update b.1 r1 c1) r2 c2
     invFun := fun f => ⟨f r1, f r2, ⟨Function.update (Function.update f r1 false) r2 false,
       by simp [z0, hr]⟩⟩
     left_inv := fun ⟨c1, c2, ⟨b, hb⟩⟩ => by
      have hb' := (mF.mp hb).2
      refine Prod.ext (by simp [hr]) (Prod.ext (by simp)
       (Subtype.ext (funext fun r => ?_)))
      by_cases h2 : r = r2
      · subst h2; simp [hb'.2]
      · by_cases h1 : r = r1
        · subst h1; simp [h2, hb'.1]
        · simp [h1, h2]
     right_inv := fun f => funext fun r => by
      by_cases h2 : r = r2
      · subst h2; simp
      · by_cases h1 : r = r1
        · subst h1; simp [h2]
        · simp [h1, h2] }
  have hc := Fintype.card_congr z6
  simp only [Fintype.card_prod, kA, Fintype.card_coe, k9, fF] at hc
  have hp : 2 ^ n = 4 * 2 ^ (n - 2) := by
   have z5 : n = n - 2 + 2 := (by omega); conv_lhs => rw [z5]
   rw [pow_add]; ring
  omega
 have z2 : ∀ (g : Fin k → ℝ), ∑ b ∈ z0, ∑ i ∈ z1 b, g i = ∑ i : Fin k, g i := fun g => by
  calc ∑ b ∈ z0, ∑ i ∈ z1 b, g i
        = ∑ i : Fin k, ∑ b ∈ z0, if i ∈ z1 b then g i else 0 := by
         have h1 : ∀ b ∈ z0, (∑ i ∈ z1 b, g i) = ∑ i : Fin k, if i ∈ z1 b then g i else 0 :=
          fun b _ => by rw [← kJ]; congr 1; ext i; simp
         rw [sG rfl h1, sum_comm]
    _ = ∑ i : Fin k, g i := sG rfl fun i => by
        let bi := Function.update (Function.update (q0 (u i)) r1 false) r2 false
        rw [sum_eq_single bi]
        · have hi : i ∈ z1 bi := mF.mpr ⟨mU _, fun r h1 h2 => by simp [bi, h1, h2]⟩; simp [hi]
        · intro b hb z4; refine kH fun hi => z4 ?_
          have hb' := (mF.mp hb).2; have hi' := (mF.mp hi).2; funext r
          by_cases h2 : r = r2
          · subst h2; simp [bi, hb'.2]
          · by_cases h1 : r = r1
            · subst h1; simp [bi, h2, hb'.1]
            · simp [bi, h1, h2, hi' r h1 h2]
        · intro hn'; exact (hn' (by simp [z0, bi, hr])).elim
 refine ⟨z3, ?_, z2 _⟩
 simpa using z2 (fun _ => (1 : ℝ))
private lemma q0N {n k : ℕ} (hn : 2 ≤ n) {u : Fin k → Euc n} {m : ℝ}
  (z0 : 0 < m) (z2 : ∀ i j : Fin k, i ≠ j → m ≤ cubePairSep (u i) (u j))
  (α β : ℝ) (z1 : ∀ q : ℕ, q ≤ 4 → α * (q : ℝ) - β ≤ qZ q) {r1 r2 : Fin n} (hr : r1 ≠ r2) :
  (α * (k : ℝ) - β * (2 : ℝ) ^ (n - 2)) * m ^ 2 ≤ ∑ i : Fin k, (u i r1 ^ 2 + u i r2 ^ 2) := by
 rcases q0M hn u hr with ⟨z6, z5, hSw⟩
 set Bset : Finset (Fin n → Bool) := univ.filter fun b => b r1 = false ∧ b r2 = false
 set Fof : (Fin n → Bool) → Finset (Fin k) := fun b =>
  univ.filter fun i => ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u i) r = b r
 have z3 : ∑ b ∈ Bset, (α * ((Fof b).card : ℝ) - β) * m ^ 2 ≤
  ∑ b ∈ Bset, ∑ i ∈ Fof b, (u i r1 ^ 2 + u i r2 ^ 2) :=
  sL fun b _ => by have hl := qz z0 z2 hr b; exact lT (mR (z1 _ hl.1) (sQ m)) hl.2.1
 have z4 : ∑ b ∈ Bset, (α * ((Fof b).card : ℝ) - β) * m ^ 2 =
  (α * (k : ℝ) - β * (2 : ℝ) ^ (n - 2)) * m ^ 2 := by
  rw [← sum_mul, sSD, ← mK, z5, sC, z6, nU, Nat.cast_pow, kZ]; ring
 linarith
private lemma q12 {n k : ℕ} {u : Fin k → Euc n} (z2 : ∀ i : Fin k, ‖u i‖ = 1) :
    let z1 : Finset (Fin n × Fin n) := univ.filter fun p => p.1 ≠ p.2
    (z1.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) ∧
  (∑ p ∈ z1, ∑ i : Fin k, (u i p.1 ^ 2 + u i p.2 ^ 2)) = 2 * ((n : ℝ) - 1) * (k : ℝ) := by
 intro z1
 have z0 : (univ.filter fun p : Fin n × Fin n => ¬p.1 ≠ p.2) =
  univ.image (fun r : Fin n => (r, r)) := by ext ⟨a, b⟩; simp [eq_comm]
 have z3 : (z1.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h1 := k1 (s := (univ : Finset (Fin n × Fin n)))
   (fun p : Fin n × Fin n => p.1 ≠ p.2)
  rw [z0, fJ _ fun a b h => (Prod.mk.inj h).1] at h1; simp only [fC, fF, Fintype.card_prod] at h1
  have h2 : (z1.card : ℝ) + (n : ℝ) = (n : ℝ) * (n : ℝ) := (by exact_mod_cast h1); linarith
 refine ⟨z3, ?_⟩
 rw [sum_comm]
 have z5 : ∀ i : Fin k, ∑ p ∈ z1, (u i p.1 ^ 2 + u i p.2 ^ 2) = 2 * ((n : ℝ) - 1) := by
  intro i; have z4 : ∑ r : Fin n, u i r ^ 2 = 1 := (by rw [← q9, z2 i, oP])
  have z6 : ∑ p : Fin n × Fin n, (u i p.1 ^ 2 + u i p.2 ^ 2) = 2 * (n : ℝ) := by
   rw [Fintype.sum_prod_type]
   have h1 : ∀ a : Fin n, ∑ b : Fin n, (u i a ^ 2 + u i b ^ 2) = (n : ℝ) * u i a ^ 2 + 1 :=
    fun a => by simp [sAD, z4]
   simp only [h1, sAD, ← mK, z4, sC, fC, fF, nU]; ring
  have hdg : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => ¬p.1 ≠ p.2),
   (u i p.1 ^ 2 + u i p.2 ^ 2) = 2 := by
   rw [z0, kK fun a _ b _ h => (Prod.mk.inj h).1]
   have : ∀ r : Fin n, u i r ^ 2 + u i r ^ 2 = 2 * u i r ^ 2 := fun _ => by ring
   simp only [this, ← mK, z4, mO]
  have z7 := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin n × Fin n)))
   (fun p : Fin n × Fin n => p.1 ≠ p.2) (fun p => u i p.1 ^ 2 + u i p.2 ^ 2)
  change (∑ p ∈ z1, _) + _ = _ at z7; linarith
 simp only [z5, sC, fC, fF, nU]; ring
private lemma q0l {n k : ℕ} (hn : 2 ≤ n) {u : Fin k → Euc n}
  (z0 : ∀ i : Fin k, ‖u i‖ = 1) {m : ℝ} (z1 : 0 < m)
  (z4 : ∀ i j : Fin k, i ≠ j → m ≤ cubePairSep (u i) (u j))
  (α β : ℝ) (z2 : ∀ q : ℕ, q ≤ 4 → α * (q : ℝ) - β ≤ qZ q) :
  (n : ℝ) * (α * (k : ℝ) - β * (2 : ℝ) ^ (n - 2)) * m ^ 2 ≤ 2 * (k : ℝ) := by
 rcases q12 z0 with ⟨z6, z5⟩; set Pset : Finset (Fin n × Fin n) := univ.filter fun p => p.1 ≠ p.2
 have z3 : ∑ _p ∈ Pset, (α * (k : ℝ) - β * (2 : ℝ) ^ (n - 2)) * m ^ 2 ≤
  ∑ p ∈ Pset, ∑ i : Fin k, (u i p.1 ^ 2 + u i p.2 ^ 2) :=
  sL fun p hp => q0N hn z1 z4 α β z2 (mF.mp hp).2
 rw [sC, nU, z6, z5] at z3
 have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith
 nlinarith
private lemma q04 {n : ℕ} (hn : 1 ≤ n) {s1 s2 : Fin n → ℝ} (hs1 : iV s1) (hs2 : iV s2) :
  cubePairSep (cornerNormal s1) (cornerNormal s2) =
  (((univ.filter fun r : Fin n => s1 r ≠ s2 r).card : ℕ) : ℝ) / sqrt (n : ℝ) := by
 have z6 : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega); have z4 : 0 < sqrt (n : ℝ) := rP.mpr z6
 have z2 : ∀ r : Fin n, cornerNormal s1 r * cornerNormal s2 r < 0 ↔ s1 r ≠ s2 r := fun r => by
  rw [qj, qj]; have hq : 0 < 1 / (sqrt (n : ℝ) * sqrt (n : ℝ)) := (by positivity)
  rcases hs1 r with h1 | h1 <;> rcases hs2 r with h2 | h2 <;> rw [h1, h2]
  · have he : (1 / sqrt (n : ℝ)) * (1 / sqrt (n : ℝ)) = 1 / (sqrt (n : ℝ) * sqrt (n : ℝ)) := by
     ring
    rw [he]; exact ⟨fun hh => by linarith, fun hh => (hh rfl).elim⟩
  · have he : (1 / sqrt (n : ℝ)) * (-1 / sqrt (n : ℝ)) =
     -(1 / (sqrt (n : ℝ) * sqrt (n : ℝ))) := by ring
    rw [he]; exact ⟨fun _ => by norm_num, fun _ => by linarith⟩
  · have he : (-1 / sqrt (n : ℝ)) * (1 / sqrt (n : ℝ)) =
     -(1 / (sqrt (n : ℝ) * sqrt (n : ℝ))) := by ring
    rw [he]; exact ⟨fun _ => by norm_num, fun _ => by linarith⟩
  · have he : (-1 / sqrt (n : ℝ)) * (-1 / sqrt (n : ℝ)) =
     1 / (sqrt (n : ℝ) * sqrt (n : ℝ)) := by ring
    rw [he]; exact ⟨fun hh => by linarith, fun hh => (hh rfl).elim⟩
 have z1 : ∀ t : ℝ, qi (cornerNormal s1) (cornerNormal s2) t =
  min t (1 - t) * (((univ.filter fun r : Fin n => s1 r ≠ s2 r).card : ℕ) : ℝ) /
   sqrt (n : ℝ) := fun t => by
  unfold qi
  have z0 : ∀ r : Fin n, (if cornerNormal s1 r * cornerNormal s2 r < 0 then
    min (t * |cornerNormal s1 r|) ((1 - t) * |cornerNormal s2 r|) else 0) =
   if s1 r ≠ s2 r then min t (1 - t) * (1 / sqrt (n : ℝ)) else 0 := fun r => by
   by_cases z3 : s1 r ≠ s2 r
   · rw [kI ((z2 r).mpr z3), kI z3, qj, qj,
      abs_div, abs_div, q1C (hs1 r), q1C (hs2 r), aP z4,
      ← min_mul_of_nonneg _ _ (oD.mpr z4).le]
   · rw [kH (fun h => z3 ((z2 r).mp h)), kH z3]
  simp only [z0, ← kJ, sC, nU]; ring
 apply lA
 · refine (q0e _ _ _).mpr fun t _ => ?_
   rw [z1 t]
   have z5 : 2 * min t (1 - t) ≤ 1 := by linarith [mI t (1 - t), mJ t (1 - t)]
   set c : ℝ := ((univ.filter fun r : Fin n => s1 r ≠ s2 r).card : ℝ)
   have hc : 0 ≤ c / sqrt (n : ℝ) := dN (nW _) z4.le
   calc 2 * (min t (1 - t) * c / sqrt (n : ℝ)) = (2 * min t (1 - t)) * (c / sqrt (n : ℝ)) := by
         ring
     _ ≤ 1 * (c / sqrt (n : ℝ)) := mR z5 hc
     _ = c / sqrt (n : ℝ) := oM _
 · have h := qx (cornerNormal s1) (cornerNormal s2)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
   rw [z1 (1 / 2), show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num] at h
   have : 2 * (1 / 2 * ((univ.filter fun r => s1 r ≠ s2 r).card : ℝ) / sqrt (n : ℝ)) =
    ((univ.filter fun r => s1 r ≠ s2 r).card : ℝ) / sqrt (n : ℝ) := by ring
   linarith
private lemma q0f {n : ℕ} {u : Euc n} {b : Fin n → Bool}
  (hb : q0 u = b) (z0 : ∀ r : Fin n, |u r| = 1 / sqrt (n : ℝ)) :
  u = cornerNormal (fun r => q6 (b r)) := by
 ext r; rw [qj]; have z2 : (if 0 ≤ u r then true else false) = b r := k0 hb r
 by_cases h0 : 0 ≤ u r
 · have z3 : b r = true := by simpa [h0] using z2.symm
   have z1 : u r = 1 / sqrt (n : ℝ) := by have := z0 r; rwa [aG h0] at this
   simp [z3, q6, z1]
 · have z4 : b r = false := by simpa [h0] using z2.symm
   have z1 : u r = -(1 / sqrt (n : ℝ)) := by
    have := z0 r; rw [aO (lO h0)] at this; linarith
   simp [z4, q6, z1, neg_div]
private lemma q0S {n : ℕ} (hn : 2 ≤ n) : jammingDepth (uH n) 2 = 1 ∧ ∀ u : Fin 2 → Euc n,
  IsOptimalHoleConfig (uH n) u ↔ iK (u 0) ∧ u 1 = -u 0 := by
 have zb : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega); have z8 : 0 < sqrt (n : ℝ) := rP.mpr zb
 have hB := q1 (qb (show 1 ≤ n by omega)).1; have z7 := q0d (n := n) (by omega)
 have zc : diam (uH n) = 2 := by
  apply lA
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy => ?_
    rw [dE]
    linarith [norm_sub_le x y, show ‖x‖ ≤ 1 by simpa using mCB.mp (z7 hx),
     show ‖y‖ ≤ 1 by simpa using mCB.mp (z7 hy)]
  · let s1 : Fin n → ℝ := fun _ => 1
    have zh : iV s1 := fun _ => oI rfl
    have zr : -cornerNormal s1 ∈ uH n := by
     have : -cornerNormal s1 = cornerNormal (fun _ => -1) := by
      ext r; simp [cornerNormal, s1, neg_div]
     rw [this]; exact qk (by omega) (fun _ => oR rfl)
    have hd := dist_le_diam_of_mem hB.1.isBounded (qk (by omega) zh) zr
    have h2 : dist (cornerNormal s1) (-cornerNormal s1) = 2 := by
     rw [dE, sub_neg_eq_add, ← two_smul ℝ, nS, qH (by omega) zh, nA]; norm_num
    linarith
 have zm : jammingDepth (uH n) 2 = 1 := by rw [q0c hn hB, zc]; norm_num
 refine ⟨zm, fun u => ?_⟩
 rw [IsOptimalHoleConfig, zm]; change iA (uH n) u 1 ↔ _; rw [q7 hn kP u 1]
 constructor
 · rintro ⟨_, hu, ze⟩
   have h01 : sqrt (n : ℝ) ≤ cubePairSep (u 0) (u 1) := by
    simpa using ze 0 1 (fun h => by simpa using cA Fin.val h)
   have hhm : cubePairSep (u 0) (u 1) ≤ ∑ r : Fin n, hm |u 0 r| |u 1 r| :=
    (q0e _ _ _).mpr fun t _ => by
     unfold qi; rw [mK]
     refine sL fun r _ => ?_
     split_ifs
     · exact q0u (aN _) (aN _)
     · simpa using q0k (aN (u 0 r)) (aN (u 1 r))
   have zy : ∑ r : Fin n, hm |u 0 r| |u 1 r| ≤
    ((∑ r : Fin n, |u 0 r|) + (∑ r : Fin n, |u 1 r|)) / 2 := by
    rw [← sAD, fD]; exact sL fun _ _ => q16 (aN _) (aN _)
   have z5 : ∀ w : Euc n, ‖w‖ = 1 → (∑ r : Fin n, |w r|) ≤ sqrt (n : ℝ) ∧
     ((∑ r : Fin n, |w r|) = sqrt (n : ℝ) → ∀ r : Fin n, |w r| = 1 / sqrt (n : ℝ)) := by
    intro w hw; have zp : ∑ r : Fin n, w r ^ 2 = 1 := (by rw [← q9, hw, oP])
    have zu : ∑ r : Fin n, (|w r| - 1 / sqrt (n : ℝ)) ^ 2 =
     2 - (2 / sqrt (n : ℝ)) * ∑ r : Fin n, |w r| := by
     have : ∀ r : Fin n, (|w r| - 1 / sqrt (n : ℝ)) ^ 2 =
      w r ^ 2 - (2 / sqrt (n : ℝ)) * |w r| + 1 / (n : ℝ) := fun r => by
      have h1 : |w r| ^ 2 = w r ^ 2 := sA _
      have h2 : (1 / sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by rw [vP, sS zb.le, oP]
      calc (|w r| - 1 / sqrt (n : ℝ)) ^ 2
            = |w r| ^ 2 - 2 * |w r| * (1 / sqrt (n : ℝ)) + (1 / sqrt (n : ℝ)) ^ 2 := sub_sq _ _
        _ = w r ^ 2 - 2 / sqrt (n : ℝ) * |w r| + 1 / (n : ℝ) := by rw [h1, h2]; ring
     simp only [this, sAD, sSD, ← mK, zp, sC, fC, fF, nU]; field_simp [zb.ne']; ring
    have hnn : 0 ≤ ∑ r : Fin n, (|w r| - 1 / sqrt (n : ℝ)) ^ 2 := sN fun _ _ => sQ _
    have zt : ∑ r : Fin n, |w r| ≤ sqrt (n : ℝ) := by
     have : (2 * ∑ r : Fin n, |w r|) / sqrt (n : ℝ) ≤ 2 := by rw [← div_mul_eq_mul_div]; linarith
     linarith [(dI z8).mp this]
    refine ⟨zt, fun zx r => ?_⟩
    have hz : ∑ i : Fin n, (|w i| - 1 / sqrt (n : ℝ)) ^ 2 = 0 := by rw [zu, zx, mD _ z8.ne', sB]
    linarith [sq_eq_zero_iff.mp ((k6 fun _ _ => sQ _).mp
     hz r (mU r))]
   have z1 := (z5 (u 0) (hu 0)).2 (by linarith [(z5 (u 0) (hu 0)).1, (z5 (u 1) (hu 1)).1])
   have z4 := (z5 (u 1) (hu 1)).2 (by linarith [(z5 (u 0) (hu 0)).1, (z5 (u 1) (hu 1)).1])
   refine ⟨⟨_, qC _, q0f rfl z1⟩, ?_⟩
   rcases qr (u 0) (u 1) with ⟨t, _, zq⟩
   have z0 : ∀ r : Fin n, u 0 r * u 1 r < 0 := fun r0 => by
    by_contra zw
    have z6 : ∀ r : Fin n,
     2 * (if u 0 r * u 1 r < 0 then min (t * |u 0 r|) ((1 - t) * |u 1 r|) else 0) ≤
     if r = r0 then 0 else 1 / sqrt (n : ℝ) := fun r => by
     by_cases zi : r = r0
     · subst zi; simp [kH zw]
     · simp only [kH zi]; split_ifs
       · have h1 := q0u (t := t) (aN (u 0 r)) (aN (u 1 r))
         have h2 := q16 (aN (u 0 r)) (aN (u 1 r)); rw [z1 r, z4 r] at h1 h2 ⊢; linarith
       · rw [m0]; exact dN zero_le_one z8.le
    have z2 := sL fun r (_ : r ∈ univ) => z6 r; rw [← mK] at z2
    change 2 * qi (u 0) (u 1) t ≤ _ at z2; rw [← aE univ _ (mU r0)] at z2
    have z9 : ∑ r ∈ univ.erase r0, (if r = r0 then (0 : ℝ) else 1 / sqrt (n : ℝ)) =
     ((n : ℝ) - 1) / sqrt (n : ℝ) := by
     have : ∑ r ∈ univ.erase r0, (if r = r0 then (0 : ℝ) else 1 / sqrt (n : ℝ)) =
      ∑ _r ∈ univ.erase r0, (1 / sqrt (n : ℝ)) :=
      sG rfl fun r hr => kH (nR hr)
     rw [this, sC, cE (mU r0), fC, fF, nU, nB (by omega), nO, mul_one_div]
    simp only [↓reduceIte, zA, z9] at z2
    have zk : ((n : ℝ) - 1) / sqrt (n : ℝ) < sqrt (n : ℝ) := by
     rw [div_lt_iff₀ z8, ← sq, sS zb.le]; linarith
    linarith
   ext r
   have zf := z0 r; have zo := z1 r; have zn := z4 r
   rcases k7 (show u 0 r ≠ 0 from fun h => by simp [h] at zf) with zk | zv
   · rw [aO zk] at zo; rw [aP (show 0 < u 1 r by nlinarith)] at zn; simp; linarith
   · rw [aP zv] at zo; rw [aO (show u 1 r < 0 by nlinarith)] at zn; simp; linarith
 · rintro ⟨⟨s, hs, zd⟩, hu1⟩; rw [zd] at hu1
   have zj : -cornerNormal s = cornerNormal (fun r => -s r) := by
    ext r; simp [cornerNormal, neg_div]
   have za : iV (fun r => -s r) := fun r => by
    rcases hs r with h | h <;> [exact oR (by simp [h]); exact oI (by simp [h])]
   have z3 : ∀ (a b : Fin n → ℝ), iV a → (∀ r, b r = -a r) →
    cubePairSep (cornerNormal a) (cornerNormal b) = sqrt (n : ℝ) := fun a b ha hb => by
    have zg : iV b := fun r => by
     rw [hb r]; rcases ha r with h | h <;> [exact oR (by simp [h]); exact oI (by simp [h])]
    rw [q04 (by omega) ha zg]
    have hf : (univ.filter fun r : Fin n => a r ≠ b r) = univ :=
     Finset.eq_univ_of_forall fun r => mF.mpr ⟨mU r, by
      rw [hb r]; rcases ha r with h | h <;> rw [h] <;> norm_num⟩
    rw [hf, fC, fF, div_eq_iff z8.ne', mS zb.le]
   refine ⟨one_pos, fun i => by
    fin_cases i <;> simp [zd, hu1, qH (by omega) hs], fun i j zl => ?_⟩
   fin_cases i <;> fin_cases j
   · exact (zl rfl).elim
   · change sqrt (n : ℝ) * 1 ≤ cubePairSep (u 0) (u 1)
     rw [mO, zd, hu1, zj]; exact (z3 s (fun r => -s r) hs fun _ => rfl).ge
   · change sqrt (n : ℝ) * 1 ≤ cubePairSep (u 1) (u 0); rw [mO, zd, hu1, zj]
     exact (z3 (fun r => -s r) s za fun _ => (neg_neg _).symm).ge
   · exact (zl rfl).elim
private lemma q0g {n : ℕ} (b : Fin n → Bool) (r0 : Fin n) : (∏ r : Fin n,
  q6 (Function.update b r0 (!b r0) r)) =
  -(∏ r : Fin n, q6 (b r)) := by
 rw [← Finset.mul_prod_erase univ _ (mU r0),
  ← Finset.mul_prod_erase univ (fun r => q6 (b r)) (mU r0)]
 have z0 : ∏ r ∈ univ.erase r0, q6 (Function.update b r0 (!b r0) r) = ∏ r ∈ univ.erase r0,
   q6 (b r) :=
  prod_congr rfl fun r hr => by simp [nR hr]
 rw [z0, uS]; cases b r0 <;> simp [q6]
private lemma q0o {n : ℕ} (b : Fin n → Bool) :
  (∏ r : Fin n, q6 (b r)) = 1 ∨ (∏ r : Fin n, q6 (b r)) = -1 := by
 have : ∀ S : Finset (Fin n), (∏ r ∈ S, q6 (b r)) = 1 ∨ (∏ r ∈ S, q6 (b r)) = -1 := fun S =>
  Finset.induction_on S (oI (by simp)) fun a s z0 ih => by
    rw [Finset.prod_insert z0]
    have h1 : q6 (b a) = 1 ∨ q6 (b a) = -1 := by cases b a <;> simp [q6]
    rcases h1 with ha1 | ha1 <;> rcases ih with hs1 | hs1 <;> rw [ha1, hs1] <;> norm_num
 exact this univ
private lemma q1l {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (hp : p = 1 ∨ p = -1) :
  (univ.filter fun b : Fin n → Bool => (∏ r : Fin n, q6 (b r)) = p).card = 2 ^ (n - 1) := by
 let r0 : Fin n := ⟨0, hn⟩
 let z0 : (Fin n → Bool) → (Fin n → Bool) := fun b => Function.update b r0 (!b r0)
 have z1 : ∀ b, z0 (z0 b) = b := fun b => funext fun r => by
  by_cases hr : r = r0 <;> [subst hr; skip] <;> simp [z0, *]
 let A := univ.filter fun b : Fin n → Bool => (∏ r : Fin n, q6 (b r)) = p
 let B := univ.filter fun b : Fin n → Bool => ¬((∏ r : Fin n, q6 (b r)) = p)
 have z5 : A.card = B.card := Finset.card_bij (fun b _ => z0 b) (fun b hb => by
   simp only [B, mF, mU, true_and, z0, q0g, (mF.mp hb).2]
   rcases hp with rfl | rfl <;> norm_num)
  (fun b1 _ b2 _ h => by rw [← z1 b1, ← z1 b2, h])
  (fun b hb => by
   have hne := (mF.mp hb).2
   have z2 : (∏ r, q6 (b r)) = -p := by
    rcases hp with rfl | rfl <;> rcases q0o b with h | h <;> simp_all
   exact ⟨z0 b, by simp [A, z0, q0g, z2], z1 b⟩)
 have z3 : A.card + B.card = 2 ^ n := by
  have hc := k1 (s := (univ : Finset (Fin n → Bool)))
   (fun b : Fin n → Bool => (∏ r : Fin n, q6 (b r)) = p)
  rw [fC, k9, fF, kA] at hc; exact hc
 have z4 : 2 ^ n = 2 * 2 ^ (n - 1) := by
  have z6 : n = n - 1 + 1 := (by omega); conv_lhs => rw [z6]
  rw [pow_add]; ring
 have h2 : A.card + A.card = 2 * 2 ^ (n - 1) := by rw [← z4, ← z3, z5]
 exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by linarith)
private lemma q0V {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) (z9 : S.card = 2 ^ (n - 1))
  (z5 : ∀ b ∈ S, ∀ r : Fin n, Function.update b r (!b r) ∉ S) :
  ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ b ∈ S, (∏ r : Fin n, q6 (b r)) = p := by
 let r0 : Fin n := ⟨0, hn⟩
 let z0 : (Fin n → Bool) → (Fin n → Bool) := fun b => Function.update b r0 (!b r0)
 have z4 : ∀ b, z0 (z0 b) = b := fun b => funext fun r => by
  by_cases hr : r = r0 <;> [subst hr; skip] <;> simp [z0, *]
 have z8 : Disjoint S (S.image z0) := Finset.disjoint_left.mpr fun _ hb zk => by
  rcases eI.mp zk with ⟨b', hb', rfl⟩; exact z5 b' hb' r0 hb
 have z3 : S ∪ S.image z0 = univ := kG _ (by
  rw [Finset.card_union_of_disjoint z8, fJ S fun a b h => by rw [← z4 a, ← z4 b, h], z9]
  have zi : n = n - 1 + 1 := (by omega); simp only [k9, fF, kA]
  conv_rhs => rw [zi]
  rw [pow_add]; ring)
 have z1 : ∀ b, b ∉ S → z0 b ∈ S := fun b hb => by
  have : b ∈ S ∪ S.image z0 := (by simp [z3]); rcases mem_union.mp this with h | h
  · exact (hb h).elim
  · rcases eI.mp h with ⟨b', hb', ze⟩; rwa [← ze, z4]
 have z2 : ∀ (b : Fin n → Bool) (r : Fin n), Function.update b r (!b r) ∈ S ↔ b ∉ S := fun b r => by
  refine ⟨fun zh hb => z5 b hb r zh, fun hb => ?_⟩
  by_cases zg : r = r0
  · subst zg; exact z1 b hb
  · let c := Function.update (z0 b) r (!z0 b r)
    have hfc := z1 c (z5 (z0 b) (z1 b hb) r)
    have ze : z0 c = Function.update b r (!b r) := funext fun i => by
     by_cases zd : i = r0
     · subst zd; simp [z0, c, Ne.symm zg]
     · by_cases za : i = r
       · subst za; simp [z0, c, zd]
       · simp [z0, c, zd, za]
    rwa [← ze]
 let b0 : Fin n → Bool := fun _ => true
 let p : ℝ := if b0 ∈ S then 1 else -1
 have hp : p = 1 ∨ p = -1 := by simp only [p]; split_ifs <;> [exact oI rfl; exact oR rfl]
 refine ⟨p, hp, ?_⟩
 have zb : ∀ (d : ℕ) (b : Fin n → Bool), (univ.filter fun r => b r = false).card = d →
  (b ∈ S ↔ (∏ r : Fin n, q6 (b r)) = p) := by
  intro d; induction d with
  | zero =>
   intro b hd
   have zf : b = b0 := funext fun r => by
    cases h : b r
    · exfalso
      have : r ∈ univ.filter (fun i => b i = false) := by simp [h]
      rw [card_eq_zero.mp hd] at this; simp at this
    · rfl
   subst zf; have zc : (∏ r : Fin n, q6 (b0 r)) = 1 := (by simp [b0, q6])
   rw [zc]; simp only [p]; split_ifs with h
   · simp [h]
   · constructor
     · exact fun hm => False.elim (h hm)
     · norm_num
  | succ d ih =>
   intro b hd
   obtain ⟨r, hr⟩ := card_pos.mp (show 0 < (univ.filter fun i => b i = false).card by omega)
   have zj : b r = false := (mF.mp hr).2
   let b' := Function.update b r true
   have g4 : Function.update b r (!b r) = b' := by simp [b', zj]
   have g3 : (univ.filter fun i => b' i = false).card = d := by
    have : (univ.filter fun i => b' i = false) = (univ.filter fun i => b i = false).erase r := by
     ext i; by_cases za : i = r <;> [subst za; skip] <;> simp [b', *]
    rw [this, cE hr, hd]; simp
   have z7 : b' ∈ S ↔ b ∉ S := g4 ▸ z2 b r
   have zc : (∏ i : Fin n, q6 (b' i)) = -(∏ i : Fin n, q6 (b i)) := by rw [← g4, q0g]
   have z6 := ih b' g3; rw [z7, zc] at z6
   rcases hp with hpe | hpe <;> rcases q0o b with h1 | h1 <;> rw [hpe, h1] at z6 ⊢
   · exact ⟨fun _ => rfl, fun _ => by by_contra hb; have := z6.mp hb; norm_num at this⟩
   · exact ⟨fun hb => False.elim (z6.mpr (by norm_num) hb), fun hh => by norm_num at hh⟩
   · exact ⟨fun hb => False.elim (z6.mpr (by norm_num) hb), fun hh => by norm_num at hh⟩
   · exact ⟨fun _ => rfl, fun _ => by by_contra hb; have := z6.mp hb; norm_num at this⟩
 exact fun b hb => (zb _ b rfl).mp hb
private lemma q0h {n : ℕ} (hn : 2 ≤ n) : jammingDepth (uH n) (2 ^ (n - 1)) = 2 / (n : ℝ) ∧
  ∀ u : Fin (2 ^ (n - 1)) → Euc n, IsOptimalHoleConfig (uH n) u ↔ fI u ∧
  ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i, iQ p (u i) := by
 have za : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega); have zn : 0 < sqrt (n : ℝ) := rP.mpr za
 have zG : 2 ≤ 2 ^ (n - 1) :=
  lT (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
 have hB := q1 (qb (show 1 ≤ n by omega)).1
 have ze : ((2 ^ (n - 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (n - 2) := by
  have : n - 1 = (n - 2) + 1 := (by omega); push_cast; rw [this, pow_add]; ring
 have zR : ∀ (u : Fin (2 ^ (n - 1)) → Euc n) (d : ℝ),
  iA (uH n) u d → d ≤ 2 / (n : ℝ) := fun u d zl => by
  have h := (q7 hn zG u d).mp zl
  have zC := q0l hn h.2.1 (mP zn h.1) h.2.2 1 1 (fun q hq => by simpa using qW q hq)
  rw [ze, wP, sS za.le] at zC; have hp2 : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := (by positivity)
  have hnd : (n : ℝ) ^ 2 * d ^ 2 ≤ 4 := by nlinarith only [zC, hp2]
  have zW : d ^ 2 ≤ (2 / (n : ℝ)) ^ 2 := by rw [vP, lD (sP za)]; linarith only [hnd]
  nlinarith only [zW, h.1, show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity]
 have z2 : ∀ p : ℝ, (p = 1 ∨ p = -1) → ∀ u : Fin (2 ^ (n - 1)) → Euc n, fI u → (∀ i, iQ p (u i)) →
  iA (uH n) u (2 / (n : ℝ)) := by
  intro p hp u zb z9
  refine (q7 hn zG u (2 / (n : ℝ))).mpr ⟨by positivity, fun i => by
    rcases z9 i with ⟨s, hs, _, hi⟩; rw [hi]; exact qH (by omega) hs,
   fun i j z6 => ?_⟩
  rcases z9 i with ⟨s1, hs1, hp1, h₁⟩; rcases z9 j with ⟨s2, hs2, hp₂, h₂⟩
  rw [h₁, h₂, q04 (by omega) hs1 hs2]
  let D := univ.filter fun r : Fin n => s1 r ≠ s2 r
  have zE : D.Nonempty := by
   by_contra zK
   have zD : s1 = s2 := funext fun r => by
    by_contra zz
    have : r ∈ D := (by simp [D, zz]); simp [Finset.not_nonempty_iff_eq_empty.mp zK] at this
   exact z6 (zb (by rw [h₁, h₂, zD]))
  have zk : 2 ≤ D.card := by
   by_contra zT
   rcases kV.mp (show D.card = 1 by have := zE.card_pos; omega) with ⟨r0, hr0⟩
   have zt : (∏ r : Fin n, s1 r) = -(∏ r : Fin n, s2 r) := by
    rw [← Finset.mul_prod_erase univ _ (mU r0), ← Finset.mul_prod_erase univ s2 (mU r0)]
    have zr : ∏ r ∈ univ.erase r0, s1 r = ∏ r ∈ univ.erase r0, s2 r :=
     prod_congr rfl fun r hr => by
      by_contra zz
      have : r ∈ D := (by simp [D, zz]); rw [hr0, eS0] at this; exact (nR hr) this
    have h0 : s1 r0 = -s2 r0 := by
     have zz : s1 r0 ≠ s2 r0 := (mF.mp (show r0 ∈ D by simp [hr0])).2
     rcases hs1 r0 with h | h <;> rcases hs2 r0 with h' | h' <;> simp_all
    rw [zr, h0, neg_mul]
   rw [hp1, hp₂] at zt; rcases hp with rfl | rfl <;> linarith
  have zV : sqrt (n : ℝ) * (2 / (n : ℝ)) = 2 / sqrt (n : ℝ) := by
   rw [eQ zn.ne']
   calc sqrt (n : ℝ) * (2 / (n : ℝ)) * sqrt (n : ℝ)
         = sqrt (n : ℝ) ^ 2 * (2 / (n : ℝ)) := by ring
     _ = 2 := by rw [sS za.le]; field_simp [za.ne']
  rw [zV]; exact dR (by exact_mod_cast zk) zn.le
 have zx : jammingDepth (uH n) (2 ^ (n - 1)) = 2 / (n : ℝ) := by
  apply lA (qm (by positivity) zR)
  let A := univ.filter fun b : Fin n → Bool => (∏ r : Fin n, q6 (b r)) = 1
  let e : Fin (2 ^ (n - 1)) ≃ {b // b ∈ A} := (k8 (by
    rw [Fintype.card_coe]; exact q1l (show 1 ≤ n by omega) 1 (oI rfl))).symm
  let u : Fin (2 ^ (n - 1)) → Euc n := fun i => cornerNormal (fun r => q6 ((e i).1 r))
  have zb : fI u := fun i j h => e.injective (Subtype.ext (funext fun r => by
   have hs := (div_left_inj' zn.ne').mp (cA (fun x : Euc n => x r) h)
   cases h1 : (e i).1 r <;> cases h2 : (e j).1 r <;> simp [h1, h2, q6] at hs ⊢ <;> linarith))
  exact qe (by omega) hB.1 (z2 1 (oI rfl) u zb fun i =>
    ⟨_, qC _, (mF.mp (e i).2).2, rfl⟩)
 refine ⟨zx, fun u => ?_⟩
 rw [IsOptimalHoleConfig, zx]
 refine ⟨fun zl => ?_, fun ⟨zb, p, hp, z9⟩ => z2 p hp u zb z9⟩
 have h := (q7 hn zG u (2 / (n : ℝ))).mp zl
 let m : ℝ := 2 / sqrt (n : ℝ)
 have zv : sqrt (n : ℝ) * (2 / (n : ℝ)) = m := by
  simp only [m]; rw [eQ zn.ne']
  calc sqrt (n : ℝ) * (2 / (n : ℝ)) * sqrt (n : ℝ)
        = sqrt (n : ℝ) ^ 2 * (2 / (n : ℝ)) := by ring
    _ = 2 := by rw [sS za.le]; field_simp [za.ne']
 have z0 : 0 < m := by positivity
 have zF : m ^ 2 = 4 / (n : ℝ) := by simp only [m, vP, sS za.le]; norm_num
 have z5 : ∀ i j : Fin (2 ^ (n - 1)), i ≠ j → m ≤ cubePairSep (u i) (u j) :=
  fun i j z6 => zv ▸ h.2.2 i j z6
 have z7 := qy z0 z5
 have z1 : ∀ (r1 r2 : Fin n), r1 ≠ r2 → ∀ b0 : Fin n → Bool,
  let F : Finset (Fin (2 ^ (n - 1))) := univ.filter fun i =>
   ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u i) r = b0 r
  ((F.card : ℝ) - 1) * m ^ 2 = ∑ i ∈ F, (u i r1 ^ 2 + u i r2 ^ 2) := by
  intro r1 r2 hr b0; rcases q12 h.2.1 with ⟨y0, zZ⟩
  set Pset : Finset (Fin n × Fin n) := univ.filter fun p => p.1 ≠ p.2
  have zu : ∀ p ∈ Pset, 0 ≤ (∑ i, (u i p.1 ^ 2 + u i p.2 ^ 2)) -
   (2 : ℝ) ^ (n - 2) * m ^ 2 := fun p hp => by
   have h4 := q0N hn z0 z5 1 1 (fun q hq => by simpa using qW q hq) (mF.mp hp).2
   rw [ze] at h4; linarith
  have zf : ∑ p ∈ Pset, ((∑ i, (u i p.1 ^ 2 + u i p.2 ^ 2)) - (2 : ℝ) ^ (n - 2) * m ^ 2) = 0 := by
   rw [sSD, zZ, sC, nU, y0, ze, zF]; field_simp [za.ne']; ring
  have zp : ∑ i, (u i r1 ^ 2 + u i r2 ^ 2) = (2 : ℝ) ^ (n - 2) * m ^ 2 := by
   linarith [(k6 zu).mp zf (r1, r2) (mF.mpr ⟨mU _, hr⟩)]
  rcases q0M hn u hr with ⟨y1, zY, zX⟩
  set Bset : Finset (Fin n → Bool) := univ.filter fun b => b r1 = false ∧ b r2 = false
  set Fof : (Fin n → Bool) → Finset (Fin (2 ^ (n - 1))) := fun b =>
   univ.filter fun i => ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u i) r = b r
  have zy : ∀ b ∈ Bset, 0 ≤ (∑ i ∈ Fof b, (u i r1 ^ 2 + u i r2 ^ 2)) -
   (((Fof b).card : ℝ) - 1) * m ^ 2 := fun b _ => by
   have hl := qz z0 z5 hr b; linarith [hl.2.1, mR (qW _ hl.1) (sQ m)]
  have zg : ∑ b ∈ Bset, ((∑ i ∈ Fof b, (u i r1 ^ 2 + u i r2 ^ 2)) -
   (((Fof b).card : ℝ) - 1) * m ^ 2) = 0 := by
   have zO : (Bset.card : ℝ) = (2 : ℝ) ^ (n - 2) := by rw [y1]; norm_cast
   rw [sSD, zX, zp, ← sum_mul, sSD, zY, ze, sC, nU, zO]; ring
  let b1 := Function.update (Function.update b0 r1 false) r2 false
  have h1 := (k6 zy).mp zg b1 (by simp [Bset, b1, hr])
  have zm : Fof b0 = Fof b1 := by
   ext i; simp only [Fof, mF, mU, true_and]
   exact ⟨fun hi r h1' h2' => by simp [b1, h1', h2', hi r h1' h2'],
    fun hi r h1' h2' => by simpa [b1, h1', h2'] using hi r h1' h2'⟩
  change (((Fof b0).card : ℝ) - 1) * m ^ 2 = ∑ i ∈ Fof b0, (u i r1 ^ 2 + u i r2 ^ 2)
  rw [zm]; linarith
 let S : Finset (Fin n → Bool) := univ.image fun i => q0 (u i)
 have zd : S.card = 2 ^ (n - 1) := by rw [fJ _ z7]; simp
 have zH : ∀ b ∈ S, ∀ r : Fin n, Function.update b r (!b r) ∉ S := fun b hb r1 zP => by
  rcases eI.mp hb with ⟨i, _, zL⟩; rcases eI.mp zP with ⟨j, _, zo⟩
  have z6 : i ≠ j := fun he => by have := k0 (zL.symm.trans (he ▸ zo)) r1; simp at this
  obtain ⟨r2, hr⟩ : ∃ r2 : Fin n, r1 ≠ r2 := if h0 : r1 = ⟨0, by omega⟩ then
    ⟨⟨1, by omega⟩, fun he => by simpa [h0] using cA Fin.val he⟩
   else ⟨⟨0, by omega⟩, h0⟩
  have z4 := z1 r1 r2 hr b; have z3 := qz z0 z5 hr b
  set F : Finset (Fin (2 ^ (n - 1))) := univ.filter fun x =>
   ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u x) r = b r
  have zB : i ∈ F := mF.mpr ⟨mU _, fun r _ _ => by rw [zL]⟩
  have zw : j ∈ F := mF.mpr ⟨mU _, fun r h1 _ => by
   rw [zo, uN h1]⟩
  have zI : 2 ≤ F.card := by
   have zU := card_le_card (s := ({i, j} : Finset _)) (t := F) fun x hx => by
    rcases kT.mp hx with rfl | hx'
    · exact zB
    · exact (eS0.mp hx') ▸ zw
   rwa [card_pair z6] at zU
  have zS : 0 < m ^ 2 := sP z0
  have zJ : qZ F.card = (F.card : ℝ) - 1 := by nlinarith only [z4, zS, qW F.card z3.1, z3.2.1]
  have zk : F.card = 2 := by rcases (q0K F.card z3.1).mp zJ with h1 | h2 <;> omega
  have h2m := z3.2.2 zk ⟨i, zB, j, zw, z6, oR (by rw [zL, zo, uN hr.symm])⟩
  dsimp only at z4; rw [zk] at z4; norm_num at z4; nlinarith only [z4, zS, h2m]
 rcases q0V (by omega) S zd zH with ⟨p, hp, zi⟩
 have zN : S = univ.filter (fun b => (∏ r, q6 (b r)) = p) := kL
   (fun b hb => mF.mpr ⟨mU _, zi b hb⟩)
   (by rw [q1l (by omega) p hp, zd])
 refine ⟨fun i j z6 => z7 (cA q0 z6), p, hp, fun i => ?_⟩
 have z8 : (∏ r, q6 (q0 (u i) r)) = p := zi _ (mem_image_of_mem _ (mU i))
 have zh : ∀ r1 r2 : Fin n, r1 ≠ r2 → |u i r1| = |u i r2| := fun r1 r2 hr => by
  let b1 := Function.update (q0 (u i)) r1 (!q0 (u i) r1)
  let b2 := Function.update b1 r2 (!b1 r2)
  have g3 : b2 ∈ S := by rw [zN]; simp [b2, b1, q0g, z8]
  rcases eI.mp g3 with ⟨j, _, zo⟩
  have z6 : i ≠ j := fun he => by have := k0 (he ▸ zo) r1; simp [b2, b1, hr] at this
  have z4 := z1 r1 r2 hr (q0 (u i)); have z3 := qz z0 z5 hr (q0 (u i))
  set F : Finset (Fin (2 ^ (n - 1))) := univ.filter fun x =>
   ∀ r : Fin n, r ≠ r1 → r ≠ r2 → q0 (u x) r = q0 (u i) r
  have zB : i ∈ F := mF.mpr ⟨mU _, fun _ _ _ => rfl⟩
  have zw : j ∈ F := mF.mpr ⟨mU _, fun r h1 h2 => by
   rw [zo]; simp [b2, b1, h1, h2]⟩
  have zq : ({i, j} : Finset _) ⊆ F := fun x hx => by
   rcases kT.mp hx with rfl | hx'
   · exact zB
   · exact (eS0.mp hx') ▸ zw
  have zI : 2 ≤ F.card := by have := card_le_card zq; rwa [card_pair z6] at this
  have zS : 0 < m ^ 2 := sP z0
  have zJ : qZ F.card = (F.card : ℝ) - 1 := by nlinarith only [z4, zS, qW F.card z3.1, z3.2.1]
  have zk : F.card = 2 := by rcases (q0K F.card z3.1).mp zJ with h1 | h2 <;> omega
  have zm : F = {i, j} := (kL zq (by rw [zk, card_pair z6])).symm
  dsimp only at z4; rw [zk, zm, sK z6] at z4; norm_num at z4
  exact ((q1p hr z0.le (fun r h1 h2 => ((mF.mp zw).2 r h1 h2).symm)
   (z5 i j z6)).2 (by linarith)).2.2
 have zc : ∀ r : Fin n, |u i r| = 1 / sqrt (n : ℝ) := fun r => by
  have zj : ∀ r' : Fin n, u i r' ^ 2 = u i r ^ 2 := fun r' => if hrr : r' = r then hrr ▸ rfl
   else by rw [← sA (u i r'), ← sA (u i r), zh r' r hrr]
  have zQ : ∑ r' : Fin n, u i r' ^ 2 = 1 := by rw [← q9, h.2.1 i, oP]
  simp only [zj, sC, fC, fF, nU] at zQ
  have h1 : |u i r| ^ 2 = (1 / sqrt (n : ℝ)) ^ 2 := by
   rw [sA, vP, sS za.le, oP, eQ za.ne']; linarith
  exact (sq_eq_sq₀ (aN (u i r)) (oD.mpr zn).le).mp h1
 exact ⟨_, qC _, z8, q0f rfl zc⟩
private lemma q0i {n : ℕ} (hn : 2 ≤ n) : jammingDepth (uH n) (2 ^ n) = 1 / (n : ℝ) ∧
  ∀ u : Fin (2 ^ n) → Euc n, IsOptimalHoleConfig (uH n) u ↔ fI u ∧ ∀ i, iK (u i) := by
 have za : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega); have zh : 0 < sqrt (n : ℝ) := rP.mpr za
 have zu : 2 ≤ 2 ^ n :=
  lT (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
 have hB := q1 (qb (show 1 ≤ n by omega)).1
 have zr : ((2 ^ n : ℕ) : ℝ) = 4 * (2 : ℝ) ^ (n - 2) := by
  have zy : n = n - 2 + 2 := (by omega); push_cast; conv_lhs => rw [zy]
  rw [pow_add]; ring
 have zx : ∀ (u : Fin (2 ^ n) → Euc n) (d : ℝ), iA (uH n) u d → d ≤ 1 / (n : ℝ) := fun u d zg => by
  have h := (q7 hn zu u d).mp zg; have zp := q0l hn h.2.1 (mP zh h.1) h.2.2 4 8 q17
  rw [zr, wP, sS za.le] at zp; have hp2 : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := (by positivity)
  have hnd : (n : ℝ) ^ 2 * d ^ 2 ≤ 1 := by nlinarith only [zp, hp2]
  have zB : d ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by rw [vP, lD (sP za)]; linarith only [hnd]
  nlinarith only [zB, h.1, show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
 have z1 : ∀ u : Fin (2 ^ n) → Euc n, fI u → (∀ i, iK (u i)) →
  iA (uH n) u (1 / (n : ℝ)) := fun u z9 z3 => by
  refine (q7 hn zu u (1 / (n : ℝ))).mpr ⟨by positivity, fun i => by
    rcases z3 i with ⟨s, hs, hi⟩; rw [hi]; exact qH (by omega) hs,
   fun i j zk => ?_⟩
  rcases z3 i with ⟨s1, hs1, h₁⟩; rcases z3 j with ⟨s2, hs2, h₂⟩
  rw [h₁, h₂, q04 (by omega) hs1 hs2]
  have zC : 1 ≤ (univ.filter fun r : Fin n => s1 r ≠ s2 r).card := by
   refine card_pos.mpr ?_
   by_contra zv
   have zq : s1 = s2 := funext fun r => by
    by_contra zi
    have : r ∈ univ.filter (fun a => s1 a ≠ s2 a) := by simp [zi]
    simp [Finset.not_nonempty_iff_eq_empty.mp zv] at this
   exact zk (z9 (by rw [h₁, h₂, zq]))
  have zz : sqrt (n : ℝ) * (1 / (n : ℝ)) = 1 / sqrt (n : ℝ) := by
   rw [eQ zh.ne']
   calc sqrt (n : ℝ) * (1 / (n : ℝ)) * sqrt (n : ℝ)
         = sqrt (n : ℝ) ^ 2 / (n : ℝ) := by ring
     _ = 1 := by rw [sS za.le, div_self za.ne']
  rw [zz]; exact dR (by exact_mod_cast zC) zh.le
 have zm : jammingDepth (uH n) (2 ^ n) = 1 / (n : ℝ) := by
  apply lA (qm (by positivity) zx)
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (k8 (by simp)).symm
  let u : Fin (2 ^ n) → Euc n := fun i => cornerNormal (fun r => q6 (e i r))
  have z9 : fI u := fun i j h => e.injective (funext fun r => by
   have hs := (div_left_inj' zh.ne').mp (cA (fun x : Euc n => x r) h)
   cases h1 : e i r <;> cases h2 : e j r <;> simp [h1, h2, q6] at hs ⊢ <;> linarith)
  exact qe (by omega) hB.1 (z1 u z9 fun _ => ⟨_, qC _, rfl⟩)
 refine ⟨zm, fun u => ?_⟩
 rw [IsOptimalHoleConfig, zm]
 refine ⟨fun zg => ?_, fun ⟨z9, z3⟩ => z1 u z9 z3⟩
 have h := (q7 hn zu u (1 / (n : ℝ))).mp zg
 let m : ℝ := 1 / sqrt (n : ℝ)
 have zj : sqrt (n : ℝ) * (1 / (n : ℝ)) = m := by
  simp only [m]; rw [eQ zh.ne']
  calc sqrt (n : ℝ) * (1 / (n : ℝ)) * sqrt (n : ℝ)
        = sqrt (n : ℝ) ^ 2 / (n : ℝ) := by ring
    _ = 1 := by rw [sS za.le, div_self za.ne']
 have z7 : 0 < m := by positivity
 have zt : m ^ 2 = 1 / (n : ℝ) := by simp only [m, vP, sS za.le, oP]
 have zd : ∀ i j : Fin (2 ^ n), i ≠ j → m ≤ cubePairSep (u i) (u j) :=
  fun i j zk => zj ▸ h.2.2 i j zk
 have z4 := qy z7 zd
 have z6 : Function.Bijective (fun i => q0 (u i)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨z4, by simp⟩
 let z0 : (Fin n → Bool) → Fin (2 ^ n) := Function.surjInv z6.2
 have z2 : ∀ b, q0 (u (z0 b)) = b := Function.surjInv_eq z6.2
 have zc : ∀ (b : Fin n → Bool) (r : Fin n),
  0 ≤ u (z0 b) r ^ 2 + u (z0 (Function.update b r (!b r))) r ^ 2 - 2 * m ^ 2 := fun b r => by
  have zi : z0 b ≠ z0 (Function.update b r (!b r)) := fun he => by
   have := k0 ((z2 b).symm.trans (he ▸ z2 (Function.update b r (!b r)))) r; simp at this
  linarith [q06 z7.le (fun r' hr' => by rw [z2, z2, uN hr']) (zd _ _ zi)]
 have z5 : ∑ r : Fin n, ∑ b : Fin n → Bool,
  (u (z0 b) r ^ 2 + u (z0 (Function.update b r (!b r))) r ^ 2 - 2 * m ^ 2) = 0 := by
  have zl : ∀ r : Fin n, ∑ b : Fin n → Bool, u (z0 (Function.update b r (!b r))) r ^ 2 =
    ∑ b : Fin n → Bool, u (z0 b) r ^ 2 := fun r =>
   Equiv.sum_comp
    { toFun := fun b => Function.update b r (!b r)
      invFun := fun b => Function.update b r (!b r)
      left_inv := fun b => funext fun i => by
       by_cases hi : i = r <;> [subst hi; skip] <;> simp [*]
      right_inv := fun b => funext fun i => by
       by_cases hi : i = r <;> [subst hi; skip] <;> simp [*] }
    (fun b => u (z0 b) r ^ 2)
  have z8 : ∑ r : Fin n, ∑ b : Fin n → Bool, u (z0 b) r ^ 2 = (2 : ℝ) ^ n := by
   rw [sum_comm]
   have : ∀ b : Fin n → Bool, ∑ r : Fin n, u (z0 b) r ^ 2 = 1 := fun b => by
    rw [← q9, h.2.1 (z0 b), oP]
   simp [this]
  have zo : ∑ r : Fin n, ∑ b : Fin n → Bool,
   (u (z0 b) r ^ 2 + u (z0 (Function.update b r (!b r))) r ^ 2 - 2 * m ^ 2) =
   2 * (∑ r : Fin n, ∑ b : Fin n → Bool, u (z0 b) r ^ 2) -
    (n : ℝ) * (2 : ℝ) ^ n * (2 * m ^ 2) := by
   simp only [sSD, sAD, zl, sC, fC, k9, fF, kA, nU,
    Nat.cast_pow, kZ]
   ring
  rw [zo, z8, zt]; field_simp [za.ne']; ring
 have zb : ∀ (b : Fin n → Bool) (r : Fin n), |u (z0 b) r| = m := fun b r => by
  have hr := (k6 fun r' _ => sN fun b' _ => zc b' r').mp z5 r (mU r)
  have he := (k6 fun b' _ => zc b' r).mp hr b (mU b)
  let b' := Function.update b r (!b r)
  have zi : z0 b ≠ z0 b' := fun h0 => by
   have := k0 ((z2 b).symm.trans (h0 ▸ z2 b')) r; simp [b'] at this
  have hs' := zd _ _ zi; rw [qS r fun r' hr' => qc (by simp [b', z2, hr'])] at hs'
  have hhm : m ≤ hm |u (z0 b) r| |u (z0 b') r| := by
   split_ifs at hs'
   · exact hs'
   · linarith
  have h2 := q09 (aN (u (z0 b) r)) (aN (u (z0 b') r))
  have zn : 2 * m ^ 2 ≤ 2 * hm |u (z0 b) r| |u (z0 b') r| ^ 2 :=
   mL (pL (by simp only [m]; positivity) hhm 2) (by norm_num1)
  have ze : 2 * hm |u (z0 b) r| |u (z0 b') r| ^ 2 =
   |u (z0 b) r| ^ 2 + |u (z0 b') r| ^ 2 := by
   change u (z0 b) r ^ 2 + u (z0 b') r ^ 2 - 2 * m ^ 2 = 0 at he; rw [sA, sA] at h2 ⊢; linarith
  have zf := (q02 (aN _) (aN _)).mp ze; have h1 : |u (z0 b) r| ^ 2 = u (z0 b) r ^ 2 := sA _
  have h2' : |u (z0 b') r| ^ 2 = u (z0 b') r ^ 2 := sA _
  have h12 : u (z0 b) r ^ 2 = u (z0 b') r ^ 2 := by rw [← h1, ← h2', zf]
  exact (sq_eq_sq₀ (aN _) (by simp only [m]; positivity)).mp (by linarith only [he, h1, h12])
 refine ⟨fun i j zk => z4 (cA q0 zk), fun i => ?_⟩
 have hi : z0 (q0 (u i)) = i := z4 (z2 _)
 exact ⟨_, qC _, q0f rfl fun r => by simpa [hi, m] using zb (q0 (u i)) r⟩
/-- **Theorem 4**: Four-cycle bounds and exact `k = 2, 2^(n-1), 2^n, > 2^n` on `n`-cubes. -/
theorem hypercube_four_cycle_and_exact_regimes {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : ℕ, 2 ^ (n - 2) < k →
      jammingDepth (unitHypercube n) k ≤
        Real.sqrt (2 * (k : ℝ) / ((k : ℝ) - (2 : ℝ) ^ (n - 2))) / (n : ℝ)) ∧
    (∀ k : ℕ, 5 * 2 ^ (n - 2) < 3 * k →
      jammingDepth (unitHypercube n) k ≤
        Real.sqrt (2 * (k : ℝ) / (3 * (k : ℝ) - 5 * (2 : ℝ) ^ (n - 2))) / (n : ℝ)) ∧
    (∀ k : ℕ, 2 ^ (n - 1) < k →
      jammingDepth (unitHypercube n) k ≤
        Real.sqrt ((k : ℝ) / (2 * ((k : ℝ) - (2 : ℝ) ^ (n - 1)))) / (n : ℝ)) ∧
    jammingDepth (unitHypercube n) 2 = 1 ∧
    (∀ u : Fin 2 → Euc n,
      IsOptimalHoleConfig (unitHypercube n) u ↔ IsCornerNormal (u 0) ∧ u 1 = -u 0) ∧
    jammingDepth (unitHypercube n) (2 ^ (n - 1)) = 2 / (n : ℝ) ∧
    (∀ u : Fin (2 ^ (n - 1)) → Euc n,
      IsOptimalHoleConfig (unitHypercube n) u ↔
        Function.Injective u ∧
          ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i, IsParityCornerNormal p (u i)) ∧
    jammingDepth (unitHypercube n) (2 ^ (n - 1) + 1) < 2 / (n : ℝ) ∧
    jammingDepth (unitHypercube n) (2 ^ n) = 1 / (n : ℝ) ∧
    (∀ u : Fin (2 ^ n) → Euc n,
      IsOptimalHoleConfig (unitHypercube n) u ↔
        Function.Injective u ∧ ∀ i, IsCornerNormal (u i)) ∧
    (∀ k : ℕ, 1 ≤ k → (0 < jammingDepth (unitHypercube n) k ↔ k ≤ 2 ^ n)) ∧
    (∀ k : ℕ, 2 ^ n < k → jammingDepth (unitHypercube n) k = 0) := by
 have za : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega); have zj : 0 < sqrt (n : ℝ) := rP.mpr za
 have z5 : ∀ (k : ℕ) (α β : ℝ), 2 ≤ k → 0 < α * (k : ℝ) - β * (2 : ℝ) ^ (n - 2) →
  (∀ q : ℕ, q ≤ 4 → α * (q : ℝ) - β ≤ qZ q) →
  jammingDepth (uH n) k ≤
   sqrt (2 * (k : ℝ) / (α * (k : ℝ) - β * (2 : ℝ) ^ (n - 2))) / (n : ℝ) := by
  intro k α β hk z0 z6
  refine qm (by positivity) fun u d zg => ?_
  have h := (q7 hn hk u d).mp zg; have zd := q0l hn h.2.1 (mP zj h.1) h.2.2 α β z6
  rw [wP, sS za.le] at zd
  have zm : d ^ 2 ≤
   (sqrt (2 * (k : ℝ) / (α * (k : ℝ) - β * (2 : ℝ) ^ (n - 2))) / (n : ℝ)) ^ 2 := by
   rw [vP, sS (dN (by positivity) z0.le), lD (sP za), lD z0]; nlinarith
  have hnn : 0 ≤ sqrt (2 * (k : ℝ) / (α * (k : ℝ) - β * (2 : ℝ) ^ (n - 2))) / (n : ℝ) :=
   by positivity
  nlinarith [h.1]
 have zh : ∀ k : ℕ, 5 * 2 ^ (n - 2) < 3 * k → jammingDepth (uH n) k ≤
   sqrt (2 * (k : ℝ) / (3 * (k : ℝ) - 5 * (2 : ℝ) ^ (n - 2))) / (n : ℝ) := fun k hk => by
  have hp : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
  have zb : (5 : ℝ) * (2 : ℝ) ^ (n - 2) < 3 * (k : ℝ) := by exact_mod_cast hk
  exact z5 k 3 5 (by omega) (by linarith) q1y
 have z4 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
  have : n - 1 = (n - 2) + 1 := (by omega); rw [this, pow_add]; ring
 have z8 : jammingDepth (uH n) (2 ^ (n - 1) + 1) < 2 / (n : ℝ) := by
  have hp : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow; have ze := zh (2 ^ (n - 1) + 1) (by omega)
  have zb : sqrt (2 * (((2 ^ (n - 1) + 1 : ℕ) : ℝ)) /
   (3 * (((2 ^ (n - 1) + 1 : ℕ) : ℝ)) - 5 * (2 : ℝ) ^ (n - 2))) < 2 := by
   have zk : (((2 ^ (n - 1) + 1 : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ (n - 2) + 1 := by push_cast [z4]; ring
   rw [zk]; have zn : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := (by positivity)
   have z0 : 0 < 3 * (2 * (2 : ℝ) ^ (n - 2) + 1) - 5 * (2 : ℝ) ^ (n - 2) := by linarith
   exact (sqrt_lt' two_pos).mpr ((div_lt_iff₀ z0).mpr (by norm_num; linarith))
  exact lE ze ((div_lt_div_iff_of_pos_right za).mpr zb)
 have z9 := q0S hn; have z1 := q0h hn; have z2 := q0i hn; have zc := q0m (n := n) (by omega)
 have zf := (qb (n := n) (by omega)).1.2; have z7 := q11 (n := n) (by omega)
 have zi := q1d n (by omega)
 have z3 := (polytope_vertex_dichotomy_and_ball_pos hn).1 (qI n)
  (zc ▸ zf) (fun v hv => zc ▸ z7 v hv)
 refine ⟨fun k hk => ?_, zh, fun k hk => ?_, z9.1, z9.2, z1.1, z1.2, z8,
  z2.1, z2.2, fun k hk => by change 0 < jammingDepth (uH n) k ↔ _; rw [zc, ← zi]; exact z3.1 k hk,
  fun k hk => by change jammingDepth (uH n) k = 0; rw [zc]; exact z3.2 k (by omega)⟩
 · have hp : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
   have zb : (2 : ℝ) ^ (n - 2) < (k : ℝ) := by exact_mod_cast hk
   simpa using z5 k 1 1 (by omega) (by linarith)
     (fun q hq => by simpa using qW q hq)
 · have hp : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
   have h2r : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by exact_mod_cast z4
   have zb : (2 : ℝ) ^ (n - 1) < (k : ℝ) := by exact_mod_cast hk
   have ze := z5 k 4 8 (by omega) (by linarith) q17
   have z0 : (0 : ℝ) < (k : ℝ) - (2 : ℝ) ^ (n - 1) := by linarith
   have zl : 2 * (k : ℝ) / (4 * (k : ℝ) - 8 * (2 : ℝ) ^ (n - 2)) =
    (k : ℝ) / (2 * ((k : ℝ) - (2 : ℝ) ^ (n - 1))) := by
    have : 4 * (k : ℝ) - 8 * (2 : ℝ) ^ (n - 2) = 4 * ((k : ℝ) - (2 : ℝ) ^ (n - 1)) := by linarith
    rw [this]; field_simp [z0.ne']; ring
   rwa [zl] at ze
private lemma qM : iB uC := q1 (qb (by norm_num)).1
private lemma qQ {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
  (h : ∀ (u : Fin k → Euc 3) (d : ℝ), iA uC u d → d ≤ B) : jammingDepth uC k ≤ B := by
 unfold jammingDepth
 by_cases z0 : {d : ℝ | ∃ u : Fin k → Euc 3, iA uC u d}.Nonempty
 · exact uL z0 fun d ⟨u, hu⟩ => h u d hu
 · rw [nE.mp z0, kF]; exact hB
private lemma q0W {r a b c : Fin 3} (z4 : a ≠ b) (z3 : a ≠ c) (z2 : b ≠ c)
  (z1 : r ≠ a) (z0 : r ≠ b) : r = c := by
 have hu : ({a, b, c} : Finset (Fin 3)) = univ := kG _
  (by rw [card_insert_of_notMem (by simp [z4, z3]), card_pair z2]; rfl)
 have hm : r ∈ ({a, b, c} : Finset (Fin 3)) := hu ▸ mU r; simpa [z1, z0] using hm
private lemma q1e {a b c : Fin 3} (z2 : a ≠ b) (z1 : a ≠ c) (z0 : b ≠ c)
  (r : Fin 3) : r = a ∨ r = b ∨ r = c := by
 by_cases ha : r = a
 · exact oI ha
 · by_cases hb : r = b
   · exact oR (oI hb)
   · exact oR (oR (q0W z2 z1 z0 ha hb))
private lemma q0x {n : ℕ} {s : Fin n → ℝ} (hs : iV s) (r : Fin n) :
  s r ^ 2 = 1 := by rcases hs r with h | h <;> rw [h] <;> norm_num
private lemma q0X {n : ℕ} (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
  (u : Euc n) (r : Fin n) : cubeSymm s σ u r = s r * u (σ r) := rfl
private lemma q1q {n : ℕ} {s : Fin n → ℝ} (hs : iV s)
  (σ : Equiv.Perm (Fin n)) (u : Euc n) : ‖cubeSymm s σ u‖ = ‖u‖ := by
 have hsq : ‖cubeSymm s σ u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [q9, q9]
  have h1 : ∀ r : Fin n, (cubeSymm s σ u r) ^ 2 = u (σ r) ^ 2 := fun r => by
   rw [q0X, wP, q0x hs r, oM]
  simp_rw [h1]; exact Equiv.sum_comp σ fun r => u r ^ 2
 nlinarith [nG (cubeSymm s σ u), nG u]
private lemma q18 {n : ℕ} {s : Fin n → ℝ} (hs : iV s) (σ : Equiv.Perm (Fin n)) (u v : Euc n) :
  cubePairSep (cubeSymm s σ u) (cubeSymm s σ v) = cubePairSep u v := by
 unfold cubePairSep
 refine cA (2 * ·) (cA sSup (cA (· '' sIC 0 1) (funext fun t => ?_)))
 have h1 : ∀ r : Fin n, (if cubeSymm s σ u r * cubeSymm s σ v r < 0 then
   min (t * |cubeSymm s σ u r|) ((1 - t) * |cubeSymm s σ v r|) else 0) =
  (if u (σ r) * v (σ r) < 0 then min (t * |u (σ r)|) ((1 - t) * |v (σ r)|) else 0) := fun r => by
  have z0 : cubeSymm s σ u r * cubeSymm s σ v r = u (σ r) * v (σ r) := by
   calc s r * u (σ r) * (s r * v (σ r)) = s r ^ 2 * (u (σ r) * v (σ r)) := by ring
     _ = u (σ r) * v (σ r) := by rw [q0x hs r, oM]
  have ha : |cubeSymm s σ u r| = |u (σ r)| := by
   rw [q0X, kD]; rcases hs r with h | h <;> simp [h]
  have hb : |cubeSymm s σ v r| = |v (σ r)| := by
   rw [q0X, kD]; rcases hs r with h | h <;> simp [h]
  rw [z0, ha, hb]
 dsimp only
 refine (sG rfl fun r _ => h1 r).trans ?_
 exact Equiv.sum_comp σ fun r => if u r * v r < 0 then min (t * |u r|) ((1 - t) * |v r|) else 0
private lemma q19 {n : ℕ} (u v : Euc n) : cubePairSep u v = cubePairSep v u := by
 rcases qr u v with ⟨t1, ht1, he1⟩; rcases qr v u with ⟨t2, ht2, he2⟩
 have z1 : ∀ (a b : Euc n) (t : ℝ), t ∈ sIC (0 : ℝ) 1 →
  2 * qi a b t ≤ cubePairSep b a := fun a b t ht => by
  have z0 : 1 - t ∈ sIC (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have z2 : qi a b t = qi b a (1 - t) := sG rfl fun r _ => by
    rw [mul_comm (a r) (b r), sub_sub_cancel, min_comm]
  rw [z2]; exact qx b a z0.1 z0.2
 linarith [z1 u v t1 ht1, z1 v u t2 ht2]
private lemma qq {n : ℕ} {u v : Euc n} {r0 : Fin n} {m : ℝ} (z2 : 0 < m)
  (z1 : ∀ r : Fin n, r ≠ r0 → 0 ≤ u r * v r) (z0 : m ≤ cubePairSep u v) :
  m ≤ hm |u r0| |v r0| := by
 rw [qS r0 z1] at z0
 split_ifs at z0 with h
 · exact z0
 · linarith
private lemma qu {n : ℕ} {u v : Euc n} {r1 r2 : Fin n} (hr : r1 ≠ r2)
  {m : ℝ} (z0 : ∀ r : Fin n, r ≠ r1 → r ≠ r2 → 0 ≤ u r * v r) (z4 : m ≤ cubePairSep u v) :
  ∃ t ∈ sIC (0 : ℝ) 1, m ≤ 2 * (min (t * |u r1|) ((1 - t) * |v r1|) +
  min (t * |u r2|) ((1 - t) * |v r2|)) := by
 rcases qr u v with ⟨t, ht, heq⟩
 refine ⟨t, ht, ?_⟩
 have hle : qi u v t ≤
  min (t * |u r1|) ((1 - t) * |v r1|) + min (t * |u r2|) ((1 - t) * |v r2|) := by
  have z1 : qi u v t = ∑ r ∈ ({r1, r2} : Finset (Fin n)),
   (if u r * v r < 0 then min (t * |u r|) ((1 - t) * |v r|) else 0) := by
   refine (sum_subset (sV _) fun r _ z2 => ?_).symm
   have h1 : r ≠ r1 := fun h => z2 (by simp [h]); have h2 : r ≠ r2 := fun h => z2 (by simp [h])
   exact kH (j3.mpr (z0 r h1 h2))
  rw [z1, sK hr]
  have z3 : ∀ r : Fin n, (if u r * v r < 0 then min (t * |u r|) ((1 - t) * |v r|) else 0) ≤
    min (t * |u r|) ((1 - t) * |v r|) := fun r => by
   split_ifs
   · exact kP
   · exact le_min (mN ht.1 (aN _)) (mN (bN.mpr ht.2) (aN _))
  linarith [z3 r1, z3 r2]
 linarith
private lemma q0j {a1 b1 a2 b2 m t : ℝ} (ht : t ∈ sIC (0 : ℝ) 1)
  (h : m ≤ 2 * (min (t * a1) ((1 - t) * b1) + min (t * a2) ((1 - t) * b2))) :
  m / 2 ≤ max a1 b2 := by
 have h1 : min (t * a1) ((1 - t) * b1) ≤ t * a1 := mI _ _
 have h2 : min (t * a2) ((1 - t) * b2) ≤ (1 - t) * b2 := mJ _ _
 have h3 : a1 ≤ max a1 b2 := le_max_left _ _; have h4 : b2 ≤ max a1 b2 := le_max_right _ _
 nlinarith [ht.1, ht.2]
private lemma q1A {a1 b1 a2 b2 m t : ℝ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (z0 : b2 ≤ a1)
  (h : m ≤ 2 * (min (t * a1) ((1 - t) * b1) + min (t * a2) ((1 - t) * b2))) :
  m * (a1 + b1) ≤ 2 * a1 * (b1 + b2) := by
 have h1 : 0 ≤ 2 * (t * a1 + (1 - t) * b2) - m := by
  linarith [mI (t * a1) ((1 - t) * b1), mJ (t * a2) ((1 - t) * b2)]
 have h2 : 0 ≤ 2 * ((1 - t) * (b1 + b2)) - m := by
  linarith [mJ (t * a1) ((1 - t) * b1), mJ (t * a2) ((1 - t) * b2)]
 have hid : 2 * a1 * (b1 + b2) - m * (a1 + b1) = (b1 + b2) * (2 * (t * a1 + (1 - t) * b2) - m) +
  (a1 - b2) * (2 * ((1 - t) * (b1 + b2)) - m) := by ring
 linarith [mN (add_nonneg hb1 hb2) h1, mN (bN.mpr z0) h2]
private lemma qT {c0 b0 c1 c2 m t : ℝ}
  (hc0 : 0 ≤ c0) (hb0 : 0 ≤ b0) (_hc₂ : 0 ≤ c2) (z0 : 0 < m) (hlt : c0 < m / 2)
  (ht : t ∈ sIC (0 : ℝ) 1)
  (h : m ≤ 2 * (min (t * c0) ((1 - t) * c1) + min (t * b0) ((1 - t) * c2))) :
  0 < 2 * (c0 + b0) - m ∧ m * (m / 2 - c0) ≤ (2 * (c0 + b0) - m) * (c2 - m / 2) := by
 have h1 : m ≤ 2 * (t * (c0 + b0)) := by
  linarith [mI (t * c0) ((1 - t) * c1), mI (t * b0) ((1 - t) * c2)]
 have h2 : m ≤ 2 * (t * c0 + (1 - t) * c2) := by
  linarith [mI (t * c0) ((1 - t) * c1), mJ (t * b0) ((1 - t) * c2)]
 have z3 : 0 ≤ c0 + b0 := add_nonneg hc0 hb0
 have z1 : t < 1 := k2 ht.2 fun he => by rw [he] at h2; linarith
 have hD : 0 < 2 * (c0 + b0) - m := by
  have : 2 * (t * (c0 + b0)) < 2 * (c0 + b0) := by
   have : 0 < c0 + b0 := by
    by_contra h0; have he : c0 + b0 = 0 := by linarith
    rw [he] at h1; linarith
   nlinarith
  linarith
 have z2 : 0 ≤ c2 - c0 := by
  have : 0 < (1 - t) * (c2 - c0) := by linarith
  exact nonneg_of_mul_nonneg_right this.le (bP.mpr z1)
 have hid : (2 * (c0 + b0) - m) * (c2 - m / 2) - m * (m / 2 - c0) =
  (c2 - c0) * (2 * (t * (c0 + b0)) - m) +
  (c0 + b0) * (2 * (t * c0 + (1 - t) * c2) - m) := by ring
 have hm1 := mN z2 (bN.mpr h1); have hm2 := mN z3 (bN.mpr h2); exact ⟨hD, by linarith⟩
private lemma q0B {k : ℕ} (hk : 2 ≤ k) (q : Fin k → Fin 3 → ℝ) (R : Fin k → ℝ) (m : ℝ) (z4 : 0 < m)
  (z6 : ∀ i, 0 < R i) (z9 : ∀ i, 0 < q i 0 ^ 2 + q i 1 ^ 2 + q i 2 ^ 2)
  (zd : ∀ i, q i 0 ^ 2 + q i 1 ^ 2 + q i 2 ^ 2 ≤ R i ^ 2)
  (z5 : ∀ i j : Fin k, i < j → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ m < 2 * ∑ r : Fin 3,
  if q i r * q j r < 0 then min (t * (|q i r| / R i)) ((1 - t) * (|q j r| / R j)) else 0) :
  m / sqrt 3 < jammingDepth uC k := by
 have z8 : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 let v : Fin k → Euc 3 := fun i => qG (q i)
 have z0 : ∀ i, 0 < ‖v i‖ ∧ ‖v i‖ ≤ R i := fun i => by
  have hsq : ‖v i‖ ^ 2 = q i 0 ^ 2 + q i 1 ^ 2 + q i 2 ^ 2 := by rw [q9, f3]; rfl
  refine ⟨by
   by_contra h
   have h0 : ‖v i‖ = 0 := lA (lG h) (nG _)
   nlinarith [z9 i], by nlinarith [zd i, z6 i, nG (v i)]⟩
 let u : Fin k → Euc 3 := fun i => (1 / ‖v i‖) • v i
 have zg : ∀ i, ‖u i‖ = 1 := fun i => by
  simp only [u, nS, nA, one_div, abs_inv, abs_norm, inv_mul_cancel₀ (z0 i).1.ne']
 have z1 : ∀ i j : Fin k, i < j → m < cubePairSep (u i) (u j) := fun i j zb => by
  rcases z5 i j zb with ⟨t, zf, zh, za⟩
  refine lL za (lT ?_ (qx (u i) (u j) zf zh))
  refine mL (sL fun r _ => ?_) zero_le_two
  have z2 : u i r * u j r < 0 ↔ q i r * q j r < 0 := by
   have he : u i r * u j r = ((1 / ‖v i‖) * (1 / ‖v j‖)) * (q i r * q j r) := by
    simp only [u, v, pM, sE, qn]; ring
   have hp : 0 < (1 / ‖v i‖) * (1 / ‖v j‖) := mP (oD.mpr (z0 i).1) (oD.mpr (z0 j).1); rw [he]
   exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hp h⟩
  by_cases hq : q i r * q j r < 0
  · rw [kI hq, kI (z2.mpr hq)]
    have zk : |q i r| / R i ≤ |u i r| := by
     have he : |u i r| = |q i r| / ‖v i‖ := by
      change |(1 / ‖v i‖) * q i r| = |q i r| / ‖v i‖
      rw [kD, aP (oD.mpr (z0 i).1), one_div_mul_eq_div]
     rw [he]; exact div_le_div_of_nonneg_left (aN _) (z0 i).1 (z0 i).2
    have zj : |q j r| / R j ≤ |u j r| := by
     have he : |u j r| = |q j r| / ‖v j‖ := by
      change |(1 / ‖v j‖) * q j r| = |q j r| / ‖v j‖
      rw [kD, aP (oD.mpr (z0 j).1), one_div_mul_eq_div]
     rw [he]; exact div_le_div_of_nonneg_left (aN _) (z0 j).1 (z0 j).2
    exact min_le_min (mL zk zf) (mL zj (by linarith))
  · rw [kH hq, kH (fun h => hq (z2.mp h))]
 let z7 : Finset (Fin k × Fin k) := univ.filter fun p => p.1 < p.2
 have ze : z7.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mF.mpr ⟨mU _, by simp [Fin.lt_def]⟩⟩
 obtain ⟨p0, hp0, z3⟩ := z7.exists_min_image (fun p => cubePairSep (u p.1) (u p.2)) ze
 let m' : ℝ := cubePairSep (u p0.1) (u p0.2)
 have hm' : m < m' := z1 p0.1 p0.2 (mF.mp hp0).2
 have zc : iA uC u (m' / sqrt 3) := by
  rw [q7 (by norm_num) hk u (m' / sqrt 3)]
  refine ⟨dP (lt_trans z4 hm') z8, zg, fun i j zb => ?_⟩
  push_cast; rw [mul_div_cancel₀ m' z8.ne']; rcases k7 zb with za | zi
  · exact z3 (i, j) (mF.mpr ⟨mU _, za⟩)
  · rw [q19]; exact z3 (j, i) (mF.mpr ⟨mU _, zi⟩)
 have hB : iB uC := qM; exact lL (div_lt_div_of_pos_right hm' z8) (qe (by omega) hB.1 zc)
private lemma q1f {a1 b1 a2 b2 t : ℝ} (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
  (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2) (ht : t ∈ sIC (0 : ℝ) 1) :
    let s : ℝ := 2 * (min (t * a1) ((1 - t) * b1) + min (t * a2) ((1 - t) * b2))
    let R : ℝ := (2 / 3) * (a1 ^ 2 + b2 ^ 2) + (4 / 3) * (a2 ^ 2 + b1 ^ 2)
    s ^ 2 ≤ R ∧ (0 < R → s ^ 2 = R → a1 = b1 ∧ a2 = b2 ∧ a1 = a2) := by
 intro s R; have z3 : 0 ≤ R := (by simp only [R]; positivity)
 by_cases zd : t = 0
 · have z5 : s = 0 := by
    simp only [s, zd, zM, sub_zero, oM]; rw [min_eq_left hb1, min_eq_left hb2]; ring
   exact ⟨by rw [z5]; simpa using z3, fun zb he => by rw [z5] at he; linarith only [zb, he]⟩
 by_cases zc : t = 1
 · have z5 : s = 0 := by
    simp only [s, zc, sB, zM, oM]; rw [min_eq_right ha1, min_eq_right ha2]; ring
   exact ⟨by rw [z5]; simpa using z3, fun zb he => by rw [z5] at he; linarith only [zb, he]⟩
 have zh : 0 < t := k2 ht.1 (Ne.symm zd)
 have z4 : 0 < 1 - t := bP.mpr (k2 ht.2 zc)
 let D1 : ℝ := 2 * t ^ 2 + (1 - t) ^ 2
 let D2 : ℝ := t ^ 2 + 2 * (1 - t) ^ 2
 have hD1 : 0 < D1 := (by positivity); have hD2 : 0 < D2 := (by positivity)
 let th1 : ℝ := (1 - t) ^ 2 / D1
 let th2 : ℝ := 2 * (1 - t) ^ 2 / D2
 have hθ₁0 : 0 < th1 := dP (sP z4) hD1; have hθ₂0 : 0 < th2 := dP (by positivity) hD2
 have h1θ₁ : 1 - th1 = 2 * t ^ 2 / D1 := by simp only [th1, D1]; field_simp; ring
 have h1θ₂ : 1 - th2 = t ^ 2 / D2 := by simp only [th2, D2]; field_simp; ring
 have h1θ₁0 : 0 < 1 - th1 := by rw [h1θ₁]; positivity
 have h1θ₂0 : 0 < 1 - th2 := by rw [h1θ₂]; positivity
 let L : ℝ := 2 * (th1 * (t * a1) + (1 - th1) * ((1 - t) * b1) +
  th2 * (t * a2) + (1 - th2) * ((1 - t) * b2))
 have ze : 0 ≤ s := by
  have h1 : 0 ≤ min (t * a1) ((1 - t) * b1) := le_min (by positivity) (by positivity)
  have h2 : 0 ≤ min (t * a2) ((1 - t) * b2) := le_min (by positivity) (by positivity)
  simp only [s]; linarith only [h1, h2]
 have z8 : s ≤ L := by
  have hm1 : min (t * a1) ((1 - t) * b1) ≤ th1 * (t * a1) + (1 - th1) * ((1 - t) * b1) := by
   linarith only [mL (mI (t * a1) ((1 - t) * b1)) hθ₁0.le,
    mL (mJ (t * a1) ((1 - t) * b1)) h1θ₁0.le]
  have hm2 : min (t * a2) ((1 - t) * b2) ≤ th2 * (t * a2) + (1 - th2) * ((1 - t) * b2) := by
   linarith only [mL (mI (t * a2) ((1 - t) * b2)) hθ₂0.le,
    mL (mJ (t * a2) ((1 - t) * b2)) h1θ₂0.le]
  simp only [s, L]; linarith only [hm1, hm2]
 let W : ℝ := 6 * (th1 * t) ^ 2 + 3 * ((1 - th1) * (1 - t)) ^ 2 +
  3 * (th2 * t) ^ 2 + 6 * ((1 - th2) * (1 - t)) ^ 2
 have z1 : W * R - L ^ 2 = 4 * (th1 * t * b2 - (1 - th2) * (1 - t) * a1) ^ 2 +
  2 * (2 * th1 * t * a2 - th2 * t * a1) ^ 2 +
  2 * (2 * th1 * t * b1 - (1 - th1) * (1 - t) * a1) ^ 2 +
  2 * (2 * (1 - th2) * (1 - t) * a2 - th2 * t * b2) ^ 2 +
  2 * (2 * (1 - th2) * (1 - t) * b1 - (1 - th1) * (1 - t) * b2) ^ 2 +
  4 * (th2 * t * b1 - (1 - th1) * (1 - t) * a2) ^ 2 := by
  simp only [W, R, L]; ring
 have zf : L ^ 2 ≤ W * R := sub_nonneg.mp (by rw [z1]; positivity)
 have z2 : 1 - W = (1 - 2 * t) ^ 2 * (2 - 9 * t ^ 2 * (1 - t) ^ 2) / (D1 * D2) := by
  have zn : W * (D1 * D2) = 18 * t ^ 2 * (1 - t) ^ 2 * (t ^ 2 + (1 - t) ^ 2) := by
   have h1 : (6 * (th1 * t) ^ 2 + 3 * ((1 - th1) * (1 - t)) ^ 2) * D1 =
    6 * t ^ 2 * (1 - t) ^ 2 := by
    simp only [th1, h1θ₁]; rw [div_mul_eq_mul_div, vP, div_mul_eq_mul_div, vP]
    have : D1 ≠ 0 := hD1.ne'; field_simp [this]; simp only [D1]; ring
   have h2 : (3 * (th2 * t) ^ 2 + 6 * ((1 - th2) * (1 - t)) ^ 2) * D2 =
    6 * t ^ 2 * (1 - t) ^ 2 := by
    simp only [th2, h1θ₂]; rw [div_mul_eq_mul_div, vP, div_mul_eq_mul_div, vP]
    have : D2 ≠ 0 := hD2.ne'; field_simp [this]; simp only [D2]; ring
   calc W * (D1 * D2) = ((6 * (th1 * t) ^ 2 + 3 * ((1 - th1) * (1 - t)) ^ 2) * D1) * D2 +
         ((3 * (th2 * t) ^ 2 + 6 * ((1 - th2) * (1 - t)) ^ 2) * D2) * D1 := by
          simp only [W]; ring
     _ = 6 * t ^ 2 * (1 - t) ^ 2 * (D2 + D1) := by rw [h1, h2]; ring
     _ = 18 * t ^ 2 * (1 - t) ^ 2 * (t ^ 2 + (1 - t) ^ 2) := by simp only [D1, D2]; ring
  rw [eQ (mP hD1 hD2).ne', sub_mul, oM, zn]; simp only [D1, D2]; ring
 have z6 : t * (1 - t) ≤ 1 / 4 := by linarith only [sQ (1 - 2 * t)]
 have h29 : 0 < 2 - 9 * t ^ 2 * (1 - t) ^ 2 := by
  have h1 : (t * (1 - t)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pL (mP zh z4).le z6 2
  have he : t ^ 2 * (1 - t) ^ 2 = (t * (1 - t)) ^ 2 := (by ring); linarith only [h1, he]
 clear_value W L
 have zg : W ≤ 1 := sub_nonneg.mp (by rw [z2]; exact dN (by positivity) (mP hD1 hD2).le)
 have hsl : s ^ 2 ≤ L ^ 2 := pL ze z8 2
 have z7 : s ^ 2 ≤ R := lT (lT hsl zf) (by simpa only [oM] using mR zg z3)
 refine ⟨z7, fun zb heq => ?_⟩
 have za : W = 1 := lA zg (lG fun zi => by linarith only [heq, hsl, zf, pG zi zb])
 have z0 : t = 1 / 2 := by
  have h0 : 1 - W = 0 := sub_eq_zero.mpr za.symm
  rw [z2, div_eq_zero_iff] at h0; rcases h0 with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h2
    · linarith only [eZ h1]
    · linarith only [h2, h29]
  · exact absurd h0 (mP hD1 hD2).ne'
 have z9 : W * R - L ^ 2 = 0 := by rw [za, oM] at zf ⊢; linarith only [heq, hsl, zf]
 rw [z1] at z9
 have hθ_val : th1 = 1 / 3 ∧ th2 = 2 / 3 := by
  constructor <;> simp only [th1, th2, D1, D2, z0] <;> norm_num
 have hqA := sQ (th1 * t * b2 - (1 - th2) * (1 - t) * a1)
 have hqB := sQ (2 * th1 * t * a2 - th2 * t * a1)
 have hqC := sQ (2 * th1 * t * b1 - (1 - th1) * (1 - t) * a1)
 have hqD := sQ (2 * (1 - th2) * (1 - t) * a2 - th2 * t * b2)
 have hqE := sQ (2 * (1 - th2) * (1 - t) * b1 - (1 - th1) * (1 - t) * b2)
 have hqF := sQ (th2 * t * b1 - (1 - th1) * (1 - t) * a2)
 have zm : 2 * th1 * t * b1 - (1 - th1) * (1 - t) * a1 = 0 :=
  eZ (n := 2) (by linarith only [z9, hqA, hqB, hqC, hqD, hqE, hqF])
 have zl : 2 * th1 * t * a2 - th2 * t * a1 = 0 :=
  eZ (n := 2) (by linarith only [z9, hqA, hqB, hqC, hqD, hqE, hqF])
 have zk : th1 * t * b2 - (1 - th2) * (1 - t) * a1 = 0 :=
  eZ (n := 2) (by linarith only [z9, hqA, hqB, hqC, hqD, hqE, hqF])
 rw [hθ_val.1, z0] at zm; rw [hθ_val.1, hθ_val.2, z0] at zl zk
 exact ⟨by linarith only [zm], by linarith only [zl, zk], by linarith only [zl]⟩
private lemma q3p (u : Fin 3 → Euc 3) {m : ℝ} (hm : 0 < m)
  (zh : ∀ i j : Fin 3, i ≠ j → m ≤ cubePairSep (u i) (u j))
  (zo : (univ.filter fun r : Fin 3 => u 0 r * u 1 r < 0).card = 2)
  (zn : (univ.filter fun r : Fin 3 => u 2 r * u 0 r < 0).card = 2)
  (z6 : ∀ i j : Fin 3, (univ.filter fun r : Fin 3 => u i r * u j r < 0).card = 2 →
   ∃ rx : Fin 3, (univ.filter fun r : Fin 3 => u i r * u j r < 0) = univ.erase rx)
  (z8 : ∀ i r : Fin 3, |u i r| = 1 / sqrt 3) :
  fI u ∧ ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i : Fin 3, iQ p (u i) := by
 have zm : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 let D : Fin 3 → Fin 3 → Finset (Fin 3) := fun i j => univ.filter fun r => u i r * u j r < 0
 have zp := qy hm zh
 let p : ℝ := ∏ r : Fin 3, q6 (q0 (u 0) r)
 have hp : p = 1 ∨ p = -1 := q0o (q0 (u 0))
 have zb : ∀ i j r : Fin 3, q0 (u i) r ≠ q0 (u j) r ↔ r ∈ D i j := fun i j r => by
  refine ⟨fun zj => mF.mpr ⟨mU _, ?_⟩, fun h he => not_le.mpr (mF.mp h).2 (qc he)⟩
  have zP : u i r ≠ 0 := fun h0 => by
   have := z8 i r; rw [h0, abs_zero] at this; linarith [oD.mpr zm]
  have zO : u j r ≠ 0 := fun h0 => by
   have := z8 j r; rw [h0, abs_zero] at this; linarith [oD.mpr zm]
  simp only [q0] at zj
  split_ifs at zj with hi hj hj
  · exact (zj rfl).elim
  · exact mul_neg_of_pos_of_neg (k2 hi zP.symm) (lO hj)
  · exact mul_neg_of_neg_of_pos (lO hi) (k2 hj zO.symm)
  · exact (zj rfl).elim
 have zl : ∀ b1 b2 : Bool, q6 b1 * q6 b2 = if b1 ≠ b2 then (-1 : ℝ) else 1 := fun b1 b2 => by
  cases b1 <;> cases b2 <;> simp [q6]
 have zk : ∀ i : Fin 3, (∏ r : Fin 3, q6 (q0 (u i) r)) = p := fun i => by
  have z7 : ∀ j : Fin 3, (D 0 j).card = 2 → (∏ r : Fin 3, q6 (q0 (u j) r)) = p := fun j hc => by
   rcases z6 0 j hc with ⟨rx, zL⟩
   have yv : p * (∏ r : Fin 3, q6 (q0 (u j) r)) = 1 := by
    change (∏ r : Fin 3, q6 (q0 (u 0) r)) * _ = 1; rw [← Finset.prod_mul_distrib]
    have zH : ∀ r : Fin 3, q6 (q0 (u 0) r) * q6 (q0 (u j) r) =
      if r = rx then (1 : ℝ) else -1 := fun r => by
     rw [zl]
     by_cases y0 : r = rx
     · rw [kI y0, kH]; intro zj; have hm : r ∈ D 0 j := (zb 0 j r).mp zj
       simp only [D] at hm; rw [zL, y0] at hm; exact (eE.mp hm).1 rfl
     · rw [kH y0, kI]
       refine (zb 0 j r).mpr ?_
       simp only [D]; rw [zL]; exact eE.mpr ⟨y0, mU _⟩
    rw [prod_congr rfl fun r _ => zH r, Fin.prod_univ_three]
    fin_cases rx <;> simp
   have yq := q0o (q0 (u j)); rcases hp with hpe | hpe <;> rcases yq with hje | hje <;> nlinarith
  fin_cases i
  · rfl
  · exact z7 1 zo
  · have yi : D 0 2 = D 2 0 := Finset.ext fun r => by
     simp only [D, mF, mU, true_and, mul_comm (u 0 r)]
    exact z7 2 (by rw [yi, zn])
 refine ⟨fun i j zS => zp (cA q0 zS), p, hp, fun i => ?_⟩
 exact ⟨fun r => q6 (q0 (u i) r), qC _, zk i, q0f rfl (fun r => by simpa using z8 i r)⟩
private lemma q3u (u : Fin 3 → Euc 3) (d : ℝ) (zi : iA uC u d) :
  d ≤ 2 / 3 ∧ (d = 2 / 3 → fI u ∧ ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i : Fin 3, iQ p (u i)) := by
 have zm : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 rcases (q7 (by norm_num) (by norm_num) u d).mp zi with ⟨hd, y2, zh⟩
 by_cases zg : d ≤ 1 / sqrt 3
 · have zR : 1 / sqrt 3 < 2 / 3 := by
    rw [div_lt_div_iff₀ zm (by norm_num), oM]
    have hq : (3 : ℝ) ^ 2 < (2 * sqrt 3) ^ 2 := by rw [wP, sS (by norm_num)]; norm_num1
    nlinarith only [hq, zm]
   exact ⟨lT zg zR.le, fun he => by linarith⟩
 have zU : 1 / sqrt 3 < d := lO zg
 let m : ℝ := sqrt ((3 : ℕ) : ℝ) * d
 have hm1 : 1 < m := by
  have : sqrt 3 * (1 / sqrt 3) < m := by simpa only [m, kZ] using pF zU zm
  rwa [kC zm.ne'] at this
 let D : Fin 3 → Fin 3 → Finset (Fin 3) := fun i j => univ.filter fun r => u i r * u j r < 0
 have z2 : ∀ i j : Fin 3, i ≠ j → 2 ≤ (D i j).card := fun i j zS => by
  have hs := zh i j zS; by_contra zR
  rcases Nat.eq_zero_or_pos (D i j).card with h0 | y8
  · have z5 : ∀ r : Fin 3, 0 ≤ u i r * u j r := fun r => by
     by_contra zy
     have : r ∈ D i j := mF.mpr ⟨mU _, lO zy⟩
     rw [card_eq_zero.mp h0] at this; simp at this
    rw [qB z5] at hs; linarith
  · have yg : (D i j).card = 1 := (by omega); rcases kV.mp yg with ⟨r0, hr0⟩
    have y9 : ∀ r : Fin 3, r ≠ r0 → 0 ≤ u i r * u j r := fun r zj => by
     by_contra zy
     have : r ∈ D i j := mF.mpr ⟨mU _, lO zy⟩; rw [hr0, eS0] at this; exact zj this
    have hhm := qq (by linarith) y9 hs; have yx := q16 (aN (u i r0)) (aN (u j r0))
    have hi1 : |u i r0| ≤ 1 := (y2 i) ▸ qo (u i) r0
    have hj1 : |u j r0| ≤ 1 := (y2 j) ▸ qo (u j) r0; linarith
 have z1 : ∀ r : Fin 3, (if r ∈ D 0 1 then 1 else 0) + (if r ∈ D 1 2 then 1 else 0) +
   (if r ∈ D 2 0 then 1 else 0) ≤ (2 : ℕ) := fun r => by
  by_contra zF
  have yB : u 0 r * u 1 r < 0 := by
   by_cases h : r ∈ D 0 1
   · exact (mF.mp h).2
   · simp only [kH h] at zF; split_ifs at zF <;> omega
  have yA : u 1 r * u 2 r < 0 := by
   by_cases h : r ∈ D 1 2
   · exact (mF.mp h).2
   · simp only [kH h] at zF; split_ifs at zF <;> omega
  have yz : u 2 r * u 0 r < 0 := by
   by_cases h : r ∈ D 2 0
   · exact (mF.mp h).2
   · simp only [kH h] at zF; split_ifs at zF <;> omega
  have yk : (u 0 r * u 1 r) * (u 1 r * u 2 r) * (u 2 r * u 0 r) < 0 :=
   mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg yB yA) yz
  have hq : (u 0 r * u 1 r * u 2 r) ^ 2 =
   (u 0 r * u 1 r) * (u 1 r * u 2 r) * (u 2 r * u 0 r) := by ring
  linarith only [yk, hq, sQ (u 0 r * u 1 r * u 2 r)]
 have y1 : ∀ i j, (D i j).card = ∑ r : Fin 3, if r ∈ D i j then 1 else 0 := fun i j => by
  simp
 have yj : (D 0 1).card + (D 1 2).card + (D 2 0).card ≤ 6 := by
  let hc := y1
  rw [hc 0 1, hc 1 2, hc 2 0, ← sAD, ← sAD]; exact lT (sL fun r _ => z1 r) (by simp)
 have zo : (D 0 1).card = 2 := by
  have := z2 0 1 (by simp); have := z2 1 2 (by simp); have := z2 2 0 (by simp); omega
 have zY : (D 1 2).card = 2 := by
  have := z2 0 1 (by simp); have := z2 1 2 (by simp); have := z2 2 0 (by simp); omega
 have zn : (D 2 0).card = 2 := by
  have := z2 0 1 (by simp); have := z2 1 2 (by simp); have := z2 2 0 (by simp); omega
 have z6 : ∀ i j : Fin 3, (D i j).card = 2 → ∃ r : Fin 3, D i j = univ.erase r := fun i j hc => by
  have : (univ \ D i j).card = 1 := by rw [card_sdiff, inter_univ, hc]; norm_num
  rcases kV.mp this with ⟨r, hr⟩
  refine ⟨r, Finset.ext fun x => ⟨fun hx => eE.mpr ⟨fun he => ?_, mU _⟩, fun hx => ?_⟩⟩
  · have : x ∈ univ \ D i j := by rw [hr]; simp [he]
    exact (j4.mp this).2 hx
  · by_contra ys
    have : x ∈ univ \ D i j := j4.mpr ⟨mU _, ys⟩; rw [hr, eS0] at this
    exact (eE.mp hx).1 this
 rcases z6 1 2 zY with ⟨r0, hr0⟩; rcases z6 2 0 zn with ⟨r1, hr1⟩; rcases z6 0 1 zo with ⟨r2, hr2⟩
 have zd : ∀ rx : Fin 3, ¬((if rx ∈ D 0 1 then 1 else 0) + (if rx ∈ D 1 2 then 1 else 0) +
   (if rx ∈ D 2 0 then 1 else 0) ≤ (1 : ℕ)) := fun rx h1 => by
  have yn : (D 0 1).card + (D 1 2).card + (D 2 0).card ≤ 5 := by
   rw [y1 0 1, y1 1 2, y1 2 0, ← sAD, ← sAD, f3]
   have c0 := z1 0; have c1 := z1 1; have c2 := z1 2
   fin_cases rx <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1; omega)
  omega
 have zt : r0 ≠ r1 := fun he => by
  subst he; refine zd r0 ?_
  have a : r0 ∉ D 1 2 := (by simp [hr0]); have b : r0 ∉ D 2 0 := (by simp [hr1])
  rw [kH a, kH b]; split_ifs <;> omega
 have zq : r1 ≠ r2 := fun he => by
  subst he; refine zd r1 ?_
  have a : r1 ∉ D 2 0 := (by simp [hr1]); have b : r1 ∉ D 0 1 := (by simp [hr2])
  rw [kH a, kH b]; split_ifs <;> omega
 have zr : r0 ≠ r2 := fun he => by
  subst he; refine zd r0 ?_
  have a : r0 ∉ D 1 2 := (by simp [hr0]); have b : r0 ∉ D 0 1 := (by simp [hr2])
  rw [kH a, kH b]; split_ifs <;> omega
 have z4 : ({r0, r1, r2} : Finset (Fin 3)) = univ := kG _
  (by rw [card_insert_of_notMem (by simp [zt, zr]), card_pair zq]; rfl)
 have z0 : ∀ i : Fin 3, u i r0 ^ 2 + u i r1 ^ 2 + u i r2 ^ 2 = 1 := fun i => by
  have h1 : ‖u i‖ ^ 2 = 1 := by rw [y2 i]; norm_num
  rw [q9, ← z4, Finset.sum_insert (by simp [zt, zr]), sK zq] at h1; linarith
 have zc : ∀ (i j ra rb rc : Fin 3),
  ({ra, rb, rc} : Finset (Fin 3)) = univ → D i j = univ.erase rc →
  ∀ r : Fin 3, r ≠ ra → r ≠ rb → 0 ≤ u i r * u j r := fun i j ra rb rc hu hd r h1 h2 => by
  have yo : r = rc := by
   simpa [h1, h2] using (hu ▸ mU r : r ∈ ({ra, rb, rc} : Finset (Fin 3)))
  subst yo; by_contra zR
  have : r ∈ D i j := mF.mpr ⟨mU _, lO zR⟩; simp [hd] at this
 rcases qu zt (zc 0 1 r0 r1 r2 z4 hr2) (zh 0 1 (by simp)) with ⟨t01, y5, zK⟩
 rcases qu zq (zc 1 2 r1 r2 r0 (by rw [← z4]; ext x; simp; tauto) hr0)
  (zh 1 2 (by simp)) with ⟨t12, y4, zJ⟩
 rcases qu zr.symm (zc 2 0 r2 r0 r1 (by rw [← z4]; ext x; simp; tauto) hr1)
  (zh 2 0 (by simp)) with ⟨t20, y3, zI⟩
 have zw := q1f (aN (u 0 r0)) (aN (u 1 r0)) (aN (u 0 r1)) (aN (u 1 r1)) y5
 have zv := q1f (aN (u 1 r1)) (aN (u 2 r1)) (aN (u 1 r2)) (aN (u 2 r2)) y4
 have zu := q1f (aN (u 2 r2)) (aN (u 0 r2)) (aN (u 2 r0)) (aN (u 0 r0)) y3
 have zE : m ^ 2 ≤ (2 / 3) * (u 0 r0 ^ 2 + u 1 r1 ^ 2) + (4 / 3) * (u 0 r1 ^ 2 + u 1 r0 ^ 2) := by
  simpa only [sA] using lT (pL (by linarith only [hm1]) zK 2) zw.1
 have zD : m ^ 2 ≤ (2 / 3) * (u 1 r1 ^ 2 + u 2 r2 ^ 2) + (4 / 3) * (u 1 r2 ^ 2 + u 2 r1 ^ 2) := by
  simpa only [sA] using lT (pL (by linarith only [hm1]) zJ 2) zv.1
 have zC : m ^ 2 ≤ (2 / 3) * (u 2 r2 ^ 2 + u 0 r0 ^ 2) + (4 / 3) * (u 2 r0 ^ 2 + u 0 r2 ^ 2) := by
  simpa only [sA] using lT (pL (by linarith only [hm1]) zI 2) zu.1
 have h3m : 3 * m ^ 2 ≤ 4 := by linarith only [zE, zD, zC, z0 0, z0 1, z0 2]
 have zz : m ^ 2 = 3 * d ^ 2 := by
  simp only [m, kZ]; rw [wP, sS (by norm_num : (0 : ℝ) ≤ 3)]
 have zT : d ≤ 2 / 3 := lG fun hg => absurd (sq_lt_sq' (by linarith) hg) (by linarith)
 refine ⟨zT, fun yf => ?_⟩
 have zf : m ^ 2 = 4 / 3 := by rw [zz, yf]; norm_num
 have zX : m ^ 2 = (2 / 3) * (|u 0 r0| ^ 2 + |u 1 r1| ^ 2) +
  (4 / 3) * (|u 0 r1| ^ 2 + |u 1 r0| ^ 2) := by
  simp only [sA]; linarith only [zE, zD, zC, z0 0, z0 1, z0 2, zf]
 have zW : m ^ 2 = (2 / 3) * (|u 1 r1| ^ 2 + |u 2 r2| ^ 2) +
  (4 / 3) * (|u 1 r2| ^ 2 + |u 2 r1| ^ 2) := by
  simp only [sA]; linarith only [zE, zD, zC, z0 0, z0 1, z0 2, zf]
 have zV : m ^ 2 = (2 / 3) * (|u 2 r2| ^ 2 + |u 0 r0| ^ 2) +
  (4 / 3) * (|u 2 r0| ^ 2 + |u 0 r2| ^ 2) := by
  simp only [sA]; linarith only [zE, zD, zC, z0 0, z0 1, z0 2, zf]
 have za := zw.2 (by linarith only [zX, zf]) (lA zw.1 (zX ▸ pL (by linarith only [hm1]) zK 2))
 have z3 := zv.2 (by linarith only [zW, zf]) (lA zv.1 (zW ▸ pL (by linarith only [hm1]) zJ 2))
 have z9 := zu.2 (by linarith only [zV, zf]) (lA zu.1 (zV ▸ pL (by linarith only [hm1]) zI 2))
 have z8 : ∀ i r : Fin 3, |u i r| = 1 / sqrt 3 := fun i r => by
  have z5 : |u i r0| = |u i r1| ∧ |u i r1| = |u i r2| := by
   have s0 : |u 0 r0| = |u 0 r1| ∧ |u 0 r1| = |u 0 r2| :=
    ⟨za.2.2, by linarith only [za.2.2, z9.1, z9.2.1, z9.2.2]⟩
   have s1 : |u 1 r0| = |u 1 r1| ∧ |u 1 r1| = |u 1 r2| :=
    ⟨by linarith only [za.1, za.2.1, za.2.2], z3.2.2⟩
   have s2 : |u 2 r0| = |u 2 r1| ∧ |u 2 r1| = |u 2 r2| :=
    ⟨by linarith only [z9.2.1, z9.2.2, z3.1, z3.2.1, z3.2.2],
     by linarith only [z3.1, z3.2.1, z3.2.2]⟩
   fin_cases i
   · exact s0
   · exact s1
   · exact s2
  have y7 : |u i r0| ^ 2 = 1 / 3 := by
   have h1 := sA (u i r0); have h2 := sA (u i r1); have h3 := sA (u i r2)
   rw [← z5.1] at h2; rw [← z5.2, ← z5.1] at h3; linarith only [h1, h2, h3, z0 i]
  have y6 : (1 / sqrt (3 : ℝ)) ^ 2 = 1 / 3 := by rw [one_div, inv_pow, sS (by norm_num)]; norm_num
  have zG : |u i r0| = 1 / sqrt 3 := (sq_eq_sq₀ (aN _) (oD.mpr zm).le).mp (y7.trans y6.symm)
  have zN : r ∈ ({r0, r1, r2} : Finset (Fin 3)) := z4 ▸ mU _
  rcases kT.mp zN with rfl | zN
  · exact zG
  · rcases kT.mp zN with rfl | zN
    · exact z5.1.symm.trans zG
    · rw [eS0.mp zN]; exact z5.2.symm.trans (z5.1.symm.trans zG)
 exact q3p u (by linarith) zh zo zn z6 z8
/-- **Theorem 5**: Exact parity plateau `d(C, 3) = d(C, 4) = 2 / 3` and uniqueness on `C`. -/
theorem cube_three_and_four_eq_unique :
    jammingDepth unitCube 3 = 2 / 3 ∧
    jammingDepth unitCube 4 = 2 / 3 ∧
    (∀ u : Fin 3 → Euc 3,
      IsOptimalHoleConfig unitCube u ↔
        Function.Injective u ∧
          ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i : Fin 3, IsParityCornerNormal p (u i)) ∧
    (∀ u : Fin 4 → Euc 3,
      IsOptimalHoleConfig unitCube u ↔
        Function.Injective u ∧
          ∃ p : ℝ, (p = 1 ∨ p = -1) ∧ ∀ i : Fin 4, IsParityCornerNormal p (u i)) := by
 have h4 := q0h (n := 3) (by norm_num)
 have yl : jammingDepth uC 4 = 2 / 3 := (by simpa using h4.1); have hB : iB uC := qM
 have zm : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 have zQ : jammingDepth uC 4 ≤ jammingDepth uC 3 := qR hB.1 (by norm_num) (by norm_num)
 have yd : 2 / 3 ≤ jammingDepth uC 3 := yl ▸ zQ
 have ze := q3u
 have yb : jammingDepth uC 3 ≤ 2 / 3 := qQ (by norm_num) fun u d zi => (ze u d zi).1
 have ym : jammingDepth uC 3 = 2 / 3 := lA yb yd
 refine ⟨ym, yl, fun u => ?_, fun u => by simpa using h4.2 u⟩
 rw [IsOptimalHoleConfig, ym]
 refine ⟨fun zi => (ze u (2 / 3) zi).2 rfl, ?_⟩
 rintro ⟨yc, p, hp, zx⟩; change iA uC u (2 / 3); rw [q7 (by norm_num) (by norm_num) u (2 / 3)]
 refine ⟨by norm_num, fun i => ?_, fun i j zS => ?_⟩
 · rcases zx i with ⟨s, hs, _, he⟩; rw [he]; exact qH (by norm_num) hs
 · rcases zx i with ⟨s₁, hs₁, hp₁, h₁⟩; rcases zx j with ⟨s₂, hs₂, hp₂, h₂⟩
   rw [h₁, h₂, q04 (by norm_num) hs₁ hs₂]
   have zj : ∃ r, s₁ r ≠ s₂ r := by
    by_contra yh
    have yw : s₁ = s₂ := funext fun r => kO.mp fun h => yh ⟨r, h⟩
    exact zS (yc (by rw [h₁, h₂, yw]))
   have ye : 2 ≤ (univ.filter fun r : Fin 3 => s₁ r ≠ s₂ r).card := by
    by_contra zR
    rcases zj with ⟨r₀, hr₀⟩
    have yg : (univ.filter fun r : Fin 3 => s₁ r ≠ s₂ r).card = 1 := by
     have y8 : 0 < (univ.filter fun r : Fin 3 => s₁ r ≠ s₂ r).card :=
      card_pos.mpr ⟨r₀, mF.mpr ⟨mU _, hr₀⟩⟩
     omega
    rcases kV.mp yg with ⟨rx, zL⟩
    have zB : ∀ r : Fin 3, r ≠ rx → s₁ r = s₂ r := fun r yu => by
     by_contra yt
     have : r ∈ univ.filter fun r => s₁ r ≠ s₂ r := mF.mpr ⟨mU _, yt⟩
     rw [zL, eS0] at this; exact yu this
    have zZ : s₁ rx = -s₂ rx := by
     have ya : rx ∈ univ.filter (fun r : Fin 3 => s₁ r ≠ s₂ r) := by
      rw [zL]; exact mem_singleton_self rx
     have hne' : s₁ rx ≠ s₂ rx := (mF.mp ya).2
     rcases hs₁ rx with h | h <;> rcases hs₂ rx with h' | h' <;> simp_all
    have yp : (∏ r : Fin 3, s₁ r) = -(∏ r : Fin 3, s₂ r) := by
     rw [Fin.prod_univ_three, Fin.prod_univ_three]
     fin_cases rx <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at zZ zB
     · rw [zZ, zB 1 (by omega), zB 2 (by omega)]; ring
     · rw [zB 0 (by omega), zZ, zB 2 (by omega)]; ring
     · rw [zB 0 (by omega), zB 1 (by omega), zZ]; ring
    rw [hp₁, hp₂] at yp; rcases hp with rfl | rfl <;> linarith
   have yy : (2 : ℝ) ≤ ((univ.filter fun r : Fin 3 => s₁ r ≠ s₂ r).card : ℝ) := by
    exact_mod_cast ye
   have he : sqrt (3 : ℝ) * (2 / 3) = 2 / sqrt 3 := by
    rw [eQ zm.ne']
    calc sqrt (3 : ℝ) * (2 / 3) * sqrt 3 = sqrt (3 : ℝ) ^ 2 * (2 / 3) := by ring
      _ = 2 := by rw [sS (by norm_num)]; norm_num
   push_cast; rw [he]; exact dR yy zm.le
private noncomputable def q0O : Fin 5 → Fin 3 → ℝ
  | 0 => ![-37677, 43400, 81835]
  | 1 => ![-28620, 73452, -61529]
  | 2 => ![-70524, -67304, -22284]
  | 3 => ![69965, -38533, -60167]
  | 4 => ![42938, -32210, 84373]
private noncomputable def q0H : Fin 5 → ℝ
  | 0 => 500002089 / 5000
  | 1 => 125000741 / 1250
  | 2 => 1000001983 / 10000
  | 3 => 999998061 / 10000
  | 4 => 499998977 / 5000
private noncomputable def q1r : ℕ → ℕ → ℝ
  | 0, 1 => 21459 / 50000
  | 0, 2 => 15199 / 25000
  | 0, 3 => 4703 / 10000
  | 0, 4 => 53263 / 100000
  | 1, 2 => 5977 / 12500
  | 1, 3 => 34409 / 100000
  | 1, 4 => 57829 / 100000
  | 2, 3 => 49801 / 100000
  | 2, 4 => 9461 / 25000
  | 3, 4 => 58373 / 100000
  | _, _ => 1 / 2
private lemma q0C : 439 / (625 * sqrt 3) < jammingDepth uC 5 := by
 have he : 439 / (625 * sqrt (3 : ℝ)) = (439 / 625) / sqrt 3 := (by ring); rw [he]
 refine q0B (by norm_num) q0O q0H (439 / 625) (by norm_num)
   (fun i => by fin_cases i <;> dsimp [q0H] <;> norm_num)
   (fun i => by fin_cases i <;> dsimp [q0O] <;> norm_num)
   (fun i => by fin_cases i <;> dsimp [q0O, q0H] <;> norm_num1)
   (fun i j z1 => by
    have z0 : ∀ a b : Fin 5, a < b → 439 / 625 < 2 * (
      (if q0O a 0 * q0O b 0 < 0 then min (q1r a.1 b.1 * (|q0O a 0| / q0H a))
        ((1 - q1r a.1 b.1) * (|q0O b 0| / q0H b)) else 0) +
      (if q0O a 1 * q0O b 1 < 0 then min (q1r a.1 b.1 * (|q0O a 1| / q0H a))
        ((1 - q1r a.1 b.1) * (|q0O b 1| / q0H b)) else 0) +
      (if q0O a 2 * q0O b 2 < 0 then min (q1r a.1 b.1 * (|q0O a 2| / q0H a))
        ((1 - q1r a.1 b.1) * (|q0O b 2| / q0H b)) else 0)) := fun a b hab => by
     fin_cases a <;> fin_cases b <;> first | exact absurd hab (by dsimp; omega) |
       (dsimp [q0O, q0H, q1r]; norm_num1; simp only [if_true, if_false, min_def]
        norm_num1; simp only [if_true, if_false]; norm_num1)
    refine ⟨q1r i.1 j.1,
     by unfold q1r; split <;> norm_num1,
     by unfold q1r; split <;> norm_num1,
     by rw [f3]; exact z0 i j z1⟩)
private lemma q1E {y1 z₁ z₂ y2 a3 c3 : ℝ} (hy1 : 3507 / 10000 ≤ y1) (_ : 0 ≤ c3)
  (ze : z₁ ^ 2 ≤ 1 - (3507 / 10000) ^ 2 - y1 ^ 2)
  (zb : (3507 / 5000) * z₁ ≤ z₂ * (2 * z₁ - 3507 / 5000) ∧ 0 < 2 * z₁ - 3507 / 5000)
  (zd : y2 ^ 2 ≤ 1 - (3507 / 10000) ^ 2 - z₂ ^ 2)
  (za : (3507 / 5000) * y2 ≤ a3 * (2 * y2 - 3507 / 5000) ∧ 0 < 2 * y2 - 3507 / 5000)
  (hn2 : 2 * a3 ^ 2 + c3 ^ 2 = 1)
  (z2 : c3 ≤ y1 → (3507 / 5000) * (y1 + a3) ≤ 2 * y1 * (a3 + c3)) : False := by
 have h1 : z₁ ≤ 83194 / 100000 - (5169 / 10000) * (y1 - 43 / 100) := by
  have hq : 1 - (3507 / 10000) ^ 2 - y1 ^ 2 <
   (83194 / 100000 - (5169 / 10000) * (y1 - 43 / 100)) ^ 2 := by
   have z3 : (83194 / 100000 - (5169 / 10000) * (y1 - 43 / 100)) ^ 2 -
    (1 - (3507 / 10000) ^ 2 - y1 ^ 2) =
    (126718561 / 100000000) * (y1 - 5449195983 / 12671856100) ^ 2 +
     185679438489 / 12671856100000000 := by ring
   linarith only [z3, sQ (y1 - 5449195983 / 12671856100)]
  have hp : 0 < 83194 / 100000 - (5169 / 10000) * (y1 - 43 / 100) := by
   have : y1 ≤ 1 := (by nlinarith only [ze, sQ z₁, hy1]); linarith only [this]
  exact lG fun hg => by linarith only [ze, hq, pL hp.le hg.le 2]
 have h2 : 60625 / 100000 + (5315 / 10000) * (83194 / 100000 - z₁) ≤ z₂ := by
  have hq : (60625 / 100000 + (5315 / 10000) * (83194 / 100000 - z₁)) *
   (2 * z₁ - 3507 / 5000) < (3507 / 5000) * z₁ := by
   have z3 : (3507 / 5000) * z₁ -
    (60625 / 100000 + (5315 / 10000) * (83194 / 100000 - z₁)) * (2 * z₁ - 3507 / 5000) =
    (1063 / 1000) * (z₁ - 22103079 / 26575000) ^ 2 + 50935348791 / 2657500000000000 := by ring
   linarith only [z3, sQ (z₁ - 22103079 / 26575000)]
  exact lG fun hg => by linarith only [hq, pG hg zb.2, zb.1]
 have h3 : y2 ≤ 71378 / 100000 - (8494 / 10000) * (z₂ - 60625 / 100000) := by
  have hq : 1 - (3507 / 10000) ^ 2 - z₂ ^ 2 <
   (71378 / 100000 - (8494 / 10000) * (z₂ - 60625 / 100000)) ^ 2 := by
   have z3 : (71378 / 100000 - (8494 / 10000) * (z₂ - 60625 / 100000)) ^ 2 -
    (1 - (3507 / 10000) ^ 2 - z₂ ^ 2) =
    (43037009 / 25000000) * (z₂ - 4174728801 / 6885921440) ^ 2 +
     196940783389 / 17214803600000000 := by ring
   linarith only [z3, sQ (z₂ - 4174728801 / 6885921440)]
  have hp : 0 < 71378 / 100000 - (8494 / 10000) * (z₂ - 60625 / 100000) := by
   have : z₂ ≤ 1 := (by nlinarith only [zd, sQ y2]); linarith only [this]
  exact lG fun hg => by linarith only [zd, hq, pL hp.le hg.le 2]
 have h4 : 5956 / 10000 + (218 / 1000) * y1 ≤ a3 := by
  have hq : (68941 / 100000 + (9345 / 10000) * (71378 / 100000 - y2)) *
   (2 * y2 - 3507 / 5000) < (3507 / 5000) * y2 := by
   have z3 : (3507 / 5000) * y2 -
    (68941 / 100000 + (9345 / 10000) * (71378 / 100000 - y2)) * (2 * y2 - 3507 / 5000) =
    (1869 / 1000) * (y2 - 4167083 / 5840625) ^ 2 + 108127479431 / 4672500000000000 := by ring
   linarith only [z3, sQ (y2 - 4167083 / 5840625)]
  have ha : 68941 / 100000 + (9345 / 10000) * (71378 / 100000 - y2) ≤ a3 :=
   lG fun hg => by linarith only [hq, pG hg za.2, za.1]
  have z1 : 60625 / 100000 + (5315 / 10000) * ((5169 / 10000) * (y1 - 43 / 100)) ≤ z₂ := by
   linarith only [h1, h2]
  have z0 : y2 ≤ 71378 / 100000 -
   (8494 / 10000) * ((5315 / 10000) * ((5169 / 10000) * (y1 - 43 / 100))) := by
   linarith only [z1, h3]
  linarith only [ha, z0, hy1]
 have z4 : c3 ≤ y1 := by
  have z8 : 67 / 100 ≤ a3 := by linarith only [h4, hy1]
  have z5 : c3 ^ 2 < (3507 / 10000) ^ 2 := by
   linarith only [hn2, pL (by norm_num1) z8 2]
  exact lT (lO fun hg => by linarith only [z5, pL (by norm_num1) hg 2]).le hy1
 have zc := z2 z4
 let L : ℝ := 5956 / 10000 + (218 / 1000) * y1
 let C : ℝ := 2235 / 10000 - (135 / 100) * (y1 - 43 / 100)
 have hd : 0 ≤ a3 - L := by simp only [L]; linarith only [h4]
 have zg : 2 * y1 * C < (3507 / 5000) * y1 - (2 * y1 - 3507 / 5000) * L := by
  have z3 : (3507 / 5000) * y1 - (2 * y1 - 3507 / 5000) * L - 2 * y1 * C =
   (283 / 125) * (y1 - 4862237 / 11320000) ^ 2 +
    3518699831 / 56600000000000 := by simp only [C, L]; ring
  linarith only [z3, sQ (y1 - 4862237 / 11320000)]
 have z6 : C - (a3 - L) ≤ c3 := by
  have hd2 : (2 * y1 - 3507 / 5000) * (a3 - L) ≤ 2 * y1 * (a3 - L) := by linarith only [hd]
  have zf : 2 * y1 * (C - (a3 - L)) ≤ 2 * y1 * c3 := by linarith only [zg, zc, hd2]
  exact lG fun hg => by linarith only [zf, pF hg (by linarith only [hy1] : 0 < 2 * y1)]
 have hq : 1 < 2 * L ^ 2 + C ^ 2 := by
  have z3 : 2 * L ^ 2 + C ^ 2 - 1 = (479387 / 250000) * (y1 - 1032148 / 2396935) ^ 2 +
    19822889 / 59923375000 := by simp only [C, L]; ring
  linarith only [z3, sQ (y1 - 1032148 / 2396935)]
 by_cases zh : 0 ≤ C - (a3 - L)
 · have z5 : (C - (a3 - L)) ^ 2 ≤ c3 ^ 2 := pL zh z6 2
   have z9 : 0 ≤ 2 * L - C := by simp only [L, C]; linarith only [hy1]
   have z3 : 2 * a3 ^ 2 + (C - (a3 - L)) ^ 2 =
    2 * L ^ 2 + C ^ 2 + 3 * (a3 - L) ^ 2 + 2 * (2 * L - C) * (a3 - L) := by ring
   linarith only [hn2, hq, z5, z3, sQ (a3 - L), mN z9 hd]
 · have z7 : 71 / 100 < a3 := by
    by_cases hy : y1 ≤ 55 / 100
    · simp only [L, C] at zh; linarith only [zh, hy]
    · linarith only [h4, hy]
   linarith only [hn2, pL (by norm_num1) z7.le 2, sQ c3]
private lemma q0Y (u : Fin 5 → Euc 3) (d : ℝ) (zp : iZ u) (zv : iA uC u d) :
  d < 3507 / (5000 * sqrt 3) := by
 have zy : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num); by_contra zG
 have zd : 3507 / (5000 * sqrt 3) ≤ d := lG zG
 let m : ℝ := 3507 / 5000
 have zc : m ≤ sqrt ((3 : ℕ) : ℝ) * d := by
  have h1 := mL zd zy.le
  have he : sqrt (3 : ℝ) * (3507 / (5000 * sqrt 3)) = m := by simp only [m]; field_simp [zy.ne']
  simpa only [kZ] using lT he.symm.le h1
 rcases (q7 (by norm_num) (by norm_num) u d).mp zv with ⟨_, zB, zq⟩
 rcases zp with ⟨_, s, σ, pm, hs, z1⟩
 let w : Fin 5 → Euc 3 := fun i => cubeSymm s σ (u (pm i))
 rcases z1 with ⟨z8, z7, zm, z6, z5, zl, z4, _, zk, zh, zg, zf, _, zj, zi, z2⟩
 have ze : ∀ i, w i 0 ^ 2 + w i 1 ^ 2 + w i 2 ^ 2 = 1 := fun i => by
  have h1 : ‖w i‖ = 1 := by simp only [w, q1q hs, zB]
  have h2 : ‖w i‖ ^ 2 = 1 := by rw [h1]; norm_num
  rwa [q9, f3] at h2
 have z0 : ∀ i j : Fin 5, i ≠ j → m ≤ cubePairSep (w i) (w j) := fun i j zF => by
  simp only [w, q18 hs]; exact lT zc (zq (pm i) (pm j) (pm.injective.ne zF))
 let x1 : ℝ := -w 0 0; let y1 : ℝ := w 0 1; let z₁ : ℝ := w 0 2
 let x2 : ℝ := -w 1 0; let y2 : ℝ := w 1 1; let z₂ : ℝ := -w 1 2
 let a3 : ℝ := -w 2 0; let c3 : ℝ := -w 2 2
 have g9 : 0 ≤ x1 := by simp only [x1]; linarith
 have g6 : 0 ≤ y1 := z7; have gA : 0 ≤ z₁ := zm
 have gC : 0 ≤ x2 := by simp only [x2]; linarith
 have g7 : 0 ≤ y2 := z5; have gD : 0 ≤ z₂ := (by simp only [z₂]; linarith)
 have gB : 0 ≤ a3 := by simp only [a3]; linarith
 have g8 : 0 ≤ c3 := by simp only [c3]; linarith
 have hn0 : x1 ^ 2 + y1 ^ 2 + z₁ ^ 2 = 1 := by simp only [x1, y1, z₁, neg_sq]; exact ze 0
 have hn1 : x2 ^ 2 + y2 ^ 2 + z₂ ^ 2 = 1 := by simp only [x2, y2, z₂, neg_sq]; exact ze 1
 have zE : 2 * a3 ^ 2 + c3 ^ 2 = 1 := by
  have := ze 2; rw [z2] at this; simp only [a3, c3, neg_sq]; linarith only [this]
 rcases qu (r1 := 0) (r2 := 1) (by simp)
   (fun r h0 h1 => by
    have : r = 2 := by fin_cases r <;> simp_all
    subst this; rw [zf]; exact mul_self_nonneg _)
   (z0 0 4 (by simp)) with ⟨t04, zo, z9⟩
 have g5 : m / 2 ≤ x1 := by
  have h := q0j zo z9; have ha : |w 0 0| = x1 := (by rw [← kE (w 0 0)]; exact aG g9)
  have hb : |w 4 1| = x1 := by rw [zg]; exact ha
  rwa [ha, hb, max_self] at h
 have g3 : m / 2 ≤ y1 := by
  have h1 : min (t04 * |w 0 0|) ((1 - t04) * |w 4 0|) ≤ (1 - t04) * y1 := by
   have : |w 4 0| = y1 := by rw [zh]; exact aG g6
   rw [← this]; exact mJ _ _
  have h2 : min (t04 * |w 0 1|) ((1 - t04) * |w 4 1|) ≤ t04 * y1 := by
   have : |w 0 1| = y1 := aG g6; rw [← this]; exact mI _ _
  have zz := add_le_add h1 h2; rw [show (1 - t04) * y1 + t04 * y1 = y1 by ring] at zz
  have zb : 2 * (min (t04 * |w 0 0|) ((1 - t04) * |w 4 0|) +
   min (t04 * |w 0 1|) ((1 - t04) * |w 4 1|)) ≤ 2 * y1 := by linarith [zz]
  have := lT z9 zb; dsimp only [m] at this ⊢; linarith
 rcases qu (r1 := 0) (r2 := 1) (by simp)
   (fun r h0 h1 => by
    have : r = 2 := by fin_cases r <;> simp_all
    subst this; rw [zi]; exact mul_self_nonneg _)
   (z0 1 3 (by simp)) with ⟨t13, zn, zr⟩
 have g4 : m / 2 ≤ x2 := by
  have h := q0j zn zr; have ha : |w 1 0| = x2 := (by rw [← kE (w 1 0)]; exact aG gC)
  have hb : |w 3 1| = x2 := by rw [zj]; exact ha
  rwa [ha, hb, max_self] at h
 have zD : m * z₁ ≤ z₂ * (2 * z₁ - m) ∧ 0 < 2 * z₁ - m := by
  have zu := qq (by simp only [m]; norm_num)
    (fun r zt => by
     fin_cases r
     · exact kS z6 z8
     · exact mN z5 z7
     · exact (zt rfl).elim)
    (z0 1 0 (by simp))
  have ha : |w 1 2| = z₂ := by rw [← kE (w 1 2)]; exact aG gD
  have hb : |w 0 2| = z₁ := aG gA
  have gE : m ≤ hm z₂ z₁ := by simpa only [Fin.reduceFinMk, ha, hb] using zu
  rcases q03 gD gA (by norm_num : 0 < m) gE with ⟨h2z, z3⟩
  exact ⟨(dI (bP.mpr h2z)).mp z3, bP.mpr h2z⟩
 have zC : m * y2 ≤ a3 * (2 * y2 - m) ∧ 0 < 2 * y2 - m := by
  have zu := qq (by simp only [m]; norm_num)
    (fun r zt => by
     fin_cases r
     · exact kS z4 z6
     · exact (zt rfl).elim
     · exact kS zk zl)
    (z0 2 1 (by simp))
  have ha : |w 2 1| = a3 := by rw [z2, ← kE (w 2 0)]; exact aG gB
  have hb : |w 1 1| = y2 := aG g7
  have gE : m ≤ hm a3 y2 := by simpa only [Fin.mk_one, ha, hb] using zu
  rcases q03 gB g7 (by norm_num : 0 < m) gE with ⟨h2y, z3⟩
  exact ⟨(dI (bP.mpr h2y)).mp z3, bP.mpr h2y⟩
 rcases qu (r1 := 1) (r2 := 2) (by simp)
   (fun r h1 h2 => by
    have : r = 0 := by fin_cases r <;> simp_all
    subst this; exact kS z8 z4)
   (z0 0 2 (by simp)) with ⟨_, _, za⟩
 rw [show |w 0 1| = y1 from aG g6,
  show |w 2 1| = a3 by rw [z2, ← kE (w 2 0)]; exact aG gB,
  show |w 2 2| = c3 by rw [← kE (w 2 2)]; exact aG g8] at za
 have zx : (3507 / 10000 : ℝ) ^ 2 ≤ x1 ^ 2 :=
  pL (by norm_num1) (by simp only [m] at g5; linarith only [g5]) 2
 have zw : (3507 / 10000 : ℝ) ^ 2 ≤ x2 ^ 2 :=
  pL (by norm_num1) (by simp only [m] at g4; linarith only [g4]) 2
 simp only [m] at g3 zD zC
 exact q1E (by linarith only [g3]) g8 (by linarith only [hn0, zx]) zD
  (by linarith only [hn1, zw]) zC zE
   fun zH => q1A gB g8 zH za
private def q0v (a b : Fin 3 → Bool) : ℕ := (univ.filter fun r : Fin 3 => a r ≠ b r).card
private lemma q1a (a b : Fin 3 → Bool) : q0v a b = q0v b a :=
  cA Finset.card (Finset.ext fun r => by simp [ne_comm])
private lemma qK (a b : Fin 3 → Bool) : q0v a b = 1 ↔ ∃ r0 : Fin 3,
  b = Function.update a r0 (!a r0) := by
 constructor
 · intro hc; rcases kV.mp hc with ⟨r0, hr0⟩
   refine ⟨r0, funext fun r => ?_⟩
   by_cases hr : r = r0
   · subst hr
     have z1 : r ∈ univ.filter (fun x => a x ≠ b x) := by rw [hr0]; exact mem_singleton_self r
     have z0 : a r ≠ b r := (mF.mp z1).2
     simp only [uS]; revert z0; cases a r <;> cases b r <;> simp
   · rw [uN hr]; by_contra z0
     have : r ∈ univ.filter fun x => a x ≠ b x := mF.mpr ⟨mU _, Ne.symm z0⟩
     rw [hr0, eS0] at this; exact hr this
 · rintro ⟨r0, rfl⟩
   have : (univ.filter fun r : Fin 3 => a r ≠ Function.update a r0 (!a r0) r) = {r0} :=
     Finset.ext fun r => by
     by_cases hr : r = r0
     · subst hr; simp
     · simp [hr]
   rw [q0v, this, card_singleton]
private lemma q1B (r : Fin 3) (c : Bool) :
  (univ.filter fun b : Fin 3 → Bool => b r = c).card = 4 := by
 let A := univ.filter fun b : Fin 3 → Bool => b r = c
 let B := univ.filter fun b : Fin 3 → Bool => ¬b r = c
 have z1 : A.card = B.card := Finset.card_bij (fun b _ => Function.update b r (!b r))
  (fun b hb => by simp [B, (mF.mp hb).2])
  (fun a _ b _ h => funext fun x => by
   have := k0 h x; by_cases hx : x = r <;> [subst hx; skip] <;> simpa [*] using this)
  (fun b hb => ⟨Function.update b r (!b r), by
   have z0 := (mF.mp hb).2; simp only [A, mF, mU, true_and, uS]
   revert z0; cases b r <;> cases c <;> simp,
   funext fun x => by by_cases hx : x = r <;> simp [hx]⟩)
 have z2 : A.card + B.card = (univ : Finset (Fin 3 → Bool)).card :=
  k1 _
 have h8 : (univ : Finset (Fin 3 → Bool)).card = 8 := by rw [fC, k9, fF, kA]; norm_num
 linarith
private lemma q1u (S : Finset (Fin 3 → Bool)) (tr1 tr2 : Fin 3 → Bool)
  (zh : S.card = 6) (z0 : ∀ b, b ∈ S ↔ b ≠ tr1 ∧ b ≠ tr2) (h1 : q0v tr1 tr2 = 1) :
  (∑ i ∈ S, ∑ r : Fin 3, if Function.update i r (!i r) ∈ S then (1 : ℕ) else 0) = 14 := by
 have z3 : ∀ b ∈ S, (∑ r : Fin 3, if Function.update b r (!b r) ∈ S then (1 : ℕ) else 0) +
   (if q0v b tr1 = 1 then 1 else 0) + (if q0v b tr2 = 1 then 1 else 0) = 3 := fun b _ => by
  have za : ∀ r : Fin 3, (if Function.update b r (!b r) ∈ S then (1 : ℕ) else 0) +
    (if Function.update b r (!b r) = tr1 then 1 else 0) +
    (if Function.update b r (!b r) = tr2 then 1 else 0) = 1 := fun r => by
   have zc : tr1 ≠ tr2 := fun he => by subst he; simp [q0v] at h1
   simp only [z0]
   by_cases e1 : Function.update b r (!b r) = tr1
   · simp [e1, zc]
   · by_cases e2 : Function.update b r (!b r) = tr2
     · simp [e2, zc.symm]
     · simp [e1, e2]
  have z2 : (∑ r : Fin 3, ((if Function.update b r (!b r) ∈ S then (1 : ℕ) else 0) +
   (if Function.update b r (!b r) = tr1 then 1 else 0) +
   (if Function.update b r (!b r) = tr2 then 1 else 0))) = 3 := by simp [za]
  have zk : ∀ τ : Fin 3 → Bool, (∑ r : Fin 3,
    if Function.update b r (!b r) = τ then (1 : ℕ) else 0) =
    if q0v b τ = 1 then 1 else 0 := fun τ => by
   by_cases hh : q0v b τ = 1
   · rcases (qK b τ).mp hh with ⟨r0, hr0⟩; rw [kI hh, sum_eq_single r0]
     · simp [hr0]
     · intro r _ hr; rw [kH]; intro he
       have := k0 (he.trans hr0) r; simp [hr] at this
     · simp
   · rw [kH hh]; refine sum_eq_zero fun r _ => kH fun he => hh ((qK b τ).mpr ⟨r, he.symm⟩)
  simp only [sAD, zk] at z2; exact z2
 have z1 : ∀ a c : Fin 3 → Bool, (∀ b, b ∈ S ↔ b ≠ a ∧ b ≠ c) → q0v a c = 1 →
  (S.filter fun b => q0v b a = 1).card = 2 := fun a c ze zg => by
  rcases (qK a c).mp zg with ⟨rx, z5⟩
  obtain ⟨ra, rb, z8, z7, z6⟩ : ∃ ra rb : Fin 3, ra ≠ rb ∧ ra ≠ rx ∧ rb ≠ rx := by
   fin_cases rx
   · exact ⟨1, 2, by simp, by simp, by simp⟩
   · exact ⟨0, 2, by simp, by simp, by simp⟩
   · exact ⟨0, 1, by simp, by simp, by simp⟩
  have zf : (S.filter fun b => q0v b a = 1) = {Function.update a ra (!a ra),
    Function.update a rb (!a rb)} := by
   ext b; simp only [mF, ze, kT, eS0]
   refine ⟨fun ⟨⟨_, zd⟩, z9⟩ => ?_, fun zb => ?_⟩
   · rw [q1a, qK] at z9; rcases z9 with ⟨r, rfl⟩
     by_cases h1' : r = ra
     · exact oI (h1' ▸ rfl)
     · by_cases h2' : r = rb
       · exact oR (h2' ▸ rfl)
       · have : r = rx := by
          have := Fin.val_ne_of_ne h1'; have := Fin.val_ne_of_ne h2'
          have := Fin.val_ne_of_ne z8; have := Fin.val_ne_of_ne z7
          have := Fin.val_ne_of_ne z6; omega
         exact (zd (this ▸ z5.symm)).elim
   · rcases zb with rfl | rfl
     · exact ⟨⟨fun h => by have := k0 h ra; simp at this,
        fun h => by have := k0 (h.trans z5) ra; simp [z7] at this⟩,
        by rw [q1a, qK]; exact ⟨ra, rfl⟩⟩
     · exact ⟨⟨fun h => by have := k0 h rb; simp at this,
        fun h => by have := k0 (h.trans z5) rb; simp [z6] at this⟩,
        by rw [q1a, qK]; exact ⟨rb, rfl⟩⟩
  rw [zf, card_pair fun h => by have := k0 h ra; simp [z8] at this]
 have zj := z1 tr1 tr2 z0 h1
 have zi := z1 tr2 tr1 (fun b => by rw [z0]; exact and_comm) (by rwa [q1a])
 have z4 : (∑ b ∈ S, ((∑ r : Fin 3, if Function.update b r (!b r) ∈ S then (1 : ℕ) else 0) +
  (if q0v b tr1 = 1 then 1 else 0) + (if q0v b tr2 = 1 then 1 else 0))) = 18 := by
  rw [sG rfl z3, sC, zh]; norm_num
 rw [sAD, sAD] at z4
 have e1 : (∑ b ∈ S, if q0v b tr1 = 1 then (1 : ℕ) else 0) = 2 := by simp [zj]
 have e2 : (∑ b ∈ S, if q0v b tr2 = 1 then (1 : ℕ) else 0) = 2 := by simp [zi]
 omega
private lemma q5s (S : Finset (Fin 3 → Bool)) (ym : S.card = 5)
  (zb : ∀ (r0 : Fin 3) (c : Bool), (S.filter fun b => b r0 = c).card ≤ 3)
  (zl : ∀ b ∈ S, ¬(∀ r : Fin 3, Function.update b r (!b r) ∈ S)) :
  ∃ z0 : Fin 3 → Bool, z0 ∈ S ∧ ∃ r0 r1 r2 : Fin 3,
   r0 ≠ r1 ∧ r1 ≠ r2 ∧ r0 ≠ r2 ∧ Function.update z0 r0 (!z0 r0) ∈ S ∧
   Function.update z0 r1 (!z0 r1) ∈ S ∧
   Function.update (fun r => !z0 r) r1 (z0 r1) ∈ S ∧
   Function.update (fun r => !z0 r) r0 (z0 r0) ∈ S := by
 have zm : ∀ r : Fin 3,
  (S.filter fun b => b r = false).card = 3 ∧ (S.filter fun b => b r = true).card = 2 ∨
  (S.filter fun b => b r = false).card = 2 ∧ (S.filter fun b => b r = true).card = 3 :=
  fun r => by
   have hs := k1 (s := S) (fun b => b r = false)
   have y4 : (S.filter fun b => ¬b r = false) = S.filter fun b => b r = true :=
    filter_congr fun b _ => by cases b r <;> simp
   rw [y4, ym] at hs; have := zb r false; have := zb r true; omega
 let z0 : Fin 3 → Bool := fun r => if (S.filter fun b => b r = true).card = 3 then true else false
 let C : Finset (Fin 3 → Bool) := univ \ S
 have yh : C.card = 3 := by
  rw [card_sdiff, inter_univ, ym, fC, k9, fF, kA]; norm_num
 have zg := q1B
 have z7 : ∀ r : Fin 3, (C.filter fun b => b r = z0 r).card = 1 := fun r => by
  have yC : (S.filter fun b => b r = z0 r).card = 3 := by
   rcases zm r with ⟨hf, ht⟩ | ⟨hf, ht⟩
   · have ye : z0 r = false := (by simp [z0, ht]); rwa [ye]
   · have ye : z0 r = true := (by simp [z0, ht]); rwa [ye]
  have zq : S ∪ C = univ := Finset.union_sdiff_of_subset (sV S)
  have : ((S ∪ C).filter fun b => b r = z0 r).card = 4 := by rw [zq, zg r (z0 r)]
  rw [Finset.filter_union, Finset.card_union_of_disjoint
   (Finset.disjoint_filter_filter Finset.disjoint_sdiff), yC] at this
  exact Nat.add_left_cancel (this.trans (show 3 + 1 = 4 from rfl).symm)
 let z1 : Fin 3 → Bool := fun r => !z0 r
 have ze : z0 ∈ S := by
  by_contra zE
  have yA : z0 ∈ C := j4.mpr ⟨mU _, zE⟩
  have zr : C ⊆ {z0, z1} := fun c zL => by
   by_cases yj : c = z0
   · simp [yj]
   · have zo : c = z1 := funext fun r => by
      by_contra zh
      have zJ : c r = z0 r :=
       by simp only [z1] at zh; revert zh; cases c r <;> cases z0 r <;> simp
      have h2 : 2 ≤ (C.filter fun b => b r = z0 r).card := by
       rw [← card_pair yj]
       refine card_le_card fun x hx => ?_
       rcases kT.mp hx with rfl | hx
       · exact mF.mpr ⟨zL, zJ⟩
       · rw [eS0.mp hx]; exact mF.mpr ⟨yA, rfl⟩
      linarith [z7 r]
     simp [zo]
  have := lT (card_le_card zr) (Finset.card_insert_le z0 {z1})
  rw [card_singleton, yh] at this; omega
 have zj : z1 ∈ C := by
  by_contra yu
  refine zl z0 ze fun r0 => ?_
  by_contra zE
  have zy : Function.update z0 r0 (!z0 r0) ∈ C := j4.mpr ⟨mU _, zE⟩
  obtain ⟨r1, r2, z5, z2, z4⟩ : ∃ r1 r2 : Fin 3, r1 ≠ r2 ∧ r1 ≠ r0 ∧ r2 ≠ r0 := by
   fin_cases r0
   · exact ⟨1, 2, by simp, by simp, by simp⟩
   · exact ⟨0, 2, by simp, by simp, by simp⟩
   · exact ⟨0, 1, by simp, by simp, by simp⟩
  have h1 : (C.filter fun b => b r1 = z0 r1) = {Function.update z0 r0 (!z0 r0)} :=
   (kL (Finset.singleton_subset_iff.mpr (mF.mpr ⟨zy, uN z2 _ _⟩))
    (by rw [z7 r1, card_singleton])).symm
  have h2 : (C.filter fun b => b r2 = z0 r2) = {Function.update z0 r0 (!z0 r0)} :=
   (kL (Finset.singleton_subset_iff.mpr (mF.mpr ⟨zy, uN z4 _ _⟩))
    (by rw [z7 r2, card_singleton])).symm
  have zr : C ⊆ {Function.update z0 r0 (!z0 r0), Function.update z1 r0 (z0 r0)} := fun c zL => by
    by_cases yd : c = Function.update z0 r0 (!z0 r0)
    · simp [yd]
    · have y6 : c r1 = !z0 r1 := by
       by_contra hn; have zJ : c r1 = z0 r1 := by revert hn; cases c r1 <;> cases z0 r1 <;> simp
       exact yd (eS0.mp (h1 ▸ mF.mpr ⟨zL, zJ⟩))
      have y5 : c r2 = !z0 r2 := by
       by_contra hn; have zJ : c r2 = z0 r2 := by revert hn; cases c r2 <;> cases z0 r2 <;> simp
       exact yd (eS0.mp (h2 ▸ mF.mpr ⟨zL, zJ⟩))
      by_cases yz : c r0 = z0 r0
      · have zo : c = Function.update z1 r0 (z0 r0) := funext fun r => by
         have : r = r0 ∨ r = r1 ∨ r = r2 := q1e z2.symm z4.symm z5 r
         rcases this with rfl | rfl | rfl <;> simp [z1, *]
        simp [zo]
      · exfalso; refine yu ?_
        have zo : c = z1 := funext fun r => by
         have : r = r0 ∨ r = r1 ∨ r = r2 := q1e z2.symm z4.symm z5 r
         rcases this with rfl | rfl | rfl
         · dsimp only [z1]; revert yz
           cases c r <;> cases z0 r <;> intro h <;> first | rfl | exact (h rfl).elim
         · simp [z1, y6]
         · simp [z1, y5]
        rwa [← zo]
  have := lT (card_le_card zr) (Finset.card_insert_le _ _); rw [card_singleton, yh] at this; omega
 have zt : ∃ r0 r1 r2 : Fin 3, r0 ≠ r1 ∧ r1 ≠ r2 ∧ r0 ≠ r2 ∧ Function.update z0 r0 (!z0 r0) ∈ S ∧
  Function.update z0 r1 (!z0 r1) ∈ S ∧
  Function.update z1 r1 (z0 r1) ∈ S ∧
  Function.update z1 r0 (z0 r0) ∈ S := by
  have zB : ∑ c ∈ C.erase z1, (univ.filter fun r : Fin 3 => c r = z0 r).card = 3 := by
   have h1 : ∀ c ∈ C.erase z1, (univ.filter fun r : Fin 3 => c r = z0 r).card =
     ∑ r : Fin 3, if c r = z0 r then 1 else 0 := fun c _ => by
    rw [Finset.card_eq_sum_ones, kJ]
   rw [sG rfl h1, sum_comm]
   have h2 : ∀ r : Fin 3, (∑ c ∈ C.erase z1, if c r = z0 r then 1 else 0) = 1 := fun r => by
    rw [← kJ, ← Finset.card_eq_sum_ones]
    have y4 : ((C.erase z1).filter fun c => c r = z0 r) =
     C.filter fun c => c r = z0 r := Finset.ext fun c => by
     simp only [mF, eE]
     exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => by subst he; simp [z1] at h, h.1⟩, h.2⟩⟩
    rw [y4, z7 r]
   simp [h2]
  have zu : (C.erase z1).card = 2 := by rw [cE zj, yh]
  rcases card_eq_two.mp zu with ⟨c1, c2, zv, zp⟩; rw [zp, sK zv] at zB
  have zF : ∀ c ∈ C.erase z1,
   (univ.filter fun r : Fin 3 => c r = z0 r).card ≠ 3 := fun c hc h3 => by
   have hu : (univ.filter fun x : Fin 3 => c x = z0 x) = univ :=
    kG _ (by rw [h3]; norm_num)
   have : c = z0 := funext fun r =>
    (mF.mp (show r ∈ univ.filter (fun x : Fin 3 => c x = z0 x) by rw [hu]; exact mU r)).2
   exact (j4.mp (kR hc)).2 (this ▸ ze)
  have h1n := zF c1 (by rw [zp]; simp)
  have h2n := zF c2 (by rw [zp]; simp)
  have yE : (univ.filter fun r : Fin 3 => c1 r = z0 r).card ≤ 3 :=
   lT (card_le_univ _) (by norm_num)
  have yD : (univ.filter fun r : Fin 3 => c2 r = z0 r).card ≤ 3 :=
   lT (card_le_univ _) (by norm_num)
  obtain ⟨ca, cb, yb, zf, _, y9⟩ : ∃ ca cb, ca ≠ cb ∧ C.erase z1 = {ca, cb} ∧
    (univ.filter fun r : Fin 3 => ca r = z0 r).card = 2 ∧
    (univ.filter fun r : Fin 3 => cb r = z0 r).card = 1 := by
   by_cases h : (univ.filter fun r : Fin 3 => c1 r = z0 r).card = 2
   · exact ⟨c1, c2, zv, zp, h, by omega⟩
   · exact ⟨c2, c1, zv.symm, by rw [zp, Finset.pair_comm], by omega, by omega⟩
  obtain ⟨r2, hr2⟩ := kV.mp y9
  have z6 : cb = Function.update z1 r2 (z0 r2) := funext fun r => by
   by_cases hr : r = r2
   · subst hr; rw [uS]
     exact (mF.mp (show r ∈ univ.filter (fun x => cb x = z0 x) by rw [hr2]; simp)).2
   · rw [uN hr]; simp only [z1]; by_contra zh
     have : cb r = z0 r := by revert zh; cases cb r <;> cases z0 r <;> simp
     have hm : r ∈ ({r2} : Finset (Fin 3)) := hr2 ▸ mF.mpr ⟨mU _, this⟩
     exact hr (eS0.mp hm)
  have zd : ca = Function.update z0 r2 (!z0 r2) := funext fun r => by
   by_cases hr : r = r2
   · subst hr; rw [uS]; by_contra zh
     have ya : ca r = z0 r := by revert zh; cases ca r <;> cases z0 r <;> simp
     have y7 : cb r = z0 r := by rw [z6, uS]
     have yc : ca ∈ C := kR (by rw [zf]; simp)
     have y8 : cb ∈ C := kR (by rw [zf]; simp)
     have h2 : 2 ≤ (C.filter fun b => b r = z0 r).card := by
      rw [← card_pair yb]
      refine card_le_card fun x hx => ?_
      rcases kT.mp hx with rfl | hx
      · exact mF.mpr ⟨yc, ya⟩
      · rw [eS0.mp hx]; exact mF.mpr ⟨y8, y7⟩
     linarith [z7 r]
   · rw [uN hr]; obtain ⟨x, hx⟩ := card_pos.mp (by rw [z7 r]; norm_num)
     have yq := (mF.mp hx).1; have zK := (mF.mp hx).2
     have yp : x ≠ z1 := fun he => by subst he; simp [z1] at zK
     have zR : x ∈ ({ca, cb} : Finset _) := zf ▸ eE.mpr ⟨yp, yq⟩
     rcases kT.mp zR with rfl | zR
     · exact zK
     · rw [eS0.mp zR, z6, uN hr] at zK; simp [z1] at zK
  have zw : C = {z1, ca, cb} := by rw [← Finset.insert_erase zj, zf]
  obtain ⟨r0, r1, z2, z5, z4⟩ : ∃ r0 r1 : Fin 3, r0 ≠ r1 ∧ r1 ≠ r2 ∧ r0 ≠ r2 := by
   fin_cases r2
   · exact ⟨1, 2, by simp, by simp, by simp⟩
   · exact ⟨0, 2, by simp, by simp, by simp⟩
   · exact ⟨0, 1, by simp, by simp, by simp⟩
  have zi : ∀ b : Fin 3 → Bool, b ≠ z1 → b ≠ ca → b ≠ cb → b ∈ S := fun b h1 h2 h3 => by
   by_contra zE
   have : b ∈ C := j4.mpr ⟨mU _, zE⟩; rw [zw] at this; simp [h1, h2, h3] at this
  have z9 : ∀ (f g : Fin 3 → Bool) (r : Fin 3), f r ≠ g r → f ≠ g :=
   fun _ _ r h he => h (k0 he r)
  exact ⟨r0, r1, r2, z2, z5, z4, zi _ (z9 _ _ r1 (by simp [z1, z2.symm]))
     (z9 _ _ r0 (by simp [zd, z4]))
     (z9 _ _ r1 (by simp [z6, z1, z2.symm, z5])),
   zi _ (z9 _ _ r0 (by simp [z1, z2]))
     (z9 _ _ r1 (by simp [zd, z5]))
     (z9 _ _ r0 (by simp [z6, z1, z2, z4])),
   zi _ (z9 _ _ r1 (by simp [z1]))
     (z9 _ _ r0 (by simp [zd, z1, z2, z4]))
     (z9 _ _ r1 (by simp [z6, z1, z5])),
   zi _ (z9 _ _ r0 (by simp [z1]))
     (z9 _ _ r1 (by simp [zd, z1, z2.symm, z5]))
     (z9 _ _ r0 (by simp [z6, z1, z4]))⟩
 exact ⟨z0, ze, zt⟩
private lemma q1g : jammingDepth uC 5 < 427 / 1000 := by
 have hB : iB uC := qM; have ys : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 suffices hle : jammingDepth uC 5 ≤ 4269 / 10000 by linarith
 refine qQ (by norm_num) fun u d yg => ?_
 by_contra yw
 rcases (q7 (by norm_num) (by norm_num) u d).mp yg with ⟨_, zz, zX⟩
 let m : ℝ := 7394 / 10000
 have z3 : 0 < m := by norm_num
 have zG : m ≤ sqrt ((3 : ℕ) : ℝ) * d := by
  have hsq : (7394 / 10000 : ℝ) ^ 2 < (sqrt 3 * (4269 / 10000)) ^ 2 := by
   rw [wP, sS (by norm_num)]; norm_num
  have h1 : m < sqrt 3 * (4269 / 10000) := lO fun hg => by
   have hp : 0 < sqrt (3 : ℝ) * (4269 / 10000) := by positivity
   linarith [sX0 (by linarith) hg]
  have h2 : sqrt 3 * (4269 / 10000) ≤ sqrt 3 * d := mL (le_of_not_ge yw) ys.le; exact lT h1.le h2
 have z8 : ∀ i j : Fin 5, i ≠ j → m ≤ cubePairSep (u i) (u j) := fun i j y3 => lT zG (zX i j y3)
 have zD : ∀ i : Fin 5, u i 0 ^ 2 + u i 1 ^ 2 + u i 2 ^ 2 = 1 := fun i => by
  have : ‖u i‖ ^ 2 = 1 := by rw [zz i]; norm_num
  rwa [q9, f3] at this
 have zk := qy z3 z8
 let S : Finset (Fin 3 → Bool) := univ.image fun i => q0 (u i)
 have ym : S.card = 5 := by rw [fJ _ zk]; simp
 have zb : ∀ (r0 : Fin 3) (c : Bool), (S.filter fun b => b r0 = c).card ≤ 3 := fun r0 c => by
  by_contra h4
  obtain ⟨r1, r2, z5, z2, z4⟩ : ∃ r1 r2 : Fin 3, r1 ≠ r2 ∧ r1 ≠ r0 ∧ r2 ≠ r0 := by
   fin_cases r0
   · exact ⟨1, 2, by simp, by simp, by simp⟩
   · exact ⟨0, 2, by simp, by simp, by simp⟩
   · exact ⟨0, 1, by simp, by simp, by simp⟩
  let zx : Fin 3 → Bool := fun _ => c
  let F : Finset (Fin 5) := univ.filter fun i => ∀ r : Fin 3, r ≠ r1 → r ≠ r2 → q0 (u i) r = zx r
  have hFc : 4 ≤ F.card := by
   have y2 : (F.image fun i => q0 (u i)) = S.filter fun b => b r0 = c := by
    ext b; simp only [F, S, zx, eI, mF, mU, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi r0 z2.symm z4.symm⟩
    · rintro ⟨⟨i, rfl⟩, hbr⟩
      refine ⟨i, fun r h1 h2 => ?_, rfl⟩
      have : r = r0 := q0W z5 z2 z4 h1 h2; rwa [this]
   rw [← fJ F zk, y2]; omega
  have zH := qz z3 z8 z5 zx; have yi : F.card ≤ 4 := zH.1
  have yk : F.card = 4 := (by omega); have zN := zH.2.1; dsimp only at zN; rw [yk] at zN
  change 8 * m ^ 2 ≤ _ at zN
  have yv : ∑ i ∈ F, (u i r1 ^ 2 + u i r2 ^ 2) ≤ 4 := by
   calc ∑ i ∈ F, (u i r1 ^ 2 + u i r2 ^ 2) ≤ ∑ _i ∈ F, (1 : ℝ) :=
         sL fun i _ => by
          have hs : ∑ r : Fin 3, u i r ^ 2 = 1 := by rw [f3]; exact zD i
          have yt : ∑ r ∈ ({r1, r2} : Finset (Fin 3)), u i r ^ 2 = u i r1 ^ 2 + u i r2 ^ 2 := sK z5
          rw [← yt, ← hs]; exact sO (sV _) fun _ _ _ => sQ _
     _ = 4 := by rw [sC, yk]; norm_num
  simp only [m] at zN; linarith
 have zl : ∀ i : Fin 5, ¬(∀ r : Fin 3, Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S) :=
   fun i yf => by
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin 3, u i r0 ^ 2 ≤ 1 / 3 := by
   by_contra h
   have ha : ∀ r : Fin 3, 1 / 3 < u i r ^ 2 := fun r => lO fun hr => h ⟨r, hr⟩
   linarith only [ha 0, ha 1, ha 2, zD i]
  have hub : |u i r0| < 5774 / 10000 :=
   lO fun hg => by linarith only [hr0, sA (u i r0), pL (by norm_num1) hg 2]
  rcases eI.mp (yf r0) with ⟨j, _, yl⟩
  have y3 : i ≠ j := fun he => by have := k0 yl r0; rw [he] at this; simp at this
  have zI := qq z3 (fun r zh => qc (by rw [yl, uN zh]))
   (z8 j i y3.symm)
  rcases q03 (aN (u j r0)) (aN (u i r0)) z3 zI with ⟨h2, zn⟩
  have y0 : m * |u i r0| ≤ |u j r0| * (2 * |u i r0| - m) := (dI (bP.mpr h2)).mp zn
  have hj1 : |u j r0| ≤ 1 := (zz j) ▸ qo (u j) r0
  simp only [m] at y0 h2; nlinarith only [y0, h2, hj1, hub, aN (u i r0)]
 rcases q5s S ym zb (fun b hb yf => by
  rcases eI.mp hb with ⟨i, _, rfl⟩; exact zl i yf) with ⟨z0, ze, zt⟩
 let z1 : Fin 3 → Bool := fun r => !z0 r
 rcases zt with ⟨r0, r1, r2, z2, z5, z4, zU, zT, zV, zS⟩; rcases eI.mp zV with ⟨i0, _, hi0⟩
 rcases eI.mp zU with ⟨i1, _, hi1⟩; rcases eI.mp ze with ⟨i2, _, hi2⟩
 rcases eI.mp zT with ⟨i3, _, hi3⟩; rcases eI.mp zS with ⟨i4, _, hi4⟩
 have za : ∀ (a b : Fin 5) (r : Fin 3), q0 (u a) r ≠ q0 (u b) r → a ≠ b :=
  fun a b r h he => h (by rw [he])
 have zc : ({r0, r1, r2} : Finset (Fin 3)) = univ := kG _
  (by rw [card_insert_of_notMem (by simp [z2, z4]), card_pair z5]; norm_num)
 have zZ : ∀ i : Fin 5, u i r0 ^ 2 + u i r1 ^ 2 + u i r2 ^ 2 = 1 := fun i => by
  have h1 : ‖u i‖ ^ 2 = 1 := by rw [zz i]; norm_num
  rw [q9, ← zc, Finset.sum_insert (by simp [z2, z4]), sK z5] at h1; linarith
 have yo : m / (2 - m) ≤ |u i1 r2| := by
  have zI := qq z3 (fun r zh => qc (by
    have hm' : r ∈ ({r0, r1, r2} : Finset (Fin 3)) := zc ▸ mU _
    rcases kT.mp hm' with rfl | hm'
    · simp [hi1, hi0, z2]
    · rcases kT.mp hm' with rfl | hm'
      · simp [hi1, hi0, z2.symm]
      · exact (zh (eS0.mp hm')).elim))
   (z8 i1 i0 (za i1 i0 r2 (by simp [hi1, hi0, z4.symm, z5.symm])))
  rcases q03 (aN (u i1 r2)) (aN (u i0 r2)) z3 zI with ⟨h2, zn⟩
  have yB : |u i0 r2| ≤ 1 := (zz i0) ▸ qo (u i0) r2
  refine lT ?_ zn
  rw [div_le_div_iff₀ (by simp only [m]; norm_num) (bP.mpr h2)]; simp only [m]; linarith only [yB]
 have yn : m / (2 - m) ≤ |u i3 r2| := by
  have zI := qq z3 (fun r zh => qc (by
    have hm' : r ∈ ({r0, r1, r2} : Finset (Fin 3)) := zc ▸ mU _
    rcases kT.mp hm' with rfl | hm'
    · simp [hi3, hi4, z2]
    · rcases kT.mp hm' with rfl | hm'
      · simp [hi3, hi4, z2.symm]
      · exact (zh (eS0.mp hm')).elim))
   (z8 i3 i4 (za i3 i4 r2 (by simp [hi3, hi4, z4.symm, z5.symm])))
  rcases q03 (aN (u i3 r2)) (aN (u i4 r2)) z3 zI with ⟨h2, zn⟩
  have yB : |u i4 r2| ≤ 1 := (zz i4) ▸ qo (u i4) r2
  refine lT ?_ zn
  rw [div_le_div_iff₀ (by simp only [m]; norm_num) (bP.mpr h2)]; simp only [m]; linarith only [yB]
 have yy : 2 * m ^ 2 ≤ u i1 r0 ^ 2 + u i2 r0 ^ 2 := q06 z3.le (fun r zh => by rw [hi1, hi2, uN zh])
   (z8 i1 i2 (za i1 i2 r0 (by simp [hi1, hi2])))
 have yx : 2 * m ^ 2 ≤ u i3 r1 ^ 2 + u i2 r1 ^ 2 := q06 z3.le (fun r zh => by rw [hi3, hi2, uN zh])
   (z8 i3 i2 (za i3 i2 r1 (by simp [hi3, hi2])))
 rcases qu z2.symm (fun r h1 h0 => qc (by
   rw [hi1, hi3, uN h0, uN h1]))
  (z8 i1 i3 (za i1 i3 r0 (by simp [hi1, hi3, z2]))) with ⟨t13, zW, zY⟩
 have y1 := q0j zW zY
 have zQ : (m / 2) ^ 2 ≤ u i1 r1 ^ 2 + u i3 r0 ^ 2 := by
  rcases le_max_iff.mp y1 with h | h
  · have : (m / 2) ^ 2 ≤ |u i1 r1| ^ 2 := sX0 (by linarith) h
    rw [sA] at this; linarith [sQ (u i3 r0)]
  · have : (m / 2) ^ 2 ≤ |u i3 r0| ^ 2 := sX0 (by linarith) h
    rw [sA] at this; linarith [sQ (u i1 r1)]
 have hm0 : 0 ≤ m / (2 - m) := by simp only [m]; norm_num
 have zP : (m / (2 - m)) ^ 2 ≤ u i1 r2 ^ 2 := sA (u i1 r2) ▸ pL (by simp only [m]; norm_num1) yo 2
 have zO : (m / (2 - m)) ^ 2 ≤ u i3 r2 ^ 2 := sA (u i3 r2) ▸ pL (by simp only [m]; norm_num1) yn 2
 have zC : 4 * m ^ 2 + (m / 2) ^ 2 + 2 * (m / (2 - m)) ^ 2 ≤ 3 :=
  calc 4 * m ^ 2 + (m / 2) ^ 2 + 2 * (m / (2 - m)) ^ 2
      = 2 * m ^ 2 + 2 * m ^ 2 + (m / 2) ^ 2 +
        ((m / (2 - m)) ^ 2 + (m / (2 - m)) ^ 2) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add yy yx) zQ) (add_le_add zP zO)
    _ ≤ 3 := by linarith only [zZ i1, zZ i2, zZ i3, sQ (u i2 r2)]
 simp only [m] at zC; norm_num at zC
/-- **Theorem 6**: Chiral `Z_2` symmetry breaking and two-sided bounds at `k = 5` on `C`. -/
theorem cube_five_chiral_symmetry_breaking :
    439 / (625 * Real.sqrt 3) < jammingDepth unitCube 5 ∧
    jammingDepth unitCube 5 < 427 / 1000 ∧
    3507 / (5000 * Real.sqrt 3) < 439 / (625 * Real.sqrt 3) ∧
    (∀ (u : Fin 5 → Euc 3) (d : ℝ),
      IsZ2SymmetricP5Config u → IsAdmissibleHoleConfig unitCube u d →
      d < 3507 / (5000 * Real.sqrt 3)) ∧
    (∀ u : Fin 5 → Euc 3, IsZ2SymmetricP5Config u → ¬IsOptimalHoleConfig unitCube u) := by
 have z3 : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 have z2 : 3507 / (5000 * sqrt 3) < 439 / (625 * sqrt 3) := by
  rw [show 3507 / (5000 * sqrt (3 : ℝ)) = (3507 / 5000) / sqrt 3 by ring,
   show 439 / (625 * sqrt (3 : ℝ)) = (439 / 625) / sqrt 3 by ring]
  exact div_lt_div_of_pos_right (by norm_num) z3
 refine ⟨q0C, q1g, z2, q0Y, fun u z0 z1 => ?_⟩
 linarith [q0Y u _ z0 z1, q0C]
private lemma q1z {c0 a₀ b0 c1 a1 b1 c2 a2 b2 : ℝ} (hc0 : 0 ≤ c0) (ha0 : 0 ≤ a₀) (hb0 : 0 ≤ b0)
  (hc1 : 0 ≤ c1) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hc2 : 0 ≤ c2) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
  (hn0 : c0 ^ 2 + a₀ ^ 2 + b0 ^ 2 = 1) (hn1 : c1 ^ 2 + a1 ^ 2 + b1 ^ 2 = 1)
  (hn2 : c2 ^ 2 + a2 ^ 2 + b2 ^ 2 = 1)
  (zi : ∃ t ∈ sIC (0 : ℝ) 1, 2 / 3 ≤ 2 * (min (t * c0) ((1 - t) * a1) +
  min (t * b0) ((1 - t) * c1)))
  (zh : ∃ t ∈ sIC (0 : ℝ) 1, 2 / 3 ≤ 2 * (min (t * c1) ((1 - t) * a2) +
  min (t * b1) ((1 - t) * c2)))
  (zg : ∃ t ∈ sIC (0 : ℝ) 1, 2 / 3 ≤ 2 * (min (t * c2) ((1 - t) * a₀) +
  min (t * b2) ((1 - t) * c0))) : 1 / 3 ≤ c0 ^ 2 + c1 ^ 2 + c2 ^ 2 ∧
  (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 1 / 3 → c0 = 1 / 3 ∧ c1 = 1 / 3 ∧ c2 = 1 / 3) := by
 have z1 : ∀ x ax bx y ay z bz : ℝ,
  0 ≤ x → 0 ≤ ax → 0 ≤ bx → 0 ≤ y → 0 ≤ z → x ^ 2 + ax ^ 2 + bx ^ 2 = 1 → x < 1 / 3 →
  (∃ t ∈ sIC (0 : ℝ) 1, 2 / 3 ≤ 2 * (min (t * x) ((1 - t) * ay) + min (t * bx) ((1 - t) * y))) →
  (∃ t ∈ sIC (0 : ℝ) 1, 2 / 3 ≤ 2 * (min (t * z) ((1 - t) * ax) + min (t * bz) ((1 - t) * x))) →
  1 / 3 < x ^ 2 + y ^ 2 + z ^ 2 := by
  intro x ax bx y ay z bz hx zm zl hy hz zj hlt ⟨t1, ht1, hs1⟩ ⟨t2, ht2, hs2⟩
  have hlt' : x < (2 / 3 : ℝ) / 2 := by linarith only [hlt]
  have z4 := qT hx zl hy (by norm_num) hlt' ht1 hs1
  have g3 : 2 / 3 ≤ 2 * (min ((1 - t2) * x) ((1 - (1 - t2)) * bz) +
   min ((1 - t2) * ax) ((1 - (1 - t2)) * z)) := by
   rw [sub_sub_cancel, min_comm ((1 - t2) * x), min_comm ((1 - t2) * ax)]; linarith only [hs2]
  have z3 := qT hx zm hz (by norm_num) hlt'
    ⟨by linarith only [ht2.2], by linarith only [ht2.1]⟩ g3
  let D1 : ℝ := 3 * (x + bx) - 1
  let D2 : ℝ := 3 * (x + ax) - 1
  have hD1 : 0 < D1 := by simp only [D1]; linarith only [z4.1]
  have hD2 : 0 < D2 := by simp only [D2]; linarith only [z3.1]
  let δ : ℝ := 1 / 3 - x
  have hδ : 0 < δ := by simp only [δ]; linarith only [hlt]
  have ze : δ / D1 ≤ y - 1 / 3 := (dI hD1).mpr (by simp only [δ, D1]; linarith only [z4.2])
  have zd : δ / D2 ≤ z - 1 / 3 := (dI hD2).mpr (by simp only [δ, D2]; linarith only [z3.2])
  have zc : ax + bx < 2 * (1 - x) := by
   have h1 : (ax + bx) ^ 2 ≤ 2 * (1 - x ^ 2) := by linarith only [sQ (ax - bx), zj]
   have h2 : 2 * (1 - x ^ 2) < (2 * (1 - x)) ^ 2 := by nlinarith only [hlt]
   exact lO fun hg => by linarith only [h1, h2, pL (by linarith only [hlt]) hg 2]
  have zb : D1 + D2 < 4 := by simp only [D1, D2]; linarith only [zc]
  have z2 : 1 < 1 / D1 + 1 / D2 := by
   have h1 : 4 / (D1 + D2) ≤ 1 / D1 + 1 / D2 := by
    rw [div_add_div _ _ hD1.ne' hD2.ne', div_le_div_iff₀ (add_pos hD1 hD2) (mP hD1 hD2)]
    linarith only [sQ (D1 - D2)]
   linarith only [h1, (one_lt_div (add_pos hD1 hD2)).mpr zb]
  have zf : 1 < x + y + z := by
   have h1 := pF z2 hδ; have h2 : δ * (1 / D1 + 1 / D2) = δ / D1 + δ / D2 := (by ring)
   simp only [δ] at h1 h2; linarith only [h1, h2, ze, zd]
  nlinarith only [zf, sQ (x - y), sQ (y - z), sQ (z - x)]
 by_cases z7 : c0 < 1 / 3
 · have := z1 c0 a₀ b0 c1 a1 c2 b2 hc0 ha0 hb0 hc1 hc2 hn0 z7 zi zg
   exact ⟨this.le, fun he => by linarith only [this, he]⟩
 by_cases z6 : c1 < 1 / 3
 · have := z1 c1 a1 b1 c2 a2 c0 b0 hc1 ha1 hb1 hc2 hc0 hn1 z6 zh zi
   exact ⟨by linarith only [this], fun he => by linarith only [this, he]⟩
 by_cases z5 : c2 < 1 / 3
 · have := z1 c2 a2 b2 c0 a₀ c1 b1 hc2 ha2 hb2 hc0 hc1 hn2 z5 zg zh
   exact ⟨by linarith only [this], fun he => by linarith only [this, he]⟩
 have za := lG z7; have z9 := lG z6; have z8 := lG z5
 have z0 : ∀ z : ℝ, 1 / 3 ≤ z → 1 / 9 ≤ z ^ 2 ∧ (z ^ 2 = 1 / 9 → z = 1 / 3) :=
  fun z hz => ⟨by nlinarith only [hz], fun he => by nlinarith only [hz, he]⟩
 have p0 := (z0 c0 za).1; have p1 := (z0 c1 z9).1; have p2 := (z0 c2 z8).1
 refine ⟨by linarith only [p0, p1, p2], fun he => ?_⟩
 exact ⟨(z0 c0 za).2 (by linarith only [he, p0, p1, p2]),
   (z0 c1 z9).2 (by linarith only [he, p0, p1, p2]),
   (z0 c2 z8).2 (by linarith only [he, p0, p1, p2])⟩
private lemma q6a (zG : sqrt 3 * (2 / (3 * sqrt 3)) = 2 / 3)
  (u : Fin 6 → Euc 3) (y2 : i6 u) : iA uC u (2 / (3 * sqrt 3)) := by
  rcases y2 with ⟨s, hs, ys, zy⟩; rw [q7 (by norm_num) (by norm_num) u (2 / (3 * sqrt 3))]
  push_cast; rw [zG]
  refine ⟨by positivity, fun i => ?_, fun i j zH => ?_⟩
  · rcases zy i with ⟨p, r0, hp, hr0, zL⟩
    have yQ : ∀ r, (p * s r) ^ 2 = 1 := fun r => by
     rw [wP, q0x hs r]; rcases hp with rfl | rfl <;> norm_num
    have hsq : ‖u i‖ ^ 2 = 1 := by
     rw [q9, f3]
     have z3 : ∀ r : Fin 3, u i r ^ 2 = if r = r0 then 1 / 9 else 4 / 9 := fun r => by
      by_cases hr : r = r0
      · rw [kI hr, hr, hr0]; linarith [yQ r0]
      · rw [kH hr, zL r hr]; linarith [yQ r]
     rw [z3 0, z3 1, z3 2]
     fin_cases r0 <;> dsimp <;> norm_num
    exact qN1 (nG (u i)) hsq
  · rcases zy i with ⟨p₁, r1, hp1, hr1, hoth₁⟩; rcases zy j with ⟨p2, r2, hp2, hr2, hoth₂⟩
    have zx : ∀ r, |p₁ * s r| = 1 := fun r => by
     rw [kD]; rcases hp1 with rfl | rfl <;> rcases hs r with h | h <;> simp [h]
    have yi : ∀ r, |p2 * s r| = 1 := fun r => by
     rw [kD]; rcases hp2 with rfl | rfl <;> rcases hs r with h | h <;> simp [h]
    refine lT ?_ (qx (u i) (u j) (t := 1 / 2) (by norm_num) (by norm_num))
    have hpp : p₁ = p2 ∨ p₁ = -p2 := by
     rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> norm_num
    rcases hpp with rfl | yl
    · have zw : r1 ≠ r2 := fun he => by
       subst he; refine zH (ys ?_); ext r
       by_cases hr : r = r1 <;> [rw [hr, hr1, hr2]; rw [hoth₁ r hr, hoth₂ r hr]]
      have y3 : u i r1 * u j r1 < 0 := by
       rw [hr1, hoth₂ r1 zw]
       have : (p₁ * s r1) ^ 2 = 1 := by rw [wP, q0x hs r1]; rcases hp1 with rfl | rfl <;> norm_num
       nlinarith
      have y2 : u i r2 * u j r2 < 0 := by
       rw [hoth₁ r2 zw.symm, hr2]
       have : (p₁ * s r2) ^ 2 = 1 := by rw [wP, q0x hs r2]; rcases hp1 with rfl | rfl <;> norm_num
       nlinarith
      have ha1 : |u i r1| = 1 / 3 := by rw [hr1, kD, kE, zx r1]; norm_num
      have yB : |u j r1| = 2 / 3 := by rw [hoth₂ r1 zw, kD, zx r1]; norm_num
      have ha2 : |u i r2| = 2 / 3 := by rw [hoth₁ r2 zw.symm, kD, zx r2]; norm_num
      have yA : |u j r2| = 1 / 3 := by rw [hr2, kD, kE, zx r2]; norm_num
      unfold qi
      have y8 : (∑ r ∈ ({r1, r2} : Finset (Fin 3)),
       if u i r * u j r < 0 then min ((1 / 2) * |u i r|) ((1 - 1 / 2) * |u j r|) else 0) ≤
       ∑ r : Fin 3,
        if u i r * u j r < 0 then min ((1 / 2) * |u i r|) ((1 - 1 / 2) * |u j r|) else 0 :=
       sO (sV _) fun _ _ _ => by
        split_ifs <;> positivity
      rw [sK zw, kI y3, kI y2, ha1, yB, ha2, yA] at y8; norm_num at y8; linarith
    · obtain ⟨r3, y0, zZ⟩ : ∃ r3 : Fin 3, r3 ≠ r1 ∧ r3 ≠ r2 := by
       fin_cases r1 <;> fin_cases r2 <;> first
         | exact ⟨0, by dsimp; omega, by dsimp; omega⟩
         | exact ⟨1, by dsimp; omega, by dsimp; omega⟩
         | exact ⟨2, by dsimp; omega, by dsimp; omega⟩
      have y1 : u i r3 * u j r3 < 0 := by
       rw [hoth₁ r3 y0, hoth₂ r3 zZ, yl]
       have : (p2 * s r3) ^ 2 = 1 := by rw [wP, q0x hs r3]; rcases hp2 with rfl | rfl <;> norm_num
       nlinarith
      have ha3 : |u i r3| = 2 / 3 := by rw [hoth₁ r3 y0, kD, zx r3]; norm_num
      have hb3 : |u j r3| = 2 / 3 := by rw [hoth₂ r3 zZ, kD, yi r3]; norm_num
      unfold qi
      have y8 := k3 (f := fun r : Fin 3 =>
       if u i r * u j r < 0 then min ((1 / 2) * |u i r|) ((1 - 1 / 2) * |u j r|) else 0)
       (fun _ _ => by split_ifs <;> positivity) (mU r3)
      rw [kI y1, ha3, hb3] at y8; norm_num at y8; linarith
private lemma q6k {u : Fin 6 → Euc 3} {m : ℝ} (zF : 2 / 3 ≤ m)
  (z2 : fI fun i => q0 (u i)) (zD : ∀ i : Fin 6, ∑ r : Fin 3, u i r ^ 2 = 1)
  (zq : ∀ i j : Fin 6, i ≠ j → m ≤ cubePairSep (u i) (u j))
  {tr1 tr2 : Fin 3 → Bool}
  (zc : ∀ b : Fin 3 → Bool, b ∈ univ.image (fun i => q0 (u i)) ↔ b ≠ tr1 ∧ b ≠ tr2) :
  q0v tr1 tr2 ≠ 1 := fun h1 => by
 let S : Finset (Fin 3 → Bool) := univ.image fun i => q0 (u i)
 have yX : S.card = 6 := by rw [fJ _ z2]; simp
 have z9 : 0 < m := by linarith
 have zt : ∑ i : Fin 6, ∑ r : Fin 3, (if Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
   2 * m ^ 2 else 0) ≤
  ∑ i : Fin 6, ∑ r : Fin 3, (u i r ^ 2 + u i r ^ 2) := by
  have h1' : ∑ i : Fin 6, ∑ r : Fin 3, (if Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
    2 * m ^ 2 else 0) ≤
   ∑ i : Fin 6, ∑ r : Fin 3, if hs : Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
     u i r ^ 2 + u (Classical.choose (eI.mp hs)) r ^ 2 else 0 :=
   sL fun i _ => sL fun r _ => by
    by_cases hs : Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S
    · rw [kI hs, dif_pos hs]; have hj := (kM (eI.mp hs)).2
      have zH : i ≠ Classical.choose (eI.mp hs) := fun he => by
       have := k0 hj r; rw [← he] at this; simp at this
      exact q06 z9.le (fun r' zN => by rw [hj, uN zN]) (zq i _ zH)
    · rw [kH hs, dif_neg hs]
  refine lT h1' ?_
  rw [sum_comm, sum_comm (f := fun (i : Fin 6) (r : Fin 3) => u i r ^ 2 + u i r ^ 2)]
  refine sL fun r _ => ?_
  have zv : ∀ i : Fin 6, (if hs : Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
    u i r ^ 2 + u (Classical.choose (eI.mp hs)) r ^ 2 else 0) =
   (if Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then u i r ^ 2 else 0) +
   (if hs : Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
    u (Classical.choose (eI.mp hs)) r ^ 2 else 0) := fun i => by
   by_cases hs : Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S <;> simp [hs]
  rw [sG rfl fun i _ => zv i, sAD, sAD]
  refine add_le_add (sL fun i _ => by
   split_ifs
   · exact kP
   · exact sQ (u i r)) ?_
  let T := univ.filter fun i : Fin 6 => Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S
  let g : Fin 6 → Fin 6 := fun i => if hs : Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
    Classical.choose (eI.mp hs) else i
  have zu : (∑ i : Fin 6, if hs : Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
    u (Classical.choose (eI.mp hs)) r ^ 2 else 0) =
   ∑ i ∈ T, u (g i) r ^ 2 := by
   rw [kJ]; refine sG rfl fun i _ => ?_
   by_cases hs : Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S <;> simp [g, hs]
  rw [zu]
  have y7 : Set.InjOn g T := fun a ha b hb zr => by
   have yP := (mF.mp ha).2; have yO := (mF.mp hb).2
   have hja : q0 (u (g a)) = Function.update (q0 (u a)) r (!q0 (u a) r) := by
    simp only [g, dif_pos yP]; exact (kM (eI.mp yP)).2
   have hjb : q0 (u (g b)) = Function.update (q0 (u b)) r (!q0 (u b) r) := by
    simp only [g, dif_pos yO]; exact (kM (eI.mp yO)).2
   have ye : Function.update (q0 (u a)) r (!q0 (u a) r) =
     Function.update (q0 (u b)) r (!q0 (u b) r) := by
    rw [← hja, ← hjb, zr]
   refine z2 (funext fun r' => ?_)
   have := k0 ye r'
   by_cases hr' : r' = r
   · subst hr'; simpa using this
   · simpa [hr'] using this
  rw [← kK (f := fun x : Fin 6 => u x r ^ 2) y7]; exact sO (sV _) fun _ _ _ => sQ _
 have yg : (∑ i : Fin 6, ∑ r : Fin 3, (u i r ^ 2 + u i r ^ 2)) = 12 := by
  have ht : ∀ i : Fin 6, (∑ r : Fin 3, (u i r ^ 2 + u i r ^ 2)) = 2 := fun i => by
   rw [sAD, zD i]; norm_num
  rw [sG rfl fun i _ => ht i]; norm_num
 have yp : (∑ i : Fin 6, ∑ r : Fin 3, if Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
   (1 : ℕ) else 0) = 14 := by
  have zY := q1u S tr1 tr2 yX zc h1
  simpa only [S, kK (fun i _ j _ h => z2 h)] using zY
 have zO : (∑ i : Fin 6, ∑ r : Fin 3, if Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
   2 * m ^ 2 else 0) = 28 * m ^ 2 := by
  have : (∑ i : Fin 6, ∑ r : Fin 3,
    if Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then 2 * m ^ 2 else 0) =
   ((∑ i : Fin 6, ∑ r : Fin 3, if Function.update (q0 (u i)) r (!q0 (u i) r) ∈ S then
     (1 : ℕ) else 0 : ℕ) : ℝ) * (2 * m ^ 2) := by
   push_cast; rw [sum_mul]
   refine sG rfl fun i _ => ?_
   rw [sum_mul]; refine sG rfl fun r _ => ?_
   split_ifs <;> ring
  rw [this, yp]; push_cast; ring
 have : (2 / 3 : ℝ) ^ 2 ≤ m ^ 2 := sX0 (by linarith) zF
 norm_num at this; rw [zO, yg] at zt; linarith
private lemma q6j {u : Fin 6 → Euc 3} {m : ℝ} (zF : 2 / 3 ≤ m)
  (yM : ∀ i : Fin 6, ‖u i‖ = 1) (z2 : fI fun i => q0 (u i))
  (zD : ∀ i : Fin 6, ∑ r : Fin 3, u i r ^ 2 = 1)
  (zq : ∀ i j : Fin 6, i ≠ j → m ≤ cubePairSep (u i) (u j))
  {tr1 tr2 : Fin 3 → Bool}
  (getIdx : ∀ b : Fin 3 → Bool, b ≠ tr1 → b ≠ tr2 → ∃ i : Fin 6, q0 (u i) = b) :
  q0v tr1 tr2 ≠ 2 := fun h2 => by
 have z9 : 0 < m := by linarith
 have hsc : (univ.filter fun r : Fin 3 => tr1 r = tr2 r).card = 1 := by
  have := k1 (s := (univ : Finset (Fin 3))) (fun r => tr1 r ≠ tr2 r)
  simp only [not_ne_iff, fC, fF] at this; rw [q0v] at h2; omega
 rcases kV.mp hsc with ⟨r0, hr0⟩
 have zl : tr1 r0 = tr2 r0 :=
  (mF.mp (show r0 ∈ univ.filter (fun r => tr1 r = tr2 r) by rw [hr0]; simp)).2
 obtain ⟨r1, r2, za, z7, z6⟩ : ∃ r1 r2 : Fin 3, r1 ≠ r2 ∧ r1 ≠ r0 ∧ r2 ≠ r0 := by
  fin_cases r0
  · exact ⟨1, 2, by simp, by simp, by simp⟩
  · exact ⟨0, 2, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩
 have zR : tr1 r1 = !tr2 r1 := by
  have h : tr1 r1 ≠ tr2 r1 := fun h => z7 (eS0.mp (hr0 ▸ mF.mpr ⟨mU _, h⟩))
  revert h; cases tr1 r1 <;> cases tr2 r1 <;> simp
 have zQ : tr1 r2 = !tr2 r2 := by
  have h : tr1 r2 ≠ tr2 r2 := fun h => z6 (eS0.mp (hr0 ▸ mF.mpr ⟨mU _, h⟩))
  revert h; cases tr1 r2 <;> cases tr2 r2 <;> simp
 let zK : Fin 3 → Bool := Function.update (Function.update tr1 r0 (!tr1 r0)) r1 (!tr1 r1)
 let zJ : Fin 3 → Bool := Function.update (Function.update tr1 r0 (!tr1 r0)) r2 (!tr1 r2)
 let zU : Fin 3 → Bool := Function.update tr1 r1 (!tr1 r1)
 let zT : Fin 3 → Bool := Function.update tr1 r2 (!tr1 r2)
 have zk : ∀ b p : Fin 3 → Bool,
   b ≠ tr1 → b ≠ tr2 → p ≠ tr1 → p ≠ tr2 → p = Function.update b r0 (!b r0) →
  ∃ i : Fin 6, q0 (u i) = b ∧ u i r1 ^ 2 + u i r2 ^ 2 ≤ 3 / 4 := by
  intro b p yB yA hp1 hp2 yR; rcases getIdx b yB yA with ⟨i, hi⟩
  rcases getIdx p hp1 hp2 with ⟨j, hj⟩
  have zH : i ≠ j := fun he => by
   have := k0 (hj.symm.trans (he ▸ hi)) r0; simp [yR] at this
  have yW := qq z9 (fun r zN => qc (by rw [hi, hj, yR, uN zN]))
   (zq i j zH)
  rcases q03 (aN (u i r0)) (aN (u j r0)) (by norm_num)
    (lT zF yW) with ⟨h2', yv⟩
  have hj1 : |u j r0| ≤ 1 := (yM j) ▸ qo (u j) r0
  have yd : 1 / 2 ≤ |u i r0| := lT ((lD (by linarith)).mpr (by linarith)) yv
  have yV : 1 / 4 ≤ u i r0 ^ 2 := by rw [← sA (u i r0)]; nlinarith only [yd]
  have yN : u i r0 ^ 2 + u i r1 ^ 2 + u i r2 ^ 2 = 1 := by
   have hu : ({r0, r1, r2} : Finset (Fin 3)) = univ := kG _
    (by rw [card_insert_of_notMem (by simp [z7.symm, z6.symm]), card_pair za]; rfl)
   have hs := zD i; rw [← hu, Finset.sum_insert (by simp [z7.symm, z6.symm]), sK za] at hs
   linarith
  exact ⟨i, hi, by linarith⟩
 have zb : ∀ (f g : Fin 3 → Bool) (r : Fin 3), f r ≠ g r → f ≠ g :=
  fun _ _ r h he => h (k0 he r)
 rcases zk zK zU (zb _ _ r0 (by simp [zK, z7.symm]))
  (zb _ _ r0 (by simp [zK, z7.symm, zl]))
  (zb _ _ r1 (by simp [zU]))
  (zb _ _ r2 (by simp [zU, za.symm, zQ]))
  (funext fun r => by
   by_cases h0 : r = r0
   · subst h0; simp [zK, zU, z7.symm]
   · by_cases h1 : r = r1
     · subst h1; simp [zK, zU, h0]
     · simp [zK, zU, h0, h1])
  with ⟨ia, yU, z04⟩
 rcases zk zJ zT (zb _ _ r0 (by simp [zJ, z6.symm]))
  (zb _ _ r0 (by simp [zJ, z6.symm, zl]))
  (zb _ _ r2 (by simp [zT]))
  (zb _ _ r1 (by simp [zT, za, zR]))
  (funext fun r => by
   by_cases h0 : r = r0
   · subst h0; simp [zJ, zT, z6.symm]
   · by_cases h1 : r = r2
     · subst h1; simp [zJ, zT, h0]
     · simp [zJ, zT, h0, h1])
  with ⟨ib, yT, z03⟩
 have y5 : ia ≠ ib := fun he => by
  have := k0 (yU.symm.trans (he ▸ yT)) r1; simp [zK, zJ, za, z7] at this
 let zz : Fin 3 → Bool := fun _ => !tr1 r0
 have yo := qz z9 zq za zz
 set F : Finset (Fin 6) := univ.filter fun i => ∀ r : Fin 3, r ≠ r1 → r ≠ r2 → q0 (u i) r = zz r
 have yZ : F.card = 4 := by
  have yz : (F.image fun i => q0 (u i)) = univ.filter fun b : Fin 3 → Bool => b r0 = !tr1 r0 := by
   ext b; simp only [F, zz, eI, mF, mU, true_and]
   refine ⟨?_, fun yy => ?_⟩
   · rintro ⟨i, hi, rfl⟩; exact hi r0 z7.symm z6.symm
   · rcases getIdx b (zb _ _ r0 (by simp [yy]))
      (zb _ _ r0 (by simp [yy, zl])) with ⟨i, hi⟩
     refine ⟨i, fun r h1 h2 => ?_, hi⟩
     have : r = r0 := q0W za z7 z6 h1 h2; rw [this, hi, yy]
  rw [← fJ F z2, yz]
  let A := univ.filter fun b : Fin 3 → Bool => b r0 = !tr1 r0
  let B := univ.filter fun b : Fin 3 → Bool => ¬b r0 = !tr1 r0
  have hb' : A.card = B.card := Finset.card_bij (fun b _ => Function.update b r0 (!b r0))
   (fun b hb => by simp [B, (mF.mp hb).2])
   (fun a _ b _ h => funext fun x => by
    have := k0 h x
    by_cases hx : x = r0
    · subst hx; simpa using this
    · simpa [hx] using this)
   (fun b hb =>
    have yq : Function.update (Function.update b r0 (!b r0)) r0 (!Function.update b r0 (!b r0)
      r0) = b :=
     funext fun x => by by_cases hx : x = r0 <;> simp [hx]
    ⟨Function.update b r0 (!b r0), by
     have h := (mF.mp hb).2; simp only [A, mF, mU, true_and, uS]
     revert h; cases b r0 <;> cases tr1 r0 <;> simp, yq⟩)
  have ha' : A.card + B.card = (univ : Finset (Fin 3 → Bool)).card := k1 _
  rw [fC, k9, fF, kA] at ha'; norm_num at ha'; linarith
 have y6 : ia ∈ F := mF.mpr ⟨mU _, fun r h1 h2 => by
  have : r = r0 := q0W za z7 z6 h1 h2
  subst this; simp [yU, zK, zz, z7.symm]⟩
 have y4 : ib ∈ F := mF.mpr ⟨mU _, fun r h1 h2 => by
  have : r = r0 := q0W za z7 z6 h1 h2
  subst this; simp [yT, zJ, zz, z6.symm]⟩
 have h8 : 8 * m ^ 2 ≤ ∑ i ∈ F, (u i r1 ^ 2 + u i r2 ^ 2) := by
  have := yo.2.1; dsimp only at this; rw [yZ] at this; exact this
 have hFc' : ((F.erase ia).erase ib).card = 2 := by rw [cE (eE.mpr ⟨y5.symm, y4⟩), cE y6, yZ]
 have zv : ∑ i ∈ F, (u i r1 ^ 2 + u i r2 ^ 2) =
  (u ia r1 ^ 2 + u ia r2 ^ 2) + (u ib r1 ^ 2 + u ib r2 ^ 2) +
  ∑ i ∈ (F.erase ia).erase ib, (u i r1 ^ 2 + u i r2 ^ 2) := by
  rw [← aE _ _ y6, ← aE _ _ (eE.mpr ⟨y5.symm, y4⟩), ← add_assoc]
 have z06 : ∑ i ∈ (F.erase ia).erase ib, (u i r1 ^ 2 + u i r2 ^ 2) ≤ 2 := by
  calc ∑ i ∈ (F.erase ia).erase ib, (u i r1 ^ 2 + u i r2 ^ 2)
        ≤ ∑ _i ∈ (F.erase ia).erase ib, (1 : ℝ) := sL fun i _ => by
         rw [← sK (f := fun r => u i r ^ 2) za, ← zD i]; exact sO (sV _) fun _ _ _ => sQ _
    _ = 2 := by rw [sC, hFc']; norm_num
 have : (2 / 3 : ℝ) ^ 2 ≤ m ^ 2 := sX0 (by linarith) zF; norm_num at this; linarith
private lemma q6u (u : Fin 6 → Euc 3) (d : ℝ) (zS : iA uC u d) :
  d ≤ 2 / (3 * sqrt 3) ∧ (d = 2 / (3 * sqrt 3) → i6 u) := by
 have yf : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 have zG : sqrt 3 * (2 / (3 * sqrt 3)) = 2 / 3 := by field_simp [yf.ne']
 by_cases yS : d < 2 / (3 * sqrt 3)
 · exact ⟨yS.le, fun he => by linarith⟩
 have ya : 2 / (3 * sqrt 3) ≤ d := lG yS
 rcases (q7 (by norm_num) (by norm_num) u d).mp zS with ⟨_, yM, zq⟩
 let m : ℝ := sqrt ((3 : ℕ) : ℝ) * d
 have zF : 2 / 3 ≤ m := by
  have : sqrt 3 * (2 / (3 * sqrt 3)) ≤ m :=
   by simpa only [m, kZ] using mL ya yf.le
  linarith
 have z9 : 0 < m := (by linarith); have z2 := qy z9 zq
 let S : Finset (Fin 3 → Bool) := univ.image fun i => q0 (u i)
 have yX : S.card = 6 := by rw [fJ _ z2]; simp
 let C : Finset (Fin 3 → Bool) := univ \ S
 have hCc : C.card = 2 := by
  rw [card_sdiff, inter_univ, yX, fC, k9, fF, kA]; norm_num
 rcases card_eq_two.mp hCc with ⟨tr1, tr2, hτne, zE⟩
 have zc : ∀ b : Fin 3 → Bool, b ∈ S ↔ b ≠ tr1 ∧ b ≠ tr2 := fun b => by
  refine ⟨fun hb => ⟨fun h => ?_, fun h => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · have hC : b ∈ C := by rw [zE]; simp [h]
    exact (j4.mp hC).2 hb
  · have hC : b ∈ C := by rw [zE]; simp [h]
    exact (j4.mp hC).2 hb
  · by_contra yj
    have : b ∈ C := j4.mpr ⟨mU _, yj⟩; rw [zE] at this; simp [h1, h2] at this
 have getIdx : ∀ b : Fin 3 → Bool, b ≠ tr1 → b ≠ tr2 →
  ∃ i : Fin 6, q0 (u i) = b := fun b h1 h2 => by
  rcases eI.mp ((zc b).mpr ⟨h1, h2⟩) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
 have zD : ∀ i : Fin 6, ∑ r : Fin 3, u i r ^ 2 = 1 := fun i => by
  have : ‖u i‖ ^ 2 = 1 := by rw [yM i]; norm_num
  rwa [q9] at this
 have yI : 1 ≤ q0v tr1 tr2 := card_pos.mpr (by
  by_contra yu
  exact hτne (funext fun r => kO.mp fun zN => yu ⟨r, mF.mpr ⟨mU _, zN⟩⟩))
 have yY : q0v tr1 tr2 ≤ 3 := lT (card_le_univ _) (by norm_num)
 have yK : q0v tr1 tr2 ≠ 1 := q6k zF z2 zD zq zc
 have yJ : q0v tr1 tr2 ≠ 2 := q6j zF yM z2 zD zq getIdx
 have hH3 : q0v tr1 tr2 = 3 := by omega
 clear yK
 have hτ₂ : tr2 = fun r => !tr1 r := funext fun r => by
  have hu : (univ.filter fun x : Fin 3 => tr1 x ≠ tr2 x) = univ :=
   kG _ (by rw [← q0v, hH3]; norm_num)
  have : tr1 r ≠ tr2 r := (mF.mp (show r ∈ univ.filter (fun x => tr1 x ≠ tr2 x) by rw [hu]; simp)).2
  revert this; cases tr1 r <;> cases tr2 r <;> simp
 let bp : Fin 3 → Fin 3 → Bool := fun r => Function.update tr1 r (!tr1 r)
 let bm : Fin 3 → Fin 3 → Bool := fun r => Function.update tr2 r (!tr2 r)
 have zo : ∀ r : Fin 3, ∃ i : Fin 6, q0 (u i) = bp r := fun r =>
  getIdx (bp r) (fun h => by have := k0 h r; simp [bp] at this)
   (fun h => by
    obtain ⟨r', hr'⟩ : ∃ r' : Fin 3, r' ≠ r := by
     fin_cases r <;> first | exact ⟨1, by dsimp; omega⟩ | exact ⟨0, by dsimp; omega⟩
    have := k0 h r'; simp [bp, hτ₂, hr'] at this)
 have zp : ∀ r : Fin 3, ∃ i : Fin 6, q0 (u i) = bm r := fun r => getIdx (bm r) (fun h => by
    obtain ⟨r', hr'⟩ : ∃ r' : Fin 3, r' ≠ r := by
     fin_cases r <;> first | exact ⟨1, by dsimp; omega⟩ | exact ⟨0, by dsimp; omega⟩
    have := k0 h r'; simp [bm, hτ₂, hr'] at this)
   (fun h => by have := k0 h r; simp [bm] at this)
 let ip : Fin 3 → Fin 6 := fun r => Classical.choose (zo r)
 let im : Fin 3 → Fin 6 := fun r => Classical.choose (zp r)
 have zV : ∀ r, q0 (u (ip r)) = bp r := fun r => kM (zo r)
 have zW : ∀ r, q0 (u (im r)) = bm r := fun r => kM (zp r)
 have z1 : ∀ i : Fin 6, u i 0 ^ 2 + u i 1 ^ 2 + u i 2 ^ 2 = 1 := fun i => by simpa [f3] using zD i
 have zX : ∀ (f : Fin 3 → Fin 6) (τ : Fin 3 → Bool), (∀ r,
   q0 (u (f r)) = Function.update τ r (!τ r)) →
  1 / 3 ≤ u (f 0) 0 ^ 2 + u (f 1) 1 ^ 2 + u (f 2) 2 ^ 2 ∧
   (u (f 0) 0 ^ 2 + u (f 1) 1 ^ 2 + u (f 2) 2 ^ 2 = 1 / 3 →
    |u (f 0) 0| = 1 / 3 ∧ |u (f 1) 1| = 1 / 3 ∧ |u (f 2) 2| = 1 / 3) := by
  intro f τ hf
  have yt : ∀ r1 r2 : Fin 3, r1 ≠ r2 → f r1 ≠ f r2 := fun r1 r2 hr he => by
   have := k0 ((hf r1).symm.trans (he ▸ hf r2)) r1; simp [hr] at this
  have zd : ∀ r1 r2 : Fin 3, r1 ≠ r2 → ∃ t ∈ sIC (0 : ℝ) 1, 2 / 3 ≤
    2 * (min (t * |u (f r1) r1|) ((1 - t) * |u (f r2) r1|) +
     min (t * |u (f r1) r2|) ((1 - t) * |u (f r2) r2|)) := fun r1 r2 hr =>
   qu hr (fun r h1 h2 => qc (by
    rw [hf r1, hf r2, uN h1, uN h2]))
    (lT zF (zq (f r1) (f r2) (yt r1 r2 hr)))
  have yh := q1z (aN (u (f 0) 0)) (aN (u (f 0) 2)) (aN (u (f 0) 1))
   (aN (u (f 1) 1)) (aN (u (f 1) 0)) (aN (u (f 1) 2))
   (aN (u (f 2) 2)) (aN (u (f 2) 1)) (aN (u (f 2) 0))
   (by simp only [sA]; linarith [z1 (f 0)])
   (by simp only [sA]; linarith [z1 (f 1)])
   (by simp only [sA]; linarith [z1 (f 2)])
   (zd 0 1 (by simp)) (zd 1 2 (by simp)) (zd 2 0 (by simp))
  simpa only [sA] using yh
 have zB := zX ip tr1 zV; have zC := zX im tr2 zW
 have z4 : ∀ r1 r2 r3 : Fin 3, r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
  2 * m ^ 2 ≤ u (ip r1) r3 ^ 2 + u (im r2) r3 ^ 2 ∧
   (2 * m ^ 2 = u (ip r1) r3 ^ 2 + u (im r2) r3 ^ 2 →
    |u (ip r1) r3| = m ∧ |u (im r2) r3| = m) := by
  intro r1 r2 r3 yL h13 h23
  have zL : ∀ r : Fin 3, r ≠ r3 → q0 (u (ip r1)) r = q0 (u (im r2)) r := by
   intro r yk
   have : r = r1 ∨ r = r2 := by
    rcases q1e yL h13 h23 r with h | h | h
    · exact oI h
    · exact oR h
    · exact (yk h).elim
   rcases this with rfl | rfl <;> simp [zV, zW, bp, bm, hτ₂, yL, yL.symm]
  have zN : ip r1 ≠ im r2 := fun he => by
   have := k0 ((zV r1).symm.trans (he ▸ zW r2)) r3
   simp [bp, bm, hτ₂, h13.symm, h23.symm] at this
  have yW := qq z9 (fun r yk => qc (zL r yk)) (zq (ip r1) (im r2) zN)
  have h2 := q09 (aN (u (ip r1) r3)) (aN (u (im r2) r3))
  have h0m := q0k (aN (u (ip r1) r3)) (aN (u (im r2) r3))
  have hms : m ^ 2 ≤ hm |u (ip r1) r3| |u (im r2) r3| ^ 2 := pL z9.le yW 2
  rw [sA, sA] at h2
  refine ⟨by linarith, fun ye => ?_⟩
  have zr := (q02 (aN (u (ip r1) r3)) (aN (u (im r2) r3))).mp (by rw [sA, sA]; linarith)
  have h1 : |u (ip r1) r3| ^ 2 = m ^ 2 := by
   have : |u (ip r1) r3| ^ 2 + |u (im r2) r3| ^ 2 = 2 * m ^ 2 := by rw [sA, sA]; linarith
   rw [← zr] at this; linarith
  have he1 : |u (ip r1) r3| = m := (sq_eq_sq₀ (aN _) z9.le).mp h1
  exact ⟨he1, zr.symm.trans he1⟩
 have zj := z4 0 1 2 (by simp) (by simp) (by simp)
 have zi := z4 0 2 1 (by simp) (by simp) (by simp)
 have zh := z4 1 0 2 (by simp) (by simp) (by simp)
 have zg := z4 1 2 0 (by simp) (by simp) (by simp)
 have zf := z4 2 0 1 (by simp) (by simp) (by simp)
 have ze := z4 2 1 0 (by simp) (by simp) (by simp)
 have z0p : 12 * m ^ 2 ≤ 16 / 3 := by
  linarith only [zj.1, zi.1, zh.1, zg.1, zf.1, ze.1, zB.1, zC.1,
   z1 (ip 0), z1 (ip 1), z1 (ip 2), z1 (im 0), z1 (im 1), z1 (im 2)]
 have g3 : m = 2 / 3 := lA (lG fun g => by
  have := sq_lt_sq' (by linarith only [z9]) g; norm_num at this; linarith only [this, z0p]) zF
 have yb : d = 2 / (3 * sqrt 3) :=
  mul_left_cancel₀ yf.ne' (by rw [zG]; simpa only [m, kZ] using g3)
 refine ⟨yb.le, fun _ => ?_⟩
 have z0a : 2 * m ^ 2 = 8 / 9 := by rw [g3]; norm_num
 have z5 : (u (ip 0) 2 ^ 2 + u (im 1) 2 ^ 2) + (u (ip 0) 1 ^ 2 + u (im 2) 1 ^ 2) +
  (u (ip 1) 2 ^ 2 + u (im 0) 2 ^ 2) + (u (ip 1) 0 ^ 2 + u (im 2) 0 ^ 2) +
  (u (ip 2) 1 ^ 2 + u (im 0) 1 ^ 2) + (u (ip 2) 0 ^ 2 + u (im 1) 0 ^ 2) +
  (u (ip 0) 0 ^ 2 + u (ip 1) 1 ^ 2 + u (ip 2) 2 ^ 2) +
  (u (im 0) 0 ^ 2 + u (im 1) 1 ^ 2 + u (im 2) 2 ^ 2) = 6 := by
  linarith only [z1 (ip 0), z1 (ip 1), z1 (ip 2), z1 (im 0), z1 (im 1), z1 (im 2)]
 have yw := zB.2 (lA (by linarith only [zj.1, zi.1, zh.1, zg.1, zf.1, ze.1, zC.1, z5, z0a]) zB.1)
 have yx := zC.2 (lA (by linarith only [zj.1, zi.1, zh.1, zg.1, zf.1, ze.1, zB.1, z5, z0a]) zC.1)
 have yH := zj.2 (lA zj.1 (by linarith only [zi.1, zh.1, zg.1, zf.1, ze.1, zB.1, zC.1, z5, z0a]))
 have yG := zi.2 (lA zi.1 (by linarith only [zj.1, zh.1, zg.1, zf.1, ze.1, zB.1, zC.1, z5, z0a]))
 have yF := zh.2 (lA zh.1 (by linarith only [zj.1, zi.1, zg.1, zf.1, ze.1, zB.1, zC.1, z5, z0a]))
 have yE := zg.2 (lA zg.1 (by linarith only [zj.1, zi.1, zh.1, zf.1, ze.1, zB.1, zC.1, z5, z0a]))
 have yD := zf.2 (lA zf.1 (by linarith only [zj.1, zi.1, zh.1, zg.1, ze.1, zB.1, zC.1, z5, z0a]))
 have yC := ze.2 (lA ze.1 (by linarith only [zj.1, zi.1, zh.1, zg.1, zf.1, zB.1, zC.1, z5, z0a]))
 rw [g3] at yH yG yF yE yD yC
 have z0 : ∀ (x c : ℝ) (b : Bool), 0 < c → |x| = c →
  (if 0 ≤ x then true else false) = b → x = q6 b * c := by
  intro x c b _ hx hb
  by_cases h0 : 0 ≤ x
  · rw [kI h0] at hb; subst hb; rw [aG h0] at hx; simp [q6, hx]
  · rw [kH h0] at hb; subst hb; rw [aO (lO h0)] at hx; simp [q6]; linarith only [hx]
 let s : Fin 3 → ℝ := fun r => q6 (tr1 r)
 refine ⟨s, qC tr1, fun a b zr => z2 (cA q0 zr), fun i => ?_⟩
 rcases (zc _).mp (mem_image_of_mem _ (mU i)) with ⟨yn, ym⟩
 have yc : (∃ r0 : Fin 3, i = ip r0) ∨ (∃ r0 : Fin 3, i = im r0) := by
  have z0h : 1 ≤ q0v (q0 (u i)) tr1 := card_pos.mpr (by
   by_contra he
   exact yn (funext fun r => kO.mp fun h => he ⟨r, mF.mpr ⟨mU _, h⟩⟩))
  have z0c : q0v (q0 (u i)) tr1 < 3 := by
   by_contra h3
   have z0d : q0v (q0 (u i)) tr1 ≤ 3 := lT (card_le_univ _) (by norm_num)
   have hu : (univ.filter fun r : Fin 3 => q0 (u i) r ≠ tr1 r) = univ :=
    kG _ (by rw [← q0v, fF]; omega)
   refine ym (funext fun r => ?_)
   have : q0 (u i) r ≠ tr1 r :=
    (mF.mp (show r ∈ univ.filter (fun x => q0 (u i) x ≠ tr1 x) by rw [hu]; simp)).2
   rw [hτ₂]; dsimp only; revert this
   cases q0 (u i) r <;> cases tr1 r <;> intro h <;> first | rfl | exact (h rfl).elim
  by_cases hc1 : q0v (q0 (u i)) tr1 = 1
  · rcases (qK tr1 (q0 (u i))).mp (by rwa [q1a]) with ⟨r0, hr0⟩
    exact oI ⟨r0, z2 (hr0.trans (zV r0).symm)⟩
  · have hc2 : q0v (q0 (u i)) tr1 = 2 := by omega
    have hc1' : q0v tr2 (q0 (u i)) = 1 := by
     have z0j : q0v (q0 (u i)) tr1 + q0v tr2 (q0 (u i)) = 3 := by
      simp only [q0v, hτ₂]
      have ye : (univ.filter fun r : Fin 3 => (!tr1 r) ≠ q0 (u i) r) =
       univ.filter fun r : Fin 3 => ¬(q0 (u i) r ≠ tr1 r) :=
       filter_congr fun r _ => by cases tr1 r <;> cases q0 (u i) r <;> simp
      rw [ye]
      simpa using k1
       (s := (univ : Finset (Fin 3))) (fun r => q0 (u i) r ≠ tr1 r)
     omega
    rcases (qK tr2 (q0 (u i))).mp hc1' with ⟨r0, hr0⟩
    exact oR ⟨r0, z2 (hr0.trans (zW r0).symm)⟩
 have zn : ∀ b : Bool, q6 (!b) = -q6 b := fun b => by cases b <;> simp [q6]
 rcases yc with ⟨r0, rfl⟩ | ⟨r0, rfl⟩
 · refine ⟨1, r0, oI rfl, ?_, fun r hr => ?_⟩
   · have z8 := k0 (zV r0) r0; simp only [q0, bp, uS] at z8
     have zr : |u (ip r0) r0| = 1 / 3 := by
      fin_cases r0 <;> [exact yw.1; exact yw.2.1; exact yw.2.2]
     rw [z0 _ _ _ (by norm_num) zr z8, zn]; simp [s]
   · have z8 := k0 (zV r0) r; simp only [q0, bp, uN hr] at z8
     have zr : |u (ip r0) r| = 2 / 3 := by
      fin_cases r0 <;> fin_cases r <;> first
       | exact (hr rfl).elim | exact yH.1 | exact yG.1
       | exact yF.1 | exact yE.1 | exact yD.1 | exact yC.1
     rw [z0 _ _ _ (by norm_num) zr z8]; simp [s]
 · refine ⟨-1, r0, oR rfl, ?_, fun r hr => ?_⟩
   · have z8 := k0 (zW r0) r0; simp only [q0, bm, hτ₂, uS, Bool.not_not] at z8
     have zr : |u (im r0) r0| = 1 / 3 := by
      fin_cases r0 <;> [exact yx.1; exact yx.2.1; exact yx.2.2]
     rw [z0 _ _ _ (by norm_num) zr z8]; simp [s]
   · have z8 := k0 (zW r0) r; simp only [q0, bm, hτ₂, uN hr] at z8
     have zr : |u (im r0) r| = 2 / 3 := by
      fin_cases r0 <;> fin_cases r <;> first
       | exact (hr rfl).elim | exact yH.2 | exact yG.2
       | exact yF.2 | exact yE.2 | exact yD.2 | exact yC.2
     rw [z0 _ _ _ (by norm_num) zr z8, zn]; simp [s]
/-- **Theorem 7**: Exact `d(C, 6) = 2 / (3 * sqrt 3)` and unique equatorial 6-cycles on `C`. -/
theorem cube_six_eq_unique :
    jammingDepth unitCube 6 = 2 / (3 * Real.sqrt 3) ∧
    ∀ u : Fin 6 → Euc 3, IsOptimalHoleConfig unitCube u ↔ IsEquatorialSixCycle u := by
 have hB : iB uC := qM; have yf : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 have zG : sqrt (3 : ℝ) * (2 / (3 * sqrt 3)) = 2 / 3 := by field_simp [yf.ne']
 have zm := q6a zG
 have zP : ∃ u : Fin 6 → Euc 3, i6 u := by
  let u₀ : Fin 6 → Euc 3 := fun i => qG (match i with
   | 0 => ![-1 / 3, 2 / 3, 2 / 3]
   | 1 => ![2 / 3, -1 / 3, 2 / 3]
   | 2 => ![2 / 3, 2 / 3, -1 / 3]
   | 3 => ![1 / 3, -2 / 3, -2 / 3]
   | 4 => ![-2 / 3, 1 / 3, -2 / 3]
   | 5 => ![-2 / 3, -2 / 3, 1 / 3])
  refine ⟨u₀, fun _ => 1, fun _ => oI rfl, fun i j zH => ?_, fun i => ?_⟩
  · let rk : Euc 3 → ℝ := fun x => 9 * x 0 + 3 * x 1
    have hrk : ∀ k : Fin 6, rk (u₀ k) = ![-1, 5, 8, 1, -5, -8] k := fun k => by
     fin_cases k <;> simp [rk, u₀] <;> norm_num
    have he : (![-1, 5, 8, 1, -5, -8] : Fin 6 → ℝ) i =
     ![-1, 5, 8, 1, -5, -8] j := by rw [← hrk i, ← hrk j, zH]
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; dsimp at he; norm_num at he)
  · fin_cases i
    · exact ⟨1, 0, oI rfl, by simp [u₀]; ring,
       fun r hr => by fin_cases r <;> first | (exfalso; exact hr rfl) | simp [u₀]⟩
    · exact ⟨1, 1, oI rfl, by simp [u₀]; ring,
       fun r hr => by fin_cases r <;> first | (exfalso; exact hr rfl) | simp [u₀]⟩
    · exact ⟨1, 2, oI rfl, by simp [u₀]; ring,
       fun r hr => by fin_cases r <;> first | (exfalso; exact hr rfl) | simp [u₀]⟩
    · exact ⟨-1, 0, oR rfl, by simp [u₀],
       fun r hr => by fin_cases r <;> first | (exfalso; exact hr rfl) | (simp [u₀]; ring)⟩
    · exact ⟨-1, 1, oR rfl, by simp [u₀],
       fun r hr => by fin_cases r <;> first | (exfalso; exact hr rfl) | (simp [u₀]; ring)⟩
    · exact ⟨-1, 2, oR rfl, by simp [u₀],
       fun r hr => by fin_cases r <;> first | (exfalso; exact hr rfl) | (simp [u₀]; ring)⟩
 have zI := q6u
 have hub : jammingDepth uC 6 ≤ 2 / (3 * sqrt 3) := qQ (by positivity) fun u d zS => (zI u d zS).1
 have hlb : 2 / (3 * sqrt 3) ≤ jammingDepth uC 6 := by
  rcases zP with ⟨u₀, hu₀⟩; exact qe (by norm_num) hB.1 (zm u₀ hu₀)
 have y9 : jammingDepth uC 6 = 2 / (3 * sqrt 3) := lA hub hlb
 exact ⟨y9, fun u => by
  rw [IsOptimalHoleConfig, y9]
  exact ⟨fun h => (zI u _ h).2 rfl, zm u⟩⟩
private noncomputable def q0P : Fin 7 → Fin 3 → ℝ
  | 0 => ![-5778834, -5770835, -5770835]
  | 1 => ![6327293, -5475645, -5475645]
  | 2 => ![-5483361, 6336909, -5456770]
  | 3 => ![-5483361, -5456770, 6336909]
  | 4 => ![-2912938, 6764421, 6764421]
  | 5 => ![6724000, -3069037, 6735639]
  | 6 => ![6724000, 6735639, -3069037]
private noncomputable def q0I : Fin 7 → ℝ
  | 0 => 499999989 / 50
  | 1 => 500000033 / 50
  | 2 => 250000003 / 25
  | 3 => 250000003 / 25
  | 4 => 499999977 / 50
  | 5 => 199999997 / 20
  | 6 => 199999997 / 20
private noncomputable def q1s : ℕ → ℕ → ℝ
  | 0, 1 => 130663 / 250000
  | 0, 2 => 4187 / 8000
  | 0, 3 => 4187 / 8000
  | 0, 4 => 53963 / 100000
  | 0, 5 => 2689 / 5000
  | 0, 6 => 2689 / 5000
  | 1, 2 => 46427 / 100000
  | 1, 3 => 46427 / 100000
  | 1, 4 => 110529 / 200000
  | 1, 5 => 55159 / 100000
  | 1, 6 => 55159 / 100000
  | 2, 3 => 92537 / 200000
  | 2, 4 => 1107 / 2000
  | 2, 5 => 110163 / 200000
  | 2, 6 => 110163 / 200000
  | 3, 4 => 1107 / 2000
  | 3, 5 => 110163 / 200000
  | 3, 6 => 110163 / 200000
  | 4, 5 => 312101 / 1000000
  | 4, 6 => 312101 / 1000000
  | 5, 6 => 34349 / 50000
  | _, _ => 1 / 2
private def q7F (a b : Fin 7) : Prop := 302031 / 500000 < 2 * (
 (if q0P a 0 * q0P b 0 < 0 then min (q1s a.1 b.1 * (|q0P a 0| / q0I a))
  ((1 - q1s a.1 b.1) * (|q0P b 0| / q0I b)) else 0) +
 (if q0P a 1 * q0P b 1 < 0 then min (q1s a.1 b.1 * (|q0P a 1| / q0I a))
  ((1 - q1s a.1 b.1) * (|q0P b 1| / q0I b)) else 0) +
 (if q0P a 2 * q0P b 2 < 0 then min (q1s a.1 b.1 * (|q0P a 2| / q0I a))
  ((1 - q1s a.1 b.1) * (|q0P b 2| / q0I b)) else 0))
private lemma q0Q0 (b : Fin 7) (h : (0 : Fin 7) < b) : q7F 0 b := by
 fin_cases b <;> first | exact absurd h (by dsimp; omega) |
  (dsimp [q7F, q0P, q0I, q1s]; norm_num1; simp only [if_true, if_false, min_def]
   norm_num1; simp only [if_true, if_false]; norm_num1)
private lemma q0Q1 (b : Fin 7) (h : (1 : Fin 7) < b) : q7F 1 b := by
 fin_cases b <;> first | exact absurd h (by dsimp; omega) |
  (dsimp [q7F, q0P, q0I, q1s]; norm_num1; simp only [if_true, if_false, min_def]
   norm_num1; simp only [if_true, if_false]; norm_num1)
private lemma q0Q2 (b : Fin 7) (h : (2 : Fin 7) < b) : q7F 2 b := by
 fin_cases b <;> first | exact absurd h (by dsimp; omega) |
  (dsimp [q7F, q0P, q0I, q1s]; norm_num1; simp only [if_true, if_false, min_def]
   norm_num1; simp only [if_true, if_false]; norm_num1)
private lemma q0Q3 (b : Fin 7) (h : (3 : Fin 7) < b) : q7F 3 b := by
 fin_cases b <;> first | exact absurd h (by dsimp; omega) |
  (dsimp [q7F, q0P, q0I, q1s]; norm_num1; simp only [if_true, if_false, min_def]
   norm_num1; simp only [if_true, if_false]; norm_num1)
private lemma q0Q4 (a b : Fin 7) (ha : 4 ≤ a.1) (h : a < b) : q7F a b := by
 fin_cases a <;> first | exact absurd ha (by dsimp; omega) |
  (fin_cases b <;> first | exact absurd h (by dsimp; omega) |
   (dsimp [q7F, q0P, q0I, q1s]; norm_num1; simp only [if_true, if_false, min_def]
    norm_num1; simp only [if_true, if_false]; norm_num1))
private lemma q0Q : 302031 / (500000 * sqrt 3) < jammingDepth uC 7 := by
 rw [show 302031 / (500000 * sqrt (3 : ℝ)) = (302031 / 500000) / sqrt 3 by ring]
 refine q0B (by norm_num) q0P q0I (302031 / 500000) (by norm_num)
   (fun i => by fin_cases i <;> dsimp [q0I] <;> norm_num)
   (fun i => by fin_cases i <;> dsimp [q0P] <;> norm_num)
   (fun i => by fin_cases i <;> dsimp [q0P, q0I] <;> norm_num1)
   (fun i j z1 => by
    have z0 : ∀ a b : Fin 7, a < b → 302031 / 500000 < 2 * (
      (if q0P a 0 * q0P b 0 < 0 then min (q1s a.1 b.1 * (|q0P a 0| / q0I a))
        ((1 - q1s a.1 b.1) * (|q0P b 0| / q0I b)) else 0) +
      (if q0P a 1 * q0P b 1 < 0 then min (q1s a.1 b.1 * (|q0P a 1| / q0I a))
        ((1 - q1s a.1 b.1) * (|q0P b 1| / q0I b)) else 0) +
      (if q0P a 2 * q0P b 2 < 0 then min (q1s a.1 b.1 * (|q0P a 2| / q0I a))
        ((1 - q1s a.1 b.1) * (|q0P b 2| / q0I b)) else 0)) := fun a b hab => by
     fin_cases a
     · exact q0Q0 b hab
     · exact q0Q1 b hab
     · exact q0Q2 b hab
     · exact q0Q3 b hab
     all_goals exact q0Q4 _ b (by simp) hab
    refine ⟨q1s i.1 j.1,
     by unfold q1s; split <;> norm_num1,
     by unfold q1s; split <;> norm_num1,
     by rw [f3]; exact z0 i j z1⟩)
private noncomputable def q0p (s : ℝ) : ℝ :=
  let m : ℝ := sqrt 3 * s
  let dv : ℝ := sqrt ((4 - 3 * s ^ 2) / 8)
  2 * (m * dv / (2 * dv - m)) ^ 2 + (m / (2 - 3 * s)) ^ 2 - 1
private lemma q1i : ∃ s7 : ℝ, 302027 / (500000 * sqrt 3) < s7 ∧ s7 < 302029 / (500000 * sqrt 3) ∧
  cubeSevenSymPoly s7 = 0 ∧ q0p s7 = 0 ∧ (∀ s : ℝ, 0 < s → s < 1 / 2 → q0p s ≤ 0 → s ≤ s7) := by
 have zp : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 have zn : (4330127 / 2500000 : ℝ) < sqrt 3 := by
  have hq : (4330127 / 2500000 : ℝ) ^ 2 < sqrt 3 ^ 2 := by rw [sS (by norm_num)]; norm_num1
  nlinarith only [hq, rP.mpr (show (0 : ℝ) < 3 by norm_num1)]
 have zo : sqrt (3 : ℝ) < 17320509 / 10000000 := by
  have hq : sqrt (3 : ℝ) ^ 2 < (17320509 / 10000000) ^ 2 := by rw [sS (by norm_num)]; norm_num1
  nlinarith only [hq, rP.mpr (show (0 : ℝ) < 3 by norm_num1)]
 have z0 : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → 0 < 2 - 3 * s ∧ 0 < (4 - 3 * s ^ 2) / 8 ∧
   0 < 2 * sqrt ((4 - 3 * s ^ 2) / 8) - sqrt 3 * s := fun s hs zh => by
  have h1 : 0 < 2 - 3 * s := by linarith only [zh]
  have h2 : 0 < (4 - 3 * s ^ 2) / 8 := by nlinarith only [hs, zh]
  have h3 : (sqrt 3 * s) ^ 2 < (2 * sqrt ((4 - 3 * s ^ 2) / 8)) ^ 2 := by
   rw [wP, wP, sS (by norm_num), sS h2.le]; nlinarith only [hs, zh]
  exact ⟨h1, h2, by nlinarith only [h3, rP.mpr h2]⟩
 have z9 : ∀ s1 s2 : ℝ, 0 < s1 → s1 < s2 → s2 ≤ 1 / 2 →
  q0p s1 < q0p s2 := fun s1 s2 zh h12 zg => by
  rcases z0 s1 zh (lT h12.le zg) with ⟨zT, hd1, zW⟩
  rcases z0 s2 (lt_trans zh h12) zg with ⟨zS, zE, zV⟩
  let dv1 := sqrt ((4 - 3 * s1 ^ 2) / 8)
  let dv2 := sqrt ((4 - 3 * s2 ^ 2) / 8)
  have zN : dv2 < dv1 := sqrt_lt_sqrt zE.le (by nlinarith only [zh, h12])
  have zc : 0 < dv2 := rP.mpr zE
  have zk : sqrt 3 * s1 / (2 - 3 * s1) < sqrt 3 * s2 / (2 - 3 * s2) := by
   rw [div_lt_div_iff₀ zT zS]; nlinarith only [zp, h12]
  have zl : sqrt 3 * s1 * dv1 / (2 * dv1 - sqrt 3 * s1) <
   sqrt 3 * s2 * dv2 / (2 * dv2 - sqrt 3 * s2) := by
   rw [div_lt_div_iff₀ zW zV]
   have hid : sqrt 3 * s2 * dv2 * (2 * dv1 - sqrt 3 * s1) -
    sqrt 3 * s1 * dv1 * (2 * dv2 - sqrt 3 * s2) =
    2 * sqrt 3 * (dv1 * dv2) * (s2 - s1) + 3 * (s1 * s2) * (dv1 - dv2) := by
    have zB : sqrt (3 : ℝ) ^ 2 = 3 := sS (by norm_num)
    linear_combination (dv1 - dv2) * s1 * s2 * zB
   have hp1 : 0 < 2 * sqrt 3 * (dv1 * dv2) * (s2 - s1) :=
    mP (mP (by positivity) (mP (lt_trans zc zN) zc)) (bP.mpr h12)
   have hp2 : 0 < 3 * (s1 * s2) * (dv1 - dv2) :=
    mP (mP (by norm_num) (mP zh (lt_trans zh h12))) (bP.mpr zN)
   linarith only [hid, hp1, hp2]
  have zy : 0 ≤ sqrt 3 * s1 / (2 - 3 * s1) := by positivity
  have zz : 0 ≤ sqrt 3 * s1 * dv1 / (2 * dv1 - sqrt 3 * s1) := by positivity
  unfold q0p; dsimp only; nlinarith only [zk, zl, zy, zz]
 let z2 : ℝ := 302027 / (500000 * sqrt 3)
 let z3 : ℝ := 302029 / (500000 * sqrt 3)
 have z4 : 0 < z2 := by positivity
 have z7 : z2 < z3 := by
  simp only [z2, z3]
  rw [show 302027 / (500000 * sqrt (3 : ℝ)) = (302027 / 500000) / sqrt 3 by ring,
   show 302029 / (500000 * sqrt (3 : ℝ)) = (302029 / 500000) / sqrt 3 by ring]
  exact div_lt_div_of_pos_right (by norm_num) zp
 have z1 : z3 < 1 / 2 := by
  have : (302029 : ℝ) < 1 / 2 * (500000 * sqrt 3) := by linarith only [zn]
  exact (div_lt_iff₀ (by positivity)).mpr this
 have zt : q0p z2 < 0 := by
  unfold q0p; dsimp only
  have hm : sqrt 3 * z2 = 302027 / 500000 := by simp only [z2]; field_simp [zp.ne']
  have zg : 3 * z2 ^ 2 = (302027 / 500000 : ℝ) ^ 2 := by rw [← hm, wP, sS (by norm_num)]
  have zx : (1685211 / 2500000 : ℝ) < sqrt ((4 - 3 * z2 ^ 2) / 8) := by
   refine lt_sqrt_of_sq_lt ?_; rw [zg]; norm_num
  have zX : 3 * z2 = sqrt 3 * (302027 / 500000) := by rw [← hm, ← j0, mS (by norm_num)]
  have zk : (302027 / 500000) / (2 - 3 * z2) <
   (302027 / 500000) / (2 - (17320509 / 10000000) * (302027 / 500000)) :=
   div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [zX, zo])
  have zl : (302027 / 500000) * sqrt ((4 - 3 * z2 ^ 2) / 8) /
   (2 * sqrt ((4 - 3 * z2 ^ 2) / 8) - 302027 / 500000) <
   (302027 / 500000) * (1685211 / 2500000) /
   (2 * (1685211 / 2500000) - 302027 / 500000) := by
   rw [div_lt_div_iff₀ (by linarith only [zx]) (by norm_num)]; linarith only [zx]
  rw [hm]
  have zH : 0 ≤ (302027 / 500000) * sqrt ((4 - 3 * z2 ^ 2) / 8) /
   (2 * sqrt ((4 - 3 * z2 ^ 2) / 8) - 302027 / 500000) :=
   dN (by positivity) (by linarith only [zx])
  have zF : 0 ≤ (302027 / 500000) / (2 - 3 * z2) := dN (by norm_num) (z0 z2 z4 (by linarith)).1.le
  have zq : 2 * ((302027 / 500000 : ℝ) * (1685211 / 2500000) /
   (2 * (1685211 / 2500000) - 302027 / 500000)) ^ 2 +
   ((302027 / 500000) / (2 - (17320509 / 10000000) * (302027 / 500000))) ^ 2 < 1 := by
   norm_num
  linarith only [pL zH zl.le 2, pL zF zk.le 2, zq]
 have zu : 0 < q0p z3 := by
  unfold q0p; dsimp only
  have hm : sqrt 3 * z3 = 302029 / 500000 := by simp only [z3]; field_simp [zp.ne']
  have zg : 3 * z3 ^ 2 = (302029 / 500000 : ℝ) ^ 2 := by rw [← hm, wP, sS (by norm_num)]
  have zw : sqrt ((4 - 3 * z3 ^ 2) / 8) < 6740841 / 10000000 := by
   rw [sqrt_lt' (by norm_num), zg]; norm_num
  have zX : 3 * z3 = sqrt 3 * (302029 / 500000) := by rw [← hm, ← j0, mS (by norm_num)]
  have zG : (302029 / 500000) / (2 - (4330127 / 2500000) * (302029 / 500000)) <
   (302029 / 500000) / (2 - 3 * z3) :=
   div_lt_div_of_pos_left (by norm_num) (by linarith only [zX, zo]) (by linarith only [zX, zn])
  have zf : 0 < 2 * sqrt ((4 - 3 * z3 ^ 2) / 8) - 302029 / 500000 := by
   have := (z0 z3 (by linarith) z1.le).2.2; rwa [hm] at this
  have zI : (302029 / 500000) * (6740841 / 10000000) /
   (2 * (6740841 / 10000000) - 302029 / 500000) <
   (302029 / 500000) * sqrt ((4 - 3 * z3 ^ 2) / 8) /
   (2 * sqrt ((4 - 3 * z3 ^ 2) / 8) - 302029 / 500000) := by
   rw [div_lt_div_iff₀ (by norm_num) zf]; linarith only [zw]
  rw [hm]
  have zq : (1 : ℝ) < 2 * ((302029 / 500000 : ℝ) * (6740841 / 10000000) /
   (2 * (6740841 / 10000000) - 302029 / 500000)) ^ 2 +
   ((302029 / 500000) / (2 - (4330127 / 2500000) * (302029 / 500000))) ^ 2 := by
   norm_num
  linarith only [pL (by norm_num1) zI.le 2, pL (by norm_num1) zG.le 2, zq]
 have zj : ContinuousOn q0p (sIC z2 z3) := by
  unfold q0p
  have zb : ContinuousOn (fun s : ℝ => sqrt ((4 - 3 * s ^ 2) / 8)) (sIC z2 z3) :=
   (continuous_sqrt.comp ((cC.sub (cC.mul (continuous_pow 2))).div_const 8)).continuousOn
  have zd : ContinuousOn (fun s : ℝ => sqrt 3 * s) (sIC z2 z3) := (cC.mul cI).continuousOn
  exact ((continuousOn_const.mul (((zd.mul zb).div ((continuousOn_const.mul zb).sub zd) fun s hs =>
    (z0 s (lL z4 hs.1) (lT hs.2 z1.le)).2.2.ne').pow 2)).add
   ((zd.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun s hs =>
    (z0 s (lL z4 hs.1) (lT hs.2 z1.le)).1.ne').pow 2)).sub continuousOn_const
 rcases intermediate_value_Icc z7.le zj ⟨zt.le, zu.le⟩ with
  ⟨s7, ⟨hs7_lo, hs7_hi⟩, hs7_eq⟩
 have z5 : z2 < s7 := k2 hs7_lo fun he => by rw [← he] at hs7_eq; linarith only [zt, hs7_eq]
 have z8 : s7 < z3 := k2 hs7_hi fun he => by rw [he] at hs7_eq; linarith only [zu, hs7_eq]
 have zi : cubeSevenSymPoly s7 = 0 := by
  rcases z0 s7 (lt_trans z4 z5) (lT z8.le z1.le) with
   ⟨zR, zO, zU⟩
  let m := sqrt 3 * s7
  let dv := sqrt ((4 - 3 * s7 ^ 2) / 8)
  have za : m ^ 2 = 3 * s7 ^ 2 := by simp only [m]; rw [wP, sS (by norm_num)]
  have ze : dv ^ 2 = (4 - 3 * s7 ^ 2) / 8 := sS zO.le
  have h1 : 2 * (m * dv) ^ 2 * (2 - 3 * s7) ^ 2 =
   ((2 - 3 * s7) ^ 2 - m ^ 2) * (2 * dv - m) ^ 2 := by
   have he : 2 * (m * dv / (2 * dv - m)) ^ 2 + (m / (2 - 3 * s7)) ^ 2 = 1 := sZ.mp hs7_eq
   have zK : (2 * dv - m) ^ 2 ≠ 0 := pow_ne_zero 2 zU.ne'
   have zJ : (2 - 3 * s7) ^ 2 ≠ 0 := pow_ne_zero 2 zR.ne'; rw [vP, vP] at he
   have zD := cA (fun z => z * ((2 * dv - m) ^ 2 * (2 - 3 * s7) ^ 2)) he; rw [add_mul] at zD
   have zQ : 2 * ((m * dv) ^ 2 / (2 * dv - m) ^ 2) * ((2 * dv - m) ^ 2 * (2 - 3 * s7) ^ 2) =
    2 * (m * dv) ^ 2 * (2 - 3 * s7) ^ 2 := by
    rw [← j0 (2 * _), j0 2, mD _ zK]
   have zP : m ^ 2 / (2 - 3 * s7) ^ 2 * ((2 * dv - m) ^ 2 * (2 - 3 * s7) ^ 2) =
    m ^ 2 * (2 * dv - m) ^ 2 := by
    rw [mul_comm ((2 * dv - m) ^ 2), ← j0, mD _ zJ]
   rw [zQ, zP, oM] at zD; linarith only [zD]
  let E : ℝ := 4 - 12 * s7 + 6 * s7 ^ 2
  let z6 : ℝ := (3 / 2) * s7 ^ 2 * (4 - 3 * s7 ^ 2) * (2 - 3 * s7) ^ 2
  have hE : (2 - 3 * s7) ^ 2 - m ^ 2 = E := by rw [za]; simp only [E]; ring
  have zr : (4 + 3 * s7 ^ 2) * E - z6 = 8 * m * dv * E := by
   have zv : (2 * dv - m) ^ 2 = (4 + 3 * s7 ^ 2) / 2 - 4 * m * dv := by
    calc (2 * dv - m) ^ 2 = 4 * dv ^ 2 + m ^ 2 - 4 * m * dv := by ring
      _ = (4 + 3 * s7 ^ 2) / 2 - 4 * m * dv := by rw [ze, za]; ring
   have h2A : 4 * (m * dv) ^ 2 * (2 - 3 * s7) ^ 2 = z6 := by rw [wP, za, ze]; simp only [z6]; ring
   rw [hE, zv] at h1; linarith only [h1, h2A]
  have zm : ((4 + 3 * s7 ^ 2) * E - z6) ^ 2 - 24 * s7 ^ 2 * (4 - 3 * s7 ^ 2) * E ^ 2 = 0 := by
   rw [zr]
   calc (8 * m * dv * E) ^ 2 - 24 * s7 ^ 2 * (4 - 3 * s7 ^ 2) * E ^ 2
         = 64 * m ^ 2 * dv ^ 2 * E ^ 2 - 24 * s7 ^ 2 * (4 - 3 * s7 ^ 2) * E ^ 2 := by ring
     _ = 0 := by rw [za, ze]; ring
  have zC : ((4 + 3 * s7 ^ 2) * E - z6) ^ 2 -
   24 * s7 ^ 2 * (4 - 3 * s7 ^ 2) * E ^ 2 = (1 / 4) * cubeSevenSymPoly s7 := by
   simp only [E, z6, cubeSevenSymPoly]; ring
  linarith only [zm, zC]
 refine ⟨s7, z5, z8, zi, hs7_eq, fun s hs0 zh hle => ?_⟩
 exact lG fun zL => by linarith only [hs7_eq, hle, z9 s7 s (lt_trans z4 z5) zL zh.le]
private lemma q7w {s7 : ℝ} (zU : 302027 / (500000 * sqrt 3) < s7)
  (zV : s7 < 302029 / (500000 * sqrt 3)) (ym : q0p s7 = 0) :
  ∃ u : Fin 7 → Euc 3, i7 u ∧ iA uC u s7 := by
 have z5 : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 have zd : 0 < s7 := lt_trans (by positivity) zU
 have zK : s7 < 2 / 5 := by
  have : (17 / 10 : ℝ) < sqrt 3 := by
   exact lt_sqrt_of_sq_lt (by norm_num1)
  have : (302029 : ℝ) < 2 / 5 * (500000 * sqrt 3) := by linarith
  exact lt_trans zV ((div_lt_iff₀ (by positivity)).mpr this)
 let m : ℝ := sqrt 3 * s7
 have zw : 302027 / 500000 < m ∧ m < 302029 / 500000 := ⟨by
   have := pF zU z5
   have he : sqrt (3 : ℝ) * (302027 / (500000 * sqrt 3)) = 302027 / 500000 := by
    field_simp [z5.ne']
   linarith,
   by
    have := pF zV z5
    have he : sqrt (3 : ℝ) * (302029 / (500000 * sqrt 3)) = 302029 / 500000 := by
     field_simp [z5.ne']
    linarith⟩
 let x0 : ℝ := 1 / sqrt 3
 let b : ℝ := m / (2 - 3 * s7)
 let c : ℝ := m / 2
 let dv : ℝ := sqrt ((4 - 3 * s7 ^ 2) / 8)
 have hs7q : s7 ^ 2 < (2 / 5 : ℝ) ^ 2 := sq_lt_sq' (by linarith) zK
 have hd4 : 0 < (4 - 3 * s7 ^ 2) / 8 := by linarith
 have z0 : 0 < dv := rP.mpr hd4
 have zl : 0 < 2 * dv - m := by
  have h1 : m ^ 2 = 3 * s7 ^ 2 := by simp only [m]; rw [wP, sS (by norm_num)]
  have h2 : (2 * dv) ^ 2 = 4 * ((4 - 3 * s7 ^ 2) / 8) := by rw [wP, sS hd4.le]; ring
  exact bP.mpr (lt_of_not_ge fun g => by linarith [sX0 (by linarith) g])
 let a : ℝ := m * dv / (2 * dv - m)
 have zh : 0 < b := dP (by linarith) (by linarith)
 have z6 : 0 < a := dP (mP (by linarith) z0) zl; have zn : 0 < c := (by simp only [c]; linarith)
 have zS : 2 * a ^ 2 + b ^ 2 = 1 := by have : q0p s7 = 2 * a ^ 2 + b ^ 2 - 1 := rfl; linarith
 have zR : c ^ 2 + 2 * dv ^ 2 = 1 := by
  simp only [c, dv, m]; rw [sS hd4.le, vP, wP, sS (by norm_num)]; ring
 let u : Fin 7 → Euc 3 := fun i => qG (match i with
  | 0 => ![-x0, -x0, -x0]
  | 1 => ![b, -a, -a]
  | 2 => ![-a, b, -a]
  | 3 => ![-a, -a, b]
  | 4 => ![-c, dv, dv]
  | 5 => ![dv, -c, dv]
  | 6 => ![dv, dv, -c])
 have zp : ∀ i : Fin 7, ‖u i‖ = 1 := fun i => by
  have hsq : ‖u i‖ ^ 2 = 1 := by
   rw [q9, f3]
   fin_cases i
   · simp only [u, qn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, x0]; norm_num
   all_goals simp only [u, qn, Matrix.cons_val_zero, Matrix.cons_val_one,
     Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith
  exact qN1 (nG (u i)) hsq
 have zb : i7 u := by
  refine ⟨zp, fun _ => 1, Equiv.refl _, Equiv.refl _, x0, a, b, c, dv,
   fun _ => oI rfl, by positivity, z6.le, zh.le, zn.le, z0.le, ?_⟩
  have yk : ∀ i, cubeSymm (fun _ : Fin 3 => (1 : ℝ)) (Equiv.refl _) (u i) = u i :=
   fun i => by ext r; simp [cubeSymm]
  simp only [Equiv.refl_apply, yk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
 have zX : 3 / 5 < dv := by
  simp only [dv]; refine lt_sqrt_of_sq_lt ?_
  have : 3 * s7 ^ 2 = m ^ 2 := by simp only [m]; rw [wP, sS (by norm_num)]
  nlinarith only [this, zw.1, zw.2]
 have z9 : m / 2 < a := by simp only [a]; rw [lt_div_iff₀ zl]; nlinarith only [zw.1, z0]
 have z8 : m / 2 < b := by
  simp only [b]; rw [lt_div_iff₀ (by linarith)]; nlinarith only [zd, zw.1]
 have z2 : ∀ i j : Fin 7, i < j → m ≤ cubePairSep (u i) (u j) := fun i j zx => by
  have zy : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
   m ≤ 2 * (if u i 0 * u j 0 < 0 then min (t * |u i 0|) ((1 - t) * |u j 0|) else 0) +
    2 * (if u i 1 * u j 1 < 0 then min (t * |u i 1|) ((1 - t) * |u j 1|) else 0) +
    2 * (if u i 2 * u j 2 < 0 then min (t * |u i 2|) ((1 - t) * |u j 2|) else 0) →
   m ≤ cubePairSep (u i) (u j) := fun t zI zH h => by
   refine lT ?_ (qx (u i) (u j) zI zH)
   unfold qi; rw [f3]; linarith
  have z4 : 0 < x0 := oD.mpr z5
  have yg : 0 ≤ b / (x0 + b) ∧ b / (x0 + b) ≤ 1 :=
   ⟨by positivity, (kX (by positivity)).mpr (by linarith)⟩
  have y6 : 0 ≤ dv / (a + dv) ∧ dv / (a + dv) ≤ 1 :=
   ⟨by positivity, (kX (by positivity)).mpr (by linarith)⟩
  have z3 : 2 * min ((b / (x0 + b)) * x0) ((1 - b / (x0 + b)) * b) = m := by
   have he : (1 - b / (x0 + b)) * b = (b / (x0 + b)) * x0 := by field_simp; ring
   rw [he, min_self]; have h1 : 2 - 3 * s7 ≠ 0 := (by linarith)
   have h2 : sqrt (3 : ℝ) * m = 3 * s7 := by
    simp only [m]
    calc sqrt (3 : ℝ) * (sqrt 3 * s7) = sqrt (3 : ℝ) ^ 2 * s7 := by ring
      _ = 3 * s7 := by rw [sS (by norm_num)]
   have hd : 2 - 3 * s7 + m * sqrt 3 = 2 := by rw [mul_comm m (sqrt 3), h2]; ring
   have yn : 2 - 3 * s7 + m * sqrt 3 ≠ 0 := by rw [hd]; norm_num
   have yf : b / (x0 + b) * x0 = m / (2 - 3 * s7 + m * sqrt 3) := by
    simp only [x0, b]; field_simp [z5.ne', h1, yn]
   rw [yf, hd]; ring
  have ze : 2 * min ((dv / (a + dv)) * a) ((1 - dv / (a + dv)) * dv) = m := by
   have he : (1 - dv / (a + dv)) * dv = (dv / (a + dv)) * a := by field_simp; ring
   rw [he, min_self]; simp only [a]; field_simp [zl.ne']; ring
  have zi : m / 2 < x0 := by
   simp only [x0]; rw [lt_div_iff₀ z5]
   have h32 : sqrt (3 : ℝ) < 2 := by
    have hq : sqrt (3 : ℝ) ^ 2 < 4 := by rw [sS (by norm_num)]; norm_num
    nlinarith only [hq, z5]
   nlinarith only [h32, zw.2, z5]
  have za : ∀ p q : ℝ, 0 < p → 0 < q → -p * q < 0 ∧ p * -q < 0 := fun _ _ hp hq =>
   ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hq, mul_neg_of_pos_of_neg hp (neg_lt_zero.mpr hq)⟩
  have y9 : ∀ p q : ℝ, 0 < p → 0 < q → ¬(-p * -q < 0) ∧ ¬(p * q < 0) := fun _ _ hp hq =>
   ⟨not_lt.mpr (by rw [neg_mul_neg]; exact mN hp.le hq.le), not_lt.mpr (mN hp.le hq.le)⟩
  have hcdv : c ≤ dv := by simp only [c]; linarith only [zw.2, zX]
  have zv : ∀ p q : ℝ, m / 2 ≤ p → m / 2 ≤ q →
   m / 2 ≤ 2 * min ((1 / 2) * p) ((1 - 1 / 2) * q) := fun p q hp hq => by
   have : m / 4 ≤ min ((1 / 2) * p) ((1 - 1 / 2) * q) :=
    le_min (by linarith only [hp]) (by linarith only [hq])
   linarith only [this]
  have hmc : m ≤ 2 * min ((1 / 2) * c) ((1 - 1 / 2) * dv) +
   2 * min ((1 / 2) * dv) ((1 - 1 / 2) * c) := by
   rw [min_eq_left (by linarith only [hcdv]),
     min_eq_right (by linarith only [hcdv])]; simp only [c]; linarith only
  have ye : ∀ p q p' q' r' s' : ℝ, 0 < p → 0 < q → 0 < p' → 0 < q' → 0 < r' → 0 < s' →
   (∃ t ∈ sIC (0 : ℝ) 1, m ≤ 2 * min (t * p) ((1 - t) * q)) →
   ∀ x y : Euc 3, ((x 0 = -p ∧ y 0 = q ∧ x 1 = -p' ∧ y 1 = -q' ∧ x 2 = -r' ∧ y 2 = -s') ∨
     (x 1 = -p ∧ y 1 = q ∧ x 0 = -p' ∧ y 0 = -q' ∧ x 2 = -r' ∧ y 2 = -s') ∨
     (x 2 = -p ∧ y 2 = q ∧ x 0 = -p' ∧ y 0 = -q' ∧ x 1 = -r' ∧ y 1 = -s')) →
    m ≤ cubePairSep x y := by
   intro p q p' q' r' s' hp hq hp' hq' hr' hs' ⟨t, ⟨zI, zH⟩, yi⟩ x y zr
   refine lT ?_ (qx x y zI zH)
   unfold qi; rw [f3]; have zO := (y9 p' q' hp' hq').1; have zN := (y9 r' s' hr' hs').1
   have zt := (za p q hp hq).1
   rcases zr with ⟨e0, f0, e1, f1, e2, f2⟩ | ⟨e1, f1, e0, f0, e2, f2⟩ |
    ⟨e2, f2, e0, f0, e1, f1⟩ <;>
    (rw [e0, f0, e1, f1, e2, f2]; simp only [kI zt, kH zO, kH zN, kE, aP hp,
      aP hq]; linarith only [yi])
  have zB : ∀ p₁ q₁ p2 q₂ : ℝ, m ≤ 2 * min ((1 / 2) * |p₁|) ((1 - 1 / 2) * |q₁|) +
   2 * min ((1 / 2) * |p2|) ((1 - 1 / 2) * |q₂|) → p₁ * q₁ < 0 → p2 * q₂ < 0 →
   ∀ x y : Euc 3, ((x 0 = p₁ ∧ y 0 = q₁ ∧ x 1 = p2 ∧ y 1 = q₂) ∨
     (x 0 = p₁ ∧ y 0 = q₁ ∧ x 2 = p2 ∧ y 2 = q₂) ∨
     (x 1 = p₁ ∧ y 1 = q₁ ∧ x 2 = p2 ∧ y 2 = q₂)) →
    m ≤ cubePairSep x y := by
   intro p₁ q₁ p2 q₂ yi zD zT x y zr
   refine lT ?_ (qx x y (t := 1 / 2) (by norm_num) (by norm_num))
   unfold qi; rw [f3]
   have zP : ∀ z w : Euc 3, ∀ r : Fin 3,
    0 ≤ if z r * w r < 0 then min ((1 / 2 : ℝ) * |z r|) ((1 - 1 / 2) * |w r|) else 0 :=
    fun z w r => by split_ifs <;> positivity
   rcases zr with ⟨e0, f0, e1, f1⟩ | ⟨e0, f0, e2, f2⟩ | ⟨e1, f1, e2, f2⟩
   · have h2 := zP x y 2; rw [e0, f0, e1, f1, kI zD, kI zT]; linarith only [yi, h2]
   · have h1 := zP x y 1; rw [e0, f0, e2, f2, kI zD, kI zT]; linarith only [yi, h1]
   · have h0 := zP x y 0; rw [e1, f1, e2, f2, kI zD, kI zT]; linarith only [yi, h0]
  have c01 := ye x0 b x0 a x0 a z4 zh z4 z6 z4 z6 ⟨_, yg, z3.ge⟩
  have c04 := zB (-x0) dv (-x0) dv (by
   simp only [kE, aP z4, aP z0]
   linarith only [zv x0 dv zi.le hcdv]) (za x0 dv z4 z0).1
   (za x0 dv z4 z0).1
  have c12 := zB b (-a) (-a) b (by
   simp only [kE, aP z6, aP zh]
   linarith only [zv b a z8.le z9.le, zv a b z9.le z8.le])
   (za b a zh z6).2 (za a b z6 zh).1
  have c14 := zB b (-c) (-a) dv (by
   simp only [kE, aP z6, aP zh, aP zn, aP z0]
   linarith only [zv b c z8.le kP, zv a dv z9.le hcdv])
   (za b c zh zn).2 (za a dv z6 z0).1
  have c36 := zB (-a) dv b (-c) (by
   simp only [kE, aP z6, aP zh, aP zn, aP z0]
   linarith only [zv b c z8.le kP, zv a dv z9.le hcdv])
   (za a dv z6 z0).1 (za b c zh zn).2
  have c15 : ∀ x y : Euc 3, ((x 2 = -a ∧ y 2 = dv ∧ x 0 * y 0 ≥ 0 ∧ x 1 * y 1 ≥ 0) ∨
    (x 1 = -a ∧ y 1 = dv ∧ x 0 * y 0 ≥ 0 ∧ x 2 * y 2 ≥ 0) ∨
    (x 0 = -a ∧ y 0 = dv ∧ x 1 * y 1 ≥ 0 ∧ x 2 * y 2 ≥ 0)) →
   m ≤ cubePairSep x y := by
   intro x y zr
   refine lT ?_ (qx x y y6.1 y6.2)
   unfold qi; rw [f3]; have zt := (za a dv z6 z0).1
   rcases zr with ⟨e2, f2, g0, g1⟩ | ⟨e1, f1, g0, g2⟩ | ⟨e0, f0, g1, g2⟩
   · rw [kH (j3.mpr g0), kH (j3.mpr g1), e2, f2, kI zt,
      kE, aP z6, aP z0]; linarith only [ze.ge]
   · rw [kH (j3.mpr g0), kH (j3.mpr g2), e1, f1, kI zt,
      kE, aP z6, aP z0]; linarith only [ze.ge]
   · rw [kH (j3.mpr g1), kH (j3.mpr g2), e0, f0, kI zt,
      kE, aP z6, aP z0]; linarith only [ze.ge]
  have c45 := zB (-c) dv dv (-c) (by
   simp only [kE, aP zn, aP z0]; exact hmc)
   (za c dv zn z0).1 (za dv c z0 zn).2
  have zY : 0 ≤ b * dv := mN zh.le z0.le; have y3 : 0 ≤ -a * -c := by rw [neg_mul_neg]; positivity
  exact match i, j, zx with
  | ⟨0, _⟩, ⟨1, _⟩, _ => c01 _ _ (oI (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  | ⟨0, _⟩, ⟨2, _⟩, _ => c01 _ _ (oR (oI (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)))
  | ⟨0, _⟩, ⟨3, _⟩, _ => c01 _ _ (oR (oR (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)))
  | ⟨0, _⟩, ⟨4, _⟩, _ => c04 _ _ (oR (oR (⟨rfl, rfl, rfl, rfl⟩)))
  | ⟨0, _⟩, ⟨5, _⟩, _ => c04 _ _ (oR (oI (⟨rfl, rfl, rfl, rfl⟩)))
  | ⟨0, _⟩, ⟨6, _⟩, _ => c04 _ _ (oI (⟨rfl, rfl, rfl, rfl⟩))
  | ⟨1, _⟩, ⟨2, _⟩, _ => c12 _ _ (oI (⟨rfl, rfl, rfl, rfl⟩))
  | ⟨1, _⟩, ⟨3, _⟩, _ => c12 _ _ (oR (oI (⟨rfl, rfl, rfl, rfl⟩)))
  | ⟨1, _⟩, ⟨4, _⟩, _ => c14 _ _ (oI (⟨rfl, rfl, rfl, rfl⟩))
  | ⟨1, _⟩, ⟨5, _⟩, _ => c15 _ _ (oI (⟨rfl, rfl, zY, y3⟩))
  | ⟨1, _⟩, ⟨6, _⟩, _ => c15 _ _ (oR (oI (⟨rfl, rfl, zY, y3⟩)))
  | ⟨2, _⟩, ⟨3, _⟩, _ => c12 _ _ (oR (oR (⟨rfl, rfl, rfl, rfl⟩)))
  | ⟨2, _⟩, ⟨4, _⟩, _ => c15 _ _ (oI (⟨rfl, rfl, y3, zY⟩))
  | ⟨2, _⟩, ⟨5, _⟩, _ => c14 _ _ (oR (oR (⟨rfl, rfl, rfl, rfl⟩)))
  | ⟨2, _⟩, ⟨6, _⟩, _ => c15 _ _ (oR (oR (⟨rfl, rfl, zY, y3⟩)))
  | ⟨3, _⟩, ⟨4, _⟩, _ => c15 _ _ (oR (oI (⟨rfl, rfl, y3, zY⟩)))
  | ⟨3, _⟩, ⟨5, _⟩, _ => c15 _ _ (oR (oR (⟨rfl, rfl, y3, zY⟩)))
  | ⟨3, _⟩, ⟨6, _⟩, _ => c36 _ _ (oR (oI ⟨rfl, rfl, rfl, rfl⟩))
  | ⟨4, _⟩, ⟨5, _⟩, _ => c45 _ _ (oI (⟨rfl, rfl, rfl, rfl⟩))
  | ⟨4, _⟩, ⟨6, _⟩, _ => c45 _ _ (oR (oI (⟨rfl, rfl, rfl, rfl⟩)))
  | ⟨5, _⟩, ⟨6, _⟩, _ => c45 _ _ (oR (oR (⟨rfl, rfl, rfl, rfl⟩)))
  | ⟨_, _⟩, ⟨0, _⟩, h | ⟨_ + 1, _⟩, ⟨1, _⟩, h | ⟨_ + 2, _⟩, ⟨2, _⟩, h
  | ⟨_ + 3, _⟩, ⟨3, _⟩, h | ⟨_ + 4, _⟩, ⟨4, _⟩, h | ⟨_ + 5, _⟩, ⟨5, _⟩, h
  | ⟨_ + 6, _⟩, ⟨6, _⟩, h => absurd (Fin.lt_def.mp h) (by dsimp; omega)
  | _, ⟨_ + 7, hb⟩, _ => absurd hb (by omega)
 refine ⟨u, zb, (q7 (by norm_num) (by norm_num) u s7).mpr
   ⟨zd, zp, fun i j zx => ?_⟩⟩
 rcases k7 zx with yj | yl
 · exact z2 i j yj
 · rw [q19]; exact z2 j i yl
private lemma q1m : ∃ s7 : ℝ, 302027 / (500000 * sqrt 3) < s7 ∧ s7 < 302029 / (500000 * sqrt 3) ∧
  cubeSevenSymPoly s7 = 0 ∧ (∃ u : Fin 7 → Euc 3, i7 u ∧ iA uC u s7) ∧
  (∀ (u : Fin 7 → Euc 3) (d : ℝ), i7 u → iA uC u d → d ≤ s7) := by
 have z5 : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num); rcases q1i with ⟨s7, zU, zV, zq, ym, zu⟩
 refine ⟨s7, zU, zV, zq, ?_, ?_⟩
 · exact q7w zU zV ym
 · intro u s zb y2; rcases (q7 (by norm_num) (by norm_num) u s).mp y2 with ⟨y8, zp, zJ⟩
   rcases zb with ⟨_, sv, σ, pm, x0, a, b, c, dv, y7, hx0, ha, hb, hc, ya, hw⟩
   let w : Fin 7 → Euc 3 := fun i => cubeSymm sv σ (u (pm i))
   rcases hw with ⟨zC, zj, _, _, zF, zo, _⟩
   change w 0 = _ at zC; change w 1 = _ at zj; change w 4 = _ at zF; change w 5 = _ at zo
   let m : ℝ := sqrt 3 * s
   have z1 : 0 < m := mP z5 y8
   have z7 : ∀ i j : Fin 7, i ≠ j → m ≤ cubePairSep (w i) (w j) := fun i j zx => by
    simp only [w, q18 y7]; exact zJ _ _ (pm.injective.ne zx)
   have zE : ∀ i : Fin 7, w i 0 ^ 2 + w i 1 ^ 2 + w i 2 ^ 2 = 1 := fun i => by
    have h1 : ‖w i‖ = 1 := by simp only [w, q1q y7, zp]
    have h2 : ‖w i‖ ^ 2 = 1 := by rw [h1]; norm_num
    rwa [q9, f3] at h2
   have hn0 : 3 * x0 ^ 2 = 1 := by have := zE 0; rw [zC] at this; simp at this; linarith
   have zD : b ^ 2 + 2 * a ^ 2 = 1 := by have := zE 1; rw [zj] at this; simp at this; linarith
   have hn4 : c ^ 2 + 2 * dv ^ 2 = 1 := by have := zE 4; rw [zF] at this; simp at this; linarith
   have g3 : x0 = 1 / sqrt 3 := by
    have : x0 ^ 2 = (1 / sqrt (3 : ℝ)) ^ 2 := by rw [one_div, inv_pow, sS (by norm_num)]; linarith
    exact (sq_eq_sq₀ hx0 (oD.mpr z5).le).mp this
   have zg := qq (r0 := 0) z1 (fun r zQ => by
     fin_cases r
     · exact (zQ rfl).elim
     · rw [zj, zC]; dsimp; rw [neg_mul_neg]; exact mN ha hx0
     · rw [zj, zC]; dsimp; rw [neg_mul_neg]; exact mN ha hx0)
    (z7 1 0 (by simp))
   have y5 : |w 1 0| = b := by rw [zj]; exact aG hb
   have y1 : |w 0 0| = x0 := by rw [zC]; dsimp; rw [kE]; exact aG hx0
   rw [y5, y1] at zg; rcases q03 hb hx0 z1 zg with ⟨yd, zZ⟩
   have yh : sqrt (3 : ℝ) * m = 3 * s := by
    simp only [m]
    calc sqrt (3 : ℝ) * (sqrt 3 * s) = sqrt (3 : ℝ) ^ 2 * s := by ring
      _ = 3 * s := by rw [sS (by norm_num)]
   have zm : 0 < 2 - 3 * s := by
    rw [g3] at yd; have h1 := pF yd z5
    have h2 : sqrt (3 : ℝ) * (2 * (1 / sqrt 3)) = 2 := (by field_simp [z5.ne']); linarith
   have zz : m / (2 - 3 * s) ≤ b := by
    have he : m * x0 / (2 * x0 - m) = m / (2 - 3 * s) := by
     rw [g3, div_eq_div_iff (by linarith) zm.ne']; field_simp [z5.ne']; linarith
    rwa [← he]
   have zc : s < 1 / 2 := by
    have yo : b ≤ 1 := by nlinarith only [zD, sQ a, hb]
    have h1 : m ≤ 2 - 3 * s := (kX zm).mp (lT zz yo)
    have h13 : (1 : ℝ) < sqrt 3 := by
     have hq : (1 : ℝ) ^ 2 < sqrt 3 ^ 2 := by rw [sS (by norm_num)]; norm_num
     nlinarith only [hq, z5]
    simp only [m] at h1; nlinarith only [h1, h13, y8]
   rcases qu (r1 := 0) (r2 := 1) (by simp)
     (fun r h0 h1 => by
      have : r = 2 := by fin_cases r <;> simp_all
      subst this; rw [zF, zo]; dsimp; exact mN ya ya)
     (z7 4 5 (by simp)) with ⟨t45, zG, zL⟩
   have yb : m / 2 ≤ c := by
    have h := q0j zG zL; have h1 : |w 4 0| = c := (by simp [zF, aG hc])
    have h2 : |w 5 1| = c := (by simp [zo, aG hc]); rwa [h1, h2, max_self] at h
   let dv0 : ℝ := sqrt ((4 - 3 * s ^ 2) / 8)
   have zW : dv ≤ dv0 := le_sqrt_of_sq_le (by
    have hms : m ^ 2 = 3 * s ^ 2 := by simp only [m]; rw [wP, sS (by norm_num)]
    have hcs := sX0 (by linarith) yb; rw [vP] at hcs; norm_num at hcs
    linarith [hn4, hms, hcs])
   have zf := qq (r0 := 2) z1 (fun r zQ => by
     fin_cases r
     · rw [zj, zo]; dsimp; exact mN hb ya
     · rw [zj, zo]; dsimp; rw [neg_mul_neg]; exact mN ha hc
     · exact (zQ rfl).elim)
    (z7 1 5 (by simp))
   have y4 : |w 1 2| = a := (by simp [zj, aG ha]); have y0 : |w 5 2| = dv := (by simp [zo, aG ya])
   rw [y4, y0] at zf; rcases q03 ha ya z1 zf with ⟨h2d, zk⟩
   have yc : m * dv0 / (2 * dv0 - m) ≤ a := by
    refine lT ?_ zk
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith [mR (sub_nonpos.mpr zW) (sQ m)]
   refine zu s y8 zc ?_
   unfold q0p; dsimp only
   have h1 : 0 ≤ m * dv0 / (2 * dv0 - m) := dN (by positivity) (by linarith)
   have h2 : 0 ≤ m / (2 - 3 * s) := dN z1.le zm.le
   linarith [zD, sX0 (by linarith) yc, sX0 (by linarith) zz]
private lemma q7t {u : Fin 7 → Euc 3} {iw : Fin 3 → Fin 7} {τ : Fin 3 → Bool} {m : ℝ}
  (z0 : 0 < m) (zo : 611 / 1000 < m) (zh : ∀ i, ‖u i‖ = 1)
  (z2 : ∀ i j, i ≠ j → m ≤ cubePairSep (u i) (u j))
  (z7 : ∀ r, q0 (u (iw r)) = Function.update τ r (!τ r)) :
  (718 / 1000) * m ^ 2 ≤ u (iw 0) 0 ^ 2 + u (iw 1) 1 ^ 2 + u (iw 2) 2 ^ 2 := by
  have zm : ∀ r1 r2 : Fin 3, r1 ≠ r2 → ∃ t ∈ sIC (0 : ℝ) 1, m ≤
    2 * (min (t * |u (iw r1) r1|) ((1 - t) * |u (iw r2) r1|) +
     min (t * |u (iw r1) r2|) ((1 - t) * |u (iw r2) r2|)) := fun r1 r2 hr =>
   qu hr (fun r h1 h2 => qc (by
    rw [z7 r1, z7 r2, uN h1, uN h2]))
    (z2 (iw r1) (iw r2) fun he => by
     have := k0 ((z7 r1).symm.trans (he ▸ z7 r2)) r1; simp [hr] at this)
  have z6 : ∀ r0 r1 r2 : Fin 3, r0 ≠ r1 → r1 ≠ r2 → r0 ≠ r2 →
   |u (iw r0) r0| < (49 / 100) * m →
   (718 / 1000) * m ^ 2 ≤ u (iw r0) r0 ^ 2 + u (iw r1) r1 ^ 2 + u (iw r2) r2 ^ 2 := by
   intro r0 r1 r2 y2 _ y1 hlt; rcases zm r0 r1 y2 with ⟨t1, ht1, hs1⟩
   rcases zm r0 r2 y1 with ⟨t2, ht2, hs2⟩
   have hlt2 : |u (iw r0) r0| < m / 2 := by linarith only [hlt, z0]
   have zc := qT (aN _) (aN _) (aN _) z0 hlt2 ht1 hs1
   have zb := qT (aN _) (aN _) (aN _) z0 hlt2 ht2 hs2
   have zZ : 2 * (|u (iw r0) r0| + |u (iw r0) r1|) - m ≤ (326 / 100) * m := by
    linarith only [hlt, zo, (zh (iw r0)) ▸ qo (u (iw r0)) r1]
   have zY : 2 * (|u (iw r0) r0| + |u (iw r0) r2|) - m ≤ (326 / 100) * m := by
    linarith only [hlt, zo, (zh (iw r0)) ▸ qo (u (iw r0)) r2]
   have z4 : ∀ cv D : ℝ, 0 < D → D ≤ (326 / 100) * m →
    m * (m / 2 - |u (iw r0) r0|) ≤ D * (cv - m / 2) →
    (m / 2 + (50 / 163) * (m / 2 - |u (iw r0) r0|)) ^ 2 ≤ cv ^ 2 :=
    fun cv D zX zt zB => by
     have zj := bP.mpr hlt2
     have zU : 0 ≤ cv - m / 2 := nonneg_of_mul_nonneg_right (lT (mP z0 zj).le zB) zX
     have h1 : m * (m / 2 - |u (iw r0) r0|) ≤ ((326 / 100) * m) * (cv - m / 2) := lT zB (mR zt zU)
     have h2 : (50 / 163) * (m / 2 - |u (iw r0) r0|) ≤ cv - m / 2 := lG fun hg => by
       linarith only [h1, pF hg (show 0 < (326 / 100) * m by positivity)]
     exact pL (by positivity) (by linarith only [h2]) 2
   have zD := z4 |u (iw r1) r1| _ zc.1 zZ zc.2; have zC := z4 |u (iw r2) r2| _ zb.1 zY zb.2
   rw [sA] at zD zC
   have zI : u (iw r0) r0 ^ 2 +
    2 * (m / 2 + (50 / 163) * (m / 2 - |u (iw r0) r0|)) ^ 2 - (718 / 1000) * m ^ 2 =
    (31569 / 26569) * (|u (iw r0) r0| - (3550 / 10523) * m) ^ 2 + (2993 / 5261500) * m ^ 2 := by
    rw [← sA (u (iw r0) r0)]; ring
   have zN : 0 ≤ (31569 / 26569 : ℝ) * (|u (iw r0) r0| - (3550 / 10523) * m) ^ 2 := by positivity
   linarith only [zD, zC, zI, zN, show 0 ≤ (2993 / 5261500 : ℝ) * m ^ 2 by positivity]
  by_cases h0 : |u (iw 0) 0| < (49 / 100) * m
  · exact z6 0 1 2 (by simp) (by simp) (by simp) h0
  by_cases h1 : |u (iw 1) 1| < (49 / 100) * m
  · linarith only [z6 1 2 0 (by simp) (by simp) (by simp) h1]
  by_cases h2 : |u (iw 2) 2| < (49 / 100) * m
  · linarith only [z6 2 0 1 (by simp) (by simp) (by simp) h2]
  rcases zm 0 1 (by simp) with ⟨t01, zi, zl⟩; have zp := q0j zi zl
  have hq0 : ((49 / 100) * m) ^ 2 ≤ u (iw 0) 0 ^ 2 := sA (u (iw 0) 0) ▸ pL (by positivity) (lG h0) 2
  have zD : ((49 / 100) * m) ^ 2 ≤ u (iw 1) 1 ^ 2 := sA (u (iw 1) 1) ▸ pL (by positivity) (lG h1) 2
  have zC : ((49 / 100) * m) ^ 2 ≤ u (iw 2) 2 ^ 2 := sA (u (iw 2) 2) ▸ pL (by positivity) (lG h2) 2
  rcases le_max_iff.mp zp with zP | zO
  · have : (m / 2) ^ 2 ≤ u (iw 0) 0 ^ 2 := sA (u (iw 0) 0) ▸ pL (by positivity) zP 2
    rw [wP] at zD zC; rw [vP] at this; linarith only [this, zD, zC, sP z0]
  · have : (m / 2) ^ 2 ≤ u (iw 1) 1 ^ 2 := sA (u (iw 1) 1) ▸ pL (by positivity) zO 2
    rw [wP] at hq0 zC; rw [vP] at this; linarith only [this, hq0, zC, sP z0]
private lemma q1b : jammingDepth uC 7 ≤ 2 * sqrt 7 / 15 := by
 have hB : iB uC := qM; have zJ : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 refine qQ (by positivity) fun u d zr => ?_
 by_contra zT
 rcases (q7 (by norm_num) (by norm_num) u d).mp zr with ⟨_, zh, zk⟩
 let m : ℝ := sqrt (28 / 75)
 have z3 : m ^ 2 = 28 / 75 := sS (by norm_num); have z0 : 0 < m := rP.mpr (by norm_num)
 have zo : (611 / 1000 : ℝ) < m := by
  exact lt_sqrt_of_sq_lt (by norm_num)
 have zd : m ≤ sqrt ((3 : ℕ) : ℝ) * d := by
  push_cast
  have he : sqrt 3 * (2 * sqrt 7 / 15) = m := by
   have : (sqrt 3 * (2 * sqrt 7 / 15)) ^ 2 = m ^ 2 := by
    rw [z3, wP, vP, wP, sS (by norm_num), sS (by norm_num)]; norm_num
   exact (sq_eq_sq₀ (by positivity) z0.le).mp this
  linarith [pF (lO zT) zJ]
 have z2 : ∀ i j : Fin 7, i ≠ j → m ≤ cubePairSep (u i) (u j) := fun i j zQ => lT zd (zk i j zQ)
 have z1 : ∀ i : Fin 7, u i 0 ^ 2 + u i 1 ^ 2 + u i 2 ^ 2 = 1 := fun i => by
  have : ‖u i‖ ^ 2 = 1 := by rw [zh i]; norm_num
  rwa [q9, f3] at this
 have z5 := qy z0 z2
 let S : Finset (Fin 3 → Bool) := univ.image fun i => q0 (u i)
 have zW : S.card = 7 := by rw [fJ _ z5]; simp
 have y0 : (univ \ S).card = 1 := by
  rw [card_sdiff, inter_univ, zW, fC, k9, fF, kA]; norm_num
 rcases kV.mp y0 with ⟨τ, hτ⟩
 have g3 : ∀ b : Fin 3 → Bool, b ≠ τ → ∃ i : Fin 7, q0 (u i) = b := fun b hb => by
  have zV : b ∈ S := by
   by_contra zK
   exact hb (eS0.mp (hτ ▸ j4.mpr ⟨mU _, zK⟩))
  rcases eI.mp zV with ⟨i, _, hi⟩; exact ⟨i, hi⟩
 let τ' : Fin 3 → Bool := fun r => !τ r
 rcases g3 τ' (fun h => by have := k0 h 0; simp [τ'] at this) with ⟨i0, hi0⟩
 have zz : ∀ r : Fin 3, ∃ i : Fin 7, q0 (u i) = Function.update τ' r (τ r) :=
   fun r => g3 _ fun h => by
   obtain ⟨r', hr'⟩ : ∃ r' : Fin 3, r' ≠ r := by
    fin_cases r
    · exact ⟨1, fun h => by cases h⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
   have := k0 h r'; simp [τ', hr'] at this
 have zy : ∀ r : Fin 3, ∃ i : Fin 7, q0 (u i) = Function.update τ r (!τ r) :=
  fun r => g3 _ fun h => by have := k0 h r; simp at this
 let iv : Fin 3 → Fin 7 := fun r => Classical.choose (zz r)
 let iw : Fin 3 → Fin 7 := fun r => Classical.choose (zy r)
 have zg : ∀ r, q0 (u (iv r)) = Function.update τ' r (τ r) := fun r => kM (zz r)
 have z7 : ∀ r, q0 (u (iw r)) = Function.update τ r (!τ r) := fun r => kM (zy r)
 have z8 : ∀ r1 r2 r3 : Fin 3, r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
  2 * m ^ 2 ≤ u (iv r1) r3 ^ 2 + u (iw r2) r3 ^ 2 := fun r1 r2 r3 zw zH zG =>
  q06 z0.le (fun r zn => by
   have : r = r1 ∨ r = r2 := by
    rcases q1e zw zH zG r with h | h | h
    · exact oI h
    · exact oR h
    · exact (zn h).elim
   rcases this with rfl | rfl <;> simp [zg, z7, τ', zw, zw.symm])
   (z2 (iv r1) (iw r2) fun he => by
    have := k0 ((zg r1).symm.trans (he ▸ z7 r2)) r3
    simp [τ', zH.symm, zG.symm] at this)
 let β : ℝ := 142281 / 311344
 have zu : ∀ r : Fin 3,
  2 * m ^ 2 + 3 / 500 - β * (u i0 r ^ 2 - 1 / 3) ≤ u i0 r ^ 2 + u (iv r) r ^ 2 := fun r => by
  have zS := qq z0 (fun r' zn => qc (by rw [zg r, hi0, uN zn]))
   (z2 (iv r) i0 fun he => by
    have := k0 ((zg r).symm.trans (he ▸ hi0)) r; simp [τ'] at this)
  rcases q03 (aN (u (iv r) r)) (aN (u i0 r)) z0 zS with ⟨h2x, zq⟩
  have zv : 0 < 2 * |u i0 r| - m := by linarith
  have zF : 0 ≤ m * |u i0 r| / (2 * |u i0 r| - m) := dN (by positivity) zv.le
  have zE : (m * |u i0 r| / (2 * |u i0 r| - m)) ^ 2 ≤ u (iv r) r ^ 2 := by
   rw [← sA (u (iv r) r)]; exact sX0 (by linarith [aN (u (iv r) r)]) zq
  let z : ℝ := |u i0 r| / m
  have zx : |u i0 r| = m * z := by simp only [z]; field_simp [z0.ne']
  have zf : 1 / 2 < z := by simp only [z]; rw [div_lt_div_iff₀ (by norm_num) z0]; linarith
  have ze : 0 < 2 * z - 1 := by linarith
  suffices hpos : 0 ≤ ((1 + β) * (28 / 75) * z ^ 2 - (2 * (28 / 75) + 3 / 500 + β / 3)) *
   (2 * z - 1) ^ 2 + (28 / 75) * z ^ 2 by
   have h1 : u i0 r ^ 2 = (28 / 75) * z ^ 2 := by rw [← sA (u i0 r), zx, wP, z3]
   have h2 : (m * |u i0 r| / (2 * |u i0 r| - m)) ^ 2 = (28 / 75) * z ^ 2 / (2 * z - 1) ^ 2 := by
    have he : m * |u i0 r| / (2 * |u i0 r| - m) = m * z / (2 * z - 1) := by
     rw [zx, show 2 * (m * z) - m = m * (2 * z - 1) by ring, mul_div_mul_left _ _ z0.ne']
    rw [he, vP, wP, z3]
   have h3 := dN hpos (sP ze).le; rw [add_div, mul_div_cancel_right₀ _ (sP ze).ne'] at h3
   rw [z3]; linarith
  have zR : ((1 + β) * (28 / 75) * z ^ 2 - (2 * (28 / 75) + 3 / 500 + β / 3)) *
   (2 * z - 1) ^ 2 + (28 / 75) * z ^ 2 =
   344463 / 276406250 + (z - 47 / 50) ^ 2 *
    ((127015 / 58377) * (z - 1 / 2) ^ 2 + (1193941 / 291885) * (z - 1 / 2) +
     6941851 / 14594250) := by simp only [β]; ring
  rw [zR]; have : 0 ≤ z - 1 / 2 := by linarith
  positivity
 clear_value S m
 have z9 := q7t z0 zo zh z2 z7
 have za : (18 + 718 / 1000) * m ^ 2 + 3 * (3 / 500) ≤ 7 := by
  linarith [z8 0 1 2 (by simp) (by simp) (by simp), z8 0 2 1 (by simp) (by simp) (by simp),
    z8 1 0 2 (by simp) (by simp) (by simp),
    z8 1 2 0 (by simp) (by simp) (by simp),
    z8 2 0 1 (by simp) (by simp) (by simp),
    z8 2 1 0 (by simp) (by simp) (by simp),
    zu 0, zu 1, zu 2, z9,
    z1 i0, z1 (iv 0), z1 (iv 1), z1 (iv 2),
    z1 (iw 0), z1 (iw 1), z1 (iw 2)]
 rw [z3] at za; norm_num at za
/-- **Theorem 8**: Algebraic degree-12 `S_3` optimum and `S_3 -> Z_2` breaking at `k = 7`. -/
theorem cube_seven_symmetry_breaking :
    (∃ s₇ : ℝ,
      302027 / (500000 * Real.sqrt 3) < s₇ ∧
      s₇ < 302029 / (500000 * Real.sqrt 3) ∧
      cubeSevenSymPoly s₇ = 0 ∧
      (∃ u : Fin 7 → Euc 3, IsS3SymmetricK7Config u ∧ IsAdmissibleHoleConfig unitCube u s₇) ∧
      (∀ (u : Fin 7 → Euc 3) (d : ℝ),
        IsS3SymmetricK7Config u → IsAdmissibleHoleConfig unitCube u d → d ≤ s₇)) ∧
    302029 / (500000 * Real.sqrt 3) < 302031 / (500000 * Real.sqrt 3) ∧
    302031 / (500000 * Real.sqrt 3) < jammingDepth unitCube 7 ∧
    jammingDepth unitCube 7 ≤ 2 * Real.sqrt 7 / 15 ∧
    (∀ u : Fin 7 → Euc 3, IsS3SymmetricK7Config u → ¬IsOptimalHoleConfig unitCube u) := by
 have z6 : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
 have z3 : 302029 / (500000 * sqrt 3) < 302031 / (500000 * sqrt 3) := by
  rw [show 302029 / (500000 * sqrt (3 : ℝ)) = (302029 / 500000) / sqrt 3 by ring,
   show 302031 / (500000 * sqrt (3 : ℝ)) = (302031 / 500000) / sqrt 3 by ring]
  exact div_lt_div_of_pos_right (by norm_num) z6
 rcases q1m with ⟨s₇, z7, z8, z0, z4, z5⟩
 refine ⟨⟨s₇, z7, z8, z0, z4, z5⟩, z3, q0Q, q1b, fun u z1 z2 => ?_⟩
 linarith [z5 u _ z1 z2, q0Q]
/-- **Theorem 9**: Exact cuboctahedron optimality `d(C, 8) = 1 / 3` and vanishing `k >= 9`. -/
theorem cube_eight_and_beyond :
    jammingDepth unitCube 8 = 1 / 3 ∧
    (1 / 3 : ℝ) ≠ 2 / (3 * Real.sqrt 3) ∧
    (∀ u : Fin 8 → Euc 3,
      IsOptimalHoleConfig unitCube u ↔
        Function.Injective u ∧ ∀ i : Fin 8, IsCornerNormal (u i)) ∧
    (∀ k : ℕ, 9 ≤ k → jammingDepth unitCube k = 0) := by
 have h8 := q0i (n := 3) (by norm_num)
 have z1 : (1 / 3 : ℝ) ≠ 2 / (3 * sqrt 3) := fun he => by
  have := cA (· ^ 2) he; rw [vP, vP, wP, sS (by norm_num : (0 : ℝ) ≤ 3)] at this; norm_num at this
 have z0 := (hypercube_four_cycle_and_exact_regimes (n := 3) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2
 exact ⟨by simpa using h8.1, z1, fun u => by simpa using h8.2 u, fun k hk => z0 k (by omega)⟩
private lemma finset_cont_inf' {X ι : Type*} [TopologicalSpace X]
  (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
  Continuous (fun x => s.inf' hs (fun i => f i x)) := by
 let _ : DecidableEq ι := Classical.decEq ι
 induction s using Finset.cons_induction with
 | empty => exact (not_nonempty_empty hs).elim
 | cons a t hat ih =>
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simpa using hf a (mem_cons_self a _)
  · have z0 : (fun x => (Finset.cons a t hat).inf' hs fun i => f i x) =
     fun x => min (f a x) (t.inf' ht fun i => f i x) :=
     funext fun x => Finset.inf'_cons ht _
    rw [z0]
    exact (hf a (mem_cons_self a t)).min
     (ih ht fun i hi => hf i (mem_cons_of_mem hi))
private lemma finset_cont_sup' {X ι : Type*} [TopologicalSpace X]
  (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
  Continuous (fun x => s.sup' hs (fun i => f i x)) := by
 have z0 : (fun x => s.sup' hs fun i => f i x) =
  fun x => -s.inf' hs (fun i => -f i x) := funext fun x => by
  refine lA (sup'_le _ _ fun i hi => by linarith [inf'_le (fun j => -f j x) hi])
   (neg_le.mp (le_inf' _ _ fun i hi => neg_le_neg (le_sup' (fun j => f j x) hi)))
 rw [z0]; exact (finset_cont_inf' s hs _ fun i hi => (hf i hi).neg).neg
private lemma q1c (k : ℕ) : ((univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).card : ℝ) =
  (k : ℝ) * ((k : ℝ) - 1) := by
 by_cases hk : k = 0
 · subst hk; simp
 have z1 := k1
  (s := (univ : Finset (Fin k × Fin k))) (fun p => p.1 ≠ p.2)
 have z0 : (univ.filter fun p : Fin k × Fin k => ¬p.1 ≠ p.2).card = k := by
  have z3 : (univ.filter fun p : Fin k × Fin k => ¬p.1 ≠ p.2) =
   univ.image (fun a : Fin k => (a, a)) := by
   ext ⟨a, b⟩; simp [eq_comm]
  rw [z3, fJ _ fun a b h => (Prod.mk.inj h).1, fC, fF]
 rw [z0, fC, Fintype.card_prod, fF] at z1
 have hc : (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).card = k * k - k := by omega
 have z2 : k ≤ k * k := Nat.le_mul_self k; rw [hc, nB z2, Nat.cast_mul]; ring
private lemma qs {n m : ℕ} (hm : 1 ≤ m) (v : Fin m → Euc n) (u : Euc n) :
  ∃ i : Fin m, ⟪u, v i⟫ = supportHeight (cH (sR v)) u ∧ ∀ j : Fin m, ⟪u, v j⟫ ≤ ⟪u, v i⟫ := by
 let P : Set (Euc n) := cH (sR v)
 have hP : IsCompact P := by
  have z2 : sR v = ((univ.image v : Finset (Euc n)) : Set (Euc n)) := by simp
  rw [show P = _ from cA (cH) z2]; exact qw _
 obtain ⟨i0, _, z0⟩ := univ.exists_max_image (fun i : Fin m => ⟪u, v i⟫) ⟨⟨0, hm⟩, mU _⟩
 refine ⟨i0, lA (q4 hP u (sCH _ ⟨i0, rfl⟩)) ?_, fun j => z0 j (mU j)⟩
 refine (qa hP ⟨v ⟨0, hm⟩, sCH _ ⟨⟨0, hm⟩, rfl⟩⟩ u _).mpr ?_
 have z1 : P ⊆ {x : Euc n | ⟪u, x⟫ ≤ ⟪u, v i0⟫} := cM (by rintro _ ⟨j, rfl⟩; exact z0 j (mU j))
    (fun x hx y hy a b ha hb z3 => by
     change ⟪u, a • x + b • y⟫ ≤ _; rw [iAR, iSR, iSR]
     have hx' : ⟪u, x⟫ ≤ ⟪u, v i0⟫ := hx; have hy' : ⟪u, y⟫ ≤ ⟪u, v i0⟫ := hy
     calc a * ⟪u, x⟫ + b * ⟪u, y⟫ ≤ a * ⟪u, v i0⟫ + b * ⟪u, v i0⟫ :=
           add_le_add (mL hx' ha) (mL hy' hb)
       _ = ⟪u, v i0⟫ := by rw [← add_mul, z3, oM])
 exact fun x hx => z1 hx
private lemma q0Z {n m : ℕ} (v : Fin m → Euc n) : IsCompact (cH (sR v)) := by
 have z0 : sR v = ((univ.image v : Finset (Euc n)) : Set (Euc n)) := (by simp); rw [z0]; exact qw _
private lemma q0T {n m : ℕ} (v : Fin m → Euc n) (hint : (interior (cH (sR v))).Nonempty) :
  iP (cH (sR v)) := ⟨⟨univ.image v, by simp⟩, hint⟩
private lemma qv {n m : ℕ} (hm : 1 ≤ m) (v : Fin m → Euc n)
  (z1 : span ℝ (sR fun i : Fin m => v i - v ⟨0, hm⟩) = ⊤) : (interior (cH (sR v))).Nonempty := by
 let i0 : Fin m := ⟨0, hm⟩
 let L : (Fin m → ℝ) →ₗ[ℝ] Euc n :=
  { toFun := fun c => ∑ i : Fin m, c i • (v i - v i0)
    map_add' := fun a b => by simp [add_smul, sAD]
    map_smul' := fun r a => by simp [mul_smul, smul_sum] }
 have z0 : Function.Surjective L := fun y => by
  have hy : y ∈ span ℝ (sR fun i : Fin m => v i - v i0) := z1.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun z _ => ∃ c : Fin m → ℝ, L c = z) (by
       rintro _ ⟨i, rfl⟩
       refine ⟨fun j => if j = i then 1 else 0, ?_⟩
       simp [L])
   ⟨0, by simp [L]⟩
   (fun _ _ _ _ ⟨c1, h₁⟩ ⟨c2, h₂⟩ => ⟨c1 + c2, by rw [map_add, h₁, h₂]⟩)
   (fun a _ _ ⟨c, hc⟩ => ⟨a • c, by rw [map_smul, hc]⟩) hy
 let e : Fin n → Euc n := fun r => eS r (1 : ℝ)
 let g : Fin n → Fin m → ℝ := fun r => Classical.choose (z0 (e r))
 have hg : ∀ r : Fin n, L (g r) = e r := fun r => kM (z0 (e r))
 let M : ℝ := 1 + ∑ r : Fin n, ∑ i : Fin m, |g r i|
 have z4 : 0 < M := lL one_pos (le_add_of_nonneg_right (sN fun _ _ => sN fun _ _ => aN _))
 have z2 : (0 : ℝ) < (m : ℝ) := nC.mpr hm
 let x0 : Euc n := (1 / (m : ℝ)) • ∑ i : Fin m, v i
 let δ : ℝ := 1 / (2 * (m : ℝ) * M)
 have hδ : 0 < δ := by positivity
 refine ⟨x0, kU.mpr (mem_of_superset (ball_mem_nhds x0 hδ) ?_)⟩
 intro x hx
 let y : Euc n := x - x0
 have z5 : ‖y‖ < δ := by simpa [mem_ball, dE, y] using hx
 let α : Fin m → ℝ := fun i => ∑ r : Fin n, y r * g r i
 have hLα : L α = y := by
  have h1 : L α = ∑ r : Fin n, y r • L (g r) := by
   simp only [L, α, LinearMap.coe_mk, AddHom.coe_mk, sum_smul, mul_smul, smul_sum]; exact sum_comm
  rw [h1]; ext r
  simp [hg, e, Pi.single_apply]
 have hα_sum : ∑ i : Fin m, |α i| < 1 / (2 * (m : ℝ)) := by
  have h1 : ∑ i : Fin m, |α i| ≤ ‖y‖ * ∑ r : Fin n, ∑ i : Fin m, |g r i| := by
   calc ∑ i : Fin m, |α i|
         ≤ ∑ i : Fin m, ∑ r : Fin n, |y r| * |g r i| := sL fun i _ =>
          lT (Finset.abs_sum_le_sum_abs _ _) (sL fun r _ => (kD (y r) (g r i)).le)
     _ = ∑ r : Fin n, |y r| * ∑ i : Fin m, |g r i| := by
         rw [sum_comm]; exact sG rfl fun r _ => (mK _ _ _).symm
     _ ≤ ∑ r : Fin n, ‖y‖ * ∑ i : Fin m, |g r i| := sL fun r _ =>
         mR (qo y r) (sN fun _ _ => aN _)
     _ = ‖y‖ * ∑ r : Fin n, ∑ i : Fin m, |g r i| := (mK _ _ _).symm
  have h2 : ‖y‖ * (∑ r : Fin n, ∑ i : Fin m, |g r i|) ≤ ‖y‖ * M :=
   mL (by simp only [M]; linarith) (nG y)
  have h3 : ‖y‖ * M < δ * M := pG z5 z4
  have h4 : δ * M = 1 / (2 * (m : ℝ)) := by simp only [δ]; field_simp [z4.ne', z2.ne']
  linarith
 let Sα : ℝ := ∑ j ∈ univ.erase i0, α j
 let w : Fin m → ℝ := fun i => if i = i0 then 1 / (m : ℝ) - Sα else 1 / (m : ℝ) + α i
 have z8 : ∀ i : Fin m, 0 ≤ w i := fun i => by
  by_cases hi : i = i0
  · simp only [w, kI hi]
    have : |Sα| ≤ ∑ j : Fin m, |α j| := lT (Finset.abs_sum_le_sum_abs _ _)
     (sO (sV _) fun _ _ _ => aN _)
    have hn := (aL.mp this).2
    have za : 1 / (2 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
     rw [one_div_le_one_div (by positivity) z2]; linarith
    linarith
  · simp only [w, kH hi]
    have : |α i| ≤ ∑ j : Fin m, |α j| :=
     k3 (f := fun j => |α j|) (fun _ _ => aN _) (mU i)
    have hn := (aL.mp this).1
    have za : 1 / (2 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
     rw [one_div_le_one_div (by positivity) z2]; linarith
    linarith
 have z7 : ∑ i : Fin m, w i = 1 := by
  rw [← aE _ _ (mU i0)]
  have z3 : ∑ i ∈ univ.erase i0, w i = ∑ i ∈ univ.erase i0, (1 / (m : ℝ) + α i) :=
   sG rfl fun i hi => kH (nR hi)
  rw [z3, sAD]; simp only [w, ↓reduceIte, Sα, sC, cE (mU i0), fC, fF, nU]
  have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  have he : 1 / (m : ℝ) + ((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [z2.ne']; linarith
  linarith
 have z6 : ∑ i : Fin m, w i • v i = x := by
  have z9 : ∑ i ∈ univ.erase i0, α i • (v i - v i0) = y := by
   rw [← hLα]; simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
   rw [← aE _ _ (mU i0), sB, smul_zero, zA]
  rw [← aE _ _ (mU i0)]
  have z3 : ∑ i ∈ univ.erase i0, w i • v i =
   ∑ i ∈ univ.erase i0, ((1 / (m : ℝ)) • v i + α i • v i) :=
   sG rfl fun i hi => by simp only [w, kH (nR hi), add_smul]
  rw [z3, sAD]; simp only [w, ↓reduceIte, sub_smul]
  have g3 : x0 = (1 / (m : ℝ)) • v i0 + ∑ i ∈ univ.erase i0, (1 / (m : ℝ)) • v i := by
   simp only [x0, smul_sum]; exact (aE _ _ (mU i0)).symm
  have hα_split : y = (∑ i ∈ univ.erase i0, α i • v i) - Sα • v i0 := by
   rw [← z9]; simp only [Sα, smul_sub, sSD, sum_smul]
  have : x = x0 + y := (by simp [y]); rw [this, g3, hα_split]; abel
 rw [← z6]; exact (cCH (sR v)).sum_mem (fun i _ => z8 i) z7 fun i _ => sCH _ ⟨i, rfl⟩
private lemma q1h {n : ℕ} {P : Set (Euc n)} (hP : IsCompact P) (c : Euc n) (k : ℕ) :
  jammingDepth ((fun x => x - c) '' P) k = jammingDepth P k := by
 let f : Euc n → Euc n := fun x => x - c
 let z1 : Euc n ≃ₜ Euc n :=
  { toFun := f
    invFun := fun y => y + c
    left_inv := fun x => sub_add_cancel x c
    right_inv := fun y => aR y c
    continuous_toFun := cI.sub cC
    continuous_invFun := cI.add cC }
 have z2 : ∀ u : Euc n, P.Nonempty → BddAbove ((fun x => ⟪u, x⟫) '' P) →
  supportHeight (f '' P) u = supportHeight P u - ⟪u, c⟫ := fun u z3 z0 => by
  unfold supportHeight
  have z6 : (fun x => ⟪u, x⟫) '' (f '' P) = (fun t => t - ⟪u, c⟫) '' ((fun x => ⟪u, x⟫) '' P) := by
   ext r; simp only [Set.mem_image, f]
   constructor
   · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟪u, x⟫, ⟨x, hx, rfl⟩, (iBR u x c).symm⟩
   · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x - c, ⟨x, hx, rfl⟩, iBR u x c⟩
  rw [z6]
  refine lA (uL ((z3.image _).image _) (by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact sub_le_sub_right (sU z0 ⟨x, hx, rfl⟩) _))
   (sub_le_iff_le_add.mpr (uL (z3.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ⟪u, x⟫ - ⟪u, c⟫ ≤ sSup ((fun t => t - ⟪u, c⟫) '' ((fun y => ⟪u, y⟫) '' P)) :=
     sU (by
             rcases z0 with ⟨B, hB⟩
             exact ⟨B - ⟪u, c⟫, by rintro _ ⟨t, ht, rfl⟩; linarith [hB ht]⟩)
       ⟨⟪u, x⟫, ⟨x, hx, rfl⟩, rfl⟩
    linarith)))
 by_cases z3 : P.Nonempty
 · by_cases z0 : ∀ u : Euc n, BddAbove ((fun x => ⟪u, x⟫) '' P)
   · have hw : ∀ u : Euc n, directionalWidth (f '' P) u = directionalWidth P u := fun u => by
      simp only [directionalWidth, z2 u z3 (z0 u), z2 (-u) z3 (z0 (-u)), iNL]; ring
     have z9 : ∀ (u : Euc n) (d : ℝ), surfaceCap (f '' P) u d = f '' surfaceCap P u d :=
      fun u d => by
       ext y; dsimp only [surfaceCap]; rw [z2 u z3 (z0 u)]
       constructor
       · rintro ⟨z5, zc⟩
         refine ⟨y + c, ⟨?_, ?_⟩, aR y c⟩
         · have z4 : frontier (f '' P) = f '' frontier P := (z1.image_frontier P).symm
           rw [z4] at z5; rcases z5 with ⟨x, hx, zb⟩
           have : x = y + c := by dsimp [f] at zb; rw [← zb, sub_add_cancel]
           rwa [← this]
         · rw [iAR]; linarith
       · rintro ⟨x, ⟨z5, zc⟩, rfl⟩
         refine ⟨?_, by simp only [f, iBR]; linarith⟩
         have z4 : frontier (f '' P) = f '' frontier P := (z1.image_frontier P).symm
         rw [z4]; exact ⟨x, z5, rfl⟩
     have za : ∀ (u : Fin k → Euc n) (d : ℝ), iA (f '' P) u d ↔ iA P u d := fun u d => by
      simp only [iA, IsAdmissibleHoleConfig, hw, z9]
      refine and_congr_right fun _ => and_congr_right fun _ =>
       ⟨fun hp i j z7 => dJ.mpr fun x h1 h2 => dJ.mp (hp z7) ⟨x, h1, rfl⟩ ⟨x, h2, rfl⟩,
        fun hp i j z7 => dJ.mpr fun _ ⟨x, h1, hx⟩ ⟨y, h2, hy⟩ => by
         have : x = y := by dsimp [f] at hx hy; exact sub_left_injective (hx.trans hy.symm)
         subst this; exact dJ.mp (hp z7) h1 h2⟩
     change sSup {d | ∃ u, iA (f '' P) u d} = _; simp only [jammingDepth, za]
   · exact (z0 fun u => q15 hP u).elim
 · have z8 : P = ∅ := nE.mp z3; simp [z8]
private lemma q1v {n : ℕ} (hn : 2 ≤ n) {P : Set (Euc n)} (hB : iB P)
  {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : 2 ≤ k) :
  jammingDepth ((fun x : Euc n => a • x) '' P) k = a * jammingDepth P k := by
 let f : Euc n → Euc n := fun x => a • x
 have z9 : P.Nonempty := hB.2.2.mono iS0
 have z7 : IsCompact (f '' P) := hB.1.image (cI.const_smul a)
 have z1 : ∀ u : Euc n, supportHeight (f '' P) u = a * supportHeight P u := fun u => by
  rcases q8 hB.1 z9 u with ⟨x0, hx0, zc⟩
  refine lA ((qa z7 (z9.image f) u (a * supportHeight P u)).mpr (by
    rintro _ ⟨x, hx, rfl⟩; simp only [f, iSR]
    exact mL (q4 hB.1 u hx) ha.le))
   (by have := q4 z7 u ⟨x0, hx0, rfl⟩
       simp only [f, iSR, zc] at this; exact this)
 have hw : ∀ u : Euc n, directionalWidth (f '' P) u = a * directionalWidth P u := fun u => by
  simp only [directionalWidth, z1]; ring
 have z0 : ∀ (u : Euc n) (d : ℝ), solidCap (f '' P) u (a * d) = f '' solidCap P u d :=
  fun u d => by
   ext y; constructor
   · rintro ⟨⟨x, hx, rfl⟩, z6⟩
     refine ⟨x, ⟨hx, ?_⟩, rfl⟩
     simp only [f, iSR, z1] at z6; have : a * (supportHeight P u - d) < a * ⟪u, x⟫ := (by linarith)
     exact lt_of_mul_lt_mul_left this ha.le
   · rintro ⟨x, ⟨hx, z6⟩, rfl⟩
     refine ⟨⟨x, hx, rfl⟩, ?_⟩
     simp only [f, iSR, z1]; have := pF z6 ha; linarith
 by_cases z5 : 2 ≤ n
 · have z4 : ∀ (u : Fin k → Euc n) (d : ℝ), iA (f '' P) u (a * d) ↔ iA P u d := fun u d => by
    have z3 : ∀ (Q : Set (Euc n)) (hQ : IsCompact Q) (u : Fin k → Euc n) (t : ℝ),
     iA Q u t ↔ 0 < t ∧ (∀ i, ‖u i‖ = 1 ∧ t < directionalWidth Q (u i)) ∧
      Pairwise (fun i j => Disjoint (solidCap Q (u i) t) (solidCap Q (u j) t)) :=
     fun Q hQ u t => and_congr_right fun _ => and_congr_right fun hu => ⟨fun hp i j z2 =>
       (q3 z5 hQ (hu i).1 (hu j).1 t t).mp (hp z2),
       fun hp i j z2 => (q3 z5 hQ (hu i).1 (hu j).1 t t).mpr (hp z2)⟩
    rw [z3 _ z7, z3 _ hB.1]
    refine ⟨fun ⟨ht, hu, hp⟩ => ⟨by nlinarith, fun i => ⟨(hu i).1, ?_⟩, fun i j z2 => ?_⟩,
     fun ⟨ht, hu, hp⟩ => ⟨mP ha ht, fun i => ⟨(hu i).1, ?_⟩, fun i j z2 => ?_⟩⟩
    · have := (hu i).2; rw [hw] at this; exact lt_of_mul_lt_mul_left this ha.le
    · have hd : Disjoint _ _ := hp z2; rw [z0, z0] at hd
      exact dJ.mpr fun x h1 h2 => dJ.mp hd ⟨x, h1, rfl⟩ ⟨x, h2, rfl⟩
    · rw [hw]; exact pF (hu i).2 ha
    · change Disjoint _ _; rw [z0, z0]; exact dJ.mpr fun _ ⟨x, h1, hx⟩ ⟨y, h2, hy⟩ => by
       have : x = y := smul_right_injective (Euc n) ha.ne' (hx.trans hy.symm)
       subst this; exact dJ.mp (hp z2) h1 h2
   let S1 := {d : ℝ | ∃ u : Fin k → Euc n, iA P u d}
   let S2 := {d : ℝ | ∃ u : Fin k → Euc n, iA (f '' P) u d}
   have hS : S2 = (fun d => a * d) '' S1 := by
    ext t; constructor
    · rintro ⟨u, hu⟩
      refine ⟨t / a, ⟨u, (z4 u (t / a)).mp (by rwa [mul_div_cancel₀ t ha.ne'])⟩,
        mul_div_cancel₀ t ha.ne'⟩
    · rintro ⟨d, ⟨u, hu⟩, rfl⟩; exact ⟨u, (z4 u d).mpr hu⟩
   change sSup S2 = a * sSup S1
   by_cases z8 : S1.Nonempty
   · have zb : BddAbove S1 := q0s hB.1 (by omega)
     have ze : BddAbove S2 := by
      rcases zb with ⟨B, hB'⟩
      exact ⟨a * B, by rw [hS]; rintro _ ⟨d, hd, rfl⟩; exact mL (hB' hd) ha.le⟩
     refine lA (uL (by rw [hS]; exact z8.image _) (by
        rw [hS]; rintro _ ⟨d, hd, rfl⟩
        exact mL (sU zb hd) ha.le))
      (by
       have : sSup S1 ≤ sSup S2 / a := uL z8 fun d hd =>
        (lD ha).mpr (by rw [mul_comm]; exact sU ze (by rw [hS]; exact ⟨d, hd, rfl⟩))
       linarith [(lD ha).mp this])
   · have za : S1 = ∅ := nE.mp z8; have zd : S2 = ∅ := (by rw [hS, za, Set.image_empty])
     simp [za, zd]
 · exact (z5 hn).elim
/-- **Theorem 10**: Exact `k`-hole jamming depth of regular unit `n`-simplices and `T`. -/
theorem regular_simplex_jammingDepth :
    (∀ (n : ℕ), 2 ≤ n → ∀ P : Set (Euc n), IsRegularUnitSimplex P →
      IsUnitCircumradiusPolytope P ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
        jammingDepth P k =
          Real.sqrt (((n + 1 : ℝ) * (k : ℝ)) / ((n : ℝ) * ((k : ℝ) - 1))) / 2) ∧
      (∀ k : ℕ, n + 1 < k → jammingDepth P k = 0)) ∧
    IsRegularUnitSimplex regularTetrahedron ∧
    IsUnitCircumradiusPolytope regularTetrahedron ∧
    jammingDepth regularTetrahedron 2 = Real.sqrt 6 / 3 ∧
    jammingDepth regularTetrahedron 3 = Real.sqrt 2 / 2 ∧
    jammingDepth regularTetrahedron 4 = 2 / 3 ∧
    (∀ k : ℕ, 5 ≤ k → jammingDepth regularTetrahedron k = 0) := by
 have zl : ∀ (n : ℕ), 2 ≤ n → ∀ P : Set (Euc n), iR P → iU P ∧ (∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
   jammingDepth P k = sqrt (((n + 1 : ℝ) * (k : ℝ)) / ((n : ℝ) * ((k : ℝ) - 1))) / 2) ∧
  (∀ k : ℕ, n + 1 < k → jammingDepth P k = 0) := by
  intro n hn P ⟨v, zi, y9, zY⟩; subst zY; have zb : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega)
  have zq : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have z3 : ∀ i j : Fin (n + 1), ⟪v i, v j⟫ = if i = j then 1 else -(1 / (n : ℝ)) := fun i j => by
   by_cases h : i = j
   · rw [kI h, h, rI, zi j, oP]
   · rw [kH h]; exact y9 i j h
  have z2 : ∀ c : Fin (n + 1) → ℝ, ‖∑ i : Fin (n + 1), c i • v i‖ ^ 2 =
    (((n : ℝ) + 1) / (n : ℝ)) * (∑ i, c i ^ 2) - (1 / (n : ℝ)) * (∑ i, c i) ^ 2 := by
   intro c; rw [← rI, sI]
   have h1 : ∀ i : Fin (n + 1), ⟪c i • v i, ∑ j, c j • v j⟫ =
    c i * (((n : ℝ) + 1) / (n : ℝ) * c i - (1 / (n : ℝ)) * ∑ j, c j) := fun i => by
    rw [iSL, iW]; simp only [cJ]; congr 1
    have h2 : ∀ j : Fin (n + 1), ⟪v i, c j • v j⟫ =
     (if j = i then ((n : ℝ) + 1) / (n : ℝ) * c j else 0) - (1 / (n : ℝ)) * c j :=
     fun j => by
      rw [iSR, z3 i j]
      by_cases h : j = i
      · subst h; rw [kI rfl, kI rfl]; field_simp [zb.ne']; ring
      · rw [kH h, kH (Ne.symm h)]; ring
    simp_rw [h2, sSD, ← mK]; simp
   simp_rw [h1, mul_sub, sSD]
   have ha : (∑ i : Fin (n + 1), c i * (((n : ℝ) + 1) / (n : ℝ) * c i)) =
    (((n : ℝ) + 1) / (n : ℝ)) * ∑ i, c i ^ 2 := by
    rw [mK]; exact sG rfl fun i _ => by ring
   have hb : (∑ i : Fin (n + 1), c i * (1 / (n : ℝ) * ∑ j, c j)) =
    (1 / (n : ℝ)) * (∑ i, c i) ^ 2 := by rw [← sum_mul]; ring
   rw [ha, hb]
  have zp : ∑ i : Fin (n + 1), v i = 0 := by
   have h0 : ‖∑ i : Fin (n + 1), (1 : ℝ) • v i‖ ^ 2 = 0 := by
    rw [z2]; simp only [oP, sC, fC, fF, nU, Nat.cast_add, nO]; field_simp [zb.ne']; ring
   simp only [one_smul] at h0; exact eN.mp (eZ h0)
  have zB : span ℝ (sR fun i : Fin (n + 1) => v i - v 0) = ⊤ := by
   let f : Fin n → Euc n := fun r => v r.succ - v 0
   have yi : LinearIndependent ℝ f := kW.mpr fun a ha => by
    let c : Fin (n + 1) → ℝ := Fin.cons (-(∑ r : Fin n, a r)) a
    have zH : ∑ i : Fin (n + 1), c i = 0 := by rw [Fin.sum_univ_succ]; simp [c]
    have yp : ∑ i : Fin (n + 1), c i • v i = 0 := by
     rw [Fin.sum_univ_succ]; simp only [c, Fin.cons_zero, Fin.cons_succ]
     have : (-(∑ r : Fin n, a r)) • v 0 + ∑ r : Fin n, a r • v r.succ =
      ∑ r : Fin n, a r • (v r.succ - v 0) := by
      simp only [smul_sub, sSD, ← sum_smul, neg_smul]; abel
     rw [this]; exact ha
    have h0 := z2 c; rw [yp, norm_zero, zH] at h0
    have zO : ∑ i : Fin (n + 1), c i ^ 2 = 0 := by
     nlinarith only [h0, show 0 < ((n : ℝ) + 1) / (n : ℝ) by positivity]
    have zW := (k6 fun i _ => sQ (c i)).mp zO
    exact fun r => sq_eq_zero_iff.mp (by simpa [c] using zW r.succ (mU _))
   have z0 : span ℝ (sR f) = ⊤ := eq_top_of_finrank_eq (by
     rw [finrank_span_eq_card yi, fF, fE, fF])
   refine top_unique (z0 ▸ Submodule.span_mono ?_)
   rintro _ ⟨r, rfl⟩; exact ⟨r.succ, rfl⟩
  let P : Set (Euc n) := cH (sR v)
  have zD : (interior P).Nonempty := qv (by omega) v zB; have zj : iP P := q0T v zD
  have hB : iB P := q1 zj
  have z9 : P ⊆ cB 0 1 := cM (by rintro _ ⟨i, rfl⟩; simp [zi i]) (cK 0 1)
  have zJ : iM P := by
   refine ⟨⟨0, z9⟩, fun c r y7 => ?_⟩
   have hr0 : 0 ≤ r := lT dist_nonneg (mCB.mp (y7 (sCH _ ⟨0, rfl⟩)))
   have y4 : ∀ i : Fin (n + 1), ‖v i - c‖ ^ 2 ≤ r ^ 2 := fun i =>
    sX0 (by linarith [nG (v i - c)])
      (by simpa [mCB, dE] using
        y7 (sCH _ ⟨i, rfl⟩))
   have z5 := sL fun i (_ : i ∈ univ) => y4 i
   have zf : ∑ i : Fin (n + 1), ‖v i - c‖ ^ 2 = ((n : ℝ) + 1) * (1 + ‖c‖ ^ 2) := by
    have h1 : ∀ i, ‖v i - c‖ ^ 2 = 1 + ‖c‖ ^ 2 - 2 * ⟪v i, c⟫ := fun i => by rw [nSR, zi i]; ring
    simp_rw [h1, sSD, ← mK, ← sI, zp, inner_zero_left, m0, sub_zero, sC, fC,
     fF, nU, Nat.cast_add, nO]
   rw [zf, sC, fC, fF, nU, Nat.cast_add, nO] at z5
   have hr1 : 1 ≤ r ^ 2 := by linarith only [le_of_mul_le_mul_left z5 zq, sQ ‖c‖]
   exact lG fun hg => by nlinarith only [hr1, hg, hr0]
  have zx : ∀ k : ℕ, n + 1 < k → jammingDepth P k = 0 := fun k hk => by
   let V : Finset (Euc n) := univ.image v
   have zZ : P = cH (V : Set (Euc n)) := by simp [P, V]
   have zF : ∀ x ∈ V, iE P x := by
    intro x hx; rcases eI.mp hx with ⟨i, _, rfl⟩
    refine ⟨sCH _ ⟨i, rfl⟩, fun a ha b hb t y2 ht1 zI => ?_⟩
    have zg : ∀ z ∈ P, ⟪v i, z⟫ ≤ 1 := fun z hz => by
     calc ⟪v i, z⟫ ≤ ‖v i‖ * ‖z‖ := rN _ _
       _ ≤ 1 := by
           rw [zi i, oM]; simpa [mCB] using z9 hz
    have h1 : (1 - t) * ⟪v i, a⟫ + t * ⟪v i, b⟫ = 1 := by
     have := cA (fun z => ⟪v i, z⟫) zI; simpa [iAR, iSR, rI, zi i] using this
    have ys : ⟪v i, a⟫ = 1 := lA (zg a ha) (lG fun zu =>
     by linarith only [h1, pG zu (bP.mpr ht1), mL (zg b hb) y2.le])
    have yq : ⟪v i, b⟫ = 1 := lA (zg b hb) (lG fun zu =>
     by linarith only [h1, pG zu y2, mL (zg a ha) (bP.mpr ht1).le])
    have zd : ∀ z ∈ P, ⟪v i, z⟫ = 1 → z = v i := fun z hz yn => by
     have hzn : ‖z‖ ≤ 1 := by simpa [mCB] using z9 hz
     have zQ : ‖z - v i‖ ^ 2 ≤ 0 := by rw [nSR, rC, yn, zi i]; nlinarith only [hzn, nG z]
     exact sZ.mp (eN.mp (eZ (lA zQ (sQ _))))
    exact ⟨zd a ha ys, zd b hb yq⟩
   have hvc : V.card ≤ n + 1 := lT card_image_le (by simp)
   have hd := (polytope_vertex_dichotomy_and_ball_pos hn).1 V (zZ ▸ zD) (fun x hx => zZ ▸ zF x hx)
   rw [zZ]; exact hd.2 k (by omega)
  have zr : ∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
   jammingDepth P k = sqrt (((n + 1 : ℝ) * (k : ℝ)) / ((n : ℝ) * ((k : ℝ) - 1))) / 2 := by
   intro k zS yk; have y5 : (0 : ℝ) < (k : ℝ) := nC.mpr (by omega)
   have zC : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast zS); linarith
   let d₀ : ℝ := sqrt (((n + 1 : ℝ) * (k : ℝ)) / ((n : ℝ) * ((k : ℝ) - 1))) / 2
   have g4 : 0 < d₀ := by simp only [d₀]; positivity
   have z1 : ∀ idx : Fin k → Fin (n + 1), fI idx →
    let S : Euc n := ∑ b : Fin k, v (idx b)
    ∀ a : Fin k, ⟪v (idx a), S⟫ = 1 - ((k : ℝ) - 1) / (n : ℝ) ∧
     ‖(k : ℝ) • v (idx a) - S‖ ^ 2 = (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) + 1) / (n : ℝ) := by
    intro idx z4 S a
    have zT : ∀ x : Fin k, ⟪v (idx x), S⟫ = 1 - ((k : ℝ) - 1) / (n : ℝ) := fun x => by
     simp only [S, iW]; rw [← aE _ _ (mU x), z3 (idx x) (idx x), kI rfl]
     have zU : ∑ b ∈ univ.erase x, ⟪v (idx x), v (idx b)⟫ = ∑ _b ∈ univ.erase x, -(1 / (n : ℝ)) :=
      sG rfl fun b hb => by rw [z3, kH (z4.ne (nR hb).symm)]
     rw [zU, sC, cE (mU x), fC, fF, nU]
     have ym : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := (by omega); simpa using nB (R := ℝ) this
     rw [ym]; ring
    have zX : ‖S‖ ^ 2 = (k : ℝ) * (1 - ((k : ℝ) - 1) / (n : ℝ)) := by
     rw [← rI]; nth_rw 1 [show S = ∑ x, v (idx x) from rfl]
     rw [sI]; simp_rw [zT]; rw [sC, fC, fF, nU]
    refine ⟨zT a, ?_⟩
    rw [nSR, nS, nA, aP y5, zi (idx a), mO, iSL, cJ, zT a, zX]; field_simp [zb.ne']; ring
   have yb : jammingDepth P k ≤ d₀ := by
    unfold jammingDepth
    by_cases zu : {d : ℝ | ∃ u : Fin k → Euc n, iA P u d}.Nonempty
    · refine uL zu fun d ⟨u, hd, hu, zG⟩ => ?_
      have y3 : ∀ a : Fin k, ∃ i : Fin (n + 1), ⟪u a, v i⟫ = supportHeight P (u a) :=
       fun a => (qs (by omega) v (u a)).imp fun _ h => h.1
      let idx : Fin k → Fin (n + 1) := fun a => Classical.choose (y3 a)
      have zE : ∀ a, ⟪u a, v (idx a)⟫ = supportHeight P (u a) :=
       fun a => kM (y3 a)
      have zk : ∀ a b : Fin k, a ≠ b →
       4 * d ≤ ⟪u a, v (idx a) - v (idx b)⟫ + ⟪u b, v (idx b) - v (idx a)⟫ :=
       fun a b zL => by
        have yh := (q3 hn hB.1 (hu a).1 (hu b).1 d d).mp (zG zL)
        have hs := qO hB.2.1 hd yh (sCH _ ⟨idx a, rfl⟩) (sCH _ ⟨idx b, rfl⟩) (zE a) (zE b)
        dsimp only at hs
        nlinarith only [hs, sQ (⟪u a, v (idx a) - v (idx b)⟫ - ⟪u b, v (idx b) - v (idx a)⟫)]
      have z4 : fI idx := fun a b zL => by
       by_contra hne'
       have h0 := zk a b hne'; simp only [zL, sB, inner_zero_right] at h0; linarith
      let S : Euc n := ∑ b : Fin k, v (idx b)
      let L : ℝ := sqrt ((k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) + 1) / (n : ℝ))
      have zt : 4 * (k : ℝ) * ((k : ℝ) - 1) * d ≤ 2 * ((k : ℝ) * L) := by
       let zh : Finset (Fin k × Fin k) := univ.filter fun p => p.1 ≠ p.2
       have zK : (zh.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by exact q1c k
       have h1 := sL fun p (hp : p ∈ zh) => zk p.1 p.2 (mF.mp hp).2; rw [sC, nU, zK] at h1
       have h2 : ∑ p ∈ zh, (⟪u p.1, v (idx p.1) - v (idx p.2)⟫ +
        ⟪u p.2, v (idx p.2) - v (idx p.1)⟫) =
        2 * ∑ a : Fin k, ⟪u a, (k : ℝ) • v (idx a) - S⟫ := by
        have zm : ∀ f : Fin k → Fin k → ℝ, (∀ a, f a a = 0) →
         ∑ p ∈ zh, f p.1 p.2 = ∑ a : Fin k, ∑ b : Fin k, f a b := fun f hf => by
         have : ∑ a : Fin k, ∑ b : Fin k, f a b =
          ∑ p : Fin k × Fin k, f p.1 p.2 :=
            (Fintype.sum_prod_type fun p : Fin k × Fin k => f p.1 p.2).symm
         rw [this]; refine sum_subset (sV _) fun p _ hnp' => ?_
         have he : p.1 = p.2 := kO.mp fun h => hnp' (mF.mpr ⟨mU _, h⟩)
         rw [he, hf p.2]
        rw [sAD, zm (fun a b => ⟪u a, v (idx a) - v (idx b)⟫) (fun _ => by simp),
         zm (fun a b => ⟪u b, v (idx b) - v (idx a)⟫) (fun _ => by simp),
         sum_comm (f := fun a b : Fin k => ⟪u b, v (idx b) - v (idx a)⟫)]
        have zP : ∀ a : Fin k, (∑ b : Fin k, ⟪u a, v (idx a) - v (idx b)⟫) =
         ⟪u a, (k : ℝ) • v (idx a) - S⟫ := fun a => by
         rw [← iW, sSD, sC, fC, fF, ← Nat.cast_smul_eq_nsmul ℝ]
        simp_rw [zP]; ring
       have h3 : ∑ a : Fin k, ⟪u a, (k : ℝ) • v (idx a) - S⟫ ≤ (k : ℝ) * L := by
        calc ∑ a : Fin k, ⟪u a, (k : ℝ) • v (idx a) - S⟫
              ≤ ∑ _a : Fin k, L := sL fun a _ => by
               have y6 := rN (u a) ((k : ℝ) • v (idx a) - S); rw [(hu a).1, oM] at y6
               have zQ : ‖(k : ℝ) • v (idx a) - S‖ = L := by rw [← sqrt_sq (nG _), (z1 idx z4 a).2]
               rwa [zQ] at y6
          _ = (k : ℝ) * L := by
              rw [sC, fC, fF, nU]
       linarith
      have hdL : d ≤ L / (2 * ((k : ℝ) - 1)) := by
       rw [lD (by positivity)]; have h0 : 0 < 2 * (k : ℝ) := by positivity
       nlinarith only [zt, h0]
      have yt : L / (2 * ((k : ℝ) - 1)) = d₀ := by
       have h1 : (L / (2 * ((k : ℝ) - 1))) ^ 2 = d₀ ^ 2 := by
        simp only [L, d₀, vP, wP]; rw [sS (by positivity), sS (by positivity)]
        field_simp [zb.ne', zC.ne']
       rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
       · exact h
       · linarith [show 0 < L / (2 * ((k : ℝ) - 1)) by positivity]
      rwa [← yt]
    · rw [nE.mp zu, kF]; exact g4.le
   have yj : d₀ ≤ jammingDepth P k := by
    let idx : Fin k → Fin (n + 1) := fun a => ⟨a.1, by omega⟩
    have z4 : fI idx := fun a b h => Fin.ext (by simpa [idx] using h)
    let S : Euc n := ∑ b : Fin k, v (idx b)
    let L : ℝ := sqrt ((k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) + 1) / (n : ℝ))
    have zw : 0 < L := rP.mpr (by positivity)
    have y0 : L ^ 2 = (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) + 1) / (n : ℝ) := sS (by positivity)
    have g3 : d₀ = (k : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) * L) := by
     have h1 : d₀ ^ 2 = ((k : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) * L)) ^ 2 := by
      simp only [d₀, vP, wP, y0]
      rw [sS (by positivity)]; field_simp [zb.ne', zC.ne', y5.ne', zq.ne']
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
     · exact h
     · linarith [show 0 < (k : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) * L) by positivity]
    let u : Fin k → Euc n := fun a => (1 / L) • ((k : ℝ) • v (idx a) - S)
    have ya : ∀ a : Fin k, ‖u a‖ = 1 := fun a => by
     simp only [u, nS, nA, aP (oD.mpr zw)]
     have : ‖(k : ℝ) • v (idx a) - S‖ = L := by rw [← sqrt_sq (nG _), (z1 idx z4 a).2]
     rw [this, oC zw.ne']
    have ze : ∀ (a : Fin k) (j : Fin (n + 1)), ⟪(k : ℝ) • v (idx a) - S, v j⟫ =
      if j = idx a then ((k : ℝ) - 1) * ((n : ℝ) + 1) / (n : ℝ)
      else if ∃ b : Fin k, j = idx b then -(((n : ℝ) + 1) / (n : ℝ))
      else 0 := fun a j => by
     rw [iBL, iSL, cJ]
     by_cases z7 : j = idx a
     · rw [kI z7, ← z7, rI, zi j, oP, rC (v j) S, z7, (z1 idx z4 a).1]
       field_simp [zb.ne']; ring
     · rw [kH z7]
       by_cases zc : ∃ b : Fin k, j = idx b
       · rw [kI zc]; rcases zc with ⟨b, rfl⟩
         rw [z3 (idx a) (idx b), kH (Ne.symm z7), rC (v (idx b)) S, (z1 idx z4 b).1]
         field_simp [zb.ne']; ring
       · rw [kH zc, z3 (idx a) j, kH (Ne.symm z7), sI]
         have zU : ∑ b : Fin k, ⟪v (idx b), v j⟫ = ∑ _b : Fin k, -(1 / (n : ℝ)) :=
          sG rfl fun b _ => by rw [z3, kH fun he => zc ⟨b, he.symm⟩]
         rw [zU, sC, fC, fF, nU]; ring
    let z0 : ℝ := ((k : ℝ) - 1) * ((n : ℝ) + 1) / ((n : ℝ) * L)
    have z8 : ∀ a : Fin k, supportHeight P (u a) = z0 := fun a => by
     rcases qs (by omega) v (u a) with ⟨j, hj, zR⟩; rw [← hj]
     have y4 : ⟪u a, v j⟫ ≤ z0 := by
      simp only [u, iSL, cJ, ze a j, z0]
      have h1 : (1 / L) * (((k : ℝ) - 1) * ((n : ℝ) + 1) / (n : ℝ)) =
       ((k : ℝ) - 1) * ((n : ℝ) + 1) / ((n : ℝ) * L) := by ring
      split_ifs
      · exact h1.le
      · exact lT (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity)))
         (by positivity)
      · rw [m0]; positivity
     have hge : z0 ≤ ⟪u a, v (idx a)⟫ := by
      simp only [u, iSL, cJ, ze a (idx a), ↓reduceIte, z0]; exact le_of_eq (by ring)
     linarith [zR (idx a)]
    have z6 : Pairwise fun a b : Fin k =>
     Disjoint (solidCap P (u a) d₀) (solidCap P (u b) d₀) := fun a b zL => by
     have za : ∀ x ∈ P, ⟪u a, x⟫ + ⟪u b, x⟫ ≤ 2 * z0 - 2 * d₀ := by
      have zy : ∀ j : Fin (n + 1), ⟪u a, v j⟫ + ⟪u b, v j⟫ ≤ 2 * z0 - 2 * d₀ := fun j => by
        simp only [u, iSL, cJ, ze a j, ze b j, z0, g3]
        by_cases z7 : j = idx a
        · have zc : j ≠ idx b := fun h => zL (z4 (z7.symm.trans h))
          have zv : ∃ c, j = idx c := ⟨a, z7⟩; rw [kI z7, kH zc, kI zv]
          exact le_of_eq (by field_simp [zb.ne', zw.ne']; ring)
        · by_cases zc : j = idx b
          · have zv : ∃ c, j = idx c := ⟨b, zc⟩; rw [kH z7, kI zv, kI zc]
            exact le_of_eq (by field_simp [zb.ne', zw.ne']; ring)
          · by_cases zv : ∃ c, j = idx c
            · rw [kH z7, kH zc, kI zv]
              have : (2 * z0 - 2 * d₀) - ((1 / L) * -(((n : ℝ) + 1) / (n : ℝ)) +
                (1 / L) * -(((n : ℝ) + 1) / (n : ℝ))) =
               (k : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) * L) := by
               simp only [z0, g3]; field_simp [zb.ne', zw.ne']; ring
              have hp : 0 < (k : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) * L) := by positivity
              simp only [z0, g3] at this; linarith
            · rw [kH z7, kH zc, kH zv, m0, a0]
              have : 2 * (((k : ℝ) - 1) * ((n : ℝ) + 1) / ((n : ℝ) * L)) -
               2 * ((k : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) * L)) =
               ((k : ℝ) - 2) * ((n : ℝ) + 1) / ((n : ℝ) * L) := by
               field_simp [zb.ne', zw.ne']; ring
              have yl : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast zS
              rw [this]; exact dN (mN (by linarith) zq.le)
                (by positivity)
      exact fun x hx => cM (s := sR v) (t := {y | ⟪u a, y⟫ + ⟪u b, y⟫ ≤ 2 * z0 - 2 * d₀})
       (by rintro _ ⟨j, rfl⟩; exact zy j)
       (fun x₁ h₁ x₂ h₂ s t hs ht yg => by
        change ⟪u a, s • x₁ + t • x₂⟫ + ⟪u b, s • x₁ + t • x₂⟫ ≤ _; simp only [iAR, iSR]
        have e1 : ⟪u a, x₁⟫ + ⟪u b, x₁⟫ ≤ 2 * z0 - 2 * d₀ := h₁
        have hc1 : (s + t) * (2 * z0 - 2 * d₀) = 2 * z0 - 2 * d₀ := by rw [yg, oM]
        linarith only [hc1, mR h₁ hs, mR h₂ ht]) hx
     refine dJ.mpr fun x y1 y8 => ?_
     have h1 := y1.2; have h2 := y8.2; rw [z8 a] at h1; rw [z8 b] at h2; linarith [za x y1.1]
    exact qe (by omega) hB.1
      (((tA1 hn hB).2.1 k u d₀ zS).mpr ⟨g4, ya, z6⟩)
   exact lA yb yj
  exact ⟨⟨zj, zJ⟩, zr, zx⟩
 have zz : iR rT := by
  let sv : Fin 4 → Fin 3 → ℝ
   | 0 => ![1, 1, 1]
   | 1 => ![1, -1, -1]
   | 2 => ![-1, 1, -1]
   | 3 => ![-1, -1, 1]
  have yf : ∀ i, iV (sv i) := fun i r => by
   fin_cases i <;> fin_cases r <;> simp [sv]
  refine ⟨fun i => cornerNormal (sv i), fun i => qH (by norm_num) (yf i), fun i j yo => ?_, rfl⟩
  rw [qh, f3]; simp only [qj, kZ]
  have zN : sqrt (3 : ℝ) * sqrt 3 = 3 := mS (by norm_num)
  have zV : ∀ a b : ℝ, a / sqrt 3 * (b / sqrt 3) = a * b / 3 := fun a b => by
   rw [div_mul_div_comm, zN]
  simp only [zV]
  fin_cases i <;> fin_cases j <;> first | (exact (yo rfl).elim) | (dsimp [sv]; norm_num)
 rcases zl 3 (by norm_num) rT zz with ⟨zn, zo, y2⟩
 have ye : jammingDepth rT 2 = sqrt 6 / 3 := by
  rw [zo 2 (by norm_num) (by norm_num)]
  have h1 : (sqrt (((3 : ℕ) + 1 : ℝ) * (2 : ℕ) / ((3 : ℕ) * ((2 : ℕ) - 1))) / 2) ^ 2 =
   (sqrt 6 / 3) ^ 2 := by
   push_cast; rw [vP, vP, sS (by norm_num), sS (by norm_num)]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
  · exact h
  · exfalso; have : (0 : ℝ) < sqrt 6 / 3 := by positivity
    have : (0 : ℝ) ≤ sqrt (((3 : ℕ) + 1 : ℝ) * (2 : ℕ) / ((3 : ℕ) * ((2 : ℕ) - 1))) / 2 :=
     by positivity
    linarith
 have yd : jammingDepth rT 3 = sqrt 2 / 2 := by
  rw [zo 3 (by norm_num) (by norm_num)]; push_cast; exact cA (· / 2) (cA sqrt (by norm_num))
 have yc : jammingDepth rT 4 = 2 / 3 := by
  rw [zo 4 (by norm_num) (by norm_num)]; push_cast
  have : sqrt ((3 + 1) * 4 / (3 * (4 - 1)) : ℝ) = 4 / 3 := by
   rw [show ((3 + 1) * 4 / (3 * (4 - 1)) : ℝ) = (4 / 3) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [this]; norm_num
 exact ⟨zl, zz, zn, ye, yd, yc, fun k hk => y2 k (by omega)⟩
private noncomputable def q2 {n m : ℕ} (v : Fin m → Euc n) (u : Euc n) : ℝ :=
  sSup ((fun i : Fin m => ⟪u, v i⟫) '' Set.univ)
private noncomputable def qN {n m : ℕ} (v : Fin m → Euc n) (u1 u2 : Euc n) (t : ℝ) : ℝ :=
  sInf ((fun i : Fin m => t * (q2 v u1 - ⟪u1, v i⟫) + (1 - t) * (q2 v u2 - ⟪u2, v i⟫)) '' Set.univ)
private noncomputable def qt {n m : ℕ} (v : Fin m → Euc n) (u1 u2 : Euc n) : ℝ :=
  sSup (qN v u1 u2 '' sIC 0 1)
private lemma q5 {n m : ℕ} (hm : 1 ≤ m) (v : Fin m → Euc n) (u : Euc n) :
  q2 v u = supportHeight (cH (sR v)) u ∧ (∀ i, ⟪u, v i⟫ ≤ q2 v u) ∧ ∃ i, ⟪u, v i⟫ = q2 v u := by
 rcases qs hm v u with ⟨i0, hi0, z1⟩
 have z3 : ((fun i : Fin m => ⟪u, v i⟫) '' Set.univ).Nonempty := ⟨_, ⟨i0, trivial, rfl⟩⟩
 have z2 : ((fun i : Fin m => ⟪u, v i⟫) '' Set.univ).Finite := Set.toFinite _
 have z0 : q2 v u = ⟪u, v i0⟫ := lA (uL z3 (by rintro _ ⟨j, _, rfl⟩; exact z1 j))
  (sU z2.bddAbove ⟨i0, trivial, rfl⟩)
 exact ⟨z0.trans hi0, fun j => z0.symm ▸ z1 j, i0, z0.symm⟩
private lemma ql {n m : ℕ} (hm : 1 ≤ m) (v : Fin m → Euc n) (u1 u2 : Euc n) (t c : ℝ) :
  c ≤ qN v u1 u2 t ↔ ∀ i : Fin m,
  c ≤ t * (q2 v u1 - ⟪u1, v i⟫) + (1 - t) * (q2 v u2 - ⟪u2, v i⟫) := by
 let S := (fun i : Fin m =>
  t * (q2 v u1 - ⟪u1, v i⟫) + (1 - t) * (q2 v u2 - ⟪u2, v i⟫)) '' Set.univ
 have z1 : S.Nonempty := ⟨_, ⟨⟨0, hm⟩, trivial, rfl⟩⟩; have z0 : S.Finite := Set.toFinite S
 exact ⟨fun h i => lT h (csInf_le z0.bddBelow ⟨i, trivial, rfl⟩),
  fun h => le_csInf z1 (by rintro _ ⟨i, _, rfl⟩; exact h i)⟩
private lemma qD {n m : ℕ} (hm : 1 ≤ m) (v : Fin m → Euc n) (u1 u2 : Euc n) :
  Continuous (qN v u1 u2) := by
 have z0 : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mU _⟩
 have z1 : qN v u1 u2 = fun t => univ.inf' z0 fun i : Fin m =>
  t * (q2 v u1 - ⟪u1, v i⟫) + (1 - t) * (q2 v u2 - ⟪u2, v i⟫) := by
  funext t; refine lA ?_ ?_
  · exact le_inf' _ _ fun i _ => (ql hm v u1 u2 t _).mp kP i
  · exact (ql hm v u1 u2 t _).mpr fun i => inf'_le _ (mU i)
 rw [z1]; exact finset_cont_inf' univ z0 _ fun i _ => (cI.mul cC).add ((cC.sub cI).mul cC)
private lemma qA {n m : ℕ} (hm : 1 ≤ m) (v : Fin m → Euc n) (u1 u2 : Euc n) {d : ℝ} (_hd : 0 < d) :
  Disjoint (solidCap (cH (sR v)) u1 d) (solidCap (cH (sR v)) u2 d) ↔ d ≤ qt v u1 u2 := by
 let P : Set (Euc n) := cH (sR v)
 have zz := (q5 hm v u1).1; have zy := (q5 hm v u2).1; have z5 := qD hm v u1 u2
 constructor
 · intro z2
   have z3 : ∀ d' : ℝ, 0 < d' → d' < d → d' ≤ qt v u1 u2 := by
    intro d hd zu
    let φ : Euc n → Euc 2 := fun x => qG ![q2 v u1 - ⟪u1, x⟫ - d, q2 v u2 - ⟪u2, x⟫ - d]
    have hφc : Continuous φ := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
     (continuous_pi fun r => by
      fin_cases r <;> exact ((cC.sub (cC.inner cI)).sub cC))
    have z7 : IsCompact P := q0Z v
    let p0 : Euc 2 := φ (v ⟨0, hm⟩)
    let R : ℝ := ‖p0‖ + 1
    let Q : Set (Euc 2) := {z : Euc 2 | ∃ x ∈ P, φ x 0 ≤ z 0 ∧ φ x 1 ≤ z 1}
    let Q0 : Set (Euc 2) := Q ∩ cB 0 R
    have g4 : Q0.Nonempty := ⟨p0, ⟨v ⟨0, hm⟩, sCH _ ⟨⟨0, hm⟩, rfl⟩,
     kP, kP⟩, by simp [R]⟩
    have g3 : IsCompact Q0 := by
     refine (iD (0 : Euc 2) R).of_isClosed_subset ?_ Set.inter_subset_right
     refine isSeqClosed_iff_isClosed.mp fun zs z₀ hz zb => ?_
     have zB : ∀ k : ℕ, ∃ x ∈ P, φ x 0 ≤ zs k 0 ∧ φ x 1 ≤ zs k 1 := fun k => (hz k).1
     choose xs hxsP h0le h1le using zB; rcases z7.tendsto_subseq hxsP with ⟨x0, hx₀P, sub, zg, z8⟩
     have hφlim := (hφc.tendsto x0).comp z8; have z4 := zb.comp zg.tendsto_atTop
     have zw : Continuous fun w : Euc 2 => w 0 := PiLp.continuous_apply 2 _ 0
     have zv : Continuous fun w : Euc 2 => w 1 := PiLp.continuous_apply 2 _ 1
     refine ⟨⟨x0, hx₀P,
      le_of_tendsto_of_tendsto ((zw.tendsto _).comp hφlim) ((zw.tendsto _).comp z4)
       (Eventually.of_forall fun k => h0le (sub k)),
      le_of_tendsto_of_tendsto ((zv.tendsto _).comp hφlim) ((zv.tendsto _).comp z4)
       (Eventually.of_forall fun k => h1le (sub k))⟩,
      isClosed_closedBall.mem_of_tendsto zb (Eventually.of_forall fun k => (hz k).2)⟩
    obtain ⟨q, hq, za⟩ := g3.exists_isMinOn g4 continuous_norm.continuousOn
    have z9 : ∀ z ∈ Q, ‖q‖ ≤ ‖z‖ := fun z hz => by
     by_cases zp : ‖z‖ ≤ R
     · exact isMinOn_iff.mp za z ⟨hz, by simpa [mCB] using zp⟩
     · have hqr : ‖q‖ ≤ ‖p0‖ :=
       isMinOn_iff.mp za p0 ⟨⟨v ⟨0, hm⟩, sCH _ ⟨⟨0, hm⟩, rfl⟩, kP, kP⟩,
        by simp [R]⟩
       simp only [R] at zp; linarith
    have z6 : Convex ℝ Q := by
     rintro z₁ ⟨x1, hx1, a1, b1⟩ z₂ ⟨x2, hx2, a2, b2⟩ s t hs ht zd
     refine ⟨s • x1 + t • x2, (cCH _) hx1 hx2 hs ht zd, ?_, ?_⟩
     · simp only [φ, qn, Matrix.cons_val_zero, iAR, iSR, pA, pM, sE] at a1 a2 ⊢
       linarith only [show (s + t) * (q2 v u1 - d) = q2 v u1 - d by rw [zd, oM], mR a1 hs, mR a2 ht]
     · simp only [φ, qn, Matrix.cons_val_one, Matrix.cons_val_fin_one, iAR,
        iSR, pA, pM, sE] at b1 b2 ⊢
       linarith only [show (s + t) * (q2 v u2 - d) = q2 v u2 - d by rw [zd, oM], mR b1 hs, mR b2 ht]
    have z0 : ∀ z ∈ Q, ‖q‖ ^ 2 ≤ ⟪q, z⟫ := fun z hz => by
     by_contra ze
     let w : Euc 2 := z - q
     have zr : 0 < ‖w‖ ^ 2 := sP (nP.mpr fun h => by
      rw [sZ.mp h, rI] at ze; exact ze kP)
     let δ : ℝ := ⟪q, q - z⟫
     have hδ : 0 < δ := by simp only [δ, iBR, rI]; linarith [not_le.mp ze]
     let s : ℝ := min (1 / 2) (δ / ‖w‖ ^ 2)
     have zi : 0 < s := lt_min (by norm_num) (dP hδ zr)
     have hs1 : s ≤ 1 := lT (mI _ _) (by norm_num)
     have zk : (1 - s) • q + s • z ∈ Q := z6 hq.1 hz (by linarith) zi.le (by ring)
     have zf := sX0 (by linarith [nG q, nG ((1 - s) • q + s • z)])
       (z9 _ zk)
     have zt : (1 - s) • q + s • z = q + s • w := by
      simp only [w, sub_smul, smul_sub, one_smul]; abel
     rw [zt, nAR, nS, nA, aP zi, iSR] at zf
     have zE : ⟪q, w⟫ = -δ := by simp only [w, δ, iBR]; ring
     have hsw : s * ‖w‖ ^ 2 ≤ δ := (lD zr).mp (mJ _ _); rw [zE] at zf
     linarith [mul_neg_of_pos_of_neg zi (show s * ‖w‖ ^ 2 - 2 * δ < 0 by linarith)]
    have zj : q ≠ 0 := fun h0 => by
     rcases hq.1 with ⟨x, hx, ha, hb⟩; rw [h0] at ha hb
     simp only [φ, qn, Matrix.cons_val_zero, Matrix.cons_val_one, pZ] at ha hb
     exact dJ.mp z2 ⟨hx, by change supportHeight P u1 - _ < _; rw [← zz]; linarith⟩
      ⟨hx, by change supportHeight P u2 - _ < _; rw [← zy]; linarith⟩
    have zF : 0 ≤ q 0 := by
     rcases hq.1 with ⟨x, hx, ha, hb⟩
     have hm : q + eS 0 (1 : ℝ) ∈ Q := ⟨x, hx, by simp; linarith, by simp; linarith⟩
     have hi := z0 _ hm; rw [iAR, rI] at hi
     have : ⟪q, eS 0 (1 : ℝ)⟫ = q 0 := by rw [qh, Fin.sum_univ_two]; simp
     linarith
    have hq1 : 0 ≤ q 1 := by
     rcases hq.1 with ⟨x, hx, ha, hb⟩
     have hm : q + eS 1 (1 : ℝ) ∈ Q := ⟨x, hx, by simp; linarith, by simp; linarith⟩
     have hi := z0 _ hm; rw [iAR, rI] at hi
     have : ⟪q, eS 1 (1 : ℝ)⟫ = q 1 := by rw [qh, Fin.sum_univ_two]; simp
     linarith
    have z1 : 0 < q 0 + q 1 := by
     have : 0 < ‖q‖ ^ 2 := sP (nP.mpr zj); rw [q9, Fin.sum_univ_two] at this; nlinarith
    let t : ℝ := q 0 / (q 0 + q 1)
    have ht : t ∈ sIC (0 : ℝ) 1 := ⟨dN zF z1.le, (kX z1).mpr (by linarith)⟩
    have zL : 1 - t = q 1 / (q 0 + q 1) := by simp only [t]; field_simp [z1.ne']; ring
    refine lT ?_ (sU (iI.image z5).bddAbove ⟨t, ht, rfl⟩)
    refine (ql hm v u1 u2 t d).mpr fun i => ?_
    have hi := z0 (φ (v i)) ⟨v i, sCH _ ⟨i, rfl⟩, kP, kP⟩; rw [qh, Fin.sum_univ_two] at hi
    simp only [φ, qn, Matrix.cons_val_zero, Matrix.cons_val_one] at hi
    have hnn : 0 ≤ ⟪q, φ (v i)⟫ := lT (sQ _) (z0 _ ⟨v i, sCH _ ⟨i, rfl⟩, kP, kP⟩)
    have zn : 0 ≤ q 0 * (q2 v u1 - ⟪u1, v i⟫ - d) + q 1 * (q2 v u2 - ⟪u2, v i⟫ - d) := lT (sQ _) hi
    have zK := dN zn z1.le
    have zt : (q 0 * (q2 v u1 - ⟪u1, v i⟫ - d) + q 1 * (q2 v u2 - ⟪u2, v i⟫ - d)) / (q 0 + q 1) =
     t * (q2 v u1 - ⟪u1, v i⟫) + (1 - t) * (q2 v u2 - ⟪u2, v i⟫) - d := by
     rw [zL]; simp only [t]; field_simp [z1.ne']; ring
    linarith
   refine le_of_forall_pos_le_add fun ε hε => ?_
   by_cases ze : ε < d
   · linarith [z3 (d - ε / 2) (by linarith) (by linarith)]
   · have h0 : 0 ≤ qt v u1 u2 := lT ((ql hm v u1 u2 0 0).mpr fun i => by
       have := (q5 hm v u2).2.1 i; linarith)
      (sU (iI.image (qD hm v u1 u2)).bddAbove ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
     linarith
 · intro zf
   obtain ⟨t, ht, zl⟩ := (iI (a := (0 : ℝ)) (b :=
     1)).exists_isMaxOn ⟨0, by norm_num⟩ z5.continuousOn
   have zJ : d ≤ qN v u1 u2 t := lT zf
    (uL ⟨_, ⟨0, by norm_num, rfl⟩⟩ (by rintro _ ⟨s, hs, rfl⟩; exact mX.mp zl s hs))
   have zo := (ql hm v u1 u2 t d).mp zJ
   have zc : ∀ x ∈ P, d ≤ t * (q2 v u1 - ⟪u1, x⟫) + (1 - t) * (q2 v u2 - ⟪u2, x⟫) :=
    fun x hx => cM (s := sR v)
     (t := {y | d ≤ t * (q2 v u1 - ⟪u1, y⟫) + (1 - t) * (q2 v u2 - ⟪u2, y⟫)})
     (by rintro _ ⟨i, rfl⟩; exact zo i)
     (fun x1 g1 x2 g2 a b ha hb zx => by
      have e1 : d ≤ t * (q2 v u1 - ⟪u1, x1⟫) + (1 - t) * (q2 v u2 - ⟪u2, x1⟫) := g1
      have e2 : d ≤ t * (q2 v u1 - ⟪u1, x2⟫) + (1 - t) * (q2 v u2 - ⟪u2, x2⟫) := g2
      change d ≤ t * (q2 v u1 - ⟪u1, a • x1 + b • x2⟫) +
       (1 - t) * (q2 v u2 - ⟪u2, a • x1 + b • x2⟫)
      have h1 : d = (a + b) * d := (by rw [zx, oM]); simp only [iAR, iSR]
      have zm : t * (q2 v u1 - (a * ⟪u1, x1⟫ + b * ⟪u1, x2⟫)) +
       (1 - t) * (q2 v u2 - (a * ⟪u2, x1⟫ + b * ⟪u2, x2⟫)) =
       a * (t * (q2 v u1 - ⟪u1, x1⟫) + (1 - t) * (q2 v u2 - ⟪u2, x1⟫)) +
       b * (t * (q2 v u1 - ⟪u1, x2⟫) + (1 - t) * (q2 v u2 - ⟪u2, x2⟫)) +
       (1 - (a + b)) * (t * q2 v u1 + (1 - t) * q2 v u2) := by ring
      rw [zm, zx, sB, zM, a0, h1]; nlinarith) hx
   refine dJ.mpr fun x zq zC => ?_
   have ha : q2 v u1 - ⟪u1, x⟫ < d := by
    have h : supportHeight P u1 - d < ⟪u1, x⟫ := zq.2; rw [← zz] at h; linarith
   have hb : q2 v u2 - ⟪u2, x⟫ < d := by
    have h : supportHeight P u2 - d < ⟪u2, x⟫ := zC.2; rw [← zy] at h; linarith
   have zG := zc x zq.1; have zI : t * (q2 v u1 - ⟪u1, x⟫) ≤ t * d := mL ha.le ht.1
   have zH : (1 - t) * (q2 v u2 - ⟪u2, x⟫) ≤ (1 - t) * d := mL hb.le (bN.mpr ht.2)
   rcases eq_or_lt_of_le ht.1 with rfl | zD
   · simp only [zM, zA, sub_zero, oM] at zG; linarith
   · have zd := pF ha zD; linarith
private lemma q1n {n m : ℕ} (hm : 1 ≤ m) :
  Continuous fun p : (Fin m → Euc n) × Euc n × Euc n => qt p.1 p.2.1 p.2.2 := by
 rw [Metric.continuous_iff]; intro p0 ε hε
 have z5 : Continuous fun p : (Fin m → Euc n) × Euc n => q2 p.1 p.2 := by
  have z1 : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mU _⟩
  have z7 : (fun p : (Fin m → Euc n) × Euc n => q2 p.1 p.2) =
   fun p => univ.sup' z1 fun i => ⟪p.2, p.1 i⟫ := funext fun p => by
   rcases q5 hm p.1 p.2 with ⟨_, z4, i0, hi0⟩
   exact lA (by
     rw [← hi0]; exact le_sup' (fun i : Fin m => ⟪p.2, p.1 i⟫) (mU i0))
    (sup'_le _ _ fun i _ => z4 i)
  rw [z7]
  exact finset_cont_sup' univ z1 _ fun i _ =>
   continuous_snd.inner ((kQ i).comp continuous_fst)
 have z9 : ∀ i : Fin m, Continuous fun p : (Fin m → Euc n) × Euc n × Euc n =>
  q2 p.1 p.2.1 - ⟪p.2.1, p.1 i⟫ := fun i =>
  (z5.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
   ((continuous_fst.comp continuous_snd).inner ((kQ i).comp continuous_fst))
 have z8 : ∀ i : Fin m, Continuous fun p : (Fin m → Euc n) × Euc n × Euc n =>
  q2 p.1 p.2.2 - ⟪p.2.2, p.1 i⟫ := fun i =>
  (z5.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
   ((continuous_snd.comp continuous_snd).inner ((kQ i).comp continuous_fst))
 have z2 : ∀ i : Fin m, ∃ δ > 0, ∀ p, dist p p0 < δ →
  |(q2 p.1 p.2.1 - ⟪p.2.1, p.1 i⟫) -
   (q2 p0.1 p0.2.1 - ⟪p0.2.1, p0.1 i⟫)| < ε / 2 ∧
  |(q2 p.1 p.2.2 - ⟪p.2.2, p.1 i⟫) -
   (q2 p0.1 p0.2.2 - ⟪p0.2.2, p0.1 i⟫)| < ε / 2 := fun i => by
  rcases Metric.continuous_iff.mp (z9 i) p0 (ε / 2) (k5 hε) with ⟨δ₁, hδ₁, g1⟩
  rcases Metric.continuous_iff.mp (z8 i) p0 (ε / 2) (k5 hε) with ⟨δ₂, hδ₂, g2⟩
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => ⟨g1 p (lL hp (mI _ _)),
    g2 p (lL hp (mJ _ _))⟩⟩
 choose δf hδp hδb using z2; have z1 : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mU _⟩
 let δ : ℝ := univ.inf' z1 δf
 refine ⟨δ, (Finset.lt_inf'_iff z1).mpr fun i _ => hδp i, fun p hp => ?_⟩
 have z0 : ∀ (a b : (Fin m → Euc n) × Euc n × Euc n), (∀ i, |(q2 a.1 a.2.1 - ⟪a.2.1, a.1 i⟫) -
   (q2 b.1 b.2.1 - ⟪b.2.1, b.1 i⟫)| ≤ ε / 2 ∧
   |(q2 a.1 a.2.2 - ⟪a.2.2, a.1 i⟫) -
    (q2 b.1 b.2.2 - ⟪b.2.2, b.1 i⟫)| ≤ ε / 2) →
  qt a.1 a.2.1 a.2.2 ≤ qt b.1 b.2.1 b.2.2 + ε / 2 := fun a b z6 => by
  refine uL ⟨_, ⟨0, by norm_num, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have z4 : qN a.1 a.2.1 a.2.2 t ≤ qN b.1 b.2.1 b.2.2 t + ε / 2 := by
   have : qN b.1 b.2.1 b.2.2 t ≤ qN a.1 a.2.1 a.2.2 t →
    qN a.1 a.2.1 a.2.2 t - ε / 2 ≤ qN b.1 b.2.1 b.2.2 t := fun _ =>
    (ql hm b.1 b.2.1 b.2.2 t _).mpr fun i => by
     have hi := (ql hm a.1 a.2.1 a.2.2 t _).mp kP i; have d1 := (aL.mp (z6 i).1).2
     have d2 := (aL.mp (z6 i).2).2; nlinarith [ht.1, ht.2]
   by_cases h : qN b.1 b.2.1 b.2.2 t ≤ qN a.1 a.2.1 a.2.2 t
   · linarith [this h]
   · linarith
  have z3 : qN b.1 b.2.1 b.2.2 t ≤ qt b.1 b.2.1 b.2.2 := sU
   (iI.image (qD hm b.1 b.2.1 b.2.2)).bddAbove ⟨t, ht, rfl⟩
  linarith
 have h1 := z0 p p0 fun i => by
  have := hδb i p (lL hp (inf'_le δf (mU i))); exact ⟨this.1.le, this.2.le⟩
 have h2 := z0 p0 p fun i => by
  have := hδb i p (lL hp (inf'_le δf (mU i))); rw [abs_sub_comm] at this
  exact ⟨(this.1).le, by rw [abs_sub_comm]; exact this.2.le⟩
 rw [Real.dist_eq, abs_lt]; constructor <;> linarith
private lemma q1x {n : ℕ} (U : Submodule ℝ (Euc n)) (z4 : U ≠ ⊤) :
  ∃ e : Euc n, ‖e‖ = 1 ∧ ∀ x ∈ U, ⟪e, x⟫ = 0 := by
 have z0 : Uᗮ ≠ ⊥ := fun hb => z4 (by
  have := Submodule.orthogonal_orthogonal U
  rw [hb, Submodule.bot_orthogonal_eq_top] at this; exact this.symm)
 obtain ⟨v, z2, z3⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z0; have z1 : 0 < ‖v‖ := nP.mpr z3
 refine ⟨(1 / ‖v‖) • v, by
  rw [nS, nA, aP (oD.mpr z1), oC z1.ne'],
  fun x hx => by
   rw [iSL, cJ, (Submodule.mem_orthogonal' U v).mp z2 x hx, m0]⟩
private lemma q1G {n m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (w : Fin m → Euc n) (hw : ∀ i, ‖w i‖ ≤ 1)
  (u : Fin k → Euc n) (hu : ∀ a, ‖u a‖ = 1) {d : ℝ} (hd : 0 < d)
  (zp : ∀ a b : Fin k, a ≠ b → d ≤ qt w (u a) (u b))
  (z5 : span ℝ (sR fun i : Fin m => w i - w ⟨0, by omega⟩) ≠ ⊤) :
    ∃ (w' : Fin (m + 2) → Euc n) (u' : Fin k → Euc n), (∀ i, ‖w' i‖ ≤ 1) ∧ (∀ a, ‖u' a‖ = 1) ∧
  (∀ a b : Fin k, a ≠ b → d ≤ qt w' (u' a) (u' b)) ∧
  Module.finrank ℝ (span ℝ (sR fun i : Fin m => w i - w ⟨0, by omega⟩)) <
        Module.finrank ℝ (span ℝ (sR fun i : Fin (m + 2) => w' i - w' ⟨0, by omega⟩)) := by
 let i0 : Fin m := ⟨0, by omega⟩
 let U := span ℝ (sR fun i : Fin m => w i - w i0)
 rcases q1x U z5 with ⟨e, ze, zZ⟩
 let c0 : ℝ := ⟪e, w i0⟫
 have zL : ∀ i : Fin m, ⟪e, w i⟫ = c0 := fun i => by
  have : ⟪e, w i - w i0⟫ = 0 := zZ _ (j2 ⟨i, rfl⟩); rw [iBR] at this; linarith
 let v : Fin m → Euc n := fun i => w i - c0 • e
 have zT : ∀ i, ⟪e, v i⟫ = 0 := fun i => by simp only [v, iBR, iSR, zL i, rI, ze]; ring
 have zm : ∀ i, ‖v i‖ ≤ 1 := fun i => by
  have zD : ‖v i‖ ^ 2 = ‖w i‖ ^ 2 - c0 ^ 2 := by
   rw [nSR, iSR, rC e (w i), zL i, nS, nA, ze, mO, sA]; ring
  nlinarith only [zD, hw i, nG (w i), sQ c0, nG (v i)]
 have zx : ∀ i : Fin m, v i - v i0 = w i - w i0 := fun i => by simp [v]
 let up : Fin k → Euc n := fun a => u a - ⟪e, u a⟫ • e
 have z0 : ∀ a : Fin k, 0 < ‖up a‖ ∧ ‖up a‖ ≤ 1 := fun a => by
  have zD : ‖up a‖ ^ 2 = 1 - ⟪e, u a⟫ ^ 2 := by
   rw [nSR, iSR, hu a, nS, nA, ze, mO, sA, rC e (u a)]; ring
  refine ⟨nP.mpr fun h0 => ?_, by nlinarith only [zD, sQ ⟪e, u a⟫, nG (up a)]⟩
  have za : ∀ i : Fin m, ⟪u a, v i⟫ = 0 := fun i => by
   have : ⟪up a, v i⟫ = 0 := by rw [h0, inner_zero_left]
   simp only [up, iBL, iSL, cJ, zT i, m0, sub_zero] at this; exact this
  obtain ⟨b, zu⟩ : ∃ b : Fin k, a ≠ b :=
   if h : a = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by rw [h]; simp⟩ else ⟨⟨0, by omega⟩, h⟩
  have zO : q2 v (u a) = 0 := by rcases q5 (by omega) v (u a) with ⟨_, _, i, hi⟩; rw [← hi, za i]
  have zj : ∀ u0 : Euc n, ∀ i, q2 v u0 - ⟪u0, v i⟫ = q2 w u0 - ⟪u0, w i⟫ := by
   intro u0 i; rcases q5 (by omega) w u0 with ⟨_, ye, j, hj⟩
   have ya : q2 v u0 = q2 w u0 - c0 * ⟪u0, e⟫ := by
    rcases q5 (by omega) v u0 with ⟨_, z7, j', hj'⟩
    refine lA ?_ ?_
    · rw [← hj']; simp only [v, iBR, iSR]; linarith [ye j']
    · have := z7 j; simp only [v, iBR, iSR, hj] at this; linarith
   rw [ya]; simp only [v, iBR, iSR]; ring
  rcases q5 (by omega) w (u b) with ⟨_, _, jb, yf⟩; have hs := zp a b zu
  have yd : qt w (u a) (u b) ≤ 0 := uL ⟨_, ⟨0, by norm_num, rfl⟩⟩ (by
   rintro _ ⟨t, _, rfl⟩; have := (ql (by omega) w (u a) (u b) t _).mp kP jb
   have yj : q2 w (u a) - ⟪u a, w jb⟫ = 0 := by linarith [zj (u a) jb, zO, za jb]
   rw [yj, yf, sB, m0, m0, a0] at this
   exact this)
  linarith
 let u' : Fin k → Euc n := fun a => (1 / ‖up a‖) • up a
 have zo : ∀ a, ‖u' a‖ = 1 := fun a => by
  simp only [u', nS, nA, aP (oD.mpr (z0 a).1), oC (z0 a).1.ne']
 have zd : ∀ a, ⟪u' a, e⟫ = 0 := fun a => by
  simp only [u', up, iSL, iBL, iSL, cJ, rI, ze, rC (u a) e]; ring
 have z4 : ∀ (a : Fin k) (i : Fin m),
  q2 w (u a) - ⟪u a, w i⟫ ≤ q2 v (u' a) - ⟪u' a, v i⟫ := fun a i => by
  have zU : ∀ j, ⟪u' a, v j⟫ = (1 / ‖up a‖) * (⟪u a, w j⟫ - c0 * ⟪u a, e⟫) := fun j => by
   simp only [u', up, v, iSL, iBL, iBR, iSR, cJ, rI, ze, zL j]; ring
  rcases q5 (by omega) w (u a) with ⟨_, zI, j, hj⟩
  rcases q5 (by omega) v (u' a) with ⟨_, z7, _, _⟩
  have zK : (1 / ‖up a‖) * (q2 w (u a) - c0 * ⟪u a, e⟫) ≤ q2 v (u' a) := by
   have := z7 j; rwa [zU j, hj] at this
  have zR : 1 ≤ 1 / ‖up a‖ := (one_le_div (z0 a).1).mpr (z0 a).2
  have y9 : 0 ≤ q2 w (u a) - ⟪u a, w i⟫ := bN.mpr (zI i)
  calc q2 w (u a) - ⟪u a, w i⟫
        ≤ (1 / ‖up a‖) * (q2 w (u a) - ⟪u a, w i⟫) := le_mul_of_one_le_left y9 zR
    _ ≤ q2 v (u' a) - ⟪u' a, v i⟫ := by rw [zU i]; linarith
 have z3 : ∀ a b : Fin k, a ≠ b → d ≤ qt v (u' a) (u' b) := fun a b zu => by
  refine lT (zp a b zu) (uL ⟨_, ⟨0, by norm_num, rfl⟩⟩ ?_)
  rintro _ ⟨t, ht, rfl⟩
  refine lT ?_ (sU (iI.image (qD (by omega) v (u' a) (u' b))).bddAbove
     ⟨t, ht, rfl⟩)
  refine (ql (by omega) v (u' a) (u' b) t _).mpr fun i => ?_
  have hi := (ql (by omega) w (u a) (u b) t _).mp kP i; have g1 := mL (z4 a i) ht.1
  have g2 := mL (z4 b i) (bN.mpr ht.2); linarith
 let a₀ : Fin k := ⟨0, by omega⟩
 let a1 : Fin k := ⟨1, by omega⟩
 have zv : a₀ ≠ a1 := (by simp [a₀, a1]); rcases (q5 (by omega) v (u' a₀)).2.2 with ⟨j₀, hj0⟩
 rcases (q5 (by omega) v (u' a1)).2.2 with ⟨j₁, hj1⟩
 have zn : v j₀ ≠ v j₁ := fun he => by
  have z8 := (qA (by omega) v (u' a₀) (u' a1) hd).mpr (z3 a₀ a1 zv)
  have zy := (q5 (by omega) v (u' a₀)).1; have y5 := (q5 (by omega) v (u' a1)).1
  exact dJ.mp z8 ⟨sCH _ ⟨j₀, rfl⟩, by rw [← zy, hj0]; linarith⟩
   ⟨sCH _ ⟨j₀, rfl⟩, by rw [← y5, he, hj1]; linarith⟩
 let zc : Set (Euc n) := {x | ∃ μ : Fin m → ℝ,
  (∀ i, 0 < μ i) ∧ (∑ i, μ i = 1) ∧ ∑ i, μ i • v i = x}
 have zk : Convex ℝ zc := by
  rintro _ ⟨μ₁, yn, ym, rfl⟩ _ ⟨μ₂, y2, yl, rfl⟩ s t hs ht hst
  have zr : ∀ i, 0 < s * μ₁ i + t * μ₂ i := fun i => by
   by_cases zy : s = 0
   · subst zy; have : t = 1 := by linarith
     subst this; linarith [y2 i]
   · exact add_pos_of_pos_of_nonneg (mP (k2 hs (Ne.symm zy)) (yn i)) (mN ht (y2 i).le)
  refine ⟨fun i => s * μ₁ i + t * μ₂ i, zr, ?_, ?_⟩
  · simp only [sAD, ← mK, ym, yl]; linarith
  · simp only [add_smul, mul_smul, sAD, ← smul_sum]
 have zf : zc ⊆ cH (sR v) := by
  rintro _ ⟨μ, hp, hs, rfl⟩
  exact (cCH _).sum_mem (fun i _ => (hp i).le) hs fun i _ => sCH _ ⟨i, rfl⟩
 have z6 : ∀ (a : Fin k) (ja : Fin m), ⟪u' a, v ja⟫ = q2 v (u' a) →
  ∃ p ∈ zc, q2 v (u' a) - d < ⟪u' a, p⟫ := fun a ja zz => by
  have zG : (0 : ℝ) < (m : ℝ) := nC.mpr (by omega)
  let ε : ℝ := min (1 / (2 * (m : ℝ))) (d / (4 * (m : ℝ)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hmε : (m : ℝ) * ε ≤ 1 / 2 := by
   have := mL (mI (1 / (2 * (m : ℝ))) (d / (4 * (m : ℝ)))) zG.le
   have he : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := (by field_simp [zG.ne']); linarith
  let μ : Fin m → ℝ := fun i => (if i = ja then 1 - (m : ℝ) * ε else 0) + ε
  have hμp : ∀ i, 0 < μ i := fun i => by simp only [μ]; split_ifs <;> linarith
  have hμ1 : ∑ i, μ i = 1 := by
   simp only [μ, sAD, sum_ite_eq', mU, ↓reduceIte, sC, fC, fF, nU]; ring
  refine ⟨∑ i, μ i • v i, ⟨μ, hμp, hμ1, rfl⟩, ?_⟩
  have y0 : q2 v (u' a) - ⟪u' a, ∑ i, μ i • v i⟫ ≤ 2 * (m : ℝ) * ε := by
   have h1 : q2 v (u' a) - ⟪u' a, ∑ i, μ i • v i⟫ =
    ∑ i : Fin m, μ i * (q2 v (u' a) - ⟪u' a, v i⟫) := by
    rw [iW]; simp only [iSR, mul_sub, sSD, ← sum_mul, hμ1, oM]
   rw [h1, ← aE _ _ (mU ja), zz, sB, m0, zA]
   have zJ : ∀ i ∈ univ.erase ja, μ i * (q2 v (u' a) - ⟪u' a, v i⟫) ≤ 2 * ε := fun i hi => by
    have hμi : μ i = ε := by simp [μ, nR hi]
    have hbd : q2 v (u' a) - ⟪u' a, v i⟫ ≤ 2 := by
     rw [← zz, ← iBR]
     calc ⟪u' a, v ja - v i⟫ ≤ ‖u' a‖ * ‖v ja - v i‖ := rN _ _
       _ ≤ 1 * (‖v ja‖ + ‖v i‖) := by
           rw [zo a]; exact mL (norm_sub_le _ _) zero_le_one
       _ ≤ 2 := by linarith [zm ja, zm i]
    rw [hμi]; linarith only [mL hbd hε.le]
   calc ∑ i ∈ univ.erase ja, μ i * (q2 v (u' a) - ⟪u' a, v i⟫)
         ≤ ∑ _i ∈ univ.erase ja, 2 * ε := sL zJ
     _ ≤ 2 * (m : ℝ) * ε := by
         rw [sC, nU]
         have hcm : ((univ.erase ja).card : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast lT (card_le_univ _) (by simp)
         linarith only [mR hcm (show 0 ≤ 2 * ε by positivity)]
  have hεd : 2 * (m : ℝ) * ε ≤ d / 2 := by
   have := mL (mJ (1 / (2 * (m : ℝ))) (d / (4 * (m : ℝ))))
    (by positivity : 0 ≤ 2 * (m : ℝ))
   have he : 2 * (m : ℝ) * (d / (4 * (m : ℝ))) = d / 2 := by field_simp [zG.ne']; ring
   linarith
  linarith
 rcases z6 a₀ j₀ hj0 with ⟨p0, hp₀B, hp₀c⟩; rcases z6 a1 j₁ hj1 with ⟨p₁, hp₁B, hp₁c⟩
 let O0 : Set (Euc n) := {x | q2 v (u' a₀) - d < ⟪u' a₀, x⟫}
 let O1 : Set (Euc n) := ⋃ a ∈ univ.erase a₀, {x | q2 v (u' a) - d < ⟪u' a, x⟫}
 have hO0 : IsOpen O0 := isOpen_lt cC (cC.inner cI)
 have hO1 : IsOpen O1 := isOpen_biUnion fun a _ => isOpen_lt cC (cC.inner cI)
 obtain ⟨pstar, zX, z1⟩ : ∃ p ∈ zc, ∀ a : Fin k, ⟪u' a, p⟫ ≤ q2 v (u' a) - d := by
  by_contra zP
  have zN : zc ⊆ O0 ∪ O1 := fun p hp => by
   have yi : ∃ a : Fin k, q2 v (u' a) - d < ⟪u' a, p⟫ := by
    by_contra y8
    exact zP ⟨p, hp, fun a => lG fun hg => y8 ⟨a, hg⟩⟩
   rcases yi with ⟨a, ha⟩
   by_cases y1 : a = a₀
   · exact oI (by rwa [y1] at ha)
   · exact oR (Set.mem_biUnion (eE.mpr ⟨y1, mU a⟩) ha)
  have zF : p₁ ∈ O1 := Set.mem_biUnion (eE.mpr ⟨zv.symm, mU a1⟩) hp₁c
  rcases zk.isPreconnected O0 O1 hO0 hO1 zN ⟨p0, hp₀B, hp₀c⟩ ⟨p₁, hp₁B, zF⟩ with
   ⟨q, zV, hq0, y7⟩
  rcases Set.mem_iUnion₂.mp y7 with ⟨a, yk, hqa⟩
  have z8 := (qA (by omega) v (u' a₀) (u' a) hd).mpr
    (z3 a₀ a (nR yk).symm)
  exact dJ.mp z8 ⟨zf zV, by rwa [← (q5 (by omega) v (u' a₀)).1]⟩
   ⟨zf zV, by rwa [← (q5 (by omega) v (u' a)).1]⟩
 have zE : ‖pstar‖ < 1 := by
  rcases zX with ⟨μ, hμp, hμ1, rfl⟩; have zt : j₀ ≠ j₁ := fun h => zn (cA v h)
  let s : ℝ := μ j₀ + μ j₁
  have zi : 0 < s := add_pos (hμp j₀) (hμp j₁)
  let q : Euc n := (μ j₀ / s) • v j₀ + (μ j₁ / s) • v j₁
  have zq : ‖q‖ < 1 := by
   let α : ℝ := μ j₀ / s
   have hα0 : 0 < α := dP (hμp j₀) zi
   have h1α : 1 - α = μ j₁ / s := by
    rw [eQ zi.ne']; simp only [α, sub_mul, oM, mD _ zi.ne', s]; ring
   have h1α0 : 0 < 1 - α := by rw [h1α]; exact dP (hμp j₁) zi
   have yg : ‖α • v j₀ + (1 - α) • v j₁‖ ^ 2 =
    α * ‖v j₀‖ ^ 2 + (1 - α) * ‖v j₁‖ ^ 2 - α * (1 - α) * ‖v j₀ - v j₁‖ ^ 2 := by
    rw [nAR, nSR (v j₀) (v j₁), nS, nS, iSL, iSR, cJ, nA, nA, aP hα0, aP h1α0]; ring
   have zS : ‖v j₀‖ ^ 2 ≤ 1 := by nlinarith only [zm j₀, nG (v j₀)]
   have zQ : ‖v j₁‖ ^ 2 ≤ 1 := by nlinarith only [zm j₁, nG (v j₁)]
   have zr : 0 < α * (1 - α) * ‖v j₀ - v j₁‖ ^ 2 :=
    mP (mP hα0 h1α0) (sP (nP.mpr (sub_ne_zero.mpr zn)))
   have y6 : ‖q‖ ^ 2 < 1 := by
    have : q = α • v j₀ + (1 - α) • v j₁ := (by rw [h1α]); rw [this, yg]
    have : α * ‖v j₀‖ ^ 2 + (1 - α) * ‖v j₁‖ ^ 2 ≤ α * 1 + (1 - α) * 1 := add_le_add (mL zS hα0.le)
      (mL zQ h1α0.le)
    linarith
   nlinarith only [y6, nG q]
  let z2 := (univ.erase j₀).erase j₁
  have zh : ∑ i : Fin m, μ i • v i = s • q + ∑ i ∈ z2, μ i • v i := by
   rw [← aE _ _ (mU j₀), ← aE _ _ (eE.mpr ⟨zt.symm, mU j₁⟩)]
   simp only [q, smul_add, smul_smul, mul_div_cancel₀ _ zi.ne', z2]; abel
  have zg : s + ∑ i ∈ z2, μ i = 1 := by
   rw [← hμ1, ← aE _ _ (mU j₀), ← aE _ _ (eE.mpr ⟨zt.symm, mU j₁⟩)]; simp only [s, z2]; ring
  rw [zh]
  calc ‖s • q + ∑ i ∈ z2, μ i • v i‖
        ≤ ‖s • q‖ + ‖∑ i ∈ z2, μ i • v i‖ := norm_add_le _ _
    _ ≤ s * ‖q‖ + ∑ i ∈ z2, μ i * ‖v i‖ := by
        rw [nS, nA, aP zi]
        refine add_le_add_right (lT (norm_sum_le _ _) (sL fun i _ => ?_)) _
        rw [nS, nA, aP (hμp i)]
    _ < s * 1 + ∑ i ∈ z2, μ i * 1 := add_lt_add_of_lt_of_le
        (pF zq zi)
        (sL fun i _ => mL (zm i) (hμp i).le)
    _ = 1 := by simp only [mO]; exact zg
 have zW : ⟪e, pstar⟫ = 0 := by
  rcases zX with ⟨μ, _, _, rfl⟩; rw [iW]; exact sum_eq_zero fun i _ => by rw [iSR, zT i, m0]
 have hps : 0 < 1 - ‖pstar‖ ^ 2 := by
  have : ‖pstar‖ ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [nG pstar]) (by linarith)
  linarith
 let ρ : ℝ := sqrt (1 - ‖pstar‖ ^ 2)
 have hρp : 0 < ρ := rP.mpr hps
 let w' : Fin (m + 2) → Euc n := fun j => if hj : j.1 < m then v ⟨j.1, hj⟩
  else if j.1 = m then pstar + ρ • e
  else pstar - ρ • e
 have zB : ∀ j : Fin (m + 2), ‖w' j‖ ≤ 1 := fun j => by
  simp only [w']; split_ifs with h1 h2
  · exact zm _
  · have zD : ‖pstar + ρ • e‖ ^ 2 = 1 := by
     rw [nAR, iSR, show ⟪pstar, e⟫ = 0 by rw [rC, zW], nS, nA, aP hρp, ze, mO]
     simp only [ρ]; rw [sS hps.le]; ring
    exact (qN1 (nG _) zD).le
  · have zD : ‖pstar - ρ • e‖ ^ 2 = 1 := by
     rw [nSR, iSR, show ⟪pstar, e⟫ = 0 by rw [rC, zW], nS, nA, aP hρp, ze, mO]
     simp only [ρ]; rw [sS hps.le]; ring
    exact (qN1 (nG _) zD).le
 have g4 : ∀ a : Fin k, q2 w' (u' a) = q2 v (u' a) := fun a => by
  rcases q5 (by omega) v (u' a) with ⟨_, z7, ja, zz⟩
  rcases q5 (by omega) w' (u' a) with ⟨_, hlew', j', hj'⟩
  refine lA ?_ ?_
  · rw [← hj']; simp only [w']; split_ifs with h1 h2
    · exact z7 ⟨j'.1, h1⟩
    · rw [iAR, iSR, zd a, m0, a0]; linarith [z1 a]
    · rw [iBR, iSR, zd a, m0, sub_zero]; linarith [z1 a]
  · have := hlew' ⟨ja.1, by omega⟩; simp only [w', dif_pos ja.2, zz] at this; exact this
 have g3 : ∀ a b : Fin k, a ≠ b → d ≤ qt w' (u' a) (u' b) := fun a b zu => by
  obtain ⟨t, ht, zH⟩ := (iI (a := (0 : ℝ)) (b := 1)).exists_isMaxOn ⟨0, by norm_num⟩
   (qD (by omega) v (u' a) (u' b)).continuousOn
  have yh : d ≤ qN v (u' a) (u' b) t := lT (z3 a b zu)
   (uL ⟨_, ⟨0, by norm_num, rfl⟩⟩ (by rintro _ ⟨s, hs, rfl⟩; exact mX.mp zH s hs))
  refine lT ?_ (sU (iI.image (qD (by omega) w' (u' a) (u' b))).bddAbove
     ⟨t, ht, rfl⟩)
  refine (ql (by omega) w' (u' a) (u' b) t d).mpr fun j => ?_
  rw [g4 a, g4 b]; simp only [w']; split_ifs with h1 h2
  · exact (ql (by omega) v (u' a) (u' b) t d).mp yh ⟨j.1, h1⟩
  · simp only [iAR, iSR, zd, m0, a0]
    have ga : d ≤ q2 v (u' a) - ⟪u' a, pstar⟫ := by linarith [z1 a]
    have gb : d ≤ q2 v (u' b) - ⟪u' b, pstar⟫ := by linarith [z1 b]
    nlinarith only [ga, gb, ht.1, ht.2]
  · simp only [iBR, iSR, zd, m0, sub_zero]
    have ga : d ≤ q2 v (u' a) - ⟪u' a, pstar⟫ := by linarith [z1 a]
    have gb : d ≤ q2 v (u' b) - ⟪u' b, pstar⟫ := by linarith [z1 b]
    nlinarith only [ga, gb, ht.1, ht.2]
 let U' := span ℝ (sR fun j : Fin (m + 2) => w' j - w' ⟨0, by omega⟩)
 have zw : U ≤ U' := Submodule.span_mono (by
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨i.1, by omega⟩, ?_⟩
  simp only [w', dif_pos i.2, dif_pos (show 0 < m by omega)]
  change v ⟨i.1, i.2⟩ - v i0 = w i - w i0; simp only [v]; abel)
 have zb : U < U' := k2 zw fun zY => by
  let jm : Fin (m + 2) := ⟨m, by omega⟩
  let zl : Fin (m + 2) := ⟨m + 1, by omega⟩
  have yc : w' jm - w' ⟨0, by omega⟩ ∈ U := zY.symm ▸ j2 ⟨jm, rfl⟩
  have yb : w' zl - w' ⟨0, by omega⟩ ∈ U := zY.symm ▸ j2 ⟨zl, rfl⟩
  have z9 : (w' jm - w' ⟨0, by omega⟩) - (w' zl - w' ⟨0, by omega⟩) ∈ U := U.sub_mem yc yb
  have zC : (w' jm - w' ⟨0, by omega⟩) - (w' zl - w' ⟨0, by omega⟩) = (2 * ρ) • e := by
   have y4 : w' jm = pstar + ρ • e := by simp [w', jm]
   have y3 : w' zl = pstar - ρ • e := (by simp [w', zl]); rw [y4, y3, two_mul, add_smul]; abel
  have h0 := zZ _ z9; rw [zC, iSR, rI, ze] at h0; linarith
 exact ⟨w', u', zB, zo, g3, Submodule.finrank_lt_finrank_of_lt zb⟩
private lemma q13 {n m k : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k)
  (w : Fin m → Euc n) (hw : ∀ i, ‖w i‖ ≤ 1)
  (u : Fin k → Euc n) (hu : ∀ a, ‖u a‖ = 1) {d : ℝ} (hd : 0 < d)
  (z2 : ∀ a b : Fin k, a ≠ b → d ≤ qt w (u a) (u b)) : ∃ (V : Finset (Euc n)),
  V.card ≤ m + 2 * (n - 1) ∧ (∀ x ∈ V, ‖x‖ ≤ 1) ∧ iP (cH (V : Set (Euc n))) ∧
  d ≤ jammingDepth (cH (V : Set (Euc n))) k := by
 have z4 : ∀ (c M : ℕ) (hm' : 2 ≤ M) (w0 : Fin M → Euc n) (u0 : Fin k → Euc n),
  (∀ i, ‖w0 i‖ ≤ 1) → (∀ a, ‖u0 a‖ = 1) →
  (∀ a b : Fin k, a ≠ b → d ≤ qt w0 (u0 a) (u0 b)) →
  n - Module.finrank ℝ (span ℝ (sR fun i : Fin M => w0 i - w0 ⟨0, by omega⟩)) ≤ c →
  ∃ V : Finset (Euc n), V.card ≤ M + 2 * c ∧ (∀ x ∈ V, ‖x‖ ≤ 1) ∧ iP (cH (V : Set (Euc n))) ∧
   d ≤ jammingDepth (cH (V : Set (Euc n))) k := by
  intro c; induction c with
  | zero =>
   intro M hm' w0 u0 hw0 hu0 hs0 z6; have zh : Module.finrank ℝ (Euc n) = n := (by rw [fE, fF])
   have z0 : span ℝ (sR fun i : Fin M => w0 i - w0 ⟨0, by omega⟩) = ⊤ := eq_top_of_finrank_eq (by
     have zf := Submodule.finrank_le (span ℝ (sR fun i : Fin M => w0 i - w0 ⟨0, by omega⟩))
     rw [zh] at zf ⊢; omega)
   let V : Finset (Euc n) := univ.image w0
   have zd : (V : Set (Euc n)) = sR w0 := by simp [V]
   have z5 : (interior (cH (V : Set (Euc n)))).Nonempty := by rw [zd]; exact qv (by omega) w0 z0
   have z1 : iP (cH (V : Set (Euc n))) := ⟨⟨V, rfl⟩, z5⟩; have hB := q1 z1
   have hsd : Pairwise fun a b : Fin k => Disjoint (surfaceCap (cH (V : Set (Euc n))) (u0 a) d)
     (surfaceCap (cH (V : Set (Euc n))) (u0 b) d) := fun a b z9 => by
    change Disjoint _ _; rw [q3 hn hB.1 (hu0 a) (hu0 b) d d, zd]
    exact (qA (by omega) w0 (u0 a) (u0 b) hd).mpr (hs0 a b z9)
   have g3 := ((tA1 hn hB).2.1 k u0 d hk).mpr ⟨hd, hu0, fun a b z9 => by
     rw [zd]; exact (qA (by omega) w0 (u0 a) (u0 b) hd).mpr (hs0 a b z9)⟩
   exact ⟨V, lT card_image_le (by simp),
     fun x hx => by rcases eI.mp hx with ⟨i, _, rfl⟩; exact hw0 i,
     z1, qe (by omega) hB.1 g3⟩
  | succ c ih =>
   intro M hm' w0 u0 hw0 hu0 hs0 z6
   by_cases z0 : span ℝ (sR fun i : Fin M => w0 i - w0 ⟨0, by omega⟩) = ⊤
   · have h0 : n - Module.finrank ℝ
      (span ℝ (sR fun i : Fin M => w0 i - w0 ⟨0, by omega⟩)) ≤ c := by
      rw [z0, finrank_top, fE, fF]; omega
     rcases ih M hm' w0 u0 hw0 hu0 hs0 h0 with ⟨V, zi, zb, za, zc⟩; exact ⟨V, by omega, zb, za, zc⟩
   · rcases q1G hm' hk w0 hw0 u0 hu0 hd hs0 z0 with
      ⟨w1, u1, hw1, hu1, hs1, hlt⟩
     rcases ih (M + 2) (by omega) w1 u1 hw1 hu1 hs1 (by omega) with ⟨V, zi, zb, za, zc⟩
     exact ⟨V, by omega, zb, za, zc⟩
 have zg : 1 ≤ Module.finrank ℝ (span ℝ (sR fun i : Fin m => w i - w ⟨0, by omega⟩)) := by
  by_contra h0
  have z7 : span ℝ (sR fun i : Fin m => w i - w ⟨0, by omega⟩) = ⊥ :=
   Submodule.finrank_eq_zero.mp (by omega)
  have z8 : ∀ i : Fin m, w i = w ⟨0, by omega⟩ := fun i => sZ.mp
   ((mem_bot ℝ).mp (z7 ▸ j2 ⟨i, rfl⟩))
  have z3 := (qA (by omega) w (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) hd).mpr
    (z2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp))
  have ze : ∀ u0, q2 w u0 = ⟪u0, w ⟨0, by omega⟩⟫ := fun u0 => by
   rcases q5 (by omega) w u0 with ⟨_, _, j, hj⟩; rw [← hj, z8 j]
  exact dJ.mp z3 ⟨sCH _ ⟨⟨0, by omega⟩, rfl⟩,
    by rw [← (q5 (by omega) w _).1, ze]; linarith⟩
   ⟨sCH _ ⟨⟨0, by omega⟩, rfl⟩,
    by rw [← (q5 (by omega) w _).1, ze]; linarith⟩
 exact z4 (n - 1) m hm w u hw hu z2 (by omega)
private lemma qJ {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
  {K : Set (Euc n)} (hB : iB K) {c : Euc n} (z2 : K ⊆ cB c 1)
  {u : Fin k → Euc n} {d : ℝ} (z0 : iA K u d) : ∃ v : Fin k → Euc n, (∀ a, ‖v a‖ ≤ 1) ∧
  (∀ a, ‖u a‖ = 1) ∧ (∀ a b : Fin k, a ≠ b → d ≤ qt v (u a) (u b)) ∧
  (∀ a b : Fin k, a ≠ b → 4 * d ≤ ⟪u a, v a - v b⟫ + ⟪u b, v b - v a⟫) := by
 have zc : K.Nonempty := hB.2.2.mono iS0
 have z4 : ∀ a : Fin k, ∃ x ∈ K, ⟪u a, x⟫ = supportHeight K (u a) := fun a => q8 hB.1 zc (u a)
 choose x hxK hxu using z4
 let v : Fin k → Euc n := fun a => x a - c
 have zb : ∀ a, ‖v a‖ ≤ 1 := fun a => by simpa [v, mCB, dE] using z2 (hxK a)
 have z9 : ∀ a, q2 v (u a) = supportHeight K (u a) - ⟪u a, c⟫ := fun a => by
  rcases q5 (by omega) v (u a) with ⟨_, zd, b, hb⟩
  refine lA ?_ ?_
  · rw [← hb]; simp only [v, iBR]; linarith [q4 hB.1 (u a) (hxK b)]
  · have := zd a; simp only [v, iBR, hxu a] at this; exact this
 have z3 : ∀ a b : Fin k, a ≠ b → Disjoint (solidCap (cH (sR v)) (u a) d)
   (solidCap (cH (sR v)) (u b) d) := fun a b z1 => by
  have z5 := (q3 hn hB.1 (z0.2.1 a).1 (z0.2.1 b).1 d d).mp (z0.2.2 z1)
  refine dJ.mpr fun y z7 za => ?_
  have z6 : y + c ∈ K := by
   have : cH (sR v) ⊆ {z | z + c ∈ K} := cM (by rintro _ ⟨i, rfl⟩; simp [v, hxK i])
    (fun z₁ g1 z₂ g2 s t hs ht z8 => by
     have he : (s • z₁ + t • z₂) + c = s • (z₁ + c) + t • (z₂ + c) := by
      calc (s • z₁ + t • z₂) + c = (s • z₁ + t • z₂) + (s + t) • c := by rw [z8, one_smul]
        _ = s • (z₁ + c) + t • (z₂ + c) := by simp only [smul_add, add_smul]; abel
     change (s • z₁ + t • z₂) + c ∈ K; rw [he]
     exact hB.2.1 g1 g2 hs ht z8)
   exact this z7.1
  have h1 := z7.2; rw [← (q5 (by omega) v (u a)).1, z9 a] at h1
  have h2 := za.2; rw [← (q5 (by omega) v (u b)).1, z9 b] at h2
  exact dJ.mp z5 ⟨z6, by rw [iAR]; linarith⟩
   ⟨z6, by rw [iAR]; linarith⟩
 refine ⟨v, zb, fun a => (z0.2.1 a).1,
  fun a b z1 => (qA (by omega) v (u a) (u b) z0.1).mp (z3 a b z1),
  fun a b z1 => ?_⟩
 have z5 := (q3 hn hB.1 (z0.2.1 a).1 (z0.2.1 b).1 d d).mp (z0.2.2 z1)
 have hs := qO hB.2.1 z0.1 z5 (hxK a) (hxK b) (hxu a) (hxu b); dsimp only at hs
 have zf : x a - x b = v a - v b := (by simp [v]); have ze : x b - x a = v b - v a := (by simp [v])
 rw [zf, ze] at hs; nlinarith only [hs, sQ (⟪u a, v a - v b⟫ - ⟪u b, v b - v a⟫)]
private lemma q0n {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) {P : Set (Euc n)}
  (z2 : iP P) (z1 : P ⊆ cB 0 1) {D : ℝ} (hD : 0 < D) (z9 : D ≤ jammingDepth P k)
  (z5 : ∀ Q : Set (Euc n), iB Q → (∃ c, Q ⊆ cB c 1) → jammingDepth Q k ≤ D) :
  iM P ∧ jammingDepth P k = D := by
 have hB := q1 z2; have z7 : jammingDepth P k = D := lA (z5 P hB ⟨0, z1⟩) z9
 refine ⟨⟨⟨0, z1⟩, fun c r z4 => ?_⟩, z7⟩
 by_contra z8
 have z3 : r < 1 := lO z8; rcases z2.2 with ⟨x0, hx0⟩
 rcases mH.mp (IsOpen.mem_nhds iO0 hx0) with ⟨ε, hε, z0⟩
 have z6 : 0 < r := by
  let e0 : Euc n := eS ⟨0, by omega⟩ (1 : ℝ)
  have h1 : x0 + (ε / 2) • e0 ∈ P := iS0 (z0 (by
   rw [mem_ball, dE, k4, nS, nA, aP (k5 hε)]
   rw [show ‖e0‖ = 1 by simp [e0], mO]; linarith))
  have d0 : ‖x0 - c‖ ≤ r := mCB.mp (z4 (iS0 hx0))
  have d1 : ‖x0 + (ε / 2) • e0 - c‖ ≤ r := mCB.mp (z4 h1)
  have : ‖(ε / 2) • e0‖ ≤ ‖x0 + (ε / 2) • e0 - c‖ + ‖x0 - c‖ := by
   have he : (ε / 2) • e0 = (x0 + (ε / 2) • e0 - c) - (x0 - c) := by abel
   calc ‖(ε / 2) • e0‖ = ‖(x0 + (ε / 2) • e0 - c) - (x0 - c)‖ := cA norm (by abel)
     _ ≤ _ := norm_sub_le _ _
  rw [nS, nA, aP (k5 hε), show ‖e0‖ = 1 by simp [e0], mO] at this; linarith
 let P1 : Set (Euc n) := (fun x => x - c) '' P
 have hB1 : iB P1 := ⟨hB.1.image (cI.sub cC), hB.2.1.affine_image
  { toFun := fun x => x - c
    linear := LinearMap.id
    map_vadd' := fun p v => by simp [vadd_eq_add, add_sub_assoc] },
   ⟨x0 - c, kU.mpr (mH.mpr ⟨ε, hε, fun y hy =>
    ⟨y + c, iS0 (z0 (by
     simpa [mem_ball, dE, sub_eq_add_neg, add_assoc] using hy)),
     aR y c⟩⟩)⟩⟩
 let a : ℝ := 1 / r
 have ha1 : 1 < a := one_lt_one_div z6 z3
 let P2 : Set (Euc n) := (fun x : Euc n => a • x) '' P1
 have hB2 : iB P2 := ⟨hB1.1.image (cI.const_smul a), hB1.2.1.smul a,
   ⟨a • (x0 - c), kU.mpr (mH.mpr
    ⟨a * ε, mP (by linarith) hε, fun y hy => ⟨(1 / a) • y, ⟨(1 / a) • y + c, iS0 (z0 (by
       rw [mem_ball, dE] at hy ⊢
       have he : (1 / a) • y + c - x0 = (1 / a) • (y - a • (x0 - c)) := by
        rw [smul_sub, smul_smul, oC (by linarith : a ≠ 0), one_smul]; abel
       rw [he, nS, nA, aP (by positivity)]
       rw [one_div_mul_eq_div]; exact (div_lt_iff₀ (by linarith)).mpr (by linarith))),
      aR _ _⟩,
      by dsimp; rw [smul_smul, kC (by linarith : a ≠ 0), one_smul]⟩⟩)⟩⟩
 have g3 : P2 ⊆ cB 0 1 := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [mCB, dZ, nS, nA, aP (by linarith)]
  simp only [a]; rw [one_div_mul_eq_div, kX z6]; exact mCB.mp (z4 hx)
 have hd2 : jammingDepth P2 k = a * D := by rw [q1v hn hB1 (by linarith) k hk, q1h hB.1, z7]
 have hle2 := z5 P2 hB2 ⟨0, g3⟩; nlinarith
private lemma q1F {n k : ℕ} (hk : 1 ≤ k) (v : Fin k → Euc n) (u1 u2 : Euc n) :
  qt v u1 u2 = qt v u2 u1 := by
 have z0 : ∀ a b : Euc n, qt v a b ≤ qt v b a := fun a b =>
  uL ⟨qN v a b 0, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ (by
   rintro _ ⟨t, ht, rfl⟩
   have he : qN v a b t = qN v b a (1 - t) := lA ((ql hk v b a (1 - t) _).mpr fun i => by
     have := (ql hk v a b t _).mp kP i
     linarith [show 1 - (1 - t) = t by ring])
    ((ql hk v a b t _).mpr fun i => by
     have := (ql hk v b a (1 - t) _).mp kP i
     linarith [show 1 - (1 - t) = t by ring])
   rw [he]
   exact sU (iI.image (qD hk v b a)).bddAbove
    ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩)
 exact lA (z0 u1 u2) (z0 u2 u1)
private lemma q1j {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) : ∃ (D : ℝ) (v u : Fin k → Euc n),
  0 < D ∧ (∀ a, ‖v a‖ ≤ 1) ∧ (∀ a, ‖u a‖ = 1) ∧ (∀ a b, a ≠ b → D ≤ qt v (u a) (u b)) ∧
  (∀ K : Set (Euc n), iB K → (∃ c, K ⊆ cB c 1) → jammingDepth K k ≤ D) := by
 let zd : Set ((Fin k → Euc n) × (Fin k → Euc n)) :=
  (Set.pi Set.univ fun _ : Fin k => cB (0 : Euc n) 1) ×ˢ
  (Set.pi Set.univ fun _ : Fin k => sphere (0 : Euc n) 1)
 have z9 : IsCompact zd := (isCompact_univ_pi fun _ => iD 0 1).prod
   (isCompact_univ_pi fun _ => isCompact_sphere 0 1)
 let e0 : Euc n := eS ⟨0, by omega⟩ (1 : ℝ)
 have zl : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
 have zj : zd.Nonempty := ⟨(fun _ => 0, fun _ => e0), fun _ _ => mem_closedBall_self zero_le_one,
  fun _ _ => by rw [mem_sphere, dZ]; exact zl⟩
 let z4 : Finset (Fin k × Fin k) := univ.filter fun p => p.1 < p.2
 have z6 : z4.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
  mF.mpr ⟨mU _, Fin.mk_lt_mk.mpr zero_lt_one⟩⟩
 rcases (⟨fun q : (Fin k → Euc n) × (Fin k → Euc n) =>
  z4.inf' z6 fun p => qt q.1 (q.2 p.1) (q.2 p.2), rfl⟩ :
  ∃ F : (Fin k → Euc n) × (Fin k → Euc n) → ℝ,
   F = fun q => z4.inf' z6 fun p => qt q.1 (q.2 p.1) (q.2 p.2)) with ⟨F, z1⟩
 have zx : Continuous F := by
  rw [z1]; refine finset_cont_inf' z4 z6 _ fun p _ => ?_
  have zv : Continuous (fun q : (Fin k → Euc n) × (Fin k → Euc n) => q.2 p.1) :=
   (kQ p.1).comp continuous_snd
  have zu : Continuous (fun q : (Fin k → Euc n) × (Fin k → Euc n) => q.2 p.2) :=
   (kQ p.2).comp continuous_snd
  let g : (Fin k → Euc n) × (Fin k → Euc n) → (Fin k → Euc n) × Euc n × Euc n :=
   fun q => (q.1, q.2 p.1, q.2 p.2)
  have zt : Continuous g := continuous_fst.prodMk (zv.prodMk zu)
  exact Continuous.comp (g := fun t : (Fin k → Euc n) × Euc n × Euc n =>
   qt t.1 t.2.1 t.2.2) (f := g)
   (q1n (n := n) (m := k) (by omega)) zt
 rcases z9.exists_isMaxOn zj zx.continuousOn with ⟨qstar, zk, zb⟩
 rcases (⟨F qstar, rfl⟩ : ∃ D : ℝ, D = F qstar) with ⟨D, z7⟩
 have z2 : ∀ q ∈ zd, F q ≤ D := fun q hq => by rw [z7]; exact mX.mp zb q hq
 have z5 := q1F (n := n) (k := k) (by omega)
 have z0 : ∀ K : Set (Euc n), iB K → (∃ c, K ⊆ cB c 1) → jammingDepth K k ≤ D := by
  intro K hB ⟨c, ze⟩
  by_cases zc : 0 < jammingDepth K k
  · rcases (tA1 hn hB).2.2.1 (k := k) hk zc with ⟨u, zi⟩
    rcases qJ hn hk hB ze zi with ⟨v, zm, zn, zf, _⟩
    have zg : (v, u) ∈ zd := ⟨fun a _ => by rw [mCB, dZ]; exact zm a,
      fun a _ => by rw [mem_sphere, dZ]; exact zn a⟩
    have zh : jammingDepth K k ≤ F (v, u) := by
     rw [z1]; exact Finset.le_inf' z6 _ fun p hp => zf p.1 p.2 (ne_of_lt (mF.mp hp).2)
    exact lT zh (z2 (v, u) zg)
  · have h0 : jammingDepth K k ≤ 0 := lG zc
    let v0 : Fin k → Euc n := fun _ => 0
    let u0 : Fin k → Euc n := fun _ => e0
    have zB : 0 ≤ F (v0, u0) := by
     rw [z1]; exact Finset.le_inf' z6 _ fun _ _ =>
      lT ((ql (by omega) v0 e0 e0 0 0).mpr fun _ => by
      have := (q5 (by omega) v0 e0).2.1 ⟨0, by omega⟩; linarith)
      (sU (iI.image (qD (by omega) v0 e0 e0)).bddAbove
        ⟨0, ⟨kP, zero_le_one⟩, rfl⟩)
    have zz : 0 ≤ D := lT zB (z2 (v0, u0) ⟨fun _ _ => mem_closedBall_self zero_le_one,
      fun _ _ => by rw [mem_sphere, dZ]; exact zl⟩)
    linarith
 have zy : 0 < D := by
  have z3 : 0 < jammingDepth (cB (0 : Euc n) 1) k := q00 hn (by omega)
  have z8 : iB (cB (0 : Euc n) 1) := ⟨iD 0 1, cK 0 1,
    ⟨0, kU.mpr (closedBall_mem_nhds 0 one_pos)⟩⟩
  exact lL z3 (z0 _ z8 ⟨0, Set.Subset.rfl⟩)
 have zo : ∀ a : Fin k, ‖qstar.1 a‖ ≤ 1 := fun a => by
  have h := zk.1 a (Set.mem_univ a); rwa [mCB, dZ] at h
 have zp : ∀ a : Fin k, ‖qstar.2 a‖ = 1 := fun a => by
  have h := zk.2 a (Set.mem_univ a); rwa [mem_sphere, dZ] at h
 have za : ∀ a b : Fin k, a ≠ b → D ≤ qt qstar.1 (qstar.2 a) (qstar.2 b) := fun a b zw => by
   rcases k7 zw with zq | zr
   · rw [z7, z1]; exact inf'_le (fun p : Fin k × Fin k => qt qstar.1 (qstar.2 p.1) (qstar.2 p.2))
      (mF.mpr ⟨mU (a, b), zq⟩)
   · rw [z5, z7, z1]; exact inf'_le
      (fun p : Fin k × Fin k => qt qstar.1 (qstar.2 p.1) (qstar.2 p.2))
      (mF.mpr ⟨mU (b, a), zr⟩)
 exact ⟨D, qstar.1, qstar.2, zy, zo, zp, za, z0⟩
/-- **Theorem 11**: Universal polyhedral attainment of `extremalDepth n k` (`n, k >= 2`). -/
theorem extremal_polytope_exists {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    0 < extremalDepth n k ∧
    extremalDepth n k ≤ 1 ∧
    (∃ (P : Set (Euc n)) (V : Finset (Euc n)),
      V.card ≤ k + 2 * (n - 1) ∧
      P = convexHull ℝ (V : Set (Euc n)) ∧
      IsUnitCircumradiusPolytope P ∧
      jammingDepth P k = extremalDepth n k ∧
      ∀ K : Set (Euc n), IsUnitCircumradiusBody K → jammingDepth K k ≤ jammingDepth P k) ∧
    (∀ Q : Set (Euc n), IsUnitCircumradiusPolytope Q → jammingDepth Q k ≤ extremalDepth n k) := by
 rcases q1j hn hk with ⟨D, v₀, u₀, za, zc, zd, z8, z2⟩
 rcases q13 hn hk hk v₀ zc u₀ zd za z8 with
  ⟨V, zf, ze, z9, zb⟩
 rcases (⟨cH (V : Set (Euc n)), rfl⟩ : ∃ P : Set (Euc n), P = cH (V : Set (Euc n))) with ⟨P, z3⟩
 rw [← z3] at z9 zb
 have z5 : P ⊆ cB 0 1 := by
  rw [z3]; exact cM (fun x hx => by rw [mCB, dZ]; exact ze x hx)
   (cK 0 1)
 rcases q0n hn hk z9 z5 za zb z2 with ⟨z7, z4⟩; have z6 : iU P := ⟨z9, z7⟩
 have z1 : ∀ Q : Set (Euc n), iU Q → jammingDepth Q k ≤ D := fun Q hQ => z2 Q (q1 hQ.1) hQ.2.1
 have z0 : extremalDepth n k = D := by
  unfold extremalDepth
  refine lA (uL ⟨D, P, z6, z4.symm⟩ (by rintro _ ⟨Q, hQ, rfl⟩; exact z1 Q hQ))
   (sU ⟨D, by rintro _ ⟨Q, hQ, rfl⟩; exact z1 Q hQ⟩ ⟨P, z6, z4.symm⟩)
 have zg : D ≤ 1 := by
  have hB := q1 z9
  have h2 : jammingDepth P 2 ≤ 1 := by
   rw [(tA1 hn hB).2.2.2.2]
   have : diam P ≤ diam (cB (0 : Euc n) 1) := diam_mono z5 isBounded_closedBall
   have hd2 : diam (cB (0 : Euc n) 1) ≤ 2 * 1 := diam_closedBall one_pos.le; linarith
  linarith [qR hB.1 (by norm_num : 1 ≤ 2) hk]
 exact ⟨z0.symm ▸ za, z0.symm ▸ zg, ⟨P, V, zf, z3, z6, z4.trans z0.symm,
   fun K hK => z4.symm ▸ z2 K hK.1 hK.2.1⟩,
  fun Q hQ => z0.symm ▸ z1 Q hQ⟩
private alias ePE := extremal_polytope_exists
private lemma q0q {n k : ℕ} (hk1 : 2 ≤ k) (zd : k ≤ n + 1) : ∃ v : Fin k → Euc n,
  (∀ a : Fin k, ‖v a‖ = 1) ∧ (∀ a b : Fin k, a ≠ b → ⟪v a, v b⟫ = -(1 / ((k : ℝ) - 1))) := by
 suffices h : ∀ m : ℕ, m ≤ n → ∃ v : Fin (m + 1) → Euc n,
  (1 ≤ m → ∀ a, ‖v a‖ = 1) ∧ (∀ r : Fin n, m ≤ r.1 → ∀ a, v a r = 0) ∧
  (∀ a b : Fin (m + 1), a ≠ b → ⟪v a, v b⟫ = -(1 / (m : ℝ))) by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rcases h m (by omega) with ⟨v, h1, _, h3⟩
  exact ⟨v, h1 (by omega), fun a b z2 => by
    push_cast; rw [aR]; exact h3 a b z2⟩
 intro m; induction m with
 | zero =>
  intro _
  exact ⟨fun _ => 0, fun h => by omega, fun _ _ _ => rfl,
   fun a b z2 => (z2 (Fin.ext (by omega))).elim⟩
 | succ m ih =>
  intro z5
  by_cases zc : m = 0
  · subst zc; have z7 : 1 ≤ n := (by omega)
    let e0 : Euc n := eS ⟨0, z7⟩ (1 : ℝ)
    let v : Fin 2 → Euc n := fun a => if a = 0 then e0 else -e0
    refine ⟨v, fun _ a => by fin_cases a <;> simp [v, e0], fun r hr a => by
      have z3 : r ≠ ⟨0, z7⟩ := fun h => by have := cA Fin.val h; dsimp at this; omega
      fin_cases a <;> simp [v, e0, z3],
     fun a b z2 => by
      push_cast; fin_cases a <;> fin_cases b <;> first | (exfalso; exact z2 rfl) | simp [v, e0]⟩
  · rcases ih (by omega) with ⟨w, z9, z6, z8⟩; have zb : (0 : ℝ) < (m : ℝ) := nC.mpr (by omega)
    have z4 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    let ρ : ℝ := sqrt ((m : ℝ) * ((m : ℝ) + 2)) / ((m : ℝ) + 1)
    have hρsq : ρ ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2 = 1 := by
     simp only [ρ, vP]; rw [sS (by positivity)]; field_simp [z4.ne']; ring
    let em : Euc n := eS ⟨m, z5⟩ (1 : ℝ)
    have z1 : ‖em‖ = 1 := by simp [em]
    have z0 : ∀ a : Fin (m + 1), ⟪w a, em⟫ = 0 := fun a => by
     rw [qh]; simp [em, z6 ⟨m, z5⟩ kP a]
    let v : Fin (m + 2) → Euc n := Fin.cons em fun a => ρ • w a - (1 / ((m : ℝ) + 1)) • em
    refine ⟨v, fun _ i => ?_, fun r hr i => ?_, fun i j ze => ?_⟩
    · refine Fin.cases z1 (fun a => ?_) i
      have za : ‖ρ • w a - (1 / ((m : ℝ) + 1)) • em‖ ^ 2 = 1 := by
       rw [nSR, nS, nS, iSL, iSR, cJ, z0 a, z9 (by omega) a, z1, nA, nA,
        ]; simp only [mO, m0, sub_zero, sA]; linarith
      simpa [v] using (sq_eq_one_iff.mp za).resolve_right
       (by linarith [nG (ρ • w a - (1 / ((m : ℝ) + 1)) • em)])
    · have z3 : r ≠ ⟨m, z5⟩ := fun h => by have := cA Fin.val h; dsimp at this; omega
      refine Fin.cases (by simp [v, em, z3])
        (fun a => by simp [v, em, z3, z6 r (by omega) a]) i
    · push_cast
      refine Fin.cases (Fin.cases (fun h => (h rfl).elim) (fun b _ => ?_) j)
       (fun a => Fin.cases (fun _ => ?_) (fun b z3 => ?_) j) i ze
      · simp only [v, Fin.cons_zero, Fin.cons_succ, iBR, iSR, rI, z1,
         show ⟪em, w b⟫ = 0 by rw [rC, z0 b]]; ring
      · simp only [v, Fin.cons_zero, Fin.cons_succ, iBL, iSL, cJ, z0 a, rI, z1]; ring
      · have z2 : a ≠ b := fun h => z3 (cA Fin.succ h)
        simp only [v, Fin.cons_succ, iBL, iBR, iSL, iSR, cJ, z0 a,
         show ⟪em, w b⟫ = 0 by rw [rC, z0 b],
         rI, z1, z8 a b z2]
        have : ρ * (ρ * -(1 / (m : ℝ))) = -(ρ ^ 2 / (m : ℝ)) := by ring
        simp only [m0, sub_zero, oP, mO]; rw [this]
        have hρ2 : ρ ^ 2 = (m : ℝ) * ((m : ℝ) + 2) / ((m : ℝ) + 1) ^ 2 := by
         simp only [ρ, vP]; rw [sS (by positivity)]
        rw [hρ2]; field_simp [zb.ne', z4.ne']; ring
private lemma qX {n k : ℕ} (hk : 2 ≤ k)
  (v u : Fin k → Euc n) (hv : ∀ a, ‖v a‖ ≤ 1) (hu : ∀ a, ‖u a‖ = 1) {d : ℝ}
  (z6 : ∀ a b : Fin k, a ≠ b → 4 * d ≤ ⟪u a, v a - v b⟫ + ⟪u b, v b - v a⟫) :
  d ≤ (k : ℝ) / (2 * ((k : ℝ) - 1)) ∧ (d = (k : ℝ) / (2 * ((k : ℝ) - 1)) →
  (∀ a, ‖v a‖ = 1) ∧ (∀ a, u a = v a) ∧ (∀ a b, a ≠ b → ⟪v a, v b⟫ = -(1 / ((k : ℝ) - 1)))) := by
 have za : (0 : ℝ) < (k : ℝ) := nC.mpr (by omega)
 have z7 : (0 : ℝ) < (k : ℝ) - 1 := by have : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); linarith
 let S : Euc n := ∑ a : Fin k, v a
 let z3 : Finset (Fin k × Fin k) := univ.filter fun p => p.1 ≠ p.2
 have zw : (z3.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := q1c k
 have zy : 4 * (k : ℝ) * ((k : ℝ) - 1) * d ≤ 2 * ∑ a : Fin k, ⟪u a, (k : ℝ) • v a - S⟫ := by
  have h1 := sL fun p (hp : p ∈ z3) => z6 p.1 p.2 (mF.mp hp).2; rw [sC, nU, zw] at h1
  have z2 : ∀ f : Fin k → Fin k → ℝ, (∀ a, f a a = 0) →
   ∑ p ∈ z3, f p.1 p.2 = ∑ a : Fin k, ∑ b : Fin k, f a b := fun f hf => by
   rw [show (∑ a, ∑ b, f a b) = ∑ p : Fin k × Fin k, f p.1 p.2 from
    (Fintype.sum_prod_type fun p : Fin k × Fin k => f p.1 p.2).symm]
   refine sum_subset (sV _) fun p _ zm => ?_
   have he : p.1 = p.2 := kO.mp fun h => zm (mF.mpr ⟨mU _, h⟩); rw [he, hf p.2]
  rw [sAD, z2 (fun a b => ⟪u a, v a - v b⟫) (fun _ => by simp),
   z2 (fun a b => ⟪u b, v b - v a⟫) (fun _ => by simp),
   sum_comm (f := fun a b : Fin k => ⟪u b, v b - v a⟫)] at h1
  have ze : ∀ a : Fin k, (∑ b : Fin k, ⟪u a, v a - v b⟫) = ⟪u a, (k : ℝ) • v a - S⟫ := fun a => by
    rw [← iW, sSD, sC, fC, fF, ← Nat.cast_smul_eq_nsmul ℝ]
  simp_rw [ze] at h1; linarith
 have zx : ∑ a : Fin k, ⟪u a, (k : ℝ) • v a - S⟫ ≤ ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ :=
  sL fun a _ => by simpa [hu a] using rN (u a) ((k : ℝ) • v a - S)
 have zz : (∑ a : Fin k, ‖(k : ℝ) • v a - S‖) ^ 2 ≤ (k : ℝ) * ∑ a, ‖(k : ℝ) • v a - S‖ ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k))
   (fun _ => (1 : ℝ)) (fun a => ‖(k : ℝ) • v a - S‖)
  simpa using this
 have z0 : ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ ^ 2 =
  (k : ℝ) ^ 2 * (∑ a, ‖v a‖ ^ 2) - (k : ℝ) * ‖S‖ ^ 2 := by
  have h1 : ∀ a, ‖(k : ℝ) • v a - S‖ ^ 2 =
   (k : ℝ) ^ 2 * ‖v a‖ ^ 2 - 2 * (k : ℝ) * ⟪v a, S⟫ + ‖S‖ ^ 2 := fun a => by
   rw [nSR, nS, nA, aP za, iSL, cJ]; ring
  simp_rw [h1]
  rw [sAD, sSD, ← mK, ← mK, ← sI, show (∑ a, v a) = S from rfl, rI, sC, fC, fF, nU]; ring
 have z4 : ∑ a : Fin k, ‖v a‖ ^ 2 ≤ (k : ℝ) := by
  calc ∑ a : Fin k, ‖v a‖ ^ 2 ≤ ∑ _a : Fin k, (1 : ℝ) :=
        sL fun a _ => by nlinarith only [hv a, nG (v a)]
    _ = (k : ℝ) := by simp
 have zd : (∑ a : Fin k, ‖(k : ℝ) • v a - S‖) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := by
  have h1 : ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ ^ 2 ≤ (k : ℝ) ^ 3 := by
   rw [z0]; have : (k : ℝ) ^ 2 * ∑ a, ‖v a‖ ^ 2 ≤ (k : ℝ) ^ 2 * (k : ℝ) := mL z4 (sQ _)
   have : 0 ≤ (k : ℝ) * ‖S‖ ^ 2 := by positivity
   linarith [show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring]
  calc (∑ a, ‖(k : ℝ) • v a - S‖) ^ 2 ≤ (k : ℝ) * (k : ℝ) ^ 3 :=
        lT zz (mL h1 za.le)
    _ = ((k : ℝ) ^ 2) ^ 2 := by ring
 have zp : ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ ≤ (k : ℝ) ^ 2 := lG fun hg => by
   have hnn : 0 ≤ (k : ℝ) ^ 2 := sQ _; exact absurd (sq_lt_sq' (by linarith) hg) (j3.mpr zd)
 have zj : d ≤ (k : ℝ) / (2 * ((k : ℝ) - 1)) := by
  rw [lD (by positivity)]
  have : 4 * (k : ℝ) * ((k : ℝ) - 1) * d ≤ 2 * (k : ℝ) ^ 2 := by linarith
  have : (k : ℝ) * (d * (2 * ((k : ℝ) - 1)) - (k : ℝ)) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right this za]
 refine ⟨zj, fun zg => ?_⟩
 have zb : 4 * (k : ℝ) * ((k : ℝ) - 1) * d = 2 * (k : ℝ) ^ 2 := by
  rw [zg]; field_simp [z7.ne']; ring
 have z1 : ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ = (k : ℝ) ^ 2 := by linarith
 have zf : ∑ a : Fin k, ⟪u a, (k : ℝ) • v a - S⟫ = (k : ℝ) ^ 2 := by linarith
 have zB : S = 0 := by
  have h1 : (k : ℝ) ^ 3 ≤ ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ ^ 2 := by
   have : (k : ℝ) * (k : ℝ) ^ 3 ≤ (k : ℝ) * ∑ a, ‖(k : ℝ) • v a - S‖ ^ 2 := by
    calc (k : ℝ) * (k : ℝ) ^ 3 = ((k : ℝ) ^ 2) ^ 2 := by ring
      _ = (∑ a, ‖(k : ℝ) • v a - S‖) ^ 2 := by rw [z1]
      _ ≤ _ := zz
   exact le_of_mul_le_mul_left this za
  rw [z0] at h1
  have h2 : (k : ℝ) ^ 2 * ∑ a, ‖v a‖ ^ 2 ≤ (k : ℝ) ^ 3 := by
   simpa [pow_succ] using mL z4 (sQ (k : ℝ))
  have zv : ‖S‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) za
  exact eN.mp (eZ (lA zv (sQ _)))
 have zh : ∀ a : Fin k, ‖v a‖ = 1 := fun a => by
  have z8 : ∑ b : Fin k, (1 - ‖v b‖ ^ 2) = 0 := by
   have h1 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
    have zu : (∑ a : Fin k, ‖(k : ℝ) • v a - S‖) ^ 2 ≤
     (k : ℝ) * ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ ^ 2 := by
     have h0 : (0 : ℝ) ≤ ∑ a : Fin k,
      ((k : ℝ) * ‖(k : ℝ) • v a - S‖ - ∑ b : Fin k, ‖(k : ℝ) • v b - S‖) ^ 2 :=
      sN fun _ _ => sQ _
     have zt : (∑ a : Fin k,
      ((k : ℝ) * ‖(k : ℝ) • v a - S‖ - ∑ b : Fin k, ‖(k : ℝ) • v b - S‖) ^ 2) =
      (k : ℝ) * ((k : ℝ) * ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ ^ 2 -
       (∑ a : Fin k, ‖(k : ℝ) • v a - S‖) ^ 2) := by
      have zl : ∀ a : Fin k, ((k : ℝ) * ‖(k : ℝ) • v a - S‖ - ∑ b, ‖(k : ℝ) • v b - S‖) ^ 2 =
       (k : ℝ) ^ 2 * ‖(k : ℝ) • v a - S‖ ^ 2 -
       2 * (k : ℝ) * (∑ b, ‖(k : ℝ) • v b - S‖) * ‖(k : ℝ) • v a - S‖ +
       (∑ b, ‖(k : ℝ) • v b - S‖) ^ 2 := fun _ => by ring
      simp_rw [zl]; rw [sAD, sSD, ← mK, ← mK, sC, fC, fF, nU]; ring
     rw [zt] at h0; linarith [nonneg_of_mul_nonneg_right h0 za]
    have zn : ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ ^ 2 = (k : ℝ) ^ 2 * ∑ b : Fin k, ‖v b‖ ^ 2 := by
     rw [z0, zB, norm_zero]; ring
    have zr : (k : ℝ) ^ 2 ≤ ∑ a : Fin k, ‖(k : ℝ) • v a - S‖ := z1.symm.le
    have zC : ((k : ℝ) ^ 2) ^ 2 ≤ (k : ℝ) * ((k : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2) :=
     lT (sX0 (by have : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sQ _; linarith) zr)
       (by rwa [zn] at zu)
    exact le_of_mul_le_mul_left (by linarith : (k : ℝ) * (k : ℝ) ^ 3 ≤
      (k : ℝ) * ((k : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2)) za
   have hge : (k : ℝ) ≤ ∑ b, ‖v b‖ ^ 2 :=
    le_of_mul_le_mul_left (by linarith [show (k : ℝ) ^ 2 * (k : ℝ) = (k : ℝ) ^ 3 by ring])
      (sP za)
   rw [sSD, sC, fC, fF, nU, mO]; linarith
  have ha := (k6 fun b _ => by nlinarith only [hv b, nG (v b)]).mp z8 a (mU a)
  nlinarith only [ha, nG (v a)]
 have zk : ∀ a : Fin k, u a = v a := fun a => by
  have h0 : ∑ b : Fin k, (‖(k : ℝ) • v b - S‖ - ⟪u b, (k : ℝ) • v b - S⟫) = 0 := by
   rw [sSD, z1, zf, sB]
  have ha := (k6 fun b _ => bN.mpr
   (by simpa [hu b] using rN (u b) ((k : ℝ) • v b - S))).mp
   h0 a (mU a)
  rw [zB, sub_zero, nS, nA, aP za, zh a, mO, iSR] at ha
  have zE : ⟪u a, v a⟫ = 1 := by nlinarith only [ha, za]
  have zD : ‖u a - v a‖ ^ 2 = 0 := by rw [nSR, hu a, zh a, zE]; ring
  exact sZ.mp (eN.mp (eZ zD))
 refine ⟨zh, zk, fun a b zF => ?_⟩
 have z9 : ∑ p ∈ z3, ((⟪u p.1, v p.1 - v p.2⟫ + ⟪u p.2, v p.2 - v p.1⟫) - 4 * d) = 0 := by
  rw [sSD, sC, nU, zw]
  have g4 : (k : ℝ) * ((k : ℝ) - 1) * (4 * d) = 2 * (k : ℝ) ^ 2 := by linarith [zb]
  have hle : ∑ p ∈ z3, (⟪u p.1, v p.1 - v p.2⟫ + ⟪u p.2, v p.2 - v p.1⟫) ≤ 2 * (k : ℝ) ^ 2 := by
   have z2 : ∀ f : Fin k → Fin k → ℝ, (∀ x, f x x = 0) →
    ∑ p ∈ z3, f p.1 p.2 = ∑ x : Fin k, ∑ y : Fin k, f x y := fun f hf => by
    rw [show (∑ x, ∑ y, f x y) = ∑ p : Fin k × Fin k, f p.1 p.2 from
     (Fintype.sum_prod_type fun p : Fin k × Fin k => f p.1 p.2).symm]
    refine sum_subset (sV _) fun p _ zm => ?_
    have he : p.1 = p.2 := kO.mp fun h => zm (mF.mpr ⟨mU _, h⟩); rw [he, hf p.2]
   rw [sAD, z2 (fun x y => ⟪u x, v x - v y⟫) (fun _ => by simp),
    z2 (fun x y => ⟪u y, v y - v x⟫) (fun _ => by simp),
    sum_comm (f := fun x y : Fin k => ⟪u y, v y - v x⟫)]
   have ze : ∀ x : Fin k, (∑ y : Fin k, ⟪u x, v x - v y⟫) = ⟪u x, (k : ℝ) • v x - S⟫ := fun x => by
     rw [← iW, sSD, sC, fC, fF, ← Nat.cast_smul_eq_nsmul ℝ]
   simp_rw [ze]; linarith
  have g4 : (k : ℝ) * ((k : ℝ) - 1) * (4 * d) = 2 * (k : ℝ) ^ 2 := by
   rw [zg]; field_simp [z7.ne']; ring
  have z5 : ∑ p ∈ z3, (⟪u p.1, v p.1 - v p.2⟫ + ⟪u p.2, v p.2 - v p.1⟫) =
   2 * (k : ℝ) ^ 2 := lA (by linarith) (by
   have := sL fun p (hp : p ∈ z3) => z6 p.1 p.2 (mF.mp hp).2
   rw [sC, nU, zw, g4] at this; exact this)
  rw [z5, g4, sB]
 have zi := (k6 fun p hp =>
  bN.mpr (z6 p.1 p.2 (mF.mp hp).2)).mp z9 (a, b)
  (mF.mpr ⟨mU _, zF⟩)
 rw [zk a, zk b, iBR, iBR, rI, rI, zh a, zh b, rC (v b) (v a), zg] at zi; have zc := sZ.mp zi
 have h4 : 4 * ((k : ℝ) / (2 * ((k : ℝ) - 1))) = 2 * (k : ℝ) / ((k : ℝ) - 1) := by
  field_simp [z7.ne']; ring
 rw [h4, oP] at zc
 have hm : ⟪v a, v b⟫ * ((k : ℝ) - 1) = -1 := by
  have zo : (1 - ⟪v a, v b⟫ + (1 - ⟪v a, v b⟫) - 2 * (k : ℝ) / ((k : ℝ) - 1)) *
   ((k : ℝ) - 1) = -2 * (⟪v a, v b⟫ * ((k : ℝ) - 1) + 1) := by
   field_simp [z7.ne']; ring
  dsimp only at zc; have hcm : ⟪v b, v a⟫ = ⟪v a, v b⟫ := rC _ _
  have g3 : 1 - ⟪v a, v b⟫ + (1 - ⟪v a, v b⟫) - 2 * (k : ℝ) / ((k : ℝ) - 1) = 0 := by linarith
  rw [g3, zM] at zo; linarith
 have zq : -(1 / ((k : ℝ) - 1)) = (-1) / ((k : ℝ) - 1) := (by ring); rw [zq, eQ z7.ne']; exact hm
private lemma qU {n k : ℕ} (hk : n + 2 ≤ k)
  (v u : Fin k → Euc n) (hv : ∀ a, ‖v a‖ ≤ 1) (hu : ∀ a, ‖u a‖ = 1) {d : ℝ}
  (z3 : ∀ a b : Fin k, a ≠ b → 4 * d ≤ ⟪u a, v a - v b⟫ + ⟪u b, v b - v a⟫) : d ≤ 1 / 2 ∧
  (d = 1 / 2 → (∀ a, ‖v a‖ = 1) ∧ (∀ a, u a = v a) ∧ ∀ a b : Fin k, a ≠ b → ⟪v a, v b⟫ ≤ 0) := by
 let z5 : Fin k → Euc n × ℝ := fun a => (v a, 1)
 have z2 : ¬LinearIndependent ℝ z5 := fun zK => by
  have zN := zK.fintype_card_le_finrank
  rw [fF, Module.finrank_prod, fE, fF, Module.finrank_self] at zN; omega
 rw [kW] at z2
 obtain ⟨c, zD, zv⟩ : ∃ c : Fin k → ℝ, ∑ a, c a • z5 a = 0 ∧ ∃ a, c a ≠ 0 := by
  by_contra zw
  exact z2 fun c hc a => kO.mp fun zI => zw ⟨c, hc, a, zI⟩
 have zT : ∑ a : Fin k, c a • v a = 0 := by simpa [z5, Prod.fst_sum] using cA Prod.fst zD
 have zU : ∑ a : Fin k, c a = 0 := by simpa [z5, Prod.snd_sum] using cA Prod.snd zD
 let I : Finset (Fin k) := univ.filter fun a => 0 < c a
 let J : Finset (Fin k) := univ.filter fun a => c a < 0
 have z4 : Disjoint I J := disjoint_filter.mpr fun _ _ h1 h2 => by linarith
 have zl : ∑ a ∈ I, c a = ∑ b ∈ J, -c b := by
  have z1 : ∑ a : Fin k, c a = (∑ a ∈ I, c a) + ∑ b ∈ J, c b := by
   rw [← Finset.sum_union z4]
   refine (sum_subset (sV _) fun a _ ze => ?_).symm
   simp only [I, J, mem_union, mF, mU, true_and] at ze
   linarith [show ¬0 < c a from fun h => ze (oI h), show ¬c a < 0 from fun h => ze (oR h)]
  rw [zU] at z1; rw [sum_neg_distrib]; linarith
 let T : ℝ := ∑ a ∈ I, c a
 have zk : 0 < T := by
  rcases zv with ⟨a₀, ha0⟩; rcases k7 ha0 with zJ | zO
  · have : 0 < ∑ b ∈ J, -c b := sum_pos (fun b hb => neg_pos.mpr (mF.mp hb).2)
     ⟨a₀, mF.mpr ⟨mU _, zJ⟩⟩
    simp only [T]; linarith
  · exact sum_pos (fun a ha => (mF.mp ha).2) ⟨a₀, mF.mpr ⟨mU _, zO⟩⟩
 have zW : I.Nonempty := Finset.nonempty_of_ne_empty fun he => by simp [T, he] at zk
 let α : Fin k → ℝ := fun a => c a / T
 let β : Fin k → ℝ := fun b => -c b / T
 have hαp : ∀ a ∈ I, 0 < α a := fun a ha => dP (mF.mp ha).2 zk
 have hβp : ∀ b ∈ J, 0 < β b := fun b hb => dP (neg_pos.mpr (mF.mp hb).2) zk
 have hα1 : ∑ a ∈ I, α a = 1 := by simp only [α, ← fD]; exact div_self zk.ne'
 have hβ1 : ∑ b ∈ J, β b = 1 := by simp only [β, ← fD, ← zl]; exact div_self zk.ne'
 let p : Euc n := ∑ a ∈ I, α a • v a
 have zz : ∑ b ∈ J, β b • v b = p := by
  have z1 : ∑ a : Fin k, c a • v a = (∑ a ∈ I, c a • v a) + ∑ b ∈ J, c b • v b := by
   rw [← Finset.sum_union z4]
   refine (sum_subset (sV _) fun a _ ze => ?_).symm
   simp only [I, J, mem_union, mF, mU, true_and] at ze
   have : c a = 0 := by
    by_contra h; rcases k7 h with h1 | h2
    · exact ze (oR h1)
    · exact ze (oI h2)
   simp [this]
  rw [zT] at z1
  have zP : ∑ b ∈ J, (-c b) • v b = ∑ a ∈ I, c a • v a := by
   simp only [neg_smul, sum_neg_distrib]; ext r; have := cA (fun z : Euc n => z r) z1
   simp only [pA, PiLp.neg_apply, pZ] at this ⊢; linarith
  simp only [p, α, β, div_eq_inv_mul, mul_smul, ← smul_sum, zP]
 have zn : 4 * d ≤ (∑ a ∈ I, α a * ⟪u a, v a - p⟫) + ∑ b ∈ J, β b * ⟪u b, v b - p⟫ := by
  have h1 : ∑ a ∈ I, ∑ b ∈ J, α a * β b * (4 * d) ≤
   ∑ a ∈ I, ∑ b ∈ J, α a * β b * (⟪u a, v a - v b⟫ + ⟪u b, v b - v a⟫) :=
   sL fun a ha => sL fun b hb => mL (z3 a b fun he => Finset.disjoint_left.mp z4 ha (he ▸ hb))
     (mP (hαp a ha) (hβp b hb)).le
  have zL : ∑ a ∈ I, ∑ b ∈ J, α a * β b * (4 * d) = 4 * d := by
   calc ∑ a ∈ I, ∑ b ∈ J, α a * β b * (4 * d)
         = (∑ a ∈ I, α a) * (∑ b ∈ J, β b) * (4 * d) := by
          rw [sum_mul, sum_mul]
          exact sG rfl fun a _ => by
           rw [mK, sum_mul]
     _ = 4 * d := by rw [hα1, hβ1]; ring
  have zd : ∑ a ∈ I, ∑ b ∈ J, α a * β b * ⟪u a, v a - v b⟫ =
   ∑ a ∈ I, α a * ⟪u a, v a - p⟫ := sG rfl fun a _ => by
   have : ∑ b ∈ J, α a * β b * ⟪u a, v a - v b⟫ = α a * ⟪u a, ∑ b ∈ J, β b • (v a - v b)⟫ := by
    rw [iW, mK]; exact sG rfl fun b _ => by rw [iSR]; ring
   rw [this]; simp only [smul_sub, sSD, ← sum_smul, hβ1, one_smul, zz]
  have zc : ∑ a ∈ I, ∑ b ∈ J, α a * β b * ⟪u b, v b - v a⟫ = ∑ b ∈ J, β b * ⟪u b, v b - p⟫ := by
   rw [sum_comm]; refine sG rfl fun b _ => ?_
   have : ∑ a ∈ I, α a * β b * ⟪u b, v b - v a⟫ = β b * ⟪u b, ∑ a ∈ I, α a • (v b - v a)⟫ := by
    rw [iW, mK]; exact sG rfl fun a _ => by rw [iSR]; ring
   rw [this]; simp only [smul_sub, sSD, ← sum_smul, hα1, one_smul, p]
  have zG : ∑ a ∈ I, ∑ b ∈ J, α a * β b * (⟪u a, v a - v b⟫ + ⟪u b, v b - v a⟫) =
   (∑ a ∈ I, α a * ⟪u a, v a - p⟫) + ∑ b ∈ J, β b * ⟪u b, v b - p⟫ := by
   simp_rw [mul_add, sAD]; rw [zd, zc]
  linarith
 have z7 : ∀ (S : Finset (Fin k)) (w : Fin k → ℝ),
  (∀ a ∈ S, 0 < w a) → ∑ a ∈ S, w a = 1 → ∑ a ∈ S, w a • v a = p →
  ∑ a ∈ S, w a * ⟪u a, v a - p⟫ ≤ sqrt (1 - ‖p‖ ^ 2) ∧ ‖p‖ ^ 2 ≤ 1 := by
  intro S w zf zp z9
  have za : ∑ a ∈ S, w a * ⟪u a, v a - p⟫ ≤ ∑ a ∈ S, w a * ‖v a - p‖ := sL fun a ha => mL
    (by simpa [hu a] using rN (u a) (v a - p)) (zf a ha).le
  have zj : (∑ a ∈ S, w a * ‖v a - p‖) ^ 2 ≤ ∑ a ∈ S, w a * ‖v a - p‖ ^ 2 := by
   have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun a => sqrt (w a))
    (fun a => sqrt (w a) * ‖v a - p‖)
   have zS : ∑ a ∈ S, sqrt (w a) * (sqrt (w a) * ‖v a - p‖) = ∑ a ∈ S, w a * ‖v a - p‖ :=
    sG rfl fun a ha => by rw [← j0, mS (zf a ha).le]
   have zR : ∑ a ∈ S, sqrt (w a) ^ 2 = 1 := by rw [← zp]; exact sG rfl fun a ha => sS (zf a ha).le
   have zQ : ∑ a ∈ S, (sqrt (w a) * ‖v a - p‖) ^ 2 = ∑ a ∈ S, w a * ‖v a - p‖ ^ 2 :=
    sG rfl fun a ha => by rw [wP, sS (zf a ha).le]
   rw [zS, zR, zQ, oM] at h; exact h
  have hid : ∑ a ∈ S, w a * ‖v a - p‖ ^ 2 = (∑ a ∈ S, w a * ‖v a‖ ^ 2) - ‖p‖ ^ 2 := by
   have h1 : ∀ a, w a * ‖v a - p‖ ^ 2 =
    w a * ‖v a‖ ^ 2 - 2 * ⟪w a • v a, p⟫ + w a * ‖p‖ ^ 2 := fun a => by
    rw [nSR, iSL, cJ]; ring
   simp_rw [h1, sAD, sSD, ← mK, ← sI, z9, rI, ← sum_mul, zp, oM]; ring
  have hwv : ∑ a ∈ S, w a * ‖v a‖ ^ 2 ≤ 1 := by
   rw [← zp]; exact sL fun a ha =>
    mul_le_of_le_one_right (zf a ha).le (by nlinarith only [hv a, nG (v a)])
  have zh : ∑ a ∈ S, w a * ‖v a - p‖ ^ 2 ≤ 1 - ‖p‖ ^ 2 := by linarith
  have zH : ‖p‖ ^ 2 ≤ 1 := by
   have : 0 ≤ ∑ a ∈ S, w a * ‖v a - p‖ ^ 2 := sN fun a ha => mN (zf a ha).le (sQ _); linarith
  exact ⟨lT za (le_sqrt_of_sq_le (lT zj zh)), zH⟩
 have zo := z7 I α hαp hα1 rfl; have zr := z7 J β hβp hβ1 zz
 have zF : sqrt (1 - ‖p‖ ^ 2) ≤ 1 := by
  have hnn : 0 ≤ ‖p‖ ^ 2 := sQ ‖p‖; have zu : 1 - ‖p‖ ^ 2 ≤ 1 := (by linarith)
  exact sqrt_le_one.mpr zu
 refine ⟨by linarith [zo.1, zr.1], fun zi => ?_⟩
 have zb : sqrt (1 - ‖p‖ ^ 2) = 1 := by linarith [zo.1, zr.1]
 have zB : p = 0 := by
  have : 1 - ‖p‖ ^ 2 = 1 := by
   have := cA (· ^ 2) zb; rw [sS (by linarith [zo.2])] at this; linarith
  have h0 : ‖p‖ ^ 2 = 0 := (by linarith); exact eN.mp (sq_eq_zero_iff.mp h0)
 have z8 : ∀ a ∈ I, ‖v a‖ = 1 ∧ u a = v a := fun a ha => by
  have z6 : ∑ x ∈ I, α x * (1 - ⟪u x, v x⟫) = 0 := by
   have h1 : ∑ x ∈ I, α x * ⟪u x, v x - p⟫ = 1 := by linarith [zo.1, zr.1]
   simp only [zB, sub_zero] at h1; simp_rw [mul_sub, mO, sSD, hα1, h1, sB]
  have h0 := (k6 fun x hx => mN (hαp x hx).le (bN.mpr (by
    calc ⟪u x, v x⟫ ≤ ‖u x‖ * ‖v x‖ := rN _ _
      _ ≤ 1 := by rw [hu x, oM]; exact hv x))).mp z6 a ha
  have zg : ⟪u a, v a⟫ = 1 := by
   rcases mul_eq_zero.mp h0 with h1 | h2
   · linarith [hαp a ha]
   · linarith
  have zm : ‖v a‖ = 1 := lA (hv a) (by
   have := rN (u a) (v a); rwa [zg, hu a, oM] at this)
  have zt : ‖u a - v a‖ ^ 2 = 0 := by rw [nSR, hu a, zm, zg]; ring
  exact ⟨zm, sZ.mp (eN.mp (eZ zt))⟩
 have z0 : ∀ x : Fin k, ‖v x‖ = 1 ∧ u x = v x := fun x => by
  by_cases zx : x ∈ I
  · exact z8 x zx
  · have zq : 2 ≤ ∑ a ∈ I, α a * (⟪u x, v x - v a⟫ + ⟪u a, v a - v x⟫) := by
     rw [show (2 : ℝ) = ∑ a ∈ I, α a * 2 by rw [← sum_mul, hα1, oM]]
     refine sL fun a ha => mL ?_ (hαp a ha).le
     have := z3 x a (fun he => zx (he ▸ ha)); rw [zi] at this; linarith
    have zC : ∑ a ∈ I, α a * (⟪u x, v x - v a⟫ + ⟪u a, v a - v x⟫) = ⟪u x, v x⟫ + 1 := by
     have h1 : ∀ a ∈ I, α a * (⟪u x, v x - v a⟫ + ⟪u a, v a - v x⟫) =
      α a * (⟪u x, v x⟫ + 1) - ⟪u x, α a • v a⟫ - ⟪α a • v a, v x⟫ := fun a ha => by
      rcases z8 a ha with ⟨zm, zE⟩; rw [zE, iBR, iBR, rI, zm, iSR, iSL, cJ]; ring
     rw [sG rfl h1, sSD, sSD, ← sum_mul, hα1, oM, ← iW, ← sI]
     change ⟪u x, v x⟫ + 1 - ⟪u x, p⟫ - ⟪p, v x⟫ = _
     rw [zB, inner_zero_right, inner_zero_left]; ring
    have zg : ⟪u x, v x⟫ = 1 := lA (by calc ⟪u x, v x⟫ ≤ ‖u x‖ * ‖v x‖ := rN _ _
          _ ≤ 1 := by rw [hu x, oM]; exact hv x) (by linarith)
    have zy : ‖v x‖ = 1 := lA (hv x) (by
     have := rN (u x) (v x); rwa [zg, hu x, oM] at this)
    have zt : ‖u x - v x‖ ^ 2 = 0 := by rw [nSR, hu x, zy, zg]; ring
    exact ⟨zy, sZ.mp (eN.mp (eZ zt))⟩
 refine ⟨fun x => (z0 x).1, fun x => (z0 x).2, fun a b zV => ?_⟩
 have hp' := z3 a b zV
 rw [zi, (z0 a).2, (z0 b).2, iBR, iBR, rI, rI, (z0 a).1, (z0 b).1, oP, rC (v b) (v a)] at hp'
 have h2 : 4 * (1 / 2 : ℝ) - 2 = 0 := (by norm_num); have hcm : ⟪v b, v a⟫ = ⟪v a, v b⟫ := rC _ _
 linarith [hp']
private lemma q0y {n : ℕ} : ∀ {k : ℕ} (v : Fin k → Euc n),
  (∀ a, ‖v a‖ = 1) → (∀ a b, a ≠ b → ⟪v a, v b⟫ ≤ 0) → k ≤ 2 * n ∧
  (k = 2 * n → ∃ e : Fin n → Euc n, Orthonormal ℝ e ∧
  sR v = {x | ∃ r : Fin n, x = e r ∨ x = -e r}) := by
 induction n with
 | zero =>
  intro k v hv _
  have zu : k = 0 := by
   by_contra zm
   have h1 := hv ⟨0, Nat.pos_of_ne_zero zm⟩
   have h0 : v ⟨0, Nat.pos_of_ne_zero zm⟩ = 0 := Subsingleton.elim _ _
   rw [h0, norm_zero] at h1; norm_num at h1
  subst zu
  exact ⟨kP, fun _ => ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
   by ext x; simp⟩⟩
 | succ m ih =>
  intro k v hv zb
  by_cases zu : k = 0
  · subst zu; exact ⟨by omega, fun h => by omega⟩
  let a₀ : Fin k := ⟨0, Nat.pos_of_ne_zero zu⟩
  let e0 : Euc (m + 1) := v a₀
  have he0 : ‖e0‖ = 1 := hv a₀
  let zt : Finset (Fin k) := (univ.erase a₀).filter fun a => v a = -e0
  let zc : Finset (Fin k) := (univ.erase a₀).filter fun a => v a ≠ -e0
  have zv : zt.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
   by_contra zW
   have h1 := zb a b zW; rw [(mF.mp ha).2, (mF.mp hb).2, iNL, iNR, neg_neg, rI, he0] at h1
   norm_num at h1
  have zI : zt.card + zc.card = k - 1 := by
   simpa [zt, zc, cE (mU a₀)] using
    k1 (s := univ.erase a₀) (fun a => v a = -e0)
  let W : Submodule ℝ (Euc (m + 1)) := (span ℝ ({e0} : Set (Euc (m + 1))))ᗮ
  have zq : Module.finrank ℝ W = m := by
   have zn := Submodule.finrank_add_finrank_orthogonal (span ℝ ({e0} : Set (Euc (m + 1))))
   have h1 : Module.finrank ℝ (span ℝ ({e0} : Set (Euc (m + 1)))) = 1 :=
    finrank_span_singleton (fun h0 => by rw [h0, norm_zero] at he0; norm_num at he0)
   rw [h1, fE, fF] at zn; change 1 + Module.finrank ℝ W = _ at zn; omega
  let bW : OrthonormalBasis (Fin m) ℝ W := (stdOrthonormalBasis ℝ W).reindex
   (k8 (by rw [fF]; exact zq))
  let eb : Fin m → Euc (m + 1) := fun r => (bW r).1
  have ze : Orthonormal ℝ eb := ⟨fun r => by
    change ‖(bW r : Euc (m + 1))‖ = 1; rw [Submodule.norm_coe]; exact bW.orthonormal.1 r,
    fun r1 r2 hr => by simpa [eb] using bW.orthonormal.2 hr⟩
  have zf : ∀ r : Fin m, ⟪e0, eb r⟫ = 0 := fun r =>
   (j1.mp (bW r).2)
  have z4 : ∀ x y : Euc (m + 1), ⟪e0, x⟫ = 0 → ⟪e0, y⟫ = 0 →
   ⟪qG (fun r => ⟪eb r, x⟫), qG (fun r => ⟪eb r, y⟫)⟫ = ⟪x, y⟫ := by
   intro x y hx hy; have zN : x ∈ W := j1.mpr hx
   have zL : y ∈ W := j1.mpr hy
   have := bW.sum_inner_mul_inner ⟨x, zN⟩ ⟨y, zL⟩; rw [qh]; simpa [eb, rC x] using this
  let z2 : Fin zc.card ≃ {a // a ∈ zc} := (k8 (Fintype.card_coe zc)).symm
  let pr : Fin zc.card → Euc (m + 1) := fun i =>
   let a := (z2 i).1
   v a - ⟪e0, v a⟫ • e0
  have z6 : ∀ i, 0 < ‖pr i‖ := fun i => by
   refine nP.mpr fun h0 => ?_
   let a := (z2 i).1
   have zk := (z2 i).2; have zx : v a = ⟪e0, v a⟫ • e0 := sZ.mp h0
   have zy : |⟪e0, v a⟫| = 1 := by
    have h1 := cA norm zx; rw [hv a, nS, he0, mO, nA] at h1; exact h1.symm
   have zR : ⟪e0, v a⟫ ≤ 0 := zb a₀ a (nR (mF.mp zk).1).symm
   have zw : ⟪e0, v a⟫ = -1 := by rcases abs_cases ⟪e0, v a⟫ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
   rw [zw, neg_one_smul] at zx; exact (mF.mp zk).2 zx
  have z7 : ∀ i, ⟪e0, pr i⟫ = 0 := fun i => by simp only [pr, iBR, iSR, rI, he0]; ring
  let w : Fin zc.card → Euc m := fun i => (1 / ‖pr i‖) • qG (fun r => ⟪eb r, pr i⟫)
  have zO : ∀ i, ‖w i‖ = 1 := fun i => by
   have zy : ‖qG (fun r => ⟪eb r, pr i⟫)‖ ^ 2 = ‖pr i‖ ^ 2 := by
    rw [← rI, z4 _ _ (z7 i) (z7 i), rI]
   have hn' : ‖qG (fun r => ⟪eb r, pr i⟫)‖ = ‖pr i‖ :=
    (sq_eq_sq₀ (nG _) (z6 i).le).mp zy
   simp only [w, nS, nA, aP (oD.mpr (z6 i)), hn', oC (z6 i).ne']
  have zi : ∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 0 := fun i j zC => by
   simp only [w, iSL, iSR, cJ, z4 _ _ (z7 i) (z7 j)]
   have zm : (z2 i).1 ≠ (z2 j).1 := fun h => zC (z2.injective (Subtype.ext h))
   have zV : ⟪e0, v (z2 i).1⟫ ≤ 0 := zb a₀ _ (nR (mF.mp (z2 i).2).1).symm
   have zU : ⟪e0, v (z2 j).1⟫ ≤ 0 := zb a₀ _ (nR (mF.mp (z2 j).2).1).symm
   have zj : ⟪pr i, pr j⟫ = ⟪v (z2 i).1, v (z2 j).1⟫ - ⟪e0, v (z2 i).1⟫ * ⟪e0, v (z2 j).1⟫ := by
    simp only [pr, iBL, iBR, iSL, iSR, cJ, rI, he0, rC (v (z2 i).1) e0]; ring
   have zS : ⟪pr i, pr j⟫ ≤ 0 := by
    rw [zj]; linarith [zb _ _ zm, kS zV zU]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
     (mul_nonpos_of_nonneg_of_nonpos (by positivity) zS)
  have zD := ih w zO zi; have zB : k ≤ 2 * (m + 1) := (by have := zD.1; omega)
  refine ⟨zB, fun zT => ?_⟩
  have zr : zt.card = 1 := by have := zD.1; omega
  have zl : zc.card = 2 * m := (by omega); rcases kV.mp zr with ⟨aneg, zp⟩
  have za : v aneg = -e0 := (mF.mp (show aneg ∈ zt by rw [zp]; exact mem_singleton_self aneg)).2
  have z5 : ∀ i : Fin zc.card, ⟪e0, v (z2 i).1⟫ = 0 := fun i => by
   have zk := (z2 i).2; have h1 : ⟪e0, v (z2 i).1⟫ ≤ 0 := zb a₀ _ (nR (mF.mp zk).1).symm
   have zg : aneg ≠ (z2 i).1 := fun h => (mF.mp zk).2 (h ▸ za); have h2 := zb aneg _ zg
   rw [za, iNL] at h2; linarith
  rcases zD.2 zl with ⟨em_b, zd, z8⟩
  let z0 : Euc m → Euc (m + 1) := fun z => ∑ r : Fin m, z r • eb r
  have z9 : ∀ z₁ z₂ : Euc m, ⟪z0 z₁, z0 z₂⟫ = ⟪z₁, z₂⟫ := fun z₁ z₂ => by
   simp only [z0, sI, iW, iSL, iSR, cJ]; rw [qh]
   refine sG rfl fun r1 _ => ?_
   rw [sum_eq_single r1]
   · rw [rI, ze.1 r1]; ring
   · intro r2 _ hr; rw [ze.2 hr]; ring
   · simp
  have z3 : ∀ i : Fin zc.card, z0 (w i) = v (z2 i).1 := fun i => by
   have zh : pr i = v (z2 i).1 := (by simp [pr, z5 i]); have zQ : ‖pr i‖ = 1 := (by rw [zh, hv _])
   have zG : v (z2 i).1 ∈ W := j1.mpr (z5 i)
   have zH := cA Subtype.val (bW.sum_repr ⟨v (z2 i).1, zG⟩)
   rw [AddSubmonoidClass.coe_finsetSum] at zH
   refine Eq.trans (sG rfl fun r _ => ?_) zH
   have zP : (1 / ‖pr i‖) • pr i = v (z2 i).1 := by rw [zQ, zh]; simp
   have zE : ∀ hw : (1 / ‖pr i‖) • pr i ∈ W,
    (bW.repr ⟨(1 / ‖pr i‖) • pr i, hw⟩) r = (bW.repr ⟨v (z2 i).1, zG⟩) r :=
    fun _ => cA (fun z : W => (bW.repr z) r) (Subtype.ext zP)
   simp only [w, eb, zh, hv, one_div, inv_one, one_smul, qn]
   rw [show ⟪(bW r : Euc (m + 1)), v (z2 i).1⟫ = ⟪bW r, ⟨v (z2 i).1, zG⟩⟫ from rfl,
    ← bW.repr_apply_apply]; rfl
  let z1 : Fin (m + 1) → Euc (m + 1) := Fin.cons e0 fun r => z0 (em_b r)
  have zo : Orthonormal ℝ z1 := by
   refine ⟨fun i => ?_, fun {i j} zC => ?_⟩
   · refine Fin.cases he0 (fun r => ?_) i
     have zy : ‖z0 (em_b r)‖ ^ 2 = 1 := by rw [← rI, z9, rI, zd.1 r, oP]
     simpa [z1] using (sq_eq_one_iff.mp zy).resolve_right (by linarith [nG (z0 (em_b r))])
   · revert zC
     refine Fin.cases (Fin.cases (fun h => (h rfl).elim) (fun s _ => ?_) j)
      (fun r => Fin.cases (fun _ => ?_) (fun s zm => ?_) j) i
     · simp only [z1, Fin.cons_zero, Fin.cons_succ, z0, iW, iSR, zf, m0, Finset.sum_const_zero]
     · simp only [z1, Fin.cons_zero, Fin.cons_succ]; rw [rC]
       simp only [z0, iW, iSR, zf, m0, Finset.sum_const_zero]
     · simp only [z1, Fin.cons_succ, z9]; exact zd.2 fun h => zm (cA Fin.succ h)
  refine ⟨z1, zo, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl⟩
    by_cases zK : a = a₀
    · exact ⟨0, oI (by simp [z1, zK, e0])⟩
    · by_cases zJ : v a = -e0
      · exact ⟨0, oR (by simp [z1, zJ])⟩
      · have zk : a ∈ zc := mF.mpr ⟨eE.mpr ⟨zK, mU a⟩, zJ⟩
        let i : Fin zc.card := z2.symm ⟨a, zk⟩
        have zF : w i ∈ sR w := ⟨i, rfl⟩; rw [z8] at zF; rcases zF with ⟨r, hr | hr⟩
        · refine ⟨r.succ, oI ?_⟩
          have := cA z0 hr; rw [z3 i] at this; simpa [i, z1] using this
        · refine ⟨r.succ, oR ?_⟩
          have := cA z0 hr
          have zz : z0 (-em_b r) = -z0 (em_b r) := by simp [z0, neg_smul, sum_neg_distrib]
          rw [z3 i, zz] at this; simpa [i, z1] using this
  · rintro ⟨r, rfl | rfl⟩
    · refine Fin.cases ⟨a₀, rfl⟩ (fun s => ?_) r
      have hm' : em_b s ∈ sR w := by rw [z8]; exact ⟨s, oI rfl⟩
      rcases hm' with ⟨i, hi⟩; exact ⟨(z2 i).1, by rw [← z3 i, hi]; rfl⟩
    · refine Fin.cases ⟨aneg, za⟩ (fun s => ?_) r
      have hm' : -em_b s ∈ sR w := by rw [z8]; exact ⟨s, oR rfl⟩
      rcases hm' with ⟨i, hi⟩
      refine ⟨(z2 i).1, ?_⟩
      rw [← z3 i, hi]; simp [z1, z0, neg_smul, sum_neg_distrib]
private lemma q0U {n : ℕ} (hn : 2 ≤ n) : iU (sX n) ∧ jammingDepth (sX n) (2 * n) = 1 / 2 := by
 let e : Fin n → Euc n := fun r => eS r (1 : ℝ)
 let v : Fin (2 * n) → Euc n := fun a => if h : a.1 < n then e ⟨a.1, h⟩ else -e ⟨a.1 - n, by omega⟩
 have zg : sR v = {x : Euc n | ∃ r : Fin n, x = e r ∨ x = -e r} := by
  ext x; constructor
  · rintro ⟨a, rfl⟩; simp only [v]; split_ifs with h
    · exact ⟨⟨a.1, h⟩, oI rfl⟩
    · exact ⟨⟨a.1 - n, by omega⟩, oR rfl⟩
  · rintro ⟨r, rfl | rfl⟩
    · exact ⟨⟨r.1, by omega⟩, by simp [v, r.2]⟩
    · refine ⟨⟨r.1 + n, by omega⟩, ?_⟩
      have zy : ¬r.1 + n < n := (by omega); simp [v, zy]
 have z0 : sX n = cH (sR v) := by unfold sX standardCrossPolytope; rw [zg]
 have zc : ∀ a, ‖v a‖ = 1 := fun a => by simp only [v]; split_ifs <;> simp [e]
 have z6 : span ℝ (sR fun a : Fin (2 * n) => v a - v ⟨0, by omega⟩) = ⊤ := by
  refine top_unique fun x _ => ?_
  have za : ∀ r : Fin n, e r ∈
   span ℝ (sR fun a : Fin (2 * n) => v a - v ⟨0, by omega⟩) := fun r => by
   have z5 : v ⟨0, by omega⟩ = e ⟨0, by omega⟩ := by simp [v, show 0 < n by omega]
   have z9 : (-2 : ℝ) • e ⟨0, by omega⟩ ∈
    span ℝ (sR fun a : Fin (2 * n) => v a - v ⟨0, by omega⟩) := by
    have hm : v ⟨n, by omega⟩ - v ⟨0, by omega⟩ ∈
     span ℝ (sR fun a : Fin (2 * n) => v a - v ⟨0, by omega⟩) :=
     j2 ⟨⟨n, by omega⟩, rfl⟩
    have hvn' : v ⟨n, by omega⟩ = -e ⟨0, by omega⟩ := by simp [v]
    rw [hvn', z5, show -e ⟨0, by omega⟩ - e ⟨0, by omega⟩ = (-2 : ℝ) • e ⟨0, by omega⟩ by
     rw [neg_smul, two_smul]; abel] at hm
    have z5 : v ⟨0, by omega⟩ = e ⟨0, by omega⟩ := by simp [v, show 0 < n by omega]
    simpa [z5] using hm
   have zB : e ⟨0, by omega⟩ ∈
    span ℝ (sR fun a : Fin (2 * n) => v a - v ⟨0, by omega⟩) := by
    have h1 := Submodule.smul_mem _ (-(1 / 2) : ℝ) z9
    rwa [smul_smul, show (-(1 / 2) : ℝ) * -2 = 1 by norm_num, one_smul] at h1
   have zt : v ⟨r.1, by omega⟩ - v ⟨0, by omega⟩ ∈
    span ℝ (sR fun a : Fin (2 * n) => v a - v ⟨0, by omega⟩) :=
    j2 ⟨⟨r.1, by omega⟩, rfl⟩
   have zd : v ⟨r.1, by omega⟩ = e r := (by simp [v, r.2]); rw [zd, z5] at zt
   have hvr' : e r - v ⟨0, by omega⟩ ∈
    span ℝ (sR fun a => v a - v ⟨0, by omega⟩) :=
    j2 ⟨⟨r.1, by omega⟩, by simp [v, r.2]⟩
   have ze := Submodule.add_mem _ hvr' zB
   have zi : e r - v ⟨0, by omega⟩ + e ⟨0, by omega⟩ = e r := by
    have z5 : v ⟨0, by omega⟩ = e ⟨0, by omega⟩ := by simp [v, show 0 < n by omega]
    rw [z5, sub_add_cancel]
   rwa [zi] at ze
  have hx : x = ∑ r : Fin n, x r • e r := by ext r; simp [e, Pi.single_apply]
  rw [hx]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (za r)
 have zh : (interior (sX n)).Nonempty := by rw [z0]; exact qv (by omega) v z6
 have z4 : iP (sX n) := ⟨⟨univ.image v, by rw [z0]; simp⟩, zh⟩
 have z2 : sX n ⊆ cB 0 1 := by rw [z0]; exact cM (by rintro _ ⟨a, rfl⟩; simp [zc a]) (cK 0 1)
 have zb : iM (sX n) := by
  refine ⟨⟨0, z2⟩, fun c r zo => ?_⟩
  have hp : e ⟨0, by omega⟩ ∈ sX n := sCH _ ⟨⟨0, by omega⟩, oI rfl⟩
  have hm : -e ⟨0, by omega⟩ ∈ sX n := sCH _ ⟨⟨0, by omega⟩, oR rfl⟩
  have d1 : ‖e ⟨0, by omega⟩ - c‖ ≤ r := mCB.mp (zo hp)
  have d2 : ‖-e ⟨0, by omega⟩ - c‖ ≤ r := mCB.mp (zo hm)
  have h2 : (2 : ℝ) ≤ ‖e ⟨0, by omega⟩ - c‖ + ‖-e ⟨0, by omega⟩ - c‖ := by
   have he : (2 : ℝ) • e ⟨0, by omega⟩ = (e ⟨0, by omega⟩ - c) - (-e ⟨0, by omega⟩ - c) := by
    rw [two_smul]; abel
   have zx : ‖(2 : ℝ) • e ⟨0, by omega⟩‖ = 2 := by rw [nS, nA]; simp [e]
   rw [← zx, he]; exact norm_sub_le _ _
  linarith
 have hB := q1 z4
 have zz : ∀ x ∈ sX n, ∑ r : Fin n, |x r| ≤ 1 := fun x hx => by
  rw [z0] at hx
  refine cM (s := sR v) (t := {y : Euc n | ∑ r : Fin n, |y r| ≤ 1}) (by
   rintro _ ⟨a, rfl⟩; change ∑ r, |v a r| ≤ 1; simp only [v]; split_ifs with h
   · simp [e, abs_ite]
   · simp [e, abs_ite])
   (fun x1 g1 x2 g2 s t hs ht hst => by
    have : ∑ r, |x1 r| ≤ 1 := g1; have : ∑ r, |x2 r| ≤ 1 := g2
    change ∑ r, |s * x1 r + t * x2 r| ≤ 1
    calc ∑ r : Fin n, |s * x1 r + t * x2 r|
          ≤ ∑ r : Fin n, (s * |x1 r| + t * |x2 r|) := sL fun r _ =>
           lT (abs_add_le _ _) (by
            rw [kD, kD, aG hs, aG ht])
      _ = s * (∑ r, |x1 r|) + t * (∑ r, |x2 r|) := by
          rw [sAD, ← mK, ← mK]
      _ ≤ s * 1 + t * 1 := add_le_add (mL g1 hs)
          (mL g2 ht)
      _ = 1 := by linarith) hx
 have z1 : ∀ a : Fin (2 * n), supportHeight (sX n) (v a) = 1 := fun a => lA
   ((qa hB.1 ⟨v a, z0 ▸ sCH _ ⟨a, rfl⟩⟩ (v a) 1).mpr fun x hx => by
     calc ⟪v a, x⟫ ≤ ‖v a‖ * ‖x‖ := rN _ _
       _ ≤ 1 := by rw [zc a, oM]; simpa [mCB] using z2 hx)
   (by have := q4 hB.1 (v a) (by rw [z0]; exact sCH _ ⟨a, rfl⟩)
       rwa [rI, zc a, oP] at this)
 have zf : Pairwise fun a b : Fin (2 * n) => Disjoint (solidCap (sX n) (v a) (1 / 2))
   (solidCap (sX n) (v b) (1 / 2)) := fun a b zp => by
  refine dJ.mpr fun x zm zq => ?_
  have ga := zm.2; rw [z1 a] at ga; have gb := zq.2; rw [z1 b] at gb
  have z3 : ∀ c : Fin (2 * n), ⟪v c, x⟫ =
   if h : c.1 < n then x ⟨c.1, h⟩ else -x ⟨c.1 - n, by omega⟩ := fun c => by
   simp only [v]; split_ifs with h <;> rw [qh] <;> simp [e]
  rw [z3 a] at ga; rw [z3 b] at gb
  let ra : Fin n := if h : a.1 < n then ⟨a.1, h⟩ else ⟨a.1 - n, by omega⟩
  let rb : Fin n := if h : b.1 < n then ⟨b.1, h⟩ else ⟨b.1 - n, by omega⟩
  by_cases hr : ra = rb
  · simp only [ra, rb] at hr
    split_ifs at ga gb hr with ha hb hb
    · exact zp (Fin.ext (by simpa using cA Fin.val hr))
    · have : (⟨a.1, ha⟩ : Fin n) = ⟨b.1 - n, by omega⟩ := hr; rw [← this] at gb; linarith
    · have : (⟨a.1 - n, by omega⟩ : Fin n) = ⟨b.1, hb⟩ := hr; rw [this] at ga; linarith
    · have := cA Fin.val hr; exact zp (Fin.ext (by dsimp only at this; omega))
  · have zl : 1 / 2 < |x ra| := by
     simp only [ra]; split_ifs at ga ⊢ with ha
     · exact lL (by linarith) (le_abs_self _)
     · exact lL (by linarith) (neg_le_abs _)
    have zj : 1 / 2 < |x rb| := by
     simp only [rb]; split_ifs at gb ⊢ with hb
     · exact lL (by linarith) (le_abs_self _)
     · exact lL (by linarith) (neg_le_abs _)
    have z7 : |x ra| + |x rb| ≤ ∑ r : Fin n, |x r| := by
     have zw : |x ra| + |x rb| = ∑ r ∈ ({ra, rb} : Finset (Fin n)), |x r| :=
      (sK (f := fun r => |x r|) hr).symm
     rw [zw]; exact sO (sV _) fun _ _ _ => aN _
    linarith [zz x zm.1]
 have zn : 1 / 2 ≤ jammingDepth (sX n) (2 * n) := qe (by omega) hB.1
    (((tA1 hn hB).2.1 (2 * n) v (1 / 2) (by omega)).mpr ⟨by norm_num, zc, zf⟩)
 have zv : jammingDepth (sX n) (2 * n) ≤ 1 / 2 := by
  rcases (tA1 hn hB).2.2.1 _ (by omega)
    (lL (by norm_num) zn) with ⟨u, zk⟩
  rcases qJ hn (by omega) hB z2 zk with ⟨w, zr, zu, _, z8⟩; exact (qU (by omega) w u zr zu z8).1
 exact ⟨⟨z4, zb⟩, lA zv zn⟩
private lemma q10 : iU uT ∧ jammingDepth uT 3 = 3 / 4 := by
 let v : Fin 5 → Euc 3 := fun i => qG (match i with
  | 0 => ![1, 0, 0]
  | 1 => ![-1 / 2, sqrt 3 / 2, 0]
  | 2 => ![-1 / 2, -(sqrt 3 / 2), 0]
  | 3 => ![0, 0, 1]
  | 4 => ![0, 0, -1])
 have zf : uT = cH (sR v) := rfl
 have zh : ∀ i, ‖v i‖ = 1 := fun i => by
  have zo : ‖v i‖ ^ 2 = 1 := by
   rw [q9, f3]
   fin_cases i <;> simp [v, vP, sS (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num
  exact qN1 (nG (v i)) zo
 have z5 : span ℝ (sR fun i : Fin 5 => v i - v 0) = ⊤ := by
  let S := span ℝ (sR fun i : Fin 5 => v i - v 0)
  have z2 : ∀ i : Fin 5, v i - v 0 ∈ S := fun i => j2 ⟨i, rfl⟩
  have zj : qG ![0, 0, 1] ∈ S := by
   have : (1 / 2 : ℝ) • ((v 3 - v 0) - (v 4 - v 0)) = qG ![0, 0, 1] := by
    ext r; fin_cases r
    · simp [v]
    · simp [v]
    · simp [v]; norm_num
   rw [← this]; exact S.smul_mem _ (S.sub_mem (z2 3) (z2 4))
  have zq : qG ![1, 0, 0] ∈ S := by
   have : -(v 3 - v 0 - qG ![0, 0, 1]) = qG ![1, 0, 0] := by ext r; fin_cases r <;> simp [v]
   rw [← this]; exact S.neg_mem (S.sub_mem (z2 3) zj)
  have zp : qG ![0, 1, 0] ∈ S := by
   have zc : (sqrt (3 : ℝ)) ≠ 0 := (rP.mpr (by norm_num)).ne'
   have : (1 / sqrt 3) • ((v 1 - v 0) - (v 2 - v 0)) = qG ![0, 1, 0] := by
    ext r; fin_cases r
    · simp [v]
    · simp [v, zc]
    · simp [v]
   rw [← this]; exact S.smul_mem _ (S.sub_mem (z2 1) (z2 2))
  refine top_unique fun x _ => ?_
  have hx : x = x 0 • qG ![1, 0, 0] + x 1 • qG ![0, 1, 0] + x 2 • qG ![0, 0, 1] := by
   ext r; fin_cases r <;> simp
  rw [hx]; exact S.add_mem (S.add_mem (S.smul_mem _ zq) (S.smul_mem _ zp)) (S.smul_mem _ zj)
 have zd : (interior uT).Nonempty := qv (by norm_num) v z5
 have z3 : iP uT := ⟨⟨univ.image v, by rw [zf]; simp⟩, zd⟩
 have z1 : uT ⊆ cB 0 1 := cM (by rintro _ ⟨i, rfl⟩; rw [mCB, dZ]; exact (zh i).le)
  (cK 0 1)
 have z7 : iM uT := by
  refine ⟨⟨0, z1⟩, fun c r zk => ?_⟩
  have d1 : ‖v 3 - c‖ ≤ r := mCB.mp (zk (sCH _ ⟨3, rfl⟩))
  have d2 : ‖v 4 - c‖ ≤ r := mCB.mp (zk (sCH _ ⟨4, rfl⟩))
  have h2 : (2 : ℝ) ≤ ‖v 3 - c‖ + ‖v 4 - c‖ := by
   have : ‖(v 3 - c) - (v 4 - c)‖ = 2 := by
    have zo : ‖(v 3 - c) - (v 4 - c)‖ ^ 2 = 4 := by
     rw [show (v 3 - c) - (v 4 - c) = v 3 - v 4 by abel, q9, f3]; simp [v]; norm_num
    nlinarith only [zo, nG ((v 3 - c) - (v 4 - c))]
   rw [← this]; exact norm_sub_le _ _
  linarith
 have hB := q1 z3
 let u : Fin 3 → Euc 3 := fun a => v ⟨a.1, by omega⟩
 have za : ∀ a, ‖u a‖ = 1 := fun a => zh _
 have z0 : ∀ a, supportHeight uT (u a) = 1 := fun a => lA
   ((qa hB.1 ⟨v 0, sCH _ ⟨0, rfl⟩⟩ (u a) 1).mpr fun x hx => by
    calc ⟪u a, x⟫ ≤ ‖u a‖ * ‖x‖ := rN _ _
      _ ≤ 1 := by rw [za a, oM]; simpa [mCB] using z1 hx)
   (by have h := q4 hB.1 (u a) (sCH _ ⟨⟨a.1, by omega⟩, rfl⟩)
       change ⟪u a, u a⟫ ≤ _ at h
       rwa [rI, za a, oP] at h)
 have zb : Pairwise fun a b : Fin 3 => Disjoint (solidCap uT (u a) (3 / 4))
   (solidCap uT (u b) (3 / 4)) := fun a b zr => by
  have z4 : ∀ i : Fin 5, ⟪u a, v i⟫ + ⟪u b, v i⟫ ≤ 1 / 2 := fun i => by
   simp only [u, qh, f3]
   have zc : sqrt (3 : ℝ) / 2 * (sqrt 3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, mS (by norm_num)]; norm_num
   fin_cases a <;> fin_cases b <;> first | (exfalso; exact zr rfl) |
    (fin_cases i <;> simp [v, zc] <;> norm_num)
  have z9 : ∀ x ∈ uT, ⟪u a, x⟫ + ⟪u b, x⟫ ≤ 1 / 2 := fun x hx =>
   cM (s := sR v) (t := {y | ⟪u a, y⟫ + ⟪u b, y⟫ ≤ 1 / 2}) (by rintro _ ⟨i, rfl⟩; exact z4 i)
    (fun x1 g1 x2 g2 s t hs ht hst => by
     change ⟪u a, s • x1 + t • x2⟫ + ⟪u b, s • x1 + t • x2⟫ ≤ 1 / 2; simp only [iAR, iSR]
     have hc1 : (s + t) * (1 / 2 : ℝ) = 1 / 2 := by rw [hst, oM]
     linarith only [hc1, mR g1 hs, mR g2 ht]) hx
  refine dJ.mpr fun x zg zl => ?_
  have ga := zg.2; rw [z0 a] at ga; have gb := zl.2; rw [z0 b] at gb; linarith [z9 x zg.1]
 have z8 := ((tA1 (n := 3) (by norm_num) hB).2.1 3 u
   (3 / 4) (by norm_num)).mpr ⟨by norm_num, za, zb⟩
 have zi : 3 / 4 ≤ jammingDepth uT 3 := qe (by norm_num) hB.1 z8
 have zn : jammingDepth uT 3 ≤ 3 / 4 := by
  rcases (tA1 (by norm_num) hB).2.2.1 3 (by norm_num)
    (lL (by norm_num) zi) with ⟨u', ze⟩
  rcases qJ (by norm_num) (by norm_num) hB z1 ze with
    ⟨w, zm, hun', _, z6⟩
  have := (qX (by norm_num) w u' zm hun' z6).1; push_cast at this; linarith
 exact ⟨⟨z3, z7⟩, lA zn zi⟩
/-- **Theorem 12**: Exact simplex and Radon-Rankin cross-polytope spectrum and rigidity. -/
theorem extremal_depth_spectrum_and_rigidity {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
      extremalDepth n k = (k : ℝ) / (2 * ((k : ℝ) - 1))) ∧
    (∀ (P : Set (Euc n)) (V : Finset (Euc n)),
      IsUnitCircumradiusPolytope P → P = convexHull ℝ (V : Set (Euc n)) → V.card = n + 1 →
      jammingDepth P (n + 1) = ((n : ℝ) + 1) / (2 * (n : ℝ)) →
      ∃ c : Euc n, IsRegularUnitSimplex ((fun x => x - c) '' P)) ∧
    IsUnitCircumradiusPolytope (standardCrossPolytope n) ∧
    jammingDepth (standardCrossPolytope n) (2 * n) = 1 / 2 ∧
    (∀ k : ℕ, n + 2 ≤ k → k ≤ 2 * n → extremalDepth n k = 1 / 2) ∧
    (∀ (P : Set (Euc n)) (V : Finset (Euc n)),
      IsUnitCircumradiusPolytope P → P = convexHull ℝ (V : Set (Euc n)) → V.card = 2 * n →
      jammingDepth P (2 * n) = 1 / 2 → IsRegularUnitCrossPolytope P) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 2 * n + 1 ≤ k → extremalDepth n k ≤ 1 / 2 - ε) ∧
    IsUnitCircumradiusPolytope unitTriangularBipyramid ∧
    jammingDepth unitTriangularBipyramid 3 = 3 / 4 ∧
    jammingDepth regularTetrahedron 4 = 2 / 3 ∧
    jammingDepth unitCube 4 = 2 / 3 := by
 have zl : ∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
  extremalDepth n k = (k : ℝ) / (2 * ((k : ℝ) - 1)) := fun k ze zD => by
  have zm : (0 : ℝ) < (k : ℝ) - 1 := by
   have : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast ze); linarith
  let D : ℝ := (k : ℝ) / (2 * ((k : ℝ) - 1))
  have zN : 0 < D := by simp only [D]; positivity
  have zt : ∀ K : Set (Euc n), iB K → (∃ c, K ⊆ cB c 1) → jammingDepth K k ≤ D := by
   intro K hB ⟨c, z4⟩
   by_cases hp : 0 < jammingDepth K k
   · rcases (tA1 hn hB).2.2.1 (k := k) ze hp with ⟨u, z0⟩
     rcases qJ hn ze hB z4 z0 with ⟨v, z5, zp, _, z1⟩; exact (qX ze v u z5 zp z1).1
   · linarith
  have zv : extremalDepth n k ≤ D := by
   rcases (ePE hn ze).2.2.1 with ⟨P, _, _, _, hP, z3, _⟩; rw [← z3]; exact zt P (q1 hP.1) hP.2.1
  rcases q0q (by omega) zD with ⟨v, z5, zg⟩
  have zw : ∀ a b : Fin k, a ≠ b → D ≤ qt v (v a) (v b) := fun a b zb => by
   have zK : ∀ x : Fin k, q2 v (v x) = 1 := fun x => by
    rcases q5 (by omega) v (v x) with ⟨_, zP, j, hj⟩
    refine lA ?_ (by have := zP x; rwa [rI, z5 x, oP] at this)
    rw [← hj]
    calc ⟪v x, v j⟫ ≤ ‖v x‖ * ‖v j‖ := rN _ _
      _ = 1 := by rw [z5 x, z5 j, oM]
   refine lT ?_ (sU (iI.image (qD (by omega) v (v a) (v b))).bddAbove
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
   refine (ql (by omega) v (v a) (v b) (1 / 2) D).mpr fun i => ?_
   rw [zK a, zK b]
   by_cases zF : i = a
   · subst zF; rw [rI, z5 i, oP, zg b i zb.symm]
     exact le_of_eq (by simp only [D]; field_simp [zm.ne']; ring)
   · by_cases zJ : i = b
     · subst zJ; rw [rI, z5 i, oP, zg a i (Ne.symm zF)]
       exact le_of_eq (by simp only [D]; field_simp [zm.ne']; ring)
     · rw [zg a i (Ne.symm zF), zg b i (Ne.symm zJ)]
       have : (1 / 2) * (1 - -(1 / ((k : ℝ) - 1))) + (1 - 1 / 2) * (1 - -(1 / ((k : ℝ) - 1))) -
        D = D := by simp only [D]; field_simp [zm.ne']; ring
       linarith
  rcases q13 hn ze ze v (fun a => (z5 a).le) v z5 zN zw with
   ⟨V, _, zR, zL, zS⟩
  let P : Set (Euc n) := cH (V : Set (Euc n))
  have zu : P ⊆ cB 0 1 := cM (fun x hx => by simpa [mCB] using zR x hx) (cK 0 1)
  rcases q0n hn ze zL zu zN zS zt with ⟨zo, z3⟩
  have zB : D ≤ extremalDepth n k := by rw [← z3]; exact (ePE hn ze).2.2.2 P ⟨zL, zo⟩
  exact lA zv zB
 have z8 : ∀ (P : Set (Euc n)) (V : Finset (Euc n)),
  iU P → P = cH (V : Set (Euc n)) → V.card = n + 1 →
  jammingDepth P (n + 1) = ((n : ℝ) + 1) / (2 * (n : ℝ)) →
  ∃ c : Euc n, iR ((fun x => x - c) '' P) := by
  intro P V hP zH zG za; rcases hP.2.1 with ⟨c, z4⟩
  refine ⟨c, ?_⟩
  have hB := q1 hP.1; have zf : 0 < jammingDepth P (n + 1) := (by rw [za]; positivity)
  rcases (tA1 hn hB).2.2.1 _ (by omega) zf with ⟨u, z0⟩
  let eqV : Fin (n + 1) ≃ {x // x ∈ V} := (k8 (by simp [zG])).symm
  let w : Fin (n + 1) → Euc n := fun i => (eqV i).1
  have zc : P = cH (sR w) := by
   rw [zH]; congr 1; ext x; simp only [w, Set.mem_range, mem_coe]
   exact ⟨fun hx => ⟨eqV.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (eqV i).2⟩
  have zz : ∀ a : Fin (n + 1), ∃ i : Fin (n + 1), ⟪u a, w i⟫ = supportHeight P (u a) :=
   fun a => by rw [zc]; exact (qs (by omega) w (u a)).imp fun _ h => h.1
  choose idx hidx using zz
  let v : Fin (n + 1) → Euc n := fun a => w (idx a) - c
  have z5 : ∀ a, ‖v a‖ ≤ 1 := fun a =>
   by simpa [v, mCB, dE] using
    z4 (zc ▸ sCH _ ⟨idx a, rfl⟩)
  have z1 : ∀ a b : Fin (n + 1), a ≠ b →
   4 * jammingDepth P (n + 1) ≤ ⟪u a, v a - v b⟫ + ⟪u b, v b - v a⟫ := fun a b zb => by
   have zx := (q3 hn hB.1 (z0.2.1 a).1 (z0.2.1 b).1 _ _).mp (z0.2.2 zb)
   have hs := qO hB.2.1 zf zx (zc ▸ sCH _ ⟨idx a, rfl⟩) (zc ▸ sCH _ ⟨idx b, rfl⟩) (hidx a) (hidx b)
   dsimp only at hs; have e1 : w (idx a) - w (idx b) = v a - v b := (by simp [v])
   have e2 : w (idx b) - w (idx a) = v b - v a := (by simp [v]); rw [e1, e2] at hs
   nlinarith only [hs, sQ (⟪u a, v a - v b⟫ - ⟪u b, v b - v a⟫)]
  have g3 : jammingDepth P (n + 1) = ((n + 1 : ℕ) : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) - 1)) := by
   push_cast; rw [aR]; exact za
  rcases (qX (by omega) v u z5 (fun a => (z0.2.1 a).1) z1).2
    g3 with ⟨zh, _, zg⟩
  have zn : fI idx := fun a b zb => by
   by_contra zy
   have := zg a b zy; have he : v a = v b := (by simp [v, zb])
   rw [he, rI, zh b, oP] at this; push_cast at this; rw [aR] at this
   have zO : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega); linarith [oD.mpr zO]
  have z9 : Function.Surjective idx := Finite.injective_iff_surjective.mp zn
  refine ⟨v, zh, fun a b zb => by
   simpa [aR] using zg a b zb, ?_⟩
  let tr : Euc n →ᵃ[ℝ] Euc n :=
   { toFun := fun x => x - c
     linear := LinearMap.id
     map_vadd' := fun p q => by simp [vadd_eq_add, add_sub_assoc] }
  change tr '' P = cH (sR v); rw [zc, AffineMap.image_convexHull tr]; congr 1
  ext y; constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; rcases z9 j with ⟨a, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨w (idx a), ⟨idx a, rfl⟩, rfl⟩
 rcases q0U hn with ⟨z2, z6⟩
 have zk : ∀ k : ℕ, n + 2 ≤ k → k ≤ 2 * n → extremalDepth n k = 1 / 2 := fun k zC zE => by
   have zv : extremalDepth n k ≤ 1 / 2 := by
    rcases (ePE hn (k := k) (by omega)).2.2.1 with
      ⟨P, _, _, _, hP, z3, _⟩
    rw [← z3]; have hB := q1 hP.1; rcases hP.2.1 with ⟨c, z4⟩
    have zf : 0 < jammingDepth P k := z3.symm ▸ (ePE hn (k := _) (by omega)).1
    rcases (tA1 hn hB).2.2.1 _ (by omega) zf with ⟨u, z0⟩
    rcases qJ hn (by omega) hB z4 z0 with ⟨v, z5, zp, _, z1⟩; exact (qU zC v u z5 zp z1).1
   have zB : 1 / 2 ≤ extremalDepth n k := by
    have h1 : 1 / 2 ≤ jammingDepth (sX n) k := by rw [← z6]; exact qR (q1 z2.1).1 (by omega) zE
    exact lT h1 ((ePE hn (k := _) (by omega)).2.2.2 (sX n) z2)
   exact lA zv zB
 have z7 : ∀ (P : Set (Euc n)) (V : Finset (Euc n)),
  iU P → P = cH (V : Set (Euc n)) → V.card = 2 * n →
  jammingDepth P (2 * n) = 1 / 2 → iX P := by
  intro P V hP zH zG za; rcases hP.2.1 with ⟨c, z4⟩
  have hB := q1 hP.1; have zf : 0 < jammingDepth P (2 * n) := (by rw [za]; norm_num)
  rcases (tA1 hn hB).2.2.1 _ (by omega) zf with ⟨u, z0⟩
  let eqV : Fin (2 * n) ≃ {x // x ∈ V} := (k8 (by simp [zG])).symm
  let w : Fin (2 * n) → Euc n := fun i => (eqV i).1
  have zc : P = cH (sR w) := by
   rw [zH]; congr 1; ext x; simp only [w, Set.mem_range, mem_coe]
   exact ⟨fun hx => ⟨eqV.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (eqV i).2⟩
  have zz : ∀ a : Fin (2 * n), ∃ i : Fin (2 * n), ⟪u a, w i⟫ = supportHeight P (u a) :=
   fun a => by rw [zc]; exact (qs (by omega) w (u a)).imp fun _ h => h.1
  choose idx hidx using zz
  let v : Fin (2 * n) → Euc n := fun a => w (idx a) - c
  have z5 : ∀ a, ‖v a‖ ≤ 1 := fun a =>
   by simpa [v, mCB, dE] using
    z4 (zc ▸ sCH _ ⟨idx a, rfl⟩)
  have z1 : ∀ a b : Fin (2 * n), a ≠ b →
   4 * jammingDepth P (2 * n) ≤ ⟪u a, v a - v b⟫ + ⟪u b, v b - v a⟫ := fun a b zb => by
   have zx := (q3 hn hB.1 (z0.2.1 a).1 (z0.2.1 b).1 _ _).mp (z0.2.2 zb)
   have hs := qO hB.2.1 zf zx (zc ▸ sCH _ ⟨idx a, rfl⟩) (zc ▸ sCH _ ⟨idx b, rfl⟩) (hidx a) (hidx b)
   dsimp only at hs; have e1 : w (idx a) - w (idx b) = v a - v b := (by simp [v])
   have e2 : w (idx b) - w (idx a) = v b - v a := (by simp [v]); rw [e1, e2] at hs
   nlinarith only [hs, sQ (⟪u a, v a - v b⟫ - ⟪u b, v b - v a⟫)]
  rcases (qU (by omega) v u z5 (fun a => (z0.2.1 a).1) z1).2 za
    with ⟨zh, _, zd⟩
  rcases (q0y v zh zd).2 rfl with ⟨e, zr, zi⟩
  have zn : fI idx := fun a b zb => by
   by_contra zy
   have := zd a b zy; have he : v a = v b := (by simp [v, zb])
   rw [he, rI, zh b] at this; norm_num at this
  have z9 : Function.Surjective idx := Finite.injective_iff_surjective.mp zn
  refine ⟨c, e, zr, ?_⟩
  rw [zc]; congr 1; ext x; constructor
  · rintro ⟨j, rfl⟩; rcases z9 j with ⟨a, rfl⟩; have : v a ∈ sR v := ⟨a, rfl⟩
    rw [zi] at this; rcases this with ⟨r, hr | hr⟩
    · exact ⟨r, oI (eq_add_of_sub_eq' hr)⟩
    · exact ⟨r, oR (by rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' hr)⟩
  · rintro ⟨r, rfl | rfl⟩
    · have : e r ∈ sR v := by rw [zi]; exact ⟨r, oI rfl⟩
      rcases this with ⟨a, ha⟩; exact ⟨idx a, eq_add_of_sub_eq' ha⟩
    · have : -e r ∈ sR v := by rw [zi]; exact ⟨r, oR rfl⟩
      rcases this with ⟨a, ha⟩; exact ⟨idx a, by rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' ha⟩
 have zj : ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 2 * n + 1 ≤ k → extremalDepth n k ≤ 1 / 2 - ε := by
  let k₀ : ℕ := 2 * n + 1
  let ε : ℝ := 1 / 2 - extremalDepth n k₀
  have hlt : extremalDepth n k₀ < 1 / 2 := by
   rcases (ePE hn (by omega : 2 ≤ k₀)).2.2.1 with
     ⟨P, _, _, _, hP, z3, _⟩
   rw [← z3]; have hB := q1 hP.1; rcases hP.2.1 with ⟨c, z4⟩
   have zf : 0 < jammingDepth P k₀ := z3.symm ▸ (ePE hn (k := _) (by omega)).1
   rcases (tA1 hn hB).2.2.1 _ (by omega) zf with ⟨u, z0⟩
   rcases qJ hn (by omega) hB z4 z0 with ⟨v, z5, zp, _, z1⟩; have zq := qU (by omega) v u z5 zp z1
   refine k2 zq.1 fun zQ => ?_
   rcases zq.2 zQ with ⟨zh, _, zd⟩; have := (q0y v zh zd).1; omega
  refine ⟨ε, by simp only [ε]; linarith, fun k hk => ?_⟩
  have zI : extremalDepth n k ≤ extremalDepth n k₀ := by
   rcases (ePE hn (by omega : 2 ≤ k)).2.2.1 with
     ⟨P, _, _, _, hP, z3, _⟩
   rw [← z3]
   exact lT (qR (q1 hP.1).1 (by omega) hk)
     ((ePE hn (by omega : 2 ≤ k₀)).2.2.2 P hP)
  simp only [ε]; linarith
 exact ⟨zl, z8, z2, z6, zk, z7, zj, q10.1, q10.2,
  regular_simplex_jammingDepth.2.2.2.2.2.1, cube_three_and_four_eq_unique.2.1⟩
private lemma q1D (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) : (k : ℝ) ≤ (2 * (n : ℝ)) *
  (4 / (2 * sqrt (2 * extremalDepth n k) / sqrt ((n : ℝ) * ((n : ℝ) - 1))) + 1) ^ (n - 1) := by
 let d : ℝ := extremalDepth n k
 let r : ℝ := sqrt (2 * d)
 let δ : ℝ := 2 * r / sqrt ((n : ℝ) * ((n : ℝ) - 1))
 have zd : (0 : ℝ) < (n : ℝ) := nC.mpr (by omega)
 have zO : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
 rcases ePE hn hk with ⟨zx, hd1, ⟨P, _, _, _, hP, z6, _⟩, _⟩
 have hrp : 0 < r := rP.mpr (by positivity); have zJ : r ^ 2 = 2 * d := sS (by positivity)
 have hδp : 0 < δ := by simp only [δ]; positivity
 have hB := q1 hP.1; rcases hP.2.1 with ⟨c, zG⟩
 rcases (tA1 hn hB).2.2.1 (k := k) hk (z6.symm ▸ zx) with
  ⟨u, zn⟩
 have zH : ∀ a : Fin k, ∃ x ∈ P, ⟪u a, x⟫ = supportHeight P (u a) :=
  fun a => q8 hB.1 (hB.2.2.mono iS0) (u a)
 choose x hxP hxu using zH
 let v : Fin k → Euc n := fun a => x a - c
 have zX : ∀ a, ‖v a‖ ≤ 1 := fun a =>
  by simpa [v, mCB, dE] using zG (hxP a)
 have z7 : ∀ a, ‖u a‖ = 1 := fun a => (zn.2.1 a).1
 have zw : ∀ a b : Fin k, a ≠ b → d ≤ ⟪u a, v a - v b⟫ := fun a b z4 => by
  have zI := (q3 hn hB.1 (z7 a) (z7 b) _ _).mp (zn.2.2 z4)
  have hs := (qO hB.2.1 (z6.symm ▸ zx) zI (hxP a) (hxP b) (hxu a) (hxu b)).1
  rw [z6] at hs; simpa [v] using hs
 let w : Fin k → Euc n := fun a => v a + u a
 have zW : ∀ a, ‖w a‖ ≤ 2 := fun a => by
  calc ‖v a + u a‖ ≤ ‖v a‖ + ‖u a‖ := norm_add_le _ _
    _ ≤ 2 := by linarith [zX a, z7 a]
 have zr : ∀ a b : Fin k, a ≠ b → ⟪u a, w b - w a⟫ ≤ 0 := fun a b z4 => by
  have he : w b - w a = -(v a - v b) + (u b - u a) := by simp only [w]; abel
  rw [he, iAR, iNR, iBR (u a) (u b) (u a), rI, z7 a, oP]
  have zU : ⟪u a, u b⟫ ≤ 1 := by simpa [z7 a, z7 b] using rN (u a) (u b)
  have := zw a b z4; linarith
 have ze : ∀ a b : Fin k, a ≠ b → 4 * r ^ 2 ≤ ‖w a - w b‖ ^ 2 := fun a b z4 => by
  have zI := (q3 hn hB.1 (z7 a) (z7 b) _ _).mp (zn.2.2 z4)
  rcases qO hB.2.1 (z6.symm ▸ zx) zI (hxP a) (hxP b) (hxu a) (hxu b) with
   ⟨h1, h2, zT⟩
  rw [z6] at h1 h2 zT
  have y8 : 4 * d ≤ ⟪u a, v a - v b⟫ + ⟪u b, v b - v a⟫ := by
   simpa [v] using q1o (lL zx h1) (lL zx h2) zT
  have he : w a - w b = (v a - v b) + (u a - u b) := by simp only [w]; abel
  rw [he, nAR, iBR, rC (u a) (v a - v b), rC (u b) (v a - v b)]
  have z8 : ⟪u b, v a - v b⟫ = -⟪u b, v b - v a⟫ := (by rw [← iNR, neg_sub]); rw [z8, zJ]
  linarith [y8, sQ ‖v a - v b‖, sQ ‖u a - u b‖]
 have zQ : ∀ a : Fin k, ∃ p : Fin n × Bool,
  1 / sqrt (n : ℝ) ≤ (if p.2 then 1 else -1) * u a p.1 := fun a => by
  obtain ⟨s, hs⟩ : ∃ s : Fin n, 1 / (n : ℝ) ≤ u a s ^ 2 := by
   by_contra zL
   have zD : ∑ s : Fin n, u a s ^ 2 < ∑ _s : Fin n, 1 / (n : ℝ) :=
    sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mU _⟩
     fun s _ => lO fun hg => zL ⟨s, hg⟩
   rw [← q9, z7 a, oP, sC, fC, fF, nU, kC zd.ne'] at zD; exact lt_irrefl _ zD
  have z4 : 1 / sqrt (n : ℝ) ≤ |u a s| := by
   rw [← sqrt_sq (aN _), sA]
   have : 1 / sqrt (n : ℝ) = sqrt (1 / (n : ℝ)) := by rw [sqrt_div zero_le_one, sqrt_one]
   rw [this]; exact sqrt_le_sqrt hs
  by_cases h0 : 0 ≤ u a s
  · exact ⟨(s, true), by simpa [aG h0] using z4⟩
  · exact ⟨(s, false), by simpa [aO (lO h0)] using z4⟩
 choose tag htag using zQ
 obtain ⟨p0, _, zt⟩ := (univ : Finset (Fin n × Bool)).exists_max_image
  (fun p => (univ.filter fun a : Fin k => tag a = p).card)
  ⟨(⟨0, by omega⟩, true), mU _⟩
 let S : Finset (Fin k) := univ.filter fun a => tag a = p0
 have zo : k ≤ 2 * n * S.card := by
  have zF : ∑ p : Fin n × Bool, (univ.filter fun a : Fin k => tag a = p).card = k := by
   simp only [Finset.card_eq_sum_ones]
   have : ∀ p : Fin n × Bool, (∑ _a ∈ univ.filter (fun a : Fin k => tag a = p), 1) =
    ∑ a : Fin k, if tag a = p then 1 else 0 := fun _ => kJ _ _
   simp_rw [this]; rw [sum_comm]; simp
  have y2 := sL fun p (_ : p ∈ (univ : Finset (Fin n × Bool))) => zt p (mU p)
  rw [zF, sC, fC, Fintype.card_prod, fF, kA, sE] at y2; linarith
 have zu : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ r : Fin n, r ≠ p0.1 ∧ δ ≤ |w a r - w b r| := by
  intro a ha b hb z4; by_contra zL
  have zb : ∀ r ∈ univ.erase p0.1, (w a r - w b r) ^ 2 < δ ^ 2 := fun r hr => by
   have zD : |w a r - w b r| < δ := lO fun hg => zL ⟨r, nR hr, hg⟩
   rw [← sA (w a r - w b r)]; exact sq_lt_sq' (by linarith [aN (w a r - w b r)]) zD
  have z0 : ∑ r ∈ univ.erase p0.1, (w a r - w b r) ^ 2 < (4 / (n : ℝ)) * r ^ 2 := by
   have zl : (univ.erase p0.1).Nonempty := by
    obtain ⟨r, hr⟩ : ∃ r : Fin n, r ≠ p0.1 :=
     if h : p0.1 = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by rw [h]; simp⟩
     else ⟨⟨0, by omega⟩, Ne.symm h⟩
    exact ⟨r, eE.mpr ⟨hr, mU r⟩⟩
   calc ∑ r ∈ univ.erase p0.1, (w a r - w b r) ^ 2
         < ∑ _r ∈ univ.erase p0.1, δ ^ 2 := sum_lt_sum_of_nonempty zl zb
     _ = ((n : ℝ) - 1) * δ ^ 2 := by
         rw [sC, cE (mU p0.1), fC, fF, nU, nB (by omega), nO]
     _ = (4 / (n : ℝ)) * r ^ 2 := by
         simp only [δ, vP, wP, sS (by positivity : 0 ≤ (n : ℝ) * ((n : ℝ) - 1))]
         field_simp [zd.ne', zO.ne']; ring
  have zB : 4 * r ^ 2 ≤ (w a p0.1 - w b p0.1) ^ 2 +
   ∑ r ∈ univ.erase p0.1, (w a r - w b r) ^ 2 := by
   have := ze a b z4; rw [q9, ← aE _ _ (mU p0.1)] at this; simpa only [pS] using this
  have za : (4 * ((n : ℝ) - 1) / (n : ℝ)) * r ^ 2 < (w a p0.1 - w b p0.1) ^ 2 := by
   have he : 4 * r ^ 2 - (4 / (n : ℝ)) * r ^ 2 = (4 * ((n : ℝ) - 1) / (n : ℝ)) * r ^ 2 := by
    field_simp [zd.ne']
   linarith
  let z2 : ℝ := if p0.2 then 1 else -1
  have z1 : z2 ^ 2 = 1 := by simp only [z2]; split_ifs <;> norm_num
  obtain ⟨c1, c2, zR, zS, z5⟩ : ∃ c1 c2 : Fin k, c1 ∈ S ∧ c1 ≠ c2 ∧
    0 < z2 * (w c2 p0.1 - w c1 p0.1) ∧
    (4 * ((n : ℝ) - 1) / (n : ℝ)) * r ^ 2 < (w c2 p0.1 - w c1 p0.1) ^ 2 ∧
    ∑ r ∈ univ.erase p0.1, (w c2 r - w c1 r) ^ 2 < (4 / (n : ℝ)) * r ^ 2 := by
   have zZ : z2 * (w b p0.1 - w a p0.1) ≠ 0 := fun h0 => by
    have : (z2 * (w b p0.1 - w a p0.1)) ^ 2 = 0 := by rw [h0]; norm_num
    rw [wP, z1, oM, show (w b p0.1 - w a p0.1) ^ 2 = (w a p0.1 - w b p0.1) ^ 2
     by ring] at this
    have hp : 0 < (4 * ((n : ℝ) - 1) / (n : ℝ)) * r ^ 2 := (by positivity); linarith
   rcases k7 zZ with zN | zK
   · refine ⟨b, a, hb, z4.symm, by linarith, za, z0⟩
   · have zC : (w b p0.1 - w a p0.1) ^ 2 = (w a p0.1 - w b p0.1) ^ 2 := by ring
     refine ⟨a, b, ha, z4, zK, by linarith, ?_⟩
     convert z0 using 2 with r; ring
  rcases z5 with ⟨zk, zj, z9⟩
  have zh : 1 / sqrt (n : ℝ) ≤ z2 * u c1 p0.1 := by have := htag c1; rwa [(mF.mp zR).2] at this
  have zq : (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * r ^ 2 <
   (u c1 p0.1 * (w c2 p0.1 - w c1 p0.1)) ^ 2 := by
   have he : u c1 p0.1 * (w c2 p0.1 - w c1 p0.1) =
    (z2 * u c1 p0.1) * (z2 * (w c2 p0.1 - w c1 p0.1)) := by
    calc _ = z2 ^ 2 * (u c1 p0.1 * (w c2 p0.1 - w c1 p0.1)) := by rw [z1, oM]
      _ = _ := by ring
   rw [he, wP]
   have h1 : 1 / (n : ℝ) ≤ (z2 * u c1 p0.1) ^ 2 := by
    have := sX0 (by linarith [oD.mpr (rP.mpr zd)]) zh
    rwa [one_div, inv_pow, sS zd.le, ← one_div] at this
   have h2 : (4 * ((n : ℝ) - 1) / (n : ℝ)) * r ^ 2 < (z2 * (w c2 p0.1 - w c1 p0.1)) ^ 2 := by
    rw [wP, z1, oM]; exact zj
   calc (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * r ^ 2
         = (1 / (n : ℝ)) * ((4 * ((n : ℝ) - 1) / (n : ℝ)) * r ^ 2) := by ring
     _ < (z2 * u c1 p0.1) ^ 2 * (z2 * (w c2 p0.1 - w c1 p0.1)) ^ 2 :=
         mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2 (by positivity)
           (lL (by positivity) h1)
  have zg : 0 < u c1 p0.1 * (w c2 p0.1 - w c1 p0.1) := by
   have he : u c1 p0.1 * (w c2 p0.1 - w c1 p0.1) =
    (z2 * u c1 p0.1) * (z2 * (w c2 p0.1 - w c1 p0.1)) := by
    calc _ = z2 ^ 2 * (u c1 p0.1 * (w c2 p0.1 - w c1 p0.1)) := by rw [z1, oM]
      _ = _ := by ring
   rw [he]; exact mP (lL (by positivity) zh) zk
  have zp : (∑ r ∈ univ.erase p0.1, u c1 r * (w c2 r - w c1 r)) ^ 2 ≤
   (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * r ^ 2 := by
   have zU := Finset.sum_mul_sq_le_sq_mul_sq (univ.erase p0.1)
    (fun r => u c1 r) (fun r => w c2 r - w c1 r)
   have zf : ∑ r ∈ univ.erase p0.1, u c1 r ^ 2 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    have zY : u c1 p0.1 ^ 2 + ∑ r ∈ univ.erase p0.1, u c1 r ^ 2 = 1 := by
     rw [aE _ (fun r => u c1 r ^ 2) (mU p0.1), ← q9, z7 c1, oP]
    have h0 : 1 / (n : ℝ) ≤ u c1 p0.1 ^ 2 := by
     have := sX0 (by linarith [oD.mpr (rP.mpr zd)]) zh
     rw [wP, z1, oM, one_div, inv_pow, sS zd.le, ← one_div] at this; exact this
    have : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := (by field_simp [zd.ne']); linarith
   calc (∑ r ∈ univ.erase p0.1, u c1 r * (w c2 r - w c1 r)) ^ 2
         ≤ (((n : ℝ) - 1) / (n : ℝ)) * ((4 / (n : ℝ)) * r ^ 2) := lT zU (mul_le_mul zf z9.le
           (sN fun _ _ => sQ _) (by positivity))
     _ = (4 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * r ^ 2 := by ring
  have zE : 0 < ⟪u c1, w c2 - w c1⟫ := by
   rw [qh, ← aE _ _ (mU p0.1)]; simp only [pS]
   by_cases zN : 0 ≤ ∑ r ∈ univ.erase p0.1, u c1 r * (w c2 r - w c1 r)
   · linarith
   · have zm : (-(∑ r ∈ univ.erase p0.1, u c1 r * (w c2 r - w c1 r))) ^ 2 <
      (u c1 p0.1 * (w c2 p0.1 - w c1 p0.1)) ^ 2 := by rw [neg_sq]; linarith
     have : -(∑ r ∈ univ.erase p0.1, u c1 r * (w c2 r - w c1 r)) <
      u c1 p0.1 * (w c2 p0.1 - w c1 p0.1) :=
      lO fun hg => not_le.mpr zm (sX0 (by linarith) hg)
     linarith
  linarith [zr c1 c2 zS]
 let M : ℕ := Nat.floor (4 / δ) + 1
 let zc : Fin k → {r : Fin n // r ≠ p0.1} → Fin M := fun a r =>
  let zV : ℕ := Nat.floor ((w a r.1 + 2) / δ)
  ⟨min zV (M - 1), by omega⟩
 have z3 : ∀ (a : Fin k) (r : {r : Fin n // r ≠ p0.1}),
  Nat.floor ((w a r.1 + 2) / δ) ≤ M - 1 ∧ 0 ≤ (w a r.1 + 2) / δ := fun a r => by
  have zy : |w a r.1| ≤ 2 := lT (qo (w a) r.1) (zW a)
  have y1 : 0 ≤ w a r.1 + 2 := by linarith [(aL.mp zy).1]
  have y3 : (w a r.1 + 2) / δ ≤ 4 / δ := dR (by linarith [(aL.mp zy).2]) hδp.le
  exact ⟨by simp only [M, Nat.add_sub_cancel]; exact Nat.floor_mono y3, dN y1 hδp.le⟩
 have zv : Set.InjOn zc S := fun a ha b hb z4 => by
  by_contra y0
  rcases zu a ha b hb y0 with ⟨r, hr, hge⟩
  let rs : {x : Fin n // x ≠ p0.1} := ⟨r, hr⟩
  have y4 : Nat.floor ((w a r + 2) / δ) = Nat.floor ((w b r + 2) / δ) := by
   have h1 := cA Fin.val (k0 z4 rs)
   simpa only [zc, min_eq_left (z3 a rs).1, min_eq_left (z3 b rs).1] using h1
  have y6 := Nat.floor_le (z3 a rs).2; have y5 := Nat.lt_floor_add_one ((w a r + 2) / δ)
  have hb1 := Nat.floor_le (z3 b rs).2; have hb2 := Nat.lt_floor_add_one ((w b r + 2) / δ)
  rw [y4] at y6 y5
  have zP : |(w a r + 2) / δ - (w b r + 2) / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have he : (w a r + 2) / δ - (w b r + 2) / δ = (w a r - w b r) / δ := by ring
  rw [he, abs_div, aP hδp, div_lt_one hδp] at zP; linarith
 have zz : S.card ≤ M ^ (n - 1) := by
  have h1 : S.card = (S.image zc).card := (Finset.card_image_of_injOn zv).symm
  have h2 : (S.image zc).card ≤ Fintype.card ({r : Fin n // r ≠ p0.1} → Fin M) :=
   card_le_univ _
  have zi : Fintype.card {r : Fin n // r ≠ p0.1} = n - 1 := by
   rw [Fintype.card_subtype_compl, fF, Fintype.card_unique]
  rw [k9, zi, fF] at h2; omega
 have y7 : (M : ℝ) ≤ 4 / δ + 1 := by
  simp only [M, Nat.cast_add, nO]
  have hf : ((Nat.floor (4 / δ) : ℕ) : ℝ) ≤ 4 / δ := Nat.floor_le (by positivity); linarith
 calc (k : ℝ) ≤ (2 * (n : ℝ)) * (S.card : ℝ) := by exact_mod_cast zo
   _ ≤ (2 * (n : ℝ)) * ((M : ℝ) ^ (n - 1)) := mL
       (by exact_mod_cast zz) (by positivity)
   _ ≤ (2 * (n : ℝ)) * (4 / δ + 1) ^ (n - 1) := mL
       (pow_le_pow_left₀ (nW M) y7 _) (by positivity)
private lemma qY (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
  (1 : ℝ) ≤ (4 * ((n : ℝ) - 1)) ^ (n - 1) * (k : ℝ) ^ 2 * (extremalDepth n k) ^ (n - 1) := by
 have zl : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith
 have zq : ∃ M : ℕ, 2 ≤ M ∧ k ≤ M ^ (n - 1) :=
  ⟨k, hk, lT (by simp : k ≤ k ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))⟩
 let M : ℕ := Nat.find zq
 have ym : 2 ≤ M := (Nat.find_spec zq).1; have yw : k ≤ M ^ (n - 1) := (Nat.find_spec zq).2
 have zz : (M - 1) ^ (n - 1) < k := by
  by_cases h2 : M = 2
  · rw [h2]; simp; omega
  · exact lO fun y9 => Nat.find_min zq (show M - 1 < M by omega) ⟨by omega, y9⟩
 have zr : (0 : ℝ) < ((M : ℝ) - 1) := by
  have : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast ym); linarith
 let L : ℝ := 1 / (2 * sqrt ((n : ℝ) - 1))
 have hLp : 0 < L := by positivity
 let z1 : ℝ := 2 * L / ((M : ℝ) - 1)
 have z9 : 0 < z1 := by positivity
 have zj : Fintype.card (Fin k) ≤ Fintype.card (Fin (n - 1) → Fin M) := by
  simpa [k9, fF] using yw
 rcases Function.Embedding.nonempty_of_card_le zj with ⟨emb⟩
 let z0 : Fin n := ⟨n - 1, by omega⟩
 rcases (show ∃ u : Fin k → Euc n, (∀ a, ‖u a‖ = 1) ∧ (∀ a, 1 / 2 < u a z0) ∧
  (∀ a b, a ≠ b → z1 ^ 2 ≤ ‖u a - u b‖ ^ 2) by
  let z3 : (Fin (n - 1) → Fin M) → Euc n := fun g =>
   let y : Fin (n - 1) → ℝ := fun r => -L + (g r : ℝ) * z1
   let s : ℝ := ∑ r : Fin (n - 1), y r ^ 2
   qG fun r => if h : r.1 < n - 1 then y ⟨r.1, h⟩ else sqrt (1 - s)
  have zE : ∀ (g : Fin (n - 1) → Fin M) (r : Fin (n - 1)),
   |-L + (g r : ℝ) * z1| ≤ L := fun g r => by
   have h0 : (0 : ℝ) ≤ (g r : ℝ) := nW _
   have h1 : (g r : ℝ) ≤ (M : ℝ) - 1 := by
    have : (g r).1 ≤ M - 1 := by omega
    have hc : ((g r).1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [nB (by omega), nO] at hc
   rw [aL]; refine ⟨by linarith [mN h0 z9.le], ?_⟩
   have := mR h1 z9.le
   have he : ((M : ℝ) - 1) * z1 = 2 * L := by simp only [z1]; field_simp [zr.ne']
   linarith
  have zt : ∀ g : Fin (n - 1) → Fin M,
   (∑ r : Fin (n - 1), (-L + (g r : ℝ) * z1) ^ 2) ≤ 1 / 4 := fun g => by
   calc ∑ r : Fin (n - 1), (-L + (g r : ℝ) * z1) ^ 2
         ≤ ∑ _r : Fin (n - 1), L ^ 2 := sL fun r _ => by
          rw [← sA]; exact sX0 (by linarith [aN (-L + (g r : ℝ) * z1)])
            (zE g r)
     _ = 1 / 4 := by
         rw [sC, fC, fF, nU, nB (by omega), nO]
         simp only [L, vP, wP, sS zl.le]; field_simp [zl.ne']; ring
  have zo : ∀ g, ‖z3 g‖ = 1 := fun g => by
   have yg : ‖z3 g‖ ^ 2 = 1 := by
    rw [q9, ← aE _ _ (mU z0)]
    have hl : (z3 g z0) ^ 2 = 1 - ∑ r : Fin (n - 1), (-L + (g r : ℝ) * z1) ^ 2 := by
     have y2 : ¬z0.1 < n - 1 := (by simp [z0]); simp only [z3, qn, dif_neg y2]
     exact sS (by linarith [zt g])
    have yz : ∑ r ∈ univ.erase z0, (z3 g r) ^ 2 = ∑ r : Fin (n - 1), (-L + (g r : ℝ) * z1) ^ 2 :=
     Finset.sum_bij (fun r hr => ⟨r.1, by
      have : r ≠ z0 := nR hr; have : r.1 ≠ n - 1 := fun h => this (Fin.ext h)
      omega⟩)
      (fun _ _ => mU _)
      (fun a _ b _ h => Fin.ext (by simpa using cA Fin.val h))
      (fun r _ => ⟨⟨r.1, by omega⟩,
       eE.mpr ⟨fun h => by have := cA Fin.val h; dsimp [z0] at this; omega, mU _⟩, rfl⟩)
      (fun r hr => by
       have zv : r.1 < n - 1 := by
        have : r ≠ z0 := nR hr; have : r.1 ≠ n - 1 := fun h => this (Fin.ext h); omega
       simp [z3, zv])
    rw [hl, yz]; ring
   exact (sq_eq_sq₀ (nG _) zero_le_one).mp (by rwa [one_pow])
  have zp : ∀ g, 1 / 2 < z3 g z0 := fun g => by
   have y2 : ¬z0.1 < n - 1 := (by simp [z0]); simp only [z3, qn, dif_neg y2]
   exact lt_sqrt_of_sq_lt (by linarith [zt g])
  let u : Fin k → Euc n := fun a => z3 (emb a)
  have zc : ∀ a, ‖u a‖ = 1 := fun a => zo _
  have zW : ∀ a b : Fin k, a ≠ b → z1 ^ 2 ≤ ‖u a - u b‖ ^ 2 := fun a b yd => by
   have zC : emb a ≠ emb b := emb.injective.ne yd
   obtain ⟨r, hr⟩ : ∃ r : Fin (n - 1), emb a r ≠ emb b r := by
    by_contra yc
    exact zC (funext fun r => kO.mp fun h => yc ⟨r, h⟩)
   have h1 : (1 : ℝ) ≤ |(emb a r : ℝ) - (emb b r : ℝ)| := by
    rcases k7 (Fin.val_ne_of_ne hr) with zv | y8
    · have : ((emb a r).1 : ℝ) + 1 ≤ ((emb b r).1 : ℝ) := by exact_mod_cast zv
      rw [abs_sub_comm, aG (by linarith)]; linarith
    · have : ((emb b r).1 : ℝ) + 1 ≤ ((emb a r).1 : ℝ) := by exact_mod_cast y8
      rw [aG (by linarith)]; linarith
   let rn : Fin n := ⟨r.1, by omega⟩
   have zx : |u a rn - u b rn| = |(emb a r : ℝ) - (emb b r : ℝ)| * z1 := by
    simp only [u, z3, qn, dif_pos r.2, rn]
    rw [show (-L + (emb a r : ℝ) * z1) - (-L + (emb b r : ℝ) * z1) =
     ((emb a r : ℝ) - (emb b r : ℝ)) * z1 by ring, kD, aP z9]
   have y9 : z1 ≤ |u a rn - u b rn| := by rw [zx]; simpa using mR h1 z9.le
   calc z1 ^ 2 ≤ |u a rn - u b rn| ^ 2 := sX0 (by linarith) y9
     _ = (u a rn - u b rn) ^ 2 := sA _
     _ ≤ ‖u a - u b‖ ^ 2 := by
         rw [q9]
         simpa only [pS] using k3 (f := fun r => (u a r - u b r) ^ 2)
           (fun _ _ => sQ _) (mU rn)
  exact ⟨u, zc, fun a => zp _, zW⟩) with ⟨u, zc, zk, zI⟩
 let z5 : Fin n → Euc n := fun r => if h : r.1 < n - 1 then
   qG fun j => if j = r then 1 / 2 else if j = z0 then -(sqrt 3 / 2) else 0
  else -u ⟨0, by omega⟩
 let z4 : Fin n → Euc n := fun r => if r.1 < n - 1 then
   qG fun j => if j = r then -(1 / 2 : ℝ) else if j = z0 then -(sqrt 3 / 2) else 0
  else -u ⟨0, by omega⟩
 let z2 : Euc n := -eS z0 (1 : ℝ)
 rcases (⟨(univ.image u) ∪ (univ.image z5) ∪
  (univ.image z4) ∪ {z2}, rfl⟩ : ∃ V : Finset (Euc n), V =
   (univ.image u) ∪ (univ.image z5) ∪ (univ.image z4) ∪ {z2}) with ⟨V, zb⟩
 have z7 : ∀ a, u a ∈ V := fun a => by
  rw [zb]; exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mU a))))
 have z8 : ∀ r, z5 r ∈ V := fun r => by
  rw [zb]; exact mem_union_left _ (mem_union_left _
   (mem_union_right _ (mem_image_of_mem _ (mU r))))
 have zh : ∀ r, z4 r ∈ V := fun r => by
  rw [zb]; exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mU r)))
 have za : z2 ∈ V := by rw [zb]; exact mem_union_right _ (mem_singleton_self _)
 have z6 : ∀ (r : Fin n) (c : ℝ), r.1 < n - 1 → c ^ 2 = 1 / 4 → ‖qG fun j : Fin n =>
   if j = r then c else if j = z0 then -(sqrt 3 / 2) else 0‖ = 1 :=
  fun r c h hc => by
   have yh : r ≠ z0 := fun he => by subst he; simp [z0] at h
   let z : Euc n := qG fun j => if j = r then c else if j = z0 then -(sqrt 3 / 2) else 0
   have yg : ‖z‖ ^ 2 = 1 := by
    rw [q9, ← sum_subset (sV ({r, z0} : Finset (Fin n)))]
    · rw [sK yh]; simp only [z, qn, ↓reduceIte, kH yh.symm, hc]
      rw [neg_sq, vP, sS (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    · intro j _ hj; have h1 : j ≠ r := fun he => hj (by simp [he])
      have h2 : j ≠ z0 := fun he => hj (by simp [he]); simp [z, h1, h2]
   exact (sq_eq_one_iff.mp yg).resolve_right (by linarith [nG z])
 have zy : ∀ x ∈ V, ‖x‖ = 1 := fun x hx => by
  rw [zb] at hx; simp only [mem_union, eI, mU, true_and, eS0] at hx
  rcases hx with ((⟨a, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩) | rfl
  · exact zc a
  · simp only [z5]; split_ifs with h
    · exact z6 r (1 / 2) h (by norm_num)
    · rw [norm_neg]; exact zc _
  · simp only [z4]; split_ifs with h
    · exact z6 r (-(1 / 2)) h (by norm_num)
    · rw [norm_neg]; exact zc _
  · simp [z2]
 let P : Set (Euc n) := cH (V : Set (Euc n))
 have zg : P ⊆ cB 0 1 := cM (fun x hx => by simp [zy x hx]) (cK 0 1)
 have y7 : (interior P).Nonempty := by
  let mV : ℕ := V.card
  have zR : 1 ≤ mV := card_pos.mpr ⟨z2, za⟩
  let zQ : Fin mV ≃ {x // x ∈ V} := (k8 (Fintype.card_coe V)).symm
  let w : Fin mV → Euc n := fun i => (zQ i).1
  have yB : (V : Set (Euc n)) = sR w := by
   ext x; simp only [w, Set.mem_range, mem_coe]
   exact ⟨fun hx => ⟨zQ.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (zQ i).2⟩
  let U := span ℝ (sR fun i : Fin mV => w i - w ⟨0, zR⟩)
  have zi : ∀ x ∈ V, ∀ y ∈ V, x - y ∈ U := fun x hx y hy => by
   have h1 : x - w ⟨0, zR⟩ ∈ U := j2 ⟨zQ.symm ⟨x, hx⟩, by simp [w]⟩
   have h2 : y - w ⟨0, zR⟩ ∈ U := j2 ⟨zQ.symm ⟨y, hy⟩, by simp [w]⟩
   simpa using U.sub_mem h1 h2
  have zY : u ⟨0, by omega⟩ ∈ V := z7 _
  have zK : -u ⟨0, by omega⟩ ∈ V := by
   have : z5 z0 = -u ⟨0, by omega⟩ := dif_neg (by dsimp [z0]; omega)
   rw [← this]; exact z8 z0
  have zZ : u ⟨0, by omega⟩ ∈ U := by
   have h := zi _ zY _ zK
   have : (1 / 2 : ℝ) • (u ⟨0, by omega⟩ - -u ⟨0, by omega⟩) = u ⟨0, by omega⟩ := by
    ext j; simp; ring
   rw [← this]; exact U.smul_mem _ h
  have zH : ∀ r : Fin (n - 1), eS (⟨r.1, by omega⟩ : Fin n) (1 : ℝ) ∈ U := fun r => by
   let rn : Fin n := ⟨r.1, by omega⟩
   have h := zi _ (z8 rn) _ (zh rn)
   have yA : z5 rn - z4 rn = eS rn (1 : ℝ) := by
    ext j; simp only [z5, z4, rn, r.2, ↓reduceDIte, ↓reduceIte, pS, qn, p1]
    by_cases h1 : j = ⟨r.1, by omega⟩ <;> simp [h1]; norm_num
   rwa [yA] at h
  have zS : eS z0 (1 : ℝ) ∈ U := by
   let u0 := u ⟨0, by omega⟩
   let zB := u0 - ∑ r : Fin (n - 1), (u0 ⟨r.1, by omega⟩) • eS (⟨r.1, by omega⟩ : Fin n) (1 : ℝ)
   have yk : zB ∈ U := U.sub_mem zZ (U.sum_mem fun r _ => U.smul_mem _ (zH r))
   have yb : zB = (u0 z0) • eS z0 (1 : ℝ) := by
    have zf : ∀ (f : Fin (n - 1) → Euc n) (j : Fin n),
     (∑ r : Fin (n - 1), f r) j = ∑ r : Fin (n - 1), f r j := fun f j => by
     exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) f univ
    ext j; simp only [zB, pS, zf, pM, sE, p1, mul_ite, mO, m0]
    by_cases y6 : j = z0
    · subst y6
      have zC : ∀ r : Fin (n - 1), z0 ≠ (⟨r.1, by omega⟩ : Fin n) := fun r h => by
       have := cA Fin.val h; dsimp [z0] at this; omega
      simp [zC]
    · have zv : j.1 < n - 1 := by
       have : j.1 ≠ n - 1 := fun h => y6 (Fin.ext h); omega
      rw [kH y6, sum_eq_single ⟨j.1, zv⟩]
      · simp
      · intro r _ hr
        have hne' : j ≠ (⟨r.1, by omega⟩ : Fin n) := fun h =>
         hr (Fin.ext (cA Fin.val h).symm)
        simp only [kH hne']
      · simp
   have yn : 0 < u0 z0 := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (zk _); rw [yb] at yk
   have yq := U.smul_mem (1 / u0 z0) yk; rwa [smul_smul, oC yn.ne', one_smul] at yq
  have y0 : U = ⊤ := top_unique fun x _ => by
   have ya : ∀ r : Fin n, eS r (1 : ℝ) ∈ U := fun r => by
    by_cases hr : r.1 < n - 1
    · simpa using zH ⟨r.1, hr⟩
    · have : r = z0 := Fin.ext (by dsimp [z0]; omega)
      rwa [this]
   have hx : x = ∑ r : Fin n, x r • eS r (1 : ℝ) := by ext r; simp [Pi.single_apply]
   rw [hx]; exact U.sum_mem fun r _ => U.smul_mem _ (ya r)
  have g6 : P = cH (sR w) := cA (cH) yB; rw [g6]; exact qv zR w y0
 have zO : iU P := by
  refine ⟨⟨⟨V, rfl⟩, y7⟩, ⟨0, zg⟩, fun c r yj => ?_⟩
  have zX : u ⟨0, by omega⟩ ∈ P := sCH (V : Set (Euc n)) (z7 _)
  have zJ : -u ⟨0, by omega⟩ ∈ P := sCH (V : Set (Euc n)) (by
   have hs := z8 z0; have he : z5 z0 = -u ⟨0, by omega⟩ := dif_neg (by dsimp [z0]; omega)
   rwa [he] at hs)
  have d1 : ‖u ⟨0, by omega⟩ - c‖ ≤ r := by have h := yj zX; rwa [mCB, dE] at h
  have d2 : ‖-u ⟨0, by omega⟩ - c‖ ≤ r := by have h := yj zJ; rwa [mCB, dE] at h
  have h2 : (2 : ℝ) ≤ ‖u ⟨0, by omega⟩ - c‖ + ‖-u ⟨0, by omega⟩ - c‖ := by
   have he : (2 : ℝ) • u ⟨0, by omega⟩ =
    (u ⟨0, by omega⟩ - c) - (-u ⟨0, by omega⟩ - c) := by rw [two_smul]; abel
   have yv : ‖(2 : ℝ) • u ⟨0, by omega⟩‖ = 2 := by rw [nS, nA, zc]; norm_num
   rw [← yv, he]; exact norm_sub_le _ _
  linarith
 let d0 : ℝ := z1 ^ 2 / 4
 have g4 : 0 < d0 := by simp only [d0]; positivity
 have hB := q1 zO.1
 have zd : ∀ a : Fin k, supportHeight P (u a) = 1 := fun a => lA
  ((qa hB.1 ⟨z2, sCH _ za⟩ (u a) 1).mpr fun x hx => by
    calc ⟪u a, x⟫ ≤ ‖u a‖ * ‖x‖ := rN _ _
      _ ≤ 1 := by rw [zc a, oM]; simpa [mCB] using zg hx)
  (by have h := q4 hB.1 (u a) (sCH _ (z7 a))
      rwa [rI, zc a, oP] at h)
 have y1 : Pairwise fun a b : Fin k =>
  Disjoint (solidCap P (u a) d0) (solidCap P (u b) d0) := fun a b yd => by
  have g5 : ∀ (c : Fin k) (v : Euc n), v ∈ V → v ≠ u c → ⟪u c, v⟫ ≤ 1 - 2 * d0 := by
   intro c v hv hne
   have h1le : (1 : ℝ) ≤ sqrt ((n : ℝ) - 1) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.one_le_sqrt.mpr (by linarith only [hn2])
   have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast ym
    linarith only [this]
   have hz1 : z1 ≤ 1 := by
    simp only [z1, L]
    rw [show 2 * (1 / (2 * sqrt ((n : ℝ) - 1))) = 1 / sqrt ((n : ℝ) - 1) by ring, div_div]
    exact (kX (by positivity)).mpr (one_le_mul_of_one_le_of_one_le h1le hM1)
   have g7 : ∀ v : Euc n, v z0 ≤ -(1 / 2 : ℝ) → z1 ^ 2 ≤ ‖u c - v‖ ^ 2 := fun v hvz => by
    have h3 : (1 : ℝ) ^ 2 ≤ (u c z0 - v z0) ^ 2 := pL zero_le_one (by linarith only [zk c, hvz]) 2
    have hpr : (u c z0 - v z0) ^ 2 ≤ ‖u c - v‖ ^ 2 := by
     rw [q9]; simpa only [pS] using k3 (f := fun r => (u c r - v r) ^ 2) (fun _ _ => sQ _) (mU z0)
    linarith only [h3, hpr, pL z9.le hz1 2]
   have hs3 : (1 : ℝ) ≤ sqrt 3 := by rw [← sqrt_one]; exact sqrt_le_sqrt (by norm_num1)
   have hsq : z1 ^ 2 ≤ ‖u c - v‖ ^ 2 := by
    rw [zb] at hv; simp only [Finset.mem_union, eI, mU, true_and, eS0] at hv
    rcases hv with ((⟨c', rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩) | rfl
    · exact zI c c' fun h => hne (h ▸ rfl)
    · refine g7 _ ?_; simp only [z5]; split_ifs with h
      · rw [qn, kH (show z0 ≠ r from fun e => by have := cA Fin.val e; dsimp [z0] at this; omega),
         kI rfl]; linarith only [hs3]
      · simp only [PiLp.neg_apply]; linarith only [zk ⟨0, by omega⟩]
    · refine g7 _ ?_; simp only [z4]; split_ifs with h
      · rw [qn, kH (show z0 ≠ r from fun e => by have := cA Fin.val e; dsimp [z0] at this; omega),
         kI rfl]; linarith only [hs3]
      · simp only [PiLp.neg_apply]; linarith only [zk ⟨0, by omega⟩]
    · refine g7 _ ?_; simp only [z2, eS, PiLp.neg_apply, PiLp.single_apply, if_true]; norm_num
   have hns := nSR (u c) v; rw [zc c, zy v hv] at hns; simp only [d0]; linarith only [hsq, hns]
  have zm : ∀ x ∈ P, ⟪u a + u b, x⟫ ≤ 2 - 2 * d0 := by
   refine cM (fun v hv => ?_) fun x1 g1 x2 g2 s t hs ht hst => by
    change ⟪u a + u b, s • x1 + t • x2⟫ ≤ 2 - 2 * d0; rw [iAR, iSR, iSR]
    have hc1 : (s + t) * (2 - 2 * d0) = 2 - 2 * d0 := by rw [hst, oM]
    linarith only [hc1, mR g1 hs, mR g2 ht]
   change ⟪u a + u b, v⟫ ≤ 2 - 2 * d0; rw [inner_add_left]
   have hca : ⟪u a, v⟫ ≤ 1 := lT (rN (u a) v) (by rw [zc a, zy v hv, oM])
   have hcb : ⟪u b, v⟫ ≤ 1 := lT (rN (u b) v) (by rw [zc b, zy v hv, oM])
   by_cases hva : v = u a
   · have hvb : v ≠ u b := fun h => yd (by
      have h0 := zI a b yd; rw [← hva, h, sB, norm_zero] at h0; linarith [sP z9])
     linarith [g5 b v hv hvb]
   · linarith [g5 a v hv hva]
  refine dJ.mpr fun x yf yp => ?_
  have ga := yf.2; rw [zd a] at ga; have gb := yp.2; rw [zd b] at gb
  have := zm x yf.1; rw [inner_add_left] at this; linarith
 have zN : d0 ≤ extremalDepth n k := lT (qe (by omega) hB.1
    (((tA1 hn hB).2.1 k u d0 hk).mpr ⟨g4, zc, y1⟩))
  ((ePE hn hk).2.2.2 P zO)
 have g3 : d0 = 1 / (4 * ((n : ℝ) - 1) * ((M : ℝ) - 1) ^ 2) := by
  simp only [d0, z1, L, vP, wP, sS zl.le]; field_simp [zl.ne', zr.ne']
 have zP : ((M : ℝ) - 1) ^ (n - 1) ≤ (k : ℝ) := by
  have : (((M - 1 : ℕ) ^ (n - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast zz.le
  rwa [Nat.cast_pow, nB (by omega), nO] at this
 have h1 : (1 : ℝ) = (4 * ((n : ℝ) - 1)) ^ (n - 1) * (((M : ℝ) - 1) ^ (n - 1)) ^ 2 *
  d0 ^ (n - 1) := by
  have y4 : (4 * ((n : ℝ) - 1)) ^ (n - 1) ≠ 0 := (pow_pos (by positivity) _).ne'
  have y3 : ((M : ℝ) - 1) ^ ((n - 1) * 2) ≠ 0 := (pow_pos zr _).ne'
  rw [g3, one_div, inv_pow, ← pow_mul ((M : ℝ) - 1),
   mul_pow (4 * ((n : ℝ) - 1)) (((M : ℝ) - 1) ^ 2), ← pow_mul ((M : ℝ) - 1), mul_comm 2 (n - 1),
   mul_inv_cancel₀ (mul_ne_zero y4 y3)]
 calc (1 : ℝ) = (4 * ((n : ℝ) - 1)) ^ (n - 1) * (((M : ℝ) - 1) ^ (n - 1)) ^ 2 *
       d0 ^ (n - 1) := h1
   _ ≤ (4 * ((n : ℝ) - 1)) ^ (n - 1) * (k : ℝ) ^ 2 * (extremalDepth n k) ^ (n - 1) := by
       have y5 : (((M : ℝ) - 1) ^ (n - 1)) ^ 2 ≤ (k : ℝ) ^ 2 :=
        sX0 (by linarith [pow_pos zr (n - 1)]) zP
       have zL : d0 ^ (n - 1) ≤ (extremalDepth n k) ^ (n - 1) := pow_le_pow_left₀ g4.le zN _
       exact mul_le_mul (mL y5 (by positivity)) zL
         (by positivity) (by positivity)
/-- **Theorem 13**: Sharp asymptotic scaling `d_n^*(k) = Theta_n(k^(-2/(n-1)))`. -/
theorem extremal_depth_asymptotic_scaling :
    (∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 2 ≤ k →
      (1 : ℝ) ≤ (4 * ((n : ℝ) - 1)) ^ (n - 1) * (k : ℝ) ^ 2 * (extremalDepth n k) ^ (n - 1) ∧
      (k : ℝ) ^ 2 * (extremalDepth n k) ^ (n - 1) ≤
        (2 * (n : ℝ)) ^ 2 * ((9 : ℝ) * (n : ℝ) ^ 2 / 2) ^ (n - 1)) ∧
    (∀ k : ℕ, 2 ≤ k →
      1 / (8 * (k : ℝ)) ≤ extremalDepth 3 k ∧ extremalDepth 3 k ≤ 108 / (k : ℝ)) := by
 refine ⟨fun n hn k hk => ⟨qY n k hn hk, ?_⟩, fun k hk => ⟨?_, ?_⟩⟩
 · rcases ePE hn hk with ⟨hd0, hd1, _⟩
   have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
   have hr : 0 < sqrt (2 * extremalDepth n k) := rP.mpr (by positivity)
   have hr2 : sqrt (2 * extremalDepth n k) ≤ sqrt 2 := sqrt_le_sqrt (by linarith)
   have hs2 : sqrt (2 : ℝ) ≤ n := lT (by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact sqrt_le_sqrt (by norm_num)) h2
   have hsn : sqrt ((n : ℝ) * (n - 1)) ≤ n :=
    sqrt_le_iff.mpr ⟨by positivity, by ring_nf; linarith only [h2]⟩
   have hb : 4 / (2 * sqrt (2 * extremalDepth n k) / sqrt ((n : ℝ) * (n - 1))) + 1 ≤
     3 * (n : ℝ) / sqrt (2 * extremalDepth n k) := by
    rw [div_div_eq_mul_div, show (4 : ℝ) * sqrt (n * (n - 1)) / (2 * sqrt (2 * extremalDepth n k))
      = 2 * sqrt (n * (n - 1)) / sqrt (2 * extremalDepth n k) by ring, div_add_one hr.ne']
    exact dR (by linarith) hr.le
   have hpk := lT (q1D n k hn hk) (mL (pow_le_pow_left₀ (by positivity) hb (n - 1)) (by positivity))
   have hsq : (k : ℝ) ^ 2 ≤
     (2 * (n : ℝ)) ^ 2 * ((9 : ℝ) * (n : ℝ) ^ 2 / 2 / extremalDepth n k) ^ (n - 1) := by
    have h0 : 0 ≤ (2 * (n : ℝ)) * (3 * (n : ℝ) / sqrt (2 * extremalDepth n k)) ^ (n - 1) := by
     positivity
    refine lT (pL (nW k) hpk 2) (le_of_eq ?_)
    rw [wP, ← pow_mul, mul_comm (n - 1) 2, pow_mul, vP, sS (by positivity)]; congr 2; ring
   have hdp : 0 < extremalDepth n k ^ (n - 1) := pow_pos hd0 _
   rwa [vP, ← mul_div_assoc, lD hdp] at hsq
 · have h := qY 3 k (by norm_num) hk; norm_num at h
   have hk0 : (0 : ℝ) < k := nC.mpr (by omega)
   rcases ePE (by norm_num : 2 ≤ 3) hk with ⟨hd0, _⟩
   rw [dI (by positivity)]
   have hp : 0 < 8 * (k : ℝ) * extremalDepth 3 k := by positivity
   nlinarith [show (8 * (k : ℝ) * extremalDepth 3 k) ^ 2 ≥ 1 by linarith]
 · have hk0 : (0 : ℝ) < k := nC.mpr (by omega)
   rcases ePE (by norm_num : 2 ≤ 3) hk with ⟨hd0, hd1, _⟩
   by_cases hk5 : k ≤ 4
   · have : (k : ℝ) ≤ 4 := by exact_mod_cast hk5
     rw [lD hk0]; nlinarith
   · have hd2 : extremalDepth 3 k ≤ 1 / 2 := by
      have hsp := extremal_depth_spectrum_and_rigidity (n := 3) (by norm_num)
      by_cases hk6 : k ≤ 6
      · rw [hsp.2.2.2.2.1 k (by omega) hk6]
      · rcases hsp.2.2.2.2.2.2.1 with ⟨ε, hε, he⟩; linarith [he k (by omega)]
     have hr : 0 < sqrt (2 * extremalDepth 3 k) := rP.mpr (by positivity)
     have hr1 : sqrt (2 * extremalDepth 3 k) ≤ 1 := by
      rw [← sqrt_one]; exact sqrt_le_sqrt (by linarith)
     have hs6 : 2 * sqrt (6 : ℝ) + 1 ≤ 6 := by
      nlinarith only [sS (show (0 : ℝ) ≤ 6 by norm_num), sQ (sqrt (6 : ℝ) - 5 / 2)]
     have hb : 4 / (2 * sqrt (2 * extremalDepth 3 k) / sqrt ((3 : ℝ) * (3 - 1))) + 1 ≤
       6 / sqrt (2 * extremalDepth 3 k) := by
      rw [show (3 : ℝ) * (3 - 1) = 6 by norm_num, div_div_eq_mul_div,
       show 4 * sqrt (6 : ℝ) / (2 * sqrt (2 * extremalDepth 3 k))
        = 2 * sqrt 6 / sqrt (2 * extremalDepth 3 k) by ring, div_add_one hr.ne']
      exact dR (by linarith) hr.le
     have hpk := lT (q1D 3 k (by norm_num) hk)
       (mL (pow_le_pow_left₀ (by positivity) hb 2) (by norm_num))
     rw [vP, sS (by positivity)] at hpk
     have g3 : (k : ℝ) ≤ 108 / extremalDepth 3 k := lT hpk (le_of_eq (by ring))
     rw [lD hd0] at g3; rw [lD hk0]; linarith [g3]
private noncomputable def aHo {n : ℕ} (A : Euc n ≃ᵃ[ℝ] Euc n) : Euc n ≃ₜ Euc n where
 toFun := A
 invFun := A.symm
 left_inv := A.left_inv
 right_inv := A.right_inv
 continuous_toFun := A.continuous_of_finiteDimensional
 continuous_invFun := A.symm.continuous_of_finiteDimensional
private lemma aCI {n : ℕ} {K : Set (Euc n)} (hK : iB K)
  (A : Euc n ≃ᵃ[ℝ] Euc n) : iB (A '' K) := by
 refine ⟨hK.1.image A.continuous_of_finiteDimensional, hK.2.1.affine_image A.toAffineMap, ?_⟩
 rcases hK.2.2 with ⟨x0, hx0⟩; let H := aHo A
 have hm : H x0 ∈ H '' interior K := ⟨x0, hx0, rfl⟩; rw [H.image_interior K] at hm; exact ⟨H x0, hm⟩
private lemma aJG {n : ℕ} (hn : 2 ≤ n) {K : Set (Euc n)}
  (hK : iB K) (A : Euc n ≃ᵃ[ℝ] Euc n) (k : ℕ) :
  affineJammingDepth K k ≤ affineJammingDepth (A '' K) k := by
 let S : Set ℝ := fun r => 0 < r ∧ r < 1 ∧ ∃ u : Fin k → Euc n, (∀ i, ‖u i‖ = 1) ∧
  Pairwise fun i j => Disjoint (surfaceCap K (u i) (r * directionalWidth K (u i)))
   (surfaceCap K (u j) (r * directionalWidth K (u j)))
 let S' : Set ℝ := fun r => 0 < r ∧ r < 1 ∧ ∃ u : Fin k → Euc n, (∀ i, ‖u i‖ = 1) ∧
  Pairwise fun i j => Disjoint (surfaceCap (A '' K) (u i) (r * directionalWidth (A '' K) (u i)))
   (surfaceCap (A '' K) (u j) (r * directionalWidth (A '' K) (u j)))
 have g5 : BddAbove S' := ⟨1, fun _ hr => hr.2.1.le⟩
 have hsub : S ⊆ S' := by
  rintro r ⟨hr0, hr1, u, hun, hdisj⟩
  have g7 : K.Nonempty := hK.2.2.mono iS0
  have hAK : iB (A '' K) := aCI hK A
  let H := aHo A
  let w : Fin k → Euc n := fun i => qG fun j => ⟪u i, A.symm.linear (eS j 1)⟫
  have g4 : ∀ (i : Fin k) (y : Euc n), ⟪w i, y⟫ = ⟪u i, A.symm.linear y⟫ := fun i y => by
   have hy : y = ∑ j : Fin n, y j • eS j 1 := by ext j; simp [eS, Pi.single_apply]
   conv_rhs => rw [hy, map_sum, iW]
   rw [qh]; exact sG rfl fun j _ => by simp [w, iSR, mul_comm]
  have g6 : ∀ (i : Fin k) (x : Euc n), ⟪w i, A x⟫ = ⟪u i, x⟫ - ⟪u i, A.symm 0⟫ := fun i x => by
   have hl : A.symm.linear (A x) = x - A.symm 0 := by
    have h1 := A.symm.map_vadd 0 (A x)
    simp only [vadd_eq_add, a0, AffineEquiv.symm_apply_apply] at h1; exact eq_sub_of_add_eq h1.symm
   rw [g4, hl, iBR]
  have hwn : ∀ i, 0 < ‖w i‖ := fun i => nP.mpr fun h0 => by
   have h1 := g4 i (A.linear (u i))
   have h2 : A.symm.linear (A.linear (u i)) = u i := by
    have h3 := A.symm.map_vadd (A 0) (A.linear (u i))
    rw [← A.map_vadd] at h3
    simp only [AffineEquiv.symm_apply_apply, vadd_eq_add, add_zero] at h3; exact h3.symm
   rw [h0, inner_zero_left, h2, rI, hun i, oP] at h1; norm_num at h1
  let u' : Fin k → Euc n := fun i => (1 / ‖w i‖) • w i
  have hu'n : ∀ i, ‖u' i‖ = 1 := fun i => by simp [u', nS, (hwn i).ne']
  have g3 : ∀ i : Fin k, supportHeight (A '' K) (u' i) =
      (1 / ‖w i‖) * (supportHeight K (u i) - ⟪u i, A.symm 0⟫) := fun i => by
    have yl : 0 < 1 / ‖w i‖ := oD.mpr (hwn i)
    refine lA ((qa hAK.1 (g7.image A) (u' i) _).mpr (by
      rintro _ ⟨x, hx, rfl⟩; simp only [u', iSL, cJ, g6]
      exact mL (by linarith [q4 hK.1 (u i) hx]) yl.le))
     (?_)
    rcases q8 hK.1 g7 (u i) with ⟨x, hx, zU⟩; have zD := q4 hAK.1 (u' i) ⟨x, hx, rfl⟩
    simp only [u', iSL, cJ, g6, zU] at zD; exact zD
  have ze : ∀ i : Fin k, supportHeight (A '' K) (-u' i) =
   (1 / ‖w i‖) * (supportHeight K (-u i) + ⟪u i, A.symm 0⟫) := fun i => by
   have yl : 0 < 1 / ‖w i‖ := oD.mpr (hwn i)
   refine lA ((qa hAK.1 (g7.image A) (-u' i) _).mpr (by
     rintro _ ⟨x, hx, rfl⟩; simp only [u', iNL, iSL, cJ, g6]
     have zD := q4 hK.1 (-u i) hx; rw [iNL] at zD
     linarith only [mL (by linarith only [zD] : -⟪u i, x⟫ + ⟪u i, A.symm 0⟫ ≤
      supportHeight K (-u i) + ⟪u i, A.symm 0⟫) (oD.mpr (hwn i)).le]))
    (?_)
   rcases q8 hK.1 g7 (-u i) with ⟨x, hx, zU⟩; have zD := q4 hAK.1 (-u' i) ⟨x, hx, rfl⟩
   simp only [u', iNL, iSL, cJ, g6] at zD; rw [iNL] at zU
   linarith only [zD, cA ((1 / ‖w i‖) * ·) zU]
  have zV : ∀ i : Fin k,
   directionalWidth (A '' K) (u' i) = (1 / ‖w i‖) * directionalWidth K (u i) := fun i => by
   simp only [directionalWidth, g3, ze]; ring
  refine ⟨hr0, hr1, u', hu'n, fun i j yx => dJ.mpr fun y ye yo => ?_⟩
  have zw : frontier (A '' K) = A '' frontier K := (H.image_frontier K).symm
  have yy : y ∈ A '' frontier K := by rw [← zw]; exact ye.1
  rcases yy with ⟨x, zT, rfl⟩
  have zu : ∀ l : Fin k,
    A x ∈ surfaceCap (A '' K) (u' l) (r * directionalWidth (A '' K) (u' l)) →
   x ∈ surfaceCap K (u l) (r * directionalWidth K (u l)) := fun l hl => by
   refine ⟨zT, ?_⟩
   have y8 := hl.2; simp only [g3 l, zV l, u', iSL, cJ, g6] at y8
   have yl : 0 < 1 / ‖w l‖ := oD.mpr (hwn l)
   have zv : (1 / ‖w l‖) * (supportHeight K (u l) - r * directionalWidth K (u l) -
    ⟪u l, A.symm 0⟫) < (1 / ‖w l‖) * (⟪u l, x⟫ - ⟪u l, A.symm 0⟫) := by linarith
   linarith [lt_of_mul_lt_mul_left zv yl.le]
  have := hn; exact dJ.mp (hdisj yx) (zu i ye) (zu j yo)
 by_cases zC : S.Nonempty
 · exact csSup_le_csSup g5 zC hsub
 · change sSup S ≤ sSup S'; rw [nE.mp zC, kF]
   exact Real.sSup_nonneg fun _ hr => hr.1.le
private lemma q01 {n : ℕ} (hn : 2 ≤ n) {K : Set (Euc n)} (hK : iB K) {k : ℕ} (hk : 2 ≤ k) :
  0 ≤ affineJammingDepth K k ∧ affineJammingDepth K k ≤ 1 / 2 := by
 refine ⟨Real.sSup_nonneg fun _ hr => hr.1.le, ?_⟩
 let S : Set ℝ := {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ u : Fin k → Euc n,
  (∀ i : Fin k, ‖u i‖ = 1) ∧
  Pairwise (fun i j : Fin k => Disjoint (surfaceCap K (u i) (r * directionalWidth K (u i)))
    (surfaceCap K (u j) (r * directionalWidth K (u j))))}
 have zd : ∀ r ∈ S, r ≤ 1 / 2 := by
  rintro r ⟨zc, _, u, z6, z2⟩; by_contra ze
  have z4 : 1 / 2 < r := lO ze
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have zi : i0 ≠ i1 := fun h => by have := cA Fin.val h; simp [i0, i1] at this
  have zb := (q3 hn hK.1 (z6 i0) (z6 i1) _ _).mp (z2 zi); have z0 : K.Nonempty := hK.2.2.mono iS0
  rcases q8 hK.1 z0 (u i0) with ⟨v0, z9, zh⟩; rcases q8 hK.1 z0 (u i1) with ⟨v1, z8, zg⟩
  let z5 : Euc n := (1 / 2 : ℝ) • v0 + (1 / 2 : ℝ) • v1
  have z1 : z5 ∈ K := hK.2.1 z9 z8 (by norm_num) (by norm_num) (by norm_num)
  have z3 : ∀ (a : Fin k) (va vb : Euc n), vb ∈ K → ⟪u a, va⟫ = supportHeight K (u a) →
   z5 = (1 / 2 : ℝ) • va + (1 / 2 : ℝ) • vb →
   z5 ∈ solidCap K (u a) (r * directionalWidth K (u a)) :=
   fun a va vb za zf z7 => by
    refine ⟨z1, ?_⟩
    have hw0 : 0 < directionalWidth K (u a) := qE hK (z6 a)
    have hnb : -⟪u a, vb⟫ ≤ supportHeight K (-u a) := by simpa only [iNL] using q4 hK.1 (-u a) za
    have hwa : supportHeight K (u a) - ⟪u a, vb⟫ ≤ directionalWidth K (u a) := by
     simp only [directionalWidth]; linarith
    rw [z7, iAR, iSR, iSR, zf]; have := zc; nlinarith
  exact dJ.mp zb (z3 i0 v0 v1 z8 zh rfl) (z3 i1 v1 v0 z9 zg (add_comm _ _))
 by_cases z0 : S.Nonempty
 · exact uL z0 zd
 · change sSup S ≤ 1 / 2; rw [nE.mp z0, kF]; norm_num
private lemma q0a {n : ℕ} (hn : 2 ≤ n) {K : Set (Euc n)} (hK : iB K) :
  affineJammingDepth K (n + 1) = 1 / 2 ↔ iS K := by
 have zD := q01 hn hK (k := n + 1) (by omega); have zk : K.Nonempty := hK.2.2.mono iS0
 constructor
 · intro yg
   have zN : ∀ m : ℕ, ∃ u : Fin (n + 1) → Euc n, (∀ i, ‖u i‖ = 1) ∧ Pairwise fun i j =>
     Disjoint (solidCap K (u i) ((1 / 2 - 1 / ((m : ℝ) + 3)) * directionalWidth K (u i)))
      (solidCap K (u j) ((1 / 2 - 1 / ((m : ℝ) + 3)) * directionalWidth K (u j))) :=
    fun m => by
     let rm : ℝ := 1 / 2 - 1 / ((m : ℝ) + 3)
     have zn : rm < affineJammingDepth K (n + 1) := by
      rw [yg]; simp only [rm]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 3) by positivity]
     have y5 : 0 < rm := by
      have : 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
       one_div_le_one_div_of_le (by norm_num) (by linarith [nW (α := ℝ) m])
      simp only [rm]; linarith
     have zL : ({r : ℝ | 0 < r ∧ r < 1 ∧ ∃ u : Fin (n + 1) → Euc n,
      (∀ i, ‖u i‖ = 1) ∧ Pairwise fun i j =>
       Disjoint (surfaceCap K (u i) (r * directionalWidth K (u i)))
        (surfaceCap K (u j) (r * directionalWidth K (u j)))}.Nonempty) := by
      by_contra zT
      have h0 : affineJammingDepth K (n + 1) = 0 := by simp [affineJammingDepth, nE.mp zT]
      linarith
     rcases exists_lt_of_lt_csSup zL zn with ⟨r, ⟨_, _, u, zj, zh⟩, ye⟩
     refine ⟨u, zj, fun i j zp => ?_⟩
     have y4 := (q3 hn hK.1 (zj i) (zj j) _ _).mp (zh zp)
     refine dJ.mpr fun x zl zr => dJ.mp y4 ⟨zl.1, ?_⟩ ⟨zr.1, ?_⟩
     · change supportHeight K (u i) - r * directionalWidth K (u i) < ⟪u i, x⟫
       linarith only [show supportHeight K (u i) - rm * directionalWidth K (u i) < ⟪u i, x⟫
        from zl.2, mL ye.le (qE hK (zj i)).le]
     · change supportHeight K (u j) - r * directionalWidth K (u j) < ⟪u j, x⟫
       linarith only [show supportHeight K (u j) - rm * directionalWidth K (u j) < ⟪u j, x⟫
        from zr.2, mL ye.le (qE hK (zj j)).le]
   choose useq huseq_n huseq_d using zN
   let Ω : Set (Fin (n + 1) → Euc n) := Set.univ.pi fun _ => sphere (0 : Euc n) 1
   have hΩc : IsCompact Ω := isCompact_univ_pi fun _ => isCompact_sphere 0 1
   rcases hΩc.tendsto_subseq (x :=
     useq) (fun m i _ => by simp [huseq_n m i]) with ⟨u, huΩ, φ, hφ, zQ⟩
   have zj : ∀ i : Fin (n + 1), ‖u i‖ = 1 := fun i =>
    by simpa using huΩ i (Set.mem_univ i)
   have z9 : ∀ i : Fin (n + 1), Tendsto (fun m => useq (φ m) i) atTop
    (nhds (u i)) := fun i => (kQ i).continuousAt.tendsto.comp zQ
   have zO : Continuous (supportHeight K) := q05 hK.1 zk
   have y0 : Continuous (directionalWidth K) := zO.add (zO.comp continuous_neg)
   have zh : Pairwise fun i j : Fin (n + 1) =>
    Disjoint (solidCap K (u i) ((1 / 2) * directionalWidth K (u i)))
     (solidCap K (u j) ((1 / 2) * directionalWidth K (u j))) := fun i j zp =>
    dJ.mpr fun x zl zr => by
     have zx : Tendsto (fun m : ℕ => (1 / 2 : ℝ) - 1 / ((φ m : ℝ) + 3)) atTop (nhds (1 / 2)) := by
      have y3 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 3)) atTop (nhds 0) := by
       have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
       refine this.congr fun m => ?_
       dsimp; push_cast; ring
      simpa using tendsto_const_nhds.sub (y3.comp hφ.tendsto_atTop)
     have zY : ∀ l : Fin (n + 1), x ∈ solidCap K (u l) ((1 / 2) * directionalWidth K (u l)) →
      ∀ᶠ m in atTop, x ∈ solidCap K (useq (φ m) l)
       ((1 / 2 - 1 / ((φ m : ℝ) + 3)) * directionalWidth K (useq (φ m) l)) :=
      fun l hl => by
       have y2 : Tendsto (fun m => supportHeight K (useq (φ m) l) -
        (1 / 2 - 1 / ((φ m : ℝ) + 3)) * directionalWidth K (useq (φ m) l))
        atTop (nhds (supportHeight K (u l) - (1 / 2) * directionalWidth K (u l))) :=
        (zO.continuousAt.tendsto.comp (z9 l)).sub (zx.mul (y0.continuousAt.tendsto.comp (z9 l)))
       have y1 : Tendsto (fun m => ⟪useq (φ m) l, x⟫) atTop (nhds ⟪u l, x⟫) :=
        ((cI.inner cC).continuousAt.tendsto.comp (z9 l))
       exact ((tendsto_order.mp (y1.sub y2)).1 0 (bP.mpr hl.2)).mono fun m hm => ⟨hl.1, bP.mp hm⟩
     rcases ((zY i zl).and (zY j zr)).exists with ⟨m, yd, yc⟩; exact dJ.mp (huseq_d (φ m) zp) yd yc
   have z3 : ∀ i, 0 < directionalWidth K (u i) := fun i => qE hK (zj i)
   let lam : Fin (n + 1) → Euc n → ℝ := fun i x =>
    (⟪u i, x⟫ + supportHeight K (-u i)) / directionalWidth K (u i)
   have z2 : ∀ i, ∀ x ∈ K, 0 ≤ lam i x ∧ lam i x ≤ 1 := fun i x hx => by
    have h1 : -⟪u i, x⟫ ≤ supportHeight K (-u i) := by simpa only [iNL] using q4 hK.1 (-u i) hx
    have h2 : ⟪u i, x⟫ ≤ supportHeight K (u i) := q4 hK.1 (u i) hx
    exact ⟨dN (by linarith) (z3 i).le,
      (kX (z3 i)).mpr (by simp only [directionalWidth]; linarith)⟩
   have z8 : ∀ i, ∀ x ∈ K, 1 / 2 < lam i x →
    x ∈ solidCap K (u i) ((1 / 2) * directionalWidth K (u i)) := fun i x hx zI => by
    refine ⟨hx, ?_⟩
    have h1 := (lt_div_iff₀ (z3 i)).mp zI; simp only [directionalWidth] at h1 ⊢; linarith
   have z7 : ∀ (i : Fin (n + 1)) (x y : Euc n) (t : ℝ),
    lam i ((1 - t) • x + t • y) = (1 - t) * lam i x + t * lam i y := fun i x y t => by
    simp only [lam, iAR, iSR]; field_simp [(z3 i).ne']; ring
   have zv : ∀ i : Fin (n + 1), ∃ x ∈ K, ⟪u i, x⟫ = supportHeight K (u i) :=
    fun i => q8 hK.1 zk (u i)
   choose v zi hvu using zv
   have z0 : ∀ i, lam i (v i) = 1 := fun i => by simp only [lam, hvu i]; exact div_self (z3 i).ne'
   have z4 : ∀ i j : Fin (n + 1), i ≠ j → lam i (v j) = 0 := fun i j zp => by
    by_contra yb
    have y8 : 0 < lam i (v j) := k2 (z2 i (v j) (zi j)).1 (Ne.symm yb)
    have zR : lam i (v j) ≤ 1 := (z2 i (v j) (zi j)).2
    let ε : ℝ := min (1 / 4) (lam i (v j) / 4)
    have hεp : 0 < ε := lt_min (by norm_num) (by linarith); have hε1 : ε ≤ 1 / 4 := mI _ _
    have hε2 : ε ≤ lam i (v j) / 4 := mJ _ _
    let t : ℝ := 1 / 2 + ε
    let p : Euc n := (1 - t) • v i + t • v j
    have zX : p ∈ K := hK.2.1 (zi i) (zi j) (by simp only [t]; linarith)
      (by simp only [t]; linarith) (by ring)
    have ya : 1 / 2 < lam i p := by simp only [p, z7, z0 i, t]; nlinarith only [hε2, hεp]
    have y9 : 1 / 2 < lam j p := by
     simp only [p, z7, z0 j, t]; nlinarith only [(z2 j (v i) (zi i)).1, hε1, hεp]
    exact dJ.mp (zh zp) (z8 i p zX ya) (z8 j p zX y9)
   have zd : ∀ (i j : Fin (n + 1)),
    ⟪u i, v j - v 0⟫ / directionalWidth K (u i) = lam i (v j) - lam i (v 0) := fun i j => by
    simp only [lam, iBR]; field_simp [(z3 i).ne']; ring
   let g3 : Fin n → Euc n := fun r => v r.succ - v 0
   have zo : LinearIndependent ℝ g3 := kW.mpr fun c hc s => by
    have h0 : ⟪u s.succ, ∑ r : Fin n, c r • g3 r⟫ / directionalWidth K (u s.succ) = 0 := by
     rw [hc, inner_zero_right, zero_div]
    rw [iW, fD] at h0
    have zw : ∀ r : Fin n, ⟪u s.succ, c r • g3 r⟫ / directionalWidth K (u s.succ) =
      if r = s then c s else 0 := fun r => by
     rw [iSR, mul_div_assoc, zd, z4 s.succ 0 (Fin.succ_ne_zero s), sub_zero]
     by_cases zG : r = s
     · rw [kI zG, zG, z0, mO]
     · rw [kH zG, z4 s.succ r.succ (fun h => zG (Fin.succ_injective _ h).symm), m0]
    simp only [zw, sum_ite_eq', mU, ↓reduceIte] at h0; exact h0
   have zq : AffineIndependent ℝ v := by
    rw [kB ℝ v (0 : Fin (n + 1))]
    refine kW.mpr fun c hc ⟨j, zS⟩ => ?_
    let r0 : Fin n := j.pred zS
    have hc' : ∑ r : Fin n, c ⟨r.succ, Fin.succ_ne_zero r⟩ • g3 r = 0 := by
     rw [← hc]
     refine Fintype.sum_equiv
      { toFun := fun r : Fin n => ⟨r.succ, Fin.succ_ne_zero r⟩
        invFun := fun x => x.1.pred x.2
        left_inv := fun r => Fin.pred_succ r
        right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) } _ _ fun _ => rfl
    have h0 := kW.mp zo _ hc' r0
    have he : (⟨r0.succ, Fin.succ_ne_zero r0⟩ : {x : Fin (n + 1) // x ≠ 0}) = ⟨j, zS⟩ :=
     Subtype.ext (Fin.succ_pred j zS)
    rwa [he] at h0
   have zb : span ℝ (sR g3) = ⊤ := eq_top_of_finrank_eq (by rw [finrank_span_eq_card zo, fE, fF])
   refine ⟨v, zq, Set.Subset.antisymm (fun x zJ => ?_)
    (cM (by rintro _ ⟨i, rfl⟩; exact zi i) hK.2.1)⟩
   let B : Module.Basis (Fin n) ℝ (Euc n) := Module.Basis.mk zo zb.ge
   let c : Fin n → ℝ := B.repr (x - v 0)
   have zC : ∑ r : Fin n, c r • g3 r = x - v 0 := by
    simpa [B, c, g3] using B.sum_repr (x - v 0)
   let μ : Fin (n + 1) → ℝ := Fin.cases (1 - ∑ r : Fin n, c r) c
   have hμsum : ∑ i : Fin (n + 1), μ i = 1 := by rw [Fin.sum_univ_succ]; simp [μ]
   have hμx : ∑ i : Fin (n + 1), μ i • v i = x := by
    rw [Fin.sum_univ_succ]
    simp only [μ, Fin.cases_zero, Fin.cases_succ, sub_smul, one_smul, sum_smul]
    have zc : (∑ r : Fin n, c r • v r.succ) - (∑ r : Fin n, c r • v 0) = x - v 0 := by
     rw [← sSD]; simpa [g3, smul_sub] using zC
    have zE := cA (fun z => v 0 + (z + ∑ r : Fin n, c r • v 0)) zc
    simp only [sub_add_cancel] at zE
    calc v 0 - ∑ r, c r • v 0 + ∑ r, c r • v r.succ
          = v 0 + (x - v 0 + ∑ r, c r • v 0) - ∑ r, c r • v 0 := by rw [← zE]; abel
      _ = x := by abel
   have hμ_eq : ∀ i : Fin (n + 1), μ i = lam i x := fun i => by
    have h1 : lam i x = ∑ j : Fin (n + 1), μ j * lam i (v j) := by
     simp only [lam]; rw [← hμx, iW]
     have hs : supportHeight K (-u i) = ∑ j : Fin (n + 1), μ j * supportHeight K (-u i) := by
      rw [← sum_mul, hμsum, oM]
     conv_lhs => rw [hs]
     rw [← sAD, fD]
     refine sG rfl fun j _ => ?_
     rw [iSR]; field_simp [(z3 i).ne']
    rw [h1, sum_eq_single i]
    · rw [z0 i, mO]
    · intro j _ zB; rw [z4 i j zB.symm, m0]
    · simp
   rw [_root_.convexHull_eq]
   exact ⟨Fin (n + 1), univ, μ, v, fun i _ => by rw [hμ_eq i]; exact (z2 i x zJ).1,
    hμsum, fun i _ => ⟨i, rfl⟩, by
     rw [Finset.centerMass_eq_of_sum_1 _ _ hμsum]; exact hμx⟩
 · rintro ⟨v, zq, zF⟩
   let g3 : Fin n → Euc n := fun r => v r.succ - v 0
   have zo : LinearIndependent ℝ g3 := by
    have h1 := (kB ℝ v (0 : Fin (n + 1))).mp zq
    exact h1.comp (fun r : Fin n => ⟨r.succ, Fin.succ_ne_zero r⟩)
     fun r1 r2 h => Fin.succ_injective _ (cA Subtype.val h)
   have zb : span ℝ (sR g3) = ⊤ := eq_top_of_finrank_eq (by rw [finrank_span_eq_card zo, fE, fF])
   let B : Module.Basis (Fin n) ℝ (Euc n) := Module.Basis.mk zo zb.ge
   have zZ : ∀ r : Fin n, B r = g3 r := Module.Basis.mk_apply zo zb.ge
   let zf : Fin (n + 1) → (Euc n →ₗ[ℝ] ℝ) := Fin.cases (B.constr ℝ fun _ : Fin n => (-1 : ℝ))
    (fun s : Fin n => B.constr ℝ fun r : Fin n => if r = s then (1 : ℝ) else 0)
   let z : Fin (n + 1) → Euc n := fun i => qG fun j => zf i (eS j (1 : ℝ))
   have zu : ∀ (i : Fin (n + 1)) (y : Euc n), ⟪z i, y⟫ = zf i y := fun i y => by
    have hy : y = ∑ j : Fin n, y j • eS j (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [hy, map_sum]
    rw [qh]
    refine sG rfl fun j _ => ?_
    simp [z, mul_comm]
   let lam : Fin (n + 1) → Euc n → ℝ := fun i x => (if i = 0 then (1 : ℝ) else 0) + ⟪z i, x - v 0⟫
   have z1 : ∀ i j : Fin (n + 1), lam i (v j) = if j = i then 1 else 0 := fun i j => by
    simp only [lam, zu]
    refine Fin.cases ?_ (fun s => ?_) i
    · refine Fin.cases (by simp) (fun r => ?_) j
      have hd : zf 0 (g3 r) = -1 := by
       simp only [zf, Fin.cases_zero, ← zZ r, Module.Basis.constr_basis]
      simp [Fin.succ_ne_zero, g3] at hd ⊢; linarith
    · refine Fin.cases (by simp [(Fin.succ_ne_zero s).symm]) (fun r => ?_) j
      have hd : zf s.succ (g3 r) = if r = s then 1 else 0 := by
       simp only [zf, Fin.cases_succ, ← zZ r, Module.Basis.constr_basis]
      simp only [Fin.succ_ne_zero, ↓reduceIte, zA, Fin.succ_inj]; exact hd
   have zt : ∀ i : Fin (n + 1), 0 < ‖z i‖ := fun i => nP.mpr fun h0 => by
    obtain ⟨j, zB⟩ : ∃ j : Fin (n + 1), j ≠ i :=
     if hi : i = 0 then ⟨⟨1, by omega⟩, fun h => by
      have := cA Fin.val (h.trans hi); simp at this⟩ else ⟨0, Ne.symm hi⟩
    have h1 := z1 i i; have h2 := z1 i j
    simp only [lam, h0, inner_zero_left, a0, ↓reduceIte, kH zB] at h1 h2; linarith
   have za : ∀ x ∈ K, (∀ i, 0 ≤ lam i x) ∧ ∑ i : Fin (n + 1), lam i x = 1 := by
    have ze : Convex ℝ {x : Euc n | (∀ i, 0 ≤ lam i x) ∧ ∑ i, lam i x = 1} := by
     intro x hx y hy a b ha hb zV
     have zz : ∀ i, lam i (a • x + b • y) = a * lam i x + b * lam i y := fun i => by
      have zc : a • x + b • y - v 0 = a • (x - v 0) + b • (y - v 0) := by
       rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, zV, one_smul]
      simp only [lam, zc, iAR, iSR]
      have h1 : (if i = 0 then (1 : ℝ) else 0) =
       (if i = 0 then (1 : ℝ) else 0) * (a + b) := by rw [zV, mO]
      conv_lhs => rw [h1]
      ring
     refine ⟨fun i => by
      rw [zz i]; exact add_nonneg (mN ha (hx.1 i)) (mN hb (hy.1 i)), ?_⟩
     simp only [zz, sAD, ← mK, hx.2, hy.2, mO, zV]
    have zc := cM (s := sR v) (by
     rintro _ ⟨j, rfl⟩
     exact ⟨fun i => by rw [z1]; split_ifs <;> norm_num,
      by simp [z1]⟩) ze
    rw [← zF] at zc; exact fun x hx => zc hx
   let u : Fin (n + 1) → Euc n := fun i => (1 / ‖z i‖) • z i
   have zj : ∀ i, ‖u i‖ = 1 := fun i => by rw [nS, nA, aP (oD.mpr (zt i)), oC (zt i).ne']
   have z5 : ∀ (i : Fin (n + 1)) (x : Euc n),
    ⟪u i, x⟫ = (1 / ‖z i‖) * (lam i x - (if i = 0 then 1 else 0) + ⟪z i, v 0⟫) :=
    fun i x => by simp only [u, lam, iSL, cJ, iBR]; ring
   have zi : ∀ j, v j ∈ K := fun j => zF ▸ sCH _ ⟨j, rfl⟩
   have z6 : ∀ i, supportHeight K (u i) =
    (1 / ‖z i‖) * (1 - (if i = 0 then 1 else 0) + ⟪z i, v 0⟫) := fun i => by
    have zU : 0 < 1 / ‖z i‖ := oD.mpr (zt i)
    refine lA ((qa hK.1 zk (u i) _).mpr fun x hx => by
      rw [z5 i x]; refine mL ?_ zU.le
      rcases za x hx with ⟨zy, zm⟩
      have zR : lam i x ≤ 1 := by rw [← zm]; exact k3 (fun l _ => zy l) (mU i)
      linarith)
     (by have h := q4 hK.1 (u i) (zi i)
         rw [z5 i (v i), z1 i i, kI rfl] at h; exact h)
   have zg : ∀ i, supportHeight K (-u i) =
    (1 / ‖z i‖) * ((if i = 0 then 1 else 0) - ⟪z i, v 0⟫) := fun i => by
    have zU : 0 < 1 / ‖z i‖ := oD.mpr (zt i)
    obtain ⟨j, zB⟩ : ∃ j : Fin (n + 1), j ≠ i :=
     if hi : i = 0 then ⟨⟨1, by omega⟩, fun h => by
      have := cA Fin.val (h.trans hi); simp at this⟩ else ⟨0, Ne.symm hi⟩
    refine lA ((qa hK.1 zk (-u i) _).mpr fun x hx => by
      rw [iNL, z5 i x]; linarith only [mN zU.le ((za x hx).1 i)])
     (by have h := q4 hK.1 (-u i) (zi j)
         rw [iNL, z5 i (v j), z1 i j, kH zB] at h; linarith)
   have zK : ∀ i, directionalWidth K (u i) = 1 / ‖z i‖ := fun i => by
    simp only [directionalWidth, z6, zg]; ring
   refine lA zD.2 (lG fun ye => ?_)
   let r : ℝ := (affineJammingDepth K (n + 1) + 1 / 2) / 2
   have y6 : 0 < r := by simp only [r]; linarith [zD.1]
   have zH : r < 1 / 2 := by simp only [r]; linarith
   have zP : r ∈ {r' : ℝ | 0 < r' ∧ r' < 1 ∧ ∃ u' : Fin (n + 1) → Euc n,
    (∀ i, ‖u' i‖ = 1) ∧ Pairwise fun i j =>
     Disjoint (surfaceCap K (u' i) (r' * directionalWidth K (u' i)))
      (surfaceCap K (u' j) (r' * directionalWidth K (u' j)))} := by
    refine ⟨y6, by linarith, u, zj, fun i j zp =>
     dJ.mpr fun x zl zr => ?_⟩
    have zJ : x ∈ K := hK.1.isClosed.closure_eq ▸ zl.1.1
    have zI : ∀ l, x ∈ surfaceCap K (u l) (r * directionalWidth K (u l)) → 1 / 2 < lam l x :=
     fun l hl => by
      have h2 := hl.2; rw [z6 l, zK l, z5 l x] at h2
      have zU : 0 < 1 / ‖z l‖ := oD.mpr (zt l); nlinarith only [h2, zU, zH]
    have hi := zI i zl; have hj := zI j zr; rcases za x zJ with ⟨zy, zm⟩
    have zW : lam i x + lam j x ≤ 1 := by
     have y7 : lam i x + lam j x = ∑ l ∈ ({i, j} : Finset (Fin (n + 1))), lam l x :=
      (sK (f := fun l => lam l x) zp).symm
     rw [← zm, y7]; exact sO (sV _) fun l _ _ => zy l
    linarith
   have yf : r ≤ affineJammingDepth K (n + 1) := sU ⟨1, fun _ h => h.2.1.le⟩ zP
   simp only [r] at yf; linarith
private lemma q08 {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) :
  affineJammingDepth (cB (0 : Euc n) 1) k = jammingDepth (cB (0 : Euc n) 1) k / 2 := by
 let B : Set (Euc n) := cB 0 1
 have hB : iB B := (qg (by omega)).1
 have z0 : ∀ u : Euc n, ‖u‖ = 1 → directionalWidth B u = 2 := fun u hu => by
  have z8 : ‖-u‖ = 1 := by rwa [norm_neg]
  simp only [B, directionalWidth, qp hu, qp z8]; norm_num
 refine lA ?_ ?_
 · let S := {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ u : Fin k → Euc n,
    (∀ i, ‖u i‖ = 1) ∧ Pairwise fun i j =>
     Disjoint (surfaceCap B (u i) (r * directionalWidth B (u i)))
      (surfaceCap B (u j) (r * directionalWidth B (u j)))}
   by_cases z6 : S.Nonempty
   · refine uL z6 ?_
     rintro r ⟨hr0, hr1, u, z2, z3⟩
     have z1 : iA B u (2 * r) := ⟨by linarith, fun i => ⟨z2 i, by rw [z0 (u i) (z2 i)]; linarith⟩,
       fun i j z4 => by
        have h1 := z0 (u i) (z2 i); have h2 := z0 (u j) (z2 j)
        have hd : Disjoint (surfaceCap B (u i) (r * directionalWidth B (u i)))
         (surfaceCap B (u j) (r * directionalWidth B (u j))) := z3 z4
        rwa [h1, h2, mul_comm r 2] at hd⟩
     have hle := qe (by omega) hB.1 z1; linarith
   · change sSup S ≤ _; rw [nE.mp z6, kF]
     exact dN (q0t hB.1 (by omega)) (by norm_num)
 · have z9 : 0 < jammingDepth B k := q00 hn (by omega); rcases q0F hn hk hB z9 with ⟨u, z1⟩
   have z2 : ∀ i, ‖u i‖ = 1 := fun i => (z1.2.1 i).1
   have z5 : jammingDepth B k < 2 := by have h := (z1.2.1 ⟨0, by omega⟩).2; rwa [z0 _ (z2 _)] at h
   refine sU ⟨1, fun _ h => h.2.1.le⟩ ⟨by linarith, by linarith, u, z2, fun i j z4 => ?_⟩
   have z7 : ∀ l, jammingDepth B k / 2 * directionalWidth B (u l) = jammingDepth B k :=
    fun l => by rw [z0 _ (z2 l)]; ring
   change Disjoint (surfaceCap B (u i) _) (surfaceCap B (u j) _); rw [z7 i, z7 j]; exact z1.2.2 z4
private lemma q0z {n : ℕ} (hn : 2 ≤ n) : jammingDepth (cB (0 : Euc n) 1) 3 = 1 / 2 ∧
  (3 ≤ n → jammingDepth (cB (0 : Euc n) 1) 4 = 1 - 1 / sqrt 3) := by
 let B : Set (Euc n) := cB 0 1
 have hB : iB B := (qg (by omega)).1; have z2 := (polytope_vertex_dichotomy_and_ball_pos hn).2.2.2
 have z1 : ∀ (k : ℕ) (hk : 2 ≤ k) (d : ℝ), 0 < d → (1 - d) ^ 2 = (1 - 1 / ((k : ℝ) - 1)) / 2 →
  jammingDepth B k ≤ d := fun k hk d z5 z0 => by
  refine qm z5.le fun u d' z9 => ?_
  have zg : d' ≤ 1 := lT (qe (by omega) hB.1 z9)
    (lT (qR hB.1 (by omega) hk) (by
      rw [(tA1 hn hB).2.2.2.2]; have : diam B ≤ 2 * 1 := diam_closedBall zero_le_one
      linarith))
  rcases (z2 k u d' hk zg).mp z9 with ⟨_, z6, z7⟩
  by_cases zj : d' ≤ d
  · exact zj
  have hgt : d < d' := lO zj; have zh : 1 - d' < 1 - d := (by linarith)
  have zc : (1 - d') ^ 2 < (1 - 1 / ((k : ℝ) - 1)) / 2 := by
   rw [← z0]
   by_cases zi : 0 ≤ 1 - d'
   · exact sq_lt_sq' (by linarith) zh
   · linarith
  have z4 : ∀ i j : Fin k, i ≠ j → ⟪u i, u j⟫ < -(1 / ((k : ℝ) - 1)) := fun i j ze => by
   have hp := z7 i j ze
   have zi : 0 ≤ (1 + ⟪u i, u j⟫) / 2 := by
    have hcs := neg_le_of_abs_le (by simpa [z6 i, z6 j] using abs_real_inner_le_norm (u i) (u j))
    linarith
   have zn : sqrt ((1 + ⟪u i, u j⟫) / 2) < 1 - d := by linarith
   have zl := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((1 + ⟪u i, u j⟫) / 2)]) zn
   rw [sS zi, z0] at zl; linarith
  have za : (0 : ℝ) ≤ ‖∑ i : Fin k, u i‖ ^ 2 := sQ _
  have zo : ‖∑ i : Fin k, u i‖ ^ 2 = (k : ℝ) + ∑ i : Fin k, ∑ j ∈ univ.erase i, ⟪u i, u j⟫ := by
   rw [← rI, sI]; simp only [iW]
   have z3 : ∀ i : Fin k, (∑ j : Fin k, ⟪u i, u j⟫) =
    1 + ∑ j ∈ univ.erase i, ⟪u i, u j⟫ := fun i => by
    rw [← aE _ _ (mU i), rI, z6 i, oP]
   simp_rw [z3]; rw [sAD, sC, fC, fF, nU, mO]
  have zb : (∑ i : Fin k, ∑ j ∈ univ.erase i, ⟪u i, u j⟫) < -(k : ℝ) := by
   have zd : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); linarith
   calc (∑ i : Fin k, ∑ j ∈ univ.erase i, ⟪u i, u j⟫)
         < ∑ i : Fin k, ∑ _j ∈ univ.erase i, (-(1 / ((k : ℝ) - 1))) :=
          sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mU _⟩ fun i _ =>
           sum_lt_sum_of_nonempty (by
            by_cases hi : i = ⟨0, by omega⟩
            · exact ⟨⟨1, by omega⟩, eE.mpr ⟨fun h => by
               have := cA Fin.val (h.trans hi); simp at this, mU _⟩⟩
            · exact ⟨⟨0, by omega⟩, eE.mpr ⟨Ne.symm hi, mU _⟩⟩)
            fun j hj => z4 i j (eE.mp hj).1.symm
     _ = -(k : ℝ) := by
         have zp : ∀ i : Fin k, ((univ.erase i).card : ℝ) = (k : ℝ) - 1 := fun i => by
          rw [cE (mU i), fC, fF, nB (by omega), nO]
         simp only [sC, nU, zp, mul_neg, kC zd.ne', fC, fF, mO]
  linarith
 have qY : ∀ (k : ℕ) (hk : 2 ≤ k) (z8 : k ≤ n + 1) (d : ℝ),
  0 < d → d < 1 → (1 - d) ^ 2 = (1 - 1 / ((k : ℝ) - 1)) / 2 →
  d ≤ jammingDepth B k := fun k hk z8 d z5 zf z0 => by
  rcases q0q hk z8 with ⟨u, z6, zk⟩
  refine qe (by omega) hB.1
    ((z2 k u d hk zf.le).mpr ⟨z5, z6, fun i j ze => ?_⟩)
  rw [zk i j ze]; have he : (1 + -(1 / ((k : ℝ) - 1))) / 2 = (1 - d) ^ 2 := (by rw [z0]; ring)
  rw [he, sqrt_sq (by linarith)]; linarith
 refine ⟨lA (z1 3 (by norm_num) (1 / 2) (by norm_num) (by norm_num))
   (qY 3 (by norm_num) (by omega) (1 / 2) (by norm_num) (by norm_num) (by norm_num)),
   fun hn3 => ?_⟩
 have zm : (1 : ℝ) < sqrt 3 := by rw [lt_sqrt (by norm_num)]; norm_num
 have z5 : (0 : ℝ) < 1 - 1 / sqrt 3 := by
  have : 1 / sqrt (3 : ℝ) < 1 := (div_lt_one (by linarith)).mpr zm; linarith
 have zf : (1 : ℝ) - 1 / sqrt 3 < 1 := by have : (0 : ℝ) < 1 / sqrt 3 := (by positivity); linarith
 have z0 : (1 - (1 - 1 / sqrt (3 : ℝ))) ^ 2 = (1 - 1 / ((4 : ℕ) - 1 : ℝ)) / 2 := by
  rw [show 1 - (1 - 1 / sqrt (3 : ℝ)) = 1 / sqrt 3 by ring, vP,
   sS (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
 exact lA (z1 4 (by norm_num) _ z5 z0)
   (qY 4 (by norm_num) (by omega) _ z5 zf z0)
private lemma q0b {n : ℕ} (hn : 2 ≤ n) {K : Set (Euc n)} (hK : iB K) (zj : iC K) :
  1 / 4 ≤ affineJammingDepth K 3 := by
 rcases zj with ⟨c, hc⟩
 let A : Euc n ≃ᵃ[ℝ] Euc n :=
  { toFun := fun x => x - c
    invFun := fun y => y + c
    left_inv := fun x => sub_add_cancel x c
    right_inv := fun y => aR y c
    linear := LinearEquiv.refl ℝ (Euc n)
    map_vadd' := fun p v => by simp [vadd_eq_add, add_sub_assoc] }
 let K0 : Set (Euc n) := A '' K
 have hK0 : iB K0 := aCI hK A
 have zp : affineJammingDepth K0 3 = affineJammingDepth K 3 := lA
   (by have h := aJG hn hK0 A.symm 3
       have zG : A.symm '' K0 = K := by ext x; simp [K0]
       rwa [zG] at h)
   (aJG hn hK A 3)
 rw [← zp]
 have z8 : ∀ x : Euc n, x ∈ K0 ↔ -x ∈ K0 := fun x => by
  simp only [K0, A, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨c - (y - c), (hc (y - c)).mp (by simpa using hy),
      by change c - (y - c) - c = -(y - c); abel⟩
  · rintro ⟨y, hy, zx⟩
    refine ⟨c + x, (hc x).mpr ?_, by change c + x - c = x; abel⟩
    have : c - x = y := by
     have h1 : y - c = -x := zx; ext j; have := cA (fun z : Euc n => z j) h1
     simp only [pS, PiLp.neg_apply] at this ⊢; linarith
    rwa [this]
 have zt : (0 : Euc n) ∈ K0 := by
  rcases hK0.2.2.mono iS0 with ⟨x, hx⟩
  have : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by ext j; simp
  rw [← this]; exact hK0.2.1 hx ((z8 x).mp hx) (by norm_num) (by norm_num) (by norm_num)
 have g3 : K0.Nonempty := ⟨0, zt⟩
 let N : Euc n → ℝ := supportHeight K0
 have zw : Continuous N := q05 hK0.1 g3
 have z0 : ∀ z : Euc n, N (-z) = N z := fun z => lA ((qa hK0.1 g3 (-z) _).mpr fun x hx => by
   have h := q4 hK0.1 z ((z8 x).mp hx)
   simpa [iNL, iNR] using h)
  ((qa hK0.1 g3 z _).mpr fun x hx => by
   have h := q4 hK0.1 (-z) ((z8 x).mp hx)
   simpa [iNL, iNR] using h)
 have z4 : ∀ z : Euc n, z ≠ 0 → 0 < N z := fun z hz => by
  have z7 : 0 < ‖z‖ := nP.mpr hz
  let u : Euc n := (1 / ‖z‖) • z
  have zi : ‖u‖ = 1 := by rw [nS, nA, aP (oD.mpr z7), oC z7.ne']
  have hwp : 0 < directionalWidth K0 u := qE hK0 zi
  have h2 : directionalWidth K0 u = 2 * N u := by
   simp only [directionalWidth]; change N u + N (-u) = 2 * N u; rw [z0]; ring
  have hNu : 0 < N u := (by linarith); rcases q8 hK0.1 g3 u with ⟨x, hx, zg⟩
  have zo := q4 hK0.1 z hx; simp only [u, iSL, cJ] at zg
  have : 0 < ⟪z, x⟫ := by
   have hm := mP z7 (show 0 < (1 / ‖z‖) * ⟪z, x⟫ by linarith)
   rwa [← j0, kC z7.ne', oM] at hm
  exact lL this zo
 have z2 : ∀ (a : ℝ) (z : Euc n), 0 ≤ a → N (a • z) = a * N z := fun a z ha => by
  refine lA ((qa hK0.1 g3 (a • z) _).mpr fun x hx => by
    rw [iSL, cJ]
    exact mL (q4 hK0.1 z hx) ha)
   (?_)
  rcases q8 hK0.1 g3 z with ⟨x, hx, zg⟩; have h := q4 hK0.1 (a • z) hx; rwa [iSL, cJ, zg] at h
 let e0 : Euc n := eS ⟨0, by omega⟩ (1 : ℝ)
 let e1 : Euc n := eS ⟨1, by omega⟩ (1 : ℝ)
 let z1 : ℝ → Euc n := fun t => (1 - t) • e0 + (1 - |t - 1|) • e1
 have z3 : Continuous z1 := ((cC.sub cI).smul cC).add ((cC.sub (cI.sub cC).abs).smul cC)
 have z6 : ∀ t ∈ sIC (0 : ℝ) 2, z1 t ≠ 0 := fun t ⟨ht0, ht2⟩ h0 => by
  have c0 := cA (fun z : Euc n => z ⟨0, by omega⟩) h0
  have c1 := cA (fun z : Euc n => z ⟨1, by omega⟩) h0
  have ze : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by simpa using cA Fin.val h
  simp only [z1, e0, e1, pA, pM, pZ, p1, sE, ↓reduceIte, kH ze, kH ze.symm,
   mO, m0, a0, zA] at c0 c1
  have zB : t = 1 := (by linarith); rw [zB] at c1; norm_num at c1
 let γ : ℝ → Euc n := fun t => (1 / N (z1 t)) • z1 t
 have hγ_cont : ContinuousOn γ (sIC 0 2) := (continuousOn_const.div (zw.comp z3).continuousOn
   fun t ht => (z4 _ (z6 t ht)).ne').smul z3.continuousOn
 have hγ_N : ∀ t ∈ sIC (0 : ℝ) 2, N (γ t) = 1 := fun t ht => by
  have hp := z4 _ (z6 t ht); simp only [γ, z2 _ _ (oD.mpr hp).le, oC hp.ne']
 have hγ2 : γ 2 = -γ 0 := by
  have zE : z1 0 = e0 := (by simp [z1]); have zD : z1 2 = -e0 := (by norm_num [z1])
  simp only [γ, zE, zD, z0, smul_neg]
 let g : ℝ → ℝ := fun t => N (γ 0 + γ t)
 have z5 : ContinuousOn g (sIC 0 2) :=
  zw.continuousOn.comp (continuousOn_const.add hγ_cont) (fun _ _ => Set.mem_univ _)
 have zI : g 0 = 2 := by
  have h2 : γ 0 + γ 0 = (2 : ℝ) • γ 0 := (two_smul ℝ (γ 0)).symm
  simp only [g, h2, z2 2 _ (by norm_num), hγ_N 0 ⟨by norm_num, by norm_num⟩, mO]
 have zH : g 2 = 0 := by
  simp only [g, hγ2, add_neg_cancel]
  refine lA ((qa hK0.1 g3 0 0).mpr fun x _ => by simp)
   (by simpa using q4 hK0.1 0 zt)
 have zd : (1 : ℝ) ∈ sIC (g 2) (g 0) := by rw [zI, zH]; norm_num
 rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) z5 zd with ⟨t0, ht₀, hgt0⟩
 let z : Fin 3 → Euc n := fun i => match i with
  | 0 => γ 0
  | 1 => γ t0
  | 2 => -(γ 0 + γ t0)
 have zf : ∀ i : Fin 3, N (z i) = 1 := fun i => by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, z]
  · exact hγ_N 0 ⟨by norm_num, by norm_num⟩
  · exact hγ_N t0 ht₀
  · rw [z0]; exact hgt0
 have za : ∀ i : Fin 3, 0 < ‖z i‖ := fun i => nP.mpr fun h0 => by
  have h1 := zf i
  have zO : N 0 = 0 := lA ((qa hK0.1 g3 0 0).mpr fun x _ => by simp)
   (by simpa using q4 hK0.1 0 zt)
  rw [h0, zO] at h1; norm_num at h1
 let u : Fin 3 → Euc n := fun i => (1 / ‖z i‖) • z i
 have zi : ∀ i : Fin 3, ‖u i‖ = 1 := fun i => by rw [nS, nA, aP (oD.mpr (za i)), oC (za i).ne']
 have zb : ∀ i : Fin 3, supportHeight K0 (u i) = 1 / ‖z i‖ := fun i => by
  change N ((1 / ‖z i‖) • z i) = _; rw [z2 _ _ (oD.mpr (za i)).le, zf i, mO]
 have zh : ∀ i : Fin 3, directionalWidth K0 (u i) = 2 / ‖z i‖ := fun i => by
  change N (u i) + N (-u i) = _; rw [z0]; rw [show N (u i) = 1 / ‖z i‖ from zb i]; ring
 refine lG fun hlt => ?_
 have hnn : 0 ≤ affineJammingDepth K0 3 := (q01 hn hK0 (by norm_num)).1
 let r : ℝ := (affineJammingDepth K0 3 + 1 / 4) / 2
 have zC : 0 < r := by simp only [r]; linarith
 have hr4 : r < 1 / 4 := by simp only [r]; linarith
 have zm : r ∈ {r' : ℝ | 0 < r' ∧ r' < 1 ∧ ∃ u' : Fin 3 → Euc n,
  (∀ i, ‖u' i‖ = 1) ∧ Pairwise fun i j =>
   Disjoint (surfaceCap K0 (u' i) (r' * directionalWidth K0 (u' i)))
    (surfaceCap K0 (u' j) (r' * directionalWidth K0 (u' j)))} := by
  refine ⟨zC, by linarith, u, zi, fun i j zq =>
   dJ.mpr fun x zu zy => ?_⟩
  have zz : x ∈ K0 := hK0.1.isClosed.closure_eq ▸ zu.1.1
  have zv : ∀ l : Fin 3,
   x ∈ surfaceCap K0 (u l) (r * directionalWidth K0 (u l)) → 1 / 2 < ⟪z l, x⟫ :=
   fun l hl => by
    have h2 := hl.2; rw [zb l, zh l] at h2; simp only [u, iSL, cJ] at h2; have zl := pF h2 (za l)
    have z7 := (za l).ne'
    have zn : ‖z l‖ * (1 / ‖z l‖ - r * (2 / ‖z l‖)) = 1 - 2 * r := by field_simp [z7]
    have zk : ‖z l‖ * (1 / ‖z l‖ * ⟪z l, x⟫) = ⟪z l, x⟫ := by field_simp [z7]
    rw [zn, zk] at zl; linarith
  have hi := zv i zu; have hj := zv j zy; have z9 : z 0 + z 1 + z 2 = 0 := (by dsimp [z]; abel)
  obtain ⟨l, zc⟩ : ∃ l : Fin 3, z i + z j = -z l := by
   have ze : z 0 + z 1 = -z 2 := eq_neg_of_add_eq_zero_left z9
   have zN : z 1 + z 0 = -z 2 := by rwa [add_comm]
   have zP : z 0 + z 2 = -z 1 := eq_neg_of_add_eq_zero_left (by rw [← z9]; abel)
   have zK : z 2 + z 0 = -z 1 := by rwa [add_comm]
   have zL : z 1 + z 2 = -z 0 := eq_neg_of_add_eq_zero_left (by rw [← z9]; abel)
   have zJ : z 2 + z 1 = -z 0 := by rwa [add_comm]
   fin_cases i <;> fin_cases j
   · exact (zq rfl).elim
   · exact ⟨2, ze⟩
   · exact ⟨1, zP⟩
   · exact ⟨2, zN⟩
   · exact (zq rfl).elim
   · exact ⟨0, zL⟩
   · exact ⟨1, zK⟩
   · exact ⟨0, zJ⟩
   · exact (zq rfl).elim
  have zF : ⟪-z l, x⟫ ≤ 1 := by
   calc ⟪-z l, x⟫ ≤ N (-z l) := q4 hK0.1 (-z l) zz
     _ = 1 := by rw [z0, zf l]
  have zr : ⟪z i + z j, x⟫ = ⟪z i, x⟫ + ⟪z j, x⟫ := inner_add_left _ _ _; rw [zc] at zr; linarith
 have zo : r ≤ affineJammingDepth K0 3 := sU ⟨1, fun _ h => h.2.1.le⟩ zm
 simp only [r] at zo; linarith
/-- **Theorem 14**: Affine invariance, simplex characterization, and ellipsoid minimality. -/
theorem affine_jammingDepth_extremals :
    (∀ (n : ℕ), 2 ≤ n →
      (∀ (K : Set (Euc n)) (A : Euc n ≃ᵃ[ℝ] Euc n) (k : ℕ),
        IsConvexBody K → affineJammingDepth (A '' K) k = affineJammingDepth K k) ∧
      (∀ (K : Set (Euc n)) (k : ℕ), IsConvexBody K → 2 ≤ k →
        0 ≤ affineJammingDepth K k ∧ affineJammingDepth K k ≤ 1 / 2) ∧
      (∀ K : Set (Euc n), IsConvexBody K →
        (affineJammingDepth K (n + 1) = 1 / 2 ↔ IsSimplex K)) ∧
      (∀ A : Euc n ≃ᵃ[ℝ] Euc n,
        affineJammingDepth (A '' Metric.closedBall (0 : Euc n) 1) 3 = 1 / 4) ∧
      (∀ K : Set (Euc n), IsConvexBody K → IsCentrallySymmetric K →
        1 / 4 ≤ affineJammingDepth K 3)) ∧
    affineJammingDepth regularTetrahedron 4 = 1 / 2 ∧
    affineJammingDepth (Metric.closedBall (0 : Euc 3) 1) 4 = (3 - sqrt 3) / 6 := by
 have z2 : ∀ (n : ℕ), 2 ≤ n → ∀ (K : Set (Euc n)) (A : Euc n ≃ᵃ[ℝ] Euc n) (k : ℕ),
  iB K → affineJammingDepth (A '' K) k = affineJammingDepth K k :=
  fun n hn K A k hK => lA
   (by have h := aJG hn (aCI hK A) A.symm k
       have za : A.symm '' (A '' K) = K := by ext x; simp
       rwa [za] at h)
   (aJG hn hK A k)
 refine ⟨fun n hn => ⟨z2 n hn, fun K k hK hk => q01 hn hK hk, fun K hK => q0a hn hK, fun A => ?_,
  fun K hK hs => q0b hn hK hs⟩, ?_, ?_⟩
 · have hB : iB (cB (0 : Euc n) 1) := (qg (by omega)).1
   rw [z2 n hn _ A 3 hB, q08 hn (by norm_num), (q0z hn).1]; norm_num
 · rcases regular_simplex_jammingDepth.2 with ⟨z3, z4, _⟩; have zb : iB rT := q1 z4.1
   refine (q0a (n := 3) (by norm_num) zb).mpr ?_
   rcases z3 with ⟨v, z7, z6, z5⟩
   refine ⟨v, ?_, z5⟩
   rw [kB ℝ v 0]
   refine kW.mpr fun c hc ⟨j, z1⟩ => ?_
   have hc' : ∑ x : {x : Fin 4 // x ≠ 0}, c x • (v x.1 - v 0) = 0 := hc
   have h1 : ⟪v j, ∑ x : {x : Fin 4 // x ≠ 0}, c x • (v x.1 - v 0)⟫ = 0 := by
    rw [hc', inner_zero_right]
   have h2 : ⟪v j, ∑ x : {x : Fin 4 // x ≠ 0}, c x • (v x.1 - v 0)⟫ = (4 / 3) * c ⟨j, z1⟩ := by
    rw [iW]
    have z0 : ∀ x : {x : Fin 4 // x ≠ 0},
     ⟪v j, c x • (v x.1 - v 0)⟫ = if x = ⟨j, z1⟩ then (4 / 3) * c ⟨j, z1⟩ else 0 :=
     fun x => by
      rw [iSR, iBR, z6 j 0 z1]
      by_cases hx : x = ⟨j, z1⟩
      · rw [kI hx, hx, rI, z7 j]; push_cast; ring
      · have z9 : j ≠ x.1 := fun h => hx (Subtype.ext h.symm); rw [kH hx, z6 j x.1 z9]; ring
    simp [z0]
   linarith
 · rw [q08 (n := 3) (by norm_num) (by norm_num), (q0z (n := 3) (by norm_num)).2 (by norm_num)]
   have z8 : (0 : ℝ) < sqrt 3 := rP.mpr (by norm_num)
   have hsq : sqrt (3 : ℝ) ^ 2 = 3 := sS (by norm_num); field_simp [z8.ne']; linarith
/-- **Theorem 15**: Complete resolution of Joseph O'Rourke's MathOverflow question 154900. -/
theorem mathoverflow_154900 :
    (IsUnitCircumradiusPolytope unitCube ∧
      jammingDepth unitCube 2 = 1 ∧
      jammingDepth unitCube 3 = 2 / 3 ∧
      jammingDepth unitCube 4 = 2 / 3 ∧
      (439 / (625 * sqrt 3) < jammingDepth unitCube 5 ∧
        jammingDepth unitCube 5 < 427 / 1000 ∧
        ∀ (u : Fin 5 → Euc 3) (d : ℝ),
          IsZ2SymmetricP5Config u → IsAdmissibleHoleConfig unitCube u d →
          d < 3507 / (5000 * sqrt 3)) ∧
      (jammingDepth unitCube 6 = 2 / (3 * sqrt 3) ∧
        ∀ u : Fin 6 → Euc 3, IsOptimalHoleConfig unitCube u ↔ IsEquatorialSixCycle u) ∧
      (302031 / (500000 * sqrt 3) < jammingDepth unitCube 7 ∧
        jammingDepth unitCube 7 ≤ 2 * sqrt 7 / 15 ∧
        ∃ s₇ : ℝ, cubeSevenSymPoly s₇ = 0 ∧ s₇ < 302029 / (500000 * sqrt 3) ∧
          (∃ u : Fin 7 → Euc 3, IsS3SymmetricK7Config u ∧ IsAdmissibleHoleConfig unitCube u s₇) ∧
          ∀ (u : Fin 7 → Euc 3) (d : ℝ),
            IsS3SymmetricK7Config u → IsAdmissibleHoleConfig unitCube u d → d ≤ s₇) ∧
      (jammingDepth unitCube 8 = 1 / 3 ∧
        (∀ u : Fin 8 → Euc 3,
          IsOptimalHoleConfig unitCube u ↔ Function.Injective u ∧ ∀ i, IsCornerNormal (u i)) ∧
        ∀ k : ℕ, 9 ≤ k → jammingDepth unitCube k = 0)) ∧
    ((∀ k : ℕ, 2 ≤ k → ∃ P : Set (Euc 3), IsUnitCircumradiusPolytope P ∧
        jammingDepth P k = extremalDepth 3 k ∧
        ∀ Q : Set (Euc 3), IsUnitCircumradiusBody Q → jammingDepth Q k ≤ jammingDepth P k) ∧
      extremalDepth 3 2 = 1 ∧
      extremalDepth 3 3 = 3 / 4 ∧
      jammingDepth unitTriangularBipyramid 3 = 3 / 4 ∧
      extremalDepth 3 4 = 2 / 3 ∧
      IsUnitCircumradiusPolytope regularTetrahedron ∧
      jammingDepth regularTetrahedron 4 = 2 / 3 ∧
      (∀ Q : Set (Euc 3), IsUnitCircumradiusPolytope Q →
        jammingDepth Q 4 ≤ jammingDepth regularTetrahedron 4) ∧
      extremalDepth 3 5 = 1 / 2 ∧
      extremalDepth 3 6 = 1 / 2 ∧
      IsUnitCircumradiusPolytope (standardCrossPolytope 3) ∧
      jammingDepth (standardCrossPolytope 3) 6 = 1 / 2 ∧
      (∀ (P : Set (Euc 3)) (V : Finset (Euc 3)), IsUnitCircumradiusPolytope P →
        P = convexHull ℝ (V : Set (Euc 3)) → V.card = 6 →
        jammingDepth P 6 = 1 / 2 → IsRegularUnitCrossPolytope P) ∧
      (∀ k : ℕ, 7 ≤ k → extremalDepth 3 k < 1 / 2) ∧
      (∀ k : ℕ, 2 ≤ k →
        1 / (8 * (k : ℝ)) ≤ extremalDepth 3 k ∧ extremalDepth 3 k ≤ 108 / (k : ℝ))) ∧
    ((∀ K : Set (Euc 3), IsConvexBody K → (affineJammingDepth K 4 = 1 / 2 ↔ IsSimplex K)) ∧
      affineJammingDepth (Metric.closedBall (0 : Euc 3) 1) 3 = 1 / 4 ∧
      ∀ K : Set (Euc 3), IsConvexBody K → IsCentrallySymmetric K →
        1 / 4 ≤ affineJammingDepth K 3) := by
 have zf := hypercube_four_cycle_and_exact_regimes (n := 3) (by norm_num)
 have z4 := cube_three_and_four_eq_unique; have z8 := cube_five_chiral_symmetry_breaking
 have ze := cube_six_eq_unique; have zd := cube_seven_symmetry_breaking
 have z7 := cube_eight_and_beyond
 have z0 := extremal_depth_spectrum_and_rigidity (n := 3) (by norm_num)
 have z2 := regular_simplex_jammingDepth.2
 have z3 := affine_jammingDepth_extremals.1 3 (by norm_num)
 have zc := hypercube_cap_disjoint_iff (n := 3) (by norm_num)
 refine ⟨⟨zc.1, zf.2.2.2.1, z4.1, z4.2.1,
  ⟨z8.1, z8.2.1, z8.2.2.2.1⟩, ze, ?_, ⟨z7.1, z7.2.2.1, z7.2.2.2⟩⟩,
  ⟨fun k hk => ?_,
   by have h := z0.1 2 (by omega) (by omega); norm_num at h; exact h,
   by have h := z0.1 3 (by omega) (by omega); norm_num at h; exact h,
   z0.2.2.2.2.2.2.2.2.1,
   by have h := z0.1 4 (by omega) (by omega); norm_num at h; exact h,
   z2.2.1, z2.2.2.2.2.1, fun Q hQ => ?_,
   z0.2.2.2.2.1 5 (by omega) (by omega),
   z0.2.2.2.2.1 6 (by omega) (by omega),
   z0.2.2.1,
   z0.2.2.2.1,
   z0.2.2.2.2.2.1,
   fun k hk => by rcases z0.2.2.2.2.2.2.1 with ⟨ε, hε, z6⟩; linarith [z6 k (by omega)],
   extremal_depth_asymptotic_scaling.2⟩,
  ⟨z3.2.2.1, by simpa using z3.2.2.2.1 (AffineEquiv.refl ℝ (Euc 3)), z3.2.2.2.2⟩⟩
 · rcases zd with ⟨⟨s₇, _, za, hp, zb, z6⟩, _, h7lo, h7ub, _⟩
   exact ⟨h7lo, h7ub, s₇, hp, za, zb, z6⟩
 · rcases ePE (n := 3) (by norm_num) hk with
    ⟨_, _, ⟨P, _, _, _, hP, z9, z5⟩, _⟩
   exact ⟨P, hP, z9, z5⟩
 · rcases ePE (n := 3) (by norm_num) (k := 4) (by norm_num) with
    ⟨_, _, _, z1⟩
   have h4 : extremalDepth 3 4 = 2 / 3 := by
    have h := z0.1 4 (by omega) (by omega); norm_num at h; exact h
   rw [z2.2.2.2.2.1, ← h4]; exact z1 Q hQ
end Helpers

end Mathoverflow154900

open OMA.S_mo_154900 in
theorem OMA.solution : type_of% @OMA.S_mo_154900.main := by
  have hm := Mathoverflow154900.mathoverflow_154900
  refine ⟨fun k hk => ?_, ⟨hm.2.1.2.2.2.2.2.1, hm.2.1.2.2.2.2.2.2.2.1⟩, ⟨hm.1.1, ?_⟩⟩
  · rcases hm.2.1.1 k hk with ⟨P, hP, _, hmax⟩
    refine ⟨P, hP, fun Q hQ => hmax Q ⟨?_, hQ.2⟩⟩
    rcases hQ.1 with ⟨⟨V, rfl⟩, hint⟩
    exact ⟨V.finite_toSet.isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _, hint⟩
  · refine (hm.1.2.2.2.2.2.2.2.2.1 cuboctahedronNormals).mpr ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hs : (0 : ℝ) < Real.sqrt (3 : ℕ) := Real.sqrt_pos.mpr (by norm_num)
      let rk : EuclideanSpace ℝ (Fin 3) → ℕ := fun x =>
        (if 0 < x 0 then 0 else 4) + (if 0 < x 1 then 0 else 2) + (if 0 < x 2 then 0 else 1)
      have hrk : ∀ k : Fin 8, rk (cuboctahedronNormals k) = k.1 := fun k => by
        have hp : 0 < (Real.sqrt (3 : ℕ))⁻¹ := inv_pos.mpr hs
        have hn : ¬(0 < -(Real.sqrt (3 : ℕ))⁻¹) := not_lt.mpr (neg_nonpos.mpr hp.le)
        fin_cases k <;> simp only [rk, cuboctahedronNormals, cubeCorner, WithLp.equiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, one_div, neg_div, hp, hn, if_true, if_false]
      exact Fin.ext (by rw [← hrk i, ← hrk j, hij])
    · have heq : ∀ e : Fin 3 → ℝ, (∀ r : Fin 3, e r = 1 ∨ e r = -1) →
          Mathoverflow154900.IsCornerNormal (cubeCorner e) := fun e he => ⟨e, he, rfl⟩
      have hpm : ∀ a b c : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
          ∀ r : Fin 3, (![a, b, c] : Fin 3 → ℝ) r = 1 ∨ (![a, b, c] : Fin 3 → ℝ) r = -1 :=
        fun a b c ha hb hc r => by
          fin_cases r
          · exact ha
          · exact hb
          · exact hc
      fin_cases i <;> exact heq _ (hpm _ _ _ (by norm_num) (by norm_num) (by norm_num))
