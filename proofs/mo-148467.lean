import OMAStatements.S_mo_148467
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Mathoverflow148467

universe u

/-! ## Section 1: Public Definitions -/

/-- A metric space `X` is globally `CAT(0)` (in the equivalent Bruhat-Tits and Sturm convex
combination formulation) if every pair of points `x, y : X` is joined by a curve `γ : ℝ → X` with `γ
0 = x`, `γ 1 = y`, and `d(z, γ(t))² ≤ (1 - t) d(z, x)² + t d(z, y)² - t (1 - t) d(x, y)²` for all `z
: X` and `t ∈ [0, 1]`. -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

/-- A metric space `X` is an `ℝ`-tree if it is `CAT(0)` and satisfies Gromov's `0`-hyperbolic
four-point inequality. -/
def IsRTree (X : Type*) [MetricSpace X] : Prop :=
  IsCAT0 X ∧ ∀ w x y z : X,
    dist w x + dist y z ≤ max (dist w y + dist x z) (dist w z + dist x y)

/-- A metric space `X` admits Hilbertian logarithmic charts if at every basepoint `b : X` there is a
real inner product space `H` and a distance-nonincreasing chart `L : X → H` preserving radial
distances from `b` and satisfying first-order variation along curves through `b` in every tangent
direction `w : H` (as holds on every Cartan-Hadamard manifold via the Riemannian logarithm). -/
def HasHilbertLog (X : Type u) [MetricSpace X] : Prop :=
  ∀ b : X, ∃ (H : Type u) (ng : NormedAddCommGroup H)
    (ip : @InnerProductSpace ℝ H _ ng.toSeminormedAddCommGroup) (L : X → H),
      (∀ x : X, ng.norm (L x) = dist x b) ∧
      (∀ x y : X, ng.norm (@Sub.sub H ng.toSub (L x) (L y)) ≤ dist x y) ∧
      (∀ w : H, ∃ c : ℝ → X, c 0 = b ∧ ∀ x : X,
        HasDerivAt (fun t : ℝ => dist x (c t) ^ 2) (-2 * @inner ℝ H ip.toInner (L x) w) 0)

/-- A point `p : X` is a Frechet-Sturm barycenter of a finite family `g : ι → X` if it minimizes the
sum of squared distances `∑ i, d(g(i), q)²` over all `q : X`. -/
def IsBarycenter {X ι : Type*} [MetricSpace X] [Fintype ι] (g : ι → X) (p : X) : Prop :=
  ∀ q : X, ∑ i : ι, dist (g i) p ^ 2 ≤ ∑ i : ι, dist (g i) q ^ 2

/-- The Frechet-Sturm barycenter of a finite family `g : ι → X` in a nonempty metric space `X`
(uniquely determined whenever `X` is a complete `CAT(0)` space and `ι` is nonempty). -/
noncomputable def barycenter {X ι : Type*} [MetricSpace X] [Nonempty X] [Fintype ι]
    (g : ι → X) : X :=
  @dite X (∃ p : X,IsBarycenter g p) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => Classical.arbitrary X)

/-- The Frechet variance `|ι|⁻¹ ∑ i, d(g(i), b(g))²` of a finite family `g : ι → X`. -/
noncomputable def familyVariance {X ι : Type*} [MetricSpace X] [Nonempty X] [Fintype ι]
    (g : ι → X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist (g i) (barycenter g) ^ 2

/-- The discrete cube `{-1, 1}^n`, encoded as `Fin n → Bool` with `false ↦ +1` and `true ↦ -1`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- The Walsh character `W_A(x) = ∏_{i ∈ A} x_i ∈ {-1, 1}` on `Cube n`. -/
def walshChar {n : ℕ} (A : Finset (Fin n)) (x : Cube n) : ℤ :=
  ∏ i ∈ A, if x i then (-1 : ℤ) else 1

/-- The positive parity half-cube `A_+ = {x ∈ {-1, 1}^n : W_A(x) = 1}`. -/
def posHalf {n : ℕ} (A : Finset (Fin n)) : Finset (Cube n) :=
  Finset.univ.filter (fun x => walshChar A x = 1)

/-- The negative parity half-cube `A_- = {x ∈ {-1, 1}^n : W_A(x) = -1}`. -/
def negHalf {n : ℕ} (A : Finset (Fin n)) : Finset (Cube n) :=
  Finset.univ.filter (fun x => walshChar A x = -1)

/-- Multiplication `x · e_j` on `{-1, 1}^n`, flipping the `j`-th coordinate of `x`. -/
def flipCoord {n : ℕ} (x : Cube n) (j : Fin n) : Cube n :=
  Function.update x j (!x j)

/-- The barycenter `b(f(S))` of the restriction of `f : Cube n → X` to a subset `S`. -/
noncomputable def subsetBarycenter {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) (S : Finset (Cube n)) : X :=
  barycenter (fun x : {y : Cube n // y ∈ S} => f x.1)

/-- The set-image barycenter of `f(S) ⊆ X` without multiplicity. -/
noncomputable def imageBarycenter {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X] [DecidableEq X]
    (f : Cube n → X) (S : Finset (Cube n)) : X :=
  barycenter (fun z : {w : X // w ∈ S.image f} => z.1)

/-- Mendel's squared Walsh-Fourier coefficient `‖f̂(A)‖² = (1 / 4) d_X(b(f(A_+)), b(f(A_-)))²`. -/
noncomputable def walshCoeffSq {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) (A : Finset (Fin n)) : ℝ :=
  (1/4 : ℝ) * dist (subsetBarycenter f (posHalf A)) (subsetBarycenter f (negHalf A)) ^ 2

/-- The global Frechet variance `2^{-n} ∑_x d_X(f(x), b(f))²` on `{-1, 1}^n`. -/
noncomputable def cubeVariance {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, dist (f x) (barycenter f) ^ 2

/-- The total Walsh-Fourier energy `∑_{∅ ≠ A ⊆ {1, ..., n}} ‖f̂(A)‖²`. -/
noncomputable def walshEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty), walshCoeffSq f A

/-- The centered half-cube energy `(1 / 2) ∑_{A ≠ ∅} (d(b(f(A_+)), b(f))² + d(b(f(A_-)), b(f))²)`,
which dominates `walshEnergy f` in every metric space and equals it in every Hilbert space. -/
noncomputable def halfCubeEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  (1/2 : ℝ) * ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty),
    (dist (subsetBarycenter f (posHalf A)) (barycenter f) ^ 2 +
     dist (subsetBarycenter f (negHalf A)) (barycenter f) ^ 2)

/-- The one-sided positive half-cube energy `∑_{A ≠ ∅} d(b(f(A_+)), b(f))²`. -/
noncomputable def posHalfCubeEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty),
    dist (subsetBarycenter f (posHalf A)) (barycenter f) ^ 2

/-- The Laplacian-weighted Walsh-Fourier energy `∑_{∅ ≠ A ⊆ {1, ..., n}} |A|² ‖f̂(A)‖²`. -/
noncomputable def laplacianWalshEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty),
    (A.card : ℝ) ^ 2 * walshCoeffSq f A

/-- Mendel's discrete-Laplacian energy `2^{-n} n² ∑_x d_X(f(x), b({f(x · e_j) : j}))²`. -/
noncomputable def laplacianEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * (n : ℝ) ^ 2 *
    ∑ x : Cube n, dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j))) ^ 2

/-- The discrete Dirichlet energy `∑_{j=1}^n 2^{-n} ∑_x d_X(f(x), f(x · e_j))²` on `{-1, 1}^n`. -/
noncomputable def dirichletEnergy {n : ℕ} {X : Type*} [MetricSpace X] (f : Cube n → X) : ℝ :=
  ∑ j : Fin n, ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, dist (f x) (f (flipCoord x j)) ^ 2

/-- The balanced-half-set family `{S ⊆ {-1, 1}^n : |S| = 2^{n-1}}`. -/
def balancedHalfSets (n : ℕ) : Finset (Finset (Cube n)) :=
  Finset.univ.filter (fun S : Finset (Cube n) => S.card = 2 ^ (n - 1))

/-- The random balanced-half-set Parseval energy `(1 / 4) (2^n - 1) E_{|S| = 2^{n-1}}[d_X(b(f(S)),
b(f(S^c)))²]`. -/
noncomputable def randomHalfSetEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  (1/4 : ℝ) * ((2 : ℝ) ^ n - 1) * ((balancedHalfSets n).card : ℝ)⁻¹ *
    ∑ S ∈ balancedHalfSets n, dist (subsetBarycenter f S) (subsetBarycenter f Sᶜ) ^ 2

/-- The centered random balanced-half-set energy `(2^n - 1) E_{|S| = 2^{n-1}}[d_X(b(f(S)), b(f))²]`.
-/
noncomputable def randomHalfSetCenterEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ((2 : ℝ) ^ n - 1) * ((balancedHalfSets n).card : ℝ)⁻¹ *
    ∑ S ∈ balancedHalfSets n, dist (subsetBarycenter f S) (barycenter f) ^ 2

/-! ## Section 2: CAT(0) Barycenters, Sturm Variance Inequality, and Midpoints -/

open Finset Real Sum
private alias mL := mul_le_mul_of_nonneg_left
private alias mR := mul_le_mul_of_nonneg_right
private alias sG := Real.sin_nonneg_of_nonneg_of_le_pi
private alias sP := Real.sin_pos_of_pos_of_lt_pi
private alias cL := Real.cos_le_cos_of_nonneg_of_le_pi
private alias cQ := Real.cos_sq_add_sin_sq
private alias sQ := Real.sq_sqrt
private alias qL := Real.sqrt_le_sqrt
private alias qN := Real.sqrt_nonneg
private alias qP := Real.sqrt_pos
private alias pP := Real.pi_pos
private alias sA := Finset.sum_add_distrib
private alias sB := Finset.sum_sub_distrib
private alias sN := Finset.sum_neg_distrib
private alias sC := Finset.sum_congr
private alias sK := Finset.sum_const
private alias sZ := Finset.sum_eq_zero
private alias sL := Finset.sum_le_sum
private alias sO := Finset.sum_nonneg
private alias sF := Finset.sum_filter
private alias sU := Finset.sum_union
private alias sT := Finset.sum_attach
private alias sV := Finset.sum_comm
private alias sX := Finset.sum_mul_sq_le_sq_mul_sq
private alias mS := Finset.mul_sum
private alias aE := Finset.add_sum_erase
private alias uA := Finset.univ_eq_attach
private alias fU := Finset.filter_union_filter_not_eq
private alias cU := Finset.card_union_of_disjoint
private alias cF := Finset.card_filter
private alias cV := Finset.card_univ
private alias cO := Finset.card_erase_of_mem
private alias cP := Finset.card_pos
private alias mV := Finset.mem_univ
private alias mU := Finset.mem_union
private alias mF := Finset.mem_filter
private alias mE := Finset.mem_erase
private alias mD := Finset.mem_sdiff
private alias mG := Finset.mem_image
private alias dF := Finset.disjoint_filter
private alias dL := Finset.disjoint_left
private alias fP := Fintype.sum_prod_type
private alias fB := Fintype.sum_bool
private alias fE := Fintype.sum_equiv
private alias fN := Fintype.card_fin
private alias fY := Fintype.card_coe
private alias u3 := Fin.sum_univ_three
private alias uC := Fin.sum_univ_castSucc
private alias xF := Fin.ext
private alias xI := Fin.ext_iff
private alias eA := Equiv.apply_symm_apply
private alias eC := Equiv.sum_comp
private alias uN := Function.update_of_ne
private alias uS := Function.update_self
private alias oJ := Option.some.inj
private alias oE := Option.some.injEq
private alias xS := Subtype.ext
private alias xP := Prod.ext
private alias pJ := Prod.mk.inj
private alias cX := Classical.choose_spec
private alias aG := abs_of_nonneg
private alias aN := abs_of_nonpos
private alias aP := abs_of_pos
private alias aM := abs_of_neg
private alias aO := abs_nonneg
private alias aK := abs_neg
private alias aT := abs_mul
private alias qO := sq_nonneg
private alias qA := sq_abs
private alias dT := dist_triangle
private alias dO := dist_nonneg
private alias dC := dist_comm
private alias dS := dist_self
private alias dP := dist_pos
private alias mO := mul_nonneg
private alias mP := mul_pos
private alias mW := mul_pow
private alias mZ := mul_zero
private alias oM := one_mul
private alias zA := zero_add
private alias aZ2 := add_zero
private alias bZ := sub_zero
private alias zB := zero_sub
private alias bS := sub_self
private alias vP := div_pos
private alias aD := add_nonneg
private alias nM := nsmul_eq_mul
private alias eM := smul_eq_mul
private alias lA := le_antisymm
private alias lR := le_rfl
private alias lT := le_total
private alias lM := min_le_left
private alias rM := min_le_right
private alias lX := le_max_left
private alias rX := le_max_right
private alias eL := eq_or_lt_of_le
private alias t3 := lt_of_le_of_ne
private alias t4 := le_of_not_gt
private alias t5 := le_of_eq
private alias dV := mul_div_cancel₀
private alias iM := inv_mul_cancel₀
private alias iN := inv_nonneg
private alias pW := pow_le_pow_left₀
private alias zL := zero_lt_one
private alias z1 := zero_le_one
private alias iP := if_pos
private alias iG := if_neg
private alias fD := dif_pos
private alias gD := dif_neg
private alias gA := congrArg
private alias gF := congrFun
private alias nC := Nat.cast_ofNat
private alias nW := Nat.cast_pow
private alias nB := Nat.cast_sub
private alias nZ := Nat.cast_pos
private alias n1 := Nat.cast_one
private alias n2 := Nat.ofNat_le_cast
private alias iC := Int.cast_pos
private alias iK := Int.cast_lt_zero
private alias iR := Int.cast_neg
private alias bF := Bool.false_eq_true
private alias bT := Bool.true_eq_false
private alias rD := Metric.tendsto_atTop
private alias rC := Metric.cauchySeq_iff
private alias cB := Real.cos_pi_sub
private alias nI := Finset.nonempty_iff_ne_empty
private alias nS := Nat.sub_add_cancel
private alias nO := Nat.one_le_cast
private alias aR := add_comm
private alias mA := mul_assoc
private alias mH := mul_add
private alias bE2 := sub_eq_add_neg
private alias bC := sub_sub_cancel
private alias nO2 := neg_one_mul
private alias mN := min_eq_left
private alias mK := min_eq_right
private alias xL := le_max_of_le_left
private alias xR := le_max_of_le_right
private alias x2 := le_of_max_le_right
private alias mF2 := le_of_mul_le_mul_left
private alias pT := pow_succ'
private alias nY := Ne.symm
private alias tA := true_and
private alias fA := false_and
private alias f9 := Finset.mem_singleton
private alias k4 := Finset.sum_singleton
private alias r1 := norm_sub_rev
private alias r2 := norm_nonneg
private alias r4 := norm_smul
private alias r5 := real_inner_self_eq_norm_sq
private alias r7 := real_inner_smul_left
private alias r8 := real_inner_smul_right
private alias w5 := norm_sub_sq_real
private alias v4 := Real.cos_le_one
private alias B3 := add_sub_cancel_left
private alias B7 := abs_le
private alias E1 := tendsto_const_nhds
private alias E2 := Filter.Eventually.of_forall
private alias G3 := Finset.sum_le_sum_of_subset_of_nonneg
private alias G5 := Finset.notMem_empty
private alias J1 := Real.norm_of_nonneg
private alias J2 := Real.norm_eq_abs
private alias J4 := Real.cosh_sq_sub_sinh_sq
private alias J7 := Metric.mem_closedBall
private alias J8 := dist_eq_norm
private alias J9 := Option.some_ne_none
private alias K5 := add_smul
private alias K6 := one_smul
private alias K7 := two_smul
private alias K8 := smul_smul
private alias M1 := mul_inv_cancel₀
private alias M2 := le_trans
private alias M5 := abs_sub_comm
private alias N0 := hasDerivAt_id
private abbrev J := Cube
private noncomputable abbrev pI := Real.pi
private abbrev yX := Bool.xor
private theorem P0 {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (x y : X) : ∃ m : X, ∀ z : X, dist z
  m^2 ≤ (1/2:ℝ)*dist z x^2+(1/2:ℝ)*dist z y^2 - (1/4:ℝ)*dist x y^2:=by
 obtain ⟨γ,_,_,hγ⟩:=hX x y;refine ⟨γ (1/2),fun z => ?_⟩
 have h:=hγ z (1/2) ⟨by norm_num,by norm_num⟩;linarith
private theorem P1 {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Fintype ι] [Nonempty ι] (hX :
  IsCAT0 X) (g : ι → X) : ∃ p : X, IsBarycenter g p:=by
 let Φ : X → ℝ:=fun q => (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist (g i) q^2
 have v : (0:ℝ) < Fintype.card ι := nZ.mpr Fintype.card_pos;have hΦ_nonneg : ∀ q : X, 0
   ≤ Φ q:=fun q => mO (iN.mpr v.le) (sO fun _ _ => qO _)
 let I : ℝ:=sInf (Set.range Φ)
 have q2 : BddBelow (Set.range Φ):=⟨0, by rintro _ ⟨q,rfl⟩;exact hΦ_nonneg q⟩
 have q3 : (Set.range Φ).Nonempty:=⟨Φ (g (Classical.arbitrary ι)), ⟨_,rfl⟩⟩
 have w : ∀ q : X, I ≤ Φ q:=fun q => csInf_le q2 ⟨q,rfl⟩
 have t : ∀ k : ℕ, ∃ q : X, Φ q < I+(1/2:ℝ)^k:=by
  intro k;have q0 : (0:ℝ) < (1/2:ℝ)^k:=by positivity
  obtain ⟨_, ⟨q,rfl⟩, hq⟩:=exists_lt_of_csInf_lt q3 (lt_add_of_pos_right I q0);exact ⟨q,hq⟩
 choose u hu using t
 have c : ∀ q r : X, dist q r^2 ≤ 2*(Φ q - I)+2*(Φ r - I):=by
  intro q r;obtain ⟨m,hm⟩:=P0 hX q r
  have s : ∑ i : ι, dist (g i) m ^ 2 ≤ (1/2:ℝ) * ∑ i : ι, dist (g i) q ^ 2 + (1/2:ℝ) * ∑ i :
    ι, dist (g i) r ^ 2 -
    (Fintype.card ι : ℝ) * ((1/4:ℝ) * dist q r ^ 2) := by
   have h1 : ∑ i : ι, dist (g i) m^2 ≤ ∑ i : ι, ((1/2:ℝ)*dist (g i) q^2+(1/2:ℝ) *
     dist (g i) r^2 - (1/4:ℝ)*dist q r^2):=sL fun i _ => hm (g i)
   simp only [sB,sA,← mS,sK,cV,nM] at h1;linarith
  have hΦm : Φ m ≤ (1/2:ℝ) * Φ q+(1/2:ℝ) * Φ r - (1/4:ℝ)*dist q r^2:=by
   have h2:=mL s (iN.mpr v.le)
   have hne' : (Fintype.card ι : ℝ) ≠ 0:=v.ne';dsimp only [Φ];field_simp at h2 ⊢;linarith
  have:=w m;linarith
 have b : CauchySeq u:=by
  rw [rC];intro ε hε;have hε2 : 0 < ε ^ 2/4:=by positivity
  obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one hε2 (by norm_num : (1/2:ℝ) < 1)
  refine ⟨N,fun j hj k hk => ?_⟩;have hj' : Φ (u j) - I < (1/2:ℝ) ^ N:=by
   have q1 : (1/2:ℝ)^j ≤ (1/2:ℝ) ^ N:=pow_le_pow_of_le_one (by norm_num) (by norm_num)
    hj; linarith [hu j]
  have hk' : Φ (u k) - I < (1/2:ℝ) ^ N:=by
   have q1 : (1/2:ℝ)^k ≤ (1/2:ℝ) ^ N:=pow_le_pow_of_le_one (by norm_num) (by norm_num)
    hk; linarith [hu k]
  have q4 : dist (u j) (u k)^2 < ε ^ 2:=by linarith [c (u j) (u k)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le q4
 obtain ⟨p,hp⟩:=cauchySeq_tendsto_of_complete b
 have hΦ_cont : Continuous Φ := continuous_const.mul (continuous_finsetSum _ fun i _ =>
   (continuous_const.dist continuous_id).pow 2)
 have n : Filter.Tendsto (Φ ∘ u) Filter.atTop (nhds (Φ p)):=(hΦ_cont.tendsto p).comp hp
 have d : Filter.Tendsto (Φ ∘ u) Filter.atTop (nhds I):=by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' E1 ?_
    (E2 fun k => w (u k)) (E2 fun k => (hu k).le)
  simpa using E1.add (tendsto_pow_atTop_nhds_zero_of_lt_one
   (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1))
 have hΦp : Φ p=I:=tendsto_nhds_unique n d;refine ⟨p,fun q => ?_⟩
 have q1 : Φ p ≤ Φ q:=hΦp ▸ w q;exact (mul_le_mul_iff_right₀ (inv_pos.mpr v)).mp q1
private theorem P2 {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι] (hX : IsCAT0 X) {g : ι →
  X} {p : X} (hp : IsBarycenter g p) (q : X) : (Fintype.card ι : ℝ)*dist q p^2+∑ i : ι, dist
  (g i) p^2 ≤ ∑ i : ι, dist (g i) q^2:=by
 obtain ⟨γ,_,_,hγ⟩:=hX p q
 have j : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t)*(Fintype.card ι : ℝ)*dist p q^2 ≤
   ∑ i : ι, dist (g i) q^2 - ∑ i : ι, dist (g i) p^2:=by
  intro t z y
  have h1 : ∑ i : ι, dist (g i) p^2 ≤ ∑ i : ι, ((1 - t)*dist (g i) p^2+t*dist (g i) q^2
    - t*(1 - t)*dist p q^2):=(hp (γ t)).trans (sL fun i _ => hγ (g i) t ⟨z.le,y⟩)
  simp only [sB,sA,← mS,sK,cV,nM] at h1
  have h2 : t*((1 - t)*(Fintype.card ι : ℝ)*dist p q^2) ≤ t*(∑ i : ι, dist (g i) q^2 - ∑
    i : ι, dist (g i) p ^ 2) := by
   linarith
  exact mF2 h2 z
 by_contra hlt;have u : 0 < (Fintype.card ι : ℝ)*dist p q^2 -
  (∑ i : ι, dist (g i) q^2 - ∑ i : ι, dist (g i) p^2):=by
  rw [dC q p] at hlt;linarith
 have k : 0 < (Fintype.card ι : ℝ)*dist p q^2:=by have:=hp q;linarith
 set D:=(Fintype.card ι : ℝ)*dist p q^2
 set E:=∑ i : ι, dist (g i) q^2 - ∑ i : ι, dist (g i) p^2
 let t : ℝ:=min 1 ((D - E)/(2*D))
 have z : 0 < t:=lt_min zL (vP u (by positivity));have y : t ≤ 1:=lM _ _
 have ht2 : t*D ≤ (D - E)/2:=by
  have b : t ≤ (D - E)/(2*D):=rM _ _;have:=mR b k.le
  field_simp [k.ne'] at this ⊢;linarith
 have h3:=j t z y;have h4 : (1 - t)*D=D - t*D:=by ring
 linarith
private theorem P3 {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Fintype ι]
  [Nonempty ι] (hX : IsCAT0 X) (g : ι → X) : IsBarycenter g (barycenter g):=by
 have q:=P1 hX g;unfold barycenter;rw [fD q];exact cX q
private theorem P4 {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Fintype ι]
  [Nonempty ι] (hX : IsCAT0 X) {g : ι → X} {p : X} (hp : IsBarycenter g p) : barycenter g=p:=by
 have hb:=P3 hX g;have hst:=P2 hX hp (barycenter g);have hle:=hb p
 have k : (0:ℝ) < Fintype.card ι := nZ.mpr Fintype.card_pos
 have j : (Fintype.card ι : ℝ)*dist (barycenter g) p^2 ≤ 0:=by linarith
 have hsq : dist (barycenter g) p^2 ≤ 0:=nonpos_of_mul_nonpos_right j k
 have h0 : dist (barycenter g) p=0:=sq_eq_zero_iff.mp (by linarith [qO (dist (barycenter g) p)])
 exact dist_eq_zero.mp h0
private theorem P5 {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] (hX : IsCAT0 X) (g : ι → X) (q : X) :
    (Fintype.card ι : ℝ) * dist q (barycenter g) ^ 2 +
      ∑ i : ι, dist (g i) (barycenter g) ^ 2 ≤ ∑ i : ι, dist (g i) q ^ 2 :=
  P2 hX (P3 hX g) q
private theorem P6 {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] (hX : IsCAT0 X) (c : X) :
    barycenter (fun _ : ι => c) = c :=
  P4 hX fun q => by
    simp only [dS, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    exact sO fun _ _ => qO _
private theorem P7 {X ι κ : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Fintype ι]
  [Fintype κ] [Nonempty ι] (hX : IsCAT0 X) (e : κ ≃ ι) (g : ι → X) : barycenter (g ∘ e)=barycenter
  g:=by
 have k0 : κ := e.symm (Classical.arbitrary ι);have hb:=P3 hX g
 have v : IsBarycenter (g ∘ e) (barycenter g):=fun q => by
  simp only [Function.comp_apply];rw [fE e _ (fun i => dist (g i) (barycenter g) ^
   2) (fun _ => rfl), fE e _ (fun i => dist (g i) q^2) (fun _ => rfl)];exact hb q
 have z : ∃ p : X, IsBarycenter (g ∘ e) p:=⟨barycenter g,v⟩
 have j : IsBarycenter (g ∘ e) (barycenter (g ∘ e)):=by
  unfold barycenter;rw [fD z];exact cX z
 have k : (0:ℝ) < Fintype.card κ := nZ.mpr (@Fintype.card_pos κ _ ⟨k0⟩)
 have hst:=@P2 X κ _ _ ⟨k0⟩ hX (g ∘ e) _ v (barycenter (g ∘ e));have hle:=j (barycenter g)
 have hsq : dist (barycenter (g ∘ e)) (barycenter g)^2 ≤ 0:=nonpos_of_mul_nonpos_right
   (by linarith) k
 exact dist_eq_zero.mp (by nlinarith only [hsq,dO (x:=barycenter (g ∘ e)) (y:=barycenter g)])
private theorem P8 {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (u v q r : X) : dist u r ^ 2 + dist v
  q^2 - dist u q^2 - dist v r^2 ≤ 2*dist u v*dist q r:=by
 by_cases s : dist u v=0
 · obtain rfl : u=v:=dist_eq_zero.mp s;simp
 by_cases q1 : dist q r=0
 · obtain rfl : q=r:=dist_eq_zero.mp q1;simp
 have d : 0 < dist u v:=t3 dO (nY s);have m : 0 < dist q r:=t3 dO (nY q1)
 let t : ℝ:=dist u v/(dist u v+dist q r);have p : 0 < t:=vP d (by positivity)
 have n : 0 < 1 - t:=by
  have : 1 - t=dist q r/(dist u v+dist q r):=by dsimp only [t];field_simp;ring
  rw [this];exact vP m (by positivity)
 have q0 : t ∈ Set.Icc (0:ℝ) 1:=⟨p.le,by linarith⟩
 have q3 : 1 - t ∈ Set.Icc (0:ℝ) 1:=⟨n.le,by linarith⟩;obtain ⟨z,_,_,hγ₁⟩:=hX u r
 obtain ⟨c,_,_,hγ₂⟩:=hX q v;have h1:=hγ₁ q t q0;have h2:=hγ₁ v t q0
 have h3:=hγ₂ (z t) (1 - t) q3;have hnn : 0 ≤ dist (z t) (c (1 - t))^2:=qO _
 rw [dC (z t) q,dC (z t) v] at h3;rw [dC q u] at h1;rw [dC v u] at h2;rw [dC q v] at h3
 have w : t*(1 - t)*(dist u r^2+dist v q^2 - dist u q^2 - dist v r^2) ≤
  t^2*dist q r^2+(1 - t)^2*dist u v^2:=by
  have ha:=mL h1 p.le;have hb:=mL h2 n.le;nlinarith
 have b : t^2*dist q r^2+(1 - t)^2*dist u v^2 = t*(1 - t)*(2*dist u v*dist q r):=by
  have q2 : dist u v+dist q r ≠ 0:=(add_pos d m).ne';dsimp only [t];field_simp;ring
 rw [b] at w;exact mF2 w (mP p n)
private theorem P9 {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Fintype ι]
  [Nonempty ι] (hX : IsCAT0 X) (g₁ g₂ : ι → X) : dist (barycenter g₁) (barycenter g₂) ≤
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist (g₁ i) (g₂ i):=by
 have q6 : ∀ {κ : Type} [Fintype κ] [Nonempty κ] [DecidableEq κ] (g : κ → X) (k : κ) (v : X), dist
   (barycenter g) (barycenter (Function.update g k v)) ≤
   (Fintype.card κ : ℝ)⁻¹ * dist (g k) v:=by
  intro κ _ _ _ g k v;set p:=barycenter g;set q:=barycenter (Function.update g k v)
  have s : (0:ℝ) < Fintype.card κ := nZ.mpr Fintype.card_pos;have qd:=P5 hX g q
  have hs2:=P5 hX (Function.update g k v) p
  have q9 : ∑ i : κ, dist (g i) q^2 - ∑ i : κ, dist (Function.update g k v i) q^2 =
   dist (g k) q^2 - dist v q^2:=by
   rw [← sB,sum_eq_single k]
   · simp
   · intro i _ hik;simp [hik]
   · intro hk;exact absurd (mV k) hk
  have q8 : ∑ i : κ, dist (Function.update g k v i) p^2 - ∑ i : κ, dist (g i) p^2 =
   dist v p^2 - dist (g k) p^2:=by
   rw [← sB,sum_eq_single k]
   · simp
   · intro i _ hik;simp [hik]
   · intro hk;exact absurd (mV k) hk
  rw [dC q p] at qd
  have h2 : 2*(Fintype.card κ : ℝ)*dist p q^2 ≤ dist (g k) q^2+dist v p^2 - dist (g k) p
    ^ 2 - dist v q ^ 2 := by
   linarith
  have qg:=P8 hX (g k) v p q
  have h3 : 2*(Fintype.card κ : ℝ)*dist p q^2 ≤ 2*dist (g k) v*dist p q:=h2.trans qg
  by_cases qc : dist p q=0
  · rw [qc];positivity
  have qe : 0 < dist p q:=t3 dO (nY qc)
  have h4 : (Fintype.card κ : ℝ)*dist p q ≤ dist (g k) v:=le_of_mul_le_mul_right (by linarith)
    (by positivity : 0 < 2 * dist p q)
  rw [← (mul_le_mul_iff_right₀ s),← mA,M1 s.ne',oM];exact h4
 set m:=Fintype.card ι;have hm : 0 < m:=Fintype.card_pos
 let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
 let h : ℕ → Fin m → X:=fun r j => if (j : ℕ) < r then g₂ (e j) else g₁ (e j)
 have q5 : ∀ r : ℕ, r ≤ m → dist (barycenter (h 0)) (barycenter (h r)) ≤ (m : ℝ)⁻¹ * ∑ j ∈
   univ.filter (fun j : Fin m => (j : ℕ) < r), dist (g₁ (e j)) (g₂ (e j)) := by
  intro r hr;induction r with
  | zero => simp
  | succ r ih =>
   have qb : r < m:=Nat.lt_of_succ_le hr;let jr : Fin m:=⟨r,qb⟩
   have q4 : h (r+1)=Function.update (h r) jr (g₂ (e jr)):=by
    ext j
    by_cases hj : j = jr
    · subst hj; simp [h, jr]
    · have hne : (j : ℕ) ≠ r:=fun heq => hj (xF heq)
      have q7 : ((j : ℕ) < r+1) ↔ ((j : ℕ) < r):=by omega
      simp [h, hj, q7]
   have qf : h r jr=g₁ (e jr):=by simp [h,jr]
   have qa : dist (barycenter (h r)) (barycenter (h (r+1))) ≤
    (m : ℝ)⁻¹ * dist (g₁ (e jr)) (g₂ (e jr)) := by
    have q3 : Nonempty (Fin m):=⟨jr⟩;have hs:=q6 (h r) jr (g₂ (e jr))
    rw [← q4, qf, fN] at hs; exact hs
   have q1 : univ.filter (fun j : Fin m => (j : ℕ) < r+1) =
    insert jr (univ.filter (fun j : Fin m => (j : ℕ) < r)) := by
    ext j; simp only [mF, mV, tA, mem_insert]; constructor
    · intro hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
      · exact Or.inr h1
      · exact Or.inl (xF h2)
    · rintro (rfl | h1)
      · exact Nat.lt_succ_self r
      · exact Nat.lt_succ_of_lt h1
   have c : jr ∉ univ.filter (fun j : Fin m => (j : ℕ) < r):=by simp [jr]
   rw [q1,sum_insert c,mH];linarith [dT (barycenter (h 0)) (barycenter (h r))
    (barycenter (h (r + 1))), ih (Nat.le_of_lt qb)]
 have h0 : h 0=g₁ ∘ e:=by ext j;simp [h]
 have q0 : h m=g₂ ∘ e:=by ext j;simp [h,j.2]
 have z:=q5 m lR;rw [h0,q0,P7 hX e g₁,P7 hX e g₂] at z
 have y : univ.filter (fun j : Fin m => (j : ℕ) < m)=univ:=by ext j;simp
 rw [y,fE e _ (fun i => dist (g₁ i) (g₂ i)) (fun _ => rfl)] at z;exact z
private theorem Pa {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Fintype ι]
  [Nonempty ι] (hX : IsCAT0 X) (g₁ g₂ : ι → X) : dist (barycenter g₁) (barycenter g₂)^2 ≤
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist (g₁ i) (g₂ i)^2:=by
 have k:=P9 hX g₁ g₂;have q : (0:ℝ) < Fintype.card ι := nZ.mpr Fintype.card_pos
 have v : dist (barycenter g₁) (barycenter g₂)^2 ≤ ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist (g₁ i)
  (g₂ i))^2:=pW dO k 2
 have w : (∑ i : ι, dist (g₁ i) (g₂ i))^2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, dist (g₁ i) (g₂ i)^2:=by
  have h1:=sX (univ : Finset ι) (fun _ => (1:ℝ)) (fun i => dist (g₁ i) (g₂
   i));simpa using h1
 refine v.trans ?_;rw [mW];have h1:=mL w (qO (Fintype.card ι : ℝ)⁻¹)
 refine h1.trans (t5 ?_);field_simp [q.ne']
private theorem Pb {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (g₁ g₂
  : Bool → X) : dist (barycenter g₁) (barycenter g₂)^2 ≤ (1/4:ℝ)*(dist (g₁ false) (g₂ false)
  ^ 2+dist (g₁ false) (g₂ true)^2+dist (g₁ true) (g₂ false)^2+dist (g₁ true) (g₂ true)^2
  - dist (g₁ false) (g₁ true)^2 - dist (g₂ false) (g₂ true)^2):=by
 have k : ∀ g : Bool → X, ∀ z : X, dist z (barycenter g)^2 ≤ (1/2:ℝ)*dist z (g false)^2 +
   (1/2:ℝ)*dist z (g true)^2 - (1/4:ℝ) * dist (g false) (g true) ^ 2 := by
  intro g z;have y:=P5 hX g z
  have u : dist (g false) (barycenter g)^2+dist (g true) (barycenter g)^2 =
   (1/2:ℝ)*dist (g false) (g true)^2:=by
   apply lA
   · obtain ⟨m,hm⟩:=P0 hX (g false) (g true);have d:=P3 hX g m
     have c:=hm (g false);rw [dS] at c
     have b:=hm (g true);rw [dS,dC (g true) (g false)] at b;simp only [fB] at d;linarith
   · have j:=dT (g false) (barycenter g) (g true)
     rw [dC (barycenter g) (g true)] at j; have hnn : 0 ≤ (dist (g false) (barycenter g) -
       dist (g true) (barycenter g))^2:=qO _
     have hsq : dist (g false) (g true) ^ 2 ≤ (dist (g false) (barycenter g) + dist (g true)
      (barycenter g))^2:=pW dO j 2;linarith
  simp only [Fintype.card_bool,nC,fB] at y;rw [dC (g false) z,dC (g true) z] at y;linarith
 have h1:=k g₁ (barycenter g₂);rw [dC (barycenter g₂) (barycenter g₁)] at h1
 have h2:=k g₂ (g₁ false);have h3:=k g₂ (g₁ true)
 rw [dC (barycenter g₂) (g₁ false),dC (barycenter g₂) (g₁ true)] at h1;linarith
private theorem Pc {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (g :
  Bool → X) : dist (g false) (barycenter g)^2+dist (g true) (barycenter g)^2=(1/2:ℝ) *
  dist (g false) (g true)^2:=by
 apply lA
 · obtain ⟨m,hm⟩:=P0 hX (g false) (g true);have w:=P3 hX g m
   have v:=hm (g false);rw [dS] at v;have j:=hm (g true);rw [dS,dC (g true) (g false)] at j
   simp only [fB] at w;linarith
 · have q:=dT (g false) (barycenter g) (g true);rw [dC (barycenter g) (g true)] at q
   have hnn : 0 ≤ (dist (g false) (barycenter g) - dist (g true) (barycenter g))^2:=qO _
   have hsq : dist (g false) (g true)^2 ≤ (dist (g false) (barycenter g)+dist (g true)
    (barycenter g))^2:=pW dO q 2;linarith
private theorem Pd {n : ℕ} {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] (hX : IsCAT0
  X) (f : J n → X) {S : Finset (J n)} {u v : J n} (huv : u ≠ v) (hS : S = {u, v}) :
  subsetBarycenter f S=barycenter (fun b : Bool => if b then f v else f u):=by
 let e : Bool ≃ {y : J n // y ∈ S} :=
  { toFun:=fun b => if b then ⟨v,by simp [hS]⟩ else ⟨u,by simp [hS]⟩
    invFun:=fun y => if y.1=v then true else false
    left_inv:=fun b => by cases b <;> simp [huv]
    right_inv:=fun ⟨y,hy⟩ => by
     have hy' : y=u ∨ y=v:=by simpa [hS] using hy
     rcases hy' with rfl | rfl
     · simp [huv]
     · simp }
 have k : ((fun x : {y : J n // y ∈ S} => f x.1) ∘ e) = (fun b : Bool => if b then f v else f u):=by
  ext b;cases b <;> rfl
 have j : Nonempty {y : J n // y ∈ S}:=⟨⟨u,by simp [hS]⟩⟩;simpa [subsetBarycenter,k] using
  (@P7 X {y : J n // y ∈ S} Bool _ _ _ _ _ j hX e (fun x => f x.1)).symm

/-! ## Section 3: Walsh-Fourier Calculus on `Cube n` and Hilbert-Space Parseval Identities -/
private theorem Pe (n : ℕ) : Fintype.card (J n) = 2 ^ n := by
 simp
private theorem Pf {n : ℕ} (A : Finset (Fin n)) (x : J n) : walshChar A x = 1 ∨ walshChar A x =
  -1:=by
 unfold walshChar;induction A using Finset.induction_on with
 | empty => left;simp
 | @insert i B hi ih =>
  rw [prod_insert hi];rcases ih with h | h <;> cases x i <;> simp [h]
private theorem Pg {n : ℕ} (A : Finset (Fin n)) (x : J n) (j : Fin n) : walshChar A (flipCoord x
  j)=if j ∈ A then -walshChar A x else walshChar A x:=by
 unfold walshChar flipCoord
 by_cases hj : j ∈ A
 · rw [iP hj, ← Finset.mul_prod_erase A _ hj, ← Finset.mul_prod_erase A (fun i => if x i then
    (-1 : ℤ) else 1) hj]
   have k : ∏ i ∈ A.erase j, (if Function.update x j (!x j) i then (-1 : ℤ) else 1)=∏ i ∈ A.erase
     j, (if x i then (-1 : ℤ) else 1):=prod_congr rfl fun i hi => by
    simp [Finset.ne_of_mem_erase hi]
   rw [k];cases x j <;> simp
 · rw [iG hj];refine prod_congr rfl fun i hi => ?_;have q : i ≠ j:=fun h => hj (h ▸ hi)
   simp [q]
private theorem Ph {n : ℕ} (j : Fin n) :
    Function.Involutive (fun x : J n => flipCoord x j):=fun x => by
  ext i;unfold flipCoord
  by_cases hij : i=j
  · subst hij;simp
  · simp [hij]
private def Pi {n : ℕ} (j : Fin n) : J n ≃ J n :=
  (Ph j).toPerm
private def Pj {n : ℕ} {A : Finset (Fin n)} {j : Fin n} (hj : j ∈ A) :
    {x : J n // x ∈ posHalf A} ≃ {x : J n // x ∈ negHalf A} :=
  { toFun:=fun ⟨x,hx⟩ => ⟨flipCoord x j, by
      simp only [posHalf, negHalf, mF, mV, tA] at hx ⊢
      rw [Pg, iP hj, hx]⟩
    invFun:=fun ⟨x,hx⟩ => ⟨flipCoord x j, by
      simp only [posHalf, negHalf, mF, mV, tA] at hx ⊢
      rw [Pg, iP hj, hx, neg_neg]⟩
    left_inv:=fun ⟨x,_⟩ => xS (Ph j x)
    right_inv:=fun ⟨x,_⟩ => xS (Ph j x) }
private theorem Pk {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) : (posHalf A).card = 2 ^ (n - 1) ∧
  (negHalf A).card=2^(n - 1):=by
 obtain ⟨j,hj⟩:=hA;have heq : (posHalf A).card=(negHalf A).card:=by
  simpa [fY] using Fintype.card_congr (Pj hj)
 have k : Disjoint (posHalf A) (negHalf A):=dL.mpr fun x h1 h2 => by
   simp only [posHalf,negHalf,mF] at h1 h2;omega
 have q : posHalf A ∪ negHalf A=univ:=by
  ext x;simp only [mU,posHalf,negHalf,mF,mV,tA,iff_true];exact Pf A x
 have z : (posHalf A).card+(negHalf A).card=2^n:=by
  rw [← cU k,q,cV,Pe]
 have hn : 1 ≤ n:=Nat.one_le_of_lt j.2;have h2n : 2^n=2*2^(n - 1):=by
  conv_lhs => rw [← nS hn,pT]
 omega
private theorem Pl {n : ℕ} (A : Finset (Fin n)) : (posHalf A).Nonempty :=
  ⟨fun _ => false, mF.mpr ⟨mV _,prod_eq_one fun _ _ => rfl⟩⟩
private theorem Pm {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) : (negHalf A).Nonempty := by
 have hc:=(Pk hA).2;exact cP.mp (by rw [hc];positivity)
private theorem Po {n : ℕ} (j : Fin n) (x : J n) :
    Pi j x=flipCoord x j:=rfl
private theorem Pq {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) : ∑ x : J n, (walshChar A x :
  ℝ)=0:=by
 obtain ⟨j,hj⟩:=hA
 have h : ∑ x : J n, (walshChar A x : ℝ)=-∑ x : J n, (walshChar A x : ℝ):=by
  conv_lhs =>
   rw [← eC (Pi j) (fun x => (walshChar A x : ℝ))]
  rw [← sN];refine sC rfl fun x _ => ?_;rw [Po,Pg,iP hj,iR]
 linarith
private theorem Ps {n : ℕ} (A B : Finset (Fin n)) (x : J n) : walshChar (symmDiff A B) x =
  walshChar A x*walshChar B x:=by
 let s : Fin n → ℤ:=fun i => if x i then -1 else 1
 have z : ∀ i : Fin n, s i*s i=1:=fun i => by dsimp only [s];cases x i <;> rfl
 have v : symmDiff A B=(A \ B) ∪ (B \ A):=Finset.symmDiff_def A B
 have k : Disjoint (A \ B) (B \ A):=disjoint_sdiff_sdiff
 change (∏ i ∈ symmDiff A B,s i)=(∏ i ∈ A,s i)*(∏ i ∈ B,s i)
 rw [v, prod_union k, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)), ←
  Finset.prod_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := B))]
 have ha : A \ (A ∩ B)=A \ B:=by simp
 have hb : B \ (A ∩ B)=B \ A:=by simp
 rw [ha,hb];have q : (∏ i ∈ A ∩ B,s i)*(∏ i ∈ A ∩ B,s i)=1:=by
  rw [← Finset.prod_mul_distrib];exact prod_eq_one fun i _ => z i
 calc
  (∏ i ∈ A \ B,s i)*(∏ i ∈ B \ A,s i)
  = (∏ i ∈ A \ B,s i) * (∏ i ∈ B \ A,s i) * 1:=(mul_one _).symm
  _ = (∏ i ∈ A \ B,s i) * (∏ i ∈ B \ A,s i) * ((∏ i ∈ A ∩ B,s i)*(∏ i ∈ A ∩ B,s i)):=by rw [q]
  _ = ((∏ i ∈ A \ B,s i) * (∏ i ∈ A ∩ B,s i)) * ((∏ i ∈ B \ A,s i)*(∏ i ∈ A ∩ B,s i)):=by ring
private theorem Pt {n : ℕ} (A B : Finset (Fin n)) : ∑ x : J n, (walshChar A x : ℝ) * (walshChar B
  x : ℝ)=if A=B then (2:ℝ)^n else 0:=by
 have k : ∀ x : J n, (walshChar A x : ℝ)*(walshChar B x : ℝ)=(walshChar (symmDiff A B) x : ℝ)
   := fun x => by
  rw [Ps,Int.cast_mul]
 simp_rw [k]
 by_cases z : A=B
 · subst z;simp [walshChar]
 · rw [iG z];refine Pq (nI.mpr ?_);intro j;exact z (symmDiff_eq_bot.mp j)
private theorem Pu {n : ℕ} (x y : J n) : ∑ A : Finset (Fin n), (walshChar A x : ℝ) * (walshChar A
  y : ℝ)=if x=y then (2:ℝ)^n else 0:=by
 have q : ∑ A : Finset (Fin n), (walshChar A x : ℝ)*(walshChar A y : ℝ) =
  ∏ i : Fin n, (1+(if x i then (-1 : ℝ) else 1)*(if y i then (-1 : ℝ) else 1)):=by
  let ec : Finset (Fin n) ≃ Finset (Fin n) :=
   { toFun:=fun A => Aᶜ
     invFun:=fun A => Aᶜ
     left_inv:=compl_compl
     right_inv:=compl_compl }
  rw [Fintype.prod_add,← eC ec];refine sC rfl fun A _ => ?_
  change (walshChar Aᶜ x : ℝ)*(walshChar Aᶜ y : ℝ)=_;simp only [Finset.prod_const_one, oM,
   walshChar, Int.cast_prod, ← Finset.prod_mul_distrib, Int.cast_ite, iR, Int.cast_one]
 rw [q]
 by_cases v : x=y
 · subst v
   have h2 : ∀ i : Fin n, (1:ℝ)+(if x i then (-1 : ℝ) else 1)*(if x i then (-1 : ℝ) else 1) =
     2:=fun i => by
    cases x i <;> norm_num
   simp_rw [h2];simp
 · rw [iG v];have w : ∃ i : Fin n, x i ≠ y i:=Function.ne_iff.mp v;obtain ⟨i,hi⟩:=w
   refine Finset.prod_eq_zero (mV i) ?_;cases hx : x i <;> cases hy : y i <;> simp_all
private noncomputable def Pv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F : J n → E) (A : Finset (Fin n)) : E :=
  ((2:ℝ)^n)⁻¹ • ∑ x : J n, (walshChar A x : ℝ) • F x
private theorem Pw {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : J n →
  E) : ∑ A : Finset (Fin n), ‖Pv F A‖ ^ 2=((2:ℝ)^n)⁻¹ * ∑ x : J n, ‖F x‖ ^ 2:=by
 have z : (0:ℝ) < (2:ℝ)^n:=by positivity
 have k : ∀ A : Finset (Fin n), ‖Pv F A‖ ^ 2=((2:ℝ)^n)⁻¹ ^ 2 * ∑ x : J n, ∑ y : J n,
   ((walshChar A x : ℝ)*(walshChar A y : ℝ)) * @inner ℝ E _ (F x) (F y):=by
  intro A;rw [← r5];unfold Pv;rw [r7,r8,sum_inner];simp_rw [inner_sum,r7,r8]
  have : ∀ x y : J n, (walshChar A x : ℝ)*((walshChar A y : ℝ) * @inner ℝ E _ (F x) (F y)) =
    ((walshChar A x : ℝ)*(walshChar A y : ℝ)) * @inner ℝ E _ (F x) (F y):=fun _ _ => by
   ring
  simp_rw [this];ring
 simp_rw [k,← mS];rw [sV]
 have j : ∑ x : J n, ∑ i : Finset (Fin n), ∑ y : J n, ((walshChar i x : ℝ) * (walshChar i y :
   ℝ)) * @inner ℝ E _ (F x) (F y) =
  (2:ℝ)^n * ∑ x : J n, ‖F x‖ ^ 2:=by
  refine (sC rfl fun x _ => ?_).trans (mS _ _ _).symm;rw [sV]
  have q : ∀ y : J n, ∑ i : Finset (Fin n), ((walshChar i x : ℝ)*(walshChar i y : ℝ)) * @inner
    ℝ E _ (F x) (F y) =
    if x = y then (2:ℝ) ^ n * ‖F x‖ ^ 2 else 0 := by
   intro y;rw [← sum_mul,Pu]
   by_cases v : x=y
   · subst v;rw [iP rfl,iP rfl,r5]
   · simp [v]
  simp_rw [q];simp
 rw [j];field_simp [z.ne']
private theorem Px {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : J n →
  E) : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty), ‖Pv F A‖ ^ 2=((2:ℝ)^n)⁻¹ * ∑
  x : J n, ‖F x - ((2:ℝ)^n)⁻¹ • ∑ y : J n, F y‖ ^ 2:=by
 let k : E:=((2:ℝ)^n)⁻¹ • ∑ y : J n, F y;have b : ((2:ℝ)^n : ℝ) ≠ 0:=by positivity
 have d:=Pw F
 have u : ∑ A : Finset (Fin n), ‖Pv F A‖ ^ 2=‖Pv F ∅‖ ^ 2+∑ A ∈ univ.filter (fun A : Finset (Fin
   n) => A.Nonempty), ‖Pv F A‖ ^ 2 := by
  rw [← aE _ _ (mV (∅ : Finset (Fin n)))];congr 1;refine sC ?_ fun _ _ => rfl;ext A;simp [nI]
 have h0 : Pv F ∅ = k:=by simp [Pv,walshChar,k]
 have c : ((2:ℝ)^n)⁻¹ * ∑ x : J n, ‖F x - k‖ ^ 2 = ((2:ℝ)^n)⁻¹ * ∑ x : J n, ‖F x‖ ^ 2 - ‖k‖ ^ 2:=by
  have g : ∀ x : J n, ‖F x - k‖ ^ 2=‖F x‖ ^ 2 - 2 * @inner ℝ E _ (F x) k+‖k‖ ^ 2:=fun x =>
   w5 (F x) k;simp_rw [g, sA, sB, ← mS, ← sum_inner,
   sK, cV, Pe, nM, nW, nC]
  have w : @inner ℝ E _ (∑ x : J n,F x) k=(2:ℝ)^n*‖k‖ ^ 2:=by
   have m : ∑ x : J n, F x=(2:ℝ)^n • k:=by simp [k,K8,b]
   rw [m,r7,r5]
  rw [w];have h2ne' : ((2:ℝ)^n) ≠ 0:=b
  calc
   ((2:ℝ)^n)⁻¹ * (∑ x : J n, ‖F x‖ ^ 2 - 2*((2:ℝ)^n*‖k‖ ^ 2)+(2:ℝ)^n*‖k‖ ^ 2)
   = ((2:ℝ) ^ n)⁻¹ * ∑ x : J n, ‖F x‖ ^ 2 - (((2:ℝ) ^ n)⁻¹ * (2:ℝ) ^ n) * ‖k‖ ^ 2:=by
    ring
   _ = ((2:ℝ) ^ n)⁻¹ * ∑ x : J n, ‖F x‖ ^ 2 - ‖k‖ ^ 2:=by rw [iM h2ne',oM]
 rw [h0] at u;linarith [d,u,c]
private theorem Py {n : ℕ} (g : J n → ℝ) : ∑ A ∈ univ.filter (fun A : Finset (Fin n) =>
  A.Nonempty), (((2:ℝ)^n)⁻¹ * ∑ x : J n, (walshChar A x : ℝ)*g x)^2=((2:ℝ)^n)⁻¹ * ∑
  x : J n, (g x - ((2:ℝ)^n)⁻¹ * ∑ y : J n, g y)^2:=by
 simpa [Pv,eM,J2,mW,qA] using Px (E:=ℝ) g
private theorem Pz {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hn : 1 ≤ n)
  (F : J n → E) : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty), (A.card : ℝ)^2 *
  ‖Pv F A‖ ^ 2=(1/4:ℝ)*((2:ℝ)^n)⁻¹ * (n : ℝ)^2 * ∑ x : J n, ‖F x - (n : ℝ)⁻¹ • ∑ j
  : Fin n, F (flipCoord x j)‖ ^ 2:=by
 have v : (n : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
 let G : J n → E:=fun x => (n : ℝ) • F x - ∑ j : Fin n, F (flipCoord x j)
 have k : ∀ A : Finset (Fin n), Pv G A=(2*(A.card : ℝ)) • Pv F A:=by
  intro A;unfold Pv;have q : ∀ j : Fin n, ∑ x : J n, (walshChar A x : ℝ) • F (flipCoord x j) =
    (if j ∈ A then (-1 : ℝ) else 1) • ∑ x : J n, (walshChar A x : ℝ) • F x := by
   intro j
   conv_lhs =>
    rw [← eC (Pi j) (fun x => (walshChar A x : ℝ) • F (flipCoord x j))]
   have z : ∑ x : J n, (walshChar A (Pi j x) : ℝ) • F (flipCoord (Pi j x) j)=∑ x : J n, ((if
     j ∈ A then -(walshChar A x) else walshChar A x : ℤ) : ℝ) • F x:=sC rfl fun x _ => by
     rw [Po, show flipCoord (flipCoord x j) j = x from Ph j x, Pg]
   rw [z]
   by_cases hj : j ∈ A
   · simp only [iP hj,iR,neg_smul,sN,K6]
   · simp only [iG hj,K6]
  have w : ∑ x : J n, (walshChar A x : ℝ) • G x =
   (2*(A.card : ℝ)) • ∑ x : J n, (walshChar A x : ℝ) • F x:=by
   have hG : ∑ x : J n, (walshChar A x : ℝ) • G x=(n : ℝ) • (∑ x : J n, (walshChar A x : ℝ)
     • F x) -
     ∑ j : Fin n, ∑ x : J n, (walshChar A x : ℝ) • F (flipCoord x j) := by
    simp only [G,smul_sub,sB,Finset.smul_sum];rw [sV (s:=(univ : Finset (Cube n)))];congr 1
    refine sC rfl fun x _ => smul_comm _ _ _
   rw [hG];simp_rw [q,← Finset.sum_smul]
   have d : (n : ℝ) - ∑ j : Fin n, (if j ∈ A then (-1 : ℝ) else 1)=2*(A.card : ℝ):=by
    have h1 : ∑ j : Fin n, (if j ∈ A then (-1 : ℝ) else 1) = (n : ℝ) - 2 * (A.card : ℝ):=by
     have : ∀ j : Fin n, (if j ∈ A then (-1 : ℝ) else 1) = (1 : ℝ) - (if j ∈ A then (2 : ℝ) else 0)
       := fun j => by
      split_ifs <;> norm_num
     simp_rw [this, sB, sK, cV, fN, nM, mul_one,
      Finset.sum_ite_mem, Finset.univ_inter, sK, nM]; ring
    linarith
   rw [← sub_smul,d]
  rw [w,smul_comm]
 have c:=Pw G
 have b : ∑ A : Finset (Fin n), ‖Pv G A‖ ^ 2=4 * ∑ A ∈ univ.filter (fun A : Finset (Fin n) =>
   A.Nonempty),
   (A.card : ℝ)^2*‖Pv F A‖ ^ 2:=by
  rw [← aE _ _ (mV (∅ : Finset (Fin n)))];have h0 : ‖Pv G ∅‖ ^ 2=0:=by simp [k]
  rw [h0,zA,mS];refine sum_bij (fun A _ => A) ?_ ?_ ?_ ?_
  · intro A hA;simpa [nI] using Finset.ne_of_mem_erase hA
  · intro _ _ _ _ h;exact h
  · intro A hA;refine ⟨A, mE.mpr ⟨?_,mV A⟩, rfl⟩;exact nI.mp (mF.mp hA).2
  · intro A _;rw [k,r4,mW,J1 (by positivity)];ring
 have u : ∀ x : J n, ‖G x‖ ^ 2 =
  (n : ℝ)^2*‖F x - (n : ℝ)⁻¹ • ∑ j : Fin n, F (flipCoord x j)‖ ^ 2:=by
  intro x;have m : G x=(n : ℝ) • (F x - (n : ℝ)⁻¹ • ∑ j : Fin n, F (flipCoord x j)):=by
   simp [G,smul_sub,K8,v]
  rw [m,r4,mW,J1 (Nat.cast_nonneg n)]
 simp_rw [u,← mS] at c;rw [b] at c;linarith
private theorem PA (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : IsCAT0 E := by
 intro x y;refine ⟨fun t => (1 - t) • x+t • y,by simp,by simp,fun z t _ => t5 ?_⟩
 simp only [J8]
 have q : z - ((1 - t) • x+t • y)=(1 - t) • (z - x)+t • (z - y):=by
  calc
   z - ((1 - t) • x+t • y)
   = ((1 - t) + t) • z - ((1 - t) • x + t • y):=by rw [sub_add_cancel,K6]
   _ = (1 - t) • (z - x) + t • (z - y):=by rw [K5,smul_sub,smul_sub];abel
 rw [q,norm_add_sq_real,r4,r4,r7,r8];have h1 : ‖1 - t‖ ^ 2=(1 - t)^2:=by rw [J2,qA]
 have h2 : ‖t‖ ^ 2=t^2:=by rw [J2,qA]
 have k : ‖x - y‖ ^ 2=‖z - x‖ ^ 2+‖z - y‖ ^ 2 - 2 * @inner ℝ E _ (z - x) (z - y):=by
  have : x - y=(z - y) - (z - x):=by abel
  rw [this,w5,real_inner_comm];ring
 rw [mW,mW,h1,h2,k];ring
private theorem PB {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  [Nonempty ι] (g : ι → E) : barycenter g=(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i:=by
 set m:=(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i
 have w : (Fintype.card ι : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
 have j : ∑ i : ι, (g i - m)=0:=by
  rw [sB,sK,cV,← Nat.cast_smul_eq_nsmul ℝ];simp [m,K8,w]
 have hm : IsBarycenter g m:=by
  intro q;have u : ∀ i : ι, dist (g i) q^2 =
   dist (g i) m^2+2 * @inner ℝ E _ (g i - m) (m - q)+‖m - q‖ ^ 2:=by
   intro i;simp only [J8];have : g i - q=(g i - m)+(m - q):=by abel
   rw [this,norm_add_sq_real]
  simp_rw [u,sA,← mS,← sum_inner,j,inner_zero_left,mZ,aZ2]
  have hnn : 0 ≤ ∑ _i : ι, ‖m - q‖ ^ 2:=sO fun _ _ => qO _;linarith
 have b : ∃ p : E, IsBarycenter g p:=⟨m,hm⟩;have hb : IsBarycenter g (barycenter g):=by
  unfold barycenter;rw [fD b];exact cX b
 have hst:=P2 (PA E) hm (barycenter g);have hle:=hb m
 have v : (0:ℝ) < Fintype.card ι := nZ.mpr Fintype.card_pos
 have hsq : dist (barycenter g) m^2 ≤ 0:=nonpos_of_mul_nonpos_right (by linarith) v
 exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [qO (dist (barycenter g) m)]))
private theorem PC {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : J n →
  E) {A : Finset (Fin n)} (hA : A.Nonempty) : subsetBarycenter f (posHalf A)=barycenter f+Pv f A
  ∧ subsetBarycenter f (negHalf A)=barycenter f - Pv f A:=by
 rcases hA with ⟨j,hj⟩
 have hA' : A.Nonempty:=⟨j,hj⟩;have hn : 1 ≤ n:=Nat.one_le_of_lt j.2
 have q1 : (2:ℝ)^n=2*(2:ℝ)^(n - 1):=by
  conv_lhs => rw [← nS hn,pT]
 have p : ((2:ℝ)^(n - 1) : ℝ) ≠ 0:=by positivity
 have u:=Pk hA';have c : Nonempty {y : J n // y ∈ posHalf A}:=(Pl A).to_subtype
 have d : Nonempty {y : J n // y ∈ negHalf A}:=(Pm hA').to_subtype
 have t : subsetBarycenter f (posHalf A) = ((2:ℝ)^(n - 1))⁻¹ • ∑ x ∈ posHalf A, f x:=by
  unfold subsetBarycenter;rw [@PB E _ _ _ _ c,fY,u.1,uA,sT (posHalf A) f];simp
 have q0 : subsetBarycenter f (negHalf A) = ((2:ℝ)^(n - 1))⁻¹ • ∑ x ∈ negHalf A, f x:=by
  unfold subsetBarycenter;rw [@PB E _ _ _ _ d,fY,u.2,uA,sT (negHalf A) f];simp
 have s : barycenter f=((2:ℝ)^n)⁻¹ • ∑ x : J n, f x:=by rw [PB,Pe];simp
 have b : Disjoint (posHalf A) (negHalf A):=dL.mpr fun x h1 h2 => by
   simp only [posHalf,negHalf,mF] at h1 h2;omega
 have k : posHalf A ∪ negHalf A=univ:=by
  ext x;simp only [mU,posHalf,negHalf,mF,mV,tA,iff_true];exact Pf A x
 have q : ∑ x : J n, f x=(∑ x ∈ posHalf A,f x)+∑ x ∈ negHalf A, f x:=by
  rw [← k,sU b]
 have z : ∑ x : J n, (walshChar A x : ℝ) • f x = (∑ x ∈ posHalf A,f x) - ∑ x ∈ negHalf A, f x:=by
  rw [← k,sU b]
  have hp : ∑ x ∈ posHalf A, (walshChar A x : ℝ) • f x=∑ x ∈ posHalf A, f x:=sC rfl fun x
    hx => by
    simp [(mF.mp hx).2]
  have hn' : ∑ x ∈ negHalf A, (walshChar A x : ℝ) • f x=-∑ x ∈ negHalf A, f x:=by
   rw [← sN];exact sC rfl fun x hx => by simp [(mF.mp hx).2]
  rw [hp,hn',bE2]
 have w : ((2:ℝ)^n)⁻¹ = (1/2:ℝ)*((2:ℝ)^(n - 1))⁻¹ := by rw [q1];field_simp [p]
 constructor
 · rw [t,s,Pv,q,z,w,← smul_add]
   rw [show (∑ x ∈ posHalf A,f x)+(∑ x ∈ negHalf A,f x)+((∑ x ∈ posHalf A,f x) - ∑ x ∈
     negHalf A, f x) = (2 : ℝ) • ∑ x ∈ posHalf A, f x by
    rw [K7]; abel]
   rw [K8];congr 1;ring
 · rw [q0,s,Pv,q,z,w,← smul_sub]
   rw [show (∑ x ∈ posHalf A,f x)+(∑ x ∈ negHalf A,f x) - ((∑ x ∈ posHalf A,f x) - ∑ x ∈
     negHalf A, f x) = (2 : ℝ) • ∑ x ∈ negHalf A, f x by
    rw [K7]; abel]
   rw [K8];congr 1;ring

/-- Exact Walsh-Fourier Parseval and discrete-Laplacian Parseval identities in every real inner
product space `E` (even without assuming completeness, as finite empirical means exist in `E`). -/
theorem hilbert_parseval_and_laplacian {n : ℕ} (hn : 1 ≤ n) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : Cube n → E) :
    walshEnergy f = cubeVariance f ∧
    halfCubeEnergy f = cubeVariance f ∧
    posHalfCubeEnergy f = cubeVariance f ∧
    laplacianWalshEnergy f = (1/4:ℝ) * laplacianEnergy f := by
 have q : ∀ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty),
  walshCoeffSq f A=‖Pv f A‖ ^ 2:=by
  intro A hA;obtain ⟨hp,hn'⟩:=PC f (mF.mp hA).2;unfold walshCoeffSq
  rw [hp, hn', J8, show barycenter f+Pv f A - (barycenter f - Pv f A)=(2:ℝ) • Pv f A
    by rw [K7]; abel, r4, J1 (by norm_num : (0 : ℝ) ≤ 2), mW]
  ring
 have k : cubeVariance f = ((2:ℝ)^n)⁻¹ * ∑ x : J n, ‖f x - ((2:ℝ)^n)⁻¹ • ∑ y : J n, f y‖ ^ 2:=by
  unfold cubeVariance;rw [PB,Pe];simp [J8]
 have hw : walshEnergy f=cubeVariance f:=by unfold walshEnergy;rw [sC rfl q,Px,k]
 have z : posHalfCubeEnergy f=cubeVariance f:=by
  unfold posHalfCubeEnergy
  have u : ∀ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty), dist (subsetBarycenter f
    (posHalf A)) (barycenter f) ^ 2 =
    ‖Pv f A‖ ^ 2 := by
   intro A hA;rw [(PC f (mF.mp hA).2).1,J8,B3]
  rw [sC rfl u,Px,k]
 have d : halfCubeEnergy f=cubeVariance f:=by
  unfold halfCubeEnergy
  have g : ∀ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty), dist (subsetBarycenter f
    (posHalf A)) (barycenter f) ^ 2 + dist (subsetBarycenter f (negHalf A)) (barycenter f) ^ 2 =
    2 * ‖Pv f A‖ ^ 2 := by
   intro A hA;obtain ⟨hp,hn'⟩:=PC f (mF.mp hA).2
   rw [hp, hn', J8, J8, B3, show barycenter f - Pv f A -
    barycenter f = -Pv f A by abel, norm_neg]; ring
  rw [sC rfl g,← mS,Px,k];ring
 have v : laplacianWalshEnergy f=(1/4:ℝ)*laplacianEnergy f:=by
  unfold laplacianWalshEnergy laplacianEnergy
  have c : ∀ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty), (A.card : ℝ)^2*walshCoeffSq
    f A=(A.card : ℝ)^2*‖Pv f A‖ ^ 2:=fun A hA => by
   rw [q A hA]
  have w : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  have b : ∀ x : J n, dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j)))^2=‖f x -
    (n : ℝ)⁻¹ • ∑ j : Fin n, f (flipCoord x j)‖ ^ 2:=fun x => by
   rw [@PB E (Fin n) _ _ _ w,fN,J8]
  rw [sC rfl c,Pz hn];simp_rw [b];ring
 exact ⟨hw,d,z,v⟩
private theorem PD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hsc : ∀ x y : E, ‖x‖ = ‖y‖
  → ‖x+y‖ = ‖x‖ + ‖y‖ → x=y) (u v : E) : ∀ p : E, (∀ q : E, dist u p^2+dist v p^2 ≤ dist u
  q^2+dist v q^2) ↔ p=(1/2:ℝ) • (u+v):=by
 set m : E:=(1/2:ℝ) • (u+v);have q4 : u - m=(1/2:ℝ) • (u - v):=by
  calc
   u - (1/2:ℝ) • (u+v)
   = ((1/2:ℝ) + (1/2:ℝ)) • u - (1/2:ℝ) • (u + v):=by norm_num
   _ = (1/2:ℝ) • (u - v):=by rw [K5,smul_add,smul_sub];abel
 have q2 : v - m=-((1/2:ℝ) • (u - v)):=by
  calc
   v - (1/2:ℝ) • (u+v)
   = ((1/2:ℝ) + (1/2:ℝ)) • v - (1/2:ℝ) • (u + v):=by norm_num
   _ = -((1/2:ℝ) • (u - v)):=by rw [K5,smul_add,smul_sub];abel
 have g : dist u m^2+dist v m^2=(1/2:ℝ)*‖u - v‖ ^ 2:=by
  rw [J8, J8, q4, q2, norm_neg, r4, J1
   (by norm_num : (0:ℝ) ≤ 1/2)];ring
 have t : ∀ q : E, (1/2:ℝ)*‖u - v‖ ^ 2 ≤ dist u q^2+dist v q^2:=by
  intro q;simp only [J8];have q0 : ‖u - v‖ ≤ ‖u - q‖ + ‖q - v‖:=by
   simpa [sub_add_sub_cancel] using norm_add_le (u - q) (q - v)
  rw [r1 q v] at q0;nlinarith only [q0,qO (‖u - q‖ - ‖v - q‖),r2 (u - v)]
 intro p;constructor
 · intro hp;have q1:=hp m;rw [g] at q1;simp only [J8] at q1
   have q0 : ‖u - v‖ ≤ ‖u - p‖ + ‖p - v‖:=by
    simpa [sub_add_sub_cancel] using norm_add_le (u - p) (p - v)
   have htr' : ‖u - v‖ ≤ ‖u - p‖ + ‖v - p‖ := by simpa [r1 p v] using q0
   have k : ‖u - p‖ = ‖p - v‖:=by
    rw [r1 p v]; nlinarith [qO (‖u - p‖ - ‖v - p‖), r2 (u - v)]
   have s : ‖(u - p)+(p - v)‖ = ‖u - p‖ + ‖p - v‖:=by
    rw [sub_add_sub_cancel]; apply lA q0; rw [← k]
    have h1 : ‖u - p‖ ^ 2 ≤ (1/4:ℝ) * ‖u - v‖ ^ 2:=by
     rw [r1 p v] at k; rw [← k] at q1; linarith
    have h2 : (‖u - p‖ + ‖u - p‖) ^ 2 = ‖u - v‖ ^ 2:=by
     rw [r1 p v] at k; have q5 : ‖u - v‖ ^ 2 ≤ (‖u - p‖ + ‖u - p‖) ^ 2:=by
      rw [← k] at htr'; exact pW (r2 _) htr' 2
     linarith
    have h3 : 0 ≤ ‖u - p‖ + ‖u - p‖ := by positivity
    exact ((sq_eq_sq₀ h3 (r2 _)).mp h2).le
   have q3 : u - p=p - v:=hsc (u - p) (p - v) k s;have q6 : (2:ℝ) • p=u+v:=by
    rw [K7]
    calc
     p+p=p+(u - (p - v)):=by rw [← q3];abel
     _ = u + v:=by abel
   calc
    p=(1/2:ℝ) • (2:ℝ) • p:=by rw [K8];norm_num
    _ = m:=by rw [q6]
 · rintro rfl q;rw [g];exact t q

/-- Jordan-von Neumann converse: a real normed space `E` satisfies `IsCAT0 E` if and only if its
norm arises from a real inner product, and among strictly convex real normed spaces (such as all
`L^p` spaces with `1 < p < ∞`), the dimension-`2` Bessel inequality `walshEnergy f ≤ cubeVariance f`
holds for all `f : Cube 2 → E` if and only if the norm arises from a real inner product. -/
theorem normed_bessel_dim_two_iff_inner (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (IsCAT0 E ↔ ∃ _ : InnerProductSpace ℝ E,True) ∧
    (StrictConvex ℝ (Metric.closedBall (0 : E) 1) →
      ((∀ f : Cube 2 → E,walshEnergy f ≤ cubeVariance f) ↔
        ∃ _ : InnerProductSpace ℝ E, True)) := by
 have n : (∀ u v : E, ‖u+v‖ * ‖u+v‖ + ‖u - v‖ * ‖u - v‖ =
  2*(‖u‖ * ‖u‖ + ‖v‖ * ‖v‖)) ↔ ∃ _ : InnerProductSpace ℝ E, True:=by
  constructor
  · intro hp;exact ⟨(InnerProductSpace.ofNorm (𝕜 := ℝ) hp : InnerProductSpace ℝ E),trivial⟩
  · rintro ⟨ip,_⟩ u v;let _ : InnerProductSpace ℝ E:=ip
    simpa only [sq] using parallelogram_law_with_norm (𝕜 := ℝ) u v
 constructor
 · rw [← n];constructor
   · intro qp;have qv : ∀ u v : E, 2*(‖u‖ ^ 2+‖v‖ ^ 2) ≤ ‖u+v‖ ^ 2+‖u - v‖ ^ 2:=by
      intro u v;obtain ⟨m,hm⟩:=P0 qp u (-u);have h1:=hm v;have h2:=hm (-v)
      simp only [J8, sub_neg_eq_add] at h1 h2
      have h3 : ‖-v - m‖ = ‖v+m‖ := by rw [show -v - m=-(v+m) by abel,norm_neg]
      have h4 : ‖-v - u‖ = ‖u+v‖ := by rw [show -v - u=-(u+v) by abel,norm_neg]
      have h5 : ‖-v+u‖ = ‖u - v‖ := by rw [show -v+u=u - v by abel]
      have h6 : ‖u + u‖ = 2 * ‖u‖:=by
       rw [← K7 ℝ u, r4, J1 (by norm_num)]
      have h7 : ‖v - u‖ = ‖u - v‖ := r1 v u;have h8 : ‖v+u‖ = ‖u+v‖ := by rw [aR]
      rw [h3, h4, h5, h6] at h2; rw [h7, h8, h6] at h1
      have qw : 2 * ‖v‖ ^ 2 ≤ ‖v - m‖ ^ 2 + ‖v + m‖ ^ 2:=by
       have htr : 2 * ‖v‖ ≤ ‖v - m‖ + ‖v + m‖:=by
        calc
         2 * ‖v‖ = ‖(v - m) + (v + m)‖ := by
          rw [show (v - m) + (v + m) = (2 : ℝ) • v by rw [K7]; abel, r4,
           J1 (by norm_num)]
         _ ≤ ‖v - m‖ + ‖v + m‖ := norm_add_le _ _
       nlinarith [qO (‖v - m‖ - ‖v + m‖), r2 v]
      nlinarith
     intro u v;have h1:=qv u v;have h2:=qv ((1/2:ℝ) • (u+v)) ((1/2:ℝ) • (u - v))
     have q4 : (1/2:ℝ) • (u + v) + (1/2:ℝ) • (u - v) = u:=by
      calc
       (1/2 : ℝ) • (u + v) + (1/2 : ℝ) • (u - v)
       = ((1/2:ℝ) + (1/2:ℝ)) • u:=by rw [smul_add,smul_sub,K5];abel
       _ = u:=by norm_num
     have q9 : (1/2:ℝ) • (u + v) - (1/2:ℝ) • (u - v) = v:=by
      calc
       (1/2 : ℝ) • (u + v) - (1/2 : ℝ) • (u - v)
       = ((1/2:ℝ) + (1/2:ℝ)) • v:=by rw [smul_add,smul_sub,K5];abel
       _ = v:=by norm_num
     rw [q4, q9, r4, r4, J1 (by norm_num : (0 : ℝ) ≤ 1/2)] at h2; nlinarith only [h1,h2]
   · intro hp;let _ : InnerProductSpace ℝ E:=InnerProductSpace.ofNorm (𝕜 := ℝ) hp;exact PA E
 · intro qy;rw [← n];constructor
   · intro hB;have hsc' : ∀ x y : E, ‖x‖ = ‖y‖ → ‖x+y‖ = ‖x‖ + ‖y‖ → x=y:=by
      intro x y hxy q4
      by_cases hx : ‖x‖ = 0
      · rw [norm_eq_zero.mp hx, norm_eq_zero.mp (hxy.symm.trans hx)]
      have q1 : 0 < ‖x‖ := t3 (r2 x) (nY hx);set r:=‖x‖
      let x' : E:=r⁻¹ • x;let y' : E:=r⁻¹ • y
      have hx' : x' ∈ Metric.closedBall (0 : E) 1:=by
       rw [J7, dist_zero_right, r4, J1 (iN.mpr
        q1.le), iM q1.ne']
      have hy' : y' ∈ Metric.closedBall (0 : E) 1:=by
       rw [J7, dist_zero_right, r4, J1 (iN.mpr
        q1.le), ← hxy, iM q1.ne']
      by_contra qz
      have hne' : x' ≠ y':=fun h => qz (by
       calc
        x=r • x':=by simp [x',K8,q1.ne']
        _ = r • y':=by rw [h]
        _ = y:=by simp [y',K8,q1.ne'])
      have qm:=qy hx' hy' hne' (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
       (by norm_num);set m' : E:=(1/2:ℝ) • x'+(1/2:ℝ) • y'
      have t : ‖m'‖ = 1:=by
       have q5 : m' = ((1/2:ℝ) * r⁻¹) • (x + y):=by
        dsimp only [m', x', y']; rw [← smul_add, ← smul_add, K8]
       rw [q5, r4, J1 (by positivity), q4, ← hxy]; field_simp [q1.ne']; ring
      obtain ⟨ε,hε,qa⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp qm)
      have qn : (1 + ε / 2) • m' ∈ Metric.ball m' ε:=by
       rw [Metric.mem_ball, J8, show (1 + ε / 2) • m' - m' = (ε / 2) • m'
         by rw [K5, K6]; abel, r4, J1 (by linarith), t, mul_one]
       linarith
      have k0:=qa qn;rw [J7, dist_zero_right, r4, J1
       (by linarith), t, mul_one] at k0; linarith
     have g : ∀ (S : Finset (J 2)) (f : J 2 → E) (a b : J 2),
      a ≠ b → S = {a, b} → subsetBarycenter f S = (1/2:ℝ) • (f a + f b) := by
      intro S f a b hab hS
      have d : ∀ q : E, ∑ x : {y : J 2 // y ∈ S}, dist (f x.1) q ^ 2 = dist (f a) q ^ 2 + dist (f
        b) q^2:=fun q => by
       rw [uA, sT S (fun y => dist (f y) q ^ 2), hS, sum_pair hab]
      have hm : IsBarycenter (fun x : {y : J 2 // y ∈ S} => f x.1) ((1/2:ℝ) • (f a + f b)) :=
        fun q => by
       rw [d, d]; exact ((PD hsc' (f a) (f b) _).mpr rfl) q
      have q8 : ∃ p : E, IsBarycenter (fun x : {y : J 2 // y ∈ S} => f x.1) p:=⟨_,hm⟩
      have hb : IsBarycenter (fun x : {y : J 2 // y ∈ S} => f x.1) (subsetBarycenter f S):=by
       unfold subsetBarycenter barycenter; rw [fD q8]; exact cX q8
      exact (PD hsc' (f a) (f b) _).mp fun q => by rw [← d, ← d]; exact hb q
     have qu : ∀ u v : E, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2):=by
      intro u v;let c : J 2:=fun _ => false
      let w : J 2:=fun i => if i=0 then false else true
      let z : J 2:=fun i => if i=0 then true else false;let j : J 2:=fun _ => true
      let f : J 2 → E:=fun x =>
       if x 0 then (if x 1 then -v else v) else (if x 1 then -u else u)
      have s : (univ : Finset (J 2)) = {c, w, z, j}:=by
       ext x; simp only [mV, mem_insert, f9, true_iff]; cases hx0 : x 0 <;> cases hx1 : x 1
       · left; ext i; fin_cases i <;> simp [c, hx0, hx1]
       · right; left; ext i; fin_cases i <;> simp [w, hx0, hx1]
       · right; right; left; ext i; fin_cases i <;> simp [z, hx0, hx1]
       · right; right; right; ext i; fin_cases i <;> simp [j, hx0, hx1]
      have qe : c ≠ w:=fun h => by have:=gF h 1;simp [c,w] at this
      have qj : c ≠ z:=fun h => by have:=gF h 0;simp [c,z] at this
      have qh : c ≠ j:=fun h => by have:=gF h 0;simp [c,j] at this
      have qg : w ≠ z:=fun h => by have:=gF h 0;simp [w,z] at this
      have qf : w ≠ j:=fun h => by have:=gF h 0;simp [w,j] at this
      have qd : z ≠ j:=fun h => by have:=gF h 1;simp [z,j] at this
      have q2 : ∀ q : E, ∑ x : J 2, dist (f x) q ^ 2 = dist u q ^ 2 + dist (-u) q ^ 2 + dist v q
        ^ 2+dist (-v) q^2:=fun q => by
       rw [s, sum_insert (by simp [qe,qj,qh]), sum_insert (by simp [qg,qf]), sum_pair qd]
       simp only [f, c, w, z, j]; norm_num; ring
      have q3 : IsBarycenter f 0:=fun q => by
       rw [q2,q2];have hu:=((PD hsc' u (-u) 0).mpr (by simp)) q
       have hv:=((PD hsc' v (-v) 0).mpr (by simp)) q;linarith
      have qx : cubeVariance f ≤ (1/2:ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2):=by
       have q8 : ∃ p : E, IsBarycenter f p := ⟨0, q3⟩; have hb : IsBarycenter f (barycenter f):=by
        unfold barycenter; rw [fD q8]; exact cX q8
       have q7:=hb 0;rw [q2 0] at q7;simp only [dist_zero_right,norm_neg] at q7
       unfold cubeVariance; linarith
      let A1 : Finset (Fin 2):={1};let q0 : Finset (Fin 2):={0, 1}
      have k : (1 : Fin 2) ≠ 0:=by omega
      have qr : posHalf A1 = {c, z}:=by
       ext x;have hx : x ∈ ({c, w, z, j} : Finset (J 2)):=s ▸ mV x
       simp only [mem_insert, f9] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl
       · simp [posHalf, walshChar, A1, c]
       · exact iff_of_false (by simp [posHalf,walshChar,A1,w,k])
          (by rintro (h | h); exacts [qe h.symm, qg h])
       · simp [posHalf, walshChar, A1, z]
       · exact iff_of_false (by simp [posHalf,walshChar,A1,j])
          (by rintro (h | h); exacts [qh h.symm, qd h.symm])
      have qs : negHalf A1 = {w, j}:=by
       ext x;have hx : x ∈ ({c, w, z, j} : Finset (J 2)):=s ▸ mV x
       simp only [mem_insert, f9] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl
       · exact iff_of_false (by simp [negHalf,walshChar,A1,c])
          (by rintro (h | h); exacts [qe h, qh h])
       · simp [negHalf, walshChar, A1, w]
       · exact iff_of_false (by simp [negHalf,walshChar,A1,z,k])
          (by rintro (h | h); exacts [qg h.symm, qd h])
       · simp [negHalf, walshChar, A1, j]
      have qb : posHalf q0 = {c, j}:=by
       ext x;have hx : x ∈ ({c, w, z, j} : Finset (J 2)):=s ▸ mV x
       simp only [mem_insert, f9] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl
       · simp [posHalf, walshChar, q0, c]
       · exact iff_of_false (by simp [posHalf,walshChar,q0,w,k,k.symm])
          (by rintro (h | h); exacts [qe h.symm, qf h])
       · exact iff_of_false (by simp [posHalf,walshChar,q0,z,k,k.symm])
          (by rintro (h | h); exacts [qj h.symm, qd h])
       · simp [posHalf, walshChar, q0, j, k.symm]
      have qc : negHalf q0 = {w, z}:=by
       ext x;have hx : x ∈ ({c, w, z, j} : Finset (J 2)):=s ▸ mV x
       simp only [mem_insert, f9] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl
       · exact iff_of_false (by simp [negHalf,walshChar,q0,c,k.symm])
          (by rintro (h | h); exacts [qe h, qj h])
       · simp [negHalf, walshChar, q0, w, k, k.symm]
       · simp [negHalf, walshChar, q0, z, k, k.symm]
       · exact iff_of_false (by simp [negHalf,walshChar,q0,j,k.symm])
          (by rintro (h | h); exacts [qf h.symm, qd h.symm])
      have ka : walshCoeffSq f A1 = (1/4:ℝ) * ‖u + v‖ ^ 2:=by
       unfold walshCoeffSq; rw [g _ f c z qj qr, g _ f w j qf qs, J8]
       have qo : (1/2:ℝ) • (f c + f z) - (1/2:ℝ) • (f w + f j) = u + v:=by
        simp only [f, c, w, z, j, k, ↓reduceIte, bF]
        calc
         (1/2 : ℝ) • (u + v) - (1/2 : ℝ) • (-u + -v)
         = ((1/2:ℝ) + (1/2:ℝ)) • (u + v) := by
          rw [K5, smul_add, smul_add, smul_neg, smul_neg]; abel
         _ = u + v:=by norm_num
       rw [qo]
      have qq : walshCoeffSq f q0 = (1/4:ℝ) * ‖u - v‖ ^ 2:=by
       unfold walshCoeffSq; rw [g _ f c j qh qb, g _ f w z qg qc, J8]
       have qo : (1/2:ℝ) • (f c + f j) - (1/2:ℝ) • (f w + f z) = u - v:=by
        simp only [f, c, w, z, j, k, ↓reduceIte, bF]
        calc
         (1/2 : ℝ) • (u + -v) - (1/2 : ℝ) • (-u + v)
         = ((1/2:ℝ) + (1/2:ℝ)) • (u - v) := by
          rw [K5, smul_add, smul_add, smul_neg, smul_neg, smul_sub]; abel
         _ = u - v:=by norm_num
       rw [qo]
      have qk : ({A1, q0} : Finset (Finset (Fin 2))) ⊆
       univ.filter (fun A : Finset (Fin 2) => A.Nonempty) := by
       intro A hA; simp only [mem_insert, f9] at hA; rcases hA with rfl | rfl <;> simp [A1, q0]
      have ql : A1 ≠ q0:=fun h => by
       have : (0 : Fin 2) ∈ A1:=h ▸ by simp [q0]
       simp [A1] at this
      have qt : (1/4:ℝ) * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) ≤ walshEnergy f:=by
       have q6 : ∑ A ∈ ({A1, q0} : Finset (Finset (Fin 2))), walshCoeffSq f A ≤ walshEnergy f :=
         G3 qk fun _ _ _ => by
        unfold walshCoeffSq; positivity
       rw [sum_pair ql, ka, qq] at q6; linarith
      linarith [hB f]
     intro u v;have h1:=qu u v;have h2:=qu (u+v) (u - v)
     have hs : u+v+(u - v)=(2:ℝ) • u:=by rw [K7];abel
     have hd : u+v - (u - v)=(2:ℝ) • v:=by rw [K7];abel
     rw [hs, hd, r4, r4, J1 (by norm_num : (0 : ℝ) ≤ 2)] at h2; nlinarith only [h1,h2]
   · intro hp f;let _ : InnerProductSpace ℝ E:=InnerProductSpace.ofNorm (𝕜 := ℝ) hp
     exact (hilbert_parseval_and_laplacian (by norm_num) E f).1.le

/-! ## Section 4: Sharp Low-Dimension Universality (`n = 1` and `n = 2`) in All CAT(0) Spaces -/

/-- For `n = 1`, the exact Parseval identity `P(f) = V(f)` and Laplacian Parseval identity
`E_Four(f) = (1 / 4) * E_Δ(f)` hold in every complete `CAT(0)` space. -/
theorem cat0_dim_one_identities (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hX : IsCAT0 X) (f : Cube 1 → X) :
    walshEnergy f = cubeVariance f ∧
    halfCubeEnergy f = cubeVariance f ∧
    laplacianWalshEnergy f = (1/4:ℝ) * laplacianEnergy f := by
 let x0 : J 1:=fun _ => false;let x1 : J 1:=fun _ => true
 have w : x0 ≠ x1:=fun h => by have:=gF h 0;simp [x0,x1] at this
 have k : (univ : Finset (J 1))={x0, x1}:=by
  ext x;simp only [mV,mem_insert,f9,true_iff];cases hx : x 0
  · left;ext i;fin_cases i;exact hx
  · right;ext i;fin_cases i;exact hx
 have v : univ.filter (fun A : Finset (Fin 1) => A.Nonempty)={{0}}:=by
  ext A;simp only [mF,mV,tA,f9];constructor
  · rintro ⟨i,hi⟩;ext j;fin_cases i;fin_cases j;simpa using hi
  · rintro rfl;exact ⟨0,by simp⟩
 have c : posHalf ({0} : Finset (Fin 1))={x0}:=by
  ext x;have : x ∈ ({x0, x1} : Finset (J 1)):=k ▸ mV x;simp only [mem_insert,f9] at this
  rcases this with rfl | rfl <;> simp [posHalf,walshChar,x0,x1,w.symm]
 have d : negHalf ({0} : Finset (Fin 1))={x1}:=by
  ext x;have : x ∈ ({x0, x1} : Finset (J 1)):=k ▸ mV x;simp only [mem_insert,f9] at this
  rcases this with rfl | rfl <;> simp [negHalf,walshChar,x0,x1,w]
 have u : ∀ z : J 1, subsetBarycenter f {z}=f z:=fun z => by
  have q1 : Nonempty {y : J 1 // y ∈ ({z} : Finset (J 1))}:=⟨⟨z,by simp⟩⟩
  unfold subsetBarycenter;refine @P4 X _ _ _ _ _ q1 hX _ (f z) fun q => ?_
  refine sL fun y _ => ?_;have hy : y.1=z:=f9.mp y.2
  rw [hy,dS,zero_pow (by norm_num)];exact qO _
 have g : subsetBarycenter f (posHalf {0})=f x0:=c ▸ u x0
 have m : subsetBarycenter f (negHalf {0}) = f x1:=d ▸ u x1;let e : Bool ≃ J 1 :=
  { toFun:=fun b => if b then x1 else x0
    invFun:=fun x => x 0
    left_inv:=fun b => by cases b <;> rfl
    right_inv:=fun x => by ext i;fin_cases i;cases hx : x 0 <;> simp [x0,x1,hx] }
 have t : barycenter f=barycenter (f ∘ e):=(P7 hX e f).symm
 have q0 : cubeVariance f=(1/4:ℝ)*dist (f x0) (f x1)^2:=by
  unfold cubeVariance;rw [k,sum_pair w,t];have p : dist (f x0) (barycenter (f ∘ e))^2+dist
    (f x1) (barycenter (f ∘ e))^2=(1/2:ℝ)*dist (f x0) (f x1)^2:=Pc hX (f ∘ e)
  norm_num [p];linarith
 have hwe : walshEnergy f=(1/4:ℝ)*dist (f x0) (f x1)^2:=by
  unfold walshEnergy walshCoeffSq;rw [v,k4,g,m]
 have q3 : halfCubeEnergy f=(1/4:ℝ)*dist (f x0) (f x1)^2:=by
  unfold halfCubeEnergy;rw [v,k4,g,m,t];have p : dist (f x0) (barycenter (f ∘ e)) ^
    2+dist (f x1) (barycenter (f ∘ e))^2=(1/2:ℝ)*dist (f x0) (f x1)^2:=Pc hX (f ∘ e)
  linarith
 have q2 : laplacianWalshEnergy f=(1/4:ℝ)*dist (f x0) (f x1)^2:=by
  unfold laplacianWalshEnergy walshCoeffSq;rw [v,k4,g,m];simp
 have hle : laplacianEnergy f=dist (f x0) (f x1)^2:=by
  unfold laplacianEnergy
  have s : ∀ x : J 1, barycenter (fun j : Fin 1 => f (flipCoord x j))=f (flipCoord x 0):=fun
    x => P4 hX fun q => by
   simp
  have q5 : flipCoord x0 0=x1:=by ext i;fin_cases i;rfl
  have q4 : flipCoord x1 0=x0:=by ext i;fin_cases i;rfl
  rw [k,sum_pair w,s x0,s x1,q5,q4,dC (f x1) (f x0)];norm_num;ring
 exact ⟨by linarith,by linarith,by linarith⟩

/-- Universal sharp `n = 2` Bessel and Laplacian Bessel inequalities in every complete `CAT(0)`
space: `P(f) ≤ halfCubeEnergy(f) ≤ V(f)` and `E_Four(f) ≤ (1 / 4) * E_Δ(f)`. -/
theorem cat0_dim_two_sharp_bessel (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hX : IsCAT0 X) (f : Cube 2 → X) :
    walshEnergy f ≤ halfCubeEnergy f ∧
    halfCubeEnergy f ≤ cubeVariance f ∧
    laplacianWalshEnergy f ≤ (1/4:ℝ) * laplacianEnergy f := by
 let p : J 2:=fun _ => false;let d : J 2:=fun i => if i=0 then false else true
 let w : J 2:=fun i => if i=0 then true else false;let m : J 2:=fun _ => true
 have qd : p ≠ d:=fun h => by have:=gF h 1;simp [p,d] at this
 have qc : p ≠ w:=fun h => by have:=gF h 0;simp [p,w] at this
 have qb : p ≠ m:=fun h => by have:=gF h 0;simp [p,m] at this
 have qa : d ≠ w:=fun h => by have:=gF h 0;simp [d,w] at this
 have q9 : d ≠ m:=fun h => by have:=gF h 0;simp [d,m] at this
 have q8 : w ≠ m:=fun h => by have:=gF h 1;simp [w,m] at this
 have q6 : (univ : Finset (J 2))={p, d, w, m}:=by
  ext x;simp only [mV,mem_insert,f9,true_iff];cases hx0 : x 0 <;> cases hx1 : x 1
  · left;ext i;fin_cases i <;> simp [p,hx0,hx1]
  · right;left;ext i;fin_cases i <;> simp [d,hx0,hx1]
  · right;right;left;ext i;fin_cases i <;> simp [w,hx0,hx1]
  · right;right;right;ext i;fin_cases i <;> simp [m,hx0,hx1]
 let A0 : Finset (Fin 2):={0};let A1 : Finset (Fin 2):={1};let t : Finset (Fin 2):={0, 1}
 have q : (1 : Fin 2) ≠ 0:=by omega
 have qo : A0 ≠ A1:=fun h => by
  have hm : (0 : Fin 2) ∈ A1:=h ▸ Finset.mem_singleton_self 0;exact q.symm (f9.mp hm)
 have qn : A0 ≠ t:=fun h => by
  have hm : (1 : Fin 2) ∈ A0:=h.symm ▸ by simp [t]
  exact q (f9.mp hm)
 have qm : A1 ≠ t:=fun h => by
  have hm : (0 : Fin 2) ∈ A1:=h.symm ▸ by simp [t]
  exact q.symm (f9.mp hm)
 have q7 : univ.filter (fun A : Finset (Fin 2) => A.Nonempty)={A0, A1, t}:=by
  ext A;simp only [mF,mV,tA,mem_insert,f9]
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · have : A=t:=by ext i;fin_cases i <;> simp [t,h0,h1]
    subst this; simp [t]
  · have : A=A0:=by ext i;fin_cases i <;> simp [A0,h0,h1]
    subst this; simp [A0]
  · have : A=A1:=by ext i;fin_cases i <;> simp [A1,h0,h1]
    subst this; simp [A1]
  · have : A = ∅ := by ext i;fin_cases i <;> simp [h0,h1]
    subst this; simp only [Finset.not_nonempty_empty, false_iff, not_or]
    exact ⟨fun h => G5 (0 : Fin 2) (h.symm ▸ by simp [A0]),
     fun h => G5 (1 : Fin 2) (h.symm ▸ by simp [A1]),
     fun h => G5 (0 : Fin 2) (h.symm ▸ by simp [t])⟩
 have qj : ∀ x : J 2, x=p ∨ x=d ∨ x=w ∨ x=m:=fun x => by
  have hx : x ∈ ({p, d, w, m} : Finset (J 2)):=q6 ▸ mV x;simpa only [mem_insert,f9] using hx
 have k : ∀ (S : Finset (J 2)) (a b : J 2), (p ∈ S ↔ p=a ∨ p=b) → (d ∈ S ↔ d=a ∨ d=b)
   →
  (w ∈ S ↔ w=a ∨ w=b) → (m ∈ S ↔ m=a ∨ m=b) → S={a, b}:=by
  intro S a b k0 k1 k2 k3;ext x;simp only [mem_insert,f9]
  rcases qj x with rfl | rfl | rfl | rfl <;> assumption
 have z : ∀ {P : Prop} {x a b : J 2}, ¬P → x ≠ a → x ≠ b → (P ↔ x=a ∨ x=b):=fun hP ha hb =>
   iff_of_false hP (by rintro (h | h);exacts [ha h,hb h])
 have kb : posHalf A0={p, d}:=k _ _ _ (by simp [posHalf,walshChar,A0,p])
   (by simp [posHalf,walshChar,A0,d]) (z (by simp [posHalf,walshChar,A0,w]) qc.symm qa.symm)
   (z (by simp [posHalf,walshChar,A0,m]) qb.symm q9.symm);have kd : negHalf A0={w, m}:=k _ _
   _ (z (by simp [negHalf,walshChar,A0,p]) qc qb) (z (by simp [negHalf,walshChar,A0,d]) qa q9)
   (by simp [negHalf,walshChar,A0,w]) (by simp [negHalf,walshChar,A0,m])
 have ka : posHalf A1={p, w}:=k _ _ _ (by simp [posHalf,walshChar,A1,p]) (z
   (by simp [posHalf,walshChar,A1,d,q]) qd.symm qa) (by simp [posHalf,walshChar,A1,w]) (z
   (by simp [posHalf,walshChar,A1,m]) qb.symm q8.symm);have kc : negHalf A1={d, m}:=k _ _ _
   (z (by simp [negHalf,walshChar,A1,p]) qd qb) (by simp [negHalf,walshChar,A1,d]) (z
   (by simp [negHalf,walshChar,A1,w,q]) qa.symm q8) (by simp [negHalf,walshChar,A1,m])
 have qg : posHalf t={p, m}:=k _ _ _ (by simp [posHalf,walshChar,t,p]) (z
   (by simp [posHalf,walshChar,t,d,q,q.symm]) qd.symm q9) (z
   (by simp [posHalf,walshChar,t,w,q,q.symm]) qc.symm q8)
   (by simp [posHalf,walshChar,t,m,q.symm])
 have qh : negHalf t={d, w}:=k _ _ _ (z (by simp [negHalf,walshChar,t,p]) qd qc)
  (by simp [negHalf,walshChar,t,d,q,q.symm]) (by simp [negHalf,walshChar,t,w,q,q.symm]) (z
  (by simp [negHalf,walshChar,t,m,q.symm]) q9.symm q8.symm)
 have h1 : walshEnergy f ≤ halfCubeEnergy f:=by
  unfold walshEnergy halfCubeEnergy walshCoeffSq;rw [mS];refine sL fun A _ => ?_
  set a:=dist (subsetBarycenter f (posHalf A)) (barycenter f)
  set c:=dist (subsetBarycenter f (negHalf A)) (barycenter f)
  have htr : dist (subsetBarycenter f (posHalf A)) (subsetBarycenter f (negHalf A)) ≤ a+c:=by
   simpa [dC (barycenter f)] using dT (subsetBarycenter f (posHalf A)) (barycenter
    f) (subsetBarycenter f (negHalf A))
  nlinarith only [htr,qO (a - c),dO (x:=subsetBarycenter f (posHalf A)) (y :=
   subsetBarycenter f (negHalf A))]
 have s : ∀ (S : Finset (J 2)) (u v : J 2), u ≠ v → S={u, v} → dist (subsetBarycenter f S)
   (barycenter f)^2 ≤ (1/2:ℝ)*dist (f u) (barycenter f)^2+(1/2:ℝ)*dist (f v)
   (barycenter f)^2 - (1/4:ℝ) * dist (f u) (f v) ^ 2 := by
  intro S u v huv hS;rw [Pd hX f huv hS];let g : Bool → X:=fun b => if b then f v else f u
  have kf:=P5 hX g (barycenter f);have ke:=Pc hX g;simp only [Fintype.card_bool,
    nC, fB, g, bF, ↓reduceIte] at kf ke
  rw [dC (barycenter g) (barycenter f)];linarith
 have q2 : ∀ h : J 2 → ℝ, ∑ x : J 2, h x=h p+h d+h w+h m:=fun h => by
  rw [q6, sum_insert (by simp [qd,qc,qb]), sum_insert (by simp [qa,q9]), sum_pair q8];ring
 have h2 : halfCubeEnergy f ≤ cubeVariance f:=by
  unfold halfCubeEnergy cubeVariance;rw [q7, sum_insert (by simp [qo,qn]), sum_pair qm, q2]
  have m1:=s _ _ _ qd kb;have m2:=s _ _ _ q8 kd;have m3:=s _ _ _ qc ka
  have m4:=s _ _ _ q9 kc;have m5:=s _ _ _ qb qg;have m6:=s _ _ _ qa qh
  have s1:=P5 hX f (f p);have s2:=P5 hX f (f d);have s3:=P5 hX f (f w)
  have s4:=P5 hX f (f m);simp only [Pe,nW,nC,q2,dS] at s1 s2 s3 s4
  simp only [dC (f d) (f p), dC (f w) (f p), dC (f m) (f p), dC (f w) (f
   d), dC (f m) (f d), dC (f m) (f w)] at s1 s2 s3 s4;linarith
 have h3 : laplacianWalshEnergy f ≤ (1/4:ℝ)*laplacianEnergy f:=by
  let q5 : Bool → X:=fun b => if b then f m else f p
  let q4 : Bool → X:=fun b => if b then f w else f d
  let qs : Bool → X:=fun b => if b then f d else f p
  let qp : Bool → X:=fun b => if b then f m else f w
  let qr : Bool → X:=fun b => if b then f w else f p
  let qq : Bool → X:=fun b => if b then f m else f d;have kh:=Pb hX qs qp
  have kg:=Pb hX qr qq;simp only [qs,qp,qr,qq,bF,↓reduceIte,dC (f w) (f d)] at kh kg
  have qx : dist (barycenter qs) (barycenter qp)^2+dist (barycenter qr) (barycenter qq)^2 ≤
   (1/2:ℝ)*dist (f p) (f m)^2+(1/2:ℝ)*dist (f d) (f w)^2:=by
   linarith
  have q1:=P5 hX q5 (barycenter q4);have q3:=P5 hX q4 (barycenter q5);have qf:=Pc hX q5
  have qe:=Pc hX q4;simp only [Fintype.card_bool, nC, fB, q5, q4, bF, ↓reduceIte] at q1 q3 qf qe
  rw [dC (barycenter q4) (barycenter q5)] at q1
  have q0 : ∀ (x u v : J 2), flipCoord x 0=u → flipCoord x 1=v → barycenter (fun j : Fin 2 =>
    f (flipCoord x j)) =
    barycenter (fun b : Bool => if b then f v else f u) := by
   intro x u v hu hv;let e : Bool ≃ Fin 2 :=
    { toFun:=fun b => if b then 1 else 0
      invFun:=fun j => if j=0 then false else true
      left_inv:=fun b => by cases b <;> rfl
      right_inv:=fun j => by fin_cases j <;> rfl }
   have qk : ((fun j : Fin 2 => f (flipCoord x j)) ∘ e) =
    (fun b : Bool => if b then f v else f u) := by
    ext b; cases b <;> simp [e, hu, hv]
   rw [← P7 hX e (fun j : Fin 2 => f (flipCoord x j)),qk]
  let sw : Bool ≃ Bool :=
   { toFun:=fun b => !b, invFun:=fun b => !b, left_inv:=Bool.not_not, right_inv:=Bool.not_not }
  have qw : barycenter (fun j : Fin 2 => f (flipCoord p j))=barycenter q4:=by
   refine (q0 p w d (by ext i;fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl)).trans ?_
   rw [← P7 hX sw q4];congr 1;ext b;cases b <;> rfl
  have qt : barycenter (fun j : Fin 2 => f (flipCoord m j))=barycenter q4:=q0 m d w
   (by ext i;fin_cases i <;> rfl) (by ext i;fin_cases i <;> rfl)
  have qv : barycenter (fun j : Fin 2 => f (flipCoord d j))=barycenter q5:=by
   refine (q0 d m p (by ext i;fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl)).trans ?_
   rw [← P7 hX sw q5];congr 1;ext b;cases b <;> rfl
  have qu : barycenter (fun j : Fin 2 => f (flipCoord w j))=barycenter q5:=q0 w p m
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  unfold laplacianWalshEnergy laplacianEnergy walshCoeffSq
  rw [q7, sum_insert (by simp [qo,qn]), sum_pair qm, q2, qw, qv, qu, qt, Pd hX f qd kb, Pd hX f q8
    kd, Pd hX f qc ka, Pd hX f q9 kc, Pd hX f qb qg, Pd hX f qa qh];have qz : A0.card=1:=rfl
  have qy : A1.card=1:=rfl;have ql : t.card=2:=by simp [t]
  rw [qz,qy,ql];dsimp only [qs,qp,qr,qq,q5,q4] at qx q1 q3 ⊢;norm_num at q1 q3 ⊢;linarith
 exact ⟨h1,h2,h3⟩

/-! ## Section 5: Leave-One-Out Frechet Variance and Universal Random-Half-Set Bessel Bound -/

/-- Sharp leave-one-out Frechet variance monotonicity in every complete `CAT(0)` space: removing a
uniformly random element from an `M`-point family (`M ≥ 2`) preserves at least a fraction `M (M - 2)
/ (M - 1)²` of the Frechet variance (attained with equality in `ℝ`). -/
theorem leaveOneOut_variance_ge {M : ℕ} (hM : 2 ≤ M) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (g : Fin M → X) :
    ((M : ℝ) * ((M : ℝ) - 2)/((M : ℝ) - 1) ^ 2) * familyVariance g ≤ (M : ℝ)⁻¹ * ∑ k : Fin M,
        familyVariance (fun i : {j : Fin M // j ≠ k} => g i.1) := by
 have v : (0:ℝ) < M:=nZ.mpr (by omega)
 have q : (0:ℝ) < (M : ℝ) - 1:=by have : (2:ℝ) ≤ M:=n2.mpr hM;linarith
 have n : Nonempty (Fin M):=⟨⟨0,by omega⟩⟩;set b:=barycenter g
 have m : ∀ k : Fin M, (M : ℝ)*familyVariance g ≤ ((M : ℝ) - 1)*familyVariance (fun i : {j : Fin
   M // j ≠ k} => g i.1) + ((M : ℝ)/((M : ℝ) - 1)) * dist (g k) b ^ 2 := by
  intro k;have u : Nonempty {j : Fin M // j ≠ k}:=by
   by_cases hk : k=⟨0,by omega⟩
   · refine ⟨⟨⟨1,by omega⟩, ?_⟩⟩;rw [hk];intro h;have hv : (1:ℕ)=0:=gA Fin.val h;omega
   · exact ⟨⟨⟨0,by omega⟩, nY hk⟩⟩
  set bk:=barycenter (fun i : {j : Fin M // j ≠ k} => g i.1)
  have q1:=@P5 X (Fin M) _ _ _ _ n hX g bk;rw [fN] at q1
  have d : ∑ i : Fin M, dist (g i) bk^2 =
   dist (g k) bk^2+∑ i : {j : Fin M // j ≠ k}, dist (g i.1) bk^2:=by
   rw [← aE _ _ (mV k)];congr 1
   have q2 : univ.erase k=univ.filter (fun j : Fin M => j ≠ k):=by ext j;simp
   rw [q2, ← Finset.sum_subtype (univ.filter (fun j : Fin M => j ≠ k)) (fun j => by simp) (fun j =>
    dist (g j) bk ^ 2)]
  have z : (Fintype.card {j : Fin M // j ≠ k} : ℝ)=(M : ℝ) - 1:=by
   have hc : Fintype.card {j : Fin M // j ≠ k}=M - 1:=by
    rw [Fintype.card_subtype_compl, fN, Fintype.card_unique]
   rw [hc,nB (by omega),n1]
  have hvk : ((M : ℝ) - 1)*familyVariance (fun i : {j : Fin M // j ≠ k} => g i.1) =
   ∑ i : {j : Fin M // j ≠ k}, dist (g i.1) bk^2:=by
   unfold familyVariance;rw [z,← mA,M1 q.ne',oM]
  have hv : (M : ℝ)*familyVariance g=∑ i : Fin M, dist (g i) b^2:=by
   unfold familyVariance;rw [fN,← mA,M1 v.ne',oM]
  have q0 : dist (g k) bk ≤ dist (g k) b+dist b bk:=dT _ _ _
  have hcs : dist (g k) bk^2 - (M : ℝ)*dist bk b^2 ≤ ((M : ℝ)/((M : ℝ) - 1))*dist (g k) b^2:=by
   rw [dC bk b];set a:=dist (g k) b;set c:=dist b bk
   have hsq : dist (g k) bk^2 ≤ (a+c)^2:=pW dO q0 2
   have q3 : (a+c)^2 - (M : ℝ)*c^2 - ((M : ℝ)/((M : ℝ) - 1))*a^2 =
    -(((M : ℝ) - 1) * (c - a/((M : ℝ) - 1)) ^ 2) := by
    field_simp [q.ne']; ring
   have hnn : 0 ≤ ((M : ℝ) - 1)*(c - a/((M : ℝ) - 1))^2:=by positivity
   linarith
  linarith
 have w:=sL (s:=(univ : Finset (Fin M))) fun k _ => m k
 simp only [sK,cV,fN,nM,sA,← mS] at w
 have t : ∑ k : Fin M, dist (g k) b^2=(M : ℝ)*familyVariance g:=by
  unfold familyVariance;rw [fN,← mA,M1 v.ne',oM]
 rw [t] at w
 have y : (M : ℝ)*((M : ℝ) - 2)/((M : ℝ) - 1)*familyVariance g ≤ ((M : ℝ) - 1)*((M : ℝ)⁻¹ *
   ∑ k : Fin M,
   familyVariance (fun i : {j : Fin M // j ≠ k} => g i.1)):=by
  field_simp [v.ne',q.ne'] at w ⊢;linarith
 have p:=mL y (iN.mpr q.le);refine (t5 ?_).trans (p.trans (t5 ?_))
 · field_simp [q.ne']
 · field_simp [q.ne']
private theorem PE {α X : Type*} [Fintype α]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (g : α → X) :
    ∀ K : ℕ, 1 ≤ K → K ≤ Fintype.card α →
      let F:=univ.filter (fun S : Finset α => S.card=K)
      ((Fintype.card α : ℝ) * ((K : ℝ) - 1)/((K : ℝ) * ((Fintype.card α : ℝ) - 1))) *
          familyVariance g ≤
        (F.card : ℝ)⁻¹ * ∑ S ∈ F, familyVariance (fun x : {y : α // y ∈ S} => g x.1) := by
 set N:=Fintype.card α;intro K hK1 hKN;obtain ⟨d,hd⟩ : ∃ d : ℕ, K=N - d:=⟨N - K,by omega⟩
 subst hd;induction d with
 | zero =>
  simp only [Nat.sub_zero];set F:=univ.filter (fun S : Finset α => S.card=N)
  have hF : F={univ}:=by ext S;simp [F,Finset.card_eq_iff_eq_univ,N]
  rw [hF,card_singleton,n1,inv_one,oM,k4];have hN1 : 1 ≤ N:=hK1
  have qr : familyVariance (fun x : {y : α // y ∈ (univ : Finset α)} => g x.1) =
   familyVariance g:=by
   let e : {y : α // y ∈ (univ : Finset α)} ≃ α := Equiv.subtypeUnivEquiv mV
   have qb : Nonempty α := Fintype.card_pos_iff.mp (by omega);unfold familyVariance
   have qz : barycenter (g ∘ e)=barycenter g:=@P7 X α _ _ _ _ _ _ qb hX e g
   change (Fintype.card _ : ℝ)⁻¹ * ∑ i, dist (g (e i)) (barycenter (g ∘ e))^2=_
   rw [qz, Fintype.card_congr e, fE e _ (fun a => dist (g a) (barycenter g)^2) (fun
    _ => rfl)]
  rw [qr]
  by_cases hN2 : N=1
  · have qu : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have qt : familyVariance g = 0:=by
     have qb : Nonempty α := Fintype.card_pos_iff.mp (by omega);obtain ⟨a0⟩:=qb
     have hc : g=fun _ => g a0:=funext fun a => gA g (Subsingleton.elim a a0)
     rw [hc]; unfold familyVariance; rw [@P6 X α _ _ _ _ ⟨a0⟩ hX (g a0)]; simp
    rw [qt, mZ]
  · have qk : (N : ℝ)*((N : ℝ) - 1) ≠ 0:=by
     have h1 : (2:ℝ) ≤ N:=n2.mpr (by omega);exact mul_ne_zero (by linarith) (by linarith)
    rw [div_self qk, oM]
 | succ d ih =>
  let _ : DecidableEq α := Classical.decEq α
  intro F;set M:=N - d;have qp : 2 ≤ M:=by omega
  have q2 : M ≤ N:=Nat.sub_le N d;have qw:=ih (by omega) q2
  set FM:=univ.filter (fun T : Finset α => T.card=M)
  have q0 : ∀ T ∈ FM, ((M : ℝ)*((M : ℝ) - 2)/((M : ℝ) - 1)^2)*familyVariance (fun x : {y : α
    // y ∈ T} => g x.1) ≤ (M : ℝ)⁻¹ * ∑ a ∈ T,
     familyVariance (fun x : {y : α // y ∈ T.erase a} => g x.1) := by
   intro T hT;have qe : T.card = M:=(mF.mp hT).2;let eT : Fin M ≃ {y : α // y ∈ T} :=
    (Fintype.equivFinOfCardEq (by rw [fY,qe])).symm
   have qc:=leaveOneOut_variance_ge qp X hX (fun i : Fin M => g (eT i).1)
   have qs : familyVariance (fun i : Fin M => g (eT i).1) =
    familyVariance (fun x : {y : α // y ∈ T} => g x.1) := by
    have qf : Nonempty {y : α // y ∈ T}:=⟨eT ⟨0,by omega⟩⟩;unfold familyVariance
    have hb:=@P7 X {y : α // y ∈ T} (Fin M) _ _ _ _ _ qf hX eT (fun x => g x.1)
    change (Fintype.card (Fin M) : ℝ)⁻¹ * ∑ i : Fin M, dist (g (eT i).1) (barycenter ((fun x : {y :
     α // y ∈ T} => g x.1) ∘ eT)) ^ 2 = _; rw [hb, Fintype.card_congr eT, fE eT _
     (fun x => dist (g x.1) _ ^ 2) (fun _ => rfl)]
   have q9 : ∑ k : Fin M, familyVariance (fun i : {j : Fin M // j ≠ k} => g (eT i.1).1) =
    ∑ a ∈ T, familyVariance (fun x : {y : α // y ∈ T.erase a} => g x.1) := by
    rw [← sT T (fun a => familyVariance (fun x : {y : α // y ∈ T.erase a} => g x.1)), ←
     uA]; refine fE eT _ _ fun k => ?_
    let ek : {j : Fin M // j ≠ k} ≃ {y : α // y ∈ T.erase (eT k).1} :=
     { toFun:=fun ⟨j,hj⟩ => ⟨(eT j).1, mE.mpr ⟨fun h => hj (eT.injective (xS h)), (eT j).2⟩⟩
       invFun:=fun ⟨y,hy⟩ => ⟨eT.symm ⟨y,Finset.mem_of_mem_erase hy⟩, fun h => (mE.mp
         hy).1 (by
         have:=gA (fun z => (eT z).1) h;simpa using this)⟩
       left_inv:=fun ⟨j,_⟩ => by simp
       right_inv:=fun ⟨y,_⟩ => by simp }
    have qg : Nonempty {y : α // y ∈ T.erase (eT k).1}:=by
     have hc : (T.erase (eT k).1).card=M - 1:=by rw [cO (eT k).2,qe]
     exact (cP.mp (by omega)).to_subtype
    unfold familyVariance;have hb:=@P7 X {y : α // y ∈ T.erase (eT k).1} {j : Fin M // j ≠ k} _ _
     _ _ _ qg hX ek (fun x => g x.1); change (Fintype.card _ : ℝ)⁻¹ * ∑ i, dist (g (ek i).1)
     (barycenter ((fun x : {y : α // y ∈ T.erase (eT k).1} => g x.1) ∘ ek)) ^ 2 = _; rw [hb,
     Fintype.card_congr ek, fE ek _ (fun x => dist (g x.1) _ ^ 2) (fun _ => rfl)]
   rw [qs,q9] at qc;exact qc
  have q1 : ∑ T ∈ FM, ∑ a ∈ T, familyVariance (fun x : {y : α // y ∈ T.erase a} => g x.1)=((N - (M
    - 1) : ℕ) : ℝ) *
    ∑ S ∈ F, familyVariance (fun x : {y : α // y ∈ S} => g x.1) := by
   have h1 : ∀ T ∈ FM, ∑ a ∈ T, familyVariance (fun x : {y : α // y ∈ T.erase a} => g x.1) =
    ∑ S ∈ F, if S ⊆ T then familyVariance (fun x : {y : α // y ∈ S} => g x.1) else 0 := by
    intro T hT;have qe : T.card=M:=(mF.mp hT).2;rw [← sF]
    refine sum_bij (fun a _ => T.erase a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha; simp only [mF, F, mV, tA]
      exact ⟨by rw [cO ha, qe]; omega, Finset.erase_subset a T⟩
    · intro n c q8 qq heq;by_contra qb;have : n ∈ T.erase q8:=mE.mpr ⟨qb,c⟩
      rw [← heq] at this; exact (mE.mp this).1 rfl
    · intro S hS; simp only [mF, F, mV, tA] at hS
      have v : (T \ S).card=1:=by rw [card_sdiff_of_subset hS.2,qe,hS.1];omega
      obtain ⟨a,ha⟩:=Finset.card_eq_one.mp v
      have k0 : a ∈ T:=(mD.mp (ha ▸ Finset.mem_singleton_self a)).1;refine ⟨a,k0,?_⟩
      ext y; constructor
      · intro hy; rcases mE.mp hy with ⟨hya, hyT⟩
        by_contra p;have : y ∈ ({a} : Finset α):=ha ▸ mD.mpr ⟨hyT,p⟩;exact hya (f9.mp this)
      · intro p; refine mE.mpr ⟨?_, hS.2 p⟩; intro hya; rw [hya] at p
        exact (mD.mp (ha ▸ Finset.mem_singleton_self a)).2 p
   rw [sC rfl h1,sV,mS];refine sC rfl fun S hS => ?_
   have qo : S.card=M - 1:=by have:=(mF.mp hS).2;omega
   simp only [← sF,sK,nM];congr 1
   have ql : ((univ : Finset α) \ S).card = (FM.filter (fun T => S ⊆ T)).card:=by
    refine card_bij (s:=(univ : Finset α) \ S) (t:=FM.filter (fun T => S ⊆ T)) (fun a _ =>
     insert a S) ?_ ?_ ?_
    · intro a ha;have ka : a ∉ S:=(mD.mp ha).2;simp only [mF,FM,mV,tA]
      exact ⟨by rw [card_insert_of_notMem ka, qo]; omega, Finset.subset_insert a S⟩
    · intro n c q8 _ heq;have kb : n ∉ S:=(mD.mp c).2
      have : n ∈ insert q8 S:=heq ▸ Finset.mem_insert_self n S
      rcases mem_insert.mp this with rfl | qj
      · rfl
      · exact absurd qj kb
    · intro T hT; simp only [mF, FM, mV, tA] at hT
      have qy : (T \ S).card=1:=by rw [card_sdiff_of_subset hT.2,hT.1,qo];omega
      obtain ⟨a,ha⟩:=Finset.card_eq_one.mp qy
      have q3 : a ∈ T \ S:=ha ▸ Finset.mem_singleton_self a
      refine ⟨a, mD.mpr ⟨mV a, (mD.mp q3).2⟩, ?_⟩; ext y; constructor
      · intro hy; rcases mem_insert.mp hy with rfl | p
        · exact (mD.mp q3).1
        · exact hT.2 p
      · intro hyT
        by_cases p : y ∈ S
        · exact Finset.mem_insert_of_mem p
        · have : y=a:=f9.mp (ha ▸ mD.mpr ⟨hyT,p⟩);exact this ▸ Finset.mem_insert_self a S
   congr 1;rw [← ql,card_sdiff_of_subset (subset_univ S),cV,qo]
  have b : (FM.card : ℝ)*(M : ℝ)=((N - (M - 1) : ℕ) : ℝ)*(F.card : ℝ):=by
   have q4 : FM.card=N.choose M:=by simp [FM,N]
   have qm : F.card=N.choose (M - 1):=by
    have : N - (d+1)=M - 1:=by omega
    simp [F, this, N]
   have qh : N.choose M*M=(N - (M - 1))*N.choose (M - 1):=by
    have h3:=Nat.choose_succ_right_eq N (M - 1);have hb : M - 1+1=M:=by omega
    rw [hb] at h3; linarith
   exact_mod_cast (by rw [q4,qm,qh] : FM.card*M=(N - (M - 1))*F.card)
  have w : (0:ℝ) < FM.card:=by
   have q4 : FM.card=N.choose M:=by simp [FM,N]
   rw [q4];exact nZ.mpr (Nat.choose_pos q2)
  have q7 : (0:ℝ) < F.card:=by
   have : N - (d+1)=M - 1:=by omega
   have qm : F.card=N.choose (M - 1):=by simp [F,this,N]
   rw [qm];exact nZ.mpr (Nat.choose_pos (by omega))
  have m : (0:ℝ) < M:=nZ.mpr (by omega);have q:=sL q0;rw [← mS,← mS,q1] at q
  have qn : ((M : ℝ)*((M : ℝ) - 2)/((M : ℝ) - 1)^2)*((FM.card : ℝ)⁻¹ * ∑ T ∈ FM,
    familyVariance (fun x : {y : α // y ∈ T} => g x.1)) ≤
   (F.card : ℝ)⁻¹ * ∑ S ∈ F, familyVariance (fun x : {y : α // y ∈ S} => g x.1):=by
   have h1:=mL q (iN.mpr w.le);refine (t5 (by ring)).trans (h1.trans (t5 ?_))
   have qv : (0:ℝ) < ((N - (M - 1) : ℕ) : ℝ):=nZ.mpr (by omega)
   field_simp [w.ne',q7.ne',m.ne']
   have qx : (F.card : ℝ)*((N - (M - 1) : ℕ) : ℝ)=(FM.card : ℝ)*(M : ℝ):=by linarith [b]
   linear_combination (∑ x ∈ F, familyVariance (fun x_1 : {y : α // y ∈ x} => g x_1.1))*qx
  have u : 0 ≤ (M : ℝ)*((M : ℝ) - 2)/((M : ℝ) - 1)^2:=by
   have : (2:ℝ) ≤ M:=n2.mpr qp;exact div_nonneg (mO (by linarith) (by linarith)) (qO _)
  have qd:=(mL qw u).trans qn;refine (t5 ?_).trans qd
  have qa : ((N - (d+1) : ℕ) : ℝ)=(M : ℝ) - 1:=by
   have : N - (d+1)=M - 1:=by omega
   rw [this,nB (by omega),n1]
  rw [qa];have q6 : (M : ℝ) - 1 ≠ 0:=by have : (2:ℝ) ≤ M:=n2.mpr qp;linarith
  have q5 : (N : ℝ) - 1 ≠ 0:=by have : (2:ℝ) ≤ N:=n2.mpr (by omega);linarith
  field_simp [m.ne',q6,q5];ring

/-- Universal sharp constant-`1` random balanced-half-set Bessel inequality in every complete
`CAT(0)` space: for all `n ≥ 1` and all `f : Cube n → X`, replacing the `2^n - 1` Walsh parity
half-cubes by all balanced half-sets `|S| = 2^{n-1}` yields `randomHalfSetEnergy f ≤
randomHalfSetCenterEnergy f ≤ cubeVariance f`. -/
theorem cat0_random_halfSet_bessel {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f : Cube n → X) :
    randomHalfSetEnergy f ≤ randomHalfSetCenterEnergy f ∧
    randomHalfSetCenterEnergy f ≤ cubeVariance f := by
 set F:=balancedHalfSets n;set K:=2^(n - 1);have qc : 2^n=2*K:=by
  dsimp only [K];conv_lhs => rw [← nS hn,pT]
 have b : (2:ℝ)^n=2*(K : ℝ):=by exact_mod_cast qc
 have m : 0 < K:=by positivity
 have q : (0:ℝ) < K:=nZ.mpr m;have z : (0:ℝ) < F.card:=by
  have hc : F.card=(2^n).choose K:=by simp [F,balancedHalfSets,K]
  rw [hc];exact nZ.mpr (Nat.choose_pos (by omega))
 have d : (0:ℝ) ≤ (2:ℝ)^n - 1:=by
  have : (1:ℝ) ≤ (2:ℝ)^n:=one_le_pow₀ (by norm_num);linarith
 have j : ∑ S ∈ F, dist (subsetBarycenter f Sᶜ) (barycenter f)^2 =
  ∑ S ∈ F, dist (subsetBarycenter f S) (barycenter f)^2:=by
  refine sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS;have t : S.card=K:=(mF.mp hS).2
    simp only [F, balancedHalfSets, mF, mV, tA, card_compl, Pe]; change 2 ^ n - S.card = K; omega
  · intro qe _ qd _ h;exact compl_injective h
  · intro S hS;have t : S.card=K:=(mF.mp hS).2;refine ⟨Sᶜ,?_,compl_compl S⟩
    simp only [F, balancedHalfSets, mF, mV, tA, card_compl, Pe]; change 2 ^ n - S.card = K; omega
 have h1 : randomHalfSetEnergy f ≤ randomHalfSetCenterEnergy f:=by
  have q3 : (1/4:ℝ) * ∑ S ∈ F, dist (subsetBarycenter f S) (subsetBarycenter f Sᶜ)^2 ≤
   ∑ S ∈ F, dist (subsetBarycenter f S) (barycenter f)^2:=by
   have q9 : ∀ S ∈ F, (1/4:ℝ)*dist (subsetBarycenter f S) (subsetBarycenter f Sᶜ)^2 ≤ (1/2
     : ℝ) * dist (subsetBarycenter f S) (barycenter f) ^ 2 +
      (1/2:ℝ) * dist (subsetBarycenter f Sᶜ) (barycenter f) ^ 2 := by
    intro S _;set a:=dist (subsetBarycenter f S) (barycenter f)
    set c:=dist (subsetBarycenter f Sᶜ) (barycenter f)
    have htr : dist (subsetBarycenter f S) (subsetBarycenter f Sᶜ) ≤ a + c:=by
     simpa [dC (barycenter f)] using dT (subsetBarycenter f S) (barycenter f)
      (subsetBarycenter f Sᶜ)
    nlinarith only [htr,qO (a - c),dO (x:=subsetBarycenter f S) (y:=subsetBarycenter f
     Sᶜ)]
   have hs:=sL q9;rw [← mS] at hs;simp only [sA,← mS,j] at hs;linarith
  unfold randomHalfSetEnergy randomHalfSetCenterEnergy
  have hc : 0 ≤ ((2:ℝ)^n - 1)*(F.card : ℝ)⁻¹ := mO d (iN.mpr z.le)
  have hm:=mL q3 hc;linarith
 have q4 : ∀ S ∈ F, dist (subsetBarycenter f S) (barycenter f) ^ 2 + familyVariance (fun x : {y :
   J n // y ∈ S} => f x.1) ≤
   (K : ℝ)⁻¹ * ∑ x ∈ S, dist (f x) (barycenter f)^2:=by
  intro S hS;have t : S.card=K:=(mF.mp hS).2
  have q5 : Nonempty {y : J n // y ∈ S}:=(cP.mp (by omega)).to_subtype
  have q6:=@P5 X {y : J n // y ∈ S} _ _ _ _ q5 hX (fun x => f x.1) (barycenter f)
  rw [fY,t,dC (barycenter f)] at q6;have hm:=mL q6 (iN.mpr q.le)
  unfold familyVariance subsetBarycenter;rw [fY,t]
  have q8 : ∑ x : {y : J n // y ∈ S}, dist (f x.1) (barycenter f)^2 =
   ∑ x ∈ S, dist (f x) (barycenter f)^2:=by
   rw [uA,sT S (fun y => dist (f y) (barycenter f)^2)]
  rw [q8] at hm;field_simp [q.ne'] at hm ⊢;linarith
 have w : (F.card : ℝ)⁻¹ * ∑ S ∈ F, (K : ℝ)⁻¹ * ∑ x ∈ S, dist (f x) (barycenter f)^2 =
  cubeVariance f:=by
  have q0 : ∑ S ∈ F, ∑ x ∈ S, dist (f x) (barycenter f)^2 =
   (1/2:ℝ)*(F.card : ℝ) * ∑ x : J n, dist (f x) (barycenter f)^2:=by
   have h1 : ∀ S ∈ F, ∑ x ∈ S, dist (f x) (barycenter f)^2=∑ x : J n, if x ∈ S then dist (f
     x) (barycenter f)^2 else 0:=fun S _ => by
    rw [← sF, Finset.filter_mem_eq_inter, Finset.univ_inter]
   rw [sC rfl h1,sV,mS];refine sC rfl fun x _ => ?_;simp only [← sF,sK,nM];congr 1
   have q1 : 2*(F.filter (fun S => x ∈ S)).card=F.card:=by
    have q2 : Disjoint (F.filter (fun S => x ∈ S)) (F.filter (fun S => x ∉ S)) :=
     dF.mpr fun _ _ h1 h2 => h2 h1; have q7 : F.filter (fun S => x ∈ S) ∪ F.filter (fun
     S => x ∉ S)=F:=fU _ F
    have qb : (F.filter (fun S => x ∈ S)).card = (F.filter (fun S => x ∉ S)).card:=by
     refine card_bij (fun S _ => Sᶜ) ?_ (fun _ _ _ _ h => compl_injective h) ?_
     · intro S hS; rcases mF.mp hS with ⟨hSF, hxS⟩
       have t : S.card=K:=(mF.mp hSF).2;refine mF.mpr ⟨?_,by simp [hxS]⟩
       simp only [F, balancedHalfSets, mF, mV, tA, card_compl, Pe]; change 2 ^ n - S.card = K; omega
     · intro S hS; rcases mF.mp hS with ⟨hSF, hxS⟩
       have t : S.card=K:=(mF.mp hSF).2;refine ⟨Sᶜ, mF.mpr ⟨?_,by simp [hxS]⟩, compl_compl S⟩
       simp only [F, balancedHalfSets, mF, mV, tA, card_compl, Pe]; change 2 ^ n - S.card = K; omega
    have:=cU q2;rw [q7] at this;omega
   have hhr : 2*((F.filter (fun S => x ∈ S)).card : ℝ)=(F.card : ℝ):=by exact_mod_cast q1
   linarith
  rw [← mS,q0];unfold cubeVariance;rw [b];field_simp [z.ne',q.ne']
 have p:=PE hX f K m (by rw [Pe];omega)
 have qa : familyVariance f=cubeVariance f:=by unfold familyVariance cubeVariance;rw [Pe];simp
 rw [Pe,nW,nC,qa] at p;have v:=mL (sL q4) (iN.mpr z.le)
 rw [sA,mH,w] at v;have k : (0:ℝ) < (2:ℝ)^n - 1:=by
  have : (2:ℝ) ≤ (2:ℝ)^n:=by exact_mod_cast (Nat.le_self_pow (by omega : n ≠ 0) 2)
  linarith
 have s : (2:ℝ)^n*((K : ℝ) - 1)/((K : ℝ)*((2:ℝ)^n - 1)) = 1 - ((2:ℝ)^n - 1)⁻¹ := by
  have g : 2*(K : ℝ) - 1 ≠ 0:=by linarith [b]
  rw [b];field_simp [q.ne',g];ring
 rw [s] at p;have u : (F.card : ℝ)⁻¹ * ∑ S ∈ F, dist (subsetBarycenter f S) (barycenter f)^2 ≤
  ((2:ℝ)^n - 1)⁻¹ * cubeVariance f:=by
  have : (1 - ((2:ℝ)^n - 1)⁻¹)*cubeVariance f=cubeVariance f - ((2:ℝ)^n - 1)⁻¹ *
    cubeVariance f := by
   ring
  dsimp only [F,balancedHalfSets,K] at p v ⊢;linarith
 have h2 : randomHalfSetCenterEnergy f ≤ cubeVariance f:=by
  unfold randomHalfSetCenterEnergy;dsimp only [F] at u;have hm:=mL u k.le
  rw [← mA (2^n - 1) ((2^n - 1)⁻¹),M1 k.ne',oM] at hm;rwa [mA]
 exact ⟨h1,h2⟩

/-! ## Section 6: Harmonic Rigidity, Enflo-Laplacian Poincare, and Level-1 Dirichlet Bessel -/
private theorem PF {n : ℕ} {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (f : J n → X) : ((2 : ℝ) ^
  n)⁻¹ * ∑ x : J n, dist (f x) (f (fun i => !x i))^2 ≤ dirichletEnergy f:=by
 induction n with
 | zero =>
  have h0 : ∀ x : J 0, (fun i => !x i)=x:=fun x => funext fun i => Fin.elim0 i
  simp [dirichletEnergy,h0]
 | succ n ih =>
  have g : ∀ a b c d : X, dist a c^2+dist b d^2 ≤
    dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
   intro a b c d;obtain ⟨m,hm⟩:=P0 hX a c;have h1:=hm b;have h2:=hm d
   have htr : dist b d ≤ dist b m+dist d m:=by simpa [dC m d] using dT b m d
   have hsq : (1/2:ℝ)*dist b d^2 ≤ dist b m^2+dist d m^2:=by
    nlinarith only [htr,qO (dist b m - dist d m),dO (x:=b) (y:=d)]
   rw [dC b a] at h1;rw [dC d c] at h2;linarith
  let q : Bool → J n → J (n+1):=fun b y => Fin.cases b y
  have p : ∀ y : J n, dist (f (q false y)) (f (q true (fun i => !y i)))^2+dist (f (q true y))
    (f (q false (fun i => !y i))) ^ 2 ≤ dist (f (q false y)) (f (q true y)) ^ 2 + dist (f (q false
    (fun i => !y i))) (f (q true (fun i => !y i))) ^ 2 + dist (f (q false y)) (f (q false (fun i =>
    !y i)))^2+dist (f (q true y)) (f (q true (fun i => !y i)))^2:=fun y => by
   have h:=g (f (q false y)) (f (q true y)) (f (q true (fun i => !y i))) (f (q false (fun i => !y
    i))); rw [dC (f (q true (fun i => !y i))) (f (q false (fun i => !y i))), dC (f (q
    false (fun i => !y i))) (f (q false y))] at h; linarith
  let e : Bool × J n ≃ J (n + 1) :=
   { toFun:=fun ⟨b,y⟩ => q b y
     invFun:=fun x => (x 0,fun i => x i.succ)
     left_inv:=fun ⟨b,y⟩ => by simp [q]
     right_inv:=fun x => by ext i;cases i using Fin.cases <;> rfl }
  have z : ∀ h : J (n+1) → ℝ, ∑ x : J (n+1), h x=∑ y : J n, (h (q false y)+h (q
    true y)):=fun h => by
   rw [← eC e h,fP,fB,← sA];exact sC rfl fun y _ => aR (h (q true y)) (h (q false y))
  have q1 : ∀ b : Bool, ∀ y : J n, (fun i => !(q b y) i)=q (!b) (fun i => !y i):=by
   intro b y;ext i;cases i using Fin.cases <;> rfl
  have q4 : ∑ x : J (n+1), dist (f x) (f (fun i => !x i))^2 ≤ (∑ x : J (n+1), dist (f x)
    (f (flipCoord x 0)) ^ 2) + (∑ y : J n, dist (f (q false y)) (f (q false (fun i => !y i))) ^
    2) +
    (∑ y : J n, dist (f (q true y)) (f (q true (fun i => !y i))) ^ 2) := by
   rw [z (fun x => dist (f x) (f (fun i => !x i))^2)]
   simp only [q1,Bool.not_false,Bool.not_true]
   have hs:=sL (s:=(univ : Finset (J n))) fun y _ => p y;simp only [sA] at hs
   have q0 : ∀ y : J n, flipCoord (q false y) 0=q true y:=fun y => by
    ext i; cases i using Fin.cases <;> simp [flipCoord, q]
   have t : ∀ y : J n, flipCoord (q true y) 0=q false y:=fun y => by
    ext i; cases i using Fin.cases <;> simp [flipCoord, q]
   have q9 : ∑ y : J n, dist (f (q false (fun i => !y i))) (f (q true (fun i => !y i)))^2 =
    ∑ y : J n, dist (f (q true y)) (f (q false y)) ^ 2 := by
    have v : Function.Involutive (fun y : J n => fun i => !y i):=fun y => by ext i;simp
    let q2 : J n ≃ J n:=v.toPerm;rw [← eC q2 (fun y => dist (f (q true y)) (f (q false y))^2)]
    exact sC rfl fun y _ => by
     change dist (f (q false (fun i => !y i))) (f (q true (fun i => !y i))) ^ 2 = dist (f (q true
      (fun i => !y i))) (f (q false (fun i => !y i))) ^ 2; rw [dC]
   rw [z (fun x => dist (f x) (f (flipCoord x 0))^2)];simp only [sA,q0,t];linarith
  have qb:=ih (fun y => f (q false y));have qa:=ih (fun y => f (q true y))
  have w : (0:ℝ) < (2:ℝ)^n:=by positivity
  have q7 : dirichletEnergy f=((2:ℝ)^(n+1))⁻¹ * ∑ x : J (n+1), dist (f x) (f (flipCoord
    x 0)) ^ 2 + (1/2 : ℝ) * dirichletEnergy (fun y => f (q false y)) +
    (1/2:ℝ) * dirichletEnergy (fun y => f (q true y)) := by
   unfold dirichletEnergy;rw [Fin.sum_univ_succ]
   have q6 : ∀ (b : Bool) (y : J n) (j : Fin n), flipCoord (q b y) j.succ=q b (flipCoord y j)
     := fun b y j => by
    ext i; cases i using Fin.cases with
    | zero => simp [flipCoord, q, (Fin.succ_ne_zero j).symm]
    | succ k =>
     simp only [flipCoord, q, Fin.cases_succ]
     by_cases q5 : k = j
     · subst q5; simp
     · have : k.succ ≠ j.succ:=fun h => q5 (Fin.succ_injective _ h);simp [q5,this]
   have u : ∑ j : Fin n, ((2:ℝ)^(n+1))⁻¹ * ∑ x : J (n+1), dist (f x) (f (flipCoord x
     j.succ)) ^ 2 = (1/2 : ℝ) * (∑ j : Fin n, ((2 : ℝ) ^ n)⁻¹ * ∑ y : J n, dist (f (q false y))
     (f (q false (flipCoord y j))) ^ 2) + (1/2 : ℝ) * (∑ j : Fin n, ((2 : ℝ) ^ n)⁻¹ *
     ∑ y : J n, dist (f (q true y)) (f (q true (flipCoord y j))) ^ 2) := by
    simp only [mS, ← sA]; refine sC rfl fun j _ => ?_; rw [z]
    simp only [q6, sA, pT]; field_simp [w.ne']
   rw [u];ring
  have q3:=mL q4 (by positivity : (0:ℝ) ≤ ((2:ℝ)^(n+1))⁻¹)
  have q8 : ((2:ℝ)^(n+1))⁻¹ = (1/2:ℝ)*((2:ℝ)^n)⁻¹:=by
   rw [pT];field_simp [w.ne']
  rw [q7];rw [q8] at q3 ⊢;linarith
private theorem PH {n : ℕ} {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] (hX : IsCAT0
  X) (f : J n → X) : cubeVariance f ≤ (1/4:ℝ)*dirichletEnergy f:=by
 have p : (0:ℝ) < (2:ℝ)^n:=by positivity
 have qj : ((2:ℝ)^n)⁻¹ ^ 2 * ∑ x : J n, ∑ y : J n, dist (f x) (f y)^2 ≤
  (1/2:ℝ)*dirichletEnergy f:=by
  let c : J n → J n → J n:=fun x z i => yX (x i) (z i)
  have q1 : ∑ x : J n, ∑ y : J n, dist (f x) (f y)^2 =
   ∑ z : J n, ∑ x : J n, dist (f x) (f (c x z))^2:=by
   conv_rhs => rw [sV]
   refine sC rfl fun x _ => ?_;have q2 : Function.Involutive (c x):=fun z => by
    ext i; dsimp only [c]; cases x i <;> cases z i <;> rfl
   let ez : J n ≃ J n:=q2.toPerm;exact (eC ez (fun y => dist (f x) (f y)^2)).symm
  have q0 : ∀ z : J n, ((2:ℝ)^n)⁻¹ * ∑ x : J n, dist (f x) (f (c x z))^2 ≤ ∑ j ∈
    univ.filter (fun j : Fin n => z j = true),
     ((2:ℝ) ^ n)⁻¹ * ∑ x : J n, dist (f x) (f (flipCoord x j)) ^ 2 := by
   intro z;set S:=univ.filter (fun j : Fin n => z j=true);set k:=S.card
   let eS : Fin k ≃ {j : Fin n // j ∈ S} :=
    (Fintype.equivFinOfCardEq (fY S)).symm
   let q : J n → J k → J n:=fun x u i =>
    if hi : i ∈ S then u (eS.symm ⟨i,hi⟩) else x i
   have g : ∀ x : J n, ∀ u : J k, q x (fun r => !u r) = c (q x u) z:=by
    intro x u; ext i
    by_cases hi : i ∈ S
    · have qp : z i=true:=(mF.mp hi).2;simp [q,c,hi,qp]
    · have qp : z i = false:=by
       cases hz : z i
       · rfl
       · exact absurd (mF.mpr ⟨mV i,hz⟩) hi
      simp [q, c, hi, qp]
   have d : ∀ x : J n, ∀ u : J k, ∀ r : Fin k,
    q x (flipCoord u r) = flipCoord (q x u) (eS r).1 := by
    intro x u r; ext i
    by_cases hi : i = (eS r).1
    · subst hi; simp [q, flipCoord, (eS r).2]
    · simp only [flipCoord, uN hi]
      by_cases qo : i ∈ S
      · have qt : eS.symm ⟨i,qo⟩ ≠ r:=fun h => hi
         (by have:=gA (fun t => (eS t).1) h;simpa using this)
        change (if hi' : i ∈ S then flipCoord u r (eS.symm ⟨i,hi'⟩) else x i) = (if hi' : i ∈ S
          then u (eS.symm ⟨i,hi'⟩) else x i)
        rw [fD qo, fD qo]; exact uN qt (!u r) u
      · simp [q, qo]
   have qm : ∀ h : J n → ℝ, ((2:ℝ) ^ k)⁻¹ * ∑ u : J k, ∑ x : J n, h (q x u) = ∑ x : J n, h x:=by
    intro h; rw [sV]; have qf : ∀ x : J n, ∑ u : J k, h (q x u) =
      ∑ u : J k, h (q x (fun r => yX (u r) (x (eS r).1))) := by
     intro x
     have qe : Function.Involutive (fun u : J k => fun r => yX (u r) (x (eS r).1)):=fun u
       => by
      ext r; cases hb1 : u r <;> cases hb2 : x (eS r).1 <;> simp [hb1, hb2]
     let eu : J k ≃ J k:=qe.toPerm;exact (eC eu (fun u => h (q x u))).symm
    simp_rw [qf]; rw [sV]
    have q9 : ∀ u : J k, ∑ x : J n, h (q x (fun r => yX (u r) (x (eS r).1))) = ∑ x : J n, h x:=by
     intro u
     have qd : Function.Involutive (fun x : J n => q x (fun r => yX (u r) (x (eS r).1))) :=
       fun x => by
      ext i; by_cases hi : i ∈ S
      · simp only [q, fD hi, eA]; cases u (eS.symm ⟨i,hi⟩) <;> cases x i <;> simp
      · simp only [q, gD hi]
     let ex : J n ≃ J n:=qd.toPerm;exact eC ex h
    have qu : ((2:ℝ)^k : ℝ) ≠ 0:=by positivity
    simp [q9, qu]
   have qq : ∀ x : J n, ((2:ℝ)^k)⁻¹ * ∑ u : J k, dist (f (q x u)) (f (c (q x u) z))^2 ≤
     ∑ r : Fin k, ((2 : ℝ) ^ k)⁻¹ * ∑ u : J k,
     dist (f (q x u)) (f (flipCoord (q x u) (eS r).1)) ^ 2 := by
    intro x; simpa [dirichletEnergy, g, d] using PF hX (fun u : J k => f (q x u))
   have v:=sL (s:=(univ : Finset (J n))) fun x _ => qq x
   rw [← mS,sV,qm (fun x => dist (f x) (f (c x z))^2)] at v
   have q5 : ∑ x : J n, ∑ r : Fin k, ((2:ℝ)^k)⁻¹ * ∑ u : J k, dist (f (q x u)) (f
     (flipCoord (q x u) (eS r).1)) ^ 2 =
    ∑ j ∈ S, ∑ x : J n, dist (f x) (f (flipCoord x j)) ^ 2 := by
    rw [sV]; have qh : ∀ r : Fin k, (∑ x : J n, ((2 : ℝ) ^ k)⁻¹ * ∑ u : J k, dist (f (q
      x u)) (f (flipCoord (q x u) (eS r).1)) ^ 2) = ((2 : ℝ) ^ k)⁻¹ * ∑ x : J n, ∑ u : J k,
      dist (f (q x u)) (f (flipCoord (q x u) (eS r).1))^2:=fun _ => (mS _ _ _).symm
    rw [sC rfl fun r _ => qh r]
    have qg : ∀ r : Fin k, ((2 : ℝ) ^ k)⁻¹ * ∑ x : J n, ∑ u : J k, dist (f (q x u)) (f
      (flipCoord (q x u) (eS r).1)) ^ 2 = ∑ x : J n, dist (f x) (f (flipCoord x (eS r).1)) ^ 2 :=
      fun r => by
     rw [sV]; exact qm (fun x => dist (f x) (f (flipCoord x (eS r).1)) ^ 2)
    have q6 : ∑ r : Fin k, ((2 : ℝ) ^ k)⁻¹ * ∑ x : J n, ∑ u : J k, dist (f (q x u)) (f
      (flipCoord (q x u) (eS r).1)) ^ 2 = ∑ r : Fin k, ∑ x : J n, dist (f x) (f (flipCoord x (eS
      r).1))^2:=sC rfl fun r _ => qg r;rw [q6]
    refine (fE eS _ (fun j : {i : Fin n // i ∈ S} => ∑ x : J n, dist (f x) (f
      (flipCoord x j.1)) ^ 2) (fun _ => rfl)).trans ?_
    rw [uA, sT S (fun j => ∑ x : Cube n, dist (f x) (f (flipCoord x j)) ^ 2)]
   rw [q5] at v;have hm:=mL v (iN.mpr p.le);rwa [mS (s:=S)] at hm
  rw [q1];have m:=sL (s:=(univ : Finset (J n))) fun z _ => q0 z;rw [← mS] at m
  have qc : ∑ z : J n, ∑ j ∈ univ.filter (fun j : Fin n => z j = true), ((2:ℝ) ^ n)⁻¹ * ∑ x :
    J n, dist (f x) (f (flipCoord x j)) ^ 2 =
   (1/2:ℝ)*(2:ℝ)^n*dirichletEnergy f:=by
   have h1 : ∀ z : J n, ∑ j ∈ univ.filter (fun j : Fin n => z j = true), ((2:ℝ) ^ n)⁻¹ * ∑ x :
     J n, dist (f x) (f (flipCoord x j)) ^ 2 = ∑ j : Fin n, if z j = true then ((2 : ℝ) ^ n)⁻¹ *
     ∑ x : J n, dist (f x) (f (flipCoord x j))^2 else 0:=fun _ => by
    rw [← sF]
   rw [sC rfl fun z _ => h1 z,sV];unfold dirichletEnergy;rw [mS]
   refine sC rfl fun j _ => ?_;simp only [← sF,sK,nM];congr 1
   have qk : 2*(univ.filter (fun z : J n => z j=true)).card=2^n:=by
    have ql : Disjoint (univ.filter (fun z : J n => z j = true)) (univ.filter (fun z : J n =>
      ¬z j=true)):=dF.mpr fun _ _ a b => b a
    have qs:=fU (fun z : J n => z j=true) univ
    have heq : (univ.filter (fun z : J n => z j = true)).card =
     (univ.filter (fun z : J n => ¬z j = true)).card := by
     refine card_bij (fun z _ => flipCoord z j) ?_ ?_ ?_
     · intro z hz; simp [flipCoord, (mF.mp hz).2]
     · intro qb _ qa _ h;have ht:=gA (fun w => flipCoord w j) h
       have h1 : flipCoord (flipCoord qb j) j=qb:=Ph j qb
       have h2 : flipCoord (flipCoord qa j) j=qa:=Ph j qa;rwa [h1,h2] at ht
     · intro z hz; refine ⟨flipCoord z j, ?_, Ph j z⟩
       have qr : z j=false:=Bool.eq_false_iff.mpr (mF.mp hz).2;simp [flipCoord,qr]
    have hc:=cU ql;rw [qs,cV,Pe] at hc;omega
   have hhr : 2*((univ.filter (fun z : J n => z j=true)).card : ℝ)=(2:ℝ)^n:=by
    exact_mod_cast qk
   linarith
  rw [qc] at m;have hm:=mL m (iN.mpr p.le);field_simp [p.ne'] at hm ⊢;linarith
 have qn : 2*cubeVariance f ≤ ((2:ℝ)^n)⁻¹ ^ 2 * ∑ x : J n, ∑ y : J n, dist (f x) (f y)^2:=by
  have hs:=sL (s:=(univ : Finset (J n))) fun y _ => P5 hX f (f y)
  simp only [Pe, nW, nC, sA, ← mS, sK, cV, nM] at hs;have hm:=mL hs (qO ((2:ℝ)^n)⁻¹)
  unfold cubeVariance;rw [sV (f:=fun x y => dist (f x) (f y)^2)]
  field_simp [p.ne'] at hm ⊢;linarith
 linarith

/-- Universal `CAT(0)` harmonic rigidity. -/
theorem cat0_harmonic_iff_const {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f : Cube n → X) :
    (laplacianEnergy f = 0 ↔ ∃ c : X,∀ x : Cube n,f x = c) ∧
    (cubeVariance f = 0 ↔ ∃ c : X,∀ x : Cube n,f x = c) := by
 have u : (0:ℝ) < (2:ℝ)^n:=by positivity
 have m : (0:ℝ) < n:=nZ.mpr (by omega);have v : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
 have q : cubeVariance f=0 ↔ ∃ c : X, ∀ x : J n, f x=c:=by
  constructor
  · intro hv;unfold cubeVariance at hv
    have b : ∑ x : J n, dist (f x) (barycenter f) ^ 2 = 0:=by
     rcases mul_eq_zero.mp hv with h | h
     · exact absurd h (inv_ne_zero u.ne')
     · exact h
    have z:=(Finset.sum_eq_zero_iff_of_nonneg fun _ _ => qO _).mp b
    exact ⟨barycenter f, fun x => dist_eq_zero.mp (sq_eq_zero_iff.mp (z x (mV x)))⟩
  · rintro ⟨c,hc⟩;have hf : f=fun _ => c:=funext hc
    rw [hf]; unfold cubeVariance; rw [P6 hX c]; simp
 refine ⟨⟨?_,?_⟩, q⟩
 · intro hl;unfold laplacianEnergy at hl;have b : ∑ x : J n,
    dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j))) ^ 2 = 0 := by
    have g : ((2:ℝ)^n)⁻¹ * (n : ℝ)^2 ≠ 0:=by positivity
    exact (mul_eq_zero.mp hl).resolve_left g
   have z:=(Finset.sum_eq_zero_iff_of_nonneg fun _ _ => qO _).mp b
   have q0 : ∀ x : J n, f x=barycenter (fun j : Fin n => f (flipCoord x j)):=fun x =>
    dist_eq_zero.mp (sq_eq_zero_iff.mp (z x (mV x)))
   have t : ∀ x : J n, (n : ℝ)*dist (barycenter f) (f x)^2+∑ j : Fin n, dist (f (flipCoord
     x j)) (f x) ^ 2 ≤
     ∑ j : Fin n, dist (f (flipCoord x j)) (barycenter f) ^ 2 := by
    intro x;have h:=@P5 X (Fin n) _ _ _ _ v hX (fun j => f (flipCoord x j)) (barycenter f)
    rwa [fN, ← q0 x] at h
   have k:=sL (s:=(univ : Finset (J n))) fun x _ => t x
   simp only [sA,← mS,dC (barycenter f)] at k
   have d : ∑ x : J n, ∑ j : Fin n, dist (f (flipCoord x j)) (barycenter f)^2 =
    (n : ℝ) * ∑ x : J n, dist (f x) (barycenter f) ^ 2 := by
    rw [sV]; have w : ∀ j : Fin n, ∑ x : J n, dist (f (flipCoord x j)) (barycenter f) ^ 2 =
     ∑ x : J n, dist (f x) (barycenter f)^2:=fun j => eC (Pi j) (fun x => dist (f
     x) (barycenter f) ^ 2); simp [w]
   rw [d] at k;have y : ∑ x : J n, ∑ j : Fin n, dist (f (flipCoord x j)) (f x) ^ 2 = 0 :=
    lA (by linarith) (sO fun _ _ => sO fun _ _ => qO _)
   have q2 : dirichletEnergy f=0:=by
    unfold dirichletEnergy; rw [← mS, sV]
    have : ∑ x : J n, ∑ j : Fin n, dist (f x) (f (flipCoord x j)) ^ 2 = 0:=by
     simpa [dC] using y
    rw [this, mZ]
   have p : cubeVariance f=0:=lA (by linarith [PH hX f,q2])
    (by unfold cubeVariance; positivity); exact q.mp p
 · rintro ⟨c,hc⟩;unfold laplacianEnergy
   have h0 : ∀ x : J n, dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j))) ^ 2 = 0 :=
     fun x => by
    have q1 : (fun j : Fin n => f (flipCoord x j))=fun _ => c:=funext fun j => hc _
    rw [q1, @P6 X (Fin n) _ _ _ _ v hX c, hc x, dS, zero_pow (by omega)]
   simp [h0]

/-- Universal `CAT(0)` Enflo-Laplacian Poincare and Dirichlet comparison inequalities. -/
theorem cat0_laplacian_poincare {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f : Cube n → X) :
    cubeVariance f ≤ (1/4 : ℝ) * dirichletEnergy f ∧
    cubeVariance f ≤ laplacianEnergy f ∧
    dirichletEnergy f ≤ 4 * laplacianEnergy f ∧
    laplacianEnergy f ≤ (n : ℝ) * dirichletEnergy f := by
 have u : (0:ℝ) < (2:ℝ)^n:=by positivity
 have p : (0:ℝ) < n:=nZ.mpr (by omega);have q3 : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
 have qa:=PH hX f;have w : laplacianEnergy f ≤ (n : ℝ)*dirichletEnergy f:=by
  have q9 : ∀ x : J n, (n : ℝ)*dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j)))^2
    ≤
    ∑ j : Fin n, dist (f x) (f (flipCoord x j)) ^ 2 := by
   intro x;have qe:=@P5 X (Fin n) _ _ _ _ q3 hX (fun j => f (flipCoord x j)) (f x)
   rw [fN] at qe;have qf : 0 ≤ ∑ j : Fin n, dist (f (flipCoord x j)) (barycenter (fun
    j : Fin n => f (flipCoord x j)))^2:=sO fun _ _ => qO _
   have hrw : ∑ j : Fin n, dist (f (flipCoord x j)) (f x)^2=∑ j : Fin n, dist (f x) (f
     (flipCoord x j))^2:=sC rfl fun j _ => by
    rw [dC]
   linarith
  have hs:=sL (s:=(univ : Finset (J n))) fun x _ => q9 x;rw [← mS] at hs
  have hm:=mL hs (by positivity : (0:ℝ) ≤ ((2:ℝ)^n)⁻¹ * (n : ℝ))
  unfold laplacianEnergy dirichletEnergy
  have g : (n : ℝ) * ∑ j : Fin n, ((2:ℝ)^n)⁻¹ * ∑ x : J n, dist (f x) (f (flipCoord x j))^2
    = ((2 : ℝ) ^ n)⁻¹ * (n : ℝ) *
   ∑ x : J n, ∑ j : Fin n, dist (f x) (f (flipCoord x j))^2:=by
   rw [← mS,sV];ring
  rw [g]
  have q6 : ((2:ℝ)^n)⁻¹ * (n : ℝ)^2 * ∑ x : J n, dist (f x) (barycenter (fun j : Fin n => f
    (flipCoord x j))) ^ 2 = ((2 : ℝ) ^ n)⁻¹ * (n : ℝ) * ((n : ℝ) *
    ∑ x : J n, dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j))) ^ 2) := by
   ring
  linarith
 let mx : J n → X:=fun x => barycenter (fun j : Fin n => f (flipCoord x j))
 let d : ℝ:=((2:ℝ)^n)⁻¹ * ∑ x : J n, dist (f x) (mx x)^2
 let nv : ℝ:=((2:ℝ)^n)⁻¹ * (n : ℝ)⁻¹ * ∑ x : J n, ∑ j : Fin n, dist (f (flipCoord x j)) (mx x)^2
 have hδ2_eq : laplacianEnergy f=(n : ℝ)^2*d:=by unfold laplacianEnergy;dsimp [d];ring
 have m : dirichletEnergy f ≤ 2*(n : ℝ)*d+2*(n : ℝ)*nv:=by
  have q9 : ∀ x : J n, ∀ j : Fin n, dist (f x) (f (flipCoord x j))^2 ≤
    2 * dist (f x) (mx x) ^ 2 + 2 * dist (f (flipCoord x j)) (mx x) ^ 2 := by
   intro x j;have qc : dist (f x) (f (flipCoord x j)) ≤
    dist (f x) (mx x) + dist (f (flipCoord x j)) (mx x) := by
    simpa [dC (mx x)] using dT (f x) (mx x) (f (flipCoord x j))
   nlinarith only [qc,qO (dist (f x) (mx x) - dist (f (flipCoord x j)) (mx x)),dO (x:=f
    x) (y:=f (flipCoord x j))]
  have hs : ∑ j : Fin n, ∑ x : J n, dist (f x) (f (flipCoord x j)) ^ 2 ≤ 2 * (n : ℝ) * (∑ x :
    J n, dist (f x) (mx x) ^ 2) +
    2 * ∑ x : J n, ∑ j : Fin n, dist (f (flipCoord x j)) (mx x) ^ 2 := by
   rw [sV];refine (sL fun x _ => sL fun j _ => q9 x j).trans (t5 ?_)
   simp only [sA,sK,cV,fN,nM,← mS];ring
  unfold dirichletEnergy;rw [← mS];have hm:=mL hs (iN.mpr u.le);dsimp only [d,nv]
  field_simp [u.ne',p.ne'] at hm ⊢;linarith
 have q0 : ((2:ℝ)^n)⁻¹ * ∑ x : J n, dist (mx x) (barycenter f)^2+nv ≤ cubeVariance f:=by
  have hs:=sL (s:=(univ : Finset (J n))) fun x _ => @P5 X (Fin n) _ _ _ _ q3 hX (fun
    j => f (flipCoord x j)) (barycenter f)
  simp only [fN,sA,← mS,dC (barycenter f)] at hs
  have q8 : ∑ x : J n, ∑ j : Fin n, dist (f (flipCoord x j)) (barycenter f)^2 =
   (n : ℝ) * ∑ x : J n, dist (f x) (barycenter f)^2:=by
   rw [sV];have q4 : ∀ j : Fin n, ∑ x : J n, dist (f (flipCoord x j)) (barycenter f)^2 =
    ∑ x : J n, dist (f x) (barycenter f)^2:=fun j => eC (Pi j) (fun x => dist (f
    x) (barycenter f) ^ 2); simp [q4]
  rw [q8] at hs;have hm:=mL hs (by positivity : (0:ℝ) ≤ ((2:ℝ)^n)⁻¹ * (n : ℝ)⁻¹)
  unfold cubeVariance;dsimp only [nv,mx];field_simp [u.ne',p.ne'] at hm ⊢;linarith
 by_cases qh : n=1
 · subst qh;have q5 : dirichletEnergy f=laplacianEnergy f:=by
    unfold dirichletEnergy laplacianEnergy
    have qg : ∀ x : J 1, barycenter (fun j : Fin 1 => f (flipCoord x j)) = f (flipCoord x 0) :=
      fun x => P4 hX fun q => by
     simp
    simp [qg]
   have hδ_nn : 0 ≤ laplacianEnergy f:=by unfold laplacianEnergy;positivity
   exact ⟨qa,by linarith,by rw [q5];linarith,w⟩
 · have hn2 : (2:ℝ) ≤ n:=n2.mpr (by omega);have z : (0:ℝ) < (n : ℝ) - 1:=by linarith
   have t : ∀ x : J n, dist (f x) (barycenter f)^2 ≤ ((n : ℝ)/((n : ℝ) - 1))*dist (mx x)
     (barycenter f) ^ 2 + (n : ℝ) * dist (f x) (mx x) ^ 2 := by
    intro x;have qc : dist (f x) (barycenter f) ≤ dist (f x) (mx x) + dist (mx x) (barycenter f) :=
      dT _ _ _;set a:=dist (f x) (mx x);set c:=dist (mx x) (barycenter f)
    have hsq : dist (f x) (barycenter f)^2 ≤ (a+c)^2:=pW dO qc 2
    have qd : ((n : ℝ)/((n : ℝ) - 1)) * c ^ 2 + (n : ℝ) * a ^ 2 - (a + c) ^ 2 =
     ((n : ℝ) - 1)⁻¹ * (c - ((n : ℝ) - 1) * a) ^ 2 := by
     field_simp [z.ne']; ring
    have qf : 0 ≤ ((n : ℝ) - 1)⁻¹ * (c - ((n : ℝ) - 1)*a)^2:=by positivity
    linarith
   have qb:=mL (sL (s:=(univ : Finset (J n))) fun x _ => t x)
    (iN.mpr u.le); simp only [sA, ← mS] at qb
   have hys' : cubeVariance f ≤
    ((n : ℝ)/((n : ℝ) - 1)) * (cubeVariance f - nv) + (n : ℝ) * d := by
    have q2 : ((2 : ℝ) ^ n)⁻¹ * ∑ x : J n, dist (mx x) (barycenter f) ^ 2 ≤ cubeVariance f - nv
      := by
     linarith [q0]
    have qj:=mL q2 (by positivity : (0:ℝ) ≤ (n : ℝ)/((n : ℝ) - 1))
    have q7 : cubeVariance f ≤ ((n : ℝ)/((n : ℝ) - 1)) * (((2 : ℝ) ^ n)⁻¹ *
      ∑ x : J n, dist (mx x) (barycenter f) ^ 2) + (n : ℝ) * d := by
     unfold cubeVariance; dsimp only [d]; linarith [qb]
    linarith
   have q1 : (n : ℝ)*nv ≤ cubeVariance f+(n : ℝ)*((n : ℝ) - 1)*d:=by
    have hm:=mL hys' z.le;field_simp [z.ne'] at hm;linarith
   have k : dirichletEnergy f ≤ 2*(n : ℝ)^2*d+2*cubeVariance f:=by linarith [m,q1]
   have v : cubeVariance f ≤ laplacianEnergy f:=by rw [hδ2_eq];linarith [qa,k]
   have b : dirichletEnergy f ≤ 4*laplacianEnergy f:=by linarith [k,hδ2_eq,v]
   exact ⟨qa,v,b,w⟩

/-- Universal level-`1` Walsh-Fourier Dirichlet and Laplacian Bessel inequality in every complete
`CAT(0)` space (via Sturm's Wasserstein contraction along each coordinate edge): `∑_{j=1}^n
‖f̂({j})‖² ≤ (1 / 4) * Dir(f) ≤ E_Δ(f)`, and individually for every nonempty `A` and `j ∈ A`,
`‖f̂(A)‖² ≤ (1 / 4) * 2^{-n} ∑_x d(f(x), f(x · e_j))²`. -/
theorem cat0_levelOne_bessel {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f : Cube n → X) :
    (∀ (A : Finset (Fin n)) (j : Fin n), j ∈ A → walshCoeffSq f A ≤
        (1/4 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, dist (f x) (f (flipCoord x j)) ^ 2) ∧
    (∑ j : Fin n,walshCoeffSq f {j}) ≤ (1/4 : ℝ) * dirichletEnergy f ∧
    (∑ j : Fin n,walshCoeffSq f {j}) ≤ laplacianEnergy f := by
 have q : ∀ (A : Finset (Fin n)) (j : Fin n), j ∈ A → walshCoeffSq f A ≤
   (1/4:ℝ)*((2:ℝ)^n)⁻¹ * ∑ x : J n, dist (f x) (f (flipCoord x j))^2:=by
  intro A j hj;have hA : A.Nonempty:=⟨j,hj⟩
  have s : Nonempty {y : J n // y ∈ posHalf A}:=(Pl A).to_subtype
  have t : Nonempty {y : J n // y ∈ negHalf A}:=(Pm hA).to_subtype;let e:=Pj hj
  let m : {y : J n // y ∈ posHalf A} → X:=fun x => f x.1
  let k : {y : J n // y ∈ posHalf A} → X:=fun x => f (flipCoord x.1 j)
  have q5 : subsetBarycenter f (negHalf A)=barycenter k:=by
   have hr:=@P7 X {y : J n // y ∈ negHalf A} {y : J n // y ∈ posHalf A} _ _ _ _ _ t hX e
    (fun x => f x.1); exact hr.symm
  have q1:=@Pa X {y : J n // y ∈ posHalf A} _ _ _ _ s hX m k;rw [fY,(Pk hA).1] at q1
  have c : ∑ x : {y : J n // y ∈ posHalf A}, dist (m x) (k x)^2 =
   (1/2:ℝ) * ∑ x : J n, dist (f x) (f (flipCoord x j))^2:=by
   have q0 : Disjoint (posHalf A) (negHalf A):=dL.mpr fun x a b => by
     simp only [posHalf, negHalf, mF] at a b; omega
   have q4 : posHalf A ∪ negHalf A=univ:=by
    ext x; simp only [mU, posHalf, negHalf, mF, mV, tA, iff_true]; exact Pf A x
   have g : ∑ x ∈ posHalf A, dist (f x) (f (flipCoord x j))^2 =
    ∑ x ∈ negHalf A, dist (f x) (f (flipCoord x j)) ^ 2 := by
    refine sum_bij (fun x _ => flipCoord x j) ?_ ?_ ?_ ?_
    · intro x hx; simp only [posHalf, negHalf, mF, mV, tA] at hx ⊢; rw [Pg, iP hj, hx]
    · intro u _ v _ h;have ht:=gA (fun w => flipCoord w j) h
      have h1 : flipCoord (flipCoord u j) j=u:=Ph j u
      have h2 : flipCoord (flipCoord v j) j=v:=Ph j v;rwa [h1,h2] at ht
    · intro x hx; refine ⟨flipCoord x j, ?_, Ph j x⟩
      simp only [posHalf, negHalf, mF, mV, tA] at hx ⊢; rw [Pg, iP hj, hx, neg_neg]
    · intro x _; rw [show flipCoord (flipCoord x j) j = x from Ph j x, dC]
   have q2 : ∑ x : J n, dist (f x) (f (flipCoord x j))^2 =
    2 * ∑ x ∈ posHalf A, dist (f x) (f (flipCoord x j)) ^ 2 := by
    rw [← q4, sU q0, ← g]; ring
   rw [uA,sT (posHalf A) (fun y => dist (f y) (f (flipCoord y j))^2),q2];ring
  have q6 : (2:ℝ)^n=2*(2:ℝ)^(n - 1):=by
   conv_lhs => rw [← nS hn,pT]
  have q3 : ((2:ℝ)^(n - 1) : ℝ) ≠ 0:=by positivity
  unfold walshCoeffSq;rw [q5];change (1/4:ℝ)*dist (barycenter m) (barycenter k)^2 ≤ _
  rw [c] at q1;have hm:=mL q1 (by norm_num : (0:ℝ) ≤ 1/4)
  refine hm.trans (t5 ?_);rw [nW,nC,q6];field_simp [q3]
 have z : (∑ j : Fin n,walshCoeffSq f {j}) ≤ (1/4:ℝ)*dirichletEnergy f:=by
  unfold dirichletEnergy;rw [mS];refine sL fun j _ => ?_
  simpa [mA] using q {j} j (Finset.mem_singleton_self j)
 have p : (∑ j : Fin n,walshCoeffSq f {j}) ≤ laplacianEnergy f:=by
  linarith [z,(cat0_laplacian_poincare hn X hX f).2.2.1]
 exact ⟨q,z,p⟩

/-! ## Section 7: Universal Bessel Inequality on Hilbert-Log Spaces and Real Hyperbolic Space -/

/-- Exact dimension-free constant-`1` Walsh-Fourier Bessel inequality (and `n²` Laplacian upper
bound) on every complete `CAT(0)` space admitting Hilbertian logarithmic charts (`HasHilbertLog`),
including all Hilbert spaces, all real hyperbolic spaces `ℍ^m`, and all Cartan-Hadamard manifolds:
`walshEnergy f ≤ halfCubeEnergy f ≤ cubeVariance f`, `posHalfCubeEnergy f ≤ cubeVariance f`, and
`laplacianWalshEnergy f ≤ n² * cubeVariance f ≤ n² * laplacianEnergy f`. -/
theorem hilbertLog_bessel {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (hX : IsCAT0 X) (hL : HasHilbertLog X) (f : Cube n → X) :
    walshEnergy f ≤ halfCubeEnergy f ∧
    halfCubeEnergy f ≤ cubeVariance f ∧
    posHalfCubeEnergy f ≤ cubeVariance f ∧
    laplacianWalshEnergy f ≤ (n : ℝ) ^ 2 * cubeVariance f ∧
    laplacianWalshEnergy f ≤ (n : ℝ) ^ 2 * laplacianEnergy f := by
 have h1 : walshEnergy f ≤ halfCubeEnergy f:=by
  unfold walshEnergy halfCubeEnergy walshCoeffSq;rw [mS];refine sL fun A _ => ?_
  set a:=dist (subsetBarycenter f (posHalf A)) (barycenter f)
  set c:=dist (subsetBarycenter f (negHalf A)) (barycenter f)
  have qq : dist (subsetBarycenter f (posHalf A)) (subsetBarycenter f (negHalf A)) ≤ a+c:=by
   simpa [a,c,dC (barycenter f)] using dT (subsetBarycenter f (posHalf A))
    (barycenter f) (subsetBarycenter f (negHalf A))
  have hsq:=pW dO qq 2;nlinarith only [hsq,qO (a - c)]
 set b:=barycenter f;obtain ⟨H,ng,ip,L,qc,qj,q8⟩:=hL b
 let _ : NormedAddCommGroup H:=ng;let _ : InnerProductSpace ℝ H:=ip
 have hnorm' : ∀ x : X, ‖L x‖ = dist x b:=qc;have hlip' : ∀ x y : X, ‖L x - L y‖ ≤ dist x y:=qj
 have q0 : ∑ x : J n, L (f x)=0:=by
  set w : H:=∑ x : J n, L (f x);obtain ⟨c,qv,q7⟩:=q8 w
  let φ : ℝ → ℝ:=fun t => ∑ x : J n, dist (f x) (c t)^2;have hφ_deriv : HasDerivAt φ
   (∑ x : J n, (-2 * @inner ℝ H _ (L (f x)) w)) 0:=by
   simpa only [φ] using (HasDerivAt.fun_sum (u:=(univ : Finset (J n))) fun x _ => q7 (f x))
  have hφ_min : IsLocalMin φ 0:=E2 fun t => by
   dsimp only [φ];rw [qv];exact P3 hX f (c t)
  have g : ∑ x : J n, (-2 * @inner ℝ H _ (L (f x)) w)=0:=hφ_min.hasDerivAt_eq_zero hφ_deriv
  rw [← mS,← sum_inner] at g;change -2 * @inner ℝ H _ w w=0 at g
  rw [r5] at g;have qr : ‖w‖ = 0:=sq_eq_zero_iff.mp (by linarith [qO ‖w‖])
  exact norm_eq_zero.mp qr
 have qm : (2:ℝ)^n=2*(2:ℝ)^(n - 1):=by
  conv_lhs => rw [← nS hn,pT]
 have q5 : (0:ℝ) < (2:ℝ)^n:=by positivity
 have d : ∀ {A : Finset (Fin n)}, A.Nonempty → ∑ x ∈ posHalf A, L (f x)=((2:ℝ)^(n - 1)) • Pv
   (L ∘ f) A ∧
  ∑ x ∈ negHalf A, L (f x)=-(((2:ℝ)^(n - 1)) • Pv (L ∘ f) A):=by
  intro A _;have q3 : Disjoint (posHalf A) (negHalf A):=dF.mpr fun _ _ h1 h2 => by omega
  have qn : posHalf A ∪ negHalf A=univ:=by
   ext x;simp only [mU,posHalf,negHalf,mF,mV,tA,iff_true];exact Pf A x
  have qg : (∑ x ∈ posHalf A, L (f x))+∑ x ∈ negHalf A, L (f x)=0:=by
   rw [← sU q3,qn,q0]
  have qf : (∑ x ∈ posHalf A, L (f x)) - ∑ x ∈ negHalf A, L (f x) = ((2:ℝ)^n) • Pv (L ∘ f) A:=by
   unfold Pv;rw [K8,M1 q5.ne',K6,← qn,sU q3]
   have hp : ∑ x ∈ posHalf A, (walshChar A x : ℝ) • L (f x)=∑ x ∈ posHalf A, L (f x):=sC
     rfl fun x hx => by
     rw [(mF.mp hx).2, Int.cast_one, K6]
   have qs : ∑ x ∈ negHalf A, (walshChar A x : ℝ) • L (f x)=-∑ x ∈ negHalf A, L (f x):=by
    rw [← sN]; exact sC rfl fun x hx => by
     rw [(mF.mp hx).2, iR, Int.cast_one, neg_one_smul]
   simp only [Function.comp_apply];rw [hp,qs,bE2]
  have z : ∑ x ∈ negHalf A, L (f x)=-∑ x ∈ posHalf A, L (f x):=eq_neg_of_add_eq_zero_right qg
  have qx : (2:ℝ) • ∑ x ∈ posHalf A, L (f x) = (2:ℝ) • (((2:ℝ)^(n - 1)) • Pv (L ∘ f) A):=by
   rw [K7,← sub_neg_eq_add,← z,qf,qm,mul_smul]
  have q2 : ∑ x ∈ posHalf A, L (f x) = ((2:ℝ)^(n - 1)) • Pv (L ∘ f) A:=by
   calc
    ∑ x ∈ posHalf A, L (f x)
    = (1/2:ℝ) • (2:ℝ) • ∑ x ∈ posHalf A, L (f x):=by rw [K8];norm_num
    _ = (1/2:ℝ) • (2:ℝ) • (((2:ℝ) ^ (n - 1)) • Pv (L ∘ f) A):=by rw [qx]
    _ = ((2:ℝ) ^ (n - 1)) • Pv (L ∘ f) A:=by rw [K8];norm_num
  exact ⟨q2,by rw [z,q2]⟩
 have k : ∀ (S : Finset (J n)) (v : H), S.card=2^(n - 1) → ∑ x ∈ S, L (f x)=((2:ℝ)^(n - 1)) • v →
  dist (subsetBarycenter f S) b^2 ≤ ‖v‖ ^ 2:=by
  intro S v hSc hSv
  have ql : Nonempty {y : J n // y ∈ S}:=(cP.mp (by rw [hSc];positivity)).to_subtype
  set q:=subsetBarycenter f S
  have qh:=@P5 X {y : J n // y ∈ S} _ _ _ _ ql hX (fun x => f x.1) b
  have qa : (Fintype.card {y : J n // y ∈ S} : ℝ)=(2:ℝ)^(n - 1):=by
   rw [fY,hSc,nW,nC]
  have j : ∀ h : J n → ℝ, ∑ x : {y : J n // y ∈ S}, h x.1=∑ x ∈ S, h x:=fun h => by
   rw [uA,sT S h]
  change (Fintype.card {y : J n // y ∈ S} : ℝ)*dist b q^2+(∑ x : {y : J n // y ∈ S},
    dist (f x.1) q ^ 2) ≤ ∑ x : {y : J n // y ∈ S}, dist (f x.1) b ^ 2 at qh
  rw [qa,dC b q,j (fun x => dist (f x) q^2),j (fun x => dist (f x) b^2)] at qh
  have q6 : ∀ x ∈ S, dist (f x) b^2 - 2 * @inner ℝ H _ (L (f x)) (L q)+dist q b^2 ≤ dist (f x)
    q^2:=fun x _ => by
   have hl : ‖L (f x) - L q‖ ^ 2 ≤ dist (f x) q^2:=pW (r2 _) (hlip' (f x)
    q) 2; rw [w5, hnorm' (f x), hnorm' q] at hl; exact hl
  have m:=sL q6;simp only [sA, sB, ← mS, ← sum_inner, sK, hSc, nM, nW, nC] at m
  have q4 : (2:ℝ)^n*dist q b^2 ≤ 2 * @inner ℝ H _ (∑ x ∈ S, L (f x)) (L q):=by
   rw [qm];linarith [qh,m]
  rw [hSv,r7] at q4;have qu : @inner ℝ H _ v (L q) ≤ ‖v‖ * dist q b:=by
   rw [← hnorm' q];exact real_inner_le_norm v (L q)
  have q9 : (2:ℝ)^n*dist q b^2 ≤ (2:ℝ)^n*(‖v‖ * dist q b):=by
   have hm:=mL qu (by positivity : (0:ℝ) ≤ 2*(2:ℝ)^(n - 1))
   calc
    (2 : ℝ) ^ n * dist q b ^ 2
    ≤ 2*((2:ℝ)^(n - 1) * @inner ℝ H _ v (L q)):=q4
    _ = (2 * (2:ℝ) ^ (n - 1)) * @inner ℝ H _ v (L q):=by ring
    _ ≤ (2 * (2:ℝ) ^ (n - 1)) * (‖v‖ * dist q b):=hm
    _ = (2:ℝ) ^ n * (‖v‖ * dist q b):=by rw [qm]
  have qt : dist q b^2 ≤ ‖v‖ * dist q b:=mF2 q9 q5
  by_cases qo : dist q b=0
  · rw [qo,zero_pow (by norm_num)];exact qO _
  have s : 0 < dist q b:=t3 dO (nY qo)
  have qk : dist q b ≤ ‖v‖ := le_of_mul_le_mul_right (by linarith) s;exact pW dO qk 2
 have p : ∀ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty), dist (subsetBarycenter f
   (posHalf A)) b^2 ≤ ‖Pv (L ∘ f) A‖ ^ 2 ∧
  dist (subsetBarycenter f (negHalf A)) b^2 ≤ ‖Pv (L ∘ f) A‖ ^ 2:=by
  intro A hAm;have hA : A.Nonempty:=(mF.mp hAm).2;have hc:=Pk hA;have hs:=d hA
  refine ⟨k (posHalf A) (Pv (L ∘ f) A) hc.1 hs.1,?_⟩;have qd : ∑ x ∈ negHalf A, L (f x) =
   ((2:ℝ)^(n - 1)) • (-Pv (L ∘ f) A):=by
   rw [smul_neg,hs.2]
  simpa [norm_neg] using k (negHalf A) (-Pv (L ∘ f) A) hc.2 qd
 have q1 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty),
  ‖Pv (L ∘ f) A‖ ^ 2=cubeVariance f:=by
  have hp:=Px (L ∘ f);have qe : ∑ y : J n, (L ∘ f) y=0:=q0;rw [qe,smul_zero] at hp
  refine hp.trans ?_;unfold cubeVariance;congr 1;exact sC rfl fun x _ => by
   change ‖L (f x) - 0‖ ^ 2=dist (f x) b^2;rw [bZ,hnorm']
 have h2 : halfCubeEnergy f ≤ cubeVariance f:=by
  unfold halfCubeEnergy
  have hs : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty), (dist (subsetBarycenter f
    (posHalf A)) b ^ 2 + dist (subsetBarycenter f (negHalf A)) b ^ 2) ≤ ∑ A ∈ univ.filter (fun A :
    Finset (Fin n) => A.Nonempty), 2*‖Pv (L ∘ f) A‖ ^ 2:=sL fun A hA => by
   linarith [(p A hA).1,(p A hA).2]
  rw [← mS,q1] at hs;linarith
 have h3 : posHalfCubeEnergy f ≤ cubeVariance f:=by
  unfold posHalfCubeEnergy;exact (sL fun A hA => (p A hA).1).trans (t5 q1)
 have h4 : laplacianWalshEnergy f ≤ (n : ℝ)^2*cubeVariance f:=by
  have qb : laplacianWalshEnergy f ≤ (n : ℝ)^2*walshEnergy f:=by
   unfold laplacianWalshEnergy walshEnergy;rw [mS];refine sL fun A _ => ?_
   have qw : (A.card : ℝ) ≤ (n : ℝ):=by
    exact_mod_cast (A.card_le_univ.trans_eq (fN n))
   have qp : 0 ≤ walshCoeffSq f A:=by unfold walshCoeffSq;positivity
   exact mR (pW (Nat.cast_nonneg _) qw 2) qp
  exact qb.trans (mL (h1.trans h2) (qO _))
 have h5 : laplacianWalshEnergy f ≤ (n : ℝ)^2*laplacianEnergy f:=h4.trans
   (mL (cat0_laplacian_poincare hn X hX f).2.1 (qO _))
 exact ⟨h1,h2,h3,h4,h5⟩

/-- Real `m`-dimensional hyperbolic space `ℍ^m` of constant sectional curvature `-1`, realized as
the upper sheet `{x ∈ ℝ^{m+1} : x₀² - ∑_{i=1}^m xᵢ² = 1, x₀ > 0}` of the Lorentz hyperboloid. -/
def HyperbolicSpace (m : ℕ) : Type :=
  {x : Fin (m+1) → ℝ // x 0^2 - (∑ i : Fin m,x i.succ^2)=1 ∧ 0 < x 0}
private def PI {m : ℕ} (x y : HyperbolicSpace m) : ℝ :=
  x.1 0*y.1 0 - ∑ i : Fin m, x.1 i.succ*y.1 i.succ
private noncomputable def PJ (u : ℝ) : ℝ :=
  log (u+sqrt (u^2 - 1))
private theorem PK (x : ℝ) : HasDerivAt cosh (sinh x) x := by
 have q : cosh=fun t : ℝ => (exp t+exp (-t))/2:=funext Real.cosh_eq;rw [q,Real.sinh_eq]
 have h1:=hasDerivAt_exp x
 have h2 : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x:=by simpa using (hasDerivAt_neg x).exp
 simpa [bE2] using (h1.add h2).div_const 2
private theorem PL (x : ℝ) : HasDerivAt sinh (cosh x) x := by
 have k : sinh=fun t : ℝ => (exp t - exp (-t))/2:=funext Real.sinh_eq;rw [k,Real.cosh_eq]
 have h1:=hasDerivAt_exp x
 have h2 : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x:=by simpa using (hasDerivAt_neg x).exp
 simpa [bE2] using (h1.sub h2).div_const 2
private theorem PM {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sinh x := by
 rw [Real.sinh_eq];have h1 : 1 ≤ exp x:=Real.one_le_exp hx
 have h2 : exp (-x) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith);linarith
private theorem PN {x : ℝ} (hx : 0 < x) : 0 < sinh x := by
 rw [Real.sinh_eq];have h1 : 1 < exp x:=Real.one_lt_exp_iff.mpr hx
 have h2 : exp (-x) < 1:=Real.exp_lt_one_iff.mpr (by linarith);linarith
private theorem PO {x y : ℝ} (h : x ≤ y) : sinh x ≤ sinh y := by
 rw [Real.sinh_eq,Real.sinh_eq];have h1 : exp x ≤ exp y:=Real.exp_le_exp.mpr h
 have h2 : exp (-y) ≤ exp (-x):=Real.exp_le_exp.mpr (by linarith);linarith
private theorem PP {x : ℝ} (hx : x ≠ 0) : 1 < cosh x := by
 have hs : sinh x ≠ 0:=by
  rcases lt_or_gt_of_ne hx with h | h
  · have hp:=PN (neg_pos.mpr h);rw [Real.sinh_neg] at hp;linarith
  · exact (PN h).ne'
 have hsq : 0 < sinh x^2:=sq_pos_of_ne_zero hs;have hc:=J4 x
 have hcp:=Real.cosh_pos x;nlinarith only [hsq,hc,hcp]
private theorem PQ {m : ℕ} (x : HyperbolicSpace m) :
    ∑ i : Fin m, x.1 i.succ^2=x.1 0^2 - 1:=by linarith [x.2.1]
private theorem PR {m : ℕ} (x : HyperbolicSpace m) : 1 ≤ x.1 0 := by
 have hnn : 0 ≤ ∑ i : Fin m, x.1 i.succ^2:=sO fun _ _ => qO _;nlinarith only [hnn,x.2.1,x.2.2]
private theorem PS {m : ℕ} (x y : HyperbolicSpace m) : PI x y = PI y x := by
 unfold PI;congr 1
 · ring
 · exact sC rfl fun i _ => mul_comm _ _
private theorem PT {m : ℕ} (x : HyperbolicSpace m) : PI x x = 1 := by
 unfold PI;simpa only [sq] using x.2.1
private theorem PU {m : ℕ} (x y : HyperbolicSpace m) : (∑ i : Fin m, x.1 i.succ * y.1 i.succ) ^ 2 ≤
  (x.1 0^2 - 1)*(y.1 0^2 - 1):=by
 rw [← PQ x,← PQ y];exact sX univ (fun i : Fin m => x.1 i.succ) (fun i : Fin m => y.1 i.succ)
private theorem PV {m : ℕ} (x y : HyperbolicSpace m) : 1 ≤ PI x y := by
 have hcs:=PU x y;have hx1:=PR x;have hy1:=PR y
 have q : 0 ≤ (x.1 0^2 - 1)*(y.1 0^2 - 1):=mO (by nlinarith only [PR x]) (by nlinarith only [PR y])
 have hle : ∑ i : Fin m, x.1 i.succ*y.1 i.succ ≤ x.1 0*y.1 0 - 1:=by
  have k : 0 ≤ x.1 0*y.1 0 - 1:=by nlinarith only [PR x,PR y]
  by_cases hs : ∑ i : Fin m, x.1 i.succ*y.1 i.succ ≤ 0
  · linarith
  have hsq : (∑ i : Fin m,x.1 i.succ*y.1 i.succ)^2 ≤ (x.1 0*y.1 0 - 1)^2:=by
   have j : (x.1 0*y.1 0 - 1)^2 - (x.1 0^2 - 1)*(y.1 0^2 - 1)=(x.1 0 - y.1 0)^2:=by
    ring
   nlinarith [qO (x.1 0 - y.1 0)]
  nlinarith
 unfold PI;linarith
private theorem PW {m : ℕ} (x y : HyperbolicSpace m) : PI x y = 1 ↔ x = y := by
 refine ⟨fun h => ?_,fun h => h ▸ PT x⟩
 have hs : ∑ i : Fin m, x.1 i.succ*y.1 i.succ=x.1 0*y.1 0 - 1:=by unfold PI at h;linarith
 have w:=PU x y;rw [hs] at w;have v : x.1 0=y.1 0:=by nlinarith only [w,qO (x.1 0 - y.1 0)]
 have q : ∑ i : Fin m, (x.1 i.succ - y.1 i.succ)^2=0:=by
  have z : ∑ i : Fin m, (x.1 i.succ - y.1 i.succ)^2=(∑ i : Fin m,x.1 i.succ^2)+(∑ i : Fin
    m, y.1 i.succ ^ 2) -
    2 * ∑ i : Fin m, x.1 i.succ * y.1 i.succ := by
   have : ∀ i : Fin m, (x.1 i.succ - y.1 i.succ)^2=x.1 i.succ^2+y.1 i.succ^2 - 2*(x.1
     i.succ*y.1 i.succ):=fun _ => by
    ring
   simp_rw [this,sB,sA,← mS]
  rw [z,PQ x,PQ y,hs,v];ring
 have hi : ∀ i : Fin m, x.1 i.succ=y.1 i.succ:=fun i => by
  have h0:=(Finset.sum_eq_zero_iff_of_nonneg fun j _ => qO (x.1 j.succ - y.1 j.succ)).mp q
   i (mV i);nlinarith only [h0]
 apply xS;ext k;exact Fin.cases v hi k
private theorem PX {u : ℝ} (hu : 1 ≤ u) : exp (PJ u) = u + sqrt (u ^ 2 - 1) ∧ exp (-PJ u) = u - sqrt
  (u^2 - 1):=by
 have d : 0 ≤ u^2 - 1:=by nlinarith only [hu]
 have b : 0 < u+sqrt (u^2 - 1):=by linarith [qN (u^2 - 1)]
 have c : exp (PJ u)=u+sqrt (u^2 - 1):=exp_log b
 have w : (u+sqrt (u^2 - 1))*(u - sqrt (u^2 - 1))=1:=by nlinarith only [sQ d]
 have g : exp (-PJ u)=u - sqrt (u^2 - 1):=by rw [exp_neg,c,inv_eq_of_mul_eq_one_right w]
 exact ⟨c,g⟩
private theorem PY {u : ℝ} (hu : 1 ≤ u) : cosh (PJ u) = u ∧ sinh (PJ u) = sqrt (u ^ 2 - 1) := by
 obtain ⟨k,q⟩:=PX hu;exact ⟨by rw [Real.cosh_eq,k,q];ring,by rw [Real.sinh_eq,k,q];ring⟩
private theorem PZ {u : ℝ} (hu : 1 ≤ u) : 0 ≤ PJ u :=
  log_nonneg (by linarith [qN (u^2 - 1)])
private theorem Q0 {r : ℝ} (hr : 0 ≤ r) : PJ (cosh r) = r := by
 unfold PJ;have j : cosh r^2 - 1=sinh r^2:=by linarith [J4 r]
 rw [j,sqrt_sq (PM hr),Real.cosh_add_sinh,log_exp]
private theorem Q1 {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : PJ u ≤ PJ v := by
 unfold PJ;refine Real.log_le_log (by linarith [qN (u^2 - 1)]) ?_
 have hs : sqrt (u^2 - 1) ≤ sqrt (v^2 - 1):=qL (by nlinarith only [hu,huv]);linarith
private def Q2 (m : ℕ) : HyperbolicSpace m :=
  ⟨Fin.cases 1 (fun _ => 0),by simp,zL⟩
private noncomputable def Q3 {m : ℕ} (b : HyperbolicSpace m) (s : ℝ)
    (x : HyperbolicSpace m) : Fin (m + 1) → ℝ :=
  let ip:=∑ i : Fin m, b.1 i.succ*x.1 i.succ
  Fin.cases (b.1 0*x.1 0+s*ip)
    (fun i => x.1 i.succ + (s * x.1 0 + ip/(b.1 0 + 1)) * b.1 i.succ)
private theorem Q4 {m : ℕ} (b : HyperbolicSpace m) {s : ℝ} (hs : s ^ 2 = 1)
    (x y : HyperbolicSpace m) :
    let u:=Q3 b s x;let v:=Q3 b s y
    u 0 * v 0 - (∑ i : Fin m,u i.succ * v i.succ) = PI x y := by
 intro u v;set px:=∑ i : Fin m, b.1 i.succ*x.1 i.succ
 set py:=∑ i : Fin m, b.1 i.succ*y.1 i.succ;set ax:=s*x.1 0+px/(b.1 0+1)
 set ay:=s*y.1 0+py/(b.1 0+1)
 have q : ∑ i : Fin m, u i.succ*v i.succ=(∑ i : Fin m,x.1 i.succ*y.1 i.succ)+ax*py+ay * px +
   ax*ay*(b.1 0^2 - 1):=by
  have w : ∀ i : Fin m, u i.succ*v i.succ=x.1 i.succ*y.1 i.succ+ax*(b.1 i.succ*y.1
    i.succ)+ay*(b.1 i.succ*x.1 i.succ)+ax*ay*b.1 i.succ^2:=fun i => by
   simp only [u,v,Q3,Fin.cases_succ];ring
  simp_rw [w,sA,← mS];rw [PQ b]
 have z : u 0=b.1 0*x.1 0+s*px:=rfl;have j : v 0=b.1 0*y.1 0+s*py:=rfl
 have c : b.1 0+1 ≠ 0:=by linarith [b.2.2]
 rw [z,j,q];unfold PI;dsimp only [ax,ay]
 have k : (b.1 0*x.1 0+s*px)*(b.1 0*y.1 0+s*py) - ((s*x.1 0+px/(b.1 0+1))*py
   + (s*y.1 0+py/(b.1 0+1))*px+(s*x.1 0+px/(b.1 0+1))*(s*y.1 0+py/(b.1 0
   + 1))*(b.1 0^2 - 1)) =
  x.1 0*y.1 0:=by
  field_simp [c];linear_combination ((1 - b.1 0^2)*(b.1 0+1)^2*x.1 0*y.1 0+(b.1 0 + 1)^2*px*py)*hs
 linarith
private noncomputable def Q5 {m : ℕ} (b : HyperbolicSpace m) {s : ℝ} (hs : s ^ 2 = 1)
    (x : HyperbolicSpace m) : HyperbolicSpace m :=
  ⟨Q3 b s x, by
    have hl:=Q4 b hs x x;simp only [sq];rw [PT] at hl;refine ⟨hl,?_⟩;have hcs:=PU b x
    have hb1:=PR b;have hx1:=PR x
    have hprod_lt : (s * ∑ i : Fin m,b.1 i.succ * x.1 i.succ) ^ 2 < (b.1 0 * x.1 0) ^ 2:=by
      rw [mW, hs, oM]; nlinarith only [hcs,hb1,hx1]
    have hbx_pos : 0 < b.1 0*x.1 0:=mP b.2.2 x.2.2
    change 0 < b.1 0 * x.1 0 + s * ∑ i : Fin m, b.1 i.succ * x.1 i.succ
    nlinarith only [hprod_lt,hbx_pos]⟩
private theorem Q6 {m : ℕ} (b : HyperbolicSpace m) (x : HyperbolicSpace m) : Q5 b (s := -1)
  (by norm_num) (Q5 b (s:=1) (by norm_num) x)=x ∧ Q5 b (s:=1) (by norm_num) (Q5 b (s:=-1)
  (by norm_num) x)=x ∧ Q5 b (s:=-1) (by norm_num) b=Q2 m ∧ Q5 b (s:=1) (by norm_num) (Q2 m)
  = b:=by
 have q : ∀ (s : ℝ) (hs : s^2=1) (hns : (-s)^2=1), Q5 b (s:=-s) hns (Q5 b (s:=s) hs x) =
   x:=fun s hs hns => by
  set y:=Q5 b hs x;set px:=∑ i : Fin m, b.1 i.succ*x.1 i.succ
  have w : ∑ i : Fin m, b.1 i.succ*y.1 i.succ=s*(b.1 0^2 - 1)*x.1 0+b.1 0*px:=by
   have c : ∀ i : Fin m, b.1 i.succ*y.1 i.succ=b.1 i.succ*x.1 i.succ+(s*x.1 0+px/(b.1
     0+1))*b.1 i.succ^2:=fun i => by
    simp only [y, Q5, Q3, Fin.cases_succ]; ring
   simp_rw [c,sA,← mS,PQ b];have z : b.1 0+1 ≠ 0:=by linarith [b.2.2]
   field_simp [z];ring
  have v : y.1 0=b.1 0*x.1 0+s*px:=rfl;have z : b.1 0+1 ≠ 0:=by linarith [b.2.2]
  apply xS;ext k;cases k using Fin.cases with
  | zero =>
   change b.1 0*y.1 0 + -s*(∑ i : Fin m,b.1 i.succ*y.1 i.succ)=x.1 0;rw [v,w]
   linear_combination ((1 - b.1 0^2)*x.1 0)*hs
  | succ i =>
   change y.1 i.succ+(-s*y.1 0+(∑ j : Fin m,b.1 j.succ*y.1 j.succ)/(b.1 0+1))*b.1
     i.succ = x.1 i.succ
   have u : y.1 i.succ=x.1 i.succ+(s*x.1 0+px/(b.1 0+1))*b.1 i.succ:=rfl
   rw [u,v,w];field_simp [z];linear_combination (-px*(b.1 0+1)*b.1 i.succ)*hs
 refine ⟨q 1 (by norm_num) (by norm_num),?_,?_,?_⟩
 · simpa using q (-1) (by norm_num) (by norm_num)
 · apply xS;ext k;cases k using Fin.cases with
   | zero =>
    change b.1 0 * b.1 0 + -1 * (∑ i : Fin m,b.1 i.succ * b.1 i.succ) = 1
    have h1 : b.1 0*b.1 0=b.1 0^2:=(sq _).symm;have h2 : (∑ i : Fin m, b.1 i.succ*b.1
     i.succ)=∑ i : Fin m, b.1 i.succ^2:=sC rfl fun _ _ => (sq _).symm;linarith [b.2.1]
   | succ i =>
    change b.1 i.succ + (-1 * b.1 0 + (∑ j : Fin m,b.1 j.succ * b.1 j.succ)/(b.1 0 + 1)) * b.1
     i.succ = 0; simp only [← sq, PQ b]
    have z : b.1 0+1 ≠ 0:=by linarith [b.2.2]
    field_simp [z]; ring
 · apply xS;ext k;cases k using Fin.cases <;> simp [Q5,Q3,Q2]

/-- The Riemannian hyperbolic metric `d(x, y) = arccosh(x₀ y₀ - ∑_{i=1}^m xᵢ yᵢ)` on `ℍ^m`. -/
noncomputable instance instMetricSpaceHyperbolicSpace (m : ℕ) :
    MetricSpace (HyperbolicSpace m) where
  dist x y :=
    Real.log ((x.1 0 * y.1 0 - ∑ i : Fin m,x.1 i.succ * y.1 i.succ) +
      Real.sqrt ((x.1 0 * y.1 0 - ∑ i : Fin m,x.1 i.succ * y.1 i.succ) ^ 2 - 1))
  dist_self x := by
   change PJ (PI x x)=0;simp [PT,PJ]
  dist_comm x y := by
   change PJ (PI x y)=PJ (PI y x);rw [PS]
  dist_triangle x y z := by
   change PJ (PI x z) ≤ PJ (PI x y)+PJ (PI y z);let x':=Q5 y (s:=-1) (by norm_num) x
   let z':=Q5 y (s:=-1) (by norm_num) z;have n : PI x' z'=PI x z:=Q4 y (by norm_num) x z
   have p : PI x' (Q2 m)=PI x y:=by
    rw [← (Q6 y y).2.2.1];exact Q4 y (s:=-1) (by norm_num) x y
   have g : PI (Q2 m) z'=PI y z:=by
    rw [← (Q6 y y).2.2.1];exact Q4 y (s:=-1) (by norm_num) y z
   rw [← n,← p,← g];set k:=PJ (PI x' (Q2 m));set q:=PJ (PI (Q2 m) z')
   have w : PI x' (Q2 m)=x'.1 0:=by simp [PI,Q2]
   have v : PI (Q2 m) z'=z'.1 0:=by simp [PI,Q2]
   have d:=PY (PV x' (Q2 m));have c:=PY (PV (Q2 m) z');have b : 0 ≤ k:=PZ (PV x' (Q2 m))
   have u : 0 ≤ q:=PZ (PV (Q2 m) z');have hcs:=PU x' z'
   have q1 : -(∑ i : Fin m,x'.1 i.succ*z'.1 i.succ) ≤ sinh k*sinh q:=by
    have q0 : sinh k=sqrt (x'.1 0^2 - 1):=by simpa [k,w] using d.2
    have t : sinh q=sqrt (z'.1 0^2 - 1):=by simpa [q,v] using c.2
    have hsr : 0 ≤ sinh k*sinh q:=mO (PM b) (PM u)
    have hsq : (sinh k * sinh q) ^ 2 = (x'.1 0 ^ 2 - 1) * (z'.1 0 ^ 2 - 1):=by
     rw [q0, t, mW, sQ (by nlinarith only [PR x']), sQ (by nlinarith only [PR z'])]
    nlinarith
   have j : PI x' z' ≤ cosh (k+q):=by
    rw [Real.cosh_add, show cosh k = x'.1 0 by simpa [k, w] using d.1, show cosh q = z'.1 0
     by simpa [q, v] using c.1]; unfold PI; linarith
   exact (Q1 (PV x' z') j).trans_eq (Q0 (aD b u))
  eq_of_dist_eq_zero {x y} h := by
   have hc:=(PY (PV x y)).1;have h' : PJ (PI x y)=0:=h;rw [h',Real.cosh_zero] at hc
   exact (PW x y).mp hc.symm

instance instNonemptyHyperbolicSpace (m : ℕ) : Nonempty (HyperbolicSpace m) := ⟨Q2 m⟩

instance instCompleteSpaceHyperbolicSpace (m : ℕ) : CompleteSpace (HyperbolicSpace m) := by
 refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_;obtain ⟨z,qb⟩:=rC.mp hu 1 zL
 let B : ℝ:=Finset.sup' (insert z (Finset.range (z+1))) (Finset.insert_nonempty _ _)
  (fun k => dist (u k) (Q2 m))+1
 have qc : 0 ≤ B:=by
  have h0 : 0 ≤ dist (u z) (Q2 m):=dO;have q6 : dist (u z) (Q2 m) ≤ Finset.sup' (insert
   z (Finset.range (z + 1))) (Finset.insert_nonempty _ _) (fun k => dist (u k) (Q2 m)) :=
   Finset.le_sup' (fun k => dist (u k) (Q2 m)) (Finset.mem_insert_self z _);linarith
 have qk : ∀ n : ℕ, dist (u n) (Q2 m) ≤ B:=fun n => by
  by_cases hn : n ≤ z
  · have hm : n ∈ insert z (Finset.range (z+1)):=Finset.mem_insert_of_mem (Finset.mem_range.mpr
     (by omega));have q6:=Finset.le_sup' (fun k => dist (u k) (Q2 m)) hm
    dsimp only [B]; linarith
  · have hd:=(qb n (by omega) z lR).le;have htr:=dT (u n) (u z) (Q2 m)
    have q6:=Finset.le_sup' (s:=insert z (Finset.range (z+1))) (fun k => dist (u k) (Q2 m))
     (Finset.mem_insert_self z _); dsimp only [B]; linarith
 have d : ∀ a b : ℝ, 0 ≤ a → a ≤ B → 0 ≤ b → b ≤ B →
  |cosh a - cosh b| ≤ sinh B*|a - b| := by
  have qa : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ B →
   |cosh b - cosh a| ≤ sinh B*|b - a| := fun a b ha hab hbB => by
   obtain ⟨c,hc,qe⟩:=exists_hasDerivAt_eq_slope cosh sinh hab
     (Real.continuous_cosh.continuousOn) (fun t _ => PK t)
   have qn : 0 ≤ sinh c:=PM (by linarith [hc.1])
   have q6 : sinh c ≤ sinh B:=PO (by linarith [hc.2])
   have qh : cosh b - cosh a=sinh c*(b - a):=by rw [qe,div_mul_cancel₀ _ (by linarith)]
   rw [qh,aT,aG qn];exact mR q6 (aO _)
  intro a b ha haB hb hbB;rcases lt_trichotomy a b with h | rfl | h
  · rw [M5,M5 a b];exact qa a b ha h hbB
  · simp
  · exact qa b a hb h haB
 have g : ∀ n : ℕ, (u n).1 0=cosh (dist (u n) (Q2 m)):=fun n => by
  have hc : cosh (dist (u n) (Q2 m))=PI (u n) (Q2 m):=(PY (PV (u n) (Q2 m))).1
  have hl : PI (u n) (Q2 m)=(u n).1 0:=by simp [PI,Q2]
  linarith
 have v : ∀ k : Fin (m+1), CauchySeq (fun n => (u n).1 k):=fun k => by
  rw [rC];intro ε hε
  have hδ_pos : 0 < min 1 (ε ^ 2/(4*(sinh B^2+sinh 1+1))):=by
   refine lt_min zL (vP (sq_pos_of_pos hε) ?_);have : 0 ≤ sinh 1:=PM z1;positivity
  set δ := min 1 (ε ^ 2/(4*(sinh B^2+sinh 1+1)))
  obtain ⟨N,hN⟩:=rC.mp hu δ hδ_pos;refine ⟨N,fun p hp q hq => ?_⟩
  have hd : dist (u p) (u q) < δ := hN p hp q hq
  have hd1 : dist (u p) (u q) ≤ 1:=hd.le.trans (lM _ _)
  have q1 : |(u p).1 0 - (u q).1 0| ≤ sinh B*dist (u p) (u q):=by
   rw [g p,g q];refine (d _ _ dO (qk p) dO (qk q)).trans ?_
   exact mL (abs_dist_sub_le (u p) (u q) (Q2 m)) (PM qc)
  have q5 : PI (u p) (u q) - 1 ≤ sinh 1*dist (u p) (u q):=by
   have hc : cosh (dist (u p) (u q))=PI (u p) (u q):=(PY (PV (u p) (u q))).1;rw [← hc]
   by_cases h0 : dist (u p) (u q)=0
   · simp [h0]
   have q9 : 0 < dist (u p) (u q):=t3 dO (nY h0);obtain ⟨c,qq,qe⟩ :=
    exists_hasDerivAt_eq_slope cosh sinh q9 Real.continuous_cosh.continuousOn (fun t _ => PK t)
   have qh : cosh (dist (u p) (u q)) - 1=sinh c*dist (u p) (u q):=by
    have h1 : cosh (dist (u p) (u q)) - cosh 0 = sinh c * dist (u p) (u q):=by
     rw [qe, bZ, div_mul_cancel₀ _ q9.ne']
    simpa using h1
   rw [qh];exact mR (PO (by linarith [qq.2])) dO
  have qd : ((u p).1 0 - (u q).1 0)^2+(∑ i : Fin m, ((u p).1 i.succ - (u q).1 i.succ)^2) =
   2*((u p).1 0 - (u q).1 0)^2+2*(PI (u p) (u q) - 1):=by
   have qg : ∑ i : Fin m, ((u p).1 i.succ - (u q).1 i.succ)^2=(∑ i : Fin m, (u p).1 i.succ^2)
     + (∑ i : Fin m, (u q).1 i.succ ^ 2) -
     2 * ∑ i : Fin m, (u p).1 i.succ * (u q).1 i.succ := by
    have : ∀ i : Fin m, ((u p).1 i.succ - (u q).1 i.succ) ^ 2 = (u p).1 i.succ ^ 2 + (u q).1 i.succ
      ^ 2 - 2*((u p).1 i.succ*(u q).1 i.succ):=fun _ => by
     ring
    simp_rw [this, sB, sA, ← mS]
   rw [qg,PQ (u p),PQ (u q)];unfold PI;ring
  have q7 : ((u p).1 k - (u q).1 k)^2 ≤
   ((u p).1 0 - (u q).1 0)^2+∑ i : Fin m, ((u p).1 i.succ - (u q).1 i.succ)^2:=by
   cases k using Fin.cases with
   | zero =>
    have hnn : 0 ≤ ∑ i : Fin m, ((u p).1 i.succ - (u q).1 i.succ)^2:=sO fun i _ =>
     qO _; linarith
   | succ j =>
    let q3 : Fin m → ℝ:=fun i => ((u p).1 i.succ - (u q).1 i.succ)^2
    have q6 : q3 j ≤ ∑ i : Fin m, q3 i:=Finset.single_le_sum (fun i _ => qO ((u p).1 i.succ
      - (u q).1 i.succ)) (mV j); dsimp only [q3] at q6
    linarith [qO ((u p).1 0 - (u q).1 0)]
  have ql : ((u p).1 0 - (u q).1 0)^2 ≤ sinh B^2*dist (u p) (u q):=by
   have h1 : ((u p).1 0 - (u q).1 0)^2 ≤ (sinh B*dist (u p) (u q))^2:=by
    rw [← qA ((u p).1 0 - (u q).1 0)]; exact pW (aO _) q1 2
   have h2 : dist (u p) (u q)^2 ≤ dist (u p) (u q):=by
    have : 0 ≤ dist (u p) (u q):=dO;nlinarith
   nlinarith only [h1,h2,qO (sinh B)]
  have qf : ((u p).1 k - (u q).1 k)^2 < ε ^ 2:=by
   have qj : 0 < sinh B^2+sinh 1+1:=by have : 0 ≤ sinh 1:=PM z1;positivity
   have hδ_le : δ ≤ ε ^ 2/(4*(sinh B^2+sinh 1+1)):=rM _ _
   have qp : 2*(sinh B^2+sinh 1)*dist (u p) (u q) < 4 * (sinh B ^ 2 + sinh 1 + 1) * δ:=by
    have : 0 ≤ sinh 1:=PM z1;nlinarith [dO (x:=u p) (y:=u q)]
   have qo : 4*(sinh B^2+sinh 1+1) * δ ≤ ε ^ 2:=by
    have:=mL hδ_le (by positivity :
     0 ≤ 4 * (sinh B ^ 2 + sinh 1 + 1))
    rwa [dV _ (by positivity)] at this
   linarith
  rw [Real.dist_eq];have qr : |(u p).1 k - (u q).1 k| ^ 2 < ε ^ 2:=by rwa [qA]
  nlinarith [aO ((u p).1 k - (u q).1 k)]
 choose w hw using fun k => cauchySeq_tendsto_of_complete (v k)
 have q8 : w 0^2 - (∑ i : Fin m,w i.succ^2)=1:=by
  have ht : Filter.Tendsto (fun n => (u n).1 0^2 - ∑ i : Fin m, (u n).1 i.succ^2) Filter.atTop
    (nhds (w 0^2 - ∑ i : Fin m,w i.succ^2)):=((hw 0).pow 2).sub (tendsto_finsetSum _ fun i _
    => (hw i.succ).pow 2); have q4 : (fun n => (u n).1 0 ^ 2 - ∑ i : Fin m, (u n).1 i.succ ^ 2) =
    fun _ => 1:=funext fun n => (u n).2.1;rw [q4] at ht
  exact tendsto_nhds_unique ht E1
 have qm : 0 < w 0:=by
  have hge : 1 ≤ w 0:=ge_of_tendsto (hw 0) (E2 fun n => PR (u n));linarith
 let p : HyperbolicSpace m:=⟨w,q8,qm⟩;refine ⟨p,?_⟩;rw [rD];intro ε hε
 have q0 : Filter.Tendsto (fun n => PI (u n) p) Filter.atTop (nhds 1):=by
  have h1 : PI p p=1:=PT p;rw [← h1];exact ((hw 0).mul E1).sub
   (tendsto_finsetSum _ fun i _ => (hw i.succ).mul E1)
 have q2 : Filter.Tendsto (fun n => PJ (PI (u n) p)) Filter.atTop
  (nhds (PJ 1)):=by
  have hc : ContinuousAt PJ 1:=by
   unfold PJ;refine ContinuousAt.log ?_ (by norm_num)
   exact continuousAt_id.add (((continuous_id.pow 2).sub continuous_const).sqrt.continuousAt)
  exact hc.tendsto.comp q0
 have qs : PJ 1=0:=by simp [PJ]
 rw [qs] at q2;obtain ⟨N,hN⟩:=rD.mp q2 ε hε;refine ⟨N,fun n hn => ?_⟩
 have h:=hN n hn;rw [Real.dist_eq,bZ,aG (PZ (PV (u n) p))] at h;exact h
private theorem Q7 {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : cosh (sqrt
  ((1 - t)*a+t*b)) ≤ (1 - t)*cosh (sqrt a)+t*cosh (sqrt b):=by
 have m : ∀ s : ℝ, 0 ≤ s → 0 ≤ s*cosh s - sinh s:=fun s hs => by
  by_cases qb : s=0
  · simp [qb]
  have qa : 0 < s:=t3 hs (nY qb);let g : ℝ → ℝ:=fun x => x*cosh x - sinh x
  have qg : ∀ x : ℝ, HasDerivAt g (x*sinh x) x:=fun x => by
   have h1 : HasDerivAt (fun y => y*cosh y) (1*cosh x+x*sinh x) x:=(N0 x).mul
    (PK x);have h2:=h1.fun_sub (PL x);simpa using h2
  obtain ⟨c,hc,q6⟩:=exists_hasDerivAt_eq_slope g (fun x => x*sinh x) qa (fun x _ => (qg
    x).continuousAt.continuousWithinAt) (fun x _ => qg x)
  have qo : 0 ≤ c*sinh c:=mO hc.1.le (PM hc.1.le);have ql : g 0=0:=by simp [g]
  have qd : g s=c*sinh c*s:=by
   have:=q6;rw [ql,bZ,bZ] at this;rw [this,div_mul_cancel₀ _ qa.ne']
  change 0 ≤ g s;rw [qd];exact mO qo qa.le
 have d : ∀ {r s : ℝ}, 0 < r → r ≤ s → sinh r/r ≤ sinh s/s:=by
  intro r s hr hrs;rcases eL hrs with rfl | hlt
  · exact lR
  let q : ℝ → ℝ:=fun x => sinh x/x
  have qe : ∀ x : ℝ, x ≠ 0 → HasDerivAt q ((x*cosh x - sinh x)/x^2) x:=fun x hx => by
    simpa [q, mul_comm] using (PL x).fun_div (N0 x) hx
  obtain ⟨c,hc,q6⟩:=exists_hasDerivAt_eq_slope q (fun x => (x*cosh x - sinh x)/x^2) hlt
   (fun x hx => (qe x (by linarith [hx.1])).continuousAt.continuousWithinAt) (fun x hx => qe x
   (by linarith [hx.1]))
  have q7 : 0 < c:=by linarith [hc.1]
  have hnn : 0 ≤ (c*cosh c - sinh c)/c^2:=div_nonneg (m c q7.le) (qO c)
  have qd : q s - q r=((c*cosh c - sinh c)/c^2)*(s - r):=by
   rw [q6,div_mul_cancel₀ _ (by linarith)]
  change q r ≤ q s;nlinarith
 let k : ℝ → ℝ:=fun u => cosh (sqrt u);let φ' : ℝ → ℝ:=fun u => sinh (sqrt u)/(2*sqrt u)
 have hdφ : ∀ u : ℝ, 0 < u → HasDerivAt k (φ' u) u:=fun u hu => by
  have h : HasDerivAt k (sinh (sqrt u)*(1/(2*sqrt u))) u:=(PK (sqrt u)).comp u
   (hasDerivAt_sqrt hu.ne');exact h.congr_deriv (by dsimp only [φ'];ring)
 have hcφ : Continuous k:=Real.continuous_cosh.comp continuous_sqrt
 have q8 : ∀ u v s : ℝ, 0 ≤ u → u < v → 0 < s → s < 1 → k ((1 - s)*u+s*v) ≤ (1 - s)*k u+s*k v:=by
  intro u v s hu huv qb hs1;set w:=(1 - s)*u+s*v
  have qj : u < w:=by dsimp only [w];nlinarith only [huv,qb]
  have qh : w < v:=by dsimp only [w];nlinarith only [huv,hs1]
  obtain ⟨j,q3,q5⟩:=exists_hasDerivAt_eq_slope k φ' qj hcφ.continuousOn (fun x hx => hdφ x
   (by linarith [hx.1]));obtain ⟨z,q9,q4⟩:=exists_hasDerivAt_eq_slope k φ' qh hcφ.continuousOn
   (fun x hx => hdφ x (by linarith [hx.1]))
  have q1 : 0 < j:=by linarith [q3.1]
  have qc : j ≤ z:=by linarith [q3.2,q9.1]
  have hle' : φ' j ≤ φ' z:=by
   have hm:=d (qP.mpr q1) (qL qc);dsimp only [φ']
   have h1 : sinh (sqrt j)/(2*sqrt j)=(1/2:ℝ)*(sinh (sqrt j)/sqrt j):=by ring
   have h2 : sinh (sqrt z)/(2*sqrt z)=(1/2:ℝ)*(sinh (sqrt z)/sqrt z):=by ring
   linarith
  have qn : k w - k u = φ' j*(s*(v - u)):=by
   have : w - u=s*(v - u):=by dsimp only [w];ring
   rw [← this,q5,div_mul_cancel₀ _ (by linarith)]
  have qm : k v - k w = φ' z*((1 - s)*(v - u)):=by
   have : v - w=(1 - s)*(v - u):=by dsimp only [w];ring
   rw [← this,q4,div_mul_cancel₀ _ (by linarith)]
  have qf : (1 - s)*k u+s*k v - k w = s*(1 - s)*(v - u)*(φ' z - φ' j):=by
   have : (1 - s)*k u+s*k v - k w=s*(k v - k w) - (1 - s)*(k w - k u):=by ring
   rw [this,qn,qm];ring
  have qk : 0 ≤ s*(1 - s)*(v - u)*(φ' z - φ' j):=mO (by positivity) (by linarith);linarith
 rcases eL ht0 with rfl | ht0'
 · simp
 rcases eL ht1 with rfl | ht1'
 · simp
 rcases lt_trichotomy a b with hab | rfl | hba
 · exact q8 a b t ha hab ht0' ht1'
 · change k ((1 - t)*a+t*a) ≤ (1 - t)*k a+t*k a
   have h1 : (1 - t)*a+t*a=a:=by ring
   rw [h1];linarith
 · have h:=q8 b a (1 - t) hb hba (by linarith) (by linarith)
   have qq : (1 - (1 - t))*b+(1 - t)*a=(1 - t)*a+t*b:=by ring
   have qp : (1 - (1 - t))*k b+(1 - t)*k a=(1 - t)*k a+t*k b:=by ring
   rw [qq,qp] at h;exact h
private noncomputable def Q8 {m : ℕ} (x : HyperbolicSpace m) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m =>
    let r:=dist x (Q2 m)
    (if r = 0 then 1 else r/sinh r) * x.1 i.succ
private theorem Q9 (m : ℕ) : (∀ x : HyperbolicSpace m, ‖Q8 x‖ = dist x (Q2 m)) ∧ (∀ x y :
  HyperbolicSpace m, ‖Q8 x - Q8 y‖ ≤ dist x y):=by
 have q1 : ∀ x : HyperbolicSpace m, cosh (dist x (Q2 m))=x.1 0 ∧ sinh (dist x (Q2 m))=sqrt (x.1
   0^2 - 1):=fun x => by
  have hc:=PY (PV x (Q2 m));have hl : PI x (Q2 m)=x.1 0:=by simp [PI,Q2]
  exact ⟨hl ▸ hc.1,hl ▸ hc.2⟩
 have w : ∀ x : HyperbolicSpace m, ‖Q8 x‖ ^ 2=dist x (Q2 m)^2:=by
  intro x;rw [EuclideanSpace.norm_eq,sQ (sO fun _ _ => qO _)];set r:=dist x (Q2 m)
  by_cases hr : r=0
  · have hx : x=Q2 m:=dist_eq_zero.mp hr;subst hx;simp [Q8,Q2,hr]
  · have p : 0 < r:=t3 dO (nY hr);have qa : 0 < sinh r:=PN p
    have q0 : ∀ i : Fin m, ‖(Q8 x).ofLp i‖ ^ 2=(r/sinh r)^2*x.1 i.succ^2:=fun i => by
     simp only [Q8, J2, qA]
     change ((if r = 0 then 1 else r/sinh r) * x.1 i.succ) ^ 2 = _; rw [iG hr, mW]
    simp_rw [q0, ← mS, PQ x]
    have q4 : sinh r^2=x.1 0^2 - 1:=by rw [(q1 x).2, sQ (by nlinarith only [PR x])]
    rw [← q4]; field_simp [qa.ne']
 have j : ∀ x : HyperbolicSpace m, ‖Q8 x‖ = dist x (Q2 m):=fun x => (sq_eq_sq₀ (r2 _)
  dO).mp (w x);refine ⟨j,fun x y => ?_⟩;set k:=dist x (Q2 m);set q:=dist y (Q2 m)
 by_cases q6 : k=0
 · have hx : x=Q2 m:=dist_eq_zero.mp q6;subst hx
   have h0 : Q8 (Q2 m)=0:=norm_eq_zero.mp (by rw [j,dS]);rw [h0,zB,norm_neg,j,dC]
 by_cases q5 : q=0
 · have hy : y=Q2 m:=dist_eq_zero.mp q5;subst hy
   have h0 : Q8 (Q2 m)=0:=norm_eq_zero.mp (by rw [j,dS]);rw [h0,bZ,j]
 have g : 0 < k:=t3 dO (nY q6);have d : 0 < q:=t3 dO (nY q5);have v : 0 < sinh k:=PN g
 have z : 0 < sinh q:=PN d;set ip:=∑ i : Fin m, x.1 i.succ*y.1 i.succ
 set c:=ip/(sinh k*sinh q);have b : -1 ≤ c ∧ c ≤ 1:=by
  have q7:=PU x y;have q4 : (sinh k*sinh q)^2=(x.1 0^2 - 1)*(y.1 0^2 - 1):=by
   rw [mW, (q1 x).2, (q1 y).2, sQ (by nlinarith only [PR x]), sQ (by nlinarith only [PR y])]
  have hsq : c^2 ≤ 1:=by
   dsimp only [c];rw [div_pow,q4];exact (div_le_one (by rw [← q4];positivity)).mpr q7
  exact ⟨by nlinarith only [hsq],by nlinarith only [hsq]⟩
 have s : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (Q8 x) (Q8 y) = c*k*q:=by
  rw [PiLp.inner_apply]
  have qb : ∀ i : Fin m, @inner ℝ ℝ _ ((Q8 x).ofLp i) ((Q8 y).ofLp i)=(k/sinh k)*(q/sinh q)
    * (x.1 i.succ*y.1 i.succ):=fun i => by
   change ((if q=0 then 1 else q/sinh q)*y.1 i.succ)*((if k=0 then 1 else k/sinh k) *
    x.1 i.succ) = _; rw [iG q6, iG q5]; ring
  simp_rw [qb,← mS];change (k/sinh k)*(q/sinh q)*ip=c*k*q
  dsimp only [c];field_simp [v.ne',z.ne']
 have u : ‖Q8 x - Q8 y‖ ^ 2=k^2+q^2 - 2*(c*k*q):=by
  rw [w5,j x,j y,s];dsimp only [k,q];ring
 set t:=(1+c)/2;have q9 : 0 ≤ t:=by dsimp only [t];linarith [b.1]
 have q8 : t ≤ 1:=by dsimp only [t];linarith [b.2]
 have n:=Q7 (qO (k+q)) (qO (k - q)) q9 q8
 have q3 : (1 - t)*(k+q)^2+t*(k - q)^2 = ‖Q8 x - Q8 y‖ ^ 2:=by
  rw [u];dsimp only [t];ring
 have q2 : (1 - t)*cosh (sqrt ((k+q)^2)) + t*cosh (sqrt ((k - q)^2))=PI x y:=by
  rw [sqrt_sq (by positivity),Real.sqrt_sq_eq_abs,Real.cosh_abs,Real.cosh_add,Real.cosh_sub]
  have qe : cosh k=x.1 0:=(q1 x).1;have qd : cosh q=y.1 0:=(q1 y).1
  have qc : c*(sinh k*sinh q)=ip:=div_mul_cancel₀ ip (mP v z).ne'
  dsimp only [t];unfold PI;rw [qe,qd];linarith [qc]
 rw [q3,sqrt_sq (r2 _),q2] at n;have qf : 1 ≤ cosh ‖Q8 x - Q8 y‖ := by
  have q7:=J4 ‖Q8 x - Q8 y‖;have hcp:=Real.cosh_pos ‖Q8 x - Q8 y‖
  nlinarith only [q7,hcp,qO (sinh ‖Q8 x - Q8 y‖)]
 have h1:=Q1 qf n;rwa [Q0 (r2 _)] at h1
private theorem Qa (m : ℕ) : HasHilbertLog (HyperbolicSpace m) := by
 obtain ⟨q1,qm⟩:=Q9 m;intro b
 let B : HyperbolicSpace m → HyperbolicSpace m:=Q5 b (s:=-1) (by norm_num)
 let q0 : HyperbolicSpace m → HyperbolicSpace m:=Q5 b (s:=1) (by norm_num);have p : ∀ x y :
   HyperbolicSpace m, dist (B x) (B y)=dist x y:=fun x y => gA PJ (Q4 b (by norm_num) x y)
 have d : ∀ x y : HyperbolicSpace m, dist (q0 x) (q0 y)=dist x y:=fun x y => gA PJ (Q4 b
   (by norm_num) x y);have kf : B b=Q2 m:=(Q6 b b).2.2.1
 have ke : q0 (Q2 m)=b:=(Q6 b b).2.2.2
 refine ⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, fun x => Q8 (B x), fun x =>
  by rw [q1,← kf,p], fun x y => (qm (B x) (B y)).trans_eq (p x y), fun w => ?_⟩
 let c0 : ℝ → HyperbolicSpace m:=fun t =>
  ⟨Fin.cases (cosh (t*‖w‖)) (fun i => (if ‖w‖ = 0 then 0 else sinh (t*‖w‖) / ‖w‖)*w.ofLp i),
    by
   constructor
   · simp only [Fin.cases_zero,Fin.cases_succ,mW,← mS]
     by_cases hw : ‖w‖ = 0
     · simp [hw]
     · have qz : ∑ i : Fin m, w.ofLp i ^ 2 = ‖w‖ ^ 2:=by
        rw [EuclideanSpace.norm_eq, sQ (sO fun _ _ => qO _)]; exact sC rfl fun i _ => by rw [J2, qA]
       rw [iG hw, qz, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hw)]; exact J4 (t * ‖w‖)
   · exact Real.cosh_pos (t*‖w‖)⟩
 refine ⟨fun t => q0 (c0 t),?_,fun x => ?_⟩
 · have qx : c0 0=Q2 m:=by
    apply xS; ext k; cases k using Fin.cases <;> simp [c0, Q2]
   dsimp only;rw [qx,ke]
 · have qw : (fun t => dist x (q0 (c0 t))^2)=fun t => dist (B x) (c0 t)^2:=by
    ext t;have h1 : q0 (B x)=x:=(Q6 b x).2.1;conv_lhs => rw [← h1]
    rw [d]
   rw [qw];set y:=B x
   by_cases hw : ‖w‖ = 0
   · have k0 : w=0:=norm_eq_zero.mp hw;have q5 : ∀ t : ℝ, c0 t=Q2 m:=fun t => by
      apply xS; ext k; cases k using Fin.cases <;> simp [c0, Q2, hw]
     simp_rw [q5, k0, inner_zero_right, mZ]; exact hasDerivAt_const 0 _
   have q6 : 0 < ‖w‖ := t3 (r2 w) (nY hw)
   by_cases hy : dist y (Q2 m)=0
   · have qy : y=Q2 m:=dist_eq_zero.mp hy
     have qq : (fun t : ℝ => dist y (c0 t) ^ 2) = fun t => (t * ‖w‖) ^ 2:=by
      ext t; rw [qy]; have hl : PI (Q2 m) (c0 t) = cosh (|t * ‖w‖|):=by
       simp only [PI, Q2, c0, Fin.cases_zero, Fin.cases_succ, oM, zero_mul, sum_const_zero,
        bZ]; rw [← Real.cosh_abs (t * ‖w‖)]
      change PJ (PI (Q2 m) (c0 t)) ^ 2 = (t * ‖w‖) ^ 2; rw [hl, Q0 (aO _), qA]
     have qu : Q8 y=0:=norm_eq_zero.mp (by rw [q1,hy])
     change HasDerivAt (fun t : ℝ => dist y (c0 t) ^ 2) (-2 * @inner ℝ _ _ (Q8 y) w) 0
     rw [qq, qu, inner_zero_left, mZ]; have kd : HasDerivAt (fun t : ℝ => t * ‖w‖) ‖w‖ 0:=by
      simpa using (N0 (0 : ℝ)).mul_const ‖w‖
     have kc : HasDerivAt (fun t : ℝ => (t * ‖w‖) ^ 2) ((2:ℕ) * (0 * ‖w‖) ^ (2 - 1) * ‖w‖) 0 :=
      kd.pow 2; exact kc.congr_deriv (by norm_num)
   · set r:=dist y (Q2 m);have qh : 0 < r:=t3 dO (nY hy)
     have q8 : 0 < sinh r := PN qh; have qb : 1 < y.1 0:=by
      have hc:=(PY (PV y (Q2 m))).1;have hl : PI y (Q2 m)=y.1 0:=by simp [PI,Q2]
      rw [← hl, ← hc]; exact PP hy
     set ip:=∑ i : Fin m, y.1 i.succ*w.ofLp i;let u : ℝ → ℝ:=fun t => PI y (c0 t)
     have qa : u = fun t =>
      y.1 0 * cosh (t * ‖w‖) - (sinh (t * ‖w‖) / ‖w‖) * ip := by
      ext t; simp only [u, PI, c0, Fin.cases_zero, Fin.cases_succ, iG hw]; congr 1; rw [mS]
      exact sC rfl fun i _ => by ring
     have kb : HasDerivAt u (-ip) 0:=by
      rw [qa]; have qn : HasDerivAt (fun t : ℝ => t * ‖w‖) ‖w‖ 0:=by
       simpa using (N0 (0 : ℝ)).mul_const ‖w‖
      have h1:=((PK (0*‖w‖)).comp 0 qn).const_mul (y.1 0)
      have h2:=(((PL (0*‖w‖)).comp 0 qn).div_const ‖w‖).mul_const ip;have h3:=h1.fun_sub h2
      simpa [div_self q6.ne'] using h3
     have qs : u 0=y.1 0:=by rw [qa];simp
     have g : 0 < u 0^2 - 1:=by rw [qs];nlinarith
     have j : 0 < u 0+sqrt (u 0^2 - 1):=by linarith [qs,qb,qN (u 0^2 - 1)]
     have q4 : HasDerivAt PJ (1/sqrt (u 0 ^ 2 - 1)) (u 0):=by
      unfold PJ; have qv : HasDerivAt (fun z : ℝ => z ^ 2 - 1) (2 * u 0) (u 0):=by
       simpa using ((N0 (u 0)).pow 2).sub_const 1
      have qk:=qv.sqrt g.ne';have qp:=(N0 (u 0)).add qk;have qo:=qp.log j.ne'
      refine qo.congr_deriv ?_; change (1 + 2 * u 0/(2 * sqrt (u 0 ^ 2 - 1)))/(u 0 + sqrt (u 0 ^
        2 - 1))=1/sqrt (u 0^2 - 1);have qt : sqrt (u 0^2 - 1) ≠ 0:=(qP.mpr g).ne'
      field_simp [qt, j.ne']; ring
     have q9 : HasDerivAt (fun t => PJ (u t)) ((1/sqrt (u 0^2 - 1))*(-ip)) 0:=q4.comp 0 kb
     have ql := q9.pow 2; have qr : PJ (u 0) = r:=by
      rw [qs]; dsimp only [r]; change PJ (y.1 0) = PJ (PI y (Q2 m)); simp [PI, Q2]
     have qg : sqrt (u 0 ^ 2 - 1) = sinh r:=by
      have hc : sinh r=sqrt (PI y (Q2 m)^2 - 1):=(PY (PV y (Q2 m))).2
      have hl : PI y (Q2 m)=y.1 0:=by simp [PI,Q2]
      rw [qs, ← hl, hc]
     have qj : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (Q8 y) w = (r/sinh r) * ip:=by
      rw [PiLp.inner_apply]
      have ka : ∀ i : Fin m, @inner ℝ ℝ _ ((Q8 y).ofLp i) (w.ofLp i) = (r/sinh r) * (y.1 i.succ *
        w.ofLp i):=fun i => by
       change w.ofLp i * ((if r = 0 then 1 else r/sinh r) * y.1 i.succ) = _; rw [iG hy]; ring
      simp_rw [ka, ← mS]; rfl
     have hd_pow' : HasDerivAt (fun t => dist y (c0 t) ^ 2) ((2 : ℕ) * PJ (u 0) ^ (2 - 1) * ((1 /
       sqrt (u 0^2 - 1))*(-ip))) 0:=ql;refine hd_pow'.congr_deriv ?_
     change _ = -2 * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (Q8 y) w
     simp only [Nat.add_one_sub_one, pow_one, qr, qg, qj, nC]; field_simp [q8.ne']
private theorem Qb (m : ℕ) : IsCAT0 (HyperbolicSpace m) := by
 obtain ⟨qm,qp⟩:=Q9 m;intro x y
 by_cases qz : dist x y=0
 · have kj : x=y:=dist_eq_zero.mp qz;subst kj;refine ⟨fun _ => x,rfl,rfl,fun z t ht => ?_⟩
   simp only [dS,zero_pow (by norm_num : 2 ≠ 0),mZ,bZ];linarith
 set d:=dist x y;have g : 0 < d:=t3 dO (nY qz)
 have b : 0 < sinh d:=PN g;have q9 : PI x y=cosh d:=(PY (PV x y)).1.symm
 let q : ℝ → ℝ × ℝ:=fun t =>
  (sinh ((1 - t)*d)/sinh d, sinh (t*d)/sinh d)
 have q5 : ∀ s t : ℝ, let (q2,q0):=q s
  let (q1,p):=q t
  (q2*x.1 0+q0*y.1 0)*(q1*x.1 0+p*y.1 0) - (∑ i : Fin m, (q2*x.1 i.succ+q0*y.1
    i.succ) *
    (q1 * x.1 i.succ + p * y.1 i.succ)) = cosh ((t - s) * d) := by
  intro s t;dsimp only [q];set q2:=sinh ((1 - s)*d)/sinh d;set q0:=sinh (s*d)/sinh d
  set q1:=sinh ((1 - t)*d)/sinh d;set p:=sinh (t*d)/sinh d
  have qx : (q2*x.1 0+q0*y.1 0)*(q1*x.1 0+p*y.1 0) - (∑ i : Fin m, (q2*x.1 i.succ +
    q0 * y.1 i.succ) * (q1 * x.1 i.succ + p * y.1 i.succ)) = q2 * q1 * PI x x + q0 * p * PI y y +
    (q2 * p + q0 * q1) * PI x y := by
   have kg : ∀ i : Fin m, (q2*x.1 i.succ+q0*y.1 i.succ)*(q1*x.1 i.succ+p*y.1 i.succ) =
     q2 * q1 * x.1 i.succ ^ 2 + q0 * p * y.1 i.succ ^ 2 + (q2 * p + q0 * q1) * (x.1 i.succ * y.1
     i.succ):=fun _ => by
    ring
   simp_rw [kg,sA,← mS];unfold PI;simp only [sq];ring
  rw [qx,PT x,PT y,q9];dsimp only [q2,q0,q1,p];field_simp [b.ne']
  have kf : sinh ((1 - s)*d) = sinh d*cosh (s*d) - cosh d*sinh (s*d):=by
   rw [sub_mul,oM,Real.sinh_sub]
  have k0 : sinh ((1 - t)*d) = sinh d*cosh (t*d) - cosh d*sinh (t*d):=by
   rw [sub_mul,oM,Real.sinh_sub]
  have km : cosh ((t - s)*d) = cosh (t*d)*cosh (s*d) - sinh (t*d)*sinh (s*d):=by
   rw [sub_mul,Real.cosh_sub]
  have kh : ∀ a : ℝ, d*a=a*d:=fun a => mul_comm d a;simp only [kh,kf,k0,km]
  have qy:=J4 d;linear_combination -(sinh (s*d)*sinh (t*d))*qy
 let n : ℝ → HyperbolicSpace m:=fun t =>
  if ht : t ∈ Set.Icc (0:ℝ) 1 then ⟨fun k => (q t).1*x.1 k+(q t).2*y.1 k, by
    constructor
    · have hb:=q5 t t;simp only [bS,zero_mul,Real.cosh_zero,sq] at hb ⊢;exact hb
    · have ha : 0 ≤ (q t).1:=div_nonneg (PM (mO (by linarith [ht.2]) g.le)) b.le
      have hb : 0 ≤ (q t).2:=div_nonneg (PM (mO ht.1 g.le)) b.le
      have hab : 0 < (q t).1 + (q t).2:=by
       by_cases h0 : t = 0
       · subst h0; simp [q, div_self b.ne']
       · have : 0 < (q t).2:=vP (PN (mP (t3 ht.1 (nY h0)) g)) b;linarith
      nlinarith [PR x, PR y]⟩
  else x
 have hγ0 : n 0=x:=by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1:=⟨lR,z1⟩;apply xS;ext k;simp [n,h0,q,b.ne']
 have hγ1 : n 1=y:=by
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1:=⟨z1,lR⟩;apply xS;ext k;simp [n,h1,q,b.ne']
 have hγ_dist : ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
  dist (n s) (n t)=|t - s| * d:=by
  intro s t hs ht;change PJ (PI (n s) (n t))=|t - s| * d
  have hl : PI (n s) (n t)=cosh (|t - s| * d):=by
   have hb:=q5 s t
   have hγs : (n s).1=fun k => (q s).1*x.1 k+(q s).2*y.1 k:=by simp [n,hs]
   have hγt : (n t).1=fun k => (q t).1*x.1 k+(q t).2*y.1 k:=by simp [n,ht]
   unfold PI;rw [hγs,hγt];refine hb.trans ?_;rw [← Real.cosh_abs ((t - s)*d),aT,aP g]
  rw [hl,Q0 (mO (aO _) g.le)]
 refine ⟨n,hγ0,hγ1,fun z t ht => ?_⟩;rcases eL ht.1 with rfl | ht0
 · rw [hγ0];simp
 rcases eL ht.2 with rfl | k0
 · rw [hγ1];simp
 let B : HyperbolicSpace m → HyperbolicSpace m:=Q5 (n t) (s:=-1) (by norm_num)
 have qn : ∀ u v : HyperbolicSpace m, dist (B u) (B v)=dist u v:=fun u v => gA PJ (Q4 (n
   t) (by norm_num) u v);have hBγ : B (n t)=Q2 m:=(Q6 (n t) (n t)).2.2.1
 let L : HyperbolicSpace m → EuclideanSpace ℝ (Fin m):=fun u => Q8 (B u)
 have kd : ∀ u : HyperbolicSpace m, ‖L u‖ = dist u (n t):=fun u => by rw [qm,← hBγ,qn]
 have ke : ∀ u v : HyperbolicSpace m, ‖L u - L v‖ ≤ dist u v:=fun u v => (qp (B u) (B v)).trans_eq
  (qn u v)
 have q3 : (1 - t) • L x+t • L y=0:=by
  have qv : dist x (n t)=t*d:=by
   rw [← hγ0,hγ_dist 0 t ⟨lR,z1⟩ ht,bZ,aP ht0]
  have kb : dist y (n t)=(1 - t)*d:=by
   rw [← hγ1,hγ_dist 1 t ⟨z1,lR⟩ ht,M5,aP (by linarith)]
  have qh : dist (B x) (Q2 m) ≠ 0:=by rw [← hBγ,qn,qv];exact (mP ht0 g).ne'
  have qe : dist (B y) (Q2 m) ≠ 0:=by rw [← hBγ,qn,kb];exact (mP (by linarith) g).ne'
  have qk : dist (B x) (Q2 m)=t*d:=by rw [← hBγ,qn,qv]
  have qf : dist (B y) (Q2 m)=(1 - t)*d:=by rw [← hBγ,qn,kb]
  have qt : ∀ i : Fin m, (q t).1*(B x).1 i.succ+(q t).2*(B y).1 i.succ=0:=by
   intro i;have hγi : (B (n t)).1 i.succ=0:=by rw [hBγ];simp [Q2]
   have hγ_lin : (B (n t)).1 i.succ = (q t).1 * (B x).1 i.succ + (q t).2 * (B y).1 i.succ:=by
    simp only [B, Q5, Q3, Fin.cases_succ]
    have hγc : ∀ k, (n t).1 k=(q t).1*x.1 k+(q t).2*y.1 k:=fun k => by simp [n,ht]
    have q4 : ∑ j : Fin m, (n t).1 j.succ * (n t).1 j.succ = (q t).1 * (∑ j : Fin m, (n t).1 j.succ
      * x.1 j.succ) +
      (q t).2 * (∑ j : Fin m, (n t).1 j.succ * y.1 j.succ) := by
     simp_rw [mS, ← sA]; refine sC rfl fun j _ => ?_
     have h1 : (n t).1 j.succ * (n t).1 j.succ = (n t).1 j.succ * ((q t).1 * x.1 j.succ + (q t).2 *
      y.1 j.succ):=gA ((n t).1 j.succ * ·) (hγc j.succ);rw [h1];ring
    rw [q4]
    have qq : (n t).1 i.succ - (n t).1 0 * (n t).1 i.succ = ((q t).1 * x.1 i.succ + (q t).2 * y.1
      i.succ) -
      ((q t).1 * x.1 0 + (q t).2 * y.1 0) * (n t).1 i.succ := by
     conv_lhs => arg 1; rw [hγc i.succ]
     conv_lhs => arg 2; arg 1; rw [hγc 0]
    linear_combination qq
   linarith
  have qd : sinh ((1 - t)*d) ≠ 0:=(PN (mP (by linarith) g)).ne'
  have qc : sinh (t*d) ≠ 0:=(PN (mP ht0 g)).ne';ext i
  change (1 - t)*((if dist (B x) (Q2 m)=0 then 1 else dist (B x) (Q2 m)/sinh (dist (B x) (Q2
    m))) * (B x).1 i.succ) + t * ((if dist (B y) (Q2 m) = 0 then 1 else dist (B y) (Q2 m)/sinh
    (dist (B y) (Q2 m)))*(B y).1 i.succ)=0;rw [iG qh,iG qe,qk,qf];have kc:=qt i
  dsimp only [q] at kc;have hci' : sinh ((1 - t)*d)*(B x).1 i.succ + sinh (t*d)*(B y).1 i.succ=0:=by
   have h1:=gA (· * sinh d) kc;field_simp [b.ne'] at h1;linarith
  have h1 : (1 - t)*(t*d/sinh (t*d)*(B x).1 i.succ)+t*((1 - t)*d/sinh ((1 - t) *
    d) * (B y).1 i.succ) = t * (1 - t) * d * (sinh ((1 - t) * d) * (B x).1 i.succ + sinh (t * d) *
    (B y).1 i.succ) /
    (sinh (t * d) * sinh ((1 - t) * d)) := by
   field_simp [qd,qc]
  rw [h1,hci',mZ,zero_div]
 have qb : ‖L x - L y‖ = d:=by
  have qv : ‖L x‖ = t*d:=by
   rw [kd,← hγ0,hγ_dist 0 t ⟨lR,z1⟩ ht,bZ,aP ht0]
  have qs : L x - L y=(t⁻¹) • L x:=by
   have h1 : t • L y=-((1 - t) • L x):=eq_neg_of_add_eq_zero_right q3
   have h2 : L y=-(t⁻¹ * (1 - t)) • L x:=by
    calc
     L y=t⁻¹ • (t • L y):=by rw [K8,iM ht0.ne',K6]
     _ = -(t⁻¹ * (1 - t)) • L x:=by rw [h1,smul_neg,K8,neg_smul]
   rw [h2,bE2,neg_smul,neg_neg]
   have qu : L x+(t⁻¹ * (1 - t)) • L x=(1+t⁻¹ * (1 - t)) • L x:=by rw [K5,K6]
   rw [qu];congr 1;field_simp [ht0.ne'];ring
  rw [qs, r4, J1 (iN.mpr ht0.le), qv, ← mA, iM
   ht0.ne', oM]
 have kn : L z=(1 - t) • (L z - L x)+t • (L z - L y):=by
  symm
  calc
   (1 - t) • (L z - L x)+t • (L z - L y)
   = ((1 - t) + t) • L z - ((1 - t) • L x + t • L y):=by rw [smul_sub,smul_sub,K5];abel
   _ = L z:=by rw [q3,bZ];norm_num
 have qo : ‖L z‖ ^ 2 = (1 - t)*‖L z - L x‖ ^ 2+t*‖L z - L y‖ ^ 2 - t*(1 - t)*‖L x - L y‖ ^ 2:=by
  have qa : ‖(1 - t) • (L z - L x)+t • (L z - L y)‖ ^ 2=(1 - t)*‖L z - L x‖ ^ 2+t*‖L z - L
    y‖ ^ 2 -
    t * (1 - t) * ‖(L z - L x) - (L z - L y)‖ ^ 2 := by
   set q7:=L z - L x;set q6:=L z - L y
   have ko : ‖q7 - q6‖ ^ 2=‖q7‖ ^ 2 - 2 * @inner ℝ _ _ q7 q6+‖q6‖ ^ 2:=w5 q7 q6
   rw [norm_add_sq_real, r4, r4, J1 (by linarith : 0 ≤ 1 - t), J1 ht0.le, r7, r8, ko]; ring
  have qw : (L z - L x) - (L z - L y)=-(L x - L y):=by abel
  rw [← kn,qw,norm_neg] at qa;exact qa
 rw [← kd z,qo,qb];have kl : ‖L z - L x‖ ^ 2 ≤ dist z x^2:=pW (r2 _) (ke z x) 2
 have kk : ‖L z - L y‖ ^ 2 ≤ dist z y^2:=pW (r2 _) (ke z y) 2
 have hm1:=mL kl (by linarith : 0 ≤ 1 - t);have hm2:=mL kk ht0.le;linarith

/-- Real hyperbolic space `ℍ^m` (`m : ℕ`) is a complete `CAT(0)` space admitting Hilbertian
logarithmic charts (`HasHilbertLog`), and every cube map `f : Cube n → HyperbolicSpace m` (`n ≥ 1`)
satisfies the exact constant-`1` Walsh-Fourier Bessel inequality `walshEnergy f ≤ halfCubeEnergy f ≤
cubeVariance f`, `posHalfCubeEnergy f ≤ cubeVariance f`, and the `n²` Laplacian upper bound
`laplacianWalshEnergy f ≤ n² * cubeVariance f ≤ n² * laplacianEnergy f`. -/
theorem hyperbolicSpace_bessel (m : ℕ) :
    IsCAT0 (HyperbolicSpace m) ∧
    HasHilbertLog (HyperbolicSpace m) ∧
    ∀ {n : ℕ}, 1 ≤ n → ∀ f : Cube n → HyperbolicSpace m, walshEnergy f ≤ halfCubeEnergy f ∧
      halfCubeEnergy f ≤ cubeVariance f ∧
      posHalfCubeEnergy f ≤ cubeVariance f ∧
      laplacianWalshEnergy f ≤ (n : ℝ) ^ 2 * cubeVariance f ∧
      laplacianWalshEnergy f ≤ (n : ℝ) ^ 2 * laplacianEnergy f :=
  ⟨Qb m, Qa m, fun hn f => hilbertLog_bessel hn (HyperbolicSpace m)
      (Qb m) (Qa m) f⟩

/-! ## Section 8: Dimension-Free Walsh-Fourier Bessel on Real Trees and Finite l2-Products -/

/-- Dimension-free Walsh-Fourier Bessel inequality on every complete `ℝ`-tree (including all
simplicial metric trees of arbitrary degree and edge lengths, and all asymptotic cones of hyperbolic
spaces): for all `n ≥ 1` and every `f : Cube n → X`, `walshEnergy f ≤ (5 / 2) * cubeVariance f`,
`halfCubeEnergy f ≤ (3 + 2 * √2) * cubeVariance f`, and `laplacianWalshEnergy f ≤ (5 / 2) * n² *
cubeVariance f ≤ (5 / 2) * n² * laplacianEnergy f`. -/
theorem rtree_bessel {n : ℕ} (hn : 1 ≤ n) (X : Type*) [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (hT : IsRTree X) (f : Cube n → X) :
    walshEnergy f ≤ (5/2 : ℝ) * cubeVariance f ∧
    halfCubeEnergy f ≤ (3 + 2 * Real.sqrt 2) * cubeVariance f ∧
    laplacianWalshEnergy f ≤ (5/2 : ℝ) * (n : ℝ) ^ 2 * cubeVariance f ∧
    laplacianWalshEnergy f ≤ (5/2:ℝ) * (n : ℝ) ^ 2 * laplacianEnergy f := by
 rcases hT with ⟨hX,kn⟩
 set o:=barycenter f;let k : X → X → Prop:=fun p q => dist p q < dist p o+dist q o
 have kc : ∀ p : X, p ≠ o → k p p:=fun p hp => by
  dsimp only [k];rw [dS];have : 0 < dist p o:=dP.mpr hp;linarith
 have kd : ∀ {p q : X}, k p q → p ≠ o ∧ q ≠ o:=by
  intro p q h;dsimp only [k] at h;refine ⟨fun hp => ?_,fun hq => ?_⟩
  · subst hp;rw [dS,zA,dC] at h;linarith
  · subst hq;rw [dS,aZ2] at h;linarith
 have q0 : ∀ {p q : X}, k p q → k q p:=fun h => by
  dsimp only [k] at h ⊢;rw [dC] at h;linarith
 have w : ∀ {p q r : X}, k p q → k q r → k p r:=by
  intro p q r hpq jr;dsimp only [k] at hpq jr ⊢;have h4:=kn p r q o;rw [dC r q] at h4
  rcases le_max_iff.mp h4 with h1 | h2 <;> linarith
 let d : J n → ℝ:=fun x => dist (f x) o;let j : X → J n → ℝ:=fun r x =>
  @ite ℝ (k (f x) r) (Classical.propDecidable _) (dist (f x) o) 0
 have qq : ∀ r : X, r ≠ o → ∑ x : J n, (2*j r x - d x) ≤ 0:=by
  intro r hr;set L:=dist o r;have hL : 0 < L:=dP.mpr (nY hr)
  obtain ⟨γ,hγ0,hγ1,hγc⟩:=hX o r;let Sr : Finset (J n) :=
   @Finset.filter (J n) (fun x => k (f x) r) (Classical.decPred _) univ
  have qo : ∀ x : J n, x ∈ Sr ↔ k (f x) r:=fun x => by
   simp only [Sr,mF,mV,tA]
  have qj : ∀ x ∈ Sr, 0 < (dist (f x) o+L - dist (f x) r)/2:=fun x hx => by
   have hb:=(qo x).mp hx;dsimp only [k] at hb;rw [dC r o] at hb;linarith
  by_contra jc;have hpos' : 0 < ∑ x : J n, (2*j r x - d x):=lt_of_not_ge jc
  have q1 : (0:ℝ) < (2:ℝ)^n:=by positivity
  let ql : ℝ:=min (L/2) ((∑ x : J n, (2*j r x - d x))/(2*(2:ℝ)^n))
  have hη₀ : 0 < ql:=lt_min (by positivity) (by positivity);let u : ℝ:=if qr : Sr.Nonempty then
   min ql ((Sr.inf' qr fun x => (dist (f x) o+L - dist (f x) r)/2)/2) else ql
  have hη_pos : 0 < u:=by
   dsimp only [u];split_ifs with qr
   · refine lt_min hη₀ (half_pos ?_);exact (Finset.lt_inf'_iff qr).mpr fun x hx => qj x hx
   · exact hη₀
  have hη_le0 : u ≤ ql:=by
   dsimp only [u];split_ifs with qr
   · exact lM _ _
   · exact lR
  set t:=u/L;have ko : 0 < t:=vP hη_pos hL;have kp : t ≤ 1:=by
   have : u ≤ L/2:=hη_le0.trans (lM _ _);dsimp only [t];rw [div_le_one hL];linarith
  have zk : t ∈ Set.Icc (0:ℝ) 1:=⟨ko.le,kp⟩;have zj : t*L=u:=div_mul_cancel₀ u hL.ne'
  have hd_oγ_le : dist o (γ t) ≤ u:=by
   have hc:=hγc o t zk;rw [dS] at hc
   have jq : dist o (γ t)^2 ≤ u^2:=by rw [← zj];linarith
   exact le_of_sq_le_sq jq (by linarith [dO (x:=o) (y:=r)])
  have hd_γr_le : dist (γ t) r ≤ L - u:=by
   have hc:=hγc r t zk;rw [dS,dC r o,dC r (γ t)] at hc
   have jq : dist (γ t) r^2 ≤ (L - u)^2:=by
    have jo : dist o r=L:=rfl;rw [jo] at hc
    have : (1 - t)*L^2+t*0^2 - t*(1 - t)*L^2=(L - t*L)^2:=by ring
    rw [this, zj] at hc; exact hc
   have hLη : 0 ≤ L - u:=by have : u ≤ L/2:=hη_le0.trans (lM _ _);linarith
   nlinarith only [jq,hLη,dO (x:=γ t) (y:=r)]
  have htr_γ : L ≤ dist o (γ t)+dist (γ t) r:=dT o (γ t) r
  have hd_oγ : dist o (γ t)=u:=by linarith
  have hd_γr : dist (γ t) r=L - u:=by linarith
  have kt : ∀ x : J n, dist (f x) (γ t)^2 ≤ dist (f x) o^2 - 2*u*(2*j r x - d x)+u^2:=by
   intro x
   by_cases hx : k (f x) r
   · have js : x ∈ Sr:=(qo x).mpr hx;have qr : Sr.Nonempty:=⟨x,js⟩
     have hη_lt : u < (dist (f x) o + L - dist (f x) r)/2:=by
      have h1 : u ≤ (Sr.inf' qr fun y => (dist (f y) o + L - dist (f y) r)/2)/2:=by
       dsimp only [u]; rw [fD qr]; exact rM _ _
      have h2:=Finset.inf'_le (fun y => (dist (f y) o+L - dist (f y) r)/2) js
      have h3:=qj x js;linarith
     have h4:=kn (f x) (γ t) o r;rw [dC (γ t) o,hd_γr,hd_oγ] at h4
     change dist (f x) (γ t) + L ≤ _ at h4; have qz : dist (f x) (γ t) ≤ dist (f x) o - u:=by
      rcases le_max_iff.mp h4 with h1 | h2 <;> linarith
     have zl : 0 ≤ dist (f x) o - u:=by
      have kx : L ≤ dist (f x) o + dist (f x) r:=by
       have h:=dT o (f x) r;rw [dC o (f x)] at h;exact h
      linarith
     have jq:=pW dO qz 2
     have k0 : 2*j r x - d x=dist (f x) o:=by dsimp only [j,d];rw [iP hx];ring
     rw [k0]; linarith
   · have kx : dist (f x) (γ t) ≤ dist (f x) o+u:=by
      rw [← hd_oγ]; exact dT (f x) o (γ t)
     have jq:=pW dO kx 2
     have k0 : 2*j r x - d x=-dist (f x) o:=by dsimp only [j,d];rw [iG hx];ring
     rw [k0]; linarith
  have j0:=sL (s:=(univ : Finset (J n))) fun x _ => kt x
  simp only [sA, sB, ← mS, sK, cV, Pe, nM, nW, nC] at j0;have zs:=P3 hX f (γ t)
  have hmin' : ∑ x : J n, dist (f x) o^2 ≤ ∑ x : J n, dist (f x) (γ t)^2:=P3 hX f (γ t)
  have zu : 2*u * ∑ x : J n, (2*j r x - d x) ≤ (2:ℝ)^n*u^2:=by
   have jx : ∑ x : J n, (2*j r x - d x) = 2 * (∑ x : J n,j r x) - ∑ x : J n, d x:=by
    simp [← mS]
   rw [jx];linarith [j0,hmin']
  have zt : 2 * ∑ x : J n, (2*j r x - d x) ≤ (2:ℝ)^n*u:=le_of_mul_le_mul_right
   (by linarith) hη_pos;have hη_ub : u ≤ (∑ x : J n, (2 * j r x - d x)) / (2 * (2:ℝ) ^ n) :=
   hη_le0.trans (rM _ _);have hm:=mL hη_ub q1.le
  have jb : (2:ℝ)^n*((∑ x : J n, (2*j r x - d x))/(2*(2:ℝ)^n))=(1/2:ℝ) * ∑
    x : J n, (2 * j r x - d x) := by
   field_simp [q1.ne']
  rw [jb] at hm;linarith
 have q6 : ∀ (S : Finset (J n)), S.Nonempty → let q:=subsetBarycenter f S
  q ≠ o → dist q o ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, (2*j q x - d x):=by
  intro S jn q hqo;have kr : Nonempty {y : J n // y ∈ S}:=jn.to_subtype
  have jv:=@P5 X {y : J n // y ∈ S} _ _ _ _ kr hX (fun x => f x.1) o
  have jl : (Fintype.card {y : J n // y ∈ S} : ℝ)=(S.card : ℝ):=by rw [fY]
  have jm : ∀ h : J n → ℝ, ∑ x : {y : J n // y ∈ S}, h x.1=∑ x ∈ S, h x:=fun h => by
   rw [uA,sT S h]
  change (Fintype.card {y : J n // y ∈ S} : ℝ)*dist o q^2+(∑ x : {y : J n // y ∈ S},
    dist (f x.1) q ^ 2) ≤ ∑ x : {y : J n // y ∈ S}, dist (f x.1) o ^ 2 at jv
  rw [jl,dC o q,jm (fun x => dist (f x) q^2),jm (fun x => dist (f x) o^2)] at jv
  have zq : ∀ x ∈ S, dist (f x) o^2 - dist (f x) q^2 ≤
    2 * dist q o * (2 * j q x - d x) - dist q o ^ 2 := by
   intro x _
   by_cases hx : k (f x) q
   · have kx : dist (f x) o - dist q o ≤ dist (f x) q:=by
      have h:=dT (f x) q o;linarith
     have ka : dist (f x) o ^ 2 - dist (f x) q ^ 2 ≤
      2 * dist q o * dist (f x) o - dist q o ^ 2 := by
      have : (dist (f x) o - dist q o) ^ 2 ≤ dist (f x) q ^ 2:=by
       by_cases zl : 0 ≤ dist (f x) o - dist q o
       · exact pW zl kx 2
       · have jt : dist q o - dist (f x) o ≤ dist (f x) q:=by
          have h:=dT q (f x) o;rw [dC q (f x)] at h;linarith
         have:=pW (by linarith) jt 2;linarith
      linarith
     have hg : 2*j q x - d x=dist (f x) o:=by dsimp only [j,d];rw [iP hx];ring
     rw [hg]; exact ka
   · have zd : dist (f x) q=dist (f x) o+dist q o:=lA
      (by simpa [dC o q] using dT (f x) o q) (t4 hx)
     have hg : 2*j q x - d x=-dist (f x) o:=by dsimp only [j,d];rw [iG hx];ring
     rw [zd, hg]; linarith
  have qm:=sL zq;simp only [sB,← mS,sK,nM] at qm
  have zm : 2*(S.card : ℝ)*dist q o^2 ≤ 2*dist q o * ∑ x ∈ S, (2*j q x - d x):=by
   have jx : ∑ x ∈ S, (2*j q x - d x)=2*(∑ x ∈ S,j q x) - ∑ x ∈ S, d x:=by simp [← mS]
   rw [jx];linarith [jv,qm]
  have jz : 0 < dist q o:=dP.mpr hqo;have ke : (0:ℝ) < S.card:=nZ.mpr jn.card_pos
  have h1 : (S.card : ℝ)*dist q o ≤ ∑ x ∈ S, (2*j q x - d x):=le_of_mul_le_mul_right
    (by linarith) (by positivity : 0 < 2 * dist q o)
  have h2:=mL h1 (iN.mpr ke.le);rwa [← mA,iM ke.ne',oM] at h2
 have qx : ∀ U : Finset (J n), ∃ z : Finset X, (∀ r ∈ z,r ≠ o) ∧ (∀ q2 ∈ z, ∀ g ∈ z, k q2 g → q2
   = g) ∧
  (∀ x ∈ U, f x ≠ o → ∃ r ∈ z, k (f x) r):=by
  intro U;refine Finset.induction_on U ⟨∅,by simp,by simp,by simp⟩ ?_;intro a V _ hih
  rcases hih with ⟨z,qr,qa,kw⟩
  have _ : DecidableEq X:=Classical.decEq X
  by_cases zf : f a=o
  · refine ⟨z,qr,qa,fun x hx qu => ?_⟩;rcases mem_insert.mp hx with rfl | hxV
    · exact absurd zf qu
    · exact kw x hxV qu
  · by_cases jj : ∃ r ∈ z, k (f a) r
    · refine ⟨z, qr, qa, fun x hx qu => ?_⟩; rcases mem_insert.mp hx with rfl | hxV
      · exact jj
      · exact kw x hxV qu
    · refine ⟨insert (f a) z, ?_, ?_, ?_⟩
      · intro r hr; rcases mem_insert.mp hr with rfl | qe
        · exact zf
        · exact qr r qe
      · intro q2 qw g qv h12
        rcases mem_insert.mp qw with rfl | h1 <;>
         rcases mem_insert.mp qv with rfl | h2
        · rfl
        · exact absurd ⟨g, h2, h12⟩ jj
        · exact absurd ⟨q2, h1, q0 h12⟩ jj
        · exact qa q2 h1 g h2 h12
      · intro x hx qu; rcases mem_insert.mp hx with hxa | hxV
        · subst hxa; exact ⟨f x, Finset.mem_insert_self _ _, kc (f x) zf⟩
        · obtain ⟨r,qe,kk⟩:=kw x hxV qu;exact ⟨r,Finset.mem_insert_of_mem qe,kk⟩
 obtain ⟨z,qf,qk,q7⟩:=qx univ;have _ : DecidableEq X:=Classical.decEq X
 have q9 : ∀ (S : Finset (J n)) (q : X), q ≠ o → 0 < ∑ x ∈ S, (2*j q x - d x) → ∃ r ∈ z, j q=j r:=by
  intro S q hqo jc;have jj : ∃ x ∈ S, k (f x) q:=by
   by_contra hall;have qs : ∑ x ∈ S, (2*j q x - d x) ≤ 0:=Finset.sum_nonpos fun x hx => by
    have zr : ¬k (f x) q:=fun h => hall ⟨x,hx,h⟩
    dsimp only [j,d];rw [iG zr];linarith [dO (x:=f x) (y:=o)]
   linarith
  obtain ⟨x,_,zg⟩:=jj;have qu : f x ≠ o:=(kd zg).1
  obtain ⟨r,qe,kk⟩:=q7 x (mV x) qu;have jr : k q r:=w (q0 zg) kk;refine ⟨r,qe,?_⟩
  ext y;dsimp only [j];have jh : k (f y) q ↔ k (f y) r:=⟨fun h => w h jr,fun h => w h (q0 jr)⟩
  by_cases hy : k (f y) q
  · rw [iP hy,iP (jh.mp hy)]
  · rw [iG hy,iG (fun h => hy (jh.mpr h))]
 let wc : (J n → ℝ) → Finset (Fin n) → ℝ:=fun h A =>
  ((2:ℝ)^n)⁻¹ * ∑ x : J n, (walshChar A x : ℝ)*h x
 have zw : (2:ℝ)^n=2*(2:ℝ)^(n - 1):=by
  conv_lhs => rw [← nS hn,pT]
 have q1 : (0:ℝ) < (2:ℝ)^n:=by positivity
 have qd : (0:ℝ) < (2:ℝ)^(n - 1):=by positivity
 have q8 : ∀ (h : J n → ℝ) {A : Finset (Fin n)}, A.Nonempty → ((2:ℝ)^(n - 1))⁻¹ * (∑ x ∈
   posHalf A, h x)=((2:ℝ)^n)⁻¹ * (∑ x : J n,h x)+wc h A ∧ ((2:ℝ)^(n - 1))⁻¹ * (∑ x ∈
   negHalf A, h x) =
   ((2:ℝ)^n)⁻¹ * (∑ x : J n,h x) - wc h A:=by
  intro h A _;have qa : Disjoint (posHalf A) (negHalf A):=dF.mpr fun _ _ h1 h2 => by omega
  have zh : posHalf A ∪ negHalf A=univ:=by
   ext x;simp only [mU,posHalf,negHalf,mF,mV,tA,iff_true];exact Pf A x
  have ju : ∑ x : J n, h x=(∑ x ∈ posHalf A,h x)+∑ x ∈ negHalf A, h x:=by
   rw [← zh,sU qa]
  have ka : ∑ x : J n, (walshChar A x : ℝ)*h x = (∑ x ∈ posHalf A,h x) - ∑ x ∈ negHalf A, h x:=by
   rw [← zh,sU qa,bE2];congr 1
   · exact sC rfl fun x hx => by rw [(mF.mp hx).2,Int.cast_one,oM]
   · rw [← sN];exact sC rfl fun x hx => by
      rw [(mF.mp hx).2, iR, Int.cast_one, nO2]
  dsimp only [wc];rw [ju,ka,zw];constructor <;> (field_simp [qd.ne'];ring)
 let v:=univ.filter (fun A : Finset (Fin n) => A.Nonempty)
 have km : ∀ A ∈ v, walshCoeffSq f A ≤ 2*(∑ r ∈ z, wc (j r) A^2)+(1/2:ℝ)*wc d A^2 ∧ (1
   / 2 : ℝ)*(dist (subsetBarycenter f (posHalf A)) o^2+dist (subsetBarycenter f (negHalf A)) o
   ^ 2) ≤ (2+sqrt 2)*(∑ r ∈ z, wc (j r) A^2) + (1 + sqrt 2) * wc d A ^ 2 := by
  intro A hAm;have hA : A.Nonempty:=(mF.mp hAm).2;have kb:=Pk hA
  set qp:=subsetBarycenter f (posHalf A);set qn:=subsetBarycenter f (negHalf A)
  have qg : qp ≠ o → ∃ r ∈ z, dist qp o ≤ 2*wc (j r) A - wc d A:=by
   intro kh;have jk:=q6 (posHalf A) (Pl A) kh;rw [kb.1,nW,nC] at jk
   have hdp : 0 < dist qp o:=dP.mpr kh
   have q4 : 0 < ∑ x ∈ posHalf A, (2*j qp x - d x):=by
    by_contra qs;have:=mul_nonpos_of_nonneg_of_nonpos (iN.mpr qd.le) (t4 qs);linarith
   obtain ⟨r,qe,zb⟩:=q9 (posHalf A) qp kh q4;rw [zb] at jk
   have ze:=(q8 (fun x => 2*j r x - d x) hA).1;have qy : ((2:ℝ)^n)⁻¹ * ∑ x : J n, (2*j
    r x - d x) ≤ 0:=mul_nonpos_of_nonneg_of_nonpos (iN.mpr q1.le) (qq r (qf r qe))
   have kf : wc (fun x => 2*j r x - d x) A=2*wc (j r) A - wc d A:=by
    dsimp only [wc]
    have : ∀ x : J n, (walshChar A x : ℝ) * (2 * j r x - d x) = 2 * ((walshChar A x : ℝ) * j r x)
      - (walshChar A x : ℝ)*d x:=fun _ => by
     ring
    simp_rw [this, sB, ← mS]; ring
   exact ⟨r,qe,by linarith⟩
  have qh : qn ≠ o → ∃ r ∈ z, dist qn o ≤ wc d A - 2*wc (j r) A:=by
   intro kj;have jk:=q6 (negHalf A) (Pm hA) kj;rw [kb.2,nW,nC] at jk
   have hdn : 0 < dist qn o:=dP.mpr kj
   have q4 : 0 < ∑ x ∈ negHalf A, (2*j qn x - d x):=by
    by_contra qs;have:=mul_nonpos_of_nonneg_of_nonpos (iN.mpr qd.le) (t4 qs);linarith
   obtain ⟨r,qe,zb⟩:=q9 (negHalf A) qn kj q4;rw [zb] at jk
   have ze:=(q8 (fun x => 2*j r x - d x) hA).2;have qy : ((2:ℝ)^n)⁻¹ * ∑ x : J n, (2*j
    r x - d x) ≤ 0:=mul_nonpos_of_nonneg_of_nonpos (iN.mpr q1.le) (qq r (qf r qe))
   have kf : wc (fun x => 2*j r x - d x) A=2*wc (j r) A - wc d A:=by
    dsimp only [wc]
    have : ∀ x : J n, (walshChar A x : ℝ) * (2 * j r x - d x) = 2 * ((walshChar A x : ℝ) * j r x)
      - (walshChar A x : ℝ)*d x:=fun _ => by
     ring
    simp_rw [this, sB, ← mS]; ring
   exact ⟨r,qe,by linarith⟩
  have jw : sqrt 2^2=2:=sQ (by norm_num);have jy : 0 ≤ sqrt 2:=qN 2
  have qc : ∀ a b : ℝ, (1/2:ℝ)*(2*a - b)^2 ≤ (2+sqrt 2)*a^2+((1+sqrt 2)/2)*b
    ^ 2:=fun a b => by
   have : 0 ≤ (sqrt 2*a+b)^2:=qO _
   have zc : (2+sqrt 2)*a^2+((1+sqrt 2)/2)*b^2 - (1/2:ℝ)*(2*a - b)^2 =
    (sqrt 2/2) * (sqrt 2 * a + b) ^ 2 := by
    linear_combination (-(sqrt 2/2) * a ^ 2 - a * b) * jw
   nlinarith only [this,zc,qN 2]
  have jp : 0 ≤ ∑ r ∈ z, wc (j r) A^2:=sO fun _ _ => qO _
  have q3 : walshCoeffSq f A ≤ (1/4:ℝ)*(dist qp o+dist qn o)^2:=by
   unfold walshCoeffSq;have kx : dist qp qn ≤ dist qp o+dist qn o:=by
    simpa [dC o qn] using dT qp o qn
   exact mL (pW dO kx 2) (by norm_num)
  by_cases kh : qp=o <;> by_cases kj : qn=o
  · have je : dist qp o=0:=by rw [kh,dS]
    have jg : dist qn o=0:=by rw [kj,dS]
    refine ⟨?_, ?_⟩
    · have : walshCoeffSq f A ≤ 0:=by rw [je,jg] at q3;norm_num at q3;exact q3
      refine this.trans (by positivity)
    · rw [je, jg]; norm_num; positivity
  · obtain ⟨r,qe,qs⟩:=qh kj;have je : dist qp o=0:=by rw [kh,dS]
    have ja:=Finset.single_le_sum (fun s _ => qO (wc (j s) A)) qe
    have ks : dist qn o ^ 2 ≤ (2 * (-wc (j r) A) - (-wc d A)) ^ 2:=by
     have : wc d A - 2*wc (j r) A=2*(-wc (j r) A) - (-wc d A):=by ring
     rw [← this]; exact pW dO qs 2
    refine ⟨?_, ?_⟩
    · have h1 : (1/4:ℝ) * dist qn o ^ 2 ≤ 2 * wc (j r) A ^ 2 + (1/2:ℝ) * wc d A ^ 2 :=
       by nlinarith only [ks,qO (2*wc (j r) A+wc d A)]
      rw [je, zA] at q3; linarith
    · have hy:=qc (-wc (j r) A) (-wc d A);simp only [neg_sq] at hy
      rw [je];nlinarith only [ja,ks,hy,jy,qO (wc d A)]
  · obtain ⟨r,qe,qs⟩:=qg kh;have jg : dist qn o=0:=by rw [kj,dS]
    have ja:=Finset.single_le_sum (fun s _ => qO (wc (j s) A)) qe
    have ks : dist qp o^2 ≤ (2*wc (j r) A - wc d A)^2:=pW dO qs 2;refine ⟨?_,?_⟩
    · have h1 : (1/4:ℝ) * dist qp o ^ 2 ≤ 2 * wc (j r) A ^ 2 + (1/2:ℝ) * wc d A ^ 2 :=
       by nlinarith only [ks,qO (2*wc (j r) A+wc d A)]
      rw [jg, aZ2] at q3; linarith
    · have hy:=qc (wc (j r) A) (wc d A);rw [jg];nlinarith only [ja,ks,hy,jy,qO (wc d A)]
  · obtain ⟨q2,qw,kv⟩:=qg kh;obtain ⟨g,qv,ku⟩:=qh kj;have jf : q2 ≠ g:=fun zd => by
     subst zd;have : 0 < dist qp o+dist qn o:=add_pos (dP.mpr kh) (dP.mpr kj);linarith
    have jd : wc (j q2) A ^ 2 + wc (j g) A ^ 2 ≤ ∑ r ∈ z, wc (j r) A ^ 2:=by
     have kr : ({q2,g} : Finset X) ⊆ z:=by
      intro s hs; rcases mem_insert.mp hs with rfl | hs'
      · exact qw
      · exact (f9.mp hs') ▸ qv
     simpa [sum_pair jf] using G3 kr fun s _ _ => qO (wc
      (j s) A)
    refine ⟨?_, ?_⟩
    · have kg : dist qp o+dist qn o ≤ 2*(wc (j q2) A - wc (j g) A):=by linarith
      have jq:=pW (by positivity) kg 2
      nlinarith only [q3,jq,jd,qO (wc (j q2) A+wc (j g) A),qO (wc d A)]
    · have zp:=pW dO kv 2
      have hsq2' : dist qn o ^ 2 ≤ (2 * (-wc (j g) A) - (-wc d A)) ^ 2:=by
       have : wc d A - 2*wc (j g) A=2*(-wc (j g) A) - (-wc d A):=by ring
       rw [← this]; exact pW dO ku 2
      have hy1:=qc (wc (j q2) A) (wc d A);have zn:=qc (-wc (j g) A) (-wc d A)
      simp only [neg_sq] at zn;nlinarith only [zp,hsq2',hy1,zn,jd,jy]
 have m : ∀ h : J n → ℝ, ∑ A ∈ v, wc h A^2 ≤ ((2:ℝ)^n)⁻¹ * ∑ x : J n, h x^2:=fun h
   => by
  rw [Py h];set μ := ((2:ℝ)^n)⁻¹ * ∑ y : J n, h y
  have zc : ((2:ℝ)^n)⁻¹ * ∑ x : J n, (h x - μ)^2 = ((2:ℝ)^n)⁻¹ * (∑ x : J n,h x^2) - μ ^ 2:=by
   have : ∀ x : J n, (h x - μ)^2=h x^2 - 2 * μ * h x + μ ^ 2:=fun _ => by ring
   simp_rw [this, sA, sB, ← mS, sK, cV, Pe, nM, nW, nC]
   have kq : ∑ x : J n, h x=(2:ℝ)^n * μ := by dsimp only [μ];field_simp [q1.ne']
   rw [kq];field_simp [q1.ne'];ring
  linarith [qO μ]
 have qb : ∑ A ∈ v, wc d A^2 ≤ cubeVariance f:=m d
 have q5 : ∑ A ∈ v, ∑ r ∈ z, wc (j r) A^2 ≤ cubeVariance f:=by
  rw [sV];refine (sL fun r _ => m (j r)).trans ?_;rw [← mS,sV];unfold cubeVariance
  refine mL (sL fun x _ => ?_) (iN.mpr q1.le)
  by_cases qu : f x=o
  · have h0 : ∀ r ∈ z, j r x^2=0:=fun r _ => by
     have z0 : ¬k (f x) r:=fun h => (kd h).1 qu;dsimp only [j];rw [iG z0];norm_num
    rw [sZ h0]; positivity
  · obtain ⟨ky,kl,qt⟩:=q7 x (mV x) qu;rw [sum_eq_single ky]
    · dsimp only [j]; rw [iP qt]
    · intro r qe qr;have z0 : ¬k (f x) r:=fun kk => qr (qk r qe ky kl (w (q0 kk) qt))
      dsimp only [j]; rw [iG z0]; norm_num
    · intro h; exact absurd kl h
 have h1 : walshEnergy f ≤ (5/2:ℝ)*cubeVariance f:=by
  unfold walshEnergy;have hs:=sL fun A hA => (km A hA).1
  simp only [sA,← mS] at hs;change ∑ A ∈ v, walshCoeffSq f A ≤ _;linarith [hs,q5,qb]
 have h2 : halfCubeEnergy f ≤ (3+2*sqrt 2)*cubeVariance f:=by
  have hs:=sL fun A hA => (km A hA).2;simp only [sA,← mS] at hs
  have za : halfCubeEnergy f=(1/2:ℝ)*((∑ A ∈ v, dist (subsetBarycenter f (posHalf A)) o^2)
    +
    ∑ A ∈ v, dist (subsetBarycenter f (negHalf A)) o ^ 2) := by
   unfold halfCubeEnergy;rw [← sA,mS]
  rw [za];have h1':=mL q5 (by linarith [qN 2] : 0 ≤ 2+sqrt 2)
  have h2':=mL qb (by linarith [qN 2] : 0 ≤ 1+sqrt 2);linarith
 have h3 : laplacianWalshEnergy f ≤ (5/2:ℝ)*(n : ℝ)^2*cubeVariance f:=by
  have kz : laplacianWalshEnergy f ≤ (n : ℝ)^2*walshEnergy f:=by
   unfold laplacianWalshEnergy walshEnergy;rw [mS];refine sL fun A _ => ?_
   have zv : (A.card : ℝ) ≤ (n : ℝ):=by
    exact_mod_cast (A.card_le_univ.trans_eq (fN n))
   have zo : 0 ≤ walshCoeffSq f A:=by unfold walshCoeffSq;positivity
   exact mR (pW (Nat.cast_nonneg _) zv 2) zo
  have hm:=mL h1 (qO (n : ℝ));refine kz.trans (hm.trans (t5 (by ring)))
 have h4 : laplacianWalshEnergy f ≤ (5/2:ℝ)*(n : ℝ)^2*laplacianEnergy f:=h3.trans
   (mL (cat0_laplacian_poincare hn X hX f).2.1 (by positivity))
 exact ⟨h1,h2,h3,h4⟩

/-- The Euclidean `ℓ₂` metric product `X ×₂ Y` of two metric spaces, equipped with `d((x₁, y₁), (x₂,
y₂)) = √(d_X(x₁, x₂)² + d_Y(y₁, y₂)²)`. -/
def L2Prod (X Y : Type*) : Type _ := X × Y

/-- The `ℓ₂` product metric instance on `L2Prod X Y`. -/
noncomputable instance instMetricSpaceL2Prod (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    MetricSpace (L2Prod X Y) where
  dist p q:=Real.sqrt (dist p.1 q.1^2+dist p.2 q.2^2)
  dist_self p := by simp
  dist_comm p q := by simp [dist_comm]
  dist_triangle p q r := by
   set v:=dist p.1 q.1;set z:=dist p.2 q.2;set j:=dist q.1 r.1;set k:=dist q.2 r.2
   have ht1 : dist p.1 r.1^2 ≤ (v+j)^2:=pW dO (dT p.1 q.1
    r.1) 2;have ht2 : dist p.2 r.2^2 ≤ (z+k)^2:=pW dO (dT
    p.2 q.2 r.2) 2
   have hcs : v*j+z*k ≤ sqrt (v ^ 2 + z ^ 2) * sqrt (j ^ 2 + k ^ 2):=by
    have hsq : (v * j + z * k) ^ 2 ≤ (sqrt (v ^ 2 + z ^ 2) * sqrt (j ^ 2 + k ^ 2)) ^ 2:=by
     rw [mW,sQ (by positivity),sQ (by positivity)];nlinarith only [qO (v*k - z*j)]
    have y : 0 ≤ sqrt (v^2+z^2)*sqrt (j^2+k^2):=by positivity
    nlinarith only [hsq,y]
   have w : dist p.1 r.1^2+dist p.2 r.2^2 ≤ (sqrt (v ^ 2 + z ^ 2) + sqrt (j ^ 2 + k ^ 2)) ^ 2:=by
    rw [add_sq, sQ (by positivity), sQ (by positivity)]
    have h1 : (v + j) ^ 2 + (z + k) ^ 2 = (v ^ 2 + z ^ 2) + (j ^ 2 + k ^ 2) + 2 * (v * j + z * k) :=
      by
     ring
    linarith
   exact (qL w).trans_eq (sqrt_sq (by positivity))
  eq_of_dist_eq_zero {p q} h := by
   have hsq : dist p.1 q.1^2+dist p.2 q.2^2=0:=by
    have:=gA (· ^ 2) h;simpa [sQ (aD (qO _) (qO _))] using this
   have h1 : dist p.1 q.1=0:=sq_eq_zero_iff.mp (by linarith [qO (dist p.1 q.1),qO (dist p.2 q.2)])
   have h2 : dist p.2 q.2=0:=sq_eq_zero_iff.mp (by linarith [qO (dist p.1 q.1),qO (dist p.2 q.2)])
   exact xP (dist_eq_zero.mp h1) (dist_eq_zero.mp h2)

instance instNonemptyL2Prod (X Y : Type*) [Nonempty X] [Nonempty Y] :
    Nonempty (L2Prod X Y) :=
  ⟨(Classical.arbitrary X,Classical.arbitrary Y)⟩
private theorem Qc {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p q : L2Prod X Y) :
    dist p q ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 :=
  sQ (aD (qO _) (qO _))

instance instCompleteSpaceL2Prod (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] : CompleteSpace (L2Prod X Y) := by
 refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
 have c : CauchySeq (fun n => (u n).1):=by
  rw [rC];intro ε hε;obtain ⟨N,hN⟩:=rC.mp hu ε hε
  refine ⟨N,fun p hp q hq => ?_⟩;have z : dist (u p).1 (u q).1 ≤ dist (u p) (u q):=by
   rw [← sqrt_sq (dO (x:=(u p).1))];exact qL (by linarith [qO (dist (u p).2 (u q).2)])
  exact lt_of_le_of_lt z (hN p hp q hq)
 have b : CauchySeq (fun n => (u n).2):=by
  rw [rC];intro ε hε;obtain ⟨N,hN⟩:=rC.mp hu ε hε
  refine ⟨N,fun p hp q hq => ?_⟩;have z : dist (u p).2 (u q).2 ≤ dist (u p) (u q):=by
   rw [← sqrt_sq (dO (x:=(u p).2))];exact qL (by linarith [qO (dist (u p).1 (u q).1)])
  exact lt_of_le_of_lt z (hN p hp q hq)
 obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete c
 obtain ⟨y,hy⟩:=cauchySeq_tendsto_of_complete b
 refine ⟨(x,y),rD.mpr fun ε hε => ?_⟩;have hδ : 0 < ε / 2:=half_pos hε
 obtain ⟨w,j⟩:=rD.mp hx (ε / 2) hδ
 obtain ⟨v,k⟩:=rD.mp hy (ε / 2) hδ;refine ⟨max w v,fun n hn => ?_⟩
 have h1:=j n (le_of_max_le_left hn);have h2:=k n (x2 hn)
 let xy : L2Prod X Y:=(x,y);have hsq : dist (u n) xy^2 < ε ^ 2:=by
  rw [Qc (u n) xy];change dist (u n).1 x^2+dist (u n).2 y^2 < ε ^ 2
  nlinarith [dO (x:=(u n).1) (y:=x),dO (x:=(u n).2) (y:=y)]
 change dist (u n) xy < ε;nlinarith [dO (x:=u n) (y:=xy)]

/-- Tensorization of `CAT(0)` geometry and exact additivity of all five Walsh-Fourier and Laplacian
functionals under `ℓ₂` metric products, yielding dimension-free constant-`C` Bessel inheritance
(`max C₁ C₂`) and in particular `walshEnergy f ≤ (5 / 2) * cubeVariance f` on every finite
`ℓ₂`-product of complete `ℝ`-trees and Hilbert-log spaces (including all right-angled
buildings/products of trees with `ℝ^d × ℍ^{m₁} × ⋯ × ℍ^{m_k}`). -/
theorem l2Prod_cat0_and_bessel (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] [Nonempty X] [Nonempty Y]
    (hX : IsCAT0 X) (hY : IsCAT0 Y) :
    IsCAT0 (L2Prod X Y) ∧
    (∀ {n : ℕ} (f : Cube n → L2Prod X Y),
      cubeVariance f = cubeVariance (fun x => (f x).1) + cubeVariance (fun x => (f x).2) ∧
      walshEnergy f = walshEnergy (fun x => (f x).1) + walshEnergy (fun x => (f x).2) ∧
      halfCubeEnergy f = halfCubeEnergy (fun x => (f x).1) + halfCubeEnergy (fun x => (f x).2) ∧
      posHalfCubeEnergy f =
        posHalfCubeEnergy (fun x => (f x).1) + posHalfCubeEnergy (fun x => (f x).2) ∧
      laplacianWalshEnergy f =
        laplacianWalshEnergy (fun x => (f x).1) + laplacianWalshEnergy (fun x => (f x).2) ∧
      laplacianEnergy f = laplacianEnergy (fun x => (f x).1) + laplacianEnergy (fun x => (f x).2)) ∧
    (IsRTree X → HasHilbertLog Y → ∀ {n : ℕ}, 1 ≤ n → ∀ f : Cube n → L2Prod X Y,
      walshEnergy f ≤ (5/2 : ℝ) * cubeVariance f ∧
      halfCubeEnergy f ≤ (3 + 2 * Real.sqrt 2) * cubeVariance f ∧
      laplacianWalshEnergy f ≤ (5/2 : ℝ) * (n : ℝ) ^ 2 * cubeVariance f ∧
      laplacianWalshEnergy f ≤ (5/2:ℝ) * (n : ℝ) ^ 2 * laplacianEnergy f) := by
 have s : IsCAT0 (L2Prod X Y):=by
  intro p q;obtain ⟨u,qg,qf,qe⟩:=hX p.1 q.1;obtain ⟨w,qd,qc,qb⟩:=hY p.2 q.2
  refine ⟨fun t => (u t,w t),xP qg qd,xP qf qc,fun z t ht => ?_⟩
  let q4 : L2Prod X Y:=(u t,w t);change dist z q4^2 ≤ _;rw [Qc z q4,Qc z p,Qc z q,Qc p q]
  change dist z.1 (u t)^2+dist z.2 (w t)^2 ≤ _;linarith [qe z.1 t ht,qb z.2 t ht]
 have b : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → L2Prod X Y), barycenter g =
   ((barycenter (fun i => (g i).1), barycenter (fun i => (g i).2)) : L2Prod X Y):=by
  intro ι _ _ g
  let bp : L2Prod X Y:=(barycenter (fun i => (g i).1), barycenter (fun i => (g i).2))
  refine P4 s fun q => ?_;have h1 : ∀ i : ι, dist (g i) bp^2=dist (g i).1 (barycenter (fun j =>
   (g j).1))^2+dist (g i).2 (barycenter (fun j => (g j).2))^2:=fun i => Qc (g i) bp;have h2
   : ∀ i : ι, dist (g i) q^2=dist (g i).1 q.1^2+dist (g i).2 q.2^2:=fun i => Qc (g i) q;
   rw [sC rfl fun i _ => h1 i, sC rfl fun i _ => h2 i, sA,
   sA];exact add_le_add (P3 hX (fun i => (g i).1) q.1) (P3 hY (fun i => (g i).2) q.2)
 have q0 : ∀ {n : ℕ} (f : J n → L2Prod X Y), cubeVariance f=cubeVariance (fun x => (f x).1) +
   cubeVariance (fun x => (f x).2) ∧ walshEnergy f=walshEnergy (fun x => (f x).1)+walshEnergy
   (fun x => (f x).2) ∧ halfCubeEnergy f=halfCubeEnergy (fun x => (f x).1)+halfCubeEnergy (fun x
   => (f x).2) ∧ posHalfCubeEnergy f=posHalfCubeEnergy (fun x => (f x).1)+posHalfCubeEnergy (fun
   x => (f x).2) ∧ laplacianWalshEnergy f=laplacianWalshEnergy (fun x => (f x).1) +
   laplacianWalshEnergy (fun x => (f x).2) ∧ laplacianEnergy f =
   laplacianEnergy (fun x => (f x).1)+laplacianEnergy (fun x => (f x).2):=by
  intro n f;set v : J n → X:=fun x => (f x).1;set k : J n → Y:=fun x => (f x).2
  have q3 : barycenter f=(barycenter v,barycenter k):=b f
  have m : ∀ S : Finset (J n), S.Nonempty → subsetBarycenter f S=(subsetBarycenter v S,
    subsetBarycenter k S):=fun S hS => by
   have _ : Nonempty {y : J n // y ∈ S}:=hS.to_subtype
   exact b (fun x : {y : J n // y ∈ S} => f x.1)
  have q5 : ∀ {A : Finset (Fin n)}, A.Nonempty → walshCoeffSq f A=walshCoeffSq v A+walshCoeffSq
    k A:=fun {A} hA => by
   unfold walshCoeffSq;have q9:=@Qc X Y _ _ (subsetBarycenter v (posHalf A), subsetBarycenter k
     (posHalf A)) (subsetBarycenter v (negHalf A), subsetBarycenter k (negHalf A))
   rw [m (posHalf A) (Pl A),m (negHalf A) (Pm hA),q9]
   change (1/4:ℝ)*(dist (subsetBarycenter v (posHalf A)) (subsetBarycenter v (negHalf A))^2
    + dist (subsetBarycenter k (posHalf A)) (subsetBarycenter k (negHalf A)) ^ 2) = _; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold cubeVariance
    have q2 : ∀ x : J n, dist (f x) (barycenter f) ^ 2 = dist (v x) (barycenter v) ^ 2 + dist (k
      x) (barycenter k)^2:=fun x => by
     rw [q3]; exact Qc (f x) ((barycenter v,barycenter k) : L2Prod X Y)
    simp_rw [q2, sA, mH]
  · unfold walshEnergy;rw [← sA];exact sC rfl fun A hA => q5 (mF.mp hA).2
  · unfold halfCubeEnergy;rw [← mH,← sA]
    congr 1;refine sC rfl fun A hA => ?_;have qa:=(mF.mp hA).2
    rw [m (posHalf A) (Pl A), m (negHalf A) (Pm qa), q3, Qc ((subsetBarycenter v (posHalf A),
     subsetBarycenter k (posHalf A)) : L2Prod X Y) ((barycenter v,barycenter k) : L2Prod X Y), Qc
     ((subsetBarycenter v (negHalf A), subsetBarycenter k (negHalf A)) : L2Prod X Y) ((barycenter v,
     barycenter k) : L2Prod X Y)]; dsimp only; ring
  · unfold posHalfCubeEnergy;rw [← sA];refine sC rfl fun A hA => ?_
    rw [m (posHalf A) (Pl A), q3, Qc ((subsetBarycenter v (posHalf A), subsetBarycenter k (posHalf
     A)) : L2Prod X Y) ((barycenter v,barycenter k) : L2Prod X Y)]
  · unfold laplacianWalshEnergy;rw [← sA];refine sC rfl fun A hA => ?_;rw [q5 (mF.mp hA).2,mH]
  · by_cases q6 : n=0
    · subst q6; simp [laplacianEnergy]
    · have _ : Nonempty (Fin n):=⟨⟨0,Nat.pos_of_ne_zero q6⟩⟩;unfold laplacianEnergy
      have q2 : ∀ x : J n, dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j))) ^ 2 =
        dist (v x) (barycenter (fun j : Fin n => v (flipCoord x j))) ^ 2 + dist (k x) (barycenter
        (fun j : Fin n => k (flipCoord x j)))^2:=fun x => by
       rw [b (fun j : Fin n => f (flipCoord x j))]; exact Qc (f x) ((barycenter (fun j => v
        (flipCoord x j)), barycenter (fun j => k (flipCoord x j))) : L2Prod X Y)
      simp_rw [q2, sA, mH]
 refine ⟨s,q0,fun hTX hLY n hn f => ?_⟩;obtain ⟨hv,hw,hh,_,q7,q8⟩:=q0 f
 have h1:=rtree_bessel hn X hTX (fun x => (f x).1)
 have h2:=hilbertLog_bessel hn Y hY hLY (fun x => (f x).2)
 have c : 0 ≤ cubeVariance (fun x => (f x).2):=by unfold cubeVariance;positivity
 have d : 0 ≤ laplacianEnergy (fun x => (f x).2):=by unfold laplacianEnergy;positivity
 have q1 : 0 ≤ sqrt 2:=qN 2;refine ⟨by linarith [h1.1,h2.1,h2.2.1],?_,?_,?_⟩
 · rw [hh,hv,mH]
   have : cubeVariance (fun x => (f x).2) ≤ (3+2*sqrt 2)*cubeVariance (fun x => (f x).2):=by
    nlinarith only [q1,c]
   linarith [h1.2.1,h2.2.1]
 · rw [q7,hv,mH];have : (n : ℝ)^2*cubeVariance (fun x => (f x).2) ≤
    (5/2:ℝ) * (n : ℝ) ^ 2 * cubeVariance (fun x => (f x).2) := by
    linarith [mO (qO (n : ℝ)) c]
   linarith [h1.2.2.1,h2.2.2.1]
 · rw [q7,q8,mH];have : (n : ℝ)^2*laplacianEnergy (fun x => (f x).2) ≤
    (5/2:ℝ) * (n : ℝ) ^ 2 * laplacianEnergy (fun x => (f x).2) := by
    linarith [mO (qO (n : ℝ)) d]
   linarith [h1.2.2.2,h2.2.2.2]

/-! ## Section 9: Metric Star-Trees, Complete Spectral Collapse, and the Sharp Tripod Threshold -/

/-- The metric star-tree `StarTree ι` over any ray-index type `ι`, obtained by gluing one copy of
`[0, ∞)` per `r : ι` at a common origin `(none, 0)`, with metric `|a - b|` on the same ray and `a +
b` on distinct rays. -/
def StarTree (ι : Type*) : Type _ :=
  {p : Option ι × ℝ // (p.1=none → p.2=0) ∧ (p.1 ≠ none → 0 < p.2)}
private def Qd {ι : Type*} : StarTree ι :=
  ⟨(none,0),fun _ => rfl,fun h => False.elim (h rfl)⟩
private def Qe {ι : Type*} (r : ι) {a : ℝ} (ha : 0 < a) : StarTree ι :=
  ⟨(some r,a),fun h => absurd h (J9 r),fun _ => ha⟩
private theorem Qf {ι : Type*} (p : StarTree ι) : 0 ≤ p.1.2 := by
 by_cases h : p.1.1=none
 · rw [p.2.1 h]
 · exact (p.2.2 h).le
private theorem Qg {ι : Type*} {p : StarTree ι} (h : p.1.2 = 0) : p = Qd := by
 have hn : p.1.1=none:=by by_contra hne;linarith [p.2.2 hne]
 exact xS (xP hn h)

/-- The `0`-hyperbolic metric on `StarTree ι`. -/
noncomputable instance instMetricSpaceStarTree (ι : Type*) : MetricSpace (StarTree ι) where
  dist p q :=
    @ite ℝ (p.1.1 = q.1.1) (Classical.propDecidable _) |p.1.2 - q.1.2| (p.1.2 + q.1.2)
  dist_self p := by simp
  dist_comm p q := by
   by_cases h : p.1.1=q.1.1
   · rw [iP h,iP h.symm,M5]
   · rw [iG h,iG (nY h),aR]
  dist_triangle p q r := by
   have hp:=Qf p;have hq:=Qf q;have hr:=Qf r
   by_cases j : p.1.1=q.1.1 <;> by_cases k : q.1.1=r.1.1
   · rw [iP j,iP k,iP (j.trans k)];exact abs_sub_le p.1.2 q.1.2 r.1.2
   · have z : p.1.1 ≠ r.1.1:=fun h => k (j.symm.trans h);rw [iP j,iG k,iG z]
     rcases abs_cases (p.1.2 - q.1.2) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
   · have z : p.1.1 ≠ r.1.1:=fun h => j (h.trans k.symm);rw [iG j,iP k,iG z]
     rcases abs_cases (q.1.2 - r.1.2) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
   · rw [iG j,iG k]
     by_cases z : p.1.1 = r.1.1
     · rw [iP z]; rcases abs_cases (p.1.2 - r.1.2) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
     · rw [iG z]; linarith
  eq_of_dist_eq_zero {p q} h := by
   by_cases v : p.1.1=q.1.1
   · rw [iP v] at h;exact xS (xP v (sub_eq_zero.mp (abs_eq_zero.mp h)))
   · rw [iG v] at h;have y : p.1.2=0:=by linarith [Qf p,Qf q]
     have w : q.1.2=0:=by linarith [Qf p,Qf q]
     exact (Qg y).trans (Qg w).symm

instance instNonemptyStarTree (ι : Type*) : Nonempty (StarTree ι) := ⟨Qd⟩
private theorem Qh {ι : Type*} (p q : StarTree ι) :
    dist p q = @ite ℝ (p.1.1=q.1.1) (Classical.propDecidable _) |p.1.2 - q.1.2| (p.1.2+q.1.2):=rfl
private theorem Qi {ι : Type*} {p q : StarTree ι} (h : p.1.1 = q.1.1) : dist p q = |p.1.2 - q.1.2|
  := by
 rw [Qh];exact @iP _ (Classical.propDecidable _) h ℝ _ _
private theorem Qj {ι : Type*} (r : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dist (Qe r ha) (Qe r hb) = |a - b| :=
  Qi rfl
private theorem Qk {ι : Type*} {p q : StarTree ι} (h : p.1.1 ≠ q.1.1) : dist p q = p.1.2 + q.1.2 :=
  by
  rw [Qh];exact @iG _ (Classical.propDecidable _) h ℝ _ _
private theorem Ql {ι : Type*} (p : StarTree ι) : dist p Qd = p.1.2 := by
 by_cases h : p.1.1=none
 · rw [Qi (p:=p) (q:=Qd) h,p.2.1 h];simp [Qd]
 · rw [Qk (p:=p) (q:=Qd) h];simp [Qd]
private theorem Qm {ι : Type*} (p q : StarTree ι) : |p.1.2 - q.1.2| ≤ dist p q := by
 rw [Qh];split_ifs
 · exact lR
 · rcases abs_cases (p.1.2 - q.1.2) with ⟨_,_⟩ | ⟨_,_⟩ <;>
    linarith [Qf p, Qf q]

instance instCompleteSpaceStarTree (ι : Type*) : CompleteSpace (StarTree ι) := by
 refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
 have d : CauchySeq (fun n => (u n).1.2):=rC.mpr fun ε hε => by
  obtain ⟨N,hN⟩:=rC.mp hu ε hε
  exact ⟨N, fun p hp q hq => by
   rw [Real.dist_eq];exact lt_of_le_of_lt (Qm (u p) (u q)) (hN p hp q hq)⟩
 obtain ⟨a,ha⟩:=cauchySeq_tendsto_of_complete d
 have w : 0 ≤ a:=ge_of_tendsto ha (E2 fun n => Qf (u n));rcases eL w with rfl | j
 · refine ⟨Qd,rD.mpr fun ε hε => ?_⟩
   obtain ⟨N,hN⟩:=rD.mp ha ε hε;refine ⟨N,fun n hn => ?_⟩;have h:=hN n hn
   rw [Real.dist_eq,bZ,aG (Qf (u n))] at h;rwa [Ql]
 · obtain ⟨s,c⟩:=rD.mp ha (a/2) (half_pos j)
   obtain ⟨m,b⟩:=rC.mp hu (a/2) (half_pos j);set N:=max s m
   have k : ∀ n ≥ N, a/2 < (u n).1.2:=fun n hn => by
    have h:=c n (le_of_max_le_left hn);rw [Real.dist_eq] at h;linarith [(abs_lt.mp h).1]
   have z : ∃ r : ι, (u N).1.1=some r:=by
    cases hc : (u N).1.1 with
    | none => linarith [(u N).2.1 hc, k N lR]
    | some r => exact ⟨r, rfl⟩
   obtain ⟨r,hr⟩:=z;have v : ∀ n ≥ N, (u n).1.1=some r:=fun n hn => by
    by_contra hne;have hd:=b n (x2 hn) N (rX _ _)
    rw [Qh, iG (fun h => hne (h.trans hr))] at hd; linarith [k n hn, k N lR]
   refine ⟨Qe r j,rD.mpr fun ε hε => ?_⟩
   obtain ⟨g,y⟩:=rD.mp ha ε hε;refine ⟨max N g,fun n hn => ?_⟩
   rw [Qi (p:=u n) (q:=Qe r j) (v n (le_of_max_le_left hn))];exact y n (x2 hn)

/-- Every `StarTree ι` is a complete `ℝ`-tree (both `CAT(0)` and `0`-hyperbolic). -/
theorem starTree_isRTree (ι : Type*) : IsRTree (StarTree ι) := by
 have qa : ∀ w x y z : StarTree ι,
  dist w x+dist y z ≤ max (dist w y+dist x z) (dist w z+dist x y):=by
  intro w x y z;have qc : ∀ p q : StarTree ι, dist p q ≤ p.1.2+q.1.2:=fun p q => by
   rw [Qh];split_ifs
   · rcases abs_cases (p.1.2 - q.1.2) with ⟨_,_⟩ | ⟨_,_⟩ <;>
      linarith [Qf p, Qf q]
   · exact lR
  have q7 : ∀ a b c d : StarTree ι, a.1.1 ≠ c.1.1 → b.1.1 ≠ d.1.1 → dist a b+dist c d ≤ dist a c +
    dist b d:=fun a b c d hac hbd => by
   have h1:=qc a b;have h2:=qc c d;rw [Qh a c,iG hac,Qh b d,iG hbd];linarith
  by_cases q6 : w.1.1=y.1.1 <;> by_cases q2 : x.1.1=z.1.1
  · by_cases q3 : w.1.1=z.1.1
    · have q4 : w.1.1=x.1.1:=q3.trans q2.symm;have q5 : y.1.1=z.1.1:=q6.symm.trans q3
      have q1 : x.1.1=y.1.1:=q4.symm.trans q6
      simp only [Qh, iP q4, iP q5, iP q6, iP q2, iP q3, iP q1]
      set a:=w.1.2;set b:=x.1.2;set c:=y.1.2;set d:=z.1.2
      rcases abs_cases (a - b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
       rcases abs_cases (c - d) with ⟨_, _⟩ | ⟨_, _⟩ <;>
       (by_cases hle' : |a - b| + |c - d| ≤ |a - c| + |b - d|
        · exact xL hle'
        · refine xR ?_
          rcases abs_cases (a - c) with ⟨_, _⟩ | ⟨_, _⟩ <;>
           rcases abs_cases (b - d) with ⟨_, _⟩ | ⟨_, _⟩ <;>
           linarith [le_abs_self (a - d), neg_le_abs (a - d), le_abs_self (b - c), neg_le_abs (b -
             c)])
    · have q1 : x.1.1 ≠ y.1.1:=fun h => q3 (q6.trans (h.symm.trans q2));exact xR
       (by simpa [dC z y, aR (dist w z)] using q7 w x z y q3 q1)
  · have h1:=dT w y x;rw [dC y x] at h1
    by_cases q4 : w.1.1 = x.1.1
    · have q5 : y.1.1 ≠ z.1.1:=fun h => q2 (q4.symm.trans (q6.trans h))
      have q1 : x.1.1=y.1.1:=q4.symm.trans q6
      have q3 : w.1.1 ≠ z.1.1:=fun h => q2 (q4.symm.trans h)
      rw [Qi q6, Qi q4, Qk q5, Qk q2, Qk q3, Qi q1]
      by_cases hle' : |w.1.2 - x.1.2| + (y.1.2 + z.1.2) ≤ |w.1.2 - y.1.2| + (x.1.2 + z.1.2)
      · exact xL hle'
      · refine xR ?_;have:=Qf w;have:=Qf x;have:=Qf y
        rcases abs_cases (w.1.2 - x.1.2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
         rcases abs_cases (w.1.2 - y.1.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
         rcases abs_cases (x.1.2 - y.1.2) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
    · have q1 : x.1.1 ≠ y.1.1:=fun h => q4 (q6.trans h.symm)
      by_cases q3 : w.1.1 = z.1.1
      · have q5 : y.1.1=z.1.1:=q6.symm.trans q3;rw [Qk q4,Qi q5,Qi q6,Qk q2,Qi q3,Qk q1]
        by_cases hyz' : y.1.2 ≤ z.1.2
        · refine xL ?_; rw [aN (by linarith : y.1.2 - z.1.2 ≤ 0)]
          linarith [le_abs_self (w.1.2 - y.1.2)]
        · refine xR ?_; rw [aG (by linarith : 0 ≤ y.1.2 - z.1.2)]
          linarith [le_abs_self (w.1.2 - z.1.2)]
      · exact xR
         (by simpa [dC z y, aR (dist w z)] using q7 w x z y q3 q1)
  · by_cases q4 : w.1.1=x.1.1
    · have q5 : y.1.1 ≠ z.1.1:=fun h => q6 (q4.trans (q2.trans h.symm))
      have q3 : w.1.1=z.1.1:=q4.trans q2;have q1 : x.1.1 ≠ y.1.1:=fun h => q6 (q4.trans h)
      rw [Qk q6, Qi q4, Qk q5, Qi q2, Qi q3, Qk q1]
      by_cases hle' : |w.1.2 - x.1.2| + (y.1.2 + z.1.2) ≤ w.1.2 + y.1.2 + |x.1.2 - z.1.2|
      · exact xL hle'
      · refine xR ?_;have:=Qf w;have:=Qf x;have:=Qf z
        rcases abs_cases (w.1.2 - x.1.2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
         rcases abs_cases (x.1.2 - z.1.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
         rcases abs_cases (w.1.2 - z.1.2) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
    · by_cases q5 : y.1.1 = z.1.1
      · have q1 : x.1.1=y.1.1:=q2.trans q5.symm
        have q3 : w.1.1 ≠ z.1.1:=fun h => q4 (h.trans q2.symm)
        rw [Qk q6, Qk q4, Qi q5, Qi q2, Qk q3, Qi q1]
        by_cases hle' : w.1.2 + x.1.2 + |y.1.2 - z.1.2| ≤ w.1.2 + y.1.2 + |x.1.2 - z.1.2|
        · exact xL hle'
        · refine xR ?_;have:=Qf x;have:=Qf y;have:=Qf z
          rcases abs_cases (y.1.2 - z.1.2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
           rcases abs_cases (x.1.2 - z.1.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
           rcases abs_cases (x.1.2 - y.1.2) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
      · have q3 : w.1.1 ≠ z.1.1:=fun h => q4 (h.trans q2.symm)
        have q1 : x.1.1 ≠ y.1.1:=fun h => q5 (h.symm.trans q2);exact xR
         (by simpa [dC z y, aR (dist w z)] using q7 w x z y q3 q1)
  · exact xL (q7 w x y z q6 q2)
 refine ⟨fun x y => ?_,qa⟩
 have q0 : ∀ (m : ℝ → StarTree ι), m 0=x → m 1=y → (∀ t ∈ Set.Icc (0:ℝ) 1, dist x (m t)=t *
   dist x y ∧ dist y (m t)=(1 - t)*dist x y) → ∀ z : StarTree ι, ∀ t ∈ Set.Icc (0:ℝ) 1, dist z
   (m t)^2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  intro m _ _ ql z t ht;obtain ⟨qr,qq⟩:=ql t ht;set d:=dist x y;have h4:=qa z (m t) x y
  rw [dC (m t) x,dC (m t) y,qr,qq] at h4;rcases le_max_iff.mp h4 with h1 | h2
  · have qc : dist z (m t) ≤ dist z x - t*d:=by linarith
    have qj := pW dO qc 2; have qo : dist z x - d ≤ dist z y:=by
     have:=dT z y x;rw [dC y x] at this;linarith
    have qb : (dist z x - d) ^ 2 ≤ dist z y ^ 2:=by
     have qh : d ≤ dist z x+dist z y:=by simpa [d,dC x z] using dT x z y
     nlinarith only [qo,qh]
    have hm:=mL qb ht.1;nlinarith only [qj,hm]
  · have qc : dist z (m t) ≤ dist z y - (1 - t)*d:=by linarith
    have qj:=pW dO qc 2;have qo : dist z y - d ≤ dist z x:=by have:=dT z x y;linarith
    have qb : (dist z y - d) ^ 2 ≤ dist z x ^ 2:=by
     have qh : d ≤ dist z x+dist z y:=by simpa [d,dC x z] using dT x z y
     nlinarith only [qo,qh]
    have hm:=mL qb (by linarith [ht.2] : 0 ≤ 1 - t);nlinarith only [qj,hm]
 by_cases q1 : x.1.1=y.1.1
 · let m : ℝ → StarTree ι := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then if hr : (1 - t) * x.1.2 + t * y.1.2 = 0 then Qd else ⟨(x.1.1,
      (1 - t) * x.1.2 + t * y.1.2), fun hn => by
      exfalso; apply hr; rw [x.2.1 hn, y.2.1 (q1.symm.trans hn)]; ring,
      fun _ => t3 (aD (mO (by linarith [ht.2]) (Qf x)) (mO ht.1
        (Qf y))) (nY hr)⟩
    else x
   have hγ : ∀ t (ht : t ∈ Set.Icc (0:ℝ) 1), ((1 - t)*x.1.2+t*y.1.2=0 → m t=Qd) ∧ (∀ hr
     : (1 - t) * x.1.2 + t * y.1.2 ≠ 0, (m t).1.1 = x.1.1 ∧ (m t).1.2 = (1 - t) * x.1.2 + t * y.1.2)
     := fun t ht => ⟨fun hr => (fD ht).trans (fD hr), fun hr => by
      let pt : StarTree ι := ⟨(x.1.1, (1 - t)*x.1.2+t*y.1.2),
       fun hn => False.elim (hr (by rw [x.2.1 hn, y.2.1 (q1.symm.trans hn)]; ring)),
       fun _ => t3 (aD (mO (by linarith [ht.2]) (Qf x)) (mO ht.1
         (Qf y))) (nY hr)⟩
      have h1 : m t=pt:=(fD ht).trans (gD hr)
      rw [h1]; exact ⟨rfl, rfl⟩⟩
   have h0 : m 0=x:=by
    by_cases hr : (1 - (0 : ℝ)) * x.1.2 + 0 * y.1.2 = 0
    · rw [(hγ 0 ⟨lR,z1⟩).1 hr]; exact (Qg (by linarith : x.1.2 = 0)).symm
    · obtain ⟨a,b⟩:=(hγ 0 ⟨lR,z1⟩).2 hr;exact xS (xP a (by linarith))
   have h1 : m 1=y:=by
    by_cases hr : (1 - (1 : ℝ)) * x.1.2 + 1 * y.1.2 = 0
    · rw [(hγ 1 ⟨z1,lR⟩).1 hr]; exact (Qg (by linarith : y.1.2 = 0)).symm
    · obtain ⟨a,b⟩:=(hγ 1 ⟨z1,lR⟩).2 hr;exact xS (xP (a.trans q1) (by linarith))
   refine ⟨m,h0,h1,q0 m h0 h1 fun t ht => ?_⟩;rw [Qi q1]
   by_cases hr : (1 - t)*x.1.2+t*y.1.2=0
   · rw [(hγ t ht).1 hr,Ql,Ql];have qn : 0 ≤ (1 - t)*x.1.2:=mO (by linarith [ht.2]) (Qf x)
     have qg : 0 ≤ t*y.1.2:=mO ht.1 (Qf y);rcases eL ht.1 with rfl | ht0
     · have q2 : x.1.2=0:=by linarith
       simp [q2, aG (Qf y)]
     rcases eL ht.2 with rfl | ht1
     · have q5 : y.1.2=0:=by linarith
       simp [q5, aG (Qf x)]
     have q2 : x.1.2=0:=by nlinarith only [hr,qn,qg,ht1]
     have q5 : y.1.2=0:=by nlinarith only [hr,qn,qg,ht0]
     simp [q2, q5]
   · obtain ⟨a,b⟩:=(hγ t ht).2 hr
     refine ⟨(Qi a.symm).trans ?_, (Qi (q1.symm.trans a.symm)).trans ?_⟩
     · rw [b, show x.1.2 - ((1 - t) * x.1.2 + t * y.1.2) = t * (x.1.2 - y.1.2) by ring, aT,
        aG ht.1]
     · rw [b, show y.1.2 - ((1 - t) * x.1.2 + t * y.1.2) = -(1 - t) * (x.1.2 - y.1.2) by ring,
        aT, aK, aG (by linarith [ht.2])]
 · set L:=x.1.2+y.1.2;let m : ℝ → StarTree ι := fun t =>
    if ht : t ∈ Set.Icc (0:ℝ) 1 then let s:=t*L
     if qe : 0 < x.1.2 - s then ⟨(x.1.1,x.1.2 - s), fun hn => by
       have qn:=x.2.1 hn;have qp : 0 ≤ s:=mO ht.1 (aD (Qf x) (Qf y));linarith,
       fun _ => qe⟩
     else if qf : 0 < s - x.1.2 then ⟨(y.1.1,s - x.1.2), fun hn => by
       have qg:=y.2.1 hn;have qk : s ≤ L:=mul_le_of_le_one_left (aD (Qf x) (Qf y)) ht.2
       dsimp only [L] at qk; linarith,
       fun _ => qf⟩
     else Qd
    else x
   have q9:=Qf x;have q8:=Qf y
   have hγ : ∀ t (ht : t ∈ Set.Icc (0:ℝ) 1), (0 < x.1.2 - t*L → (m t).1.1=x.1.1 ∧ (m t).1.2 =
     x.1.2 - t * L) ∧ (¬0 < x.1.2 - t * L → 0 < t * L - x.1.2 → (m t).1.1 = y.1.1 ∧ (m t).1.2 = t *
     L - x.1.2) ∧ (¬0 < x.1.2 - t*L → ¬0 < t*L - x.1.2 → m t=Qd):=fun t ht => ⟨fun s1 => by
     let pt : StarTree ι := ⟨(x.1.1,x.1.2 - t*L),
      fun hn => by linarith [x.2.1 hn, mO ht.1 (aD q9 q8)], fun _ => s1⟩
     have h1 : m t=pt:=(fD ht).trans (fD s1);rw [h1];exact ⟨rfl,rfl⟩,
     fun s1 s2 => by
      let pt : StarTree ι := ⟨(y.1.1,t*L - x.1.2), fun hn => by
        have qg : y.1.2=0:=y.2.1 hn
        have : t*L ≤ x.1.2:=by dsimp only [L];rw [qg,aZ2];nlinarith only [ht.2,Qf x]
        linarith, fun _ => s2⟩
      have h1 : m t=pt:=(fD ht).trans ((gD s1).trans (fD s2))
      rw [h1]; exact ⟨rfl, rfl⟩,
     fun s1 s2 => (fD ht).trans ((gD s1).trans (gD s2))⟩
   have h0 : m 0=x:=by
    by_cases s1 : 0 < x.1.2 - (0 : ℝ) * L
    · obtain ⟨a,b⟩:=(hγ 0 ⟨lR,z1⟩).1 s1;exact xS (xP a (by linarith))
    · rw [(hγ 0 ⟨lR,z1⟩).2.2 s1 (by linarith)]; exact (Qg (by linarith : x.1.2 = 0)).symm
   have h1 : m 1=y:=by
    have s1 : ¬0 < x.1.2 - (1:ℝ)*L:=by dsimp only [L];linarith
    by_cases s2 : 0 < (1 : ℝ) * L - x.1.2
    · obtain ⟨a,b⟩:=(hγ 1 ⟨z1,lR⟩).2.1 s1 s2;exact xS (xP a (by dsimp only [L] at b;linarith))
    · rw [(hγ 1 ⟨z1,lR⟩).2.2 s1 s2]
      exact (Qg (by dsimp only [L] at s2; linarith : y.1.2 = 0)).symm
   refine ⟨m,h0,h1,q0 m h0 h1 fun t ht => ?_⟩;rw [Qk q1]
   have qd : 0 ≤ t*L:=mO ht.1 (aD q9 q8)
   by_cases qe : 0 < x.1.2 - t*L
   · obtain ⟨a,b⟩:=(hγ t ht).1 qe
     refine ⟨(Qi a.symm).trans ?_, (Qk (a.trans_ne q1).symm).trans ?_⟩
     · rw [b, show x.1.2 - (x.1.2 - t * L) = t * L by ring, aG qd]
     · rw [b]; dsimp only [L]; ring
   · by_cases qf : 0 < t*L - x.1.2
     · obtain ⟨a,b⟩:=(hγ t ht).2.1 qe qf
       refine ⟨(Qk (fun k => q1 (k.trans a))).trans ?_, (Qi a.symm).trans ?_⟩
       · rw [b]; ring
       · rw [b, show y.1.2 - (t * L - x.1.2) = (1 - t) * L by dsimp only [L]; ring, aG
          (mO (by linarith [ht.2]) (aD q9 q8))]
     · rw [(hγ t ht).2.2 qe qf,Ql,Ql];have qm : t*L=x.1.2:=by linarith
       exact ⟨qm.symm, by dsimp only [L] at qm ⊢; linarith⟩
private noncomputable def Qn {ι α : Type*} [Fintype α] (g : α → StarTree ι) (r : ι) : ℝ :=
  ∑ a : α, @ite ℝ ((g a).1.1=some r) (Classical.propDecidable _) (g a).1.2 0
private noncomputable def Qo {ι α : Type*} [Fintype α] (g : α → StarTree ι) : ℝ :=
  ∑ a : α, (g a).1.2
private theorem Qp {ι α : Type*} [Fintype α] (g : α → StarTree ι) (r : ι) {t : ℝ} (ht : 0 < t) : (∑
  a : α, dist (g a) (Qe r ht)^2) - ∑ a : α, (g a).1.2^2=(Fintype.card α : ℝ)*t^2 - 2*t *
  (2*Qn g r - Qo g):=by
 have k : ∀ a : α, dist (g a) (Qe r ht)^2 - (g a).1.2^2=t^2 - 2*t*(2*(@ite ℝ ((g
   a).1.1=some r) (Classical.propDecidable _) (g a).1.2 0) - (g a).1.2):=fun a => by
  by_cases h : (g a).1.1=some r
  · rw [Qi (q:=Qe r ht) h,@iP _ (Classical.propDecidable _) h ℝ _ _]
    change |(g a).1.2 - t| ^ 2 - (g a).1.2 ^ 2 = _; rw [qA]; ring
  · rw [Qk (q:=Qe r ht) h,@iG _ (Classical.propDecidable _) h ℝ _ _]
    change ((g a).1.2 + t) ^ 2 - (g a).1.2 ^ 2 = _; ring
 rw [← sB, sC rfl fun a _ => k a, sB, ← mS, sB, ←
  mS];simp [Qn,Qo]
private theorem Qq {ι α : Type*} [Fintype α] (g : α → StarTree ι) {r₁ r₂ : ι} (hne : r₁ ≠ r₂) : Qn g
  r₁ + Qn g r₂ ≤ Qo g:=by
 unfold Qn Qo;rw [← sA];refine sL fun a _ => ?_
 by_cases h1 : (g a).1.1=some r₁
 · have h2 : (g a).1.1 ≠ some r₂ := fun h => hne (oJ (h1.symm.trans h));rw [iP h1,iG h2,aZ2]
 · rw [iG h1,zA];split_ifs
   · exact lR
   · exact Qf (g a)
private theorem Qr {ι α : Type*} [Fintype α] [Nonempty α] (g : α → StarTree ι) (h : ∀ r : ι, 2 * Qn
  g r ≤ Qo g) : barycenter g=Qd:=by
 refine P4 (starTree_isRTree ι).1 fun q => ?_;simp_rw [Ql];cases hq : q.1.1 with
 | none =>
  have : q=Qd:=xS (xP hq (q.2.1 hq));subst this;simp_rw [Ql];exact lR
 | some r =>
  have ht : 0 < q.1.2:=q.2.2 (by simp [hq]);have k : q=Qe r ht:=xS (xP hq rfl)
  rw [k];have j:=Qp g r ht;have h1 : 2*Qn g r - Qo g ≤ 0:=by linarith [h r]
  have h2 : 0 ≤ (Fintype.card α : ℝ)*q.1.2^2:=by positivity
  nlinarith only [j,h1,h2,ht]
private theorem Qs {ι α : Type*} [Fintype α] [Nonempty α] (g : α → StarTree ι) (r : ι) (h : Qo g < 2
  * Qn g r) : barycenter g=Qe r (a:=(2*Qn g r - Qo g)/(Fintype.card α : ℝ)) (vP
  (by linarith) (nZ.mpr Fintype.card_pos)):=by
 have v : (0:ℝ) < Fintype.card α := nZ.mpr Fintype.card_pos
 set z:=(2*Qn g r - Qo g)/(Fintype.card α : ℝ);have y : 0 < z:=vP (by linarith) v
 have m : (Fintype.card α : ℝ)*z=2*Qn g r - Qo g:=dV _ v.ne'
 refine P4 (starTree_isRTree ι).1 fun q => ?_;have w:=Qp g r y;rw [← m] at w
 have b : (∑ a : α, dist (g a) (Qe r y)^2) - ∑ a : α, (g a).1.2^2=-(Fintype.card α : ℝ)*z ^ 2:=by
  linarith
 have p : -(Fintype.card α : ℝ)*z^2 ≤ 0:=by nlinarith only [v,qO z]
 cases hq : q.1.1 with
 | none =>
  have : q=Qd:=xS (xP hq (q.2.1 hq));subst this;simp_rw [Ql];linarith
 | some r' =>
  have ht : 0 < q.1.2:=q.2.2 (by simp [hq])
  have n : q=Qe r' ht:=xS (xP hq rfl);rw [n];have u:=Qp g r' ht
  by_cases c : r'=r
  · subst c;rw [← m] at u;have : 0 ≤ (Fintype.card α : ℝ)*(q.1.2 - z)^2:=by positivity
    nlinarith only [b,u,this]
  · have d:=Qq g (nY c);have hle : 2*Qn g r' - Qo g ≤ 0:=by linarith
    have : 0 ≤ (Fintype.card α : ℝ)*q.1.2^2:=by positivity
    nlinarith only [b,p,u,hle,this,ht]
private theorem Qt {ι α : Type*} [Fintype α] [Nonempty α] (g : α → StarTree ι) : barycenter g = Qd ↔
  ∀ r : ι, 2*Qn g r ≤ Qo g:=by
 refine ⟨fun hb r => ?_,Qr g⟩;by_contra hgt;have k:=Qs g r (lt_of_not_ge hgt);rw [hb] at k
 exact absurd (gA (fun p : StarTree ι => p.1.1) k).symm (J9 r)
private theorem Qu {n : ℕ} {ι : Type*} (f : J n → StarTree ι) {S : Finset (J n)} (hS :
  S.Nonempty) (h : ∀ r : ι, 2*(∑ x ∈ S, @ite ℝ ((f x).1.1=some r) (Classical.propDecidable _) (f
  x).1.2 0) ≤ ∑ x ∈ S, (f x).1.2) : subsetBarycenter f S=Qd:=by
 have _ : Nonempty {y : J n // y ∈ S}:=hS.to_subtype
 refine Qr (fun x : {y : J n // y ∈ S} => f x.1) fun r => ?_;unfold Qn Qo
 rw [uA, sT S (fun x => @ite ℝ ((f x).1.1=some r) (Classical.propDecidable _)
  (f x).1.2 0), sT S (fun x => (f x).1.2)];exact h r
private theorem Qv {m n : ℕ} (hmn : m ≤ n) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (hX : IsCAT0 X) (f₀ : J m → X) :
    let f : J n → X:=fun x => f₀ (fun i : Fin m => x ⟨i.1,Nat.lt_of_lt_of_le i.2 hmn⟩)
    barycenter f = barycenter f₀ ∧
    cubeVariance f = cubeVariance f₀ ∧
    walshEnergy f = walshEnergy f₀ ∧
    halfCubeEnergy f = halfCubeEnergy f₀ ∧
    posHalfCubeEnergy f = posHalfCubeEnergy f₀ ∧
    laplacianWalshEnergy f = laplacianWalshEnergy f₀ := by
 intro f;let q8 : Fin m ↪ Fin n :=
  ⟨fun i => ⟨i.1,Nat.lt_of_lt_of_le i.2 hmn⟩, fun _ _ h => xF (Fin.mk.inj h)⟩
 let q1 : J n ≃ J m × J (n - m) :=
  { toFun:=fun x => (fun i => x (q8 i), fun j => x ⟨m+j.1,by omega⟩)
    invFun:=fun p k => if hk : k.1 < m then p.1 ⟨k.1,hk⟩ else p.2 ⟨k.1 - m,by omega⟩
    left_inv:=fun x => by
     ext k; dsimp only [q8]; split_ifs with hk
     · rfl
     · congr 1; exact xF (by simp; omega)
    right_inv:=fun ⟨u,v⟩ => by
     apply xP
     · ext i; exact fD i.2
     · ext j;have kd : ¬(m+j.1 < m):=by omega
       dsimp only []; rw [gD kd]; congr 1; exact xF (by simp) }
 have q9 : ∀ u : J m, ∀ v : J (n - m), f (q1.symm (u,v))=f₀ u:=fun u v => by
  change f₀ (q1 (q1.symm (u,v))).1=f₀ u;rw [eA]
 have qd : (0:ℝ) < (2:ℝ)^(n - m):=by positivity
 have qe : (2:ℝ)^n=(2:ℝ)^m*(2:ℝ)^(n - m):=by
  rw [← pow_add,show m+(n - m)=n by omega]
 have q6 : ∀ h : X → ℝ, ∑ x : J n, h (f x)=(2:ℝ)^(n - m) * ∑ u : J m, h (f₀ u):=fun h
   => by
  rw [← eC q1.symm (fun x => h (f x)),fP];simp_rw [q9,sK,cV,Pe,nM,nW,nC,← mS]
 have qg : barycenter f=barycenter f₀ := by
  refine P4 hX fun q => ?_
  rw [q6 (fun z => dist z (barycenter f₀)^2),q6 (fun z => dist z q^2)]
  exact mL (P3 hX f₀ q) qd.le
 have k0 : cubeVariance f=cubeVariance f₀ := by
  unfold cubeVariance;rw [qg,q6 (fun z => dist z (barycenter f₀)^2),qe]
  have kf : ((2:ℝ)^m) ≠ 0:=by positivity
  field_simp [kf,qd.ne']
 let w : Finset (Fin n) → Finset (Fin m):=fun A =>
  univ.filter (fun i : Fin m => q8 i ∈ A)
 let g : Finset (Fin n) → Finset (Fin (n - m)):=fun A =>
  univ.filter (fun j : Fin (n - m) => (⟨m+j.1,by omega⟩ : Fin n) ∈ A)
 have q5 : ∀ A : Finset (Fin n), A.Nonempty → ((g A).Nonempty → subsetBarycenter f (posHalf A) =
   barycenter f₀ ∧ subsetBarycenter f (negHalf A)=barycenter f₀) ∧ (¬(g A).Nonempty →
   subsetBarycenter f (posHalf A)=subsetBarycenter f₀ (posHalf (w A)) ∧
   subsetBarycenter f (negHalf A)=subsetBarycenter f₀ (negHalf (w A))):=by
  intro A hA;have qc : ∀ u : J m, ∀ v : J (n - m),
   walshChar A (q1.symm (u,v))=walshChar (w A) u*walshChar (g A) v:=by
   intro u v;have ql : Disjoint (A.filter (fun k : Fin n => k.1 < m)) (A.filter (fun k : Fin n =>
     ¬k.1 < m)):=dF.mpr fun _ _ a b => b a
   have kb:=fU (fun k : Fin n => k.1 < m) A;unfold walshChar
   conv_lhs => rw [← kb,prod_union ql]
   congr 1
   · refine Finset.prod_bij (fun k hk => (⟨k.1,(mF.mp hk).2⟩ : Fin m)) ?_ ?_ ?_ ?_
     · intro k hk; simp only [w, q8, mF, mV, tA]; exact (mF.mp hk).1
     · intro _ _ _ _ h; exact xF (by simpa using gA Fin.val h)
     · intro i hi; exact ⟨q8 i, mF.mpr ⟨(mF.mp hi).2, i.2⟩, rfl⟩
     · intro k hk; simp [q1, (mF.mp hk).2]
   · refine Finset.prod_bij (fun k hk => (⟨k.1 - m,
      by have:=k.2;have:=(mF.mp hk).2;omega⟩ : Fin (n - m))) ?_ ?_ ?_ ?_
     · intro k hk; rcases mF.mp hk with ⟨hkA, qm⟩
       simp only [g, mF, mV, tA]
       have : (⟨m+(k.1 - m),by omega⟩ : Fin n)=k:=xF (by simp;omega);rwa [this]
     · intro qo qk qn qj h;have h1:=(mF.mp qk).2;have h2:=(mF.mp qj).2
       have hv : qo.1 - m=qn.1 - m:=gA Fin.val h;exact xF (by omega)
     · intro j hj;exact ⟨⟨m+j.1,by have:=j.2;omega⟩, mF.mpr ⟨(mF.mp hj).2,
        Nat.not_lt.mpr (Nat.le_add_right m j.1)⟩, xF (by simp)⟩
     · intro k hk; simp [q1, (mF.mp hk).2]
  have d : ∀ (s : ℤ), (s=1 ∨ s=-1) → ∀ h : X → ℝ, ∑ x ∈ univ.filter (fun x : J n => walshChar
    A x = s), h (f x) = if (g A).Nonempty then (2 : ℝ) ^ (n - m - 1) * ∑ u : J m, h (f₀ u) else
    (2 : ℝ) ^ (n - m) * ∑ u ∈ univ.filter (fun u : J m => walshChar (w A) u = s), h (f₀ u) := by
   intro s hs h
   have qq : ∑ x ∈ univ.filter (fun x : J n => walshChar A x = s), h (f x) = ∑ u : J m, ∑ v :
     J (n - m),
     if walshChar (w A) u * walshChar (g A) v = s then h (f₀ u) else 0 := by
    rw [sF, ← eC q1.symm (fun x => if walshChar A x = s then h (f x) else 0), fP]
    exact sC rfl fun u _ => sC rfl fun v _ => by rw [qc, q9]
   rw [qq];split_ifs with hA1
   · have qz:=Pk hA1
     have kc : ∀ u : J m, (∑ v : J (n - m), if walshChar (w A) u * walshChar (g A) v = s then
       h (f₀ u) else 0)=(2:ℝ)^(n - m - 1)*h (f₀ u):=fun u => by
      have hu:=Pf (w A) u;set t : ℤ:=if walshChar (w A) u=s then 1 else -1
      have qt : ∀ v : J (n - m), walshChar (w A) u * walshChar (g A) v = s ↔ walshChar (g A) v =
        t:=fun v => by
        have hv:=Pf (g A) v;dsimp only [t]
        rcases hu with hu' | hu' <;> rcases hv with hv' | hv' <;>
         rcases hs with rfl | rfl <;> simp [hu', hv']
      simp_rw [qt, ← sF, sK, nM]; congr 1
      by_cases qy : walshChar (w A) u = s
      · rw [show t = 1 from iP qy]; change ((posHalf (g A)).card : ℝ) = _; rw [qz.1, nW, nC]
      · rw [show t = -1 from iG qy]; change ((negHalf (g A)).card : ℝ) = _; rw [qz.2, nW, nC]
     simp_rw [kc, ← mS]
   · have qw : g A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA1
     have ka : ∀ v : J (n - m), walshChar (g A) v=1:=fun _ => by simp [qw,walshChar]
     simp_rw [ka, mul_one]; rw [sF, mS]; refine sC rfl fun u _ => ?_; split_ifs <;> simp
  have q7 : ∀ (S : Finset (J n)) (p : X), S.Nonempty → (∀ q : X, ∑ x ∈ S, dist (f x) p^2 ≤ ∑ x
    ∈ S, dist (f x) q^2) → subsetBarycenter f S=p:=fun S p hSn hle => by
   have _ : Nonempty {y : J n // y ∈ S}:=hSn.to_subtype;refine P4 hX fun q => ?_
   rw [uA, sT S (fun x => dist (f x) p^2), sT S (fun x => dist (f x) q
    ^ 2)]; exact hle q
  refine ⟨fun hA1 => ⟨?_,?_⟩, fun hA1 => ?_⟩
  · refine q7 (posHalf A) (barycenter f₀) (Pl A) fun q => ?_;change ∑ x ∈ univ.filter (fun x : J
     n => walshChar A x = 1), _ ≤ ∑ x ∈ univ.filter (fun x : J n => walshChar A x = 1), _
    rw [d 1 (Or.inl rfl) (fun z => dist z (barycenter f₀) ^ 2), d 1 (Or.inl rfl) (fun z => dist z q
     ^ 2), iP hA1, iP hA1]; exact mL (P3 hX f₀ q) (by positivity)
  · refine q7 (negHalf A) (barycenter f₀) (Pm hA) fun q => ?_;change ∑ x ∈ univ.filter (fun x :
     J n => walshChar A x = -1), _ ≤ ∑ x ∈ univ.filter (fun x : J n => walshChar A x = -1), _
    rw [d (-1) (Or.inr rfl) (fun z => dist z (barycenter f₀) ^ 2), d (-1) (Or.inr rfl) (fun z =>
      dist z q ^ 2), iP hA1, iP hA1]
    exact mL (P3 hX f₀ q) (by positivity)
  · have ke : (w A).Nonempty:=by
     obtain ⟨k,hk⟩:=hA
     by_cases qm : k.1 < m
     · exact ⟨⟨k.1, qm⟩, mF.mpr ⟨mV _, hk⟩⟩
     · exfalso; refine hA1 ⟨⟨k.1 - m, by omega⟩, mF.mpr ⟨mV _, ?_⟩⟩
       have : (⟨m+(k.1 - m),by omega⟩ : Fin n)=k:=xF (by simp;omega);rwa [this]
    constructor
    · have _ : Nonempty {u : J m // u ∈ posHalf (w A)}:=(Pl (w A)).to_subtype
      refine q7 (posHalf A) (subsetBarycenter f₀ (posHalf (w A))) (Pl A) fun q => ?_
      change ∑ x ∈ univ.filter (fun x : J n => walshChar A x = 1), _ ≤ ∑ x ∈ univ.filter (fun x :
        J n => walshChar A x = 1), _; rw [d 1 (Or.inl rfl) (fun z => dist z _ ^ 2), d 1 (Or.inl
        rfl) (fun z => dist z q ^ 2), iG hA1, iG hA1]
      refine mL ?_ qd.le;have hb:=P3 hX (fun y : {u : J m // u ∈ posHalf (w A)} => f₀ y.1) q
      have qv : ∑ y : {u : J m // u ∈ posHalf (w A)}, dist (f₀ y.1) (subsetBarycenter f₀ (posHalf
        (w A))) ^ 2 =
       ∑ u ∈ posHalf (w A), dist (f₀ u) (subsetBarycenter f₀ (posHalf (w A))) ^ 2 := by
       exact sT (f:=fun u => dist (f₀ u) _^2) _
      have qu : ∑ y : {u : J m // u ∈ posHalf (w A)}, dist (f₀ y.1) q ^ 2 =
       ∑ u ∈ posHalf (w A), dist (f₀ u) q ^ 2 := by
       exact sT (f:=fun u => dist (f₀ u) _^2) _
      exact qv ▸ qu ▸ hb
    · have _ : Nonempty {u : J m // u ∈ negHalf (w A)}:=(Pm ke).to_subtype
      refine q7 (negHalf A) (subsetBarycenter f₀ (negHalf (w A))) (Pm hA) fun q => ?_
      change ∑ x ∈ univ.filter (fun x : J n => walshChar A x = -1), _ ≤ ∑ x ∈ univ.filter (fun x
        : J n => walshChar A x = -1), _; rw [d (-1) (Or.inr rfl) (fun z => dist z _ ^ 2), d (-1)
        (Or.inr rfl) (fun z => dist z q ^ 2), iG hA1, iG hA1]
      refine mL ?_ qd.le;have hb:=P3 hX (fun y : {u : J m // u ∈ negHalf (w A)} => f₀ y.1) q
      have qv : ∑ y : {u : J m // u ∈ negHalf (w A)}, dist (f₀ y.1) (subsetBarycenter f₀ (negHalf
        (w A))) ^ 2 =
       ∑ u ∈ negHalf (w A), dist (f₀ u) (subsetBarycenter f₀ (negHalf (w A))) ^ 2 := by
       exact sT (f:=fun u => dist (f₀ u) _^2) _
      have qu : ∑ y : {u : J m // u ∈ negHalf (w A)}, dist (f₀ y.1) q ^ 2 =
       ∑ u ∈ negHalf (w A), dist (f₀ u) q ^ 2 := by
       exact sT (f:=fun u => dist (f₀ u) _^2) _
      exact qv ▸ qu ▸ hb
 have q0 : ∀ (G : Finset (Fin n) → ℝ) (qf : Finset (Fin m) → ℝ), (∀ A : Finset (Fin n), A.Nonempty →
   (g A).Nonempty → G A=0) → (∀ c : Finset (Fin m), c.Nonempty → G (c.map q8)=qf c) → ∑ A ∈
   univ.filter (fun A : Finset (Fin n) => A.Nonempty), G A =
   ∑ c ∈ univ.filter (fun c : Finset (Fin m) => c.Nonempty), qf c:=by
  intro G qf qh qs
  have qp : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => A.Nonempty), G A=∑ A ∈ univ.filter (fun A
    : Finset (Fin n) => A.Nonempty ∧ ¬(g A).Nonempty),
    G A := by
   symm;refine Finset.sum_subset (fun A hA => mF.mpr ⟨mV _,(mF.mp hA).2.1⟩)
    fun A hA qr => ?_;have qb:=(mF.mp hA).2
   have ht : (g A).Nonempty:=by by_contra hn;exact qr (mF.mpr ⟨mV _,qb,hn⟩)
   exact qh A qb ht
  rw [qp];symm;refine sum_bij (fun c _ => c.map q8) ?_ ?_ ?_ ?_
  · intro c q2;have qb:=(mF.mp q2).2;refine mF.mpr ⟨mV _, qb.map, fun ⟨j,hj⟩ => ?_⟩
    obtain ⟨i,_,hi⟩:=Finset.mem_map.mp (mF.mp hj).2
    have : i.1=m+j.1:=gA Fin.val hi;omega
  · intro kh _ kg _ h;ext i;constructor <;> intro hi
    · exact (Finset.mem_map' q8).mp (h ▸ Finset.mem_map_of_mem q8 hi)
    · exact (Finset.mem_map' q8).mp (h.symm ▸ Finset.mem_map_of_mem q8 hi)
  · intro A hA;rcases (mF.mp hA).2 with ⟨qb,hnt⟩
    have qa : (w A).map q8 = A:=by
     ext k; simp only [Finset.mem_map, w, mF, mV, tA]
     refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hk => ?_⟩
     by_cases qm : k.1 < m
     · exact ⟨⟨k.1, qm⟩, hk, rfl⟩
     · exfalso; refine hnt ⟨⟨k.1 - m, by omega⟩, mF.mpr ⟨mV _, ?_⟩⟩
       have : (⟨m+(k.1 - m),by omega⟩ : Fin n)=k:=xF (by simp;omega);rwa [this]
    have qx : (w A).Nonempty:=by
     obtain ⟨k,hk⟩:=qb;rw [← qa] at hk;obtain ⟨i,hi,_⟩:=Finset.mem_map.mp hk;exact ⟨i,hi⟩
    exact ⟨w A, mF.mpr ⟨mV _, qx⟩, qa⟩
  · intro c q2;exact (qs c (mF.mp q2).2).symm
 have q4 : ∀ c : Finset (Fin m), w (c.map q8)=c:=fun c => by ext i;simp [w]
 have q3 : ∀ c : Finset (Fin m), ¬(g (c.map q8)).Nonempty:=fun c ⟨j,hj⟩ => by
  obtain ⟨i,_,hi⟩:=Finset.mem_map.mp (mF.mp hj).2;have : i.1=m+j.1:=gA Fin.val hi;omega
 refine ⟨qg,k0,?_,?_,?_,?_⟩
 · exact q0 (walshCoeffSq f) (walshCoeffSq f₀) (fun A qb ht => by
     obtain ⟨hp,hn⟩:=(q5 A qb).1 ht
     unfold walshCoeffSq; rw [hp, hn, dS]; norm_num)
    (fun c q2 => by
     obtain ⟨hp,hn⟩:=(q5 (c.map q8) q2.map).2 (q3 c)
     unfold walshCoeffSq; rw [hp, hn, q4])
 · unfold halfCubeEnergy;congr 1
   exact q0 _ _ (fun A qb ht => by
     obtain ⟨hp,hn⟩:=(q5 A qb).1 ht;rw [hp,hn,qg,dS];norm_num)
    (fun c q2 => by
     obtain ⟨hp,hn⟩:=(q5 (c.map q8) q2.map).2 (q3 c)
     rw [hp, hn, qg, q4])
 · unfold posHalfCubeEnergy
   exact q0 _ _ (fun A qb ht => by rw [((q5 A qb).1 ht).1,qg,dS];norm_num) (fun c q2 => by
     rw [((q5 (c.map q8) q2.map).2 (q3 c)).1, qg, q4])
 · unfold laplacianWalshEnergy
   exact q0 _ _ (fun A qb ht => by
     obtain ⟨hp,hn⟩:=(q5 A qb).1 ht
     unfold walshCoeffSq; rw [hp, hn, dS]; norm_num)
    (fun c q2 => by
     obtain ⟨hp,hn⟩:=(q5 (c.map q8) q2.map).2 (q3 c)
     unfold walshCoeffSq; rw [Finset.card_map, hp, hn, q4])
private theorem Qw {n : ℕ} {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [DecidableEq
  X] (hX : IsCAT0 X) {f : J n → X} (hinj : Function.Injective f) {S : Finset (J n)} (hS :
  S.Nonempty) : imageBarycenter f S=subsetBarycenter f S:=by
 let e : {y : J n // y ∈ S} ≃ {w : X // w ∈ S.image f} :=
  { toFun:=fun y => ⟨f y.1,Finset.mem_image_of_mem f y.2⟩
    invFun:=fun w => ⟨Classical.choose (mG.mp w.2), (cX (mG.mp
      w.2)).1⟩
    left_inv:=fun y => xS (hinj (cX (mG.mp
     (Finset.mem_image_of_mem f y.2))).2)
    right_inv:=fun w => xS (cX (mG.mp w.2)).2 }
 have _ : Nonempty {y : J n // y ∈ S}:=hS.to_subtype
 have _ : Nonempty {w : X // w ∈ S.image f}:=(hS.image f).to_subtype
 unfold imageBarycenter subsetBarycenter
 exact (P7 hX e (fun z : {w : X // w ∈ S.image f} => z.1)).symm
private noncomputable def Qx {k : ℕ} (mulF : J k → J k → J k)
    (cls : Option (J k) → Fin 3) (z : J (2 * k)) : Fin 3 :=
  let fstK : J k:=fun i => z ⟨i.1,by omega⟩;let sndK : J k:=fun i => z ⟨k+i.1,by omega⟩
  if fstK=(fun _ => false) then 2
  else @dite (Fin 3) (∃ m : J k,mulF m fstK=sndK) (Classical.propDecidable _)
    (fun h => cls (some (Classical.choose h))) (fun _ => 2)
private theorem Qy {k : ℕ} (hk23 : k = 2 ∨ k = 3) (mulF : J k → J k → J k) (hzero : ∀ m :
  J k, mulF m (fun _ => false)=fun _ => false) (hlin : ∀ m u v : J k, mulF m (fun i =>
  yX (u i) (v i))=fun i => yX (mulF m u i) (mulF m v i)) (hreg : ∀ m₁ m₂ u : J k,
  mulF m₁ u = mulF m₂ u → m₁ = m₂ ∨ u = fun _ => false) (cls : Option (J k) → Fin 3) (hcls_card :
  ∀ r : Fin 3, (univ.filter (fun p : Option (J k) => cls p=r)).card ≤ if k=2 then (if r=2
  then 1 else 2) else 3) (hnone : cls none = 2) : ∀ (A : Finset (Fin (2 * k))), A.Nonempty → ∀ r :
  Fin 3, ((posHalf A).filter (fun z => Qx mulF cls z=r)).card ≤ (if k=2 then 4 else 14) ∧
  ((negHalf A).filter (fun z => Qx mulF cls z=r)).card ≤ (if k=2 then 4 else 14):=by
 have hk : 1 ≤ k:=by omega
 let q3 : J k:=fun _ => false;let qr : J (2*k) → J k:=fun z i => z ⟨i.1,by omega⟩
 let qo : J (2*k) → J k:=fun z i => z ⟨k+i.1,by omega⟩
 let qx : J (2*k) → Fin 3:=Qx mulF cls
 have zj : 2^k=2*2^(k - 1):=by conv_lhs => rw [← nS hk,pT]
 have jh : 1 ≤ 2^(k - 1):=Nat.one_le_pow _ _ (by omega)
 let s : J k → J k → J (2*k):=fun u v j =>
  if hj : j.1 < k then u ⟨j.1,hj⟩ else v ⟨j.1 - k,by omega⟩
 have qj : ∀ u v, qr (s u v)=u:=fun u v => by ext i;dsimp only [qr,s];rw [fD i.2]
 have qh : ∀ u v, qo (s u v)=v:=fun u v => by
  ext i;dsimp only [qo,s];have hn : ¬(k+i.1 < k):=by omega
  simp only [gD hn];congr 1;exact xF (by simp)
 have qk : ∀ z : J (2*k), s (qr z) (qo z)=z:=fun z => by
  ext j;dsimp only [s,qr,qo];split_ifs with hj
  · rfl
  · congr 1;exact xF (by simp;omega)
 have q1 : ∀ {q7 qc q9 qm}, s q7 qc=s q9 qm → q7=q9 ∧ qc=qm:=by
  intro q7 qc q9 qm h;exact ⟨by rw [← qj q7 qc,h,qj],by rw [← qh q7 qc,h,qh]⟩
 have qv : ∀ {u : J k}, u ≠ q3 → ∀ v : J k, ∃ m : J k, mulF m u=v:=by
  intro u hu;have kt : Function.Injective (fun m : J k => mulF m u):=fun m₁ m₂ h => (hreg m₁
   m₂ u h).resolve_right hu;exact Finite.surjective_of_injective kt
 let n : J (2*k):=fun _ => false;let g : Option (J k) → Finset (J (2*k)):=fun p =>
  match p with
  | none => univ.image (fun v : J k => s q3 v)
  | some m => univ.image (fun u : J k => s u (mulF m u))
 let q : Option (J k) → Finset (J (2*k)):=fun p => (g p).erase n
 have t : s q3 q3=n:=by
  ext j;dsimp only [s,q3,n];split_ifs <;> rfl
 have qf : ∀ p, n ∈ g p:=fun p => by
  cases p with
  | none => exact mG.mpr ⟨q3,mV _,t⟩
  | some m =>
   exact mG.mpr ⟨q3,mV _,by rw [hzero m,t]⟩
 have q0 : ∀ p, (g p).card=2^k:=fun p => by
  cases p with
  | none =>
   rw [card_image_of_injective _ (fun qc qm h => (q1 h).2),cV,Pe]
  | some m =>
   rw [card_image_of_injective _ (fun q7 q9 h => (q1 h).1),cV,Pe]
 let q6 : J (2*k) → J (2*k) → J (2*k):=fun z w j => yX (z j) (w j)
 have qg : ∀ q7 qc q9 qm, q6 (s q7 qc) (s q9 qm) =
   s (fun i => yX (q7 i) (q9 i)) (fun i => yX (qc i) (qm i)):=by
  intro q7 qc q9 qm;ext j;dsimp only [q6,s];split_ifs <;> rfl
 have q2 : ∀ p {z w}, z ∈ g p → w ∈ g p → q6 z w ∈ g p:=by
  intro p z w hz hw;cases p with
  | none =>
   obtain ⟨qc,_,rfl⟩:=mG.mp hz;obtain ⟨qm,_,rfl⟩:=mG.mp hw;rw [qg]
   have kn : (fun i : Fin k => yX (q3 i) (q3 i))=q3:=rfl
   rw [kn];exact Finset.mem_image_of_mem _ (mV _)
  | some m =>
   obtain ⟨q7,_,rfl⟩:=mG.mp hz;obtain ⟨q9,_,rfl⟩:=mG.mp hw
   rw [qg,← hlin m q7 q9];exact Finset.mem_image_of_mem _ (mV _)
 have q5 : ∀ {qd qa z}, qd ≠ qa → z ∈ g qd → z ∈ g qa → z=n:=by
  intro qd qa z hp h1 h2;cases qd with
  | none =>
   cases qa with
   | none => exact absurd rfl hp
   | some m =>
    obtain ⟨v,_,rfl⟩:=mG.mp h1;obtain ⟨u,_,kg⟩:=mG.mp h2
    obtain ⟨rfl,hv⟩:=q1 kg;rw [← hv,hzero m,t]
  | some m₁ =>
   cases qa with
   | none =>
    obtain ⟨u,_,rfl⟩:=mG.mp h1;obtain ⟨v,_,kg⟩:=mG.mp h2
    obtain ⟨hu,_⟩:=q1 kg;rw [← hu,hzero m₁,t]
   | some m₂ =>
    obtain ⟨q7,_,rfl⟩:=mG.mp h1;obtain ⟨q9,_,kg⟩:=mG.mp h2
    obtain ⟨jn,hm⟩:=q1 kg;subst jn;rcases hreg m₁ m₂ q9 hm.symm with rfl | hu0
    · exact absurd rfl hp
    · rw [hu0, hzero m₁, t]
 have qn : ∀ (A : Finset (Fin (2*k))) (z w : J (2*k)), walshChar A (q6 z w)=walshChar A z *
   walshChar A w:=fun A z w => by
  unfold walshChar;rw [← Finset.prod_mul_distrib];exact prod_congr rfl fun j _ => by
   have jm : ∀ a b : Bool, (if yX a b=true then (-1 : ℤ) else 1) =
    (if a = true then -1 else 1) * (if b = true then -1 else 1) := by
    intro a b; cases a <;> cases b <;> rfl
   exact jm (z j) (w j)
 have q8 : ∀ z : J (2*k), z ≠ n → ∀ r : Fin 3,
  qx z=r ↔ z ∈ (univ.filter (fun p => cls p=r)).biUnion q:=by
  intro z hz r;simp only [mem_biUnion,mF,mV,tA]
  by_cases jk : qr z=q3
  · have jj : z ∈ q none:=mE.mpr ⟨hz, mG.mpr ⟨qo z,mV _,by rw [← jk,qk]⟩⟩
    have kh : qx z=2:=iP jk;rw [kh]
    refine ⟨fun hr => ⟨none, hr ▸ hnone, jj⟩, fun ⟨p, hpr, hzp⟩ => ?_⟩; have zc : p = none:=by
     by_contra hne; exact hz (q5 hne (Finset.mem_of_mem_erase hzp) (Finset.mem_of_mem_erase jj))
    rw [← hpr, zc, hnone]
  · have kv : ∃ m : J k, mulF m (qr z)=qo z:=qv jk (qo z);set qy:=Classical.choose kv
    have jc : mulF qy (qr z) = qo z:=cX kv;have ju : z ∈ q (some qy) :=
     mE.mpr ⟨hz, mG.mpr ⟨qr z, mV _, by rw [jc, qk]⟩⟩
    have kh : qx z=cls (some qy):=by dsimp only [qx,Qx];rw [iG jk,fD kv]
    rw [kh]; refine ⟨fun hr => ⟨some qy, hr, ju⟩, fun ⟨p, hpr, hzp⟩ => ?_⟩
    have zd : p = some qy:=by
     by_contra hne; exact hz (q5 hne (Finset.mem_of_mem_erase hzp) (Finset.mem_of_mem_erase ju))
    rw [← zd, hpr]
 intro A hA r;let qe : Option (J k) → Prop:=fun p => ∀ z ∈ g p, walshChar A z=1
 have qq : ∀ {qd qa}, qe qd → qe qa → qd=qa:=by
  intro qd qa j0 kz;by_contra hne;let qp:=(g qd) ×ˢ (g qa)
  have kt : ∀ a ∈ qp, ∀ b ∈ qp, q6 a.1 a.2=q6 b.1 b.2 → a=b:=by
   intro ⟨qb,ql⟩ ha ⟨qs,kj⟩ hb kg;rcases mem_product.mp ha with ⟨k0,qz⟩
   rcases mem_product.mp hb with ⟨ky,kx⟩
   have jv : q6 qb qs=q6 ql kj:=by
    have h4 : ∀ a b c d : Bool, yX a b = yX c d → yX a c = yX b d:=by
     intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp
    ext j; exact h4 (qb j) (ql j) (qs j) (kj j) (gF kg j)
   have je : q6 qb qs ∈ g qd:=q2 qd k0 ky;have jd : q6 qb qs ∈ g qa:=jv ▸ q2 qa qz kx
   have kn:=q5 hne je jd;have jw : ∀ a b : Bool, yX a b=false → a=b:=by
    intro a b; cases a <;> cases b <;> simp
   have zg : qb=qs:=funext fun j => jw (qb j) (qs j) (gF kn j)
   have zf : ql=kj:=funext fun j => jw (ql j) (kj j) (gF (jv.symm.trans kn) j);exact xP zg zf
  have qw : (qp.image (fun a => q6 a.1 a.2)).card=Fintype.card (J (2*k)):=by
   rw [Finset.card_image_of_injOn kt, Finset.card_product, q0, q0, Pe, ← pow_add, show k+k=2*k
    by omega]
  have jr : qp.image (fun a => q6 a.1 a.2)=univ:=Finset.eq_univ_of_card _ qw
  obtain ⟨y,hy⟩:=Pm hA;have jx : y ∈ qp.image (fun a => q6 a.1 a.2):=jr ▸ mV y
  obtain ⟨⟨qb,ql⟩, hmem, rfl⟩:=mG.mp jx;rcases mem_product.mp hmem with ⟨k0,qz⟩
  have z0 : walshChar A (q6 qb ql)=-1:=(mF.mp hy).2;rw [qn,j0 qb k0,kz ql qz] at z0;omega
 have q4 : ∀ p, ((q p).filter (fun z => walshChar A z=1)).card=(@ite ℕ (qe p)
   (Classical.propDecidable _) (2^k - 1) (2^(k - 1) - 1)) ∧
  ((q p).filter (fun z => walshChar A z=-1)).card ≤ 2^(k - 1):=by
  intro p;have za : walshChar A n=1:=prod_eq_one fun _ _ => rfl
  by_cases hs : qe p
  · rw [iP hs];constructor
    · have kg : (q p).filter (fun z => walshChar A z=1)=q p:=Finset.filter_true_of_mem fun z
       hz => hs z (Finset.mem_of_mem_erase hz); rw [kg, cO (qf p), q0]
    · have kg : (q p).filter (fun z => walshChar A z=-1) = ∅ := Finset.filter_false_of_mem fun z
       hz => by
        rw [hs z (Finset.mem_of_mem_erase hz)]; omega
      rw [kg, card_empty]; positivity
  · rw [iG hs];have km : ∃ w ∈ g p, walshChar A w=-1:=by
     by_contra hno; refine hs fun z hz => ?_; rcases Pf A z with h1 | h2
     · exact h1
     · exact False.elim (hno ⟨z,hz,h2⟩)
    obtain ⟨kk,ka,ko⟩:=km;set Pp:=(g p).filter (fun z => walshChar A z=1)
    set Pn := (g p).filter (fun z => walshChar A z = -1); have zh : Pp.card = Pn.card:=by
     refine card_bij (fun z _ => q6 z kk) ?_ ?_ ?_
     · intro z hz; rcases mF.mp hz with ⟨hzp, kw⟩
       exact mF.mpr ⟨q2 p hzp ka, by rw [qn, kw, ko]; norm_num⟩
     · intro qb _ ql _ h; have jz : ∀ a b c : Bool, yX a c = yX b c → a = b:=by
        intro a b c; cases a <;> cases b <;> cases c <;> simp
       exact funext fun j => jz (qb j) (ql j) (kk j) (gF h j)
     · intro z hz; rcases mF.mp hz with ⟨hzp, kw⟩
       refine ⟨q6 z kk, mF.mpr ⟨q2 p hzp ka,
        by rw [qn, kw, ko]; norm_num⟩, ?_⟩
       have jy : ∀ a b : Bool, yX (yX a b) b = a:=by
        intro a b; cases a <;> cases b <;> rfl
       exact funext fun j => jy (z j) (kk j)
    have jf : Disjoint Pp Pn:=dF.mpr fun _ _ h1 h2 => by omega
    have zb : Pp ∪ Pn = g p:=by
     ext z; simp only [mU, Pp, Pn, mF]; exact ⟨fun h => h.elim And.left And.left, fun
      hz => (Pf A z).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)⟩
    have jo:=cU jf;rw [zb,q0,zj] at jo;have js : Pp.card=2^(k - 1):=by omega
    have jt : Pn.card=2^(k - 1):=by omega
    have jp : (q p).filter (fun z => walshChar A z = 1) = Pp.erase n:=by
     ext z; simp only [q, Pp, mF, mE]; tauto
    have jq : (q p).filter (fun z => walshChar A z=-1) ⊆ Pn:=fun z hz => mF.mpr
      ⟨Finset.mem_of_mem_erase (mF.mp hz).1, (mF.mp hz).2⟩
    have kr : n ∈ Pp:=mF.mpr ⟨qf p,za⟩
    exact ⟨by rw [jp, cO kr, js], (card_le_card jq).trans_eq jt⟩
 set Pr:=univ.filter (fun p : Option (J k) => cls p=r);have ku:=hcls_card r
 have kb : ∑ p ∈ Pr, ((q p).filter (fun z => walshChar A z=1)).card ≤
  Pr.card*(2^(k - 1) - 1)+2^(k - 1):=by
  have h1 : ∀ p ∈ Pr, ((q p).filter (fun z => walshChar A z=1)).card =
   (2^(k - 1) - 1) + @ite ℕ (qe p) (Classical.propDecidable _) (2^(k - 1)) 0:=by
   intro p _;rw [(q4 p).1];split_ifs <;> omega
  rw [sC rfl h1,sA,sK,eM];refine Nat.add_le_add_left ?_ _
  by_cases kv : ∃ p ∈ Pr, qe p
  · obtain ⟨jl,jb,kp⟩:=kv;rw [sum_eq_single jl]
    · rw [iP kp]
    · intro p _ hne; rw [iG (fun hs => hne (qq hs kp))]
    · intro h; exact absurd jb h
  · have h0 : ∑ x ∈ Pr, @ite ℕ (qe x) (Classical.propDecidable _) (2^(k - 1)) 0=0:=sZ
     fun p hp => iG fun hs => kv ⟨p, hp, hs⟩; rw [h0]; omega
 have kc : ∑ p ∈ Pr, ((q p).filter (fun z => walshChar A z = -1)).card ≤ Pr.card * 2 ^ (k - 1) :=
   (sL fun p _ => (q4 p).2).trans_eq (by simp)
 have kd : ((posHalf A).filter (fun z => qx z=r)).erase n ⊆
  Pr.biUnion (fun p => (q p).filter (fun z => walshChar A z=1)):=by
  intro z hz;rcases mE.mp hz with ⟨kn,hzf⟩
  rcases mF.mp hzf with ⟨hzp,hzc⟩
  obtain ⟨p,ks,kq⟩:=mem_biUnion.mp ((q8 z kn r).mp hzc)
  exact mem_biUnion.mpr ⟨p, ks, mF.mpr ⟨kq,(mF.mp hzp).2⟩⟩
 have ke : (negHalf A).filter (fun z => qx z=r) ⊆
  Pr.biUnion (fun p => (q p).filter (fun z => walshChar A z=-1)):=by
  intro z hz;rcases mF.mp hz with ⟨jj,hzc⟩
  have kw:=(mF.mp jj).2;have kn : z ≠ n:=fun h => by
   subst h;have : walshChar A n=1:=prod_eq_one fun _ _ => rfl;omega
  obtain ⟨p,ks,kq⟩:=mem_biUnion.mp ((q8 z kn r).mp hzc)
  exact mem_biUnion.mpr ⟨p, ks, mF.mpr ⟨kq,kw⟩⟩
 have jg : qx n=2:=iP rfl;have qt : ((posHalf A).filter (fun z => qx z=r)).card ≤
  Pr.card*(2^(k - 1) - 1)+2^(k - 1)+(if r=2 then 1 else 0):=by
  have kf : (((posHalf A).filter (fun z => qx z=r)).erase n).card ≤ Pr.card*(2^(k - 1) - 1) +
   2^(k - 1):=((card_le_card kd).trans card_biUnion_le).trans kb
  by_cases kl : r=2
  · rw [iP kl]
    by_cases hm : n ∈ (posHalf A).filter (fun z => qx z = r)
    · have hc:=card_erase_add_one hm;omega
    · rw [erase_eq_of_notMem hm] at kf; omega
  · rw [iG kl];have ze : n ∉ (posHalf A).filter (fun z => qx z=r):=fun hm => kl
     ((mF.mp hm).2.symm.trans jg); rwa [erase_eq_of_notMem ze] at kf
 have qu : ((negHalf A).filter (fun z => qx z=r)).card ≤ Pr.card*2^(k - 1):=((card_le_card
  ke).trans card_biUnion_le).trans kc
 have ja : ∀ (a b c : ℕ), a ≤ c*(2^(k - 1) - 1)+2^(k - 1)+(if r=2 then 1 else 0) → b ≤ c
   * 2^(k - 1) → c ≤ (if k=2 then (if r=2 then 1 else 2) else 3) →
  a ≤ (if k=2 then 4 else 14) ∧ b ≤ (if k=2 then 4 else 14):=by
  intro a b c ha hb hc;rcases hk23 with rfl | rfl
  · by_cases kl : r=2
    · rw [iP kl] at ha hc; norm_num at ha hb hc ⊢; omega
    · rw [iG kl] at ha hc; norm_num at ha hb hc ⊢; omega
  · by_cases kl : r=2
    · rw [iP kl] at ha; norm_num at ha hb hc ⊢; omega
    · rw [iG kl] at ha; norm_num at ha hb hc ⊢; omega
 exact ja _ _ Pr.card qt qu ku

/-- Complete Walsh-Fourier spectral collapse on the `4`-ray star-tree `StarTree (Fin 4)` for every
dimension `n ≥ 2`. -/
theorem starTree_four_spectral_collapse {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : Cube n → StarTree (Fin 4), cubeVariance f = 1 ∧
      laplacianEnergy f = (2 * (n : ℝ) - 2) ^ 2 ∧
      (n : ℝ) ^ 2 ≤ laplacianEnergy f ∧
      (∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A = 0) ∧
      walshEnergy f = 0 ∧
      halfCubeEnergy f = 0 ∧
      posHalfCubeEnergy f = 0 ∧
      laplacianWalshEnergy f = 0 := by
 let i0 : Fin n:=⟨0,by omega⟩;let i1 : Fin n:=⟨1,by omega⟩
 have qh : i0 ≠ i1:=fun h => by have:=gA Fin.val h;simp [i0,i1] at this
 let q : J n → Fin 4:=fun x =>
  if walshChar univ x=1 then (if x i0 then 1 else 0)
  else (if x i1 then 3 else 2)
 let f : J n → StarTree (Fin 4):=fun x => Qe (q x) zL
 have q3 : (0:ℝ) < (2:ℝ)^n:=by positivity
 have qz : (2:ℝ)^n=2*(2:ℝ)^(n - 1):=by
  conv_lhs => rw [← nS (by omega : 1 ≤ n),pT]
 have m : ∀ (r : Fin 4), ∃ (j : Fin n) (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ ∀ x : J
   n, (@ite ℝ ((f x).1.1=some r) (Classical.propDecidable _) (f x).1.2 0)=(1/4:ℝ)*(1 + σ *
   (walshChar univ x : ℝ) + τ * (walshChar {j} x : ℝ) +
    (σ * τ) * (walshChar (univ.erase j) x : ℝ)) := by
  have b : ∀ (j : Fin n) (x : J n), (walshChar (univ.erase j) x : ℝ)=(walshChar univ x : ℝ) *
    (walshChar {j} x : ℝ):=fun j x => by
   have qu : symmDiff (univ : Finset (Fin n)) {j}=univ.erase j:=by
    ext k; simp [Finset.mem_symmDiff, and_comm]
   rw [← qu,Ps,Int.cast_mul]
  have y : ∀ (j : Fin n) (x : J n), (walshChar {j} x : ℝ)=if x j then -1 else 1:=fun j x =>
    by
   simp [walshChar]
  intro r;fin_cases r
  · refine ⟨i0,1,1,Or.inl rfl,Or.inl rfl,fun x => ?_⟩;have q8 : (f x).1.1=some (q x):=rfl
    have q7 : (f x).1.2=1:=rfl;rw [q8,q7,b,y];dsimp only [q]
    rcases Pf univ x with hp | hp <;>
     by_cases hx : x i0 = true <;>
     by_cases hy : x i1 = true <;>
     simp only [hp, hx, hy, ↓reduceIte, oE, xI] <;>
     norm_num
  · refine ⟨i0,1,-1,Or.inl rfl,Or.inr rfl,fun x => ?_⟩;have q8 : (f x).1.1=some (q x):=rfl
    have q7 : (f x).1.2=1:=rfl;rw [q8,q7,b,y];dsimp only [q]
    rcases Pf univ x with hp | hp <;>
     by_cases hx : x i0 = true <;>
     by_cases hy : x i1 = true <;>
     simp only [hp, hx, hy, ↓reduceIte, oE, xI] <;>
     norm_num
  · refine ⟨i1,-1,1,Or.inr rfl,Or.inl rfl,fun x => ?_⟩;have q8 : (f x).1.1=some (q x):=rfl
    have q7 : (f x).1.2=1:=rfl;rw [q8,q7,b,y];dsimp only [q]
    rcases Pf univ x with hp | hp <;>
     by_cases hx : x i1 = true <;>
     by_cases hy : x i0 = true <;>
     simp only [hp, hx, hy, ↓reduceIte, oE, xI] <;>
     norm_num
  · refine ⟨i1,-1,-1,Or.inr rfl,Or.inr rfl,fun x => ?_⟩
    have q8 : (f x).1.1=some (q x):=rfl;have q7 : (f x).1.2=1:=rfl
    rw [q8, q7, b, y]; dsimp only [q]
    rcases Pf univ x with hp | hp <;>
     by_cases hx : x i1 = true <;>
     by_cases hy : x i0 = true <;>
     simp only [hp, hx, hy, ↓reduceIte, oE, xI] <;>
     norm_num
 have p : ∀ j : Fin n, (univ : Finset (Fin n)).Nonempty ∧ ({j} : Finset (Fin n)).Nonempty ∧
   (univ.erase j).Nonempty ∧ (univ : Finset (Fin n)) ≠ {j} ∧ (univ : Finset (Fin n)) ≠ univ.erase j
   ∧ ({j} : Finset (Fin n)) ≠ univ.erase j:=fun j => by
  let k : Fin n:=if j=i0 then i1 else i0
  have qn : k ≠ j:=by dsimp only [k];split_ifs with h;exacts [h ▸ qh.symm,nY h]
  refine ⟨⟨i0,mV _⟩, ⟨j,Finset.mem_singleton_self j⟩, ⟨k, mE.mpr ⟨qn,mV _⟩⟩,
   fun h => qn (f9.mp (h ▸ mV k)), fun h => (Finset.notMem_erase j univ) (h ▸
   mV j), fun h => (Finset.notMem_erase j univ) (h ▸ Finset.mem_singleton_self j)⟩
 have ql : barycenter f=Qd:=by
  refine Qr f fun r => ?_;obtain ⟨j,σ,τ,_,_,q6⟩:=m r;obtain ⟨h1,h2,h3,_,_,_⟩:=p j
  unfold Qn Qo;simp_rw [q6];rw [← mS];simp only [sA, ← mS, Pq h1, Pq h2,
   Pq h3, mZ, aZ2, sK, cV, Pe, nM, nW, nC]
  have d : ∑ a : J n, (f a).1.2=(2:ℝ)^n:=by simp [f,Qe]
  rw [d];linarith
 have qr : cubeVariance f=1:=by
  unfold cubeVariance;rw [ql]
  have : ∀ x : J n, dist (f x) Qd^2=1:=fun x => by rw [Ql];simp [f,Qe]
  simp [this,q3.ne']
 have z : ∀ (A : Finset (Fin n)), A.Nonempty → subsetBarycenter f (posHalf A)=Qd ∧
  subsetBarycenter f (negHalf A)=Qd:=by
  intro A hA;have q1:=Pk hA
  have q0 : ∀ (S : Finset (J n)) (ε : ℝ), S.card=2^(n - 1) → (ε = 1 ∨ ε = -1) → (∀ x : J
    n, (@ite ℝ (x ∈ S) (Classical.propDecidable _) 1 0) = (1 / 2 : ℝ) * (1 + ε * (walshChar A x :
    ℝ))) →
   subsetBarycenter f S=Qd:=by
   intro S ε hSc hε qd;have qm : S.Nonempty:=cP.mp (by rw [hSc];positivity)
   refine Qu f qm fun r => ?_;obtain ⟨j,σ,τ,hσ,hτ,q6⟩:=m r
   obtain ⟨q9,qc,qe,qs,qt,qw⟩:=p j
   have d : ∑ x ∈ S, (f x).1.2=(2:ℝ)^(n - 1):=by simp [f,Qe,hSc]
   rw [d]
   have s : ∑ x ∈ S, (@ite ℝ ((f x).1.1=some r) (Classical.propDecidable _) (f x).1.2 0)=(1/8
     : ℝ) * ((2 : ℝ) ^ n + ε * σ * (if A = univ then (2 : ℝ) ^ n else 0) + ε * τ * (if A = {j} then
     (2 : ℝ) ^ n else 0) +
     ε * (σ * τ) * (if A = univ.erase j then (2:ℝ) ^ n else 0)) := by
    have h1 : ∑ x ∈ S, (@ite ℝ ((f x).1.1 = some r) (Classical.propDecidable _) (f x).1.2 0) = ∑ x :
      J n, (@ite ℝ (x ∈ S) (Classical.propDecidable _) 1 0) *
      (@ite ℝ ((f x).1.1 = some r) (Classical.propDecidable _) (f x).1.2 0) := by
     conv_lhs => rw [show S = univ.filter (fun x : Cube n => x ∈ S) by ext x; simp]
     rw [sF]; exact sC rfl fun x _ => by split_ifs <;> ring
    rw [h1]; simp_rw [qd, q6]
    have qj : ∀ x : J n, (1/2 : ℝ) * (1 + ε * (walshChar A x : ℝ)) * ((1/4 : ℝ) * (1 + σ *
      (walshChar univ x : ℝ) + τ * (walshChar {j} x : ℝ) + (σ * τ) * (walshChar (univ.erase j) x :
      ℝ))) = (1/8 : ℝ) * (1 + ε * (walshChar A x : ℝ) + σ * (walshChar univ x : ℝ) + τ *
      (walshChar {j} x : ℝ) + (σ * τ) * (walshChar (univ.erase j) x : ℝ) + ε * σ * ((walshChar A x :
      ℝ) * (walshChar univ x : ℝ)) + ε * τ * ((walshChar A x : ℝ) * (walshChar {j} x : ℝ)) + ε * (σ
      * τ)*((walshChar A x : ℝ)*(walshChar (univ.erase j) x : ℝ))):=fun _ => by
     ring
    simp_rw [qj, ← mS, sA, ← mS, Pq hA, Pq q9, Pq qc, Pq qe, Pt, sK, cV, Pe, nM, nW, nC]; ring
   rw [s]
   have qq : ε * σ ≤ 1:=by rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
   have qp : ε * τ ≤ 1:=by rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
   have qo : ε * (σ * τ) ≤ 1:=by
    rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;>
     rcases hτ with rfl | rfl <;> norm_num
   have qa : ε * σ * (if A=univ then (2:ℝ)^n else 0) + ε * τ * (if A={j} then (2:ℝ)^n
     else 0) +
    ε * (σ * τ) * (if A = univ.erase j then (2:ℝ) ^ n else 0) ≤ (2:ℝ) ^ n := by
    by_cases c1 : A = univ
    · rw [iP c1, iG (c1 ▸ qs), iG (c1 ▸ qt)];linarith [mR qq (show (0:ℝ) ≤ 2^n by positivity)]
    · rw [iG c1]
      by_cases c2 : A = {j}
      · rw [iP c2, iG (c2 ▸ qw)];linarith [mR qp (show (0:ℝ) ≤ 2^n by positivity)]
      · rw [iG c2]; split_ifs <;> nlinarith only [qo,show (0:ℝ) ≤ 2^n by positivity]
   linarith [qz,qa]
  refine ⟨q0 (posHalf A) 1 q1.1 (Or.inl rfl) fun x => ?_, q0 (negHalf A) (-1) q1.2 (Or.inr rfl) fun
   x => ?_⟩
  · simp only [posHalf,mF,mV,tA];rcases Pf A x with h | h <;> (rw [h];norm_num)
  · simp only [negHalf,mF,mV,tA];rcases Pf A x with h | h <;> (rw [h];norm_num)
 have q4 : ∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A=0:=fun A hA => by
  unfold walshCoeffSq;rw [(z A hA).1,(z A hA).2,dS];norm_num
 have qb : laplacianEnergy f=(2*(n : ℝ) - 2)^2:=by
  have _ : Nonempty (Fin n):=⟨i0⟩;have q2 : (0:ℝ) < n:=nZ.mpr (by omega)
  have qv : ∀ x : J n, dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j))) =
    (2 * (n : ℝ) - 2)/(n : ℝ) := by
   intro x;let g : Fin n → StarTree (Fin 4):=fun j => f (flipCoord x j)
   have d : Qo g=(n : ℝ):=by simp [Qo,g,f,Qe]
   have u : ∀ j : Fin n, walshChar univ (flipCoord x j)=-walshChar univ x:=fun j => by
    rw [Pg, iP (mV j)]
   have qg : ∃ (c : Fin 4) (v : Fin n), c ≠ q x ∧ (∀ j : Fin n, q (flipCoord x j) = c ↔ j ≠ v):=by
    rcases Pf univ x with hp | hp
    · refine ⟨if x i1 then 3 else 2, i1, ?_, fun j => ?_⟩
      · dsimp only [q]; rw [iP hp]; cases x i0 <;> cases x i1 <;> simp
      · dsimp only [q];rw [u,hp];have : (-(1:ℤ)=1)=False:=by norm_num
        simp only [this, ↓reduceIte]
        by_cases hj : j = i1
        · subst hj; simp [flipCoord]; cases x i1 <;> simp
        · simp [flipCoord, uN (nY hj), hj]
    · refine ⟨if x i0 then 1 else 0, i0, ?_, fun j => ?_⟩
      · dsimp only [q]; rw [hp]; by_cases h0 : x i0 = true <;>
         by_cases h1 : x i1 = true <;> simp [h0, h1]
      · dsimp only [q]; rw [u, hp]; norm_num
        by_cases hj : j = i0
        · subst hj; simp [flipCoord]; cases x i0 <;> simp
        · simp [flipCoord, uN (nY hj), hj]
   obtain ⟨c,v,q5,t⟩:=qg;have w : Qn g c=(n : ℝ) - 1:=by
    unfold Qn
    have h1 : ∀ j : Fin n, (@ite ℝ ((g j).1.1 = some c) (Classical.propDecidable _) (g j).1.2 0) =
      if j=v then 0 else 1:=fun j => by
     dsimp only [g, f, Qe]; simp only [oE, t]
     by_cases hj : j = v <;> simp [hj]
    simp_rw [h1]; rw [← aE _ _ (mV v), iP rfl, zA]
    have : ∑ j ∈ univ.erase v, (if j = v then (0 : ℝ) else 1) = ((univ.erase v).card : ℝ):=by
     rw [sC rfl fun j hj => iG (Finset.ne_of_mem_erase hj)]; simp
    rw [this, cO (mV v), cV, fN, nB (by omega), n1]
   by_cases qf : n=2
   · have qk : barycenter g=Qd:=by
      refine Qr g fun r => ?_; rw [d]
      by_cases hr : r = c
      · subst hr; rw [w, qf]; norm_num
      · have hp:=Qq g (nY hr);linarith [d,w,hp,show (n : ℝ)=2 from by exact_mod_cast qf]
     change dist (f x) (barycenter g) = _; rw [qk, Ql, qf]; simp [f, Qe]; norm_num
   · have qx : Qo g < 2*Qn g c:=by
      rw [d,w];have : (3:ℝ) ≤ n:=n2.mpr (by omega);linarith
     have qk:=Qs g c qx;change dist (f x) (barycenter g)=_
     rw [qk, Qh, iG (by simp [f,Qe,nY q5])]; simp only [f, Qe, w, d, fN]
     field_simp [q2.ne']; ring
  unfold laplacianEnergy;simp_rw [qv,div_pow,sK,cV,Pe,nM,nW,nC];field_simp [q3.ne',q2.ne']
 have qy : (n : ℝ)^2 ≤ laplacianEnergy f:=by
  rw [qb];have : (2:ℝ) ≤ n:=n2.mpr hn;nlinarith only [this]
 refine ⟨f, qr, qb, qy, q4, sZ fun A hA => q4 A (mF.mp hA).2, ?_, ?_, sZ
  fun A hA => by rw [q4 A (mF.mp hA).2,mZ]⟩
 · unfold halfCubeEnergy;rw [ql, sZ fun A hA => by
    have ho:=z A (mF.mp hA).2
    rw [ho.1, ho.2, dS]; norm_num, mZ]
 · unfold posHalfCubeEnergy;exact sZ fun A hA => by
    rw [(z A (mF.mp hA).2).1, ql, dS]; norm_num
private theorem Qz_f8 (a0 a1 a2 b0 b1 b2 : Bool)
    (h0 : yX (a0 && b0) (yX (a1 && b2) (a2 && b1)) = false)
    (h1 : yX (yX (a0 && b1) (a1 && b0)) (yX (yX (a1 && b2) (a2 && b1)) (a2 && b2)) = false)
    (h2 : yX (yX (yX (a0 && b2) (a1 && b1)) (a2 && b0)) (a2 && b2) = false) :
    (a0 = false ∧ a1 = false ∧ a2 = false) ∨ (b0 = false ∧ b1 = false ∧ b2 = false) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
    first | contradiction | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl⟩
private theorem Qz_col : ∃ q8 : Option (J 3) → Fin 3, q8 none = 2 ∧
    ∀ r : Fin 3, (univ.filter (fun p : Option (J 3) => q8 p = r)).card ≤
      if (3 : ℕ) = 2 then (if r = 2 then 1 else 2) else 3 := by
 let q : J 3 → ℕ:=fun m =>
  (if m 0 then 1 else 0)+(if m 1 then 2 else 0)+(if m 2 then 4 else 0)
 let q8 : Option (J 3) → Fin 3:=fun p =>
  match p with
  | none => 2
  | some m => if q m < 3 then 0 else if q m < 6 then 1 else 2
 have qe : ∀ r : Fin 3, (univ.filter (fun p : Option (J 3) => q8 p=r)).card ≤
   if (3:ℕ)=2 then (if r=2 then 1 else 2) else 3:=by
  have q0 : ∀ t < 8, ∃! m : J 3, q m=t:=fun t ht => by
   let q1 : J 3:=fun i =>
    match i with
    | ⟨0, _⟩ => if t % 2 = 1 then true else false
    | ⟨1, _⟩ => if (t/2) % 2 = 1 then true else false
    | ⟨2, _⟩ => if (t/4) % 2 = 1 then true else false
   refine ⟨q1, by
    have h0 : (if q1 0 = true then 1 else 0) = t % 2:=by
     dsimp only [q1]; by_cases h : t % 2 = 1; · simp [h]
     · simp [h]; omega
    have h1 : (if q1 1 = true then 2 else 0) = 2 * ((t/2) % 2):=by
     dsimp only [q1]; by_cases h : (t/2) % 2 = 1
     · simp [h]
     · simp [h]; omega
    have h2 : (if q1 2 = true then 4 else 0) = 4 * ((t/4) % 2):=by
     dsimp only [q1]; by_cases h : (t/4) % 2 = 1
     · simp [h]
     · simp [h]; omega
    dsimp only [q]; omega,
    fun m hm => ?_⟩
   have qr : ∀ b0 b1 b2 : Bool, let v:=(if b0 then 1 else 0)+(if b1 then 2 else 0)+(if b2 then
    4 else 0)
    b0 = (if v % 2 = 1 then true else false) ∧
    b1 = (if (v/2) % 2 = 1 then true else false) ∧
    b2 = (if (v/4) % 2 = 1 then true else false) := by
    intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> simp
   obtain ⟨e0,e1,e2⟩:=qr (m 0) (m 1) (m 2);have qo : (if m 0=true then 1 else 0)+(if m 1 =
    true then 2 else 0)+(if m 2=true then 4 else 0)=q m:=rfl;rw [qo,hm] at e0 e1 e2
   ext i;fin_cases i <;> [exact e0;exact e1;exact e2]
  have w : ∀ a b : ℕ, b ≤ 8 → (univ.filter (fun m : J 3 => a ≤ q m ∧ q m < b)).card=b - a:=by
   intro a b hb;have h1 : (univ.filter (fun m : J 3 => a ≤ q m ∧ q m < b)).card =
    (Finset.Ico a b).card := by
    refine card_bij (fun m _ => q m) (fun m hm => Finset.mem_Ico.mpr (mF.mp hm).2) (fun d qg
      c _ he => by
      have qq : q c < 8:=he ▸ lt_of_lt_of_le (mF.mp qg).2.2 hb;obtain ⟨_,_,hu⟩:=q0 (q c) qq
      exact (hu d he).trans (hu c rfl).symm)
     (fun t ht => by
      rcases Finset.mem_Ico.mp ht with ⟨hat, htb⟩
      obtain ⟨m,hm,_⟩:=q0 t (lt_of_lt_of_le htb hb)
      exact ⟨m, mF.mpr ⟨mV _, hm ▸ hat, hm ▸ htb⟩, hm⟩)
   rw [h1,Nat.card_Ico]
  intro r;simp only [show ¬((3:ℕ)=2) by omega,↓reduceIte]
  have q2 : (univ.filter (fun p : Option (J 3) => q8 p=r)).card=(if q8 none=r then 1 else
    0) +
    (univ.filter (fun m : J 3 => q8 (some m) = r)).card := by
   simp only [cF,Fintype.sum_option]
  fin_cases r
  · rw [q2]
    have hf : univ.filter (fun m : J 3 => (if q m < 3 then (0 : Fin 3) else if q m < 6 then 1
      else 2) = 0) =
     univ.filter (fun m : J 3 => 0 ≤ q m ∧ q m < 3) := by
     ext m; simp only [mF, mV, tA, Nat.zero_le]; split_ifs <;> simp_all
    change (if (2 : Fin 3) = 0 then 1 else 0) + (univ.filter (fun m : J 3 => (if q m < 3 then (0
     : Fin 3) else if q m < 6 then 1 else 2) = 0)).card ≤ 3; rw [hf, w 0 3 (by omega)]; simp
  · rw [q2]
    have hf : univ.filter (fun m : J 3 => (if q m < 3 then (0 : Fin 3) else if q m < 6 then 1
      else 2) = 1) =
     univ.filter (fun m : J 3 => 3 ≤ q m ∧ q m < 6) := by
     ext m; simp only [mF, mV, tA]; split_ifs <;> simp_all
    change (if (2 : Fin 3) = 1 then 1 else 0) + (univ.filter (fun m : J 3 => (if q m < 3 then (0
     : Fin 3) else if q m < 6 then 1 else 2) = 1)).card ≤ 3; rw [hf, w 3 6 (by omega)]; simp
  · rw [q2]
    have hf : univ.filter (fun m : J 3 => (if q m < 3 then (0 : Fin 3) else if q m < 6 then 1
      else 2) = 2) =
     univ.filter (fun m : J 3 => 6 ≤ q m ∧ q m < 8) := by
     ext m;simp only [mF,mV,tA];have qp : q m < 8:=by dsimp only [q];split_ifs <;> omega
     split_ifs with h1 h2
     · exact iff_of_false (by simp [xI]) (by omega)
     · exact iff_of_false (by simp [xI]) (by omega)
     · exact iff_of_true rfl (by omega)
    change (if (2 : Fin 3) = 2 then 1 else 0) + (univ.filter (fun m : J 3 => (if q m < 3 then (0
     : Fin 3) else if q m < 6 then 1 else 2) = 2)).card ≤ 3; rw [hf, w 6 8 (by omega)]; simp
 exact ⟨q8, rfl, qe⟩
private theorem Qz : ∃ c6 : J (2 * 3) → Fin 3, (∀ r : Fin 3, 16 * (univ.filter (fun u => c6 u =
  r)).card ≤ 7*64) ∧ (∀ (A : Finset (Fin (2*3))), A.Nonempty → ∀ r : Fin 3, ((posHalf A).filter
  (fun u => c6 u=r)).card ≤ 14 ∧ ((negHalf A).filter (fun u => c6 u=r)).card ≤ 14):=by
 let j : J 3 → J 3 → J 3:=fun a b i =>
  let a0:=a 0;let a1:=a 1;let a2:=a 2;let b0:=b 0;let b1:=b 1;let b2:=b 2
  let c0:=a0 && b0;let c1:=yX (a0 && b1) (a1 && b0)
  let c2:=yX (yX (a0 && b2) (a1 && b1)) (a2 && b0)
  let c3:=yX (a1 && b2) (a2 && b1);let c4:=a2 && b2
  match i with
  | ⟨0,_⟩ => yX c0 c3
  | ⟨1,_⟩ => yX (yX c1 c3) c4
  | ⟨2,_⟩ => yX c2 c4
 have q3 : ∀ m : J 3, j m (fun _ => false)=fun _ => false:=fun m => by
  ext i;fin_cases i <;> simp [j]
 have g : ∀ m u v : J 3, j m (fun i => yX (u i) (v i))=fun i => yX (j m u i) (j m v
   i):=fun m u v => by
  have qh : ∀ a x y : Bool, (a && yX x y)=yX (a && x) (a && y):=by
   intro a x y;cases a <;> cases x <;> cases y <;> rfl
  have qd : ∀ x y : Bool, yX x y=yX y x:=by
   intro x y;cases x <;> cases y <;> rfl
  have hassoc : ∀ x y z : Bool, yX (yX x y) z=yX x (yX y z):=by
   intro x y z;cases x <;> cases y <;> cases z <;> rfl
  have qb : ∀ x y z : Bool, yX x (yX y z)=yX y (yX x z):=by
   intro x y z;cases x <;> cases y <;> cases z <;> rfl
  ext i;fin_cases i <;> simp only [j,qh,hassoc,qd,qb]
 have q9 : ∀ m u : J 3, j m u=(fun _ => false) → m=(fun _ => false) ∨ u=(fun _ => false):=by
  intro m u h
  rcases Qz_f8 (m 0) (m 1) (m 2) (u 0) (u 1) (u 2) (by simpa [j] using gF h 0)
    (by simpa [j] using gF h 1) (by simpa [j] using gF h 2) with ⟨h0, h1, h2⟩ | ⟨h0, h1,
    h2⟩
  · exact Or.inl (funext fun i => by fin_cases i <;> assumption)
  · exact Or.inr (funext fun i => by fin_cases i <;> assumption)
 have q7 : ∀ d c u : J 3, j d u=j c u → d=c ∨ u=fun _ => false:=by
  intro d c u h;have qa : j (fun i => yX (d i) (c i)) u = fun i => yX (j d u i) (j c u i):=by
   have n : ∀ a b : J 3, j a b=j b a:=fun a b => by
    have ha : ∀ x y : Bool, (x && y)=(y && x):=fun x y => by cases x <;> cases y <;> rfl
    have hx : ∀ x y : Bool, yX x y=yX y x:=fun x y => by
     cases x <;> cases y <;> rfl
    have qk : ∀ x y z : Bool, yX (yX x y) z=yX x (yX y z):=fun x y z =>
      by
     cases x <;> cases y <;> cases z <;> rfl
    have qj : ∀ x y z : Bool, yX x (yX y z)=yX y (yX x z):=fun x y z =>
      by
     cases x <;> cases y <;> cases z <;> rfl
    ext i; fin_cases i <;> simp only [j, ha, qk, hx, qj]
   rw [n (fun i => Bool.xor (d i) (c i)) u,g u d c,n u d,n u c]
  have hz : j (fun i => yX (d i) (c i)) u=fun _ => false:=by rw [qa,h];ext i;simp
  refine (q9 (fun i => yX (d i) (c i)) u hz).imp (fun hm => ?_) id
  have qm : ∀ a b : Bool, yX a b=false → a=b:=by
   intro a b;cases a <;> cases b <;> simp
  exact funext fun i => qm (d i) (c i) (gF hm i)
 obtain ⟨q8, hq8, qe⟩ := Qz_col
 let s : J (2*3) → Fin 3 := Qx j q8
 have q6 : ∀ A : Finset (Fin (2*3)), A.Nonempty → ∀ r : Fin 3, ((posHalf A).filter (fun z => s z =
   r)).card ≤ 14 ∧ ((negHalf A).filter (fun z => s z=r)).card ≤ 14:=fun A hA r => by
  simpa using Qy (k:=3) (Or.inr rfl) j q3 g q7 q8 qe hq8 A hA r
 have q4 : ∀ r : Fin 3, (univ.filter (fun z : J (2*3) => s z=r)).card ≤ 28:=fun r => by
  let q5 : Finset (Fin (2*3)):={⟨0,by omega⟩}
  have qf : q5.Nonempty:=Finset.singleton_nonempty _
  have qc : Disjoint ((posHalf q5).filter (fun z => s z=r)) ((negHalf q5).filter (fun z => s z =
    r)):=dL.mpr fun z h1 h2 => by
    have p1:=(mF.mp (mF.mp h1).1).2;have p2:=(mF.mp (mF.mp h2).1).2;omega
  have qn : (posHalf q5).filter (fun z => s z=r) ∪ (negHalf q5).filter (fun z => s z=r) =
   univ.filter (fun z => s z=r):=by
   ext z;simp only [mU,mF,posHalf,negHalf,mV,tA];rcases Pf q5 z with h | h <;> simp [h]
  rw [← qn,cU qc];have hb:=q6 q5 qf r;exact Nat.add_le_add hb.1 hb.2
 exact ⟨s,fun r => by have:=q4 r;omega,q6⟩

/-- Injective complete spectral collapse (where set-image and subset-measure barycenters coincide
identically, `imageBarycenter f S = subsetBarycenter f S` for all nonempty `S`). -/
theorem injective_spectral_collapse :
    (∀ {n : ℕ}, 2 ≤ n → ∃ f : Cube n → StarTree (Cube n), Function.Injective f ∧
      (∀ [DecidableEq (StarTree (Cube n))] (S : Finset (Cube n)), S.Nonempty →
        imageBarycenter f S = subsetBarycenter f S) ∧
      cubeVariance f = 1 ∧
      laplacianEnergy f = (n : ℝ) ^ 2 ∧
      walshEnergy f = 0 ∧
      halfCubeEnergy f = 0 ∧
      laplacianWalshEnergy f = 0) ∧
    (∀ {n : ℕ}, 6 ≤ n → ∃ f : Cube n → StarTree (Fin 3), Function.Injective f ∧
      (∀ [DecidableEq (StarTree (Fin 3))] (S : Finset (Cube n)), S.Nonempty →
        imageBarycenter f S = subsetBarycenter f S) ∧
      1 ≤ cubeVariance f ∧
      0 < laplacianEnergy f ∧
      walshEnergy f = 0 ∧
      halfCubeEnergy f = 0 ∧
      posHalfCubeEnergy f = 0 ∧
      laplacianWalshEnergy f = 0) := by
 constructor
 · intro n hn;let f : J n → StarTree (J n):=fun x => Qe x zL
   have q7 : Function.Injective f:=fun x y h => oJ (gA (fun p : StarTree (J
    n) => p.1.1) h)
   have q1 : ∀ S : Finset (J n), 2 ≤ S.card → subsetBarycenter f S=Qd:=by
    intro S qw; refine Qu f (cP.mp (by omega)) fun r => ?_
    have q9 : ∑ x ∈ S, (f x).1.2=(S.card : ℝ):=by simp [f,Qe]
    have ql : ∑ x ∈ S,
     (@ite ℝ ((f x).1.1 = some r) (Classical.propDecidable _) (f x).1.2 0) ≤ 1 := by
     by_cases hr : r ∈ S
     · rw [sum_eq_single r]
       · simp [f, Qe]
       · intro x _ qj; rw [iG (by simp [f,Qe,qj])]
       · intro h; exact absurd hr h
     · have h0 : ∑ x ∈ S, (@ite ℝ ((f x).1.1 = some r) (Classical.propDecidable _) (f x).1.2 0) = 0
        := sZ fun x hx => iG fun qf => hr
        (by have qj : x=r:=oJ qf;rwa [← qj]);linarith
    have h2 : (2:ℝ) ≤ S.card:=n2.mpr qw;linarith
   have qh : barycenter f=Qd:=by
    refine Qr f fun r => ?_; unfold Qn Qo
    have q9 : ∑ x : J n, (f x).1.2=(2:ℝ)^n:=by simp [f,Qe]
    have ql : ∑ x : J n,
     (@ite ℝ ((f x).1.1 = some r) (Classical.propDecidable _) (f x).1.2 0) = 1 := by
     rw [sum_eq_single r]; · simp [f, Qe]
     · intro x _ qj; rw [iG (by simp [f,Qe,qj])]
     · intro h; exact absurd (mV r) h
    have h4 : (4:ℝ) ≤ (2:ℝ) ^ n:=by
     exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hn : 2 ^ 2 ≤ 2 ^ n)
    linarith
   have qb : (0:ℝ) < (2:ℝ)^n:=by positivity
   have qs : cubeVariance f=1:=by
    unfold cubeVariance;rw [qh];have h1 : ∀ x : J n, dist (f x) Qd^2=1:=fun x => by
     rw [Ql]; change (1 : ℝ) ^ 2 = 1; norm_num
    simp [h1, qb.ne']
   have kc : 2 ≤ 2^(n - 1):=M2 (by norm_num : 2 ≤ 2^1) (Nat.pow_le_pow_right
    (by norm_num) (by omega)); have q8 : ∀ A : Finset (Fin n), A.Nonempty → subsetBarycenter f
    (posHalf A)=Qd ∧ subsetBarycenter f (negHalf A)=Qd:=fun A hA => ⟨q1 _
    (by rw [(Pk hA).1]; exact kc), q1 _ (by rw [(Pk hA).2]; exact kc)⟩
   have q5 : ∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A=0:=fun A hA => by
    unfold walshCoeffSq; rw [(q8 A hA).1, (q8 A hA).2, dS]; norm_num
   have qu : laplacianEnergy f=(n : ℝ)^2:=by
    have _ : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
    have kg : ∀ x : J n, barycenter (fun j : Fin n => f (flipCoord x j)) = Qd:=by
     intro x; refine Qr _ fun r => ?_; unfold Qn Qo
     have q9 : ∑ j : Fin n, (f (flipCoord x j)).1.2=(n : ℝ):=by simp [f,Qe]
     have ql : ∑ j : Fin n, (@ite ℝ ((f (flipCoord x j)).1.1 = some r) (Classical.propDecidable _)
       (f (flipCoord x j)).1.2 0) ≤ 1 := by
      by_cases qz : ∃ j : Fin n, flipCoord x j = r
      · obtain ⟨qc,qa⟩:=qz;rw [sum_eq_single qc]
        · simp [f, Qe, qa]
        · intro j _ hjj; refine iG ?_; simp only [f, Qe, oE]; intro qf; apply hjj
          have h1 : flipCoord x j j=!x j:=by simp [flipCoord]
          have h2 : flipCoord x qc j=x j:=by simp [flipCoord,uN hjj]
          rw [qf, ← qa, h2] at h1; cases x j <;> simp at h1
        · intro h; exact absurd (mV qc) h
      · have h0 : ∑ j : Fin n, (@ite ℝ ((f (flipCoord x j)).1.1 = some r) (Classical.propDecidable
         _) (f (flipCoord x j)).1.2 0)=0:=sZ fun j _ => iG fun qf => qz ⟨j,
         oJ qf⟩; linarith
     have hn2 : (2:ℝ) ≤ n:=n2.mpr hn;linarith
    unfold laplacianEnergy; simp_rw [kg, Ql]; simp [f, Qe]; field_simp [qb.ne']
   refine ⟨f, q7, fun S hS => Qw (starTree_isRTree _).1 q7 hS, qs, qu, sZ fun A hA => q5 A
    (mF.mp hA).2, ?_, sZ fun A hA => by rw [q5 A (mF.mp hA).2, mZ]⟩
   unfold halfCubeEnergy;rw [qh, sZ fun A hA => by
    rw [(q8 A (mF.mp hA).2).1, (q8 A (mF.mp hA).2).2, dS]; norm_num, mZ]
 · intro n hn;obtain ⟨w,q0,qg⟩:=Qz;let q : J n ≃ J (2 * 3) × J (n - 6) :=
    { toFun:=fun x => (fun i => x ⟨i.1,by omega⟩,fun j => x ⟨6+j.1,by omega⟩)
      invFun:=fun p k => if hk : k.1 < 6 then p.1 ⟨k.1,hk⟩ else p.2 ⟨k.1 - 6,by omega⟩
      left_inv:=fun x => funext fun k => by
       dsimp only []; split_ifs with hk
       · rfl
       · exact gA x (xF (by simp; omega))
      right_inv:=fun ⟨u,v⟩ => xP (funext fun i => fD i.2) (funext fun j => by
       dsimp only []; rw [gD (by omega : ¬(6 + j.1 < 6))]
       exact gA v (xF (by simp))) }
   let q3 : J n → Fin 3:=fun x => w (q x).1
   have m : ∀ u v, q3 (q.symm (u,v))=w u:=fun u v => by
    change w (q (q.symm (u,v))).1 = w u; rw [eA]
   have q4 : ∀ r : Fin 3, 16*(univ.filter (fun x : J n => q3 x=r)).card ≤ 7*(univ : Finset
     (J n)).card:=fun r => by
    have hc : (univ.filter (fun x : J n => q3 x = r)).card =
     2 ^ (n - 6) * (univ.filter (fun u : J (2 * 3) => w u = r)).card := by
     simp only [cF]; rw [← eC q.symm (fun x => if q3 x = r then 1 else 0), fP]
     have qe : ∀ u : J (2 * 3), ∑ v : J (n - 6), (if q3 (q.symm (u,v)) = r then 1 else 0) = 2
       ^ (n - 6)*(if w u=r then 1 else 0):=fun u => by
      simp_rw [m]; rw [sK, cV, Pe, eM]
     simp_rw [qe, ← mS]
    have q9 : (univ : Finset (J n)).card = 2 ^ (n - 6) * 64:=by
     rw [cV, Pe, ← nS hn, pow_add]; norm_num
    rw [hc,q9];nlinarith only [q0 r,Nat.zero_le (2^(n - 6))]
   have g : ∀ (A : Finset (Fin n)), A.Nonempty → ∀ (s : ℤ), (s=1 ∨ s=-1) → ∀ r : Fin 3, 16 *
     ((univ.filter (fun x : J n => walshChar A x = s)).filter (fun x => q3 x = r)).card ≤
      7 * (univ.filter (fun x : J n => walshChar A x = s)).card := by
    intro A hA s hs r;let d : Finset (Fin (2 * 3)) :=
     univ.filter (fun i : Fin (2 * 3) => (⟨i.1,by omega⟩ : Fin n) ∈ A)
    let q2 : Finset (Fin (n - 6)) :=
     univ.filter (fun j : Fin (n - 6) => (⟨6 + j.1,by omega⟩ : Fin n) ∈ A)
    have qk : ∀ u v, walshChar A (q.symm (u,v)) = walshChar d u * walshChar q2 v:=by
     intro u v; have hd : Disjoint (A.filter fun k : Fin n => k.1 < 6) (A.filter fun k : Fin n =>
       ¬k.1 < 6):=dF.mpr fun _ _ a b => b a
     have hu:=fU (fun k : Fin n => k.1 < 6) A
     unfold walshChar; conv_lhs => rw [← hu, prod_union hd]
     congr 1
     · refine Finset.prod_bij (fun k hk => (⟨k.1, (mF.mp hk).2⟩ : Fin (2 * 3))) (fun k hk =>
        mF.mpr ⟨mV _, (mF.mp hk).1⟩) (fun _ _ _ _ h => xF (by
        simpa using congrArg Fin.val h)) (fun i hi => ⟨⟨i.1,by have:=i.2;omega⟩, mF.mpr ⟨(mF.mp
        hi).2, i.2⟩, rfl⟩) (fun k hk => by simp [q, (mF.mp hk).2])
     · refine Finset.prod_bij (fun k hk => (⟨k.1 - 6,by have:=(mF.mp hk).2;omega⟩ : Fin (n - 6)))
        (fun k
          hk => by
           rcases mF.mp hk with ⟨hkA, hkn⟩
           refine mF.mpr ⟨mV _, ?_⟩
           rwa [show (⟨6+(k.1 - 6),by have:=k.2;omega⟩ : Fin n)=k from xF
             (by dsimp; omega)])
          (fun qr qn qq qm h => by
           have h1:=(mF.mp qn).2;have h2:=(mF.mp qm).2
           have h3 : qr.1 - 6=qq.1 - 6:=gA Fin.val h;exact xF (by omega))
          (fun j hj => ⟨⟨6+j.1,by have:=j.2;omega⟩, mF.mpr ⟨(mF.mp hj).2,
            Nat.not_lt.mpr (Nat.le_add_right 6 j.1)⟩, xF (by dsimp; omega)⟩)
          (fun k hk => by simp [q, (mF.mp hk).2])
    have qw : (univ.filter (fun x : J n => walshChar A x = s)).card = 2 ^ (n - 1):=by
     rcases hs with rfl | rfl
     · exact (Pk hA).1
     · exact (Pk hA).2
    have qv : ((univ.filter (fun x : J n => walshChar A x = s)).filter (fun x => q3 x = r)).card
      = ∑ u : J (2 * 3), if w u = r then (univ.filter (fun v : J (n - 6) =>
       walshChar d u * walshChar q2 v = s)).card else 0 := by
     rw [Finset.filter_filter, cF, ← eC q.symm (fun x => if walshChar A x = s ∧
       q3 x = r then 1 else 0), fP]; refine sC rfl fun u _ => ?_
     simp_rw [qk, m]
     by_cases k0 : w u = r
     · simp only [k0, and_true]; exact (cF _ _).symm
     · simp [k0]
    rw [qw, qv]
    by_cases qp : q2.Nonempty
    · have qo:=Pk qp
      have qt : ∀ u : J (2 * 3), (univ.filter (fun v : J (n - 6) => walshChar d u * walshChar
        q2 v=s)).card=2^(n - 6 - 1):=fun u => by
       rcases Pf d u with hu | hu <;>
        rcases hs with rfl | rfl <;> simp only [hu, oM, neg_mul]
       · exact qo.1
       · exact qo.2
       · have he : univ.filter (fun v => -walshChar q2 v = 1) = negHalf q2:=by
          ext v; simp only [negHalf, mF, mV, tA]; omega
         rw [he]; exact qo.2
       · have he : univ.filter (fun v => -walshChar q2 v = -1) = posHalf q2:=by
          ext v; simp only [posHalf, mF, mV, tA]; omega
         rw [he]; exact qo.1
      simp_rw [qt, ← sF, sK, eM]
      have qd : 2 ^ (n - 1) = 64 * 2 ^ (n - 6 - 1):=by
       obtain ⟨j,_⟩:=qp;have hj:=j.2;rw [show n - 1=6+(n - 6 - 1) by omega,pow_add];rfl
      rw [qd];nlinarith only [q0 r,Nat.zero_le (2^(n - 6 - 1))]
    · have qx : q2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp qp; have ka : d.Nonempty:=by
       obtain ⟨k,hk⟩:=hA
       by_cases kh : k.1 < 6
       · exact ⟨⟨k.1, kh⟩, mF.mpr ⟨mV _, hk⟩⟩
       · exfalso; refine qp ⟨⟨k.1 - 6, by omega⟩, mF.mpr ⟨mV _, ?_⟩⟩
         rwa [show (⟨6 + (k.1 - 6), by omega⟩ : Fin n) = k from xF (by simp; omega)]
      have kd : ∀ v : J (n - 6), walshChar q2 v=1:=fun _ => by simp [qx,walshChar]
      simp_rw [kd, mul_one]
      have qt : ∀ u : J (2 * 3), (if w u = r then (univ.filter (fun _ : J (n - 6) => walshChar
        d u=s)).card else 0)=if walshChar d u=s ∧ w u=r then 2^(n - 6) else 0:=fun u =>
        by
       by_cases h : walshChar d u = s ∧ w u = r
       · simp only [h.1, h.2, and_self, ↓reduceIte, cF, sK, cV, Pe, eM, mul_one]
       · rw [iG h]; by_cases h2 : w u = r
         · have h1 : walshChar d u ≠ s:=fun k => h ⟨k,h2⟩;simp [h1,h2]
         · simp [h2]
      simp_rw [qt, ← sF, sK, eM]
      have qd : 2 ^ (n - 1) = 32 * 2 ^ (n - 6):=by
       rw [show n - 1 = (n - 6) + 5 by omega, pow_add]; ring
      rw [qd]
      have qy : (univ.filter (fun u : J (2 * 3) =>
       walshChar d u = s ∧ w u = r)).card ≤ 14 := by
       rw [← Finset.filter_filter]; rcases hs with rfl | rfl
       · exact (qg d ka r).1
       · exact (qg d ka r).2
      nlinarith only [qy,Nat.zero_le (2^(n - 6))]
   let enc : J n → ℕ:=fun x => ∑ k : Fin n, if x k then 2^k.1 else 0
   have henc_bd : ∀ x : J n, enc x < 2^n ∧ ∀ y : J n, enc x=enc y → x=y:=by
    have hbd : ∀ (k : ℕ) (u : J k), (∑ i : Fin k,if u i then 2^i.1 else 0) < 2^k ∧
      ∀ v : J k, (∑ i : Fin k,if u i then 2^i.1 else 0) =
        (∑ i : Fin k,if v i then 2^i.1 else 0) → u=v:=by
     intro k;induction k with
     | zero => intro u;exact ⟨by simp,fun v _ => funext fun i => Fin.elim0 i⟩
     | succ k ih =>
      intro u;have hu:=(ih (fun i => u i.castSucc)).1
      refine ⟨by rw [uC,Fin.val_last,pow_succ];cases u (Fin.last k) <;> simp <;> omega,fun v h =>
        ?_⟩
      have hv:=(ih (fun i => v i.castSucc)).1;rw [uC,uC,Fin.val_last] at h
      have h0 : ∀ (a b : ℕ) (b1 b2 : Bool), a < 2^k → b < 2^k →
        a+(if b1 then 2^k else 0)=b+(if b2 then 2^k else 0) → b1=b2 ∧ a=b:=by
       intro a b b1 b2 _ _ he;cases b1 <;> cases b2 <;> simp at he ⊢ <;> omega
      obtain ⟨hl,heq⟩:=h0 _ _ _ _ hu hv h
      have hpr:=(ih (fun i => u i.castSucc)).2 (fun i => v i.castSucc) heq
      exact funext fun i => Fin.lastCases hl (congrFun hpr) i
    exact hbd n
   let rad : J n → ℝ:=fun x => 1+(1/8:ℝ)*((2:ℝ)^n)⁻¹*(enc x : ℝ)
   have hrad_bounds : ∀ x : J n, 1 ≤ rad x ∧ rad x ≤ 9/8:=fun x => by
    have hlt : (enc x : ℝ) ≤ (2:ℝ)^n:=by exact_mod_cast (henc_bd x).1.le
    have h2p : (0:ℝ) < (2:ℝ)^n:=by positivity
    have hnn : (0:ℝ) ≤ (1/8:ℝ)*((2:ℝ)^n)⁻¹*(enc x : ℝ):=by positivity
    refine ⟨by dsimp only [rad];linarith,?_⟩
    have : ((2:ℝ)^n)⁻¹*(enc x : ℝ) ≤ 1:=(inv_mul_le_iff₀ h2p).mpr (by linarith)
    dsimp only [rad];linarith
   let f : J n → StarTree (Fin 3):=fun x => Qe (q3 x) (lt_of_lt_of_le zL (hrad_bounds x).1)
   have q7 : Function.Injective f:=fun x y h => by
    have hr : rad x=rad y:=by simpa only [f,Qe] using gA (fun p : StarTree (Fin 3) => p.1.2) h
    have h2p : ((2:ℝ)^n) ≠ 0:=by positivity
    have he : (enc x : ℝ)=(enc y : ℝ):=by
     dsimp only [rad] at hr
     have : ((2:ℝ)^n)⁻¹*(enc x : ℝ)=((2:ℝ)^n)⁻¹*(enc y : ℝ):=by linarith
     exact mul_left_cancel₀ (inv_ne_zero h2p) this
    exact (henc_bd x).2 y (by exact_mod_cast he)
   have z : ∀ (S : Finset (J n)), S.Nonempty →
     (∀ r : Fin 3, 16*(S.filter (fun x => q3 x=r)).card ≤ 7*S.card) →
     subsetBarycenter f S=Qd:=fun S hSn hle => Qu f hSn fun r => by
    have ht : (S.card : ℝ) ≤ ∑ x ∈ S, (f x).1.2:=
     (by simp : (S.card : ℝ)=∑ _ ∈ S, (1:ℝ)).trans_le (sL fun x _ => (hrad_bounds x).1)
    have hr : ∑ x ∈ S, (@ite ℝ ((f x).1.1=some r) (Classical.propDecidable _) (f x).1.2 0) ≤
      (9/8:ℝ)*((S.filter (fun x => q3 x=r)).card : ℝ):=by
     have he : ∀ x, (@ite ℝ ((f x).1.1=some r) (Classical.propDecidable _) (f x).1.2 0) =
       if q3 x=r then rad x else 0:=fun x => by by_cases h : q3 x=r <;> simp [f,Qe,h]
     simp_rw [he,← sF];exact (sL fun x _ => (hrad_bounds x).2).trans (by rw [sK,nM,mul_comm])
    have hc : 16*((S.filter (fun x => q3 x=r)).card : ℝ) ≤ 7*(S.card : ℝ):=by exact_mod_cast hle r
    linarith
   have qh : barycenter f=Qd:=by
    have ke:=z univ ⟨fun _ => false,mV _⟩ q4
    let eu : {y : J n // y ∈ (univ : Finset (J n))} ≃ J n :=
     Equiv.subtypeUnivEquiv mV
    exact (P7 (starTree_isRTree _).1 eu f).symm.trans ke
   have q8 : ∀ A : Finset (Fin n), A.Nonempty → subsetBarycenter f (posHalf A)=Qd ∧
    subsetBarycenter f (negHalf A)=Qd:=fun A hA => ⟨z (posHalf A) (Pl A) (g A hA 1 (Or.inl
    rfl)), z (negHalf A) (Pm hA) (g A hA (-1) (Or.inr rfl))⟩
   have q5 : ∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A=0:=fun A hA => by
    unfold walshCoeffSq; rw [(q8 A hA).1, (q8 A hA).2, dS]; norm_num
   have qs : 1 ≤ cubeVariance f:=by
    unfold cubeVariance;rw [qh];have kb : (0:ℝ) < (2:ℝ)^n:=by positivity
    have hs : (2:ℝ) ^ n ≤ ∑ x : J n, dist (f x) Qd ^ 2:=by
     have h1 : ∀ x : J n, (1:ℝ) ≤ dist (f x) Qd^2:=fun x => by
      rw [Ql]; change 1 ≤ rad x ^ 2; nlinarith only [(hrad_bounds x).1]
     exact (by simp : (2 : ℝ) ^ n = ∑ _ : J n, (1 : ℝ)).trans_le (sL fun x _ => h1 x)
    exact (iM kb.ne').symm.trans_le (mL hs (iN.mpr
     kb.le))
   have q6 : 0 < laplacianEnergy f:=by
    have kf : 0 ≤ laplacianEnergy f:=by unfold laplacianEnergy;positivity
    refine t3 kf fun h0 => ?_
    obtain ⟨c,hc⟩:=(cat0_harmonic_iff_const (by omega) _ (starTree_isRTree _).1 f).1.mp h0.symm
    have qf : (fun _ : Fin n => false)=(fun _ : Fin n => true):=q7 ((hc _).trans (hc _).symm)
    have:=gF qf ⟨0,by omega⟩;simp at this
   refine ⟨f, q7, fun S hS => Qw (starTree_isRTree _).1 q7 hS, qs, q6, sZ fun A hA => q5 A
    (mF.mp hA).2, ?_, ?_, sZ fun A hA =>
    by rw [q5 A (mF.mp hA).2, mZ]⟩
   · unfold halfCubeEnergy;rw [qh, sZ fun A hA => by
      rw [(q8 A (mF.mp hA).2).1, (q8 A (mF.mp hA).2).2, dS]; norm_num, mZ]
   · unfold posHalfCubeEnergy;exact sZ fun A hA => by
      rw [(q8 A (mF.mp hA).2).1, qh, dS]; norm_num

/-- Sharp dimension phase transition `n = 4` for Walsh-Fourier spectral collapse on the `3`-ray
metric tripod `StarTree (Fin 3)`. -/
theorem tripod_spectral_collapse_threshold :
    (∀ {n : ℕ}, 1 ≤ n → n ≤ 3 → ∀ f : Cube n → StarTree (Fin 3),
      (walshEnergy f = 0 ↔ ∃ c : StarTree (Fin 3), ∀ x : Cube n, f x = c) ∧
      (laplacianWalshEnergy f = 0 ↔ ∃ c : StarTree (Fin 3), ∀ x : Cube n, f x = c)) ∧
    (∀ {n : ℕ}, 4 ≤ n → ∃ f : Cube n → StarTree (Fin 3), cubeVariance f = 1 ∧
      0 < laplacianEnergy f ∧
      (∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A = 0) ∧
      walshEnergy f = 0 ∧
      halfCubeEnergy f = 0 ∧
      posHalfCubeEnergy f = 0 ∧
      laplacianWalshEnergy f = 0) := by
 have ku : ∀ g : J 3 → StarTree (Fin 3),
  walshEnergy g=0 → ∃ c : StarTree (Fin 3), ∀ x : J 3, g x=c:=by
  intro g jl;have q8 : ∀ A : Finset (Fin 3), A.Nonempty →
   subsetBarycenter g (posHalf A)=subsetBarycenter g (negHalf A):=by
   intro A hA;have h0 : walshCoeffSq g A=0:=(Finset.sum_eq_zero_iff_of_nonneg fun B _ =>
     by unfold walshCoeffSq; positivity).mp jl A (mF.mpr ⟨mV _,hA⟩)
   unfold walshCoeffSq at h0;have hdn : 0 ≤ dist (subsetBarycenter g (posHalf A)) (subsetBarycenter
    g (negHalf A)):=dO;exact dist_eq_zero.mp (by nlinarith only [h0,hdn])
  let φ : Fin 3 → J 3 → ℝ:=fun r x =>
   2*(@ite ℝ ((g x).1.1=some r) (Classical.propDecidable _) (g x).1.2 0) - (g x).1.2
  have q9 : ∀ A : Finset (Fin 3), ∀ h : J 3 → ℝ, (∑ x ∈ posHalf A,h x)+∑ x ∈ negHalf A, h x =
    ∑ x : J 3, h x:=fun A h => by
   have hd : Disjoint (posHalf A) (negHalf A):=dF.mpr fun _ _ a b => by omega
   have hu : posHalf A ∪ negHalf A=univ:=by
    ext x; simp only [mU, posHalf, negHalf, mF, mV, tA, iff_true]; exact Pf A x
   rw [← sU hd,hu]
  have d : ∀ (S : Finset (J 3)), S.Nonempty → ∀ r : Fin 3, 0 < ∑ x ∈ S, φ r x → (subsetBarycenter
    g S).1.1 = some r ∧
    (subsetBarycenter g S).1.2 = (∑ x ∈ S,φ r x)/(S.card : ℝ) := by
   intro S hSn r qk;have _ : Nonempty {y : J 3 // y ∈ S}:=hSn.to_subtype
   have z0 : Qo (fun y : {u : J 3 // u ∈ S} => g y.1) <
    2 * Qn (fun y : {u : J 3 // u ∈ S} => g y.1) r := by
    unfold Qo Qn; rw [uA, sT S (fun x => (g x).1.2), sT S (fun x => @ite
      ℝ ((g x).1.1 = some r) (Classical.propDecidable _) (g x).1.2 0)]; dsimp only [φ] at qk
    simp only [sB, ← mS] at qk; linarith
   have jt : subsetBarycenter g S=Qe r _:=Qs (fun y : {u : J 3 // u ∈ S} => g y.1) r z0
   rw [jt];refine ⟨rfl,?_⟩;change (2*Qn (fun y : {u : J 3 // u ∈ S} => g y.1) r - Qo (fun y
     : {u : J 3 // u ∈ S} => g y.1))/(Fintype.card {u : J 3 // u ∈ S} : ℝ) = _
   rw [fY];congr 1;unfold Qn Qo
   rw [uA, sT S (fun x => (g x).1.2), sT S (fun x => @ite ℝ ((g x).1.1 =
     some r) (Classical.propDecidable _) (g x).1.2 0)]
   dsimp only [φ];simp only [sB,← mS]
  by_cases kk : ∃ q0 : Fin 3, 0 < ∑ x : J 3, φ q0 x
  · obtain ⟨q0,zj⟩:=kk;have qs : ∀ A : Finset (Fin 3), A.Nonempty →
     ∑ x : J 3, (walshChar A x : ℝ) * φ q0 x = 0 := by
     intro A hA;have zt:=q9 A (φ q0);have qy:=Pk hA;have kz:=q8 A hA
     have jd : ∑ x ∈ posHalf A, φ q0 x = ∑ x ∈ negHalf A, φ q0 x:=by
      by_cases hp : 0 < ∑ x ∈ posHalf A, φ q0 x
      · obtain ⟨qc,zd⟩:=d (posHalf A) (Pl A) q0 hp;rw [kz] at qc zd
        have kt : 0 < ∑ x ∈ negHalf A, φ q0 x:=by
         by_contra hle
         by_cases qx : ∃ r' : Fin 3, 0 < ∑ x ∈ negHalf A, φ r' x
         · obtain ⟨r',hr'⟩:=qx;have hb1':=(d (negHalf A) (Pm hA) r' hr').1
           have : r'=q0:=oJ (hb1'.symm.trans qc);subst this;linarith
         · have ho : subsetBarycenter g (negHalf A) = Qd:=by
            refine Qu g (Pm hA) fun r' => ?_
            have : ∑ x ∈ negHalf A, φ r' x ≤ 0:=t4 fun h => qx ⟨r',h⟩
            dsimp only [φ] at this; simp only [sB, ← mS] at this; linarith
           rw [ho] at qc; exact absurd qc.symm (J9 _)
        have hb2':=(d (negHalf A) (Pm hA) q0 kt).2
        rw [qy.1] at zd; rw [qy.2] at hb2'; norm_num at zd hb2'; linarith
      · have hn : 0 < ∑ x ∈ negHalf A, φ q0 x:=by linarith
        obtain ⟨qc,_⟩:=d (negHalf A) (Pm hA) q0 hn;rw [← kz] at qc;exfalso
        by_cases qx : ∃ r' : Fin 3, 0 < ∑ x ∈ posHalf A, φ r' x
        · obtain ⟨r',hr'⟩:=qx;have hb1':=(d (posHalf A) (Pl A) r' hr').1
          have : r'=q0:=oJ (hb1'.symm.trans qc);subst this;linarith
        · have ho : subsetBarycenter g (posHalf A) = Qd:=by
           refine Qu g (Pl A) fun r' => ?_
           have : ∑ x ∈ posHalf A, φ r' x ≤ 0:=t4 fun h => qx ⟨r',h⟩
           dsimp only [φ] at this; simp only [sB, ← mS] at this; linarith
          rw [ho] at qc; exact absurd qc.symm (J9 _)
     have zo : ∑ x : J 3, (walshChar A x : ℝ) * φ q0 x =
      (∑ x ∈ posHalf A,φ q0 x) - ∑ x ∈ negHalf A, φ q0 x := by
      have hd : Disjoint (posHalf A) (negHalf A):=dF.mpr fun _ _ a b => by omega
      have hu : posHalf A ∪ negHalf A = univ:=by
       ext x; simp only [mU, posHalf, negHalf, mF, mV, tA, iff_true]; exact Pf A x
      rw [← hu, sU hd, bE2]; congr 1
      · exact sC rfl fun x hx => by rw [(mF.mp hx).2, Int.cast_one, oM]
      · rw [← sN]; exact sC rfl fun x hx => by
         rw [(mF.mp hx).2, iR, Int.cast_one, nO2]
     linarith
    set μ := ((2:ℝ)^3)⁻¹ * ∑ y : J 3, φ q0 y;have hμ : 0 < μ := by dsimp only [μ];positivity
    have hp:=Py (φ q0)
    have kw : ∑ A ∈ univ.filter (fun A : Finset (Fin 3) => A.Nonempty), (((2 : ℝ) ^ 3)⁻¹ * ∑ x :
      J 3, (walshChar A x : ℝ) * φ q0 x)^2=0:=sZ fun A hA => by
      rw [qs A (mF.mp hA).2, mZ]; norm_num
    have ka : ∑ x : J 3, (φ q0 x - μ) ^ 2 = 0:=by
     have : ((2:ℝ)^3)⁻¹ * ∑ x : J 3, (φ q0 x - μ)^2=0:=hp.symm.trans kw
     norm_num at this; exact this
    refine ⟨Qe q0 hμ, fun x => ?_⟩; have hφx : φ q0 x = μ:=by
     have h0:=(Finset.sum_eq_zero_iff_of_nonneg fun y _ => qO (φ q0 y - μ)).mp ka x
      (mV x); nlinarith only [h0]
    dsimp only [φ] at hφx
    by_cases ky : (g x).1.1 = some q0
    · rw [iP ky] at hφx; exact xS (xP ky (show (g x).1.2 = μ by linarith))
    · rw [iG ky] at hφx; linarith [Qf (g x)]
  · have qa : ∀ (r : Fin 3) (A : Finset (Fin 3)), A.Nonempty → ∀ (s : ℤ), (s = 1 ∨ s = -1) → 2 * (∑
      x ∈ univ.filter (fun x : J 3 => walshChar A x = s), @ite ℝ ((g x).1.1 = some r)
      (Classical.propDecidable _) (g x).1.2 0) ≤
      ∑ x ∈ univ.filter (fun x : J 3 => walshChar A x = s), (g x).1.2 := by
     intro r A hA s hs
     suffices hle : ∑ x ∈ univ.filter (fun x : J 3 => walshChar A x = s), φ r x ≤ 0 by
      dsimp only [φ] at hle; simp only [sB, ← mS] at hle; linarith
     by_contra z0;have qk:=lt_of_not_ge z0
     have k0 : (∑ x ∈ posHalf A,φ r x) + ∑ x ∈ negHalf A, φ r x ≤ 0:=by
      rw [q9]; exact t4 fun h => kk ⟨r, h⟩
     rcases hs with rfl | rfl
     · have qc:=(d (posHalf A) (Pl A) r qk).1;rw [q8 A hA] at qc
       have zl : ∑ x ∈ negHalf A, φ r x < 0:=by change 0 < ∑ x ∈ posHalf A, _ at qk;linarith
       by_cases qx : ∃ r' : Fin 3, 0 < ∑ x ∈ negHalf A, φ r' x
       · obtain ⟨r',hr'⟩:=qx;have hb1':=(d (negHalf A) (Pm hA) r' hr').1
         have : r'=r:=oJ (hb1'.symm.trans qc);subst this;linarith
       · have ho : subsetBarycenter g (negHalf A)=Qd:=Qu g (Pm hA) fun r' => by
           have:=t4 fun h => qx ⟨r',h⟩
           dsimp only [φ] at this; simp only [sB, ← mS] at this; linarith
         rw [ho] at qc; exact absurd qc.symm (J9 _)
     · have qc:=(d (negHalf A) (Pm hA) r qk).1;rw [← q8 A hA] at qc
       have zk : ∑ x ∈ posHalf A, φ r x < 0:=by change 0 < ∑ x ∈ negHalf A, _ at qk;linarith
       by_cases qx : ∃ r' : Fin 3, 0 < ∑ x ∈ posHalf A, φ r' x
       · obtain ⟨r',hr'⟩:=qx;have hb1':=(d (posHalf A) (Pl A) r' hr').1
         have : r'=r:=oJ (hb1'.symm.trans qc);subst this;linarith
       · have ho : subsetBarycenter g (posHalf A)=Qd:=Qu g (Pl A) fun r' => by
           have:=t4 fun h => qx ⟨r',h⟩
           dsimp only [φ] at this; simp only [sB, ← mS] at this; linarith
         rw [ho] at qc; exact absurd qc.symm (J9 _)
    set D : ℝ:=∑ x : J 3, (g x).1.2;let w : Fin 3 → J 3 → ℝ:=fun r x =>
     @ite ℝ ((g x).1.1 = some r) (Classical.propDecidable _) (g x).1.2 0
    let Dr : Fin 3 → ℝ:=fun r => ∑ x : J 3, w r x;let Ur : Fin 3 → Finset (J 3):=fun r =>
     @Finset.filter (J 3) (fun x => (g x).1.1 = some r) (Classical.decPred _) univ
    have kh : Dr 0 + Dr 1 + Dr 2 = D:=by
     dsimp only [Dr, D, w]; rw [← sA, ← sA]
     refine sC rfl fun x _ => ?_; cases hx : (g x).1.1 with
     | none =>
      simp only [reduceCtorEq, ↓reduceIte, aZ2]; exact ((g x).2.1 hx).symm
     | some r =>
      fin_cases r <;> simp
    have kg : (Ur 0).card + (Ur 1).card + (Ur 2).card ≤ 8:=by
     have kq : ∀ x : J 3, (if x ∈ Ur 0 then 1 else 0) + (if x ∈ Ur 1 then 1 else 0) + (if x ∈ Ur
       2 then 1 else 0) ≤ 1:=fun x => by
      simp only [Ur, mF, mV, tA]; cases hx : (g x).1.1 with
      | none => simp
      | some r => fin_cases r <;> simp
     have hs:=sL (s:=(univ : Finset (J 3))) fun x _ => kq x
     simp only [sA, ← sF, Finset.filter_mem_eq_inter, Finset.univ_inter,
      sK, eM, mul_one, cV, Pe] at hs; omega
    let qj:=univ.filter (fun A : Finset (Fin 3) => A.Nonempty)
    have ke : ∀ x y : J 3, ((qj.filter (fun A => walshChar A y = walshChar A x)).card : ℝ) = if y
      = x then 7 else 3:=fun x y => by
     have qt:=Pu y x;have kp : ∑ A : Finset (Fin 3), (walshChar A y : ℝ)*(walshChar A x : ℝ) =
      1 + ∑ A ∈ qj, (if walshChar A y = walshChar A x then (1:ℝ) else -1) := by
      rw [← aE _ _ (mV (∅ : Finset (Fin 3)))]
      have h0 : (walshChar (∅ : Finset (Fin 3)) y : ℝ) * (walshChar ∅ x : ℝ) = 1:=by
       simp [walshChar]
      rw [h0]; congr 1; have jc : univ.erase (∅ : Finset (Fin 3)) = qj:=by
       ext A; simp [qj, nI]
      rw [jc]; refine sC rfl fun A _ => ?_
      rcases Pf A y with hy | hy <;>
       rcases Pf A x with hx | hx <;> simp [hy, hx]
     have ks : (qj.card : ℝ) = 7:=by
      have : qj=univ.erase ∅ := by ext A;simp [qj,nI]
      rw [this, cO (mV _), cV]; norm_num
     have zu : ∑ A ∈ qj, (if walshChar A y = walshChar A x then (1 : ℝ) else -1) =
      2 * ((qj.filter (fun A => walshChar A y = walshChar A x)).card : ℝ) - 7 := by
      have : ∀ A : Finset (Fin 3), (if walshChar A y = walshChar A x then (1 : ℝ) else -1) = (if
        walshChar A y=walshChar A x then (2:ℝ) else 0) - 1:=fun _ => by
       split_ifs <;> norm_num
      simp_rw [this, sB, ← sF, sK, nM, ks]; ring
     rw [kp, zu] at qt
     by_cases zg : y = x
     · simp only [zg, ↓reduceIte] at qt ⊢; linarith
     · simp only [zg, ↓reduceIte] at qt ⊢; linarith
    have qp : ∀ {u v : J 3}, u ≠ v → ∀ z : J 3, ((qj.filter (fun A => walshChar A u =
      walshChar A v ∧ walshChar A z = walshChar A u)).card : ℝ) =
      if z = u ∨ z = v then 3 else 1 := by
     intro u v huv z
     have h4 : ∀ A : Finset (Fin 3), (if walshChar A u = walshChar A v ∧ walshChar A z = walshChar A
       u then (4 : ℝ) else 0) = 1 + (walshChar A u : ℝ) * (walshChar A v : ℝ) + (walshChar A z : ℝ)
       * (walshChar A u : ℝ)+(walshChar A z : ℝ)*(walshChar A v : ℝ):=fun A => by
      rcases Pf A u with hu | hu <;>
       rcases Pf A v with hv | hv <;>
       rcases Pf A z with hz | hz <;> simp [hu, hv, hz] <;> norm_num
     have qh:=sC (rfl : (univ : Finset (Finset (Fin 3)))=_) fun A _ => h4 A
     simp only [sA, Pu, iG huv, aZ2, sK, cV, Fintype.card_finset, fN, nM] at qh
     rw [← aE _ _ (mV (∅ : Finset (Fin 3)))] at qh
     have jc : univ.erase (∅ : Finset (Fin 3)) = qj:=by
      ext A; simp [qj, nI]
     have h0 : (if walshChar (∅ : Finset (Fin 3)) u = walshChar ∅ v ∧ walshChar ∅ z = walshChar ∅ u
       then (4:ℝ) else 0) = 4 := by
      simp [walshChar]
     rw [jc, h0, ← sF, sK, nM] at qh
     by_cases jo : z = u
     · subst jo; simp [huv] at qh ⊢; norm_num at qh; linarith
     · by_cases zf : z = v
       · subst zf; simp [jo] at qh ⊢; norm_num at qh; linarith
       · have jv : ¬(z=u ∨ z=v):=by tauto
         rw [iG jv]; simp [jo, zf] at qh; linarith
    have q4 : ∀ r : Fin 3, let k:=(Ur r).card
     Dr r ≤ (if k = 0 then 0 else if k = 1 then (3/10 : ℝ)
      else (k : ℝ)/(2 * (k : ℝ) + 4)) * D := by
     intro r k;have qo : ∑ x ∈ Ur r, (g x).1.2=Dr r:=by dsimp only [Dr,w,Ur];rw [sF]
     by_cases jz : k = 0
     · have he : Ur r = ∅ := card_eq_zero.mp jz;rw [iP jz,zero_mul,← qo,he,sum_empty]
     · rw [iG jz]
       by_cases jy : k = 1
       · rw [iP jy];obtain ⟨q2,kj⟩:=Finset.card_eq_one.mp jy
         have jj : Dr r=(g q2).1.2:=by rw [← qo,kj,k4]
         have hs:=sL (s:=qj) fun A hA => qa r A (mF.mp hA).2 (walshChar A q2)
          (Pf A q2)
         have qg : ∀ h : J 3 → ℝ, ∑ A ∈ qj, ∑ y ∈ univ.filter (fun y => walshChar A y = walshChar
           A q2), h y=4*h q2+3 * ∑ y : J 3, h y:=fun h => by
          simp_rw [sF]; rw [sV]
          have kq : ∀ y : J 3, (∑ A ∈ qj,if walshChar A y = walshChar A q2 then h y else 0) =
            (if y=q2 then 4 else 0)*h y+3*h y:=fun y => by
           rw [← sF, sK, nM, ke q2 y]; split_ifs <;> ring
          simp_rw [kq, sA, ← mS]; congr 1; rw [sum_eq_single q2]
          · simp
          · intro y _ hy; simp [hy]
          · intro h'; exact absurd (mV q2) h'
         rw [← mS, qg (w r), qg (fun y => (g y).1.2)] at hs; have jp : w r q2 = Dr r:=by
          have hm : q2 ∈ Ur r:=kj ▸ Finset.mem_singleton_self q2
          have ky : (g q2).1.1=some r:=by simpa [Ur] using hm
          dsimp only [w]; rw [iP ky, jj]
         change 2 * (4 * w r q2 + 3 * Dr r) ≤ 4 * (g q2).1.2 + 3 * D at hs
         rw [jp, ← jj] at hs; linarith
       · rw [iG jy];have zv : 2 ≤ k:=by omega
         have ql : ∀ u ∈ Ur r, ∀ v ∈ Ur r, u ≠ v → 2 * ((g u).1.2 + (g v).1.2) + 2 * Dr r ≤ D:=by
          intro u hu v hv huv;let ze:=qj.filter (fun A => walshChar A u=walshChar A v)
          have hs:=sL (s:=ze) fun A hA => qa r A (mF.mp (mF.mp hA).1).2
           (walshChar A u) (Pf A u)
          have qg : ∀ h : J 3 → ℝ, ∑ A ∈ ze, ∑ z ∈ univ.filter (fun z => walshChar A z =
            walshChar A u), h z=2*(h u+h v)+∑ z : J 3, h z:=fun h => by
           simp_rw [sF]; rw [sV]
           have kq : ∀ z : J 3, (∑ A ∈ ze,if walshChar A z = walshChar A u then h z else 0) =
             (if z=u ∨ z=v then 2 else 0)*h z+h z:=fun z => by
            rw [← sF, Finset.filter_filter, sK, nM, qp huv z]; split_ifs <;> ring
           simp_rw [kq, sA]; congr 1
           have zb : univ.filter (fun z : J 3 => z=u ∨ z=v)={u, v}:=by ext z;simp
           have : ∑ z : J 3, (if z = u ∨ z = v then (2 : ℝ) else 0) * h z =
            ∑ z ∈ univ.filter (fun z : J 3 => z = u ∨ z = v), 2 * h z := by
            rw [sF]; exact sC rfl fun z _ => by split_ifs <;> ring
           rw [this, zb, sum_pair huv]; ring
          rw [← mS, qg (w r), qg (fun z => (g z).1.2)] at hs
          have zq : w r u=(g u).1.2:=iP (by simpa [Ur] using hu)
          have zp : w r v=(g v).1.2:=iP (by simpa [Ur] using hv);rw [zq,zp] at hs
          change 2 * (2 * ((g u).1.2 + (g v).1.2) + Dr r) ≤ 2 * ((g u).1.2 + (g v).1.2) + D at hs
          linarith
         have ko : ∑ u ∈ Ur r, ∑ v ∈ (Ur r).erase u, (2 * ((g u).1.2 + (g v).1.2) + 2 * Dr r) ≤ ∑ u
          ∈ Ur r, ∑ _v ∈ (Ur r).erase u, D:=sL fun u hu => sL fun v hv => ql u hu
          v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
         have ja : ∀ u ∈ Ur r, (((Ur r).erase u).card : ℝ)=(k : ℝ) - 1:=fun u hu => by
          rw [cO hu, nB (by omega), n1]
         have js : (∑ u ∈ Ur r, ∑ _v ∈ (Ur r).erase u, D) = (k : ℝ) * ((k : ℝ) - 1) * D:=by
          have : ∀ u ∈ Ur r, (∑ _v ∈ (Ur r).erase u, D)=((k : ℝ) - 1)*D:=fun u hu => by
           rw [sK, nM, ja u hu]
          rw [sC rfl this, sK, nM]; ring
         have jw : (∑ u ∈ Ur r, ∑ v ∈ (Ur r).erase u, (2 * ((g u).1.2 + (g v).1.2) + 2 * Dr r)) =
          (2 * (k : ℝ) + 4) * ((k : ℝ) - 1) * Dr r := by
          have kq : ∀ u ∈ Ur r, (∑ v ∈ (Ur r).erase u, (2 * ((g u).1.2 + (g v).1.2) + 2 * Dr r)) =
            (2*(k : ℝ) - 4)*(g u).1.2+2*(k : ℝ)*Dr r:=fun u hu => by
           have jc : ∑ v ∈ (Ur r).erase u, (g v).1.2 = Dr r - (g u).1.2:=by
            have:=aE (Ur r) (fun v => (g v).1.2) hu;linarith [qo]
           have : ∀ v : J 3, 2 * ((g u).1.2 + (g v).1.2) + 2 * Dr r = (2 * (g u).1.2 + 2 * Dr r)
             + 2*(g v).1.2:=fun _ => by
            ring
           simp_rw [this, sA, sK, nM, ← mS, ja u hu, jc]; ring
          rw [sC rfl kq, sA, ← mS, qo, sK, nM]; ring
         rw [jw,js] at ko;have jx : (2:ℝ) ≤ k:=n2.mpr zv
         have h1 : (2*(k : ℝ)+4)*Dr r ≤ (k : ℝ)*D:=le_of_mul_le_mul_right (by linarith)
          (by linarith : (0 : ℝ) < (k : ℝ) - 1)
         have kr : (0:ℝ) < 2*(k : ℝ)+4:=by linarith
         rw [div_mul_eq_mul_div, le_div_iff₀ kr]; linarith
    let cf : ℕ → ℝ:=fun k =>
     if k = 0 then 0 else if k = 1 then (3/10 : ℝ) else (k : ℝ)/(2 * (k : ℝ) + 4)
    have kf : ∀ qf qe qd : ℕ, qf + qe + qd ≤ 8 → cf qf + cf qe + cf qd ≤ 39/40:=by
     have qm : ∀ k ≤ 3, cf k ≤ 3/10:=fun k hk => by
      have : k=0 ∨ k=1 ∨ k=2 ∨ k=3:=by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num [cf]
     have za : ∀ k, 4 ≤ k → k ≤ 8 → cf k ≤ 3/8 ∨ (k ≥ 7 ∧ cf k ≤ 2/5):=fun k h4 h8 => by
      have : k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8:=by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [cf]
     have kn : ∀ a b c : ℕ, a + b + c ≤ 8 → 4 ≤ a → cf a + cf b + cf c ≤ 39/40:=by
      intro a b c zx ha4; rcases za a ha4 (by omega) with ha | ⟨ha7, ha⟩
      · by_cases hb4 : 4 ≤ b
        · have jh : a=4:=by omega
          have jg : b=4:=by omega
          have jf : c=0:=by omega
          subst jh jg jf; norm_num [cf]
        · by_cases hc4 : 4 ≤ c
          · have : a=4 ∧ b=0 ∧ c=4:=by omega
            rcases this with ⟨rfl, rfl, rfl⟩; norm_num [cf]
          · linarith [qm b (by omega), qm c (by omega)]
      · have : b=0 ∨ c=0:=by omega
        rcases this with rfl | rfl
        · have zc : cf 0=0:=by norm_num [cf]
          linarith [zc, qm c (by omega)]
        · have zc : cf 0=0:=by norm_num [cf]
          linarith [zc, qm b (by omega)]
     intro qf qe qd h
     by_cases h0 : 4 ≤ qf
     · exact kn qf qe qd h h0
     · by_cases h1 : 4 ≤ qe
       · linarith [kn qe qf qd (by omega) h1]
       · by_cases h2 : 4 ≤ qd
         · linarith [kn qd qf qe (by omega) h2]
         · linarith [qm qf (by omega), qm qe (by omega), qm qd (by omega)]
    have jk : 0 ≤ D := sO fun x _ => Qf (g x); have k0 : D ≤ (39/40:ℝ) * D:=by
     calc
      D=Dr 0+Dr 1+Dr 2:=kh.symm
      _ ≤ (cf (Ur 0).card + cf (Ur 1).card + cf (Ur 2).card) * D := by
       rw [add_mul, add_mul]; linarith [q4 0, q4 1, q4 2]
      _ ≤ (39/40:ℝ) * D:=mR (kf _ _ _ kg) jk
    have zy : D=0:=by linarith
    refine ⟨Qd, fun x => Qg ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Qf (g y)).mp zy x (mV x)
 constructor
 · intro n hn1 hn3 f
   have qb : (∃ c,∀ x,f x=c) → walshEnergy f=0 ∧ laplacianWalshEnergy f=0:=by
    rintro ⟨c, hc⟩
    have zh : ∀ S : Finset (J n), S.Nonempty → subsetBarycenter f S=c:=fun S hS => by
     have _ : Nonempty {y : J n // y ∈ S}:=hS.to_subtype
     refine P4 (starTree_isRTree _).1 fun q => sL fun y _ => by simp [hc y.1]
    have jm : ∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A=0:=fun A hA => by
     unfold walshCoeffSq; rw [zh _ (Pl A), zh _ (Pm hA), dS]; norm_num
    exact ⟨sZ fun A hA => jm A (mF.mp hA).2, sZ fun A hA =>
     by rw [jm A (mF.mp hA).2, mZ]⟩
   have qn : walshEnergy f=0 → ∃ c, ∀ x, f x=c:=fun h0 => by
    have hp:=Qv hn3 (starTree_isRTree (Fin 3)).1 f
    let g : J 3 → StarTree (Fin 3):=fun z => f (fun i => z ⟨i.1,by omega⟩)
    have zr : walshEnergy g=0:=hp.2.2.1.trans h0;obtain ⟨c,hc⟩:=ku g zr
    refine ⟨c,fun x => ?_⟩;let z : J 3:=fun k => if hk : k.1 < n then x ⟨k.1,hk⟩ else false
    have zw : g z=f x:=gA f (funext fun i => fD i.2);rw [← zw,hc z]
   have kd : walshEnergy f ≤ laplacianWalshEnergy f:=by
    unfold walshEnergy laplacianWalshEnergy; refine sL fun A hA => ?_
    have h1 : (1:ℝ) ≤ (A.card : ℝ) ^ 2:=by
     have hc : (1:ℝ) ≤ A.card:=nO.mpr (mF.mp hA).2.card_pos;nlinarith only [hc]
    have jn : 0 ≤ walshCoeffSq f A:=by unfold walshCoeffSq;positivity
    exact le_mul_of_one_le_left jn h1
   have km : 0 ≤ walshEnergy f:=sO fun _ _ => by unfold walshCoeffSq;positivity
   exact ⟨⟨qn,fun h => (qb h).1⟩, ⟨fun h => qn (lA (kd.trans_eq h) km), fun h => (qb
    h).2⟩⟩
 · intro n hn;let q7 : J 2 → J 2 → J 2:=fun a b i =>
    let c0:=a 0 && b 0;let c1:=yX (a 0 && b 1) (a 1 && b 0);let c2:=a 1 && b 1
    match i with
    | ⟨0, _⟩ => yX c0 c2
    | ⟨1, _⟩ => yX c1 c2
   have qu : ∀ m : J 2, q7 m (fun _ => false)=fun _ => false:=fun m => by
    ext i; fin_cases i <;> simp [q7]
   have kc : ∀ m u v : J 2, q7 m (fun i => yX (u i) (v i)) = fun i => yX (q7 m u i) (q7 m v i):=by
    intro m u v; ext i; fin_cases i <;> dsimp only [q7] <;>
     cases m 0 <;> cases m 1 <;> cases u 0 <;> cases u 1 <;> cases v 0 <;> cases v 1 <;> rfl
   have kb : ∀ qr qq u : J 2, q7 qr u = q7 qq u → qr = qq ∨ u = fun _ => false:=by
    intro qr qq u h;have h0:=gF h 0;have h1:=gF h 1;dsimp only [q7] at h0 h1
    by_cases hu : u = fun _ => false
    · exact Or.inr hu
    · left;have hnu : ¬(u 0=false ∧ u 1=false):=fun ⟨e0,e1⟩ => hu
        (funext fun j => by fin_cases j <;> assumption);suffices s : qr 0=qq 0 ∧ qr 1=qq 1 from
        funext fun (i : Fin 2) => by fin_cases i <;> simp [s.1, s.2]
      revert h0 h1 hnu;cases qr 0 <;> cases qr 1 <;> cases qq 0 <;> cases qq 1 <;> cases u 0 <;>
       cases u 1 <;> intro _ _ _ <;> first | exact ⟨rfl,rfl⟩ | contradiction
   let qz : Option (J 2) → Fin 3:=fun p =>
    match p with
    | none => 2
    | some m => if m 1 then 1 else 0
   have je : ∀ r : Fin 3, (univ.filter (fun p : Option (J 2) => qz p=r)).card ≤
     if (2:ℕ) = 2 then (if r = 2 then 1 else 2) else 3 := by
    let zm : J 2 ≃ Bool × Bool :=
     { toFun:=fun m => (m 0,m 1)
       invFun:=fun p i => match i with | ⟨0,_⟩ => p.1 | ⟨1,_⟩ => p.2
       left_inv:=fun m => by ext i;fin_cases i <;> rfl
       right_inv:=fun ⟨_,_⟩ => rfl }
    intro r; simp only [↓reduceIte, cF, Fintype.sum_option, ← eC zm.symm (fun m
     => if qz (some m) = r then 1 else 0), fP, fB]
    fin_cases r <;> simp [qz, zm]
   let q5 : J (2*2) → Fin 3:=Qx q7 qz
   have q3 : ∀ A : Finset (Fin (2*2)), A.Nonempty → ∀ r : Fin 3, ((posHalf A).filter (fun z => q5
     z=r)).card ≤ 4 ∧ ((negHalf A).filter (fun z => q5 z=r)).card ≤ 4:=fun A hA r => by
    simpa using Qy (k:=2) (Or.inl rfl) q7 qu kc kb qz je rfl A hA r
   let q1 : J (2*2) → StarTree (Fin 3):=fun z => Qe (q5 z) zL
   have qw : ∀ A : Finset (Fin (2*2)), A.Nonempty → subsetBarycenter q1 (posHalf A)=Qd ∧
     subsetBarycenter q1 (negHalf A)=Qd:=fun A hA => by
    have hc:=Pk hA
    have zn : ∀ S : Finset (J (2 * 2)), S.card = 8 → (∀ r : Fin 3, (S.filter (fun z => q5 z =
      r)).card ≤ 4) → subsetBarycenter q1 S=Qd:=fun S hSc hle => by
     refine Qu q1 (cP.mp (by omega)) fun r => ?_
     have ht : ∑ z ∈ S, (q1 z).1.2=8:=by simp [q1,Qe,hSc]
     have hr : ∑ z ∈ S, (@ite ℝ ((q1 z).1.1 = some r) (Classical.propDecidable _) (q1 z).1.2 0) =
      ((S.filter (fun z => q5 z = r)).card : ℝ) := by
      rw [cF, Nat.cast_sum]; exact sC rfl fun z _ => by by_cases hz : q5 z = r <;> simp [q1, Qe, hz]
     have h4 : ((S.filter (fun z => q5 z=r)).card : ℝ) ≤ 4:=by exact_mod_cast hle r
     linarith
    exact ⟨zn _ (by simpa using hc.1) fun r => by simpa [q5] using (q3 A hA r).1, zn _
     (by simpa using hc.2) fun r => by simpa [q5] using (q3 A hA r).2⟩
   have kv : barycenter q1=Qd:=by
    refine Qr q1 fun r => ?_; unfold Qn Qo
    have ht : ∑ z : J (2*2), (q1 z).1.2=16:=by simp [q1,Qe]
    let q6 : Finset (Fin (2*2)):={0};have kl : q6.Nonempty:=Finset.singleton_nonempty 0
    have hd : Disjoint (posHalf q6) (negHalf q6):=dF.mpr fun _ _ a b => by omega
    have hu : posHalf q6 ∪ negHalf q6 = univ:=by
     ext z; simp only [mU, posHalf, negHalf, mF, mV, tA, iff_true]; exact
      Pf q6 z
    have hr : ∑ z : J (2 * 2), (@ite ℝ ((q1 z).1.1 = some r) (Classical.propDecidable _) (q1
      z).1.2 0) = (((posHalf q6).filter (fun z => q5 z = r)).card : ℝ) +
      (((negHalf q6).filter (fun z => q5 z = r)).card : ℝ) := by
     rw [← hu, sU hd]; simp [q1, Qe]
    have h1 : (((posHalf q6).filter (fun z => q5 z = r)).card : ℝ) ≤ 4:=by
     exact_mod_cast (q3 q6 kl r).1
    have h2 : (((negHalf q6).filter (fun z => q5 z = r)).card : ℝ) ≤ 4:=by
     exact_mod_cast (q3 q6 kl r).2
    linarith
   have jr : cubeVariance q1=1:=by
    unfold cubeVariance; rw [kv]; simp_rw [Ql]
    change ((2 : ℝ) ^ (2 * 2))⁻¹ * ∑ _ : J (2 * 2), (1 : ℝ) ^ 2 = 1; rw [sK, cV, Pe]; norm_num
   have kx : ∀ A : Finset (Fin (2*2)), A.Nonempty → walshCoeffSq q1 A=0:=fun A hA => by
    unfold walshCoeffSq; rw [(qw A hA).1, (qw A hA).2, dS]; norm_num
   have jq : walshEnergy q1=0:=sZ fun A hA => kx A (mF.mp hA).2
   have jb : halfCubeEnergy q1=0:=by
    unfold halfCubeEnergy; rw [kv, sZ fun A hA => by
     rw [(qw A (mF.mp hA).2).1, (qw A (mF.mp hA).2).2, dS]; norm_num, mZ]
   have ju : posHalfCubeEnergy q1=0:=sZ fun A hA => by
    rw [(qw A (mF.mp hA).2).1, kv, dS]; norm_num
   have j0 : laplacianWalshEnergy q1=0:=sZ fun A hA => by
    rw [kx A (mF.mp hA).2, mZ]
   have hp:=Qv (m:=2*2) (n:=n) (by omega) (starTree_isRTree (Fin 3)).1 q1
   let f : J n → StarTree (Fin 3):=fun x =>
    q1 (fun i : Fin (2 * 2) => x ⟨i.1, by omega⟩)
   have jl : walshEnergy f=0:=hp.2.2.1.trans jq
   have jm : ∀ A : Finset (Fin n), A.Nonempty → walshCoeffSq f A=0:=fun A hA => by
    have jn : ∀ B ∈ univ.filter (fun B : Finset (Fin n) => B.Nonempty), 0 ≤ walshCoeffSq f B:=fun
      B _ => mO (by norm_num) (qO _)
    exact (Finset.sum_eq_zero_iff_of_nonneg jn).mp jl A (mF.mpr ⟨mV _,hA⟩)
   have zs : cubeVariance f=1:=by obtain ⟨_,hv,_⟩:=hp;exact hv.trans jr
   have qv : 0 < laplacianEnergy f:=by
    have jn : 0 ≤ laplacianEnergy f:=by unfold laplacianEnergy;positivity
    refine t3 jn fun h0 => ?_
    have hvp:=(cat0_laplacian_poincare (by omega) _ (starTree_isRTree _).1 f).2.1;linarith
   exact ⟨f,zs,qv,jm,jl,hp.2.2.2.1.trans jb,hp.2.2.2.2.1.trans ju,hp.2.2.2.2.2.trans j0⟩

/-! ## Section 10: Sharp `n = 3` Onset and `sqrt n` Divergence of the Laplacian Upper Ratio -/
private theorem QA {m : ℕ} (hm : 1 ≤ m) : 1 / (2 * sqrt (m : ℝ)) ≤ ((2 * m).choose m : ℝ) / (4 : ℝ)
  ^ m:=by
 obtain ⟨k,rfl⟩ : ∃ k : ℕ, m=k+1:=⟨m - 1,by omega⟩;clear hm;induction k with
 | zero => norm_num
 | succ k ih =>
  set r:=k+1;have z : (0:ℝ) < r:=nZ.mpr (by omega)
  have q : (0:ℝ) < (r : ℝ)+1:=by linarith
  have j : (2*(r+1)).choose (r+1)*(r+1)=2*(2*r+1)*(2*r).choose r:=by
   have h1:=Nat.add_one_mul_choose_eq (2*r+1) r
   have h2:=Nat.add_one_mul_choose_eq (2*r) r;have b : (2*r+1).choose r=(2*r +
    1).choose (r+1):=Nat.choose_symm_of_eq_add (by omega)
   have ha : 2*r+1+1=2*(r+1):=by omega
   have hb : 2*r+1=2*r+1:=rfl;rw [ha] at h1
   have h3:=Nat.choose_succ_right_eq (2*r) r;have hc : 2*r - r=r:=by omega
   rw [hc] at h3;have h4 : (2*r+1).choose r*(r+1)=(2*r+1)*(2*r).choose r:=by
    rw [b];exact h2.symm
   have h5 : (2*(r+1)).choose (r+1)*(r+1)=2*(r+1)*(2*r+1).choose r:=by
    nlinarith only [h1]
   nlinarith only [h4,h5]
  have y : (((2*(r+1)).choose (r+1) : ℕ) : ℝ)/(4:ℝ)^(r+1) =
   ((2*(r : ℝ)+1)/(2*((r : ℝ)+1)))*(((2*r).choose r : ℕ) : ℝ)/(4:ℝ)^r:=by
   have v : (((2*(r+1)).choose (r+1) : ℕ) : ℝ)*((r : ℝ)+1)=2*(2*(r : ℝ)+1)*(((2
     * r).choose r : ℕ) : ℝ) := by
    exact_mod_cast j
   have g : ((4:ℝ)^r) ≠ 0:=by positivity
   rw [pow_succ (4:ℝ) r];field_simp [g,q.ne'];linarith [v]
  have w : 1/(2*sqrt ((r : ℝ)+1)) ≤ ((2*(r : ℝ)+1)/(2*((r : ℝ)+1)))*(1/(2*sqrt (r : ℝ))):=by
   have hsr : 0 < sqrt (r : ℝ):=qP.mpr z;have c : 0 < sqrt ((r : ℝ)+1):=qP.mpr q
   rw [div_mul_div_comm,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
   have u : (4*((r : ℝ)+1)*sqrt (r : ℝ))^2 ≤
    ((2*(r : ℝ)+1)*(2*sqrt ((r : ℝ)+1)))^2:=by
    rw [mW,sQ z.le,mW (2*(r : ℝ)+1),mW 2,sQ q.le];nlinarith only [q.le]
   exact t4 fun d => not_lt_of_ge u (by
    have hlt' : (2*(r : ℝ)+1)*(2*sqrt ((r : ℝ)+1)) < 4*((r : ℝ)+1)*sqrt (r : ℝ):=by
     linarith only [d]
    have hm:=mul_self_lt_mul_self (by positivity) hlt';rw [← sq,← sq] at hm;linarith only [hm, u])
  have hm:=mL ih
    (by positivity : 0 ≤ (2 * (r : ℝ) + 1)/(2 * ((r : ℝ) + 1)))
  have hrw : (r+1 : ℕ)=k+1+1:=rfl
  rw [show (((k+1+1 : ℕ) : ℝ))=(r : ℝ)+1 by dsimp only [r];push_cast;ring]
  refine w.trans (hm.trans (t5 ?_));rw [y,mul_div_assoc]

/-- Sharp `n = 3` failure of the Hilbert-space Laplacian upper bound `(1 / 4) * E_Δ` on the `3`-ray
metric tripod `StarTree (Fin 3)` (matching the `n ≤ 2` universal bound `cat0_dim_two_sharp_bessel`).
-/
theorem tripod_laplacian_dim_three_exceeds :
    ∃ f : Cube 3 → StarTree (Fin 3), cubeVariance f = 3/2 ∧ walshEnergy f = 3/2 ∧
      laplacianEnergy f = 21 ∧
      laplacianWalshEnergy f = 49/8 ∧
      (1/4:ℝ) * laplacianEnergy f < laplacianWalshEnergy f := by
 let f : J 3 → StarTree (Fin 3):=fun x =>
  match x 0, x 1, x 2 with
  | false, false, false => Qd
  | true,  false, false => Qd
  | false, true,  false => Qe 1 (by norm_num : (0:ℝ) < 2)
  | true,  true,  false => Qe 1 (by norm_num : (0:ℝ) < 2)
  | false, false, true  => Qe 0 zL
  | true,  false, true  => Qe 1 (by norm_num : (0:ℝ) < 2)
  | false, true,  true  => Qd
  | true,  true,  true  => Qe 2 zL
 let g : J 3 → ℝ:=fun x =>
  match x 0, x 1, x 2 with
  | false, false, false => 0
  | true,  false, false => 0
  | false, true,  false => 2
  | true,  true,  false => 2
  | false, false, true  => -1
  | true,  false, true  => 2
  | false, true,  true  => 0
  | true,  true,  true  => -1
 have c : ∀ x : J 3, 2*(@ite ℝ ((f x).1.1=some 1) (Classical.propDecidable _) (f x).1.2 0) -
   (f x).1.2=g x:=fun x => by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
   simp [f,g,h0,h1,h2,Qd,Qe] <;> norm_num
 let k : Bool × Bool × Bool ≃ J 3 :=
  { toFun:=fun ⟨b0,b1,b2⟩ i => match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2
    invFun:=fun x => (x 0,x 1,x 2)
    left_inv:=fun ⟨_,_,_⟩ => rfl
    right_inv:=fun x => by ext i;fin_cases i <;> rfl }
 have q6 : ∀ b0 b1 b2 : Bool, (f (k (b0,b1,b2))).1.1 = match b0, b1, b2 with
  | false, false, false => none | true, false, false => none
  | false, true, false => some 1 | true, true, false => some 1
  | false, false, true => some 0 | true, false, true => some 1
  | false, true, true => none | true, true, true => some 2:=by
  intro b0 b1 b2;cases b0 <;> cases b1 <;> cases b2 <;> rfl
 have q2 : ∀ b0 b1 b2 : Bool, (f (k (b0,b1,b2))).1.2 = match b0, b1, b2 with
  | false, false, false => 0 | true, false, false => 0
  | false, true, false => 2 | true, true, false => 2
  | false, false, true => 1 | true, false, true => 2
  | false, true, true => 0 | true, true, true => 1:=by
  intro b0 b1 b2;cases b0 <;> cases b1 <;> cases b2 <;> rfl
 have v : ∀ h : J 3 → ℝ, ∑ x : J 3, h x=h (k (false,false,false))+h (k (false, false,
   true))+h (k (false,true,false))+h (k (false,true,true))+h (k (true,false,false))+h
   (k (true,false,true))+h (k (true,true,false))+h (k (true,true,true)):=fun h => by
  rw [← fE k (fun p => h (k p)) h (fun _ => rfl)];simp only [fP,fB];ring
 have ke : barycenter f=Qe 1 (by norm_num : (0:ℝ) < (2*6 - 8)/8):=by
  have qk : Qn f 1=6:=by unfold Qn;rw [v];simp only [q6,q2];norm_num [xI]
  have q7 : Qo f=8:=by unfold Qo;rw [v];simp only [q2];norm_num
  have qm : Qo f < 2*Qn f 1:=by linarith
  have hb:=Qs f 1 qm;refine hb.trans ?_;apply xS;refine xP rfl ?_
  change (2*Qn f 1 - Qo f)/(Fintype.card (J 3) : ℝ)=_;rw [qk,q7,Pe,nW,nC]
  change ((2:ℝ)*6 - 8)/(2:ℝ)^3=(2*6 - 8)/8;norm_num
 have q1 : ∀ (x : J 3) {t : ℝ} (ht : 0 < t), dist (f x) (Qe 1 ht)=|g x - t| := fun x {t} ht =>
   by
  have kb : dist (Qd : StarTree (Fin 3)) (Qe 1 ht)=|0 - t|:=by
   rw [dC,Ql,zB,aK,aP ht];rfl
  have ka : dist (Qe (1 : Fin 3) (by norm_num : (0:ℝ) < 2)) (Qe 1 ht)=|2 - t| := Qi (h:=rfl)
  have qo : ∀ r : Fin 3, r ≠ 1 → dist (Qe r (by norm_num : (0:ℝ) < 1)) (Qe 1 ht)=|-1 - t| := fun
    r hr => by
   have hd : dist (Qe r (by norm_num : (0:ℝ) < 1)) (Qe 1 ht)=1+t:=Qk
     (by simpa [Qe] using hr)
   rw [hd,show (-1 : ℝ) - t=-(1+t) by ring,aK,aP (by linarith)]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp only [f,g,h0,h1,h2] <;>
   first | exact kb | exact ka | exact qo 0 (by omega) | exact qo 2 (by omega)
 have qq : cubeVariance f=3/2:=by
  unfold cubeVariance;rw [ke,v];simp only [q1,qA,g,k];norm_num
 have m : ∀ A : Finset (Fin 3), A.Nonempty →
  walshCoeffSq f A=(((2:ℝ)^3)⁻¹ * ∑ x : J 3, (walshChar A x : ℝ)*g x)^2:=by
  intro A hA
  have w : ∀ x : J 3, walshChar A x = (if (0 : Fin 3) ∈ A ∧ x 0 = true then -1 else 1) * (if (1 :
    Fin 3) ∈ A ∧ x 1 = true then -1 else 1) * (if (2 : Fin 3) ∈ A ∧ x 2 = true then -1 else 1) :=
    fun x => by
   unfold walshChar;have kf : A=univ.filter (fun i : Fin 3 => i ∈ A):=by ext i;simp
   conv_lhs => rw [kf]
   rw [prod_filter,Fin.prod_univ_three]
   have qz (i : Fin 3) : (if i ∈ A then if x i=true then (-1:ℤ) else 1 else 1)=
    if i ∈ A ∧ x i=true then -1 else 1:=by by_cases h : i ∈ A <;> simp [h]
   rw [qz 0,qz 1,qz 2]
  have q : ∀ (S : Finset (J 3)), S.card=4 → 0 ≤ ∑ x ∈ S, g x → (∑ x ∈ S, g x=0 →
    subsetBarycenter f S = Qd) ∧ (∀ ql : 0 < ∑ x ∈ S, g x, subsetBarycenter f S =
     Qe 1 (a := (∑ x ∈ S,g x)/4) (by linarith)) := by
   intro S hSc q8;have _ : Nonempty {y : J 3 // y ∈ S}:=(cP.mp (by omega)).to_subtype
   let qS : {u : J 3 // u ∈ S} → StarTree (Fin 3):=fun y => f y.1
   have q3 : 2*Qn qS 1 - Qo qS=∑ x ∈ S, g x:=by
    unfold Qn Qo; rw [uA, sT S (fun x => (f x).1.2), sT S (fun x => @ite
      ℝ ((f x).1.1 = some 1) (Classical.propDecidable _) (f x).1.2 0), mS, ← sB]
    exact sC rfl fun x _ => c x
   refine ⟨fun h0 => ?_,fun ql => ?_⟩
   · refine Qr qS fun r => ?_
     by_cases hr : r = 1
     · subst hr; linarith
     · have hp:=Qq qS (nY hr);linarith
   · refine (Qs qS 1 (by linarith)).trans (xS (xP rfl ?_))
     change (2 * Qn qS 1 - Qo qS)/(Fintype.card {u : J 3 // u ∈ S} : ℝ) = (∑ x ∈ S,g x)/4
     rw [q3, fY, hSc]; norm_num
  have hc:=Pk hA;have qf : (posHalf A).card=4:=by simpa using hc.1
  have qg : (negHalf A).card=4:=by simpa using hc.2
  by_cases qh : ¬((0 : Fin 3) ∈ A) ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A
  · rcases qh with ⟨c0,c1,c2⟩
    have kc : subsetBarycenter f (posHalf A) = Qe 2 (by norm_num : (0:ℝ) < (2 * 1 - 1)/4):=by
     have _ : Nonempty {y : J 3 // y ∈ posHalf A}:=(cP.mp (by omega)).to_subtype
     have k0 : Qn (fun y : {u : J 3 // u ∈ posHalf A} => f y.1) 2 = 1:=by
      unfold Qn; rw [uA, sT (posHalf A) (fun x => @ite ℝ ((f x).1.1 = some 2)
        (Classical.propDecidable _) (f x).1.2 0)]; unfold posHalf; rw [sF, v]
      simp only [w, c0, c1, c2, fA, tA, q6, q2, k]; norm_num [xI]
     have q7 : Qo (fun y : {u : J 3 // u ∈ posHalf A} => f y.1) = 1:=by
      unfold Qo; rw [uA, sT (posHalf A) (fun x => (f x).1.2)]; unfold posHalf; rw [sF, v]
      simp only [w, c0, c1, c2, fA, tA, q2, k]; norm_num
     refine (Qs _ 2 (by linarith)).trans (xS (xP rfl ?_))
     change (2 * Qn _ 2 - Qo _)/(Fintype.card _ : ℝ) = _
     rw [k0, q7, fY, qf]; change (2 * 1 - 1)/(4 : ℝ) = (2 * 1 - 1)/4; rfl
    have qj : ∑ x ∈ negHalf A, g x = 5:=by
     unfold negHalf; rw [sF, v]; simp only [w, c0, c1, c2, fA, tA, k, g]; norm_num
    have kd : subsetBarycenter f (negHalf A)=Qe 1 (a:=(∑ x ∈ negHalf A,g x)/4) (by linarith)
     := (q _ qg (by linarith)).2 (by linarith)
    have qb : ∑ x : J 3, (walshChar A x : ℝ) * g x = -6:=by
     rw [v]; simp only [w, c0, c1, c2, fA, tA, k, g]; norm_num
    unfold walshCoeffSq; rw [kc, kd, Qk (by simp [Qe])]
    change (1/4 : ℝ) * ((2 * 1 - 1)/4 + (∑ x ∈ negHalf A,g x)/4) ^ 2 = _
    rw [qj, qb]; norm_num
  have n : ∀ s : ℤ, (s=1 ∨ s=-1) → 0 ≤ ∑ x ∈ univ.filter (fun x : J 3 => walshChar A x=s), g x:=by
   intro s hs;rw [sF,v]
   have q5 : (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A ∨ (2 : Fin 3) ∈ A:=by
    obtain ⟨i,hi⟩:=hA;fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
   simp only [w,k,g]
   by_cases c0 : (0 : Fin 3) ∈ A <;> by_cases c1 : (1 : Fin 3) ∈ A <;>
    by_cases c2 : (2 : Fin 3) ∈ A
   all_goals
    rcases hs with rfl | rfl <;> simp [c0, c1, c2] at q5 qh ⊢ <;> norm_num
  have qa:=n 1 (Or.inl rfl);have q8:=n (-1) (Or.inr rfl);set sp:=∑ x ∈ posHalf A, g x
  set sn:=∑ x ∈ negHalf A, g x
  have q4 : dist (subsetBarycenter f (posHalf A)) (subsetBarycenter f (negHalf A)) =
   |sp/4 - sn/4| := by
   change 0 ≤ sp at qa;change 0 ≤ sn at q8
   rcases eL qa with hp0 | hpp <;> rcases eL q8 with hn0 | hnp'
   · rw [(q _ qf qa).1 hp0.symm,(q _ qg q8).1 hn0.symm,← hp0,← hn0,dS];norm_num
   · rw [(q _ qf qa).1 hp0.symm,(q _ qg q8).2 hnp',dC,Ql,← hp0];change sn/4=|0/4 -
      sn/4|; rw [zero_div, zB, aK, aP (by linarith)]
   · rw [(q _ qf qa).2 hpp,(q _ qg q8).1 hn0.symm,Ql,← hn0];change sp/4=|sp/4 - 0/4|
     rw [zero_div, bZ, aP (by linarith)]
   · rw [(q _ qf qa).2 hpp,(q _ qg q8).2 hnp'];exact Qi (h:=rfl)
  have qe : ∑ x : J 3, (walshChar A x : ℝ)*g x=sp - sn:=by
   have hd : Disjoint (posHalf A) (negHalf A):=dF.mpr fun _ _ a b => by omega
   have hu : posHalf A ∪ negHalf A=univ:=by
    ext x; simp only [mU, posHalf, negHalf, mF, mV, tA, iff_true]; exact
     Pf A x
   rw [← hu,sU hd,bE2];congr 1
   · exact sC rfl fun x hx => by rw [(mF.mp hx).2,Int.cast_one,oM]
   · rw [← sN];exact sC rfl fun x hx => by
      rw [(mF.mp hx).2, iR, Int.cast_one, nO2]
  unfold walshCoeffSq;rw [q4,qA,qe];ring
 have qp : walshEnergy f=3/2:=by
  unfold walshEnergy;rw [sC rfl fun A hA => m A (mF.mp hA).2,Py g,v]
  have qz : ∑ y : J 3, g y=4:=by rw [v];simp [g,k];norm_num
  rw [qz];simp only [g,k];norm_num
 have qd : laplacianWalshEnergy f=49/8:=by
  unfold laplacianWalshEnergy
  have q9 : ∀ A ∈ univ.filter (fun A : Finset (Fin 3) => A.Nonempty), (A.card : ℝ)^2 *
    walshCoeffSq f A=(A.card : ℝ)^2*‖Pv g A‖ ^ 2:=fun A hA => by
   rw [m A (mF.mp hA).2];simp [Pv,mW]
  rw [sC rfl q9,Pz (by omega) g,v]
  have qc : ∀ x : J 3, ∑ j : Fin 3, g (flipCoord x j)=g (flipCoord x 0)+g (flipCoord x 1)+g
    (flipCoord x 2):=fun x => by
   rw [u3]
  simp only [qc,J2,qA,eM]
  have q0 : ∀ (b0 b1 b2 : Bool), flipCoord (k (b0,b1,b2)) 0=k (!b0,b1,b2) ∧ flipCoord (k (b0,
    b1, b2)) 1=k (b0,!b1,b2) ∧ flipCoord (k (b0,b1,b2)) 2=k (b0,b1,!b2):=fun b0 b1 b2 =>
    by
   refine ⟨?_,?_,?_⟩ <;> (ext i;fin_cases i <;> rfl)
  simp only [q0,g,k];norm_num
 have qn : laplacianEnergy f=21:=by
  have d : ∀ x : J 3, (∀ r : Fin 3, 2 * Qn (fun j : Fin 3 => f (flipCoord x j)) r ≤ Qo (fun j :
    Fin 3 => f (flipCoord x j))) → dist (f x) (barycenter (fun j : Fin 3 => f (flipCoord x j))) ^ 2
    = (f x).1.2 ^ 2:=fun x h => by
   rw [Qr _ h,Ql]
  have z : ∀ x : J 3, Qo (fun j : Fin 3 => f (flipCoord x j)) < 2*Qn (fun j : Fin 3 => f
    (flipCoord x j)) 1 → dist (f x) (barycenter (fun j : Fin 3 => f (flipCoord x j))) ^ 2 =
    (g x - (g (flipCoord x 0) + g (flipCoord x 1) + g (flipCoord x 2))/3) ^ 2 := by
   intro x qm;rw [Qs _ 1 qm,q1,qA];congr 2;rw [fN];congr 1;unfold Qn Qo
   rw [mS,← sB,u3,c,c,c]
  have q0 : ∀ (b0 b1 b2 : Bool), flipCoord (k (b0,b1,b2)) 0=k (!b0,b1,b2) ∧ flipCoord (k (b0,
    b1, b2)) 1=k (b0,!b1,b2) ∧ flipCoord (k (b0,b1,b2)) 2=k (b0,b1,!b2):=fun b0 b1 b2 =>
    by
   refine ⟨?_,?_,?_⟩ <;> (ext i;fin_cases i <;> rfl)
  have qy : dist (f (k (false,false,false))) (barycenter (fun j : Fin 3 => f (flipCoord (k (false,
    false, false)) j))) ^ 2 =
   1/9:=by
   rw [z];· simp only [q0,g,k];norm_num
   · simp only [Qo,Qn,u3,q0];simp only [q6,q2];norm_num [xI]
  have qx : dist (f (k (false,false,true))) (barycenter (fun j : Fin 3 => f (flipCoord (k (false,
    false, true)) j))) ^ 2 =
   25/9:=by
   rw [z];· simp only [q0,g,k];norm_num
   · simp only [Qo,Qn,u3,q0];simp only [q6,q2];norm_num [xI]
  have qw : dist (f (k (false,true,false))) (barycenter (fun j : Fin 3 => f (flipCoord (k (false,
    true, false)) j))) ^ 2 =
   16/9:=by
   rw [z];· simp only [q0,g,k];norm_num
   · simp only [Qo,Qn,u3,q0];simp only [q6,q2];norm_num [xI]
  have qv : dist (f (k (false,true,true)))
   (barycenter (fun j : Fin 3 => f (flipCoord (k (false,true,true)) j)))^2=0:=by
   rw [d];· simp [f,k,Qd]
   · intro r;fin_cases r <;>
      (simp only [Qo,Qn,u3,q0]; simp only [q6,q2]; norm_num [xI])
  have qu : dist (f (k (true,false,false))) (barycenter (fun j : Fin 3 => f (flipCoord (k (true,
    false, false)) j))) ^ 2 =
   16/9:=by
   rw [z];· simp only [q0,g,k];norm_num
   · simp only [Qo,Qn,u3,q0];simp only [q6,q2];norm_num [xI]
  have qt : dist (f (k (true,false,true)))
   (barycenter (fun j : Fin 3 => f (flipCoord (k (true,false,true)) j)))^2=4:=by
   rw [d];· simp [f,k,Qe];norm_num
   · intro r;fin_cases r <;>
      (simp only [Qo,Qn,u3,q0]; simp only [q6,q2]; norm_num [xI])
  have qs : dist (f (k (true,true,false))) (barycenter (fun j : Fin 3 => f (flipCoord (k (true,
    true, false)) j))) ^ 2 =
   25/9:=by
   rw [z];· simp only [q0,g,k];norm_num
   · simp only [Qo,Qn,u3,q0];simp only [q6,q2];norm_num [xI]
  have qr : dist (f (k (true,true,true))) (barycenter (fun j : Fin 3 => f (flipCoord (k (true,
    true, true)) j))) ^ 2 =
   49/9:=by
   rw [z];· simp only [q0,g,k];norm_num
   · simp only [Qo,Qn,u3,q0];simp only [q6,q2];norm_num [xI]
  unfold laplacianEnergy;rw [v,qy,qx,qw,qv,qu,qt,qs,qr];norm_num
 exact ⟨f,qq,qp,qn,qd,by rw [qn,qd];norm_num⟩
private abbrev T0 (m : ℕ) (x : J (2 * m + 2)) : J (2 * m) := fun r => x ⟨2 + r.1, by omega⟩
private def QB (m : ℕ) (u : J (2 * m)) : ℤ :=
  ∑ r : Fin (2*m), if u r then (-1 : ℤ) else 1
private noncomputable def QC (m : ℕ) (hm : 1 ≤ m) (x : J (2 * m + 2)) : StarTree (Fin 3) :=
  if x 0=true ∧ x 1=true then
    if hpos : 0 < QB m (T0 m x) then Qe 0 (iC.mpr hpos)
    else if hneg : QB m (T0 m x) < 0 then Qe 2 (neg_pos.mpr (iK.mpr hneg))
    else Qd
  else Qe 1 (qP.mpr (mP zero_lt_two (nZ.mpr hm)))
private noncomputable def QD (m : ℕ) (x : J (2 * m + 2)) : ℝ :=
  if x 0=true ∧ x 1=true then -|(QB m (T0 m x) : ℝ)| else sqrt (2*(m : ℝ))
private noncomputable def QE (m : ℕ) (hm : 1 ≤ m) (y : J (2 * m + 2 + 1)) :
    StarTree (Fin 3) :=
  QC m hm (fun i => y i.castSucc)
private theorem QF (m : ℕ) (hm : 1 ≤ m) (x : J (2 * m + 2)) :
    let d:=2*m+2;let C : ℝ:=sqrt (2*(m : ℝ));let i0 : Fin d:=0
    let i1 : Fin d:=1
    let z : J d → ℤ:=fun w => QB m (T0 m w);let f₀ := QC m hm
    let g₀ := QD m;let f₁ := QE m hm
    let lg:=((d : ℝ)*g₀ x - ∑ j : Fin d, g₀ (flipCoord x j))^2
    let ld:=(d : ℝ)^2*dist (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x j)))^2
    (∀ b : Bool,
      let y : J (d+1):=fun k => if hk : k.1 < d then x ⟨k.1,hk⟩ else b
      ((d + 1 : ℕ) : ℝ) ^ 2 *
        dist (f₁ y) (barycenter (fun j : Fin (d + 1) => f₁ (flipCoord y j))) ^ 2 = ld) ∧
    (if x i0 = false ∧ x i1 = false then lg = 0 ∧ ld = 0
     else if x i0 = true ∧ x i1 = true then
       (if z x = 0 then lg = (4 * (m : ℝ) - 2 * C) ^ 2 ∧ ld = 0
        else lg = (4 * |(z x : ℝ)| + 2 * C) ^ 2 ∧ ld = (4 * |(z x : ℝ)| + 2 * C) ^ 2)
     else lg = (C + |(z x : ℝ)|) ^ 2 ∧ ld = (C + |(z x : ℝ)|) ^ 2) := by
 intro d C i0 i1 z c q2 f₁ lg ld;have q0 : 0 < C:=qP.mpr (by positivity)
 have hc_eq : ∀ w : J d, c w=if w i0=true ∧ w i1=true then
   (if hp : 0 < z w then Qe 0 (iC.mpr hp) else if hn : z w < 0 then Qe 2 (neg_pos.mpr (iK.mpr hn))
    else Qd) else Qe 1 q0:=fun _ => rfl
 have hq2_eq : ∀ w : J d, q2 w=if w i0=true ∧ w i1=true then -|(z w : ℝ)| else C:=fun _ => rfl
 have ka : C^2=2*(m : ℝ):=sQ (by positivity);let p : J (2*m) → ℤ:=QB m
 let t : J d → J (2*m):=T0 m
 have qj : ∀ u : J (2*m), ∃ k : ℤ, p u=2*k:=fun u => by
  have : ∀ r : Fin (2*m), (if u r then (-1 : ℤ) else 1)=1 - 2*(if u r then 1 else 0):=fun r
    => by
   cases u r <;> rfl
  unfold p QB;simp_rw [this,sB,← mS,sK,cV,fN]
  exact ⟨(m : ℤ) - ∑ r : Fin (2*m),if u r then 1 else 0,by ring⟩
 have q3 : ∀ (u : J (2*m)) (r : Fin (2*m)), p (flipCoord u r)=p u+(if u r then 2 else -2)
   := fun u r => by
  unfold p QB;rw [← aE _ _ (mV r)]
  conv_rhs => rw [← aE univ (fun s => if u s then -1 else 1)
   (mV r)]
  have j0 : ∑ s ∈ univ.erase r, (if flipCoord u r s then (-1 : ℤ) else 1)=∑ s ∈ univ.erase r, (if
    u s then (-1 : ℤ) else 1):=sC rfl fun s hs => by
   simp [flipCoord,Finset.ne_of_mem_erase hs]
  rw [j0];simp only [flipCoord,uS];cases hr : u r <;> simp [hr] <;> omega
 have qh : ∀ u : J (2*m), ∑ r : Fin (2*m), (p (flipCoord u r) : ℝ)=(2*(m : ℝ) - 2)*(p u : ℝ):=by
  intro u
  have h1 : ∀ r : Fin (2*m), (p (flipCoord u r) : ℝ)=(p u : ℝ) - 2*(if u r then (-1 : ℝ) else
    1):=fun r => by
   rw [q3];push_cast;cases u r <;> (simp only [↓reduceIte,bF];ring)
  have hw : (p u : ℝ)=∑ r : Fin (2*m), (if u r then (-1 : ℝ) else 1):=by
   unfold p QB;push_cast;exact sC rfl fun r _ => by cases u r <;> simp
  simp_rw [h1, sB, ← mS, ← hw, sK, cV, fN, nM, Nat.cast_mul, nC];ring
 have qa : ∀ u : J (2*m), |(p u : ℝ)| ≤ 2*(m : ℝ):=fun u => by
  have hw : (p u : ℝ)=∑ r : Fin (2*m), (if u r then (-1 : ℝ) else 1):=by
   unfold p QB;push_cast;exact sC rfl fun r _ => by cases u r <;> simp
  rw [hw];refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ r : Fin (2*m), |(if u r then (-1 : ℝ) else 1)| = 1:=fun r => by
   cases u r <;> norm_num
  simp [this]
 have g : ∀ (H : Fin d → ℝ), ∑ j : Fin d, H j=H i0+H i1+∑ r : Fin (2*m), H
   ⟨2+r.1,by omega⟩:=fun H => by
  have h1 : ∀ (k : ℕ) (F : Fin (k+2) → ℝ), ∑ j : Fin (k+2), F j=F 0+F
    1+∑ r : Fin k, F ⟨2+r.1,by omega⟩:=fun
    k F => by
   rw [Fin.sum_univ_succ,Fin.sum_univ_succ];have e0 : (0 : Fin (k+2))=0:=rfl
   have e1 : ((0 : Fin (k+1)).succ : Fin (k+2))=1:=rfl;have
     er : ∀ r : Fin k,
     (r.succ.succ : Fin (k+2))=⟨2+r.1,by omega⟩:=fun r => xF (by simp;omega)
   simp_rw [e1,er];ring
  exact h1 (2*m) H
 have _ : Nonempty (Fin d):=⟨i0⟩;have _ : Nonempty (Fin (d+1)):=⟨0⟩
 have q5 : (d : ℝ)=2*(m : ℝ)+2:=by
  change ((2*m+2 : ℕ) : ℝ)=2*(m : ℝ)+2;push_cast;ring
 have q8 : (0:ℝ) < d:=by linarith
 have qm : (0:ℝ) < ((d+1 : ℕ) : ℝ):=by positivity
 have qt : ((d+1 : ℕ) : ℝ)=(d : ℝ)+1:=by push_cast;ring
 have qf : (c x=Qd ∨ ∃ (q1 : Fin 3), (c x).1.1=some q1 ∧ Qo (fun j : Fin d => c (flipCoord x j))
   ≤ 2*Qn (fun j : Fin d => c (flipCoord x j)) q1) → ∀ (b : Bool), ((d+1 : ℕ) : ℝ)^2*dist
   (f₁ (fun k => if hk : k.1 < d then x ⟨k.1,hk⟩ else b)) (barycenter (fun j : Fin (d+1) =>
      f₁ (flipCoord (fun k => if hk : k.1 < d then x ⟨k.1,hk⟩ else b) j))) ^ 2 = ld := by
  intro jh b;let y : J (d+1):=fun k => if hk : k.1 < d then x ⟨k.1,hk⟩ else b
  let q : Fin d → StarTree (Fin 3):=fun j => c (flipCoord x j)
  let n : Fin (d+1) → StarTree (Fin 3):=fun j => f₁ (flipCoord y j)
  have jt : f₁ y=c x:=gA c (funext fun i =>
   by change (if hk : i.1 < d then x ⟨i.1,hk⟩ else b)=x i;exact fD i.2)
  have qr : n (Fin.last d)=c x:=gA c (funext fun i => by
   have kq : i.castSucc ≠ Fin.last d:=fun h => by
    have:=gA Fin.val h;change i.1=d at this;omega
   exact (uN kq _ _).trans (fD i.2))
  have qs : ∀ j : Fin d, n j.castSucc=q j:=fun j => gA c (funext fun i => by
   by_cases kr : i=j
   · subst kr;exact (uS i.castSucc _ _).trans ((congrArg Bool.not (fD i.2)).trans
      (show (!x i)=flipCoord x i i from (uS i _ x).symm))
   · have kq : i.castSucc ≠ j.castSucc:=fun h => kr (Fin.castSucc_inj.mp h)
     exact (uN kq _ _).trans ((fD i.2).trans (show x i=flipCoord x j i from (uN kr _ x).symm)))
  have qk : Qo n=Qo q+(c x).1.2:=by unfold Qo;rw [uC,qr];simp_rw [qs]
  have qb : ∀ r : Fin 3, Qn n r=Qn q r+(@ite ℝ ((c x).1.1=some r) (Classical.propDecidable _)
    (c x).1.2 0):=fun r => by
   unfold Qn;rw [uC,qr];congr 1;exact sC rfl fun j _ => by rw [qs]
  suffices hlin_d : ((d+1 : ℕ) : ℝ)*dist (c x) (barycenter n)=(d : ℝ)*dist (c x) (barycenter
    q) by
   dsimp only [ld];rw [jt];have:=gA (· ^ 2) hlin_d;simpa only [mW] using this
  rcases jh with hxo | ⟨q1,qg,js⟩
  · have zh : (c x).1.2=0:=by rw [hxo];rfl
    have zg : (c x).1.1=none:=by rw [hxo];rfl
    have ke : Qo n=Qo q:=by rw [qk,zh,aZ2]
    have kf : ∀ r, Qn n r=Qn q r:=fun r => by rw [qb, iG (by rw [zg];simp), aZ2]
    by_cases ju : ∃ r : Fin 3, Qo q < 2 * Qn q r
    · obtain ⟨r,kw⟩:=ju;have kt : Qo n < 2*Qn n r:=by rw [ke,kf];exact kw
      rw [hxo, Qs q r kw, Qs n r kt, dC Qd, Ql, dC Qd, Ql]
      change ((d + 1 : ℕ) : ℝ) * ((2 * Qn n r - Qo n) / _) = (d : ℝ) * ((2 * Qn q r - Qo q) / _)
      rw [fN, fN, ke, kf, dV _ qm.ne', dV _
       q8.ne']
    · rw [hxo, Qr q fun r => t4 fun h => ju ⟨r, h⟩, Qr n fun r => by
        rw [ke, kf]; exact t4 fun h => ju ⟨r, h⟩,
       dS, mZ, mZ]
  · set a:=(c x).1.2;have qx : 0 < a:=(c x).2.2 (by simp [qg])
    have kt : Qo n < 2*Qn n q1:=by rw [qk,qb,iP qg];linarith
    have k0 : ((d + 1 : ℕ) : ℝ) * dist (c x) (barycenter n) =
     |(d : ℝ) * a - (2 * Qn q q1 - Qo q)| := by
     rw [Qs n q1 kt, Qi qg]; change ((d + 1 : ℕ) : ℝ) * |a - (2 * Qn n q1 - Qo n) / _| = _
     rw [fN, qk, qb, iP qg]
     have jq : ((d + 1 : ℕ) : ℝ) * (a - (2 * (Qn q q1 + a) - (Qo q + a)) /
      ((d + 1 : ℕ) : ℝ)) = (d : ℝ) * a - (2 * Qn q q1 - Qo q) := by
      rw [mul_sub, dV _ qm.ne', qt]; ring
     rw [← jq, aT, aP qm]
    rcases eL js with heq | ku
    · have qn : barycenter q=Qd:=Qr q fun r => by
       by_cases hr : r = q1
       · subst hr; linarith
       · have:=Qq q (nY hr);linarith
      rw [k0, ← heq, bS, bZ, aP (mP q8 qx), qn, Ql]
    · rw [k0, Qs q q1 ku, Qi qg]; change _ = (d : ℝ) * |a - (2 * Qn q q1 - Qo q) / _|
      rw [fN]; have jq : (d : ℝ) * (a - (2 * Qn q q1 - Qo q)/(d : ℝ)) =
       (d : ℝ) * a - (2 * Qn q q1 - Qo q) := by
       rw [mul_sub, dV _ q8.ne']
      rw [← jq, aT, aP q8]
 have qw : (flipCoord x i0) i0 = !x i0 ∧ (flipCoord x i0) i1 = x i1 ∧ z (flipCoord x i0) = z x :=
   ⟨by simp [flipCoord], uN (fun h => by
   have:=gA Fin.val h;change 1=0 at this;omega) _ _,
   by
    dsimp only [z,t,T0];congr 1;ext r
    exact uN (fun h =>
      by have:=gA Fin.val h;change 2+r.1=0 at this;omega) _ _⟩
 have qv : (flipCoord x i1) i0 = x i0 ∧ (flipCoord x i1) i1 = !x i1 ∧ z (flipCoord x i1) = z x :=
   ⟨uN (fun h => by have:=gA Fin.val h;change 0=1 at this;omega) _ _,
   by simp [flipCoord],
   by
    dsimp only [z,t,T0];congr 1;ext r
    exact uN (fun h =>
      by have:=gA Fin.val h;change 2+r.1=1 at this;omega) _ _⟩
 have q4 : ∀ r : Fin (2*m), let jr : Fin d:=⟨2+r.1,by omega⟩
  (flipCoord x jr) i0=x i0 ∧ (flipCoord x jr) i1=x i1 ∧
  z (flipCoord x jr)=p (flipCoord (t x) r):=fun r =>
  ⟨uN (fun h => by have:=gA Fin.val h;change 0=2+r.1 at this;omega)
    _ _, uN (fun h =>
    by have:=gA Fin.val h;change 1=2+r.1 at this;omega) _ _,
   by
    dsimp only [z,t,T0];congr 1;ext s
    by_cases jn : s = r
    · subst jn; simp [flipCoord]
    · have hne' : (⟨2+s.1,by omega⟩ : Fin d) ≠ ⟨2+r.1,by omega⟩:=fun h => jn (xF
       (by have:=gA Fin.val h;change 2+s.1=2+r.1 at this;omega))
      simp [flipCoord, jn, hne']⟩
 let q : Fin d → StarTree (Fin 3):=fun j => c (flipCoord x j)
 have km : ∀ (q9 qo : Fin d), ((q9=i0 ∧ qo=i1) ∨ (q9=i1 ∧ qo=i0)) → x q9=false → x qo =
   true → (∀ b : Bool, let y : J (d+1):=fun k => if hk : k.1 < d then x ⟨k.1,hk⟩ else b
   ((d+1 : ℕ) : ℝ)^2*dist (f₁ y) (barycenter (fun j : Fin (d+1) => f₁ (flipCoord y j)))^2
     = ld) ∧
  (lg=(C+|(z x : ℝ)|)^2 ∧ ld=(C+|(z x : ℝ)|)^2):=by
  intro q9 qo hj h0f h1t
  have za : ¬(x i0=true ∧ x i1=true):=by rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [h0f]
  have qu : c x=Qe 1 q0:=iG za;have ks : q2 x=C:=iG za
  have qd : (flipCoord x q9) i0=true ∧ (flipCoord x q9) i1=true ∧ z (flipCoord x q9)=z x:=by
   rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact ⟨by simp [qw.1,h0f],qw.2.1.trans h1t,qw.2.2⟩
   · exact ⟨qv.1.trans h1t,by simp [qv.2.1,h0f],qv.2.2⟩
  have kj : (@ite ℝ ((q q9).1.1=some 1) (Classical.propDecidable _) (q q9).1.2 0)=0 ∧
   (q q9).1.2=|(z x : ℝ)| ∧ q2 (flipCoord x q9)=-|(z x : ℝ)| := by
   have hg : q2 (flipCoord x q9)=-|(z x : ℝ)|:=by
    simp only [show ∀ w : J d, q2 w=if w i0=true ∧ w i1=true then -|(z w : ℝ)| else C from fun _ =>
      rfl,qd.1, qd.2.1,
      qd.2.2, and_self, ↓reduceIte]
   have z0 : q q9=if hp : 0 < z x then Qe 0 (iC.mpr hp) else if hn : z x < 0 then Qe 2
    (neg_pos.mpr (iK.mpr hn))
    else Qd := by
    dsimp only [q];rw [hc_eq,iP ⟨qd.1,qd.2.1⟩];rcases qd with ⟨_,_,h⟩;rw [h]
   refine ⟨by
    rw [z0];by_cases hp : 0 < z x
    · simp [hp,Qe]
    · by_cases hn : z x < 0
      · simp [hp,hn,Qe]
      · simp [hp,hn,Qd],?_,hg⟩
   rw [z0];by_cases hp : 0 < z x
   · rw [fD hp];exact (aP (iC.mpr hp)).symm
   · rw [gD hp];by_cases hn : z x < 0
     · rw [fD hn]; exact (aM (iK.mpr hn)).symm
     · rw [gD hn];have h0' : (z x : ℝ)=0:=by exact_mod_cast (show z x=0 by linarith)
       rw [h0', abs_zero]; rfl
  have kh : q qo=Qe 1 q0 ∧ q2 (flipCoord x qo)=C:=by
   have je : ¬((flipCoord x qo) i0=true ∧ (flipCoord x qo) i1=true):=by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [simp [qv.1, h0f]; simp [qw.2.1, h0f]]
   exact ⟨iG je,iG je⟩
  have kp : ∀ r : Fin (2*m), q ⟨2+r.1,by omega⟩=Qe 1 q0 ∧ q2 (flipCoord x
    ⟨2+r.1,by omega⟩)=C:=fun r => by
    have jd : ¬((flipCoord x ⟨2+r.1,by omega⟩) i0 = true ∧
     (flipCoord x ⟨2+r.1,by omega⟩) i1 = true) := by
     rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [simp [(q4 r).1, h0f]; simp [(q4 r).2.1, h0f]]
    exact ⟨iG jd, iG jd⟩
  have kb : Qn q 1=(2*(m : ℝ)+1)*C:=by
   unfold Qn;rw [g];simp_rw [(kp _).1]
   rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (rw [kj.1,kh.1];simp [Qe];ring)
  have q7 : Qo q=(2*(m : ℝ)+1)*C+|(z x : ℝ)|:=by
   unfold Qo;rw [g];simp_rw [(kp _).1]
   rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (rw [kj.2.1,kh.1];simp [Qe];ring)
  have kw : Qo q < 2*Qn q 1:=by
   have hm1' : (1:ℝ) ≤ m:=nO.mpr hm
   have hw:=qa (t x);change |(z x : ℝ)| ≤ 2*(m : ℝ) at hw;have zs : (1:ℝ) ≤ C:=by
    have h2 : (1:ℝ) ≤ C^2:=by rw [ka];linarith only [hm1']
    nlinarith only [h2, q0]
   nlinarith only [kb,q7,hw,zs,hm1']
  refine ⟨qf (Or.inr ⟨1,by rw [qu];rfl,kw.le⟩), ?_, ?_⟩
  · dsimp only [lg];rw [g,ks];simp_rw [(kp _).2]
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [kj.2.2,kh.2]; simp [q5]; ring)
  · dsimp only [ld];rw [Qs q 1 kw,qu,Qj,qA]
    rw [kb, q7, fN]; field_simp [q8.ne']; rw [q5]; ring
 cases qn : x i0 <;> cases hb1 : x i1
 · have qu : c x=Qe 1 q0:=by simp [hc_eq,qn]
   have ks : q2 x=C:=by simp [hq2_eq,qn]
   have jp : ∀ j : Fin d, q j=Qe 1 q0 ∧ q2 (flipCoord x j)=C:=by
    intro j
    by_cases zd : j = i0
    · subst zd; simp [q,hc_eq,hq2_eq,qw.1, qw.2.1, qn, hb1]
    · by_cases zc : j = i1
      · subst zc; simp [q,hc_eq,hq2_eq,qv.1, qv.2.1, qn, hb1]
      · have hj2 : 2 ≤ j.1:=by
         by_contra hlt;have : j.1=0 ∨ j.1=1:=by omega
         rcases this with h | h
         · exact zd (xF h)
         · exact zc (xF h)
        let r : Fin (2*m):=⟨j.1 - 2,by omega⟩
        have zm : j=⟨2+r.1,by omega⟩:=xF (by dsimp only [r];omega)
        rw [zm]; simp [q,hc_eq,hq2_eq,(q4 r).1, (q4 r).2.1, qn]
   have kb : Qn q 1=(d : ℝ)*C:=by unfold Qn;simp_rw [(jp _).1];simp [Qe]
   have q7 : Qo q=(d : ℝ)*C:=by unfold Qo;simp_rw [(jp _).1];simp [Qe]
   have js : Qo q < 2*Qn q 1:=by rw [kb,q7];linarith [mP q8 q0]
   refine ⟨qf (Or.inr ⟨1,by rw [qu];rfl,js.le⟩), ?_⟩
   simp only [and_self,↓reduceIte];refine ⟨by dsimp only [lg];simp_rw [(jp _).2];simp [ks],?_⟩
   dsimp only [ld];change (d : ℝ)^2*dist (c x) (barycenter q)^2=0
   rw [Qs q 1 js,qu,Qj]
   rw [qA,kb,q7,fN];field_simp [q8.ne'];ring
 · simp only [bF,fA,↓reduceIte];exact km i0 i1 (Or.inl ⟨rfl,rfl⟩) qn hb1
 · simp only [bT,bF,fA,and_false,↓reduceIte];exact km i1 i0 (Or.inr ⟨rfl,rfl⟩) hb1 qn
 · simp only [bT,and_self,↓reduceIte];have q6 : q i0=Qe 1 q0 ∧ q i1=Qe 1 q0 ∧
    q2 (flipCoord x i0) = C ∧ q2 (flipCoord x i1) = C := by
    simp [q,hc_eq,hq2_eq,qw.1, qv.2.1, qn, hb1]
   obtain ⟨k,zf⟩:=qj (t x);have hzk' : z x=2*k:=zf
   have qp : ∀ (q1 : Fin 3) (s : ℤ), ((q1 = 0 ∧ s = 1) ∨ (q1 = 2 ∧ s = -1)) → 0 < s * z x → (∀ b :
     Bool, let y : J (d+1):=fun k => if hk : k.1 < d then x ⟨k.1,hk⟩ else b
     ((d + 1 : ℕ) : ℝ) ^ 2 * dist (f₁ y) (barycenter (fun j : Fin (d + 1) => f₁ (flipCoord y j))) ^
       2 = ld) ∧
    (if z x = 0 then lg = (4 * (m : ℝ) - 2 * C) ^ 2 ∧ ld = 0
     else lg = (4 * |(z x : ℝ)| + 2 * C) ^ 2 ∧ ld = (4 * |(z x : ℝ)| + 2 * C) ^ 2) := by
    intro q1 s hrs hsp;have kz : z x ≠ 0:=fun h => by rw [h,mZ] at hsp;omega
    have kv : 2 ≤ s * z x:=by
     obtain ⟨k,hk⟩:=qj (t x);change z x=2*k at hk
     rcases hrs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    set a : ℝ:=(s : ℝ)*(z x : ℝ);have qy : (2:ℝ) ≤ a:=by dsimp only [a];exact_mod_cast kv
    have qx : 0 < a:=by linarith only [qy]
    have qe : |(z x : ℝ)| = a:=by
     dsimp only [a]; rcases hrs with ⟨_, rfl⟩ | ⟨_, rfl⟩
     · have kx : (0:ℝ) < z x:=by exact_mod_cast (show 0 < z x by omega)
       push_cast; rw [oM]; exact aP kx
     · have kx : (z x : ℝ) < 0:=by exact_mod_cast (show z x < 0 by omega)
       push_cast; rw [nO2]; exact aM kx
    have kg : q1 ≠ 1:=by rcases hrs with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
    have qu : c x = Qe q1 qx:=by
     rw [hc_eq];rw [iP ⟨qn, hb1⟩]; rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
     · rw [fD (by omega : 0 < z x)]; exact xS (xP rfl (by dsimp only [Qe,a]; push_cast; ring))
     · rw [gD (by omega), fD (by omega : z x < 0)]
       exact xS (xP rfl (by dsimp only [Qe,a]; push_cast; ring))
    have ql : ∀ r : Fin (2*m), 0 ≤ s*p (flipCoord (t x) r):=fun r => by
     rw [q3];have kx : p (t x)=z x:=rfl;rw [kx]
     rcases hrs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (split_ifs <;> omega)
    have qz : ∀ r : Fin (2*m), let v : ℝ:=(s : ℝ)*(p (flipCoord (t x) r) : ℝ)
     (q ⟨2+r.1,by omega⟩).1.2 = v ∧
     (@ite ℝ ((q ⟨2+r.1,by omega⟩).1.1 = some q1) (Classical.propDecidable _) (q
       ⟨2+r.1,by omega⟩).1.2 0) = v ∧
     (q ⟨2+r.1,by omega⟩).1.1 ≠ some 1 ∧
     q2 (flipCoord x ⟨2+r.1,by omega⟩)=-v:=fun r => by
     intro v;let xr:=flipCoord x ⟨2+r.1,by omega⟩
     have qc : xr i0=true ∧ xr i1=true:=⟨(q4 r).1.trans qn,(q4 r).2.1.trans hb1⟩
     have ky : z xr=p (flipCoord (t x) r):=(q4 r).2.2
     have jx : 0 ≤ v:=by dsimp only [v];exact_mod_cast ql r
     have jg : q2 xr = -v:=by
      have zp : |(z xr : ℝ)| = v:=by
       rw [ky]; dsimp only [v]; rcases hrs with ⟨_, rfl⟩ | ⟨_, rfl⟩
       · have jm : (0:ℝ) ≤ p (flipCoord (t x) r):=by
          exact_mod_cast (show 0 ≤ p (flipCoord (t x) r) by have:=ql r;omega)
         push_cast; rw [oM]; exact aG jm
       · have jm : (p (flipCoord (t x) r) : ℝ) ≤ 0:=by
          exact_mod_cast (show p (flipCoord (t x) r) ≤ 0 by have:=ql r;omega)
         push_cast; rw [nO2]; exact aN jm
      simp only [show ∀ w : J d, q2 w=if w i0=true ∧ w i1=true then -|(z w : ℝ)| else C from fun _
        => rfl,qc.1, qc.2,
        and_self, ↓reduceIte, zp]
     by_cases kw : 0 < s * z xr
     · have zk : (q ⟨2+r.1,by omega⟩).1 = (some q1,v):=by
        change (c xr).1=_;rw [hc_eq,iP qc];rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rw [fD (by omega : 0 < z xr)]; dsimp only [Qe, v]; rw [ky]; simp
        · rw [gD (by omega), fD (by omega : z xr < 0)]; dsimp only [Qe, v]; rw [ky]; simp
       rw [zk, iP rfl, jg]; exact ⟨rfl, rfl, by simpa using kg, rfl⟩
     · have zu : z xr = 0:=by
        have:=ql r;rw [← ky] at this;rcases hrs with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega
       have zj : v=0:=by dsimp only [v];rw [← ky,zu];simp
       have zl : q ⟨2+r.1,by omega⟩ = Qd:=by
        change c xr = _; change (if _ then if h1 : 0 < z _ then _ else if h2 : z _
          < 0 then _ else _ else _)=_;rw [iP qc, gD (by omega), gD (by omega)]
       rw [zl, jg, zj]; exact ⟨rfl, iG (by simp [Qd]), by simp [Qd], by ring⟩
    have kd : ∑ r : Fin (2 * m), (s : ℝ) * (p (flipCoord (t x) r) : ℝ) = (2 * (m : ℝ) - 2) * a:=by
     rw [← mS, qh]; dsimp only [a]; ring
    have qq : Qn q q1 = (2 * (m : ℝ) - 2) * a:=by
     unfold Qn; rw [g, q6.1, q6.2.1]
     simp_rw [(qz _).2.1]; rw [kd, iG (by simpa [Qe] using kg.symm)]; ring
    have q7 : Qo q = 2 * C + (2 * (m : ℝ) - 2) * a:=by
     unfold Qo; rw [g, q6.1, q6.2.1]; simp only [Qe,(qz _).1];rw [kd];ring
    have jl : lg = (4 * |(z x : ℝ)| + 2 * C) ^ 2:=by
     dsimp only [lg]; rw [g, q6.2.2.1, q6.2.2.2]
     have ks : q2 x=-a:=by simp only [hq2_eq,qn,hb1,and_self,↓reduceIte,qe]
     rw [sC rfl fun j _ => (qz j).2.2.2, sN, kd]; rw [ks, qe, q5]; ring
    by_cases jk : m = 1
    · have jv : a = 2:=by
       have:=qa (t x);rw [jk,n1] at this
       change |(z x : ℝ)| ≤ 2 * 1 at this; linarith only [this, qe, qy]
      have qb : Qn q 1 = 2 * C:=by
       unfold Qn; rw [g, q6.1, q6.2.1]; have zt : ∑ r : Fin (2 * m), (@ite ℝ ((q
         ⟨2+r.1,by omega⟩).1.1 = some 1) (Classical.propDecidable _) (q
         ⟨2+r.1,by omega⟩).1.2 0) = 0 :=
         sZ fun r _ => iG (qz r).2.2.1
       rw [zt];have jo : (Qe (1 : Fin 3) q0).1=(some 1,C):=rfl
       simp only [jo, ↓reduceIte]; ring
      have qk : Qo q=2*C:=by rw [q7,jk];push_cast;ring
      have ze : (d : ℝ)=4:=by rw [q5,jk];norm_num
      have zb : ld = (4 * |(z x : ℝ)| + 2 * C) ^ 2:=by
       dsimp only [ld]; rw [Qs q 1 (by linarith only [qk,qb,q0]), qu, Qk (by simpa [Qe] using kg)]
       change (d : ℝ) ^ 2 * (a + (2 * Qn q 1 - Qo q) / _) ^ 2 = _; rw [qe, qb, qk, fN, ze, jv]; ring
      refine ⟨fun b => ?_, by rw [iG kz]; exact ⟨jl, zb⟩⟩; intro y
      let n : Fin (d+1) → StarTree (Fin 3):=fun j => f₁ (flipCoord y j)
      have jt : f₁ y=c x:=gA c (funext fun i => by
       change (if hk : i.1 < d then x ⟨i.1,hk⟩ else b) = x i; exact fD i.2)
      have kn : n (Fin.last d)=c x:=gA c (funext fun i => by
       have kq : i.castSucc ≠ Fin.last d:=fun h => by
        have:=congrArg Fin.val h;change i.1=d at this;omega
       exact (uN kq _ _).trans (fD i.2))
      have ko : ∀ j : Fin d, n j.castSucc=q j:=fun j => gA c (funext fun i => by
       by_cases kr : i=j
       · subst kr;exact (uS i.castSucc _ _).trans ((congrArg Bool.not (fD i.2)).trans
          (show (!x i)=flipCoord x i i from (uS i _ x).symm))
       · have kq : i.castSucc ≠ j.castSucc:=fun h => kr (Fin.castSucc_inj.mp h)
         exact (uN kq _ _).trans ((fD i.2).trans (show x i=flipCoord x j i from (uN kr _ x).symm)))
      have jy : Qo n = 2 * C + 2:=by
       unfold Qo; rw [uC, kn]; simp_rw [ko]
       change Qo q + (c x).1.2 = _; rw [qk, qu]; change 2 * C + a = _; rw [jv]
      have jz : Qn n 1 = 2 * C:=by
       unfold Qn; rw [uC, kn]
       have jo : ∑ j : Fin d, (@ite ℝ ((n j.castSucc).1.1 = some 1) (Classical.propDecidable _) (n
         j.castSucc).1.2 0)=Qn q 1:=sC rfl fun j _ => by
        rw [ko]
       rw [jo, qb, qu, iG (by simpa [Qe] using kg), aZ2]
      have zr : (1:ℝ) < C:=by
       have h2 : (1:ℝ) < C^2:=by rw [ka,jk];norm_num
       nlinarith only [h2, q0]
      have zo : ((d+1 : ℕ) : ℝ)=5:=by rw [qt,ze];norm_num
      rw [jt, Qs n 1 (by linarith only [jy,jz,zr]), qu, Qk (by simpa [Qe] using kg)]
      change ((d + 1 : ℕ) : ℝ) ^ 2 * (a + (2 * Qn n 1 - Qo n) / _) ^ 2 = _
      rw [jz, jy, fN, zo, zb, qe, jv]; ring
    · have kk : (2:ℝ) ≤ m := n2.mpr (by omega); have zq : C ≤ 2 * (m : ℝ) - 2:=by
       have h2 : C^2 ≤ (2*(m : ℝ) - 2)^2:=by rw [ka];nlinarith only [kk]
       have h3 : 0 ≤ 2*(m : ℝ) - 2:=by linarith only [kk]
       nlinarith only [h2, h3, q0]
      have jf : Qo q ≤ 2*Qn q q1:=by rw [qq,q7];nlinarith only [zq,qy,kk]
      refine ⟨qf (Or.inr ⟨q1,by rw [qu]; rfl,jf⟩), ?_⟩; rw [iG kz]; refine ⟨jl, ?_⟩
      dsimp only [ld]; rw [qe]; rcases eL jf with heq | ku
      · have hb0' : barycenter q=Qd:=Qr q fun r => by
         by_cases hr : r = q1
         · subst hr; linarith only [heq]
         · have hp:=Qq q (nY hr);linarith only [hp,heq]
        have jj : 2*C=(2*(m : ℝ) - 2)*a:=by linarith only [qq,q7,heq]
        rw [hb0', qu, Ql]; change (d : ℝ) ^ 2 * a ^ 2 = _; rw [jj, q5]; ring
      · rw [Qs q q1 ku,qu,Qj,qA]
        rw [qq, q7, fN]; field_simp [q8.ne']; rw [q5]; ring
   rcases lt_trichotomy (z x) 0 with hzn | hz0 | hzp
   · exact qp 2 (-1) (Or.inr ⟨rfl,rfl⟩) (by omega)
   · have qu : c x=Qd:=by simp [hc_eq,qn,hb1,hz0]
     refine ⟨qf (Or.inl qu), ?_⟩; rw [iP hz0]
     have kc : ((univ.filter (fun r : Fin (2 * m) => t x r = true)).card : ℝ) = (m : ℝ):=by
      have hw : (z x : ℝ) = ∑ r : Fin (2 * m), (1 - if t x r = true then (2:ℝ) else 0):=by
       change ((∑ r : Fin (2*m),if t x r then (-1:ℤ) else 1 : ℤ) : ℝ)=_;push_cast
       exact sC rfl fun r _ => by cases t x r <;> norm_num
      rw [hz0, Int.cast_zero] at hw; simp only [sB, ← sF, sK, cV,
       fN, nM, Nat.cast_mul, nC] at hw; linarith
     have jl : lg = (4 * (m : ℝ) - 2 * C) ^ 2:=by
      dsimp only [lg]; rw [g, q6.2.2.1, q6.2.2.2]
      have ks : q2 x=0:=by simp [hq2_eq,qn,hb1,hz0]
      have zn : ∀ r : Fin (2*m), q2 (flipCoord x ⟨2+r.1,by omega⟩)=-2:=fun r => by
       have : |(p (flipCoord (t x) r) : ℝ)| = 2:=by
        rw [q3, show p (t x) = 0 from hz0, zA]; cases t x r <;> norm_num
       simp [hq2_eq, (q4 r).1, (q4 r).2.1, (q4 r).2.2, qn, hb1, this]
      simp [ks, zn]; ring
     have q7 : Qo q = 2 * C + 4 * (m : ℝ):=by
      unfold Qo; rw [g, q6.1, q6.2.1]
      have jb : ∀ r : Fin (2*m), (q ⟨2+r.1,by omega⟩).1.2=2:=fun r => by
       let xr:=flipCoord x ⟨2+r.1,by omega⟩
       have qc : xr i0=true ∧ xr i1=true:=⟨(q4 r).1.trans qn,(q4 r).2.1.trans hb1⟩
       have kl : z xr = if t x r = true then 2 else -2:=by
        have:=(q4 r).2.2;rw [q3,show p (t x)=0 from hz0,zA] at this;exact this
       cases htr : t x r
       · have kk : z xr < 0:=by simp [htr] at kl;omega
         have hq : q ⟨2+r.1,by omega⟩=Qe 2 (neg_pos.mpr (iK.mpr kk)):=(iP
          qc).trans ((gD (by linarith)).trans (fD kk)); rw [hq]; simp [Qe, kl, htr]
       · have jc : 0 < z xr:=by simp [htr] at kl;omega
         have hq : q ⟨2+r.1,by omega⟩=Qe 0 (iC.mpr jc):=(iP qc).trans (fD
          jc); rw [hq]; simp [Qe, kl, htr]
      simp_rw [jb]; simp [Qe]; ring
     have qq : Qn q 0 = 2 * (m : ℝ):=by
      unfold Qn; rw [g, q6.1, q6.2.1]
      have jb : ∀ r : Fin (2 * m), (@ite ℝ ((q ⟨2+r.1,by omega⟩).1.1 = some 0)
        (Classical.propDecidable _) (q ⟨2+r.1,by omega⟩).1.2 0) = if t x r = true
          then 2 else 0
        := fun r => by
       let xr:=flipCoord x ⟨2+r.1,by omega⟩
       have qc : xr i0=true ∧ xr i1=true:=⟨(q4 r).1.trans qn,(q4 r).2.1.trans hb1⟩
       have kl : z xr = if t x r = true then 2 else -2:=by
        have:=(q4 r).2.2;rw [q3,show p (t x)=0 from hz0,zA] at this;exact this
       cases htr : t x r
       · have kk : z xr < 0:=by simp [htr] at kl;omega
         have hq : q ⟨2+r.1,by omega⟩=Qe 2 (neg_pos.mpr (iK.mpr kk)):=(iP
          qc).trans ((gD (by linarith)).trans (fD kk)); rw [hq]; simp [Qe]
       · have jc : 0 < z xr:=by simp [htr] at kl;omega
         have hq : q ⟨2+r.1,by omega⟩=Qe 0 (iC.mpr jc):=(iP qc).trans (fD
          jc); rw [hq]; simp [Qe, kl, htr]
      simp_rw [jb, ← sF, sK, nM, kc]; simp [Qe]; ring
     have qb : Qn q 1 = 2 * C:=by
      unfold Qn; rw [g, q6.1, q6.2.1]
      have jb : ∀ r : Fin (2*m), (q ⟨2+r.1,by omega⟩).1.1 ≠ some 1:=fun r => by
       let xr:=flipCoord x ⟨2+r.1,by omega⟩
       have qc : xr i0=true ∧ xr i1=true:=⟨(q4 r).1.trans qn,(q4 r).2.1.trans hb1⟩
       by_cases hp : 0 < z xr
       · rw [show q ⟨2+r.1,by omega⟩ = Qe 0 _ from (iP qc).trans (fD hp)]; simp
          [Qe]
       · by_cases hn : z xr < 0
         · rw [show q ⟨2+r.1,by omega⟩ = Qe 2 _ from (iP qc).trans ((gD hp).trans
            (fD hn))]; simp [Qe]
         · rw [show q ⟨2+r.1,by omega⟩ = Qd from (iP qc).trans ((gD hp).trans (gD
            hn))]; simp [Qd]
      simp_rw [jb]; simp [Qe]; ring
     have ja : Qn q 2 = 2 * (m : ℝ):=by
      have zv : Qn q 0 + Qn q 1 + Qn q 2 = Qo q:=by
       unfold Qn Qo; rw [← sA, ← sA]; refine sC rfl fun j _ => ?_
       cases hqj : (q j).1.1 with
       | none => have hz:=(q j).2.1 hqj;simp [hz]
       | some r => fin_cases r <;> simp
      linarith
     refine ⟨jl,?_⟩;have jw : C ≤ 2*(m : ℝ):=
      (qL (by have : (1:ℝ) ≤ m:=nO.mpr hm;nlinarith only [this])).trans_eq
       (sqrt_sq (by positivity))
     have hb0' : barycenter q=Qd:=Qr q fun r => by
      fin_cases r
      · change 2*Qn q 0 ≤ Qo q;linarith only [q7,qq,q0]
      · change 2*Qn q 1 ≤ Qo q;linarith only [q7,qb,jw]
      · change 2*Qn q 2 ≤ Qo q;linarith only [q7,ja,q0]
     dsimp only [ld]; change (d : ℝ) ^ 2 * dist (c x) (barycenter q) ^ 2 = 0
     rw [hb0', qu, dS]; norm_num
   · exact qp 0 1 (Or.inl ⟨rfl,rfl⟩) (by omega)
private theorem T1 (m : ℕ) (hm : 1 ≤ m) {E W : ℝ} (hE0 : 0 < E) (hE : E ≤ 24 * (m : ℝ))
    (hW : W - (1 / 4 : ℝ) * E = (1 / 16 : ℝ) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) *
      (4 * (m : ℝ) - 2 * sqrt (2 * (m : ℝ))) ^ 2) :
    (1 / 4 : ℝ) * E < W ∧ (1 / 384 : ℝ) * sqrt ((2 * m + 3 : ℕ) : ℝ) * E ≤ W := by
 have q0 : (0:ℝ) < m:=Nat.cast_pos.mpr (by omega)
 have kt:=QA hm
 have hsp : 0 < sqrt (m : ℝ):=qP.mpr q0
 have qc : (m : ℝ) ≤ 4*(m : ℝ) - 2*sqrt (2*(m : ℝ)):=by
  have : sqrt (2*(m : ℝ)) ≤ (3/2:ℝ)*(m : ℝ):=
   (qL (by have : (1:ℝ) ≤ m:=nO.mpr hm;nlinarith only [this])).trans_eq
    (sqrt_sq (by positivity))
  linarith only [this]
 have qw : (1/32:ℝ)*(m : ℝ)*sqrt (m : ℝ) ≤ W - (1/4:ℝ)*E:=by
  rw [hW];have h1:=mul_le_mul (mL kt (by norm_num : (0:ℝ) ≤ 1/16))
   (pW q0.le qc 2) (qO _) (by positivity)
  refine (t5 ?_).trans h1;field_simp [hsp.ne'];rw [sQ q0.le];ring
 have hpos : 0 < (1/32:ℝ)*(m : ℝ)*sqrt (m : ℝ):=by positivity
 refine ⟨by linarith only [qw,hpos],?_⟩
 by_cases jm : m=1
 · have jd : (1/384:ℝ)*sqrt ((2*m+3 : ℕ) : ℝ) ≤ 1/4:=by
    rw [jm];norm_num
    have : sqrt 5 ≤ 96:=(qL (by norm_num)).trans_eq (sqrt_sq (by norm_num))
    linarith only [this]
   linarith only [mR jd hE0.le,qw,hpos]
 · have hm2 : (2:ℝ) ≤ m:=n2.mpr (by omega)
   have kd : 2*(m : ℝ) ≤ 4*(m : ℝ) - 2*sqrt (2*(m : ℝ)):=by
    have : sqrt (2*(m : ℝ)) ≤ m:=(qL (by nlinarith only [hm2])).trans_eq (sqrt_sq q0.le)
    linarith only [this]
   have ja : (1/8:ℝ)*(m : ℝ)*sqrt (m : ℝ) ≤ W:=by
    have h1:=mul_le_mul (mL kt (by norm_num : (0:ℝ) ≤ 1/16))
     (pW (by positivity) kd 2) (qO _) (by positivity)
    have jb : (1/8:ℝ)*(m : ℝ)*sqrt (m : ℝ)=(1/16:ℝ)*(1/(2*sqrt (m : ℝ)))*(2*(m : ℝ))^2:=by
     field_simp [hsp.ne'];rw [sQ q0.le];ring
    linarith only [hW,hE0,h1,jb]
   have jc : sqrt ((2*m+3 : ℕ) : ℝ) ≤ 2*sqrt (m : ℝ):=
    (qL (by rw [mW,sQ q0.le];push_cast;linarith only [hm2])).trans_eq (sqrt_sq (by positivity))
   have jl:=mul_le_mul (mL jc (by norm_num : (0:ℝ) ≤ 1/384)) hE hE0.le (by positivity)
   linarith only [ja,jl]

private theorem QG (m : ℕ) (hm : 1 ≤ m) :
    ∃ f₀ : J (2 * m + 2) → StarTree (Fin 3), 0 < laplacianEnergy f₀ ∧
      (1/4 : ℝ) * laplacianEnergy f₀ < laplacianWalshEnergy f₀ ∧
      (1/384 : ℝ) * sqrt ((2 * m + 3 : ℕ) : ℝ) * laplacianEnergy f₀ ≤ laplacianWalshEnergy f₀ ∧
      laplacianEnergy (fun x : J (2 * m + 3) =>
        f₀ (fun i : Fin (2 * m + 2) => x ⟨i.1, by omega⟩)) = laplacianEnergy f₀ := by
 set d:=2*m+2;have q0 : (0:ℝ) < m:=nZ.mpr (by omega)
 set C : ℝ:=sqrt (2*(m : ℝ));have qj : 0 < C:=qP.mpr (by positivity)
 have q9 : C^2=2*(m : ℝ):=sQ (by positivity);let i0 : Fin d:=0
 let i1 : Fin d:=1;let g : J (2*m) → ℤ:=QB m
 let qr : J d → J (2*m):=T0 m
 let z : J d → ℤ:=fun x => g (qr x);let f₀ : J d → StarTree (Fin 3):=QC m hm
 let w : J d → ℝ:=QD m;let qy : J (d+1) → StarTree (Fin 3):=QE m hm
 have _ : Nonempty (Fin d):=⟨i0⟩;have _ : Nonempty (Fin (d+1)):=⟨0⟩
 have hf0_eq : ∀ u : J d, f₀ u=if u i0=true ∧ u i1=true then
   (if hp : 0 < z u then Qe 0 (iC.mpr hp) else if hn : z u < 0 then Qe 2 (neg_pos.mpr (iK.mpr hn))
    else Qd) else Qe 1 qj:=fun _ => rfl
 have hw_eq : ∀ u : J d, w u=if u i0=true ∧ u i1=true then -|(z u : ℝ)| else C:=fun _ => rfl
 have q2:=QF m hm
 have q3 : ∑ u : J (2*m), (g u : ℝ)^2=(2*(m : ℝ))*(2:ℝ)^(2*m):=by
  have ks : ∀ u : J (2*m), (g u : ℝ)^2=∑ r : Fin (2*m), ∑ s : Fin (2*m), (walshChar {r}
    u : ℝ)*(walshChar {s} u : ℝ):=fun u => by
   have hw : (g u : ℝ)=∑ r : Fin (2*m), (walshChar {r} u : ℝ):=by
    dsimp only [g, QB]; push_cast; exact sC rfl fun r _ => by simp [walshChar]
   rw [hw,sq,sum_mul];exact sC rfl fun r _ => mS _ _ _
  simp_rw [ks];rw [sV]
  have h1 : ∀ r : Fin (2*m), (∑ u : J (2*m), ∑ s : Fin (2*m), (walshChar {r} u : ℝ) *
    (walshChar {s} u : ℝ))=(2:ℝ)^(2*m):=fun r => by
   rw [sV];simp_rw [Pt,Finset.singleton_inj];simp
  simp_rw [h1,sK,cV,fN,nM,Nat.cast_mul,nC]
 have qf : ∑ u : J (2*m), |(g u : ℝ)| ≤ (2:ℝ)^(2*m)*C:=by
  have jn:=sX (univ : Finset (J (2*m))) (fun _ => (1:ℝ)) (fun u => |(g
   u : ℝ)|);simp only [oM, one_pow, qA, sK, cV, Pe, nM,
   nW, nC, q3] at jn
  have hcs' : (∑ u : J (2*m), |(g u : ℝ)|)^2 ≤ ((2:ℝ)^(2*m)*C)^2:=by
   have je : (2:ℝ) ^ (2 * m) * (2 * (m : ℝ) * (2:ℝ) ^ (2 * m)) = ((2:ℝ) ^ (2 * m) * C) ^ 2 :=
     by
    rw [mW, q9]; ring
   linarith
  exact le_of_sq_le_sq hcs' (by positivity)
 let v : J d ≃ (Bool × Bool) × J (2 * m) :=
  { toFun:=fun x => ((x i0,x i1), qr x)
    invFun:=fun ⟨⟨b0,b1⟩, u⟩ k => if h0 : k.1=0 then b0 else if h1 : k.1=1 then b1 else u
      ⟨k.1 - 2, by omega⟩
    left_inv:=fun x => by
     ext k; dsimp only []; split_ifs with h0 h1
     · exact gA x (xF h0.symm)
     · exact gA x (xF h1.symm)
     · exact gA x (xF (by simp; omega))
    right_inv:=fun ⟨⟨b0,b1⟩, u⟩ => xP (xP rfl rfl) (funext fun r => by
      dsimp only [qr,T0];rw [gD (by omega),gD (by omega)];exact gA u (xF (by simp))) }
 have t : ∀ h : J d → ℝ, ∑ x : J d, h x=(∑ u : J (2*m), h (v.symm ((false,false), u)))
   + (∑ u : J (2*m), h (v.symm ((false,true), u)))+(∑ u : J (2*m), h (v.symm ((true,
   false), u)))+(∑ u : J (2*m), h (v.symm ((true,true), u))):=fun h => by
  rw [← eC v.symm h,fP,fP];simp only [fB,sA];ring
 have q1 : ∀ S : Finset (J d), S.card=2^(d - 1) → 0 ≤ ∑ x ∈ S, w x:=by
  intro S hSc;let sub : Finset (J d):=univ.filter (fun x => x i0=true ∧ x i1=true)
  have qa : sub.card=2^(2*m):=by
   have h1 : (sub.card : ℝ)=(2:ℝ)^(2*m):=by
    rw [cF, Nat.cast_sum, t]
    have ky : ∀ u, ¬((v.symm ((false,false), u)) i0 = true ∧ (v.symm ((false,false), u)) i1 =
      true):=fun _ => by
     simp [v, i0]
    have kx : ∀ u, ¬((v.symm ((false,true), u)) i0 = true ∧ (v.symm ((false,true), u)) i1 = true)
      := fun _ => by
     simp [v, i0]
    have kw : ∀ u, ¬((v.symm ((true,false), u)) i0 = true ∧ (v.symm ((true,false), u)) i1 = true)
      := fun u => by
     rintro ⟨_,h2⟩;have : (v (v.symm ((true,false), u))).1.2=false:=by rw [eA]
     exact Bool.false_ne_true (this.symm.trans h2)
    have kv : ∀ u, (v.symm ((true, true), u)) i0 = true ∧ (v.symm ((true, true), u)) i1 = true :=
      fun u =>
    ⟨gA (fun p => p.1.1) (v.apply_symm_apply ((true,true), u)), gA (fun p => p.1.2)
      (v.apply_symm_apply ((true,true), u))⟩
    simp [ky, kx, kw, kv]
   exact_mod_cast h1
  have qq : Disjoint (S \ sub) (S ∩ sub):=dL.mpr fun _ a b => (mD.mp a).2
    (mem_inter.mp b).2;have j0 : (S \ sub) ∪ (S ∩ sub)=S:=sdiff_union_inter S sub
  rw [← j0,sU qq];have jh : ∑ x ∈ S \ sub, w x=((S \ sub).card : ℝ)*C:=by
   have : ∀ x ∈ S \ sub, w x=C:=fun x hx => by rw [hw_eq];exact iG (by simpa [sub] using (mD.mp
     hx).2)
   rw [sC rfl this,sK,nM]
  have qb : (2:ℝ)^(2*m) ≤ ((S \ sub).card : ℝ):=by
   have h1 : (S ∩ sub).card ≤ 2^(2*m):=qa ▸ card_le_card Finset.inter_subset_right
   have h2:=cU qq
   have h3 : 2^(d - 1)=2*2^(2*m):=by rw [show d - 1=2*m+1 by omega,pT]
   rw [j0,hSc,h3] at h2;have h4 : 2^(2*m) ≤ (S \ sub).card:=by omega
   exact_mod_cast h4
  have hin : -(2:ℝ)^(2*m)*C ≤ ∑ x ∈ S ∩ sub, w x:=by
   have h1 : ∑ x ∈ S ∩ sub, |(z x : ℝ)| ≤ ∑ x ∈ sub, |(z x : ℝ)| :=
    G3 Finset.inter_subset_right fun _ _ _ => aO _
   have h2 : ∑ x ∈ sub, |(z x : ℝ)| = ∑ u : J (2*m), |(g u : ℝ)|:=by
    rw [sF,t];have q4 : ∀ u, z (v.symm ((true,true), u))=g u:=fun u => by
     change g (v (v.symm ((true,true), u))).2 = g u; rw [eA]
    have js : ∀ u, ¬((v.symm ((false,false), u)) i0 = true ∧ (v.symm ((false,false), u)) i1 =
      true):=fun _ => by
     simp [v, i0]
    have jr : ∀ u, ¬((v.symm ((false,true), u)) i0 = true ∧ (v.symm ((false,true), u)) i1 = true)
      := fun _ => by
     simp [v, i0]
    have jq : ∀ u, ¬((v.symm ((true,false), u)) i0 = true ∧ (v.symm ((true,false), u)) i1 = true)
      := fun u => by
     rintro ⟨_,h2⟩;have : (v (v.symm ((true,false), u))).1.2=false:=by rw [eA]
     exact Bool.false_ne_true (this.symm.trans h2)
    have qz : ∀ u, (v.symm ((true, true), u)) i0 = true ∧ (v.symm ((true, true), u)) i1 = true :=
      fun u =>
     ⟨congrArg (fun p => p.1.1) (v.apply_symm_apply ((true,true), u)),
      congrArg (fun p => p.1.2) (v.apply_symm_apply ((true,true), u))⟩
    simp [js, jr, jq, qz, q4]
   have h3 : ∑ x ∈ S ∩ sub, w x=-∑ x ∈ S ∩ sub, |(z x : ℝ)|:=by
    rw [← sN]; refine sC rfl fun x hx => ?_
    have qt:=(mF.mp (mem_inter.mp hx).2).2;rw [hw_eq,iP qt]
   linarith [qf]
  have hmC:=mR qb qj.le;linarith
 have qv : ∀ x : J d, 2*(@ite ℝ ((f₀ x).1.1=some 1) (Classical.propDecidable _) (f₀ x).1.2 0)
   - (f₀ x).1.2=w x:=fun x => by
  dsimp only [hf0_eq,w]
  by_cases qz : x i0=true ∧ x i1=true
  · have qd : f₀ x=if hz1 : 0 < z x then Qe 0 (iC.mpr hz1) else if hz2 : z x < 0 then Qe
     2 (neg_pos.mpr (iK.mpr hz2)) else Qd:=iP qz
    change _ = w x; rw [show w x = -|(z x : ℝ)| from iP qz]; have q7 : ∀ q : StarTree (Fin 3),
     f₀ x = q → 2 * (@ite ℝ (q.1.1 = some 1) (Classical.propDecidable _) q.1.2 0) - q.1.2 = -|(z x :
     ℝ)| → 2 * (@ite ℝ ((f₀ x).1.1 = some 1) (Classical.propDecidable _) (f₀ x).1.2 0) - (f₀ x).1.2
     = -|(z x : ℝ)| := fun q hq h => hq ▸ h
    by_cases hp : 0 < z x
    · refine q7 _ (qd.trans (fD hp)) ?_; simp [Qe, aP (iC.mpr hp)]
    · by_cases hn : z x < 0
      · refine q7 _ (qd.trans ((gD hp).trans (fD hn))) ?_; simp [Qe, aM (iK.mpr hn)]
      · refine q7 _ (qd.trans ((gD hp).trans (gD hn))) ?_;have qs : z x=0:=by omega
        simp [Qd, qs]
  · have qd : f₀ x=Qe 1 qj:=iG qz;have jg : (f₀ x).1.1=some 1:=gA (fun q => q.1.1) qd
    have jf : (f₀ x).1.2=C:=gA (fun q => q.1.2) qd
    change _ = w x; rw [show w x = C from iG qz, jg, jf, iP rfl]; ring
 have qn : laplacianWalshEnergy f₀ = (1/4:ℝ)*((2:ℝ)^d)⁻¹ *
   ∑ x : J d, ((d : ℝ)*w x - ∑ j : Fin d, w (flipCoord x j))^2:=by
  have kb : ∀ A : Finset (Fin d), A.Nonempty → walshCoeffSq f₀ A=‖Pv w A‖ ^ 2:=by
   intro A hA;have hc:=Pk hA;have qo : (0:ℝ) < (2:ℝ)^(d - 1):=by positivity
   have qp : ∀ S : Finset (J d), S.card=2^(d - 1) → (∑ x ∈ S, w x=0 → subsetBarycenter f₀ S
     = Qd) ∧ (∀ hp : 0 < ∑ x ∈ S, w x, subsetBarycenter f₀ S = Qe 1 (a:=(∑ x ∈ S,w x)/(2:ℝ) ^
     (d - 1))
      (vP hp qo)) := by
    intro S hSc
    have _ : Nonempty {y : J d // y ∈ S}:=(cP.mp (by rw [hSc];positivity)).to_subtype
    have kq : 2 * Qn (fun y : {u : J d // u ∈ S} => f₀ y.1) 1 -
     Qo (fun y : {u : J d // u ∈ S} => f₀ y.1) = ∑ x ∈ S, w x := by
     unfold Qn Qo
     rw [uA, sT S (fun x => (f₀ x).1.2), sT S (fun x => @ite ℝ ((f₀
       x).1.1 = some 1) (Classical.propDecidable _) (f₀ x).1.2 0), mS, ← sB]
     exact sC rfl fun x _ => qv x
    refine ⟨fun h0 => Qr _ fun r => ?_, fun hp => ?_⟩
    · by_cases hr : r = 1
      · subst hr; linarith
      · have:=Qq (fun y : {u : J d // u ∈ S} => f₀ y.1) (nY hr);linarith
    · refine (Qs _ 1 (by linarith)).trans (xS (xP rfl ?_))
      change (2 * Qn (fun y : {u : J d // u ∈ S} => f₀ y.1) 1 - Qo (fun y : {u : J d // u ∈ S}
        => f₀ y.1))/(Fintype.card {u : J d // u ∈ S} : ℝ) = (∑ x ∈ S,w x)/(2 : ℝ) ^ (d - 1)
      rw [kq, fY, hSc, nW, nC]
   set sp:=∑ x ∈ posHalf A, w x;set sn:=∑ x ∈ negHalf A, w x
   have ke : dist (subsetBarycenter f₀ (posHalf A)) (subsetBarycenter f₀ (negHalf A)) =
    |(sp - sn)/(2:ℝ) ^ (d - 1)| := by
    have km : 0 ≤ sp:=q1 _ hc.1;have kn : 0 ≤ sn:=q1 _ hc.2
    rcases eL km with hp0 | hpp <;>
     rcases eL kn with hn0 | hnp
    · rw [(qp _ hc.1).1 hp0.symm, (qp _ hc.2).1 hn0.symm, ← hp0, ← hn0, dS]; simp
    · rw [(qp _ hc.1).1 hp0.symm, (qp _ hc.2).2 hnp, dC, Ql, ← hp0]
      change sn/(2 : ℝ) ^ (d - 1) = _; rw [zB, neg_div, aK, aP (vP hnp qo)]
    · rw [(qp _ hc.1).2 hpp, (qp _ hc.2).1 hn0.symm, Ql, ← hn0]; change sp/(2 : ℝ) ^ (d - 1) = _
      rw [bZ, aP (vP hpp qo)]
    · rw [(qp _ hc.1).2 hpp, (qp _ hc.2).2 hnp, Qj]
      change |sp/(2 : ℝ) ^ (d - 1) - sn/(2 : ℝ) ^ (d - 1)| = _; rw [sub_div]
   have kf : ∑ x : J d, (walshChar A x : ℝ)*w x=sp - sn:=by
    have hd : Disjoint (posHalf A) (negHalf A):=dF.mpr fun _ _ a b => by omega
    have hu : posHalf A ∪ negHalf A = univ:=by
     ext x; simp only [mU, posHalf, negHalf, mF, mV, tA, iff_true]; exact
      Pf A x
    rw [← hu, sU hd, bE2]; congr 1
    · exact sC rfl fun x hx => by rw [(mF.mp hx).2, Int.cast_one, oM]
    · rw [← sN]; exact sC rfl fun x hx => by
       rw [(mF.mp hx).2, iR, Int.cast_one, nO2]
   have jp : (2:ℝ)^d=2*(2:ℝ)^(d - 1):=by
    conv_lhs => rw [← nS (by omega : 1 ≤ d), pT]
   unfold walshCoeffSq Pv;simp only [eM,J2,mW,qA]
   rw [ke,qA,kf,jp];field_simp [qo.ne'];ring
  unfold laplacianWalshEnergy
  have hc : ∀ A ∈ univ.filter (fun A : Finset (Fin d) => A.Nonempty), (A.card : ℝ)^2 *
    walshCoeffSq f₀ A=(A.card : ℝ)^2*‖Pv w A‖ ^ 2:=fun A hA => by
   rw [kb A (mF.mp hA).2]
  rw [sC rfl hc,Pz (by omega) w];have kg : (d : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  simp only [J2,qA,eM,mA];congr 2;rw [mS];refine sC rfl fun x _ => ?_;field_simp [kg]
 have ql : ∀ u : J (2*m), |(g u : ℝ)| ≤ 2*(m : ℝ):=fun u => by
  have hw : (g u : ℝ)=∑ r : Fin (2*m), (if u r then (-1 : ℝ) else 1):=by
   unfold g QB;push_cast;exact sC rfl fun r _ => by cases u r <;> simp
  rw [hw];refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ r : Fin (2*m), |(if u r then (-1 : ℝ) else 1)| = 1:=fun r => by
   cases u r <;> norm_num
  simp_rw [this];simp
 let Z0 : Finset (J (2*m)):=univ.filter (fun u => g u=0)
 have qh : Z0.card=(2*m).choose m:=by
  have jb : Z0=univ.filter (fun u : J (2*m) =>
   (univ.filter (fun r : Fin (2*m) => u r=true)).card=m):=by
   ext u;simp only [Z0,mF,mV,tA];have hw : g u=(2*(m : ℤ)) -
    2 * ((univ.filter (fun r : Fin (2 * m) => u r = true)).card : ℤ) := by
    have : ∀ r : Fin (2 * m), (if u r then (-1 : ℤ) else 1) = 1 - (if u r = true then 2 else 0) :=
      fun r => by
     cases u r <;> rfl
    unfold g QB;simp_rw [this,sB,← sF,sK,cV,fN];ring
   rw [hw];omega
  rw [jb]
  have ku : (univ.filter (fun u : J (2*m) => (univ.filter (fun r : Fin (2*m) => u r =
    true)).card = m)).card =
   (powersetCard m (univ : Finset (Fin (2*m)))).card:=by
   refine card_bij (fun u _ => univ.filter (fun r => u r=true)) (fun u hu => mem_powersetCard.mpr
     ⟨subset_univ _, (mF.mp hu).2⟩) (fun kl _ kk _ h => by
     ext r;have hr:=Finset.ext_iff.mp h r;simp only [mF,mV,tA] at hr
     cases h1 : kl r <;> cases h2 : kk r <;> simp [h1, h2] at hr ⊢)
    (fun S hS => ⟨fun r => if r ∈ S then true else false, mF.mpr ⟨mV _, by
      have : univ.filter
       (fun r : Fin (2 * m) => (if r ∈ S then true else false) = true) = S := by
       ext r; simp
      rw [this]; exact (mem_powersetCard.mp hS).2⟩, by ext r; simp⟩)
  rw [ku,card_powersetCard,cV,fN]
 have qk : (2:ℝ)^d=4*(4:ℝ)^m:=by dsimp only [d];rw [pow_add,pow_mul];norm_num;ring
 have qx : (2:ℝ)^(2*m)=(4:ℝ)^m:=by rw [pow_mul];norm_num
 have q8 : laplacianWalshEnergy f₀ - (1/4:ℝ)*laplacianEnergy f₀ =
  (1/16:ℝ)*(((2*m).choose m : ℝ)/(4:ℝ)^m)*(4*(m : ℝ) - 2*C)^2:=by
  rw [qn];unfold laplacianEnergy
  have qe : (∑ x : J d, (((d : ℝ)*w x - ∑ j : Fin d, w (flipCoord x j))^2 - (d : ℝ)^2 *
    dist (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x j))) ^ 2)) =
   ((Z0.card : ℝ))*(4*(m : ℝ) - 2*C)^2:=by
   have ka : ∀ x : J d, ((d : ℝ)*w x - ∑ j : Fin d, w (flipCoord x j))^2 - (d : ℝ)^2*dist
     (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x j))) ^ 2 =
    if x i0 = true ∧ x i1 = true ∧ z x = 0 then (4 * (m : ℝ) - 2 * C) ^ 2 else 0 := by
    intro x;have hp:=(q2 x).2;change (if x i0=false ∧ x i1=false then _ else if x i0=true ∧ x
      i1=true then _ else _) at hp
    cases hb0 : x i0 <;> cases hb1 : x i1
    · rw [iP ⟨hb0,hb1⟩] at hp;rw [iG (by simp)];linarith only [hp.1,hp.2]
    · rw [iG (by simp [hb1]),iG (by simp [hb0])] at hp;rw [iG (by simp)]
      linarith only [hp.1,hp.2]
    · rw [iG (by simp [hb0]),iG (by simp [hb1])] at hp;rw [iG (by simp)]
      linarith only [hp.1,hp.2]
    · rw [iG (by simp [hb0]),iP ⟨hb0,hb1⟩] at hp;by_cases qs : z x=0
      · rw [iP qs] at hp;rw [iP ⟨rfl,rfl,qs⟩];linarith only [hp.1,hp.2]
      · rw [iG qs] at hp;rw [iG (by simp [qs])];linarith only [hp.1,hp.2]
   have v0 : ∀ b0 b1 u, v.symm ((b0,b1), u) i0=b0:=fun _ _ _ => rfl
   have v1 : ∀ b0 b1 u, v.symm ((b0,b1), u) i1=b1:=fun _ _ _ => rfl
   have q4 : ∀ u, z (v.symm ((true,true), u))=g u:=fun u => by
    change g (v (v.symm ((true,true), u))).2 = g u; rw [eA]
   simp_rw [ka];rw [t];simp [v0,v1,q4,← sF,Z0]
  have kr : (1/4:ℝ)*((2:ℝ)^d)⁻¹ * (∑ x : J d, ((d : ℝ)*w x - ∑ j : Fin d, w
    (flipCoord x j)) ^ 2) - (1/4 : ℝ) * (((2 : ℝ) ^ d)⁻¹ * (d : ℝ) ^ 2 * ∑ x : J d, dist (f₀ x)
    (barycenter (fun j : Fin d => f₀ (flipCoord x j))) ^ 2) = (1 / 4 : ℝ) * ((2 : ℝ) ^ d)⁻¹ * ∑ x :
    J d, (((d : ℝ) * w x - ∑ j : Fin d, w (flipCoord x j)) ^ 2 -
     (d : ℝ) ^ 2 * dist (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x j))) ^ 2) := by
   rw [sB,← mS];ring
  rw [kr,qe,qh,qk];have kz : ((4:ℝ)^m) ≠ 0:=by positivity
  field_simp [kz];ring
 have n : 0 < laplacianEnergy f₀ ∧ laplacianEnergy f₀ ≤ 24*(m : ℝ):=by
  constructor
  · have jj : 0 ≤ laplacianEnergy f₀ := by unfold laplacianEnergy;positivity
    refine t3 jj fun h0 => ?_
    obtain ⟨c,hc⟩:=(cat0_harmonic_iff_const (by omega) _ (starTree_isRTree _).1 f₀).1.mp h0.symm
    have h1:=hc (v.symm ((false,false), fun _ => false))
    have h2:=hc (v.symm ((true,true), fun _ => false))
    have jk : f₀ (v.symm ((false,false), fun _ => false)) ≠
     f₀ (v.symm ((true,true), fun _ => false)) := by
     have k0 : 0 < z (v.symm ((true,true), fun _ => false)):=by
      change 0 < g (v (v.symm ((true,true), fun _ => false))).2; rw [eA]; simp [g,QB]; omega
     have ht : f₀ (v.symm ((true,true), fun _ => false))=Qe 0 (iC.mpr k0):=by
      rw [hf0_eq,iP ⟨rfl,rfl⟩,fD k0]
     have hf : f₀ (v.symm ((false,false), fun _ => false))=Qe 1 qj:=by
      rw [hf0_eq,iG (by simp [v,i0])]
     intro h;have:=gA (fun p : StarTree (Fin 3) => p.1.1) (hf.symm.trans (h.trans ht))
     simp [Qe] at this
    exact jk (h1.trans h2.symm)
  · unfold laplacianEnergy
    have qu : ∀ x : J d, (d : ℝ) ^ 2 * dist (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x
      j))) ^ 2 ≤ if x i0 = false ∧ x i1 = false then 0 else if x i0 = true ∧ x i1 = true then 32 *
      (z x : ℝ)^2+8*C^2 else 2*C^2+2*(z x : ℝ)^2:=fun x => by
     have hp:=(q2 x).2;change (if x i0=false ∧ x i1=false then _ else if x i0=true ∧ x i1=true then
       _ else _) at hp;cases hb0 : x i0 <;> cases hb1 : x i1
     · rw [iP ⟨hb0,hb1⟩] at hp;rw [iP ⟨rfl,rfl⟩];exact hp.2.le
     · rw [iG (by simp [hb1]),iG (by simp [hb0])] at hp
       rw [iG (by simp),iG (by simp),hp.2]
       nlinarith only [qO (C - |(z x : ℝ)|),qA (z x : ℝ)]
     · rw [iG (by simp [hb0]),iG (by simp [hb1])] at hp
       rw [iG (by simp),iG (by simp),hp.2]
       nlinarith only [qO (C - |(z x : ℝ)|),qA (z x : ℝ)]
     · rw [iG (by simp [hb0]),iP ⟨hb0,hb1⟩] at hp;rw [iG (by simp),iP ⟨rfl,rfl⟩]
       by_cases qs : z x=0
       · rw [iP qs] at hp;rw [hp.2];positivity
       · rw [iG qs] at hp;rw [hp.2];nlinarith only [qO (4*|(z x : ℝ)| - 2*C),qA (z x : ℝ)]
    have q4 : ∀ b0 b1 u, z (v.symm ((b0,b1), u))=g u:=fun b0 b1 u => by
     change g (v (v.symm ((b0,b1), u))).2 = g u; rw [eA]
    have qm : (d : ℝ)^2*∑ x : J d, dist (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x
      j)))^2 ≤ 96*(m : ℝ)*(4:ℝ)^m := by
     have v0 : ∀ b0 b1 u, v.symm ((b0,b1), u) i0=b0:=fun _ _ _ => rfl
     have v1 : ∀ b0 b1 u, v.symm ((b0,b1), u) i1=b1:=fun _ _ _ => rfl
     rw [mS];refine (sL fun x _ => qu x).trans (t5 ?_);rw [t]
     simp [v0,v1,q4,sA,← mS,q3,qx,q9];ring
    have hm':=mL qm (by positivity : 0 ≤ ((2:ℝ)^d)⁻¹)
    have kz : ((4:ℝ)^m) ≠ 0:=by positivity
    refine (t5 (by ring)).trans (hm'.trans (t5 ?_)); rw [qk]; field_simp [kz]; ring
 have qg : laplacianEnergy qy=laplacianEnergy f₀ := by
  unfold laplacianEnergy;let q6 : J (d + 1) ≃ J d × Bool :=
   { toFun:=fun y => (fun i => y ⟨i.1,by omega⟩, y (Fin.last d))
     invFun:=fun ⟨x,b⟩ k => if hk : k.1 < d then x ⟨k.1,hk⟩ else b
     left_inv:=fun y => funext fun k => by
      dsimp only []; split_ifs with hk
      · rfl
      · exact gA y (xF (by change d = k.1; omega))
     right_inv:=fun ⟨x,b⟩ => xP (by ext i;exact fD i.2) (gD (lt_irrefl d)) }
  rw [mA ((2:ℝ)^(d+1))⁻¹,mS,← eC q6.symm,fP];simp only [fB]
  have kp : ∀ x : J d, ∀ b : Bool, ((d+1 : ℕ) : ℝ)^2*dist (qy (q6.symm (x,b))) (barycenter
   (fun j : Fin (d+1) => qy (flipCoord (q6.symm (x,b)) j)))^2=(d : ℝ)^2*dist (f₀ x)
   (barycenter (fun j : Fin d => f₀ (flipCoord x j)))^2:=fun x b => (q2 x).1 b;simp_rw [kp]
  have kh : ((2:ℝ)^d) ≠ 0:=by positivity
  have : ∀ x : J d, (d : ℝ)^2*dist (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x j)))
    ^ 2 + (d : ℝ) ^ 2 * dist (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x j))) ^ 2 = 2 * ((d
    : ℝ)^2*dist (f₀ x) (barycenter (fun j : Fin d => f₀ (flipCoord x j)))^2):=fun _ => by
   ring
  simp_rw [this,← mS];rw [pT];field_simp [kh]
 obtain ⟨kc,q5⟩:=T1 m hm n.1 n.2 q8
 exact ⟨f₀,n.1,kc,q5,qg⟩

/-- Order-`√n` blowup of the discrete-Laplacian Walsh-Fourier ratio on the fixed `3`-ray metric
tripod `StarTree (Fin 3)` (refuting any dimension-free upper constant `C` in Mendel's second
question, even on the single complete `CAT(0)` space `T₃`). -/
theorem tripod_laplacian_sqrt_blowup :
    (∀ {n : ℕ}, 3 ≤ n → ∃ f : Cube n → StarTree (Fin 3), 0 < laplacianEnergy f ∧
      (1/4 : ℝ) * laplacianEnergy f < laplacianWalshEnergy f ∧
      (1/384 : ℝ) * Real.sqrt (n : ℝ) * laplacianEnergy f ≤ laplacianWalshEnergy f) ∧
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ f : Cube n → StarTree (Fin 3),
      0 < laplacianEnergy f ∧ C * laplacianEnergy f < laplacianWalshEnergy f) := by
 refine ⟨fun {n} hn => ?_,fun C hC => ?_⟩
 · by_cases t : n=3
   · subst t;obtain ⟨f,_,_,g,b,p⟩:=tripod_laplacian_dim_three_exceeds
     refine ⟨f, by linarith, p, ?_⟩; rw [g, b]; have q0 : sqrt 3 ≤ 2:=by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact qL (by norm_num)
     linarith
   · have hn4 : 4 ≤ n:=by omega
     let m:=(n - 2)/2;have q2 : 1 ≤ m:=by omega
     obtain ⟨q,k,p,c,z⟩:=QG m q2;have u : n=2*m+2 ∨ n=2*m+3:=by omega
     clear_value m
     rcases u with rfl | rfl
     · refine ⟨q,k,p,?_⟩;have d : sqrt ((2 * m + 2 : ℕ) : ℝ) ≤ sqrt ((2 * m + 3 : ℕ) : ℝ) :=
        qL (by exact_mod_cast (by omega : 2 * m + 2 ≤ 2 * m + 3))
       exact (mR (mL d (by norm_num)) k.le).trans c
     · let v : J (2*m+3) → StarTree (Fin 3):=fun y =>
        q (fun i : Fin (2 * m + 2) => y ⟨i.1, by omega⟩)
       have j : laplacianWalshEnergy v=laplacianWalshEnergy q:=(Qv (by omega) (starTree_isRTree
        (Fin 3)).1 q).2.2.2.2.2; exact ⟨v, by rwa [z], by rwa [z, j], by rwa [z, j]⟩
 · use max 3 (Nat.ceil ((384*C)^2)+1);intro n hn;have t : 3 ≤ n:=le_of_max_le_left hn
   have q1 : (384*C)^2 < (n : ℝ):=by
    have h1 : Nat.ceil ((384*C)^2)+1 ≤ n:=x2 hn
    have h2 : (384*C)^2 ≤ (Nat.ceil ((384*C)^2) : ℝ):=Nat.le_ceil _
    have h3 : ((Nat.ceil ((384*C)^2)+1 : ℕ) : ℝ) ≤ (n : ℝ):=Nat.cast_le.mpr h1
    push_cast at h3; linarith
   have w : C < (1/384:ℝ)*sqrt (n : ℝ):=by
    have hs : 384 * C < sqrt (n : ℝ):=by
     rw [← sqrt_sq (by positivity : 0 ≤ 384 * C)]; exact sqrt_lt_sqrt (by positivity) q1
    linarith
   by_cases s : n=3
   · subst s;obtain ⟨f,_,_,g,b,_⟩:=tripod_laplacian_dim_three_exceeds
     refine ⟨f, by linarith, ?_⟩; have q0 : sqrt 3 ≤ 2:=by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact qL (by norm_num)
     rw [g, b]; norm_num at w; linarith only [q0, w]
   · let m:=(n - 2)/2;obtain ⟨q,k,_,c,z⟩:=QG m (by omega)
     have u : n=2*m+2 ∨ n=2*m+3:=by omega
     clear_value m
     rcases u with rfl | rfl
     · have d : sqrt ((2*m+2 : ℕ) : ℝ) ≤ sqrt ((2*m+3 : ℕ) : ℝ):=qL
        (by exact_mod_cast (by omega : 2 * m + 2 ≤ 2 * m + 3));have h1 :=
        (mR (mL d (by norm_num)) k.le).trans c
       exact ⟨q, k, lt_of_lt_of_le (mul_lt_mul_of_pos_right w k) h1⟩
     · let v : J (2*m+3) → StarTree (Fin 3):=fun y =>
        q (fun i : Fin (2 * m + 2) => y ⟨i.1, by omega⟩)
       have j : laplacianWalshEnergy v=laplacianWalshEnergy q:=(Qv (by omega) (starTree_isRTree
         (Fin 3)).1 q).2.2.2.2.2; refine ⟨v, by rwa [z], ?_⟩; rw [z, j]
       exact lt_of_lt_of_le (mul_lt_mul_of_pos_right w k) c

/-! ## Section 11: The Heawood Graph Cone and Failure of Positive-Half-Cube Bessel -/

/-- The Euclidean cone over the `14`-vertex bipartite Heawood graph (the point-line incidence graph
of the Fano plane `PG(2, 2)`, of girth `6`) equipped with edge length `π / 3`, realized via the cone
apex `none`, the `14` vertex rays `Bool × {u : Cube 3 // u ≠ 0}`, and the `21` open-edge sectors
`{(u, w, s) : ⟨u, w⟩ = 0 in 𝔽₂, 0 < s < π / 3}`. -/
def HeawoodCone : Type :=
  {p : Option ((Bool × {u : Cube 3 // u ≠ fun _ => false}) ⊕
      {e : {u : Cube 3 // u ≠ fun _ => false} × {u : Cube 3 // u ≠ fun _ => false} × ℝ //
        Bool.xor (Bool.xor (e.1.1 0 && e.2.1.1 0) (e.1.1 1 && e.2.1.1 1))
          (e.1.1 2 && e.2.1.1 2) = false ∧
        0 < e.2.2 ∧ e.2.2 < Real.pi/3}) × ℝ //
    (p.1 = none → p.2 = 0) ∧ (p.1 ≠ none → 0 < p.2)}
private abbrev QH : Type := {u : J 3 // u ≠ fun _ => false}
private def QI (u w : QH) : Bool :=
  !yX (yX (u.1 0 && w.1 0) (u.1 1 && w.1 1)) (u.1 2 && w.1 2)
private abbrev QJ : Type := Bool × QH
private abbrev QK : Type :=
  {e : QH × QH × ℝ //
    yX (yX (e.1.1 0 && e.2.1.1 0) (e.1.1 1 && e.2.1.1 1))
      (e.1.1 2 && e.2.1.1 2) = false ∧
    0 < e.2.2 ∧ e.2.2 < pI/3}
private abbrev QL : Type := QJ ⊕ QK
private def QM (v₁ v₂ : QJ) : ℕ :=
  if v₁ = v₂ then 0 else if v₁.1=v₂.1 then 2 else if QI v₁.2 v₂.2 then 1 else 3
private noncomputable def QN (e : QK) (v : QJ) : ℝ :=
  min (e.1.2.2+(QM (false,e.1.1) v : ℝ)*(pI/3))
    (pI/3 - e.1.2.2 + (QM (true,e.1.2.1) v : ℝ) * (pI/3))
private noncomputable def QO (ξ η : QL) : ℝ :=
  match ξ, η with
  | inl v₁, inl v₂ => (QM v₁ v₂ : ℝ)*(pI/3)
  | inl v, inr e => QN e v
  | inr e, inl v => QN e v
  | inr e₁, inr e₂ =>
      if e₁.1.1 = e₂.1.1 ∧ e₁.1.2.1 = e₂.1.2.1 then |e₁.1.2.2 - e₂.1.2.2|
      else min (e₂.1.2.2 + QN e₁ (false,e₂.1.1))
        (pI/3 - e₂.1.2.2 + QN e₁ (true,e₂.1.2.1))
private theorem QP (u w : QH) : QI u w = true ↔ yX (yX (u.1 0 && w.1 0) (u.1 1 && w.1
  1)) (u.1 2 && w.1 2)=false:=by
 unfold QI;simp
private theorem QQ (u w : QH) : QI u w = QI w u := by
 unfold QI;simp only [Bool.and_comm]
private theorem QR {u₁ u₂ : QH} (hne : u₁ ≠ u₂) : ∃! w : QH, QI u₁ w = true ∧ QI u₂ w = true := by
 have k : ∀ a0 a1 a2 b0 b1 b2 : Bool, ¬(a0=false ∧ a1=false ∧ a2=false) → ¬(b0=false ∧ b1 =
   false ∧ b2=false) → ¬(a0=b0 ∧ a1=b1 ∧ a2=b2) → ∃ c0 c1 c2 : Bool, ¬(c0=false ∧ c1 =
   false ∧ c2=false) ∧ !yX (yX (a0 && c0) (a1 && c1)) (a2 && c2)=true ∧ !yX
   (yX (b0 && c0) (b1 && c1)) (b2 && c2)=true ∧ ∀ d0 d1 d2 : Bool, ¬(d0=false ∧ d1=false
   ∧ d2=false) → !yX (yX (a0 && d0) (a1 && d1)) (a2 && d2)=true → !yX
   (yX (b0 && d0) (b1 && d1)) (b2 && d2)=true → d0 = c0 ∧ d1 = c1 ∧ d2 = c2 := by
  intro a b c d e f p q r;refine ⟨yX (b && f) (c && e),yX (c && d) (a && f),yX (a && e) (b && d),?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp at p q r ⊢
 have j : ∀ u : QH, ¬(u.1 0=false ∧ u.1 1=false ∧ u.1 2=false):=fun u ⟨h0,h1,h2⟩ => u.2
   (funext fun i => by fin_cases i <;> assumption)
 have hne' : ¬(u₁.1 0=u₂.1 0 ∧ u₁.1 1=u₂.1 1 ∧ u₁.1 2=u₂.1 2):=fun ⟨h0,h1,h2⟩ => hne
  (xS (funext fun i => by fin_cases i <;> assumption));obtain ⟨c0,c1,c2,v,h1,h2,z⟩
  := k (u₁.1 0) (u₁.1 1) (u₁.1 2) (u₂.1 0) (u₂.1 1) (u₂.1 2) (j u₁) (j u₂) hne'
 let wc : J 3:=fun i => match i with | ⟨0,_⟩ => c0 | ⟨1,_⟩ => c1 | ⟨2,_⟩ => c2
 have q : wc ≠ fun _ => false:=fun h => v ⟨gF h 0,gF h 1,gF h 2⟩
 refine ⟨⟨wc,q⟩, ⟨by simpa [QI,wc] using h1,by simpa [QI,wc] using h2⟩, fun d ⟨hd1,hd2⟩ => ?_⟩
 obtain ⟨e0,e1,e2⟩:=z (d.1 0) (d.1 1) (d.1 2) (j d) (by simpa [QI] using hd1)
  (by simpa [QI] using hd2);exact xS (funext fun i => by fin_cases i <;> assumption)
private theorem QS (v : QJ) : QM v v = 0 := iP rfl
private theorem QT (v₁ v₂ : QJ) : QM v₁ v₂ = QM v₂ v₁ := by
 unfold QM;by_cases h : v₁ = v₂
 · simp [h]
 · rw [iG h,iG (nY h),QQ]
   by_cases h1 : v₁.1=v₂.1
   · rw [iP h1,iP h1.symm]
   · rw [iG h1,iG (nY h1)]
private theorem QU (v₁ v₂ : QJ) : QM v₁ v₂ ≤ 3 := by
 unfold QM;split_ifs <;> omega
private theorem QV {v₁ v₂ : QJ} : QM v₁ v₂ = 0 ↔ v₁ = v₂ := by
 unfold QM;split_ifs with h <;> simp [h]
private theorem QW (a b c : QJ) : QM a c ≤ QM a b + QM b c := by
 by_cases v : a=b
 · subst v;simp [QS]
 by_cases z : b=c
 · subst z;simp [QS]
 by_cases w : a=c
 · subst w;simp [QS]
 have k : ∀ {p q : QJ}, p ≠ q → 1 ≤ QM p q:=fun h => by
  unfold QM;rw [iG h];split_ifs <;> omega
 have h1:=k v;have h2:=k z
 by_cases y : QM a c ≤ 2
 · omega
 · have h3 : QM a c=3:=by have:=QU a c;omega
   have j : ¬(QM a b=1 ∧ QM b c=1):=by
    rintro ⟨g1, g2⟩; unfold QM at g1 g2 h3; rw [iG v] at g1; rw [iG z] at g2; rw [iG w] at h3
    cases ha : a.1 <;> cases hb : b.1 <;> cases hc : c.1 <;> simp_all
   omega
private theorem QX {u w : QH} (h : QI u w = true) (v : QJ) : (QM (false, u) v = 0 ∧ QM (true, w) v =
  1) ∨ (QM (false,u) v=2 ∧ QM (true,w) v=1) ∨ (QM (false,u) v=2 ∧ QM (true,w) v=3) ∨ (QM
  (false,u) v=1 ∧ QM (true,w) v=0) ∨ (QM (false,u) v=1 ∧ QM (true,w) v=2) ∨ (QM (false,
  u) v=3 ∧ QM (true,w) v=2):=by
 rcases v with ⟨b,z⟩
 cases b
 · by_cases k : u=z
   · subst k;left;simp [QM,QQ,h]
   · by_cases q : QI w z=true
     · right; left; simp [QM, k, q]
     · right; right; left; simp [QM, k, q]
 · by_cases q : w=z
   · subst q;right;right;right;left;simp [QM,h]
   · by_cases k : QI u z=true
     · right; right; right; right; left; simp [QM, q, k]
     · right; right; right; right; right; simp [QM, q, k]
private theorem QY (e : QK) (v : QJ) : (v = (false, e.1.1) ∧ QN e v = e.1.2.2) ∨ (v = (true,
  e.1.2.1) ∧ QN e v=pI/3 - e.1.2.2) ∨ (v.1=false ∧ v.2 ≠ e.1.1 ∧ QI e.1.2.1 v.2=true ∧
  QN e v=2*(pI/3) - e.1.2.2) ∨ (v.1=false ∧ v.2 ≠ e.1.1 ∧ QI e.1.2.1 v.2=false ∧ QN e
  v=2*(pI/3)+e.1.2.2) ∨ (v.1=true ∧ v.2 ≠ e.1.2.1 ∧ QI e.1.1 v.2=true ∧ QN e v =
  pI/3+e.1.2.2) ∨ (v.1=true ∧ v.2 ≠ e.1.2.1 ∧ QI e.1.1 v.2=false ∧ QN e v=pI -
  e.1.2.2):=by
 have he : QI e.1.1 e.1.2.1=true:=(QP _ _).mpr e.2.1
 have hs0:=e.2.2.1;have hs1:=e.2.2.2;have hpi:=pP;rcases v with ⟨b,z⟩;unfold QN
 cases b
 · by_cases hz : z=e.1.1
   · subst hz;left;refine ⟨rfl,?_⟩
     simp only [QS, show QM (true,e.1.2.1) (false,e.1.1) = 1 by
      simp [QM, QQ, he]]
     refine (mN (by push_cast; linarith)).trans (by push_cast; ring)
   · by_cases hw : QI e.1.2.1 z=true
     · right; right; left; refine ⟨rfl, hz, hw, ?_⟩; simp only [show QM (false,e.1.1) (false,z) =
        2 by simp [QM, nY hz], show QM (true,e.1.2.1) (false,z) = 1 by simp [QM, hw]]
       refine (mK (by push_cast; linarith)).trans (by push_cast; ring)
     · right; right; right; left; refine ⟨rfl, hz, by simpa using hw, ?_⟩
       simp only [show QM (false,e.1.1) (false,z) = 2 by simp [QM, nY hz], show QM (true,
         e.1.2.1) (false,z) = 3 by simp [QM, hw]]
       refine (mN (by push_cast; linarith)).trans (by push_cast; ring)
 · by_cases hz : z=e.1.2.1
   · subst hz;right;left;refine ⟨rfl,?_⟩
     simp only [QS, show QM (false,e.1.1) (true,e.1.2.1) = 1 by simp [QM, he]]
     exact (mK (by push_cast; linarith)).trans (by push_cast; ring)
   · by_cases hu : QI e.1.1 z=true
     · right; right; right; right; left; refine ⟨rfl, hz, hu, ?_⟩
       simp only [show QM (false,e.1.1) (true,z) = 1 by simp [QM, hu], show QM (true,e.1.2.1)
         (true,z) = 2 by simp [QM, nY hz]]
       exact (mN (by push_cast; linarith)).trans (by push_cast; ring)
     · right; right; right; right; right; refine ⟨rfl, hz, by simpa using hu, ?_⟩
       simp only [show QM (false,e.1.1) (true,z) = 3 by simp [QM, hu], show QM (true,e.1.2.1)
         (true,z) = 2 by simp [QM, nY hz]]
       exact (mK (by push_cast; linarith)).trans (by push_cast; ring)
private theorem QZ (e : QK) (v : QJ) : 0 < QN e v ∧ QN e v < pI := by
 have hs0:=e.2.2.1;have hs1:=e.2.2.2;have hpi:=pP
 rcases QY e v with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ |
  ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ <;> (rw [h];constructor <;> linarith)
private theorem V0 {e₁ e₂ : QK} (hne : ¬(e₁.1.1 = e₂.1.1 ∧ e₁.1.2.1 = e₂.1.2.1)) :
    let L:=pI/3;let A:=QN e₁ (false,e₂.1.1);let B:=QN e₁ (true,e₂.1.2.1)
    (e₁.1.1 = e₂.1.1 ∧ e₁.1.2.1 ≠ e₂.1.2.1 ∧ A = e₁.1.2.2 ∧ B = L + e₁.1.2.2) ∨
    (e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.2.1 = e₂.1.2.1 ∧ A = 2 * L - e₁.1.2.2 ∧ B = L - e₁.1.2.2) ∨
    (e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.2.1 ≠ e₂.1.2.1 ∧ QI e₁.1.1 e₂.1.2.1 = true ∧
      QI e₁.1.2.1 e₂.1.1 = false ∧ A = 2 * L + e₁.1.2.2 ∧ B = L + e₁.1.2.2) ∨
    (e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.2.1 ≠ e₂.1.2.1 ∧ QI e₁.1.1 e₂.1.2.1 = false ∧
      QI e₁.1.2.1 e₂.1.1 = true ∧ A = 2 * L - e₁.1.2.2 ∧ B = 3 * L - e₁.1.2.2) ∨
    (e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.2.1 ≠ e₂.1.2.1 ∧ QI e₁.1.1 e₂.1.2.1 = false ∧
      QI e₁.1.2.1 e₂.1.1 = false ∧ A = 2 * L + e₁.1.2.2 ∧ B = 3 * L - e₁.1.2.2) := by
 have u : QI e₁.1.1 e₁.1.2.1=true:=(QP _ _).mpr e₁.2.1
 have y : QI e₂.1.1 e₂.1.2.1=true:=(QP _ _).mpr e₂.2.1
 have k : ∀ v, QN e₁ v=QN e₁ v:=fun _ => rfl;clear k
 have w : e₂.1.1 ≠ e₁.1.1 → QN e₁ (false,e₂.1.1)=if QI e₁.1.2.1 e₂.1.1 then 2*(pI/3) -
   e₁.1.2.2 else 2*(pI/3)+e₁.1.2.2:=fun h => by
  rcases QY e₁ (false,e₂.1.1) with ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨_,_,hw,hr⟩ |
   ⟨_,_,hw,hr⟩ | ⟨hc,_⟩ | ⟨hc,_⟩
  · exact absurd (pJ hc).2 h
  · cases hc
  · simp [hw,hr]
  · simp [hw,hr]
  · cases hc
  · cases hc
 have z : e₂.1.2.1 ≠ e₁.1.2.1 → QN e₁ (true,e₂.1.2.1)=if QI e₁.1.1 e₂.1.2.1 then pI/3 +
   e₁.1.2.2 else 3*(pI/3) - e₁.1.2.2:=fun h => by
  rcases QY e₁ (true,e₂.1.2.1) with ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,_⟩ |
   ⟨hc,_⟩ | ⟨_,_,hu,hr⟩ | ⟨_,_,hu,hr⟩
  · cases hc
  · exact absurd (pJ hc).2 h
  · cases hc
  · cases hc
  · simp [hu,hr]
  · simp [hu,hr];ring
 by_cases hu : e₁.1.1=e₂.1.1
 · have hw : e₁.1.2.1 ≠ e₂.1.2.1:=fun h => hne ⟨hu,h⟩;left;refine ⟨hu,hw,?_,?_⟩
   · rcases QY e₁ (false,e₂.1.1) with ⟨_,hr⟩ | ⟨hc,_⟩ | ⟨_,hc,_⟩ |
      ⟨_, hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
     · exact hr
     · cases hc
     · exact absurd hu.symm hc
     · exact absurd hu.symm hc
     · cases hc
     · cases hc
   · rw [z (nY hw), iP (by rwa [hu])]
 · by_cases hw : e₁.1.2.1=e₂.1.2.1
   · right;left;refine ⟨hu,hw,?_,?_⟩
     · rw [w (nY hu), iP (by rw [hw,QQ]; exact y)]
     · rcases QY e₁ (true,e₂.1.2.1) with ⟨hc, _⟩ | ⟨_, hr⟩ | ⟨hc, _⟩ |
        ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩
       · cases hc
       · exact hr
       · cases hc
       · cases hc
       · exact absurd hw.symm hc
       · exact absurd hw.symm hc
   · have q : ¬(QI e₁.1.1 e₂.1.2.1=true ∧ QI e₁.1.2.1 e₂.1.1=true):=by
      rintro ⟨g1,g2⟩;obtain ⟨_,_,j⟩:=QR hu;have c:=j e₁.1.2.1 ⟨u,by rwa [QQ]⟩
      have b:=j e₂.1.2.1 ⟨g1,y⟩;exact hw (c.trans b.symm)
     rw [w (nY hu), z (nY hw)]; cases g1 : QI e₁.1.1 e₂.1.2.1 <;> cases g2 : QI e₁.1.2.1 e₂.1.1
     · right; right; right; right; simp [hu, hw]
     · right; right; right; left; simp [hu, hw]
     · right; right; left; simp [hu, hw]
     · exact absurd ⟨g1, g2⟩ q
private theorem V1 (ξ η : QL) (hdiff : ∀ e₁ e₂ : QK, ξ = inr e₁ → η = inr e₂ → ¬(e₁.1.1 = e₂.1.1 ∧
  e₁.1.2.1=e₂.1.2.1)) : (∀ v : QJ, QO ξ η ≤ QO ξ (inl v)+QO (inl v) η) ∧ (QO ξ η = pI ∨ ∃ v
  : QJ, QO ξ η = QO ξ (inl v)+QO (inl v) η):=by
 have hpi:=pP
 have z : ∀ e : QK, ∀ k j : QJ, QN e j ≤ QN e k+(QM k j : ℝ)*(pI/3):=fun e k j => by
  unfold QN;have t1 : (QM (false,e.1.1) j : ℝ) ≤ QM (false,e.1.1) k+QM k j:=by
   exact_mod_cast QW (false,e.1.1) k j
  have t2 : (QM (true,e.1.2.1) j : ℝ) ≤ QM (true,e.1.2.1) k+QM k j:=by
   exact_mod_cast QW (true,e.1.2.1) k j
  rcases lT (e.1.2.2+(QM (false,e.1.1) k : ℝ)*(pI/3)) (pI/3 - e.1.2.2+(QM
    (true,e.1.2.1) k : ℝ) * (pI/3)) with h | h
  · rw [mN h];exact (lM _ _).trans (by nlinarith only [t1,hpi])
  · rw [mK h];exact (rM _ _).trans (by nlinarith only [t2,hpi])
 cases ξ with
 | inl k =>
  cases η with
  | inl j =>
   refine ⟨fun v => ?_, Or.inr ⟨k,by simp [QO,QS]⟩⟩;dsimp only [QO]
   have : (QM k j : ℝ) ≤ QM k v+QM v j:=by exact_mod_cast QW k v j
   nlinarith only [this,hpi]
  | inr e =>
   refine ⟨fun v => by simpa [QO,QT k v,aR] using z e v k, Or.inr ⟨k,by simp [QO,QS]⟩⟩
 | inr e₁ =>
  cases η with
  | inl j =>
   refine ⟨fun v => by simpa [QO] using z e₁ v j, Or.inr ⟨j,by simp [QO,QS]⟩⟩
  | inr e₂ =>
   have u:=hdiff e₁ e₂ rfl rfl
   have h1 : QO (inr e₁) (inr e₂)=min (e₂.1.2.2+QN e₁ (false,e₂.1.1))
     (pI/3 - e₂.1.2.2 + QN e₁ (true,e₂.1.2.1)) := by
    dsimp only [QO]; exact iG u
   rw [h1];refine ⟨fun v => ?_,?_⟩
   · dsimp only [QO];unfold QN at *
     have s1:=z e₁ v (false,e₂.1.1);have s2:=z e₁ v (true,e₂.1.2.1)
     rcases lT (e₂.1.2.2 + (QM (false,e₂.1.1) v : ℝ) * (pI/3)) (pI/3 - e₂.1.2.2
       + (QM (true,e₂.1.2.1) v : ℝ) * (pI/3)) with h | h
     · rw [mN h]; exact (lM _ _).trans (by rw [QT (false,e₂.1.1) v]; linarith)
     · rw [mK h]; exact (rM _ _).trans (by rw [QT (true,e₂.1.2.1) v]; linarith)
   · right;have y : QN e₂ (false,e₂.1.1)=e₂.1.2.2:=by
      unfold QN; simp only [QS, show QM (true,e₂.1.2.1) (false,e₂.1.1) = 1 by
       simp [QM, QQ, (QP _ _).mpr e₂.2.1]]
      exact (mN (by push_cast; linarith [e₂.2.2.2])).trans (by push_cast; ring)
     have w : QN e₂ (true,e₂.1.2.1) = pI/3 - e₂.1.2.2:=by
      unfold QN; simp only [QS, show QM (false,e₂.1.1) (true,e₂.1.2.1) = 1 by
       simp [QM, (QP _ _).mpr e₂.2.1]]
      exact (mK (by push_cast; linarith [e₂.2.2.1])).trans (by push_cast; ring)
     rcases lT (e₂.1.2.2 + QN e₁ (false,e₂.1.1)) (pI/3 - e₂.1.2.2 + QN e₁ (true,
       e₂.1.2.1)) with h | h
     · exact ⟨(false,e₂.1.1), by rw [mN h]; dsimp only [QO]; rw [y]; ring⟩
     · exact ⟨(true,e₂.1.2.1), by rw [mK h]; dsimp only [QO]; rw [w]; ring⟩
private theorem V2 : (∀ ξ : QL, QO ξ ξ = 0) ∧ (∀ ξ η : QL, QO ξ η = QO η ξ) ∧ (∀ ξ η : QL, 0 ≤ QO ξ
  η ∧ QO ξ η ≤ pI) ∧ (∀ ξ η : QL,QO ξ η = 0 → ξ = η) ∧ (∀ ξ η ζ : QL, QO ξ ζ ≤ QO ξ η + QO η
  ζ):=by
 have hpi:=pP;have q6 : ∀ ξ, QO ξ ξ = 0:=fun ξ => by
  cases ξ with
  | inl v => simp [QO,QS]
  | inr e => simp [QO]
 have q5 : ∀ ξ η, QO ξ η = QO η ξ := fun ξ η => by
  cases ξ with
  | inl q => cases η with
   | inl k => simp [QO,QT]
   | inr e => rfl
  | inr e₁ => cases η with
   | inl v => rfl
   | inr e₂ =>
    dsimp only [QO]
    by_cases h : e₁.1.1 = e₂.1.1 ∧ e₁.1.2.1 = e₂.1.2.1
    · rw [iP h, iP ⟨h.1.symm, h.2.symm⟩, M5]
    · have h' : ¬(e₂.1.1=e₁.1.1 ∧ e₂.1.2.1=e₁.1.2.1):=fun g => h ⟨g.1.symm,g.2.symm⟩
      have c1:=V1 (inr e₁) (inr e₂) fun _ _ a b => by cases a;cases b;exact h
      have c2:=V1 (inr e₂) (inr e₁) fun _ _ a b => by cases a;cases b;exact h'
      dsimp only [QO] at c1 c2; rw [iG h] at c1 ⊢; rw [iG h'] at c2 ⊢
      have hb1 : min (e₂.1.2.2 + QN e₁ (false,e₂.1.1))
       (pI/3 - e₂.1.2.2 + QN e₁ (true,e₂.1.2.1)) ≤ pI := by
       rcases V0 h with ⟨_, _, a, b⟩ | ⟨_, _, a, b⟩ | ⟨_, _, _, _, a, b⟩ |
        ⟨_, _, _, _, a, b⟩ | ⟨_, _, _, _, a, b⟩
       · exact (lM _ _).trans (by rw [a]; linarith [e₁.2.2.2,e₂.2.2.2])
       · exact (rM _ _).trans (by rw [b]; linarith [e₁.2.2.1,e₂.2.2.1])
       · exact (rM _ _).trans (by rw [b]; linarith [e₁.2.2.2,e₂.2.2.1])
       · exact (lM _ _).trans (by rw [a]; linarith [e₁.2.2.1,e₂.2.2.2])
       · rw [a, b]; rcases lT (e₁.1.2.2 + e₂.1.2.2) (pI/3) with u | u
         · exact (lM _ _).trans (by linarith)
         · exact (rM _ _).trans (by linarith)
      have hb2 : min (e₁.1.2.2 + QN e₂ (false,e₁.1.1))
       (pI/3 - e₁.1.2.2 + QN e₂ (true,e₁.1.2.1)) ≤ pI := by
       rcases V0 h' with ⟨_, _, a, b⟩ | ⟨_, _, a, b⟩ | ⟨_, _, _, _, a, b⟩ |
        ⟨_, _, _, _, a, b⟩ | ⟨_, _, _, _, a, b⟩
       · exact (lM _ _).trans (by rw [a]; linarith [e₁.2.2.2,e₂.2.2.2])
       · exact (rM _ _).trans (by rw [b]; linarith [e₁.2.2.1,e₂.2.2.1])
       · exact (rM _ _).trans (by rw [b]; linarith [e₁.2.2.1,e₂.2.2.2])
       · exact (lM _ _).trans (by rw [a]; linarith [e₁.2.2.2,e₂.2.2.1])
       · rw [a, b]; rcases lT (e₁.1.2.2 + e₂.1.2.2) (pI/3) with u | u
         · exact (lM _ _).trans (by linarith)
         · exact (rM _ _).trans (by linarith)
      apply lA
      · rcases c2.2 with hp | ⟨v, hv⟩
        · linarith
        · linarith [hv, c1.1 v]
      · rcases c1.2 with hp | ⟨v, hv⟩
        · linarith
        · linarith [hv, c2.1 v]
 have z : ∀ ξ η, 0 ≤ QO ξ η ∧ QO ξ η ≤ pI:=fun ξ η => by
  cases ξ with
  | inl q => cases η with
   | inl k =>
    dsimp only [QO];refine ⟨by positivity,?_⟩;have : (QM q k : ℝ) ≤ 3:=by exact_mod_cast QU q k
    nlinarith only [this,pP]
   | inr e => exact ⟨(QZ e q).1.le,(QZ e q).2.le⟩
  | inr e₁ => cases η with
   | inl v => exact ⟨(QZ e₁ v).1.le,(QZ e₁ v).2.le⟩
   | inr e₂ =>
    dsimp only [QO]; split_ifs with h
    · refine ⟨aO _, ?_⟩; rw [B7]; constructor <;> linarith [e₁.2.2.1, e₁.2.2.2, e₂.2.2.1, e₂.2.2.2]
    · have s1:=e₁.2.2.1;have s1':=e₁.2.2.2;have s2:=e₂.2.2.1;have s2':=e₂.2.2.2
      refine ⟨le_min (by linarith [(QZ e₁ (false,e₂.1.1)).1])
       (by linarith [(QZ e₁ (true,e₂.1.2.1)).1]), ?_⟩
      rcases V0 h with ⟨_, _, hA, hB⟩ | ⟨_, _, hA, hB⟩ |
       ⟨_, _, _, _, hA, hB⟩ | ⟨_, _, _, _, hA, hB⟩ | ⟨_, _, _, _, hA, hB⟩
      · exact (lM _ _).trans (by rw [hA]; linarith)
      · exact (rM _ _).trans (by rw [hB]; linarith)
      · exact (rM _ _).trans (by rw [hB]; linarith)
      · exact (lM _ _).trans (by rw [hA]; linarith)
      · rw [hA, hB]; rcases lT (e₁.1.2.2 + e₂.1.2.2) (pI/3) with hle | hge
        · exact (lM _ _).trans (by linarith)
        · exact (rM _ _).trans (by linarith)
 have q9 : ∀ ξ η, QO ξ η = 0 → ξ = η := fun ξ η h0 => by
  cases ξ with
  | inl q => cases η with
   | inl k =>
    dsimp only [QO] at h0;have : (QM q k : ℝ)=0:=by nlinarith only [h0,pP]
    exact gA inl (QV.mp (by exact_mod_cast this))
   | inr e => dsimp only [QO] at h0;linarith [(QZ e q).1]
  | inr e₁ => cases η with
   | inl v => dsimp only [QO] at h0;linarith [(QZ e₁ v).1]
   | inr e₂ =>
    dsimp only [QO] at h0; split_ifs at h0 with h
    · exact gA inr (xS (xP h.1 (xP h.2 (sub_eq_zero.mp (abs_eq_zero.mp
       h0)))))
    · have p1 : 0 < e₂.1.2.2 + QN e₁ (false, e₂.1.1) :=
       by linarith [e₂.2.2.1, (QZ e₁ (false,e₂.1.1)).1]
      have p2 : 0 < pI / 3 - e₂.1.2.2 + QN e₁ (true, e₂.1.2.1) :=
       by linarith [e₂.2.2.2, (QZ e₁ (true,e₂.1.2.1)).1]
      linarith [lt_min p1 p2]
 have p : ∀ (e₁ e₂ : QK), e₁.1.1=e₂.1.1 ∧ e₁.1.2.1=e₂.1.2.1 → ∀ v : QJ, QN e₁ v ≤ |e₁.1.2.2 -
   e₂.1.2.2| + QN e₂ v:=fun e₁ e₂ h v => by
  unfold QN;rw [h.1,h.2]
  rcases lT (e₂.1.2.2+(QM (false,e₂.1.1) v : ℝ)*(pI/3)) (pI/3 - e₂.1.2.2 +
    (QM (true,e₂.1.2.1) v : ℝ) * (pI/3)) with hl | hr
  · rw [mN hl];exact (lM _ _).trans
     (by linarith [le_abs_self (e₁.1.2.2 - e₂.1.2.2)])
  · rw [mK hr];exact (rM _ _).trans
     (by linarith [neg_le_abs (e₁.1.2.2 - e₂.1.2.2)])
 have m : ∀ (e : QK) (q k : QJ), (QM q k : ℝ)*(pI/3) ≤ QN e q+QN e k:=fun e q k => by
  have he : QI e.1.1 e.1.2.1=true:=(QP _ _).mpr e.2.1
  have q7 : QM (false,e.1.1) (true,e.1.2.1)=1:=by simp [QM,he]
  unfold QN;have s0:=e.2.2.1;have s1:=e.2.2.2
  have t00 : (QM q k : ℝ) ≤ QM (false,e.1.1) q+QM (false,e.1.1) k:=by
   rw [QT (false,e.1.1) q];exact_mod_cast QW q (false,e.1.1) k
  have t11 : (QM q k : ℝ) ≤ QM (true,e.1.2.1) q+QM (true,e.1.2.1) k:=by
   rw [QT (true,e.1.2.1) q];exact_mod_cast QW q (true,e.1.2.1) k
  have t01 : (QM q k : ℝ) ≤ QM (false,e.1.1) q+1+QM (true,e.1.2.1) k:=by
   have a1:=QW q (false,e.1.1) k;have a2:=QW (false,e.1.1) (true,e.1.2.1) k
   rw [QT q (false,e.1.1)] at a1;rw [q7] at a2;exact_mod_cast (by omega : _ ≤ _)
  have t10 : (QM q k : ℝ) ≤ QM (true,e.1.2.1) q+1+QM (false,e.1.1) k:=by
   have a1:=QW q (true,e.1.2.1) k;have a2:=QW (true,e.1.2.1) (false,e.1.1) k
   rw [QT q (true,e.1.2.1)] at a1;rw [QT (true,e.1.2.1) (false,e.1.1),q7] at a2
   exact_mod_cast (show QM q k ≤ _ by omega)
  rcases min_cases (e.1.2.2+(QM (false,e.1.1) q : ℝ)*(pI/3)) (pI/3 - e.1.2.2 +
    (QM (true,e.1.2.1) q : ℝ) * (pI/3)) with
   ⟨m1,_⟩ | ⟨m1,_⟩ <;>
  rcases min_cases (e.1.2.2+(QM (false,e.1.1) k : ℝ)*(pI/3)) (pI/3 - e.1.2.2 +
    (QM (true,e.1.2.1) k : ℝ) * (pI/3)) with
   ⟨m2,_⟩ | ⟨m2,_⟩ <;> nlinarith only [m1,m2,t00,t11,t01,t10,s0,s1,pP]
 refine ⟨q6,q5,z,q9,fun ξ η ζ => ?_⟩;let n : QL → QL → Prop:=fun a b =>
  ∃ e₁ e₂ : QK, a=inr e₁ ∧ b=inr e₂ ∧ e₁.1.1=e₂.1.1 ∧ e₁.1.2.1=e₂.1.2.1
 by_cases qe : n ξ ζ
 · rcases qe with ⟨e₁,j,rfl,rfl,q1,s⟩
   have qb : QO (inr e₁) (inr j)=|e₁.1.2.2 - j.1.2.2| := by dsimp only [QO];exact iP ⟨q1,s⟩
   rw [qb];cases η with
   | inl v =>
    dsimp only [QO]; unfold QN; rw [← q1, ← s]
    have h0 : 0 ≤ (QM (false,e₁.1.1) v : ℝ)*(pI/3):=by positivity
    have h1 : 0 ≤ (QM (true,e₁.1.2.1) v : ℝ)*(pI/3):=by positivity
    have hs : |e₁.1.2.2 - j.1.2.2| < pI/3:=by
     rw [abs_lt]; constructor <;> linarith [e₁.2.2.1, e₁.2.2.2, j.2.2.1, j.2.2.2]
    have qh : QM (false,e₁.1.1) v + QM (true,e₁.1.2.1) v ≥ 1:=by
     have:=QX ((QP _ _).mpr e₁.2.1) v;omega
    have qd : pI/3 ≤ (QM (false,e₁.1.1) v : ℝ) * (pI/3) +
      (QM (true,e₁.1.2.1) v : ℝ) * (pI/3) := by
     have : (1:ℝ) ≤ (QM (false,e₁.1.1) v : ℝ)+QM (true,e₁.1.2.1) v:=by exact_mod_cast qh
     nlinarith only [this,pP]
    rcases abs_cases (e₁.1.2.2 - j.1.2.2) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
     (rw [ha]; rcases min_cases (e₁.1.2.2 + (QM (false,e₁.1.1) v : ℝ) * (pI/3)) (pI/3
       - e₁.1.2.2 + (QM (true,e₁.1.2.1) v : ℝ) * (pI/3)) with
       ⟨m1, _⟩ | ⟨m1, _⟩ <;>
      rcases min_cases (j.1.2.2 + (QM (false,e₁.1.1) v : ℝ) * (pI/3)) (pI/3 - j.1.2.2
        + (QM (true,e₁.1.2.1) v : ℝ) * (pI/3)) with
       ⟨m2, _⟩ | ⟨m2, _⟩ <;>
      linarith [e₁.2.2.1, e₁.2.2.2, j.2.2.1, j.2.2.2])
   | inr e₂ =>
    by_cases q2 : e₁.1.1 = e₂.1.1 ∧ e₁.1.2.1 = e₂.1.2.1
    · have q3 : e₂.1.1=j.1.1 ∧ e₂.1.2.1=j.1.2.1:=⟨q2.1.symm.trans q1,q2.2.symm.trans s⟩
      dsimp only [QO]; rw [iP q2, iP q3]; linarith [abs_sub_le e₁.1.2.2 e₂.1.2.2 j.1.2.2]
    · have q3 : ¬(e₂.1.1=j.1.1 ∧ e₂.1.2.1=j.1.2.1):=fun g => q2 ⟨q1.trans g.1.symm, s.trans
       g.2.symm⟩;have qk:=(V1 (inr e₁) (inr e₂) fun _ _ a b => by cases a;cases b;exact q2).2
      have qj:=(V1 (inr e₂) (inr j) fun _ _ a b => by cases a;cases b;exact q3).2
      rcases qk with hp | ⟨q, q0⟩
      · linarith [hp, (z (inr e₁) (inr j)).2, (z (inr e₂) (inr j)).1]
      rcases qj with hp | ⟨k, t⟩
      · linarith [hp, (z (inr e₁) (inr j)).2, (z (inr e₁) (inr e₂)).1]
      rw [q0,t];dsimp only [QO];have qg:=m e₂ q k
      have q8 : QN j q ≤ QN j k + (QM q k : ℝ) * (pI/3):=by
       have:=(V1 (inl q) (inr j) fun _ _ a _ => by cases a).1 k;simpa [QO,aR] using this
      have qf : |e₁.1.2.2 - j.1.2.2| ≤ QN e₁ q + QN j q:=by
       unfold QN; rw [← q1, ← s]
       have h0 : 0 ≤ (QM (false,e₁.1.1) q : ℝ)*(pI/3):=by positivity
       have h1 : 0 ≤ (QM (true,e₁.1.2.1) q : ℝ)*(pI/3):=by positivity
       have qd : pI/3 ≤ (QM (false,e₁.1.1) q : ℝ) * (pI/3) +
         (QM (true,e₁.1.2.1) q : ℝ) * (pI/3) := by
        have : 1 ≤ QM (false,e₁.1.1) q + QM (true,e₁.1.2.1) q:=by
         have:=QX ((QP _ _).mpr e₁.2.1) q;omega
        have hr : (1:ℝ) ≤ (QM (false,e₁.1.1) q : ℝ) + QM (true,e₁.1.2.1) q:=by
         exact_mod_cast this
        nlinarith only [hr,pP]
       rcases abs_cases (e₁.1.2.2 - j.1.2.2) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        rcases min_cases (e₁.1.2.2 + (QM (false,e₁.1.1) q : ℝ) * (pI/3)) (pI/3 -
          e₁.1.2.2 + (QM (true,e₁.1.2.1) q : ℝ) * (pI/3)) with
         ⟨m1, _⟩ | ⟨m1, _⟩ <;>
        rcases min_cases (j.1.2.2 + (QM (false,e₁.1.1) q : ℝ) * (pI/3)) (pI/3 -
          j.1.2.2 + (QM (true,e₁.1.2.1) q : ℝ) * (pI/3)) with
         ⟨m2, _⟩ | ⟨m2, _⟩ <;>
        linarith [e₁.2.2.1, e₁.2.2.2, j.2.2.1, j.2.2.2]
      linarith
 · have q4:=(V1 ξ ζ fun e₁ j a b h => qe ⟨e₁,j,a,b,h⟩).1
   by_cases q2 : n ξ η
   · rcases q2 with ⟨e₁,e₂,rfl,rfl,h⟩
     have q3 : ¬n (inr e₂) ζ := fun ⟨e₂',j,a,b,g⟩ => by
      cases a; exact qe ⟨e₁, j, rfl, b, h.1.trans g.1, h.2.trans g.2⟩
     rcases (V1 (inr e₂) ζ fun a b c d g => q3 ⟨a, b, c, d, g⟩).2 with
      hp | ⟨v, hv⟩
     · linarith [hp, (z (inr e₁) ζ).2, (z (inr e₁) (inr e₂)).1]
     · have qc : QO (inr e₁) (inr e₂)=|e₁.1.2.2 - e₂.1.2.2| := by dsimp only [QO];exact iP h
       have hpv' : QO (inr e₁) (inl v) ≤
        |e₁.1.2.2 - e₂.1.2.2| + QO (inr e₂) (inl v):=p e₁ e₂ h v
       linarith [qc, hv, q4 v, hpv']
   · by_cases q3 : n η ζ
     · rcases q3 with ⟨e₂, j, rfl, rfl, h⟩
       rcases (V1 ξ (inr e₂) fun a b c d g => q2 ⟨a, b, c, d, g⟩).2 with
        hp | ⟨v, hv⟩
       · linarith [hp, (z ξ (inr j)).2, (z (inr e₂) (inr j)).1]
       · have qa : QO (inr e₂) (inr j)=|e₂.1.2.2 - j.1.2.2| := by dsimp only [QO];exact iP h
         have hpv' : QO (inl v) (inr j) ≤
          |j.1.2.2 - e₂.1.2.2| + QO (inl v) (inr e₂) :=
          p j e₂ ⟨h.1.symm, h.2.symm⟩ v
         rw [M5] at hpv'; linarith [hv, qa, q4 v, hpv']
     · rcases (V1 ξ η fun a b c d g => q2 ⟨a,b,c,d,g⟩).2 with hp | ⟨q, q0⟩
       · linarith [hp, (z ξ ζ).2, (z η ζ).1]
       rcases (V1 η ζ fun a b c d g => q3 ⟨a,b,c,d,g⟩).2 with hp | ⟨k, t⟩
       · linarith [hp, (z ξ ζ).2, (z ξ η).1]
       rw [q0, t]; have qg : QO (inl q) (inl k) ≤ QO (inl q) η + QO η (inl k):=by
        cases η with
        | inl v₀ =>
         dsimp only [QO];have : (QM q k : ℝ) ≤ QM q v₀ + QM v₀ k:=by exact_mod_cast QW q v₀ k
         nlinarith only [this,pP]
        | inr e => exact m e q k
       have ht : QO (inl q) ζ ≤ QO (inl q) (inl k)+QO (inl k) ζ := (V1 (inl q) ζ fun _ _ a _ =>
        by cases a).1 k; linarith [q4 q]
/-- Metric-space structure on `HeawoodCone` via the Euclidean cosine law. -/
noncomputable instance instMetricSpaceHeawoodCone : MetricSpace HeawoodCone where
  dist p q:=match p.1.1, q.1.1 with
    | none, _ => q.1.2
    | _, none => p.1.2
    | some ξ, some η =>
        let g : (Bool × {u : Cube 3 // u ≠ fun _ => false}) →
            (Bool × {u : Cube 3 // u ≠ fun _ => false}) → ℕ:=fun v₁ v₂ =>
          if v₁ = v₂ then 0 else if v₁.1 = v₂.1 then 2
          else if !Bool.xor (Bool.xor (v₁.2.1 0 && v₂.2.1 0) (v₁.2.1 1 && v₂.2.1 1))
            (v₁.2.1 2 && v₂.2.1 2) then 1 else 3
        let pv:=fun (e : {e : {u : Cube 3 // u ≠ fun _ => false} ×
              {u : Cube 3 // u ≠ fun _ => false} × ℝ //
              Bool.xor (Bool.xor (e.1.1 0 && e.2.1.1 0) (e.1.1 1 && e.2.1.1 1))
                (e.1.1 2 && e.2.1.1 2) = false ∧ 0 < e.2.2 ∧ e.2.2 < Real.pi/3}) v =>
          min (e.1.2.2 + (g (false,e.1.1) v : ℝ) * (Real.pi/3))
            (Real.pi/3 - e.1.2.2 + (g (true,e.1.2.1) v : ℝ) * (Real.pi/3))
        let θ : ℝ:=match ξ, η with
          | Sum.inl v₁, Sum.inl v₂ => (g v₁ v₂ : ℝ) * (Real.pi/3)
          | Sum.inl v, Sum.inr e => pv e v
          | Sum.inr e, Sum.inl v => pv e v
          | Sum.inr e₁, Sum.inr e₂ =>
              if e₁.1.1 = e₂.1.1 ∧ e₁.1.2.1 = e₂.1.2.1 then |e₁.1.2.2 - e₂.1.2.2|
              else min (e₂.1.2.2 + pv e₁ (false,e₂.1.1))
                (Real.pi/3 - e₂.1.2.2 + pv e₁ (true,e₂.1.2.1))
        Real.sqrt (p.1.2 ^ 2 + q.1.2 ^ 2 - 2 * p.1.2 * q.1.2 * Real.cos θ)
  dist_self p := by
   rcases p with ⟨⟨o,r⟩, h1, h2⟩;cases o with
   | none => exact h1 rfl
   | some ξ =>
    change sqrt (r ^ 2 + r ^ 2 - 2 * r * r * cos (QO ξ ξ)) = 0
    rw [V2.1 ξ, cos_zero, show r ^ 2 + r ^ 2 - 2 * r * r * 1 = 0 by ring, sqrt_zero]
  dist_comm p q := by
   rcases p with ⟨⟨v,j⟩, hp1, _⟩;rcases q with ⟨⟨z,k⟩, hq1, _⟩
   cases v with
   | none => cases z with | none => exact (hq1 rfl).trans (hp1 rfl).symm | some _ => rfl
   | some ξ => cases z with
    | none => rfl
    | some η =>
    change sqrt (j ^ 2 + k ^ 2 - 2 * j * k * cos (QO ξ η)) = sqrt (k ^ 2 + j ^ 2 - 2 * k * j * cos
     (QO η ξ)); rw [V2.2.1 ξ η]; congr 1; ring
  dist_triangle p q z := by
   have q4 : ∀ w : HeawoodCone, 0 ≤ w.1.2:=fun w => by
    by_cases h : w.1.1 = none
    · rw [w.2.1 h]
    · exact (w.2.2 h).le
   have q5 : ∀ (a b θ : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ a^2+b^2 - 2*a*b*cos θ := fun a b θ ha hb
     => by
    nlinarith only [qO (a - b),v4 θ,mO ha hb]
   have q0 : ∀ (u d y a b c : ℝ), 0 ≤ u → 0 ≤ d → 0 ≤ y → 0 ≤ a → a ≤ pI → 0 ≤ b → b ≤ pI
     → 0 ≤ c → c ≤ pI → c ≤ a + b → sqrt (u ^ 2 + y ^ 2 - 2 * u * y * cos c) ≤ sqrt (u ^ 2 + d
     ^ 2 - 2 * u * d * cos a) +
     sqrt (d ^ 2 + y ^ 2 - 2 * d * y * cos b) := by
    intro u d y a b c q8 q7 q3 ha ha' hb hb' hc hc' qf
    have q9 : ∀ (b' : ℝ), a + b' ≤ pI → 0 ≤ b' → b' ≤ b → c ≤ a + b' → sqrt (u ^ 2 + y ^ 2 - 2
      * u * y * cos c) ≤ sqrt (u ^ 2 + d ^ 2 - 2 * u * d * cos a) +
      sqrt (d ^ 2 + y ^ 2 - 2 * d * y * cos b) := by
     intro b' hab' qh qg hcab';have hcc : cos (a+b') ≤ cos c:=cL hc hab' hcab'
     have hcb : cos b ≤ cos b':=cL qh hb' qg
     let s:=u*cos a - d;let m:=-u*sin a;let n:=d - y*cos b';let g:=-y*sin b'
     have e1 : s ^ 2 + m ^ 2 = u ^ 2 + d ^ 2 - 2 * u * d * cos a:=by
      dsimp only [s, m]; linear_combination u ^ 2 * cQ a
     have e2 : n ^ 2 + g ^ 2 = d ^ 2 + y ^ 2 - 2 * d * y * cos b':=by
      dsimp only [n, g]; linear_combination y ^ 2 * cQ b'
     have e3 : (s + n) ^ 2 + (m + g) ^ 2 = u ^ 2 + y ^ 2 - 2 * u * y * cos (a + b'):=by
      dsimp only [s, m, n, g]; rw [cos_add]; linear_combination u ^ 2 * cQ a + y ^ 2 * cQ b'
     have hcs : s * n + m * g ≤ sqrt (s ^ 2 + m ^ 2) * sqrt (n ^ 2 + g ^ 2):=by
      by_cases hh : s * n + m * g ≤ 0
      · exact hh.trans (by positivity)
      · have hsq : (s * n + m * g) ^ 2 ≤ (sqrt (s ^ 2 + m ^ 2) * sqrt (n ^ 2 + g ^ 2)) ^ 2:=by
         rw [mW,sQ (by positivity),sQ (by positivity)];nlinarith only [qO (s*g - m*n)]
        nlinarith only [hsq,show 0 ≤ sqrt (s ^ 2 + m ^ 2) * sqrt (n ^ 2 + g ^ 2) by
         positivity]
     have qe : sqrt ((s + n) ^ 2 + (m + g) ^ 2) ≤ sqrt (s ^ 2 + m ^ 2) + sqrt (n ^ 2 + g ^ 2):=by
      rw [← sqrt_sq (by positivity : 0 ≤ sqrt _ + sqrt _)]; refine qL ?_
      have s1:=sQ (aD (qO s) (qO m));have s2:=sQ (aD (qO n) (qO g));nlinarith only [hcs,s1,s2]
     calc
      sqrt (u ^ 2 + y ^ 2 - 2 * u * y * cos c)
      ≤ sqrt (u^2+y^2 - 2*u*y*cos (a+b')):=qL
        (by nlinarith only [hcc,mO q8 q3])
      _ = sqrt ((s + n) ^ 2 + (m + g) ^ 2):=by rw [e3]
      _ ≤ sqrt (s ^ 2 + m ^ 2) + sqrt (n ^ 2 + g ^ 2):=qe
      _ ≤ sqrt (u ^ 2 + d ^ 2 - 2 * u * d * cos a) + sqrt (d ^ 2 + y ^ 2 - 2 * d * y * cos b) := by
       rw [e1, e2]; exact add_le_add_right (qL (by nlinarith only [hcb,mO q7 q3])) _
    by_cases qj : a + b ≤ pI
    · exact q9 b qj hb lR qf
    · exact q9 (pI - a) (by linarith) (by linarith) (by linarith) (by linarith)
   have t : ∀ (a b θ : ℝ), 0 ≤ a → 0 ≤ b →
    |a - b| ≤ sqrt (a^2+b^2 - 2*a*b*cos θ):=fun a b θ ha hb => by
    rw [← Real.sqrt_sq_eq_abs];exact qL (by nlinarith only [v4 θ,mO ha hb])
   have q2 : ∀ (a b θ : ℝ), 0 ≤ a → 0 ≤ b → sqrt (a^2+b^2 - 2*a*b*cos θ) ≤ a+b:=fun
     a b θ ha hb => by
    rw [← sqrt_sq (aD ha hb)];exact qL (by nlinarith only [neg_one_le_cos θ,mO ha hb])
   have qc:=q4 p;have qb:=q4 q;have qa:=q4 z
   rcases p with ⟨⟨qd,u⟩, hp1, _⟩;rcases q with ⟨⟨q6,d⟩, hq1, _⟩
   rcases z with ⟨⟨q1,y⟩, hz1, _⟩
   dsimp only [] at qc qb qa;cases qd with
   | none => cases q6 with
    | none => cases q1 <;> (change y ≤ d + y; linarith)
    | some η => cases q1 with
     | none => change y ≤ d+d;have:=hz1 rfl;linarith
     | some ζ =>
      change y ≤ d + sqrt (d ^ 2 + y ^ 2 - 2 * d * y * cos (QO η ζ))
      linarith [neg_le_abs (d - y), t d y (QO η ζ) qb qa]
   | some ξ => cases q6 with
    | none => cases q1 with
     | none => change u ≤ u + y; linarith
     | some ζ =>
      change sqrt (u ^ 2 + y ^ 2 - 2 * u * y * cos (QO ξ ζ)) ≤ u + y; exact q2 u y (QO ξ ζ) qc qa
    | some η => cases q1 with
     | none =>
      change u ≤ sqrt (u ^ 2 + d ^ 2 - 2 * u * d * cos (QO ξ η)) + d
      linarith [le_abs_self (u - d), t u d (QO ξ η) qc qb]
     | some ζ =>
      exact q0 u d y (QO ξ η) (QO η ζ) (QO ξ ζ) qc qb qa (V2.2.2.1 ξ η).1 (V2.2.2.1 ξ η).2 (V2.2.2.1
       η ζ).1 (V2.2.2.1 η ζ).2 (V2.2.2.1 ξ ζ).1 (V2.2.2.1 ξ ζ).2 (V2.2.2.2.2 ξ η ζ)
  eq_of_dist_eq_zero {p q} h := by
   rcases p with ⟨⟨b,j⟩, hp1, hp2⟩;rcases q with ⟨⟨w,k⟩, hq1, hq2⟩
   cases b with
   | none => cases w with
    | none => exact xS (xP rfl ((hp1 rfl).trans (hq1 rfl).symm))
    | some η => exact absurd h (hq2 (J9 η)).ne'
   | some ξ => cases w with
    | none => exact absurd h (hp2 (J9 ξ)).ne'
    | some η =>
     have z : 0 < j:=hp2 (J9 ξ);have v : 0 < k:=hq2 (J9 η)
     change sqrt (j ^ 2 + k ^ 2 - 2 * j * k * cos (QO ξ η)) = 0 at h
     have s : 0 ≤ j ^ 2 + k ^ 2 - 2 * j * k * cos (QO ξ η):=by
      nlinarith only [qO (j - k),v4 (QO ξ η),mP z v]
     have m : j^2+k^2 - 2*j*k*cos (QO ξ η)=0:=(Real.sqrt_eq_zero s).mp h
     have g : 0 ≤ 1 - cos (QO ξ η):=by linarith [v4 (QO ξ η)]
     have n : j=k:=by nlinarith only [m,qO (j - k),mO (mP z v).le g]
     have hc1 : cos (QO ξ η)=1:=by subst n;nlinarith only [m,mP z z]
     have hθ0 : QO ξ η = 0:=by
      by_contra hne;have hb:=V2.2.2.1 ξ η;have c : 0 < QO ξ η := t3 hb.1 (nY hne)
      have q2 : cos (QO ξ η) < cos 0:=Real.cos_lt_cos_of_nonneg_of_le_pi lR hb.2 c
      rw [cos_zero] at q2; linarith
     exact xS (xP (gA Option.some (V2.2.2.2.1 ξ η hθ0)) n)
private def V3 : HeawoodCone := ⟨(none, 0), fun _ => rfl, fun h => absurd rfl h⟩
private def V4 (ξ : QL) {r : ℝ} (hr : 0 < r) : HeawoodCone :=
  ⟨(some ξ,r),fun h => absurd h (J9 ξ),fun _ => hr⟩

instance instNonemptyHeawoodCone : Nonempty HeawoodCone := ⟨V3⟩
private theorem V5 (p : HeawoodCone) : 0 ≤ p.1.2 := by
 by_cases h : p.1.1=none
 · rw [p.2.1 h]
 · exact (p.2.2 h).le
private theorem V6 (p : HeawoodCone) : dist p V3 = p.1.2 := by
 rcases p with ⟨⟨o,r⟩, h1, _⟩;cases o <;> [exact (h1 rfl).symm;rfl]
private theorem V7 (ξ η : QL) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) : dist (V4 ξ h₁) (V4 η h₂) ^ 2
  = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * cos (QO ξ η):=by
 unfold V4;change sqrt (r₁ ^ 2+r₂ ^ 2 - 2*r₁ * r₂ * cos (QO ξ η))^2=_;refine sQ ?_
 have q : 0 ≤ 1 - cos (QO ξ η):=by linarith [v4 (QO ξ η)]
 nlinarith only [qO (r₁ - r₂),mO (mP h₁ h₂).le q]
private noncomputable def V8 (u w : QH) (ho : QI u w = true) (s : ℝ) : QL :=
  if hs : 0 < s ∧ s < pI/3 then inr ⟨(u,w,s),(QP u w).mp ho,hs⟩
  else if s ≤ 0 then inl (false,u) else inl (true,w)
private theorem V9 {u w : QH} (ho : QI u w = true) {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Set.Icc 0 (pI / 3))
  (h₂ : s₂ ∈ Set.Icc 0 (pI / 3)) : QO (V8 u w ho s₁) (V8 u w ho s₂) = |s₁ - s₂| := by
 have hpi:=pP;have j : QM (false,u) (true,w)=1:=by simp [QM,ho]
 unfold V8
 by_cases g1 : 0 < s₁ ∧ s₁ < pI/3 <;> by_cases g2 : 0 < s₂ ∧ s₂ < pI/3
 · rw [fD g1,fD g2];simp [QO]
 · rw [fD g1,gD g2];split_ifs with hle
   · have : s₂ = 0:=by linarith [h₂.1]
     subst this; dsimp only [QO]; unfold QN; rw [QS, QT (true,w), j, bZ, aP g1.1]
     exact (mN (by push_cast; linarith [g1.2])).trans (by push_cast; ring)
   · have : s₂ = pI/3:=by
      have : ¬(s₂ < pI/3):=fun k => g2 ⟨by linarith,k⟩;linarith [h₂.2]
     subst this; dsimp only [QO]; unfold QN; rw [QS, j, aM (by linarith [g1.2])]
     exact (mK (by push_cast; linarith [g1.1])).trans (by push_cast; ring)
 · rw [gD g1,fD g2];split_ifs with hle
   · have : s₁ = 0:=by linarith [h₁.1]
     subst this; dsimp only [QO]; unfold QN; rw [QS, QT (true,w), j, zB, aK, aP g2.1]
     exact (mN (by push_cast; linarith [g2.2])).trans (by push_cast; ring)
   · have : s₁ = pI/3:=by
      have : ¬(s₁ < pI/3):=fun k => g1 ⟨by linarith,k⟩;linarith [h₁.2]
     subst this; dsimp only [QO]; unfold QN; rw [QS, j, aP (by linarith [g2.2])]
     exact (mK (by push_cast; linarith [g2.1])).trans (by push_cast; ring)
 · rw [gD g1,gD g2];split_ifs with l1 l2 l2
   · have a : s₁ = 0:=by linarith [h₁.1]
     have b : s₂ = 0:=by linarith [h₂.1]
     simp [a, b, QO, QS]
   · have a : s₁ = 0:=by linarith [h₁.1]
     have b : s₂ = pI/3:=by
      have : ¬(s₂ < pI/3):=fun k => g2 ⟨by linarith,k⟩;linarith [h₂.2]
     rw [a, b]; dsimp only [QO]; rw [j, zB, aK, aP (by positivity)]; push_cast; ring
   · have a : s₁ = pI/3:=by
      have : ¬(s₁ < pI/3):=fun k => g1 ⟨by linarith,k⟩;linarith [h₁.2]
     have b : s₂ = 0:=by linarith [h₂.1]
     rw [a, b]; dsimp only [QO]; rw [QT, j, bZ, aP (by positivity)]; push_cast; ring
   · have a : s₁ = pI/3:=by
      have : ¬(s₁ < pI/3):=fun k => g1 ⟨by linarith,k⟩;linarith [h₁.2]
     have b : s₂ = pI/3:=by
      have : ¬(s₂ < pI/3):=fun k => g2 ⟨by linarith,k⟩;linarith [h₂.2]
     simp [a, b, QO, QS]

instance instCompleteSpaceHeawoodCone : CompleteSpace HeawoodCone := by
 refine Metric.complete_of_cauchySeq_tendsto fun p hp => ?_
 have qk : CauchySeq (fun n => (p n).1.2):=by
  rw [rC] at hp ⊢;intro ε hε;obtain ⟨N,hN⟩:=hp ε hε;refine ⟨N,fun m hm n hn => ?_⟩
  have t1:=dT (p m) (p n) V3;have t2:=dT (p n) (p m) V3
  rw [V6,V6] at t1 t2;rw [dC (p n) (p m)] at t2
  rw [Real.dist_eq,abs_lt];constructor <;> linarith [hN m hm n hn]
 obtain ⟨r,hr⟩:=cauchySeq_tendsto_of_complete qk
 have qs : 0 ≤ r:=ge_of_tendsto' hr fun n => V5 (p n);rcases eL qs with rfl | z
 · refine ⟨V3,rD.mpr fun ε hε => ?_⟩
   obtain ⟨N,hN⟩:=rD.mp hr ε hε;refine ⟨N,fun n hn => ?_⟩;rw [V6]
   have:=hN n hn;rw [Real.dist_eq,bZ,aG (V5 _)] at this;exact this
 · obtain ⟨q0,qw⟩:=rD.mp hr (r/2) (half_pos z)
   have qn : ∀ n ≥ q0, r/2 < (p n).1.2:=fun n hn => by
    have:=qw n hn;rw [Real.dist_eq,abs_lt] at this;linarith
   have q3 : ∀ (n : ℕ) (hn : n ≥ q0), ∃ ξ : QL, p n=V4 ξ (lt_trans (half_pos z) (qn n hn)):=fun
     n hn => by
     rcases qa : (p n).1.1 with _ | ξ
     · linarith [(p n).2.1 qa, qn n hn]
     · exact ⟨ξ, xS (xP qa rfl)⟩
   let q : ℕ → QL:=fun n =>
    if hn : n ≥ q0 then Classical.choose (q3 n hn)
    else inl (false, ⟨fun _ => true, fun h => Bool.noConfusion (gF h 0)⟩)
   have hξ_cau : ∀ c > 0, ∃ N ≥ q0, ∀ m ≥ N, ∀ n ≥ N, QO (q m) (q n) < c:=by
    intro c hδ;let δ':=min c pI;have hδ'_pos : 0 < δ':=lt_min hδ pP
    have qx : 0 < 1 - cos δ':=by
     have:=Real.cos_lt_cos_of_nonneg_of_le_pi lR (rM _ _) hδ'_pos;rw [cos_zero] at this;linarith
    let η := sqrt ((r^2/2)*(1 - cos δ'));have hη : 0 < η := qP.mpr (by positivity)
    obtain ⟨q2,g⟩:=rC.mp hp η hη;refine ⟨max q0 q2,lX _ _,fun m hm n hn => ?_⟩
    have qz:=le_of_max_le_left hm;have qb:=le_of_max_le_left hn
    have hd : dist (p m) (p n) < η := g m (x2 hm) n (x2 hn)
    have kg : dist (p m) (p n) ^ 2 < (r ^ 2/2) * (1 - cos δ'):=by
     have:=pow_lt_pow_left₀ hd dO (by norm_num : 2 ≠ 0);rwa [sQ (by positivity)] at this
    have kq : p m = V4 (q m) (lt_trans (half_pos z) (qn m qz)):=by
     simpa only [q, fD qz] using cX (q3 m qz)
    have kc : p n = V4 (q n) (lt_trans (half_pos z) (qn n qb)):=by
     simpa only [q, fD qb] using cX (q3 n qb)
    rw [kq,kc,V7] at kg;have hrm:=qn m qz;have hrn:=qn n qb
    have kf : 0 ≤ 1 - cos (QO (q m) (q n)):=by linarith [v4 (QO (q m) (q n))]
    have kj : (r ^ 2/2) * (1 - cos (QO (q m) (q n))) ≤ (p m).1.2 ^ 2 + (p n).1.2 ^ 2 -
      2 * (p m).1.2 * (p n).1.2 * cos (QO (q m) (q n)) := by
     have hm' : r^2/4 ≤ (p m).1.2*(p n).1.2:=by nlinarith only [hrm,hrn,z]
     nlinarith only [qO ((p m).1.2 - (p n).1.2),mR hm' kf]
    have k0 : cos δ' < cos (QO (q m) (q n)):=by nlinarith only [kg,kj,z]
    by_contra hge;have hδ'_le : δ' ≤ QO (q m) (q n):=(lM _ _).trans (t4 hge)
    linarith [cL hδ'_pos.le (V2.2.2.1 _ _).2 hδ'_le]
   have hξ_lim : ∃ ξ : QL, ∀ c > 0, ∃ N ≥ q0, ∀ n ≥ N, QO (q n) ξ < c:=by
    by_cases qo : ∀ (c : ℝ), 0 < c → ∀ (N : ℕ), N ≥ q0 → ∃ n ≥ N, ∃ v : QJ, q n = inl v
    · have ql : 0 < pI/6:=by linarith [pP]
      obtain ⟨q2,g,qg⟩:=hξ_cau (pI/6) ql
      obtain ⟨ka,qt,v,hv⟩:=qo (pI/6) ql q2 g;refine ⟨inl v,fun c hδ => ?_⟩
      have hmδ : 0 < min (c/2) (pI/6):=lt_min (half_pos hδ) ql
      obtain ⟨t,qf,qr⟩:=hξ_cau (min (c/2) (pI/6)) hmδ
      obtain ⟨q6,q4,q8,q9⟩:=qo _ hmδ (max q2 t) (M2 g (lX _ _))
      have kd : QO (inl v) (inl q8) < pI/6:=by
       rw [← hv, ← q9]; exact qg ka qt q6 (le_of_max_le_left q4)
      have kn : v = q8:=by
       dsimp only [QO] at kd; have : QM v q8 = 0:=by
        by_contra hne;have : (1:ℝ) ≤ QM v q8:=nO.mpr (by omega);nlinarith only [kd,this,pP]
       exact QV.mp this
      subst kn; refine ⟨max q2 t, M2 g (lX _ _), fun n hn => ?_⟩; rw [← q9]
      exact lt_of_lt_of_le (qr n (x2 hn) q6 (x2 q4))
       (by linarith [lM (c/2) (Real.pi/6)])
    · have kt : ∃ N_v ≥ q0, ∀ n ≥ N_v, ∀ v : QJ, q n ≠ inl v:=by
       by_contra hall; apply qo; intro _ _ N hN
       by_contra hno; exact hall ⟨N, hN, fun n hn v hv => hno ⟨n, hn, v, hv⟩⟩
      obtain ⟨N_v,km,qu⟩:=kt;have qd : ∀ n ≥ N_v, ∃ e : QK, q n=inr e:=fun n hn => by
       cases h : q n with
       | inl v => exact absurd h (qu n hn v)
       | inr e => exact ⟨e, rfl⟩
      by_cases qe : ∃ v : QJ, ∀ c > 0, ∀ N ≥ N_v, ∃ n ≥ N, QO (q n) (inl v) < c
      · obtain ⟨v,hv⟩:=qe;refine ⟨inl v,fun c hδ => ?_⟩
        obtain ⟨t,qf,qr⟩:=hξ_cau (c/2) (half_pos hδ)
        obtain ⟨q6,q4,hd1⟩:=hv (c/2) (half_pos hδ) (max N_v t) (lX _ _)
        refine ⟨max N_v t, M2 km (lX _ _), fun n hn => ?_⟩
        have ht:=V2.2.2.2.2 (q n) (q q6) (inl v);linarith [qr n (x2 hn) q6 (x2 q4)]
      · have y : ∀ v : QJ, ∃ c > 0, ∃ N ≥ N_v, ∀ n ≥ N, c ≤ QO (q n) (inl v):=fun v => by
         by_contra hc; apply qe; refine ⟨v, fun c hδ N hN => ?_⟩
         by_contra hno; exact hc ⟨c, hδ, N, hN, fun n hn => t4 fun h => hno ⟨n, hn, h⟩⟩
        have q5 : (univ : Finset QJ).Nonempty:=⟨(false, ⟨fun _ => true, fun h => Bool.noConfusion
          (gF h 0)⟩), mV _⟩;let qy:=univ.inf' q5 fun v => Classical.choose (y v)
        have hδv : 0 < qy:=(Finset.lt_inf'_iff q5).mpr fun v _ => (cX (y v)).1
        let Nv':=univ.sup' q5 fun v =>
         Classical.choose (cX (y v)).2
        obtain ⟨t,qf,qr⟩:=hξ_cau (min qy (pI/6)) (lt_min hδv (by linarith [pP]))
        let M:=max Nv' t;have ke : M ≥ N_v:=M2 (cX
          (cX (y q5.choose)).2).1 (M2 (Finset.le_sup' (fun v =>
          Classical.choose (cX (y v)).2) (mV _)) (lX _ _))
        obtain ⟨u,qc⟩:=qd M ke
        have w : ∀ n ≥ M, ∃ e : QK, q n=inr e ∧ e.1.1=u.1.1 ∧ e.1.2.1=u.1.2.1:=fun n hn =>
          by
         obtain ⟨e,he⟩:=qd n (M2 ke hn);refine ⟨e,he,?_⟩;by_contra hdiff
         have hd : QO (inr e) (inr u) < qy:=by
          rw [← he, ← qc]; exact lt_of_lt_of_le (qr n (x2 hn) M (rX _ _)) (lM _ _)
         rcases (V1 (inr e) (inr u) fun _ _ a b => by cases a; cases b; exact hdiff).2 with hp | ⟨v,
           hv⟩
         · have hd' : QO (inr e) (inr u) < pI/6:=by
            rw [← he, ← qc]; exact lt_of_lt_of_le (qr n (x2 hn) M (rX _
             _)) (rM _ _)
           linarith [pP]
         · have kl : qy ≤ QO (inr e) (inl v):=by
            rw [← he]; refine (Finset.inf'_le _ (mV v)).trans ?_; exact (cX
             (cX (y v)).2).2 n (M2 (Finset.le_sup' (fun v =>
             Classical.choose (cX (y v)).2) (mV v)) (le_of_max_le_left hn))
           linarith [(V2.2.2.1 (inl v) (inr u)).1]
        let q1 : ℕ → ℝ:=fun n =>
         if hn : n ≥ M then (Classical.choose (w n hn)).1.2.2 else u.1.2.2
        have qh : CauchySeq q1:=rC.mpr fun ε hε => by
         obtain ⟨qq,_,kp⟩:=hξ_cau ε hε;refine ⟨max M qq,fun m hm n hn => ?_⟩
         have kk:=le_of_max_le_left hm;have qm:=le_of_max_le_left hn
         have pm:=cX (w m kk);have pn:=cX (w n qm);have hd:=kp m (x2 hm) n (x2 hn)
         rw [pm.1, pn.1] at hd; dsimp only [QO] at hd
         rw [iP ⟨pm.2.1.trans pn.2.1.symm, pm.2.2.trans pn.2.2.symm⟩] at hd
         simpa only [q1, fD kk, fD qm, Real.dist_eq] using hd
        obtain ⟨s,hs⟩:=cauchySeq_tendsto_of_complete qh
        have qj : s ∈ Set.Icc 0 (pI/3):=by
         refine ⟨ge_of_tendsto hs (Filter.eventually_atTop.mpr ⟨M,fun n hn => ?_⟩), le_of_tendsto
          hs (Filter.eventually_atTop.mpr ⟨M,fun n hn => ?_⟩)⟩
         · simp only [q1, fD hn]; exact (Classical.choose (w n hn)).2.2.1.le
         · simp only [q1, fD hn]; exact (Classical.choose (w n hn)).2.2.2.le
        have q7 : QI u.1.1 u.1.2.1=true:=(QP _ _).mpr u.2.1
        refine ⟨V8 u.1.1 u.1.2.1 q7 s,fun c hδ => ?_⟩;obtain ⟨qq,qv⟩:=rD.mp hs c hδ
        refine ⟨max M qq, M2 (M2 km ke) (lX _ _), fun n hn => ?_⟩
        have qm:=le_of_max_le_left hn;set en:=Classical.choose (w n qm)
        obtain ⟨ku,hu,hw⟩:=cX (w n qm)
        have qp : inr en = V8 u.1.1 u.1.2.1 q7 (q1 n):=by
         have ko : q1 n=en.1.2.2:=fD qm;rw [ko];unfold V8;rw [fD en.2.2]
         exact gA inr (xS (xP hu (xP hw rfl)))
        rw [ku, qp, V9 q7 (by simp only [q1,fD qm]; exact ⟨en.2.2.1.le,en.2.2.2.le⟩) qj]
        simpa [Real.dist_eq] using qv n (x2 hn)
   obtain ⟨ξ,hξ⟩:=hξ_lim;refine ⟨V4 ξ z,rD.mpr fun ε hε => ?_⟩
   let η := min (r/2) (ε / 2);have hη : 0 < η := lt_min (half_pos z) (half_pos hε)
   obtain ⟨q2,g⟩:=rD.mp hr η hη
   obtain ⟨c,hδ,hcos_δ⟩:=Metric.continuousAt_iff.mp (continuous_cos.continuousAt (x:=0)) (ε ^
     2/(8*r^2)) (by positivity);obtain ⟨t,_,hN₂'⟩:=hξ c hδ
   refine ⟨max q0 (max q2 t),fun n hn => ?_⟩;have qb:=le_of_max_le_left hn
   have ks:=le_of_max_le_left (x2 hn);have kr:=x2 (x2 hn)
   have kc : p n=V4 (q n) (lt_trans (half_pos z) (qn n qb)):=by
    simpa only [q, fD qb] using cX (q3 n qb)
   have kh : |(p n).1.2 - r| < η := by simpa [Real.dist_eq] using g n ks
   have hθd : QO (q n) ξ < c:=hN₂' n kr
   have qx : 1 - cos (QO (q n) ξ) < ε ^ 2/(8*r^2):=by
    have hc : dist (cos (QO (q n) ξ)) (cos 0) < ε ^ 2/(8*r^2):=hcos_δ
      (by rw [Real.dist_eq, bZ, aG (V2.2.2.1 _ _).1]; exact hθd)
    rw [cos_zero, Real.dist_eq, abs_lt] at hc; linarith
   have kb : (p n).1.2 < 2*r:=by rw [abs_lt] at kh;linarith [lM (r/2) (ε / 2)]
   have kg : dist (p n) (V4 ξ z)^2 < ε ^ 2:=by
    rw [kc, V7]; have t1 : ((p n).1.2 - r) ^ 2 < (ε / 2) ^ 2:=by
     have hlt : |(p n).1.2 - r| < ε / 2:=lt_of_lt_of_le kh (rM _ _)
     nlinarith only [hlt,hε,qA ((p n).1.2 - r),aO ((p n).1.2 - r)]
    have t2 : 2 * (p n).1.2 * r * (1 - cos (QO (q n) ξ)) ≤ ε ^ 2/2:=by
     have h1 : 2 * (p n).1.2 * r * (1 - cos (QO (q n) ξ)) ≤ 4 * r ^ 2 * (1 - cos (QO (q n) ξ)) :=
       mR (by nlinarith only [kb,z]) (by linarith [v4 (QO (q n) ξ)])
     have h2 : 4 * r ^ 2 * (1 - cos (QO (q n) ξ)) ≤ 4 * r ^ 2 * (ε ^ 2 / (8 * r ^ 2)) :=
      mL qx.le (by positivity)
     have h3 : 4*r^2*(ε ^ 2/(8*r^2)) = ε ^ 2/2:=by field_simp [z.ne'];ring
     linarith
    nlinarith only [t1, t2, hε]
   have hdn : 0 ≤ dist (p n) (V4 ξ z):=dO;nlinarith only [kg,hdn,hε]
private def Va (α : ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 α,0 ≤ g t ∧ g t ≤ pI) ∧
  (∀ s ∈ Set.Icc 0 α,∀ t ∈ Set.Icc 0 α,|g s - g t| ≤ |s - t|) ∧
  ∀ u ∈ Set.Icc 0 α, g u < pI → ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ α ∧ a ≤ u ∧ u ≤ b ∧
      (a = 0 ∨ g a = pI) ∧ (b = α ∨ g b = pI) ∧
      ∀ t ∈ Set.Icc a b, g t = g c + |t - c|
private theorem Vb {α : ℝ} (hα0 : 0 < α) (hα1 : α < pI) {g : ℝ → ℝ} (hg : Va α g) {u : ℝ} (hu :
  u ∈ Set.Icc 0 α) : sin (α - u)*cos (g 0)+sin u*cos (g α) ≤ sin α * cos (g u):=by
 rcases hg with ⟨k,v,hv⟩
 have q3 : (0:ℝ) ∈ Set.Icc 0 α := ⟨lR,hα0.le⟩;have hαI : α ∈ Set.Icc 0 α := ⟨hα0.le,lR⟩
 have j : ∀ (A B U g0 gB gU : ℝ), 0 ≤ A → A ≤ U → U ≤ B → 0 < B - A → B < pI → pI - A ≤ g0
   → g0 ≤ pI → pI - (B - A) ≤ gB → gB ≤ pI → -sin (B - U)+sin (U - A)*cos gB ≤
   sin (B - A)*cos gU →
  sin (B - U)*cos g0+sin U*cos gB ≤ sin B*cos gU:=by
  intro A B U g0 gB gU hA0 hAU hUB hBA qh qf qe qd qc q9;have qz : cos g0 ≤ -cos A:=by
   have:=cL (by linarith) qe qf;rwa [cB] at this
  have hcB : cos gB+cos (B - A) ≤ 0:=by
   have:=cL (by linarith) qc qd;rw [cB] at this;linarith
  have qa : 0 < sin (B - A):=sP hBA (by linarith);have qv : 0 < sin B:=sP (by linarith) qh
  have q4 : 0 ≤ sin (B - U):=sG (by linarith) (by linarith)
  have qw : 0 ≤ sin A:=sG hA0 (by linarith)
  have qy : sin B*(-sin (B - U)+sin (U - A)*cos gB) - sin (B - A)*(-sin (B - U)*cos A +
    sin U * cos gB) =
   -sin A*sin (B - U)*(cos gB+cos (B - A)):=by
   set x:=B - A;set y:=U - A;rw [show B - U=x - y by dsimp [x,y];ring, show B=x+A
    by dsimp [x]; ring, show U = y + A by dsimp [y]; ring]; simp only [sin_add, sin_sub]; ring
  have qb : sin (B - A)*(-sin (B - U)*cos A+sin U*cos gB) ≤ sin (B - A)*(sin B*cos gU):=by
   have h1:=mL q9 qv.le
   have h2 : 0 ≤ -sin A*sin (B - U)*(cos gB+cos (B - A)):=by nlinarith only [hcB,mO qw q4]
   linarith
  have qk:=mF2 qb qa;linarith [mL qz q4]
 rcases eL (k u hu).2 with q2 | q8
 · have h1 : pI - u ≤ g 0:=by
    have:=(B7.mp (v u hu 0 q3)).2;rw [q2,bZ,aG hu.1] at this;linarith
   have h2 : pI - (α - u) ≤ g α:=by
    have:=(B7.mp (v u hu α hαI)).2;rw [q2, aN (by linarith [hu.2])] at this;linarith
   have c1 : cos (g 0) ≤ -cos u:=by
    have:=cL (by linarith [hu.2]) (k 0 q3).2 h1;rwa [cB] at this
   have c2 : cos (g α) ≤ -cos (α - u):=by
    have:=cL (by linarith [hu.1]) (k α hαI).2 h2;rwa [cB] at this
   have s1 : 0 ≤ sin (α - u):=sG (by linarith [hu.2])
     (by linarith [hu.1])
   have s2 : 0 ≤ sin u:=sG hu.1 (by linarith [hu.2])
   have qu : sin α = sin (α - u)*cos u+cos (α - u)*sin u:=by
    conv_lhs => rw [show α = (α - u) + u by ring]
    exact sin_add _ _
   rw [q2,cos_pi];linarith only [qu,mL c1 s1,mL c2 s2]
 · obtain ⟨a,b,c,qg,hac,hcb,hbα,qp,qj,qr,qo,d⟩:=hv u hu q8;have q0 : 0 < b - a:=by
    by_contra hle;have k0 : a=b:=by linarith
    have : a=u:=by linarith
    rcases qr with rfl | n
    · rcases qo with hb0 | m
      · linarith
      · rw [← k0, this] at m; linarith
    · rw [this] at n; linarith
   have z : sin (b - u)*cos (g a)+sin (u - a)*cos (g b) ≤ sin (b - a) * cos (g u):=by
    have q1 : ∀ (q r s p : ℝ), 0 ≤ q → q < pI → 0 ≤ r → 0 ≤ s → 0 ≤ p → r + s + p < pI →
      sin p * cos (q + r) + sin (r + s) * cos (q + s + p) ≤
      sin (r + s + p) * cos (q + s) := by
     intro q r s p hh0 hh1 hr hs hp qt
     have qy : sin (r + s + p) * cos (q + s) - (sin p * cos (q + r) + sin (r + s) * cos (q + s + p))
       =
      2 * sin p * sin q * sin r := by
      have h1 : sin (r + s + p) * cos (q + s) -
       sin (r + s) * cos (q + s + p) = sin p * cos (q - r) := by
       rw [show q + s + p = (q + s) + p by ring, sin_add (r + s) p, cos_add (q + s) p, show q - r =
        (q + s) - (r + s) by ring, cos_sub (q + s) (r + s)]; ring
      have h2 : cos (q - r) - cos (q+r)=2*sin q*sin r:=by rw [cos_sub,cos_add];ring
      linear_combination h1 + sin p * h2
     have sp : 0 ≤ sin p:=sG hp (by linarith);have sh : 0 ≤ sin q:=sG hh0 hh1.le
     have sr : 0 ≤ sin r:=sG hr (by linarith)
     linarith [mO (mO (by positivity : 0 ≤ 2 * sin p) sh) sr]
    have qn : c ∈ Set.Icc 0 α := ⟨by linarith, by linarith⟩; have ql : g a = g c + (c - a):=by
     rw [d a ⟨lR, by linarith⟩, aN (by linarith)]; ring
    have q7 : g b=g c+(b - c):=by rw [d b ⟨by linarith,lR⟩,aG (by linarith)]
    have q5:=d u ⟨qp,qj⟩;have w : g c < pI:=by linarith [aO (u - c)]
    rcases lT c u with hcu | huc
    · rw [aG (by linarith)] at q5;have:=q1 (g c) (c - a) (u - c) (b - u) (k c qn).1 w
       (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show c - a + (u - c) + (b - u) = b - a by ring, show c - a + (u - c) = u - a by ring, show
       g c + (u - c) + (b - u) = g c + (b - c) by ring] at this; rwa [ql, q7, q5]
    · rw [aN (by linarith)] at q5;have:=q1 (g c) (b - c) (c - u) (u - a) (k c qn).1 w
       (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show b - c + (c - u) + (u - a) = b - a by ring, show b - c + (c - u) = b - u by ring, show
        g c + (c - u) + (u - a) = g c + (c - a) by ring] at this
      rw [show -(u - c) = c - u by ring] at q5; rw [ql, q7, q5]; linarith
   have qs : sin (b - u)*cos (g 0)+sin u*cos (g b) ≤ sin b * cos (g u):=by
    rcases qr with rfl | n
    · simpa using z
    · have qq : a ∈ Set.Icc 0 α := ⟨qg,by linarith⟩
      have q6 : b ∈ Set.Icc 0 α := ⟨by linarith, hbα⟩; have qm : pI - a ≤ g 0:=by
       have:=(B7.mp (v a qq 0 q3)).2;rw [n,bZ,aG qg] at this;linarith
      have q7 : pI - (b - a) ≤ g b:=by
       have:=(B7.mp (v a qq b q6)).2;rw [n,aN (by linarith)] at this;linarith
      rw [n, cos_pi] at z; exact j a b u (g 0) (g b) (g u) qg qp qj q0 (by linarith) qm (k 0 q3).2
       q7 (k b q6).2 (by linarith)
   rcases qo with rfl | m
   · exact qs
   · have q6 : b ∈ Set.Icc 0 α := ⟨by linarith,hbα⟩;have hgα : pI - (α - b) ≤ g α:=by
      have:=(B7.mp (v b q6 α hαI)).2;rw [m,aN (by linarith)] at this;linarith
     have qm : pI - b ≤ g 0:=by
      have:=(B7.mp (v b q6 0 q3)).2;rw [m,bZ,aG (by linarith)] at this;linarith
     rw [m, cos_pi] at qs
     have qx : -sin (α - (α - u))+sin (α - u - (α - b))*cos (g 0) ≤
       sin (α - (α - b))*cos (g u):=by
      rw [show α - (α - u)=u by ring,show α - u - (α - b)=b - u by ring,
       show α - (α - b)=b by ring];linarith
     have:=j (α - b) α (α - u) (g α) (g 0) (g u) (by linarith) (by linarith) (by linarith)
       (by linarith) hα1 hgα (k α hαI).2 (by rwa [show α - (α - b) = b by ring]) (k 0 q3).2 qx
     rw [show α - (α - u) = u by ring] at this; linarith
private theorem Vc {α : ℝ} (_hα : 0 ≤ α) {g : ℝ → ℝ} (hg : Va α g) : Va α (fun t => g (α - t)) := by
 have q : ∀ {t}, t ∈ Set.Icc 0 α → α - t ∈ Set.Icc 0 α := fun ht => ⟨by linarith [ht.2],
  by linarith [ht.1]⟩;refine ⟨fun t ht => hg.1 _ (q ht),fun s hs t ht => ?_,fun u hu hlt => ?_⟩
 · refine (hg.2.1 _ (q hs) _ (q ht)).trans (t5 ?_);rw [show α - s - (α - t)=-(s - t) by ring,aK]
 · obtain ⟨a,b,c,ha0,hac,hcb,hbα,hau,hub,v,z,hf⟩:=hg.2.2 _ (q hu) hlt
   refine ⟨α - b, α - a, α - c, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith,
    z.imp (fun h => by linarith) (fun h => by simpa [bC] using h),
    v.imp (fun h => by linarith) (fun h => by simpa [bC] using h), fun t ht => ?_⟩
   have h1:=hf (α - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩;dsimp only [] at h1 ⊢
   rw [bC,show t - (α - c)=-(α - t - c) by ring,aK];exact h1
private theorem Vd {α m : ℝ} (hm0 : 0 < m) (hmα : m < α) {g : ℝ → ℝ} (h₁ : Va m g) (h₂ : Va (α - m)
  (fun t => g (m + t))) (hnopeak : g m < pI → ¬((∃ δ > 0, δ ≤ m ∧ ∀ t ∈ Set.Icc 0 δ, g (m - t)
  = g m - t) ∧ (∃ δ > 0, δ ≤ α - m ∧ ∀ t ∈ Set.Icc 0 δ, g (m + t) = g m - t))) : Va α g:=by
 have qd : ∀ t ∈ Set.Icc 0 α, 0 ≤ g t ∧ g t ≤ pI:=fun t ht => by
  by_cases h : t ≤ m
  · exact h₁.1 t ⟨ht.1,h⟩
  · simpa using h₂.1 (t - m) ⟨by linarith,by linarith [ht.2]⟩
 have q9 : ∀ s ∈ Set.Icc 0 α, ∀ t ∈ Set.Icc 0 α, |g s - g t| ≤ |s - t| := by
  have p : ∀ s t, 0 ≤ s → s ≤ t → t ≤ α → |g s - g t| ≤ t - s:=fun s t hs hst ht => by
   by_cases ql : t ≤ m
   · simpa [aN (by linarith : s - t ≤ 0)] using h₁.2.1 s ⟨hs,by linarith⟩ t
      ⟨by linarith, ql⟩
   · by_cases hsm : m ≤ s
     · have:=h₂.2.1 (s - m) ⟨by linarith,by linarith⟩ (t - m) ⟨by linarith,by linarith⟩
       simpa [show m + (s - m) = s by ring, show m + (t - m) = t by ring, show s - m - (t - m) = s -
        t by ring, aN (by linarith : s - t ≤ 0)] using this
     · have l1:=h₁.2.1 s ⟨hs,by linarith⟩ m ⟨hm0.le,lR⟩
       have l2:=h₂.2.1 0 ⟨lR,by linarith⟩ (t - m) ⟨by linarith,by linarith⟩
       have l1' : |g s - g m| ≤ m - s:=by simpa [aN (by linarith : s - m ≤ 0)] using l1
       have l2' : |g m - g t| ≤ t - m:=by
        simpa [show m + (t - m) = t by ring, aN (by linarith : m - t ≤ 0)] using l2
       linarith [abs_sub_le (g s) (g m) (g t)]
  intro s hs t ht;rcases lT s t with h | h
  · rw [show |s - t| = t - s by rw [aN (by linarith)];ring];exact p s t hs.1 h ht.2
  · rw [M5,aG (by linarith : 0 ≤ s - t)];exact p t s ht.1 h hs.2
 have j : ∀ (α' m' : ℝ) (g' : ℝ → ℝ), 0 < m' → m' < α' → Va m' g' → Va (α' - m') (fun t => g' (m' +
   t)) → (g' m' < pI → ¬((∃ δ > 0, δ ≤ m' ∧ ∀ t ∈ Set.Icc 0 δ, g' (m' - t)=g' m' - t) ∧ (∃ δ
   > 0, δ ≤ α' - m' ∧ ∀ t ∈ Set.Icc 0 δ, g' (m'+t)=g' m' - t))) → ∀ u ∈ Set.Icc 0 m', g' u <
   pI → ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ α' ∧ a ≤ u ∧ u ≤ b ∧ (a=0 ∨ g' a=pI)
   ∧ (b = α' ∨ g' b=pI) ∧ ∀ t ∈ Set.Icc a b, g' t = g' c + |t - c| := by
  intro α' m' g' hm0' hmα' k1 k2 hnp u hu hlt
  obtain ⟨a,b,c,q5,qf,qa,hbm,q4,qj,q1,qe,n⟩:=k1.2.2 u hu hlt
  by_cases y : g' b=pI
  · exact ⟨a,b,c,q5,qf,qa,by linarith,q4,qj,q1,Or.inr y,n⟩
  · have d : b=m':=qe.resolve_right y;subst d
    have k : g' b < pI:=t3 (k1.1 b ⟨hm0'.le,lR⟩).2 y;obtain ⟨qh, q2, q, qs,
     qg, qq, hb2, qr, q6, _, q0, q3⟩:=k2.2.2 0 ⟨lR,by linarith⟩ (by simpa using k)
    have qt : qh=0:=by linarith
    subst qt; have qo : g' b = g' (b + q) + q:=by
     simpa [aN (by linarith : -q ≤ 0)] using q3 0 ⟨lR, q6⟩
    rcases eL qa with w | qp
    · subst w; refine ⟨a, c + q2, c + q, q5, by linarith, by linarith, by linarith, q4, by linarith,
       q1, q0.imp (fun h => by linarith) id, fun t ht => ?_⟩
      by_cases q7 : t ≤ c
      · rw [n t ⟨ht.1, q7⟩, qo, aN (by linarith : t - c ≤ 0), aN
         (by linarith : t - (c + q) ≤ 0)]; ring
      · have:=q3 (t - c) ⟨by linarith,by linarith [ht.2]⟩
        simpa [show c + (t - c) = t by ring, show t - c - q = t - (c + q) by ring] using this
    · have qb : q = 0:=by
       by_contra hne;have qc : 0 < q:=t3 qg (nY hne);refine hnp k ⟨⟨b - c,
        by linarith, by linarith, fun t ht => ?_⟩, ⟨q, qc, by linarith, fun t ht => ?_⟩⟩
       · have h1:=n (b - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
         have h2:=n b ⟨by linarith,lR⟩;rw [aG (by linarith [ht.2])] at h1
         rw [aG (by linarith)] at h2; linarith
       · have h1:=q3 t ⟨ht.1,by linarith [ht.2]⟩;rw [aN (by linarith [ht.2])] at h1;linarith
      subst qb; refine ⟨a, b + q2, c, q5, qf, by linarith, by linarith, q4, by linarith, q1, q0.imp
       (fun h => by linarith) id, fun t ht => ?_⟩
      by_cases q7 : t ≤ b
      · exact n t ⟨ht.1, q7⟩
      · have h1:=q3 (t - b) ⟨by linarith,by linarith [ht.2]⟩
        have h2:=n b ⟨by linarith,lR⟩;simp only [aZ2, show b+(t - b)=t by ring,
          bZ, aG (by linarith : 0 ≤ t - b)] at h1
        rw [aG (by linarith)] at h2; rw [h1, h2, aG (by linarith)]; ring
 refine ⟨qd,q9,fun u hu hlt => ?_⟩
 by_cases qk : u ≤ m
 · exact j α m g hm0 hmα h₁ h₂ hnopeak u ⟨hu.1,qk⟩ hlt
 · have qn : Va (α - m) (fun t => g (α - t)):=by
    have:=Vc (by linarith) h₂
    convert this using 1; ext t; congr 1; ring
   have qm : Va m (fun t => g (α - (α - m+t))):=by
    have:=Vc hm0.le h₁
    convert this using 1; ext t; congr 1; ring
   have q8 : g (α - (α - m)) < pI → ¬((∃ δ > 0, δ ≤ α - m ∧ ∀ t ∈ Set.Icc 0 δ, g (α - (α - m -
     t)) = g (α - (α - m)) - t) ∧ (∃ δ > 0, δ ≤ α - (α - m) ∧
      ∀ t ∈ Set.Icc 0 δ, g (α - (α - m + t)) = g (α - (α - m)) - t)) := by
    rw [show α - (α - m) = m by ring]; intro k ⟨p1, p2⟩; refine hnopeak k ⟨?_, ?_⟩
    · rcases p2 with ⟨δ, h1, h2, h3⟩
      exact ⟨δ, h1, h2, fun t ht => by simpa [show α - (α - m + t) = m - t by ring] using h3 t ht⟩
    · rcases p1 with ⟨δ, h1, h2, h3⟩
      exact ⟨δ, h1, h2, fun t ht => by simpa [show α - (α - m - t) = m + t by ring] using h3 t ht⟩
   obtain ⟨a,b,c,q5,qf,qa,hbα,q4,qj,q1,qe,hf⟩:=j α (α - m) (fun t => g (α - t))
    (by linarith) (by linarith) qn (by simpa [show α - (α - m) = m by ring] using qm) q8 (α - u)
    ⟨by linarith [hu.2], by linarith⟩ (by simpa using hlt)
   refine ⟨α - b, α - a, α - c, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith,
    qe.imp (fun h => by linarith) (fun h => by simpa [bC] using h),
    q1.imp (fun h => by linarith) (fun h => by simpa [bC] using h), fun t ht => ?_⟩
   have h1:=hf (α - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
   simpa only [bC,show α - t - c=-(t - (α - c)) by ring,aK] using h1
private theorem Ve (ζ : QL) {u w : QH} (ho : QI u w = true) : (∃ c₀ : ℝ, 0 ≤ c₀ ∧ c₀ + pI / 3 ≤
  pI ∧ ∀ s ∈ Set.Icc 0 (pI/3), QO ζ (V8 u w ho s)=c₀ + s) ∨ (∃ c₀ : ℝ, pI/3 ≤
  c₀ ∧ c₀ ≤ pI ∧ ∀ s ∈ Set.Icc 0 (pI/3), QO ζ (V8 u w ho s)=c₀ - s) ∨ (∃ s₀ ∈ Set.Ioo
  0 (pI/3), ∀ s ∈ Set.Icc 0 (pI/3), QO ζ (V8 u w ho s)=|s - s₀|) ∨ (∃ s₀ ∈ Set.Ioo 0
  (pI/3), ∀ s ∈ Set.Icc 0 (pI/3), QO ζ (V8 u w ho s)=pI - |s - s₀|):=by
 have hpi:=pP;cases ζ with
 | inl v =>
  have z : ∀ s ∈ Set.Icc 0 (pI/3), QO (inl v) (V8 u w ho s)=min (s+(QM (false,u) v : ℝ)
    * (pI/3)) (pI/3 - s+(QM (true,w) v : ℝ)*(pI/3)):=fun s hs => by
   unfold V8;by_cases g : 0 < s ∧ s < pI/3
   · rw [fD g];rfl
   · rw [gD g];split_ifs with hle
     · have n : s=0:=by linarith [hs.1]
       subst n; dsimp only [QO]; rw [QT v]; rcases QX ho v with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ |
        ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
        (rw [a, b]; symm; exact (mN (by push_cast; linarith)).trans (by ring))
     · have m : s = pI/3:=by
        have : ¬(s < pI/3):=fun k => g ⟨by linarith,k⟩;linarith [hs.2]
       subst m; dsimp only [QO]; rw [QT v]; rcases QX ho v with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ |
        ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
        (rw [a, b]; symm; exact (mK (by push_cast; linarith)).trans (by ring))
  rcases QX ho v with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · left;refine ⟨0,lR,by linarith,fun s hs => ?_⟩;rw [z s hs,a,b];exact (mN
     (by push_cast; linarith [hs.2])).trans (by push_cast; ring)
  · right;left;refine ⟨2*(pI/3),by linarith,by linarith,fun s hs => ?_⟩;rw [z s hs,
     a, b]; exact (mK (by push_cast; linarith [hs.1])).trans (by push_cast; ring)
  · left;refine ⟨2*(pI/3),by linarith,by linarith,fun s hs => ?_⟩;rw [z s hs,a,b];
     exact (mN (by push_cast; linarith [hs.2])).trans (by push_cast; ring)
  · right;left;refine ⟨pI/3,lR,by linarith,fun s hs => ?_⟩;rw [z s hs,a,b];exact
     (mK (by push_cast; linarith [hs.1])).trans (by push_cast; ring)
  · left;refine ⟨pI/3,by linarith,by linarith,fun s hs => ?_⟩;rw [z s hs,a,b];exact
     (mN (by push_cast; linarith [hs.2])).trans (by push_cast; ring)
  · right;left;refine ⟨pI,by linarith,lR,fun s hs => ?_⟩;rw [z s hs,a,b];exact
     (mK (by push_cast; linarith [hs.1])).trans (by push_cast; ring)
 | inr q =>
  by_cases d : q.1.1=u ∧ q.1.2.1=w
  · right;right;left;refine ⟨q.1.2.2,q.2.2,fun s hs => ?_⟩
    have p : inr q = V8 u w ho q.1.2.2:=by
     unfold V8; rw [fD q.2.2]; exact gA inr (xS (xP d.1 (xP d.2 rfl)))
    rw [p, V9 ho ⟨q.2.2.1.le, q.2.2.2.le⟩ hs, M5]
  · have z : ∀ s ∈ Set.Icc 0 (pI/3), QO (inr q) (V8 u w ho s)=min (s+QN q (false,u))
     (pI/3 - s+QN q (true,w)):=fun s hs => by
     have j : |QN q (false,u) - QN q (true,w)| ≤ pI/3:=by
      have t1:=V2.2.2.2.2 (inr q) (inl (true,w)) (inl (false,u))
      have t2:=V2.2.2.2.2 (inr q) (inl (false,u)) (inl (true,w))
      have d1 : QO (inl (false,u)) (inl (true,w))=pI/3:=by simp [QO,QM,ho]
      rw [V2.2.1 (inl (true,w)) (inl (false,u)), d1] at t1
      rw [d1] at t2; dsimp only [QO] at t1 t2; rw [B7]; constructor <;> linarith
     rw [B7] at j; unfold V8; by_cases g : 0 < s ∧ s < pI/3
     · rw [fD g]; dsimp only [QO]; exact iG d
     · rw [gD g]; split_ifs with hle
       · have n : s=0:=by linarith [hs.1]
         subst n; dsimp only [QO]; symm; exact (mN (by linarith [j.1,j.2])).trans (zA _)
       · have m : s = pI/3:=by
          have : ¬(s < pI/3):=fun k => g ⟨by linarith,k⟩;linarith [hs.2]
         subst m; dsimp only [QO]; symm; exact (mK (by linarith [j.1,j.2])).trans (by ring)
    let y : QK:=⟨(u,w,pI/6),(QP u w).mp ho,by linarith,by linarith⟩
    have hne' : ¬(q.1.1=y.1.1 ∧ q.1.2.1=y.1.2.1):=d;have s1:=q.2.2.1;have s1':=q.2.2.2
    rcases V0 hne' with ⟨_, _, hA, hB⟩ | ⟨_, _, hA, hB⟩ |
     ⟨_, _, _, _, hA, hB⟩ | ⟨_, _, _, _, hA, hB⟩ | ⟨_, _, _, _, hA, hB⟩
    · left; refine ⟨q.1.2.2, s1.le, by linarith, fun s hs => ?_⟩
      rw [z s hs]; change min (s + QN q (false,y.1.1)) _ = _
      rw [hA, hB]; exact (mN (by linarith [hs.2])).trans (aR _ _)
    · right; left; refine ⟨2 * (pI/3) - q.1.2.2, by linarith, by linarith, fun s hs => ?_⟩
      rw [z s hs]; change min (s + QN q (false,y.1.1)) _ = _
      rw [hA, hB]; exact (mK (by linarith [hs.1])).trans (by ring)
    · right; left; refine ⟨2 * (pI/3) + q.1.2.2, by linarith, by linarith, fun s hs => ?_⟩
      rw [z s hs]; change min (s + QN q (false,y.1.1)) _ = _
      rw [hA, hB]; exact (mK (by linarith [hs.1])).trans (by ring)
    · left; refine ⟨2 * (pI/3) - q.1.2.2, by linarith, by linarith, fun s hs => ?_⟩
      rw [z s hs]; change min (s + QN q (false,y.1.1)) _ = _
      rw [hA, hB]; exact (mN (by linarith [hs.2])).trans (aR _ _)
    · right; right; right; refine ⟨pI/3 - q.1.2.2, ⟨by linarith, by linarith⟩, fun s hs => ?_⟩
      rw [z s hs]; change min (s + QN q (false,y.1.1)) _ = _; rw [hA, hB]
      rcases lT s (pI/3 - q.1.2.2) with hl | hr
      · rw [mN (by linarith), aN (by linarith)]; ring
      · rw [mK (by linarith), aG (by linarith)]; ring
private theorem Vf (ζ : QL) {u w : QH} (ho : QI u w = true)
    {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Set.Icc 0 (pI / 3)) (h₂ : s₂ ∈ Set.Icc 0 (pI / 3))
    (hne : s₁ ≠ s₂) :
    let β := |s₂ - s₁|;let σ : ℝ:=if s₁ ≤ s₂ then 1 else -1
    Va β (fun t => QO ζ (V8 u w ho (s₁ + σ * t))) := by
 intro β σ;have hβ : 0 < β := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
 have hσ_end : s₁ + σ * β = s₂ := by
  dsimp only [β,σ];by_cases h : s₁ ≤ s₂
  · rw [iP h,aG (by linarith)];ring
  · rw [iG h,aM (by linarith)];ring
 have hσ_mem : ∀ t ∈ Set.Icc 0 β, s₁ + σ * t ∈ Set.Icc 0 (pI/3):=fun t ht => by
  rcases ht with ⟨ht0,ht1⟩;dsimp only [β,σ] at ht1 ⊢;by_cases h : s₁ ≤ s₂
  · rw [iP h] at *;rw [aG (by linarith)] at ht1;exact ⟨by linarith [h₁.1],by linarith [h₂.2]⟩
  · rw [iG h] at *;rw [aM (by linarith)] at ht1;exact ⟨by linarith [h₂.1],by linarith [h₁.2]⟩
 have hσ_sq : σ ^ 2=1:=by dsimp only [σ];split_ifs <;> norm_num
 have hσ_abs : |σ| = 1:=by dsimp only [σ];split_ifs <;> norm_num
 set g : ℝ → ℝ:=fun t => QO ζ (V8 u w ho (s₁ + σ * t))
 refine ⟨fun t ht => V2.2.2.1 ζ _,fun a ha b hb => ?_,fun t ht hlt => ?_⟩
 · have t1:=V2.2.2.2.2 ζ (V8 u w ho (s₁ + σ * b)) (V8 u w ho (s₁ + σ * a))
   have t2:=V2.2.2.2.2 ζ (V8 u w ho (s₁ + σ * a)) (V8 u w ho (s₁ + σ * b))
   have hd:=V9 ho (hσ_mem a ha) (hσ_mem b hb);rw [V2.2.1 (V8 u w ho (s₁ + σ * b)),hd] at t1
   rw [hd] at t2;have p : |s₁ + σ * a - (s₁ + σ * b)| = |a - b|:=by
    rw [show s₁ + σ * a - (s₁ + σ * b) = σ * (a - b) by ring, aT, hσ_abs, oM]
   rw [p] at t1 t2;dsimp only [g];rw [B7];constructor <;> linarith
 · have k : ∀ z, (∀ r ∈ Set.Icc 0 β,g r=z+r) → ∃ a b c, 0 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ β ∧ a ≤ t ∧
    t ≤ b ∧ (a = 0 ∨ g a = pI) ∧ (b = β ∨ g b = pI) ∧ ∀ r ∈ Set.Icc a b, g r = g c + |r -
    c| := fun z hf => ⟨0, β, 0, lR, lR, hβ.le, lR, ht.1, ht.2, Or.inl rfl, Or.inl rfl,
    fun r hr => by rw [hf r hr, hf 0 ⟨lR, hβ.le⟩, bZ, aG hr.1]; ring⟩
   have j : ∀ z, (∀ r ∈ Set.Icc 0 β,g r=z - r) → ∃ a b c, 0 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ β ∧ a ≤ t ∧
    t ≤ b ∧ (a = 0 ∨ g a = pI) ∧ (b = β ∨ g b = pI) ∧ ∀ r ∈ Set.Icc a b, g r = g c + |r -
    c| := fun z hf => ⟨0, β, β, lR, hβ.le, lR, lR, ht.1, ht.2, Or.inl rfl, Or.inl rfl,
    fun r hr => by rw [hf r hr, hf β ⟨hβ.le, lR⟩, aN (by linarith [hr.2])]; ring⟩
   rcases Ve ζ ho with ⟨z,_,_,hf⟩ | ⟨z,_,_,hf⟩ | ⟨v,_,hf⟩ | ⟨v,_,hf⟩
   · by_cases hs : s₁ ≤ s₂
     · exact k (z + s₁) fun r hr => by
        have:=hf (s₁ + σ * r) (hσ_mem r hr);dsimp only [g,σ] at this ⊢
        rw [iP hs] at this ⊢; linarith
     · exact j (z + s₁) fun r hr => by
        have:=hf (s₁ + σ * r) (hσ_mem r hr);dsimp only [g,σ] at this ⊢
        rw [iG hs] at this ⊢; linarith
   · by_cases hs : s₁ ≤ s₂
     · exact j (z - s₁) fun r hr => by
        have:=hf (s₁ + σ * r) (hσ_mem r hr);dsimp only [g,σ] at this ⊢
        rw [iP hs] at this ⊢; linarith
     · exact k (z - s₁) fun r hr => by
        have:=hf (s₁ + σ * r) (hσ_mem r hr);dsimp only [g,σ] at this ⊢
        rw [iG hs] at this ⊢; linarith
   · let q:=σ * (v - s₁);have y : ∀ r ∈ Set.Icc 0 β, g r=|r - q| := fun r hr => by
      dsimp only [g]; rw [hf _ (hσ_mem r hr)]
      have : s₁ + σ * r - v = σ * (r - q):=by dsimp only [q];linear_combination (v - s₁)*hσ_sq
      rw [this, aT, hσ_abs, oM]
     by_cases h0 : q ≤ 0
     · exact k (-q) fun r hr => by rw [y r hr, aG (by linarith [hr.1])]; ring
     · by_cases h1 : β ≤ q
       · exact j q fun r hr => by rw [y r hr, aN (by linarith [hr.2])]; ring
       · exact ⟨0, β, q, lR, by linarith, by linarith, lR, ht.1, ht.2, Or.inl rfl, Or.inl
          rfl, fun r hr => by
           rw [y r hr, y q ⟨by linarith, by linarith⟩, bS, abs_zero, zA]⟩
   · let q:=σ * (v - s₁);have y : ∀ r ∈ Set.Icc 0 β, g r=pI - |r - q| := fun r hr => by
      dsimp only [g]; rw [hf _ (hσ_mem r hr)]
      have : s₁ + σ * r - v = σ * (r - q):=by dsimp only [q];linear_combination (v - s₁)*hσ_sq
      rw [this, aT, hσ_abs, oM]
     have d : t ≠ q:=fun h => by rw [y t ht,h,bS,abs_zero,bZ] at hlt;linarith
     rcases lt_or_gt_of_ne d with htl | htg
     · let b := min β q; have n : b = β ∨ g b = pI:=by
        by_cases h : β ≤ q
        · exact Or.inl (mN h)
        · right;have hb : b=q:=mK (le_of_not_ge h)
          rw [y b ⟨by linarith [ht.1], lM _ _⟩, hb, bS, abs_zero, bZ]
       refine ⟨0, b, 0, lR, lR, by linarith [ht.1, le_min ht.2 htl.le], lM _ _,
         ht.1, le_min ht.2 htl.le, Or.inl rfl, n, fun r hr => ?_⟩
       have m : r ≤ q:=hr.2.trans (rM _ _)
       rw [y r ⟨hr.1, hr.2.trans (lM _ _)⟩, y 0 ⟨lR, hβ.le⟩, aN
        (by linarith : r - q ≤ 0), show (0 : ℝ) - q = -q by ring, aK, aP
        (by linarith [ht.1] : 0 < q), bZ, aG hr.1]; ring
     · let a := max 0 q; have s : a = 0 ∨ g a = pI:=by
        by_cases h : q ≤ 0
        · exact Or.inl (max_eq_left h)
        · right;have ha : a=q:=max_eq_right (le_of_not_ge h)
          rw [y a ⟨lX _ _, by linarith [ht.2]⟩, ha, bS, abs_zero, bZ]
       refine ⟨a, β, β, lX _ _, by linarith [ht.2, max_le ht.1 htg.le], lR, lR,
         max_le ht.1 htg.le, ht.2, s, Or.inl rfl, fun r hr => ?_⟩
       have m : q ≤ r:=(rX _ _).trans hr.1;rw [y r ⟨(lX _ _).trans hr.1,
        hr.2⟩, y β ⟨hβ.le, lR⟩, aG (by linarith : 0 ≤ r - q), aG
        (by linarith [hr.2] : 0 ≤ β - q), aN (by linarith [hr.2] : r - β ≤ 0)]; ring
private theorem Vg (ζ : QL) : (∀ (u w₁ w₂ : QH) (h₁ : QI u w₁ = true) (h₂ : QI u w₂ = true), w₁ ≠ w₂
  → QO ζ (inl (false,u)) < pI → ∀ t ∈ Set.Ioo 0 (pI/3), ¬(QO ζ (V8 u w₁ h₁ t)=QO ζ
  (inl (false, u)) - t ∧ QO ζ (V8 u w₂ h₂ t) = QO ζ (inl (false, u)) - t)) ∧ (∀ (w u₁ u₂ : QH) (h₁ :
  QI u₁ w=true) (h₂ : QI u₂ w=true), u₁ ≠ u₂ → QO ζ (inl (true,w)) < pI → ∀ t ∈ Set.Ioo 0
  (pI/3), ¬(QO ζ (V8 u₁ w h₁ (pI/3 - t))=QO ζ (inl (true,w)) - t ∧ QO ζ (V8 u₂ w h₂
  (pI/3 - t))=QO ζ (inl (true,w)) - t)):=by
 have hpi:=pP
 have q9 : ∀ (ζ : QL) (u w : QH) (hw : QI u w=true) (t : ℝ), t ∈ Set.Ioo 0 (pI/3) → QO ζ
   (inl (false,u)) < pI → QO ζ (V8 u w hw t)=QO ζ (inl (false,u)) - t → (∃ z : QH, z ≠ u ∧
   QI z w=true ∧ (ζ = inl (false,z) ∨ ∃ e : QK, ζ = inr e ∧ e.1.1=z)) ∨ ζ = inl (true,w) ∨
  ∃ e : QK, ζ = inr e ∧ e.1.1=u ∧ e.1.2.1=w:=by
  intro ζ u w hw t ht hlt c
  have qt : V8 u w hw t=inr ⟨(u,w,t),(QP u w).mp hw,ht⟩:=fD ht;rw [qt] at c
  cases ζ with
  | inl v =>
   rcases v with ⟨b,z⟩;dsimp only [QO] at c hlt;unfold QN at c
   cases b
   · by_cases q5 : z=u
     · subst q5; simp only [QS, Nat.cast_zero, zero_mul, aZ2, zB] at c
       have : QM (true,w) (false,z)=1:=by unfold QM;rw [QQ];simp [hw]
       rw [this] at c; push_cast at c
       rcases min_cases t (pI/3 - t + 1 * (pI/3)) with ⟨m, _⟩ | ⟨m, _⟩ <;>
        linarith [ht.1, ht.2]
     · left; refine ⟨z, q5, ?_, Or.inl rfl⟩; by_contra qu
       have hno' : QI w z=false:=by rw [QQ];simpa using qu
       have d1 : QM (false,u) (false,z)=2:=by simp [QM,nY q5]
       have d2 : QM (true,w) (false,z)=3:=by simp [QM,hno']
       rw [QT (false,z), d1, d2] at c; push_cast at c
       rcases min_cases (t + 2 * (pI/3)) (pI/3 - t + 3 * (pI/3)) with
        ⟨m, _⟩ | ⟨m, _⟩ <;> linarith [ht.1, ht.2]
   · by_cases qp : z=w
     · subst qp; exact Or.inr (Or.inl rfl)
     · exfalso
       by_cases q5 : QI u z = true
       · have d1 : QM (false,u) (true,z)=1:=by simp [QM,q5]
         have d2 : QM (true,w) (true,z)=2:=by simp [QM,nY qp]
         rw [QT (true,z), d1, d2] at c; push_cast at c
         rcases min_cases (t + 1 * (pI/3)) (pI/3 - t + 2 * (pI/3)) with
          ⟨m, _⟩ | ⟨m, _⟩ <;> linarith [ht.1, ht.2]
       · have d1 : QM (true,z) (false,u)=3:=by simp [QM,QQ,q5]
         rw [d1] at hlt; push_cast at hlt; linarith
  | inr e =>
   by_cases q7 : e.1.1=u ∧ e.1.2.1=w
   · exact Or.inr (Or.inr ⟨e,rfl,q7⟩)
   · set k : QK:=⟨(u,w,t),(QP u w).mp hw,ht⟩
     have q8 : ¬(e.1.1=k.1.1 ∧ e.1.2.1=k.1.2.1):=q7;dsimp only [QO] at c;rw [iG q8] at c
     have he : QI e.1.1 e.1.2.1=true:=(QP _ _).mpr e.2.1
     rcases V0 q8 with ⟨_, _, hA, hB⟩ | ⟨hu, hwe, hA, hB⟩ |
      ⟨hu, _, g1, _, hA, hB⟩ | ⟨_, _, _, _, hA, hB⟩ | ⟨_, _, _, _, hA, hB⟩
     · change min (t + QN e (false,k.1.1)) (pI/3 - t + QN e (true,k.1.2.1)) = QN e (false,
        k.1.1) - t at c; rw [hA, hB] at c
       rw [mN (by linarith [ht.2])] at c; linarith [ht.1]
     · left; exact ⟨e.1.1, hu, by simpa [hwe] using he, Or.inr ⟨e, rfl, rfl⟩⟩
     · left; exact ⟨e.1.1, hu, g1, Or.inr ⟨e, rfl, rfl⟩⟩
     · change min (t + QN e (false,k.1.1)) (pI/3 - t + QN e (true,k.1.2.1)) = QN e (false,
        k.1.1) - t at c; rw [hA, hB, mN (by linarith [ht.2])] at c; linarith [ht.1]
     · change min (t + QN e (false,k.1.1)) (pI/3 - t + QN e (true,k.1.2.1)) = QN e (false,
        k.1.1) - t at c; rw [hA, hB] at c
       rcases min_cases (t + (2 * (pI/3) + e.1.2.2)) (pI/3 - t + (3 * (pI/3) -
         e.1.2.2)) with ⟨m, _⟩ | ⟨m, _⟩ <;>
        linarith [ht.1, e.2.2.2]
 let j : QL → QL:=fun ξ => match ξ with
  | inl (b,z) => inl (!b,z)
  | inr e => inr ⟨(e.1.2.1,e.1.1,pI/3 - e.1.2.2),
   (QP _ _).mp ((QQ _ _).trans ((QP _ _).mpr e.2.1)),
   by linarith [e.2.2.2], by linarith [e.2.2.1]⟩
 have q2 : ∀ v₁ v₂ : QJ, QM (!v₁.1,v₁.2) (!v₂.1,v₂.2)=QM v₁ v₂ := by
  rintro ⟨qo,qa⟩ ⟨qn,qb⟩;unfold QM;cases qo <;> cases qn <;> simp
 have d : ∀ (e : QK) (v : QJ), QO (j (inr e)) (inl (!v.1,v.2))=QN e v:=fun e v => by
  dsimp only [j,QO];unfold QN;have g1:=q2 (true,e.1.2.1) v;have g2:=q2 (false,e.1.1) v
  dsimp only [Bool.not_true,Bool.not_false] at g1 g2
  have g1' : QM (false,e.1.2.1) (!v.1,v.2)=QM (true,e.1.2.1) v:=g1
  have g2' : QM (true,e.1.1) (!v.1,v.2)=QM (false,e.1.1) v:=g2
  change min (pI/3 - e.1.2.2+(QM (false,e.1.2.1) (!v.1,v.2) : ℝ)*(pI/3))
    (pI/3 - (pI/3 - e.1.2.2) + (QM (true,e.1.1) (!v.1,v.2) : ℝ) * (pI/3)) = _
  rw [g1',g2',show Real.pi/3 - (Real.pi/3 - e.1.2.2)=e.1.2.2 by ring,min_comm]
 have y : ∀ ξ η : QL, QO (j ξ) (j η)=QO ξ η := fun ξ η => by
  cases ξ with
  | inl v₁ => cases η with
   | inl v₂ => simp [j,QO,q2]
   | inr e => rw [V2.2.1];exact d e v₁
  | inr n => cases η with
   | inl v₂ => exact d n v₂
   | inr k =>
    by_cases h : n.1.1 = k.1.1 ∧ n.1.2.1 = k.1.2.1
    · dsimp only [j, QO]; rw [iP ⟨h.2, h.1⟩, iP h]
      rw [show pI/3 - n.1.2.2 - (pI/3 - k.1.2.2) = -(n.1.2.2 - k.1.2.2) by
       ring, aK]
    · dsimp only [QO];rw [iG h];have h' : ¬((j (inr n))=inl (false,n.1.1)):=by simp [j]
      clear h'; change (if n.1.2.1 = k.1.2.1 ∧ n.1.1 = k.1.1 then _ else _) = _
      rw [iG (fun g => h ⟨g.2,g.1⟩)];have p1:=d n (true,k.1.2.1);have p2:=d n (false,k.1.1)
      change QN _ (false,k.1.2.1) = _ at p1; change QN _ (true,k.1.1) = _ at p2
      change min (pI/3 - k.1.2.2 + QN _ (false,k.1.2.1)) (pI/3 - (pI/3 -
        k.1.2.2) + QN _ (true,k.1.1)) = _
      rw [p1, p2, show Real.pi/3 - (Real.pi/3 - k.1.2.2) = k.1.2.2 by ring, min_comm]
 have q3 : ∀ (ζ' : QL) (u w₁ w₂ : QH) (h₁ : QI u w₁ = true) (h₂ : QI u w₂ = true), w₁ ≠ w₂ → QO ζ'
   (inl (false,u)) < pI → ∀ t ∈ Set.Ioo 0 (pI/3), ¬(QO ζ' (V8 u w₁ h₁ t)=QO ζ' (inl
   (false,u)) - t ∧ QO ζ' (V8 u w₂ h₂ t) = QO ζ' (inl (false,u)) - t) := by
  intro ζ' u w₁ w₂ h₁ h₂ q8 hlt t ht ⟨d1,d2⟩;have c1:=q9 ζ' u w₁ h₁ t ht hlt d1
  have c2:=q9 ζ' u w₂ h₂ t ht hlt d2
  have qh : ∀ z : QH, z ≠ u → QI z w₁ = true → QI z w₂ = true → False:=fun z q5 g1 g2 => by
    obtain ⟨_,_,qq⟩:=QR q5;exact q8 ((qq w₁ ⟨g1,h₁⟩).trans (qq w₂ ⟨g2,h₂⟩).symm)
  rcases c1 with ⟨qa,q4,qm,s⟩ | s | ⟨n,s,qg,qe⟩ <;>
   rcases c2 with ⟨qb,qc,ql,p⟩ | p | ⟨k,p,qf,qd⟩
  · have qs : qa=qb:=by
     rcases s with q1 | ⟨n, q1, qk⟩ <;> rcases p with q0 | ⟨k, q0, qj⟩
     · exact (pJ (inl.inj (q1.symm.trans q0))).2
     · cases q1.symm.trans q0
     · cases q1.symm.trans q0
     · subst qk qj; exact gA (fun e : QK => e.1.1) (inr.inj (q1.symm.trans q0))
    subst qs; exact qh qa q4 qm ql
  · rcases s with q1 | ⟨_,q1,_⟩ <;> cases q1.symm.trans p
  · rcases s with q1 | ⟨e',q1,rfl⟩
    · cases q1.symm.trans p
    · exact q4 ((gA (fun e : QK => e.1.1) (inr.inj (q1.symm.trans p))).trans qf)
  · rcases p with q0 | ⟨_,q0,_⟩ <;> cases s.symm.trans q0
  · exact q8 (pJ (inl.inj (s.symm.trans p))).2
  · cases s.symm.trans p
  · rcases p with q0 | ⟨e',q0,rfl⟩
    · cases s.symm.trans q0
    · exact qc ((gA (fun e : QK => e.1.1) (inr.inj (q0.symm.trans s))).trans qg)
  · cases s.symm.trans p
  · have qv:=inr.inj (s.symm.trans p)
    exact q8 (qe.symm.trans ((gA (fun e : QK => e.1.2.1) qv).trans qd))
 refine ⟨q3 ζ, fun w u₁ u₂ h₁ h₂ q8 hlt t ht ⟨d1,d2⟩ => ?_⟩
 have q6 : ∀ (u : QH) (hu : QI u w=true), j (V8 u w hu (pI/3 - t))=V8 w u (by rwa [QQ]) t
   := fun u hu => by
  have ht' : 0 < pI/3 - t ∧ pI/3 - t < pI/3:=⟨by linarith [ht.2],
    by linarith [ht.1]⟩; have h1' : V8 u w hu (pI/3 - t) = inr ⟨(u,w,pI/3 - t), (QP
    u w).mp hu, ht'⟩:=fD ht'
  have h2' : V8 w u (by rwa [QQ]) t=inr ⟨(w,u,t),(QP w u).mp (by rwa [QQ]),ht⟩:=fD ht
  rw [h1',h2'];dsimp only [j];exact gA inr (xS (xP rfl (xP rfl (by ring))))
 have qr : j (inl (true,w))=inl (false,w):=rfl;refine q3 (j ζ) w u₁ u₂ (by rwa [QQ])
  (by rwa [QQ]) q8 (by rw [← y ζ (inl (true,w))] at hlt;exact hlt) t ht ⟨?_,?_⟩
 · have e1:=y ζ (V8 u₁ w h₁ (pI/3 - t));have e2:=y ζ (inl (true,w))
   rw [q6 u₁ h₁] at e1;change QO (j ζ) (inl (false,w))=_ at e2;linarith only [e1,e2,d1]
 · have e1:=y ζ (V8 u₂ w h₂ (pI/3 - t));have e2:=y ζ (inl (true,w))
   rw [q6 u₂ h₂] at e1;change QO (j ζ) (inl (false,w))=_ at e2;linarith only [e1,e2,d2]
private theorem Vh (ξ η : QL) (hpos : 0 < QO ξ η) (hlt : QO ξ η < pI) : ∃ σ : ℝ → QL, σ 0 = ξ ∧
  σ (QO ξ η) = η ∧ ∀ ζ : QL, Va (QO ξ η) (fun t => QO ζ (σ t)):=by
 have hpi:=pP;set L:=pI/3;have hL : 0 < L:=by positivity
 let n (α : ℝ) (d : ℝ → QL) (a b : QL) : Prop :=
  0 < α ∧ d 0=a ∧ d α = b ∧ (∀ ζ : QL, Va α (fun t => QO ζ (d t))) ∧
  (∀ v : QJ, b = inl v → ∃ (z : QH) (δ : ℝ), 0 < δ ∧ δ ≤ min α L ∧ (if hb : v.1 = false then ∃ ho :
    QI v.2 z = true, ∀ t ∈ Set.Icc 0 δ, d (α - t) = V8 v.2 z ho t else ∃ ho : QI z v.2 = true, ∀ t ∈
    Set.Icc 0 δ, d (α - t) = V8 z v.2 ho (L - t))) ∧
  (∀ v : QJ, a = inl v → ∃ (z : QH) (δ : ℝ), 0 < δ ∧ δ ≤ min α L ∧ (if hb : v.1 = false then ∃ ho :
    QI v.2 z = true, ∀ t ∈ Set.Icc 0 δ, d t = V8 v.2 z ho t else ∃ ho : QI z v.2 = true, ∀ t ∈
    Set.Icc 0 δ, d t = V8 z v.2 ho (L - t)))
 have qz : ∀ (u w : QH) (ho : QI u w=true) (qd qe : ℝ), qd ∈ Set.Icc 0 L → qe ∈ Set.Icc 0 L → qd ≠
  qe → n |qe - qd| (fun t => V8 u w ho (qd+(if qd ≤ qe then 1 else -1)*t))
   (V8 u w ho qd) (V8 u w ho qe):=by
  intro u w ho qd qe h1 h2 hne;set β := |qe - qd|;set ε : ℝ:=if qd ≤ qe then 1 else -1
  have hβ : 0 < β := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hβL : β ≤ L:=by rw [B7];constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have jd : qd + ε * β = qe:=by
   dsimp only [β,ε];by_cases h : qd ≤ qe
   · rw [iP h,aG (by linarith)];ring
   · rw [iG h,aM (by linarith)];ring
  have jh : ∀ (s : ℝ), s ∈ Set.Icc 0 L → ∀ v : QJ, V8 u w ho s=inl v → (s=0 ∧ v=(false,u)) ∨
    (s=L ∧ v=(true,w)):=fun s hs v he => by
   unfold V8 at he
   by_cases g : 0 < s ∧ s < L
   · rw [fD g] at he;cases he
   · rw [gD g] at he;split_ifs at he with hle
     · exact Or.inl ⟨by linarith [hs.1], (inl.inj he).symm⟩
     · exact Or.inr ⟨by have : ¬(s < L):=fun k => g ⟨by linarith,k⟩;linarith [hs.2], (inl.inj
        he).symm⟩
  refine ⟨hβ,by simp,gA (V8 u w ho) jd,fun ζ => Vf ζ ho h1 h2 hne,?_,?_⟩
  · intro v hv;rcases jh qe h2 v hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hn : ¬(qd ≤ 0):=fun h => hne (by linarith [h1.1])
      refine ⟨w, β, hβ, le_min lR hβL, by
       simp only [↓reduceDIte]; refine ⟨ho, fun t _ => ?_⟩
       congr 1; dsimp only [β, ε]; rw [iG hn, aM (by linarith)]; ring⟩
    · have hp : qd ≤ L:=h1.2
      refine ⟨u, β, hβ, le_min lR hβL, by
       simp only [bT, ↓reduceDIte]; refine ⟨ho, fun t _ => ?_⟩
       congr 1; dsimp only [β, ε]; rw [iP hp, aG (by linarith)]; ring⟩
  · intro v hv;rcases jh qd h1 v hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hp : (0:ℝ) ≤ qe:=h2.1
      refine ⟨w, β, hβ, le_min lR hβL, by
       simp only [↓reduceDIte]; refine ⟨ho, fun t _ => ?_⟩
       congr 1; dsimp only [ε]; rw [iP hp]; ring⟩
    · have hn : ¬(L ≤ qe):=fun h => hne (by linarith [h2.2])
      refine ⟨u, β, hβ, le_min lR hβL, by
       simp only [bT, ↓reduceDIte]; refine ⟨ho, fun t _ => ?_⟩
       congr 1; dsimp only [ε]; rw [iG hn]; ring⟩
 have qh : ∀ {q qa : ℝ} {qg qc : ℝ → QL} {a c : QL} {v : QJ}, n q qg a (inl v) → n qa qc (inl v) c →
   QO a c=q+qa →
  ∃ d, n (q+qa) d a c:=by
  intro q qa qg qc a c v g1 g2 jm;rcases g1 with ⟨hα1,h10,h11,hv1,kt,ja⟩
  rcases g2 with ⟨hα2,h20,h21,hv2,ks,j0⟩
  let d : ℝ → QL:=fun t => if t ≤ q then qg t else qc (t - q)
  have jk : ∀ ζ : QL, Va (q+qa) (fun t => QO ζ (d t)):=fun ζ => by
   have k1 : Va q (fun t => QO ζ (d t)):=by
    rcases hv1 ζ with ⟨b1, l1, p1⟩
    refine ⟨fun t ht => by simpa only [d, iP ht.2] using b1 t ht, fun s hs t ht =>
      by simpa only [d, iP hs.2, iP ht.2] using l1 s hs t ht, fun u hu hlt => ?_⟩
    obtain ⟨a',b',c',q1,q2,q3,q4,q5,q6,q7,q8,qf⟩:=p1 u hu
      (by simpa only [d,iP hu.2] using hlt); refine ⟨a', b', c', q1, q2, q3, q4, q5, q6, q7.imp
      id fun h => by simpa only [d, iP (q2.trans (q3.trans q4))] using h, q8.imp id fun h =>
      by simpa only [d, iP q4] using h, fun t ht => ?_⟩
    simpa only [d, iP (ht.2.trans q4), iP (q3.trans q4)] using qf t ht
   have k2 : Va (q+qa - q) (fun t => QO ζ (d (q+t))):=by
    have jc : ∀ t ∈ Set.Icc (0:ℝ) qa, d (q+t)=qc t:=fun t ht => by
     dsimp only [d]; by_cases h0 : t = 0
     · subst h0; simp [h11, h20]
     · have htp : 0 < t:=t3 ht.1 (nY h0);rw [iG (by linarith),B3]
    have hfun' : ∀ t ∈ Set.Icc (0:ℝ) (q+qa - q), d (q+t)=qc t:=fun t ht => jc t ⟨ht.1,
     by linarith [ht.2]⟩
    rcases hv2 ζ with ⟨b2, l2, p2⟩
    rw [B3] at hfun' ⊢
    refine ⟨fun t ht => by dsimp only []; rw [hfun' t ht]; exact b2 t ht, fun s hs t ht =>
      by dsimp only []; rw [hfun' s hs, hfun' t ht]; exact l2 s hs t ht, fun u hu hlt => ?_⟩
    dsimp only [] at hlt; rw [hfun' u hu] at hlt
    obtain ⟨a',b',c',q1,q2,q3,q4,q5,q6,q7,q8,qf⟩:=p2 u hu hlt
    refine ⟨a', b', c', q1, q2, q3, q4, q5, q6, q7.imp id fun h =>
      by dsimp only []; rw [hfun' a' ⟨q1, q2.trans (q3.trans q4)⟩]; exact h, q8.imp id fun h =>
      by dsimp only []; rw [hfun' b' ⟨q1.trans (q2.trans q3), q4⟩]; exact h, fun t ht => by
      dsimp only []
      rw [hfun' t ⟨q1.trans ht.1, ht.2.trans q4⟩, hfun' c' ⟨q1.trans q2, q3.trans q4⟩]; exact qf t
        ht⟩
   refine Vd hα1 (by linarith) k1 k2 fun kq ⟨⟨kg,hδ1,hδ1m,kc⟩, ⟨kf,hδ2,hδ2m,kb⟩⟩ => ?_
   have hσα1 : d q=inl v:=by simp [d,h11]
   rw [hσα1] at kq kc kb;obtain ⟨kn,ke,hη1,hη1m,kj⟩:=kt v rfl
   obtain ⟨km,kd,hη2,hη2m,kh⟩:=j0 v rfl;let p:=min (min kg kf) (min (min ke kd) (L/2))
   have qb : 0 < p:=by positivity
   have je : p < L:=lt_of_le_of_lt ((rM _ _).trans (rM _ _)) (by linarith)
   have qw : p ≤ kg:=(lM _ _).trans (lM _ _);have qv : p ≤ kf:=(lM _ _).trans (rM _ _)
   have qt : p ≤ ke:=(rM _ _).trans ((lM _ _).trans (lM _ _))
   have qs : p ≤ kd:=(rM _ _).trans ((lM _ _).trans (rM _ _))
   have hσ_l : d (q - p)=qg (q - p):=iP (by linarith)
   have hσ_r : d (q+p)=qc p:=by dsimp only [d];rw [iG (by linarith),B3]
   have kk : kn ≠ km:=by
    intro hzz; subst hzz; have qx : qg (q - p) = qc p:=by
     rcases v with ⟨b, u⟩; cases b
     · simp only [↓reduceDIte] at kj kh;obtain ⟨o1,f1⟩:=kj;obtain ⟨o2,f2⟩:=kh
       exact (f1 p ⟨qb.le,qt⟩).trans (f2 p ⟨qb.le,qs⟩).symm
     · simp only [bT,↓reduceDIte] at kj kh;obtain ⟨o1,f1⟩:=kj;obtain ⟨o2,f2⟩:=kh
       exact (f1 p ⟨qb.le,qt⟩).trans (f2 p ⟨qb.le,qs⟩).symm
    have d_l : QO a (qg (q - p)) ≤ q - p:=by
     have:=(hv1 a).2.1 0 ⟨lR,hα1.le⟩ (q - p) ⟨by linarith [qw],by linarith⟩
     dsimp only [] at this; rw [h10, V2.1, zB, aK, aG (V2.2.2.1 _ _).1,
      zB, aK, aG (by linarith [qw])] at this; exact this
    have d_r : QO (qc p) c ≤ qa - p:=by
     have:=(hv2 c).2.1 p ⟨qb.le,by linarith [qv]⟩ qa ⟨hα2.le,lR⟩;dsimp only [] at this
     rw [h21, V2.1, bZ, aG (V2.2.2.1 _ _).1, aN
      (by linarith [qv] : p - qa ≤ 0), V2.2.1 c] at this; linarith
    have kz:=V2.2.2.2.2 a (qg (q - p)) c;rw [qx] at d_l kz;linarith
   have kv:=kc p ⟨qb.le,qw⟩;rw [hσ_l] at kv;have ku:=kb p ⟨qb.le,qv⟩;rw [hσ_r] at ku
   rcases v with ⟨b,u⟩;cases b
   · simp only [↓reduceDIte] at kj kh;obtain ⟨o1,f1⟩:=kj;obtain ⟨o2,f2⟩:=kh
     rw [f1 p ⟨qb.le, qt⟩] at kv; rw [f2 p ⟨qb.le, qs⟩] at ku
     exact (Vg ζ).1 u kn km o1 o2 kk kq p ⟨qb, je⟩ ⟨kv, ku⟩
   · simp only [bT,↓reduceDIte] at kj kh;obtain ⟨o1,f1⟩:=kj;obtain ⟨o2,f2⟩:=kh
     rw [f1 p ⟨qb.le, qt⟩] at kv; rw [f2 p ⟨qb.le, qs⟩] at ku
     exact (Vg ζ).2 u kn km o1 o2 kk kq p ⟨qb, je⟩ ⟨kv, ku⟩
  refine ⟨d, ⟨by linarith, by simp [d,hα1.le,h10],
   by dsimp only [d];rw [iG (by linarith),B3,h21], jk, ?_, ?_⟩⟩
  · intro w hw;obtain ⟨z,δ,hδ,hδm,hz⟩:=ks w hw;refine ⟨z, δ, hδ, le_min
     (by linarith [M2 hδm (lM _ _)]) (M2 hδm (rM _ _)), ?_⟩
    have ko : ∀ t ∈ Set.Icc (0:ℝ) δ, d (q+qa - t)=qc (qa - t):=fun t ht => by
     dsimp only [d]; by_cases kl : t = qa
     · subst kl; simp [h11, h20]
     · have hlt' : t < qa:=t3 (ht.2.trans (hδm.trans (lM _ _))) kl
       rw [iG (by linarith), show q + qa - t - q = qa - t by ring]
    split_ifs at hz ⊢ with hb <;>
     (obtain ⟨ho,hf⟩:=hz;exact ⟨ho,fun t ht => (ko t ht).trans (hf t ht)⟩)
  · intro w hw;obtain ⟨z,δ,hδ,hδm,hz⟩:=ja w hw;refine ⟨z, δ, hδ, le_min
     (by linarith [hδm.trans (lM _ _)]) (hδm.trans (rM _ _)), ?_⟩
    have ko : ∀ t ∈ Set.Icc (0:ℝ) δ, d t=qg t:=fun t ht => iP (ht.2.trans (hδm.trans
     (lM _ _)))
    split_ifs at hz ⊢ with hb <;>
     (obtain ⟨ho,hf⟩:=hz;exact ⟨ho,fun t ht => (ko t ht).trans (hf t ht)⟩)
 have ql : ∀ (u w : QH) (ho : QI u w=true) (qo qp : ℝ), qo ∈ Set.Icc 0 L → qp ∈ Set.Icc 0 L → qo ≠
   qp → ∀ {α : ℝ} {a b : QL}, |qp - qo| = α → V8 u w ho qo=a → V8 u w ho qp=b →
  ∃ d, n α d a b:=by
  intro u w ho qo qp h1 h2 hne α a b eα ea eb;subst eα;subst ea;subst eb;exact Exists.intro (fun
   t => V8 u w ho (qo+(if qo ≤ qp then 1 else -1)*t)) (qz u w ho qo qp h1 h2 hne)
 have qk : ∀ v₁ v₂ : QJ, 1 ≤ QM v₁ v₂ → QM v₁ v₂ ≤ 2 →
  ∃ d, n (QO (inl v₁) (inl v₂)) d (inl v₁) (inl v₂):=by
  rintro ⟨qj,u₁⟩ ⟨qn,u₂⟩ h1 h2
  have qu : ∀ (u w : QH) (ho : QI u w=true), V8 u w ho 0=inl (false,u) ∧ V8 u w ho L=inl
   (true,w):=fun u w ho => ⟨by unfold V8;simp,by unfold V8;simp [L,hL.not_ge]⟩
  by_cases kc : QM (qj,u₁) (qn,u₂)=1
  · have kr : QO (inl (qj,u₁)) (inl (qn,u₂))=L:=by simp [QO,kc,L]
    rw [kr]; unfold QM at kc; have jn : (qj = false ∧ qn = true ∧ QI u₁ u₂ = true) ∨
     (qj = true ∧ qn = false ∧ QI u₂ u₁ = true) := by
     cases qj <;> cases qn
     · by_cases he : u₁ = u₂ <;> simp [he] at kc
     · left; refine ⟨rfl, rfl, ?_⟩; by_contra hn; simp [hn] at kc
     · right; refine ⟨rfl, rfl, ?_⟩; rw [QQ]; by_contra hn; simp [hn] at kc
     · by_cases he : u₁ = u₂ <;> simp [he] at kc
    rcases jn with ⟨rfl, rfl, ho⟩ | ⟨rfl, rfl, ho⟩
    · exact ql u₁ u₂ ho 0 L ⟨lR, hL.le⟩ ⟨hL.le, lR⟩ hL.ne (by rw [bZ,aP hL])
       (qu u₁ u₂ ho).1 (qu u₁ u₂ ho).2
    · exact ql u₂ u₁ ho L 0 ⟨hL.le, lR⟩ ⟨lR, hL.le⟩ hL.ne'
       (by rw [zB,aK,aP hL]) (qu u₂ u₁ ho).2 (qu u₂ u₁ ho).1
  · have kb : QM (qj,u₁) (qn,u₂)=2:=by omega
    have jo : qj = qn:=by
     unfold QM at kb; by_cases he : (qj,u₁) = (qn,u₂)
     · exact (pJ he).1
     · rw [iG he] at kb; by_cases hb : qj = qn
       · exact hb
       · rw [iG hb] at kb; by_cases ho : QI u₁ u₂ = true <;> simp [ho] at kb
    subst jo;have jl : u₁ ≠ u₂ := fun h => by subst h;simp [QS] at kb
    obtain ⟨w, ⟨o1, o2⟩, _⟩ := QR jl; have kr : QO (inl (qj,u₁)) (inl (qj,u₂)) = L + L:=by
     dsimp only [QO, L]; rw [kb]; push_cast; ring
    cases qj
    · obtain ⟨_,s1⟩:=ql u₁ w o1 0 L ⟨lR,hL.le⟩ ⟨hL.le,lR⟩ hL.ne
       (by rw [bZ,aP hL]) (qu u₁ w o1).1 (qu u₁ w o1).2
      obtain ⟨_,s2⟩:=ql u₂ w o2 L 0 ⟨hL.le,lR⟩ ⟨lR,hL.le⟩ hL.ne'
        (by rw [zB,aK,aP hL]) (qu u₂ w o2).2 (qu u₂ w o2).1
      have hj:=qh s1 s2 kr;rwa [kr]
    · rw [QQ] at o1 o2;obtain ⟨_,s1⟩:=ql w u₁ o1 L 0 ⟨hL.le,lR⟩ ⟨lR,hL.le⟩ hL.ne'
       (by rw [zB,aK,aP hL]) (qu w u₁ o1).2 (qu w u₁ o1).1
      obtain ⟨_,s2⟩:=ql w u₂ o2 0 L ⟨lR,hL.le⟩ ⟨hL.le,lR⟩ hL.ne
        (by rw [bZ,aP hL]) (qu w u₂ o2).1 (qu w u₂ o2).2
      have hj:=qh s1 s2 kr;rwa [kr]
 have qy : ∀ e : QK, (∃ d, n e.1.2.2 d (inr e) (inl (false,e.1.1))) ∧ (∃ d, n (L - e.1.2.2) d (inr
   e) (inl (true,e.1.2.1))) ∧ (∃ d, n e.1.2.2 d (inl (false,e.1.1)) (inr e)) ∧ (∃ d, n (L -
   e.1.2.2) d (inl (true,e.1.2.1)) (inr e)):=fun e => by
  have ho : QI e.1.1 e.1.2.1=true:=(QP _ _).mpr e.2.1
  have kw : e.1.2.2 ∈ Set.Icc 0 L:=⟨e.2.2.1.le,e.2.2.2.le⟩
  have kx : V8 e.1.1 e.1.2.1 ho e.1.2.2=inr e:=by unfold V8;rw [fD e.2.2]
  have jg : V8 e.1.1 e.1.2.1 ho 0=inl (false,e.1.1):=by simp [V8]
  have jf : V8 e.1.1 e.1.2.1 ho L=inl (true,e.1.2.1):=by unfold V8;simp [L,hL.not_ge]
  have k0 : e.1.2.2 < L:=e.2.2.2;have qm : 0 < e.1.2.2:=e.2.2.1
  exact ⟨ql e.1.1 e.1.2.1 ho e.1.2.2 0 kw ⟨lR,hL.le⟩ qm.ne'
   (by rw [zB,aK,aP qm]) kx jg, ql e.1.1 e.1.2.1 ho e.1.2.2 L kw ⟨hL.le,
   lR⟩ k0.ne (aP (by linarith [k0])) kx jf, ql e.1.1 e.1.2.1 ho 0 e.1.2.2 ⟨lR,
   hL.le⟩ kw qm.ne (by rw [bZ,aP qm]) jg kx, ql e.1.1 e.1.2.1 ho L e.1.2.2 ⟨hL.le,
   lR⟩ kw k0.ne' (by rw [M5, aP (by linarith [k0])]) jf kx⟩
 have ka : ∀ (e : QK) (v : QJ), (∃ d, n (QN e v) d (inr e) (inl v)) ∧ (∃ d, n (QN e v) d (inl v)
   (inr e)):=fun e v => by
  obtain ⟨⟨ky,g1⟩, ⟨σ2,g2⟩, ⟨σ3,g3⟩, ⟨σ4,g4⟩⟩:=qy e;unfold QN
  rcases lT (e.1.2.2 + (QM (false, e.1.1) v : ℝ) * L) (L - e.1.2.2 + (QM (true, e.1.2.1) v :
    ℝ) * L) with hl | hr
  · have kp : QN e v=e.1.2.2+(QM (false,e.1.1) v : ℝ)*L:=mN hl
    have qq : QM (false,e.1.1) v ≤ 2:=by
     have h1:=(QZ e v).2;rw [kp] at h1
     by_contra hgt;have h2 : (3:ℝ) ≤ QM (false,e.1.1) v:=n2.mpr (by omega)
     have h3 : 3*L=pI:=by dsimp only [L];ring
     nlinarith only [h1,h2,h3,e.2.2.1,hL]
    rw [mN hl]
    by_cases h0 : QM (false,e.1.1) v = 0
    · have hv:=QV.mp h0;subst hv;simp only [h0,Nat.cast_zero,zero_mul,aZ2]
      exact ⟨⟨ky, g1⟩, ⟨σ3, g3⟩⟩
    · obtain ⟨jj,gv⟩:=qk (false,e.1.1) v (by omega) qq
      obtain ⟨σv',gv'⟩:=qk v (false,e.1.1) (by rw [QT];omega) (by rwa [QT])
      dsimp only [QO] at gv gv'; refine ⟨qh g1 gv kp, ?_⟩; rw [QT v] at gv'; rw [aR]
      exact qh gv' g3 (by rw [V2.2.1,aR]; exact kp)
  · have kp : QN e v=L - e.1.2.2+(QM (true,e.1.2.1) v : ℝ)*L:=mK hr
    have qq : QM (true,e.1.2.1) v ≤ 2:=by
     have h1:=(QZ e v).2;rw [kp] at h1
     by_contra hgt;have h2 : (3:ℝ) ≤ QM (true,e.1.2.1) v:=n2.mpr (by omega)
     have h3 : 3*L=pI:=by dsimp only [L];ring
     have h4 : e.1.2.2 < L:=e.2.2.2;nlinarith only [h1,h2,h3,h4,hL]
    rw [mK hr]
    by_cases h0 : QM (true,e.1.2.1) v = 0
    · have hv:=QV.mp h0;subst hv;simp only [h0,Nat.cast_zero,zero_mul,aZ2]
      exact ⟨⟨σ2, g2⟩, ⟨σ4, g4⟩⟩
    · obtain ⟨jj,gv⟩:=qk (true,e.1.2.1) v (by omega) qq
      obtain ⟨σv',gv'⟩:=qk v (true,e.1.2.1) (by rw [QT];omega) (by rwa [QT])
      dsimp only [QO] at gv gv'; refine ⟨qh g2 gv kp, ?_⟩; rw [QT v] at gv'; rw [aR]
      exact qh gv' g4 (by rw [V2.2.1,aR]; exact kp)
 suffices ∃ d, n (QO ξ η) d ξ η by
  obtain ⟨d,_,h0,h1,hv,_,_⟩:=this;exact ⟨d,h0,h1,hv⟩
 cases ξ with
 | inl v₁ => cases η with
  | inl v₂ =>
   dsimp only [QO] at hpos hlt;have h1 : 1 ≤ QM v₁ v₂:=by
    by_contra h0;have : QM v₁ v₂ = 0:=by omega
    simp [this] at hpos
   have h2 : QM v₁ v₂ ≤ 2:=by
    by_contra h3;have h4 : (3:ℝ) ≤ QM v₁ v₂:=n2.mpr (by omega);nlinarith only [hlt,h4,pP]
   exact qk v₁ v₂ h1 h2
  | inr e => exact (ka e v₁).2
 | inr q9 => cases η with
  | inl v₂ => exact (ka q9 v₂).1
  | inr q0 =>
   by_cases h : q9.1.1=q0.1.1 ∧ q9.1.2.1=q0.1.2.1
   · have hd : QO (inr q9) (inr q0)=|q0.1.2.2 - q9.1.2.2|:=by
      dsimp only [QO]; rw [iP h, M5]
     have jb : q9.1.2.2 ≠ q0.1.2.2:=fun hs => by rw [hd,hs,bS,abs_zero] at hpos;linarith
     have ho : QI q9.1.1 q9.1.2.1=true:=(QP _ _).mpr q9.2.1
     have p2 : V8 q9.1.1 q9.1.2.1 ho q0.1.2.2 = inr q0:=by
      unfold V8; rw [fD q0.2.2]; exact gA inr (xS (xP h.1 (xP h.2 rfl)))
     exact ql q9.1.1 q9.1.2.1 ho q9.1.2.2 q0.1.2.2 ⟨q9.2.2.1.le, q9.2.2.2.le⟩ ⟨q0.2.2.1.le,
      q0.2.2.2.le⟩ jb hd.symm (fD q9.2.2) p2
   · have hd : QO (inr q9) (inr q0) =
      min (q0.1.2.2 + QN q9 (false,q0.1.1)) (L - q0.1.2.2 + QN q9 (true,q0.1.2.1)) := by
      dsimp only [QO]; exact iG h
     obtain ⟨_, _, ⟨σ3,g3⟩, ⟨σ4,g4⟩⟩:=qy q0
     rcases lT (q0.1.2.2 + QN q9 (false,q0.1.1)) (L - q0.1.2.2 + QN q9 (true,q0.1.2.1)) with
       hl | hr
     · obtain ⟨ky,g1⟩:=(ka q9 (false,q0.1.1)).1
       have kl : QO (inr q9) (inr q0) = QN q9 (false,q0.1.1) + q0.1.2.2:=by
        rw [hd, mN hl, aR]
       rw [kl]; exact qh g1 g3 kl
     · obtain ⟨ky,g1⟩:=(ka q9 (true,q0.1.2.1)).1;have kl : QO (inr q9) (inr q0) =
        QN q9 (true,q0.1.2.1) + (L - q0.1.2.2) := by
        rw [hd, mK hr, aR]
       rw [kl]; exact qh g1 g4 kl

/-- Berestovskii's theorem for `HeawoodCone`: since `HeawoodLink` has girth `6` and edge length `π /
3` (injectivity radius `π`), `HeawoodCone` is a complete `CAT(0)` space. -/
theorem heawoodCone_isCAT0 : IsCAT0 HeawoodCone := by
 have d : ∀ (ξ : QL) (j k : ℝ), 0 ≤ j → 0 ≤ k → let p : HeawoodCone:=if h : 0 < j then V4 ξ h else
  V3
  let q : HeawoodCone:=if h : 0 < k then V4 ξ h else V3
  ∃ g : ℝ → HeawoodCone, g 0=p ∧ g 1=q ∧ ∀ (z : HeawoodCone) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    dist z (g t) ^ 2 ≤ (1 - t) * dist z p ^ 2 + t * dist z q ^ 2 - t * (1 - t) * dist p q ^ 2 := by
  intro ξ j k y w p q;let q1 : ℝ → HeawoodCone:=fun r => if h : 0 < r then V4 ξ h else V3
  have n : ∀ (z : HeawoodCone) (r : ℝ), 0 ≤ r → dist z (q1 r)^2=z.1.2^2+r^2 - 2*z.1.2 * r *
    (match z.1.1 with | none => 0 | some ζ => cos (QO ζ ξ)) := by
   intro z r hr;dsimp only [q1];split_ifs with h
   · rcases hz : z.1.1 with _ | ζ
     · have ke : z=V3:=xS (xP hz (z.2.1 hz));rw [ke,dC,V6];change r^2=_;simp [V3]
     · have kd : z=V4 ζ (z.2.2 (by simp [hz])):=xS (xP hz rfl);conv_lhs => rw [kd]
       rw [V7]
   · have qz : r=0:=by linarith
     rw [V6, qz]; ring
  have qt : dist p q^2=(j - k)^2:=by
   change dist (q1 j) (q1 k)^2=_;rw [n (q1 j) k w];dsimp only [q1];split_ifs with h1
   · change j^2+k^2 - 2*j*k*cos (QO ξ ξ)=_;rw [V2.1,cos_zero];ring
   · have : j=0:=by linarith
     change (0 : ℝ) ^ 2 + k ^ 2 - 2 * 0 * k * 0 = _; rw [this]; ring
  refine ⟨fun t => q1 ((1 - t)*j+t*k),?_,?_,fun z t ht => ?_⟩
  · change q1 _=q1 j;congr 1;ring
  · change q1 _=q1 k;congr 1;ring
  · have kg : 0 ≤ (1 - t)*j+t*k:=aD (mO (by linarith [ht.2]) y) (mO
     ht.1 w); rw [n z _ kg, n z j y, n z k w, qt]; exact t5 (by ring)
 have m : ∀ p : HeawoodCone, (p=V3) ∨ ∃ (ξ : QL) (hr : 0 < p.1.2), p=V4 ξ hr:=fun p => by
  rcases h : p.1.1 with _ | ξ
  · exact Or.inl (xS (xP h (p.2.1 h)))
  · exact Or.inr ⟨ξ,p.2.2 (by simp [h]),xS (xP h rfl)⟩
 have qd : QL:=inl (false, ⟨fun _ => true,fun h => Bool.noConfusion (gF h 0)⟩);intro p q
 rcases m p with rfl | ⟨ξ,y,hp⟩
 · rcases m q with rfl | ⟨η,w,hq⟩
   · simpa using d qd 0 0 lR lR
   · obtain ⟨g,h0,h1,hc⟩:=d η 0 q.1.2 lR w.le
     simp only [lt_irrefl, ↓reduceDIte, fD w, ← hq] at h0 h1 hc; exact ⟨g, h0, h1, hc⟩
 · rcases m q with rfl | ⟨η,w,hq⟩
   · obtain ⟨g,h0,h1,hc⟩:=d ξ p.1.2 0 y.le lR
     simp only [fD y, lt_irrefl, ↓reduceDIte, ← hp] at h0 h1 hc; exact ⟨g, h0, h1, hc⟩
   · set j:=p.1.2;set k:=q.1.2;set v:=QO ξ η;rw [hp,hq]
     rcases eL (V2.2.2.1 ξ η).1 with hα0 | hα0
     · have hξη := V2.2.2.2.1 ξ η hα0.symm;subst hξη;obtain ⟨g,h0,h1,hc⟩:=d ξ j k y.le w.le
       simp only [fD y, fD w] at h0 h1 hc; exact ⟨g, h0, h1, hc⟩
     rcases eL (V2.2.2.1 ξ η).2 with hαpI | hαpI
     · let g : ℝ → HeawoodCone:=fun t =>
        let s:=(1 - t)*j - t*k
        if hs1 : 0 < s then V4 ξ hs1
        else if hs2 : 0 < -s then V4 η hs2
        else V3
       have h0 : g 0 = V4 ξ y:=by
        dsimp only [g];have : 0 < (1 - (0:ℝ))*j - 0*k:=by linarith
        rw [fD this]; exact xS (xP rfl (by dsimp only [V4];ring))
       have h1 : g 1 = V4 η w:=by
        dsimp only [g];have h1' : ¬(0 < (1 - (1:ℝ))*j - 1*k):=by linarith
        have h2' : 0 < -((1 - (1:ℝ))*j - 1*k):=by linarith
        rw [gD h1', fD h2']; exact xS (xP rfl (by dsimp only [V4];ring))
       have qt : dist (V4 ξ y) (V4 η w) ^ 2 = (j + k) ^ 2:=by
        rw [V7, show QO ξ η = Real.pi from hαpI, cos_pi]; ring
       refine ⟨g,h0,h1,fun z t ht => ?_⟩;rw [qt];set s:=(1 - t)*j - t*k
       have qg : (1 - t) * j ^ 2 + t * k ^ 2 - t * (1 - t) * (j + k) ^ 2 = s ^ 2:=by
        dsimp only [s]; ring
       rcases m z with rfl | ⟨ζ, hρ, hz⟩
       · dsimp only [g]; rw [dC V3 (V4 ξ y), dC V3 (V4 η w), V6, V6]
         change dist V3 _ ^ 2 ≤ (1 - t) * j ^ 2 + t * k ^ 2 - t * (1 - t) * (j + k) ^ 2
         rw [dC, V6, qg]
         by_cases h1' : 0 < s
         · rw [fD h1']; change s ^ 2 ≤ _; linarith
         · rw [gD h1']; by_cases h2' : 0 < -s
           · rw [fD h2']; change (-s) ^ 2 ≤ _; linarith
           · rw [gD h2'];change (0:ℝ)^2 ≤ _;linarith [qO s]
       · rw [hz, V7, V7]; have qn : pI ≤ QO ζ ξ + QO ζ η:=by
          have:=V2.2.2.2.2 ξ ζ η;rw [V2.2.1 ξ ζ] at this;linarith
         have ql : cos (QO ζ ξ) + cos (QO ζ η) ≤ 0:=by
          have:=cL (show 0 ≤ pI - QO ζ ξ
            by linarith [(V2.2.2.1 ζ ξ).2]) (V2.2.2.1 ζ η).2 (by linarith)
          rw [cB] at this; linarith
         set ρ := z.1.2;dsimp only [g]
         by_cases h1' : 0 < s
         · rw [fD h1',V7];have : 0 ≤ 2 * ρ * t * k * (-(cos (QO ζ ξ) + cos (QO ζ η))) :=
            mO (mO (mO (by positivity) ht.1) w.le) (by linarith)
           dsimp only [s] at *; linarith
         · rw [gD h1']; by_cases h2' : 0 < -s
           · rw [fD h2', V7]
             have : 0 ≤ 2 * ρ * (1 - t)*j*(-(cos (QO ζ ξ)+cos (QO ζ η))):=mO
               (mO (mO (by positivity) (by linarith [ht.2])) y.le) (by linarith)
             dsimp only [s] at *; linarith
           · have qq : s=0:=by linarith
             have : 0 ≤ 2 * ρ * t*k*(-(cos (QO ζ ξ)+cos (QO ζ η))):=mO (mO
              (mO (by positivity) ht.1) w.le) (by linarith); rw [gD h2']
             have kf : s^2=0:=by rw [qq];norm_num
             have q2 : 0 ≤ (1 - t)*j^2+t*k^2 - t*(1 - t)*(j+k)^2:=by linarith
             have qf : (1 - t)*j*cos (QO ζ ξ)+t*k*cos (QO ζ η) ≤ 0:=by
              have h1 : (1 - t)*j=t*k:=by dsimp only [s] at qq;linarith only [qq]
              rw [h1];nlinarith only [this,ht.1,w,hρ]
             rw [V6];change ρ^2 ≤ (1 - t)*(ρ^2+j^2 - 2*ρ*j*cos (QO ζ ξ))+
              t*(ρ^2+k^2 - 2*ρ*k*cos (QO ζ η)) - t*(1 - t)*(j+k)^2
             nlinarith only [q2,qf,hρ]
     · obtain ⟨σ,hσ0,hσv,hσ_vc⟩:=Vh ξ η hα0 hαpI;have hsinα : 0 < sin v:=sP hα0 hαpI
       have c : ∀ t ∈ Set.Icc (0:ℝ) 1, let mx:=(1 - t)*j+t*k*cos v
        let my:=t*k*sin v;let rt:=sqrt (mx^2+my^2)
        0 < rt ∧ ∃ u ∈ Set.Icc 0 v, rt * sin (v - u) = (1 - t) * j * sin v ∧ rt * sin u = t * k *
          sin v ∧
         (t = 0 → u = 0) ∧ (t = 1 → u = v) := by
        intro t ht mx my rt;have hmy : 0 ≤ my:=mO (mO ht.1 w.le) hsinα.le
        have qr : mx ^ 2 + my ^ 2 = (1 - t) * j ^ 2 + t * k ^ 2 -
          t * (1 - t) * (j ^ 2 + k ^ 2 - 2 * j * k * cos v) := by
         dsimp only [mx, my]; linear_combination t ^ 2 * k ^ 2 * cQ v
        have b : 0 < rt:=qP.mpr (by
         by_cases qm : t = 0
         · dsimp only [mx, my]; rw [qm]; norm_num; positivity
         · have : 0 < my:=mP (mP (t3 ht.1 (nY qm)) w) hsinα
           positivity)
        have qb : rt^2=mx^2+my^2:=sQ (by positivity)
        have q5 : mx/rt ≤ 1:=(div_le_one b).mpr (by nlinarith only [qb,qO my,b])
        have q6 : cos v ≤ mx/rt:=by
         rw [le_div_iff₀ b]; have kk : (mx - rt * cos v) * (mx + rt * cos v) =
          (1 - t) * j * ((1 - t) * j + 2 * t * k * cos v) * sin v ^ 2 := by
          have qp : sin v^2=1 - cos v^2:=by linarith [cQ v]
          calc
           (mx - rt * cos v) * (mx + rt * cos v)
           = mx ^ 2 - rt ^ 2 * cos v ^ 2:=by ring
           _ = mx ^ 2 * (1 - cos v ^ 2) - my ^ 2 * cos v ^ 2:=by rw [qb];ring
           _ = (mx ^ 2 - (t * k * cos v) ^ 2) * sin v ^ 2:=by dsimp only [my];rw [← qp];ring
           _ = (1 - t) * j * ((1 - t) * j + 2 * t * k * cos v) * sin v ^ 2 := by
            dsimp only [mx]; ring
         by_cases k0 : 0 ≤ cos v
         · have qo : 0 ≤ t*k*cos v:=mO (mO ht.1 w.le) k0
           have qc : 0 ≤ mx:=aD (mO (by linarith [ht.2]) y.le) qo
           have qs : 0 ≤ (mx - rt * cos v) * (mx + rt * cos v):=by
            rw [kk]; exact mO (mO (mO (by linarith [ht.2]) y.le) (aD
             (mO (by linarith [ht.2]) y.le) (by linarith))) (qO _)
           have kh : 0 ≤ rt*cos v:=mO b.le k0
           by_cases q2 : 0 < mx + rt * cos v
           · linarith [nonneg_of_mul_nonneg_left qs q2]
           · linarith
         · by_cases qc : 0 ≤ mx
           · nlinarith only [b,k0,qc]
           · have qy : mx ^ 2 ≤ (rt * cos v) ^ 2:=by
              rw [mW,qb];have qp : sin v^2=1 - cos v^2:=by linarith [cQ v]
              have h1 : mx ^ 2 * sin v ^ 2 ≤ (my * cos v) ^ 2:=by
               dsimp only [my]
               rw [show (t * k * sin v * cos v) ^ 2 = (t * k * cos v) ^ 2 * sin v ^ 2 by ring]
               refine mR ?_ (qO _); have : t * k * cos v ≤ mx:=by
                dsimp only [mx]; linarith [mO (by linarith [ht.2] : 0 ≤ 1 - t) y.le]
               nlinarith only [this, qc]
              nlinarith only [qp, h1, qO (my * cos v)]
             have qu : rt*cos v ≤ 0:=mul_nonpos_of_nonneg_of_nonpos b.le (by linarith)
             nlinarith only [qy, qu, qc, qO (mx + rt * cos v)]
        have qw : mx/rt ∈ Set.Icc (cos v) (cos 0):=by rw [cos_zero];exact ⟨q6,q5⟩
        obtain ⟨u,hu,qx⟩:=intermediate_value_Icc' hα0.le continuous_cos.continuousOn qw
        have qj : rt*cos u=mx:=by rw [qx];field_simp [b.ne']
        have qa : 0 ≤ sin u:=sG hu.1 (hu.2.trans hαpI.le)
        have q3 : rt * sin u = my:=by
         have h1 : (rt * cos u) ^ 2 + (rt * sin u) ^ 2 = rt ^ 2:=by
          linear_combination rt ^ 2 * cQ u
         have qy : (rt*sin u)^2=my^2:=by rw [qj,qb] at h1;linarith
         have qz : 0 ≤ rt*sin u:=mO b.le qa;nlinarith only [qy,qz,hmy,qO (rt*sin u - my)]
        have q4 : rt * sin (v - u) = (1 - t) * j * sin v:=by
         rw [sin_sub]
         calc
          rt * (sin v * cos u - cos v * sin u)
          = sin v * (rt * cos u) - cos v * (rt * sin u):=by ring
          _ = sin v * mx - cos v * my:=by rw [qj,q3]
          _ = (1 - t) * j * sin v:=by dsimp only [mx,my];ring
        refine ⟨b, u, hu, q4, q3, fun qm => ?_, fun ht1 => ?_⟩
        · have : cos u = 1:=by
           rw [qx]; dsimp only [rt, mx, my]; rw [qm]; simp [sqrt_sq y.le, y.ne']
          by_contra hne;have:=Real.cos_lt_cos_of_nonneg_of_le_pi lR (hu.2.trans hαpI.le)
           (t3 hu.1 (nY hne)); rw [cos_zero] at this; linarith
        · have : cos u = cos v:=by
           rw [qx]; dsimp only [rt, mx, my]; rw [ht1]
           have h1 : sqrt (((1 - 1) * j + 1 * k * cos v) ^ 2 + (1 * k * sin v) ^ 2) = k:=by
            rw [show ((1 - (1 : ℝ)) * j + 1 * k * cos v) ^ 2 + (1 * k * sin v) ^ 2 = k ^ 2 by
             linear_combination k ^ 2 * cQ v]
            exact sqrt_sq w.le
           rw [h1]; simp [w.ne']
          by_contra hne;have:=Real.cos_lt_cos_of_nonneg_of_le_pi hu.1 hαpI.le (t3 hu.2 hne)
          linarith
       let g : ℝ → HeawoodCone:=fun t =>
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then V4 (σ (Classical.choose (c t ht).2)) (c t ht).1
        else V3
       have kc : (0:ℝ) ∈ Set.Icc (0:ℝ) 1:=⟨lR,z1⟩
       have kb : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨z1, lR⟩; have h0 : g 0 = V4 ξ y:=by
        dsimp only [g];rw [fD kc];have sp:=cX (c 0 kc).2
        apply xS; refine xP (gA Option.some ?_) ?_
        · rw [sp.2.2.2.1 rfl, hσ0]
        · change sqrt (((1 - 0) * j + 0 * k * cos v) ^ 2 + (0 * k * sin v) ^ 2) = j
          simp [sqrt_sq y.le]
       have h1 : g 1 = V4 η w:=by
        dsimp only [g];rw [fD kb];have sp:=cX (c 1 kb).2
        apply xS; refine xP (gA Option.some ?_) ?_
        · rw [sp.2.2.2.2 rfl, hσv]
        · change sqrt (((1 - 1) * j + 1 * k * cos v) ^ 2 + (1 * k * sin v) ^ 2) = k
          rw [show ((1 - (1 : ℝ)) * j + 1 * k * cos v) ^ 2 + (1 * k * sin v) ^ 2 = k ^ 2 by
           linear_combination k ^ 2 * cQ v]
          exact sqrt_sq w.le
       refine ⟨g, h0, h1, fun z t ht => ?_⟩; dsimp only [g]; rw [fD ht]
       set u:=Classical.choose (c t ht).2
       obtain ⟨hu,q4,q3,_,_⟩:=cX (c t ht).2;set rt:=(c t ht).1
       set R:=sqrt (((1 - t)*j+t*k*cos v)^2+(t*k*sin v)^2)
       have q8 : R ^ 2 = (1 - t) * j ^ 2 + t * k ^ 2 -
        t * (1 - t) * dist (V4 ξ y) (V4 η w) ^ 2 := by
        rw [V7, show R ^ 2 = ((1 - t) * j + t * k * cos v) ^ 2 + (t * k * sin v) ^ 2 from sQ
          (by positivity)]; change ((1 - t) * j + t * k * cos v) ^ 2 + (t * k * sin v) ^ 2 = (1 - t)
          * j ^ 2 + t * k ^ 2 - t * (1 - t) * (j ^ 2 + k ^ 2 - 2 * j * k * cos v)
        linear_combination t ^ 2 * k ^ 2 * cQ v
       rcases m z with rfl | ⟨ζ, hρ, hz⟩
       · rw [dC V3, dC V3 (V4 ξ y), dC V3 (V4 η w), V6, V6, V6]; exact t5 q8
       · rw [hz,V7,V7,V7];have q7:=Vb hα0 hαpI (hσ_vc ζ) hu;rw [hσ0,hσv] at q7
         have qv : (1 - t) * j * cos (QO ζ ξ) + t * k * cos (QO ζ η) ≤ R * cos (QO ζ (σ u)):=by
          have hm:=mL q7 (show 0 ≤ R by positivity)
          change R * sin (v - u) = _ at q4; change R * sin u = _ at q3
          have kj : R * (sin (v - u) * cos (QO ζ ξ) + sin u * cos (QO ζ η)) = sin v * ((1 - t) * j *
            cos (QO ζ ξ) +
            t * k * cos (QO ζ η)) := by
           calc
            R * (sin (v - u) * cos (QO ζ ξ) + sin u * cos (QO ζ η))
            = (R * sin (v - u)) * cos (QO ζ ξ) + (R * sin u) * cos (QO ζ η):=by ring
            _ = sin v * ((1 - t) * j * cos (QO ζ ξ) + t*k*cos (QO ζ η)):=by rw [q4,q3];ring
          exact mF2 (by linarith) hsinα
         have qe : dist (V4 ξ y) (V4 η w)^2=j^2+k^2 - 2*j*k*cos v:=V7 ξ η y w
         change z.1.2 ^ 2 + R ^ 2 - 2 * z.1.2 * R * cos (QO ζ (σ u)) ≤ (1 - t) * (z.1.2 ^ 2 + j ^ 2
          - 2 * z.1.2 * j * cos (QO ζ ξ)) + t * (z.1.2 ^ 2 + k ^ 2 - 2 * z.1.2 * k * cos (QO ζ η)) -
          t * (1 - t) * dist (V4 ξ y) (V4 η w) ^ 2; nlinarith only [q8, qe, hρ, qv]

/-- For every `n ≥ 3`, the canonical Fano embedding `f : Cube n → HeawoodCone` has `cubeVariance f =
7 / 8` and `posHalfCubeEnergy f = 63 / 64 = (9 / 8) * cubeVariance f`, strictly violating
constant-`1` positive-half-cube Bessel in a complete `CAT(0)` space. -/
theorem heawoodCone_posHalf_exceeds {n : ℕ} (hn : 3 ≤ n) :
    ∃ f : Cube n → HeawoodCone, cubeVariance f = 7/8 ∧ posHalfCubeEnergy f = 63/64 ∧
      posHalfCubeEnergy f = (9/8) * cubeVariance f := by
 let z3 : J 3:=fun _ => false;let d : J 3 → HeawoodCone:=fun x =>
  if hx : x=z3 then V3 else V4 (inl (false,⟨x,hx⟩)) zL
 have j : Fintype.card QH=7:=by
  have : Fintype.card QH+1=Fintype.card (J 3):=by simp [Fintype.card_subtype_compl]
  rw [Pe] at this;omega
 have q0 : ∀ w : QH, (univ.filter (fun u : QH => QI u w=true)).card=3:=fun w => by
  have h1 : (univ.filter (fun u : J 3 =>
   (!yX (yX (u 0 && w.1 0) (u 1 && w.1 1)) (u 2 && w.1 2))=true)).card=4:=by
   let e3 : Bool × Bool × Bool ≃ J 3 :=
    { toFun:=fun ⟨b0,b1,b2⟩ i => match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2
      invFun:=fun u => (u 0,u 1,u 2)
      left_inv:=fun ⟨_,_,_⟩ => rfl
      right_inv:=fun u => by ext i;fin_cases i <;> rfl }
   have hc : (univ.filter (fun u : J 3 => (!yX (yX (u 0 && w.1 0) (u 1 && w.1 1)) (u
     2 && w.1 2)) = true)).card = ∑ u : J 3, if (!yX (yX (u 0 && w.1 0) (u 1 && w.1
     1)) (u 2 && w.1 2))=true then 1 else 0:=cF _ _
   rw [hc, ← fE e3 (fun p => if (!yX (yX (e3 p 0 && w.1 0) (e3 p 1 && w.1
     1)) (e3 p 2 && w.1 2)) = true then 1 else 0) _ (fun _ => rfl)]
   simp only [fP,fB,e3];have hw : ¬(w.1 0=false ∧ w.1 1 =
    false ∧ w.1 2=false):=fun ⟨a,b,c⟩ => w.2 (funext fun i => by fin_cases i <;> assumption)
   cases c0 : w.1 0 <;> cases c1 : w.1 1 <;> cases c2 : w.1 2 <;> simp_all
  have h2 : (univ.filter (fun u : J 3 => (!yX (yX (u 0 && w.1 0) (u 1 && w.1 1)) (u 2
    && w.1 2)) = true)).card =
   (univ.filter (fun u : QH => QI u w=true)).card+1:=by
   have q3 : z3 ∈ univ.filter (fun u : J 3 =>
    (!yX (yX (u 0 && w.1 0) (u 1 && w.1 1)) (u 2 && w.1 2)) = true) := by
    simp [z3]
   rw [← card_erase_add_one q3];congr 1
   refine card_bij (fun u hu => (⟨u,(mE.mp hu).1⟩ : QH)) (fun u hu => mF.mpr
     ⟨mV _, by
     have:=(mF.mp (mE.mp hu).2).2;exact this⟩)
    (fun _ _ _ _ h => gA Subtype.val h)
    (fun u hu => ⟨u.1, mE.mpr ⟨u.2, mF.mpr ⟨mV _, (mF.mp hu).2⟩⟩, rfl⟩)
  omega
 have qr : cos (pI/3)=1/2:=cos_pi_div_three
 have qv : sin (pI/3)=sqrt 3/2:=sin_pi_div_three
 have qq : cos (2*(pI/3))=-1/2:=by
  rw [show 2*(Real.pi/3)=Real.pi - Real.pi/3 by ring,cB,qr];ring
 have qu : sin (2*(pI/3))=sqrt 3/2:=by
  rw [show 2*(Real.pi/3)=Real.pi - Real.pi/3 by ring,sin_pi_sub,qv]
 have qh : ∀ s : ℝ, cos (2*(pI/3) - s)=-(1/2)*cos s+(sqrt 3/2)*sin s:=fun s
   => by
  rw [cos_sub,qq,qu];ring
 have qg : ∀ s : ℝ, cos (2*(pI/3)+s)=-(1/2)*cos s - (sqrt 3/2)*sin s:=fun s
   => by
  rw [cos_add,qq,qu];ring
 have q2 : ∀ (S : Finset QH) (ζ : QL), (S=univ → ∑ u ∈ S, cos (QO ζ (inl (false,u))) ≤ 0) ∧ (∀ w
   : QH, S=univ.filter (fun u => QI u w=true) →
   ∑ u ∈ S, cos (QO ζ (inl (false,u))) ≤ 3/2):=by
  intro S ζ
  have q4 : ∀ (p : QH → Prop) [DecidablePred p] (a b : ℝ) (T : Finset QH), (∀ u ∈ T, cos (QO ζ (inl
    (false,u))) = if p u then a else b) → ∑ u ∈ T, cos (QO ζ (inl (false,u))) =
    ((T.filter p).card : ℝ) * a + (T.card - (T.filter p).card : ℝ) * b := by
   intro p _ a b T hf;have hd : Disjoint (T.filter p) (T.filter (fun u => ¬p u)) :=
     dF.mpr fun _ _ x y => y x
   have hu : T.filter p ∪ T.filter (fun u => ¬p u)=T:=fU p T
   have qf : (T.filter (fun u => ¬p u)).card=T.card - (T.filter p).card:=by
    have:=cU hd;rw [hu] at this;omega
   have k0 : (T.filter p).card ≤ T.card:=card_filter_le _ _;conv_lhs => rw [← hu]
   rw [sU hd, sC rfl fun u hu => (hf u (mF.mp hu).1).trans (iP
    (mF.mp hu).2), sC rfl fun u hu => (hf u (mF.mp hu).1).trans (iG
    (mF.mp hu).2), sK, sK, nM, nM, qf, nB k0]
  cases ζ with
  | inl v =>
   rcases v with ⟨b,z⟩;cases b
   · have q8 : ∀ u : QH, cos (QO (inl (false, z)) (inl (false, u))) = if u = z then 1 else -1 / 2 :=
      fun u => by
      by_cases h : u = z
      · subst h; simp [QO, QS]
      · have : QM (false,z) (false,u) = 2:=by
         unfold QM; rw [iG (fun k => h (pJ k).2.symm), iP rfl]
        dsimp only [QO]; rw [this, iG h]; push_cast; exact qq
     refine ⟨fun hS => ?_, fun w hS => ?_⟩
     · rw [hS, q4 (· = z) 1 (-1/2) univ fun u _ => q8 u]
       have hc1' : (univ.filter (fun u : QH => u = z)).card = 1:=by
        rw [← card_singleton z]; congr 1; ext u; simp
       rw [hc1']; simp [j]; norm_num
     · rw [hS, q4 (· = z) 1 (-1/2) _ fun u _ => q8 u, q0 w]
       have : ((univ.filter (fun u => QI u w=true)).filter (· = z)).card ≤ 1:=(card_le_card
         (filter_subset_filter _ (subset_univ _))).trans (by
          have he : univ.filter (fun u : QH => u=z)={z}:=by ext u;simp
          rw [he, card_singleton])
       have hr : (((univ.filter (fun u => QI u w = true)).filter (· = z)).card : ℝ) ≤ 1:=by
        exact_mod_cast this
       push_cast; linarith
   · have q8 : ∀ u : QH, cos (QO (inl (true,z)) (inl (false,u)))=if QI u z=true then 1/2
      else -1:=fun u => by
      by_cases h : QI u z = true
      · have : QM (true,z) (false,u) = 1:=by
         unfold QM; simp only [Prod.mk.injEq, reduceCtorEq, fA, ↓reduceIte]; rw [QQ, iP h]
        dsimp only [QO]; rw [this, iP h]; simp [qr]
      · have : QM (true,z) (false,u) = 3:=by
         unfold QM; simp only [Prod.mk.injEq, reduceCtorEq, fA, ↓reduceIte]; rw [QQ, iG h]
        dsimp only [QO]; rw [this, iG h]
        rw [show (3 : ℕ) * (Real.pi/3) = Real.pi by push_cast; ring, cos_pi]
     refine ⟨fun hS => ?_, fun w hS => ?_⟩
     · rw [hS, q4 (fun u => QI u z = true) (1/2) (-1) univ fun u _ => q8 u, q0 z]
       simp [j]; norm_num
     · rw [hS, sC rfl fun u _ => q8 u]
       calc
        ∑ u ∈ univ.filter (fun u => QI u w = true), (if QI u z = true then (1/2 : ℝ) else -1)
        ≤ ∑ _u ∈ univ.filter (fun u => QI u w=true), (1/2:ℝ):=sL fun _ _ => by
         split_ifs <;> norm_num
        _ = 3/2:=by simp [q0 w];norm_num
  | inr e =>
   set s:=e.1.2.2;have g : 0 < cos s ∧ 0 < sin s ∧ sin s < sqrt 3/2:=by
    refine ⟨cos_pos_of_mem_Ioo ⟨by linarith [e.2.2.1, pP],
     by linarith [e.2.2.2, pP]⟩,
     sP e.2.2.1 (by linarith [e.2.2.2,pP]), ?_⟩
    rw [← qv];have:=Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [e.2.2.1,pP])
     (by linarith [pP]) e.2.2.2; exact this
   have q6 : QI e.1.1 e.1.2.1=true:=(QP _ _).mpr e.2.1
   have q8 : ∀ u : QH, cos (QO (inr e) (inl (false,u)))=if u=e.1.1 then cos s else if QI u
     e.1.2.1=true then cos (2*(pI/3) - s) else cos (2*(pI/3)+s):=fun u => by
    dsimp only [QO]; rcases QY e (false,u) with ⟨h, hr⟩ | ⟨h, _⟩ | ⟨_, hne, hw, hr⟩ |
     ⟨_, hne, hw, hr⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rw [← (pJ h).2, iP rfl, hr]
    · cases h
    · rw [iG hne, QQ, iP hw, hr]
    · rw [iG hne, QQ, iG (by simp [hw]), hr]
    · cases h
    · cases h
   have q7 : ∀ T : Finset QH, let c1 : ℝ:=if e.1.1 ∈ T then 1 else 0
    let c2 : ℝ:=((T.filter (fun u => QI u e.1.2.1=true)).card : ℝ) - c1
    let c3 : ℝ:=(T.card : ℝ) - ((T.filter (fun u => QI u e.1.2.1 = true)).card : ℝ)
    ∑ u ∈ T, cos (QO (inr e) (inl (false,u))) = c1 * cos s + c2 * cos (2 * (pI/3) - s) +
      c3 * cos (2 * (pI/3) + s) := by
    intro T c1 c2 c3
    have hpt' : ∀ u : QH, cos (QO (inr e) (inl (false,u))) = cos (2 * (pI/3) + s) + (if QI u
      e.1.2.1 = true then cos (2 * (pI/3) - s) - cos (2 * (pI/3) + s) else 0) + (if u
      = e.1.1 then cos s - cos (2 * (pI/3) - s) else 0):=fun u => by
     rw [q8 u]; by_cases h1 : u = e.1.1
     · subst h1; simp [q6]
     · by_cases h2 : QI u e.1.2.1 = true <;> simp [h1, h2]
    simp_rw [hpt', sA, ← sF, sK, nM]
    have ka : ((T.filter (· = e.1.1)).card : ℝ) = c1:=by
     dsimp only [c1]; by_cases h : e.1.1 ∈ T
     · have : T.filter (· = e.1.1) = {e.1.1}:=by
        ext u; simp only [mF, f9]; exact ⟨fun h1 => h1.2, fun h1 => ⟨h1 ▸ h, h1⟩⟩
       simp [h, this]
     · have : T.filter (· = e.1.1) = ∅:=by
        ext u; simp only [mF, G5, iff_false]; rintro ⟨hu, rfl⟩; exact h hu
       simp [h, this]
    rw [ka]; dsimp only [c2, c3]; ring
   have qn : sqrt 3*(sqrt 3/2)=3/2:=by
    rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]
   have t : 0 < sqrt 3:=qP.mpr (by norm_num);refine ⟨fun hS => ?_,fun w hS => ?_⟩
   · rw [hS,q7 univ];simp only [mV, ↓reduceIte, cV, j, q0 e.1.2.1, nC,
      qh, qg]; nlinarith only [g.1,g.2.1,t]
   · set T:=univ.filter (fun u : QH => QI u w=true);rw [hS,q7 T,q0 w,qh,qg]
     by_cases hw : w = e.1.2.1
     · have qc : e.1.1 ∈ T:=mF.mpr ⟨mV _,hw ▸ q6⟩
       have qm : (T.filter (fun u => QI u e.1.2.1 = true)).card = 3:=by
        have : T.filter (fun u => QI u e.1.2.1=true)=T:=by ext u;simp [T,hw]
        rw [this, q0 w]
       simp only [qc, ↓reduceIte, qm, nC]
       have : 1 * cos s + (3 - 1) * (-(1/2) * cos s + sqrt 3/2 * sin s) + (3 - 3) * (-(1/2) *
         cos s - sqrt 3/2 * sin s) = sqrt 3 * sin s := by
        ring
       rw [this]; nlinarith only [g.2.2,t,qn]
     · have qm : (T.filter (fun u => QI u e.1.2.1 = true)).card = 1:=by
        obtain ⟨qk, qd, qx⟩ := QR hw; have : T.filter (fun u => QI u e.1.2.1 = true) = {qk}:=by
         ext u; simp only [T, mF, mV, tA, f9, QQ u]; exact ⟨fun h => qx u h, fun h => h ▸ qd⟩
        simp [this]
       rw [qm]; push_cast
       by_cases qc : e.1.1 ∈ T <;> simp only [qc, ↓reduceIte] <;>
        nlinarith only [g.1,g.2.1,t]
 have m : ∀ q : HeawoodCone, ∑ x : J 3, dist (d x) q^2 =
   q.1.2^2+∑ u : QH, dist (V4 (inl (false,u)) zL) q^2:=by
  intro q;rw [← aE _ _ (mV z3),show d z3=V3 from fD rfl,dC V3 q,V6]
  refine gA (q.1.2^2 + ·) (sum_bij (fun x hx => (⟨x,(mE.mp hx).1⟩ : QH)) (fun _ _ =>
   mV _) (fun _ _ _ _ h => gA Subtype.val h) (fun u _ => ⟨u.1, mE.mpr ⟨u.2,
   mV _⟩, xS rfl⟩) fun x hx => by simp [d,(mE.mp hx).1])
 have qj : barycenter d=V3:=by
  refine P4 heawoodCone_isCAT0 fun q => ?_;rw [m V3,m q];have hl : (V3.1.2)^2 +
   ∑ u : QH, dist (V4 (inl (false,u)) zL) V3^2=7:=by
   simp_rw [V6];change (0:ℝ)^2+∑ _ : QH, (1:ℝ)^2=7;simp [j]
  rw [hl];rcases hq : q.1.1 with _ | ζ
  · have : q=V3:=xS (xP hq (q.2.1 hq));rw [this,hl]
  · have hρ : 0 < q.1.2:=q.2.2 (by simp [hq]);have qo : q=V4 ζ hρ := xS (xP hq rfl)
    have hr : ∀ u : QH, dist (V4 (inl (false,u)) zL) q ^ 2 = 1 + q.1.2 ^ 2 - 2 * q.1.2 *
      cos (QO ζ (inl (false,u))):=fun u => by
     conv_lhs => rw [qo]
     rw [V7, V2.2.1]; ring
    simp_rw [hr,sB,sA,← mS];simp only [sK,cV,j,nM,nC]
    linarith only [mL ((q2 univ ζ).1 rfl) (V5 q),qO q.1.2]
 have ql : cubeVariance d=7/8:=by
  unfold cubeVariance;rw [qj,m V3]
  simp_rw [V6];change ((2:ℝ)^3)⁻¹ * ((0:ℝ)^2+∑ _ : QH, (1:ℝ)^2)=_
  simp [j];norm_num
 have qe : ∀ A : Finset (Fin 3), A.Nonempty → dist (subsetBarycenter d (posHalf A)) V3^2=9/64:=by
  intro A hA;let wA_fn : J 3:=fun i => if i ∈ A then true else false
  have qb : wA_fn ≠ z3:=by
   obtain ⟨i,hi⟩:=hA;intro h;have:=gF h i;simp [wA_fn,z3,hi] at this
  let wA : QH:=⟨wA_fn,qb⟩;let SA : Finset QH:=univ.filter (fun u => QI u wA=true)
  have q5 : ∀ u : J 3, walshChar A u=1 ↔
   (!yX (yX (u 0 && wA_fn 0) (u 1 && wA_fn 1)) (u 2 && wA_fn 2))=true:=by
   intro u;unfold walshChar
   have ke : ∏ i ∈ A, (if u i=true then (-1 : ℤ) else 1)=(if (0 : Fin 3) ∈ A ∧ u 0=true then
     -1 else 1) * (if (1 : Fin 3) ∈ A ∧ u 1 = true then -1 else 1) *
    (if (2 : Fin 3) ∈ A ∧ u 2 = true then -1 else 1) := by
    have kd : A=univ.filter (fun i : Fin 3 => i ∈ A):=by ext i;simp
    conv_lhs => rw [kd]
    rw [prod_filter, Fin.prod_univ_three]
    have qz (i : Fin 3) : (if i ∈ A then if u i=true then (-1:ℤ) else 1 else 1)=
     if i ∈ A ∧ u i=true then -1 else 1:=by by_cases h : i ∈ A <;> simp [h]
    rw [qz 0,qz 1,qz 2]
   have kc : ∀ a0 a1 a2 u0 u1 u2 : Bool, ((if a0=true ∧ u0=true then (-1 : ℤ) else 1)*(if a1 =
     true ∧ u1 = true then -1 else 1) * (if a2 = true ∧ u2 = true then -1 else 1) = 1) ↔
     ((!yX (yX (u0 && a0) (u1 && a1)) (u2 && a2))=true):=fun a b c p q r => by
     simp only [show ∀ x y, (if x=true ∧ y=true then (-1:ℤ) else 1)=if y && x then -1 else 1 from
      fun x y => by cases x <;> simp]; cases p && a <;> cases q && b <;> cases r && c <;> simp
   rw [ke];dsimp only [wA_fn]
   by_cases a0 : (0 : Fin 3) ∈ A <;> by_cases a1 : (1 : Fin 3) ∈ A <;>
    by_cases a2 : (2 : Fin 3) ∈ A
   all_goals
    have h6:=kc (if (0 : Fin 3) ∈ A then true else false) (if (1 : Fin 3) ∈ A then true else
      false) (if (2 : Fin 3) ∈ A then true else false) (u 0) (u 1) (u 2)
    simp only [a0, a1, a2, ↓reduceIte, bF] at h6
    simpa only [QI, wA, wA_fn, a0, a1, a2, ↓reduceIte] using h6
  have q1 : ∀ q : HeawoodCone, ∑ x ∈ posHalf A, dist (d x) q^2 =
    q.1.2 ^ 2 + ∑ u ∈ SA, dist (V4 (inl (false,u)) zL) q ^ 2 := by
   intro q;have q3 : z3 ∈ posHalf A:=mF.mpr ⟨mV _,by simp [walshChar,z3]⟩
   rw [← aE _ _ q3,show d z3=V3 from fD rfl,dC V3 q,V6];congr 1
   refine sum_bij (fun x hx => (⟨x,(mE.mp hx).1⟩ : QH)) (fun x hx => mF.mpr
     ⟨mV _, (q5 x).mp (mF.mp (mE.mp hx).2).2⟩) (fun _ _ _ _ h => gA
     Subtype.val h) (fun u hu => ⟨u.1, mE.mpr ⟨u.2, mF.mpr ⟨mV _, (q5 u.1).mpr
     (mF.mp hu).2⟩⟩, xS rfl⟩) fun x hx => by
    simp [d, (mE.mp hx).1]
  let pA : HeawoodCone:=V4 (inl (true,wA)) (by norm_num : (0:ℝ) < 3/8)
  have qy : subsetBarycenter d (posHalf A)=pA:=by
   have _ : Nonempty {y : J 3 // y ∈ posHalf A}:=(Pl A).to_subtype
   refine P4 heawoodCone_isCAT0 fun q => ?_;rw [uA, sT (posHalf A) (fun x =>
    dist (d x) pA ^ 2), sT (posHalf A) (fun x => dist (d x) q ^ 2), q1 pA, q1 q]
   have qa : pA.1.2^2 + ∑ u ∈ SA, dist (V4 (inl (false,u)) zL) pA ^ 2 = 3 - 9/16:=by
    have q8 : ∀ u ∈ SA, dist (V4 (inl (false,u)) zL) pA ^ 2 = 1 + (3/8 : ℝ) ^ 2 - 2 * 1
      * (3/8)*(1/2):=fun u hu => by
     dsimp only [pA];rw [V7];have ho:=(mF.mp hu).2
     have : QM (false,u) (true,wA)=1:=by simp [QM,ho]
     dsimp only [QO]; rw [this]; simp [qr]
    rw [sC rfl q8]; simp [pA, V4, SA, q0 wA]; norm_num
   rw [qa];rcases hq : q.1.1 with _ | ζ
   · have qz : q=V3:=xS (xP hq (q.2.1 hq));rw [qz];simp_rw [V6]
     have qs : V3.1.2 ^ 2 + ∑ u ∈ SA, ((V4 (inl (false,u)) zL).1.2) ^ 2 = 3:=by
      change (0 : ℝ) ^ 2 + ∑ _ ∈ SA, (1 : ℝ) ^ 2 = 3; simp [SA, q0 wA]
     rw [qs]; norm_num
   · have hρ : 0 < q.1.2:=q.2.2 (by simp [hq]);have qo : q=V4 ζ hρ := xS (xP hq rfl)
     have q8 : ∀ u ∈ SA, dist (V4 (inl (false,u)) zL) q ^ 2 = 1 + q.1.2 ^ 2 - 2 * q.1.2 *
       cos (QO ζ (inl (false,u))):=fun u _ => by
      conv_lhs => rw [qo]
      rw [V7, V2.2.1]; ring
     rw [sC rfl q8]; simp only [sB, sA, ← mS, sK, SA, q0 wA, nM, nC];have kb:=(q2 SA ζ).2 wA rfl
     have hq : 4*q.1.2^2 - 2*q.1.2*(3/2)+9/16=(2*q.1.2 - 3/4)^2:=by ring
     linarith only [mL kb (V5 q),hq,qO (2*q.1.2 - 3/4)]
  rw [qy,V6];change (3/8:ℝ)^2=9/64;norm_num
 have qp : posHalfCubeEnergy d=63/64:=by
  unfold posHalfCubeEnergy;rw [qj];rw [sC rfl fun A hA => qe A (mF.mp hA).2]
  have q9 : (univ.filter (fun A : Finset (Fin 3) => A.Nonempty)).card=7:=by
   have : univ.filter (fun A : Finset (Fin 3) => A.Nonempty)=univ.erase ∅ := by
    ext A; simp [nI]
   rw [this,cO (mV _)];simp
  simp [q9];norm_num
 let f : J n → HeawoodCone:=fun x => d (fun i : Fin 3 => x ⟨i.1,by omega⟩)
 have hp:=Qv hn heawoodCone_isCAT0 d;have qt : cubeVariance f=7/8:=hp.2.1.trans ql
 have qw : posHalfCubeEnergy f=63/64:=hp.2.2.2.2.1.trans qp
 exact ⟨f,qt,qw,by rw [qw,qt];norm_num⟩

/-- Geometric corollary: `HeawoodCone` is a complete `CAT(0)` space that does NOT satisfy the
Sturm-Rauch Hilbert-logarithm condition `HasHilbertLog` (no `1`-Lipschitz basepoint-norm-preserving
logarithm into any real Hilbert space exists at the cone apex). -/
theorem heawoodCone_not_hasHilbertLog : ¬ HasHilbertLog HeawoodCone := by
 intro q;obtain ⟨f,hv,hp,_⟩:=heawoodCone_posHalf_exceeds (n:=3) lR
 have hb:=(hilbertLog_bessel (by omega : 1 ≤ 3) HeawoodCone heawoodCone_isCAT0 q f).2.2.1
 rw [hv,hp] at hb;norm_num at hb

/-! ## Section 12: Main Resolution of MathOverflow 148467 and Axiom Audit -/

/-- Complete negative resolution of all three universal Parseval and Laplacian-equivalence
inequalities posed in MathOverflow 148467 (Manor Mendel, 2013): neither the variance-to-Walsh lower
bound `c * V(f) ≤ P(f)`, nor the Laplacian-to-Walsh lower bound `c * E_Δ(f) ≤ E_Four(f)`, nor the
Walsh-to-Laplacian upper bound `E_Four(f) ≤ C * E_Δ(f)` holds with a universal positive constant
across all `n ≥ 1`, all nonempty complete `CAT(0)` spaces `X`, and all `f : Cube n → X`. -/
theorem mathoverflow_148467 :
    ¬ ((∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
          ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
            IsCAT0 X → ∀ f : Cube n → X, c * cubeVariance f ≤ walshEnergy f) ∨
       (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
          ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
            IsCAT0 X → ∀ f : Cube n → X, c * laplacianEnergy f ≤ laplacianWalshEnergy f) ∨
       (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
          ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
            IsCAT0 X → ∀ f : Cube n → X, laplacianWalshEnergy f ≤ C * laplacianEnergy f)) := by
 rintro (⟨c,hc,h1⟩ | ⟨c,hc,h2⟩ | ⟨C,hC,h3⟩)
 · obtain ⟨f,hv,_,_,_,hw,_,_,_⟩:=starTree_four_spectral_collapse (n:=2) lR
   have:=h1 2 (by omega) (StarTree (Fin 4)) (starTree_isRTree (Fin 4)).1 f
   rw [hv,hw] at this;linarith
 · obtain ⟨f,_,hl,_,_,_,_,_,q⟩:=starTree_four_spectral_collapse (n:=2) lR
   have:=h2 2 (by omega) (StarTree (Fin 4)) (starTree_isRTree (Fin 4)).1 f
   rw [hl,q] at this;norm_num at this;linarith
 · obtain ⟨N,hN⟩:=tripod_laplacian_sqrt_blowup.2 C hC
   obtain ⟨f,_,hgt⟩:=hN (max N 1) (lX _ _)
   have:=h3 (max N 1) (rX _ _) (StarTree (Fin 3)) (starTree_isRTree (Fin 3)).1 f;linarith

end Mathoverflow148467

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148467.main) :=
  Mathoverflow148467.mathoverflow_148467
