import OMAStatements.S_mo_215550
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Order.Preorder.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Abel

-- Credit: @zggf-zggf

namespace HyperbolicGraph

/-- A real matrix is the Gram matrix of vectors in dimension `m` exactly when it is
positive semidefinite and has rank at most `m`. -/
theorem posSemidef_rank_iff_exists_gram {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    K.PosSemidef ∧ K.rank ≤ m ↔
      ∃ x : Fin n → Fin m → ℝ, ∀ i j, K i j = ∑ r, x i r * x j r := by
  classical
  constructor
  · rintro ⟨hK, hr⟩
    let d := hK.1.eigenvalues
    let U : Matrix (Fin n) (Fin n) ℝ := hK.1.eigenvectorUnitary
    let E := {k : Fin n // d k ≠ 0}
    have hcard : Fintype.card E ≤ Fintype.card (Fin m) := by
      simpa only [E, d, ← hK.1.rank_eq_card_non_zero_eigs, Fintype.card_fin] using hr
    obtain ⟨e⟩ : Nonempty (E ↪ Fin m) := Function.Embedding.nonempty_of_card_le hcard
    let a (i : Fin n) (k : E) : ℝ := U i k.val * Real.sqrt (d k.val)
    let x (i : Fin n) : Fin m → ℝ := Function.extend e (a i) (fun _ => 0)
    refine ⟨x, fun i j => ?_⟩
    have hspec := hK.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change K = U * Matrix.diagonal d * U.conjTranspose at hspec
    calc
      K i j = ∑ k, U i k * d k * U j k := by
        calc
          K i j = (U * Matrix.diagonal d * U.conjTranspose) i j :=
            congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hspec
          _ = _ := by
            rw [Matrix.mul_apply]
            simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
      _ = ∑ k : E, U i k.val * d k.val * U j k.val := by
        symm
        apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
        · intro k hk
          have hz : d k = 0 := by
            by_contra hn
            exact hk ⟨⟨k, hn⟩, rfl⟩
          simp [hz]
        · intro k
          rfl
      _ = ∑ k : E, a i k * a j k := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [a]
        calc
          _ = U i k.val * (Real.sqrt (d k.val) * Real.sqrt (d k.val)) * U j k.val := by
            rw [Real.mul_self_sqrt (hK.eigenvalues_nonneg k.val)]
          _ = _ := by ac_rfl
      _ = ∑ r, x i r * x j r := by
        apply Fintype.sum_of_injective e e.injective
        · intro r hr
          simp only [x, Function.extend_apply' _ _ _ hr, zero_mul]
        · intro k
          simp only [x, e.injective.extend_apply]
  · rintro ⟨x, hx⟩
    let X : Matrix (Fin n) (Fin m) ℝ := Matrix.of x
    have hK : K = X * X.conjTranspose := by
      ext i j
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, X, Matrix.of_apply]
        using hx i j
    rw [hK]
    exact ⟨Matrix.posSemidef_self_mul_conjTranspose X,
      (Matrix.rank_mul_le_left X X.conjTranspose).trans X.rank_le_width⟩

end HyperbolicGraph

/-! Analytic bounds for distance coordinates in the hyperboloid model. -/

namespace HyperbolicGraph

open scoped BigOperators

/-- Euclidean Cauchy–Schwarz on the augmented vectors `(1,x)` and `(1,y)`
places their hyperboloid inner product in the domain of inverse hyperbolic cosine. -/
theorem one_le_hyperboloid_inner {m : ℕ} (x y : Fin m → ℝ) :
    1 ≤ Real.sqrt (1 + ∑ i, x i ^ 2) * Real.sqrt (1 + ∑ i, y i ^ 2) -
      ∑ i, x i * y i := by
  have hsq :
      (1 + ∑ i, x i * y i) ^ 2 ≤ (1 + ∑ i, x i ^ 2) * (1 + ∑ i, y i ^ 2) := by
    simpa [Fin.sum_univ_succ] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Fin.cons (1 : ℝ) x) (Fin.cons (1 : ℝ) y))
  have hx : 0 ≤ 1 + ∑ i, x i ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  have h := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hx] at h
  exact le_sub_iff_add_le.mpr h

/-- On the nonnegative axis, distance bounds are equivalent to bounds on cosh. -/
theorem arcosh_bounds_iff {h l u : ℝ} (hh : 1 ≤ h) (hl : 0 ≤ l) (hlu : l ≤ u) :
    (l ≤ Real.arcosh h ∧ Real.arcosh h ≤ u) ↔ (Real.cosh l ≤ h ∧ h ≤ Real.cosh u) := by
  calc
    _ ↔ (Real.cosh l ≤ Real.cosh (Real.arcosh h) ∧
        Real.cosh (Real.arcosh h) ≤ Real.cosh u) := by
      simp only [Real.cosh_le_cosh, abs_of_nonneg hl, abs_of_nonneg (hl.trans hlu),
        abs_of_nonneg (Real.arcosh_nonneg hh)]
    _ ↔ _ := by rw [Real.cosh_arcosh hh]

/-- A distance scale times a natural graph distance gives a Laurent monomial pair. -/
theorem cosh_mul_nat (z : ℝ) (k : ℕ) :
    Real.cosh (z * k) = (Real.exp z ^ k + (Real.exp z ^ k)⁻¹) / 2 := by
  rw [mul_comm z (k : ℝ), Real.cosh_eq, Real.exp_neg, Real.exp_nat_mul]

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550
open scoped BigOperators

private theorem cosh_scaled (s : ℝ) (k d : ℕ) :
    Real.cosh (s * (k : ℝ) * (d : ℝ)) = powerMean (Real.exp s) (k*d) := by
  simpa only [powerMean, Nat.cast_mul, ← mul_assoc] using cosh_mul_nat s (k*d)

private theorem compare {s : ℝ} (hs : 0 < s) {p q : ℕ} (hqp : q ≤ p)
    (d : ℕ) {m : ℕ} (x y : Fin m → ℝ) :
    (s * (q : ℝ) * (d : ℝ) ≤ hypDist x y ∧
        hypDist x y ≤ s * (p : ℝ) * (d : ℝ)) ↔
    (powerMean (Real.exp s) (q*d) ≤ height x * height y - ∑ i, x i * y i ∧
        height x * height y - ∑ i, x i * y i ≤ powerMean (Real.exp s) (p*d)) := by
  have lu : s * (q : ℝ) * (d : ℝ) ≤ s * (p : ℝ) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hqp) hs.le)
      (Nat.cast_nonneg d)
  simpa only [hypDist, cosh_scaled, height] using
    (arcosh_bounds_iff (one_le_hyperboloid_inner x y)
      (show 0 ≤ s * (q : ℝ) * (d : ℝ) by positivity) lu)

theorem graph_criterion {n m p q : ℕ} (G : SimpleGraph (Fin n)) (hqp : q ≤ p) :
    EmbedAt G m p q ↔ Certificate G m p q := by
  classical
  constructor
  · rintro ⟨s,hs,f,hf⟩
    let K : Matrix (Fin n) (Fin n) ℝ := fun u v => ∑ i, f u i * f v i
    have gram := (posSemidef_rank_iff_exists_gram (m := m) K).2 ⟨f, fun _ _ => rfl⟩
    refine ⟨Real.exp s, (Real.one_lt_exp_iff).2 hs, fun u => height (f u), K,
      gram.1, gram.2, ?_, ?_⟩
    · intro u
      have pos : 0 < 1 + ∑ i, (f u i)^2 :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      refine ⟨Real.sqrt_pos.2 pos, ?_⟩
      simpa only [height, K, ← sq] using Real.sq_sqrt pos.le
    · exact fun u v => (compare hs hqp (G.dist u v) (f u) (f v)).1 (hf u v)
  · rintro ⟨t,ht,h,K,hK,hr,hheight,hinterval⟩
    obtain ⟨f,hf⟩ := (posSemidef_rank_iff_exists_gram (m := m) K).1 ⟨hK,hr⟩
    have hpos := Real.log_pos ht
    have exp_log := Real.exp_log (lt_trans zero_lt_one ht)
    have hH (u) : h u = height (f u) := by
      have hh := (hheight u).2
      rw [hf u u] at hh
      simp only [← sq] at hh
      unfold height
      rw [← hh, Real.sqrt_sq (hheight u).1.le]
    refine ⟨Real.log t, hpos, f, fun u v => ?_⟩
    apply (compare hpos hqp (G.dist u v) (f u) (f v)).2
    simpa only [exp_log, ← hH, ← hf] using hinterval u v
end HyperbolicGraph

namespace HyperbolicGraph

open OMA.S_mo_215550
open scoped BigOperators

private theorem cosh_dist_inner {m : ℕ} (u v : Fin m → ℝ) :
    Real.cosh (hypDist u v) = height u * height v - ∑ i, u i * v i :=
  Real.cosh_arcosh (one_le_hyperboloid_inner u v)

private theorem height_square {m : ℕ} (u : Fin m → ℝ) :
    height u ^ 2 = 1 + ∑ i, u i ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => sq_nonneg (u i)))

/-- The sum of two lifted points has Lorentz norm twice the cosh of half their distance. -/
private theorem pair_height_square {m : ℕ} (u v : Fin m → ℝ) :
    (2 * Real.cosh (hypDist u v / 2)) ^ 2 + ∑ i, (u i + v i) ^ 2 =
      (height u + height v) ^ 2 := by
  have hdouble : height u * height v - ∑ i, u i * v i =
      2 * Real.cosh (hypDist u v / 2) ^ 2 - 1 := by
    calc
      _ = Real.cosh (hypDist u v) := (cosh_dist_inner u v).symm
      _ = Real.cosh (2 * (hypDist u v / 2)) := by
        congr 1
        ring
      _ = _ := by rw [Real.cosh_two_mul, Real.sinh_sq]; ring
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith only [height_square u, height_square v, hdouble]

/-- The four cross distances control the product of the hyperbolic half-diagonals. -/
theorem fourPointCosh {m : ℕ} (a b c d : Fin m → ℝ) :
    4 * (Real.cosh (hypDist a b / 2) * Real.cosh (hypDist c d / 2)) ≤
      Real.cosh (hypDist a c) + Real.cosh (hypDist a d) +
      Real.cosh (hypDist b c) + Real.cosh (hypDist b d) := by
  let A := 2 * Real.cosh (hypDist a b / 2)
  let B := 2 * Real.cosh (hypDist c d / 2)
  let S (i : Fin m) := a i + b i
  let T (i : Fin m) := c i + d i
  have hcs : (A * B + ∑ i, S i * T i) ^ 2 ≤
      (height a + height b) ^ 2 * (height c + height d) ^ 2 := by
    rw [← pair_height_square a b, ← pair_height_square c d]
    simpa [Fin.sum_univ_succ, A, B, S, T] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Fin.cons A S) (Fin.cons B T))
  have hpos (u v : Fin m → ℝ) : 0 ≤ height u + height v :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc := Real.le_sqrt_of_sq_le hcs
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (hpos a b) (hpos c d))] at hc
  simp only [A, B, S, T, mul_add, add_mul, Finset.sum_add_distrib] at hc
  simp only [cosh_dist_inner]
  linarith only [hc]

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550

/-- The diamond graph, with precisely the edge between 0 and 1 missing. -/
def diamond : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun i _ => 2 ≤ i.val)

theorem diamond_dist (u v : Fin 4) :
    diamond.dist u v = if u = v then 0 else if u.val < 2 ∧ v.val < 2 then 2 else 1 := by
  split_ifs with he hlow
  · subst v
    exact SimpleGraph.dist_self
  · have hu : u ≠ (2 : Fin 4) := by
      intro h
      simpa [h] using hlow.1
    have hv : v ≠ (2 : Fin 4) := by
      intro h
      simpa [h] using hlow.2
    have h : diamond.edist u v = 2 := by
      apply SimpleGraph.edist_eq_two_iff.mpr
      refine ⟨he, ?_, 2, (diamond.mem_commonNeighbors).mpr ⟨?_, ?_⟩⟩
      · simp [diamond, SimpleGraph.fromRel_adj, not_le.mpr hlow.1, not_le.mpr hlow.2]
      · simp [diamond, SimpleGraph.fromRel_adj, hu]
      · simp [diamond, SimpleGraph.fromRel_adj, hv]
    simp [SimpleGraph.dist, h]
  · apply SimpleGraph.dist_eq_one_iff_adj.mpr
    rw [diamond, SimpleGraph.fromRel_adj]
    exact ⟨he, by omega⟩

private theorem hyp_self {m : ℕ} (x : Fin m → ℝ) : hypDist x x = 0 := by
  have pos : 0 ≤ 1 + ∑ i, x i ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [hypDist, height, Real.mul_self_sqrt pos, ← sq, add_sub_cancel_right,
    Real.arcosh, one_pow, sub_self, Real.sqrt_zero, add_zero, Real.log_one]

private theorem hyp_symm {m : ℕ} (x y : Fin m → ℝ) : hypDist x y = hypDist y x := by
  simp only [hypDist, mul_comm]

/-- At fixed lower scale s and upper scale L, every graph distance is bounded on both sides. -/
def DiamondFits (m : ℕ) (s L : ℝ) : Prop :=
  ∃ f : Fin 4 → Fin m → ℝ, ∀ u v,
    s * (diamond.dist u v : ℝ) ≤ hypDist (f u) (f v) ∧
      hypDist (f u) (f v) ≤ L * (diamond.dist u v : ℝ)

theorem diamond_witness_fits {m : ℕ} {s L : ℝ} (hsL : s ≤ L)
    {a b c d : Fin m → ℝ}
    (hab : hypDist a b = 2*s) (hcd : hypDist c d = s)
    (hac : hypDist a c = L) (had : hypDist a d = L)
    (hbc : hypDist b c = L) (hbd : hypDist b d = L) : DiamondFits m s L := by
  let f : Fin 4 → Fin m → ℝ := ![a,b,c,d]
  have hba := (hyp_symm b a).trans hab
  have hdc := (hyp_symm d c).trans hcd
  have hca := (hyp_symm c a).trans hac
  have hda := (hyp_symm d a).trans had
  have hcb := (hyp_symm c b).trans hbc
  have hdb := (hyp_symm d b).trans hbd
  refine ⟨f, fun u v => ?_⟩
  fin_cases u <;> fin_cases v <;>
    norm_num [diamond_dist, f, hyp_self, hab, hcd, hac, had, hbc, hbd,
      hba, hdc, hca, hda, hcb, hdb] <;> first | exact hsL | constructor <;> linarith

end HyperbolicGraph

/-! Four symmetric points in the hyperboloid model of the hyperbolic plane. -/

namespace HyperbolicGraph

open OMA.S_mo_215550
open scoped BigOperators

/-- The point at signed distance `t` along the coordinate axis `j`. -/
noncomputable def axisPoint (j : Fin 2) (t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = j then Real.sinh t else 0

private theorem height_axisPoint (j : Fin 2) (t : ℝ) :
    height (axisPoint j t) = Real.cosh t := by
  fin_cases j <;>
    simp [height, axisPoint, ← Real.cosh_sq',
      Real.sqrt_sq (Real.cosh_pos t).le]

private theorem axis_opposite (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    hypDist (axisPoint j t) (axisPoint j (-t)) = 2 * t := by
  have hdot : (∑ i, axisPoint j t i * axisPoint j (-t) i) = -(Real.sinh t ^ 2) := by
    fin_cases j <;> simp [axisPoint, pow_two]
  have hdbl : Real.cosh t * Real.cosh t - -(Real.sinh t ^ 2) = Real.cosh (2 * t) := by
    rw [Real.cosh_two_mul]
    ring
  rw [hypDist, height_axisPoint, height_axisPoint, Real.cosh_neg, hdot, hdbl,
    Real.arcosh_cosh (by positivity)]

private theorem axis_cross (t u : ℝ) :
    hypDist (axisPoint 0 t) (axisPoint 1 u) = Real.arcosh (Real.cosh t * Real.cosh u) := by
  rw [hypDist, height_axisPoint, height_axisPoint]
  simp [axisPoint]

/-- The common length of the four edges joining different coordinate axes. -/
noncomputable def diamondCross (s : ℝ) : ℝ :=
  Real.arcosh (Real.cosh s * Real.cosh (s / 2))

theorem le_diamondCross {s : ℝ} (hs : 0 ≤ s) : s ≤ diamondCross s := by
  unfold diamondCross
  calc
    s = Real.arcosh (Real.cosh s) := (Real.arcosh_cosh hs).symm
    _ ≤ _ := (Real.arcosh_le_arcosh (Real.cosh_pos s)
      (mul_pos (Real.cosh_pos s) (Real.cosh_pos (s / 2)))).2
        (le_mul_of_one_le_right (Real.cosh_pos s).le (Real.one_le_cosh (s / 2)))

/-- The long diagonal, short diagonal, and four cross distances of the symmetric
diamond, in the coordinates and distance of the platform statement. -/
theorem symmetric_diamond_witness {s : ℝ} (hs : 0 < s) :
    ∃ a b c d : Fin 2 → ℝ,
      hypDist a b = 2 * s ∧ hypDist c d = s ∧
      hypDist a c = diamondCross s ∧ hypDist a d = diamondCross s ∧
      hypDist b c = diamondCross s ∧ hypDist b d = diamondCross s ∧
      s ≤ diamondCross s := by
  have hhalf : 0 ≤ s / 2 := by positivity
  have hdouble : 2 * (s / 2) = s := by ring
  refine ⟨axisPoint 0 s, axisPoint 0 (-s), axisPoint 1 (s / 2), axisPoint 1 (-(s / 2)),
    axis_opposite 0 hs.le, ?_, ?_, ?_, ?_, ?_, le_diamondCross hs.le⟩
  · simpa only [hdouble] using (axis_opposite 1 hhalf)
  · exact axis_cross s (s / 2)
  · simpa only [diamondCross, Real.cosh_neg] using (axis_cross s (-(s / 2)))
  · simpa only [diamondCross, Real.cosh_neg] using (axis_cross (-s) (s / 2))
  · simpa only [diamondCross, Real.cosh_neg] using (axis_cross (-s) (-(s / 2)))

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550

private theorem cosh_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  apply Real.cosh_le_cosh.mpr
  simpa only [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]

private theorem hyp_nonneg {m : ℕ} (u v : Fin m → ℝ) : 0 ≤ hypDist u v :=
  Real.arcosh_nonneg (one_le_hyperboloid_inner u v)

/-- All embeddings of the diamond, in every dimension, obey this fixed-scale obstruction. -/
theorem diamond_cross_lower {m : ℕ} {s L : ℝ} (hs : 0 < s) (hfit : DiamondFits m s L) :
    diamondCross s ≤ L := by
  obtain ⟨f, hf⟩ := hfit
  have ab := (hf 0 1).1
  have cd := hf 2 3
  have ac := (hf 0 2).2
  have ad := (hf 0 3).2
  have bc := (hf 1 2).2
  have bd := (hf 1 3).2
  norm_num [diamond_dist, Fin.ext_iff] at ab cd ac ad bc bd
  have hL : 0 ≤ L := hs.le.trans (cd.1.trans cd.2)
  have hab := cosh_mono_nonneg hs.le (show s ≤ hypDist (f 0) (f 1) / 2 by linarith)
  have hcd := cosh_mono_nonneg (half_pos hs).le (show s/2 ≤ hypDist (f 2) (f 3)/2 by linarith [cd.1])
  have lower := mul_le_mul hab hcd (Real.cosh_pos _).le (Real.cosh_pos _).le
  have upper {i j : Fin 4} (h : hypDist (f i) (f j) ≤ L) :=
    cosh_mono_nonneg (hyp_nonneg _ _) h
  have combined : Real.cosh s * Real.cosh (s/2) ≤ Real.cosh L := by
    linarith only [fourPointCosh (f 0) (f 1) (f 2) (f 3), lower,
      upper ac, upper ad, upper bc, upper bd]
  unfold diamondCross
  rw [← Real.arcosh_cosh hL]
  exact (Real.arcosh_le_arcosh (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
    (Real.cosh_pos _)).2 combined

/-- At each positive lower scale, the plane attains the best possible upper
scale, even among hyperbolic spaces of arbitrary finite dimension. -/
theorem diamond_plane_optimal {s : ℝ} (hs : 0 < s) :
    DiamondFits 2 s (diamondCross s) ∧
      ∀ (m : ℕ) (L : ℝ), DiamondFits m s L → diamondCross s ≤ L := by
  obtain ⟨a,b,c,d,hab,hcd,hac,had,hbc,hbd,hsL⟩ := symmetric_diamond_witness hs
  exact ⟨diamond_witness_fits hsL hab hcd hac had hbc hbd, fun _ _ h => diamond_cross_lower hs h⟩

end HyperbolicGraph

/-! The small-scale limit of the optimal hyperbolic distortion of the diamond. -/

open Filter
open scoped Topology

namespace HyperbolicGraph

private theorem right_ratio_at_zero {f : ℝ → ℝ} {a : ℝ}
    (h : HasDerivAt f a 0) (hz : f 0 = 0) :
    Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 a) := by
  simpa only [zero_add, hz, sub_zero, smul_eq_mul, div_eq_inv_mul]
    using h.tendsto_slope_zero_right

/-- The two components arise by expanding the square of the Lorentz product. -/
private noncomputable def diamondFactor (s : ℝ) : ℝ :=
  Real.sqrt ((Real.sinh s / s * Real.cosh (s / 2)) ^ 2 + (Real.sinh (s / 2) / s) ^ 2)

private theorem diamondFactor_pos {s : ℝ} (hs : 0 < s) : 0 < diamondFactor s := by
  apply Real.sqrt_pos.2
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (div_pos (Real.sinh_pos_iff.mpr (div_pos hs (by norm_num))) hs))

private theorem tendsto_diamondFactor :
    Tendsto diamondFactor (𝓝[>] 0) (𝓝 (Real.sqrt 5 / 2)) := by
  have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) 0 :=
    (hasDerivAt_id' (0 : ℝ)).div_const 2
  have hs : Tendsto (fun s : ℝ => Real.sinh s / s) (𝓝[>] 0) (𝓝 1) :=
    right_ratio_at_zero (by simpa using Real.hasDerivAt_sinh 0) Real.sinh_zero
  have hsh : HasDerivAt (fun s : ℝ => Real.sinh (s / 2)) (1 / 2) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (0 / 2)).comp 0 hhalf
  have hq : Tendsto (fun s : ℝ => Real.sinh (s / 2) / s) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    right_ratio_at_zero hsh (by simp)
  have hc : Tendsto (fun s : ℝ => Real.cosh (s / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (((Real.hasDerivAt_cosh (0 / 2)).comp 0 hhalf).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hsq : Real.sqrt (((1 : ℝ) * 1) ^ 2 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
    rw [show ((1 : ℝ) * 1) ^ 2 + (1 / 2 : ℝ) ^ 2 = 5 / 4 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  unfold diamondFactor
  rw [← hsq]
  exact (((hs.mul hc).pow 2).add (hq.pow 2)).sqrt

private theorem diamond_arcosh_eq_arsinh {s : ℝ} (hs : 0 < s) :
    Real.arcosh (Real.cosh s * Real.cosh (s / 2)) = Real.arsinh (s * diamondFactor s) := by
  have hprod := one_le_mul_of_one_le_of_one_le (Real.one_le_cosh s) (Real.one_le_cosh (s / 2))
  have hsq : (s * diamondFactor s) ^ 2 = (Real.cosh s * Real.cosh (s / 2)) ^ 2 - 1 := by
    calc
      (s * diamondFactor s) ^ 2 =
          s ^ 2 * ((Real.sinh s / s * Real.cosh (s / 2)) ^ 2 +
            (Real.sinh (s / 2) / s) ^ 2) := by
        rw [mul_pow, diamondFactor, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      _ = (Real.sinh s * Real.cosh (s / 2)) ^ 2 + Real.sinh (s / 2) ^ 2 := by
        field_simp [hs.ne']
      _ = (Real.cosh s * Real.cosh (s / 2)) ^ 2 - 1 := by
        simp only [mul_pow, Real.sinh_sq]
        ring
  calc
    _ = Real.arsinh (Real.sinh (Real.arcosh (Real.cosh s * Real.cosh (s / 2)))) :=
      (Real.arsinh_sinh _).symm
    _ = _ := by
      rw [Real.sinh_arcosh hprod, ← hsq, Real.sqrt_sq (mul_pos hs (diamondFactor_pos hs)).le]

/-- As the lower distance scale tends to zero from above, the optimum upper
distortion factor for the four-vertex diamond tends to the sharp threshold. -/
theorem tendsto_diamond_distortion :
    Tendsto (fun s : ℝ => Real.arcosh (Real.cosh s * Real.cosh (s / 2)) / s)
      (𝓝[>] 0) (𝓝 (Real.sqrt 5 / 2)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun s => s * diamondFactor s) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [zero_mul] using ht.mul tendsto_diamondFactor
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      exact mul_pos hs (diamondFactor_pos hs)
  have ha : Tendsto (fun x : ℝ => Real.arsinh x / x) (𝓝[>] 0) (𝓝 1) :=
    right_ratio_at_zero (by simpa using Real.hasDerivAt_arsinh 0) Real.arsinh_zero
  have h := (ha.comp harg).mul tendsto_diamondFactor
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  change Real.arsinh (s * diamondFactor s) / (s * diamondFactor s) * diamondFactor s =
    Real.arcosh (Real.cosh s * Real.cosh (s / 2)) / s
  rw [diamond_arcosh_eq_arsinh hs]
  field_simp [hs.ne', (diamondFactor_pos hs).ne']

end HyperbolicGraph

namespace HyperbolicGraph

private theorem twice_five_pow_le (k : ℕ) : 2 * (5 : ℝ) ^ k ≤ 9 ^ k + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hn : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    linarith

private theorem diamond_cosh_strict {t : ℝ} (ht : 0 < t) :
    Real.cosh (Real.sqrt 5 * t) < Real.cosh (2 * t) * Real.cosh t := by
  let term (x : ℝ) (k : ℕ) := x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
  have scaled (x : ℝ) (k : ℕ) :
      term (x * t) k = (x ^ 2) ^ k * term t k := by
    simp only [term, mul_pow, pow_mul, div_eq_mul_inv, mul_assoc]
  have hf (k : ℕ) : term (Real.sqrt 5 * t) k = (5 : ℝ) ^ k * term t k := by
    rw [scaled, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hg (k : ℕ) : term (3 * t) k = (9 : ℝ) ^ k * term t k := by
    rw [scaled]
    norm_num
  have pos (k : ℕ) : 0 < term t k := by
    dsimp [term]
    positivity
  have weak (k : ℕ) : term (Real.sqrt 5 * t) k + term (Real.sqrt 5 * t) k ≤
      term (3 * t) k + term t k := by
    rw [hf, hg]
    linarith only [mul_le_mul_of_nonneg_right (twice_five_pow_le k) (pos k).le]
  have strict : term (Real.sqrt 5 * t) 2 + term (Real.sqrt 5 * t) 2 <
      term (3 * t) 2 + term t 2 := by
    rw [hf, hg]
    linarith only [pos 2]
  have sums (x : ℝ) : HasSum (term x) (Real.cosh x) := Real.hasSum_cosh x
  have hsum : Real.cosh (Real.sqrt 5 * t) + Real.cosh (Real.sqrt 5 * t) <
      Real.cosh (3 * t) + Real.cosh t :=
    hasSum_lt (f := fun k => term (Real.sqrt 5 * t) k + term (Real.sqrt 5 * t) k)
      (g := fun k => term (3 * t) k + term t k) (i := 2) weak strict
      ((sums _).add (sums _)) ((sums _).add (sums _))
  have hplus := Real.cosh_add (2 * t) t
  have hminus := Real.cosh_sub (2 * t) t
  rw [show 2 * t + t = 3 * t by ring] at hplus
  rw [show 2 * t - t = t by ring] at hminus
  linarith only [hsum, hplus, hminus]

/-- Every positive distance scale gives strictly larger diamond distortion
than its limiting value at zero. -/
theorem diamond_strict {s : ℝ} (hs : 0 < s) :
    (Real.sqrt 5 / 2) * s < Real.arcosh (Real.cosh s * Real.cosh (s / 2)) := by
  have h := diamond_cosh_strict (t := s / 2) (by positivity)
  rw [show 2 * (s / 2) = s by ring,
      show Real.sqrt 5 * (s / 2) = (Real.sqrt 5 / 2) * s by ring] at h
  have ha := (Real.arcosh_lt_arcosh (Real.cosh_pos _)
    (mul_pos (Real.cosh_pos s) (Real.cosh_pos (s / 2)))).2 h
  rwa [Real.arcosh_cosh (by positivity : 0 ≤ (Real.sqrt 5 / 2) * s)] at ha

end HyperbolicGraph

namespace HyperbolicGraph
open Filter OMA.S_mo_215550
open scoped Topology

private theorem diamond_widen {m : ℕ} {s L M : ℝ} (h : DiamondFits m s L) (hLM : L ≤ M) :
    DiamondFits m s M := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun u v => ⟨(hf u v).1, (hf u v).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right hLM (Nat.cast_nonneg _)

/-- The diamond admits distortion D in some real hyperbolic space exactly
when D is strictly greater than sqrt(5)/2. The plane attains every such D. -/
theorem diamond_distortion_iff (D : ℝ) :
    ((∃ (m : ℕ) (s : ℝ), 0 < s ∧ DiamondFits m s (D*s)) ↔ Real.sqrt 5 / 2 < D) ∧
    ((∃ s : ℝ, 0 < s ∧ DiamondFits 2 s (D*s)) ↔ Real.sqrt 5 / 2 < D) := by
  have lower {m : ℕ} {s : ℝ} (hs : 0 < s) (hf : DiamondFits m s (D*s)) :
      Real.sqrt 5 / 2 < D := by
    exact (mul_lt_mul_iff_left₀ hs).mp ((diamond_strict hs).trans_le (diamond_cross_lower hs hf))
  have upper (hD : Real.sqrt 5 / 2 < D) : ∃ s : ℝ, 0 < s ∧ DiamondFits 2 s (D*s) := by
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), diamondCross s / s < D :=
      tendsto_diamond_distortion.eventually_lt_const hD
    obtain ⟨s,hs,h⟩ := (hpos.and hlt).exists
    exact ⟨s, hs, diamond_widen (diamond_plane_optimal hs).1 ((div_lt_iff₀ hs).mp h).le⟩
  constructor
  · exact ⟨fun ⟨_,_,hs,hf⟩ => lower hs hf, fun h => ⟨2, upper h⟩⟩
  · exact ⟨fun ⟨_,hs,hf⟩ => lower hs hf, upper⟩


/-- On this graph the rational-threshold predicate of the platform statement
has an explicit answer in dimension two. -/
theorem diamond_embedAt_iff (p q : ℕ) (hq : 0 < q) :
    EmbedAt diamond 2 p q ↔ Real.sqrt 5 / 2 < (p : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← (diamond_distortion_iff ((p : ℝ) / q)).2]
  constructor
  · rintro ⟨s,hs,f,hf⟩
    refine ⟨s * q, mul_pos hs hqr, f, fun u v => ?_⟩
    have hu : (p : ℝ) / q * (s * q) = s * p := by
      field_simp
    rw [hu]
    exact hf u v
  · rintro ⟨s,hs,f,hf⟩
    refine ⟨s / q, div_pos hs hqr, f, fun u v => ?_⟩
    have hl : s / q * q = s := div_mul_cancel₀ _ hqr.ne'
    have hu : s / q * p = (p : ℝ) / q * s := by ring
    rw [hl, hu]
    exact hf u v


/-- Zero-padding gives an isometric inclusion between hyperbolic spaces. -/
theorem hyperbolic_dimension_inclusion {m n : ℕ} (hmn : m ≤ n) :
    ∃ pad : (Fin m → ℝ) → Fin n → ℝ, ∀ x y, hypDist (pad x) (pad y) = hypDist x y := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin m ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hmn)
  let pad (x : Fin m → ℝ) : Fin n → ℝ := Function.extend e x (fun _ => 0)
  have dot (x y : Fin m → ℝ) : (∑ i, pad x i * pad y i) = ∑ i, x i * y i := by
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      simp only [pad, Function.extend_apply' _ _ _ hi, zero_mul]
    · intro i
      simp only [pad, e.injective.extend_apply]
  have H (x : Fin m → ℝ) : height (pad x) = height x := by simp only [height, pow_two, dot]
  exact ⟨pad, fun x y => by simp only [hypDist, H, dot]⟩

/-- Padding spatial coordinates by zero realizes the same distances in every larger dimension. -/
theorem diamond_fits_mono {m n : ℕ} (hmn : m ≤ n) {s L : ℝ} (h : DiamondFits m s L) :
    DiamondFits n s L := by
  obtain ⟨pad, hi⟩ := hyperbolic_dimension_inclusion hmn
  obtain ⟨f, hf⟩ := h
  refine ⟨fun u => pad (f u), fun u v => ?_⟩
  simpa only [hi] using hf u v

/-- In each prescribed dimension at least two, the endpoint is an unattained infimum. -/
theorem diamond_fixed_dimension (m : ℕ) (hm : 2 ≤ m) (D : ℝ) :
    (∃ s : ℝ, 0 < s ∧ DiamondFits m s (D*s)) ↔ Real.sqrt 5 / 2 < D := by
  constructor
  · intro h
    exact (diamond_distortion_iff D).1.mp ⟨m, h⟩
  · intro h
    obtain ⟨s,hs,hf⟩ := (diamond_distortion_iff D).2.mpr h
    exact ⟨s,hs,diamond_fits_mono hm hf⟩

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550

/-- An induced diamond retains every one of its distances in the ambient graph. -/
theorem induced_diamond_dist {V : Type*} {G : SimpleGraph V} (e : diamond ↪g G)
    (u v : Fin 4) : G.dist (e u) (e v) = diamond.dist u v := by
  rw [diamond_dist]
  split_ifs with he hlow
  · subst v
    exact SimpleGraph.dist_self
  · have hu : u ≠ (2 : Fin 4) := fun h => by simpa [h] using hlow.1
    have hv : v ≠ (2 : Fin 4) := fun h => by simpa [h] using hlow.2
    have h : G.edist (e u) (e v) = 2 := by
      apply SimpleGraph.edist_eq_two_iff.mpr
      refine ⟨e.injective.ne he, ?_, e 2, (G.mem_commonNeighbors).mpr ⟨?_, ?_⟩⟩
      · apply mt e.map_adj_iff.mp
        simp [diamond, SimpleGraph.fromRel_adj,
          not_le.mpr hlow.1, not_le.mpr hlow.2]
      · apply e.map_adj_iff.mpr
        simp [diamond, SimpleGraph.fromRel_adj, hu]
      · apply e.map_adj_iff.mpr
        simp [diamond, SimpleGraph.fromRel_adj, hv]
    simp [SimpleGraph.dist, h]
  · apply SimpleGraph.dist_eq_one_iff_adj.mpr
    apply e.map_adj_iff.mpr
    rw [diamond, SimpleGraph.fromRel_adj]
    exact ⟨he, by omega⟩

theorem diamond_restriction {V : Type*} {G : SimpleGraph V} {m : ℕ} {s D : ℝ}
    (hs : 0 < s) (j : Fin 4 → V) (hj : ∀ u v, G.dist (j u) (j v) = diamond.dist u v)
    (f : V → Fin m → ℝ) (hf : ∀ u v,
      s * (G.dist u v : ℝ) ≤ hypDist (f u) (f v) ∧
      hypDist (f u) (f v) ≤ D*s*(G.dist u v : ℝ)) :
    Real.sqrt 5 / 2 < D := by
  apply (diamond_distortion_iff D).1.mp
  refine ⟨m,s,hs,fun u => f (j u),fun u v => ?_⟩
  simpa only [hj] using hf (j u) (j v)

/-- An induced diamond forces strictly more than sqrt(5)/2 distortion, at every scale. -/
theorem induced_diamond_lower {n m p q : ℕ} {G : SimpleGraph (Fin n)}
    (e : diamond ↪g G) (hq : 0 < q) (h : EmbedAt G m p q) :
    Real.sqrt 5 / 2 < (p : ℝ) / q := by
  obtain ⟨s,hs,f,hf⟩ := h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  apply diamond_restriction (mul_pos hs hqr) e (induced_diamond_dist e) f
  have hscale : (p : ℝ) / q * (s * q) = s * p := by field_simp
  simpa only [hscale] using hf

end HyperbolicGraph

namespace HyperbolicGraph

open OMA.S_mo_215550

private theorem cycle_hyp_nonneg {m : ℕ} (a b : Fin m → ℝ) : 0 ≤ hypDist a b :=
  Real.arcosh_nonneg (one_le_hyperboloid_inner a b)

private theorem hyp_comm {m : ℕ} (a b : Fin m → ℝ) : hypDist a b = hypDist b a := by
  simp only [hypDist, mul_comm]

/-- In the variable t², hyperbolic cosine lies below its chord from 0 to 1. -/
theorem cosh_scale_square {t y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : 0 ≤ y) :
    Real.cosh (t * y) ≤ 1 + t ^ 2 * (Real.cosh y - 1) := by
  let term (x : ℝ) (k : ℕ) := x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
  let bump (k : ℕ) := if k = 0 then 1 - t ^ 2 else 0
  have hb : HasSum bump (1 - t ^ 2) := hasSum_ite_eq 0 _
  have hc : HasSum (term y) (Real.cosh y) := Real.hasSum_cosh y
  have hcomparison (k : ℕ) : term (t * y) k ≤ bump k + t ^ 2 * term y k := by
    by_cases hk : k = 0
    · subst k
      simp [term, bump]
    · have hp : t ^ (2 * k) ≤ t ^ 2 := pow_le_pow_of_le_one ht ht' (by omega)
      have hterm : 0 ≤ term y k := by dsimp [term]; positivity
      have h := mul_le_mul_of_nonneg_right hp hterm
      simpa only [term, mul_pow, bump, if_neg hk, zero_add, div_eq_mul_inv, mul_assoc] using h
  have h := hasSum_le hcomparison (show HasSum (term (t*y)) _ from Real.hasSum_cosh _)
    (hb.add (hc.mul_left (t^2)))
  linarith

private theorem cosh_chord {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr : 0 < r) :
    r ^ 2 * (Real.cosh x - 1) ≤ x ^ 2 * (Real.cosh r - 1) := by
  have h := cosh_scale_square (t := x/r) (y := r) (div_nonneg hx hr.le)
    ((div_le_one hr).2 hxr) hr.le
  rw [div_mul_cancel₀ _ hr.ne', div_pow] at h
  have hp : 0 < r ^ 2 := sq_pos_of_pos hr
  field_simp [hr.ne'] at h
  nlinarith only [h]

/-- If both diagonals are at least r and every cross distance is at most r, then
the sum of the four squared cross distances is at least 2r². -/
theorem two_diagonals_bound {m : ℕ} (a b c d : Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (hab : r ≤ hypDist a b) (hcd : r ≤ hypDist c d)
    (hac : hypDist a c ≤ r) (had : hypDist a d ≤ r)
    (hbc : hypDist b c ≤ r) (hbd : hypDist b d ≤ r) :
    2 * r^2 ≤ hypDist a c ^ 2 + hypDist a d ^ 2 + hypDist b c ^ 2 + hypDist b d ^ 2 := by
  have mono {z : ℝ} (hz : r ≤ z) : Real.cosh (r/2) ≤ Real.cosh (z/2) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
    linarith
  have hp := mul_le_mul (mono hab) (mono hcd) (Real.cosh_pos _).le (Real.cosh_pos _).le
  have hd := Real.cosh_two_mul (r/2)
  rw [show 2 * (r/2) = r by ring, Real.sinh_sq] at hd
  have hsum : 2 + 2 * Real.cosh r ≤ Real.cosh (hypDist a c) + Real.cosh (hypDist a d) +
      Real.cosh (hypDist b c) + Real.cosh (hypDist b d) := by
    nlinarith only [hd, hp, fourPointCosh a b c d]
  have hsum' := mul_le_mul_of_nonneg_left hsum (sq_nonneg r)
  have H : 2*r^2*(Real.cosh r - 1) ≤
      (hypDist a c ^ 2 + hypDist a d ^ 2 + hypDist b c ^ 2 + hypDist b d ^ 2) *
        (Real.cosh r - 1) := by
    linarith only [hsum', cosh_chord (cycle_hyp_nonneg a c) hac hr, cosh_chord (cycle_hyp_nonneg a d) had hr,
      cosh_chord (cycle_hyp_nonneg b c) hbc hr, cosh_chord (cycle_hyp_nonneg b d) hbd hr]
  exact le_of_mul_le_mul_right H (sub_pos.mpr (Real.one_lt_cosh.mpr hr.ne'))

/-- Distances on a cycle are the minimum of the two arc lengths. -/
def CycleFits {n m : ℕ} (f : ZMod n → Fin m → ℝ) (s L : ℝ) : Prop :=
  ∀ (i : ZMod n) (j : ℕ), j ≤ n →
    s * (min j (n-j) : ℕ) ≤ hypDist (f i) (f (i+j)) ∧
      hypDist (f i) (f (i+j)) ≤ L * (min j (n-j) : ℕ)

private theorem balanced_arithmetic (n : ℕ) (hn : 4 ≤ n) (h5 : n ≠ 5) :
    4*((n/4)^2 + ((n+2)/4)^2 + ((n+1)/4)^2 + ((n+3)/4)^2) ≤ 6*(n/2)^2 ∧
      4*((n+3)/4)^2 ≤ 3*(n/2)^2 := by
  by_cases hn' : n < 24
  · interval_cases n <;> norm_num at *
  · have h : 5*((n+3)/4) ≤ 3*(n/2) := by omega
    have hsq := Nat.pow_le_pow_left h 2
    have h1 := Nat.pow_le_pow_left (show n/4 ≤ (n+3)/4 by omega) 2
    have h2 := Nat.pow_le_pow_left (show (n+2)/4 ≤ (n+3)/4 by omega) 2
    have h3 := Nat.pow_le_pow_left (show (n+1)/4 ≤ (n+3)/4 by omega) 2
    constructor <;> nlinarith only [hsq, h1, h2, h3]

private theorem cycle_except_five {n m : ℕ} (hn : 4 ≤ n) (h5 : n ≠ 5)
    {f : ZMod n → Fin m → ℝ} {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (fit : CycleFits f s L) : 4*s^2 ≤ 3*L^2 := by
  by_contra! hsmall
  let p := n/4
  let q := (n+2)/4
  let r := (n+1)/4
  let t := (n+3)/4
  let k := n/2
  have hk : 0 < k := by dsimp [k]; omega
  have hnum := balanced_arithmetic n hn h5
  change 4*(p^2+q^2+r^2+t^2) ≤ 6*k^2 ∧ 4*t^2 ≤ 3*k^2 at hnum
  have hn1 : 4*((p:ℝ)^2+(q:ℝ)^2+(r:ℝ)^2+(t:ℝ)^2) ≤ 6*(k:ℝ)^2 := by
    exact_mod_cast hnum.1
  have hn2 : 4*(t:ℝ)^2 ≤ 3*(k:ℝ)^2 := by exact_mod_cast hnum.2
  have hradius : L*(t:ℝ) ≤ s*(k:ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg (t:ℝ)),
      mul_le_mul_of_nonneg_left hn2 (sq_nonneg s)]
  have bound (i j : ℕ) (hj : j ≤ n) :
      s * (min j (n-j) : ℕ) ≤ hypDist (f i) (f ((i+j:ℕ) : ZMod n)) ∧
      hypDist (f i) (f ((i+j:ℕ) : ZMod n)) ≤ L * (min j (n-j) : ℕ) := by
    simpa only [Nat.cast_add] using fit i j hj
  have H (i j u : ℕ) (hj : j ≤ n) (hu : min j (n-j) = u) :
      s * u ≤ hypDist (f i) (f ((i+j:ℕ) : ZMod n)) ∧
      hypDist (f i) (f ((i+j:ℕ) : ZMod n)) ≤ L * u := by
    simpa only [hu] using bound i j hj
  have hp := H 0 p p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have hq := H p q q (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hr := H (p+q) r r (by dsimp [r]; omega) (by dsimp [r]; omega)
  have ht := H 0 (p+q+r) t (by dsimp [p,q,r]; omega) (by dsimp [p,q,r,t]; omega)
  have hab := H 0 (p+q) k (by dsimp [p,q]; omega) (by dsimp [p,q,k]; omega)
  have hcd := H p (q+r) k (by dsimp [q,r]; omega) (by dsimp [q,r,k]; omega)
  simp only [Nat.zero_add, ← Nat.add_assoc] at hp hq hr ht hab hcd
  rw [hyp_comm (f (p : ZMod n)) (f ((p+q : ℕ) : ZMod n))] at hq
  have side (u : ℕ) (hu : u ≤ t) : L*(u:ℝ) ≤ s*(k:ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hL).trans hradius
  have g := two_diagonals_bound _ _ _ _ (mul_pos hs (Nat.cast_pos.mpr hk))
    hab.1 hcd.1
    (hp.2.trans (side p (by dsimp [p,t]; omega))) (ht.2.trans (side t le_rfl))
    (hq.2.trans (side q (by dsimp [q,t]; omega))) (hr.2.trans (side r (by dsimp [r,t]; omega)))
  have sqbound {x y : Fin m → ℝ} {u : ℕ} (h : hypDist x y ≤ L*u) :
      hypDist x y ^ 2 ≤ (L*(u:ℝ))^2 := (sq_le_sq₀ (cycle_hyp_nonneg _ _) (by positivity)).2 h
  have hbig := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos (Nat.cast_pos.mpr hk : (0:ℝ)<k))
  nlinarith only [g, sqbound hp.2, sqbound hq.2, sqbound hr.2, sqbound ht.2,
    mul_le_mul_of_nonneg_left hn1 (sq_nonneg L), hbig]

private theorem pentagon_bound {m : ℕ} {f : ZMod 5 → Fin m → ℝ} {s L : ℝ}
    (hs : 0 < s) (hL : 0 ≤ L) (fit : CycleFits f s L) : 4*s^2 ≤ 3*L^2 := by
  by_contra! hsmall
  have hedge (i : ZMod 5) : hypDist (f i) (f (i+1)) ≤ L := by
    simpa using (fit i 1 (by decide)).2
  have hdiag (i : ZMod 5) : 2*s ≤ hypDist (f i) (f (i+2)) := by
    simpa [mul_comm] using (fit i 2 (by decide)).1
  obtain ⟨z, _, hmin⟩ := Finset.univ.exists_min_image
    (fun i : ZMod 5 => hypDist (f i) (f (i+2))) Finset.univ_nonempty
  let r := hypDist (f z) (f (z+2))
  have hr : 2*s ≤ r := hdiag z
  have hr' : 0 < r := by linarith
  have hLr : L ≤ r := by
    by_contra! hbad
    have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2*s) hL).2 (hr.trans_lt hbad)
    nlinarith only [hsq, hsmall, sq_nonneg L]
  have HAB : r ≤ hypDist (f (z+2)) (f (z+4)) := by
    simpa only [add_assoc, show (2:ZMod 5)+2 = 4 by decide] using
      hmin (z+2) (Finset.mem_univ _)
  have HCD : r ≤ hypDist (f (z+3)) (f z) := by
    simpa only [add_assoc, show (3:ZMod 5)+2 = 0 by decide, add_zero] using
      hmin (z+3) (Finset.mem_univ _)
  have HAC : hypDist (f (z+2)) (f (z+3)) ≤ L := by
    simpa only [add_assoc, show (2:ZMod 5)+1 = 3 by decide] using hedge (z+2)
  have HBC : hypDist (f (z+4)) (f (z+3)) ≤ L := by
    rw [hyp_comm]
    simpa only [add_assoc, show (3:ZMod 5)+1 = 4 by decide] using hedge (z+3)
  have HBD : hypDist (f (z+4)) (f z) ≤ L := by
    simpa only [add_assoc, show (4:ZMod 5)+1 = 0 by decide, add_zero] using hedge (z+4)
  have HAD : hypDist (f (z+2)) (f z) = r := hyp_comm _ _
  have H := two_diagonals_bound _ _ _ _ hr' HAB HCD (HAC.trans hLr) HAD.le
    (HBC.trans hLr) (HBD.trans hLr)
  rw [HAD] at H
  have sqbound {x y : Fin m → ℝ} (h : hypDist x y ≤ L) :
      hypDist x y ^ 2 ≤ L^2 := (sq_le_sq₀ (cycle_hyp_nonneg _ _) hL).2 h
  nlinarith only [H, sqbound HAC, sqbound HBC, sqbound HBD, hsmall,
    (sq_le_sq₀ (by positivity : 0 ≤ 2*s) hr'.le).2 hr]

/-- Every cycle of length at least four has hyperbolic distortion at least 2 / √3,
in every real hyperbolic dimension and at every positive choice of scale. -/
theorem cycle_distortion_bound {n m : ℕ} (hn : 4 ≤ n) {f : ZMod n → Fin m → ℝ}
    {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L) (fit : CycleFits f s L) : 4*s^2 ≤ 3*L^2 := by
  by_cases h : n = 5
  · subst n
    exact pentagon_bound hs hL fit
  · exact cycle_except_five hn h hs hL fit

/-- Restricting a graph embedding to an isometric cycle gives the same obstruction for the
original rational distortion parameters. -/
theorem isometric_cycle_obstructs_embedAt {v n m p q : ℕ} {G : SimpleGraph (Fin v)}
    (hn : 4 ≤ n) (hq : 0 < q) (c : ZMod n → Fin v)
    (hc : ∀ i (j : ℕ), j ≤ n → G.dist (c i) (c (i+j)) = min j (n-j))
    (he : EmbedAt G m p q) : 4*q^2 ≤ 3*p^2 := by
  obtain ⟨s, hs, f, hf⟩ := he
  have fits : CycleFits (fun i => f (c i)) (s*q) (s*p) := by
    intro i j hj
    simpa only [hc i j hj] using hf (c i) (c (i+j))
  have h := cycle_distortion_bound hn (mul_pos hs (Nat.cast_pos.mpr hq))
    (mul_nonneg hs.le (Nat.cast_nonneg p)) fits
  have h' : (4 * (q:ℝ)^2) * s^2 ≤ (3 * (p:ℝ)^2) * s^2 := by
    linarith only [h]
  exact_mod_cast le_of_mul_le_mul_right h' (sq_pos_of_pos hs)

end HyperbolicGraph

/-! Upper-half-plane coordinates for finite tree embeddings in the hyperboloid. -/

namespace HyperbolicGraph

open OMA.S_mo_215550
open Filter Set
open scoped BigOperators Topology

/-- Spatial coordinates of an upper-half-plane point on the unit hyperboloid. -/
noncomputable def halfPoint (x y : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then x / y else (x ^ 2 + y ^ 2 - 1) / (2 * y)

theorem height_halfPoint (x : ℝ) {y : ℝ} (hy : 0 < y) :
    height (halfPoint x y) = (x ^ 2 + y ^ 2 + 1) / (2 * y) := by
  have heq : 1 + ((x / y) ^ 2 + ((x ^ 2 + y ^ 2 - 1) / (2 * y)) ^ 2) =
      ((x ^ 2 + y ^ 2 + 1) / (2 * y)) ^ 2 := by
    field_simp
    ring
  unfold height
  simp only [Fin.sum_univ_two, halfPoint, if_true, one_ne_zero, if_false]
  rw [heq, Real.sqrt_sq (by positivity)]

/-- The hyperbolic cosine of distance in the upper-half-plane model. -/
theorem cosh_hypDist_halfPoint (x x' : ℝ) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    Real.cosh (hypDist (halfPoint x y) (halfPoint x' y')) =
      ((x - x') ^ 2 + y ^ 2 + y' ^ 2) / (2 * y * y') := by
  have hLorentz : height (halfPoint x y) * height (halfPoint x' y') -
      ∑ i, halfPoint x y i * halfPoint x' y' i =
      ((x - x') ^ 2 + y ^ 2 + y' ^ 2) / (2 * y * y') := by
    rw [height_halfPoint x hy, height_halfPoint x' hy']
    simp only [Fin.sum_univ_two, halfPoint, if_true, one_ne_zero, if_false]
    field_simp
    ring
  have hLower : 1 ≤ ((x - x') ^ 2 + y ^ 2 + y' ^ 2) / (2 * y * y') := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]
  rw [hypDist, hLorentz, Real.cosh_arcosh hLower]

private theorem log_cosh_bounds {x : ℝ} (hx : 0 ≤ x) :
    Real.log (Real.cosh x) ≤ x ∧ x ≤ Real.log 2 + Real.log (Real.cosh x) := by
  have hsmall : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (neg_le_self hx)]
  have hlarge : Real.exp x ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos x) hsmall
  · simpa only [Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.cosh_pos x).ne']
      using Real.log_le_log (Real.exp_pos x) hlarge

/-- A positive finite limit after multiplying the hyperbolic cosine by `r^d`
determines the leading coefficient of the distance on the scale `-log r`. -/
theorem tendsto_dist_div_neg_log {f : ℝ → ℝ} {d : ℕ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ f r)
    (hn : Tendsto (fun r : ℝ => Real.cosh (f r) * r ^ d) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun r : ℝ => f r / (-Real.log r)) (𝓝[>] 0) (𝓝 (d : ℝ)) := by
  let A (r : ℝ) := Real.log (Real.cosh (f r) * r ^ d)
  let S (r : ℝ) := -Real.log r
  have hA : Tendsto A (𝓝[>] 0) (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hn
  have hS : Tendsto S (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hLow : Tendsto (fun r => A r / S r + (d : ℝ)) (𝓝[>] 0) (𝓝 (d : ℝ)) := by
    simpa using (hA.div_atTop hS).add_const (d : ℝ)
  have hHigh : Tendsto (fun r => (Real.log 2 + A r) / S r + (d : ℝ))
      (𝓝[>] 0) (𝓝 (d : ℝ)) := by
    simpa using (((hA.const_add (Real.log 2)).div_atTop hS).add_const (d : ℝ))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      A r / S r + (d : ℝ) ≤ f r / S r ∧
      f r / S r ≤ (Real.log 2 + A r) / S r + (d : ℝ) := by
    filter_upwards [hpos, hS.eventually_gt_atTop 0, hf] with r hr hs hfr
    have hid : A r = Real.log (Real.cosh (f r)) - (d : ℝ) * S r := by
      dsimp [A, S]
      rw [Real.log_mul (Real.cosh_pos _).ne' (pow_ne_zero d hr.ne'), Real.log_pow]
      ring
    obtain ⟨hl, hu⟩ := log_cosh_bounds hfr
    rw [hid]
    constructor <;> field_simp [hs.ne'] <;> nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- Finitely many asymptotically correct pair distances admit a common scale
with distortion at most `1 + ε`. An index with target zero has exact distance zero. -/
theorem finite_distortion_of_tendsto {ι : Type*} [Finite ι] (d : ι → ℕ)
    (dist : ℝ → ι → ℝ)
    (hlim : ∀ i, Tendsto (fun r : ℝ => dist r i / (-Real.log r))
      (𝓝[>] 0) (𝓝 (d i : ℝ)))
    (hzero : ∀ i, d i = 0 → ∀ r, 0 < r → dist r i = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ s : ℝ, 0 < s ∧
      ∀ i, s * d i ≤ dist r i ∧ dist r i ≤ (1 + ε) * s * d i := by
  let a := 2 / (2 + ε)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have ha₂ : 1 < (1 + ε) * a := by
    dsimp [a]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hpair (i : ι) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      a * d i ≤ dist r i / (-Real.log r) ∧
      dist r i / (-Real.log r) ≤ (1 + ε) * a * d i := by
    by_cases hz : d i = 0
    · filter_upwards [hrpos] with r hr
      simp [hz, hzero i hz r hr]
    · have hdi : 0 < (d i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have h₁ : a * d i < (d i : ℝ) := by nlinarith [mul_pos (sub_pos.mpr ha₁) hdi]
      have h₂ : (d i : ℝ) < (1 + ε) * a * d i := by
        nlinarith [mul_pos (sub_pos.mpr ha₂) hdi]
      filter_upwards [(hlim i).eventually (Ioo_mem_nhds h₁ h₂)] with r hr
      exact ⟨hr.1.le, hr.2.le⟩
  obtain ⟨r, hr, hr', hrall⟩ := (hrpos.and (hrlt.and (eventually_all.2 hpair))).exists
  have hs : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr')
  refine ⟨r, hr, hr', a * (-Real.log r), mul_pos ha hs, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := hrall i
  constructor
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using ((le_div_iff₀ hs).mp hl)
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using ((div_le_iff₀ hs).mp hu)

end HyperbolicGraph

namespace HyperbolicGraph
open Filter
open scoped Topology

/-- After the common prefix, the two word lengths give the distance in the rooted tree. -/
def prefixDist : List ℕ → List ℕ → ℕ
  | [], q => q.length
  | _ :: p, [] => p.length + 1
  | a :: p, b :: q => if a = b then prefixDist p q else (p.length + 1) + (q.length + 1)

/-- The horizontal coordinate of the finite word at scale r. -/
noncomputable def horizontal (r : ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: p => (a : ℝ) + r * horizontal r p

noncomputable def vertical (r : ℝ) (p : List ℕ) : ℝ := r ^ p.length

noncomputable def numerator (r : ℝ) (p q : List ℕ) : ℝ :=
  ((horizontal r p - horizontal r q)^2 + (vertical r p)^2 + (vertical r q)^2) / 2

/-- Removing the common prefix cancels exactly the same power of r in numerator and denominator. -/
noncomputable def residual (r : ℝ) : List ℕ → List ℕ → ℝ
  | [], q => numerator r [] q
  | a :: p, [] => numerator r (a :: p) []
  | a :: p, b :: q =>
      if a = b then residual r p q else numerator r (a :: p) (b :: q)

theorem horizontal_continuous (p : List ℕ) : Continuous (fun r => horizontal r p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

private theorem numerator_continuous (p q : List ℕ) : Continuous (fun r => numerator r p q) :=
  (((((horizontal_continuous p).sub (horizontal_continuous q)).pow 2).add
    ((continuous_id.pow p.length).pow 2)).add ((continuous_id.pow q.length).pow 2)).div_const _

theorem residual_continuous (p q : List ℕ) : Continuous (fun r => residual r p q) := by
  induction p generalizing q with
  | nil => exact numerator_continuous [] q
  | cons a p ih =>
    cases q with
    | nil => exact numerator_continuous _ _
    | cons b q =>
      by_cases h : a = b
      · simpa only [residual, if_pos h] using ih q
      · simpa only [residual, if_neg h] using numerator_continuous (a::p) (b::q)

theorem residual_zero_pos (p q : List ℕ) : 0 < residual 0 p q := by
  induction p generalizing q with
  | nil =>
    simp only [residual, numerator, horizontal, vertical, List.length_nil, pow_zero]
    positivity
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [residual, numerator, horizontal, vertical, List.length_nil, pow_zero]
      positivity
    | cons b q =>
      by_cases h : a = b
      · simpa only [residual, if_pos h] using ih q
      · have different : (a : ℝ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
        simp only [residual, if_neg h, numerator, horizontal, zero_mul, add_zero]
        exact div_pos (add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero different) (sq_nonneg _))
          (sq_nonneg _)) (by norm_num)

private theorem vertical_cons (r : ℝ) (a : ℕ) (p : List ℕ) :
    vertical r (a::p) = r * vertical r p := by simp [vertical, pow_succ, mul_comm]

private theorem numerator_cons (r : ℝ) (a : ℕ) (p q : List ℕ) :
    numerator r (a::p) (a::q) = r^2 * numerator r p q := by
  simp only [numerator, horizontal, vertical_cons]
  ring

/-- The normalized hyperbolic cosine is a continuous function with a positive limit at zero. -/
theorem prefix_normalize {r : ℝ} (hr : 0 < r) (p q : List ℕ) :
    numerator r p q / (vertical r p * vertical r q) * r^(prefixDist p q) = residual r p q := by
  have pos (v : List ℕ) : 0 < vertical r v := pow_pos hr _
  induction p generalizing q with
  | nil =>
    simp only [residual, prefixDist, vertical, List.length_nil, pow_zero, one_mul]
    exact div_mul_cancel₀ _ (pow_pos hr _).ne'
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [residual, prefixDist, vertical, List.length_cons, List.length_nil, pow_zero, mul_one]
      exact div_mul_cancel₀ _ (pow_pos hr _).ne'
    | cons b q =>
      by_cases h : a = b
      · subst b
        simp only [prefixDist, residual, if_true, numerator_cons, vertical_cons]
        rw [← ih q]
        field_simp [hr.ne', (pos p).ne', (pos q).ne']
      · simp only [prefixDist, residual, if_neg h]
        rw [pow_add]
        change _ / (vertical r (a::p) * vertical r (b::q)) *
          (vertical r (a::p) * vertical r (b::q)) = _
        exact div_mul_cancel₀ _ (mul_pos (pos _) (pos _)).ne'

theorem prefixDist_self (p : List ℕ) : prefixDist p p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa only [prefixDist, if_true] using ih

theorem prefixDist_pos_of_ne {p q : List ℕ} (h : p ≠ q) : 0 < prefixDist p q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact (h rfl).elim
    | cons b q => exact Nat.zero_lt_succ _
  | cons a p ih =>
    cases q with
    | nil => exact Nat.zero_lt_succ _
    | cons b q =>
      by_cases same : a = b
      · subst b
        simpa only [prefixDist, if_true] using ih (q := q) (fun e => h (e ▸ rfl))
      · simp only [prefixDist, if_neg same]
        omega

end HyperbolicGraph

namespace HyperbolicGraph
open SimpleGraph SimpleGraph.Walk

private theorem path_length_dist {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q,hq,hlen⟩ := p.reachable.exists_path_of_dist
  have heq : p = q := congrArg Subtype.val ((h.subsingleton_path u v).elim ⟨p,hp⟩ ⟨q,hq⟩)
  simpa only [heq] using hlen

private theorem separated_path {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic)
    {r a b u v : V} (hra : G.Adj r a) (hrb : G.Adj r b)
    (p : G.Walk a u) (q : G.Walk b v) (hab : a ≠ b)
    (hp : (cons hra p).IsPath) (hq : (cons hrb q).IsPath) :
    ((cons hra p).reverse.append (cons hrb q)).IsPath := by
  apply (h.isPath_iff_isChain _).2
  rw [edges_append]
  apply List.IsChain.append ((h.isPath_iff_isChain _).1 hp.reverse) ((h.isPath_iff_isChain _).1 hq)
  simp [edges_reverse, edges_cons, Sym2.eq, hab, hrb.ne]

/-- Sequence of vertex labels along a walk, dropping its common root. -/
def walkCode {V : Type*} {G : SimpleGraph V} (lab : V → ℕ) {u v : V}
    (p : G.Walk u v) : List ℕ :=
  match p with
  | .nil => []
  | @cons _ _ _ a _ _ tail => lab a :: walkCode lab tail

private theorem walkCode_length {V : Type*} {G : SimpleGraph V} (lab : V → ℕ)
    {u v : V} (p : G.Walk u v) : (walkCode lab p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [walkCode, List.length_cons, length_cons, ih]

theorem rooted_path_dist {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic)
    (lab : V ↪ ℕ) {r u v : V} (p : G.Walk r u) (q : G.Walk r v)
    (hp : p.IsPath) (hq : q.IsPath) :
    prefixDist (walkCode lab p) (walkCode lab q) = G.dist u v := by
  induction p generalizing v with
  | nil =>
    simpa only [walkCode, prefixDist, walkCode_length] using path_length_dist h q hq
  | @cons r a u hra p ih =>
    cases q with
    | nil =>
      rw [SimpleGraph.dist_comm]
      simpa only [walkCode, prefixDist, walkCode_length, length_cons] using
        path_length_dist h (cons hra p) hp
    | @cons _ b v hrb q =>
      by_cases hab : a = b
      · subst b
        simpa only [walkCode, prefixDist, if_true] using
          ih q ((cons_isPath_iff ..).mp hp).1 ((cons_isPath_iff ..).mp hq).1
      · have labs : lab a ≠ lab b := fun he => hab (lab.injective he)
        have lens := path_length_dist h _ (separated_path h hra hrb p q hab hp hq)
        simpa only [walkCode, prefixDist, if_neg labs, walkCode_length, length_append,
          length_reverse, length_cons] using lens

/-- The vertex metric of a finite tree is exactly a finite word-prefix metric. -/
theorem finite_tree_prefix {V : Type*} [Fintype V] (G : SimpleGraph V) (ht : G.IsTree) :
    ∃ code : V → List ℕ, ∀ u v, prefixDist (code u) (code v) = G.dist u v := by
  classical
  let root : V := ht.connected.nonempty.some
  let lab : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  choose p hp hunique using ht.existsUnique_path root
  exact ⟨fun v => walkCode lab (p v), fun u v => rooted_path_dist ht.isAcyclic lab _ _ (hp u) (hp v)⟩

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550 Filter
open scoped Topology

noncomputable def wordPoint (r : ℝ) (p : List ℕ) := halfPoint (horizontal r p) (vertical r p)

theorem normalized_cosh_wordPoint {r : ℝ} (hr : 0 < r) (p q : List ℕ) :
    Real.cosh (hypDist (wordPoint r p) (wordPoint r q)) * r^(prefixDist p q) = residual r p q := by
  have pos (v : List ℕ) : 0 < vertical r v := pow_pos hr _
  rw [wordPoint, wordPoint, cosh_hypDist_halfPoint _ _ (pos p) (pos q)]
  rw [← prefix_normalize hr p q]
  unfold numerator
  ring

theorem wordPoint_dist_limit (p q : List ℕ) :
    Tendsto (fun r : ℝ => hypDist (wordPoint r p) (wordPoint r q) / (-Real.log r))
      (𝓝[>] 0) (𝓝 (prefixDist p q : ℝ)) := by
  apply tendsto_dist_div_neg_log (residual_zero_pos p q)
  · exact Filter.Eventually.of_forall fun _ => Real.arcosh_nonneg (one_le_hyperboloid_inner _ _)
  · apply ((residual_continuous p q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (normalized_cosh_wordPoint (show 0 < r from hr) p q).symm

private theorem hyp_self_word {m : ℕ} (x : Fin m → ℝ) : hypDist x x = 0 := by
  have pos : 0 ≤ 1 + ∑ i, x i ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [hypDist, height, Real.mul_self_sqrt pos, ← sq, add_sub_cancel_right,
    Real.arcosh, one_pow, sub_self, Real.sqrt_zero, add_zero, Real.log_one]

/-- Every finite set of vertices in the prefix tree has arbitrarily small
multiplicative distortion in the real hyperbolic plane, after one global rescaling. -/
theorem finite_words_approx {V : Type*} [Finite V] (code : V → List ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℝ), 0 < s ∧ ∃ f : V → Fin 2 → ℝ, ∀ u v,
      s * (prefixDist (code u) (code v) : ℝ) ≤ hypDist (f u) (f v) ∧
      hypDist (f u) (f v) ≤ (1+ε) * s * (prefixDist (code u) (code v) : ℝ) := by
  let d (i : V × V) := prefixDist (code i.1) (code i.2)
  let dist (r : ℝ) (i : V × V) := hypDist (wordPoint r (code i.1)) (wordPoint r (code i.2))
  have hz (i : V × V) (h : d i = 0) (r : ℝ) (_ : 0 < r) : dist r i = 0 := by
    have e : code i.1 = code i.2 := by
      by_contra he
      exact (prefixDist_pos_of_ne he).ne' h
    simpa only [dist, e] using hyp_self_word (wordPoint r (code i.2))
  obtain ⟨r, _, _, s, hs, h⟩ :=
    finite_distortion_of_tendsto d dist (fun i => wordPoint_dist_limit (code i.1) (code i.2)) hz hε
  exact ⟨s,hs,fun u => wordPoint r (code u), fun u v => h (u,v)⟩

/-- Embeds all vertex distances of a finite tree in H² within any prescribed factor >1. -/
theorem finite_tree_approx {V : Type*} [Fintype V] (G : SimpleGraph V) (ht : G.IsTree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℝ), 0 < s ∧ ∃ f : V → Fin 2 → ℝ, ∀ u v,
      s * (G.dist u v : ℝ) ≤ hypDist (f u) (f v) ∧
      hypDist (f u) (f v) ≤ (1+ε) * s * (G.dist u v : ℝ) := by
  obtain ⟨code,hd⟩ := finite_tree_prefix G ht
  simpa only [hd] using finite_words_approx code hε

end HyperbolicGraph

/-! Shortest cycle arcs and maximal-clique overlap in the graph metric. -/

namespace HyperbolicGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every simple path of length at most half the girth is a shortest path.
Reachability is supplied by the path itself. -/
theorem dist_eq_length_of_twice_le_girth {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hshort : 2 * p.length ≤ G.girth) :
    G.dist u v = p.length := by
  have hle := SimpleGraph.dist_le p
  by_contra hne
  have hlt : G.dist u v < p.length := lt_of_le_of_ne hle hne
  obtain ⟨q, hq, hlen⟩ := p.reachable.exists_path_of_dist
  have hd : p ≠ q := by
    rintro rfl
    omega
  obtain ⟨_, _, _, c, hc, hbound⟩ := hp.exists_isCycle_length_le_add_of_ne hq hd
  have hg := SimpleGraph.girth_le_length hc
  omega

/-- On a cycle realizing the girth, the ambient distance equals the length
of the shorter of the two arcs, for any choice of distinct endpoints. -/
theorem shortest_cycle_arc_dist {u v : V} (huv : u ≠ v)
    {p : G.Walk u v} {q : G.Walk v u}
    (hc : (p.append q).IsCycle) (hg : G.girth = (p.append q).length) :
    G.dist u v = min p.length q.length := by
  rw [SimpleGraph.Walk.length_append] at hg
  by_cases hp : p.length ≤ q.length
  · rw [min_eq_left hp]
    exact dist_eq_length_of_twice_le_girth
      (hc.isPath_of_append_left (SimpleGraph.Walk.not_nil_of_ne huv.symm)) (by omega)
  · rw [min_eq_right (by omega), G.dist_comm (u := u) (v := v)]
    exact dist_eq_length_of_twice_le_girth
      (hc.isPath_of_append_right (SimpleGraph.Walk.not_nil_of_ne huv)) (by omega)

/-- At any two specified vertices of a shortest cycle its two arcs realize
the graph distance through their minimum. The arcs reconstruct a rotation of
the original cycle rather than an unrelated closed walk of the same length. -/
theorem shortest_cycle_vertex_dist [DecidableEq V] {a u v : V} {w : G.Walk a a}
    (hc : w.IsCycle) (hg : G.girth = w.length) (hu : u ∈ w.support)
    (hv : v ∈ w.support) (hne : u ≠ v) :
    ∃ (p : G.Walk u v) (q : G.Walk v u),
      p.append q = w.rotate u hu ∧
      G.dist u v = min p.length q.length := by
  let r := w.rotate u hu
  have hv' : v ∈ r.support := (w.mem_support_rotate_iff u hu).2 hv
  have hr : r.IsCycle := hc.rotate hu
  have hlen : G.girth = r.length := by simpa [r] using hg
  let p := r.takeUntil v hv'
  let q := r.dropUntil v hv'
  have hpq : p.append q = r := r.take_spec hv'
  exact ⟨p, q, hpq,
    shortest_cycle_arc_dist hne (hpq.symm ▸ hr) (hpq.symm ▸ hlen)⟩

/-- Two nonadjacent common neighbors of an edge span an isometric diamond.
The map is defined on the same four vertices as the diamond distortion bound. -/
theorem isometric_diamond_of_common_neighbors {a b x y : V}
    (hab : G.Adj a b) (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hya : G.Adj y a) (hyb : G.Adj y b) :
    ∃ f : Fin 4 → V, ∀ i j, G.dist (f i) (f j) = diamond.dist i j := by
  have hed : G.edist x y = 2 := SimpleGraph.edist_eq_two_iff.mpr
    ⟨hxy, hn, a, G.mem_commonNeighbors.mpr ⟨hxa, hya⟩⟩
  have dxy : G.dist x y = 2 := by simp [SimpleGraph.dist, hed]
  have dyx : G.dist y x = 2 := (G.dist_comm (u := y) (v := x)).trans dxy
  have d {u v : V} (h : G.Adj u v) : G.dist u v = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr h
  refine ⟨![x,y,a,b], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diamond_dist, dxy, dyx, d hab, d hab.symm, d hxa, d hxa.symm,
      d hxb, d hxb.symm, d hya, d hya.symm, d hyb, d hyb.symm]

/-- Distinct maximal cliques sharing two vertices force an isometric diamond.
The argument does not require the ambient graph to be finite or connected. -/
theorem isometric_diamond_of_maximal_cliques_overlap {K L : Set V}
    (hK : Maximal G.IsClique K) (hL : Maximal G.IsClique L) (hne : K ≠ L)
    {a b : V} (hab : a ≠ b) (haK : a ∈ K) (hbK : b ∈ K)
    (haL : a ∈ L) (hbL : b ∈ L) :
    ∃ f : Fin 4 → V, ∀ i j, G.dist (f i) (f j) = diamond.dist i j := by
  classical
  by_contra hnone
  have cross {x y : V} (hx : x ∈ K) (hy : y ∈ L) (hxy : x ≠ y) : G.Adj x y := by
    by_contra hn
    have hxa : x ≠ a := by rintro rfl; exact hn (hL.1 haL hy hxy)
    have hxb : x ≠ b := by rintro rfl; exact hn (hL.1 hbL hy hxy)
    have hya : y ≠ a := by rintro rfl; exact hn (hK.1 hx haK hxy)
    have hyb : y ≠ b := by rintro rfl; exact hn (hK.1 hx hbK hxy)
    exact hnone (isometric_diamond_of_common_neighbors (hK.1 haK hbK hab) hxy hn
      (hK.1 hx haK hxa) (hK.1 hx hbK hxb) (hL.1 hy haL hya) (hL.1 hy hbL hyb))
  have hu : G.IsClique (K ∪ L) := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hK.1 hx hy hxy
    · exact cross hx hy hxy
    · exact (cross hy hx hxy.symm).symm
    · exact hL.1 hx hy hxy
  have hUK : K ∪ L ⊆ K := hK.2 hu Set.subset_union_left
  have hUL : K ∪ L ⊆ L := hL.2 hu Set.subset_union_right
  exact hne (Set.Subset.antisymm (Set.subset_union_left.trans hUL)
    (Set.subset_union_right.trans hUK))

/-- In a finite graph without an isometric diamond each edge belongs to a
unique maximal clique. -/
theorem existsUnique_maximal_clique_of_no_diamond [Finite V]
    (hn : ¬ ∃ f : Fin 4 → V, ∀ i j, G.dist (f i) (f j) = diamond.dist i j)
    {a b : V} (hab : G.Adj a b) :
    ∃! K : Set V, Maximal G.IsClique K ∧ a ∈ K ∧ b ∈ K := by
  classical
  have hp : G.IsClique {a, b} := SimpleGraph.isClique_pair.mpr (fun _ => hab)
  obtain ⟨K, hsub, hK⟩ := Finite.exists_le_maximal hp
  have ha : a ∈ K := hsub (by simp)
  have hb : b ∈ K := hsub (by simp)
  refine ⟨K, ⟨hK, ha, hb⟩, ?_⟩
  rintro L ⟨hL, haL, hbL⟩
  by_contra hne
  exact hn (isometric_diamond_of_maximal_cliques_overlap hL hK hne hab.ne haL hbL ha hb)

/-- Every map preserving the diamond's graph metric is an induced graph
embedding, with the original map as its vertex function. -/
def diamondEmbeddingOfDistances (f : Fin 4 → V)
    (hf : ∀ i j, G.dist (f i) (f j) = diamond.dist i j) : diamond ↪g G where
  toFun := f
  inj' := by
    intro i j he
    by_contra hn
    have hzero : diamond.dist i j = 0 := by rw [← hf i j, he, SimpleGraph.dist_self]
    rw [diamond_dist, if_neg hn] at hzero
    split_ifs at hzero
  map_rel_iff' := by
    intro i j
    change G.Adj (f i) (f j) ↔ diamond.Adj i j
    simp only [← SimpleGraph.dist_eq_one_iff_adj, hf]

end HyperbolicGraph

namespace HyperbolicGraph
open SimpleGraph SimpleGraph.Walk

private theorem swap_cycle {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (q : G.Walk v u) (hc : (p.append q).IsCycle) :
    (q.append p).IsCycle := by
  obtain ⟨ht, hn, hs⟩ := (isCycle_def _).mp hc
  apply (isCycle_def _).mpr
  refine ⟨?_, ?_, ?_⟩
  · rw [isTrail_def, edges_append] at ht ⊢
    exact List.perm_append_comm.nodup_iff.mp ht
  · have hl := hc.three_le_length
    rw [length_append] at hl
    intro he
    have := congrArg length he
    simp only [length_append, length_nil] at this
    omega
  · rw [tail_support_append] at hs ⊢
    exact List.perm_append_comm.nodup_iff.mp hs

/-- Two indices on a girth cycle have ambient distance equal to the shorter of the two arc lengths. -/
theorem girth_dist_ordered {V : Type*} {G : SimpleGraph V} {u : V} {w : G.Walk u u}
    (hc : w.IsCycle) (hg : G.girth = w.length) {i j : ℕ} (hij : i ≤ j) (hj : j < w.length) :
    G.dist (w.getVert i) (w.getVert j) = min (j-i) (w.length-(j-i)) := by
  by_cases eq : i = j
  · subst j
    simp
  let c := (w.drop i).append (w.take i)
  have hc' : c.IsCycle := swap_cycle _ _ (by rwa [append_take_drop_eq])
  have hi : i ≤ w.length := by omega
  have clen : c.length = w.length := by
    simp only [c, length_append, drop_length, take_length, min_eq_left hi]
    omega
  have e : c.getVert (j-i) = w.getVert j := by
    have short : j-i < (w.drop i).length := by simp only [drop_length]; omega
    simp only [c, getVert_append, if_pos short, drop_getVert, Nat.add_sub_of_le hij]
  have hne : w.getVert i ≠ c.getVert (j-i) := by
    rw [e]
    intro same
    exact eq (hc.getVert_injOn' (by change i ≤ w.length-1; omega)
      (by change j ≤ w.length-1; omega) same)
  have h := shortest_cycle_arc_dist (G := G) hne
    (p := c.take (j-i)) (q := c.drop (j-i)) (by rwa [append_take_drop_eq])
    (by rw [append_take_drop_eq, clen, hg])
  simpa only [take_length, drop_length, clen, e, min_eq_left (show j-i ≤ w.length by omega)] using h

/-- Moving forward by j positions modulo the cycle length gives the cyclic metric. -/
theorem girth_dist_advance {V : Type*} {G : SimpleGraph V} {u : V} {w : G.Walk u u}
    (hc : w.IsCycle) (hg : G.girth = w.length) {i j : ℕ} (hi : i < w.length)
    (hj : j ≤ w.length) :
    G.dist (w.getVert i) (w.getVert ((i+j) % w.length)) = min j (w.length-j) := by
  by_cases h : i+j < w.length
  · rw [Nat.mod_eq_of_lt h, girth_dist_ordered hc hg (by omega : i ≤ i+j) h]
    simp
  · have hn : w.length ≤ i+j := by omega
    have hr : i+j-w.length < w.length := by omega
    have hmod : (i+j) % w.length = i+j-w.length := by
      rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt hr]
    rw [hmod, G.dist_comm (u := w.getVert i),
      girth_dist_ordered hc hg (by omega : i+j-w.length ≤ i) hi]
    omega

end HyperbolicGraph

/-! The maximal-clique incidence graph doubles original graph distances. -/

namespace HyperbolicGraph

variable {V : Type*}

abbrev MaxClique (G : SimpleGraph V) := {K : Set V // Maximal G.IsClique K}
abbrev CliqueIncidenceVertex (G : SimpleGraph V) := V ⊕ MaxClique G

/-- Bipartite incidence between vertices and maximal cliques. -/
def cliqueIncidence (G : SimpleGraph V) : SimpleGraph (CliqueIncidenceVertex G) where
  Adj x y := match x, y with
    | .inl u, .inr K => u ∈ K.val
    | .inr K, .inl u => u ∈ K.val
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

theorem edge_mem_maxClique [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ∃ K : MaxClique G, u ∈ K.val ∧ v ∈ K.val := by
  classical
  have hp : G.IsClique {u, v} := SimpleGraph.isClique_pair.mpr (fun _ => h)
  obtain ⟨K, hsub, hK⟩ := Finite.exists_le_maximal hp
  exact ⟨⟨K, hK⟩, hsub (by simp), hsub (by simp)⟩

/-- Every original walk lifts to one of twice the length by inserting one
maximal clique for each edge. Uniqueness of the inserted clique is immaterial. -/
theorem lift_to_cliqueIncidence [Finite V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∃ q : (cliqueIncidence G).Walk (.inl u) (.inl v), q.length = 2 * p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons u w v h p ih =>
    obtain ⟨K, hu, hw⟩ := edge_mem_maxClique h
    obtain ⟨q, hq⟩ := ih
    have h₁ : (cliqueIncidence G).Adj (.inl u) (.inr K) := hu
    have h₂ : (cliqueIncidence G).Adj (.inr K) (.inl w) := hw
    refine ⟨.cons h₁ (.cons h₂ q), ?_⟩
    simp only [SimpleGraph.Walk.length_cons]
    omega

private def Compress (G : SimpleGraph V) (x : CliqueIncidenceVertex G) (v : V) (n : ℕ) : Prop :=
  match x with
  | .inl u => ∃ p : G.Walk u v, 2 * p.length ≤ n
  | .inr K => ∀ u ∈ K.val, ∃ p : G.Walk u v, 2 * p.length ≤ n + 1

private theorem compress_cliqueIncidence_walk {G : SimpleGraph V} {a b : CliqueIncidenceVertex G}
    (p : (cliqueIncidence G).Walk a b) :
    ∀ v : V, b = .inl v → Compress G a v p.length := by
  induction p with
  | @nil a =>
    intro v hv
    subst a
    exact ⟨.nil, by simp⟩
  | @cons a b c h p ih =>
    intro v hv
    have ht := ih v hv
    cases a with
    | inl u =>
      cases b with
      | inl w => exact False.elim h
      | inr K => exact ht u h
    | inr K =>
      cases b with
      | inr L => exact False.elim h
      | inl w =>
        intro u hu
        obtain ⟨q, hq⟩ := ht
        by_cases he : u = w
        · subst u
          exact ⟨q, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
        · have huw : G.Adj u w := K.property.1 hu h he
          exact ⟨.cons huw q, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- Every walk between original vertices projects to an original walk at most
half as long. Two incidence edges that return to the same vertex can disappear. -/
theorem project_from_cliqueIncidence {G : SimpleGraph V} {u v : V}
    (p : (cliqueIncidence G).Walk (.inl u) (.inl v)) :
    ∃ q : G.Walk u v, 2 * q.length ≤ p.length :=
  compress_cliqueIncidence_walk p v rfl

theorem cliqueIncidence_dist [Finite V] (G : SimpleGraph V) (hG : G.Connected) (u v : V) :
    (cliqueIncidence G).dist (.inl u) (.inl v) = 2 * G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨P, hP⟩ := lift_to_cliqueIncidence p
  obtain ⟨Q, hQ⟩ := P.reachable.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := project_from_cliqueIncidence Q
  have hI := SimpleGraph.dist_le P
  have hV := SimpleGraph.dist_le q
  omega

theorem cliqueIncidence_connected [Finite V] (G : SimpleGraph V) (hG : G.Connected) :
    (cliqueIncidence G).Connected := by
  classical
  obtain ⟨root⟩ := hG.nonempty
  have horig (u : V) : (cliqueIncidence G).Reachable (.inl root) (.inl u) := by
    obtain ⟨p⟩ := hG.preconnected root u
    obtain ⟨P, -⟩ := lift_to_cliqueIncidence p
    exact P.reachable
  apply ((cliqueIncidence G).connected_iff_exists_forall_reachable).mpr
  refine ⟨.inl root, fun x => ?_⟩
  cases x with
  | inl u => exact horig u
  | inr K =>
    have hn : K.val.Nonempty := by
      by_contra he
      have hzero : K.val = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      have hsub : K.val ⊆ {root} := by simp [hzero]
      have hback : ({root} : Set V) ⊆ K.val := K.property.2 (SimpleGraph.isClique_singleton _) hsub
      have : root ∈ K.val := hback (by simp)
      simp [hzero] at this
    obtain ⟨u, hu⟩ := hn
    have he : (cliqueIncidence G).Adj (.inl u) (.inr K) := hu
    exact (horig u).trans he.reachable

private theorem right_of_left_adj {G : SimpleGraph V} {u : V} {b : CliqueIncidenceVertex G}
    (h : (cliqueIncidence G).Adj (.inl u) b) : ∃ K : MaxClique G, b = .inr K := by
  cases b with
  | inl v => exact False.elim h
  | inr K => exact ⟨K, rfl⟩

private theorem left_of_right_adj {G : SimpleGraph V} {K : MaxClique G}
    {b : CliqueIncidenceVertex G} (h : (cliqueIncidence G).Adj (.inr K) b) :
    ∃ u : V, b = .inl u := by
  cases b with
  | inl u => exact ⟨u, rfl⟩
  | inr L => exact False.elim h

private theorem incidence_even_vertex {G : SimpleGraph V} {root : V}
    (w : (cliqueIncidence G).Walk (.inl root) (.inl root)) (i : ℕ) (hi : 2*i ≤ w.length) :
    ∃ v : V, w.getVert (2*i) = .inl v := by
  induction i with
  | zero => exact ⟨root, by simp⟩
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih (by omega)
    have h₁ := w.adj_getVert_succ (i := 2*i) (by omega)
    rw [hv] at h₁
    obtain ⟨K, hK⟩ := right_of_left_adj h₁
    have h₂ := w.adj_getVert_succ (i := 2*i+1) (by omega)
    rw [hK, show 2*i+1+1 = 2*(i+1) by omega] at h₂
    exact left_of_right_adj h₂

private theorem incidence_odd_clique {G : SimpleGraph V} {root : V}
    (w : (cliqueIncidence G).Walk (.inl root) (.inl root)) (i : ℕ) (hi : 2*i < w.length) :
    ∃ K : MaxClique G, w.getVert (2*i+1) = .inr K := by
  obtain ⟨v, hv⟩ := incidence_even_vertex w i hi.le
  have h := w.adj_getVert_succ hi
  rw [hv] at h
  exact right_of_left_adj h

/-- An incidence cycle, rotated to begin at an original vertex, indexed by its
original vertices and intervening maximal cliques. -/
structure IncidenceCycleIndex (G : SimpleGraph V) (k : ℕ) where
  root : V
  walk : (cliqueIncidence G).Walk (.inl root) (.inl root)
  isCycle : walk.IsCycle
  length_eq : walk.length = 2*(k+2)
  vertices : Fin (k+2) → V
  cliques : Fin (k+2) → MaxClique G
  even_index : ∀ i, walk.getVert (2*i.val) = .inl (vertices i)
  odd_index : ∀ i, walk.getVert (2*i.val+1) = .inr (cliques i)

theorem incidence_cycle_index {G : SimpleGraph V} {a : CliqueIncidenceVertex G}
    (p : (cliqueIncidence G).Walk a a) (hp : p.IsCycle) :
    ∃ (k : ℕ) (d : IncidenceCycleIndex G k), d.walk.length = p.length := by
  classical
  have rooted : ∃ (root : V) (w : (cliqueIncidence G).Walk (.inl root) (.inl root)),
      w.IsCycle ∧ w.length = p.length := by
    cases a with
    | inl root => exact ⟨root,p,hp,rfl⟩
    | inr K =>
      have h := p.adj_getVert_succ (i := 0) (by have := hp.three_le_length; omega)
      rw [p.getVert_zero] at h
      obtain ⟨root, hroot⟩ := left_of_right_adj h
      have hm : Sum.inl root ∈ p.support := hroot ▸ p.getVert_mem_support 1
      exact ⟨root, p.rotate (.inl root) hm, hp.rotate hm, p.length_rotate _ _⟩
  obtain ⟨root,w,hw,hwp⟩ := rooted
  have heven : w.length = 2 * (w.length / 2) := by
    by_contra hn
    have hl : 2 * (w.length/2) + 1 = w.length := by omega
    obtain ⟨K,hK⟩ := incidence_odd_clique w (w.length/2) (by omega)
    rw [hl, w.getVert_length] at hK
    contradiction
  let k := w.length/2 - 2
  have hlen : w.length = 2*(k+2) := by
    dsimp [k]
    have := hw.three_le_length
    omega
  have hv (i : Fin (k+2)) := incidence_even_vertex w i.val (by have := i.isLt; omega)
  have hK (i : Fin (k+2)) := incidence_odd_clique w i.val (by have := i.isLt; omega)
  choose v hv using hv
  choose K hK using hK
  exact ⟨k, ⟨root,w,hw,hlen,v,K,hv,hK⟩, hwp⟩

theorem IncidenceCycleIndex.vertices_injective {G : SimpleGraph V} {k : ℕ}
    (d : IncidenceCycleIndex G k) : Function.Injective d.vertices := by
  intro i j h
  have hl := d.length_eq
  have hi := i.isLt
  have hj := j.isLt
  have he := d.isCycle.getVert_injOn'
    (show 2*i.val ≤ d.walk.length-1 by omega) (show 2*j.val ≤ d.walk.length-1 by omega)
    (by rw [d.even_index i, d.even_index j, h])
  exact Fin.ext (by omega)

theorem IncidenceCycleIndex.cliques_injective {G : SimpleGraph V} {k : ℕ}
    (d : IncidenceCycleIndex G k) : Function.Injective d.cliques := by
  intro i j h
  have hl := d.length_eq
  have hi := i.isLt
  have hj := j.isLt
  have he := d.isCycle.getVert_injOn'
    (show 2*i.val+1 ≤ d.walk.length-1 by omega) (show 2*j.val+1 ≤ d.walk.length-1 by omega)
    (by rw [d.odd_index i, d.odd_index j, h])
  exact Fin.ext (by omega)

theorem IncidenceCycleIndex.consecutive_mem {G : SimpleGraph V} {k : ℕ}
    (d : IncidenceCycleIndex G k) (i : Fin (k+2)) :
    d.vertices i ∈ (d.cliques i).val ∧ d.vertices (i+1) ∈ (d.cliques i).val := by
  have hl := d.length_eq
  have hi := i.isLt
  have ha := d.walk.adj_getVert_succ (i := 2*i.val) (by omega)
  rw [d.even_index i, d.odd_index i] at ha
  have hb := d.walk.adj_getVert_succ (i := 2*i.val+1) (by omega)
  rw [d.odd_index i] at hb
  have hnext : d.walk.getVert (2*i.val+1+1) = Sum.inl (d.vertices (i+1)) := by
    rw [← d.even_index (i+1)]
    by_cases hlt : i.val + 1 < k+2
    · rw [Fin.val_add_one_of_lt' hlt]
      congr 1
    · have he : i.val+1 = k+2 := by omega
      have hz : (i+1).val = 0 := by
        change (i.val + (1 : Fin (k+2)).val) % (k+2) = 0
        rw [Fin.val_one, he, Nat.mod_self]
      rw [hz, show 2*i.val+1+1 = d.walk.length by omega, d.walk.getVert_length]
      simp
  rw [hnext] at hb
  exact ⟨ha,hb⟩

theorem incidence_cycle_arrays {G : SimpleGraph V} {a : CliqueIncidenceVertex G}
    (p : (cliqueIncidence G).Walk a a) (hp : p.IsCycle) :
    ∃ (k : ℕ) (v : Fin (k+2) → V) (K : Fin (k+2) → MaxClique G),
      Function.Injective v ∧ Function.Injective K ∧
      ∀ i, v i ∈ (K i).val ∧ v (i+1) ∈ (K i).val := by
  obtain ⟨k,d,-⟩ := incidence_cycle_index p hp
  exact ⟨k,d.vertices,d.cliques,d.vertices_injective,d.cliques_injective,d.consecutive_mem⟩

private theorem maxClique_eq_of_two_mem {G : SimpleGraph V}
    (hn : ¬ ∃ f : Fin 4 → V, ∀ i j, G.dist (f i) (f j) = diamond.dist i j)
    {K L : MaxClique G} {x y : V} (hxy : x ≠ y)
    (hxK : x ∈ K.val) (hyK : y ∈ K.val) (hxL : x ∈ L.val) (hyL : y ∈ L.val) :
    K = L := by
  by_contra hne
  exact hn (isometric_diamond_of_maximal_cliques_overlap K.property L.property
    (fun h => hne (Subtype.ext h)) hxy hxK hyK hxL hyL)

/-- In the absence of an isometric diamond, an incidence cycle projects to
at least four original vertices. A four-cycle would repeat a maximal clique
on one edge; a six-cycle would put the three edges of a triangle in three
different maximal cliques. -/
theorem IncidenceCycleIndex.four_le_of_no_diamond [Finite V] {G : SimpleGraph V}
    {k : ℕ} (d : IncidenceCycleIndex G k)
    (hn : ¬ ∃ f : Fin 4 → V, ∀ i j, G.dist (f i) (f j) = diamond.dist i j) :
    4 ≤ k + 2 := by
  classical
  by_contra hsmall
  have hcase : k = 0 ∨ k = 1 := by omega
  rcases hcase with rfl | rfl
  · have h0 : d.vertices 0 ∈ (d.cliques 0).val ∧ d.vertices 1 ∈ (d.cliques 0).val :=
      d.consecutive_mem 0
    have h1 : d.vertices 1 ∈ (d.cliques 1).val ∧ d.vertices 0 ∈ (d.cliques 1).val :=
      d.consecutive_mem 1
    have hi : (0 : Fin 2) ≠ 1 := by decide
    have hcl := maxClique_eq_of_two_mem hn (fun h => hi (d.vertices_injective h))
      h0.1 h0.2 h1.2 h1.1
    exact hi (d.cliques_injective hcl)
  · have h0 : d.vertices 0 ∈ (d.cliques 0).val ∧ d.vertices 1 ∈ (d.cliques 0).val :=
      d.consecutive_mem 0
    have h1 : d.vertices 1 ∈ (d.cliques 1).val ∧ d.vertices 2 ∈ (d.cliques 1).val :=
      d.consecutive_mem 1
    have h2 : d.vertices 2 ∈ (d.cliques 2).val ∧ d.vertices 0 ∈ (d.cliques 2).val :=
      d.consecutive_mem 2
    have n01 : d.vertices 0 ≠ d.vertices 1 := fun h =>
      (by decide : (0 : Fin 3) ≠ 1) (d.vertices_injective h)
    have n12 : d.vertices 1 ≠ d.vertices 2 := fun h =>
      (by decide : (1 : Fin 3) ≠ 2) (d.vertices_injective h)
    have n02 : d.vertices 0 ≠ d.vertices 2 := fun h =>
      (by decide : (0 : Fin 3) ≠ 2) (d.vertices_injective h)
    let S : Set V := {d.vertices 0, d.vertices 1, d.vertices 2}
    have hS : G.IsClique S := by
      apply SimpleGraph.IsClique.insert
      · exact SimpleGraph.isClique_pair.mpr (fun _ => (d.cliques 1).property.1 h1.1 h1.2 n12)
      · intro w hw _
        rcases Set.mem_insert_iff.mp hw with he | he
        · subst w
          exact (d.cliques 0).property.1 h0.1 h0.2 n01
        · have e := Set.mem_singleton_iff.mp he
          subst w
          exact (d.cliques 2).property.1 h2.2 h2.1 n02
    obtain ⟨T, hsub, hT⟩ := Finite.exists_le_maximal hS
    let M : MaxClique G := ⟨T, hT⟩
    have m0 : d.vertices 0 ∈ M.val := hsub (by simp [S])
    have m1 : d.vertices 1 ∈ M.val := hsub (by simp [S])
    have m2 : d.vertices 2 ∈ M.val := hsub (by simp [S])
    have e0 : d.cliques 0 = M := maxClique_eq_of_two_mem hn n01 h0.1 h0.2 m0 m1
    have e1 : d.cliques 1 = M := maxClique_eq_of_two_mem hn n12 h1.1 h1.2 m1 m2
    exact (by decide : (0 : Fin 3) ≠ 1) (d.cliques_injective (e0.trans e1.symm))

end HyperbolicGraph

/-! The simple cycles of a block graph lie in maximal cliques. -/

namespace HyperbolicGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every simple cycle has a clique as its vertex set. A graph copy preserves
cycle edges and is injective on vertices; the ambient cycle may have chords. -/
def EveryCycleClique (G : SimpleGraph V) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ e : SimpleGraph.Copy (SimpleGraph.cycleGraph n) G,
    G.IsClique (Set.range e)

private def diamondOrder : Equiv.Perm (Fin 4) := Equiv.swap 1 2

private theorem diamondOrder_adj {i j : Fin 4} (h : (SimpleGraph.cycleGraph 4).Adj i j) :
    diamond.Adj (diamondOrder i) (diamondOrder j) := by
  have hall : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
      diamond.Adj (diamondOrder i) (diamondOrder j) := by
    change ∀ i j : Fin 4, (i - j = 1 ∨ j - i = 1) →
      (diamondOrder i ≠ diamondOrder j ∧
        (2 ≤ (diamondOrder i).val ∨ 2 ≤ (diamondOrder j).val))
    decide
  exact hall i j h

/-- The four-cycle around an isometric diamond would force its missing diagonal. -/
theorem EveryCycleClique.no_isometric_diamond (hG : EveryCycleClique G) :
    ¬ ∃ f : Fin 4 → V, ∀ i j, G.dist (f i) (f j) = diamond.dist i j := by
  rintro ⟨f, hf⟩
  let e := diamondEmbeddingOfDistances f hf
  let c : SimpleGraph.Copy (SimpleGraph.cycleGraph 4) G :=
    ⟨⟨fun i => e (diamondOrder i), fun hij => e.map_adj_iff.mpr (diamondOrder_adj hij)⟩,
      e.injective.comp diamondOrder.injective⟩
  have hcl := hG 4 (by decide) c
  have hi (i : Fin 4) : e i ∈ Set.range c :=
    ⟨diamondOrder.symm i, congrArg e (diamondOrder.apply_symm_apply i)⟩
  have he : e 0 ≠ e 1 := fun heq => (zero_ne_one : (0 : Fin 4) ≠ 1) (e.injective heq)
  have hadj := e.map_adj_iff.mp (hcl (hi 0) (hi 1) he)
  simp [diamond, SimpleGraph.fromRel_adj] at hadj

/-- A cycle alternating between distinct original vertices and distinct maximal
cliques contradicts the condition that each original simple cycle spans a clique.
The first case covers an incidence four-cycle. -/
theorem EveryCycleClique.no_alternating_clique_cycle [Finite V] (hG : EveryCycleClique G)
    {k : ℕ} (v : Fin (k + 2) → V) (K : Fin (k + 2) → MaxClique G)
    (hv : Function.Injective v) (hK : Function.Injective K)
    (hm : ∀ i, v i ∈ (K i).val ∧ v (i + 1) ∈ (K i).val) : False := by
  classical
  have hne (i : Fin (k + 2)) : v i ≠ v (i + 1) := by
    intro he
    have hsum : i + 0 = i + 1 := by simpa only [add_zero] using hv he
    exact (zero_ne_one : (0 : Fin (k + 2)) ≠ 1) (add_left_cancel hsum)
  have hadj (i : Fin (k + 2)) : G.Adj (v i) (v (i + 1)) :=
    (K i).property.1 (hm i).1 (hm i).2 (hne i)
  let c : SimpleGraph.Copy (SimpleGraph.cycleGraph (k + 2)) G := by
    refine ⟨⟨v, ?_⟩, hv⟩
    intro i j hij
    rcases SimpleGraph.cycleGraph_adj.mp hij with hh | hh
    · have he : i = j + 1 := by simpa only [add_comm] using sub_eq_iff_eq_add.mp hh
      simpa only [he] using (hadj j).symm
    · have he : j = i + 1 := by simpa only [add_comm] using sub_eq_iff_eq_add.mp hh
      simpa only [he] using hadj i
  have hcl : G.IsClique (Set.range v) := by
    cases k with
    | zero =>
      refine SimpleGraph.IsClique.subset ?_ (K 0).property.1
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (hm 0).1
      · exact (hm 0).2
    | succ k => exact hG _ (by omega) c
  obtain ⟨M, hsub, hM⟩ := Finite.exists_le_maximal hcl
  have heq (i : Fin (k + 2)) : (K i).val = M :=
    (existsUnique_maximal_clique_of_no_diamond hG.no_isometric_diamond (hadj i)).unique
      ⟨(K i).property, (hm i).1, (hm i).2⟩
      ⟨hM, hsub ⟨i, rfl⟩, hsub ⟨i + 1, rfl⟩⟩
  exact (zero_ne_one : (0 : Fin (k + 2)) ≠ 1)
    (hK (Subtype.ext ((heq 0).trans (heq 1).symm)))

/-- The maximal-clique incidence graph of a finite block graph is a forest. -/
theorem EveryCycleClique.cliqueIncidence_isAcyclic [Finite V] (hG : EveryCycleClique G) :
    (cliqueIncidence G).IsAcyclic := by
  intro a w hw
  obtain ⟨k, v, K, hv, hK, hm⟩ := incidence_cycle_arrays w hw
  exact hG.no_alternating_clique_cycle v K hv hK hm

/-- In the connected case the incidence graph is a tree. -/
theorem EveryCycleClique.cliqueIncidence_isTree [Finite V] (hG : EveryCycleClique G)
    (hc : G.Connected) : (cliqueIncidence G).IsTree :=
  ⟨cliqueIncidence_connected G hc, hG.cliqueIncidence_isAcyclic⟩

end HyperbolicGraph

/-! The maximal-clique incidence forest characterizes the cycle-clique property. -/

namespace HyperbolicGraph

open Fin.NatCast

variable {V : Type*} {G : SimpleGraph V}

/-- In a forest, two cliques containing the same vertex cannot also be joined
by a walk avoiding it, unless they coincide. -/
private theorem equal_cliques_of_avoiding_walk (hJ : (cliqueIncidence G).IsAcyclic)
    {K L : MaxClique G} {u : V} (hu : u ∈ K.val) (hv : u ∈ L.val)
    (w : (cliqueIncidence G).Walk (.inr K) (.inr L))
    (hw : Sum.inl u ∉ w.support) : K = L := by
  classical
  by_contra hn
  have h₁ : (cliqueIncidence G).Adj (.inr K) (.inl u) := hu
  have h₂ : (cliqueIncidence G).Adj (.inl u) (.inr L) := hv
  let p : (cliqueIncidence G).Walk (.inr K) (.inr L) := .cons h₁ (.cons h₂ .nil)
  have hp : p.IsPath := by simp [SimpleGraph.Walk.isPath_def, p, hn]
  have heq : w.toPath = ⟨p, hp⟩ := (hJ.subsingleton_path _ _).elim _ _
  apply hw
  apply w.support_toPath_subset_support
  rw [heq]
  simp [p]

/-- Travel around a cycle through the clique labels of its first `t` edges.
Until one full revolution has elapsed this walk avoids the base vertex. -/
private theorem clique_walk_avoiding {n : ℕ} [NeZero n]
    (v : Fin n → V) (hv : Function.Injective v) (K : Fin n → MaxClique G)
    (hK : ∀ i, v i ∈ (K i).val ∧ v (i + 1) ∈ (K i).val)
    (b : Fin n) (t : ℕ) (ht : t < n) :
    ∃ w : (cliqueIncidence G).Walk (.inr (K b)) (.inr (K (b + (t : Fin n)))),
      Sum.inl (v b) ∉ w.support := by
  induction t with
  | zero =>
    rw [show b + ((0 : ℕ) : Fin n) = b from add_zero b]
    exact ⟨.nil, by simp⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    let j := b + (t : Fin n)
    have hnext : b + ((t + 1 : ℕ) : Fin n) = j + 1 := by
      simp [j, Nat.cast_add, add_assoc]
    have hcast : ((t + 1 : ℕ) : Fin n) ≠ 0 := by
      intro he
      have he' := congrArg Fin.val he
      rw [Fin.val_natCast, Nat.mod_eq_of_lt ht] at he'
      simp at he'
    have hdiff : v b ≠ v (j + 1) := by
      intro he
      have hb : b + ((t + 1 : ℕ) : Fin n) = b + 0 := by
        simpa only [hnext, add_zero] using (hv he).symm
      exact hcast (add_left_cancel hb)
    have h₁ : (cliqueIncidence G).Adj (.inr (K j)) (.inl (v (j + 1))) := (hK j).2
    have h₂ : (cliqueIncidence G).Adj (.inl (v (j + 1))) (.inr (K (j + 1))) :=
      (hK (j + 1)).1
    let e : (cliqueIncidence G).Walk (.inr (K j)) (.inr (K (j + 1))) :=
      .cons h₁ (.cons h₂ .nil)
    rw [hnext]
    refine ⟨w.append e, ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff]
    simp [e, hw, hdiff]

/-- If the vertex/maximal-clique incidence graph is acyclic, the vertices of
every original simple cycle belong to one maximal clique. -/
theorem everyCycleClique_of_cliqueIncidence_isAcyclic [Finite V]
    (hJ : (cliqueIncidence G).IsAcyclic) : EveryCycleClique G := by
  classical
  intro n hn e
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hadj (i : Fin (k + 3)) : G.Adj (e i) (e (i + 1)) := by
    apply e.toHom.map_adj
    apply SimpleGraph.cycleGraph_adj.mpr
    right
    abel
  choose K hstart hend using fun i => edge_mem_maxClique (hadj i)
  have hK (i : Fin (k + 3)) := And.intro (hstart i) (hend i)
  have hstep (i : Fin (k + 3)) : K i = K (i + 1) := by
    have hwrap : i + 1 + ((k + 2 : ℕ) : Fin (k + 3)) = i := by
      calc
        _ = i + ((k + 3 : ℕ) : Fin (k + 3)) := by
          change i + 1 + ((k + 2 : ℕ) : Fin (k + 3)) = i + (((k + 2) + 1 : ℕ) : Fin (k + 3))
          rw [Nat.cast_add (k + 2) 1, Nat.cast_one]
          ac_rfl
        _ = i := by rw [Fin.natCast_self, add_zero]
    have hwalk := clique_walk_avoiding (G := G) e e.injective K hK
      (i + 1) (k + 2) (by omega)
    rw [hwrap] at hwalk
    obtain ⟨w, hw⟩ := hwalk
    exact (equal_cliques_of_avoiding_walk hJ (hstart (i + 1)) (hend i) w hw).symm
  have hall (j : ℕ) : K (j : Fin (k + 3)) = K 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      exact (hstep _).symm.trans ih
  apply SimpleGraph.IsClique.subset ?_ (K 0).property.1
  rintro _ ⟨i, rfl⟩
  have he : K i = K 0 := by simpa using hall i.val
  exact he ▸ hstart i

/-- A finite graph is a block graph exactly when its incidence graph is a forest. -/
theorem everyCycleClique_iff_cliqueIncidence_isAcyclic [Finite V] :
    EveryCycleClique G ↔ (cliqueIncidence G).IsAcyclic :=
  ⟨EveryCycleClique.cliqueIncidence_isAcyclic, everyCycleClique_of_cliqueIncidence_isAcyclic⟩

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550

/-- Global multiplicative distortion of the vertex metric in a fixed hyperbolic dimension. -/
def HasDistortion {V : Type*} (G : SimpleGraph V) (m : ℕ) (D : ℝ) : Prop :=
  ∃ (s : ℝ), 0 < s ∧ ∃ f : V → Fin m → ℝ, ∀ u v,
    s * (G.dist u v : ℝ) ≤ hypDist (f u) (f v) ∧
      hypDist (f u) (f v) ≤ D*s*(G.dist u v : ℝ)

theorem hasDistortion_mono_dim {V : Type*} {G : SimpleGraph V} {m n : ℕ} (hmn : m ≤ n)
    {D : ℝ} (h : HasDistortion G m D) : HasDistortion G n D := by
  obtain ⟨pad, hi⟩ := hyperbolic_dimension_inclusion hmn
  obtain ⟨s,hs,f,hf⟩ := h
  refine ⟨s,hs,fun u => pad (f u), fun u v => ?_⟩
  simpa only [hi] using hf u v

/-- Restrict the embedding of the incidence tree to the original graph vertices. -/
theorem incidence_tree_hasDistortion {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (ht : (cliqueIncidence G).IsTree) {m : ℕ} (hm : 2 ≤ m)
    {D : ℝ} (hD : 1 < D) : HasDistortion G m D := by
  classical
  let _ := Fintype.ofFinite (CliqueIncidenceVertex G)
  obtain ⟨s,hs,f,hf⟩ := finite_tree_approx _ ht (sub_pos.mpr hD)
  apply hasDistortion_mono_dim hm
  refine ⟨s*2, by positivity, fun v => f (.inl v), fun u v => ?_⟩
  have pair := hf (.inl u) (.inl v)
  rw [cliqueIncidence_dist G hG, Nat.cast_mul, Nat.cast_ofNat] at pair
  convert pair using 1 <;> ring_nf

theorem block_hasDistortion {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (block : EveryCycleClique G) {m : ℕ} (hm : 2 ≤ m)
    {D : ℝ} (hD : 1 < D) : HasDistortion G m D :=
  incidence_tree_hasDistortion hG (block.cliqueIncidence_isTree hG) hm hD

end HyperbolicGraph

namespace HyperbolicGraph

open OMA.S_mo_215550

variable {V : Type*} {G : SimpleGraph V}

/-- Every second vertex of a shortest incidence cycle is an original vertex. In the
original graph its distances are precisely the lengths of the shorter cyclic arcs. -/
theorem IncidenceCycleIndex.cyclic_metric [Finite V] {k : ℕ} (d : IncidenceCycleIndex G k)
    (hG : G.Connected) (hg : (cliqueIncidence G).girth = d.walk.length) :
    ∃ c : ZMod (k+2) → V, ∀ i (j : ℕ), j ≤ k+2 →
      G.dist (c i) (c (i+j)) = min j (k+2-j) := by
  let idx (i : ZMod (k+2)) : Fin (k+2) := ⟨i.val, i.val_lt⟩
  refine ⟨fun i => d.vertices (idx i), fun i j hj => ?_⟩
  have hi := i.val_lt
  have himod : (i + (j : ZMod (k+2))).val = (i.val+j) % (k+2) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have himod2 : (2*i.val+2*j) % d.walk.length = 2*(idx (i+j)).val := by
    change (2*i.val+2*j) % d.walk.length = 2*(i+(j : ZMod (k+2))).val
    rw [d.length_eq, ← Nat.mul_add, Nat.mul_mod_mul_left, himod]
  have h := girth_dist_advance d.isCycle hg
    (show 2*i.val < d.walk.length by rw [d.length_eq]; omega)
    (show 2*j ≤ d.walk.length by rw [d.length_eq]; omega)
  change (cliqueIncidence G).dist (d.walk.getVert (2*(idx i).val))
    (d.walk.getVert ((2*i.val+2*j) % d.walk.length)) = _ at h
  rw [himod2, d.even_index, d.even_index, cliqueIncidence_dist G hG, d.length_eq] at h
  rw [← Nat.mul_sub, Nat.mul_min_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

/-- Failure of acyclicity in the maximal-clique incidence graph exhibits either
an isometric diamond or an isometric cycle of length at least four. -/
theorem incidence_metric_obstruction [Finite V] (hG : G.Connected)
    (hn : ¬ (cliqueIncidence G).IsAcyclic) :
    (∃ j : Fin 4 → V, ∀ u v, G.dist (j u) (j v) = diamond.dist u v) ∨
      ∃ n : ℕ, 4 ≤ n ∧ ∃ c : ZMod n → V,
        ∀ i (j : ℕ), j ≤ n → G.dist (c i) (c (i+j)) = min j (n-j) := by
  classical
  by_cases hd : ∃ j : Fin 4 → V, ∀ u v, G.dist (j u) (j v) = diamond.dist u v
  · exact Or.inl hd
  · obtain ⟨_, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hn
    obtain ⟨k, d, he⟩ := incidence_cycle_index w hw
    exact Or.inr ⟨k+2, d.four_le_of_no_diamond hd,
      d.cyclic_metric hG (hlen.trans he.symm)⟩

/-- In every finite connected graph with cyclic maximal-clique incidence, each actual
hyperbolic embedding has distortion strictly greater than sqrt(5)/2. -/
theorem nonacyclic_gap [Finite V] (hG : G.Connected)
    (hn : ¬ (cliqueIncidence G).IsAcyclic) {m : ℕ} {s D : ℝ} (hs : 0 < s)
    (f : V → Fin m → ℝ) (hf : ∀ u v,
      s * (G.dist u v : ℝ) ≤ hypDist (f u) (f v) ∧
      hypDist (f u) (f v) ≤ D*s*(G.dist u v : ℝ)) : Real.sqrt 5 / 2 < D := by
  rcases incidence_metric_obstruction hG hn with ⟨j,hj⟩ | ⟨n,hn',c,hc⟩
  · exact diamond_restriction hs j hj f hf
  · have fit : CycleFits (fun i => f (c i)) s (D*s) := by
      intro i j hj
      simpa only [hc i j hj] using hf (c i) (c (i+j))
    have hedge := fit 0 1 (by omega)
    have hscale : s ≤ D*s := by
      have h := hedge.1.trans hedge.2
      simpa only [min_eq_left (show 1 ≤ n-1 by omega), Nat.cast_one, mul_one] using h
    have hp : 0 ≤ D*s := hs.le.trans hscale
    have hD : 0 ≤ D := by
      by_contra! h
      exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos h hs)
    have h := cycle_distortion_bound hn' hs hp fit
    have hratio : (4 : ℝ) ≤ 3 * D^2 := by
      apply le_of_mul_le_mul_right (a := s^2) _ (sq_pos_of_pos hs)
      linarith only [h]
    by_contra! hbad
    have hsq := (sq_le_sq₀ hD (by positivity : 0 ≤ Real.sqrt 5 / 2)).2 hbad
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hsq, hratio]

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550

/-- Precisely the block graphs embed below or at the sharp gap, for every
fixed dimension at least two and every real threshold strictly above one. -/
theorem classify_low_distortion {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm : 2 ≤ m) {D : ℝ} (hD : 1 < D) (hgap : D ≤ Real.sqrt 5 / 2) :
    HasDistortion G m D ↔ EveryCycleClique G := by
  constructor
  · rintro ⟨s,hs,f,hf⟩
    apply everyCycleClique_of_cliqueIncidence_isAcyclic
    by_contra hn
    exact hgap.not_gt (nonacyclic_gap hG hn hs f hf)
  · exact fun h => block_hasDistortion hG h hm hD

/-- Arbitrarily small distortion above one is possible exactly for block graphs. -/
theorem near_isometry_iff_block {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {m : ℕ} (hm : 2 ≤ m) :
    (∀ D : ℝ, 1 < D → HasDistortion G m D) ↔ EveryCycleClique G := by
  have ht : 1 < Real.sqrt 5 / 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    nlinarith [Real.sqrt_nonneg (5:ℝ)]
  exact ⟨fun h => (classify_low_distortion hG hm ht le_rfl).mp (h _ ht),
    fun h _ hD => block_hasDistortion hG h hm hD⟩

end HyperbolicGraph

theorem OMA.solution : type_of% @OMA.S_mo_215550.main := by
  constructor
  · intro n m p q G _ _ _ h
    exact HyperbolicGraph.graph_criterion G h
  · intro n m G hG hm D hD hgap
    exact HyperbolicGraph.classify_low_distortion hG hm hD hgap
