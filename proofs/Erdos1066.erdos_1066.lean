import FormalConjectures.ErdosProblems.«1066»
import Mathlib

/-!
# A computable series for the penny graph independence constant

For w ≥ 1 enumerate directed edge masks on n vertices, 1 ≤ n ≤ 4w².
For an ordered pair i ≠ j write D for the squared Euclidean distance
minus 1. Use a polynomial with summand D² on edges, (Dzᵢⱼ²−1)² off
edges. Its real zeros realize precisely penny graphs with this mask.
Test this by the integer and rational formula below. For every passing
mask take its independence number divided by n. Write b(w) for the
least of these rational numbers (include 1 for convenience).

The answer is b(1) minus the sum of the nonnegative rational terms
b(2^j) − b(2^(j+1)), j ≥ 0. After j terms the error is at most 2/2^j.

The main estimate is b(w)−2/w ≤ ρ ≤ b(w). For the upper bound use
subadditivity. For the lower bound erase the first unit strip in every
row and column of a shifted w-grid, using the same integer shift for
both axes. Some shift erases at most 2/w of the points. The remaining
contact edges are internal to the boxes. Half-unit squares contain at
most one point apiece, so each box is covered by the finite table.
Combine independent sets across the boxes. This argument supplies the
error guarantee without any assumption about the extremal configurations.

The arithmetic formula has prohibitive complexity. It is not intended
to improve the published numerical bounds. The real polynomial subroutine
comes from the same author's submission on isosceles sets
(https://github.com/lefttosolve2/open-math-agents/pull/261032).
-/

/-
# An arithmetic test for real zeros

This proof uses and extends the compact critical-value and grid arguments
of the same author's submission on mutually unbiased bases
(https://github.com/lefttosolve2/open-math-agents/pull/260963).
We need an additional, explicit radius theorem because inverse variables
make the solution sets unbounded.

For a nonnegative integer polynomial P in m variables perturb it by a
positive multiple of the sum of the (D+1)st powers, where D is odd and
larger than all degrees in P and its partial derivatives. We use a
Macaulay matrix on monomials u of degree at most (m+1)D. If u is divisible
by Xᵢ^D, use the first such index and the row Tu + (u/Xᵢ^D) ∂ᵢP.
Otherwise use the row u(Y−Q) for an observable Q. Setting Y=T gives a
monic characteristic polynomial. In the nonzero determinant take the
lowest nonzero coefficient in T, denoted by F(Q).

Use Q=Xᵢ for each coordinate. Perturbed minimizers in a sufficiently
large box stay in its interior, and their cluster points provide a zero
with coordinates among the real roots of the respective F(Xᵢ).
Thus R = 1 + sum of the coefficient norms of the F(Xᵢ) suffices.
Rescale by R and add one unit-circle equation per variable to compactify.
Take P now to be the resulting sum of residuals, Q=P and H=2+‖F(P)‖₁.
On the rational grid in the unit cube with denominator H(1+L), where L
is the degree-weighted coefficient norm, test HP<1. Both directions of
this finite test are proved below. It uses only integers and rationals
but is far too large for most numerical instances.
-/
noncomputable section
namespace RealSieve
open Polynomial Finset Filter Topology

def height (P : ℤ[X]) : ℕ := ∑ i ∈ P.support, (P.coeff i).natAbs

def strip {R : Type} [CommRing R] (P : R[X]) (f : R →+* ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ P.support, f (P.coeff i) * x ^ (i - P.natTrailingDegree)

lemma strip_zero {R : Type} [CommRing R] {P : R[X]} (hP : P ≠ 0) (f : R →+* ℝ) :
    strip P f 0 = f P.trailingCoeff := by
  unfold strip
  rw [sum_eq_single_of_mem P.natTrailingDegree (natTrailingDegree_mem_support_of_nonzero hP)]
  · simp [trailingCoeff]
  · intro i hi hne
    have h := natTrailingDegree_le_of_mem_supp i hi
    rw [zero_pow (by omega : i - P.natTrailingDegree ≠ 0), mul_zero]

lemma strip_root {R : Type} [CommRing R] {P : R[X]} {f : R →+* ℝ} {x : ℝ}
    (hx : x ≠ 0) (he : P.eval₂ f x = 0) : strip P f x = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero P.natTrailingDegree hx)
  rw [mul_zero, ← he, eval₂_eq_sum, sum_def, strip, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (natTrailingDegree_le_of_mem_supp i hi)]

lemma natAbs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp

lemma height_bound {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ}
    (hx : 0 < x) (hu : x ≤ 1) (he : P.eval₂ (Int.castRingHom ℝ) x = 0) :
    1 ≤ (height P : ℝ) * x := by
  let t := P.natTrailingDegree
  let f (i : ℕ) := (P.coeff i : ℝ) * x ^ (i - t)
  have ht : t ∈ P.support := natTrailingDegree_mem_support_of_nonzero hP
  have hsum : ∑ i ∈ P.support, f i = 0 := strip_root hx.ne' he
  have hmain : 1 ≤ |f t| := by
    simp only [f, Nat.sub_self, pow_zero, mul_one]
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp ht)
  have htail : ∑ i ∈ P.support.erase t, f i = -f t :=
    eq_neg_of_add_eq_zero_left (by rw [sum_erase_add _ _ ht, hsum])
  calc
    1 ≤ |f t| := hmain
    _ = |∑ i ∈ P.support.erase t, f i| := by rw [htail, abs_neg]
    _ ≤ ∑ i ∈ P.support.erase t, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P.support.erase t, ((P.coeff i).natAbs : ℝ) * x := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      have h : t ≤ i := natTrailingDegree_le_of_mem_supp _ hi
      rw [natAbs_real, show |f i| = _ from abs_mul _ _, abs_of_nonneg (by positivity : 0 ≤ x^(i-t))]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using pow_le_pow_of_le_one hx.le hu (show 1 ≤ i-t by omega)
    _ ≤ ∑ i ∈ P.support, ((P.coeff i).natAbs : ℝ) * x :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
    _ = _ := by rw [← sum_mul, height, Nat.cast_sum]

def specialize (x : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x

def evaluate (t x : ℝ) : ℤ[X][X] →+* ℝ := eval₂RingHom (specialize x) t

lemma continuous_specialize (P : ℤ[X]) : Continuous fun x => specialize x P := by
  change Continuous fun x => P.eval₂ (Int.castRingHom ℝ) x
  simp only [eval₂_eq_sum, sum_def]
  fun_prop

lemma limiting_root {α : Type} {l : Filter α} [l.NeBot] {P : ℤ[X][X]} (hP : P ≠ 0)
    {y t : α → ℝ} {x : ℝ} (hy : Tendsto y l (𝓝 x)) (ht : Tendsto t l (𝓝 0))
    (h : ∀ᶠ a in l, t a ≠ 0 ∧ evaluate (t a) (y a) P = 0) :
    specialize x P.trailingCoeff = 0 := by
  have hc : Tendsto (fun a => strip P (specialize (y a)) (t a)) l
      (𝓝 (strip P (specialize x) 0)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_specialize (P.coeff i)).continuousAt.tendsto.comp hy).mul (ht.pow _)
  rw [strip_zero hP] at hc
  apply tendsto_nhds_unique hc
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with a ha
  exact (strip_root ha.1 (f := specialize (y a)) (P := P) ha.2).symm

end RealSieve
end

/- A square Macaulay matrix for the perturbed gradient equations. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset Matrix

variable {σ : Type} [Fintype σ] [LinearOrder σ]
abbrev Poly (σ : Type) := MvPolynomial σ ℤ

def power (P : Poly σ) : ℕ :=
  2 * (P.totalDegree + univ.sup (fun i => (pderiv i P).totalDegree)) + 1

def bound (P : Poly σ) : ℕ := (Fintype.card σ + 1) * power P

def basis (P : Poly σ) : Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset (fun _ : σ => range (bound P + 1))).image
    Finsupp.equivFunOnFinite.symm).filter fun u => (u.sum fun _ a => a) ≤ bound P

lemma in_basis (P : Poly σ) (u : σ →₀ ℕ) :
    u ∈ basis P ↔ (u.sum fun _ a => a) ≤ bound P := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine mem_image.mpr ⟨Finsupp.equivFunOnFinite u, Fintype.mem_piFinset.mpr ?_,
    Finsupp.equivFunOnFinite.symm_apply_apply _⟩
  intro i
  apply mem_range.mpr
  change u i < bound P + 1
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)] at h
  exact Nat.lt_succ_of_le ((single_le_sum (f := u) (by intros; omega) (mem_univ i)).trans h)

def high (P : Poly σ) (u : σ →₀ ℕ) : Finset σ :=
  univ.filter fun i => power P ≤ u i

def pivot (P : Poly σ) (u : σ →₀ ℕ) : Option σ :=
  if h : (high P u).Nonempty then some ((high P u).min' h) else none

lemma pivot_some {P : Poly σ} {u : σ →₀ ℕ} {i : σ} (hi : pivot P u = some i) :
    Finsupp.single i (power P) ≤ u := by
  unfold pivot at hi
  split at hi
  · rename_i h
    cases hi
    exact Finsupp.single_le_iff.mpr (mem_filter.mp ((high P u).min'_mem h)).2
  · contradiction

lemma pivot_none {P : Poly σ} {u : σ →₀ ℕ} (hi : pivot P u = none) :
    (u.sum fun _ a => a) ≤ Fintype.card σ * power P := by
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)]
  calc
    _ ≤ ∑ _i : σ, power P := by
      apply sum_le_sum
      intro i _
      by_contra! h
      have hn : (high P u).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, h.le⟩⟩
      simp [pivot, hn] at hi
    _ = _ := by simp

def observable (P : Poly σ) (b : Option σ) : Poly σ :=
  match b with
  | none => P
  | some i => X i

def row (P : Poly σ) (b : Option σ) (u : σ →₀ ℕ) : Poly σ :=
  match pivot P u with
  | none => monomial u 1 * observable P b
  | some i => -(monomial (u - Finsupp.single i (power P)) 1 * pderiv i P)

lemma row_bound (P : Poly σ) (b : Option σ) (u : σ →₀ ℕ) (hu : u ∈ basis P) :
    (row P b u).totalDegree ≤ bound P := by
  unfold row
  split
  · rename_i hi
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero, bound, add_mul, one_mul]
    apply Nat.add_le_add (pivot_none hi)
    cases b <;> simp only [observable, totalDegree_X, power] <;> omega
  · rename_i i hi
    rw [totalDegree_neg]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero]
    have hv : (pderiv i P).totalDegree ≤ power P := by
      have := le_sup (s := univ) (f := fun j => (pderiv j P).totalDegree) (mem_univ i)
      unfold power
      omega
    have h := (in_basis P u).mp hu
    rw [← tsub_add_cancel_of_le (pivot_some hi),
      Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl),
      Finsupp.sum_single_index (by rfl)] at h
    exact (Nat.add_le_add_left hv _).trans h

abbrev Index (P : Poly σ) := ↥(basis P)

def array (P : Poly σ) (b : Option σ) : Matrix (Index P) (Index P) ℤ :=
  Matrix.of fun u v => (row P b u).coeff v.val

def diagVar (P : Poly σ) (u : σ →₀ ℕ) : Polynomial (Polynomial ℤ) :=
  match pivot P u with
  | none => Polynomial.C Polynomial.X
  | some _ => Polynomial.X

def pencil (P : Poly σ) (b : Option σ) : Matrix (Index P) (Index P) (Polynomial (Polynomial ℤ)) :=
  Matrix.of fun u v =>
    (if u = v then diagVar P u else 0) - Polynomial.C (Polynomial.C (array P b u v))

def eliminant (P : Poly σ) (b : Option σ) := (pencil P b).det

lemma eliminant_ne (P : Poly σ) (b : Option σ) : eliminant P b ≠ 0 := by
  intro h
  let sub := Polynomial.evalRingHom (Polynomial.X : Polynomial ℤ)
  have he : sub.mapMatrix (pencil P b) = (array P b).charmatrix := by
    ext u v : 2
    by_cases huv : u = v
    · subst v
      simp [sub, pencil, diagVar, Matrix.charmatrix, Matrix.scalar_apply]
      split <;> simp
    · simp [sub, pencil, huv, Matrix.charmatrix, Matrix.scalar_apply]
  apply (array P b).charpoly_monic.ne_zero
  change (array P b).charmatrix.det = 0
  rw [← he, ← sub.map_det, show (pencil P b).det = 0 from h, map_zero]

def mon (x : σ → ℝ) (u : σ →₀ ℕ) : ℝ := aeval x (monomial u (1 : ℤ))

lemma array_eval (P : Poly σ) (b : Option σ) (x : σ → ℝ) (u : Index P) :
    ∑ v : Index P, (array P b u v : ℝ) * mon x v = aeval x (row P b u) := by
  unfold array
  simp only [Matrix.of_apply]
  refine (sum_finset_coe (fun v => (((row P b u).coeff v : ℤ) : ℝ) * mon x v) (basis P)).trans ?_
  have hs : (row P b u).support ⊆ basis P := fun v hv =>
    (in_basis P v).mpr ((le_totalDegree hv).trans (row_bound P b u u.property))
  rw [← sum_subset hs, aeval_def, eval₂_eq']
  · simp [mon, aeval_monomial, Finsupp.prod_pow]
  · intro v _ hv
    rw [notMem_support_iff.mp hv]
    simp

lemma critical_row (P : Poly σ) (b : Option σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) (u : σ →₀ ℕ) :
    evaluate t (aeval x (observable P b)) (diagVar P u) * mon x u = aeval x (row P b u) := by
  unfold row diagVar
  cases he : pivot P u with
  | none => simp [evaluate, specialize, mon, mul_comm]
  | some i =>
    have hm : mon x u = mon x (u - Finsupp.single i (power P)) * (x i ^ power P) := by
      unfold mon
      conv_lhs => rw [← tsub_add_cancel_of_le (pivot_some he), monomial_add_single]
      rw [map_mul, map_pow, aeval_X]
    have ht : evaluate t (aeval x (observable P b)) Polynomial.X = t := Polynomial.eval₂_X _ _
    rw [ht, hm, map_neg, map_mul, eq_neg_of_add_eq_zero_left (h i)]
    unfold mon
    ring

lemma critical_root (P : Poly σ) (b : Option σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) :
    evaluate t (aeval x (observable P b)) (eliminant P b) = 0 := by
  let f := evaluate t (aeval x (observable P b))
  change f (pencil P b).det = 0
  rw [f.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun u => mon x u, ?_, ?_⟩
  · have h0 : (0 : σ →₀ ℕ) ∈ basis P := (in_basis P 0).mpr (by simp)
    intro hz
    have := congrFun hz (⟨0, h0⟩ : Index P)
    simp [mon] at this
  · funext u
    have hc (a : ℤ) : f (Polynomial.C (Polynomial.C a)) = (a : ℝ) := by
      simp [f, evaluate, specialize]
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      pencil, Matrix.of_apply, map_sub, hc, apply_ite f, map_zero, sub_mul, ite_mul,
      zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, Pi.zero_apply]
    rw [array_eval]
    exact sub_eq_zero.mpr (critical_row P b x t h u)

end RealSieve
end

/- Perturb the objective on a compact cube, then pass to the lowest coefficient. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset Filter Topology

variable {σ : Type} [Fintype σ] [LinearOrder σ]

omit [Fintype σ] [LinearOrder σ] in
lemma poly_cont (P : Poly σ) : Continuous fun x : σ → ℝ => aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (continuous_apply i)

omit [Fintype σ] in
lemma poly_diff (P : Poly σ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun u => aeval (Function.update x i u) P)
      (aeval x (pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, map_zero, aeval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun u => aeval (Function.update x i u) (X j : Poly σ))
        (aeval x (pderiv i (X j : Poly σ))) (x i) := by
      by_cases he : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simp only [aeval_X, Function.update_of_ne he, pderiv_X_of_ne he, map_zero]
        exact hasDerivAt_const _ _
    simpa only [map_mul, map_add, pderiv_mul, Function.update_eq_self] using hp.fun_mul hj

def penalty (P : Poly σ) : Poly σ := ∑ i : σ, X i ^ (power P + 1)

omit [LinearOrder σ] in
lemma penalty_nonneg (P : Poly σ) (x : σ → ℝ) : 0 ≤ aeval x (penalty P) := by
  simp only [penalty, map_sum, map_pow, aeval_X]
  exact sum_nonneg fun i _ => Even.pow_nonneg (by exact ⟨power P / 2 + 1, by unfold power; omega⟩) _

lemma penalty_partial (P : Poly σ) (x : σ → ℝ) (i : σ) :
    aeval x (pderiv i (penalty P)) = ((power P + 1 : ℕ) : ℝ) * x i ^ power P := by
  rw [penalty, map_sum, sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]

def objective (P : Poly σ) (s : ℝ) (x : σ → ℝ) : ℝ :=
  aeval x P + s * aeval x (penalty P)

def cube (σ : Type) : Set (σ → ℝ) := Set.Icc (fun _ => -2) (fun _ => 2)

omit [LinearOrder σ] in
lemma minimizer (P : Poly σ) (s : ℝ) :
    ∃ x ∈ cube σ, IsMinOn (objective P s) (cube σ) x := by
  have hn : (cube σ).Nonempty := ⟨0, (fun _ => by norm_num), (fun _ => by norm_num)⟩
  apply isCompact_Icc.exists_isMinOn hn
  exact ((poly_cont P).add (continuous_const.mul (poly_cont (penalty P)))).continuousOn

lemma stationary (P : Poly σ) {s : ℝ} {x : σ → ℝ}
    (hx : ∀ i, |x i| < 2) (hm : IsMinOn (objective P s) (cube σ) x) (i : σ) :
    aeval x (pderiv i P) + s * (power P + 1 : ℕ) * x i ^ power P = 0 := by
  have hd := (poly_diff P x i).fun_add ((poly_diff (penalty P) x i).const_mul s)
  rw [penalty_partial, ← mul_assoc] at hd
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  change ∀ᶠ u in 𝓝 (x i), objective P s (Function.update x i (x i)) ≤
    objective P s (Function.update x i u)
  rw [Function.update_eq_self]
  obtain ⟨hl, hu⟩ := abs_lt.mp (hx i)
  filter_upwards [Icc_mem_nhds hl hu] with u h
  apply isMinOn_iff.mp hm
  have hb (j : σ) : Function.update x i u j ∈ Set.Icc (-2) 2 := by
    by_cases he : j = i
    · subst j; simpa using h
    rw [Function.update_of_ne he]
    exact ⟨(abs_lt.mp (hx j)).1.le, (abs_lt.mp (hx j)).2.le⟩
  exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩

def factor (P : Poly σ) : ℕ := height (eliminant P none).trailingCoeff + 2

lemma factor_ge (P : Poly σ) : 2 ≤ (factor P : ℝ) := by unfold factor; norm_cast; omega

lemma small_value (P : Poly σ)
    (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (hi : ∀ x : σ → ℝ, aeval x P < 1 → ∀ i, |x i| < 2)
    {z : σ → ℝ} (hz : z ∈ cube σ) (hs : (factor P : ℝ) * aeval z P < 1) :
    ∃ x : σ → ℝ, aeval x P = 0 := by
  choose b hb hmin using minimizer P
  let m := aeval (b 0) P
  have hle (x) (hx : x ∈ cube σ) : m ≤ aeval x P := by
    simpa [objective, m] using isMinOn_iff.mp (hmin 0) x hx
  have h0 : 0 ≤ m := hn _
  have hl : m < 1 := by
    nlinarith [hle z hz, factor_ge P, hn z]
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun s : ℝ => m + s * aeval (b 0) (penalty P)) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).add (hid.mul_const (aeval (b 0) (penalty P)))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hy : Tendsto (fun s : ℝ => aeval (b s) P) (𝓝[>] 0) (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun s => hle _ (hb s)
    filter_upwards [hp] with s hs'
    exact (le_add_of_nonneg_right (mul_nonneg hs'.le (penalty_nonneg P (b s)))).trans
      (isMinOn_iff.mp (hmin s) _ (hb 0))
  have ht : Tendsto (fun s : ℝ => s * (power P + 1 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul_const ((power P + 1 : ℕ) : ℝ)
  have hr : specialize m (eliminant P none).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P none) hy ht
    filter_upwards [hp, hy.eventually_lt_const hl] with s hs' hsmall
    exact ⟨by positivity, critical_root P none (b s) _ (stationary P (hi _ hsmall) (hmin s))⟩
  refine ⟨b 0, ?_⟩
  change m = 0
  by_contra hne
  have hh := height_bound (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (eliminant_ne P none))
    (lt_of_le_of_ne h0 (Ne.symm hne)) hl.le hr
  have hmg := mul_le_mul_of_nonneg_left (hle z hz) (by positivity : 0 ≤ (factor P : ℝ))
  unfold factor at hs hmg
  push_cast at hs hmg
  nlinarith

end RealSieve
end

/- The integer coefficient norm supplies an explicit mesh for the unit cube. -/

noncomputable section
namespace RealSieve
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ]

lemma product_err {a b x y ε δ : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1)
    (hab : |a-b| ≤ ε) (hxy : |x-y| ≤ δ) : |a*x-b*y| ≤ ε + δ := by
  calc
    _ = |(a-b)*y + a*(x-y)| := by ring_nf
    _ ≤ |(a-b)*y| + |a*(x-y)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hab
      · exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hxy

lemma power_err {x y ε : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hd : |x-y| ≤ ε) (n : ℕ) : |x^n-y^n| ≤ (n : ℝ)*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
    exact product_err hx (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy) hd ih

omit [Fintype σ] in
lemma mon_err {x y : σ → ℝ} {ε : ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hd : ∀ i, |x i-y i| ≤ ε) (u : σ →₀ ℕ) (s : Finset σ) :
    |(∏ i ∈ s, x i ^ u i) - ∏ i ∈ s, y i ^ u i| ≤ (∑ i ∈ s, (u i : ℝ)) * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, add_mul]
    apply product_err _ _ (power_err (hx i) (hy i) (hd i) _) ih
    · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)
    · rw [Finset.abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) fun j _ => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy j)

def variation (P : Poly σ) : ℕ :=
  ∑ u ∈ P.support, (P.coeff u).natAbs * ∑ i, u i

lemma poly_err (P : Poly σ) {x y : σ → ℝ} {ε : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (hd : ∀ i, |x i-y i| ≤ ε) :
    |aeval x P - aeval y P| ≤ (variation P : ℝ) * ε := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', ← sum_sub_distrib, variation,
    Nat.cast_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro u _
  rw [← mul_sub, abs_mul, Nat.cast_mul, natAbs_real, Nat.cast_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mon_err hx hy hd _ _) (abs_nonneg _)

def mesh (P : Poly σ) : ℕ := (variation P + 1) * factor P

def grid (σ : Type) [Fintype σ] [LinearOrder σ] (N : ℕ) : Finset (σ → ℚ) :=
  Fintype.piFinset (fun _ =>
    (Icc (-(N : ℤ)) (N : ℤ)).image (fun z : ℤ => (z : ℚ) / N))

def witnesses (P : Poly σ) : ℕ :=
  ((grid σ (mesh P)).filter fun x => (factor P : ℚ) * aeval x P < 1).card

lemma mesh_pos (P : Poly σ) : 0 < mesh P := by unfold mesh factor; positivity

lemma grid_bound {N : ℕ} (hN : 0 < N) {q : σ → ℚ} (hq : q ∈ grid σ N) (i : σ) :
    |(q i : ℝ)| ≤ 1 := by
  obtain ⟨z, hz, he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hq i)
  obtain ⟨hl, hu⟩ := mem_Icc.mp hz
  rw [← he]
  push_cast
  rw [abs_div, (show |(N : ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N)), div_le_iff₀ (by positivity : 0 < (N : ℝ)), one_mul]
  exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

lemma round {N : ℕ} (hN : 0 < N) {x : σ → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∃ q ∈ grid σ N, ∀ i, |(q i : ℝ) - x i| ≤ 1 / (N : ℝ) := by
  let a (i : σ) := ⌊x i * N⌋
  have hp : 0 < (N : ℝ) := by positivity
  refine ⟨fun i => (a i : ℚ) / N, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro i
    obtain ⟨hl, hu⟩ := abs_le.mp (hx i)
    refine mem_image.mpr ⟨a i, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · apply Int.le_floor.mpr
      push_cast
      nlinarith
    · have h : (a i : ℝ) ≤ (N : ℝ) := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast h
  · intro i
    push_cast
    rw [show (a i : ℝ) / N - x i = ((a i : ℝ) - x i * N) / N by field_simp, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
    have hl : (a i : ℝ) ≤ x i * N := Int.floor_le _
    have hu : x i * N < (a i : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [LinearOrder σ] in
lemma rational_eval (P : Poly σ) (q : σ → ℚ) :
    ((aeval q P : ℚ) : ℝ) = aeval (fun i => (q i : ℝ)) P := by
  simp [aeval_def, eval₂_eq']

theorem grid_test (P : Poly σ)
    (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (hi : ∀ x : σ → ℝ, aeval x P < 1 → ∀ i, |x i| < 2)
    (hb : ∀ x : σ → ℝ, aeval x P = 0 → ∀ i, |x i| ≤ 1) :
    0 < witnesses P ↔ ∃ x : σ → ℝ, aeval x P = 0 := by
  rw [witnesses, card_pos]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hg, hs⟩ := mem_filter.mp hq
    have hz (i) : |(q i : ℝ)| ≤ 1 := grid_bound (mesh_pos P) hg i
    apply small_value P hn hi (z := fun i => (q i : ℝ))
    · exact ⟨fun i => by linarith [(abs_le.mp (hz i)).1],
        fun i => by linarith [(abs_le.mp (hz i)).2]⟩
    rw [← rational_eval]
    exact_mod_cast hs
  · rintro ⟨x, hx⟩
    obtain ⟨q, hg, hq⟩ := round (mesh_pos P) (hb x hx)
    refine ⟨q, mem_filter.mpr ⟨hg, ?_⟩⟩
    let z := fun i => (q i : ℝ)
    have h := poly_err P (grid_bound (mesh_pos P) hg) (hb x hx) hq
    rw [hx, sub_zero, abs_of_nonneg (hn z), ← mul_div_assoc, mul_one,
      le_div_iff₀ (by exact_mod_cast mesh_pos P)] at h
    have hc : (factor P : ℝ) * aeval z P < 1 := by
      unfold mesh at h
      push_cast at h
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (variation P : ℝ) + 1 by positivity)
      change aeval z P * _ ≤ _ at h
      linarith
    change (factor P : ℝ) * aeval (fun i => (q i : ℝ)) P < 1 at hc
    rw [← rational_eval] at hc
    exact_mod_cast hc

end RealSieve
end

noncomputable section
namespace RealSieve
open Polynomial Finset Filter Topology

lemma large_root {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ} (he : specialize x P = 0) :
    |x| ≤ (height P : ℝ) + 1 := by
  by_cases hx : |x| ≤ 1
  · exact hx.trans (le_add_of_nonneg_left (by positivity))
  have h1 := le_of_not_ge hx
  have hx' : 0 < |x| := by linarith
  let t := P.natDegree
  let f (i : ℕ) := (P.coeff i : ℝ) * x ^ i
  have ht : t ∈ P.support := natDegree_mem_support_of_nonzero hP
  have hsum : ∑ i ∈ P.support, f i = 0 := by
    change P.eval₂ (Int.castRingHom ℝ) x = 0 at he
    rw [eval₂_eq_sum] at he
    simpa [Polynomial.sum,f] using he
  have hmain : |x| ^ t ≤ |f t| := by
    rw [show |f t| = _ from abs_mul _ _, abs_pow]
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp ht)
  have htail : ∑ i ∈ P.support.erase t, f i = -f t :=
    eq_neg_of_add_eq_zero_left (by rw [sum_erase_add _ _ ht, hsum])
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  apply le_of_mul_le_mul_right _ (pow_pos hx' t)
  calc
    |x| * |x|^t ≤ |x| * |f t| := by gcongr
    _ = |x| * |∑ i ∈ P.support.erase t, f i| := by rw [htail,abs_neg]
    _ ≤ |x| * ∑ i ∈ P.support.erase t, |f i| := by
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hx'.le
    _ ≤ ∑ i ∈ P.support.erase t, ((P.coeff i).natAbs : ℝ) * |x|^t := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have h : i ≤ t := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
      rw [natAbs_real,show |f i| = _ from abs_mul _ _,abs_pow,mul_left_comm,←pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (abs_nonneg _)
    _ ≤ ∑ i ∈ P.support, ((P.coeff i).natAbs : ℝ) * |x|^t :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
    _ = _ := by rw [← sum_mul,height,Nat.cast_sum]

variable {σ : Type} [Fintype σ] [LinearOrder σ]
open MvPolynomial

def boxR (σ : Type) (R : ℝ) : Set (σ → ℝ) :=
  Set.Icc (fun _ => -R) (fun _ => R)

omit [LinearOrder σ] in
lemma norm_penalty (P : Poly σ) (x : σ → ℝ) (i : σ) :
    |x i| ≤ aeval x (penalty P) + 1 := by
  by_cases h : |x i| ≤ 1
  · exact h.trans (le_add_of_nonneg_left (penalty_nonneg _ _))
  have he : Even (power P + 1) := ⟨power P / 2 + 1, by unfold power; omega⟩
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  simp only [penalty,map_sum,map_pow,MvPolynomial.aeval_X]
  apply le_trans _ (single_le_sum (f:=fun j => x j ^ (power P + 1))
    (fun j _ => he.pow_nonneg _) (mem_univ i))
  rw [← he.pow_abs]
  simpa using pow_le_pow_right₀ (le_of_not_ge h) (Nat.le_add_left 1 (power P))

lemma stationaryR {R : ℝ} (P : Poly σ) {s : ℝ} {x : σ → ℝ}
    (hx : ∀ i, |x i| < R) (hm : IsMinOn (objective P s) (boxR σ R) x) (i : σ) :
    aeval x (pderiv i P) + s * (power P + 1 : ℕ) * x i ^ power P = 0 := by
  have hd := (poly_diff P x i).fun_add ((poly_diff (penalty P) x i).const_mul s)
  rw [penalty_partial, ← mul_assoc] at hd
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  change ∀ᶠ u in 𝓝 (x i), objective P s (Function.update x i (x i)) ≤
    objective P s (Function.update x i u)
  rw [Function.update_eq_self]
  obtain ⟨hl, hu⟩ := abs_lt.mp (hx i)
  filter_upwards [Icc_mem_nhds hl hu] with u h
  apply isMinOn_iff.mp hm
  have hb (j : σ) : Function.update x i u j ∈ Set.Icc (-R) R := by
    by_cases he : j = i
    · subst j; simpa using h
    rw [Function.update_of_ne he]
    exact ⟨(abs_lt.mp (hx j)).1.le, (abs_lt.mp (hx j)).2.le⟩
  exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩


def radius (P : Poly σ) : ℕ :=
  1 + ∑ i : σ, height (eliminant P (some i)).trailingCoeff

lemma bounded_zero (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    {w : σ → ℝ} (hw : aeval w P = 0) :
    ∃ x : σ → ℝ, aeval x P = 0 ∧ ∀ i, |x i| ≤ radius P := by
  let R := aeval w (penalty P) + 2
  have hbox (x : σ → ℝ) (h : aeval x (penalty P) ≤ aeval w (penalty P)) :
      ∀ i, |x i| < R := fun i => by unfold R; linarith [norm_penalty P x i]
  have hw' : w ∈ boxR σ R := ⟨fun i => (abs_lt.mp (hbox w le_rfl i)).1.le,
    fun i => (abs_lt.mp (hbox w le_rfl i)).2.le⟩
  let s := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hb (n : ℕ) : ∃ x ∈ boxR σ R, IsMinOn (objective P (s n)) (boxR σ R) x := by
    refine isCompact_Icc.exists_isMinOn ⟨w,hw'⟩ ?_
    exact ((poly_cont P).add (continuous_const.mul (poly_cont (penalty P)))).continuousOn
  choose b hmem hm using hb
  have hc (n : ℕ) : aeval (b n) P + s n * aeval (b n) (penalty P) ≤
      s n * aeval w (penalty P) := by
    simpa only [objective,hw,zero_add] using isMinOn_iff.mp (hm n) _ hw'
  have hi (n : ℕ) : ∀ i, |b n i| < R :=
    hbox _ (le_of_mul_le_mul_left ((le_add_of_nonneg_left (hn _)).trans (hc n)) (hs n))
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hmem
  have ht : Tendsto (s ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨x,le_antisymm ?_ (hn x),?_⟩
  · have hb' := ((poly_cont P).tendsto x).comp hx
    have hu : Tendsto (fun n => s (φ n) * aeval w (penalty P)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ht.mul_const (aeval w (penalty P))
    exact le_of_tendsto_of_tendsto hb' hu (Eventually.of_forall fun n =>
      (le_add_of_nonneg_right (mul_nonneg (hs _).le (penalty_nonneg P _))).trans (hc (φ n)))
  intro i
  have ht' : Tendsto (fun n => s (φ n) * (power P + 1 : ℕ)) atTop (𝓝 (0:ℝ)) := by
    simpa [Function.comp_def] using ht.mul_const ((power P + 1 : ℕ) : ℝ)
  have hr : specialize (x i) (eliminant P (some i)).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P (some i)) (tendsto_pi_nhds.mp hx i) ht'
    refine Eventually.of_forall fun n => ⟨mul_ne_zero (hs _).ne' (by positivity),?_⟩
    simpa only [observable,MvPolynomial.aeval_X,Function.comp_apply] using
      critical_root P (some i) (b (φ n)) _ (stationaryR P (hi _) (hm _))
  apply (large_root (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr
    (eliminant_ne P (some i))) hr).trans
  rw [radius,add_comm]
  exact_mod_cast Nat.add_le_add_left (single_le_sum
    (f := fun j => height (eliminant P (some j)).trailingCoeff)
    (fun _ _ => Nat.zero_le _) (mem_univ i)) 1

end RealSieve
end

noncomputable section
namespace RealSieve
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ]
abbrev PairVar (σ : Type) := σ ×ₗ Bool

def compactify (P : Poly σ) : Poly (PairVar σ) :=
  bind₁ (fun i => C (radius P : ℤ) * X (toLex (i,false))) P +
    ∑ i : σ, (X (toLex (i,false)) ^ 2 + X (toLex (i,true)) ^ 2 - 1) ^ 2

def pick (P : Poly σ) (x : PairVar σ → ℝ) (i : σ) :=
  (radius P : ℝ) * x (toLex (i,false))

def residual (x : PairVar σ → ℝ) (i : σ) :=
  (x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 - 1) ^ 2

lemma evaluate_compact (P : Poly σ) (x : PairVar σ → ℝ) :
    aeval x (compactify P) = aeval (pick P x) P + ∑ i, residual x i := by
  simp [compactify,aeval_bind₁,residual]
  rfl

lemma compact_bounded (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (x : PairVar σ → ℝ) (i : σ) : residual x i ≤ aeval x (compactify P) := by
  rw [evaluate_compact]
  exact le_add_of_nonneg_of_le (hn _) (single_le_sum (f:=residual x)
    (fun j _ => sq_nonneg _) (mem_univ i))

def test (P : Poly σ) := witnesses (compactify P)

theorem feasible (P : Poly σ) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P) :
    0 < test P ↔ ∃ x : σ → ℝ, aeval x P = 0 := by
  have hi (x : PairVar σ → ℝ) (h : aeval x (compactify P) < 1) (u : PairVar σ) :
      |x u| < 2 := by
    obtain ⟨i,b⟩ := u
    have hl := lt_of_le_of_lt (compact_bounded P hn x i) h
    unfold residual at hl
    have h2 : x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 < 2 := by
      nlinarith
    change |x (toLex (i,b))| < 2
    rw [abs_lt]
    cases b <;> constructor <;> nlinarith [sq_nonneg (x (toLex (i,false))),
      sq_nonneg (x (toLex (i,true)))]
  have hb (x : PairVar σ → ℝ) (h : aeval x (compactify P) = 0) (u : PairVar σ) :
      |x u| ≤ 1 := by
    obtain ⟨i,b⟩ := u
    have hl := le_trans (compact_bounded P hn x i) (le_of_eq h)
    unfold residual at hl
    have h2 : x (toLex (i,false)) ^ 2 + x (toLex (i,true)) ^ 2 = 1 := by nlinarith
    change |x (toLex (i,b))| ≤ 1
    rw [abs_le]
    cases b <;> constructor <;> nlinarith [sq_nonneg (x (toLex (i,false))),
      sq_nonneg (x (toLex (i,true)))]
  have hc (x : PairVar σ → ℝ) : 0 ≤ aeval x (compactify P) := by
    rw [evaluate_compact]
    exact add_nonneg (hn _) (sum_nonneg fun i _ => sq_nonneg _)
  rw [test,grid_test _ hc hi hb]
  constructor
  · rintro ⟨x,hx⟩
    rw [evaluate_compact] at hx
    refine ⟨pick P x,le_antisymm ?_ (hn _)⟩
    exact (le_add_of_nonneg_right (sum_nonneg (s:=univ) (f:=residual x)
      (fun i _ => sq_nonneg _))).trans_eq hx
  · rintro ⟨w,hw⟩
    obtain ⟨x,hx,hb'⟩ := bounded_zero P hn hw
    have hr : 0 < (radius P : ℝ) := by unfold radius; positivity
    let y := fun i => x i / (radius P : ℝ)
    let z : PairVar σ → ℝ := fun u =>
      if (ofLex u).2 then Real.sqrt (1-y (ofLex u).1 ^ 2) else y (ofLex u).1
    have he : pick P z = x := by
      ext i
      change (radius P:ℝ) * (x i / (radius P:ℝ)) = _
      field_simp
    refine ⟨z,?_⟩
    rw [evaluate_compact,he,hx,zero_add]
    refine sum_eq_zero fun i _ => ?_
    have hy : |y i| ≤ 1 := by
      unfold y
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
      exact hb' i
    have hs : 0 ≤ 1 - y i ^ 2 := by nlinarith [abs_le.mp hy]
    change (y i ^ 2 + (Real.sqrt (1-y i ^ 2))^2 - 1)^2 = 0
    rw [Real.sq_sqrt hs]
    ring
end RealSieve
end

noncomputable section
namespace Penny
open EuclideanGeometry SimpleGraph Finset

def Pack (s : Finset ℝ²) := (s : Set ℝ²).Pairwise (fun x y => 1 ≤ dist x y)
def Free (s : Finset ℝ²) := (s : Set ℝ²).Pairwise (fun x y => dist x y ≠ 1)
def alpha (s : Finset ℝ²) := (UnitDistancePlaneGraph (s : Set ℝ²)).indepNum

lemma attain (s : Finset ℝ²) : ∃ t ⊆ s, Free t ∧ t.card = alpha s := by
  obtain ⟨t,ht⟩ := exists_isNIndepSet_indepNum (G:=UnitDistancePlaneGraph (s : Set ℝ²))
  refine ⟨t.image Subtype.val,?_,?_,(card_image_of_injective _ Subtype.val_injective).trans ht.card_eq⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact b.property
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ht.isIndepSet ha hb (ne_of_apply_ne Subtype.val hne)

lemma free_le {s t : Finset ℝ²} (ht : t ⊆ s) (hf : Free t) : t.card ≤ alpha s := by
  let f : ↥t → ↥s := fun x => ⟨x.val,ht x.property⟩
  have hi : Function.Injective f := fun a b he => Subtype.ext (congrArg (fun x : ↥s => x.val) he)
  have hind : (UnitDistancePlaneGraph (s : Set ℝ²)).IsIndepSet ↑(t.attach.image f) := by
    intro x hx y hy hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact hf a.property b.property (fun h => hne (congrArg f (Subtype.ext h)))
  have hc := hind.card_le_indepNum
  rw [card_image_of_injective _ hi,card_attach] at hc
  exact hc

lemma alpha_le (s : Finset ℝ²) : alpha s ≤ s.card := by
  obtain ⟨t,ht,_,he⟩ := attain s
  exact he ▸ card_le_card ht

lemma dists (x y : ℝ²) : dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]

lemma coord (x y : ℝ²) (i : Fin 2) : x i-y i ≤ dist x y := by
  have h := dists x y
  fin_cases i <;> simp <;> nlinarith [dist_nonneg (x:=x) (y:=y),
    sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]

lemma example_pack (n : ℕ) : ∃ s : Finset ℝ², s.card = n ∧ Pack s := by
  let p : ℕ → ℝ² := fun i => WithLp.toLp 2 fun _ => (i : ℝ)
  have hx (i : ℕ) : p i 0 = (i : ℝ) := rfl
  have hi : Function.Injective p := by
    intro a b h
    have he := congrArg (fun z : ℝ² => z 0) h
    change p a 0 = p b 0 at he
    rw [hx,hx] at he
    exact Nat.cast_injective (R:=ℝ) he
  refine ⟨(range n).image p,by rw [card_image_of_injective _ hi,card_range],?_⟩
  intro x hx' y hy hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have aux (a b : ℕ) (h : a < b) : 1 ≤ dist (p b) (p a) := by
    apply le_trans _ (coord _ _ 0)
    rw [hx,hx,le_sub_iff_add_le,add_comm]
    simpa only [Nat.cast_add,Nat.cast_one] using Nat.cast_le (α:=ℝ) |>.mpr (show a + 1 ≤ b from h)
  rcases (ne_of_apply_ne p hne).lt_or_gt with h|h
  · rw [_root_.dist_comm]; exact aux _ _ h
  · exact aux _ _ h

lemma upper {s : Finset ℝ²} (h : Pack s) : Erdos1066.g s.card ≤ alpha s := by
  unfold Erdos1066.g
  exact csSup_le ⟨0,fun _ _ _ => Nat.zero_le _⟩ fun m hm => hm s rfl h

lemma extremizer (n : ℕ) : ∃ s : Finset ℝ², s.card = n ∧ Pack s ∧ alpha s = Erdos1066.g n := by
  let a := {m | ∃ s : Finset ℝ², s.card = n ∧ Pack s ∧ alpha s = m}
  obtain ⟨x,hx,hp⟩ := example_pack n
  have ha : a.Nonempty := ⟨alpha x,x,hx,hp,rfl⟩
  obtain ⟨s,hs,ht,he⟩ := Nat.sInf_mem ha
  refine ⟨s,hs,ht,le_antisymm ?_ (hs ▸ upper ht)⟩
  rw [he,Erdos1066.g]
  apply le_csSup
  · exact ⟨alpha x,fun m hm => hm x hx hp⟩
  · exact fun t h h' => Nat.sInf_le (s:=a) ⟨t,h,h',rfl⟩

lemma g_le (n : ℕ) : Erdos1066.g n ≤ n := by
  obtain ⟨s,rfl,_,he⟩ := extremizer n
  rw [← he]
  exact alpha_le s

end Penny
end

noncomputable section
namespace Penny
open EuclideanGeometry Finset Filter
open scoped Topology

lemma alpha_union (s t : Finset ℝ²) : alpha (s ∪ t) ≤ alpha s + alpha t := by
  obtain ⟨u,hu,hf,he⟩ := attain (s ∪ t)
  have eq : (u ∩ s) ∪ (u ∩ t) = u := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (mem_union.mp (hu h)).imp (And.intro h) (And.intro h)⟩
  rw [← he,← eq]
  exact (card_union_le _ _).trans (add_le_add
    (free_le (inter_subset_right) (Set.Pairwise.mono (show ↑(u ∩ s) ⊆ (u : Set ℝ²) from
      fun _ h => (mem_inter.mp h).1) hf))
    (free_le (inter_subset_right) (Set.Pairwise.mono (show ↑(u ∩ t) ⊆ (u : Set ℝ²) from
      fun _ h => (mem_inter.mp h).1) hf)))

lemma alpha_shift (t : Finset ℝ²) (a : ℝ²) : alpha (t.image (a + ·)) ≤ alpha t := by
  obtain ⟨u,hu,hf,he⟩ := attain (t.image (a + ·))
  have inj : Function.Injective (fun x : ℝ² => x - a) := fun _ _ h => sub_left_inj.mp h
  rw [← he,← card_image_of_injective u inj]
  apply free_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hu hy)
    simpa using hz
  · intro x hx y hy hne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [dist_sub_right]
    exact hf hv hw (ne_of_apply_ne (fun x => x - a) hne)

lemma apart (s t : Finset ℝ²) : ∃ a : ℝ², ∀ x ∈ s, ∀ y ∈ t, 1 ≤ dist x (a + y) := by
  obtain ⟨M,hM⟩ := ((s ×ˢ t).image (fun p => p.1 0 - p.2 0 + 1)).finite_toSet.bddAbove
  let a : ℝ² := WithLp.toLp 2 fun _ => M
  refine ⟨a,fun x hx y hy => ?_⟩
  rw [dist_comm]
  apply le_trans _ (coord _ _ 0)
  change 1 ≤ M + y 0 - x 0
  have h : x 0 - y 0 + 1 ≤ M := hM (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  linarith

lemma subadd : Subadditive (fun n => (Erdos1066.g n : ℝ)) := by
  intro m n
  obtain ⟨s,rfl,hs,h1⟩ := extremizer m
  obtain ⟨t,rfl,ht,h2⟩ := extremizer n
  obtain ⟨a,ha⟩ := apart s t
  let u := t.image (a + ·)
  have hac : ∀ x ∈ s, ∀ y ∈ u, 1 ≤ dist x y := by
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact ha x hx z hz
  have hd : Disjoint s u := by
    apply disjoint_left.mpr
    intro x hx hy
    have h := hac x hx x hy
    rw [dist_self] at h; norm_num at h
  have hp : Pack (s ∪ u) := by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hs hx hy hne
    · exact hac x hx y hy
    · rw [dist_comm]; exact hac y hy x hx
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      rw [dist_add_left]
      exact ht hb hc (ne_of_apply_ne _ hne)
  have he : (s ∪ u).card = s.card + t.card := by
    rw [card_union_of_disjoint hd,show u.card = t.card from
      card_image_of_injective _ (add_right_injective a)]
  have h := (upper hp).trans ((alpha_union s u).trans (Nat.add_le_add_left (alpha_shift t a) _))
  rw [he,h1,h2] at h
  simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr h

lemma bounded : BddBelow (Set.range fun n => (Erdos1066.g n : ℝ) / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  positivity

def rho : ℝ := subadd.lim

lemma converges : Tendsto (fun n => (Erdos1066.g n : ℝ) / n) atTop (𝓝 rho) :=
  subadd.tendsto_lim bounded

lemma rho_le (n : ℕ) (hn : 0 < n) : rho ≤ (Erdos1066.g n : ℝ) / n :=
  subadd.lim_le_div bounded hn.ne'

end Penny
end

noncomputable section
namespace Penny
open EuclideanGeometry Finset

variable {w : ℕ}

def mark (w : ℕ) (x : ℝ) : ℤ := ⌊x⌋ % (w : ℤ)
def tile (w : ℕ) (h : ℤ) (x : ℝ) : ℤ := (⌊x⌋-h) / (w : ℤ)
def origin (w : ℕ) (h : ℤ) (i : ℤ) : ℤ := h + (w : ℤ) * i

lemma box_bounds (hw : 0 < w) (h : ℤ) (x : ℝ) :
    origin w h (tile w h x) ≤ ⌊x⌋ ∧ ⌊x⌋ < origin w h (tile w h x) + w := by
  have hp : (0:ℤ) < w := by exact_mod_cast hw
  have h1 := Int.emod_nonneg (⌊x⌋-h) hp.ne'
  have h2 := Int.emod_lt_of_pos (⌊x⌋-h) hp
  have h3 := Int.emod_add_mul_ediv (⌊x⌋-h) (w:ℤ)
  unfold origin tile
  omega

lemma inside (hw : 0 < w) {h : ℤ} (hh : h ∈ Ico 0 (w:ℤ))
    {x : ℝ} (hm : mark w x ≠ h) : origin w h (tile w h x) < ⌊x⌋ := by
  apply lt_of_le_of_ne (box_bounds hw h x).1
  intro he
  apply hm
  rw [mark,← he,origin,Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (mem_Ico.mp hh).1 (mem_Ico.mp hh).2

lemma tile_ge (hw : 0 < w) {h : ℤ} (hh : h ∈ Ico 0 (w:ℤ)) {x y : ℝ}
    (hx : mark w x ≠ h) (hd : x-y ≤ 1) : tile w h x ≤ tile w h y := by
  have h1 := inside hw hh hx
  have h2 := (box_bounds hw h y).2
  have h3 : ⌊x⌋ ≤ ⌊y⌋ + 1 := by
    simpa using Int.floor_mono (show x ≤ y+1 by linarith)
  by_contra! hb
  have h4 := mul_le_mul_of_nonneg_left (show tile w h y + 1 ≤ tile w h x by omega)
    (show (0:ℤ) ≤ w by omega)
  rw [mul_add,mul_one] at h4
  unfold origin at h1 h2
  omega

def box (w : ℕ) (h : ℤ) (p : ℝ²) := (tile w h (p 0),tile w h (p 1))

def kept (w : ℕ) (h : ℤ) (s : Finset ℝ²) :=
  s.filter fun p => mark w (p 0) ≠ h ∧ mark w (p 1) ≠ h

lemma same_box {s : Finset ℝ²} (hw : 0 < w) {h : ℤ} (hh : h ∈ Ico 0 (w:ℤ))
    {p q : ℝ²} (hp : p ∈ kept w h s) (hq : q ∈ kept w h s)
    (hd : dist p q = 1) : box w h p = box w h q := by
  have a := (mem_filter.mp hp).2
  have b := (mem_filter.mp hq).2
  have h1 (i) := (coord p q i).trans hd.le
  have h2 (i) := (coord q p i).trans ((dist_comm _ _).trans hd).le
  exact Prod.ext (le_antisymm (tile_ge hw hh a.1 (h1 0)) (tile_ge hw hh b.1 (h2 0)))
    (le_antisymm (tile_ge hw hh a.2 (h1 1)) (tile_ge hw hh b.2 (h2 1)))

lemma slot {x : ℝ} (hw : 0 < w) (h : ℤ) :
    ⌊2*x⌋ - 2 * origin w h (tile w h x) ∈ Ico 0 (2 * (w : ℤ)) := by
  obtain ⟨a,b⟩ := box_bounds hw h x
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le (2*x)
  have h4 := Int.lt_floor_add_one (2*x)
  have hl : 2 * ⌊x⌋ ≤ ⌊2*x⌋ := by
    by_contra! e
    have : ((⌊2*x⌋:ℤ):ℝ) + 1 ≤ 2 * (⌊x⌋:ℝ) := by exact_mod_cast (show ⌊2*x⌋ + 1 ≤ 2*⌊x⌋ by omega)
    linarith
  have hu : ⌊2*x⌋ < 2 * (⌊x⌋ + 1) := by
    exact_mod_cast (show ((⌊2*x⌋:ℤ):ℝ) < 2 * ((⌊x⌋:ℝ)+1) by linarith)
  rw [mem_Ico]
  omega

lemma tiny {x y : ℝ} (h : ⌊2*x⌋ = ⌊2*y⌋) : (x-y)^2 < 1/4 := by
  have h1 := Int.floor_le (2*x)
  have h2 := Int.lt_floor_add_one (2*x)
  rw [h] at h1 h2
  have h3 := Int.floor_le (2*y)
  have h4 := Int.lt_floor_add_one (2*y)
  nlinarith [mul_pos (show 0 < 1-2*(x-y) by linarith) (show 0 < 1+2*(x-y) by linarith)]

lemma box_card {s : Finset ℝ²} (hw : 0 < w) (hp : Pack s) (h : ℤ) (a : ℤ × ℤ) :
    (s.filter fun p => box w h p = a).card ≤ (2*w)^2 := by
  let r := Ico 0 (2 * (w:ℤ))
  have he : (r ×ˢ r).card = (2*w)^2 := by simp [r,Int.card_Ico,sq,show (2 * (w:ℤ)).toNat = 2*w by omega]
  rw [← he]
  apply card_le_card_of_injOn (fun p =>
    (⌊2*p 0⌋-2 * origin w h a.1,⌊2*p 1⌋-2 * origin w h a.2))
  · intro p hq
    rw [← (mem_filter.mp hq).2]
    exact mem_product.mpr ⟨slot hw h,slot hw h⟩
  · intro p h1 q h2 eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    by_contra hne
    have h3 := hp (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne
    have h4 := tiny (sub_left_inj.mp u)
    have h5 := tiny (sub_left_inj.mp v)
    nlinarith [dists p q]

end Penny
end

noncomputable section
namespace Penny
open Finset Filter EuclideanGeometry
variable {w : ℕ}

lemma shift (hw : 0 < w) (s : Finset ℝ²) :
    ∃ h ∈ Ico 0 (w:ℤ), w * s.card ≤ w * (kept w h s).card + 2 * s.card := by
  let r := Ico 0 (w:ℤ)
  have he : r.card = w := by simp [r]
  let cost := fun (i : Fin 2) (h : ℤ) => (s.filter fun p => mark w (p i) = h).card
  have hc (i : Fin 2) : ∑ h ∈ r, cost i h ≤ s.card := by
    unfold cost
    rw [sum_card_fiberwise_eq_card_filter s r (fun p => mark w (p i))]
    exact card_filter_le _ _
  have he' : ∑ h ∈ r, (w * (cost 0 h + cost 1 h)) ≤ ∑ _h ∈ r, (2*s.card) := by
    rw [← mul_sum,sum_add_distrib,sum_const,he,smul_eq_mul]
    exact Nat.mul_le_mul_left w (by have := hc 0; have := hc 1; omega)
  obtain ⟨h,hh,hc'⟩ := exists_le_of_sum_le (card_pos.mp (he.symm ▸ hw)) he'
  refine ⟨h,hh,?_⟩
  let a := fun i : Fin 2 => s.filter fun p => mark w (p i) = h
  have hle : s ⊆ kept w h s ∪ (a 0 ∪ a 1) := by
    intro p hp
    simp only [kept,a,mem_union,mem_filter,hp,true_and]
    tauto
  have h1 : s.card ≤ (kept w h s).card + (cost 0 h + cost 1 h) :=
    (card_le_card hle).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  exact (Nat.mul_le_mul_left w h1).trans (by rw [mul_add]; exact Nat.add_le_add_left hc' _)

lemma combine (s : Finset ℝ²) (f : ℝ² → ℤ × ℤ)
    (hc : ∀ p ∈ s, ∀ q ∈ s, dist p q = 1 → f p = f q) (r : ℝ)
    (ha : ∀ i, r * (↑(s.filter fun p => f p = i).card : ℝ) ≤
      alpha (s.filter fun p => f p = i)) : r * s.card ≤ alpha s := by
  classical
  let t := fun i => s.filter fun p => f p = i
  choose u hu hv he using fun i => attain (t i)
  let I := s.image f
  have hm {i p} (h : p ∈ u i) : p ∈ s ∧ f p = i := mem_filter.mp (hu i h)
  have hd : (I : Set (ℤ × ℤ)).PairwiseDisjoint u := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun _ hx hy => hne ((hm hx).2.symm.trans (hm hy).2)
  have hsub : I.biUnion u ⊆ s := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (hm hi).1
  have hf : Free (I.biUnion u) := by
    intro p hp q hq hpq hg
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hq
    have h : i = j := (hm hi).2.symm.trans ((hc p (hm hi).1 q (hm hj).1 hg).trans (hm hj).2)
    subst j
    exact hv i hi hj hpq hg
  have hcard : ∑ i ∈ I, (t i).card = s.card := by
    unfold t
    rw [sum_card_fiberwise_eq_card_filter s I f,filter_true_of_mem]
    exact fun a h => mem_image_of_mem _ h
  have hle := free_le hsub hf
  rw [card_biUnion hd] at hle
  apply le_trans _ (Nat.cast_le.mpr hle)
  rw [← hcard,Nat.cast_sum,mul_sum,Nat.cast_sum]
  exact sum_le_sum fun i _ => (he i).symm ▸ ha i

lemma at_scale (hw : 0 < w) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : ∀ n : ℕ, n ≤ (2*w)^2 → r * n ≤ Erdos1066.g n)
    (s : Finset ℝ²) (hs : Pack s) : (r - 2 / w) * s.card ≤ alpha s := by
  obtain ⟨i,hi,hk⟩ := shift hw s
  have hp : Pack (kept w i s) :=
    Set.Pairwise.mono (show (kept w i s : Set ℝ²) ⊆ ↑s from fun _ h => (mem_filter.mp h).1) hs
  have he : r * (kept w i s).card ≤ alpha (kept w i s) := by
    refine combine _ (box w i) (fun _ ha _ hb hd => same_box hw hi ha hb hd) _ ?_
    intro a
    apply (h _ (box_card hw hp i a)).trans
    exact Nat.cast_le.mpr (upper (Set.Pairwise.mono
      (fun _ hx => (mem_filter.mp hx).1) hp))
  obtain ⟨t,ht,hf,ht'⟩ := attain (kept w i s)
  have ht'' := free_le (ht.trans (filter_subset _ _)) hf
  rw [ht'] at ht''
  have h1 := he.trans (Nat.cast_le.mpr ht'')
  have h2 : (w:ℝ) * s.card ≤ w * (kept w i s).card + 2 * s.card := by exact_mod_cast hk
  have h3 := mul_le_mul_of_nonneg_left h2 hr
  have h4 := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α:=ℝ) s.card)
  have h5 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) w)
  have hpos : (0:ℝ) < w := by positivity
  apply le_of_mul_le_mul_left _ hpos
  field_simp
  linarith

lemma interval (hw : 0 < w) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : ∀ n : ℕ, n ≤ (2*w)^2 → r * n ≤ Erdos1066.g n) : r - 2 / w ≤ rho := by
  apply ge_of_tendsto converges
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨s,rfl,hp,he⟩ := extremizer n
  rw [le_div_iff₀ (by positivity : (0:ℝ) < s.card),← he]
  exact at_scale hw hr hr' h s hp

end Penny
end

noncomputable section
namespace Penny
open Finset EuclideanGeometry RealSieve MvPolynomial

abbrev Variables (n : ℕ) := Fin n ×ₗ (Fin 2 ⊕ₗ Fin n)
abbrev Mask (n : ℕ) := Finset (Fin n × Fin n)

variable {n : ℕ}

def pairs (n : ℕ) : Mask n := univ.offDiag
def loc (i : Fin n) (d : Fin 2) : Variables n := toLex (i,toLex (Sum.inl d))
def aux (e : Fin n × Fin n) : Variables n := toLex (e.1,toLex (Sum.inr e.2))

def point (x : Variables n → ℝ) (i : Fin n) : ℝ² :=
  WithLp.toLp 2 fun d => x (loc i d)

def delta (e : Fin n × Fin n) : RealSieve.Poly (Variables n) :=
  (∑ d : Fin 2, (X (loc e.1 d) - X (loc e.2 d)) ^ 2) - 1

def cost (A : Mask n) : RealSieve.Poly (Variables n) :=
  ∑ e ∈ pairs n, (if e ∈ A then delta e else delta e * X (aux e)^2 - 1)^2

def excess (p : Fin n → ℝ²) (e : Fin n × Fin n) := dist (p e.1) (p e.2)^2 - 1

lemma delta_eval (x : Variables n → ℝ) (e : Fin n × Fin n) :
    aeval x (delta e) = excess (point x) e := by
  simp [delta,excess,point,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]

lemma cost_eval (x : Variables n → ℝ) (A : Mask n) :
    aeval x (cost A) = ∑ e ∈ pairs n, (if e ∈ A then excess (point x) e
      else excess (point x) e * x (aux e)^2 - 1)^2 := by
  simp only [cost,map_sum,map_pow,apply_ite (aeval x),delta_eval,map_sub,map_one,map_mul,
    MvPolynomial.aeval_X]

lemma cost_nn (A : Mask n) (x : Variables n → ℝ) : 0 ≤ aeval x (cost A) := by
  rw [cost_eval]
  exact sum_nonneg fun _ _ => sq_nonneg _

def Represents (A : Mask n) (p : Fin n → ℝ²) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j) ∧ ((i,j) ∈ A ↔ dist (p i) (p j) = 1)

def possible (A : Mask n) := test (cost A)

lemma possible_iff (A : Mask n) : 0 < possible A ↔ ∃ p, Represents A p := by
  rw [possible,feasible _ (cost_nn A)]
  constructor
  · rintro ⟨x,hx⟩
    rw [cost_eval,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hx
    refine ⟨point x,fun i j hij => ?_⟩
    have he := sq_eq_zero_iff.mp (hx (i,j) (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hij⟩))
    by_cases hm : (i,j) ∈ A
    · rw [if_pos hm,excess] at he
      have hd : dist (point x i) (point x j) = 1 := by
        change dist (point x i) (point x j)^2 - 1 = 0 at he
        nlinarith [dist_nonneg (x:=point x i) (y:=point x j)]
      exact ⟨hd.ge,iff_of_true hm hd⟩
    · rw [if_neg hm,excess] at he
      change (dist (point x i) (point x j)^2 - 1) * x (aux (i,j))^2 - 1 = 0 at he
      have hpos : 0 < dist (point x i) (point x j)^2 - 1 :=
        pos_of_mul_pos_left (by linarith : 0 < (dist (point x i) (point x j)^2 - 1) *
          x (aux (i,j))^2) (sq_nonneg _)
      have hd : 1 < dist (point x i) (point x j) := by
        nlinarith [dist_nonneg (x:=point x i) (y:=point x j)]
      exact ⟨hd.le,iff_of_false hm hd.ne'⟩
  · rintro ⟨p,hp⟩
    let x : Variables n → ℝ := fun v =>
      match ofLex (ofLex v).2 with
      | Sum.inl d => p (ofLex v).1 d
      | Sum.inr j => (Real.sqrt (excess p ((ofLex v).1,j)))⁻¹
    have hl : point x = p := by ext i d; rfl
    refine ⟨x,?_⟩
    rw [cost_eval,hl]
    apply sum_eq_zero
    rintro ⟨i,j⟩ he
    obtain ⟨h1,h2⟩ := hp i j (mem_offDiag.mp he).2.2
    rw [sq_eq_zero_iff]
    split
    next hm => simp [excess,h2.mp hm]
    next hm =>
      have hd := lt_of_le_of_ne h1 (Ne.symm (mt h2.mpr hm))
      have ht : 0 < excess p (i,j) := by
        change 0 < dist (p i) (p j)^2 - 1
        nlinarith
      rw [show x (aux (i,j)) = (Real.sqrt (excess p (i,j)))⁻¹ from rfl,
        inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel₀ ht.ne',sub_self]

end Penny
end

noncomputable section
namespace Penny
open Finset EuclideanGeometry
variable {n : ℕ}

def number (A : Mask n) : ℕ :=
  (univ.powerset.filter fun t : Finset (Fin n) => Disjoint t.offDiag A).sup card

def draw (p : Fin n → ℝ²) := univ.image p

lemma inject {p : Fin n → ℝ²} {A : Mask n} (hp : Represents A p) : Function.Injective p := by
  intro i j he
  by_contra h
  have h1 := (hp i j h).1
  rw [he,dist_self] at h1
  norm_num at h1

lemma pack_draw {p : Fin n → ℝ²} {A : Mask n} (hp : Represents A p) : Pack (draw p) := by
  intro x hx y hy hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact (hp i j (ne_of_apply_ne p hne)).1

lemma alpha_eq {p : Fin n → ℝ²} {A : Mask n} (hp : Represents A p) :
    number A = alpha (draw p) := by
  have hi := inject hp
  unfold number
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    have hd := disjoint_left.mp (mem_filter.mp ht).2
    rw [← card_image_of_injective t hi]
    apply free_le (image_subset_image (subset_univ t))
    intro x hx y hy hne he
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hx
    obtain ⟨j,h2,rfl⟩ := mem_image.mp hy
    have hij := ne_of_apply_ne p hne
    exact hd (show (i,j) ∈ t.offDiag from mem_offDiag.mpr ⟨h1,h2,hij⟩)
      ((hp i j hij).2.mpr he)
  · obtain ⟨u,hu,hf,he⟩ := attain (draw p)
    let t := univ.filter fun i => p i ∈ u
    have ht : Disjoint t.offDiag A := by
      apply disjoint_left.mpr
      rintro ⟨i,j⟩ h1 h2
      obtain ⟨a,b,hij⟩ := mem_offDiag.mp h1
      exact hf (mem_filter.mp a).2 (mem_filter.mp b).2 (hi.ne hij) ((hp i j hij).2.mp h2)
    have hs : u ⊆ t.image p := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hu hx)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    rw [← he]
    exact ((card_le_card hs).trans card_image_le).trans (le_sup
      (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ t),ht⟩))

def values (n : ℕ) :=
  insert n (((pairs n).powerset.filter fun A => 0 < possible A).image number)

def count (n : ℕ) := (values n).min' (insert_nonempty _ _)

lemma count_eq (n : ℕ) : count n = Erdos1066.g n := by
  apply le_antisymm
  · obtain ⟨s,hs,hp,he⟩ := extremizer n
    let e := (Fintype.equivFinOfCardEq (α:=↥s) (by simp [hs] : Fintype.card ↥s = n)).symm
    let p : Fin n → ℝ² := fun i => (e i).val
    have hi : Function.Injective p := Subtype.val_injective.comp e.injective
    let A := (pairs n).filter fun a => dist (p a.1) (p a.2) = 1
    have hr : Represents A p := by
      intro i j h
      exact ⟨hp (e i).property (e j).property (hi.ne h),
        ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩,hx⟩⟩⟩
    have hd : draw p = s := by
      ext x
      rw [draw,mem_image]
      constructor
      · rintro ⟨i,_,rfl⟩
        exact (e i).property
      · intro hx
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    apply min'_le
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      (possible_iff _).mpr ⟨p,hr⟩⟩,by rw [alpha_eq hr,hd,he]⟩
  · apply le_min'
    intro k hk
    rcases mem_insert.mp hk with rfl | h
    · exact g_le _
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    obtain ⟨p,hp⟩ := (possible_iff _).mp (mem_filter.mp hA).2
    have hc : (draw p).card = n := by simp [draw,card_image_of_injective _ (inject hp)]
    rw [alpha_eq hp]
    have hu := upper (pack_draw hp)
    rw [hc] at hu
    exact hu

end Penny
end

noncomputable section
namespace Penny
open Finset Filter
open scoped Topology

def table (w : ℕ) : Finset ℚ :=
  insert 1 ((Icc 1 ((2*w)^2)).image fun n => (count n : ℚ)/n)

def bound (w : ℕ) : ℚ := (table w).min' (insert_nonempty _ _)

lemma row (w : ℕ) : bound w = 1 ∨ ∃ n ∈ Icc 1 ((2*w)^2), (count n : ℚ)/n = bound w :=
  (mem_insert.mp (min'_mem _ (insert_nonempty _ _))).imp_right mem_image.mp

lemma lower (w n : ℕ) (hn : 0 < n) (hm : n ≤ (2*w)^2) :
    bound w ≤ (count n : ℚ)/n :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨n,mem_Icc.mpr ⟨hn,hm⟩,rfl⟩))

lemma bound_real (w : ℕ) : (0 : ℝ) ≤ bound w ∧ (bound w : ℝ) ≤ 1 := by
  constructor
  · rcases row w with he | ⟨n,_,he⟩
    · rw [he]; norm_num
    · rw [← he]; positivity
  · exact_mod_cast (show bound w ≤ 1 from min'_le _ _ (mem_insert_self _ _))

lemma sandwich {w : ℕ} (hw : 0 < w) :
    (bound w : ℝ) - 2 / w ≤ rho ∧ rho ≤ bound w := by
  constructor
  · apply interval hw (bound_real w).1 (bound_real w).2
    intro n hn
    by_cases h : n = 0
    · subst n; simp
    have h1 := lower w n (Nat.pos_of_ne_zero h) hn
    rw [count_eq] at h1
    have h2 : (bound w : ℝ) ≤ (Erdos1066.g n : ℝ) / n := by
      have hh := (Rat.cast_le (K:=ℝ)).mpr h1
      push_cast at hh
      exact hh
    exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp h2
  · rcases row w with he | ⟨n,hn,he⟩
    · rw [he]
      have h := rho_le 1 (by decide)
      have h1 : (Erdos1066.g 1 : ℝ) ≤ 1 := by exact_mod_cast g_le 1
      rw [Rat.cast_one]
      exact h.trans (by simpa using h1)
    · rw [← he,count_eq]
      push_cast
      exact rho_le n (mem_Icc.mp hn).1

lemma decrease {w z : ℕ} (hw : w ≤ z) : bound z ≤ bound w := by
  rcases row w with he | ⟨n,hn,he⟩
  · rw [he]
    exact min'_le _ _ (mem_insert_self _ _)
  · rw [← he]
    apply lower z n (mem_Icc.mp hn).1
    exact le_trans (mem_Icc.mp hn).2 (by gcongr)

def stage (j : ℕ) : ℝ := bound (2^j)
def term (j : ℕ) := stage j - stage (j+1)

lemma rate (j : ℕ) : rho ≤ stage j ∧ stage j ≤ rho + 2 / (2:ℝ)^j := by
  obtain ⟨h1,h2⟩ := sandwich (w:=2^j) (by positivity)
  push_cast at h1
  exact ⟨h2,sub_le_iff_le_add.mp h1⟩

lemma stages : Tendsto stage atTop (𝓝 rho) := by
  have ht : Tendsto (fun j : ℕ => 2 / (2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j => rho + 2 / (2:ℝ)^j) atTop (𝓝 rho) by
      simpa using ht.const_add rho) (fun j => (rate j).1) (fun j => (rate j).2)

lemma terms : HasSum term (stage 0 - rho) := by
  have hn (i) : 0 ≤ term i := by
    apply sub_nonneg.mpr
    unfold stage
    exact_mod_cast (decrease (w:=2^i) (z:=2^(i+1)) (by rw [pow_succ];omega))
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simp only [term,Finset.sum_range_sub']
  exact tendsto_const_nhds.sub stages

end Penny

def OMA.answer : ℝ := Penny.stage 0 - ∑' i, Penny.term i

theorem OMA.solution : Erdos1066.erdos_1066.answer = OMA.answer →
    type_of% @Erdos1066.erdos_1066 := by
  intro he
  rw [he,OMA.answer,Penny.terms.tsum_eq,sub_sub_cancel]
  exact Penny.converges
end
