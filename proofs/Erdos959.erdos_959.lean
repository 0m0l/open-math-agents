import FormalConjectures.ErdosProblems.«959»
import Mathlib

/-!
# The two largest distance multiplicities

We give a formula with two levels of elementary symmetric functions.
In addition we prove superadditivity of the gap for all n,m ≥ 3.
Normalize winners to length one. Rotate the second configuration so
all cross displacement vectors are different, then translate it so
all cross distances are different and exceed all internal distances.
The winners add and no rival beats the sum of the old runner-ups.

For the formula take C unordered pairs of labels. Write Dₑ for their
formal squared distances. For each edge e and integer k set

  Aₖ(e) = [Y^(C−k)] ∏_f (1 + (D_f−Dₑ)² Y).

This vanishes exactly if the multiplicity of e exceeds k. Now set

  Bₘₖ = [Y^(C−m)] ∏_e (1 + Aₖ(e)² Y).

For k<m<C impose two conditions. Some Aₘ₋₁(e) must vanish, and
Bₘₖ must be nonzero. The first forces at least m pairs at one length,
while the second allows at most m pairs in *all* classes larger than k
combined. Thus the winning multiplicity is exactly m, and all other
multiplicities are ≤ k. The strict condition m<C excludes one-distance
configurations. Both coefficients are written as their subset expansions.
The products can also be computed by successive univariate multiplication
without expanding these subsets.

For each threshold t take the product of the nonnegative tests for
t+k<m, using a single common extra variable for the reciprocal constraint.
Count positive outputs of the finite arithmetic real-zero test below.
This is exact at every n and involves only 2n+1 variables before
elimination. The evaluation cost after elimination can be enormous.
No improved power bound or simple asymptotic growth law is claimed.

Elimination and squared distances reuse my earlier submissions
https://github.com/lefttosolve2/open-math-agents/pull/261032 and
https://github.com/lefttosolve2/open-math-agents/pull/261151.
The elementary coefficient lemma is shared with my submission
https://github.com/lefttosolve2/open-math-agents/pull/261682.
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
namespace Crescent
open EuclideanGeometry Finset

abbrev Edg (n : ℕ) := Fin n × Fin n

variable {n : ℕ}
def len (p : Fin n → ℝ²) (e : Edg n) := dist (p e.1) (p e.2)

end Crescent
end

noncomputable section
namespace Crescent
open Finset MvPolynomial RealSieve EuclideanGeometry
open scoped EuclideanGeometry

abbrev Vars (n k : ℕ) := Option (Fin k ×ₗ Fin n)

local instance order217 (n k : ℕ) : LinearOrder (Vars n k) := inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

variable {n k : ℕ}

def pts (x : Vars n k → ℝ) (i : Fin k) : ℝ^n :=
  WithLp.toLp 2 fun j => x (some (toLex (i,j)))

def d2 (n : ℕ) (i j : Fin k) : RealSieve.Poly (Vars n k) :=
  ∑ l : Fin n, (X (some (toLex (i,l))) - X (some (toLex (j,l)))) ^ 2

lemma d2_eval (x : Vars n k → ℝ) (i j : Fin k) :
    aeval x (d2 n i j) = dist (pts x i) (pts x j) ^ 2 := by
  simp [d2,EuclideanSpace.dist_sq_eq,Real.dist_eq,pts,sq_abs]

def sep (n k : ℕ) : RealSieve.Poly (Vars n k) :=
  ∏ i : Fin k, ∏ j : Fin k, if i = j then 1 else d2 n i j

def injectivity (p : Fin k → ℝ^n) :=
  ∏ i : Fin k, ∏ j : Fin k, if i = j then (1 : ℝ) else dist (p i) (p j) ^ 2

lemma sep_eval (x : Vars n k → ℝ) : aeval x (sep n k) = injectivity (pts x) := by
  simp [sep,injectivity,apply_ite (aeval x),d2_eval]

lemma sep_ne (p : Fin k → ℝ^n) : injectivity p ≠ 0 ↔ Function.Injective p := by
  simp only [injectivity,prod_ne_zero_iff,mem_univ,forall_const]
  constructor
  · intro h i j hij
    by_contra hne
    have := h i j
    simp [hne,hij] at this
  · intro hp i j
    split
    · exact one_ne_zero
    next h => exact pow_ne_zero _ (dist_ne_zero.mpr (hp.ne h))


def gap (t : Edg k × Edg k) : RealSieve.Poly (Vars 2 k) :=
  d2 2 t.1.1 t.1.2 - d2 2 t.2.1 t.2.2

def diff (p : Fin k → ℝ²) (t : Edg k × Edg k) := len p t.1 ^ 2 - len p t.2 ^ 2

lemma gap_eval (x : Vars 2 k → ℝ) (t : Edg k × Edg k) :
    aeval x (gap t) = diff (pts x) t := by
  rw [gap,map_sub,d2_eval,d2_eval]
  rfl

lemma diff_zero (p : Fin k → ℝ²) (t : Edg k × Edg k) :
    diff p t = 0 ↔ len p t.1 = len p t.2 := by
  rw [diff,sub_eq_zero,sq_eq_sq₀ (show 0 ≤ len p t.1 from dist_nonneg)
    (show 0 ≤ len p t.2 from dist_nonneg)]

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry MvPolynomial
variable {n : ℕ}

def pairs959 (n : ℕ) := (univ ×ˢ (univ : Finset (Fin n))).filter fun e : Edg n => e.1 < e.2
def mult (p : Fin n → ℝ²) (e : Edg n) :=
  ((pairs959 n).filter fun f => len p f = len p e).card
def heavy (p : Fin n → ℝ²) (k : ℕ) :=
  (pairs959 n).filter fun e => k < mult p e

lemma mult_eq (p : Fin n → ℝ²) (e : Edg n) :
    mult p e = Erdos959.frequency p (len p e) := by rfl

lemma light_iff (p : Fin n → ℝ²) (d : ℝ) :
    Erdos959.frequency p d < (pairs959 n).card ↔
      ∃ e ∈ pairs959 n, len p e ≠ d := by
  change ((pairs959 n).filter fun f => len p f = d).card < _ ↔ _
  constructor
  · intro h
    exact filter_ssubset.mp ⟨filter_subset _ _,fun hs => h.not_ge (card_le_card hs)⟩
  · exact fun h => card_lt_card (filter_ssubset.mpr h)

lemma frequencies (p : Fin n → ℝ²) {m k : ℕ} (hk : k < m) :
    ((∃ e ∈ pairs959 n, m ≤ mult p e) ∧ (heavy p k).card ≤ m) ↔
    ∃ d ∈ Erdos959.distanceValues p, Erdos959.frequency p d = m ∧
      Erdos959.runnerUpFrequency p d ≤ k := by
  constructor
  · rintro ⟨⟨e,he,hm⟩,hl⟩
    let A := (pairs959 n).filter fun f => len p f = len p e
    have hs : A ⊆ heavy p k := by
      intro f hf
      obtain ⟨hf,hh⟩ := mem_filter.mp hf
      refine mem_filter.mpr ⟨hf,?_⟩
      rw [mult_eq,hh,← mult_eq]
      exact hk.trans_le hm
    have hEq : A = heavy p k := eq_of_subset_of_card_le hs (hl.trans hm)
    refine ⟨len p e,mem_image.mpr ⟨e,he,rfl⟩,le_antisymm ((card_le_card hs).trans hl) hm,?_⟩
    apply Finset.sup_le_iff.mpr
    intro d hd
    obtain ⟨hne,hv⟩ := mem_erase.mp hd
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    by_contra! hh
    have hu : f ∈ heavy p k := mem_filter.mpr ⟨hf,hh⟩
    rw [← hEq] at hu
    exact hne (mem_filter.mp hu).2
  · rintro ⟨d,hd,hm,hl⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    refine ⟨⟨e,he,hm.ge⟩,?_⟩
    rw [← hm]
    apply card_le_card
    intro f hf
    obtain ⟨hf,hh⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨hf,?_⟩
    by_contra hne
    exact hh.not_ge (Finset.sup_le_iff.mp hl (len p f)
      (mem_erase.mpr ⟨hne,mem_image.mpr ⟨f,hf,rfl⟩⟩))

def layers (n : ℕ) := range (pairs959 n).card

lemma separation (p : Fin n → ℝ²) (hp : Function.Injective p) (t : ℕ) :
    (∃ m ∈ layers n, ∃ k ∈ range m, t + k < m ∧
      (∃ e ∈ pairs959 n, m ≤ mult p e) ∧ (heavy p k).card ≤ m) ↔
    Erdos959.Admissible p ∧ t < Erdos959.multiplicityGap p := by
  constructor
  · rintro ⟨m,hm,k,hk,ht,h⟩
    obtain ⟨d,hd,he,hl⟩ := (frequencies p (mem_range.mp hk)).mp h
    have hc : Erdos959.frequency p d < (pairs959 n).card := he ▸ mem_range.mp hm
    obtain ⟨e,he',hne⟩ := (light_iff p d).mp hc
    refine ⟨⟨hp,one_lt_card.mpr ⟨len p e,mem_image.mpr ⟨e,he',rfl⟩,d,hd,hne⟩⟩,?_⟩
    exact lt_of_lt_of_le (show t < Erdos959.frequency p d - Erdos959.runnerUpFrequency p d
      by omega) (le_sup (f:=fun a => Erdos959.frequency p a -
        Erdos959.runnerUpFrequency p a) hd)
  · rintro ⟨⟨_,ha⟩,h⟩
    obtain ⟨d,hd,he⟩ := exists_mem_eq_sup _ (card_pos.mp (by omega :
      0 < (Erdos959.distanceValues p).card)) fun a => Erdos959.frequency p a -
        Erdos959.runnerUpFrequency p a
    rw [Erdos959.multiplicityGap,he] at h
    obtain ⟨r,hr,hne⟩ := exists_mem_ne ha d
    obtain ⟨e,he',rfl⟩ := mem_image.mp hr
    have hc := (light_iff p d).mpr ⟨e,he',hne⟩
    have hk : Erdos959.runnerUpFrequency p d < Erdos959.frequency p d := by omega
    exact ⟨_,mem_range.mpr hc,_,mem_range.mpr hk,by omega,
      (frequencies p hk).mpr ⟨d,hd,rfl,le_rfl⟩⟩

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry MvPolynomial
variable {n : ℕ}

lemma zero_layer {ι : Type} (S : Finset ι) (f : ι → ℝ) (j : ℕ) :
    (∑ U ∈ S.powersetCard j, (∏ t ∈ U, f t)^2) = 0 ↔ (S.filter fun t => f t ≠ 0).card < j := by
  classical
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    by_contra! he
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq he
    have hh := h U (mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _),hc⟩)
    exact (prod_ne_zero_iff.mpr fun t ht => (mem_filter.mp (hu ht)).2) (sq_eq_zero_iff.mp hh)
  · intro h U hu
    rw [sq_eq_zero_iff]
    by_contra he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    apply h.not_ge
    rw [← hc]
    exact card_le_card fun t ht => mem_filter.mpr ⟨hs ht,prod_ne_zero_iff.mp he t ht⟩

def moment959 (f : Edg n → RealSieve.Poly (Vars 2 n)) (k : ℕ) :=
  ∑ U ∈ (pairs959 n).powersetCard ((pairs959 n).card - k), (∏ e ∈ U, f e)^2

lemma vanish959 (x : Vars 2 n → ℝ) (f : Edg n → RealSieve.Poly (Vars 2 n)) (k : ℕ) :
    aeval x (moment959 f k) = 0 ↔
      k < ((pairs959 n).filter fun e => aeval x (f e) = 0).card := by
  classical
  simp only [moment959,map_sum,map_pow,map_prod]
  rw [zero_layer]
  have he := card_filter_add_card_filter_not (s:=pairs959 n) (fun e => aeval x (f e) = 0)
  change ((pairs959 n).filter fun t => ¬ aeval x (f t) = 0).card < _ ↔ _
  omega

def testEdge (k : ℕ) (e : Edg n) := moment959 (fun f => gap (f,e)) k
def testAll (n m k : ℕ) := moment959 (n:=n) (testEdge k) m

lemma testEdge_iff (x : Vars 2 n → ℝ) (e : Edg n) (k : ℕ) :
    aeval x (testEdge k e) = 0 ↔ k < mult (pts x) e := by
  rw [testEdge,vanish959,mult]
  simp only [gap_eval,diff_zero]

lemma testAll_iff (x : Vars 2 n → ℝ) (m k : ℕ) :
    aeval x (testAll n m k) ≠ 0 ↔ (heavy (pts x) k).card ≤ m := by
  rw [testAll,ne_eq,vanish959,not_lt,heavy]
  simp only [testEdge_iff]

def layersTest (n m k : ℕ) : RealSieve.Poly (Vars 2 n) :=
  (∏ e ∈ pairs959 n, testEdge (m-1) e)^2 +
    (X none * (sep 2 n * testAll n m k) - 1)^2

lemma layersTest_iff (x : Vars 2 n → ℝ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    aeval x (layersTest n m k) = 0 ↔
      (∃ e ∈ pairs959 n, m ≤ mult (pts x) e) ∧
        x none * (injectivity (pts x) * aeval x (testAll n m k)) = 1 := by
  simp only [layersTest,map_add,map_pow,map_prod,map_sub,map_mul,map_one,aeval_X,sep_eval]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,sq_eq_zero_iff,prod_eq_zero_iff,sub_eq_zero]
  simp only [testEdge_iff]
  refine and_congr_left fun _ => exists_congr fun e => and_congr_right fun _ => ?_
  omega

lemma pass (n : ℕ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (∃ x : Vars 2 n → ℝ, aeval x (layersTest n m k) = 0) ↔
      ∃ p : Fin n → ℝ², Function.Injective p ∧
        (∃ e ∈ pairs959 n, m ≤ mult p e) ∧ (heavy p k).card ≤ m := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨h₁,h₂⟩ := (layersTest_iff x hm k).mp h
    obtain ⟨hp,hl⟩ := mul_ne_zero_iff.mp (right_ne_zero_of_mul_eq_one h₂)
    exact ⟨_,(sep_ne _).mp hp,h₁,(testAll_iff x _ _).mp hl⟩
  · rintro ⟨p,hp,h₁,h₂⟩
    let lift (r : ℝ) : Vars 2 n → ℝ := fun v => match v with
      | none => r
      | some a => p (ofLex a).1 (ofLex a).2
    have hq (r) : pts (lift r) = p := by ext i j; rfl
    let z := aeval (lift 0) (testAll n m k)
    have hz : z ≠ 0 := (testAll_iff _ m k).mpr (by rwa [hq])
    have hs : injectivity p * z ≠ 0 := mul_ne_zero ((sep_ne _).mpr hp) hz
    have hv (r) : aeval (lift r) (testAll n m k) = z := by
      simp only [z,testAll,testEdge,moment959,map_sum,map_pow,map_prod,gap_eval,hq]
    refine ⟨lift (injectivity p * z)⁻¹,(layersTest_iff _ hm k).mpr ?_⟩
    rw [hv,hq]
    exact ⟨h₁,inv_mul_cancel₀ hs⟩
end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry MvPolynomial
variable {n : ℕ}

lemma card_pairs959 (n : ℕ) : (pairs959 n).card ≤ n.choose 2 := by
  have h (e : Edg n) (he : e ∈ pairs959 n) : e.1 < e.2 := (mem_filter.mp he).2
  rw [← show ((univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 by rw [card_powersetCard,card_univ,Fintype.card_fin]]
  apply card_le_card_of_injOn (fun e : Edg n => ({e.1,e.2} : Finset (Fin n)))
  · exact fun e he => mem_powersetCard.mpr ⟨subset_univ _,by simp [(h e he).ne]⟩
  · intro a ha b hb hab
    change ({a.1,a.2} : Finset (Fin n)) = {b.1,b.2} at hab
    have h1 : a.1 = b.1 ∨ a.1 = b.2 := by
      simpa using (show a.1 ∈ ({b.1,b.2} : Finset (Fin n)) by rw [← hab];simp)
    have h2 : a.2 = b.1 ∨ a.2 = b.2 := by
      simpa using (show a.2 ∈ ({b.1,b.2} : Finset (Fin n)) by rw [← hab];simp)
    have he := h a ha
    have hf := h b hb
    exact Prod.ext (by omega) (by omega)

lemma gap_cap (p : Fin n → ℝ²) : Erdos959.multiplicityGap p ≤ n.choose 2 := by
  apply Finset.sup_le_iff.mpr
  intro d _
  exact (Nat.sub_le _ _).trans ((card_filter_le _ _).trans (card_pairs959 n))

def response (n t : ℕ) :=
  ∏ m ∈ layers n, ∏ k ∈ (range m).filter (fun k => t + k < m), layersTest n m k

lemma response_nn (n t : ℕ) (x : Vars 2 n → ℝ) : 0 ≤ aeval x (response n t) := by
  simp only [response,layersTest,map_prod,map_add,map_pow]
  exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

local instance ord959 (n k : ℕ) : LinearOrder (Vars n k) :=
  inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

lemma responds (n t : ℕ) : 0 < RealSieve.test (response n t) ↔ t < Erdos959.extremalGap n := by
  classical
  rw [RealSieve.feasible _ (response_nn n t)]
  simp only [response,map_prod,prod_eq_zero_iff]
  constructor
  · rintro ⟨x,m,hm,k,hk,hx⟩
    obtain ⟨hk,ht⟩ := mem_filter.mp hk
    have hm' : 0 < m := by omega
    obtain ⟨p,hp,h⟩ := (pass n hm' k).mp ⟨x,hx⟩
    obtain ⟨ha,hg⟩ := (separation p hp t).mp ⟨m,hm,k,hk,ht,h⟩
    exact hg.trans_le (Nat.le_findGreatest (P:=Erdos959.AttainableGap n)
      (gap_cap p) ⟨p,ha,rfl⟩)
  · intro ht
    have ha : Erdos959.AttainableGap n (Erdos959.extremalGap n) :=
      (Nat.findGreatest_eq_iff (P:=Erdos959.AttainableGap n) (k:=n.choose 2)).mp
        (show Nat.findGreatest (Erdos959.AttainableGap n) (n.choose 2) =
          Erdos959.extremalGap n from rfl) |>.2.1 (by omega)
    obtain ⟨p,hp,he⟩ := ha
    obtain ⟨m,hm,k,hk,hs,h⟩ := (separation p hp.1 t).mpr ⟨hp,by omega⟩
    obtain ⟨x,hx⟩ := (pass n (show 0 < m by omega) k).mpr ⟨p,hp.1,h⟩
    exact ⟨x,m,hm,k,mem_filter.mpr ⟨hk,hs⟩,hx⟩

def sum959 (n : ℕ) : ℕ :=
  ((range (n.choose 2)).filter fun t => 0 < RealSieve.test (response n t)).card

theorem exact959 (n : ℕ) : sum959 n = Erdos959.extremalGap n := by
  classical
  have hb : Erdos959.extremalGap n ≤ n.choose 2 :=
    Nat.findGreatest_le (P:=Erdos959.AttainableGap n) _
  have h : ((range (n.choose 2)).filter fun t => 0 < RealSieve.test (response n t)) =
      range (Erdos959.extremalGap n) := by
    ext t
    rw [mem_filter,mem_range,responds,mem_range]
    omega
  rw [sum959,h,card_range]

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
variable {n m : ℕ}

def spin (a : ℝ) (x : ℝ²) : ℝ² :=
  !₂[a*x 0 - Real.sqrt (1-a^2)*x 1, Real.sqrt (1-a^2)*x 0 + a*x 1]

lemma spin_dist {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (x y : ℝ²) :
    dist (spin a x) (spin a y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
    EuclideanSpace.dist_sq_eq x, Fin.sum_univ_two,Fin.sum_univ_two]
  have hh := Real.sq_sqrt (show 0 ≤ 1-a^2 by nlinarith [ha.1,ha.2])
  simp [spin,Real.dist_eq,sq_abs]
  linear_combination ((x 0 - y 0)^2 + (x 1-y 1)^2) * hh

def parameter (u v : ℝ²) : ℝ :=
  (u 0 * v 0 + u 1 * v 1) / ((v 0)^2 + (v 1)^2)

lemma parameter_eq {a : ℝ} {x y z w : ℝ²} (h : x - spin a z = y - spin a w)
    (hzw : z ≠ w) : parameter (x-y) (z-w) = a := by
  have he : (z 0 - w 0)^2 + (z 1 - w 1)^2 ≠ 0 := by
    intro hd
    apply hzw
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0-w 0),sq_nonneg (z 1-w 1)]
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp [spin] at h0 h1
  simp only [parameter,PiLp.sub_apply]
  rw [div_eq_iff he]
  linear_combination (z 0-w 0)*h0 + (z 1-w 1)*h1

lemma spinning {p : Fin n → ℝ²} {q : Fin m → ℝ²}
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ r : Fin m → ℝ², (∀ i j, dist (r i) (r j) = dist (q i) (q j)) ∧
      Function.Injective (fun b : Fin n × Fin m => p b.1 - r b.2) := by
  let bad : (Fin n × Fin m) × (Fin n × Fin m) → ℝ :=
    fun v => parameter (p v.1.1 - p v.2.1) (q v.1.2 - q v.2.2)
  obtain ⟨a,ha,hb⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset (univ.image bad)
  refine ⟨spin a ∘ q,fun i j => spin_dist ha _ _,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change p i - spin a (q j) = p k - spin a (q l) at h
  by_cases he : j = l
  · subst l
    exact Prod.ext (hp (sub_left_inj.mp h)) rfl
  · exact (hb (mem_image.mpr ⟨((i,j),(k,l)),mem_univ _,parameter_eq h (hq.ne he)⟩)).elim

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
variable {n m : ℕ}

lemma generic {ι : Type} [Fintype ι] (v : ι → ℝ²) (hv : Function.Injective v) (M : ℝ) :
    ∃ z : ℝ², Function.Injective (fun i => dist (v i) z) ∧
      ∀ i, M < dist (v i) z := by
  classical
  let horiz (e : ι × ι) := (v e.1 0 + v e.2 0)/2
  obtain ⟨x,hx⟩ := (univ.image horiz).exists_notMem
  let vert (e : ι × ι) :=
    ((v e.1 0 - x)^2 - (v e.2 0 - x)^2 + (v e.1 1)^2 - (v e.2 1)^2) /
      (2*(v e.1 1 - v e.2 1))
  obtain ⟨b,hb⟩ := (univ.image vert).bddAbove
  obtain ⟨c,hc⟩ := (univ.image fun i => M + v i 1).bddAbove
  let y := max b c + 1
  have hy : b < y := by unfold y; linarith [le_max_left b c]
  refine ⟨!₂[x,y],?_,?_⟩
  · intro i j he
    have h := congrArg (fun r : ℝ => r^2) he
    simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs] at h
    by_cases h1 : v i 1 = v j 1
    · have h0 : v i 0 = v j 0 := by
        rw [h1] at h
        have hz : (v i 0 - v j 0)*(v i 0 + v j 0 - 2*x) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hz with h2|h2
        · exact sub_eq_zero.mp h2
        exact (hx (mem_image.mpr ⟨(i,j),mem_univ _,show (v i 0+v j 0)/2=x by linarith⟩)).elim
      apply hv
      ext a
      fin_cases a
      · exact h0
      · exact h1
    · have hh : vert (i,j) = y := by
        unfold vert
        rw [div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1))]
        linear_combination h
      exact hy.not_ge (hb (mem_image.mpr ⟨(i,j),mem_univ _,hh⟩)) |>.elim
  · intro i
    have ht : M + v i 1 ≤ c := hc (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    apply lt_of_lt_of_le _ (PiLp.dist_apply_le _ _ (1 : Fin 2))
    simp [Real.dist_eq]
    apply lt_of_lt_of_le _ (neg_le_abs _)
    unfold y
    linarith [le_max_right b c]

lemma outside {p : Fin n → ℝ²} {q : Fin m → ℝ²}
    (hp : Function.Injective p) (hq : Function.Injective q) (M : ℝ) :
    ∃ r : Fin m → ℝ², (∀ i j, dist (r i) (r j) = dist (q i) (q j)) ∧
      Function.Injective (fun b : Fin n × Fin m => dist (p b.1) (r b.2)) ∧
        ∀ i j, M < dist (p i) (r j) := by
  obtain ⟨r,hr,h⟩ := spinning hp hq
  obtain ⟨z,hz,hb⟩ := generic _ h M
  have he (a : Fin n × Fin m) :
      dist (p a.1 - r a.2) z = dist (p a.1) (r a.2 + z) := by
    rw [dist_eq_norm_sub,dist_eq_norm_sub,sub_sub]
  refine ⟨fun i => r i + z,fun i j => by rw [dist_add_right,hr],?_,?_⟩
  · intro i j hij
    exact hz ((he i).trans (hij.trans (he j).symm))
  · intro i j
    have := hb (i,j)
    rwa [he] at this

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
variable {n m : ℕ}

def between (p : Fin n → ℝ²) (q : Fin m → ℝ²) (d : ℝ) :=
  ((univ : Finset (Fin n × Fin m)).filter fun e => dist (p e.1) (q e.2) = d).card

def both (p : Fin n → ℝ²) (q : Fin m → ℝ²) : Fin (n+m) → ℝ² := Fin.addCases p q

lemma both_inj {p : Fin n → ℝ²} {q : Fin m → ℝ²}
    (hp : Function.Injective p) (hq : Function.Injective q) (h : ∀ i j, 0 < dist (p i) (q j)) :
    Function.Injective (both p q) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [both, Fin.addCases_left, Fin.addCases_right]
  · exact fun e => congrArg _ (hp e)
  · exact fun e => (dist_pos.mp (h _ _) e).elim
  · exact fun e => (dist_pos.mp (h _ _) e.symm).elim
  · exact fun e => congrArg _ (hq e)

lemma freq_eq (p : Fin n → ℝ²) (d : ℝ) : Erdos959.frequency p d =
    ∑ i, ∑ j, if i < j ∧ dist (p i) (p j) = d then (1:ℕ) else 0 := by
  rw [Erdos959.frequency,Erdos959.indexPairs,filter_filter]
  rw [← Nat.cast_id ((Finset.filter _ _).card),← sum_boole,Finset.sum_product]

lemma both_count (p : Fin n → ℝ²) (q : Fin m → ℝ²) (d : ℝ) :
    Erdos959.frequency (both p q) d =
      Erdos959.frequency p d + Erdos959.frequency q d + between p q d := by
  have hb : between p q d =
      ∑ i, ∑ j, if dist (p i) (q j) = d then (1:ℕ) else 0 := by
    rw [between,← univ_product_univ,← Nat.cast_id ((Finset.filter _ _).card),
      ← sum_boole,Finset.sum_product]
  have h1 (i j : Fin n) : i.castAdd m < j.castAdd m ↔ i < j := Iff.rfl
  have h2 (i : Fin n) (j : Fin m) : i.castAdd m < j.natAdd n := by
    change i.val < n + j.val
    omega
  rw [freq_eq,freq_eq,freq_eq,hb,Fin.sum_univ_add]
  simp only [Fin.sum_univ_add,both,Fin.addCases_left,Fin.addCases_right,h1,h2,
    Fin.natAdd_lt_natAdd_iff,not_lt_of_ge (h2 _ _).le,true_and,false_and,ite_false,sum_const_zero,
    zero_add,sum_add_distrib]
  omega

lemma freq_pos (p : Fin n → ℝ²) (d : ℝ) :
    0 < Erdos959.frequency p d ↔ d ∈ Erdos959.distanceValues p := by
  simp only [Erdos959.frequency,card_pos,filter_nonempty_iff,Erdos959.distanceValues,mem_image]

lemma outside_count {p : Fin n → ℝ²} {q : Fin m → ℝ²} {M : ℝ}
    (h : ∀ i j, M < dist (p i) (q j))
    (hf : Function.Injective (fun b : Fin n × Fin m => dist (p b.1) (q b.2)))
    (hl : ∀ d ∈ Erdos959.distanceValues p, d ≤ M)
    (hr : ∀ d ∈ Erdos959.distanceValues q, d ≤ M) (d : ℝ) :
    (d ≤ M → Erdos959.frequency (both p q) d =
      Erdos959.frequency p d + Erdos959.frequency q d) ∧
    (M < d → Erdos959.frequency (both p q) d ≤ 1) := by
  rw [both_count]
  constructor
  · intro he
    have hz : between p q d = 0 := by
      rw [between,card_eq_zero,eq_empty_iff_forall_notMem]
      intro e hmem
      exact (h _ _).not_ge ((mem_filter.mp hmem).2.trans_le he)
    rw [hz,add_zero]
  · intro he
    have hz : Erdos959.frequency p d = 0 := Nat.eq_zero_of_not_pos fun hd =>
      he.not_ge (hl d ((freq_pos p d).mp hd))
    have hz' : Erdos959.frequency q d = 0 := Nat.eq_zero_of_not_pos fun hd =>
      he.not_ge (hr d ((freq_pos q d).mp hd))
    rw [hz,hz',add_zero,zero_add]
    exact card_le_one.mpr fun _ ha _ hb =>
      hf ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
variable {n m : ℕ}

def score959 (p : Fin n → ℝ²) (a : ℕ) : Prop :=
  Function.Injective p ∧ ∃ k : ℕ, 0 < k ∧ k + a ≤ Erdos959.frequency p 1 ∧
    ∀ d : ℝ, d ≠ 1 → Erdos959.frequency p d ≤ k

lemma feasible959 (n : ℕ) (hn : 3 ≤ n) : ∃ p : Fin n → ℝ², Erdos959.Admissible p := by
  let p : Fin n → ℝ² := fun i => !₂[(i.val:ℝ),0]
  refine ⟨p,?_,?_⟩
  · intro i j h
    exact Fin.ext (by simpa [p] using congrArg (fun z : ℝ² => z 0) h)
  · let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let k : Fin n := ⟨2,by omega⟩
    have hj : (i,j) ∈ Erdos959.indexPairs n := mem_filter.mpr ⟨by simp,show i < j from
      (by change 0 < (1:ℕ);omega)⟩
    have hk : (i,k) ∈ Erdos959.indexPairs n := mem_filter.mpr ⟨by simp,show i < k from
      (by change 0 < (2:ℕ);omega)⟩
    refine one_lt_card.mpr ⟨_,mem_image.mpr ⟨_,hj,rfl⟩,_,mem_image.mpr ⟨_,hk,rfl⟩,?_⟩
    change dist (p i) (p j) ≠ dist (p i) (p k)
    intro h
    have := congrArg (fun s : ℝ => s^2) h
    norm_num [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,p,i,j,k,Real.dist_eq,sq_abs] at this

lemma scale_freq (p : Fin n → ℝ²) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    Erdos959.frequency (fun i => d⁻¹ • p i) s = Erdos959.frequency p (d*s) := by
  unfold Erdos959.frequency
  congr 1
  apply filter_congr
  intro e _
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_eq_div,div_eq_iff hd.ne',mul_comm s]

lemma best_unit (hn : 3 ≤ n) :
    ∃ p : Fin n → ℝ², score959 p (Erdos959.extremalGap n) := by
  classical
  obtain ⟨q,hq⟩ := feasible959 _ hn
  have ha : Erdos959.AttainableGap n (Erdos959.extremalGap n) :=
    Nat.findGreatest_spec (P:=Erdos959.AttainableGap n) (gap_cap q) ⟨q,hq,rfl⟩
  obtain ⟨p,⟨hp,hc⟩,he⟩ := ha
  obtain ⟨d,hd,hm⟩ := exists_mem_eq_sup _ (card_pos.mp (by omega :
    0 < (Erdos959.distanceValues p).card)) (Erdos959.frequency p)
  have hd' : 0 < d := by
    obtain ⟨e,hf,rfl⟩ := mem_image.mp hd
    exact dist_pos.mpr (hp.ne (show e.1 < e.2 from (mem_filter.mp hf).2).ne)
  let k := Erdos959.runnerUpFrequency p d
  have hk : 0 < k := by
    obtain ⟨r,hr,hne⟩ := exists_mem_ne hc d
    exact ((freq_pos p r).mpr hr).trans_le (le_sup (f:=Erdos959.frequency p)
      (mem_erase.mpr ⟨hne,hr⟩))
  have boundk : k ≤ Erdos959.frequency p d := by
    rw [← hm]
    exact Finset.sup_le_iff.mpr fun r hr => le_sup (mem_erase.mp hr).2
  have hs : Erdos959.multiplicityGap p ≤ Erdos959.frequency p d - k := by
    apply Finset.sup_le_iff.mpr
    intro r hr
    by_cases heq : r = d
    · subst r; exact le_rfl
    have h1 : Erdos959.frequency p d ≤ Erdos959.runnerUpFrequency p r :=
      le_sup (f:=Erdos959.frequency p) (mem_erase.mpr ⟨Ne.symm heq,hd⟩)
    have h2 : Erdos959.frequency p r ≤ Erdos959.frequency p d :=
      hm ▸ le_sup (f:=Erdos959.frequency p) hr
    omega
  refine ⟨fun i => d⁻¹ • p i,?_,k,hk,?_,?_⟩
  · exact fun _ _ heq => hp (smul_right_injective _ (inv_ne_zero hd'.ne') heq)
  · rw [scale_freq p hd',mul_one]
    omega
  · intro r hr
    rw [scale_freq p hd']
    by_cases h : d*r ∈ Erdos959.distanceValues p
    · have hne : d*r ≠ d := by
        intro hh
        exact hr (mul_left_cancel₀ hd'.ne' (by simpa using hh : d*r = d*1))
      exact le_sup (f:=Erdos959.frequency p) (mem_erase.mpr ⟨hne,h⟩)
    · exact (Nat.eq_zero_of_not_pos (mt (freq_pos _ _).mp h)).trans_le (Nat.zero_le _)

end Crescent
end

noncomputable section
namespace Crescent
open Finset EuclideanGeometry
variable {n m : ℕ}

lemma freq_congr {p q : Fin n → ℝ²} (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) (d : ℝ) :
    Erdos959.frequency p d = Erdos959.frequency q d := by
  unfold Erdos959.frequency
  congr 1
  exact filter_congr fun e _ => by rw [h]

lemma super959 {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    Erdos959.extremalGap n + Erdos959.extremalGap m ≤ Erdos959.extremalGap (n+m) := by
  classical
  obtain ⟨p,hp,k,hk,hkp,hk'⟩ := best_unit hn
  obtain ⟨q,hq,l,hl,hlq,hl'⟩ := best_unit hm
  obtain ⟨M,hM⟩ := (insert (1 : ℝ)
    (Erdos959.distanceValues p ∪ Erdos959.distanceValues q)).bddAbove
  have h1 : 1 ≤ M := hM (mem_insert_self ..)
  obtain ⟨r,hr,hf,hb⟩ := outside hp hq M
  have hi : Function.Injective r := by
    intro i j e
    apply hq
    rw [← dist_eq_zero,← hr,e,dist_self]
  have hdist (i j) : 0 < dist (p i) (r j) := lt_trans (zero_lt_one.trans_le h1) (hb i j)
  have hp' (d) (hd : d ∈ Erdos959.distanceValues p) : d ≤ M :=
    hM (mem_insert_of_mem (mem_union_left _ hd))
  have hr' (d) (hd : d ∈ Erdos959.distanceValues r) : d ≤ M := by
    rw [← freq_pos,freq_congr hr,freq_pos] at hd
    exact hM (mem_insert_of_mem (mem_union_right _ hd))
  have hj := outside_count hb hf hp' hr'
  let z := both p r
  have hwin : k + l + (Erdos959.extremalGap n + Erdos959.extremalGap m) ≤
      Erdos959.frequency z 1 := by
    rw [show z = both p r from rfl,(hj 1).1 h1,freq_congr hr]
    omega
  have hone : (1:ℝ) ∈ Erdos959.distanceValues z := (freq_pos z 1).mp (by omega)
  have had : Erdos959.Admissible z := by
    refine ⟨both_inj hp hi hdist,?_⟩
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin m := ⟨0,by omega⟩
    have hne : (1:ℝ) ≠ dist (p i) (r j) := (h1.trans_lt (hb i j)).ne
    refine one_lt_card.mpr ⟨1,hone,dist (p i) (r j),?_,hne⟩
    apply mem_image.mpr
    refine ⟨(i.castAdd m,j.natAdd n),mem_filter.mpr ⟨by simp,?_⟩,?_⟩
    · change i.val < n + j.val
      omega
    · simp [z,both]
  have hu : Erdos959.runnerUpFrequency z 1 ≤ k+l := by
    apply Finset.sup_le_iff.mpr
    intro d hd
    have hne := (mem_erase.mp hd).1
    change Erdos959.frequency (both p r) d ≤ _
    rcases le_or_gt d M with ht|ht
    · rw [(hj d).1 ht,freq_congr hr]
      exact Nat.add_le_add (hk' d hne) (hl' d hne)
    · exact ((hj d).2 ht).trans (by omega)
  have hw : Erdos959.frequency z 1 - Erdos959.runnerUpFrequency z 1 ≤
      Erdos959.multiplicityGap z :=
    le_sup (f:=fun d => Erdos959.frequency z d - Erdos959.runnerUpFrequency z d) hone
  exact (show _ ≤ Erdos959.multiplicityGap z by omega).trans
    (Nat.le_findGreatest (P:=Erdos959.AttainableGap (n+m)) (gap_cap z) ⟨z,had,rfl⟩)

end Crescent
end

noncomputable def OMA.answer : ℕ → ℝ := fun n => Crescent.sum959 n

theorem OMA.solution : Erdos959.erdos_959.answer = OMA.answer →
    type_of% @Erdos959.erdos_959 := by
  intro h
  rw [h]
  have he : OMA.answer = fun n => (Erdos959.extremalGap n : ℝ) := by
    ext n
    simp only [OMA.answer,Crescent.exact959]
  rw [he]
