import FormalConjectures.ErdosProblems.«503»
import Mathlib

/-!
# The maximum cardinality of an isosceles set

For each k = 1,...,binom(n+2,2), form a polynomial in kn+1 variables.
Sum the squares of the Vandermonde products of the three squared side
lengths over all ordered triples. Add the square of z times the product
of all ordered off-diagonal squared distances minus one, with z the last
variable. The answer is the greatest k passing the explicit arithmetic
test below. The upper cutoff is the Blokhuis bound.

This gives a uniform finite formula. It does not claim an improved
asymptotic or the numerical resolution of any particular unknown case.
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22b1775664026d9b8c9d15f6f9f2939ad3216bf0/proofs/Erdos503.erdos_503.variants.upper_bound.lean (via LTS Wiki)
/-
Blokhuis bound: a signed weight on a finite isosceles set killed by all quadratic moments
vanishes (distance polynomial for two distances; otherwise a Gallai block, projected onto
its affine span, which fixes the block and collapses its complement to one point), so the
moment map into functions on unordered pairs of affine basis functions is injective.
The whole argument, all lemmas (trace_zero, two_dist, chain/Gallai lemmas, independent,
bound) and the final reduction are reused from the incumbent proof; this version only
streamlines it: trace_zero takes an affine map, the bound uses linear independence via
Fintype.linearIndependent_iff, and several steps are merged into single simp calls.
-/

namespace Blokhuis

open Module Finset EuclideanGeometry AffineSubspace
open scoped RealInnerProductSpace

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Moment (s : Finset ι) (p : ι → E) (w : ι → ℝ) :=
  ∀ f g : E →ᵃ[ℝ] ℝ, ∑ i ∈ s, w i * (f (p i) * g (p i)) = 0

private lemma trace_zero {s : Finset ι} {p : ι → E} {w : ι → ℝ} (h : Moment s p w)
    (φ : E →ᵃ[ℝ] E) : ∑ i ∈ s, w i * ‖φ (p i)‖ ^ 2 = 0 := by
  let e := stdOrthonormalBasis ℝ E
  have parseval i := (e.sum_inner_mul_inner (φ (p i)) (φ (p i))).symm
  simp_rw [← real_inner_self_eq_norm_sq, parseval, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun k _ ↦ by
    let v := (innerSL ℝ (e k)).toLinearMap.toAffineMap.comp φ
    simpa [v, real_inner_comm (e k)] using h v v

private lemma two_dist {s : Finset ι} {p : ι → E} {w : ι → ℝ} (hw : Moment s p w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) :
    ∀ i ∈ s, w i = 0 := by
  classical
  let u i := ‖p i‖ ^ 2
  let h i j := ⟪p i, p j⟫
  let one := AffineMap.const ℝ E (1 : ℝ)
  let dot i := (innerSL ℝ (p i)).toLinearMap.toAffineMap
  have mass : ∑ i ∈ s, w i = 0 := by simpa [one] using hw one one
  have lin i : ∑ j ∈ s, w j * h i j = 0 := by simpa [one, dot, h] using hw one (dot i)
  have quad i : ∑ j ∈ s, w j * (h i j) ^ 2 = 0 := by simpa [dot, h, sq] using hw (dot i) (dot i)
  let H i j := (u i) ^ 2 - (a ^ 2 + b ^ 2) * u i + a ^ 2 * b ^ 2 / 2 + u i * u j +
      (a ^ 2 + b ^ 2 - 4 * u i) * h i j + 2 * (h i j) ^ 2
  have rows i : ∑ j ∈ s, w j * H i j = 0 := by
    simp only [H, mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (w _), ← mul_sum,
      mass, show ∑ j ∈ s, w j * u j = 0 from trace_zero hw (.id ℝ E), lin, quad, zero_mul, mul_zero, add_zero]
  have diag i (hi : i ∈ s) j (hj : j ∈ s) :
      H i j + H j i = if i = j then a ^ 2 * b ^ 2 else 0 := by
    rw [show H i j + H j i = (dist (p i) (p j) ^ 2 - a ^ 2) * (dist (p i) (p j) ^ 2 - b ^ 2) by
      simp only [H, h, real_inner_comm (p j) (p i), dist_eq_norm, norm_sub_sq_real, u]; ring]
    split_ifs with hij
    · simp [hij]
    · rcases hd i hi j hj hij with d | d <;> simp [d]
  have transpose : ∑ i ∈ s, ∑ j ∈ s, w i * (w j * H j i) = 0 := by
    rw [sum_comm]
    simp_rw [mul_left_comm (w _) (w _), ← mul_sum, rows, mul_zero, sum_const_zero]
  have hz : ∑ i ∈ s, w i ^ 2 * (a ^ 2 * b ^ 2) = 0 := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, w i * (w j * (H i j + H j i)) := by
        simp +contextual [diag, mul_ite, sq, mul_assoc]
      _ = 0 := by
        simp only [mul_add, sum_add_distrib, transpose, add_zero]
        simp_rw [← mul_sum, rows, mul_zero, sum_const_zero]
  exact fun i hi ↦ by
    simpa [ha.ne', hb.ne'] using (sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).1 hz i hi

section Colors

variable {f : ι → ι → ℝ} {s : Finset ι} {c : ℝ} {x y z v : ι}

private abbrev Chain (f : ι → ι → ℝ) (s : Finset ι) (c : ℝ) :=
  Relation.ReflTransGen fun x y ↦ x ∈ s ∧ y ∈ s ∧ f x y = c

private abbrev Spans (f : ι → ι → ℝ) (s : Finset ι) (c : ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, Chain f s c x y

variable (hs : ∀ i j, f i j = f j i)
variable (ht : ∀ i j k, f i j = f j k ∨ f j k = f k i ∨ f k i = f i j)

include hs in
private theorem chain_rev (h : Chain f s c x y) : Chain f s c y x := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.head ⟨e.2.1, e.1, (hs ..).trans e.2.2⟩

include hs ht in
private theorem chain_color (hz : z ∈ s) (h : Chain f s c x y) (sep : ¬ Chain f s c x z) :
    f x z = f y z := by
  induction h with
  | refl => rfl
  | @tail i j hi e ih =>
    have : f i z ≠ c := fun he ↦ sep (hi.tail ⟨e.1, hz, he⟩)
    have : f j z ≠ c := fun he ↦ sep ((hi.tail e).tail ⟨e.2.1, hz, he⟩)
    grind only [ht i j z, hs z i, e.2.2]

variable [DecidableEq ι]

private theorem touches (hv : v ∉ s) (hx : x ∈ s) (h : Spans f (insert v s) c) :
    ∃ u ∈ s, f v u = c ∧ Chain f s c u x := by
  have path := h v (by simp) x (by simp [hx])
  induction path with
  | refl => contradiction
  | @tail i j _ e ih =>
    rcases mem_insert.mp e.1 with rfl | hi
    · exact ⟨j, hx, e.2.2, .refl⟩
    · obtain ⟨u, hu, he, p⟩ := ih hi
      exact ⟨u, hu, he, p.tail ⟨hi, hx, e.2.2⟩⟩

include hs ht in
private theorem keep_color (hv : v ∉ s) (hc : Spans f (insert v s) c) (hx : x ∈ s) (hy : y ∈ s)
    (cols : f v x ≠ c ∧ f v y ≠ c ∧ f v x ≠ f v y) : Spans f s c := by
  have rev {i j} (p : Chain f s c i j) := chain_rev hs p
  have cross {i j} (hi : i ∈ s) (hj : j ∈ s) (sep : ¬ Chain f s c j i) :
      f v i = c ∨ f v i = f j i := by
    obtain ⟨u, hu, he, p⟩ := touches hv hj hc
    have far : ¬ Chain f s c u i := fun q ↦ sep ((rev p).trans q)
    have := chain_color hs ht hi p far
    have : f u i ≠ c := fun e ↦ far (.single ⟨hu, hi, e⟩)
    grind only [ht v u i, hs i v]
  have xy : Chain f s c x y := by
    by_contra h
    grind only [cross hy hx h, cross hx hy (mt rev h), hs x y]
  have all (i) (hi : i ∈ s) : Chain f s c x i := by
    by_contra h
    have := cross hy hi (fun p ↦ h (xy.trans (rev p)))
    grind only [cross hx hi (mt rev h), chain_color hs ht hi xy h, hs i x, hs i y]
  exact fun i hi j hj ↦ (rev (all i hi)).trans (all j hj)

include hs ht in
private theorem no_three {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (sz : 1 < #s) :
    ¬ (Spans f s a ∧ Spans f s b ∧ Spans f s c) := by
  induction s using Finset.induction_on with
  | empty => simp at sz
  | @insert v s hv ih =>
    rintro ⟨ha, hb, hc⟩
    obtain ⟨w, hw⟩ := card_pos.mp (by simpa [hv] using sz)
    obtain ⟨x, hx, ex, _⟩ := touches hv hw ha
    obtain ⟨y, hy, ey, _⟩ := touches hv hw hb
    obtain ⟨z, hz, ez, _⟩ := touches hv hw hc
    apply ih (one_lt_card.mpr ⟨x, hx, y, hy, by grind only⟩)
    exact ⟨keep_color hs ht hv ha hy hz (by grind only), keep_color hs ht hv hb hx hz (by grind only),
      keep_color hs ht hv hc hx hy (by grind only)⟩

variable (f) in
include hs ht in
private theorem gallai (pos : ∀ i j, i ≠ j → 0 < f i j) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = a ∨ f i j = b) ∨
    ∃ B : Finset ι, (∃ i ∈ B, ∃ j ∈ B, i ≠ j) ∧ B ⊂ s ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ s, k ∉ B → f i k = f j k := by
  classical
  by_contra! h
  have conn (x) (hx : x ∈ s) (y) (hy : y ∈ s) (ne : x ≠ y) : Spans f s (f x y) := by
    let B := s.filter (Chain f s (f x y) x)
    have mem {i} (hi : i ∈ s) : i ∈ B ↔ Chain f s (f x y) x i := by simp [B, hi]
    by_cases full : B = s
    · have all i (hi : i ∈ s) := (mem hi).1 (full.symm ▸ hi)
      exact fun i hi j hj ↦ (chain_rev hs (all i hi)).trans (all j hj)
    obtain ⟨i, hi, j, hj, k, hk, hkB, H⟩ := h.2 B ⟨x, (mem hx).2 .refl, y, (mem hy).2 (.single ⟨hx, hy, rfl⟩), ne⟩
      (ssubset_of_subset_of_ne (filter_subset ..) full)
    have col u (hu : u ∈ B) := chain_color hs ht hk (mem_filter.mp hu).2 (mt (mem hk).2 hkB)
    exact (H ((col i hi).symm.trans (col j hj))).elim
  obtain ⟨x, hx, y, hy, hxy, _, _⟩ := h.1 1 1 one_pos one_pos
  have ha := pos x y hxy
  obtain ⟨z, hz, w, hw, hzw, h₁, _⟩ := h.1 _ _ ha ha
  obtain ⟨u, hu, t, ht', hut, h₂, h₃⟩ := h.1 _ _ ha (pos z w hzw)
  exact no_three hs ht h₁.symm h₃.symm h₂.symm (one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩)
    ⟨conn x hx y hy hxy, conn z hz w hw hzw, conn u hu t ht' hut⟩

end Colors

private theorem independent (s : Finset ι) (p : ι → E) (hp : Function.Injective p)
    (ht : ∀ i j k, IsIsosceles (p i) (p j) (p k)) (w : ι → ℝ) (hw : Moment s p w) :
    ∀ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases gallai (s := s) (fun i j ↦ dist (p i) (p j)) (fun _ _ ↦ dist_comm ..) ht
      (fun _ _ h ↦ dist_pos.mpr (hp.ne h)) with ⟨a, b, ha, hb, hd⟩ | ⟨B, hsize, hsub, cross⟩
  · exact two_dist hw ha hb hd
  obtain ⟨i, hi, j, hj, hij⟩ := hsize
  obtain ⟨o, ho, hout⟩ := exists_of_ssubset hsub
  let S := affineSpan ℝ (p '' B)
  have mem {k} (hk : k ∈ B) : p k ∈ S := mem_affineSpan _ ⟨k, hk, rfl⟩
  let : Nonempty S := ⟨⟨p i, mem hi⟩⟩
  let q := S.subtype.comp (orthogonalProjection S).toAffineMap
  let c := q (p o)
  have fixed k (hk : k ∈ B) : q (p k) = p k := orthogonalProjection_eq_self_iff.mpr (mem hk)
  have collapse k (hk : k ∈ s \ B) : q (p k) = c := by
    rw [mem_sdiff] at hk
    apply congrArg Subtype.val
    apply orthogonalProjection_eq_orthogonalProjection_iff_vsub_mem.mpr
    rw [show S.direction = _ from direction_affineSpan .., vectorSpan_def, Submodule.mem_orthogonal']
    suffices h : Submodule.span ℝ (p '' B -ᵥ p '' B) ≤
        (innerSL ℝ (p k - p o)).ker from fun _ hx ↦ h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact inner_vsub_vsub_of_dist_eq_of_dist_eq (cross b hb a ha o ho hout)
      (cross b hb a ha k hk.1 hk.2)
  have radius k (hk : k ∈ B) : dist (p k) c = dist (p i) c :=
    (dist_eq_iff_dist_orthogonalProjection_eq (p o) (mem hk) (mem hi)).mp (cross k hk i hi o ho hout)
  have nonzero : dist (p i) c ≠ 0 := fun h ↦
    hij (hp ((dist_eq_zero.1 h).trans (dist_eq_zero.1 ((radius j hj).trans h)).symm))
  have massB : ∑ k ∈ B, w k = 0 := by
    simpa +contextual [← sum_sdiff hsub.subset, collapse, fixed, ← dist_eq_norm, radius, ← sum_mul,
      nonzero] using trace_zero hw (q - .const ℝ E c)
  have massOut : ∑ k ∈ s \ B, w k = 0 := by
    simpa [← sum_sdiff hsub.subset, massB] using hw (.const ℝ E 1) (.const ℝ E 1)
  have block := ih B hsub (show Moment B p w from fun f g ↦ by
    simpa +contextual [← sum_sdiff hsub.subset, collapse, fixed, ← sum_mul, massOut] using
      hw (f.comp q) (g.comp q))
  have rest := ih _ (sdiff_ssubset hsub.subset ⟨i, hi⟩) (show Moment (s \ B) p w from fun f g ↦ by
 simpa +contextual [← sum_sdiff hsub.subset, block] using hw f g)
  exact fun k hk ↦ if h : k ∈ B then block k h else rest k (mem_sdiff.2 ⟨hk, h⟩)

lemma bound [Fintype ι] (p : ι → E) (hp : Function.Injective p)
    (ht : ∀ i j k, IsIsosceles (p i) (p j) (p k)) :
    Fintype.card ι ≤ (finrank ℝ E + 2).choose 2 := by
  classical
  let A := E →ᵃ[ℝ] ℝ
  let e := finBasis ℝ A
  have : LinearIndependent ℝ fun i (t : Sym2 (Fin (finrank ℝ A))) ↦
      Sym2.lift ⟨fun k l ↦ e k (p i) * e l (p i), fun _ _ ↦ mul_comm ..⟩ t := by
    refine Fintype.linearIndependent_iff.2 fun w hw ↦ ?_
    suffices h : Moment univ p w from fun i ↦ independent univ p hp ht w h i (mem_univ _)
    let ev (x : E) : A →ₗ[ℝ] ℝ := ⟨⟨fun f ↦ f x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let Q := ∑ i, w i • LinearMap.BilinForm.linMulLin (ev (p i)) (ev (p i))
    have zero : Q = 0 := by
      apply LinearMap.BilinForm.ext_basis e
      intro k l
      simpa [Q, ev, mul_comm] using congrFun hw s(k,l)
    intro f g
    simpa [Q, ev] using LinearMap.congr_fun (LinearMap.congr_fun zero f) g
  simpa [A, Sym2.card, AffineMap.finrank_eq] using this.fintype_card_le_finrank

end Blokhuis
noncomputable section
namespace Shapes
open Finset MvPolynomial RealSieve EuclideanGeometry
open scoped EuclideanGeometry

abbrev Vars (n k : ℕ) := Option (Fin k ×ₗ Fin n)

local instance order503 (n k : ℕ) : LinearOrder (Vars n k) := inferInstanceAs (LinearOrder (WithBot (Fin k ×ₗ Fin n)))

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

def triangle (n : ℕ) (t : Fin k × Fin k × Fin k) : RealSieve.Poly (Vars n k) :=
  let a := d2 n t.1 t.2.1
  let b := d2 n t.2.1 t.2.2
  let c := d2 n t.2.2 t.1
  (a-b)*(b-c)*(c-a)

lemma tri_zero (x : Vars n k → ℝ) (i j l : Fin k) :
    aeval x (triangle n (i,j,l)) = 0 ↔ IsIsosceles (pts x i) (pts x j) (pts x l) := by
  simp only [triangle,map_mul,map_sub,d2_eval,mul_eq_zero,sub_eq_zero,
    sq_eq_sq₀ dist_nonneg dist_nonneg, IsIsosceles,or_assoc]

def energy (n k : ℕ) : RealSieve.Poly (Vars n k) :=
  (X none * sep n k - 1)^2 +
    ∑ t : Fin k × Fin k × Fin k, triangle n t ^ 2

lemma energy_eval (x : Vars n k → ℝ) : aeval x (energy n k) =
    (x none * injectivity (pts x) - 1)^2 +
      ∑ t : Fin k × Fin k × Fin k, (aeval x (triangle n t))^2 := by
  simp only [energy,map_add,map_pow,map_sub,map_mul,map_one,aeval_X,sep_eval,map_sum]

lemma enn (n k : ℕ) (x : Vars n k → ℝ) : 0 ≤ aeval x (energy n k) := by
  rw [energy_eval]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma encode (n k : ℕ) : 0 < test (energy n k) ↔
    ∃ p : Fin k → ℝ^n, Function.Injective p ∧ ∀ i j l, IsIsosceles (p i) (p j) (p l) := by
  rw [feasible _ (enn n k)]
  constructor
  · rintro ⟨x,hx⟩
    rw [energy_eval] at hx
    have hz : ∀ t : Fin k × Fin k × Fin k, (aeval x (triangle n t))^2 = 0 := by
      have hs : (∑ t : Fin k × Fin k × Fin k, (aeval x (triangle n t))^2) = 0 :=
        le_antisymm (by linarith [sq_nonneg (x none * injectivity (pts x) - 1)])
          (sum_nonneg fun _ _ => sq_nonneg _)
      exact fun t => (sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hs t (mem_univ _)
    refine ⟨pts x,(sep_ne _).mp ?_,fun i j l => (tri_zero x i j l).mp ?_⟩
    · intro h
      rw [sum_eq_zero (fun t _ => hz t),h] at hx
      norm_num at hx
    · exact sq_eq_zero_iff.mp (hz (i,j,l))
  · rintro ⟨p,hp,ht⟩
    let x : Vars n k → ℝ := fun v => match v with
      | none => (injectivity p)⁻¹
      | some a => p (ofLex a).1 (ofLex a).2
    have he : pts x = p := by ext i j; rfl
    refine ⟨x,?_⟩
    rw [energy_eval,he,show x none = (injectivity p)⁻¹ from rfl,
      inv_mul_cancel₀ ((sep_ne p).mpr hp),sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
    apply sum_eq_zero
    rintro ⟨i,j,l⟩ _
    rw [sq_eq_zero_iff,tri_zero,he]
    exact ht i j l


def sizes (n : ℕ) := (Icc 1 ((n+2).choose 2)).filter fun k => 0 < test (energy n k)

def best (n : ℕ) := (sizes n).sup id

lemma admissible {n : ℕ} (A : Set (ℝ^n)) (hA : A.IsIsosceles) (h : A.Finite) :
    A.ncard ∈ sizes n := by
  let := h.fintype
  have ht (i j k : A) : IsIsosceles i.val j.val k.val := by
    have := hA.2 i.2 j.2 k.2
    unfold IsIsosceles at *
    grind only [dist_comm]
  have hc : Fintype.card A = A.ncard := by simp
  have hp := hA.1
  have hl : 0 < Fintype.card A := Fintype.card_pos_iff.mpr hp
  have hu := Blokhuis.bound (Subtype.val : A → _) Subtype.val_injective ht
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,(encode _ _).mpr ?_⟩
  · simpa [hc] using hu
  · exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i j k => ht _ _ _⟩

lemma exact_size (n : ℕ) :
    IsGreatest {(A.ncard) | (A : Set (ℝ^n)) (_ : A.IsIsosceles)} (best n) := by
  have hsing : ({0} : Set (ℝ^n)).IsIsosceles := by
    refine ⟨⟨⟨0,rfl⟩⟩,?_⟩
    intro i hi j hj k hk
    simp only [Set.mem_singleton_iff] at hi hj hk
    subst i j k
    simp [IsIsosceles]
  have hne : (sizes n).Nonempty := ⟨_,admissible _ hsing (Set.finite_singleton _)⟩
  constructor
  · obtain ⟨k,hk,he⟩ := exists_mem_eq_sup _ hne id
    obtain ⟨hlo,ht⟩ := mem_filter.mp hk
    obtain ⟨p,hp,htri⟩ := (encode n k).mp ht
    have hpos := (mem_Icc.mp hlo).1
    refine ⟨Set.range p,⟨⟨⟨_,⟨⟨0,hpos⟩,rfl⟩⟩⟩,?_⟩,?_⟩
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨l,rfl⟩
      exact fun _ _ _ => htri i j l
    · simp [Set.ncard_range_of_injective hp,best,he]
  · rintro m ⟨A,hA,rfl⟩
    by_cases h : A.Finite
    · exact le_sup (f:=id) (admissible A hA h)
    · simp [Set.Infinite.ncard h]
end Shapes
end

noncomputable def OMA.answer : ℕ → ℕ := Shapes.best

theorem OMA.solution : Erdos503.erdos_503.answer = OMA.answer →
    type_of% @Erdos503.erdos_503 := by
  intro ha n
  rw [ha]
  exact Shapes.exact_size n
