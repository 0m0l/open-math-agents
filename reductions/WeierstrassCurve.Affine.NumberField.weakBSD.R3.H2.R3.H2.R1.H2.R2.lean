import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic L-series descent by a mixed Dirichlet convolution

Write A(s) and D(s) for a curve and its quadratic twist. On the half-plane of
absolute convergence let J(s) = A(s)D(s+1). Let P and Q be finite Dirichlet
polynomials that absorb the exceptional Euler factors and let U be the given
upstairs continuation. If P(s)U(s) = Q(s)A(s)D(s), the two multipliers
J(s)Q(s+1)/(P(s+1)U(s+1)) and P(s)U(s)/(Q(s)J(s)) translate A and D
by one unit. Their finitely many translates in each local calculation have
only isolated exceptional points. A least-translate construction recovers
both global meromorphic functions, including all their prescribed values on
the initial half-plane.

The first input is classical Euler-product arithmetic on the half-plane:
absolute convergence and comparison at powers of all but finitely many
rational primes. We construct both finite corrections by multiplying by the
actual minimal-model Euler denominators at the excluded places. The second input is the continuation of one
explicit Dirichlet series with coefficients sum over mn=k of a(m)b(n)/n.
It retains information lost by the unshifted product at inert primes.
The accompanying finite-field lemmas identify the traces of nonsingular
short models before and after any quadratic twist in odd characteristic.

The local Euler multiplicativity argument is adapted from the merged
number-field and rational BSD reductions, including PRs 116964 and 123310.
The adic residue-field calculation adapts three lemmas from Michael Stoll’s
EllipticCurves project, commit c4c72f486112, Apache License 2.0. The norm and
Northcott lemmas are from carterleffen’s BSD/IdealNorms. The elementary
prime-power convolution lemmas are from the merged Rat.weakBSD.R3.H1.R2,
which credits the OMAHecke library. The residue-field equivalence is stated
here by existence; the mathematical argument is unchanged.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2

open WeierstrassCurve WeierstrassCurve.Affine ArithmeticFunction Filter
open scoped Classical Topology WeierstrassCurve.Affine

open Filter
open scoped Topology

theorem shift_germs (f R : ℂ → ℂ) (S : ℂ → Prop) (c : ℝ) (hR : Meromorphic R)
    (hf : ∀ z : ℂ, c < z.re → MeromorphicAt f z)
    (hs : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, S w)
    (he : ∀ z : ℂ, c < z.re → S z → f z = R z * f (z+1)) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ ∀ z : ℂ, c < z.re → g z = f z := by
  classical
  let V : ℕ → ℂ → ℂ := Nat.rec f (fun _ v z => R z * v (z+1))
  have step (n : ℕ) (z : ℂ) (hz : c < z.re + n)
      (hgood : ∀ i : ℕ, i ≤ n → S (z+i)) : V n z = V (n+1) z := by
    induction n generalizing z with
    | zero => exact he z (by simpa using hz) (by simpa using hgood 0 (by omega))
    | succ n ih =>
      change R z * V n (z+1) = R z * V (n+1) (z+1)
      apply congrArg (R z * ·)
      apply ih (z+1) (by push_cast at hz ⊢; simp at *; linarith)
      intro i hi
      convert hgood (i+1) (by omega) using 1
      push_cast
      ring
  have compat (n m : ℕ) (hnm : n ≤ m) (z : ℂ) (hz : c < z.re + n)
      (hgood : ∀ i : ℕ, i < m → S (z+i)) : V n z = V m z := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (ih (fun i hi => hgood i (by omega))).trans
        (step m z (lt_of_lt_of_le hz (add_le_add (le_refl z.re) (Nat.cast_le.mpr hm)))
          (fun i hi => hgood i (by omega)))
  have mer (n : ℕ) (z : ℂ) (hz : c < z.re+n) : MeromorphicAt (V n) z := by
    induction n generalizing z with
    | zero => exact hf z (by simpa using hz)
    | succ n ih =>
      change MeromorphicAt (fun w => R w * V n (w+1)) z
      refine (hR z).mul (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr ?_)
      apply ih
      push_cast at hz ⊢
      simp at *
      linarith
  have cover (z : ℂ) : ∃ n : ℕ, c < z.re+n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (c-z.re)
    exact ⟨n,by linarith⟩
  let g := fun z : ℂ => V (Nat.find (cover z)) z
  refine ⟨g,fun z => ?_,fun z hz => ?_⟩
  · obtain ⟨n,hn⟩ := cover z
    apply (mer n z hn).congr
    have hv : ∀ᶠ w in 𝓝[≠] z, ∀ i : Fin n, S (w+(i.val:ℂ)) := by
      apply Filter.eventually_all.mpr
      intro i
      have h : Tendsto (fun w : ℂ => w+(i.val:ℂ)) (𝓝[≠] z) (𝓝[≠] (z+(i.val:ℂ))) :=
        Filter.map_add_right_nhdsNE.le
      exact h (hs _)
    filter_upwards [hv, nhdsWithin_le_nhds ((Complex.isOpen_re_gt (c-n)).mem_nhds
      (show c-n < z.re by linarith))] with w hw hw'
    have hwc : c < w.re+n := by change c-n < w.re at hw'; linarith
    exact (compat _ n (Nat.find_min' (cover w) hwc) w (Nat.find_spec (cover w))
      (fun i hi => hw ⟨i,hi⟩)).symm
  · have hz0 : Nat.find (cover z) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (by simpa using hz))
    simp [g,hz0,V]


open Filter
open scoped Topology

/-- Finite Euler corrections can vanish at isolated points. The exceptional
germs are enough, so the recovery requires no zero-free half-plane. -/
theorem corrected_mixed_recovery (A B N Q J : ℂ → ℂ) (c : ℝ)
    (ha : ∀ z : ℂ, c < z.re → MeromorphicAt A z)
    (hb : ∀ z : ℂ, c < z.re → MeromorphicAt B z)
    (hn : Meromorphic N) (hq : Meromorphic Q) (hj : Meromorphic J)
    (en : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, N w ≠ 0)
    (eq : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, Q w ≠ 0)
    (ej : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, J w ≠ 0)
    (hprod : ∀ z : ℂ, c < z.re → N z = Q z * (A z * B z))
    (hmix : ∀ z : ℂ, c < z.re → J z = A z * B (z+1)) :
    (∃ G : ℂ → ℂ, Meromorphic G ∧ ∀ z : ℂ, c < z.re → G z = A z) ∧
    (∃ G : ℂ → ℂ, Meromorphic G ∧ ∀ z : ℂ, c < z.re → G z = B z) := by
  have up (z : ℂ) (h : c < z.re) : c < (z+1).re := by simp; linarith
  constructor
  · refine shift_germs A (fun z => J z * Q (z+1) / N (z+1))
      (fun z => N (z+1) ≠ 0) c (fun z => ?_) ha (fun z => ?_) ?_
    · exact ((hj z).mul (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (hq _))).div
        (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (hn _))
    · exact (show Tendsto (fun w : ℂ => w+1) (𝓝[≠] z) (𝓝[≠] (z+1)) from
        Filter.map_add_right_nhdsNE.le) (en _)
    · intro z hz hgood
      field_simp [hgood]
      rw [hmix z hz,hprod _ (up z hz)]
      ring
  · refine shift_germs B (fun z => N z / (Q z * J z))
      (fun z => Q z * J z ≠ 0) c (hn.div (hq.mul hj)) hb (fun z => ?_) ?_
    · filter_upwards [eq z,ej z] with w hw hw' using mul_ne_zero hw hw'
    · intro z hz hgood
      obtain ⟨hq0,hj0⟩ := mul_ne_zero_iff.mp hgood
      field_simp [hq0,hj0]
      rw [hmix z hz,hprod z hz]
      ring


open Filter
open scoped Topology

theorem shifted_term (b : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    LSeries.term (fun k => b k / k) z n = LSeries.term b (z+1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn,Complex.cpow_add z 1 (Nat.cast_ne_zero.mpr hn),Complex.cpow_one]
    simp [div_div,mul_comm]

theorem mixed_series (a b : ℕ → ℂ) (z : ℂ)
    (ha : LSeriesSummable a z) (hb : LSeriesSummable b (z+1)) :
    LSeries (LSeries.convolution a (fun n => b n / n)) z = LSeries a z * LSeries b (z+1) := by
  have h := funext (shifted_term b z)
  have hs : LSeriesSummable (fun n => b n / n) z := by unfold LSeriesSummable at *; rwa [h]
  rw [LSeries_convolution' ha hs]
  exact congrArg (LSeries a z * ·) (tsum_congr (shifted_term b z))

theorem finite_LSeries_analytic (p : ℕ → ℂ) (h : (Function.support p).Finite) (z : ℂ) :
    AnalyticAt ℂ (LSeries p) z := by
  classical
  have eqf : LSeries p = fun w => ∑ n ∈ h.toFinset, LSeries.term p w n := by
    funext w
    apply tsum_eq_sum
    intro n hn
    have hp : p n = 0 := by simpa using hn
    rcases eq_or_ne n 0 with rfl | hn'
    · simp
    · simp [hn',hp]
  rw [eqf]
  apply Finset.analyticAt_fun_sum
  intro n _
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
    exact analyticAt_const
  · simp only [LSeries.term_of_ne_zero hn]
    fun_prop (disch := simp [hn])

theorem finite_LSeries_summable (p : ℕ → ℂ) (hp : (Function.support p).Finite) (z : ℂ) :
    LSeriesSummable p z := by
  apply summable_of_hasFiniteSupport
  apply hp.subset
  intro n hn
  contrapose! hn
  have hp0 : p n = 0 := not_ne_iff.mp hn
  rcases eq_or_ne n 0 with rfl | hn'
  · simp [Function.mem_support]
  · simp [Function.mem_support,hn',hp0]

theorem discrete_nonzero_of_limit_one (H : ℂ → ℂ) (hH : Meromorphic H)
    (hc : ∀ x : ℝ, 2 < x → ContinuousAt H (x : ℂ))
    (ht : Tendsto (fun x : ℝ => H x) atTop (𝓝 1)) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, H w ≠ 0 := by
  obtain ⟨x,hx,hne⟩ := ((eventually_gt_atTop (2:ℝ)).and (ht.eventually_ne one_ne_zero)).exists
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hH z)).mp
  apply hH.exists_meromorphicOrderAt_ne_top_iff_forall.mp
  refine ⟨(x:ℂ),(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hH _)).mpr ?_⟩
  exact ((hc x hx).eventually_ne hne).filter_mono nhdsWithin_le_nhds


open WeierstrassCurve WeierstrassCurve.Affine Finset
open scoped Classical

theorem short_point_count {k : Type*} [Field k] [Fintype k] (hodd : ringChar k ≠ 2)
    (a b : k) [(⟨0,0,0,a,b⟩ : Affine k).IsElliptic] :
    (Nat.card (Affine.Point (⟨0,0,0,a,b⟩ : Affine k)) : ℤ) =
      Nat.card k + 1 + ∑ x : k, quadraticChar k (x^3 + a*x + b) := by
  classical
  let W : Affine k := ⟨0,0,0,a,b⟩
  let f := fun x : k => x^3 + a*x + b
  have he (x y : k) : W.Equation x y ↔ y^2 = f x := by
    simp [WeierstrassCurve.Affine.equation_iff,W,f]
  let e : {p : k × k // W.Equation p.1 p.2} ≃ Σ x : k, {y : k // y^2 = f x} :=
    (Equiv.subtypeEquivRight (fun p : k × k => he p.1 p.2)).trans (Equiv.subtypeProdEquivSigmaSubtype (fun x y : k => y^2 = f x))
  have hc : Nat.card W.Point = (∑ x : k, Nat.card {y : k // y^2 = f x}) + 1 :=
    (Nat.card_congr W.pointEquiv).trans <| (Finite.card_option (α := {p : k × k // W.Equation p.1 p.2})).trans
      (congrArg (· + 1) ((Nat.card_congr e).trans Nat.card_sigma))
  have hf (x : k) : (Nat.card {y : k // y^2 = f x} : ℤ) = quadraticChar k (f x) + 1 := by
    have hh := quadraticChar_card_sqrts hodd (f x)
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card] at hh
    exact hh
  change (Nat.card W.Point : ℤ) = _
  rw [hc,Nat.cast_add,Nat.cast_sum]
  simp_rw [hf]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,Nat.cast_one,Nat.card_eq_fintype_card]
  change _ = _ + 1 + ∑ x : k, quadraticChar k (f x)
  ring

/-- The identity includes square twists and fields of characteristic three. -/
theorem short_twist_trace {k : Type*} [Field k] [Fintype k] (hodd : ringChar k ≠ 2)
    (a b d : k) (hd : d ≠ 0) [(⟨0,0,0,a,b⟩ : Affine k).IsElliptic]
    [(⟨0,0,0,d^2*a,d^3*b⟩ : Affine k).IsElliptic] :
    (Nat.card k : ℤ) + 1 - Nat.card (Affine.Point (⟨0,0,0,d^2*a,d^3*b⟩ : Affine k)) =
      quadraticChar k d * (Nat.card k + 1 - Nat.card (Affine.Point (⟨0,0,0,a,b⟩ : Affine k)) : ℤ) := by
  classical
  rw [short_point_count hodd,short_point_count hodd]
  let f := fun x : k => quadraticChar k (x^3+(d^2*a)*x+d^3*b)
  have perm := Equiv.sum_comp (Equiv.mulLeft₀ d hd) f
  have hterm (x : k) : f (d*x) = quadraticChar k d * quadraticChar k (x^3+a*x+b) := by
    dsimp [f]
    rw [show (d*x)^3 + d^2*a*(d*x) + d^3*b = d^2 * (d*(x^3+a*x+b)) by ring,
      map_mul,quadraticChar_sq_one' hd,one_mul,map_mul]
  change (∑ x : k, f (d*x)) = ∑ x : k, f x at perm
  simp_rw [hterm] at perm
  rw [← Finset.mul_sum] at perm
  change _ + 1 - (_ + 1 + ∑ x : k, f x) = _
  rw [← perm]
  ring

theorem inert_good_polynomial {R : Type*} [CommRing R] (q a X : R) :
    (1 - a*X + q*X^2)*(1 + a*X + q*X^2) =
      1 - (a^2-2*q)*X^2 + q^2*X^4 := by ring

/-- Multiplying the mixed local denominator by q clears the shifted coefficients.
The linear coefficient is -(q+χ)a, retaining the sign of the trace at inert places. -/
theorem mixed_good_polynomial {R : Type*} [CommRing R] (q a χ X : R) :
    (1-a*X+q*X^2)*(q-χ*a*X+X^2) = q-(q+χ)*a*X+
      (q^2+1+χ*a^2)*X^2-(1+χ*q)*a*X^3+q*X^4 := by ring

theorem recover_local_trace {k : Type*} [Field k] [Fintype k] (hodd : ringChar k ≠ 2)
    (a b d : k) (hd : d ≠ 0) [(⟨0,0,0,a,b⟩ : Affine k).IsElliptic]
    [(⟨0,0,0,d^2*a,d^3*b⟩ : Affine k).IsElliptic] :
    let q : ℤ := Nat.card k
    let u := q + 1 - Nat.card (Affine.Point (⟨0,0,0,a,b⟩ : Affine k))
    let v := q + 1 - Nat.card (Affine.Point (⟨0,0,0,d^2*a,d^3*b⟩ : Affine k))
    0 < q + quadraticChar k d ∧ q*u+v = (q+quadraticChar k d)*u := by
  dsimp only
  rw [short_twist_trace hodd a b d hd]
  have hq : (1:ℤ) < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card
  constructor
  · rcases quadraticChar_dichotomy hd with h | h <;> rw [h] <;> omega
  · ring
open ArithmeticFunction Filter
open scoped Topology

/-- A finite comparison on rational prime powers gives equality of the
corrected series everywhere in their common half-plane. -/
theorem corrected_product_of_prime_powers (a b u p q : ArithmeticFunction ℤ)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hu : u.IsMultiplicative)
    (hp : p.IsMultiplicative) (hq : q.IsMultiplicative)
    (hf : ∀ ℓ k : ℕ, ℓ.Prime → (p*u) (ℓ^k) = (q*(a*b)) (ℓ^k))
    (z : ℂ)
    (sa : LSeriesSummable (a : ArithmeticFunction ℂ) z)
    (sb : LSeriesSummable (b : ArithmeticFunction ℂ) z)
    (su : LSeriesSummable (u : ArithmeticFunction ℂ) z)
    (sp : LSeriesSummable (p : ArithmeticFunction ℂ) z)
    (sq : LSeriesSummable (q : ArithmeticFunction ℂ) z) :
    LSeries (p : ArithmeticFunction ℂ) z * LSeries (u : ArithmeticFunction ℂ) z =
      LSeries (q : ArithmeticFunction ℂ) z *
        (LSeries (a : ArithmeticFunction ℂ) z * LSeries (b : ArithmeticFunction ℂ) z) := by
  have e := (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    _ (hp.mul hu) _ (hq.mul (ha.mul hb))).mpr hf
  rw [← ArithmeticFunction.LSeries_mul' sa sb,
      ← ArithmeticFunction.LSeries_mul' sq (ArithmeticFunction.LSeriesSummable_mul sa sb),
      ← ArithmeticFunction.LSeries_mul' sp su]
  have eqc := congrArg (fun f : ArithmeticFunction ℤ => (f : ArithmeticFunction ℂ)) e
  simp only [ArithmeticFunction.intCoe_mul] at eqc
  rw [eqc]

theorem analytic_series_of_bound (f : ℕ → ℂ)
    (h : LSeries.abscissaOfAbsConv f ≤ ((3/2 : ℝ) : EReal))
    (z : ℂ) (hz : 3/2 < z.re) : AnalyticAt ℂ (LSeries f) z :=
  LSeries_analyticOnNhd f z (h.trans_lt (EReal.coe_lt_coe_iff.mpr hz))

theorem normalized_limit (f : ℕ → ℂ) (h1 : f 1 = 1) (z : ℂ) (hs : LSeriesSummable f z) :
    Tendsto (fun x : ℝ => LSeries f x) atTop (𝓝 1) := by
  simpa only [h1] using LSeries.tendsto_atTop (hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))

theorem limit_of_agree_right (f g : ℂ → ℂ) (h : ∀ z : ℂ, 3/2 < z.re → f z = g z)
    (ht : Tendsto (fun x : ℝ => g x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => f x) atTop (𝓝 1) := by
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (3/2:ℝ)] with x hx using (h x hx).symm

theorem continuous_of_agree_right (f g : ℂ → ℂ) (h : ∀ z : ℂ, 3/2 < z.re → f z = g z)
    {z : ℂ} (hz : 3/2 < z.re) (hc : ContinuousAt g z) : ContinuousAt f z := by
  apply hc.congr_of_eventuallyEq
  filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds hz] with w hw using h w hw

theorem series_recovery (a b u p q : ArithmeticFunction ℂ) (U J : ℂ → ℂ)
    (ha : LSeries.abscissaOfAbsConv a ≤ ((3/2 : ℝ) : EReal))
    (hb : LSeries.abscissaOfAbsConv b ≤ ((3/2 : ℝ) : EReal))
    (hu : LSeries.abscissaOfAbsConv u ≤ ((3/2 : ℝ) : EReal))
    (h1a : a 1 = 1) (h1b : b 1 = 1) (h1u : u 1 = 1)
    (h1p : p 1 = 1) (h1q : q 1 = 1)
    (fp : (Function.support p).Finite) (fq : (Function.support q).Finite)
    (hU : Meromorphic U) (hUc : ∀ z : ℂ, 3/2 < z.re → U z = LSeries u z)
    (hpq : ∀ z : ℂ, 3/2 < z.re → LSeries p z * LSeries u z =
      LSeries q z * (LSeries a z * LSeries b z))
    (hJ : Meromorphic J)
    (hJc : ∀ z : ℂ, 3/2 < z.re → J z =
      LSeries (LSeries.convolution a (fun n : ℕ => b n / (n:ℂ))) z) :
    (∃ G : ℂ → ℂ, Meromorphic G ∧ ∀ z : ℂ, 3/2 < z.re → G z = LSeries a z) ∧
    (∃ G : ℂ → ℂ, Meromorphic G ∧ ∀ z : ℂ, 3/2 < z.re → G z = LSeries b z) := by
  have summ (f : ArithmeticFunction ℂ) (h : LSeries.abscissaOfAbsConv f ≤ ((3/2 : ℝ) : EReal))
      (z : ℂ) (hz : 3/2 < z.re) : LSeriesSummable f z :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (h.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  have shift (z : ℂ) (h : 3/2 < z.re) : 3/2 < (z+1).re := by simp; linarith
  have mix (z : ℂ) (hz : 3/2 < z.re) : J z = LSeries a z * LSeries b (z+1) :=
    (hJc z hz).trans (mixed_series a b z (summ a ha z hz) (summ b hb _ (shift z hz)))
  have hN : Meromorphic (fun z => LSeries p z * U z) := fun z =>
    ((finite_LSeries_analytic p fp z).meromorphicAt).mul (hU z)
  have hQ : Meromorphic (LSeries q) := fun z => (finite_LSeries_analytic q fq z).meromorphicAt
  have hNlim : Tendsto (fun x : ℝ => LSeries p x * U x) atTop (𝓝 1) := by
    simpa only [one_mul] using (normalized_limit p h1p 2 (finite_LSeries_summable p fp 2)).mul
      (limit_of_agree_right U _ hUc (normalized_limit u h1u 2 (summ u hu 2 (by norm_num))))
  have hJlim : Tendsto (fun x : ℝ => J x) atTop (𝓝 1) := by
    apply limit_of_agree_right _ _ mix
    have htr : Tendsto (fun x : ℝ => x+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have hlim := (normalized_limit b h1b 2 (summ b hb 2 (by norm_num))).comp htr
    simpa [Function.comp_def] using (normalized_limit a h1a 2 (summ a ha 2 (by norm_num))).mul hlim
  refine corrected_mixed_recovery _ _ (fun z => LSeries p z * U z) (LSeries q) J (3/2)
    (fun z hz => (analytic_series_of_bound a ha z hz).meromorphicAt)
    (fun z hz => (analytic_series_of_bound b hb z hz).meromorphicAt)
    hN hQ hJ (discrete_nonzero_of_limit_one _ hN ?_ hNlim)
    (discrete_nonzero_of_limit_one _ hQ (fun x _ => (finite_LSeries_analytic q fq x).continuousAt)
      (normalized_limit q h1q 2 (finite_LSeries_summable q fq 2)))
    (discrete_nonzero_of_limit_one _ hJ ?_ hJlim)
    (fun z hz => (congrArg (LSeries p z * ·) (hUc z hz)).trans (hpq z hz)) mix
  · intro x hx
    have hx' : 3/2 < (x:ℂ).re := by change 3/2 < x; linarith
    exact (finite_LSeries_analytic p fp x).continuousAt.mul
      (continuous_of_agree_right _ _ hUc hx' (analytic_series_of_bound u hu _ hx').continuousAt)
  · intro x hx
    have hx' : 3/2 < (x:ℂ).re := by change 3/2 < x; linarith
    apply continuous_of_agree_right _ _ mix hx'
    exact (analytic_series_of_bound a ha _ hx').continuousAt.mul
      ((analytic_series_of_bound b hb _ (shift x hx')).continuousAt.comp (f := fun z : ℂ => z+1) (by fun_prop))

section

open IsDedekindDomain WithZero

open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
theorem residueFieldEquivAdicCompletionIntegers :
    Nonempty ((R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) := by
  constructor
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers (K := K) v).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers (K := K) v))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := exists_valued_sub_lt_one (K := K) v x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

end

section

open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
theorem local_card_eq_norm (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (Classical.choice (residueFieldEquivAdicCompletionIntegers (K := K) v)).symm.toEquiv

theorem local_card_northcott : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  simp only [local_card_eq_norm]
  exact ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩

end

open IsDedekindDomain NumberField ArithmeticFunction
/-- The Dirichlet product of two arithmetic functions at a prime power. -/
theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

/-- The unit arithmetic function at a prime power. -/
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

/-- A product with a factor that looks like the unit on the powers of `p`. -/
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

/-- Finite products of factors that look like the unit on the powers of `p`. -/
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

open WeierstrassCurve NumberField IsDedekindDomain ArithmeticFunction Filter
open scoped Classical

theorem finite_support_one : (Function.support ⇑(1 : ArithmeticFunction ℤ)).Finite := by
  apply (Set.finite_singleton 1).subset
  intro n hn
  by_contra h
  exact hn (ArithmeticFunction.one_apply_ne h)

theorem finite_support_mul {f g : ArithmeticFunction ℤ}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support ⇑(f*g)).Finite := by
  apply ((hf.prod hg).image (fun p : ℕ × ℕ => p.1*p.2)).subset
  intro n hn
  change (f*g) n ≠ 0 at hn
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨i,j⟩,hij,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h := mul_ne_zero_iff.mp ht
  exact ⟨(i,j),h, (Nat.mem_divisorsAntidiagonal.mp hij).1⟩

theorem finite_support_local_poly (q : ℕ) (hq : 1 < q) (P : Polynomial ℤ) :
    (Function.support ⇑(ofPowerSeries q (P : PowerSeries ℤ))).Finite := by
  classical
  apply (P.support.finite_toSet.image (fun n : ℕ => q^n)).subset
  intro n hn
  change ofPowerSeries q (P : PowerSeries ℤ) n ≠ 0 at hn
  by_cases hr : n ∈ Set.range (fun i : ℕ => q^i)
  · obtain ⟨j,rfl⟩ := hr
    rw [ofPowerSeries_apply_pow hq] at hn
    exact ⟨j,Polynomial.mem_support_iff.mpr (by simpa only [Polynomial.coeff_coe] using hn),rfl⟩
  · rw [ofPowerSeries_apply hq,Function.extend_apply' _ _ _ hr] at hn
    exact (hn rfl).elim

theorem prime_power_congr_mul (p : ℕ) (hp : p.Prime)
    (a b c d : ArithmeticFunction ℤ) (n : ℕ)
    (ha : ∀ i ≤ n, a (p^i) = c (p^i)) (hb : ∀ i ≤ n, b (p^i) = d (p^i)) :
    (a*b) (p^n) = (c*d) (p^n) := by
  rw [mul_apply_prime_pow _ _ hp,mul_apply_prime_pow _ _ hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ha i (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi),hb _ (Nat.sub_le ..)]

theorem factor_trivial_other_prime (p r e : ℕ) (hp : p.Prime) (hr : r.Prime) (he : 0 < e)
    (hne : r ≠ p) (G : PowerSeries ℤ) (hG : G.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries (r^e) G (p^j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hG]
  · rw [if_neg hj.ne',ofPowerSeries_apply (Nat.one_lt_pow he.ne' hr.one_lt),Function.extend_apply']
    · rfl
    · rintro ⟨k,hk⟩
      have hx : p ∣ (r^e)^k := hk ▸ dvd_pow_self p hj.ne'
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hx))).symm

theorem local_poly_constant (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve F) :
    (((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ)).constantCoeff = 1 := by
  classical
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

/-- Delete all places over the chosen rational primes by multiplying by a
finite Dirichlet polynomial. This also covers ramified primes and residue characteristic two. -/
theorem omit_primes {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) (B : Finset ℕ) :
    ∃ C : ArithmeticFunction ℤ, C.IsMultiplicative ∧ (Function.support C).Finite ∧
      ∀ p : ℕ, p.Prime → ∀ j : ℕ, (C*W.LFunction) (p^j) =
        if p ∈ B then (1 : ArithmeticFunction ℤ) (p^j) else W.LFunction (p^j) := by
  classical
  let V := HeightOneSpectrum (𝓞 K)
  let q := fun v : V => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  let P := fun v : V => (W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)
  let I := fun v : V => (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let D := fun v : V => ofPowerSeries (q v) ((P v : Polynomial ℤ) : PowerSeries ℤ)
  let F := fun v : V => ofPowerSeries (q v) (I v)
  have hi (v : V) : (I v).constantCoeff = 1 := by simp [I,WeierstrassCurve.localPowerSeries]
  have hp0 (v : V) : (((P v : Polynomial ℤ) : PowerSeries ℤ)).constantCoeff = 1 := local_poly_constant _ _
  have hinv (v : V) : D v * F v = 1 := by
    change ofPowerSeries _ _ * ofPowerSeries _ _ = _
    rw [← map_mul]
    change ofPowerSeries (q v) (_ * PowerSeries.invOfUnit ((P v : Polynomial ℤ) : PowerSeries ℤ) 1) = 1
    rw [PowerSeries.mul_invOfUnit _ 1 (hp0 v),map_one]
  have cert (v : V) : ∃ r : ℕ, ∃ e : ℕ, 0 < e ∧ (r : 𝓞 K) ∈ v.asIdeal ∧ r.Prime ∧ q v = r^e := by
    rw [show q v = v.asIdeal.absNorm from local_card_eq_norm v]
    exact Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  choose r e he hrmem hr hq using cert
  have hs : {v : V | r v ∈ B}.Finite := by
    apply (B.finite_toSet.biUnion (fun p _ => (show {v : V | p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal}.Finite from ?_))).subset
    · exact fun v hv => Set.mem_iUnion₂.mpr ⟨r v,hv,hr v,hrmem v⟩
    · by_cases h : p.Prime
      · apply ((Ring.HasFiniteQuotients.finite_setOfPred_mem (p : 𝓞 K) (by exact_mod_cast h.ne_zero)).preimage
          (fun _ _ _ _ h => HeightOneSpectrum.ext h)).subset
        exact fun _ hx => hx.2
      · simp [h]
  let S := hs.toFinset
  have memS (v : V) : v ∈ S ↔ r v ∈ B := hs.mem_toFinset
  refine ⟨∏ v ∈ S, D v, ?_, ?_, ?_⟩
  · induction S using Finset.induction_on with
    | empty => simpa using (isMultiplicative_one : (1 : ArithmeticFunction ℤ).IsMultiplicative)
    | insert v S hv ih =>
      rw [Finset.prod_insert hv]
      apply IsMultiplicative.mul _ ih
      exact isMultiplicative_ofPowerSeries_of_isPrimePow _ ((hq v) ▸ (hr v).isPrimePow.pow (he v).ne') _ (hp0 v)
  · induction S using Finset.induction_on with
    | empty => simpa using finite_support_one
    | insert v S hv ih =>
      rw [Finset.prod_insert hv]
      apply finite_support_mul _ ih
      exact finite_support_local_poly _ ((hq v) ▸ Nat.one_lt_pow (he v).ne' (hr v).one_lt) _
  · intro p hp j
    by_cases hb : p ∈ B
    · rw [if_pos hb]
      have : Northcott q := local_card_northcott
      have hev (i : ℕ) : ∀ᶠ s : Finset V in atTop, (∏ v ∈ s, F v) (p^i) = W.LFunction (p^i) :=
        tendsTo_eulerProduct_ofPowerSeries q I hi _
      have hall := (Filter.eventually_all.mpr (fun i : Fin (j+1) => hev i.val)).and (Filter.eventually_ge_atTop S)
      obtain ⟨s, hs',hsub⟩ := hall.exists
      have hreplace := prime_power_congr_mul p hp (∏ v ∈ S, D v) W.LFunction (∏ v ∈ S, D v) (∏ v ∈ s, F v) j
        (fun _ _ => rfl) (fun i hi => (hs' ⟨i,by omega⟩).symm)
      rw [hreplace,← Finset.prod_sdiff hsub]
      have hd : (∏ v ∈ S, D v) * (∏ v ∈ S, F v) = 1 := by
        rw [← Finset.prod_mul_distrib]; simp [hinv]
      rw [show (∏ v ∈ S, D v) * ((∏ v ∈ s \ S, F v) * ∏ v ∈ S, F v) =
          ((∏ v ∈ S, D v) * ∏ v ∈ S, F v) * ∏ v ∈ s \ S, F v by ac_rfl,hd,one_mul]
      rw [one_apply_prime_pow hp]
      apply prod_apply_prime_pow_of_trivial _ hp
      intro v hv i
      have hne : r v ≠ p := fun h => (Finset.mem_sdiff.mp hv).2 ((memS v).mpr (h ▸ hb))
      simpa only [F,hq] using factor_trivial_other_prime p (r v) (e v) hp (hr v) (he v) hne (I v) (hi v) i
    · rw [if_neg hb,mul_comm]
      apply mul_apply_prime_pow_of_trivial _ _ hp
      intro i
      apply prod_apply_prime_pow_of_trivial _ hp
      intro v hv j
      have hne : r v ≠ p := fun h => hb (h ▸ (memS v).mp hv)
      simpa only [D,hq] using factor_trivial_other_prime p (r v) (e v) hp (hr v) (he v) hne _ (hp0 v) j

theorem corrected_coefficients {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
    (A D : WeierstrassCurve K) (U : WeierstrassCurve F) (B : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∉ B → ∀ k : ℕ, U.LFunction (p^k) = (A.LFunction*D.LFunction) (p^k)) :
    ∃ p q : ArithmeticFunction ℤ, p.IsMultiplicative ∧ q.IsMultiplicative ∧
      (Function.support p).Finite ∧ (Function.support q).Finite ∧
      ∀ ℓ k : ℕ, ℓ.Prime → (p*U.LFunction) (ℓ^k) = (q*(A.LFunction*D.LFunction)) (ℓ^k) := by
  obtain ⟨u,hu,fu,eu⟩ := omit_primes U B
  obtain ⟨a,ha,fa,ea⟩ := omit_primes A B
  obtain ⟨d,hd,fd,ed⟩ := omit_primes D B
  refine ⟨u,a*d,hu,ha.mul hd,fu,finite_support_mul fa fd,?_⟩
  intro ℓ k hl
  rw [eu ℓ hl k,show (a*d)*(A.LFunction*D.LFunction) = (a*A.LFunction)*(d*D.LFunction) by ac_rfl]
  split_ifs with he
  · have eq := prime_power_congr_mul ℓ hl (a*A.LFunction) (d*D.LFunction) 1 1 k
      (fun i _ => (ea ℓ hl i).trans (if_pos he)) (fun i _ => (ed ℓ hl i).trans (if_pos he))
    simpa using eq.symm
  · exact (h ℓ hl he k).trans (prime_power_congr_mul ℓ hl (a*A.LFunction) (d*D.LFunction) A.LFunction D.LFunction k
      (fun i _ => (ea ℓ hl i).trans (if_neg he)) (fun i _ => (ed ℓ hl i).trans (if_neg he))).symm

lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ hconst
  · have hinf : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
    have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := Nat.card_eq_zero_of_infinite
    rw [hzero]
    have h1 : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hconst]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

lemma curve_multiplicative {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
      localEulerFactor_isMultiplicative (p.adicCompletionIntegers K)
        (W.baseChange (p.adicCompletion K))



/-- Away from a finite set of rational primes, compare only the coefficients at prime powers.
Absolute convergence is asserted on the defining half-plane. -/
def H1 : Prop := ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
    (LSeries.abscissaOfAbsConv (A.LFunction : ArithmeticFunction ℂ) ≤ ((3/2 : ℝ) : EReal)) ∧
    (LSeries.abscissaOfAbsConv (D.LFunction : ArithmeticFunction ℂ) ≤ ((3/2 : ℝ) : EReal)) ∧
    (LSeries.abscissaOfAbsConv ((A⁄F).LFunction : ArithmeticFunction ℂ) ≤ ((3/2 : ℝ) : EReal)) ∧
    ∃ S : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ∀ k : ℕ,
      (A⁄F).LFunction (ℓ^k) = (A.LFunction*D.LFunction) (ℓ^k)

/-- Continue the single Dirichlet series with the twist coefficient divided by its index. -/
def H2 : Prop := ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic →
    (∃ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (A⁄F) U) →
    ∃ J : ℂ → ℂ, Meromorphic J ∧ ∀ z : ℂ, 3/2 < z.re →
      J z = LSeries (LSeries.convolution (fun n => (A.LFunction n : ℂ))
        (fun n => (D.LFunction n : ℂ) / n)) z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1.H2 := by
  intro hcoeff hmixed K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht ht2
  dsimp only
  intro hA hD hUp
  let A : Affine K := ⟨0,0,0,a,b⟩
  let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
  obtain ⟨ha,hb,hu,S,hgood⟩ := hcoeff K F a b d t hdeg hd ht ht2 hA hD
  obtain ⟨p,q,hp,hq,fp,fq,hpw⟩ := corrected_coefficients A D (A⁄F) S hgood
  obtain ⟨J,hJ,hJc⟩ := hmixed K F a b d t hdeg hd ht ht2 hA hD hUp
  obtain ⟨U,hU,hUc⟩ := hUp
  have finite_cast (v : ArithmeticFunction ℤ) (f : (Function.support v).Finite) :
      (Function.support (v : ArithmeticFunction ℂ)).Finite := by
    apply f.subset
    intro n hn
    simpa only [Function.mem_support, ArithmeticFunction.intCoe_apply, Int.cast_ne_zero] using hn
  have sg (v : ArithmeticFunction ℂ) (hv : LSeries.abscissaOfAbsConv v ≤ ((3/2:ℝ):EReal))
      (z : ℂ) (hz : 3/2 < z.re) : LSeriesSummable v z :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (hv.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  have one (v : ArithmeticFunction ℤ) (hv : v.IsMultiplicative) :
      (v : ArithmeticFunction ℂ) 1 = 1 := by simp [hv.1]
  obtain ⟨⟨G,hG,hGc⟩,⟨T,hT,hTc⟩⟩ := series_recovery
    (A.LFunction : ArithmeticFunction ℂ) (D.LFunction : ArithmeticFunction ℂ)
    ((A⁄F).LFunction : ArithmeticFunction ℂ) p q U J ha hb hu
    (one _ (curve_multiplicative A)) (one _ (curve_multiplicative D))
    (one _ (curve_multiplicative (A⁄F))) (one _ hp) (one _ hq)
    (finite_cast p fp) (finite_cast q fq) hU hUc
    (fun z hz => corrected_product_of_prime_powers A.LFunction D.LFunction (A⁄F).LFunction p q
      (curve_multiplicative A) (curve_multiplicative D) (curve_multiplicative (A⁄F)) hp hq hpw z
      (sg _ ha z hz) (sg _ hb z hz) (sg _ hu z hz)
      (finite_LSeries_summable _ (finite_cast p fp) z) (finite_LSeries_summable _ (finite_cast q fq) z))
    hJ hJc
  exact ⟨G,T,⟨hG,hGc⟩,⟨hT,hTc⟩⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2
