import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H1_R1
import Mathlib

-- Derived from the merged proof of Bugeaud32.adamczewski_faverjon.R1.H1.
-- Only the regularization part of that proof (rounds one and two up to diskRow_of_tail) is needed.

/-! # Scalar Mahler equation and reduction to the rational-point value theorem -/

namespace OMA.Bugeaud32RoundOne

open Polynomial
open scoped BigOperators

/-- Push one state from depth i to depth i+d using polynomial weights. -/
private theorem commonDepth {T : Type*} [Fintype T] {k : ℕ} (hk : 0 < k)
    (F : T → ℂ → ℂ) (tr : T → Fin k → T)
    (step : ∀ s z, ‖z‖ < 1 → F s z = ∑ j : Fin k, z ^ j.val * F (tr s j) (z ^ k))
    (d i : ℕ) (s : T) :
    ∃ row : T → ℚ[X], ∀ z : ℂ, ‖z‖ < 1 →
      F s (z ^ (k ^ i)) = ∑ t, aeval z (row t) * F t (z ^ (k ^ (i + d))) := by
  classical
  induction d generalizing i s with
  | zero =>
    refine ⟨fun t => if s = t then 1 else 0, ?_⟩
    intro z _
    simp [apply_ite]
  | succ d ih =>
    choose r hr using fun j : Fin k => ih (i + 1) (tr s j)
    refine ⟨fun t => ∑ j : Fin k, X ^ (k ^ i * j.val) * r j t, ?_⟩
    intro z hz
    have hz' : ‖z ^ (k ^ i)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (pow_pos hk _).ne'
    rw [step s _ hz']
    have hnext : (z ^ (k ^ i)) ^ k = z ^ (k ^ (i + 1)) := by
      rw [← pow_mul, pow_succ]
    simp_rw [hnext, fun j => hr j z hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [map_sum, map_mul, map_pow, aeval_X, Finset.sum_mul, pow_mul,
      Nat.add_right_comm i 1 d, Nat.add_assoc, mul_assoc]

/-- A scalar Mahler equation on the complex unit disk, in the form of (1.1). -/
def ScalarEquation (k : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → ℚ[X]), (∃ i, p i ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ < 1 → ∑ i, aeval z (p i) * f (z ^ (k ^ i.val)) = 0

theorem scalarEquation_of_system {T : Type*} [Fintype T] {k : ℕ} (hk : 0 < k)
    (F : T → ℂ → ℂ) (tr : T → Fin k → T)
    (step : ∀ s z, ‖z‖ < 1 → F s z = ∑ j : Fin k, z ^ j.val * F (tr s j) (z ^ k))
    (s : T) : ScalarEquation k (F s) := by
  classical
  let N := Fintype.card T
  choose r hr using fun i : Fin (N + 1) => commonDepth hk F tr step (N - i.val) i.val s
  have hdep : ¬ LinearIndependent ℚ[X] r := by
    intro hind
    have h := hind.fintype_card_le_finrank
    simp [N] at h
  obtain ⟨p, hp, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨N, p, ⟨i, hi⟩, ?_⟩
  intro z hz
  have hrow (i : Fin (N + 1)) := hr i z hz
  have heq (i : Fin (N + 1)) :
      F s (z ^ (k ^ i.val)) = ∑ t, aeval z (r i t) * F t (z ^ (k ^ N)) := by
    simpa [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] using hrow i
  simp_rw [heq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  have hcol : ∑ j, p j * r j t = 0 := by
    simpa [Finset.sum_apply] using congrFun hp t
  have hval := congrArg (aeval z : ℚ[X] →ₐ[ℚ] ℂ) hcol
  simp only [map_sum, map_mul, map_zero] at hval
  simp_rw [← mul_assoc, ← Finset.sum_mul, hval, zero_mul]

noncomputable def series (a : ℕ → ℕ) (z : ℂ) : ℂ := ∑' n, (a n : ℂ) * z ^ n

theorem series_real (a : ℕ → ℕ) (x : ℝ) :
    series a x = ((∑' n, (a n : ℝ) * x ^ n : ℝ) : ℂ) := by
  simp [series, Complex.ofReal_tsum]

theorem series_expansion {a : ℕ → ℕ} {B : ℕ} (h : ∀ n, a n ≤ B) :
    HasFPowerSeriesOnBall (series a)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hr : (1 : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound (r := (1 : NNReal)) (B : ℝ)
    intro n
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using
      (show (a n : ℝ) ≤ (B : ℝ) by exact_mod_cast h n)
  have heq : series a = p.sum := by
    funext z
    exact (FormalMultilinearSeries.ofScalars_sum_eq (fun n => (a n : ℂ)) z).symm
  rw [heq]
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)).mono zero_lt_one hr

theorem analytic_series {a : ℕ → ℕ} {B : ℕ} (h : ∀ n, a n ≤ B) :
    AnalyticOnNhd ℂ (series a) (Metric.ball 0 1) := by
  intro z hz
  apply (series_expansion h).analyticAt_of_mem
  change z ∈ Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal)
  simpa only [Metric.eball_coe, NNReal.coe_one] using hz

private theorem complex_step {T : Type*} {k B : ℕ} (hk : 0 < k)
    (a : T → ℕ → ℕ) (hb : ∀ t n, a t n ≤ B) (tr : T → Fin k → T)
    (step : ∀ s (x : ℝ), |x| < 1 →
      ∑' n, (a s n : ℝ) * x ^ n =
        ∑ j : Fin k, x ^ j.val * ∑' n, (a (tr s j) n : ℝ) * (x ^ k) ^ n)
    (s : T) (z : ℂ) (hz : ‖z‖ < 1) :
    series (a s) z = ∑ j : Fin k, z ^ j.val * series (a (tr s j)) (z ^ k) := by
  let g (w : ℂ) := ∑ j : Fin k, w ^ j.val * series (a (tr s j)) (w ^ k)
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 1) := by
    intro w hw
    apply Finset.analyticAt_fun_sum
    intro j _
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hpow : w ^ k ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg w) hw' hk.ne'
    have hleft : AnalyticAt ℂ (fun u : ℂ => u ^ j.val) w := analyticAt_id.pow _
    have hright : AnalyticAt ℂ (fun u : ℂ => u ^ k) w := analyticAt_id.pow _
    exact hleft.mul ((analytic_series (hb (tr s j)) _ hpow).comp (f := fun u : ℂ => u ^ k) hright)
  apply (analytic_series (hb s)).eqOn_of_preconnected_of_mem_closure hg
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) _ (by simpa using hz)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let x := min ε 1 / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hxε : x < ε := by dsimp [x]; linarith [min_le_left ε (1 : ℝ)]
  have hx1 : x < 1 := by dsimp [x]; linarith [min_le_right ε (1 : ℝ)]
  have hreal := congrArg Complex.ofReal (step s x (by rwa [abs_of_pos hx]))
  refine ⟨(x : ℂ), ⟨?_, by simpa using hx.ne'⟩, ?_⟩
  · change series (a s) (x : ℂ) = g (x : ℂ)
    simpa [g, series_real, ← Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_mul]
      using hreal
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] using hxε

/-- Coefficientwise descent for the rational linear constraints in AF Lemma 5.3.
The rows can include every Taylor coefficient and any prescribed evaluation zeros. -/
theorem descendConstraints {I J : Type*} [Fintype I]
    (row : J → I → ℚ) (mark : I → ℚ) (w : I → ℂ)
    (vanish : ∀ j, ∑ i, row j i • w i = 0)
    (nonzero : ∑ i, mark i • w i ≠ 0) :
    ∃ v : I → ℚ, (∀ j, ∑ i, row j i * v i = 0) ∧ ∑ i, mark i * v i = 1 := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℚ nonzero
  refine ⟨fun i => L (w i), fun j => ?_, ?_⟩
  · simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg L (vanish j)
  · simpa only [map_sum, map_smul, smul_eq_mul] using hL

/-- An algebraic rational linear combination of independent values including one
equals the rational coefficient of one. -/
theorem algebraic_combination {I : Type*} [Fintype I] (u : I → ℂ) (e : I) (he : u e = 1)
    (hind : LinearIndependent (algebraicClosure ℚ ℂ) u) (c : I → ℚ) {x : ℂ}
    (hx : x = ∑ i, (c i : ℂ) * u i) (halg : IsAlgebraic ℚ x) : x = (c e : ℂ) := by
  classical
  let K := algebraicClosure ℚ ℂ
  let y : K := ⟨x, mem_algebraicClosure_iff.mpr halg⟩
  let b (i : I) : K := if i = e then y else 0
  have hb : ∑ i, b i • u i = x := by
    rw [Finset.sum_eq_single e]
    · simp [b, he, Algebra.smul_def, y]
    · intro j _ hj
      simp [b, hj]
    · simp
  have hc : ∑ i, (c i : K) • u i = x := by
    simpa [Algebra.smul_def, K] using hx.symm
  have hz : ∑ i, ((c i : K) - b i) • u i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hc, hb, sub_self]
  have hy := Fintype.linearIndependent_iff.mp hind _ hz e
  have hval : (c e : K) = y := sub_eq_zero.mp (by simpa [b] using hy)
  exact (congrArg (fun v : K => (v : ℂ)) hval).symm

/-- Transfer independence at a later orbit point back through polynomial transition rows. -/
theorem value_of_orbit_basis {T I : Type*} [Fintype T] [Fintype I] {k : ℕ} (hk : 0 < k)
    (F : T → ℂ → ℂ) (tr : T → Fin k → T)
    (step : ∀ s z, ‖z‖ < 1 → F s z = ∑ j : Fin k, z ^ j.val * F (tr s j) (z ^ k))
    (α : ℚ) (hα : ‖(α : ℂ)‖ < 1) (L : ℕ) (u : I → ℂ) (e : I) (he : u e = 1)
    (hind : LinearIndependent (algebraicClosure ℚ ℂ) u) (c : T → I → ℚ)
    (hs : ∀ t, F t ((α : ℂ) ^ k ^ L) = ∑ i, (c t i : ℂ) * u i) (s : T)
    (ha : IsAlgebraic ℚ (F s α)) : ∃ q : ℚ, F s α = (q : ℂ) := by
  obtain ⟨r, hr⟩ := commonDepth hk F tr step L 0 s
  let w (i : I) : ℚ := ∑ t, (r t).eval α * c t i
  refine ⟨w e, algebraic_combination u e he hind w ?_ ha⟩
  have h := hr (α : ℂ) hα
  simp only [pow_zero, pow_one, zero_add, hs, Finset.mul_sum] at h
  rw [h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hcast (t : T) : aeval (α : ℂ) (r t) = (((r t).eval α : ℚ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval α (r t)
  simp only [w, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, hcast, mul_assoc]

/-- Rational-point specialization of Adamczewski–Faverjon, Corollary 1.8. -/
def RationalPointDichotomy : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (a : ℕ → ℕ),
    HasFPowerSeriesOnBall (series a) (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))) 0 1 →
    ScalarEquation k (series a) → ∀ α : ℚ, 0 < α → α < 1 →
      (∃ q : ℚ, (q : ℂ) = series a α) ∨ Transcendental ℚ (series a α)

theorem h1_of_dichotomy (h : RationalPointDichotomy) :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1.H1 := by
  classical
  intro k B hk α hpos hlt a S ha hb hsys hirr
  obtain ⟨tr, step⟩ := hsys
  let seq (s : S) := s.val
  have hB (s : S) := hb s.val s.property
  have hstep := complex_step (by omega : 0 < k) seq hB tr step
  have eqn := scalarEquation_of_system (by omega : 0 < k) (fun s => series (seq s)) tr
    hstep (⟨a, ha⟩ : S)
  have hd := h k hk a (series_expansion (hb a ha)) eqn α hpos hlt
  rw [← Complex.ofReal_ratCast, series_real] at hd
  rcases hd with ⟨q, hq⟩ | ht
  · exact (hirr ⟨q, Complex.ofReal_injective (by simpa using hq)⟩).elim
  · intro halg
    exact ht (halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))

end OMA.Bugeaud32RoundOne

namespace OMA.Bugeaud32RoundTwo

open Filter Polynomial
open scoped BigOperators Classical

abbrev Tail := Germ (atTop : Filter ℕ) ℂ

def orbit (α : ℚ) (k n : ℕ) : ℚ := α ^ k ^ n

theorem orbit_injective {α : ℚ} {k : ℕ} (ha : 0 < α) (hb : α < 1) (hk : 2 ≤ k) :
    Function.Injective (orbit α k) :=
  (pow_right_strictAnti₀ ha hb).injective.comp (pow_right_strictMono₀ (by omega : 1 < k)).injective

theorem avoid_polynomial {x : ℕ → ℚ} (hx : Function.Injective x) {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ n in atTop, p.eval (x n) ≠ 0 :=
  (hx.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
    (Polynomial.eventually_cofinite_not_isRoot hp)

noncomputable def rv (r : RatFunc ℚ) (q : ℚ) : ℚ := r.eval (RingHom.id ℚ) q

private theorem avoid_denom {x : ℕ → ℚ} (hx : Function.Injective x) (r : RatFunc ℚ) :
    ∀ᶠ n in atTop, r.denom.eval₂ (RingHom.id ℚ) (x n) ≠ 0 := by
  simpa using avoid_polynomial hx (RatFunc.denom_ne_zero r)

/-- Rational functions act on tails by evaluating away from their finitely many poles. -/
noncomputable def tailHom (x : ℕ → ℚ) (hx : Function.Injective x) : RatFunc ℚ →+* Tail where
  toFun r := Germ.ofFun (fun n => (rv r (x n) : ℂ))
  map_zero' := Germ.coe_eq.mpr (.of_forall (by simp [rv]))
  map_one' := Germ.coe_eq.mpr (.of_forall (by simp [rv]))
  map_add' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [avoid_denom hx r, avoid_denom hx s] with n hr hs
    change (rv (r + s) (x n) : ℂ) = _ + _
    simp [rv, RatFunc.eval_add (RingHom.id ℚ) (x n) hr hs]
  map_mul' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [avoid_denom hx r, avoid_denom hx s] with n hr hs
    change (rv (r * s) (x n) : ℂ) = _ * _
    simp [rv, RatFunc.eval_mul (RingHom.id ℚ) (x n) hr hs]

/-- A subfamily containing the distinguished coordinate, with coordinates for all rows. -/
theorem basisRows {K V T : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype T]
    (v : T → V) (e : T) (he : v e ≠ 0) :
    ∃ (b : Finset T) (_ : e ∈ b), LinearIndependent K (fun i : b => v i) ∧
      ∃ c : T → b → K, ∀ t, v t = ∑ i, c t i • v i := by
  obtain ⟨b, _, hsub, hspan, hind⟩ :=
    exists_linearIndepOn_extension ((linearIndepOn_singleton_iff K).mpr he : LinearIndepOn K v {e})
      (Set.subset_univ _)
  let B := b.toFinite.toFinset
  have hB : (↑B : Set T) = b := Set.Finite.coe_toFinset _
  have hlin : LinearIndepOn K v B := hB.symm ▸ hind
  refine ⟨B, (show e ∈ (↑B : Set T) by rw [hB]; exact hsub rfl), hlin, ?_⟩
  have h (t : T) : v t ∈ Submodule.span K (Set.range fun i : B => v i) := by
    apply Submodule.span_mono _ (hspan ⟨t, Set.mem_univ _, rfl⟩)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨j, (show j ∈ (↑B : Set T) from hB.symm ▸ hj)⟩, rfl⟩
  choose c hc using fun t => (Submodule.mem_span_range_iff_exists_fun K).mp (h t)
  exact ⟨c, fun t => (hc t).symm⟩

/-- Independence of the output forces a square transition matrix to be invertible. -/
theorem transitionUnit {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
    [DecidableEq I] {u w : I → V} (hind : LinearIndependent K u)
    (D : Matrix I I K) (h : ∀ i, u i = ∑ j, D i j • w j) : IsUnit D := by
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hind c
  simp_rw [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hz : ∑ i, c i * D i j = 0 := by
    simpa [Finset.sum_apply, Matrix.row] using congrFun hc j
  rw [← Finset.sum_smul, hz, zero_smul]

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Filter Polynomial
open scoped BigOperators Classical

noncomputable def substPow (k : ℕ) (r : RatFunc ℚ) : RatFunc ℚ :=
  algebraMap _ _ (expand ℚ k r.num) / algebraMap _ _ (expand ℚ k r.denom)

theorem eval_substPow {x : ℕ → ℚ} (hx : Function.Injective x) {k : ℕ} (hk : 0 < k)
    (r : RatFunc ℚ) : ∀ᶠ n in atTop, rv (substPow k r) (x n) = rv r (x n ^ k) := by
  let s := substPow k r
  have hd := (expand_ne_zero hk).2 (RatFunc.denom_ne_zero r)
  have cross := (RatFunc.num_mul_eq_mul_denom_iff (x := s) (p := expand ℚ k r.num) hd).2 rfl
  filter_upwards [avoid_polynomial hx hd, avoid_polynomial hx (RatFunc.denom_ne_zero s)]
    with n hq hs
  have eqn := congrArg (Polynomial.eval (x n)) cross
  simp only [eval_mul, expand_eval] at eqn
  rw [expand_eval] at hq
  change s.num.eval (x n) / s.denom.eval (x n) = r.num.eval (x n ^ k) / r.denom.eval (x n ^ k)
  exact (div_eq_div_iff hs hq).2 eqn

/-- Pointwise rational linear combinations agree with the module operation on tails. -/
private theorem tail_sum {I : Type*} [Fintype I] {x : ℕ → ℚ} (hx : Function.Injective x)
    (c : I → RatFunc ℚ) (u : I → ℕ → ℂ) :
    Germ.ofFun (l := atTop) (fun n => ∑ i, (rv (c i) (x n) : ℂ) * u i n) =
      ∑ i, tailHom x hx (c i) * Germ.ofFun (u i) := by
  let g := Germ.coeRingHom (R := ℂ) (atTop : Filter ℕ)
  change g _ = ∑ i, g (fun n => (rv (c i) (x n) : ℂ) * u i n)
  rw [← map_sum]
  congr 1
  funext n
  simp

/-- Rational independence of the germs along the orbit, expressed without a local module instance. -/
def IndependentTail {I : Type*} [Fintype I] (x : ℕ → ℚ) (u : I → ℕ → ℂ) : Prop :=
  ∀ c : I → RatFunc ℚ, (∀ᶠ n in atTop, ∑ i, (rv (c i) (x n) : ℂ) * u i n = 0) →
    ∀ i, c i = 0

/-- Select independent rows, express all original rows in them, and compute a square
invertible system on those rows. All specialization identities hold on one common tail. -/
theorem regularTailBasis {T : Type*} [Fintype T] {x : ℕ → ℚ} (hx : Function.Injective x)
    {k : ℕ} (hk : 0 < k) (hnext : ∀ n, x (n+1) = x n ^ k)
    (v : T → ℕ → ℂ) (e : T) (he : ∀ n, v e n = 1)
    (A : Matrix T T (RatFunc ℚ))
    (hA : ∀ᶠ n in atTop, ∀ t, v t n = ∑ j, (rv (A t j) (x n) : ℂ) * v j (n+1)) :
    ∃ (b : Finset T) (_ : e ∈ b) (C : T → b → RatFunc ℚ) (D : Matrix b b (RatFunc ℚ)),
      IsUnit D ∧ IndependentTail x (fun i : b => v i) ∧
      ∀ᶠ n in atTop,
        (∀ t, v t n = ∑ i : b, (rv (C t i) (x n) : ℂ) * v i n) ∧
        (∀ t : b, v t n = ∑ i : b, (rv (D t i) (x n) : ℂ) * v i (n+1)) ∧
        (∀ t i, (C t i).denom.eval (x n) ≠ 0) ∧
        (∀ t i, (D t i).denom.eval (x n) ≠ 0 ∧ (D⁻¹ t i).denom.eval (x n) ≠ 0) := by
  let := (tailHom x hx).toAlgebra
  let V (t : T) : Tail := Germ.ofFun (v t)
  have he' : V e = 1 := Germ.coe_eq.mpr (.of_forall he)
  obtain ⟨b, heb, hi, C, hc⟩ := basisRows (K := RatFunc ℚ) V e (he' ▸ one_ne_zero)
  let W (i : b) : Tail := Germ.ofFun (fun n => v i (n+1))
  let S (t : T) (i : b) := substPow k (C t i)
  let D : Matrix b b (RatFunc ℚ) := fun t i => ∑ j, A t j * S j i
  have rep (t : T) : ∀ᶠ n in atTop, v t n = ∑ i : b, (rv (C t i) (x n) : ℂ) * v i n := by
    apply Germ.coe_eq.mp
    rw [tail_sum hx]
    exact hc t
  have shift (t : T) : (Germ.ofFun (l := atTop) (fun n => v t (n+1))) = ∑ i, S t i • W i := by
    change _ = ∑ i, tailHom x hx _ * _
    rw [← tail_sum hx (S t) (fun i n => v i (n+1))]
    apply Germ.coe_eq.mpr
    have hs := (tendsto_add_atTop_nat 1).eventually (rep t)
    filter_upwards [hs, (eventually_all).2 (fun i : b => eval_substPow hx hk (C t i))] with n hn hn'
    simpa only [S, hn', ← hnext] using hn
  have red (t : b) : V t = ∑ i, D t i • W i := by
    have orig : V t = ∑ j, A t j • (Germ.ofFun (l := atTop) (fun n => v j (n+1)) : Tail) := by
      change _ = ∑ j, tailHom x hx _ * _
      rw [← tail_sum hx (A t) (fun j n => v j (n+1))]
      exact Germ.coe_eq.mpr (hA.mono fun n hn => hn t)
    rw [orig]
    simp_rw [shift, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [D, Finset.sum_smul]
  refine ⟨b, heb, C, D, transitionUnit hi D red, ?_, ?_⟩
  · intro c h
    apply Fintype.linearIndependent_iff.mp hi c
    change ∑ i, tailHom x hx _ * _ = 0
    rw [← tail_sum hx c (fun i : b => v i)]
    exact Germ.coe_eq.mpr h
  · have hd (t : b) : ∀ᶠ n in atTop, v t n = ∑ i : b, (rv (D t i) (x n) : ℂ) * v i (n+1) := by
      apply Germ.coe_eq.mp
      rw [tail_sum hx]
      exact red t
    filter_upwards [eventually_all.2 rep, eventually_all.2 hd,
      eventually_all.2 fun t => eventually_all.2 fun i => avoid_denom hx (C t i),
      eventually_all.2 fun t => eventually_all.2 fun i => (avoid_denom hx (D t i)).and
        (avoid_denom hx (D⁻¹ t i))] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Filter Polynomial Bugeaud32RoundOne
open scoped BigOperators Classical

/-- The arithmetic input needed on an orbit tail. The selected rows are bounded
natural-coefficient series; functional equations and absence of poles are required
only on the common tail. -/
def RegularTailLifting : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (a : I → ℕ → ℕ) (B k : ℕ) (α : ℚ),
    2 ≤ k → 0 < α → α < 1 → (∀ i n, a i n ≤ B) →
    let x := orbit α k
    let u := fun i n => series (a i) (x n)
    ∀ D : Matrix I I (RatFunc ℚ), IsUnit D → IndependentTail x u →
      (∀ᶠ n in atTop, (∀ i, u i n = ∑ j, (rv (D i j) (x n) : ℂ) * u j (n+1)) ∧
        ∀ i j, (D i j).denom.eval (x n) ≠ 0 ∧ (D⁻¹ i j).denom.eval (x n) ≠ 0) →
      ∃ᶠ n in atTop, LinearIndependent (algebraicClosure ℚ ℂ) (fun i => u i n)

private def enlarge {T : Type*} (a : T → ℕ → ℕ) : Option T → ℕ → ℕ
  | none => fun n => if n = 0 then 1 else 0
  | some t => a t

private theorem series_enlarge_none {T : Type*} (a : T → ℕ → ℕ) (z : ℂ) :
    series (enlarge a none) z = 1 := by
  simp [series, enlarge, apply_ite, ite_mul]

private noncomputable def enlargedMatrix {T : Type*} {k : ℕ} (tr : T → Fin k → T) :
    Matrix (Option T) (Option T) (RatFunc ℚ)
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some s, some t => algebraMap ℚ[X] (RatFunc ℚ) (∑ j : Fin k,
      if tr s j = t then X ^ j.val else 0)

private theorem enlarged_step {T : Type*} [Fintype T] {k : ℕ} (a : T → ℕ → ℕ)
    (tr : T → Fin k → T) (q : ℚ)
    (h : ∀ s, series (a s) q = ∑ j : Fin k, (q : ℂ) ^ j.val * series (a (tr s j)) (q ^ k : ℚ)) :
    ∀ t, series (enlarge a t) q = ∑ j : Option T, (rv (enlargedMatrix tr t j) q : ℂ) *
      series (enlarge a j) (q ^ k : ℚ) := by
  intro t
  cases t with
  | none => simp [Fintype.sum_option, enlargedMatrix, rv, series_enlarge_none]
  | some s =>
    simp only [Fintype.sum_option, enlargedMatrix, rv, RatFunc.eval_zero, Rat.cast_zero,
      zero_mul, zero_add, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      eval₂_id, eval_finsetSum, Rat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa [enlarge, apply_ite, ite_mul] using h s

theorem h1_of_regularTailLifting (lift : RegularTailLifting) :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1.H1 := by
  classical
  intro k B hk α hpos hlt a S ha hb hsys hirr halg
  obtain ⟨tr, step⟩ := hsys
  let seq (s : S) := s.val
  let a' := enlarge seq
  let x := orbit α k
  let v := fun (s : Option S) (n : ℕ) => series (a' s) (x n)
  have hk' : 0 < k := by omega
  have hx : Function.Injective x := orbit_injective hpos hlt hk
  have hn (n : ℕ) : x (n+1) = x n ^ k := by simp [x, orbit, pow_succ k, pow_mul]
  have he (n : ℕ) : v none n = 1 := series_enlarge_none seq _
  have hB (s : S) := hb s.val s.property
  have hstep := Bugeaud32RoundOne.complex_step hk' seq hB tr step
  have normx (n : ℕ) : ‖(x n : ℂ)‖ < 1 := by
    have h1 := pow_lt_one₀ hpos.le hlt (pow_pos hk' n).ne'
    have h2 := pow_nonneg hpos.le (k ^ n)
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast h2)]
    exact_mod_cast h1
  have hA (n : ℕ) (t : Option S) : v t n = ∑ j, (rv (enlargedMatrix tr t j) (x n) : ℂ) * v j (n+1) := by
    dsimp only [v, a']
    rw [hn]
    exact enlarged_step seq tr (x n) (fun s => by simpa using hstep s _ (normx n)) t
  obtain ⟨b, heb, C, D, hD, hi, htail⟩ := regularTailBasis hx hk' hn v none he
    (enlargedMatrix tr) (.of_forall hA)
  have hb' (i : b) (n : ℕ) : a' i n ≤ B + 1 := by
    obtain ⟨t, _⟩ := i
    cases t with
    | none => simp [a', enlarge]; split <;> omega
    | some t => exact (hB t n).trans (Nat.le_succ _)
  let deq : DecidableEq (Option S) := fun i j => Classical.propDecidable (i = j)
  have hfreq := @lift b _ (@Subtype.instDecidableEq _ _ deq) (fun i : b => a' i) (B+1) k α hk hpos hlt hb' D hD hi
    (htail.mono fun _ h => ⟨h.2.1, h.2.2.2⟩)
  obtain ⟨L, hL, hc⟩ := (hfreq.and_eventually htail).exists
  let e : b := ⟨none, heb⟩
  have hα : ‖(α : ℂ)‖ < 1 := by simpa [x, orbit] using normx 0
  have ha' : IsAlgebraic ℚ (series a α) := by
    rw [← Complex.ofReal_ratCast, series_real]
    exact halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  obtain ⟨q, hq⟩ := value_of_orbit_basis hk' (fun s => series (seq s)) tr hstep α hα L
    (fun i : b => v i L) e (he L) hL (fun s i => rv (C (some s) i) (x L))
    (fun s => by simpa [v, x, orbit, a', enlarge, Rat.cast_pow] using hc.1 (some s))
    (⟨a, ha⟩ : S) ha'
  change series a α = _ at hq
  rw [← Complex.ofReal_ratCast, series_real] at hq
  exact hirr ⟨q, Complex.ofReal_injective (by simpa using hq.symm)⟩

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open scoped BigOperators Classical PowerSeries

/-- Any complex linear relation among finitely many rational power series descends
coefficientwise, preserving a chosen nonzero coefficient. Applied to the family of
monomial shifts, this is descent for polynomial relations of any fixed degree. -/
theorem descendSeries {J : Type*} [Fintype J] (f : J → PowerSeries ℚ) (w : J → ℂ)
    (j₀ : J) (hw : w j₀ ≠ 0)
    (h : ∑ j, PowerSeries.C (w j) * PowerSeries.map (algebraMap ℚ ℂ) (f j) = 0) :
    ∃ c : J → ℚ, c j₀ = 1 ∧ ∑ j, PowerSeries.C (c j) * f j = 0 := by
  let row (n : ℕ) (j : J) := (f j).coeff n
  let mark (j : J) : ℚ := if j = j₀ then 1 else 0
  have hz (n : ℕ) : ∑ j, row n j • w j = 0 := by
    have hn := congrArg (PowerSeries.coeff (R := ℂ) n) h
    simpa [row, Algebra.smul_def, mul_comm] using hn
  obtain ⟨c, hc, hmark⟩ := Bugeaud32RoundOne.descendConstraints row mark w hz
    (by simpa [mark, ite_smul] using hw)
  refine ⟨c, by simpa [mark, ite_mul] using hmark, ?_⟩
  ext n
  simpa [row, mul_comm] using hc n

/-- A bounded-height integer polynomial vector killing the first N Taylor
coefficients. Its entries are indexed by the state and the monomial degree. -/
theorem auxiliaryTaylorVector {I : Type*} [Fintype I] (f : I → PowerSeries ℤ)
    (M N : ℕ) (hpos : 0 < N) (hdim : N < Fintype.card I * (M + 1)) :
    let J := I × Fin (M + 1)
    let g (j : J) := PowerSeries.X ^ j.2.val * f j.1
    let A : Matrix (Fin N) J ℤ := fun n j => (g j).coeff n.val
    ∃ c : J → ℤ, c ≠ 0 ∧ (∀ n < N, (∑ j, PowerSeries.C (c j) * g j).coeff n = 0) ∧
      ‖c‖ ≤ ((Fintype.card J : ℝ) * max 1 (@norm _ Matrix.seminormedAddCommGroup.toNorm A)) ^
        ((N : ℝ) / ((Fintype.card J : ℝ) - N)) := by
  intro J g A
  obtain ⟨c, hne, hzero, hbound⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by simpa [J] using hdim) (by simpa using hpos)
  refine ⟨c, hne, ?_, by simpa using hbound⟩
  intro n hn
  have hc := congrFun hzero (⟨n, hn⟩ : Fin N)
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul]
  simpa [Matrix.mulVec, dotProduct, A, mul_comm] using hc

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Filter
open scoped Topology

/-- After clearing denominators, identities proved along an orbit tail are identities
on the unit disk. -/
theorem analytic_eq_of_orbit {z : ℂ} {k : ℕ} (hz : ‖z‖ < 1) (hne : z ≠ 0) (hk : 1 < k)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (h : ∀ᶠ n : ℕ in atTop, f (z ^ k ^ n) = g (z ^ k ^ n)) :
    Set.EqOn f g (Metric.ball 0 1) := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg (convex_ball (0 : ℂ) 1).isPreconnected
    (Metric.mem_ball_self zero_lt_one)
  apply mem_closure_of_tendsto ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp
    (tendsto_pow_atTop_atTop_of_one_lt hk))
  exact h.mono fun n hn => ⟨hn, pow_ne_zero _ hne⟩

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Bugeaud32RoundOne Polynomial Filter
open scoped BigOperators Classical

noncomputable def shiftedSeries (a : ℕ → ℕ) (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.X ^ d * PowerSeries.mk (fun n => (a n : ℚ))

private theorem shifted_hasSum {a : ℕ → ℕ} {B : ℕ} (hb : ∀ n, a n ≤ B)
    (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => ((shiftedSeries a d).coeff n : ℂ) * z ^ n) (z ^ d * series a z) := by
  have hs : Summable (fun n => (a n : ℂ) * z ^ n) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (B : ℝ))
    intro n
    simp only [norm_mul, Complex.norm_natCast, norm_pow]
    gcongr
    exact_mod_cast hb n
  apply (hasSum_nat_add_iff' d).mp
  have head : ∑ n ∈ Finset.range d, ((shiftedSeries a d).coeff n : ℂ) * z ^ n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [shiftedSeries, PowerSeries.coeff_X_pow_mul', (Finset.mem_range.mp hn).not_ge]
  rw [head, sub_zero]
  simpa [shiftedSeries, PowerSeries.coeff_X_pow_mul', pow_add, series, mul_left_comm,
    mul_comm, mul_assoc] using hs.hasSum.mul_left (z ^ d)

/-- Rational independence along the orbit rules out even complex polynomial relations
among the power series, in coefficient form up to any prescribed degree. -/
theorem independentShiftedSeries {I : Type*} [Fintype I] (a : I → ℕ → ℕ) {B : ℕ}
    (hb : ∀ i n, a i n ≤ B) (x : ℕ → ℚ) (hx : ∀ n, ‖(x n : ℂ)‖ < 1)
    (hi : IndependentTail x (fun i n => series (a i) (x n))) (M : ℕ)
    (w : I × Fin (M + 1) → ℂ)
    (hw : ∑ j, PowerSeries.C (w j) * PowerSeries.map (algebraMap ℚ ℂ)
      (shiftedSeries (a j.1) j.2.val) = 0) : ∀ j, w j = 0 := by
  intro j₀
  by_contra hn
  let g (j : I × Fin (M+1)) := shiftedSeries (a j.1) j.2.val
  obtain ⟨c, hone, hc⟩ := descendSeries g w j₀ hn hw
  let p (i : I) : ℚ[X] := ∑ d : Fin (M+1), Polynomial.monomial d.val (c (i,d))
  have hz (m : ℕ) : ∑ j, c j * (g j).coeff m = 0 := by
    have h := congrArg (PowerSeries.coeff m) hc
    simpa only [map_sum, PowerSeries.coeff_C_mul, map_zero] using h
  have hp (n : ℕ) : ∑ i, (rv (algebraMap _ (RatFunc ℚ) (p i)) (x n) : ℂ) *
      series (a i) (x n) = 0 := by
    let z : ℂ := x n
    have hsum (j : I × Fin (M+1)) := (shifted_hasSum (hb j.1) j.2.val (hx n)).mul_left (c j : ℂ)
    have h := hasSum_sum (s := Finset.univ) (fun j _ => hsum j)
    have hcoeff (m : ℕ) : ∑ j, (c j : ℂ) * (((g j).coeff m : ℂ) * z ^ m) = 0 := by
      simp_rw [← mul_assoc, ← Rat.cast_mul, ← Finset.sum_mul, ← Rat.cast_sum, hz, Rat.cast_zero,
        zero_mul]
    change HasSum (fun m => ∑ j, (c j : ℂ) * (((g j).coeff m : ℂ) * z ^ m)) _ at h
    simp only [hcoeff] at h
    have hs := h.unique hasSum_zero
    simp only [rv, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, eval₂_id]
    simp only [p, eval_finsetSum, eval_monomial, Rat.cast_sum, Finset.sum_mul, Rat.cast_mul,
      Rat.cast_pow]
    simpa [Fintype.sum_prod_type, mul_assoc, mul_left_comm, mul_comm, z] using hs
  have hzero := hi _ (.of_forall hp) j₀.1
  have hpoly : p j₀.1 = 0 := RatFunc.algebraMap_injective ℚ (by simpa using hzero)
  have hval := congrArg (fun P : ℚ[X] => P.coeff j₀.2.val) hpoly
  have hc0 : c j₀ = 0 := by
    simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hval
  exact one_ne_zero (hone.symm.trans hc0)

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Bugeaud32RoundOne Polynomial Filter
open scoped BigOperators Classical

noncomputable def rowDen {I : Type*} [Fintype I] (r : I → RatFunc ℚ) : ℚ[X] :=
  ∏ j, (r j).denom

noncomputable def rowNum {I : Type*} [Fintype I] [DecidableEq I] (r : I → RatFunc ℚ)
    (j : I) : ℚ[X] := (r j).num * ∏ l ∈ Finset.univ.erase j, (r l).denom

private theorem clear_row {I : Type*} [Fintype I] [DecidableEq I] (r : I → RatFunc ℚ)
    (q : ℚ) (h : ∀ j, (r j).denom.eval q ≠ 0) (j : I) :
    (rowDen r).eval q * rv (r j) q = (rowNum r j).eval q := by
  rw [rowDen, ← Finset.mul_prod_erase Finset.univ (fun l => (r l).denom) (Finset.mem_univ j)]
  simp only [eval_mul, rv, RatFunc.eval, eval₂_id, rowNum]
  field_simp [h]

private theorem polyAnalytic (p : ℚ[X]) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => aeval w p) z := by
  simp_rw [aeval_def, eval₂_eq_eval_map]
  exact (p.map (algebraMap ℚ ℂ)).differentiable.analyticAt z

private theorem norm_rat_lt {q : ℚ} (hp : 0 ≤ q) (hq : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hp)]
  exact_mod_cast hq

/-- A rational row on a tail yields the denominator-cleared functional equation everywhere
in the disk, including at zeros of its common denominator. -/
theorem diskRow_of_tail {I : Type*} [Fintype I] [DecidableEq I] (u : I → ℂ → ℂ) (i : I)
    (hu : ∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 1)) (r : I → RatFunc ℚ)
    {k : ℕ} {α : ℚ} (hk : 1 < k) (hp : 0 < α) (hq : α < 1)
    (hs : ∀ᶠ n in atTop, u i (orbit α k n) =
      ∑ j, (rv (r j) (orbit α k n) : ℂ) * u j (orbit α k (n+1))) :
    ∀ z : ℂ, ‖z‖ < 1 → aeval z (rowDen r) * u i z =
      ∑ j, aeval z (rowNum r j) * u j (z ^ k) := by
  let f (z : ℂ) := aeval z (rowDen r) * u i z
  let g (z : ℂ) := ∑ j, aeval z (rowNum r j) * u j (z ^ k)
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 1) := fun z hz => (polyAnalytic _ z).mul (hu i z hz)
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 1) := by
    intro z hz
    have hnorm : ‖z‖ < 1 := by simpa using hz
    have hzk : z ^ k ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg _) hnorm (by omega : k ≠ 0)
    exact Finset.analyticAt_fun_sum _ fun j _ => (polyAnalytic _ z).mul
      ((hu j _ hzk).comp (f := fun w : ℂ => w ^ k) (analyticAt_id.pow _))
  have hinj := orbit_injective hp hq hk
  have htail : ∀ᶠ n in atTop, f ((α : ℂ) ^ k ^ n) = g ((α : ℂ) ^ k ^ n) := by
    filter_upwards [hs, eventually_all.2 (fun j => avoid_denom hinj (r j))] with n hn hd
    let q := orbit α k n
    have hnext : orbit α k (n+1) = q ^ k := by simp [q, orbit, pow_succ k, pow_mul]
    have castp (p : ℚ[X]) : aeval (q : ℂ) p = ((p.eval q : ℚ) : ℂ) :=
      aeval_algebraMap_apply_eq_algebraMap_eval q p
    rw [show (α : ℂ) ^ k ^ n = (q : ℂ) by simp [q, orbit]]
    dsimp only [f, g]
    rw [hn, hnext, Rat.cast_pow, castp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← Rat.cast_mul, clear_row r q hd, castp]
  intro z hz
  exact analytic_eq_of_orbit (norm_rat_lt hp.le hq) (by exact_mod_cast hp.ne') hk hf hg htail
    (by simpa using hz)

end OMA.Bugeaud32RoundTwo


namespace OMA.Bugeaud32RoundTwo

open Bugeaud32RoundOne Polynomial Filter
open scoped BigOperators Classical

theorem derive_aeval_real_complex (p : ℚ[X]) (z : ℝ) : aeval (z : ℂ) p = ((aeval z p : ℝ) : ℂ) :=
  aeval_algebraMap_apply ℂ z p

theorem derive_aeval_rat_real (p : ℚ[X]) (q : ℚ) : aeval (q : ℝ) p = ((p.eval q : ℚ) : ℝ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval q p

theorem derive_aeval_rat_complex (p : ℚ[X]) (q : ℚ) : aeval (q : ℂ) p = ((p.eval q : ℚ) : ℂ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval q p

theorem derive_h1 : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H1_R1.H1 := by
  intro k B m hk α hpos hlt seq tr hb step
  let a' := enlarge seq
  let x := orbit α k
  let v := fun (s : Option (Fin m)) (n : ℕ) => series (a' s) (x n)
  have hk' : 0 < k := by omega
  have hx : Function.Injective x := orbit_injective hpos hlt hk
  have hn (n : ℕ) : x (n+1) = x n ^ k := by simp [x, orbit, pow_succ k, pow_mul]
  have he (n : ℕ) : v none n = 1 := series_enlarge_none seq _
  have hstep := Bugeaud32RoundOne.complex_step hk' seq hb tr step
  have normx (n : ℕ) : ‖(x n : ℂ)‖ < 1 := by
    have h1 := pow_lt_one₀ hpos.le hlt (pow_pos hk' n).ne'
    have h2 := pow_nonneg hpos.le (k ^ n)
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast h2)]
    exact_mod_cast h1
  have hA (n : ℕ) (t : Option (Fin m)) :
      v t n = ∑ j, (rv (enlargedMatrix tr t j) (x n) : ℂ) * v j (n+1) := by
    dsimp only [v, a']
    rw [hn]
    exact enlarged_step seq tr (x n) (fun s => by simpa using hstep s _ (normx n)) t
  obtain ⟨b, heb, C, D, hD, hi, htail⟩ := regularTailBasis hx hk' hn v none he
    (enlargedMatrix tr) (.of_forall hA)
  have hb' (i : b) (n : ℕ) : a' i n ≤ B + 1 := by
    obtain ⟨t, _⟩ := i
    cases t with
    | none => simp [a', enlarge]; split <;> omega
    | some t => exact (hb t n).trans (Nat.le_succ _)
  have hdisk (i : b) : ∀ z : ℂ, ‖z‖ < 1 → aeval z (rowDen (D i)) * series (a' i) z =
      ∑ j, aeval z (rowNum (D i) j) * series (a' j) (z ^ k) :=
    diskRow_of_tail (fun j : b => series (a' j)) i (fun j => analytic_series (hb' j)) (D i)
      (by omega) hpos hlt (htail.mono fun n h => h.2.1 i)
  let Q0 : ℚ[X] := ∏ i : b, rowDen (D i)
  let A0 : Matrix b b ℚ[X] := fun t s => rowNum (D t) s * ∏ l ∈ Finset.univ.erase t, rowDen (D l)
  have hM0 (i : b) (w : ℂ) (hw : ‖w‖ < 1) :
      aeval w Q0 * series (a' i) w = ∑ j, aeval w (A0 i j) * series (a' j) (w ^ k) := by
    have h := hdisk i w hw
    dsimp only [Q0, A0]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => rowDen (D l)) (Finset.mem_univ i)]
    simp only [map_mul]
    rw [mul_comm (aeval w (rowDen (D i))), mul_assoc, h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hden (t s : b) : algebraMap ℚ[X] (RatFunc ℚ) (D t s).num =
      D t s * algebraMap ℚ[X] (RatFunc ℚ) (D t s).denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))).mp (RatFunc.num_div_denom _)
  have hentry (t s : b) :
      algebraMap ℚ[X] (RatFunc ℚ) (A0 t s) = algebraMap ℚ[X] (RatFunc ℚ) Q0 * D t s := by
    dsimp only [A0, Q0]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => rowDen (D l)) (Finset.mem_univ t)]
    simp only [rowNum, rowDen, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => algebraMap ℚ[X] (RatFunc ℚ) (D t j).denom)
      (Finset.mem_univ s)]
    rw [hden]
    ring
  have hQ0 : Q0 ≠ 0 := by
    dsimp only [Q0]
    simp only [rowDen]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _
  have hD' : IsUnit D := by convert hD
  have hdetD : D.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det D).mp hD').ne_zero
  have hdet : A0.det ≠ 0 := by
    intro h0
    have hmap : (algebraMap ℚ[X] (RatFunc ℚ)).mapMatrix A0 = algebraMap ℚ[X] (RatFunc ℚ) Q0 • D := by
      ext t s
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      exact hentry t s
    have h1 := RingHom.map_det (algebraMap ℚ[X] (RatFunc ℚ)) A0
    rw [h0, map_zero, hmap, Matrix.det_smul] at h1
    exact mul_ne_zero (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hQ0)) hdetD h1.symm
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((avoid_polynomial hx hQ0).and (avoid_polynomial hx hdet))
  obtain ⟨R, hRL, hR⟩ := ((eventually_ge_atTop L).and htail).exists
  let eb : b ≃ Fin (Fintype.card b) := Fintype.equivFin b
  choose row hrow using fun i : Fin m =>
    Bugeaud32RoundOne.commonDepth hk' (fun s => series (seq s)) tr hstep R 0 i
  have hxR : x R = α ^ k ^ R := rfl
  refine ⟨Fintype.card b, R, B + 1, fun t => a' (eb.symm t),
    fun i t => ∑ s, (row i s).eval α * rv (C (some s) (eb.symm t)) (x R),
    Q0, A0.submatrix eb.symm eb.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro t n
    exact hb' (eb.symm t) n
  · intro i
    have hα : ‖(α : ℂ)‖ < 1 := by simpa [x, orbit] using normx 0
    have h := hrow i (α : ℂ) hα
    simp only [pow_zero, pow_one, zero_add] at h
    have hv (s : Fin m) : series (seq s) ((α : ℂ) ^ k ^ R) =
        ∑ j : b, (rv (C (some s) j) (x R) : ℂ) * series (a' j) (x R) := by
      simpa [v, x, orbit, a', enlarge, Rat.cast_pow] using hR.1 (some s)
    have key : series (seq i) (α : ℂ) = ∑ t : Fin (Fintype.card b),
        (((∑ s, (row i s).eval α * rv (C (some s) (eb.symm t)) (x R) : ℚ)) : ℂ) *
          series (a' (eb.symm t)) ((α ^ k ^ R : ℚ) : ℂ) := by
      rw [h]
      simp_rw [hv, Finset.mul_sum]
      rw [Finset.sum_comm]
      symm
      apply Fintype.sum_equiv eb.symm
      intro t
      rw [Rat.cast_sum, Finset.sum_mul, hxR]
      apply Finset.sum_congr rfl
      intro s _
      rw [derive_aeval_rat_complex]
      push_cast
      ring
    have e1 := series_real (seq i) (α : ℝ)
    have e2 (t : Fin (Fintype.card b)) := series_real (a' (eb.symm t)) ((α ^ k ^ R : ℚ) : ℝ)
    apply Complex.ofReal_injective
    rw [← e1, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, ← e2]
    exact key
  · intro P hP t
    have hxpos (n : ℕ) : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast pow_pos hpos _
    have hxlt (n : ℕ) : (x n : ℝ) < 1 := by
      exact_mod_cast pow_lt_one₀ hpos.le hlt (pow_pos hk' n).ne'
    have hev (n : ℕ) : ∑ j : b, (rv ((fun j => algebraMap ℚ[X] (RatFunc ℚ) (P (eb j))) j) (x n) : ℂ) *
        v j n = 0 := by
      have hz : |((x n : ℚ) : ℝ)| < 1 := by rw [abs_of_pos (hxpos n)]; exact hxlt n
      have h := hP (x n) hz
      have h' := congrArg (fun y : ℝ => (y : ℂ)) h
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero, derive_aeval_rat_real] at h'
      simp_rw [← series_real] at h'
      refine Eq.trans ?_ h'
      apply Fintype.sum_equiv eb
      intro j
      simp only [rv, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, eval₂_id,
        Equiv.symm_apply_apply]
      rfl
    have h0 := hi (fun j => algebraMap ℚ[X] (RatFunc ℚ) (P (eb j))) (.of_forall hev) (eb.symm t)
    simp only [Equiv.apply_symm_apply] at h0
    exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp h0
  · intro t z hz
    have hz' : ‖(z : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have h := hM0 (eb.symm t) z hz'
    simp_rw [derive_aeval_real_complex, ← Complex.ofReal_pow, series_real] at h
    norm_cast at h
    rw [h]
    apply Fintype.sum_equiv eb
    intro j
    simp [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  · intro n
    have hxRn : (α ^ k ^ R) ^ k ^ n = x (R + n) := by simp [x, orbit, pow_add, pow_mul]
    rw [hxRn, Matrix.det_submatrix_equiv_self]
    exact hL (R + n) (by omega)

end OMA.Bugeaud32RoundTwo

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H1_R1.H1 :=
  OMA.Bugeaud32RoundTwo.derive_h1
