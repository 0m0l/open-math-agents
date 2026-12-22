import OMAStatements.S_mo_239100
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Localization.Integral
import Mathlib.NumberTheory.SiegelsLemma

namespace OMA.R_mo_239100_R1
open OMA.S_mo_239100 Filter

/-- A common positive frequency would be algebraic. -/
def H1 : Prop :=
  ∀ (n m k : ℕ) (z : ℝ), 2 ≤ n → m < k → 0 < z →
    ∀ b : Bool, boundary b n m z = 0 → boundary b n k z = 0 → IsAlgebraic ℚ z

/-- Independence of J₀(z) and J₁(z)/z at positive algebraic arguments. -/
def H2 : Prop :=
  ∀ z : ℝ, 0 < z → IsAlgebraic ℚ z → ∀ a b : ℝ, IsAlgebraic ℚ a → IsAlgebraic ℚ b →
    a * radial 2 0 z + b * radial 2 1 z = 0 → a = 0 ∧ b = 0

/-- Corresponding sine and cosine case in dimension three. -/
def H3 : Prop :=
  ∀ z : ℝ, 0 < z → IsAlgebraic ℚ z → ∀ a b : ℝ, IsAlgebraic ℚ a → IsAlgebraic ℚ b →
    a * radial 3 0 z + b * radial 3 1 z = 0 → a = 0 ∧ b = 0


lemma dp {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < den n k := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact Finset.prod_pos fun i _ => by positivity

private lemma ds (n k : ℕ) : den n (k+1) = den n k * (n + 2 * (k : ℝ)) := by
  simp [den, Finset.prod_range_succ]

private lemma shift {n : ℕ} (hn : 2 ≤ n) (m j : ℕ) (z : ℝ) :
    term n m z (j+1) * (2 * ((j:ℝ)+1) * (n + 2 * ((m:ℝ)+j))) =
      -z^2 * term n m z j := by
  have ha := dp hn (m+j)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : 0 < (j.factorial : ℝ) := by positivity
  unfold term
  rw [← Nat.add_assoc, ds, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma bound {n : ℕ} (hn : 2 ≤ n) (m j : ℕ) (z : ℝ)
    (h : 2*z^2 ≤ (m : ℝ)+j) :
    ‖term n m z (j+1)‖ ≤ (1/4:ℝ) * ‖term n m z j‖ := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  let d := 2 * ((j:ℝ)+1) * (n + 2 * ((m:ℝ)+j))
  have hd : 0 < d := by unfold d; positivity
  have he := congrArg (fun r : ℝ => ‖r‖) (shift hn m j z)
  change ‖term n m z (j+1) * d‖ = _ at he
  rw [norm_mul, Real.norm_of_nonneg hd.le, norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg z)] at he
  apply le_of_mul_le_mul_right _ hd
  rw [he, mul_right_comm (1/4:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  unfold d
  nlinarith [mul_nonneg hj (show 0 ≤ (n:ℝ) + 2 * ((m:ℝ)+j) by positivity)]

lemma convT {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (z : ℝ) : Summable (term n m z) := by
  apply summable_of_ratio_norm_eventually_le (show (1/4:ℝ) < 1 by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*z^2)
  filter_upwards [eventually_ge_atTop N] with j hj
  apply bound hn
  have : (N:ℝ) ≤ j := by exact_mod_cast hj
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma stepTerm {n : ℕ} (hn : 2 ≤ n) (m j : ℕ) (z : ℝ) :
    term n m z j = ((n:ℝ)+2*m+2*j)*term n (m+1) z j := by
  have ha := dp hn (m+j)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold term
  rw [show m+1+j=m+j+1 by omega, ds]
  push_cast
  rw [show (n:ℝ)+2*m+2*j=n+2*((m:ℝ)+j) by ring]
  field_simp

lemma recF {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (z : ℝ) :
    radial n m z = ((n:ℝ)+2*m)*radial n (m+1) z - z^2*radial n (m+2) z := by
  have hs := (summable_nat_add_iff 1).mpr (convT hn (m+1) z)
  have ht := convT hn (m+2) z
  unfold radial
  rw [(convT hn m z).tsum_eq_zero_add, (convT hn (m+1) z).tsum_eq_zero_add,
    stepTerm hn m 0, Nat.cast_zero, mul_zero, add_zero, mul_add, add_sub_assoc,
    ← hs.tsum_mul_left, ← ht.tsum_mul_left, ← (hs.mul_left _).tsum_sub (ht.mul_left _)]
  congr 1
  apply tsum_congr
  intro j
  rw [stepTerm hn m (j+1)]
  have he : 2*((j:ℝ)+1)*term n (m+1) z (j+1) = -z^2*term n (m+2) z j := by
    unfold term
    rw [show m+1+(j+1)=m+2+j by omega, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  push_cast
  linear_combination he

private lemma changeDim {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (z : ℝ) :
    radial (n+2) m z = (n:ℝ) * radial n (m+1) z := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he (k : ℕ) : den n (k+1) = n * den (n+2) k := by
    induction k with
    | zero => simp [den]
    | succ k ih =>
      rw [ds n (k+1), ih, ds (n+2)]
      push_cast
      ring
  unfold radial
  rw [← (convT hn (m+1) z).tsum_mul_left]
  apply tsum_congr
  intro j
  unfold term
  rw [show m+1+j=m+j+1 by omega, he]
  field_simp

set_option maxHeartbeats 1200000 in
private lemma independent (h2 : H2) (h3 : H3) {z : ℝ} (hz : 0 < z) (hal : IsAlgebraic ℚ z)
    (n m : ℕ) (hn : 2 ≤ n) :
    ∀ a b : ℝ, IsAlgebraic ℚ a → IsAlgebraic ℚ b →
      a * radial n m z + b * radial n (m+1) z = 0 → a = 0 ∧ b = 0 := by
  let P := fun i j : ℕ => ∀ a b : ℝ, IsAlgebraic ℚ a → IsAlgebraic ℚ b →
    a * radial i j z + b * radial i (j+1) z = 0 → a = 0 ∧ b = 0
  have step (i j : ℕ) (hi : 2 ≤ i) (h : P i j) : P i (j+1) := by
    intro a b ha hb he
    have hc : IsAlgebraic ℚ ((i:ℝ)+2*j) := by
      exact_mod_cast (isAlgebraic_natCast (R:=ℚ) (A:=ℝ) (i+2*j))
    obtain ⟨hu,hv⟩ := h (-b) (z^2*a + b*((i:ℝ)+2*j)) hb.neg
      (((hal.pow 2).mul ha).add (hb.mul hc)) (by
        rw [recF hi j z]
        linear_combination z^2 * he)
    have hzero := neg_eq_zero.mp hu
    rw [hzero, zero_mul, add_zero] at hv
    exact ⟨(mul_eq_zero.mp hv).resolve_left (by positivity),hzero⟩
  have base : P n 0 := by
    induction n using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i = 2
      · subst i; exact h2 z hz hal
      by_cases g : i = 3
      · subst i; exact h3 z hz hal
      obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
      have hk : 2 ≤ k := by omega
      have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hs := step k 0 hk (ih k (by omega) hk)
      intro a b ha hb he
      rw [changeDim hk, changeDim hk] at he
      apply hs a b ha hb
      apply (mul_eq_zero.mp (show (k:ℝ) * (a * radial k 1 z + b * radial k 2 z) = 0 by
        linear_combination he)).resolve_left hp.ne'
  change P n m
  induction m with
  | zero => exact base
  | succ m ih => exact step n m hn ih

private lemma exclude (h2 : H2) (h3 : H3) {z : ℝ} (hz : 0 < z) (ha : IsAlgebraic ℚ z)
    (n m : ℕ) (hn : 2 ≤ n) (b : Bool) (he : boundary b n m z = 0) : False := by
  have h := independent h2 h3 hz ha n m hn
  cases b with
  | false =>
    change radial n m z = 0 at he
    exact one_ne_zero (h 1 0 isAlgebraic_one isAlgebraic_zero (by simp [he])).1
  | true =>
    change (m:ℝ)*radial n m z - z^2*radial n (m+1) z = 0 at he
    have hh := (h m (-z^2) (isAlgebraic_natCast m) (ha.pow 2).neg (by linarith)).2
    exact (by positivity : z^2 ≠ 0) (neg_eq_zero.mp hh)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_239100.main := by
  intro h1 h2 h3 n hn b m k hne
  rw [Set.disjoint_left]
  intro lam hm hk
  rcases hm with ⟨_,rfl,rfl⟩ | ⟨z,hz,rfl,hm⟩
  · rcases hk with ⟨_,rfl,_⟩ | ⟨w,hw,he,_⟩
    · exact hne rfl
    · nlinarith
  · rcases hk with ⟨_,_,he⟩ | ⟨w,hw,he,hk⟩
    · nlinarith
    have : z = w := by nlinarith
    subst w
    apply exclude h2 h3 hz _ n m hn b hm
    rcases lt_or_gt_of_ne hne with h | h
    · exact h1 n m k z hn h hz b hm hk
    · exact h1 n k m z hn h hz b hk hm

end OMA.R_mo_239100_R1

namespace BallResearch
open OMA.R_mo_239100_R1
open OMA.S_mo_239100 Polynomial Filter
noncomputable def besselPolyStep (ν : ℚ) (pq : Polynomial ℚ × Polynomial ℚ) :
    Polynomial ℚ × Polynomial ℚ :=
  let P' := Polynomial.C ν * pq.1 - pq.2
  let Q' := Polynomial.X ^ 2 * pq.1 - Polynomial.C (ν + 1) * P'
  (P', Q')

/-- d-step cleared-denominator polynomial transfer starting from initial vector (p0, q0) at
    base index nu. -/
noncomputable def besselPolyIter (ν : ℚ) (p0 q0 : Polynomial ℚ) :
    ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (p0, q0)
  | d + 1 => besselPolyStep (ν + (d : ℚ)) (besselPolyIter ν p0 q0 d)

/-- Dirichlet transfer polynomial D_{n,m,d} in Q[z] (starts at (J_nu, z J_nu') = (0, 1)). -/
noncomputable def dirichletPoly (n m d : ℕ) : Polynomial ℚ :=
  let ν : ℚ := (m : ℚ) + ((n : ℚ) - 2) / 2
  (besselPolyIter ν 0 1 d).1

/-- Neumann transfer polynomial N_{n,m,d} in Q[z] (starts at (J_nu, z J_nu') = (1, -c)
    with c = 1 - n/2, and outputs c * P_d + Q_d). -/
noncomputable def neumannPoly (n m d : ℕ) : Polynomial ℚ :=
  let ν : ℚ := (m : ℚ) + ((n : ℚ) - 2) / 2
  let c : ℚ := (2 - (n : ℚ)) / 2
  let pq := besselPolyIter ν 1 (Polynomial.C (-c)) d
  Polynomial.C c * pq.1 + pq.2

/-- A real Bessel family for dimension n >= 2 at a point z > 0: values J_k = J_{k+(n-2)/2}(z)
    and derivatives J'_k = J'_{k+(n-2)/2}(z) satisfying the standard Bessel recurrence
    relations and ODE non-degeneracy (J_k, J'_k) != (0, 0). -/
structure BesselAtPoint (n : ℕ) (z : ℝ) where
  J : ℕ → ℝ
  dJ : ℕ → ℝ
  rec_val : ∀ k : ℕ,
    J (k + 1) = (((k : ℚ) + ((n : ℚ) - 2) / 2 : ℚ) : ℝ) / z * J k - dJ k
  rec_deriv : ∀ k : ℕ,
    z * dJ (k + 1) = z * J k - ((((k : ℚ) + ((n : ℚ) - 2) / 2 : ℚ) + 1 : ℚ) : ℝ) * J (k + 1)
  nondeg : ∀ k : ℕ, J k ≠ 0 ∨ dJ k ≠ 0

private lemma eval_zero_besselPolyStep (ν : ℚ) (pq : Polynomial ℚ × Polynomial ℚ) :
    (besselPolyStep ν pq).1.eval 0 = ν * pq.1.eval 0 - pq.2.eval 0 ∧
    (besselPolyStep ν pq).2.eval 0 = -(ν + 1) * (besselPolyStep ν pq).1.eval 0 := by
  simp [besselPolyStep]; ring

private lemma dirichlet_eval_zero (ν : ℚ) (hν : 0 ≤ ν) :
    ∀ d : ℕ, 1 ≤ d →
      (besselPolyIter ν 0 1 d).1.eval 0 < 0 ∧
      (besselPolyIter ν 0 1 d).2.eval 0 = -(ν + (d : ℚ)) * (besselPolyIter ν 0 1 d).1.eval 0 := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [besselPolyIter, besselPolyStep, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one,
        eval_sub, eval_mul, eval_C, eval_zero, eval_one, eval_pow, eval_X]
      constructor <;> linarith
    | succ j =>
      obtain ⟨hP, hQ⟩ := ih (Nat.succ_le_succ (Nat.zero_le j))
      have hstep := eval_zero_besselPolyStep (ν + ((j + 1 : ℕ) : ℚ))
        (besselPolyIter ν 0 1 (j + 1))
      have hP' : (besselPolyIter ν 0 1 (j + 2)).1.eval 0 =
          2 * (ν + ((j + 1 : ℕ) : ℚ)) * (besselPolyIter ν 0 1 (j + 1)).1.eval 0 := by
        change (besselPolyStep (ν + ((j + 1 : ℕ) : ℚ)) (besselPolyIter ν 0 1 (j + 1))).1.eval 0 = _
        rw [hstep.1, hQ]
        ring
      have hpos : 0 < ν + ((j + 1 : ℕ) : ℚ) := by
        have hj : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
        linarith
      constructor
      · rw [hP']
        nlinarith
      · change (besselPolyStep (ν + ((j + 1 : ℕ) : ℚ)) (besselPolyIter ν 0 1 (j + 1))).2.eval 0 = _
        rw [hstep.2]
        have hcast : ν + ((j + 1 : ℕ) : ℚ) + 1 = ν + ((j + 2 : ℕ) : ℚ) := by push_cast; ring
        rw [hcast]
        rfl

private lemma neumann_pos_m_eval_zero (ν c : ℚ) (hν : 0 ≤ ν) (hm : 0 < ν + c) :
    ∀ d : ℕ, 1 ≤ d →
      0 < (besselPolyIter ν 1 (Polynomial.C (-c)) d).1.eval 0 ∧
      (besselPolyIter ν 1 (Polynomial.C (-c)) d).2.eval 0 =
        -(ν + (d : ℚ)) * (besselPolyIter ν 1 (Polynomial.C (-c)) d).1.eval 0 := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [besselPolyIter, besselPolyStep, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one,
        eval_sub, eval_mul, eval_C, eval_one, eval_pow, eval_X]
      constructor <;> linarith
    | succ j =>
      obtain ⟨hP, hQ⟩ := ih (Nat.succ_le_succ (Nat.zero_le j))
      have hstep := eval_zero_besselPolyStep (ν + ((j + 1 : ℕ) : ℚ))
        (besselPolyIter ν 1 (Polynomial.C (-c)) (j + 1))
      have hP' : (besselPolyIter ν 1 (Polynomial.C (-c)) (j + 2)).1.eval 0 =
          2 * (ν + ((j + 1 : ℕ) : ℚ)) *
            (besselPolyIter ν 1 (Polynomial.C (-c)) (j + 1)).1.eval 0 := by
        change (besselPolyStep (ν + ((j + 1 : ℕ) : ℚ))
          (besselPolyIter ν 1 (Polynomial.C (-c)) (j + 1))).1.eval 0 = _
        rw [hstep.1, hQ]
        ring
      have hpos : 0 < ν + ((j + 1 : ℕ) : ℚ) := by
        have hj : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
        linarith
      constructor
      · rw [hP']
        nlinarith
      · change (besselPolyStep (ν + ((j + 1 : ℕ) : ℚ))
          (besselPolyIter ν 1 (Polynomial.C (-c)) (j + 1))).2.eval 0 = _
        rw [hstep.2]
        have hcast : ν + ((j + 1 : ℕ) : ℚ) + 1 = ν + ((j + 2 : ℕ) : ℚ) := by push_cast; ring
        rw [hcast]
        rfl

private lemma besselPolyStep_scale (ν : ℚ) (f : Polynomial ℚ) (pq : Polynomial ℚ × Polynomial ℚ) :
    besselPolyStep ν (f * pq.1, f * pq.2) =
      (f * (besselPolyStep ν pq).1, f * (besselPolyStep ν pq).2) := by
  simp only [besselPolyStep, Prod.mk.injEq]
  constructor <;> ring

private lemma besselPolyIter_scale (ν : ℚ) (f p0 q0 : Polynomial ℚ) (k : ℕ) :
    besselPolyIter ν (f * p0) (f * q0) k =
      (f * (besselPolyIter ν p0 q0 k).1, f * (besselPolyIter ν p0 q0 k).2) := by
  induction k with
  | zero => simp [besselPolyIter]
  | succ j ih =>
    simp only [besselPolyIter]
    rw [ih, besselPolyStep_scale]

private lemma besselPolyIter_shift (ν : ℚ) (p0 q0 : Polynomial ℚ) (k : ℕ) :
    besselPolyIter ν p0 q0 (k + 1) =
      besselPolyIter (ν + 1) (besselPolyStep ν (p0, q0)).1 (besselPolyStep ν (p0, q0)).2 k := by
  induction k with
  | zero => simp [besselPolyIter]
  | succ j ih =>
    change besselPolyStep (ν + ((j + 1 : ℕ) : ℚ)) (besselPolyIter ν p0 q0 (j + 1)) =
      besselPolyStep (ν + 1 + (j : ℚ)) _
    rw [ih]
    have hcast : ν + ((j + 1 : ℕ) : ℚ) = ν + 1 + (j : ℚ) := by push_cast; ring
    rw [hcast]

set_option maxHeartbeats 1200000 in
lemma part1_nonzero (n m d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    dirichletPoly n m d ≠ 0 ∧ neumannPoly n m d ≠ 0 := by
  let ν : ℚ := (m : ℚ) + ((n : ℚ) - 2) / 2
  let c : ℚ := (2 - (n : ℚ)) / 2
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hν : 0 ≤ ν := by
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    dsimp only [ν]
    linarith
  constructor
  · intro hz
    have hlt := (dirichlet_eval_zero ν hν d hd).1
    have h0 : (dirichletPoly n m d).eval 0 = 0 := by rw [hz]; simp
    exact ne_of_lt hlt h0
  · cases m with
    | zero =>
      have hνc : ν + c = 0 := by dsimp only [ν, c]; ring
      have hstep0 : besselPolyStep ν (1, Polynomial.C (-c)) = (0, Polynomial.X ^ 2) := by
        simp only [besselPolyStep, mul_one, Prod.mk.injEq]
        have h1 : Polynomial.C ν - Polynomial.C (-c) = 0 := by
          rw [← map_sub, show ν - -c = ν + c by ring, hνc, map_zero]
        rw [h1]
        constructor
        · rfl
        · ring
      cases d with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          have hN1 : neumannPoly n 0 1 = Polynomial.X ^ 2 := by
            dsimp only [neumannPoly, besselPolyIter]
            change Polynomial.C c * (besselPolyStep (ν + (0 : ℕ)) (1, Polynomial.C (-c))).1 +
              (besselPolyStep (ν + (0 : ℕ)) (1, Polynomial.C (-c))).2 = Polynomial.X ^ 2
            simp only [Nat.cast_zero, add_zero, hstep0, mul_zero, zero_add]
          rw [hN1]
          intro hz
          have h1 := congrArg (Polynomial.eval 1) hz
          norm_num at h1
        | succ j =>
          have hiter : besselPolyIter ν 1 (Polynomial.C (-c)) (j + 2) =
              (Polynomial.X ^ 2 * (besselPolyIter (ν + 1) 0 1 (j + 1)).1,
               Polynomial.X ^ 2 * (besselPolyIter (ν + 1) 0 1 (j + 1)).2) := by
            rw [besselPolyIter_shift, hstep0]
            simpa only [mul_zero, mul_one] using besselPolyIter_scale (ν + 1) (Polynomial.X ^ 2) 0 1 (j + 1)
          have hN : neumannPoly n 0 (j + 2) =
              Polynomial.X ^ 2 *
                (Polynomial.C c * (besselPolyIter (ν + 1) 0 1 (j + 1)).1 +
                  (besselPolyIter (ν + 1) 0 1 (j + 1)).2) := by
            dsimp only [neumannPoly]
            change Polynomial.C c * (besselPolyIter ν 1 (Polynomial.C (-c)) (j + 2)).1 +
              (besselPolyIter ν 1 (Polynomial.C (-c)) (j + 2)).2 = _
            rw [hiter]
            ring
          rw [hN]
          intro hz
          have hX2 : (Polynomial.X ^ 2 : Polynomial ℚ) ≠ 0 := by
            intro hx
            have h1 := congrArg (Polynomial.eval 1) hx
            norm_num at h1
          have hfac : Polynomial.C c * (besselPolyIter (ν + 1) 0 1 (j + 1)).1 +
              (besselPolyIter (ν + 1) 0 1 (j + 1)).2 = 0 :=
            (mul_eq_zero.mp hz).resolve_left hX2
          have heval0 := congrArg (Polynomial.eval 0) hfac
          simp only [eval_add, eval_mul, eval_C, eval_zero] at heval0
          obtain ⟨hP, hQ⟩ := dirichlet_eval_zero (ν + 1) (by linarith) (j + 1) (Nat.succ_pos j)
          rw [hQ] at heval0
          have hcoeff : c - (ν + 1 + ((j + 1 : ℕ) : ℚ)) < 0 := by
            have hj0 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
            dsimp only [ν, c]
            push_cast
            linarith
          nlinarith
    | succ m' =>
      have hmpos : 0 < ν + c := by
        dsimp only [ν, c]
        have : (0 : ℚ) < ((m' + 1 : ℕ) : ℚ) := by positivity
        linarith
      obtain ⟨hP, hQ⟩ := neumann_pos_m_eval_zero ν c hν hmpos d hd
      intro hz
      have heval0 := congrArg (Polynomial.eval 0) hz
      dsimp only [neumannPoly] at heval0
      simp only [eval_add, eval_mul, eval_C, eval_zero] at heval0
      change c * (besselPolyIter ν 1 (Polynomial.C (-c)) d).1.eval 0 +
          (besselPolyIter ν 1 (Polynomial.C (-c)) d).2.eval 0 = 0 at heval0
      rw [hQ] at heval0
      have hcoeff : c - (ν + (d : ℚ)) < 0 := by
        have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
        dsimp only [ν, c]
        linarith
      nlinarith

private lemma bessel_iter_eval
    (n m : ℕ) (z : ℝ) (hz : z ≠ 0) (B : BesselAtPoint n z)
    (α : ℝ) (p0 q0 : Polynomial ℚ)
    (hp0 : B.J m = α * Polynomial.aeval z p0)
    (hq0 : z * B.dJ m = α * Polynomial.aeval z q0) :
    ∀ d : ℕ,
      let ν : ℚ := (m : ℚ) + ((n : ℚ) - 2) / 2
      let pq := besselPolyIter ν p0 q0 d
      z ^ d * B.J (m + d) = α * Polynomial.aeval z pq.1 ∧
      z ^ d * (z * B.dJ (m + d)) = α * Polynomial.aeval z pq.2 := by
  intro d
  induction d with
  | zero =>
    simp [besselPolyIter, hp0, hq0]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    let ν : ℚ := (m : ℚ) + ((n : ℚ) - 2) / 2
    have hνk : (((m + k : ℕ) : ℚ) + ((n : ℚ) - 2) / 2 : ℚ) = ν + (k : ℚ) := by
      dsimp only [ν]; push_cast; ring
    have hrec1 := B.rec_val (m + k)
    have hrec2 := B.rec_deriv (m + k)
    rw [hνk] at hrec1 hrec2
    have hP : z ^ (k + 1) * B.J (m + (k + 1)) =
        α * Polynomial.aeval z (besselPolyIter ν p0 q0 (k + 1)).1 := by
      have hJ : z * B.J (m + k + 1) = ((ν + (k : ℚ) : ℚ) : ℝ) * B.J (m + k) - z * B.dJ (m + k) := by
        rw [hrec1]
        field_simp [hz]
      calc z ^ (k + 1) * B.J (m + (k + 1))
          = z ^ k * (z * B.J (m + k + 1)) := by rw [← add_assoc]; ring
        _ = ((ν + (k : ℚ) : ℚ) : ℝ) * (z ^ k * B.J (m + k)) -
              z ^ k * (z * B.dJ (m + k)) := by rw [hJ]; ring
        _ = ((ν + (k : ℚ) : ℚ) : ℝ) * (α * Polynomial.aeval z (besselPolyIter ν p0 q0 k).1) -
              (α * Polynomial.aeval z (besselPolyIter ν p0 q0 k).2) := by rw [ih1, ih2]
        _ = α * Polynomial.aeval z (besselPolyIter ν p0 q0 (k + 1)).1 := by
            simp only [besselPolyIter, besselPolyStep, map_sub, map_mul, Polynomial.aeval_C]
            change _ = α * (((ν + (k : ℚ) : ℚ) : ℝ) *
              Polynomial.aeval z (besselPolyIter ν p0 q0 k).1 -
              Polynomial.aeval z (besselPolyIter ν p0 q0 k).2)
            ring
    refine ⟨hP, ?_⟩
    calc z ^ (k + 1) * (z * B.dJ (m + (k + 1)))
        = z ^ (k + 1) * (z * B.J (m + k) - ((ν + (k : ℚ) + 1 : ℚ) : ℝ) * B.J (m + k + 1)) := by
          rw [← add_assoc, hrec2]
      _ = z ^ 2 * (z ^ k * B.J (m + k)) -
            ((ν + (k : ℚ) + 1 : ℚ) : ℝ) * (z ^ (k + 1) * B.J (m + (k + 1))) := by
          rw [← add_assoc]; ring
      _ = z ^ 2 * (α * Polynomial.aeval z (besselPolyIter ν p0 q0 k).1) -
            ((ν + (k : ℚ) + 1 : ℚ) : ℝ) *
              (α * Polynomial.aeval z (besselPolyIter ν p0 q0 (k + 1)).1) := by
          rw [ih1, hP]
      _ = α * Polynomial.aeval z (besselPolyIter ν p0 q0 (k + 1)).2 := by
          simp only [besselPolyIter, besselPolyStep, map_sub, map_mul, map_pow,
            Polynomial.aeval_X, Polynomial.aeval_C]
          change _ = α * (z ^ 2 * Polynomial.aeval z (besselPolyIter ν p0 q0 k).1 -
            ((ν + (k : ℚ) + 1 : ℚ) : ℝ) *
              (((ν + (k : ℚ) : ℚ) : ℝ) * Polynomial.aeval z (besselPolyIter ν p0 q0 k).1 -
                Polynomial.aeval z (besselPolyIter ν p0 q0 k).2))
          rw [show algebraMap ℚ ℝ (ν + (k : ℚ)) = ((ν + (k : ℚ) : ℚ) : ℝ) from rfl]
          ring

private lemma part2_algebraic
    (n m m' : ℕ) (z : ℝ) (_hn : 2 ≤ n) (hmm' : m < m') (hz : 0 < z) (B : BesselAtPoint n z) :
    ((B.J m = 0 ∧ B.J m' = 0) → aeval z (dirichletPoly n m (m'-m)) = 0) ∧
    ((z * B.dJ m + (((2 - (n : ℚ)) / 2 : ℚ) : ℝ) * B.J m = 0 ∧
      z * B.dJ m' + (((2 - (n : ℚ)) / 2 : ℚ) : ℝ) * B.J m' = 0) →
      aeval z (neumannPoly n m (m'-m)) = 0) := by
  let d : ℕ := m' - m
  have hmd : m + d = m' := by omega
  have hzne : z ≠ 0 := ne_of_gt hz
  constructor
  · rintro ⟨hJm, hJm'⟩
    have hdJne : B.dJ m ≠ 0 := (B.nondeg m).resolve_left (not_not.mpr hJm)
    have hα : z * B.dJ m ≠ 0 := mul_ne_zero hzne hdJne
    have hev := (bessel_iter_eval n m z hzne B (z * B.dJ m) 0 1
      (by simp [hJm]) (by simp) d).1
    rw [hmd, hJm', mul_zero] at hev
    have hroot : Polynomial.aeval z (dirichletPoly n m d) = 0 :=
      (mul_eq_zero.mp hev.symm).resolve_left hα
    exact hroot
  · rintro ⟨hNm, hNm'⟩
    let c : ℚ := (2 - (n : ℚ)) / 2
    have hJm_ne : B.J m ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hNm
      have hd0 : B.dJ m = 0 := (mul_eq_zero.mp hNm).resolve_left hzne
      exact (B.nondeg m).elim (fun h => h h0) (fun h => h hd0)
    have hq0 : z * B.dJ m = B.J m * Polynomial.aeval z (Polynomial.C (-c)) := by
      simp only [Polynomial.aeval_C, map_neg]
      change z * B.dJ m = B.J m * (-(c : ℝ))
      linarith
    obtain ⟨hev1, hev2⟩ := bessel_iter_eval n m z hzne B (B.J m) 1 (Polynomial.C (-c))
      (by simp) hq0 d
    rw [hmd] at hev1 hev2
    have hcomb : z ^ d * (z * B.dJ m' + (c : ℝ) * B.J m') =
        B.J m * Polynomial.aeval z (neumannPoly n m d) := by
      have h1 : (c : ℝ) * (z ^ d * B.J m') + z ^ d * (z * B.dJ m') =
          (c : ℝ) * (B.J m * Polynomial.aeval z (besselPolyIter ((m : ℚ) + ((n : ℚ) - 2) / 2)
            1 (Polynomial.C (-c)) d).1) +
          B.J m * Polynomial.aeval z (besselPolyIter ((m : ℚ) + ((n : ℚ) - 2) / 2)
            1 (Polynomial.C (-c)) d).2 := by
        rw [hev1, hev2]
      dsimp only [neumannPoly]
      simp only [map_add, map_mul, Polynomial.aeval_C]
      change z ^ d * (z * B.dJ m' + (c : ℝ) * B.J m') =
        B.J m * ((c : ℝ) * Polynomial.aeval z _ + Polynomial.aeval z _)
      linarith
    rw [hNm', mul_zero] at hcomb
    have hroot : Polynomial.aeval z (neumannPoly n m d) = 0 :=
      (mul_eq_zero.mp hcomb.symm).resolve_left hJm_ne
    exact hroot


private lemma largePos {n m : ℕ} (hn : 2 ≤ n) (z : ℝ) (hm : 2*z^2 ≤ (m : ℝ)) :
    0 < radial n m z := by
  have ht : 0 < term n m z 0 := by
    simpa [term] using (one_div_pos.mpr (dp hn m))
  have hp : (0:ℝ) ≤ 1/4 := by norm_num
  have hl : (1:ℝ)/4 < 1 := by norm_num
  have hg := summable_geometric_of_lt_one hp hl
  have h : ∀ j : ℕ, ‖term n m z (j+1)‖ ≤ term n m z 0 / 4 * (1/4:ℝ)^j := by
    intro j
    induction j with
    | zero =>
      apply (bound hn m 0 z (by simpa using hm)).trans
      rw [Real.norm_of_nonneg ht.le, pow_zero]
      exact le_of_eq (by ring)
    | succ j ih =>
      apply (bound hn m (j+1) z (by linarith [Nat.cast_nonneg (α := ℝ) (j+1)])).trans
      apply (mul_le_mul_of_nonneg_left ih hp).trans
      rw [pow_succ]
      exact le_of_eq (by ring)
  have hs := (hg.mul_left (term n m z 0 / 4)).of_nonneg_of_le (fun _ => norm_nonneg _) h
  have hu := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h (hg.mul_left _))
  rw [Real.norm_eq_abs, hg.tsum_mul_left, tsum_geometric_of_lt_one hp hl] at hu
  unfold radial
  rw [(convT hn m z).tsum_eq_zero_add]
  linarith [(abs_le.mp hu).1]

private lemma noPair {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {z : ℝ} (hz : 0 < z)
    (h : radial n m z = 0) (g : radial n (m+1) z = 0) : False := by
  have hall : ∀ j : ℕ, radial n (m+j) z = 0 ∧ radial n (m+j+1) z = 0 := by
    intro j
    induction j with
    | zero => exact ⟨h,g⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have he := recF hn (m+j) z
      rw [ih.1, ih.2, mul_zero, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
  obtain ⟨j,hj⟩ := exists_nat_gt (2*z^2)
  exact (largePos (m:=m+j) hn z (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m])).ne' (hall j).1

set_option maxHeartbeats 1500000 in
theorem common_root : ∀ (n m k : ℕ) (z : ℝ), 2 ≤ n → m < k → 0 < z →
    ∀ b : Bool, boundary b n m z = 0 → boundary b n k z = 0 →
    aeval z (if b then neumannPoly n m (k-m) else dirichletPoly n m (k-m)) = 0 := by
  intro n m k z hn hmk hz b hm hk
  let J := fun i : ℕ => z^i * radial n i z
  let D := fun i : ℕ => (((i:ℚ)+((n:ℚ)-2)/2:ℚ):ℝ)/z * J i - J (i+1)
  have hD : ∀ i, z * D (i+1) = z * J i - ((((i:ℚ)+((n:ℚ)-2)/2:ℚ)+1:ℚ):ℝ)*J (i+1) := by
    intro i
    unfold D J
    rw [recF hn i z, pow_succ z (i+1), pow_succ z i]
    push_cast
    field_simp
    ring
  have hJ : ∀ i, J i ≠ 0 ∨ D i ≠ 0 := by
    intro i
    by_cases h : J i = 0
    · right
      intro g
      unfold D at g
      rw [h, mul_zero, zero_sub, neg_eq_zero] at g
      exact noPair hn i hz ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz.ne'))
        ((mul_eq_zero.mp g).resolve_left (pow_ne_zero _ hz.ne'))
    · exact Or.inl h
  let B : BesselAtPoint n z := ⟨J,D,fun i => by unfold D; ring,hD,hJ⟩
  have hr := part2_algebraic n m k z hn hmk hz B
  cases b with
  | false =>
    apply hr.1
    change J m = 0 ∧ J k = 0
    change radial n m z = 0 at hm
    change radial n k z = 0 at hk
    simp [J,hm,hk]
  | true =>
    have he (i : ℕ) : z*B.dJ i + (((2-(n:ℚ))/2:ℚ):ℝ)*B.J i = z^i * boundary true n i z := by
      simp only [B,D,J,boundary,if_true,pow_succ]
      push_cast
      field_simp
      ring
    apply hr.2
    rw [he, he, hm, hk, mul_zero, mul_zero]
    exact ⟨rfl,rfl⟩

theorem common_algebraic : OMA.R_mo_239100_R1.H1 := by
  intro n m k z hn hmk hz b hm hk
  obtain ⟨hd,hne⟩ := part1_nonzero n m (k-m) hn (by omega)
  exact ⟨_, by split <;> assumption, common_root n m k z hn hmk hz b hm hk⟩

open OMA.S_mo_239100 OMA.R_mo_239100_R1

private lemma fac3 (j : ℕ) :
    (2:ℝ)^j * (j.factorial:ℝ) * den 3 j = ((2*j+1).factorial:ℝ) := by
  induction j with
  | zero => simp [den]
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+1+1 by omega, Nat.factorial_succ (2*j+1+1),
      Nat.factorial_succ (2*j+1), Nat.factorial_succ j, pow_succ,
      show den 3 (j+1) = den 3 j * (3+2*(j:ℝ)) by simp [den,Finset.prod_range_succ]]
    push_cast
    rw [← ih]
    ring

private lemma coeff (z : ℝ) (j : ℕ) :
    term 3 0 z j = (-1:ℝ)^j * z^(2*j) / ((2*j+1).factorial:ℝ) := by
  unfold term
  rw [Nat.zero_add, ← fac3,div_pow,pow_mul,show -z^2=(-1)*z^2 by ring,mul_pow]
  field_simp

private lemma sine3 (z : ℝ) : z * radial 3 0 z = Real.sin z := by
  unfold radial
  rw [← (convT (n:=3) (by decide) 0 z).tsum_mul_left,Real.sin_eq_tsum]
  apply tsum_congr
  intro j
  rw [coeff,pow_succ]
  ring

private lemma cosine3 (z : ℝ) : radial 3 0 z - z^2 * radial 3 1 z = Real.cos z := by
  have hs := (convT (n:=3) (by decide) 0 z).hasSum.sub (Real.hasSum_cos z)
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one,show term 3 0 z 0 = 1 by simp [term,den],
    mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,sub_self,sub_zero] at ht
  have hu := ((convT (n:=3) (by decide) 1 z).hasSum.mul_left (z^2))
  have he : radial 3 0 z - Real.cos z = z^2 * radial 3 1 z := by
    apply ht.unique
    apply hu.congr_fun
    intro j
    have h : 2*((j:ℝ)+1)*term 3 0 z (j+1) = -z^2*term 3 1 z j := by
      unfold term
      rw [Nat.zero_add, Nat.add_comm 1 j, Nat.factorial_succ,pow_succ]
      push_cast
      field_simp
    have hc : (-1:ℝ)^(j+1)*z^(2*(j+1)) / ((2*(j+1)).factorial:ℝ) =
        (2*((j:ℝ)+1)+1)*term 3 0 z (j+1) := by
      rw [coeff, Nat.factorial_succ (2*(j+1))]
      push_cast
      field_simp
    rw [hc]
    linear_combination -h
  linarith

private lemma liftAlg {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x:ℂ) := by
  exact h.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)

private lemma trigInd (hl : ∀ x : ℂ, x ≠ 0 → IsAlgebraic ℚ x → ¬ IsAlgebraic ℚ (Complex.exp x))
    {z A B : ℝ} (hz : 0 < z) (ha : IsAlgebraic ℚ z) (hA : IsAlgebraic ℚ A)
    (hB : IsAlgebraic ℚ B) (he : A * Real.sin z + B * Real.cos z = 0) : A = 0 ∧ B = 0 := by
  by_contra hn
  have hd : A^2+B^2 ≠ 0 := by
    intro h
    exact hn ⟨by nlinarith [sq_nonneg B], by nlinarith [sq_nonneg A]⟩
  have hsq : Real.sin z ^ 2 = B^2 * (A^2+B^2)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hd]
    linear_combination (A * Real.sin z - B * Real.cos z) * he +
      B^2 * Real.sin_sq_add_cos_sq z
  have hs : IsAlgebraic ℚ (Real.sin z ^ 2) := by
    rw [hsq]
    exact (hB.pow 2).mul ((hA.pow 2).add (hB.pow 2)).inv
  have hc : IsAlgebraic ℚ (Real.cos z ^ 2) := by
    rw [show Real.cos z ^ 2 = 1 - Real.sin z ^ 2 by linarith [Real.sin_sq_add_cos_sq z]]
    exact isAlgebraic_one.sub hs
  have hi : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  apply hl ((z:ℂ)*Complex.I) (mul_ne_zero (by exact_mod_cast hz.ne') Complex.I_ne_zero)
    ((liftAlg ha).mul hi)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact (liftAlg (IsAlgebraic.of_pow (by decide) hc)).add
    ((liftAlg (IsAlgebraic.of_pow (by decide) hs)).mul hi)

theorem odd_case (hl : ∀ x : ℂ, x ≠ 0 → IsAlgebraic ℚ x → ¬ IsAlgebraic ℚ (Complex.exp x)) : H3 := by
  intro z hz ha a b hA hB he
  obtain ⟨h,g⟩ := trigInd hl hz ha ((hA.mul (ha.pow 2)).add hB) (hB.mul ha).neg (by
    rw [← sine3, ← cosine3]
    linear_combination z^3 * he)
  have hb := (mul_eq_zero.mp (neg_eq_zero.mp g)).resolve_right hz.ne'
  rw [hb, add_zero] at h
  exact ⟨(mul_eq_zero.mp h).resolve_right (by positivity),hb⟩
end BallResearch

/-
Modified for mo-239100 from carlok/diaz-modulus-lean, Diaz/LindemannWeierstrass.lean,
commit d1993925e6735ee68da4aeb3342eee42b36f5cd5 (Apache 2.0).
Adapted imports to Lean 4.33.1 and retained the proof through linearIndependent_exp'.
Specialized the two-exponent argument to algebraicity over the rationals.

# Lindemann–Weierstrass, as much as Hermite–Lindemann needs

Ported from an unmerged Mathlib pull request by way of a Prove2Me submission. It
depends on Mathlib alone, which is the point of it being a separate module:
`Diaz.Axioms` imports it to prove Hermite–Lindemann, and everything in the library
imports `Diaz.Axioms`, so nothing here may import the library.
-/

open Complex ComplexConjugate

/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-!
# Evaluating symmetric polynomials

## Main declarations

* `pow_smul_sum_map_aroots_aeval_mem_range_algebraMap`: Given `k` a multiple of `p.leadingCoeff` and
  `e ≥ q.natDegree`, `k ^ e • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring.
* `MvPolynomial.symmetricSubalgebra.aevalMultiset` evaluates a symmetric polynomial at the elements
  of a multiset.
* `MvPolynomial.symmetricSubalgebra.sumPolynomial` maps `X` to `∑ i, X i`.

These are used in the proof of Lindemann-Weierstrass.
-/

section

open Finset
open scoped Polynomial

/-! ### Back-ports

Three lemmas used below that are not in this Mathlib revision. -/

@[simp] theorem Multiset.esymm_zero' {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem Multiset.esymm_of_card_lt {R : Type*} [CommSemiring R] {s : Multiset R} {n : ℕ}
    (h : Multiset.card s < n) : s.esymm n = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty n h]
  simp

theorem Polynomial.scaleRoots_aeval_smul' {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : R[X]) (s : R) (x : A) :
    Polynomial.aeval (s • x) (q.scaleRoots s) = s ^ q.natDegree • Polynomial.aeval x q := by
  rw [Algebra.smul_def, Algebra.smul_def, Polynomial.aeval_def, Polynomial.aeval_def, map_pow]
  exact Polynomial.scaleRoots_eval₂_mul _ _ _

variable {σ τ R S A : Type*}

namespace MvPolynomial.symmetricSubalgebra

section CommSemiring

variable [Fintype σ] [Fintype τ] [CommRing R] [CommSemiring S] [Algebra R S]

variable (σ R) in
/-- `aevalMultiset` evaluates a symmetric polynomial at the elements of `s`. -/
noncomputable
def aevalMultiset (m : Multiset S) : symmetricSubalgebra σ R →ₐ[R] S :=
  (aeval (fun i : Fin (Fintype.card σ) ↦ m.esymm (i + 1))).comp
    (esymmAlgEquiv (σ := σ) R rfl).symm

theorem aevalMultiset_apply (m : Multiset S) (p : symmetricSubalgebra σ R) :
    aevalMultiset σ R m p =
      aeval (fun i : Fin _ ↦ m.esymm (i + 1)) ((esymmAlgEquiv σ R rfl).symm p) := rfl

theorem aevalMultiset_esymm (m : Multiset S) (i : Fin (Fintype.card σ)) :
    aevalMultiset σ R m ⟨esymm σ R (i + 1), esymm_isSymmetric σ R _⟩ = m.esymm (i + 1) := by
  simp [aevalMultiset_apply, esymmAlgEquiv_symm_apply]

theorem aevalMultiset_map (f : σ → S) (p : symmetricSubalgebra σ R) :
    aevalMultiset σ R (Finset.univ.val.map f) p = aeval f (p : MvPolynomial σ R) := by
  rw [aevalMultiset_apply]
  conv_rhs =>
    rw [← AlgEquiv.apply_symm_apply (esymmAlgEquiv σ R rfl) p]
  simp_rw [esymmAlgEquiv_apply, esymmAlgHom_apply, ← aeval_esymm_eq_multiset_esymm σ R,
    ← comp_aeval, AlgHom.coe_comp, Function.comp_apply]

theorem aevalMultiset_map_of_card_eq (f : τ → S) (p : symmetricSubalgebra σ R)
    (h : Fintype.card σ = Fintype.card τ) :
    aevalMultiset σ R (Finset.univ.val.map f) p =
      aeval (f ∘ Fintype.equivOfCardEq h) (p : MvPolynomial σ R) := by
  rw [← aevalMultiset_map (f ∘ Fintype.equivOfCardEq h) p,
    ← Multiset.map_map f (Fintype.equivOfCardEq h), Multiset.map_univ_val_equiv]

variable (σ) in
/-- `sumPolynomial σ p` is the map sending `X` to `∑ i, X i`. -/
noncomputable
def sumPolynomial (p : R[X]) : symmetricSubalgebra σ R :=
  ⟨∑ i, Polynomial.aeval (X i) p, fun e ↦ by
    simp_rw [map_sum, rename_eq_aeval, ← Polynomial.aeval_algHom_apply, aeval_X, (· ∘ ·)]
    rw [← Equiv.sum_comp e (fun i ↦ Polynomial.aeval (X i) p)]⟩

theorem coe_sumPolynomial (p : R[X]) :
    (sumPolynomial σ p : MvPolynomial σ R) = ∑ i, Polynomial.aeval (X i) p := rfl

theorem aevalMultiset_sumPolynomial
    {m : Multiset S} {p : R[X]} (hm : Multiset.card m = Fintype.card σ) :
    aevalMultiset σ R m (sumPolynomial σ p) = (m.map (fun x ↦ Polynomial.aeval x p)).sum := by
  classical
  conv_lhs => rw [← Multiset.map_univ_coe m]
  rw [aevalMultiset_map_of_card_eq _ _ (by simpa using hm.symm), coe_sumPolynomial, map_sum]
  simp_rw [← Polynomial.aeval_algHom_apply, aeval_X, (· ∘ ·)]
  rw [Equiv.sum_comp _ (fun x : m.ToType ↦ p.aeval x.fst), Finset.sum_eq_multiset_sum,
    ← Function.comp_def (p.aeval ·) (fun x : m.ToType ↦ x.fst), ← Multiset.map_map,
    Multiset.map_univ_coe]

theorem aevalMultiset_mem (B : Subalgebra R S)
    {m : Multiset S} {p : symmetricSubalgebra σ R}
    (h : ∀ i < Fintype.card σ, m.esymm (i + 1) ∈ B) :
    aevalMultiset σ R m p ∈ B := by
  rw [aevalMultiset_apply, MvPolynomial.aeval_def]
  exact MvPolynomial.eval₂_mem (fun _ _ ↦ B.algebraMap_mem _) fun i ↦ h _ i.2

end CommSemiring

section CommRing

variable [Fintype σ] [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

theorem esymm_map_smul_aroots_mem_range_algebraMap [IsDomain A] {q : S[X]} {r : ℕ}
    (hsplit : (q.map (algebraMap S A)).Splits) :
    ((q.aroots A).map (q.leadingCoeff • ·)).esymm r ∈ Set.range (algebraMap S A) := by
  rw [← Algebra.mem_bot, ← Multiset.pow_smul_esymm]
  obtain rfl | hr0 := eq_or_ne r 0
  · simp
  obtain hr | hr := lt_or_ge q.natDegree r
  · simp [Multiset.esymm_of_card_lt ((Polynomial.card_roots_map_le_natDegree _).trans_lt hr)]
  obtain hlc | hlc := eq_or_ne (algebraMap S A q.leadingCoeff) 0
  · simp [Algebra.smul_def, map_pow, hlc, zero_pow hr0]
  have : q.leadingCoeff ^ r • (q.aroots A).esymm r =
      q.leadingCoeff ^ (r - 1) • ((-1) ^ r * (q.map (algebraMap S A)).coeff (q.natDegree - r)) := by
    have : (-1) ^ r * (q.map (algebraMap S A)).coeff (q.natDegree - r) =
        (q.map (algebraMap S A)).leadingCoeff * (q.aroots A).esymm r := by
      rw [Polynomial.coeff_eq_esymm_roots_of_card hsplit.natDegree_eq_card_roots.symm,
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc,
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc,
        tsub_tsub_cancel_of_le hr,
        ← mul_assoc, mul_left_comm, ← mul_pow, ← pow_two, neg_one_sq, one_pow, mul_one]
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc]
      exact Nat.sub_le _ _
    rw [this, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc,
      ← Algebra.smul_def, smul_smul, pow_sub_one_mul hr0]
  rw [this]
  exact SMulMemClass.smul_mem _ (mul_mem (pow_mem (by simp) _) (by simp))

theorem aevalMultiset_map_aroots_mem_range_algebraMap [IsDomain A]
    {q : S[X]} {p : symmetricSubalgebra σ R}
    (hsplit : (q.map (algebraMap S A)).Splits) :
    aevalMultiset σ R ((q.aroots A).map (q.leadingCoeff • ·)) p ∈ Set.range (algebraMap S A) :=
  aevalMultiset_mem (IsScalarTower.toAlgHom R S A).range
    fun _ _ ↦ esymm_map_smul_aroots_mem_range_algebraMap hsplit

end CommRing

end MvPolynomial.symmetricSubalgebra

namespace Polynomial

open MvPolynomial.symmetricSubalgebra

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] (p : R[X]) (q : R[X])

/-- `p.leadingCoeff ^ q.natDegree • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring. -/
theorem leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap
    (hsplit : (p.map (algebraMap R A)).Splits) :
    p.leadingCoeff ^ q.natDegree • ((p.aroots A).map (q.aeval ·)).sum ∈
      Set.range (algebraMap R A) := by
  have : (fun x : A ↦ p.leadingCoeff ^ q.natDegree • q.aeval x) =
      ((q.scaleRoots p.leadingCoeff).aeval ·) ∘ (p.leadingCoeff • ·) :=
    _root_.funext fun x ↦ (scaleRoots_aeval_smul' _ _ _).symm
  rw [Multiset.smul_sum, Multiset.map_map, Function.comp_def, this,
    ← Multiset.map_map _ fun x => p.leadingCoeff • x]
  rw [← aevalMultiset_sumPolynomial (σ := Fin (p.aroots A).card) (by simp)]
  exact aevalMultiset_map_aroots_mem_range_algebraMap hsplit

/-- Given `k` a multiple of `p.leadingCoeff` and `e ≥ q.natDegree`,
`k ^ e • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring. -/
theorem pow_smul_sum_map_aroots_aeval_mem_range_algebraMap
    (k : R) (e : ℕ) (hk : p.leadingCoeff ∣ k) (he : q.natDegree ≤ e)
    (hsplit : (p.map (algebraMap R A)).Splits) :
    k ^ e • ((p.aroots A).map (q.aeval ·)).sum ∈ Set.range (algebraMap R A) := by
  obtain ⟨k, rfl⟩ := hk; obtain ⟨e, rfl⟩ := le_iff_exists_add.mp he
  have : (p.leadingCoeff * k) ^ (q.natDegree + e) =
      (p.leadingCoeff * k) ^ e * k ^ q.natDegree * p.leadingCoeff ^ q.natDegree := by
    ring
  rw [this, mul_smul, ← Algebra.mem_bot]
  apply SMulMemClass.smul_mem
  rw [Algebra.mem_bot]
  exact leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap _ _ hsplit

end Polynomial
/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-!
# The Lindemann-Weierstrass theorem

## References

* [Jacobson, *Basic Algebra I, 4.12*][jacobson1974]
-/

noncomputable section

/-! ### Back-port of `Mathlib.Data.Finsupp.Quotient`, absent from this revision. -/

namespace Quot

variable {α β : Type*} {r : α → α → Prop} [Zero β] (f : α →₀ β) (h : ∀ a b, r a b → f a = f b)

/-- Lift a function `α →₀ β` to `Quot r →₀ β`. -/
protected def liftFinsupp : Quot r →₀ β := by
  classical
  refine ⟨Finset.image (mk r) f.support, Quot.lift f h, fun a => ⟨?_, ?_⟩⟩
  · rw [Finset.mem_image]; rintro ⟨b, hb, rfl⟩; exact Finsupp.mem_support_iff.mp hb
  · induction a using Quot.ind
    rw [lift_mk _ h]
    exact fun hb => Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hb)

@[simp]
theorem liftFinsupp_mk (a : α) : Quot.liftFinsupp f h (Quot.mk r a) = f a :=
  rfl

end Quot

namespace Quotient

variable {α β : Type*} {s : Setoid α} [Zero β] (f : α →₀ β) (h : ∀ a b, s a b → f a = f b)

/-- Lift a function `α →₀ β` to `Quotient s →₀ β`. -/
protected def liftFinsupp : Quotient s →₀ β :=
  Quot.liftFinsupp f h

@[simp]
theorem liftFinsupp_mk (a : α) : Quotient.liftFinsupp f h ⟦a⟧ = f a :=
  rfl

end Quotient

namespace LindemannWeierstrass

open scoped AddMonoidAlgebra

open Finset

section mapDomainFixed

variable {F R K : Type*} [Field F] [CommSemiring R] [Algebra F R] [Field K] [Algebra F K]

variable (F R K) in
/-- The subalgebra of the `x : R[X]` fixed by `AddMonoidAlgebra.domCongrAut f` for all `f`. -/
def mapDomainFixed : Subalgebra R R[K] where
  carrier := {x | ∀ f : Gal(K/F), x.domCongr F R f = x}
  mul_mem' {a b} ha hb f := by rw [map_mul, ha, hb]
  add_mem' {a b} ha hb f := by rw [map_add, ha, hb]
  algebraMap_mem' r f := by simp

theorem mem_mapDomainFixed_iff {x : R[K]} :
    x ∈ mapDomainFixed F R K ↔ ∀ i j, i ∈ MulAction.orbit Gal(K/F) j → x.coeff i = x.coeff j := by
  -- `simp?`/`says` is not used here: CI verifies the recorded `simp only` list, and this
  -- Mathlib revision unfolds the structure differently from the one the list was recorded on.
  simp [MulAction.mem_orbit_iff, mapDomainFixed]
  refine ⟨fun h i j f hi => ?_, fun h f => ?_⟩
  · simp [← hi, ← congr($(h f).coeff (f j))]
  · ext i
    rw [AddMonoidAlgebra.coeff_domCongr]
    exact (h i (f.symm i) f (by simp)).symm

variable (F R K) in
/-- The equivalence between `mapDomainFixed F R K` and the `f : R[X]` with
`Setoid.ker f ≥ MulAction.orbitRel Gal(K/F) K`. -/
def mapDomainFixedEquivSubtype :
    mapDomainFixed F R K ≃ { f : R[K] // MulAction.orbitRel Gal(K/F) K ≤ Setoid.ker f.coeff } :=
  Equiv.subtypeEquivProp <| funext fun _ ↦ propext mem_mapDomainFixed_iff

namespace mapDomainFixed
variable [FiniteDimensional F K] [Normal F K]

open Classical in
/-- The element of `mapDomainFixed F R K` given by `a` on `x` and `0` elsewhere. -/
def single (x : ConjRootClass F K) (a : R) :
    mapDomainFixed F R K :=
  ⟨.ofCoeff <| Finsupp.indicator x.carrier.toFinset fun _ _ => a, by
    rw [mem_mapDomainFixed_iff]
    rintro i j h
    simp_rw [Finsupp.indicator_apply, Set.mem_toFinset, dite_eq_ite]
    congr 1
    simp_rw [ConjRootClass.mem_carrier, eq_iff_iff]
    apply Eq.congr_left
    rwa [ConjRootClass.mk_eq_mk, isConjRoot_iff_exists_algEquiv]⟩

theorem coeff_single_mul_single_zero_ne_zero_iff [CharZero F] [NoZeroDivisors R]
    (x : ConjRootClass F K) {a : R} (ha : a ≠ 0) (y : ConjRootClass F K) {b : R} (hb : b ≠ 0) :
    (mapDomainFixed.single x a * mapDomainFixed.single y b).val.coeff 0 ≠ 0 ↔ x = -y := by
  classical
  simp_rw [mapDomainFixed.single, MulMemClass.mk_mul_mk]
  have : IsAddTorsionFree R := .of_isTorsionFree F R
  simp_rw [Finsupp.indicator_eq_sum_single, AddMonoidAlgebra.ofCoeff_sum,
    sum_mul, mul_sum, AddMonoidAlgebra.ofCoeff_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ← sum_product',
    sum_ite, sum_const_zero, add_zero, sum_const, smul_ne_zero_iff, mul_ne_zero_iff,
    iff_true_intro ha, iff_true_intro hb, and_true, Ne, card_eq_zero, filter_eq_empty_iff,
    not_forall, not_not, exists_prop', nonempty_prop, Prod.exists, mem_product, Set.mem_toFinset]
  convert ConjRootClass.exists_mem_carrier_add_eq_zero x y
  tauto

theorem coeff_single_mul_single_zero_eq_zero_iff [CharZero F] [NoZeroDivisors R]
    (x : ConjRootClass F K) {a : R} (ha : a ≠ 0) (y : ConjRootClass F K) {b : R} (hb : b ≠ 0) :
    (mapDomainFixed.single x a * mapDomainFixed.single y b).val.coeff 0 = 0 ↔ x ≠ -y :=
  (coeff_single_mul_single_zero_ne_zero_iff x ha y hb).not_right

/-- Auxiliary definition for `mapDomainFixed.toFinsupp`. -/
def toFinsuppAux : mapDomainFixed F R K ≃ (ConjRootClass F K →₀ R) := by
  classical
  refine (mapDomainFixedEquivSubtype F R K).trans
    { toFun f :=
        Quot.liftFinsupp (r := IsConjRoot _) f.val.coeff (by
          simp_rw [isConjRoot_iff_exists_algEquiv]
          exact f.2)
      invFun f := ⟨.ofCoeff ⟨f.support.biUnion fun i => i.carrier.toFinset,
        fun x => f (ConjRootClass.mk F x), fun i => ?_⟩, fun i j h ↦ ?_⟩
      left_inv _ := Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun x => rfl
      right_inv _ := Finsupp.ext fun x => Quot.inductionOn x fun i => rfl }
  · simp_rw [mem_biUnion, Set.mem_toFinset, ConjRootClass.mem_carrier, Finsupp.mem_support_iff,
      exists_eq_right']
  · rw [Setoid.ker_def, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.coe_mk]
    exact congr_arg f (Quotient.sound (isConjRoot_iff_exists_algEquiv.mpr h))

@[simp]
private theorem toFinsuppAux_apply_apply_mk (f : mapDomainFixed F R K) (i : K) :
    toFinsuppAux f (ConjRootClass.mk F i) = f.val.coeff i :=
  rfl

/-- `mapDomainFixed F R K` is isomorphic to the finitely supported functions from
`ConjRootClass F K` into `R`. -/
def toFinsupp : mapDomainFixed F R K ≃ₗ[R] ConjRootClass F K →₀ R where
  toEquiv := toFinsuppAux
  map_add' x y := by
    ext i
    induction i
    simp_rw [Finsupp.coe_add, Pi.add_apply, Equiv.toFun_as_coe, toFinsuppAux_apply_apply_mk,
      AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r x := by
    ext i
    induction i
    simp_rw [Finsupp.coe_smul, Equiv.toFun_as_coe, toFinsuppAux_apply_apply_mk, SetLike.val_smul,
      RingHom.id_apply, AddMonoidAlgebra.coeff_smul, Pi.smul_apply, toFinsuppAux_apply_apply_mk,
      Finsupp.smul_apply]

@[simp]
theorem toFinsupp_apply_zero (f : mapDomainFixed F R K) :
    toFinsupp f 0 = f.val.coeff 0 :=
  rfl

theorem toFinsupp_apply_mk (f : mapDomainFixed F R K) (i : K) :
    toFinsupp f (ConjRootClass.mk F i) = f.val.coeff i :=
  rfl

theorem toFinsupp_single (x : ConjRootClass F K) (a : R) :
    toFinsupp (mapDomainFixed.single x a) = Finsupp.single x a := by
  classical
  ext i; induction i with | h i => ?_
  rw [toFinsupp_apply_mk]
  simp only [single]
  rw [Finsupp.single_apply, Finsupp.indicator_apply, dite_eq_ite]
  congr 1
  rw [Set.mem_toFinset, ConjRootClass.mem_carrier, eq_comm (a := x)]

theorem toFinsupp_sum_single (x : mapDomainFixed F R K) :
    (toFinsupp x).sum (mapDomainFixed.single (F := F) (K := K)) = x := by
  simp_rw [← toFinsupp.injective.eq_iff, map_finsuppSum, toFinsupp_single, Finsupp.sum_single]

open Classical in
theorem lift_eq_sum_toFinsupp (A : Type*) [Semiring A] [Algebra R A]
    (φ : Multiplicative K →* A) (x : mapDomainFixed F R K) :
    AddMonoidAlgebra.lift R A K φ x =
      (toFinsupp x).sum fun c xc ↦ xc • ∑ a ∈ c.carrier, φ (.ofAdd a) := by
  conv_lhs => rw [← mapDomainFixed.toFinsupp_sum_single x]
  have (s' : Finset K) (b : R) :
      ((Finsupp.indicator s' fun _ _ => b).sum fun a c => c • φ (.ofAdd a)) =
        ∑ a ∈ s', b • φ (.ofAdd a) :=
    Finsupp.sum_indicator_index _ fun i _ => by rw [zero_smul]
  conv_lhs => rw [Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
  simp_rw [map_sum, AddMonoidAlgebra.lift_apply]
  change (∑ i ∈ (toFinsupp x).support, Finsupp.sum (AddMonoidAlgebra.coeff _) _) = _
  simp_rw [mapDomainFixed.single, this, smul_sum, Finsupp.sum]

end mapDomainFixed

end mapDomainFixed

open Complex

theorem descend_coeff (F : Type*) {K G S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    [AddCommMonoid G] [Semiring S] [NoZeroDivisors K[G]]
    (f : K[G] →+* S)
    (x : K[G]) (x0 : x ≠ 0) (hfx : f x = 0) :
    ∃ (y : F[G]), y ≠ 0 ∧ f (y.mapRingHom _ (algebraMap F K)) = 0 := by
  classical
  let y := ∏ f : Gal(K/F), x.mapAlgAut _ _ f
  have hy : ∀ f : Gal(K/F), y.mapAlgAut _ _ f = y := by
    intro f; dsimp only [y]
    simp_rw [map_prod, ← AlgEquiv.trans_apply, ← AlgEquiv.aut_mul, ← map_mul]
    exact (Group.mulLeft_bijective f).prod_comp fun g => x.mapAlgAut _ _ g
  have y0 : y ≠ 0 := by
    dsimp only [y]; rw [prod_ne_zero_iff]; intro f _hf
    rwa [map_ne_zero_iff]
    apply EquivLike.injective
  have hfy : f y = 0 := by
    suffices
      f (x.mapAlgAut _ _ 1 * ∏ f ∈ univ.erase 1, x.mapAlgAut _ _ f) = 0 by
      convert this
      exact (mul_prod_erase (univ : Finset Gal(K/F)) _ (mem_univ _)).symm
    simp [map_one, hfx]
  clear_value y
  have y_mem : ∀ i : G, y.coeff i ∈ Set.range (algebraMap F K) := by
    intro i
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro f
    simpa using congr($(hy f).coeff i)
  obtain ⟨y, rfl⟩ : y ∈ Set.range (AddMonoidAlgebra.mapRingHom _ (algebraMap F K)) := by
    rwa [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.range_map]
  refine ⟨y, (map_ne_zero_iff _ ?_).mp y0, hfy⟩
  simpa [AddMonoidAlgebra.coe_mapRingHom] using
    AddMonoidAlgebra.map_injective _ (algebraMap F K).injective

theorem exists_mapDomainFixed {F K S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [NoZeroDivisors F[K]] [Semiring S] [Algebra F S]
    (f : F[K] →ₐ[F] S)
    (x : F[K]) (x0 : x ≠ 0) (hfx : f x = 0) :
    ∃ (y : mapDomainFixed F F K), y ≠ 0 ∧ f y = 0 := by
  classical
  refine ⟨⟨∏ f : Gal(K/F), x.domCongr F _ (f : K ≃+ K), ?_⟩,
    fun h => absurd (Subtype.mk.inj h) ?_, ?_⟩
  · intro f
    rw [map_prod]
    simp_rw [← AlgEquiv.trans_apply, AddMonoidAlgebra.trans_domCongr_domCongr]
    exact (Group.mulLeft_bijective f).prod_comp fun g ↦ x.domCongrAut F _ (g : K ≃+ K)
  · simpa [prod_eq_zero_iff]
  · dsimp only
    rw [← mul_prod_erase univ _ (mem_univ .refl),
      show ((.refl : Gal(K/F)) : K ≃+ K) = .refl _ from rfl, AddMonoidAlgebra.domCongr_refl,
      AlgEquiv.coe_refl, id_def, map_mul, hfx, zero_mul]

open Classical in
theorem exists_conjRootClass_sum {F K S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Normal F K] [CharZero F]
    [Semiring S] [Algebra F S]
    (φ : Multiplicative K →* S)
    (x : mapDomainFixed F F K) (x0 : x ≠ 0) (hx : AddMonoidAlgebra.lift F _ _ φ x = 0) :
    ∃ (w : F) (_w0 : w ≠ 0) (w' : ConjRootClass F K →₀ F) (_hw' : w' 0 = 0),
      (algebraMap F S w + w'.sum fun c wc ↦ wc • ∑ x ∈ c.carrier, φ (.ofAdd x)) = 0 := by
  rw [← (mapDomainFixed.toFinsupp.injective).ne_iff, map_zero] at x0
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr x0
  set x' := x * mapDomainFixed.single (-i) (1 : F) with x'_def
  have hx' : mapDomainFixed.toFinsupp x' 0 ≠ 0 := by
    rw [x'_def, ← mapDomainFixed.toFinsupp_sum_single x,
      Finsupp.sum, ← add_sum_erase _ _ hi, add_mul, sum_mul, map_add,
      Finsupp.add_apply, mapDomainFixed.toFinsupp_apply_zero, mapDomainFixed.toFinsupp_apply_zero]
    convert_to ((mapDomainFixed.single i (mapDomainFixed.toFinsupp x i) *
      mapDomainFixed.single (-i) 1).val.coeff 0 + 0 : F) ≠ 0
    · congr 1
      rw [AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum,
        Finsupp.coe_finsetSum, Finset.sum_apply]
      refine sum_eq_zero fun j hj => ?_
      rw [mem_erase, Finsupp.mem_support_iff] at hj
      rw [mapDomainFixed.coeff_single_mul_single_zero_eq_zero_iff _ hj.2]
      · rw [neg_neg]; exact hj.1
      · exact one_ne_zero
    rw [add_zero, mapDomainFixed.coeff_single_mul_single_zero_ne_zero_iff]
    · rw [neg_neg]
    · rwa [Finsupp.mem_support_iff] at hi
    · exact one_ne_zero
  have zero_mem : (0 : ConjRootClass F K) ∈ (mapDomainFixed.toFinsupp x').support := by
    rwa [Finsupp.mem_support_iff]
  have lift_x' : AddMonoidAlgebra.lift F _ _ φ x' = 0 := by
    dsimp only [x']
    rw [Subalgebra.coe_mul, map_mul, hx, zero_mul]
  use mapDomainFixed.toFinsupp x' 0, hx', (mapDomainFixed.toFinsupp x').erase 0, Finsupp.erase_same
  rw [← lift_x', mapDomainFixed.lift_eq_sum_toFinsupp, ← Finsupp.add_sum_erase _ _ _ zero_mem]
  simp_rw [ConjRootClass.carrier_zero, Set.toFinset_singleton, sum_singleton, ofAdd_zero, map_one,
    Algebra.algebraMap_eq_smul_one]

variable {ι : Type*} [Fintype ι]

theorem exists_addMonoidAlgebra {K S : Type*}
    [Field K] [Semiring S] [Algebra K S]
    (φ : Multiplicative K →* S)
    (u' : ι → K) (u'_inj : Function.Injective u')
    (v' : ι → K) (v0 : v' ≠ 0)
    (h : ∑ i : ι, algebraMap K S (v' i) * φ (.ofAdd (u' i)) = 0) :
    ∃ (f : K[K]), f ≠ 0 ∧ AddMonoidAlgebra.lift _ _ _ φ f = 0 := by
  classical
  let f : K[K] := (AddMonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm v').mapDomain u'
  refine ⟨f, ?_, ?_⟩
  · simp_rw [Ne, funext_iff, Pi.zero_apply] at v0; push Not at v0
    obtain ⟨i, hv'i⟩ := v0
    have h : f.coeff (u' i) ≠ 0 := by
      unfold f
      rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
        Finsupp.mapDomain_apply u'_inj]
      simpa
    clear_value f
    rintro rfl
    simp at h
  · rw [AddMonoidAlgebra.lift_apply, ← h, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.sum_mapDomain_index_inj u'_inj]
    simp [Finsupp.sum_fintype, Algebra.smul_def]

theorem clear_coefficient_denominator (R : Type*) {F S ι : Type*}
    [CommRing R] [Nontrivial R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Semiring S] [Algebra R S] [Algebra F S] [IsScalarTower R F S]
    (f : ι → S)
    (w : F) (w0 : w ≠ 0) (w' : ι →₀ F)
    (h : (algebraMap F S w + w'.sum fun c wc ↦ wc • f c) = 0) :
    ∃ (w : R) (_w0 : w ≠ 0) (w'' : ι →₀ R), w''.support ⊆ w'.support ∧
      (algebraMap R S w + w''.sum fun c wc ↦ wc • f c) = 0 := by
  classical
  obtain ⟨⟨N, N0⟩, hN⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) ({w} ∪ w'.frange)
  replace N0 := nonZeroDivisors.ne_zero N0
  simp only [mem_union, mem_singleton, IsLocalization.IsInteger, RingHom.mem_rangeS,
    forall_eq_or_imp] at hN
  choose x hx using hN.1
  choose x' hx' using hN.2
  set w'' := Finsupp.indicator w'.support
    (fun i hi ↦ x' (w' i) (by simpa [Finsupp.mem_frange] using hi)) with w''_def
  have hw'' : ∀ i, algebraMap R F (w'' i) = N • w' i := by
    simp only [w'', Finsupp.indicator_apply, Finsupp.mem_support_iff, ne_eq]
    intro i
    split_ifs with h0 <;> simp [h0, hx']
  have : IsCancelMulZero R := .of_faithfulSMul R F
  have x0 : x ≠ 0 := by
    rintro ⟨rfl⟩
    simp [eq_comm, N0, w0] at hx
  use x, x0, w'', Finsupp.support_indicator_subset _ _
  rw [Finsupp.sum] at h
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _ (by simp), ← w''_def]
  simp_rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R F S, hx, hw'', Algebra.smul_def,
    map_mul, mul_assoc, ← mul_sum, ← mul_add, ← Algebra.smul_def, h, smul_zero]

open Polynomial

open Classical in
theorem sum_conjRootClass_eq_sum_map_aroots {R F K S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Normal F K] [CharZero F]
    [Field S] [Algebra K S] [Algebra F S] [IsScalarTower F K S]
    [CommSemiring R] [Algebra R S]
    (φ : Multiplicative S →* S) (w' : ConjRootClass F K →₀ R) (hw' : w' 0 = 0) :
    ∃ (w'' : F[X] →₀ R), (∀ p ∈ w''.support, p.eval 0 ≠ 0) ∧
      (w'.sum fun c wc ↦ wc • ∑ x ∈ c.carrier,
          φ.comp (algebraMap K S).toAddMonoidHom.toMultiplicative (.ofAdd x)) =
        w''.sum (fun p c ↦ c • ((p.aroots S).map fun x => φ (.ofAdd x)).sum) := by
  refine ⟨w'.mapDomain ConjRootClass.minpoly, ?_, ?_⟩
  · intro p hp
    classical
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    suffices (c.minpoly.map (algebraMap F K)).eval (algebraMap F K 0) ≠ 0 by
      rwa [eval_map_algebraMap, aeval_algebraMap_apply, _root_.map_ne_zero] at this
    rw [RingHom.map_zero, ConjRootClass.minpoly.map_eq_prod, eval_prod, prod_ne_zero_iff]
    intro a ha
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    rw [Set.mem_toFinset, ConjRootClass.mem_carrier, ConjRootClass.mk_zero] at ha
    subst ha
    simp [hw'] at hc
  · rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    refine sum_congr rfl fun c _hc => ?_
    dsimp
    rw [← c.splits_minpoly.map_aroots_algebraMap, c.aroots_minpoly_eq_carrier_val]
    simp

theorem clear_polynomial_denominator (R : Type*) {F S : Type*}
    [CommRing R] [Nontrivial R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra F S] [IsScalarTower R F S]
    (f : S → S)
    (w : ℤ) (w' : F[X] →₀ ℤ) (hw' : ∀ p ∈ w'.support, p.eval 0 ≠ 0)
    (h : w + w'.sum (fun p c ↦ c • ((p.aroots S).map f).sum) = 0) :
    ∃ (w' : R[X] →₀ ℤ), (∀ p ∈ w'.support, p.eval 0 ≠ 0) ∧
      w + w'.sum (fun p c ↦ c • ((p.aroots S).map f).sum) = 0 := by
  choose b hb hbp using IsLocalization.integerNormalization_spec (nonZeroDivisors R) (S := F)
  refine ⟨w'.mapDomain (IsLocalization.integerNormalization (nonZeroDivisors R)), ?_, ?_⟩
  · intro p hp
    suffices aeval (algebraMap R F 0) p ≠ 0 by
      rwa [aeval_algebraMap_apply, map_ne_zero_iff _ (IsFractionRing.injective R F)] at this
    classical
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    have : IsCancelMulZero R := .of_faithfulSMul R F
    rw [map_zero, ← eval_map_algebraMap, hbp, eval_smul, smul_ne_zero_iff]
    exact ⟨nonZeroDivisors.ne_zero (hb _), hw' q hq⟩
  · rw [← h, add_right_inj, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    congr!
    change roots _ = roots _
    rw [IsScalarTower.algebraMap_eq R F S, ← Polynomial.map_map, hbp,
      Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.map_mul, map_C, roots_C_mul]
    rw [map_ne_zero_iff _ (algebraMap F S).injective,
      map_ne_zero_iff _ (IsFractionRing.injective R F)]
    exact nonZeroDivisors.ne_zero (hb _)

theorem exists_sum_map_aroots {S : Type*}
    [Field S] [Algebra ℚ S] [IsAlgClosed S]
    (φ : Multiplicative S →* S)
    (u : ι → S) (hu : ∀ i, IsIntegral ℚ (u i))
    (u_inj : Function.Injective u) (v : ι → S) (hv : ∀ i, IsIntegral ℚ (v i)) (v0 : v ≠ 0)
    (h : ∑ i, v i * φ (.ofAdd <| u i) = 0) :
    ∃ (w : ℤ), w ≠ 0 ∧ ∃ (w' : ℤ[X] →₀ ℤ), (∀ p ∈ w'.support, p.eval 0 ≠ 0) ∧
      w + w'.sum (fun p c ↦ c • ((p.aroots S).map (φ <| .ofAdd ·)).sum) = 0 := by
  classical
  let s := univ.image u ∪ univ.image v
  have hs : ∀ x ∈ s, IsIntegral ℚ x := by simp [s, or_imp, forall_and, hu, hv]
  let poly : ℚ[X] := ∏ x ∈ s, minpoly ℚ x
  let K : IntermediateField ℚ S := IntermediateField.adjoin ℚ (poly.rootSet S)
  let _i : Algebra ℚ K := K.algebra'
  let _ : Algebra K S := K.val.toRingHom.toAlgebra
  have _ : IsSplittingField ℚ K poly :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K poly
  have : Normal ℚ K := .of_isSplittingField poly
  have : IsGalois ℚ K := ⟨⟩
  have algebraMap_K_apply x : algebraMap K S x = x := rfl
  have mem_K {x : S} (hx : x ∈ s) : x ∈ K := by
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet, map_prod, prod_eq_zero_iff]
    exact ⟨prod_ne_zero_iff.mpr fun x hx => minpoly.ne_zero (hs x hx), x, hx, minpoly.aeval _ _⟩
  have u_mem (i) : u i ∈ K := mem_K (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have v_mem (i) : v i ∈ K := mem_K (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  let u' : ι → K := fun i : ι => ⟨u i, u_mem i⟩
  let v' : ι → K := fun i : ι => ⟨v i, v_mem i⟩
  obtain ⟨f, f0, hf⟩ : ∃ (f : K[K]), f ≠ 0 ∧
    AddMonoidAlgebra.lift _ _ _
      (φ.comp (algebraMap K S).toAddMonoidHom.toMultiplicative) f = 0 := by
    refine exists_addMonoidAlgebra _ u' ?_ v' ?_ ?_
    · exact fun i j hij ↦ u_inj (Subtype.mk.inj hij)
    · simp_rw [Ne, funext_iff, Pi.zero_apply] at v0 ⊢; push Not at v0 ⊢
      exact v0.imp fun i hvi ↦ by rwa [Ne, ← ZeroMemClass.coe_eq_zero]
    · simpa [algebraMap_K_apply, u', v']
  obtain ⟨f, f0, hf⟩ := descend_coeff ℚ _ f f0 hf
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_mapRingHom_algebraMap] at hf
  obtain ⟨f, f0, hf⟩ := exists_mapDomainFixed _ f f0 hf
  obtain ⟨w, w0, w', hw', h⟩ := exists_conjRootClass_sum _ f f0 hf
  obtain ⟨w', hw', h'⟩ := sum_conjRootClass_eq_sum_map_aroots φ w' hw'
  obtain ⟨w, w0, w', hw'', h⟩ := clear_coefficient_denominator ℤ _ w w0 w' (h' ▸ h)
  exact ⟨w, w0, clear_polynomial_denominator ℤ _ w w' (fun p hp ↦ hw' p (hw'' hp)) h⟩

end LindemannWeierstrass
/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-!
# The Lindemann-Weierstrass theorem

## References

* [Jacobson, *Basic Algebra I, 4.12*][jacobson1974]
-/

section

open scoped Nat

open Complex Finset Polynomial

variable {ι : Type*}

theorem linearIndependent_exp' [Fintype ι] (u : ι → ℂ) (hu : ∀ i, IsIntegral ℚ (u i))
    (u_inj : Function.Injective u) (v : ι → ℂ) (hv : ∀ i, IsIntegral ℚ (v i))
    (h : ∑ i, v i * exp (u i) = 0) : v = 0 := by
  -- Start of proof of theorem 4.22 (Jacobson, p. 281).
  -- Assume v is not identically zero.
  by_contra! v0
  -- This implies we have a similar sum `w + ∑ p, w' p • ∑ u ∈ p.aroots ℂ, exp u = 0` where
  -- `w` and `w' p` are integers, `w ≠ 0`, and the `p` in the support of `w'` are integral
  -- polynomials with nonzero constant coefficients.
  obtain ⟨w, w0, w'', p0, h⟩ :=
    LindemannWeierstrass.exists_sum_map_aroots expMonoidHom u hu u_inj v hv v0 h
  simp_rw [expMonoidHom_apply, toAdd_ofAdd] at h
  let p : w''.support → ℤ[X] := Subtype.val
  let w' := w'' ∘ p
  -- Note that none of the `p j` are zero.
  have p0' : ∀ j, p j ≠ 0 := by intro ⟨_, hp⟩ rfl; simpa using p0 _ hp
  -- And the sum is not trivial. (Otherwise `w = 0`.)
  have I : Nonempty w''.support := by
    rw [Finset.nonempty_coe_sort, Finsupp.support_nonempty_iff]
    rintro rfl; rw [Finsupp.sum_zero_index, add_zero, Int.cast_eq_zero] at h
    exact w0 h
  -- Let `P` be the product of the `p j`, which has a nonzero constant coefficient as well.
  let P := ∏ j, p j
  have P0 : P.eval 0 ≠ 0 := by
    dsimp only [P]; rw [eval_prod, prod_ne_zero_iff]; exact fun ⟨p, hp⟩ _ => p0 p hp
  have P0' : P ≠ 0 := by intro h; simp [h] at P0
  have mem_aroots {j x} (hx : x ∈ (p j).aroots ℂ) : x ∈ P.aroots ℂ := by
    rw [mem_aroots', Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int] at hx ⊢
    rw [map_prod]
    exact ⟨P0', prod_eq_zero (mem_univ _) hx.2⟩
  -- Now let `K` be the splitting field of `P` in ℂ.
  obtain ⟨K, _, _, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : Algebra K ℂ)
      (_ : IsScalarTower ℚ K ℂ), IsSplittingField ℚ K (P.map (algebraMap ℤ ℚ)) :=
    ⟨IntermediateField.adjoin ℚ ((P.map (algebraMap ℤ ℚ)).rootSet ℂ),
      inferInstance, inferInstance, inferInstance, inferInstance,
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)⟩
  have : CharZero K := algebraRat.charZero K
  -- All the `p j` split in `K`.
  have splits_p (j) : ((p j).map (algebraMap ℤ K)).Splits := by
    have P0'' : P.map (algebraMap ℤ K) ≠ 0 := by
      rwa [Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int]
    refine .of_dvd ?_ P0'' ?_
    · rw [IsScalarTower.algebraMap_eq ℤ ℚ K, ← Polynomial.map_map]
      exact IsSplittingField.splits _ _
    simp_rw [P, Polynomial.map_prod]
    exact dvd_prod_of_mem _ (mem_univ _)
  -- The roots of `p j` in `ℂ` are simply the roots in `K` embedded into `ℂ`
  have aroots_K_eq_aroots_ℂ (j) (f : ℂ → ℂ) :
      (((p j).aroots K).map fun x => f (algebraMap K ℂ x)) = (((p j).aroots ℂ).map f) := by
    rw [← (splits_p j).map_aroots_algebraMap (B := ℂ), Multiset.map_map, Function.comp_def]
  replace h : ↑w + ∑ j, w' j • (((p j).aroots ℂ).map exp).sum = 0 := by
    rwa [Finsupp.sum, ← Finset.sum_coe_sort] at h
  simp_rw [← aroots_K_eq_aroots_ℂ] at h
  -- The following roughly matches Jacobson, p. 286.
  -- Let `k` be the product of the leading coefficients of the `p j` (i.e., `P.leadingCoeff`).
  let k : ℤ := ∏ j, (p j).leadingCoeff
  have k0 : k ≠ 0 := prod_ne_zero_iff.mpr fun j _hj => leadingCoeff_ne_zero.mpr (p0' j)
  have sz_h (j) : (p j).leadingCoeff ∣ k := dvd_prod_of_mem _ (mem_univ _)
  -- Now there exists a constant `c : ℝ`, such that for each prime `p > |P₀|` we have `nₚ : ℤ` and
  -- `gₚ : ℤ[X]` such that
  -- * `p` does not divide `nₚ`
  -- * `deg(gₚ) ≤ p * deg(f) - 1` (`≤ p * deg(f)` is sufficient)
  -- * all complex roots `r` of `P` satisfy `|nₚ * exp r - p * gₚ(r)| ≤ c ^ p / (p - 1)!`
  obtain ⟨c, hc'⟩ := LindemannWeierstrass.exp_polynomial_approx P P0
  -- Let `L` be a nonnegative upper bound on the norms of the coefficients of the sum.
  let L := sup' univ univ_nonempty fun j => ‖w' j‖
  have L0 : 0 ≤ L := I.elim fun j => (norm_nonneg (w' j)).trans (le_sup' (‖w' ·‖) (mem_univ j))
  -- Now there exists a sufficiently large prime `q` such that
  -- `L * (∑ i, ((p i).aroots ℂ).card) * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! < 1`.
  let N := max (P.eval 0).natAbs (max k.natAbs w.natAbs)
  obtain ⟨q, hqN, prime_q, hq⟩ : ∃ q : ℕ, N < q ∧ Nat.Prime q ∧
      L * (∑ i, ((p i).aroots ℂ).card) * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! < 1 := by
    have (x : ℝ) : Filter.Tendsto (fun n ↦ x ^ n / (n - 1)!) .atTop (nhds 0) := by
      suffices Filter.Tendsto ((fun n ↦ x ^ (n + 1) / n !) ∘ (· - 1)) .atTop (nhds 0) from
        this.congr' <| Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ by simp [h]⟩
      have := (FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul x
      simp_rw [← mul_div_assoc, ← pow_succ', mul_zero] at this
      exact this.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ ↦ by omega⟩)
    simpa only [Nat.succ_le_iff, mul_div_assoc] using
      Filter.Frequently.forall_exists_of_atTop
        ((Filter.frequently_atTop.mpr Nat.exists_infinite_primes).and_eventually <|
          Filter.Tendsto.eventually_lt_const (u := 1) (by simp)
            ((this (‖k‖ ^ P.natDegree * c)).const_mul (L * ∑ i, Multiset.card ((p i).aroots ℂ))))
        (N + 1)
  -- And this `q` is in particular large enough to apply `hc'`.
  obtain ⟨n, hn, gp, hgp, hc⟩ := hc' q (by order) prime_q
  replace hgp : gp.natDegree ≤ P.natDegree * q := by rw [mul_comm]; exact hgp.trans tsub_le_self
  clear hc'
  let t := P.natDegree * q
  -- Now `k` is a positive integer such that for every `j`,
  -- `k ^ t * ∑ u ∈ (p j).aroots K, gp u` is an integer.
  -- Let `sz` be the vector such that `sz j` is that corresponding integer.
  choose sz hsz using fun j ↦
    pow_smul_sum_map_aroots_aeval_mem_range_algebraMap (p j) gp k t (sz_h j) hgp (splits_p j)
  replace hsz : k ^ t • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval x).sum =
      algebraMap ℤ K (∑ j, w' j • sz j) := by
    simp_rw [smul_sum, smul_comm (k ^ t), ← hsz, map_sum, map_zsmul]
  -- Then `k ^ t * n * w + q * ∑ j, w' j • sz j
  --  = k ^ t • (∑ j, w' j • ∑ u ∈ (p j).aroots K, q • gp u - n • exp u))`.
  have H' := calc
    ((k ^ t * n * w + q * ∑ j, w' j • sz j : ℤ) : ℂ)
    _ = algebraMap K ℂ (k ^ t • n • (w : K) + q • algebraMap ℤ K (∑ j, w' j • sz j)) := by
      simp [mul_assoc]
    _ = algebraMap K ℂ
          (k ^ t • n • (w : K) +
            q • k ^ t • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval x).sum) := by
      rw [hsz]
    _ = algebraMap K ℂ
          (k ^ t • (n • (w : K) +
            q • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval x).sum)) := by
      simp_rw [smul_add, smul_comm (k ^ t)]
    _ = k ^ t • (n • (w : ℂ) +
          q • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval (algebraMap K ℂ x)).sum) := by
      simp only [map_add, map_nsmul, map_zsmul, map_intCast, map_sum, map_multiset_sum,
        Multiset.map_map, Function.comp, ← aeval_algebraMap_apply]
    _ = k ^ t •
        (q • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval (algebraMap K ℂ x)).sum -
          n • ∑ j, w' j • (((p j).aroots K).map fun x => exp (algebraMap K ℂ x)).sum) := by
      rw [← eq_neg_iff_add_eq_zero] at h
      rw [h, smul_neg, neg_add_eq_sub]
    _ = k ^ t •
          (∑ j, w' j • (((p j).aroots K).map fun x => q • gp.aeval (algebraMap K ℂ x)).sum -
            ∑ j, w' j • (((p j).aroots K).map fun x => n • exp (algebraMap K ℂ x)).sum) := by
      simp_rw [smul_sum, Multiset.smul_sum, Multiset.map_map, Function.comp,
        smul_comm n, smul_comm q]
    _ = k ^ t • ∑ j, w' j • (((p j).aroots K).map fun x =>
                        q • gp.aeval (algebraMap K ℂ x) - n • exp (algebraMap K ℂ x)).sum := by
      simp only [← smul_sub, ← sum_sub_distrib, ← Multiset.sum_map_sub]
    _ = k ^ t • ∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum := by
      congr!
      exact aroots_K_eq_aroots_ℂ _ (fun x ↦ q • gp.aeval x - n • exp x)
  -- And, as we've taken `q` sufficiently large, `‖k ^ t * n * w + q * ∑ j, w' j • sz j‖ < 1`.
  have H := calc
    ‖((k ^ t * n * w + q * ∑ j, w' j • sz j : ℤ) : ℂ)‖
    _ = ‖k ^ t • ∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum‖ := by
      rw [H']
    _ = ‖k ^ t‖ * ‖∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum‖ := by
      rw [norm_smul]
    _ ≤ ‖k ^ t‖ * ∑ j, L * ‖(((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum‖ := by
      grw [norm_sum_le]
      simp_rw [norm_smul]
      gcongr
      exact le_sup' (‖w' ·‖) (mem_univ _)
    _ ≤ ‖k ^ t‖ *
        ∑ j, L * (Multiset.map (fun x ↦ ‖q • (aeval x) gp - n • cexp x‖) ((p j).aroots ℂ)).sum := by
      gcongr
      grw [norm_multiset_sum_le]
      rw [Multiset.map_map, Function.comp_def]
    _ ≤ ‖k ^ t‖ * ∑ j, L * (((p j).aroots ℂ).map fun _ => c ^ q / ↑(q - 1)!).sum := by
      gcongr
      refine Multiset.sum_map_le_sum_map _ _ fun x hx => ?_
      rw [norm_sub_rev]
      exact hc (mem_aroots hx)
    _ = L * (∑ i, ((p i).aroots ℂ).card) * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! := by
      simp_rw [norm_pow, Multiset.map_const', Multiset.sum_replicate, ← mul_sum, ← sum_smul,
        nsmul_eq_mul]
      ring
    _ < 1 := hq
  -- The left-hand side is an integer with norm less than one, so is zero. Since the second term
  -- is a multiple of `q`, so is the first term.
  rw [norm_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at H
  replace H : q ∣ (k ^ t * n * w).natAbs := by
    rw [← Int.ofNat_dvd_left, ← Int.dvd_add_self_mul, H]
    exact dvd_zero _
  -- But `q` is prime and divides none of the factors, so we have our contradiction.
  simp_rw [Int.natAbs_mul, prime_q.dvd_mul, Int.natAbs_pow] at H
  obtain (H | H) | H := H
  · order [Nat.le_of_dvd (Int.natAbs_pos.mpr k0) <| prime_q.dvd_of_dvd_pow H]
  · rw [← Int.ofNat_dvd_left] at H
    contradiction
  · order [Nat.le_of_dvd (Int.natAbs_pos.mpr w0) H]


theorem ball_hermite (a : ℂ) (ha0 : a ≠ 0) (ha : IsAlgebraic ℚ a) :
    ¬ IsAlgebraic ℚ (Complex.exp a) := by
  intro hexp
  have h1 : IsIntegral ℚ a := isAlgebraic_iff_isIntegral.mp ha
  have h2 : IsIntegral ℚ (Complex.exp a) := isAlgebraic_iff_isIntegral.mp hexp
  refine by
    simpa [Fin.forall_fin_succ] using
      linearIndependent_exp' ![a, 0] ?_ ?_ ![1, -Complex.exp a] ?_ ?_
  · intro i; fin_cases i
    exacts [h1, isIntegral_zero]
  · intro i j; fin_cases i, j <;> simp [ha0.symm, *]
  · intro i; fin_cases i; exacts [isIntegral_one, h2.neg]
  · simp

end
end
end


namespace BallExact
open OMA.S_mo_239100 OMA.R_mo_239100_R1

private theorem diff_term (j : ℕ) (y : ℝ) :
    HasDerivAt (fun t => term 2 0 t (j+1)) (-y * term 2 1 y j) y := by
  have h := ((((hasDerivAt_id' y).pow 2).neg.div_const 2).pow (j+1)).div_const
    (((j+1).factorial:ℝ) * den 2 (0+(j+1)))
  convert! h using 1
  unfold term
  rw [Nat.add_comm 1 j, Nat.zero_add, Nat.factorial_succ]
  push_cast
  norm_num
  field_simp

theorem diff_zero (z : ℝ) : HasDerivAt (radial 2 0) (-z * radial 2 1 z) z := by
  let R := |z| + 1
  have hr : 0 < R := by unfold R; positivity
  have hz : z ∈ Set.Ioo (-R) R := by
    unfold R
    constructor <;> linarith [le_abs_self z,neg_le_abs z]
  have hs : Summable (fun j => R * |term 2 1 R j|) :=
    (summable_norm_iff.mpr (convT le_rfl 1 R)).mul_left R
  have hb (j : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-R) R) :
      ‖-y * term 2 1 y j‖ ≤ R * |term 2 1 R j| := by
    have hu := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    apply mul_le_mul hu _ (abs_nonneg _) hr.le
    unfold term
    simp only [abs_div,abs_pow,abs_neg,abs_of_pos hr]
    gcongr
  have h := hasDerivAt_tsum_of_isPreconnected
    (g:=fun j y => term 2 0 y (j+1)) (g':=fun j y => -y * term 2 1 y j)
    hs isOpen_Ioo (convex_Ioo _ _).isPreconnected (fun j y _ => diff_term j y)
    hb hz ((summable_nat_add_iff 1).mpr (convT le_rfl 0 z)) hz
  rw [(convT le_rfl 1 z).tsum_mul_left] at h
  have e : radial 2 0 = fun y => 1 + ∑' j, term 2 0 y (j+1) := by
    funext y
    rw [radial,(convT le_rfl 0 y).tsum_eq_zero_add]
    simp [term,den]
  rw [e]
  exact h.const_add 1


end BallExact

namespace BallExact
noncomputable section
open Polynomial Matrix
abbrev Row (d : ℕ) := Fin (d+1) → ℝ[X]
abbrev Sys (d : ℕ) := Matrix (Fin (d+1)) (Fin (d+1)) ℝ[X]
variable {d : ℕ} (B : Sys d)
def step (P : Row d) : Row d := (fun i => X * derivative (P i)) + (P ᵥ* B)
def dualStep (b : Row d) : Row d := (fun i => X * derivative (b i)) - (B *ᵥ b)
def rows (P : Row d) : Sys d := Matrix.of fun i => (step B)^[i.val] P
def kills (b P : Row d) := ∀ n : ℕ, ((step B)^[n] P) ⬝ᵥ b = 0

lemma paired (P b : Row d) :
    step B P ⬝ᵥ b + P ⬝ᵥ dualStep B b = X * derivative (P ⬝ᵥ b) := by
  unfold step dualStep
  rw [add_dotProduct,dotProduct_sub,dotProduct_mulVec]
  rw [show ∀ a b c : ℝ[X], a+b+(c-b)=a+c by intros; ring]
  unfold dotProduct
  rw [map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_mul]; ring

lemma next_kill (P b : Row d) (h : P ⬝ᵥ b = 0) :
    step B P ⬝ᵥ b = -(P ⬝ᵥ dualStep B b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [paired,h,map_zero,mul_zero]

lemma singular_kills (P : Row d) (hs : (rows B P).det = 0) : ∃ b ≠ 0, kills B b P := by
  classical
  obtain ⟨b,hb,hb'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨a,ha,ha'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hs
  let S := Finset.univ.filter fun i => a i ≠ 0
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let m := S.max' hn
  have hm : a m ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hn)).2
  let weak := fun c : Row d => ∀ n : ℕ, n < m.val → (step B)^[n] P ⬝ᵥ c = 0
  have extend (c : Row d) (hc : weak c) : (step B)^[m.val] P ⬝ᵥ c = 0 := by
    have hu : a ⬝ᵥ (rows B P *ᵥ c) = 0 := by rw [dotProduct_mulVec,ha',zero_dotProduct]
    unfold dotProduct at hu
    rw [Finset.sum_eq_single m] at hu
    · exact (mul_eq_zero.mp hu).resolve_left hm
    · intro i hi hne
      by_cases hz : a i = 0
      · rw [hz,zero_mul]
      have hlt : i < m := lt_of_le_of_ne (Finset.le_max' S i
        (Finset.mem_filter.mpr ⟨hi,hz⟩)) hne
      exact mul_eq_zero_of_right _ (hc i.val hlt)
    · simp
  have stable (c : Row d) (hc : weak c) : weak (dualStep B c) := by
    intro n h
    have he := next_kill B _ _ (hc n h)
    rw [← Function.iterate_succ_apply' (step B) n P] at he
    have hz : (step B)^[n+1] P ⬝ᵥ c = 0 := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt h) with ht|ht
      · exact hc _ ht
      · change n+1 = m.val at ht; rw [ht]; exact extend c hc
    exact neg_eq_zero.mp (he.symm.trans hz)
  have allK (n : ℕ) (c : Row d) (hc : weak c) : (step B)^[n] P ⬝ᵥ c = 0 := by
    induction n generalizing c with
    | zero =>
      by_cases h : 0 < m.val
      · exact hc _ h
      simpa [show m.val = 0 by omega] using extend c hc
    | succ n ih =>
      rw [Function.iterate_succ_apply',next_kill B _ _ (ih c hc),ih _ (stable c hc),neg_zero]
  exact ⟨b,hb,fun n => allK n b fun i hi => congrFun hb' ⟨i,by omega⟩⟩

lemma kills.dual {b P : Row d} (h : kills B b P) : kills B (dualStep B b) P := by
  intro n
  have he := next_kill B _ _ (h n)
  rw [← Function.iterate_succ_apply' (step B) n P,h (n+1)] at he
  exact neg_eq_zero.mp he.symm

lemma kills.shift {b P : Row d} (h : kills B b P) (j : ℕ) :
    kills B b ((step B)^[j] P) := by
  intro n
  rw [← Function.iterate_add_apply]
  exact h _

lemma kills.divide {b P : Row d} (h : kills B b ((X : ℝ[X]) • P)) : kills B b P := by
  intro n
  induction n generalizing b with
  | zero =>
    have he := h 0
    rw [Function.iterate_zero_apply,smul_dotProduct,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left X_ne_zero
  | succ n ih =>
    rw [Function.iterate_succ_apply',next_kill B _ _ (ih h),ih (kills.dual B h),neg_zero]
end
end BallExact

namespace BallExact
noncomputable section
open Matrix Polynomial
def sys (d : ℕ) : Sys d := Matrix.of fun i j =>
  (if i.val+1=j.val then C (-2*((d-i.val:ℕ):ℝ)) else 0) +
  (if j.val+1=i.val then C (2*(i.val:ℝ))*X^2 else 0)
variable {d : ℕ}

lemma step_at_zero (P : Row d) (j : Fin (d+1)) :
    eval 0 (step (sys d) P j) ≠ 0 ↔
      ∃ i : Fin (d+1), i.val+1=j.val ∧ eval 0 (P i) ≠ 0 := by
  have he : eval 0 (step (sys d) P j) =
      ∑ i, eval 0 (P i) * (if i.val+1=j.val then -2*((d-i.val:ℕ):ℝ) else 0) := by
    simp [step,vecMul,dotProduct,sys,eval_finsetSum,apply_ite (eval (0:ℝ))]
  rw [he]
  constructor
  · intro hn
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨i,by by_contra ht; simp [ht] at hi,left_ne_zero_of_mul hi⟩
  · rintro ⟨i,hi,h⟩
    rw [Finset.sum_eq_single i,if_pos hi]
    · have ht : 0 < d-i.val := by omega
      exact mul_ne_zero h (mul_ne_zero (by norm_num) (by positivity))
    · intro l _ hl
      rw [if_neg (by omega),mul_zero]
    · simp

lemma shift_at_zero (P : Row d) (n : ℕ) (j : Fin (d+1)) :
    eval 0 ((step (sys d))^[n] P j) ≠ 0 ↔
      ∃ i : Fin (d+1), i.val+n=j.val ∧ eval 0 (P i) ≠ 0 := by
  induction n generalizing j with
  | zero => simp [Fin.ext_iff.symm]
  | succ n ih =>
    rw [Function.iterate_succ_apply',step_at_zero]
    constructor
    · rintro ⟨l,hl,hh⟩
      obtain ⟨i,hi,h⟩ := (ih l).mp hh
      exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨⟨i.val+n,by omega⟩,by simp; omega,(ih _).mpr ⟨i,rfl,h⟩⟩

lemma kill_zero {b P : Row d} (hb : b ≠ 0) (hk : kills (sys d) b P) :
    eval 0 (P 0) = 0 := by
  by_contra hn
  have hs : (rows (sys d) P).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨b,hb,funext fun i => hk i.val⟩
  let M := (evalRingHom (0:ℝ)).mapMatrix (rows (sys d) P)
  have he : M.det = 0 := by
    rw [show M.det = _ from ((evalRingHom (0:ℝ)).map_det (rows (sys d) P)).symm,hs,map_zero]
  have ht : M.IsUpperTriangular := by
    intro i j h
    change j < i at h
    by_contra hz
    obtain ⟨l,hl,_⟩ := (shift_at_zero P i.val j).mp hz
    omega
  rw [Matrix.det_of_isUpperTriangular ht] at he
  exact (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (shift_at_zero P i.val i).mpr ⟨0,by simp,hn⟩) he

lemma kill_drop {b P : Row d} (hb : b ≠ 0) (hk : kills (sys d) b P) :
    ∃ Q : Row d, (step (sys d))^[d] P = (X : ℝ[X]) • Q ∧ kills (sys d) b Q := by
  have hz (j : Fin (d+1)) : X ∣ (step (sys d))^[d] P j := by
    rw [show (X:ℝ[X]) = X - C (0:ℝ) by simp,dvd_iff_isRoot]
    change eval 0 _ = 0
    by_contra h
    obtain ⟨i,hi,hu⟩ := (shift_at_zero P d j).mp h
    have hil : i.val = 0 := by omega
    have he : i = (0 : Fin (d+1)) := Fin.ext hil
    exact hu (he.symm ▸ kill_zero hb hk)
  choose Q hQ using hz
  have he : (step (sys d))^[d] P = (X : ℝ[X]) • Q := funext hQ
  exact ⟨Q,he,kills.divide _ (he ▸ kills.shift _ hk d)⟩
end
end BallExact

namespace BallExact
noncomputable section
open FormalMultilinearSeries Polynomial
def dt (a : ℕ → ℤ) (x : ℝ) (j : ℕ) : ℝ := a j * x^j / (j.factorial:ℝ)
def Series (f : ℝ → ℝ) (B : ℝ) : Prop := ∃ a : ℕ → ℤ,
  (∀ n, |(a n:ℝ)| ≤ B^n) ∧ ∀ x, HasSum (dt a x) (f x)
def euler (f : ℝ → ℝ) (x : ℝ) := x * deriv f x

lemma series_ball {a : ℕ → ℤ} {f : ℝ → ℝ} (h : ∀ t, HasSum (dt a t) (f t)) :
    HasFPowerSeriesOnBall f (ofScalars ℝ (fun n => (a n:ℝ)/(n.factorial:ℝ))) 0 ⊤ := by
  constructor
  · apply top_le_iff.mpr
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    apply FormalMultilinearSeries.le_radius_of_summable
    convert (summable_norm_iff.mpr (h r).summable) using 1
    ext n
    rw [ofScalars_norm,dt,norm_div,norm_div,norm_mul,norm_pow,Real.norm_of_nonneg r.coe_nonneg]
    ring
  · simp
  · intro y _
    rw [zero_add]
    have he : (fun n => (ofScalars ℝ (fun i => (a i:ℝ)/(i.factorial:ℝ)) n) (fun _ => y)) = dt a y := by
      funext n
      rw [ofScalars_apply_eq,smul_eq_mul,dt]
      ring
    rw [he]; exact h y

lemma series_ord {a : ℕ → ℤ} {f : ℝ → ℝ} (h : ∀ t, HasSum (dt a t) (f t))
    {m : ℕ} (hm : ∀ j < m, a j = 0) : (m:ℕ∞) ≤ analyticOrderAt f 0 := by
  have hb := series_ball h
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hb.analyticAt).mpr
  intro i hi
  rw [iteratedDeriv_eq_iteratedFDeriv,hb.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [ofScalars,hm i hi]

lemma Series.entire {f : ℝ → ℝ} {B : ℝ} (h : Series f B) (x : ℝ) : AnalyticAt ℝ f x := by
  obtain ⟨a,_,ha⟩ := h
  exact (series_ball ha).analyticAt_of_mem (by simp)

lemma poly_an (P : ℝ[X]) (x : ℝ) : AnalyticAt ℝ (fun t => eval t P) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.fun_add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact analyticAt_const.fun_mul (analyticAt_id.fun_pow n)

lemma id_ord : analyticOrderAt (fun x : ℝ => x) 0 = 1 := by
  simpa using (analyticOrderAt_centeredMonomial (z₀:=(0:ℝ)) (n:=1))

lemma euler_ord {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) :
    analyticOrderAt (euler f) 0 = analyticOrderAt f 0 := by
  change analyticOrderAt ((fun x : ℝ => x) * deriv f) 0 = _
  rw [analyticOrderAt_mul (f:=fun t : ℝ => t) analyticAt_id hf.deriv,id_ord,add_comm]
  simpa only [hz,sub_zero] using hf.analyticOrderAt_deriv_add_one

lemma ord_pos {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hx : 0 < x)
    {n : ℕ} (h : ∀ k < n, (euler^[k] f) x = 0) : (n:ℕ∞) ≤ analyticOrderAt f x := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hz : f x = 0 := h 0 (by omega)
    have ht := ih (f:=euler f) (analyticAt_id.fun_mul hf.deriv)
      (fun k hk => by rw [← Function.iterate_succ_apply euler k f]; exact h _ (by omega))
    change _ ≤ analyticOrderAt ((fun t : ℝ => t) * deriv f) x at ht
    rw [analyticOrderAt_mul (f:=fun t : ℝ => t) analyticAt_id hf.deriv,analyticOrderAt_eq_zero.mpr (.inr hx.ne'),zero_add] at ht
    have he := hf.analyticOrderAt_deriv_add_one
    simp only [hz,sub_zero] at he
    rw [Nat.cast_succ,← he]
    exact add_le_add_left ht _
end
end BallExact

namespace BallExact
noncomputable section
open Matrix Polynomial

lemma ord_euler_ge {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    analyticOrderAt f 0 ≤ analyticOrderAt (euler^[n] f) 0 := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply le_trans _ (ih (f:=euler f) (analyticAt_id.fun_mul hf.deriv))
    by_cases hz : f 0 = 0
    · exact (euler_ord hf hz).symm.le
    rw [analyticOrderAt_eq_zero.mpr (.inr hz)]
    exact bot_le

lemma regular {d : ℕ} (F : Row d → ℝ → ℝ)
    (an : ∀ P x, AnalyticAt ℝ (F P) x)
    (stepF : ∀ P, F (step (sys d) P) = euler (F P))
    (mulF : ∀ P, F ((X : ℝ[X]) • P) = (fun x : ℝ => x) * F P)
    (zeroF : ∀ P, eval 0 (P 0) = 0 → F P 0 = 0)
    (P : Row d) (hp : F P ≠ 0) : (rows (sys d) P).det ≠ 0 := by
  intro hs
  obtain ⟨b,hb,hk⟩ := singular_kills _ _ hs
  have large (n : ℕ) (Q : Row d) (hq : kills (sys d) b Q) :
      (n:ℕ∞) ≤ analyticOrderAt (F Q) 0 := by
    induction n generalizing Q with
    | zero => simp
    | succ n ih =>
      have he (k : ℕ) :
          analyticOrderAt (F ((step (sys d))^[k] Q)) 0 = analyticOrderAt (F Q) 0 := by
        induction k with
        | zero => rfl
        | succ k h =>
          rw [Function.iterate_succ_apply',stepF,
            euler_ord (an _ _) (zeroF _ (kill_zero hb (kills.shift _ hq k))),h]
      obtain ⟨U,hu,h⟩ := kill_drop hb hq
      rw [← he d,hu,mulF,analyticOrderAt_mul (f:=fun t : ℝ => t) analyticAt_id (an _ _),
        id_ord,Nat.cast_succ,add_comm]
      exact add_le_add_right (ih U h) _
  apply hp
  apply (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (an P)).mp
  exact ENat.eq_top_iff_forall_ge.mpr fun n => large n P hk
end
end BallExact

namespace BallExact
noncomputable section
open Matrix Polynomial
variable {d : ℕ}

lemma deg_sys (i j : Fin (d+1)) : (sys d i j).natDegree ≤ 2 := by
  simp only [sys,of_apply]
  apply natDegree_add_le_of_degree_le
  · split <;> simp only [natDegree_C,natDegree_zero] <;> omega
  · split
    · apply natDegree_mul_le.trans; rw [natDegree_C,natDegree_X_pow]
    · simp

lemma deg_rows (P : Row d) (L : ℕ) (hl : ∀ i, (P i).natDegree ≤ L+d) :
    (rows (sys d) P).det.natDegree ≤ (d+1)*(L+3*d) := by
  have bound (k : ℕ) (j : Fin (d+1)) :
      ((step (sys d))^[k] P j).natDegree ≤ L+d+2*k := by
    induction k generalizing j with
    | zero => simpa using hl j
    | succ k ih =>
      rw [Function.iterate_succ_apply',step,Pi.add_apply]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_mul_le.trans
        rw [natDegree_X]
        have := natDegree_derivative_le ((step (sys d))^[k] P j)
        have := ih j
        omega
      · simp only [vecMul,dotProduct]
        apply natDegree_sum_le_of_forall_le
        intro i _
        apply natDegree_mul_le.trans
        have := ih i
        have := deg_sys (d:=d) i j
        omega
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h : (∏ i, rows (sys d) P (σ i) i).natDegree ≤ (d+1)*(L+3*d) := by
    apply (natDegree_prod_le _ _).trans
    have hu (i : Fin (d+1)) : (rows (sys d) P (σ i) i).natDegree ≤ L+3*d :=
      (bound (σ i).val i).trans (by have := (σ i).isLt; omega)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ht|ht <;> simpa [ht] using h

lemma ord_poly (P : ℝ[X]) (hp : P ≠ 0) (x : ℝ) :
    analyticOrderAt (fun t => eval t P) x = (rootMultiplicity x P : ℕ∞) := by
  obtain ⟨Q,hq,hn⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  rw [dvd_iff_isRoot] at hn
  have he : (fun t => eval t P) =
      (fun t : ℝ => t-x)^rootMultiplicity x P * (fun t => eval t Q) := by
    funext t
    simp only [Pi.mul_apply,Pi.pow_apply]
    exact (congrArg (eval t) hq).trans (by simp)
  have ha : AnalyticAt ℝ (fun t : ℝ => t-x) x := analyticAt_id.fun_sub analyticAt_const
  rw [he,analyticOrderAt_mul (ha.pow _) (poly_an _ _),analyticOrderAt_centeredMonomial,
    (analyticOrderAt_eq_zero (f:=fun t => eval t Q) (z₀:=x)).mpr (.inr hn),add_zero]

lemma degree_lower (P : ℝ[X]) (hp : P ≠ 0) {x : ℝ} (hx : 0 < x)
    {m n : ℕ} (hm : (m:ℕ∞) ≤ analyticOrderAt (fun t => eval t P) 0)
    (hn : (n:ℕ∞) ≤ analyticOrderAt (fun t => eval t P) x) :
    m+n ≤ P.natDegree := by
  rw [ord_poly P hp] at hm hn
  have hc := isCoprime_X_sub_C_of_isUnit_sub (a:=(0:ℝ)) (b:=x)
    (isUnit_iff_ne_zero.mpr (by linarith))
  have hd := hc.pow.mul_dvd
    (P.pow_rootMultiplicity_dvd 0) (P.pow_rootMultiplicity_dvd x)
  have ht := natDegree_le_of_dvd hd hp
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one] at ht
  exact le_trans (Nat.add_le_add (by exact_mod_cast hm) (by exact_mod_cast hn)) ht
end
end BallExact

namespace BallExact
noncomputable section
open Matrix Polynomial
variable {d : ℕ}
abbrev Col (d : ℕ) := Fin (d+1) → ℝ → ℝ
def pair (Y : Col d) (P : Row d) (t : ℝ) := ∑ i, eval t (P i) * Y i t

lemma pair_an {Y : Col d} (ha : ∀ i x, AnalyticAt ℝ (Y i) x) (P : Row d) (x : ℝ) :
    AnalyticAt ℝ (pair Y P) x := by
  exact Finset.analyticAt_fun_sum _ fun i _ => (poly_an (P i) x).fun_mul (ha i x)

lemma adj_identity (Y : Col d) (M : Sys d) (i : Fin (d+1)) :
    (fun t => eval t M.det) * Y i =
    ∑ j, (fun t => eval t (M.adjugate i j)) * pair Y (M j) := by
  funext t
  let f := evalRingHom t
  let A := f.mapMatrix M
  let v := fun j => Y j t
  have he : A.adjugate *ᵥ A *ᵥ v = f M.det • v := by
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,f.map_det]
  have hh : A.adjugate = f.mapMatrix M.adjugate := (f.map_adjugate M).symm
  rw [hh] at he
  rw [Finset.sum_apply]
  exact (congrFun he i).symm

lemma ord_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ) (m : ℕ∞)
    (h : ∀ i, m ≤ analyticOrderAt (f i) x) :
    m ≤ analyticOrderAt (∑ i ∈ S, f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,analyticOrderAt_eq_top.mpr (by simp)]
    exact le_top
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_min (h i) ih).trans le_analyticOrderAt_add

lemma ord_det {Y : Col d} (ha : ∀ i x, AnalyticAt ℝ (Y i) x) (M : Sys d)
    (x : ℝ) (hy : ∃ i, Y i x ≠ 0) (m : ℕ∞)
    (h : ∀ j, m ≤ analyticOrderAt (pair Y (M j)) x) :
    m ≤ analyticOrderAt (fun t => eval t M.det) x := by
  obtain ⟨i,hi⟩ := hy
  have he := analyticOrderAt_mul (poly_an M.det x) (ha i x)
  rw [adj_identity,analyticOrderAt_eq_zero.mpr (.inr hi),add_zero] at he
  rw [← he]
  apply ord_sum
  intro j
  rw [analyticOrderAt_mul (poly_an _ x) (pair_an ha _ x)]
  exact (h j).trans (le_add_self)
end
end BallExact

namespace BallExact
noncomputable section
open Matrix Polynomial
variable {d : ℕ}

lemma ord_loss {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (k : ℕ) :
    analyticOrderAt f x ≤ analyticOrderAt (euler^[k] f) x + k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,Nat.cast_succ,← add_assoc]
    have he := ih (f:=euler f) (analyticAt_id.fun_mul hf.deriv)
    apply le_trans _ (add_le_add_left he 1)
    by_cases h : f x = 0
    · have ht := hf.analyticOrderAt_deriv_add_one
      simp only [h,sub_zero] at ht
      change _ ≤ analyticOrderAt ((fun y : ℝ => y) * deriv f) x + 1
      rw [← ht,analyticOrderAt_mul (f:=fun y : ℝ => y) analyticAt_id hf.deriv]
      exact add_le_add_left le_add_self _
    rw [analyticOrderAt_eq_zero.mpr (.inr h)]; exact bot_le

theorem two_point {Y : Col d} (ha : ∀ i x, AnalyticAt ℝ (Y i) x)
    (hs : ∀ P, pair Y (step (sys d) P) = euler (pair Y P))
    (hz : ∀ P, eval 0 (P 0) = 0 → pair Y P 0 = 0)
    {x : ℝ} (hx : 0 < x) (hy : ∃ i, Y i x ≠ 0) (hy0 : ∃ i, Y i 0 ≠ 0)
    {L : ℕ} (hl : 3*d*d+4*d < L)
    (P : Row d) (hd : ∀ i, (P i).natDegree ≤ L+d)
    (hn : pair Y P ≠ 0) (h0 : ((d*L:ℕ):ℕ∞) ≤ analyticOrderAt (pair Y P) 0)
    (hx' : ((2*L:ℕ):ℕ∞) ≤ analyticOrderAt (pair Y P) x) : False := by
  have hm (Q : Row d) : pair Y ((X : ℝ[X]) • Q) = (fun t : ℝ => t) * pair Y Q := by
    funext t
    simp [pair,Finset.mul_sum,mul_assoc]
  have hreg := regular (pair Y) (pair_an ha) hs hm hz P hn
  have hi (k : ℕ) : pair Y ((step (sys d))^[k] P) = euler^[k] (pair Y P) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',hs,ih,Function.iterate_succ_apply']
  have hu := deg_rows P L hd
  have hv : d*L+(2*L-d) ≤ (rows (sys d) P).det.natDegree := by
    apply degree_lower _ hreg hx
    · apply ord_det ha _ _ hy0
      intro i
      change _ ≤ analyticOrderAt (pair Y ((step (sys d))^[i.val] P)) _
      rw [hi]
      exact h0.trans (ord_euler_ge (pair_an ha _ _) _)
    · apply ord_det ha _ _ hy
      intro i
      change _ ≤ analyticOrderAt (pair Y ((step (sys d))^[i.val] P)) _
      rw [hi]
      apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top i.val)).mp
      apply le_trans _ (hx'.trans (ord_loss (pair_an ha _ x) i.val))
      rw [← Nat.cast_add]
      exact_mod_cast (show 2*L-d+i.val ≤ 2*L by omega)
  nlinarith [Nat.sub_add_cancel (show d ≤ 2*L by omega)]
end
end BallExact

namespace BallExact
noncomputable section
open OMA.S_mo_239100 OMA.R_mo_239100_R1
def J := radial 2 0
def K (x : ℝ) := x * radial 2 1 x
private theorem diff_term_one (j : ℕ) (y : ℝ) :
    HasDerivAt (fun t => term 2 1 t (j+1)) (-y * term 2 2 y j) y := by
  have h := ((((hasDerivAt_id' y).pow 2).neg.div_const 2).pow (j+1)).div_const
    (((j+1).factorial:ℝ) * den 2 (1+(j+1)))
  convert! h using 1
  unfold term
  rw [show 1+(j+1)=2+j by omega, Nat.factorial_succ]
  push_cast
  norm_num
  field_simp

theorem diff_one (z : ℝ) : HasDerivAt (radial 2 1) (-z * radial 2 2 z) z := by
  let R := |z| + 1
  have hr : 0 < R := by unfold R; positivity
  have hz : z ∈ Set.Ioo (-R) R := by
    unfold R
    constructor <;> linarith [le_abs_self z,neg_le_abs z]
  have hs : Summable (fun j => R * |term 2 2 R j|) :=
    (summable_norm_iff.mpr (convT le_rfl 2 R)).mul_left R
  have hb (j : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-R) R) :
      ‖-y * term 2 2 y j‖ ≤ R * |term 2 2 R j| := by
    have hu := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    apply mul_le_mul hu _ (abs_nonneg _) hr.le
    unfold term
    simp only [abs_div,abs_pow,abs_neg,abs_of_pos hr]
    gcongr
  have h := hasDerivAt_tsum_of_isPreconnected
    (g:=fun j y => term 2 1 y (j+1)) (g':=fun j y => -y * term 2 2 y j)
    hs isOpen_Ioo (convex_Ioo _ _).isPreconnected (fun j y _ => diff_term_one j y)
    hb hz ((summable_nat_add_iff 1).mpr (convT le_rfl 1 z)) hz
  rw [(convT le_rfl 2 z).tsum_mul_left] at h
  have e : radial 2 1 = fun y => term 2 1 y 0 + ∑' j, term 2 1 y (j+1) := by
    funext y
    rw [radial,(convT le_rfl 1 y).tsum_eq_zero_add]
  have he : (fun y => term 2 1 y 0) = fun _ => (1:ℝ)/2 := by ext; norm_num [term,den]
  simp only [show ∀ y, term 2 1 y 0 = 1/2 from fun y => congrFun he y] at e
  rw [e]
  exact h.const_add (1/2)

theorem J_diff (x : ℝ) : HasDerivAt J (-K x) x := by
  simpa [J,K] using diff_zero x

theorem K_diff (x : ℝ) : HasDerivAt K (J x - radial 2 1 x) x := by
  have hr := recF (n:=2) le_rfl 0 x
  norm_num at hr
  convert! (hasDerivAt_id' x).mul (diff_one x) using 1
  unfold J
  linarith

lemma twice_den (j : ℕ) : den 2 j = (2:ℝ)^j * (j.factorial:ℝ) := by
  induction j with
  | zero => simp [den]
  | succ j ih =>
    unfold den at *
    rw [Finset.prod_range_succ,ih,pow_succ,Nat.factorial_succ]
    push_cast
    ring

lemma choose_eq (n j : ℕ) (h : j ≤ n) :
    (n.choose j:ℝ) * (j.factorial:ℝ) * ((n-j).factorial:ℝ) = n.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem J_series : Series (fun x => J (2*x)) 2 := by
  let a := fun n : ℕ => if n%2=0 then (-1:ℤ)^(n/2) * n.choose (n/2) else 0
  refine ⟨a,?_,?_⟩
  · intro n
    unfold a
    split
    · simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,abs_mul,
        abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
      exact_mod_cast Nat.choose_le_two_pow n (n/2)
    · simp
  intro x
  change HasSum _ (J (2*x))
  rw [← add_zero (J _)]
  apply HasSum.even_add_odd
  · have he : (fun j => dt a x (2*j)) = term 2 0 (2*x) := by
      funext j
      have hh := choose_eq (2*j) j (by omega)
      rw [show 2*j-j=j by omega] at hh
      simp only [a,dt,term,zero_add,twice_den,show 2*j%2=0 by omega,if_true,
        show 2*j/2=j by omega,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
      rw [show -(2*x)^2/2=(-1)*2*x^2 by ring,mul_pow,mul_pow,pow_mul x]
      field_simp
      <;> rw [← hh] <;> ring
    rw [he]; exact (convT le_rfl _ _).hasSum
  · simp [dt,a]

theorem K_series : Series (fun x => K (2*x)) 2 := by
  let a := fun n : ℕ => if n%2=0 then 0 else (-1:ℤ)^(n/2) * n.choose (n/2)
  refine ⟨a,?_,?_⟩
  · intro n
    unfold a
    split
    · simp
    · simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,abs_mul,
        abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
      exact_mod_cast Nat.choose_le_two_pow n (n/2)
  intro x
  change HasSum _ (K (2*x))
  rw [← zero_add (K _)]
  apply HasSum.even_add_odd
  · simp [dt,a]
  · have he : (fun j => dt a x (2*j+1)) = fun j => 2*x*term 2 1 (2*x) j := by
      funext j
      have hh := choose_eq (2*j+1) j (by omega)
      rw [show 2*j+1-j=j+1 by omega] at hh
      simp only [a,dt,term,show 1+j=j+1 by omega,twice_den,show (2*j+1)%2≠0 by omega,if_false,
        show (2*j+1)/2=j by omega,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
      rw [show -(2*x)^2/2=(-1)*2*x^2 by ring,mul_pow,mul_pow,pow_succ x,pow_mul x,pow_succ (2:ℝ)]
      field_simp
      <;> rw [← hh] <;> ring
    rw [he]; exact (convT le_rfl 1 (2*x)).hasSum.mul_left (2*x)
end
end BallExact

namespace BallExact
noncomputable section
open OMA.S_mo_239100 OMA.R_mo_239100_R1 Matrix Polynomial
def G (t : ℝ) := t*K (2*t)
def column (d : ℕ) : Col d := fun i t => J (2*t)^(d-i.val) * G t ^ i.val
variable {d : ℕ}

lemma col_an (i : Fin (d+1)) (t : ℝ) : AnalyticAt ℝ (column d i) t :=
  ((J_series.entire t).fun_pow _).fun_mul
    ((analyticAt_id.fun_mul (K_series.entire t)).fun_pow _)

lemma col_step (i : Fin (d+1)) (t : ℝ) :
    pair (column d) (sys d i) t = euler (column d i) t := by
  let p := d-i.val
  let q := i.val
  let u := J (2*t)
  let v := G t
  have ha :
      (∑ j : Fin (d+1), eval t (if i.val+1=j.val then C (-2*(p:ℝ)) else 0) * column d j t)
        = -2*p*u^(p-1)*v^(q+1) := by
    by_cases h : i.val < d
    · let l : Fin (d+1) := ⟨i.val+1,by omega⟩
      rw [Finset.sum_eq_single l,if_pos (show i.val+1=l.val by rfl),eval_C]
      · unfold column
        rw [show d-l.val=p-1 by unfold p l; simp; omega]
        exact (mul_assoc _ _ _).symm
      · intro j _ hj
        rw [if_neg (by intro ht; exact hj (Fin.ext ht.symm)),eval_zero,zero_mul]
      · simp
    · have hp : p = 0 := by unfold p; omega
      simp [hp]
  have hb :
      (∑ j : Fin (d+1), eval t (if j.val+1=i.val then C (2*(q:ℝ))*X^2 else 0) * column d j t)
        = 2*q*t^2*u^(p+1)*v^(q-1) := by
    by_cases h : 0 < i.val
    · let l : Fin (d+1) := ⟨i.val-1,by omega⟩
      rw [Finset.sum_eq_single l,if_pos (show l.val+1=i.val by unfold l; simp; omega),
        eval_mul,eval_C,eval_pow,eval_X]
      · unfold column
        rw [show d-l.val=p+1 by unfold p l; simp; omega]
        exact (mul_assoc _ _ _).symm
      · intro j _ hj
        rw [if_neg (by intro ht; exact hj (Fin.ext (by unfold l; simp; omega))),eval_zero,zero_mul]
      · simp
    · have hq : q = 0 := by unfold q; omega
      simp [hq]
  have ht := (hasDerivAt_id' t).const_mul (2:ℝ)
  have hu : HasDerivAt (fun z => J (2*z)) (-K (2*t)*2) t := by
    convert! (J_diff (2*t)).comp t ht using 1; ring
  have hv : HasDerivAt G (2*t*J (2*t)) t := by
    convert! (hasDerivAt_id' t).mul ((K_diff (2*t)).comp t ht) using 1
    simp only [Function.comp_apply,K]; ring
  have h := (hu.pow p).mul (hv.pow q)
  unfold pair
  simp only [sys,of_apply,eval_add,add_mul,Finset.sum_add_distrib]
  rw [ha,hb,euler]
  change _ = t * deriv ((fun z => J (2*z))^p * G^q) t
  rw [h.deriv,pow_succ v,pow_succ u]
  simp only [Pi.pow_apply]
  unfold u v G
  ring

lemma pair_step (P : Row d) :
    pair (column d) (step (sys d) P) = euler (pair (column d) P) := by
  funext t
  have he (i : Fin (d+1)) := ((P i).hasDerivAt t).mul
    (col_an i t).differentiableAt.hasDerivAt
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => he i)
  unfold euler
  rw [show deriv (pair (column d) P) t = _ from h.deriv]
  simp only [pair,step,Pi.add_apply,vecMul,dotProduct,eval_add,eval_mul,eval_X,eval_finsetSum,
    add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_add]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  congr 1
  · apply Finset.sum_congr rfl; intros; ring
  · apply Finset.sum_congr rfl
    intro i _
    have hi := col_step i t
    unfold euler pair at hi
    simp only [mul_assoc,← Finset.mul_sum]
    rw [hi]
    ring
end
end BallExact

namespace BallExact
noncomputable section
open OMA.S_mo_239100 OMA.R_mo_239100_R1 Filter Polynomial
abbrev Idx (d L : ℕ) := Fin (d+1) × Fin L

def basisTerm (d L : ℕ) (u : Idx d L) (x : ℝ) :=
  x^u.2.val / (u.2.val.factorial:ℝ) * (J (2*x) ^ (d-u.1.val) * K (2*x) ^ u.1.val)
def form {d L : ℕ} (a : Idx d L → ℤ) (x : ℝ) :=
   ∑ u, (a u:ℝ) * basisTerm d L u x

def Multiplicity : Prop :=
  ∀ (x : ℝ), 0 < x → ∀ d : ℕ, 0 < d → ∀ᶠ L : ℕ in atTop,
    ∀ a : Idx d L → ℤ, (∃ t : ℝ, 0 < t ∧ form a t ≠ 0) →
    (∃ r : ℕ → ℤ, (∀ j < d*L, r j = 0) ∧ ∀ t, HasSum (dt r t) (form a t)) →
    ∃ k ≤ 2*L, (euler^[k] (form a)) x ≠ 0

lemma J_origin : J 0 = 1 := by
  rw [J,radial,tsum_eq_single 0]
  · simp [term,den]
  · intro j hj
    simp [term,zero_pow hj]

theorem multiplicity_verified : Multiplicity := by
  intro x hx d _
  filter_upwards [eventually_gt_atTop (3*d*d+4*d)] with L hl
  rintro a ⟨t,ht,hn⟩ ⟨r,hr,hs⟩
  let P : Row d := fun i => ∑ j : Fin L,
    C ((a (i,j):ℝ)/(j.val.factorial:ℝ))*X^(j.val+(d-i.val))
  have hd (i) : (P i).natDegree ≤ L+d := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_X_pow]
    omega
  have he : pair (column d) P = (fun z : ℝ => z)^d * form a := by
    funext z
    simp only [pair,P,form,Fintype.sum_prod_type,Pi.mul_apply,Pi.pow_apply,
      eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have ht' : z^(d-i.val)*z^i.val=z^d := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    simp only [basisTerm,column,G,pow_add,mul_pow]
    rw [← ht']
    ring
  have hno : pair (column d) P ≠ 0 := by
    rw [he]
    intro h
    exact mul_ne_zero (pow_ne_zero d ht.ne') hn (congrFun h t)
  have hz (Q : Row d) (h : eval 0 (Q 0) = 0) : pair (column d) Q 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i=0
    · simp [hi,h]
    have hn' : i.val ≠ 0 := fun g => hi (Fin.ext g)
    simp [column,G,zero_pow hn']
  have hy : ∃ i, column d i x ≠ 0 := by
    by_cases h : J (2*x)=0
    · have h' := BallResearch.noPair (n:=2) le_rfl 0 (z:=2*x) (by positivity) h
      refine ⟨⟨d,by omega⟩,?_⟩
      simp only [column,Nat.sub_self,pow_zero,one_mul,G,K]
      exact pow_ne_zero _ (mul_ne_zero hx.ne' (mul_ne_zero (by positivity) h'))
    · exact ⟨0,by simp [column,pow_ne_zero _ h]⟩
  have hy0 : ∃ i, column d i 0 ≠ 0 := ⟨0,by simp [column,J_origin]⟩
  have ha (z : ℝ) : AnalyticAt ℝ (form a) z :=
    (series_ball hs).analyticAt_of_mem (by simp)
  have hle (z : ℝ) : analyticOrderAt (form a) z ≤ analyticOrderAt (pair (column d) P) z := by
    have hu : AnalyticAt ℝ (fun w : ℝ => w) z := analyticAt_id
    rw [he,analyticOrderAt_mul (hu.pow _) (ha z)]
    exact le_add_self
  by_contra! h
  exact two_point col_an pair_step hz hx hy hy0 hl P hd hno
    ((series_ord hs hr).trans (hle 0))
    ((ord_pos (ha x) hx (n:=2*L) (fun k hk => h k hk.le)).trans (hle x))
end
end BallExact

namespace BallExact
noncomputable section
def Box (F : IntermediateField ℚ ℝ) (x H : ℝ) : Prop :=
  ∃ a : F, (a:ℝ) = x ∧ IsIntegral ℤ a ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ ≤ H
namespace Box
variable {F : IntermediateField ℚ ℝ} {x y U V : ℝ}
lemma weaken (h : Box F x U) (hu : U ≤ V) : Box F x V := by
  obtain ⟨a,rfl,ha,h⟩ := h
  exact ⟨a,rfl,ha,fun σ => (h σ).trans hu⟩
lemma times (h : Box F x U) (g : Box F y V) : Box F (x*y) (U*V) := by
  obtain ⟨a,rfl,ha,h⟩ := h
  obtain ⟨b,rfl,hb,g⟩ := g
  refine ⟨a*b,rfl,ha.mul hb,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  exact mul_le_mul (h σ) (g σ) (norm_nonneg _) ((norm_nonneg _).trans (h σ))
lemma plus (h : Box F x U) (g : Box F y V) : Box F (x+y) (U+V) := by
  obtain ⟨a,rfl,ha,h⟩ := h
  obtain ⟨b,rfl,hb,g⟩ := g
  refine ⟨a+b,rfl,ha.add hb,fun σ => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (h σ) (g σ))
lemma minus (h : Box F x U) (g : Box F y V) : Box F (x-y) (U+V) := by
  obtain ⟨a,rfl,ha,h⟩ := h
  obtain ⟨b,rfl,hb,g⟩ := g
  refine ⟨a-b,rfl,ha.sub hb,fun σ => ?_⟩
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h σ) (g σ))
lemma power (h : Box F x U) (j : ℕ) : Box F (x^j) (U^j) := by
  obtain ⟨a,rfl,ha,h⟩ := h
  refine ⟨a^j,map_pow F.val a j,ha.pow _,fun σ => ?_⟩
  rw [map_pow,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h σ) _
lemma nat (F : IntermediateField ℚ ℝ) (m : ℕ) : Box F m m :=
  ⟨m,map_natCast F.val _,isIntegral_natCast m,fun σ => by simp⟩
lemma int (F : IntermediateField ℚ ℝ) (m : ℤ) : Box F m |(m:ℝ)| :=
  ⟨m,map_intCast F.val _,isIntegral_intCast m,fun σ => by simp⟩
lemma zero (F : IntermediateField ℚ ℝ) : Box F 0 0 := by simpa using nat F 0
lemma sum {ι : Type} [Fintype ι] {f : ι → ℝ} (h : ∀ i, Box F (f i) U) :
    Box F (∑ i, f i) (Fintype.card ι * U) := by
  choose v hv hi he using h
  refine ⟨∑ i, v i,?_,IsIntegral.sum _ (fun i _ => hi i),fun σ => ?_⟩
  · exact (map_sum F.val v Finset.univ).trans (Finset.sum_congr rfl fun i _ => hv i)
  · rw [map_sum]
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i σ)

lemma lower [FiniteDimensional ℚ F] (h : Box F x U) (hx : x ≠ 0) :
    1 ≤ |x| * U ^ (Fintype.card (F →ₐ[ℚ] ℂ) - 1) := by
  classical
  obtain ⟨a,rfl,ha,h⟩ := h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ ha)
  have hn : z ≠ 0 := by
    intro he
    apply (Algebra.norm_ne_zero_iff (R:=ℚ)).mpr (show a ≠ 0 by intro g; exact hx (by rw [g]; rfl))
    rw [← hz,he,map_zero]
  let τ : F →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp F.val
  have he := Algebra.norm_eq_prod_embeddings ℚ ℂ a
  rw [← hz,← IsScalarTower.algebraMap_apply ℤ ℚ ℂ,show algebraMap ℤ ℂ z = (z:ℂ) by simp] at he
  have ht := congrArg norm he
  rw [Complex.norm_intCast,norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ τ)] at ht
  have hu : ‖τ a‖ = |(a:ℝ)| := Complex.norm_real _ |>.trans (Real.norm_eq_abs _)
  rw [hu] at ht
  apply le_trans (show (1:ℝ) ≤ |(z:ℝ)| by exact_mod_cast Int.one_le_abs hn)
  rw [ht]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => h σ)).trans
  simp [Finset.card_erase_of_mem]
end Box
end
end BallExact

namespace BallExact
noncomputable section
structure DataAt (x : ℝ) where
  F : IntermediateField ℚ ℝ
  finite : FiniteDimensional ℚ F
  D : ℝ
  s : ℝ
  R : ℝ
  hd : D ≠ 0
  hs : s ≠ 0
  hr : 1 ≤ R
  hD : Box F D R
  hX : Box F (D*x) R
  hJ : Box F (s * J (2*x)) R
  hK : Box F (s * K (2*x)) R

private lemma alg_bound (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    (y : F) (hy : IsIntegral ℤ y) : ∃ U : ℝ, Box F y U := by
  obtain ⟨U,hU⟩ := (Set.finite_range (fun σ : F →ₐ[ℚ] ℂ => ‖σ y‖)).exists_le
  exact ⟨U,y,rfl,hy,fun σ => hU _ ⟨σ,rfl⟩⟩

lemma coords {x t : ℝ} (hx : IsAlgebraic ℚ x) (ht : t ≠ 0)
    (hj : IsAlgebraic ℚ (t * J (2*x))) (hk : IsAlgebraic ℚ (t * K (2*x))) :
    Nonempty (DataAt x) := by
  classical
  let S : Finset ℝ := {x,t * J (2*x),t * K (2*x)}
  let F := IntermediateField.adjoin ℚ (S : Set ℝ)
  have hF : FiniteDimensional ℚ F := by
    apply IntermediateField.finiteDimensional_adjoin
    intro w hw
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hw
    apply isAlgebraic_iff_isIntegral.mp
    rcases hw with rfl|rfl|rfl
    · exact hx
    · exact hj
    · exact hk
  let X : F := ⟨x,IntermediateField.subset_adjoin ℚ (S : Set ℝ) (by simp [S])⟩
  let Y : F := ⟨t*J (2*x),IntermediateField.subset_adjoin ℚ (S : Set ℝ) (by simp [S])⟩
  let Z : F := ⟨t*K (2*x),IntermediateField.subset_adjoin ℚ (S : Set ℝ) (by simp [S])⟩
  have : Algebra.IsAlgebraic ℤ F := by
    constructor
    intro a
    rw [IsFractionRing.isAlgebraic_iff ℤ ℚ F,isAlgebraic_iff_isIntegral]
    exact IsIntegral.of_finite ℚ a
  obtain ⟨D,hD,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ ({X,Y,Z} : Finset F)
  obtain ⟨A,hA⟩ := alg_bound F _ (h X (by simp))
  obtain ⟨B,hB⟩ := alg_bound F _ (h Y (by simp))
  obtain ⟨C,hC⟩ := alg_bound F _ (h Z (by simp))
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  simp only [zsmul_eq_mul,IntermediateField.coe_mul,X,Y,Z] at hA hB hC
  refine ⟨⟨F,hF,D,D*t,max 1 (max |(D:ℝ)| (max A (max B C))),hd,
    mul_ne_zero hd ht,le_max_left _ _,(Box.int F D).weaken (by grind),hA.weaken (by grind),?_,?_⟩⟩
  · rw [mul_assoc]; exact hB.weaken (by grind)
  · rw [mul_assoc]; exact hC.weaken (by grind)

theorem data_of_relation {x u v : ℝ} (hx : IsAlgebraic ℚ x)
    (hu : IsAlgebraic ℚ u) (hv : IsAlgebraic ℚ v) (hne : ¬ (u=0 ∧ v=0))
    (he : u*J (2*x) + v*K (2*x) = 0) : Nonempty (DataAt x) := by
  by_cases hj : J (2*x) = 0
  · by_cases hk : K (2*x) = 0
    · exact coords hx one_ne_zero (by simp [hj]; exact isAlgebraic_zero) (by simp [hk]; exact isAlgebraic_zero)
    · exact coords hx (inv_ne_zero hk) (by simp [hj]; exact isAlgebraic_zero)
        (by rw [inv_mul_cancel₀ hk]; exact isAlgebraic_one)
  have hv' : v ≠ 0 := by
    intro g
    rw [g,zero_mul,add_zero] at he
    exact hne ⟨(mul_eq_zero.mp he).resolve_right hj,g⟩
  apply coords hx (inv_ne_zero hj) (by rw [inv_mul_cancel₀ hj]; exact isAlgebraic_one)
  rw [show (J (2*x))⁻¹ * K (2*x) = -u*v⁻¹ by field_simp; linarith]
  exact hu.neg.mul hv.inv
end
end BallExact

namespace BallExact
noncomputable section
def mon (j p q : ℕ) (x : ℝ) := x^j * J (2*x)^p * K (2*x)^q
def jet (j p q : ℕ) : ℕ → ℝ → ℝ
  | 0 => mon j p q
  | k+1 => fun x => (j:ℝ)*jet j p q k x - (q:ℝ)*jet j p q k x -
    (2*p)*jet (j+1) (p-1) (q+1) k x + (2*q)*jet (j+1) (p+1) (q-1) k x

theorem diff_mon (j p q : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (mon j p q) (jet j p q 1 x / x) x := by
  have ht := (hasDerivAt_id' x).const_mul (2:ℝ)
  have hj := (J_diff (2*x)).comp x ht
  have hk := (K_diff (2*x)).comp x ht
  have hu (m : ℕ) (r : ℝ) : (m:ℝ)*r^(m-1)*r = m*r^m := by
    cases m with
    | zero => simp
    | succ m => simp [pow_succ,mul_assoc]
  have hK : 2*x*OMA.S_mo_239100.radial 2 1 (2*x) = K (2*x) := rfl
  convert! (((hasDerivAt_id' x).pow j).mul (hj.pow p)).mul (hk.pow q) using 1
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,jet,mon,pow_succ]
  rw [div_eq_iff hx.ne']
  generalize J (2*x) = u at *
  generalize K (2*x) = v at *
  linear_combination -u^p*v^q * hu j x + x^j*u^p * hu q v +
    x^j*u^p*q*v^(q-1) * hK

theorem diff_jet (k j p q : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (jet j p q k) (jet j p q (k+1) x / x) x := by
  induction k generalizing j p q with
  | zero => exact diff_mon j p q x hx
  | succ k ih =>
    have h := ((((ih j p q).const_mul (j:ℝ)).sub ((ih j p q).const_mul (q:ℝ))).sub
      ((ih (j+1) (p-1) (q+1)).const_mul (2*p:ℝ))).add
      ((ih (j+1) (p+1) (q-1)).const_mul (2*q:ℝ))
    convert! h using 1
    rw [jet]
    ring

def jetSum {d L : ℕ} (a : Idx d L → ℤ) (k : ℕ) (x : ℝ) :=
  ∑ i, ((a i:ℝ)/(i.2.val.factorial:ℝ)) * jet i.2.val (d-i.1.val) i.1.val k x
theorem jets_eq {d L : ℕ} (a : Idx d L → ℤ) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    (euler^[k] (form a)) x = jetSum a k x := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply,form,basisTerm,jetSum,jet,mon]
    apply Finset.sum_congr rfl
    intro i _
    ring
  | succ k ih =>
    have he : euler^[k] (form a) =ᶠ[nhds x] jetSum a k := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact ih y hy
    have hd : HasDerivAt (jetSum a k) (jetSum a (k+1) x / x) x := by
      unfold jetSum
      rw [Finset.sum_div]
      apply HasDerivAt.fun_sum
      intro i _
      rw [mul_div_assoc]
      exact (diff_jet k _ _ _ x hx).const_mul _
    rw [Function.iterate_succ_apply',euler,he.deriv_eq,hd.deriv,mul_div_cancel₀ _ hx.ne']
end
end BallExact

namespace BallExact
noncomputable section
namespace DataAt
variable {x : ℝ} (H : DataAt x)

def factor (L d : ℕ) := H.D^(3*L)*H.s^d
def weight (L d : ℕ) := H.R^(3*L+d)

lemma jet_box {L d : ℕ} (hd : d ≤ L) (k j p q : ℕ)
    (hj : j+k ≤ 3*L) (hp : p+q=d) :
    Box H.F (H.factor L d * jet j p q k x) (H.weight L d * (12*(L:ℝ))^k) := by
  have hr := H.hr
  induction k generalizing j p q with
  | zero =>
    have h := (((H.hD.power (3*L-j)).times (H.hX.power j)).times
      (H.hJ.power p)).times (H.hK.power q)
    simp only [jet,mon,factor,weight,pow_zero,mul_one]
    rw [show 3*L=3*L-j+j from (Nat.sub_add_cancel (by omega)).symm,
      ← hp,pow_add,pow_add,pow_add,pow_add,pow_add]
    simp only [mul_pow] at h
    convert h using 1 <;> ring
  | succ k ih =>
    let W := H.weight L d * (12*(L:ℝ))^k
    have hw : 0 ≤ W := by unfold W weight; positivity
    have h := ih j p q (by omega) hp
    have h₁ : Box H.F ((2*p:ℝ)*(H.factor L d * jet (j+1) (p-1) (q+1) k x)) (2*p*W) := by
      by_cases hz : p=0
      · simpa [hz] using Box.zero H.F
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        (Box.nat H.F (2*p)).times (ih (j+1) (p-1) (q+1) (by omega) (by omega))
    have h₂ : Box H.F ((2*q:ℝ)*(H.factor L d * jet (j+1) (p+1) (q-1) k x)) (2*q*W) := by
      by_cases hz : q=0
      · simpa [hz] using Box.zero H.F
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        (Box.nat H.F (2*q)).times (ih (j+1) (p+1) (q-1) (by omega) (by omega))
    have hb := ((((Box.nat H.F j).times h).minus
      ((Box.nat H.F q).times h)).minus h₁).plus h₂
    have he : (j:ℝ)+q+2*p+2*q ≤ 12*L := by exact_mod_cast
      (show j+q+2*p+2*q ≤ 12*L by omega)
    rw [jet,pow_succ,← mul_assoc]
    convert hb.weaken (V:=W*(12*L)) (by
      change j*W+q*W+2*p*W+2*q*W ≤ _
      linarith only [mul_le_mul_of_nonneg_right he hw]) using 1
    ring
end DataAt
end
end BallExact

namespace BallExact
noncomputable section
def volume (d : ℕ) : ℝ := ((d:ℝ)+1)*2
def height (d : ℕ) : ℝ := (volume d * (1+2*(d:ℝ))^d)^d
lemma height_one (d : ℕ) : 1 ≤ height d := by
  apply one_le_pow₀
  apply one_le_mul_of_one_le_of_one_le
  · unfold volume; linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact one_le_pow₀ (by simp)

lemma vol_le (d L : ℕ) (hl : 0 < L) :
    (((d+1)*L:ℕ):ℝ) ≤ (volume d)^L := by
  unfold volume
  push_cast
  rw [mul_pow]
  exact mul_le_mul (le_self_pow₀ (by simp) hl.ne')
    (by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le) (by positivity) (by positivity)

lemma index_bound (k n : ℕ) : (n:ℝ)^k ≤ (k.factorial:ℝ)*2^k*2^n := by
  have he := Nat.pow_le_choose (α:=ℝ) k (n+k)
  rw [show n+k+1-k=n+1 by omega,div_le_iff₀ (by positivity)] at he
  have hn : (((n+k).choose k):ℝ) ≤ 2^(n+k) := by exact_mod_cast Nat.choose_le_two_pow (n+k) k
  calc
    _ ≤ ((n+1:ℕ):ℝ)^k := by gcongr; omega
    _ ≤ _ := he
    _ ≤ 2^(n+k)*(k.factorial:ℝ) := by gcongr
    _ = _ := by ring

def ValueBound : Prop :=
  ∀ (x : ℝ), 0 < x → IsAlgebraic ℚ x →
    ∀ u v : ℝ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → ¬ (u=0 ∧ v=0) →
    u * J (2*x) + v * K (2*x) = 0 →
    ∃ r : ℕ, ∀ d : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ L : ℕ in Filter.atTop,
      ∀ a : Idx d L → ℤ, (∀ i, |(a i:ℝ)| ≤ height d ^ L) →
      ∀ k ≤ 2*L, (euler^[k] (form a)) x ≠ 0 →
      1 ≤ |(euler^[k] (form a)) x| * (L.factorial:ℝ)^r * A^L
namespace DataAt
variable {x : ℝ} (H : DataAt x)

lemma cost {L k : ℕ} (hl : 0 < L) (hk : k ≤ 2*L) :
    (12*(L:ℝ))^k ≤ (L.factorial:ℝ)^2 * (48^2)^L := by
  have ht : (1:ℝ) ≤ L := by exact_mod_cast hl
  calc
    _ ≤ (12*(L:ℝ))^(L*2) := pow_le_pow_right₀ (by linarith) (by omega)
    _ = (12^L * (L:ℝ)^L)^2 := by rw [pow_mul,mul_pow]
    _ ≤ (12^L * ((L.factorial:ℝ)*2^L*2^L))^2 := by
      gcongr; exact index_bound L L
    _ = _ := by
      rw [show (48:ℝ)=12*2*2 by norm_num,pow_right_comm (12*2*2:ℝ) 2 L]
      simp only [mul_pow]
      ring

def budgetC (d : ℕ) := volume d * height d * H.R^4 * 48^2
lemma sum_box {L d : ℕ} (hl : 0 < L) (hd : d ≤ L) (hx : 0 < x)
    (a : Idx d L → ℤ) (ha : ∀ i, |(a i:ℝ)| ≤ height d ^ L)
    (k : ℕ) (hk : k ≤ 2*L) :
    Box H.F ((L.factorial:ℝ)*H.factor L d*(euler^[k] (form a)) x)
      ((L.factorial:ℝ)^3 * (H.budgetC d)^L) := by
  rw [jets_eq a k x hx,jetSum,Finset.mul_sum]
  have hr := H.hr
  have hw : H.weight L d ≤ (H.R^4)^L := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hr (by omega)
  let U := (L.factorial:ℝ)*height d^L*((H.R^4)^L*((L.factorial:ℝ)^2*(48^2)^L))
  refine Box.weaken (U:=(Fintype.card (Idx d L):ℝ)*U) (Box.sum ?_) ?_
  · intro i
    let j := i.2.val
    have hj : j < L := i.2.isLt
    obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial (Nat.le_of_lt hj)
    have hmr : (L.factorial:ℝ) = j.factorial * (m:ℝ) := by exact_mod_cast hm
    have hm' : (m:ℝ) ≤ L.factorial := by
      rw [hmr]; exact le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast j.factorial_pos)
    have hb := H.jet_box hd k j (d-i.1.val) i.1.val (by omega) (by have := i.1.isLt; omega)
    have hb' := hb.weaken (V:=(H.R^4)^L*((L.factorial:ℝ)^2*(48^2)^L))
      (mul_le_mul hw (cost hl hk) (by positivity) (by positivity))
    have hg := (((Box.nat H.F m).weaken hm').times ((Box.int H.F (a i)).weaken (ha i))).times hb'
    convert hg using 1
    change _ * _ * ((_/ (j.factorial:ℝ))*_) = _
    rw [hmr]
    field_simp
    rfl
  · have hh := height_one d
    have hv : (Fintype.card (Idx d L):ℝ) ≤ (volume d)^L := by
      simpa only [Idx,Fintype.card_prod,Fintype.card_fin] using vol_le d L hl
    apply (mul_le_mul_of_nonneg_right hv (by unfold U; positivity)).trans
    unfold U budgetC
    simp only [mul_pow]
    exact le_of_eq (by ring)
end DataAt

theorem value_verified : ValueBound := by
  intro x hx hxa u v hu hv hn he
  obtain ⟨H⟩ := data_of_relation hxa hu hv hn he
  have : FiniteDimensional ℚ H.F := H.finite
  let e := Fintype.card (H.F →ₐ[ℚ] ℂ) - 1
  let B := |H.D|^3 * max 1 |H.s|
  refine ⟨3*e+1,fun d => ⟨B * H.budgetC d ^ e,?_,?_⟩⟩
  · have hd := H.hd
    have hr := H.hr
    have hh := height_one d
    unfold B DataAt.budgetC volume
    positivity
  filter_upwards [Filter.eventually_ge_atTop d,Filter.eventually_ge_atTop 1] with L hd hl
  intro a ha k hk hg
  have hD := H.hd
  have hs := H.hs
  have hr := H.hr
  have hh := height_one d
  have h := (H.sum_box hl hd hx a ha k hk).lower (by unfold DataAt.factor; positivity)
  have hB : |H.factor L d| ≤ B^L := by
    unfold DataAt.factor B
    rw [abs_mul,abs_pow,abs_pow,mul_pow,pow_mul]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |H.s|) d).trans
      (pow_le_pow_right₀ (le_max_left _ _) hd)) (by positivity)
  have hc : 0 ≤ H.budgetC d := by unfold DataAt.budgetC volume; positivity
  rw [abs_mul,abs_mul,Nat.abs_cast] at h
  apply h.trans
  calc
    _ ≤ (L.factorial:ℝ)*B^L*|(euler^[k] (form a)) x| *
        ((L.factorial:ℝ)^3 * (H.budgetC d)^L)^e := by gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,pow_right_comm (H.budgetC d) L e,pow_add,pow_mul]
      ring
end
end BallExact

namespace BallExact
noncomputable section
open Finset
set_option maxHeartbeats 1500000 in
theorem Series.mul {f g : ℝ → ℝ} {B D : ℝ} (hf : Series f B) (hg : Series g D) :
    Series (fun x => f x * g x) (B+D) := by
  obtain ⟨a,ha,sa⟩ := hf
  obtain ⟨b,hb,sb⟩ := hg
  let c := fun n => ∑ j ∈ range (n+1), a j * b (n-j) * (n.choose j:ℤ)
  refine ⟨c,fun n => ?_,fun x => ?_⟩
  · rw [add_pow]
    simp only [c,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (ha j) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))) (by positivity)
  have he := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_iff.mpr (sa x).summable) (summable_norm_iff.mpr (sb x).summable)
  rw [(sa x).tsum_eq,(sb x).tsum_eq] at he
  suffices dt c x = (fun n => ∑ j ∈ range (n+1), dt a x j * dt b x (n-j)) by rw [this]; exact he
  funext n
  simp only [dt,c,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hl := Nat.le_of_lt_succ (mem_range.mp hj)
  have hp : x^j*x^(n-j)=x^n := by rw [← pow_add,Nat.add_sub_of_le hl]
  field_simp
  rw [← choose_eq n j hl,← hp]
  ring

theorem mono_series (i : ℕ) :
    Series (fun x : ℝ => x^i / (i.factorial:ℝ)) 1 := by
  let a := fun n : ℕ => if n=i then (1:ℤ) else 0
  refine ⟨a,fun n => by unfold a; split <;> simp,fun x => ?_⟩
  have he := hasSum_ite_eq i (x^i/(i.factorial:ℝ))
  have ht : dt a x = fun n => if n=i then x^i/(i.factorial:ℝ) else 0 := by
    funext n; by_cases h : n=i <;> simp [h,dt,a]
  rw [ht]
  exact he

theorem Series.pow {f : ℝ → ℝ} {B : ℝ} (hf : Series f B) (i : ℕ) :
    Series (fun x => f x ^ i) (i*B) := by
  induction i with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    refine ⟨fun n => if n=0 then 1 else 0,fun n => ?_,fun x => ?_⟩
    · by_cases h : n=0 <;> simp [h]
    · simpa [dt] using (show HasSum (dt (fun n => if n=0 then 1 else 0) x) 1 from by
        convert! hasSum_ite_eq (0:ℕ) (1:ℝ) using 1
        funext n; by_cases h : n=0 <;> simp [dt,h])
  | succ i ih => simpa [pow_succ,add_mul] using ih.mul hf

theorem basis_series (d L : ℕ) (i : Idx d L) :
    Series (basisTerm d L i) (1+2*(d:ℝ)) := by
  have he := (mono_series i.2.val).mul ((J_series.pow (d-i.1.val)).mul (K_series.pow i.1.val))
  rw [Nat.cast_sub (show i.1.val ≤ d by omega),show 1+(((d:ℝ)-i.1.val)*2+i.1.val*2)=1+2*d by ring] at he
  exact he
end
end BallExact

namespace BallExact
noncomputable section
open OMA.S_mo_239100
def angle (c t : ℝ) := Real.arctan ((J t+c*K t)/(c*J t-K t))

lemma speed {x c : ℝ} (hx : 1 ≤ x) (h : c*J x-K x ≠ 0) :
    DifferentiableAt ℝ (angle c) x ∧ 1/2 ≤ deriv (angle c) x := by
  have ha := ((J_diff x).add ((K_diff x).const_mul c)).div
    (((J_diff x).const_mul c).sub (K_diff x)) h
  have hb := (Real.hasDerivAt_arctan _).comp x ha
  refine ⟨hb.differentiableAt,?_⟩
  rw [show deriv (angle c) x = _ from hb.deriv]
  simp only [Pi.div_apply,Pi.sub_apply,Pi.add_apply]
  have hx' : 0 < x := by linarith
  have hk : radial 2 1 x = K x / x := by unfold K; field_simp
  rw [hk]
  have hp : 0 ≤ x*(J x^2+K x^2)-2*J x*K x := by
    nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ J x^2+K x^2 by positivity),
      sq_nonneg (J x-K x)]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  have hsq : 0 < (J x*c-K x)^2 := sq_pos_of_ne_zero (by rwa [mul_comm])
  have hsq' : 0 < (c*J x-K x)^2 := sq_pos_of_ne_zero h
  field_simp
  rw [le_div_iff₀ hsq,mul_right_comm _ x,add_mul,div_mul_cancel₀ _ hsq.ne']
  nlinarith only [mul_nonneg (show 0 ≤ 1+c^2 by positivity) hp]

theorem slope_hits (c M : ℝ) : ∃ t : ℝ, M < t ∧ 0 < t ∧ J t ≠ 0 ∧ K t = c * J t := by
  by_contra! h
  let a := max 1 (M+1)
  let b := a+2*Real.pi+1
  have hab : a < b := by unfold b; linarith [Real.pi_pos]
  have hh (t : ℝ) (ht : a ≤ t) : DifferentiableAt ℝ (angle c) t ∧ 1/2 ≤ deriv (angle c) t := by
    have hu : 1 ≤ t := (le_max_left _ _).trans ht
    have hv : M+1 ≤ t := (le_max_right _ _).trans ht
    have hp : 0 < t := by linarith
    have hn : c*J t-K t ≠ 0 := by
      intro hg
      have he := (sub_eq_zero.mp hg).symm
      by_cases hj : J t = 0
      · have hk := BallResearch.noPair (n:=2) le_rfl 0 hp hj
        have hn : K t ≠ 0 := mul_ne_zero hp.ne' hk
        exact hn (by rw [he,hj,mul_zero])
      exact h t (by linarith) hp hj he
    exact speed hu hn
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (angle c) (deriv (angle c)) hab
    (fun t ht => (hh t ht.1).1.continuousAt.continuousWithinAt)
    (fun t ht => (hh t ht.1.le).1.hasDerivAt)
  have hn := (hh z hz.1.le).2
  rw [he,le_div_iff₀ (by linarith)] at hn
  have hu : angle c b < Real.pi/2 := Real.arctan_lt_pi_div_two _
  have hv : -(Real.pi/2) < angle c a := Real.neg_pi_div_two_lt_arctan _
  unfold b at *
  linarith
end
end BallExact

namespace BallExact
noncomputable section
open Polynomial
lemma coeff_uni {N : ℕ} (a : Fin N → ℝ)
    (h : ∀ t : ℝ, ∑ i, a i * t^i.val = 0) (i : Fin N) : a i = 0 := by
  let P := ∑ j, C (a j)*X^j.val
  have hp : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M,hM⟩
    have hu : P.IsRoot (M+1) := by
      simpa only [IsRoot,P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using h (M+1)
    exact (by have := hM hu; linarith)
  have he := congrArg (fun Q : ℝ[X] => Q.coeff i.val) hp
  simpa [P,finsetSum_coeff,coeff_C_mul_X_pow,Fin.ext_iff.symm] using he

theorem homogeneous_independence (d : ℕ) (P : Fin (d+1) → ℝ[X])
    (h : ∀ t : ℝ, 0 < t → ∑ i, eval t (P i) * (J t^(d-i.val) * K t^i.val) = 0) :
    ∀ i, P i = 0 := by
  have hp (c : ℝ) : ∑ i, P i * C (c^i.val) = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M,hM⟩
    obtain ⟨t,ht,ht',hj,hk⟩ := slope_hits c M
    apply (not_le_of_gt ht)
    apply hM
    simp only [Set.mem_ofPred_eq,IsRoot,eval_finsetSum,eval_mul,eval_C]
    apply (mul_eq_zero.mp _).resolve_right (pow_ne_zero d hj)
    rw [Finset.sum_mul,← h t ht']
    apply Finset.sum_congr rfl
    intro i _
    rw [hk,mul_pow,← show J t^(d-i.val)*J t^i.val = J t^d by
      rw [← pow_add,Nat.sub_add_cancel (by omega)]]
    ring
  intro i
  apply eq_zero_of_infinite_isRoot
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M,hM⟩
  have he (c : ℝ) : ∑ j, eval (M+1) (P j)*c^j.val = 0 := by
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_zero] using congrArg (eval (M+1)) (hp c)
  have ht := hM (show (P i).IsRoot (M+1) from coeff_uni (fun j => eval (M+1) (P j)) he i)
  linarith

lemma nontrivial_form {d L : ℕ} {a : Idx d L → ℤ} (ha : a ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ form a x ≠ 0 := by
  by_contra! h
  let P := fun i : Fin (d+1) => ∑ j : Fin L,
    C ((a (i,j):ℝ) / ((j.val.factorial:ℝ)*2^j.val)) * X^j.val
  have hp : ∀ i, P i = 0 := by
    apply homogeneous_independence d
    intro x hx
    have hu := h (x/2) (by positivity)
    unfold form at hu
    rw [Fintype.sum_prod_type] at hu
    rw [← hu]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.sum_mul,basisTerm,
      show 2*(x/2)=x by ring,div_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply ha
  funext u
  obtain ⟨i,j⟩ := u
  have he (t : ℝ) : ∑ k : Fin L, (a (i,k):ℝ) / ((k.val.factorial:ℝ)*2^k.val) * t^k.val = 0 := by
    simpa only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero] using congrArg (eval t) (hp i)
  have hh := coeff_uni (fun k : Fin L => (a (i,k):ℝ) / ((k.val.factorial:ℝ)*2^k.val)) he j
  exact_mod_cast (div_eq_zero_iff.mp hh).resolve_right (by positivity)
end
end BallExact

namespace BallExact
noncomputable section
open scoped Matrix.Norms.Elementwise

lemma card_bound {d L : ℕ} (hl : 0 < L) :
    (Fintype.card (Idx d L):ℝ) ≤ volume d ^ L := by
  simpa only [Idx,Fintype.card_prod,Fintype.card_fin] using vol_le d L hl

theorem auxiliary (d L : ℕ) (hd : 0 < d) (hl : 0 < L) :
    ∃ a : Idx d L → ℤ, a ≠ 0 ∧ (∀ i, |(a i:ℝ)| ≤ height d ^ L) ∧
    ∃ r : ℕ → ℤ, (∀ j < d*L, r j = 0) ∧ (∀ t, HasSum (dt r t) (form a t)) ∧
      ∀ n, |(r n:ℝ)| ≤ (volume d * height d)^L * (1+2*(d:ℝ))^n := by
  choose b hb hs using basis_series d L
  let M : Matrix (Fin (d*L)) (Idx d L) ℤ := Matrix.of fun j i => b i j.val
  have hc : Fintype.card (Idx d L) = (d+1)*L := by simp [Idx]
  obtain ⟨a,hn,hm,hu⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M
    (by rw [hc,Fintype.card_fin]; nlinarith) (by rw [Fintype.card_fin]; positivity)
  have he : (Fintype.card (Fin (d*L)):ℝ) /
      ((Fintype.card (Idx d L):ℝ) - Fintype.card (Fin (d*L))) = d := by
    rw [hc,Fintype.card_fin]; push_cast
    rw [div_eq_iff (by nlinarith [show (0:ℝ) < L by positivity])]; ring
  rw [he,Real.rpow_natCast] at hu
  let B := 1+2*(d:ℝ)
  have hB : 1 ≤ B := by unfold B; simp
  have hM : max 1 ‖M‖ ≤ (B^d)^L := by
    apply max_le (one_le_pow₀ (one_le_pow₀ hB))
    rw [← pow_mul]
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro j i
    rw [Int.norm_eq_abs]
    exact (hb i j.val).trans (pow_le_pow_right₀ hB j.isLt.le)
  have ha (i : Idx d L) : |(a i:ℝ)| ≤ height d ^ L := by
    rw [← Int.norm_eq_abs]
    apply (norm_le_pi_norm a i).trans
    apply hu.trans
    unfold height
    rw [pow_right_comm _ d L,mul_pow (volume d) _ L]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (card_bound hl) hM (by positivity) (by unfold volume; positivity)) _
  let r := fun n => ∑ i, b i n * a i
  refine ⟨a,hn,ha,r,fun j hj => congrFun hm ⟨j,hj⟩,fun t => ?_,fun n => ?_⟩
  · have hh (i : Idx d L) (_ : i ∈ Finset.univ) : HasSum (fun n => (a i:ℝ)*dt (b i) t n) ((a i:ℝ)*basisTerm d L i t) := (hs i t).mul_left (a i:ℝ)
    have ht := hasSum_sum hh
    have he' : dt r t = (fun n => ∑ i, (a i:ℝ)*dt (b i) t n) := by
      funext n
      simp only [dt,r,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he']; exact ht
  · simp only [r,Int.cast_sum,Int.cast_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hh := height_one d
    calc
      _ ≤ ∑ _i : Idx d L, B^n * height d ^ L := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hb i n) (ha i) (abs_nonneg _) (by positivity)
      _ = (Fintype.card (Idx d L):ℝ) * (B^n * height d ^ L) := by simp
      _ ≤ volume d ^ L * (B^n * height d ^ L) :=
        mul_le_mul_of_nonneg_right (card_bound hl) (by positivity)
      _ = _ := by unfold B; ring
end
end BallExact

namespace BallExact
noncomputable section
def moment (a : ℕ → ℤ) (k : ℕ) (x : ℝ) (n : ℕ) := (n:ℝ)^k * dt a x n
variable {a : ℕ → ℤ} {C B : ℝ}
variable (hc : 0 ≤ C) (hb : 0 ≤ B) (h : ∀ n, |(a n:ℝ)| ≤ C * B^n)
include hc hb h
lemma moment_bound (k : ℕ) (x R : ℝ) (hx : |x| ≤ R) (n : ℕ) :
    ‖moment a k x n‖ ≤ (C * k.factorial * 2^k) * ((2*B*R)^n / (n.factorial:ℝ)) := by
  unfold moment dt
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_mul,abs_pow,abs_pow,Nat.abs_cast,Nat.abs_cast]
  have hr := (abs_nonneg x).trans hx
  calc
    _ ≤ ((k.factorial:ℝ) * 2^k * 2^n) * (C * B^n * R^n / (n.factorial:ℝ)) := by
      gcongr
      · exact index_bound k n
      · exact h n
    _ = _ := by ring

lemma moment_sum (k : ℕ) (x : ℝ) : Summable (moment a k x) := by
  exact ((NormedSpace.expSeries_div_summable (2*B*|x|)).mul_left
    (C * k.factorial * 2^k)).of_norm_bounded (moment_bound hc hb h k x _ le_rfl)

lemma moments_deriv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => ∑' n, moment a k y n)
      (x⁻¹ * ∑' n, moment a (k+1) x n) x := by
  let R := x+1
  let I := Set.Ioo (x/2) R
  have hi : x ∈ I := ⟨by linarith, by unfold R; linarith⟩
  have hd (n : ℕ) (y : ℝ) (hy : y ∈ I) :
      HasDerivAt (fun t => moment a k t n) (y⁻¹ * moment a (k+1) y n) y := by
    have hp : 0 < y := lt_trans (by positivity : 0 < x/2) hy.1
    have ht := (((hasDerivAt_id' y).pow n).const_mul (a n:ℝ)).div_const (n.factorial:ℝ)
    convert! ht.const_mul ((n:ℝ)^k) using 1
    unfold moment dt
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,pow_succ]
      field_simp
  have hu := ((NormedSpace.expSeries_div_summable (2*B*R)).mul_left
    (C * (k+1).factorial * 2^(k+1))).mul_left ((x/2)⁻¹)
  have he := hasDerivAt_tsum_of_isPreconnected
    (g:=fun n y => moment a k y n) (g':=fun n y => y⁻¹ * moment a (k+1) y n)
    hu isOpen_Ioo (convex_Ioo _ _).isPreconnected hd (by
      intro n y hy
      have hp : 0 < y := lt_trans (by positivity : 0 < x/2) hy.1
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < y⁻¹)]
      exact mul_le_mul (inv_anti₀ (by positivity : 0 < x/2) hy.1.le) (moment_bound hc hb h _ _ _ (by rw [abs_of_pos hp]; exact hy.2.le) n)
        (norm_nonneg _) (by positivity))
    hi (moment_sum hc hb h k x) hi
  rw [(moment_sum hc hb h (k+1) x).tsum_mul_left] at he
  exact he

lemma moment_eq {f : ℝ → ℝ} (hs : ∀ x, HasSum (dt a x) (f x))
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    euler^[k] f x = ∑' n, moment a k x n := by
  induction k generalizing x with
  | zero => simpa [moment] using (hs x).tsum_eq.symm
  | succ k ih =>
    have he : euler^[k] f =ᶠ[nhds x] (fun y => ∑' n, moment a k y n) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact ih hy
    rw [Function.iterate_succ_apply',euler,he.deriv_eq,(moments_deriv hc hb h k hx).deriv,
      mul_inv_cancel_left₀ hx.ne']
end
end BallExact

namespace BallExact
noncomputable section

def expo (y : ℝ) := ∑' i : ℕ, y^i / (i.factorial:ℝ)

lemma fac_add (n m : ℕ) :
    (n.factorial:ℝ) * m.factorial ≤ (n+m).factorial := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n m)

lemma fac_mul (d L : ℕ) : (L.factorial:ℝ)^d ≤ (d*L).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (fac_add _ _)

lemma fac_cost {k L : ℕ} (hk : k ≤ 2*L) :
    (k.factorial:ℝ)*2^k ≤ (L.factorial:ℝ)^2 * 16^L := by
  have he := choose_eq (2*L) L (by omega)
  rw [show 2*L-L=L by omega] at he
  calc
    _ ≤ (((2*L).factorial:ℝ))*2^(2*L) := by
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hk)
        (pow_le_pow_right₀ (by norm_num) hk) (by positivity) (by positivity)
    _ = _ := congrArg (fun y : ℝ => y * 2^(2*L)) he.symm
    _ ≤ (2^(2*L)*(L.factorial:ℝ)*L.factorial)*2^(2*L) := by
      gcongr; exact_mod_cast Nat.choose_le_two_pow (2*L) L
    _ = _ := by
      rw [show (16:ℝ) = 2^2*2^2 by norm_num,mul_pow,pow_mul]
      ring

lemma tail_arith {C y : ℝ} (hc : 0 ≤ C) (hy : 0 ≤ y) (n T : ℕ) :
    C * (y^(n+T) / ((n+T).factorial:ℝ)) * T.factorial ≤
    C * y^T * (y^n/(n.factorial:ℝ)) := by
  rw [pow_add]
  calc
    _ = (C*y^T*y^n) * (T.factorial / ((n+T).factorial:ℝ)) := by ring
    _ ≤ (C*y^T*y^n) * (1/(n.factorial:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact fac_add n T
    _ = _ := by ring

lemma tail_generic (g : ℕ → ℝ) (hg : Summable g) (T : ℕ) (C y : ℝ)
    (hc : 0 ≤ C) (hy : 0 ≤ y)
    (h : ∀ n, ‖g n‖ ≤ C*(y^(n+T)/((n+T).factorial:ℝ))) :
    ‖∑' i, g i‖ * T.factorial ≤ C * y^T * expo y := by
  have hn := summable_norm_iff.mpr hg
  have hs := NormedSpace.expSeries_div_summable y
  apply (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hn) (by positivity)).trans
  unfold expo
  rw [← hn.tsum_mul_right,← hs.tsum_mul_left]
  exact (hn.mul_right (T.factorial:ℝ)).tsum_le_tsum
    (fun n => (mul_le_mul_of_nonneg_right (h n) (by positivity)).trans (tail_arith hc hy n T))
    (hs.mul_left (C*y^T))

lemma tail_bound {r : ℕ → ℤ} {C B x : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (h : ∀ n, |(r n:ℝ)| ≤ C * B^n) {f : ℝ → ℝ} (hs : ∀ t, HasSum (dt r t) (f t))
    (hx : 0 < x) (k T : ℕ) (hz : ∀ j < T, r j = 0) :
    |euler^[k] f x| * (T.factorial:ℝ) ≤
      C * k.factorial * 2^k * (2*B*x)^T * expo (2*B*x) := by
  have hm := moment_sum hc hb h k x
  have hz' : ∑ i ∈ Finset.range T, moment r k x i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [moment,dt,hz i (Finset.mem_range.mp hi)]
  rw [moment_eq hc hb h hs k hx,← hm.sum_add_tsum_nat_add T,hz',zero_add,← Real.norm_eq_abs]
  exact tail_generic _ ((summable_nat_add_iff T).mpr hm) T _ _ (by positivity) (by positivity)
    (fun n => moment_bound hc hb h k x x (abs_of_pos hx).le (n+T))

def rate (d : ℕ) (x : ℝ) := 2*(1+2*(d:ℝ))*x
def scale (d : ℕ) (x : ℝ) := (volume d * height d) * 16 * (rate d x)^d

theorem upper (d L : ℕ) (hd : 0 < d) (hl : 0 < L) (x : ℝ) (hx : 0 < x) :
    ∃ a : Idx d L → ℤ, (∀ i, |(a i:ℝ)| ≤ height d ^ L) ∧
    (∃ t : ℝ, 0 < t ∧ form a t ≠ 0) ∧
    (∃ r : ℕ → ℤ, (∀ j < d*L, r j = 0) ∧ ∀ t, HasSum (dt r t) (form a t)) ∧
    ∀ k ≤ 2*L, |euler^[k] (form a) x| * (L.factorial:ℝ)^d ≤
      scale d x ^ L * (L.factorial:ℝ)^2 * expo (rate d x) := by
  obtain ⟨a,hn,ha,r,hr,hs,h⟩ := auxiliary d L hd hl
  refine ⟨a,ha,nontrivial_form hn,⟨r,hr,hs⟩,fun k hk => ?_⟩
  have hh := height_one d
  have hv : 0 ≤ volume d := by unfold volume; positivity
  have he : 0 ≤ expo (rate d x) := tsum_nonneg fun n => by unfold rate; positivity
  apply (mul_le_mul_of_nonneg_left (fac_mul d L) (abs_nonneg _)).trans
  apply (tail_bound (by positivity) (by positivity) h hs hx k _ hr).trans
  calc
    _ = (volume d * height d)^L * (k.factorial*2^k:ℝ) * rate d x^(d*L) * expo (rate d x) := by
      unfold rate; ring
    _ ≤ (volume d * height d)^L * ((L.factorial:ℝ)^2 * 16^L) * rate d x^(d*L) * expo (rate d x) := by
      have : 0 ≤ rate d x := by unfold rate; positivity
      gcongr _ * ?_ * _ * _; exact fac_cost hk
    _ = _ := by unfold scale; rw [pow_mul]; simp only [mul_pow]; ring
end
end BallExact

namespace BallExact
noncomputable section
open OMA.S_mo_239100 OMA.R_mo_239100_R1 Filter

lemma growth (B E : ℝ) : ∀ᶠ n : ℕ in atTop, B^n * E < (n.factorial:ℝ) := by
  have ht := (NormedSpace.expSeries_div_summable B).tendsto_atTop_zero.mul_const E
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ)*E < 1 by simp))
  filter_upwards [he] with n hn
  change B^n / (n.factorial:ℝ) * E < 1 at hn
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul] at hn
  exact hn

theorem dimension_two : H2 := by
  intro z hz hza a b ha hb he
  by_contra hn
  let x := z/2
  have hx : 0 < x := by unfold x; positivity
  have hxa : IsAlgebraic ℚ x := by unfold x; rw [div_eq_mul_inv]; apply hza.mul; apply IsAlgebraic.inv; rw [show (2:ℝ)=1+1 by norm_num]; exact isAlgebraic_one.add isAlgebraic_one
  have he' : a*J (2*x)+(b/z)*K (2*x) = 0 := by
    rw [show 2*x=z by unfold x; ring,J,K,← mul_assoc,div_mul_cancel₀ _ hz.ne']
    exact he
  have hn' : ¬(a=0 ∧ b/z=0) :=
    fun h => hn ⟨h.1,(div_eq_zero_iff.mp h.2).resolve_right hz.ne'⟩
  obtain ⟨r,hr⟩ := value_verified x hx hxa a (b/z) ha (by rw [div_eq_mul_inv]; exact hb.mul hza.inv) hn' he'
  let d := r+3
  have hd : 0 < d := by unfold d; omega
  obtain ⟨A,hA,hv⟩ := hr d
  obtain ⟨L,⟨⟨hl,hm⟩,hv'⟩,hc⟩ := ((((eventually_gt_atTop 0).and
    (multiplicity_verified x hx d hd)).and hv).and
    (growth (scale d x*A) (expo (rate d x)))).exists
  obtain ⟨u,hu,hnz,hs,hs'⟩ := upper d L hd hl x hx
  obtain ⟨k,hk,hg⟩ := hm u hnz hs
  have hlow := hv' u hu k hk hg
  have hhigh := hs' k hk
  have hf : 0 < (L.factorial:ℝ) := by positivity
  apply lt_irrefl ((L.factorial:ℝ)^3)
  calc
    _ ≤ |euler^[k] (form u) x| * (L.factorial:ℝ)^r * A^L * (L.factorial:ℝ)^3 :=
      le_mul_of_one_le_left (by positivity) hlow
    _ = |euler^[k] (form u) x| * (L.factorial:ℝ)^d * A^L := by unfold d; ring
    _ ≤ scale d x ^ L * (L.factorial:ℝ)^2 * expo (rate d x) * A^L :=
      mul_le_mul_of_nonneg_right hhigh (by positivity)
    _ = (scale d x*A)^L * expo (rate d x) * (L.factorial:ℝ)^2 := by rw [mul_pow]; ring
    _ < (L.factorial:ℝ) * (L.factorial:ℝ)^2 := mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by ring


end
end BallExact

theorem OMA.solution : type_of% @OMA.S_mo_239100.main :=
  OMA.R_mo_239100_R1.main BallResearch.common_algebraic BallExact.dimension_two
    (BallResearch.odd_case ball_hermite)
