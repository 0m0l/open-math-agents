import OMAReductions.R_mo_297054_R1_H2_R1
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

-- Reduction of mo-297054.R1.H2.R1.H2. Credit: @wanghaozong88.

/-!
Let q_j be the unnormalised atomic moments, and t the mass. Suppose n
cannot be written as a sum of three or more positive active indices.
Only the linear and quadratic terms occur in the exponential coefficient.
For the paired indices j and n−j the powers of the circle coordinate are
mutually orthogonal: any nonzero difference moment would give a triple
representation of n. Projecting the constant and nth powers onto their
span gives a sharp bound on both the quadratic term and its remainder.
The scalar inequality follows from the cubic Taylor minorant for exp.
This allows arbitrarily placed moment gaps, including nonconsecutive ones.
The recurrence also supplies a general mass test. What remains is an
explicit cubic norm inequality and the case of at least four active factors.
-/

namespace KrzyzJet
open Finset

theorem normalize_jet {n : ℕ} (a q : ℕ → ℂ)
    (rec : ∀ j < n, a (j+1) = ∑ i ∈ range (j+1),
      (j.choose i : ℂ) * a i * (-2 * ((j-i+1).factorial : ℂ) * q (j-i+1))) :
    ∀ k, 0 < k → k ≤ n →
      (k : ℂ) * (a k / k.factorial) = ∑ i ∈ range k,
        ((k-i : ℕ) : ℂ) * (-2*q (k-i)) * (a i / i.factorial) := by
  rintro (_ | j) hk hj
  · omega
  rw [rec j (by omega), Nat.factorial_succ, Nat.cast_mul, mul_div_assoc',
    Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := by simpa only [mem_range, Nat.lt_succ_iff] using hi
  have hc : (j.choose i : ℂ) * (i.factorial : ℂ) * ((j-i).factorial : ℂ) =
      (j.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
  have hs : j+1-i = j-i+1 := by omega
  rw [hs, Nat.factorial_succ, Nat.cast_mul]
  have hfi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hfj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hjp : (↑(j+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp
  rw [← hc]
  ring

private theorem jet_support {n : ℕ} (b q : ℕ → ℂ)
    (rec : ∀ k, 0 < k → k ≤ n →
      (k : ℂ)*b k = ∑ i ∈ range k, ((k-i : ℕ) : ℂ)*(-2*q (k-i))*b i) :
    ∀ k ≤ n, b k ≠ 0 → ∃ l : List ℕ, l.sum = k ∧ ∀ j ∈ l, 0 < j ∧ q j ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn hb
    by_cases hk : k = 0
    · exact ⟨[], by simp [hk], by simp⟩
    have hsum : (∑ i ∈ range k, ((k-i : ℕ) : ℂ)*(-2*q (k-i))*b i) ≠ 0 := by
      rw [← rec k (by omega) hkn]
      exact mul_ne_zero (by exact_mod_cast hk) hb
    obtain ⟨i, hi, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hik := mem_range.mp hi
    have hq : q (k-i) ≠ 0 := by intro hz; simp [hz] at ht
    have hbi : b i ≠ 0 := by intro hz; simp [hz] at ht
    obtain ⟨l, hl, hal⟩ := ih i hik (by omega) hbi
    refine ⟨(k-i) :: l, by simp [hl, Nat.sub_add_cancel hik.le], ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨by omega, hq⟩
    · exact hal j hj

private theorem jet_linear {n : ℕ} (b q : ℕ → ℂ)
    (rec : ∀ k, 0 < k → k ≤ n →
      (k : ℂ)*b k = ∑ i ∈ range k, ((k-i : ℕ) : ℂ)*(-2*q (k-i))*b i)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (short : ∀ l : List ℕ, l.sum = k → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ 1) :
    b k = (-2*q k)*b 0 := by
  have h := rec k hk hkn
  rw [Finset.sum_range_eq_add_Ico _ hk] at h
  have hz : (∑ i ∈ Ico 1 k, ((k-i : ℕ) : ℂ)*(-2*q (k-i))*b i) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi1, hik⟩ := mem_Ico.mp hi
    by_cases hq : q (k-i) = 0
    · simp [hq]
    by_cases hb : b i = 0
    · simp [hb]
    obtain ⟨l, hl, hal⟩ := jet_support b q rec i (by omega) hb
    have hs := short ((k-i)::l) (by simp [hl, Nat.sub_add_cancel hik.le]) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨by omega, hq⟩
      · exact hal j hj)
    cases l with
    | nil => simp at hl; omega
    | cons a l => simp at hs
  rw [hz, add_zero, Nat.sub_zero, mul_assoc] at h
  exact mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hk : (k:ℂ) ≠ 0) h

theorem reflected_weight (q : ℕ → ℂ) (n : ℕ) :
    2 * (∑ i ∈ Ico 1 n, ((n-i : ℕ) : ℂ) * (q i*q (n-i))) =
    (n:ℂ) * ∑ i ∈ Ico 1 n, q i*q (n-i) := by
  have hr : (∑ i ∈ Ico 1 n, ((n-i : ℕ) : ℂ) * (q i*q (n-i))) =
      ∑ i ∈ Ico 1 n, (i : ℂ) * (q i*q (n-i)) := by
    calc
      _ = ∑ i ∈ Ico 1 n, (fun j : ℕ => (j:ℂ)*(q j*q (n-j))) (n-i) := by
        apply sum_congr rfl
        intro i hi
        have h : n-(n-i) = i := by have := (mem_Ico.mp hi).2; omega
        dsimp
        rw [h, mul_comm (q i)]
      _ = _ := by
        simpa using (sum_Ico_reflect (fun j : ℕ => (j:ℂ)*(q j*q (n-j))) 1
          (m := n) (n := n) (by omega))
  calc
    _ = (∑ i ∈ Ico 1 n, ((n-i : ℕ) : ℂ) * (q i*q (n-i))) +
        ∑ i ∈ Ico 1 n, (i : ℂ) * (q i*q (n-i)) := by rw [← hr, two_mul]
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le]
      ring

/-- With no representation of n by three or more active moments, only the
linear and quadratic terms of the normalized exponential jet contribute. -/
theorem sparse_jet {n : ℕ} (hn : 0 < n) (a q : ℕ → ℂ)
    (rec : ∀ j < n, a (j+1) = ∑ i ∈ range (j+1),
      (j.choose i : ℂ) * a i * (-2 * ((j-i+1).factorial : ℂ) * q (j-i+1)))
    (short : ∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ 2) :
    a n / n.factorial = a 0 * (-2*q n + 2*∑ i ∈ Ico 1 n, q i*q (n-i)) := by
  let b : ℕ → ℂ := fun k => a k / k.factorial
  have hrec := normalize_jet a q rec
  have h := hrec n hn le_rfl
  change (n:ℂ)*b n = ∑ i ∈ range n, ((n-i : ℕ) : ℂ)*(-2*q (n-i))*b i at h
  rw [Finset.sum_range_eq_add_Ico _ hn, Nat.sub_zero] at h
  have ht : (∑ i ∈ Ico 1 n, ((n-i : ℕ) : ℂ)*(-2*q (n-i))*b i) =
      (4 * b 0) * ∑ i ∈ Ico 1 n, ((n-i : ℕ) : ℂ) * (q i*q (n-i)) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    by_cases hq : q (n-i) = 0
    · simp [hq]
    have hl := jet_linear b q hrec i (by omega) hin.le (by
      intro l hl hal
      have hlen := short ((n-i)::l) (by simp [hl, Nat.sub_add_cancel hin.le]) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨by omega, hq⟩
        · exact hal j hj)
      simpa using hlen)
    rw [hl]
    ring
  rw [ht] at h
  have hb : b 0 = a 0 := by simp [b]
  rw [hb] at h
  change b n = _
  apply mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hn : (n:ℂ) ≠ 0)
  linear_combination h + 2 * a 0 * reflected_weight q n

end KrzyzJet

namespace KrzyzJet
open Finset

private theorem swap_pair_sum (n : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), f i j) =
    ∑ j ∈ Ico 1 n, ∑ i ∈ Ico 1 (n-j), f i j := by
  have extSum (a : ℕ) (g : ℕ → ℂ) :
      (∑ j ∈ Ico 1 (n-a), g j) = ∑ j ∈ Ico 1 n, if a+j<n then g j else 0 := by
    have h : Ico 1 (n-a) = (Ico 1 n).filter (fun j => a+j<n) := by
      ext j
      simp only [mem_Ico, mem_filter]
      omega
    rw [h, Finset.sum_filter]
  simp_rw [extSum]
  rw [Finset.sum_comm]
  simp_rw [Nat.add_comm]

private theorem reflect_interval (n : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ Ico 1 n, f (n-i)) = ∑ i ∈ Ico 1 n, f i := by
  simpa using (sum_Ico_reflect f 1 (m := n) (n := n) (by omega))

private theorem cubic_weight (q : ℕ → ℂ) (n : ℕ) :
    3 * (∑ i ∈ Ico 1 n, ((n-i : ℕ):ℂ)*q (n-i) *
      (∑ j ∈ Ico 1 i, q j * q (i-j))) =
    (n:ℂ) * (∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), q i*q j*q (n-i-j)) := by
  let S := fun f : ℕ → ℕ → ℕ → ℂ =>
    ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), f i j (n-i-j)
  let X := fun i j k : ℕ => (i:ℂ) * (q i*q j*q k)
  let Y := fun i j k : ℕ => (j:ℂ) * (q i*q j*q k)
  let Z := fun i j k : ℕ => (k:ℂ) * (q i*q j*q k)
  have hxy : S X = S Y := by
    dsimp [S,X,Y]
    rw [swap_pair_sum n (fun i j => (i:ℂ)*(q i*q j*q (n-i-j)))]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [show n-j-i = n-i-j by omega, mul_comm (q j) (q i)]
  have hyz : S Y = S Z := by
    dsimp [S,Y,Z]
    apply sum_congr rfl
    intro i hi
    rw [← reflect_interval (n-i) (fun j => (j:ℂ)*(q i*q j*q (n-i-j)))]
    apply sum_congr rfl
    intro j hj
    have hj' := (mem_Ico.mp hj).2
    simp only [show n-i-(n-i-j) = j by omega]
    ring
  have hw : (∑ i ∈ Ico 1 n, ((n-i : ℕ):ℂ)*q (n-i) *
      (∑ j ∈ Ico 1 i, q j * q (i-j))) = S X := by
    dsimp [S,X]
    rw [← reflect_interval n (fun i =>
      ∑ j ∈ Ico 1 (n-i), (i:ℂ)*(q i*q j*q (n-i-j)))]
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_Ico.mp hi).2
    rw [show n-(n-i) = i by omega, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  calc
    _ = S X + S Y + S Z := by rw [hw, ← hyz, ← hxy]; ring
    _ = _ := by
      dsimp [S,X,Y,Z]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      have hj' := (mem_Ico.mp hj).2.le
      rw [Nat.cast_sub hj', Nat.cast_sub (mem_Ico.mp hi).2.le]
      ring

/-- At a degree with at most three active summands, the exponential jet is
the explicit cubic expression in the unnormalized moments. -/
theorem sparse_jet_cubic {n : ℕ} (hn : 0 < n) (a q : ℕ → ℂ)
    (rec : ∀ j < n, a (j+1) = ∑ i ∈ range (j+1),
      (j.choose i : ℂ) * a i * (-2 * ((j-i+1).factorial : ℂ) * q (j-i+1)))
    (short : ∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ 3) :
    a n / n.factorial = a 0 * (-2*q n + 2*(∑ j ∈ Ico 1 n, q j*q (n-j)) -
      (4/3 : ℂ)*(∑ j ∈ Ico 1 n, ∑ k ∈ Ico 1 (n-j), q j*q k*q (n-j-k))) := by
  let b : ℕ → ℂ := fun k => a k / k.factorial
  have h := normalize_jet a q rec n hn le_rfl
  change (n:ℂ)*b n = ∑ i ∈ range n, ((n-i : ℕ):ℂ)*(-2*q (n-i))*b i at h
  rw [Finset.sum_range_eq_add_Ico _ hn, Nat.sub_zero] at h
  have ht : (∑ i ∈ Ico 1 n, ((n-i : ℕ):ℂ)*(-2*q (n-i))*b i) =
      (4*a 0)*(∑ i ∈ Ico 1 n, ((n-i : ℕ):ℂ)*(q i*q (n-i))) -
      (4*a 0)*(∑ i ∈ Ico 1 n, ((n-i : ℕ):ℂ)*q (n-i)*
        (∑ j ∈ Ico 1 i, q j*q (i-j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    by_cases hq : q (n-i) = 0
    · simp [hq]
    have hshort : ∀ l : List ℕ, l.sum = i →
        (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ 2 := by
      intro l hl hal
      have hlen := short ((n-i)::l) (by simp [hl, Nat.sub_add_cancel hin.le]) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨by omega, hq⟩
        · exact hal j hj)
      simp only [List.length_cons] at hlen
      omega
    have hiJet : b i = _ := sparse_jet (n := i) (by omega) a q
      (fun j hj => rec j (by omega)) hshort
    rw [hiJet]
    ring
  have hb : b 0 = a 0 := by simp [b]
  rw [ht, hb] at h
  change b n = _
  apply mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hn : (n:ℂ) ≠ 0)
  linear_combination h + 2*a 0*reflected_weight q n - (4/3 : ℂ)*a 0*cubic_weight q n

end KrzyzJet

open Finset
open scoped ComplexConjugate InnerProductSpace

namespace KrzyzSparse

/-- Pythagoras and Cauchy–Schwarz control a projected inner product and its remainder together. -/
theorem projection_norm_budget {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y px py : V) (t : ℝ) (hx : ‖x‖ ^ 2 = t) (hy : ‖y‖ ^ 2 = t)
    (horth : ∀ a ∈ ({px, py} : Set V), ∀ b ∈ ({x-px, y-py} : Set V), inner ℂ a b = 0) :
    ‖inner ℂ x y - inner ℂ px py‖ + ‖inner ℂ px py‖ ≤ t := by
  have ox := horth px (by simp) (x-px) (by simp)
  have oy := horth py (by simp) (y-py) (by simp)
  have oxy := horth px (by simp) (y-py) (by simp)
  have oyx := horth py (by simp) (x-px) (by simp)
  have rev : inner ℂ (x-px) py = 0 := by rw [← inner_conj_symm, oyx]; simp
  have xx : ‖px‖ ^ 2 + ‖x-px‖ ^ 2 = t := by
    simpa [← sq, hx] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ox).symm
  have yy : ‖py‖ ^ 2 + ‖y-py‖ ^ 2 = t := by
    simpa [← sq, hy] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ oy).symm
  have hxy : inner ℂ x y - inner ℂ px py = inner ℂ (x-px) (y-py) := by
    rw [inner_sub_left] at rev
    rw [inner_sub_right] at oxy
    rw [inner_sub_left, inner_sub_right, inner_sub_right, sub_eq_zero.mp rev, sub_eq_zero.mp oxy]
    abel
  rw [hxy]
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) (x-px) (y-py)
  have h₂ := norm_inner_le_norm (𝕜 := ℂ) px py
  nlinarith only [h₁, h₂, xx, yy, sq_nonneg (‖px‖-‖py‖), sq_nonneg (‖x-px‖-‖y-py‖)]

/-- Inner products of weighted monomials equal their positively indexed moments. -/
theorem weighted_monomial_inner {m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖ = 1) (a b : ℕ) (hab : a ≤ b) :
    let v (j : ℕ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun i => (Real.sqrt (w i) : ℂ) * u i ^ j)
    inner ℂ (v a) (v b) = ∑ i, (w i : ℂ) * (u i)^(b-a) := by
  intro v
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  change ((Real.sqrt (w i) : ℂ) * u i ^ b) * (starRingEnd ℂ) ((Real.sqrt (w i) : ℂ) * u i ^ a) = _
  have hs : (Real.sqrt (w i) : ℂ)^2 = (w i : ℂ) := by exact_mod_cast Real.sq_sqrt (hw i)
  have hu' : u i ^ a * (starRingEnd ℂ) (u i ^ a) = 1 := by
    rw [Complex.mul_conj', norm_pow, hu]; simp
  rw [map_mul, Complex.conj_ofReal]
  conv_lhs => arg 1; arg 2; rw [← Nat.add_sub_of_le hab, pow_add]
  linear_combination (u i ^ (b-a)) * (((Real.sqrt (w i) : ℂ)^2) * hu' + hs)

/-- For a sparse degree the normalized quadratic moment and its complement share the total mass. -/
theorem moment_projection {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ) (t : ℝ) (q : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖ = 1) (ht : 0 < t) (hmass : ∑ i, w i = t)
    (hq : ∀ j, q j = ∑ i, (w i : ℂ) * u i ^ j)
    (hsparse : ∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ 2) :
    let S := ∑ j ∈ Ico 1 n, q j * q (n-j)
    ‖q n-S/(t : ℂ)‖ + ‖S/(t : ℂ)‖ ≤ t := by
  classical
  intro S
  let v (j : ℕ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun i => (Real.sqrt (w i) : ℂ) * u i ^ j)
  have ip {a b : ℕ} (hab : a ≤ b) : inner ℂ (v a) (v b) = q (b-a) :=
    (weighted_monomial_inner w u hw hu a b hab).trans (hq _).symm
  have q0 : q 0 = t := by simp [hq, ← hmass]
  have diag (i : ℕ) : inner ℂ (v i) (v i) = t := by simpa [q0] using ip (le_refl i)
  have nv (i : ℕ) : ‖v i‖ ^ 2 = t := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), diag]
    exact Complex.ofReal_re t
  let A := (Ico 1 n).filter (fun j => q j ≠ 0 ∧ q (n-j) ≠ 0)
  have facts {i : ℕ} (hi : i ∈ A) : (1 ≤ i ∧ i < n) ∧ q i ≠ 0 ∧ q (n-i) ≠ 0 := by
    simpa [A] using hi
  have off {j k : ℕ} (hj : j ∈ A) (hk : k ∈ A) (hjk : j < k) : inner ℂ (v j) (v k) = 0 := by
    rw [ip hjk.le]
    by_contra h
    obtain ⟨⟨hj1, _⟩, hjq, _⟩ := facts hj
    obtain ⟨⟨_, hkn⟩, _, hkq⟩ := facts hk
    have bad := hsparse [j, k-j, n-k] (by simp; omega) (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact ⟨by omega, by assumption⟩)
    norm_num at bad
  have off' {j k : ℕ} (hj : j ∈ A) (hk : k ∈ A) (hne : j ≠ k) : inner ℂ (v j) (v k) = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact off hj hk h
    · rw [← inner_conj_symm, off hk hj h]; simp
  let P (x : EuclideanSpace ℂ (Fin m)) := ∑ j ∈ A, (inner ℂ (v j) x / (t : ℂ)) • v j
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have same (x : EuclideanSpace ℂ (Fin m)) {i} (hi : i ∈ A) :
      inner ℂ (v i) (P x) = inner ℂ (v i) x := by
    simp only [P, inner_sum, inner_smul_right]
    rw [sum_eq_single i]
    · rw [diag, div_mul_cancel₀ _ ht']
    · intro j hj hji
      rw [off' hi hj hji.symm, mul_zero]
    · exact fun h => (h hi).elim
  have ortho (x y : EuclideanSpace ℂ (Fin m)) : inner ℂ (P x) (y-P y) = 0 := by
    change inner ℂ (∑ j ∈ A, (inner ℂ (v j) x / (t : ℂ)) • v j) _ = _
    rw [sum_inner]
    apply sum_eq_zero
    intro j hj
    rw [inner_smul_left, inner_sub_right, same y hj, sub_self, mul_zero]
  have projected : inner ℂ (P (v 0)) (P (v n)) = S / (t : ℂ) := by
    change inner ℂ (∑ j ∈ A, (inner ℂ (v j) (v 0) / (t : ℂ)) • v j) _ = _
    rw [sum_inner]
    calc
      _ = ∑ j ∈ A, (q j * q (n-j))/(t : ℂ) := by
        apply sum_congr rfl
        intro j hj
        rw [inner_smul_left, same _ hj, ip (facts hj).1.2.le, map_div₀,
          inner_conj_symm, ip (Nat.zero_le _), Nat.sub_zero, Complex.conj_ofReal]
        ring
      _ = S/(t : ℂ) := by
        rw [← sum_div]
        congr 1
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases h : q j ≠ 0 ∧ q (n-j) ≠ 0
        · simp [h]
        · simpa [h] using (not_and_or.mp h).elim (fun z => by simp [not_not.mp z]) (fun z => by simp [not_not.mp z])
  have h := projection_norm_budget (v 0) (v n) (P (v 0)) (P (v n)) t (nv 0) (nv n) (by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> apply ortho)
  simpa only [ip (Nat.zero_le n), Nat.sub_zero, projected] using h

end KrzyzSparse

open Finset

namespace KrzyzMass

/-- After dropping the weights `(k-i)/k` from the normalized recurrence,
the sum of coefficient norms up to `k` grows by a factor at most `1+2t`. -/
theorem geometric_jet_bound {n : ℕ} (b q : ℕ → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hm : ∀ j, ‖q j‖ ≤ t)
    (rec : ∀ k, 0 < k → k ≤ n → (k : ℂ) * b k =
      ∑ i ∈ range k, ((k-i : ℕ) : ℂ) * (-2*q (k-i)) * b i)
    (hn : 0 < n) :
    ‖b n‖ ≤ 2*t*‖b 0‖*(1+2*t)^(n-1) := by
  let mass (k : ℕ) := ∑ i ∈ range k, ‖b i‖
  have step (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : ‖b k‖ ≤ 2*t*mass k := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    apply (mul_le_mul_iff_right₀ hk').mp
    calc
      (k : ℝ) * ‖b k‖ = ‖(k : ℂ)*b k‖ := by simp
      _ ≤ ∑ i ∈ range k, ‖((k-i : ℕ) : ℂ) * (-2*q (k-i)) * b i‖ := by
        rw [rec k hk hkn]; apply norm_sum_le
      _ ≤ ∑ i ∈ range k, (k : ℝ) * (2*t) * ‖b i‖ := by
        apply sum_le_sum
        intro i _
        have hki : ((k-i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k i
        simp only [norm_mul, Complex.norm_natCast, norm_neg, Complex.norm_ofNat]
        gcongr
        exact hm _
      _ = (k : ℝ) * (2*t*mass k) := by dsimp only [mass]; rw [← Finset.mul_sum, mul_assoc]
  have cum (k : ℕ) (hk : k ≤ n) : mass (k+1) ≤ ‖b 0‖*(1+2*t)^k := by
    induction k with
    | zero => simp [mass]
    | succ k ih =>
      have hbase := ih (by omega)
      have hg := step (k+1) (by omega) hk
      have hs : mass (k+1+1) = mass (k+1)+‖b (k+1)‖ := sum_range_succ _ _
      calc
        _ = mass (k+1)+‖b (k+1)‖ := hs
        _ ≤ mass (k+1)*(1+2*t) := by linarith
        _ ≤ (‖b 0‖*(1+2*t)^k)*(1+2*t) := mul_le_mul_of_nonneg_right hbase (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have hc := cum (n-1) (by omega)
  rw [Nat.sub_add_cancel hn] at hc
  exact (step n hn le_rfl).trans (by rw [mul_assoc (2*t)]; exact mul_le_mul_of_nonneg_left hc (by positivity))

/-- An explicit mass test for the unnormalized finite atomic jet. -/
theorem mass_test {n : ℕ} (a q : ℕ → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hm : ∀ j, ‖q j‖ ≤ t) (ha : ‖a 0‖ = Real.exp (-t))
    (rec : ∀ j < n, a (j+1) = ∑ i ∈ range (j+1),
      (j.choose i : ℂ) * a i * (-2 * ((j-i+1).factorial : ℂ) * q (j-i+1)))
    (hn : 0 < n) (htest : t*(1+2*t)^(n-1) ≤ Real.exp (t-1)) :
    ‖a n/n.factorial‖ ≤ 2/Real.exp 1 := by
  have hb := geometric_jet_bound (fun i => a i/i.factorial) q t ht hm
    (KrzyzJet.normalize_jet a q rec) hn
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, ha] at hb
  have he : Real.exp (-t)*Real.exp (t-1) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_add, show -t+(t-1) = -1 by ring, Real.exp_neg]
  calc
    _ ≤ 2*t*Real.exp (-t)*(1+2*t)^(n-1) := hb
    _ = 2*(Real.exp (-t)*(t*(1+2*t)^(n-1))) := by ring
    _ ≤ 2*(Real.exp (-t)*Real.exp (t-1)) := by gcongr
    _ = _ := by rw [he, div_eq_mul_inv]

end KrzyzMass

namespace KrzyzScalar

/-- The cubic Taylor minorant handles the large-mass branch uniformly. -/
theorem mass_bound (t : ℝ) (ht : 0 ≤ t) :
    t * max 1 |1-t| ≤ Real.exp (t-1) := by
  have hlin : t ≤ Real.exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  rw [mul_max_of_nonneg _ _ ht, mul_one]
  apply max_le hlin
  by_cases h : t ≤ 2
  · have habs : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_of_le_one_right ht habs).trans hlin
  · let x := t-1
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hpoly := Real.sum_le_exp_of_nonneg hx 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hpoly
    have hsq := mul_nonneg (sq_nonneg (x-2)) (show 0 ≤ x+1 by linarith)
    rw [abs_of_nonpos (by linarith : 1-t ≤ 0)]
    change t * -(1-t) ≤ Real.exp x
    have he : t = x+1 := by dsimp [x]; ring
    rw [he]
    nlinarith

/-- Turn a projection estimate for the first two convolution terms into 2/e. -/
theorem norm_bound (t : ℝ) (q s a : ℂ) (ht : 0 < t)
    (ha : ‖a‖ = Real.exp (-t))
    (hp : ‖q - s/(t:ℂ)‖ + ‖s/(t:ℂ)‖ ≤ t) :
    ‖a * (-2*q + 2*s)‖ ≤ 2 / Real.exp 1 := by
  let z := s/(t:ℂ)
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs : (t:ℂ)*z = s := by dsimp [z]; field_simp
  let M : ℝ := max 1 |1-t|
  have hM : 1 ≤ M := le_max_left _ _
  have habs : |1-t| ≤ M := le_max_right _ _
  have hq : ‖q-s‖ ≤ M*t := calc
    ‖q-s‖ = ‖(q-z)+(1-(t:ℂ))*z‖ := by congr 1; rw [← hs]; ring
    _ ≤ ‖q-z‖ + ‖(1-(t:ℂ))*z‖ := norm_add_le _ _
    _ = ‖q-z‖ + |1-t| * ‖z‖ := by rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ M*‖q-z‖ + M*‖z‖ := add_le_add (le_mul_of_one_le_left (norm_nonneg _) hM)
      (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
    _ ≤ M*t := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hp (by linarith)
  have hmt : M*t ≤ Real.exp (t-1) := by simpa [M, mul_comm] using mass_bound t ht.le
  have he : Real.exp (-t) * Real.exp (t-1) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_add, show -t+(t-1) = -1 by ring, Real.exp_neg]
  calc
    ‖a * (-2*q + 2*s)‖ = 2 * (Real.exp (-t) * ‖q-s‖) := by
      rw [show -2*q+2*s = (-2)*(q-s) by ring, norm_mul, norm_mul, ha]
      norm_num
      ring
    _ ≤ 2 * (Real.exp (-t) * Real.exp (t-1)) := by gcongr; exact hq.trans hmt
    _ = 2 / Real.exp 1 := by rw [he, div_eq_mul_inv]

end KrzyzScalar

namespace OMA.R_mo_297054_R1_H2_R1_H2_R1

open Finset

/-- If the longest representation by active moments has length three, the
remaining problem is a single explicit cubic inequality in the atomic data. -/
def H1 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖ = 1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i : ℂ)*u i^k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∃ l : List ℕ, l.sum = n ∧ (∀ k ∈ l, 0 < k ∧ q k ≠ 0) ∧ l.length = 3) →
    (∀ l : List ℕ, l.sum = n → (∀ k ∈ l, 0 < k ∧ q k ≠ 0) → l.length ≤ 3) →
    Real.exp (-t) * ‖-2*q n + 2*(∑ j ∈ Ico 1 n, q j*q (n-j)) -
      (4/3 : ℂ)*(∑ j ∈ Ico 1 n, ∑ k ∈ Ico 1 (n-j), q j*q k*q (n-j-k))‖ ≤ 2 / Real.exp 1

/-- The higher-order problem only uses ordinary Taylor coefficients and only
the masses outside the explicit majorant test. At least four active indices
must add to the selected degree. -/
def H2 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖ = 1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i : ℂ)*u i^k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∃ l : List ℕ, l.sum = n ∧ (∀ k ∈ l, 0 < k ∧ q k ≠ 0) ∧ 4 ≤ l.length) →
    ∀ b : ℕ → ℂ, ‖b 0‖ = Real.exp (-t) →
      (∀ k : ℕ, 0 < k → k ≤ n →
        (k:ℂ)*b k = ∑ i ∈ range k, ((k-i : ℕ):ℂ)*(-2*q (k-i))*b i) →
      ‖b n‖ ≤ 2 / Real.exp 1

theorem main : H1 → H2 → OMA.R_mo_297054_R1_H2_R1.H2 := by
  intro cubic higher n m hn hm w u hw hu a ha rec
  let t := ∑ i, w i
  let q (k : ℕ) : ℂ := ∑ i, (w i : ℂ)*u i^k
  have hrec : ∀ j < n, a (j+1) = ∑ i ∈ range (j+1),
      (j.choose i : ℂ)*a i*(-2*((j-i+1).factorial : ℂ)*q (j-i+1)) := rec
  have ht : 0 ≤ t := Finset.sum_nonneg (fun i _ => hw i)
  have hq (k : ℕ) : ‖q k‖ ≤ t := calc
    ‖q k‖ ≤ ∑ i, ‖(w i : ℂ)*u i^k‖ := norm_sum_le _ _
    _ = t := by simp [norm_mul, norm_pow, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _), t]
  by_cases htest : t*(1+2*t)^(n-1) ≤ Real.exp (t-1)
  · exact KrzyzMass.mass_test a q t ht hq ha hrec (by omega) htest
  have hpos : 0 < t := by
    by_contra! h
    have hz := le_antisymm h ht
    simp [hz, (Real.exp_pos _).le] at htest
  by_cases short : ∀ l : List ℕ, l.sum = n → (∀ k ∈ l, 0 < k ∧ q k ≠ 0) → l.length ≤ 2
  · rw [KrzyzJet.sparse_jet (by omega) a q hrec short]
    apply KrzyzScalar.norm_bound t (q n) _ (a 0) hpos ha
    exact KrzyzSparse.moment_projection w u t q hw hu hpos rfl (fun _ => rfl) short
  by_cases three : ∀ l : List ℕ, l.sum = n → (∀ k ∈ l, 0 < k ∧ q k ≠ 0) → l.length ≤ 3
  · push_neg at short
    obtain ⟨l, hsum, hmem, hlen⟩ := short
    have h3 := three l hsum hmem
    rw [KrzyzJet.sparse_jet_cubic (by omega) a q hrec three, norm_mul, ha]
    exact cubic n m hn hm w u hw hu (lt_of_not_ge htest) ⟨l, hsum, hmem, by omega⟩ three
  · push_neg at three
    obtain ⟨l, hsum, hmem, hlen⟩ := three
    apply higher n m hn hm w u hw hu (lt_of_not_ge htest) ⟨l, hsum, hmem, by omega⟩
      (fun i => a i / i.factorial)
    · simpa using ha
    · exact KrzyzJet.normalize_jet a q hrec

end OMA.R_mo_297054_R1_H2_R1_H2_R1
