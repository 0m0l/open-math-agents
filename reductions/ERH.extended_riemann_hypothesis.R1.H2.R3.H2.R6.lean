import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R3
import Mathlib

/-!
# A finite least-squares test with one omitted column

At a real center let a be the Taylor series of the regularized zeta
function and b that of its reciprocal. In the truncation through order n,
approximate the constant 1 by the first n shifts of a, omitting shift n.
The approximant may change at every order. Only the direct series enters
this finite problem.

At a new record of the weighted reciprocal coefficients, multiplication
by b gives a separating functional on the residual vectors. Its norm is
controlled by a geometric sum. Thus sufficiently small squared error on
the larger radius rules out every late record on the smaller radius.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R6

open NumberField Finset PowerSeries

/-- Local Taylor inversion at real centers in the half-plane of absolute convergence. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ),
    let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
    let W := fun z : ℂ => (z - 1) * dedekindZeta K z
    PowerSeries.mk (fun i => iteratedDeriv i W A / i.factorial) *
      PowerSeries.mk (fun i => iteratedDeriv i (fun z => (W z)⁻¹) A / i.factorial) = 1

/-- A finite test using only the first n+1 direct coefficients. The entries
of p above degree n have no effect, and its entry at degree n must vanish. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (j : ℕ), ∃ m ≥ j,
    let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
    let W := fun z : ℂ => (z - 1) * dedekindZeta K z
    let a := PowerSeries.mk (fun i => iteratedDeriv i W A / i.factorial)
    let r := (2 : ℝ) ^ m + 3 / 2 - 1 / (j + 1 : ℝ)
    ∃ R : ℝ, r < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ p : PowerSeries ℂ, coeff n p = 0 ∧
      ∑ i ∈ range (n+1), (‖coeff i (1 - a * p)‖ * R^i)^2 < 1 - (r/R)^2

/-- Convert the quadratic error budget into a strict contraction on the inner scale. -/
lemma contract (e : PowerSeries ℂ) (n : ℕ) {r R : ℝ} (hr : 0 < r) (hlt : r < R)
    (he : ∑ i ∈ range (n+1), (‖coeff i e‖ * R^i)^2 < 1 - (r/R)^2) :
    ∑ i ∈ range (n+1), ‖coeff i e‖ * r^i < 1 := by
  have hR := hr.trans hlt
  let q := r/R
  have hq : 0 < q := div_pos hr hR
  have hg : 0 < ∑ i ∈ range (n+1), (q^i)^2 :=
    sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr (by omega))
  have hgeom : (1-q^2) * (∑ i ∈ range (n+1), (q^i)^2) ≤ 1 := by
    simp_rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
    linarith [mul_geom_sum (q^2) (n+1), pow_nonneg (sq_nonneg q) (n+1)]
  have hsq : (∑ i ∈ range (n+1), ‖coeff i e‖ * r^i)^2 < 1 := by
    calc
      _ = (∑ i ∈ range (n+1), (‖coeff i e‖ * R^i) * q^i)^2 := by
        congr 1
        apply sum_congr rfl
        intro i _
        rw [mul_assoc, ← mul_pow, show R*q = r by exact mul_div_cancel₀ r hR.ne']
      _ ≤ _ := sum_mul_sq_le_sq_mul_sq (range (n+1))
        (fun i => ‖coeff i e‖ * R^i) (fun i => q^i)
      _ < _ := mul_lt_mul_of_pos_right he hg
      _ ≤ 1 := hgeom
  nlinarith

/-- The last coordinate of the residual times b is exactly the last coordinate of b.
A positive weighted maximum there is therefore impossible. -/
lemma exclude_record (a b p : PowerSeries ℂ) (hab : a*b = 1) (n : ℕ)
    (hp : coeff n p = 0) {r : ℝ} (hr : 0 < r)
    (he : ∑ i ∈ range (n+1), ‖coeff i (1-a*p)‖ * r^i < 1)
    (hpos : 0 < ‖coeff n b‖ * r^n)
    (hmax : ∀ i ≤ n, ‖coeff i b‖ * r^i ≤ ‖coeff n b‖ * r^n) : False := by
  let e := 1 - a*p
  let M := ‖coeff n b‖ * r^n
  have hid : e*b = b-p := by
    dsimp [e]
    rw [sub_mul, one_mul, mul_right_comm a p b, hab, one_mul]
  have hlast : coeff n b = ∑ i ∈ range (n+1), coeff i e * coeff (n-i) b := by
    have ht := congrArg (coeff n) hid
    rw [map_sub, hp, sub_zero, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i e * coeff j b)] at ht
    exact ht.symm
  apply lt_irrefl M
  calc
    M = ‖∑ i ∈ range (n+1), coeff i e * coeff (n-i) b‖ * r^n := by
      rw [← hlast]
    _ ≤ (∑ i ∈ range (n+1), ‖coeff i e * coeff (n-i) b‖) * r^n :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ (∑ i ∈ range (n+1), ‖coeff i e‖ * r^i) * M := by
      rw [sum_mul, sum_mul]
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ n := by simpa using hi
      have split : r^n = r^i * r^(n-i) := by rw [← pow_add, Nat.add_sub_of_le hi']
      rw [norm_mul, split]
      calc
        _ = (‖coeff i e‖ * r^i) * (‖coeff (n-i) b‖ * r^(n-i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmax (n-i) (by omega)) (by positivity)
    _ < M := mul_lt_of_lt_one_left hpos he

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3.H2 := by
  intro localInv approx K _ _ j
  obtain ⟨m, hm, R, hR, N, hN⟩ := approx K j
  let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
  let W := fun z : ℂ => (z - 1) * dedekindZeta K z
  let a := PowerSeries.mk (fun i => iteratedDeriv i W A / i.factorial)
  let b := PowerSeries.mk (fun i => iteratedDeriv i (fun z => (W z)⁻¹) A / i.factorial)
  let r := (2 : ℝ) ^ m + 3 / 2 - 1 / (j + 1 : ℝ)
  have hr : 0 < r := by
    have h : 1 / (j + 1 : ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    dsimp [r]
    linarith [show 0 < (2 : ℝ)^m by positivity]
  let u := fun i : ℕ => ‖coeff i b‖ * r^i
  obtain ⟨d, _, hd⟩ := exists_max_image (range (N+1)) u (nonempty_range_iff.mpr (by omega))
  refine ⟨m, hm, u d, ?_⟩
  intro k
  have hub : u k ≤ u d := by
    by_contra! h
    obtain ⟨n, hnk, hn⟩ := exists_max_image (range (k+1)) u (nonempty_range_iff.mpr (by omega))
    have hle : n ≤ k := by simpa using hnk
    have hdn := h.trans_le (hn k (by simp))
    have hnN : N ≤ n := by
      by_contra! hsmall
      exact hdn.not_ge (hd n (mem_range.mpr (by omega)))
    obtain ⟨p, hp, he⟩ := hN n hnN
    have hpos : 0 < u n := lt_of_le_of_lt (by dsimp [u]; positivity) hdn
    exact exclude_record a b p (localInv K m) n hp hr (contract (1-a*p) n hr hR he)
      hpos (fun i hi => hn i (mem_range.mpr (by omega)))
  change ‖iteratedDeriv k (fun z => (W z)⁻¹) A / k.factorial‖ * r^k ≤ u d
  simpa only [u, b, coeff_mk] using hub

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R6
