import OMAStatements.S_arxiv_2206_15373
import Mathlib

/-!
Credit: @bigdegenenergy

Complementary slackness from Poisson summation.  H1 is the sharp three-point lattice bound
for D4 without the two vanishing conditions: a Schwartz function f on R^4 x R^4 with
f 0 = 1, Fourier transform 4 at 0, f nonpositive on the lattice-length region away from 0,
and a nonnegative real Fourier transform.  H2 is the Poisson summation formula for the
lattice D4 x D4 (covolume 4) and its dual lattice.  The file proves that the vanishing of f
on the nonzero lattice points and of the Fourier transform on the nonzero dual points
follows: both nonzero parts of the Poisson identity have opposite signs and the same sum,
so every term is zero.
-/

namespace OMA.R_arxiv_2206_15373_R1

open MeasureTheory
open scoped RealInnerProductSpace

/-- Sharp three-point lattice bound for D4, without the vanishing conditions. -/
def H1 : Prop :=
  ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ℝ,
    f 0 = 1 ∧
    (∫ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (f z : ℂ) * Complex.exp
      (-2 * (Real.pi : ℂ) * Complex.I *
        ((⟪z.1, (0 : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)).1⟫ +
          ⟪z.2, (0 : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)).2⟫ : ℝ) : ℂ))) = 4 ∧
    (∀ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), z ≠ 0 →
      (z.1 = 0 ∨ Real.sqrt 2 ≤ ‖z.1‖) → (z.2 = 0 ∨ Real.sqrt 2 ≤ ‖z.2‖) →
      (z.1 + z.2 = 0 ∨ Real.sqrt 2 ≤ ‖z.1 + z.2‖) →
      (z.1 - z.2 = 0 ∨ Real.sqrt 2 ≤ ‖z.1 - z.2‖) → f z ≤ 0) ∧
    (∀ w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      0 ≤ (∫ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ : ℝ) : ℂ))).re ∧
      (∫ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ : ℝ) : ℂ))).im = 0)

/-- Poisson summation for the lattice D4 x D4 (covolume 4) and its dual lattice. -/
def H2 : Prop :=
  ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ℝ,
    Summable (fun z : {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.1 i = (a i : ℝ)) ∧
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.2 i = (a i : ℝ))} => f z.1) ∧
    Summable (fun w : {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.1, y⟫ = (k : ℝ)) ∧
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.2, y⟫ = (k : ℝ))} =>
      (∫ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, w.1.1⟫ + ⟪z.2, w.1.2⟫ : ℝ) : ℂ))).re) ∧
    ∑' z : {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.1 i = (a i : ℝ)) ∧
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.2 i = (a i : ℝ))}, f z.1 =
      (1 / 4 : ℝ) * ∑' w : {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.1, y⟫ = (k : ℝ)) ∧
        (∀ y : EuclideanSpace ℝ (Fin 4), (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
          ∃ k : ℤ, ⟪w.2, y⟫ = (k : ℝ))},
      (∫ z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, w.1.1⟫ + ⟪z.2, w.1.2⟫ : ℝ) : ℂ))).re

/-- Two sums with one fixed term each: if the other terms have opposite signs and the
Poisson identity holds, all other terms vanish. -/
theorem slack {ι κ : Type*} {g : ι → ℝ} {h : κ → ℝ} (hg : Summable g) (hh : Summable h)
    (i0 : ι) (k0 : κ) (hgi : ∀ i, i ≠ i0 → g i ≤ 0) (hhk : ∀ k, 0 ≤ h k)
    (hg0 : g i0 = 1) (hh0 : h k0 = 4) (hp : ∑' i, g i = 1 / 4 * ∑' k, h k) :
    (∀ i, i ≠ i0 → g i = 0) ∧ (∀ k, k ≠ k0 → h k = 0) := by
  classical
  have HG := hasSum_ite_sub_hasSum hg.hasSum i0
  have HH := hasSum_ite_sub_hasSum hh.hasSum k0
  have hG : ∀ n, (if n = i0 then (0 : ℝ) else g n) ≤ 0 := by
    intro n
    split_ifs with hn
    · exact le_rfl
    · exact hgi n hn
  have hH : ∀ n, 0 ≤ (if n = k0 then (0 : ℝ) else h n) := by
    intro n
    split_ifs with hn
    · exact le_rfl
    · exact hhk n
  have s1 : ∑' i, g i - g i0 ≤ 0 := hasSum_le hG HG hasSum_zero
  have s2 : 0 ≤ ∑' k, h k - h k0 := hasSum_le hH hasSum_zero HH
  rw [hg0] at s1 HG
  rw [hh0] at s2 HH
  have e1 : ∑' i, g i - 1 = 0 := by linarith
  have e2 : ∑' k, h k - 4 = 0 := by linarith
  rw [e1] at HG
  rw [e2] at HH
  have HG' : HasSum (fun n => -(if n = i0 then (0 : ℝ) else g n)) 0 := by
    simpa using HG.neg
  rw [hasSum_zero_iff_of_nonneg (fun n => neg_nonneg.mpr (hG n))] at HG'
  rw [hasSum_zero_iff_of_nonneg hH] at HH
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · have := congrFun HG' i
    simp only [if_neg hi, Pi.zero_apply] at this
    linarith
  · have := congrFun HH k
    simp only [if_neg hk, Pi.zero_apply] at this
    exact this

theorem int_sq_facts (n : ℤ) : n ≤ n * n ∧ -n ≤ n * n ∧ ∃ k, n * n = n + (k + k) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases le_or_gt n 0 with h | h
    · nlinarith
    · have : 1 ≤ n := h
      nlinarith
  · rcases le_or_gt 0 n with h | h
    · nlinarith
    · have : n ≤ -1 := by omega
      nlinarith
  · obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
    exact ⟨k, by linear_combination hk⟩

theorem d4_len (x : EuclideanSpace ℝ (Fin 4))
    (hx : ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, x i = (a i : ℝ)) :
    x = 0 ∨ Real.sqrt 2 ≤ ‖x‖ := by
  obtain ⟨a, he, hx⟩ := hx
  by_cases h0 : ∀ i, a i = 0
  · left
    ext i
    simp [hx, h0]
  · right
    obtain ⟨j, hj⟩ := not_forall.mp h0
    have key : (2 : ℤ) ≤ ∑ i, a i * a i := by
      rw [Fin.sum_univ_four]
      rw [Fin.sum_univ_four] at he
      obtain ⟨p0, q0, k0, e0⟩ := int_sq_facts (a 0)
      obtain ⟨p1, q1, k1, e1⟩ := int_sq_facts (a 1)
      obtain ⟨p2, q2, k2, e2⟩ := int_sq_facts (a 2)
      obtain ⟨p3, q3, k3, e3⟩ := int_sq_facts (a 3)
      obtain ⟨m, hm⟩ := he
      generalize a 0 * a 0 = s0 at *
      generalize a 1 * a 1 = s1 at *
      generalize a 2 * a 2 = s2 at *
      generalize a 3 * a 3 = s3 at *
      fin_cases j <;> simp at hj <;> omega
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    have hs : ∑ i, ‖x i‖ ^ 2 = ((∑ i, a i * a i : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, hx i]
      ring
    rw [hs]
    exact_mod_cast key

theorem d4_add (x y : EuclideanSpace ℝ (Fin 4))
    (hx : ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, x i = (a i : ℝ))
    (hy : ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) :
    ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, (x + y) i = (a i : ℝ) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a + b, ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact ha.add hb
  · simp [hxa, hyb]

theorem d4_sub (x y : EuclideanSpace ℝ (Fin 4))
    (hx : ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, x i = (a i : ℝ))
    (hy : ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) :
    ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, (x - y) i = (a i : ℝ) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a - b, ?_, fun i => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact ha.sub hb
  · simp [hxa, hyb]

theorem d4_zero : ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧
    ∀ i, (0 : EuclideanSpace ℝ (Fin 4)) i = (a i : ℝ) :=
  ⟨0, by simp, fun i => by simp⟩

theorem dual_zero : ∀ y : EuclideanSpace ℝ (Fin 4),
    (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, y i = (a i : ℝ)) →
      ∃ k : ℤ, ⟪(0 : EuclideanSpace ℝ (Fin 4)), y⟫ = (k : ℝ) :=
  fun _ _ => ⟨0, by simp⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_15373.main := by
  intro h1 h2
  obtain ⟨f, hf0, hF0, h3, h4⟩ := h1
  obtain ⟨hs1, hs2, hp⟩ := h2 f
  have hfin := slack hs1 hs2 ⟨0, d4_zero, d4_zero⟩ ⟨0, dual_zero, dual_zero⟩
    (by
      rintro ⟨z, hz1, hz2⟩ hne
      have hz : z ≠ 0 := fun h => hne (Subtype.ext h)
      exact h3 z hz (d4_len _ hz1) (d4_len _ hz2) (d4_len _ (d4_add _ _ hz1 hz2))
        (d4_len _ (d4_sub _ _ hz1 hz2)))
    (fun w => (h4 w.1).1) hf0 ((congrArg Complex.re hF0).trans (by norm_num)) hp
  refine ⟨f, hf0, hF0, h3, h4, ?_, ?_⟩
  · intro z hz hz1 hz2
    exact hfin.1 ⟨z, hz1, hz2⟩ (fun h => hz (congrArg Subtype.val h))
  · intro w hw hw1 hw2
    have hre := hfin.2 ⟨w, hw1, hw2⟩ (fun h => hw (congrArg Subtype.val h))
    have him := (h4 w).2
    apply Complex.ext
    · rw [Complex.zero_re]
      exact hre
    · rw [Complex.zero_im]
      exact him

end OMA.R_arxiv_2206_15373_R1
