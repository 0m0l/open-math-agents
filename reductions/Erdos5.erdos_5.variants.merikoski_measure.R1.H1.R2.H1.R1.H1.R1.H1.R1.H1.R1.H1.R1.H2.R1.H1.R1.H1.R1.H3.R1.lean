import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the zero-counting estimate (harmonic sum over zeros up to height T):
- H1: Jensen's zero count on fixed discs. If f is holomorphic on the closed disc of
  radius 3 about s0, f(s0) is nonzero and |f| is at most M |f(s0)| there, then any
  multiset of zeros in the disc of radius 5/2 (multiplicity at most the order) has
  at most A log M + A elements.
- H2: polynomial growth of a real primitive L-function on the disc of radius 3 about
  2 + i t, relative to its value at the center: |L(w)| at most B (d(|t|+2))^3 |L(2+it)|.
The main proof covers the zeros by unit windows k at most |Im rho| at most k+1 (both
signs), counts each window with H1 and H2 at the center 2 + i(k + 1/2), and sums
the weights 1/(1+k) with the harmonic bound H(n) at most 1 + log n.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

open Filter Real Finset Function
open scoped Topology BigOperators Classical

-- Jensen's zero count on a fixed pair of discs.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
      DifferentiableOn ℂ f (Metric.closedBall s₀ 3) → f s₀ ≠ 0 →
      (∀ w ∈ Metric.closedBall s₀ 3, ‖f w‖ ≤ M * ‖f s₀‖) →
      ∀ Z : Multiset ℂ, (∀ ρ ∈ Z, ρ ∈ Metric.closedBall s₀ (5 / 2)) →
        (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt f ρ) →
        (Z.card : ℝ) ≤ A * Real.log M + A

-- Polynomial growth of L on discs of radius 3 around 2 + i t, relative to the center.
def H2 : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ t : ℝ, ∀ w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 3,
        ‖χ.LFunction w‖ ≤
          B * ((d : ℝ) * (|t| + 2)) ^ 3 * ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

lemma sum_ite_card (Z : Multiset ℂ) (p : ℂ → Prop) [DecidablePred p] (c : ℝ) :
    (Z.map fun ρ => if p ρ then c else 0).sum = (Z.filter p).card * c := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : p a
    · simp [Multiset.filter_cons_of_pos _ h, h, ih]; ring
    · simp [Multiset.filter_cons_of_neg _ h, h, ih]

lemma sum_map_fsum (Z : Multiset ℂ) (s : Finset ℕ) (g : ℕ → ℂ → ℝ) :
    (Z.map fun ρ => ∑ k ∈ s, g k ρ).sum = ∑ k ∈ s, (Z.map fun ρ => g k ρ).sum := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons a s' ih => simp [ih, Finset.sum_add_distrib]

lemma ne_one_of_prim {d : ℕ} [NeZero d] (hd : 2 < d) (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  have h := DirichletCharacter.conductor_one (R := ℂ) (n := d)
  unfold DirichletCharacter.IsPrimitive at hp
  omega

lemma window (h1 : H1) (h2 : H2) : ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
    ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ t : ℝ, ∀ Z : Multiset ℂ,
        (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 / 2) →
        (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) →
        (Z.card : ℝ) ≤ A * Real.log (B * ((d : ℝ) * (|t| + 2)) ^ 3) + A := by
  obtain ⟨A, hA, hJ⟩ := h1
  obtain ⟨B, hB, hG⟩ := h2
  refine ⟨A, B, hA, hB, ?_⟩
  intro d _ hd χ hp hr t Z hZ hc
  have hχ := ne_one_of_prim hd χ hp
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  have hd1 : (1 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [abs_nonneg t]
  have hM : 1 ≤ B * ((d : ℝ) * (|t| + 2)) ^ 3 := by
    have : 1 ≤ ((d : ℝ) * (|t| + 2)) ^ 3 := one_le_pow₀ hd1
    nlinarith
  have hne : χ.LFunction s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [hs₀])
  refine hJ χ.LFunction s₀ _ hM
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hne
    (fun w hw => hG d hd χ hp hr t w hw) Z ?_ hc
  intro ρ hρ
  obtain ⟨h0, h1, h2⟩ := hZ ρ hρ
  rw [Metric.mem_closedBall, Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (ρ - s₀).re = ρ.re - 2 := by simp [hs₀]
  have e2 : (ρ - s₀).im = ρ.im - t := by simp [hs₀]
  rw [e1, e2]
  have : |ρ.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  linarith

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨A, B, hA, hB, hW⟩ := window h1 h2
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB
  set C : ℝ := A * Real.log B + 7 * A with hC
  have hC0 : 0 < C := by positivity
  refine ⟨4 * C, by positivity, ?_⟩
  intro d _ hd χ hp hr T hT Z hZ hc
  set L : ℝ := Real.log ((d : ℝ) * (T + 2)) with hL
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdT : (12 : ℝ) ≤ (d : ℝ) * (T + 2) := by nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set N : ℕ := ⌊T⌋₊ with hN
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  let P : ℕ → ℂ → Prop := fun k ρ => (k : ℝ) ≤ ρ.im ∧ ρ.im ≤ k + 1
  let Q : ℕ → ℂ → Prop := fun k ρ => (k : ℝ) ≤ -ρ.im ∧ -ρ.im ≤ k + 1
  let c : ℕ → ℝ := fun k => 1 / (1 + (k : ℝ))
  let g : ℕ → ℂ → ℝ := fun k ρ => (if P k ρ then c k else 0) + (if Q k ρ then c k else 0)
  -- count in each window
  have hcard : ∀ k ∈ range (N + 1), ∀ R : ℕ → ℂ → Prop, (R = P ∨ R = Q) →
      ((Z.filter (R k)).card : ℝ) ≤ C * L := by
    intro k hk R hR
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkT : (k : ℝ) ≤ T := le_trans (by exact_mod_cast hkN) hNT
    set t : ℝ := if R = P then (k : ℝ) + 1 / 2 else -((k : ℝ) + 1 / 2) with ht
    have hta : |t| = (k : ℝ) + 1 / 2 := by
      rw [ht]; split_ifs
      · exact abs_of_nonneg (by positivity)
      · rw [abs_neg]; exact abs_of_nonneg (by positivity)
    have hw := hW d hd χ hp hr t (Z.filter (R k)) ?_ ?_
    · rw [hta] at hw
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hpos : 0 < (d : ℝ) * ((k : ℝ) + 1 / 2 + 2) := by positivity
      have hsq : (d : ℝ) * ((k : ℝ) + 1 / 2 + 2) ≤ ((d : ℝ) * (T + 2)) ^ 2 := by
        nlinarith
      have hl := Real.log_le_log hpos hsq
      rw [Real.log_pow] at hl
      push_cast at hl
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hw
      push_cast at hw
      have : A * (Real.log B + 3 * Real.log ((d : ℝ) * ((k : ℝ) + 1 / 2 + 2))) + A ≤ C * L := by
        rw [hC]
        nlinarith [mul_le_mul_of_nonneg_left hl hA.le, mul_nonneg hA.le hlB]
      linarith
    · intro ρ hρ
      rw [Multiset.mem_filter] at hρ
      obtain ⟨hz, h0, h1, _⟩ := hZ ρ hρ.1
      refine ⟨h0, h1, ?_⟩
      rcases hR with rfl | rfl
      · have hPk := hρ.2
        simp only [P] at hPk
        rw [ht, if_pos rfl, abs_le]
        constructor <;> linarith [hPk.1, hPk.2]
      · have hQk := hρ.2
        simp only [Q] at hQk
        have hPQ : (Q ≠ P) := by
          intro hE
          have h0 : P 0 Complex.I := by simp only [P]; norm_num
          rw [← hE] at h0
          simp only [Q] at h0
          norm_num at h0
        rw [ht, if_neg hPQ, abs_le]
        constructor <;> linarith [hQk.1, hQk.2]
    · intro ρ
      refine le_trans ?_ (hc ρ)
      exact_mod_cast Multiset.count_le_of_le ρ (Multiset.filter_le _ Z)
  -- pointwise domination
  have hpt : ∀ ρ ∈ Z, 1 / (1 + |ρ.im|) ≤ ∑ k ∈ range (N + 1), g k ρ := by
    intro ρ hρ
    obtain ⟨_, _, _, hiT⟩ := hZ ρ hρ
    set k0 : ℕ := ⌊|ρ.im|⌋₊
    have hk0 : (k0 : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
    have hk1 : |ρ.im| < k0 + 1 := Nat.lt_floor_add_one _
    have hk0N : k0 ≤ N := Nat.floor_le_floor hiT
    have hnn : ∀ k ∈ range (N + 1), 0 ≤ g k ρ := by
      intro k _
      simp only [g, c]
      split_ifs <;> positivity
    have hone := Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hk0N))
    refine le_trans ?_ hone
    have hck : 1 / (1 + |ρ.im|) ≤ c k0 := by
      simp only [c]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hc0 : 0 ≤ c k0 := by simp only [c]; positivity
    simp only [g]
    rcases le_or_gt 0 ρ.im with him | him
    · have hP : P k0 ρ := by
        simp only [P]; rw [abs_of_nonneg him] at hk0 hk1; constructor <;> linarith
      rw [if_pos hP]
      split_ifs <;> linarith
    · have hQ : Q k0 ρ := by
        simp only [Q]; rw [abs_of_neg him] at hk0 hk1; constructor <;> linarith
      rw [if_pos hQ]
      split_ifs <;> linarith
  have hsum1 : (Z.map fun ρ => 1 / (1 + |ρ.im|)).sum ≤
      (Z.map fun ρ => ∑ k ∈ range (N + 1), g k ρ).sum :=
    Multiset.sum_map_le_sum_map _ _ hpt
  rw [sum_map_fsum] at hsum1
  have hsum2 : ∀ k ∈ range (N + 1), (Z.map fun ρ => g k ρ).sum ≤ 2 * C * L * c k := by
    intro k hk
    simp only [g]
    rw [Multiset.sum_map_add, sum_ite_card, sum_ite_card]
    have a1 := hcard k hk P (Or.inl rfl)
    have a2 := hcard k hk Q (Or.inr rfl)
    have hc0 : 0 ≤ c k := by simp only [c]; positivity
    have b1 := mul_le_mul_of_nonneg_right a1 hc0
    have b2 := mul_le_mul_of_nonneg_right a2 hc0
    refine le_trans (le_of_eq ?_) ((add_le_add b1 b2).trans (le_of_eq (by ring)))
    congr
  have hsum3 := Finset.sum_le_sum hsum2
  rw [← Finset.mul_sum] at hsum3
  have hharm : ∑ k ∈ range (N + 1), c k = (harmonic (N + 1) : ℝ) := by
    simp only [c, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have hh := harmonic_le_one_add_log (N + 1)
  have hlogN : Real.log ((N + 1 : ℕ) : ℝ) ≤ L := by
    rw [hL]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  rw [hharm] at hsum3
  have hCL : 0 ≤ 2 * C * L := by positivity
  have := mul_le_mul_of_nonneg_left (hh.trans (by linarith : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 1 + L)) hCL
  nlinarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
