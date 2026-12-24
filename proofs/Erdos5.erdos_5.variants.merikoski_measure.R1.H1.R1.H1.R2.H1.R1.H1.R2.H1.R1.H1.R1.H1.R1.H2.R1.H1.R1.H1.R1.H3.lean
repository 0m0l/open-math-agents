import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/888e6a542a0f62fa473c333d7cd7f68e1e8d1b43/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean
-- Adapted to quadratic characters by @wholien. The disc estimates only need primitivity and d > 2.

section SA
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

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.A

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

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.A
end SA

section SB
-- Jensen zero count: Mathlib AnalyticOnNhd.sum_divisor_le applied to f / f(s0)
-- on radii 5/2 and 29/10 (inside the disc of radius 3 where f is analytic).

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.B
end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.B

open Filter Real Finset Function

theorem OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.solB : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.A.H1 := by
  unfold OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.A.H1
  have hlog : 0 < Real.log ((29 / 10 : ℝ) / (5 / 2)) := Real.log_pos (by norm_num)
  refine ⟨1 / Real.log ((29 / 10 : ℝ) / (5 / 2)), by positivity, ?_⟩
  intro f s₀ M hM hf hfs hb Z hZ hc
  set a : ℂ := (f s₀)⁻¹ with ha
  set g : ℂ → ℂ := fun z => a * f z with hg
  have hfa : AnalyticOnNhd ℂ f (Metric.ball s₀ 3) :=
    (hf.mono Metric.ball_subset_closedBall).analyticOnNhd Metric.isOpen_ball
  have hab : |(29 / 10 : ℝ)| = 29 / 10 := abs_of_pos (by norm_num)
  have hrb : |(5 / 2 : ℝ)| = 5 / 2 := abs_of_pos (by norm_num)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall s₀ |(29 / 10 : ℝ)|) := by
    intro z hz
    rw [hab, Metric.mem_closedBall] at hz
    exact analyticAt_const.mul (hfa z (by rw [Metric.mem_ball]; linarith))
  have hg1 : g s₀ = 1 := inv_mul_cancel₀ hfs
  have hgc : g s₀ ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hgb : ∀ z ∈ Metric.sphere s₀ |(29 / 10 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [hab, mem_sphere_iff_norm] at hz
    have hz3 : z ∈ Metric.closedBall s₀ 3 := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]; norm_num
    have h := hb z hz3
    have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs
    simp only [hg, ha, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hpos]
    linarith [mul_comm M ‖f s₀‖]
  have J := hga.sum_divisor_le (r := 5 / 2) (by rw [hrb]; norm_num) (by rw [hrb, hab]; norm_num)
    hM hgc hgb
  rw [hg1, norm_one, div_one, hrb] at J
  set D := MeromorphicOn.divisor g (Metric.closedBall s₀ (5 / 2)) with hD
  have hgaU : AnalyticOnNhd ℂ g (Metric.closedBall s₀ (5 / 2)) :=
    hga.mono (Metric.closedBall_subset_closedBall (by rw [hab]; norm_num))
  have hcount : ∀ u ∈ Z.toFinset, ((Z.count u : ℕ) : ℤ) ≤ D u := by
    intro u hu
    have huU : u ∈ Metric.closedBall s₀ (5 / 2) := hZ u (Multiset.mem_toFinset.mp hu)
    have hfu : AnalyticAt ℂ f u := hfa u (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at huU; linarith)
    have hord : analyticOrderAt g u = analyticOrderAt f u := by
      change analyticOrderAt ((fun _ : ℂ => a) • f) u = _
      rw [analyticOrderAt_smul analyticAt_const hfu]
      rw [(analyticAt_const (v := a)).analyticOrderAt_eq_zero.mpr (by simp [ha, hfs]), zero_add]
    have hne : analyticOrderAt g u ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hgaU (convex_closedBall _ _).isPreconnected
        (Metric.mem_closedBall_self (by norm_num)) huU
        (by rw [(hgaU s₀ (Metric.mem_closedBall_self (by norm_num))).analyticOrderAt_eq_zero.mpr hgc];
            exact ENat.zero_ne_top)
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hgaU huU]
    have hc' := hc u
    rw [← hord] at hc'
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn] at hc' ⊢
    simp only [ENat.map_coe, WithTop.untop₀_coe]
    exact_mod_cast hc'
  have hfin := D.finiteSupport (isCompact_closedBall s₀ (5 / 2))
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgaU u
  have hsum : ((Z.card : ℕ) : ℤ) ≤ ∑ᶠ u, D u := by
    rw [← Multiset.toFinset_sum_count_eq, finsum_eq_sum_of_support_subset (s := Z.toFinset ∪ hfin.toFinset)]
    · push_cast
      refine le_trans (Finset.sum_le_sum hcount) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hnn u)
    · intro u hu
      simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inr hu
  have hR : ((Z.card : ℕ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hsum
  have hlM := Real.log_nonneg hM
  calc (Z.card : ℝ) ≤ _ := hR
    _ ≤ Real.log M / Real.log ((29 / 10 : ℝ) / (5 / 2)) := J
    _ = 1 / Real.log ((29 / 10 : ℝ) / (5 / 2)) * Real.log M := by ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)
end SB

section SC
/-!
Sub-reduction of the relative growth bound on discs of radius 3 about 2 + i t:
- H1: a uniform lower bound for L at the line Re s = 2 (from the Dirichlet series,
  the tail beyond n = 1 is at most zeta(2) - 1 < 1).
- H2: an absolute polynomial upper bound for |L(w)| on the disc of radius 3 about
  2 + i t (convexity bound via the functional equation and Phragmen-Lindelof).
The main proof divides the upper bound by the lower bound.
-/

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.C

open Real

-- Uniform lower bound for L on the line Re s = 2.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], ∀ χ : DirichletCharacter ℂ d, ∀ t : ℝ,
    c ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

-- Absolute polynomial growth of a real primitive L-function on the disc of radius 3.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ t : ℝ, ∀ w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 3,
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|t| + 2)) ^ 3

theorem main : H1 → H2 →
    OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.A.H2 := by
  rintro ⟨c, hc, hlow⟩ ⟨B, hB, hup⟩
  refine ⟨max 1 (B / c), le_max_left _ _, ?_⟩
  intro d _ hd χ hp hr t w hw
  have h1 := hup d hd χ hp hr t w hw
  have h2 := hlow d χ t
  have hX : 0 ≤ ((d : ℝ) * (|t| + 2)) ^ 3 := by positivity
  calc ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|t| + 2)) ^ 3 := h1
    _ = (B / c) * ((d : ℝ) * (|t| + 2)) ^ 3 * c := by field_simp
    _ ≤ max 1 (B / c) * ((d : ℝ) * (|t| + 2)) ^ 3 *
          ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      apply mul_le_mul _ h2 hc.le (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hX

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.C
end SC

section SD
namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.D

open Real

-- The tail of the zeta(2) series beyond n = 1.
lemma zeta_two_tail :
    ∑' n : ℕ, ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
  have hz := hasSum_zeta_two
  have h := hz.summable.tsum_eq_add_tsum_ite 1
  rw [hz.tsum_eq] at h
  norm_num at h ⊢
  linarith

-- Lower bound for the L-function on the line Re s = 2.
lemma lower (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = 2 := by simp [hs]
  have hre1 : 1 < s.re := by rw [hre]; norm_num
  have hS : Summable (LSeries.term (fun n : ℕ => χ n) s) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre1
  have hL : χ.LFunction s = ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s n := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre1]
    rfl
  have hsplit := hS.tsum_eq_add_tsum_ite 1
  have h1 : LSeries.term (fun n : ℕ => χ n) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp
  set R : ℂ := ∑' n : ℕ, ite (n = 1) 0 (LSeries.term (fun n : ℕ => χ n) s n) with hR
  have hpt : ∀ n : ℕ, ‖ite (n = 1) 0 (LSeries.term (fun n : ℕ => χ n) s n)‖ ≤
      ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn1 : n = 1
    · simp [hn1]
    · rw [if_neg hn1, if_neg hn1, LSeries.norm_term_eq, hre]
      by_cases hn0 : n = 0
      · simp [hn0]
      · rw [if_neg hn0]
        have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
          apply Real.rpow_pos_of_pos
          exact_mod_cast Nat.pos_of_ne_zero hn0
        have hc : ‖χ (n : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have heq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by
          exact_mod_cast Real.rpow_natCast (n : ℝ) 2
        rw [heq] at hpos ⊢
        exact div_le_div_of_nonneg_right hc hpos.le
  have hzs : Summable (fun n : ℕ => ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hasSum_zeta_two.summable
    · split_ifs <;> positivity
    · split_ifs
      · positivity
      · exact le_rfl
  have hns : Summable (fun n : ℕ => ‖ite (n = 1) 0 (LSeries.term (fun n : ℕ => χ n) s n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpt hzs
  have hRle : ‖R‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [hR, ← zeta_two_tail]
    exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hpt hzs)
  rw [hL, hsplit, h1]
  have htri : ‖(1 : ℂ)‖ - ‖R‖ ≤ ‖(1 : ℂ) + R‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-R)
    simpa [sub_neg_eq_add] using this
  rw [norm_one] at htri
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.D

theorem OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.solD : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.C.H1 := by
  refine ⟨2 - Real.pi ^ 2 / 6, ?_, ?_⟩
  · have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  · intro d _ χ t
    exact OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.D.lower d χ t
end SD

section SE
namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.E

open Complex Finset Filter
open scoped Topology

noncomputable def F (c : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ c
noncomputable def D1 (c : ℂ) (y : ℝ) : ℂ := F c y - F c (y + 1)
noncomputable def D2 (c : ℂ) (y : ℝ) : ℂ := D1 c y - D1 c (y + 1)
noncomputable def D3 (c : ℂ) (y : ℝ) : ℂ := D2 c y - D2 c (y + 1)

lemma hasDerivAt_F (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => F c x) (c * F (c - 1) y) y := by
  have h := (hasDerivAt_id (y : ℂ)).cpow_const (c := c) (ofReal_mem_slitPlane.2 hy)
  simpa [F] using h.comp_ofReal

lemma hasDerivAt_D1 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D1 c x) (c * D1 (c - 1) y) y := by
  have h1 := hasDerivAt_F c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_F c (by linarith : 0 < y + 1))
  have e1 : (fun x => D1 c x) = (fun x => F c x) - (fun x => F c (x + 1)) := by
    funext x; simp only [D1, Pi.sub_apply]
  rw [e1, show c * D1 (c - 1) y = c * F (c - 1) y - c * F (c - 1) (y + 1) by
    simp only [D1]; ring]
  exact h1.sub h2

lemma hasDerivAt_D2 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D2 c x) (c * D2 (c - 1) y) y := by
  have h1 := hasDerivAt_D1 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D1 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D2 c x) = (fun x => D1 c x) - (fun x => D1 c (x + 1)) := by
    funext x; simp only [D2, Pi.sub_apply]
  rw [e1, show c * D2 (c - 1) y = c * D1 (c - 1) y - c * D1 (c - 1) (y + 1) by
    simp only [D2]; ring]
  exact h1.sub h2

lemma step {g h : ℝ → ℂ} {k : ℂ} {M r : ℝ} (hM : 0 ≤ M) (hr : r ≤ 0)
    (hd : ∀ y, 0 < y → HasDerivAt g (k * h y) y)
    (hb : ∀ y, 0 < y → ‖h y‖ ≤ M * y ^ r) {y : ℝ} (hy : 0 < y) :
    ‖g y - g (y + 1)‖ ≤ ‖k‖ * M * y ^ r := by
  have hbd : ∀ z ∈ Set.Ico y (y + 1), ‖k * h z‖ ≤ ‖k‖ * M * y ^ r := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc ‖h z‖ ≤ M * z ^ r := hb z hz0
      _ ≤ M * y ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hz.1 hr) hM
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := y) (b := y + 1)
    (f' := fun z => k * h z)
    (fun z hz => (hd z (lt_of_lt_of_le hy hz.1)).hasDerivWithinAt) hbd (y + 1)
    ⟨by linarith, le_rfl⟩
  have e : y + 1 - y = 1 := by ring
  rw [e, mul_one, norm_sub_rev] at key
  exact key

lemma norm_F (c : ℂ) {y : ℝ} (hy : 0 < y) : ‖F c y‖ = y ^ c.re := by
  simp only [F]; rw [norm_cpow_eq_rpow_re_of_pos hy]

lemma D3_bound (c : ℂ) (hc : c.re - 3 ≤ 0) {y : ℝ} (hy : 0 < y) :
    ‖D3 c y‖ ≤ ‖c‖ * (‖c - 1‖ * (‖c - 2‖ * 1)) * y ^ (c.re - 3) := by
  have b1 : ∀ y : ℝ, 0 < y → ‖D1 (c - 2) y‖ ≤ ‖c - 2‖ * 1 * y ^ (c.re - 3) := by
    intro y hy
    refine step (g := fun x => F (c - 2) x) (h := fun x => F (c - 3) x) (k := c - 2)
      zero_le_one hc ?_ ?_ hy
    · intro z hz
      have h := hasDerivAt_F (c - 2) hz
      rwa [show c - 2 - 1 = c - 3 by ring] at h
    · intro z hz
      rw [norm_F _ hz, one_mul]
      apply le_of_eq; congr 1
  have b2 : ∀ y : ℝ, 0 < y → ‖D2 (c - 1) y‖ ≤ ‖c - 1‖ * (‖c - 2‖ * 1) * y ^ (c.re - 3) := by
    intro y hy
    refine step (g := fun x => D1 (c - 1) x) (h := fun x => D1 (c - 2) x) (k := c - 1)
      (by positivity) hc ?_ b1 hy
    intro z hz
    have h := hasDerivAt_D1 (c - 1) hz
    rwa [show c - 1 - 1 = c - 2 by ring] at h
  exact step (g := fun x => D2 c x) (h := fun x => D2 (c - 1) x) (k := c)
      (by positivity) hc (fun z hz => hasDerivAt_D2 c hz) b2 hy

noncomputable def K0 (s : ℂ) (n : ℕ) : ℂ := F (-s) ((n : ℝ) + 1)
def Δ (K : ℕ → ℂ) (n : ℕ) : ℂ := K n - K (n + 1)

lemma K3_eq (s : ℂ) (n : ℕ) : Δ (Δ (Δ (K0 s))) n = D3 (-s) ((n : ℝ) + 1) := by
  simp only [Δ, K0, D3, D2, D1]; push_cast; ring_nf

lemma norm_K0 (s : ℂ) (n : ℕ) : ‖K0 s n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  rw [K0, norm_F _ (by positivity)]; simp

lemma sumK0 {s : ℂ} (hs : 1 < s.re) : Summable (fun n => ‖K0 s n‖) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)) ^ (-s.re)) := Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun n => ?_)
  rw [norm_K0]; push_cast; ring_nf

lemma sumΔ {K : ℕ → ℂ} (h : Summable fun n => ‖K n‖) : Summable fun n => ‖Δ K n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _)
    (h.add ((summable_nat_add_iff 1).mpr h))

lemma sumMul {B K : ℕ → ℂ} {M : ℝ} (hB : ∀ n, ‖B n‖ ≤ M) (h : Summable fun n => ‖K n‖) :
    Summable fun n => B n * K n :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
    (h.mul_left M))

def psum (b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), b i

lemma abel (b K : ℕ → ℂ) {M : ℝ} (hB : ∀ n, ‖psum b n‖ ≤ M) (hK : Summable fun n => ‖K n‖) :
    ∑' n, b n * K n = ∑' n, psum b n * Δ K n := by
  have hK1 : Summable fun n => ‖K (n + 1)‖ := (summable_nat_add_iff 1).mpr hK
  have hBK : Summable fun n => psum b n * K n := sumMul hB hK
  have hBK' : Summable fun n => psum b n * K (n + 1) := sumMul hB hK1
  let C : ℕ → ℂ := fun n => (∑ i ∈ range n, b i) * K n
  have hC : Summable C := (summable_nat_add_iff 1).mp hBK'
  have e1 : ∀ n, b n * K n = psum b n * K n - C n := by
    intro n; simp only [psum, C, Finset.sum_range_succ]; ring
  calc ∑' n, b n * K n = ∑' n, (psum b n * K n - C n) := tsum_congr e1
    _ = ∑' n, psum b n * K n - ∑' n, C n := hBK.tsum_sub hC
    _ = ∑' n, psum b n * K n - ∑' n, psum b n * K (n + 1) := by
        rw [hC.tsum_eq_zero_add]; simp [C, psum]
    _ = ∑' n, psum b n * Δ K n := by
        rw [← hBK.tsum_sub hBK']; congr 1; ext n; simp only [Δ]; ring

lemma telescope {K : ℕ → ℂ} (hK : Summable fun n => ‖K n‖) : ∑' n, Δ K n = K 0 := by
  have h0 : Summable K := hK.of_norm
  have h1 : Summable fun n => K (n + 1) := (summable_nat_add_iff 1).mpr h0
  simp only [Δ]; rw [h0.tsum_sub h1, h0.tsum_eq_zero_add]; ring

section Periodic
variable {q : ℕ}

lemma window {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (m : ℕ) :
    ∑ i ∈ range q, b (m + i) = ∑ i ∈ range q, b i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => b (m + i)) q
    have h2 := Finset.sum_range_succ' (fun i => b (m + i)) q
    rw [hper m] at h1
    simp only [add_zero] at h2
    have e : ∑ i ∈ range q, b (m + 1 + i) = ∑ i ∈ range q, b (m + (i + 1)) := by
      apply sum_congr rfl; intro i _; congr 1; omega
    rw [e]
    exact (add_right_cancel (h1.symm.trans h2)).symm

lemma per_mul {f : ℕ → ℂ} (hf : ∀ n, f (n + q) = f n) (r k : ℕ) : f (r + q * k) = f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, hf, ih]

lemma psum_per {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (hsum : ∑ i ∈ range q, b i = 0)
    (n : ℕ) : psum b (n + q) = psum b n := by
  simp only [psum]
  rw [show n + q + 1 = (n + 1) + q by ring, Finset.sum_range_add, window hper, hsum, add_zero]

lemma psum_bound (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) (n : ℕ) :
    ‖psum b n‖ ≤ q * M := by
  have e : psum b n = psum b (n % q) := by
    conv_lhs => rw [← Nat.mod_add_div n q]
    exact per_mul (psum_per hper hsum) _ _
  rw [e]
  have hr : n % q + 1 ≤ q := Nat.mod_lt n hq
  calc ‖psum b (n % q)‖ ≤ ∑ i ∈ range (n % q + 1), ‖b i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n % q + 1), M := sum_le_sum fun i _ => hb i
    _ = ((n % q + 1 : ℕ) : ℝ) * M := by simp
    _ ≤ q * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hM

noncomputable def mean (q : ℕ) (A : ℕ → ℂ) : ℂ := (∑ i ∈ range q, A i) / q

lemma mean_bound (hq : 0 < q) {A : ℕ → ℂ} {M : ℝ} (hA : ∀ n, ‖A n‖ ≤ M) : ‖mean q A‖ ≤ M := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ hq']
  calc ‖∑ i ∈ range q, A i‖ ≤ ∑ i ∈ range q, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range q, M := sum_le_sum fun i _ => hA i
    _ = M * q := by simp [mul_comm]

noncomputable def ctr (q : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ := psum b n - mean q (psum b)

lemma ctr_props (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) :
    (∀ n, ctr q b (n + q) = ctr q b n) ∧ (∑ i ∈ range q, ctr q b i = 0) ∧
      (∀ n, ‖ctr q b n‖ ≤ 2 * (q * M)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨fun n => by simp only [ctr]; rw [psum_per hper hsum], ?_, fun n => ?_⟩
  · simp only [ctr, mean]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  · have h1 := psum_bound hq hM hper hsum hb n
    have h2 := mean_bound hq (psum_bound hq hM hper hsum hb)
    calc ‖ctr q b n‖ ≤ ‖psum b n‖ + ‖mean q (psum b)‖ := norm_sub_le _ _
      _ ≤ 2 * (q * M) := by linarith

end Periodic


lemma K3_le (z : ℂ) (n : ℕ) {R e : ℝ} (hR : ‖z‖ ≤ R) (he : -z.re - 3 ≤ e) (hz : -3 ≤ z.re) :
    ‖Δ (Δ (Δ (K0 z))) n‖ ≤ R * ((R + 1) * ((R + 2) * 1)) * ((n : ℝ) + 1) ^ e := by
  rw [K3_eq]
  refine (D3_bound (-z) (by simp; linarith) (by positivity)).trans ?_
  have n1 : ‖-z‖ ≤ R := by rw [norm_neg]; exact hR
  have n2 : ‖-z - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp; linarith)
  have n3 : ‖-z - 2‖ ≤ R + 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have hy : 1 ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hp : ((n : ℝ) + 1) ^ ((-z).re - 3) ≤ ((n : ℝ) + 1) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hy (by simp; linarith)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  apply mul_le_mul _ hp (by positivity) (by positivity)
  exact mul_le_mul n1 (mul_le_mul n2 (mul_le_mul_of_nonneg_right n3 zero_le_one)
    (by positivity) (by linarith)) (by positivity) hR0

lemma dK0 (n : ℕ) : Differentiable ℂ (fun s => K0 s n) := by
  have hne : ((((n : ℝ) + 1 : ℝ)) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  show Differentiable ℂ (fun s : ℂ => ((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s))
  exact Differentiable.const_cpow differentiable_neg (Or.inl hne)

lemma dΔ (K : ℂ → ℕ → ℂ) (h : ∀ n, Differentiable ℂ (fun s => K s n)) (n : ℕ) :
    Differentiable ℂ (fun s => Δ (K s) n) := (h n).sub (h (n + 1))

lemma char_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ∑ k ∈ range d, χ (k : ZMod d) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ k : ZMod d, χ k := by
      let e : Fin d ≃ ZMod d := Equiv.ofBijective (fun i ↦ (i.val : ZMod d)) ⟨
        fun i j hij ↦ Fin.ext (by
          simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
            using congrArg ZMod.val hij),
        fun k ↦ ⟨⟨k.val, k.val_lt⟩, ZMod.natCast_zmod_val k⟩⟩
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = 0 := χ.sum_eq_zero_of_ne_one hχ

lemma ne_one_of_prim {d : ℕ} [NeZero d] (hd : 2 < d) (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  have h := DirichletCharacter.conductor_one (R := ℂ) (n := d)
  unfold DirichletCharacter.IsPrimitive at hp
  omega

lemma main_bound : ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ t : ℝ, ∀ w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 3,
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|t| + 2)) ^ 3 := by
  have hZs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    refine h.congr (fun n => ?_); push_cast; ring_nf
  set Z : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  refine ⟨7 + 256 * Z, by positivity, ?_⟩
  intro d _ hd χ hχ t w hw
  have hdpos : 0 < d := by omega
  have hu1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set u : ℝ := (d : ℝ) with hu
  -- the coefficient sequences
  let b1 : ℕ → ℂ := fun n => χ ((n + 1 : ℕ) : ZMod d)
  have hb1per : ∀ n, b1 (n + d) = b1 n := by
    intro n; simp only [b1]; congr 1; push_cast; simp
  have hb1sum : ∑ i ∈ range d, b1 i = 0 := by
    have hf : ∀ n, (fun i : ℕ => χ (i : ZMod d)) (n + d) = (fun i : ℕ => χ (i : ZMod d)) n := by
      intro n; simp
    have hw1 := window (b := fun i : ℕ => χ (i : ZMod d)) hf 1
    calc ∑ i ∈ range d, b1 i = ∑ i ∈ range d, (fun i : ℕ => χ (i : ZMod d)) (1 + i) :=
          sum_congr rfl (fun i _ => by simp only [b1]; rw [add_comm])
      _ = 0 := by rw [hw1]; exact char_sum χ hχ
  have hb1 : ∀ n, ‖b1 n‖ ≤ 1 := fun n => χ.norm_le_one _
  obtain ⟨hb2per, hb2sum, hb2⟩ := ctr_props hdpos zero_le_one hb1per hb1sum hb1
  set b2 := ctr d b1 with hb2def
  obtain ⟨hb3per, hb3sum, hb3⟩ := ctr_props hdpos (by positivity) hb2per hb2sum hb2
  set b3 := ctr d b2 with hb3def
  have hA1 := psum_bound hdpos zero_le_one hb1per hb1sum hb1
  have hA2 := psum_bound hdpos (by positivity) hb2per hb2sum hb2
  have hA3 := psum_bound hdpos (by positivity) hb3per hb3sum hb3
  set c1 := mean d (psum b1) with hc1
  set c2 := mean d (psum b2) with hc2
  have hc1b : ‖c1‖ ≤ d * 1 := mean_bound hdpos hA1
  have hc2b : ‖c2‖ ≤ d * (2 * (d * 1)) := mean_bound hdpos hA2
  set M3 : ℝ := (d : ℝ) * (2 * ((d : ℝ) * (2 * ((d : ℝ) * 1)))) with hM3
  have hM30 : 0 ≤ M3 := by positivity
  let E : ℂ → ℂ := fun s => c1 * K0 s 0 + c2 * Δ (K0 s) 0 + ∑' n, psum b3 n * Δ (Δ (Δ (K0 s))) n
  -- representation for re s > 1
  have hrep : ∀ s : ℂ, 1 < s.re → χ.LFunction s = E s := by
    intro s hs
    have hK0 := sumK0 hs
    have hK1 := sumΔ hK0
    have hK2 := sumΔ hK1
    have e1 : χ.LFunction s = ∑' n, b1 n * K0 s n := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries,
        (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).tsum_eq_zero_add,
        LSeries.term_zero, zero_add]
      congr 1; ext n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      simp only [b1, K0, F, div_eq_mul_inv, ← Complex.cpow_neg]
      push_cast; ring_nf
    have e2 : ∀ n, psum b1 n = b2 n + c1 := by intro n; simp only [hb2def, ctr]; ring
    have e3 : ∀ n, psum b2 n = b3 n + c2 := by intro n; simp only [hb3def, ctr]; ring
    rw [e1, abel b1 (K0 s) hA1 hK0]
    simp only [e2, add_mul]
    rw [(sumMul hb2 hK1).tsum_add (hK1.of_norm.mul_left c1), tsum_mul_left, telescope hK0,
      abel b2 (Δ (K0 s)) hA2 hK1]
    simp only [e3, add_mul]
    rw [(sumMul hb3 hK2).tsum_add (hK2.of_norm.mul_left c2), tsum_mul_left, telescope hK1,
      abel b3 (Δ (Δ (K0 s))) hA3 hK2]
    simp only [E]; ring
  -- analyticity of E on re > -2
  have d3 := dΔ _ (dΔ _ (dΔ _ dK0))
  have hE : DifferentiableOn ℂ E {z : ℂ | -2 < z.re} := by
    intro s hs
    have hs' : -2 < s.re := hs
    set δ : ℝ := (s.re + 2) / 2 with hδ
    set R : ℝ := ‖s‖ + 1 with hR
    let U : Set ℂ := {z : ℂ | -2 + δ < z.re} ∩ {z : ℂ | ‖z‖ < R}
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
    have hsU : s ∈ U := ⟨show -2 + δ < s.re by rw [hδ]; linarith, show ‖s‖ < R by rw [hR]; linarith⟩
    have hu : Summable (fun n : ℕ => M3 * (R * ((R + 1) * ((R + 2) * 1))) * ((n : ℝ) + 1) ^ (-(1 + δ))) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(1 + δ) < -1))
      refine (h.mul_left (M3 * (R * ((R + 1) * ((R + 2) * 1))))).congr (fun n => ?_)
      push_cast; ring_nf
    have hT : DifferentiableOn ℂ (fun z => ∑' n, psum b3 n * Δ (Δ (Δ (K0 z))) n) U := by
      refine differentiableOn_tsum_of_summable_norm hu
        (fun n => ((differentiable_const _).mul (d3 n)).differentiableOn) hUo ?_
      intro n z hz
      obtain ⟨hz1, hz2⟩ := hz
      have hz1' : -2 + δ < z.re := hz1
      have hz2' : ‖z‖ < R := hz2
      rw [norm_mul]
      refine (mul_le_mul (hA3 n) (K3_le z n (e := -(1 + δ)) hz2'.le (by linarith) (by linarith))
        (norm_nonneg _) hM30).trans (le_of_eq (by ring))
    have h1 : DifferentiableAt ℂ (fun z => c1 * K0 z 0 + c2 * Δ (K0 z) 0) s :=
      (((dK0 0).const_mul c1).add ((dΔ _ dK0 0).const_mul c2)) s
    exact (h1.add (hT.differentiableAt (hUo.mem_nhds hsU))).differentiableWithinAt
  have ho : IsOpen {z : ℂ | -2 < z.re} := isOpen_lt continuous_const continuous_re
  have hcv : Convex ℝ {z : ℂ | -2 < z.re} :=
    (convex_Ioi (-2 : ℝ)).linear_preimage reCLM.toLinearMap
  have hEq : Set.EqOn χ.LFunction E {z : ℂ | -2 < z.re} := by
    refine (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
      |>.eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd ho) hcv.isPreconnected
        (z₀ := 2) (by norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact hrep z hz
  -- the final estimate
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  set s0 : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs0
  have hre : -1 ≤ w.re := by
    have h := Complex.abs_re_le_norm (w - s0)
    have e : (w - s0).re = w.re - 2 := by simp [hs0]
    rw [e] at h
    have := (abs_le.mp (h.trans hw)).1
    linarith
  have hs0n : ‖s0‖ ≤ 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real]
  have hwn : ‖w‖ ≤ |t| + 5 := by
    have := norm_le_norm_add_norm_sub' w s0
    have h2 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      calc ‖w‖ = ‖s0 + (w - s0)‖ := by ring_nf
        _ ≤ ‖s0‖ + ‖w - s0‖ := norm_add_le _ _
    linarith
  rw [hEq (show -2 < w.re by linarith)]
  simp only [E]
  set R : ℝ := |t| + 5 with hR
  have hR0 : 0 ≤ R := by positivity
  have hK00 : ‖K0 w 0‖ = 1 := by rw [norm_K0]; simp
  have hK10 : ‖Δ (K0 w) 0‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hK00, norm_K0]
    have : ((((0 + 1 : ℕ)) : ℝ) + 1) ^ (-w.re) ≤ ((((0 + 1 : ℕ)) : ℝ) + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hT : ‖∑' n, psum b3 n * Δ (Δ (Δ (K0 w))) n‖ ≤
      M3 * (R * ((R + 1) * ((R + 2) * 1))) * Z := by
    refine tsum_of_norm_bounded (hZs.hasSum.mul_left (M3 * (R * ((R + 1) * ((R + 2) * 1))))) ?_
    intro n
    rw [norm_mul]
    exact (mul_le_mul (hA3 n) (K3_le w n (e := -2) hwn (by linarith) (by linarith))
      (norm_nonneg _) hM30).trans (le_of_eq (by ring))
  set X : ℝ := |t| + 2 with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg t; linarith
  have hP : R * ((R + 1) * ((R + 2) * 1)) ≤ 64 * X ^ 3 := by
    calc R * ((R + 1) * ((R + 2) * 1)) ≤ (4 * X) * ((4 * X) * ((4 * X) * 1)) := by
          gcongr <;> linarith
      _ = 64 * X ^ 3 := by ring
  have hmain : ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + ∑' n, psum b3 n * Δ (Δ (Δ (K0 w))) n‖ ≤
      u * 1 * 1 + u * (2 * (u * 1)) * 3 + M3 * (64 * X ^ 3) * Z := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, hK00]; exact mul_le_mul_of_nonneg_right hc1b zero_le_one
    · rw [norm_mul]; exact mul_le_mul hc2b hK10 (norm_nonneg _) (by positivity)
    · refine hT.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hM30) hZ0
  refine hmain.trans ?_
  have hX1 : 1 ≤ X := by linarith
  have hv1 : u ≤ u ^ 3 * X ^ 3 :=
    (le_self_pow₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
  have hv2 : u ^ 2 ≤ u ^ 3 * X ^ 3 :=
    (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
  rw [hM3, mul_pow]
  nlinarith [mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ u ^ 3 * X ^ 3)]

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.E

theorem OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.solE : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.C.H2 := by
  obtain ⟨B, hB, h⟩ := OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.E.main_bound
  refine ⟨B, hB, ?_⟩
  intro d _ hd χ hp _ t w hw
  exact h d hd χ (OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.E.ne_one_of_prim hd χ hp) t w hw
end SE

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.A.main OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.solB (OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.C.main OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.solD OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3.solE)
