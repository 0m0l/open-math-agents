import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1
import Mathlib

/-!
# A height series for the upper rank bound

Sample the continuation at distance t = 1 / √(1 + |h(P)|) to the right of
the centre, once per rational point. A zero of order j gives each sample
weight comparable to t^(j+2) after multiplication by t². In j+2 independent
directions, boxes of side N have N^(j+2) points of height O(N²). Even after
deleting an arbitrary finite set their total weight stays bounded away
from zero. This handles the borderline exponent without a lattice
asymptotic or a finite generation assumption.

The two geometric inputs concern only the naive logarithmic height. The
remaining arithmetic input is convergence of a single nonnegative series
for curves with a double or higher central zero.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1_H2_R1

open Finset

/-- An upper parallelogram estimate with bounded error. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let h := fun P : E.Point => |P.naiveHeight|
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : E.Point,
      h (P + Q) + h (P - Q) ≤ 2 * h P + 2 * h Q + C

/-- Finiteness of the bounded height sets. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (B : ℝ),
    {P : E.Point | |P.naiveHeight| ≤ B}.Finite

/-- Absolute convergence along the height samples, with fixed quadratic weight. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 = 0 →
      Summable fun P : E.Point =>
        let t := (Real.sqrt (1 + |P.naiveHeight|))⁻¹
        ‖L (1 + (t : ℂ))‖ * t ^ 2

section Boxes

variable {A : Type} [AddCommGroup A] (h : A → ℝ) (hn : ∀ P, 0 ≤ h P)
  {C : ℝ} (hc : 0 ≤ C)
  (par : ∀ P Q, h (P + Q) + h (P - Q) ≤ 2 * h P + 2 * h Q + C)

include hn hc par in
private lemma multiple (P : A) (n : ℕ) :
    h (n • P) ≤ h 0 + (n : ℝ)^2 * (2 * h P + C) := by
  have step (k : ℕ) :
      h ((k + 1) • P) ≤ h (k • P) + (2 * (k : ℝ) + 1) * (2 * h P + C) := by
    induction k with
    | zero =>
      simp only [zero_add, one_smul, zero_smul, Nat.cast_zero, mul_zero, one_mul]
      linarith [hn 0, hn P]
    | succ k ih =>
      have hp := par ((k + 1) • P) P
      rw [← succ_nsmul, show (k + 1) • P - P = k • P by
        rw [succ_nsmul, add_sub_cancel_right]] at hp
      rw [Nat.cast_succ]
      linarith [hn P]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [step n]

include hn hc par in
private lemma box_bound {d : ℕ} (v : Fin d → A) (s : Finset (Fin d)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ), 1 ≤ N → ∀ a : Fin d → Fin N,
      h (∑ i ∈ s, (a i).val • v i) ≤ B * (N : ℝ)^2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨h 0, hn _, fun N hN a => ?_⟩
    rw [sum_empty]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact le_mul_of_one_le_right (hn _) (one_le_pow₀ h1)
  | @insert i s hi ih =>
    obtain ⟨B, hB, hb⟩ := ih
    refine ⟨2 * (h 0 + 2 * h (v i) + C) + 2 * B + C, by linarith [hn 0, hn (v i)], ?_⟩
    intro N hN a
    rw [sum_insert hi]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (1 : ℝ) ≤ (N : ℝ)^2 := one_le_pow₀ h1
    have hiN : ((a i).val : ℝ) ≤ N := by exact_mod_cast (a i).isLt.le
    have hm := multiple h hn hc par (v i) (a i).val
    have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hiN 2)
      (show 0 ≤ 2 * h (v i) + C by linarith [hn (v i)])
    have hp := par ((a i).val • v i) (∑ k ∈ s, (a k).val • v k)
    linarith [hn ((a i).val • v i - ∑ k ∈ s, (a k).val • v k), hb N hN a,
      le_mul_of_one_le_right (hn 0) h2, le_mul_of_one_le_right hc h2]

include hn hc par in
private lemma many_points {d : ℕ} (hd : d ≤ Module.finrank ℤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N → ∃ S : Finset A,
      S.card = N ^ d ∧ ∀ P ∈ S, Real.sqrt (1 + h P) ≤ B * N := by
  classical
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hd
  obtain ⟨B, hB, hb⟩ := box_bound h hn hc par v univ
  refine ⟨Real.sqrt (1 + B), by positivity, ?_⟩
  intro N hN
  let f := fun a : Fin d → Fin N => ∑ i, (a i).val • v i
  have inj : Function.Injective f := by
    intro a b he
    have eq : (fun i => ((a i).val : ℤ)) = (fun i => ((b i).val : ℤ)) := by
      apply linearIndependent_iff_injective_fintypeLinearCombination.mp hv
      simpa only [Fintype.linearCombination_apply, natCast_zsmul] using he
    exact funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun eq i))
  refine ⟨univ.image f, by rw [card_image_of_injective _ inj]; simp, ?_⟩
  intro P hP
  obtain ⟨a, _, rfl⟩ := mem_image.mp hP
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  unfold f
  linarith [hb N hN a, one_le_pow₀ h1 (n := 2)]

end Boxes

private lemma sample_lower {L : ℂ → ℂ} {j : ℕ} (ha : AnalyticAt ℂ L 1)
    (hj : analyticOrderAt L 1 = j) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      c * t ^ (j + 2) ≤ ‖L (1 + (t : ℂ))‖ * t ^ 2 := by
  obtain ⟨g, hg, hg1, he⟩ := ha.analyticOrderAt_eq_natCast.mp hj
  have hp : 0 < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hnear := hg.continuousAt.norm.eventually
    (lt_mem_nhds (show ‖g 1‖ / 2 < ‖g 1‖ by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (he.and hnear)
  refine ⟨‖g 1‖ / 2, δ, by positivity, hδ, ?_⟩
  intro t ht hlt
  obtain ⟨eq, lo⟩ := hball (show 1 + (t : ℂ) ∈ Metric.ball (1 : ℂ) δ by
    simpa [Metric.mem_ball, Complex.dist_eq, abs_of_pos ht] using hlt)
  change ‖g 1‖ / 2 < ‖g (1 + (t : ℂ))‖ at lo
  rw [eq, add_sub_cancel_left, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, pow_add, ← mul_assoc, mul_comm (‖g 1‖ / 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo.le (by positivity))
    (sq_nonneg _)

/-- A large box still has at least half its points outside any fixed finite set. -/
private lemma tail_mass {A : Type} [DecidableEq A] (w : A → ℝ) {d N : ℕ}
    {c B : ℝ} (hc : 0 < c) (hb : 0 < B) (hn : 1 ≤ N)
    (S F : Finset A) (hs : S.card = N ^ d) (hf : 2 * F.card ≤ N ^ d)
    (hw : ∀ P ∈ S \ F, c * ((B * N)⁻¹) ^ d ≤ w P) :
    c / (2 * B ^ d) ≤ ∑ P ∈ S \ F, w P := by
  have hn0 : 0 < N := hn
  have hd : N ^ d ≤ 2 * (S \ F).card := by
    have hi : (S ∩ F).card ≤ F.card := card_le_card inter_subset_right
    have := card_sdiff_add_card_inter S F
    omega
  have hreal : (N : ℝ)^d / 2 ≤ ((S \ F).card : ℝ) := by
    have he : (N : ℝ)^d ≤ 2 * ((S \ F).card : ℝ) := by exact_mod_cast hd
    linarith
  calc
    _ = (N : ℝ)^d / 2 * (c * ((B * N)⁻¹) ^ d) := by
      rw [inv_pow, mul_pow]
      field_simp
    _ ≤ ((S \ F).card : ℝ) * (c * ((B * N)⁻¹) ^ d) :=
      mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = ∑ _P ∈ S \ F, c * ((B * N)⁻¹) ^ d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hw

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1.H2 := by
  intro geom finite conv E hE L hL j hj ho
  classical
  let h := fun P : E.Point => |P.naiveHeight|
  let t := fun P : E.Point => (Real.sqrt (1 + h P))⁻¹
  let w := fun P : E.Point => ‖L (1 + (t P : ℂ))‖ * t P ^ 2
  have ha := hL.1 1
  have hz := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp ho).1
  have hw : Summable w := conv E L hL (by simpa using hz 0 (by omega))
    (by simpa using hz 1 (by omega))
  by_contra! hr
  obtain ⟨C, hc, par⟩ := geom E
  obtain ⟨B, hb, boxes⟩ := many_points h (fun _ => abs_nonneg _) hc par
    (show j + 2 ≤ Module.finrank ℤ E.Point by omega)
  obtain ⟨c, δ, hcp, hδ, lower⟩ := sample_lower ha ho
  obtain ⟨U, hu⟩ := summable_iff_vanishing_norm.mp hw (c / (2 * B ^ (j + 2))) (by positivity)
  let F := U ∪ (finite E (δ⁻¹ ^ 2)).toFinset
  let N := 2 * F.card + 1
  have hn : 1 ≤ N := by unfold N; omega
  obtain ⟨S, hs, bound⟩ := boxes N hn
  have hsize : 2 * F.card ≤ N ^ (j + 2) :=
    le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) N)
  have htail := hu (S \ F) (Disjoint.mono_right (show U ⊆ F from subset_union_left)
    sdiff_disjoint)
  apply (not_le_of_gt htail)
  refine le_trans (tail_mass w hcp hb hn S F hs hsize ?_) (Real.le_norm_self _)
  intro P hp
  obtain ⟨hS, hF⟩ := mem_sdiff.mp hp
  have hbig : δ⁻¹ ^ 2 < h P := by
    by_contra! hsmall
    exact hF (mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hsmall))
  have hpos : 0 < 1 + h P := by linarith [sq_nonneg δ⁻¹]
  have ht : t P < δ := by
    apply (inv_lt_comm₀ (Real.sqrt_pos.mpr hpos) hδ).mpr
    exact (Real.lt_sqrt (by positivity)).mpr (by linarith)
  apply le_trans _ (lower (t P) (inv_pos.mpr (Real.sqrt_pos.mpr hpos)) ht)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (Real.sqrt_pos.mpr hpos) (bound P hS)) _) hcp.le

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1_H2_R1
