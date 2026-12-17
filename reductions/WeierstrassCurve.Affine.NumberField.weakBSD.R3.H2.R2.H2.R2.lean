import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2
import Mathlib

/-! Binary descent with a choice of sign at each most significant digit.
An upper parallelogram inequality suffices for quadratic height control.
A continuous local theta moment then bounds even dyadic samples with
exponential slack. The mixed analytic estimate is conjectural. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R2

open Filter MeasureTheory
open scoped Topology

private theorem signed_reps {G : Type} [AddCommGroup G] (h : G → ℝ)
    (h0 : h 0 = 0) (T : Finset G)
    (ht : ∀ x : G, ∃ t ∈ T, ∃ q : G, x = t + (2 : ℕ) • q)
    (C : ℝ) (hc : ∀ p q, h (p+q) + h (p-q) ≤ 2 * (h p + h q) + C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∃ S : Finset G,
      (∀ x : G, ∃ y ∈ S, ∃ z : G, x = y + (2^n : ℕ) • z) ∧
      ∀ y ∈ S, h y ≤ M * 4^n := by
  classical
  let M := (∑ t ∈ T, |h t|) + |C|
  have hm : 0 ≤ M := by unfold M; positivity
  have hd (t : G) (ht' : t ∈ T) (n : ℕ) : h ((2^n : ℕ) • t) + |C| ≤ M * 4^n := by
    induction n with
    | zero =>
      simp only [pow_zero, one_smul, mul_one]
      exact add_le_add_left (le_trans (le_abs_self _) (Finset.single_le_sum
        (f := fun z ↦ |h z|) (fun z _ ↦ abs_nonneg _) ht')) _
    | succ n ih =>
      have aux := hc ((2^n : ℕ) • t) ((2^n : ℕ) • t)
      rw [sub_self, h0] at aux
      rw [pow_succ', mul_smul, two_smul, pow_succ]
      linarith [le_abs_self C, abs_nonneg C]
  refine ⟨M, hm, ?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨{0}, fun x ↦ ⟨0, by simp, x, by simp⟩, ?_⟩
    simpa [h0] using hm
  | succ n ih =>
    obtain ⟨S, hs, hb⟩ := ih
    let d (t : G) := (2^n : ℕ) • t
    let pick (y t : G) := if h (y + d t) ≤ h (y - d t) then y + d t else y - d t
    refine ⟨S.biUnion fun y ↦ T.image (pick y), ?_, ?_⟩
    · intro x
      obtain ⟨y, hy, z, rfl⟩ := hs x
      obtain ⟨t, ht', q, rfl⟩ := ht z
      refine ⟨pick y t, Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem _ ht'⟩, ?_⟩
      unfold pick d
      split
      · exact ⟨q, by rw [pow_succ, mul_smul, smul_add, add_assoc]⟩
      · refine ⟨t+q, ?_⟩
        rw [pow_succ, mul_smul, smul_add]
        simp only [smul_add, two_smul ℕ]
        abel
    · intro w hw
      obtain ⟨y, hy, hyt⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hyt
      have hd' : h (d t) + |C| ≤ M * 4^n := hd t ht' n
      have hpos : 0 ≤ M * 4^n := by positivity
      rw [pow_succ]
      unfold pick
      split <;> linarith [hb y hy, hc y (d t), le_abs_self C, abs_nonneg C]

private theorem count_reps {G : Type} [AddCommGroup G] (n : ℕ) (S : Finset G)
    (hs : ∀ x : G, ∃ y ∈ S, ∃ z : G, x = y + (2^n : ℕ) • z) :
    Nat.card (G ⧸ (nsmulAddMonoidHom (2^n) : G →+ G).range) ≤ S.card := by
  let H := (nsmulAddMonoidHom (2^n) : G →+ G).range
  let q : S → G ⧸ H := fun y ↦ QuotientAddGroup.mk y.val
  have hq : Function.Surjective q := by
    intro u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨y, hy, z, rfl⟩ := hs x
    have hz : ((2^n : ℕ) • z) ∈ H := ⟨z, rfl⟩
    change ∃ a : S, q a = QuotientAddGroup.mk' H (y + (2^n : ℕ) • z)
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [map_add, show QuotientAddGroup.mk' H ((2^n : ℕ) • z) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr hz, add_zero]
    rfl
  simpa using Nat.card_le_card_of_surjective q hq

private theorem pow_window (m : ℤ) :
    ∃ k : ℝ, 0 < k ∧ ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 4*a → k * a^m ≤ b^m := by
  cases m with
  | ofNat n =>
    refine ⟨1, one_pos, fun a b ha hab _ ↦ ?_⟩
    simpa using pow_le_pow_left₀ ha.le hab n
  | negSucc n =>
    refine ⟨((4 : ℝ)^(n+1))⁻¹, by positivity, fun a b ha hab hb ↦ ?_⟩
    have ht := (inv_le_inv₀ (by positivity : 0 < (4*a)^(n+1))
      (pow_pos (ha.trans_le hab) (n+1))).mpr (pow_le_pow_left₀ (ha.le.trans hab) hb (n+1))
    simpa [zpow_negSucc, mul_pow, mul_comm] using ht

private theorem small_ray {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] (1 : ℂ), P z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x ≤ δ → P (1 + (x : ℂ)^2) := by
  have ht : Tendsto (fun x : ℝ ↦ 1 + (x : ℂ)^2) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hh : Continuous (fun x : ℝ ↦ 1 + (x : ℂ)^2) := by fun_prop
      simpa using (hh.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      simp [hx'.ne']
  obtain ⟨δ, hd, hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually hp)
  exact ⟨δ, hd, fun x hx hx' ↦ hh ⟨hx, hx'⟩⟩

private theorem ray_comparison (L : ℂ → ℂ) (hL : MeromorphicAt L 1) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x u : ℝ, 0 < x → x ≤ u → u ≤ 2*x → u ≤ δ →
      c * ‖L (1 + (x : ℂ)^2)‖ ≤ ‖L (1 + (u : ℂ)^2)‖ := by
  by_cases ht : meromorphicOrderAt L 1 = ⊤
  · obtain ⟨δ, hd, hz⟩ := small_ray (meromorphicOrderAt_eq_top_iff.mp ht)
    refine ⟨1, δ, one_pos, hd, fun x u hx hxu _ hu ↦ ?_⟩
    simp [hz x hx (hxu.trans hu)]
  let m := (meromorphicOrderAt L 1).untop₀
  have hm : meromorphicOrderAt L 1 = (m : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top ht).symm
  obtain ⟨g,hg,hne,he⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  have hpos := norm_pos_iff.mpr hne
  have ht' : Tendsto (fun z ↦ ‖g z‖) (𝓝[≠] 1) (𝓝 ‖g 1‖) :=
    hg.continuousAt.tendsto.norm.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hd, hh⟩ := small_ray (he.and
    (ht'.eventually (Ioo_mem_nhds (show ‖g 1‖/2 < ‖g 1‖ by linarith)
      (show ‖g 1‖ < 2*‖g 1‖ by linarith))))
  obtain ⟨k,hk,hpow⟩ := pow_window m
  refine ⟨k/4, δ, by positivity, hd, fun x u hx hxu hu hδ ↦ ?_⟩
  obtain ⟨ex, _, ex'⟩ := hh x hx (hxu.trans hδ)
  obtain ⟨eu, eu', _⟩ := hh u (hx.trans_le hxu) hδ
  have hu' := hx.trans_le hxu
  have hgu : ‖g (1 + (x : ℂ)^2)‖ / 4 ≤ ‖g (1 + (u : ℂ)^2)‖ := by
    change ‖g (1 + (x : ℂ)^2)‖ < 2 * ‖g 1‖ at ex'
    change ‖g 1‖ / 2 < ‖g (1 + (u : ℂ)^2)‖ at eu'
    linarith
  rw [ex, eu]
  simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_zpow, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, abs_of_pos hu']
  have hpu := hpow (x^2) (u^2) (by positivity)
    (pow_le_pow_left₀ hx.le hxu _) (by nlinarith)
  refine le_trans ?_ (mul_le_mul hpu hgu (by positivity) (by positivity))
  apply le_of_eq
  ring

private theorem growth_gap (A : ℕ → ℝ) (ha : ∀ n, 0 ≤ A n)
    (B : ℝ) (hb : ∀ᶠ j : ℕ in atTop, (2 : ℝ)⁻¹^j * A (2*j) ≤ B) :
    ∃ᶠ n in atTop, A (n+1) ≤ 3/2 * A n := by
  by_contra h
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((not_frequently.mp h).and hb)
  let W (j : ℕ) := (2 : ℝ)⁻¹^j * A (2*j)
  have step (j : ℕ) (hj : N ≤ j) : 9/8 * W j < W (j+1) := by
    have h0 := not_le.mp (hN (2*j) (by omega)).1
    have h1 := not_le.mp (hN (2*j+1) (by omega)).1
    have h2 : (9/4) * A (2*j) < A (2*(j+1)) := by
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      linarith
    unfold W
    rw [pow_succ]
    linarith [mul_lt_mul_of_pos_left h2 (by positivity : 0 < (2:ℝ)⁻¹^j)]
  have hw : 0 < W (N+1) := lt_of_le_of_lt
    (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (ha _))) (step N le_rfl)
  have hbound (k : ℕ) : (9/8 : ℝ)^k * W (N+1) ≤ W (N+1+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (step _ (by omega)).le
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / W (N+1)) (by norm_num : (1:ℝ) < 9/8)
  exact (not_lt_of_ge ((hbound k).trans (hN _ (by omega)).2)) ((div_lt_iff₀ hw).mp hk)

private theorem gaussian_lower {G : Type} (h : G → ℝ) (S : Finset G)
    {x u M : ℝ} (hx : 0 < x) (hM : 0 ≤ M) (hxu : x ≤ u) (hu : u ≤ 2*x)
    (hh : ∀ P ∈ S, h P ≤ M * (x⁻¹)^4) :
    (S.card : ℝ) * Real.exp (-(16*M)) ≤ ∑ P ∈ S, Real.exp (-(u^4 * h P)) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro P hP
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  calc
    _ ≤ u^4 * (M * (x⁻¹)^4) := mul_le_mul_of_nonneg_left (hh P hP) (by positivity)
    _ ≤ (2*x)^4 * (M * (x⁻¹)^4) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hx.le.trans hxu) hu 4) (by positivity)
    _ = 16*M := by field_simp; ring

private theorem from_mass {G : Type} [AddCommGroup G] (h : G → ℝ)
    (M : ℝ) (hm : 0 ≤ M)
    (reps : ∀ n : ℕ, ∃ S : Finset G,
      (∀ x : G, ∃ y ∈ S, ∃ z : G, x = y + (2^n : ℕ) • z) ∧
      ∀ y ∈ S, h y ≤ M * 4^n)
    (L : ℂ → ℂ) (hL : MeromorphicAt L 1)
    (δ B : ℝ) (hδ : 0 < δ)
    (mass : ∀ (S : Finset G) (a b : ℝ), 0 < a → a ≤ b → b ≤ δ →
      let f := fun u : ℝ ↦ ‖L (1 + (u : ℂ)^2)‖ * ∑ P ∈ S, Real.exp (-(u^4 * h P))
      IntervalIntegrable f volume a b ∧ (∫ u in a..b, f u) ≤ B) :
    let D (n : ℕ) := Nat.card (G ⧸ (nsmulAddMonoidHom (2^n) : G →+ G).range)
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (D (n+1) : ℝ) * ‖L (z (n+1))‖ ≤ (3/2 : ℝ) * (D n : ℝ) * ‖L (z n)‖ := by
  intro D z
  obtain ⟨c, ε, hc, he, hcompare⟩ := ray_comparison L hL
  let A (n : ℕ) := (D n : ℝ) * ‖L (z n)‖
  let w := Real.exp (-(16*M))
  have hw : 0 < w := Real.exp_pos _
  simp only [mul_assoc]
  apply growth_gap A (fun n ↦ by unfold A; positivity) (B / (c*w))
  have ht : Tendsto (fun j : ℕ ↦ 2 * (2 : ℝ)⁻¹^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2
  filter_upwards [ht.eventually (ge_mem_nhds hδ), ht.eventually (ge_mem_nhds he)]
    with j hj hj'
  let x := (2 : ℝ)⁻¹ ^ j
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 2*x := by linarith
  obtain ⟨S, hs, hh⟩ := reps (2*j)
  have hd : (D (2*j) : ℝ) ≤ S.card := by exact_mod_cast count_reps _ S hs
  have hp : (4 : ℝ)^(2*j) = (x⁻¹)^4 := by
    unfold x
    rw [← inv_pow, inv_inv, ← pow_mul, Nat.mul_comm j, pow_mul, pow_mul]
    norm_num
  have hz : z (2*j) = 1 + (x : ℂ)^2 := by
    simp [x, z, Nat.mul_comm 2 j, pow_mul]
  obtain ⟨hi, hB⟩ := mass S x (2*x) hx hx' hj
  have hlow : (∫ _u in x..2*x, A (2*j) * (c*w)) ≤ B := by
    refine le_trans (intervalIntegral.integral_mono_on hx' intervalIntegrable_const hi ?_) hB
    intro u hu
    have hc' := hcompare x u hx hu.1 hu.2 (hu.2.trans hj')
    have ht' := gaussian_lower h S hx hm hu.1 hu.2 (by rw [← hp]; exact hh)
    have hsum := (mul_le_mul_of_nonneg_right hd hw.le).trans ht'
    unfold A
    rw [hz]
    refine le_trans ?_ (mul_le_mul hc' hsum (by positivity) (norm_nonneg _))
    apply le_of_eq
    ring
  rw [intervalIntegral.integral_const, smul_eq_mul, show 2*x-x=x by ring, ← mul_assoc] at hlow
  exact (le_div_iff₀ (by positivity : 0 < c*w)).mpr hlow

/-- Weak Mordell–Weil at 2, in representative form. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ T : Finset E.Point, ∀ P : E.Point, ∃ t ∈ T, ∃ Q : E.Point, P = t + 2 • Q

/-- Upper half of the approximate parallelogram law for the x-height. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let h : E.Point → ℝ := fun P ↦ match P with
      | .zero => 0
      | .some x _ _ => Height.logHeight₁ x
    ∃ C : ℝ, ∀ P Q, h (P + Q) + h (P - Q) ≤ 2 * (h P + h Q) + C

/-- Local bounded mass for the L-function against the Gaussian height sum.
Only finite sums and compact subintervals of the punctured ray occur. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let h : E.Point → ℝ := fun P ↦ match P with
      | .zero => 0
      | .some x _ _ => Height.logHeight₁ x
    let f (S : Finset E.Point) (u : ℝ) :=
      ‖L (1 + (u : ℂ)^2)‖ * ∑ P ∈ S, Real.exp (-(u^4 * h P))
    ∃ δ B : ℝ, 0 < δ ∧ ∀ (S : Finset E.Point) (a b : ℝ), 0 < a → a ≤ b → b ≤ δ →
      IntervalIntegrable (f S) volume a b ∧ (∫ u in a..b, f S u) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2.H2 := by
  intro digits parallelogram mass K _ _ _ E _ L hL
  obtain ⟨T, hT⟩ := digits K E
  obtain ⟨C, hC⟩ := parallelogram K E
  obtain ⟨δ, B, hδ, hB⟩ := mass K E L hL
  let h : E.Point → ℝ := fun P ↦ match P with
    | .zero => 0
    | .some x _ _ => Height.logHeight₁ x
  obtain ⟨M, hm, reps⟩ := signed_reps h rfl T hT C hC
  exact from_mass h M hm reps L (hL.1 1) δ B hδ hB

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R2
