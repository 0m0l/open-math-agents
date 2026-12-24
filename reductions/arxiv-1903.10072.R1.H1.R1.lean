import OMAReductions.R_arxiv_1903_10072_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Three probabilistic facts are isolated.  H1 is the strong Markov property with a synchronous
coupling at a single rational level of the auxiliary state: at such a level the state is close
to a constant.  H2 says that the auxiliary state is nowhere frozen when the payoff is small.
H3 is the ruin estimate near the boundary for the state, which is a continuous martingale.
The file proves that these are enough.  Every time is approached by times at which the
auxiliary state visits rational levels from one side, and the first passage of a path through
a level compares the values that come from the two sides of that level.
-/

namespace OMA.R_arxiv_1903_10072_R1_H1_R1

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open OMA.S_arxiv_1903_10072 (Time integrateTime SolvesItô exitTime payoff)

/-- Small payoff: at rational levels of the auxiliary state, at times that are isolated from
the left in the level set, the state is close to a function of the level. -/
def H1 : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Time → Ω → ℝ) (hW : ∀ t, StronglyMeasurable (W t)),
    IsBrownianReal W P →
    ∀ κ : ℝ, 0 < κ → ∃ ε : ENNReal, 0 < ε ∧ ε < ⊤ ∧
      ∀ (p f g : ℝ → ℝ), Measurable p → (∀ y, p y = -1 ∨ p y = 1) →
        (∃ K : NNReal, LipschitzWith K f ∧ LipschitzWith K g ∧
          ∀ y, |f y| ≤ K ∧ |g y| ≤ K) →
        ∀ X Y : Time → Ω → ℝ,
          SolvesItô P (Filtration.natural W hW) W Y (fun t ω => f (Y t ω))
            (fun t ω => g (Y t ω)) 0 →
          SolvesItô P (Filtration.natural W hW) W X (fun t ω => p (Y t ω))
            (fun _ _ => 0) 0 →
          payoff P X (fun _ _ => 1) (fun t ω => p (Y t ω)) ≤ ε →
          ∃ h : ℝ → ℝ,
            P {ω | ∃ q s : Time, q < s ∧ (s : ENNReal) < exitTime X ω ∧
              (∃ z : ℚ, Y s ω = z) ∧ (∀ u, q ≤ u → u < s → Y u ω ≠ Y s ω) ∧
              |X s ω| ≤ 1 - κ ∧ κ < |X s ω - h (Y s ω)|} ≤ ENNReal.ofReal κ

/-- Small payoff: the auxiliary state is not constant on a time interval that starts when the
state is away from the boundary. -/
def H2 : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Time → Ω → ℝ) (hW : ∀ t, StronglyMeasurable (W t)),
    IsBrownianReal W P →
    ∀ κ : ℝ, 0 < κ → ∃ ε : ENNReal, 0 < ε ∧ ε < ⊤ ∧
      ∀ (p f g : ℝ → ℝ), Measurable p → (∀ y, p y = -1 ∨ p y = 1) →
        (∃ K : NNReal, LipschitzWith K f ∧ LipschitzWith K g ∧
          ∀ y, |f y| ≤ K ∧ |g y| ≤ K) →
        ∀ X Y : Time → Ω → ℝ,
          SolvesItô P (Filtration.natural W hW) W Y (fun t ω => f (Y t ω))
            (fun t ω => g (Y t ω)) 0 →
          SolvesItô P (Filtration.natural W hW) W X (fun t ω => p (Y t ω))
            (fun _ _ => 0) 0 →
          payoff P X (fun _ _ => 1) (fun t ω => p (Y t ω)) ≤ ε →
            P {ω | ∃ q s : Time, q < s ∧ (s : ENNReal) < exitTime X ω ∧ |X q ω| ≤ 1 - κ ∧
              ∀ u, q ≤ u → u ≤ s → Y u ω = Y q ω} ≤ ENNReal.ofReal κ

/-- Ruin estimate: after a visit close to the boundary the state seldom comes back inside
before the exit. -/
def H3 : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (X : Time → Ω → ℝ), Martingale X F P →
    (∀ᵐ ω ∂P, X 0 ω = 0 ∧ Continuous (fun t => X t ω)) →
    ∀ κ δ : ℝ, 0 < κ → 0 < δ →
      P {ω | ∃ s t : Time, s < t ∧ (t : ENNReal) < exitTime X ω ∧ 1 - κ ≤ |X s ω| ∧
        |X t ω| ≤ 1 - δ} ≤ ENNReal.ofReal (κ / δ)

open MeasureTheory

private theorem cross {y : ℝ≥0 → ℝ} (cy : Continuous y) {a b : ℝ≥0} (hab : a ≤ b) {z : ℝ}
    (hz : z ∈ Set.uIcc (y a) (y b)) (hza : y a ≠ z) :
    ∃ s, a < s ∧ s ≤ b ∧ y s = z ∧ ∀ u, a ≤ u → u < s → y u ≠ z := by
  obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc cy.continuousOn hz
  rw [Set.uIcc_of_le hab] at hu
  have hc : IsClosed {u | a ≤ u ∧ y u = z} :=
    isClosed_Ici.inter (isClosed_eq cy continuous_const)
  have hm := hc.csInf_mem ⟨u, hu.1, hu'⟩ (OrderBot.bddBelow _)
  refine ⟨sInf {u | a ≤ u ∧ y u = z}, lt_of_le_of_ne hm.1 fun h => hza ?_, ?_, hm.2, ?_⟩
  · have := hm.2
    rwa [← h] at this
  · have hmem : u ∈ {u | a ≤ u ∧ y u = z} := ⟨hu.1, hu'⟩
    exact (csInf_le (OrderBot.bddBelow _) hmem).trans hu.2
  · intro v h1 h2 h3
    have hmem : v ∈ {u | a ≤ u ∧ y u = z} := ⟨h1, h3⟩
    exact absurd (csInf_le (OrderBot.bddBelow _) hmem) (not_le.mpr h2)

/-- The path data on the good event. -/
private structure Good (κ δ : ℝ) (h : ℝ → ℝ) (x y : ℝ≥0 → ℝ) (e : ENNReal) : Prop where
  cx : Continuous x
  cy : Continuous y
  x0 : x 0 = 0
  y0 : y 0 = 0
  g1 : ∀ q s : ℝ≥0, q < s → (s : ENNReal) < e → (∃ z : ℚ, y s = z) →
    (∀ u, q ≤ u → u < s → y u ≠ y s) → |x s| ≤ 1 - κ → |x s - h (y s)| ≤ κ
  g2 : ∀ q s : ℝ≥0, q < s → (s : ENNReal) < e → |x q| ≤ 1 - κ →
    ∃ u, q ≤ u ∧ u ≤ s ∧ y u ≠ y q
  g3 : ∀ s t : ℝ≥0, s < t → (t : ENNReal) < e → |x t| ≤ 1 - δ → |x s| < 1 - κ

/-- The value `v` agrees with `h` at rational levels just above `c`. -/
private def Up (κ : ℝ) (h : ℝ → ℝ) (c v : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ η : ℝ, 0 < η ∧ ∀ z : ℚ, c < z → (z : ℝ) < c + η → |v - h z| ≤ κ + e

private theorem Up.near {κ : ℝ} {h : ℝ → ℝ} {c v w : ℝ} (hv : Up κ h c v) (hw : Up κ h c w) :
    |v - w| ≤ 2 * κ := by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨a, a0, ha⟩ := hv (e / 2) (by linarith)
  obtain ⟨b, b0, hb⟩ := hw (e / 2) (by linarith)
  obtain ⟨z, h1, h2⟩ := exists_rat_btwn (show c < c + min a b by linarith [lt_min a0 b0])
  have h3 := abs_le.mp (ha z h1 (h2.trans_le (by linarith [min_le_left a b])))
  have h4 := abs_le.mp (hb z h1 (h2.trans_le (by linarith [min_le_right a b])))
  exact abs_le.mpr ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩

private theorem Good.neg {κ δ : ℝ} {h : ℝ → ℝ} {x y : ℝ≥0 → ℝ} {e : ENNReal}
    (H : Good κ δ h x y e) : Good κ δ (fun z => h (-z)) x (fun t => -y t) e := by
  refine ⟨H.cx, H.cy.neg, H.x0, by simp [H.y0], ?_, ?_, H.g3⟩
  · rintro q s h1 h2 ⟨z, hz⟩ h4 h5
    beta_reduce
    rw [neg_neg]
    refine H.g1 q s h1 h2 ⟨-z, by push_cast; linarith⟩ (fun u hu hu' h6 => ?_) h5
    exact h4 u hu hu' (by beta_reduce; rw [h6])
  · intro q s h1 h2 h3
    obtain ⟨u, a, b, c⟩ := H.g2 q s h1 h2 h3
    exact ⟨u, a, b, fun h => c (neg_injective h)⟩

/-- Values above the level close to a time give agreement above the level. -/
private theorem Good.up {κ δ : ℝ} {h : ℝ → ℝ} {x y : ℝ≥0 → ℝ} {e : ENNReal}
    (H : Good κ δ h x y e) {t : ℝ≥0} (te : (t : ENNReal) < e) (hx : |x t| < 1 - κ)
    (hf : ∃ᶠ s in 𝓝 t, y t < y s) : Up κ h (y t) (x t) := by
  intro r hr
  have n1 : ∀ᶠ s in 𝓝 t, |x s| < 1 - κ :=
    (H.cx.abs.tendsto t).eventually (gt_mem_nhds hx)
  have n2 : ∀ᶠ s in 𝓝 t, |x s - x t| < r := by
    have : Continuous fun s => |x s - x t| := (H.cx.sub continuous_const).abs
    exact (this.tendsto t).eventually (gt_mem_nhds (by simpa using hr))
  have n3 : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ENNReal) < e :=
    (ENNReal.continuous_coe.tendsto t).eventually (gt_mem_nhds te)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.mp (n1.and (n2.and n3))
  obtain ⟨s, hs, hs'⟩ := (hf.and_eventually (Metric.ball_mem_nhds t hρ)).exists
  have hsd : |(s : ℝ) - t| < ρ := by simpa [NNReal.dist_eq] using hs'
  refine ⟨y s - y t, by linarith, fun z h1 h2 => ?_⟩
  have h2' : (z : ℝ) < y s := by linarith
  have key : ∃ q v, q < v ∧ min s t ≤ v ∧ v ≤ max s t ∧ y v = z ∧
      ∀ u, q ≤ u → u < v → y u ≠ z := by
    rcases le_total t s with hts | hts
    · obtain ⟨v, a, b, c, d⟩ := cross H.cy hts (z := z)
        (Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2'.le⟩)) h1.ne
      exact ⟨t, v, a, (min_le_right _ _).trans a.le, b.trans (le_max_left _ _), c, d⟩
    · obtain ⟨v, a, b, c, d⟩ := cross H.cy hts (z := z)
        (Set.mem_uIcc.mpr (Or.inr ⟨h1.le, h2'.le⟩)) h2'.ne'
      exact ⟨s, v, a, (min_le_left _ _).trans a.le, b.trans (le_max_right _ _), c, d⟩
  obtain ⟨q, v, hqv, v1, v2, hv, hu⟩ := key
  have hvd : dist v t < ρ := by
    rw [NNReal.dist_eq]
    refine lt_of_le_of_lt ?_ hsd
    have a1 : min (s : ℝ) t ≤ v := by exact_mod_cast v1
    have a2 : (v : ℝ) ≤ max (s : ℝ) t := by exact_mod_cast v2
    rcases le_total (s : ℝ) t with h | h
    · rw [min_eq_left h] at a1; rw [max_eq_right h] at a2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h] at a1; rw [max_eq_left h] at a2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  obtain ⟨b1, b2, b3⟩ := hb hvd
  have b4 := abs_le.mp (H.g1 q v hqv b3 ⟨z, hv⟩ (by rw [hv]; exact hu) b1.le)
  rw [hv] at b4
  have b5 := abs_lt.mp b2
  exact abs_le.mpr ⟨by linarith [b4.1, b5.2], by linarith [b4.2, b5.1]⟩

private theorem Good.upd {κ δ : ℝ} {h : ℝ → ℝ} {x y : ℝ≥0 → ℝ} {e : ENNReal}
    (H : Good κ δ h x y e) {t : ℝ≥0} (te : (t : ENNReal) < e) (hx : |x t| < 1 - κ)
    (hf : ∃ᶠ s in 𝓝 t, y s < y t) : Up κ (fun z => h (-z)) (-y t) (x t) :=
  H.neg.up te hx (hf.mono fun s hs => by simpa using hs)

/-- Close to every time the auxiliary path takes values off its level. -/
private theorem Good.two {κ δ : ℝ} (hκ : κ < δ) {h : ℝ → ℝ} {x y : ℝ≥0 → ℝ} {e : ENNReal}
    (H : Good κ δ h x y e) {t : ℝ≥0} (te : (t : ENNReal) < e) (hx : |x t| ≤ 1 - δ) :
    (∃ᶠ s in 𝓝 t, y t < y s) ∨ ∃ᶠ s in 𝓝 t, y s < y t := by
  rw [← Filter.frequently_or_distrib, Metric.nhds_basis_ball.frequently_iff]
  intro ρ hρ
  have n3 : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ENNReal) < e :=
    (ENNReal.continuous_coe.tendsto t).eventually (gt_mem_nhds te)
  obtain ⟨ρ', hρ', hb⟩ := Metric.eventually_nhds_iff.mp n3
  let r : ℝ≥0 := ⟨min ρ ρ' / 2, by have := lt_min hρ hρ'; linarith⟩
  have r0 : (0 : ℝ) < r := by have := lt_min hρ hρ'; change 0 < min ρ ρ' / 2; linarith
  have r1 : (r : ℝ) < min ρ ρ' := by
    have := lt_min hρ hρ'; change min ρ ρ' / 2 < _; linarith
  have d : dist (t + r) t = r := by
    rw [NNReal.dist_eq]; push_cast; rw [add_sub_cancel_left, abs_of_pos r0]
  obtain ⟨u, h1, h2, h3⟩ := H.g2 t (t + r) (lt_add_of_pos_right t (by exact_mod_cast r0))
    (hb (by rw [d]; exact r1.trans_le (min_le_right _ _))) (by linarith)
  refine ⟨u, ?_, h3.symm.lt_or_gt⟩
  rw [Metric.mem_ball, NNReal.dist_eq]
  have a1 : (t : ℝ) ≤ u := by exact_mod_cast h1
  have a2 : (u : ℝ) ≤ t + r := by exact_mod_cast h2
  rw [abs_of_nonneg (by linarith)]
  linarith [min_le_left ρ ρ']

/-- First passage above a level that is not below the start: the value there agrees with the
two sides of the level, or it is the start. -/
private theorem Good.link {κ δ : ℝ} (hκ : κ < δ) {h : ℝ → ℝ} {x y : ℝ≥0 → ℝ} {e : ENNReal}
    (H : Good κ δ h x y e) {t : ℝ≥0} (te : (t : ENNReal) < e) (hx : |x t| ≤ 1 - δ)
    (hf : ∃ᶠ s in 𝓝 t, y t < y s) (hc : 0 ≤ y t) :
    ∃ w, Up κ h (y t) w ∧ (Up κ (fun z => h (-z)) (-y t) w ∨ (y t = 0 ∧ w = 0)) := by
  set c := y t with hcd
  set A : Set ℝ≥0 := {r | c < y r} with hA
  have Ane : A.Nonempty := hf.exists
  set u := sInf A with hu
  have ucl : u ∈ closure A := csInf_mem_closure Ane (OrderBot.bddBelow _)
  have below : ∀ s, s < u → y s ≤ c := fun s hs => by
    by_contra h1
    exact absurd (csInf_le (OrderBot.bddBelow _) (show s ∈ A from not_le.mp h1)) (not_le.mpr hs)
  have ut : u ≤ t := by
    by_contra h1
    rw [not_le] at h1
    obtain ⟨s, h2, h3⟩ := (hf.and_eventually (gt_mem_nhds h1)).exists
    exact absurd (below s h3) (not_le.mpr h2)
  have y1 : c ≤ y u := by
    have : closure A ⊆ {r | c ≤ y r} :=
      closure_minimal (fun r (hr : c < y r) => show c ≤ y r from hr.le)
        (isClosed_le continuous_const H.cy)
    exact this ucl
  have y2 : y u ≤ c := by
    rcases eq_zero_or_pos u with h0 | h0
    · rw [h0, H.y0]; exact hc
    · have hcl : u ∈ closure (Set.Iio u) := by
        have := closure_Iio' (a := u) ⟨0, h0⟩
        rw [this]; exact Set.mem_Iic.mpr le_rfl
      exact closure_minimal (fun r hr => below r hr) 
        (isClosed_le H.cy continuous_const) hcl
  have yu : y u = c := le_antisymm y2 y1
  have ue : (u : ENNReal) < e := (ENNReal.coe_le_coe.mpr ut).trans_lt te
  have xu : |x u| < 1 - κ := by
    rcases ut.lt_or_eq with h1 | h1
    · exact H.g3 u t h1 te hx
    · rw [h1]; linarith
  refine ⟨x u, ?_, ?_⟩
  · have := H.up ue xu (by rw [yu]; exact mem_closure_iff_frequently.mp ucl)
    rwa [yu] at this
  rcases eq_zero_or_pos u with h0 | h0
  · right
    rw [h0] at yu ⊢
    exact ⟨by rw [← yu, H.y0], H.x0⟩
  left
  have := H.upd ue xu ?_
  · rwa [yu] at this
  rw [Metric.nhds_basis_ball.frequently_iff]
  intro ρ hρ
  let r : ℝ≥0 := ⟨ρ / 2, by linarith⟩
  have r0 : 0 < r := by change (0 : ℝ) < ρ / 2; linarith
  have q1 : u - r < u := tsub_lt_self h0 r0
  have xq : |x (u - r)| ≤ 1 - κ := (H.g3 _ t (q1.trans_le ut) te hx).le
  obtain ⟨v, v1, v2, v3⟩ := H.g2 (u - r) u q1 ue xq
  have hball : ∀ s, u - r ≤ s → s ≤ u → s ∈ Metric.ball u ρ := fun s h1 h2 => by
    rw [Metric.mem_ball, NNReal.dist_eq]
    have a1 : (u : ℝ) ≤ s + r := by exact_mod_cast tsub_le_iff_right.mp h1
    have a2 : (s : ℝ) ≤ u := by exact_mod_cast h2
    have a3 : (r : ℝ) = ρ / 2 := rfl
    rw [abs_of_nonpos (by linarith)]; linarith
  by_cases h4 : y (u - r) = c
  · refine ⟨v, hball v v1 v2, ?_⟩
    rw [yu]
    refine lt_of_le_of_ne ?_ (by rwa [h4] at v3)
    rcases v2.lt_or_eq with h5 | h5
    · exact below v h5
    · rw [h5, yu]
  · refine ⟨u - r, hball _ le_rfl q1.le, ?_⟩
    rw [yu]
    exact lt_of_le_of_ne (below _ q1) h4

private theorem Good.mix {κ δ : ℝ} (hκ : κ < δ) (h0 : 0 < κ) {h : ℝ → ℝ}
    {x y x' y' : ℝ≥0 → ℝ} {e e' : ENNReal}
    (H : Good κ δ h x y e) (H' : Good κ δ h x' y' e') {t t' : ℝ≥0}
    (te : (t : ENNReal) < e) (hx : |x t| ≤ 1 - δ)
    (te' : (t' : ENNReal) < e') (hx' : |x' t'| ≤ 1 - δ) (hy : y t = y' t')
    (hf : ∃ᶠ s in 𝓝 t, y t < y s) (hf' : ∃ᶠ s in 𝓝 t', y' s < y' t') :
    |x t - x' t'| ≤ 4 * κ := by
  have u1 := H.up te (by linarith) hf
  have u2 := H'.upd te' (by linarith) hf'
  have hf2 : ∃ᶠ s in 𝓝 t', -y' t' < -y' s := hf'.mono fun s hs => by simpa using hs
  suffices ∃ w, Up κ h (y t) w ∧ Up κ (fun z => h (-z)) (-y' t') w by
    obtain ⟨w, w1, w2⟩ := this
    have a1 := abs_le.mp (u1.near w1)
    have a2 := abs_le.mp (u2.near w2)
    exact abs_le.mpr ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  have L1 := fun hc => H.link hκ te hx hf hc
  have L2 := fun hc => H'.neg.link hκ te' hx' hf2 hc
  simp only [neg_neg] at L2
  rcases lt_trichotomy (y t) 0 with hc | hc | hc
  · obtain ⟨w, w1, w2⟩ := L2 (by rw [← hy]; linarith)
    rcases w2 with w2 | w2
    · exact ⟨w, by rw [hy]; exact w2, w1⟩
    · exact absurd w2.1 (by rw [← hy]; linarith)
  · obtain ⟨w, w1, w2⟩ := L1 hc.ge
    rcases w2 with w2 | w2
    · exact ⟨w, w1, by rw [← hy]; exact w2⟩
    obtain ⟨v, v1, v2⟩ := L2 (by rw [← hy]; linarith)
    rcases v2 with v2 | v2
    · exact ⟨v, by rw [hy]; exact v2, v1⟩
    · refine ⟨0, by rw [← w2.2]; exact w1, by rw [← v2.2]; exact v1⟩
  · obtain ⟨w, w1, w2⟩ := L1 hc.le
    rcases w2 with w2 | w2
    · exact ⟨w, w1, by rw [← hy]; exact w2⟩
    · exact absurd w2.1 hc.ne'

private theorem Good.all {κ δ : ℝ} (hκ : κ < δ) (h0 : 0 < κ) {h : ℝ → ℝ}
    {x y x' y' : ℝ≥0 → ℝ} {e e' : ENNReal}
    (H : Good κ δ h x y e) (H' : Good κ δ h x' y' e') {t t' : ℝ≥0}
    (te : (t : ENNReal) < e) (hx : |x t| ≤ 1 - δ)
    (te' : (t' : ENNReal) < e') (hx' : |x' t'| ≤ 1 - δ) (hy : y t = y' t') :
    |x t - x' t'| ≤ 4 * κ := by
  rcases H.two hκ te hx with a | a <;> rcases H'.two hκ te' hx' with b | b
  · have u1 := H.up te (by linarith) a
    have u2 := H'.up te' (by linarith) b
    rw [← hy] at u2
    linarith [u1.near u2]
  · exact H.mix hκ h0 H' te hx te' hx' hy a b
  · rw [abs_sub_comm]
    exact H'.mix hκ h0 H te' hx' te hx hy.symm b a
  · have u1 := H.upd te (by linarith) a
    have u2 := H'.upd te' (by linarith) b
    rw [← hy] at u2
    linarith [u1.near u2]

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1903_10072_R1.H1 := by
  intro h1 h2 h3 Ω m P _ W hW hB δ hδ
  set κ : ℝ := min (δ / 4) (δ ^ 2 / 4) with hκ
  have k0 : 0 < κ := lt_min (by positivity) (by positivity)
  have k1 : κ ≤ δ / 4 := min_le_left _ _
  have k2 : κ / δ ≤ δ / 4 := by
    rw [div_le_iff₀ hδ]
    have : κ ≤ δ ^ 2 / 4 := min_le_right _ _
    linarith [this, sq δ]
  have kd : κ < δ := by linarith
  obtain ⟨ε1, e1, e1', a1⟩ := h1 P W hW hB κ k0
  obtain ⟨ε2, e2, e2', a2⟩ := h2 P W hW hB κ k0
  refine ⟨min ε1 ε2, lt_min e1 e2, (min_le_left _ _).trans_lt e1', ?_⟩
  intro p f g pm hp hK X Y hY hX hpay
  obtain ⟨h, b1⟩ := a1 p f g pm hp hK X Y hY hX (hpay.trans (min_le_left _ _))
  have b2 := a2 p f g pm hp hK X Y hY hX (hpay.trans (min_le_right _ _))
  have mX : Martingale X (Filtration.natural W hW) P := by
    have := hX.2.1
    simpa [integrateTime] using this
  have b3 := h3 P _ X mX hX.1 κ δ k0 hδ
  set B1 := {ω | ∃ q s : Time, q < s ∧ (s : ENNReal) < exitTime X ω ∧
              (∃ z : ℚ, Y s ω = z) ∧ (∀ u, q ≤ u → u < s → Y u ω ≠ Y s ω) ∧
              |X s ω| ≤ 1 - κ ∧ κ < |X s ω - h (Y s ω)|} with hB1
  set B2 := {ω | ∃ q s : Time, q < s ∧ (s : ENNReal) < exitTime X ω ∧ |X q ω| ≤ 1 - κ ∧
              ∀ u, q ≤ u → u ≤ s → Y u ω = Y q ω} with hB2
  set B3 := {ω | ∃ s t : Time, s < t ∧ (t : ENNReal) < exitTime X ω ∧ 1 - κ ≤ |X s ω| ∧
        |X t ω| ≤ 1 - δ} with hB3
  let G : Ω → Prop := fun ω => Good κ δ h (fun t => X t ω) (fun t => Y t ω) (exitTime X ω)
  have hG : ∀ᵐ ω ∂P, ω ∉ B1 → ω ∉ B2 → ω ∉ B3 → G ω := by
    filter_upwards [hX.1, hY.1] with ω hx hy n1 n2 n3
    refine ⟨hx.2, hy.2, hx.1, hy.1, ?_, ?_, ?_⟩
    · intro q s c1 c2 c3 c4 c5
      by_contra c6
      exact n1 ⟨q, s, c1, c2, c3, c4, c5, not_le.mp c6⟩
    · intro q s c1 c2 c3
      by_contra c4
      push Not at c4
      exact n2 ⟨q, s, c1, c2, c3, c4⟩
    · intro s t c1 c2 c3
      by_contra c4
      exact n3 ⟨s, t, c1, c2, not_lt.mp c4, c3⟩
  classical
  let V : ℝ → ℝ → Prop := fun y v => ∃ ω, G ω ∧ ∃ t : Time, (t : ENNReal) < exitTime X ω ∧
    |X t ω| ≤ 1 - δ ∧ Y t ω = y ∧ X t ω = v
  refine ⟨fun y => if hy : ∃ v, V y v then hy.choose else 0, ?_⟩
  have cov : ∀ᵐ ω ∂P, (∃ t : Time, (t : ENNReal) < exitTime X ω ∧ |X t ω| ≤ 1 - δ ∧
      δ < |X t ω - (if hy : ∃ v, V (Y t ω) v then hy.choose else 0)|) →
      ω ∈ B1 ∪ (B2 ∪ B3) := by
    filter_upwards [hG] with ω hω
    rintro ⟨t, c1, c2, c3⟩
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    have Gω := hω hn.1 hn.2.1 hn.2.2
    have hy : ∃ v, V (Y t ω) v := ⟨X t ω, ω, Gω, t, c1, c2, rfl, rfl⟩
    rw [dif_pos hy] at c3
    obtain ⟨ω', Gω', t', d1, d2, d3, d4⟩ := hy.choose_spec
    rw [← d4] at c3
    have := Good.all kd k0 Gω Gω' c1 c2 d1 d2 d3.symm
    linarith
  refine (measure_mono_ae cov).trans ?_
  refine (measure_union_le _ _).trans ((add_le_add b1 ((measure_union_le _ _).trans
    (add_le_add b2 b3))).trans ?_)
  rw [← ENNReal.ofReal_add k0.le (by positivity), ← ENNReal.ofReal_add k0.le (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end OMA.R_arxiv_1903_10072_R1_H1_R1
