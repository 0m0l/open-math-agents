import OMAStatements.S_four_reaction_networks_homoclinic_orbit
import Mathlib

/-!
Network 1 (`2X → 3X`, `Y → 0`, `X + Y → 2Y`, `2Y → 2X`) with `k = (1, 1, 25 e / 4, 25 e ^ 2 / 8)` has a homoclinic orbit
for some `e` in `[1/25, 1/2]`.

1. With `m = k₃ y / x`, `u = 1 / x` and the time `ds = x dt` the system becomes `m' = m (P(m) - u)`, `u' = -u Q(m)`.
2. The two branches of the saddle `(5, 5e/4)` are graphs `u = g(m)`, `u = s(m)` over `[5/4, 5]`, continuous in `e`.
3. First integrals show that the orbit leaving along `g` passes below `s` at `e = 1/25` and above it at `e = 1/2`. As
   `[1/25, 1/2]` is connected, the orbit meets `s` for some `e`.
4. The three pieces are glued and carried back to concentrations.
-/

open OMA.S_four_reaction_networks_homoclinic_orbit Set Filter

namespace Homoclinic

/-- Nullcline of the reduced system `m' = m (P e m - u)`, `u' = -u Q m`. -/
noncomputable def P (e m : ℝ) : ℝ := 25 * e / 4 - 1 + (1 - e) * m - 4 / 25 * m ^ 2

noncomputable def Q (m : ℝ) : ℝ := 4 / 25 * (m - 5 / 4) * (m - 5)

/-- Slope `du/dm` of an orbit of the reduced system. -/
noncomputable def F (e m u : ℝ) : ℝ := -u * Q m / (m * (P e m - u))

/-- Graph of the unstable branch of the saddle `(5, 5e/4)` over `[5/4, 5]`. -/
def IsUnstable (e : ℝ) (g : ℝ → ℝ) : Prop :=
  LipschitzOnWith 20000 g (Icc (5 / 4) 5) ∧ g 5 = 5 * e / 4 ∧
  ∀ m ∈ Ico (5 / 4 : ℝ) 5,
    P e m + (5 - m) / 10000 ≤ g m ∧ HasDerivWithinAt g (F e m (g m)) (Icc (5 / 4) 5) m

/-- Graph of the stable branch of the saddle over `[5/4, 5]`. -/
def IsStable (e : ℝ) (s : ℝ → ℝ) : Prop :=
  LipschitzOnWith 20000 s (Icc (5 / 4) 5) ∧ s 5 = 5 * e / 4 ∧
  (∀ m ∈ Icc (5 / 4 : ℝ) 5, 0 < s m ∧ s m ≤ 5 * e / 4) ∧
  ∀ m ∈ Ico (5 / 4 : ℝ) 5,
    s m + (5 - m) / 10000 ≤ P e m ∧ HasDerivWithinAt s (F e m (s m)) (Icc (5 / 4) 5) m

end Homoclinic

namespace Homoclinic.B

/-- Unstable branch, `m ∈ [49/10, 5]`, barrier `u = 5e/4 + k n`, after division by `n`. -/
lemma barrier_g_right (e n : ℝ) (he : 1 / 25 ≤ e) (he' : e ≤ 1 / 2) (hn : 0 ≤ n)
    (hn' : n ≤ 1 / 10) :
    (3 / 5 + 11 * e / 10) * (5 - n) * (e / 10 + 4 * n / 25) ≤
      4 / 25 * (15 / 4 - n) * (5 * e / 4 + (3 / 5 + 11 * e / 10) * n) := by
  have h1 : 0 ≤ (e - 1 / 25) * (1 / 2 - e) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 / 10 - n) * (e - 1 / 25) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ n * (e - 1 / 25) := mul_nonneg hn (by linarith)
  nlinarith [mul_nonneg h3 (by linarith : (0 : ℝ) ≤ 1 / 2 - e), mul_nonneg hn h1,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 10 - n) h1]

/-- Unstable branch, `m ∈ [5/4, 49/10]`, barrier `u = P + 1/2000`. -/
lemma barrier_g_left (e m p : ℝ) (he : 1 / 25 ≤ e) (hm : 5 / 4 ≤ m) (hm' : m ≤ 49 / 10)
    (hp : 5 * e / 4 ≤ p) :
    8 / 25 * (m - 5 / 4) ≤
      4 / 25 * (m - 5 / 4) * (5 - m) * (p + 1 / 2000) / (m * (1 / 2000)) := by
  have hm0 : 0 < m := by linarith
  rw [le_div_iff₀ (by positivity)]
  have key : 2 * m * (1 / 2000) ≤ (5 - m) * (p + 1 / 2000) := by
    have h1 : (1 / 10 : ℝ) * (101 / 2000) ≤ (5 - m) * (p + 1 / 2000) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ 4 / 25 * (m - 5 / 4))]

/-- Stable branch, `m ∈ [49/10, 5]`, barrier `u = 5e/4 - e n / 10`, after division by `e n`. -/
lemma barrier_s_right (e n : ℝ) (he : 1 / 25 ≤ e) (he' : e ≤ 1 / 2) (hn : 0 ≤ n)
    (hn' : n ≤ 1 / 10) :
    (5 - n) * (3 / 5 + 11 * e / 10 - 4 * n / 25) / 10 ≤
      4 / 25 * (15 / 4 - n) * (5 / 4 - n / 10) := by
  nlinarith [mul_nonneg hn (by linarith : (0 : ℝ) ≤ 1 / 10 - n),
    mul_nonneg hn (by linarith : (0 : ℝ) ≤ 1 / 2 - e)]

end Homoclinic.B

section

open Set Filter Topology

namespace Homoclinic.A

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma exists_global (f : E → E) (K : NNReal) (hf : LipschitzWith K f) (C : ℝ)
    (hC : ∀ z, ‖f z‖ ≤ C) (z : E) :
    ∃ φ : ℝ → E, φ 0 = z ∧ ∀ t, HasDerivAt φ (f (φ t)) t := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z)
  have hloc : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = z ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), HasDerivAt α (f (α t)) t := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have h0 : (0 : ℝ) ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ⟨by linarith, hn⟩
    have hP : IsPicardLindelof (fun _ : ℝ => f) (⟨0, h0⟩ : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
        z (C.toNNReal * ((n : NNReal) + 1)) 0 C.toNNReal K :=
      { lipschitzOnWith := fun _ _ => hf.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => by
          rw [Real.coe_toNNReal C hC0]; exact hC x
        mul_max_le := by
          simp [Real.coe_toNNReal C hC0] }
    obtain ⟨α, hα0, hα⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨α, hα0, fun t ht => ?_⟩
    exact (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  choose α hα0 hα using hloc
  have huniq : ∀ n m : ℕ, n ≤ m →
      EqOn (α n) (α m) (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
      (t₀ := 0) (fun _ _ => hf.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨hα n t ht, mem_univ _⟩)
      (fun t ht => ⟨hα m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) ?_
    rw [hα0, hα0]
  refine ⟨fun t => α ⌈|t|⌉₊ t, hα0 _, fun t => ?_⟩
  have habs : ∀ s : ℝ, ∀ n : ℕ, |s| < (n : ℝ) + 1 → s ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    fun s n h => abs_lt.mp h
  have hmem : ∀ s : ℝ, s ∈ Ioo (-((⌈|s|⌉₊ : ℝ) + 1)) ((⌈|s|⌉₊ : ℝ) + 1) :=
    fun s => habs s _ (lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈|t|⌉₊ + 1 := ⟨_, rfl⟩
  have htN : |t| < (N : ℝ) := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have heq : (fun s => α ⌈|s|⌉₊ s) =ᶠ[𝓝 t] α N := by
    have h1 : ∀ᶠ s in 𝓝 t, |s| < (N : ℝ) :=
      (continuous_abs.tendsto t).eventually (gt_mem_nhds htN)
    filter_upwards [h1] with s hs
    have hle : ⌈|s|⌉₊ ≤ N := Nat.ceil_le.mpr hs.le
    exact huniq _ _ hle (hmem s)
  have htmem : t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) := habs t N (by linarith)
  have hd := hα N t htmem
  rw [← heq.eq_of_nhds] at hd
  exact hd.congr_of_eventuallyEq heq

end Homoclinic.A

namespace Homoclinic

/-- Lemma 1: flow of a bounded globally Lipschitz field. -/
lemma exists_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (K : NNReal) (hf : LipschitzWith K f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    ∃ Φ : E → ℝ → E, (∀ z, Φ z 0 = z) ∧ (∀ z t, HasDerivAt (Φ z) (f (Φ z t)) t) ∧
      Continuous (fun p : E × ℝ => Φ p.1 p.2) := by
  choose Φ h0 hd using fun z => Homoclinic.A.exists_global f K hf C hC z
  refine ⟨Φ, h0, hd, ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hcont : ∀ z, Continuous (Φ z) :=
    fun z => continuous_iff_continuousAt.mpr fun t => (hd z t).continuousAt
  have htime : ∀ z s t, dist (Φ z s) (Φ z t) ≤ C * dist s t := by
    intro z s t
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := C)
      (fun x _ => (hd z x).hasDerivWithinAt) (fun x _ => hC _) convex_univ (mem_univ t)
      (mem_univ s)
    rwa [dist_eq_norm, dist_eq_norm]
  have hfwd : ∀ (v : E → E), LipschitzWith K v → ∀ (a b : ℝ → E),
      (∀ t, HasDerivAt a (v (a t)) t) → (∀ t, HasDerivAt b (v (b t)) t) →
      ∀ t, 0 ≤ t → dist (a t) (b t) ≤ dist (a 0) (b 0) * Real.exp (K * t) := by
    intro v hv a b ha hb t ht
    have h := dist_le_of_trajectories_ODE (v := fun _ => v) (K := K) (f := a) (g := b)
      (a := 0) (b := t) (δ := dist (a 0) (b 0)) (fun _ => hv)
      (fun x _ => (ha x).continuousAt.continuousWithinAt)
      (fun x _ => (ha x).hasDerivWithinAt)
      (fun x _ => (hb x).continuousAt.continuousWithinAt)
      (fun x _ => (hb x).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
    simpa using h
  have hspace : ∀ z w t, dist (Φ z t) (Φ w t) ≤ dist z w * Real.exp (K * |t|) := by
    intro z w t
    rcases le_total 0 t with ht | ht
    · have h := hfwd f hf (Φ z) (Φ w) (hd z) (hd w) t ht
      rw [h0, h0] at h
      rwa [abs_of_nonneg ht]
    · have hrev : ∀ y s, HasDerivAt (fun r => Φ y (-r)) (-f (Φ y (-s))) s := by
        intro y s
        have h := (hd y (-s)).scomp s (hasDerivAt_neg s)
        rw [neg_one_smul] at h
        exact h
      have h := hfwd (fun x => -f x) hf.neg (fun r => Φ z (-r)) (fun r => Φ w (-r))
        (hrev z) (hrev w) (-t) (by linarith)
      simp only [neg_neg, neg_zero, h0] at h
      rwa [abs_of_nonpos ht]
  rw [continuous_iff_continuousAt]
  rintro ⟨z0, t0⟩
  show Tendsto (fun p : E × ℝ => Φ p.1 p.2) (𝓝 (z0, t0)) (𝓝 (Φ z0 t0))
  rw [tendsto_iff_dist_tendsto_zero]
  have hb : Continuous (fun p : E × ℝ =>
      dist p.1 z0 * Real.exp (K * |p.2|) + C * dist p.2 t0) := by
    fun_prop
  have hb0 := hb.tendsto (z0, t0)
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hb0
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hb0
  calc dist (Φ p.1 p.2) (Φ z0 t0)
      ≤ dist (Φ p.1 p.2) (Φ z0 p.2) + dist (Φ z0 p.2) (Φ z0 t0) := dist_triangle _ _ _
    _ ≤ dist p.1 z0 * Real.exp (K * |p.2|) + C * dist p.2 t0 :=
        add_le_add (hspace _ _ _) (htime _ _ _)

end Homoclinic

end

section

/-! The generic limit statement: solutions on `[5/4, 5 - d]` with prescribed end values converge
to a graph on `[5/4, 5]`. -/

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace Homoclinic.B

/-- A function with non-positive derivative wherever it is non-positive, and non-negative at the
right end, is non-negative. -/
lemma barrier {a b : ℝ} {w w' : ℝ → ℝ}
    (hw : ∀ x ∈ Icc a b, HasDerivWithinAt w (w' x) (Icc a b) x) (hb : 0 ≤ w b)
    (h : ∀ x ∈ Icc a b, w x ≤ 0 → w' x ≤ 0) : ∀ x ∈ Icc a b, 0 ≤ w x := by
  intro x0 hx0
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn w (Icc a b) := fun x hx => (hw x hx).continuousWithinAt
  have hsub : Icc x0 b ⊆ Icc a b := Icc_subset_Icc hx0.1 le_rfl
  set S := Icc x0 b ∩ w ⁻¹' Ici 0 with hS
  have hSne : S.Nonempty := ⟨b, ⟨hx0.2, le_rfl⟩, hb⟩
  have hScl : IsClosed S := (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSbdd : BddBelow S := ⟨x0, fun y hy => hy.1.1⟩
  have hc : sInf S ∈ S := hScl.csInf_mem hSne hSbdd
  have hlt : ∀ x, x0 ≤ x → x < sInf S → w x < 0 := by
    intro x h1 h2
    by_contra h3
    push Not at h3
    have : x ∈ S := ⟨⟨h1, h2.le.trans hc.1.2⟩, h3⟩
    exact absurd (csInf_le hSbdd this) (not_le.2 h2)
  have hsub' : Icc x0 (sInf S) ⊆ Icc a b := Icc_subset_Icc hx0.1 hc.1.2
  have hanti : AntitoneOn w (Icc x0 (sInf S)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hcont.mono hsub') (f' := w')
    · intro x hx
      exact (hw x (hsub' (interior_subset hx))).mono (interior_subset.trans hsub')
    · intro x hx
      rw [interior_Icc] at hx
      exact h x (hsub' (Ioo_subset_Icc_self hx)) (hlt x hx.1.le hx.2).le
  have h1 := hanti (left_mem_Icc.2 hc.1.1) (right_mem_Icc.2 hc.1.1) hc.1.1
  have h2 : 0 ≤ w (sInf S) := hc.2
  linarith

/-- Comparison of two solutions of equations whose first right side is monotone in `u`. -/
lemma compare {a b : ℝ} (hab : a ≤ b) {g1 g2 d1 d2 r : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc a b, HasDerivWithinAt g1 (d1 x) (Icc a b) x)
    (h2 : ∀ x ∈ Icc a b, HasDerivWithinAt g2 (d2 x) (Icc a b) x)
    (hr : ContinuousOn r (Icc a b))
    (h : ∀ x ∈ Icc a b, 0 ≤ (g1 x - g2 x) * (d1 x - d2 x - r x)) :
    |g1 a - g2 a| ≤ |g1 b - g2 b| + ∫ t in a..b, |r t| := by
  have key : ∀ ε > (0 : ℝ),
      |g1 a - g2 a| ≤ |g1 b - g2 b| + (∫ t in a..b, |r t|) + ε := by
    intro ε hε
    set R : ℝ → ℝ := fun x => ∫ t in a..x, |r t| with hR
    have hrabs : ContinuousOn (fun t => |r t|) (Icc a b) := hr.abs
    have hRd : ∀ x ∈ Icc a b, HasDerivWithinAt R (|r x|) (Icc a b) x := by
      intro x hx
      have hint : IntervalIntegrable (fun t => |r t|) volume a x := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx.1]
        exact hrabs.mono (Icc_subset_Icc le_rfl hx.2)
      have : Fact (x ∈ Icc a b) := ⟨hx⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right hint
        (hrabs.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hrabs x hx)
    set φ : ℝ → ℝ := fun x => √((g1 x - g2 x) ^ 2 + ε ^ 2) with hφ
    have hpos : ∀ x, 0 < (g1 x - g2 x) ^ 2 + ε ^ 2 := fun x => by positivity
    have hφd : ∀ x ∈ Icc a b, HasDerivWithinAt φ
        ((g1 x - g2 x) * (d1 x - d2 x) / φ x) (Icc a b) x := by
      intro x hx
      have hd := ((((h1 x hx).sub (h2 x hx)).pow 2).add_const (ε ^ 2)).sqrt (hpos x).ne'
      refine hd.congr_deriv ?_
      have : 0 < √((g1 x - g2 x) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (hpos x)
      simp only [hφ, Pi.sub_apply, Pi.pow_apply]
      field_simp
      ring
    have hψ : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => φ x + R x)
        ((g1 x - g2 x) * (d1 x - d2 x) / φ x + |r x|) (Icc a b) x :=
      fun x hx => (hφd x hx).add (hRd x hx)
    have hmono : MonotoneOn (fun x => φ x + R x) (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun x hx => (hψ x hx).continuousWithinAt)
        (f' := fun x => (g1 x - g2 x) * (d1 x - d2 x) / φ x + |r x|)
      · intro x hx
        exact (hψ x (interior_subset hx)).mono interior_subset
      · intro x hx
        have hx' := interior_subset hx
        have hφp : 0 < φ x := Real.sqrt_pos.2 (hpos x)
        have habs : |g1 x - g2 x| ≤ φ x := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have h3 : -(φ x * |r x|) ≤ (g1 x - g2 x) * r x := by
          have : |(g1 x - g2 x) * r x| ≤ φ x * |r x| := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          exact (abs_le.1 this).1
        have h4 := h x hx'
        have : -|r x| ≤ (g1 x - g2 x) * (d1 x - d2 x) / φ x := by
          rw [le_div_iff₀ hφp]
          nlinarith
        linarith
    have hm := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    have hRa : R a = 0 := by simp [hR]
    have hφa : |g1 a - g2 a| ≤ φ a := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hφb : φ b ≤ |g1 b - g2 b| + ε := by
      have h0 := abs_nonneg (g1 b - g2 b)
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      have := sq_abs (g1 b - g2 b)
      nlinarith
    simp only at hm
    have hRb : R b = ∫ t in a..b, |r t| := rfl
    linarith
  exact le_of_forall_pos_le_add key

/-- Existence of a solution on `[a, b]` with a prescribed value at `b`. -/
lemma solve {a b x0 : ℝ} (hab : a ≤ b) (f : ℝ → ℝ → ℝ) (K : ℝ≥0)
    (hlip : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hbd : ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ 20000) :
    ∃ h : ℝ → ℝ, h b = x0 ∧ ∀ t ∈ Icc a b, HasDerivWithinAt h (f t (h t)) (Icc a b) t := by
  have hpl : IsPicardLindelof f (tmin := a) (tmax := b) ⟨b, hab, le_rfl⟩ x0
      (Real.toNNReal (20000 * (b - a))) 0 20000 K := by
    refine ⟨fun t ht => (hlip t ht).lipschitzOnWith, fun x _ => hcont x, ?_, ?_⟩
    · intro t ht x _
      simpa using hbd t ht x
    · have h0 : 0 ≤ 20000 * (b - a) := by linarith
      simp [Real.coe_toNNReal _ h0, hab]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- The end of the `k`-th approximation. -/
noncomputable def dk (k : ℕ) : ℝ := 1 / ((k : ℝ) + 11)

lemma dk_pos (k : ℕ) : 0 < dk k := by unfold dk; positivity

lemma dk_lt (k : ℕ) : dk k < 1 / 10 := by
  unfold dk
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

lemma dk_anti {k l : ℕ} (h : k ≤ l) : dk l ≤ dk k := by
  unfold dk
  have : (k : ℝ) ≤ l := Nat.cast_le.2 h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma dk_tendsto : Tendsto dk atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 10)
  refine this.congr fun k => ?_
  simp only [Function.comp, dk]
  push_cast
  ring

lemma generic (F : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ) (S : ℝ → ℝ → Set ℝ)
    (hc : ∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), |c e| ≤ 2)
    (hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
      {p | p.2.1 ∈ Ico (5 / 4 : ℝ) 5})
    (hbd : ∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), ∀ m ∈ Ico (5 / 4 : ℝ) 5, ∀ U, |F e m U| ≤ 20000)
    (hmono : ∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), ∀ m ∈ Ico (5 / 4 : ℝ) 5, Monotone (F e m))
    (hlip : ∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), ∀ d > (0 : ℝ), ∃ K : ℝ≥0,
      ∀ m ∈ Icc (5 / 4) (5 - d), LipschitzWith K (F e m))
    (hS : ∀ e m, IsClosed (S e m))
    (hbar : ∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), ∀ d ∈ Ioo (0 : ℝ) (1 / 10), ∀ h : ℝ → ℝ,
      (∀ m ∈ Icc (5 / 4) (5 - d), HasDerivWithinAt h (F e m (h m)) (Icc (5 / 4) (5 - d)) m) →
      h (5 - d) = 5 * e / 4 + c e * d → ∀ m ∈ Icc (5 / 4) (5 - d), h m ∈ S e m) :
    ∃ g : ℝ → ℝ → ℝ,
      (∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), LipschitzOnWith 20000 (g e) (Icc (5 / 4) 5) ∧
        g e 5 = 5 * e / 4 ∧ ∀ m ∈ Ico (5 / 4 : ℝ) 5, g e m ∈ S e m ∧
          HasDerivWithinAt (g e) (F e m (g e m)) (Icc (5 / 4) 5) m) ∧
      ContinuousOn (fun e => g e (5 / 4)) (Icc (1 / 25) (1 / 2)) := by
  set I := Icc (1 / 25 : ℝ) (1 / 2) with hI
  -- continuity in m along a continuous graph, two parameters allowed
  have hcomp : ∀ (e : ℝ) (s : Set ℝ) (h : ℝ → ℝ), ContinuousOn h s → s ⊆ Ico (5 / 4) 5 →
      ContinuousOn (fun m => F e m (h m)) s := by
    intro e s h hh hs
    have : ContinuousOn (fun m => (e, m, h m)) s :=
      continuousOn_const.prodMk (continuousOn_id.prodMk hh)
    exact hcont.comp this fun m hm => hs hm
  have hIco : ∀ d > (0 : ℝ), Icc (5 / 4 : ℝ) (5 - d) ⊆ Ico (5 / 4) 5 :=
    fun d hd m hm => ⟨hm.1, by linarith [hm.2]⟩
  -- approximate solutions
  have hex : ∀ e k, ∃ h : ℝ → ℝ, e ∈ I → h (5 - dk k) = 5 * e / 4 + c e * dk k ∧
      ∀ m ∈ Icc (5 / 4) (5 - dk k),
        HasDerivWithinAt h (F e m (h m)) (Icc (5 / 4) (5 - dk k)) m := by
    intro e k
    by_cases he : e ∈ I
    · obtain ⟨K, hK⟩ := hlip e he (dk k) (dk_pos k)
      have hle : (5 / 4 : ℝ) ≤ 5 - dk k := by linarith [dk_lt k]
      obtain ⟨h, h1, h2⟩ := solve (x0 := 5 * e / 4 + c e * dk k) hle (F e) K hK
        (fun x => hcomp e _ (fun _ => x) continuousOn_const (hIco _ (dk_pos k)))
        (fun t ht x => hbd e he t (hIco _ (dk_pos k) ht) x)
      exact ⟨h, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose h hh using hex
  have hhc : ∀ e ∈ I, ∀ k, ContinuousOn (h e k) (Icc (5 / 4) (5 - dk k)) :=
    fun e he k m hm => ((hh e k he).2 m hm).continuousWithinAt
  have hhlip : ∀ e ∈ I, ∀ k, ∀ x ∈ Icc (5 / 4) (5 - dk k), ∀ y ∈ Icc (5 / 4) (5 - dk k),
      |h e k x - h e k y| ≤ 20000 * |x - y| := by
    intro e he k x hx y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 20000)
      (fun m hm => (hh e k he).2 m hm)
      (fun m hm => by
        rw [Real.norm_eq_abs]
        exact hbd e he m (hIco _ (dk_pos k) hm) _) (convex_Icc _ _) hy hx
    simpa [Real.norm_eq_abs] using this
  -- distance of an approximation to the saddle value
  have hend : ∀ e ∈ I, ∀ k, ∀ m ∈ Icc (5 / 4) (5 - dk k),
      |h e k m - 5 * e / 4| ≤ 20000 * (5 - m) := by
    intro e he k m hm
    have hd := dk_pos k
    have hle : (5 / 4 : ℝ) ≤ 5 - dk k := by linarith [dk_lt k]
    have h1 := hhlip e he k m hm _ (right_mem_Icc.2 hle)
    rw [(hh e k he).1, abs_sub_comm m, abs_of_nonneg (by linarith [hm.2] : (0 : ℝ) ≤ 5 - dk k - m)]
      at h1
    have h2 : |c e * dk k| ≤ 2 * dk k := by
      rw [abs_mul, abs_of_pos hd]
      exact mul_le_mul_of_nonneg_right (hc e he) hd.le
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩
  -- Cauchy estimate
  have hcau : ∀ e ∈ I, ∀ k l, k ≤ l → ∀ m ∈ Icc (5 / 4) (5 - dk k),
      |h e l m - h e k m| ≤ 40000 * dk k := by
    intro e he k l hkl m hm
    have hdk := dk_pos k
    have hdl := dk_pos l
    have hle := dk_anti hkl
    have hmk : m ≤ 5 - dk k := hm.2
    have hsub : Icc m (5 - dk k) ⊆ Icc (5 / 4) (5 - dk k) := Icc_subset_Icc hm.1 le_rfl
    have hsub' : Icc m (5 - dk k) ⊆ Icc (5 / 4) (5 - dk l) :=
      Icc_subset_Icc hm.1 (by linarith)
    have hcmp := compare hmk (g1 := h e l) (g2 := h e k) (r := fun _ => 0)
      (d1 := fun x => F e x (h e l x)) (d2 := fun x => F e x (h e k x))
      (fun x hx => ((hh e l he).2 x (hsub' hx)).mono hsub')
      (fun x hx => ((hh e k he).2 x (hsub hx)).mono hsub)
      continuousOn_const (fun x hx => by
        have hx' := hIco _ hdk (hsub hx)
        have hmo := hmono e he x hx'
        rw [sub_zero]
        rcases le_total (h e k x) (h e l x) with hle' | hle'
        · exact mul_nonneg (sub_nonneg.2 hle') (sub_nonneg.2 (hmo hle'))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle') (sub_nonpos.2 (hmo hle')))
    simp only [abs_zero, intervalIntegral.integral_zero, add_zero] at hcmp
    refine hcmp.trans ?_
    have h5 : 5 - dk k ∈ Icc (5 / 4) (5 - dk l) :=
      ⟨by linarith [dk_lt k], by linarith⟩
    have h1 := abs_le.1 (hend e he l _ h5)
    have h2 : |c e * dk k| ≤ 2 * dk k := by
      rw [abs_mul, abs_of_pos hdk]
      exact mul_le_mul_of_nonneg_right (hc e he) hdk.le
    have h3 := abs_le.1 h2
    rw [(hh e k he).1]
    exact abs_le.2 ⟨by linarith [h1.1, h3.2], by linarith [h1.2, h3.1]⟩
  -- eventually every point below 5 is covered
  have hcov : ∀ m < (5 : ℝ), ∀ᶠ k in atTop, m ≤ 5 - dk k := by
    intro m hm
    filter_upwards [dk_tendsto.eventually (gt_mem_nhds (sub_pos.2 hm))] with k hk
    linarith
  -- the limit
  have hlim : ∀ e ∈ I, ∀ m ∈ Ico (5 / 4 : ℝ) 5, ∃ l, Tendsto (fun k => h e k m) atTop (𝓝 l) := by
    intro e he m hm
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have h40 : Tendsto (fun k => 40000 * dk k) atTop (𝓝 0) := by
      simpa using dk_tendsto.const_mul 40000
    obtain ⟨N, hN1, hN2⟩ := ((h40.eventually (gt_mem_nhds hε)).and (hcov m hm.2)).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hcau e he N n hn m ⟨hm.1, hN2⟩) hN1
  have hex2 : ∀ e m, ∃ l, e ∈ I → m ∈ Ico (5 / 4 : ℝ) 5 →
      Tendsto (fun k => h e k m) atTop (𝓝 l) := by
    intro e m
    by_cases hp : e ∈ I ∧ m ∈ Ico (5 / 4 : ℝ) 5
    · obtain ⟨l, hl⟩ := hlim e hp.1 m hp.2
      exact ⟨l, fun _ _ => hl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose G hG using hex2
  set g : ℝ → ℝ → ℝ := fun e m => if m < 5 then G e m else 5 * e / 4 with hg
  have hgt : ∀ e ∈ I, ∀ m ∈ Ico (5 / 4 : ℝ) 5, Tendsto (fun k => h e k m) atTop (𝓝 (g e m)) := by
    intro e he m hm
    simp only [hg, if_pos hm.2]
    exact hG e m he hm
  have hg5 : ∀ e, g e 5 = 5 * e / 4 := by
    intro e
    simp [hg]
  have hgend : ∀ e ∈ I, ∀ m ∈ Icc (5 / 4 : ℝ) 5, |g e m - 5 * e / 4| ≤ 20000 * (5 - m) := by
    intro e he m hm
    rcases hm.2.lt_or_eq with h5 | h5
    · refine le_of_tendsto ((hgt e he m ⟨hm.1, h5⟩).sub_const _).abs ?_
      filter_upwards [hcov m h5] with k hk
      exact hend e he k m ⟨hm.1, hk⟩
    · subst h5
      simp [hg5]
  have hglip : ∀ e ∈ I, ∀ x ∈ Icc (5 / 4 : ℝ) 5, ∀ y ∈ Icc (5 / 4 : ℝ) 5, x ≤ y →
      |g e x - g e y| ≤ 20000 * (y - x) := by
    intro e he x hx y hy hxy
    rcases hy.2.lt_or_eq with h5 | h5
    · have hx5 : x < 5 := lt_of_le_of_lt hxy h5
      refine le_of_tendsto ((hgt e he x ⟨hx.1, hx5⟩).sub (hgt e he y ⟨hy.1, h5⟩)).abs ?_
      filter_upwards [hcov y h5] with k hk
      have := hhlip e he k x ⟨hx.1, hxy.trans hk⟩ y ⟨hy.1, hk⟩
      rwa [abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hxy)] at this
    · subst h5
      rw [hg5]
      exact hgend e he x hx
  have hgL : ∀ e ∈ I, LipschitzOnWith 20000 (g e) (Icc (5 / 4) 5) := by
    intro e he
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    push_cast
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact hglip e he x hx y hy hxy
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact hglip e he y hy x hx hxy
  have hgc : ∀ e ∈ I, ContinuousOn (g e) (Icc (5 / 4) 5) := fun e he => (hgL e he).continuousOn
  -- the differential equation
  have hgd : ∀ e ∈ I, ∀ m ∈ Ico (5 / 4 : ℝ) 5,
      HasDerivWithinAt (g e) (F e m (g e m)) (Icc (5 / 4) 5) m := by
    intro e he m hm
    set b := (m + 5) / 2 with hb
    have hmb : m < b := by rw [hb]; linarith [hm.2]
    have hb5 : b < 5 := by rw [hb]; linarith [hm.2]
    have hab : (5 / 4 : ℝ) ≤ b := hm.1.trans hmb.le
    have hsub : Icc (5 / 4) b ⊆ Ico (5 / 4 : ℝ) 5 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hb5⟩
    have hFc : ContinuousOn (fun t => F e t (g e t)) (Icc (5 / 4) b) :=
      hcomp e _ _ ((hgc e he).mono (Icc_subset_Icc le_rfl hb5.le)) hsub
    have hint : ∀ x ∈ Icc (5 / 4) b,
        g e x = g e (5 / 4) + ∫ t in (5 / 4)..x, F e t (g e t) := by
      intro x hx
      have hxs : Icc (5 / 4) x ⊆ Icc (5 / 4) b := Icc_subset_Icc le_rfl hx.2
      have h54 : (5 / 4 : ℝ) ∈ Ico (5 / 4 : ℝ) 5 := ⟨le_rfl, by norm_num⟩
      have T1 : Tendsto (fun k => ∫ t in (5 / 4)..x, F e t (h e k t)) atTop
          (𝓝 (g e x - g e (5 / 4))) := by
        refine ((hgt e he x (hsub hx)).sub (hgt e he _ h54)).congr' ?_
        filter_upwards [hcov b hb5] with k hk
        have hxk : Icc (5 / 4) x ⊆ Icc (5 / 4) (5 - dk k) := hxs.trans (Icc_subset_Icc le_rfl hk)
        symm
        apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
          ((hhc e he k).mono hxk)
        · intro t ht
          have htk : t < 5 - dk k := lt_of_lt_of_le ht.2 (hx.2.trans hk)
          have := (hh e k he).2 t (hxk (Ioo_subset_Icc_self ht))
          exact (this.hasDerivAt (Icc_mem_nhds ht.1 htk)).hasDerivWithinAt
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hx.1]
          exact hcomp e _ _ ((hhc e he k).mono hxk) (hxs.trans hsub)
      have T2 : Tendsto (fun k => ∫ t in (5 / 4)..x, F e t (h e k t)) atTop
          (𝓝 (∫ t in (5 / 4)..x, F e t (g e t))) := by
        apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 20000)
        · filter_upwards [hcov b hb5] with k hk
          have hxk : Icc (5 / 4) x ⊆ Icc (5 / 4) (5 - dk k) :=
            hxs.trans (Icc_subset_Icc le_rfl hk)
          rw [uIoc_of_le hx.1]
          exact ((hcomp e _ _ ((hhc e he k).mono hxk) (hxs.trans hsub)).mono
            Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · refine Eventually.of_forall fun k => Eventually.of_forall fun t ht => ?_
          rw [uIoc_of_le hx.1] at ht
          rw [Real.norm_eq_abs]
          exact hbd e he t (hsub (hxs (Ioc_subset_Icc_self ht))) _
        · exact intervalIntegrable_const
        · refine Eventually.of_forall fun t ht => ?_
          rw [uIoc_of_le hx.1] at ht
          have ht' := hsub (hxs (Ioc_subset_Icc_self ht))
          have hFt : Continuous (F e t) := by
            have : Continuous fun U : ℝ => (e, t, U) := by fun_prop
            exact hcont.comp_continuous this fun _ => ht'
          exact (hFt.tendsto _).comp (hgt e he t ht')
      have := tendsto_nhds_unique T1 T2
      linarith
    have hmI : m ∈ Icc (5 / 4) b := ⟨hm.1, hmb.le⟩
    have hd : HasDerivWithinAt (fun x => g e (5 / 4) + ∫ t in (5 / 4)..x, F e t (g e t))
        (F e m (g e m)) (Icc (5 / 4) b) m := by
      have hii : IntervalIntegrable (fun t => F e t (g e t)) volume (5 / 4) m := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hm.1]
        exact hFc.mono (Icc_subset_Icc le_rfl hmb.le)
      have : Fact (m ∈ Icc (5 / 4) b) := ⟨hmI⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right hii
        (hFc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc m) (hFc m hmI)).const_add _
    have hd' := hd.congr hint (hint m hmI)
    refine hd'.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hmb, fun t ht => ⟨ht.2.1, le_of_lt ht.1⟩⟩
  refine ⟨g, fun e he => ⟨hgL e he, hg5 e, fun m hm => ⟨?_, hgd e he m hm⟩⟩, ?_⟩
  · refine (hS e m).mem_of_tendsto (hgt e he m hm) ?_
    filter_upwards [hcov m hm.2] with k hk
    exact hbar e he (dk k) ⟨dk_pos k, dk_lt k⟩ (h e k) (hh e k he).2 (hh e k he).1 m ⟨hm.1, hk⟩
  -- continuity in e
  intro e0 he0
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  set b := max (4 : ℝ) (5 - ε / 160000) with hb
  have hb5 : b < 5 := max_lt (by norm_num) (by linarith)
  have hab : (5 / 4 : ℝ) ≤ b := le_trans (by norm_num) (le_max_left _ _)
  have hbε : 5 - b ≤ ε / 160000 := by
    have := le_max_right (4 : ℝ) (5 - ε / 160000)
    rw [← hb] at this
    linarith
  have hsub : Icc (5 / 4) b ⊆ Ico (5 / 4 : ℝ) 5 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hb5⟩
  have hsub5 : Icc (5 / 4) b ⊆ Icc (5 / 4 : ℝ) 5 := Icc_subset_Icc le_rfl hb5.le
  set r : ℝ → ℝ → ℝ := fun e t => F e t (g e0 t) - F e0 t (g e0 t) with hr
  have hrc : ∀ e, ContinuousOn (r e) (Icc (5 / 4) b) := fun e =>
    (hcomp e _ _ ((hgc e0 he0).mono hsub5) hsub).sub
      (hcomp e0 _ _ ((hgc e0 he0).mono hsub5) hsub)
  have hrt : Tendsto (fun e => ∫ t in (5 / 4)..b, |r e t|) (𝓝[I] e0)
      (𝓝 (∫ _ in (5 / 4)..b, (0 : ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 40000)
    · refine Eventually.of_forall fun e => ?_
      rw [uIoc_of_le hab]
      exact ((hrc e).abs.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with e he
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hab] at ht
      have ht' := hsub (Ioc_subset_Icc_self ht)
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_le.1 (hbd e he t ht' (g e0 t))
      have h2 := abs_le.1 (hbd e0 he0 t ht' (g e0 t))
      exact abs_le.2 ⟨by simp only [hr]; linarith [h1.1, h2.2],
        by simp only [hr]; linarith [h1.2, h2.1]⟩
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hab] at ht
      have ht' := hsub (Ioc_subset_Icc_self ht)
      have hFe : Continuous fun e => F e t (g e0 t) := by
        have : Continuous fun e : ℝ => (e, t, g e0 t) := by fun_prop
        exact hcont.comp_continuous this fun _ => ht'
      have := ((hFe.tendsto e0).sub_const (F e0 t (g e0 t))).abs
      rw [sub_self, abs_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_zero] at hrt
  have he54 : ∀ᶠ e in 𝓝[I] e0, |e - e0| < ε / 8 := by
    have : ∀ᶠ e in 𝓝 e0, |e - e0| < ε / 8 := by
      have := Metric.ball_mem_nhds e0 (show 0 < ε / 8 by positivity)
      filter_upwards [this] with e he
      rwa [Metric.mem_ball, Real.dist_eq] at he
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hrt.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    he54] with e he hint hee
  have hcmp := compare hab (g1 := g e) (g2 := g e0) (r := r e)
    (d1 := fun x => F e x (g e x)) (d2 := fun x => F e0 x (g e0 x))
    (fun x hx => (hgd e he x (hsub hx)).mono hsub5)
    (fun x hx => (hgd e0 he0 x (hsub hx)).mono hsub5)
    (hrc e) (fun x hx => by
      have hmo := hmono e he x (hsub hx)
      have : F e x (g e x) - F e0 x (g e0 x) - r e x = F e x (g e x) - F e x (g e0 x) := by
        simp only [hr]
        ring
      rw [this]
      rcases le_total (g e0 x) (g e x) with hle' | hle'
      · exact mul_nonneg (sub_nonneg.2 hle') (sub_nonneg.2 (hmo hle'))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle') (sub_nonpos.2 (hmo hle')))
  rw [Real.dist_eq]
  have hbI : b ∈ Icc (5 / 4 : ℝ) 5 := ⟨hab, hb5.le⟩
  have h1 := abs_le.1 (hgend e he b hbI)
  have h2 := abs_le.1 (hgend e0 he0 b hbI)
  have h3 := abs_lt.1 hee
  have h4 : |g e b - g e0 b| ≤ 40000 * (5 - b) + 5 / 4 * (ε / 8) :=
    abs_le.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩
  linarith

end Homoclinic.B

end

section

/-! Lemmas 2 and 3: the unstable and stable branches. -/

open Set Filter
open scoped Topology NNReal

namespace Homoclinic.B

/-- Facts (P1), (P3) on the nullcline. -/
lemma P_facts {e m : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (hm : 5 / 4 ≤ m) (hm' : m ≤ 5) :
    5 * e / 4 + e * (5 - m) ≤ P e m ∧ P e m < 3 ∧ 0 < P e m := by
  obtain ⟨h1, h2⟩ := he
  have hn : 0 ≤ 5 - m := by linarith
  have key : P e m - (5 * e / 4 + e * (5 - m)) = (5 - m) * (3 / 5 - 4 * (5 - m) / 25) := by
    unfold P; ring
  have hk : 0 ≤ (5 - m) * (3 / 5 - 4 * (5 - m) / 25) := mul_nonneg hn (by linarith)
  have hP1 : 5 * e / 4 + e * (5 - m) ≤ P e m := by linarith
  refine ⟨hP1, ?_, ?_⟩
  · have : P e m = 25 * e / 4 - 1 + (1 - e) * m - 4 / 25 * m ^ 2 := rfl
    nlinarith [sq_nonneg (m - 25 / 8 * (1 - e)), mul_le_mul_of_nonneg_left h2 hn]
  · have : 0 ≤ e * (5 - m) := mul_nonneg (by linarith) hn
    linarith

lemma continuous_P : Continuous fun p : ℝ × ℝ => P p.1 p.2 := by
  unfold P; fun_prop

/-- Right side of the unstable branch. -/
noncomputable def Fg (e m U : ℝ) : ℝ :=
  -(4 / 25 * (m - 5 / 4) * (5 - m) * max U (P e m + (5 - m) / 10000)) /
    (m * (max U (P e m + (5 - m) / 10000) - P e m))

/-- Right side of the stable branch. -/
noncomputable def Fs (e m U : ℝ) : ℝ :=
  4 / 25 * (m - 5 / 4) * (5 - m) * min U (P e m - (5 - m) / 10000) /
    (m * (P e m - min U (P e m - (5 - m) / 10000)))

lemma Fg_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => Fg p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ico (5 / 4 : ℝ) 5} := by
  have hP : Continuous fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 :=
    continuous_P.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  unfold Fg
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) ?_
  rintro ⟨e, m, U⟩ ⟨h1, h2⟩
  have := le_max_right U (P e m + (5 - m) / 10000)
  exact (mul_pos (by linarith) (by linarith)).ne'

lemma Fs_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => Fs p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ico (5 / 4 : ℝ) 5} := by
  have hP : Continuous fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 :=
    continuous_P.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  unfold Fs
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) ?_
  rintro ⟨e, m, U⟩ ⟨h1, h2⟩
  have := min_le_right U (P e m - (5 - m) / 10000)
  exact (mul_pos (by linarith) (by linarith)).ne'

/-- Common shape of the two right sides, with `d` the distance to the nullcline. -/
lemma Fg_eq (e m U : ℝ) : Fg e m U =
    -(4 / 25 * ((m - 5 / 4) / m) * (5 - m) *
      (max U (P e m + (5 - m) / 10000) / (max U (P e m + (5 - m) / 10000) - P e m))) := by
  unfold Fg
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma Fs_eq (e m U : ℝ) : Fs e m U =
    4 / 25 * ((m - 5 / 4) / m) * (5 - m) *
      (min U (P e m - (5 - m) / 10000) / (P e m - min U (P e m - (5 - m) / 10000))) := by
  unfold Fs
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma coef {m : ℝ} (hm : 5 / 4 ≤ m) : 0 ≤ (m - 5 / 4) / m ∧ (m - 5 / 4) / m ≤ 1 := by
  have h0 : 0 < m := by linarith
  refine ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩

lemma Fg_bound {e m : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (hm : m ∈ Ico (5 / 4 : ℝ) 5)
    (U : ℝ) : |Fg e m U| ≤ 20000 := by
  obtain ⟨_, hP3, hP0⟩ := P_facts he hm.1 hm.2.le
  have hn : 0 < 5 - m := by linarith [hm.2]
  rw [Fg_eq, abs_neg]
  set V := max U (P e m + (5 - m) / 10000) with hV
  have hVP : (5 - m) / 10000 ≤ V - P e m := by
    have := le_max_right U (P e m + (5 - m) / 10000)
    rw [← hV] at this
    linarith
  have hd : 0 < V - P e m := lt_of_lt_of_le (by positivity) hVP
  have hV0 : 0 < V := by linarith
  have h1 : (5 - m) * (V / (V - P e m)) ≤ 30004 := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    have h2 : (5 - m) * P e m ≤ 30000 * (V - P e m) := by
      nlinarith [mul_le_mul_of_nonneg_left hP3.le hn.le]
    nlinarith [mul_le_mul_of_nonneg_right (show 5 - m ≤ 4 by linarith [hm.1]) hd.le]
  have h0 : 0 ≤ (5 - m) * (V / (V - P e m)) := mul_nonneg hn.le (div_nonneg hV0.le hd.le)
  obtain ⟨c0, c1⟩ := coef hm.1
  have h3 : 4 / 25 * ((m - 5 / 4) / m) * (5 - m) * (V / (V - P e m))
      = 4 / 25 * ((m - 5 / 4) / m) * ((5 - m) * (V / (V - P e m))) := by ring
  rw [h3, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) c0) h0)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left c1 (by norm_num : (0 : ℝ) ≤ 4 / 25)) h1 h0
    (by norm_num)).trans (by norm_num)

lemma Fs_bound {e m : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (hm : m ∈ Ico (5 / 4 : ℝ) 5)
    (U : ℝ) : |Fs e m U| ≤ 20000 := by
  obtain ⟨_, hP3, hP0⟩ := P_facts he hm.1 hm.2.le
  have hn : 0 < 5 - m := by linarith [hm.2]
  rw [Fs_eq]
  set V := min U (P e m - (5 - m) / 10000) with hV
  have hVP : (5 - m) / 10000 ≤ P e m - V := by
    have := min_le_right U (P e m - (5 - m) / 10000)
    rw [← hV] at this
    linarith
  have hd : 0 < P e m - V := lt_of_lt_of_le (by positivity) hVP
  have h1 : (5 - m) * (V / (P e m - V)) ≤ 30004 := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    have h2 : (5 - m) * P e m ≤ 30000 * (P e m - V) := by
      nlinarith [mul_le_mul_of_nonneg_left hP3.le hn.le]
    nlinarith [mul_nonneg hn.le hd.le]
  have h0 : -30004 ≤ (5 - m) * (V / (P e m - V)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd]
    nlinarith [mul_nonneg hn.le hP0.le,
      mul_le_mul_of_nonneg_right (show 5 - m ≤ 4 by linarith [hm.1]) hd.le]
  obtain ⟨c0, c1⟩ := coef hm.1
  have h3 : 4 / 25 * ((m - 5 / 4) / m) * (5 - m) * (V / (P e m - V))
      = 4 / 25 * ((m - 5 / 4) / m) * ((5 - m) * (V / (P e m - V))) := by ring
  rw [h3, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) c0)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left c1 (by norm_num : (0 : ℝ) ≤ 4 / 25))
    (abs_le.2 ⟨h0, h1⟩) (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma Fg_mono {e m : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (hm : m ∈ Ico (5 / 4 : ℝ) 5) :
    Monotone (Fg e m) := by
  obtain ⟨_, _, hP0⟩ := P_facts he hm.1 hm.2.le
  have hn : 0 < 5 - m := by linarith [hm.2]
  intro U1 U2 h
  rw [Fg_eq, Fg_eq, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) (coef hm.1).1) hn.le)
  set c := P e m + (5 - m) / 10000 with hc
  have hV : max U1 c ≤ max U2 c := max_le_max h le_rfl
  have h1 : 0 < max U1 c - P e m := by
    have := le_max_right U1 c
    linarith
  have h2 : 0 < max U2 c - P e m := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [mul_le_mul_of_nonneg_left hV hP0.le]

lemma Fs_mono {e m : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (hm : m ∈ Ico (5 / 4 : ℝ) 5) :
    Monotone (Fs e m) := by
  obtain ⟨_, _, hP0⟩ := P_facts he hm.1 hm.2.le
  have hn : 0 < 5 - m := by linarith [hm.2]
  intro U1 U2 h
  rw [Fs_eq, Fs_eq]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) (coef hm.1).1) hn.le)
  set c := P e m - (5 - m) / 10000 with hc
  have hV : min U1 c ≤ min U2 c := min_le_min h le_rfl
  have h2 : 0 < P e m - min U2 c := by
    have := min_le_right U2 c
    linarith
  have h1 : 0 < P e m - min U1 c := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_le_mul_of_nonneg_left hV hP0.le]

/-- Lipschitz estimate common to both branches. -/
lemma lip_aux {p n c d1 d2 δ x : ℝ} (hp : 0 ≤ p) (hp3 : p ≤ 3) (_hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hδ : 0 < δ) (hn : δ ≤ n) (h1 : n / 10000 ≤ d1) (h2 : n / 10000 ≤ d2) (hx : 0 ≤ x) :
    4 / 25 * c * n * (p * x / (d1 * d2)) ≤ 100000000 / δ * x := by
  have hn0 : 0 < n := lt_of_lt_of_le hδ hn
  have hd : n / 10000 * (n / 10000) ≤ d1 * d2 :=
    mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have h3 : p * x / (d1 * d2) ≤ 3 * x / (n / 10000 * (n / 10000)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hp3 hx) (by positivity) hd
  have h4 : 4 / 25 * c * n ≤ 4 / 25 * 1 * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by norm_num)) hn0.le
  have h5 : 0 ≤ p * x / (d1 * d2) :=
    div_nonneg (mul_nonneg hp hx) (le_trans (by positivity) hd)
  refine (mul_le_mul h4 h3 h5 (by positivity)).trans ?_
  have h6 : 4 / 25 * 1 * n * (3 * x / (n / 10000 * (n / 10000))) = 48000000 * x / n := by
    field_simp
    ring
  rw [h6, div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (by linarith) hδ hn

lemma Fg_lip {e : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ≥0, ∀ m ∈ Icc (5 / 4) (5 - δ), LipschitzWith K (Fg e m) := by
  refine ⟨Real.toNNReal (100000000 / δ), fun m hm => ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro U1 U2
  have hm5 : m ≤ 5 := by linarith [hm.2]
  obtain ⟨_, hP3, hP0⟩ := P_facts he hm.1 hm5
  have hn : δ ≤ 5 - m := by linarith [hm.2]
  have hn0 : 0 < 5 - m := lt_of_lt_of_le hδ hn
  obtain ⟨c0, c1⟩ := coef hm.1
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, Fg_eq, Fg_eq]
  set c := P e m + (5 - m) / 10000 with hc
  have hV : |max U1 c - max U2 c| ≤ |U1 - U2| := abs_max_sub_max_le_abs _ _ _
  have h1 : (5 - m) / 10000 ≤ max U1 c - P e m := by
    have := le_max_right U1 c
    linarith
  have h2 : (5 - m) / 10000 ≤ max U2 c - P e m := by
    have := le_max_right U2 c
    linarith
  have d1 : 0 < max U1 c - P e m := lt_of_lt_of_le (by positivity) h1
  have d2 : 0 < max U2 c - P e m := lt_of_lt_of_le (by positivity) h2
  set k := 4 / 25 * ((m - 5 / 4) / m) * (5 - m) with hk
  have hk0 : 0 ≤ k := mul_nonneg (mul_nonneg (by norm_num) c0) hn0.le
  have e1 : -(k * (max U1 c / (max U1 c - P e m))) - -(k * (max U2 c / (max U2 c - P e m)))
      = k * (P e m * (max U1 c - max U2 c) / ((max U1 c - P e m) * (max U2 c - P e m))) := by
    have n1 := d1.ne'
    have n2 := d2.ne'
    field_simp
    ring
  rw [e1, abs_mul, abs_of_nonneg hk0, abs_div, abs_mul, abs_of_nonneg hP0.le,
    abs_of_pos (mul_pos d1 d2)]
  have h3 : P e m * |max U1 c - max U2 c| / ((max U1 c - P e m) * (max U2 c - P e m))
      ≤ P e m * |U1 - U2| / ((max U1 c - P e m) * (max U2 c - P e m)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV hP0.le) (mul_pos d1 d2).le
  refine (mul_le_mul_of_nonneg_left h3 hk0).trans ?_
  exact lip_aux hP0.le hP3.le c0 c1 hδ hn h1 h2 (abs_nonneg _)

lemma Fs_lip {e : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ≥0, ∀ m ∈ Icc (5 / 4) (5 - δ), LipschitzWith K (Fs e m) := by
  refine ⟨Real.toNNReal (100000000 / δ), fun m hm => ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro U1 U2
  have hm5 : m ≤ 5 := by linarith [hm.2]
  obtain ⟨_, hP3, hP0⟩ := P_facts he hm.1 hm5
  have hn : δ ≤ 5 - m := by linarith [hm.2]
  have hn0 : 0 < 5 - m := lt_of_lt_of_le hδ hn
  obtain ⟨c0, c1⟩ := coef hm.1
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, Fs_eq, Fs_eq]
  set c := P e m - (5 - m) / 10000 with hc
  have hV : |min U1 c - min U2 c| ≤ |U1 - U2| := by
    simpa using abs_min_sub_min_le_max U1 c U2 c
  have h1 : (5 - m) / 10000 ≤ P e m - min U1 c := by
    have := min_le_right U1 c
    linarith
  have h2 : (5 - m) / 10000 ≤ P e m - min U2 c := by
    have := min_le_right U2 c
    linarith
  have d1 : 0 < P e m - min U1 c := lt_of_lt_of_le (by positivity) h1
  have d2 : 0 < P e m - min U2 c := lt_of_lt_of_le (by positivity) h2
  set k := 4 / 25 * ((m - 5 / 4) / m) * (5 - m) with hk
  have hk0 : 0 ≤ k := mul_nonneg (mul_nonneg (by norm_num) c0) hn0.le
  have e1 : k * (min U1 c / (P e m - min U1 c)) - k * (min U2 c / (P e m - min U2 c))
      = k * (P e m * (min U1 c - min U2 c) / ((P e m - min U1 c) * (P e m - min U2 c))) := by
    have n1 := d1.ne'
    have n2 := d2.ne'
    field_simp
    ring
  rw [e1, abs_mul, abs_of_nonneg hk0, abs_div, abs_mul, abs_of_nonneg hP0.le,
    abs_of_pos (mul_pos d1 d2)]
  have h3 : P e m * |min U1 c - min U2 c| / ((P e m - min U1 c) * (P e m - min U2 c))
      ≤ P e m * |U1 - U2| / ((P e m - min U1 c) * (P e m - min U2 c)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV hP0.le) (mul_pos d1 d2).le
  refine (mul_le_mul_of_nonneg_left h3 hk0).trans ?_
  exact lip_aux hP0.le hP3.le c0 c1 hδ hn h1 h2 (abs_nonneg _)

lemma Fg_eq_F (e m U : ℝ) (h : P e m + (5 - m) / 10000 ≤ U) : Fg e m U = F e m U := by
  have : -U * Q m = 4 / 25 * (m - 5 / 4) * (5 - m) * U := by unfold Q; ring
  unfold Fg F
  rw [max_eq_left h, this, neg_div, ← div_neg]
  congr 1
  ring

lemma Fs_eq_F (e m U : ℝ) (h : U ≤ P e m - (5 - m) / 10000) : Fs e m U = F e m U := by
  have : -U * Q m = 4 / 25 * (m - 5 / 4) * (5 - m) * U := by unfold Q; ring
  unfold Fs F
  rw [min_eq_left h, this]

/-- The barrier argument for the unstable branch. -/
lemma unstable_barrier {e : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1 / 10)) {h : ℝ → ℝ}
    (hh : ∀ m ∈ Icc (5 / 4) (5 - d), HasDerivWithinAt h (Fg e m (h m)) (Icc (5 / 4) (5 - d)) m)
    (hend : h (5 - d) = 5 * e / 4 + (3 / 5 + 11 * e / 10) * d) :
    ∀ m ∈ Icc (5 / 4) (5 - d), P e m + (5 - m) / 10000 ≤ h m := by
  have he1 := he.1
  have he2 := he.2
  have hd1 := hd.1
  have hd2 := hd.2
  set k := 3 / 5 + 11 * e / 10 with hk
  -- right part
  have hR : ∀ m ∈ Icc (49 / 10 : ℝ) (5 - d), 5 * e / 4 + k * (5 - m) ≤ h m := by
    have hsub : Icc (49 / 10 : ℝ) (5 - d) ⊆ Icc (5 / 4) (5 - d) :=
      Icc_subset_Icc (by norm_num) le_rfl
    have := barrier (a := 49 / 10) (b := 5 - d) (w := fun m => h m - (5 * e / 4 + k * (5 - m)))
      (w' := fun m => Fg e m (h m) - k * (-1))
      (fun m hm => ((hh m (hsub hm)).mono hsub).sub
        ((((hasDerivWithinAt_id m _).const_sub 5).const_mul k).const_add (5 * e / 4)))
      (by rw [hend]; exact le_of_eq (by ring))
      (fun m hm hw => by
        have hm5 : m < 5 := by linarith [hm.2]
        have hm54 : (5 / 4 : ℝ) ≤ m := le_trans (by norm_num) hm.1
        have hn : 0 < 5 - m := by linarith
        have hm0 : 0 < m := by linarith
        set L := 5 * e / 4 + k * (5 - m) with hL
        have hLP : L - P e m = (5 - m) * (e / 10 + 4 * (5 - m) / 25) := by
          rw [hL, hk]; unfold P; ring
        have hLP' : (5 - m) / 10000 ≤ L - P e m := by
          rw [hLP, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (by linarith) hn.le
        have h1 : Fg e m (h m) ≤ Fg e m L :=
          Fg_mono he ⟨hm54, hm5⟩ (by linarith)
        have h2 : Fg e m L ≤ -k := by
          have hq : 0 < m * (e / 10 + 4 * (5 - m) / 25) := mul_pos hm0 (by linarith)
          have h3 : k * (m * (e / 10 + 4 * (5 - m) / 25)) ≤ 4 / 25 * (m - 5 / 4) * L := by
            have := barrier_g_right e (5 - m) he1 he2 hn.le (by linarith [hm.1])
            rw [show 5 - (5 - m) = m by ring, show 15 / 4 - (5 - m) = m - 5 / 4 by ring,
              ← hk, ← hL, mul_assoc] at this
            exact this
          rw [Fg_eq_F e m L (by linarith)]
          have h4 : F e m L = -(4 / 25 * (m - 5 / 4) * L / (m * (e / 10 + 4 * (5 - m) / 25))) := by
            have hPm : P e m - L = -((5 - m) * (e / 10 + 4 * (5 - m) / 25)) := by linarith
            have hQ : -L * Q m = (5 - m) * (4 / 25 * (m - 5 / 4) * L) := by unfold Q; ring
            unfold F
            rw [hPm, hQ, mul_neg, div_neg, mul_left_comm m,
              mul_div_mul_left _ _ hn.ne']
          rw [h4, neg_le_neg_iff, le_div_iff₀ hq]
          exact h3
        linarith)
    intro m hm
    have h5 := this m hm
    linarith
  -- left part
  have hL : ∀ m ∈ Icc (5 / 4 : ℝ) (49 / 10), P e m + 1 / 2000 ≤ h m := by
    have hsub : Icc (5 / 4 : ℝ) (49 / 10) ⊆ Icc (5 / 4) (5 - d) :=
      Icc_subset_Icc le_rfl (by linarith)
    have hPd : ∀ m : ℝ, HasDerivAt (P e) (1 - e - 8 / 25 * m) m := by
      intro m
      have := ((((hasDerivAt_id m).const_mul (1 - e)).const_add (25 * e / 4 - 1)).sub
        ((hasDerivAt_pow 2 m).const_mul (4 / 25)))
      refine this.congr_deriv ?_
      push_cast
      ring
    have := barrier (a := 5 / 4) (b := 49 / 10) (w := fun m => h m - (P e m + 1 / 2000))
      (w' := fun m => Fg e m (h m) - (1 - e - 8 / 25 * m))
      (fun m hm => ((hh m (hsub hm)).mono hsub).sub
        (((hPd m).add_const (1 / 2000)).hasDerivWithinAt))
      (by
        have h6 := hR (49 / 10) ⟨le_rfl, by linarith⟩
        have : P e (49 / 10) + 1 / 2000 ≤ 5 * e / 4 + k * (5 - 49 / 10) := by
          rw [hk]; unfold P; linarith
        linarith)
      (fun m hm hw => by
        have hm5 : m < 5 := by linarith [hm.2]
        have hn : 0 < 5 - m := by linarith
        have hm0 : 0 < m := by linarith [hm.1]
        obtain ⟨hP1, _, hP0⟩ := P_facts he hm.1 hm5.le
        have hκ : (5 - m) / 10000 ≤ 1 / 2000 := by linarith [hm.1]
        set p := P e m with hp
        have h1 : Fg e m (h m) ≤ Fg e m (p + 1 / 2000) :=
          Fg_mono he ⟨hm.1, hm5⟩ (by linarith)
        have h2 : Fg e m (p + 1 / 2000) =
            -(4 / 25 * (m - 5 / 4) * (5 - m) * (p + 1 / 2000) / (m * (1 / 2000))) := by
          unfold Fg
          rw [← hp, max_eq_left (by linarith), neg_div]
          congr 3
          ring
        have h3 : Fg e m (p + 1 / 2000) ≤ 1 - e - 8 / 25 * m := by
          rw [h2]
          rcases le_total 0 (1 - e - 8 / 25 * m) with h4 | h4
          · have : 0 ≤ 4 / 25 * (m - 5 / 4) * (5 - m) * (p + 1 / 2000) / (m * (1 / 2000)) := by
              have : 0 ≤ m - 5 / 4 := by linarith [hm.1]
              apply div_nonneg
              · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) this) hn.le)
                  (by linarith)
              · positivity
            linarith
          · have h5 := barrier_g_left e m p he1 hm.1 hm.2 (by
              have : 0 ≤ e * (5 - m) := mul_nonneg (by linarith) hn.le
              linarith)
            have : -(1 - e - 8 / 25 * m) ≤ 8 / 25 * (m - 5 / 4) := by linarith
            linarith
        linarith)
    intro m hm
    have h5 := this m hm
    linarith
  intro m hm
  have hn : 0 ≤ 5 - m := by linarith [hm.2]
  rcases le_total m (49 / 10) with h1 | h1
  · have := hL m ⟨hm.1, h1⟩
    linarith [hm.1]
  · have h2 := hR m ⟨h1, hm.2⟩
    have h3 : 5 * e / 4 + k * (5 - m) - P e m = (5 - m) * (e / 10 + 4 * (5 - m) / 25) := by
      rw [hk]; unfold P; ring
    have h4 : (5 - m) * (1 / 10000) ≤ (5 - m) * (e / 10 + 4 * (5 - m) / 25) :=
      mul_le_mul_of_nonneg_left (by linarith) hn
    linarith

/-- The barrier argument for the stable branch. -/
lemma stable_barrier {e : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1 / 10)) {h : ℝ → ℝ}
    (hh : ∀ m ∈ Icc (5 / 4) (5 - d), HasDerivWithinAt h (Fs e m (h m)) (Icc (5 / 4) (5 - d)) m)
    (hend : h (5 - d) = 5 * e / 4 + (-(e / 10)) * d) :
    ∀ m ∈ Icc (5 / 4) (5 - d), e * Real.exp (-18000) ≤ h m ∧ h m ≤ 5 * e / 4 ∧
      h m ≤ P e m - (5 - m) / 10000 := by
  have he1 := he.1
  have he2 := he.2
  have he0 : 0 < e := by linarith
  have hd1 := hd.1
  have hd2 := hd.2
  have hab : (5 / 4 : ℝ) ≤ 5 - d := by linarith
  have hIco : ∀ m ∈ Icc (5 / 4 : ℝ) (5 - d), m ∈ Ico (5 / 4 : ℝ) 5 :=
    fun m hm => ⟨hm.1, by linarith [hm.2]⟩
  have hed : e * d ≤ e * (1 / 10) := mul_le_mul_of_nonneg_left hd2.le he0.le
  have hed0 : 0 ≤ e * d := mul_nonneg he0.le hd1.le
  have hend0 : e ≤ h (5 - d) := by rw [hend]; linarith
  have hcont : ContinuousOn h (Icc (5 / 4) (5 - d)) := fun m hm => (hh m hm).continuousWithinAt
  -- positivity
  have hpos : ∀ m ∈ Icc (5 / 4) (5 - d), 0 ≤ h m := by
    apply barrier hh (by linarith)
    intro m hm hw
    have hm' := hIco m hm
    obtain ⟨_, _, hP0⟩ := P_facts he hm'.1 hm'.2.le
    have hn : 0 ≤ 5 - m := by linarith [hm'.2]
    rw [Fs_eq]
    set V := min (h m) (P e m - (5 - m) / 10000) with hV
    have hV0 : V ≤ 0 := le_trans (min_le_left _ _) hw
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (coef hm'.1).1) hn)
      (div_nonpos_of_nonpos_of_nonneg hV0 (by linarith))
  have hF0 : ∀ m ∈ Icc (5 / 4) (5 - d), 0 ≤ Fs e m (h m) := by
    intro m hm
    have hm' := hIco m hm
    obtain ⟨hP1, _, hP0⟩ := P_facts he hm'.1 hm'.2.le
    have hn : 0 ≤ 5 - m := by linarith [hm'.2]
    have hen : (5 - m) / 10000 ≤ P e m := by
      have : 0 ≤ (e - 1 / 25) * (5 - m) := mul_nonneg (by linarith) hn
      linarith
    rw [Fs_eq]
    set V := min (h m) (P e m - (5 - m) / 10000) with hV
    have hV0 : 0 ≤ V := le_min (hpos m hm) (by linarith)
    have hVP : V ≤ P e m - (5 - m) / 10000 := min_le_right _ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (coef hm'.1).1) hn)
      (div_nonneg hV0 (by linarith))
  have hmono : MonotoneOn h (Icc (5 / 4) (5 - d)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
      (f' := fun m => Fs e m (h m))
    · intro m hm
      exact (hh m (interior_subset hm)).mono interior_subset
    · intro m hm
      exact hF0 m (interior_subset hm)
  have htop : ∀ m ∈ Icc (5 / 4) (5 - d), h m ≤ 5 * e / 4 := by
    intro m hm
    have h1 := hmono hm (right_mem_Icc.2 hab) hm.2
    rw [hend] at h1
    linarith
  -- upper barrier near the saddle
  have hMP : ∀ m ∈ Icc (49 / 10 : ℝ) 5,
      (5 - m) / 10000 ≤ P e m - (5 * e / 4 - e / 10 * (5 - m)) := by
    intro m hm
    have hn : 0 ≤ 5 - m := by linarith [hm.2]
    have h3 : P e m - (5 * e / 4 - e / 10 * (5 - m))
        = (5 - m) * (3 / 5 + 11 * e / 10 - 4 * (5 - m) / 25) := by unfold P; ring
    rw [h3, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [hm.1]) hn
  have hR : ∀ m ∈ Icc (49 / 10 : ℝ) (5 - d), h m ≤ 5 * e / 4 - e / 10 * (5 - m) := by
    have hsub : Icc (49 / 10 : ℝ) (5 - d) ⊆ Icc (5 / 4) (5 - d) :=
      Icc_subset_Icc (by norm_num) le_rfl
    have := barrier (a := 49 / 10) (b := 5 - d)
      (w := fun m => (5 * e / 4 - e / 10 * (5 - m)) - h m)
      (w' := fun m => -(e / 10 * (-1)) - Fs e m (h m))
      (fun m hm => ((((hasDerivWithinAt_id m _).const_sub 5).const_mul (e / 10)).const_sub
        (5 * e / 4)).sub ((hh m (hsub hm)).mono hsub))
      (by rw [hend]; exact le_of_eq (by ring))
      (fun m hm hw => by
        have hm' := hIco m (hsub hm)
        have hn : 0 < 5 - m := by linarith [hm'.2]
        have hm0 : 0 < m := by linarith [hm'.1]
        set M := 5 * e / 4 - e / 10 * (5 - m) with hM
        have hMP' := hMP m ⟨hm.1, hm'.2.le⟩
        rw [← hM] at hMP'
        have h1 : Fs e m M ≤ Fs e m (h m) := Fs_mono he hm' (by linarith)
        have h2 : e / 10 ≤ Fs e m M := by
          set q := 3 / 5 + 11 * e / 10 - 4 * (5 - m) / 25 with hq
          have hPM : P e m - M = (5 - m) * q := by rw [hM, hq]; unfold P; ring
          have hq0 : 0 < q := by rw [hq]; linarith [hm.1]
          have h3 : e / 10 * (m * q) ≤ 4 / 25 * (m - 5 / 4) * M := by
            have := barrier_s_right e (5 - m) he1 he2 hn.le (by linarith [hm.1])
            rw [show 5 - (5 - m) = m by ring, show 15 / 4 - (5 - m) = m - 5 / 4 by ring,
              ← hq] at this
            have h4 := mul_le_mul_of_nonneg_left this he0.le
            have h5 : M = e * (5 / 4 - (5 - m) / 10) := by rw [hM]; ring
            rw [h5]
            linarith
          have h6 : Fs e m M = 4 / 25 * (m - 5 / 4) * M / (m * q) := by
            unfold Fs
            rw [min_eq_left (by linarith), hPM]
            have : 4 / 25 * (m - 5 / 4) * (5 - m) * M = (5 - m) * (4 / 25 * (m - 5 / 4) * M) := by
              ring
            rw [this, mul_left_comm m, mul_div_mul_left _ _ hn.ne']
          rw [h6, le_div_iff₀ (mul_pos hm0 hq0)]
          exact h3
        linarith)
    intro m hm
    have h5 := this m hm
    linarith
  have hgap : ∀ m ∈ Icc (5 / 4) (5 - d), h m ≤ P e m - (5 - m) / 10000 := by
    intro m hm
    have hm' := hIco m hm
    rcases le_total (49 / 10) m with h1 | h1
    · have h2 := hR m ⟨h1, hm.2⟩
      have h3 := hMP m ⟨h1, hm'.2.le⟩
      linarith
    · have hb : (49 / 10 : ℝ) ∈ Icc (5 / 4) (5 - d) := ⟨by norm_num, by linarith⟩
      have h2 := hmono hm hb h1
      have h3 := hR (49 / 10) ⟨le_rfl, hb.2⟩
      obtain ⟨hP1, _, _⟩ := P_facts he hm'.1 hm'.2.le
      have h4 : 0 ≤ e * (5 - m) := mul_nonneg he0.le (by linarith [hm'.2])
      linarith [hm.1]
  -- lower bound
  have hlow : ∀ m ∈ Icc (5 / 4) (5 - d), e * Real.exp (-18000) ≤ h m := by
    intro m hm
    have hanti : AntitoneOn (fun x => h x * Real.exp (-(4800 * x))) (Icc (5 / 4) (5 - d)) := by
      have hder : ∀ x ∈ Icc (5 / 4) (5 - d),
          HasDerivWithinAt (fun x => h x * Real.exp (-(4800 * x)))
            (Fs e x (h x) * Real.exp (-(4800 * x)) +
              h x * (Real.exp (-(4800 * x)) * -(4800 * 1))) (Icc (5 / 4) (5 - d)) x :=
        fun x hx => (hh x hx).mul (((hasDerivWithinAt_id x _).const_mul 4800).neg).exp
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun x hx => (hder x hx).continuousWithinAt)
        (f' := fun x => Fs e x (h x) * Real.exp (-(4800 * x)) +
          h x * (Real.exp (-(4800 * x)) * -(4800 * 1)))
      · intro x hx
        exact (hder x (interior_subset hx)).mono interior_subset
      · intro x hx
        have hx' := interior_subset hx
        have hxI := hIco x hx'
        have hn : 0 < 5 - x := by linarith [hxI.2]
        have hgx := hgap x hx'
        have hF : Fs e x (h x) ≤ 4800 * h x := by
          rw [Fs_eq, min_eq_left hgx]
          have hden : (5 - x) / 10000 ≤ P e x - h x := by linarith
          have hd0 : 0 < P e x - h x := lt_of_lt_of_le (by positivity) hden
          have h1 : (5 - x) * (h x / (P e x - h x)) ≤ 10000 * h x := by
            rw [← mul_div_assoc, div_le_iff₀ hd0]
            have := mul_le_mul_of_nonneg_left hden
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000) (hpos x hx'))
            linarith
          have h0 : 0 ≤ (5 - x) * (h x / (P e x - h x)) :=
            mul_nonneg hn.le (div_nonneg (hpos x hx') hd0.le)
          obtain ⟨c0, c1⟩ := coef hxI.1
          have h2 : 4 / 25 * ((x - 5 / 4) / x) * ((5 - x) * (h x / (P e x - h x)))
              ≤ 4 / 25 * 1 * (10000 * h x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left c1 (by norm_num)) h1 h0 (by norm_num)
          have h3 := hpos x hx'
          linarith
        have h4 := mul_le_mul_of_nonneg_right hF (Real.exp_pos (-(4800 * x))).le
        linarith
    have h1 := hanti hm (right_mem_Icc.2 hab) hm.2
    have h2 : h (5 - d) * Real.exp (-18000) ≤ h m := by
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (4800 * m)).le
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one] at h3
      refine le_trans ?_ h3
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hm.1]))
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hend0 (Real.exp_pos _).le) h2
  exact fun m hm => ⟨hlow m hm, htop m hm, hgap m hm⟩

end Homoclinic.B

namespace Homoclinic

open B

/-- Lemma 2: the unstable branch exists and its value at `5/4` depends continuously on `e`. -/
lemma exists_unstable :
    ∃ g : ℝ → ℝ → ℝ, (∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), IsUnstable e (g e)) ∧
      ContinuousOn (fun e => g e (5 / 4)) (Icc (1 / 25) (1 / 2)) := by
  obtain ⟨g, hg, hgc⟩ := generic Fg (fun e => 3 / 5 + 11 * e / 10)
    (fun e m => Ici (P e m + (5 - m) / 10000))
    (fun e he => by
      have h1 := he.1
      have h2 := he.2
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    Fg_cont (fun e he m hm U => Fg_bound he hm U) (fun e he m hm => Fg_mono he hm)
    (fun e he d hd => Fg_lip he d hd) (fun e m => isClosed_Ici)
    (fun e he d hd h hh hend m hm => unstable_barrier he hd hh hend m hm)
  refine ⟨g, fun e he => ?_, hgc⟩
  obtain ⟨h1, h2, h3⟩ := hg e he
  refine ⟨h1, h2, fun m hm => ⟨(h3 m hm).1, ?_⟩⟩
  rw [← Fg_eq_F e m _ (h3 m hm).1]
  exact (h3 m hm).2

/-- Lemma 3: the same for the stable branch. -/
lemma exists_stable :
    ∃ s : ℝ → ℝ → ℝ, (∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), IsStable e (s e)) ∧
      ContinuousOn (fun e => s e (5 / 4)) (Icc (1 / 25) (1 / 2)) := by
  obtain ⟨s, hs, hsc⟩ := generic Fs (fun e => -(e / 10))
    (fun e m => Ici (e * Real.exp (-18000)) ∩ Iic (5 * e / 4) ∩ Iic (P e m - (5 - m) / 10000))
    (fun e he => by
      have h1 := he.1
      have h2 := he.2
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    Fs_cont (fun e he m hm U => Fs_bound he hm U) (fun e he m hm => Fs_mono he hm)
    (fun e he d hd => Fs_lip he d hd)
    (fun e m => (isClosed_Ici.inter isClosed_Iic).inter isClosed_Iic)
    (fun e he d hd h hh hend m hm => by
      obtain ⟨a, b, c⟩ := stable_barrier he hd hh hend m hm
      exact ⟨⟨a, b⟩, c⟩)
  refine ⟨s, fun e he => ?_, hsc⟩
  obtain ⟨h1, h2, h3⟩ := hs e he
  have he0 : 0 < e := lt_of_lt_of_le (by norm_num) he.1
  refine ⟨h1, h2, ?_, ?_⟩
  · intro m hm
    rcases hm.2.lt_or_eq with h5 | h5
    · have h4 := (h3 m ⟨hm.1, h5⟩).1
      exact ⟨lt_of_lt_of_le (mul_pos he0 (Real.exp_pos _)) h4.1.1, h4.1.2⟩
    · subst h5
      rw [h2]
      exact ⟨by linarith, le_rfl⟩
  · intro m hm
    have h4 := (h3 m hm).1.2
    have h6 : s e m ≤ P e m - (5 - m) / 10000 := h4
    refine ⟨by linarith, ?_⟩
    rw [← Fs_eq_F e m _ h6]
    exact (h3 m hm).2

end Homoclinic

end

section

open Homoclinic Set Filter

namespace Homoclinic.C

noncomputable def phi (c u : ℝ) : ℝ := u - c * Real.log u

noncomputable def A (m : ℝ) : ℝ :=
  4 / 25 * ((m ^ 2 - 25 / 16) / 2 - 25 / 4 * (m - 5 / 4) + 25 / 4 * Real.log (4 * m / 5))

/-! ### Logarithms -/

lemma log_small (x r : ℝ) (h₀ : 0 ≤ x) (h : x < 1) (hr : (1 + x) / (1 - x) = r) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) ≤ Real.log r ∧
      Real.log r ≤ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (1 - x ^ 2)) := by
  have h1 := Real.sum_range_le_log_div h₀ h 3
  have h2 := Real.log_div_le_sum_range_add h₀ h 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  rw [hr] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

lemma log_11 : 953 / 10000 ≤ Real.log (11 / 10) ∧ Real.log (11 / 10) ≤ 9532 / 100000 := by
  have h := log_small (1 / 21) (11 / 10) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma log_26 : 3922 / 100000 ≤ Real.log (26 / 25) ∧ Real.log (26 / 25) ≤ 3923 / 100000 := by
  have h := log_small (1 / 51) (26 / 25) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma log_50 : 2020 / 100000 ≤ Real.log (50 / 49) ∧ Real.log (50 / 49) ≤ 2021 / 100000 := by
  have h := log_small (1 / 99) (50 / 49) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma ln_4 : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

lemma ln_16_5 : Real.log (16 / 5) = 4 * Real.log 2 - Real.log 5 := by
  rw [show (16 / 5 : ℝ) = 2 ^ 4 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

lemma ln_18_25 : Real.log (18 / 25) = Real.log 2 + 2 * Real.log 3 - 2 * Real.log 5 := by
  rw [show (18 / 25 : ℝ) = 2 * 3 ^ 2 / 5 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  push_cast; ring

lemma ln_half : Real.log (1 / 2) = -Real.log 2 := by
  rw [one_div, Real.log_inv]

lemma ln_fifth : Real.log (1 / 5) = -Real.log 5 := by
  rw [one_div, Real.log_inv]

lemma ln_twentieth : Real.log (1 / 20) = -(2 * Real.log 2) - Real.log 5 := by
  rw [one_div, Real.log_inv, show (20 : ℝ) = 2 ^ 2 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast; ring

lemma ln_3_5 : Real.log (3 / 5) = Real.log 3 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num)]

lemma ln_5_8 : Real.log (5 / 8) = Real.log 5 - 3 * Real.log 2 := by
  rw [show (5 / 8 : ℝ) = 5 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

lemma ln_33_10 : Real.log (33 / 10) = Real.log 3 + Real.log (11 / 10) := by
  rw [show (33 / 10 : ℝ) = 3 * (11 / 10) by norm_num, Real.log_mul (by norm_num) (by norm_num)]

lemma ln_39_25 : Real.log (39 / 25) = Real.log 3 - Real.log 2 + Real.log (26 / 25) := by
  rw [show (39 / 25 : ℝ) = 3 / 2 * (26 / 25) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]

lemma ln_49_10 : Real.log (49 / 10) = Real.log 5 - Real.log (50 / 49) := by
  rw [show (49 / 10 : ℝ) = 5 / (50 / 49) by norm_num, Real.log_div (by norm_num) (by norm_num)]

lemma ln_13_20 : Real.log (13 / 20) = Real.log 5 - 3 * Real.log 2 + Real.log (26 / 25) := by
  rw [show (13 / 20 : ℝ) = 5 / 8 * (26 / 25) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), ln_5_8]

lemma A_base : A (5 / 4) = 0 := by
  unfold A
  rw [show (4 * (5 / 4) / 5 : ℝ) = 1 by norm_num, Real.log_one]
  norm_num

lemma A_four : A 4 = -(319 / 200) + (4 * Real.log 2 - Real.log 5) := by
  unfold A
  rw [show (4 * 4 / 5 : ℝ) = 16 / 5 by norm_num, ln_16_5]
  ring

lemma A_five : A 5 = -(15 / 8) + 2 * Real.log 2 := by
  unfold A
  rw [show (4 * 5 / 5 : ℝ) = 4 by norm_num, ln_4]
  ring

lemma A_nine : A (9 / 10) = 1449 / 5000 + (Real.log 2 + 2 * Real.log 3 - 2 * Real.log 5) := by
  unfold A
  rw [show (4 * (9 / 10) / 5 : ℝ) = 18 / 25 by norm_num, ln_18_25]
  ring

lemma log_a : phi (1 / 20) (3 / 5) < phi (1 / 20) (1 / 20) - A 5 := by
  unfold phi
  rw [A_five, ln_3_5, ln_twentieth]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

lemma log_b : phi (1 / 5) (1 / 2) < phi (1 / 5) (3 / 5) + A (9 / 10) := by
  unfold phi
  rw [A_nine, ln_half, ln_3_5]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

lemma log_c_four : phi (313 / 200) (5 / 8) + A 4 - A 5 < phi (313 / 200) (33 / 10) := by
  unfold phi
  rw [A_four, A_five, ln_5_8, ln_33_10]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9, log_11.1, log_11.2]

lemma log_c_low : phi (161 / 64) (39 / 25) - A 4 < phi (161 / 64) (49 / 10) := by
  unfold phi
  rw [A_four, ln_39_25, ln_49_10]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9, log_26.1, log_26.2, log_50.1, log_50.2]

lemma log_c_high : phi (161 / 64) (33 / 10) - A 4 < phi (161 / 64) (49 / 10) := by
  unfold phi
  rw [A_four, ln_33_10, ln_49_10]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9, log_11.1, log_11.2, log_50.1, log_50.2]

lemma log_d_four : phi (313 / 200) (3 / 5) < phi (313 / 200) (5 / 8) + A 4 - A 5 := by
  unfold phi
  rw [A_four, A_five, ln_5_8, ln_3_5]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

lemma log_d_low : phi (161 / 64) (1 / 2) < phi (161 / 64) (3 / 5) - A 4 := by
  unfold phi
  rw [A_four, ln_half, ln_3_5]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

lemma log_seventeen : phi (17 / 8) (49 / 10) < phi (17 / 8) (13 / 20) := by
  unfold phi
  rw [ln_49_10, ln_13_20]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9, log_26.1, log_26.2, log_50.1, log_50.2]

/-! ### Monotonicity of `phi` -/

lemma phi_mono {c x y : ℝ} (hc : 0 < c) (hcx : c ≤ x) (hxy : x ≤ y) : phi c x ≤ phi c y := by
  have hx : 0 < x := lt_of_lt_of_le hc hcx
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have h2 : c * (y / x - 1) ≤ y - x := by
    have h3 : c * (y / x - 1) = c / x * (y - x) := by field_simp
    have h4 : c / x ≤ 1 := (div_le_one hx).2 hcx
    rw [h3]
    calc c / x * (y - x) ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right h4 (by linarith)
      _ = y - x := one_mul _
  have h5 := mul_le_mul_of_nonneg_left h1 hc.le
  unfold phi
  nlinarith

lemma phi_anti {c x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyc : y ≤ c) : phi c y ≤ phi c x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hc : 0 < c := lt_of_lt_of_le hy hyc
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h1
  have h2 : y - x ≤ c * (1 - x / y) := by
    have h3 : c * (1 - x / y) = c / y * (y - x) := by field_simp
    have h4 : 1 ≤ c / y := (one_le_div hy).2 hyc
    rw [h3]
    calc y - x = 1 * (y - x) := (one_mul _).symm
      _ ≤ c / y * (y - x) := mul_le_mul_of_nonneg_right h4 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h1 hc.le
  unfold phi
  nlinarith

/-! ### The first integral along a graph -/

lemma hasDerivAt_A {m : ℝ} (hm : 0 < m) : HasDerivAt A (Q m / m) m := by
  have h1 : HasDerivAt (fun x : ℝ => 4 * x / 5) (4 / 5) m := by
    simpa using ((hasDerivAt_id m).const_mul 4).div_const 5
  have h2 := h1.log (by positivity)
  have h3 := ((((hasDerivAt_pow 2 m).sub_const (25 / 16)).div_const 2).sub
    (((hasDerivAt_id m).sub_const (5 / 4)).const_mul (25 / 4))).add (h2.const_mul (25 / 4))
  have h4 := h3.const_mul (4 / 25)
  refine h4.congr_deriv ?_
  unfold Q
  have := hm.ne'
  push_cast
  field_simp
  ring

lemma hasDerivAt_H (c : ℝ) {e m : ℝ} {g : ℝ → ℝ} (hm : 0 < m)
    (hg : HasDerivAt g (F e m (g m)) m) (h0 : g m ≠ 0) (hne : P e m - g m ≠ 0) :
    HasDerivAt (fun x => A x - phi c (g x)) (Q m / m * (P e m - c) / (P e m - g m)) m := by
  have h1 := (hasDerivAt_A hm).sub (hg.sub ((hg.log h0).const_mul c))
  refine h1.congr_deriv ?_
  unfold F
  have := hm.ne'
  field_simp
  ring

lemma continuousOn_H (c a b : ℝ) {g : ℝ → ℝ} (ha : 0 < a) (hg : ContinuousOn g (Icc a b))
    (h0 : ∀ m ∈ Icc a b, g m ≠ 0) :
    ContinuousOn (fun x => A x - phi c (g x)) (Icc a b) := by
  have hA : ContinuousOn A (Icc a b) := fun x hx =>
    (hasDerivAt_A (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  exact hA.sub (hg.sub (continuousOn_const.mul (hg.log h0)))

lemma H_le (e c a b : ℝ) {g : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (h0 : ∀ m ∈ Icc a b, g m ≠ 0)
    (hd : ∀ m ∈ Ioo a b, HasDerivAt g (F e m (g m)) m)
    (hne : ∀ m ∈ Ioo a b, P e m - g m ≠ 0)
    (hs : ∀ m ∈ Ioo a b, 0 ≤ Q m / m * (P e m - c) / (P e m - g m)) :
    A a - phi c (g a) ≤ A b - phi c (g b) := by
  have h : MonotoneOn (fun x => A x - phi c (g x)) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (continuousOn_H c a b ha hg h0)
      (f' := fun m => Q m / m * (P e m - c) / (P e m - g m)) ?_ ?_
    · intro m hm
      rw [interior_Icc] at hm
      exact (hasDerivAt_H c (lt_trans ha hm.1) (hd m hm)
        (h0 m (Ioo_subset_Icc_self hm)) (hne m hm)).hasDerivWithinAt
    · intro m hm
      rw [interior_Icc] at hm
      exact hs m hm
  exact h (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

lemma H_ge (e c a b : ℝ) {g : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (h0 : ∀ m ∈ Icc a b, g m ≠ 0)
    (hd : ∀ m ∈ Ioo a b, HasDerivAt g (F e m (g m)) m)
    (hne : ∀ m ∈ Ioo a b, P e m - g m ≠ 0)
    (hs : ∀ m ∈ Ioo a b, Q m / m * (P e m - c) / (P e m - g m) ≤ 0) :
    A b - phi c (g b) ≤ A a - phi c (g a) := by
  have h : AntitoneOn (fun x => A x - phi c (g x)) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (continuousOn_H c a b ha hg h0)
      (f' := fun m => Q m / m * (P e m - c) / (P e m - g m)) ?_ ?_
    · intro m hm
      rw [interior_Icc] at hm
      exact (hasDerivAt_H c (lt_trans ha hm.1) (hd m hm)
        (h0 m (Ioo_subset_Icc_self hm)) (hne m hm)).hasDerivWithinAt
    · intro m hm
      rw [interior_Icc] at hm
      exact hs m hm
  exact h (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

lemma Q_div_nonpos {m : ℝ} (h1 : 5 / 4 ≤ m) (h2 : m ≤ 5) : Q m / m ≤ 0 := by
  have hQ : Q m ≤ 0 := by
    unfold Q
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  exact div_nonpos_of_nonpos_of_nonneg hQ (by linarith)

/-! ### Properties of the branches -/

lemma unstable_data {e : ℝ} {g : ℝ → ℝ} (he : 0 < e) (h : IsUnstable e g)
    (hP : ∀ m, 5 / 4 ≤ m → m ≤ 5 → 5 * e / 4 ≤ P e m) :
    ContinuousOn g (Icc (5 / 4) 5) ∧ (∀ m ∈ Icc (5 / 4 : ℝ) 5, 0 < g m) ∧
      (∀ m ∈ Ioo (5 / 4 : ℝ) 5, HasDerivAt g (F e m (g m)) m) ∧
      (∀ m ∈ Ico (5 / 4 : ℝ) 5, P e m - g m < 0) := by
  obtain ⟨hL, h5, hm⟩ := h
  refine ⟨hL.continuousOn, ?_, ?_, ?_⟩
  · intro m hmm
    rcases eq_or_lt_of_le hmm.2 with h' | h'
    · rw [h', h5]; linarith
    · have := (hm m ⟨hmm.1, h'⟩).1
      have := hP m hmm.1 hmm.2
      linarith
  · intro m hmm
    exact (hm m ⟨hmm.1.le, hmm.2⟩).2.hasDerivAt (Icc_mem_nhds hmm.1 hmm.2)
  · intro m hmm
    have := (hm m hmm).1
    have := hmm.2
    linarith

lemma stable_data {e : ℝ} {s : ℝ → ℝ} (h : IsStable e s) :
    ContinuousOn s (Icc (5 / 4) 5) ∧
      (∀ m ∈ Ioo (5 / 4 : ℝ) 5, HasDerivAt s (F e m (s m)) m) ∧
      (∀ m ∈ Ico (5 / 4 : ℝ) 5, 0 < P e m - s m) := by
  obtain ⟨hL, _, _, hm⟩ := h
  refine ⟨hL.continuousOn, ?_, ?_⟩
  · intro m hmm
    exact (hm m ⟨hmm.1.le, hmm.2⟩).2.hasDerivAt (Icc_mem_nhds hmm.1 hmm.2)
  · intro m hmm
    have := (hm m hmm).1
    have := hmm.2
    linarith

lemma P_low (m : ℝ) (h1 : 5 / 4 ≤ m) (h2 : m ≤ 5) : 5 * (1 / 25) / 4 ≤ P (1 / 25) m := by
  unfold P
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

lemma P_high (m : ℝ) (h1 : 5 / 4 ≤ m) (h2 : m ≤ 5) : 5 * (1 / 2) / 4 ≤ P (1 / 2) m := by
  unfold P
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

lemma P_max (m : ℝ) : P (1 / 2) m ≤ 161 / 64 := by
  unfold P
  nlinarith [sq_nonneg (m - 25 / 16)]

lemma P_tail (m : ℝ) (h : 4 ≤ m) : P (1 / 2) m ≤ 313 / 200 := by
  unfold P
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]

/-! ### The three estimates -/

lemma low_estimate (g : ℝ → ℝ) (h : IsUnstable (1 / 25) g) : 3 / 5 < g (5 / 4) := by
  obtain ⟨hc, hpos, hd, hneg⟩ := unstable_data (by norm_num) h P_low
  have h5 : g 5 = 1 / 20 := by rw [h.2.1]; norm_num
  have hH := H_le (1 / 25) (1 / 20) (5 / 4) 5 (g := g) (by norm_num) (by norm_num) hc
    (fun m hm => (hpos m hm).ne') hd
    (fun m hm => (hneg m ⟨hm.1.le, hm.2⟩).ne) (fun m hm => by
      have hP := P_low m hm.1.le hm.2.le
      exact div_nonneg_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (Q_div_nonpos hm.1.le hm.2.le) (by linarith))
        (hneg m ⟨hm.1.le, hm.2⟩).le)
  rw [A_base, h5] at hH
  by_contra hG
  have hG' : g (5 / 4) ≤ 3 / 5 := not_lt.1 hG
  have h1 : (1 / 5 : ℝ) < g (5 / 4) := by
    have := hneg (5 / 4) ⟨le_refl _, by norm_num⟩
    have e1 : P (1 / 25) (5 / 4) = 1 / 5 := by unfold P; norm_num
    linarith
  have h2 := phi_mono (c := 1 / 20) (by norm_num) (by linarith) hG'
  linarith [log_a]

lemma high_estimate (g : ℝ → ℝ) (h : IsUnstable (1 / 2) g) : g (5 / 4) ≤ 49 / 10 := by
  obtain ⟨hc, hpos, hd, hneg⟩ := unstable_data (by norm_num) h P_high
  have h5 : g 5 = 5 / 8 := by rw [h.2.1]; norm_num
  have sub1 : Icc (4 : ℝ) 5 ⊆ Icc (5 / 4) 5 := Icc_subset_Icc_left (by norm_num)
  have sub2 : Icc (5 / 4 : ℝ) 4 ⊆ Icc (5 / 4) 5 := Icc_subset_Icc_right (by norm_num)
  have H1 := H_ge (1 / 2) (313 / 200) 4 5 (g := g) (by norm_num) (by norm_num) (hc.mono sub1)
    (fun m hm => (hpos m (sub1 hm)).ne')
    (fun m hm => hd m ⟨lt_trans (by norm_num) hm.1, hm.2⟩)
    (fun m hm => (hneg m ⟨le_trans (by norm_num) hm.1.le, hm.2⟩).ne) (fun m hm => by
      have h54 : (5 / 4 : ℝ) ≤ m := le_trans (by norm_num) hm.1.le
      have hP := P_tail m hm.1.le
      exact div_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (Q_div_nonpos h54 hm.2.le) (by linarith))
        (hneg m ⟨h54, hm.2⟩).le)
  have H2 := H_ge (1 / 2) (161 / 64) (5 / 4) 4 (g := g) (by norm_num) (by norm_num) (hc.mono sub2)
    (fun m hm => (hpos m (sub2 hm)).ne')
    (fun m hm => hd m ⟨hm.1, lt_trans hm.2 (by norm_num)⟩)
    (fun m hm => (hneg m ⟨hm.1.le, lt_trans hm.2 (by norm_num)⟩).ne) (fun m hm => by
      have h5' : m < 5 := lt_trans hm.2 (by norm_num)
      have hP := P_max m
      exact div_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (Q_div_nonpos hm.1.le h5'.le) (by linarith))
        (hneg m ⟨hm.1.le, h5'⟩).le)
  rw [h5] at H1
  rw [A_base] at H2
  have h4lo : (39 / 25 : ℝ) ≤ g 4 := by
    have := hneg 4 ⟨by norm_num, by norm_num⟩
    have e1 : P (1 / 2) 4 = 313 / 200 := by unfold P; norm_num
    linarith
  have h4hi : g 4 < 33 / 10 := by
    by_contra hcon
    have h2 := phi_mono (c := 313 / 200) (x := 33 / 10) (y := g 4) (by norm_num) (by norm_num)
      (not_lt.1 hcon)
    linarith [log_c_four]
  have hphi : phi (161 / 64) (g 4) - A 4 < phi (161 / 64) (49 / 10) := by
    rcases le_total (g 4) (161 / 64) with h' | h'
    · have := phi_anti (c := 161 / 64) (x := 39 / 25) (y := g 4) (by norm_num) h4lo h'
      linarith [log_c_low]
    · have := phi_mono (c := 161 / 64) (x := g 4) (y := 33 / 10) (by norm_num) h' h4hi.le
      linarith [log_c_high]
  by_contra hG
  have h2 := phi_mono (c := 161 / 64) (x := 49 / 10) (y := g (5 / 4)) (by norm_num) (by norm_num)
    (not_le.1 hG).le
  linarith

lemma stable_estimate (s : ℝ → ℝ) (h : IsStable (1 / 2) s) : s (5 / 4) ≤ 1 / 2 := by
  obtain ⟨hc, hd, hpos'⟩ := stable_data h
  have hpos : ∀ m ∈ Icc (5 / 4 : ℝ) 5, 0 < s m := fun m hm => (h.2.2.1 m hm).1
  have hle : ∀ m ∈ Icc (5 / 4 : ℝ) 5, s m ≤ 5 / 8 := fun m hm => by
    have := (h.2.2.1 m hm).2
    linarith
  have h5 : s 5 = 5 / 8 := by rw [h.2.1]; norm_num
  have sub1 : Icc (4 : ℝ) 5 ⊆ Icc (5 / 4) 5 := Icc_subset_Icc_left (by norm_num)
  have sub2 : Icc (5 / 4 : ℝ) 4 ⊆ Icc (5 / 4) 5 := Icc_subset_Icc_right (by norm_num)
  have H1 := H_le (1 / 2) (313 / 200) 4 5 (g := s) (by norm_num) (by norm_num) (hc.mono sub1)
    (fun m hm => (hpos m (sub1 hm)).ne')
    (fun m hm => hd m ⟨lt_trans (by norm_num) hm.1, hm.2⟩)
    (fun m hm => (hpos' m ⟨le_trans (by norm_num) hm.1.le, hm.2⟩).ne') (fun m hm => by
      have h54 : (5 / 4 : ℝ) ≤ m := le_trans (by norm_num) hm.1.le
      have hP := P_tail m hm.1.le
      exact div_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (Q_div_nonpos h54 hm.2.le) (by linarith))
        (hpos' m ⟨h54, hm.2⟩).le)
  have H2 := H_le (1 / 2) (161 / 64) (5 / 4) 4 (g := s) (by norm_num) (by norm_num) (hc.mono sub2)
    (fun m hm => (hpos m (sub2 hm)).ne')
    (fun m hm => hd m ⟨hm.1, lt_trans hm.2 (by norm_num)⟩)
    (fun m hm => (hpos' m ⟨hm.1.le, lt_trans hm.2 (by norm_num)⟩).ne') (fun m hm => by
      have h5' : m < 5 := lt_trans hm.2 (by norm_num)
      have hP := P_max m
      exact div_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (Q_div_nonpos hm.1.le h5'.le) (by linarith))
        (hpos' m ⟨hm.1.le, h5'⟩).le)
  rw [h5] at H1
  rw [A_base] at H2
  have h4mem : (4 : ℝ) ∈ Icc (5 / 4 : ℝ) 5 := ⟨by norm_num, by norm_num⟩
  have h0mem : (5 / 4 : ℝ) ∈ Icc (5 / 4 : ℝ) 5 := ⟨le_refl _, by norm_num⟩
  have h4 : s 4 < 3 / 5 := by
    by_contra hcon
    have h2 := phi_anti (c := 313 / 200) (x := 3 / 5) (y := s 4) (by norm_num)
      (not_lt.1 hcon) (le_trans (hle 4 h4mem) (by norm_num))
    linarith [log_d_four]
  have h6 := phi_anti (c := 161 / 64) (x := s 4) (y := 3 / 5) (hpos 4 h4mem) h4.le (by norm_num)
  by_contra hS
  have h7 := phi_anti (c := 161 / 64) (x := 1 / 2) (y := s (5 / 4)) (by norm_num)
    (not_le.1 hS).le (le_trans (hle _ h0mem) (by norm_num))
  linarith [log_d_low]

end Homoclinic.C

namespace Homoclinic

/-- Lemma 4: first-integral estimates at the two ends of the parameter interval. -/
lemma endpoint_estimates (g₀ g₁ s₁ : ℝ → ℝ) (h₀ : IsUnstable (1 / 25) g₀)
    (h₁ : IsUnstable (1 / 2) g₁) (hs : IsStable (1 / 2) s₁) :
    3 / 5 < g₀ (5 / 4) ∧ g₁ (5 / 4) ≤ 49 / 10 ∧ s₁ (5 / 4) ≤ 1 / 2 :=
  ⟨C.low_estimate g₀ h₀, C.high_estimate g₁ h₁, C.stable_estimate s₁ hs⟩

end Homoclinic

end

section

open Homoclinic Set Filter Topology

namespace Homoclinic.A

/-- Clamp to `[5/4, 5]`. -/
noncomputable def cl (x : ℝ) : ℝ := max (5 / 4) (min x 5)

lemma cl_mem (x : ℝ) : cl x ∈ Icc (5 / 4 : ℝ) 5 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma cl_of_mem {x : ℝ} (hx : x ∈ Icc (5 / 4 : ℝ) 5) : cl x = x := by
  unfold cl
  rw [min_eq_left hx.2, max_eq_right hx.1]

lemma cl_lt {x : ℝ} (hx : x < 5) : cl x < 5 :=
  max_lt (by norm_num) (lt_of_le_of_lt (min_le_left _ _) hx)

lemma cl_ge {x : ℝ} (hx : 5 ≤ x) : cl x = 5 := by
  unfold cl
  rw [min_eq_right hx, max_eq_right (by norm_num)]

lemma lipschitz_cl : LipschitzWith 1 cl :=
  (LipschitzWith.id.min_const (5 : ℝ)).const_max (5 / 4)

lemma P_bounds {e x : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (hx : x ∈ Icc (5 / 4 : ℝ) 5) :
    0 ≤ P e x ∧ P e x ≤ 5 := by
  obtain ⟨he1, he2⟩ := he
  obtain ⟨hx1, hx2⟩ := hx
  have hP : P e x = 5 * e / 4 + (5 - x) * (3 / 5 + e - 4 / 25 * (5 - x)) := by
    unfold P; ring
  have h1 : e ≤ 3 / 5 + e - 4 / 25 * (5 - x) := by linarith
  have h2 : 3 / 5 + e - 4 / 25 * (5 - x) ≤ 11 / 10 := by linarith
  have h3 : 0 ≤ 5 - x := by linarith
  have h4 : 0 ≤ (5 - x) * (3 / 5 + e - 4 / 25 * (5 - x)) := mul_nonneg h3 (by linarith)
  have h5 : (5 - x) * (3 / 5 + e - 4 / 25 * (5 - x)) ≤ (15 / 4) * (11 / 10) :=
    mul_le_mul (by linarith) h2 (by linarith) (by norm_num)
  rw [hP]
  constructor <;> linarith

lemma P_five (e : ℝ) : P e 5 = 5 * e / 4 := by
  unfold P; ring

lemma P_lip {e x y : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (hx : x ∈ Icc (5 / 4 : ℝ) 5)
    (hy : y ∈ Icc (5 / 4 : ℝ) 5) : |P e x - P e y| ≤ 3 * |x - y| := by
  obtain ⟨he1, he2⟩ := he
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hP : P e x - P e y = (x - y) * ((1 - e) - 4 / 25 * (x + y)) := by
    unfold P; ring
  have h : |(1 - e) - 4 / 25 * (x + y)| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith
  rw [hP, abs_mul, mul_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The clamped right hand side of the equation for `m` along a graph `u = w m`. -/
noncomputable def H (e : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := cl x * (P e (cl x) - w (cl x))

lemma H_props {e : ℝ} (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) {w : ℝ → ℝ}
    (hw : LipschitzOnWith 20000 w (Icc (5 / 4) 5))
    (hb : ∀ x ∈ Icc (5 / 4 : ℝ) 5, 0 ≤ w x ∧ w x ≤ 80000) :
    LipschitzWith 200000 (H e w) ∧ ∀ x, ‖H e w x‖ ≤ 400000 := by
  have hB : ∀ x ∈ Icc (5 / 4 : ℝ) 5, |P e x - w x| ≤ 80000 := by
    intro x hx
    have h1 := P_bounds he hx
    have h2 := hb x hx
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcl : ∀ x, |cl x| ≤ 5 := by
    intro x
    have h := cl_mem x
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  constructor
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hx := cl_mem x
    have hy := cl_mem y
    have hxy : |cl x - cl y| ≤ |x - y| := by
      have h := lipschitz_cl.dist_le_mul x y
      simpa [Real.dist_eq] using h
    have hw' : |w (cl x) - w (cl y)| ≤ 20000 * |cl x - cl y| := by
      have h := hw.dist_le_mul _ hx _ hy
      simpa [Real.dist_eq] using h
    have hPl := P_lip he hx hy
    have hdiff : |(P e (cl x) - w (cl x)) - (P e (cl y) - w (cl y))| ≤
        20003 * |cl x - cl y| := by
      have e1 : (P e (cl x) - w (cl x)) - (P e (cl y) - w (cl y)) =
          (P e (cl x) - P e (cl y)) - (w (cl x) - w (cl y)) := by ring
      rw [e1]
      exact (abs_sub _ _).trans (by linarith)
    have e2 : H e w x - H e w y = (cl x - cl y) * (P e (cl x) - w (cl x)) +
        cl y * ((P e (cl x) - w (cl x)) - (P e (cl y) - w (cl y))) := by
      unfold H; ring
    have t1 : |(cl x - cl y) * (P e (cl x) - w (cl x))| ≤ |cl x - cl y| * 80000 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _ hx) (abs_nonneg _)
    have t2 : |cl y * ((P e (cl x) - w (cl x)) - (P e (cl y) - w (cl y)))| ≤
        5 * (20003 * |cl x - cl y|) := by
      rw [abs_mul]
      exact mul_le_mul (hcl y) hdiff (abs_nonneg _) (by norm_num)
    rw [Real.dist_eq, Real.dist_eq, e2]
    have h3 := (abs_add_le ((cl x - cl y) * (P e (cl x) - w (cl x)))
      (cl y * ((P e (cl x) - w (cl x)) - (P e (cl y) - w (cl y))))).trans (add_le_add t1 t2)
    push_cast
    linarith [abs_nonneg (x - y)]
  · intro x
    unfold H
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hcl x) (hB _ (cl_mem x)) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)

/-- A scalar equation with a right hand side positive below `5` and vanishing above. -/
lemma climb (φ : ℝ → ℝ) (K : NNReal) (hK : LipschitzWith K φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C)
    (hpos : ∀ x < 5, 0 < φ x) (hzero : ∀ x, 5 ≤ x → φ x = 0) :
    ∃ N : ℝ → ℝ, N 0 = 5 / 4 ∧ (∀ t, HasDerivAt N (φ (N t)) t) ∧ (∀ t, N t < 5) ∧
      (∀ t, 0 ≤ t → 5 / 4 ≤ N t) ∧ Tendsto N atTop (𝓝 5) := by
  obtain ⟨Φ, h0, hd, -⟩ := exists_flow φ K hK C hC
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = Φ (5 / 4) := ⟨_, rfl⟩
  have hN0 : N 0 = 5 / 4 := by rw [hN]; exact h0 _
  have hNd : ∀ t, HasDerivAt N (φ (N t)) t := by rw [hN]; exact hd _
  have hNc : Continuous N := continuous_iff_continuousAt.mpr fun t => (hNd t).continuousAt
  have hlt : ∀ t, N t < 5 := by
    intro t
    by_contra hcon
    push Not at hcon
    have h5 : (5 : ℝ) ∈ range N :=
      mem_range_of_exists_le_of_exists_ge hNc ⟨0, by rw [hN0]; norm_num⟩ ⟨t, hcon⟩
    obtain ⟨t1, ht1⟩ := h5
    have heq : N = fun _ => (5 : ℝ) := by
      refine ODE_solution_unique_univ (v := fun _ => φ) (s := fun _ => univ) (K := K)
        (t₀ := t1) (fun _ => hK.lipschitzOnWith) (fun r => ⟨hNd r, mem_univ _⟩)
        (fun r => ⟨?_, mem_univ _⟩) ht1
      rw [hzero 5 le_rfl]
      exact hasDerivAt_const _ _
    have := congrFun heq 0
    rw [hN0] at this
    norm_num at this
  have hmono : Monotone N :=
    monotone_of_hasDerivAt_nonneg hNd fun t => (hpos _ (hlt t)).le
  have hge : ∀ t, 0 ≤ t → 5 / 4 ≤ N t := fun t ht => hN0 ▸ hmono ht
  have hbdd : BddAbove (range N) := ⟨5, by rintro _ ⟨t, rfl⟩; exact (hlt t).le⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hsup5 : (⨆ t, N t) ≤ 5 := ciSup_le fun t => (hlt t).le
  have hsup : (⨆ t, N t) = 5 := by
    refine le_antisymm hsup5 (le_of_not_gt fun hL => ?_)
    have h54 : 5 / 4 ≤ ⨆ t, N t := by
      rw [← hN0]; exact le_ciSup hbdd 0
    obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := (5 / 4 : ℝ)) (b := ⨆ t, N t)).exists_isMinOn
      (nonempty_Icc.mpr h54) hK.continuous.continuousOn
    have hδ : 0 < φ x0 := hpos _ (lt_of_le_of_lt hx0.2 hL)
    have hbig : ∀ t, 0 ≤ t → φ x0 * t ≤ N t - N 0 := by
      intro t ht
      have h := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := N)
        hNc.continuousOn (fun r _ => (hNd r).differentiableAt.differentiableWithinAt)
        (C := φ x0) (fun r hr => by
          rw [(hNd r).deriv]
          rw [interior_Ici] at hr
          exact hmin ⟨hge r (le_of_lt hr), le_ciSup hbdd r⟩)
        0 self_mem_Ici t ht ht
      simpa using h
    have ht : (0 : ℝ) ≤ 4 / φ x0 := by positivity
    have h := hbig _ ht
    rw [mul_div_cancel₀ _ hδ.ne', hN0] at h
    linarith [hlt (4 / φ x0)]
  rw [hsup] at hlim
  exact ⟨N, hN0, hNd, hlt, hge, hlim⟩

/-- The vector field of the reduced system. -/
noncomputable def V (e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * (P e p.1 - p.2), -p.2 * Q p.1)

/-- Along a branch graph `w`, a solution of `M' = M (P - w M)` gives an orbit. -/
lemma graph_orbit {e : ℝ} {w M : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hmem : ∀ r ∈ S, M r ∈ Icc (5 / 4 : ℝ) 5) (hge : 5 / 4 ≤ M t)
    (hw : HasDerivWithinAt w (F e (M t) (w (M t))) (Icc (5 / 4) 5) (M t))
    (hne : P e (M t) - w (M t) ≠ 0)
    (hM : HasDerivAt M (M t * (P e (M t) - w (M t))) t) :
    HasDerivWithinAt (fun r => (M r, w (M r))) (V e (M t, w (M t))) S t := by
  have h2 := hw.comp t (hM.hasDerivWithinAt (s := S)) hmem
  have hM0 : M t ≠ 0 := by
    have : (0 : ℝ) < M t := lt_of_lt_of_le (by norm_num) hge
    exact this.ne'
  have heq : F e (M t) (w (M t)) * (M t * (P e (M t) - w (M t))) = -(w (M t)) * Q (M t) := by
    unfold F
    exact div_mul_cancel₀ _ (mul_ne_zero hM0 hne)
  rw [heq] at h2
  exact hM.hasDerivWithinAt.prodMk h2

/-- Gluing three pieces of orbits. -/
lemma glue3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : G → G)
    (f1 f2 f3 : ℝ → G) (T : ℝ) (hT : 0 < T)
    (h1 : ∀ t ≤ 0, HasDerivWithinAt f1 (v (f1 t)) (Iic 0) t)
    (h2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt f2 (v (f2 t)) (Icc 0 T) t)
    (h3 : ∀ t, T ≤ t → HasDerivWithinAt f3 (v (f3 t)) (Ici T) t)
    (e0 : f1 0 = f2 0) (eT : f2 T = f3 T) :
    ∃ z : ℝ → G, (∀ t, HasDerivAt z (v (z t)) t) ∧ (∀ t ≤ 0, z t = f1 t) ∧
      (∀ t ∈ Icc 0 T, z t = f2 t) ∧ (∀ t, T ≤ t → z t = f3 t) := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : ℝ → G,
      z = fun t => if t ≤ 0 then f1 t else if t ≤ T then f2 t else f3 t := ⟨_, rfl⟩
  have z1 : ∀ t ≤ 0, z t = f1 t := fun t ht => by rw [hz]; exact if_pos ht
  have z2 : ∀ t ∈ Icc 0 T, z t = f2 t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [z1 t h.ge, ← h, e0]
    · rw [hz]
      simp only [if_neg (not_le.mpr h), if_pos ht.2]
  have z3 : ∀ t, T ≤ t → z t = f3 t := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, z2 T ⟨hT.le, le_rfl⟩, eT]
    · rw [hz]
      simp only [if_neg (not_le.mpr (hT.trans h)), if_neg (not_le.mpr h)]
  have d1 : ∀ t ≤ 0, HasDerivWithinAt z (v (z t)) (Iic 0) t := by
    intro t ht
    rw [z1 t ht]
    exact (h1 t ht).congr_of_mem (fun r hr => z1 r hr) ht
  have d2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v (z t)) (Icc 0 T) t := by
    intro t ht
    rw [z2 t ht]
    exact (h2 t ht).congr_of_mem (fun r hr => z2 r hr) ht
  have d3 : ∀ t, T ≤ t → HasDerivWithinAt z (v (z t)) (Ici T) t := by
    intro t ht
    rw [z3 t ht]
    exact (h3 t ht).congr_of_mem (fun r hr => z3 r hr) ht
  refine ⟨z, fun t => ?_, z1, z2, z3⟩
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact (d1 t ht.le).hasDerivAt (Iic_mem_nhds ht)
  · subst ht
    have h := (d1 0 le_rfl).union (d2 0 ⟨le_rfl, hT.le⟩)
    rw [Iic_union_Icc_eq_Iic hT.le] at h
    exact h.hasDerivAt (Iic_mem_nhds hT)
  rcases lt_trichotomy t T with htT | htT | htT
  · exact (d2 t ⟨ht.le, htT.le⟩).hasDerivAt (Icc_mem_nhds ht htT)
  · subst htT
    have h := (d2 t ⟨ht.le, le_rfl⟩).union (d3 t le_rfl)
    rw [Icc_union_Ici_eq_Ici ht.le] at h
    exact h.hasDerivAt (Ici_mem_nhds ht)
  · exact (d3 t htT.le).hasDerivAt (Ici_mem_nhds htT)

/-- A positive continuous function with positive limits gives a change of time. -/
lemma time_change (U : ℝ → ℝ) (hc : Continuous U) (hpos : ∀ t, 0 < U t) (c : ℝ) (hc0 : 0 < c)
    (hbot : Tendsto U atBot (𝓝 c)) (htop : Tendsto U atTop (𝓝 c)) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ (∀ t, HasDerivAt σ (U (σ t))⁻¹ t) ∧
      Tendsto σ atBot atBot ∧ Tendsto σ atTop atTop := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, τ = fun x => ∫ r in (0 : ℝ)..x, U r := ⟨_, rfl⟩
  have hd : ∀ x, HasDerivAt τ (U x) x := by
    intro x
    rw [hτ]
    exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hmono : StrictMono τ := strictMono_of_hasDerivAt_pos hd hpos
  have hτ0 : τ 0 = 0 := by rw [hτ]; exact intervalIntegral.integral_same
  have hlow : ∀ a b : ℝ, a ≤ b → (∀ r ∈ Icc a b, c / 2 ≤ U r) → c / 2 * (b - a) ≤ τ b - τ a := by
    intro a b hab h
    refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := τ) hτc.continuousOn
      (fun r _ => (hd r).differentiableAt.differentiableWithinAt) (C := c / 2) (fun r hr => ?_)
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
    rw [(hd r).deriv]
    exact h r (interior_subset hr)
  have htop' : Tendsto τ atTop atTop := by
    obtain ⟨A, hA⟩ := eventually_atTop.mp (htop.eventually_const_le (half_lt_self hc0))
    have hlin : Tendsto (fun b : ℝ => c / 2 * b + (τ A - c / 2 * A)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (half_pos hc0))
    refine tendsto_atTop_mono' _ ?_ hlin
    filter_upwards [eventually_ge_atTop A] with b hb
    have h := hlow A b hb (fun r hr => hA r hr.1)
    linarith
  have hbot' : Tendsto τ atBot atBot := by
    obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot.eventually_const_le (half_lt_self hc0))
    have hlin : Tendsto (fun b : ℝ => c / 2 * b + (τ A - c / 2 * A)) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (half_pos hc0))
    refine tendsto_atBot_mono' _ ?_ hlin
    filter_upwards [eventually_le_atBot A] with b hb
    have h := hlow b A hb (fun r hr => hA r hr.2)
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ ≃o ℝ, ∀ x, E x = τ x :=
    ⟨hmono.orderIsoOfSurjective τ (hτc.surjective htop' hbot'), fun _ => rfl⟩
  have hright : ∀ y, τ (E.symm y) = y := fun y => by rw [← hE, E.apply_symm_apply]
  have h00 : E.symm 0 = 0 := by
    apply hmono.injective
    rw [hright, hτ0]
  refine ⟨E.symm, h00, fun t => ?_, E.symm.tendsto_atBot, E.symm.tendsto_atTop⟩
  exact HasDerivAt.of_local_left_inverse E.symm.continuous.continuousAt (hd _) (hpos _).ne'
    (Eventually.of_forall hright)

lemma velX_eq (e M U : ℝ) (he : e ≠ 0) (hU : U ≠ 0) :
    velX (network 0) ![1, 1, 25 * e / 4, 25 * e ^ 2 / 8] U⁻¹ (M / (25 * e / 4 * U)) =
      Q M / U ^ 2 := by
  simp [velX, network, Fin.sum_univ_four, Q]
  field_simp
  ring

lemma velY_eq (e M U : ℝ) (he : e ≠ 0) (hU : U ≠ 0) :
    velY (network 0) ![1, 1, 25 * e / 4, 25 * e ^ 2 / 8] U⁻¹ (M / (25 * e / 4 * U)) =
      M * (25 * e / 4 - e * M - U) / (25 * e / 4 * U ^ 2) := by
  simp [velY, network, Fin.sum_univ_four]
  field_simp
  ring

end Homoclinic.A

namespace Homoclinic

open Homoclinic.A

/-- Lemma 6: glue the three pieces, change time and return to concentrations. -/
lemma homoclinic_of_connection (e : ℝ) (he : e ∈ Icc (1 / 25 : ℝ) (1 / 2)) (g s : ℝ → ℝ)
    (hg : IsUnstable e g) (hs : IsStable e s) (T : ℝ) (hT : 0 < T) (m u : ℝ → ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt m (m t * (P e (m t) - u t)) t ∧
        HasDerivAt u (-(u t) * Q (m t)) t ∧ 0 < m t ∧ m t ≤ 5 / 4 ∧ 0 < u t)
    (h0 : m 0 = 5 / 4) (hu0 : u 0 = g (5 / 4)) (h1 : m T = 5 / 4) (hu1 : u T = s (5 / 4)) :
    ∃ x y : ℝ → ℝ,
      IsHomoclinic (network 0) ![1, 1, 25 * e / 4, 25 * e ^ 2 / 8] x y := by
  have he0 : 0 < e := lt_of_lt_of_le (by norm_num) he.1
  have hus : (0 : ℝ) < 5 * e / 4 := by linarith
  have h5mem : (5 : ℝ) ∈ Icc (5 / 4 : ℝ) 5 := right_mem_Icc.mpr (by norm_num)
  -- bounds on the two graphs
  have hgpos : ∀ x ∈ Icc (5 / 4 : ℝ) 5, 0 < g x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with h5 | h5
    · rw [h5, hg.2.1]; exact hus
    · have h1 := (hg.2.2 x ⟨hx.1, h5⟩).1
      have h2 := (P_bounds he hx).1
      linarith
  have hgb : ∀ x ∈ Icc (5 / 4 : ℝ) 5, 0 ≤ g x ∧ g x ≤ 80000 := by
    intro x hx
    refine ⟨(hgpos x hx).le, ?_⟩
    have h := hg.1.dist_le_mul x hx 5 h5mem
    rw [Real.dist_eq, Real.dist_eq, hg.2.1] at h
    push_cast at h
    have h2 : |x - 5| ≤ 15 / 4 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h3 := (le_abs_self _).trans h
    linarith [he.2]
  have hsb : ∀ x ∈ Icc (5 / 4 : ℝ) 5, 0 ≤ s x ∧ s x ≤ 80000 := by
    intro x hx
    have h := hs.2.2.1 x hx
    exact ⟨h.1.le, by linarith [h.2, he.2]⟩
  -- the two outer pieces
  obtain ⟨lg, bg⟩ := H_props he hg.1 hgb
  obtain ⟨ls, bs⟩ := H_props he hs.1 hsb
  obtain ⟨N1, N10, N1d, N1lt, N1ge, N1lim⟩ := climb (fun x => -H e g x) _ lg.neg 400000
    (fun x => by rw [norm_neg]; exact bg x)
    (fun x hx => by
      have hc := cl_mem x
      have h5 := cl_lt hx
      have h1 := (hg.2.2 (cl x) ⟨hc.1, h5⟩).1
      have h2 : P e (cl x) - g (cl x) < 0 := by linarith
      have h3 : (0 : ℝ) < cl x := lt_of_lt_of_le (by norm_num) hc.1
      exact neg_pos.mpr (mul_neg_of_pos_of_neg h3 h2))
    (fun x hx => by simp [H, cl_ge hx, P_five, hg.2.1])
  obtain ⟨N2, N20, N2d, N2lt, N2ge, N2lim⟩ := climb (H e s) _ ls 400000 bs
    (fun x hx => by
      have hc := cl_mem x
      have h5 := cl_lt hx
      have h1 := (hs.2.2.2 (cl x) ⟨hc.1, h5⟩).1
      have h2 : 0 < P e (cl x) - s (cl x) := by linarith
      have h3 : (0 : ℝ) < cl x := lt_of_lt_of_le (by norm_num) hc.1
      exact mul_pos h3 h2)
    (fun x hx => by simp [H, cl_ge hx, P_five, hs.2.1])
  obtain ⟨M1, hM1⟩ : ∃ M : ℝ → ℝ, M = fun t => N1 (-t) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : ℝ → ℝ, M = fun t => N2 (t - T) := ⟨_, rfl⟩
  have M1mem : ∀ t ≤ 0, M1 t ∈ Icc (5 / 4 : ℝ) 5 := by
    intro t ht
    rw [hM1]
    exact ⟨N1ge _ (by linarith), (N1lt _).le⟩
  have M2mem : ∀ t, T ≤ t → M2 t ∈ Icc (5 / 4 : ℝ) 5 := by
    intro t ht
    rw [hM2]
    exact ⟨N2ge _ (by linarith), (N2lt _).le⟩
  have M1lt : ∀ t, M1 t < 5 := fun t => by rw [hM1]; exact N1lt _
  have M2lt : ∀ t, M2 t < 5 := fun t => by rw [hM2]; exact N2lt _
  have M1d : ∀ t ≤ 0, HasDerivAt M1 (M1 t * (P e (M1 t) - g (M1 t))) t := by
    intro t ht
    have hd := (N1d (-t)).comp t (hasDerivAt_neg t)
    have hmem : N1 (-t) ∈ Icc (5 / 4 : ℝ) 5 := ⟨N1ge _ (by linarith), (N1lt _).le⟩
    simp only [H, cl_of_mem hmem, mul_neg, mul_one, neg_neg] at hd
    rw [hM1]
    exact hd
  have M2d : ∀ t, T ≤ t → HasDerivAt M2 (M2 t * (P e (M2 t) - s (M2 t))) t := by
    intro t ht
    have hd := (N2d (t - T)).comp t ((hasDerivAt_id t).sub_const T)
    have hmem : N2 (t - T) ∈ Icc (5 / 4 : ℝ) 5 := ⟨N2ge _ (by linarith), (N2lt _).le⟩
    simp only [H, cl_of_mem hmem, mul_one] at hd
    rw [hM2]
    exact hd
  have M10 : M1 0 = 5 / 4 := by rw [hM1]; simpa using N10
  have M2T : M2 T = 5 / 4 := by rw [hM2]; simpa using N20
  have M1lim : Tendsto M1 atBot (𝓝 5) := by
    rw [hM1]; exact N1lim.comp tendsto_neg_atBot_atTop
  have M2lim : Tendsto M2 atTop (𝓝 5) := by
    rw [hM2]
    exact N2lim.comp (tendsto_atTop_add_const_right _ (-T) tendsto_id)
  -- glue
  obtain ⟨z, zd, z1, z2, z3⟩ := glue3 (V e) (fun t => (M1 t, g (M1 t))) (fun t => (m t, u t))
    (fun t => (M2 t, s (M2 t))) T hT
    (fun t ht => by
      have hmem := M1mem t ht
      have hd := hg.2.2 (M1 t) ⟨hmem.1, M1lt t⟩
      have hne : P e (M1 t) - g (M1 t) ≠ 0 := by
        have h1 := hd.1
        have h2 := M1lt t
        intro hc
        linarith
      exact graph_orbit (S := Iic 0) (fun r hr => M1mem r hr) hmem.1 hd.2 hne
        (M1d t ht))
    (fun t ht => ((h t ht).1.prodMk (h t ht).2.1).hasDerivWithinAt)
    (fun t ht => by
      have hmem := M2mem t ht
      have hd := hs.2.2.2 (M2 t) ⟨hmem.1, M2lt t⟩
      have hne : P e (M2 t) - s (M2 t) ≠ 0 := by
        have h1 := hd.1
        have h2 := M2lt t
        intro hc
        linarith
      exact graph_orbit (S := Ici T) (fun r hr => M2mem r hr) hmem.1 hd.2 hne
        (M2d t ht))
    (by simp only [M10, h0, hu0]) (by simp only [M2T, h1, hu1])
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun t => (z t).1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ, U = fun t => (z t).2 := ⟨_, rfl⟩
  have hMd : ∀ t, HasDerivAt M (M t * (P e (M t) - U t)) t := by
    intro t
    rw [hM, hU]
    exact (zd t).fst
  have hUd : ∀ t, HasDerivAt U (-(U t) * Q (M t)) t := by
    intro t
    rw [hM, hU]
    exact (zd t).snd
  have hpos : ∀ t, 0 < M t ∧ 0 < U t := by
    intro t
    rw [hM, hU]
    show 0 < (z t).1 ∧ 0 < (z t).2
    rcases le_or_gt t 0 with ht | ht
    · rw [z1 t ht]
      exact ⟨lt_of_lt_of_le (by norm_num) (M1mem t ht).1, hgpos _ (M1mem t ht)⟩
    rcases le_or_gt t T with htT | htT
    · rw [z2 t ⟨ht.le, htT⟩]
      exact ⟨(h t ⟨ht.le, htT⟩).2.2.1, (h t ⟨ht.le, htT⟩).2.2.2.2⟩
    · rw [z3 t htT.le]
      exact ⟨lt_of_lt_of_le (by norm_num) (M2mem t htT.le).1, (hs.2.2.1 _ (M2mem t htT.le)).1⟩
  -- limits
  have glim : Tendsto (fun t => g (M1 t)) atBot (𝓝 (5 * e / 4)) := by
    have h1 : Tendsto M1 atBot (𝓝[Icc (5 / 4) 5] 5) :=
      tendsto_nhdsWithin_iff.mpr ⟨M1lim, (eventually_le_atBot 0).mono M1mem⟩
    have h2 := (hg.1.continuousOn 5 h5mem).tendsto.comp h1
    rwa [hg.2.1] at h2
  have slim : Tendsto (fun t => s (M2 t)) atTop (𝓝 (5 * e / 4)) := by
    have h1 : Tendsto M2 atTop (𝓝[Icc (5 / 4) 5] 5) :=
      tendsto_nhdsWithin_iff.mpr ⟨M2lim, (eventually_ge_atTop T).mono M2mem⟩
    have h2 := (hs.1.continuousOn 5 h5mem).tendsto.comp h1
    rwa [hs.2.1] at h2
  have zbot : Tendsto z atBot (𝓝 (5, 5 * e / 4)) := by
    refine (M1lim.prodMk_nhds glim).congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    exact (z1 t ht).symm
  have ztop : Tendsto z atTop (𝓝 (5, 5 * e / 4)) := by
    refine (M2lim.prodMk_nhds slim).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (z3 t ht).symm
  have Mbot : Tendsto M atBot (𝓝 5) := by rw [hM]; exact zbot.fst_nhds
  have Mtop : Tendsto M atTop (𝓝 5) := by rw [hM]; exact ztop.fst_nhds
  have Ubot : Tendsto U atBot (𝓝 (5 * e / 4)) := by rw [hU]; exact zbot.snd_nhds
  have Utop : Tendsto U atTop (𝓝 (5 * e / 4)) := by rw [hU]; exact ztop.snd_nhds
  have Uc : Continuous U := continuous_iff_continuousAt.mpr fun t => (hUd t).continuousAt
  obtain ⟨σ, σ0, σd, σbot, σtop⟩ := time_change U Uc (fun t => (hpos t).2) _ hus Ubot Utop
  -- back to concentrations
  have he' : e ≠ 0 := he0.ne'
  have hk : (0 : ℝ) < 25 * e / 4 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun t => (U (σ t))⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun t => M (σ t) / (25 * e / 4 * U (σ t)) := ⟨_, rfl⟩
  have hxd : ∀ t, HasDerivAt x
      (velX (network 0) ![1, 1, 25 * e / 4, 25 * e ^ 2 / 8] (x t) (y t)) t := by
    intro t
    have hU0 : U (σ t) ≠ 0 := (hpos (σ t)).2.ne'
    have hd := ((hUd (σ t)).comp t (σd t)).inv hU0
    rw [hx, hy]
    refine hd.congr_deriv ?_
    rw [velX_eq e _ _ he' hU0]
    simp only [Function.comp_apply]
    field_simp
  have hyd : ∀ t, HasDerivAt y
      (velY (network 0) ![1, 1, 25 * e / 4, 25 * e ^ 2 / 8] (x t) (y t)) t := by
    intro t
    have hU0 : U (σ t) ≠ 0 := (hpos (σ t)).2.ne'
    have hd := ((hMd (σ t)).comp t (σd t)).div
      (((hUd (σ t)).comp t (σd t)).const_mul (25 * e / 4)) (mul_ne_zero hk.ne' hU0)
    rw [hx, hy]
    refine hd.congr_deriv ?_
    rw [velY_eq e _ _ he' hU0]
    simp only [Function.comp_apply, P, Q]
    field_simp
    ring
  have hq : (0 : ℝ) < 5 / (25 * e / 4 * (5 * e / 4)) := div_pos (by norm_num) (mul_pos hk hus)
  have limx : ∀ l : Filter ℝ, Tendsto σ l l → Tendsto U l (𝓝 (5 * e / 4)) →
      Tendsto M l (𝓝 5) → Tendsto (fun t => (x t, y t)) l
        (𝓝 ((5 * e / 4)⁻¹, 5 / (25 * e / 4 * (5 * e / 4)))) := by
    intro l hσ hUl hMl
    rw [hx, hy]
    exact ((hUl.comp hσ).inv₀ hus.ne').prodMk_nhds
      ((hMl.comp hσ).div ((hUl.comp hσ).const_mul _) (mul_pos hk hus).ne')
  have limbot := limx atBot σbot Ubot Mbot
  have limtop := limx atTop σtop Utop Mtop
  refine ⟨x, y, hxd, hyd, fun t => ?_, ?_, (5 * e / 4)⁻¹, 5 / (25 * e / 4 * (5 * e / 4)),
    inv_pos.mpr hus, hq, ?_, ?_, limbot, limtop⟩
  · rw [hx, hy]
    exact ⟨inv_pos.mpr (hpos _).2, div_pos (hpos _).1 (mul_pos hk (hpos _).2)⟩
  · by_contra hcon
    push Not at hcon
    have hconst : Tendsto (fun t => (x t, y t)) atTop (𝓝 (x 0, y 0)) := by
      have : (fun t => (x t, y t)) = fun _ => (x 0, y 0) := funext fun t => hcon t 0
      rw [this]
      exact tendsto_const_nhds
    have hlim := tendsto_nhds_unique hconst limtop
    have hx0 : x 0 = (5 * e / 4)⁻¹ := (Prod.ext_iff.mp hlim).1
    have hU00 : U 0 = g (5 / 4) := by
      rw [hU]
      show (z 0).2 = g (5 / 4)
      rw [z1 0 le_rfl]
      show g (M1 0) = g (5 / 4)
      rw [M10]
    rw [hx] at hx0
    simp only [σ0, hU00, inv_inj] at hx0
    have h54 := (hg.2.2 (5 / 4) ⟨le_rfl, by norm_num⟩).1
    have hP : P e (5 / 4) = 5 * e := by unfold P; ring
    rw [hP, hx0] at h54
    linarith
  · rw [velX_eq e 5 _ he' hus.ne']
    simp [Q]
  · rw [velY_eq e 5 _ he' hus.ne']
    have : 25 * e / 4 - e * 5 - 5 * e / 4 = 0 := by ring
    rw [this, mul_zero, zero_div]

end Homoclinic

end

section

open Homoclinic Set Filter

namespace Homoclinic.D

noncomputable def phi (c u : ℝ) : ℝ := u - c * Real.log u

noncomputable def A (m : ℝ) : ℝ :=
  4 / 25 * ((m ^ 2 - 25 / 16) / 2 - 25 / 4 * (m - 5 / 4) + 25 / 4 * Real.log (4 * m / 5))

lemma phi_deriv (c u : ℝ) (hu : u ≠ 0) : HasDerivAt (phi c) (1 - c / u) u := by
  have h := (hasDerivAt_id u).sub ((Real.hasDerivAt_log hu).const_mul c)
  rw [div_eq_mul_inv]
  exact h

lemma A_deriv (m : ℝ) (hm : m ≠ 0) : HasDerivAt A (Q m / m) m := by
  have h1 : HasDerivAt (fun x : ℝ => 4 * x / 5) (4 / 5) m := by
    simpa using ((hasDerivAt_id m).const_mul (4 : ℝ)).div_const 5
  have h2 := h1.log (div_ne_zero (mul_ne_zero (by norm_num) hm) (by norm_num))
  have h3 := ((((hasDerivAt_pow 2 m).sub_const (25 / 16)).div_const 2).sub
    (((hasDerivAt_id m).sub_const (5 / 4)).const_mul (25 / 4))).add (h2.const_mul (25 / 4))
  have h4 := h3.const_mul (4 / 25 : ℝ)
  refine h4.congr_deriv ?_
  unfold Q
  field_simp
  ring

lemma phi_mono (c a b : ℝ) (hc : 0 < c) (ha : c ≤ a) (hab : a ≤ b) : phi c a ≤ phi c b := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (phi c) (1 - c / x) x := fun x hx =>
    phi_deriv c x (by have := hx.1; intro h; linarith)
  have : MonotoneOn (phi c) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 - c / x) (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    have h1 := (interior_subset hx : x ∈ Icc a b).1
    have h2 : c / x ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  exact this (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

lemma Q_nonneg (m : ℝ) (h : m ≤ 5 / 4) : 0 ≤ Q m := by
  unfold Q
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

lemma Q_pos (m : ℝ) (h : m < 5 / 4) : 0 < Q m := by
  unfold Q
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

lemma Q_anti (m μ : ℝ) (h : m ≤ μ) (h' : μ ≤ 5 / 4) : Q μ ≤ Q m := by
  unfold Q
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 25 / 4 - m - μ)]

lemma A_mono (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 5 / 4) : A a ≤ A b := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt A (Q x / x) x := fun x hx =>
    A_deriv x (by have := hx.1; intro h; linarith)
  have : MonotoneOn A (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => Q x / x) (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    have h1 := (interior_subset hx : x ∈ Icc a b)
    exact div_nonneg (Q_nonneg x (by linarith [h1.2])) (by linarith [h1.1])
  exact this (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

lemma A_top : A (5 / 4) = 0 := by
  have h : (4 : ℝ) * (5 / 4) / 5 = 1 := by norm_num
  unfold A
  rw [h, Real.log_one]
  norm_num

lemma P_le (e m : ℝ) (he : e ≤ 1 / 2) (hm : m ≤ 5 / 4) : P e m ≤ 5 * e := by
  have : 0 ≤ (5 / 4 - m) * ((1 - e) - 4 / 25 * (5 / 4 + m)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold P
  nlinarith

lemma P_ge (e m : ℝ) (he : 0 ≤ e) (hm : 0 ≤ m) (hm' : m ≤ 5 / 4) :
    5 * e - (5 / 4 - m) ≤ P e m := by
  have : 0 ≤ (5 / 4 - m) * (e + 4 / 25 * (5 / 4 + m)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold P
  nlinarith

lemma P_ge_zero (e m : ℝ) (he : e ≤ 1 / 2) (hm : 0 ≤ m) (hm' : m ≤ 5 / 4) :
    P e 0 ≤ P e m := by
  have : 0 ≤ m * ((1 - e) - 4 / 25 * m) := mul_nonneg hm (by linarith)
  unfold P
  nlinarith

lemma le_of_touch (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (a b c : ℝ) (ha : f a ≤ c)
    (h : ∀ x ∈ Ico a b, f x = c → f' x < 0) : ∀ x ∈ Icc a b, f x ≤ c := by
  intro x hx
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  exact image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := f') (a := a) (b := b)
    hcont.continuousOn (fun y _ => (hf y).hasDerivWithinAt) (B := fun _ => c) (B' := fun _ => 0)
    ha (fun y => hasDerivAt_const y c) (fun y hy h' => h y hy h') hx

lemma ge_of_touch (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (a b c : ℝ) (ha : c ≤ f a)
    (h : ∀ x ∈ Ico a b, f x = c → 0 < f' x) : ∀ x ∈ Icc a b, c ≤ f x := by
  intro x hx
  have := le_of_touch (fun t => -f t) (fun t => -f' t) (fun t => (hf t).neg) a b (-c)
    (by linarith) (fun y hy h' => by
      have := h y hy (by linarith)
      linarith) x hx
  linarith

lemma anti_of (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (a b : ℝ)
    (h : ∀ x ∈ Icc a b, f' x ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))

lemma strictAnti_of (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (a b : ℝ)
    (h : ∀ x ∈ Icc a b, f' x < 0) : StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))

lemma mono_of (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (a b : ℝ)
    (h : ∀ x ∈ Icc a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))

lemma strictMono_of (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (a b : ℝ)
    (h : ∀ x ∈ Icc a b, 0 < f' x) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Icc a b)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => h x (interior_subset hx))

lemma near_of (p : ℝ → Prop) (a : ℝ) (h : ∀ᶠ t in nhds a, p t) :
    ∃ δ > (0 : ℝ), ∀ t, a - δ ≤ t → t ≤ a + δ → p t := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, by linarith, fun t h1 h2 => H ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- An orbit of the clamped reduced system leaving `(5/4, G)`. -/
structure Orbit (e G : ℝ) (m u : ℝ → ℝ) : Prop where
  he0 : 1 / 25 ≤ e
  he1 : e ≤ 1 / 2
  hG : 5 * e < G
  hG' : G ≤ 80000
  mpos : ∀ t, 0 < m t
  upos : ∀ t, 0 < u t
  dm : ∀ t, HasDerivAt m (m t * (P e (min (m t) 6) - min (u t) 100000)) t
  du : ∀ t, HasDerivAt u (-(u t) * Q (min (m t) 6)) t
  m0 : m 0 = 5 / 4
  u0 : u 0 = G
  noeq : ∀ t, m t = 5 / 4 → u t ≠ 5 * e

variable {e G : ℝ} {m u : ℝ → ℝ}

lemma Orbit.mcont (O : Orbit e G m u) : Continuous m :=
  continuous_iff_continuousAt.2 fun t => (O.dm t).continuousAt

lemma Orbit.ucont (O : Orbit e G m u) : Continuous u :=
  continuous_iff_continuousAt.2 fun t => (O.du t).continuousAt

lemma Orbit.Dcont (O : Orbit e G m u) :
    Continuous (fun t => m t * (P e (min (m t) 6) - min (u t) 100000)) := by
  have h1 := O.mcont
  have h2 := O.ucont
  unfold P
  fun_prop

/-- On the left arc `u` is antitone and the field is unclamped. -/
lemma Orbit.left (O : Orbit e G m u) (T : ℝ) (hL : ∀ t ∈ Icc 0 T, m t ≤ 5 / 4) :
    AntitoneOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, u t ≤ G ∧
      HasDerivAt m (m t * (P e (m t) - u t)) t ∧ HasDerivAt u (-(u t) * Q (m t)) t := by
  have h6 : ∀ t ∈ Icc 0 T, min (m t) 6 = m t := fun t ht =>
    min_eq_left (by linarith [hL t ht])
  have ha : AntitoneOn u (Icc 0 T) := by
    refine anti_of u _ O.du 0 T (fun t ht => ?_)
    rw [h6 t ht]
    have := mul_nonneg (O.upos t).le (Q_nonneg _ (hL t ht))
    linarith
  refine ⟨ha, fun t ht => ?_⟩
  have hu : u t ≤ G := by
    have := ha (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
    rwa [O.u0] at this
  have hu' : min (u t) 100000 = u t := min_eq_left (by linarith [O.hG'])
  refine ⟨hu, ?_, ?_⟩
  · have := O.dm t
    rwa [h6 t ht, hu'] at this
  · have := O.du t
    rwa [h6 t ht] at this

/-- Derivative of the first integral on the left arc. -/
lemma Orbit.H_deriv (O : Orbit e G m u) (T c : ℝ) (hL : ∀ t ∈ Icc 0 T, m t ≤ 5 / 4) :
    ∀ t ∈ Icc 0 T, HasDerivAt (fun s => A (m s) - phi c (u s)) (Q (m t) * (P e (m t) - c)) t := by
  intro t ht
  obtain ⟨-, hm, hu⟩ := (O.left T hL).2 t ht
  have hm0 : m t ≠ 0 := (O.mpos t).ne'
  have hu0 : u t ≠ 0 := (O.upos t).ne'
  have h1 := (A_deriv (m t) hm0).comp t hm
  have h2 := (phi_deriv c (u t) hu0).comp t hu
  refine (h1.sub h2).congr_deriv ?_
  field_simp
  ring

/-- If `m` stays below `μ < 5/4` then `u` becomes arbitrarily small. -/
lemma Orbit.decay (O : Orbit e G m u) (a μ l : ℝ) (ha : 0 ≤ a) (hμ : μ < 5 / 4) (hl : 0 < l)
    (h : ∀ t, a ≤ t → m t ≤ μ) : ∃ t > (0 : ℝ), u t < l := by
  by_contra hc
  push Not at hc
  have hq : 0 < Q μ := Q_pos μ hμ
  have h6 : ∀ t, a ≤ t → min (m t) 6 = m t := fun t ht => min_eq_left (by linarith [h t ht])
  have hd : ∀ t, HasDerivAt (fun s => Real.log (u s) + Q μ * s)
      (-Q (min (m t) 6) + Q μ) t := by
    intro t
    have h1 := (O.du t).log (O.upos t).ne'
    have h2 := (hasDerivAt_id t).const_mul (Q μ)
    have hu0 : u t ≠ 0 := (O.upos t).ne'
    refine (h1.add h2).congr_deriv ?_
    field_simp
  have hua : l ≤ u (a + 1) := hc (a + 1) (by linarith)
  have hlog : Real.log l ≤ Real.log (u (a + 1)) := Real.log_le_log hl hua
  set d := (Real.log (u (a + 1)) - Real.log l) / Q μ + 1 with hd_def
  have hd0 : 1 ≤ d := by
    have : 0 ≤ (Real.log (u (a + 1)) - Real.log l) / Q μ := div_nonneg (by linarith) hq.le
    linarith
  have han := anti_of _ _ hd (a + 1) (a + 1 + d) (fun t ht => by
    have hat : a ≤ t := by linarith [ht.1]
    rw [h6 t hat]
    have := Q_anti (m t) μ (h t hat) hμ.le
    linarith)
  have h1 := han (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (by linarith : a + 1 ≤ a + 1 + d)
  have h2 : Real.log l ≤ Real.log (u (a + 1 + d)) :=
    Real.log_le_log hl (hc _ (by linarith))
  have h3 : Q μ * d = Real.log (u (a + 1)) - Real.log l + Q μ := by
    rw [hd_def]
    field_simp
  simp only [mul_add] at h1
  linarith

/-- If the orbit never returns to `m = 5/4` then `inf u = 0`. -/
lemma Orbit.noReturn (O : Orbit e G m u) (h : ∀ t > (0 : ℝ), m t < 5 / 4) (l : ℝ)
    (hl : 0 < l) : ∃ t > (0 : ℝ), u t < l := by
  have hL : ∀ t, 0 ≤ t → m t ≤ 5 / 4 := by
    intro t ht
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, O.m0]
    · exact (h t h0).le
  have hLI : ∀ T : ℝ, ∀ t ∈ Icc 0 T, m t ≤ 5 / 4 := fun T t ht => hL t ht.1
  have h6 : ∀ t, 0 ≤ t → min (m t) 6 = m t := fun t ht => min_eq_left (by linarith [hL t ht])
  have he0 := O.he0
  have he1 := O.he1
  by_cases hcase : ∀ t, 0 ≤ t → 5 * e ≤ u t
  · refine O.decay 1 (m 1) l (by norm_num) (h 1 one_pos) hl (fun t ht => ?_)
    have han : AntitoneOn m (Icc 1 t) := by
      refine anti_of m _ O.dm 1 t (fun s hs => ?_)
      have hs0 : 0 ≤ s := by linarith [hs.1]
      rw [h6 s hs0]
      have h1 := P_le e (m s) he1 (hL s hs0)
      have h2 : 5 * e ≤ min (u s) 100000 := le_min (hcase s hs0) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (O.mpos s).le (by linarith)
    exact han (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  · push Not at hcase
    obtain ⟨t1, ht1, hu1⟩ := hcase
    set η := (5 * e - u t1) / 2 with hη
    have hη0 : 0 < η := by linarith
    set δ := min η (1 / 4) with hδ
    have hδ0 : 0 < δ := lt_min hη0 (by norm_num)
    have hδ1 : δ ≤ η := min_le_left _ _
    have hδ2 : δ ≤ 1 / 4 := min_le_right _ _
    have hule : ∀ t, t1 ≤ t → u t ≤ u t1 := by
      intro t ht
      exact (O.left t (hLI t)).1 ⟨ht1, ht⟩ ⟨ht1.trans ht, le_rfl⟩ ht
    have hD : ∀ t, t1 ≤ t → 5 / 4 - δ ≤ m t → η ≤ P e (m t) - min (u t) 100000 := by
      intro t ht hmt
      have h1 := P_ge e (m t) (by linarith) (O.mpos t).le (hL t (ht1.trans ht))
      have h2 : min (u t) 100000 ≤ u t1 := (min_le_left _ _).trans (hule t ht)
      linarith
    by_cases hex : ∃ t2, t1 ≤ t2 ∧ 5 / 4 - δ ≤ m t2
    · exfalso
      obtain ⟨t2, ht2, hm2⟩ := hex
      have hb : 0 < 1 / η := by positivity
      have hstay : ∀ s ∈ Icc t2 (t2 + 1 / η), 5 / 4 - δ ≤ m s := by
        refine ge_of_touch m _ O.dm t2 (t2 + 1 / η) _ hm2 (fun s hs hms => ?_)
        have hs1 : t1 ≤ s := ht2.trans hs.1
        rw [h6 s (ht1.trans hs1)]
        have := hD s hs1 hms.ge
        exact mul_pos (O.mpos s) (by linarith)
      have hmono : MonotoneOn (fun s => m s - η * s) (Icc t2 (t2 + 1 / η)) := by
        refine mono_of _ _ (fun s => (O.dm s).sub ((hasDerivAt_id s).const_mul η)) t2 _
          (fun s hs => ?_)
        have hs1 : t1 ≤ s := ht2.trans hs.1
        rw [h6 s (ht1.trans hs1)]
        have h1 := hD s hs1 (hstay s hs)
        have h2 : 1 ≤ m s := by linarith [hstay s hs]
        have := mul_le_mul h2 h1 hη0.le (O.mpos s).le
        linarith
      have h1 := hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith : t2 ≤ t2 + 1 / η)
      have h2 := h (t2 + 1 / η) (by linarith)
      have h3 : η * (1 / η) = 1 := by field_simp
      simp only [mul_add] at h1
      linarith
    · push Not at hex
      exact O.decay t1 (5 / 4 - δ) l ht1 (by linarith) hl (fun t ht => (hex t ht).le)

/-- `m` drops below `5/4` immediately. -/
lemma Orbit.start (O : Orbit e G m u) : ∃ τ > (0 : ℝ), ∀ t ∈ Ioc 0 τ, m t < 5 / 4 := by
  have h0 : m 0 * (P e (min (m 0) 6) - min (u 0) 100000) < 0 := by
    rw [O.m0, O.u0, min_eq_left (by norm_num : (5 / 4 : ℝ) ≤ 6),
      min_eq_left (by linarith [O.hG'] : G ≤ 100000)]
    have h1 := P_le e (5 / 4) O.he1 le_rfl
    have h2 := O.hG
    linarith
  obtain ⟨δ, hδ, H⟩ := near_of _ 0 (O.Dcont.continuousAt.eventually_lt_const h0)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have ha := strictAnti_of m _ O.dm 0 δ (fun s hs => H s (by linarith [hs.1]) (by linarith [hs.2]))
  have := ha (left_mem_Icc.2 hδ.le) ⟨ht.1.le, ht.2⟩ ht.1
  rwa [O.m0] at this

/-- Either there is no return, or there is a first one, which crosses `m = 5/4` transversally. -/
lemma Orbit.firstReturn (O : Orbit e G m u) (h : ∃ t > (0 : ℝ), 5 / 4 ≤ m t) :
    ∃ T > (0 : ℝ), m T = 5 / 4 ∧ (∀ t ∈ Ioo 0 T, m t < 5 / 4) ∧
      (∀ t ∈ Icc 0 T, m t ≤ 5 / 4) ∧ u T < 5 * e := by
  obtain ⟨τ, hτ, hst⟩ := O.start
  set S := {t : ℝ | τ ≤ t ∧ 5 / 4 ≤ m t} with hS
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hm⟩ := h
    refine ⟨t, ?_, hm⟩
    by_contra hc
    exact absurd (hst t ⟨ht, (not_le.1 hc).le⟩) (not_lt.2 hm)
  have hScl : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const O.mcont)
  have hSbdd : BddBelow S := ⟨τ, fun t ht => ht.1⟩
  have hTS : sInf S ∈ S := hScl.csInf_mem hSne hSbdd
  set T := sInf S with hT
  have hTτ : τ ≤ T := hTS.1
  have hT0 : 0 < T := lt_of_lt_of_le hτ hTτ
  have hlt : ∀ t ∈ Ioo 0 T, m t < 5 / 4 := by
    intro t ht
    by_cases htτ : t ≤ τ
    · exact hst t ⟨ht.1, htτ⟩
    · by_contra hc
      have : T ≤ t := csInf_le hSbdd ⟨(not_le.1 htτ).le, not_lt.1 hc⟩
      exact absurd ht.2 (not_lt.2 this)
  have hle : ∀ t ∈ Icc 0 T, m t ≤ 5 / 4 := by
    intro t ht
    have hsub : closure (Ioo 0 T) ⊆ {s | m s ≤ 5 / 4} :=
      closure_minimal (fun s hs => (hlt s hs).le) (isClosed_le O.mcont continuous_const)
    rw [closure_Ioo hT0.ne] at hsub
    exact hsub ht
  have hmT : m T = 5 / 4 := le_antisymm (hle T (right_mem_Icc.2 hT0.le)) hTS.2
  refine ⟨T, hT0, hmT, hlt, hle, ?_⟩
  have hne := O.noeq T hmT
  refine lt_of_le_of_ne (not_lt.1 (fun hgt => ?_)) hne
  have hD : m T * (P e (min (m T) 6) - min (u T) 100000) < 0 := by
    have h1 := P_le e (5 / 4) O.he1 le_rfl
    have h2 : 5 * e < min (u T) 100000 := lt_min hgt (by linarith [O.he1])
    rw [hmT, min_eq_left (by norm_num : (5 / 4 : ℝ) ≤ 6)]
    linarith
  obtain ⟨δ, hδ, H⟩ := near_of _ T (O.Dcont.continuousAt.eventually_lt_const hD)
  set d := min δ (T / 2) with hd
  have hd0 : 0 < d := lt_min hδ (by linarith)
  have hd1 : d ≤ δ := min_le_left _ _
  have hd2 : d ≤ T / 2 := min_le_right _ _
  have ha := strictAnti_of m _ O.dm (T - d) T
    (fun s hs => H s (by linarith [hs.1]) (by linarith [hs.2]))
  have h1 := ha (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (by linarith : T - d < T)
  have h2 := hlt (T - d) ⟨by linarith, by linarith⟩
  linarith

/-- Just before and just after a first return. -/
lemma Orbit.after (O : Orbit e G m u) (T S : ℝ) (hT : 0 < T) (hm : m T = 5 / 4)
    (hlt : ∀ t ∈ Ioo 0 T, m t < 5 / 4) (hle : ∀ t ∈ Icc 0 T, m t ≤ 5 / 4) (huT : u T < 5 * e) :
    (u T < S → ∃ t > (0 : ℝ), (∀ s ∈ Ioc 0 t, m s < 5 / 4) ∧ u t < S) ∧
      (S < u T → ∃ t, 0 ≤ t ∧ 5 / 4 < m t ∧ ∀ s ∈ Icc 0 t, S < u s) := by
  constructor
  · intro h
    obtain ⟨δ, hδ, H⟩ := near_of _ T (O.ucont.continuousAt.eventually_lt_const h)
    set d := min δ (T / 2) with hd
    have hd0 : 0 < d := lt_min hδ (by linarith)
    have hd1 : d ≤ δ := min_le_left _ _
    have hd2 : d ≤ T / 2 := min_le_right _ _
    refine ⟨T - d, by linarith, fun s hs => hlt s ⟨hs.1, by linarith [hs.2]⟩,
      H _ (by linarith) (by linarith)⟩
  · intro h
    have hD : 0 < m T * (P e (min (m T) 6) - min (u T) 100000) := by
      have h1 := P_ge e (5 / 4) (by linarith [O.he0]) (by norm_num) le_rfl
      have h2 : min (u T) 100000 < 5 * e := lt_of_le_of_lt (min_le_left _ _) huT
      rw [hm, min_eq_left (by norm_num : (5 / 4 : ℝ) ≤ 6)]
      linarith
    have hev := (O.Dcont.continuousAt.eventually_const_lt hD).and
      (O.ucont.continuousAt.eventually_const_lt h)
    obtain ⟨δ, hδ, H⟩ := near_of _ T hev
    have ha := strictMono_of m _ O.dm T (T + δ)
      (fun s hs => (H s (by linarith [hs.1]) hs.2).1)
    refine ⟨T + δ, by linarith, ?_, fun s hs => ?_⟩
    · have := ha (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith : T < T + δ)
      rwa [hm] at this
    · by_cases hsT : s ≤ T
      · have := (O.left T hle).1 ⟨hs.1, hsT⟩ (right_mem_Icc.2 hT.le) hsT
        linarith
      · exact (H s (by linarith [not_le.1 hsT]) hs.2).2

/-- At the small end of the parameter interval the orbit never returns. -/
lemma Orbit.low (O : Orbit (1 / 25) G m u) (hG : 3 / 5 < G)
    (logb : phi (1 / 5) (1 / 2) < phi (1 / 5) (3 / 5) + A (9 / 10)) :
    ∀ t > (0 : ℝ), m t < 5 / 4 := by
  have hP : ∀ x : ℝ, x ≤ 5 / 4 → P (1 / 25) x ≤ 1 / 5 := by
    intro x hx
    have := P_le (1 / 25) x (by norm_num) hx
    linarith
  have hDneg : ∀ s, m s ≤ 5 / 4 → 1 / 2 ≤ u s →
      m s * (P (1 / 25) (min (m s) 6) - min (u s) 100000) ≤ -(3 / 10) * m s := by
    intro s h1 h2
    rw [min_eq_left (by linarith : m s ≤ 6)]
    have h3 := hP _ h1
    have h4 : (1 / 2 : ℝ) ≤ min (u s) 100000 := le_min h2 (by norm_num)
    have := mul_le_mul_of_nonneg_left
      (by linarith : P (1 / 25) (m s) - min (u s) 100000 ≤ -(3 / 10)) (O.mpos s).le
    linarith
  have hbar : ∀ T : ℝ, (∀ s ∈ Icc 0 T, 1 / 2 ≤ u s) → ∀ s ∈ Icc 0 T, m s ≤ 5 / 4 := by
    intro T hu
    refine le_of_touch m _ O.dm 0 T _ O.m0.le (fun s hs hms => ?_)
    have h1 := hDneg s hms.le (hu s ⟨hs.1, hs.2.le⟩)
    rw [hms] at h1 ⊢
    linarith
  have hu_half : ∀ T : ℝ, (∀ s ∈ Icc 0 T, 9 / 10 ≤ m s) → ∀ s ∈ Icc 0 T, 1 / 2 < u s := by
    intro T hm9 s hs
    by_contra hc
    push Not at hc
    set W := {x : ℝ | x ∈ Icc 0 T ∧ u x ≤ 1 / 2} with hW
    have hWne : W.Nonempty := ⟨s, hs, hc⟩
    have hWcl : IsClosed W := isClosed_Icc.inter (isClosed_le O.ucont continuous_const)
    have hWbdd : BddBelow W := ⟨0, fun x hx => hx.1.1⟩
    have ht0 : sInf W ∈ W := hWcl.csInf_mem hWne hWbdd
    set t0 := sInf W with ht0d
    have h00 : 0 < t0 := by
      refine lt_of_le_of_ne ht0.1.1 (fun h => ?_)
      have := ht0.2
      rw [← h, O.u0] at this
      linarith
    have hbefore : ∀ x ∈ Ioo 0 t0, 1 / 2 ≤ u x := by
      intro x hx
      by_contra hc'
      have : t0 ≤ x := csInf_le hWbdd
        ⟨⟨hx.1.le, hx.2.le.trans ht0.1.2⟩, (not_le.1 hc').le⟩
      exact absurd hx.2 (not_lt.2 this)
    have hge : ∀ x ∈ Icc 0 t0, 1 / 2 ≤ u x := by
      intro x hx
      have hsub : closure (Ioo 0 t0) ⊆ {y | 1 / 2 ≤ u y} :=
        closure_minimal hbefore (isClosed_le continuous_const O.ucont)
      rw [closure_Ioo h00.ne] at hsub
      exact hsub hx
    have hut0 : u t0 = 1 / 2 :=
      le_antisymm ht0.2 (hge t0 (right_mem_Icc.2 h00.le))
    have hL := hbar t0 hge
    have hH := anti_of (fun x => A (m x) - phi (1 / 5) (u x))
      (fun x => deriv (fun y => A (m y) - phi (1 / 5) (u y)) x) (a := 0) (b := t0)
    have han : AntitoneOn (fun x => A (m x) - phi (1 / 5) (u x)) (Icc 0 t0) := by
      have hd := O.H_deriv t0 (1 / 5) hL
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun x => Q (m x) * (P (1 / 25) (m x) - 1 / 5)) (convex_Icc 0 t0)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
      have hx' : x ∈ Icc 0 t0 := interior_subset hx
      exact mul_nonpos_of_nonneg_of_nonpos (Q_nonneg _ (hL x hx'))
        (by linarith [hP _ (hL x hx')])
    have h1 := han (left_mem_Icc.2 h00.le) (right_mem_Icc.2 h00.le) h00.le
    simp only [O.m0, O.u0, A_top, hut0] at h1
    have h2 : phi (1 / 5) (3 / 5) ≤ phi (1 / 5) G :=
      phi_mono _ _ _ (by norm_num) (by norm_num) hG.le
    have h3 : A (9 / 10) ≤ A (m t0) :=
      A_mono _ _ (by norm_num) (hm9 t0 ht0.1) (hL t0 (right_mem_Icc.2 h00.le))
    linarith
  have hboth : ∀ T : ℝ, (∀ s ∈ Icc 0 T, 9 / 10 ≤ m s) → ∀ s ∈ Icc 0 T,
      m s * (P (1 / 25) (min (m s) 6) - min (u s) 100000) ≤ -(3 / 10) * m s ∧ m s ≤ 5 / 4 := by
    intro T hm9 s hs
    have hu : ∀ x ∈ Icc 0 T, 1 / 2 ≤ u x := fun x hx => (hu_half T hm9 x hx).le
    have h1 := hbar T hu s hs
    exact ⟨hDneg s h1 (hu s hs), h1⟩
  have hdrop : ∃ t, 0 ≤ t ∧ m t ≤ 9 / 10 := by
    by_contra hc
    push Not at hc
    have h9 : ∀ s ∈ Icc (0 : ℝ) 10, 9 / 10 ≤ m s := fun s hs => (hc s hs.1).le
    have han := anti_of (fun s => m s + 27 / 100 * s) _
      (fun s => (O.dm s).add ((hasDerivAt_id s).const_mul (27 / 100 : ℝ))) 0 10 (fun s hs => by
        have h1 := (hboth 10 h9 s hs).1
        have h2 := h9 s hs
        linarith)
    have h1 := han (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 10)
    have h2 := h9 10 (right_mem_Icc.2 (by norm_num))
    simp only [O.m0] at h1
    linarith
  set W := {x : ℝ | 0 ≤ x ∧ m x ≤ 9 / 10} with hW
  have hWcl : IsClosed W :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le O.mcont continuous_const)
  have hWbdd : BddBelow W := ⟨0, fun x hx => hx.1⟩
  have ht1 : sInf W ∈ W := hWcl.csInf_mem hdrop hWbdd
  set t1 := sInf W with ht1d
  have h10 : 0 < t1 := by
    refine lt_of_le_of_ne ht1.1 (fun h => ?_)
    have := ht1.2
    rw [← h, O.m0] at this
    linarith
  have h9 : ∀ s ∈ Icc 0 t1, 9 / 10 ≤ m s := by
    intro x hx
    have hsub : closure (Ioo 0 t1) ⊆ {y | 9 / 10 ≤ m y} := by
      refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const O.mcont)
      show 9 / 10 ≤ m y
      by_contra hc'
      have : t1 ≤ y := csInf_le hWbdd ⟨hy.1.le, (not_le.1 hc').le⟩
      exact absurd hy.2 (not_lt.2 this)
    rw [closure_Ioo h10.ne] at hsub
    exact hsub hx
  have han := strictAnti_of m _ O.dm 0 t1 (fun s hs => by
    have h1 := (hboth t1 h9 s hs).1
    have h2 := h9 s hs
    linarith)
  intro t ht
  by_cases htt : t ≤ t1
  · have := han (left_mem_Icc.2 h10.le) ⟨ht.le, htt⟩ ht
    rwa [O.m0] at this
  · have htt' : t1 ≤ t := (not_le.1 htt).le
    have := le_of_touch m _ O.dm t1 t (9 / 10) ht1.2 (fun s _ hms => by
      rw [hms, min_eq_left (by norm_num : (9 / 10 : ℝ) ≤ 6)]
      have h1 : P (1 / 25) (9 / 10) < 0 := by
        unfold P
        norm_num
      have h2 : 0 < min (u s) 100000 := lt_min (O.upos s) (by norm_num)
      linarith) t (right_mem_Icc.2 htt')
    linarith

/-- At the large end of the parameter interval `u` stays above `13/20` on the left arc. -/
lemma Orbit.high (O : Orbit (1 / 2) G m u) (hG : G ≤ 49 / 10)
    (log17 : phi (17 / 8) (49 / 10) < phi (17 / 8) (13 / 20))
    (T : ℝ) (hL : ∀ t ∈ Icc 0 T, m t ≤ 5 / 4) : ∀ t ∈ Icc 0 T, 13 / 20 < u t := by
  intro t ht
  by_contra hc
  push Not at hc
  have hG0 : 5 / 2 < G := by
    have := O.hG
    linarith
  have h0t : (0 : ℝ) ≤ t := ht.1
  have hex : 13 / 20 ∈ u '' Icc 0 t :=
    intermediate_value_Icc' h0t O.ucont.continuousOn ⟨hc, by rw [O.u0]; linarith⟩
  obtain ⟨s, hs, hus⟩ := hex
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hLs : ∀ x ∈ Icc 0 s, m x ≤ 5 / 4 := fun x hx => hL x ⟨hx.1, hx.2.trans hsT.2⟩
  have hP0 : P (1 / 2) 0 = 17 / 8 := by
    unfold P
    norm_num
  have hmono : MonotoneOn (fun x => A (m x) - phi (17 / 8) (u x)) (Icc 0 s) := by
    have hd := O.H_deriv s (17 / 8) hLs
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => Q (m x) * (P (1 / 2) (m x) - 17 / 8)) (convex_Icc 0 s)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    have hx' : x ∈ Icc 0 s := interior_subset hx
    have := P_ge_zero (1 / 2) (m x) le_rfl (O.mpos x).le (hLs x hx')
    exact mul_nonneg (Q_nonneg _ (hLs x hx')) (by linarith)
  have h1 := hmono (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1) hs.1
  simp only [O.m0, O.u0, A_top, hus] at h1
  have h2 : phi (17 / 8) G ≤ phi (17 / 8) (49 / 10) :=
    phi_mono _ _ _ (by norm_num) (by linarith) hG
  have h3 : A (m s) ≤ 0 := by
    have := A_mono (m s) (5 / 4) (O.mpos s) (hL s hsT) le_rfl
    rwa [A_top] at this
  linarith

end Homoclinic.D

end

section

open Homoclinic Set Filter

namespace Homoclinic.D

noncomputable def clampE (x : ℝ) : ℝ := max 0 (min x 1)

noncomputable def cap (C a : ℝ) : ℝ := min (Real.exp a) C

/-- The globally Lipschitz bounded field, in the variables `(e, ln m, ln u)`. -/
noncomputable def field (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, P (clampE z.1) (cap 6 z.2.1) - cap 100000 z.2.2, -Q (cap 6 z.2.1))

lemma exp_sub_exp_le (L x y : ℝ) (hx : x ≤ L) :
    Real.exp x - Real.exp y ≤ Real.exp L * |x - y| := by
  have h1 := Real.add_one_le_exp (y - x)
  have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  have h4 : Real.exp x * (x - y) ≤ Real.exp L * |x - y| :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos x).le)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (abs_nonneg _))
  linarith

lemma cap_eq (C a : ℝ) (hC : 0 < C) : cap C a = Real.exp (min a (Real.log C)) := by
  unfold cap
  rw [Real.exp_monotone.map_min, Real.exp_log hC]

lemma cap_lip (C x y : ℝ) (hC : 0 < C) : |cap C x - cap C y| ≤ C * |x - y| := by
  rw [cap_eq C x hC, cap_eq C y hC]
  have hm : |min x (Real.log C) - min y (Real.log C)| ≤ |x - y| := by
    have := abs_min_sub_min_le_max x (Real.log C) y (Real.log C)
    simpa using this
  have h1 := exp_sub_exp_le (Real.log C) (min x (Real.log C)) (min y (Real.log C))
    (min_le_right _ _)
  have h2 := exp_sub_exp_le (Real.log C) (min y (Real.log C)) (min x (Real.log C))
    (min_le_right _ _)
  rw [Real.exp_log hC] at h1 h2
  rw [abs_sub_comm (min y (Real.log C))] at h2
  have h3 := mul_le_mul_of_nonneg_left hm hC.le
  rw [abs_le]
  constructor <;> linarith

lemma cap_mem (C a : ℝ) (hC : 0 ≤ C) : 0 ≤ cap C a ∧ cap C a ≤ C :=
  ⟨le_min (Real.exp_pos a).le hC, min_le_right _ _⟩

lemma clampE_mem (x : ℝ) : 0 ≤ clampE x ∧ clampE x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clampE_lip (x y : ℝ) : |clampE x - clampE y| ≤ |x - y| := by
  unfold clampE
  have h1 := abs_max_sub_max_le_abs (min x 1) (min y 1) (0 : ℝ)
  have h2 := abs_min_sub_min_le_max x 1 y 1
  rw [max_comm 0, max_comm 0]
  refine h1.trans (h2.trans ?_)
  simp

lemma P_diff (e e' m m' : ℝ) (he : 0 ≤ e ∧ e ≤ 1) (hm : 0 ≤ m ∧ m ≤ 6)
    (hm' : 0 ≤ m' ∧ m' ≤ 6) : |P e m - P e' m'| ≤ 13 * |e - e'| + 4 * |m - m'| := by
  have key : P e m - P e' m' =
      (25 / 4 - m') * (e - e') + (1 - e - 4 / 25 * (m + m')) * (m - m') := by
    unfold P
    ring
  have h1 : |25 / 4 - m'| ≤ 13 := by
    rw [abs_le]
    constructor <;> linarith [hm'.1, hm'.2]
  have h2 : |1 - e - 4 / 25 * (m + m')| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2, he.1, he.2]
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

lemma Q_diff (m m' : ℝ) (hm : 0 ≤ m ∧ m ≤ 6) (hm' : 0 ≤ m' ∧ m' ≤ 6) :
    |Q m - Q m'| ≤ |m - m'| := by
  have key : Q m - Q m' = 4 / 25 * (m + m' - 25 / 4) * (m - m') := by
    unfold Q
    ring
  have h1 : |4 / 25 * (m + m' - 25 / 4)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]
  rw [key, abs_mul]
  exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (one_mul _).le

lemma field_lip : LipschitzWith 200000 field := by
  refine LipschitzWith.of_dist_le_mul (fun z w => ?_)
  have hd : (0 : ℝ) ≤ dist z w := dist_nonneg
  have h1 : |z.1 - w.1| ≤ dist z w := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |z.2.1 - w.2.1| ≤ dist z w := by
    rw [← Real.dist_eq, Prod.dist_eq (x := z), Prod.dist_eq (x := z.2)]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : |z.2.2 - w.2.2| ≤ dist z w := by
    rw [← Real.dist_eq, Prod.dist_eq (x := z), Prod.dist_eq (x := z.2)]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have he := (clampE_lip z.1 w.1).trans h1
  have hm : |cap 6 z.2.1 - cap 6 w.2.1| ≤ 6 * dist z w :=
    (cap_lip 6 _ _ (by norm_num)).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hu : |cap 100000 z.2.2 - cap 100000 w.2.2| ≤ 100000 * dist z w :=
    (cap_lip 100000 _ _ (by norm_num)).trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  have hP := P_diff (clampE z.1) (clampE w.1) _ _ (clampE_mem z.1)
    (cap_mem 6 z.2.1 (by norm_num)) (cap_mem 6 w.2.1 (by norm_num))
  have hQ := Q_diff _ _ (cap_mem 6 z.2.1 (by norm_num)) (cap_mem 6 w.2.1 (by norm_num))
  have hK : ((200000 : NNReal) : ℝ) = 200000 := by norm_num
  rw [hK, Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · simp only [field, dist_self]
    positivity
  · simp only [field, Real.dist_eq]
    have key : ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) := fun a b c d => by ring
    rw [key]
    refine (abs_sub _ _).trans ?_
    linarith
  · simp only [field, Real.dist_eq]
    rw [neg_sub_neg, abs_sub_comm]
    linarith

lemma field_bound (z : ℝ × ℝ × ℝ) : ‖field z‖ ≤ 200000 := by
  have he := clampE_mem z.1
  have hm := cap_mem 6 z.2.1 (by norm_num)
  have hu := cap_mem 100000 z.2.2 (by norm_num)
  have hP := P_diff (clampE z.1) 0 (cap 6 z.2.1) 0 he hm ⟨le_rfl, by norm_num⟩
  have hQ := Q_diff (cap 6 z.2.1) 0 hm ⟨le_rfl, by norm_num⟩
  have hP0 : P 0 0 = -1 := by
    unfold P
    norm_num
  have hQ0 : Q 0 = 1 := by
    unfold Q
    norm_num
  rw [hP0, sub_zero, sub_zero, abs_of_nonneg he.1, abs_of_nonneg hm.1] at hP
  rw [hQ0, sub_zero, abs_of_nonneg hm.1] at hQ
  rw [abs_le] at hP hQ
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (by simp [field]) (max_le ?_ ?_)
  · simp only [field, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [he.1, he.2, hm.1, hm.2, hu.1, hu.2, hP.1, hP.2]
  · simp only [field, Real.norm_eq_abs, abs_neg, abs_le]
    constructor <;> linarith [hm.1, hm.2, hQ.1, hQ.2]

theorem exists_connection_of
    (exists_flow : ∀ (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : NNReal), LipschitzWith K f →
      ∀ (C : ℝ), (∀ z, ‖f z‖ ≤ C) →
      ∃ Φ : ℝ × ℝ × ℝ → ℝ → ℝ × ℝ × ℝ, (∀ z, Φ z 0 = z) ∧
        (∀ z t, HasDerivAt (Φ z) (f (Φ z t)) t) ∧
        Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => Φ p.1 p.2))
    (endpoint_estimates : ∀ (g₀ g₁ s₁ : ℝ → ℝ), IsUnstable (1 / 25) g₀ →
      IsUnstable (1 / 2) g₁ → IsStable (1 / 2) s₁ →
      3 / 5 < g₀ (5 / 4) ∧ g₁ (5 / 4) ≤ 49 / 10 ∧ s₁ (5 / 4) ≤ 1 / 2)
    (log_b : phi (1 / 5) (1 / 2) < phi (1 / 5) (3 / 5) + A (9 / 10))
    (log_seventeen : phi (17 / 8) (49 / 10) < phi (17 / 8) (13 / 20))
    (g s : ℝ → ℝ → ℝ)
    (hg : ∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), IsUnstable e (g e))
    (hgc : ContinuousOn (fun e => g e (5 / 4)) (Icc (1 / 25) (1 / 2)))
    (hs : ∀ e ∈ Icc (1 / 25 : ℝ) (1 / 2), IsStable e (s e))
    (hsc : ContinuousOn (fun e => s e (5 / 4)) (Icc (1 / 25) (1 / 2))) :
    ∃ e ∈ Icc (1 / 25 : ℝ) (1 / 2), ∃ T > (0 : ℝ), ∃ m u : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt m (m t * (P e (m t) - u t)) t ∧
        HasDerivAt u (-(u t) * Q (m t)) t ∧ 0 < m t ∧ m t ≤ 5 / 4 ∧ 0 < u t) ∧
      m 0 = 5 / 4 ∧ u 0 = g e (5 / 4) ∧ m T = 5 / 4 ∧ u T = s e (5 / 4) := by
  obtain ⟨Φ, hΦ0, hΦd, hΦc⟩ := exists_flow field 200000 field_lip 200000 field_bound
  set X := Icc (1 / 25 : ℝ) (1 / 2) with hX
  have h54 : (5 / 4 : ℝ) ∈ Ico (5 / 4 : ℝ) 5 := ⟨le_rfl, by norm_num⟩
  have h54' : (5 / 4 : ℝ) ∈ Icc (5 / 4 : ℝ) 5 := ⟨le_rfl, by norm_num⟩
  -- initial values
  have hGlo : ∀ x : X, 5 * x.1 < g x.1 (5 / 4) := by
    intro x
    have h := ((hg x.1 x.2).2.2 (5 / 4) h54).1
    have hP : P x.1 (5 / 4) = 5 * x.1 := by
      unfold P
      ring
    rw [hP] at h
    linarith
  have hGhi : ∀ x : X, g x.1 (5 / 4) ≤ 80000 := by
    intro x
    have h := (hg x.1 x.2).1.dist_le_mul (5 / 4) h54' 5 ⟨by norm_num, le_rfl⟩
    rw [(hg x.1 x.2).2.1, Real.dist_eq, Real.dist_eq] at h
    have h1 : |(5 / 4 : ℝ) - 5| = 15 / 4 := by
      rw [abs_of_nonpos (by norm_num)]
      norm_num
    rw [h1] at h
    have h2 := (le_abs_self _).trans h
    have h3 : ((20000 : NNReal) : ℝ) = 20000 := by norm_num
    rw [h3] at h2
    have h4 : x.1 ≤ 1 / 2 := x.2.2
    linarith
  have hGpos : ∀ x : X, 0 < g x.1 (5 / 4) := by
    intro x
    have h1 := hGlo x
    have h2 : 1 / 25 ≤ x.1 := x.2.1
    linarith
  set z0 : X → ℝ × ℝ × ℝ := fun x => (x.1, Real.log (5 / 4), Real.log (g x.1 (5 / 4))) with hz0
  have hz0c : Continuous z0 := by
    have h1 : Continuous (fun x : X => g x.1 (5 / 4)) := hgc.domRestrict
    exact continuous_subtype_val.prodMk
      (continuous_const.prodMk (h1.log (fun x => (hGpos x).ne')))
  set M : X → ℝ → ℝ := fun x t => Real.exp (Φ (z0 x) t).2.1 with hM
  set U : X → ℝ → ℝ := fun x t => Real.exp (Φ (z0 x) t).2.2 with hU
  set S : X → ℝ := fun x => s x.1 (5 / 4) with hS
  have hSc : Continuous S := hsc.domRestrict
  have hSpos : ∀ x : X, 0 < S x := fun x => ((hs x.1 x.2).2.2.1 _ h54').1
  have hflow : Continuous (fun p : X × ℝ => Φ (z0 p.1) p.2) :=
    hΦc.comp ((hz0c.comp continuous_fst).prodMk continuous_snd)
  have hMc : Continuous (fun p : X × ℝ => M p.1 p.2) := hflow.snd.fst.rexp
  have hUc : Continuous (fun p : X × ℝ => U p.1 p.2) := hflow.snd.snd.rexp
  -- the orbits
  have O : ∀ x : X, Orbit x.1 (g x.1 (5 / 4)) (M x) (U x) := by
    intro x
    have he0 : 1 / 25 ≤ x.1 := x.2.1
    have he1 : x.1 ≤ 1 / 2 := x.2.2
    have hZ := hΦd (z0 x)
    have h1 : ∀ t, HasDerivAt (fun r => (Φ (z0 x) r).1) 0 t := fun t => (hZ t).fst
    have hconst : ∀ t, (Φ (z0 x) t).1 = x.1 := by
      intro t
      have := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt)
        (fun r => (h1 r).deriv) t 0
      simpa [hΦ0, hz0] using this
    have hcl : clampE x.1 = x.1 := by
      unfold clampE
      rw [min_eq_left (by linarith : x.1 ≤ 1), max_eq_right (by linarith : 0 ≤ x.1)]
    refine ⟨he0, he1, hGlo x, hGhi x, fun t => Real.exp_pos _, fun t => Real.exp_pos _,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      have h : HasDerivAt (fun r => (Φ (z0 x) r).2.1) (field (Φ (z0 x) t)).2.1 t :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t (hZ t)
      replace h := h.exp
      have h2 : (field (Φ (z0 x) t)).2.1 = P x.1 (min (M x t) 6) - min (U x t) 100000 := by
        simp only [field, cap, hconst, hcl, hM, hU]
      rw [h2] at h
      exact h
    · intro t
      have h : HasDerivAt (fun r => (Φ (z0 x) r).2.2) (field (Φ (z0 x) t)).2.2 t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t (hZ t)
      replace h := h.exp
      have h2 : U x t * -Q (min (M x t) 6) = -(U x t) * Q (min (M x t) 6) := by ring
      rw [← h2]
      exact h
    · simp only [hM, hΦ0, hz0]
      exact Real.exp_log (by norm_num)
    · simp only [hU, hΦ0, hz0]
      exact Real.exp_log (hGpos x)
    · intro t hm hu
      set w : ℝ × ℝ × ℝ := (x.1, Real.log (5 / 4), Real.log (5 * x.1)) with hw
      have h5e : 0 < 5 * x.1 := by linarith
      have hfw : field w = 0 := by
        have c1 : cap 6 (Real.log (5 / 4)) = 5 / 4 := by
          unfold cap
          rw [Real.exp_log (by norm_num), min_eq_left (by norm_num)]
        have c2 : cap 100000 (Real.log (5 * x.1)) = 5 * x.1 := by
          unfold cap
          rw [Real.exp_log h5e, min_eq_left (by linarith)]
        have c3 : P x.1 (5 / 4) - 5 * x.1 = 0 := by
          unfold P
          ring
        have c4 : Q (5 / 4) = 0 := by
          unfold Q
          ring
        simp only [field, hw, c1, c2, c3, c4, hcl, neg_zero]
        rfl
      have hZt : Φ (z0 x) t = w := by
        have ha : (Φ (z0 x) t).2.1 = Real.log (5 / 4) := by
          rw [← hm]
          exact (Real.log_exp _).symm
        have hb : (Φ (z0 x) t).2.2 = Real.log (5 * x.1) := by
          rw [← hu]
          exact (Real.log_exp _).symm
        exact Prod.ext (hconst t) (Prod.ext ha hb)
      have heq : Φ (z0 x) = fun _ => w := by
        refine ODE_solution_unique_univ (v := fun _ => field) (s := fun _ => univ)
          (K := 200000) (t₀ := t) (fun _ => field_lip.lipschitzOnWith)
          (fun r => ⟨hZ r, mem_univ _⟩) (fun r => ⟨?_, mem_univ _⟩) hZt
        rw [hfw]
        exact hasDerivAt_const r w
      have h0 := congrFun heq 0
      rw [hΦ0] at h0
      have h3 : Real.log (g x.1 (5 / 4)) = Real.log (5 * x.1) := congrArg (fun p => p.2.2) h0
      have h4 := Real.log_injOn_pos (hGpos x) h5e h3
      have h5 := hGlo x
      linarith
  -- the two shooting sets
  set SA : Set X := {x | ∃ T, 0 ≤ T ∧ 5 / 4 < M x T ∧ ∀ t ∈ Icc 0 T, S x < U x t} with hSA
  set SB : Set X := {x | ∃ T > (0 : ℝ), (∀ t ∈ Ioc 0 T, M x t < 5 / 4) ∧ U x T < S x} with hSB
  have hsec : ∀ T : ℝ, Continuous (fun x : X => (x, T)) := fun T =>
    continuous_id.prodMk continuous_const
  have hAopen : IsOpen SA := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨T, hT, h1, h2⟩
    have e1 : ∀ᶠ y in nhds x, 5 / 4 < M y T :=
      (hMc.comp (hsec T)).continuousAt.eventually_const_lt h1
    have e2 : ∀ᶠ y in nhds x, ∀ t ∈ Icc 0 T, S y < U y t := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => ?_)
      exact (isOpen_lt (hSc.comp continuous_fst) hUc).mem_nhds (h2 t ht)
    filter_upwards [e1, e2] with y h3 h4
    exact ⟨T, hT, h3, h4⟩
  have hBopen : IsOpen SB := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨T, hT, h1, h2⟩
    set D : X × ℝ → ℝ := fun p =>
      M p.1 p.2 * (P p.1.1 (min (M p.1 p.2) 6) - min (U p.1 p.2) 100000) with hD
    have hDc : Continuous D := by
      have c1 : Continuous (fun p : X × ℝ => (p.1.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      simp only [hD]
      unfold P
      fun_prop
    have hD0 : D (x, 0) < 0 := by
      have h3 : D (x, 0) = 5 / 4 * (P x.1 (5 / 4) - g x.1 (5 / 4)) := by
        simp only [hD, (O x).m0, (O x).u0]
        rw [min_eq_left (by norm_num : (5 / 4 : ℝ) ≤ 6),
          min_eq_left (by linarith [hGhi x] : g x.1 (5 / 4) ≤ 100000)]
      have h4 := P_le x.1 (5 / 4) x.2.2 le_rfl
      have h5 := hGlo x
      rw [h3]
      linarith
    have hnb : ∀ᶠ p in nhds (x, (0 : ℝ)), D p < 0 := hDc.continuousAt.eventually_lt_const hD0
    rw [nhds_prod_eq] at hnb
    obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hnb
    obtain ⟨τ, hτ, Hτ⟩ := near_of pb 0 hpb
    have e2 : ∀ᶠ y in nhds x, ∀ t ∈ Icc τ T, M y t < 5 / 4 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht => ?_)
      exact (isOpen_lt hMc continuous_const).mem_nhds (h1 t ⟨lt_of_lt_of_le hτ ht.1, ht.2⟩)
    have e3 : ∀ᶠ y in nhds x, U y T < S y :=
      (isOpen_lt (hUc.comp (hsec T)) hSc).mem_nhds h2
    filter_upwards [hpa, e2, e3] with y h3 h4 h5
    refine ⟨T, hT, fun t ht => ?_, h5⟩
    by_cases htτ : t ≤ τ
    · have ha := strictAnti_of (M y) _ (O y).dm 0 τ (fun r hr =>
        hpab h3 (Hτ r (by linarith [hr.1]) (by linarith [hr.2])))
      have := ha (left_mem_Icc.2 hτ.le) ⟨ht.1.le, htτ⟩ ht.1
      rwa [(O y).m0] at this
    · exact h4 t ⟨(not_le.1 htτ).le, ht.2⟩
  have hdisj : ∀ x, x ∈ SA → x ∈ SB → False := by
    rintro x ⟨TA, hTA, hm, hu⟩ ⟨TB, hTB, hmB, huB⟩
    by_cases h : TA ≤ TB
    · rcases hTA.eq_or_lt with h0 | h0
      · rw [← h0, (O x).m0] at hm
        exact lt_irrefl _ hm
      · exact absurd (hmB TA ⟨h0, h⟩) (not_lt.2 hm.le)
    · exact absurd (hu TB ⟨hTB.le, (not_le.1 h).le⟩) (not_lt.2 huB.le)
  have hnoret : ∀ x : X, (∀ t > (0 : ℝ), M x t < 5 / 4) → x ∈ SB := by
    intro x h
    obtain ⟨t, ht, hu⟩ := (O x).noReturn h (S x) (hSpos x)
    exact ⟨t, ht, fun r hr => h r hr.1, hu⟩
  -- the endpoints
  have hlo : (1 / 25 : ℝ) ∈ X := ⟨le_rfl, by norm_num⟩
  have hhi : (1 / 2 : ℝ) ∈ X := ⟨by norm_num, le_rfl⟩
  have hend := endpoint_estimates (g (1 / 25)) (g (1 / 2)) (s (1 / 2))
    (hg _ hlo) (hg _ hhi) (hs _ hhi)
  have hBne : (⟨1 / 25, hlo⟩ : X) ∈ SB := by
    have Ol : Orbit (1 / 25) (g (1 / 25) (5 / 4)) (M ⟨1 / 25, hlo⟩) (U ⟨1 / 25, hlo⟩) :=
      O ⟨1 / 25, hlo⟩
    exact hnoret _ (Ol.low hend.1 log_b)
  have hAne : (⟨1 / 2, hhi⟩ : X) ∈ SA := by
    set x : X := ⟨1 / 2, hhi⟩ with hx
    have Oh : Orbit (1 / 2) (g (1 / 2) (5 / 4)) (M x) (U x) := O x
    have hSle : S x ≤ 1 / 2 := hend.2.2
    have hret : ∃ t > (0 : ℝ), 5 / 4 ≤ M x t := by
      by_contra hc
      push Not at hc
      obtain ⟨t, ht, hu⟩ := Oh.noReturn hc (13 / 20) (by norm_num)
      have hL : ∀ r ∈ Icc 0 t, M x r ≤ 5 / 4 := by
        intro r hr
        rcases hr.1.eq_or_lt with h0 | h0
        · rw [← h0, Oh.m0]
        · exact (hc r h0).le
      have := Oh.high hend.2.1 log_seventeen t hL t ⟨ht.le, le_rfl⟩
      linarith
    obtain ⟨T, hT, hmT, hlt, hle, huT⟩ := Oh.firstReturn hret
    have h1 := Oh.high hend.2.1 log_seventeen T hle T ⟨hT.le, le_rfl⟩
    exact (Oh.after T (S x) hT hmT hlt hle huT).2 (by linarith)
  -- connectedness
  have hconn : ∃ x : X, x ∉ SA ∧ x ∉ SB := by
    by_contra hc
    have hcov : (univ : Set X) ⊆ SA ∪ SB := by
      intro x _
      by_contra h
      exact hc ⟨x, fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩
    have : PreconnectedSpace X := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨x, -, ha, hb⟩ := isPreconnected_univ SA SB hAopen hBopen hcov
      ⟨_, mem_univ _, hAne⟩ ⟨_, mem_univ _, hBne⟩
    exact hdisj x ha hb
  obtain ⟨x, hxA, hxB⟩ := hconn
  have hret : ∃ t > (0 : ℝ), 5 / 4 ≤ M x t := by
    by_contra hc
    push Not at hc
    exact hxB (hnoret x hc)
  obtain ⟨T, hT, hmT, hlt, hle, huT⟩ := (O x).firstReturn hret
  have haft := (O x).after T (S x) hT hmT hlt hle huT
  have huS : U x T = S x := by
    rcases lt_trichotomy (U x T) (S x) with h | h | h
    · exact absurd (haft.1 h) hxB
    · exact h
    · exact absurd (haft.2 h) hxA
  refine ⟨x.1, x.2, T, hT, M x, U x, fun t ht => ?_, (O x).m0, (O x).u0, hmT, huS⟩
  obtain ⟨-, h1, h2⟩ := ((O x).left T hle).2 t ht
  exact ⟨h1, h2, (O x).mpos t, hle t ht, (O x).upos t⟩

end Homoclinic.D

end

theorem Homoclinic.exists_homoclinic : ∃ (i : Fin 7) (k : Fin 4 → ℝ), (∀ j, 0 < k j) ∧
    ∃ x y : ℝ → ℝ, IsHomoclinic (network i) k x y := by
  obtain ⟨g, hg, hgc⟩ := Homoclinic.exists_unstable
  obtain ⟨s, hs, hsc⟩ := Homoclinic.exists_stable
  obtain ⟨e, he, T, hT, m, u, h, h0, hu0, h1, hu1⟩ := Homoclinic.D.exists_connection_of
    (fun f K hf C hC => Homoclinic.exists_flow f K hf C hC) Homoclinic.endpoint_estimates Homoclinic.C.log_b
    Homoclinic.C.log_seventeen g s hg hgc hs hsc
  have he0 : 0 < e := lt_of_lt_of_le (by norm_num) he.1
  refine ⟨0, ![1, 1, 25 * e / 4, 25 * e ^ 2 / 8], ?_,
    Homoclinic.homoclinic_of_connection e he (g e) (s e) (hg e he) (hs e he) T hT m u h h0 hu0 h1 hu1⟩
  intro j
  fin_cases j <;> simp <;> positivity

theorem OMA.solution : type_of% @OMA.S_four_reaction_networks_homoclinic_orbit.main := Homoclinic.exists_homoclinic
