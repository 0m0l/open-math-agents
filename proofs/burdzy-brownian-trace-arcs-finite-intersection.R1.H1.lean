import OMAReductions.R_burdzy_brownian_trace_arcs_finite_intersection_R1
import Mathlib

-- Step burdzy-brownian-trace-arcs-finite-intersection.R1.H1
-- Credit: @longvvy

/-!
# Boundary Accessibility of Complementary Domains of Planar Peano Continua

We prove `OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1.H1`:
for any planar Peano continuum `K = range γ` (`γ : I → Plane` continuous), any point `x ∉ K`,
and any `z ∈ closure (pathComponentIn Kᶜ x)`, there exists a path `p : Path x z` with
`∀ t : I, t ≠ 1 → p t ∉ K`.

## Proof Outline (Elementary, Self-Contained)
1. **Angle Lifts & 2D Continuous Rectangle Crossing Lemma**:
   Every continuous nonvanishing map `I → ℂ` or `I × I → ℂ` admits a continuous real angle lift
   `θ` with `c = ‖c‖ * exp (θ * I)`, unique up to a constant multiple of `2π`. Comparing the
   square lift of `H(s, t) = f(s) - g(t)` against explicit closed-half-plane `Complex.arg` lifts
   along the four sides of `I × I` yields `0 = 2π`, proving that any continuous bottom-to-top
   path and left-to-right path in a rectangle `[a, b] × [c, d]` must intersect.
2. **Simple Annulus Crossings & Finite Crossing Components**:
   In any open connected subset of `ℂ`, any two distinct points are joined by an injective
   piecewise-linear path. Trimming `M` paths from distinct components `W₁, ..., W_M` of
   `U ∩ B(z, R)` that reach `B(z, r)` (`0 < r < R < ‖x - z‖`) gives `M` pairwise disjoint
   injective crossings of the closed annulus `{r ≤ ‖w - z‖ ≤ r₂}`. Lifting them to periodic
   curves `(Θ n, Ρ n)` (`n : ℤ`) in the strip `ℝ × [r, r₂]` and applying the Rectangle Crossing
   Lemma produces `M` points `k₁, ..., k_M ∈ K` on the middle circle `‖w - z‖ = (r + r₂) / 2`
   such that no subarc of `γ` can pass between `k_i` and `k_j` (`i ≠ j`) without leaving the
   open annulus. By uniform continuity of `γ` on `I`, `M` is uniformly bounded.
3. **König's Lemma & Infinite Path Stitching**:
   Using radii `R_n = R₀ / 2^n`, the components of `U ∩ B(z, R_n)` meeting `B(z, R_{n+1})` form
   an infinite finitely-branching tree. König's lemma yields a nested sequence `V₀ ⊇ V₁ ⊇ ⋯`
   with points `x_n ∈ V_n ∩ B(z, R_{n+1})` and connecting paths `p_{n+1}` in `V_n ⊆ U ∩ B(z, R_n)`.
   Concatenating `p₀, p₁, p₂, ...` on `[0, 1/2], [1/2, 3/4], ...` with endpoint `z` at `t = 1`
   gives the desired continuous access path.
-/

namespace OMA.PeanoAccessibility

noncomputable section

open Set Topology Metric Filter
open scoped unitInterval

/-! ### Section 1: Angle Lifts and the 2D Continuous Rectangle Crossing Lemma -/

private lemma exp_mul_I_eq_iff (a b : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) ↔
      ∃ k : ℤ, a - b = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h1 : ((a - b : ℝ) : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    have h2 : ((a - b : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := mul_right_cancel₀ hI h1
    exact_mod_cast h2
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : ((a - b : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by exact_mod_cast hk
    have h2 : ((a : ℂ) - (b : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have := congrArg (· * Complex.I) h1
      push_cast at this
      linear_combination this
    linear_combination h2

private lemma mem_slitPlane_of_nonneg_re {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hre.eq_or_lt with h0 | hpos
  · right
    intro him
    exact hz (Complex.ext h0.symm him)
  · exact Or.inl hpos

private lemma re_div_pos_of_norm_sub_lt {z w : ℂ} (hw : w ≠ 0) (h : ‖z - w‖ < ‖w‖) :
    0 < (z / w).re := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : ‖z / w - 1‖ < 1 := by
    have heq : z / w - 1 = (z - w) / w := by field_simp [hw]
    rw [heq, norm_div]
    exact (div_lt_one hw_pos).mpr h
  have h2 : |(z / w).re - 1| < 1 := by
    calc
      |(z / w).re - 1| = |(z / w - 1).re| := by simp
      _ ≤ ‖z / w - 1‖ := Complex.abs_re_le_norm _
      _ < 1 := h1
  linarith [(abs_lt.mp h2).1]

private lemma arg_mul_neg_I_of_quadrant1 {w : ℂ} (hw : w ≠ 0)
    (hre : 0 ≤ w.re) (him : 0 ≤ w.im) :
    Complex.arg w = Real.pi / 2 + Complex.arg (-Complex.I * w) := by
  have h1 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him
  have h2 : Complex.arg w ≤ Real.pi / 2 := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)).2
  have hnw_re : 0 ≤ (-Complex.I * w).re := by simp [him]
  have hnw_im : (-Complex.I * w).im ≤ 0 := by simp [hre]
  have h3 : -(Real.pi / 2) ≤ Complex.arg (-Complex.I * w) :=
    (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hnw_re)).1
  have h4 : Complex.arg (-Complex.I * w) ≤ 0 := by
    rcases hnw_im.eq_or_lt with h0 | hlt
    · have hpos_re : 0 < (-Complex.I * w).re := by
        apply lt_of_le_of_ne hnw_re
        intro hre0
        have : -Complex.I * w = 0 := Complex.ext hre0.symm h0
        exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw this
      have heq_real : -Complex.I * w = ((-Complex.I * w).re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0)
      rw [heq_real, Complex.arg_ofReal_of_nonneg hpos_re.le]
    · exact (Complex.arg_neg_iff.mpr hlt).le
  have hexp :
      Complex.exp ((Complex.arg w : ℂ) * Complex.I) =
        Complex.exp (((Real.pi / 2 + Complex.arg (-Complex.I * w) : ℝ) : ℂ) * Complex.I) := by
    have hnorm : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    have hnorm_nw : ‖-Complex.I * w‖ = ‖w‖ := by simp
    have ha := Complex.norm_mul_exp_arg_mul_I w
    have hb := Complex.norm_mul_exp_arg_mul_I (-Complex.I * w)
    rw [hnorm_nw] at hb
    have hpi : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
    apply mul_left_cancel₀ hnorm
    rw [ha]
    push_cast
    rw [add_mul, Complex.exp_add, hpi]
    calc
      w = Complex.I * (-Complex.I * w) := by
            rw [← mul_assoc]
            simp
      _ = Complex.I * ((‖w‖ : ℂ) * Complex.exp ((Complex.arg (-Complex.I * w) : ℂ) * Complex.I)) := by
            rw [hb]
      _ = (‖w‖ : ℂ) * (Complex.I * Complex.exp ((Complex.arg (-Complex.I * w) : ℂ) * Complex.I)) := by
            ring
  obtain ⟨k, hk⟩ := (exp_mul_I_eq_iff _ _).mp hexp
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_lt : |(k : ℝ)| < 1 := by
    have habs : |Complex.arg w - (Real.pi / 2 + Complex.arg (-Complex.I * w))| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith
    rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
    nlinarith
  have hk0 : k = 0 := by
    have hk1 : |k| < 1 := by exact_mod_cast hk_lt
    rcases abs_lt.mp hk1 with ⟨hlo, hhi⟩
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, neg_mul] at hk
  rw [neg_mul]
  linarith

private lemma lift_diff_const {c : I → ℂ} (hne : ∀ t, c t ≠ 0)
    {θ₁ θ₂ : I → ℝ} (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (h1 : ∀ t, (‖c t‖ : ℂ) * Complex.exp ((θ₁ t : ℂ) * Complex.I) = c t)
    (h2 : ∀ t, (‖c t‖ : ℂ) * Complex.exp ((θ₂ t : ℂ) * Complex.I) = c t) :
    ∃ k : ℤ, ∀ t, θ₁ t - θ₂ t = (k : ℝ) * (2 * Real.pi) := by
  have hex : ∀ t : I, ∃ k : ℤ, θ₁ t - θ₂ t = (k : ℝ) * (2 * Real.pi) := by
    intro t
    rw [← exp_mul_I_eq_iff]
    have hnorm : (‖c t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hne t)
    exact mul_left_cancel₀ hnorm ((h1 t).trans (h2 t).symm)
  let f : I → ℝ := fun t => (θ₁ t - θ₂ t) / (2 * Real.pi)
  have hf_cont : Continuous f := (hθ₁.sub hθ₂).div_const _
  obtain ⟨k₀, hk₀⟩ := hex 0
  have hf0 : f 0 = (k₀ : ℝ) := by
    dsimp only [f]
    rw [hk₀, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  refine ⟨k₀, fun t => ?_⟩
  have hft : f t = (k₀ : ℝ) := by
    by_contra hne_t
    have hconn : IsPreconnected (range f) := by
      rw [← image_univ]
      exact isPreconnected_univ.image f hf_cont.continuousOn
    have hmem0 : (k₀ : ℝ) ∈ range f := ⟨0, hf0⟩
    have hmemt : f t ∈ range f := ⟨t, rfl⟩
    obtain ⟨k₁, hk₁⟩ := hex t
    have hft_int : f t = (k₁ : ℝ) := by
      dsimp only [f]
      rw [hk₁, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    have hkk : k₀ ≠ k₁ := fun h => hne_t (hft_int.trans (by exact_mod_cast h.symm))
    have hmid : ∃ x : ℝ, (¬ ∃ m : ℤ, x = (m : ℝ)) ∧
        ((k₀ : ℝ) < x ∧ x < (k₁ : ℝ) ∨ (k₁ : ℝ) < x ∧ x < (k₀ : ℝ)) := by
      rcases lt_or_gt_of_ne hkk with hlt | hgt
      · refine ⟨(k₀ : ℝ) + 1 / 2, ?_, Or.inl ⟨by linarith, by
          have : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
          linarith⟩⟩
        rintro ⟨m, hm⟩
        have h2 : (2 * k₀ + 1 : ℤ) = 2 * m := by
          have : ((2 * k₀ + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · refine ⟨(k₁ : ℝ) + 1 / 2, ?_, Or.inr ⟨by linarith, by
          have : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hgt
          linarith⟩⟩
        rintro ⟨m, hm⟩
        have h2 : (2 * k₁ + 1 : ℤ) = 2 * m := by
          have : ((2 * k₁ + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    obtain ⟨x, hx_nint, hx_btwn⟩ := hmid
    have hx_in : x ∈ range f := by
      rcases hx_btwn with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact hconn.ordConnected.out hmem0 (hft_int ▸ hmemt) ⟨hlo.le, hhi.le⟩
      · exact hconn.ordConnected.out (hft_int ▸ hmemt) hmem0 ⟨hlo.le, hhi.le⟩
    obtain ⟨s, hs⟩ := hx_in
    obtain ⟨m, hm⟩ := hex s
    apply hx_nint
    refine ⟨m, ?_⟩
    rw [← hs]
    dsimp only [f]
    rw [hm, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  dsimp only [f] at hft
  exact (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hft

private lemma mul_exp_arg_div_eq {z w : ℂ} {θ : ℝ} (hw : w ≠ 0)
    (hθ : (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = w) :
    (‖z‖ : ℂ) * Complex.exp (((θ + Complex.arg (z / w) : ℝ) : ℂ) * Complex.I) = z := by
  have hnorm_w : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  have hdiv := Complex.norm_mul_exp_arg_mul_I (z / w)
  rw [norm_div] at hdiv
  push_cast
  rw [add_mul, Complex.exp_add]
  calc
    (‖z‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((Complex.arg (z / w) : ℂ) * Complex.I))
        = ((‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (((‖z‖ / ‖w‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (z / w) : ℂ) * Complex.I)) := by
          push_cast
          field_simp [hnorm_w]
    _ = w * (z / w) := by rw [hθ, hdiv]
    _ = z := mul_div_cancel₀ z hw

private lemma angle_lift_interval {c : I → ℂ} (hc : Continuous c) (hne : ∀ t, c t ≠ 0) :
    ∃ θ : I → ℝ, Continuous θ ∧
      ∀ t, (‖c t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = c t := by
  have hcomp : IsCompact (univ : Set I) := isCompact_univ
  obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMinOn ⟨0, mem_univ _⟩ hc.norm.continuousOn
  set m : ℝ := ‖c t₀‖
  have hm : 0 < m := norm_pos_iff.mpr (hne t₀)
  have huc : UniformContinuous c := CompactSpace.uniformContinuous_of_continuous hc
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc m hm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ
    linarith
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNreal]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  have hstep : ∀ s t : I, |s.1 - t.1| ≤ 1 / (N : ℝ) → 0 < (c t / c s).re := by
    intro s t hst
    apply re_div_pos_of_norm_sub_lt (hne s)
    have hd : dist t s < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      exact hst.trans_lt hinv_lt
    have hcs := hdist hd
    rw [dist_eq_norm] at hcs
    exact hcs.trans_le (ht₀ (mem_univ s))
  -- Build continuous lifts on [0, k/N] by induction on k ≤ N.
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ θ : I → ℝ, ContinuousOn θ {t : I | t.1 ≤ (k : ℝ) / (N : ℝ)} ∧
        ∀ t : I, t.1 ≤ (k : ℝ) / (N : ℝ) →
          (‖c t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = c t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Complex.arg (c 0), continuousOn_const, fun t ht => ?_⟩
      have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
      subst ht0
      exact Complex.norm_mul_exp_arg_mul_I (c 0)
    | succ k ih =>
      intro hkN
      obtain ⟨θ, hθ_cont, hθ_eq⟩ := ih (Nat.le_of_succ_le hkN)
      let a : ℝ := (k : ℝ) / (N : ℝ)
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNreal.le
      have ha1 : a ≤ 1 := (div_le_one hNreal).mpr (by exact_mod_cast (Nat.le_of_succ_le hkN))
      let t_a : I := ⟨a, ha0, ha1⟩
      let θ' : I → ℝ := fun t =>
        if t.1 ≤ a then θ t else θ t_a + Complex.arg (c t / c t_a)
      have hagree : θ t_a = θ t_a + Complex.arg (c t_a / c t_a) := by
        rw [div_self (hne t_a), Complex.arg_one, add_zero]
      have hpiece2_cont : ContinuousOn (fun t : I => θ t_a + Complex.arg (c t / c t_a))
          {t : I | a ≤ t.1 ∧ t.1 ≤ b} := by
        intro t ht
        have hre : 0 < (c t / c t_a).re := by
          apply hstep t_a t
          rw [abs_le]
          have hba : b - a = 1 / (N : ℝ) := by
            dsimp only [a, b]
            push_cast
            ring
          constructor <;> linarith [ht.1, ht.2]
        have hslit : c t / c t_a ∈ Complex.slitPlane := Or.inl hre
        have hca : ContinuousAt (fun u : I => θ t_a + Complex.arg (c u / c t_a)) t :=
          continuousAt_const.add
            ((Complex.continuousAt_arg hslit).comp (f := fun u : I => c u / c t_a)
              (hc.continuousAt.div_const (c t_a)))
        exact hca.continuousWithinAt
      have hS1 : IsClosed {t : I | t.1 ≤ a} :=
        isClosed_le continuous_subtype_val continuous_const
      have hS2 : IsClosed {t : I | a ≤ t.1 ∧ t.1 ≤ b} :=
        (isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)
      have hθ'_S1 : ContinuousOn θ' {t : I | t.1 ≤ a} :=
        hθ_cont.congr (fun t ht => if_pos ht)
      have hθ'_S2 : ContinuousOn θ' {t : I | a ≤ t.1 ∧ t.1 ≤ b} := by
        refine hpiece2_cont.congr fun t ht => ?_
        dsimp only [θ']
        by_cases hle : t.1 ≤ a
        · rw [if_pos hle]
          have hta : t = t_a := Subtype.ext (le_antisymm hle ht.1)
          rw [hta]
          exact hagree
        · rw [if_neg hle]
      have hunion : {t : I | t.1 ≤ b} ⊆ {t : I | t.1 ≤ a} ∪ {t : I | a ≤ t.1 ∧ t.1 ≤ b} := by
        intro t ht
        rcases le_total t.1 a with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, ht⟩
      refine ⟨θ', (hθ'_S1.union_of_isClosed hθ'_S2 hS1 hS2).mono hunion, fun t ht => ?_⟩
      dsimp only [θ']
      split_ifs with hle
      · exact hθ_eq t hle
      · exact mul_exp_arg_div_eq (hne t_a) (hθ_eq t_a le_rfl)
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := hind N le_rfl
  have huniv : {t : I | t.1 ≤ (N : ℝ) / (N : ℝ)} = univ := by
    ext t
    simp [div_self hNreal.ne', t.2.2]
  rw [huniv, continuousOn_univ] at hθ_cont
  exact ⟨θ, hθ_cont, fun t => hθ_eq t (by rw [div_self hNreal.ne']; exact t.2.2)⟩

private lemma angle_lift_square {H : I × I → ℂ} (hH : Continuous H) (hne : ∀ p, H p ≠ 0) :
    ∃ θ : I × I → ℝ, Continuous θ ∧
      ∀ p, (‖H p‖ : ℂ) * Complex.exp ((θ p : ℂ) * Complex.I) = H p := by
  have hbot_cont : Continuous (fun s : I => H (s, 0)) := hH.comp (continuous_id.prodMk continuous_const)
  obtain ⟨θ₀, hθ₀_cont, hθ₀_eq⟩ := angle_lift_interval hbot_cont (fun s => hne (s, 0))
  have hvert : ∀ s : I, ∃ φ : I → ℝ, Continuous φ ∧ φ 0 = θ₀ s ∧
      ∀ t, (‖H (s, t)‖ : ℂ) * Complex.exp ((φ t : ℂ) * Complex.I) = H (s, t) := by
    intro s
    have hs_cont : Continuous (fun t : I => H (s, t)) :=
      hH.comp (continuous_const.prodMk continuous_id)
    obtain ⟨φ, hφ_cont, hφ_eq⟩ := angle_lift_interval hs_cont (fun t => hne (s, t))
    have hexp : Complex.exp ((θ₀ s : ℂ) * Complex.I) = Complex.exp ((φ 0 : ℂ) * Complex.I) := by
      have hnorm : (‖H (s, 0)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hne (s, 0))
      exact mul_left_cancel₀ hnorm ((hθ₀_eq s).trans (hφ_eq 0).symm)
    obtain ⟨k, hk⟩ := (exp_mul_I_eq_iff _ _).mp hexp
    refine ⟨fun t => φ t + (k : ℝ) * (2 * Real.pi), hφ_cont.add continuous_const, ?_, fun t => ?_⟩
    · linarith
    · push_cast
      rw [add_mul, Complex.exp_add]
      have h1 : Complex.exp ((k : ℂ) * (2 * Real.pi) * Complex.I) = 1 := by
        rw [show (k : ℂ) * (2 * Real.pi) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      rw [h1, mul_one]
      exact hφ_eq t
  choose φ hφ_cont hφ0 hφ_eq using hvert
  let θ : I × I → ℝ := fun p => φ p.1 p.2
  refine ⟨θ, ?_, fun p => hφ_eq p.1 p.2⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, t₀⟩
  obtain ⟨p_min, _, hp_min⟩ :=
    (isCompact_univ : IsCompact (univ : Set (I × I))).exists_isMinOn ⟨(0, 0), mem_univ _⟩
      hH.norm.continuousOn
  set m : ℝ := ‖H p_min‖
  have hm : 0 < m := norm_pos_iff.mpr (hne p_min)
  have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous hH
  obtain ⟨δ₁, hδ₁, hdist₁⟩ := Metric.uniformContinuous_iff.mp huc m hm
  obtain ⟨δ₂, hδ₂, hdist₂⟩ := Metric.continuousAt_iff.mp (hθ₀_cont.continuousAt (x := s₀))
    (Real.pi / 2) (by positivity)
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hre_pos : ∀ s : I, dist s s₀ < δ → ∀ t : I, 0 < (H (s, t) / H (s₀, t)).re := by
    intro s hs t
    apply re_div_pos_of_norm_sub_lt (hne (s₀, t))
    have hd : dist (s, t) (s₀, t) < δ₁ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hs.trans_le (min_le_left _ _)) hδ₁
    have hHs := hdist₁ hd
    rw [dist_eq_norm] at hHs
    exact hHs.trans_le (hp_min (mem_univ (s₀, t)))
  have hformula : ∀ s : I, dist s s₀ < δ → ∀ t : I,
      θ (s, t) = θ (s₀, t) + Complex.arg (H (s, t) / H (s₀, t)) := by
    intro s hs
    let ψ₁ : I → ℝ := fun t => θ (s, t)
    let ψ₂ : I → ℝ := fun t => θ (s₀, t) + Complex.arg (H (s, t) / H (s₀, t))
    have hψ₁ : Continuous ψ₁ := hφ_cont s
    have hψ₂ : Continuous ψ₂ := by
      refine (hφ_cont s₀).add ?_
      rw [continuous_iff_continuousAt]
      intro t
      have hslit : H (s, t) / H (s₀, t) ∈ Complex.slitPlane := Or.inl (hre_pos s hs t)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => H (s, u) / H (s₀, u))
        ((hH.comp (continuous_const.prodMk continuous_id)).continuousAt.div
          (hH.comp (continuous_const.prodMk continuous_id)).continuousAt (hne (s₀, t)))
    have heq₂ : ∀ t, (‖H (s, t)‖ : ℂ) * Complex.exp ((ψ₂ t : ℂ) * Complex.I) = H (s, t) :=
      fun t => mul_exp_arg_div_eq (hne (s₀, t)) (hφ_eq s₀ t)
    obtain ⟨k, hk⟩ := lift_diff_const (fun t => hne (s, t)) hψ₁ hψ₂ (hφ_eq s) heq₂
    have hk0_eq := hk 0
    dsimp only [ψ₁, ψ₂, θ] at hk0_eq
    rw [hφ0 s, hφ0 s₀] at hk0_eq
    have harg_lt : |Complex.arg (H (s, 0) / H (s₀, 0))| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos s hs 0))
    have hθ_lt : |θ₀ s - θ₀ s₀| < Real.pi / 2 := by
      simpa [Real.dist_eq] using hdist₂ (hs.trans_le (min_le_right _ _))
    have habs : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← hk0_eq]
      have htri : |θ₀ s - (θ₀ s₀ + Complex.arg (H (s, 0) / H (s₀, 0)))| ≤
          |θ₀ s - θ₀ s₀| + |Complex.arg (H (s, 0) / H (s₀, 0))| := by
        simpa [sub_add_eq_sub_sub] using abs_sub (θ₀ s - θ₀ s₀) (Complex.arg (H (s, 0) / H (s₀, 0)))
      linarith [Real.pi_pos]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
    have hk_zero : k = 0 := by
      have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hk1 : |k| < 1 := by exact_mod_cast this
      rcases abs_lt.mp hk1 with ⟨hlo, hhi⟩
      omega
    intro t
    have hkt := hk t
    rw [hk_zero] at hkt
    simp at hkt
    linarith
  have hnbhd : {p : I × I | dist p.1 s₀ < δ} ∈ 𝓝 (s₀, t₀) :=
    (continuousAt_fst (p := (s₀, t₀))).preimage_mem_nhds (Metric.ball_mem_nhds s₀ hδ)
  have hcont_rhs : ContinuousAt (fun p : I × I => θ (s₀, p.2) + Complex.arg (H p / H (s₀, p.2))) (s₀, t₀) := by
    refine ((hφ_cont s₀).comp continuous_snd).continuousAt.add ?_
    have hslit : H (s₀, t₀) / H (s₀, t₀) ∈ Complex.slitPlane := by
      rw [div_self (hne (s₀, t₀))]
      exact Complex.one_mem_slitPlane
    have h2 : Continuous (fun p : I × I => H (s₀, p.2)) :=
      hH.comp (continuous_const.prodMk continuous_snd)
    exact (Complex.continuousAt_arg hslit).comp (f := fun p : I × I => H p / H (s₀, p.2))
      (hH.continuousAt.div h2.continuousAt (hne (s₀, t₀)))
  exact hcont_rhs.congr (Filter.eventually_of_mem hnbhd fun p hp => (hformula p.1 hp p.2).symm)

private lemma rectangle_crossing {a b c d : ℝ} (_hab : a < b) (_hcd : c < d)
    {f g : I → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_in : ∀ s, a ≤ (f s).1 ∧ (f s).1 ≤ b ∧ c ≤ (f s).2 ∧ (f s).2 ≤ d)
    (hg_in : ∀ t, a ≤ (g t).1 ∧ (g t).1 ≤ b ∧ c ≤ (g t).2 ∧ (g t).2 ≤ d)
    (hf0 : (f 0).2 = c) (hf1 : (f 1).2 = d)
    (hg0 : (g 0).1 = a) (hg1 : (g 1).1 = b) :
    ∃ s t : I, f s = g t := by
  by_contra hdisj
  push Not at hdisj
  let H : I × I → ℂ := fun p => ⟨(f p.1).1 - (g p.2).1, (f p.1).2 - (g p.2).2⟩
  have hH_cont : Continuous H := by
    have hHeq : H = fun p => (((f p.1).1 - (g p.2).1 : ℝ) : ℂ) + (((f p.1).2 - (g p.2).2 : ℝ) : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp [H]
    rw [hHeq]
    fun_prop
  have hH_ne : ∀ p, H p ≠ 0 := by
    rintro ⟨s, t⟩ h0
    apply hdisj s t
    apply Prod.ext
    · have := congrArg Complex.re h0; simp [H] at this; linarith
    · have := congrArg Complex.im h0; simp [H] at this; linarith
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := angle_lift_square hH_cont hH_ne
  -- Compare θ along the 4 edges with explicit closed-half-plane lifts.
  -- Edge 1 (t = 0): Re H(s, 0) ≥ 0
  have he1 : θ (1, 0) - θ (0, 0) = Complex.arg (H (1, 0)) - Complex.arg (H (0, 0)) := by
    have hcont_r : Continuous (fun s : I => Complex.arg (H (s, 0))) := by
      rw [continuous_iff_continuousAt]
      intro s
      have hslit : H (s, 0) ∈ Complex.slitPlane :=
        mem_slitPlane_of_nonneg_re (hH_ne (s, 0)) (by simp [H, hg0]; exact (hf_in s).1)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => H (u, 0))
        (hH_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨k, hk⟩ := lift_diff_const (fun s => hH_ne (s, 0))
      (hθ_cont.comp (continuous_id.prodMk continuous_const)) hcont_r
      (fun s => hθ_eq (s, 0)) (fun s => Complex.norm_mul_exp_arg_mul_I (H (s, 0)))
    have h1 := hk 1
    have h0 := hk 0
    dsimp only [Function.comp_apply, id_eq] at h1 h0
    linarith
  -- Edge 2 (s = 1): Im H(1, t) ≥ 0
  have he2 : θ (1, 1) - θ (1, 0) =
      (Real.pi / 2 + Complex.arg (-Complex.I * H (1, 1))) -
      (Real.pi / 2 + Complex.arg (-Complex.I * H (1, 0))) := by
    let ψ : I → ℝ := fun t => Real.pi / 2 + Complex.arg (-Complex.I * H (1, t))
    have hψ_cont : Continuous ψ := by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro t
      have hslit : -Complex.I * H (1, t) ∈ Complex.slitPlane :=
        mem_slitPlane_of_nonneg_re (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hH_ne (1, t)))
          (by simp [H, hf1]; exact (hg_in t).2.2.2)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => -Complex.I * H (1, u))
        (continuous_const.mul (hH_cont.comp (continuous_const.prodMk continuous_id))).continuousAt
    have hψ_eq : ∀ t, (‖H (1, t)‖ : ℂ) * Complex.exp ((ψ t : ℂ) * Complex.I) = H (1, t) := by
      intro t
      have hb := Complex.norm_mul_exp_arg_mul_I (-Complex.I * H (1, t))
      have hnorm : ‖-Complex.I * H (1, t)‖ = ‖H (1, t)‖ := by simp
      rw [hnorm] at hb
      dsimp only [ψ]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      calc
        (‖H (1, t)‖ : ℂ) * (Complex.I * Complex.exp ((Complex.arg (-Complex.I * H (1, t)) : ℂ) * Complex.I))
            = Complex.I * ((‖H (1, t)‖ : ℂ) * Complex.exp ((Complex.arg (-Complex.I * H (1, t)) : ℂ) * Complex.I)) := by
              ring
        _ = Complex.I * (-Complex.I * H (1, t)) := by rw [hb]
        _ = H (1, t) := by rw [← mul_assoc]; simp
    obtain ⟨k, hk⟩ := lift_diff_const (fun t => hH_ne (1, t))
      (hθ_cont.comp (continuous_const.prodMk continuous_id)) hψ_cont
      (fun t => hθ_eq (1, t)) hψ_eq
    have h1 := hk 1
    have h0 := hk 0
    dsimp only [Function.comp_apply, id_eq, ψ] at h1 h0
    linarith
  -- Edge 3 (t = 1): Re H(s, 1) ≤ 0
  have he3 : θ (1, 1) - θ (0, 1) =
      (Real.pi + Complex.arg (-H (1, 1))) - (Real.pi + Complex.arg (-H (0, 1))) := by
    let ψ : I → ℝ := fun s => Real.pi + Complex.arg (-H (s, 1))
    have hψ_cont : Continuous ψ := by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro s
      have hslit : -H (s, 1) ∈ Complex.slitPlane :=
        mem_slitPlane_of_nonneg_re (neg_ne_zero.mpr (hH_ne (s, 1)))
          (by simp [H, hg1]; exact (hf_in s).2.1)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => -H (u, 1))
        (hH_cont.comp (continuous_id.prodMk continuous_const)).neg.continuousAt
    have hψ_eq : ∀ s, (‖H (s, 1)‖ : ℂ) * Complex.exp ((ψ s : ℂ) * Complex.I) = H (s, 1) := by
      intro s
      have hb := Complex.norm_mul_exp_arg_mul_I (-H (s, 1))
      rw [norm_neg] at hb
      dsimp only [ψ]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      calc
        (‖H (s, 1)‖ : ℂ) * (-1 * Complex.exp ((Complex.arg (-H (s, 1)) : ℂ) * Complex.I))
            = -((‖H (s, 1)‖ : ℂ) * Complex.exp ((Complex.arg (-H (s, 1)) : ℂ) * Complex.I)) := by ring
        _ = -(-H (s, 1)) := by rw [hb]
        _ = H (s, 1) := neg_neg _
    obtain ⟨k, hk⟩ := lift_diff_const (fun s => hH_ne (s, 1))
      (hθ_cont.comp (continuous_id.prodMk continuous_const)) hψ_cont
      (fun s => hθ_eq (s, 1)) hψ_eq
    have h1 := hk 1
    have h0 := hk 0
    dsimp only [Function.comp_apply, id_eq, ψ] at h1 h0
    linarith
  -- Edge 4 (s = 0): Im H(0, t) ≤ 0
  have he4 : θ (0, 1) - θ (0, 0) =
      (3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, 1))) -
      (3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, 0))) := by
    let ψ : I → ℝ := fun t => 3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, t))
    have hψ_cont : Continuous ψ := by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro t
      have hslit : Complex.I * H (0, t) ∈ Complex.slitPlane :=
        mem_slitPlane_of_nonneg_re (mul_ne_zero Complex.I_ne_zero (hH_ne (0, t)))
          (by simp [H, hf0]; exact (hg_in t).2.2.1)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => Complex.I * H (0, u))
        (continuous_const.mul (hH_cont.comp (continuous_const.prodMk continuous_id))).continuousAt
    have hψ_eq : ∀ t, (‖H (0, t)‖ : ℂ) * Complex.exp ((ψ t : ℂ) * Complex.I) = H (0, t) := by
      intro t
      have hb := Complex.norm_mul_exp_arg_mul_I (Complex.I * H (0, t))
      have hnorm : ‖Complex.I * H (0, t)‖ = ‖H (0, t)‖ := by simp
      rw [hnorm] at hb
      dsimp only [ψ]
      push_cast
      have h3pi : Complex.exp ((3 * (Real.pi : ℂ) / 2) * Complex.I) = -Complex.I := by
        have hsplit : (3 * (Real.pi : ℂ) / 2) * Complex.I =
            (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by ring
        rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
        ring
      rw [add_mul, Complex.exp_add, h3pi]
      calc
        (‖H (0, t)‖ : ℂ) * (-Complex.I * Complex.exp ((Complex.arg (Complex.I * H (0, t)) : ℂ) * Complex.I))
            = -Complex.I * ((‖H (0, t)‖ : ℂ) * Complex.exp ((Complex.arg (Complex.I * H (0, t)) : ℂ) * Complex.I)) := by
              ring
        _ = -Complex.I * (Complex.I * H (0, t)) := by rw [hb]
        _ = H (0, t) := by rw [← mul_assoc]; simp
    obtain ⟨k, hk⟩ := lift_diff_const (fun t => hH_ne (0, t))
      (hθ_cont.comp (continuous_const.prodMk continuous_id)) hψ_cont
      (fun t => hθ_eq (0, t)) hψ_eq
    have h1 := hk 1
    have h0 := hk 0
    dsimp only [Function.comp_apply, id_eq, ψ] at h1 h0
    linarith
  -- Four corner identities via `arg_mul_neg_I_of_quadrant1`
  have hc10 : Complex.arg (H (1, 0)) = Real.pi / 2 + Complex.arg (-Complex.I * H (1, 0)) :=
    arg_mul_neg_I_of_quadrant1 (hH_ne (1, 0))
      (by simp [H, hg0]; exact (hf_in 1).1) (by simp [H, hf1]; exact (hg_in 0).2.2.2)
  have hc11 : Real.pi / 2 + Complex.arg (-Complex.I * H (1, 1)) = Real.pi + Complex.arg (-H (1, 1)) := by
    have h := arg_mul_neg_I_of_quadrant1 (w := -Complex.I * H (1, 1))
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hH_ne (1, 1)))
      (by simp [H, hf1]; exact (hg_in 1).2.2.2) (by simp [H, hg1]; exact (hf_in 1).2.1)
    have hsimp : -Complex.I * (-Complex.I * H (1, 1)) = -H (1, 1) := by
      rw [← mul_assoc]; simp
    rw [hsimp] at h
    linarith
  have hc01 : Real.pi + Complex.arg (-H (0, 1)) = 3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, 1)) := by
    have h := arg_mul_neg_I_of_quadrant1 (w := -H (0, 1))
      (neg_ne_zero.mpr (hH_ne (0, 1)))
      (by simp [H, hg1]; exact (hf_in 0).2.1) (by simp [H, hf0]; exact (hg_in 1).2.2.1)
    have hsimp : -Complex.I * -H (0, 1) = Complex.I * H (0, 1) := by ring
    rw [hsimp] at h
    linarith
  have hc00 : 3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, 0)) = 2 * Real.pi + Complex.arg (H (0, 0)) := by
    have h := arg_mul_neg_I_of_quadrant1 (w := Complex.I * H (0, 0))
      (mul_ne_zero Complex.I_ne_zero (hH_ne (0, 0)))
      (by simp [H, hf0]; exact (hg_in 0).2.2.1) (by simp [H, hg0]; exact (hf_in 0).1)
    have hsimp : -Complex.I * (Complex.I * H (0, 0)) = H (0, 0) := by
      rw [← mul_assoc]; simp
    rw [hsimp] at h
    linarith
  linarith [Real.pi_pos]

/-! ### Section 2: Simple Polygonal Paths in Open Connected Sets & Annulus Trimming -/

private def segPath (p q : ℂ) : Path p q where
  toFun t := (1 - (t : ℝ)) • p + (t : ℝ) • q
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma segPath_injective {p q : ℂ} (hpq : p ≠ q) : Function.Injective (segPath p q) := by
  intro s t h
  have h1 : ((t : ℝ) - (s : ℝ)) • (q - p) = 0 := by
    change (1 - (s : ℝ)) • p + (s : ℝ) • q = (1 - (t : ℝ)) • p + (t : ℝ) • q at h
    rw [sub_smul, sub_smul, one_smul] at h
    rw [sub_smul, smul_sub, smul_sub]
    linear_combination -h
  rcases smul_eq_zero.mp h1 with hts | hqp
  · exact Subtype.ext (by linarith)
  · exact absurd (sub_eq_zero.mp hqp).symm hpq

private lemma segPath_mem_of_ball {c p q : ℂ} {r : ℝ}
    (hp : p ∈ Metric.ball c r) (hq : q ∈ Metric.ball c r) (t : I) :
    segPath p q t ∈ Metric.ball c r :=
  convex_ball c r hp hq (sub_nonneg.mpr t.2.2) t.2.1 (by ring)

private def isPolyChain (W : Set ℂ) : List ℂ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (∀ t : I, segPath a b t ∈ W) ∧ isPolyChain W (b :: rest)

private lemma exists_polyChain_in_open_connected {W : Set ℂ} (hW_open : IsOpen W)
    (hW_conn : IsPreconnected W) {a b : ℂ} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ L : List ℂ, L.head? = some a ∧ L.getLast? = some b ∧ isPolyChain W L := by
  let R : Set ℂ := {y ∈ W | ∃ L : List ℂ, L.head? = some a ∧ L.getLast? = some y ∧ isPolyChain W L}
  have haR : a ∈ R := ⟨ha, [a], rfl, rfl, trivial⟩
  have hR_open : IsOpen R := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyW, L, hhead, hlast, hchain⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open y hyW
    refine ⟨ε, hε, fun z hz => ⟨hball hz, L ++ [z], ?_, ?_, ?_⟩⟩
    · cases L with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · simp
    · have hseg : ∀ t : I, segPath y z t ∈ W :=
        fun t => hball (segPath_mem_of_ball (Metric.mem_ball_self hε) hz t)
      clear hhead hball hε hz
      induction L with
      | nil => simp at hlast
      | cons x xs ih =>
        cases xs with
        | nil =>
          simp at hlast
          subst hlast
          exact ⟨hseg, trivial⟩
        | cons x' xs' =>
          exact ⟨hchain.1, ih (by simpa using hlast) hchain.2⟩
  have hR_closed_in : ∀ y ∈ W, y ∉ R → ∃ ε > 0, Metric.ball y ε ∩ R = ∅ := by
    intro y hyW hyR
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open y hyW
    refine ⟨ε, hε, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzb, hzW, L, hhead, hlast, hchain⟩ => ?_⟩
    apply hyR
    refine ⟨hyW, L ++ [y], ?_, by simp, ?_⟩
    · cases L with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · have hseg : ∀ t : I, segPath z y t ∈ W :=
        fun t => hball (segPath_mem_of_ball hzb (Metric.mem_ball_self hε) t)
      clear hhead hball hε hzb hzW
      induction L with
      | nil => simp at hlast
      | cons x xs ih =>
        cases xs with
        | nil =>
          simp at hlast
          subst hlast
          exact ⟨hseg, trivial⟩
        | cons x' xs' =>
          exact ⟨hchain.1, ih (by simpa using hlast) hchain.2⟩
  have hcompl_open : IsOpen (W \ R) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyW, hyR⟩
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hW_open y hyW
    obtain ⟨ε₂, hε₂, hdisj⟩ := hR_closed_in y hyW hyR
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz => ?_⟩
    refine ⟨hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz), fun hzR => ?_⟩
    have : z ∈ Metric.ball y ε₂ ∩ R := ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hzR⟩
    rw [hdisj] at this
    exact this
  have hsub : W ⊆ R ∪ (W \ R) := fun y hy => by
    by_cases h : y ∈ R
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  have hWR : (W ∩ R).Nonempty := ⟨a, ha, haR⟩
  have hbR : b ∈ R := by
    by_contra hb_not
    have hWNR : (W ∩ (W \ R)).Nonempty := ⟨b, hb, hb, hb_not⟩
    obtain ⟨z, _, hzR, _, hzNR⟩ := hW_conn R (W \ R) hR_open hcompl_open hsub hWR hWNR
    exact hzNR hzR
  exact hbR.2

private lemma simple_path_from_polyChain {W : Set ℂ} :
    ∀ (L : List ℂ) (a b : ℂ),
      L.head? = some a → L.getLast? = some b → isPolyChain W L → a ≠ b →
      ∃ p : Path a b, Function.Injective p ∧ range p ⊆ W := by
  intro L
  induction L with
  | nil => intro _ _ h; simp at h
  | cons x xs ih =>
    intro a b hhead hlast hchain hab
    have hxa : x = a := by simpa using hhead
    subst x
    cases xs with
    | nil =>
      simp at hlast
      exact absurd hlast hab
    | cons y ys =>
      have hseg : ∀ t : I, segPath a y t ∈ W := hchain.1
      by_cases hyb : y = b
      · subst hyb
        refine ⟨segPath a y, segPath_injective hab, ?_⟩
        rintro _ ⟨t, rfl⟩
        exact hseg t
      · obtain ⟨q, hq_inj, hq_sub⟩ := ih y b rfl (by simpa using hlast) hchain.2 hyb
        -- Find the first time the segment [a, y] hits `range q`
        let S : Set ℝ := {t : ℝ | ∃ ht : t ∈ I, segPath a y ⟨t, ht⟩ ∈ range q}
        have h1S : (1 : ℝ) ∈ S := ⟨right_mem_Icc.mpr zero_le_one, ⟨0, by simp [segPath]⟩⟩
        have hS_closed : IsClosed S := by
          have hq_closed : IsClosed (range q) := (isCompact_range q.continuous).isClosed
          have hpre : IsClosed ((fun t : I => segPath a y t) ⁻¹' range q) :=
            hq_closed.preimage (segPath a y).continuous
          have heq : S = Subtype.val '' ((fun t : I => segPath a y t) ⁻¹' range q) := by
            ext t
            constructor
            · rintro ⟨ht, hmem⟩
              exact ⟨⟨t, ht⟩, hmem, rfl⟩
            · rintro ⟨⟨u, hu⟩, hmem, rfl⟩
              exact ⟨hu, hmem⟩
          rw [heq]
          exact ((isCompact_univ.of_isClosed_subset hpre (subset_univ _)).image
            continuous_subtype_val).isClosed
        have hS_bdd : BddBelow S := ⟨0, fun t ⟨ht, _⟩ => ht.1⟩
        let t₀ : ℝ := sInf S
        have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
        obtain ⟨ht₀_I, u₀, hu₀⟩ := ht₀_mem
        -- Handle u₀ = 1 separately: then b = segPath a y ⟨t₀, ht₀_I⟩ directly!
        by_cases hu1 : u₀ = 1
        · rw [hu1, q.target] at hu₀
          have ht₀_pos : 0 < t₀ := by
            by_contra hle
            have ht0 : (⟨t₀, ht₀_I⟩ : I) = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) ht₀_I.1)
            rw [ht0] at hu₀
            simp [segPath] at hu₀
            exact hab hu₀.symm
          let p : Path a b :=
            { toFun := fun s => segPath a y ⟨s.1 * t₀, mul_nonneg s.2.1 ht₀_I.1,
                (mul_le_of_le_one_left ht₀_I.1 s.2.2).trans ht₀_I.2⟩
              continuous_toFun := (segPath a y).continuous.comp
                ((continuous_subtype_val.mul continuous_const).subtype_mk _)
              source' := by simp [segPath]
              target' := by simpa [one_mul] using hu₀.symm }
          refine ⟨p, ?_, ?_⟩
          · intro s₁ s₂ h
            have h' := segPath_injective (fun hay => by
              have h1 : segPath a y ⟨t₀, ht₀_I⟩ = a := by
                simp only [segPath, Path.coe_mk_mk, ← hay]; module
              rw [h1] at hu₀
              exact hab hu₀.symm) h
            have hval := congrArg Subtype.val h'
            dsimp at hval
            exact Subtype.ext (mul_right_cancel₀ ht₀_pos.ne' hval)
          · rintro _ ⟨s, rfl⟩
            exact hseg _
        · have hu₀_lt : u₀.1 < 1 := lt_of_le_of_ne u₀.2.2 (fun h => hu1 (Subtype.ext h))
          let qtail : Path (q u₀) b :=
            { toFun := fun s => q ⟨u₀.1 + s.1 * (1 - u₀.1),
                by nlinarith [u₀.2.1, s.2.1, hu₀_lt],
                by nlinarith [u₀.2.2, s.2.2, hu₀_lt]⟩
              continuous_toFun := q.continuous.comp
                ((continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _)
              source' := by simp
              target' := by
                have h1 : (⟨u₀.1 + (1 : I).1 * (1 - u₀.1),
                    by nlinarith [u₀.2.1, (1 : I).2.1, hu₀_lt],
                    by nlinarith [u₀.2.2, (1 : I).2.2, hu₀_lt]⟩ : I) = 1 :=
                  Subtype.ext (by simp)
                exact (congrArg q h1).trans q.target }
          have hqtail_inj : Function.Injective qtail := by
            intro s₁ s₂ h
            have h' := hq_inj h
            have hval := congrArg Subtype.val h'
            dsimp at hval
            have hpos : (0 : ℝ) < 1 - u₀.1 := sub_pos.mpr hu₀_lt
            exact Subtype.ext (mul_right_cancel₀ hpos.ne' (add_left_cancel hval))
          have hqtail_sub : range qtail ⊆ range q := by
            rintro _ ⟨s, rfl⟩
            exact ⟨_, rfl⟩
          by_cases ht0 : t₀ = 0
          · have hqa : q u₀ = a := by
              have hz : (⟨t₀, ht₀_I⟩ : I) = 0 := Subtype.ext ht0
              rw [hz] at hu₀
              simpa [segPath] using hu₀
            refine ⟨qtail.cast hqa.symm rfl, ?_, ?_⟩
            · intro s₁ s₂ h
              exact hqtail_inj h
            · rintro _ ⟨s, rfl⟩
              exact hq_sub (hqtail_sub ⟨s, rfl⟩)
          · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_I.1 (Ne.symm ht0)
            have hay : a ≠ y := by
              intro h
              have h1 : segPath a y ⟨t₀, ht₀_I⟩ = a := by
                simp only [segPath, Path.coe_mk_mk, ← h]; module
              have h0 : segPath a y 0 = a := by simp [segPath]
              have h0S : (0 : ℝ) ∈ S :=
                ⟨left_mem_Icc.mpr zero_le_one, u₀, hu₀.trans (h1.trans h0.symm)⟩
              have : t₀ ≤ 0 := csInf_le hS_bdd h0S
              linarith
            let p1 : Path a (q u₀) :=
              { toFun := fun s => segPath a y ⟨s.1 * t₀, mul_nonneg s.2.1 ht₀_I.1,
                  (mul_le_of_le_one_left ht₀_I.1 s.2.2).trans ht₀_I.2⟩
                continuous_toFun := (segPath a y).continuous.comp
                  ((continuous_subtype_val.mul continuous_const).subtype_mk _)
                source' := by simp [segPath]
                target' := by simpa [one_mul] using hu₀.symm }
            have hp1_inj : Function.Injective p1 := by
              intro s₁ s₂ h
              have h' := segPath_injective hay h
              have hval := congrArg Subtype.val h'
              dsimp at hval
              exact Subtype.ext (mul_right_cancel₀ ht₀_pos.ne' hval)
            have hp1_disj : ∀ s : I, s.1 < 1 → p1 s ∉ range q := by
              intro s hs hmem
              have hst : s.1 * t₀ ∈ S := ⟨⟨mul_nonneg s.2.1 ht₀_I.1,
                (mul_le_of_le_one_left ht₀_I.1 s.2.2).trans ht₀_I.2⟩, hmem⟩
              have hle : t₀ ≤ s.1 * t₀ := csInf_le hS_bdd hst
              nlinarith
            refine ⟨p1.trans qtail, ?_, ?_⟩
            · intro s₁ s₂ h
              rw [Path.trans_apply, Path.trans_apply] at h
              split_ifs at h with h1 h2 h2
              · have hs := hp1_inj h
                have hval := congrArg Subtype.val hs
                simp at hval
                exact Subtype.ext (by linarith)
              · by_cases hs1 : s₁.1 = 1 / 2
                · have h1_eq : (⟨2 * s₁.1, by linarith [s₁.2.1], by linarith⟩ : I) = 1 :=
                    Subtype.ext (by show 2 * s₁.1 = (1 : I).1; rw [Set.Icc.coe_one]; linarith)
                  rw [h1_eq, p1.target] at h
                  have h0_eq : qtail 0 = q u₀ := qtail.source
                  have hs2_eq := hqtail_inj (h0_eq.trans h)
                  have hval := congrArg Subtype.val hs2_eq
                  simp at hval
                  exact Subtype.ext (by linarith)
                · exfalso
                  have hlt : 2 * s₁.1 < 1 := by linarith [lt_of_le_of_ne h1 hs1]
                  exact hp1_disj _ hlt (h.symm ▸ hqtail_sub ⟨_, rfl⟩)
              · by_cases hs2 : s₂.1 = 1 / 2
                · have h2_eq : (⟨2 * s₂.1, by linarith [s₂.2.1], by linarith⟩ : I) = 1 :=
                    Subtype.ext (by show 2 * s₂.1 = (1 : I).1; rw [Set.Icc.coe_one]; linarith)
                  rw [h2_eq, p1.target] at h
                  have h0_eq : qtail 0 = q u₀ := qtail.source
                  have hs1_eq := hqtail_inj (h.trans h0_eq.symm)
                  have hval := congrArg Subtype.val hs1_eq
                  simp at hval
                  exact Subtype.ext (by linarith)
                · exfalso
                  have hlt : 2 * s₂.1 < 1 := by linarith [lt_of_le_of_ne h2 hs2]
                  exact hp1_disj _ hlt (h ▸ hqtail_sub ⟨_, rfl⟩)
              · have hs := hqtail_inj h
                have hval := congrArg Subtype.val hs
                simp at hval
                exact Subtype.ext (by linarith)
            · rw [Path.trans_range]
              refine union_subset ?_ (hqtail_sub.trans hq_sub)
              rintro _ ⟨s, rfl⟩
              exact hseg _

private lemma exists_simple_path_in_open_connected {W : Set ℂ} (hW_open : IsOpen W)
    (hW_conn : IsPreconnected W) {a b : ℂ} (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) :
    ∃ p : Path a b, Function.Injective p ∧ range p ⊆ W := by
  obtain ⟨L, hhead, hlast, hchain⟩ := exists_polyChain_in_open_connected hW_open hW_conn ha hb
  exact simple_path_from_polyChain L a b hhead hlast hchain hab

private lemma trim_crossing {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {a b : ℂ} (α : Path a b) (hα_inj : Function.Injective α)
    (ha : ‖a‖ < r₁) (hb : r₂ < ‖b‖) :
    ∃ β : I → ℂ, Continuous β ∧ Function.Injective β ∧ range β ⊆ range α ∧
      ‖β 0‖ = r₁ ∧ ‖β 1‖ = r₂ ∧ ∀ t : I, t ≠ 0 → t ≠ 1 → r₁ < ‖β t‖ ∧ ‖β t‖ < r₂ := by
  -- t₂ = inf {t | r₂ ≤ ‖α t‖}
  let S₂ : Set ℝ := {t : ℝ | ∃ ht : t ∈ I, r₂ ≤ ‖α ⟨t, ht⟩‖}
  have h1S₂ : (1 : ℝ) ∈ S₂ := ⟨right_mem_Icc.mpr zero_le_one, by simpa using hb.le⟩
  have hS₂_closed : IsClosed S₂ := by
    have hpre : IsClosed {t : I | r₂ ≤ ‖α t‖} := isClosed_le continuous_const α.continuous.norm
    have heq : S₂ = Subtype.val '' {t : I | r₂ ≤ ‖α t‖} := by
      ext t
      constructor
      · rintro ⟨ht, h⟩; exact ⟨⟨t, ht⟩, h, rfl⟩
      · rintro ⟨⟨u, hu⟩, h, rfl⟩; exact ⟨hu, h⟩
    rw [heq]
    exact ((isCompact_univ.of_isClosed_subset hpre (subset_univ _)).image
      continuous_subtype_val).isClosed
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun t ⟨ht, _⟩ => ht.1⟩
  let t₂ : ℝ := sInf S₂
  obtain ⟨ht₂_I, hαt₂_ge⟩ := hS₂_closed.csInf_mem ⟨1, h1S₂⟩ hS₂_bdd
  have ht₂_lt : ∀ t : I, t.1 < t₂ → ‖α t‖ < r₂ := by
    intro t ht
    by_contra hge
    have hmem : t.1 ∈ S₂ := ⟨t.2, not_lt.mp hge⟩
    linarith [csInf_le hS₂_bdd hmem]
  have ht₂_pos : 0 < t₂ := by
    by_contra hle
    have h0 : (⟨t₂, ht₂_I⟩ : I) = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) ht₂_I.1)
    rw [h0, α.source] at hαt₂_ge
    linarith
  have hαt₂_eq : ‖α ⟨t₂, ht₂_I⟩‖ = r₂ := by
    apply le_antisymm _ hαt₂_ge
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (α.continuous.norm.continuousAt (x := ⟨t₂, ht₂_I⟩)) (‖α ⟨t₂, ht₂_I⟩‖ - r₂) (sub_pos.mpr hgt)
    let u : ℝ := max 0 (t₂ - δ / 2)
    have hu_I : u ∈ I := ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht₂_I.2])⟩
    have hu_lt : u < t₂ := max_lt ht₂_pos (by linarith)
    have hdist : dist (⟨u, hu_I⟩ : I) ⟨t₂, ht₂_I⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
      have : t₂ - δ / 2 ≤ u := le_max_right _ _
      linarith
    have hnear := hball hdist
    rw [Real.dist_eq] at hnear
    have hlt := ht₂_lt ⟨u, hu_I⟩ hu_lt
    linarith [(abs_lt.mp hnear).1]
  -- t₁ = sup {t ≤ t₂ | ‖α t‖ ≤ r₁}
  let S₁ : Set ℝ := {t : ℝ | ∃ ht : t ∈ I, t ≤ t₂ ∧ ‖α ⟨t, ht⟩‖ ≤ r₁}
  have h0S₁ : (0 : ℝ) ∈ S₁ := ⟨left_mem_Icc.mpr zero_le_one, ht₂_I.1, by simpa using ha.le⟩
  have hS₁_closed : IsClosed S₁ := by
    have hpre : IsClosed {t : I | t.1 ≤ t₂ ∧ ‖α t‖ ≤ r₁} :=
      (isClosed_le continuous_subtype_val continuous_const).inter
        (isClosed_le α.continuous.norm continuous_const)
    have heq : S₁ = Subtype.val '' {t : I | t.1 ≤ t₂ ∧ ‖α t‖ ≤ r₁} := by
      ext t
      constructor
      · rintro ⟨ht, h1, h2⟩; exact ⟨⟨t, ht⟩, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨u, hu⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨hu, h1, h2⟩
    rw [heq]
    exact ((isCompact_univ.of_isClosed_subset hpre (subset_univ _)).image
      continuous_subtype_val).isClosed
  have hS₁_bdd : BddAbove S₁ := ⟨t₂, fun _ ⟨_, h, _⟩ => h⟩
  let t₁ : ℝ := sSup S₁
  obtain ⟨ht₁_I, ht₁_le, hαt₁_le⟩ := hS₁_closed.csSup_mem ⟨0, h0S₁⟩ hS₁_bdd
  have ht₁_lt_t₂ : t₁ < t₂ := by
    apply lt_of_le_of_ne ht₁_le
    intro heq
    have : (⟨t₁, ht₁_I⟩ : I) = ⟨t₂, ht₂_I⟩ := Subtype.ext heq
    rw [this, hαt₂_eq] at hαt₁_le
    linarith
  have ht₁_gt : ∀ t : I, t₁ < t.1 → t.1 ≤ t₂ → r₁ < ‖α t‖ := by
    intro t h1 h2
    by_contra hle
    have hmem : t.1 ∈ S₁ := ⟨t.2, h2, not_lt.mp hle⟩
    linarith [le_csSup hS₁_bdd hmem]
  have hαt₁_eq : ‖α ⟨t₁, ht₁_I⟩‖ = r₁ := by
    apply le_antisymm hαt₁_le
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (α.continuous.norm.continuousAt (x := ⟨t₁, ht₁_I⟩)) (r₁ - ‖α ⟨t₁, ht₁_I⟩‖) (sub_pos.mpr hlt)
    let u : ℝ := min t₂ (t₁ + δ / 2)
    have hu_I : u ∈ I := ⟨le_min ht₂_I.1 (by linarith [ht₁_I.1]), (min_le_left _ _).trans ht₂_I.2⟩
    have hu_gt : t₁ < u := lt_min ht₁_lt_t₂ (by linarith)
    have hdist : dist (⟨u, hu_I⟩ : I) ⟨t₁, ht₁_I⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
      have : u ≤ t₁ + δ / 2 := min_le_right _ _
      linarith
    have hnear := hball hdist
    rw [Real.dist_eq] at hnear
    have hgt := ht₁_gt ⟨u, hu_I⟩ hu_gt (min_le_left _ _)
    linarith [(abs_lt.mp hnear).2]
  let β : I → ℂ := fun u =>
    α ⟨t₁ + u.1 * (t₂ - t₁),
      by nlinarith [ht₁_I.1, u.2.1, ht₁_lt_t₂],
      by nlinarith [ht₂_I.2, u.2.2, ht₁_lt_t₂]⟩
  refine ⟨β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact α.continuous.comp
      ((continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _)
  · intro u₁ u₂ h
    have h' := hα_inj h
    have hval := congrArg Subtype.val h'
    dsimp at hval
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr ht₁_lt_t₂
    exact Subtype.ext (mul_right_cancel₀ hpos.ne' (add_left_cancel hval))
  · rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩
  · simpa [β] using hαt₁_eq
  · have h1 : (⟨t₁ + (1 : ℝ) * (t₂ - t₁), by nlinarith [ht₁_I.1, ht₁_lt_t₂],
        by nlinarith [ht₂_I.2, ht₁_lt_t₂]⟩ : I) = ⟨t₂, ht₂_I⟩ := Subtype.ext (by ring)
    simpa [β, h1] using hαt₂_eq
  · intro u hu0 hu1
    have hu_pos : 0 < u.1 := lt_of_le_of_ne u.2.1 (fun h => hu0 (Subtype.ext h.symm))
    have hu_lt1 : u.1 < 1 := lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr ht₁_lt_t₂
    refine ⟨ht₁_gt _ (by nlinarith) (by nlinarith), ht₂_lt _ (by nlinarith)⟩

/-! ### Section 3: Annulus Wall Separation and Finiteness of Crossing Components -/

private def toC (p : OMA.S_burdzy_brownian_trace_arcs_finite_intersection.Plane) : ℂ :=
  ⟨p.1, p.2⟩

private def ofC (z : ℂ) : OMA.S_burdzy_brownian_trace_arcs_finite_intersection.Plane :=
  (z.re, z.im)

private lemma toC_ofC (z : ℂ) : toC (ofC z) = z := Complex.ext rfl rfl
private lemma ofC_toC (p : ℝ × ℝ) : ofC (toC p) = p := rfl

private def homeoC : (ℝ × ℝ) ≃ₜ ℂ where
  toFun := toC
  invFun := ofC
  left_inv := ofC_toC
  right_inv := toC_ofC
  continuous_toFun := by
    have hteq : toC = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp [toC]
    rw [hteq]
    fun_prop
  continuous_invFun := Complex.continuous_re.prodMk Complex.continuous_im

private lemma norm_toC_sub_le (p q : ℝ × ℝ) : ‖toC p - toC q‖ ≤ 2 * dist p q := by
  have hre : |(toC p - toC q).re| ≤ dist p q := by
    simp [toC, Real.dist_eq, Prod.dist_eq]
  have him : |(toC p - toC q).im| ≤ dist p q := by
    simp [toC, Real.dist_eq, Prod.dist_eq]
  calc
    ‖toC p - toC q‖ ≤ |(toC p - toC q).re| + |(toC p - toC q).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ dist p q + dist p q := add_le_add hre him
    _ = 2 * dist p q := by ring

private lemma sub_path_continuous {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    Continuous (fun u : I => (⟨a + u.1 * (b - a),
      by
        rcases le_total a b with h | h
        · nlinarith [ha.1, u.2.1, h]
        · nlinarith [hb.1, u.2.2, h],
      by
        rcases le_total a b with h | h
        · nlinarith [hb.2, u.2.2, h]
        · nlinarith [ha.2, u.2.1, h]⟩ : I)) :=
  (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _

private lemma concat_path_mem {α : Type*} [TopologicalSpace α] {a b c : α}
    (p : Path a b) (q : Path b c) (t : I) :
    (p.trans q) t ∈ range p ∪ range q := by
  rw [← Path.trans_range]
  exact ⟨t, rfl⟩

/-- Piecewise concatenation of a list of paths represented via `Path.trans`. -/
private def horizPath (x₁ x₂ y : ℝ) : Path (x₁, y) (x₂, y) where
  toFun t := ((1 - t.1) * x₁ + t.1 * x₂, y)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma horizPath_fst_between {x₁ x₂ y : ℝ} (t : I) :
    min x₁ x₂ ≤ (horizPath x₁ x₂ y t).1 ∧ (horizPath x₁ x₂ y t).1 ≤ max x₁ x₂ := by
  dsimp [horizPath]
  constructor
  · have h1 : min x₁ x₂ ≤ x₁ := min_le_left _ _
    have h2 : min x₁ x₂ ≤ x₂ := min_le_right _ _
    nlinarith [t.2.1, t.2.2]
  · have h1 : x₁ ≤ max x₁ x₂ := le_max_left _ _
    have h2 : x₂ ≤ max x₁ x₂ := le_max_right _ _
    nlinarith [t.2.1, t.2.2]

private lemma horizPath_snd (x₁ x₂ y : ℝ) (t : I) : (horizPath x₁ x₂ y t).2 = y := rfl

set_option maxHeartbeats 1200000 in
private lemma crossing_components_card_le
    {K : Set ℂ} {γ : I → ℂ} (hγ_cont : Continuous γ) (hγ_range : range γ = K)
    {x₀ : ℂ} (hx₀K : x₀ ∉ K)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hx₀_out : r₃ ≤ ‖x₀‖) :
    let U := pathComponentIn Kᶜ x₀
    ∃ N_bound : ℕ, ∀ (M' : ℕ) (W' : Fin M' → Set ℂ),
      (∀ i, ∃ a ∈ U ∩ Metric.ball (0 : ℂ) r₁,
        W' i = pathComponentIn (U ∩ Metric.ball (0 : ℂ) r₃) a) →
      (Pairwise fun i j => Disjoint (W' i) (W' j)) → M' ≤ N_bound := by
  intro U
  have hK_closed : IsClosed K := hγ_range ▸ (isCompact_range hγ_cont).isClosed
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro y hy
    have hyK : y ∈ Kᶜ := pathComponentIn_subset hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl y hyK
    refine ⟨ε, hε, fun z hz => ?_⟩
    change z ∈ pathComponentIn Kᶜ x₀
    rw [← pathComponentIn_congr hy]
    exact (convex_ball y ε).isPathConnected ⟨y, Metric.mem_ball_self hε⟩
      |>.subset_pathComponentIn (Metric.mem_ball_self hε) hball hz
  have hx₀ : x₀ ∈ U := mem_pathComponentIn_self hx₀K
  have hU_conn : IsPreconnected U := (isPathConnected_pathComponentIn hx₀K).isConnected.isPreconnected
  -- Choose uniform continuity δ depending ONLY on γ, r₁, r₂ (independent of M' and W'!)
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hγ_cont
  have hgap : 0 < (r₂ - r₁) / 2 := by linarith
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc ((r₂ - r₁) / 2) hgap
  refine ⟨Nat.floor (1 / δ) + 1, ?_⟩
  intro M' W' hW' hW'_disj
  by_cases hM2 : M' < 2
  · omega
  push Not at hM2
  have hMpos : 0 < M' := by omega
  have hUB_open : IsOpen (U ∩ Metric.ball (0 : ℂ) r₃) := hU_open.inter Metric.isOpen_ball
  -- Step 1: For each i : Fin M', W' i is open, connected, contains a point in B(0, r₁) and a point outside closedBall(0, r₂).
  have hW'_open : ∀ i, IsOpen (W' i) := by
    intro i
    obtain ⟨a, ha, hWi⟩ := hW' i
    rw [hWi]
    rw [Metric.isOpen_iff]
    intro y hy
    have hyUB : y ∈ U ∩ Metric.ball (0 : ℂ) r₃ := pathComponentIn_subset hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUB_open y hyUB
    refine ⟨ε, hε, fun z hz => ?_⟩
    rw [← pathComponentIn_congr hy]
    exact (convex_ball y ε).isPathConnected ⟨y, Metric.mem_ball_self hε⟩
      |>.subset_pathComponentIn (Metric.mem_ball_self hε) hball hz
  have hW'_sub : ∀ i, W' i ⊆ U ∩ Metric.ball (0 : ℂ) r₃ := by
    intro i
    obtain ⟨a, _, hWi⟩ := hW' i
    rw [hWi]
    exact pathComponentIn_subset
  have hW'_conn : ∀ i, IsPreconnected (W' i) := by
    intro i
    obtain ⟨a, ha, hWi⟩ := hW' i
    rw [hWi]
    have haUB : a ∈ U ∩ Metric.ball (0 : ℂ) r₃ :=
      ⟨ha.1, Metric.ball_subset_ball (hr₁₂.trans hr₂₃).le ha.2⟩
    exact (isPathConnected_pathComponentIn haUB).isConnected.isPreconnected
  have hW'_far : ∀ i, ∃ b ∈ W' i, r₂ < ‖b‖ := by
    intro i
    by_contra hno
    push Not at hno
    -- If W' i ⊆ closedBall 0 r₂, then W' i is clopen in U, contradicting connectivity of U since x₀ ∈ U \ W' i.
    obtain ⟨a, ha, hWi⟩ := hW' i
    have haUB : a ∈ U ∩ Metric.ball (0 : ℂ) r₃ :=
      ⟨ha.1, Metric.ball_subset_ball (hr₁₂.trans hr₂₃).le ha.2⟩
    have haW : a ∈ W' i := hWi ▸ mem_pathComponentIn_self haUB
    have hcl_open : IsOpen (U \ W' i) := by
      rw [Metric.isOpen_iff]
      rintro y ⟨hyU, hyW⟩
      by_cases hy3 : y ∈ Metric.ball (0 : ℂ) r₃
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUB_open y ⟨hyU, hy3⟩
        refine ⟨ε, hε, fun z hz => ⟨(hball hz).1, fun hzW => hyW ?_⟩⟩
        rw [hWi] at hzW ⊢
        rw [← pathComponentIn_congr hzW]
        exact (convex_ball y ε).isPathConnected ⟨y, Metric.mem_ball_self hε⟩
          |>.subset_pathComponentIn hz hball (Metric.mem_ball_self hε)
      · have hnorm_y : r₃ ≤ ‖y‖ := by
          simpa [Metric.mem_ball, dist_zero_right] using hy3
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open y hyU
        refine ⟨min ε (r₃ - r₂), lt_min hε (sub_pos.mpr hr₂₃), fun z hz => ?_⟩
        refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hz), fun hzW => ?_⟩
        have hzy : ‖y - z‖ < r₃ - r₂ := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using
            Metric.ball_subset_ball (min_le_right _ _) hz
        have htri : ‖y‖ - ‖z‖ ≤ ‖y - z‖ := norm_sub_norm_le y z
        linarith [hno z hzW]
    have hx₀_not : x₀ ∉ W' i := by
      intro hxW
      have hx3 : ‖x₀‖ < r₃ := by simpa [Metric.mem_ball, dist_zero_right] using (hW'_sub i hxW).2
      linarith
    have hsub : U ⊆ W' i ∪ (U \ W' i) := fun y hy => by
      by_cases h : y ∈ W' i
      · exact Or.inl h
      · exact Or.inr ⟨hy, h⟩
    obtain ⟨z, _, hz1, _, hz2⟩ :=
      hU_conn (W' i) (U \ W' i) (hW'_open i) hcl_open hsub ⟨a, ha.1, haW⟩ ⟨x₀, hx₀, hx₀, hx₀_not⟩
    exact hz2 hz1
  -- Step 2: Obtain M' injective crossings β_raw i in W' i and lift them to polar coordinates.
  have hcross : ∀ i : Fin M',
      ∃ (β : I → ℂ) (θ : I → ℝ),
        Continuous β ∧ Function.Injective β ∧ range β ⊆ W' i ∧
        ‖β 0‖ = r₁ ∧ ‖β 1‖ = r₂ ∧
        (∀ t : I, t ≠ 0 → t ≠ 1 → r₁ < ‖β t‖ ∧ ‖β t‖ < r₂) ∧
        Continuous θ ∧ 0 ≤ θ 0 ∧ θ 0 < 2 * Real.pi ∧
        (∀ t, (‖β t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = β t) := by
    intro i
    obtain ⟨a, ha, hWi⟩ := hW' i
    have haUB : a ∈ U ∩ Metric.ball (0 : ℂ) r₃ :=
      ⟨ha.1, Metric.ball_subset_ball (hr₁₂.trans hr₂₃).le ha.2⟩
    have haW : a ∈ W' i := hWi ▸ mem_pathComponentIn_self haUB
    have ha_norm : ‖a‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using ha.2
    obtain ⟨b, hbW, hb_norm⟩ := hW'_far i
    have hab : a ≠ b := fun h => by rw [h] at ha_norm; linarith
    obtain ⟨α, hα_inj, hα_sub⟩ := exists_simple_path_in_open_connected (hW'_open i) (hW'_conn i) haW hbW hab
    obtain ⟨β, hβ_cont, hβ_inj, hβ_sub, hβ0, hβ1, hβ_int⟩ :=
      trim_crossing hr₁ hr₁₂ α hα_inj ha_norm hb_norm
    have hβ_ne : ∀ t, β t ≠ 0 := by
      intro t h0
      by_cases ht0 : t = 0
      · subst ht0; rw [h0, norm_zero] at hβ0; linarith
      · by_cases ht1 : t = 1
        · subst ht1; rw [h0, norm_zero] at hβ1; linarith
        · have := (hβ_int t ht0 ht1).1; rw [h0, norm_zero] at this; linarith
    obtain ⟨θ₀, hθ₀_cont, hθ₀_eq⟩ := angle_lift_interval hβ_cont hβ_ne
    let k : ℤ := Int.floor (θ₀ 0 / (2 * Real.pi))
    let θ : I → ℝ := fun t => θ₀ t - (k : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hθ0_lo : 0 ≤ θ 0 := by
      have hk := Int.floor_le (θ₀ 0 / (2 * Real.pi))
      have := (le_div_iff₀ h2pi).mp hk
      dsimp only [θ]; linarith
    have hθ0_hi : θ 0 < 2 * Real.pi := by
      have hk := Int.lt_floor_add_one (θ₀ 0 / (2 * Real.pi))
      have := (div_lt_iff₀ h2pi).mp hk
      dsimp only [θ]; linarith
    refine ⟨β, θ, hβ_cont, hβ_inj, hβ_sub.trans hα_sub, hβ0, hβ1, hβ_int,
      hθ₀_cont.sub continuous_const, hθ0_lo, hθ0_hi, fun t => ?_⟩
    dsimp only [θ]
    have h1 : Complex.exp (((θ₀ t - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ₀ t : ℂ) * Complex.I) := by
      rw [exp_mul_I_eq_iff]
      refine ⟨-k, ?_⟩
      push_cast; ring
    rw [h1]
    exact hθ₀_eq t
  choose β₀ θ₀ hβ₀_cont hβ₀_inj hβ₀_sub hβ₀0 hβ₀1 hβ₀_int hθ₀_cont hθ₀_lo hθ₀_hi hθ₀_eq using hcross
  -- Step 3: Sort the M' curves by θ₀ i 0 (all distinct since β₀ i 0 lie in disjoint W' i).
  have hθ₀_inj : Function.Injective (fun i : Fin M' => θ₀ i 0) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hEq : β₀ i 0 = β₀ j 0 := by
      rw [← hθ₀_eq i 0, ← hθ₀_eq j 0, hβ₀0 i, hβ₀0 j, hij]
    exact (hW'_disj hne).le_bot ⟨hβ₀_sub i ⟨0, rfl⟩, hEq ▸ hβ₀_sub j ⟨0, rfl⟩⟩
  let perm : Equiv.Perm (Fin M') := Tuple.sort (fun i => θ₀ i 0)
  let β : Fin M' → I → ℂ := fun i => β₀ (perm i)
  let θ : Fin M' → I → ℝ := fun i => θ₀ (perm i)
  let W'' : Fin M' → Set ℂ := fun i => W' (perm i)
  have hθ_mono : StrictMono (fun i : Fin M' => θ i 0) :=
    (Tuple.monotone_sort (fun i => θ₀ i 0)).strictMono_of_injective (hθ₀_inj.comp perm.injective)
  have hW''_disj : Pairwise fun i j => Disjoint (W'' i) (W'' j) :=
    fun _ _ h => hW'_disj (perm.injective.ne h)
  -- Step 4: Define ℤ-indexed periodic lifts (Θ n, Ρ n).
  let idx (n : ℤ) : Fin M' := ⟨(n % (M' : ℤ)).toNat, by
    have h1 := Int.emod_nonneg n (by exact_mod_cast hMpos.ne' : (M' : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos n (by exact_mod_cast hMpos : (0 : ℤ) < M')
    omega⟩
  let Θ (n : ℤ) (t : I) : ℝ := θ (idx n) t + ((n / (M' : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
  let Ρ (n : ℤ) (t : I) : ℝ := ‖β (idx n) t‖
  have hΘ_cont : ∀ n, Continuous (Θ n) := fun n => (hθ₀_cont (perm (idx n))).add continuous_const
  have hΡ_cont : ∀ n, Continuous (Ρ n) := fun n => (hβ₀_cont (perm (idx n))).norm
  have hΡ0 : ∀ n, Ρ n 0 = r₁ := fun n => hβ₀0 (perm (idx n))
  have hΡ1 : ∀ n, Ρ n 1 = r₂ := fun n => hβ₀1 (perm (idx n))
  have hΡ_int : ∀ n (t : I), t ≠ 0 → t ≠ 1 → r₁ < Ρ n t ∧ Ρ n t < r₂ :=
    fun n t h0 h1 => hβ₀_int (perm (idx n)) t h0 h1
  have hΡ_bounds : ∀ n (t : I), r₁ ≤ Ρ n t ∧ Ρ n t ≤ r₂ := by
    intro n t
    by_cases h0 : t = 0
    · subst h0; rw [hΡ0]; exact ⟨le_rfl, hr₁₂.le⟩
    · by_cases h1 : t = 1
      · subst h1; rw [hΡ1]; exact ⟨hr₁₂.le, le_rfl⟩
      · exact ⟨(hΡ_int n t h0 h1).1.le, (hΡ_int n t h0 h1).2.le⟩
  have hE_eq : ∀ n t, (Ρ n t : ℂ) * Complex.exp ((Θ n t : ℂ) * Complex.I) = β (idx n) t := by
    intro n t
    dsimp only [Θ, Ρ]
    have h1 : Complex.exp (((θ (idx n) t + ((n / (M' : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ (idx n) t : ℂ) * Complex.I) := by
      rw [exp_mul_I_eq_iff]
      refine ⟨n / (M' : ℤ), by ring⟩
    rw [h1]
    exact hθ₀_eq (perm (idx n)) t
  have hΘ0_strict : StrictMono (fun n : ℤ => Θ n 0) := by
    intro n m hnm
    dsimp only [Θ]
    have hq_le : n / (M' : ℤ) ≤ m / (M' : ℤ) :=
      Int.ediv_le_ediv (by exact_mod_cast hMpos) hnm.le
    rcases hq_le.eq_or_lt with hq_eq | hq_lt
    · have hmod_lt : n % (M' : ℤ) < m % (M' : ℤ) := by
        have hdn := Int.emod_add_mul_ediv n (M' : ℤ)
        have hdm := Int.emod_add_mul_ediv m (M' : ℤ)
        rw [hq_eq] at hdn
        omega
      have hidx_lt : idx n < idx m := by
        change (n % (M' : ℤ)).toNat < (m % (M' : ℤ)).toNat
        have h1 := Int.emod_nonneg n (by exact_mod_cast hMpos.ne' : (M' : ℤ) ≠ 0)
        omega
      rw [hq_eq]
      linarith [hθ_mono hidx_lt]
    · have hq1 : ((n / (M' : ℤ) : ℤ) : ℝ) + 1 ≤ ((m / (M' : ℤ) : ℤ) : ℝ) := by exact_mod_cast hq_lt
      have hhi := hθ₀_hi (perm (idx n))
      have hlo := hθ₀_lo (perm (idx m))
      nlinarith [Real.pi_pos]
  have hlift_disj : ∀ {n m : ℤ}, n ≠ m → ∀ s t : I, (Θ n s, Ρ n s) ≠ (Θ m t, Ρ m t) := by
    intro n m hnm s t heq
    have hΘeq : Θ n s = Θ m t := congrArg Prod.fst heq
    have hΡeq : Ρ n s = Ρ m t := congrArg Prod.snd heq
    have hβeq : β (idx n) s = β (idx m) t := by
      rw [← hE_eq n s, ← hE_eq m t, hΘeq, hΡeq]
    by_cases hidx : idx n = idx m
    · have hst : s = t := by
        rw [hidx] at hβeq
        exact hβ₀_inj (perm (idx m)) hβeq
      subst hst
      dsimp only [Θ] at hΘeq
      rw [hidx] at hΘeq
      have hq : n / (M' : ℤ) = m / (M' : ℤ) := by
        have : ((n / (M' : ℤ) : ℤ) : ℝ) = ((m / (M' : ℤ) : ℤ) : ℝ) := by
          nlinarith [Real.pi_pos]
        exact_mod_cast this
      have hmod : n % (M' : ℤ) = m % (M' : ℤ) := by
        have hv : (n % (M' : ℤ)).toNat = (m % (M' : ℤ)).toNat := congrArg Fin.val hidx
        have h1 := Int.emod_nonneg n (by exact_mod_cast hMpos.ne' : (M' : ℤ) ≠ 0)
        have h2 := Int.emod_nonneg m (by exact_mod_cast hMpos.ne' : (M' : ℤ) ≠ 0)
        omega
      have hdn := Int.emod_add_mul_ediv n (M' : ℤ)
      have hdm := Int.emod_add_mul_ediv m (M' : ℤ)
      have hq_mul : (M' : ℤ) * (n / (M' : ℤ)) = (M' : ℤ) * (m / (M' : ℤ)) := by rw [hq]
      omega
    · have hmem : β (idx n) s ∈ W'' (idx m) := hβeq ▸ hβ₀_sub (perm (idx m)) ⟨t, rfl⟩
      exact (hW''_disj hidx).le_bot ⟨hβ₀_sub (perm (idx n)) ⟨s, rfl⟩, hmem⟩
  -- Helper: bound on |Θ n t|
  have hΘ_bdd : ∀ n : ℤ, ∃ B : ℝ, 0 < B ∧ ∀ t : I, |Θ n t| < B := by
    intro n
    obtain ⟨t, _, ht⟩ := (isCompact_univ : IsCompact (univ : Set I)).exists_isMaxOn
      ⟨0, mem_univ _⟩ (hΘ_cont n).abs.continuousOn
    refine ⟨|Θ n t| + 1, by positivity, fun s => ?_⟩
    have hle : |Θ n s| ≤ |Θ n t| := ht (mem_univ s)
    linarith
  -- Lemma A: Θ n 1 < Θ m 1 for n < m.
  have hΘ1_strict : StrictMono (fun n : ℤ => Θ n 1) := by
    intro n m hnm
    by_contra hge
    push Not at hge
    have hlt : Θ m 1 < Θ n 1 := lt_of_le_of_ne hge (fun h =>
      hlift_disj hnm.ne 1 1 (Prod.ext h.symm (by rw [hΡ1, hΡ1])))
    obtain ⟨Bn, _, hBn⟩ := hΘ_bdd n
    obtain ⟨Bm, _, hBm⟩ := hΘ_bdd m
    let L : ℝ := max Bn Bm + 1
    have hL_pos : 0 < L := by positivity
    have hL_n : ∀ t, -L ≤ Θ n t ∧ Θ n t ≤ L := fun t => by
      have := abs_lt.mp (hBn t); constructor <;> linarith [le_max_left Bn Bm]
    have hL_m : ∀ t, -L ≤ Θ m t ∧ Θ m t ≤ L := fun t => by
      have := abs_lt.mp (hBm t); constructor <;> linarith [le_max_right Bn Bm]
    let revI : I → I := fun t => ⟨1 - t.1, sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩
    have hrevI_cont : Continuous revI := (continuous_const.sub continuous_subtype_val).subtype_mk _
    let p_m : Path (Θ m 1, r₂) (Θ m 0, r₁) :=
      { toFun := fun t => (Θ m (revI t), Ρ m (revI t))
        continuous_toFun := ((hΘ_cont m).comp hrevI_cont).prodMk ((hΡ_cont m).comp hrevI_cont)
        source' := by simp [revI, hΡ1]
        target' := by simp [revI, hΡ0] }
    let g := (horizPath (-L) (Θ m 1) r₂).trans (p_m.trans (horizPath (Θ m 0) L r₁))
    have hg_in : ∀ t : I, -L ≤ (g t).1 ∧ (g t).1 ≤ L ∧ r₁ ≤ (g t).2 ∧ (g t).2 ≤ r₂ := by
      intro t
      have hmem := concat_path_mem (horizPath (-L) (Θ m 1) r₂) (p_m.trans (horizPath (Θ m 0) L r₁)) t
      rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]
        have hb := horizPath_fst_between (x₁ := -L) (x₂ := Θ m 1) (y := r₂) u
        have hm1 := hL_m 1
        refine ⟨by linarith [le_min (le_refl (-L)) hm1.1],
                by linarith [max_le (by linarith : -L ≤ L) hm1.2], hr₁₂.le, le_rfl⟩
      · rw [← hu]
        rcases concat_path_mem p_m (horizPath (Θ m 0) L r₁) u with ⟨v, hv⟩ | ⟨v, hv⟩
        · rw [← hv]
          exact ⟨(hL_m _).1, (hL_m _).2, (hΡ_bounds m _).1, (hΡ_bounds m _).2⟩
        · rw [← hv]
          have hb := horizPath_fst_between (x₁ := Θ m 0) (x₂ := L) (y := r₁) v
          have hm0 := hL_m 0
          refine ⟨by linarith [le_min hm0.1 (by linarith : -L ≤ L)],
                  by linarith [max_le hm0.2 (le_refl L)], le_rfl, hr₁₂.le⟩
    obtain ⟨s, t, hst⟩ := rectangle_crossing (a := -L) (b := L) (c := r₁) (d := r₂)
      (by linarith) hr₁₂ ((hΘ_cont n).prodMk (hΡ_cont n)) g.continuous
      (fun s => ⟨(hL_n s).1, (hL_n s).2, (hΡ_bounds n s).1, (hΡ_bounds n s).2⟩)
      hg_in (hΡ0 n) (hΡ1 n) (by simp [g, horizPath]) (by simp [g, horizPath])
    have hmem := concat_path_mem (horizPath (-L) (Θ m 1) r₂) (p_m.trans (horizPath (Θ m 0) L r₁)) t
    rw [← hst] at hmem
    rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
    · have h2 : Ρ n s = r₂ := (congrArg Prod.snd hu).symm
      have hs1 : s = 1 := by
        by_contra hs1
        by_cases hs0 : s = 0
        · subst hs0; rw [hΡ0] at h2; linarith
        · linarith [(hΡ_int n s hs0 hs1).2]
      subst hs1
      have h1 := horizPath_fst_between (x₁ := -L) (x₂ := Θ m 1) (y := r₂) u
      have hm1 := hL_m 1
      have heq1 : (horizPath (-L) (Θ m 1) r₂ u).1 = Θ n 1 := congrArg Prod.fst hu
      have : max (-L) (Θ m 1) = Θ m 1 := max_eq_right hm1.1
      linarith
    · rcases concat_path_mem p_m (horizPath (Θ m 0) L r₁) u with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact hlift_disj hnm.ne s _ (hv.trans hu).symm
      · have h2 : Ρ n s = r₁ := (congrArg Prod.snd (hv.trans hu)).symm
        have hs0 : s = 0 := by
          by_contra hs0
          by_cases hs1 : s = 1
          · subst hs1; rw [hΡ1] at h2; linarith
          · linarith [(hΡ_int n s hs0 hs1).1]
        subst hs0
        have h1 := horizPath_fst_between (x₁ := Θ m 0) (x₂ := L) (y := r₁) v
        have hm0 := hL_m 0
        have heq1 : (horizPath (Θ m 0) L r₁ v).1 = Θ n 0 := congrArg Prod.fst (hv.trans hu)
        have : min (Θ m 0) L = Θ m 0 := min_eq_left hm0.2
        linarith [hΘ0_strict hnm]
  -- Lemma B: Rightmost intersection x_max n on y = ρ is strictly increasing in n.
  let ρ : ℝ := (r₁ + r₂) / 2
  have hρ1 : r₁ < ρ := by dsimp [ρ]; linarith
  have hρ2 : ρ < r₂ := by dsimp [ρ]; linarith
  have hhit_mid : ∀ n : ℤ, ∃ t_max : I, Ρ n t_max = ρ ∧
      ∀ t : I, Ρ n t = ρ → Θ n t ≤ Θ n t_max := by
    intro n
    let S : Set I := {t : I | Ρ n t = ρ}
    have hS_ne : S.Nonempty := by
      have hmem : ρ ∈ Icc (Ρ n 0) (Ρ n 1) := by rw [hΡ0, hΡ1]; exact ⟨hρ1.le, hρ2.le⟩
      have hsub := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) (hΡ_cont n).continuousOn hmem
      obtain ⟨t, _, ht⟩ := hsub
      exact ⟨t, ht⟩
    have hS_comp : IsCompact S := isCompact_univ.of_isClosed_subset
      (isClosed_eq (hΡ_cont n) continuous_const) (subset_univ _)
    obtain ⟨t_max, ht_mem, ht_max⟩ := hS_comp.exists_isMaxOn hS_ne (hΘ_cont n).continuousOn
    exact ⟨t_max, ht_mem, fun t ht => ht_max ht⟩
  choose t_max ht_max_ρ ht_max_le using hhit_mid
  let x_max (n : ℤ) : ℝ := Θ n (t_max n)
  have hxmax_strict : StrictMono x_max := by
    intro n m hnm
    obtain ⟨Bn, hBn_pos, hBn⟩ := hΘ_bdd n
    obtain ⟨Bm, _, hBm⟩ := hΘ_bdd m
    let L : ℝ := max Bn Bm + 1
    have hL_pos : 0 < L := by
      have : Bn ≤ max Bn Bm := le_max_left _ _
      linarith
    have hL_n : ∀ t, -L ≤ Θ n t ∧ Θ n t ≤ L := fun t => by
      have := abs_lt.mp (hBn t); constructor <;> linarith [le_max_left Bn Bm]
    have hL_m : ∀ t, -L ≤ Θ m t ∧ Θ m t ≤ L := fun t => by
      have := abs_lt.mp (hBm t); constructor <;> linarith [le_max_right Bn Bm]
    let seg_n : Path (Θ n 0, r₁) (x_max n, ρ) :=
      { toFun := fun u =>
          let s : I := ⟨u.1 * (t_max n).1, mul_nonneg u.2.1 (t_max n).2.1,
            (mul_le_of_le_one_left (t_max n).2.1 u.2.2).trans (t_max n).2.2⟩
          (Θ n s, Ρ n s)
        continuous_toFun := by
          have hc : Continuous (fun u : I => (⟨u.1 * (t_max n).1, mul_nonneg u.2.1 (t_max n).2.1,
              (mul_le_of_le_one_left (t_max n).2.1 u.2.2).trans (t_max n).2.2⟩ : I)) :=
            (continuous_subtype_val.mul continuous_const).subtype_mk _
          exact ((hΘ_cont n).comp hc).prodMk ((hΡ_cont n).comp hc)
        source' := by simp [hΡ0]
        target' := by simp [x_max, ht_max_ρ] }
    let g := (horizPath (-L) (Θ n 0) r₁).trans (seg_n.trans (horizPath (x_max n) L ρ))
    have hg_in : ∀ t : I, -L ≤ (g t).1 ∧ (g t).1 ≤ L ∧ r₁ ≤ (g t).2 ∧ (g t).2 ≤ r₂ := by
      intro t
      rcases concat_path_mem (horizPath (-L) (Θ n 0) r₁) (seg_n.trans (horizPath (x_max n) L ρ)) t with
        ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]
        have hb := horizPath_fst_between (x₁ := -L) (x₂ := Θ n 0) (y := r₁) u
        have hn0 := hL_n 0
        refine ⟨by linarith [le_min (le_refl (-L)) hn0.1],
                by linarith [max_le (by linarith : -L ≤ L) hn0.2], le_rfl, hr₁₂.le⟩
      · rw [← hu]
        rcases concat_path_mem seg_n (horizPath (x_max n) L ρ) u with ⟨v, hv⟩ | ⟨v, hv⟩
        · rw [← hv]
          exact ⟨(hL_n _).1, (hL_n _).2, (hΡ_bounds n _).1, (hΡ_bounds n _).2⟩
        · rw [← hv]
          have hb := horizPath_fst_between (x₁ := x_max n) (x₂ := L) (y := ρ) v
          have hnx := hL_n (t_max n)
          refine ⟨by linarith [le_min hnx.1 (by linarith : -L ≤ L)],
                  by linarith [max_le hnx.2 (le_refl L)], hρ1.le, hρ2.le⟩
    obtain ⟨s, t, hst⟩ := rectangle_crossing (a := -L) (b := L) (c := r₁) (d := r₂)
      (by linarith) hr₁₂ ((hΘ_cont m).prodMk (hΡ_cont m)) g.continuous
      (fun s => ⟨(hL_m s).1, (hL_m s).2, (hΡ_bounds m s).1, (hΡ_bounds m s).2⟩)
      hg_in (hΡ0 m) (hΡ1 m) (by simp [g, horizPath]) (by simp [g, horizPath])
    have hmem := concat_path_mem (horizPath (-L) (Θ n 0) r₁) (seg_n.trans (horizPath (x_max n) L ρ)) t
    rw [← hst] at hmem
    rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩
    · have h2 : Ρ m s = r₁ := (congrArg Prod.snd hu).symm
      have hs0 : s = 0 := by
        by_contra hs0
        by_cases hs1 : s = 1
        · subst hs1; rw [hΡ1] at h2; linarith
        · linarith [(hΡ_int m s hs0 hs1).1]
      subst hs0
      have h1 := horizPath_fst_between (x₁ := -L) (x₂ := Θ n 0) (y := r₁) u
      have hn0 := hL_n 0
      have heq1 : (horizPath (-L) (Θ n 0) r₁ u).1 = Θ m 0 := congrArg Prod.fst hu
      have : max (-L) (Θ n 0) = Θ n 0 := max_eq_right hn0.1
      linarith [hΘ0_strict hnm]
    · rcases concat_path_mem seg_n (horizPath (x_max n) L ρ) u with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact absurd (hv.trans hu).symm (hlift_disj hnm.ne.symm s _)
      · have h2 : Ρ m s = ρ := (congrArg Prod.snd (hv.trans hu)).symm
        have h1 := horizPath_fst_between (x₁ := x_max n) (x₂ := L) (y := ρ) v
        have hnx := hL_n (t_max n)
        have heq1 : (horizPath (x_max n) L ρ v).1 = Θ m s := congrArg Prod.fst (hv.trans hu)
        have : min (x_max n) L = x_max n := min_eq_left hnx.2
        have hle : x_max n ≤ Θ m s := by linarith
        have hne_pt : x_max n ≠ Θ m s := fun heq =>
          hlift_disj hnm.ne (t_max n) s (Prod.ext heq (by rw [ht_max_ρ, h2]))
        exact (lt_of_le_of_ne hle hne_pt).trans_le (ht_max_le m s h2)
  -- Lemma C: First hit of (Θ (n+1), Ρ (n+1)) on [x_max n, ∞) × {ρ}, and a point of K in between.
  have hfirst_hit : ∀ n : ℤ, ∃ t_hit : I,
      Ρ (n + 1) t_hit = ρ ∧ x_max n < Θ (n + 1) t_hit ∧
      ∀ t : I, Ρ (n + 1) t = ρ → x_max n ≤ Θ (n + 1) t → Θ (n + 1) t_hit ≤ Θ (n + 1) t := by
    intro n
    let S : Set I := {t : I | Ρ (n + 1) t = ρ ∧ x_max n ≤ Θ (n + 1) t}
    have hS_ne : S.Nonempty := ⟨t_max (n + 1), ht_max_ρ (n + 1), (hxmax_strict (lt_add_one n)).le⟩
    have hS_comp : IsCompact S := isCompact_univ.of_isClosed_subset
      ((isClosed_eq (hΡ_cont (n + 1)) continuous_const).inter
        (isClosed_le continuous_const (hΘ_cont (n + 1)))) (subset_univ _)
    obtain ⟨t_hit, ht_mem, ht_min⟩ := hS_comp.exists_isMinOn hS_ne (hΘ_cont (n + 1)).continuousOn
    have hlt : x_max n < Θ (n + 1) t_hit := lt_of_le_of_ne ht_mem.2 fun heq =>
      hlift_disj (by omega : n ≠ n + 1) (t_max n) t_hit (Prod.ext heq (by rw [ht_max_ρ, ht_mem.1]))
    exact ⟨t_hit, ht_mem.1, hlt, fun t h1 h2 => ht_min ⟨h1, h2⟩⟩
  choose t_hit ht_hit_ρ ht_hit_gt ht_hit_min using hfirst_hit
  let y_hit (n : ℤ) : ℝ := Θ (n + 1) (t_hit n)
  -- For each i : Fin M', find ξ i ∈ (x_max i, y_hit i) with k i = ρ * exp (ξ i * I) ∈ K.
  have hK_pt : ∀ i : Fin M', ∃ ξ : ℝ,
      x_max (i : ℤ) < ξ ∧ ξ < y_hit (i : ℤ) ∧
      (ρ : ℂ) * Complex.exp ((ξ : ℂ) * Complex.I) ∈ K := by
    intro i
    let n : ℤ := (i : ℤ)
    let arc : I → ℂ := fun u =>
      (ρ : ℂ) * Complex.exp ((((1 - u.1) * x_max n + u.1 * y_hit n : ℝ) : ℂ) * Complex.I)
    have harc_cont : Continuous arc := by fun_prop
    have harc_ball : ∀ u, arc u ∈ Metric.ball (0 : ℂ) r₃ := by
      intro u
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [arc]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ2.trans hr₂₃
    have harc0 : arc 0 ∈ W'' (idx n) := by
      dsimp only [arc]
      simp only [Set.Icc.coe_zero]
      have : (1 - (0 : ℝ)) * x_max n + (0 : ℝ) * y_hit n = Θ n (t_max n) := by simp [x_max]
      rw [this, ← ht_max_ρ n, hE_eq n (t_max n)]
      exact hβ₀_sub (perm (idx n)) ⟨t_max n, rfl⟩
    have harc1 : arc 1 ∈ W'' (idx (n + 1)) := by
      dsimp only [arc]
      simp only [Set.Icc.coe_one]
      have : (1 - (1 : ℝ)) * x_max n + (1 : ℝ) * y_hit n = Θ (n + 1) (t_hit n) := by simp [y_hit]
      rw [this, ← ht_hit_ρ n, hE_eq (n + 1) (t_hit n)]
      exact hβ₀_sub (perm (idx (n + 1))) ⟨t_hit n, rfl⟩
    have hidx_ne : idx n ≠ idx (n + 1) := by
      intro h
      have hv : (n % (M' : ℤ)).toNat = ((n + 1) % (M' : ℤ)).toNat := congrArg Fin.val h
      have h1 : n % (M' : ℤ) = (i : ℤ) := by
        dsimp only [n]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)
      have h2 : (n + 1) % (M' : ℤ) = if (i : ℕ) + 1 < M' then (i : ℤ) + 1 else 0 := by
        dsimp only [n]
        split_ifs with hlt
        · exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
        · have : ((i : ℤ) + 1 : ℤ) = (M' : ℤ) := by omega
          rw [this, Int.emod_self]
      rw [h1, h2] at hv
      split_ifs at hv <;> omega
    have hex_K : ∃ u : I, arc u ∈ K := by
      by_contra hno
      push Not at hno
      have hpc_arc : IsPathConnected (range arc) := by
        refine ⟨arc 0, ⟨0, rfl⟩, ?_⟩
        rintro _ ⟨u, rfl⟩
        refine ⟨{ toFun := fun s => arc ⟨s.1 * u.1, mul_nonneg s.2.1 u.2.1,
                    mul_le_one₀ s.2.2 u.2.1 u.2.2⟩
                  continuous_toFun := harc_cont.comp
                    ((continuous_subtype_val.mul continuous_const).subtype_mk _)
                  source' := by simp
                  target' := by simp }, fun s => ⟨_, rfl⟩⟩
      have hsubK : range arc ⊆ Kᶜ := by rintro _ ⟨u, rfl⟩; exact hno u
      have harc0U : arc 0 ∈ U := (hW'_sub (perm (idx n)) harc0).1
      have hU_sub : range arc ⊆ U := by
        intro w hw
        change w ∈ pathComponentIn Kᶜ x₀
        rw [← pathComponentIn_congr harc0U]
        exact hpc_arc.subset_pathComponentIn ⟨0, rfl⟩ hsubK hw
      have hUB_sub : range arc ⊆ U ∩ Metric.ball (0 : ℂ) r₃ :=
        fun w hw => ⟨hU_sub hw, by rcases hw with ⟨u, rfl⟩; exact harc_ball u⟩
      obtain ⟨a, _, ha_eq⟩ := hW' (perm (idx n))
      have harc1_in : arc 1 ∈ W'' (idx n) := by
        change arc 1 ∈ W' (perm (idx n))
        have harc0' : arc 0 ∈ W' (perm (idx n)) := harc0
        rw [ha_eq] at harc0' ⊢
        rw [← pathComponentIn_congr harc0']
        exact hpc_arc.subset_pathComponentIn ⟨0, rfl⟩ hUB_sub ⟨1, rfl⟩
      exact (hW''_disj hidx_ne).le_bot ⟨harc1_in, harc1⟩
    obtain ⟨u, huK⟩ := hex_K
    have hu0 : u ≠ 0 := by
      intro h0
      subst h0
      have hU0 : arc 0 ∈ U := (hW'_sub (perm (idx n)) harc0).1
      exact (pathComponentIn_subset hU0) huK
    have hu1 : u ≠ 1 := by
      intro h1
      subst h1
      have hU1 : arc 1 ∈ U := (hW'_sub (perm (idx (n + 1))) harc1).1
      exact (pathComponentIn_subset hU1) huK
    have hu_pos : 0 < u.1 := lt_of_le_of_ne u.2.1 (fun h => hu0 (Subtype.ext h.symm))
    have hu_lt1 : u.1 < 1 := lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))
    have hxy : x_max n < y_hit n := ht_hit_gt n
    refine ⟨(1 - u.1) * x_max n + u.1 * y_hit n, by nlinarith, by nlinarith, huK⟩
  choose ξ hξ_lo hξ_hi hξ_K using hK_pt
  -- Periodicity helpers for x_max and y_hit.
  have hΘ_shift : ∀ (n : ℤ) (q : ℤ) (t : I), Θ (n + q * M') t = Θ n t + (q : ℝ) * (2 * Real.pi) := by
    intro n q t
    have hidx_eq : idx (n + q * M') = idx n := by
      apply Fin.ext
      dsimp only [idx]
      rw [Int.add_mul_emod_self_right]
    have hdiv_eq : (n + q * (M' : ℤ)) / (M' : ℤ) = n / (M' : ℤ) + q :=
      Int.add_mul_ediv_right n q (by exact_mod_cast hMpos.ne')
    dsimp only [Θ]
    rw [hidx_eq, hdiv_eq]
    push_cast
    ring
  have hΡ_shift : ∀ (n : ℤ) (q : ℤ) (t : I), Ρ (n + q * M') t = Ρ n t := by
    intro n q t
    have hidx_eq : idx (n + q * M') = idx n := by
      apply Fin.ext
      dsimp only [idx]
      rw [Int.add_mul_emod_self_right]
    dsimp only [Ρ]
    rw [hidx_eq]
  have hxmax_shift : ∀ (n q : ℤ), x_max (n + q * M') = x_max n + (q : ℝ) * (2 * Real.pi) := by
    intro n q
    apply le_antisymm
    · have h1 := ht_max_le n (t_max (n + q * M')) (by simpa [hΡ_shift] using ht_max_ρ (n + q * M'))
      dsimp only [x_max] at h1 ⊢
      rw [hΘ_shift n q]
      linarith
    · have h1 := ht_max_le (n + q * M') (t_max n) (by rw [hΡ_shift]; exact ht_max_ρ n)
      dsimp only [x_max] at h1 ⊢
      rw [hΘ_shift n q] at h1
      linarith
  have hyhit_shift : ∀ (n q : ℤ), y_hit (n + q * M') = y_hit n + (q : ℝ) * (2 * Real.pi) := by
    intro n q
    have h1eq : (n + q * (M' : ℤ)) + 1 = (n + 1) + q * (M' : ℤ) := by ring
    apply le_antisymm
    · have hmem1 : Ρ (n + q * M' + 1) (t_hit n) = ρ := by rw [h1eq, hΡ_shift]; exact ht_hit_ρ n
      have hmem2 : x_max (n + q * M') ≤ Θ (n + q * M' + 1) (t_hit n) := by
        rw [hxmax_shift, h1eq, hΘ_shift]
        linarith [ht_hit_gt n]
      have hle := ht_hit_min (n + q * M') (t_hit n) hmem1 hmem2
      dsimp only [y_hit] at hle ⊢
      simp only [h1eq, hΘ_shift] at hle ⊢
      exact hle
    · have hmem1 : Ρ (n + 1) (t_hit (n + q * M')) = ρ := by
        have := ht_hit_ρ (n + q * M'); rwa [h1eq, hΡ_shift] at this
      have hmem2 : x_max n ≤ Θ (n + 1) (t_hit (n + q * M')) := by
        have := ht_hit_gt (n + q * M')
        rw [hxmax_shift, h1eq, hΘ_shift] at this
        linarith
      have hle := ht_hit_min n (t_hit (n + q * M')) hmem1 hmem2
      dsimp only [y_hit] at hle ⊢
      rw [h1eq, hΘ_shift]
      linarith
  -- Helper for Lemma D: given n₁ < n₂ and a lifted curve (φ, τ) in ℝ × (r₁, r₂)
  -- starting at (ξ_ext n₁, ρ) and ending at (ξ_ext n₂, ρ) whose projection lies in K, derive False.
  let ξ_ext (n : ℤ) : ℝ := ξ (idx n) + ((n / (M' : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
  have hξ_ext_bounds : ∀ n : ℤ, x_max n < ξ_ext n ∧ ξ_ext n < y_hit n := by
    intro n
    have hdn : ((idx n : ℕ) : ℤ) + (n / (M' : ℤ)) * (M' : ℤ) = n := by
      have h1 := Int.emod_nonneg n (by exact_mod_cast hMpos.ne' : (M' : ℤ) ≠ 0)
      have h2 := Int.emod_add_mul_ediv n (M' : ℤ)
      dsimp only [idx]
      rw [Int.toNat_of_nonneg h1]
      linarith
    have hlo := hξ_lo (idx n)
    have hhi := hξ_hi (idx n)
    have hx := hxmax_shift ((idx n : ℕ) : ℤ) (n / (M' : ℤ))
    have hy := hyhit_shift ((idx n : ℕ) : ℤ) (n / (M' : ℤ))
    rw [hdn] at hx hy
    dsimp only [ξ_ext]
    constructor <;> linarith
  have hsep_ordered : ∀ {n₁ n₂ : ℤ}, n₁ < n₂ →
      ∀ (φ τ : I → ℝ), Continuous φ → Continuous τ →
        (∀ t, r₁ < τ t ∧ τ t < r₂) →
        (∀ t, (τ t : ℂ) * Complex.exp ((φ t : ℂ) * Complex.I) ∈ K) →
        φ 0 = ξ_ext n₁ → τ 0 = ρ → φ 1 = ξ_ext n₂ → τ 1 = ρ → False := by
    intro n₁ n₂ hlt φ τ hφ_cont hτ_cont hτ_int hK_proj hφ0 hτ0 hφ1 hτ1
    let nStar : ℤ := n₁ + 1
    have hn1_lt : n₁ < nStar := lt_add_one n₁
    have hnStar_le : nStar ≤ n₂ := hlt
    have hnStar_lt : nStar < n₂ + 1 := by omega
    -- Bounds to pick L for rectangle [-L, L] × [r₁, r₂]
    obtain ⟨B₁, _, hB₁⟩ := hΘ_bdd n₁
    obtain ⟨Bs, _, hBs⟩ := hΘ_bdd nStar
    obtain ⟨B₂, _, hB₂⟩ := hΘ_bdd (n₂ + 1)
    obtain ⟨tφ, _, htφ⟩ := (isCompact_univ : IsCompact (univ : Set I)).exists_isMaxOn
      ⟨0, mem_univ _⟩ hφ_cont.abs.continuousOn
    let Bφ : ℝ := |φ tφ| + 1
    have hBφ : ∀ t, |φ t| < Bφ := fun t => by
      have hle : |φ t| ≤ |φ tφ| := htφ (mem_univ t)
      linarith
    let L : ℝ := max (max B₁ Bs) (max B₂ Bφ) + 1
    have hL_n1 : ∀ t, -L ≤ Θ n₁ t ∧ Θ n₁ t ≤ L := fun t => by
      have := abs_lt.mp (hB₁ t)
      have hle : B₁ ≤ max (max B₁ Bs) (max B₂ Bφ) := le_trans (le_max_left _ _) (le_max_left _ _)
      constructor <;> linarith
    have hL_ns : ∀ t, -L ≤ Θ nStar t ∧ Θ nStar t ≤ L := fun t => by
      have := abs_lt.mp (hBs t)
      have hle : Bs ≤ max (max B₁ Bs) (max B₂ Bφ) := le_trans (le_max_right _ _) (le_max_left _ _)
      constructor <;> linarith
    have hL_n2 : ∀ t, -L ≤ Θ (n₂ + 1) t ∧ Θ (n₂ + 1) t ≤ L := fun t => by
      have := abs_lt.mp (hB₂ t)
      have hle : B₂ ≤ max (max B₁ Bs) (max B₂ Bφ) := le_trans (le_max_left _ _) (le_max_right _ _)
      constructor <;> linarith
    have hL_φ : ∀ t, -L ≤ φ t ∧ φ t ≤ L := fun t => by
      have := abs_lt.mp (hBφ t)
      have hle : Bφ ≤ max (max B₁ Bs) (max B₂ Bφ) := le_trans (le_max_right _ _) (le_max_right _ _)
      constructor <;> linarith
    have hL_pos : 0 < L := by
      have : (0 : ℝ) < Bφ := by positivity
      have hle : Bφ ≤ max (max B₁ Bs) (max B₂ Bφ) := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    -- Build the 7-piece path g from (-L, r₁) to (L, r₂) avoiding (Θ nStar, Ρ nStar).
    let p1 : Path (-L, r₁) (Θ n₁ 0, r₁) := horizPath (-L) (Θ n₁ 0) r₁
    let p2 : Path (Θ n₁ 0, r₁) (x_max n₁, ρ) :=
      { toFun := fun u =>
          let s : I := ⟨u.1 * (t_max n₁).1, mul_nonneg u.2.1 (t_max n₁).2.1,
            (mul_le_of_le_one_left (t_max n₁).2.1 u.2.2).trans (t_max n₁).2.2⟩
          (Θ n₁ s, Ρ n₁ s)
        continuous_toFun := by
          have hc : Continuous (fun u : I => (⟨u.1 * (t_max n₁).1, mul_nonneg u.2.1 (t_max n₁).2.1,
              (mul_le_of_le_one_left (t_max n₁).2.1 u.2.2).trans (t_max n₁).2.2⟩ : I)) :=
            (continuous_subtype_val.mul continuous_const).subtype_mk _
          exact ((hΘ_cont n₁).comp hc).prodMk ((hΡ_cont n₁).comp hc)
        source' := by simp [hΡ0]
        target' := by simp [x_max, ht_max_ρ] }
    let p3 : Path (x_max n₁, ρ) (φ 0, ρ) := horizPath (x_max n₁) (φ 0) ρ
    let p4 : Path (φ 0, ρ) (φ 1, ρ) :=
      { toFun := fun t => (φ t, τ t)
        continuous_toFun := hφ_cont.prodMk hτ_cont
        source' := by simp [hτ0]
        target' := by simp [hτ1] }
    let p5 : Path (φ 1, ρ) (y_hit n₂, ρ) := horizPath (φ 1) (y_hit n₂) ρ
    let p6 : Path (y_hit n₂, ρ) (Θ (n₂ + 1) 1, r₂) :=
      { toFun := fun u =>
          let s : I := ⟨(t_hit n₂).1 + u.1 * (1 - (t_hit n₂).1),
            by nlinarith [(t_hit n₂).2.1, (t_hit n₂).2.2, u.2.1],
            by nlinarith [(t_hit n₂).2.1, (t_hit n₂).2.2, u.2.2]⟩
          (Θ (n₂ + 1) s, Ρ (n₂ + 1) s)
        continuous_toFun := by
          have hc : Continuous (fun u : I => (⟨(t_hit n₂).1 + u.1 * (1 - (t_hit n₂).1),
              by nlinarith [(t_hit n₂).2.1, (t_hit n₂).2.2, u.2.1],
              by nlinarith [(t_hit n₂).2.1, (t_hit n₂).2.2, u.2.2]⟩ : I)) :=
            (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
          exact ((hΘ_cont (n₂ + 1)).comp hc).prodMk ((hΡ_cont (n₂ + 1)).comp hc)
        source' := by simp [y_hit, ht_hit_ρ]
        target' := by
          have h1 : (⟨(t_hit n₂).1 + (1 : I).1 * (1 - (t_hit n₂).1),
              by nlinarith [(t_hit n₂).2.1, (t_hit n₂).2.2, (1 : I).2.1],
              by nlinarith [(t_hit n₂).2.1, (t_hit n₂).2.2, (1 : I).2.2]⟩ : I) = 1 :=
            Subtype.ext (by simp)
          show (Θ (n₂ + 1) _, Ρ (n₂ + 1) _) = (Θ (n₂ + 1) 1, r₂)
          rw [h1, hΡ1] }
    let p7 : Path (Θ (n₂ + 1) 1, r₂) (L, r₂) := horizPath (Θ (n₂ + 1) 1) L r₂
    let g := p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans p7)))))
    have hInRect : ∀ z : ℝ × ℝ,
        (z ∈ range p1 ∨ z ∈ range p2 ∨ z ∈ range p3 ∨ z ∈ range p4 ∨
          z ∈ range p5 ∨ z ∈ range p6 ∨ z ∈ range p7) →
        -L ≤ z.1 ∧ z.1 ≤ L ∧ r₁ ≤ z.2 ∧ z.2 ≤ r₂ := by
      intro z hz
      rcases hz with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have hb := horizPath_fst_between (x₁ := -L) (x₂ := Θ n₁ 0) (y := r₁) u
        have h0 := hL_n1 0
        exact ⟨by linarith [le_min (le_refl (-L)) h0.1], by linarith [max_le (by linarith : -L ≤ L) h0.2], le_rfl, hr₁₂.le⟩
      · exact ⟨(hL_n1 _).1, (hL_n1 _).2, (hΡ_bounds n₁ _).1, (hΡ_bounds n₁ _).2⟩
      · have hb := horizPath_fst_between (x₁ := x_max n₁) (x₂ := φ 0) (y := ρ) u
        have hx := hL_n1 (t_max n₁)
        have h0 := hL_φ 0
        exact ⟨by linarith [le_min hx.1 h0.1], by linarith [max_le hx.2 h0.2], hρ1.le, hρ2.le⟩
      · exact ⟨(hL_φ u).1, (hL_φ u).2, (hτ_int u).1.le, (hτ_int u).2.le⟩
      · have hb := horizPath_fst_between (x₁ := φ 1) (x₂ := y_hit n₂) (y := ρ) u
        have h1 := hL_φ 1
        have hy := hL_n2 (t_hit n₂)
        exact ⟨by linarith [le_min h1.1 hy.1], by linarith [max_le h1.2 hy.2], hρ1.le, hρ2.le⟩
      · exact ⟨(hL_n2 _).1, (hL_n2 _).2, (hΡ_bounds (n₂ + 1) _).1, (hΡ_bounds (n₂ + 1) _).2⟩
      · have hb := horizPath_fst_between (x₁ := Θ (n₂ + 1) 1) (x₂ := L) (y := r₂) u
        have h1 := hL_n2 1
        exact ⟨by linarith [le_min h1.1 (by linarith : -L ≤ L)], by linarith [max_le h1.2 (le_refl L)], hr₁₂.le, le_rfl⟩
    have hg_mem : ∀ t : I, g t ∈ range p1 ∨ g t ∈ range p2 ∨ g t ∈ range p3 ∨ g t ∈ range p4 ∨
        g t ∈ range p5 ∨ g t ∈ range p6 ∨ g t ∈ range p7 := by
      intro t
      have h1 := concat_path_mem p1 (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans p7))))) t
      rcases h1 with h | ⟨t2, ht2⟩
      · exact Or.inl h
      · rw [← ht2]
        rcases concat_path_mem p2 (p3.trans (p4.trans (p5.trans (p6.trans p7)))) t2 with h | ⟨t3, ht3⟩
        · exact Or.inr (Or.inl h)
        · rw [← ht3]
          rcases concat_path_mem p3 (p4.trans (p5.trans (p6.trans p7))) t3 with h | ⟨t4, ht4⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · rw [← ht4]
            rcases concat_path_mem p4 (p5.trans (p6.trans p7)) t4 with h | ⟨t5, ht5⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · rw [← ht5]
              rcases concat_path_mem p5 (p6.trans p7) t5 with h | ⟨t6, ht6⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · rw [← ht6]
                rcases concat_path_mem p6 p7 t6 with h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    obtain ⟨s, t, hst⟩ := rectangle_crossing (a := -L) (b := L) (c := r₁) (d := r₂)
      (by linarith) hr₁₂ ((hΘ_cont nStar).prodMk (hΡ_cont nStar)) g.continuous
      (fun s => ⟨(hL_ns s).1, (hL_ns s).2, (hΡ_bounds nStar s).1, (hΡ_bounds nStar s).2⟩)
      (fun t => hInRect (g t) (hg_mem t))
      (hΡ0 nStar) (hΡ1 nStar) (by simp [g, p1, horizPath]) (by simp [g, p7, horizPath])
    have hhit := hg_mem t
    rw [← hst] at hhit
    rcases hhit with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · -- p1: bottom (-L, r₁) -> (Θ n₁ 0, r₁)
      have h2 : Ρ nStar s = r₁ := (congrArg Prod.snd hu).symm
      have hs0 : s = 0 := by
        by_contra hs0
        by_cases hs1 : s = 1
        · subst hs1; rw [hΡ1] at h2; linarith
        · linarith [(hΡ_int nStar s hs0 hs1).1]
      subst hs0
      have hb := horizPath_fst_between (x₁ := -L) (x₂ := Θ n₁ 0) (y := r₁) u
      have heq1 : (horizPath (-L) (Θ n₁ 0) r₁ u).1 = Θ nStar 0 := congrArg Prod.fst hu
      have : max (-L) (Θ n₁ 0) = Θ n₁ 0 := max_eq_right (hL_n1 0).1
      linarith [hΘ0_strict hn1_lt]
    · -- p2: on (Θ n₁, Ρ n₁)
      exact hlift_disj hn1_lt.ne.symm s _ hu.symm
    · -- p3: horizontal (x_max n₁, ρ) -> (φ 0, ρ) with φ 0 = ξ_ext n₁ < y_hit n₁
      have h2 : Ρ nStar s = ρ := (congrArg Prod.snd hu).symm
      have hb := horizPath_fst_between (x₁ := x_max n₁) (x₂ := φ 0) (y := ρ) u
      have heq1 : (horizPath (x_max n₁) (φ 0) ρ u).1 = Θ nStar s := congrArg Prod.fst hu
      have hξ1 := hξ_ext_bounds n₁
      have hmin : min (x_max n₁) (φ 0) = x_max n₁ := min_eq_left (by linarith)
      have hmax : max (x_max n₁) (φ 0) = φ 0 := max_eq_right (by linarith)
      have hge_x : x_max n₁ ≤ Θ (n₁ + 1) s := by change x_max n₁ ≤ Θ nStar s; linarith
      have hle_y : y_hit n₁ ≤ Θ (n₁ + 1) s := ht_hit_min n₁ s h2 hge_x
      linarith
    · -- p4: on (φ, τ), whose projection lies in K, while (Θ nStar, Ρ nStar) projects to U ⊆ Kᶜ
      have h1 : φ u = Θ nStar s := congrArg Prod.fst hu
      have h2 : τ u = Ρ nStar s := congrArg Prod.snd hu
      have hmemK : β (idx nStar) s ∈ K := by
        rw [← hE_eq nStar s, ← h1, ← h2]
        exact hK_proj u
      have hmemU : β (idx nStar) s ∈ U := (hW'_sub (perm (idx nStar)) (hβ₀_sub (perm (idx nStar)) ⟨s, rfl⟩)).1
      exact (pathComponentIn_subset hmemU) hmemK
    · -- p5: horizontal (φ 1, ρ) -> (y_hit n₂, ρ) with x_max nStar ≤ x_max n₂ < φ 1
      have h2 : Ρ nStar s = ρ := (congrArg Prod.snd hu).symm
      have hb := horizPath_fst_between (x₁ := φ 1) (x₂ := y_hit n₂) (y := ρ) u
      have heq1 : (horizPath (φ 1) (y_hit n₂) ρ u).1 = Θ nStar s := congrArg Prod.fst hu
      have hξ2 := hξ_ext_bounds n₂
      have hmin : min (φ 1) (y_hit n₂) = φ 1 := min_eq_left (by linarith)
      have hle_ns : Θ nStar s ≤ x_max nStar := ht_max_le nStar s h2
      have hns_n2 : x_max nStar ≤ x_max n₂ := hxmax_strict.monotone hnStar_le
      linarith
    · -- p6: on (Θ (n₂ + 1), Ρ (n₂ + 1))
      exact hlift_disj hnStar_lt.ne s _ hu.symm
    · -- p7: top (Θ (n₂ + 1) 1, r₂) -> (L, r₂)
      have h2 : Ρ nStar s = r₂ := (congrArg Prod.snd hu).symm
      have hs1 : s = 1 := by
        by_contra hs1
        by_cases hs0 : s = 0
        · subst hs0; rw [hΡ0] at h2; linarith
        · linarith [(hΡ_int nStar s hs0 hs1).2]
      subst hs1
      have hb := horizPath_fst_between (x₁ := Θ (n₂ + 1) 1) (x₂ := L) (y := r₂) u
      have heq1 : (horizPath (Θ (n₂ + 1) 1) L r₂ u).1 = Θ nStar 1 := congrArg Prod.fst hu
      have : min (Θ (n₂ + 1) 1) L = Θ (n₂ + 1) 1 := min_eq_left (hL_n2 1).2
      linarith [hΘ1_strict hnStar_lt]
  -- Step 5: Pick t_K i ∈ I with γ (t_K i) = ρ * exp (ξ i * I), prove |t_K i - t_K j| ≥ δ for i ≠ j!
  have hex_tK : ∀ i : Fin M', ∃ t : I, γ t = (ρ : ℂ) * Complex.exp ((ξ i : ℂ) * Complex.I) := by
    intro i
    have hmem : (ρ : ℂ) * Complex.exp ((ξ i : ℂ) * Complex.I) ∈ range γ := hγ_range.symm ▸ hξ_K i
    exact hmem
  choose t_K ht_K using hex_tK
  have hsep_times : ∀ {i j : Fin M'}, i ≠ j → δ ≤ |((t_K i : ℝ) - (t_K j : ℝ))| := by
    intro i j hij
    -- Consider the restriction of γ from t_K i to t_K j.
    let seg : I → I := fun u =>
      ⟨(t_K i).1 + u.1 * ((t_K j).1 - (t_K i).1),
        by
          rcases le_total (t_K i).1 (t_K j).1 with h | h
          · nlinarith [(t_K i).2.1, u.2.1, h]
          · nlinarith [(t_K j).2.1, u.2.2, h],
        by
          rcases le_total (t_K i).1 (t_K j).1 with h | h
          · nlinarith [(t_K j).2.2, u.2.2, h]
          · nlinarith [(t_K i).2.2, u.2.1, h]⟩
    have hseg_cont : Continuous seg :=
      (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
    have hseg0 : seg 0 = t_K i := Subtype.ext (by simp [seg])
    have hseg1 : seg 1 = t_K j := Subtype.ext (by simp [seg])
    let c : I → ℂ := γ ∘ seg
    have hc_cont : Continuous c := hγ_cont.comp hseg_cont
    have hex_exit : ∃ u : I, ‖c u‖ ≤ r₁ ∨ r₂ ≤ ‖c u‖ := by
      by_contra hno
      push Not at hno
      have hc_ne : ∀ u, c u ≠ 0 := fun u h0 => by
        have := (hno u).1; rw [h0, norm_zero] at this; linarith
      obtain ⟨φ₀, hφ₀_cont, hφ₀_eq⟩ := angle_lift_interval hc_cont hc_ne
      -- Shift φ₀ so φ 0 = ξ i
      have h0_eq : (ρ : ℂ) * Complex.exp ((φ₀ 0 : ℂ) * Complex.I) =
          (ρ : ℂ) * Complex.exp ((ξ i : ℂ) * Complex.I) := by
        have hc0 : c 0 = (ρ : ℂ) * Complex.exp ((ξ i : ℂ) * Complex.I) := by
          dsimp [c]; rw [hseg0, ht_K i]
        have hnc0 : ‖c 0‖ = ρ := by
          rw [hc0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have := hφ₀_eq 0
        rw [hnc0, hc0] at this
        exact this
      have hρ_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast (show (ρ : ℝ) ≠ 0 by linarith)
      obtain ⟨k₀, hk₀⟩ := (exp_mul_I_eq_iff _ _).mp (mul_left_cancel₀ hρ_ne h0_eq)
      let φ : I → ℝ := fun u => φ₀ u - (k₀ : ℝ) * (2 * Real.pi)
      have hφ_cont : Continuous φ := hφ₀_cont.sub continuous_const
      have hφ0 : φ 0 = ξ i := by dsimp [φ]; linarith
      have hφ_eq : ∀ u, (‖c u‖ : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I) = c u := by
        intro u
        have h1 : Complex.exp ((φ u : ℂ) * Complex.I) = Complex.exp ((φ₀ u : ℂ) * Complex.I) := by
          rw [exp_mul_I_eq_iff]
          exact ⟨-k₀, by dsimp [φ]; push_cast; ring⟩
        rw [h1]
        exact hφ₀_eq u
      -- At u = 1: φ 1 = ξ j + q * 2π for some q : ℤ
      have hc1 : c 1 = (ρ : ℂ) * Complex.exp ((ξ j : ℂ) * Complex.I) := by
        dsimp [c]; rw [hseg1, ht_K j]
      have hnc1 : ‖c 1‖ = ρ := by
        rw [hc1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1_eq : (ρ : ℂ) * Complex.exp ((φ 1 : ℂ) * Complex.I) =
          (ρ : ℂ) * Complex.exp ((ξ j : ℂ) * Complex.I) := by
        have := hφ_eq 1; rwa [hnc1, hc1] at this
      obtain ⟨q, hq⟩ := (exp_mul_I_eq_iff _ _).mp (mul_left_cancel₀ hρ_ne h1_eq)
      let n₁ : ℤ := (i : ℤ)
      let n₂ : ℤ := (j : ℤ) + q * (M' : ℤ)
      have hn1_idx : idx n₁ = i := by
        apply Fin.ext; dsimp [idx, n₁]
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)]
        simp
      have hn1_div : n₁ / (M' : ℤ) = 0 := by
        dsimp only [n₁]
        exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)
      have hn2_idx : idx n₂ = j := by
        apply Fin.ext; dsimp [idx, n₂]
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)]
        simp
      have hn2_div : n₂ / (M' : ℤ) = q := by
        dsimp [n₂]
        rw [Int.add_mul_ediv_right _ _ (by exact_mod_cast hMpos.ne'),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt), zero_add]
      have hφ0_ext : φ 0 = ξ_ext n₁ := by dsimp [ξ_ext]; rw [hn1_idx, hn1_div]; simp [hφ0]
      have hφ1_ext : φ 1 = ξ_ext n₂ := by dsimp [ξ_ext]; rw [hn2_idx, hn2_div]; linarith
      have hnc0 : ‖c 0‖ = ρ := by
        have hc0 : c 0 = (ρ : ℂ) * Complex.exp ((ξ i : ℂ) * Complex.I) := by
          dsimp [c]; rw [hseg0, ht_K i]
        rw [hc0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hne_n : n₁ ≠ n₂ := by
        intro heq
        apply hij
        rw [← hn1_idx, ← hn2_idx, heq]
      rcases lt_or_gt_of_ne hne_n with h12 | h21
      · exact hsep_ordered h12 φ (fun u => ‖c u‖) hφ_cont hc_cont.norm hno
          (fun u => by rw [hφ_eq u]; exact hγ_range ▸ ⟨seg u, rfl⟩)
          hφ0_ext hnc0 hφ1_ext hnc1
      · let rev (u : I) : I := ⟨1 - u.1, sub_nonneg.mpr u.2.2, by linarith [u.2.1]⟩
        have hrev_cont : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
        exact hsep_ordered h21 (φ ∘ rev) (fun u => ‖c (rev u)‖)
          (hφ_cont.comp hrev_cont) (hc_cont.norm.comp hrev_cont)
          (fun u => hno (rev u))
          (fun u => by simp [hφ_eq]; exact hγ_range ▸ ⟨seg (rev u), rfl⟩)
          (by simpa [rev] using hφ1_ext) (by simpa [rev] using hnc1)
          (by simpa [rev] using hφ0_ext) (by simpa [rev] using hnc0)
    obtain ⟨u, hu⟩ := hex_exit
    have hnorm_diff : (r₂ - r₁) / 2 ≤ ‖γ (seg u) - γ (t_K i)‖ := by
      have hnorm_i : ‖γ (t_K i)‖ = ρ := by
        rw [ht_K i, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have htri1 : ‖γ (t_K i)‖ - ‖γ (seg u)‖ ≤ ‖γ (seg u) - γ (t_K i)‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have htri2 : ‖γ (seg u)‖ - ‖γ (t_K i)‖ ≤ ‖γ (seg u) - γ (t_K i)‖ := norm_sub_norm_le _ _
      rcases hu with hlo | hhi
      · dsimp [c, ρ] at hlo hnorm_i ⊢; linarith
      · dsimp [c, ρ] at hhi hnorm_i ⊢; linarith
    have hdist_ge : δ ≤ dist (seg u) (t_K i) := by
      by_contra hlt
      push Not at hlt
      have := hdist hlt
      rw [dist_eq_norm] at this
      linarith
    have hseg_le : dist (seg u) (t_K i) ≤ |(t_K i).1 - (t_K j).1| := by
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [seg]
      have heq : (t_K i).1 + u.1 * ((t_K j).1 - (t_K i).1) - (t_K i).1 =
          u.1 * ((t_K j).1 - (t_K i).1) := by ring
      rw [heq, abs_mul, abs_of_nonneg u.2.1, abs_sub_comm]
      exact mul_le_of_le_one_left (abs_nonneg _) u.2.2
    exact hdist_ge.trans hseg_le
  -- Step 6: Pigeonhole i ↦ ⌊t_K i / δ⌋₊ ∈ Fin (⌊1/δ⌋₊ + 1) is injective!
  let bucket : Fin M' → Fin (Nat.floor (1 / δ) + 1) := fun i =>
    ⟨Nat.floor ((t_K i).1 / δ), Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (t_K i).2.2 hδ.le))⟩
  have hbucket_inj : Function.Injective bucket := by
    intro i j hij
    by_contra hne
    have hfloor_eq : Nat.floor ((t_K i).1 / δ) = Nat.floor ((t_K j).1 / δ) := congrArg Fin.val hij
    have hi_lo : (Nat.floor ((t_K i).1 / δ) : ℝ) ≤ (t_K i).1 / δ :=
      Nat.floor_le (div_nonneg (t_K i).2.1 hδ.le)
    have hi_hi : (t_K i).1 / δ < (Nat.floor ((t_K i).1 / δ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hj_lo : (Nat.floor ((t_K j).1 / δ) : ℝ) ≤ (t_K j).1 / δ :=
      Nat.floor_le (div_nonneg (t_K j).2.1 hδ.le)
    have hj_hi : (t_K j).1 / δ < (Nat.floor ((t_K j).1 / δ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfloor_eq] at hi_lo hi_hi
    have hdiv_lt : |((t_K i).1 - (t_K j).1) / δ| < 1 := by
      rw [sub_div, abs_lt]
      constructor <;> linarith
    rw [abs_div, abs_of_pos hδ, div_lt_one hδ] at hdiv_lt
    linarith [hsep_times hne]
  simpa using Fintype.card_le_of_injective bucket hbucket_inj

/-! ### Section 4: König's Lemma for Finite Nonempty Levels -/

private lemma konig_branch {α : Type*} (C : ℕ → Set α) (parent : ∀ n, α → α)
    (hfin : ∀ n, (C n).Finite) (hne : ∀ n, (C n).Nonempty)
    (hmap : ∀ n, ∀ v ∈ C (n + 1), parent n v ∈ C n) :
    ∃ v : ℕ → α, (∀ n, v n ∈ C n) ∧ ∀ n, parent n (v (n + 1)) = v n := by
  classical
  -- Iterated parent map from level m down to level n (for n ≤ m).
  let anc : ∀ (n m : ℕ), α → α := fun n m =>
    Nat.rec (motive := fun k => α → α) id (fun k f x => f (parent (n + k) x)) (m - n)
  have hanc_self : ∀ n x, anc n n x = x := fun n x => by simp [anc]
  have hanc_succ : ∀ n k x, anc n (n + (k + 1)) x = anc n (n + k) (parent (n + k) x) := by
    intro n k x
    have h1 : n + (k + 1) - n = k + 1 := by omega
    have h2 : n + k - n = k := by omega
    dsimp only [anc]
    rw [h1, h2]
  have hanc_parent : ∀ n m x, n ≤ m → parent n (anc (n + 1) (m + 1) x) = anc n (m + 1) x := by
    intro n m x hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    induction k generalizing x with
    | zero =>
      simp only [add_zero]
      rw [hanc_self]
      have : n + 1 = n + (0 + 1) := by omega
      rw [this, hanc_succ]
      simp [hanc_self]
    | succ k ih =>
      have h1 : n + (k + 1) + 1 = (n + 1) + (k + 1) := by omega
      rw [h1, hanc_succ (n + 1) k x]
      have heq1 : n + 1 + k = n + k + 1 := by omega
      rw [heq1, ih (parent (n + k + 1) x)]
      have heq2 : n + k + 1 = n + (k + 1) := by omega
      rw [heq2, ← hanc_succ n (k + 1) x]
      rw [show n + (k + 1 + 1) = n + 1 + (k + 1) by omega]
  have hanc_mem : ∀ n m, n ≤ m → ∀ x ∈ C m, anc n m x ∈ C n := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    induction k with
    | zero => intro x hx; simpa [hanc_self] using hx
    | succ k ih =>
      intro x hx
      rw [hanc_succ]
      exact ih (parent (n + k) x) (hmap (n + k) x (by simpa [add_assoc] using hx))
  let Good (n : ℕ) (x : α) : Prop :=
    x ∈ C n ∧ ∀ m ≥ n, ∃ y ∈ C m, anc n m y = x
  have hdown_gen : ∀ n m₁ m₂ x, n ≤ m₁ → m₁ ≤ m₂ →
      (∃ y ∈ C m₂, anc n m₂ y = x) → (∃ z ∈ C m₁, anc n m₁ z = x) := by
    intro n m₁ m₂ x h1 h2 ⟨y, hy, hxy⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    clear h2
    induction k generalizing y with
    | zero => exact ⟨y, hy, hxy⟩
    | succ k ih =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
      have hstep : anc n (m₁ + (k + 1)) y = anc n (m₁ + k) (parent (m₁ + k) y) := by
        have he1 : m₁ + (k + 1) = n + ((d + k) + 1) := by omega
        have he2 : m₁ + k = n + (d + k) := by omega
        rw [he1, hanc_succ n (d + k) y, ← he2]
      rw [hstep] at hxy
      exact ih (parent (m₁ + k) y) (hmap (m₁ + k) y (by simpa [add_assoc] using hy)) hxy
  have hgood0 : ∃ x, Good 0 x := by
    by_contra hno
    push Not at hno
    have hbdd : ∀ x ∈ C 0, ∃ M : ℕ, ∀ y ∈ C M, anc 0 M y ≠ x := by
      intro x hx
      have hng := hno x
      dsimp only [Good] at hng
      push Not at hng
      obtain ⟨M, _, hM⟩ := hng hx
      exact ⟨M, hM⟩
    choose M hM using hbdd
    let S : Finset α := (hfin 0).toFinset
    let Mmax : ℕ := S.sup (fun x => if hx : x ∈ C 0 then M x hx else 0)
    obtain ⟨y, hy⟩ := hne Mmax
    have hy0 : anc 0 Mmax y ∈ C 0 := hanc_mem 0 Mmax (Nat.zero_le _) y hy
    have hle : M (anc 0 Mmax y) hy0 ≤ Mmax := by
      have hmem : anc 0 Mmax y ∈ S := (hfin 0).mem_toFinset.mpr hy0
      have := Finset.le_sup (f := fun x => if hx : x ∈ C 0 then M x hx else 0) hmem
      simpa [hy0] using this
    obtain ⟨z, hz, hzx⟩ := hdown_gen 0 (M (anc 0 Mmax y) hy0) Mmax (anc 0 Mmax y) (Nat.zero_le _) hle ⟨y, hy, rfl⟩
    exact hM (anc 0 Mmax y) hy0 z hz hzx
  have hstep_good : ∀ n x, Good n x → ∃ x', Good (n + 1) x' ∧ parent n x' = x := by
    intro n x ⟨hxC, hxGood⟩
    by_contra hno
    push Not at hno
    let Kids : Set α := {w ∈ C (n + 1) | parent n w = x}
    have hKids_fin : Kids.Finite := (hfin (n + 1)).subset (fun _ hw => hw.1)
    have hbad : ∀ w ∈ Kids, ∃ M ≥ n + 1, ∀ y ∈ C M, anc (n + 1) M y ≠ w := by
      intro w ⟨hwC, hwp⟩
      have hng : ¬ Good (n + 1) w := fun hg => hno w hg hwp
      dsimp only [Good] at hng
      push Not at hng
      exact hng hwC
    choose M hM_ge hM_ne using hbad
    let S : Finset α := hKids_fin.toFinset
    let Mmax : ℕ := max (n + 1) (S.sup (fun w => if hw : w ∈ Kids then M w hw else n + 1))
    have hMmax_ge : n + 1 ≤ Mmax := le_max_left _ _
    obtain ⟨y, hyC, hyx⟩ := hxGood Mmax (by omega)
    let w : α := anc (n + 1) Mmax y
    have hwC : w ∈ C (n + 1) := hanc_mem (n + 1) Mmax hMmax_ge y hyC
    have hwp : parent n w = x := by
      have hm1 : ∃ m', Mmax = m' + 1 ∧ n ≤ m' := ⟨Mmax - 1, by omega, by omega⟩
      obtain ⟨m', hm'eq, hnm'⟩ := hm1
      dsimp only [w]
      rw [hm'eq] at hyx ⊢
      exact (hanc_parent n m' y hnm').trans hyx
    have hwK : w ∈ Kids := ⟨hwC, hwp⟩
    have hMw_le : M w hwK ≤ Mmax := by
      have hmem : w ∈ S := hKids_fin.mem_toFinset.mpr hwK
      have := Finset.le_sup (f := fun u => if hu : u ∈ Kids then M u hu else n + 1) hmem
      have h2 : M w hwK ≤ S.sup (fun u => if hu : u ∈ Kids then M u hu else n + 1) := by
        simpa [hwK] using this
      exact h2.trans (le_max_right _ _)
    obtain ⟨z, hzC, hzw⟩ := hdown_gen (n + 1) (M w hwK) Mmax w (hM_ge w hwK) hMw_le ⟨y, hyC, rfl⟩
    exact hM_ne w hwK z hzC hzw
  let build : (n : ℕ) → {x : α // Good n x} :=
    Nat.rec ⟨Classical.choose hgood0, Classical.choose_spec hgood0⟩
      (fun n prev =>
        ⟨Classical.choose (hstep_good n prev.1 prev.2),
         (Classical.choose_spec (hstep_good n prev.1 prev.2)).1⟩)
  refine ⟨fun n => (build n).1, fun n => (build n).2.1, fun n => ?_⟩
  exact (Classical.choose_spec (hstep_good n (build n).1 (build n).2)).2

/-! ### Section 5: Infinite Path Stitching -/

private lemma stitch_paths {z : ℂ} (x : ℕ → ℂ) (p : ∀ n, Path (x n) (x (n + 1)))
    (R : ℕ → ℝ) (hR_tend : Tendsto R atTop (𝓝 0))
    (hp_ball : ∀ n, ∀ t : I, ‖p (n + 1) t - z‖ < R n) :
    ∃ q : Path (x 0) z,
      ∀ t : I, t ≠ 1 → ∃ n : ℕ, ∃ s : I, q t = p n s := by
  -- Map t ∈ [1 - 2^{-n}, 1 - 2^{-(n+1)}) to p n at s = 2^{n+1} * (t - (1 - 2^{-n})).
  let a (n : ℕ) : ℝ := 1 - (2 : ℝ)⁻¹ ^ n
  have ha0 : a 0 = 0 := by simp [a]
  have ha_lt1 : ∀ n, a n < 1 := fun n => by
    dsimp [a]; linarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) n]
  have ha_diff : ∀ n, a (n + 1) - a n = (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro n; dsimp [a]; rw [pow_succ]; ring
  have ha_mono : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have := ha_diff n
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    linarith
  have ha_tend : Tendsto a atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [a] using tendsto_const_nhds.sub h0
  -- For t ∈ [0, 1), find the unique n with a n ≤ t < a (n + 1).
  have hslot : ∀ t : I, t ≠ 1 → ∃ n : ℕ, a n ≤ t.1 ∧ t.1 < a (n + 1) := by
    intro t ht1
    have ht_lt1 : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
    have hex : ∃ n : ℕ, t.1 < a n := by
      have hmem : Set.Ioi t.1 ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds ht_lt1
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ha_tend.eventually hmem)
      exact ⟨N, hN N le_rfl⟩
    let k := Nat.find hex
    have hk_gt : t.1 < a k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, ha0] at hk_gt
      linarith [t.2.1]
    refine ⟨k - 1, ?_, by rwa [Nat.sub_add_cancel hk_pos]⟩
    by_contra hlt
    exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos) (not_le.mp hlt)
  let evalPiece (n : ℕ) (t : ℝ) : ℂ :=
    let s : ℝ := (2 : ℝ) ^ (n + 1) * (t - a n)
    p n ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have heval_cont : ∀ n, Continuous (evalPiece n) := by
    intro n
    dsimp only [evalPiece]
    exact (p n).continuous.comp
      ((continuous_const.max (continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const)))).subtype_mk _)
  have heval_left : ∀ n, evalPiece n (a n) = x n := by
    intro n; dsimp [evalPiece]; simp
  have heval_right : ∀ n, evalPiece n (a (n + 1)) = x (n + 1) := by
    intro n
    dsimp only [evalPiece]
    have hprod : (2 : ℝ) ^ (n + 1) * (a (n + 1) - a n) = 1 := by
      rw [ha_diff, ← mul_pow]
      norm_num
    simp [hprod]
  let qFun : I → ℂ := fun t =>
    if h : t = 1 then z
    else
      let n := Classical.choose (hslot t h)
      evalPiece n t.1
  have hqFun_eq : ∀ n (t : I), a n ≤ t.1 → t.1 ≤ a (n + 1) → qFun t = evalPiece n t.1 := by
    intro n t hlo hhi
    have ht1 : t ≠ 1 := fun h => by
      rw [h, Set.Icc.coe_one] at hhi
      linarith [ha_lt1 (n + 1)]
    dsimp only [qFun]
    rw [dif_neg ht1]
    let m := Classical.choose (hslot t ht1)
    have hm := Classical.choose_spec (hslot t ht1)
    by_cases hteq : t.1 = a (n + 1)
    · have hm_eq : m = n + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : a (m + 1) ≤ a (n + 1) := ha_mono.monotone (by omega)
          linarith [hm.2, hteq]
        · have : a (n + 1) < a m := ha_mono hgt
          linarith [hm.1, hteq]
      change evalPiece m t.1 = evalPiece n t.1
      rw [hm_eq, hteq, heval_left, heval_right]
    · have hlt_hi : t.1 < a (n + 1) := lt_of_le_of_ne hhi hteq
      have hm_eq : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : a (m + 1) ≤ a n := ha_mono.monotone (by omega)
          linarith [hm.2]
        · have : a (n + 1) ≤ a m := ha_mono.monotone (by omega)
          linarith [hm.1]
      change evalPiece m t.1 = evalPiece n t.1
      rw [hm_eq]
  -- Prove ContinuousOn qFun on [0, a N] for every N by induction on N.
  have hcont_prefix : ∀ N : ℕ, ContinuousOn qFun {t : I | t.1 ≤ a N} := by
    intro N
    induction N with
    | zero =>
      have hsub : {t : I | t.1 ≤ a 0} = ({(0 : I)} : Set I) := by
        ext t
        simp only [mem_ofPred_eq, mem_singleton_iff, ha0, Subtype.ext_iff, Set.Icc.coe_zero]
        exact ⟨fun h => le_antisymm h t.2.1, fun h => h.le⟩
      rw [hsub]
      exact continuousOn_singleton _ _
    | succ N ih =>
      have hS1 : IsClosed {t : I | t.1 ≤ a N} := isClosed_le continuous_subtype_val continuous_const
      have hS2 : IsClosed {t : I | a N ≤ t.1 ∧ t.1 ≤ a (N + 1)} :=
        (isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)
      have hpiece : ContinuousOn qFun {t : I | a N ≤ t.1 ∧ t.1 ≤ a (N + 1)} :=
        ((heval_cont N).comp continuous_subtype_val).continuousOn.congr fun t ht =>
          hqFun_eq N t ht.1 ht.2
      have hunion : {t : I | t.1 ≤ a (N + 1)} ⊆
          {t : I | t.1 ≤ a N} ∪ {t : I | a N ≤ t.1 ∧ t.1 ≤ a (N + 1)} := by
        intro t ht
        rcases le_total t.1 (a N) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, ht⟩
      exact (ih.union_of_isClosed hpiece hS1 hS2).mono hunion
  have hqFun_cont : Continuous qFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht1 : t = 1
    · subst ht1
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hR_tend) ε hε
      let δ : ℝ := 1 - a (N + 1)
      have hδ : 0 < δ := sub_pos.mpr (ha_lt1 (N + 1))
      refine ⟨δ, hδ, fun u hu => ?_⟩
      have hq1 : qFun 1 = z := by simp [qFun]
      rw [hq1]
      by_cases hu1 : u = 1
      · simp [qFun, hu1, hε]
      · dsimp only [qFun]
        rw [dif_neg hu1]
        let m := Classical.choose (hslot u hu1)
        have hm := Classical.choose_spec (hslot u hu1)
        have hu_gt : a (N + 1) < u.1 := by
          rw [Subtype.dist_eq, Set.Icc.coe_one, Real.dist_eq] at hu
          have h1 : 1 - u.1 = |u.1 - 1| := by
            rw [abs_of_nonpos (sub_nonpos.mpr u.2.2)]; ring
          dsimp only [δ] at hu
          linarith
        have hm_ge : N + 1 ≤ m := by
          by_contra hlt
          push Not at hlt
          have : a (m + 1) ≤ a (N + 1) := ha_mono.monotone (by omega)
          linarith [hm.2]
        have hm_pos : ∃ k, m = k + 1 ∧ N ≤ k := ⟨m - 1, by omega, by omega⟩
        obtain ⟨k, hkeq, hkN⟩ := hm_pos
        rw [dist_eq_norm]
        have hlt_Rk : ‖evalPiece m u.1 - z‖ < R k := by
          dsimp only [evalPiece]
          rw [hkeq]
          exact hp_ball k _
        have hRk_lt : R k < ε := by
          have := hN k hkN
          rw [Real.dist_eq, sub_zero] at this
          exact (abs_lt.mp this).2
        exact hlt_Rk.trans hRk_lt
    · obtain ⟨n, _, hn_hi⟩ := hslot t ht1
      have hnbhd : {u : I | u.1 ≤ a (n + 1)} ∈ 𝓝 t :=
        Filter.mem_of_superset ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds hn_hi)
          (fun u (hu : u.1 < a (n + 1)) => hu.le)
      exact (hcont_prefix (n + 1)).continuousAt hnbhd
  let q : Path (x 0) z :=
    { toFun := qFun
      continuous_toFun := hqFun_cont
      source' := by
        have h0 : (0 : I).1 ≤ a 1 := by
          have := ha_mono (Nat.zero_lt_one)
          rw [ha0] at this; exact this.le
        rw [hqFun_eq 0 0 (by simp [ha0]) h0, show (0 : I).1 = a 0 from ha0.symm, heval_left]
      target' := by simp [qFun] }
  refine ⟨q, fun t ht1 => ?_⟩
  change ∃ n s, qFun t = p n s
  dsimp only [qFun]
  rw [dif_neg ht1]
  exact ⟨Classical.choose (hslot t ht1), _, rfl⟩

/-! ### Section 6: Main Theorem Assembly -/

private theorem main_proof : OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1.H1 := by
  classical
  intro K ⟨γ_p, hγ_p_cont, hγ_p_range⟩ x hxK z hz_clos
  let K_c : Set ℂ := homeoC '' K
  let γ_c : I → ℂ := fun t => homeoC (γ_p t)
  have hγ_c_cont : Continuous γ_c := homeoC.continuous.comp hγ_p_cont
  have hγ_c_range : range γ_c = K_c := by
    change range (homeoC ∘ γ_p) = K_c
    rw [range_comp, hγ_p_range]
  let x_c : ℂ := homeoC x
  let z_c : ℂ := homeoC z
  have hx_cK : x_c ∉ K_c := by
    rintro ⟨y, hyK, hyx⟩
    exact hxK (homeoC.injective hyx ▸ hyK)
  have hU_img : pathComponentIn K_cᶜ x_c = homeoC '' pathComponentIn Kᶜ x := by
    have hcompl : K_cᶜ = homeoC '' Kᶜ := by
      ext w
      constructor
      · intro hw
        refine ⟨homeoC.symm w, fun hk => hw ⟨homeoC.symm w, hk, homeoC.apply_symm_apply w⟩,
          homeoC.apply_symm_apply w⟩
      · rintro ⟨y, hy, rfl⟩ ⟨y', hy', heq⟩
        exact hy (homeoC.injective heq ▸ hy')
    rw [hcompl]
    ext w
    constructor
    · intro hw
      refine ⟨homeoC.symm w, ?_, homeoC.apply_symm_apply w⟩
      obtain ⟨p, hp⟩ := hw
      refine ⟨(p.map homeoC.symm.continuous).cast (homeoC.symm_apply_apply x).symm rfl, fun t => ?_⟩
      obtain ⟨y, hy, hy_eq⟩ := hp t
      have : homeoC.symm (p t) = y := by rw [← hy_eq, homeoC.symm_apply_apply]
      simpa only [Path.cast_coe, Path.map_coe, Function.comp_apply, this] using hy
    · rintro ⟨y, ⟨p, hp⟩, rfl⟩
      refine ⟨p.map homeoC.continuous, fun t => ⟨p t, hp t, rfl⟩⟩
  have hz_c_clos : z_c ∈ closure (pathComponentIn K_cᶜ x_c) := by
    rw [hU_img, ← homeoC.image_closure]
    exact ⟨z, hz_clos, rfl⟩
  -- Suffices to construct path in ℂ from x_c to z_c avoiding K_c on [0, 1).
  suffices hC : ∃ p : Path x_c z_c, ∀ t : I, t ≠ 1 → p t ∉ K_c by
    obtain ⟨p, hp⟩ := hC
    refine ⟨(p.map homeoC.symm.continuous).cast (homeoC.symm_apply_apply x).symm (homeoC.symm_apply_apply z).symm,
      fun t ht hK => hp t ht ⟨homeoC.symm (p t), hK, homeoC.apply_symm_apply (p t)⟩⟩
  -- Case 1: z_c ∉ K_c (then z_c ∈ U_c directly).
  have hKc_closed : IsClosed K_c := hγ_c_range ▸ (isCompact_range hγ_c_cont).isClosed
  by_cases hzK : z_c ∉ K_c
  · have hzU : z_c ∈ pathComponentIn K_cᶜ x_c := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hKc_closed.isOpen_compl z_c hzK
      obtain ⟨y, hyU, hyb⟩ := Metric.mem_closure_iff.mp hz_c_clos ε hε
      rw [← pathComponentIn_congr hyU]
      exact (convex_ball z_c ε).isPathConnected ⟨z_c, Metric.mem_ball_self hε⟩
        |>.subset_pathComponentIn (by simpa [Metric.mem_ball, dist_comm] using hyb) hball
          (Metric.mem_ball_self hε)
    obtain ⟨p, hp⟩ := hzU
    exact ⟨p, fun t _ => hp t⟩
  push Not at hzK
  -- Case 2: z_c ∈ K_c, so z_c ≠ x_c. Translate by -z_c so z = 0!
  let K0 : Set ℂ := (fun w => w - z_c) '' K_c
  let γ0 : I → ℂ := fun t => γ_c t - z_c
  have hγ0_cont : Continuous γ0 := hγ_c_cont.sub continuous_const
  have hγ0_range : range γ0 = K0 := by
    change range ((fun w => w - z_c) ∘ γ_c) = K0
    rw [range_comp, hγ_c_range]
  let x0 : ℂ := x_c - z_c
  have hx0_ne : x0 ≠ 0 := fun h => hx_cK ((sub_eq_zero.mp h).symm ▸ hzK)
  have hx0K : x0 ∉ K0 := by
    rintro ⟨y, hyK, hyx⟩
    have hy_eq : y = x_c := by dsimp [x0] at hyx; linear_combination hyx
    exact hx_cK (hy_eq ▸ hyK)
  let transHomeo : ℂ ≃ₜ ℂ := Homeomorph.subRight z_c
  have hU0_img : pathComponentIn K0ᶜ x0 = transHomeo '' pathComponentIn K_cᶜ x_c := by
    have hcompl : K0ᶜ = transHomeo '' K_cᶜ := by
      ext w
      constructor
      · intro hw
        refine ⟨w + z_c, fun hk => hw ⟨w + z_c, hk, by ring⟩, ?_⟩
        change (w + z_c) - z_c = w
        ring
      · rintro ⟨y, hy, rfl⟩ ⟨y', hy', heq⟩
        have hyeq : y' = y := by
          change y' - z_c = y - z_c at heq
          linear_combination heq
        exact hy (hyeq ▸ hy')
    rw [hcompl]
    ext w
    constructor
    · intro hw
      refine ⟨transHomeo.symm w, ?_, transHomeo.apply_symm_apply w⟩
      obtain ⟨p, hp⟩ := hw
      refine ⟨(p.map transHomeo.symm.continuous).cast (transHomeo.symm_apply_apply x_c).symm rfl, fun t => ?_⟩
      obtain ⟨y, hy, hy_eq⟩ := hp t
      have : transHomeo.symm (p t) = y := by rw [← hy_eq, transHomeo.symm_apply_apply]
      change transHomeo.symm (p t) ∈ K_cᶜ
      rw [this]
      exact hy
    · rintro ⟨y, ⟨p, hp⟩, rfl⟩
      refine ⟨p.map transHomeo.continuous, fun t => ⟨p t, hp t, rfl⟩⟩
  let U0 : Set ℂ := pathComponentIn K0ᶜ x0
  have h0_clos : (0 : ℂ) ∈ closure U0 := by
    have : (0 : ℂ) = transHomeo z_c := by simp [transHomeo]
    dsimp only [U0]
    rw [this, hU0_img, ← transHomeo.image_closure]
    exact ⟨z_c, hz_c_clos, rfl⟩
  -- Define radii R n = ‖x0‖ / 2^(n+1).
  let R (n : ℕ) : ℝ := ‖x0‖ / (2 : ℝ) ^ (n + 1)
  have hR_pos : ∀ n, 0 < R n := fun n => div_pos (norm_pos_iff.mpr hx0_ne) (by positivity)
  have hR_lt : ∀ n, R (n + 1) < R n := fun n => by
    dsimp only [R]
    rw [pow_succ]
    have hpos : 0 < ‖x0‖ / (2 : ℝ) ^ (n + 1) := hR_pos n
    have : ‖x0‖ / ((2 : ℝ) ^ (n + 1) * 2) = (‖x0‖ / (2 : ℝ) ^ (n + 1)) / 2 := by ring
    rw [this]
    linarith
  have hR0_le : R 0 ≤ ‖x0‖ := by
    dsimp [R]; linarith [norm_pos_iff.mpr hx0_ne]
  have hR_le_x0 : ∀ n, R n ≤ ‖x0‖ := by
    intro n
    induction n with
    | zero => exact hR0_le
    | succ n ih => exact (hR_lt n).le.trans ih
  have hR_tend : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : R = fun n => (‖x0‖ / 2) * (2 : ℝ)⁻¹ ^ n := by
      funext n; dsimp only [R]; rw [pow_succ, inv_pow]; ring
    rw [h2]
    simpa using h1.const_mul (‖x0‖ / 2)
  -- Levels C n = components of U0 ∩ B(0, R n) meeting B(0, R (n+1)).
  let C (n : ℕ) : Set (Set ℂ) :=
    {V : Set ℂ | ∃ a ∈ U0 ∩ Metric.ball (0 : ℂ) (R (n + 1)),
      V = pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R n)) a}
  have hC_ne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨a, haU, hab⟩ := Metric.mem_closure_iff.mp h0_clos (R (n + 1)) (hR_pos (n + 1))
    have haB : a ∈ Metric.ball (0 : ℂ) (R (n + 1)) := by simpa [Metric.mem_ball, dist_comm] using hab
    exact ⟨pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R n)) a, a, ⟨haU, haB⟩, rfl⟩
  have hC_fin : ∀ n, (C n).Finite := by
    intro n
    let r₁ := R (n + 1)
    let r₂ := (R (n + 1) + R n) / 2
    let r₃ := R n
    have hr1 : 0 < r₁ := hR_pos (n + 1)
    have hr12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith [hR_lt n]
    have hr23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith [hR_lt n]
    obtain ⟨N_bound, hbound⟩ :=
      crossing_components_card_le hγ0_cont hγ0_range hx0K hr1 hr12 hr23 (hR_le_x0 n)
    by_contra hinf
    have hInf : (C n).Infinite := hinf
    obtain ⟨S, hSC, hScard⟩ := hInf.exists_subset_card_eq (N_bound + 1)
    let e : Fin (N_bound + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let W : Fin (N_bound + 1) → Set ℂ := fun i => (e i).1
    have hW_mem : ∀ i, ∃ a ∈ U0 ∩ Metric.ball (0 : ℂ) r₁,
        W i = pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) r₃) a :=
      fun i => hSC (e i).2
    have hW_disj : Pairwise fun i j => Disjoint (W i) (W j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro y hyi hyj
      obtain ⟨a, _, ha⟩ := hW_mem i
      obtain ⟨b, _, hb⟩ := hW_mem j
      rw [ha] at hyi
      rw [hb] at hyj
      have heq : W i = W j := by
        rw [ha, hb, ← pathComponentIn_congr hyi, ← pathComponentIn_congr hyj]
      exact hij (e.injective (Subtype.ext heq))
    have hle := hbound (N_bound + 1) W hW_mem hW_disj
    omega
  -- Parent map: for V ∈ C (n+1), V ⊆ U0 ∩ B(0, R (n+1)) ⊆ U0 ∩ B(0, R n), so pick a ∈ V and take its component in level n.
  let parent (n : ℕ) (V : Set ℂ) : Set ℂ :=
    if h : V.Nonempty then pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R n)) h.some else ∅
  have hparent_map : ∀ n, ∀ V ∈ C (n + 1), parent n V ∈ C n := by
    intro n V ⟨a, ha, hV⟩
    have haUB : a ∈ U0 ∩ Metric.ball (0 : ℂ) (R (n + 1)) :=
      ⟨ha.1, Metric.ball_subset_ball (hR_lt (n + 1)).le ha.2⟩
    have hVne : V.Nonempty := ⟨a, hV ▸ mem_pathComponentIn_self haUB⟩
    dsimp only [parent]
    rw [dif_pos hVne]
    have hs_mem : hVne.some ∈ U0 ∩ Metric.ball (0 : ℂ) (R (n + 1)) := by
      have h1 : hVne.some ∈ pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R (n + 1))) a :=
        hV ▸ hVne.some_mem
      exact pathComponentIn_subset h1
    exact ⟨hVne.some, hs_mem, rfl⟩
  have hparent_sup : ∀ n, ∀ V ∈ C (n + 1), V ⊆ parent n V := by
    intro n V ⟨a, ha, hV⟩
    have haUB : a ∈ U0 ∩ Metric.ball (0 : ℂ) (R (n + 1)) :=
      ⟨ha.1, Metric.ball_subset_ball (hR_lt (n + 1)).le ha.2⟩
    have hVne : V.Nonempty := ⟨a, hV ▸ mem_pathComponentIn_self haUB⟩
    dsimp only [parent]
    rw [dif_pos hVne]
    intro y hy
    have hs_mem : hVne.some ∈ pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R (n + 1))) a :=
      hV ▸ hVne.some_mem
    have hy' : y ∈ pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R (n + 1))) a := hV ▸ hy
    have hmono : pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R (n + 1))) a ⊆
        pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R n)) a :=
      pathComponentIn_mono (inter_subset_inter_right U0 (Metric.ball_subset_ball (hR_lt n).le))
    rw [pathComponentIn_congr (hmono hs_mem)]
    exact hmono hy'
  obtain ⟨V, hVC, hVpar⟩ := konig_branch C parent hC_fin hC_ne hparent_map
  have hV_sub : ∀ n, V (n + 1) ⊆ V n := fun n => (hparent_sup n (V (n + 1)) (hVC (n + 1))).trans (hVpar n).le
  -- Choose points y_n ∈ V n ∩ B(0, R (n+1)), with x_seq 0 = x0 and x_seq (n+1) = y_n.
  have hex_y : ∀ n, ∃ y, y ∈ V n ∧ y ∈ U0 ∧ y ∈ Metric.ball (0 : ℂ) (R (n + 1)) := by
    intro n
    obtain ⟨a, ha, hVa⟩ := hVC n
    have haUB : a ∈ U0 ∩ Metric.ball (0 : ℂ) (R n) :=
      ⟨ha.1, Metric.ball_subset_ball (hR_lt n).le ha.2⟩
    exact ⟨a, hVa ▸ mem_pathComponentIn_self haUB, ha.1, ha.2⟩
  choose y hyV hyU hyB using hex_y
  let x_seq : ℕ → ℂ := fun n => match n with | 0 => x0 | k + 1 => y k
  have hex_path : ∀ n, ∃ p : Path (x_seq n) (x_seq (n + 1)),
      (∀ t, p t ∈ U0) ∧ (∀ k, n = k + 1 → ∀ t, ‖p t‖ < R k) := by
    intro n
    cases n with
    | zero =>
      obtain ⟨p, hp⟩ := hyU 0
      refine ⟨p, fun t => ?_, fun _ h => by omega⟩
      change p t ∈ pathComponentIn K0ᶜ x0
      let p_pref : Path x0 (p t) :=
        { toFun := fun s => p ⟨s.1 * t.1, mul_nonneg s.2.1 t.2.1,
            (mul_le_of_le_one_left t.2.1 s.2.2).trans t.2.2⟩
          continuous_toFun := p.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by simp
          target' := by simp }
      exact ⟨p_pref, fun s => hp _⟩
    | succ k =>
      obtain ⟨a, ha, hVk⟩ := hVC k
      have hyk : y k ∈ pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R k)) a := hVk ▸ hyV k
      have hyk1 : y (k + 1) ∈ pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R k)) a :=
        hVk ▸ hV_sub k (hyV (k + 1))
      have hjoin : JoinedIn (U0 ∩ Metric.ball (0 : ℂ) (R k)) (y k) (y (k + 1)) := by
        change y (k + 1) ∈ pathComponentIn (U0 ∩ Metric.ball (0 : ℂ) (R k)) (y k)
        rwa [pathComponentIn_congr hyk]
      obtain ⟨p, hp⟩ := hjoin
      refine ⟨p, fun t => (hp t).1, fun k' hk' t => ?_⟩
      have heq : k' = k := by omega
      subst heq
      simpa [Metric.mem_ball, dist_zero_right] using (hp t).2
  choose p_seq hp_U hp_ball using hex_path
  obtain ⟨q0, hq0_mem⟩ := stitch_paths (z := (0 : ℂ)) x_seq p_seq R hR_tend (fun k t => by
    simpa [sub_zero] using hp_ball (k + 1) k rfl t)
  -- Translate q0 back by +z_c to get a path from x_c to z_c avoiding K_c on [0, 1).
  let q_c : Path x_c z_c :=
    (q0.map transHomeo.symm.continuous).cast
      (by simp [x_seq, x0, transHomeo])
      (by simp [transHomeo])
  refine ⟨q_c, fun t ht1 hmem => ?_⟩
  obtain ⟨n, s, hqs⟩ := hq0_mem t ht1
  have hpt_U0 : q0 t ∈ U0 := hqs ▸ hp_U n s
  have hpt_notK0 : q0 t ∉ K0 := pathComponentIn_subset hpt_U0
  apply hpt_notK0
  refine ⟨q_c t, hmem, ?_⟩
  change (q0 t + z_c) - z_c = q0 t
  ring

end

end OMA.PeanoAccessibility

theorem OMA.solution : OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1.H1 :=
  OMA.PeanoAccessibility.main_proof

