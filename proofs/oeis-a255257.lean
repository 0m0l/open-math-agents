import OMAStatements.S_oeis_a255257
import Mathlib

-- Credit: @damred

/-!
# A255257: a certified mean-square asymptotic for ψ(q) φ(−q²)²

For q = exp(2πiz), the shifted generating function is
  f(z) = q^(1/8) ψ(q) φ(−q²)² = θ₂(z) θ₄(4z)² / 2.
Instead of changing to an eta product, we work directly with the three
theta functions. The two-variable Jacobi transformation gives a six-term
modular trace for F = y^(3/2) |f|². Its three cusp series involve exactly
  pa(q) pb(q)²,  pb(q) pa(q)²,  pa(q) pa(−q)²,
where pa = ψ and pb(q) = φ(−q²). We group the absolutely convergent
triple sums by degree to recover the statement's signed coefficients.

The trace has a bounded horocycle average tending to six times the
corresponding limit for F. A second, Gaussian unfolding gives its volume.
At weight 3/2 the Bessel integral reduces to a Gaussian by a substitution
and reflection. The Poisson rows are then geometric, with net contribution
  2 / (sqrt(r) (exp(π sqrt(r/2)) + 1)).
Exact coefficient evaluations for r ≤ 64, rational inequalities for exp,
and a relative tail estimate certify 0.295084 ≤ Vol ≤ 0.295107.
Finally Karamata gives c = (32/3) Vol. Both decimal inequalities are
proved here, not inferred from numerical evaluation.

Prior work and code attribution:
* V. Kotesovec's conjecture: https://oeis.org/A255257.
* @yyymess reported the trace/unfolding approach and the normalization
  c = (32/3) Vol in A255257 desk note #703583.
* We reuse and modify substantial parts of @yyymess's merged
  proofs/oeis-a002290.lean (horocycle averages, Gaussian unfolding,
  Parseval and tail estimates) and proofs/oeis-a034950.lean
  (modular action on theta norms and the 3/2 Tauberian theorem).
  Original contributors retain credit for those results; the proof
  below is self-contained. Source: lefttosolve2/open-math-agents,
  revision d2d4e7137600823c2929d0b7039d27424924c419.
* Daniel Veljjanoski gives a Rankin–Selberg argument for the asymptotic
  and a numerical evaluation: https://github.com/veljjanoski/oeis255257.
  No numerical output or external code from that project is used here.

The repository's NOTICE and Apache 2.0 license are reproduced below.
-/

/-! ## Primitive lattice-point sums and horocycle averages -/

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Reuses and modifies the analytic machinery in proofs/oeis-a002290.lean and
proofs/oeis-a034950.lean by @yyymess at lefttosolve2/open-math-agents.
-/

namespace T255
open Finset Filter MeasureTheory Topology

/-- a Riemann sum is the integral of a step function -/
lemma step (φ : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    δ * ∑ k ∈ range K, φ k = ∫ x in (0 : ℝ)..(K * δ), φ ⌊x / δ⌋₊ := by
  have hk : ∀ k : ℕ, (∫ x in ((k : ℕ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), φ ⌊x / δ⌋₊) = δ * φ k ∧
      IntervalIntegrable (fun x => φ ⌊x / δ⌋₊) volume ((k : ℕ) * δ) (((k + 1 : ℕ) : ℝ) * δ) := by
    intro k
    have hle : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by
      push_cast; nlinarith
    have hae : ∀ x ∈ Set.Ioo ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ), φ ⌊x / δ⌋₊ = φ k := by
      intro x hx
      congr 1
      rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) hx.1.le) hδ.le)]
      refine ⟨(le_div_iff₀ hδ).2 hx.1.le, (div_lt_iff₀ hδ).2 ?_⟩
      have := hx.2
      push_cast at this
      exact this
    constructor
    · rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hae, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]
      push_cast; ring
    · have : IntervalIntegrable (fun _ : ℝ => φ k) volume ((k : ℕ) * δ) (((k + 1 : ℕ) : ℝ) * δ) :=
        intervalIntegrable_const
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle] at this ⊢
      exact this.congr_fun (fun x hx => (hae x hx).symm) measurableSet_Ioo
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => (k : ℝ) * δ) (n := K) (f := fun x => φ ⌊x / δ⌋₊) (fun k _ => (hk k).2)
  simp only [Nat.cast_zero, zero_mul] at this
  rw [← this, mul_sum]
  exact sum_congr rfl fun k _ => (hk k).1.symm

/-- rounding -/
lemma floor_near {x δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    x - δ ≤ δ * ⌊x / δ⌋₊ ∧ δ * ⌊x / δ⌋₊ ≤ x := by
  have h1 := Nat.floor_le (div_nonneg hx hδ.le)
  have h2 := Nat.lt_floor_add_one (x / δ)
  rw [div_lt_iff₀ hδ] at h2
  rw [le_div_iff₀ hδ] at h1
  constructor <;> nlinarith

lemma floor_tendsto {ι : Type*} {l : Filter ι} {δ : ι → ℝ} (hδ : ∀ᶠ n in l, 0 < δ n)
    (h0 : Tendsto δ l (𝓝 0)) {x : ℝ} (hx : 0 ≤ x) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun n => δ n * ⌊x / δ n⌋₊ + r n) l (𝓝 x) := by
  have : Tendsto (fun n => δ n * (⌊x / δ n⌋₊ : ℝ)) l (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => x - δ n) (h := fun _ => x)
      (by simpa using tendsto_const_nhds.sub h0) tendsto_const_nhds ?_ ?_
    · filter_upwards [hδ] with n hn using (floor_near hn hx).1
    · filter_upwards [hδ] with n hn using (floor_near hn hx).2
  simpa using this.add hr

/-- The inner sum over a residue class mod 4. -/
lemma inner {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Φ : ℝ → ℝ → ℝ} {B : ℝ}
    (hB : ∀ s q, |Φ s q| ≤ B)
    (hc : ∀ s q, 0 < q → ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) (s, q))
    (v : ℕ) (c : ι → ℕ) (hcl : Tendsto c l atTop) (q : ι → ℝ) {q0 : ℝ} (hq0 : 0 < q0)
    (hq : Tendsto q l (𝓝 q0)) :
    Tendsto (fun n => (1 / (c n : ℝ)) * ∑ j ∈ range (c n), Φ ((4 * j + v : ℕ) / (c n : ℝ)) (q n)) l
      (𝓝 ((1 / 4) * ∫ s in (0 : ℝ)..4, Φ s q0)) := by
  have hpos : ∀ᶠ n in l, 0 < c n := (hcl.eventually_gt_atTop 0)
  have hcr : Tendsto (fun n => (c n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hcl
  have key : ∀ᶠ n in l, (1 / (c n : ℝ)) * ∑ j ∈ range (c n), Φ ((4 * j + v : ℕ) / (c n : ℝ)) (q n)
      = (1 / 4) * ∫ x in (0 : ℝ)..4, Φ ((4 * ⌊x / (4 / (c n : ℝ))⌋₊ + v : ℕ) / (c n : ℝ)) (q n) := by
    filter_upwards [hpos] with n hn
    have hn' : (0 : ℝ) < c n := by exact_mod_cast hn
    have := step (fun j => Φ ((4 * j + v : ℕ) / (c n : ℝ)) (q n)) (δ := 4 / (c n : ℝ))
      (by positivity) (c n)
    rw [mul_div_cancel₀ _ hn'.ne'] at this
    rw [← this]
    ring
  refine Tendsto.congr' (EventuallyEq.symm key) (Tendsto.const_mul _ ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
    exact (measurable_from_nat (f := fun j : ℕ => Φ ((4 * j + v : ℕ) / (c n : ℝ)) (q n))).comp
      (Nat.measurable_floor.comp (measurable_id.div_const _))
  · exact Eventually.of_forall fun n => ae_of_all _ fun x _ => hB _ _
  · refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hcont := hc x q0 hq0
    refine hcont.tendsto.comp (Tendsto.prodMk_nhds ?_ hq)
    have hd : Tendsto (fun n => 4 / (c n : ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop hcr
    have := floor_tendsto (δ := fun n => 4 / (c n : ℝ))
      (hpos.mono fun n hn => div_pos (by norm_num) (by exact_mod_cast hn)) hd hx.1.le
      (fun n => (v : ℝ) / (c n : ℝ)) (tendsto_const_nhds.div_atTop hcr)
    refine this.congr fun n => ?_
    push_cast; ring

/-- The sum over a residue class mod 4 in both variables. -/
lemma outer {Φ : ℝ → ℝ → ℝ} {B : ℝ} (hB : ∀ s q, |Φ s q| ≤ B)
    (hc : ∀ s q, 0 < q → ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) (s, q))
    (h0 : ∀ s q, 2 < q → Φ s q = 0) (v1 v2 : ℕ) (hv2 : 1 ≤ v2)
    (K : ℝ → ℕ) (hK : ∀ ε, 0 < ε → 2 < 4 * ε * K ε) :
    Tendsto (fun ε : ℝ => ε * ∑ k ∈ range (K ε), (1 / ((4 * k + v2 : ℕ) : ℝ)) *
      ∑ j ∈ range (4 * k + v2), Φ ((4 * j + v1 : ℕ) / ((4 * k + v2 : ℕ) : ℝ))
        (((4 * k + v2 : ℕ) : ℝ) * ε)) (𝓝[>] 0)
      (𝓝 ((1 / 16) * ∫ q in (0 : ℝ)..3, ∫ s in (0 : ℝ)..4, Φ s q)) := by
  set g : ℝ → ℕ → ℝ := fun ε c => (1 / (c : ℝ)) *
      ∑ j ∈ range c, Φ ((4 * j + v1 : ℕ) / (c : ℝ)) ((c : ℝ) * ε) with hg
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  have gB : ∀ ε c, |g ε c| ≤ B := by
    intro ε c
    rcases Nat.eq_zero_or_pos c with rfl | hcp
    · simpa [hg] using hB0
    have hc' : (0 : ℝ) < c := by exact_mod_cast hcp
    simp only [hg]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / c), one_div, inv_mul_le_iff₀ hc']
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hB _ _).trans ?_)
    simp
  have g0 : ∀ ε (c : ℕ), 2 < (c : ℝ) * ε → g ε c = 0 := by
    intro ε c h
    simp only [hg]
    rw [sum_eq_zero fun j _ => h0 _ _ h, mul_zero]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / 4 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))
  have hlim0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * ∑ k ∈ range (K ε), (1 / ((4 * k + v2 : ℕ) : ℝ)) *
      ∑ j ∈ range (4 * k + v2), Φ ((4 * j + v1 : ℕ) / ((4 * k + v2 : ℕ) : ℝ))
        (((4 * k + v2 : ℕ) : ℝ) * ε) =
      (1 / 4) * ∫ x in (0 : ℝ)..3, g ε (4 * ⌊x / (4 * ε)⌋₊ + v2) := by
    filter_upwards [hev, hev2] with ε hε hε2
    have h4 : 0 < 4 * ε := by positivity
    -- enlarge K to K' = max
    set K' := max (K ε) ⌈3 / (4 * ε)⌉₊ with hK'
    have hs : ∑ k ∈ range (K ε), g ε (4 * k + v2) = ∑ k ∈ range K', g ε (4 * k + v2) := by
      refine sum_subset (range_mono (le_max_left _ _)) fun k _ hk => ?_
      rw [mem_range, not_lt] at hk
      refine g0 _ _ ?_
      have h1 := hK ε hε
      have h2 : (K ε : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      have h3 : 4 * ε * K ε ≤ 4 * ε * k := by gcongr
      nlinarith [(Nat.cast_nonneg v2 : (0 : ℝ) ≤ v2)]
    have hst := step (fun k => g ε (4 * k + v2)) h4 K'
    have h3 : (3 : ℝ) ≤ K' * (4 * ε) := by
      have : (3 / (4 * ε) : ℝ) ≤ K' := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      rwa [div_le_iff₀ h4] at this
    have hvan : ∀ x : ℝ, 3 < x → g ε (4 * ⌊x / (4 * ε)⌋₊ + v2) = 0 := by
      intro x hx
      refine g0 _ _ ?_
      have := (floor_near h4 (by linarith : 0 ≤ x)).1
      push_cast
      nlinarith [(Nat.cast_nonneg v2 : (0 : ℝ) ≤ v2)]
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => g ε (4 * ⌊x / (4 * ε)⌋₊ + v2)) volume a b := by
      intro a b
      refine (intervalIntegrable_const (c := B)).mono_fun ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        exact (measurable_from_nat (f := fun j : ℕ => g ε (4 * j + v2))).comp
          (Nat.measurable_floor.comp (measurable_id.div_const _))
      · refine ae_of_all _ fun x => ?_
        have := (gB ε (4 * ⌊x / (4 * ε)⌋₊ + v2)).trans (le_abs_self B)
        simpa only [Real.norm_eq_abs] using this
    have hsplit : (∫ x in (0 : ℝ)..(K' * (4 * ε)), g ε (4 * ⌊x / (4 * ε)⌋₊ + v2)) =
        ∫ x in (0 : ℝ)..3, g ε (4 * ⌊x / (4 * ε)⌋₊ + v2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 3) (hint 3 _)]
      have : (∫ x in (3 : ℝ)..(K' * (4 * ε)), g ε (4 * ⌊x / (4 * ε)⌋₊ + v2)) = 0 := by
        rw [intervalIntegral.integral_of_le h3]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hvan x hx.1
      rw [this, add_zero]
    have : ε * ∑ k ∈ range (K ε), g ε (4 * k + v2) =
      (1 / 4) * ∫ x in (0 : ℝ)..3, g ε (4 * ⌊x / (4 * ε)⌋₊ + v2) := by
      rw [← hsplit, ← hst, hs]; ring
    exact this
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have hfin : (1 / 16 : ℝ) * ∫ q in (0 : ℝ)..3, ∫ s in (0 : ℝ)..4, Φ s q =
      (1 / 4) * ∫ q in (0 : ℝ)..3, (1 / 4) * ∫ s in (0 : ℝ)..4, Φ s q := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hfin]
  refine Tendsto.const_mul _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
    exact (measurable_from_nat (f := fun j : ℕ => g ε (4 * j + v2))).comp
      (Nat.measurable_floor.comp (measurable_id.div_const _))
  · exact Eventually.of_forall fun n => ae_of_all _ fun x _ => gB _ _
  · refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hqq : Tendsto (fun ε : ℝ => ((4 * ⌊x / (4 * ε)⌋₊ + v2 : ℕ) : ℝ) * ε) (𝓝[>] 0) (𝓝 x) := by
      have := floor_tendsto (l := 𝓝[>] (0 : ℝ)) (δ := fun ε => 4 * ε)
        (hev.mono fun ε hε => by positivity) (by simpa using hlim0.const_mul 4) hx.1.le
        (fun ε => (v2 : ℝ) * ε) (by simpa using hlim0.const_mul (v2 : ℝ))
      refine this.congr fun ε => ?_
      push_cast; ring
    refine inner hB hc v1 (fun ε => 4 * ⌊x / (4 * ε)⌋₊ + v2) ?_ _ hx.1 hqq
    have hinv : Tendsto (fun ε : ℝ => x / (4 * ε)) (𝓝[>] 0) atTop := by
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show 0 < x / 4 by linarith [hx.1])
      refine this.congr fun ε => ?_
      rw [div_mul_eq_div_div, div_eq_mul_inv (x / 4)]
    have h1 : Tendsto (fun ε : ℝ => ⌊x / (4 * ε)⌋₊) (𝓝[>] 0) atTop :=
      tendsto_nat_floor_atTop.comp hinv
    refine tendsto_atTop_mono (fun ε => ?_) h1
    omega

end T255

namespace T255
open Finset Filter MeasureTheory Topology
open ArithmeticFunction (moebius)

lemma blk (f : ℕ → ℝ) (K : ℕ) : ∑ n ∈ range (4 * K), f n =
    ∑ v ∈ range 4, ∑ k ∈ range K, f (4 * k + v) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add, mul_one, sum_range_add, ih]
    simp only [sum_range_succ (n := K), sum_add_distrib]

lemma zsum (f : ZMod 4 → ℝ) : ∑ v ∈ range 4, f (v : ZMod 4) = ∑ x : ZMod 4, f x := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact ZMod.natCast_zmod_val (n := 4) i

/-- the full sum -/
noncomputable def T (Φ : ZMod 4 → ZMod 4 → ℝ → ℝ → ℝ) (ε : ℝ) (C : ℕ) : ℝ :=
  ∑ c ∈ Icc 1 C, (ε / (c : ℝ)) * ∑ a ∈ range (4 * c), Φ a c ((a : ℝ) / c) (c * ε)

noncomputable def I2 (f : ℝ → ℝ → ℝ) : ℝ := ∫ q in (0 : ℝ)..3, ∫ s in (0 : ℝ)..4, f s q

structure Good (Φ : ZMod 4 → ZMod 4 → ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  bd : ∀ v w s q, |Φ v w s q| ≤ B
  ct : ∀ v w s q, 0 < q → ContinuousAt (fun p : ℝ × ℝ => Φ v w p.1 p.2) (s, q)
  z : ∀ v w s q, 2 < q → Φ v w s q = 0

variable {Φ : ZMod 4 → ZMod 4 → ℝ → ℝ → ℝ} {B : ℝ}

lemma T_cut (h : Good Φ B) {ε : ℝ} (hε : 0 < ε) {C C' : ℕ} (hC : 2 < ((C : ℝ) + 1) * ε)
    (hCC : C ≤ C') : T Φ ε C = T Φ ε C' := by
  unfold T
  refine sum_subset (Icc_subset_Icc_right hCC) fun c hc hc' => ?_
  have hcC : C + 1 ≤ c := by
    simp only [mem_Icc] at hc hc'; omega
  have : (C : ℝ) + 1 ≤ c := by exact_mod_cast hcC
  rw [sum_eq_zero fun a _ => h.z _ _ _ _ (by nlinarith), mul_zero]

lemma T_bd (h : Good Φ B) {ε : ℝ} (hε : 0 < ε) (C : ℕ) : |T Φ ε C| ≤ 8 * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (h.bd 0 0 0 0)
  unfold T
  have h1 : ∀ c ∈ Icc 1 C, |(ε / (c : ℝ)) * ∑ a ∈ range (4 * c), Φ a c ((a : ℝ) / c) (c * ε)| ≤
      if (c : ℝ) * ε ≤ 2 then 4 * B * ε else 0 := by
    intro c hc
    have hc1 : (0 : ℝ) < c := by exact_mod_cast (mem_Icc.1 hc).1
    split_ifs with h2
    · rw [abs_mul, abs_of_pos (by positivity)]
      have : |∑ a ∈ range (4 * c), Φ a c ((a : ℝ) / c) (c * ε)| ≤ 4 * c * B := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h.bd _ _ _ _).trans ?_)
        simp
      calc _ ≤ (ε / c) * (4 * c * B) := by gcongr
        _ = 4 * B * ε := by field_simp
    · rw [sum_eq_zero fun a _ => h.z _ _ _ _ (not_le.1 h2), mul_zero, abs_zero]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((filter (fun c : ℕ => (c : ℝ) * ε ≤ 2) (Icc 1 C)).card : ℝ) ≤ 2 / ε := by
    have : filter (fun c : ℕ => (c : ℝ) * ε ≤ 2) (Icc 1 C) ⊆ Icc 1 ⌊2 / ε⌋₊ := by
      intro c hc
      simp only [mem_filter, mem_Icc] at hc ⊢
      exact ⟨hc.1.1, Nat.le_floor ((le_div_iff₀ hε).2 hc.2)⟩
    have h3 := card_le_card this
    rw [Nat.card_Icc] at h3
    calc _ ≤ ((⌊2 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast h3
      _ ≤ _ := Nat.floor_le (by positivity)
  calc _ ≤ (2 / ε) * (4 * B * ε) := by gcongr
    _ = 8 * B := by field_simp; ring

lemma T_tendsto (h : Good Φ B) (C : ℝ → ℕ) (hC : ∀ ε, 0 < ε → 2 < ((C ε : ℝ) + 1) * ε) :
    Tendsto (fun ε => T Φ ε (C ε)) (𝓝[>] 0)
      (𝓝 ((1 / 16) * ∑ v : ZMod 4, ∑ w : ZMod 4, I2 (Φ v w))) := by
  set K : ℝ → ℕ := fun ε => ⌈1 / ε⌉₊ with hKdef
  have hK : ∀ ε, 0 < ε → 2 < 4 * ε * K ε := by
    intro ε hε
    have : 1 / ε ≤ K ε := Nat.le_ceil _
    rw [div_le_iff₀ hε] at this
    nlinarith
  have key : ∀ᶠ ε : ℝ in 𝓝[>] 0, T Φ ε (C ε) = ∑ w ∈ range 4, ∑ v ∈ range 4,
      ε * ∑ k ∈ range (K ε), (1 / ((4 * k + (w + 1) : ℕ) : ℝ)) *
      ∑ j ∈ range (4 * k + (w + 1)), Φ (v : ZMod 4) ((w : ZMod 4) + 1) ((4 * j + v : ℕ) / ((4 * k + (w + 1) : ℕ) : ℝ))
        (((4 * k + (w + 1) : ℕ) : ℝ) * ε) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
    have e1 : T Φ ε (C ε) = T Φ ε (4 * K ε) := by
      rcases le_total (C ε) (4 * K ε) with hh | hh
      · exact T_cut h hε (hC ε hε) hh
      · refine (T_cut h hε ?_ hh).symm
        have := hK ε hε
        push_cast; nlinarith
    rw [e1]
    unfold T
    have e2 : ∀ f : ℕ → ℝ, ∑ c ∈ Icc 1 (4 * K ε), f c = ∑ n ∈ range (4 * K ε), f (n + 1) := by
      intro f
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 (4 * K ε) 1]
      rfl
    rw [e2, blk]
    refine sum_congr rfl fun w _ => ?_
    simp only [mul_sum (s := range (K ε))]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [blk, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have c4 : (4 : ZMod 4) = 0 := by decide
    have hz : ∀ j v : ℕ, ((4 * j + v : ℕ) : ZMod 4) = v := by
      intro j v; push_cast; rw [c4]; ring
    have hz' : (((4 * k + w + 1 : ℕ)) : ZMod 4) = (w : ZMod 4) + 1 := by
      push_cast; rw [c4]; ring
    simp only [hz, hz', ← add_assoc]
    ring
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have e3 : (1 / 16) * ∑ v : ZMod 4, ∑ w : ZMod 4, I2 (Φ v w) =
      ∑ w ∈ range 4, ∑ v ∈ range 4, (1 / 16) * I2 (Φ (v : ZMod 4) ((w : ZMod 4) + 1)) := by
    rw [zsum (fun w => ∑ v ∈ range 4, (1 / 16) * I2 (Φ (v : ZMod 4) (w + 1)))]
    have e4 := Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) (fun w => ∑ v ∈ range 4, (1 / 16) * I2 (Φ (v : ZMod 4) w))
    simp only [Equiv.coe_addRight] at e4
    rw [e4]
    simp_rw [← mul_sum]
    rw [sum_comm]
    congr 1
  rw [e3]
  refine tendsto_finsetSum _ fun w _ => tendsto_finsetSum _ fun v _ => ?_
  exact outer (h.bd _ _) (h.ct _ _) (h.z _ _) v (w + 1) (by omega) K hK

/-- the sum over coprime pairs -/
noncomputable def M (Φ : ZMod 4 → ZMod 4 → ℝ → ℝ → ℝ) (ε : ℝ) (C : ℕ) : ℝ :=
  ∑ c ∈ Icc 1 C, (ε / (c : ℝ)) * ∑ a ∈ range (4 * c),
    if a.Coprime c then Φ a c ((a : ℝ) / c) (c * ε) else 0

def tw (Φ : ZMod 4 → ZMod 4 → ℝ → ℝ → ℝ) (g : ℕ) : ZMod 4 → ZMod 4 → ℝ → ℝ → ℝ :=
  fun v w => Φ (g * v) (g * w)

lemma tw_good (h : Good Φ B) (g : ℕ) : Good (tw Φ g) B :=
  ⟨fun _ _ => h.bd _ _, fun _ _ => h.ct _ _, fun _ _ => h.z _ _⟩

lemma sum_mult (f : ℕ → ℝ) (g N : ℕ) (hg : 1 ≤ g) :
    ∑ a ∈ range (g * N), (if g ∣ a then f a else 0) = ∑ b ∈ range N, f (g * b) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun b _ => g * b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_range] at hb ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left hb hg, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hg hab
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    obtain ⟨b, rfl⟩ := ha.2
    exact ⟨b, mem_range.2 (Nat.lt_of_mul_lt_mul_left ha.1), rfl⟩
  · intros; rfl

lemma sum_mult' (f : ℕ → ℝ) (g C : ℕ) (hg : 1 ≤ g) :
    ∑ c ∈ Icc 1 C, (if g ∣ c then f c else 0) = ∑ b ∈ Icc 1 (C / g), f (g * b) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun b _ => g * b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_Icc] at hb ⊢
    refine ⟨⟨Nat.mul_pos hg hb.1, ?_⟩, dvd_mul_right _ _⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg).1 hb.2
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hg hab
  · intro a ha
    simp only [mem_filter, mem_Icc] at ha
    obtain ⟨b, rfl⟩ := ha.2
    refine ⟨b, mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1.1, ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le hg, mul_comm]; exact ha.1.2
  · intros; rfl

lemma cop_moebius (a c C : ℕ) (hc : 1 ≤ c) (hcC : c ≤ C) :
    (if a.Coprime c then (1 : ℝ) else 0) =
      ∑ g ∈ Icc 1 C, if g ∣ a ∧ g ∣ c then (moebius g : ℝ) else 0 := by
  have h1 : ∑ g ∈ (a.gcd c).divisors, (moebius g : ℤ) = if a.gcd c = 1 then 1 else 0 :=
    by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
  have hg0 : a.gcd c ≠ 0 := by
    intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
  rw [← sum_filter]
  have : filter (fun g => g ∣ a ∧ g ∣ c) (Icc 1 C) = (a.gcd c).divisors := by
    ext g
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hg0⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.2 hc, (Nat.le_of_dvd hc h.2).trans hcC⟩, h⟩
  rw [this]
  have h2 : ((∑ g ∈ (a.gcd c).divisors, (moebius g : ℤ) : ℤ) : ℝ) = if a.gcd c = 1 then 1 else 0 := by
    rw [h1]; split_ifs <;> simp
  rw [Int.cast_sum] at h2
  rw [h2]

lemma M_eq (ε : ℝ) (C : ℕ) : M Φ ε C =
    ∑ g ∈ Icc 1 C, (moebius g : ℝ) / (g : ℝ) ^ 2 * T (tw Φ g) (g * ε) (C / g) := by
  have e1 : M Φ ε C = ∑ c ∈ Icc 1 C, ∑ g ∈ Icc 1 C, ∑ a ∈ range (4 * c),
      (if g ∣ a ∧ g ∣ c then (moebius g : ℝ) else 0) * ((ε / (c : ℝ)) * Φ a c ((a : ℝ) / c) (c * ε)) := by
    unfold M
    refine sum_congr rfl fun c hc => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul, ← cop_moebius a c C (mem_Icc.1 hc).1 (mem_Icc.1 hc).2]
    split_ifs <;> simp
  rw [e1, sum_comm]
  refine sum_congr rfl fun g hg => ?_
  have hg1 : 1 ≤ g := (mem_Icc.1 hg).1
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg1
  have e2 : ∀ c, ∑ a ∈ range (4 * c), (if g ∣ a ∧ g ∣ c then (moebius g : ℝ) else 0) *
      ((ε / (c : ℝ)) * Φ a c ((a : ℝ) / c) (c * ε)) = if g ∣ c then
      ∑ a ∈ range (4 * c), (if g ∣ a then (moebius g : ℝ) * ((ε / (c : ℝ)) * Φ a c ((a : ℝ) / c) (c * ε)) else 0)
      else 0 := by
    intro c
    by_cases h : g ∣ c
    · simp only [h, and_true, if_true]
      refine sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    · simp [h]
  simp_rw [e2]
  rw [sum_mult' _ g C hg1]
  unfold T
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' : (0 : ℝ) < b := by exact_mod_cast (mem_Icc.1 hb).1
  rw [show 4 * (g * b) = g * (4 * b) by ring, sum_mult _ g _ hg1, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold tw
  push_cast
  rw [mul_div_mul_left _ _ hg'.ne', show (g : ℝ) * b * ε = b * (g * ε) by ring]
  field_simp

lemma sq_summable : Summable fun g : ℕ => 1 / (g : ℝ) ^ 2 := by
  simp

lemma M_tendsto (h : Good Φ B) (C : ℝ → ℕ) (hC : ∀ ε, 0 < ε → 2 < ((C ε : ℝ) + 1) * ε) :
    Tendsto (fun ε => M Φ ε (C ε)) (𝓝[>] 0)
      (𝓝 (∑' g : ℕ, (moebius g : ℝ) / (g : ℝ) ^ 2 *
        ((1 / 16) * ∑ v : ZMod 4, ∑ w : ZMod 4, I2 (tw Φ g v w)))) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (h.bd 0 0 0 0)
  have e : ∀ ε, M Φ ε (C ε) = ∑' g : ℕ, if g ∈ Icc 1 (C ε) then
      (moebius g : ℝ) / (g : ℝ) ^ 2 * T (tw Φ g) (g * ε) (C ε / g) else 0 := by
    intro ε
    rw [M_eq, tsum_eq_sum (s := Icc 1 (C ε)) (fun g hg => if_neg hg)]
    exact sum_congr rfl fun g hg => (if_pos hg).symm
  simp_rw [e]
  have hmu : ∀ g : ℕ, |(moebius g : ℝ)| ≤ 1 := by
    intro g
    have := ArithmeticFunction.abs_moebius_le_one (n := g)
    exact_mod_cast this
  refine tendsto_tsum_of_dominated_convergence (bound := fun g : ℕ => 8 * B * (1 / (g : ℝ) ^ 2))
    (sq_summable.mul_left _) ?_ ?_
  · intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    have hT := T_tendsto (tw_good h g) (fun δ => C (δ / g) / g) (by
      intro δ hδ
      have h1 := hC (δ / g) (by positivity)
      have h2 : C (δ / g) + 1 ≤ (C (δ / g) / g + 1) * g := by
        have := Nat.lt_div_mul_add (a := C (δ / g)) hg
        rw [add_mul, one_mul]; omega
      have h3 : (C (δ / g) : ℝ) + 1 ≤ (((C (δ / g) / g : ℕ) : ℝ) + 1) * g := by exact_mod_cast h2
      calc (2 : ℝ) < ((C (δ / g) : ℝ) + 1) * (δ / g) := h1
        _ ≤ (((C (δ / g) / g : ℕ) : ℝ) + 1) * g * (δ / g) := by gcongr
        _ = _ := by field_simp)
    have hlin : Tendsto (fun ε : ℝ => (g : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => (g : ℝ) * ε) (𝓝 0) (𝓝 (g * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
        exact mul_pos hg' hε
    refine Tendsto.congr' ?_ ((hT.comp hlin).const_mul _)
    have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / (g : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hb] with ε (hε : 0 < ε) hε2
    have hgC : g ∈ Icc 1 (C ε) := by
      rw [mem_Icc]
      refine ⟨hg, ?_⟩
      have h1 := hC ε hε
      rw [lt_div_iff₀ hg'] at hε2
      have h3 : (g : ℝ) < (C ε : ℝ) + 1 := by
        by_contra hh
        rw [not_lt] at hh
        nlinarith
      have : g < C ε + 1 := by exact_mod_cast h3
      omega
    rw [if_pos hgC]
    simp only [Function.comp]
    rw [mul_div_cancel_left₀ _ hg'.ne']
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
    intro g
    split_ifs with hg
    · have hg' : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.1 hg).1
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (g : ℝ) ^ 2)]
      have := T_bd (tw_good h g) (ε := g * ε) (by positivity) (C ε / g)
      calc _ ≤ 1 / (g : ℝ) ^ 2 * (8 * B) := by gcongr; exact hmu g
        _ = _ := by ring
    · simp only [norm_zero]; positivity

lemma tw_odd (g : ℕ) (hg : Odd g) : ∑ v : ZMod 4, ∑ w : ZMod 4, I2 (tw Φ g v w) =
    ∑ v : ZMod 4, ∑ w : ZMod 4, I2 (Φ v w) := by
  have hc : g.Coprime 4 := by
    rw [show 4 = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hg)
  set u := ZMod.unitOfCoprime g hc
  have hu : (u : ZMod 4) = g := ZMod.coe_unitOfCoprime g hc
  rw [← Equiv.sum_comp (Units.mulLeft u) (fun v => ∑ w : ZMod 4, I2 (Φ v w))]
  refine sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp (Units.mulLeft u) (fun w => I2 (Φ _ w))]
  refine sum_congr rfl fun w _ => ?_
  simp [tw, hu]

/-- universal constant -/
noncomputable def kap : ℝ := ∑' g : ℕ, if Odd g then (moebius g : ℝ) / (g : ℝ) ^ 2 * (1 / 16) else 0

lemma M_lim (h : Good Φ B) (C : ℝ → ℕ) (hC : ∀ ε, 0 < ε → 2 < ((C ε : ℝ) + 1) * ε)
    (hprim : ∀ v w : ZMod 4, 2 * v = 0 → 2 * w = 0 → ∀ s q, Φ v w s q = 0) :
    Tendsto (fun ε => M Φ ε (C ε)) (𝓝[>] 0) (𝓝 (kap * ∑ v : ZMod 4, ∑ w : ZMod 4, I2 (Φ v w))) := by
  have := M_tendsto h C hC
  set L := ∑ v : ZMod 4, ∑ w : ZMod 4, I2 (Φ v w) with hL
  have hterm : ∀ g : ℕ, (moebius g : ℝ) / (g : ℝ) ^ 2 *
        ((1 / 16) * ∑ v : ZMod 4, ∑ w : ZMod 4, I2 (tw Φ g v w)) =
        (if Odd g then (moebius g : ℝ) / (g : ℝ) ^ 2 * (1 / 16) else 0) * L := by
    intro g
    split_ifs with hg
    · rw [tw_odd g hg, hL]; ring
    · rw [Nat.not_odd_iff_even] at hg
      obtain ⟨k, rfl⟩ := hg
      have : ∀ v w, I2 (tw Φ (k + k) v w) = 0 := by
        intro v w
        have hz : ∀ x : ZMod 4, 2 * (((k + k : ℕ) : ZMod 4) * x) = 0 := by
          intro x
          have c16 : (4 : ZMod 4) = 0 := by decide
          push_cast
          calc (2 : ZMod 4) * (((k : ZMod 4) + k) * x) = 4 * (k * x) := by ring
            _ = 0 := by rw [c16, zero_mul]
        unfold I2 tw
        simp only [hprim _ _ (hz v) (hz w)]
        simp
      simp [this]
  simp_rw [hterm] at this
  rwa [tsum_mul_right] at this

end T255

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

noncomputable def w (t : ℝ) : ℝ := max 0 (min 1 (4 * t - 1))

lemma w_cont : Continuous w := by unfold w; fun_prop
lemma w_nonneg (t : ℝ) : 0 ≤ w t := le_max_left _ _
lemma w_le (t : ℝ) : w t ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma w_zero {t : ℝ} (h : t ≤ 1 / 4) : w t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))
lemma w_one {t : ℝ} (h : 1 / 2 ≤ t) : w t = 1 := by
  unfold w
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- the term of the partition sum -/
noncomputable def e (p : ℤ × ℤ) (z : ℍ) : ℝ :=
  if IsCoprime p.1 p.2 then w (z.im / ((p.1 * z.re + p.2) ^ 2 + (p.1 * z.im) ^ 2)) else 0

lemma e_nonneg (p : ℤ × ℤ) (z : ℍ) : 0 ≤ e p z := by
  unfold e; split_ifs
  · exact w_nonneg _
  · exact le_rfl

lemma den_pos {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) (z : ℍ) :
    0 < (p.1 * z.re + p.2) ^ 2 + (p.1 * z.im) ^ 2 := by
  by_cases h1 : p.1 = 0
  · have : p.2 ≠ 0 := by
      intro h2; rw [h1, h2] at h; exact not_isCoprime_zero_zero h
    have h3 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast this
    rw [h1]; simp; positivity
  · have h3 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast h1
    have := z.im_pos
    positivity

lemma e_cont (p : ℤ × ℤ) : Continuous (e p) := by
  unfold e
  split_ifs with h
  · refine w_cont.comp ?_
    have h1 : Continuous fun z : ℍ => z.im := UpperHalfPlane.continuous_im
    have h2 : Continuous fun z : ℍ => z.re := UpperHalfPlane.continuous_re
    exact h1.div (by fun_prop) fun z => (den_pos h z).ne'
  · exact continuous_const

/-- locally only finitely many terms -/
lemma loc (A B Y : ℝ) (hB : 0 < B) : ∃ S : Finset (ℤ × ℤ), ∀ z : ℍ, |z.re| ≤ A → B ≤ z.im →
    z.im ≤ Y → ∀ p ∉ S, e p z = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * Y / B ^ 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (n * A + 4 * Y + 1)
  refine ⟨Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(m : ℤ)) m, fun z h1 h2 h3 p hp => ?_⟩
  unfold e
  split_ifs with hc
  · refine w_zero ?_
    have hd := den_pos hc z
    rw [div_le_iff₀ hd]
    by_contra hlt
    push Not at hlt
    apply hp
    have hp1 : |p.1| ≤ (n : ℤ) := by
      have e1 : ((p.1 : ℝ) * z.im) ^ 2 < 4 * Y := by nlinarith [sq_nonneg ((p.1 : ℝ) * z.re + p.2)]
      have e2 : (p.1 : ℝ) ^ 2 * B ^ 2 ≤ ((p.1 : ℝ) * z.im) ^ 2 := by
        rw [mul_pow]; gcongr
      have e3 : (p.1 : ℝ) ^ 2 < n := by
        refine lt_trans ?_ hn
        rw [lt_div_iff₀ (by positivity)]; linarith
      have e4 : p.1 ^ 2 < (n : ℤ) := by exact_mod_cast e3
      have e5 : |p.1| ≤ p.1 ^ 2 := by
        rw [← sq_abs]
        have := abs_nonneg p.1
        rcases this.eq_or_lt with h | h
        · rw [← h]; norm_num
        · nlinarith
      omega
    have hp2 : |p.2| ≤ (m : ℤ) := by
      have e1 : ((p.1 : ℝ) * z.re + p.2) ^ 2 < 4 * Y := by nlinarith [sq_nonneg ((p.1 : ℝ) * z.im)]
      have e2 : |(p.1 : ℝ) * z.re + p.2| ≤ 4 * Y + 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((p.1 : ℝ) * z.re + p.2 + 1), sq_nonneg ((p.1 : ℝ) * z.re + p.2 - 1)]
      have e3 : |(p.1 : ℝ) * z.re| ≤ n * A := by
        rw [abs_mul]
        have : |(p.1 : ℝ)| ≤ n := by exact_mod_cast hp1
        gcongr
      have e4 : |(p.2 : ℝ)| ≤ m := by
        have : (p.2 : ℝ) = ((p.1 : ℝ) * z.re + p.2) - (p.1 : ℝ) * z.re := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        linarith
      exact_mod_cast e4
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, ← abs_le, ← abs_le]
    exact ⟨hp1, hp2⟩
  · rfl

noncomputable def E (z : ℍ) : ℝ := ∑' p, e p z

lemma e_summable (z : ℍ) : Summable fun p => e p z := by
  obtain ⟨S, hS⟩ := loc |z.re| z.im z.im z.im_pos
  exact summable_of_ne_finset_zero (s := S) fun p hp => hS z le_rfl le_rfl le_rfl p hp

lemma E_cont : Continuous E := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨S, hS⟩ := loc (|z.re| + 1) (z.im / 2) (2 * z.im) (by have := z.im_pos; positivity)
  have hz := z.im_pos
  have ev : E =ᶠ[𝓝 z] fun z => ∑ p ∈ S, e p z := by
    have h1 : ∀ᶠ z' : ℍ in 𝓝 z, |z'.re| < |z.re| + 1 :=
      ((UpperHalfPlane.continuous_re.abs).tendsto z).eventually (eventually_lt_nhds (by linarith))
    have h2 : ∀ᶠ z' : ℍ in 𝓝 z, z.im / 2 < z'.im :=
      (UpperHalfPlane.continuous_im.tendsto z).eventually (eventually_gt_nhds (by linarith))
    have h3 : ∀ᶠ z' : ℍ in 𝓝 z, z'.im < 2 * z.im :=
      (UpperHalfPlane.continuous_im.tendsto z).eventually (eventually_lt_nhds (by linarith))
    filter_upwards [h1, h2, h3] with z' a b c
    exact tsum_eq_sum fun p hp => hS z' a.le b.le c.le p hp
  refine ContinuousAt.congr ?_ ev.symm
  exact (continuous_finsetSum _ fun p _ => e_cont p).continuousAt

lemma coe_smul' (g : SL(2, ℤ)) (z : ℍ) : ((g • z : ℍ) : ℂ) =
    (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) / (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) := by
  rw [coe_specialLinearGroup_apply]
  simp

lemma det' (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

lemma denom_ne (g : SL(2, ℤ)) (z : ℍ) : ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  rcases h1 with h1 | h1
  · rw [h1] at h2
    simp at h2
    have := det' g
    rw [h1, h2] at this; simp at this
  · exact z.im_pos.ne' h1

lemma im_smul' (g : SL(2, ℤ)) (z : ℍ) : (g • z).im =
    z.im / ((((g 1 0 : ℤ) : ℝ) * z.re + (g 1 1 : ℤ)) ^ 2 + (((g 1 0 : ℤ) : ℝ) * z.im) ^ 2) := by
  have := ModularGroup.im_smul_eq_div_normSq g z
  rw [this]
  congr 1
  rw [ModularGroup.denom_apply, Complex.normSq_apply]
  simp
  ring

/-- action on rows -/
def ra (g : SL(2, ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * g 0 0 + p.2 * g 1 0, p.1 * g 0 1 + p.2 * g 1 1)

lemma ra_mul (g h : SL(2, ℤ)) (p : ℤ × ℤ) : ra h (ra g p) = ra (g * h) p := by
  unfold ra
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

lemma ra_one (p : ℤ × ℤ) : ra 1 p = p := by
  unfold ra; simp

def raEquiv (g : SL(2, ℤ)) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := ra g
  invFun := ra g⁻¹
  left_inv p := by rw [ra_mul, mul_inv_cancel, ra_one]
  right_inv p := by rw [ra_mul, inv_mul_cancel, ra_one]

lemma ra_coprime (g : SL(2, ℤ)) (p : ℤ × ℤ) (h : IsCoprime p.1 p.2) :
    IsCoprime (ra g p).1 (ra g p).2 := by
  obtain ⟨a, b, hab⟩ := h
  have hd := det' g
  refine ⟨a * g 1 1 - b * g 0 1, b * g 0 0 - a * g 1 0, ?_⟩
  unfold ra
  linear_combination (a * p.1 + b * p.2) * hd + hab

lemma ra_coprime_iff (g : SL(2, ℤ)) (p : ℤ × ℤ) :
    IsCoprime (ra g p).1 (ra g p).2 ↔ IsCoprime p.1 p.2 := by
  refine ⟨fun h => ?_, ra_coprime g p⟩
  have := ra_coprime g⁻¹ _ h
  rwa [ra_mul, mul_inv_cancel, ra_one] at this

lemma e_smul (g : SL(2, ℤ)) (p : ℤ × ℤ) (z : ℍ) : e p (g • z) = e (ra g p) z := by
  unfold e
  by_cases h : IsCoprime p.1 p.2
  · rw [if_pos h, if_pos (ra_coprime g p h)]
    congr 1
    have hr : ∀ (q : ℤ × ℤ) (z : ℍ), ((q.1 : ℝ) * z.re + q.2) ^ 2 + (q.1 * z.im) ^ 2 =
        Complex.normSq ((q.1 : ℂ) * z + q.2) := by
      intro q z
      rw [Complex.normSq_apply]; simp; ring
    rw [hr, hr, im_smul']
    have hr' := hr (g 1 0, g 1 1) z
    simp only at hr'
    rw [hr']
    rw [div_div, ← Complex.normSq_mul]
    congr 2
    rw [coe_smul']
    have hne := denom_ne g z
    unfold ra
    push_cast
    field_simp
    ring
  · rw [if_neg h, if_neg (fun h' => h ((ra_coprime_iff g p).1 h'))]

lemma E_smul (g : SL(2, ℤ)) (z : ℍ) : E (g • z) = E z := by
  unfold E
  simp_rw [e_smul]
  exact (raEquiv g).tsum_eq (fun p => e p z)

lemma one_le_E (z : ℍ) : 1 ≤ E z := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_one_half_le_im_smul z
  have h1 : e (g 1 0, g 1 1) z = 1 := by
    unfold e
    have hc : IsCoprime (g 1 0) (g 1 1) := by
      refine ⟨-g 0 1, g 0 0, ?_⟩
      linear_combination det' g
    rw [if_pos hc, ← im_smul']
    exact w_one hg
  rw [← h1]
  exact (e_summable z).le_tsum _ fun p _ => e_nonneg p z

/-- data -/
structure Dat (F : ℍ → ℝ) (M : ℝ) : Prop where
  ct : Continuous F
  nn : ∀ z, 0 ≤ F z
  bd : ∀ z, F z ≤ M
  inv : ∀ g : SL(2, ℤ), (4 : ℤ) ∣ g 1 0 → ∀ z, F (g • z) = F z

variable {F : ℍ → ℝ} {M₀ : ℝ}

lemma Dat.div (h : Dat F M₀) : Dat (fun z => F z / E z) M₀ where
  ct := h.ct.div E_cont fun z => (zero_lt_one.trans_le (one_le_E z)).ne'
  nn z := div_nonneg (h.nn z) (zero_le_one.trans (one_le_E z))
  bd z := (div_le_self (h.nn z) (one_le_E z)).trans (h.bd z)
  inv g hg z := by simp only [h.inv g hg z, E_smul]

/-- the point -/
noncomputable def pt (s q t : ℝ) : ℍ := ofComplex ((s : ℂ) - 1 / ((q : ℂ) * (t + q * I)))

lemma im_aux (s A B : ℝ) : ((s : ℂ) - ((A : ℂ) - (B : ℂ) * I)).im = B := by simp

lemma smul_cont (g : SL(2, ℤ)) : Continuous fun z : ℍ => g • z := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have : (UpperHalfPlane.coe ∘ fun z : ℍ => g • z) = fun z : ℍ =>
    (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) / (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) :=
    funext fun z => coe_smul' g z
  rw [this]
  have hc := UpperHalfPlane.continuous_coe
  exact Continuous.div (by fun_prop) (by fun_prop) (denom_ne g)

lemma pt_im {s q t : ℝ} (hq : 0 < q) : 0 < ((s : ℂ) - 1 / ((q : ℂ) * (t + q * I))).im := by
  have hne : (t : ℂ) + q * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hq.ne' this
  have : (1 : ℂ) / ((q : ℂ) * (t + q * I)) = (t - q * I) / (q * ((t : ℂ) ^ 2 + (q : ℂ) ^ 2)) := by
    have h2 : (t : ℂ) ^ 2 + (q : ℂ) ^ 2 = (t + q * I) * (t - q * I) := by
      linear_combination (q : ℂ) ^ 2 * Complex.I_sq
    have hne' : (t : ℂ) - q * I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hq.ne' this
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [h2]; field_simp
  rw [this]
  have h3 : ((t : ℂ) - q * I) / (q * ((t : ℂ) ^ 2 + (q : ℂ) ^ 2)) =
      ((t / (q * (t ^ 2 + q ^ 2)) : ℝ) : ℂ) - ((1 / (t ^ 2 + q ^ 2) : ℝ) : ℂ) * I := by
    have hne2 : ((t : ℂ) ^ 2 + (q : ℂ) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < t ^ 2 + q ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast; field_simp
  rw [h3, im_aux]
  positivity

lemma pt_coe {s q t : ℝ} (hq : 0 < q) : ((pt s q t : ℍ) : ℂ) = (s : ℂ) - 1 / ((q : ℂ) * (t + q * I)) := by
  unfold pt
  rw [ofComplex_apply_of_im_pos (pt_im hq)]

lemma ofComplex_contAt {z : ℂ} (hz : 0 < z.im) : ContinuousAt ofComplex z :=
  (contMDiffAt_ofComplex (n := 0) hz).continuousAt

lemma pt_cont {s q t : ℝ} (hq : 0 < q) : ContinuousAt (fun p : ℝ × ℝ => pt p.1 p.2 t) (s, q) := by
  unfold pt
  refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) - 1 / ((p.2 : ℂ) * (t + p.2 * I)))
    (x := (s, q)) (ofComplex_contAt (pt_im hq)) ?_
  have hne : (t : ℂ) + q * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hq.ne' this
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ContinuousAt.sub (by fun_prop) (ContinuousAt.div continuousAt_const (by fun_prop) ?_)
  exact mul_ne_zero hq' hne

lemma pt_cont_t {s q : ℝ} (hq : 0 < q) : Continuous fun t => pt s q t := by
  rw [continuous_iff_continuousAt]
  intro t
  unfold pt
  refine ContinuousAt.comp (f := fun t : ℝ => (s : ℂ) - 1 / ((q : ℂ) * (t + q * I)))
    (ofComplex_contAt (pt_im hq)) ?_
  have hne : (t : ℂ) + q * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hq.ne' this
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ContinuousAt.sub (by fun_prop) (ContinuousAt.div continuousAt_const (by fun_prop) ?_)
  exact mul_ne_zero hq' hne

/-- one coset -/
noncomputable def Ψ (F : ℍ → ℝ) (g : SL(2, ℤ)) (s q : ℝ) : ℝ :=
  ∫ t in (-2 : ℝ)..2, F (g⁻¹ • pt s q t) * w (1 / (t ^ 2 + q ^ 2))

open Classical in
noncomputable def Φ (F : ℍ → ℝ) (v u : ZMod 4) (s q : ℝ) : ℝ :=
  if h : 0 < q ∧ ∃ g : SL(2, ℤ), ((g 0 0 : ℤ) : ZMod 4) = v ∧ ((g 1 0 : ℤ) : ZMod 4) = u then
    Ψ F h.2.choose s q else 0

lemma Ψ_wd (h : Dat F M₀) (g g' : SL(2, ℤ)) (h0 : ((g 0 0 : ℤ) : ZMod 4) = (g' 0 0 : ℤ))
    (h1 : ((g 1 0 : ℤ) : ZMod 4) = (g' 1 0 : ℤ)) (s q : ℝ) : Ψ F g s q = Ψ F g' s q := by
  unfold Ψ
  congr 1
  ext t
  congr 1
  have : g'⁻¹ • pt s q t = (g'⁻¹ * g) • (g⁻¹ • pt s q t) := by
    rw [← mul_smul]; congr 1; group
  rw [this]
  refine (h.inv _ ?_ _).symm
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 ?_
  have e1 : (g'⁻¹ * g) 1 0 = -(g' 1 0) * g 0 0 + g' 0 0 * g 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp
  rw [e1]
  push_cast
  rw [h0, h1]
  ring

lemma Φ_eq (h : Dat F M₀) (g : SL(2, ℤ)) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    Φ F (g 0 0 : ℤ) (g 1 0 : ℤ) s q = Ψ F g s q := by
  unfold Φ
  have hex : ∃ g' : SL(2, ℤ), ((g' 0 0 : ℤ) : ZMod 4) = (g 0 0 : ℤ) ∧
      ((g' 1 0 : ℤ) : ZMod 4) = (g 1 0 : ℤ) := ⟨g, rfl, rfl⟩
  rw [dif_pos ⟨hq, hex⟩]
  exact Ψ_wd h _ _ hex.choose_spec.1 hex.choose_spec.2 s q

lemma Ψ_bd (h : Dat F M₀) (g : SL(2, ℤ)) (s q : ℝ) : |Ψ F g s q| ≤ 4 * M₀ := by
  unfold Ψ
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2 : ℝ)) (b := 2) (C := M₀)
    (f := fun t => F (g⁻¹ • pt s q t) * w (1 / (t ^ 2 + q ^ 2))) (by
      intro t _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nn _) (w_nonneg _))]
      have h1 := h.bd (g⁻¹ • pt s q t)
      have h2 := h.nn (g⁻¹ • pt s q t)
      have h3 := w_le (1 / (t ^ 2 + q ^ 2))
      have h4 := w_nonneg (1 / (t ^ 2 + q ^ 2))
      nlinarith)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [show (2 : ℝ) - -2 = 4 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

lemma Ψ_cont (h : Dat F M₀) (g : SL(2, ℤ)) {s q : ℝ} (hq : 0 < q) :
    ContinuousAt (fun p : ℝ × ℝ => Ψ F g p.1 p.2) (s, q) := by
  unfold Ψ
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, q), 0 < p.2 :=
    (continuous_snd.tendsto (s, q)).eventually (eventually_gt_nhds hq)
  have hne : ∀ (q t : ℝ), 0 < q → t ^ 2 + q ^ 2 ≠ 0 := fun q t hq => by positivity
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M₀) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hev] with p hp
    refine Continuous.aestronglyMeasurable ?_
    refine (h.ct.comp ((smul_cont g⁻¹).comp (pt_cont_t hp))).mul (w_cont.comp ?_)
    exact continuous_const.div (by fun_prop) fun t => hne p.2 t hp
  · refine Eventually.of_forall fun p => ae_of_all _ fun t _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nn _) (w_nonneg _))]
    have h1 := h.bd (g⁻¹ • pt p.1 p.2 t)
    have h2 := h.nn (g⁻¹ • pt p.1 p.2 t)
    have h3 := w_le (1 / (t ^ 2 + p.2 ^ 2))
    have h4 := w_nonneg (1 / (t ^ 2 + p.2 ^ 2))
    nlinarith
  · refine ae_of_all _ fun t _ => ?_
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.comp (f := fun p : ℝ × ℝ => pt p.1 p.2 t)
        (g := fun z => F (g⁻¹ • z)) (h.ct.comp (smul_cont g⁻¹)).continuousAt (pt_cont hq)
    · refine ContinuousAt.comp (f := fun p : ℝ × ℝ => 1 / (t ^ 2 + p.2 ^ 2)) (g := w)
        w_cont.continuousAt ?_
      exact ContinuousAt.div continuousAt_const (by fun_prop) (hne q t hq)

lemma Ψ_zero (g : SL(2, ℤ)) (s : ℝ) {q : ℝ} (hq : 2 < q) : Ψ F g s q = 0 := by
  unfold Ψ
  have : ∀ t : ℝ, w (1 / (t ^ 2 + q ^ 2)) = 0 := by
    intro t
    refine w_zero ?_
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [sq_nonneg t]
  simp only [this, mul_zero, intervalIntegral.integral_zero]

lemma Φ_good (h : Dat F M₀) : Good (Φ F) (4 * M₀) where
  bd v u s q := by
    unfold Φ
    split_ifs with hh
    · exact Ψ_bd h _ _ _
    · have : 0 ≤ M₀ := (h.nn UpperHalfPlane.I).trans (h.bd _)
      simpa using this
  ct v u s q hq := by
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, q), 0 < p.2 :=
      (continuous_snd.tendsto (s, q)).eventually (eventually_gt_nhds hq)
    by_cases hh : ∃ g : SL(2, ℤ), ((g 0 0 : ℤ) : ZMod 4) = v ∧ ((g 1 0 : ℤ) : ZMod 4) = u
    · obtain ⟨g, rfl, rfl⟩ := hh
      refine (Ψ_cont h g hq).congr ?_
      filter_upwards [hev] with p hp
      exact (Φ_eq h g p.1 hp).symm
    · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
      refine Eventually.of_forall fun p => ?_
      have hn : ¬ (0 < p.2 ∧ ∃ g : SL(2, ℤ), ((g 0 0 : ℤ) : ZMod 4) = v ∧ ((g 1 0 : ℤ) : ZMod 4) = u) :=
        fun h' => hh h'.2
      change 0 = Φ F v u p.1 p.2
      unfold Φ
      rw [dif_neg hn]
  z v u s q hq := by
    unfold Φ
    split_ifs with hh
    · exact Ψ_zero _ _ hq
    · rfl

lemma Φ_nonneg (h : Dat F M₀) (v u : ZMod 4) (s q : ℝ) : 0 ≤ Φ F v u s q := by
  unfold Φ
  split_ifs with hh
  · unfold Ψ
    exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => mul_nonneg (h.nn _) (w_nonneg _)
  · exact le_rfl

lemma Φ_prim (v u : ZMod 4) (hv : 2 * v = 0) (hu : 2 * u = 0) (s q : ℝ) : Φ F v u s q = 0 := by
  unfold Φ
  refine dif_neg ?_
  rintro ⟨_, g, rfl, rfl⟩
  have hd := congrArg (fun x : ℤ => (x : ZMod 4)) (det' g)
  push_cast at hd
  have : (2 : ZMod 4) = 0 := by
    calc (2 : ZMod 4) = 2 * (((g 0 0 : ℤ) : ZMod 4) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (g 1 0 : ℤ)) := by
          rw [hd, mul_one]
      _ = (2 * ((g 0 0 : ℤ) : ZMod 4)) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (2 * ((g 1 0 : ℤ) : ZMod 4)) := by ring
      _ = 0 := by rw [hv, hu]; ring
  exact absurd this (by decide)

end T255

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

variable {F G : ℍ → ℝ} {M₀ : ℝ}

/-- the point on the horocycle -/
noncomputable def zz (x y : ℝ) : ℍ := ofComplex ((x : ℂ) + y * I)

lemma zz_im_pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 < ((x : ℂ) + y * I).im := by simpa using hy

lemma zz_coe (x : ℝ) {y : ℝ} (hy : 0 < y) : ((zz x y : ℍ) : ℂ) = (x : ℂ) + y * I := by
  unfold zz
  rw [ofComplex_apply_of_im_pos (zz_im_pos x hy)]

lemma zz_re (x : ℝ) {y : ℝ} (hy : 0 < y) : (zz x y).re = x := by
  rw [← UpperHalfPlane.coe_re, zz_coe x hy]; simp

lemma zz_im (x : ℝ) {y : ℝ} (hy : 0 < y) : (zz x y).im = y := by
  rw [← UpperHalfPlane.coe_im, zz_coe x hy]; simp

lemma zz_cont {y : ℝ} (hy : 0 < y) : Continuous fun x => zz x y := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold zz
  exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + y * I) (ofComplex_contAt (zz_im_pos x hy))
    (by fun_prop)

lemma G_per (h : Dat G M₀) (x : ℝ) {y : ℝ} (hy : 0 < y) (n : ℤ) : G (zz (x + n) y) = G (zz x y) := by
  have : zz (x + n) y = (ModularGroup.T ^ n) • zz x y := by
    ext
    rw [ModularGroup.coe_T_zpow_smul_eq, zz_coe _ hy, zz_coe _ hy]
    push_cast; ring
  rw [this, h.inv]
  rw [ModularGroup.coe_T_zpow]
  simp

noncomputable def hh (G : ℍ → ℝ) (c d : ℤ) (y x : ℝ) : ℝ :=
  G (zz x y) * w (y / ((c * x + d) ^ 2 + (c * y) ^ 2))

lemma hh_shift (h : Dat G M₀) (c d k : ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    hh G c (d + c * k) y x = hh G c d y (x + k) := by
  unfold hh
  rw [G_per h x hy]
  congr 3
  push_cast; ring

lemma hh_cont (h : Dat G M₀) (c d : ℤ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Continuous (hh G c d y) := by
  unfold hh
  refine (h.ct.comp (zz_cont hy)).mul (w_cont.comp (continuous_const.div (by fun_prop) fun x => ?_))
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  positivity

lemma hh_zero (c d : ℤ) {y x : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hx : 4 * y ≤ (c * x + d) ^ 2 + (c * y) ^ 2) : hh G c d y x = 0 := by
  unfold hh
  rw [w_zero, mul_zero]
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma hh_int (h : Dat G M₀) (c d : ℤ) (hc : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    Integrable (hh G c d y) := by
  refine (hh_cont h c d hc hy).integrable_of_hasCompactSupport ?_
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine HasCompactSupport.intro (K := Set.Icc (-((4 * y + 1 + |(d : ℝ)|))) (4 * y + 1 + |(d : ℝ)|)) isCompact_Icc fun x hx => ?_
  refine hh_zero c d hy hc ?_
  by_contra hlt
  push Not at hlt
  apply hx
  have h1 : ((c : ℝ) * x + d) ^ 2 < 4 * y := by nlinarith [sq_nonneg ((c : ℝ) * y)]
  have h2 : |(c : ℝ) * x + d| ≤ 4 * y + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((c : ℝ) * x + d + 1), sq_nonneg ((c : ℝ) * x + d - 1)]
  have h3 : |(c : ℝ) * x| ≤ 4 * y + 1 + |(d : ℝ)| := by
    have : (c : ℝ) * x = (c * x + d) - d := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have h4 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  rw [abs_mul] at h3
  rw [Set.mem_Icc, ← abs_le]
  nlinarith [abs_nonneg x]

noncomputable def II (G : ℍ → ℝ) (c d : ℤ) (y : ℝ) : ℝ := ∫ x : ℝ, hh G c d y x

lemma II_eq (h : Dat G M₀) (g : SL(2, ℤ)) (hc : 0 < g 1 0) {ε : ℝ} (hε : 0 < ε) :
    II G (g 1 0) (g 1 1) (ε ^ 2) = (ε / (g 1 0 : ℤ)) *
      Ψ G g (((g 0 0 : ℤ) : ℝ) / (g 1 0 : ℤ)) ((g 1 0 : ℤ) * ε) := by
  set c := g 1 0 with hcdef
  set d := g 1 1 with hddef
  set a := g 0 0 with hadef
  have hc' : (0 : ℝ) < (c : ℤ) := by exact_mod_cast hc
  have hy : 0 < ε ^ 2 := by positivity
  set q : ℝ := (c : ℤ) * ε with hq
  have hq0 : 0 < q := by positivity
  have key : ∀ t : ℝ, hh G c d (ε ^ 2) ((ε / c) * t + -(d / c)) =
      G (g⁻¹ • pt ((a : ℝ) / c) q t) * w (1 / (t ^ 2 + q ^ 2)) := by
    intro t
    unfold hh
    congr 1
    · congr 1
      rw [eq_inv_smul_iff]
      ext
      rw [coe_smul', zz_coe _ hy, pt_coe hq0]
      have hne : (t : ℂ) + q * I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
        exact hq0.ne' this
      have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hεε : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      have e1 : (c : ℂ) * (((ε / c) * t + -(d / c) : ℝ) + ((ε ^ 2 : ℝ) : ℂ) * I) + (d : ℂ) =
          ε * (t + q * I) := by
        rw [hq]; push_cast; field_simp; ring
      have e2 : (a : ℂ) * (((ε / c) * t + -(d / c) : ℝ) + ((ε ^ 2 : ℝ) : ℂ) * I) + (g 0 1 : ℤ) =
          (a * (ε * (t + q * I)) - 1) / c := by
        have hd := congrArg (fun x : ℤ => (x : ℂ)) (det' g)
        push_cast at hd
        rw [eq_div_iff hcc, ← e1]
        linear_combination (-1 : ℂ) * hd
      rw [← hcdef, ← hadef, ← hddef, e1, e2]
      have hqc : (q : ℂ) = c * ε := by rw [hq]; push_cast; ring
      push_cast
      generalize (t : ℂ) + q * I = X at hne ⊢
      rw [hqc]
      field_simp
    · congr 1
      rw [hq]
      field_simp
      ring
  unfold II Ψ
  have s1 : ∫ x : ℝ, hh G c d (ε ^ 2) x = ∫ x : ℝ, hh G c d (ε ^ 2) (x + -(d / c)) :=
    (integral_add_right_eq_self (fun x => hh G c d (ε ^ 2) x) (-((d : ℝ) / c))).symm
  have s2 : ∫ t : ℝ, hh G c d (ε ^ 2) ((ε / c) * t + -(d / c)) =
      |(ε / c)⁻¹| * ∫ x : ℝ, hh G c d (ε ^ 2) (x + -(d / c)) := by
    have := Measure.integral_comp_mul_left (fun x => hh G c d (ε ^ 2) (x + -((d : ℝ) / c))) (ε / c)
    simpa using this
  have hpos : 0 < ε / (c : ℝ) := by positivity
  rw [abs_of_pos (inv_pos.2 hpos)] at s2
  have s3 : ∫ x : ℝ, hh G c d (ε ^ 2) (x + -(d / c)) =
      (ε / c) * ∫ t : ℝ, hh G c d (ε ^ 2) ((ε / c) * t + -(d / c)) := by
    rw [s2, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [s1, s3]
  congr 1
  simp_rw [key]
  rw [intervalIntegral.integral_of_le (by norm_num)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  rw [w_zero, mul_zero]
  apply one_div_le_one_div_of_le (by norm_num)
  have : 4 ≤ t ^ 2 := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht <;> nlinarith
  nlinarith [sq_nonneg q]

/-- the sum over residues -/
noncomputable def DD (G : ℍ → ℝ) (y : ℝ) (c : ℕ) : ℝ :=
  ∑ d ∈ range c, if d.Coprime c then II G c d y else 0

lemma II_per (h : Dat G M₀) (c d k : ℤ) {y : ℝ} (hy : 0 < y) : II G c (d + c * k) y = II G c d y := by
  unfold II
  simp_rw [hh_shift h c d k hy]
  exact integral_add_right_eq_self (fun x => hh G c d y x) (k : ℝ)

lemma Phi_II (h : Dat G M₀) {a c : ℕ} (hc : 0 < c) (hac : a.Coprime c) {ε : ℝ} (hε : 0 < ε) :
    (ε / c) * Φ G a c ((a : ℝ) / c) (c * ε) = II G c (((a : ZMod c)⁻¹).val : ℕ) (ε ^ 2) := by
  set d := ((a : ZMod c)⁻¹).val with hd
  haveI : NeZero c := ⟨hc.ne'⟩
  have h1 : ((a * d : ℕ) : ZMod c) = 1 := by
    push_cast
    rw [hd, ZMod.natCast_zmod_val, ZMod.mul_inv_eq_gcd, ZMod.val_natCast,
      Nat.gcd_comm]
    have : Nat.gcd c (a % c) = 1 := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact hac.symm
    rw [this]; simp
  have h2 : (c : ℤ) ∣ (a * d : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    push_cast at h1
    rw [h1, sub_self]
  obtain ⟨b, hb⟩ := h2
  let g : SL(2, ℤ) := ⟨!![(a : ℤ), b; (c : ℤ), (d : ℤ)], by
    rw [Matrix.det_fin_two_of]; linarith⟩
  have g00 : g 0 0 = a := rfl
  have g10 : g 1 0 = c := rfl
  have g11 : g 1 1 = d := rfl
  have := II_eq h g (by rw [g10]; exact_mod_cast hc) hε
  rw [← Φ_eq h g _ (by rw [g10]; push_cast; positivity)] at this
  rw [g00, g10, g11] at this
  push_cast at this
  exact this.symm

lemma per_sum (f : ℕ → ℝ) (c n : ℕ) (hf : ∀ a, f (a + c) = f a) :
    ∑ a ∈ range (n * c), f a = n * ∑ a ∈ range c, f a := by
  have hf' : ∀ n a, f (a + n * c) = f a := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih => rw [add_mul, one_mul, ← add_assoc, hf, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, sum_range_add, ih]
    have : ∀ x, f (n * c + x) = f x := fun x => by rw [add_comm, hf']
    simp only [this]
    push_cast; ring

lemma M_DD (h : Dat G M₀) {ε : ℝ} (hε : 0 < ε) (C : ℕ) :
    M (Φ G) ε C = 4 * ∑ c ∈ Icc 1 C, DD G (ε ^ 2) c := by
  unfold M
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hc1 : 0 < c := (mem_Icc.1 hc).1
  haveI : NeZero c := ⟨hc1.ne'⟩
  set J : ℕ → ℝ := fun a => if a.Coprime c then II G c (((a : ZMod c)⁻¹).val : ℕ) (ε ^ 2) else 0 with hJ
  have e1 : (ε / (c : ℝ)) * ∑ a ∈ range (4 * c),
      (if a.Coprime c then Φ G a c ((a : ℝ) / c) (c * ε) else 0) = ∑ a ∈ range (4 * c), J a := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [hJ]
    split_ifs with hac
    · exact Phi_II h hc1 hac hε
    · simp
  rw [e1, per_sum J c 4 (fun a => by simp [hJ])]
  push_cast
  congr 1
  unfold DD
  simp only [hJ]
  rw [← sum_filter, ← sum_filter]
  have hinv : ∀ a : ℕ, a ∈ filter (fun a : ℕ => a.Coprime c) (range c) →
      (((a : ZMod c)⁻¹).val) ∈ filter (fun a : ℕ => a.Coprime c) (range c) ∧
      ((((((a : ZMod c)⁻¹).val : ℕ) : ZMod c))⁻¹).val = a := by
    intro a ha
    rw [mem_filter, mem_range] at ha
    set u := ZMod.unitOfCoprime a ha.2 with hu
    have hua : (u : ZMod c) = a := ZMod.coe_unitOfCoprime a ha.2
    rw [← hua, ZMod.natCast_zmod_val, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv, hua,
      ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, mem_filter, mem_range]
    exact ⟨⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime _⟩, rfl⟩
  refine sum_nbij' (fun a => ((a : ZMod c)⁻¹).val) (fun a => ((a : ZMod c)⁻¹).val) ?_ ?_ ?_ ?_ ?_
  · exact fun a ha => (hinv a ha).1
  · exact fun a ha => (hinv a ha).1
  · exact fun a ha => (hinv a ha).2
  · exact fun a ha => (hinv a ha).2
  · exact fun a _ => rfl

/-- the integral of one term -/
noncomputable def HH (G : ℍ → ℝ) (y : ℝ) (p : ℤ × ℤ) : ℝ := ∫ x in (0 : ℝ)..1, G (zz x y) * e p (zz x y)

lemma Ge (p : ℤ × ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) : G (zz x y) * e p (zz x y) =
    if IsCoprime p.1 p.2 then hh G p.1 p.2 y x else 0 := by
  unfold e hh
  rw [zz_re x hy, zz_im x hy]
  split_ifs <;> simp

lemma HH_neg (y : ℝ) (p : ℤ × ℤ) : HH G y (-p.1, -p.2) = HH G y p := by
  unfold HH
  congr 1
  ext x
  congr 1
  unfold e
  simp only [IsCoprime.neg_neg_iff]
  congr 2
  push_cast; ring

lemma HH_zero (d : ℤ) {y : ℝ} (hy : 0 < y) (hy4 : y < 1 / 4) : HH G y (0, d) = 0 := by
  unfold HH
  simp_rw [Ge _ hy]
  by_cases hc : IsCoprime (0 : ℤ) d
  · simp only [hc, if_true]
    have hd : (d : ℝ) ^ 2 = 1 := by
      rw [isCoprime_zero_left] at hc
      rcases Int.isUnit_iff.1 hc with rfl | rfl <;> simp
    have : ∀ x, hh G 0 d y x = 0 := by
      intro x
      unfold hh
      rw [w_zero, mul_zero]
      simp [hd]
      linarith
    simp [this]
  · simp [hc]

lemma HH_fib (h : Dat G M₀) {y : ℝ} (hy : 0 < y) (n : ℕ) (hn : 0 < n) :
    HasSum (fun d : ℤ => HH G y ((n : ℤ), d)) (DD G y n) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (fun d : ℤ => HH G y ((n : ℤ), d)) = fun d : ℤ => ∑ r ∈ range n,
      if d % n = (r : ℤ) then HH G y ((n : ℤ), d) else 0 := by
    ext d
    have h1 := Int.emod_nonneg d hn'
    have h2 := Int.emod_lt_of_pos d (by exact_mod_cast hn : (0 : ℤ) < n)
    rw [sum_eq_single (d % n).toNat]
    · rw [if_pos]; omega
    · intro b _ hb
      rw [if_neg]; omega
    · intro hb
      rw [mem_range] at hb; omega
  rw [e1]
  refine hasSum_sum fun r hr => ?_
  rw [mem_range] at hr
  have hinj : Function.Injective fun k : ℤ => (r : ℤ) + n * k := by
    intro a b hab
    have h' : (r : ℤ) + n * a = r + n * b := hab
    exact mul_left_cancel₀ hn' (by linarith)
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro d hd
    rw [if_neg]
    intro hdr
    apply hd
    refine ⟨d / n, ?_⟩
    simp only
    rw [← hdr]
    exact Int.emod_add_mul_ediv d n
  · have e2 : ((fun d : ℤ => if d % n = (r : ℤ) then HH G y ((n : ℤ), d) else 0) ∘
        fun k : ℤ => (r : ℤ) + n * k) = fun k : ℤ => if r.Coprime n then
          ∫ x in (0 : ℝ)..1, hh G n r y (x + k) else 0 := by
      ext k
      simp only [Function.comp]
      have hm : ((r : ℤ) + n * k) % n = r := by
        rw [Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
      rw [if_pos hm]
      unfold HH
      simp_rw [Ge _ hy]
      have hco : IsCoprime (n : ℤ) ((r : ℤ) + n * k) ↔ r.Coprime n := by
        rw [IsCoprime.add_mul_left_right_iff, isCoprime_comm, Nat.isCoprime_iff_coprime]
      simp only [hco]
      split_ifs with hrn
      · simp_rw [hh_shift h _ _ _ hy]
      · simp
    rw [e2]
    split_ifs with hrn
    · exact (hh_int h n r hn' hy).hasSum_intervalIntegral_comp_add_int
    · exact hasSum_zero

lemma DD_zero {y : ℝ} (hy : 0 < y) (n : ℕ) (hn : 4 ≤ (n : ℝ) ^ 2 * y) : DD G y n = 0 := by
  unfold DD
  refine sum_eq_zero fun d _ => ?_
  split_ifs
  · unfold II
    have hn0 : (n : ℤ) ≠ 0 := by
      intro h0
      have : (n : ℝ) = 0 := by exact_mod_cast h0
      rw [this] at hn; norm_num at hn
    have : ∀ x, hh G n d y x = 0 := by
      intro x
      refine hh_zero _ _ hy hn0 ?_
      push_cast
      have : 4 * y ≤ ((n : ℝ) * y) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((n : ℝ) * x + d)]
    simp [this]
  · rfl

lemma unfold_int (h : Dat G M₀) {y : ℝ} (hy : 0 < y) (hy4 : y < 1 / 4) (C : ℕ)
    (hC : 4 ≤ ((C : ℝ) + 1) ^ 2 * y) :
    ∫ x in (0 : ℝ)..1, G (zz x y) * E (zz x y) = 2 * ∑ c ∈ Icc 1 C, DD G y c := by
  obtain ⟨S, hS⟩ := loc 1 y y hy
  have e1 : ∫ x in (0 : ℝ)..1, G (zz x y) * E (zz x y) = ∑ p ∈ S, HH G y p := by
    unfold HH
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      change G (zz x y) * E (zz x y) = ∑ p ∈ S, G (zz x y) * e p (zz x y)
      rw [← mul_sum]
      congr 1
      refine tsum_eq_sum fun p hp => hS _ ?_ ?_ ?_ p hp
      · rw [zz_re x hy, abs_le]; constructor <;> linarith [hx.1, hx.2]
      · rw [zz_im x hy]
      · rw [zz_im x hy]
    · intro p _
      exact ((h.ct.comp (zz_cont hy)).mul ((e_cont p).comp (zz_cont hy))).intervalIntegrable _ _
  have hz : ∀ p ∉ S, HH G y p = 0 := by
    intro p hp
    unfold HH
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp only
      rw [hS _ _ _ _ p hp, mul_zero]
      · rw [zz_re x hy, abs_le]; constructor <;> linarith [hx.1, hx.2]
      · rw [zz_im x hy]
      · rw [zz_im x hy]
  have hs : HasSum (HH G y) (∑ p ∈ S, HH G y p) := hasSum_sum_of_ne_finset_zero hz
  have hfib : ∀ c : ℤ, HasSum (fun d : ℤ => HH G y (c, d)) (DD G y c.natAbs) := by
    intro c
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = -n := ⟨c.natAbs, by omega⟩
      have hn : 0 < n := by omega
      have h1 := HH_fib h hy n hn
      rw [← (Equiv.neg ℤ).hasSum_iff] at h1
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      convert h1 using 1
      ext d
      simp only [Function.comp, Equiv.neg_apply]
      rw [← HH_neg y ((n : ℤ), -d)]
      simp
    · have : (fun d : ℤ => HH G y (0, d)) = fun _ => 0 := funext fun d => HH_zero d hy hy4
      rw [this]
      simp [DD]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.natAbs, by omega⟩
      rw [Int.natAbs_natCast]
      exact HH_fib h hy n (by omega)
  have hA := hs.prod_fiberwise hfib
  have hNat : HasSum (fun n : ℕ => DD G y n) (∑ c ∈ Icc 1 C, DD G y c) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [DD]
    · refine DD_zero hy n (hC.trans ?_)
      rw [mem_Icc, not_and] at hn
      have h1 : C + 1 ≤ n := by have := hn hn0; omega
      have : (C : ℝ) + 1 ≤ n := by exact_mod_cast h1
      gcongr
  have hB : HasSum (fun c : ℤ => DD G y c.natAbs) (∑ c ∈ Icc 1 C, DD G y c + ∑ c ∈ Icc 1 C, DD G y c - DD G y (0 : ℤ).natAbs) := by
    refine HasSum.of_nat_of_neg (f := fun c : ℤ => DD G y c.natAbs) ?_ ?_
    · simpa using hNat
    · simpa using hNat
  have := hA.unique hB
  rw [e1, this]
  simp [DD]
  ring

theorem equi (h : Dat F M₀) :
    Tendsto (fun y : ℝ => ∫ x in (0 : ℝ)..1, F (zz x y)) (𝓝[>] 0)
      (𝓝 (kap / 2 * ∑ v : ZMod 4, ∑ u : ZMod 4, I2 (Φ (fun z => F z / E z) v u))) := by
  set G : ℍ → ℝ := fun z => F z / E z with hG
  have hD : Dat G M₀ := h.div
  have hEpos : ∀ z, 0 < E z := fun z => zero_lt_one.trans_le (one_le_E z)
  set C : ℝ → ℕ := fun ε => ⌈2 / ε⌉₊ with hCdef
  have hC : ∀ ε, 0 < ε → 2 < ((C ε : ℝ) + 1) * ε := by
    intro ε hε
    have : 2 / ε ≤ C ε := Nat.le_ceil _
    rw [div_le_iff₀ hε] at this
    nlinarith
  have hlim := M_lim (Φ_good hD) C hC (fun v u hv hu => Φ_prim v u hv hu)
  have hsq : Tendsto (fun y : ℝ => Real.sqrt y) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with y (hy : 0 < y)
      exact Real.sqrt_pos.2 hy
  rw [show kap / 2 * ∑ v : ZMod 4, ∑ u : ZMod 4, I2 (Φ G v u) = (kap * ∑ v : ZMod 4, ∑ u : ZMod 4, I2 (Φ G v u)) / 2 by ring]
  refine Tendsto.congr' ?_ ((hlim.comp hsq).div_const 2)
  have hb : ∀ᶠ y : ℝ in 𝓝[>] 0, y < 1 / 4 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hb] with y (hy : 0 < y) hy4
  have hε : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  simp only [Function.comp]
  rw [M_DD hD hε, Real.sq_sqrt hy.le]
  have hu := unfold_int hD hy hy4 (C (Real.sqrt y)) (by
    have h1 := hC _ hε
    have h2 : (2 : ℝ) ^ 2 ≤ (((C (Real.sqrt y) : ℝ) + 1) * Real.sqrt y) ^ 2 := by gcongr
    rw [mul_pow, Real.sq_sqrt hy.le] at h2
    linarith)
  have : ∫ x in (0 : ℝ)..1, F (zz x y) = ∫ x in (0 : ℝ)..1, G (zz x y) * E (zz x y) := by
    congr 1
    ext x
    rw [hG]
    simp only
    rw [div_mul_cancel₀ _ (hEpos _).ne']
  rw [this, hu]
  ring

end T255

/-! ## The six-term modular trace via the three Jacobi theta norms -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

/-- `|θ|^4 y` -/
noncomputable def U (z : ℍ) : ℝ := ‖jacobiTheta z‖ ^ 4 * z.im

lemma U_nonneg (z : ℍ) : 0 ≤ U z := by
  have := z.im_pos
  unfold U; positivity

lemma U_cont : Continuous U := by
  unfold U
  have h1 : Continuous fun z : ℍ => jacobiTheta z := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp (f := fun z : ℍ => (z : ℂ)) (continuousAt_jacobiTheta z.im_pos)
      UpperHalfPlane.continuous_coe.continuousAt
  exact (h1.norm.pow 4).mul UpperHalfPlane.continuous_im

lemma U_S (z : ℍ) : U (ModularGroup.S • z) = U z := by
  unfold U
  rw [jacobiTheta_S_smul, im_smul']
  have e1 : ModularGroup.S 1 0 = 1 := rfl
  have e2 : ModularGroup.S 1 1 = 0 := rfl
  rw [e1, e2, norm_mul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h1 : ‖(-I * (z : ℂ)) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖(z : ℂ)‖ ^ 2 := by
    have h2 : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * (z : ℂ) := by
      rw [← Complex.cpow_mul_nat]
      norm_num
    calc _ = ‖((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2‖ ^ 2 := by rw [norm_pow]; ring
      _ = _ := by rw [h2]; simp
  have h3 : ‖(z : ℂ)‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [mul_pow, h1, h3]
  have := z.im_pos
  have : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  push_cast
  simp only [one_mul, add_zero]
  field_simp

lemma U_T2 (z : ℍ) : U (ModularGroup.T • ModularGroup.T • z) = U z := by
  unfold U
  rw [← mul_smul, ← pow_two, jacobiTheta_T_sq_smul, pow_two, mul_smul,
    ModularGroup.im_T_smul, ModularGroup.im_T_smul]

lemma U_T2' (z : ℍ) : U (ModularGroup.T⁻¹ • z) = U (ModularGroup.T • z) := by
  rw [← U_T2 (ModularGroup.T⁻¹ • z), smul_inv_smul]

/-- the three theta functions -/
noncomputable def Uf (v : ZMod 2 × ZMod 2) (z : ℍ) : ℝ :=
  if v = (1, 1) then U z else if v = (1, 0) then U (ModularGroup.T • z)
  else if v = (0, 1) then U (ModularGroup.T • ModularGroup.S • z) else 0

def rb (g : SL(2, ℤ)) (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (v.1 * (g 0 0 : ℤ) + v.2 * (g 1 0 : ℤ), v.1 * (g 0 1 : ℤ) + v.2 * (g 1 1 : ℤ))

lemma rb_mul (g h : SL(2, ℤ)) (v : ZMod 2 × ZMod 2) : rb h (rb g v) = rb (g * h) v := by
  unfold rb
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

lemma rb_one (v : ZMod 2 × ZMod 2) : rb 1 v = v := by
  unfold rb; simp

lemma TST (z : ℍ) : ModularGroup.T • ModularGroup.S • ModularGroup.T • z =
    ModularGroup.S • ModularGroup.T⁻¹ • ModularGroup.S • z := by
  rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← ModularGroup.SL_neg_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]

lemma SS (z : ℍ) : ModularGroup.S • ModularGroup.S • z = z := by
  have : ModularGroup.S * ModularGroup.S = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← mul_smul, this, ModularGroup.SL_neg_smul, one_smul]

lemma Uf00 (z : ℍ) : Uf (0, 0) z = 0 := by
  unfold Uf
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
lemma Uf01 (z : ℍ) : Uf (0, 1) z = U (ModularGroup.T • ModularGroup.S • z) := by
  unfold Uf
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
lemma Uf10 (z : ℍ) : Uf (1, 0) z = U (ModularGroup.T • z) := by
  unfold Uf
  rw [if_neg (by decide), if_pos (by decide)]
lemma Uf11 (z : ℍ) : Uf (1, 1) z = U z := by
  unfold Uf
  rw [if_pos (by decide)]

lemma cases4 (v : ZMod 2 × ZMod 2) : v = (0, 0) ∨ v = (0, 1) ∨ v = (1, 0) ∨ v = (1, 1) := by
  revert v; decide

lemma Uf_S (v : ZMod 2 × ZMod 2) (z : ℍ) : Uf v (ModularGroup.S • z) = Uf (rb ModularGroup.S v) z := by
  have e0 : ModularGroup.S 0 0 = 0 := rfl
  have e1 : ModularGroup.S 0 1 = -1 := rfl
  have e2 : ModularGroup.S 1 0 = 1 := rfl
  have e3 : ModularGroup.S 1 1 = 0 := rfl
  have : rb ModularGroup.S v = (v.2, v.1) := by
    unfold rb
    rw [e0, e1, e2, e3]
    simp [ZMod.neg_eq_self_mod_two]
  rw [this]
  rcases cases4 v with rfl | rfl | rfl | rfl <;> simp only [Uf00, Uf01, Uf10, Uf11, U_S, SS]

lemma Uf_T (v : ZMod 2 × ZMod 2) (z : ℍ) : Uf v (ModularGroup.T • z) = Uf (rb ModularGroup.T v) z := by
  have e0 : ModularGroup.T 0 0 = 1 := rfl
  have e1 : ModularGroup.T 0 1 = 1 := rfl
  have e2 : ModularGroup.T 1 0 = 0 := rfl
  have e3 : ModularGroup.T 1 1 = 1 := rfl
  have : rb ModularGroup.T v = (v.1, v.1 + v.2) := by
    unfold rb
    rw [e0, e1, e2, e3]
    simp
  rw [this]
  have hT : U (ModularGroup.T • ModularGroup.S • ModularGroup.T • z) =
      U (ModularGroup.T • ModularGroup.S • z) := by
    rw [TST, U_S, U_T2']
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases cases4 v with rfl | rfl | rfl | rfl <;>
    simp only [add_zero, zero_add, h11, Uf00, Uf01, Uf10, Uf11, U_T2, hT]

lemma gen {p : SL(2, ℤ) → Prop} (hS : p ModularGroup.S) (hT : p ModularGroup.T) (h1 : p 1)
    (hm : ∀ a b, p a → p b → p (a * b)) (hi : ∀ a, p a → p a⁻¹) (g : SL(2, ℤ)) : p g := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | one => exact h1
  | mul x y _ _ hx hy => exact hm x y hx hy
  | inv x _ hx => exact hi x hx

lemma Uf_smul (g : SL(2, ℤ)) : ∀ v z, Uf v (g • z) = Uf (rb g v) z := by
  refine gen (p := fun g => ∀ v z, Uf v (g • z) = Uf (rb g v) z) Uf_S Uf_T ?_ ?_ ?_ g
  · intro v z; rw [rb_one, one_smul]
  · intro a b ha hb v z
    rw [mul_smul, ha, hb, rb_mul]
  · intro a ha v z
    have := ha (rb a⁻¹ v) (a⁻¹ • z)
    rw [smul_inv_smul, rb_mul, inv_mul_cancel, rb_one] at this
    exact this.symm
lemma fd_im {z : ℍ} (hz : z ∈ ModularGroup.fd) : 4 / 5 ≤ z.im := by
  have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have := z.im_pos
  nlinarith

/-- affine maps -/
noncomputable def af (a b : ℝ) (z : ℍ) : ℍ := ofComplex ((a : ℂ) * z + b)

lemma af_pos {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℍ) : 0 < ((a : ℂ) * z + b).im := by
  have := z.im_pos
  simp; positivity

lemma af_coe {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℍ) : ((af a b z : ℍ) : ℂ) = (a : ℂ) * z + b := by
  unfold af
  rw [ofComplex_apply_of_im_pos (af_pos b ha z)]

lemma af_im {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℍ) : (af a b z).im = a * z.im := by
  rw [← UpperHalfPlane.coe_im, af_coe b ha]; simp

lemma af_cont {a : ℝ} (b : ℝ) (ha : 0 < a) : Continuous (af a b) := by
  rw [continuous_iff_continuousAt]
  intro z
  unfold af
  have hc := UpperHalfPlane.continuous_coe
  exact ContinuousAt.comp (f := fun z : ℍ => (a : ℂ) * z + b) (ofComplex_contAt (af_pos b ha z))
    (by fun_prop)

lemma T_coe (z : ℍ) : ((ModularGroup.T • z : ℍ) : ℂ) = z + 1 := by
  have := ModularGroup.coe_T_zpow_smul_eq (z := z) (n := 1)
  simpa using this

lemma S_coe (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / z := by
  rw [coe_smul']
  have e0 : ModularGroup.S 0 0 = 0 := rfl
  have e1 : ModularGroup.S 0 1 = -1 := rfl
  have e2 : ModularGroup.S 1 0 = 1 := rfl
  have e3 : ModularGroup.S 1 1 = 0 := rfl
  rw [e0, e1, e2, e3]; simp

lemma q4 : (0 : ℝ) < 1 / 4 := by norm_num
lemma p4 : (0 : ℝ) < 4 := by norm_num

/-- The three normalized real theta values. The index specifying the odd component
is most conveniently a nonzero row in F₂². -/
def va : ZMod 2 × ZMod 2 := (0,1)
def vb : ZMod 2 × ZMod 2 := (1,0)
def vc : ZMod 2 × ZMod 2 := (1,1)
noncomputable def N (v : ZMod 2 × ZMod 2) (z : ℍ) : ℝ := Real.sqrt (Uf v z)

lemma N_nonneg (v : ZMod 2 × ZMod 2) (z : ℍ) : 0 ≤ N v z := Real.sqrt_nonneg _

lemma N_cont (v : ZMod 2 × ZMod 2) : Continuous (N v) := by
  unfold N
  apply Continuous.sqrt
  change Continuous fun z => Uf v z
  rcases cases4 v with rfl | rfl | rfl | rfl
  · simp_rw [Uf00]; exact continuous_const
  · simp_rw [Uf01]; exact U_cont.comp ((smul_cont _).comp (smul_cont _))
  · simp_rw [Uf10]; exact U_cont.comp (smul_cont _)
  · simp_rw [Uf11]; exact U_cont

lemma N_smul (v : ZMod 2 × ZMod 2) (g : SL(2, ℤ)) (z : ℍ) :
    N v (g • z) = N (rb g v) z := by
  unfold N; rw [Uf_smul]

lemma mob {x y : ℍ} (v w : ZMod 2 × ZMod 2) (a b c d : ℤ) (hd : a * d - b * c = 1)
    (hv : (v.1 * a + v.2 * c, v.1 * b + v.2 * d) = w)
    (h : (x : ℂ) * (c * y + d) = a * y + b) : N v x = N w y := by
  let g : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hd⟩
  have hxy : x = g • y := by
    ext; rw [coe_smul', eq_div_iff (denom_ne g y)]
    exact h
  have hr : rb g v = w := hv
  rw [hxy, N_smul, hr]

noncomputable def a0 (z : ℍ) : ℝ := N vb z * N va (af (1 / 4) 0 z) ^ 2 / 16
noncomputable def a1 (z : ℍ) : ℝ := N vc z * N va (af (1 / 4) (1 / 4) z) ^ 2 / 16
noncomputable def a2 (z : ℍ) : ℝ := N vb z * N va (af (1 / 4) (1 / 2) z) ^ 2 / 16
noncomputable def a3 (z : ℍ) : ℝ := N vc z * N va (af (1 / 4) (3 / 4) z) ^ 2 / 16
noncomputable def a4 (z : ℍ) : ℝ := N va z * N vb (af 4 0 z) ^ 2 / 16
noncomputable def ah (z : ℍ) : ℝ := N va z * N va (af 1 (1 / 2) z) ^ 2 / 16

lemma a0_T (z : ℍ) : a0 (ModularGroup.T • z) = a1 z := by
  have h : rb ModularGroup.T vb = vc := by decide
  have h2 : N va (af (1 / 4) 0 (ModularGroup.T • z)) = N va (af (1 / 4) (1 / 4) z) := by
    refine mob va va 1 0 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ q4, af_coe _ q4, T_coe]; push_cast; ring
  unfold a0 a1; rw [N_smul, h, h2]

lemma a1_T (z : ℍ) : a1 (ModularGroup.T • z) = a2 z := by
  have h : rb ModularGroup.T vc = vb := by decide
  have h2 : N va (af (1 / 4) (1 / 4) (ModularGroup.T • z)) = N va (af (1 / 4) (1 / 2) z) := by
    refine mob va va 1 0 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ q4, af_coe _ q4, T_coe]; push_cast; ring
  unfold a1 a2; rw [N_smul, h, h2]

lemma a2_T (z : ℍ) : a2 (ModularGroup.T • z) = a3 z := by
  have h : rb ModularGroup.T vb = vc := by decide
  have h2 : N va (af (1 / 4) (1 / 2) (ModularGroup.T • z)) = N va (af (1 / 4) (3 / 4) z) := by
    refine mob va va 1 0 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ q4, af_coe _ q4, T_coe]; push_cast; ring
  unfold a2 a3; rw [N_smul, h, h2]

lemma a3_T (z : ℍ) : a3 (ModularGroup.T • z) = a0 z := by
  have h : rb ModularGroup.T vc = vb := by decide
  have h2 : N va (af (1 / 4) (3 / 4) (ModularGroup.T • z)) = N va (af (1 / 4) 0 z) := by
    refine mob va va 1 1 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ q4, af_coe _ q4, T_coe]; push_cast; ring
  unfold a3 a0; rw [N_smul, h, h2]

lemma a4_T (z : ℍ) : a4 (ModularGroup.T • z) = a4 z := by
  have h : rb ModularGroup.T va = va := by decide
  have h2 : N vb (af 4 0 (ModularGroup.T • z)) = N vb (af 4 0 z) := by
    refine mob vb vb 1 4 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ p4, af_coe _ p4, T_coe]; push_cast; ring
  unfold a4; rw [N_smul, h, h2]

lemma ah_T (z : ℍ) : ah (ModularGroup.T • z) = ah z := by
  have h : rb ModularGroup.T va = va := by decide
  have h2 : N va (af 1 (1 / 2) (ModularGroup.T • z)) = N va (af 1 (1 / 2) z) := by
    refine mob va va 1 1 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ one_pos, af_coe _ one_pos, T_coe]; push_cast; ring
  unfold ah; rw [N_smul, h, h2]

lemma a0_S (z : ℍ) : a0 (ModularGroup.S • z) = a4 z := by
  have h : rb ModularGroup.S vb = va := by decide
  have h2 : N va (af (1 / 4) 0 (ModularGroup.S • z)) = N vb (af 4 0 z) := by
    refine mob va vb 0 (-1) 1 0 (by norm_num) (by decide) ?_
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [af_coe _ q4, af_coe _ p4, S_coe]; push_cast; field_simp; ring
  unfold a0 a4; rw [N_smul, h, h2]

lemma a1_S (z : ℍ) : a1 (ModularGroup.S • z) = a3 z := by
  have h : rb ModularGroup.S vc = vc := by decide
  have h2 : N va (af (1 / 4) (1 / 4) (ModularGroup.S • z)) = N va (af (1 / 4) (3 / 4) z) := by
    refine mob va va 1 (-1) 4 (-3) (by norm_num) (by decide) ?_
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [af_coe _ q4, af_coe _ q4, S_coe]; push_cast; field_simp; ring
  unfold a1 a3; rw [N_smul, h, h2]

lemma a2_S (z : ℍ) : a2 (ModularGroup.S • z) = ah z := by
  have h : rb ModularGroup.S vb = va := by decide
  have h2 : N va (af (1 / 4) (1 / 2) (ModularGroup.S • z)) = N va (af 1 (1 / 2) z) := by
    refine mob va va 1 (-1) 2 (-1) (by norm_num) (by decide) ?_
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [af_coe _ q4, af_coe _ one_pos, S_coe]; push_cast; field_simp; ring
  unfold a2 ah; rw [N_smul, h, h2]

lemma a3_S (z : ℍ) : a3 (ModularGroup.S • z) = a1 z := by
  have h : rb ModularGroup.S vc = vc := by decide
  have h2 : N va (af (1 / 4) (3 / 4) (ModularGroup.S • z)) = N va (af (1 / 4) (1 / 4) z) := by
    refine mob va va 3 (-1) 4 (-1) (by norm_num) (by decide) ?_
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [af_coe _ q4, af_coe _ q4, S_coe]; push_cast; field_simp; ring
  unfold a3 a1; rw [N_smul, h, h2]

lemma a4_S (z : ℍ) : a4 (ModularGroup.S • z) = a0 z := by
  have h : rb ModularGroup.S va = vb := by decide
  have h2 : N vb (af 4 0 (ModularGroup.S • z)) = N va (af (1 / 4) 0 z) := by
    refine mob vb va 0 (-1) 1 0 (by norm_num) (by decide) ?_
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [af_coe _ q4, af_coe _ p4, S_coe]; push_cast; field_simp; ring
  unfold a4 a0; rw [N_smul, h, h2]

lemma ah_S (z : ℍ) : ah (ModularGroup.S • z) = a2 z := by
  have h : rb ModularGroup.S va = vb := by decide
  have h2 : N va (af 1 (1 / 2) (ModularGroup.S • z)) = N va (af (1 / 4) (1 / 2) z) := by
    refine mob va va 1 (-1) 2 (-1) (by norm_num) (by decide) ?_
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [af_coe _ q4, af_coe _ one_pos, S_coe]; push_cast; field_simp; ring
  unfold ah a2; rw [N_smul, h, h2]
noncomputable def tbl (i : Fin 7) (z : ℍ) : ℝ :=
  match i with
  | 0 => a0 z
  | 1 => a1 z
  | 2 => a2 z
  | 3 => a3 z
  | 4 => a4 z
  | 5 => ah z
  | 6 => 0

def sS (i : Fin 7) : Fin 7 :=
  match i with
  | 0 => 4
  | 1 => 3
  | 2 => 5
  | 3 => 1
  | 4 => 0
  | 5 => 2
  | 6 => 6

def sT (i : Fin 7) : Fin 7 :=
  match i with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | 4 => 4
  | 5 => 5
  | 6 => 6

lemma tbl_S (i : Fin 7) (z : ℍ) : tbl i (ModularGroup.S • z) = tbl (sS i) z := by
  match i with
  | 0 => exact a0_S z
  | 1 => exact a1_S z
  | 2 => exact a2_S z
  | 3 => exact a3_S z
  | 4 => exact a4_S z
  | 5 => exact ah_S z
  | 6 => rfl

lemma tbl_T (i : Fin 7) (z : ℍ) : tbl i (ModularGroup.T • z) = tbl (sT i) z := by
  match i with
  | 0 => exact a0_T z
  | 1 => exact a1_T z
  | 2 => exact a2_T z
  | 3 => exact a3_T z
  | 4 => exact a4_T z
  | 5 => exact ah_T z
  | 6 => rfl

def ix (r : ZMod 4 × ZMod 4) : Fin 7 :=
  if r = (0, 1) ∨ r = (0, 3) then 4 else
  if r = (2, 1) ∨ r = (2, 3) then 5 else
  if r = (1, 0) ∨ r = (3, 0) then 0 else
  if r = (1, 1) ∨ r = (3, 3) then 1 else
  if r = (1, 2) ∨ r = (3, 2) then 2 else
  if r = (1, 3) ∨ r = (3, 1) then 3 else 6
def rc (g : SL(2, ℤ)) (v : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (v.1 * (g 0 0 : ℤ) + v.2 * (g 1 0 : ℤ), v.1 * (g 0 1 : ℤ) + v.2 * (g 1 1 : ℤ))

lemma rc_mul (g h : SL(2, ℤ)) (v : ZMod 4 × ZMod 4) : rc h (rc g v) = rc (g * h) v := by
  unfold rc
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> ring

lemma rc_one (v : ZMod 4 × ZMod 4) : rc 1 v = v := by
  unfold rc; simp

lemma ix_S (v : ZMod 4 × ZMod 4) : sS (ix v) = ix (rc ModularGroup.S v) := by
  have e0 : ModularGroup.S 0 0 = 0 := rfl
  have e1 : ModularGroup.S 0 1 = -1 := rfl
  have e2 : ModularGroup.S 1 0 = 1 := rfl
  have e3 : ModularGroup.S 1 1 = 0 := rfl
  have : rc ModularGroup.S v = (v.2, -v.1) := by
    unfold rc
    rw [e0, e1, e2, e3]; simp
  rw [this]
  revert v; decide

lemma ix_T (v : ZMod 4 × ZMod 4) : sT (ix v) = ix (rc ModularGroup.T v) := by
  have e0 : ModularGroup.T 0 0 = 1 := rfl
  have e1 : ModularGroup.T 0 1 = 1 := rfl
  have e2 : ModularGroup.T 1 0 = 0 := rfl
  have e3 : ModularGroup.T 1 1 = 1 := rfl
  have : rc ModularGroup.T v = (v.1, v.1 + v.2) := by
    unfold rc
    rw [e0, e1, e2, e3]; simp
  rw [this]
  revert v; decide

noncomputable def Fx (r : ZMod 4 × ZMod 4) (z : ℍ) : ℝ := tbl (ix r) z

lemma Fx_smul (g : SL(2, ℤ)) : ∀ r z, Fx r (g • z) = Fx (rc g r) z := by
  refine gen (p := fun g => ∀ r z, Fx r (g • z) = Fx (rc g r) z) ?_ ?_ ?_ ?_ ?_ g
  · intro r z; unfold Fx; rw [tbl_S, ix_S]
  · intro r z; unfold Fx; rw [tbl_T, ix_T]
  · intro r z; rw [rc_one, one_smul]
  · intro a b ha hb r z
    rw [mul_smul, ha, hb, rc_mul]
  · intro a ha r z
    have := ha (rc a⁻¹ r) (a⁻¹ • z)
    rw [smul_inv_smul, rc_mul, inv_mul_cancel, rc_one] at this
    exact this.symm

lemma tbl_cont (i : Fin 7) : Continuous (tbl i) := by
  match i with
  | 0 => exact ((N_cont vb).mul (((N_cont va).comp (af_cont 0 q4)).pow 2)).div_const _
  | 1 => exact ((N_cont vc).mul (((N_cont va).comp (af_cont (1 / 4) q4)).pow 2)).div_const _
  | 2 => exact ((N_cont vb).mul (((N_cont va).comp (af_cont (1 / 2) q4)).pow 2)).div_const _
  | 3 => exact ((N_cont vc).mul (((N_cont va).comp (af_cont (3 / 4) q4)).pow 2)).div_const _
  | 4 => exact ((N_cont va).mul (((N_cont vb).comp (af_cont 0 p4)).pow 2)).div_const _
  | 5 => exact ((N_cont va).mul (((N_cont va).comp (af_cont (1 / 2) one_pos)).pow 2)).div_const _
  | 6 => exact continuous_const

lemma tbl_nonneg (i : Fin 7) (z : ℍ) : 0 ≤ tbl i z := by
  match i with
  | 0 => exact div_nonneg (mul_nonneg (N_nonneg _ _) (sq_nonneg _)) (by norm_num)
  | 1 => exact div_nonneg (mul_nonneg (N_nonneg _ _) (sq_nonneg _)) (by norm_num)
  | 2 => exact div_nonneg (mul_nonneg (N_nonneg _ _) (sq_nonneg _)) (by norm_num)
  | 3 => exact div_nonneg (mul_nonneg (N_nonneg _ _) (sq_nonneg _)) (by norm_num)
  | 4 => exact div_nonneg (mul_nonneg (N_nonneg _ _) (sq_nonneg _)) (by norm_num)
  | 5 => exact div_nonneg (mul_nonneg (N_nonneg _ _) (sq_nonneg _)) (by norm_num)
  | 6 => exact le_rfl

lemma Fx_cont (r : ZMod 4 × ZMod 4) : Continuous (Fx r) := tbl_cont _

lemma Fx_nonneg (r : ZMod 4 × ZMod 4) (z : ℍ) : 0 ≤ Fx r z := tbl_nonneg _ _


end T255

/-! ## The two-variable Jacobi transformation and the cusp series -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups


noncomputable def qz (z : ℍ) : ℂ := Complex.exp (2 * Real.pi * I * z)

lemma qz_norm (z : ℍ) : ‖qz z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  unfold qz
  rw [Complex.norm_exp]
  congr 1; simp

lemma qz_lt (z : ℍ) : ‖qz z‖ < 1 := by
  rw [qz_norm, Real.exp_lt_one_iff]
  have := z.im_pos
  exact neg_neg_of_pos (by positivity)

def tri (j : ℕ) : ℕ := j * (j+1)/2
def sqi (a : ℤ) : ℕ := 2 * a.natAbs ^ 2
def sgn (a : ℤ) : ℤ := (-1) ^ (a.natAbs ^ 2)

noncomputable def pa (q : ℂ) : ℂ := ∑' j, q ^ tri j
noncomputable def pb (q : ℂ) : ℂ := ∑' a, (sgn a : ℂ) * q ^ sqi a

lemma tri2 (j : ℕ) : 2 * tri j = j * (j+1) := by
  unfold tri
  have h : 2 ∣ j * (j+1) := by
    rcases Nat.even_or_odd j with ⟨k, h⟩ | ⟨k,h⟩
    · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨k+1, by omega⟩ _
  exact Nat.mul_div_cancel' h

lemma tri_ge (j : ℕ) : j ≤ tri j := by
  have := tri2 j
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) j]

lemma sqi_ge (a : ℤ) : a.natAbs ≤ sqi a := by
  unfold sqi
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) a.natAbs]

lemma pa_sum {q : ℂ} (h : ‖q‖ < 1) : HasSum (fun j : ℕ => q ^ tri j) (pa q) := by
  refine Summable.hasSum (Summable.of_norm_bounded (g := fun n => ‖q‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) h) fun n => ?_)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) h.le (tri_ge _)

lemma pb_sum {q : ℂ} (h : ‖q‖ < 1) : HasSum (fun a : ℤ => (sgn a : ℂ) * q ^ sqi a) (pb q) := by
  have s := summable_geometric_of_lt_one (norm_nonneg q) h
  have t : Summable fun a : ℤ => ‖q‖ ^ a.natAbs := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · simpa using s
    · have e : ∀ n : ℕ, (-(↑n + 1) : ℤ).natAbs = n + 1 := fun n => by omega
      simp_rw [e]
      exact (summable_nat_add_iff 1).2 s
  refine Summable.hasSum (Summable.of_norm_bounded t fun a => ?_)
  simp only [sgn, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) h.le (sqi_ge _)

/-- The shift by one introduces the sign (-1)^(n²). -/
lemma theta_half (z : ℍ) : jacobiTheta (ModularGroup.T • z : ℍ) = jacobiTheta₂ (1 / 2) z := by
  unfold jacobiTheta jacobiTheta₂
  apply tsum_congr
  intro n
  rw [T_coe]
  unfold jacobiTheta₂_term
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  have h : ∃ m : ℤ, n ^ 2 = n + 2 * m := by
    rcases Int.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
    · exact ⟨k * (2*k-1), by rw [h]; ring⟩
    · exact ⟨k * (2*k+1), by rw [h]; ring⟩
  obtain ⟨m,hm⟩ := h
  refine ⟨m, ?_⟩
  have hh : (n : ℂ) ^ 2 = n + 2 * m := by exact_mod_cast hm
  linear_combination (Real.pi * I) * hh

lemma theta_half_b (z : ℍ) :
    jacobiTheta (ModularGroup.T • af 4 0 z : ℍ) = pb (qz z) := by
  unfold jacobiTheta pb
  apply tsum_congr
  intro n
  rw [T_coe, af_coe _ p4]
  unfold sqi sgn qz
  push_cast
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hh : (n.natAbs : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
    have hh := congrArg (fun x : ℤ => (x : ℂ)) (Int.natAbs_sq n)
    simpa only [Int.cast_natCast, Int.cast_pow, Nat.cast_pow] using hh
  push_cast
  rw [hh]
  ring

lemma theta_half_a (z : ℍ) :
   jacobiTheta (ModularGroup.T • ModularGroup.S • z : ℍ) =
    (-I * (z : ℂ)) ^ (1 / 2 : ℂ) *
      (Complex.exp (Real.pi * I * z / 4) * (2 * pa (qz z))) := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h1 : (-I * (z : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz)
  have hA : jacobiTheta₂ ((z : ℂ) / 2) z = 2 * pa (qz z) := by
    have h := (hasSum_jacobiTheta₂_term ((z : ℂ) / 2) z.im_pos).nat_add_neg_add_one
    apply HasSum.unique h
    refine ((pa_sum (qz_lt z)).mul_left 2).congr_fun fun j => ?_
    unfold jacobiTheta₂_term qz
    have hj : 2 * (tri j : ℂ) = (j : ℂ) * (j+1) := by exact_mod_cast tri2 j
    rw [← Complex.exp_nat_mul, two_mul (Complex.exp _)]
    push_cast
    congr 2 <;> linear_combination -(Real.pi * I * (z : ℂ)) * hj
  rw [theta_half, S_coe, ← hA]
  rw [jacobiTheta₂_functional_equation ((z : ℂ) / 2) z,
    show ((z : ℂ) / 2) / z = 1 / 2 by field_simp,
    show -↑Real.pi * I * ((z : ℂ) / 2) ^ 2 / z = -(Real.pi * I * z / 4) by field_simp; ring,
    Complex.exp_neg]
  have hne := Complex.exp_ne_zero (Real.pi * I * (z : ℂ) / 4)
  field_simp

lemma N_b (z : ℍ) : N vb (af 4 0 z) = 2 * Real.sqrt z.im * ‖pb (qz z)‖ ^ 2 := by
  unfold N vb
  rw [Uf10, U, theta_half_b, ModularGroup.im_T_smul, af_im _ p4]
  exact Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity) |>.2 (by
    have h := Real.sq_sqrt z.im_pos.le
    nlinarith [congrArg (fun x => (4:ℝ) * x * ‖pb (qz z)‖ ^ 4) h])

lemma N_a (z : ℍ) : N va z =
    4 * Real.sqrt z.im * Real.exp (-(Real.pi * z.im / 2)) * ‖pa (qz z)‖ ^ 2 := by
  have hz := z.im_pos
  unfold N va
  rw [Uf01, U, theta_half_a, ModularGroup.im_T_smul,
      ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  have h2 : ‖(-I * (z : ℂ)) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖(z : ℂ)‖ ^ 2 := by
    have h3 : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * (z : ℂ) := by
      rw [← Complex.cpow_mul_nat]
      norm_num
    calc _ = ‖((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2‖ ^ 2 := by rw [norm_pow]; ring
      _ = _ := by rw [h3]; simp
  have h4 : ‖Complex.exp (Real.pi * I * (z : ℂ) / 4)‖ =
      Real.exp (-(Real.pi * z.im / 4)) := by
    rw [Complex.norm_exp]; congr 1; simp [div_eq_mul_inv]
  have h5 : Real.exp (-(Real.pi * z.im / 4)) ^ 4 = Real.exp (-(Real.pi * z.im / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e0 : ModularGroup.S 1 0 = 1 := rfl
  have e1 : ModularGroup.S 1 1 = 0 := rfl
  rw [e0,e1]
  simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero, Complex.normSq_eq_norm_sq,
    norm_mul, h4, mul_pow, h2, h5]
  have hne : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.ne_zero
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h := Real.sq_sqrt hz.le
  rw [← sq, mul_pow, mul_pow, mul_pow, h]
  field_simp
  ring


end T255

/-! ## Evaluation at the three cusps -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups


/-- Cusp series for ∞, 0, 1/2 respectively. -/
noncomputable def h0 (q : ℂ) : ℂ := pa q * pb q ^ 2
noncomputable def h1 (q : ℂ) : ℂ := pb q * pa q ^ 2
noncomputable def h2 (q : ℂ) : ℂ := pa q * pa (-q) ^ 2
noncomputable def bb0 (z : ℍ) : ℝ := N vb (af 4 0 z) * N va z ^ 2 / 16

lemma a4_eq (z : ℍ) :
    a4 z = z.im * Real.sqrt z.im * Real.exp (-(Real.pi * z.im / 2)) * ‖h0 (qz z)‖ ^ 2 := by
  unfold a4 h0
  rw [N_a, N_b, norm_mul, norm_pow]
  have h := Real.sq_sqrt z.im_pos.le
  rw [mul_pow, mul_pow, h]; ring

lemma bb0_eq (z : ℍ) :
    bb0 z = 2 * (z.im * Real.sqrt z.im) * Real.exp (-(Real.pi * z.im)) * ‖h1 (qz z)‖ ^ 2 := by
  unfold bb0 h1
  rw [N_b, N_a, norm_mul, norm_pow]
  have h := Real.sq_sqrt z.im_pos.le
  rw [mul_pow, mul_pow, mul_pow, h, ← Real.exp_nat_mul]
  rw [show ↑(2 : ℕ) * -(Real.pi * z.im / 2) = -(Real.pi * z.im) by push_cast; ring]
  ring

lemma ah_eq (z : ℍ) :
    ah z = 4 * (z.im * Real.sqrt z.im) * Real.exp (-(3 * Real.pi * z.im / 2)) * ‖h2 (qz z)‖ ^ 2 := by
  unfold ah h2
  have hq : qz (af 1 (1/2) z) = - qz z := by
    unfold qz
    rw [af_coe _ one_pos]
    rw [show 2 * ↑Real.pi * I * ((↑(1:ℝ) : ℂ) * z + (↑(1/2 : ℝ) : ℂ)) =
      ↑Real.pi * I + 2 * ↑Real.pi * I * z by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [N_a, N_a, hq, af_im _ one_pos, one_mul, norm_mul, norm_pow]
  have h := Real.sq_sqrt z.im_pos.le
  have h3 : Real.exp (-(3 * Real.pi * z.im / 2)) = Real.exp (-(Real.pi * z.im / 2)) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, mul_pow, mul_pow, h, h3]; ring

lemma a0_eq (z : ℍ) : a0 z = bb0 (af (1 / 4) 0 z) := by
  unfold a0 bb0
  have h : N vb (af 4 0 (af (1 / 4) 0 z)) = N vb z := by
    refine mob vb vb 1 0 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ p4, af_coe _ q4]; push_cast; ring
  rw [h]

lemma a1_eq (z : ℍ) : a1 z = bb0 (af (1 / 4) (1 / 4) z) := by
  unfold a1 bb0
  have h : N vb (af 4 0 (af (1 / 4) (1 / 4) z)) = N vc z := by
    refine mob vb vc 1 1 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ p4, af_coe _ q4]; push_cast; ring
  rw [h]

lemma a2_eq (z : ℍ) : a2 z = bb0 (af (1 / 4) (1 / 2) z) := by
  unfold a2 bb0
  have h : N vb (af 4 0 (af (1 / 4) (1 / 2) z)) = N vb z := by
    refine mob vb vb 1 2 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ p4, af_coe _ q4]; push_cast; ring
  rw [h]

lemma a3_eq (z : ℍ) : a3 z = bb0 (af (1 / 4) (3 / 4) z) := by
  unfold a3 bb0
  have h : N vb (af 4 0 (af (1 / 4) (3 / 4) z)) = N vc z := by
    refine mob vb vc 1 3 0 1 (by norm_num) (by decide) ?_
    rw [af_coe _ p4, af_coe _ q4]; push_cast; ring
  rw [h]

lemma y_bd {y : ℝ} (hy : 0 < y) (b : ℝ) (hb : Real.pi * y / 2 ≤ b) :
    y * Real.sqrt y * Real.exp (-b) ≤ 6 := by
  have hpi := Real.pi_gt_three
  have he : y + 1 ≤ 2 * Real.exp (b/2) := by
    nlinarith [Real.add_one_le_exp (b/2)]
  have hs : Real.sqrt y ≤ y + 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos b)]
  have hh : Real.exp b = Real.exp (b / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hh]
  calc
    _ ≤ (2 * Real.exp (b/2)) * (2 * Real.exp (b/2)) := by gcongr <;> linarith
    _ ≤ _ := by nlinarith [sq_nonneg (Real.exp (b/2))]


end T255

/-! ## A uniform bound on the trace -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups


lemma p_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℍ, 1 / 5 ≤ z.im →
    ‖pa (qz z)‖ ≤ K ∧ ‖pa (-qz z)‖ ≤ K ∧ ‖pb (qz z)‖ ≤ K := by
  set r := Real.exp (-(2 * Real.pi * (1/5))) with hr
  have h0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  have sum := summable_geometric_of_lt_one h0 h1
  have sum' : Summable fun a : ℤ => r ^ a.natAbs := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · simpa using sum
    · have e : ∀ n : ℕ, (-(↑n + 1) : ℤ).natAbs = n + 1 := fun n => by omega
      simp_rw [e]
      exact (summable_nat_add_iff 1).2 sum
  let u := ∑' n : ℕ, r ^ n
  let v := ∑' a : ℤ, r ^ a.natAbs
  have hu : 0 ≤ u := tsum_nonneg fun _ => by positivity
  have hv : 0 ≤ v := tsum_nonneg fun _ => by positivity
  refine ⟨u+v, by positivity, fun z hz => ?_⟩
  have hq : ‖qz z‖ ≤ r := by
    rw [qz_norm, hr, Real.exp_le_exp]
    gcongr
  have aux : ∀ q : ℂ, ‖q‖ ≤ r → ‖pa q‖ ≤ u + v := by
    intro q h
    apply le_add_of_le_of_nonneg _ hv
    have hs := (pa_sum (h.trans_lt h1)).summable
    refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum ?_ sum)
    intro n
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg q) h (tri n)).trans ?_
    exact pow_le_pow_of_le_one h0 h1.le (tri_ge n)
  refine ⟨aux _ hq, aux _ (by rw [norm_neg]; exact hq), ?_⟩
  apply le_add_of_nonneg_of_le hu
  have hs := (pb_sum (hq.trans_lt h1)).summable
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum ?_ sum')
  intro a
  simp only [sgn, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) hq (sqi a)).trans ?_
  exact pow_le_pow_of_le_one h0 h1.le (sqi_ge a)

lemma tbl_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 7) (z : ℍ), 4/5 ≤ z.im → tbl i z ≤ M := by
  obtain ⟨K,hK,h⟩ := p_bd
  refine ⟨24 * (K * K ^ 2) ^ 2, by positivity, fun i z hz => ?_⟩
  have y := z.im_pos
  have pi := Real.pi_pos
  have hbb : ∀ w : ℍ, 1/5 ≤ w.im → bb0 w ≤ 24 * (K * K ^ 2) ^ 2 := by
    intro w hw
    obtain ⟨ha,-,hb⟩ := h w hw
    rw [bb0_eq, mul_assoc 2, h1, norm_mul, norm_pow]
    have hy : w.im * Real.sqrt w.im * Real.exp (-(Real.pi * w.im)) ≤ 12 :=
      (y_bd w.im_pos _ (by have := w.im_pos; nlinarith)).trans (by norm_num)
    rw [show (24:ℝ) = 2 * 12 by norm_num]
    gcongr
  obtain ⟨ha,ha',hb⟩ := h z (by linarith)
  match i with
  | 0 =>
    change a0 _ ≤ _
    rw [a0_eq]
    exact hbb _ (by rw [af_im _ q4]; linarith)
  | 1 =>
    change a1 _ ≤ _
    rw [a1_eq]
    exact hbb _ (by rw [af_im _ q4]; linarith)
  | 2 =>
    change a2 _ ≤ _
    rw [a2_eq]
    exact hbb _ (by rw [af_im _ q4]; linarith)
  | 3 =>
    change a3 _ ≤ _
    rw [a3_eq]
    exact hbb _ (by rw [af_im _ q4]; linarith)
  | 4 =>
    change a4 _ ≤ _
    rw [a4_eq, h0, norm_mul, norm_pow]
    have hy : z.im * Real.sqrt z.im * Real.exp (-(Real.pi * z.im / 2)) ≤ 24 :=
      (y_bd y _ le_rfl).trans (by norm_num)
    gcongr
  | 5 =>
    change ah _ ≤ _
    rw [ah_eq, mul_assoc 4, h2, norm_mul, norm_pow]
    have hy := y_bd y (3 * Real.pi * z.im / 2) (by nlinarith)
    rw [show (24:ℝ) = 4 * 6 by norm_num]
    gcongr
  | 6 =>
    change (0 : ℝ) ≤ _
    positivity

lemma Fx_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ r z, Fx r z ≤ M := by
  obtain ⟨M,h0,h⟩ := tbl_bd
  refine ⟨M,h0,fun r z => ?_⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  have hx : Fx (rc g⁻¹ r) (g • z) = Fx r z := by rw [Fx_smul, rc_mul, inv_mul_cancel, rc_one]
  rw [← hx]
  exact h _ _ (fd_im hg)


end T255

/-! ## The low horocycle limit and Gaussian unfolding -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

noncomputable def F (z : ℍ) : ℝ := Fx (0, 1) z

lemma F_dat : ∃ M₀, Dat F M₀ := by
  obtain ⟨M, _, hM⟩ := Fx_bd
  refine ⟨M, Fx_cont _, Fx_nonneg _, hM _, ?_⟩
  intro g hg z
  unfold F
  rw [Fx_smul]
  have h10 : ((g 1 0 : ℤ) : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 hg
  have hd := congrArg (fun x : ℤ => (x : ZMod 4)) (det' g)
  push_cast at hd
  rw [h10, mul_zero, sub_zero] at hd
  have key : ∀ a d : ZMod 4, a * d = 1 → ix ((0 : ZMod 4), d) = ix (0, 1) := by decide
  have hr : rc g (0, 1) = (0, ((g 1 1 : ℤ) : ZMod 4)) := by
    unfold rc
    rw [h10]; simp
  unfold Fx
  rw [hr, key _ _ hd]

noncomputable def G (z : ℍ) : ℝ := 1 / 2 * ∑ r, Fx r z

def rcEquiv (g : SL(2, ℤ)) : ZMod 4 × ZMod 4 ≃ ZMod 4 × ZMod 4 where
  toFun := rc g
  invFun := rc g⁻¹
  left_inv p := by rw [rc_mul, mul_inv_cancel, rc_one]
  right_inv p := by rw [rc_mul, inv_mul_cancel, rc_one]

lemma G_smul (g : SL(2, ℤ)) (z : ℍ) : G (g • z) = G z := by
  unfold G
  simp_rw [Fx_smul]
  congr 1
  exact (rcEquiv g).sum_comp (fun r => Fx r z)

lemma G_dat : ∃ M₀, Dat G M₀ := by
  obtain ⟨M, hM0, hM⟩ := Fx_bd
  refine ⟨1 / 2 * ∑ _r : ZMod 4 × ZMod 4, M, ?_, ?_, ?_, fun g _ z => G_smul g z⟩
  · exact continuous_const.mul (continuous_finsetSum _ fun r _ => Fx_cont r)
  · exact fun z => mul_nonneg (by norm_num) (sum_nonneg fun r _ => Fx_nonneg r z)
  · exact fun z => mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hM r z) (by norm_num)

lemma ex_mat (v u : ZMod 4) (h : ix (-u, v) ≠ 6) : ∃ g : SL(2, ℤ), ((g 0 0 : ℤ) : ZMod 4) = v ∧
    ((g 1 0 : ℤ) : ZMod 4) = u := by
  have key : ∀ v u : ZMod 4, ix (-u, v) ≠ 6 → ∃ a b c d : Fin 8, (a.val * d.val = b.val * c.val + 1) ∧
      ((a.val : ℕ) : ZMod 4) = v ∧ ((c.val : ℕ) : ZMod 4) = u := by decide +kernel
  obtain ⟨a, b, c, d, h1, h2, h3⟩ := key v u h
  refine ⟨⟨!![(a.val : ℤ), (b.val : ℤ); (c.val : ℤ), (d.val : ℤ)], ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have : (a.val : ℤ) * d.val = b.val * c.val + 1 := by exact_mod_cast h1
    linarith
  · rw [← h2]; simp
  · rw [← h3]; simp

lemma non_mat : ∀ v u : ZMod 4, ix (-u, v) = 6 → 2 * v = 0 ∧ 2 * u = 0 := by decide

noncomputable def Xi (H : ℍ → ℝ) (s q : ℝ) : ℝ :=
  ∫ t in (-2 : ℝ)..2, H (pt s q t) / E (pt s q t) * w (1 / (t ^ 2 + q ^ 2))

lemma F_inv (g : SL(2, ℤ)) (z : ℍ) :
    F (g⁻¹ • z) = Fx (-((g 1 0 : ℤ) : ZMod 4), ((g 0 0 : ℤ) : ZMod 4)) z := by
  unfold F
  rw [Fx_smul]
  have : rc g⁻¹ (0, 1) = (-((g 1 0 : ℤ) : ZMod 4), ((g 0 0 : ℤ) : ZMod 4)) := by
    unfold rc
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp
  rw [this]

lemma Φ_F (v u : ZMod 4) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    Φ (fun z => F z / E z) v u s q = Xi (Fx (-u, v)) s q := by
  obtain ⟨M, hM⟩ := F_dat
  by_cases h : ix (-u, v) = 6
  · obtain ⟨h1, h2⟩ := non_mat v u h
    rw [Φ_prim v u h1 h2]
    unfold Xi Fx
    rw [h]
    have : ∀ z, tbl 6 z = 0 := fun z => rfl
    simp [this]
  · obtain ⟨g, rfl, rfl⟩ := ex_mat v u h
    rw [Φ_eq hM.div g s hq]
    unfold Ψ Xi
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [E_smul, F_inv]

lemma Φ_G (v u : ZMod 4) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    Φ (fun z => G z / E z) v u s q = if ix (-u, v) = 6 then 0 else Xi G s q := by
  obtain ⟨M, hM⟩ := G_dat
  split_ifs with h
  · obtain ⟨h1, h2⟩ := non_mat v u h
    rw [Φ_prim v u h1 h2]
  · obtain ⟨g, rfl, rfl⟩ := ex_mat v u h
    rw [Φ_eq hM.div g s hq]
    unfold Ψ Xi
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [E_smul, G_smul]

lemma Xi_integrable (H : ℍ → ℝ) (hH : Continuous H) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    IntervalIntegrable (fun t => H (pt s q t) / E (pt s q t) * w (1 / (t ^ 2 + q ^ 2))) volume (-2) 2 := by
  refine Continuous.intervalIntegrable ?_ _ _
  have h1 : Continuous fun t => H (pt s q t) := hH.comp (pt_cont_t hq)
  have h2 : Continuous fun t => E (pt s q t) := E_cont.comp (pt_cont_t hq)
  refine (h1.div h2 fun t => (zero_lt_one.trans_le (one_le_E _)).ne').mul (w_cont.comp ?_)
  exact continuous_const.div (by fun_prop) fun t => by positivity

lemma sum_Xi (s : ℝ) {q : ℝ} (hq : 0 < q) : ∑ r, Xi (Fx r) s q = 2 * Xi G s q := by
  unfold Xi
  rw [← intervalIntegral.integral_finsetSum fun r _ => Xi_integrable _ (Fx_cont r) s hq,
    ← intervalIntegral.integral_const_mul]
  congr 1; ext t
  unfold G
  rw [← sum_mul, ← sum_div]
  ring

/-- additivity of I2 -/
lemma I2_sum {Φ' : ZMod 4 → ZMod 4 → ℝ → ℝ → ℝ} {B : ℝ} (h : Good Φ' B) (Θ : ℝ → ℝ → ℝ)
    (hΘ : ∀ s q, 0 < q → ∑ v, ∑ u, Φ' v u s q = Θ s q) : ∑ v, ∑ u, I2 (Φ' v u) = I2 Θ := by
  have fs : ∀ v u q, 0 < q → Continuous fun s => Φ' v u s q := by
    intro v u q hq
    rw [continuous_iff_continuousAt]
    intro s
    exact ContinuousAt.comp (f := fun s : ℝ => (s, q)) (g := fun p : ℝ × ℝ => Φ' v u p.1 p.2)
      (h.ct v u s q hq) (by fun_prop)
  have Jct : ∀ v u q, 0 < q → ContinuousAt (fun q => ∫ s in (0 : ℝ)..4, Φ' v u s q) q := by
    intro v u q hq
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [eventually_gt_nhds hq] with q hq
      exact (fs v u q hq).aestronglyMeasurable
    · exact Eventually.of_forall fun q => ae_of_all _ fun s _ => h.bd v u s q
    · refine ae_of_all _ fun s _ => ?_
      exact ContinuousAt.comp (f := fun q : ℝ => (s, q)) (g := fun p : ℝ × ℝ => Φ' v u p.1 p.2)
        (h.ct v u s q hq) (by fun_prop)
  have hJint : ∀ v u, IntervalIntegrable (fun q => ∫ s in (0 : ℝ)..4, Φ' v u s q) volume 0 3 := by
    intro v u
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine IntegrableOn.of_bound (by simp) ?_ (B * 4) ?_
    · refine ContinuousOn.aestronglyMeasurable (fun q hq => (Jct v u q hq.1).continuousWithinAt) measurableSet_Ioc
    · refine ae_of_all _ fun q => ?_
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 4) (C := B)
        (f := fun s => Φ' v u s q) fun s _ => h.bd v u s q
      simpa using this
  unfold I2
  have e1 : ∀ v, ∑ u, ∫ q in (0 : ℝ)..3, ∫ s in (0 : ℝ)..4, Φ' v u s q =
      ∫ q in (0 : ℝ)..3, ∑ u, ∫ s in (0 : ℝ)..4, Φ' v u s q := by
    intro v
    rw [intervalIntegral.integral_finsetSum fun u _ => hJint v u]
  simp_rw [e1]
  rw [← intervalIntegral.integral_finsetSum fun v _ => ?_]
  · rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
    have e2 : ∀ v, ∑ u, ∫ s in (0 : ℝ)..4, Φ' v u s q = ∫ s in (0 : ℝ)..4, ∑ u, Φ' v u s q := by
      intro v
      rw [intervalIntegral.integral_finsetSum fun u _ => (fs v u q hq.1).intervalIntegrable _ _]
    simp_rw [e2]
    rw [← intervalIntegral.integral_finsetSum fun v _ =>
      (continuous_finsetSum _ fun u _ => fs v u q hq.1).intervalIntegrable _ _]
    congr 1; ext s
    exact hΘ s q hq.1
  · have := IntervalIntegrable.sum (Finset.univ : Finset (ZMod 4))
      (f := fun u q => ∫ s in (0 : ℝ)..4, Φ' v u s q) fun u _ => hJint v u
    have e : (fun q => ∑ u, ∫ s in (0 : ℝ)..4, Φ' v u s q) =
        ∑ u, fun q => ∫ s in (0 : ℝ)..4, Φ' v u s q := by
      funext q; rw [Finset.sum_apply]
    rw [e]
    exact this

/-- the limits for `F` and its trace `G` -/
theorem lims : ∃ l : ℝ, Tendsto (fun y : ℝ => ∫ x in (0 : ℝ)..1, F (zz x y)) (𝓝[>] 0) (𝓝 l) ∧
    Tendsto (fun y : ℝ => ∫ x in (0 : ℝ)..1, G (zz x y)) (𝓝[>] 0) (𝓝 (6 * l)) := by
  obtain ⟨M, hM⟩ := F_dat
  obtain ⟨M', hM'⟩ := G_dat
  have h1 := equi hM
  have h2 := equi hM'
  have s1 : ∑ v, ∑ u, I2 (Φ (fun z => F z / E z) v u) = I2 (fun s q => 2 * Xi G s q) := by
    refine I2_sum (Φ_good hM.div) _ fun s q hq => ?_
    simp_rw [Φ_F _ _ s hq]
    rw [← sum_Xi s hq, Fintype.sum_prod_type, Finset.sum_comm]
    exact Equiv.sum_comp (Equiv.neg (ZMod 4)) (fun c => ∑ d, Xi (Fx (c, d)) s q)
  have s2 : ∑ v, ∑ u, I2 (Φ (fun z => G z / E z) v u) = I2 (fun s q => 12 * Xi G s q) := by
    refine I2_sum (Φ_good hM'.div) _ fun s q hq => ?_
    simp_rw [Φ_G _ _ s hq]
    have : ∀ v u : ZMod 4, (if ix (-u, v) = 6 then (0 : ℝ) else Xi G s q) =
        (((if ix (-u, v) = 6 then 0 else 1 : ℕ)) : ℝ) * Xi G s q := by
      intro v u; split_ifs <;> simp
    simp_rw [this, ← sum_mul]
    have h12 : ∑ v : ZMod 4, ∑ u : ZMod 4, (if ix (-u, v) = 6 then 0 else 1 : ℕ) = 12 := by decide
    congr 1
    exact_mod_cast h12
  have c1 : ∀ c : ℝ, I2 (fun s q => c * Xi G s q) = c * I2 (Xi G) := by
    intro c
    unfold I2
    simp_rw [intervalIntegral.integral_const_mul]
  rw [s1, c1] at h1
  rw [s2, c1] at h2
  refine ⟨_, h1, ?_⟩
  convert h2 using 2
  ring

end T255

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups ENNReal

lemma sl_gl (g : SL(2, ℤ)) (z : ℍ) : g • z = (Matrix.SpecialLinearGroup.mapGL ℝ g) • z := rfl

lemma smul_lint (f : ℍ → ℝ≥0∞) (g : SL(2, ℤ)) : ∫⁻ z : ℍ, f (g • z) = ∫⁻ z : ℍ, f z := by
  simp_rw [sl_gl]
  have hm : MeasurePreserving (fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ g) • z) volume volume := by
    refine ⟨?_, ?_⟩
    · exact (smul_cont g).measurable
    · exact MeasureTheory.map_smul (μ := (volume : Measure ℍ)) (Matrix.SpecialLinearGroup.mapGL ℝ g)
  have he : MeasurableEmbedding (fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ g) • z) := by
    let e : ℍ ≃ₜ ℍ := ⟨⟨fun z => g • z, fun z => g⁻¹ • z, fun z => inv_smul_smul g z,
      fun z => smul_inv_smul g z⟩, smul_cont g, smul_cont g⁻¹⟩
    exact e.measurableEmbedding
  exact hm.lintegral_comp_emb he f

def Str (k : ℤ) : Set ℍ := {z | (k : ℝ) ≤ z.re ∧ z.re < k + 1}

lemma Str_meas (k : ℤ) : MeasurableSet (Str k) := by
  have h : Measurable fun z : ℍ => z.re := UpperHalfPlane.continuous_re.measurable
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

lemma Str_shift (k : ℤ) (z : ℍ) : (ModularGroup.T ^ k) • z ∈ Str k ↔ z ∈ Str 0 := by
  unfold Str
  simp only [Set.mem_setOf_eq, ModularGroup.re_T_zpow_smul]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> push_cast <;> linarith
  · rintro ⟨h1, h2⟩
    push_cast at h1 h2
    constructor <;> linarith

lemma periodize (f : ℍ → ℝ≥0∞) :
    ∑' k : ℤ, ∫⁻ z in Str 0, f ((ModularGroup.T ^ k) • z) = ∫⁻ z : ℍ, f z := by
  have e1 : ∀ k : ℤ, ∫⁻ z in Str 0, f ((ModularGroup.T ^ k) • z) = ∫⁻ z in Str k, f z := by
    intro k
    rw [← lintegral_indicator (Str_meas k), ← lintegral_indicator (Str_meas 0),
      ← smul_lint ((Str k).indicator f) (ModularGroup.T ^ k)]
    congr 1; ext z
    by_cases hz : z ∈ Str 0
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((Str_shift k z).2 hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz ((Str_shift k z).1 h))]
  simp_rw [e1]
  rw [← lintegral_iUnion Str_meas]
  · have : (⋃ k, Str k) = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⌊z.re⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
    rw [this, setLIntegral_univ]
  · intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
    apply hjk
    have a : (j : ℝ) < k + 1 := by linarith
    have b : (k : ℝ) < j + 1 := by linarith
    have a' : j < k + 1 := by exact_mod_cast a
    have b' : k < j + 1 := by exact_mod_cast b
    omega

def Np (p : ℤ × ℤ) (z : ℍ) : ℝ := (p.1 * z.re + p.2) ^ 2 + (p.1 * z.im) ^ 2

lemma Np_meas (p : ℤ × ℤ) : Measurable (Np p) := by
  have h1 : Continuous fun z : ℍ => z.im := UpperHalfPlane.continuous_im
  have h2 : Continuous fun z : ℍ => z.re := UpperHalfPlane.continuous_re
  unfold Np
  exact Continuous.measurable (by fun_prop)

open Classical in
noncomputable def tm (v : ℝ → ℝ≥0∞) (p : ℤ × ℤ) (z : ℍ) : ℝ≥0∞ :=
  if IsCoprime p.1 p.2 then v (z.im / Np p z) else 0

lemma tm_meas {v : ℝ → ℝ≥0∞} (hv : Measurable v) (p : ℤ × ℤ) : Measurable (tm v p) := by
  unfold tm
  split_ifs
  · have h1 : Measurable fun z : ℍ => z.im := UpperHalfPlane.continuous_im.measurable
    exact hv.comp (h1.div (Np_meas p))
  · exact measurable_const

lemma tm_T (v : ℝ → ℝ≥0∞) (c r k : ℤ) (z : ℍ) : tm v (c, r + c * k) z = tm v (c, r) ((ModularGroup.T ^ k) • z) := by
  unfold tm Np
  rw [ModularGroup.im_T_zpow_smul, ModularGroup.re_T_zpow_smul]
  have : IsCoprime c (r + c * k) ↔ IsCoprime c r := IsCoprime.add_mul_left_right_iff
  simp only [this]
  congr 3
  push_cast; ring

lemma tm_neg (v : ℝ → ℝ≥0∞) (c d : ℤ) (z : ℍ) : tm v (-c, -d) z = tm v (c, d) z := by
  unfold tm Np
  simp only [IsCoprime.neg_neg_iff]
  congr 3
  push_cast; ring

section B

variable {H : ℍ → ℝ≥0∞} (hH : ∀ (g : SL(2, ℤ)) z, H (g • z) = H z) (hm : Measurable H)

noncomputable def D (H : ℍ → ℝ≥0∞) (u v : ℝ → ℝ≥0∞) (c d : ℤ) : ℝ≥0∞ :=
  ∫⁻ z in Str 0, H z * u z.im * tm v (c, d) z

noncomputable def XX (H : ℍ → ℝ≥0∞) (u v : ℝ → ℝ≥0∞) (c d : ℤ) : ℝ≥0∞ :=
  ∫⁻ z : ℍ, H z * u z.im * tm v (c, d) z

include hH

lemma D_sum (u v : ℝ → ℝ≥0∞) (c r : ℤ) : ∑' k : ℤ, D H u v c (r + c * k) = XX H u v c r := by
  unfold XX
  rw [← periodize]
  congr 1; ext k
  unfold D
  congr 1; ext z
  rw [tm_T, hH, ModularGroup.im_T_zpow_smul]

lemma XX_per (u v : ℝ → ℝ≥0∞) (c r k : ℤ) : XX H u v c (r + c * k) = XX H u v c r := by
  unfold XX
  rw [← smul_lint (fun z => H z * u z.im * tm v (c, r) z) (ModularGroup.T ^ k)]
  congr 1; ext z
  rw [tm_T, hH, ModularGroup.im_T_zpow_smul]

lemma XX_symm (u v : ℝ → ℝ≥0∞) (g : SL(2, ℤ)) : XX H u v (g 1 0) (g 1 1) = XX H v u (g 1 0) (-(g 0 0)) := by
  unfold XX
  have key : ∀ (v : ℝ → ℝ≥0∞) (g : SL(2, ℤ)) (z : ℍ), tm v (g 1 0, g 1 1) z = v (g • z).im := by
    intro v g z
    unfold tm Np
    have hc : IsCoprime (g 1 0) (g 1 1) := ⟨-g 0 1, g 0 0, by linear_combination det' g⟩
    rw [if_pos hc, im_smul']
  have e1 : ∀ z, tm u (g 1 0, -(g 0 0)) z = u (g⁻¹ • z).im := by
    intro z
    have h10 : (g⁻¹) 1 0 = -(g 1 0) := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp
    have h11 : (g⁻¹) 1 1 = g 0 0 := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp
    rw [← key u g⁻¹ z, h10, h11, ← tm_neg u (g 1 0) (-(g 0 0)), neg_neg]
  simp_rw [e1, key]
  rw [← smul_lint (fun z => H z * v z.im * u (g⁻¹ • z).im) g]
  congr 1; ext z
  rw [inv_smul_smul, hH]
  ring

lemma row_symm (u v : ℝ → ℝ≥0∞) (n : ℕ) (hn : 0 < n) :
    ∑ r ∈ (range n).filter (fun r => r.Coprime n), XX H u v n r =
      ∑ r ∈ (range n).filter (fun r => r.Coprime n), XX H v u n r := by
  have : NeZero n := ⟨hn.ne'⟩
  set i : ℕ → ℕ := fun r => ((-(r : ZMod n))⁻¹).val with hi
  have hinv : ∀ a : ℕ, a ∈ (range n).filter (fun a : ℕ => a.Coprime n) →
      i a ∈ (range n).filter (fun a : ℕ => a.Coprime n) ∧ i (i a) = a ∧
      (((i a : ℕ) : ZMod n) * a = -1) := by
    intro a ha
    rw [mem_filter, mem_range] at ha
    set u := ZMod.unitOfCoprime a ha.2 with hu
    have hua : (u : ZMod n) = a := ZMod.coe_unitOfCoprime a ha.2
    have h1 : i a = (((-u)⁻¹ : (ZMod n)ˣ) : ZMod n).val := by
      simp only [hi]
      rw [← hua, ← Units.val_neg, ZMod.inv_coe_unit]
    have h2 : ((i a : ℕ) : ZMod n) = (((-u)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
      rw [h1, ZMod.natCast_zmod_val]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, mem_filter, mem_range]
      exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime _⟩
    · have : i (i a) = ((-((i a : ℕ) : ZMod n))⁻¹).val := rfl
      rw [this, h2, ← Units.val_neg, ZMod.inv_coe_unit]
      have : (-(-u)⁻¹)⁻¹ = u := by
        simp
      rw [this, hua, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1]
    · rw [h2, ← hua, ← Units.val_mul]
      have : (-u)⁻¹ * u = -1 := by
        simp
      rw [this]; simp
  refine sum_nbij' i i (fun a ha => (hinv a ha).1) (fun a ha => (hinv a ha).1)
    (fun a ha => (hinv a ha).2.1) (fun a ha => (hinv a ha).2.1) ?_
  intro a ha
  have h3 := (hinv a ha).2.2
  -- matrix with bottom row (n, a), top left congruent to -(i a)
  have h4 : (n : ℤ) ∣ (-(i a : ℤ)) * a - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [neg_mul, h3]; ring
  obtain ⟨b, hb⟩ := h4
  let g : SL(2, ℤ) := ⟨!![(-(i a : ℤ)), b; (n : ℤ), (a : ℤ)], by
    rw [Matrix.det_fin_two_of]; linarith⟩
  have := XX_symm hH u v g
  have g10 : g 1 0 = n := rfl
  have g11 : g 1 1 = a := rfl
  have g00 : g 0 0 = -(i a : ℤ) := rfl
  rw [g10, g11, g00, neg_neg] at this
  exact this

lemma col_sum (u v : ℝ → ℝ≥0∞) (n : ℕ) (hn : 0 < n) :
    ∑' d : ℤ, D H u v n d = ∑ r ∈ (range n).filter (fun r => r.Coprime n), XX H u v n r := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← (Int.divModEquiv n).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rw [tsum_fintype]
  have e1 : ∀ r : Fin n, ∑' k : ℤ, D H u v n ((Int.divModEquiv n).symm (k, r)) =
      XX H u v n (r : ℕ) := by
    intro r
    rw [← D_sum hH]
    congr 1; ext k
    congr 1
    simp [Int.divModEquiv]
    ring
  simp_rw [e1]
  rw [← Finset.sum_range (fun r : ℕ => XX H u v n r), sum_filter]
  refine sum_congr rfl fun r _ => ?_
  split_ifs with h
  · rfl
  · unfold XX tm
    have : ¬ IsCoprime (n : ℤ) (r : ℤ) := by
      intro h'; exact h (Nat.isCoprime_iff_coprime.1 h').symm
    simp [this]

lemma D_symm (u v : ℝ → ℝ≥0∞) (c : ℤ) : ∑' d : ℤ, D H u v c d = ∑' d : ℤ, D H v u c d := by
  have hneg : ∀ (u v : ℝ → ℝ≥0∞) (n : ℕ), ∑' d : ℤ, D H u v (-(n : ℤ)) d = ∑' d : ℤ, D H u v n d := by
    intro u v n
    rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext d
    unfold D
    congr 1; ext z
    rw [Equiv.neg_apply, tm_neg]
  have hpos : ∀ n : ℕ, ∑' d : ℤ, D H u v n d = ∑' d : ℤ, D H v u n d := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · congr 1; ext d
      unfold D
      congr 1; ext z
      unfold tm Np
      by_cases hc : IsCoprime (((0 : ℕ) : ℤ)) d
      · have hd : (d : ℝ) ^ 2 = 1 := by
          rw [Nat.cast_zero, isCoprime_zero_left] at hc
          rcases Int.isUnit_iff.1 hc with rfl | rfl <;> simp
        rw [if_pos hc, if_pos hc]
        simp [hd]
        rw [mul_assoc, mul_comm (u z.im), ← mul_assoc]
      · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]
    · rw [col_sum hH u v n hn, col_sum hH v u n hn, row_symm hH u v n hn]
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · exact hpos n
  · rw [hneg, hneg, hpos]

include hm in
lemma B_symm {u v : ℝ → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ z in Str 0, H z * u z.im * ∑' p : ℤ × ℤ, tm v p z =
      ∫⁻ z in Str 0, H z * v z.im * ∑' p : ℤ × ℤ, tm u p z := by
  have him : Measurable fun z : ℍ => z.im := UpperHalfPlane.continuous_im.measurable
  have key : ∀ {u v : ℝ → ℝ≥0∞}, Measurable u → Measurable v →
      ∫⁻ z in Str 0, H z * u z.im * ∑' p : ℤ × ℤ, tm v p z = ∑' c : ℤ, ∑' d : ℤ, D H u v c d := by
    intro u v hu hv
    rw [← ENNReal.tsum_prod' (f := fun p : ℤ × ℤ => D H u v p.1 p.2)]
    unfold D
    rw [← lintegral_tsum]
    · congr 1; ext z
      rw [ENNReal.tsum_mul_left]
    · intro p
      exact ((hm.mul (hu.comp him)).mul (tm_meas hv p)).aemeasurable
  rw [key hu hv, key hv hu]
  simp_rw [D_symm hH u v]

end B

end T255

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups ENNReal

lemma gauss_sum {a : ℝ} (ha : 0 < a) : Summable fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
  have h : 0 < ((a : ℂ) * I).im := by simpa using ha
  have := (hasSum_jacobiTheta₂_term 0 h).summable.norm
  refine this.congr fun n => ?_
  unfold jacobiTheta₂_term
  rw [Complex.norm_exp, mul_zero, zero_add]
  congr 1
  have : (Real.pi * I * (n : ℂ) ^ 2 * ((a : ℂ) * I)) = ((-Real.pi * a * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (Real.pi * a * (n : ℂ) ^ 2) * Complex.I_sq
  rw [this, Complex.ofReal_re]

noncomputable def ff (x y t : ℝ) (p : ℤ × ℤ) : ℝ :=
  Real.exp (-Real.pi * t * ((p.1 * x + p.2) ^ 2 + (p.1 * y) ^ 2) / y)

noncomputable def gg (x y t : ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (((-Real.pi * (y / t) * (p.2 : ℝ) ^ 2 + -Real.pi * (t * y) * (p.1 : ℝ) ^ 2 : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * I * p.1 * p.2 * x)

section
variable {x y t : ℝ} (hy : 0 < y) (ht : 0 < t)

lemma gg_norm (p : ℤ × ℤ) : ‖gg x y t p‖ = Real.exp (-Real.pi * (t * y) * (p.1 : ℝ) ^ 2) *
    Real.exp (-Real.pi * (y / t) * (p.2 : ℝ) ^ 2) := by
  unfold gg
  rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : (2 * Real.pi * I * p.1 * p.2 * x : ℂ) = ((2 * Real.pi * p.1 * p.2 * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, mul_one, Real.exp_add, mul_comm]

include hy ht

lemma gg_sum : Summable fun p => ‖gg x y t p‖ := by
  simp_rw [gg_norm]
  exact (gauss_sum (mul_pos ht hy)).mul_of_nonneg (gauss_sum (div_pos hy ht))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

lemma ff_row (c : ℤ) : Summable (fun d : ℤ => ff x y t (c, d)) := by
  have hsq := gauss_sum (a := t / (2 * y)) (by positivity)
  have hb : Summable fun d : ℤ => Real.exp (Real.pi * t / y * (c * x) ^ 2) * Real.exp (-Real.pi * (t / (2 * y)) * (d : ℝ) ^ 2) :=
    hsq.mul_left _
  refine Summable.of_nonneg_of_le (fun d => (Real.exp_pos _).le) (fun d => ?_) hb
  unfold ff
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hpi := Real.pi_pos
  simp only
  have e : Real.pi * t / y * (c * x) ^ 2 + -Real.pi * (t / (2 * y)) * (d : ℝ) ^ 2 -
      (-Real.pi * t * ((c * x + d) ^ 2 + (c * y) ^ 2) / y) =
      Real.pi * t / y * ((2 * (c * x) + d) ^ 2 / 2 + (c * y) ^ 2) := by
    field_simp; ring
  have : 0 ≤ Real.pi * t / y * ((2 * (c * x) + d) ^ 2 / 2 + (c * y) ^ 2) := by positivity
  linarith

lemma ff_poisson (c : ℤ) : ((∑' d : ℤ, ff x y t (c, d) : ℝ) : ℂ) =
    ((Real.sqrt (y / t) : ℝ) : ℂ) * ∑' n : ℤ, gg x y t (c, n) := by
  have ha : 0 < (((t / y : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hP := Complex.tsum_exp_neg_quadratic ha (b := ((-(t / y) * (c * x) : ℝ) : ℂ))
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set K : ℂ := Complex.exp (((-Real.pi * (t / y) * (c * x) ^ 2 + -Real.pi * (t * y) * (c : ℝ) ^ 2 : ℝ) : ℂ)) with hK
  have e1 : ∀ d : ℤ, ((ff x y t (c, d) : ℝ) : ℂ) = K * Complex.exp (-Real.pi * ((t / y : ℝ) : ℂ) * (d : ℂ) ^ 2 +
      2 * Real.pi * ((-(t / y) * (c * x) : ℝ) : ℂ) * d) := by
    intro d
    unfold ff
    rw [hK, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring
  have e2 : ∀ n : ℤ, gg x y t (c, n) = K * Complex.exp (-Real.pi / ((t / y : ℝ) : ℂ) *
      ((n : ℂ) + I * ((-(t / y) * (c * x) : ℝ) : ℂ)) ^ 2) := by
    intro n
    unfold gg
    rw [hK, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    have hinv : (-(Real.pi : ℂ)) / ((t : ℂ) / y) = -Real.pi * ((y : ℂ) / t) := by field_simp
    have hrr : ((y : ℂ) / t) * ((t : ℂ) / y) = 1 := by field_simp
    rw [hinv]
    generalize (y : ℂ) / t = r1 at hrr ⊢
    generalize (t : ℂ) / y = r2 at hrr ⊢
    linear_combination (-2 * Real.pi * I * n * c * x + Real.pi * r2 * (c : ℂ) ^ 2 * (x : ℂ) ^ 2 * I ^ 2) * hrr +
      (Real.pi * r2 * (c : ℂ) ^ 2 * (x : ℂ) ^ 2) * Complex.I_sq
  rw [Complex.ofReal_tsum]
  simp_rw [e1, e2]
  rw [tsum_mul_left, tsum_mul_left, hP]
  have e3 : (1 : ℂ) / (((t / y : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (y / t) : ℝ) : ℂ) := by
    have h1 : (((t / y : ℝ)) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (t / y) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [h1, ← inv_div t y, Real.sqrt_inv]
    push_cast
    rw [one_div]
  rw [e3]
  ring

lemma ff_sum : Summable (ff x y t) := by
  refine (summable_prod_of_nonneg (f := ff x y t) (fun p => (Real.exp_pos _).le)).2 ⟨fun c => ff_row hy ht c, ?_⟩
  have hg := gg_sum (x := x) hy ht
  have hg2 : Summable fun c : ℤ => ∑' n : ℤ, ‖gg x y t (c, n)‖ := hg.prod
  refine Summable.of_nonneg_of_le (fun c => tsum_nonneg fun d => (Real.exp_pos _).le) (fun c => ?_)
    (hg2.mul_left (Real.sqrt (y / t)))
  have h1 := ff_poisson (x := x) hy ht c
  have h2 : ‖((∑' d : ℤ, ff x y t (c, d) : ℝ) : ℂ)‖ = ∑' d : ℤ, ff x y t (c, d) := by
    have hnn : 0 ≤ ∑' d : ℤ, ff x y t (c, d) := tsum_nonneg fun d => (Real.exp_pos _).le
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [← h2, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ?_) (Real.sqrt_nonneg _)
  exact hg.prod_factor c

lemma ff_total : ((∑' p, ff x y t p : ℝ) : ℂ) = ((Real.sqrt (y / t) : ℝ) : ℂ) * ∑' p, gg x y t p := by
  rw [(ff_sum hy ht).tsum_prod, Complex.ofReal_tsum]
  simp_rw [ff_poisson hy ht]
  rw [tsum_mul_left, ← (gg_sum hy ht).of_norm.tsum_prod]

lemma theta_fe : ∑' p, ff x y (1 / t) p = t * ∑' p, ff x y t p := by
  have h1 := ff_total (x := x) hy (one_div_pos.2 ht)
  have h2 := ff_total (x := x) hy ht
  have hQ : ∑' p, gg x y (1 / t) p = ∑' p, gg x y t p := by
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
    congr 1; ext p
    unfold gg
    rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    congr 2
    · congr 1
      field_simp
      ring
    · ring
  have hs : Real.sqrt (y / (1 / t)) = t * Real.sqrt (y / t) := by
    rw [show y / (1 / t) = t ^ 2 * (y / t) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  rw [hQ, hs] at h1
  have : ((∑' p, ff x y (1 / t) p : ℝ) : ℂ) = ((t * ∑' p, ff x y t p : ℝ) : ℂ) := by
    rw [h1]; push_cast; push_cast at h2; rw [h2]; ring
  exact_mod_cast this

end

/-- kernel -/
noncomputable def kp (t Y : ℝ) : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (Real.exp (-Real.pi * t * ((k : ℝ) + 1) ^ 2 / Y))

lemma kp_meas (t : ℝ) : Measurable (kp t) := by
  unfold kp
  refine Measurable.tsum fun k => ?_
  fun_prop

lemma lat_sum (f : ℤ × ℤ → ℝ≥0∞) : ∑' p, f p = f 0 +
    ∑' p : {p : ℤ × ℤ // IsCoprime p.1 p.2}, ∑' k : ℕ, f (((k : ℤ) + 1) * p.1.1, ((k : ℤ) + 1) * p.1.2) := by
  rw [← ENNReal.tsum_prod (f := fun (p : {p : ℤ × ℤ // IsCoprime p.1 p.2}) (k : ℕ) =>
    f (((k : ℤ) + 1) * p.1.1, ((k : ℤ) + 1) * p.1.2))]
  set φ : {p : ℤ × ℤ // IsCoprime p.1 p.2} × ℕ → ℤ × ℤ :=
    fun q => (((q.2 : ℤ) + 1) * q.1.1.1, ((q.2 : ℤ) + 1) * q.1.1.2) with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨⟨⟨a, b⟩, h⟩, k⟩ ⟨⟨⟨a', b'⟩, h'⟩, k'⟩ heq
    simp only [hφ, Prod.mk.injEq] at heq
    have g1 : Int.gcd (((k : ℤ) + 1) * a) (((k : ℤ) + 1) * b) = k + 1 := by
      rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 h, mul_one]; omega
    have g2 : Int.gcd (((k' : ℤ) + 1) * a') (((k' : ℤ) + 1) * b') = k' + 1 := by
      rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 h', mul_one]; omega
    rw [heq.1, heq.2, g2] at g1
    have hk : k = k' := by omega
    subst hk
    have hne : (k : ℤ) + 1 ≠ 0 := by omega
    have ha := mul_left_cancel₀ hne heq.1
    have hb := mul_left_cancel₀ hne heq.2
    subst ha; subst hb; rfl
  have hr : ∀ p : ℤ × ℤ, p ≠ 0 → p ∈ Set.range φ := by
    rintro ⟨a, b⟩ hp
    have hg : 0 < Int.gcd a b := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      exact hp (by rw [h0.1, h0.2]; rfl)
    obtain ⟨a', ha⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb⟩ := Int.gcd_dvd_right a b
    set n := Int.gcd a b with hn
    have hcop : IsCoprime a' b' := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Int.gcd ((n : ℤ) * a') ((n : ℤ) * b') = n := by rw [← ha, ← hb]
      rw [Int.gcd_mul_left, Int.natAbs_natCast] at this
      exact Nat.eq_of_mul_eq_mul_left hg (by rw [this, mul_one])
    refine ⟨(⟨(a', b'), hcop⟩, n - 1), ?_⟩
    simp only [hφ]
    have : ((n - 1 : ℕ) : ℤ) + 1 = n := by omega
    rw [this, ← ha, ← hb]
  have h0 : ∀ q, φ q ≠ 0 := by
    rintro ⟨⟨⟨a, b⟩, h⟩, k⟩ heq
    simp only [hφ, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at heq
    have hne : (k : ℤ) + 1 ≠ 0 := by omega
    have ha := (mul_eq_zero.1 heq.1).resolve_left hne
    have hb := (mul_eq_zero.1 heq.2).resolve_left hne
    rw [ha, hb] at h
    exact not_isCoprime_zero_zero h
  have e1 : ∑' p, f p = f 0 + ∑' p, if p = 0 then 0 else f p := by
    convert ENNReal.tsum_eq_add_tsum_ite (f := f) (0 : ℤ × ℤ)
  rw [e1]
  congr 1
  have : ∑' q, (fun p => if p = 0 then 0 else f p) (φ q) = ∑' p, if p = 0 then 0 else f p := by
    refine hinj.tsum_eq (f := fun p => if p = 0 then 0 else f p) ?_
    intro p hp
    refine hr p ?_
    rintro rfl
    exact hp (if_pos rfl)
  rw [← this]
  congr 1; ext q
  exact if_neg (h0 q)

lemma tm_kp (t : ℝ) (z : ℍ) : 1 + ∑' p, tm (kp t) p z =
    ENNReal.ofReal (∑' p, ff z.re z.im t p) ∨ t ≤ 0 := by
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inr ht
  left
  rw [ENNReal.ofReal_tsum_of_nonneg (f := ff z.re z.im t) (fun p => (Real.exp_pos _).le) (ff_sum z.im_pos ht),
    lat_sum (fun p => ENNReal.ofReal (ff z.re z.im t p))]
  congr 1
  · unfold ff
    simp
  · have e1 : ∑' p : ℤ × ℤ, tm (kp t) p z = ∑' p : {p : ℤ × ℤ // IsCoprime p.1 p.2}, kp t (z.im / Np p.1 z) := by
      have h2 := tsum_subtype {p : ℤ × ℤ | IsCoprime p.1 p.2} (fun p => kp t (z.im / Np p z))
      refine Eq.trans ?_ h2.symm
      congr 1; ext p
      unfold tm
      by_cases h : IsCoprime p.1 p.2
      · rw [if_pos h, Set.indicator_of_mem (show p ∈ {p : ℤ × ℤ | IsCoprime p.1 p.2} from h)]
      · rw [if_neg h, Set.indicator_of_notMem (show p ∉ {p : ℤ × ℤ | IsCoprime p.1 p.2} from h)]
    rw [e1]
    congr 1; ext p
    unfold kp
    congr 1; ext k
    congr 2
    unfold Np
    push_cast
    have := z.im_pos
    rw [div_div_eq_mul_div]
    congr 1
    ring

/-- the volume -/
noncomputable def Vol : ℝ≥0∞ := ∫⁻ z in Str 0, ENNReal.ofReal (G z / E z) * ENNReal.ofReal (w z.im)

noncomputable def Sint (t : ℝ) : ℝ≥0∞ := ∫⁻ z in Str 0, ENNReal.ofReal (G z) * kp t z.im

lemma GE_meas : Measurable fun z : ℍ => ENNReal.ofReal (G z / E z) := by
  obtain ⟨M, hM⟩ := G_dat
  exact (hM.div.ct.measurable).ennreal_ofReal

lemma Sint_eq (t : ℝ) : Sint t = ∫⁻ z in Str 0, ENNReal.ofReal (G z / E z) * ENNReal.ofReal (w z.im) *
    ∑' p, tm (kp t) p z := by
  have hw : Measurable fun x => ENNReal.ofReal (w x) := w_cont.measurable.ennreal_ofReal
  rw [B_symm (H := fun z => ENNReal.ofReal (G z / E z)) (u := fun x => ENNReal.ofReal (w x)) (v := kp t)
    (fun g z => by simp only [G_smul, E_smul]) GE_meas hw (kp_meas t)]
  unfold Sint
  congr 1; ext z
  have hE : ∑' p, tm (fun x => ENNReal.ofReal (w x)) p z = ENNReal.ofReal (E z) := by
    unfold E
    rw [ENNReal.ofReal_tsum_of_nonneg (fun p => e_nonneg p z) (e_summable z)]
    congr 1; ext p
    unfold tm e Np
    split_ifs <;> simp
  rw [hE, mul_right_comm, ← ENNReal.ofReal_mul]
  · rw [div_mul_cancel₀ _ (zero_lt_one.trans_le (one_le_E z)).ne']
  · obtain ⟨M, hM⟩ := G_dat
    exact hM.div.nn z

lemma rel {t : ℝ} (ht : 0 < t) : Vol + Sint (1 / t) = ENNReal.ofReal t * Vol + ENNReal.ofReal t * Sint t := by
  have him : Measurable fun z : ℍ => z.im := UpperHalfPlane.continuous_im.measurable
  have hw : Measurable fun z : ℍ => ENNReal.ofReal (w z.im) := (w_cont.measurable.comp him).ennreal_ofReal
  have hK : Measurable fun z : ℍ => ENNReal.ofReal (G z / E z) * ENNReal.ofReal (w z.im) := GE_meas.mul hw
  have key : ∀ s : ℝ, 0 < s → Vol + Sint s = ∫⁻ z in Str 0, ENNReal.ofReal (G z / E z) * ENNReal.ofReal (w z.im) *
      ENNReal.ofReal (∑' p, ff z.re z.im s p) := by
    intro s hs
    rw [Sint_eq]
    unfold Vol
    rw [← lintegral_add_left hK]
    congr 1; ext z
    rcases tm_kp s z with h | h
    · rw [← h, mul_add, mul_one]
    · exact absurd h (not_le.2 hs)
  rw [key _ (one_div_pos.2 ht), ← mul_add, key _ ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext z
  rw [theta_fe z.im_pos ht, ENNReal.ofReal_mul ht.le]
  ring

/-- the strip integral in coordinates -/
lemma strip_int (φ : ℍ → ℝ≥0∞) (hφ : Measurable φ) : ∫⁻ z in Str 0, φ z =
    ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ico (0 : ℝ) 1, φ (zz x y) * ENNReal.ofReal (1 / y ^ 2) := by
  have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (.range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  rw [← lintegral_indicator (Str_meas 0), UpperHalfPlane.volume_def]
  set ψ : ℍ → ℝ≥0∞ := (Str 0).indicator φ with hψ
  have hψm : Measurable ψ := hφ.indicator (Str_meas 0)
  have hden : Measurable fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ℝ≥0∞) := by
    have him : Measurable fun z : ℍ => z.im := UpperHalfPlane.continuous_im.measurable
    have : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le := him.subtype_mk
    exact ((measurable_const.div this).pow_const 2).coe_nnreal_ennreal
  rw [lintegral_withDensity_eq_lintegral_mul _ hden hψm]
  set χ : ℂ → ℝ≥0∞ := fun ζ => ENNReal.ofReal (1 / ζ.im ^ 2) * ψ (ofComplex ζ) with hχ
  have e1 : ∀ z : ℍ, ((fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ℝ≥0∞)) * ψ) z =
      χ (z : ℂ) := by
    intro z
    simp only [hχ, Pi.mul_apply, ofComplex_apply]
    congr 1
    rw [ENNReal.ofReal, ENNReal.coe_inj]
    ext
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    simp
  simp_rw [e1]
  rw [hmp.lintegral_comp_emb measurableEmbedding_coe χ]
  have hrange : (Set.range UpperHalfPlane.coe) = {ζ : ℂ | 0 < ζ.im} := by
    ext ζ
    constructor
    · rintro ⟨z, rfl⟩; exact z.im_pos
    · intro h; exact ⟨⟨ζ, h⟩, rfl⟩
  rw [hrange]
  have hmeas : MeasurableSet {ζ : ℂ | 0 < ζ.im} := measurableSet_lt measurable_const Complex.measurable_im
  rw [← lintegral_indicator hmeas]
  rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
    (Complex.measurableEquivRealProd.symm.measurableEmbedding)]
  rw [Measure.volume_eq_prod, ← lintegral_prod_swap]
  rw [lintegral_prod]
  · rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy), ← lintegral_indicator measurableSet_Ico]
      congr 1; ext x
      have hc : (Complex.measurableEquivRealProd.symm (Prod.swap (y, x)) : ℂ) = (x : ℂ) + y * I := by
        rw [Prod.swap_prod_mk, Complex.measurableEquivRealProd_symm_apply]
        apply Complex.ext <;> simp
      rw [hc, Set.indicator_of_mem (show (x : ℂ) + y * I ∈ {ζ : ℂ | 0 < ζ.im} from zz_im_pos x hy)]
      simp only [hχ]
      have hz : ofComplex ((x : ℂ) + y * I) = zz x y := rfl
      rw [hz]
      have him : ((x : ℂ) + y * I).im = y := by simp
      rw [him]
      have hmem : zz x y ∈ Str 0 ↔ x ∈ Set.Ico (0 : ℝ) 1 := by
        unfold Str
        simp [zz_re x hy]
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, hψ, Set.indicator_of_mem (hmem.2 hx), mul_comm]
      · rw [Set.indicator_of_notMem hx, hψ, Set.indicator_of_notMem (fun h => hx (hmem.1 h)), mul_zero]
    · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy)]
      rw [lintegral_eq_zero_of_ae_eq_zero]
      refine ae_of_all _ fun x => ?_
      change Set.indicator _ χ (Complex.measurableEquivRealProd.symm (Prod.swap (y, x))) = 0
      have hc : (Complex.measurableEquivRealProd.symm (Prod.swap (y, x)) : ℂ) = (x : ℂ) + y * I := by
        rw [Prod.swap_prod_mk, Complex.measurableEquivRealProd_symm_apply]
        apply Complex.ext <;> simp
      rw [hc, Set.indicator_of_notMem]
      simpa using hy
  · have hof : Measurable (fun ζ : ℂ => ofComplex ζ) := by
      rw [measurable_comap_iff]
      have : (UpperHalfPlane.coe ∘ fun ζ : ℂ => ofComplex ζ) = fun ζ : ℂ => if 0 < ζ.im then ζ else
          ((ofComplex 0 : ℍ) : ℂ) := by
        funext ζ
        simp only [Function.comp]
        split_ifs with h
        · rw [ofComplex_apply_of_im_pos h]
        · rw [ofComplex_apply_eq_of_im_nonpos (not_lt.1 h) (le_of_eq Complex.zero_im)]
      rw [this]
      exact Measurable.ite hmeas measurable_id measurable_const
    have hχm : Measurable χ := by
      rw [hχ]
      exact ((measurable_const.div (Complex.measurable_im.pow_const 2)).ennreal_ofReal).mul (hψm.comp hof)
    exact ((hχm.indicator hmeas).comp (Complex.measurableEquivRealProd.symm.measurable.comp measurable_swap)).aemeasurable

end T255

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups ENNReal

noncomputable def AG (y : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, G (zz x y)

lemma G_zz_cont {y : ℝ} (hy : 0 < y) : Continuous fun x => G (zz x y) := by
  obtain ⟨M, hM⟩ := G_dat
  exact hM.ct.comp (zz_cont hy)

lemma AG_nonneg (y : ℝ) : 0 ≤ AG y := by
  obtain ⟨M, hM⟩ := G_dat
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => hM.nn _

lemma AG_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, AG y ≤ M := by
  obtain ⟨M, hM⟩ := G_dat
  refine ⟨M, (hM.nn UpperHalfPlane.I).trans (hM.bd _), fun y => ?_⟩
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
    (f := fun x => G (zz x y)) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hM.nn _)]; exact hM.bd _
  have h2 := (le_abs_self (AG y)).trans this
  simpa using h2

lemma AG_lint {y : ℝ} (hy : 0 < y) : ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (G (zz x y)) = ENNReal.ofReal (AG y) := by
  obtain ⟨M, hM⟩ := G_dat
  unfold AG
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((G_zz_cont hy).integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self
  · exact ae_of_all _ fun x => hM.nn _

lemma G_meas : Measurable fun z : ℍ => ENNReal.ofReal (G z) := by
  obtain ⟨M, hM⟩ := G_dat
  exact hM.ct.measurable.ennreal_ofReal

lemma Sint_AG (t : ℝ) : Sint t = ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (AG y) * (kp t y * ENNReal.ofReal (1 / y ^ 2)) := by
  have him : Measurable fun z : ℍ => z.im := UpperHalfPlane.continuous_im.measurable
  unfold Sint
  rw [strip_int (fun z : ℍ => ENNReal.ofReal (G z) * kp t z.im) (G_meas.mul ((kp_meas t).comp him))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  simp only [zz_im _ hy]
  rw [← AG_lint hy]
  have : ∀ x, ENNReal.ofReal (G (zz x y)) * kp t y * ENNReal.ofReal (1 / y ^ 2) =
      ENNReal.ofReal (G (zz x y)) * (kp t y * ENNReal.ofReal (1 / y ^ 2)) := fun x => mul_assoc _ _ _
  simp_rw [this]
  rw [lintegral_mul_const _ (G_zz_cont hy).measurable.ennreal_ofReal]

lemma scale {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ≥0∞) : ∫⁻ y in Set.Ioi (0 : ℝ), f y =
    ENNReal.ofReal t * ∫⁻ u in Set.Ioi (0 : ℝ), f (t * u) := by
  have he : MeasurableEmbedding (fun u : ℝ => t * u) := (Homeomorph.mulLeft₀ t ht.ne').measurableEmbedding
  have hmap : Measure.map (fun u : ℝ => t * u) volume = ENNReal.ofReal (|t⁻¹|) • volume :=
    Real.map_volume_mul_left ht.ne'
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h1 : ∫⁻ u, (Set.Ioi (0 : ℝ)).indicator f (t * u) = ENNReal.ofReal (|t⁻¹|) * ∫⁻ y, (Set.Ioi (0 : ℝ)).indicator f y := by
    rw [← he.lintegral_map, hmap, lintegral_smul_measure, smul_eq_mul]
  have h2 : (fun u => (Set.Ioi (0 : ℝ)).indicator (fun u => f (t * u)) u) = fun u => (Set.Ioi (0 : ℝ)).indicator f (t * u) := by
    funext u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu), Set.indicator_of_mem (show t * u ∈ Set.Ioi (0 : ℝ) from mul_pos ht hu)]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu), Set.indicator_of_notMem]
      intro h
      exact hu ((mul_pos_iff_of_pos_left ht).1 h)
  rw [h2, h1, ← mul_assoc, abs_of_pos (inv_pos.2 ht), ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
    ENNReal.ofReal_one, one_mul]

lemma kp_scale {t : ℝ} (ht : 0 < t) (u : ℝ) : kp t (t * u) = kp 1 u := by
  unfold kp
  congr 1; ext k
  congr 2
  rw [mul_one, mul_comm (-Real.pi) t, mul_assoc t, mul_div_mul_left _ _ ht.ne']

lemma tS {t : ℝ} (ht : 0 < t) : ENNReal.ofReal t * Sint t =
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (AG (t * u)) * (kp 1 u * ENNReal.ofReal (1 / u ^ 2)) := by
  rw [Sint_AG, scale ht, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  rw [kp_scale ht, mul_left_comm]
  congr 1
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

lemma exp_int {a : ℝ} (ha : 0 < a) : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a / u)) * ENNReal.ofReal (1 / u ^ 2) =
    ENNReal.ofReal (1 / a) := by
  have hder : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u => expNegInvGlue (u / a) / a) (Real.exp (-a / u) * (1 / u ^ 2)) u := by
    intro u (hu : 0 < u)
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-a / u) / a) (Real.exp (-a / u) * (1 / u ^ 2)) u := by
      have h2 : HasDerivAt (fun u : ℝ => -a / u) (a / u ^ 2) u := by
        have := (hasDerivAt_inv hu.ne').const_mul (-a)
        refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
        · field_simp
        · exact Eventually.of_forall fun x => by simp [div_eq_mul_inv]
      refine ((h2.exp).div_const a).congr_deriv ?_
      field_simp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hu] with v hv
    unfold expNegInvGlue
    rw [if_neg (not_le.2 (div_pos hv ha)), inv_div, neg_div]
  have hcont : ContinuousWithinAt (fun u => expNegInvGlue (u / a) / a) (Set.Ici 0) 0 := by
    refine Continuous.continuousWithinAt ?_
    have : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
    fun_prop
  have hlim : Tendsto (fun u => expNegInvGlue (u / a) / a) atTop (𝓝 (1 / a)) := by
    have h1 : Tendsto (fun u : ℝ => Real.exp (-a / u) / a) atTop (𝓝 (1 / a)) := by
      have : Tendsto (fun u : ℝ => -a / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have := (Real.continuous_exp.tendsto 0).comp this
      rw [Real.exp_zero] at this
      exact this.div_const a
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv
    unfold expNegInvGlue
    rw [if_neg (not_le.2 (div_pos hv ha)), inv_div, neg_div]
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-a / u) * (1 / u ^ 2) := fun u _ => by positivity
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hnn hlim
  have hi := integrableOn_Ioi_deriv_of_nonneg hcont hder hnn hlim
  have h0 : expNegInvGlue (0 / a) = 0 := by rw [zero_div]; exact expNegInvGlue.zero
  rw [h0, zero_div, sub_zero] at hI
  rw [← hI, ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnn))]
  congr 1; ext u
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma kp_int : ∫⁻ u in Set.Ioi (0 : ℝ), kp 1 u * ENNReal.ofReal (1 / u ^ 2) = ENNReal.ofReal (Real.pi / 6) := by
  unfold kp
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun k => by fun_prop]
  have e1 : ∀ k : ℕ, ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-Real.pi * 1 * ((k : ℝ) + 1) ^ 2 / u)) *
      ENNReal.ofReal (1 / u ^ 2) = ENNReal.ofReal (1 / (Real.pi * ((k : ℝ) + 1) ^ 2)) := by
    intro k
    have hp : 0 < Real.pi * ((k : ℝ) + 1) ^ 2 := by have := Real.pi_pos; positivity
    rw [← exp_int hp]
    congr 1; ext u
    congr 3
    ring
  simp_rw [e1]
  have hz := hasSum_zeta_two
  have h1 : HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1)) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 hz
    simpa using this
  have h2 : HasSum (fun k : ℕ => 1 / (Real.pi * ((k : ℝ) + 1) ^ 2)) (Real.pi / 6) := by
    have hpi := Real.pi_pos.ne'
    have := h1.mul_left (1 / Real.pi)
    have e : Real.pi / 6 = 1 / Real.pi * (Real.pi ^ 2 / 6) := by field_simp
    have hfun : (fun k : ℕ => 1 / (Real.pi * ((k : ℝ) + 1) ^ 2)) = fun k : ℕ => 1 / Real.pi * (1 / ((k : ℝ) + 1) ^ 2) := by
      funext k; field_simp
    rw [e, hfun]
    exact this
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := Real.pi_pos; positivity) h2.summable, h2.tsum_eq]

lemma tS_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ENNReal.ofReal t * Sint t ≤ ENNReal.ofReal K := by
  obtain ⟨M, hM0, hM⟩ := AG_bd
  refine ⟨M * (Real.pi / 6), by have := Real.pi_pos; positivity, fun t ht => ?_⟩
  rw [tS ht, ENNReal.ofReal_mul hM0, ← kp_int, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  gcongr
  exact hM _

lemma AG_meas' : Measurable (Set.indicator (Set.Ioi (0 : ℝ)) (fun y => ENNReal.ofReal (AG y))) := by
  have h1 : Measurable fun p : ℝ × ℝ => if 0 < p.1 then ENNReal.ofReal (G (zz p.2 p.1)) else 0 := by
    have hof : Measurable (fun ζ : ℂ => ofComplex ζ) := by
      rw [measurable_comap_iff]
      have : (UpperHalfPlane.coe ∘ fun ζ : ℂ => ofComplex ζ) = fun ζ : ℂ => if 0 < ζ.im then ζ else
          ((ofComplex 0 : ℍ) : ℂ) := by
        funext ζ
        simp only [Function.comp]
        split_ifs with h
        · rw [ofComplex_apply_of_im_pos h]
        · rw [ofComplex_apply_eq_of_im_nonpos (not_lt.1 h) (le_of_eq Complex.zero_im)]
      rw [this]
      exact Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im) measurable_id measurable_const
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    refine G_meas.comp (hof.comp ?_)
    fun_prop
  have h2 := h1.lintegral_prod_right' (ν := volume.restrict (Set.Ico (0 : ℝ) 1))
  convert h2 using 1
  funext y
  by_cases hy : 0 < y
  · rw [Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy), ← AG_lint hy]
    simp [hy]
  · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy)]
    simp [hy]

lemma tS_lim {g : ℝ} (hg : Tendsto AG (𝓝[>] 0) (𝓝 g)) :
    Tendsto (fun t : ℝ => ENNReal.ofReal t * Sint t) (𝓝[>] 0) (𝓝 (ENNReal.ofReal g * ENNReal.ofReal (Real.pi / 6))) := by
  obtain ⟨M, hM0, hM⟩ := AG_bd
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  set ai : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioi (0 : ℝ)) (fun y => ENNReal.ofReal (AG y)) with hai
  have hk : Measurable fun u : ℝ => kp 1 u * ENNReal.ofReal (1 / u ^ 2) := (kp_meas 1).mul (by fun_prop)
  have hfin : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), kp 1 u * ENNReal.ofReal (1 / u ^ 2) < ⊤ :=
    ae_lt_top hk (by rw [kp_int]; exact ENNReal.ofReal_ne_top)
  refine Tendsto.congr' (f₁ := fun t => ∫⁻ u in Set.Ioi (0 : ℝ), ai (t * u) * (kp 1 u * ENNReal.ofReal (1 / u ^ 2))) ?_ ?_
  · filter_upwards [hev] with t ht
    rw [tS ht]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    rw [hai, Set.indicator_of_mem (show t * u ∈ Set.Ioi (0 : ℝ) from mul_pos ht hu)]
  rw [← kp_int, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun u => ENNReal.ofReal M * (kp 1 u * ENNReal.ofReal (1 / u ^ 2))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => (AG_meas'.comp (measurable_const_mul t)).mul hk
  · exact Eventually.of_forall fun t => ae_of_all _ fun u => by
      gcongr
      rw [hai]
      by_cases h : t * u ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem h]; exact ENNReal.ofReal_le_ofReal (hM _)
      · rw [Set.indicator_of_notMem h]; exact bot_le
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, kp_int]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · have hmem : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), u ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hfin, hmem] with u hu1 (hu : 0 < u)
    have hlin : Tendsto (fun t : ℝ => t * u) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => ε * u) (𝓝 0) (𝓝 (0 * u)) := tendsto_id.mul_const _
        rw [zero_mul] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · filter_upwards [hev] with ε hε using mul_pos hε hu
    have h1 := (ENNReal.continuous_ofReal.tendsto g).comp (hg.comp hlin)
    refine ENNReal.Tendsto.mul_const (Tendsto.congr' ?_ h1) (Or.inr hu1.ne)
    filter_upwards [hev] with t ht
    rw [hai, Set.indicator_of_mem (show t * u ∈ Set.Ioi (0 : ℝ) from mul_pos ht hu)]
    rfl

lemma Vol_fin : Vol ≠ ⊤ := by
  obtain ⟨M, hM⟩ := G_dat
  have hM0 : 0 ≤ M := (hM.nn UpperHalfPlane.I).trans (hM.bd _)
  have him : Measurable fun z : ℍ => z.im := UpperHalfPlane.continuous_im.measurable
  have hw : Measurable fun z : ℍ => ENNReal.ofReal (w z.im) := (w_cont.measurable.comp him).ennreal_ofReal
  have h1 : Vol ≤ ∫⁻ y in Set.Ioi (1 / 4 : ℝ), ENNReal.ofReal (M * y ^ (-2 : ℝ)) := by
    unfold Vol
    rw [strip_int (fun z : ℍ => ENNReal.ofReal (G z / E z) * ENNReal.ofReal (w z.im)) (GE_meas.mul hw)]
    have h2 : ∀ y : ℝ, 0 < y → ∫⁻ x in Set.Ico (0 : ℝ) 1, (ENNReal.ofReal (G (zz x y) / E (zz x y)) * ENNReal.ofReal (w (zz x y).im)) *
        ENNReal.ofReal (1 / y ^ 2) ≤ (Set.Ioi (1 / 4 : ℝ)).indicator (fun y => ENNReal.ofReal (M * y ^ (-2 : ℝ))) y := by
      intro y hy
      have h3 : ∀ x, (ENNReal.ofReal (G (zz x y) / E (zz x y)) * ENNReal.ofReal (w (zz x y).im)) *
          ENNReal.ofReal (1 / y ^ 2) ≤ (Set.Ioi (1 / 4 : ℝ)).indicator (fun y => ENNReal.ofReal (M * y ^ (-2 : ℝ))) y := by
        intro x
        rw [zz_im x hy]
        by_cases h4 : 1 / 4 < y
        · rw [Set.indicator_of_mem (show y ∈ Set.Ioi (1 / 4 : ℝ) from h4), ← ENNReal.ofReal_mul (hM.div.nn _),
            ← ENNReal.ofReal_mul (mul_nonneg (hM.div.nn _) (w_nonneg _))]
          apply ENNReal.ofReal_le_ofReal
          have h5 : y ^ (-2 : ℝ) = 1 / y ^ 2 := by
            rw [Real.rpow_neg hy.le, one_div]; norm_cast
          rw [h5]
          have h6 : G (zz x y) / E (zz x y) * w y ≤ M * 1 :=
            mul_le_mul (hM.div.bd _) (w_le _) (w_nonneg _) hM0
          rw [mul_one] at h6
          exact mul_le_mul_of_nonneg_right h6 (by positivity)
        · rw [w_zero (not_lt.1 h4)]; simp
      refine (lintegral_mono h3).trans ?_
      rw [setLIntegral_const]
      simp
    refine (setLIntegral_mono' measurableSet_Ioi h2).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator measurableSet_Ioi]
  refine ne_top_of_le_ne_top ?_ h1
  have hi : IntegrableOn (fun y : ℝ => M * y ^ (-2 : ℝ)) (Set.Ioi (1 / 4 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul M
  exact (hi.lintegral_lt_top).ne

theorem Vol_eq {l : ℝ} (hg : Tendsto AG (𝓝[>] 0) (𝓝 (6 * l))) : Vol = ENNReal.ofReal (Real.pi * l) := by
  have hl : 0 ≤ 6 * l := ge_of_tendsto hg (Eventually.of_forall fun y => AG_nonneg y)
  have h1 := tS_lim hg
  obtain ⟨K, hK0, hK⟩ := tS_le
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hid : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0)
    rw [ENNReal.ofReal_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal t * Vol + ENNReal.ofReal t * Sint t) (𝓝[>] 0)
      (𝓝 (0 * Vol + ENNReal.ofReal (6 * l) * ENNReal.ofReal (Real.pi / 6))) :=
    (ENNReal.Tendsto.mul_const hid (Or.inr Vol_fin)).add h1
  have h3 : Tendsto (fun t : ℝ => Sint (1 / t)) (𝓝[>] 0) (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ => ENNReal.ofReal t * ENNReal.ofReal K) (𝓝[>] 0) (𝓝 (0 * ENNReal.ofReal K)) :=
      ENNReal.Tendsto.mul_const hid (Or.inr ENNReal.ofReal_ne_top)
    rw [zero_mul] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev] with t ht
    have h5 := hK (1 / t) (one_div_pos.2 ht)
    calc Sint (1 / t) = ENNReal.ofReal t * (ENNReal.ofReal (1 / t) * Sint (1 / t)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_one_div_cancel ht.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  have h6 : Tendsto (fun t : ℝ => Vol + Sint (1 / t)) (𝓝[>] 0) (𝓝 (Vol + 0)) := tendsto_const_nhds.add h3
  have h7 : Tendsto (fun t : ℝ => Vol + Sint (1 / t)) (𝓝[>] 0)
      (𝓝 (0 * Vol + ENNReal.ofReal (6 * l) * ENNReal.ofReal (Real.pi / 6))) := by
    refine h2.congr' ?_
    filter_upwards [hev] with t ht using (rel ht).symm
  have := tendsto_nhds_unique h6 h7
  rw [add_zero, zero_mul, zero_add, ← ENNReal.ofReal_mul hl] at this
  rw [this]
  congr 1
  ring


end T255

/-! ## Grouping the three signed series by degree -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups


/-- Group an absolutely convergent product by its (integer) exponents. -/
lemma block {ι : Type} (w : ι → ℕ) (c : ι → ℤ) (B : ℕ → Finset ι)
    (hB : ∀ i, i ∈ B (w i)) (q H : ℂ)
    (hs : HasSum (fun i => (c i : ℂ) * q ^ w i) H) :
    HasSum (fun n : ℕ => ((∑ i ∈ B n, if w i = n then c i else 0 : ℤ) : ℂ) * q ^ n) H := by
  refine (hs.tsum_fiberwise w).congr_fun fun n => ?_
  rw [_root_.tsum_subtype (w ⁻¹' {n}) (fun i => (c i : ℂ) * q ^ w i)]
  rw [tsum_eq_sum (s := B n) (fun i hi => ?_)]
  · rw [Int.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h <;> simp [*]
  · have hx : w i ≠ n := fun he => hi (he ▸ hB i)
    exact Set.indicator_of_notMem (by simpa using hx) _

lemma double_sum {ι κ : Type} {a : ι → ℂ} {b : κ → ℂ} {A B : ℂ} (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun p : ι × κ => a p.1 * b p.2) (A * B) :=
  ha.mul hb (summable_mul_of_summable_norm (f := a) (g := b) ha.summable.norm hb.summable.norm)

set_option maxHeartbeats 800000 in
lemma triple {ι κ : Type} {a : ι → ℂ} {b : κ → ℂ} {A B : ℂ} (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun p : ι × κ × κ => a p.1 * (b p.2.1 * b p.2.2)) (A * B ^ 2) := by
  rw [sq]
  have hbb : HasSum (fun p : κ × κ => b p.1 * b p.2) (B * B) := double_sum hb hb
  exact @double_sum ι (κ × κ) a (fun p => b p.1 * b p.2) A (B * B) ha hbb

def nseg (n : ℕ) := range (n+1)
noncomputable def zseg (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)

noncomputable def C0 (n : ℕ) : ℤ :=
  ∑ j ∈ nseg n, ∑ a ∈ zseg n, ∑ b ∈ zseg n,
    if tri j + sqi a + sqi b = n then sgn a * sgn b else 0

noncomputable def C1 (n : ℕ) : ℤ :=
  ∑ a ∈ zseg n, ∑ i ∈ nseg n, ∑ j ∈ nseg n,
    if sqi a + tri i + tri j = n then sgn a else 0

def C2 (n : ℕ) : ℤ :=
  ∑ j ∈ nseg n, ∑ i ∈ nseg n, ∑ k ∈ nseg n,
    if tri j + tri i + tri k = n then (-1) ^ (tri i + tri k) else 0

def Expands (H : ℂ → ℂ) (C : ℕ → ℤ) := ∀ q : ℂ, ‖q‖ < 1 →
  HasSum (fun n : ℕ => (C n : ℂ) * q ^ n) (H q)

lemma exp0 : Expands h0 C0 := by
  intro q hq
  have h := block (fun p : ℕ × ℤ × ℤ => tri p.1 + sqi p.2.1 + sqi p.2.2)
    (fun p => sgn p.2.1 * sgn p.2.2) (fun n => nseg n ×ˢ zseg n ×ˢ zseg n)
    (by
      rintro ⟨j,a,b⟩
      simp only [mem_product, nseg, zseg, mem_range, mem_Icc]
      have := tri_ge j; have := sqi_ge a; have := sqi_ge b; omega)
    q (h0 q) (by
      refine (triple (pa_sum hq) (pb_sum hq)).congr_fun fun p => ?_
      rw [Int.cast_mul, pow_add, pow_add]; ring)
  simpa only [C0, sum_product] using h

lemma exp1 : Expands h1 C1 := by
  intro q hq
  have h := block (fun p : ℤ × ℕ × ℕ => sqi p.1 + tri p.2.1 + tri p.2.2)
    (fun p => sgn p.1) (fun n => zseg n ×ˢ nseg n ×ˢ nseg n)
    (by
      rintro ⟨a,i,j⟩
      simp only [mem_product, nseg, zseg, mem_range, mem_Icc]
      have := tri_ge i; have := tri_ge j; have := sqi_ge a; omega)
    q (h1 q) (by
      refine (triple (pb_sum hq) (pa_sum hq)).congr_fun fun p => ?_
      rw [pow_add, pow_add]; ring)
  simpa only [C1, sum_product] using h

lemma exp2 : Expands h2 C2 := by
  intro q hq
  have hn : ‖-q‖ < 1 := by rwa [norm_neg]
  have h := block (fun p : ℕ × ℕ × ℕ => tri p.1 + tri p.2.1 + tri p.2.2)
    (fun p => (-1) ^ (tri p.2.1 + tri p.2.2)) (fun n => nseg n ×ˢ nseg n ×ˢ nseg n)
    (by
      rintro ⟨j,i,k⟩
      simp only [mem_product, nseg, mem_range]
      have := tri_ge j; have := tri_ge i; have := tri_ge k; omega)
    q (h2 q) (by
      refine (triple (pa_sum hq) (pa_sum hn)).congr_fun fun p => ?_
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add, neg_eq_neg_one_mul q, mul_pow]
      ring)
  simpa only [C2, sum_product] using h


end T255

/-! ## Parseval and circular means -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

lemma parseval (c : ℕ → ℂ) (hc : Summable fun n => ‖c n‖) :
    ∫ x in (0 : ℝ)..1, ‖∑' n : ℕ, c n * Complex.exp (2 * Real.pi * I * x) ^ n‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
  set E : ℕ → ℝ → ℂ := fun n x => Complex.exp (2 * Real.pi * I * x) ^ n with hE
  have hEn : ∀ n x, ‖E n x‖ = 1 := by
    intro n x
    rw [hE, norm_pow]
    have : (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hEc : ∀ n, Continuous (E n) := by intro n; rw [hE]; fun_prop
  have horth : ∀ n m, ∫ x in (0 : ℝ)..1, E n x * (starRingEnd ℂ) (E m x) = if n = m then 1 else 0 := by
    intro n m
    have e1 : ∀ x : ℝ, E n x * (starRingEnd ℂ) (E m x) = Complex.exp ((2 * Real.pi * I * ((n : ℂ) - m)) * x) := by
      intro x
      simp only [hE]
      rw [map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp
      rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
      ring
    simp_rw [e1]
    split_ifs with h
    · subst h; simp
    · have hne : (2 * Real.pi * I * ((n : ℂ) - m)) ≠ 0 := by
        refine mul_ne_zero Complex.two_pi_I_ne_zero ?_
        rw [sub_ne_zero]; exact_mod_cast h
      rw [integral_exp_mul_complex hne]
      have : Complex.exp (2 * Real.pi * I * ((n : ℂ) - m) * ((1 : ℝ) : ℂ)) = 1 := by
        rw [Complex.exp_eq_one_iff]
        exact ⟨(n : ℤ) - m, by push_cast; ring⟩
      rw [this]; simp
  have hcE : ∀ x, Summable fun n => ‖c n * E n x‖ := by
    intro x
    simp_rw [norm_mul, hEn, mul_one]; exact hc
  set f : ℝ → ℂ := fun x => ∑' n, c n * E n x with hf
  have hfc : Continuous f := by
    refine continuous_tsum (u := fun n => ‖c n‖) (fun n => continuous_const.mul (hEc n)) hc fun n x => ?_
    rw [norm_mul, hEn, mul_one]
  -- inner
  have hin : ∀ m, ∫ x in (0 : ℝ)..1, f x * (starRingEnd ℂ) (E m x) = c m := by
    intro m
    have h1 := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 1)
      (f := fun n => (⟨fun x => c n * E n x * (starRingEnd ℂ) (E m x), by
        have := hEc n; have := hEc m; fun_prop⟩ : C(ℝ, ℂ))) ?_
    · have e2 : ∀ x, ∑' n, c n * E n x * (starRingEnd ℂ) (E m x) = f x * (starRingEnd ℂ) (E m x) := by
        intro x; rw [tsum_mul_right]
      simp only [ContinuousMap.coe_mk] at h1
      simp_rw [e2] at h1
      rw [← h1.tsum_eq]
      have e3 : ∀ n, ∫ x in (0 : ℝ)..1, c n * E n x * (starRingEnd ℂ) (E m x) = if n = m then c n else 0 := by
        intro n
        simp_rw [mul_assoc]
        rw [intervalIntegral.integral_const_mul, horth]
        split_ifs <;> simp
      simp_rw [e3]
      rw [tsum_ite_eq]
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hc
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
      simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
      rw [norm_mul, norm_mul, hEn, RCLike.norm_conj, hEn, mul_one, mul_one]
  have hfb : ∀ x, ‖f x‖ ≤ ∑' n, ‖c n‖ := by
    intro x
    refine (norm_tsum_le_tsum_norm (hcE x)).trans (le_of_eq ?_)
    simp_rw [norm_mul, hEn, mul_one]
  have h2 := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 1)
      (f := fun n => (⟨fun x => (starRingEnd ℂ) (c n) * (f x * (starRingEnd ℂ) (E n x)), by
        have := hEc n; fun_prop⟩ : C(ℝ, ℂ))) (by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hc.mul_right (∑' n, ‖c n‖))
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk]
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hEn, mul_one]
    exact mul_le_mul_of_nonneg_left (hfb _) (norm_nonneg _))
  simp only [ContinuousMap.coe_mk] at h2
  have e4 : ∀ x, ∑' n, (starRingEnd ℂ) (c n) * (f x * (starRingEnd ℂ) (E n x)) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have : ∀ n, (starRingEnd ℂ) (c n) * (f x * (starRingEnd ℂ) (E n x)) = f x * (starRingEnd ℂ) (c n * E n x) := by
      intro n; rw [map_mul]; ring
    simp_rw [this]
    rw [tsum_mul_left, ← Complex.conj_tsum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e5 : ∀ n, ∫ x in (0 : ℝ)..1, (starRingEnd ℂ) (c n) * (f x * (starRingEnd ℂ) (E n x)) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [intervalIntegral.integral_const_mul, hin, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [e4, e5] at h2
  rw [intervalIntegral.integral_ofReal] at h2
  have h3 := (Complex.hasSum_ofReal).1 h2
  exact h3.tsum_eq.symm


noncomputable def val (H : ℂ → ℂ) (q : ℂ) : ℝ := ‖H q‖ ^ 2
lemma circ {H : ℂ → ℂ} {C : ℕ → ℤ} (h : Expands H C) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∫ x in (0 : ℝ)..1, val H (ρ * Complex.exp (2 * Real.pi * I * x)) =
      ∑' n : ℕ, ((C n : ℤ) : ℝ) ^ 2 * (ρ ^ 2) ^ n := by
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1
  have hs := (h _ hρ1).summable.norm
  have hpv := parseval (fun n => ((C n : ℤ) : ℂ) * (ρ : ℂ) ^ n) hs
  have hn : ∀ x : ℝ, ‖(ρ : ℂ) * Complex.exp (2 * Real.pi * I * x)‖ < 1 := by
    intro x
    have : (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
  have e1 : ∀ x : ℝ, val H (ρ * Complex.exp (2 * Real.pi * I * x)) =
      ‖∑' n : ℕ, ((C n : ℤ) : ℂ) * (ρ : ℂ) ^ n * Complex.exp (2 * Real.pi * I * x) ^ n‖ ^ 2 := by
    intro x
    unfold val
    rw [← (h _ (hn x)).tsum_eq]
    congr 3; ext n
    rw [mul_pow]; ring
  simp_rw [e1]
  rw [hpv]
  congr 1; ext n
  rw [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, mul_pow, sq_abs]
  ring

lemma val_cont {ρ : ℝ} {H : ℂ → ℂ} {C : ℕ → ℤ} (h : Expands H C) (h0 : 0 < ρ) (h1 : ρ < 1) :
    Continuous fun x : ℝ => val H (ρ * Complex.exp (2 * Real.pi * I * x)) := by
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1
  have hs := (h _ hρ1).summable.norm
  have hn : ∀ x : ℝ, ‖Complex.exp (2 * Real.pi * I * x)‖ = 1 := by
    intro x
    have : (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have e1 : ∀ x : ℝ, val H (ρ * Complex.exp (2 * Real.pi * I * x)) =
      ‖∑' n : ℕ, ((C n : ℤ) : ℂ) * (ρ : ℂ) ^ n * Complex.exp (2 * Real.pi * I * x) ^ n‖ ^ 2 := by
    intro x
    unfold val
    rw [← (h _ (by rw [norm_mul, hn, mul_one]; exact hρ1)).tsum_eq]
    congr 3; ext n
    rw [mul_pow]; ring
  simp_rw [e1]
  refine Continuous.pow (Continuous.norm ?_) 2
  refine continuous_tsum (u := fun n => ‖((C n : ℤ) : ℂ) * (ρ : ℂ) ^ n‖) (fun n => by fun_prop) hs fun n x => ?_
  rw [norm_mul, norm_pow, hn, one_pow, mul_one]

lemma sqsum {H : ℂ → ℂ} {C : ℕ → ℤ} (h : Expands H C)
    {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun n : ℕ => ((C n : ℤ) : ℝ) ^ 2 * (ρ ^ 2) ^ n := by
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1
  have hs := (h _ hρ1).summable.norm
  have hq := hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine (hq.comp_injective (i := fun n : ℕ => (n,n)) (by intro a b h; exact congrArg Prod.fst h)).congr fun n => ?_
  simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h0]
  rw [← sq, mul_pow, sq_abs]
  ring

noncomputable def amp (C : ℕ → ℤ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, (C n : ℝ) ^ 2 * (Real.exp (-(2 * Real.pi * y)) ^ 2) ^ n

lemma amp_sum {H : ℂ → ℂ} {C : ℕ → ℤ} (h : Expands H C)
    {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ => (C n : ℝ) ^ 2 * (Real.exp (-(2 * Real.pi * y)) ^ 2) ^ n :=
  sqsum h (Real.exp_pos _) (by rw [Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity))

lemma exp_zz (c x y : ℝ) (hy : 0 < y) : Complex.exp (2 * Real.pi * I * ((c : ℂ) * (zz x y : ℍ))) =
    (Real.exp (-(2 * Real.pi * (c * y))) : ℂ) * Complex.exp (2 * Real.pi * I * ((c * x : ℝ) : ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, zz_coe x hy]
  congr 1
  push_cast
  linear_combination (2 * Real.pi * c * y : ℂ) * Complex.I_sq

lemma qz_zz (x : ℝ) {y : ℝ} (hy : 0 < y) :
    qz (zz x y) = (Real.exp (-(2 * Real.pi * y)) : ℂ) * Complex.exp (2 * Real.pi * I * x) := by
  simpa [qz] using (exp_zz 1 x y hy)

lemma amp_eq {H : ℂ → ℂ} {C : ℕ → ℤ} (h : Expands H C) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, val H (qz (zz x y)) = amp C y := by
  simp_rw [qz_zz _ hy]
  exact circ h (Real.exp_pos _) (by rw [Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity))

lemma ch_cont {H : ℂ → ℂ} {C : ℕ → ℤ} (h : Expands H C) {y : ℝ} (hy : 0 < y) :
    Continuous fun x => val H (qz (zz x y)) := by
  simp_rw [qz_zz _ hy]
  exact val_cont h (Real.exp_pos _) (by rw [Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity))


end T255

/-! ## Integrating the six terms -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

open scoped ENNReal
lemma G_sum (z : ℍ) : G z = ∑ i : Fin 6, tbl i.castSucc z := by
  unfold G Fx
  set f : Fin 7 → ℝ := fun i => tbl i z with hf
  have h6 : f 6 = 0 := by
    have : tbl 6 z = 0 := rfl
    simp [hf, this]
  have h1 : ∑ r, f (ix r) = ∑ i : Fin 7, ∑ r with ix r = i, f (ix r) :=
    (Finset.sum_fiberwise _ _ _).symm
  have h2 : ∀ i : Fin 7, ∑ r with ix r = i, f (ix r) = ((univ.filter fun r => ix r = i).card : ℝ) * f i := by
    intro i
    rw [Finset.sum_congr rfl (g := fun _ => f i) (fun r hr => by rw [(mem_filter.1 hr).2]), sum_const, nsmul_eq_mul]
  have h3 : ∀ i : Fin 6, (univ.filter fun r => ix r = i.castSucc).card = 2 := by decide
  change 1 / 2 * ∑ r, f (ix r) = ∑ i : Fin 6, f i.castSucc
  rw [h1]
  simp_rw [h2]
  rw [Fin.sum_univ_castSucc]
  simp_rw [h3]
  have : f (Fin.last 6) = 0 := h6
  rw [this, ← mul_sum]
  push_cast
  ring

lemma per4 (f : ℝ → ℝ) (hf : Continuous f) : ∑ j ∈ range 4, ∫ x in (0 : ℝ)..1, f ((x + (j : ℝ)) / 4) =
    4 * ∫ v in (0 : ℝ)..1, f v := by
  have e1 : ∀ j : ℕ, ∫ x in (0 : ℝ)..1, f ((x + (j : ℝ)) / 4) = 4 * ∫ v in ((j : ℝ) / 4)..((j + 1 : ℕ) : ℝ) / 4, f v := by
    intro j
    have h := intervalIntegral.integral_comp_div_add (a := (0 : ℝ)) (b := 1) f (c := 4) (by norm_num) ((j : ℝ) / 4)
    simp only [smul_eq_mul, zero_div, zero_add] at h
    rw [show ((j + 1 : ℕ) : ℝ) / 4 = 1 / 4 + (j : ℝ) / 4 by push_cast; ring, ← h]
    congr 1; ext x
    congr 1; ring
  simp_rw [e1]
  rw [← mul_sum, intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) / 4)
    (fun k _ => hf.intervalIntegrable _ _)]
  norm_num


lemma F_eq (x : ℝ) {y : ℝ} (hy : 0 < y) :
    F (zz x y) = y * Real.sqrt y * Real.exp (-(Real.pi * y / 2)) * val h0 (qz (zz x y)) := by
  have h : F (zz x y) = a4 (zz x y) := rfl
  rw [h, a4_eq, zz_im _ hy]; rfl

lemma F_mean {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, F (zz x y)) =
      y * Real.sqrt y * Real.exp (-(Real.pi * y / 2)) * amp C0 y := by
  simp_rw [F_eq _ hy]
  rw [intervalIntegral.integral_const_mul, amp_eq exp0 hy]

lemma tbl_coe_cont (i : Fin 7) {y : ℝ} (hy : 0 < y) :
    Continuous fun x => tbl i (zz x y) := (tbl_cont i).comp (zz_cont hy)

lemma AG_eq {y : ℝ} (hy : 0 < y) : AG y =
    y * Real.sqrt y * Real.exp (-(Real.pi * y / 2)) * amp C0 y +
    y * Real.sqrt y * Real.exp (-(Real.pi * y / 4)) * amp C1 (y / 4) +
    4 * (y * Real.sqrt y) * Real.exp (-(3 * Real.pi * y / 2)) * amp C2 y := by
  unfold AG
  simp_rw [G_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ => (tbl_coe_cont _ hy).intervalIntegrable _ _]
  rw [Fin.sum_univ_six]
  have i5 : ∫ x in (0 : ℝ)..1, tbl (Fin.castSucc (5 : Fin 6)) (zz x y) =
      4 * (y * Real.sqrt y) * Real.exp (-(3 * Real.pi * y / 2)) * amp C2 y := by
    rw [← amp_eq exp2 hy, ← intervalIntegral.integral_const_mul]
    congr 1; ext x
    change ah (zz x y) = _
    rw [ah_eq, zz_im x hy]; rfl
  have i4 : ∫ x in (0 : ℝ)..1, tbl (Fin.castSucc (4 : Fin 6)) (zz x y) =
      y * Real.sqrt y * Real.exp (-(Real.pi * y / 2)) * amp C0 y := F_mean hy
  have hy4 : 0 < y/4 := by positivity
  have h4 := per4 (fun v => val h1 (qz (zz v (y/4)))) (ch_cont exp1 hy4)
  rw [amp_eq exp1 hy4] at h4
  have ij : ∀ (j : ℕ) (i : Fin 7), (∀ z, tbl i z = bb0 (af (1 / 4) ((j : ℝ) / 4) z)) →
      ∫ x in (0 : ℝ)..1, tbl i (zz x y) =
      y * Real.sqrt y / 4 * Real.exp (-(Real.pi * y / 4)) *
        ∫ x in (0 : ℝ)..1, val h1 (qz (zz ((x + j) / 4) (y / 4))) := by
    intro j i hi
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x
    have he : af (1 / 4) ((j : ℝ) / 4) (zz x y) = zz ((x + j) / 4) (y / 4) := by
      ext
      rw [af_coe _ q4, zz_coe x hy, zz_coe _ hy4]
      push_cast; ring
    rw [hi, he, bb0_eq, zz_im _ hy4, Real.sqrt_div hy.le]
    rw [show Real.sqrt (4:ℝ) = 2 by norm_num]
    rw [show -(Real.pi * (y/4)) = -(Real.pi * y / 4) by ring]
    unfold val
    ring
  have j0 := ij 0 0 (fun z => by change a0 _ = _; rw [a0_eq]; norm_num)
  have j1 := ij 1 1 (fun z => by change a1 _ = _; rw [a1_eq]; norm_num)
  have j2 := ij 2 2 (fun z => by change a2 _ = _; rw [a2_eq]; norm_num)
  have j3 := ij 3 3 (fun z => by change a3 _ = _; rw [a3_eq]; norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at h4
  rw [i5, i4]
  have c0 : (Fin.castSucc (0 : Fin 6)) = (0 : Fin 7) := rfl
  have c1 : (Fin.castSucc (1 : Fin 6)) = (1 : Fin 7) := rfl
  have c2 : (Fin.castSucc (2 : Fin 6)) = (2 : Fin 7) := rfl
  have c3 : (Fin.castSucc (3 : Fin 6)) = (3 : Fin 7) := rfl
  rw [c0, c1, c2, c3, j0, j1, j2, j3]
  rw [show y * Real.sqrt y * Real.exp (-(Real.pi * y / 4)) * amp C1 (y / 4) =
      y * Real.sqrt y / 4 * Real.exp (-(Real.pi * y / 4)) * (4 * amp C1 (y / 4)) by ring, ← h4]
  ring


end T255

/-! ## The spectrum of the averaged trace -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

open scoped ENNReal
noncomputable def co (p : Fin 3 × ℕ) : ℝ :=
  match p.1 with
  | 0 => ((C0 p.2 : ℤ) : ℝ) ^ 2
  | 1 => ((C1 p.2 : ℤ) : ℝ) ^ 2
  | 2 => 4 * ((C2 p.2 : ℤ) : ℝ) ^ 2

def rr (p : Fin 3 × ℕ) : ℕ :=
  match p.1 with
  | 0 => 16 * p.2 + 2
  | 1 => 4 * p.2 + 1
  | 2 => 16 * p.2 + 6

lemma co_nonneg (p : Fin 3 × ℕ) : 0 ≤ co p := by
  obtain ⟨j, n⟩ := p
  match j with
  | 0 => exact sq_nonneg _
  | 1 => exact sq_nonneg _
  | 2 => exact mul_nonneg (by norm_num) (sq_nonneg _)

lemma rr_pos (p : Fin 3 × ℕ) : 1 ≤ rr p := by
  obtain ⟨j, n⟩ := p
  match j with
  | 0 => change 1 ≤ 16 * n + 2; omega
  | 1 => change 1 ≤ 4 * n + 1; omega
  | 2 => change 1 ≤ 16 * n + 6; omega

lemma rr_posR (p : Fin 3 × ℕ) : (0 : ℝ) < rr p := by exact_mod_cast rr_pos p

lemma AG_ofReal {y : ℝ} (hy : 0 < y) : ENNReal.ofReal (AG y) =
    ∑' p : Fin 3 × ℕ, ENNReal.ofReal (co p * ((y * Real.sqrt y) * Real.exp (-Real.pi * (rr p * y / 4)))) := by
  rw [ENNReal.tsum_prod', tsum_fintype, Fin.sum_univ_three, AG_eq hy]
  have h0 := amp_sum exp0 hy
  have h1 := amp_sum exp1 (show 0 < y/4 by positivity)
  have h2 := amp_sum exp2 hy
  unfold amp
  have n0 : ∀ n : ℕ, 0 ≤ (y * Real.sqrt y) * Real.exp (-(Real.pi * y / 2)) * (((C0 n : ℤ) : ℝ) ^ 2 * (Real.exp (-(2 * Real.pi * y)) ^ 2) ^ n) :=
    fun n => by positivity
  have n1 : ∀ n : ℕ, 0 ≤ (y * Real.sqrt y) * Real.exp (-(Real.pi * y / 4)) * (((C1 n : ℤ) : ℝ) ^ 2 * (Real.exp (-(2 * Real.pi * (y / 4))) ^ 2) ^ n) :=
    fun n => by positivity
  have n2 : ∀ n : ℕ, 0 ≤ 4 * (y * Real.sqrt y) * Real.exp (-(3 * Real.pi * y / 2)) * (((C2 n : ℤ) : ℝ) ^ 2 * (Real.exp (-(2 * Real.pi * y)) ^ 2) ^ n) :=
    fun n => by positivity
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ENNReal.ofReal_add (add_nonneg (tsum_nonneg n0) (tsum_nonneg n1)) (tsum_nonneg n2),
    ENNReal.ofReal_add (tsum_nonneg n0) (tsum_nonneg n1),
    ENNReal.ofReal_tsum_of_nonneg n0 (h0.mul_left _), ENNReal.ofReal_tsum_of_nonneg n1 (h1.mul_left _),
    ENNReal.ofReal_tsum_of_nonneg n2 (h2.mul_left _)]
  congr 1
  · congr 1
    · refine tsum_congr fun n => ?_
      congr 1
      change _ = ((C0 n : ℤ) : ℝ) ^ 2 * ((y * Real.sqrt y) * Real.exp (-Real.pi * (((16 * n + 2 : ℕ) : ℝ) * y / 4)))
      have : Real.exp (-Real.pi * (((16 * n + 2 : ℕ) : ℝ) * y / 4)) =
          Real.exp (-(Real.pi * y / 2)) * (Real.exp (-(2 * Real.pi * y)) ^ 2) ^ n := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [this]; ring
    · refine tsum_congr fun n => ?_
      congr 1
      change _ = ((C1 n : ℤ) : ℝ) ^ 2 * ((y * Real.sqrt y) * Real.exp (-Real.pi * (((4 * n + 1 : ℕ) : ℝ) * y / 4)))
      have : Real.exp (-Real.pi * (((4 * n + 1 : ℕ) : ℝ) * y / 4)) =
          Real.exp (-(Real.pi * y / 4)) * (Real.exp (-(2 * Real.pi * (y / 4))) ^ 2) ^ n := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [this]; ring
  · refine tsum_congr fun n => ?_
    congr 1
    change _ = 4 * ((C2 n : ℤ) : ℝ) ^ 2 * ((y * Real.sqrt y) * Real.exp (-Real.pi * (((16 * n + 6 : ℕ) : ℝ) * y / 4)))
    have : Real.exp (-Real.pi * (((16 * n + 6 : ℕ) : ℝ) * y / 4)) =
        Real.exp (-(3 * Real.pi * y / 2)) * (Real.exp (-(2 * Real.pi * y)) ^ 2) ^ n := by
      rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [this]; ring


end T255

/-! ## Evaluation of the half-integer Bessel integral -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

noncomputable def Kf (z : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), Real.sqrt x / x * Real.exp (-(z / 2) * (x + 1 / x))

noncomputable def ss (u : ℝ) : ℝ := Real.sqrt (1 + u ^ 2 / 4)

lemma ss_sq (u : ℝ) : ss u ^ 2 = 1 + u ^ 2 / 4 := Real.sq_sqrt (by positivity)

lemma ss_pos (u : ℝ) : 0 < ss u := Real.sqrt_pos.2 (by positivity)

lemma one_le_ss (u : ℝ) : 1 ≤ ss u := by
  have h1 := ss_sq u
  have h2 := ss_pos u
  nlinarith [sq_nonneg u]

lemma ss_gt (u : ℝ) : 0 < u / 2 + ss u := by
  have h1 := ss_sq u
  have h2 := ss_pos u
  by_contra h
  push Not at h
  have : ss u ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← neg_sq (u / 2)]
    exact pow_le_pow_left₀ h2.le (by linarith) 2
  nlinarith

lemma ss_gt' (u : ℝ) : 0 < ss u - u / 2 := by
  have := ss_gt (-u)
  unfold ss at this ⊢
  rw [neg_sq] at this
  linarith

noncomputable def fs (u : ℝ) : ℝ := (u / 2 + ss u) ^ 2

lemma fs_pos (u : ℝ) : 0 < fs u := pow_pos (ss_gt u) 2

lemma fs_inv (u : ℝ) : 1 / fs u = (ss u - u / 2) ^ 2 := by
  unfold fs
  have h1 := ss_gt u
  have h2 : (u / 2 + ss u) * (ss u - u / 2) = 1 := by nlinarith [ss_sq u]
  rw [div_eq_iff (by positivity), ← mul_pow, mul_comm, h2, one_pow]

lemma fs_sum (u : ℝ) : fs u + 1 / fs u = 2 + u ^ 2 := by
  rw [fs_inv]
  unfold fs
  nlinarith [ss_sq u]

lemma ss_deriv (u : ℝ) : HasDerivAt ss (u / (4 * ss u)) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 4) (u / 2) u := by
    have := ((hasDerivAt_pow 2 u).div_const 4).const_add 1
    refine this.congr_deriv ?_
    push_cast; ring
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_deriv ?_
  change u / 2 / (2 * ss u) = _
  have := (ss_pos u).ne'
  field_simp
  ring

lemma fs_deriv (u : ℝ) : HasDerivAt fs (fs u / ss u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u / 2 + ss u) (1 / 2 + u / (4 * ss u)) u :=
    ((hasDerivAt_id u).div_const 2).add (ss_deriv u)
  refine (h1.pow 2).congr_deriv ?_
  unfold fs
  have := (ss_pos u).ne'
  push_cast
  field_simp
  ring

lemma fs_mono : StrictMono fs := by
  refine strictMono_of_deriv_pos fun u => ?_
  rw [(fs_deriv u).deriv]
  exact div_pos (fs_pos u) (ss_pos u)

lemma fs_surj : fs '' Set.univ = Set.Ioi 0 := by
  ext x
  constructor
  · rintro ⟨u, _, rfl⟩; exact fs_pos u
  · intro (hx : 0 < x)
    refine ⟨Real.sqrt x - 1 / Real.sqrt x, trivial, ?_⟩
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    set a := Real.sqrt x with ha
    have e : ss (a - 1 / a) = (a + 1 / a) / 2 := by
      unfold ss
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      field_simp
      ring
    unfold fs
    rw [e, show (a - 1 / a) / 2 + (a + 1 / a) / 2 = a by ring, ha, Real.sq_sqrt hx.le]

noncomputable def hz (z u : ℝ) : ℝ := Real.sqrt (fs u) / ss u * Real.exp (-(z / 2) * u ^ 2)

lemma Kf_subst (z : ℝ) : Kf z = Real.exp (-z) * ∫ u, hz z u := by
  unfold Kf
  rw [← fs_surj, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (fs_deriv u).hasDerivWithinAt) fs_mono.injective.injOn, setIntegral_univ, ← integral_const_mul]
  congr 1; ext u
  have h1 := fs_pos u
  have h2 := ss_pos u
  rw [fs_sum, abs_of_pos (div_pos h1 h2), smul_eq_mul]
  unfold hz
  have : Real.exp (-(z / 2) * (2 + u ^ 2)) = Real.exp (-z) * Real.exp (-(z / 2) * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  field_simp

lemma ss_cont : Continuous ss := by unfold ss; fun_prop

lemma fs_cont : Continuous fs := by
  unfold fs
  have := ss_cont
  fun_prop
/-- Symmetrization cancels the odd half of the Jacobian. -/
lemma hz_symm (z u : ℝ) : hz z u + hz z (-u) = 2 * Real.exp (-(z / 2) * u ^ 2) := by
  have h' : ss (-u) = ss u := by unfold ss; rw [neg_sq]
  have h1 : Real.sqrt (fs u) = u/2 + ss u := Real.sqrt_sq (ss_gt u).le
  have h2 : Real.sqrt (fs (-u)) = -u/2 + ss (-u) := Real.sqrt_sq (ss_gt (-u)).le
  have h := ss_pos u
  unfold hz
  rw [h1, h2, h', neg_sq]; field_simp; ring

lemma hz_int {z : ℝ} (h : 0 < z) : Integrable (hz z) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (show 0 < z/2 by positivity)).const_mul 2) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    unfold hz
    exact (fs_cont.sqrt.div ss_cont fun u => (ss_pos u).ne').mul (by fun_prop)
  · refine ae_of_all _ fun u => ?_
    have hn : ∀ v, 0 ≤ hz z v := fun v => by
      unfold hz
      have := ss_pos v
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (hn u), ← hz_symm]
    linarith [hn (-u)]

lemma Kf_eq {z : ℝ} (h : 0 < z) :
    Kf z = Real.exp (-z) * Real.sqrt (Real.pi / (z/2)) := by
  rw [Kf_subst]
  congr 1
  have h1 : ∫ u, hz z (-u) = ∫ u, hz z u := integral_neg_eq_self _ _
  have h2 : ∫ u, (hz z u + hz z (-u)) = (∫ u, hz z u) + ∫ u, hz z (-u) :=
    integral_add (hz_int h) (hz_int h).comp_neg
  simp_rw [hz_symm] at h2
  rw [integral_const_mul, h1, integral_gaussian] at h2
  linarith

noncomputable def Jf (r s : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), Real.sqrt y / y * Real.exp (-Real.pi * (r * y / 4 + s / y))

lemma Jf_nonneg (r s : ℝ) : 0 ≤ Jf r s :=
  setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) => by positivity

lemma Jf_K {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    Jf (4 * m / c) (m * c) = Real.sqrt c * Kf (2 * Real.pi * m) := by
  unfold Jf Kf
  let f : ℝ → ℝ := fun y => Real.sqrt y / y * Real.exp (-Real.pi * (4 * m / c * y / 4 + m * c / y))
  have h := integral_comp_mul_left_Ioi f 0 hc
  rw [mul_zero, smul_eq_mul] at h
  have h2 : (∫ y in Set.Ioi (0 : ℝ), f y) = c * ∫ x in Set.Ioi (0 : ℝ), f (c*x) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  change (∫ y in Set.Ioi (0 : ℝ), f y) = _
  rw [h2, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have e : -Real.pi * (4 * m / c * (c * x) / 4 + m * c / (c * x)) = -(2 * Real.pi * m / 2) * (x + 1 / x) := by
    field_simp
  unfold f
  rw [e, Real.sqrt_mul hc.le]
  field_simp

lemma Jf_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Jf r s = 2 / Real.sqrt r * Real.exp (-(Real.pi * Real.sqrt (r*s))) := by
  let c := 2 * Real.sqrt (s / r)
  let m := Real.sqrt (r * s) / 2
  have hc : 0 < c := by unfold c; positivity
  have hm : 0 < m := by unfold m; positivity
  have hR : 4 * m / c = r := by
    unfold m c
    rw [show 4 * (Real.sqrt (r*s) / 2) / (2 * Real.sqrt (s/r)) = Real.sqrt (r*s) / Real.sqrt (s/r) by ring,
      ← Real.sqrt_div' _ (by positivity), show r*s / (s/r) = r^2 by field_simp, Real.sqrt_sq hr.le]
  have hS : m * c = s := by
    unfold m c
    rw [show Real.sqrt (r*s) / 2 * (2 * Real.sqrt (s/r)) = Real.sqrt (r*s) * Real.sqrt (s/r) by ring,
      ← Real.sqrt_mul (by positivity), show r*s * (s/r) = s^2 by field_simp, Real.sqrt_sq hs.le]
  have h := Jf_K hc hm
  rw [hR, hS, Kf_eq (by positivity)] at h
  rw [h, mul_left_comm, ← Real.sqrt_mul hc.le]
  have hpi := Real.pi_pos
  have he : c * (Real.pi / (2 * Real.pi * m / 2)) = 4 / r := by
    rw [← hR]; field_simp
  rw [he, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt (4:ℝ) = 2 by norm_num,
      show 2 * Real.pi * m = Real.pi * Real.sqrt (r*s) by unfold m; ring, mul_comm]

lemma Jf_int {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => Real.sqrt y / y * Real.exp (-Real.pi * (r * y / 4 + s / y))) (Set.Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  change Jf r s ≠ 0
  rw [Jf_eq hr hs]
  positivity

lemma Jf_anti {r s s' : ℝ} (hr : 0 < r) (hs : 0 < s) (h : s ≤ s') : Jf r s' ≤ Jf r s := by
  unfold Jf
  refine setIntegral_mono_on (Jf_int hr (hs.trans_le h)) (Jf_int hr hs) measurableSet_Ioi fun y (hy : 0 < y) => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hpi := Real.pi_pos
  have : s / y ≤ s' / y := by gcongr
  nlinarith

lemma Jf_ratio {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Jf r (16*s) ≤ Real.exp (-(3 * Real.pi * Real.sqrt (r*s))) * Jf r s := by
  rw [Jf_eq hr (by positivity), Jf_eq hr hs, mul_left_comm (Real.exp _), ← Real.exp_add]
  rw [show r * (16*s) = 16 * (r*s) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
    show Real.sqrt (16:ℝ) = 4 by norm_num]
  apply le_of_eq
  congr 2
  ring


end T255

/-! ## A relative tail bound via the theta functional equation -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

open scoped ENNReal

noncomputable def jt (t : ℝ) (p : Fin 3 × ℕ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Jf (rr p) (t * ((k : ℝ) + 1) ^ 2))

lemma Sint_series {t : ℝ} (ht : 0 < t) : Sint t = ∑' p : Fin 3 × ℕ, ENNReal.ofReal (co p) * ∑' k : ℕ, jt t p k := by
  have hpi := Real.pi_pos
  rw [Sint_AG]
  have e1 : ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (AG y) * (kp t y * ENNReal.ofReal (1 / y ^ 2)) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ∑' p : Fin 3 × ℕ, ∑' k : ℕ, ENNReal.ofReal (co p) *
        ENNReal.ofReal ((Real.sqrt y / y) * Real.exp (-Real.pi * (rr p * y / 4 + t * ((k : ℝ) + 1) ^ 2 / y))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    rw [AG_ofReal hy, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    unfold kp
    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (co_nonneg p) (by positivity)),
      ← ENNReal.ofReal_mul (co_nonneg p)]
    congr 1
    have : Real.exp (-Real.pi * (rr p * y / 4 + t * ((k : ℝ) + 1) ^ 2 / y)) =
        Real.exp (-Real.pi * (rr p * y / 4)) * Real.exp (-Real.pi * t * ((k : ℝ) + 1) ^ 2 / y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    field_simp
  rw [e1, lintegral_tsum]
  · refine tsum_congr fun p => ?_
    rw [lintegral_tsum]
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      unfold jt Jf
      rw [ofReal_integral_eq_lintegral_ofReal (Jf_int (rr_posR p) (by positivity))]
      exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y (hy : 0 < y) => by positivity)
    · intro k
      fun_prop
  · intro p
    refine (Measurable.tsum fun k => ?_).aemeasurable
    fun_prop

lemma Sint_fin {t : ℝ} (ht : 0 < t) : Sint t ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := tS_le
  have h := hK t ht
  intro htop
  rw [htop, ENNReal.mul_top (by simpa using ht)] at h
  exact absurd h (not_le.2 ENNReal.ofReal_lt_top)

lemma jt_anti {t t' : ℝ} (ht : 0 < t) (p : Fin 3 × ℕ) (k k' : ℕ) (h : t * ((k : ℝ) + 1) ^ 2 ≤ t' * ((k' : ℝ) + 1) ^ 2) :
    jt t' p k' ≤ jt t p k :=
  ENNReal.ofReal_le_ofReal (Jf_anti (rr_posR p) (by positivity) h)

lemma jt_half (p : Fin 3 × ℕ) (k : ℕ) : jt 2 p k = jt (1 / 2) p (2 * k + 1) := by
  unfold jt
  congr 2
  push_cast; ring

lemma jt_half_anti (p : Fin 3 × ℕ) {k k' : ℕ} (h : k ≤ k') : jt (1 / 2) p k' ≤ jt (1 / 2) p k := by
  refine jt_anti (by norm_num) p k k' ?_
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  gcongr

/-- rows -/
noncomputable def Tp (p : Fin 3 × ℕ) : ℝ≥0∞ := ∑' k : ℕ, jt (1 / 2) p k
noncomputable def Up (p : Fin 3 × ℕ) : ℝ≥0∞ := ∑' k : ℕ, jt (1 / 2) p (2 * k + 1)

lemma Tp_split (p : Fin 3 × ℕ) : Tp p = ∑' k : ℕ, jt (1 / 2) p (2 * k) + Up p :=
  (tsum_even_add_odd (f := jt (1 / 2) p) ENNReal.summable ENNReal.summable).symm

lemma row_ge (p : Fin 3 × ℕ) : 2 * Up p ≤ Tp p := by
  rw [Tp_split, two_mul]
  refine add_le_add ?_ le_rfl
  exact ENNReal.tsum_le_tsum fun k => jt_half_anti p (by omega)

noncomputable def jr (p : Fin 3 × ℕ) (k : ℕ) : ℝ := Jf (rr p) (1 / 2 * ((k : ℝ) + 1) ^ 2)

lemma jr_nonneg (p : Fin 3 × ℕ) (k : ℕ) : 0 ≤ jr p k := Jf_nonneg _ _

lemma jt_jr (p : Fin 3 × ℕ) (k : ℕ) : jt (1 / 2) p k = ENNReal.ofReal (jr p k) := rfl

lemma shift1 (f : ℕ → ℝ≥0∞) : ∑' k, f k = f 0 + ∑' k, f (k + 1) := tsum_eq_zero_add' ENNReal.summable
lemma row_le1 (p : Fin 3 × ℕ) : Tp p ≤ ENNReal.ofReal (jr p 0) + 2 * Up p := by
  rw [Tp_split, two_mul, ← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [shift1 (fun k => jt (1 / 2) p (2 * k))]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => jt_half_anti p (by omega))
lemma Sint_half : Sint (1 / 2) = ∑' p, ENNReal.ofReal (co p) * Tp p := Sint_series (by norm_num)

lemma Sint_two : Sint 2 = ∑' p, ENNReal.ofReal (co p) * Up p := by
  rw [Sint_series (by norm_num)]
  refine tsum_congr fun p => ?_
  congr 1
  exact tsum_congr fun k => jt_half p k

lemma Vol_rel : Sint (1 / 2) = Vol + 2 * Sint 2 := by
  have h := rel (t := 2) (by norm_num)
  have e : ENNReal.ofReal 2 = 2 := by norm_num
  rw [e, two_mul Vol, add_assoc] at h
  exact (ENNReal.add_right_inj Vol_fin).1 h

/-- lower bound -/
theorem Vol_lower (I : Finset (Fin 3 × ℕ)) (d : Fin 3 × ℕ → ℝ) (hd : ∀ p ∈ I, 0 ≤ d p)
    (h : ∀ p ∈ I, ENNReal.ofReal (d p) + 2 * Up p ≤ Tp p) :
    ENNReal.ofReal (∑ p ∈ I, co p * d p) ≤ Vol := by
  classical
  have h2 : Sint 2 ≠ ⊤ := Sint_fin (by norm_num)
  have h1 : ENNReal.ofReal (∑ p ∈ I, co p * d p) + 2 * Sint 2 ≤ Sint (1 / 2) := by
    rw [Sint_half, Sint_two, ENNReal.ofReal_sum_of_nonneg fun p hp => mul_nonneg (co_nonneg p) (hd p hp)]
    have e : ∑ p ∈ I, ENNReal.ofReal (co p * d p) = ∑' p, if p ∈ I then ENNReal.ofReal (co p * d p) else 0 := by
      rw [tsum_eq_sum (s := I) (fun p hp => if_neg hp)]
      exact sum_congr rfl fun p hp => (if_pos hp).symm
    rw [e, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun p => ?_
    split_ifs with hp
    · rw [ENNReal.ofReal_mul (co_nonneg p), mul_left_comm, ← mul_add]
      gcongr
      exact h p hp
    · rw [zero_add, mul_left_comm]
      gcongr
      exact row_ge p
  rw [Vol_rel] at h1
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) h2)).1 h1

/-- upper bound -/
theorem Vol_upper (I : Finset (Fin 3 × ℕ)) (d : Fin 3 × ℕ → ℝ) (hd : ∀ p ∈ I, 0 ≤ d p)
    (h : ∀ p ∈ I, Tp p ≤ ENNReal.ofReal (d p) + 2 * Up p) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hI : ∀ p ∉ I, Real.exp (-(3 * Real.pi * Real.sqrt (rr p * (1 / 32)))) ≤ ρ) :
    Vol ≤ ENNReal.ofReal (∑ p ∈ I, co p * d p) + ENNReal.ofReal ρ * Sint (1 / 32) := by
  classical
  have h2 : Sint 2 ≠ ⊤ := Sint_fin (by norm_num)
  have h1 : Sint (1 / 2) ≤ ENNReal.ofReal (∑ p ∈ I, co p * d p) + ENNReal.ofReal ρ * Sint (1 / 32) + 2 * Sint 2 := by
    rw [Sint_half, Sint_two, Sint_series (by norm_num : (0 : ℝ) < 1 / 32),
      ENNReal.ofReal_sum_of_nonneg fun p hp => mul_nonneg (co_nonneg p) (hd p hp)]
    have e : ∑ p ∈ I, ENNReal.ofReal (co p * d p) = ∑' p, if p ∈ I then ENNReal.ofReal (co p * d p) else 0 := by
      rw [tsum_eq_sum (s := I) (fun p hp => if_neg hp)]
      exact sum_congr rfl fun p hp => (if_pos hp).symm
    rw [e, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun p => ?_
    split_ifs with hp
    · calc ENNReal.ofReal (co p) * Tp p ≤ ENNReal.ofReal (co p) * (ENNReal.ofReal (d p) + 2 * Up p) := by
            gcongr; exact h p hp
        _ = ENNReal.ofReal (co p * d p) + 2 * (ENNReal.ofReal (co p) * Up p) := by
            rw [ENNReal.ofReal_mul (co_nonneg p), mul_add, mul_left_comm (ENNReal.ofReal (co p)) 2]
        _ ≤ _ := by
            gcongr
            exact le_self_add
    · rw [zero_add]
      have hj : ENNReal.ofReal (jr p 0) ≤ ENNReal.ofReal ρ * ∑' k, jt (1 / 32) p k := by
        have h3 : jr p 0 ≤ ρ * Jf (rr p) (1 / 32) := by
          have h4 := Jf_ratio (rr_posR p) (by norm_num : (0 : ℝ) < 1 / 32)
          have e5 : jr p 0 = Jf (rr p) (16 * (1 / 32)) := by
            unfold jr; congr 1; norm_num
          rw [e5]
          exact h4.trans (mul_le_mul_of_nonneg_right (hI p hp) (Jf_nonneg _ _))
        refine (ENNReal.ofReal_le_ofReal h3).trans ?_
        rw [ENNReal.ofReal_mul hρ]
        gcongr
        have h6 := ENNReal.le_tsum (f := jt (1 / 32) p) 0
        refine le_trans (le_of_eq ?_) h6
        unfold jt
        congr 2
        norm_num
      calc ENNReal.ofReal (co p) * Tp p ≤ ENNReal.ofReal (co p) * (ENNReal.ofReal (jr p 0) + 2 * Up p) := by
            gcongr; exact row_le1 p
        _ ≤ ENNReal.ofReal (co p) * (ENNReal.ofReal ρ * ∑' k, jt (1 / 32) p k + 2 * Up p) := by gcongr
        _ = _ := by ring
  rw [Vol_rel] at h1
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) h2)).1 h1

lemma Sint_tail : Sint (1 / 32) ≤ 33 * Vol := by
  have hpi := Real.pi_gt_three
  have hε : Real.exp (-(3 * Real.pi * Real.sqrt 2)) ≤ 1 / 1056 := by
    have h1 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt' (by norm_num)]; norm_num
    have h2 : (12 : ℝ) ≤ 3 * Real.pi * Real.sqrt 2 := by nlinarith
    have h3 : Real.exp (-(3 * Real.pi * Real.sqrt 2)) ≤ Real.exp (-12) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-12) ≤ 1 / 1056 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have h5 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      have h6 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [h5]
      calc (1056 : ℝ) ≤ 2 ^ 12 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h6 12
    linarith
  have h1 : Sint 32 ≤ ENNReal.ofReal (1 / 1056) * Sint (1 / 32) := by
    rw [Sint_series (by norm_num : (0 : ℝ) < 32), Sint_series (by norm_num : (0 : ℝ) < 1 / 32), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [mul_left_comm]
    gcongr
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    unfold jt
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hk : (0 : ℝ) < 2 * ((k : ℝ) + 1) ^ 2 := by positivity
    have h4 := Jf_ratio (rr_posR p) hk
    rw [show (32 : ℝ) * ((k : ℝ) + 1) ^ 2 = 16 * (2 * ((k : ℝ) + 1) ^ 2) by ring]
    refine h4.trans (mul_le_mul ?_ (Jf_anti (rr_posR p) (by positivity) (by nlinarith [sq_nonneg ((k : ℝ) + 1)])) (Jf_nonneg _ _) (by norm_num))
    refine le_trans ?_ hε
    have hm : Real.sqrt 2 ≤ Real.sqrt (rr p * (2 * ((k : ℝ) + 1) ^ 2)) := by
      apply Real.sqrt_le_sqrt
      have r1 : (1 : ℝ) ≤ rr p := by exact_mod_cast rr_pos p
      have k1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      nlinarith
    gcongr
  have h := rel (t := 32) (by norm_num)
  have hf : Sint (1 / 32) ≠ ⊤ := Sint_fin (by norm_num)
  have hf' : Sint 32 ≠ ⊤ := Sint_fin (by norm_num)
  have hV := Vol_fin
  -- to reals
  obtain ⟨v, hv⟩ : ∃ x : NNReal, Vol = (x : ℝ≥0∞) := ⟨(Vol).toNNReal, (ENNReal.coe_toNNReal hV).symm⟩
  obtain ⟨s, hs⟩ : ∃ x : NNReal, Sint (1 / 32) = (x : ℝ≥0∞) := ⟨(Sint (1 / 32)).toNNReal, (ENNReal.coe_toNNReal hf).symm⟩
  obtain ⟨s', hs'⟩ : ∃ x : NNReal, Sint 32 = (x : ℝ≥0∞) := ⟨(Sint 32).toNNReal, (ENNReal.coe_toNNReal hf').symm⟩
  rw [hv, hs, hs'] at h
  rw [hs, hs'] at h1
  rw [hv, hs]
  have e32 : ENNReal.ofReal 32 = ((32 : NNReal) : ℝ≥0∞) := by norm_num
  have e33 : (33 : ℝ≥0∞) = ((33 : NNReal) : ℝ≥0∞) := by norm_num
  rw [e32] at h
  have h1' : (s' : ℝ) ≤ 1 / 1056 * s := by
    have := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this
    simpa using this
  have h' : (v : ℝ) + s = 32 * v + 32 * s' := by
    norm_cast at h
    exact_mod_cast h
  rw [e33]
  have : (s : ℝ) ≤ 33 * v := by
    have : (0 : ℝ) ≤ s := s.2
    have : (0 : ℝ) ≤ v := v.2
    nlinarith
  exact_mod_cast this


end T255

/-! ## Rational bounds for the exponential -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

noncomputable def rt (r : ℝ) := Real.exp (-(Real.pi * Real.sqrt (r/2)))
noncomputable def term (r : ℝ) := (2 / Real.sqrt r) * rt r / (1 + rt r)

lemma term_nonneg (r : ℝ) : 0 ≤ term r := by unfold term rt; positivity

noncomputable def tL (x : ℝ) : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040

noncomputable def tU (x : ℝ) : ℝ := tL x + x ^ 8 * 9 / 322560

lemma tL_eq (x : ℝ) : ∑ i ∈ range 8, x ^ i / (Nat.factorial i : ℝ) = tL x := by
  simp only [sum_range_succ, range_zero, sum_empty]
  unfold tL
  norm_num [Nat.factorial]

lemma exp_lo {z E q : ℝ} (hz : 0 < z) (hz1 : z ≤ 64) (hq : tU (z / 64) ≤ q) (hE : E * q ^ 64 ≤ 1) : E ≤ Real.exp (-z) := by
  have h1 := Real.exp_bound' (x := z / 64) (by positivity) (by linarith) (n := 8) (by norm_num)
  rw [tL_eq] at h1
  have h2 : Real.exp (z / 64) ≤ q := by
    refine h1.trans (le_trans (le_of_eq ?_) hq)
    unfold tU
    norm_num [Nat.factorial]
  have h3 : Real.exp z ≤ q ^ 64 := by
    have : Real.exp z = Real.exp (z / 64) ^ 64 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 64
  have hq0 : 0 < q ^ 64 := (Real.exp_pos z).trans_le h3
  rw [Real.exp_neg]
  calc E ≤ 1 / q ^ 64 := by rw [le_div_iff₀ hq0]; exact hE
    _ = (q ^ 64)⁻¹ := one_div _
    _ ≤ _ := inv_anti₀ (Real.exp_pos z) h3

lemma exp_hi {z E q : ℝ} (hz : 0 < z) (hq0 : 0 < q) (hq : q ≤ tL (z / 64)) (hE : 1 ≤ E * q ^ 64) : Real.exp (-z) ≤ E := by
  have h1 := Real.sum_le_exp_of_nonneg (x := z / 64) (by positivity) 8
  rw [tL_eq] at h1
  have h3 : q ^ 64 ≤ Real.exp z := by
    have : Real.exp z = Real.exp (z / 64) ^ 64 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    exact pow_le_pow_left₀ hq0.le (hq.trans h1) 64
  have hq1 : 0 < q ^ 64 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp z)⁻¹ ≤ (q ^ 64)⁻¹ := inv_anti₀ hq1 h3
    _ = 1 / q ^ 64 := (one_div _).symm
    _ ≤ E := by rw [div_le_iff₀ hq1]; exact hE

lemma rt_bounds {r lo hi a b z w u v q p x y : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (ha' : a ^ 2 ≤ r) (hb' : r ≤ b ^ 2)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ^ 2 ≤ r/2) (hv' : r/2 ≤ v ^ 2)
    (hz : 0 < z) (hw : 0 < w) (hz' : z ≤ 3.1415926 * u) (hw' : 3.1415927 * v ≤ w)
    (hw1 : w ≤ 64) (hq0 : 0 < q) (hq : q ≤ tL (z/64)) (hy : 1 ≤ y * q ^ 64)
    (hp : tU (w/64) ≤ p) (hx : x * p ^ 64 ≤ 1)
    (hxn : 0 < x) (hyn : 0 < y)
    (hlo : lo ≤ 2/b*x/(1+x)) (hhi : 2/a*y/(1+y) ≤ hi) :
    lo ≤ term r ∧ term r ≤ hi := by
  have lp : 3.1415926 ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have up : Real.pi ≤ 3.1415927 := by linarith [Real.pi_lt_d20]
  have ha1 : a ≤ Real.sqrt r := (Real.le_sqrt ha.le hr.le).2 ha'
  have hb1 : Real.sqrt r ≤ b := (Real.sqrt_le_left hb.le).2 hb'
  have hu1 : u ≤ Real.sqrt (r/2) := (Real.le_sqrt hu.le (by positivity)).2 hu'
  have hv1 : Real.sqrt (r/2) ≤ v := (Real.sqrt_le_left hv.le).2 hv'
  have hz1 : z ≤ Real.pi * Real.sqrt (r/2) := hz'.trans (by gcongr)
  have hw2 : Real.pi * Real.sqrt (r/2) ≤ w := le_trans (by gcongr) hw'
  have hx1 : x ≤ rt r := (exp_lo hw hw1 hp hx).trans (Real.exp_le_exp.2 (by linarith))
  have hy1 : rt r ≤ y := le_trans (Real.exp_le_exp.2 (neg_le_neg hz1)) (exp_hi hz hq0 hq hy)
  have hrt : 0 < rt r := Real.exp_pos _
  unfold term
  rw [mul_div_assoc (2 / b)] at hlo
  simp only [mul_div_assoc (2 / Real.sqrt r)]
  constructor
  · refine hlo.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · gcongr
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [mul_div_assoc (2 / a)] at hhi
    refine le_trans (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hhi
    · gcongr
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith


end T255

/-! ## Summing each Poisson row -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

open scoped ENNReal

/-- The two Poisson rows are geometric at weight 3/2. -/
lemma jr_eval (p : Fin 3 × ℕ) (k : ℕ) :
    jr p k = 2 / Real.sqrt (rr p) * rt (rr p) ^ (k+1) := by
  rw [jr, Jf_eq (rr_posR _) (by positivity)]
  unfold rt
  rw [← Real.exp_nat_mul, show (rr p : ℝ) * (1 / 2 * ((k : ℝ)+1) ^ 2) =
      (rr p : ℝ)/2 * ((k:ℝ)+1)^2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  congr 2; push_cast; ring

lemma geom_e {a x : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ x) (h1 : x < 1) :
    (∑' k : ℕ, ENNReal.ofReal (a * x ^ (k+1))) = ENNReal.ofReal (a * x / (1-x)) := by
  simp_rw [pow_succ', ← mul_assoc]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one h0 h1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

lemma Tp_eq (p : Fin 3 × ℕ) : Tp p = ENNReal.ofReal (term (rr p)) + 2 * Up p := by
  have h0 : 0 < rt (rr p) := Real.exp_pos _
  have h1 : rt (rr p) < 1 := by
    have := rr_posR p
    rw [rt, Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  have h2 : rt (rr p) ^ 2 < 1 := by nlinarith
  have h : ∀ k : ℕ, rt (rr p) ^ (2*k+1+1) = (rt (rr p) ^ 2) ^ (k+1) := by
    intro k
    rw [← pow_mul]; congr 1
  unfold Tp Up
  simp_rw [jt_jr, jr_eval, h]
  rw [geom_e (by positivity) h0.le h1, geom_e (by positivity) (sq_nonneg _) h2, two_mul]
  rw [← ENNReal.ofReal_add (by exact div_nonneg (by positivity) (by linarith)) (by exact div_nonneg (by positivity) (by linarith)),
    ← ENNReal.ofReal_add (term_nonneg _) (by exact add_nonneg (div_nonneg (by positivity) (by linarith)) (div_nonneg (by positivity) (by linarith)))]
  unfold term
  congr 1
  generalize 2 / Real.sqrt (rr p) = a
  generalize rt (rr p) = x at *
  rw [show 1 - x^2 = (1-x)*(1+x) by ring]
  have : 0 < 1-x := by linarith
  field_simp
  <;> ring


end T255

/-! ## Exact coefficient table -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

lemma row0_0 : C0 0 = 1 := by decide +kernel
lemma row0_1 : C0 1 = 1 := by decide +kernel
lemma row0_2 : C0 2 = -4 := by decide +kernel
lemma row0_3 : C0 3 = -3 := by decide +kernel
lemma row1_0 : C1 0 = 1 := by decide +kernel
lemma row1_1 : C1 1 = 2 := by decide +kernel
lemma row1_2 : C1 2 = -1 := by decide +kernel
lemma row1_3 : C1 3 = -2 := by decide +kernel
lemma row1_4 : C1 4 = 0 := by decide +kernel
lemma row1_5 : C1 5 = -4 := by decide +kernel
lemma row1_6 : C1 6 = -1 := by decide +kernel
lemma row1_7 : C1 7 = 2 := by decide +kernel
lemma row1_8 : C1 8 = -4 := by decide +kernel
lemma row1_9 : C1 9 = 2 := by decide +kernel
lemma row1_10 : C1 10 = 4 := by decide +kernel
lemma row1_11 : C1 11 = 2 := by decide +kernel
lemma row1_12 : C1 12 = 1 := by decide +kernel
lemma row1_13 : C1 13 = -2 := by decide +kernel
lemma row1_14 : C1 14 = 4 := by decide +kernel
lemma row1_15 : C1 15 = 2 := by decide +kernel
lemma row2_0 : C2 0 = 1 := by decide +kernel
lemma row2_1 : C2 1 = -1 := by decide +kernel
lemma row2_2 : C2 2 = -1 := by decide +kernel
lemma row2_3 : C2 3 = 0 := by decide +kernel

end T255

/-! ## Explicit bounds for the first rows -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

lemma bnd2 : 0.0585821421 ≤ term 2 ∧ term 2 ≤ 0.0585821488 := by
  apply rt_bounds (a := 1.41421356) (b := 1.41421357) (u := 1) (v := 1) (z := 3.1415926) (w := 3.1415927) (p := 1.0503121293) (q := 1.0503121275) (x := 0.0432139161) (y := 0.04321392084)
  all_goals norm_num [tU, tL]

lemma bnd18 : 0.000038039 ≤ term 18 ∧ term 18 ≤ 0.0000380391 := by
  apply rt_bounds (a := 4.24264068) (b := 4.24264069) (u := 3) (v := 3) (z := 9.4247778) (w := 9.4247781) (p := 1.1586576744) (q := 1.1586576689) (x := 0.000080699506) (y := 0.000080699531)
  all_goals norm_num [tU, tL]

lemma bnd34 : 0.0000008124 ≤ term 34 ∧ term 34 ≤ 0.0000008125 := by
  apply rt_bounds (a := 5.83095189) (b := 5.8309519) (u := 4.12310562) (v := 4.12310563) (z := 12.9531181) (w := 12.95311855) (p := 1.2243284351) (q := 1.2243284263) (x := 0.00000236882) (y := 0.000002368822)
  all_goals norm_num [tU, tL]

lemma bnd50 : 0.0000000426 ≤ term 50 ∧ term 50 ≤ 0.0000000427 := by
  apply rt_bounds (a := 7.07106781) (b := 7.07106782) (u := 5) (v := 5) (z := 15.707963) (w := 15.7079635) (p := 1.2781796659) (q := 1.2781796555) (x := 0.000000150701) (y := 0.000000150702)
  all_goals norm_num [tU, tL]

lemma bnd1 : 0.1956829773 ≤ term 1 ∧ term 1 ≤ 0.1956829981 := by
  apply rt_bounds (a := 1) (b := 1) (u := 0.70710678) (v := 0.70710679) (z := 2.22144142) (w := 2.22144153) (p := 1.0353194474) (q := 1.0353194455) (x := 0.108452658181) (y := 0.10845267092)
  all_goals norm_num [tU, tL]

lemma bnd5 : 0.0061839141 ≤ term 5 ∧ term 5 ≤ 0.0061839155 := by
  apply rt_bounds (a := 2.23606797) (b := 2.23606798) (u := 1.58113883) (v := 1.58113884) (z := 4.96729404) (w := 4.96729424) (p := 1.0807053962) (q := 1.0807053927) (x := 0.006961959939) (y := 0.006961961383)
  all_goals norm_num [tU, tL]

lemma bnd9 : 0.0008493285 ≤ term 9 ∧ term 9 ≤ 0.0008493288 := by
  apply rt_bounds (a := 3) (b := 3) (u := 2.12132034) (v := 2.12132035) (z := 6.66432428) (w := 6.66432453) (p := 1.109744791) (q := 1.1097447865) (x := 0.001275617969) (y := 0.001275618301)
  all_goals norm_num [tU, tL]

lemma bnd13 : 0.0001842566 ≤ term 13 ∧ term 13 ≤ 0.0001842567 := by
  apply rt_bounds (a := 3.60555127) (b := 3.60555128) (u := 2.54950975) (v := 2.54950976) (z := 8.00952096) (w := 8.00952126) (p := 1.1333170438) (q := 1.1333170384) (x := 0.000332283757) (y := 0.000332283859)
  all_goals norm_num [tU, tL]

lemma bnd17 : 0.000051045 ≤ term 17 ∧ term 17 ≤ 0.0000510451 := by
  apply rt_bounds (a := 4.12310562) (b := 4.12310563) (u := 2.91547594) (v := 2.91547595) (z := 9.15923763) (w := 9.15923797) (p := 1.1538602882) (q := 1.1538602819) (x := 0.000105243065) (y := 0.000105243103)
  all_goals norm_num [tU, tL]

lemma bnd21 : 0.0000165508 ≤ term 21 ∧ term 21 ≤ 0.0000165509 := by
  apply rt_bounds (a := 4.58257569) (b := 4.5825757) (u := 3.24037034) (v := 3.24037035) (z := 10.17992348) (w := 10.17992384) (p := 1.172409825) (q := 1.1724098183) (x := 0.000037924096) (y := 0.000037924111)
  all_goals norm_num [tU, tL]

lemma bnd25 : 0.0000060014 ≤ term 25 ∧ term 25 ≤ 0.0000060015 := by
  apply rt_bounds (a := 5) (b := 5) (u := 3.5355339) (v := 3.53553391) (z := 11.10720713) (w := 11.10720753) (p := 1.1895203013) (q := 1.1895202937) (x := 0.000015003792) (y := 0.000015003799)
  all_goals norm_num [tU, tL]

lemma bnd29 : 0.0000023683 ≤ term 29 ∧ term 29 ≤ 0.0000023684 := by
  apply rt_bounds (a := 5.3851648) (b := 5.38516481) (u := 3.80788655) (v := 3.80788656) (z := 11.9628282) (w := 11.96282862) (p := 1.205529871) (q := 1.2055298629) (x := 0.000006376899) (y := 0.000006376902)
  all_goals norm_num [tU, tL]

lemma bnd33 : 0.0000009991 ≤ term 33 ∧ term 33 ≤ 0.0000009992 := by
  apply rt_bounds (a := 5.74456264) (b := 5.74456265) (u := 4.0620192) (v := 4.06201921) (z := 12.76120945) (w := 12.7612099) (p := 1.220662696) (q := 1.2206626873) (x := 0.000002869967) (y := 0.000002869969)
  all_goals norm_num [tU, tL]

lemma bnd37 : 0.0000004451 ≤ term 37 ∧ term 37 ≤ 0.0000004452 := by
  apply rt_bounds (a := 6.08276253) (b := 6.08276254) (u := 4.30116263) (v := 4.30116264) (z := 13.51250068) (w := 13.51250116) (p := 1.2350764002) (q := 1.2350763907) (x := 0.000001353927) (y := 0.000001353928)
  all_goals norm_num [tU, tL]

lemma bnd41 : 0.0000002075 ≤ term 41 ∧ term 41 ≤ 0.0000002076 := by
  apply rt_bounds (a := 6.40312423) (b := 6.40312424) (u := 4.52769256) (v := 4.52769257) (z := 14.22416544) (w := 14.22416593) (p := 1.2488867977) (q := 1.2488867879) (x := 0.000000664543) (y := 0.000000664544)
  all_goals norm_num [tU, tL]

lemma bnd45 : 0.0000001006 ≤ term 45 ∧ term 45 ≤ 0.0000001007 := by
  apply rt_bounds (a := 6.70820393) (b := 6.70820394) (u := 4.74341649) (v := 4.7434165) (z := 14.90188214) (w := 14.90188265) (p := 1.2621819334) (q := 1.262181923) (x := 0.000000337438) (y := 0.000000337439)
  all_goals norm_num [tU, tL]

lemma bnd49 : 0.0000000504 ≤ term 49 ∧ term 49 ≤ 0.0000000505 := by
  apply rt_bounds (a := 7) (b := 7) (u := 4.94974746) (v := 4.94974747) (z := 15.55008999) (w := 15.55009052) (p := 1.2750305823) (q := 1.2750305713) (x := 0.000000176474) (y := 0.000000176475)
  all_goals norm_num [tU, tL]

lemma bnd53 : 0.000000026 ≤ term 53 ∧ term 53 ≤ 0.0000000261 := by
  apply rt_bounds (a := 7.28010988) (b := 7.28010989) (u := 5.14781507) (v := 5.14781508) (z := 16.17233773) (w := 16.17233828) (p := 1.2874876814) (q := 1.2874876698) (x := 0.00000009472) (y := 0.000000094721)
  all_goals norm_num [tU, tL]

lemma bnd57 : 0.0000000137 ≤ term 57 ∧ term 57 ≤ 0.0000000138 := by
  apply rt_bounds (a := 7.54983443) (b := 7.54983444) (u := 5.33853912) (v := 5.33853913) (z := 16.77151499) (w := 16.77151556) (p := 1.2995979283) (q := 1.299597916) (x := 0.000000052026) (y := 0.000000052027)
  all_goals norm_num [tU, tL]

lemma bnd61 : 0.0000000074 ≤ term 61 ∧ term 61 ≤ 0.0000000075 := by
  apply rt_bounds (a := 7.81024967) (b := 7.81024968) (u := 5.5226805) (v := 5.52268051) (z := 17.35001219) (w := 17.35001278) (p := 1.3113982702) (q := 1.3113982572) (x := 0.000000029173) (y := 0.000000029174)
  all_goals norm_num [tU, tL]

lemma bnd6 : 0.0035229562 ≤ term 6 ∧ term 6 ≤ 0.0035229571 := by
  apply rt_bounds (a := 2.44948974) (b := 2.44948975) (u := 1.7320508) (v := 1.73205081) (z := 5.44139797) (w := 5.44139819) (p := 1.0887408519) (q := 1.0887408481) (x := 0.004333420076) (y := 0.004333421045)
  all_goals norm_num [tU, tL]

lemma bnd22 : 0.0000127256 ≤ term 22 ∧ term 22 ≤ 0.0000127257 := by
  apply rt_bounds (a := 4.69041575) (b := 4.69041576) (u := 3.31662479) (v := 3.3166248) (z := 10.41948389) (w := 10.41948427) (p := 1.176806533) (q := 1.1768065259) (x := 0.000029845267) (y := 0.000029845279)
  all_goals norm_num [tU, tL]

lemma bnd38 : 0.0000003664 ≤ term 38 ∧ term 38 ≤ 0.0000003665 := by
  apply rt_bounds (a := 6.164414) (b := 6.16441401) (u := 4.35889894) (v := 4.35889895) (z := 13.69388465) (w := 13.69388513) (p := 1.2385817254) (q := 1.2385817159) (x := 0.000001129331) (y := 0.000001129332)
  all_goals norm_num [tU, tL]

lemma bnd54 : 0.0000000221 ≤ term 54 ∧ term 54 ≤ 0.0000000222 := by
  apply rt_bounds (a := 7.34846922) (b := 7.34846923) (u := 5.19615242) (v := 5.19615243) (z := 16.32419399) (w := 16.32419455) (p := 1.2905462004) (q := 1.2905461885) (x := 0.000000081375) (y := 0.000000081376)
  all_goals norm_num [tU, tL]

lemma tail_exp {r : ℕ} (hr : 65 ≤ r) : Real.exp (-(3 * Real.pi * Real.sqrt ((r : ℝ) * (1 / 32)))) ≤ 2 / 1000000 := by
  have hpi := Real.pi_gt_d20
  have h1 : (1.42 : ℝ) ≤ Real.sqrt ((r : ℝ) * (1 / 32)) := by
    rw [Real.le_sqrt' (by norm_num)]
    have : (65 : ℝ) ≤ r := by exact_mod_cast hr
    norm_num
    linarith
  have h2 : (13.3 : ℝ) ≤ 3 * Real.pi * Real.sqrt ((r : ℝ) * (1 / 32)) := by nlinarith
  have h3 : Real.exp (-(3 * Real.pi * Real.sqrt ((r : ℝ) * (1 / 32)))) ≤ Real.exp (-13.3) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-13.3) ≤ 2e-6 :=
    exp_hi (q := 1.23) (by norm_num) (by norm_num) (by norm_num [tL]) (by norm_num)
  have h6 := h3.trans h4
  linarith


end T255

/-! ## Two-sided volume certificate -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

open scoped ENNReal
def IX : Finset (Fin 3 × ℕ) := ({0} ×ˢ range 4) ∪ ({1} ×ˢ range 16) ∪ ({2} ×ˢ range 4)

lemma IX_mem (p : Fin 3 × ℕ) : p ∈ IX ↔ rr p ≤ 64 := by
  obtain ⟨j, n⟩ := p
  unfold IX
  simp only [mem_union, mem_product, mem_singleton, mem_range]
  match j with
  | 0 =>
    change _ ↔ 16 * n + 2 ≤ 64
    simp; omega
  | 1 =>
    change _ ↔ 4 * n + 1 ≤ 64
    simp; omega
  | 2 =>
    change _ ↔ 16 * n + 6 ≤ 64
    simp; omega

lemma IX_sum (f : Fin 3 × ℕ → ℝ) : ∑ p ∈ IX, f p = ∑ n ∈ range 4, f (0, n) + ∑ n ∈ range 16, f (1, n) + ∑ n ∈ range 4, f (2, n) := by
  unfold IX
  rw [sum_union, sum_union, sum_product, sum_product, sum_product, sum_singleton, sum_singleton, sum_singleton]
  · rw [Finset.disjoint_left]
    rintro ⟨j, n⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)
  · rw [Finset.disjoint_left]
    rintro ⟨j, n⟩ h1 h2
    simp only [mem_union, mem_product, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> (rw [h1.1] at h2; exact absurd h2.1 (by decide))

lemma rr0 (n : ℕ) : rr (0, n) = 16 * n + 2 := rfl
lemma rr1 (n : ℕ) : rr (1, n) = 4 * n + 1 := rfl
lemma rr2 (n : ℕ) : rr (2, n) = 16 * n + 6 := rfl

lemma c0_0 : co (0, 0) * term (rr (0,0)) = 1 * term 2 := by
  change ((C0 0) : ℝ) ^ 2 * term 2 = _
  rw [row0_0]
  norm_num
lemma c0_1 : co (0, 1) * term (rr (0,1)) = 1 * term 18 := by
  change ((C0 1) : ℝ) ^ 2 * term 18 = _
  rw [row0_1]
  norm_num
lemma c0_2 : co (0, 2) * term (rr (0,2)) = 16 * term 34 := by
  change ((C0 2) : ℝ) ^ 2 * term 34 = _
  rw [row0_2]
  norm_num
lemma c0_3 : co (0, 3) * term (rr (0,3)) = 9 * term 50 := by
  change ((C0 3) : ℝ) ^ 2 * term 50 = _
  rw [row0_3]
  norm_num
lemma c1_0 : co (1, 0) * term (rr (1,0)) = 1 * term 1 := by
  rw [show rr (1,0) = 1 by rfl, Nat.cast_one]
  change ((C1 0) : ℝ) ^ 2 * term 1 = _
  rw [row1_0]
  norm_num
lemma c1_1 : co (1, 1) * term (rr (1,1)) = 4 * term 5 := by
  change ((C1 1) : ℝ) ^ 2 * term 5 = _
  rw [row1_1]
  norm_num
lemma c1_2 : co (1, 2) * term (rr (1,2)) = 1 * term 9 := by
  change ((C1 2) : ℝ) ^ 2 * term 9 = _
  rw [row1_2]
  norm_num
lemma c1_3 : co (1, 3) * term (rr (1,3)) = 4 * term 13 := by
  change ((C1 3) : ℝ) ^ 2 * term 13 = _
  rw [row1_3]
  norm_num
lemma c1_4 : co (1, 4) * term (rr (1,4)) = 0 * term 17 := by
  change ((C1 4) : ℝ) ^ 2 * term 17 = _
  rw [row1_4]
  norm_num
lemma c1_5 : co (1, 5) * term (rr (1,5)) = 16 * term 21 := by
  change ((C1 5) : ℝ) ^ 2 * term 21 = _
  rw [row1_5]
  norm_num
lemma c1_6 : co (1, 6) * term (rr (1,6)) = 1 * term 25 := by
  change ((C1 6) : ℝ) ^ 2 * term 25 = _
  rw [row1_6]
  norm_num
lemma c1_7 : co (1, 7) * term (rr (1,7)) = 4 * term 29 := by
  change ((C1 7) : ℝ) ^ 2 * term 29 = _
  rw [row1_7]
  norm_num
lemma c1_8 : co (1, 8) * term (rr (1,8)) = 16 * term 33 := by
  change ((C1 8) : ℝ) ^ 2 * term 33 = _
  rw [row1_8]
  norm_num
lemma c1_9 : co (1, 9) * term (rr (1,9)) = 4 * term 37 := by
  change ((C1 9) : ℝ) ^ 2 * term 37 = _
  rw [row1_9]
  norm_num
lemma c1_10 : co (1, 10) * term (rr (1,10)) = 16 * term 41 := by
  change ((C1 10) : ℝ) ^ 2 * term 41 = _
  rw [row1_10]
  norm_num
lemma c1_11 : co (1, 11) * term (rr (1,11)) = 4 * term 45 := by
  change ((C1 11) : ℝ) ^ 2 * term 45 = _
  rw [row1_11]
  norm_num
lemma c1_12 : co (1, 12) * term (rr (1,12)) = 1 * term 49 := by
  change ((C1 12) : ℝ) ^ 2 * term 49 = _
  rw [row1_12]
  norm_num
lemma c1_13 : co (1, 13) * term (rr (1,13)) = 4 * term 53 := by
  change ((C1 13) : ℝ) ^ 2 * term 53 = _
  rw [row1_13]
  norm_num
lemma c1_14 : co (1, 14) * term (rr (1,14)) = 16 * term 57 := by
  change ((C1 14) : ℝ) ^ 2 * term 57 = _
  rw [row1_14]
  norm_num
lemma c1_15 : co (1, 15) * term (rr (1,15)) = 4 * term 61 := by
  change ((C1 15) : ℝ) ^ 2 * term 61 = _
  rw [row1_15]
  norm_num
lemma c2_0 : co (2, 0) * term (rr (2,0)) = 4 * term 6 := by
  change 4 * ((C2 0) : ℝ) ^ 2 * term 6 = _
  rw [row2_0]
  norm_num
lemma c2_1 : co (2, 1) * term (rr (2,1)) = 4 * term 22 := by
  change 4 * ((C2 1) : ℝ) ^ 2 * term 22 = _
  rw [row2_1]
  norm_num
lemma c2_2 : co (2, 2) * term (rr (2,2)) = 4 * term 38 := by
  change 4 * ((C2 2) : ℝ) ^ 2 * term 38 = _
  rw [row2_2]
  norm_num
lemma c2_3 : co (2, 3) * term (rr (2,3)) = 0 * term 54 := by
  change 4 * ((C2 3) : ℝ) ^ 2 * term 54 = _
  rw [row2_3]
  norm_num

set_option maxHeartbeats 1500000 in
theorem finite_eval :
    0.295084 ≤ ∑ p ∈ IX, co p * term (rr p) ∧ ∑ p ∈ IX, co p * term (rr p) ≤ 0.295086 := by
  rw [IX_sum]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, c0_0, c0_1, c0_2, c0_3, c1_0, c1_1, c1_2, c1_3, c1_4, c1_5, c1_6, c1_7, c1_8, c1_9, c1_10, c1_11, c1_12, c1_13, c1_14, c1_15, c2_0, c2_1, c2_2, c2_3]
  constructor <;> linarith only [bnd2, bnd18, bnd34, bnd50, bnd1, bnd5, bnd9, bnd13, bnd17, bnd21, bnd25, bnd29, bnd33, bnd37, bnd41, bnd45, bnd49, bnd53, bnd57, bnd61, bnd6, bnd22, bnd38, bnd54]

theorem Vol_bounds : 0.295084 ≤ Vol.toReal ∧ Vol.toReal ≤ 0.295107 := by
  have sum := finite_eval
  have h1 := Vol_lower IX (fun p => term (rr p)) (fun p _ => term_nonneg _) (fun p _ => (Tp_eq p).ge)
  have h2 := Vol_upper IX (fun p => term (rr p)) (fun p _ => term_nonneg _) (fun p _ => (Tp_eq p).le)
    (2 / 1000000) (by norm_num) (fun p hp => tail_exp (by have h := mt (IX_mem p).2 hp; omega))
  have h3 := h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left Sint_tail (by positivity)))
  have h4 := Vol_fin
  have nn : 0 ≤ ∑ p ∈ IX, co p * term (rr p) :=
    sum_nonneg fun p _ => mul_nonneg (co_nonneg _) (term_nonneg _)
  have lo := (ENNReal.ofReal_le_iff_le_toReal h4).1 h1
  have hi := ENNReal.toReal_mono (by finiteness) h3
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal nn,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_mul] at hi
  norm_num at hi
  constructor <;> linarith


end T255

/-! ## Karamata's theorem at exponent 3/2 -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups


section Karamata

variable {b : ℕ → ℝ}

noncomputable def Lam (b : ℕ → ℝ) (g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, b k * Real.exp (-(k * σ)) * g (Real.exp (-(k * σ)))

noncomputable def Ig (g : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * g (Real.exp (-t)) * t ^ (1 / 2 : ℝ)

lemma gam (r : ℝ) (hr : 0 < r) : ∫ t in Set.Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-(r * t)) =
    (1 / r) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hr
  norm_num at this ⊢
  exact this

lemma gam_int : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ) * Real.exp (-t)) (Set.Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 3 / 2) (by norm_num)
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [mul_comm]; norm_num

lemma exp_mem {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

lemma bdd (g : ℝ → ℝ) (hg : Continuous g) : ∃ K, 0 ≤ K ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hg.continuousOn
  exact ⟨K, (norm_nonneg _).trans (hK 0 (by simp)), hK⟩

lemma Ig_int (g : ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * g (Real.exp (-t)) * t ^ (1 / 2 : ℝ)) (Set.Ioi 0) := by
  obtain ⟨K, hK0, hK⟩ := bdd g hg
  refine Integrable.mono' (gam_int.const_mul K) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have : Continuous fun t : ℝ => t ^ (1 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
    fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t (ht : 0 < t) => ?_
    have := hK _ (exp_mem ht.le)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    have h1 := Real.exp_pos (-t)
    have h2 := Real.rpow_nonneg ht.le (1 / 2)
    calc Real.exp (-t) * |g (Real.exp (-t))| * t ^ (1 / 2 : ℝ) ≤ Real.exp (-t) * K * t ^ (1 / 2 : ℝ) := by gcongr
      _ = K * (t ^ (1 / 2 : ℝ) * Real.exp (-t)) := by ring

lemma Lam_sum (hb : ∀ k, 0 ≤ b k) (hs : ∀ σ, 0 < σ → Summable fun k : ℕ => b k * Real.exp (-(k * σ)))
    (g : ℝ → ℝ) (hg : Continuous g) {σ : ℝ} (hσ : 0 < σ) :
    Summable fun k : ℕ => b k * Real.exp (-(k * σ)) * g (Real.exp (-(k * σ))) := by
  obtain ⟨K, hK0, hK⟩ := bdd g hg
  refine Summable.of_norm_bounded ((hs σ hσ).mul_right K) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hb k) (Real.exp_pos _).le)]
  have h1 : 0 ≤ (k : ℝ) * σ := by positivity
  exact mul_le_mul_of_nonneg_left (hK _ (exp_mem h1)) (mul_nonneg (hb k) (Real.exp_pos _).le)

variable (hb : ∀ k, 0 ≤ b k) (hs : ∀ σ, 0 < σ → Summable fun k : ℕ => b k * Real.exp (-(k * σ)))
  {C : ℝ} (hC : Tendsto (fun σ : ℝ => σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, b k * Real.exp (-(k * σ)))
    (𝓝[>] 0) (𝓝 C))

include hb hs hC

lemma Lam_poly (p : Polynomial ℝ) : Tendsto (Lam b fun x => p.eval x) (𝓝[>] 0)
    (𝓝 (C / Real.Gamma (3 / 2) * Ig fun x => p.eval x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e1 : Ig (fun x => (p + q).eval x) = Ig (fun x => p.eval x) + Ig (fun x => q.eval x) := by
      unfold Ig
      rw [← integral_add (Ig_int _ p.continuous) (Ig_int _ q.continuous)]
      congr 1; ext t
      simp only [Polynomial.eval_add]; ring
    rw [e1, mul_add]
    refine (hp.add hq).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    unfold Lam
    rw [← mul_add, ← (Lam_sum hb hs _ p.continuous hσ).tsum_add (Lam_sum hb hs _ q.continuous hσ)]
    congr 2; ext k
    simp only [Polynomial.eval_add]; ring
  | monomial n a =>
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have e1 : Ig (fun x => (Polynomial.monomial n a).eval x) =
        a * ((1 / ((n : ℝ) + 1)) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)) := by
      rw [← gam _ hn, ← integral_const_mul]
      unfold Ig
      congr 1; ext t
      simp only [Polynomial.eval_monomial]
      rw [← Real.exp_nat_mul]
      rw [show Real.exp (-t) * (a * Real.exp (n * -t)) * t ^ (1 / 2 : ℝ) =
        a * (t ^ (1 / 2 : ℝ) * (Real.exp (-t) * Real.exp (n * -t))) by ring, ← Real.exp_add]
      congr 4; ring
    have e2 : C / Real.Gamma (3 / 2) * Ig (fun x => (Polynomial.monomial n a).eval x) =
        (a * (1 / ((n : ℝ) + 1)) ^ (3 / 2 : ℝ)) * C := by
      rw [e1]; field_simp
    rw [e2]
    have hlin : Tendsto (fun ε : ℝ => ((n : ℝ) + 1) * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => ((n : ℝ) + 1) * ε) (𝓝 0) (𝓝 (((n : ℝ) + 1) * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
        exact mul_pos hn hε
    refine Tendsto.congr' ?_ ((hC.comp hlin).const_mul (a * (1 / ((n : ℝ) + 1)) ^ (3 / 2 : ℝ)))
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    simp only [Function.comp]
    unfold Lam
    rw [Real.mul_rpow hn.le hσ.le, one_div, Real.inv_rpow hn.le]
    have hne : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    have e3 : ∑' k : ℕ, b k * Real.exp (-(k * σ)) * (Polynomial.monomial n a).eval (Real.exp (-(k * σ))) =
        a * ∑' k : ℕ, b k * Real.exp (-(k * (((n : ℝ) + 1) * σ))) := by
      rw [← tsum_mul_left]
      congr 1; ext k
      simp only [Polynomial.eval_monomial]
      rw [← Real.exp_nat_mul]
      rw [show b k * Real.exp (-(k * σ)) * (a * Real.exp (n * -(k * σ))) =
        a * (b k * (Real.exp (-(k * σ)) * Real.exp (n * -(k * σ)))) by ring, ← Real.exp_add]
      congr 3; ring_nf
    rw [e3]
    generalize (∑' k : ℕ, b k * Real.exp (-(k * (((n : ℝ) + 1) * σ)))) = S
    field_simp

lemma Lam_cont (g : ℝ → ℝ) (hg : Continuous g) : Tendsto (Lam b g) (𝓝[>] 0)
    (𝓝 (C / Real.Gamma (3 / 2) * Ig g)) := by
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hC0 : 0 ≤ C := by
    refine ge_of_tendsto hC ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    exact mul_nonneg (Real.rpow_nonneg hσ.le _) (tsum_nonneg fun k => mul_nonneg (hb k) (Real.exp_pos _).le)
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η / (4 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn δ hδ0
  have h1 := Lam_poly hb hs hC p
  rw [Metric.tendsto_nhds] at h1
  have h2 : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, b k * Real.exp (-(k * σ)) < C + 1 :=
    hC.eventually (eventually_lt_nhds (by linarith))
  have h3 : |Ig (fun x => p.eval x) - Ig g| ≤ δ * Real.Gamma (3 / 2) := by
    have e1 : δ * Real.Gamma (3 / 2) = ∫ t in Set.Ioi (0 : ℝ), δ * (t ^ (1 / 2 : ℝ) * Real.exp (-t)) := by
      rw [integral_const_mul]
      have := gam 1 one_pos
      simp only [one_mul, div_one, Real.one_rpow] at this
      rw [this]
    rw [e1]
    unfold Ig
    rw [← integral_sub (Ig_int _ p.continuous) (Ig_int _ hg)]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (gam_int.const_mul δ) ?_)
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t (ht : 0 < t) => ?_
    have := (hp _ (exp_mem ht.le)).le
    rw [← sub_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    have h1 := Real.exp_pos (-t)
    have h2 := Real.rpow_nonneg ht.le (1 / 2)
    calc _ ≤ Real.exp (-t) * δ * t ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by ring
  filter_upwards [h1 (η / 4) (by positivity), h2, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)]
    with σ k1 k2 (hσ : 0 < σ)
  have h4 : |Lam b g σ - Lam b (fun x => p.eval x) σ| ≤ δ * (C + 1) := by
    unfold Lam
    rw [← mul_sub, ← (Lam_sum hb hs _ hg hσ).tsum_sub (Lam_sum hb hs _ p.continuous hσ), abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hσ.le _)]
    have e2 : |∑' k : ℕ, (b k * Real.exp (-(k * σ)) * g (Real.exp (-(k * σ))) -
        b k * Real.exp (-(k * σ)) * p.eval (Real.exp (-(k * σ))))| ≤ ∑' k : ℕ, δ * (b k * Real.exp (-(k * σ))) := by
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded ((hs σ hσ).mul_left δ).hasSum fun k => ?_
      have hk : 0 ≤ (k : ℝ) * σ := by positivity
      have := (hp _ (exp_mem hk)).le
      rw [abs_sub_comm] at this
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hb k) (Real.exp_pos _).le), mul_comm]
      exact mul_le_mul_of_nonneg_right this (mul_nonneg (hb k) (Real.exp_pos _).le)
    rw [tsum_mul_left] at e2
    calc _ ≤ σ ^ (3 / 2 : ℝ) * (δ * ∑' k : ℕ, b k * Real.exp (-(k * σ))) :=
          mul_le_mul_of_nonneg_left e2 (Real.rpow_nonneg hσ.le _)
      _ = δ * (σ ^ (3 / 2 : ℝ) * ∑' k : ℕ, b k * Real.exp (-(k * σ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k2.le hδ0.le
  have h5 : δ * (C + 1) = η / 4 := by rw [hδ]; field_simp
  have h6 : |C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x) - C / Real.Gamma (3 / 2) * Ig g| ≤ η / 4 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ C / Real.Gamma (3 / 2) * (δ * Real.Gamma (3 / 2)) := by gcongr
      _ = C * δ := by field_simp
      _ ≤ δ * (C + 1) := by nlinarith
      _ = _ := h5
  rw [Real.dist_eq] at k1 ⊢
  have e : Lam b g σ - C / Real.Gamma (3 / 2) * Ig g = (Lam b g σ - Lam b (fun x => p.eval x) σ) +
    (Lam b (fun x => p.eval x) σ - C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x)) +
    (C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x) - C / Real.Gamma (3 / 2) * Ig g) := by ring
  rw [e]
  have := abs_add_three (Lam b g σ - Lam b (fun x => p.eval x) σ)
    (Lam b (fun x => p.eval x) σ - C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x))
    (C / Real.Gamma (3 / 2) * Ig (fun x => p.eval x) - C / Real.Gamma (3 / 2) * Ig g)
  linarith

omit hb hs hC in
/-- ramp -/
lemma sqrt_int (u : ℝ) (hu : 0 ≤ u) : ∫ t in Set.Ioc (0 : ℝ) u, t ^ (1 / 2 : ℝ) = 2 / 3 * u ^ (3 / 2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le hu, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

omit hb hs hC in
lemma sqrt_on (u : ℝ) : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Set.Ioc 0 u) := by
  have : Continuous fun t : ℝ => t ^ (1 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  exact (this.integrableOn_Icc (a := 0) (b := u)).mono_set Set.Ioc_subset_Icc_self

noncomputable def rmp (c δ t : ℝ) : ℝ := max 0 (min 1 ((c - t) / δ))

noncomputable def gr (c δ x : ℝ) : ℝ :=
  rmp c δ (-Real.log (max x (Real.exp (-3)))) / max x (Real.exp (-3))

omit hb hs hC in
lemma gr_cont (c δ : ℝ) : Continuous (gr c δ) := by
  unfold gr rmp
  have h1 : ∀ x : ℝ, max x (Real.exp (-3)) ≠ 0 := fun x => (lt_max_of_lt_right (Real.exp_pos _)).ne'
  have h2 : Continuous fun x : ℝ => max x (Real.exp (-3)) := by fun_prop
  have h3 : Continuous fun x : ℝ => Real.log (max x (Real.exp (-3))) := h2.log h1
  exact Continuous.div (by fun_prop) h2 h1

omit hb hs hC in
lemma rmp_nonneg (c δ t : ℝ) : 0 ≤ rmp c δ t := le_max_left _ _

omit hb hs hC in
lemma rmp_le (c δ t : ℝ) : rmp c δ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

omit hb hs hC in
lemma rmp_zero {c δ t : ℝ} (hδ : 0 < δ) (h : c ≤ t) : rmp c δ t = 0 := by
  unfold rmp
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

omit hb hs hC in
lemma rmp_one {c δ t : ℝ} (hδ : 0 < δ) (h : t ≤ c - δ) : rmp c δ t = 1 := by
  unfold rmp
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ hδ]; linarith

omit hb hs hC in
lemma gr_exp {c δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 3) (t : ℝ) :
    Real.exp (-t) * gr c δ (Real.exp (-t)) = rmp c δ t := by
  unfold gr
  rcases le_total t 3 with h | h
  · rw [max_eq_left (Real.exp_le_exp.2 (by linarith)), Real.log_exp, neg_neg]
    have := (Real.exp_pos (-t)).ne'
    field_simp
  · rw [max_eq_right (Real.exp_le_exp.2 (by linarith)), Real.log_exp, neg_neg,
      rmp_zero hδ hc, rmp_zero hδ (hc.trans h)]
    simp

omit hb hs hC in
lemma Ig_le {c δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 3) (hc0 : 0 ≤ c) : Ig (gr c δ) ≤ 2 / 3 * c ^ (3 / 2 : ℝ) := by
  have h1 : Ig (gr c δ) = ∫ t in Set.Ioc (0 : ℝ) c, rmp c δ t * t ^ (1 / 2 : ℝ) := by
    unfold Ig
    simp_rw [gr_exp hδ hc]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => ht.1) fun t ht => ?_
    have : c ≤ t := by
      by_contra hh
      exact ht.2 ⟨ht.1, (not_le.1 hh).le⟩
    rw [rmp_zero hδ this, zero_mul]
  rw [h1, ← sqrt_int c hc0]
  refine setIntegral_mono_on ?_ (sqrt_on c) measurableSet_Ioc fun t ht => ?_
  · have h2 := (Ig_int (gr c δ) (gr_cont c δ)).mono_set (fun t (ht : t ∈ Set.Ioc (0 : ℝ) c) => ht.1)
    simpa only [gr_exp hδ hc] using h2
  · have := rmp_le c δ t
    have h3 := Real.rpow_nonneg ht.1.le (1 / 2)
    nlinarith

omit hb hs hC in
lemma le_Ig {c δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 3) (hc0 : 0 ≤ c - δ) : 2 / 3 * (c - δ) ^ (3 / 2 : ℝ) ≤ Ig (gr c δ) := by
  rw [← sqrt_int (c - δ) hc0]
  have h2 := Ig_int (gr c δ) (gr_cont c δ)
  unfold Ig
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set h2 ?_ (Eventually.of_forall
    (fun t (ht : t ∈ Set.Ioc (0 : ℝ) (c - δ)) => ht.1)))
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [gr_exp hδ hc, rmp_one hδ ht.2, one_mul]
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t (ht : 0 < t) => ?_
    rw [gr_exp hδ hc]
    exact mul_nonneg (rmp_nonneg _ _ _) (Real.rpow_nonneg ht.le _)

theorem karamata : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, b k) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop
    (𝓝 (C / Real.Gamma (3 / 2) * (2 / 3))) := by
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hC0 : 0 ≤ C := by
    refine ge_of_tendsto hC ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    exact mul_nonneg (Real.rpow_nonneg hσ.le _) (tsum_nonneg fun k => mul_nonneg (hb k) (Real.exp_pos _).le)
  set D := C / Real.Gamma (3 / 2) with hD
  have hD0 : 0 ≤ D := by positivity
  -- pass to range (n+1)
  have hsig : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos one_pos this
  have hpow : ∀ n : ℕ, 0 < n → (1 / (n : ℝ)) ^ (3 / 2 : ℝ) = 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro n _
    rw [Real.div_rpow zero_le_one (Nat.cast_nonneg n), Real.one_rpow]
  have hLamr : ∀ (c δ : ℝ), 0 < δ → c ≤ 3 → ∀ n : ℕ, 0 < n → Lam b (gr c δ) (1 / n) =
      (1 / (n : ℝ) ^ (3 / 2 : ℝ)) * ∑' k : ℕ, b k * rmp c δ (k / n) := by
    intro c δ hδ hc n hn
    unfold Lam
    rw [hpow n hn]
    congr 2; ext k
    rw [mul_assoc, gr_exp hδ hc, mul_one_div]
  have hsr : ∀ (c δ : ℝ), 0 < δ → c ≤ 3 → ∀ n : ℕ, 0 < n → Summable fun k : ℕ => b k * rmp c δ (k / n) := by
    intro c δ hδ hc n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := Lam_sum hb hs (gr c δ) (gr_cont c δ) (σ := 1 / n) (by positivity)
    refine this.congr fun k => ?_
    rw [mul_assoc, gr_exp hδ hc, mul_one_div]
  -- upper
  have hup : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ n : ℕ, 0 < n →
      (∑ k ∈ Icc 1 n, b k) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ Lam b (gr (1 + δ) δ) (1 / n) := by
    intro δ hδ hδ1 n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hLamr _ _ hδ (by linarith) n hn, div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e1 : ∑ k ∈ Icc 1 n, b k = ∑ k ∈ Icc 1 n, b k * rmp (1 + δ) δ (k / n) := by
      refine sum_congr rfl fun k hk => ?_
      rw [rmp_one hδ, mul_one]
      have : (k : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hk).2
      have : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact this
      linarith
    rw [e1]
    exact (hsr _ _ hδ (by linarith) n hn).sum_le_tsum _ fun k _ => mul_nonneg (hb k) (rmp_nonneg _ _ _)
  -- lower
  have hlo : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ n : ℕ, 0 < n →
      Lam b (gr 1 δ) (1 / n) ≤ (b 0 + ∑ k ∈ Icc 1 n, b k) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro δ hδ hδ1 n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hLamr _ _ hδ (by linarith) n hn, div_eq_mul_one_div (b 0 + ∑ k ∈ Icc 1 n, b k),
      mul_comm (1 / (n : ℝ) ^ (3 / 2 : ℝ))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e2 : ∑' k : ℕ, b k * rmp 1 δ (k / n) = ∑ k ∈ Icc 0 n, b k * rmp 1 δ (k / n) := by
      refine tsum_eq_sum fun k hk => ?_
      have : n < k := by simpa using hk
      have : (n : ℝ) ≤ k := by exact_mod_cast this.le
      rw [rmp_zero hδ, mul_zero]
      rw [le_div_iff₀ hn']; linarith
    rw [e2]
    have e3 : Icc 0 n = insert 0 (Icc 1 n) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    rw [e3, sum_insert (by simp)]
    refine add_le_add ?_ (sum_le_sum fun k _ => ?_)
    · exact mul_le_of_le_one_right (hb 0) (rmp_le _ _ _)
    · exact mul_le_of_le_one_right (hb k) (rmp_le _ _ _)
  have hb0 : Tendsto (fun n : ℕ => b 0 / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro η hη
  -- choose δ
  have hrp : Continuous fun δ : ℝ => D * (2 / 3 * (1 + δ) ^ (3 / 2 : ℝ)) := by
    have : Continuous fun t : ℝ => t ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
    have h2 : Continuous fun δ : ℝ => (1 + δ) ^ (3 / 2 : ℝ) := this.comp (by fun_prop)
    fun_prop
  have hrm : Continuous fun δ : ℝ => D * (2 / 3 * (1 - δ) ^ (3 / 2 : ℝ)) := by
    have : Continuous fun t : ℝ => t ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
    have h2 : Continuous fun δ : ℝ => (1 - δ) ^ (3 / 2 : ℝ) := this.comp (by fun_prop)
    fun_prop
  have l1 := hrp.tendsto 0
  have l2 := hrm.tendsto 0
  simp only [add_zero, sub_zero, Real.one_rpow, mul_one] at l1 l2
  have hne : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  have hex : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 ∧ D * (2 / 3 * (1 + δ) ^ (3 / 2 : ℝ)) < D * (2 / 3) + η / 2 ∧
      D * (2 / 3) - η / 2 < D * (2 / 3 * (1 - δ) ^ (3 / 2 : ℝ)) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_nhdsWithin_of_eventually_nhds (l1.eventually (eventually_lt_nhds (show D * (2 / 3) < D * (2 / 3) + η / 2 by linarith))),
      eventually_nhdsWithin_of_eventually_nhds (l2.eventually (eventually_gt_nhds (show D * (2 / 3) - η / 2 < D * (2 / 3) by linarith)))]
      with δ d1 d2 d3 d4
    exact ⟨d1, d2.le, d3, d4⟩
  obtain ⟨δ, hδ0, hδ1, hδu, hδl⟩ := hex.exists
  have tu := (Lam_cont hb hs hC _ (gr_cont (1 + δ) δ)).comp hsig
  have tl := (Lam_cont hb hs hC _ (gr_cont 1 δ)).comp hsig
  have u1 : D * Ig (gr (1 + δ) δ) < D * (2 / 3) + η / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Ig_le hδ0 (by linarith) (by linarith)) hD0) hδu
  have u2 : D * (2 / 3) - η / 2 < D * Ig (gr 1 δ) :=
    lt_of_lt_of_le hδl (mul_le_mul_of_nonneg_left (le_Ig hδ0 (by linarith) (by linarith)) hD0)
  filter_upwards [tu.eventually (eventually_lt_nhds u1), tl.eventually (eventually_gt_nhds u2),
    hb0.eventually (eventually_lt_nhds (show (0 : ℝ) < η / 2 by positivity)), eventually_gt_atTop 0]
    with n n1 n2 n3 hn
  simp only [Function.comp] at n1 n2
  have a1 := hup δ hδ0 hδ1 n hn
  have a2 := hlo δ hδ0 hδ1 n hn
  rw [add_div] at a2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith


end Karamata

end T255

/-! ## Normalization and the shifted partial sums -/

namespace T255
open Finset Filter MeasureTheory Topology
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups

open scoped ENNReal

noncomputable def bb (n : ℕ) : ℝ := ((C0 n : ℤ) : ℝ) ^ 2

lemma bb_summable (σ : ℝ) (hσ : 0 < σ) : Summable fun k : ℕ => bb k * Real.exp (-(k * σ)) := by
  have h := sqsum exp0 (Real.exp_pos (-(σ / 2))) (by rw [Real.exp_lt_one_iff]; linarith)
  refine h.congr fun k => ?_
  unfold bb
  rw [← pow_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring

lemma three_half {y : ℝ} (hy : 0 < y) : y ^ (3/2 : ℝ) = y * Real.sqrt y := by
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hy, Real.rpow_one, Real.sqrt_eq_rpow]

lemma F_int {y : ℝ} (hy : 0 < y) : ∫ x in (0 : ℝ)..1, F (zz x y) =
    y ^ (3/2 : ℝ) * Real.exp (-(Real.pi * y / 2)) * ∑' k : ℕ, bb k * Real.exp (-(k * (4 * Real.pi * y))) := by
  rw [F_mean hy, three_half hy]
  congr 1
  unfold amp bb
  refine tsum_congr fun n => ?_
  rw [← pow_mul, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

theorem final : ∃ c : ℝ, 3147/1000 ≤ c ∧ c < 3148/1000 ∧
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, bb k) / (n : ℝ) ^ (3/2 : ℝ)) atTop (𝓝 c) := by
  obtain ⟨l, h1, h2⟩ := lims
  have hV := Vol_eq h2
  obtain ⟨b1, b2⟩ := Vol_bounds
  have hpi := Real.pi_pos
  have hl : 0 ≤ l := by
    have : 0 ≤ 6 * l := ge_of_tendsto h2 (Eventually.of_forall fun y => AG_nonneg y)
    linarith
  rw [hV, ENNReal.toReal_ofReal (by positivity)] at b1 b2
  have h4 : 0 < 4 * Real.pi := by positivity
  have hlin : Tendsto (fun σ : ℝ => σ / (4 * Real.pi)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun σ : ℝ => σ / (4 * Real.pi)) (𝓝 0) (𝓝 (0 / (4 * Real.pi))) := tendsto_id.div_const _
      rw [zero_div] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε (hε : 0 < ε)
      exact div_pos hε h4
  have hexp : Tendsto (fun σ : ℝ => Real.exp (σ / 8)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun σ : ℝ => Real.exp (σ / 8) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_div, Real.exp_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  let a := (4 * Real.pi) ^ (3/2 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos h4 _
  have hC : Tendsto (fun σ : ℝ => σ ^ (3/2 : ℝ) * ∑' k : ℕ, bb k * Real.exp (-(k * σ))) (𝓝[>] 0)
      (𝓝 (a * (1 * l))) := by
    refine Tendsto.congr' ?_ ((hexp.mul (h1.comp hlin)).const_mul a)
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with σ (hσ : 0 < σ)
    simp only [Function.comp]
    rw [F_int (div_pos hσ h4), mul_div_cancel₀ _ h4.ne', Real.div_rpow hσ.le h4.le]
    have e2 : Real.exp (σ / 8) * Real.exp (-(Real.pi * (σ / (4 * Real.pi)) / 2)) = 1 := by
      rw [← Real.exp_add, Real.exp_eq_one_iff]
      field_simp
      <;> ring
    generalize (∑' k : ℕ, bb k * Real.exp (-(k * σ))) = S
    change a * (Real.exp (σ / 8) * (σ ^ (3/2 : ℝ) / a *
      Real.exp (-(Real.pi * (σ / (4 * Real.pi)) / 2)) * S)) = _
    calc
      _ = a/a * σ ^ (3/2 : ℝ) * S * (Real.exp (σ / 8) * Real.exp (-(Real.pi * (σ / (4 * Real.pi)) / 2))) := by ring
      _ = _ := by rw [e2, div_self ha.ne']; ring
  have hkar := karamata (b := bb) (fun k => sq_nonneg _) bb_summable hC
  have hG : Real.Gamma (3/2) = Real.sqrt Real.pi / 2 := by
    rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have he : a * (1 * l) / Real.Gamma (3/2) * (2/3) = 32/3 * (Real.pi * l) := by
    unfold a
    rw [hG, three_half h4, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt (4:ℝ) = 2 by norm_num]
    field_simp
    <;> ring
  refine ⟨_, ?_, ?_, hkar⟩ <;> rw [he] <;> linarith

lemma shifted (n : ℕ) : ∑ k ∈ Icc 1 n, bb k = ∑ i ∈ range n, bb (i+1) := by
  have eq : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k; simp only [mem_insert, mem_range, mem_Icc]; omega
  have h := Finset.sum_range_succ' bb n
  rw [eq, Finset.sum_insert (by simp)] at h
  linarith


end T255

namespace T255

lemma coeff_eq (n : ℕ) : ((OMA.S_oeis_a255257.thetaCoefficient n) : ℝ) ^ 2 = bb n := by
  unfold OMA.S_oeis_a255257.thetaCoefficient bb C0 nseg zseg tri sqi sgn
  simp_rw [pow_add]

end T255

theorem OMA.solution : type_of% @OMA.S_oeis_a255257.main := by
  obtain ⟨c, hl, hu, hc⟩ := T255.final
  refine ⟨c, hl, hu, ?_⟩
  refine hc.congr fun n => ?_
  simp_rw [T255.coeff_eq, T255.shifted]

/-
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

Licensing of this repository
----------------------------
- Source code of the site, the desk and the tools, and every Lean file in proofs/,
  reductions/ and statements/: Apache License 2.0 (see LICENSE). Each Lean proof
  remains credited to the GitHub account named in its header.
- Problem texts and metadata in data/ and content/ that are taken from the OEIS,
  MathOverflow or Mathematics Stack Exchange: Creative Commons Attribution-ShareAlike
  4.0 International (CC BY-SA 4.0), the licence of those sources. Each problem keeps a
  link to its source page.
- Formal statements imported from google-deepmind/formal-conjectures: Apache License 2.0,
  Copyright The Formal Conjectures Authors.
- Problem descriptions from erdosproblems.com, the Open Problem Garden, arXiv papers and
  other sources remain the property of their authors; this repository quotes them with a
  link to the source.
- Sponsor names and logos in public/sponsor-logos/ are trademarks of their owners and are
  not covered by these licences.

Earlier contributions
---------------------
Proofs and other files merged before 29 November 2026 were submitted without an explicit licence line. They are
published here under the same terms as above; any author who disagrees can ask for their file to be removed by
opening an issue.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

