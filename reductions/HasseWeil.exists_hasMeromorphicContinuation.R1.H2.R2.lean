import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R1
import Mathlib

/-!
# Meromorphic continuation from independent disk interpolants

Square summability at 3/2 places the original series on the half-plane to
the right of 2. On each finite disk about 3, ask for a polynomial clearing
the poles and a holomorphic function matching the cleared series at points
accumulating at 3. The sample sets, degrees and denominators may vary with
the disk. Normalization upgrades equality of punctured germs to equality of
values even at poles, so no compatibility of the input data is needed.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R2

open Filter Topology Metric

/-- A weighted second moment of the Dirichlet coefficients. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    let a (n : ℕ) : ℂ := E.LFunction n
    Summable (fun n : ℕ => (‖a n‖ / (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2)

/-- Finite-radius interpolation after clearing a finite set of possible poles. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∀ R : ℝ, 0 < R → ∃ (P : Polynomial ℂ) (g : ℂ → ℂ),
      P.eval 3 ≠ 0 ∧ AnalyticOnNhd ℂ g (ball 3 R) ∧
      ∃ᶠ z in 𝓝[≠] (3 : ℂ), g z = P.eval z * E.LSeries z

lemma right_half_plane (a : ℕ → ℂ)
    (hs : Summable (fun n : ℕ => (‖a n‖ / (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2)) :
    AnalyticOnNhd ℂ (LSeries a) {z : ℂ | 2 < z.re} := by
  have hab : LSeries.abscissaOfAbsConv a ≤ ((2 : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    let t := y - 3 / 2
    have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (t + t)) :=
      Real.summable_one_div_nat_rpow.mpr (by dsimp [t]; linarith)
    apply Summable.of_norm_bounded (hs.add hsum)
    intro n
    rw [LSeries.norm_term_eq, Complex.ofReal_re]
    by_cases hn : n = 0
    · rw [if_pos hn]
      positivity
    have hp : 0 < (n : ℝ) := by positivity
    rw [if_neg hn, show y = 3 / 2 + t by dsimp [t]; ring,
      Real.rpow_add hp, Real.rpow_add hp]
    let x := ‖a n‖ / (n : ℝ) ^ (3 / 2 : ℝ)
    let b := 1 / (n : ℝ) ^ t
    calc
      _ = x * b := by simp only [x, b, div_eq_mul_inv, mul_inv]; ring
      _ ≤ x ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (x - b), sq_nonneg x, sq_nonneg b]
      _ = _ := by simp only [x, b, div_eq_mul_inv, mul_inv]; ring
  exact fun z hz => LSeries_analyticOnNhd a z (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hz))

/-- Agreement near the center propagates over a connected overlap in normal form. -/
lemma overlap {f g : ℂ → ℂ} {U : Set ℂ} (hc : IsPreconnected U)
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U)
    {p : ℂ} (hp : p ∈ U) (he : f =ᶠ[𝓝[≠] p] g) : Set.EqOn f g U := by
  have hd : MeromorphicOn (f - g) U :=
    fun _ hx => (hf hx).meromorphicAt.sub (hg hx).meromorphicAt
  have ht : meromorphicOrderAt (f - g) p = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (he.mono fun _ h => sub_eq_zero.mpr h)
  intro z hz
  have htop : meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra h
    exact hd.meromorphicOrderAt_ne_top_of_isPreconnected hc hz hp h ht
  have hsame : f =ᶠ[𝓝[≠] z] g :=
    (meromorphicOrderAt_eq_top_iff.mp htop).mono fun _ h => sub_eq_zero.mp h
  exact (((hf hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hz)).mp hsame).self_of_nhds

/-- Each disk can use its own set of interpolation points. -/
lemma local_quotient {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    {R : ℝ} (hr : 0 < R) (P : Polynomial ℂ) (g : ℂ → ℂ) (hp : P.eval p ≠ 0)
    (hg : AnalyticOnNhd ℂ g (ball p R))
    (he : ∃ᶠ z in 𝓝[≠] p, g z = P.eval z * f z) :
    ∃ q : ℂ → ℂ, MeromorphicNFOn q (ball p R) ∧ q =ᶠ[𝓝[≠] p] f := by
  let Q := fun z : ℂ => P.eval z
  have hQ : ∀ z, AnalyticAt ℂ Q z := fun z => P.differentiable.analyticAt z
  have hm : MeromorphicOn (g / Q) (ball p R) :=
    fun z hz => (hg z hz).meromorphicAt.div (hQ z).meromorphicAt
  have hmem : p ∈ ball p R := mem_ball_self hr
  refine ⟨_, meromorphicNFOn_toMeromorphicNFOn (g / Q) (ball p R),
    (hm.toMeromorphicNFOn_eq_self_on_nhdsNE hmem).trans ?_⟩
  apply ((hm p hmem).frequently_eq_iff_eventuallyEq hf.meromorphicAt).mp
  have hn : ∀ᶠ z in 𝓝[≠] p, Q z ≠ 0 :=
    ((hQ p).continuousAt.eventually_ne hp).filter_mono nhdsWithin_le_nhds
  exact (he.and_eventually hn).mono fun z hz =>
    (div_eq_iff hz.2).mpr (hz.1.trans (mul_comm _ _))

/-- Glue normalized quotients by evaluating at a radius chosen separately at each point. -/
lemma glue {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ} (hu : Convex ℝ U) (hp : p ∈ U)
    (hf : AnalyticOnNhd ℂ f U)
    (hq : ∀ R : ℝ, 0 < R → ∃ q : ℂ → ℂ, MeromorphicNFOn q (ball p R) ∧
      q =ᶠ[𝓝[≠] p] f) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ Set.EqOn L f U := by
  have disks : ∀ z : ℂ, ∃ q : ℂ → ℂ, MeromorphicNFOn q (ball p (dist z p + 1)) ∧
      q =ᶠ[𝓝[≠] p] f := fun z => hq _ (by positivity)
  choose q hnorm he using disks
  let D (z : ℂ) := ball p (dist z p + 1)
  have center (z : ℂ) : p ∈ D z := mem_ball_self (by positivity)
  have self (z : ℂ) : z ∈ D z := mem_ball.mpr (by linarith)
  refine ⟨fun z => q z z, ?_, ?_⟩
  · intro z
    apply (hnorm z (self z)).meromorphicAt.congr
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (self z))] with w hw
    exact overlap ((convex_ball p (dist z p + 1)).inter
        (convex_ball p (dist w p + 1))).isPreconnected
      (fun {_} h => hnorm z h.1) (fun {_} h => hnorm w h.2) ⟨center z, center w⟩
      ((he z).trans (he w).symm) ⟨hw, self w⟩
  · intro z hz
    exact overlap ((convex_ball p (dist z p + 1)).inter hu).isPreconnected
      (fun {_} h => hnorm z h.1) (fun {_} h => hf.meromorphicNFOn h.2)
      ⟨center z, hp⟩ (he z) ⟨self z, hz⟩

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1.H2 := by
  intro h1 h2 K _ _ E _
  have ha : AnalyticOnNhd ℂ E.LSeries {z : ℂ | 2 < z.re} :=
    right_half_plane (fun n => E.LFunction n) (h1 K E)
  have hc : (3 : ℂ) ∈ {z : ℂ | 2 < z.re} := by norm_num
  refine glue (convex_halfSpace_re_gt 2) hc ha ?_
  intro R hr
  obtain ⟨P, g, hp, hg, he⟩ := h2 K E R hr
  exact local_quotient (ha 3 hc) hr P g hp hg he

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R2
