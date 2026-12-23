import OMAStatements.S_arxiv_2603_00344
import Mathlib

/-!
For the proposed cost A, t in the defining supremum is a tilt of
the size of finite bushes. Its generating function is the smallest
fixed point of z ↦ exp(t) f(z). The two probabilistic inputs are
a scale comparison for good loops and the cost of a long decorated
line with a positive test function. The expected limit is 3 A^(2/3)/2.
-/

namespace OMA.R_arxiv_2603_00344_R1
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

/-- Sum over scales and optimize the combined return and obstruction costs. -/
def H1 : Prop := ∀ t R : ℕ → ℝ, Tendsto t atTop atTop → ∀ u : ℝ, 0 < u →
    (∃ G : ℝ → ℕ → ℝ, (∀ n, G 0 n = R n) ∧
    (∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, G a n ≤ Real.exp (-(a^2/2) * t n)) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᶠ n in atTop,
      G a n ≤ G b n + Real.exp (-(a^2/2 + u^3/b) * t n)) →
    ∀ b : ℝ, b < 3*u^2/2 → ∀ᶠ n in atTop, R n ≤ Real.exp (-b * t n)

/-- A finite nonnegative subsolution gives a return estimate by reversibility. -/
def H2 : Prop := ∀ μ : PMF ℕ, ∀ n : ℕ, ∀ L B : ℝ, 0 < L → 0 < B →
    ∀ E : Set Offspring, MeasurableSet E → E ⊆ {o | survives o} →
    (∀ o ∈ E, ∃ (S : Finset Vertex) (w : Vertex → ℝ),
      [] ∈ S ∧ w [] = 1 ∧ (∀ v ∈ S, present o v ∧ 0 ≤ w v) ∧
      (∀ v ∈ S, L * (neighbors o v).card * w v ≤ ∑ j ∈ neighbors o v ∩ S, w j) ∧
      (∑ v ∈ S, (neighbors o v).card * (w v)^2) ≤ B) →
    (treeLaw μ E).toReal / (treeLaw μ {o | survives o}).toReal *
      (L^(2*n)/B) ≤ annealedReturn μ (2*n)

/-- Upper estimate through loops avoiding capped forward messages.
Use scale h proportional to a divided by the cube root of time. -/
def H3 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
    0 < A ∧ ∀ u : ℝ, 0 < u → u^3 < A →
    let R (n : ℕ) := annealedReturn μ (2*n)
    let t (n : ℕ) := (2 * (n:ℝ))^((1:ℝ)/3)
    ∃ G : ℝ → ℕ → ℝ, (∀ n, G 0 n = R n) ∧
    (∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, G a n ≤ Real.exp (-(a^2/2) * t n)) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᶠ n in atTop,
      G a n ≤ G b n + Real.exp (-(a^2/2 + u^3/b) * t n)

/-- Survival probability of a decorated line and a subsolution supported
on the line and its finite side trees. -/
def H4 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
    ∀ u : ℝ, 0 < u → u^3 = A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop,
    let t := (2 * (n:ℝ))^((1:ℝ)/3)
    ∃ (E : Set Offspring) (L B : ℝ), MeasurableSet E ∧ E ⊆ {o | survives o} ∧
    0 < L ∧ 0 < B ∧ Real.exp (-(u^2+ε)*t) ≤
      (treeLaw μ E).toReal / (treeLaw μ {o | survives o}).toReal ∧
    B ≤ Real.exp (ε*t) ∧ Real.exp (-(u^2/2+ε)*t) ≤ L^(2*n) ∧
    ∀ o ∈ E, ∃ (S : Finset Vertex) (w : Vertex → ℝ),
      [] ∈ S ∧ w [] = 1 ∧ (∀ v ∈ S, present o v ∧ 0 ≤ w v) ∧
      (∀ v ∈ S, L * (neighbors o v).card * w v ≤ ∑ j ∈ neighbors o v ∩ S, w j) ∧
      (∑ v ∈ S, (neighbors o v).card * (w v)^2) ≤ B

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2603_00344.main := by
  intro grid test upper lower μ hm hs h01
  let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
  let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
  let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
  obtain ⟨hA,hgrid⟩ := upper μ hm hs h01
  change 0 < A at hA
  let u := A ^ ((1:ℝ)/3)
  have hu : 0 < u := by unfold u; positivity
  have hc : u^3 = A := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul hA.le]
    norm_num
  let t (n : ℕ) := (2 * (n:ℝ))^((1:ℝ)/3)
  let R (n : ℕ) := annealedReturn μ (2*n)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  have hl (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      Real.exp (-(3*u^2/2 + 3*ε) * t n) ≤ R n := by
    filter_upwards [lower μ hm hs h01 u hu hc ε he] with n hn
    obtain ⟨E,L,B,me,sub,hL,hB,hp,hb,hx,hw⟩ := hn
    have d := test μ n L B hL hB E me sub hw
    refine le_trans (le_of_eq ?_) (le_trans
      (mul_le_mul hp (div_le_div₀ (by positivity) hx hB hb) (by positivity)
        (hp.trans' (Real.exp_pos _).le)) d)
    rw [← Real.exp_sub,← Real.exp_add]
    unfold t
    congr 1
    ring
  refine ⟨3*u^2/2,by positivity,?_⟩
  change Tendsto (fun n => -Real.log (R n) / t n) atTop _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc',hc''⟩ := exists_between hb
    have cont : Continuous (fun v : ℝ => 3*v^2/2) := by fun_prop
    obtain ⟨v,hv,hv',hv''⟩ := ((show ∀ᶠ v in 𝓝[<] u, v < u from self_mem_nhdsWithin) |>.and
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hu)).and
      (cont.continuousWithinAt.eventually (lt_mem_nhds hc'')))).exists
    have hv3 : v^3 < A := by rw [← hc]; exact pow_lt_pow_left₀ hv hv'.le (by decide)
    filter_upwards [grid t R ht v hv' (hgrid v hv' hv3) c hv'',
      hl 1 one_pos,ht.eventually (eventually_gt_atTop 0)] with n hn hpos ht'
    have r := Real.log_le_log ((Real.exp_pos _).trans_le hpos) hn
    rw [Real.log_exp] at r
    rw [lt_div_iff₀ ht']
    nlinarith
  · intro b hb
    obtain ⟨ε,hε,he⟩ := exists_between (show 0 < (b-3*u^2/2)/3 by linarith)
    filter_upwards [hl ε hε,ht.eventually (eventually_gt_atTop 0)] with n hn ht'
    have r := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at r
    rw [div_lt_iff₀ ht']
    nlinarith [mul_lt_mul_of_pos_right (show 3*u^2/2+3*ε < b by linarith) ht']

end OMA.R_arxiv_2603_00344_R1
