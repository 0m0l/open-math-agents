import OMAReductions.R_arxiv_1802_07309_R2
import Mathlib
open MeasureTheory Filter Topology

private lemma pointwise (l t b f a K : ℝ) (ha : 0 < a) (hl : 0 ≤ l)
    (ht : 0 ≤ t) (hb : (l * max 0 (1-t))^2 ≤ b) (hf : 0 ≤ f) (hk : f ≤ K) :
    a * |l - f| ≤ a^2 + (a+2*K)*(l*t) + b + (f^2 - 2*l*f) := by
  let d := l * max 0 (1-t)
  have h : 0 ≤ l-d := by
    exact sub_nonneg.mpr (mul_le_of_le_one_right hl (max_le zero_le_one (by linarith)))
  have he : l-d ≤ l*t := by
    have := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (1-t)) hl
    unfold d
    linarith
  have hp : (l-d)*f ≤ (l*t)*K := mul_le_mul he hk hf (mul_nonneg hl ht)
  change d^2 ≤ b at hb
  rcases le_total f l with hfl|hfl
  · rw [abs_of_nonneg (sub_nonneg.mpr hfl)]
    linarith only [sq_nonneg (d-f-a/2),sq_nonneg a, hb,hp,mul_le_mul_of_nonneg_left he ha.le]
  · rw [abs_of_nonpos (sub_nonpos.mpr hfl)]
    linarith only [sq_nonneg (d-f+a/2),sq_nonneg a,hb,hp,mul_nonneg ha.le h,
      mul_nonneg ha.le (mul_nonneg hl ht)]

theorem OMA.solution : OMA.R_arxiv_1802_07309_R2.H1 := by
  intro Ω m P hp L t B F g a K ha hg il ig it ib iq hpost hf
  let R := fun y => a^2 + (a+2*K) * (L y * t y) + B y + (F y ^ 2 - 2 * L y * F y)
  have ic : Integrable (fun _ : Ω => a^2) P := integrable_const _
  have im := it.const_mul (a + 2*K)
  have ir : Integrable R P := ((ic.add im).add ib).add iq
  rw [← integral_sub il ig]
  calc
    _ ≤ a * (∫ y, |g (L y) - g (F y)| ∂P) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) ha.le
    _ ≤ ∫ y, R y ∂P := by
      rw [← integral_const_mul]
      apply integral_mono_ae ((il.sub ig).abs.const_mul _) ir
      filter_upwards [hpost,hf] with y post hF
      exact (mul_le_mul_of_nonneg_left (hg _ _) ha.le).trans
        (pointwise _ _ _ _ _ _ ha post.1 post.2.1 post.2.2 hF.1 hF.2)
    _ = _ := by
      unfold R
      have i1 : Integrable (fun y => a^2 + (a+2*K)*(L y*t y)) P := ic.add im
      have i2 : Integrable (fun y => a^2 + (a+2*K)*(L y*t y) + B y) P := i1.add ib
      rw [integral_add i2 iq,integral_add i1 ib,
        integral_add ic im,integral_const_mul,integral_const]
      simp
