import OMAStatements.S_mo_193439

open OMA.S_mo_193439
open MeasureTheory Set Filter Topology

namespace OMA.P_mo_193439

lemma gamma_bound (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    Real.Gamma (q + 1) * k.factorial ≤ Real.Gamma (q + k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [show q + ((k : ℝ) + 1) + 1 = (q + k + 1) + 1 by ring,
      Real.Gamma_add_one (show q + (k:ℝ) + 1 ≠ 0 by positivity), Nat.factorial_succ]
    push_cast
    have hp : 0 ≤ Real.Gamma (q + 1) * (k.factorial : ℝ) := by positivity
    calc
      _ = (k + 1 : ℝ) * (Real.Gamma (q + 1) * k.factorial) := by ring
      _ ≤ (q + k + 1) * (Real.Gamma (q + 1) * k.factorial) :=
        mul_le_mul_of_nonneg_right (by linarith) hp
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

lemma bounds (q c e x : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c) (he : 0 < e) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => (c*x)^k / ((k.factorial : ℝ) * Real.Gamma (q+k+1))) ∧
    besselSeries q (c*x) ≤ (Real.exp (c/e) / Real.Gamma (q+1)) * Real.exp (e*x) := by
  have hG : 0 < Real.Gamma (q+1) := Real.Gamma_pos_of_pos (by linarith)
  let M := Real.exp (e*x) / Real.Gamma (q+1)
  have hm : ∀ k : ℕ, (c*x)^k / ((k.factorial : ℝ) * Real.Gamma (q+k+1)) ≤
      M * ((c/e)^k / k.factorial) := by
    intro k
    have hk : 0 < (k.factorial : ℝ) := by positivity
    have h := gamma_bound q hq k
    calc
      _ ≤ (c*x)^k / ((k.factorial : ℝ) * (Real.Gamma (q+1) * k.factorial)) := by
        gcongr
      _ = ((e*x)^k / k.factorial) / Real.Gamma (q+1) * ((c/e)^k / k.factorial) := by
        rw [mul_pow, mul_pow, div_pow]
        field_simp
      _ ≤ _ := by
        dsimp [M]
        gcongr
        apply Real.pow_div_factorial_le_exp <;> positivity
  have hs := (NormedSpace.expSeries_div_summable (c/e)).mul_left M
  have ht := Summable.of_nonneg_of_le (fun k : ℕ => show 0 ≤ (c*x)^k /
      ((k.factorial : ℝ) * Real.Gamma (q+k+1)) by positivity) hm hs
  refine ⟨ht, ?_⟩
  unfold besselSeries
  calc
    _ ≤ _ := ht.tsum_le_tsum hm hs
    _ = _ := by rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (c/e)).tsum_eq, ← Real.exp_eq_exp_ℝ]; dsimp [M]; ring

lemma series_zero (q : ℝ) : besselSeries q 0 = 1 / Real.Gamma (q+1) := by
  unfold besselSeries
  rw [tsum_eq_single 0]
  · simp
  · intro b hb
    simp [zero_pow hb]

def p0 : Parameters := ⟨1, 1, 0, 0, 0⟩

lemma p0_density (x : ℝ) : p0.density x = (Ioi (0:ℝ)).indicator (fun x => Real.exp (-x)) x := by
  by_cases h : 0 < x
  · simp [Parameters.density, p0, h, besselI, series_zero, Real.Gamma_one, Set.indicator_of_mem]
  · simp [Parameters.density, h, Set.indicator_of_notMem, show x ∉ Ioi (0:ℝ) from h]

lemma conv (z : ℝ) (hz : 0 < z) :
    (∫ x : ℝ, p0.density x * p0.density (z-x)) = z * Real.exp (-z) := by
  have hfun : (fun x : ℝ => p0.density x * p0.density (z-x)) =
      (Ioo 0 z).indicator (fun _ => Real.exp (-z)) := by
    funext x
    by_cases h : 0 < x <;> by_cases h' : x < z
    all_goals simp [p0_density, Set.indicator, h, h', sub_pos, ← Real.exp_add]
    ring_nf
  rw [hfun, integral_indicator measurableSet_Ioo, setIntegral_const]
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hz.le]

lemma density_form (p : Parameters) (hp : p.Admissible) (x : ℝ) (hx : 0 < x) :
    p.density x = (p.α * p.γ ^ (p.order/2) * (p.δ/2)^p.order) *
      x^p.order * Real.exp (-p.β*x) * besselSeries p.order (p.δ^2/4*x) := by
  obtain ⟨ha,hb,hg,hd,hq⟩ := hp
  rw [Parameters.density, if_pos hx, besselI, Real.mul_rpow hg hx.le,
    show p.δ * Real.sqrt x / 2 = (p.δ/2) * Real.sqrt x by ring,
    Real.mul_rpow (by positivity) (Real.sqrt_nonneg x),
    ← Real.rpow_div_two_eq_sqrt _ hx.le,
    show (p.δ*Real.sqrt x)^2/4 = p.δ^2/4*x by rw [mul_pow, Real.sq_sqrt hx.le]; ring]
  have h : x ^ (p.order/2) * x ^ (p.order/2) = x^p.order := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [← h]
  ring

end OMA.P_mo_193439

open OMA.P_mo_193439

theorem OMA.solution : type_of% @OMA.S_mo_193439.main := by
  have hp0 : p0.Admissible := by norm_num [Parameters.Admissible, p0]
  have hi : (∫ x : ℝ, p0.density x) = 1 := by
    simp_rw [p0_density]
    rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]
  refine ⟨p0,p0,hp0,hp0,hi,hi,?_⟩
  rintro ⟨p,hp,H⟩
  obtain ⟨ha,hb,hg,hd,hq⟩ := hp
  let a := p.α * p.γ^(p.order/2) * (p.δ/2)^p.order
  let c := p.δ^2/4
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hA : 0 ≤ a := by dsimp [a]; positivity
  have h (x : ℝ) (hx : 0 < x) :
      x = a * x^p.order * Real.exp ((1-p.β)*x) * besselSeries p.order (c*x) := by
    have he := (conv x hx).symm.trans (H x hx)
    rw [density_form p ⟨ha,hb,hg,hd,hq⟩ x hx] at he
    calc
      x = (x * Real.exp (-x)) * Real.exp x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = _ := by
        rw [he]
        change a * x^p.order * Real.exp (-p.β*x) * besselSeries p.order (c*x) * Real.exp x = _
        rw [show (1-p.β)*x = -p.β*x+x by ring, Real.exp_add]
        ring
  have ha' : 0 < a := by
    by_contra! hn
    have hz : a = 0 := le_antisymm hn hA
    simpa [hz] using h 1 zero_lt_one
  by_cases hβ : 1 < p.β
  · let e := (p.β-1)/2
    have he : 0 < e := by dsimp [e]; linarith
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p.order e he).const_mul
      (a * (Real.exp (c/e) / Real.Gamma (p.order+1)))
    have hevent : ∀ᶠ x : ℝ in atTop,
        1 ≤ (a * (Real.exp (c/e) / Real.Gamma (p.order+1))) * (x^p.order * Real.exp (-e*x)) := by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      have hx' : 0 < x := by linarith
      have hh := (bounds p.order c e x hq hc he hx'.le).2
      calc
        1 ≤ x := hx
        _ = _ := h x hx'
        _ ≤ a * x^p.order * Real.exp ((1-p.β)*x) *
            ((Real.exp (c/e) / Real.Gamma (p.order+1)) * Real.exp (e*x)) := by gcongr
        _ = _ := by
          rw [show -e*x = (1-p.β)*x + e*x by dsimp [e]; ring, Real.exp_add]
          ring
    have : (1:ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using ht) hevent
    norm_num at this
  · by_cases hδ : p.δ = 0
    · have hq0 : p.order = 0 := by
        by_contra hn
        have hz : a = 0 := by simp [a, hδ, Real.zero_rpow hn]
        linarith
      have hh (x : ℝ) (hx : 0 < x) : x = a * Real.exp ((1-p.β)*x) := by
        simpa [hq0, c, hδ, series_zero, Real.Gamma_one] using h x hx
      have h1 := hh 1 (by norm_num)
      have h2 := hh 2 (by norm_num)
      have h3 := hh 3 (by norm_num)
      rw [show (1-p.β)*3 = (1-p.β)*2 + (1-p.β) by ring, Real.exp_add] at h3
      rw [show (1-p.β)*2 = (1-p.β) + (1-p.β) by ring, Real.exp_add] at h2
      simp only [mul_one] at h1
      have hE2 : (2:ℝ) = Real.exp (1-p.β) := by
        calc
          2 = _ := h2
          _ = (a * Real.exp (1-p.β)) * Real.exp (1-p.β) := by ring
          _ = _ := by rw [← h1, one_mul]
      have hE3 : (3:ℝ) = 2 * Real.exp (1-p.β) := by
        calc
          3 = _ := h3
          _ = (a * Real.exp ((1-p.β)*2)) * Real.exp (1-p.β) := by ring
          _ = _ := by rw [← hh 2 (by norm_num)]
      linarith
    · have hc' : 0 < c := by dsimp [c]; positivity
      let d := c^2 / ((2:ℝ)*Real.Gamma (p.order+2+1))
      have hd' : 0 < d := by dsimp [d]; positivity
      let x := 1 + 1 / (a*d)
      have hx : 1 ≤ x := le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (a*d))
      have hx' : 0 < x := by linarith
      have hs := (bounds p.order c 1 x hq hc one_pos hx'.le).1
      have hl := hs.le_tsum 2 (by intro k hk; positivity)
      change _ ≤ besselSeries p.order (c*x) at hl
      have hl' : d*x^2 ≤ besselSeries p.order (c*x) := by
        convert hl using 1 <;> norm_num [d, mul_pow] <;> ring
      have hr := Real.one_le_rpow hx hq
      have hE : 1 ≤ Real.exp ((1-p.β)*x) := Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hx'.le)
      have : a*d*x^2 ≤ x := by
        calc
          _ = a * 1 * 1 * (d*x^2) := by ring
          _ ≤ a * x^p.order * Real.exp ((1-p.β)*x) * besselSeries p.order (c*x) := by gcongr
          _ = x := (h x hx').symm
      have hx'' : 1 < a*d*x := by
        dsimp [x]
        rw [mul_add, mul_one, mul_one_div_cancel (ne_of_gt (mul_pos ha' hd'))]
        linarith [mul_pos ha' hd']
      nlinarith [mul_lt_mul_of_pos_right hx'' hx']
