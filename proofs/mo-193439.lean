import OMAStatements.S_mo_193439
import Mathlib

namespace OMA.Aux_mo193439
open MeasureTheory OMA.S_mo_193439

lemma gamma_lb (ν : ℝ) (hν : 0 ≤ ν) (k : ℕ) :
    (k.factorial : ℝ) * Real.Gamma (ν + 1) ≤ Real.Gamma (ν + k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : Real.Gamma (ν + ((n+1 : ℕ) : ℝ) + 1) = (ν + n + 1) * Real.Gamma (ν + n + 1) := by
      rw [show ν + ((n+1 : ℕ) : ℝ) + 1 = (ν + n + 1) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    rw [h1, Nat.factorial_succ]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    push_cast
    have : ((n:ℝ) + 1) * ((n.factorial : ℝ) * Real.Gamma (ν + 1)) ≤ (ν + n + 1) * Real.Gamma (ν + n + 1) := by
      apply mul_le_mul (by linarith) ih (by positivity) (by positivity)
    linarith

lemma term_bound (ν u : ℝ) (hν : 0 ≤ ν) (hu : 0 ≤ u) (k : ℕ) :
    u ^ k / ((k.factorial : ℝ) * Real.Gamma (ν + k + 1)) ≤
      (Real.exp (Real.sqrt u) / Real.Gamma (ν + 1)) * (Real.sqrt u ^ k / k.factorial) := by
  have hg : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hk : (0:ℝ) < k.factorial := by positivity
  have h1 := gamma_lb ν hν k
  have h2 : Real.sqrt u ^ k / k.factorial ≤ Real.exp (Real.sqrt u) :=
    Real.pow_div_factorial_le_exp _ (Real.sqrt_nonneg _) k
  have hu' : u ^ k = Real.sqrt u ^ k * Real.sqrt u ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt hu]
  have hs : 0 ≤ Real.sqrt u ^ k := by positivity
  calc u ^ k / ((k.factorial : ℝ) * Real.Gamma (ν + k + 1))
      ≤ u ^ k / ((k.factorial : ℝ) * ((k.factorial : ℝ) * Real.Gamma (ν + 1))) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h1 hk.le
    _ = (1 / Real.Gamma (ν + 1)) * ((Real.sqrt u ^ k / k.factorial) * (Real.sqrt u ^ k / k.factorial)) := by
        rw [hu']; field_simp
    _ ≤ (1 / Real.Gamma (ν + 1)) * ((Real.sqrt u ^ k / k.factorial) * Real.exp (Real.sqrt u)) := by
        gcongr
    _ = _ := by ring

lemma ser_summable (ν u : ℝ) (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    Summable (fun k : ℕ => u ^ k / ((k.factorial : ℝ) * Real.Gamma (ν + k + 1))) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (term_bound ν u hν hu) ?_
  · have : 0 < Real.Gamma (ν + k + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · exact (Real.summable_pow_div_factorial _).mul_left _

lemma exp_tsum (x : ℝ) : Real.exp x = ∑' n : ℕ, x ^ n / n.factorial := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma ser_le (ν u : ℝ) (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    besselSeries ν u ≤ Real.exp (2 * Real.sqrt u) / Real.Gamma (ν + 1) := by
  unfold besselSeries
  calc _ ≤ ∑' k : ℕ, (Real.exp (Real.sqrt u) / Real.Gamma (ν + 1)) * (Real.sqrt u ^ k / k.factorial) :=
        (ser_summable ν u hν hu).tsum_le_tsum (term_bound ν u hν hu)
          ((Real.summable_pow_div_factorial _).mul_left _)
    _ = (Real.exp (Real.sqrt u) / Real.Gamma (ν + 1)) * Real.exp (Real.sqrt u) := by
        rw [tsum_mul_left, ← exp_tsum]
    _ = _ := by rw [two_mul, Real.exp_add]; ring

lemma ser_ge (ν u : ℝ) (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    1 / Real.Gamma (ν + 1) + u / Real.Gamma (ν + 1 + 1) ≤ besselSeries ν u := by
  unfold besselSeries
  have h := (ser_summable ν u hν hu).sum_le_tsum (Finset.range 2) (fun k _ => by
    have : 0 < Real.Gamma (ν + k + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity)
  simpa [Finset.sum_range_succ] using h

lemma dens_eq (α β γ δ ν z : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hz : 0 < z) :
    (Parameters.mk α β γ δ ν).density z =
      (α * γ ^ (ν / 2) * (δ / 2) ^ ν) * Real.exp (-β * z) * z ^ ν *
        besselSeries ν (δ ^ 2 / 4 * z) := by
  simp only [Parameters.density, hz, if_true]
  unfold besselI
  have e1 : (γ * z) ^ (ν / 2) = γ ^ (ν / 2) * z ^ (ν / 2) := Real.mul_rpow hγ hz.le
  have e2 : (δ * Real.sqrt z / 2) ^ ν = (δ / 2) ^ ν * z ^ (ν / 2) := by
    rw [show δ * Real.sqrt z / 2 = (δ / 2) * Real.sqrt z by ring,
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hz.le]
    congr 2; ring
  have e3 : (δ * Real.sqrt z) ^ 2 / 4 = δ ^ 2 / 4 * z := by
    rw [mul_pow, Real.sq_sqrt hz.le]; ring
  have e4 : z ^ (ν / 2) * z ^ (ν / 2) = z ^ ν := by
    rw [← Real.rpow_add hz]; congr 1; ring
  rw [e1, e2, e3, ← e4]; ring

lemma core (ν A β r : ℝ) (hν : 0 ≤ ν) (hA : 0 ≤ A) (hr : 0 < r)
    (h : ∀ z : ℝ, 0 < z → z * Real.exp (-z) =
      A * Real.exp (-β * z) * z ^ ν * besselSeries ν (r * z)) : False := by
  have hm : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hApos : 0 < A := by
    rcases hA.eq_or_lt with h0 | h0
    · have := h 1 one_pos
      rw [← h0] at this
      simp at this
    · exact h0
  have hlo : ∀ z : ℝ, 0 < z →
      A * Real.exp (-β * z) * z ^ ν / Real.Gamma (ν + 1) ≤ z * Real.exp (-z) := by
    intro z hz
    rw [h z hz]
    have h1 := ser_ge ν (r * z) hν (by positivity)
    have h2 : 0 < Real.Gamma (ν + 1 + 1) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 1 / Real.Gamma (ν + 1) ≤ besselSeries ν (r * z) := by
      have : 0 ≤ r * z / Real.Gamma (ν + 1 + 1) := by positivity
      linarith
    have hP : 0 < A * Real.exp (-β * z) * z ^ ν := by positivity
    calc _ = (A * Real.exp (-β * z) * z ^ ν) * (1 / Real.Gamma (ν + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hP.le
  have hhi : ∀ z : ℝ, 0 < z → z * Real.exp (-z) ≤
      A * Real.exp (-β * z) * z ^ ν * (Real.exp (2 * Real.sqrt (r * z)) / Real.Gamma (ν + 1)) := by
    intro z hz
    rw [h z hz]
    have hP : 0 < A * Real.exp (-β * z) * z ^ ν := by positivity
    exact mul_le_mul_of_nonneg_left (ser_le ν (r * z) hν (by positivity)) hP.le
  rcases lt_trichotomy ν 1 with hlt | heq | hgt
  · -- ν < 1
    have key : ∀ z : ℝ, 0 < z → A * Real.exp (-β * z) / Real.Gamma (ν + 1) ≤
        z ^ (1 - ν) * Real.exp (-z) := by
      intro z hz
      have hzν : 0 < z ^ ν := Real.rpow_pos_of_pos hz ν
      have hz1 : z = z ^ ν * z ^ (1 - ν) := by
        rw [← Real.rpow_add hz]; simp
      have := hlo z hz
      have h5 : (A * Real.exp (-β * z) / Real.Gamma (ν + 1)) * z ^ ν ≤
          (z ^ (1 - ν) * Real.exp (-z)) * z ^ ν := by
        calc _ = A * Real.exp (-β * z) * z ^ ν / Real.Gamma (ν + 1) := by ring
          _ ≤ z * Real.exp (-z) := this
          _ = (z ^ ν * z ^ (1 - ν)) * Real.exp (-z) := by rw [← hz1]
          _ = _ := by ring
      exact le_of_mul_le_mul_right h5 hzν
    have c1 : ContinuousAt (fun z : ℝ => z ^ (1 - ν)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have c2 : Continuous (fun z : ℝ => Real.exp (-z)) := by fun_prop
    have c3 : Continuous (fun z : ℝ => A * Real.exp (-β * z) / Real.Gamma (ν + 1)) := by fun_prop
    have t1 := (c1.mul c2.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have t2 := c3.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))
    have := le_of_tendsto_of_tendsto t2 t1
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => key z hz))
    simp only [Pi.mul_apply] at this
    rw [Real.zero_rpow (show (1 - ν) ≠ 0 by linarith), zero_mul] at this
    have h0 : 0 < A * Real.exp (-β * 0) / Real.Gamma (ν + 1) := by positivity
    linarith
  · -- ν = 1
    subst heq
    have g2 : Real.Gamma (1 + 1) = 1 := by
      have := Real.Gamma_nat_eq_factorial 1
      simpa using this
    have g3 : Real.Gamma (1 + 1 + 1) = 2 := by
      have := Real.Gamma_nat_eq_factorial 2
      norm_num at this ⊢ <;> exact this
    have hE : ∀ z : ℝ, 0 < z → A * besselSeries 1 (r * z) = Real.exp ((β - 1) * z) := by
      intro z hz
      have h1 := h z hz
      rw [Real.rpow_one] at h1
      have h2 : Real.exp (-z) = Real.exp (-β * z) * Real.exp ((β - 1) * z) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : 0 < Real.exp (-β * z) := Real.exp_pos _
      have : z * (Real.exp (-β * z) * Real.exp ((β - 1) * z)) =
          z * (Real.exp (-β * z) * (A * besselSeries 1 (r * z))) := by
        rw [← h2, h1]; ring
      have := mul_left_cancel₀ hz.ne' this
      exact (mul_left_cancel₀ h3.ne' this).symm
    have hS : ∀ z : ℝ, 0 < z → 1 + r * z / 2 ≤ besselSeries 1 (r * z) := by
      intro z hz
      have := ser_ge 1 (r * z) (by norm_num) (by positivity)
      rw [g2, g3] at this
      simpa using this
    by_cases hb : β ≤ 1
    · set z := 2 / (A * r) with hzdef
      have hz : 0 < z := by positivity
      have h1 := hE z hz
      have h2 : Real.exp ((β - 1) * z) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have h3 := hS z hz
      have h4 : A * (1 + r * z / 2) ≤ 1 := by
        calc _ ≤ A * besselSeries 1 (r * z) := mul_le_mul_of_nonneg_left h3 hA
          _ ≤ 1 := by rw [h1]; exact h2
      have : A * (r * z / 2) = 1 := by
        rw [hzdef]; field_simp
      nlinarith
    · have hb : 1 < β := not_le.mp hb
      set c := β - 1 with hc
      have hcpos : 0 < c := by linarith
      set K := A * Real.exp (2 * r / c) with hK
      have hKpos : 0 < K := by positivity
      set z := 2 * K / c with hzdef
      have hz : 0 < z := by positivity
      have h1 := hE z hz
      have h2 := ser_le 1 (r * z) (by norm_num) (by positivity)
      rw [g2] at h2
      have h3 : Real.exp (c * z) ≤ A * Real.exp (2 * Real.sqrt (r * z)) := by
        rw [← h1]
        have := mul_le_mul_of_nonneg_left h2 hA
        simpa using this
      have hamgm : 2 * Real.sqrt (r * z) ≤ c * z / 2 + 2 * r / c := by
        rw [Real.sqrt_mul hr.le]
        set t := Real.sqrt r
        set s := Real.sqrt z
        have hz2 : z = s ^ 2 := (Real.sq_sqrt hz.le).symm
        have hr2 : r = t ^ 2 := (Real.sq_sqrt hr.le).symm
        rw [← sub_nonneg]
        have : c * z / 2 + 2 * r / c - 2 * (t * s) = (c * s - 2 * t) ^ 2 / (2 * c) := by
          rw [hz2, hr2]; field_simp; ring
        rw [this]; positivity
      have h4 : Real.exp (c * z) ≤ A * (Real.exp (c * z / 2) * Real.exp (2 * r / c)) := by
        rw [← Real.exp_add]
        exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hamgm) hA)
      have h5 : Real.exp (c * z) = Real.exp (c * z / 2) * Real.exp (c * z / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h6 : Real.exp (c * z / 2) ≤ K := by
        have hp : 0 < Real.exp (c * z / 2) := Real.exp_pos _
        rw [h5] at h4
        have : Real.exp (c * z / 2) * Real.exp (c * z / 2) ≤
            Real.exp (c * z / 2) * K := by
          calc _ ≤ _ := h4
            _ = _ := by rw [hK]; ring
        exact le_of_mul_le_mul_left this hp
      have h7 := Real.add_one_le_exp (c * z / 2)
      have : c * z / 2 = K := by rw [hzdef]; field_simp
      linarith
  · -- ν > 1
    have key : ∀ z : ℝ, 0 < z → Real.exp (-z) ≤
        A * Real.exp (-β * z) * z ^ (ν - 1) * (Real.exp (2 * Real.sqrt (r * z)) / Real.Gamma (ν + 1)) := by
      intro z hz
      have hz1 : z ^ ν = z * z ^ (ν - 1) := by
        conv_lhs => rw [show ν = 1 + (ν - 1) by ring]
        rw [Real.rpow_add hz, Real.rpow_one]
      have := hhi z hz
      rw [hz1] at this
      have h5 : z * Real.exp (-z) ≤ z * (A * Real.exp (-β * z) * z ^ (ν - 1) *
          (Real.exp (2 * Real.sqrt (r * z)) / Real.Gamma (ν + 1))) := by
        calc _ ≤ _ := this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h5 hz
    have c1 : ContinuousAt (fun z : ℝ => z ^ (ν - 1)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have c2 : Continuous (fun z : ℝ => Real.exp (-z)) := by fun_prop
    have c3 : Continuous (fun z : ℝ => A * Real.exp (-β * z)) := by fun_prop
    have c4 : Continuous (fun z : ℝ => Real.exp (2 * Real.sqrt (r * z)) / Real.Gamma (ν + 1)) := by
      fun_prop
    have t1 := c2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))
    have t2 := ((c3.continuousAt.mul c1).mul c4.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have := le_of_tendsto_of_tendsto t1 t2
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => key z hz))
    simp only [Pi.mul_apply] at this
    rw [Real.zero_rpow (show (ν - 1) ≠ 0 by linarith)] at this
    simp at this
    linarith

noncomputable def pe : Parameters := ⟨1, 1, 0, 0, 0⟩

lemma pe_adm : pe.Admissible := by simp [pe, Parameters.Admissible]

lemma bessel00 : besselI 0 0 = 1 := by
  unfold besselI besselSeries
  rw [show (0:ℝ) ^ 2 / 4 = 0 by norm_num,
    tsum_eq_single 0 (fun k hk => by simp [hk])]
  simp

lemma pe_density (x : ℝ) : pe.density x = Set.indicator (Set.Ioi 0) (fun x => Real.exp (-x)) x := by
  by_cases hx : 0 < x
  · simp [Parameters.density, pe, hx, bessel00]
  · simp [Parameters.density, hx]

lemma pe_int : (∫ x : ℝ, pe.density x) = 1 := by
  simp_rw [pe_density]
  rw [integral_indicator measurableSet_Ioi]
  exact integral_exp_neg_Ioi_zero

lemma pe_conv (z : ℝ) (hz : 0 < z) :
    (∫ x : ℝ, pe.density x * pe.density (z - x)) = z * Real.exp (-z) := by
  have : (fun x : ℝ => pe.density x * pe.density (z - x)) =
      Set.indicator (Set.Ioo 0 z) (fun _ => Real.exp (-z)) := by
    funext x
    rw [pe_density, pe_density]
    by_cases h1 : 0 < x
    · by_cases h2 : 0 < z - x
      · have hx : x ∈ Set.Ioo 0 z := ⟨h1, by linarith⟩
        simp [Set.indicator, h1, h2, hx]
        rw [← Real.exp_add]; congr 1; ring
      · have hx : x ∉ Set.Ioo 0 z := fun h => h2 (by linarith [h.2])
        simp [Set.indicator, h1, h2, hx]
    · have hx : x ∉ Set.Ioo 0 z := fun h => h1 h.1
      simp [Set.indicator, h1, hx]
  rw [this, integral_indicator measurableSet_Ioo, setIntegral_const]
  simp [Real.volume_Ioo, hz.le]

theorem solution_aux : type_of% @OMA.S_mo_193439.main := by
  refine ⟨pe, pe, pe_adm, pe_adm, pe_int, pe_int, ?_⟩
  rintro ⟨⟨α, β, γ, δ, ν⟩, hp, h⟩
  obtain ⟨hα, hβ, hγ, hδ, hν⟩ := hp
  have h' : ∀ z : ℝ, 0 < z → z * Real.exp (-z) =
      (Parameters.mk α β γ δ ν).density z := by
    intro z hz; rw [← h z hz, pe_conv z hz]
  rcases hδ.eq_or_lt with h0 | h0
  · subst h0
    rcases hν.eq_or_lt with hν0 | hν0
    · subst hν0
      have hd : ∀ z : ℝ, 0 < z → z * Real.exp (-z) = α * Real.exp (-β * z) := by
        intro z hz
        rw [h' z hz]
        simp [Parameters.density, hz, bessel00]
      have h1 := hd 1 one_pos
      have h2 := hd 2 (by norm_num)
      have h3 := hd 3 (by norm_num)
      have e2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      have e3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have f2 : Real.exp (-β * 2) = Real.exp (-β) * Real.exp (-β) := by
        rw [← Real.exp_add]; ring_nf
      have f3 : Real.exp (-β * 3) = Real.exp (-β) * Real.exp (-β) * Real.exp (-β) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [e2, f2] at h2
      rw [e3, f3] at h3
      simp only [mul_one] at h1
      set E := Real.exp (-1)
      set b := Real.exp (-β)
      have hE : 0 < E := Real.exp_pos _
      have key : 4 * E ^ 4 = 3 * E ^ 4 := by
        calc 4 * E ^ 4 = (α * (b * b)) ^ 2 := by
              rw [← show 2 * (E * E) = α * (b * b) by linarith]; ring
          _ = (α * b) * (α * (b * b * b)) := by ring
          _ = E * (3 * (E * E * E)) := by
              rw [← show 3 * (E * E * E) = α * (b * b * b) by linarith]
              rw [show α * b = E by linarith]
          _ = 3 * E ^ 4 := by ring
      have := pow_pos hE 4
      linarith
    · have := h' 1 one_pos
      have hz0 : (0:ℝ) ^ ν = 0 := Real.zero_rpow hν0.ne'
      simp [Parameters.density, besselI, hz0] at this
  · have hA : 0 ≤ α * γ ^ (ν / 2) * (δ / 2) ^ ν := by positivity
    refine core ν _ β (δ ^ 2 / 4) hν hA (by positivity) ?_
    intro z hz
    rw [h' z hz, dens_eq α β γ δ ν z hγ hδ hz]

end OMA.Aux_mo193439

theorem OMA.solution : type_of% @OMA.S_mo_193439.main := OMA.Aux_mo193439.solution_aux
