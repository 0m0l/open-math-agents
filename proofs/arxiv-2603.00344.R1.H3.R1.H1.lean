import OMAReductions.R_arxiv_2603_00344_R1_H3_R1
import Mathlib

open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

private theorem secant (w z : ℝ) (hz : 0 ≤ z) (hw : z ≤ w) (k : ℕ) :
    k * z^(k-1) * (w-z) ≤ w^k-z^k := by
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hw)
  calc
    _ = ∑ _i ∈ range k, z^(k-1) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      conv_lhs => rw [show k-1=i+(k-1-i) by omega,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hw i) (by positivity)

theorem OMA.solution : OMA.R_arxiv_2603_00344_R1_H3_R1.H1 := by
  intro μ hm hs h01 f g
  let a (k : ℕ) := (μ k).toReal
  have ha (k) : 0 ≤ a k := ENNReal.toReal_nonneg
  have hsum : Summable a := ENNReal.summable_toReal (by rw [μ.tsum_coe]; norm_num)
  have he : ∑' k, a k = 1 := by
    unfold a
    rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top,μ.tsum_coe,ENNReal.toReal_one]
  have hmean : Summable (fun k : ℕ => a k * k) := by
    simpa only [a,ENNReal.toReal_mul,ENNReal.toReal_natCast,mul_comm] using
      ENNReal.summable_toReal hm.ne
  have em : 1 < ∑' k : ℕ, a k * k := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hm.ne).mpr hs
    rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (by finiteness)
      (μ.apply_ne_top k))] at this
    simpa only [a,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one,mul_comm] using this
  have sf (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) : Summable (fun k => a k * x^k) :=
    .of_nonneg_of_le (fun k => by have := ha k; positivity)
      (fun k => mul_le_of_le_one_right (ha k) (pow_le_one₀ hx h1)) hsum
  have sg (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
      Summable (fun k : ℕ => a k * k * x^(k-1)) :=
    .of_nonneg_of_le (fun k => by have := ha k; positivity)
      (fun k => mul_le_of_le_one_right (mul_nonneg (ha k) (by positivity))
        (pow_le_one₀ hx h1)) hmean
  constructor
  · obtain ⟨S,hS⟩ := (hmean.hasSum.eventually_const_lt em).exists
    let l (x : ℝ) := ∑ k ∈ S, a k * ∑ i ∈ range k, x^i
    have l1 : 1 < l 1 := by simpa [l] using hS
    have cl : Continuous l := by unfold l; fun_prop
    obtain ⟨w,hw,h0,hl⟩ := ((show ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      (cl.continuousWithinAt.eventually_const_lt l1))).exists
    have fw : f w < w := by
      have h : l w * (1-w) ≤ 1 - f w := by
        have ht := (hsum.sub (sf w h0.le hw.le)).sum_le_tsum S
          (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_right (ha k) (pow_le_one₀ h0.le hw.le)))
        rw [hsum.tsum_sub (sf w h0.le hw.le),he] at ht
        unfold l
        rw [sum_mul]
        refine le_trans (le_of_eq ?_) ht
        apply sum_congr rfl
        intro k _
        rw [mul_assoc,geom_sum_mul_neg]
        ring
      nlinarith
    have cont : ContinuousOn f (Set.Icc 0 w) := by
      apply continuousOn_tsum (f := fun k x => a k * x^k) (fun _ => by fun_prop) hsum
      intro k x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha k) (pow_nonneg hx.1 k))]
      exact mul_le_of_le_one_right (ha k) (pow_le_one₀ hx.1 (hx.2.trans hw.le))
    have f0 : 0 ≤ f 0 := tsum_nonneg fun k => by positivity
    obtain ⟨z,hz,hval⟩ := intermediate_value_Icc h0.le (continuousOn_id.sub cont)
      (show (w-f w)/2 ∈ Set.Icc (id 0-f 0) (id w-f w) from by simp only [id,Set.mem_Icc]; constructor <;> linarith)
    change z - f z = _ at hval
    have zw : z < w := hz.2.lt_of_ne (by intro eq; subst z; linarith)
    refine ⟨z,hz.1,zw.trans hw,by linarith,?_⟩
    have h : g z * (w-z) ≤ f w - f z := by
      have gz := sg z hz.1 (zw.trans hw).le
      have fz := sf z hz.1 (zw.trans hw).le
      have sw := sf w h0.le hw.le
      change (∑' k : ℕ, a k * k * z^(k-1)) * (w-z) ≤
        (∑' k, a k * w^k) - ∑' k, a k * z^k
      rw [← gz.tsum_mul_right,← sw.tsum_sub fz]
      apply (gz.mul_right _).tsum_le_tsum _ (sw.sub fz)
      intro k
      have r := mul_le_mul_of_nonneg_left (secant w z hz.1 zw.le k) (ha k)
      simpa only [mul_assoc,mul_sub] using r
    nlinarith
  · rcases h01 with h0 | h1
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, 0 < a k * k := by
        by_contra! h
        have : (∑' j : ℕ, a j * j) ≤ 0 := tsum_nonpos h
        linarith
      have hpos := ENNReal.toReal_pos h0 (μ.apply_ne_top _)
      refine ⟨a k * k * (a 0)^(k-1),mul_pos hk (pow_pos hpos _),?_⟩
      intro z hz h1 hf
      have le : a 0 ≤ z := by
        refine le_trans ?_ hf
        simpa [f,a] using (sf z hz h1.le).le_tsum 0 (fun i _ => mul_nonneg (ha i) (pow_nonneg hz _))
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha 0) le _) hk.le).trans
        ((sg z hz h1.le).le_tsum k (fun i _ => by have := ha i; positivity))
    · refine ⟨a 1,ENNReal.toReal_pos h1 (μ.apply_ne_top _),?_⟩
      intro z hz h1 _
      simpa [a,g] using (sg z hz h1.le).le_tsum 1 (fun i _ => by have := ha i; positivity)
