import OMAStatements.S_mo_74020
import Mathlib
open OMA.S_mo_74020 Filter Topology
namespace Work
lemma aff (A B C : ℝ) (p : P) :
    DifferentiableAt ℝ (fun p : P => A*p.1+B*p.2+C) p ∧
    dx (fun p : P => A*p.1+B*p.2+C) p = A ∧
    dy (fun p : P => A*p.1+B*p.2+C) p = B := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul A).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul B)).add_const C
  have hf : fderiv ℝ (fun p : P => A*p.1+B*p.2+C) p =
      A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ := h.fderiv
  exact ⟨h.differentiableAt, by rw [dx, hf]; simp, by rw [dy, hf]; simp⟩
end Work
 theorem OMA.solution : type_of% @OMA.S_mo_74020.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d g X L U hU hg hL hLX hX
    refine ⟨fun p => g (L p), ?_, ?_⟩
    · intro s hs; simp [hLX (s,0) hs]
    · intro q hq
      have hz := (hg (L (X q))).comp (X q) (hL q hq)
      refine ⟨hz, by simpa only [hLX q hq], ?_⟩
      intro hc hy
      refine ⟨hz, hc, hy, ?_⟩
      have hd := hz.hasFDerivAt.comp_hasDerivAt q.2 (hX q hq)
      have he : (fun t => g (L (X (q.1,t)))) =ᶠ[𝓝 q.2] fun _ => g q.1 := by
        have ht : Continuous (fun t : ℝ => (q.1,t)) := by fun_prop
        filter_upwards [ht.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)] with t ht
        simpa only [hLX (q.1,t) ht]
      have hzero := hd.unique ((hasDerivAt_const q.2 (g q.1)).congr_of_eventuallyEq he)
      have hv : (c (X q)*g q.1+d (X q), -(a (X q)*g q.1+b (X q))) =
          (c (X q)*g q.1+d (X q)) • ((1,0) : P) - (a (X q)*g q.1+b (X q)) • ((0,1) : P) := by ext <;> simp
      rw [hv, map_sub, map_smul, map_smul] at hzero
      dsimp [Function.comp_def] at hzero
      unfold ratio dx dy
      apply (div_eq_div_iff hc hy).2
      dsimp only
      rw [hLX q hq]
      dsimp [dx, dy] at hy
      try simp only [smul_eq_mul] at hzero
      change (c (X q)*g q.1+d (X q)) *
        (fderiv ℝ (fun p => g (L p)) (X q)) (1,0) -
        (a (X q)*g q.1+b (X q)) *
        (fderiv ℝ (fun p => g (L p)) (X q)) (0,1) = 0 at hzero
      clear hd he hv hz hX hLX hL hg hU hc hy hq U
      dsimp [dy, dx]
      linear_combination -hzero
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, by fun_prop, by fun_prop, by fun_prop, by fun_prop, ?_⟩
    intro K
    refine ⟨fun p => 0*p.1+1*p.2+0, fun p => 0*p.1+1*p.2+K, by fun_prop, by fun_prop, ?_⟩
    intro p
    simp only [SolvesAt, ratio, (Work.aff 0 1 0 p).1, (Work.aff 0 1 K p).1,
      (Work.aff 0 1 0 p).2.1, (Work.aff 0 1 0 p).2.2,
      (Work.aff 0 1 K p).2.1, (Work.aff 0 1 K p).2.2]
    simp
  · intro ε hε
    let δ := min (ε/2) (1/2 : ℝ)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ 1/2 := min_le_right _ _
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨fun _ => 1, fun p => -p.2, fun _ => 0, fun p => (2+δ*p.1)/δ,
      fun p => 0*p.1+1*p.2+0, fun p => δ*p.1+1*p.2+2,
      by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, ?_⟩
    intro p hp
    have hx := hp.1
    have hb : 1 ≤ 2+δ*p.1 := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hx.1)]
    have hn : (2+δ*p.1)/δ ≠ 0 := div_ne_zero (by linarith) hδ.ne'
    have hquot : (δ*p.1+1*p.2+2-p.2) / ((2+δ*p.1)/δ) = δ := by
      field_simp [hδ.ne', show 2+δ*p.1 ≠ 0 by linarith]
      <;> ring
    simp only [SolvesAt, ratio, (Work.aff 0 1 0 p).1, (Work.aff δ 1 2 p).1,
      (Work.aff 0 1 0 p).2.1, (Work.aff 0 1 0 p).2.2,
      (Work.aff δ 1 2 p).2.1, (Work.aff δ 1 2 p).2.2]
    constructor
    · simpa using hn
    constructor
    · simp [hn]
    constructor
    · simpa [hn, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hquot
    constructor
    · simpa [abs_of_pos hδ] using hδε
    · have he : 0*p.1+1*p.2+0-(δ*p.1+1*p.2+2) = -(2+δ*p.1) := by ring
      rw [he, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2+δ*p.1)]
      exact hb
  · refine ⟨fun _ => 0, fun p => p.1^2+p.2^2, fun _ => 0, fun p => p.1^2+p.2^2,
      fun p => 1*p.1+1*p.2+0, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, ?_, ?_⟩
    · intro p hp
      have hn : p.1^2+p.2^2 ≠ 0 := by
        intro h; apply hp; ext <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      simp only [SolvesAt, ratio, (Work.aff 1 1 0 p).1, (Work.aff 1 1 0 p).2.1,
        (Work.aff 1 1 0 p).2.2]
      simp [hn]
    · intro w h; simpa [SolvesAt] using h.2.1
