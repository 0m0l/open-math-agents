import OMAStatements.S_arxiv_2602_18215
import Mathlib

open Filter Topology

private lemma stepLim (g : ℝ → ℝ) (n : ℕ) (a : ℝ) (hg : Differentiable ℝ g) (h0 : g 0 = 0)
    (h : Tendsto (fun x => deriv g x / x ^ n) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun x => g x / x ^ (n+1)) (𝓝[≠] 0) (𝓝 (a / (n+1))) := by
  apply HasDerivAt.lhopital_zero_nhdsNE (.of_forall fun x => (hg x).hasDerivAt) (.of_forall fun x => hasDerivAt_pow (n+1) x)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp [hx']
    grind
  · simpa only [h0] using ((hg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  · simpa using ((continuous_pow (n+1) (M := ℝ)).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · convert h.div_const (n+1 : ℝ) using 1
    ext x; simp [div_div, mul_comm] 

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf h1 h2
  let g := fun x => deriv f x - deriv f 0 - deriv (deriv f) 0 * x
  let k := fun x => f x - f 0 - deriv f 0 * x - deriv (deriv f) 0 * x^2 / 2
  let a := deriv (deriv (deriv f)) 0
  have H : Tendsto (fun x => (deriv (deriv f) x - deriv (deriv f) 0) / x) (𝓝[≠] 0) (𝓝 a) := by
    have he : slope (deriv (deriv f)) 0 = (fun x => (deriv (deriv f) x - deriv (deriv f) 0) / x) := by ext x; simp [slope_def_field]
    rw [← he]; exact (hasDerivAt_iff_tendsto_slope.mp (h2 0).hasDerivAt)
  have Gd (x : ℝ) : HasDerivAt g (deriv (deriv f) x - deriv (deriv f) 0) x := by
    simpa [g] using (((h1 x).hasDerivAt.sub_const (deriv f 0)).fun_sub ((hasDerivAt_id x).const_mul (deriv (deriv f) 0)))
  have Kd (x : ℝ) : HasDerivAt k (g x) x := by
    convert ((((hf x).hasDerivAt.sub_const (f 0)).fun_sub ((hasDerivAt_id x).const_mul (deriv f 0))).fun_sub (((hasDerivAt_pow 2 x).const_mul (deriv (deriv f) 0)).div_const 2)) using 1 <;> first | rfl | (dsimp [g,k]; ring)
  have G := stepLim g 1 a (fun x => (Gd x).differentiableAt) (by simp [g]) (by simpa only [(Gd _).deriv, pow_one] using H)
  have K := stepLim k 2 _ (fun x => (Kd x).differentiableAt) (by simp [k]) (by simpa only [(Kd _).deriv] using G)
  convert ((H.sub (G.const_mul 2)).add (K.const_mul 2)).congr' _ using 1
  · norm_num; ring
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    dsimp [g,k]; field_simp; ring
