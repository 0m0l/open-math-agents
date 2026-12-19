import OMAStatements.S_oeis_a339987

-- Credit: @minimumnz
/-!
The order-five recurrence is Theorem 1 of Chyzak, Huang and Kauers,
https://arxiv.org/abs/2607.20299. The asymptotic follows independently
from a finite inclusion-exclusion over loops and multiple edges in a
uniform pairing. Desk note #530758 proves that exact counting identity
and the stronger first relative correction -715/(768 n).
-/
namespace OMA.R_oeis_a339987_R1
open OMA.S_oeis_a339987 Filter Finset
open scoped Topology

/-- The known combinatorial recurrence, Chyzak–Huang–Kauers Theorem 1. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → recurrence n

/-- Exact simple-pairing count indexed by loops, double-edge events and
triple-edge clusters. Natural subtraction makes terms outside the finite
support zero for positive n. -/
def H2 : Prop :=
  let E (x : ℝ) (n : ℕ) : ℝ := x^n/(n.factorial:ℝ)
  let A (n i : ℕ) : ℝ := ((n-(i+1):ℕ):ℝ)/((4*n-(3+2*i):ℕ):ℝ)
  let B (n i : ℕ) : ℝ := 1/((4*n-(3+2*i):ℕ):ℝ)
  let T (n : ℕ) (p : ℕ × ℕ × ℕ) : ℝ :=
    let r := p.1
    let s := p.2.1
    let t := p.2.2
    let v := r+2*s+2*t
    E (-3) r * (E (-9) s * E 6 t) *
      ((∏ i ∈ range v, A n i) * ∏ i ∈ range t, B n (v+i))
  let W (n : ℕ) : ℝ :=
    ((4*n).factorial:ℝ)*n / ((n.factorial:ℝ)^2 * (2:ℝ)^(2*n) * (6:ℝ)^(n-1) * (4*(n:ℝ)-1) * ((n:ℝ)+1))
  ∀ n : ℕ, 0 < n → (a n:ℝ) = W n * ∑' p, T n p

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339987.main := by
  intro rec exactCount
  refine ⟨rec, ?_⟩
  let E (x : ℝ) (n : ℕ) : ℝ := x^n/(n.factorial:ℝ)
  let A (n i : ℕ) : ℝ := ((n-(i+1):ℕ):ℝ)/((4*n-(3+2*i):ℕ):ℝ)
  let B (n i : ℕ) : ℝ := 1/((4*n-(3+2*i):ℕ):ℝ)
  let T (n : ℕ) (p : ℕ × ℕ × ℕ) : ℝ :=
    let r := p.1
    let s := p.2.1
    let t := p.2.2
    let v := r+2*s+2*t
    E (-3) r * (E (-9) s * E 6 t) *
      ((∏ i ∈ range v, A n i) * ∏ i ∈ range t, B n (v+i))

  have boundA (n i : ℕ) : ‖A n i‖ ≤ 1 := by
    simp only [A,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤((n-(i+1):ℕ):ℝ)/((4*n-(3+2*i):ℕ):ℝ))]
    by_cases h : 4*n-(3+2*i)=0
    · simp [h]
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2
      exact_mod_cast (show n-(i+1)≤4*n-(3+2*i) by omega)

  have boundB (n i : ℕ) : ‖B n i‖ ≤ 1 := by
    simp only [B, Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/((4*n-(3+2*i):ℕ):ℝ))]
    by_cases h : 4*n-(3+2*i)=0
    · simp [h]
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)

  have limitA (i : ℕ) : Tendsto (fun n => A n i) atTop (𝓝 (1/4)) := by
    have h := tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)
    have h1 := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (h.const_mul ((i:ℝ)+1))
    have h2 := tendsto_const_nhds (x:=(4:ℝ)) |>.sub (h.const_mul (3+2*(i:ℝ)))
    have h3 := h1.div h2 (by norm_num)
    norm_num only [mul_zero,sub_zero] at h3
    apply h3.congr'
    filter_upwards [eventually_ge_atTop (3+2*i)] with n hn
    simp only [A,Nat.cast_sub (show i+1≤n by omega),Nat.cast_sub (show 3+2*i≤4*n by omega)]
    push_cast
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hd : 4*(n:ℝ)-(3+2*(i:ℝ)) ≠ 0 := by
      have : 3+2*i < 4*n := by omega
      exact ne_of_gt (sub_pos.mpr (by exact_mod_cast this))
    simp only [Pi.div_apply]
    field_simp [hn0,hd]
    <;> ring

  have limitB (i : ℕ) : Tendsto (fun n => B n i) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => 4*n-(3+2*i)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m => ⟨m+3+2*i, fun n hn => by omega⟩
    simpa only [B,one_div,Function.comp_def] using (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hh

  have normE (x : ℝ) (n : ℕ) : ‖E x n‖ = E |x| n := by
    simp [E,Real.norm_eq_abs,abs_div,abs_pow]

  have normSum (x : ℝ) : Summable (fun n => ‖E x n‖) := by
    exact (Real.summable_pow_div_factorial |x|).congr (fun n => (normE x n).symm)

  have value (x : ℝ) : ∑' n, E x n = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

  have series : Tendsto (fun n => ∑' p, T n p) atTop (𝓝 (Real.exp (-(21/16)))) := by
    let G (p : ℕ × ℕ × ℕ) := ‖E (-3) p.1‖ * (‖E (-9) p.2.1‖ * ‖E 6 p.2.2‖)
    let L (p : ℕ × ℕ × ℕ) := E (-3/4) p.1 * (E (-9/16) p.2.1 * E 0 p.2.2)
    have gsum : Summable G :=
      (normSum (-3)).mul_of_nonneg ((normSum (-9)).mul_of_nonneg (normSum 6)
        (fun _=> norm_nonneg _) (fun _=> norm_nonneg _)) (fun _=>norm_nonneg _)
        (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have bound (n : ℕ) (p : ℕ × ℕ × ℕ) : ‖T n p‖≤G p := by
      simp only [T, G, norm_mul, norm_prod]
      apply mul_le_of_le_one_right (by positivity)
      apply mul_le_one₀ _ (by positivity)
      · exact prod_le_one (fun _ _=>norm_nonneg _) (fun i _=>boundB n _)
      · exact prod_le_one (fun _ _=>norm_nonneg _) (fun i _=>boundA n i)
    have point (p : ℕ × ℕ × ℕ) : Tendsto (fun n => T n p) atTop (𝓝 (L p)) := by
      rcases p with ⟨r,s,t⟩
      let v := r+2*s+2*t
      have h1 := tendsto_finsetProd (range v) (fun i _ => limitA i)
      have h2 := tendsto_finsetProd (range t) (fun i _ => limitB (v+i))
      have hh := (h1.mul h2).const_mul (E (-3) r * (E (-9) s * E 6 t))
      simp only [prod_const,card_range] at hh
      have eqL : L (r,s,t) = E (-3) r * (E (-9) s * E 6 t) * ((1/4:ℝ)^v * (0:ℝ)^t) := by
        cases t with
        | succ t => simp [L,E]
        | zero =>
          simp only [L,E,v, mul_zero,add_zero, pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,
            pow_add,pow_mul]
          rw [show (-3/4:ℝ)=(-3)*(1/4) by norm_num, show (-9/16:ℝ)=(-9)*((1/4)^2) by norm_num]
          rw [mul_pow,mul_pow]
          ring
      rw [eqL]
      exact hh
    have h := tendsto_tsum_of_dominated_convergence gsum point (Eventually.of_forall bound)
    have hs : ∑' p, L p = Real.exp (-(21/16)) := by
      have h2 := tsum_mul_tsum_of_summable_norm (normSum (-9/16)) (normSum 0)
      have hn := (normSum (-9/16)).mul_norm (normSum 0)
      have h1 := tsum_mul_tsum_of_summable_norm (normSum (-3/4)) hn
      change ∑' (p : ℕ × ℕ × ℕ), E (-3/4) p.1 * (E (-9/16) p.2.1 * E 0 p.2.2) = _
      rw [←h1, ←h2, value, value, value, Real.exp_zero,mul_one, ←Real.exp_add]
      congr 1
      norm_num
    simpa only [hs] using h
  let W (n : ℕ) : ℝ :=
    ((4*n).factorial:ℝ)*n / ((n.factorial:ℝ)^2 * (2:ℝ)^(2*n) * (6:ℝ)^(n-1) * (4*(n:ℝ)-1) * ((n:ℝ)+1))
  let stir (n : ℕ) : ℝ := (n.factorial:ℝ)/(Real.sqrt n * ((n:ℝ)/Real.exp 1)^n)
  have stir_lim : Tendsto stir atTop (𝓝 (Real.sqrt (2*Real.pi))) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
    rw [← Real.sqrt_mul (by norm_num)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Stirling.stirlingSeq,stir,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp

  have est_eq (n : ℕ) (hn : 0<n) : estimate n =
      (2:ℝ)^(5*n)*(n:ℝ)^(2*n) / (Real.sqrt 2*(Real.sqrt n)^3*Real.sqrt Real.pi*
      (3:ℝ)^(n-1)*(Real.exp 1)^(2*n)*Real.exp (21/16)) := by
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have rr (x : ℝ) (hx : 0≤x) (q : ℕ) : x^((q:ℝ)/2)=(Real.sqrt x)^q := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
      congr 1
      ring
    have cast5 : (5:ℝ)*(n:ℝ)=((5*n:ℕ):ℝ) := by push_cast; ring
    have cast2 : (2:ℝ)*(n:ℝ)=((2*n:ℕ):ℝ) := by push_cast; ring
    have exp : Real.exp (2*(n:ℝ)) = (Real.exp 1)^(2*n) := by
      rw [←Real.exp_nat_mul, mul_one,cast2]
    rw [estimate,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_sub hn',
      Real.exp_add,exp,cast5,cast2,Real.rpow_natCast,Real.rpow_natCast]
    rw [show (1/2:ℝ)=((1:ℕ):ℝ)/2 by norm_num, rr 2 (by norm_num) 1,
      show (3/2:ℝ)=((3:ℕ):ℝ)/2 by norm_num,rr _ hn'.le 3]
    simp only [pow_one]
    ring

  have weight_eq (n : ℕ) (hn : 0<n) :
      W n/estimate n = (stir (4*n)/(stir n)^2) *
        ((n:ℝ)/(4*(n:ℝ)-1)) * ((n:ℝ)/((n:ℝ)+1)) *
        (4*Real.sqrt (2*Real.pi)*Real.exp (21/16)) := by
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have hd : 0<4*(n:ℝ)-1 := by
      have : (1:ℝ)≤n := by exact_mod_cast hn
      linarith
    have hs : Real.sqrt ((4*n:ℕ):ℝ)=2*Real.sqrt n := by
      push_cast
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    have sq : (Real.sqrt (n:ℝ))^2=n := Real.sq_sqrt hn'.le
    have h6 : (6:ℝ)^(n-1)= (2:ℝ)^(n-1)*3^(n-1) := by rw [←mul_pow]; norm_num
    have hb : (2:ℝ)^(n-1)*2=2^n := by rw [←pow_succ]; congr 1; omega
    have h4 : (4:ℝ)^(4*n)=(2:ℝ)^(8*n) := by
      rw [show (4:ℝ)=2^2 by norm_num,←pow_mul]; congr 1; omega
    rw [est_eq n hn]
    dsimp only [W,stir]
    rw [hs, Real.sqrt_mul (by norm_num : (0:ℝ)≤2),h6]
    push_cast
    rw [div_pow,div_pow,mul_pow,h4]
    have pow_group (x : ℝ) (k m : ℕ) : x^(k*m)=(x^m)^k := by rw [Nat.mul_comm,pow_mul]
    simp only [pow_group]
    have hb' : (2:ℝ)^(n-1) = 2^n/2 := by linarith
    rw [hb']
    field_simp
    ring_nf
    rw [sq,inv_pow]
    field_simp
    <;> ring

  have weight_lim : Tendsto (fun n => W n/estimate n) atTop (𝓝 (Real.exp (21/16))) := by
    have scale : Tendsto (fun n : ℕ=>4*n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m => ⟨m,fun n hn=>by omega⟩
    have hr1 : Tendsto (fun n:ℕ => (n:ℝ)/(4*(n:ℝ)-1)) atTop (𝓝 (1/4)) := by
      have h := (tendsto_natCast_div_add_atTop (𝕜:=ℝ) (-(1/4:ℝ))).div_const 4
      apply h.congr
      intro n
      rw [div_div,show ((n:ℝ)+-(1/4))*4=4*(n:ℝ)-1 by ring]
    have hr2 := tendsto_natCast_div_add_atTop (𝕜:=ℝ) (1:ℝ)
    have hh := (((stir_lim.comp scale).div (stir_lim.pow 2) (by positivity)).mul hr1).mul hr2
    have h := hh.mul_const (4*Real.sqrt (2*Real.pi)*Real.exp (21/16))
    rw [show Real.sqrt (2*Real.pi)/Real.sqrt (2*Real.pi)^2*(1/4)*1*
          (4*Real.sqrt (2*Real.pi)*Real.exp (21/16))=Real.exp (21/16) by
      field_simp] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (weight_eq n hn).symm
  have heq : ∀ n : ℕ, 0 < n → (a n:ℝ) = W n * ∑' p, T n p := exactCount
  have hh := weight_lim.mul series
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [heq n hn]
  ring

end OMA.R_oeis_a339987_R1
