import OMAReductions.R_mo_119134_R1

open Filter Topology Asymptotics
open OMA.S_mo_119134

namespace NetGain

private noncomputable def p (m : ℕ) : ℝ := 1 / (2 * (m : ℝ))

private lemma p_zero : Tendsto p atTop (𝓝 0) := by
  convert (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1/2 : ℝ)) using 1 <;>
    ext n <;> simp [p,div_eq_mul_inv,mul_comm]

private lemma scaled_choose (k : ℕ) (g : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (h : Tendsto (fun m => (g m : ℝ)*p m) atTop (𝓝 (1/2))) :
    Tendsto (fun m => ((g m).choose k : ℝ) * p m ^ k) atTop (𝓝 ((1/2)^k / k.factorial)) := by
  have e := ((isEquivalent_choose k).comp_tendsto hg).mul
    (IsEquivalent.refl (u := fun m : ℕ => p m ^ k))
  apply (IsEquivalent.tendsto_nhds_iff e).mpr
  convert (h.pow k).div_const (k.factorial : ℝ) using 1
  ext m
  simp [Function.comp_def,mul_pow,div_eq_mul_inv]
  ring

private lemma offsets (r : ℕ) :
    Tendsto (fun m : ℕ => ((m+r : ℕ) : ℝ)*p m) atTop (𝓝 (1/2)) ∧
    Tendsto (fun m : ℕ => ((m-r : ℕ) : ℝ)*p m) atTop (𝓝 (1/2)) := by
  have base : Tendsto (fun m : ℕ => (m:ℝ)*p m) atTop (𝓝 (1/2 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hn : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    dsimp [p]
    field_simp
  have van := p_zero.const_mul (r : ℝ)
  constructor
  · simpa [Nat.cast_add,add_mul] using base.add van
  · apply (show Tendsto (fun m : ℕ => (m:ℝ)*p m - (r:ℝ)*p m) atTop (𝓝 (1/2)) by
      simpa using base.sub van).congr'
    filter_upwards [eventually_ge_atTop r] with m hm
    rw [Nat.cast_sub hm,sub_mul]

private lemma no_flip (j : ℕ) :
    Tendsto (fun m => (1-p m)^(2*m-j)) atTop (𝓝 (Real.exp (-1))) := by
  have idx : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro n
    exact ⟨n,fun m hm => by omega⟩
  have base := (Real.tendsto_one_add_div_pow_exp (-1)).comp idx
  have a : Tendsto (fun m => (1-p m)^(2*m)) atTop (𝓝 (Real.exp (-1))) := by
    simpa [Function.comp_def,p,sub_eq_add_neg,div_eq_mul_inv] using base
  have b : Tendsto (fun m => (1-p m)^j) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub p_zero).pow j
  apply (show Tendsto (fun m => (1-p m)^(2*m)/(1-p m)^j) atTop (𝓝 (Real.exp (-1))) by
    simpa only [div_one,Pi.div_def] using a.div b one_ne_zero).congr'
  filter_upwards [eventually_ge_atTop (j+1)] with m hm
  have pos : 0 < 1-p m := by
    have hn : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    dsimp [p]
    apply sub_pos.mpr
    exact (div_lt_one (by positivity)).mpr (by linarith)
  rw [pow_sub₀ _ pos.ne' (show j ≤ 2*m by omega),div_eq_mul_inv]

private noncomputable def term (r s m k : ℕ) :=
  ((m+r).choose k : ℝ)*p m^k * (((m-r).choose (k+s) : ℝ)*p m^(k+s)) *
    (1-p m)^(2*m-(2*k+s))

private lemma term_limit (r s k : ℕ) : Tendsto (fun m => term r s m k) atTop
    (𝓝 (Real.exp (-1) * (1 / ((2:ℝ)^(2*k+s) * k.factorial * (k+s).factorial)))) := by
  have h := offsets r
  have grow (g : ℕ → ℕ) (hg : ∀ n m, n+r ≤ m → n ≤ g m) : Tendsto g atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n+r,hg n⟩
  have plus := scaled_choose k (fun m => m+r) (grow _ (by intros; omega)) h.1
  have minus := scaled_choose (k+s) (fun m => m-r) (grow _ (by intros; omega)) h.2
  convert (plus.mul minus).mul (no_flip (2*k+s)) using 1 <;> first | rfl | skip
  rw [show 2*k+s=k+(k+s) by omega,pow_add]
  simp only [one_div,inv_pow]
  ring

private lemma scaled_le (n k m : ℕ) (hp : 0 ≤ p m) :
    (n.choose k : ℝ)*p m^k ≤ ((n:ℝ)*p m)^k := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  exact_mod_cast Nat.choose_le_pow n k

private lemma term_bound (r s : ℕ) : ∀ᶠ m in atTop, ∀ k, ‖term r s m k‖ ≤ (1/2 : ℝ)^k := by
  filter_upwards [eventually_ge_atTop (r+1)] with m hm k
  have hn : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hr : (r:ℝ) ≤ m := by exact_mod_cast (show r ≤ m by omega)
  have hp : 0 ≤ p m := by dsimp [p]; positivity
  have den : (0:ℝ) < 2*m := by positivity
  have plus : ((m+r : ℕ):ℝ)*p m ≤ 1 := by
    simp only [p,mul_one_div,Nat.cast_add]
    exact (div_le_one den).mpr (by linarith)
  have minus : ((m-r : ℕ):ℝ)*p m ≤ 1/2 := by
    simp only [p,mul_one_div,Nat.cast_sub (show r ≤ m by omega)]
    apply (div_le_iff₀ den).mpr
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hp1 : p m ≤ 1 := (div_le_one den).mpr (by linarith)
  have first := (scaled_le (m+r) k m hp).trans (pow_le_pow_left₀ (by positivity) plus k)
  have second := (scaled_le (m-r) (k+s) m hp).trans (pow_le_pow_left₀ (by positivity) minus (k+s))
  have last := pow_le_one₀ (sub_nonneg.mpr hp1) (show 1-p m ≤ 1 by linarith) (n := 2*m-(2*k+s))
  have pos : 0 ≤ 1-p m := by linarith
  have prod := mul_le_mul (mul_le_mul first second (by positivity) (by positivity))
    last (by positivity) (by positivity)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ term r s m k by unfold term; positivity)]
  apply le_trans prod
  simp only [one_pow,one_mul,mul_one]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma sum_terms (r s m : ℕ) : (∑' k, term r s m k) = netGainProbability m r s := by
  rw [tsum_eq_sum (s := Finset.range (m-r-s+1))]
  · unfold netGainProbability
    apply Finset.sum_congr rfl
    intro k _
    unfold term p
    rw [show 2*k+s=k+(k+s) by omega,pow_add]
    ring
  · intro k hk
    simp only [Finset.mem_range,not_lt] at hk
    simp [term,Nat.choose_eq_zero_of_lt (show m-r < k+s by omega)]

end NetGain

theorem OMA.solution : OMA.R_mo_119134_R1.H1 := by
  intro r s
  have h := tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
    (NetGain.term_limit r s) (NetGain.term_bound r s)
  simpa only [NetGain.sum_terms,tsum_mul_left] using h
