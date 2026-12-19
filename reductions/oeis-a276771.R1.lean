import OMAStatements.S_oeis_a276771

-- Credit: @nixhound
namespace OMA.R_oeis_a276771_R1

open OMA.S_oeis_a276771 Finset Filter Asymptotics
open scoped Topology

-- Only inputs congruent to 1 or 5 modulo 6 occur in these bounds.
def H1 : Prop := ∀ b : ℝ, b < 1 → ∀ᶠ m : ℕ in atTop,
  b < ((∑ j ∈ range m, (a (19 + 6*j) + a (23 + 6*j)) : ℕ) : ℝ) / (m * Real.log m)

def H2 : Prop := ∀ b : ℝ, 1 < b → ∀ᶠ m : ℕ in atTop,
  ((∑ j ∈ range m, (a (19 + 6*j) + a (23 + 6*j)) : ℕ) : ℝ) / (m * Real.log m) < b

theorem twice_step_add_four_le {n : ℕ} (hn : ¬ Stop n) : 2 * step n + 4 ≤ n := by
  have hn' : 1 < n := lt_of_not_ge (fun h ↦ hn (Or.inl h))
  have hfac := (Nat.minFac_prime (ne_of_gt hn')).two_le
  have hle := Nat.minFac_le_div (by omega : 0 < n) (fun h ↦ hn (Or.inr h))
  have hdiv := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have heq : step n + n.minFac = n / n.minFac := Nat.sub_add_cancel hle
  have hm := Nat.mul_le_mul_left (n / n.minFac) hfac
  omega

theorem hits_stop (n : ℕ) : ∃ k : ℕ, Stop (step^[k] n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : Stop n
    · exact ⟨0, hn⟩
    have := twice_step_add_four_le hn
    obtain ⟨k,hk⟩ := ih (step n) (by omega)
    exact ⟨k+1,hk⟩

theorem stop_at_a (n : ℕ) : Stop (step^[a n] n) := Nat.sInf_mem (hits_stop n)

theorem a_le_of_stop_at {n k : ℕ} (hk : Stop (step^[k] n)) : a n ≤ k :=
  Nat.sInf_le (s := {m : ℕ | Stop (step^[m] n)}) hk

theorem a_eq_zero_iff_stop {n : ℕ} : a n = 0 ↔ Stop n := by
  constructor
  · intro hn
    have := stop_at_a n
    rwa [hn, Function.iterate_zero_apply] at this
  · intro hn
    exact Nat.eq_zero_of_le_zero (a_le_of_stop_at (k := 0) hn)

theorem a_eq_succ_step {n : ℕ} (hn : ¬ Stop n) : a n = a (step n) + 1 := by
  apply le_antisymm (a_le_of_stop_at (n := n) (k := a (step n) + 1) (stop_at_a (step n)))
  cases hk : a n with
  | zero => exact False.elim (hn (a_eq_zero_iff_stop.mp hk))
  | succ k =>
    have h := stop_at_a n
    rw [hk, Function.iterate_succ_apply] at h
    exact Nat.succ_le_succ (a_le_of_stop_at h)

theorem a_double_add_four (n : ℕ) : a (2 * n + 4) = a n + 1 := by
  have he : 2 ∣ 2 * n + 4 := ⟨n+2, by omega⟩
  have hs : ¬ Stop (2*n+4) := by
    rintro (h|h)
    · omega
    · have h' := (Nat.dvd_prime h).mp he
      omega
  rw [a_eq_succ_step hs]
  congr 2
  rw [step, (Nat.minFac_eq_two_iff _).mpr he]
  omega

theorem a_six_add_twenty_one (n : ℕ) : a (6*n + 21) = a n + 2 := by
  have hd : 3 ∣ 6*n + 21 := ⟨2*n + 7, by omega⟩
  have hs : ¬ Stop (6*n + 21) := by
    rintro (h|h)
    · omega
    · have h' := (Nat.dvd_prime h).mp hd
      omega
  have hu := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
  have hl := (Nat.minFac_prime (by omega : 6*n + 21 ≠ 1)).two_le
  have h2 : (6*n + 21).minFac ≠ 2 := fun h ↦ by
    obtain ⟨k,hk⟩ := (Nat.minFac_eq_two_iff _).mp h
    omega
  have hstep : step (6*n+21) = 2*n+4 := by
    rw [step, show (6*n+21).minFac = 3 by omega]
    omega
  rw [a_eq_succ_step hs, hstep, a_double_add_four]

theorem a_le_self (n : ℕ) : a n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Stop n
    · simp [a_eq_zero_iff_stop.mpr hs]
    have hbound := twice_step_add_four_le hs
    have hrec := ih (step n) (by omega)
    rw [a_eq_succ_step hs]
    omega

theorem six_block_sum (a S : ℕ → ℕ) (hS : ∀ n, S (n+1) = S n + a n) (h0 : S 0 = 0)
    (he : ∀ j, a (2*j+4) = a j+1) (h3 : ∀ j, a (6*j+21) = a j+2) (m : ℕ) :
    S (18 + 6*m) + S 7 = S 18 + S (7 + 3*m) + S m +
      (∑ j ∈ range m, (a (19 + 6*j) + a (23 + 6*j))) + 5*m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have he0 : a (18+6*m) = a (7+3*m)+1 := by convert he (7+3*m) using 2; omega
    have he2 : a (18+6*m+2) = a (7+3*m+1)+1 := by convert he (7+3*m+1) using 2; omega
    have he4 : a (18+6*m+4) = a (7+3*m+2)+1 := by convert he (7+3*m+2) using 2; omega
    have ho3 : a (18+6*m+3) = a m+2 := by convert h3 m using 2; omega
    rw [show 18+6*(m+1)=18+6*m+6 by omega, show 7+3*(m+1)=7+3*m+3 by omega,
      sum_range_succ, Nat.mul_succ]
    simp only [hS] at ih ⊢
    rw [he0, he2, he4, ho3, show 18+6*m+1=19+6*m by omega,
      show 18+6*m+5=23+6*m by omega]
    omega

theorem prefix_increment_le (a T : ℕ → ℕ) (hT : ∀ k, T (k+1) = T k + a k)
    (ha : ∀ k, a k ≤ k) (s d : ℕ) : T (s+d) ≤ T s + d * (s+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, hT]
    have := ha (s+d)
    nlinarith only [ih,this,Nat.zero_le d]

theorem prefix_block_interpolation (a T : ℕ → ℕ) (hT : ∀ k, T (k+1) = T k + a k)
    (ha : ∀ k, a k ≤ k) :
    (fun n : ℕ ↦ (T n : ℝ) - T (18+6*((n-18)/6))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  have monoT : Monotone T := monotone_nat_of_le_succ (fun k ↦ by rw [hT]; omega)
  have hO : (fun n : ℕ ↦ (T n : ℝ) - T (18+6*((n-18)/6))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
    refine isBigO_iff.mpr ⟨5, ?_⟩
    filter_upwards [eventually_ge_atTop 18] with n hn
    let m := 18+6*((n-18)/6)
    have hmn : m ≤ n := by dsimp [m]; omega
    have hd : n-m ≤ 5 := by dsimp [m]; omega
    have hsum := prefix_increment_le a T hT ha m (n-m)
    have heq : m+(n-m) = n := by omega
    rw [heq] at hsum
    have hmul := Nat.mul_le_mul_right n hd
    change ‖(T n : ℝ) - T m‖ ≤ 5 * ‖(n : ℝ)‖
    have hmono : (T m : ℝ) ≤ T n := by exact_mod_cast monoT hmn
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hmono), Real.norm_natCast]
    have hbound : T n ≤ T m + 5*n := by omega
    linarith only [show (T n : ℝ) ≤ T m + 5*(n : ℝ) by exact_mod_cast hbound]
  have hlog : (fun _ : ℕ ↦ (1:ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log n) :=
    Real.isLittleO_const_log_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have h := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hlog
  apply hO.trans_isLittleO
  simpa only [Pi.mul_apply,mul_one] using h

theorem exact_oeis_target (a : ℕ → ℕ) (ha : ∀ n, a n ≤ n)
    (hz : (fun n : ℕ ↦ ((∑ k ∈ range n, a k : ℕ) : ℝ) - n * Real.log n / 2)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n)) :
    (fun n : ℕ ↦ ((∑ k ∈ Icc 1 n, a k : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log n / 2 - (n : ℝ) / 2) := by
  let P (n : ℕ) : ℝ := n * Real.log n / 2
  let T (n : ℕ) : ℝ := (∑ k ∈ range n, a k : ℕ)
  have half {f : ℕ → ℝ} (h : f =o[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n)) :
      f =o[atTop] P := by
    simpa [P, div_eq_inv_mul] using h.const_mul_right (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  have hT : T ~[atTop] P := half hz
  have hn : (fun n : ℕ ↦ (n : ℝ)) =o[atTop] P := by
    apply half
    have hl := (Real.isLittleO_const_log_atTop (c := 1)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, mul_comm] using hl.mul_isBigO (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop)
  have hbig : (fun n ↦ (a n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    .of_norm_le fun n ↦ by simpa using (show (a n : ℝ) ≤ n by exact_mod_cast ha n)
  have hG : (fun n : ℕ ↦ P n - (n : ℝ)/2) ~[atTop] P := by
    apply IsEquivalent.refl.sub_isLittleO
    simpa [div_eq_inv_mul] using hn.const_mul_left ((2 : ℝ)⁻¹)
  apply IsEquivalent.trans _ hG.symm
  apply (hT.add_isLittleO (hbig.trans_isLittleO hn)).congr_left
  apply Eventually.of_forall
  intro n
  have hset : insert 0 (Icc 1 n) = range (n+1) := by ext k; simp; omega
  have hz0 : a 0 = 0 := Nat.le_zero.mp (ha 0)
  have hs := congrArg (fun s : Finset ℕ ↦ ∑ i ∈ s, a i) hset
  simpa [sum_insert, sum_range_succ, hz0, T, Pi.add_apply] using (congrArg (Nat.cast : ℕ → ℝ) hs).symm

theorem block_ratio : Tendsto (fun n : ℕ => (((n-18)/6 : ℕ) : ℝ) / n) atTop (𝓝 (1/6 : ℝ)) := by
  have low : Tendsto (fun n : ℕ => (1/6 : ℝ) - 4/n) atTop (𝓝 (1/6 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/6 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 18] with n hn
    have hb : n ≤ 6*((n-18)/6)+24 := by omega
    have hr : (n : ℝ) ≤ 6*(((n-18)/6 : ℕ) : ℝ)+24 := by exact_mod_cast hb
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
    apply (le_div_iff₀ hp).mpr
    field_simp [hp.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 18] with n hn
    have hb : 6*((n-18)/6) ≤ n := by omega
    have hr : 6*(((n-18)/6 : ℕ) : ℝ) ≤ n := by exact_mod_cast hb
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
    apply (div_le_iff₀ hp).mpr
    linarith

theorem half_block_ratio : Tendsto (fun n : ℕ => ((7+3*((n-18)/6) : ℕ) : ℝ) / n) atTop (𝓝 (1/2 : ℝ)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (7 : ℝ)).add (block_ratio.const_mul 3)
  convert h using 1
  · ext n
    push_cast
    ring
  · norm_num

theorem block_tendsto : Tendsto (fun n : ℕ => (n-18)/6) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (6*k+18)] with n hn
  omega

theorem contraction_two_scales (z : ℕ → ℝ) (f g : ℕ → ℕ)
    (hscale : ∀ᶠ n in atTop, f n ≤ n / 2 ∧ g n ≤ n / 6)
    (herr : (fun n => z n - z (f n) - z (g n)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log n)) :
    z =o[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  let T (n : ℕ) := (n : ℝ) * Real.log n
  have tpos (n : ℕ) : 0 ≤ T n := by
    rcases n with _ | n
    · simp [T]
    · apply mul_nonneg (by positivity)
      apply Real.log_nonneg
      exact_mod_cast Nat.succ_pos n
  have tcomp {k n : ℕ} (hkn : k ≤ n) : T k ≤ (k : ℝ) * Real.log n := by
    rcases k with _ | k
    · simp [T]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (by positivity)
      exact_mod_cast hkn
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hscale.and (isLittleO_iff.mp herr (show 0 < ε / 6 by positivity)))
  let B := max N 6
  let D := ∑ k ∈ Finset.range B, |z k|
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => abs_nonneg _
  have bound (n : ℕ) : |z n| ≤ ε / 2 * T n + D * (n + 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < B
      · have hb : |z n| ≤ D :=
          Finset.single_le_sum (fun k _ => abs_nonneg (z k)) (Finset.mem_range.mpr hn)
        have hd : D ≤ D * (n + 1) := by nlinarith [mul_nonneg hD (Nat.cast_nonneg (α := ℝ) n)]
        linarith [mul_nonneg (show 0 ≤ ε/2 by positivity) (tpos n)]
      · have hnN : N ≤ n := le_trans (le_max_left _ _) (Nat.le_of_not_gt hn)
        have hn6 : 6 ≤ n := le_trans (le_max_right _ _) (Nat.le_of_not_gt hn)
        obtain ⟨⟨hf,hg⟩,he⟩ := hN n hnN
        change ‖z n - z (f n) - z (g n)‖ ≤ ε / 6 * ‖T n‖ at he
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tpos n)] at he
        have hfn : f n < n := by omega
        have hgn : g n < n := by omega
        have hsum : 3 * (f n + g n) ≤ 2 * n := by omega
        have hrs : 3 * ((f n : ℝ) + g n) ≤ 2 * n := by exact_mod_cast hsum
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        have hT : 3 * (T (f n) + T (g n)) ≤ 2 * T n := by
          dsimp only [T]
          nlinarith [mul_le_mul_of_nonneg_right hrs hlog, tcomp hfn.le, tcomp hgn.le]
        have hbuf : (f n : ℝ) + g n + 2 ≤ n + 1 := by exact_mod_cast (show f n + g n + 2 ≤ n + 1 by omega)
        have htri : |z n| ≤ |z n - z (f n) - z (g n)| + |z (f n)| + |z (g n)| := by
          calc
            _ = |(z n - z (f n) - z (g n) + z (f n)) + z (g n)| := by congr 1; ring
            _ ≤ _ := (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
        nlinarith [ih _ hfn, ih _ hgn, mul_le_mul_of_nonneg_left hT hε.le,
          mul_le_mul_of_nonneg_left hbuf hD]
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (4 * D / ε), eventually_ge_atTop 1] with n hl hn
  change ‖z n‖ ≤ ε * ‖T n‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tpos n)]
  have he : 4 * D ≤ (Real.log n) * ε := (div_le_iff₀ hε).mp hl
  have hr : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hmain := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)
  have hbuf := mul_le_mul_of_nonneg_left hr hD
  have hb := bound n
  dsimp only [T] at hb ⊢
  nlinarith

theorem scaled_mul_log_ratio (f : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((f n : ℝ) * Real.log (f n)) / ((n : ℝ) * Real.log n))
      atTop (𝓝 c) := by
  have hnlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcLog : Tendsto (fun n : ℕ => Real.log ((f n : ℝ) / n)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hf
  have hadd := tendsto_const_nhds (f := atTop (α := ℕ)) (x := (1 : ℝ)) |>.add (hcLog.div_atTop hnlog)
  have hlim := hf.mul hadd
  simp only [add_zero, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [hf.eventually_const_lt hc, eventually_ge_atTop 2] with n hn hn2
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hf' : (f n : ℝ) ≠ 0 := by intro hf0; simp [hf0] at hn
  have hlog := Real.log_pos hn'
  change (f n : ℝ) / n * (1 + Real.log ((f n : ℝ) / n) / Real.log n) = _
  rw [Real.log_div hf' (by positivity)]
  field_simp
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276771.main := by
  intro hlo hhi
  let S (n : ℕ) := ∑ k ∈ range n, a k
  let U (m : ℕ) := ∑ j ∈ range m, (a (19 + 6*j) + a (23 + 6*j))
  let L (n : ℕ) := (n : ℝ) * Real.log n
  let g (n : ℕ) := (n-18)/6
  let f (n : ℕ) := 7+3*g n
  let z (n : ℕ) := (S n : ℝ) - L n / 2
  have hS (n : ℕ) : S (n+1) = S n + a n := sum_range_succ ..
  have hlim : Tendsto (fun m => (U m : ℝ) / L m) atTop (𝓝 1) := tendsto_order.mpr ⟨hlo,hhi⟩
  have hf : Tendsto (fun n => L (f n) / L n) atTop (𝓝 (1/2 : ℝ)) :=
    scaled_mul_log_ratio _ (by norm_num) half_block_ratio
  have hg : Tendsto (fun n => L (g n) / L n) atTop (𝓝 (1/6 : ℝ)) :=
    scaled_mul_log_ratio _ (by norm_num) block_ratio
  have hL : ∀ᶠ n in atTop, L n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1<n by omega)
    exact mul_ne_zero (by linarith) (Real.log_pos h).ne'
  have hU : Tendsto (fun n => (U (g n) : ℝ) / L n) atTop (𝓝 (1/6 : ℝ)) := by
    have ht := (hlim.comp block_tendsto).mul hg
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [block_tendsto.eventually hL] with n hn
    dsimp only [Function.comp_apply]
    change (U (g n) : ℝ) / L (g n) * (L (g n) / L n) = _
    field_simp [show L (g n) ≠ 0 from hn]
  have hLlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun n => (g n : ℝ) / L n) atTop (𝓝 0) := by
    simpa [L, div_div] using block_ratio.div_atTop hLlog
  have hc : Tendsto (fun n => ((S 18 : ℝ) - S 7) / L n) atTop (𝓝 0) := by
    simpa [L, div_div] using (tendsto_const_div_atTop_nhds_zero_nat ((S 18 : ℝ) - S 7)).div_atTop hLlog
  have htail := prefix_block_interpolation a S hS a_le_self
  have ht : Tendsto (fun n => ((S n : ℝ)-S (18+6*g n)) / L n) atTop (𝓝 0) :=
    (isLittleO_iff_tendsto' (hL.mono fun _ h hh => (h hh).elim)).mp htail
  apply exact_oeis_target a a_le_self
  apply contraction_two_scales z f g
  · filter_upwards [eventually_ge_atTop 18] with n hn
    dsimp [f,g]
    omega
  apply (isLittleO_iff_tendsto' (hL.mono fun _ h hh => (h hh).elim)).mpr
  have limit := (((((ht.add hc).add hU).add (hlin.const_mul 5)).add (hf.div_const 2)).add (hg.div_const 2)).sub (tendsto_const_nhds (x := (1/2 : ℝ)))
  norm_num at limit
  apply limit.congr'
  filter_upwards [hL] with n hn
  have hb := six_block_sum a S hS (by simp [S]) a_double_add_four a_six_add_twenty_one (g n)
  have hreal : (S (18+6*g n) : ℝ) + S 7 = S 18 + (S (f n) : ℝ) + S (g n) + U (g n) + 5*(g n : ℝ) := by exact_mod_cast hb
  change ((S n : ℝ)-S (18+6*g n))/L n + ((S 18 : ℝ)-S 7)/L n + (U (g n) : ℝ)/L n + 5*((g n : ℝ)/L n) + (L (f n)/L n)/2 + (L (g n)/L n)/2 - 1/2 = (z n-z (f n)-z (g n))/L n
  dsimp only [z]
  field_simp [hn]
  linarith

end OMA.R_oeis_a276771_R1
