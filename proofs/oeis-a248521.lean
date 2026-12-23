import OMAStatements.S_oeis_a248521
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace OMA.S_oeis_a248521

open Filter Topology

private noncomputable def ang (n : ℕ) : ℝ := Real.pi / (2 * n)
private lemma ap {n : ℕ} (hn : 0 < n) : 0 < ang n := by unfold ang; positivity
private lemma al : Tendsto ang atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2)).congr fun n => by unfold ang; ring
private lemma sl {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => Real.sinc (f n)) atTop (𝓝 1) := by
  simpa only [Real.sinc_zero, Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp h
private lemma sp {n : ℕ} (hn : 0 < n) : 0 < Real.sin (ang n) :=
  Real.sin_pos_of_pos_of_lt_pi (ap hn) <| (div_lt_iff₀ (by positivity)).2 <| by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]

private lemma cr : Tendsto (fun n : ℕ => Real.cot (ang n) / n) atTop (𝓝 (2 / Real.pi)) := by
  have hc : Tendsto (fun n => Real.cos (ang n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp al
  have h := (hc.div (sl al) one_ne_zero).const_mul (2 / Real.pi); rw [div_one, mul_one] at h
  refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha := (ap hn).ne'; have hs := (sp hn).ne'
  change 2 / Real.pi * (Real.cos (ang n) / Real.sinc (ang n)) = Real.cot (ang n) / n
  rw [Real.sinc_of_ne_zero ha, Real.cot_eq_cos_div_sin]
  have c : ang n * (2 * n) = Real.pi := by unfold ang; field_simp
  field_simp [Real.pi_ne_zero, ha, hs, hn']; linear_combination Real.cos (ang n) * c

private lemma cg : Tendsto (fun n : ℕ => Real.cot (ang (n + 1)) - Real.cot (ang n)) atTop (𝓝 (2 / Real.pi)) := by
  have hx : Tendsto (fun n => ang (n + 1)) atTop (𝓝 0) := al.comp (tendsto_add_atTop_nat 1)
  have hd := al.sub hx; rw [sub_zero] at hd
  have h := ((sl hd).const_mul (2 / Real.pi)).div ((sl hx).mul (sl al)) (by norm_num)
  simp only [mul_one, div_one] at h
  refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := (ap (Nat.succ_pos n)).ne'; have hb := (ap hn).ne'
  have hsa := (sp (Nat.succ_pos n)).ne'; have hsb := (sp hn).ne'
  have st : ang n - ang (n + 1) = (2 / Real.pi) * ang (n + 1) * ang n := by
    unfold ang; push_cast; field_simp [Real.pi_ne_zero, hn'.ne', (by positivity : (n : ℝ) + 1 ≠ 0)] <;> ring
  have hdiff : ang n - ang (n + 1) ≠ 0 := st ▸ mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) Real.pi_ne_zero) ha) hb
  have sc : Real.pi * (ang n - ang (n + 1)) = 2 * ang (n + 1) * ang n := by rw [st]; field_simp [Real.pi_ne_zero]
  symm; calc
    _ = Real.sin (ang n - ang (n + 1)) / (Real.sin (ang (n + 1)) * Real.sin (ang n)) := by
      rw [Real.sin_sub, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]; field_simp [hsa, hsb] <;> ring
    _ = _ := by
      dsimp only [Pi.div_apply]
      rw [Real.sinc_of_ne_zero hdiff, Real.sinc_of_ne_zero ha, Real.sinc_of_ne_zero hb]
      field_simp [Real.pi_ne_zero, hsa, hsb, ha, hb, hdiff]
      linear_combination Real.sin (ang n - ang (n + 1)) * sc

private lemma sol : type_of% @main := by
  classical
  have fr : Tendsto (fun n : ℕ => (height n : ℝ) / n) atTop (𝓝 (2 / Real.pi)) := by
    have lo := cr.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)); rw [sub_zero] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo cr ?_ (Eventually.of_forall fun _ =>
        div_le_div_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg _))
    filter_upwards [eventually_gt_atTop 0] with n _
    rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have := Int.lt_floor_add_one (Real.cot (ang n))
    change Real.cot (ang n) - 1 ≤ (⌊Real.cot (ang n)⌋ : ℤ); linarith
  have fs : ∀ᶠ n : ℕ in atTop, height (n + 1) = height n ∨ height (n + 1) = height n + 1 := by
    filter_upwards [cg.eventually_const_lt (by positivity : 0 < 2 / Real.pi),
      cg.eventually_lt_const ((div_lt_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three]) : 2 / Real.pi < 1)] with n lo hi
    change 0 < Real.cot (ang (n + 1)) - Real.cot (ang n) at lo
    change Real.cot (ang (n + 1)) - Real.cot (ang n) < 1 at hi
    have lb := Int.floor_mono (by linarith : Real.cot (ang n) ≤ Real.cot (ang (n + 1)))
    have ub : height (n + 1) < height n + 2 := Int.floor_lt.2 (by
      have := Int.lt_floor_add_one (Real.cot (ang n))
      change Real.cot (ang (n + 1)) < ((⌊Real.cot (ang n)⌋ + 2 : ℤ) : ℝ); push_cast; linarith)
    change height n ≤ height (n + 1) at lb; omega
  have stp : ∀ᶠ n : ℕ in atTop, height (n + 1) = height n + if selected n then 1 else 0 := by
    filter_upwards [fs, eventually_gt_atTop 0] with n st hn
    by_cases up : height (n + 1) = height n + 1
    · simpa [selected, hn, up] using up
    · simpa [selected, hn, up] using st.resolve_right up
  obtain ⟨b, hb⟩ := eventually_atTop.1 stp
  have cfs : ∀ᶠ n : ℕ in atTop, (Nat.count selected n : ℤ) = height n + ((Nat.count selected b : ℤ) - height b) :=
    eventually_atTop.2 ⟨b, fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => omega
      | succ n hn ih => rw [Nat.count_succ, Nat.cast_add, hb n hn]; split <;> rename_i h <;> simp [h] at * <;> omega⟩
  have hc : Tendsto (fun n : ℕ => (Nat.count selected n : ℝ) / n) atTop (𝓝 (2 / Real.pi)) := by
    have h := fr.add (tendsto_const_div_atTop_nhds_zero_nat (((Nat.count selected b : ℤ) - height b : ℤ) : ℝ))
    rw [add_zero] at h
    refine h.congr' ?_; filter_upwards [cfs] with n he
    change (height n : ℝ) / n + (((Nat.count selected b : ℤ) - height b : ℤ) : ℝ) / n = _
    rw [← add_div]; congr 1; exact_mod_cast he.symm
  have hs : (0 : ℝ) < 2 / Real.pi := by positivity
  have hinf : (Set.ofPred selected).Infinite := fun hfin => hs.ne' (tendsto_nhds_unique hc <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (hfin.toFinset.card : ℝ)) (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hfin n) (Nat.cast_nonneg n)))
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / Nat.nth selected n) atTop (𝓝 (2 / Real.pi)) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hinf] using hc.comp (Nat.nth_strictMono hinf).tendsto_atTop
  have h := (hr.inv₀ hs.ne').mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one, inv_div] at h
  refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change ((n : ℝ) / Nat.nth selected n)⁻¹ * (n / ((n : ℝ) + 1)) = _
  rw [inv_div, div_mul_div_cancel₀ hn']

end OMA.S_oeis_a248521

theorem OMA.solution : type_of% @OMA.S_oeis_a248521.main := OMA.S_oeis_a248521.sol
