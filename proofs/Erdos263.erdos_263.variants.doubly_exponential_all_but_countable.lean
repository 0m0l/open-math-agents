import FormalConjectures.ErdosProblems.«263»
import Mathlib.Analysis.SpecificLimits.Basic

section
open Filter Set
open scoped Topology Classical

private abbrev T (f : ℕ → ℝ) (l : ℝ) := Tendsto f atTop (𝓝 l)
private noncomputable def u (α : ℝ) (n : ℕ) : ℝ := (α ^ (2 ^ n : ℕ))⁻¹
private noncomputable def a (α : ℝ) (n : ℕ) : ℕ := ⌊α ^ (2 ^ n : ℕ)⌋₊
private noncomputable def tl (b : ℕ → ℕ) (n : ℕ) : ℝ := ∑' k, (b (n + k) : ℝ)⁻¹

private lemma up {α : ℝ} (hα : 1 < α) n : 0 < u α n := inv_pos.2 (pow_pos (zero_lt_one.trans hα) _)
private lemma us (α : ℝ) n : u α (n + 1) = (u α n) ^ 2 := by simp only [u, pow_succ (2 : ℕ) n, pow_mul, inv_pow]
private lemma ut {α : ℝ} (hα : 1 < α) : T (u α) 0 := by
  change T (fun n : ℕ => (α ^ (2 ^ n : ℕ))⁻¹) 0
  simpa only [Function.comp_def] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ((tendsto_pow_atTop_atTop_of_one_lt hα).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide)))

private lemma rr {α : ℝ} {b : ℕ → ℕ} (hα : 1 < α) (hb : ∀ n, 0 < b n) (hlim : T (fun n => (a α n : ℝ) / b n) 1) :
    T (fun n => (b n : ℝ)⁻¹ / u α n) 1 := by
  have hp n : α ^ (2 ^ n : ℕ) * u α n = 1 := mul_inv_cancel₀ (pow_ne_zero _ (zero_lt_one.trans hα).ne')
  have hf : T (fun n => (a α n : ℝ) * u α n) 1 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using tendsto_const_nhds.sub (ut hα)) tendsto_const_nhds
      (fun n => by
        have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (α ^ (2 ^ n : ℕ))).le (up hα n).le
        rw [hp n, add_mul, one_mul] at h; change 1 ≤ (a α n : ℝ) * u α n + u α n at h; linarith only [h])
      (fun n => (mul_le_mul_of_nonneg_right (Nat.floor_le (pow_nonneg (zero_lt_one.trans hα).le _)) (up hα n).le).trans_eq (hp n))
  refine (by simpa only [div_one, Pi.div_def] using hlim.div hf one_ne_zero : T (fun n => ((a α n : ℝ) / b n) / ((a α n : ℝ) * u α n)) 1).congr fun n => ?_
  have ha : (a α n : ℝ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.2 (one_le_pow₀ hα.le) : 0 < a α n).ne'
  have hb' : (b n : ℝ) ≠ 0 := by exact_mod_cast (hb n).ne'
  field_simp [(up hα n).ne', ha, hb']

private lemma bu {α β : ℝ} {b c : ℕ → ℕ} (hα : 1 < α) (hβ : 1 < β) (hbc : ∀ᶠ n in atTop, b n = c n) (hbpos : ∀ n, 0 < b n) (hcpos : ∀ n, 0 < c n)
    (hb : T (fun n => (a α n : ℝ) / b n) 1) (hc : T (fun n => (a β n : ℝ) / c n) 1) : α = β := by
  have hR : T (fun n => ((b n : ℝ)⁻¹ / u α n) / ((c n : ℝ)⁻¹ / u β n)) 1 := by
    simpa only [div_one, Pi.div_def] using (rr hα hbpos hb).div (rr hβ hcpos hc) one_ne_zero
  have hP : T (fun n : ℕ => (α / β) ^ (2 ^ n : ℕ)) 1 := hR.congr' <| by
    filter_upwards [hbc] with n hn
    have hnz : (b n : ℝ) ≠ 0 := by exact_mod_cast (hbpos n).ne'
    rw [← hn, div_div_div_cancel_left' _ _ (inv_ne_zero hnz), div_pow]; simp only [u, div_eq_mul_inv, inv_inv, mul_comm]
  have hα0 : 0 < α := zero_lt_one.trans hα; have hβ0 : 0 < β := zero_lt_one.trans hβ; have hn n : 1 ≤ (2 : ℕ) ^ n := one_le_pow₀ (by decide)
  rcases lt_trichotomy α β with hlt | he | hgt
  · have h : α / β < 1 := (div_lt_one₀ hβ0).2 hlt
    exact (h.not_ge (le_of_tendsto' hP fun n => by simpa only [pow_one] using pow_right_anti₀ (div_nonneg hα0.le hβ0.le) h.le (hn n))).elim
  · exact he
  · have h : 1 < α / β := (one_lt_div₀ hβ0).2 hgt
    exact (h.not_ge (ge_of_tendsto' hP fun n => by simpa only [pow_one] using pow_right_mono₀ h.le (hn n))).elim

private lemma ts {b : ℕ → ℕ} (hs : Summable fun k => (b k : ℝ)⁻¹) n : tl b n = (b n : ℝ)⁻¹ + tl b (n + 1) := by
  have he := (by simpa only [Nat.add_comm n] using (summable_nat_add_iff n).2 hs : Summable fun k => (b (n + k) : ℝ)⁻¹).tsum_eq_zero_add
  have ht : (∑' k, (b (n + (k + 1)) : ℝ)⁻¹) = tl b (n + 1) := by unfold tl; congr 1; funext k; rw [← Nat.add_assoc, Nat.add_right_comm n]
  rw [ht] at he; simpa only [tl, Nat.add_zero] using he

private lemma recov {α : ℝ} {b : ℕ → ℕ} (hα : 1 < α) (hb : ∀ n, 0 < b n) (hlim : T (fun n => (a α n : ℝ) / b n) 1) :
    Summable (fun n => (b n : ℝ)⁻¹) ∧ ∀ᶠ n in atTop, b n = ⌊(tl b n)⁻¹ + (3 / 2 : ℝ)⌋₊ := by
  let x n := (b n : ℝ)⁻¹; have hv := up hα; have hv0 := ut hα; have hxv := rr hα hb hlim
  have hx n : 0 < x n := inv_pos.2 (Nat.cast_pos.2 (hb n))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and <| by
    filter_upwards [hxv.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn; exact ((div_lt_iff₀ (hv n)).1 hn).le)
  have hG m (hm : N ≤ m) k : u α (m + k) ≤ u α m * (1 / 2) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ, us, pow_two, pow_succ, ← mul_assoc]; exact (mul_le_mul_of_nonneg_left (hN (m + k) (by omega)).1.le (hv _).le).trans (by gcongr)
  have hxG m (hm : N ≤ m) k : x (m + k) ≤ (2 * u α m) * (1 / 2) ^ k := (hN (m + k) (by omega)).2.trans (by rw [mul_assoc]; gcongr; exact hG m hm k)
  have hS : Summable x := (summable_nat_add_iff (f := x) N).1 <| by
    simpa only [Nat.add_comm] using Summable.of_nonneg_of_le (fun k => (hx _).le) (hxG N le_rfl) (summable_geometric_two.mul_left _)
  have hSh m : Summable fun k => x (m + k) := by simpa only [Nat.add_comm] using (summable_nat_add_iff (f := x) m).2 hS
  have hTB m (hm : N ≤ m) : tl b m ≤ 4 * u α m := ((hSh m).tsum_le_tsum (hxG m hm) (summable_geometric_two.mul_left _)).trans_eq (by rw [tsum_mul_left, tsum_geometric_two]; ring)
  have hR : T (fun n => tl b (n + 2) / (u α n) ^ 2) 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (hv0.pow 2))
      (Eventually.of_forall fun n => div_nonneg (tsum_nonneg fun k => (hx _).le) (sq_nonneg _)) <| by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (div_le_iff₀ (pow_pos (hv n) 2)).2 ((hTB (n + 2) (by omega)).trans_eq (by rw [show n + 2 = n + 1 + 1 by omega, us, us]; ring))
  have hLd : T (fun n => x (n + 1) / (u α n) ^ 2) 1 := by simpa only [us] using (tendsto_add_atTop_iff_nat (f := fun n => x n / u α n) 1).2 hxv
  have hT : T (fun n => tl b (n + 1) / (u α n) ^ 2) 1 := Tendsto.congr (fun n => by rw [ts hS (n + 1), add_div]) (by simpa only [add_zero] using hLd.add hR)
  have hp n : 0 < tl b n := by rw [ts hS]; exact add_pos_of_pos_of_nonneg (hx n) (tsum_nonneg fun k => (hx _).le)
  have hx0 : T x 0 := Tendsto.congr (fun n => div_mul_cancel₀ (x n) (hv n).ne') (by simpa only [Pi.mul_def, mul_zero] using hxv.mul hv0)
  have hL : T (fun n => tl b (n + 1) / (x n) ^ 2) 1 :=
    Tendsto.congr (fun n => by change (tl b (n + 1) / (u α n) ^ 2) / ((x n / u α n) ^ 2) = _; field_simp [(hx n).ne', (hv n).ne'])
      (by simpa only [Pi.div_def, one_pow, div_one] using hT.div (hxv.pow 2) (by norm_num))
  have hD : T (fun n => tl b n / x n) 1 :=
    Tendsto.congr (fun n => by change 1 + tl b (n + 1) / (x n) ^ 2 * x n = tl b n / x n; rw [show tl b n = x n + tl b (n + 1) from ts hS n]; field_simp [(hx n).ne'])
      (by simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hL.mul hx0))
  have hDf : T (fun n => (b n : ℝ) - (tl b n)⁻¹) 1 :=
    (by simpa only [Pi.div_def, div_one] using hL.div hD one_ne_zero : T (fun n => (tl b (n + 1) / (x n) ^ 2) / (tl b n / x n)) 1).congr fun n => by
      rw [show (b n : ℝ) = (x n)⁻¹ by simp [x]]; field_simp [(hx n).ne', (hp n).ne']; linarith only [ts hS n]
  refine ⟨hS, ?_⟩
  filter_upwards [hDf.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hDf.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))] with n hl hh
  have : 0 < (tl b n)⁻¹ := inv_pos.2 (hp n)
  exact ((Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩).symm

theorem OMA.solution : type_of% @Erdos263.erdos_263.variants.doubly_exponential_all_but_countable := by
  let S := {α : ℝ | 1 < α ∧ ∃ b : ℕ → ℕ, (∀ n, 0 < b n) ∧ T (fun n => (a α n : ℝ) / b n) 1 ∧ ¬ Irrational (∑' n, (b n : ℝ)⁻¹)}
  have hS : S.Countable := by
    choose b hp hl hr using fun α : S => α.2.2
    have hR (α : S) := recov α.2.1 (hp α) (hl α)
    choose N hN using fun α : S => eventually_atTop.1 (hR α).2
    have hQ (α : S) : ∃ q : ℚ, tl (b α) (N α) = q := by
      obtain ⟨q, hq⟩ := exists_rat_of_not_irrational (hr α)
      refine ⟨q - ∑ k ∈ Finset.range (N α), (b α k : ℚ)⁻¹, ?_⟩
      have hs : (∑ k ∈ Finset.range (N α), (b α k : ℝ)⁻¹) + tl (b α) (N α) = q := by rw [← hq]; simpa only [tl, Nat.add_comm (N α)] using (hR α).1.sum_add_tsum_nat_add (N α)
      push_cast; linarith only [hs]
    choose r hrv using hQ
    refine countable_coe_iff.1 (Function.Injective.countable (f := fun α : S => (N α, r α)) fun α β he => ?_)
    have hi : N α = N β := congrArg Prod.fst he; have hv : r α = r β := congrArg Prod.snd he
    have hs : tl (b α) (N α) = tl (b β) (N α) := by rw [hrv α, hv, hi, hrv β]
    have hsm n (hn : N α ≤ n) : b α n = b β n := by
      have ht k : tl (b α) (N α + k) = tl (b β) (N α + k) := by
        induction k with
        | zero => simpa using hs
        | succ k ih =>
          have h1 := ts (hR α).1 (N α + k); have h2 := ts (hR β).1 (N α + k)
          rw [hN α _ (by omega), ih] at h1; rw [hN β _ (by omega)] at h2; rw [Nat.add_succ]; linarith only [h1, h2, ih]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [hN α _ hn, hN β _ (by omega), ht k]
    exact Subtype.ext (bu α.2.1 β.2.1 (eventually_atTop.2 ⟨N α, hsm⟩) (hp α) (hp β) (hl α) (hl β))
  refine mem_cocountable.2 (hS.mono fun α hα => ?_)
  obtain ⟨ha, hbad⟩ := Classical.not_imp.1 hα
  have hn : ¬ ∀ b : ℕ → ℕ, (∀ n, 0 < b n) → T (fun n => (a α n : ℝ) / b n) 1 → Irrational (∑' n, (b n : ℝ)⁻¹) := fun hg =>
    hbad ⟨fun n => Nat.floor_pos.2 (one_le_pow₀ ha.le), fun _ _ h => Nat.floor_mono (pow_right_mono₀ ha.le (pow_right_mono₀ (by decide : (1 : ℕ) ≤ 2) h)), fun b hb => by simpa only [one_div] using hg b hb.1 hb.2⟩
  obtain ⟨b, hb⟩ := not_forall.1 hn; obtain ⟨hp, hn⟩ := Classical.not_imp.1 hb; obtain ⟨hl, hr⟩ := Classical.not_imp.1 hn
  exact ⟨ha, b, hp, hl, hr⟩

end
