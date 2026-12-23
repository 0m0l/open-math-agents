import FormalConjectures.ErdosProblems.«263»
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set
open scoped Topology

namespace OMA.E263

private noncomputable def u (α : ℝ) (n : ℕ) : ℝ := (α ^ (2 ^ n : ℕ))⁻¹
private noncomputable def a (α : ℝ) (n : ℕ) : ℕ := ⌊α ^ (2 ^ n : ℕ)⌋₊
private noncomputable def tail (b : ℕ → ℕ) (n : ℕ) : ℝ := ∑' k, (b (n + k) : ℝ)⁻¹

private lemma u_pos {α : ℝ} (hα : 1 < α) (n : ℕ) : 0 < u α n := inv_pos.2 (pow_pos (zero_lt_one.trans hα) _)
private lemma u_succ (α : ℝ) (n : ℕ) : u α (n + 1) = (u α n) ^ 2 := by simp only [u, pow_succ (2 : ℕ) n, pow_mul, inv_pow]
private lemma u_tendsto {α : ℝ} (hα : 1 < α) : Tendsto (u α) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (α ^ (2 ^ n : ℕ))⁻¹) atTop (𝓝 0)
  simpa only [Function.comp_def] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ((tendsto_pow_atTop_atTop_of_one_lt hα).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide)))

private lemma recip_ratio {α : ℝ} {b : ℕ → ℕ} (hα : 1 < α) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto (fun n => (a α n : ℝ) / b n) atTop (𝓝 1)) :
    Tendsto (fun n => (b n : ℝ)⁻¹ / u α n) atTop (𝓝 1) := by
  have hprod n : α ^ (2 ^ n : ℕ) * u α n = 1 := mul_inv_cancel₀ (pow_ne_zero _ (zero_lt_one.trans hα).ne')
  have hfl : Tendsto (fun n => (a α n : ℝ) * u α n) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using tendsto_const_nhds.sub (u_tendsto hα))
      tendsto_const_nhds
      (fun n => by
        have hh := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (α ^ (2 ^ n : ℕ))).le (u_pos hα n).le
        rw [hprod n, add_mul, one_mul] at hh; change 1 ≤ (a α n : ℝ) * u α n + u α n at hh; linarith only [hh])
      (fun n => (mul_le_mul_of_nonneg_right (Nat.floor_le (pow_nonneg (zero_lt_one.trans hα).le _)) (u_pos hα n).le).trans_eq (hprod n))
  refine (by simpa only [div_one, Pi.div_def] using hlim.div hfl one_ne_zero :
    Tendsto (fun n => ((a α n : ℝ) / b n) / ((a α n : ℝ) * u α n)) atTop (𝓝 1)).congr fun n => ?_
  have haN : (a α n : ℝ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.2 (one_le_pow₀ hα.le) : 0 < a α n).ne'
  have hbN : (b n : ℝ) ≠ 0 := by exact_mod_cast (hb n).ne'
  field_simp [(u_pos hα n).ne', haN, hbN]

private lemma base_unique {α β : ℝ} {b c : ℕ → ℕ} (hα : 1 < α) (hβ : 1 < β)
    (hbc : ∀ᶠ n in atTop, b n = c n) (hbpos : ∀ n, 0 < b n) (hcpos : ∀ n, 0 < c n)
    (hb : Tendsto (fun n => (a α n : ℝ) / b n) atTop (𝓝 1))
    (hc : Tendsto (fun n => (a β n : ℝ) / c n) atTop (𝓝 1)) : α = β := by
  have hRat : Tendsto (fun n => ((b n : ℝ)⁻¹ / u α n) / ((c n : ℝ)⁻¹ / u β n)) atTop (𝓝 1) := by
    simpa only [div_one, Pi.div_def] using (recip_ratio hα hbpos hb).div (recip_ratio hβ hcpos hc) one_ne_zero
  have hPow : Tendsto (fun n : ℕ => (α / β) ^ (2 ^ n : ℕ)) atTop (𝓝 1) := hRat.congr' <| by
    filter_upwards [hbc] with n hn
    have hnz : (b n : ℝ) ≠ 0 := by exact_mod_cast (hbpos n).ne'
    rw [← hn, div_div_div_cancel_left' _ _ (inv_ne_zero hnz), div_pow]
    simp only [u, div_eq_mul_inv, inv_inv, mul_comm]
  have hα0 : 0 < α := zero_lt_one.trans hα; have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hn n : 1 ≤ (2 : ℕ) ^ n := one_le_pow₀ (by decide)
  rcases lt_trichotomy α β with hlt | he | hgt
  · have hh : α / β < 1 := (div_lt_one₀ hβ0).2 hlt
    exact (hh.not_ge (le_of_tendsto' hPow fun n => by simpa only [pow_one] using pow_right_anti₀ (div_nonneg hα0.le hβ0.le) hh.le (hn n))).elim
  · exact he
  · have hh : 1 < α / β := (one_lt_div₀ hβ0).2 hgt
    exact (hh.not_ge (ge_of_tendsto' hPow fun n => by simpa only [pow_one] using pow_right_mono₀ hh.le (hn n))).elim

private lemma tail_step {b : ℕ → ℕ} (hs : Summable fun k => (b k : ℝ)⁻¹) (n : ℕ) :
    tail b n = (b n : ℝ)⁻¹ + tail b (n + 1) := by
  have hf : Summable fun k => (b (n + k) : ℝ)⁻¹ := by simpa only [Nat.add_comm n] using (summable_nat_add_iff n).2 hs
  have he := hf.tsum_eq_zero_add
  have ht : (∑' k, (b (n + (k + 1)) : ℝ)⁻¹) = tail b (n + 1) := by unfold tail; congr 1; funext k; rw [← Nat.add_assoc, Nat.add_right_comm n]
  rw [ht] at he; simpa only [tail, Nat.add_zero] using he

private lemma recovery {α : ℝ} {b : ℕ → ℕ} (hα : 1 < α) (hb : ∀ n, 0 < b n)
    (hlim : Tendsto (fun n => (a α n : ℝ) / b n) atTop (𝓝 1)) :
    Summable (fun n => (b n : ℝ)⁻¹) ∧ ∀ᶠ n in atTop, b n = ⌊(tail b n)⁻¹ + (3 / 2 : ℝ)⌋₊ := by
  let x n := (b n : ℝ)⁻¹
  have hv := u_pos hα; have hv0 := u_tendsto hα; have hxv := recip_ratio hα hb hlim
  have hx n : 0 < x n := inv_pos.2 (Nat.cast_pos.2 (hb n))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and <| by
    filter_upwards [hxv.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn; exact ((div_lt_iff₀ (hv n)).1 hn).le)
  have hGeo m (hm : N ≤ m) k : u α (m + k) ≤ u α m * (1 / 2) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, u_succ, pow_two, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hN (m + k) (by omega)).1.le (hv _).le).trans (by gcongr)
  have hxGeo m (hm : N ≤ m) k : x (m + k) ≤ (2 * u α m) * (1 / 2) ^ k :=
    (hN (m + k) (by omega)).2.trans (by rw [mul_assoc]; gcongr; exact hGeo m hm k)
  have hSum : Summable x := (summable_nat_add_iff (f := x) N).1 <| by
    simpa only [Nat.add_comm] using Summable.of_nonneg_of_le (fun k => (hx _).le) (hxGeo N le_rfl) (summable_geometric_two.mul_left _)
  have hSh m : Summable fun k => x (m + k) := by simpa only [Nat.add_comm] using (summable_nat_add_iff (f := x) m).2 hSum
  have hTB m (hm : N ≤ m) : tail b m ≤ 4 * u α m :=
    ((hSh m).tsum_le_tsum (hxGeo m hm) (summable_geometric_two.mul_left _)).trans_eq (by rw [tsum_mul_left, tsum_geometric_two]; ring)
  have hRest : Tendsto (fun n => tail b (n + 2) / (u α n) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (hv0.pow 2))
      (Eventually.of_forall fun n => div_nonneg (tsum_nonneg fun k => (hx _).le) (sq_nonneg _)) <| by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (div_le_iff₀ (pow_pos (hv n) 2)).2 ((hTB (n + 2) (by omega)).trans_eq (by rw [show n + 2 = n + 1 + 1 by omega, u_succ, u_succ]; ring))
  have hLead : Tendsto (fun n => x (n + 1) / (u α n) ^ 2) atTop (𝓝 1) := by
    simpa only [u_succ] using (tendsto_add_atTop_iff_nat (f := fun n => x n / u α n) 1).2 hxv
  have hT : Tendsto (fun n => tail b (n + 1) / (u α n) ^ 2) atTop (𝓝 1) :=
    Tendsto.congr (fun n => by rw [tail_step hSum (n + 1), add_div]) (by simpa only [add_zero] using hLead.add hRest)
  have hpos n : 0 < tail b n := by rw [tail_step hSum]; exact add_pos_of_pos_of_nonneg (hx n) (tsum_nonneg fun k => (hx _).le)
  have hx0 : Tendsto x atTop (𝓝 0) :=
    Tendsto.congr (fun n => div_mul_cancel₀ (x n) (hv n).ne') (by simpa only [Pi.mul_def, mul_zero] using hxv.mul hv0)
  have hL : Tendsto (fun n => tail b (n + 1) / (x n) ^ 2) atTop (𝓝 1) :=
    Tendsto.congr (fun n => by change (tail b (n + 1) / (u α n) ^ 2) / ((x n / u α n) ^ 2) = _; field_simp [(hx n).ne', (hv n).ne'])
      (by simpa only [Pi.div_def, one_pow, div_one] using hT.div (hxv.pow 2) (by norm_num))
  have hDen : Tendsto (fun n => tail b n / x n) atTop (𝓝 1) :=
    Tendsto.congr (fun n => by
      change 1 + tail b (n + 1) / (x n) ^ 2 * x n = tail b n / x n
      rw [show tail b n = x n + tail b (n + 1) from tail_step hSum n]; field_simp [(hx n).ne'])
      (by simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hL.mul hx0))
  have hDiff : Tendsto (fun n => (b n : ℝ) - (tail b n)⁻¹) atTop (𝓝 1) := by
    have ht : Tendsto (fun n => (tail b (n + 1) / (x n) ^ 2) / (tail b n / x n)) atTop (𝓝 1) := by
      simpa only [Pi.div_def, div_one] using hL.div hDen one_ne_zero
    refine ht.congr fun n => ?_
    rw [show (b n : ℝ) = (x n)⁻¹ by simp [x]]
    field_simp [(hx n).ne', (hpos n).ne']; linarith only [tail_step hSum n]
  refine ⟨hSum, ?_⟩
  filter_upwards [hDiff.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hDiff.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))] with n hl hh
  have hi : 0 < (tail b n)⁻¹ := inv_pos.2 (hpos n)
  exact ((Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩).symm

end OMA.E263

open Filter Set OMA.E263 in
theorem OMA.solution : type_of% @Erdos263.erdos_263.variants.doubly_exponential_all_but_countable := by
  classical
  let S := {α : ℝ | 1 < α ∧ ∃ b : ℕ → ℕ, (∀ n, 0 < b n) ∧ Tendsto (fun n => (a α n : ℝ) / b n) atTop (𝓝 1) ∧ ¬ Irrational (∑' n, (b n : ℝ)⁻¹)}
  have hS : S.Countable := by
    choose b hpos hlim hrat using fun α : S => α.2.2
    have hRec (α : S) := recovery α.2.1 (hpos α) (hlim α)
    choose N hN using fun α : S => eventually_atTop.1 (hRec α).2
    have hRat (α : S) : ∃ q : ℚ, tail (b α) (N α) = q := by
      obtain ⟨q, hq⟩ := exists_rat_of_not_irrational (hrat α)
      refine ⟨q - ∑ k ∈ Finset.range (N α), (b α k : ℚ)⁻¹, ?_⟩
      have hs' : (∑ k ∈ Finset.range (N α), (b α k : ℝ)⁻¹) + tail (b α) (N α) = q := by
        rw [← hq]; simpa only [tail, Nat.add_comm (N α)] using (hRec α).1.sum_add_tsum_nat_add (N α)
      push_cast; linarith only [hs']
    choose r hr using hRat
    refine Set.countable_coe_iff.1 (Function.Injective.countable (f := fun α : S => (N α, r α)) fun α β he => ?_)
    have hidx : N α = N β := congrArg Prod.fst he
    have hval : r α = r β := congrArg Prod.snd he
    have hseed : tail (b α) (N α) = tail (b β) (N α) := by rw [hr α, hval, hidx, hr β]
    have hsame : ∀ n ≥ N α, b α n = b β n := by
      have ht k : tail (b α) (N α + k) = tail (b β) (N α + k) := by
        induction k with
        | zero => simpa using hseed
        | succ k ih =>
          have h1 := tail_step (hRec α).1 (N α + k); have h2 := tail_step (hRec β).1 (N α + k)
          rw [hN α _ (by omega), ih] at h1; rw [hN β _ (by omega)] at h2; rw [Nat.add_succ]; linarith only [h1, h2, ih]
      intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [hN α _ hn, hN β _ (by omega), ht k]
    exact Subtype.ext (base_unique α.2.1 β.2.1 (eventually_atTop.2 ⟨N α, hsame⟩) (hpos α) (hpos β) (hlim α) (hlim β))
  refine Filter.mem_cocountable.2 (hS.mono fun α hα => ?_)
  obtain ⟨ha, hbad⟩ := Classical.not_imp.1 hα
  have hn : ¬ ∀ b : ℕ → ℕ, (∀ n, 0 < b n) → Tendsto (fun n => (a α n : ℝ) / b n) atTop (𝓝 1) → Irrational (∑' n, (b n : ℝ)⁻¹) := fun hg =>
    hbad ⟨fun n => Nat.floor_pos.2 (one_le_pow₀ ha.le),
      fun _ _ h => Nat.floor_mono (pow_right_mono₀ ha.le (pow_right_mono₀ (by decide : (1 : ℕ) ≤ 2) h)),
      fun b hb => by simpa only [one_div] using hg b hb.1 hb.2⟩
  obtain ⟨b, hb⟩ := not_forall.1 hn; obtain ⟨hpos, hn⟩ := Classical.not_imp.1 hb; obtain ⟨hlim, hrat⟩ := Classical.not_imp.1 hn
  exact ⟨ha, b, hpos, hlim, hrat⟩
