import OMAStatements.S_mo_53067

open OMA.S_mo_53067
open Filter Topology

namespace OMA.P_mo_53067

noncomputable def term (s : ℝ) (i : ℕ) : ℝ :=
  1 / ((i : ℝ) + 1) - 1 / (s + ((i : ℝ) + 1))

noncomputable def F (s : ℝ) : ℝ := ∑' i, term s i

lemma term_nonneg {s : ℝ} (hs : 0 ≤ s) (i : ℕ) : 0 ≤ term s i := by
  unfold term
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma term_summable {s : ℝ} (hs : 0 ≤ s) : Summable (term s) := by
  have h : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)^2) 1).2
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  refine Summable.of_nonneg_of_le (term_nonneg hs) (fun i => ?_) (h.mul_left s)
  have hp : 0 < (i : ℝ) + 1 := by positivity
  have hq : 0 < s + ((i : ℝ) + 1) := by positivity
  calc
    term s i = s / (((i : ℝ) + 1) * (s + ((i : ℝ) + 1))) := by
      unfold term
      field_simp
      ring
    _ ≤ s / ((i : ℝ) + 1)^2 := by
      apply div_le_div_of_nonneg_left hs (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by linarith) hp.le
    _ = s * (1 / ((i : ℝ) + 1)^2) := by ring

lemma F_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : F s ≤ F t := by
  unfold F
  apply Summable.tsum_le_tsum _ (term_summable hs) (term_summable (hs.trans hst))
  intro i
  unfold term
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma harmonic_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  simp [harmonic, Rat.cast_sum, one_div]

lemma F_nat (n : ℕ) : F n = harmonic n := by
  have hs := (term_summable (s := (n : ℝ)) (by positivity)).tendsto_sum_tsum_nat
  let a : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hid (k : ℕ) :
      (∑ i ∈ Finset.range k, term n i) = harmonic n - ∑ i ∈ Finset.range n, a (k + i) := by
    have h1 := Finset.sum_range_add a n k
    have h2 := Finset.sum_range_add a k n
    rw [add_comm k n] at h2
    rw [harmonic_real]
    simp only [term, Finset.sum_sub_distrib]
    change (∑ i ∈ Finset.range k, a i) -
      (∑ i ∈ Finset.range k, 1 / ((n : ℝ) + ((i : ℝ) + 1))) =
      (∑ i ∈ Finset.range n, a i) - ∑ i ∈ Finset.range n, a (k + i)
    have he : (∑ i ∈ Finset.range k, 1 / ((n : ℝ) + ((i : ℝ) + 1))) =
        ∑ i ∈ Finset.range k, a (n + i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [a, Nat.cast_add, add_assoc]
    rw [he]
    linarith
  have hzero (i : ℕ) : Tendsto (fun k : ℕ => a (k + i)) atTop (𝓝 0) := by
    have htop : Tendsto (fun k : ℕ => (k : ℝ) + (i + 1 : ℕ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hh := htop.inv_tendsto_atTop
    change Tendsto (fun k : ℕ => ((k : ℝ) + (↑(i + 1) : ℝ))⁻¹) atTop (𝓝 0) at hh
    simpa [a, one_div, Nat.cast_add, add_assoc] using hh
  have hh : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range n, a (k + i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.range n) (fun i _ => hzero i)
  have hl : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, term n i) atTop (𝓝 (harmonic n : ℝ)) := by
    simpa only [hid, sub_zero] using tendsto_const_nhds.sub hh (a := (harmonic n : ℝ))
  exact tendsto_nhds_unique hs hl

lemma F_bounds {s : ℝ} (hs : 1 ≤ s) : Real.log s ≤ F s ∧ F s ≤ Real.log s + 2 := by
  let n := ⌊s⌋₊
  have hsn : (n : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hns : s ≤ (n : ℝ) + 1 := by
    exact (Nat.lt_floor_add_one s).le
  have h1 := F_mono (s := (n : ℝ)) (by positivity) hsn
  have h2 := F_mono (s := s) (by linarith) hns
  rw [F_nat] at h1
  change F s ≤ F ((n : ℝ) + 1) at h2
  rw [← Nat.cast_one, ← Nat.cast_add, F_nat, harmonic_succ, Rat.cast_add] at h2
  have h3 : (harmonic n : ℝ) ≤ 1 + Real.log s := harmonic_floor_le_one_add_log s hs
  simp only [Rat.cast_inv, Rat.cast_natCast] at h2
  have h4 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    simp
  exact ⟨(log_le_harmonic_floor s (by linarith)).trans h1, by linarith⟩

lemma F_limit : Tendsto (fun s : ℝ => F s / Real.log s) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun s : ℝ => (F s - Real.log s) / Real.log s) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (b := 0) (B := 2)
      ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => sub_nonneg.mpr (F_bounds hs).1)
      ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => by linarith [(F_bounds hs).2])
      Real.tendsto_log_atTop
  have hh := hdiff.add (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  have hn := (Real.log_pos hs).ne'
  field_simp
  ring

end OMA.P_mo_53067

open OMA.P_mo_53067

theorem OMA.solution : type_of% @OMA.S_mo_53067.main := by
  intro c hc
  refine ⟨fun i => (i : ℝ) + 1, fun _ => c, ?_, fun i => by positivity, fun _ => hc, ?_, ?_⟩
  · intro i j hij
    change (i : ℝ) + 1 < (j : ℝ) + 1
    have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  · intro s hs
    exact ((term_summable hs.le).mul_left (-c)).congr (fun i => by
      unfold term
      ring)
  · have hh := F_limit.const_mul (-c)
    simp only [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards with s
    have he : (∑' i : ℕ, c * (1 / (s + ((i : ℝ) + 1)) - 1 / ((i : ℝ) + 1))) =
        ∑' i, (-c) * term s i := by
      congr 1
      ext i
      unfold term
      ring
    rw [he, tsum_mul_left]
    unfold F
    ring
