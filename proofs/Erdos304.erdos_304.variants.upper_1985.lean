import FormalConjectures.ErdosProblems.«304»

open Filter Finset Real
open scoped Asymptotics

private noncomputable def wt (i : ℕ) : ℝ := log (1 + ((2 : ℝ) ^ i)⁻¹)
private def den (k : ℕ) : ℕ := 2 ^ (4 * k ^ 2) * ∏ i ∈ Icc 1 k, (2 ^ i + 1)
private noncomputable def sc (x : ℝ) : ℝ := log x / log 2
private noncomputable def prec (x : ℝ) : ℕ := ⌊√(sc x / 4)⌋₊
private noncomputable def pot (L t : ℝ) : ℝ := if t ≤ L / 2 then √(t + 1) else 1 + 2 * √(L / 2 + 1) - √(L - t + 1)

private lemma log2_pos : 0 < log (2 : ℝ) := log_pos (by norm_num)
private lemma den_pos (k : ℕ) : 0 < den k := by unfold den; positivity
private lemma sc_nn {x : ℝ} (hx : 1 ≤ x) : 0 ≤ sc x := div_nonneg (log_nonneg hx) log2_pos.le
private lemma sc_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : sc x ≤ sc y := div_le_div_of_nonneg_right (log_le_log hx hxy) log2_pos.le
private lemma sc_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sc (x / y) = sc x - sc y := by simp [sc, log_div hx hy, sub_div]
private lemma sc_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sc (x * y) = sc x + sc y := by simp [sc, log_mul hx hy, add_div]

private lemma wt_dbl (i : ℕ) : wt i ≤ 2 * wt (i + 1) := by
  have h : 1 + ((2 : ℝ) ^ i)⁻¹ ≤ (1 + ((2 : ℝ) ^ (i + 1))⁻¹) ^ 2 := by
    rw [pow_succ (2 : ℝ) i, mul_inv]; norm_num; nlinarith [sq_nonneg (((2 : ℝ) ^ i)⁻¹)]
  simpa [wt, log_pow] using (log_le_log_iff (by positivity) (by positivity)).2 h

private lemma icc_succ (j : ℕ) : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by ext i; simp only [mem_insert, mem_Icc]; omega

private lemma log2_le_tot {j : ℕ} (hj : 0 < j) : log 2 ≤ (∑ i ∈ Icc 1 j, wt i) + wt j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [icc_succ, sum_insert (by simp)]
    rcases eq_or_ne j 0 with rfl | hne
    · have h := (log_le_log_iff (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < (3 / 2) ^ 2)).2 (by norm_num)
      simpa [wt, two_mul, log_pow, show 1 + (2 : ℝ)⁻¹ = 3 / 2 by norm_num] using h
    · linarith [ih (by omega), wt_dbl j]

private lemma sub_approx {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 ≤ x) (hmax : x ≤ ∑ i ∈ Icc 1 j, wt i) :
    ∃ A ⊆ Icc 1 j, ∑ i ∈ A, wt i ≤ x ∧ x - ∑ i ∈ A, wt i ≤ wt j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [icc_succ, sum_insert (by simp)] at hmax
    by_cases hl : x ≤ ∑ i ∈ Icc 1 j, wt i
    · by_cases hz : 0 < j
      · obtain ⟨A, hA, hlo, hgap⟩ := ih hz hl
        have hAs : A ⊆ Icc 1 (j + 1) := (icc_succ j).symm ▸ hA.trans (subset_insert _ _)
        by_cases ha : wt (j + 1) ≤ x - ∑ i ∈ A, wt i
        · have hn : j + 1 ∉ A := fun h => by simpa using hA h
          refine ⟨insert (j + 1) A, insert_subset (by simp) hAs, ?_⟩
          rw [sum_insert hn]; constructor <;> linarith [wt_dbl j]
        · exact ⟨A, hAs, hlo, by linarith⟩
      · obtain rfl : j = 0 := by omega
        simp at hl; refine ⟨∅, empty_subset _, by simpa using hx, ?_⟩
        have hwt1 : 0 < wt 1 := log_pos (by norm_num)
        simp; linarith
    · exact ⟨Icc 1 j, (icc_succ j).symm ▸ subset_insert _ _, le_of_not_ge hl, by linarith⟩

private lemma adj_log {E : ℕ} {J : Finset ℕ} (hE : ∑ i ∈ J, i ≤ E) :
    log ((2 ^ (E - ∑ i ∈ J, i) * ∏ i ∈ J, (2 ^ i + 1) : ℕ) : ℝ) = E * log 2 + ∑ i ∈ J, wt i := by
  have h1 (i : ℕ) : log ((2 : ℝ) ^ i + 1) = i * log 2 + wt i := by
    rw [wt, ← log_pow, ← log_mul (by positivity) (by positivity)]; congr 1; rw [mul_add, mul_one, mul_inv_cancel₀ (by positivity)]
  push_cast; rw [log_mul (by positivity) (by positivity), log_pow, log_prod fun _ _ => by positivity]
  simp_rw [h1]; rw [sum_add_distrib, ← sum_mul, Nat.cast_sub hE, Nat.cast_sum]; ring

private lemma sc_upper {k : ℕ} (hk : 0 < k) : sc (den k) ≤ 6 * (k : ℝ) ^ 2 := by
  have hsum : ∑ i ∈ Icc 1 k, (i + 1) ≤ 2 * k ^ 2 :=
    (sum_le_sum fun i hi => by have := (mem_Icc.1 hi).2; omega : _ ≤ ∑ _ ∈ Icc 1 k, (k + 1)).trans
      (by simp [Nat.card_Icc]; nlinarith)
  have hup : den k ≤ 2 ^ (6 * k ^ 2) := calc
    den k ≤ 2 ^ (4 * k ^ 2) * ∏ i ∈ Icc 1 k, (2 : ℕ) ^ (i + 1) :=
      Nat.mul_le_mul_left _ (prod_le_prod' fun i _ => by
        rw [pow_succ]; have : 0 < (2 : ℕ) ^ i := by positivity
        omega)
    _ = 2 ^ (4 * k ^ 2 + ∑ i ∈ Icc 1 k, (i + 1)) := by rw [pow_add, ← prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine (div_le_iff₀ log2_pos).2 ?_
  have h := (log_le_log_iff (by exact_mod_cast den_pos k : (0 : ℝ) < den k) (by positivity)).2 (by exact_mod_cast hup : (den k : ℝ) ≤ 2 ^ (6 * k ^ 2))
  simpa [log_pow] using h

private lemma log_bracket {k j E : ℕ} {x : ℝ} (hj : 0 < j) (hjk : j ≤ k) (he : j ^ 2 ≤ E) (hek : E + 1 ≤ 4 * k ^ 2)
    (hlo : E * log 2 ≤ log x) (hhi : log x ≤ (E + 1 : ℝ) * log 2) :
    ∃ l u : ℕ, l ∣ den k ∧ u ∣ den k ∧ 0 < l ∧ 0 < u ∧
      log l ≤ log x ∧ log x ≤ log u ∧ log x - log l ≤ wt j ∧ log u - log x ≤ wt j := by
  classical
  let t := log x - E * log 2; let T := ∑ i ∈ Icc 1 j, wt i
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hT : log 2 ≤ T + wt j := log2_le_tot hj
  have adj_rng {J : Finset ℕ} (hJ : J ⊆ Icc 1 j) : ∑ i ∈ J, i ≤ E := by
    have hcard : J.card ≤ j := (card_le_card hJ).trans (by simp [Nat.card_Icc])
    exact ((sum_le_sum fun i hi => (mem_Icc.1 (hJ hi)).2 : _ ≤ ∑ _ ∈ J, j).trans_eq (by simp)).trans
      ((Nat.mul_le_mul_right j hcard).trans (by simpa [pow_two] using he))
  have adj_dvd {J : Finset ℕ} (hJ : J ⊆ Icc 1 j) : 2 ^ (E - ∑ i ∈ J, i) * ∏ i ∈ J, (2 ^ i + 1) ∣ den k :=
    Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (prod_dvd_prod_of_subset _ _ _ (hJ.trans (Icc_subset_Icc_right hjk)))
  obtain ⟨A, hA, hAlo, hAhi⟩ : ∃ A ⊆ Icc 1 j, ∑ i ∈ A, wt i ≤ t ∧ t - ∑ i ∈ A, wt i ≤ wt j :=
    if h : t ≤ T then sub_approx hj ht h else ⟨Icc 1 j, Subset.rfl, by dsimp [T] at h; linarith, by change t - T ≤ _; linarith⟩
  let l : ℕ := 2 ^ (E - ∑ i ∈ A, i) * ∏ i ∈ A, (2 ^ i + 1)
  have hllog : log l = E * log 2 + ∑ i ∈ A, wt i := adj_log (adj_rng hA)
  have hl : log l ≤ log x := by dsimp [t] at hAlo; linarith
  have hlg : log x - log l ≤ wt j := by dsimp [t] at hAhi; linarith
  by_cases h : t ≤ T
  · obtain ⟨B, hB, hBlo, hBhi⟩ := sub_approx hj (by linarith) (show T - t ≤ T by linarith)
    let C := Icc 1 j \ B; let u : ℕ := 2 ^ (E - ∑ i ∈ C, i) * ∏ i ∈ C, (2 ^ i + 1)
    have hulog : log u = E * log 2 + (T - ∑ i ∈ B, wt i) := by
      have hcs : ∑ i ∈ C, wt i = T - ∑ i ∈ B, wt i := eq_sub_iff_add_eq.2 (sum_sdiff hB)
      rw [adj_log (adj_rng sdiff_subset), hcs]
    refine ⟨l, u, adj_dvd hA, adj_dvd sdiff_subset, by unfold l; positivity, by unfold u; positivity, hl, ?_, hlg, ?_⟩ <;>
      dsimp [t] at hBlo hBhi <;> linarith
  · let u : ℕ := 2 ^ (E + 1)
    have hulog : log u = ((E : ℝ) + 1) * log 2 := by simp [u, log_pow]
    exact ⟨l, u, adj_dvd hA, (pow_dvd_pow _ hek).trans (dvd_mul_right _ _), by unfold l; positivity, by unfold u; positivity,
      hl, hulog ▸ hhi, hlg, by dsimp [t] at h; linarith⟩

private lemma val_bracket {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) (hmid : sc x ≤ 3 * (k : ℝ) ^ 2) :
    ∃ l u : ℕ, l ∣ den k ∧ u ∣ den k ∧ 0 < l ∧ 0 < u ∧ (l : ℝ) ≤ x ∧ x ≤ u ∧ x < 2 * l ∧ (u : ℝ) < 2 * x ∧
      x ≤ l * (1 + ((2 : ℝ) ^ prec x)⁻¹) ∧ (u : ℝ) ≤ x * (1 + ((2 : ℝ) ^ prec x)⁻¹) := by
  let E := ⌊sc x⌋₊; let j := prec x; have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ sc x := sc_nn hx
  have hf : (j : ℝ) ≤ √(sc x / 4) := Nat.floor_le (sqrt_nonneg _)
  have hjE : j ^ 2 ≤ E := Nat.le_floor (by
    exact_mod_cast (show (j : ℝ) ^ 2 ≤ sc x by
      linarith [(sq_le_sq₀ (Nat.cast_nonneg j) (sqrt_nonneg _)).2 hf, sq_sqrt (show 0 ≤ sc x / 4 by positivity)]))
  have hjk : j ≤ k := by exact_mod_cast (hf.trans (sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩) : (j : ℝ) ≤ k)
  have hEk : E + 1 ≤ 4 * k ^ 2 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact_mod_cast (show (E : ℝ) + 1 ≤ 4 * (k : ℝ) ^ 2 by nlinarith [Nat.floor_le hs0, sq_nonneg ((k : ℝ) - 1)])
  have hlo : E * log 2 ≤ log x := (le_div_iff₀ log2_pos).1 (Nat.floor_le hs0)
  have hhi : log x < ((E : ℝ) + 1) * log 2 := (div_lt_iff₀ log2_pos).1 (Nat.lt_floor_add_one _)
  by_cases hj : 0 < j
  · obtain ⟨l, u, hld, hud, hl0, hu0, hl, hu, hgl, hgu⟩ := log_bracket hj hjk hjE hEk hlo hhi.le
    have hl0' : 0 < (l : ℝ) := by positivity
    have hu0' : 0 < (u : ℝ) := by positivity
    let a := 1 + ((2 : ℝ) ^ j)⁻¹; have ha0 : 0 < a := by dsimp [a]; positivity
    have ha : a < 2 := by linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : j ≠ 0))]
    have hlm : x ≤ l * a := (log_le_log_iff hx0 (mul_pos hl0' ha0)).1 (by rw [log_mul hl0'.ne' ha0.ne']; change log x - log l ≤ log a at hgl; linarith)
    have hum : (u : ℝ) ≤ x * a := (log_le_log_iff hu0' (mul_pos hx0 ha0)).1 (by rw [log_mul hx0.ne' ha0.ne']; change log u - log x ≤ log a at hgu; linarith)
    exact ⟨l, u, hld, hud, hl0, hu0, (log_le_log_iff hl0' hx0).1 hl, (log_le_log_iff hx0 hu0').1 hu,
      hlm.trans_lt (by linarith [mul_lt_mul_of_pos_left ha hl0']), hum.trans_lt (by linarith [mul_lt_mul_of_pos_left ha hx0]), hlm, hum⟩
  · have hj0 : prec x = 0 := by change j = 0; omega
    let l : ℕ := 2 ^ E; let u : ℕ := 2 ^ (E + 1)
    have hld : l ∣ den k := (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
    have hud : u ∣ den k := (pow_dvd_pow _ hEk).trans (dvd_mul_right _ _)
    have hl0' : 0 < (l : ℝ) := by dsimp [l]; positivity
    have hu0' : 0 < (u : ℝ) := by dsimp [u]; positivity
    have hl : (l : ℝ) ≤ x := (log_le_log_iff hl0' hx0).1 (by simpa [l, log_pow] using hlo)
    have hu : x < u := (log_lt_log_iff hx0 hu0').1 (by simpa [u, log_pow] using hhi)
    have heq : (u : ℝ) = 2 * l := by simp [l, u, pow_succ, mul_comm]
    rw [hj0, pow_zero, inv_one, show (1 : ℝ) + 1 = 2 by norm_num]
    rcases eq_or_lt_of_le hl with he | he
    · exact ⟨l, l, hld, hld, by exact_mod_cast hl0', by exact_mod_cast hl0', hl, he.ge, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨l, u, hld, hud, by exact_mod_cast hl0', by exact_mod_cast hu0', hl, hu.le, by linarith, by linarith, by linarith, by linarith⟩

private lemma min_mid {k y : ℕ} (hk : 0 < k) (hy : 0 < y) (hyM : y ≤ den k) :
    let x := min (y : ℝ) ((den k : ℝ) / y)
    1 ≤ x ∧ sc x = min (sc y) (sc (den k) - sc y) ∧ sc x ≤ 3 * (k : ℝ) ^ 2 := by
  have hy' : 1 ≤ (y : ℝ) := by exact_mod_cast hy
  have hp : 0 < (y : ℝ) := by positivity
  have hm : 0 < (den k : ℝ) := by exact_mod_cast den_pos k
  have h1 : 1 ≤ min (y : ℝ) ((den k : ℝ) / y) := le_min hy' ((le_div_iff₀ hp).2 (by simpa using (by exact_mod_cast hyM : (y : ℝ) ≤ den k)))
  refine ⟨h1, ?_, ?_⟩
  · rcases le_total (y : ℝ) ((den k : ℝ) / y) with h | h
    · rw [min_eq_left h, min_eq_left (sc_div hm.ne' hp.ne' ▸ sc_le hp h)]
    · rw [min_eq_right h, sc_div hm.ne' hp.ne', min_eq_right ((sc_div hm.ne' hp.ne') ▸ sc_le (by positivity) h)]
  · have h1' := sc_le (by linarith) (min_le_left (y : ℝ) ((den k : ℝ) / y))
    have h2' := sc_le (by linarith) (min_le_right (y : ℝ) ((den k : ℝ) / y))
    rw [sc_div hm.ne' hp.ne'] at h2'; linarith [sc_upper hk]

private lemma sub_div_step {k y : ℕ} (hk : 0 < k) (hy : 0 < y) (hyM : y ≤ den k) :
    ∃ d ∈ (den k).divisors, d ≤ y ∧ y - d < d ∧
      ∀ (_ : 0 < y - d), max (1 : ℝ) (prec (min (y : ℝ) ((den k : ℝ) / y)) : ℝ) ≤ sc y - sc (y - d : ℕ) := by
  let x := min (y : ℝ) ((den k : ℝ) / y); obtain ⟨hx, -, hmid⟩ := min_mid hk hy hyM
  obtain ⟨l, u, hld, hud, hl0, hu0, hl, hu, hlo, hhi, hls, hus⟩ := val_bracket hk hx hmid
  let e := 1 + ((2 : ℝ) ^ prec x)⁻¹; have hp : 0 < (y : ℝ) := by positivity
  have hm : 0 < (den k : ℝ) := by exact_mod_cast den_pos k
  obtain ⟨d, hd0, hdiv, hd, hhalf, hquant⟩ : ∃ d : ℕ, 0 < d ∧ d ∣ den k ∧ (d : ℝ) ≤ y ∧ (y : ℝ) < 2 * d ∧ (y : ℝ) ≤ d * e := by
    rcases le_total (y : ℝ) ((den k : ℝ) / y) with h | h
    · have he : x = y := min_eq_left h; exact ⟨l, hl0, hld, he ▸ hl, he ▸ hlo, he ▸ hls⟩
    · have he : x = (den k : ℝ) / y := min_eq_right h; let d := den k / u; have hdu : d * u = den k := Nat.div_mul_cancel hud
      have hd0 : 0 < d := by by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, zero_mul] at hdu; exact (den_pos k).ne' hdu.symm
      have hdiv : (d : ℝ) * u = den k := by exact_mod_cast hdu
      have hu0' : 0 < (u : ℝ) := by positivity
      have hhi' : (u : ℝ) < 2 * ((den k : ℝ) / y) := he ▸ hhi
      have hus' : (u : ℝ) ≤ ((den k : ℝ) / y) * e := he ▸ hus
      refine ⟨d, hd0, ⟨u, hdu.symm⟩,
        le_of_mul_le_mul_right (by rw [hdiv, mul_comm]; exact (div_le_iff₀ hp).1 (he ▸ hu)) hu0',
        lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hhi' hp).trans_eq (by rw [← hdiv]; field_simp)) hu0'.le,
        le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hus' hp.le).trans_eq (by rw [← hdiv]; field_simp)) hu0'⟩
  have hd' : d ≤ y := by exact_mod_cast hd
  let r := y - d; have hsub : (r : ℝ) = y - d := Nat.cast_sub hd'
  refine ⟨d, Nat.mem_divisors.2 ⟨hdiv, (den_pos k).ne'⟩, hd', by exact_mod_cast (show (r : ℝ) < d by linarith), fun hr => ?_⟩
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  refine max_le ?_ ?_
  · have h := sc_le (mul_pos hr0 (by norm_num : (0 : ℝ) < 2)) (by linarith : (r : ℝ) * 2 ≤ y)
    rw [sc_mul hr0.ne' (by norm_num), show sc 2 = 1 from div_self log2_pos.ne'] at h; linarith
  · let P := (2 : ℝ) ^ prec x; have hP : 0 < P := by dsimp [P]; positivity
    have h' : (r : ℝ) * P ≤ d := (le_div_iff₀ hP).1 (by rw [div_eq_mul_inv]; change (y : ℝ) ≤ d * (1 + P⁻¹) at hquant; linarith)
    have h := sc_le (mul_pos hr0 hP) (h'.trans hd)
    rw [sc_mul hr0.ne' hP.ne', show sc P = prec x by unfold sc P; rw [log_pow, mul_div_cancel_right₀ _ log2_pos.ne']] at h; linarith

private lemma pot_bds {L t : ℝ} (ht : 0 ≤ t) : 1 ≤ pot L t ∧ pot L t ≤ 1 + 2 * √(L / 2 + 1) := by
  unfold pot; split_ifs with h
  · exact ⟨(le_sqrt (by norm_num) (by positivity)).2 (by nlinarith), by linarith [sqrt_le_sqrt (show t + 1 ≤ L / 2 + 1 by linarith), sqrt_nonneg (L / 2 + 1)]⟩
  · exact ⟨by linarith [sqrt_le_sqrt (show L - t + 1 ≤ L / 2 + 1 by linarith), sqrt_nonneg (L / 2 + 1)], by linarith [sqrt_nonneg (L - t + 1)]⟩

private lemma pot_drop {L s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) (hg : √(min t (L - t) + 1) / 5 ≤ t - s) :
    1 / 12 ≤ pot L t - pot L s := by
  unfold pot; by_cases h : t ≤ L / 2
  · rw [if_pos h, if_pos (hst.trans h), min_eq_left (by linarith)] at *
    have hT : (1 : ℝ) ≤ √(t + 1) := (le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
    have hz : √(s + 1) ≤ √(t + 1) - 1 / 12 := sqrt_le_iff.2 ⟨by linarith, by nlinarith only [sq_sqrt (show 0 ≤ t + 1 by linarith), hT, hg]⟩
    linarith
  · rw [if_neg h]; by_cases h' : s ≤ L / 2
    · rw [if_pos h']; linarith [sqrt_le_sqrt (show L - t + 1 ≤ L / 2 + 1 by linarith), sqrt_le_sqrt (show s + 1 ≤ L / 2 + 1 by linarith)]
    · rw [if_neg h', min_eq_right (by linarith)] at *
      have hU : (1 : ℝ) ≤ √(L - t + 1) := (le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
      have hz := (le_sqrt (show 0 ≤ √(L - t + 1) + 1 / 12 by linarith) (show 0 ≤ L - s + 1 by linarith)).2
        (by nlinarith only [sq_sqrt (show 0 ≤ L - t + 1 by linarith), hU, hg])
      linarith

private lemma short_div_exp {k : ℕ} (hk : 0 < k) {y : ℕ} (hyM : y ≤ den k) :
    ∃ S : Finset ℕ, S ⊆ (den k).divisors ∧ S.sum id = y ∧ S.card ≤ 60 * k := by
  let L := sc (den k)
  suffices hb : ∀ y ≤ den k, 0 < y → ∃ S ⊆ (den k).divisors, S.sum id = y ∧ (S.card : ℝ) ≤ 12 * pot L (sc y) by
    rcases eq_or_ne y 0 with rfl | hne
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    obtain ⟨S, hS, hSy, hcard⟩ := hb y hyM (by omega)
    have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hroot : √(L / 2 + 1) ≤ 2 * k := sqrt_le_iff.2 ⟨by positivity, by nlinarith [sc_upper hk, sq_nonneg ((k : ℝ) - 1)]⟩
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    exact ⟨S, hS, hSy, by exact_mod_cast (show (S.card : ℝ) ≤ 60 * k by linarith [(pot_bds (L := L) (sc_nn hy1)).2])⟩
  intro y; induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hyM hy
    let x := min (y : ℝ) ((den k : ℝ) / y)
    obtain ⟨d, hd, hdy, hhalf, hgap⟩ := sub_div_step hk hy hyM
    let r := y - d; have hdp : 0 < d := Nat.pos_of_mem_divisors hd
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
    have hyL : sc y ≤ L := sc_le (by positivity) (by exact_mod_cast hyM)
    by_cases hr : 0 < r
    · obtain ⟨S, hS, hSy, hcard⟩ := ih r (by dsimp [r]; omega) ((by dsimp [r]; omega : r ≤ y).trans hyM) hr
      have hnot : d ∉ S := fun h => by
        have h1 : d ≤ S.sum id := single_le_sum (f := id) (fun i _ => Nat.zero_le i) h
        dsimp [r] at hSy; omega
      obtain ⟨hX, hxsc, -⟩ := min_mid hk hy hyM
      have hpg : √(sc x + 1) / 5 ≤ max (1 : ℝ) (prec x : ℝ) := by
        let w := sc x; let g := max (1 : ℝ) (prec x : ℝ); have hw : 0 ≤ w := sc_nn hX
        have h4 : √w ≤ 4 * g := by
          have := sqrt_div hw (4 : ℝ); rw [show √(4 : ℝ) = 2 by norm_num] at this
          have hf : √(w / 4) < (prec x : ℝ) + 1 := Nat.lt_floor_add_one _
          linarith [le_max_left (1 : ℝ) (prec x : ℝ), le_max_right (1 : ℝ) (prec x : ℝ)]
        have hsum : √(w + 1) ≤ √w + 1 := sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_sqrt hw, sqrt_nonneg w]⟩
        linarith [le_max_left (1 : ℝ) (prec x : ℝ)]
      have hg : √(min (sc y) (L - sc y) + 1) / 5 ≤ sc y - sc r := hxsc ▸ hpg.trans (hgap hr)
      have hdif := pot_drop (sc_nn (by exact_mod_cast hr)) (sc_le (by positivity) (by exact_mod_cast (by dsimp [r]; omega : r ≤ y))) hyL hg
      refine ⟨insert d S, insert_subset hd hS, by rw [sum_insert hnot, hSy]; dsimp [r]; omega, ?_⟩
      rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]; linarith
    · refine ⟨{d}, singleton_subset_iff.2 hd, by simp [show d = y by dsimp [r] at hr; omega], ?_⟩
      simp only [card_singleton, Nat.cast_one]; linarith [(pot_bds (L := L) (sc_nn hy1)).1]

private lemma unit_exp {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d ∧ d ∣ M) :
    ∑ n ∈ S.image (M / ·), (n : ℚ)⁻¹ = ((S.sum id : ℕ) : ℚ) / M := by
  have hinj : (S : Set ℕ).InjOn (M / ·) := fun a ha b hb he => by
    have h1 := Nat.div_mul_cancel (hS a (mem_coe.1 ha)).2; have h2 := Nat.div_mul_cancel (hS b (mem_coe.1 hb)).2
    have hp : 0 < M / a := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, zero_mul] at h1; omega
    change M / a = M / b at he
    exact Nat.eq_of_mul_eq_mul_left hp (by rw [h1, he, h2])
  have hc d (hd : d ∈ S) : ((M / d : ℕ) : ℚ)⁻¹ = (d : ℚ) / M := by
    have h : ((M / d : ℕ) : ℚ) * d = M := by exact_mod_cast Nat.div_mul_cancel (hS d hd).2
    have hd0 : (d : ℚ) ≠ 0 := by have := (hS d hd).1; positivity
    have hM0 : (M : ℚ) ≠ 0 := by positivity
    have hz : ((M / d : ℕ) : ℚ) ≠ 0 := fun h' => hM0 (by rw [h', zero_mul] at h; exact h.symm)
    field_simp; linarith
  rw [sum_image hinj, sum_congr rfl hc, ← sum_div, Nat.cast_sum]; rfl

private lemma short_egypt {a b k : ℕ} (ha : a < b) (hk : 0 < k) (hb : 2 ≤ b) (hbM : b ≤ den k) :
    Erdos304.smallestCollection a b ≤ 120 * k := by
  let M := den k; let q := a * M / b; let r := a * M % b; have hM : 0 < M := den_pos k; have hb0 : 0 < b := by omega
  have hq : q < M := (Nat.div_lt_iff_lt_mul hb0).2 (by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right ha hM)
  have hr : r < b := Nat.mod_lt _ hb0; have hqr : r + b * q = a * M := Nat.mod_add_div _ _
  obtain ⟨S, hS, hs, hsc⟩ := short_div_exp hk hq.le
  obtain ⟨T, hT, ht, htc⟩ := short_div_exp hk (hr.le.trans hbM)
  let B := S.image (M / ·); let D := T.image (b * M / ·)
  have hsp d (hd : d ∈ S) : 0 < d ∧ d ∣ M := ⟨Nat.pos_of_mem_divisors (hS hd), Nat.dvd_of_mem_divisors (hS hd)⟩
  have htp d (hd : d ∈ T) : 0 < d ∧ d ∣ b * M := ⟨Nat.pos_of_mem_divisors (hT hd), dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors (hT hd)) _⟩
  have hB n (hn : n ∈ B) : 1 < n ∧ n ≤ M := by
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hn; obtain ⟨_, hdd⟩ := hsp d hd
    have hdM : d < M := (hs ▸ single_le_sum (f := id) (fun i _ => Nat.zero_le i) hd).trans_lt hq
    have hmul := Nat.div_mul_cancel hdd
    refine ⟨?_, Nat.div_le_self ..⟩; by_contra! h; have := Nat.mul_le_mul_right d h; simp only [one_mul, hmul] at this; omega
  have hD n (hn : n ∈ D) : M < n := by
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hn; obtain ⟨_, hdd⟩ := htp d hd
    have hdb : d < b := (ht ▸ single_le_sum (f := id) (fun i _ => Nat.zero_le i) hd).trans_lt hr
    have hlt : M * d < b * M := by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right hdb hM
    have hmul := Nat.div_mul_cancel hdd; by_contra! h; have := Nat.mul_le_mul_right d h; omega
  have hdis : Disjoint B D := disjoint_left.2 fun n hn hd => (not_lt_of_ge (hB n hn).2) (hD n hd)
  have hBs : ∑ n ∈ B, (n : ℚ)⁻¹ = q / M := by simpa only [B, hs] using unit_exp hM hsp
  have hDs : ∑ n ∈ D, (n : ℚ)⁻¹ = r / (b * M) := by simpa only [D, ht, Nat.cast_mul] using unit_exp (Nat.mul_pos hb0 hM) htp
  have hBc : B.card ≤ 60 * k := card_image_le.trans hsc
  have hDc : D.card ≤ 60 * k := card_image_le.trans htc
  refine (Nat.sInf_le (s := Erdos304.unitFractionExpressible a b) (m := (B ∪ D).card)
    ⟨B ∪ D, rfl, fun n hn => (mem_union.1 hn).elim (fun h => (hB n h).1) (fun h => by have := hD n h; omega), ?_⟩).trans
    ((card_union_le B D).trans (by omega))
  change (a : ℚ) / b = ∑ n ∈ B ∪ D, (n : ℚ)⁻¹; rw [sum_union hdis, hBs, hDs]
  have h : (r : ℚ) + b * q = a * M := by exact_mod_cast hqr
  have hM' : (M : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  field_simp; linarith

theorem OMA.solution : type_of% @Erdos304.erdos_304.variants.upper_1985 := by
  refine Asymptotics.IsBigO.of_bound 240 ?_
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ), eventually_ge_atTop 2] with b hblog hb
  let k := ⌈√(log (b : ℝ))⌉₊; have hsr : 0 ≤ √(log (b : ℝ)) := sqrt_nonneg _
  have hsb : 1 ≤ √(log (b : ℝ)) := (le_sqrt (by norm_num) (le_trans (by norm_num) hblog)).2 (by simpa using hblog)
  have hkl : √(log (b : ℝ)) ≤ k := Nat.le_ceil _
  have hk : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hku : (k : ℝ) ≤ 2 * √(log (b : ℝ)) := by linarith [(Nat.ceil_lt_add_one hsr).le]
  have hbM : b ≤ den k := by
    refine (?_ : b ≤ 2 ^ (4 * k ^ 2)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hlog2 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at hlog2
    have hk2 := (sq_le_sq₀ hsr (Nat.cast_nonneg k)).2 hkl; rw [sq_sqrt (log_natCast_nonneg b)] at hk2
    exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).1
      (by rw [log_pow]; push_cast; nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (sub_nonneg.2 hlog2)] : log (b : ℝ) ≤ log ((2 : ℝ) ^ (4 * k ^ 2)))
  have hs : Erdos304.smallestCollectionTo b ≤ 120 * k :=
    csSup_le ⟨Erdos304.smallestCollection 1 b, 1, mem_Ico.2 ⟨le_rfl, by omega⟩, rfl⟩
      (by rintro m ⟨a, ha, rfl⟩; exact short_egypt (mem_Ico.1 ha).2 hk hb hbM)
  have hs' : (Erdos304.smallestCollectionTo b : ℝ) ≤ 120 * (k : ℝ) := by exact_mod_cast hs
  change ‖(Erdos304.smallestCollectionTo b : ℝ)‖ ≤ 240 * ‖√(log (b : ℝ))‖
  rw [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg hsr]; linarith
