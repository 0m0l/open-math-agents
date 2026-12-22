import FormalConjectures.ErdosProblems.«295»

section
open Filter Finset Real

private lemma rp (n : ℕ) : ∀ x ≤ (n + 1).factorial, ∃ S : Finset ℕ, S.card ≤ n + 1 ∧ (∀ d ∈ S, 0 < d ∧ d ∣ (n + 1).factorial) ∧ ∑ d ∈ S, d = x := by
  induction n with
  | zero =>
    intro x hx; simp only [zero_add, Nat.factorial_one] at hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp, by simp⟩
  | succ n ih =>
    intro x hx; have hf := Nat.factorial_succ (n + 1)
    obtain ⟨S, hc, hS, hs⟩ := ih (x / (n + 2)) (Nat.div_le_of_le_mul (by rw [← hf]; exact hx))
    have hinj : Function.Injective (· * (n + 2)) := fun _ _ h => by simpa using h
    set T := S.image (· * (n + 2))
    have hTc : T.card = S.card := card_image_of_injective _ hinj
    have hTm (e) (he : e ∈ T) : 0 < e ∧ e ∣ (n + 2).factorial ∧ n + 2 ≤ e := by
      obtain ⟨d, hd, rfl⟩ := mem_image.1 he; obtain ⟨h0, hdd⟩ := hS d hd
      exact ⟨by positivity, by rw [hf, mul_comm d]; exact Nat.mul_dvd_mul_left _ hdd, by nlinarith⟩
    have hTs : ∑ e ∈ T, e = x / (n + 2) * (n + 2) := by rw [sum_image fun _ _ _ _ h => hinj h, ← sum_mul, hs]
    have hdm := Nat.div_add_mod x (n + 2); have hr := Nat.mod_lt x (by omega : 0 < n + 2)
    by_cases h0 : x % (n + 2) = 0
    · exact ⟨T, by omega, fun e he => ⟨(hTm e he).1, (hTm e he).2.1⟩, by rw [hTs]; rw [h0] at hdm; linarith⟩
    · have hnot : x % (n + 2) ∉ T := fun h => by have := (hTm _ h).2.2; omega
      refine ⟨insert (x % (n + 2)) T, by rw [card_insert_of_notMem hnot]; omega, fun e he => ?_, by rw [sum_insert hnot, hTs]; linarith⟩
      rcases mem_insert.1 he with rfl | he
      · exact ⟨Nat.pos_of_ne_zero h0, Nat.dvd_factorial (Nat.pos_of_ne_zero h0) (by omega)⟩
      · exact ⟨(hTm e he).1, (hTm e he).2.1⟩

private lemma ky {a b m : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ (m + 1).factorial) :
    ∃ S : Finset ℕ, S.card ≤ 2 * (m + 1) ∧ (∀ d ∈ S, 1 < d) ∧ (a / b : ℝ) = ∑ d ∈ S, (d : ℝ)⁻¹ := by
  set M := (m + 1).factorial; have hMp := Nat.factorial_pos (m + 1); have hbp : 0 < b := by omega
  set q := a * M / b; set r := a * M % b; have hdm := Nat.div_add_mod (a * M) b; have hr := Nat.mod_lt (a * M) hbp
  have hqM : q < M := (Nat.div_lt_iff_lt_mul hbp).2 (by rw [mul_comm M b]; exact Nat.mul_lt_mul_of_pos_right hab hMp)
  obtain ⟨S1, hc1, hS1, hs1⟩ := rp m q hqM.le; obtain ⟨S2, hc2, hS2, hs2⟩ := rp m r (by omega)
  have hl1 (d) (hd : d ∈ S1) : d ≤ q := hs1 ▸ single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
  have hl2 (e) (he : e ∈ S2) : e ≤ r := hs2 ▸ single_le_sum (f := id) (fun _ _ => Nat.zero_le _) he
  set T1 := S1.image (M / ·); set T2 := S2.image (b * M / ·)
  have hi1 : Set.InjOn (M / ·) S1 := fun u hu v hv h => by dsimp at h; rw [← Nat.div_div_self (hS1 u hu).2 hMp.ne', h, Nat.div_div_self (hS1 v hv).2 hMp.ne']
  have hi2 : Set.InjOn (b * M / ·) S2 := fun u hu v hv h => by
    dsimp at h; have hbM : b * M ≠ 0 := by positivity
    rw [← Nat.div_div_self (Dvd.dvd.mul_left (hS2 u hu).2 b) hbM, h, Nat.div_div_self (Dvd.dvd.mul_left (hS2 v hv).2 b) hbM]
  have hT1 (y) (hy : y ∈ T1) : 1 < y ∧ y ≤ M := by
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hy; obtain ⟨h0, k, hk⟩ := hS1 d hd; have := hl1 d hd
    dsimp only [M]; refine ⟨?_, Nat.div_le_self _ _⟩; rw [hk, Nat.mul_div_cancel_left _ h0]; by_contra! h; interval_cases k <;> simp at hk <;> omega
  have hT2 (y) (hy : y ∈ T2) : M < y := by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hy; obtain ⟨h0, k, hk⟩ := hS2 e he; have := hl2 e he
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    dsimp only [M]; rw [hk, show b * (e * k) = e * (b * k) by ring, Nat.mul_div_cancel_left _ h0]; exact Nat.mul_lt_mul_of_pos_right (by omega) hk0
  have hd : Disjoint T1 T2 := disjoint_left.2 fun y h1 h2 => by have := (hT1 y h1).2; have := hT2 y h2; omega
  refine ⟨T1 ∪ T2, by have := card_union_le T1 T2; have : T1.card ≤ S1.card := card_image_le; have : T2.card ≤ S2.card := card_image_le; omega,
    fun y hy => (mem_union.1 hy).elim (fun h => (hT1 y h).1) fun h => by have := hT2 y h; omega, ?_⟩
  rw [sum_union hd, sum_image hi1, sum_image hi2]
  have e1 : ∑ d ∈ S1, (((M / d : ℕ) : ℝ))⁻¹ = (q : ℝ) / M := by
    rw [← hs1]; push_cast; rw [sum_div]; exact sum_congr rfl fun d hd => by rw [Nat.cast_div (hS1 d hd).2 (by exact_mod_cast (hS1 d hd).1.ne'), inv_div]
  have e2 : ∑ e ∈ S2, (((b * M / e : ℕ) : ℝ))⁻¹ = (r : ℝ) / (b * M) := by
    rw [← hs2]; push_cast; rw [sum_div]; exact sum_congr rfl fun e he => by rw [Nat.cast_div (Dvd.dvd.mul_left (hS2 e he).2 b) (by exact_mod_cast (hS2 e he).1.ne'), inv_div]; push_cast; rfl
  rw [e1, e2]
  have hdmQ : (b : ℝ) * q + r = a * M := by exact_mod_cast hdm
  have hbQ : (b : ℝ) ≠ 0 := by exact_mod_cast hbp.ne'
  have hMQ : (M : ℝ) ≠ 0 := by exact_mod_cast hMp.ne'
  field_simp; linear_combination (-1 : ℝ) * hdmQ

theorem OMA.solution : type_of% @Erdos295.erdos_295.variants.erdos_straus := by
  classical
  refine ⟨2, two_pos, 204, by norm_num, ?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 6, eventually_ge_atTop 2] with N hL hN
  change 6 ≤ log N at hL; let L := log N; let x := 100 * (N : ℝ) / L; let m := ⌈x⌉₊
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLN : L ≤ N := by have := log_le_sub_one_of_pos hN0; dsimp [L]; linarith
  have hx0 : 0 < x := div_pos (by positivity) hL0
  have hxle : x ≤ m := Nat.le_ceil x; have hmlt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hlogL : log L ≤ L / 2 := by have h := log_le_sub_one_of_pos (by positivity : 0 < L / 2); rw [log_div hL0.ne' (by norm_num)] at h; linarith [log_two_lt_d9]
  have hlogx : log x = log 100 + L - log L := by rw [show x = 100 * (N : ℝ) / L from rfl, log_div (by positivity) hL0.ne', log_mul (by norm_num) hN0.ne']
  have hmge : x ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hmL : L / 3 ≤ log (m + 1 : ℕ) - 1 := by have := log_le_log hx0 hmge; have : 6 ≤ L := hL; linarith [log_nonneg (show (1 : ℝ) ≤ 100 by norm_num)]
  have hfac := Stirling.le_log_factorial_stirling (Nat.add_one_ne_zero m)
  have := log_nonneg (by linarith [pi_gt_three] : (1 : ℝ) ≤ 2 * π)
  have hxmul : x * (L / 3) = 100 * (N : ℝ) / 3 := by dsimp [x]; field_simp
  have hfact : 100 * (N : ℝ) / 3 ≤ log (m + 1).factorial := by have := mul_le_mul hmge hmL (by positivity) (by positivity); nlinarith
  have hpsi := Chebyshev.psi_le_const_mul_self (x := ((4 * N : ℕ) : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi; push_cast at hpsi
  have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hfac1 : Nat.lcmUpto (4 * N) ≤ (m + 1).factorial := (Nat.cast_le (α := ℝ)).1 <|
    (log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos (4 * N)) (by exact_mod_cast Nat.factorial_pos (m + 1))).1 (by nlinarith [mul_le_mul_of_nonneg_right h4 hN0.le])
  have hfac2 : ((2 * (m + 1) : ℕ) : ℝ) ≤ 204 * N / L := by
    push_cast; rw [le_div_iff₀ hL0]; have : x * L = 100 * (N : ℝ) := by dsimp [x]; field_simp
    nlinarith [mul_lt_mul_of_pos_right hmlt hL0]
  let K := ⌈exp 1 * N⌉₊; have heK : exp 1 * N ≤ K := Nat.le_ceil _
  have hNK : N ≤ K := by exact_mod_cast (by nlinarith [one_le_exp zero_le_one] : (N : ℝ) ≤ K)
  have hK : 1 ≤ ∑ i ∈ Ico N K, (i : ℝ)⁻¹ := ((le_log_iff_exp_le (by positivity)).2 ((le_div_iff₀ hN0).2 heK)).trans
    ((integral_inv_of_pos hN0 (by positivity)).symm.trans_le (AntitoneOn.integral_le_sum_Ico hNK (f := (·⁻¹)) fun _ hx _ _ h => inv_anti₀ (by linarith [hx.1]) h))
  let P (j : ℕ) := (1 : ℝ) ≤ ∑ i ∈ Ico N j, (i : ℝ)⁻¹
  have hex : ∃ j, P j := ⟨K, hK⟩; let J := Nat.find hex
  have hJ : P J := Nat.find_spec hex; have hJK : J ≤ K := Nat.find_min' hex hK
  have hNJ : N < J := by by_contra! h; norm_num [P, Ico_eq_empty_of_le h] at hJ
  let B := J - 1; have hBJ : B + 1 = J := by dsimp [B]; omega
  have hlo : (∑ i ∈ Ico N B, (i : ℝ)⁻¹) < 1 := lt_of_not_ge (Nat.find_min hex (show B < J by omega))
  change (1 : ℝ) ≤ ∑ i ∈ Ico N J, (i : ℝ)⁻¹ at hJ; rw [← hBJ, sum_Ico_succ_top (by omega : N ≤ B)] at hJ
  have hNB : N < B := by
    by_contra! h; rw [show B = N by omega] at hJ; simp only [Ico_self, sum_empty, zero_add] at hJ
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)).not_ge hJ
  have hB : (B : ℝ) ≤ exp 1 * N := by
    have : (B : ℝ) + 1 ≤ K := by exact_mod_cast (show B + 1 ≤ K by omega)
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ exp 1 * N); linarith
  have hB4 : B ≤ 4 * N := by exact_mod_cast (show (B : ℝ) ≤ 4 * N by nlinarith [exp_one_lt_d9])
  let b := Nat.lcmUpto (4 * N); let v := ∑ i ∈ Ico N B, b / i
  have hbq : (0 : ℝ) < b := by exact_mod_cast Nat.lcmUpto_pos (4 * N)
  have hv : (v : ℝ) = (∑ i ∈ Ico N B, (i : ℝ)⁻¹) * b := by
    dsimp [v]; push_cast; rw [sum_mul]; refine sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 hi
    have hdvd : i ∣ b := dvd_lcm (f := id) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.2 (by omega)), div_eq_mul_inv, mul_comm]
  have hvlt : v < b := by exact_mod_cast (show (v : ℝ) < b by rw [hv]; simpa using mul_lt_mul_of_pos_right hlo hbq)
  have hvp : 0 < v := by
    have : 0 < ∑ i ∈ Ico N B, (i : ℝ)⁻¹ := sum_pos' (fun _ _ => by positivity) ⟨N, mem_Ico.2 ⟨le_rfl, hNB⟩, inv_pos.2 hN0⟩
    exact_mod_cast (show 0 < (v : ℝ) by rw [hv]; positivity)
  have hrem : ((b - v : ℕ) / b : ℝ) = 1 - ∑ i ∈ Ico N B, (i : ℝ)⁻¹ := by rw [Nat.cast_sub hvlt.le, div_eq_iff hbq.ne', hv]; ring
  obtain ⟨T, hcard, hT, heq⟩ := ky (by omega : 1 ≤ b - v) (by omega : b - v < b) hfac1
  have hbig (i) (hi : i ∈ T) : B ≤ i := by
    have := single_le_sum (f := fun j : ℕ => (j : ℝ)⁻¹) (fun _ _ => by positivity) hi
    exact_mod_cast (inv_le_inv₀ ((Nat.cast_pos (α := ℝ)).2 (zero_lt_one.trans (hT i hi))) ((Nat.cast_pos (α := ℝ)).2 (by omega))).1 (by linarith)
  have hd : Disjoint (Ico N B) T := disjoint_left.2 fun _ h h' => (mem_Ico.1 h).2.not_ge (hbig _ h')
  set S := Ico N B ∪ T
  have hc : (S.card : ℝ) = B - N + T.card := by rw [card_union_of_disjoint hd, Nat.card_Ico, Nat.cast_add, Nat.cast_sub hNB.le]
  have hs : ∑ i ∈ S, (i : ℝ)⁻¹ = 1 := by rw [sum_union hd]; linarith
  rw [← S.map_orderEmbOfFin_univ rfl, sum_map] at hs
  have h1 (i) : N ≤ S.orderEmbOfFin rfl i := (mem_union.1 (S.orderEmbOfFin_mem rfl i)).elim (fun h => (mem_Ico.1 h).1) fun h => hNB.le.trans (hbig _ h)
  have h2 : ∑ i, (1 / S.orderEmbOfFin rfl i : ℝ) = 1 := by simpa using hs
  have hk : Erdos295.k N ≤ S.card := Nat.sInf_le ⟨_, h1, (S.orderEmbOfFin rfl).strictMono, h2⟩
  obtain ⟨n, hn, hmono, hsum⟩ : Erdos295.k N ∈ _ := Nat.sInf_mem ⟨_, _, h1, (S.orderEmbOfFin rfl).strictMono, h2⟩
  have hlw : (exp 1 - 1) * N - 2 < Erdos295.k N := by
    have hd' (i : Fin (Erdos295.k N)) : N + i.val ≤ n i := by
      rcases i with ⟨i, hi⟩; induction i with | zero => simpa using hn ⟨0, hi⟩ | succ i ih =>
        have h1 := ih (Nat.lt_of_succ_lt hi); have h2 := hmono (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin _) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
        change N + i ≤ _ at h1; change N + (i + 1) ≤ _; omega
    have ha : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h : 1 ≤ log ((N - 1 + Erdos295.k N) / (N - 1)) := calc
      (1 : ℝ) = ∑ i, (1 / n i : ℝ) := hsum.symm
      _ ≤ ∑ i : Fin (Erdos295.k N), ((N : ℝ) - 1 + ↑(i.val + 1))⁻¹ := by
        gcongr with i; have : (N : ℝ) + i.val ≤ n i := by exact_mod_cast hd' i
        rw [one_div]; exact inv_anti₀ (by push_cast; linarith [i.val.cast_nonneg (α := ℝ)]) (by push_cast; linarith)
      _ = ∑ i ∈ range (Erdos295.k N), ((N : ℝ) - 1 + ↑(i + 1))⁻¹ := Fin.sum_univ_eq_sum_range (fun i => ((N : ℝ) - 1 + ↑(i + 1))⁻¹) _
      _ ≤ _ := (AntitoneOn.sum_le_integral (f := (·⁻¹)) fun _ hx _ _ h => inv_anti₀ (by linarith [hx.1]) h).trans_eq (integral_inv_of_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (Erdos295.k N)]))
    rw [le_log_iff_exp_le (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) (Erdos295.k N)]) (by linarith)), le_div_iff₀ (by linarith)] at h
    linarith [exp_one_lt_d9]
  exact ⟨by linarith, by linarith [(Nat.cast_le (α := ℝ)).2 hk, (Nat.cast_le (α := ℝ)).2 hcard, hfac2]⟩

end
