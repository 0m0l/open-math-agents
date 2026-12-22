import OMAStatements.S_mo_342344

-- Problem: mo-342344
-- Credit: @apullin

open Filter Finset
open scoped Topology

namespace OMA.Mo342344

noncomputable def floorPower (r : ℝ) (n : ℕ) : ℕ := ⌊r ^ n⌋₊

lemma a_bounds {r : ℝ} (hr : 1 < r) (n : ℕ) :
    0 < floorPower r n ∧ (floorPower r n : ℝ) ≤ r ^ n ∧ r ^ n < (floorPower r n : ℝ) + 1 := by
  have h : 1 ≤ r ^ n := one_le_pow₀ hr.le
  exact ⟨Nat.floor_pos.2 h, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

lemma a_le_pow_two {r : ℝ} {B : ℕ} (hr : 1 < r) (hB : r < (2 : ℝ) ^ B) (n : ℕ) :
    floorPower r n ≤ 2 ^ (B * n) := by
  apply_mod_cast
  calc
    (floorPower r n : ℝ) ≤ r ^ n := (a_bounds hr n).2.1
    _ ≤ ((2 : ℝ) ^ B) ^ n := pow_le_pow_left₀ (by positivity) hB.le _
    _ = (2 : ℝ) ^ (B * n) := (pow_mul ..).symm

lemma tendsto_a_div_pow {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => (floorPower r n : ℝ) / r ^ n) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 1 / r ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => 1 - 1 / r ^ n) (h := fun _ => 1) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub h0
  · intro n
    have hn := (a_bounds hr n).2.2
    have hp : 0 < r ^ n := by positivity
    change 1 - 1 / r ^ n ≤ (floorPower r n : ℝ) / r ^ n
    calc
      _ = (r ^ n - 1) / r ^ n := by rw [sub_div, div_self hp.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right hp).2 (by linarith)
  · intro n
    exact (div_le_one (by positivity)).2 (a_bounds hr n).2.1

lemma tendsto_a_ratio {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => (floorPower r (n + 1) : ℝ) / floorPower r n) atTop (𝓝 r) := by
  have h := tendsto_a_div_pow hr
  have hshift : Tendsto (fun n : ℕ => (floorPower r (n + 1) : ℝ) / r ^ (n + 1)) atTop (𝓝 1) :=
    h.comp (tendsto_add_atTop_nat 1)
  have ht := (hshift.div h one_ne_zero).const_mul r
  simp only [div_one, mul_one] at ht
  refine ht.congr fun n => ?_
  dsimp
  rw [pow_succ]
  have ha : (floorPower r n : ℝ) ≠ 0 := by exact_mod_cast (a_bounds hr n).1.ne'
  have hrn : r ^ n ≠ 0 := by positivity
  field_simp

/-- A run of equal ratios forces a power of the reduced denominator to divide its first term. -/
lemma den_pow_dvd_of_flat (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (N L : ℕ)
    (h : ∀ n, N ≤ n → n < N + L → b (n + 2) * b n = b (n + 1) ^ 2) :
    (((b (N + 1) : ℚ) / b N).den) ^ L ∣ b N := by
  let q (n : ℕ) : ℚ := (b (n + 1) : ℚ) / b n
  have hbq (n : ℕ) : (b n : ℚ) ≠ 0 := by exact_mod_cast (hb n).ne'
  have hstep (n : ℕ) (hn : N ≤ n) (hn' : n < N + L) : q (n + 1) = q n := by
    apply (div_eq_div_iff (hbq _) (hbq _)).2
    exact_mod_cast (by simpa [pow_two] using h n hn hn' :
      b (n + 2) * b n = b (n + 1) * b (n + 1))
  have hconst (i : ℕ) (hi : i ≤ L) : q (N + i) = q N := by
    induction i with
    | zero => simp
    | succ i ih => exact (hstep (N + i) (by omega) (by omega)).trans (ih (by omega))
  have hc (i : ℕ) (hi : i ≤ L) : (b (N + i) : ℚ) = (b N : ℚ) * (q N) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
        rw [pow_succ, ← mul_assoc, ← ih (by omega), ← hconst i (by omega)]
        change (b (N + i + 1) : ℚ) = (b (N + i) : ℚ) * ((b (N + i + 1) : ℚ) / b (N + i))
        rw [mul_comm, div_mul_cancel₀ _ (hbq _)]
  have hpow : (b (N + L) : ℚ) / b N = (q N) ^ L := by
    rw [hc L le_rfl, mul_comm, mul_div_cancel_right₀ _ (hbq _)]
  have hd := Rat.den_dvd (b (N + L) : ℤ) (b N : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, hpow, Rat.den_pow] at hd
  exact_mod_cast hd

/-- A long run would give an integer ratio arbitrarily close to the noninteger base. -/
lemma deviation_in_block {r : ℝ} {B : ℕ} (hr : 1 < r) (hB : r < (2 : ℝ) ^ B)
    (hri : ∀ m : ℤ, r ≠ m) :
    ∀ᶠ N : ℕ in atTop, ∃ n, N ≤ n ∧ n ≤ (B + 1) * N ∧
      floorPower r (n + 2) * floorPower r n ≠ floorPower r (n + 1) ^ 2 := by
  have ht := tendsto_a_ratio hr
  have hr' : r ∈ (Set.range ((↑) : ℤ → ℝ))ᶜ := by
    rintro ⟨m, hm⟩
    exact hri m hm.symm
  have hnear := ht.eventually_mem (Real.isClosed_range_intCast.isOpen_compl.mem_nhds hr')
  filter_upwards [hnear, eventually_gt_atTop (0 : ℕ)] with N hN hNp
  by_contra! hflat
  let q : ℚ := (floorPower r (N + 1) : ℚ) / floorPower r N
  have hd : q.den ^ (B * N) ∣ floorPower r N := by
    apply den_pow_dvd_of_flat (floorPower r) (fun n => (a_bounds hr n).1)
    intro n hn hn'
    apply hflat n hn
    rw [Nat.add_mul, one_mul]
    omega
  have hden : q.den = 1 := by
    by_contra hh
    have h2 : 2 ≤ q.den := by have := q.den_pos; omega
    have hb : q.den ^ (B * N) ≤ floorPower r N := Nat.le_of_dvd (a_bounds hr N).1 hd
    have hl := (pow_le_pow_left' h2 (B * N)).trans hb
    have hu : floorPower r N < 2 ^ (B * N) := by
      apply_mod_cast
      calc
        (floorPower r N : ℝ) ≤ r ^ N := (a_bounds hr N).2.1
        _ < ((2 : ℝ) ^ B) ^ N := pow_lt_pow_left₀ hB (by positivity) hNp.ne'
        _ = (2 : ℝ) ^ (B * N) := (pow_mul ..).symm
    exact (not_le_of_gt hu) hl
  have he : (q.num : ℝ) = (floorPower r (N + 1) : ℝ) / floorPower r N := by
    have hq : (q.num : ℚ) = q := by simpa [hden] using q.num_div_den
    simpa only [q, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun x : ℚ => (x : ℝ)) hq
  exact hN ⟨q.num, he⟩

lemma log_floor_bound {r : ℝ} (hr : 1 < r) (n : ℕ) :
    |Real.log (floorPower r n) - (n : ℝ) * Real.log r| ≤ 2 / r ^ n := by
  obtain ⟨ha, hau, hal⟩ := a_bounds hr n
  have ha' : 0 < (floorPower r n : ℝ) := by exact_mod_cast ha
  have ha1 : 1 ≤ (floorPower r n : ℝ) := by exact_mod_cast ha
  have hp : 0 < r ^ n := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hp ha')
  rw [Real.log_div hp.ne' ha'.ne', Real.log_pow] at h
  have hu := Real.log_le_log ha' hau
  rw [Real.log_pow] at hu
  rw [abs_of_nonpos (sub_nonpos.mpr hu), neg_sub]
  calc
    _ ≤ r ^ n / (floorPower r n : ℝ) - 1 := h
    _ = (r ^ n - (floorPower r n : ℝ)) / (floorPower r n : ℝ) := by rw [sub_div, div_self ha'.ne']
    _ ≤ 1 / (floorPower r n : ℝ) := (div_le_div_iff_of_pos_right ha').2 (by linarith)
    _ ≤ 2 / r ^ n := (div_le_div_iff₀ ha' hp).2 (by linarith)

noncomputable def logDeviation (r : ℝ) (n : ℕ) : ℝ :=
  Real.log (floorPower r (n + 2)) + Real.log (floorPower r n) - 2 * Real.log (floorPower r (n + 1))

lemma log_deviation_upper {r : ℝ} (hr : 1 < r) (n : ℕ) :
    |logDeviation r n| ≤ 8 / r ^ n := by
  let e (k : ℕ) := Real.log (floorPower r k) - (k : ℝ) * Real.log r
  have he (k : ℕ) (hk : n ≤ k) : |e k| ≤ 2 / r ^ n :=
    (log_floor_bound hr k).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hr.le hk))
  have h0 := abs_le.mp (he n le_rfl)
  have h1 := abs_le.mp (he (n + 1) (by omega))
  have h2 := abs_le.mp (he (n + 2) (by omega))
  have heq : logDeviation r n = e (n + 2) + e n - 2 * e (n + 1) := by
    dsimp [logDeviation, e]
    push_cast
    ring
  have h8 : 8 / r ^ n = 2 / r ^ n + 2 / r ^ n + 2 * (2 / r ^ n) := by ring
  rw [heq, h8, abs_le]
  constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

lemma log_gap {m n : ℕ} {R : ℝ} (hm : 0 < m) (hmn : m < n) (hR : (n : ℝ) ≤ R) :
    1 / R ≤ Real.log n - Real.log m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hm.trans hmn
  have hg : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have h := Real.log_le_sub_one_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne'] at h
  calc
    _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn' hR
    _ ≤ ((n : ℝ) - m) / n := (div_le_div_iff_of_pos_right hn').2 (by linarith)
    _ = 1 - (m : ℝ) / n := by rw [sub_div, div_self hn'.ne']
    _ ≤ _ := by linarith

/-- Unequal integer products cannot give an arbitrarily small logarithmic difference. -/
lemma log_deviation_lower {r : ℝ} (hr : 1 < r) (n : ℕ)
    (hne : floorPower r (n + 2) * floorPower r n ≠ floorPower r (n + 1) ^ 2) :
    1 / r ^ (2 * n + 2) ≤ |logDeviation r n| := by
  let A := floorPower r (n + 2) * floorPower r n
  let B := floorPower r (n + 1) ^ 2
  have ha (k : ℕ) := (a_bounds hr k).1
  have ha' (k : ℕ) : 0 < (floorPower r k : ℝ) := by exact_mod_cast ha k
  have hA : 0 < A := mul_pos (ha _) (ha _)
  have hB : 0 < B := pow_pos (ha _) _
  have hAR : (A : ℝ) ≤ r ^ (2 * n + 2) := by
    calc
      (A : ℝ) = (floorPower r (n + 2) : ℝ) * floorPower r n := by simp [A]
      _ ≤ r ^ (n + 2) * r ^ n := by gcongr <;> exact (a_bounds hr _).2.1
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hBR : (B : ℝ) ≤ r ^ (2 * n + 2) := by
    calc
      (B : ℝ) = (floorPower r (n + 1) : ℝ) ^ 2 := by simp [B]
      _ ≤ (r ^ (n + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (a_bounds hr _).2.1 _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have heq : logDeviation r n = Real.log (A : ℝ) - Real.log (B : ℝ) := by
    dsimp [logDeviation, A, B]
    push_cast
    rw [Real.log_mul (ha' _).ne' (ha' _).ne', Real.log_pow]
    norm_num
  rw [heq]
  rcases lt_or_gt_of_ne (show A ≠ B from hne) with h | h
  · rw [abs_sub_comm]
    exact (log_gap hA h hBR).trans (le_abs_self _)
  · exact (log_gap hB h hAR).trans (le_abs_self _)

lemma log_factorization_sum (s : Finset ℕ) (m : ℕ) (hs : m.primeFactors ⊆ s) :
    Real.log m = ∑ p : s, (m.factorization p : ℝ) * Real.log (p : ℕ) := by
  classical
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
    Finset.sum_coe_sort s (fun p : ℕ => (m.factorization p : ℝ) * Real.log (p : ℝ))]
  refine Finset.sum_subset (by simpa using hs) fun p _ hp => ?_
  rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]

lemma factorization_le_linear {r : ℝ} {B : ℕ} (hr : 1 < r) (hB : r < (2 : ℝ) ^ B)
    {p : ℕ} (hp : p.Prime) (n : ℕ) : (floorPower r n).factorization p ≤ B * n := by
  apply pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide) |>.le_iff_le.mp
  calc
    2 ^ (floorPower r n).factorization p ≤ p ^ (floorPower r n).factorization p := pow_le_pow_left' hp.two_le _
    _ ≤ floorPower r n := Nat.le_of_dvd (a_bounds hr n).1 (Nat.ordProj_dvd _ _)
    _ ≤ 2 ^ (B * n) := a_le_pow_two hr hB n

noncomputable def exponentDeviation (r : ℝ) (n p : ℕ) : ℤ :=
  ((floorPower r (n + 2)).factorization p : ℤ) + (floorPower r n).factorization p -
    2 * (floorPower r (n + 1)).factorization p

lemma exponent_deviation_bound {r : ℝ} {B : ℕ} (hr : 1 < r) (hB : r < (2 : ℝ) ^ B)
    {p : ℕ} (hp : p.Prime) (n : ℕ) : |(exponentDeviation r n p : ℝ)| ≤ 2 * B * (n + 2) := by
  have h (k : ℕ) (hk : k ≤ n + 2) : ((floorPower r k).factorization p : ℝ) ≤ (B : ℝ) * (n + 2) := by
    have hnat := (factorization_le_linear hr hB hp k).trans (Nat.mul_le_mul_left B hk)
    exact_mod_cast hnat
  have h0 := h n (by omega)
  have h1 := h (n + 1) (by omega)
  have h2 := h (n + 2) le_rfl
  have z0 : (0 : ℝ) ≤ ((floorPower r n).factorization p : ℝ) := by positivity
  have z1 : (0 : ℝ) ≤ ((floorPower r (n + 1)).factorization p : ℝ) := by positivity
  have z2 : (0 : ℝ) ≤ ((floorPower r (n + 2)).factorization p : ℝ) := by positivity
  rw [exponentDeviation, abs_le]
  push_cast
  constructor <;> linarith only [h0, h1, h2, z0, z1, z2]

lemma log_deviation_eq_sum (s : Finset ℕ) (r : ℝ) (hs : ∀ n, (floorPower r n).primeFactors ⊆ s)
    (n : ℕ) : logDeviation r n = ∑ p : s, (exponentDeviation r n p : ℝ) * Real.log (p : ℕ) := by
  simp only [logDeviation, log_factorization_sum s _ (hs _), ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [exponentDeviation]
  push_cast
  ring

/-- Siegel’s lemma gives an integral relation with polynomially bounded coefficients. -/
lemma bounded_relation {ι : Type} [Fintype ι] (hd : 0 < Fintype.card ι)
    (A : Matrix ι (Fin (Fintype.card ι + 1)) ℤ) {b : ℝ} (hb : 1 ≤ b)
    (hA : ∀ p i, |(A p i : ℝ)| ≤ b) :
    ∃ c : Fin (Fintype.card ι + 1) → ℤ, c ≠ 0 ∧
      (∀ p, ∑ i, (A p i : ℝ) * (c i : ℝ) = 0) ∧
      (∀ i, |(c i : ℝ)| ≤ (((Fintype.card ι : ℝ) + 1) * b) ^ Fintype.card ι) := by
  letI : SeminormedAddCommGroup (Matrix ι (Fin (Fintype.card ι + 1)) ℤ) :=
    Matrix.seminormedAddCommGroup
  obtain ⟨c, hc, hz, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A (by simp) hd
  refine ⟨c, hc, ?_, ?_⟩
  · intro p
    have hp : ∑ i, A p i * c i = 0 := congrFun hz p
    exact_mod_cast hp
  · have hnormA : ‖A‖ ≤ b := (Matrix.norm_le_iff (by linarith)).2 fun p i => by
      simpa only [Int.norm_eq_abs] using hA p i
    have hnorm' : ‖c‖ ≤ (((Fintype.card ι : ℝ) + 1) * max 1 ‖A‖) ^ Fintype.card ι := by
      convert hnorm using 1
      simp [Real.rpow_natCast]
    intro i
    calc
      |(c i : ℝ)| = ‖c i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖c‖ := norm_le_pi_norm c i
      _ ≤ _ := hnorm'.trans (by gcongr; exact max_le hb hnormA)

/-- In a sufficiently separated sequence the first nonzero term dominates the tail. -/
lemma no_cancellation {d : ℕ} (x : Fin d → ℝ) (c : Fin d → ℤ) (hc : c ≠ 0)
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hsmall : (d : ℝ) * K * δ < 1)
    (hcK : ∀ i, |(c i : ℝ)| ≤ K) (hx : ∀ i, 0 < |x i|)
    (hsep : ∀ i j, i < j → |x j| ≤ δ * |x i|) :
    ∑ i, (c i : ℝ) * x i ≠ 0 := by
  classical
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    by_contra! he
    apply hc
    ext i
    by_contra hci
    have hm : i ∈ s := mem_filter.mpr ⟨mem_univ _, hci⟩
    simp [he] at hm
  let i := s.min' hs
  have hi : c i ≠ 0 := (mem_filter.mp (s.min'_mem hs)).2
  have hbefore (j : Fin d) (hj : j < i) : c j = 0 := by
    by_contra hne
    exact (not_le_of_gt hj) (s.min'_le j (mem_filter.mpr ⟨mem_univ _, hne⟩))
  intro heq
  let t := univ.erase i
  have hadd : (∑ j ∈ t, (c j : ℝ) * x j) + (c i : ℝ) * x i = 0 := by
    rw [sum_erase_add _ _ (mem_univ _), heq]
  have hinteger : 1 ≤ |(c i : ℝ)| := by
    have : (1 : ℤ) ≤ |c i| := Int.one_le_abs hi
    exact_mod_cast this
  have htail : |∑ j ∈ t, (c j : ℝ) * x j| ≤ (d : ℝ) * K * δ * |x i| := by
    calc
      _ ≤ ∑ j ∈ t, |(c j : ℝ) * x j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ t, K * (δ * |x i|) := by
        apply sum_le_sum
        intro j hj
        have hn : j ≠ i := (mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hn with hj' | hj'
        · simp [hbefore j hj', mul_nonneg, hK, hδ]
        · rw [abs_mul]
          exact mul_le_mul (hcK j) (hsep _ _ hj') (abs_nonneg _) hK
      _ ≤ _ := by
        have hcard : (t.card : ℝ) ≤ d := by
          exact_mod_cast (show t.card ≤ d by simp [t])
        rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
        gcongr
  have hlead : |x i| ≤ |(c i : ℝ) * x i| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hinteger
  have hsame : |(c i : ℝ) * x i| = |∑ j ∈ t, (c j : ℝ) * x j| := by
    rw [eq_neg_of_add_eq_zero_right hadd, abs_neg]
  exact (not_lt_of_ge ((hlead.trans_eq hsame).trans htail))
    (by simpa using mul_lt_mul_of_pos_right hsmall (hx i))

lemma log_deviation_separated {r : ℝ} (hr : 1 < r) {i j N : ℕ}
    (hij : 2 * i + 2 + N ≤ j) (hne : floorPower r (i + 2) * floorPower r i ≠ floorPower r (i + 1) ^ 2) :
    |logDeviation r j| ≤ (8 / r ^ N) * |logDeviation r i| := by
  calc
    _ ≤ 8 / r ^ j := log_deviation_upper hr j
    _ ≤ 8 / (r ^ (2 * i + 2) * r ^ N) := by
      rw [← pow_add]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hr.le hij)
    _ = (8 / r ^ N) * (1 / r ^ (2 * i + 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_deviation_lower hr i hne) (by positivity)

lemma separated_block_indices {C N : ℕ} (hN : 1 ≤ N) {d : ℕ} {n : Fin d → ℕ}
    (hlo : ∀ i : Fin d, N * (2 * C + 3) ^ (i : ℕ) ≤ n i)
    (hhi : ∀ i : Fin d, n i ≤ C * (N * (2 * C + 3) ^ (i : ℕ)))
    (i j : Fin d) (hij : i < j) : 2 * n i + 2 + N ≤ n j := by
  let D := 2 * C + 3
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hNp : N ≤ N * D ^ (i : ℕ) := by
    exact Nat.le_mul_of_pos_right N (pow_pos (by omega) _)
  have hni : 2 * n i ≤ 2 * C * (N * D ^ (i : ℕ)) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 (hhi i)
  have ht : 2 * n i + 2 + N ≤ D * (N * D ^ (i : ℕ)) := by
    dsimp only [D] at hni hNp ⊢
    rw [Nat.add_mul]
    omega
  calc
    _ ≤ D * (N * D ^ (i : ℕ)) := ht
    _ = N * D ^ ((i : ℕ) + 1) := by rw [pow_succ]; ring
    _ ≤ N * D ^ (j : ℕ) := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hD (by exact hij))
    _ ≤ n j := hlo j

lemma eventually_small_coefficients {r : ℝ} (hr : 1 < r) (d : ℕ) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      ((d : ℝ) + 1) * (((d : ℝ) + 1) * (L * N)) ^ d * (8 / r ^ N) < 1 := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul
    (((d : ℝ) + 1) * (((d : ℝ) + 1) * L) ^ d * 8)
  simp only [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with N hN
  calc
    _ = ((d : ℝ) + 1) * (((d : ℝ) + 1) * L) ^ d * 8 * ((N : ℝ) ^ d / r ^ N) := by
      rw [← mul_assoc ((d : ℝ) + 1) L _, mul_pow]
      ring
    _ < 1 := hN

end OMA.Mo342344

open OMA.Mo342344

/-- A finite set of primes would give a bounded integer relation among logarithmic deviations.
The deviations from separated blocks are too far apart for such a relation. -/
theorem OMA.solution : type_of% @OMA.S_mo_342344.main := by
  classical
  intro r hr hri
  by_contra hfin
  have hfin' := Set.not_infinite.mp hfin
  let s := insert 2 hfin'.toFinset
  have hs (n : ℕ) : (floorPower r n).primeFactors ⊆ s := by
    intro p hp
    apply Finset.mem_insert_of_mem
    apply hfin'.mem_toFinset.mpr
    refine ⟨Nat.prime_of_mem_primeFactors hp, n, ?_⟩
    rw [← Int.natCast_floor_eq_floor (show 0 ≤ r ^ n by positivity)]
    exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have hsp (p : s) : (p : ℕ).Prime := by
    rcases Finset.mem_insert.mp p.property with hp | hp
    · rw [hp]; exact Nat.prime_two
    · exact (hfin'.mem_toFinset.mp hp).1
  let d := Fintype.card ↥s
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨⟨2, by simp [s]⟩⟩
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)
  let C := B + 1
  let D := 2 * C + 3
  let L := 2 * B * (C * D ^ d + 2) + 1
  obtain ⟨T, hT⟩ := eventually_atTop.1 (deviation_in_block hr hB hri)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (eventually_small_coefficients hr d (L : ℝ))
  let N := max (max T U) 1
  have hN : 1 ≤ N := le_max_right _ _
  have hTN : T ≤ N := (le_max_left T U).trans (le_max_left _ _)
  have hUN : U ≤ N := (le_max_right T U).trans (le_max_left _ _)
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hw (i : Fin (d + 1)) : ∃ n, N * D ^ (i : ℕ) ≤ n ∧ n ≤ C * (N * D ^ (i : ℕ)) ∧
      floorPower r (n + 2) * floorPower r n ≠ floorPower r (n + 1) ^ 2 := by
    apply hT
    exact hTN.trans (Nat.le_mul_of_pos_right N (pow_pos (by omega) _))
  choose n hlo hhi hne using hw
  let A : Matrix s (Fin (d + 1)) ℤ := fun p i => exponentDeviation r (n i) p
  have hb : 1 ≤ (L : ℝ) * (N : ℝ) := by
    have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    exact_mod_cast Nat.mul_le_mul hL hN
  have hA (p : s) (i : Fin (d + 1)) : |(A p i : ℝ)| ≤ (L : ℝ) * (N : ℝ) := by
    have hip : D ^ (i : ℕ) ≤ D ^ d := pow_le_pow_right₀ hD (Nat.le_of_lt_succ i.isLt)
    have hni : n i + 2 ≤ (C * D ^ d + 2) * N := calc
      _ ≤ C * (N * D ^ (i : ℕ)) + 2 * N := Nat.add_le_add (hhi i) (by omega)
      _ ≤ C * (N * D ^ d) + 2 * N :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.mul_le_mul_left N hip)) _
      _ = _ := by ring
    have hc : 2 * B * (n i + 2) ≤ L * N := calc
      _ ≤ 2 * B * ((C * D ^ d + 2) * N) := Nat.mul_le_mul_left _ hni
      _ = (2 * B * (C * D ^ d + 2)) * N := by ring
      _ ≤ _ := Nat.mul_le_mul_right N (Nat.le_succ _)
    exact (exponent_deviation_bound hr hB (hsp p) (n i)).trans (by exact_mod_cast hc)
  obtain ⟨c, hc, hcz, hcK⟩ := bounded_relation hd A hb hA
  have hz : (∑ i, (c i : ℝ) * logDeviation r (n i)) = 0 := by
    simp only [log_deviation_eq_sum s r hs, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    calc
      _ = (∑ i, (A p i : ℝ) * (c i : ℝ)) * Real.log (p : ℕ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [A]
        ring
      _ = 0 := by rw [hcz p, zero_mul]
  refine no_cancellation (fun i => logDeviation r (n i)) c hc (by positivity)
    (show 0 ≤ 8 / r ^ N by positivity) ?_ hcK ?_ ?_ hz
  · simpa only [Nat.cast_add, Nat.cast_one] using hU N hUN
  · intro i
    exact (show 0 < 1 / r ^ (2 * n i + 2) by positivity).trans_le
      (log_deviation_lower hr _ (hne i))
  · intro i j hij
    exact log_deviation_separated hr (separated_block_indices hN hlo hhi i j hij) (hne i)
