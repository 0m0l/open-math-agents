import OMAStatements.S_mo_504279

namespace OMA.P_mo_504279

open OMA.S_mo_504279

/-! ## The exponent `kk m = Nat.log 2 (3^m) + 1`: the least `k` with `3^m < 2^k`. -/

def kk (m : ℕ) : ℕ := Nat.log 2 (3 ^ m) + 1

lemma kk_lt (m : ℕ) : 3 ^ m < 2 ^ kk m := Nat.lt_pow_succ_log_self (by norm_num) _

lemma kk_le (m : ℕ) : 2 ^ kk m ≤ 2 * 3 ^ m := by
  have := Nat.pow_log_le_self 2 (x := 3 ^ m) (by positivity)
  rw [kk, pow_succ]; omega

lemma kk_unique {m k : ℕ} (h1 : 3 ^ m < 2 ^ k) (h2 : 2 ^ k ≤ 2 * 3 ^ m) : kk m = k := by
  have a1 := kk_lt m
  have a2 := kk_le m
  rcases lt_trichotomy (kk m) k with h | h | h
  · have : 2 ^ (kk m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this; omega
  · exact h
  · have : 2 ^ (k + 1) ≤ 2 ^ kk m := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this; omega

lemma kk_pos (m : ℕ) : 1 ≤ kk m := by simp [kk]

lemma kk_zero : kk 0 = 1 := kk_unique (by norm_num) (by norm_num)

lemma kk_one : kk 1 = 2 := kk_unique (by norm_num) (by norm_num)

lemma kk_succ (mi : ℕ) : kk (mi + 1) = kk mi + incr mi (kk mi) := by
  have a1 := kk_lt mi
  have a2 := kk_le mi
  unfold incr
  split_ifs with h
  · apply kk_unique h
    rw [pow_succ, pow_succ]; omega
  · rw [not_lt] at h
    apply kk_unique
    · rw [show kk mi + 2 = kk mi + 1 + 1 by ring, pow_succ, pow_succ, pow_succ] at *; omega
    · rw [show kk mi + 2 = kk mi + 1 + 1 by ring, pow_succ (2 : ℕ) (kk mi + 1)]; omega

lemma kk_mono {a b : ℕ} (h : a ≤ b) : kk a ≤ kk b := by
  unfold kk
  have := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_right (by norm_num : 0 < 3) h)
  omega

lemma kk_strict {a b : ℕ} (h : a < b) : kk a + a < kk b + b := by
  have := kk_mono h.le; omega

/-- below `kk mi` the power of two stays below `3^mi` -/
lemma pow_lt_of_lt_kk {mi x : ℕ} (hmi : 1 ≤ mi) (hx : x < kk mi) : 2 ^ x < 3 ^ mi := by
  have h1 : x ≤ Nat.log 2 (3 ^ mi) := by unfold kk at hx; omega
  have h2 : 2 ^ x ≤ 3 ^ mi :=
    le_trans (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_log_le_self 2 (by positivity))
  rcases h2.lt_or_eq with h | h
  · exact h
  · exfalso
    have h3 : 3 ^ mi % 2 = 1 := by rw [Nat.pow_mod]; simp
    rcases Nat.eq_zero_or_pos x with hx0 | hx0
    · subst hx0
      have : 3 ≤ 3 ^ mi := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ mi := Nat.pow_le_pow_right (by norm_num) hmi
      simp at h; omega
    · have : 2 ^ x % 2 = 0 := by
        obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        rw [pow_succ]; simp
      omega

lemma km_eq (m : ℕ) : km m = kk m := by
  unfold km kk
  have h : (1 : ℝ) + (m : ℝ) * Real.log 3 / Real.log 2
      = Real.logb ((2 : ℕ) : ℝ) ((3 ^ m : ℕ) : ℝ) + 1 := by
    rw [Real.logb, Nat.cast_pow, Real.log_pow]; push_cast; ring
  rw [h, Nat.floor_add_one, Real.natFloor_logb_natCast]
  apply Real.logb_nonneg
  · norm_num
  · have : (1 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    exact this

/-! ## r-values -/

/-- r-values with arbitrary positive gaps: `W t r D` (stage `t+1`, `D = d_1 + ... + d_t`). -/
def W : ℕ → ℕ → ℕ → Prop
  | 0, r, D => r = 1 ∧ D = 0
  | t + 1, r, D => ∃ r₀ D₀ j, W t r₀ D₀ ∧ 1 ≤ j ∧ r = 3 * r₀ + 2 ^ (D₀ + j) ∧ D = D₀ + j

/-- valid r-values: the partial sums stay below the thresholds `kk i`. -/
def V : ℕ → ℕ → ℕ → Prop
  | 0, r, D => r = 1 ∧ D = 0
  | t + 1, r, D =>
      ∃ r₀ D₀ j, V t r₀ D₀ ∧ 1 ≤ j ∧ D₀ + j < kk (t + 1) ∧ r = 3 * r₀ + 2 ^ (D₀ + j) ∧ D = D₀ + j

lemma V_W : ∀ t r D, V t r D → W t r D := by
  intro t
  induction t with
  | zero => intro r D h; exact h
  | succ t ih =>
    rintro r D ⟨r₀, D₀, j, hV, hj, _, hr, hD⟩
    exact ⟨r₀, D₀, j, ih _ _ hV, hj, hr, hD⟩

lemma W_odd : ∀ t r D, W t r D → r % 2 = 1 := by
  intro t
  induction t with
  | zero => rintro r D ⟨rfl, -⟩; rfl
  | succ t ih =>
    rintro r D ⟨r₀, D₀, j, hW, hj, hr, -⟩
    have h1 := ih _ _ hW
    obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (D₀ + j) := dvd_pow_self 2 (by omega)
    omega

lemma W_front : ∀ t r D, W (t + 1) r D →
    ∃ d1 r₁ D₁, 1 ≤ d1 ∧ W t r₁ D₁ ∧ r = 3 ^ (t + 1) + 2 ^ d1 * r₁ ∧ D = d1 + D₁ := by
  intro t
  induction t with
  | zero =>
    rintro r D ⟨r₀, D₀, j, ⟨rfl, rfl⟩, hj, rfl, rfl⟩
    exact ⟨j, 1, 0, hj, ⟨rfl, rfl⟩, by ring, by ring⟩
  | succ t ih =>
    rintro r D ⟨r₀, D₀, j, hW, hj, rfl, rfl⟩
    obtain ⟨d1, r₁, D₁, hd1, hW1, rfl, rfl⟩ := ih _ _ hW
    exact ⟨d1, 3 * r₁ + 2 ^ (D₁ + j), D₁ + j, hd1, ⟨r₁, D₁, j, hW1, hj, rfl, rfl⟩,
      by ring, by ring⟩

lemma peel_W : ∀ t r D, W t r D → ∀ dm, peel t r dm = dm - D := by
  intro t
  induction t with
  | zero => rintro r D ⟨-, rfl⟩ dm; simp [peel]
  | succ t ih =>
    intro r D hW dm
    obtain ⟨d1, r₁, D₁, hd1, hW1, rfl, rfl⟩ := W_front t r D hW
    have hodd := W_odd t r₁ D₁ hW1
    have hsub : 3 ^ (t + 1) + 2 ^ d1 * r₁ - 3 ^ (t + 1) = 2 ^ d1 * r₁ := by omega
    have hv : padicValNat 2 (2 ^ d1 * r₁) = d1 := by
      rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by omega)]
      simp
    simp only [peel]
    rw [hsub, hv, Nat.mul_div_cancel_left _ (by positivity), ih _ _ hW1]
    omega

lemma V_D_lt : ∀ t r D, V t r D → D < kk (t + 1) := by
  intro t
  induction t with
  | zero => rintro r D ⟨-, rfl⟩; exact kk_pos _
  | succ t _ =>
    rintro r D ⟨r₀, D₀, j, -, -, hlt, -, rfl⟩
    have := kk_mono (show t + 1 ≤ t + 1 + 1 by omega)
    omega

lemma V_bound : ∀ t r D, V t r D → r ≤ (t + 1) * 3 ^ (t + 1) := by
  intro t
  induction t with
  | zero => rintro r D ⟨rfl, -⟩; norm_num
  | succ t ih =>
    rintro r D ⟨r₀, D₀, j, hV, -, hlt, rfl, -⟩
    have h1 := ih _ _ hV
    have h2 := pow_lt_of_lt_kk (by omega) hlt
    rw [pow_succ 3 (t + 1)]
    nlinarith

/-! ## The algorithm computes exactly the valid r-values -/

lemma stage_spec : ∀ t, (stage t).2 = kk (t + 1) ∧ ∀ r, r ∈ (stage t).1 ↔ ∃ D, V t r D := by
  intro t
  induction t with
  | zero =>
    refine ⟨kk_one.symm, fun r => ?_⟩
    simp [stage, V]
  | succ t ih =>
    obtain ⟨hK, hL⟩ := ih
    refine ⟨?_, fun r => ?_⟩
    · simp only [stage]
      rw [hK, kk_succ (t + 1)]
    · simp only [stage, List.mem_flatMap, hK]
      constructor
      · rintro ⟨a, ha, hr⟩
        obtain ⟨D₀, hV⟩ := (hL a).1 ha
        have hp : peel (t + 1 - 1) a (kk (t + 1)) = kk (t + 1) - D₀ := by
          simpa using peel_W t a D₀ (V_W t a D₀ hV) (kk (t + 1))
        have hlt := V_D_lt t a D₀ hV
        simp only [children, hp, List.mem_map, List.mem_range'_1] at hr
        obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hr
        refine ⟨D₀ + j, a, D₀, j, hV, hj1, by omega, ?_, rfl⟩
        congr 2; omega
      · rintro ⟨D, r₀, D₀, j, hV, hj, hlt, rfl, rfl⟩
        refine ⟨r₀, (hL r₀).2 ⟨D₀, hV⟩, ?_⟩
        have hp : peel (t + 1 - 1) r₀ (kk (t + 1)) = kk (t + 1) - D₀ := by
          simpa using peel_W t r₀ D₀ (V_W t r₀ D₀ hV) (kk (t + 1))
        simp only [children, hp, List.mem_map, List.mem_range'_1]
        refine ⟨j, ⟨hj, by omega⟩, ?_⟩
        congr 2; omega

lemma mod_eq_iff (K m x n : ℕ) :
    n % 2 ^ K = ((-(x : ZMod (2 ^ K))) * ((3 : ZMod (2 ^ K)) ^ m)⁻¹).val ↔
      2 ^ K ∣ 3 ^ m * n + x := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have h3 : IsUnit ((3 : ZMod (2 ^ K)) ^ m) := by
    have : IsUnit ((3 : ℕ) : ZMod (2 ^ K)) :=
      (ZMod.isUnit_iff_coprime 3 (2 ^ K)).2 (Nat.Coprime.pow_right K (by norm_num))
    exact (by simpa using this : IsUnit (3 : ZMod (2 ^ K))).pow m
  have hu := ZMod.mul_inv_of_unit _ h3
  rw [← ZMod.val_natCast, (ZMod.val_injective _).eq_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [h]
    linear_combination (-(x : ZMod (2 ^ K))) * hu
  · intro h
    linear_combination (((3 : ZMod (2 ^ K)) ^ m)⁻¹) * h - (n : ZMod (2 ^ K)) * hu

lemma row_mem_mod (t n : ℕ) :
    n % 2 ^ kk (t + 1) ∈ row (t + 1) ↔ ∃ x D, V t x D ∧ 2 ^ kk (t + 1) ∣ 3 ^ (t + 1) * n + x := by
  obtain ⟨hK, hL⟩ := stage_spec t
  unfold row
  rw [if_neg (by omega), show t + 1 - 1 = t by omega, hK]
  simp only [List.mem_mergeSort, List.mem_map, hL]
  constructor
  · rintro ⟨x, ⟨D, hV⟩, hx⟩
    exact ⟨x, D, hV, (mod_eq_iff _ _ _ _).1 hx.symm⟩
  · rintro ⟨x, D, hV, hx⟩
    exact ⟨x, ⟨D, hV⟩, ((mod_eq_iff _ _ _ _).2 hx).symm⟩

lemma row_mem_lt (t a : ℕ) (h : a ∈ row (t + 1)) : a < 2 ^ kk (t + 1) := by
  obtain ⟨hK, hL⟩ := stage_spec t
  unfold row at h
  rw [if_neg (by omega), show t + 1 - 1 = t by omega, hK] at h
  simp only [List.mem_mergeSort, List.mem_map] at h
  obtain ⟨x, -, rfl⟩ := h
  have : NeZero (2 ^ kk (t + 1)) := ⟨by positivity⟩
  exact ZMod.val_lt _

/-! ## Trajectories -/

lemma s_two_pow (i u : ℕ) : s^[i] (2 ^ i * u) = u := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have : s (2 ^ (i + 1) * u) = 2 ^ i * u := by
      have e : 2 ^ (i + 1) * u = 2 * (2 ^ i * u) := by ring
      rw [e]; unfold s
      rw [if_pos (Nat.mul_mod_right 2 _), Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this, ih]

lemma s_odd {u : ℕ} (h : u % 2 = 1) : s u = 3 * u + 1 := by
  unfold s; rw [if_neg (by omega)]

lemma above {c mi n r w : ℕ} (h : 2 ^ c * w = 3 ^ mi * n + r) (hc : 2 ^ c < 3 ^ mi) (hn : 0 < n) :
    n < w := by
  have : 2 ^ c * n < 2 ^ c * w := by
    calc 2 ^ c * n < 3 ^ mi * n := Nat.mul_lt_mul_of_pos_right hc hn
      _ ≤ 3 ^ mi * n + r := Nat.le_add_right _ _
      _ = 2 ^ c * w := h.symm
  exact Nat.lt_of_mul_lt_mul_left this

/-- following the pattern of a valid r-value up to the `(t+1)`-th odd step -/
lemma fwd : ∀ t r D, V t r D → ∀ n, 0 < n → 2 ^ (D + 1) ∣ 3 ^ (t + 1) * n + r →
    2 ^ D * s^[t + 1 + D] n = 3 ^ (t + 1) * n + r ∧
      ∀ j, 0 < j → j ≤ t + 1 + D → n < s^[j] n := by
  intro t
  induction t with
  | zero =>
    rintro r D ⟨rfl, rfl⟩ n hn hdiv
    have hodd : n % 2 = 1 := by
      obtain ⟨k, hk⟩ := hdiv; omega
    refine ⟨?_, ?_⟩
    · simp [s_odd hodd]
    · intro j hj0 hj
      obtain rfl : j = 1 := by omega
      simp [s_odd hodd]; omega
  | succ t ih =>
    rintro r D ⟨r₀, D₀, j₀, hV, hj₀, hlt, rfl, rfl⟩ n hn hdiv
    set e := D₀ + j₀ with he
    set X := 3 ^ (t + 1) * n + r₀ with hX
    have hsplit : 3 ^ (t + 1 + 1) * n + (3 * r₀ + 2 ^ e) = 3 * X + 2 ^ e := by
      rw [hX]; ring
    rw [hsplit] at hdiv ⊢
    -- 2^e ∣ X
    have hdX : 2 ^ e ∣ X := by
      have h1 : 2 ^ e ∣ 3 * X + 2 ^ e := (pow_dvd_pow 2 (by omega)).trans hdiv
      have h2 : 2 ^ e ∣ 3 * X := (Nat.dvd_add_left (dvd_refl _)).1 h1
      exact (Nat.Coprime.pow_left e (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h2
    obtain ⟨u, hu⟩ := hdX
    have hu_odd : u % 2 = 1 := by
      have h1 : 2 ^ e * 2 ∣ 2 ^ e * (3 * u + 1) := by
        rw [← pow_succ]
        have : 3 * X + 2 ^ e = 2 ^ e * (3 * u + 1) := by rw [hu]; ring
        rw [← this]; exact hdiv
      have h2 := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
      omega
    obtain ⟨hI1, hI2⟩ := ih r₀ D₀ hV n hn ((pow_dvd_pow 2 (by omega)).trans ⟨u, hu⟩)
    have hmid : s^[t + 1 + D₀] n = 2 ^ j₀ * u := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ D₀ by positivity)
      rw [hI1, ← hX, hu, he, pow_add, mul_assoc]
    have key : ∀ i, i ≤ j₀ → s^[t + 1 + D₀ + i] n = 2 ^ (j₀ - i) * u := by
      intro i hi
      rw [show t + 1 + D₀ + i = i + (t + 1 + D₀) by ring, Function.iterate_add_apply, hmid,
        show 2 ^ j₀ * u = 2 ^ i * (2 ^ (j₀ - i) * u) by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi],
        s_two_pow]
    have hend : s^[t + 1 + D₀ + j₀] n = u := by simpa using key j₀ le_rfl
    have hlast : s^[t + 1 + 1 + e] n = 3 * u + 1 := by
      rw [show t + 1 + 1 + e = 1 + (t + 1 + D₀ + j₀) by omega, Function.iterate_add_apply, hend]
      simp [s_odd hu_odd]
    have hnu : n < u := by
      apply above (c := e) (mi := t + 1) (r := r₀)
      · rw [← hu]
      · exact pow_lt_of_lt_kk (by omega) hlt
      · exact hn
    refine ⟨?_, ?_⟩
    · rw [hlast, hu]; ring
    · intro j hj0 hj
      by_cases h1 : j ≤ t + 1 + D₀
      · exact hI2 j hj0 h1
      by_cases h2 : j ≤ t + 1 + D₀ + j₀
      · obtain ⟨i, rfl⟩ : ∃ i, j = t + 1 + D₀ + i := ⟨j - (t + 1 + D₀), by omega⟩
        rw [key i (by omega)]
        apply above (c := D₀ + i) (mi := t + 1) (r := r₀)
        · rw [show (3 : ℕ) ^ (t + 1) * n + r₀ = 2 ^ e * u from hu, ← mul_assoc, ← pow_add,
            show D₀ + i + (j₀ - i) = e by omega]
        · exact pow_lt_of_lt_kk (by omega) (by omega)
        · exact hn
      · obtain rfl : j = t + 1 + 1 + e := by omega
        rw [hlast]; omega

/-- a number of a listed class (stage `t+1`): no drop before step `kk (t+1) + (t+1)`, and the value there -/
lemma cls (t r D n : ℕ) (hV : V t r D) (hn : 0 < n) (hdiv : 2 ^ kk (t + 1) ∣ 3 ^ (t + 1) * n + r) :
    2 ^ kk (t + 1) * s^[kk (t + 1) + (t + 1)] n = 3 ^ (t + 1) * n + r ∧
      ∀ j, 0 < j → j < kk (t + 1) + (t + 1) → n < s^[j] n := by
  have hD := V_D_lt t r D hV
  set K := kk (t + 1) with hKdef
  obtain ⟨hF1, hF2⟩ := fwd t r D hV n hn ((pow_dvd_pow 2 (by omega)).trans hdiv)
  obtain ⟨w, hw⟩ := hdiv
  have hmid : s^[t + 1 + D] n = 2 ^ (K - D) * w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ D by positivity)
    rw [hF1, hw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hD.le]
  have key : ∀ i, i ≤ K - D → s^[t + 1 + D + i] n = 2 ^ (K - D - i) * w := by
    intro i hi
    rw [show t + 1 + D + i = i + (t + 1 + D) by ring, Function.iterate_add_apply, hmid,
      show 2 ^ (K - D) * w = 2 ^ i * (2 ^ (K - D - i) * w) by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi],
      s_two_pow]
  refine ⟨?_, ?_⟩
  · have := key (K - D) le_rfl
    rw [show t + 1 + D + (K - D) = K + (t + 1) by omega] at this
    rw [this, hw]; simp
  · intro j hj0 hj
    by_cases h1 : j ≤ t + 1 + D
    · exact hF2 j hj0 h1
    · obtain ⟨i, rfl⟩ : ∃ i, j = t + 1 + D + i := ⟨j - (t + 1 + D), by omega⟩
      rw [key i (by omega)]
      apply above (c := D + i) (mi := t + 1) (r := r)
      · rw [hw, ← mul_assoc, ← pow_add, show D + i + (K - D - i) = K by omega]
      · exact pow_lt_of_lt_kk (by omega) (by omega)
      · exact hn

lemma cls_stop (t r D n : ℕ) (hV : V t r D) (hn : (t + 1) * 3 ^ (t + 1) < n)
    (hdiv : 2 ^ kk (t + 1) ∣ 3 ^ (t + 1) * n + r) :
    s^[kk (t + 1) + (t + 1)] n < n := by
  obtain ⟨h1, -⟩ := cls t r D n hV (by omega) hdiv
  have hb := V_bound t r D hV
  have hk := kk_lt (t + 1)
  set w := s^[kk (t + 1) + (t + 1)] n
  have : 2 ^ kk (t + 1) * w < 2 ^ kk (t + 1) * n := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left this

/-- every odd number either lies in a listed class of some stage `≤ M`, or follows a valid pattern
up to its `(M+1)`-th odd step -/
lemma classify (n : ℕ) (hn : n % 2 = 1) : ∀ M,
    (∃ t, t < M ∧ ∃ r D, V t r D ∧ 2 ^ kk (t + 1) ∣ 3 ^ (t + 1) * n + r) ∨
      ∃ r D, V M r D ∧ 2 ^ (D + 1) ∣ 3 ^ (M + 1) * n + r := by
  intro M
  induction M with
  | zero =>
    right
    exact ⟨1, 0, ⟨rfl, rfl⟩, Nat.dvd_of_mod_eq_zero (by omega)⟩
  | succ M ih =>
    rcases ih with ⟨t, ht, h⟩ | ⟨r, D, hV, hdiv⟩
    · exact Or.inl ⟨t, by omega, h⟩
    by_cases hK : 2 ^ kk (M + 1) ∣ 3 ^ (M + 1) * n + r
    · exact Or.inl ⟨M, by omega, r, D, hV, hK⟩
    right
    have hr := W_odd M r D (V_W M r D hV)
    have hX0 : 3 ^ (M + 1) * n + r ≠ 0 := by omega
    obtain ⟨e, u, hu_odd, hX⟩ := Nat.exists_eq_two_pow_mul_odd hX0
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu_odd
    have hDe : D + 1 ≤ e := by
      rw [hX] at hdiv
      have hc : Nat.Coprime (2 ^ (D + 1)) u :=
        Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hu_odd)
      have := hc.dvd_of_dvd_mul_right hdiv
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
    have heK : e < kk (M + 1) := by
      by_contra hc
      rw [not_lt] at hc
      exact hK (by rw [hX]; exact (pow_dvd_pow 2 hc).trans (dvd_mul_right _ _))
    refine ⟨3 * r + 2 ^ e, e, ⟨r, D, e - D, hV, by omega, by omega, ?_, by omega⟩, ?_⟩
    · rw [show D + (e - D) = e by omega]
    · obtain ⟨q, hq⟩ : ∃ q, 3 * u + 1 = 2 * q := ⟨(3 * u + 1) / 2, by omega⟩
      refine ⟨q, ?_⟩
      calc 3 ^ (M + 1 + 1) * n + (3 * r + 2 ^ e) = 3 * (3 ^ (M + 1) * n + r) + 2 ^ e := by ring
        _ = 3 * (2 ^ e * u) + 2 ^ e := by rw [hX]
        _ = 2 ^ e * (3 * u + 1) := by ring
        _ = 2 ^ e * (2 * q) := by rw [hq]
        _ = 2 ^ (e + 1) * q := by ring

lemma s_iter_one (n : ℕ) : s^[1] n = s n := rfl

/-! ## Main theorem -/

lemma part2 (m n : ℕ) (hn : 0 < n) (h : n % 2 ^ km m ∈ row m) (j : ℕ) (hj0 : 0 < j)
    (hj : j < km m + m) : n < s^[j] n := by
  rw [km_eq] at h hj
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [kk_zero] at hj; omega
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    obtain ⟨x, D, hV, hdiv⟩ := (row_mem_mod t n).1 h
    exact (cls t x D n hV hn hdiv).2 j hj0 hj

lemma part1 (m a : ℕ) : a ∈ row m ↔
    (a < 2 ^ km m ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 ^ km m = a → IsStoppingTime n (km m + m)) := by
  rw [km_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hrow : row 0 = [0] := by simp [row]
    rw [hrow, kk_zero, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨by norm_num, 1, fun n hn hmod => ⟨?_, ?_⟩⟩
      · simp only [Nat.add_zero, pow_one] at hmod ⊢
        rw [s_iter_one]; unfold s; rw [if_pos hmod]; omega
      · intro j hj
        obtain rfl : j = 0 := by omega
        simp
    · rintro ⟨ha, N, hN⟩
      have h := (hN (a + 2 * (N + 1)) (by omega) (by simp at ha ⊢; omega)).1
      simp only [Nat.add_zero, s_iter_one] at h
      by_contra hne
      have hodd : (a + 2 * (N + 1)) % 2 = 1 := by simp at ha; omega
      rw [s_odd hodd] at h; omega
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    set K := kk (t + 1) with hKdef
    constructor
    · intro ha
      refine ⟨row_mem_lt t a ha, (t + 1) * 3 ^ (t + 1) + 1, fun n hN hmod => ?_⟩
      have hmem : n % 2 ^ K ∈ row (t + 1) := by rw [hmod]; exact ha
      obtain ⟨x, D, hV, hdiv⟩ := (row_mem_mod t n).1 hmem
      refine ⟨cls_stop t x D n hV (by omega) hdiv, fun j hj => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · exact not_lt.2 ((cls t x D n hV (by omega) hdiv).2 j hj0 hj).le
    · rintro ⟨ha, N, hN⟩
      set n := a + 2 ^ K * (N + (t + 1) * 3 ^ (t + 1) + 1) with hndef
      have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      have hnbig : (t + 1) * 3 ^ (t + 1) < n := by
        have : N + (t + 1) * 3 ^ (t + 1) + 1 ≤ 2 ^ K * (N + (t + 1) * 3 ^ (t + 1) + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hnN : N ≤ n := by
        have : N + (t + 1) * 3 ^ (t + 1) + 1 ≤ 2 ^ K * (N + (t + 1) * 3 ^ (t + 1) + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hmod : n % 2 ^ K = a := by
        rw [hndef, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      obtain ⟨hlt, hmin⟩ := hN n hnN hmod
      have hn0 : 0 < n := by omega
      have hKpos := kk_pos (t + 1)
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · exfalso
        apply hmin 1 (by omega)
        rw [s_iter_one]; unfold s; rw [if_pos hev]; omega
      rcases classify n hodd (K + (t + 1)) with ⟨t', ht', r, D, hV, hdiv⟩ | ⟨r, D, hV, hdiv⟩
      · rcases lt_trichotomy t' t with hlt' | heq | hgt
        · exfalso
          have hs := cls_stop t' r D n hV (by
            have : (t' + 1) * 3 ^ (t' + 1) ≤ (t + 1) * 3 ^ (t + 1) :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
            omega) hdiv
          have hst := kk_strict (show t' + 1 < t + 1 by omega)
          exact hmin _ hst hs
        · subst heq
          rw [← hmod]
          exact (row_mem_mod t' n).2 ⟨r, D, hV, hdiv⟩
        · exfalso
          have hst := kk_strict (show t + 1 < t' + 1 by omega)
          have := (cls t' r D n hV hn0 hdiv).2 (K + (t + 1)) (by omega) hst
          omega
      · exfalso
        have := (fwd _ r D hV n hn0 hdiv).2 (K + (t + 1)) (by omega) (by omega)
        omega

end OMA.P_mo_504279

theorem OMA.solution : type_of% @OMA.S_mo_504279.main :=
  ⟨OMA.P_mo_504279.part1, OMA.P_mo_504279.part2⟩
