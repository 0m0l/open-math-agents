import OMAReductions.R_mse_1426354_R1_H2_R1

-- Step mse-1426354.R1.H2.R1.H1: hypothesis H1 of reduction mse-1426354.R1.H2.R1
-- Credit: @JieMing-0625
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 5040 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n

section Mse1426354Finite

open Real
open Finset
open OMA.S_mse_1426354

lemma exp_upper_scaled (q M : ℚ) (h0 : 0 ≤ q) (hq : q ≤ 16)
    (hcert : (((∑ m ∈ Finset.range 8, ((q : ℝ) / 16) ^ m / (m.factorial : ℝ)) +
      ((q : ℝ) / 16) ^ 8 * (8 + 1) / ((Nat.factorial 8 : ℝ) * 8)) ^ 16) ≤ (M : ℝ)) :
    Real.exp (q : ℝ) ≤ (M : ℝ) := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h0
  have hxq0 : 0 ≤ (q : ℝ) / 16 := div_nonneg hq0 (by norm_num)
  have hq16 : (q : ℝ) ≤ 16 := by exact_mod_cast hq
  have hxq1 : (q : ℝ) / 16 ≤ 1 := by linarith
  have hb := Real.exp_bound' (x := (q : ℝ) / 16) hxq0 hxq1 (n := 8) (by norm_num)
  have hpow := pow_le_pow_left₀ (Real.exp_pos ((q : ℝ) / 16)).le hb 16
  calc
    Real.exp (q : ℝ) = Real.exp (16 * ((q : ℝ) / 16)) := by congr 1; ring
    _ = Real.exp ((q : ℝ) / 16) ^ 16 := Real.exp_nat_mul ((q : ℝ) / 16) 16
    _ ≤ (((∑ m ∈ Finset.range 8, ((q : ℝ) / 16) ^ m / (m.factorial : ℝ)) +
      ((q : ℝ) / 16) ^ 8 * (8 + 1) / ((Nat.factorial 8 : ℝ) * 8)) ^ 16) := by
      simpa using hpow
    _ ≤ (M : ℝ) := hcert

lemma exp_lower_of_cert (q E : ℚ) (k : ℕ) (h0 : 0 ≤ q)
    (hcert : (E : ℝ) ≤ ∑ i ∈ Finset.range k, ((q : ℝ) ^ i / (i.factorial : ℝ))) :
    (E : ℝ) ≤ Real.exp (q : ℝ) := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h0
  exact hcert.trans (Real.sum_le_exp_of_nonneg hq0 k)

lemma harmonic_mono {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  induction h with
  | refl => exact le_rfl
  | step h ih =>
      rw [harmonic_succ]
      exact le_trans ih (le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _)))

def sigF (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (Nat.sqrt n + 1),
    if d = 0 ∨ ¬ d ∣ n then 0
    else if d * d = n then d else d + n / d

lemma sigF_eq_sigma (n : ℕ) (hn : 1 ≤ n) :
    sigF n = ArithmeticFunction.sigma 1 n := by
  classical
  have hn0 : n ≠ 0 := by omega
  let s := Nat.sqrt n
  let T : Finset ℕ := (Finset.range (s + 1)).filter (fun d => d ≠ 0 ∧ d ∣ n)
  let piece : ℕ → Finset ℕ := fun d =>
    if d * d = n then {d} else {d, n / d}
  have hTmem : ∀ d ∈ T, d ≠ 0 ∧ d ∣ n ∧ d ≤ s := by
    intro d hd
    simp only [T, Finset.mem_filter, Finset.mem_range] at hd
    exact ⟨hd.2.1, hd.2.2, by omega⟩
  have hpiece_sum : ∀ d ∈ T,
      ∑ x ∈ piece d, x = if d * d = n then d else d + n / d := by
    intro d hd
    obtain ⟨hd0, hdv, hdle⟩ := hTmem d hd
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hdv
    unfold piece
    by_cases hsq : d * d = n
    · simp [hsq]
    · have hne : n / d ≠ d := by
        intro h
        have hdd : d * d = n := by
          have htmp := hdmul
          rw [h] at htmp
          exact htmp
        exact hsq hdd
      have hne' : d ≠ n / d := Ne.symm hne
      rw [if_neg hsq]
      rw [if_neg hsq]
      rw [Finset.sum_pair (f := fun x : ℕ => x) hne']
  have hsigT : sigF n =
      ∑ d ∈ T, (if d * d = n then d else d + n / d) := by
    unfold sigF
    trans ∑ d ∈ Finset.range (s + 1),
        (if d ∈ T then (if d * d = n then d else d + n / d) else 0)
    · apply Finset.sum_congr rfl
      intro d hd
      by_cases h0 : d = 0
      · have : d ∉ T := by simp [T, h0]
        simp [h0, this]
      · by_cases hdv : d ∣ n
        · have hdlt : d < s + 1 := Finset.mem_range.mp hd
          have hmem : d ∈ T := by simp [T, h0, hdv, show d ≤ s by omega]
          simp [h0, hdv, hmem]
        · have hnot : d ∉ T := by simp [T, h0, hdv]
          simp [h0, hdv, hnot]
    · rw [← Finset.sum_filter]
      congr 1
      ext d
      simp [T]
  have hlarge : ∀ d ∈ T, d * d ≠ n → s < n / d := by
    intro d hd hsq
    obtain ⟨hd0, hdv, hdle⟩ := hTmem d hd
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hdv
    have hsn : s * s ≤ n := by simpa [s] using Nat.sqrt_le n
    by_contra hle
    have hle' : n / d ≤ s := le_of_not_gt hle
    have h1 : d * (n / d) ≤ d * s := Nat.mul_le_mul_left d hle'
    have h2 : d * s ≤ s * s := Nat.mul_le_mul_right s hdle
    have hds : d = s := by
      have heq : d * s = s * s := by omega
      have hs0 : s ≠ 0 := by
        intro hs0
        have : n = 0 := by
          have := hdmul
          omega
        omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs0) (by simpa [mul_comm] using heq)
    have hnd : n / d = s := by
      have heq : d * (n / d) = d * s := by omega
      exact Nat.eq_of_mul_eq_mul_left hdpos heq
    apply hsq
    have htmp : d * (n / d) = n := hdmul
    rw [hnd, hds] at htmp
    simpa [hds] using htmp
  have hUnion : T.biUnion piece = n.divisors := by
    ext x
    simp only [Finset.mem_biUnion, Nat.mem_divisors]
    constructor
    · rintro ⟨d, hd, hx⟩
      obtain ⟨hd0, hdv, hdle⟩ := hTmem d hd
      refine ⟨?_, hn0⟩
      unfold piece at hx
      by_cases hsq : d * d = n
      · simp [hsq] at hx
        subst x
        exact ⟨d, hsq.symm⟩
      · simp [hsq] at hx
        rcases hx with rfl | rfl
        · exact hdv
        · exact ⟨d, by rw [mul_comm, Nat.mul_div_cancel' hdv]⟩
    · rintro ⟨hxdv, -⟩
      have hxne : x ≠ 0 := by
        intro hx0
        subst x
        rcases hxdv with ⟨k, hk⟩
        simp at hk
        omega
      have hxpos : 0 < x := Nat.pos_of_ne_zero hxne
      rcases hxdv with ⟨k, hk⟩
      have hxdv' : x ∣ n := ⟨k, hk⟩
      by_cases hxle : x ≤ s
      · refine ⟨x, ?_, ?_⟩
        · simp [T, hxne, hxdv', show x < s + 1 by omega]
        · unfold piece
          by_cases hsq : x * x = n
          · simp [hsq]
          · simp [hsq]
      · have hsx : s < x := lt_of_not_ge hxle
        let d := n / x
        have hkpos : 0 < k := by
          by_contra hk0
          have hkz : k = 0 := by omega
          subst k
          simp at hk
          omega
        have hd_eq : d = k := by
          have hk' : n = x * k := hk
          dsimp [d]
          rw [hk']
          exact Nat.mul_div_cancel_left k hxpos
        have hdvd : d ∣ n := by
          rw [hd_eq]
          refine ⟨x, ?_⟩
          rw [hk, mul_comm]
        have hdpos : 0 < d := by omega
        have hdne : d ≠ 0 := by omega
        have hdle : d ≤ s := by
          have hxlt : n < x * x := Nat.sqrt_lt.mp (by simpa [s] using hsx)
          have hkx : k < x := by
            have : x * k < x * x := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          have hkk : k * k ≤ n := by
            have h1 : k * k ≤ x * k := Nat.mul_le_mul_right k (le_of_lt hkx)
            omega
          have : d * d ≤ n := by rw [hd_eq]; exact hkk
          exact Nat.le_sqrt.mpr (by simpa [s] using this)
        have hdxmul : d * x = n := by
          rw [hd_eq, mul_comm]
          exact hk.symm
        have hsq : d * d ≠ n := by
          intro hsq
          have hdx : d = x := by
            have : d * d = d * x := by omega
            exact Nat.eq_of_mul_eq_mul_left hdpos this
          omega
        refine ⟨d, ?_, ?_⟩
        · simp [T, hdne, hdvd, show d < s + 1 by omega]
        · have hnd : n / d = x := by
            rw [← hdxmul]
            exact Nat.mul_div_cancel_left x hdpos
          unfold piece
          simp [hsq, hnd]
  have hpairs : Set.PairwiseDisjoint (↑T) piece := by
    intro d hd e he hde
    rw [Function.onFun]
    apply Finset.disjoint_left.mpr
    intro z hzd hze
    obtain ⟨hd0, hdv, hdle⟩ := hTmem d hd
    obtain ⟨he0, hev, hele⟩ := hTmem e he
    have hz_d : z = d ∨ (d * d ≠ n ∧ z = n / d) := by
      unfold piece at hzd
      by_cases hsq : d * d = n
      · simp [hsq] at hzd; exact Or.inl hzd
      · simp [hsq] at hzd
        rcases hzd with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hsq, h⟩
    have hz_e : z = e ∨ (e * e ≠ n ∧ z = n / e) := by
      unfold piece at hze
      by_cases hsq : e * e = n
      · simp [hsq] at hze; exact Or.inl hze
      · simp [hsq] at hze
        rcases hze with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hsq, h⟩
    have hcases : (z = d ∨ (d * d ≠ n ∧ z = n / d)) ∧
        (z = e ∨ (e * e ≠ n ∧ z = n / e)) := ⟨hz_d, hz_e⟩
    rcases hz_d with hzd_eq | ⟨hdns, hzd_eq⟩
    · subst z
      rcases hz_e with hze_eq | ⟨hens, hze_eq⟩
      · exact hde (by omega)
      · have hlarge_e := hlarge e he hens
        have : d ≤ s := hdle
        omega
    · rcases hz_e with hze_eq | ⟨hens, hze_eq⟩
      · have hlarge_d := hlarge d hd hdns
        omega
      · have hlarge_d := hlarge d hd hdns
        have hlarge_e := hlarge e he hens
        have hdvd0 : d ≠ 0 := hd0
        have hevd0 : e ≠ 0 := he0
        have hdx : d * (n / d) = n := Nat.mul_div_cancel' hdv
        have hex : e * (n / e) = n := Nat.mul_div_cancel' hev
        have hq : n / d = n / e := hzd_eq.symm.trans hze_eq
        have hdeq : d = e := by
          have heq : d * (n / e) = e * (n / e) := by
            calc d * (n / e) = d * (n / d) := by rw [hq]
            _ = n := hdx
            _ = e * (n / e) := hex.symm
          exact Nat.eq_of_mul_eq_mul_right (by have := hlarge_e; omega) heq
        exact hde hdeq
  have hsumU : ∑ d ∈ T, (if d * d = n then d else d + n / d) =
      ∑ x ∈ T.biUnion piece, x := by
    rw [Finset.sum_biUnion hpairs]
    apply Finset.sum_congr rfl
    intro d hd
    exact (hpiece_sum d hd).symm
  calc
    sigF n = ∑ d ∈ T, (if d * d = n then d else d + n / d) := hsigT
    _ = ∑ x ∈ T.biUnion piece, x := hsumU
    _ = ∑ x ∈ n.divisors, x := by rw [hUnion]
    _ = ArithmeticFunction.sigma 1 n := by rw [ArithmeticFunction.sigma_one_apply]

def blockChk (lo hi E H0 L : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun i =>
    let n := lo + i
    decide (100000 * sigF n ≤ 100 * H0 + E * L * (n + 1))

lemma blockChk_sound {lo hi E H0 L n : ℕ}
    (h : blockChk lo hi E H0 L = true) (hnlo : lo ≤ n) (hnhi : n ≤ hi) :
    100000 * sigF n ≤ 100 * H0 + E * L * (n + 1) := by
  simp only [blockChk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hidx : lo + (n - lo) = n := by omega
  simpa [hidx] using h (n - lo) (by omega)

def pointChk (n E H0 L : ℕ) : Bool :=
  decide (100000 * sigF n ≤ 100 * H0 + E * L)

lemma lower_bound_of_consts (lo : ℕ) (hlo1 : 1 ≤ lo) (c : ℚ) (E H0 L : ℝ)
    (hc : (c : ℝ) ≤ Real.eulerMascheroniSeq lo)
    (hE : E ≤ Real.exp (c : ℝ))
    (hH0c : H0 - (c : ℝ) ≤ Real.log ((lo : ℝ) + 1))
    (hHL : Real.exp L ≤ H0)
    (hE0 : 0 ≤ E) (hL0 : 0 ≤ L)
    {n : ℕ} (hnlo : lo ≤ n) (hn5040 : n ≤ 5040) :
    H0 + E * L * ((n : ℝ) + 1) ≤ upperBound n := by
  have hn1 : 1 ≤ n := le_trans hlo1 hnlo
  have hseq : (c : ℝ) ≤ Real.eulerMascheroniSeq n := by
    have hmono : Real.eulerMascheroniSeq lo ≤ Real.eulerMascheroniSeq n :=
      Real.strictMono_eulerMascheroniSeq.monotone hnlo
    exact hc.trans hmono
  have hseq' : (c : ℝ) ≤ (harmonic n : ℝ) - Real.log ((n : ℝ) + 1) := by
    simpa [Real.eulerMascheroniSeq] using hseq
  have hlopos : (0 : ℝ) < (lo : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (lo : ℝ) := Nat.cast_nonneg lo
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hlogN : Real.log ((lo : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) := by
    apply Real.log_le_log hlopos
    have hnloR : (lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
    linarith
  have hH0Hn : H0 ≤ (harmonic n : ℝ) := by
    have hH0c' : H0 - (c : ℝ) ≤ Real.log ((lo : ℝ) + 1) := hH0c
    linarith
  have hpos : 0 < (harmonic n : ℝ) := by
    have h := log_add_one_le_harmonic n
    have hlogpos : 0 < Real.log ((n : ℝ) + 1) := by
      apply Real.log_pos
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h' : Real.log ((n : ℝ) + 1) ≤ (harmonic n : ℝ) := by simpa using h
    linarith
  have hLlog : L ≤ Real.log (harmonic n : ℝ) :=
    (Real.le_log_iff_exp_le hpos).mpr (hHL.trans hH0Hn)
  have hExp : E * ((n : ℝ) + 1) ≤ Real.exp (harmonic n : ℝ) := by
    have hclog : Real.log ((n : ℝ) + 1) + (c : ℝ) ≤ (harmonic n : ℝ) := by
      linarith [hseq']
    have hmono := Real.exp_le_exp.mpr hclog
    have hexpadd : Real.exp (Real.log ((n : ℝ) + 1) + (c : ℝ)) =
        ((n : ℝ) + 1) * Real.exp (c : ℝ) := by
      rw [Real.exp_add, Real.exp_log hnpos]
    have hmono' : ((n : ℝ) + 1) * Real.exp (c : ℝ) ≤ Real.exp (harmonic n : ℝ) := by
      rw [← hexpadd]
      exact hmono
    have hcE : E * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * Real.exp (c : ℝ) := by
      calc
        E * ((n : ℝ) + 1) = ((n : ℝ) + 1) * E := by ring
        _ ≤ ((n : ℝ) + 1) * Real.exp (c : ℝ) :=
          mul_le_mul_of_nonneg_left hE hnpos.le
    exact hcE.trans hmono'
  have htail : E * L * ((n : ℝ) + 1) ≤
      Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
    have hm := mul_le_mul hExp hLlog hL0 (Real.exp_pos _).le
    calc
      E * L * ((n : ℝ) + 1) = (E * ((n : ℝ) + 1)) * L := by ring
      _ ≤ Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := hm
  have hub : upperBound n = (harmonic n : ℝ) + tailTerm n := by
    simp [upperBound, hn5040]
  calc
    H0 + E * L * ((n : ℝ) + 1)
        ≤ (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
      linarith [hH0Hn, htail]
    _ = upperBound n := by rw [hub]; simp [tailTerm]

lemma point_bound (n : ℕ) (hn1 : 1 ≤ n) (hn5040 : n ≤ 5040)
    (E H0 L : ℝ)
    (hH0 : H0 ≤ (harmonic n : ℝ))
    (hE : E ≤ Real.exp H0)
    (hHL : Real.exp L ≤ H0)
    (hL0 : 0 ≤ L)
    (hσ : (ArithmeticFunction.sigma 1 n : ℝ) ≤ H0 + E * L) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  have hpos : 0 < (harmonic n : ℝ) := by
    have h := log_add_one_le_harmonic n
    have hlogpos : 0 < Real.log ((n : ℝ) + 1) := by
      apply Real.log_pos
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h' : Real.log ((n : ℝ) + 1) ≤ (harmonic n : ℝ) := by simpa using h
    linarith
  have hLlog : L ≤ Real.log (harmonic n : ℝ) :=
    (Real.le_log_iff_exp_le hpos).mpr (hHL.trans hH0)
  have hExp : E ≤ Real.exp (harmonic n : ℝ) :=
    hE.trans (Real.exp_le_exp.mpr hH0)
  have htail : E * L ≤ Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
    exact mul_le_mul hExp hLlog hL0 (Real.exp_pos _).le
  have hub : upperBound n = (harmonic n : ℝ) + tailTerm n := by
    simp [upperBound, hn5040]
  calc
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ H0 + E * L := hσ
    _ ≤ (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
      linarith [hH0, htail]
    _ = upperBound n := by rw [hub]; simp [tailTerm]

lemma euler_lower_cert (n : ℕ) (hn1 : 1 ≤ n) (c : ℚ)
    (hq0 : 0 ≤ harmonic n - c)
    (hcert : ((n : ℚ) + 1) < ∑ i ∈ Finset.range 14, (((harmonic n) - c) ^ i / (i.factorial : ℚ))) :
    c < Real.eulerMascheroniSeq n := by
  have hq0R : (0 : ℝ) ≤ (((harmonic n) - c : ℚ) : ℝ) := by exact_mod_cast hq0
  have hcertR : (((n : ℚ) + 1 : ℚ) : ℝ) <
      (∑ i ∈ Finset.range 14, (((harmonic n) - c) ^ i / (i.factorial : ℚ)) : ℝ) := by
    exact_mod_cast hcert
  have hsum : (∑ i ∈ Finset.range 14, (((harmonic n) - c) ^ i / (i.factorial : ℚ)) : ℝ) ≤
      Real.exp ((((harmonic n) - c : ℚ) : ℝ)) := by
    simpa using Real.sum_le_exp_of_nonneg hq0R 14
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hle : ((n : ℝ) + 1) < Real.exp ((((harmonic n) - c : ℚ) : ℝ)) := by
    have hncast : (((n : ℚ) + 1 : ℚ) : ℝ) = (n : ℝ) + 1 := by norm_num
    rw [hncast] at hcertR
    exact lt_of_lt_of_le hcertR hsum
  have hcast : Real.exp ((((harmonic n) - c : ℚ) : ℝ)) =
      Real.exp ((harmonic n : ℝ) - (c : ℝ)) := by
    rw [Rat.cast_sub]
  rw [hcast] at hle
  have hlog_lt : Real.log ((n : ℝ) + 1) < (harmonic n : ℝ) - (c : ℝ) :=
    (Real.log_lt_iff_lt_exp hnpos).mpr hle
  rw [Real.eulerMascheroniSeq]
  linarith

lemma c20 : (11 / 20 : ℚ) < Real.eulerMascheroniSeq 20 := by
  apply euler_lower_cert 20 (by norm_num) (11 / 20)
  · norm_num [harmonic, Finset.sum_range_succ]
  · norm_num [harmonic, Finset.sum_range_succ, Nat.factorial]

lemma c50 : (14 / 25 : ℚ) < Real.eulerMascheroniSeq 50 := by
  apply euler_lower_cert 50 (by norm_num) (14 / 25)
  · norm_num [harmonic, Finset.sum_range_succ]
  · norm_num [harmonic, Finset.sum_range_succ, Nat.factorial]

lemma c100 : (4 / 7 : ℚ) < Real.eulerMascheroniSeq 100 := by
  apply euler_lower_cert 100 (by norm_num) (4 / 7)
  · norm_num [harmonic, Finset.sum_range_succ]
  · norm_num [harmonic, Finset.sum_range_succ, Nat.factorial]

lemma exp_c20_lower : ((1733 : ℚ) / 1000 : ℝ) ≤ Real.exp ((11 / 20 : ℚ) : ℝ) := by
  have h := exp_lower_of_cert (q := (11 / 20 : ℚ)) (E := (1733 : ℚ) / 1000) (k := 14) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  norm_num at h ⊢
  exact h

lemma exp_c50_lower : ((1750 : ℚ) / 1000 : ℝ) ≤ Real.exp ((14 / 25 : ℚ) : ℝ) := by
  have h := exp_lower_of_cert (q := (14 / 25 : ℚ)) (E := (1750 : ℚ) / 1000) (k := 14) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  norm_num at h ⊢
  exact h

lemma exp_c100_lower : ((1770 : ℚ) / 1000 : ℝ) ≤ Real.exp ((4 / 7 : ℚ) : ℝ) := by
  have h := exp_lower_of_cert (q := (4 / 7 : ℚ)) (E := (1770 : ℚ) / 1000) (k := 14) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  norm_num at h ⊢
  exact h

lemma finish_block (lo hi E H0 L : ℕ) (c : ℚ) (hlo1 : 1 ≤ lo)
    (hc : (c : ℝ) ≤ Real.eulerMascheroniSeq lo)
    (hE : (E : ℝ) / 1000 ≤ Real.exp (c : ℝ))
    (hH0c : (H0 : ℝ) / 1000 - (c : ℝ) ≤ Real.log ((lo : ℝ) + 1))
    (hHL : Real.exp ((L : ℝ) / 100) ≤ (H0 : ℝ) / 1000)
    (hhi : hi ≤ 5040)
    (hchk : blockChk lo hi E H0 L = true) :
    ∀ n : ℕ, lo ≤ n → n ≤ hi →
      (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  intro n hnlo hnhi
  have hll := lower_bound_of_consts lo hlo1 c ((E : ℝ) / 1000) ((H0 : ℝ) / 1000) ((L : ℝ) / 100)
    hc hE hH0c hHL (div_nonneg (Nat.cast_nonneg E) (by norm_num)) (div_nonneg (Nat.cast_nonneg L) (by norm_num)) hnlo (le_trans hnhi hhi)
  have hnat := blockChk_sound hchk hnlo hnhi
  rw [sigF_eq_sigma n (le_trans hlo1 hnlo)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 n : ℝ) ≤
      (100 : ℝ) * (H0 : ℝ) + (E : ℝ) * (L : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 n : ℝ) ≤
      (H0 : ℝ) / 1000 + (E : ℝ) / 1000 * ((L : ℝ) / 100) * ((n : ℝ) + 1) := by
    have hright : (H0 : ℝ) / 1000 + (E : ℝ) / 1000 * ((L : ℝ) / 100) * ((n : ℝ) + 1)
        = ((100 : ℝ) * (H0 : ℝ) + (E : ℝ) * (L : ℝ) * ((n : ℝ) + 1)) / 100000 := by
      ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact hσ.trans hll

lemma block_20_23 : ∀ n : ℕ, 20 ≤ n → n ≤ 23 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 20 23 1733 3594 125 (11 / 20 : ℚ) (by norm_num)
  · exact c20.le
  · exact exp_c20_lower
  · have hq : Real.exp ((((( 3594 : ℚ) / 1000) - (11 / 20 : ℚ)) : ℚ) : ℝ) ≤ (21 : ℚ) := by
      apply exp_upper_scaled (q := ((( 3594 : ℚ) / 1000) - (11 / 20 : ℚ))) (M := ((21 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 21)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((125 : ℚ) / 100)) (M := ((3594 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_24_35 : ∀ n : ℕ, 24 ≤ n → n ≤ 35 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 24 35 1733 3768 130 (11 / 20 : ℚ) (by norm_num)
  · exact c20.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (20 : ℕ) ≤ 24))
  · exact exp_c20_lower
  · have hq : Real.exp ((((( 3768 : ℚ) / 1000) - (11 / 20 : ℚ)) : ℚ) : ℝ) ≤ (25 : ℚ) := by
      apply exp_upper_scaled (q := ((( 3768 : ℚ) / 1000) - (11 / 20 : ℚ))) (M := ((25 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 25)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((130 : ℚ) / 100)) (M := ((3768 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_36_47 : ∀ n : ℕ, 36 ≤ n → n ≤ 47 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 36 47 1733 4160 140 (11 / 20 : ℚ) (by norm_num)
  · exact c20.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (20 : ℕ) ≤ 36))
  · exact exp_c20_lower
  · have hq : Real.exp ((((( 4160 : ℚ) / 1000) - (11 / 20 : ℚ)) : ℚ) : ℝ) ≤ (37 : ℚ) := by
      apply exp_upper_scaled (q := ((( 4160 : ℚ) / 1000) - (11 / 20 : ℚ))) (M := ((37 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 37)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((140 : ℚ) / 100)) (M := ((4160 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_48_49 : ∀ n : ℕ, 48 ≤ n → n ≤ 49 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 48 49 1733 4441 145 (11 / 20 : ℚ) (by norm_num)
  · exact c20.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (20 : ℕ) ≤ 48))
  · exact exp_c20_lower
  · have hq : Real.exp ((((( 4441 : ℚ) / 1000) - (11 / 20 : ℚ)) : ℚ) : ℝ) ≤ (49 : ℚ) := by
      apply exp_upper_scaled (q := ((( 4441 : ℚ) / 1000) - (11 / 20 : ℚ))) (M := ((49 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 49)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((145 : ℚ) / 100)) (M := ((4441 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_50_59 : ∀ n : ℕ, 50 ≤ n → n ≤ 59 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 50 59 1750 4491 150 (14 / 25 : ℚ) (by norm_num)
  · exact c50.le
  · exact exp_c50_lower
  · have hq : Real.exp ((((( 4491 : ℚ) / 1000) - (14 / 25 : ℚ)) : ℚ) : ℝ) ≤ (51 : ℚ) := by
      apply exp_upper_scaled (q := ((( 4491 : ℚ) / 1000) - (14 / 25 : ℚ))) (M := ((51 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 51)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((150 : ℚ) / 100)) (M := ((4491 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_60_99 : ∀ n : ℕ, 60 ≤ n → n ≤ 99 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 60 99 1750 4670 154 (14 / 25 : ℚ) (by norm_num)
  · exact c50.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (50 : ℕ) ≤ 60))
  · exact exp_c50_lower
  · have hq : Real.exp ((((( 4670 : ℚ) / 1000) - (14 / 25 : ℚ)) : ℚ) : ℝ) ≤ (61 : ℚ) := by
      apply exp_upper_scaled (q := ((( 4670 : ℚ) / 1000) - (14 / 25 : ℚ))) (M := ((61 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 61)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((154 : ℚ) / 100)) (M := ((4670 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_100_119 : ∀ n : ℕ, 100 ≤ n → n ≤ 119 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 100 119 1770 5186 160 (4 / 7 : ℚ) (by norm_num)
  · exact c100.le
  · exact exp_c100_lower
  · have hq : Real.exp ((((( 5186 : ℚ) / 1000) - (4 / 7 : ℚ)) : ℚ) : ℝ) ≤ (101 : ℚ) := by
      apply exp_upper_scaled (q := ((( 5186 : ℚ) / 1000) - (4 / 7 : ℚ))) (M := ((101 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 101)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((160 : ℚ) / 100)) (M := ((5186 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_120_179 : ∀ n : ℕ, 120 ≤ n → n ≤ 179 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 120 179 1770 5367 166 (4 / 7 : ℚ) (by norm_num)
  · exact c100.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (100 : ℕ) ≤ 120))
  · exact exp_c100_lower
  · have hq : Real.exp ((((( 5367 : ℚ) / 1000) - (4 / 7 : ℚ)) : ℚ) : ℝ) ≤ (121 : ℚ) := by
      apply exp_upper_scaled (q := ((( 5367 : ℚ) / 1000) - (4 / 7 : ℚ))) (M := ((121 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 121)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((166 : ℚ) / 100)) (M := ((5367 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_180_359 : ∀ n : ℕ, 180 ≤ n → n ≤ 359 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 180 359 1770 5769 175 (4 / 7 : ℚ) (by norm_num)
  · exact c100.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (100 : ℕ) ≤ 180))
  · exact exp_c100_lower
  · have hq : Real.exp ((((( 5769 : ℚ) / 1000) - (4 / 7 : ℚ)) : ℚ) : ℝ) ≤ (181 : ℚ) := by
      apply exp_upper_scaled (q := ((( 5769 : ℚ) / 1000) - (4 / 7 : ℚ))) (M := ((181 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 181)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((175 : ℚ) / 100)) (M := ((5769 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_360_719 : ∀ n : ℕ, 360 ≤ n → n ≤ 719 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 360 719 1770 6460 185 (4 / 7 : ℚ) (by norm_num)
  · exact c100.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (100 : ℕ) ≤ 360))
  · exact exp_c100_lower
  · have hq : Real.exp ((((( 6460 : ℚ) / 1000) - (4 / 7 : ℚ)) : ℚ) : ℝ) ≤ (361 : ℚ) := by
      apply exp_upper_scaled (q := ((( 6460 : ℚ) / 1000) - (4 / 7 : ℚ))) (M := ((361 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 361)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((185 : ℚ) / 100)) (M := ((6460 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_720_1259 : ∀ n : ℕ, 720 ≤ n → n ≤ 1259 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 720 1259 1770 7152 195 (4 / 7 : ℚ) (by norm_num)
  · exact c100.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (100 : ℕ) ≤ 720))
  · exact exp_c100_lower
  · have hq : Real.exp ((((( 7152 : ℚ) / 1000) - (4 / 7 : ℚ)) : ℚ) : ℝ) ≤ (721 : ℚ) := by
      apply exp_upper_scaled (q := ((( 7152 : ℚ) / 1000) - (4 / 7 : ℚ))) (M := ((721 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 721)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((195 : ℚ) / 100)) (M := ((7152 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_1260_2519 : ∀ n : ℕ, 1260 ≤ n → n ≤ 2519 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 1260 2519 1770 7711 200 (4 / 7 : ℚ) (by norm_num)
  · exact c100.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (100 : ℕ) ≤ 1260))
  · exact exp_c100_lower
  · have hq : Real.exp ((((( 7711 : ℚ) / 1000) - (4 / 7 : ℚ)) : ℚ) : ℝ) ≤ (1261 : ℚ) := by
      apply exp_upper_scaled (q := ((( 7711 : ℚ) / 1000) - (4 / 7 : ℚ))) (M := ((1261 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 1261)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((200 : ℚ) / 100)) (M := ((7711 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_2520_5039 : ∀ n : ℕ, 2520 ≤ n → n ≤ 5039 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 2520 5039 1770 8403 210 (4 / 7 : ℚ) (by norm_num)
  · exact c100.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (100 : ℕ) ≤ 2520))
  · exact exp_c100_lower
  · have hq : Real.exp ((((( 8403 : ℚ) / 1000) - (4 / 7 : ℚ)) : ℚ) : ℝ) ≤ (2521 : ℚ) := by
      apply exp_upper_scaled (q := ((( 8403 : ℚ) / 1000) - (4 / 7 : ℚ))) (M := ((2521 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2521)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((210 : ℚ) / 100)) (M := ((8403 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

lemma block_5040_5040 : ∀ n : ℕ, 5040 ≤ n → n ≤ 5040 → (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  apply finish_block 5040 5040 1770 9096 220 (4 / 7 : ℚ) (by norm_num)
  · exact c100.le.trans (Real.strictMono_eulerMascheroniSeq.monotone (by norm_num : (100 : ℕ) ≤ 5040))
  · exact exp_c100_lower
  · have hq : Real.exp ((((( 9096 : ℚ) / 1000) - (4 / 7 : ℚ)) : ℚ) : ℝ) ≤ (5041 : ℚ) := by
      apply exp_upper_scaled (q := ((( 9096 : ℚ) / 1000) - (4 / 7 : ℚ))) (M := ((5041 : ℚ)))
      · norm_num
      · norm_num
      · norm_num [Finset.sum_range_succ, Nat.factorial]
    have hq' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 5041)).mpr hq
    norm_num at hq' ⊢
    exact hq' 
  · have h := exp_upper_scaled (q := ((220 : ℚ) / 100)) (M := ((9096 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  · norm_num
  · decide +kernel

-- Pointwise certificates for 2 ≤ n ≤ 19
lemma case_2 : (ArithmeticFunction.sigma 1 2 : ℝ) ≤ upperBound 2 := by
  have hH0q : ((1500 : ℚ) / 1000) ≤ harmonic 2 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((1500 : ℚ) / 1000 : ℝ) ≤ (harmonic 2 : ℝ) := by exact_mod_cast hH0q
  have hE : (4481 : ℝ) / 1000 ≤ Real.exp ((1500 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((1500 : ℚ) / 1000)) (E := ((4481 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((40 : ℝ) / 100) ≤ (1500 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((40 : ℚ) / 100)) (M := ((1500 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 2 4481 1500 40 = true := by decide +kernel
  have hnat : 100000 * sigF 2 ≤ 100 * 1500 + 4481 * 40 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 2 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 2 : ℝ) ≤ (100 : ℝ) * (1500 : ℝ) + (4481 : ℝ) * (40 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 2 : ℝ) ≤ (1500 : ℝ) / 1000 + (4481 : ℝ) / 1000 * ((40 : ℝ) / 100) := by
    have hright : (1500 : ℝ) / 1000 + (4481 : ℝ) / 1000 * ((40 : ℝ) / 100) = ((100 : ℝ) * (1500 : ℝ) + (4481 : ℝ) * (40 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 2 (by norm_num) (by norm_num) ((4481 : ℝ) / 1000) ((1500 : ℝ) / 1000) ((40 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_3 : (ArithmeticFunction.sigma 1 3 : ℝ) ≤ upperBound 3 := by
  have hH0q : ((1833 : ℚ) / 1000) ≤ harmonic 3 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((1833 : ℚ) / 1000 : ℝ) ≤ (harmonic 3 : ℝ) := by exact_mod_cast hH0q
  have hE : (6252 : ℝ) / 1000 ≤ Real.exp ((1833 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((1833 : ℚ) / 1000)) (E := ((6252 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((60 : ℝ) / 100) ≤ (1833 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((60 : ℚ) / 100)) (M := ((1833 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 3 6252 1833 60 = true := by decide +kernel
  have hnat : 100000 * sigF 3 ≤ 100 * 1833 + 6252 * 60 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 3 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 3 : ℝ) ≤ (100 : ℝ) * (1833 : ℝ) + (6252 : ℝ) * (60 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 3 : ℝ) ≤ (1833 : ℝ) / 1000 + (6252 : ℝ) / 1000 * ((60 : ℝ) / 100) := by
    have hright : (1833 : ℝ) / 1000 + (6252 : ℝ) / 1000 * ((60 : ℝ) / 100) = ((100 : ℝ) * (1833 : ℝ) + (6252 : ℝ) * (60 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 3 (by norm_num) (by norm_num) ((6252 : ℝ) / 1000) ((1833 : ℝ) / 1000) ((60 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_4 : (ArithmeticFunction.sigma 1 4 : ℝ) ≤ upperBound 4 := by
  have hH0q : ((2083 : ℚ) / 1000) ≤ harmonic 4 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((2083 : ℚ) / 1000 : ℝ) ≤ (harmonic 4 : ℝ) := by exact_mod_cast hH0q
  have hE : (8028 : ℝ) / 1000 ≤ Real.exp ((2083 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((2083 : ℚ) / 1000)) (E := ((8028 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((73 : ℝ) / 100) ≤ (2083 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((73 : ℚ) / 100)) (M := ((2083 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 4 8028 2083 73 = true := by decide +kernel
  have hnat : 100000 * sigF 4 ≤ 100 * 2083 + 8028 * 73 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 4 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 4 : ℝ) ≤ (100 : ℝ) * (2083 : ℝ) + (8028 : ℝ) * (73 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 4 : ℝ) ≤ (2083 : ℝ) / 1000 + (8028 : ℝ) / 1000 * ((73 : ℝ) / 100) := by
    have hright : (2083 : ℝ) / 1000 + (8028 : ℝ) / 1000 * ((73 : ℝ) / 100) = ((100 : ℝ) * (2083 : ℝ) + (8028 : ℝ) * (73 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 4 (by norm_num) (by norm_num) ((8028 : ℝ) / 1000) ((2083 : ℝ) / 1000) ((73 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_5 : (ArithmeticFunction.sigma 1 5 : ℝ) ≤ upperBound 5 := by
  have hH0q : ((2283 : ℚ) / 1000) ≤ harmonic 5 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((2283 : ℚ) / 1000 : ℝ) ≤ (harmonic 5 : ℝ) := by exact_mod_cast hH0q
  have hE : (9806 : ℝ) / 1000 ≤ Real.exp ((2283 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((2283 : ℚ) / 1000)) (E := ((9806 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((82 : ℝ) / 100) ≤ (2283 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((82 : ℚ) / 100)) (M := ((2283 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 5 9806 2283 82 = true := by decide +kernel
  have hnat : 100000 * sigF 5 ≤ 100 * 2283 + 9806 * 82 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 5 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 5 : ℝ) ≤ (100 : ℝ) * (2283 : ℝ) + (9806 : ℝ) * (82 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 5 : ℝ) ≤ (2283 : ℝ) / 1000 + (9806 : ℝ) / 1000 * ((82 : ℝ) / 100) := by
    have hright : (2283 : ℝ) / 1000 + (9806 : ℝ) / 1000 * ((82 : ℝ) / 100) = ((100 : ℝ) * (2283 : ℝ) + (9806 : ℝ) * (82 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 5 (by norm_num) (by norm_num) ((9806 : ℝ) / 1000) ((2283 : ℝ) / 1000) ((82 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_6 : (ArithmeticFunction.sigma 1 6 : ℝ) ≤ upperBound 6 := by
  have hH0q : ((2450 : ℚ) / 1000) ≤ harmonic 6 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((2450 : ℚ) / 1000 : ℝ) ≤ (harmonic 6 : ℝ) := by exact_mod_cast hH0q
  have hE : (11588 : ℝ) / 1000 ≤ Real.exp ((2450 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((2450 : ℚ) / 1000)) (E := ((11588 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((89 : ℝ) / 100) ≤ (2450 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((89 : ℚ) / 100)) (M := ((2450 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 6 11588 2450 89 = true := by decide +kernel
  have hnat : 100000 * sigF 6 ≤ 100 * 2450 + 11588 * 89 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 6 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 6 : ℝ) ≤ (100 : ℝ) * (2450 : ℝ) + (11588 : ℝ) * (89 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 6 : ℝ) ≤ (2450 : ℝ) / 1000 + (11588 : ℝ) / 1000 * ((89 : ℝ) / 100) := by
    have hright : (2450 : ℝ) / 1000 + (11588 : ℝ) / 1000 * ((89 : ℝ) / 100) = ((100 : ℝ) * (2450 : ℝ) + (11588 : ℝ) * (89 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 6 (by norm_num) (by norm_num) ((11588 : ℝ) / 1000) ((2450 : ℝ) / 1000) ((89 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_7 : (ArithmeticFunction.sigma 1 7 : ℝ) ≤ upperBound 7 := by
  have hH0q : ((2592 : ℚ) / 1000) ≤ harmonic 7 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((2592 : ℚ) / 1000 : ℝ) ≤ (harmonic 7 : ℝ) := by exact_mod_cast hH0q
  have hE : (13356 : ℝ) / 1000 ≤ Real.exp ((2592 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((2592 : ℚ) / 1000)) (E := ((13356 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((95 : ℝ) / 100) ≤ (2592 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((95 : ℚ) / 100)) (M := ((2592 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 7 13356 2592 95 = true := by decide +kernel
  have hnat : 100000 * sigF 7 ≤ 100 * 2592 + 13356 * 95 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 7 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 7 : ℝ) ≤ (100 : ℝ) * (2592 : ℝ) + (13356 : ℝ) * (95 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 7 : ℝ) ≤ (2592 : ℝ) / 1000 + (13356 : ℝ) / 1000 * ((95 : ℝ) / 100) := by
    have hright : (2592 : ℝ) / 1000 + (13356 : ℝ) / 1000 * ((95 : ℝ) / 100) = ((100 : ℝ) * (2592 : ℝ) + (13356 : ℝ) * (95 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 7 (by norm_num) (by norm_num) ((13356 : ℝ) / 1000) ((2592 : ℝ) / 1000) ((95 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_8 : (ArithmeticFunction.sigma 1 8 : ℝ) ≤ upperBound 8 := by
  have hH0q : ((2717 : ℚ) / 1000) ≤ harmonic 8 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((2717 : ℚ) / 1000 : ℝ) ≤ (harmonic 8 : ℝ) := by exact_mod_cast hH0q
  have hE : (15134 : ℝ) / 1000 ≤ Real.exp ((2717 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((2717 : ℚ) / 1000)) (E := ((15134 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((99 : ℝ) / 100) ≤ (2717 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((99 : ℚ) / 100)) (M := ((2717 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 8 15134 2717 99 = true := by decide +kernel
  have hnat : 100000 * sigF 8 ≤ 100 * 2717 + 15134 * 99 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 8 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 8 : ℝ) ≤ (100 : ℝ) * (2717 : ℝ) + (15134 : ℝ) * (99 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 8 : ℝ) ≤ (2717 : ℝ) / 1000 + (15134 : ℝ) / 1000 * ((99 : ℝ) / 100) := by
    have hright : (2717 : ℝ) / 1000 + (15134 : ℝ) / 1000 * ((99 : ℝ) / 100) = ((100 : ℝ) * (2717 : ℝ) + (15134 : ℝ) * (99 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 8 (by norm_num) (by norm_num) ((15134 : ℝ) / 1000) ((2717 : ℝ) / 1000) ((99 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_9 : (ArithmeticFunction.sigma 1 9 : ℝ) ≤ upperBound 9 := by
  have hH0q : ((2828 : ℚ) / 1000) ≤ harmonic 9 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((2828 : ℚ) / 1000 : ℝ) ≤ (harmonic 9 : ℝ) := by exact_mod_cast hH0q
  have hE : (16911 : ℝ) / 1000 ≤ Real.exp ((2828 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((2828 : ℚ) / 1000)) (E := ((16911 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((103 : ℝ) / 100) ≤ (2828 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((103 : ℚ) / 100)) (M := ((2828 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 9 16911 2828 103 = true := by decide +kernel
  have hnat : 100000 * sigF 9 ≤ 100 * 2828 + 16911 * 103 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 9 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 9 : ℝ) ≤ (100 : ℝ) * (2828 : ℝ) + (16911 : ℝ) * (103 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 9 : ℝ) ≤ (2828 : ℝ) / 1000 + (16911 : ℝ) / 1000 * ((103 : ℝ) / 100) := by
    have hright : (2828 : ℝ) / 1000 + (16911 : ℝ) / 1000 * ((103 : ℝ) / 100) = ((100 : ℝ) * (2828 : ℝ) + (16911 : ℝ) * (103 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 9 (by norm_num) (by norm_num) ((16911 : ℝ) / 1000) ((2828 : ℝ) / 1000) ((103 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_10 : (ArithmeticFunction.sigma 1 10 : ℝ) ≤ upperBound 10 := by
  have hH0q : ((2928 : ℚ) / 1000) ≤ harmonic 10 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((2928 : ℚ) / 1000 : ℝ) ≤ (harmonic 10 : ℝ) := by exact_mod_cast hH0q
  have hE : (18690 : ℝ) / 1000 ≤ Real.exp ((2928 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((2928 : ℚ) / 1000)) (E := ((18690 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((107 : ℝ) / 100) ≤ (2928 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((107 : ℚ) / 100)) (M := ((2928 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 10 18690 2928 107 = true := by decide +kernel
  have hnat : 100000 * sigF 10 ≤ 100 * 2928 + 18690 * 107 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 10 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 10 : ℝ) ≤ (100 : ℝ) * (2928 : ℝ) + (18690 : ℝ) * (107 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 10 : ℝ) ≤ (2928 : ℝ) / 1000 + (18690 : ℝ) / 1000 * ((107 : ℝ) / 100) := by
    have hright : (2928 : ℝ) / 1000 + (18690 : ℝ) / 1000 * ((107 : ℝ) / 100) = ((100 : ℝ) * (2928 : ℝ) + (18690 : ℝ) * (107 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 10 (by norm_num) (by norm_num) ((18690 : ℝ) / 1000) ((2928 : ℝ) / 1000) ((107 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_11 : (ArithmeticFunction.sigma 1 11 : ℝ) ≤ upperBound 11 := by
  have hH0q : ((3019 : ℚ) / 1000) ≤ harmonic 11 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3019 : ℚ) / 1000 : ℝ) ≤ (harmonic 11 : ℝ) := by exact_mod_cast hH0q
  have hE : (20470 : ℝ) / 1000 ≤ Real.exp ((3019 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3019 : ℚ) / 1000)) (E := ((20470 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((110 : ℝ) / 100) ≤ (3019 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((110 : ℚ) / 100)) (M := ((3019 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 11 20470 3019 110 = true := by decide +kernel
  have hnat : 100000 * sigF 11 ≤ 100 * 3019 + 20470 * 110 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 11 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 11 : ℝ) ≤ (100 : ℝ) * (3019 : ℝ) + (20470 : ℝ) * (110 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 11 : ℝ) ≤ (3019 : ℝ) / 1000 + (20470 : ℝ) / 1000 * ((110 : ℝ) / 100) := by
    have hright : (3019 : ℝ) / 1000 + (20470 : ℝ) / 1000 * ((110 : ℝ) / 100) = ((100 : ℝ) * (3019 : ℝ) + (20470 : ℝ) * (110 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 11 (by norm_num) (by norm_num) ((20470 : ℝ) / 1000) ((3019 : ℝ) / 1000) ((110 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_12 : (ArithmeticFunction.sigma 1 12 : ℝ) ≤ upperBound 12 := by
  have hH0q : ((3103 : ℚ) / 1000) ≤ harmonic 12 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3103 : ℚ) / 1000 : ℝ) ≤ (harmonic 12 : ℝ) := by exact_mod_cast hH0q
  have hE : (22264 : ℝ) / 1000 ≤ Real.exp ((3103 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3103 : ℚ) / 1000)) (E := ((22264 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((113 : ℝ) / 100) ≤ (3103 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((113 : ℚ) / 100)) (M := ((3103 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 12 22264 3103 113 = true := by decide +kernel
  have hnat : 100000 * sigF 12 ≤ 100 * 3103 + 22264 * 113 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 12 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 12 : ℝ) ≤ (100 : ℝ) * (3103 : ℝ) + (22264 : ℝ) * (113 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 12 : ℝ) ≤ (3103 : ℝ) / 1000 + (22264 : ℝ) / 1000 * ((113 : ℝ) / 100) := by
    have hright : (3103 : ℝ) / 1000 + (22264 : ℝ) / 1000 * ((113 : ℝ) / 100) = ((100 : ℝ) * (3103 : ℝ) + (22264 : ℝ) * (113 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 12 (by norm_num) (by norm_num) ((22264 : ℝ) / 1000) ((3103 : ℝ) / 1000) ((113 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_13 : (ArithmeticFunction.sigma 1 13 : ℝ) ≤ upperBound 13 := by
  have hH0q : ((3180 : ℚ) / 1000) ≤ harmonic 13 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3180 : ℚ) / 1000 : ℝ) ≤ (harmonic 13 : ℝ) := by exact_mod_cast hH0q
  have hE : (24046 : ℝ) / 1000 ≤ Real.exp ((3180 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3180 : ℚ) / 1000)) (E := ((24046 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((115 : ℝ) / 100) ≤ (3180 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((115 : ℚ) / 100)) (M := ((3180 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 13 24046 3180 115 = true := by decide +kernel
  have hnat : 100000 * sigF 13 ≤ 100 * 3180 + 24046 * 115 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 13 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 13 : ℝ) ≤ (100 : ℝ) * (3180 : ℝ) + (24046 : ℝ) * (115 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 13 : ℝ) ≤ (3180 : ℝ) / 1000 + (24046 : ℝ) / 1000 * ((115 : ℝ) / 100) := by
    have hright : (3180 : ℝ) / 1000 + (24046 : ℝ) / 1000 * ((115 : ℝ) / 100) = ((100 : ℝ) * (3180 : ℝ) + (24046 : ℝ) * (115 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 13 (by norm_num) (by norm_num) ((24046 : ℝ) / 1000) ((3180 : ℝ) / 1000) ((115 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_14 : (ArithmeticFunction.sigma 1 14 : ℝ) ≤ upperBound 14 := by
  have hH0q : ((3251 : ℚ) / 1000) ≤ harmonic 14 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3251 : ℚ) / 1000 : ℝ) ≤ (harmonic 14 : ℝ) := by exact_mod_cast hH0q
  have hE : (25816 : ℝ) / 1000 ≤ Real.exp ((3251 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3251 : ℚ) / 1000)) (E := ((25816 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((117 : ℝ) / 100) ≤ (3251 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((117 : ℚ) / 100)) (M := ((3251 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 14 25816 3251 117 = true := by decide +kernel
  have hnat : 100000 * sigF 14 ≤ 100 * 3251 + 25816 * 117 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 14 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 14 : ℝ) ≤ (100 : ℝ) * (3251 : ℝ) + (25816 : ℝ) * (117 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 14 : ℝ) ≤ (3251 : ℝ) / 1000 + (25816 : ℝ) / 1000 * ((117 : ℝ) / 100) := by
    have hright : (3251 : ℝ) / 1000 + (25816 : ℝ) / 1000 * ((117 : ℝ) / 100) = ((100 : ℝ) * (3251 : ℝ) + (25816 : ℝ) * (117 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 14 (by norm_num) (by norm_num) ((25816 : ℝ) / 1000) ((3251 : ℝ) / 1000) ((117 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_15 : (ArithmeticFunction.sigma 1 15 : ℝ) ≤ upperBound 15 := by
  have hH0q : ((3318 : ℚ) / 1000) ≤ harmonic 15 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3318 : ℚ) / 1000 : ℝ) ≤ (harmonic 15 : ℝ) := by exact_mod_cast hH0q
  have hE : (27605 : ℝ) / 1000 ≤ Real.exp ((3318 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3318 : ℚ) / 1000)) (E := ((27605 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((119 : ℝ) / 100) ≤ (3318 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((119 : ℚ) / 100)) (M := ((3318 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 15 27605 3318 119 = true := by decide +kernel
  have hnat : 100000 * sigF 15 ≤ 100 * 3318 + 27605 * 119 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 15 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 15 : ℝ) ≤ (100 : ℝ) * (3318 : ℝ) + (27605 : ℝ) * (119 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 15 : ℝ) ≤ (3318 : ℝ) / 1000 + (27605 : ℝ) / 1000 * ((119 : ℝ) / 100) := by
    have hright : (3318 : ℝ) / 1000 + (27605 : ℝ) / 1000 * ((119 : ℝ) / 100) = ((100 : ℝ) * (3318 : ℝ) + (27605 : ℝ) * (119 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 15 (by norm_num) (by norm_num) ((27605 : ℝ) / 1000) ((3318 : ℝ) / 1000) ((119 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_16 : (ArithmeticFunction.sigma 1 16 : ℝ) ≤ upperBound 16 := by
  have hH0q : ((3380 : ℚ) / 1000) ≤ harmonic 16 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3380 : ℚ) / 1000 : ℝ) ≤ (harmonic 16 : ℝ) := by exact_mod_cast hH0q
  have hE : (29370 : ℝ) / 1000 ≤ Real.exp ((3380 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3380 : ℚ) / 1000)) (E := ((29370 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((121 : ℝ) / 100) ≤ (3380 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((121 : ℚ) / 100)) (M := ((3380 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 16 29370 3380 121 = true := by decide +kernel
  have hnat : 100000 * sigF 16 ≤ 100 * 3380 + 29370 * 121 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 16 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 16 : ℝ) ≤ (100 : ℝ) * (3380 : ℝ) + (29370 : ℝ) * (121 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 16 : ℝ) ≤ (3380 : ℝ) / 1000 + (29370 : ℝ) / 1000 * ((121 : ℝ) / 100) := by
    have hright : (3380 : ℝ) / 1000 + (29370 : ℝ) / 1000 * ((121 : ℝ) / 100) = ((100 : ℝ) * (3380 : ℝ) + (29370 : ℝ) * (121 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 16 (by norm_num) (by norm_num) ((29370 : ℝ) / 1000) ((3380 : ℝ) / 1000) ((121 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_17 : (ArithmeticFunction.sigma 1 17 : ℝ) ≤ upperBound 17 := by
  have hH0q : ((3439 : ℚ) / 1000) ≤ harmonic 17 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3439 : ℚ) / 1000 : ℝ) ≤ (harmonic 17 : ℝ) := by exact_mod_cast hH0q
  have hE : (31155 : ℝ) / 1000 ≤ Real.exp ((3439 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3439 : ℚ) / 1000)) (E := ((31155 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((123 : ℝ) / 100) ≤ (3439 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((123 : ℚ) / 100)) (M := ((3439 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 17 31155 3439 123 = true := by decide +kernel
  have hnat : 100000 * sigF 17 ≤ 100 * 3439 + 31155 * 123 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 17 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 17 : ℝ) ≤ (100 : ℝ) * (3439 : ℝ) + (31155 : ℝ) * (123 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 17 : ℝ) ≤ (3439 : ℝ) / 1000 + (31155 : ℝ) / 1000 * ((123 : ℝ) / 100) := by
    have hright : (3439 : ℝ) / 1000 + (31155 : ℝ) / 1000 * ((123 : ℝ) / 100) = ((100 : ℝ) * (3439 : ℝ) + (31155 : ℝ) * (123 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 17 (by norm_num) (by norm_num) ((31155 : ℝ) / 1000) ((3439 : ℝ) / 1000) ((123 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_18 : (ArithmeticFunction.sigma 1 18 : ℝ) ≤ upperBound 18 := by
  have hH0q : ((3495 : ℚ) / 1000) ≤ harmonic 18 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3495 : ℚ) / 1000 : ℝ) ≤ (harmonic 18 : ℝ) := by exact_mod_cast hH0q
  have hE : (32950 : ℝ) / 1000 ≤ Real.exp ((3495 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3495 : ℚ) / 1000)) (E := ((32950 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((125 : ℝ) / 100) ≤ (3495 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((125 : ℚ) / 100)) (M := ((3495 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 18 32950 3495 125 = true := by decide +kernel
  have hnat : 100000 * sigF 18 ≤ 100 * 3495 + 32950 * 125 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 18 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 18 : ℝ) ≤ (100 : ℝ) * (3495 : ℝ) + (32950 : ℝ) * (125 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 18 : ℝ) ≤ (3495 : ℝ) / 1000 + (32950 : ℝ) / 1000 * ((125 : ℝ) / 100) := by
    have hright : (3495 : ℝ) / 1000 + (32950 : ℝ) / 1000 * ((125 : ℝ) / 100) = ((100 : ℝ) * (3495 : ℝ) + (32950 : ℝ) * (125 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 18 (by norm_num) (by norm_num) ((32950 : ℝ) / 1000) ((3495 : ℝ) / 1000) ((125 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_19 : (ArithmeticFunction.sigma 1 19 : ℝ) ≤ upperBound 19 := by
  have hH0q : ((3547 : ℚ) / 1000) ≤ harmonic 19 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH0 : ((3547 : ℚ) / 1000 : ℝ) ≤ (harmonic 19 : ℝ) := by exact_mod_cast hH0q
  have hE : (34709 : ℝ) / 1000 ≤ Real.exp ((3547 : ℝ) / 1000) := by
    have h := exp_lower_of_cert (q := ((3547 : ℚ) / 1000)) (E := ((34709 : ℚ) / 1000)) (k := 20) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hHL : Real.exp ((126 : ℝ) / 100) ≤ (3547 : ℝ) / 1000 := by
    have h := exp_upper_scaled (q := ((126 : ℚ) / 100)) (M := ((3547 : ℚ) / 1000)) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    norm_num at h ⊢
    exact h
  have hchk : pointChk 19 34709 3547 126 = true := by decide +kernel
  have hnat : 100000 * sigF 19 ≤ 100 * 3547 + 34709 * 126 := by
    simpa [pointChk, decide_eq_true_eq] using hchk
  rw [sigF_eq_sigma 19 (by norm_num)] at hnat
  have hcast : 100000 * (ArithmeticFunction.sigma 1 19 : ℝ) ≤ (100 : ℝ) * (3547 : ℝ) + (34709 : ℝ) * (126 : ℝ) := by
    exact_mod_cast hnat
  have hσ : (ArithmeticFunction.sigma 1 19 : ℝ) ≤ (3547 : ℝ) / 1000 + (34709 : ℝ) / 1000 * ((126 : ℝ) / 100) := by
    have hright : (3547 : ℝ) / 1000 + (34709 : ℝ) / 1000 * ((126 : ℝ) / 100) = ((100 : ℝ) * (3547 : ℝ) + (34709 : ℝ) * (126 : ℝ)) / 100000 := by ring
    rw [hright, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000)]
    linarith
  exact point_bound 19 (by norm_num) (by norm_num) ((34709 : ℝ) / 1000) ((3547 : ℝ) / 1000) ((126 : ℝ) / 100) hH0 hE hHL (by norm_num) hσ

lemma case_1 : (ArithmeticFunction.sigma 1 1 : ℝ) ≤ upperBound 1 := by
  norm_num [upperBound, tailTerm, harmonic, ArithmeticFunction.sigma_one_apply, Finset.sum_range_succ]

lemma cases_small : ∀ n : ℕ, 2 ≤ n → n ≤ 19 →
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n := by
  intro n h2 h19
  interval_cases n

  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19

theorem OMA.solution : OMA.R_mse_1426354_R1_H2_R1.H1 := by
  intro n hn1 hn5040
  rcases Nat.lt_or_ge n 2 with hlt2 | hge2
  · have h1 : n = 1 := by omega
    subst n
    exact case_1
  · by_cases h19 : n ≤ 19
    · exact cases_small n hge2 h19
    · have h20 : 20 ≤ n := by omega
      by_cases h23 : n ≤ 23
      · exact block_20_23 n h20 h23
      · by_cases h35 : n ≤ 35
        · exact block_24_35 n (by omega) h35
        · by_cases h47 : n ≤ 47
          · exact block_36_47 n (by omega) h47
          · by_cases h49 : n ≤ 49
            · exact block_48_49 n (by omega) h49
            · by_cases h59 : n ≤ 59
              · exact block_50_59 n (by omega) h59
              · by_cases h99 : n ≤ 99
                · exact block_60_99 n (by omega) h99
                · by_cases h119 : n ≤ 119
                  · exact block_100_119 n (by omega) h119
                  · by_cases h179 : n ≤ 179
                    · exact block_120_179 n (by omega) h179
                    · by_cases h359 : n ≤ 359
                      · exact block_180_359 n (by omega) h359
                      · by_cases h719 : n ≤ 719
                        · exact block_360_719 n (by omega) h719
                        · by_cases h1259 : n ≤ 1259
                          · exact block_720_1259 n (by omega) h1259
                          · by_cases h2519 : n ≤ 2519
                            · exact block_1260_2519 n (by omega) h2519
                            · by_cases h5039 : n ≤ 5039
                              · exact block_2520_5039 n (by omega) h5039
                              · exact block_5040_5040 n (by omega) hn5040

end Mse1426354Finite
