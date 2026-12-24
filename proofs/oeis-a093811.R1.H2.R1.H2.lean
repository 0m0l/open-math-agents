import OMAReductions.R_oeis_a093811_R1_H2_R1

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
/-! Step R1.H2.R1.H2 of oeis-a093811: every admissible pair score is at most 93/81.
Multiplied out, the score is a sum over the common divisors `q` of `A` and `b` of a digit product of
`(A-1)/q` times a nine-complement digit product of `(b-1)/q`. For `A = 10^s` only `q = 2^i * 5^j` occur.
Otherwise the terms with `q < 1000` are bounded by a table over leading digits of `A-1` and `b-1`
(with the last digit of `(b-1)/q` for `q = 1, 2`), and the rest by Cauchy-Schwarz. -/

namespace A093
open Finset

def dp (m : ℕ) : ℕ := (Nat.digits 10 m).prod
noncomputable def fp (m : ℕ) : ℝ := ((Nat.digits 10 m).map (fun d : ℕ => (9-(d:ℝ))/9)).prod
noncomputable def al : ℝ := Real.logb 10 9

lemma dp_zero : dp 0 = 1 := by simp [dp]
lemma fp_zero : fp 0 = 1 := by simp [fp]

lemma dp_rec {m : ℕ} (hm : 0 < m) : dp m = (m % 10) * dp (m / 10) := by
  unfold dp
  rw [Nat.digits_def' (by norm_num) hm, List.prod_cons]

lemma fp_rec (m : ℕ) : fp m = (9 - ((m % 10 : ℕ) : ℝ)) / 9 * fp (m / 10) := by
  rcases Nat.eq_zero_or_pos m with h | hm
  · subst h; simp [fp]
  · unfold fp
    rw [Nat.digits_def' (by norm_num) hm, List.map_cons, List.prod_cons]

lemma ten_rpow_al : (10:ℝ) ^ al = 9 := by
  unfold al; exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

lemma al_ge : (125/131 : ℝ) ≤ al := by
  unfold al
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  have h : ((10:ℝ) ^ (125/131 : ℝ)) ^ (131:ℕ) ≤ 9 ^ (131:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

lemma al_pos : 0 < al := lt_of_lt_of_le (by norm_num) al_ge
lemma al_le_one : al ≤ 1 := by
  unfold al
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num

/-- a rational lower bound for `x ^ al`, `x ≥ 1`. -/
lemma le_rpow_al {r x : ℝ} (hr : 0 ≤ r) (hx : 1 ≤ x) (h : r ^ 131 ≤ x ^ 125) : r ≤ x ^ al := by
  have h1 : r ≤ x ^ (125/131 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 131) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (x ^ (125/131 : ℝ)), ← Real.rpow_mul (by linarith)]
    norm_num
    exact_mod_cast h
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx al_ge)

/-- `c`-separated values have distinct prefixes `V q / c`. -/
lemma sum_sep (Q : Finset ℕ) (V : ℕ → ℕ) (c L H : ℕ) (hc : 0 < c) (w W : ℕ → ℝ)
    (hW : ∀ p, 0 ≤ W p) (hw : ∀ q ∈ Q, w (V q) ≤ W (V q / c))
    (hsep : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → V q' + c ≤ V q)
    (hr : ∀ q ∈ Q, L * c ≤ V q ∧ V q < H * c) :
    ∑ q ∈ Q, w (V q) ≤ ∑ p ∈ Ico L H, W p := by
  classical
  have hlt : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → V q' / c < V q / c := by
    intro q hq q' hq' h
    have h1 := Nat.div_le_div_right (c := c) (hsep q hq q' hq' h)
    rw [Nat.add_div_right _ hc] at h1
    omega
  have hinj : Set.InjOn (fun q => V q / c) (Q : Set ℕ) := by
    intro q hq q' hq' h
    rcases lt_trichotomy q q' with h1 | h1 | h1
    · exact absurd h (hlt q hq q' hq' h1).ne'
    · exact h1
    · exact absurd h (hlt q' hq' q hq h1).ne
  calc ∑ q ∈ Q, w (V q) ≤ ∑ q ∈ Q, W (V q / c) := sum_le_sum hw
    _ = ∑ p ∈ Q.image (fun q => V q / c), W p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ Ico L H, W p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
          rw [mem_Ico]
          exact ⟨(Nat.le_div_iff_mul_le hc).mpr (hr q hq).1, (Nat.div_lt_iff_lt_mul hc).mpr (hr q hq).2⟩
        · intro p _ _; exact hW p

/-- summation by the last base-`ν` digit. -/
lemma sum_Ico_mul (ν x y : ℕ) (hν : 0 < ν) (F : ℕ → ℝ) :
    ∑ p ∈ Ico (ν * x) (ν * y), F p = ∑ a ∈ Ico x y, ∑ s ∈ range ν, F (ν * a + s) := by
  rcases le_or_gt y x with h | h
  · rw [Ico_eq_empty_of_le h, Ico_eq_empty_of_le (Nat.mul_le_mul_left ν h)]; simp
  · induction y, h using Nat.le_induction with
    | base => 
      rw [show Ico x (x+1) = {x} by ext; simp, sum_singleton, Nat.mul_succ,
        sum_Ico_eq_sum_range]
      simp
    | succ y hy ih =>
      have hxy : x ≤ y := by omega
      rw [sum_Ico_succ_top hxy, ← ih, Nat.mul_succ,
        ← sum_Ico_consecutive F (Nat.mul_le_mul_left ν hxy) (Nat.le_add_right _ ν)]
      congr 1
      rw [sum_Ico_eq_sum_range]; simp

/-- a weight that multiplies over decimal digits, for prefixes `a ≥ 1`. -/
structure DigW (G : ℕ → ℝ) (φ : ℕ → ℝ) : Prop where
  nn : ∀ p, 0 ≤ G p
  step : ∀ a d, 1 ≤ a → d < 10 → G (10 * a + d) = G a * φ d

/-- weight of the cell `p` when one decimal digit is cut into `ν` classes. -/
noncomputable def cellW (G ψ : ℕ → ℝ) (ν p : ℕ) : ℝ := G (p / ν) * ψ (p % ν)

lemma sum_cellW (G ψ : ℕ → ℝ) (ν x y : ℕ) (hν : 0 < ν) :
    ∑ p ∈ Ico (ν * x) (ν * y), cellW G ψ ν p = (∑ s ∈ range ν, ψ s) * ∑ a ∈ Ico x y, G a := by
  rw [sum_Ico_mul ν x y hν, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  unfold cellW
  rw [Nat.mul_add_div hν, Nat.div_eq_of_lt hs', Nat.mul_add_mod, Nat.mod_eq_of_lt hs', add_zero,
    mul_comm]

lemma sum_level {G φ : ℕ → ℝ} (h : DigW G φ) (x y : ℕ) (hx : 1 ≤ x) (j : ℕ) :
    ∑ a ∈ Ico (10 ^ j * x) (10 ^ j * y), G a = (∑ d ∈ range 10, φ d) ^ j * ∑ a ∈ Ico x y, G a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, mul_assoc, sum_Ico_mul 10 _ _ (by norm_num), pow_succ', mul_assoc, ← ih,
      mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) (mem_Ico.mp ha).1
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [h.step a d ha1 (mem_range.mp hd), mul_comm]

/-- One block of cofactors at level `i+1`: `X q * q = B`, `V q` just below `X q`. -/
lemma block_bound {G φ ψ w : ℕ → ℝ} (h : DigW G φ) (hψ : ∀ s, 0 ≤ ψ s) {μ ν : ℕ} (hμν : ν * μ = 10)
    (hφψ : ∀ d < 10, φ d ≤ ψ (d / μ)) {κ : ℝ} (hκ : 0 ≤ κ) {e : ℕ}
    (hw : ∀ v, 10 ^ (e+1) ≤ v → w v ≤ κ ^ e * G (v / 10 ^ e))
    {n κ0 i K Q0 Q1 L H st B : ℕ} (hK : K = κ0 + 2 * (i+1) + e) (hn : 0 < n)
    (hB : n * 10 ^ K < B) (hB' : B ≤ (n+1) * 10 ^ K)
    (hsp : μ * Q1 ^ 2 ≤ st * n * 10 ^ κ0) (hH : (n+1) * 10 ^ κ0 ≤ H * (Q0 * μ)) (hL : 1 ≤ L)
    (Q : Finset ℕ) (X V : ℕ → ℕ) (hX : ∀ q ∈ Q, X q * q = B)
    (hQ : ∀ q ∈ Q, Q0 * 10 ^ (i+1) ≤ q ∧ q < Q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q')
    (hV : ∀ q ∈ Q, V q < X q) (hVV : ∀ q ∈ Q, ∀ q' ∈ Q, V q + X q' = V q' + X q)
    (hlow : ∀ q ∈ Q, 10 ^ (i+1) * L * (μ * 10 ^ e) ≤ V q) :
    ∑ q ∈ Q, w (V q) ≤
      κ ^ e * ((∑ s ∈ range ν, ψ s) * ((∑ d ∈ range 10, φ d) ^ i * ∑ a ∈ Ico (μ*L) (μ*H), G a)) := by
  have hμ : 0 < μ := Nat.pos_of_ne_zero (by rintro rfl; simp at hμν)
  have hν : 0 < ν := Nat.pos_of_ne_zero (by rintro rfl; simp at hμν)
  have hc : 0 < μ * 10 ^ e := by positivity
  have hrange : ∀ z, 10 ^ (i+1) * z = ν * (10 ^ i * (μ * z)) := by
    intro z; rw [pow_succ]; calc 10 ^ i * 10 * z = 10 ^ i * (ν * μ) * z := by rw [hμν]
      _ = _ := by ring
  have key := sum_sep Q V (μ * 10 ^ e) (10 ^ (i+1) * L) (10 ^ (i+1) * H) hc w
    (fun p => κ ^ e * cellW G ψ ν p) (fun p => by
      have := h.nn (p/ν); have := hψ (p % ν); unfold cellW; positivity) ?_ ?_ ?_
  · rw [← mul_sum, hrange L, hrange H, sum_cellW G ψ ν _ _ hν, sum_level h _ _ (by nlinarith) i] at key
    exact key
  · intro q hq
    have hv := hlow q hq
    have hv1 : 10 ^ (e+1) ≤ V q := by
      refine le_trans ?_ hv
      have h10 : 1 ≤ 10 ^ i := Nat.one_le_pow _ _ (by norm_num)
      calc 10 ^ (e+1) = 10 * 1 * 1 * (1 * 10 ^ e) := by ring
        _ ≤ 10 * 10 ^ i * L * (μ * 10 ^ e) := by gcongr; exact hμ
        _ = _ := by ring
    refine (hw _ hv1).trans ?_
    have hdm := Nat.div_add_mod (V q / 10 ^ e) 10
    have ha : 1 ≤ V q / 10 ^ e / 10 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      exact (Nat.one_le_div_iff (by positivity)).mpr hv1
    have hd : V q / 10 ^ e % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hG : G (V q / 10 ^ e) = G (V q / 10 ^ e / 10) * φ (V q / 10 ^ e % 10) := by
      conv_lhs => rw [← hdm]
      exact h.step _ _ ha hd
    have hp : V q / (μ * 10 ^ e) = V q / 10 ^ e / μ := by rw [mul_comm, Nat.div_div_eq_div_mul]
    have hp1 : V q / (μ * 10 ^ e) / ν = V q / 10 ^ e / 10 := by
      rw [hp, Nat.div_div_eq_div_mul, mul_comm μ ν, hμν]
    have hp2 : V q / (μ * 10 ^ e) % ν = (V q / 10 ^ e % 10) / μ := by
      rw [hp, ← hμν, mul_comm ν μ, Nat.mod_mul_right_div_self]
    show κ ^ e * G (V q / 10 ^ e) ≤ κ ^ e * cellW G ψ ν (V q / (μ * 10 ^ e))
    unfold cellW
    rw [hp1, hp2, hG]
    have := h.nn (V q / 10 ^ e / 10)
    have := hφψ _ hd
    gcongr
  · intro q hq q' hq' hlt
    have h1 := hX q hq; have h2 := hX q' hq'
    have h3 := hst q hq q' hq' hlt
    have hVq := hVV q hq q' hq'
    by_contra hcon
    have hcon : V q < V q' + μ * 10 ^ e := not_le.mp hcon
    have hXX : X q < X q' + μ * 10 ^ e := by omega
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, mul_zero] at h1; omega
      · exact h0
    have hq1 := (hQ q hq).2; have hq1' := (hQ q' hq').2
    have e1 : B * q' < B * q + q * q' * (μ * 10 ^ e) := by
      calc B * q' = X q * (q * q') := by rw [← h1]; ring
        _ < (X q' + μ * 10 ^ e) * (q * q') := by
            exact Nat.mul_lt_mul_of_pos_right hXX (Nat.mul_pos hq0 (by omega))
        _ = X q' * q' * q + q * q' * (μ * 10 ^ e) := by ring
        _ = _ := by rw [h2]
    have e2 : B * (q + st) ≤ B * q' := Nat.mul_le_mul_left _ h3
    have e3 : q * q' ≤ (Q1 * 10 ^ (i+1)) * (Q1 * 10 ^ (i+1)) := Nat.mul_le_mul hq1.le hq1'.le
    have e4 : q * q' * (μ * 10 ^ e) ≤ st * (n * 10 ^ K) := by
      calc q * q' * (μ * 10 ^ e) ≤ (Q1 * 10 ^ (i+1)) * (Q1 * 10 ^ (i+1)) * (μ * 10 ^ e) := by gcongr
        _ = μ * Q1 ^ 2 * (10 ^ (2*(i+1)) * 10 ^ e) := by ring
        _ ≤ st * n * 10 ^ κ0 * (10 ^ (2*(i+1)) * 10 ^ e) := by gcongr
        _ = st * (n * 10 ^ K) := by rw [hK, pow_add, pow_add]; ring
    have e5 : st * (n * 10 ^ K) ≤ st * B := Nat.mul_le_mul_left _ hB.le
    nlinarith
  · intro q hq
    refine ⟨hlow q hq, (hV q hq).trans_le ?_⟩
    have h1 := hX q hq; have hq0 := (hQ q hq).1
    have hBpos : 0 < B := by omega
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, mul_zero] at h1; omega
      · exact h0
    refine Nat.le_of_mul_le_mul_right (c := q) ?_ hqpos
    calc X q * q = B := h1
      _ ≤ (n+1) * 10 ^ K := hB'
      _ = (n+1) * 10 ^ κ0 * (10 ^ (2*(i+1)) * 10 ^ e) := by rw [hK, pow_add, pow_add]; ring
      _ ≤ H * (Q0 * μ) * (10 ^ (2*(i+1)) * 10 ^ e) := by gcongr
      _ = 10 ^ (i+1) * H * (μ * 10 ^ e) * (Q0 * 10 ^ (i+1)) := by ring
      _ ≤ 10 ^ (i+1) * H * (μ * 10 ^ e) * q := by gcongr


lemma fp_nonneg (m : ℕ) : 0 ≤ fp m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h | hm
    · subst h; simp [fp_zero]
    · rw [fp_rec]
      have hd : ((m % 10 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (by omega : m % 10 ≤ 9)
      exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) (ih _ (Nat.div_lt_self hm (by norm_num)))

lemma fp_le_div (m : ℕ) : fp m ≤ fp (m / 10) := by
  rw [fp_rec m]
  have h0 : (0:ℝ) ≤ ((m % 10 : ℕ) : ℝ) := Nat.cast_nonneg _
  have := fp_nonneg (m/10)
  nlinarith

lemma fp_le_div_pow (m e : ℕ) : fp m ≤ fp (m / 10 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact ih.trans (fp_le_div _)

lemma dp_le_div (m : ℕ) : dp m ≤ 9 * dp (m / 10) := by
  rcases Nat.eq_zero_or_pos m with h | hm
  · subst h; simp [dp_zero]
  · rw [dp_rec hm]; exact Nat.mul_le_mul_right _ (by omega)

lemma dp_le_div_pow (m e : ℕ) : dp m ≤ 9 ^ e * dp (m / 10 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ 10, ← Nat.div_div_eq_div_mul, pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (dp_le_div _))

lemma fp_mul_pow (m e : ℕ) : fp (m * 10 ^ e) = fp m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [fp_rec, pow_succ, ← mul_assoc, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), ih]
    norm_num

noncomputable def Gu (p : ℕ) : ℝ := (dp p : ℝ) ^ 2
noncomputable def Gg (p : ℕ) : ℝ := fp p ^ 2
noncomputable def phu (d : ℕ) : ℝ := (d : ℝ) ^ 2
noncomputable def phg (d : ℕ) : ℝ := ((9 - (d:ℝ)) / 9) ^ 2
/-- best digit in class `s`, classes of `μ` digits. -/
noncomputable def psu (μ s : ℕ) : ℝ := ((μ * s + (μ - 1) : ℕ) : ℝ) ^ 2
noncomputable def psg (μ s : ℕ) : ℝ := ((9 - ((μ * s : ℕ) : ℝ)) / 9) ^ 2

lemma digW_u : DigW Gu phu where
  nn p := by unfold Gu; positivity
  step a d ha hd := by
    unfold Gu phu
    rw [dp_rec (by omega : 0 < 10 * a + d), Nat.mul_add_mod, Nat.mod_eq_of_lt hd,
      Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hd, add_zero]
    push_cast; ring

lemma digW_g : DigW Gg phg where
  nn p := by unfold Gg; positivity
  step a d _ hd := by
    unfold Gg phg
    rw [fp_rec (10 * a + d), Nat.mul_add_mod, Nat.mod_eq_of_lt hd,
      Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hd, add_zero]
    ring

lemma phu_le_psu {μ : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) : ∀ d < 10, phu d ≤ psu μ (d / μ) := by
  intro d hd
  unfold phu psu
  have : d ≤ μ * (d / μ) + (μ - 1) := by rcases h with rfl | rfl | rfl <;> omega
  have : (d:ℝ) ≤ ((μ * (d / μ) + (μ - 1) : ℕ) : ℝ) := by exact_mod_cast this
  gcongr

lemma phg_le_psg {μ : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) : ∀ d < 10, phg d ≤ psg μ (d / μ) := by
  intro d hd
  unfold phg psg
  have h1 : ((μ * (d / μ) : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d μ
  have h2 : (d:ℝ) ≤ 9 := by exact_mod_cast (by omega : d ≤ 9)
  have : (0:ℝ) ≤ (9 - (d:ℝ)) / 9 := div_nonneg (by linarith) (by norm_num)
  gcongr

lemma wu_le (e v : ℕ) (_ : 10 ^ (e+1) ≤ v) : Gu v ≤ 81 ^ e * Gu (v / 10 ^ e) := by
  unfold Gu
  have h : (dp v : ℝ) ≤ 9 ^ e * dp (v / 10 ^ e) := by exact_mod_cast dp_le_div_pow v e
  calc (dp v : ℝ) ^ 2 ≤ (9 ^ e * dp (v / 10 ^ e)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm e 2, pow_mul]; norm_num

lemma wg_le (e v : ℕ) (_ : 10 ^ (e+1) ≤ v) : Gg v ≤ 1 ^ e * Gg (v / 10 ^ e) := by
  unfold Gg
  have := fp_le_div_pow v e
  have := fp_nonneg v
  rw [one_pow, one_mul]; gcongr

lemma sum_phu : ∑ d ∈ range 10, phu d = 285 := by simp [sum_range_succ, phu]; norm_num
lemma sum_phg : ∑ d ∈ range 10, phg d = 285/81 := by simp [sum_range_succ, phg]; norm_num


/-- block sum of `P(A/q-1)^2` at level `i+1`. -/
lemma blockA {μ ν : ℕ} (hμ : μ = 1 ∨ μ = 2 ∨ μ = 5) (hμν : ν * μ = 10)
    {n κ0 i K e Q0 Q1 L H st A : ℕ} (hK : K = κ0 + 2 * (i+1) + e) (hn : 0 < n)
    (hB : n * 10 ^ K < A) (hB' : A ≤ (n+1) * 10 ^ K)
    (hsp : μ * Q1 ^ 2 ≤ st * n * 10 ^ κ0) (hH : (n+1) * 10 ^ κ0 ≤ H * (Q0 * μ)) (hL : 1 ≤ L)
    (hL' : L * (Q1 * μ) ≤ n * 10 ^ κ0)
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ A)
    (hQ : ∀ q ∈ Q, Q0 * 10 ^ (i+1) ≤ q ∧ q < Q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, (dp (A/q-1) : ℝ) ^ 2 ≤
      81 ^ e * ((∑ s ∈ range ν, psu μ s) * (285 ^ i * ∑ a ∈ Ico (μ*L) (μ*H), Gu a)) := by
  have hA : 0 < A := by omega
  have hx : ∀ q ∈ Q, 1 ≤ A / q := fun q hq =>
    Nat.div_pos (Nat.le_of_dvd hA (hd q hq)) (Nat.pos_of_dvd_of_pos (hd q hq) hA)
  have := block_bound digW_u (fun s => by unfold psu; positivity) hμν (phu_le_psu hμ)
    (κ := 81) (by norm_num) (e := e) (wu_le e) hK hn hB hB' hsp hH hL Q (fun q => A/q) (fun q => A/q-1)
    (fun q hq => Nat.div_mul_cancel (hd q hq)) hQ hst
    (fun q hq => by have := hx q hq; show A/q-1 < A/q; omega)
    (fun q hq q' hq' => by
      have := hx q hq; have := hx q' hq'; show A/q-1 + A/q' = A/q'-1 + A/q; omega)
    (fun q hq => by
      show _ ≤ A/q-1
      by_contra hcon
      have h1 : A / q ≤ 10 ^ (i+1) * L * (μ * 10 ^ e) := by omega
      have h2 : A ≤ n * 10 ^ K := by
        calc A = A/q*q := (Nat.div_mul_cancel (hd q hq)).symm
          _ ≤ 10 ^ (i+1) * L * (μ * 10 ^ e) * (Q1 * 10 ^ (i+1)) := Nat.mul_le_mul h1 (hQ q hq).2.le
          _ = L * (Q1 * μ) * (10 ^ (2*(i+1)) * 10 ^ e) := by ring
          _ ≤ n * 10 ^ κ0 * (10 ^ (2*(i+1)) * 10 ^ e) := by gcongr
          _ = n * 10 ^ K := by rw [hK, pow_add, pow_add]; ring
      omega)
  rw [sum_phu] at this
  exact this

/-- block sum of `f(b/q-1)^2` at level `i+1`, for cofactors with `b/q ≥ 100`. -/
lemma blockB {μ ν : ℕ} (hμ : μ = 1 ∨ μ = 2 ∨ μ = 5) (hμν : ν * μ = 10)
    {n κ0 i K e Q0 Q1 L H st b R : ℕ} (hK : K = κ0 + 2 * (i+1) + e) (hn : 0 < n)
    (hB : n * 10 ^ K < 10 ^ R * b) (hB' : 10 ^ R * b ≤ (n+1) * 10 ^ K)
    (hsp : μ * Q1 ^ 2 ≤ st * n * 10 ^ κ0) (hH : (n+1) * 10 ^ κ0 ≤ H * (Q0 * μ)) (hL : 1 ≤ L)
    (hL' : 100 * (L * (Q1 * μ)) ≤ 99 * (n * 10 ^ κ0))
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ b) (h100 : ∀ q ∈ Q, 100 ≤ b / q)
    (hQ : ∀ q ∈ Q, Q0 * 10 ^ (i+1) ≤ q ∧ q < Q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, fp (b/q-1) ^ 2 ≤
      (∑ s ∈ range ν, psg μ s) * ((285/81) ^ i * ∑ a ∈ Ico (μ*L) (μ*H), Gg a) := by
  have hR : 0 < 10 ^ R := by positivity
  have hXX : ∀ q ∈ Q, 10 ^ R * (b/q) * q = 10 ^ R * b := fun q hq => by
    rw [mul_assoc, Nat.div_mul_cancel (hd q hq)]
  have hVX : ∀ q ∈ Q, (b/q-1) * 10 ^ R + 10 ^ R = 10 ^ R * (b/q) := fun q hq => by
    have := h100 q hq
    obtain ⟨x, hx⟩ : ∃ x, b/q = x+1 := ⟨b/q-1, by omega⟩
    rw [hx, Nat.add_sub_cancel]; ring
  have := block_bound digW_g (fun s => by unfold psg; positivity) hμν (phg_le_psg hμ)
    (κ := 1) (by norm_num) (e := e) (wg_le e) hK hn hB hB' hsp hH hL Q
    (fun q => 10 ^ R * (b/q)) (fun q => (b/q-1) * 10 ^ R) hXX hQ hst
    (fun q hq => by have := hVX q hq; show (b/q-1) * 10 ^ R < 10 ^ R * (b/q); omega)
    (fun q hq q' hq' => by
      have := hVX q hq; have := hVX q' hq'
      show (b/q-1) * 10 ^ R + 10 ^ R * (b/q') = (b/q'-1) * 10 ^ R + 10 ^ R * (b/q); omega)
    (fun q hq => by
      show _ ≤ (b/q-1) * 10 ^ R
      by_contra hcon
      have h1 := hVX q hq
      have h2 : 100 * 10 ^ R ≤ 10 ^ R * (b/q) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (h100 q hq)
      have h3 : 99 * (10 ^ R * (b/q)) < 100 * (10 ^ (i+1) * L * (μ * 10 ^ e)) := by omega
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · have := h100 q hq; rw [h0, Nat.div_zero] at this; omega
        · exact h0
      have h4 : 99 * (10 ^ R * b) < 99 * (n * 10 ^ K) := by
        calc 99 * (10 ^ R * b) = 99 * (10 ^ R * (b/q)) * q := by rw [← hXX q hq]; ring
          _ < 100 * (10 ^ (i+1) * L * (μ * 10 ^ e)) * q := Nat.mul_lt_mul_of_pos_right h3 hq0
          _ ≤ 100 * (10 ^ (i+1) * L * (μ * 10 ^ e)) * (Q1 * 10 ^ (i+1)) :=
              Nat.mul_le_mul_left _ (hQ q hq).2.le
          _ = 100 * (L * (Q1 * μ)) * (10 ^ (2*(i+1)) * 10 ^ e) := by ring
          _ ≤ 99 * (n * 10 ^ κ0) * (10 ^ (2*(i+1)) * 10 ^ e) := by gcongr
          _ = 99 * (n * 10 ^ K) := by rw [hK, pow_add, pow_add]; ring
      omega)
  rw [sum_phg, one_pow, one_mul] at this
  simpa only [Gg, fp_mul_pow] using this


/-- weighted AM-GM for one block. -/
lemma amgm_sum (Q : Finset ℕ) (f g : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ q ∈ Q, f q * g q ≤ (t * ∑ q ∈ Q, f q ^ 2 + (∑ q ∈ Q, g q ^ 2) / t) / 2 := by
  rw [mul_sum, sum_div, ← sum_add_distrib, sum_div]
  refine sum_le_sum fun q _ => ?_
  have h : 0 ≤ (t * f q - g q) ^ 2 / t := by positivity
  have e : (t * f q - g q) ^ 2 / t = t * f q ^ 2 + g q ^ 2 / t - 2 * (f q * g q) := by
    field_simp; ring
  linarith

lemma dp_nines (m R : ℕ) : dp ((m+1) * 10 ^ R - 1) = 9 ^ R * dp m := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hp : 0 < (m+1) * 10 ^ R := by positivity
    have e : (m+1) * 10 ^ (R+1) - 1 = 10 * ((m+1) * 10 ^ R - 1) + 9 := by
      rw [pow_succ, ← mul_assoc]; omega
    rw [e, dp_rec (by omega), Nat.mul_add_mod, Nat.mul_add_div (by norm_num), pow_succ]
    norm_num
    rw [ih]; ring

/-- scaling `A` by `10^R` multiplies every term by `9^R`. -/
lemma dp_scale {A q : ℕ} (hA : 0 < A) (h : q ∣ A) (R : ℕ) :
    dp (A * 10 ^ R / q - 1) = 9 ^ R * dp (A / q - 1) := by
  have hq : 0 < q := Nat.pos_of_dvd_of_pos h hA
  have hx : 0 < A / q := Nat.div_pos (Nat.le_of_dvd hA h) hq
  rw [Nat.mul_comm A, Nat.mul_div_assoc _ h, Nat.mul_comm]
  have := dp_nines (A/q-1) R
  rwa [Nat.sub_add_cancel hx] at this

lemma rpow_scale (A R : ℕ) : ((A * 10 ^ R : ℕ) : ℝ) ^ al = (A:ℝ) ^ al * 9 ^ R := by
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 10 R, ← Real.rpow_mul (by norm_num),
    mul_comm (R:ℝ), Real.rpow_mul (by norm_num), ten_rpow_al, Real.rpow_natCast]

/-! ### digit sums as natural number functions -/

def sq10 (d : ℕ) : ℕ := d * (d - 1) * (2 * d - 1) / 6
def dpn : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, p => if p = 0 then 1 else (p % 10) * dpn f (p / 10)
def fpn : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, p => (9 - p % 10) * fpn f (p / 10)
def Cu : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, H => if H = 0 then 0 else 285 * Cu f (H / 10) + 1 + dpn f (H / 10) ^ 2 * sq10 (H % 10)
def Cg : ℕ → ℕ → ℕ
  | 0, H => H
  | f+1, H => 285 * Cg f (H / 10) + fpn f (H / 10) ^ 2 * (285 - sq10 (10 - H % 10))

lemma dpn_eq : ∀ f p, p < 10 ^ f → dpn f p = dp p
  | 0, p, h => by
      have : p = 0 := by simpa using h
      subst this; simp [dpn, dp_zero]
  | f+1, p, h => by
      unfold dpn
      split_ifs with h0
      · rw [h0, dp_zero]
      · rw [dp_rec (Nat.pos_of_ne_zero h0), dpn_eq f (p/10) (by rw [pow_succ] at h; omega)]

lemma fpn_eq : ∀ f p, p < 10 ^ f → (fpn f p : ℝ) = 9 ^ f * fp p
  | 0, p, h => by
      have : p = 0 := by simpa using h
      subst this; simp [fpn, fp_zero]
  | f+1, p, h => by
      unfold fpn
      have h9 : p % 10 ≤ 9 := by omega
      rw [fp_rec p, Nat.cast_mul, Nat.cast_sub h9, fpn_eq f (p/10) (by rw [pow_succ] at h; omega), pow_succ]
      push_cast; ring

lemma sum_Gu_digit (a d : ℕ) (ha : 1 ≤ a) (hd : d ≤ 10) :
    ∑ r ∈ range d, Gu (10 * a + r) = Gu a * (sq10 d : ℝ) := by
  have : ∀ r ∈ range d, Gu (10 * a + r) = Gu a * (r:ℝ) ^ 2 := fun r hr =>
    digW_u.step a r ha (by have := mem_range.mp hr; omega)
  rw [sum_congr rfl this, ← mul_sum]
  congr 1
  interval_cases d <;> simp [sum_range_succ, sq10] <;> norm_num

lemma sum_Gg_digit (a d : ℕ) (hd : d ≤ 10) :
    ∑ r ∈ range d, Gg (10 * a + r) = Gg a * (((285 - sq10 (10 - d) : ℕ) : ℝ) / 81) := by
  have : ∀ r ∈ range d, Gg (10 * a + r) = Gg a * phg r := fun r hr => by
    have hr' : r < 10 := by have := mem_range.mp hr; omega
    unfold Gg phg
    rw [fp_rec (10 * a + r), Nat.mul_add_mod, Nat.mod_eq_of_lt hr',
      Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hr', add_zero]
    ring
  rw [sum_congr rfl this, ← mul_sum]
  congr 1
  interval_cases d <;> simp [sum_range_succ, sq10, phg] <;> norm_num

lemma sum_range_split (F : ℕ → ℝ) (H : ℕ) :
    ∑ p ∈ range H, F p = ∑ a ∈ range (H/10), ∑ r ∈ range 10, F (10 * a + r)
      + ∑ r ∈ range (H % 10), F (10 * (H/10) + r) := by
  have h1 := sum_Ico_mul 10 0 (H/10) (by norm_num) F
  rw [mul_zero, ← range_eq_Ico, ← range_eq_Ico] at h1
  rw [← h1]
  conv_lhs => rw [← Nat.div_add_mod H 10]
  rw [sum_range_add]

lemma Cu_eq : ∀ f H, H < 10 ^ f → (Cu f H : ℝ) = ∑ p ∈ range H, Gu p
  | 0, H, h => by
      have : H = 0 := by simpa using h
      subst this; simp [Cu]
  | f+1, H, h => by
      unfold Cu
      split_ifs with h0
      · subst h0; simp
      · have hlt : H/10 < 10 ^ f := by rw [pow_succ] at h; omega
        rw [sum_range_split, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Cu_eq f _ hlt, Nat.cast_mul,
          Nat.cast_pow, dpn_eq f _ hlt]
        have g0 : Gu 0 = 1 := by simp [Gu, dp_zero]
        have gd : ∀ r, 1 ≤ r → r < 10 → Gu r = (r:ℝ)^2 := fun r h1 h2 => by
          unfold Gu
          rw [dp_rec (by omega), Nat.mod_eq_of_lt h2, Nat.div_eq_of_lt h2, dp_zero, mul_one]
        have hz : ∀ d, 1 ≤ d → d ≤ 10 → ∑ r ∈ range d, Gu (10 * 0 + r) = 1 + (sq10 d : ℝ) := by
          intro d h1 h2
          obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d-1, by omega⟩
          rw [sum_range_succ', show Gu (10*0+0) = 1 by simpa using g0]
          have : ∀ r ∈ range c, Gu (10 * 0 + (r+1)) = ((r:ℝ)+1)^2 := fun r hr => by
            have := mem_range.mp hr
            rw [mul_zero, zero_add, gd (r+1) (by omega) (by omega)]; push_cast; ring
          rw [sum_congr rfl this, add_comm]
          congr 1
          have : c ≤ 9 := by omega
          interval_cases c <;> simp [sum_range_succ, sq10] <;> norm_num
        rcases Nat.eq_zero_or_pos (H/10) with ha | ha
        · rw [ha]
          have hm : 1 ≤ H % 10 := by omega
          rw [hz _ hm (by omega)]
          simp [dp_zero]
        · rw [sum_Gu_digit _ _ ha (by omega)]
          obtain ⟨a, haa⟩ : ∃ a, H/10 = a+1 := ⟨H/10-1, by omega⟩
          rw [haa, sum_range_succ' (fun p => Gu p), sum_range_succ' (fun a => ∑ r ∈ range 10, Gu (10 * a + r)),
            hz 10 (by norm_num) le_rfl, g0]
          have : ∀ i ∈ range a, ∑ r ∈ range 10, Gu (10*(i+1)+r) = 285 * Gu (i+1) := fun i _ => by
            rw [sum_Gu_digit _ _ (by omega) le_rfl, mul_comm]; norm_num [sq10]
          rw [sum_congr rfl this, ← mul_sum]
          have : (sq10 10 : ℝ) = 285 := by norm_num [sq10]
          rw [this]; unfold Gu; push_cast; ring

lemma Cg_eq : ∀ f H, H < 10 ^ f → (Cg f H : ℝ) = 81 ^ f * ∑ p ∈ range H, Gg p
  | 0, H, h => by
      have : H = 0 := by simpa using h
      subst this; simp [Cg]
  | f+1, H, h => by
      unfold Cg
      have hlt : H/10 < 10 ^ f := by rw [pow_succ] at h; omega
      rw [sum_range_split, Nat.cast_add, Nat.cast_mul, Cg_eq f _ hlt, Nat.cast_mul,
          Nat.cast_pow, fpn_eq f _ hlt, sum_Gg_digit _ _ (by omega)]
      have : ∀ i ∈ range (H/10), ∑ r ∈ range 10, Gg (10*i+r) = 285/81 * Gg i := fun i _ => by
        rw [sum_Gg_digit _ _ le_rfl, mul_comm]; norm_num [sq10]
      rw [sum_congr rfl this, ← mul_sum, pow_succ (81:ℝ)]
      have e : (9:ℝ)^f * 9^f = 81^f := by rw [← mul_pow]; norm_num
      unfold Gg
      push_cast
      linear_combination ((285 - sq10 (10 - H % 10) : ℕ) : ℝ) * (fp (H/10))^2 * e

lemma Cu_Ico {f x y : ℕ} (hx : x < 10^f) (hy : y < 10^f) :
    ∑ p ∈ Ico x y, Gu p ≤ ((Cu f y - Cu f x : ℕ) : ℝ) := by
  rcases le_total x y with h | h
  · rw [sum_Ico_eq_sub _ h, ← Cu_eq f y hy, ← Cu_eq f x hx]
    have : (Cu f y : ℝ) ≤ ((Cu f y - Cu f x : ℕ):ℝ) + Cu f x := by exact_mod_cast (by omega : Cu f y ≤ Cu f y - Cu f x + Cu f x)
    linarith
  · rw [Ico_eq_empty_of_le h]; simp

lemma Cg_Ico {f x y : ℕ} (hx : x < 10^f) (hy : y < 10^f) :
    81 ^ f * ∑ p ∈ Ico x y, Gg p ≤ ((Cg f y - Cg f x : ℕ) : ℝ) := by
  rcases le_total x y with h | h
  · rw [sum_Ico_eq_sub _ h, mul_sub, ← Cg_eq f y hy, ← Cg_eq f x hx]
    have : (Cg f y : ℝ) ≤ ((Cg f y - Cg f x : ℕ):ℝ) + Cg f x := by exact_mod_cast (by omega : Cg f y ≤ Cg f y - Cg f x + Cg f x)
    linarith
  · rw [Ico_eq_empty_of_le h]; simp

/-! ### the finite table -/

structure Blk where
  q0 : ℕ
  q1 : ℕ
  tn : ℕ
  tp : ℕ

def kapA (s Q : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f+1, k => if Q ≤ s * 10 ^ k then k else kapA s Q f (k+1)
def muA (s Q k : ℕ) : ℕ := if 5 * Q ≤ s * 10 ^ k then 5 else if 2 * Q ≤ s * 10 ^ k then 2 else 1
def psi (μ : ℕ) : ℕ := if μ = 5 then 97 else if μ = 2 then 165 else 285

def okK (st n L : ℕ) (B : Blk) (k μ H : ℕ) : Bool :=
  decide (μ * B.q1 ^ 2 ≤ st * n * 10 ^ k) && decide (1 ≤ L) && decide (μ * H < 10 ^ 6)
    && decide (μ * L < 10 ^ 6) && decide (k ≤ 6) && decide (0 < B.q0 * μ)
def hiK (n : ℕ) (B : Blk) (k μ : ℕ) : ℕ := (n+1) * 10 ^ k / (B.q0 * μ) + 1
def loU (n : ℕ) (B : Blk) (k μ : ℕ) : ℕ := n * 10 ^ k / (B.q1 * μ)
def loG (n : ℕ) (B : Blk) (k μ : ℕ) : ℕ := 99 * n * 10 ^ k / (100 * (B.q1 * μ))
def kk (st n : ℕ) (B : Blk) : ℕ := kapA (st * n) (B.q1 ^ 2) 7 0
def mm (st n : ℕ) (B : Blk) : ℕ := muA (st * n) (B.q1 ^ 2) (kk st n B)

def uok (st n : ℕ) (B : Blk) : Bool :=
  okK st n (loU n B (kk st n B) (mm st n B)) B (kk st n B) (mm st n B) (hiK n B (kk st n B) (mm st n B))
def gok (st n : ℕ) (B : Blk) : Bool :=
  okK st n (loG n B (kk st n B) (mm st n B)) B (kk st n B) (mm st n B) (hiK n B (kk st n B) (mm st n B))
def uval (st n : ℕ) (B : Blk) : ℕ :=
  psi (mm st n B) * (Cu 6 (mm st n B * hiK n B (kk st n B) (mm st n B))
    - Cu 6 (mm st n B * loU n B (kk st n B) (mm st n B))) * 81 ^ (6 - kk st n B)
def gval (st n : ℕ) (B : Blk) : ℕ :=
  psi (mm st n B) * (Cg 6 (mm st n B * hiK n B (kk st n B) (mm st n B))
    - Cg 6 (mm st n B * loG n B (kk st n B) (mm st n B)))

lemma muA_cases (s Q k : ℕ) : muA s Q k = 1 ∨ muA s Q k = 2 ∨ muA s Q k = 5 := by
  unfold muA; split_ifs <;> simp

lemma psi_u {μ ν : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) (hν : ν * μ = 10) :
    ∑ s ∈ range ν, psu μ s = psi μ := by
  rcases h with rfl | rfl | rfl
  · obtain rfl : ν = 10 := by omega
    simp [sum_range_succ, psu, psi]; norm_num
  · obtain rfl : ν = 5 := by omega
    simp [sum_range_succ, psu, psi]; norm_num
  · obtain rfl : ν = 2 := by omega
    simp [sum_range_succ, psu, psi]; norm_num

lemma psi_g {μ ν : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) (hν : ν * μ = 10) :
    ∑ s ∈ range ν, psg μ s = (psi μ : ℝ) / 81 := by
  rcases h with rfl | rfl | rfl
  · obtain rfl : ν = 10 := by omega
    simp [sum_range_succ, psg, psi]; norm_num
  · obtain rfl : ν = 5 := by omega
    simp [sum_range_succ, psg, psi]; norm_num
  · obtain rfl : ν = 2 := by omega
    simp [sum_range_succ, psg, psi]; norm_num

lemma nu_ex {μ : ℕ} (h : μ = 1 ∨ μ = 2 ∨ μ = 5) : ∃ ν, ν * μ = 10 := by
  rcases h with rfl | rfl | rfl
  · exact ⟨10, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨2, rfl⟩

lemma le_hiK (n : ℕ) (B : Blk) (k μ : ℕ) (h : 0 < B.q0 * μ) :
    (n+1) * 10 ^ k ≤ hiK n B k μ * (B.q0 * μ) := by
  unfold hiK
  exact (Nat.lt_div_mul_add h).le.trans (le_of_eq (by ring))

lemma ublock {st n K i e A : ℕ} {B : Blk} (hok : uok st n B = true) (hn : 0 < n)
    (hK : K = 6 + 2 * (i+1) + e) (hB : n * 10 ^ K < A) (hB' : A ≤ (n+1) * 10 ^ K)
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ A)
    (hQ : ∀ q ∈ Q, B.q0 * 10 ^ (i+1) ≤ q ∧ q < B.q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, (dp (A/q-1) : ℝ) ^ 2 ≤ 81 ^ e * 285 ^ i * (uval st n B : ℝ) := by
  unfold uok okK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have hμ : mm st n B = 1 ∨ mm st n B = 2 ∨ mm st n B = 5 := muA_cases _ _ _
  obtain ⟨ν, hν⟩ := nu_ex hμ
  unfold uval
  set k := kk st n B
  set μ := mm st n B
  have hL' : loU n B k μ * (B.q1 * μ) ≤ n * 10 ^ k := Nat.div_mul_le_self _ _
  have key := blockA hμ hν (K := K) (e := e + (6 - k)) (κ0 := k) (i := i) (by omega) hn hB hB' h1
    (le_hiK n B k μ h6) h2 hL' Q hd hQ hst
  refine key.trans ?_
  rw [psi_u hμ hν, pow_add]
  have hc := Cu_Ico (f := 6) h4 h3
  push_cast
  calc (81:ℝ) ^ e * 81 ^ (6-k) * ((psi μ : ℝ) * (285 ^ i * ∑ a ∈ Ico (μ * loU n B k μ) (μ * hiK n B k μ), Gu a))
      ≤ 81 ^ e * 81 ^ (6-k) * ((psi μ : ℝ) * (285 ^ i * ((Cu 6 (μ * hiK n B k μ) - Cu 6 (μ * loU n B k μ) : ℕ) : ℝ))) := by
        gcongr
    _ = _ := by ring

lemma gblock {st n K i e b R : ℕ} {B : Blk} (hok : gok st n B = true) (hn : 0 < n)
    (hK : K = 6 + 2 * (i+1) + e) (hB : n * 10 ^ K < 10 ^ R * b) (hB' : 10 ^ R * b ≤ (n+1) * 10 ^ K)
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ b) (h100 : ∀ q ∈ Q, 100 ≤ b / q)
    (hQ : ∀ q ∈ Q, B.q0 * 10 ^ (i+1) ≤ q ∧ q < B.q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, fp (b/q-1) ^ 2 ≤ (285/81) ^ i * ((gval st n B : ℝ) / 81 ^ 7) := by
  unfold gok okK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
  have hμ : mm st n B = 1 ∨ mm st n B = 2 ∨ mm st n B = 5 := muA_cases _ _ _
  obtain ⟨ν, hν⟩ := nu_ex hμ
  unfold gval
  set k := kk st n B
  set μ := mm st n B
  have hL' : 100 * (loG n B k μ * (B.q1 * μ)) ≤ 99 * (n * 10 ^ k) := by
    have := Nat.div_mul_le_self (99 * n * 10 ^ k) (100 * (B.q1 * μ))
    unfold loG
    calc _ = 99 * n * 10 ^ k / (100 * (B.q1 * μ)) * (100 * (B.q1 * μ)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have key := blockB hμ hν (K := K) (e := e + (6 - k)) (κ0 := k) (i := i) (by omega) hn hB hB' h1
    (le_hiK n B k μ h6) h2 hL' Q hd h100 hQ hst
  refine key.trans ?_
  rw [psi_g hμ hν]
  have hc := Cg_Ico (f := 6) h4 h3
  set S := ∑ a ∈ Ico (μ * loG n B k μ) (μ * hiK n B k μ), Gg a
  have hS : S ≤ ((Cg 6 (μ * hiK n B k μ) - Cg 6 (μ * loG n B k μ) : ℕ) : ℝ) / 81 ^ 6 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  calc (psi μ : ℝ) / 81 * ((285/81) ^ i * S)
      ≤ (psi μ : ℝ) / 81 * ((285/81) ^ i * (((Cg 6 (μ * hiK n B k μ) - Cg 6 (μ * loG n B k μ) : ℕ) : ℝ) / 81 ^ 6)) := by
        gcongr
    _ = _ := by ring

/-! ### covering all cofactors `≥ 10 N` by blocks -/

def chainOK : ℕ → List Blk → ℕ → Bool
  | a, [], c => decide (a = c)
  | a, B :: t, c => decide (B.q0 = a) && chainOK B.q1 t c

def nob : Blk := ⟨0, 0, 0, 0⟩

lemma chain_cover {T q : ℕ} : ∀ (l : List Blk) (a c : ℕ), chainOK a l c = true → a * T ≤ q → q < c * T →
    ∃ j < l.length, (l.getD j nob).q0 * T ≤ q ∧ q < (l.getD j nob).q1 * T
  | [], a, c, h, h1, h2 => by
      have : a = c := by simpa [chainOK] using h
      subst this; omega
  | B :: t, a, c, h, h1, h2 => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      rcases Nat.lt_or_ge q (B.q1 * T) with h3 | h3
      · exact ⟨0, by simp, by simpa using h1, by simpa using h3⟩
      · obtain ⟨j, hj, h4⟩ := chain_cover t _ c h h3 h2
        exact ⟨j+1, by simpa using hj, by simpa using h4⟩

lemma decade_cover {N q : ℕ} : ∀ I, N * 10 ≤ q → q < N * 10 * 10 ^ I →
    ∃ i < I, N * 10 ^ (i+1) ≤ q ∧ q < N * 10 * 10 ^ (i+1)
  | 0, h1, h2 => by simp at h2; omega
  | I+1, h1, h2 => by
      rcases Nat.lt_or_ge q (N * 10 * 10 ^ I) with h | h
      · obtain ⟨i, hi, h3⟩ := decade_cover I h1 h
        exact ⟨i, by omega, h3⟩
      · exact ⟨I, by omega, by rw [pow_succ', ← mul_assoc]; exact h, h2⟩

lemma sum_getD (F : Blk → ℝ) : ∀ l : List Blk, ∑ j ∈ range l.length, F (l.getD j nob) = (l.map F).sum
  | [] => by simp
  | B :: t => by
      rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD F t, add_comm]
      simp

lemma cell_exists (M : ℕ) (h : 30 ≤ M) : ∃ n K, 30 ≤ n ∧ n < 300 ∧ n * 10 ^ K ≤ M ∧ M < (n+1) * 10 ^ K := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.lt_or_ge M 300 with h1 | h1
    · exact ⟨M, 0, h, h1, by simp, by simp⟩
    · obtain ⟨n, K, h2, h3, h4, h5⟩ := ih (M/10) (by omega) (by omega)
      refine ⟨n, K+1, h2, h3, ?_, ?_⟩
      · rw [pow_succ, ← mul_assoc]; omega
      · rw [pow_succ, ← mul_assoc]; omega

lemma al_le_up : al ≤ 167/175 := by
  unfold al
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  apply le_of_pow_le_pow_left₀ (n := 175) (by norm_num) (by positivity)
  rw [← Real.rpow_natCast ((10:ℝ) ^ (167/175 : ℝ)), ← Real.rpow_mul (by norm_num)]
  norm_num

lemma rpow_al_le {r x : ℝ} (hr : 0 ≤ r) (hx : 1 ≤ x) (h : x ^ 167 ≤ r ^ 175) : x ^ al ≤ r := by
  refine (Real.rpow_le_rpow_of_exponent_le hx al_le_up).trans ?_
  apply le_of_pow_le_pow_left₀ (n := 175) (by norm_num) hr
  rw [← Real.rpow_natCast (x ^ (167/175 : ℝ)), ← Real.rpow_mul (by linarith)]
  norm_num
  exact_mod_cast h

/-- `sum_{x=1}^{M} (6M+125x) (9^2 f(x-1))^2` -/
def zsum (M : ℕ) : ℕ := ∑ x ∈ range M, (6 * M + 125 * (x+1)) * fpn 2 x ^ 2

lemma rpow_frac {x M : ℕ} (hx : 1 ≤ x) (hM : x ≤ M) :
    ((x:ℝ)/M) ^ al ≤ (6 * M + 125 * x) / (131 * M) := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hxM : (x:ℝ) ≤ M := by exact_mod_cast hM
  have h := rpow_one_add_le_one_add_mul_self (s := (x:ℝ)/M - 1) (p := al)
    (by have : 0 ≤ (x:ℝ)/M := by positivity
        linarith) al_pos.le al_le_one
  rw [add_sub_cancel] at h
  refine h.trans ?_
  have h1 : (x:ℝ)/M ≤ 1 := (div_le_one hM0).mpr hxM
  have h2 := al_ge
  have e : (6 * (M:ℝ) + 125 * x) / (131 * M) = 1 + 125/131 * ((x:ℝ)/M - 1) := by field_simp; ring
  rw [e]
  nlinarith

/-- cofactors with `b/q < 100`. -/
lemma small_part {b N : ℕ} {z r0 : ℝ} (hb : 0 < b) (hN : 0 < N) (hr0 : 0 < r0) (hr : r0 ≤ (N:ℝ) ^ al)
    (hz : ∀ M < 100, (zsum M : ℝ) ≤ z * (131 * M * 81 ^ 2))
    (Q : Finset ℕ) (hd : ∀ q ∈ Q, q ∣ b) (hlt : ∀ q ∈ Q, b / q < 100) (hge : ∀ q ∈ Q, N ≤ q) (hz0 : 0 ≤ z) :
    ∑ q ∈ Q, fp (b/q-1) ^ 2 / (q:ℝ) ^ al ≤ z / r0 := by
  classical
  rcases Q.eq_empty_or_nonempty with h | hne
  · subst h; simp; positivity
  obtain ⟨p, hp, hpm⟩ := exists_max_image Q (fun q => b/q) hne
  set M := b/p with hM
  have hq0 : ∀ q ∈ Q, 0 < q := fun q hq => Nat.pos_of_dvd_of_pos (hd q hq) hb
  have hx1 : ∀ q ∈ Q, 1 ≤ b/q := fun q hq => Nat.div_pos (Nat.le_of_dvd hb (hd q hq)) (hq0 q hq)
  have hM1 : 1 ≤ M := hx1 p hp
  have hbM : N * M ≤ b := by
    calc N * M ≤ p * (b/p) := Nat.mul_le_mul_right _ (hge p hp)
      _ = b := Nat.mul_div_cancel' (hd p hp)
  have hMr : (0:ℝ) < M := by exact_mod_cast hM1
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ q ∈ Q, fp (b/q-1) ^ 2 / (q:ℝ) ^ al ≤
      (1 / r0) * ((6 * M + 125 * ((b/q : ℕ):ℝ)) / (131 * M) * fp (b/q-1) ^ 2) := by
    intro q hq
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0 q hq
    have hxr : (0:ℝ) < ((b/q : ℕ):ℝ) := by exact_mod_cast hx1 q hq
    have h1 : (N:ℝ) * M ≤ ((b/q:ℕ):ℝ) * q := by
      have : b/q*q = b := Nat.div_mul_cancel (hd q hq)
      exact_mod_cast hbM.trans this.ge
    have h2 : (N:ℝ) ^ al ≤ (((b/q:ℕ):ℝ)/M) ^ al * (q:ℝ) ^ al := by
      rw [← Real.mul_rpow (by positivity) hqr.le]
      apply Real.rpow_le_rpow hNr.le _ al_pos.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hMr]; exact h1
    have h3 := rpow_frac (hx1 q hq) (hpm q hq)
    have hqa : (0:ℝ) < (q:ℝ)^al := Real.rpow_pos_of_pos hqr _
    have h4 : r0 ≤ (6 * M + 125 * ((b/q : ℕ):ℝ)) / (131 * M) * (q:ℝ) ^ al :=
      hr.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hqa.le))
    have hf := sq_nonneg (fp (b/q-1))
    rw [div_le_iff₀ hqa]
    calc fp (b/q-1) ^ 2 = (1/r0) * (r0 * fp (b/q-1) ^ 2) := by field_simp
      _ ≤ (1/r0) * ((6 * M + 125 * ((b/q : ℕ):ℝ)) / (131 * M) * (q:ℝ) ^ al * fp (b/q-1) ^ 2) := by gcongr
      _ = _ := by ring
  have hinj : Set.InjOn (fun q => b/q-1) (Q : Set ℕ) := by
    intro q hq q' hq' h
    have a1 := hx1 q hq; have a2 := hx1 q' hq'
    have h' : b/q = b/q' := by have : b/q-1 = b/q'-1 := h; omega
    have e1 := Nat.div_mul_cancel (hd q hq); have e2 := Nat.div_mul_cancel (hd q' hq')
    rw [h', ← e2] at e1
    rw [Nat.div_mul_cancel (hd q' hq')] at e1
    have : b/q'*q = b/q'*q' := by rw [e2, ← h', Nat.div_mul_cancel (hd q hq)]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  calc ∑ q ∈ Q, fp (b/q-1) ^ 2 / (q:ℝ) ^ al
      ≤ ∑ q ∈ Q, (1 / r0) * ((6 * M + 125 * ((b/q : ℕ):ℝ)) / (131 * M) * fp (b/q-1) ^ 2) := sum_le_sum hterm
    _ = (1/r0) * ∑ q ∈ Q, (6 * M + 125 * (((b/q-1 : ℕ):ℝ)+1)) / (131 * M) * fp (b/q-1) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun q hq => ?_
        have : ((b/q-1 : ℕ):ℝ) + 1 = ((b/q:ℕ):ℝ) := by
          have := hx1 q hq; exact_mod_cast Nat.sub_add_cancel this
        rw [this]
    _ = (1/r0) * ∑ x ∈ Q.image (fun q => b/q-1), (6 * M + 125 * ((x:ℝ)+1)) / (131 * M) * fp x ^ 2 := by
        rw [sum_image hinj]
    _ ≤ (1/r0) * ∑ x ∈ range M, (6 * M + 125 * ((x:ℝ)+1)) / (131 * M) * fp x ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
          have := hpm q hq; have := hx1 q hq
          rw [mem_range]; show b/q-1 < M; omega
        · intro x _ _; positivity
    _ = (1/r0) * ((zsum M : ℝ) / (131 * M * 81^2)) := by
        congr 1
        unfold zsum
        push_cast
        rw [sum_div]
        refine sum_congr rfl fun x hx => ?_
        have hx2 : x < 10 ^ 2 := by have := mem_range.mp hx; have := hlt p hp; omega
        rw [fpn_eq 2 x hx2]
        field_simp
        norm_num
    _ ≤ (1/r0) * z := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        exact hz M (hlt p hp)
    _ = z / r0 := by ring

lemma amgm2 (Q : Finset ℕ) (f g : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) (hg : ∀ q, 0 ≤ g q) {t t' : ℝ} (ht : 0 < t)
    (ht' : 1 ≤ t * t') :
    ∑ q ∈ Q, f q * g q ≤ (t * ∑ q ∈ Q, f q ^ 2 + t' * ∑ q ∈ Q, g q ^ 2) / 2 := by
  have h := amgm_sum Q f g ht
  have h1 : (∑ q ∈ Q, g q ^ 2) / t ≤ t' * ∑ q ∈ Q, g q ^ 2 := by
    rw [div_le_iff₀ ht]
    have : 0 ≤ ∑ q ∈ Q, g q ^ 2 := sum_nonneg fun q _ => sq_nonneg _
    nlinarith
  linarith

noncomputable def ucoef (st n rn : ℕ) (B : Blk) : ℝ :=
  ((B.tn * uval st n B : ℕ) : ℝ) * 10 ^ 8 / (10 ^ 3 * 729 * 81 ^ 6 * (rn:ℝ) ^ 2)
noncomputable def gcoef (st m : ℕ) (B : Blk) : ℝ :=
  ((B.tp * gval st m B : ℕ) : ℝ) / (10 ^ 6 * 9 * 81 ^ 7)
noncomputable def smallF (b q : ℕ) : ℝ := if b / q < 100 then fp (b/q-1) ^ 2 / (q:ℝ) ^ al else 0

def rnOK (n rn : ℕ) : Bool := decide (rn ^ 131 ≤ n ^ 125 * 10000 ^ 131)
def cOK (cN : ℕ) (B : Blk) : Bool := decide (B.q1 ^ 167 * B.tp ^ 175 ≤ (1000 * cN) ^ 175)

lemma rnOK_rpow {n rn : ℕ} (hn : 0 < n) (hrn : rnOK n rn = true) : (rn:ℝ) / 10 ^ 4 ≤ (n:ℝ) ^ al := by
  have h := of_decide_eq_true hrn
  apply le_rpow_al (by positivity) (by exact_mod_cast hn)
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h2 := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at h2
  have e : ((10000:ℕ):ℝ) = 10 ^ 4 := by norm_num
  rwa [e] at h2

lemma cOK_rpow {cN : ℕ} {B : Blk} (h3 : 0 < B.q1) (htp : 0 < B.tp) (h : cOK cN B = true) :
    (B.q1:ℝ) ^ al ≤ 1000 * cN / B.tp := by
  have h := of_decide_eq_true h
  have htp' : (0:ℝ) < B.tp := by exact_mod_cast htp
  apply rpow_al_le (by positivity) (by exact_mod_cast h3)
  rw [div_pow, le_div_iff₀ (by positivity)]
  have h2 := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul] at h2
  have e : ((1000:ℕ):ℝ) = 1000 := by norm_num
  rwa [e] at h2

lemma cell_rpow {n K A rn : ℕ} (hn : 0 < n) (hB : n * 10 ^ K < A) (hrn : rnOK n rn = true) :
    (rn:ℝ) / 10 ^ 4 * 9 ^ K ≤ (A:ℝ) ^ al := by
  have h1 := rnOK_rpow hn hrn
  have h2 : ((n * 10 ^ K : ℕ) : ℝ) ^ al ≤ (A:ℝ) ^ al :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hB.le) al_pos.le
  rw [rpow_scale] at h2
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2

/-- one block, all three contributions. -/
lemma one_block {st n m rn cN K K' R I i A b : ℕ} {B : Blk} (hn : 0 < n) (hm : 0 < m) (hrn0 : 0 < rn)
    (hrn : rnOK n rn = true)
    (hB1 : 10 ^ 9 ≤ B.tn * B.tp) (hB2 : cOK cN B = true) (hB3 : 0 < B.q1)
    (hu : uok st n B = true) (hg : gok st m B = true) (hi : i < I)
    (hK : 6 + 2 * I ≤ K) (hK' : 6 + 2 * I ≤ K')
    (hA : n * 10 ^ K < A) (hA' : A ≤ (n+1) * 10 ^ K)
    (hb : m * 10 ^ K' < 10 ^ R * b) (hb' : 10 ^ R * b ≤ (m+1) * 10 ^ K')
    (Q : Finset ℕ) (hdA : ∀ q ∈ Q, q ∣ A) (hdb : ∀ q ∈ Q, q ∣ b)
    (hQ : ∀ q ∈ Q, B.q0 * 10 ^ (i+1) ≤ q ∧ q < B.q1 * 10 ^ (i+1))
    (hst : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + st ≤ q') :
    ∑ q ∈ Q, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * ((285/729) ^ i * ucoef st n rn B + (285/729) ^ i * gcoef st m B
        + cN / 1000 * ∑ q ∈ Q, smallF b q) := by
  classical
  obtain ⟨e, he⟩ : ∃ e, K = 6 + 2 * (i+1) + e := ⟨K - (6 + 2*(i+1)), by omega⟩
  obtain ⟨e', he'⟩ : ∃ e', K' = 6 + 2 * (i+1) + e' := ⟨K' - (6 + 2*(i+1)), by omega⟩
  have hA0 : 0 < A := by omega
  have ha : 0 < (A:ℝ) ^ al := Real.rpow_pos_of_pos (by exact_mod_cast hA0) _
  have hw := cell_rpow hn hA hrn
  set a := (A:ℝ) ^ al with hadef
  have htn : 0 < B.tn := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hB1; norm_num at hB1)
  have htp : 0 < B.tp := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hB1; norm_num at hB1)
  have htn' : (0:ℝ) < B.tn := by exact_mod_cast htn
  have htp' : (0:ℝ) < B.tp := by exact_mod_cast htp
  have hrn' : (0:ℝ) < rn := by exact_mod_cast hrn0
  set t : ℝ := B.tn / 10 ^ 3 * 9 ^ (i+1) / a with ht
  set t' : ℝ := B.tp / 10 ^ 6 * a / 9 ^ (i+1) with ht'
  have htpos : 0 < t := by positivity
  have htt : 1 ≤ t * t' := by
    have e1 : t * t' = ((B.tn * B.tp : ℕ):ℝ) / 10 ^ 9 := by
      rw [ht, ht']; push_cast; field_simp; try norm_num
    rw [e1, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hB1
  have key := amgm2 Q (fun q => (dp (A/q-1) : ℝ)) (fun q => fp (b/q-1)) (fun q => by positivity)
    (fun q => fp_nonneg _) htpos htt
  have hU := ublock hu hn he hA hA' Q hdA hQ hst
  have hG := gblock hg hm he' hb hb' (Q.filter (fun q => ¬ b/q < 100)) (fun q hq => hdb q (mem_filter.mp hq).1)
    (fun q hq => not_lt.mp (mem_filter.mp hq).2) (fun q hq => hQ q (mem_filter.mp hq).1)
    (fun q hq q' hq' h => hst q (mem_filter.mp hq).1 q' (mem_filter.mp hq').1 h)
  have p729 : (729:ℝ) ^ (i+1) * 9 ^ (i+1) = 81 ^ (2*(i+1)) := by
    rw [← mul_pow, pow_mul]; norm_num
  have p729' : (729:ℝ) ^ i = 81 ^ i * 9 ^ i := by rw [← mul_pow]; norm_num
  -- the `A` part
  have h1 : t * ∑ q ∈ Q, (dp (A/q-1) : ℝ) ^ 2 ≤ a * ((285/729) ^ i * ucoef st n rn B) := by
    have hw0 : 0 < (rn:ℝ) / 10 ^ 4 * 9 ^ K := by positivity
    have hinv : 1 / a ≤ a / ((rn:ℝ) / 10 ^ 4 * 9 ^ K) ^ 2 := by
      rw [div_le_div_iff₀ ha (by positivity)]; nlinarith
    calc t * ∑ q ∈ Q, (dp (A/q-1) : ℝ) ^ 2
        ≤ t * (81 ^ e * 285 ^ i * (uval st n B : ℝ)) := by gcongr
      _ = (B.tn / 10 ^ 3 * 9 ^ (i+1) * (81 ^ e * 285 ^ i * (uval st n B : ℝ))) * (1 / a) := by rw [ht]; ring
      _ ≤ (B.tn / 10 ^ 3 * 9 ^ (i+1) * (81 ^ e * 285 ^ i * (uval st n B : ℝ))) *
            (a / ((rn:ℝ) / 10 ^ 4 * 9 ^ K) ^ 2) := by gcongr
      _ = a * ((285/729) ^ i * ucoef st n rn B) := by
        have hK2 : ((9:ℝ) ^ K) ^ 2 = 81 ^ 6 * (729 ^ (i+1) * 9 ^ (i+1)) * 81 ^ e := by
          rw [p729, ← pow_mul, mul_comm K 2, pow_mul, he, pow_add, pow_add]; norm_num
        unfold ucoef
        rw [mul_pow, hK2, div_pow (285:ℝ) 729 i, pow_succ (729:ℝ) i]
        push_cast
        field_simp
  -- the `b` part
  have hsplit : ∑ q ∈ Q, fp (b/q-1) ^ 2 =
      ∑ q ∈ Q.filter (fun q => b/q < 100), fp (b/q-1) ^ 2 + ∑ q ∈ Q.filter (fun q => ¬ b/q < 100), fp (b/q-1) ^ 2 :=
    (sum_filter_add_sum_filter_not Q _ _).symm
  have h2 : t' * ∑ q ∈ Q.filter (fun q => ¬ b/q < 100), fp (b/q-1) ^ 2 ≤ a * ((285/729) ^ i * gcoef st m B) := by
    have : 0 < t' := by positivity
    calc _ ≤ t' * ((285/81) ^ i * ((gval st m B : ℝ) / 81 ^ 7)) := by gcongr
      _ = a * ((285/729) ^ i * gcoef st m B) := by
        unfold gcoef
        rw [ht', div_pow (285:ℝ) 81 i, div_pow (285:ℝ) 729 i, p729', pow_succ (9:ℝ) i]
        push_cast
        field_simp
  have h3 : t' * ∑ q ∈ Q.filter (fun q => b/q < 100), fp (b/q-1) ^ 2 ≤ a * (cN / 1000 * ∑ q ∈ Q, smallF b q) := by
    have e1 : ∑ q ∈ Q, smallF b q = ∑ q ∈ Q.filter (fun q => b/q < 100), fp (b/q-1) ^ 2 / (q:ℝ) ^ al := by
      unfold smallF; rw [sum_filter]
    rw [e1, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hqQ := (mem_filter.mp hq).1
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, mul_zero] at hb; omega
      · exact h
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos (hdb q hqQ) hb0
    have hqr : (0:ℝ) < (q:ℝ) ^ al := Real.rpow_pos_of_pos (by exact_mod_cast hq0) _
    have hq1 := cOK_rpow hB3 htp hB2
    have hqa : (q:ℝ) ^ al ≤ 1000 * cN / B.tp * 9 ^ (i+1) := by
      have : (q:ℝ) ^ al ≤ ((B.q1 * 10 ^ (i+1) : ℕ) : ℝ) ^ al :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hQ q hqQ).2.le) al_pos.le
      rw [rpow_scale] at this
      exact this.trans (by gcongr)
    have hf := sq_nonneg (fp (b/q-1))
    have hcoef : t' ≤ a * (cN / 1000) / (q:ℝ) ^ al := by
      rw [le_div_iff₀ hqr]
      calc t' * (q:ℝ) ^ al ≤ t' * (1000 * cN / B.tp * 9 ^ (i+1)) := by gcongr
        _ = a * (cN / 1000) := by rw [ht']; field_simp; norm_num
    calc t' * fp (b/q-1) ^ 2 ≤ a * (cN / 1000) / (q:ℝ) ^ al * fp (b/q-1) ^ 2 := by gcongr
      _ = _ := by ring
  rw [hsplit, mul_add] at key
  calc _ ≤ _ := key
    _ ≤ (a * ((285/729) ^ i * ucoef st n rn B) + (a * (cN / 1000 * ∑ q ∈ Q, smallF b q)
          + a * ((285/729) ^ i * gcoef st m B))) / 2 := by gcongr
    _ = _ := by ring

lemma geom_le (I : ℕ) : ∑ i ∈ range I, ((285:ℝ)/729) ^ i ≤ 729/444 := by
  have h : ∀ J : ℕ, ∑ i ∈ range J, ((285:ℝ)/729) ^ i = (729/444) * (1 - (285/729) ^ J) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0:ℝ) ≤ (285/729) ^ I := by positivity
  linarith

theorem core {st N I n m rn cN uN gN K K' R A b : ℕ} {z r0 : ℝ} {Bs : List Blk} (hN : 0 < N)
    (hch : chainOK N Bs (N*10) = true) (hn : 0 < n) (hm : 0 < m) (hrn0 : 0 < rn)
    (hrn : rnOK n rn = true)
    (hBs : ∀ B ∈ Bs, 10 ^ 9 ≤ B.tn * B.tp ∧ cOK cN B = true ∧ 0 < B.q1)
    (hu : ∀ B ∈ Bs, uok st n B = true) (hg : ∀ B ∈ Bs, gok st m B = true)
    (hU : (Bs.map (ucoef st n rn)).sum ≤ uN / 10 ^ 6) (hG : (Bs.map (gcoef st m)).sum ≤ gN / 10 ^ 6)
    (hr0 : 0 < r0) (hr : r0 ≤ ((N*10:ℕ):ℝ) ^ al) (hz0 : 0 ≤ z)
    (hz : ∀ M < 100, (zsum M : ℝ) ≤ z * (131 * M * 81 ^ 2))
    (hK : 6 + 2 * I ≤ K) (hK' : 6 + 2 * I ≤ K')
    (hA : n * 10 ^ K < A) (hA' : A ≤ (n+1) * 10 ^ K)
    (hb : m * 10 ^ K' < 10 ^ R * b) (hb' : 10 ^ R * b ≤ (m+1) * 10 ^ K')
    (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b)
    (hge : ∀ q ∈ D, N * 10 ≤ q) (hlt : ∀ q ∈ D, q < N * 10 * 10 ^ I)
    (hst : ∀ q ∈ D, ∀ q' ∈ D, q < q' → q + st ≤ q') :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * (729/444 * (uN / 10 ^ 6 + gN / 10 ^ 6) + cN / 1000 * (z / r0)) := by
  classical
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hb; omega
    · exact h
  have ha : 0 ≤ (A:ℝ) ^ al := by positivity
  have hex : ∀ q ∈ D, ∃ p : ℕ × ℕ, p ∈ range I ×ˢ range Bs.length ∧
      (Bs.getD p.2 nob).q0 * 10 ^ (p.1+1) ≤ q ∧ q < (Bs.getD p.2 nob).q1 * 10 ^ (p.1+1) := by
    intro q hq
    obtain ⟨i, hi, h1, h2⟩ := decade_cover I (hge q hq) (hlt q hq)
    obtain ⟨j, hj, h3⟩ := chain_cover Bs N (N*10) hch h1 h2
    exact ⟨(i, j), by simp [hi, hj], h3⟩
  choose! idx hidx using hex
  have hmem : ∀ j < Bs.length, Bs.getD j nob ∈ Bs := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hstep : ∀ p ∈ range I ×ˢ range Bs.length,
      ∑ q ∈ D.filter (fun q => idx q = p), (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * ((285/729) ^ p.1 * ucoef st n rn (Bs.getD p.2 nob)
        + (285/729) ^ p.1 * gcoef st m (Bs.getD p.2 nob)
        + cN / 1000 * ∑ q ∈ D.filter (fun q => idx q = p), smallF b q) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have hB := hmem p.2 (mem_range.mp hp2)
    obtain ⟨c1, c2, c3⟩ := hBs _ hB
    refine one_block hn hm hrn0 hrn c1 c2 c3 (hu _ hB) (hg _ hB) (mem_range.mp hp1) hK hK' hA hA' hb hb' _
      (fun q hq => hdA q (mem_filter.mp hq).1) (fun q hq => hdb q (mem_filter.mp hq).1) (fun q hq => ?_)
      (fun q hq q' hq' h => hst q (mem_filter.mp hq).1 q' (mem_filter.mp hq').1 h)
    obtain ⟨hqD, hqp⟩ := mem_filter.mp hq
    have := (hidx q hqD).2
    rwa [hqp] at this
  have hsmall : ∑ q ∈ D, smallF b q ≤ z / r0 := by
    have e1 : ∑ q ∈ D, smallF b q = ∑ q ∈ D.filter (fun q => b/q < 100), fp (b/q-1) ^ 2 / (q:ℝ) ^ al := by
      unfold smallF; rw [sum_filter]
    rw [e1]
    exact small_part hb0 (by omega) hr0 hr hz _ (fun q hq => hdb q (mem_filter.mp hq).1)
      (fun q hq => (mem_filter.mp hq).2) (fun q hq => hge q (mem_filter.mp hq).1) hz0
  have hrho : (0:ℝ) ≤ ∑ i ∈ range I, ((285:ℝ)/729) ^ i := sum_nonneg fun _ _ => by positivity
  have hgeo := geom_le I
  have hsu : ∑ p ∈ range I ×ˢ range Bs.length, ((285:ℝ)/729) ^ p.1 * ucoef st n rn (Bs.getD p.2 nob)
      ≤ 729/444 * (uN / 10 ^ 6) := by
    rw [← sum_getD] at hU
    rw [sum_product]
    refine (sum_mul_sum (range I) (range Bs.length) (fun i => ((285:ℝ)/729) ^ i)
      (fun j => ucoef st n rn (Bs.getD j nob))).symm.le.trans ?_
    exact mul_le_mul hgeo hU (sum_nonneg fun _ _ => by unfold ucoef; positivity) (by norm_num)
  have hsg : ∑ p ∈ range I ×ˢ range Bs.length, ((285:ℝ)/729) ^ p.1 * gcoef st m (Bs.getD p.2 nob)
      ≤ 729/444 * (gN / 10 ^ 6) := by
    rw [← sum_getD] at hG
    rw [sum_product]
    refine (sum_mul_sum (range I) (range Bs.length) (fun i => ((285:ℝ)/729) ^ i)
      (fun j => gcoef st m (Bs.getD j nob))).symm.le.trans ?_
    exact mul_le_mul hgeo hG (sum_nonneg fun _ _ => by unfold gcoef; positivity) (by norm_num)
  have hmaps : ∀ q ∈ D, idx q ∈ range I ×ˢ range Bs.length := fun q hq => (hidx q hq).1
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_fiberwise_of_maps_to hmaps]
  have hc : (0:ℝ) ≤ cN / 1000 := by positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := mul_le_mul_of_nonneg_left hsmall hc
  linarith

/-- all table checks for one parameter set. `rs` lists lower bounds for `10^4 n^al`, `n = 30..299`. -/
def tabU (st : ℕ) (Bs : List Blk) (uN : ℕ) (n rn : ℕ) : Bool :=
  Bs.all (uok st n) && rnOK n rn && decide (0 < rn) &&
    decide ((Bs.map (fun B => B.tn * uval st n B)).sum * 10 ^ 14 ≤ uN * (10 ^ 3 * 729 * 81 ^ 6 * rn ^ 2))
def tabG (st : ℕ) (Bs : List Blk) (gN : ℕ) (m : ℕ) : Bool :=
  Bs.all (gok st m) && decide ((Bs.map (fun B => B.tp * gval st m B)).sum ≤ gN * (9 * 81 ^ 7))
def tabB (N cN : ℕ) (Bs : List Blk) : Bool :=
  chainOK N Bs (N*10) && Bs.all (fun B => decide (10 ^ 9 ≤ B.tn * B.tp) && cOK cN B && decide (0 < B.q1))
def allU (st : ℕ) (Bs : List Blk) (uN : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, r :: t => tabU st Bs uN n r && allU st Bs uN (n+1) t

lemma allU_get {st uN : ℕ} {Bs : List Blk} : ∀ (l : List ℕ) (a n : ℕ), allU st Bs uN a l = true →
    a ≤ n → n < a + l.length → ∃ rn, tabU st Bs uN n rn = true
  | [], a, n, _, h1, h2 => by simp at h2; omega
  | r :: t, a, n, h, h1, h2 => by
      simp only [allU, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact ⟨r, h.1⟩
      · exact allU_get t (a+1) n h.2 h3 (by simp at h2; omega)

lemma sum_map_mul (Bs : List Blk) (F : Blk → ℕ) (c : ℝ) :
    (Bs.map (fun B => ((F B : ℕ) : ℝ) * c)).sum = (((Bs.map F).sum : ℕ) : ℝ) * c := by
  induction Bs with
  | nil => simp
  | cons B t ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

lemma tabU_sum {st uN n rn : ℕ} {Bs : List Blk} (h : tabU st Bs uN n rn = true) :
    (∀ B ∈ Bs, uok st n B = true) ∧ rnOK n rn = true ∧ 0 < rn ∧ (Bs.map (ucoef st n rn)).sum ≤ uN / 10 ^ 6 := by
  simp only [tabU, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  have hr : (0:ℝ) < rn := by exact_mod_cast h3
  have e : ucoef st n rn = fun B => ((B.tn * uval st n B : ℕ) : ℝ) * (10 ^ 8 / (10 ^ 3 * 729 * 81 ^ 6 * (rn:ℝ) ^ 2)) := by
    funext B; unfold ucoef; ring
  rw [e, sum_map_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (((Bs.map (fun B => B.tn * uval st n B)).sum : ℕ) : ℝ) * 10 ^ 14
      ≤ uN * (10 ^ 3 * 729 * 81 ^ 6 * (rn:ℝ) ^ 2) := by exact_mod_cast h4
  calc _ = (((Bs.map (fun B => B.tn * uval st n B)).sum : ℕ) : ℝ) * 10 ^ 14 := by ring
    _ ≤ _ := h5

lemma tabG_sum {st gN m : ℕ} {Bs : List Blk} (h : tabG st Bs gN m = true) :
    (∀ B ∈ Bs, gok st m B = true) ∧ (Bs.map (gcoef st m)).sum ≤ gN / 10 ^ 6 := by
  simp only [tabG, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  have e : gcoef st m = fun B => ((B.tp * gval st m B : ℕ) : ℝ) * (1 / (10 ^ 6 * 9 * 81 ^ 7)) := by
    funext B; unfold gcoef; ring
  have h5 : (((Bs.map (fun B => B.tp * gval st m B)).sum : ℕ) : ℝ) ≤ gN * (9 * 81 ^ 7) := by exact_mod_cast h.2
  rw [e, sum_map_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def zOK : Bool := (List.range 100).all (fun M => decide (1000 * zsum M ≤ 4477 * (131 * M * 81 ^ 2)))
lemma zOK_true : zOK = true := by decide +kernel

lemma big_cell {X T : ℕ} (hX : 0 < X) :
    ∃ n K, 30 ≤ n ∧ n < 300 ∧ T ≤ K ∧ n * 10 ^ K < X * 10 ^ (T+3) ∧ X * 10 ^ (T+3) ≤ (n+1) * 10 ^ K := by
  have hp : 10 ^ (T+3) ≤ X * 10 ^ (T+3) := Nat.le_mul_of_pos_left _ hX
  have h10 : 10 ^ (T+3) = 1000 * 10 ^ T := by rw [pow_add]; ring
  have hT : 1 ≤ 10 ^ T := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨n, K, h1, h2, h3, h4⟩ := cell_exists (X * 10 ^ (T+3) - 1) (by omega)
  refine ⟨n, K, h1, h2, ?_, by omega, by omega⟩
  by_contra hcon
  have h5 : 10 ^ K ≤ 10 ^ T := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : (n+1) * 10 ^ K ≤ 300 * 10 ^ T := Nat.mul_le_mul (by omega) h5
  omega

/-- The tail bound, for any parameter set whose table checks. -/
theorem tail_gen {st N uN gN cN r0 : ℕ} {Bs : List Blk} {rs : List ℕ} (hN : 0 < N)
    (hTB : tabB N cN Bs = true) (hTU : allU st Bs uN 30 rs = true) (hlen : rs.length = 270)
    (hTG : (List.range' 30 270).all (tabG st Bs gN) = true) (hr0 : 0 < r0) (hr : rnOK (N*10) r0 = true)
    {A b : ℕ} (hA : 0 < A) (hb : 0 < b) (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b)
    (hge : ∀ q ∈ D, N * 10 ≤ q) (hst : ∀ q ∈ D, ∀ q' ∈ D, q < q' → q + st ≤ q') :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤
      (A:ℝ) ^ al / 2 * (729/444 * (uN / 10 ^ 6 + gN / 10 ^ 6) + cN / 1000 * (4477/1000 / (r0 / 10 ^ 4))) := by
  obtain ⟨n, K, n1, n2, hK, hA1, hA2⟩ := big_cell (T := 6 + 2 * A) hA
  obtain ⟨m, K', m1, m2, hK', hb1, hb2⟩ := big_cell (T := 6 + 2 * A) hb
  set R := 6 + 2 * A + 3
  obtain ⟨rn, hrn⟩ := allU_get rs 30 n hTU n1 (by omega)
  obtain ⟨u1, u2, u3, u4⟩ := tabU_sum hrn
  have hgm : tabG st Bs gN m = true := by
    rw [List.all_eq_true] at hTG
    exact hTG m (by rw [List.mem_range'_1]; omega)
  obtain ⟨g1, g2⟩ := tabG_sum hgm
  simp only [tabB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hTB
  have hz : ∀ M < 100, (zsum M : ℝ) ≤ 4477/1000 * (131 * M * 81 ^ 2) := by
    intro M hM
    have h := zOK_true
    simp only [zOK, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
    have h2 : (1000:ℝ) * zsum M ≤ 4477 * (131 * M * 81 ^ 2) := by exact_mod_cast h M hM
    linarith
  have hlt : ∀ q ∈ D, q < N * 10 * 10 ^ A := fun q hq => by
    have h1 := Nat.le_of_dvd hA (hdA q hq)
    have h2 : A < 10 ^ A := Nat.lt_pow_self (by norm_num)
    calc q < 10 ^ A := by omega
      _ ≤ N * 10 * 10 ^ A := Nat.le_mul_of_pos_left _ (by omega)
  have key := core (I := A) (A := A * 10 ^ R) (b := b) (R := R) (r0 := (r0:ℝ)/10^4) (z := 4477/1000) hN hTB.1
    (by omega) (by omega) u3 u2 (fun B hB => ⟨(hTB.2 B hB).1.1, (hTB.2 B hB).1.2, (hTB.2 B hB).2⟩) u1 g1 u4 g2
    (by positivity) (rnOK_rpow (by omega) hr) (by norm_num) hz hK hK' hA1 hA2
    (by rw [mul_comm (10 ^ R) b]; exact hb1) (by rw [mul_comm (10 ^ R) b]; exact hb2) D (fun q hq => (hdA q hq).mul_right _) hdb hge hlt hst
  have h9 : (0:ℝ) < 9 ^ R := by positivity
  have e1 : ∑ q ∈ D, (dp (A * 10 ^ R / q - 1) : ℝ) * fp (b/q-1) = 9 ^ R * ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [dp_scale hA (hdA q hq)]; push_cast; ring
  rw [e1, rpow_scale] at key
  refine le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) h9
  ring

def rs0 : List ℕ := [256724, 264883, 273030, 281166, 289290, 297404, 305507, 313599, 321682, 329755, 337818, 345872, 353917, 361953, 369981, 378000, 386012, 394015, 402010, 409998, 417979, 425952, 433918, 441877, 449829, 457774, 465712, 473645, 481570, 489490, 497403, 505311, 513212, 521108, 528998, 536882, 544761, 552634, 560502, 568364, 576221, 584074, 591921, 599763, 607600, 615432, 623260, 631083, 638901, 646714, 654523, 662328, 670128, 677924, 685716, 693503, 701286, 709065, 716840, 724611, 732377, 740140, 747899, 755654, 763406, 771153, 778897, 786637, 794373, 802106, 809835, 817561, 825283, 833002, 840717, 848429, 856137, 863843, 871545, 879243, 886939, 894631, 902320, 910006, 917688, 925368, 933045, 940718, 948389, 956056, 963721, 971383, 979042, 986698, 994351, 1002001, 1009648, 1017293, 1024935, 1032574, 1040211, 1047844, 1055476, 1063104, 1070730, 1078353, 1085974, 1093592, 1101207, 1108821, 1116431, 1124039, 1131645, 1139248, 1146848, 1154447, 1162042, 1169636, 1177227, 1184816, 1192402, 1199986, 1207568, 1215148, 1222725, 1230300, 1237873, 1245443, 1253012, 1260578, 1268142, 1275703, 1283263, 1290821, 1298376, 1305929, 1313480, 1321029, 1328576, 1336121, 1343664, 1351205, 1358744, 1366281, 1373816, 1381349, 1388880, 1396409, 1403936, 1411461, 1418984, 1426505, 1434024, 1441542, 1449057, 1456571, 1464083, 1471593, 1479101, 1486607, 1494112, 1501614, 1509115, 1516614, 1524112, 1531607, 1539101, 1546593, 1554083, 1561572, 1569059, 1576544, 1584027, 1591509, 1598989, 1606467, 1613944, 1621419, 1628892, 1636364, 1643834, 1651303, 1658769, 1666235, 1673698, 1681160, 1688621, 1696079, 1703537, 1710992, 1718447, 1725899, 1733350, 1740800, 1748248, 1755694, 1763139, 1770582, 1778024, 1785465, 1792904, 1800341, 1807777, 1815212, 1822645, 1830076, 1837507, 1844935, 1852363, 1859788, 1867213, 1874636, 1882057, 1889478, 1896896, 1904314, 1911730, 1919144, 1926558, 1933970, 1941380, 1948789, 1956197, 1963604, 1971009, 1978413, 1985815, 1993216, 2000616, 2008014, 2015412, 2022808, 2030202, 2037596, 2044988, 2052378, 2059768, 2067156, 2074543, 2081929, 2089313, 2096696, 2104078, 2111459, 2118838, 2126216, 2133593, 2140969, 2148343, 2155717, 2163089, 2170460, 2177829, 2185198, 2192565, 2199931, 2207296, 2214660, 2222023, 2229384, 2236744, 2244103, 2251461, 2258818, 2266174, 2273528, 2280881, 2288233, 2295585, 2302934]

def bsA : List Blk := [⟨100, 121, 69289, 14433⟩, ⟨121, 147, 83272, 12009⟩, ⟨147, 178, 100111, 9989⟩, ⟨178, 215, 120023, 8332⟩, ⟨215, 261, 144069, 6942⟩, ⟨261, 316, 173128, 5777⟩, ⟨316, 383, 207891, 4811⟩, ⟨383, 464, 249710, 4005⟩, ⟨464, 562, 299843, 3336⟩, ⟨562, 681, 360078, 2778⟩, ⟨681, 825, 432455, 2313⟩, ⟨825, 1000, 519457, 1926⟩]
theorem tabBA : tabB 100 1406 bsA = true := by decide +kernel
theorem tabUA : allU 1 bsA 142831 30 rs0 = true := by decide +kernel
theorem tabGA : (List.range' 30 270).all (tabG 1 bsA 137589) = true := by decide +kernel
/-- cofactors `q ≥ 1000` contribute at most `6/25 A^al`. -/
theorem tailA {A b : ℕ} (hA : 0 < A) (hb : 0 < b) (D : Finset ℕ) (hdA : ∀ q ∈ D, q ∣ A) (hdb : ∀ q ∈ D, q ∣ b)
    (hge : ∀ q ∈ D, 1000 ≤ q) (hst : ∀ q ∈ D, ∀ q' ∈ D, q < q' → q + 1 ≤ q') :
    ∑ q ∈ D, (dp (A/q-1) : ℝ) * fp (b/q-1) ≤ 6/25 * (A:ℝ) ^ al := by
  have h := tail_gen (by norm_num) tabBA tabUA (by decide +kernel) tabGA (r0 := 7287782) (by norm_num)
    (by decide +kernel) hA hb D hdA hdb hge hst
  refine h.trans ?_
  have ha : 0 ≤ (A:ℝ) ^ al := by positivity
  rw [div_mul_eq_mul_div, mul_comm (6/25:ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num) ha

end A093

namespace A093811.Gap
/-! ### Kernel side: raw natural arithmetic only -/
def pdF (n : ℕ) : ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ r m => Nat.rec 1
  (fun k _ => Nat.mul (Nat.mod (Nat.succ k) 10) (r (Nat.div (Nat.succ k) 10))) m) n
def gdF (n : ℕ) : ℕ → ℕ := Nat.rec (fun _ => 1)
  (fun _ r m => Nat.mul (Nat.sub 9 (Nat.mod m 10)) (r (Nat.div m 10))) n
def Pm (m : ℕ) : ℕ := pdF 7 m
def Gm (m : ℕ) : ℕ := gdF 6 m
def Pf (m : ℕ) : ℕ := Nat.rec (Pm 0) (fun k _ => Pm (Nat.succ k)) m
def Gf (m : ℕ) : ℕ := Nat.rec (Gm 0) (fun k _ => Gm (Nat.succ k)) m
def cU (x y : ℕ) : ℕ := Nat.add x (Nat.sub y x)
def fU (t0 b : ℕ) : ℕ :=
  cU (Nat.mul (Nat.sub 9 (Nat.sub 9 (Nat.sub b (Nat.mul 10 t0)))) (Pf t0))
    (Nat.mul (Nat.mod b 10) (Pf (Nat.div b 10)))
def fV (a t1 : ℕ) : ℕ :=
  cU (Nat.mul (Nat.sub 9 (Nat.mod a 10)) (Gf (Nat.div a 10)))
    (Nat.mul (Nat.mul 9 (Nat.sub t1 (Nat.div a 10))) (Gf t1))
def eU (l h q : ℕ) : ℕ := fU (Nat.div l q) (Nat.div h q)
def eV (l h q : ℕ) : ℕ := fV (Nat.div l q) (Nat.div h q)
def BB : ℕ := 4722366482869645213696
/-- little endian block -/
def bU (l h q0 : ℕ) (rs : List ℕ) : ℕ :=
  List.rec 0 (fun r _ t => Nat.add (eU l h (Nat.add q0 r)) (Nat.mul 4722366482869645213696 t)) rs
/-- big endian block (residues given in increasing order) -/
def bV (l h q0 : ℕ) (rs : List ℕ) : ℕ → ℕ :=
  List.rec (fun acc => acc) (fun r _ t acc =>
    t (Nat.add (eV l h (Nat.add q0 r)) (Nat.mul 4722366482869645213696 acc))) rs
/-- blocks q0 = 20*(i0+0), ..., 20*(i0+n-1), little endian, highest block first -/
def vU (l h W i0 : ℕ) (rs : List ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (fun t => t) (fun i r t => r (Nat.add (bU l h (Nat.mul 20 (Nat.add i0 i)) rs) (Nat.mul W t))) n
def vV (l h W i0 : ℕ) (rs : List ℕ) (n : ℕ) (t : ℕ) : ℕ :=
  Nat.rec t (fun i t => Nat.add (Nat.mul t W) (bV l h (Nat.mul 20 (Nat.add i0 i)) rs 0)) n

/-! ### Digit products -/
open Finset
def dp (m : ℕ) : ℕ := (Nat.digits 10 m).prod
noncomputable def fp (m : ℕ) : ℝ := ((Nat.digits 10 m).map (fun d : ℕ => (9-(d:ℝ))/9)).prod

lemma dp_rec {m : ℕ} (hm : 0 < m) : dp m = (m % 10) * dp (m / 10) := by
  unfold dp; rw [Nat.digits_of_two_le_of_pos (by norm_num) hm, List.prod_cons]
lemma fp_rec (m : ℕ) : fp m = (9 - ((m % 10 : ℕ) : ℝ)) / 9 * fp (m / 10) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [fp]
  · unfold fp; rw [Nat.digits_of_two_le_of_pos (by norm_num) hm, List.map_cons, List.prod_cons]
lemma dig_le (m : ℕ) : ((m % 10 : ℕ) : ℝ) ≤ 9 := by
  have : m % 10 ≤ 9 := by omega
  exact_mod_cast this
lemma fp_nonneg (m : ℕ) : 0 ≤ fp m := by
  unfold fp
  apply List.prod_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have : d < 10 := Nat.digits_lt_base (by decide) hd
  have : (d : ℝ) ≤ 9 := by exact_mod_cast (show d ≤ 9 by omega)
  linarith
lemma fp_le_div (m : ℕ) : fp m ≤ fp (m / 10) := by
  rw [fp_rec m]
  have h := dig_le m
  have h0 : (0:ℝ) ≤ ((m % 10 : ℕ) : ℝ) := by positivity
  have := fp_nonneg (m/10)
  nlinarith
lemma fp_le_pow (m e : ℕ) : fp m ≤ fp (m / 10 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact ih.trans (fp_le_div _)
lemma fp_le_one (m : ℕ) : fp m ≤ 1 := by
  have h := fp_le_pow m m
  rw [Nat.div_eq_of_lt (Nat.lt_pow_self (by norm_num))] at h
  simpa [fp] using h
lemma dp_le_div (m : ℕ) : dp m ≤ 9 * dp (m / 10) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · rw [dp_rec hm]; exact Nat.mul_le_mul_right _ (by omega)
lemma dp_le_pow (m e : ℕ) : dp m ≤ 9 ^ e * dp (m / 10 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ 10, ← Nat.div_div_eq_div_mul, pow_succ 9]
    calc dp m ≤ 9 ^ e * dp (m / 10 ^ e) := ih
      _ ≤ 9 ^ e * (9 * dp (m / 10 ^ e / 10)) := Nat.mul_le_mul_left _ (dp_le_div _)
      _ = _ := by ring
lemma dp_lt_pow {m e : ℕ} (h : m < 10 ^ e) : dp m ≤ 9 ^ e := by
  have := dp_le_pow m e
  rwa [Nat.div_eq_of_lt h, show dp 0 = 1 by simp [dp], mul_one] at this

/-! ### The kernel functions compute digit products -/
lemma pdF_zero (n : ℕ) : pdF n 0 = 1 := by cases n <;> rfl
lemma pdF_succ (n m : ℕ) (hm : 0 < m) : pdF (n+1) m = (m % 10) * pdF n (m / 10) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'; rfl
lemma gdF_succ (n m : ℕ) : gdF (n+1) m = (9 - m % 10) * gdF n (m / 10) := rfl
lemma pdF_eq (n : ℕ) : ∀ m < 10 ^ n, pdF n m = dp m := by
  induction n with
  | zero => intro m hm; have : m = 0 := by simpa using hm
            subst this; simp [dp, pdF]
  | succ n ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [pdF_zero]; simp [dp]
    · rw [pdF_succ n m h, dp_rec h, ih _ (by rw [pow_succ] at hm; omega)]
lemma gdF_eq (n : ℕ) : ∀ m < 10 ^ n, (gdF n m : ℝ) = 9 ^ n * fp m := by
  induction n with
  | zero => intro m hm; have : m = 0 := by simpa using hm
            subst this; simp [fp, gdF]
  | succ n ih =>
    intro m hm
    rw [gdF_succ, fp_rec m, Nat.cast_mul, ih _ (by rw [pow_succ] at hm; omega),
      Nat.cast_sub (by omega : m % 10 ≤ 9), pow_succ]
    push_cast; ring
lemma pdF_le (n : ℕ) : ∀ m, pdF n m ≤ 9 ^ n := by
  induction n with
  | zero => intro m; simp [pdF]
  | succ n ih =>
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [pdF_zero]; exact Nat.one_le_pow _ _ (by norm_num)
    · rw [pdF_succ n m h, pow_succ, mul_comm (9^n)]; exact Nat.mul_le_mul (by omega) (ih _)
lemma gdF_le (n : ℕ) : ∀ m, gdF n m ≤ 9 ^ n := by
  induction n with
  | zero => intro m; simp [gdF]
  | succ n ih => intro m; rw [gdF_succ, pow_succ, mul_comm (9^n)]; exact Nat.mul_le_mul (by omega) (ih _)
lemma Pf_eq (m : ℕ) : Pf m = pdF 7 m := by cases m <;> rfl
lemma Gf_eq (m : ℕ) : Gf m = gdF 6 m := by cases m <;> rfl
lemma cU_eq (x y : ℕ) : cU x y = max x y := by
  show x + (y - x) = max x y
  omega
lemma fU_eq (t b : ℕ) : fU t b =
    max ((9 - (9 - (b - 10 * t))) * pdF 7 t) ((b % 10) * pdF 7 (b / 10)) := by
  unfold fU; rw [cU_eq, Pf_eq, Pf_eq]; rfl
lemma fV_eq (a t : ℕ) : fV a t =
    max ((9 - a % 10) * gdF 6 (a / 10)) (9 * (t - a / 10) * gdF 6 t) := by
  unfold fV; rw [cU_eq, Gf_eq, Gf_eq]; rfl

/-- range bound for `dp` -/
lemma fU_bound {t b m : ℕ} (h0 : 0 < m) (h1 : t ≤ m / 10) (h2 : m ≤ b) (h3 : b / 10 ≤ t + 1)
    (hb : b < 10 ^ 8) : dp m ≤ fU t b := by
  rw [fU_eq, dp_rec h0]
  rcases Nat.lt_or_ge t (m / 10) with h | h
  · have e : m / 10 = b / 10 := by omega
    rw [e, ← pdF_eq 7 _ (by omega)]
    exact le_max_of_le_right (Nat.mul_le_mul_right _ (by omega))
  · have e : m / 10 = t := by omega
    rw [e, ← pdF_eq 7 _ (by omega)]
    exact le_max_of_le_left (Nat.mul_le_mul_right _ (by omega))
/-- range bound for `fp` -/
lemma fV_bound {a t m : ℕ} (h1 : a ≤ m) (h2 : m / 10 ≤ t) (h3 : t ≤ a / 10 + 1)
    (ht : t < 10 ^ 6) : 9 ^ 7 * fp m ≤ (fV a t : ℝ) := by
  rw [fV_eq, fp_rec m]
  rcases Nat.lt_or_ge (a / 10) (m / 10) with h | h
  · have e : m / 10 = t := by omega
    have e2 : t - a / 10 = 1 := by omega
    have : ((9 * (t - a / 10) * gdF 6 t : ℕ) : ℝ) = 9 ^ 7 * fp t := by
      rw [e2]; push_cast; rw [gdF_eq 6 t ht]; ring
    rw [e]
    have h9 := fp_nonneg t
    have hd : (0:ℝ) ≤ ((m % 10 : ℕ) : ℝ) := by positivity
    calc (9:ℝ) ^ 7 * ((9 - ((m % 10 : ℕ) : ℝ)) / 9 * fp t) ≤ 9 ^ 7 * fp t := by nlinarith
      _ ≤ _ := by rw [← this]; exact_mod_cast le_max_right _ _
  · have e : m / 10 = a / 10 := by omega
    have hg := gdF_eq 6 (a / 10) (by omega)
    rw [e]
    have h9 := fp_nonneg (a / 10)
    have hd : ((a % 10 : ℕ) : ℝ) ≤ ((m % 10 : ℕ) : ℝ) := by exact_mod_cast (by omega : a % 10 ≤ m % 10)
    have : (((9 - a % 10) * gdF 6 (a / 10) : ℕ) : ℝ) = 9 ^ 7 * ((9 - ((a % 10 : ℕ) : ℝ)) / 9 * fp (a / 10)) := by
      rw [Nat.cast_mul, hg, Nat.cast_sub (by omega : a % 10 ≤ 9)]; push_cast; ring
    calc (9:ℝ) ^ 7 * ((9 - ((m % 10 : ℕ) : ℝ)) / 9 * fp (a / 10))
        ≤ 9 ^ 7 * ((9 - ((a % 10 : ℕ) : ℝ)) / 9 * fp (a / 10)) := by
          have := mul_le_mul_of_nonneg_right hd h9
          nlinarith
      _ ≤ _ := by rw [← this]; exact_mod_cast le_max_left _ _
lemma fU_le (t b : ℕ) : fU t b ≤ 9 ^ 8 := by
  rw [fU_eq]
  have h1 := pdF_le 7 t
  have h2 := pdF_le 7 (b / 10)
  apply max_le
  · calc _ ≤ 9 * 9 ^ 7 := Nat.mul_le_mul (by omega) h1
      _ = _ := by norm_num
  · calc _ ≤ 9 * 9 ^ 7 := Nat.mul_le_mul (by omega) h2
      _ = _ := by norm_num
lemma fV_le {a t : ℕ} (h : t ≤ a / 10 + 1) : fV a t ≤ 9 ^ 7 := by
  rw [fV_eq]
  have h1 := gdF_le 6 (a / 10)
  have h2 := gdF_le 6 t
  apply max_le
  · calc _ ≤ 9 * 9 ^ 6 := Nat.mul_le_mul (by omega) h1
      _ = _ := by norm_num
  · calc _ ≤ 9 * 9 ^ 6 := Nat.mul_le_mul (by omega) h2
      _ = _ := by norm_num

/-! ### A dot product read off from one product of packed numbers -/
def packU (u : ℕ → ℕ) : List ℕ → ℕ := fun l => l.foldr (fun q t => u q + BB * t) 0
def packV (v : ℕ → ℕ) : List ℕ → ℕ := fun l => l.foldl (fun t q => v q + BB * t) 0
lemma packU_append (u : ℕ → ℕ) (l r : List ℕ) :
    packU u (l ++ r) = packU u l + BB ^ l.length * packU u r := by
  induction l with
  | nil => simp [packU]
  | cons q l ih =>
    have e : ∀ z, packU u (q :: z) = u q + BB * packU u z := fun _ => rfl
    rw [List.cons_append, e, e, ih, List.length_cons, pow_succ]; ring
lemma packV_snoc (v : ℕ → ℕ) (l : List ℕ) (q : ℕ) :
    packV v (l ++ [q]) = v q + BB * packV v l := by simp [packV]
lemma packV_append (v : ℕ → ℕ) (l r : List ℕ) :
    packV v (l ++ r) = packV v r + BB ^ r.length * packV v l := by
  induction r using List.reverseRecOn with
  | nil => simp [packV]
  | append_singleton r q ih =>
    rw [← List.append_assoc, packV_snoc, packV_snoc, ih, List.length_append, List.length_singleton,
      pow_succ]; ring

lemma pack_inv (u v : ℕ → ℕ) (α β : ℕ) (l : List ℕ) (hu : ∀ q ∈ l, u q ≤ α) (hv : ∀ q ∈ l, v q ≤ β) :
    packU u l ≤ 2 * α * BB ^ l.length ∧
    BB * packU u l ≤ 2 * α * BB ^ l.length ∧
    ∃ L H, BB * (packU u l * packV v l) = L + BB ^ l.length * (l.map fun q => u q * v q).sum
      + BB ^ (l.length + 1) * H ∧ L ≤ (2 * α * β * l.length) * BB ^ (l.length - 1) := by
  have hB : BB = 4722366482869645213696 := rfl
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp [packU], by simp [packU], 0, 0, by simp [packU], by simp⟩
  | append_singleton l q ih =>
    obtain ⟨h1, h1', L, H, h2, h3⟩ := ih (fun x hx => hu x (by simp [hx])) (fun x hx => hv x (by simp [hx]))
    have hq := hu q (by simp)
    have hq' := hv q (by simp)
    have eU : packU u (l ++ [q]) = packU u l + BB ^ l.length * u q := by
      rw [packU_append]; simp [packU]
    have hp : 0 < BB ^ l.length := by rw [hB]; positivity
    have hm : BB ^ l.length * u q ≤ BB ^ l.length * α := Nat.mul_le_mul_left _ hq
    have c1 : BB * packU u (l ++ [q]) ≤ 2 * α * BB ^ (l ++ [q]).length := by
      rw [eU, List.length_append, List.length_singleton, pow_succ, mul_add]
      have : 2 * α * BB ^ l.length ≤ BB * (BB ^ l.length * α) := by
        calc 2 * α * BB ^ l.length = 2 * (BB ^ l.length * α) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by rw [hB]; norm_num)
      have h5 : BB * (BB ^ l.length * u q) ≤ BB * (BB ^ l.length * α) := Nat.mul_le_mul_left _ hm
      calc _ ≤ BB * (BB ^ l.length * α) + BB * (BB ^ l.length * α) := by omega
        _ = _ := by ring
    refine ⟨?_, c1, BB * L + BB * (packU u l * v q), H + u q * packV v l, ?_, ?_⟩
    · refine le_trans ?_ c1
      rw [hB]; omega
    · rw [eU, packV_snoc, List.length_append, List.length_singleton, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      calc _ = BB * (BB * (packU u l * packV v l)) + BB * (packU u l * v q)
            + BB * (BB ^ l.length * u q * v q) + BB * (BB ^ l.length * u q * (BB * packV v l)) := by ring
        _ = _ := by rw [h2]; ring
    · rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      have k1 : BB * (packU u l * v q) ≤ 2 * α * β * BB ^ l.length := by
        calc BB * (packU u l * v q) = (BB * packU u l) * v q := by ring
          _ ≤ (2 * α * BB ^ l.length) * β := Nat.mul_le_mul h1' hq'
          _ = _ := by ring
      have k2 : BB * L ≤ (2 * α * β * l.length) * BB ^ l.length := by
        rcases Nat.eq_zero_or_pos l.length with h0 | h0
        · rw [h0] at h3 ⊢; simp at h3; simp [h3]
        · calc BB * L ≤ BB * ((2 * α * β * l.length) * BB ^ (l.length - 1)) := Nat.mul_le_mul_left _ h3
            _ = (2 * α * β * l.length) * BB ^ (l.length - 1 + 1) := by rw [pow_succ]; ring
            _ = _ := by rw [Nat.sub_add_cancel h0]
      calc _ ≤ (2 * α * β * l.length) * BB ^ l.length + 2 * α * β * BB ^ l.length := by omega
        _ = _ := by ring

lemma dot_le (u v : ℕ → ℕ) (l : List ℕ) (N : ℕ) (hN : l.length = N + 1)
    (hu : ∀ q ∈ l, u q ≤ 9 ^ 10) (hv : ∀ q ∈ l, v q ≤ 9 ^ 7) (hl : l.length ≤ 1000) :
    (packU u l * packV v l / BB ^ N) % BB = (l.map fun q => u q * v q).sum := by
  have hB : BB = 4722366482869645213696 := rfl
  obtain ⟨-, -, L, H, h2, h3⟩ := pack_inv u v _ _ l hu hv
  set S := (l.map fun q => u q * v q).sum with hS
  have hS' : S ≤ l.length * 9 ^ 17 := by
    have : ∀ x ∈ l.map (fun q => u q * v q), x ≤ 9 ^ 17 := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      calc _ ≤ 9 ^ 10 * 9 ^ 7 := Nat.mul_le_mul (hu q hq) (hv q hq)
        _ = _ := by norm_num
    simpa using List.sum_le_card_nsmul _ _ this
  have hSB : S < BB := by
    rw [hB]; refine lt_of_le_of_lt (hS'.trans (Nat.mul_le_mul_right _ hl)) (by norm_num)
  rw [hN] at h2 h3
  simp only [Nat.add_sub_cancel] at h3
  have hp : 0 < BB ^ N := by rw [hB]; positivity
  have hL : L < BB * BB ^ N := by
    refine lt_of_le_of_lt h3 (Nat.mul_lt_mul_of_pos_right ?_ hp)
    rw [hB]; have : N + 1 ≤ 1000 := by omega
    calc 2 * 9 ^ 10 * 9 ^ 7 * (N + 1) ≤ 2 * 9 ^ 10 * 9 ^ 7 * 1000 := Nat.mul_le_mul_left _ this
      _ < _ := by norm_num
  have e : packU u l * packV v l / BB ^ N = S + BB * H := by
    have e1 : packU u l * packV v l / BB ^ N = (BB * (packU u l * packV v l)) / (BB * BB ^ N) :=
      (Nat.mul_div_mul_left _ _ (by rw [hB]; norm_num)).symm
    rw [e1, h2]
    have : L + BB ^ (N + 1) * S + BB ^ (N + 1 + 1) * H = L + (BB * BB ^ N) * (S + BB * H) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by rw [hB]; positivity), Nat.div_eq_of_lt hL, zero_add]
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSB]

/-! ### Entries of the two vectors, and what they bound -/
/-- number of extra digits used for the cofactor `q` -/
def wd (q : ℕ) : ℕ := if q < 10 then 1 else if q < 100 then 2 else 3
/-- extra digits available for `b` when its first `k` digits are fixed -/
def we (k e : ℕ) : ℕ := min e (5 - k)
def entU (X q : ℕ) : ℕ := 9 ^ (3 - wd q) * eU (X * 10 ^ (wd q - 1)) (X * 10 ^ wd q + (10 ^ wd q - 1)) q
def entV (k Y e q : ℕ) : ℕ := eV (Y * 10 ^ we k e) (((Y + 1) * 10 ^ we k e - 1) / 10) q

lemma wd_spec {q : ℕ} (h0 : 0 < q) (h : q < 1000) :
    1 ≤ wd q ∧ wd q ≤ 3 ∧ 10 ^ wd q ≤ 10 * q ∧ q < 10 ^ wd q := by
  unfold wd; split_ifs <;> norm_num <;> omega

lemma entU_bound {X q n s a : ℕ} (h0 : 0 < q) (hq : q < 1000) (hX : 0 < X) (hX6 : X < 10 ^ 6)
    (hs : n + 3 ≤ s) (ha : a / 10 ^ (s - n) = X) :
    dp (a / q) * 9 ^ (n + 3) ≤ 9 ^ s * entU X q := by
  obtain ⟨w1, w3, hw, hw'⟩ := wd_spec h0 hq
  unfold entU eU
  set e := wd q with he
  have hp : 10 ^ e = 10 * 10 ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 10 ^ (e - 1) := by positivity
  set a' := a / 10 ^ (s - n - e) with ha'
  have haX : a' / 10 ^ e = X := by
    rw [ha', Nat.div_div_eq_div_mul, ← pow_add, show s - n - e + e = s - n by omega]; exact ha
  have hm : a / q / 10 ^ (s - n - e) = a' / q := by
    rw [ha', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have l1 : X * 10 ^ e ≤ a' := by rw [← haX]; exact Nat.div_mul_le_self _ _
  have l2 : a' < X * 10 ^ e + 10 ^ e := by
    have := Nat.lt_div_mul_add (a := a') (b := 10 ^ e) (by positivity); rwa [haX] at this
  have key : dp (a' / q) ≤ fU (X * 10 ^ (e - 1) / q) ((X * 10 ^ e + (10 ^ e - 1)) / q) := by
    apply fU_bound
    · apply Nat.div_pos _ h0
      calc q ≤ 1 * 10 ^ e := by omega
        _ ≤ X * 10 ^ e := Nat.mul_le_mul_right _ hX
        _ ≤ a' := l1
    · rw [Nat.div_div_eq_div_mul, mul_comm q 10, ← Nat.div_div_eq_div_mul]
      apply Nat.div_le_div_right
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc _ = X * (10 * 10 ^ (e-1)) := by ring
        _ ≤ a' := by rw [← hp]; exact l1
    · apply Nat.div_le_div_right; omega
    · rw [Nat.div_div_eq_div_mul]
      have : X * 10 ^ (e-1) / q + 1 = (X * 10 ^ (e-1) + q) / q := (Nat.add_div_right _ h0).symm
      rw [this, mul_comm q 10, ← Nat.div_div_eq_div_mul]
      apply Nat.div_le_div_right
      have : X * 10 ^ e = 10 * (X * 10 ^ (e-1)) := by rw [hp]; ring
      omega
    · rw [Nat.div_lt_iff_lt_mul h0]
      have : (X + 1) * 10 ^ e ≤ 10 ^ 6 * (10 * q) := Nat.mul_le_mul (by omega) hw
      have e3 : (X + 1) * 10 ^ e = X * 10 ^ e + 10 ^ e := by ring
      omega
  have h2 := dp_le_pow (a / q) (s - n - e)
  rw [hm] at h2
  calc dp (a / q) * 9 ^ (n + 3) ≤ (9 ^ (s - n - e) * dp (a' / q)) * 9 ^ (n + 3) := Nat.mul_le_mul_right _ h2
    _ ≤ (9 ^ (s - n - e) * fU (X * 10 ^ (e - 1) / q) ((X * 10 ^ e + (10 ^ e - 1)) / q)) * 9 ^ (n + 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ key)
    _ = 9 ^ ((s - n - e) + (n + 3)) * fU (X * 10 ^ (e - 1) / q) ((X * 10 ^ e + (10 ^ e - 1)) / q) := by
        rw [pow_add]; ring
    _ = _ := by rw [show (s - n - e) + (n + 3) = s + (3 - e) by omega, pow_add]; exact mul_assoc _ _ _

lemma we_le {k e q : ℕ} (hw : 10 ^ e ≤ 10 * q) (he : 1 ≤ e) (Y : ℕ) (h0 : 0 < q) :
    (((Y + 1) * 10 ^ we k e - 1) / 10) / q ≤ (Y * 10 ^ we k e / q) / 10 + 1 := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q 10]
  have : Y * 10 ^ we k e / (10 * q) + 1 = (Y * 10 ^ we k e + 10 * q) / (10 * q) :=
    (Nat.add_div_right _ (by omega)).symm
  rw [this]
  apply Nat.div_le_div_right
  have h1 : 10 ^ we k e ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
  have : (Y + 1) * 10 ^ we k e = Y * 10 ^ we k e + 10 ^ we k e := by ring
  omega

lemma entV_bound {k Y e q L c : ℕ} (h0 : 0 < q) (he : 1 ≤ e) (hw : 10 ^ e ≤ 10 * q) (hY : Y < 10 ^ 7)
    (hkY : Y < 10 ^ k) (hL : 5 ≤ L) (hk : k ≤ L) (hc : c / 10 ^ (L - k) = Y) :
    9 ^ 7 * fp (c / q) ≤ (entV k Y e q : ℝ) := by
  unfold entV eV
  have hkw : we k e ≤ 5 - k := min_le_right _ _
  have hwkL : we k e ≤ L - k := by omega
  set f := we k e with hf
  set c' := c / 10 ^ (L - k - f) with hc'
  have hcY : c' / 10 ^ f = Y := by
    rw [hc', Nat.div_div_eq_div_mul, ← pow_add, show L - k - f + f = L - k by omega]; exact hc
  have hm : c / q / 10 ^ (L - k - f) = c' / q := by
    rw [hc', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have l1 : Y * 10 ^ f ≤ c' := by rw [← hcY]; exact Nat.div_mul_le_self _ _
  have l2 : c' < Y * 10 ^ f + 10 ^ f := by
    have := Nat.lt_div_mul_add (a := c') (b := 10 ^ f) (by positivity); rwa [hcY] at this
  have e1 : (Y + 1) * 10 ^ f = Y * 10 ^ f + 10 ^ f := by ring
  have b1 := fp_le_pow (c / q) (L - k - f)
  rw [hm] at b1
  refine le_trans (mul_le_mul_of_nonneg_left b1 (by positivity)) ?_
  apply fV_bound
  · exact Nat.div_le_div_right l1
  · rw [Nat.div_div_eq_div_mul, mul_comm q 10, ← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right; apply Nat.div_le_div_right; omega
  · exact we_le hw he Y h0
  · refine lt_of_le_of_lt (Nat.div_le_self _ _) ?_
    have : (Y + 1) * 10 ^ f ≤ 10 ^ 7 := by
      rcases Nat.lt_or_ge k 5 with h | h
      · calc (Y + 1) * 10 ^ f ≤ 10 ^ k * 10 ^ (5 - k) := Nat.mul_le_mul hkY (Nat.pow_le_pow_right (by norm_num) hkw)
          _ = 10 ^ 5 := by rw [← pow_add]; congr 1; omega
          _ ≤ _ := by norm_num
      · have : f = 0 := by omega
        rw [this]; omega
    omega

lemma entU_le (X q : ℕ) (h1 : 1 ≤ wd q) : entU X q ≤ 9 ^ 10 := by
  unfold entU eU
  calc _ ≤ 9 ^ 2 * 9 ^ 8 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (fU_le _ _)
    _ = _ := by norm_num
lemma entV_le (k Y : ℕ) {e q : ℕ} (h0 : 0 < q) (he : 1 ≤ e) (hw : 10 ^ e ≤ 10 * q) : entV k Y e q ≤ 9 ^ 7 :=
  fV_le (we_le hw he Y h0)

/-! ### The table check -/
def fc {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) x
lemma fc_eq {α : Type} (x : ℕ) (f : ℕ → α) : fc x f = f x := by cases x <;> rfl

def vecU (r9 r19 rs : List ℕ) (W9 W19 W X : ℕ) : ℕ :=
  Nat.add (Nat.mul 81 (bU X (Nat.add (Nat.mul X 10) 9) 0 r9)) (Nat.mul W9
    (Nat.add (Nat.mul 9 (bU (Nat.mul X 10) (Nat.add (Nat.mul X 100) 99) 0 r19)) (Nat.mul W19
      (Nat.add (Nat.mul 9 (vU (Nat.mul X 10) (Nat.add (Nat.mul X 100) 99) W 1 rs 4 0))
        (Nat.mul (Nat.pow W 4) (vU (Nat.mul X 100) (Nat.add (Nat.mul X 1000) 999) W 5 rs 45 0))))))
/-- `10 ^ min e (5 - k)` -/
def pw (k e : ℕ) : ℕ := Nat.pow 10 (Nat.sub e (Nat.sub e (Nat.sub 5 k)))
def loV (k Y e : ℕ) : ℕ := Nat.mul Y (pw k e)
def hiV (k Y e : ℕ) : ℕ := Nat.div (Nat.sub (Nat.mul (Nat.succ Y) (pw k e)) 1) 10
def vecV (r9 r19 rs : List ℕ) (W k Y : ℕ) : ℕ :=
  vV (loV k Y 3) (hiV k Y 3) W 5 rs 45 (vV (loV k Y 2) (hiV k Y 2) W 1 rs 4
    (bV (loV k Y 2) (hiV k Y 2) 0 r19 (bV (loV k Y 1) (hiV k Y 1) 0 r9 0)))
def lowT (w1 w2 n X v1 v2 : ℕ) : ℕ :=
  bif Nat.beq (Nat.succ X) (Nat.pow 10 n) then
    Nat.mul (Nat.pow 9 (Nat.succ n)) (cU
      (Nat.add (Nat.mul (Nat.mul w1 72) v1) (Nat.mul (Nat.mul w2 16) v2))
      (Nat.add (Nat.mul (Nat.mul w1 63) v1) (Nat.mul (Nat.mul w2 32) v2)))
  else Nat.add (Nat.mul (Nat.mul w1 (Nat.mul 729 (pdF 7 X))) v1)
    (Nat.mul (Nat.mul w2 (Nat.mul 81 (eU X (Nat.add (Nat.mul X 10) 9) 2))) v2)
/-- the data of one case: residue lists, packing constants, the two weights -/
structure Cs where
  r9 : List ℕ
  r19 : List ℕ
  rs : List ℕ
  W9 : ℕ
  W19 : ℕ
  W : ℕ
  BN : ℕ
  w1 : ℕ
  w2 : ℕ
def nodeB (C : Cs) (n X k Y : ℕ) : Bool :=
  bif Nat.ble (Nat.mul 675 (Nat.add
    (Nat.mul 9 (Nat.mod (Nat.div (Nat.mul (vecU C.r9 C.r19 C.rs C.W9 C.W19 C.W X) (vecV C.r9 C.r19 C.rs C.W k Y)) C.BN) BB))
    (lowT C.w1 C.w2 n X (eV (loV k Y 2) (hiV k Y 2) 10) (eV (loV k Y 2) (hiV k Y 2) 20))))
    (Nat.mul 613 (Nat.pow 9 (Nat.add n 11)))
  then bif Nat.ble X 999999 then Nat.ble Y 9999999 else false else false
def all10 (f : ℕ → Bool) : Bool :=
  bif f 0 then bif f 1 then bif f 2 then bif f 3 then bif f 4 then bif f 5 then bif f 6 then
    bif f 7 then bif f 8 then f 9 else false else false else false else false else false
    else false else false else false else false
lemma all10_spec {f : ℕ → Bool} (h : all10 f = true) (d : ℕ) (hd : d < 10) : f d = true := by
  unfold all10 at h
  simp only [cond_eq_ite, Bool.if_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
  interval_cases d <;> simp_all

/-- largest digit product of a number `≤ N` -/
def mxF (n : ℕ) : ℕ → ℕ := Nat.rec (fun _ => 1) (fun n r N =>
  bif Nat.ble N 9 then cU 1 N
  else cU (Nat.mul 9 (r (Nat.sub (Nat.div N 10) 1))) (Nat.mul (Nat.mod N 10) (pdF 7 (Nat.div N 10)))) n
def xU (q : ℕ) : ℕ := bif Nat.beq q 1 then 4251528 else mxF 7 (Nat.div 9999999 q)
def exS (b r : ℕ) : ℕ := Nat.rec 0 (fun i acc =>
  bif Nat.beq (Nat.mod b (Nat.succ i)) 0 then
    bif Nat.ble (Nat.mul (Nat.succ i) (Nat.succ i)) b then
      Nat.add acc (Nat.add (Nat.mul (xU (Nat.succ i)) (gdF 7 (Nat.sub (Nat.div b (Nat.succ i)) 1)))
        (bif Nat.beq (Nat.mul (Nat.succ i) (Nat.succ i)) b then 0
          else Nat.mul (xU (Nat.div b (Nat.succ i))) (gdF 7 i)))
    else acc
  else acc) r
def exOK (b r : ℕ) : Bool :=
  bif Nat.ble (Nat.mul (Nat.succ r) (Nat.succ r)) b then false
  else bif Nat.ble b 9999999 then Nat.ble (Nat.mul 81 (exS b r)) 2127541698311373 else false

def go (C : Cs) (f : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ _ _ => false) (fun _ r n X k Y =>
  bif nodeB C n X k Y then true
  else bif Nat.ble 7 k then false
  else bif (bif Nat.ble 5 k then exOK (Nat.succ Y) 1000 else true) then
    (bif Nat.ble k n then all10 (fun d => fc (Nat.add (Nat.mul 10 Y) d) (fun Y' => r n X (Nat.succ k) Y'))
      else all10 (fun d => fc (Nat.add (Nat.mul 10 X) d) (fun X' => r (Nat.succ n) X' k Y)))
  else false) f
lemma go_succ (C : Cs) (f n X k Y : ℕ) : go C (f+1) n X k Y =
  bif nodeB C n X k Y then true
  else bif Nat.ble 7 k then false
  else bif (bif Nat.ble 5 k then exOK (Nat.succ Y) 1000 else true) then
    (bif Nat.ble k n then all10 (fun d => fc (Nat.add (Nat.mul 10 Y) d) (fun Y' => go C f n X (Nat.succ k) Y'))
      else all10 (fun d => fc (Nat.add (Nat.mul 10 X) d) (fun X' => go C f (Nat.succ n) X' k Y)))
  else false := rfl
def row (C : Cs) (X Y0 m : ℕ) : Bool := Nat.rec true (fun i t => bif go C 12 1 X 1 (Nat.add Y0 i) then t else false) m
lemma row_spec {C : Cs} {X Y0 m : ℕ} (h : row C X Y0 m = true) : ∀ Y, Y0 ≤ Y → Y < Y0 + m → go C 12 1 X 1 Y = true := by
  induction m with
  | zero => intro Y h1 h2; omega
  | succ m ih =>
    have e : row C X Y0 (m+1) = bif go C 12 1 X 1 (Y0 + m) then row C X Y0 m else false := rfl
    rw [e] at h
    intro Y h1 h2
    cases hg : go C 12 1 X 1 (Y0 + m) with
    | false => rw [hg] at h; simp at h
    | true =>
      rw [hg] at h
      rcases Nat.lt_or_ge Y (Y0 + m) with h3 | h3
      · exact ih h Y h1 h3
      · rw [show Y = Y0 + m by omega]; exact hg

/-! ### The two packed vectors are what they should be -/
def blk (rs : List ℕ) (i0 n : ℕ) : List ℕ := (List.range n).flatMap fun i => rs.map fun r => 20 * (i0 + i) + r
lemma blk_succ (rs : List ℕ) (i0 n : ℕ) :
    blk rs i0 (n+1) = blk rs i0 n ++ rs.map fun r => 20 * (i0 + n) + r := by
  simp [blk, List.range_succ, List.flatMap_append]
lemma blk_length (rs : List ℕ) (i0 n : ℕ) : (blk rs i0 n).length = n * rs.length := by
  induction n with
  | zero => simp [blk]
  | succ n ih => rw [blk_succ, List.length_append, ih, List.length_map]; ring
lemma bU_eq (l h q0 : ℕ) (rs : List ℕ) : bU l h q0 rs = packU (eU l h) (rs.map fun r => q0 + r) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have e : bU l h q0 (r :: rs) = eU l h (q0 + r) + BB * bU l h q0 rs := rfl
    rw [e, ih]; rfl
lemma foldl_pack (v : ℕ → ℕ) (l : List ℕ) (t : ℕ) :
    l.foldl (fun t q => v q + BB * t) t = packV v l + BB ^ l.length * t := by
  induction l using List.reverseRecOn with
  | nil => simp [packV]
  | append_singleton l q ih =>
    rw [List.foldl_append, ih, packV_snoc, List.length_append, List.length_singleton, pow_succ]
    simp only [List.foldl_cons, List.foldl_nil]; ring
lemma bV_eq (l h q0 : ℕ) (rs : List ℕ) : ∀ t, bV l h q0 rs t =
    packV (eV l h) (rs.map fun r => q0 + r) + BB ^ rs.length * t := by
  have : ∀ t, bV l h q0 rs t = (rs.map fun r => q0 + r).foldl (fun t q => eV l h q + BB * t) t := by
    induction rs with
    | nil => intro t; rfl
    | cons r rs ih =>
      intro t
      have e : bV l h q0 (r :: rs) t = bV l h q0 rs (eV l h (q0 + r) + BB * t) := rfl
      rw [e, ih]; rfl
  intro t
  rw [this, foldl_pack, List.length_map]
lemma vU_eq (l h W i0 : ℕ) (rs : List ℕ) (hW : W = BB ^ rs.length) (n : ℕ) : ∀ t,
    vU l h W i0 rs n t = packU (eU l h) (blk rs i0 n) + W ^ n * t := by
  induction n with
  | zero => intro t; simp [vU, blk, packU]
  | succ n ih =>
    intro t
    have e : vU l h W i0 rs (n+1) t = vU l h W i0 rs n (bU l h (20 * (i0 + n)) rs + W * t) := rfl
    rw [e, ih, bU_eq, blk_succ, packU_append, blk_length, pow_mul' , ← hW, pow_succ]; ring
lemma vV_eq (l h W i0 : ℕ) (rs : List ℕ) (hW : W = BB ^ rs.length) (n t : ℕ) :
    vV l h W i0 rs n t = packV (eV l h) (blk rs i0 n) + W ^ n * t := by
  induction n with
  | zero => simp [vV, blk, packV]
  | succ n ih =>
    have e : vV l h W i0 rs (n+1) t = vV l h W i0 rs n t * W + bV l h (20 * (i0 + n)) rs 0 := rfl
    rw [e, ih, bV_eq, blk_succ, packV_append, List.length_map, ← hW, pow_succ]; ring
lemma packU_smul (u u' : ℕ → ℕ) (c : ℕ) (l : List ℕ) (h : ∀ q ∈ l, u' q = c * u q) :
    packU u' l = c * packU u l := by
  induction l with
  | nil => simp [packU]
  | cons q l ih =>
    have e : ∀ (w : ℕ → ℕ) z, packU w (q :: z) = w q + BB * packU w z := fun _ _ => rfl
    rw [e, e, ih (fun x hx => h x (by simp [hx])), h q (by simp)]; ring
lemma packV_congr (v v' : ℕ → ℕ) (l : List ℕ) (h : ∀ q ∈ l, v' q = v q) : packV v' l = packV v l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l q ih =>
    rw [packV_snoc, packV_snoc, ih (fun x hx => h x (by simp [hx])), h q (by simp)]

def ql (C : Cs) : List ℕ := C.r9 ++ (C.r19 ++ (blk C.rs 1 4 ++ blk C.rs 5 45))
structure Good (C : Cs) : Prop where
  h9 : ∀ r ∈ C.r9, 3 ≤ r ∧ r < 10
  h19 : ∀ r ∈ C.r19, 10 ≤ r ∧ r < 20
  hs : ∀ r ∈ C.rs, r < 20
  W9 : C.W9 = BB ^ C.r9.length
  W19 : C.W19 = BB ^ C.r19.length
  W : C.W = BB ^ C.rs.length
  len : (ql C).length ≤ 1000
  BN : C.BN = BB ^ ((ql C).length - 1)
  pos : 0 < (ql C).length
lemma mem_blk {rs : List ℕ} {i0 n q : ℕ} (hs : ∀ r ∈ rs, r < 20) (h : q ∈ blk rs i0 n) :
    20 * i0 ≤ q ∧ q < 20 * (i0 + n) := by
  simp only [blk, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, r, hr, rfl⟩ := h
  have := hs r hr
  omega
lemma ql_range {C : Cs} (G : Good C) {q : ℕ} (h : q ∈ ql C) : 3 ≤ q ∧ q < 1000 := by
  simp only [ql, List.mem_append] at h
  rcases h with h | h | h | h
  · have := G.h9 q h; omega
  · have := G.h19 q h; omega
  · have := mem_blk G.hs h; omega
  · have := mem_blk G.hs h; omega
lemma map_zero_add (l : List ℕ) : (l.map fun r => 0 + r) = l := by simp

lemma vecU_eq {C : Cs} (G : Good C) (X : ℕ) :
    vecU C.r9 C.r19 C.rs C.W9 C.W19 C.W X = packU (entU X) (ql C) := by
  have e : vecU C.r9 C.r19 C.rs C.W9 C.W19 C.W X =
    81 * bU X (X * 10 + 9) 0 C.r9 + C.W9 * (9 * bU (X*10) (X*100+99) 0 C.r19 + C.W19 *
      (9 * vU (X*10) (X*100+99) C.W 1 C.rs 4 0 + C.W ^ 4 * vU (X*100) (X*1000+999) C.W 5 C.rs 45 0)) := rfl
  rw [e, bU_eq, bU_eq, vU_eq _ _ _ _ _ G.W, vU_eq _ _ _ _ _ G.W, map_zero_add, map_zero_add, ql,
    packU_append, packU_append, packU_append, blk_length, ← G.W9, ← G.W19, pow_mul', ← G.W]
  rw [packU_smul (eU X (X*10+9)) (entU X) 81 C.r9, packU_smul (eU (X*10) (X*100+99)) (entU X) 9 C.r19,
    packU_smul (eU (X*10) (X*100+99)) (entU X) 9 (blk C.rs 1 4),
    packU_smul (eU (X*100) (X*1000+999)) (entU X) 1 (blk C.rs 5 45)]
  · ring
  · intro q h; have := mem_blk G.hs h
    have w : wd q = 3 := by unfold wd; split_ifs <;> omega
    simp [entU, w]
  · intro q h; have := mem_blk G.hs h
    have w : wd q = 2 := by unfold wd; split_ifs <;> omega
    simp [entU, w]
  · intro q h; have := G.h19 q h
    have w : wd q = 2 := by unfold wd; split_ifs <;> omega
    simp [entU, w]
  · intro q h; have := G.h9 q h
    have w : wd q = 1 := by unfold wd; split_ifs <;> omega
    simp [entU, w]
lemma pw_eq (k e : ℕ) : pw k e = 10 ^ we k e := by
  show 10 ^ (e - (e - (5 - k))) = _
  unfold we; congr 1; omega
lemma eV_eq (k Y e q : ℕ) : eV (loV k Y e) (hiV k Y e) q = entV k Y e q := by
  have e1 : loV k Y e = Y * pw k e := rfl
  have e2 : hiV k Y e = ((Y + 1) * pw k e - 1) / 10 := rfl
  rw [e1, e2, pw_eq]; rfl
lemma vecV_eq {C : Cs} (G : Good C) (k Y : ℕ) :
    vecV C.r9 C.r19 C.rs C.W k Y = packV (fun q => entV k Y (wd q) q) (ql C) := by
  unfold vecV
  rw [vV_eq _ _ _ _ _ G.W, vV_eq _ _ _ _ _ G.W, bV_eq, bV_eq, map_zero_add, map_zero_add, ql,
    packV_append, packV_append, packV_append]
  simp only [List.length_append, blk_length]
  rw [packV_congr (eV (loV k Y 3) (hiV k Y 3)) (fun q => entV k Y (wd q) q) (blk C.rs 5 45),
    packV_congr (eV (loV k Y 2) (hiV k Y 2)) (fun q => entV k Y (wd q) q) (blk C.rs 1 4),
    packV_congr (eV (loV k Y 2) (hiV k Y 2)) (fun q => entV k Y (wd q) q) C.r19,
    packV_congr (eV (loV k Y 1) (hiV k Y 1)) (fun q => entV k Y (wd q) q) C.r9]
  · rw [G.W]; ring
  · intro q h; have := G.h9 q h
    have w : wd q = 1 := by unfold wd; split_ifs <;> omega
    simp only [w, eV_eq]
  · intro q h; have := G.h19 q h
    have w : wd q = 2 := by unfold wd; split_ifs <;> omega
    simp only [w, eV_eq]
  · intro q h; have := mem_blk G.hs h
    have w : wd q = 2 := by unfold wd; split_ifs <;> omega
    simp only [w, eV_eq]
  · intro q h; have := mem_blk G.hs h
    have w : wd q = 3 := by unfold wd; split_ifs <;> omega
    simp only [w, eV_eq]

lemma node_dot {C : Cs} (G : Good C) (X k Y : ℕ) :
    Nat.mod (Nat.div (Nat.mul (vecU C.r9 C.r19 C.rs C.W9 C.W19 C.W X) (vecV C.r9 C.r19 C.rs C.W k Y)) C.BN) BB
      = ((ql C).map fun q => entU X q * entV k Y (wd q) q).sum := by
  have h := dot_le (entU X) (fun q => entV k Y (wd q) q) (ql C) ((ql C).length - 1) (by have := G.pos; omega)
    (fun q hq => by
      have := ql_range G hq
      exact entU_le X q (wd_spec (by omega) (by omega)).1)
    (fun q hq => by
      have := ql_range G hq
      obtain ⟨h1, -, h3, -⟩ := wd_spec (q := q) (by omega) (by omega)
      exact entV_le k Y (by omega) h1 h3) G.len
  rw [← G.BN, ← vecU_eq G, ← vecV_eq G] at h
  exact h

/-! ### `A ≠ 10^s`: the first digit of `A - 1` that is not a nine -/
lemma dp_zero : dp 0 = 1 := by simp [dp]
lemma dp_step (m e : ℕ) (he : e < 10) : dp (10 * m + e) ≤ max e 1 * dp m := by
  rcases Nat.eq_zero_or_pos (10 * m + e) with h | h
  · have h1 : m = 0 := by omega
    have h2 : e = 0 := by omega
    subst h1; subst h2; simp [dp_zero]
  · rw [dp_rec h, show (10 * m + e) % 10 = e by omega, show (10 * m + e) / 10 = m by omega]
    exact Nat.mul_le_mul_right _ (le_max_left _ _)
lemma dp_lt_lead {m t d : ℕ} (hd : 1 ≤ d) (hd9 : d ≤ 9) (h : m < (d+1) * 10 ^ t) : dp m ≤ d * 9 ^ t := by
  have h1 := dp_le_pow m t
  have h2 : m / 10 ^ t < d + 1 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact h
  have h3 : dp (m / 10 ^ t) ≤ d := by
    set x := m / 10 ^ t
    have : dp (10 * 0 + x) ≤ max x 1 * dp 0 := dp_step 0 x (by omega)
    rw [dp_zero] at this
    have e : 10 * 0 + x = x := by omega
    rw [e] at this
    have : max x 1 ≤ d := max_le (by omega) hd
    omega
  calc dp m ≤ 9 ^ t * dp (m / 10 ^ t) := h1
    _ ≤ 9 ^ t * d := Nat.mul_le_mul_left _ h3
    _ = _ := mul_comm _ _
lemma dp_not_nines (t : ℕ) : ∀ m, m + 1 < 10 ^ (t+1) → dp m ≤ 8 * 9 ^ t := by
  induction t with
  | zero => intro m h; have := dp_lt_lead (m := m) (t := 0) (d := 8) (by norm_num) (by norm_num) (by omega); simpa using this
  | succ t ih =>
    intro m h
    have e : m = 10 * (m / 10) + m % 10 := by omega
    have h10 : 10 ^ (t+1+1) = 10 * 10 ^ (t+1) := by ring
    rcases Nat.lt_or_ge (m / 10 + 1) (10 ^ (t+1)) with h1 | h1
    · calc dp m ≤ 9 * dp (m / 10) := dp_le_div m
        _ ≤ 9 * (8 * 9 ^ t) := Nat.mul_le_mul_left _ (ih _ h1)
        _ = _ := by ring
    · have h2 : dp (m / 10) ≤ 9 ^ (t+1) := dp_lt_pow (by omega)
      rw [e]
      calc _ ≤ max (m % 10) 1 * dp (m / 10) := dp_step _ _ (by omega)
        _ ≤ 8 * 9 ^ (t+1) := Nat.mul_le_mul (max_le (by omega) (by norm_num)) h2
lemma dp_half (t : ℕ) : ∀ m, m + 1 < 5 * 10 ^ (t+1) → dp m ≤ 32 * 9 ^ t := by
  induction t with
  | zero =>
    intro m h
    have : ∀ m < 49, pdF 2 m ≤ 32 := by decide
    have h2 := this m (by omega)
    rw [pdF_eq 2 m (by omega)] at h2; simpa using h2
  | succ t ih =>
    intro m h
    have e : m = 10 * (m / 10) + m % 10 := by omega
    have h10 : 10 ^ (t+1+1) = 10 * 10 ^ (t+1) := by ring
    rcases Nat.lt_or_ge (m / 10 + 1) (5 * 10 ^ (t+1)) with h1 | h1
    · calc dp m ≤ 9 * dp (m / 10) := dp_le_div m
        _ ≤ 9 * (32 * 9 ^ t) := Nat.mul_le_mul_left _ (ih _ h1)
        _ = _ := by ring
    · have h2 : dp (m / 10) ≤ 4 * 9 ^ (t+1) := dp_lt_lead (by norm_num) (by norm_num) (by omega)
      rw [e]
      calc _ ≤ max (m % 10) 1 * dp (m / 10) := dp_step _ _ (by omega)
        _ ≤ 8 * (4 * 9 ^ (t+1)) := Nat.mul_le_mul (max_le (by omega) (by norm_num)) h2
        _ = _ := by ring
lemma dich (t : ℕ) : ∀ a, a + 2 < 10 ^ (t+2) → dp a ≤ 7 * 9 ^ (t+1) ∨ dp (a / 2) ≤ 16 * 9 ^ t := by
  induction t with
  | zero =>
    intro a h
    have : ∀ a < 98, pdF 2 a ≤ 63 ∨ pdF 2 (a / 2) ≤ 16 := by decide
    have h2 := this a (by omega)
    rw [pdF_eq 2 a (by omega), pdF_eq 2 (a/2) (by omega)] at h2; simpa using h2
  | succ t ih =>
    intro a h
    have e : a = 10 * (a / 10) + a % 10 := by omega
    have h10 : 10 ^ (t+1+2) = 10 * 10 ^ (t+2) := by ring
    have h11 : 10 ^ (t+2) = 10 * 10 ^ (t+1) := by ring
    rcases Nat.lt_or_ge (a / 10 + 2) (10 ^ (t+2)) with h1 | h1
    · rcases ih _ h1 with h2 | h2
      · left
        calc dp a ≤ 9 * dp (a / 10) := dp_le_div a
          _ ≤ 9 * (7 * 9 ^ (t+1)) := Nat.mul_le_mul_left _ h2
          _ = _ := by ring
      · right
        calc dp (a / 2) ≤ 9 * dp (a / 2 / 10) := dp_le_div _
          _ = 9 * dp (a / 10 / 2) := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
          _ ≤ 9 * (16 * 9 ^ t) := Nat.mul_le_mul_left _ h2
          _ = _ := by ring
    · rcases Nat.lt_or_ge (a / 10 + 1) (10 ^ (t+2)) with h3 | h3
      · right
        have e2 : a / 2 = 10 * (a / 10 / 2) + (a % 10) / 2 := by omega
        have h4 : dp (a / 10 / 2) ≤ 4 * 9 ^ (t+1) := dp_lt_lead (by norm_num) (by norm_num) (by omega)
        rw [e2]
        calc _ ≤ max (a % 10 / 2) 1 * dp (a / 10 / 2) := dp_step _ _ (by omega)
          _ ≤ 4 * (4 * 9 ^ (t+1)) := Nat.mul_le_mul (max_le (by omega) (by norm_num)) h4
          _ = _ := by ring
      · left
        have h4 : dp (a / 10) ≤ 9 ^ (t+2) := dp_lt_pow (by omega)
        rw [e]
        calc _ ≤ max (a % 10) 1 * dp (a / 10) := dp_step _ _ (by omega)
          _ ≤ 7 * 9 ^ (t+2) := Nat.mul_le_mul (max_le (by omega) (by norm_num)) h4

/-! ### One node of the table -/
lemma sum_toFinset_le (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q) (l : List ℕ) :
    ∑ q ∈ l.toFinset, g q ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    calc _ ≤ g q + ∑ q ∈ l.toFinset, g q := by
          by_cases h : q ∈ l.toFinset
          · rw [Finset.insert_eq_of_mem h]; linarith [hg q]
          · rw [Finset.sum_insert h]
      _ ≤ _ := by linarith

lemma lowT_eq (w1 w2 n X v1 v2 : ℕ) : lowT w1 w2 n X v1 v2 =
    if X + 1 = 10 ^ n then 9 ^ (n+1) * max (w1 * 72 * v1 + w2 * 16 * v2) (w1 * 63 * v1 + w2 * 32 * v2)
    else w1 * (729 * pdF 7 X) * v1 + w2 * entU X 2 * v2 := by
  have e2 : entU X 2 = 81 * eU X (X * 10 + 9) 2 := by simp [entU, wd]
  unfold lowT
  rw [cU_eq, e2, cond_eq_ite]
  have : (Nat.beq (Nat.succ X) (Nat.pow 10 n) = true) ↔ X + 1 = 10 ^ n := by
    rw [Nat.beq_eq]; exact Iff.rfl
  simp only [this]
  split_ifs <;> rfl

set_option maxHeartbeats 2000000 in
lemma node_sound {C : Cs} (G : Good C) {n X k Y s L a c : ℕ} (hn : nodeB C n X k Y = true)
    (hX : 0 < X) (hs : n + 3 ≤ s) (ha : a / 10 ^ (s - n) = X) (has : a + 1 < 10 ^ s)
    (hL : 5 ≤ L) (hk : k ≤ L) (hc : c / 10 ^ (L - k) = Y) (hcL : c < 10 ^ L)
    (D : Finset ℕ) (hD : ∀ q ∈ D, q = 1 ∨ q = 2 ∨ q ∈ ql C)
    (h1 : 1 ∈ D → 9 - c % 10 ≤ C.w1) (h2 : 2 ∈ D → 9 - (c / 2) % 10 ≤ C.w2) (hodd : 2 ∈ D → a % 2 = 1) :
    ∑ q ∈ D, (dp (a / q) : ℝ) * fp (c / q) ≤ 613 / 675 * 9 ^ s := by
  unfold nodeB at hn
  rw [node_dot G, eV_eq, eV_eq] at hn
  simp only [cond_eq_ite, Bool.if_false_right, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hn1, hX5, hY6⟩ := hn
  have hn1 := Nat.le_of_ble_eq_true hn1
  have hX5 : X < 10 ^ 6 := by have := Nat.le_of_ble_eq_true hX5; omega
  have hY6 : Y < 10 ^ 7 := by have := Nat.le_of_ble_eq_true hY6; omega
  have hkY : Y < 10 ^ k := by
    rw [← hc, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show k + (L - k) = L by omega]; exact hcL
  set v1 := entV k Y 2 10 with hv1
  set v2 := entV k Y 2 20 with hv2
  set S := ((ql C).map fun q => entU X q * entV k Y (wd q) q).sum with hS
  have hn2 : 675 * (9 * S + lowT C.w1 C.w2 n X v1 v2) ≤ 613 * 9 ^ (n + 11) := hn1
  set g : ℕ → ℝ := fun q => (dp (a / q) : ℝ) * fp (c / q) with hg
  have g0 : ∀ q, 0 ≤ g q := fun q => mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _)
  have P9 : ∀ m : ℕ, (0:ℝ) < 9 ^ m := fun m => by positivity
  -- the packed part
  have big : 9 ^ (n+10) * ((ql C).map g).sum ≤ 9 ^ s * (S : ℝ) := by
    have : ∀ l : List ℕ, (∀ q ∈ l, 3 ≤ q ∧ q < 1000) → 9 ^ (n+10) * (l.map g).sum ≤
        9 ^ s * (((l.map fun q => entU X q * entV k Y (wd q) q).sum : ℕ) : ℝ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons q l ih =>
        intro hl
        have hq := hl q (by simp)
        have i := ih (fun x hx => hl x (by simp [hx]))
        obtain ⟨w1, w3, hw, -⟩ := wd_spec (q := q) (by omega) (by omega)
        have b1 := entU_bound (q := q) (by omega) (by omega) hX hX5 hs ha
        have b2 := entV_bound (q := q) (by omega) w1 hw hY6 hkY hL hk hc
        have b1' : (dp (a / q) : ℝ) * 9 ^ (n+3) ≤ 9 ^ s * (entU X q : ℝ) := by exact_mod_cast b1
        have : 9 ^ (n+10) * g q ≤ 9 ^ s * ((entU X q : ℝ) * (entV k Y (wd q) q : ℝ)) := by
          calc 9 ^ (n+10) * g q = ((dp (a / q) : ℝ) * 9 ^ (n+3)) * (9 ^ 7 * fp (c / q)) := by
                simp only [hg]; ring
            _ ≤ (9 ^ s * (entU X q : ℝ)) * (entV k Y (wd q) q : ℝ) :=
                mul_le_mul b1' b2 (mul_nonneg (by positivity) (fp_nonneg _)) (by positivity)
            _ = _ := by ring
        simp only [List.map_cons, List.sum_cons]
        push_cast
        push_cast at i
        linarith
    exact this _ (fun q hq => ql_range G hq)
  -- q = 1, 2
  have b1 : 9 ^ 8 * fp c ≤ (9 - ((c % 10 : ℕ) : ℝ)) * (v1 : ℝ) := by
    have := entV_bound (q := 10) (e := 2) (by norm_num) (by norm_num) (by norm_num) hY6 hkY hL hk hc
    rw [fp_rec c]
    have h9 := dig_le c
    have : (9 - ((c % 10 : ℕ) : ℝ)) * (9 ^ 7 * fp (c / 10)) ≤ (9 - ((c % 10 : ℕ) : ℝ)) * (v1 : ℝ) :=
      mul_le_mul_of_nonneg_left this (by linarith)
    calc _ = (9 - ((c % 10 : ℕ) : ℝ)) * (9 ^ 7 * fp (c / 10)) := by ring
      _ ≤ _ := this
  have b2 : 9 ^ 8 * fp (c / 2) ≤ (9 - ((c / 2 % 10 : ℕ) : ℝ)) * (v2 : ℝ) := by
    have := entV_bound (q := 20) (e := 2) (by norm_num) (by norm_num) (by norm_num) hY6 hkY hL hk hc
    rw [fp_rec (c / 2), Nat.div_div_eq_div_mul]
    have h9 := dig_le (c / 2)
    have : (9 - ((c / 2 % 10 : ℕ) : ℝ)) * (9 ^ 7 * fp (c / 20)) ≤ (9 - ((c / 2 % 10 : ℕ) : ℝ)) * (v2 : ℝ) :=
      mul_le_mul_of_nonneg_left this (by linarith)
    calc _ = (9 - ((c / 2 % 10 : ℕ) : ℝ)) * (9 ^ 7 * fp (c / 20)) := by ring
      _ ≤ _ := this
  have c1 : 1 ∈ D → 9 ^ 8 * fp c ≤ (C.w1 : ℝ) * v1 := by
    intro h
    refine b1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (9:ℝ) ≤ ((C.w1 + c % 10 : ℕ) : ℝ) := by exact_mod_cast (by have := h1 h; omega : 9 ≤ C.w1 + c % 10)
    push_cast at this ⊢; linarith
  have c2 : 2 ∈ D → 9 ^ 8 * fp (c / 2) ≤ (C.w2 : ℝ) * v2 := by
    intro h
    refine b2.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (9:ℝ) ≤ ((C.w2 + c / 2 % 10 : ℕ) : ℝ) := by exact_mod_cast (by have := h2 h; omega : 9 ≤ C.w2 + c / 2 % 10)
    push_cast at this ⊢; linarith
  set T1 : ℝ := if 1 ∈ D then g 1 else 0 with hT1
  set T2 : ℝ := if 2 ∈ D then g 2 else 0 with hT2
  have pair : ∀ x1 x2 : ℕ, dp a * 9 ^ (n+3) ≤ 9 ^ s * x1 → (2 ∈ D → dp (a/2) * 9 ^ (n+3) ≤ 9 ^ s * x2) →
      9 ^ (n+11) * (T1 + T2) ≤ 9 ^ s * ((C.w1 * x1 * v1 + C.w2 * x2 * v2 : ℕ) : ℝ) := by
    intro x1 x2 hx1 hx2
    have e1 : 9 ^ (n+11) * T1 ≤ 9 ^ s * ((C.w1 * x1 * v1 : ℕ) : ℝ) := by
      rw [hT1]; split_ifs with h
      · have hx1' : (dp a : ℝ) * 9 ^ (n+3) ≤ 9 ^ s * (x1 : ℝ) := by exact_mod_cast hx1
        calc 9 ^ (n+11) * g 1 = ((dp a : ℝ) * 9 ^ (n+3)) * (9 ^ 8 * fp c) := by simp only [hg, Nat.div_one]; ring
          _ ≤ (9 ^ s * (x1 : ℝ)) * ((C.w1 : ℝ) * v1) :=
              mul_le_mul hx1' (c1 h) (mul_nonneg (by positivity) (fp_nonneg _)) (by positivity)
          _ = _ := by push_cast; ring
      · rw [mul_zero]; positivity
    have e2 : 9 ^ (n+11) * T2 ≤ 9 ^ s * ((C.w2 * x2 * v2 : ℕ) : ℝ) := by
      rw [hT2]; split_ifs with h
      · have hx2' : (dp (a/2) : ℝ) * 9 ^ (n+3) ≤ 9 ^ s * (x2 : ℝ) := by exact_mod_cast hx2 h
        calc 9 ^ (n+11) * g 2 = ((dp (a/2) : ℝ) * 9 ^ (n+3)) * (9 ^ 8 * fp (c/2)) := by simp only [hg]; ring
          _ ≤ (9 ^ s * (x2 : ℝ)) * ((C.w2 : ℝ) * v2) :=
              mul_le_mul hx2' (c2 h) (mul_nonneg (by positivity) (fp_nonneg _)) (by positivity)
          _ = _ := by push_cast; ring
      · rw [mul_zero]; positivity
    push_cast at e1 e2 ⊢; linarith
  have low : 9 ^ (n+11) * (T1 + T2) ≤ 9 ^ s * (lowT C.w1 C.w2 n X v1 v2 : ℝ) := by
    rw [lowT_eq]
    split_ifs with hN
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
      have q1 : ∀ d, dp a ≤ d * 9 ^ (t+1) → dp a * 9 ^ (n+3) ≤ 9 ^ (t+2) * (9 ^ (n+1) * (9 * d)) := by
        intro d h
        calc _ ≤ d * 9 ^ (t+1) * 9 ^ (n+3) := Nat.mul_le_mul_right _ h
          _ = _ := by ring
      have q2 : ∀ d, dp (a/2) ≤ d * 9 ^ t → dp (a/2) * 9 ^ (n+3) ≤ 9 ^ (t+2) * (9 ^ (n+1) * d) := by
        intro d h
        calc _ ≤ d * 9 ^ t * 9 ^ (n+3) := Nat.mul_le_mul_right _ h
          _ = _ := by ring
      have r8 := dp_not_nines (t+1) a has
      have fin : ∀ x y : ℕ, x * 72 * v1 + y * 16 * v2 ≤ max (x * 72 * v1 + y * 16 * v2) (x * 63 * v1 + y * 32 * v2) :=
        fun x y => le_max_left _ _
      have A1 : (2 ∈ D → dp (a/2) ≤ 16 * 9 ^ t) → 9 ^ (n+11) * (T1 + T2) ≤ 9 ^ (t+2) *
          ((9 ^ (n+1) * max (C.w1 * 72 * v1 + C.w2 * 16 * v2) (C.w1 * 63 * v1 + C.w2 * 32 * v2) : ℕ) : ℝ) := by
        intro h
        refine (pair _ _ (q1 8 r8) (fun h' => q2 16 (h h'))).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (P9 _).le
        have : C.w1 * (9 ^ (n+1) * (9 * 8)) * v1 + C.w2 * (9 ^ (n+1) * 16) * v2 =
          9 ^ (n+1) * (C.w1 * 72 * v1 + C.w2 * 16 * v2) := by ring
        rw [this]; exact_mod_cast Nat.mul_le_mul_left _ (le_max_left _ _)
      by_cases h2D : 2 ∈ D
      · have hpar := hodd h2D
        have e10 : 10 ^ (t+2) = 10 * (10 * 10 ^ t) := by ring
        have e11 : 10 ^ (t+1) = 10 * 10 ^ t := by ring
        rcases dich t a (by omega) with h7 | h16
        · have h32 := dp_half t (a/2) (by omega)
          refine (pair _ _ (q1 7 h7) (fun _ => q2 32 h32)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (P9 _).le
          have : C.w1 * (9 ^ (n+1) * (9 * 7)) * v1 + C.w2 * (9 ^ (n+1) * 32) * v2 =
            9 ^ (n+1) * (C.w1 * 63 * v1 + C.w2 * 32 * v2) := by ring
          rw [this]; exact_mod_cast Nat.mul_le_mul_left _ (le_max_right _ _)
        · exact A1 (fun _ => h16)
      · exact A1 (fun h => absurd h h2D)
    · refine pair _ _ ?_ (fun _ => entU_bound (by norm_num) (by norm_num) hX hX5 hs ha)
      have := dp_le_pow a (s - n)
      rw [ha, ← pdF_eq 7 X (by omega)] at this
      calc _ ≤ 9 ^ (s-n) * pdF 7 X * 9 ^ (n+3) := Nat.mul_le_mul_right _ this
        _ = 9 ^ (s - n + n) * (729 * pdF 7 X) := by rw [pow_add]; ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  -- collect
  have split : ∑ q ∈ D, g q ≤ T1 + T2 + ((ql C).map g).sum := by
    have hsub : D ⊆ (D.filter (· = 1) ∪ D.filter (· = 2)) ∪ (ql C).toFinset := by
      intro q hq
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      rcases hD q hq with h | h | h
      · exact Or.inl (Or.inl ⟨hq, h⟩)
      · exact Or.inl (Or.inr ⟨hq, h⟩)
      · exact Or.inr h
    have f1 : ∀ v, ∑ q ∈ D.filter (· = v), g q = if v ∈ D then g v else 0 := by
      intro v; rw [Finset.filter_eq']; split_ifs <;> simp
    have u2 : ∀ s t : Finset ℕ, ∑ q ∈ s ∪ t, g q ≤ ∑ q ∈ s, g q + ∑ q ∈ t, g q := by
      intro s t
      have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
      have h0 : 0 ≤ ∑ q ∈ s ∩ t, g q := Finset.sum_nonneg (fun q _ => g0 q)
      linarith
    calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => g0 q)
      _ ≤ _ := u2 _ _
      _ ≤ _ := add_le_add (u2 _ _) (sum_toFinset_le g g0 _)
      _ = _ := by rw [f1, f1]
  have hn3 : 675 * (9 * (S:ℝ) + (lowT C.w1 C.w2 n X v1 v2 : ℝ)) ≤ 613 * 9 ^ (n+11) := by exact_mod_cast hn2
  have e : (9:ℝ) ^ (n+11) = 9 * 9 ^ (n+10) := by ring
  have tot : 9 ^ (n+11) * ∑ q ∈ D, g q ≤ 9 ^ s * (9 * (S:ℝ) + (lowT C.w1 C.w2 n X v1 v2 : ℝ)) := by
    calc _ ≤ 9 ^ (n+11) * (T1 + T2 + ((ql C).map g).sum) := mul_le_mul_of_nonneg_left split (P9 _).le
      _ = 9 ^ (n+11) * (T1 + T2) + 9 * (9 ^ (n+10) * ((ql C).map g).sum) := by rw [e]; ring
      _ ≤ _ := by linarith
  have h4 := mul_le_mul_of_nonneg_left hn3 (P9 s).le
  have h5 : 9 ^ (n+11) * (675 * ∑ q ∈ D, g q) ≤ 9 ^ (n+11) * (613 * 9 ^ s) := by linarith
  have h6 := le_of_mul_le_mul_left h5 (P9 _)
  linarith

/-! ### Exact values of `b` -/
lemma mxF_spec (n : ℕ) : n ≤ 7 → ∀ N m, N < 10 ^ n → m ≤ N → dp m ≤ mxF n N := by
  induction n with
  | zero => intro _ N m h1 h2; have : m = 0 := by simp at h1; omega
            subst this; simp [dp_zero, mxF]
  | succ n ih =>
    intro hn N m h1 h2
    have e : mxF (n+1) N = bif Nat.ble N 9 then cU 1 N
      else cU (9 * mxF n (N / 10 - 1)) ((N % 10) * pdF 7 (N / 10)) := rfl
    have h10 : 10 ^ (n+1) = 10 * 10 ^ n := by ring
    have h7 : 10 ^ n ≤ 10 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e, cU_eq, cU_eq, cond_eq_ite]
    split_ifs with h
    · have h := Nat.le_of_ble_eq_true h
      have := dp_step 0 m (by omega)
      rw [dp_zero] at this
      simp only [mul_zero, zero_add, mul_one] at this
      exact this.trans (max_le (le_max_of_le_right h2) (le_max_left _ _))
    · have h' : ¬ N ≤ 9 := fun h9 => h (Nat.ble_eq_true_of_le h9)
      rcases Nat.lt_or_ge (m / 10) (N / 10) with h3 | h3
      · refine le_max_of_le_left ((dp_le_div m).trans (Nat.mul_le_mul_left _ ?_))
        exact ih (by omega) _ _ (by omega) (by omega)
      · have e2 : m / 10 = N / 10 := by omega
        refine le_max_of_le_right ?_
        rw [dp_rec (by omega : 0 < m), e2, pdF_eq 7 _ (by omega)]
        exact Nat.mul_le_mul_right _ (by omega)
lemma xU_bound {a s q : ℕ} (hs : 7 ≤ s) (ha : a + 1 < 10 ^ s) (h0 : 0 < q) :
    dp (a / q) * 9 ^ 7 ≤ 9 ^ s * xU q := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 7 := ⟨s - 7, by omega⟩
  unfold xU
  rw [cond_eq_ite]
  split_ifs with h
  · have h : q = 1 := by rwa [Nat.beq_eq] at h
    subst h
    rw [Nat.div_one]
    calc _ ≤ 8 * 9 ^ (t+6) * 9 ^ 7 := Nat.mul_le_mul_right _ (dp_not_nines (t+6) a ha)
      _ = _ := by ring
  · have h1 := dp_le_pow (a / q) t
    have h2 : a / q / 10 ^ t ≤ 9999999 / q := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
      apply Nat.div_le_div_right
      have : a / 10 ^ t < 10 ^ 7 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm 7 t]; omega
      omega
    have h3 := mxF_spec 7 le_rfl (9999999 / q) _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by norm_num)) h2
    calc _ ≤ 9 ^ t * mxF 7 (9999999 / q) * 9 ^ 7 :=
          Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h3))
      _ = _ := by rw [pow_add]; exact mul_right_comm _ _ _
def tE (b q : ℕ) : ℕ := xU q * gdF 7 (b / q - 1)
lemma exS_eq (b : ℕ) (hb : 0 < b) (r : ℕ) : exS b r = ∑ i ∈ range r,
    if (i+1) ∣ b ∧ (i+1)*(i+1) ≤ b then
      tE b (i+1) + (if (i+1)*(i+1) = b then 0 else tE b (b / (i+1))) else 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [sum_range_succ, ← ih]
    have e : exS b (r+1) = bif Nat.beq (b % (r+1)) 0 then
      bif Nat.ble ((r+1)*(r+1)) b then
        exS b r + (xU (r+1) * gdF 7 (b / (r+1) - 1) + (bif Nat.beq ((r+1)*(r+1)) b then 0
          else xU (b / (r+1)) * gdF 7 r)) else exS b r else exS b r := rfl
    rw [e, cond_eq_ite, cond_eq_ite, cond_eq_ite]
    simp only [Nat.beq_eq, Nat.ble_eq, ← Nat.dvd_iff_mod_eq_zero]
    by_cases h1 : (r+1) ∣ b
    · by_cases h3 : (r+1)*(r+1) ≤ b
      · have : b / (b / (r+1)) - 1 = r := by rw [Nat.div_div_self h1 hb.ne']; rfl
        have h13 : (r+1) ∣ b ∧ (r+1)*(r+1) ≤ b := ⟨h1, h3⟩
        rw [if_pos h1, if_pos h3, if_pos h13]
        simp only [tE, this]
      · have h13 : ¬ ((r+1) ∣ b ∧ (r+1)*(r+1) ≤ b) := fun h => h3 h.2
        rw [if_pos h1, if_neg h3, if_neg h13, add_zero]
    · have h13 : ¬ ((r+1) ∣ b ∧ (r+1)*(r+1) ≤ b) := fun h => h1 h.1
      rw [if_neg h1, if_neg h13, add_zero]
lemma ex_sound {b r a s : ℕ} (h : exOK b r = true) (hb : 0 < b) (hs : 7 ≤ s) (ha : a + 1 < 10 ^ s) :
    ∑ q ∈ b.divisors, (dp (a / q) : ℝ) * fp (b / q - 1) ≤ 93 / 81 * 9 ^ s := by
  unfold exOK at h
  simp only [cond_eq_ite, Bool.if_false_left, Bool.if_false_right, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hr : b < (r+1) * (r+1) := by
    by_contra hh
    have : Nat.ble ((r+1)*(r+1)) b = true := Nat.ble_eq_true_of_le (not_lt.mp hh)
    simp_all
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 : 81 * exS b r ≤ 2127541698311373 := Nat.le_of_ble_eq_true h3
  have key : ∑ q ∈ b.divisors, tE b q ≤ exS b r := by
    rw [exS_eq b hb, ← Finset.sum_filter, Finset.sum_add_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not b.divisors (fun q => q * q ≤ b)]
    apply add_le_add
    · rw [← Finset.sum_image (f := fun q => tE b q) (g := fun i => i + 1) (by intro x _ y _ h; simpa using h)]
      apply Finset.sum_le_sum_of_subset
      intro q hq
      simp only [Finset.mem_filter, Nat.mem_divisors] at hq
      have := Nat.pos_of_dvd_of_pos hq.1.1 hb
      have hqr : q < r + 1 := by
        by_contra hc
        have : (r+1) * (r+1) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
        omega
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨q - 1, ⟨by omega, by rw [Nat.sub_add_cancel this]; exact ⟨hq.1.1, hq.2⟩⟩, by omega⟩
    · have e : ∀ i ∈ (range r).filter (fun i => (i+1) ∣ b ∧ (i+1)*(i+1) ≤ b),
          (if (i+1)*(i+1) = b then 0 else tE b (b / (i+1))) = if ¬ (i+1)*(i+1) = b then tE b (b / (i+1)) else 0 := by
        intro i _; split_ifs <;> simp_all
      rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
      rw [← Finset.sum_image (f := fun q => tE b q) (g := fun i => b / (i + 1))]
      · apply Finset.sum_le_sum_of_subset
        intro q hq
        simp only [Finset.mem_filter, Nat.mem_divisors] at hq
        have hq0 := Nat.pos_of_dvd_of_pos hq.1.1 hb
        obtain ⟨m, hm⟩ := hq.1.1
        have hm0 : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h; · simp [h] at hm; omega
                               · exact h
        have hmq : m < q := by
          by_contra hc
          have : q * q ≤ q * m := Nat.mul_le_mul_left _ (by omega)
          omega
        have hmm : m * m < b := by rw [hm]; exact Nat.mul_lt_mul_of_pos_right hmq hm0
        have hmr : m < r + 1 := by
          by_contra hc
          have : (r+1) * (r+1) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
          omega
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        refine ⟨m - 1, ⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩ <;> rw [Nat.sub_add_cancel hm0]
        · exact ⟨⟨q, by rw [hm]; ring⟩, hmm.le⟩
        · omega
        · rw [hm]; exact Nat.mul_div_cancel _ hm0
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq] at hx hy
        have e1 := Nat.div_div_self hx.1.2.1 hb.ne'
        have e2 := Nat.div_div_self hy.1.2.1 hb.ne'
        simp only at hxy
        rw [hxy, e2] at e1; omega
  have pt : ∀ q ∈ b.divisors, 9 ^ 14 * ((dp (a / q) : ℝ) * fp (b / q - 1)) ≤ 9 ^ s * (tE b q : ℝ) := by
    intro q hq
    have hq0 := Nat.pos_of_mem_divisors hq
    have e1 : (dp (a / q) : ℝ) * 9 ^ 7 ≤ 9 ^ s * (xU q : ℝ) := by exact_mod_cast xU_bound hs ha hq0
    have e2 := gdF_eq 7 (b / q - 1) (by have := Nat.div_le_self b q; omega)
    calc _ = ((dp (a / q) : ℝ) * 9 ^ 7) * (9 ^ 7 * fp (b / q - 1)) := by ring
      _ ≤ (9 ^ s * (xU q : ℝ)) * (9 ^ 7 * fp (b / q - 1)) :=
          mul_le_mul_of_nonneg_right e1 (mul_nonneg (by positivity) (fp_nonneg _))
      _ = _ := by rw [← e2]; unfold tE; push_cast; ring
  have tot := Finset.sum_le_sum pt
  rw [← Finset.mul_sum, ← Finset.mul_sum] at tot
  have key' : (81:ℝ) * (∑ q ∈ b.divisors, (tE b q : ℝ)) ≤ 2127541698311373 := by
    exact_mod_cast (Nat.mul_le_mul_left 81 key).trans h3
  have : (0:ℝ) < 9 ^ s := by positivity
  nlinarith

/-! ### Soundness of the tree -/
lemma digit_child (a t : ℕ) : a / 10 ^ t = 10 * (a / 10 ^ (t+1)) + a / 10 ^ t % 10 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
lemma go_sound {C : Cs} (G : Good C) {s L a b : ℕ} (hs7 : 7 ≤ s) (has : a + 1 < 10 ^ s) (hb : 0 < b)
    (hL : 5 ≤ L) (hcL : b - 1 < 10 ^ L) (D : Finset ℕ) (hD : ∀ q ∈ D, q = 1 ∨ q = 2 ∨ q ∈ ql C)
    (h1 : 1 ∈ D → 9 - (b - 1) % 10 ≤ C.w1) (h2 : 2 ∈ D → 9 - ((b - 1) / 2) % 10 ≤ C.w2)
    (hodd : 2 ∈ D → a % 2 = 1) (f : ℕ) : ∀ n X k Y, go C f n X k Y = true → n + f + 3 ≤ s → 0 < X →
    a / 10 ^ (s - n) = X → k ≤ L → (b - 1) / 10 ^ (L - k) = Y →
    (∑ q ∈ D, (dp (a / q) : ℝ) * fp ((b - 1) / q) ≤ 613 / 675 * 9 ^ s) ∨
    (∑ q ∈ b.divisors, (dp (a / q) : ℝ) * fp (b / q - 1) ≤ 93 / 81 * 9 ^ s) := by
  induction f with
  | zero => intro n X k Y h; exact absurd h (by simp [go])
  | succ f ih =>
    intro n X k Y h hs hX ha hk hY
    rw [go_succ] at h
    cases hn : nodeB C n X k Y with
    | true =>
      exact Or.inl (node_sound G hn hX (by omega) ha has hL hk hY hcL D hD h1 h2 hodd)
    | false =>
      rw [hn] at h
      cases h7 : Nat.ble 7 k with
      | true => rw [h7] at h; simp at h
      | false =>
        rw [h7] at h
        have hk7 : k < 7 := by
          by_contra hh
          have := Nat.ble_eq_true_of_le (not_lt.mp hh)
          rw [h7] at this; simp at this
        cases h5 : (bif Nat.ble 5 k then exOK (Nat.succ Y) 1000 else true) with
        | false => rw [h5] at h; simp at h
        | true =>
          rw [h5] at h
          simp only [cond_false, cond_true] at h
          rcases Nat.lt_or_ge k L with hkL | hkL
          · cases hkn : Nat.ble k n with
            | true =>
              rw [hkn, cond_true] at h
              have e : L - k = L - (k+1) + 1 := by omega
              have := digit_child (b-1) (L - (k+1))
              rw [← e, hY] at this
              have h' := all10_spec h ((b-1) / 10 ^ (L - (k+1)) % 10) (by omega)
              rw [fc_eq] at h'
              exact ih n X (k+1) _ h' (by omega) hX ha (by omega) this
            | false =>
              rw [hkn, cond_false] at h
              have e : s - n = s - (n+1) + 1 := by omega
              have := digit_child a (s - (n+1))
              rw [← e, ha] at this
              have h' := all10_spec h (a / 10 ^ (s - (n+1)) % 10) (by omega)
              rw [fc_eq] at h'
              refine ih (n+1) _ k Y h' (by omega) ?_ this hk hY
              exact Nat.lt_of_lt_of_le (Nat.mul_pos (by norm_num) hX) (Nat.le_add_right _ _)
          · right
            have hkL : k = L := by omega
            have : Nat.ble 5 k = true := Nat.ble_eq_true_of_le (by omega)
            rw [this, cond_true] at h5
            rw [hkL, Nat.sub_self, pow_zero, Nat.div_one] at hY
            have e : Nat.succ Y = b := by rw [← hY]; show b - 1 + 1 = b; omega
            rw [e] at h5
            exact ex_sound h5 hb hs7 has

/-! ### Scores -/
/-- the pair sum, not normalised -/
noncomputable def Sc (A b : ℕ) : ℝ := ∑ q ∈ (A.gcd b).divisors, (dp (A / q - 1) : ℝ) * fp (b / q - 1)
noncomputable def al : ℝ := Real.logb 10 9
/-- the tail estimate (proved below) -/
def Tail : Prop := ∀ A b : ℕ, 0 < A → 0 < b →
  ∑ q ∈ (A.gcd b).divisors.filter (1000 ≤ ·), (dp (A / q - 1) : ℝ) * fp (b / q - 1) ≤ 6 / 25 * (A : ℝ) ^ al
lemma div_pred {A q : ℕ} (hA : 0 < A) (h : q ∣ A) : A / q - 1 = (A - 1) / q := by
  obtain ⟨m, rfl⟩ := h
  have hq : 0 < q := Nat.pos_of_mul_pos_right hA
  have hm : 0 < m := Nat.pos_of_mul_pos_left hA
  rw [Nat.mul_div_cancel_left _ hq]
  symm
  rw [Nat.div_eq_iff hq]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : q * (k + 1) = k * q + q := by ring
  constructor <;> rw [Nat.add_sub_cancel] <;> omega
lemma rpow_al_le {A s : ℕ} (h : A ≤ 10 ^ s) : (A : ℝ) ^ al ≤ 9 ^ s := by
  have h0 : 0 ≤ al := Real.logb_nonneg (by norm_num) (by norm_num)
  have h1 : (10:ℝ) ^ al = 9 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  calc (A : ℝ) ^ al ≤ ((10:ℝ) ^ s) ^ al := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) h0
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), h1, Real.rpow_natCast]

lemma big_b {C : Cs} (G : Good C) (hgo : ∀ X, 1 ≤ X → X < 10 → ∀ Y, 1 ≤ Y → Y < 10 → go C 12 1 X 1 Y = true)
    (Tl : Tail) {A b s : ℕ} (hA : 10 ^ (s-1) < A) (hAs : A < 10 ^ s) (hs : 16 ≤ s) (hb : 10 ^ 4 < b)
    (hcov : ∀ q, q ∣ A → q ∣ b → 3 ≤ q → q < 1000 → q ∈ ql C) (h1 : 9 - (b - 1) % 10 ≤ C.w1)
    (h2 : 2 ∣ b → 9 - ((b - 1) / 2) % 10 ≤ C.w2) : Sc A b ≤ 93 / 81 * 9 ^ s := by
  have hA0 : 0 < A := lt_of_le_of_lt (Nat.zero_le _) hA
  have hb0 : 0 < b := by omega
  have hg0 : A.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left _ hA0).ne'
  obtain ⟨L, hL1, hL2⟩ : ∃ L, 10 ^ (L-1) ≤ b - 1 ∧ b - 1 < 10 ^ L := by
    refine ⟨Nat.log 10 (b-1) + 1, ?_, Nat.lt_pow_succ_log_self (by norm_num) _⟩
    exact Nat.pow_log_le_self 10 (by omega)
  have hL5 : 5 ≤ L := by
    by_contra hh
    have : 10 ^ L ≤ 10 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have first : ∀ m t : ℕ, 1 ≤ t → 10 ^ (t-1) ≤ m → m < 10 ^ t → 1 ≤ m / 10 ^ (t-1) ∧ m / 10 ^ (t-1) < 10 := by
    intro m t ht h1 h2
    constructor
    · exact Nat.div_pos h1 (by positivity)
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', Nat.sub_add_cancel ht]; exact h2
  have fX := first (A-1) s (by omega) (by omega) (by omega)
  have fY := first (b-1) L (by omega) hL1 hL2
  set D := (A.gcd b).divisors.filter (¬ 1000 ≤ ·) with hDdef
  have mD : ∀ q ∈ D, q ∣ A ∧ q ∣ b ∧ 0 < q ∧ q < 1000 := by
    intro q hq
    simp only [hDdef, Finset.mem_filter, Nat.mem_divisors] at hq
    have := Nat.pos_of_dvd_of_pos hq.1.1 (Nat.pos_of_ne_zero hg0)
    exact ⟨hq.1.1.trans (Nat.gcd_dvd_left _ _), hq.1.1.trans (Nat.gcd_dvd_right _ _), this, by omega⟩
  have R := go_sound G (s := s) (L := L) (a := A-1) (b := b) (by omega) (by omega) hb0 hL5 hL2 D
    (by
      intro q hq
      obtain ⟨q1, q2, q3, q4⟩ := mD q hq
      by_cases h3 : 3 ≤ q
      · exact Or.inr (Or.inr (hcov q q1 q2 h3 q4))
      · omega)
    (fun _ => h1) (fun h => h2 (mD 2 h).2.1) (fun h => by have := (mD 2 h).1; omega)
    12 1 _ 1 _ (hgo _ fX.1 fX.2 _ fY.1 fY.2) (by omega) fX.1 rfl (by omega) rfl
  have g0 : ∀ q, 0 ≤ (dp (A / q - 1) : ℝ) * fp (b / q - 1) := fun q => mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _)
  rcases R with R | R
  · have e : ∑ q ∈ D, (dp (A / q - 1) : ℝ) * fp (b / q - 1) = ∑ q ∈ D, (dp ((A-1) / q) : ℝ) * fp ((b - 1) / q) := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [div_pred hA0 (mD q hq).1, div_pred hb0 (mD q hq).2.1]
    have t := Tl A b hA0 hb0
    have t2 := rpow_al_le hAs.le
    unfold Sc
    rw [← Finset.sum_filter_add_sum_filter_not _ (1000 ≤ ·), ← hDdef, e]
    linarith
  · refine le_trans ?_ R
    unfold Sc
    have sub : (A.gcd b).divisors ⊆ b.divisors := Nat.divisors_subset_of_dvd hb0.ne' (Nat.gcd_dvd_right _ _)
    calc _ = ∑ q ∈ (A.gcd b).divisors, (dp ((A-1) / q) : ℝ) * fp (b / q - 1) := by
          refine Finset.sum_congr rfl (fun q hq => ?_)
          rw [div_pred hA0 ((Nat.dvd_of_mem_divisors hq).trans (Nat.gcd_dvd_left _ _))]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub
          (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _))

/-! ### The tail `q ≥ 1000` -/
lemma tail_bound : Tail := by
  intro A b hA hb
  have h := A093.tailA hA hb ((A.gcd b).divisors.filter (1000 ≤ ·))
    (fun q hq => (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1).trans (Nat.gcd_dvd_left _ _))
    (fun q hq => (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1).trans (Nat.gcd_dvd_right _ _))
    (fun q hq => (Finset.mem_filter.mp hq).2) (fun _ _ _ _ h => h)
  exact h

/-! ### Scaling, small `b`, and `A = 10^s` -/
lemma dp_scale (k : ℕ) (m : ℕ) (hm : 0 < m) : dp (10 ^ k * m - 1) = 9 ^ k * dp (m - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 10 ^ k * m := by positivity
    have e : 10 ^ (k+1) * m = 10 * (10 ^ k * m) := by ring
    rw [e, dp_rec (by omega), show (10 * (10 ^ k * m) - 1) % 10 = 9 by omega,
      show (10 * (10 ^ k * m) - 1) / 10 = 10 ^ k * m - 1 by omega, ih]; ring
lemma term0 (A b q : ℕ) : 0 ≤ (dp (A / q - 1) : ℝ) * fp (b / q - 1) :=
  mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _)
lemma Sc_scale (k : ℕ) {A b : ℕ} (hA : 0 < A) : 9 ^ k * Sc A b ≤ Sc (10 ^ k * A) b := by
  unfold Sc
  have hg : (10 ^ k * A).gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by positivity)).ne'
  have sub : (A.gcd b).divisors ⊆ ((10 ^ k * A).gcd b).divisors :=
    Nat.divisors_subset_of_dvd hg (Nat.gcd_dvd_gcd_of_dvd_left _ (Dvd.intro_left _ rfl))
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun q hq => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => term0 _ _ _))
  have hqA := (Nat.dvd_of_mem_divisors hq).trans (Nat.gcd_dvd_left _ _)
  have hm : 0 < A / q := Nat.div_pos (Nat.le_of_dvd hA hqA) (Nat.pos_of_dvd_of_pos hqA hA)
  rw [Nat.mul_div_assoc _ hqA, dp_scale k _ hm]
  push_cast
  exact le_of_eq (by ring)

lemma Sc_le_full {A b s : ℕ} (hA : 0 < A) (hb : 0 < b)
    (h : ∑ q ∈ b.divisors, (dp ((A - 1) / q) : ℝ) * fp (b / q - 1) ≤ 93 / 81 * 9 ^ s) :
    Sc A b ≤ 93 / 81 * 9 ^ s := by
  refine le_trans ?_ h
  unfold Sc
  have sub : (A.gcd b).divisors ⊆ b.divisors := Nat.divisors_subset_of_dvd hb.ne' (Nat.gcd_dvd_right _ _)
  calc _ = ∑ q ∈ (A.gcd b).divisors, (dp ((A-1) / q) : ℝ) * fp (b / q - 1) := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [div_pred hA ((Nat.dvd_of_mem_divisors hq).trans (Nat.gcd_dvd_left _ _))]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _))

/-- `b = 2, 12, 24`: the first digit of `A - 1` is enough -/
lemma few_b {A b s : ℕ} (F : ℕ → ℕ) (hb : 0 < b) (hb2 : 2 ∣ b) (hb9 : b < 1000)
    (hF : ∀ q ∈ b.divisors, 81 * fp (b / q - 1) ≤ F q)
    (c1 : ∀ X ∈ Finset.Icc 1 8, ∑ q ∈ b.divisors, entU X q * F q ≤ 93 * 9 ^ 4)
    (c2 : 5832 * F 1 + 1296 * F 2 + ∑ q ∈ b.divisors.filter (3 ≤ ·), entU 9 q * F q ≤ 93 * 9 ^ 4)
    (c3 : 5103 * F 1 + 2592 * F 2 + ∑ q ∈ b.divisors.filter (3 ≤ ·), entU 9 q * F q ≤ 93 * 9 ^ 4)
    (hs : 16 ≤ s) (hA : 10 ^ (s-1) < A) (hAs : A < 10 ^ s) : Sc A b ≤ 93 / 81 * 9 ^ s := by
  have hA0 : 0 < A := lt_of_le_of_lt (Nat.zero_le _) hA
  have P9 : (0:ℝ) < 9 ^ s := by positivity
  set a := A - 1 with hadef
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have e1 : t + 2 - 1 = t + 1 := rfl
  rw [e1] at hA
  have e10 : 10 ^ (t+2) = 10 * 10 ^ (t+1) := by ring
  have e11 : 10 ^ (t+1) = 10 * 10 ^ t := by ring
  have hX1 : 1 ≤ a / 10 ^ (t+1) := Nat.div_pos (by omega) (by positivity)
  have hX2 : a / 10 ^ (t+1) < 10 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have bd : ∀ q ∈ b.divisors, dp (a / q) * 9 ^ 4 ≤ 9 ^ (t+2) * entU (a / 10 ^ (t+1)) q := by
    intro q hq
    exact entU_bound (n := 1) (Nat.pos_of_mem_divisors hq)
      (lt_of_le_of_lt (Nat.divisor_le hq) hb9) (by omega) (by omega) (by omega) rfl
  -- a generic finishing step
  have fin : ∀ (D : Finset ℕ) (u : ℕ → ℕ), D ⊆ b.divisors → (∀ q ∈ D, dp (a / q) * 9 ^ 4 ≤ 9 ^ (t+2) * u q) →
      ∑ q ∈ D, u q * F q ≤ 93 * 9 ^ 4 → ∑ q ∈ D, (dp (a / q) : ℝ) * fp (b / q - 1) ≤ 93 / 81 * 9 ^ (t+2) := by
    intro D u hD hu hsum
    have : ∀ q ∈ D, (81 * 9 ^ 4) * ((dp (a / q) : ℝ) * fp (b / q - 1)) ≤ 9 ^ (t+2) * ((u q * F q : ℕ) : ℝ) := by
      intro q hq
      have h1 : (dp (a / q) : ℝ) * 9 ^ 4 ≤ 9 ^ (t+2) * (u q : ℝ) := by exact_mod_cast hu q hq
      calc _ = ((dp (a / q) : ℝ) * 9 ^ 4) * (81 * fp (b / q - 1)) := by ring
        _ ≤ (9 ^ (t+2) * (u q : ℝ)) * (F q : ℝ) :=
            mul_le_mul h1 (hF q (hD hq)) (mul_nonneg (by norm_num) (fp_nonneg _)) (by positivity)
        _ = _ := by push_cast; ring
    have h2 := Finset.sum_le_sum this
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at h2
    have h3 : ((∑ q ∈ D, u q * F q : ℕ) : ℝ) ≤ 93 * 9 ^ 4 := by exact_mod_cast hsum
    have h4 := mul_le_mul_of_nonneg_left h3 P9.le
    nlinarith
  rcases Nat.lt_or_ge (a / 10 ^ (t+1)) 9 with h | h
  · apply Sc_le_full hA0 hb
    exact fin _ _ subset_rfl bd (c1 _ (Finset.mem_Icc.mpr ⟨hX1, by omega⟩))
  · have hX : a / 10 ^ (t+1) = 9 := by omega
    rw [hX] at bd
    have eS : Sc A b = ∑ q ∈ (A.gcd b).divisors, (dp (a / q) : ℝ) * fp (b / q - 1) := by
      unfold Sc
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [div_pred hA0 ((Nat.dvd_of_mem_divisors hq).trans (Nat.gcd_dvd_left _ _))]
    rw [eS]
    have sub : (A.gcd b).divisors ⊆ b.divisors := Nat.divisors_subset_of_dvd hb.ne' (Nat.gcd_dvd_right _ _)
    have r8 : dp a ≤ 8 * 9 ^ (t+1) := dp_not_nines (t+1) a (by omega)
    have h1b : 1 ∈ b.divisors := Nat.one_mem_divisors.mpr hb.ne'
    have h2b : 2 ∈ b.divisors := Nat.mem_divisors.mpr ⟨hb2, hb.ne'⟩
    have split : ∀ f : ℕ → ℕ, ∑ q ∈ b.divisors, f q = f 1 + f 2 + ∑ q ∈ b.divisors.filter (3 ≤ ·), f q := by
      intro f
      have : b.divisors = insert 1 (insert 2 (b.divisors.filter (3 ≤ ·))) := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hq; have := Nat.pos_of_mem_divisors hq
          by_cases h3 : 3 ≤ q
          · exact Or.inr (Or.inr ⟨hq, h3⟩)
          · omega
        · rintro (rfl | rfl | ⟨hq, -⟩) <;> assumption
      conv_lhs => rw [this]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
    have go2 : ∀ p1 p2 : ℕ, dp a * 9 ^ 4 ≤ 9 ^ (t+2) * p1 → (2 ∈ (A.gcd b).divisors → dp (a/2) * 9 ^ 4 ≤ 9 ^ (t+2) * p2) →
        p1 * F 1 + p2 * F 2 + ∑ q ∈ b.divisors.filter (3 ≤ ·), entU 9 q * F q ≤ 93 * 9 ^ 4 →
        ∑ q ∈ (A.gcd b).divisors, (dp (a / q) : ℝ) * fp (b / q - 1) ≤ 93 / 81 * 9 ^ (t+2) := by
      intro p1 p2 hp1 hp2 hsum
      set u : ℕ → ℕ := fun q => if q = 1 then p1 else if q = 2 then p2 else entU 9 q with hu
      apply fin _ u sub
      · intro q hq
        simp only [hu]
        split_ifs with i1 i2
        · rw [i1, Nat.div_one]; exact hp1
        · rw [i2] at hq ⊢; exact hp2 hq
        · exact bd q (sub hq)
      · calc _ ≤ ∑ q ∈ b.divisors, u q * F q := Finset.sum_le_sum_of_subset sub
          _ = p1 * F 1 + p2 * F 2 + ∑ q ∈ b.divisors.filter (3 ≤ ·), entU 9 q * F q := by
              rw [split]; congr 1
              refine Finset.sum_congr rfl (fun q hq => ?_)
              have := (Finset.mem_filter.mp hq).2
              simp only [hu]; rw [if_neg (by omega), if_neg (by omega)]
          _ ≤ _ := hsum
    have q1 : ∀ d, dp a ≤ d * 9 ^ (t+1) → dp a * 9 ^ 4 ≤ 9 ^ (t+2) * (729 * d) := by
      intro d h
      calc _ ≤ d * 9 ^ (t+1) * 9 ^ 4 := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    have q2 : ∀ d, dp (a/2) ≤ d * 9 ^ t → dp (a/2) * 9 ^ 4 ≤ 9 ^ (t+2) * (81 * d) := by
      intro d h
      calc _ ≤ d * 9 ^ t * 9 ^ 4 := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    by_cases h2D : 2 ∈ (A.gcd b).divisors
    · have hpar : 2 ∣ A := (Nat.dvd_of_mem_divisors h2D).trans (Nat.gcd_dvd_left _ _)
      rcases dich t a (by omega) with h7 | h16
      · exact go2 _ _ (q1 7 h7) (fun _ => q2 32 (dp_half t (a/2) (by omega))) c3
      · exact go2 _ _ (q1 8 r8) (fun _ => q2 16 h16) c2
    · exact go2 _ _ (q1 8 r8) (fun h => absurd h h2D) c2

/-! `A = 10^s` -/
lemma fp_lead {m e d : ℕ} (hd : d ≤ m / 10 ^ e) : fp m ≤ (9 - ((min d 9 : ℕ) : ℝ)) / 9 ∨ m / 10 ^ e ≥ 10 := by
  rcases Nat.lt_or_ge (m / 10 ^ e) 10 with h | h
  · left
    refine (fp_le_pow m e).trans ?_
    rw [fp_rec, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, show fp 0 = 1 by simp [fp], mul_one]
    have : ((min d 9 : ℕ) : ℝ) ≤ ((m / 10 ^ e : ℕ) : ℝ) := by exact_mod_cast (min_le_left d 9).trans hd
    linarith
  · exact Or.inr h
lemma fp_pos_le {m : ℕ} (hm : 0 < m) : fp m ≤ 8 / 9 := by
  have h1 : 1 ≤ m / 10 ^ Nat.log 10 m := Nat.div_pos (Nat.pow_log_le_self 10 hm.ne') (by positivity)
  have h2 : m / 10 ^ Nat.log 10 m < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) m
  rcases fp_lead h1 with h | h
  · norm_num at h; linarith
  · omega
lemma lead2 {m : ℕ} (hm : 2 ≤ m) : 8 * fp m + 4 * fp (m / 2) ≤ 31 / 3 := by
  set j := Nat.log 10 m with hj
  have h1 : 10 ^ j ≤ m := Nat.pow_log_le_self 10 (by omega)
  have h2 : m < 10 ^ (j+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have e : 10 ^ (j+1) = 10 * 10 ^ j := by ring
  have p1 := fp_pos_le (m := m) (by omega)
  have p2 := fp_pos_le (m := m / 2) (by omega)
  rcases Nat.lt_or_ge m (2 * 10 ^ j) with h | h
  · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0] at h; simp at h; omega
      · exact ⟨j - 1, by omega⟩
    rw [hi, pow_succ] at h h1
    have q1 : 5 ≤ m / 2 / 10 ^ i := by rw [Nat.le_div_iff_mul_le (by positivity)]; omega
    have q2 : m / 2 / 10 ^ i < 10 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    rcases fp_lead q1 with h3 | h3
    · norm_num at h3; linarith
    · omega
  · have q1 : 2 ≤ m / 10 ^ j := by rw [Nat.le_div_iff_mul_le (by positivity)]; omega
    have q2 : m / 10 ^ j < 10 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    rcases fp_lead q1 with h3 | h3
    · norm_num at h3; linarith
    · omega
lemma fp_split (c : ℕ) : 9 * fp c + 4 * fp (c / 2) =
    (9 - ((c % 10 : ℕ) : ℝ)) * fp (c / 10) + 4 * (9 - ((c / 2 % 10 : ℕ) : ℝ)) / 9 * fp (c / 10 / 2) := by
  rw [fp_rec c, fp_rec (c / 2), Nat.div_div_eq_div_mul c 2 10, Nat.div_div_eq_div_mul c 10 2]; ring
lemma two_case {b : ℕ} (h2 : b % 4 = 2) (h5 : b % 5 ≠ 0) (hb : b ≠ 2) :
    9 * fp (b - 1) + 4 * fp ((b - 1) / 2) ≤ 31 / 3 := by
  rw [fp_split]
  have n1 := fp_le_one ((b-1) / 10)
  have n2 := fp_le_one ((b-1) / 10 / 2)
  have n3 := fp_nonneg ((b-1) / 10)
  have n4 := fp_nonneg ((b-1) / 10 / 2)
  have : b % 20 = 2 ∨ b % 20 = 6 ∨ b % 20 = 14 ∨ b % 20 = 18 := by omega
  rcases this with h | h | h | h
  · rw [show (b-1) % 10 = 1 by omega, show (b-1) / 2 % 10 = 0 by omega]
    have := lead2 (m := (b-1) / 10) (by omega)
    push_cast; linarith
  · rw [show (b-1) % 10 = 5 by omega, show (b-1) / 2 % 10 = 2 by omega]; push_cast; linarith
  · rw [show (b-1) % 10 = 3 by omega, show (b-1) / 2 % 10 = 6 by omega]; push_cast; linarith
  · rw [show (b-1) % 10 = 7 by omega, show (b-1) / 2 % 10 = 8 by omega]; push_cast; linarith
lemma four_case {b : ℕ} (h2 : b % 4 = 0) (h5 : b % 5 ≠ 0) (hb : b ≠ 4) :
    9 * fp (b - 1) + 4 * fp ((b - 1) / 2) ≤ 80 / 9 := by
  rw [fp_split]
  have n1 := fp_le_one ((b-1) / 10)
  have n2 := fp_le_one ((b-1) / 10 / 2)
  have : b % 20 = 4 ∨ b % 20 = 8 ∨ b % 20 = 12 ∨ b % 20 = 16 := by omega
  rcases this with h | h | h | h
  · rw [show (b-1) % 10 = 3 by omega, show (b-1) / 2 % 10 = 1 by omega]
    have := fp_pos_le (m := (b-1)/10) (by omega)
    push_cast; linarith
  · rw [show (b-1) % 10 = 7 by omega, show (b-1) / 2 % 10 = 3 by omega]; push_cast; linarith
  · rw [show (b-1) % 10 = 1 by omega, show (b-1) / 2 % 10 = 5 by omega]
    have := fp_pos_le (m := (b-1)/10) (by omega)
    push_cast; linarith
  · rw [show (b-1) % 10 = 5 by omega, show (b-1) / 2 % 10 = 7 by omega]; push_cast; linarith

lemma geo4 (n : ℕ) : ∑ i ∈ range n, (1/9:ℝ) ^ (i / 4) ≤ 9 / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> simp [sum_range_succ] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 + m := ⟨n - 4, by omega⟩
      rw [Finset.sum_range_add]
      have e : ∀ i ∈ range m, (1/9:ℝ) ^ ((4 + i) / 4) = 1/9 * (1/9:ℝ) ^ (i / 4) := by
        intro i _; rw [show (4 + i) / 4 = i / 4 + 1 by omega, pow_succ]; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have := ih m (by omega)
      have h4 : ∑ i ∈ range 4, (1/9:ℝ) ^ (i / 4) = 4 := by simp [sum_range_succ]; norm_num
      rw [h4]; linarith
lemma nines_div {s i : ℕ} (hi : i ≤ s) : (dp ((10 ^ s - 1) / 2 ^ i) : ℝ) ≤ 9 ^ s * (1/9) ^ (i / 4) := by
  have h1 : (10 ^ s - 1) / 2 ^ i < 10 ^ (s - i / 4) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have h2 : 10 ^ (i / 4) ≤ 2 ^ i := by
      calc 10 ^ (i/4) ≤ 16 ^ (i/4) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (4 * (i/4)) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 10 ^ s = 10 ^ (s - i/4) * 10 ^ (i/4) := by rw [← pow_add]; congr 1; omega
    have h4 := Nat.mul_le_mul_left (10 ^ (s - i/4)) h2
    have h5 : 0 < 10 ^ s := by positivity
    omega
  have h2 : (dp ((10 ^ s - 1) / 2 ^ i) : ℝ) ≤ 9 ^ (s - i/4) := by exact_mod_cast dp_lt_pow h1
  refine h2.trans (le_of_eq ?_)
  have h3 : (9:ℝ) ^ s = 9 ^ (s - i/4) * 9 ^ (i/4) := by rw [← pow_add]; congr 1; omega
  rw [h3, mul_assoc, ← mul_pow]; norm_num
def U7 (q : ℕ) : ℕ := pdF 7 (9999999 / q)
lemma nines_U7 {s q : ℕ} (hs : 7 ≤ s) : dp ((10 ^ s - 1) / q) * 9 ^ 7 ≤ 9 ^ s * U7 q := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 7 := ⟨s - 7, by omega⟩
  have h1 := dp_le_pow ((10 ^ (t+7) - 1) / q) t
  have h2 : (10 ^ (t+7) - 1) / q / 10 ^ t = 9999999 / q := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [Nat.div_eq_iff (by positivity)]
    have : 10 ^ (t+7) = 10 ^ t * 10000000 := by rw [pow_add]; norm_num
    omega
  rw [h2, ← pdF_eq 7 (9999999 / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by norm_num))] at h1
  calc _ ≤ 9 ^ t * pdF 7 (9999999 / q) * 9 ^ 7 := Nat.mul_le_mul_right _ h1
    _ = _ := by rw [pow_add]; exact mul_right_comm _ _ _

lemma pow_case (Tl : Tail) {s b : ℕ} (hs : 16 ≤ s) (hb : 0 < b) (h2 : b ≠ 2) (h4 : b ≠ 4) :
    Sc (10 ^ s) b ≤ 93 / 81 * 9 ^ s := by
  have hA : 0 < 10 ^ s := by positivity
  have P9 : (0:ℝ) < 9 ^ s := by positivity
  set a := 10 ^ s - 1 with ha
  set D := ((10 ^ s).gcd b).divisors with hD
  have dA : ∀ q ∈ D, q ∣ 10 ^ s := fun q hq => (Nat.dvd_of_mem_divisors hq).trans (Nat.gcd_dvd_left _ _)
  have db : ∀ q ∈ D, q ∣ b := fun q hq => (Nat.dvd_of_mem_divisors hq).trans (Nat.gcd_dvd_right _ _)
  set g : ℕ → ℝ := fun q => (dp (a / q) : ℝ) * fp ((b - 1) / q) with hg
  have g0 : ∀ q, 0 ≤ g q := fun q => mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _)
  have gle : ∀ q, g q ≤ dp (a / q) := fun q => by
    have := mul_le_mul_of_nonneg_left (fp_le_one ((b-1)/q)) (Nat.cast_nonneg (α := ℝ) (dp (a / q)))
    simpa [hg] using this
  have eS : Sc (10 ^ s) b = ∑ q ∈ D, g q := by
    unfold Sc
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [div_pred hA (dA q hq), div_pred hb (db q hq)]
  have form : ∀ q ∈ D, ∃ i j, i ≤ s ∧ j ≤ s ∧ q = 2 ^ i * 5 ^ j := by
    intro q hq
    have h := dA q hq
    rw [show 10 ^ s = 2 ^ s * 5 ^ s by rw [← mul_pow]; norm_num] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp h
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hy
    exact ⟨i, j, hi, hj, rfl⟩
  have u1 : (dp a : ℝ) ≤ 9 ^ s := by exact_mod_cast dp_lt_pow (by omega : a < 10 ^ s)
  have u2 : 9 * (dp (a / 2) : ℝ) ≤ 4 * 9 ^ s := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have : dp (a / 2) ≤ 4 * 9 ^ t := dp_lt_lead (by norm_num) (by norm_num) (by rw [pow_succ] at ha; omega)
    have : (dp (a / 2) : ℝ) ≤ 4 * 9 ^ t := by exact_mod_cast this
    rw [pow_succ]; linarith
  have G12 : 9 * (g 1 + g 2) ≤ 9 ^ s * (9 * fp (b - 1) + 4 * fp ((b - 1) / 2)) := by
    have e1 : g 1 ≤ 9 ^ s * fp (b-1) := by
      simp only [hg, Nat.div_one]; exact mul_le_mul_of_nonneg_right u1 (fp_nonneg _)
    have e2 : (9 * (dp (a / 2) : ℝ)) * fp ((b-1)/2) ≤ (4 * 9 ^ s) * fp ((b-1)/2) :=
      mul_le_mul_of_nonneg_right u2 (fp_nonneg _)
    have e3 : 9 * g 2 = (9 * (dp (a / 2) : ℝ)) * fp ((b-1)/2) := by simp only [hg]; ring
    rw [mul_add, e3]; linarith
  rw [eS]
  by_cases h5 : b % 5 = 0
  · -- 5 divides b
    have tl := Tl (10 ^ s) b hA hb
    have tl2 := rpow_al_le (le_refl (10 ^ s))
    have e0 : ∑ q ∈ D.filter (1000 ≤ ·), (dp (10 ^ s / q - 1) : ℝ) * fp (b / q - 1) = ∑ q ∈ D.filter (1000 ≤ ·), g q := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hq := (Finset.mem_filter.mp hq).1
      rw [div_pred hA (dA q hq), div_pred hb (db q hq)]
    rw [← hD, e0] at tl
    have core : ∀ (Q : Finset ℕ) (h : ℕ → ℕ), D.filter (¬ 1000 ≤ ·) ⊆ Q → (∀ q ∈ Q, 9 * fp ((b-1)/q) ≤ h q) →
        675 * ∑ q ∈ Q, U7 q * h q ≤ 613 * 9 ^ 8 → ∑ q ∈ D.filter (¬ 1000 ≤ ·), g q ≤ 613 / 675 * 9 ^ s := by
      intro Q h hQ hh hsum
      have : ∀ q ∈ Q, 9 ^ 8 * g q ≤ 9 ^ s * ((U7 q * h q : ℕ) : ℝ) := by
        intro q hq
        have k1 : (dp (a / q) : ℝ) * 9 ^ 7 ≤ 9 ^ s * (U7 q : ℝ) := by
          exact_mod_cast nines_U7 (s := s) (q := q) (by omega)
        calc 9 ^ 8 * g q = ((dp (a / q) : ℝ) * 9 ^ 7) * (9 * fp ((b-1)/q)) := by simp only [hg]; ring
          _ ≤ (9 ^ s * (U7 q : ℝ)) * (h q : ℝ) :=
              mul_le_mul k1 (hh q hq) (mul_nonneg (by norm_num) (fp_nonneg _)) (by positivity)
          _ = _ := by push_cast; ring
      have k2 := Finset.sum_le_sum this
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at k2
      have k3 : (675:ℝ) * ((∑ q ∈ Q, U7 q * h q : ℕ) : ℝ) ≤ 613 * 9 ^ 8 := by exact_mod_cast hsum
      have k4 := mul_le_mul_of_nonneg_left k3 P9.le
      have k5 := Finset.sum_le_sum_of_subset_of_nonneg hQ (fun q _ _ => g0 q)
      nlinarith
    have small : ∀ q ∈ D.filter (¬ 1000 ≤ ·), q ∣ b ∧ q ∈ (Finset.Icc 1 999).filter (· ∣ 1000000000) := by
      intro q hq
      obtain ⟨hq, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨i, j, -, -, e⟩ := form q hq
      have qpos := Nat.pos_of_mem_divisors hq
      refine ⟨db q hq, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨qpos, by omega⟩, ?_⟩⟩
      have hi : i ≤ 9 := by
        by_contra hh
        have h1 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ i ≤ q := by rw [e]; exact Nat.le_mul_of_pos_right _ (by positivity)
        omega
      have hj : j ≤ 9 := by
        by_contra hh
        have h1 : 5 ^ 10 ≤ 5 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 5 ^ j ≤ q := by rw [e]; exact Nat.le_mul_of_pos_left _ (by positivity)
        omega
      rw [e, show 1000000000 = 2 ^ 9 * 5 ^ 9 by norm_num]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ hi) (Nat.pow_dvd_pow _ hj)
    have R : ∑ q ∈ D.filter (¬ 1000 ≤ ·), g q ≤ 613 / 675 * 9 ^ s := by
      have n9 : ∀ m : ℕ, 9 * fp m ≤ ((9:ℕ):ℝ) := fun m => by have := fp_le_one m; push_cast; linarith
      have dg : ∀ m w : ℕ, 9 - m % 10 ≤ w → 9 * fp m ≤ (w : ℝ) := by
        intro m w h
        have k0 : (9:ℝ) ≤ ((w + m % 10 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ w + m % 10)
        push_cast at k0
        have k1 := fp_le_one (m / 10)
        have k2 := fp_nonneg (m / 10)
        have k3 := dig_le m
        rw [fp_rec m]
        have : (9 - ((m % 10 : ℕ) : ℝ)) * fp (m / 10) ≤ 9 - ((m % 10 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left k1 (by linarith : (0:ℝ) ≤ 9 - ((m % 10 : ℕ) : ℝ))
          linarith
        push_cast at this ⊢
        linarith
      by_cases hodd : b % 2 = 0
      · refine core ((Finset.Icc 1 999).filter (· ∣ 1000000000)) (fun q => if q = 1 then 0 else if q = 2 then 5 else 9)
          (fun q hq => (small q hq).2) ?_ (by decide +kernel)
        intro q _
        split_ifs with i1 i2
        · rw [i1, Nat.div_one]; exact dg _ _ (by omega)
        · rw [i2]; exact dg _ _ (by omega)
        · exact n9 _
      · refine core (((Finset.Icc 1 999).filter (· ∣ 1000000000)).filter (· % 2 = 1)) (fun q => if q = 1 then 5 else 9)
          ?_ ?_ (by decide +kernel)
        · intro q hq
          refine Finset.mem_filter.mpr ⟨(small q hq).2, ?_⟩
          by_contra hh
          have : 2 ∣ b := (Nat.dvd_of_mod_eq_zero (by omega : q % 2 = 0)).trans (small q hq).1
          omega
        · intro q _
          split_ifs with i1
          · rw [i1, Nat.div_one]; exact dg _ _ (by omega)
          · exact n9 _
    rw [← Finset.sum_filter_add_sum_filter_not D (1000 ≤ ·)]
    linarith
  · -- only powers of two
    have form2 : ∀ q ∈ D, ∃ i, i ≤ s ∧ q = 2 ^ i := by
      intro q hq
      obtain ⟨i, j, hi, -, e⟩ := form q hq
      rcases Nat.eq_zero_or_pos j with h | h
      · exact ⟨i, hi, by rw [e, h]; simp⟩
      · exfalso
        have : 5 ∣ q := by rw [e]; exact (dvd_pow_self 5 h.ne').mul_left _
        have := this.trans (db q hq)
        omega
    have sub12 : b % 4 ≠ 0 → ∑ q ∈ D, g q ≤ g 1 + (if b % 2 = 0 then g 2 else 0) := by
      intro hb4
      have hsub : D ⊆ {1} ∪ (if b % 2 = 0 then {2} else ∅) := by
        intro q hq
        obtain ⟨i, -, e⟩ := form2 q hq
        have hqb := db q hq
        match i, e with
        | 0, e => simp [e]
        | 1, e => have h2b : 2 ∣ b := by rw [e] at hqb; simpa using hqb
                  rw [if_pos (by omega)]; simp [e]
        | (i+2), e =>
          exfalso
          have : 4 ∣ q := by rw [e, pow_add]; exact Dvd.intro_left _ rfl
          have := this.trans hqb
          omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => g0 q)).trans ?_
      split_ifs <;> simp
    have t1 : g 1 ≤ 9 ^ s := (gle 1).trans (by rw [Nat.div_one]; exact u1)
    by_cases hb4 : b % 4 = 0
    · have F := four_case hb4 h5 h4
      have hsub : D ⊆ (range (12 + (s - 11))).image (2 ^ ·) := by
        intro q hq
        obtain ⟨i, hi, e⟩ := form2 q hq
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), e.symm⟩
      have S1 : ∑ q ∈ D, g q ≤ ∑ i ∈ range (12 + (s - 11)), g (2 ^ i) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => g0 q)).trans (le_of_eq ?_)
        rw [Finset.sum_image]
        intro x _ y _ h
        exact Nat.pow_right_injective (le_refl 2) h
      rw [Finset.sum_range_add] at S1
      have S2 : ∑ j ∈ range (s - 11), g (2 ^ (12 + j)) ≤ 9 ^ s * (1 / 162) := by
        calc _ ≤ ∑ j ∈ range (s - 11), 9 ^ s * ((1/9) ^ 3 * (1/9:ℝ) ^ (j / 4)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj := Finset.mem_range.mp hj
              refine (gle _).trans ((nines_div (by omega)).trans (le_of_eq ?_))
              rw [show (12 + j) / 4 = 3 + j / 4 by omega, pow_add]
          _ = 9 ^ s * ((1/9) ^ 3 * ∑ j ∈ range (s - 11), (1/9:ℝ) ^ (j / 4)) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ _ := by
              have := geo4 (s - 11)
              refine mul_le_mul_of_nonneg_left ?_ P9.le
              linarith
      have S3 : ∑ i ∈ range 10, g (2 ^ (2 + i)) ≤ 9 ^ s * (12 / 100) := by
        have : ∀ i ∈ range 10, 9 ^ 7 * g (2 ^ (2 + i)) ≤ 9 ^ s * (U7 (2 ^ (2 + i)) : ℝ) := by
          intro i _
          have k1 : (dp (a / 2 ^ (2+i)) : ℝ) * 9 ^ 7 ≤ 9 ^ s * (U7 (2 ^ (2+i)) : ℝ) := by
            exact_mod_cast nines_U7 (s := s) (q := 2 ^ (2+i)) (by omega)
          have := gle (2 ^ (2 + i))
          linarith
        have k2 := Finset.sum_le_sum this
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at k2
        have k3 : 100 * ∑ i ∈ range 10, U7 (2 ^ (2 + i)) ≤ 12 * 9 ^ 7 := by decide +kernel
        have k4 : (100:ℝ) * ((∑ i ∈ range 10, U7 (2 ^ (2 + i)) : ℕ) : ℝ) ≤ 12 * 9 ^ 7 := by exact_mod_cast k3
        have k5 := mul_le_mul_of_nonneg_left k4 P9.le
        nlinarith
      have S4 : ∑ i ∈ range 12, g (2 ^ i) = g 1 + g 2 + ∑ i ∈ range 10, g (2 ^ (2 + i)) := by
        rw [show 12 = 2 + 10 by norm_num, Finset.sum_range_add]
        simp [sum_range_succ]
      have F' := mul_le_mul_of_nonneg_left F P9.le
      rw [S4] at S1
      nlinarith
    · have S := sub12 hb4
      by_cases hb2 : b % 2 = 0
      · rw [if_pos hb2] at S
        have F' := mul_le_mul_of_nonneg_left (two_case (by omega) h5 h2) P9.le
        nlinarith
      · rw [if_neg hb2, add_zero] at S
        nlinarith

/-! ### The six cases -/
def C2 : Cs := ⟨[3,6,7,9], [11,13,14,17,18,19], [1,2,3,6,7,9,11,13,14,17,18,19],
  Nat.pow 4722366482869645213696 4, Nat.pow 4722366482869645213696 6, Nat.pow 4722366482869645213696 12,
  Nat.pow 4722366482869645213696 597, 8, 9⟩
def C4 : Cs := ⟨[3,4,6,7,8,9], [11,12,13,14,16,17,18,19], [1,2,3,4,6,7,8,9,11,12,13,14,16,17,18,19],
  Nat.pow 4722366482869645213696 6, Nat.pow 4722366482869645213696 8, Nat.pow 4722366482869645213696 16,
  Nat.pow 4722366482869645213696 797, 6, 8⟩
def C12 : Cs := ⟨[3,4,6,7,8,9], [11,12,13,14,16,17,18,19], [1,2,3,4,6,7,8,9,11,12,13,14,16,17,18,19],
  Nat.pow 4722366482869645213696 6, Nat.pow 4722366482869645213696 8, Nat.pow 4722366482869645213696 16,
  Nat.pow 4722366482869645213696 797, 8, 4⟩
def C1 : Cs := ⟨[3,7,9], [11,13,17,19], [1,3,7,9,11,13,17,19],
  Nat.pow 4722366482869645213696 3, Nat.pow 4722366482869645213696 4, Nat.pow 4722366482869645213696 8,
  Nat.pow 4722366482869645213696 398, 9, 0⟩
def C5 : Cs := ⟨[3,5,7,9], [11,13,15,17,19], [1,3,5,7,9,11,13,15,17,19],
  Nat.pow 4722366482869645213696 4, Nat.pow 4722366482869645213696 5, Nat.pow 4722366482869645213696 10,
  Nat.pow 4722366482869645213696 498, 5, 0⟩
def C10 : Cs := ⟨[3,4,5,6,7,8,9], [10,11,12,13,14,15,16,17,18,19],
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  Nat.pow 4722366482869645213696 7, Nat.pow 4722366482869645213696 10, Nat.pow 4722366482869645213696 20,
  Nat.pow 4722366482869645213696 996, 0, 5⟩
lemma ql_length (C : Cs) : (ql C).length = C.r9.length + (C.r19.length + (4 * C.rs.length + 45 * C.rs.length)) := by
  simp only [ql, List.length_append, blk_length]
lemma good_of {C : Cs} (N : ℕ) (hN : C.r9.length + (C.r19.length + (4 * C.rs.length + 45 * C.rs.length)) = N + 1)
    (hN2 : N < 1000) (h9 : ∀ r ∈ C.r9, 3 ≤ r ∧ r < 10) (h19 : ∀ r ∈ C.r19, 10 ≤ r ∧ r < 20)
    (hs : ∀ r ∈ C.rs, r < 20) (W9 : C.W9 = Nat.pow BB C.r9.length) (W19 : C.W19 = Nat.pow BB C.r19.length)
    (W : C.W = Nat.pow BB C.rs.length) (hB : C.BN = Nat.pow 4722366482869645213696 N) : Good C where
  h9 := h9
  h19 := h19
  hs := hs
  W9 := W9
  W19 := W19
  W := W
  len := by rw [ql_length, hN]; omega
  BN := by rw [ql_length, hN, Nat.add_sub_cancel]; exact hB
  pos := by rw [ql_length, hN]; omega
lemma G2 : Good C2 := good_of 597 (by simp [C2]) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by simp only [C2])
lemma G4 : Good C4 := good_of 797 (by simp [C4]) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by simp only [C4])
lemma G12 : Good C12 := good_of 797 (by simp [C12]) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by simp only [C12])
lemma G1 : Good C1 := good_of 398 (by simp [C1]) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by simp only [C1])
lemma G5 : Good C5 := good_of 498 (by simp [C5]) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by simp only [C5])
lemma G10 : Good C10 := good_of 996 (by simp [C10]) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by simp only [C10])
lemma mem_ql {C : Cs} (h9 : ∀ r ∈ C.rs, 3 ≤ r → r < 10 → r ∈ C.r9) (h19 : ∀ r ∈ C.rs, 10 ≤ r → r ∈ C.r19)
    {q : ℕ} (hq3 : 3 ≤ q) (hq : q < 1000) (hr : q % 20 ∈ C.rs) : q ∈ ql C := by
  simp only [ql, List.mem_append]
  have blkm : ∀ i0 n, i0 ≤ q / 20 → q / 20 < i0 + n → q ∈ blk C.rs i0 n := by
    intro i0 n h1 h2
    simp only [blk, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨q / 20 - i0, by omega, q % 20, hr, by omega⟩
  rcases Nat.lt_or_ge q 20 with h | h
  · rw [Nat.mod_eq_of_lt h] at hr
    rcases Nat.lt_or_ge q 10 with h' | h'
    · exact Or.inl (h9 q hr hq3 h')
    · exact Or.inr (Or.inl (h19 q hr h'))
  · rcases Nat.lt_or_ge q 100 with h' | h'
    · exact Or.inr (Or.inr (Or.inl (blkm 1 4 (by omega) (by omega))))
    · exact Or.inr (Or.inr (Or.inr (blkm 5 45 (by omega) (by omega))))

/-- everything the kernel has to check -/
structure Tables : Prop where
  small : ∀ b, 1 ≤ b → b ≤ 10000 → b ≠ 2 → b ≠ 12 → b ≠ 24 → ∃ r, exOK b r = true
  t2 : ∀ X, 1 ≤ X → X < 10 → ∀ Y, 1 ≤ Y → Y < 10 → go C2 12 1 X 1 Y = true
  t4 : ∀ X, 1 ≤ X → X < 10 → ∀ Y, 1 ≤ Y → Y < 10 → go C4 12 1 X 1 Y = true
  t12 : ∀ X, 1 ≤ X → X < 10 → ∀ Y, 1 ≤ Y → Y < 10 → go C12 12 1 X 1 Y = true
  t1 : ∀ X, 1 ≤ X → X < 10 → ∀ Y, 1 ≤ Y → Y < 10 → go C1 12 1 X 1 Y = true
  t5 : ∀ X, 1 ≤ X → X < 10 → ∀ Y, 1 ≤ Y → Y < 10 → go C5 12 1 X 1 Y = true
  t10 : ∀ X, 1 ≤ X → X < 10 → ∀ Y, 1 ≤ Y → Y < 10 → go C10 12 1 X 1 Y = true

lemma fp_num (n : ℕ) (h : n < 10 ^ 2) (v : ℕ) (hv : gdF 2 n ≤ v) : 81 * fp n ≤ v := by
  have := gdF_eq 2 n h
  have h2 : (gdF 2 n : ℝ) ≤ v := by exact_mod_cast hv
  rw [this] at h2; norm_num at h2 ⊢; exact h2
lemma few {A b s : ℕ} (h : b = 2 ∨ b = 12 ∨ b = 24) (hs : 16 ≤ s) (hA : 10 ^ (s-1) < A) (hAs : A < 10 ^ s) :
    Sc A b ≤ 93 / 81 * 9 ^ s := by
  have H : ∀ b ∈ [2, 12, 24], 0 < b ∧ 2 ∣ b ∧ b < 100 ∧
      (∀ X ∈ Finset.Icc 1 8, ∑ q ∈ b.divisors, entU X q * gdF 2 (b / q - 1) ≤ 93 * 9 ^ 4) ∧
      (5832 * gdF 2 (b / 1 - 1) + 1296 * gdF 2 (b / 2 - 1) +
        ∑ q ∈ b.divisors.filter (3 ≤ ·), entU 9 q * gdF 2 (b / q - 1) ≤ 93 * 9 ^ 4) ∧
      (5103 * gdF 2 (b / 1 - 1) + 2592 * gdF 2 (b / 2 - 1) +
        ∑ q ∈ b.divisors.filter (3 ≤ ·), entU 9 q * gdF 2 (b / q - 1) ≤ 93 * 9 ^ 4) := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H b (by rcases h with h | h | h <;> simp [h])
  refine few_b (fun q => gdF 2 (b / q - 1)) h1 h2 (by omega) ?_ h4 h5 h6 hs hA hAs
  intro q _
  exact fp_num _ (by have := Nat.div_le_self b q; omega) _ le_rfl

lemma core (Tl : Tail) (TT : Tables) {A b s : ℕ} (hs : 16 ≤ s) (hA : 10 ^ (s-1) < A) (hAs : A ≤ 10 ^ s)
    (hb : 0 < b) (hex : A = 10 ^ s → b ≠ 2 ∧ b ≠ 4) : Sc A b ≤ 93 / 81 * 9 ^ s := by
  rcases Nat.lt_or_ge A (10 ^ s) with hlt | hge
  · have hA0 : 0 < A := lt_of_le_of_lt (Nat.zero_le _) hA
    rcases Nat.lt_or_ge 10000 b with hb4 | hb4
    · have hb4 : 10 ^ 4 < b := by norm_num; exact hb4
      have r5 : ∀ {q : ℕ}, b % 5 ≠ 0 → q ∣ b → q % 5 ≠ 0 := by
        intro q h hq h'
        have := (Nat.dvd_of_mod_eq_zero h').trans hq
        omega
      have r4 : ∀ {q : ℕ}, b % 4 ≠ 0 → q ∣ b → q % 4 ≠ 0 := by
        intro q h hq h'
        have := (Nat.dvd_of_mod_eq_zero h').trans hq
        omega
      have r2 : ∀ {q : ℕ}, b % 2 ≠ 0 → q ∣ b → q % 2 ≠ 0 := by
        intro q h hq h'
        have := (Nat.dvd_of_mod_eq_zero h').trans hq
        omega
      by_cases h5 : b % 5 = 0
      · by_cases h2 : b % 2 = 0
        · refine big_b G10 TT.t10 Tl hA hlt hs hb4 ?_ (by omega) (fun _ => ?_)
          · intro q _ _ q3 q4
            refine mem_ql (by decide) (by decide) q3 q4 ?_
            have : ∀ r < 20, r ∈ C10.rs := by decide
            exact this _ (by omega)
          · show 9 - (b - 1) / 2 % 10 ≤ 5
            omega
        · refine big_b G5 TT.t5 Tl hA hlt hs hb4 ?_ ?_ (fun h => by omega)
          · intro q _ q2 q3 q4
            refine mem_ql (by decide) (by decide) q3 q4 ?_
            have : ∀ r < 20, r % 2 ≠ 0 → r ∈ C5.rs := by decide
            have h' := r2 h2 q2
            exact this _ (by omega) (by omega)
          · show 9 - (b - 1) % 10 ≤ 5
            omega
      · by_cases h2 : b % 2 = 0
        · by_cases h4 : b % 4 = 0
          · by_cases h12 : b % 20 = 12
            · refine big_b G12 TT.t12 Tl hA hlt hs hb4 ?_ ?_ (fun _ => ?_)
              · intro q _ q2 q3 q4
                refine mem_ql (by decide) (by decide) q3 q4 ?_
                have : ∀ r < 20, r % 5 ≠ 0 → r ∈ C12.rs := by decide
                have h' := r5 h5 q2
                exact this _ (by omega) (by omega)
              · show 9 - (b - 1) % 10 ≤ 8
                omega
              · show 9 - (b - 1) / 2 % 10 ≤ 4
                omega
            · refine big_b G4 TT.t4 Tl hA hlt hs hb4 ?_ ?_ (fun _ => ?_)
              · intro q _ q2 q3 q4
                refine mem_ql (by decide) (by decide) q3 q4 ?_
                have : ∀ r < 20, r % 5 ≠ 0 → r ∈ C4.rs := by decide
                have h' := r5 h5 q2
                exact this _ (by omega) (by omega)
              · show 9 - (b - 1) % 10 ≤ 6
                omega
              · show 9 - (b - 1) / 2 % 10 ≤ 8
                omega
          · refine big_b G2 TT.t2 Tl hA hlt hs hb4 ?_ ?_ (fun _ => ?_)
            · intro q _ q2 q3 q4
              refine mem_ql (by decide) (by decide) q3 q4 ?_
              have : ∀ r < 20, r % 5 ≠ 0 → r % 4 ≠ 0 → r ∈ C2.rs := by decide
              have h' := r5 h5 q2
              have h'' := r4 h4 q2
              exact this _ (by omega) (by omega) (by omega)
            · show 9 - (b - 1) % 10 ≤ 8
              omega
            · show 9 - (b - 1) / 2 % 10 ≤ 9
              omega
        · refine big_b G1 TT.t1 Tl hA hlt hs hb4 ?_ ?_ (fun h => by omega)
          · intro q _ q2 q3 q4
            refine mem_ql (by decide) (by decide) q3 q4 ?_
            have : ∀ r < 20, r % 5 ≠ 0 → r % 2 ≠ 0 → r ∈ C1.rs := by decide
            have h' := r5 h5 q2
            have h'' := r2 h2 q2
            exact this _ (by omega) (by omega) (by omega)
          · show 9 - (b - 1) % 10 ≤ 9
            omega
    · by_cases h3 : b = 2 ∨ b = 12 ∨ b = 24
      · exact few h3 hs hA hlt
      · obtain ⟨r, hr⟩ := TT.small b hb hb4 (by omega) (by omega) (by omega)
        exact Sc_le_full hA0 hb (ex_sound hr hb (by omega) (by omega))
  · have e : A = 10 ^ s := le_antisymm hAs hge
    rw [e]
    exact pow_case Tl hs hb (hex e).1 (hex e).2

lemma two_four {A b s : ℕ} (hA : 0 < A) (hAs : A ≤ 10 ^ s) (hb : b = 2 ∨ b = 4) : Sc A b ≤ 3 * 9 ^ s := by
  have hb0 : b ≠ 0 := by omega
  have c : b.divisors.card ≤ 3 := by rcases hb with h | h <;> rw [h] <;> decide
  unfold Sc
  have sub : (A.gcd b).divisors ⊆ b.divisors := Nat.divisors_subset_of_dvd hb0 (Nat.gcd_dvd_right _ _)
  have : ∀ q ∈ (A.gcd b).divisors, (dp (A / q - 1) : ℝ) * fp (b / q - 1) ≤ 9 ^ s := by
    intro q hq
    have h1 : A / q - 1 < 10 ^ s := by have := Nat.div_le_self A q; omega
    have h2 : (dp (A / q - 1) : ℝ) ≤ 9 ^ s := by exact_mod_cast dp_lt_pow h1
    have := mul_le_mul h2 (fp_le_one (b / q - 1)) (fp_nonneg _) (by positivity)
    simpa using this
  have h3 := Finset.sum_le_card_nsmul _ _ _ this
  refine h3.trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Finset.card_le_card sub).trans c

theorem score_le (Tl : Tail) (TT : Tables) (s A b : ℕ) (hA : 0 < A) (hb : 0 < b) (hAs : A ≤ 10 ^ s)
    (hex : A = 10 ^ s → b ≠ 2 ∧ b ≠ 4) : Sc A b ≤ 93 / 81 * 9 ^ s := by
  have sc := Sc_scale 16 (A := A) (b := b) hA
  set A' := 10 ^ 16 * A with hA'
  set t := Nat.clog 10 A' with ht
  have a1 : 10 ^ 16 ≤ A' := Nat.le_mul_of_pos_right _ hA
  have t1 : A' ≤ 10 ^ t := Nat.le_pow_clog (by norm_num) _
  have t2 : 10 ^ (t - 1) < A' := Nat.pow_pred_clog_lt_self (by norm_num) (lt_of_lt_of_le (by norm_num) a1)
  have t3 : 16 ≤ t := (Nat.pow_le_pow_iff_right (by norm_num)).mp (a1.trans t1)
  have t4 : t ≤ s + 16 := by
    apply Nat.clog_le_of_le_pow
    calc A' ≤ 10 ^ 16 * 10 ^ s := Nat.mul_le_mul_left _ hAs
      _ = _ := by rw [← pow_add, add_comm]
  have P : (9:ℝ) ^ t ≤ 9 ^ (s + 16) := pow_le_pow_right₀ (by norm_num) t4
  have R : Sc A' b ≤ 93 / 81 * 9 ^ (s + 16) := by
    by_cases h : A' = 10 ^ t → b ≠ 2 ∧ b ≠ 4
    · have := core Tl TT t3 t2 t1 hb h
      linarith
    · rw [Classical.not_imp] at h
      have h24 : b = 2 ∨ b = 4 := by
        by_contra hc
        exact h.2 ⟨fun e => hc (Or.inl e), fun e => hc (Or.inr e)⟩
      have hne : t ≠ s + 16 := by
        intro e
        apply h.2
        apply hex
        have h1 := h.1
        rw [e, hA', pow_add, mul_comm] at h1
        exact Nat.eq_of_mul_eq_mul_right (by positivity) h1
      have h6 := two_four (A := A') (by positivity) t1 h24
      have h7 : (9:ℝ) ^ t * 9 ≤ 9 ^ (s + 16) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have : (0:ℝ) < 9 ^ t := by positivity
      linarith
  have e : (9:ℝ) ^ (s + 16) = 9 ^ 16 * 9 ^ s := by rw [pow_add, mul_comm]
  rw [e] at R
  have h8 : (9:ℝ) ^ 16 * Sc A b ≤ 9 ^ 16 * (93 / 81 * 9 ^ s) := by linarith
  exact le_of_mul_le_mul_left h8 (by positivity)

/-! ### The finite tables, checked by the kernel -/
def rows (C : Cs) (X0 n Y0 m : ℕ) : Bool :=
  Nat.rec true (fun i t => bif row C (Nat.add X0 i) Y0 m then t else false) n
lemma rows_spec {C : Cs} {X0 n Y0 m : ℕ} (h : rows C X0 n Y0 m = true) :
    ∀ X, X0 ≤ X → X < X0 + n → ∀ Y, Y0 ≤ Y → Y < Y0 + m → go C 12 1 X 1 Y = true := by
  induction n with
  | zero => intro X h1 h2; omega
  | succ n ih =>
    have e : rows C X0 (n+1) Y0 m = bif row C (X0 + n) Y0 m then rows C X0 n Y0 m else false := rfl
    rw [e] at h
    intro X h1 h2
    cases hg : row C (X0 + n) Y0 m with
    | false => rw [hg] at h; simp at h
    | true =>
      rw [hg] at h
      rcases Nat.lt_or_ge X (X0 + n) with h3 | h3
      · exact ih h X h1 h3
      · rw [show X = X0 + n by omega]; exact row_spec hg
def smB (r lo n : ℕ) : Bool := Nat.rec true (fun i t =>
  bif (bif exOK (Nat.add lo i) r then true else bif Nat.beq (Nat.add lo i) 2 then true
    else bif Nat.beq (Nat.add lo i) 12 then true else Nat.beq (Nat.add lo i) 24) then t else false) n
lemma smB_spec {r lo n : ℕ} (h : smB r lo n = true) :
    ∀ b, lo ≤ b → b < lo + n → b ≠ 2 → b ≠ 12 → b ≠ 24 → ∃ r, exOK b r = true := by
  induction n with
  | zero => intro b h1 h2; omega
  | succ n ih =>
    have e : smB r lo (n+1) = bif (bif exOK (lo + n) r then true else bif Nat.beq (lo + n) 2 then true
      else bif Nat.beq (lo + n) 12 then true else Nat.beq (lo + n) 24) then smB r lo n else false := rfl
    rw [e] at h
    intro b h1 h2 n1 n2 n3
    rcases Nat.lt_or_ge b (lo + n) with h3 | h3
    · refine ih ?_ b h1 h3 n1 n2 n3
      revert h
      cases (bif exOK (lo + n) r then true else bif Nat.beq (lo + n) 2 then true
        else bif Nat.beq (lo + n) 12 then true else Nat.beq (lo + n) 24) <;> simp
    · have e2 : lo + n = b := by omega
      rw [e2] at h
      refine ⟨r, ?_⟩
      have c1 : Nat.beq b 2 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact n1
      have c2 : Nat.beq b 12 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact n2
      have c3 : Nat.beq b 24 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact n3
      rw [c1, c2, c3] at h
      cases hx : exOK b r with
      | true => rfl
      | false => rw [hx] at h; simp at h
set_option maxHeartbeats 0 in
def ks0 : PLift (smB 32 1 1000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ks1 : PLift (smB 50 1001 1500 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ks2 : PLift (smB 70 2501 2500 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ks3 : PLift (smB 86 5001 2500 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ks4 : PLift (smB 100 7501 2500 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k2_0 : PLift (rows C2 1 7 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k2_1 : PLift (rows C2 8 1 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k2_2 : PLift (rows C2 9 1 1 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k2_3 : PLift (rows C2 9 1 3 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k4_0 : PLift (rows C4 1 6 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k4_1 : PLift (rows C4 7 1 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k4_2 : PLift (rows C4 8 1 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k4_3 : PLift (rows C4 9 1 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k12_0 : PLift (rows C12 1 6 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k12_1 : PLift (rows C12 7 1 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k12_2 : PLift (rows C12 8 1 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k12_3 : PLift (rows C12 8 1 2 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k12_4 : PLift (rows C12 9 1 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k1_0 : PLift (rows C1 1 9 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k5_0 : PLift (rows C5 1 9 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k10_0 : PLift (rows C10 1 7 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k10_1 : PLift (rows C10 8 1 1 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def k10_2 : PLift (rows C10 9 1 1 9 = true) := ⟨by decide +kernel⟩
theorem tables : Tables where
  small := by
    intro b b1 b2 n1 n2 n3
    by_cases h0 : b < 1001
    · exact smB_spec ks0.down b (by omega) (by omega) n1 n2 n3
    by_cases h90 : b < 2501
    · exact smB_spec ks1.down b (by omega) (by omega) n1 n2 n3
    by_cases h181 : b < 5001
    · exact smB_spec ks2.down b (by omega) (by omega) n1 n2 n3
    by_cases h273 : b < 7501
    · exact smB_spec ks3.down b (by omega) (by omega) n1 n2 n3
    exact smB_spec ks4.down b (by omega) (by omega) n1 n2 n3
  t2 := by
    intro X x1 x2 Y y1 y2
    by_cases h0 : X < 8 ∧ Y < 10
    · exact rows_spec k2_0.down X (by omega) (by omega) Y (by omega) (by omega)
    by_cases h113 : X < 9 ∧ Y < 10
    · exact rows_spec k2_1.down X (by omega) (by omega) Y (by omega) (by omega)
    by_cases h228 : X < 10 ∧ Y < 3
    · exact rows_spec k2_2.down X (by omega) (by omega) Y (by omega) (by omega)
    exact rows_spec k2_3.down X (by omega) (by omega) Y (by omega) (by omega)
  t4 := by
    intro X x1 x2 Y y1 y2
    by_cases h0 : X < 7 ∧ Y < 10
    · exact rows_spec k4_0.down X (by omega) (by omega) Y (by omega) (by omega)
    by_cases h113 : X < 8 ∧ Y < 10
    · exact rows_spec k4_1.down X (by omega) (by omega) Y (by omega) (by omega)
    by_cases h228 : X < 9 ∧ Y < 10
    · exact rows_spec k4_2.down X (by omega) (by omega) Y (by omega) (by omega)
    exact rows_spec k4_3.down X (by omega) (by omega) Y (by omega) (by omega)
  t12 := by
    intro X x1 x2 Y y1 y2
    by_cases h0 : X < 7 ∧ Y < 10
    · exact rows_spec k12_0.down X (by omega) (by omega) Y (by omega) (by omega)
    by_cases h114 : X < 8 ∧ Y < 10
    · exact rows_spec k12_1.down X (by omega) (by omega) Y (by omega) (by omega)
    by_cases h230 : X < 9 ∧ Y < 2
    · exact rows_spec k12_2.down X (by omega) (by omega) Y (by omega) (by omega)
    by_cases h345 : X < 9 ∧ Y < 10
    · exact rows_spec k12_3.down X (by omega) (by omega) Y (by omega) (by omega)
    exact rows_spec k12_4.down X (by omega) (by omega) Y (by omega) (by omega)
  t1 := by
    intro X x1 x2 Y y1 y2
    exact rows_spec k1_0.down X (by omega) (by omega) Y (by omega) (by omega)
  t5 := by
    intro X x1 x2 Y y1 y2
    exact rows_spec k5_0.down X (by omega) (by omega) Y (by omega) (by omega)
  t10 := by
    intro X x1 x2 Y y1 y2
    by_cases h0 : X < 8 ∧ Y < 10
    · exact rows_spec k10_0.down X (by omega) (by omega) Y (by omega) (by omega)
    by_cases h114 : X < 9 ∧ Y < 10
    · exact rows_spec k10_1.down X (by omega) (by omega) Y (by omega) (by omega)
    exact rows_spec k10_2.down X (by omega) (by omega) Y (by omega) (by omega)

end A093811.Gap

open A093811.Gap in
theorem OMA.solution : OMA.R_oeis_a093811_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a093811_R1_H2_R1.H2
  intro S s A b hA hb hAs hex
  have h := score_le tail_bound tables s A b hA hb hAs hex
  have hpos : (0:ℝ) < (A:ℝ) ^ Real.logb 10 9 := Real.rpow_pos_of_pos (by exact_mod_cast hA) _
  have e : (A:ℝ) ^ Real.logb 10 9 * S A b = Sc A b := by
    simp only [S, Sc, dp, fp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    field_simp
  rw [e]; exact h
