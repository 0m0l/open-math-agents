import OMAReductions.R_mo_99300_R1_H2_R1

-- Step mo-99300.R1.H2.R1.H1: hypothesis H1 of reduction mo-99300.R1.H2.R1
-- Credit: @Stewasev

namespace OMA.P_mo_99300_R1_H2_R1_H1

private lemma machin_formula :
    Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h3 : Real.arctan (120 / 119) + Real.arctan (-(1 / 239)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  rw [Real.arctan_neg, Real.arctan_one] at h3
  linarith

private noncomputable def arctanPoly (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private lemma hasDerivAt_arctanPoly (N : ℕ) (x : ℝ) :
    HasDerivAt (arctanPoly N) (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k)) x := by
  unfold arctanPoly
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        ((-1 : ℝ) ^ k * x ^ (2 * k)) x := by
    intro k _
    have hp := hasDerivAt_pow (2 * k + 1) x
    have h1 := (hp.const_mul ((-1 : ℝ) ^ k)).div_const (2 * k + 1 : ℝ)
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    refine h1.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ k), mul_assoc, mul_div_cancel_left₀ _ hne]
  exact HasDerivAt.fun_sum hterm

private lemma geom_sum_alt (N : ℕ) (x : ℝ) :
    (1 + x ^ 2) * (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k)) =
      1 - (-1 : ℝ) ^ N * x ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma hasDerivAt_arctan_sub_poly (N : ℕ) (x : ℝ) :
    HasDerivAt (fun t => Real.arctan t - arctanPoly N t)
      ((-1 : ℝ) ^ N * x ^ (2 * N) / (1 + x ^ 2)) x := by
  have h := (Real.hasDerivAt_arctan x).sub (hasDerivAt_arctanPoly N x)
  refine h.congr_deriv ?_
  have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hpos, sub_mul, one_div, inv_mul_cancel₀ hpos, mul_comm _ (1 + x ^ 2), geom_sum_alt]
  ring

private lemma arctanPoly_le_arctan (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctanPoly (2 * n) x ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t => Real.arctan t - arctanPoly (2 * n) t
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hasDerivAt_arctan_sub_poly (2 * n) t).differentiableAt
    · intro t
      rw [(hasDerivAt_arctan_sub_poly (2 * n) t).deriv]
      have h1 : (-1 : ℝ) ^ (2 * n) = 1 := by simp [pow_mul]
      rw [h1, one_mul]
      exact div_nonneg (Even.pow_nonneg (even_two_mul _) t) (by positivity)
  have h0 : f 0 = 0 := by simp [f, arctanPoly]
  have hle := hmono hx
  rw [h0] at hle
  linarith

private lemma arctan_le_arctanPoly (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ arctanPoly (2 * n + 1) x := by
  let f : ℝ → ℝ := fun t => Real.arctan t - arctanPoly (2 * n + 1) t
  have hanti : Antitone f := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hasDerivAt_arctan_sub_poly (2 * n + 1) t).differentiableAt
    · intro t
      rw [(hasDerivAt_arctan_sub_poly (2 * n + 1) t).deriv]
      have h1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [h1, neg_one_mul, neg_div]
      exact neg_nonpos.mpr (div_nonneg (Even.pow_nonneg (even_two_mul _) t) (by positivity))
  have h0 : f 0 = 0 := by simp [f, arctanPoly]
  have hle := hanti hx
  rw [h0] at hle
  linarith

private def fastPowFuel : ℕ → ℕ → ℕ → ℕ
  | 0, m, e => m ^ e
  | d + 1, m, e =>
    if e = 0 then 1
    else
      let half := fastPowFuel d m (e / 2)
      if e % 2 = 0 then half * half else m * (half * half)

private lemma fastPowFuel_eq (d m e : ℕ) : fastPowFuel d m e = m ^ e := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih =>
    simp only [fastPowFuel]
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, ih, ← pow_add]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        congr 1; omega
      · simp only [hev, ↓reduceIte, ← pow_succ']
        congr 1; omega

private def termBounds (B m k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let q := B / ((2 * k + 1) * fastPowFuel 10 m (2 * k + 1))
  if k % 2 = 0 then (q, q + 1, 0, 0) else (0, 0, q, q + 1)

private def add4 (a b : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def arctanBoundsDepth (B m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, k, len => if len = 0 then (0, 0, 0, 0) else termBounds B m k
  | d + 1, k, len =>
    if len = 0 then (0, 0, 0, 0)
    else if len = 1 then termBounds B m k
    else
      let mid := len / 2
      add4 (arctanBoundsDepth B m d k mid) (arctanBoundsDepth B m d (k + mid) (len - mid))

private lemma nat_div_real_bounds (B d : ℕ) (hd : 0 < d) :
    ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) ∧ (B : ℝ) / (d : ℝ) ≤ ((B / d + 1 : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · rw [le_div_iff₀ hdR]
    exact_mod_cast Nat.div_mul_le_self B d
  · rw [div_le_iff₀ hdR]
    have hlt : B < (B / d + 1) * d := by
      have := Nat.div_add_mod B d
      have hm := Nat.mod_lt B hd
      nlinarith
    exact_mod_cast hlt.le

private lemma termBounds_spec (B m k : ℕ) (hm : 0 < m) :
    let res := termBounds B m k
    (res.1 : ℝ) - (res.2.2.2 : ℝ) ≤
      (-1 : ℝ) ^ k * ((B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ∧
    (-1 : ℝ) ^ k * ((B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
      (res.2.1 : ℝ) - (res.2.2.1 : ℝ) := by
  have hdpos : 0 < (2 * k + 1) * m ^ (2 * k + 1) := by positivity
  have hbd := nat_div_real_bounds B ((2 * k + 1) * m ^ (2 * k + 1)) hdpos
  have hterm : (B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * k + 1) / (2 * k + 1 : ℝ) =
      (B : ℝ) / (((2 * k + 1) * m ^ (2 * k + 1) : ℕ) : ℝ) := by
    push_cast
    rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hterm]
  unfold termBounds
  rw [fastPowFuel_eq]
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hsign : (-1 : ℝ) ^ k = 1 := by
      obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
      rw [ht, pow_mul]; norm_num
    rw [hsign, one_mul]
    push_cast at hbd ⊢
    constructor <;> linarith [hbd.1, hbd.2]
  · simp only [hev, ↓reduceIte]
    have hsign : (-1 : ℝ) ^ k = -1 := by
      obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
      rw [ht, pow_succ, pow_mul]; norm_num
    rw [hsign, neg_one_mul]
    push_cast at hbd ⊢
    constructor <;> linarith [hbd.1, hbd.2]

private lemma arctanBoundsDepth_spec (B m : ℕ) (hm : 0 < m) :
    ∀ d k len, len ≤ 2 ^ d →
      let res := arctanBoundsDepth B m d k len
      (res.1 : ℝ) - (res.2.2.2 : ℝ) ≤
        ∑ j ∈ Finset.Ico k (k + len),
          (-1 : ℝ) ^ j * ((B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ∧
      ∑ j ∈ Finset.Ico k (k + len),
          (-1 : ℝ) ^ j * ((B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
        (res.2.1 : ℝ) - (res.2.2.1 : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro k len hlen
    simp only [pow_zero] at hlen
    simp only [arctanBoundsDepth]
    by_cases h0 : len = 0
    · simp [h0]
    · have h1 : len = 1 := by omega
      simp only [h0, ↓reduceIte, h1, Nat.Ico_succ_singleton]
      simpa using termBounds_spec B m k hm
  | succ d ih =>
    intro k len hlen
    simp only [arctanBoundsDepth]
    by_cases h0 : len = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : len = 1
      · simp only [h1, ↓reduceIte, Nat.Ico_succ_singleton]
        simpa using termBounds_spec B m k hm
      · simp only [h1, ↓reduceIte]
        have hmid_le : len / 2 ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hrem_le : len - len / 2 ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have ih1 := ih k (len / 2) hmid_le
        have ih2 := ih (k + len / 2) (len - len / 2) hrem_le
        have hsplit :
            ∑ j ∈ Finset.Ico k (k + len),
                (-1 : ℝ) ^ j * ((B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) =
            ∑ j ∈ Finset.Ico k (k + len / 2),
                (-1 : ℝ) ^ j * ((B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
            ∑ j ∈ Finset.Ico (k + len / 2) (k + len / 2 + (len - len / 2)),
                (-1 : ℝ) ^ j * ((B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
          have heq : k + len / 2 + (len - len / 2) = k + len := by omega
          rw [heq, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
        rw [hsplit]
        simp only [add4]
        push_cast
        constructor <;> linarith [ih1.1, ih1.2, ih2.1, ih2.2]

private lemma arctanBounds_spec (B m N : ℕ) (hm : 0 < m) (hN : N ≤ 512) :
    let res := arctanBoundsDepth B m 9 0 N
    (res.1 : ℝ) - (res.2.2.2 : ℝ) ≤ (B : ℝ) * arctanPoly N (1 / (m : ℝ)) ∧
    (B : ℝ) * arctanPoly N (1 / (m : ℝ)) ≤ (res.2.1 : ℝ) - (res.2.2.1 : ℝ) := by
  have h := arctanBoundsDepth_spec B m hm 9 0 N (by omega)
  simp only [zero_add, Nat.Ico_zero_eq_range] at h
  have heq : (B : ℝ) * arctanPoly N (1 / (m : ℝ)) =
      ∑ j ∈ Finset.range N,
        (-1 : ℝ) ^ j * ((B : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
    unfold arctanPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact h

private def B_scale : ℕ := 10 ^ 200 * 10 ^ 200 * 10 ^ 45

private def p_num : ℕ :=
  1901870728566923076090143944714770339621590768313546337192526115562704339680963564320007808107929370299752345187688835741387003036853361285671158059867702399073227994426905220194699766118756059055619036488502928002591

private def q_den : ℕ :=
  605384255146420326102361023215940531716391478150345020739231253172134740688232476946000058713774549796561447468267746412874022717544100946587144148739626803435133473281606663121381125761746030151344353855924025288111

private def b5_lo : ℕ × ℕ × ℕ × ℕ := arctanBoundsDepth B_scale 5 9 0 314
private def b5_hi : ℕ × ℕ × ℕ × ℕ := arctanBoundsDepth B_scale 5 9 0 315
private def b239_lo : ℕ × ℕ × ℕ × ℕ := arctanBoundsDepth B_scale 239 9 0 94
private def b239_hi : ℕ × ℕ × ℕ × ℕ := arctanBoundsDepth B_scale 239 9 0 95

private lemma lower_check :
    500 * q_den ^ 2 * (16 * b5_lo.2.2.2 + 4 * b239_hi.2.1) + 500 * B_scale * p_num * q_den <
    500 * q_den ^ 2 * (16 * b5_lo.1 + 4 * b239_hi.2.2.1) + B_scale := by
  decide

private lemma upper_check :
    500 * q_den ^ 2 * (16 * b5_hi.2.1 + 4 * b239_lo.2.2.2) <
    500 * q_den ^ 2 * (16 * b5_hi.2.2.1 + 4 * b239_lo.1) + B_scale * (500 * p_num * q_den + 1) := by
  decide

private lemma q_den_pos : 0 < q_den := by decide
private lemma B_scale_pos : 0 < B_scale := by decide

private lemma pi_approx_500 :
    |Real.pi - (p_num : ℝ) / (q_den : ℝ)| < ((1 : ℝ) / 500) / (q_den : ℝ) ^ 2 := by
  have hB : (0 : ℝ) < (B_scale : ℝ) := Nat.cast_pos.mpr B_scale_pos
  have hq : (0 : ℝ) < (q_den : ℝ) := Nat.cast_pos.mpr q_den_pos
  have h5_lo_poly : arctanPoly 314 (1 / 5) ≤ Real.arctan (1 / 5) :=
    arctanPoly_le_arctan 157 (by norm_num)
  have h5_hi_poly : Real.arctan (1 / 5) ≤ arctanPoly 315 (1 / 5) :=
    arctan_le_arctanPoly 157 (by norm_num)
  have h239_lo_poly : arctanPoly 94 (1 / 239) ≤ Real.arctan (1 / 239) :=
    arctanPoly_le_arctan 47 (by norm_num)
  have h239_hi_poly : Real.arctan (1 / 239) ≤ arctanPoly 95 (1 / 239) :=
    arctan_le_arctanPoly 47 (by norm_num)
  have hs5L := (arctanBounds_spec B_scale 5 314 (by norm_num) (by norm_num)).1
  have hs5H := (arctanBounds_spec B_scale 5 315 (by norm_num) (by norm_num)).2
  have hs239L := (arctanBounds_spec B_scale 239 94 (by norm_num) (by norm_num)).1
  have hs239H := (arctanBounds_spec B_scale 239 95 (by norm_num) (by norm_num)).2
  change (b5_lo.1 : ℝ) - (b5_lo.2.2.2 : ℝ) ≤ (B_scale : ℝ) * arctanPoly 314 (1 / 5) at hs5L
  change (B_scale : ℝ) * arctanPoly 315 (1 / 5) ≤ (b5_hi.2.1 : ℝ) - (b5_hi.2.2.1 : ℝ) at hs5H
  change (b239_lo.1 : ℝ) - (b239_lo.2.2.2 : ℝ) ≤ (B_scale : ℝ) * arctanPoly 94 (1 / 239) at hs239L
  change (B_scale : ℝ) * arctanPoly 95 (1 / 239) ≤ (b239_hi.2.1 : ℝ) - (b239_hi.2.2.1 : ℝ) at hs239H
  have hBpi_lo : (16 * (b5_lo.1 : ℝ) + 4 * (b239_hi.2.2.1 : ℝ)) -
      (16 * (b5_lo.2.2.2 : ℝ) + 4 * (b239_hi.2.1 : ℝ)) ≤ (B_scale : ℝ) * Real.pi := by
    rw [machin_formula]
    nlinarith
  have hBpi_hi : (B_scale : ℝ) * Real.pi ≤
      (16 * (b5_hi.2.1 : ℝ) + 4 * (b239_lo.2.2.2 : ℝ)) -
      (16 * (b5_hi.2.2.1 : ℝ) + 4 * (b239_lo.1 : ℝ)) := by
    rw [machin_formula]
    nlinarith
  have hloR : (500 : ℝ) * (q_den : ℝ) ^ 2 * (16 * (b5_lo.2.2.2 : ℝ) + 4 * (b239_hi.2.1 : ℝ)) +
      500 * (B_scale : ℝ) * (p_num : ℝ) * (q_den : ℝ) <
      500 * (q_den : ℝ) ^ 2 * (16 * (b5_lo.1 : ℝ) + 4 * (b239_hi.2.2.1 : ℝ)) + (B_scale : ℝ) := by
    exact_mod_cast lower_check
  have hhiR : (500 : ℝ) * (q_den : ℝ) ^ 2 * (16 * (b5_hi.2.1 : ℝ) + 4 * (b239_lo.2.2.2 : ℝ)) <
      500 * (q_den : ℝ) ^ 2 * (16 * (b5_hi.2.2.1 : ℝ) + 4 * (b239_lo.1 : ℝ)) +
      (B_scale : ℝ) * (500 * (p_num : ℝ) * (q_den : ℝ) + 1) := by
    exact_mod_cast upper_check
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt]
    have hq2 : (0 : ℝ) < 500 * (q_den : ℝ) ^ 2 := by positivity
    rw [← mul_lt_mul_iff_right₀ hq2]
    have h1 : 500 * (q_den : ℝ) ^ 2 * (-((1 : ℝ) / 500 / (q_den : ℝ) ^ 2) + (p_num : ℝ) / (q_den : ℝ)) =
        500 * (p_num : ℝ) * (q_den : ℝ) - 1 := by
      field_simp [hq.ne']; ring
    rw [h1]
    nlinarith
  · rw [sub_lt_iff_lt_add]
    have hq2 : (0 : ℝ) < 500 * (q_den : ℝ) ^ 2 := by positivity
    rw [← mul_lt_mul_iff_right₀ hq2]
    have h1 : 500 * (q_den : ℝ) ^ 2 * ((1 : ℝ) / 500 / (q_den : ℝ) ^ 2 + (p_num : ℝ) / (q_den : ℝ)) =
        500 * (p_num : ℝ) * (q_den : ℝ) + 1 := by
      field_simp [hq.ne']; ring
    rw [h1]
    nlinarith

end OMA.P_mo_99300_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_99300_R1_H2_R1.H1 := by
  intro c hc _
  refine ⟨OMA.P_mo_99300_R1_H2_R1_H1.p_num, OMA.P_mo_99300_R1_H2_R1_H1.q_den,
    by exact_mod_cast OMA.P_mo_99300_R1_H2_R1_H1.q_den_pos.ne', ?_⟩
  have h := OMA.P_mo_99300_R1_H2_R1_H1.pi_approx_500
  have hq : (0 : ℝ) ≤ (OMA.P_mo_99300_R1_H2_R1_H1.q_den : ℝ) ^ 2 := by positivity
  have hle : ((1 : ℝ) / 500) / (OMA.P_mo_99300_R1_H2_R1_H1.q_den : ℝ) ^ 2 ≤
      c / (OMA.P_mo_99300_R1_H2_R1_H1.q_den : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hc hq
  simpa only [Int.cast_natCast] using h.trans_le hle
