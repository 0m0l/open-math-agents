import OMAStatements.S_mo_208408
import Mathlib

namespace OMA.S_mo_208408.Proof

open OMA.S_mo_208408 Polynomial

/-! Own proof of mo-208408 (lane D143). -/

section P1
variable {K : Type} [Field K]

theorem bqf_ext {f g : BinQuadForm K} (ha : f.a = g.a) (hb : f.b = g.b) (hc : f.c = g.c) :
    f = g := by
  rcases f with ⟨a, b, c⟩
  rcases g with ⟨a', b', c'⟩
  change a = a' at ha
  change b = b' at hb
  change c = c' at hc
  rw [ha, hb, hc]

theorem act_id (f : BinQuadForm K) : (SL2.id K).act f = f := by
  apply bqf_ext <;> simp only [SL2.act, SL2.id] <;> ring

theorem act_mul (M₁ M₂ : SL2 K) (f : BinQuadForm K) : (M₁.mul M₂).act f = M₂.act (M₁.act f) := by
  apply bqf_ext <;> simp only [SL2.act, SL2.mul] <;> ring

theorem act_disc (M : SL2 K) (f : BinQuadForm K) : (M.act f).disc = f.disc := by
  have h := M.det_eq_one
  simp only [BinQuadForm.disc, SL2.act]
  linear_combination (M.p * M.s - M.q * M.r + 1) * (f.b ^ 2 - 4 * f.a * f.c) * h

end P1

section V
variable {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)

theorem deg_ne_bot {x : L} (hx : x ≠ 0) : C.deg x ≠ ⊥ := fun h => hx ((C.deg_eq_bot_iff x).mp h)

/-- Integer-valued degree. -/
def vv (x : L) : ℤ :=
  match C.deg x with
  | some n => n
  | none => 0

theorem deg_eq_v {x : L} (hx : x ≠ 0) : C.deg x = ((vv C x : ℤ) : WithBot ℤ) := by
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (deg_ne_bot C hx)
  unfold vv
  rw [← hn]
  try rfl

theorem embed_eq_zero {p : K[X]} (h : C.embed p = 0) : p = 0 := by
  by_contra hp
  have h1 := C.deg_embed p
  rw [h, C.deg_zero, Polynomial.degree_eq_natDegree hp] at h1
  first | exact WithBot.bot_ne_coe h1 | simp at h1

theorem embed_ne {p : K[X]} (hp : p ≠ 0) : C.embed p ≠ 0 := fun h => hp (embed_eq_zero C h)

theorem v_embed {p : K[X]} (hp : p ≠ 0) : vv C (C.embed p) = (p.natDegree : ℤ) := by
  have h1 := C.deg_embed p
  rw [Polynomial.degree_eq_natDegree hp, deg_eq_v C (embed_ne C hp)] at h1
  first | exact WithBot.coe_inj.mp h1 | (simp at h1; exact_mod_cast h1)

theorem v_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : vv C (x * y) = vv C x + vv C y := by
  have h := C.deg_mul x y
  rw [deg_eq_v C (mul_ne_zero hx hy), deg_eq_v C hx, deg_eq_v C hy, ← WithBot.coe_add] at h
  exact WithBot.coe_inj.mp h

theorem v_neg {x : L} (hx : x ≠ 0) : vv C (-x) = vv C x := by
  have h := C.deg_neg x
  rw [deg_eq_v C (neg_ne_zero.mpr hx), deg_eq_v C hx] at h
  exact WithBot.coe_inj.mp h

theorem v_add_le {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    vv C (x + y) ≤ max (vv C x) (vv C y) := by
  have h := C.deg_add_le x y
  rw [deg_eq_v C hxy, deg_eq_v C hx, deg_eq_v C hy] at h
  rcases le_total (vv C x) (vv C y) with h2 | h2
  · rw [max_eq_right (WithBot.coe_le_coe.mpr h2)] at h
    exact le_trans (WithBot.coe_le_coe.mp h) (le_max_right _ _)
  · rw [max_eq_left (WithBot.coe_le_coe.mpr h2)] at h
    exact le_trans (WithBot.coe_le_coe.mp h) (le_max_left _ _)

theorem v_add_strict {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (h : vv C x < vv C y) :
    x + y ≠ 0 ∧ vv C (x + y) = vv C y := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have : y = -x := by linear_combination h0
    rw [this, v_neg C hx] at h
    exact lt_irrefl _ h
  refine ⟨hxy, ?_⟩
  have h1 := v_add_le C hx hy hxy
  rw [max_eq_right h.le] at h1
  have e3 : x + y + -x = y := by ring
  have h2 := v_add_le C hxy (neg_ne_zero.mpr hx) (by rw [e3]; exact hy)
  rw [e3, v_neg C hx] at h2
  rcases le_total (vv C (x + y)) (vv C x) with h3 | h3
  · rw [max_eq_right h3] at h2
    omega
  · rw [max_eq_left h3] at h2
    omega

theorem v_add_strict' {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (h : vv C x < vv C y) :
    vv C (y + x) = vv C y := by
  rw [add_comm]
  exact (v_add_strict C hx hy h).2

theorem v_div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : vv C (x / y) = vv C x - vv C y := by
  have h := v_mul C (div_ne_zero hx hy) hy
  have e : x / y * y = x := by field_simp
  rw [e] at h
  omega

theorem v_C {k : K} (hk : k ≠ 0) : vv C (C.embed (Polynomial.C k)) = 0 := by
  rw [v_embed C (Polynomial.C_ne_zero.mpr hk), Polynomial.natDegree_C]
  all_goals (first | rfl | simp)

theorem v_one : vv C (1 : L) = 0 := by
  have h := v_C C (one_ne_zero : (1 : K) ≠ 0)
  rwa [Polynomial.C_1, map_one] at h

theorem v_two (hchar : (2 : K) ≠ 0) : vv C (2 : L) = 0 := by
  have h := v_C C hchar
  have e : C.embed (Polynomial.C (2 : K)) = 2 := by
    rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one, map_add, map_one]
    norm_num
  rwa [e] at h

theorem two_ne (C : LaurentCompletion K L) (hchar : (2 : K) ≠ 0) : (2 : L) ≠ 0 := by
  intro h
  have e : C.embed (Polynomial.C (2 : K)) = 0 := by
    rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one, map_add, map_one]
    rw [← h]
    norm_num
  exact hchar (Polynomial.C_eq_zero.mp (embed_eq_zero C e))

/-- Floor characterization. -/
theorem floor_spec (x : L) :
    x - C.embed (C.floor x) = 0 ∨ vv C (x - C.embed (C.floor x)) < 0 := by
  by_cases h : x - C.embed (C.floor x) = 0
  · left; exact h
  · right
    have h1 := C.deg_sub_floor x
    rw [deg_eq_v C h] at h1
    exact WithBot.coe_lt_coe.mp h1

theorem v_zero : vv C (0 : L) = 0 := by
  unfold vv
  rw [C.deg_zero]
  try rfl

theorem ne_of_v_neg {x : L} (h : vv C x < 0) : x ≠ 0 := by
  intro h0
  rw [h0, v_zero] at h
  exact lt_irrefl _ h

theorem floor_unique (x : L) (p : K[X])
    (h : x - C.embed p = 0 ∨ vv C (x - C.embed p) < 0) : C.floor x = p := by
  by_contra hne
  have hd : C.floor x - p ≠ 0 := sub_ne_zero.mpr hne
  have e : C.embed (C.floor x - p) = (x - C.embed p) - (x - C.embed (C.floor x)) := by
    rw [map_sub]; ring
  have hv := v_embed C hd
  have hpos : (0 : ℤ) ≤ vv C (C.embed (C.floor x - p)) := by rw [hv]; omega
  rw [e] at hpos
  have hne0 : (x - C.embed p) - (x - C.embed (C.floor x)) ≠ 0 := by
    rw [← e]; exact embed_ne C hd
  rcases floor_spec C x with h2 | h2 <;> rcases h with h3 | h3
  · rw [h2, h3, sub_zero] at hne0; exact hne0 rfl
  · rw [h2, sub_zero] at hpos; omega
  · rw [h3, zero_sub, v_neg C (ne_of_v_neg C h2)] at hpos
    omega
  · have h4 := ne_of_v_neg C h2
    have h5 := ne_of_v_neg C h3
    have h6 := v_add_le C h5 (neg_ne_zero.mpr h4) (by rw [← sub_eq_add_neg]; exact hne0)
    rw [← sub_eq_add_neg, v_neg C h4] at h6
    have h8 : max (vv C (x - C.embed p)) (vv C (x - C.embed (C.floor x))) < 0 := max_lt h3 h2
    have h7 := lt_of_le_of_lt h6 h8
    omega

end V

section P2
variable {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)

theorem rho_eq (sqrtD : L) (f : BinQuadForm K) : rho C sqrtD f =
    ⟨f.c, -f.b + 2 * f.c * rhoQuot C sqrtD f,
      f.a - f.b * rhoQuot C sqrtD f + f.c * rhoQuot C sqrtD f ^ 2⟩ := by
  apply bqf_ext <;> simp only [rho, SL2.act, SL2.step] <;> ring

theorem rhoInv_eq (sqrtD : L) (f : BinQuadForm K) : rhoInv C sqrtD f =
    ⟨f.a * rhoInvQuot C sqrtD f ^ 2 - f.b * rhoInvQuot C sqrtD f + f.c,
      2 * f.a * rhoInvQuot C sqrtD f - f.b, f.a⟩ := by
  apply bqf_ext <;> simp only [rhoInv, SL2.act, SL2.stepInv] <;> ring

theorem four_ne (C : LaurentCompletion K L) (hchar : (2 : K) ≠ 0) : (4 : L) ≠ 0 := by
  have h2 := two_ne C hchar
  intro h
  apply h2
  have h3 : (2 : L) * 2 = 0 := by linear_combination h
  exact mul_self_eq_zero.mp h3

theorem v_four (hchar : (2 : K) ≠ 0) : vv C (4 : L) = 0 := by
  have h := v_mul C (two_ne C hchar) (two_ne C hchar)
  rw [v_two C hchar] at h
  rw [show (4 : L) = 2 * 2 by norm_num, h]
  norm_num

theorem embed_two_mul (p : K[X]) : C.embed (2 * p) = 2 * C.embed p := by
  rw [show (2 : K[X]) * p = p + p by ring, map_add]
  ring

theorem v_two_mul (hchar : (2 : K) ≠ 0) {x : L} (hx : x ≠ 0) : vv C (2 * x) = vv C x := by
  rw [v_mul C (two_ne C hchar) hx, v_two C hchar, zero_add]

theorem part2 (hchar : (2 : K) ≠ 0) (D : Polynomial K) (sqrtD : L)
    (hD : C.embed D = sqrtD ^ 2) (hns : ∀ p : Polynomial K, p ^ 2 ≠ D)
    (f : BinQuadForm K) (hf : IsReduced C sqrtD f) :
    f.c ≠ 0 ∧
    C.deg (sqrtD - C.embed f.b) < C.deg (C.embed f.c) ∧
    C.deg (C.embed f.c) < C.deg sqrtD ∧
    (1 : WithBot ℤ) ≤ C.deg (C.embed (rhoQuot C sqrtD f)) ∧
    IsReduced C sqrtD (rho C sqrtD f) ∧
    rhoInv C sqrtD (rho C sqrtD f) = f ∧
    rho C sqrtD (rhoInv C sqrtD f) = f := by
  obtain ⟨hdisc, ha0, h1, h2⟩ := hf
  have hea : C.embed f.a ≠ 0 := embed_ne C ha0
  have hS0 : sqrtD ≠ 0 := by
    intro h0
    rw [h0, C.deg_zero] at h2
    exact not_lt_bot h2
  have hc0 : f.c ≠ 0 := by
    intro hc
    apply hns f.b
    have h3 : C.embed (f.b ^ 2 - D) = 0 := by
      rw [map_sub, hD, ← hdisc]
      unfold BinQuadForm.disc
      rw [hc]
      simp
    exact sub_eq_zero.mp (embed_eq_zero C h3)
  have hec : C.embed f.c ≠ 0 := embed_ne C hc0
  have hk : 4 * C.embed f.a * C.embed f.c = (C.embed f.b - sqrtD) * (C.embed f.b + sqrtD) := by
    have h3 := hdisc
    unfold BinQuadForm.disc at h3
    have h4 : C.embed (f.b ^ 2 - 4 * f.a * f.c) =
        C.embed f.b ^ 2 - 4 * C.embed f.a * C.embed f.c := by
      rw [show f.b ^ 2 - 4 * f.a * f.c =
        f.b ^ 2 - (f.a * f.c + f.a * f.c + f.a * f.c + f.a * f.c) by ring]
      simp only [map_sub, map_add, map_mul, map_pow]
      ring
    rw [h4] at h3
    linear_combination (-1 : L) * h3
  have hB0 : sqrtD - C.embed f.b ≠ 0 := by
    intro h0
    have h3 : C.embed f.b - sqrtD = 0 := by linear_combination -h0
    rw [h3, zero_mul] at hk
    exact mul_ne_zero (mul_ne_zero (four_ne C hchar) hea) hec hk
  rw [deg_eq_v C hB0, deg_eq_v C hea] at h1
  rw [deg_eq_v C hea, deg_eq_v C hS0] at h2
  have hBA := WithBot.coe_lt_coe.mp h1
  have hAS := WithBot.coe_lt_coe.mp h2
  -- degree of b + sqrtD
  have hsum : C.embed f.b + sqrtD = -(sqrtD - C.embed f.b) + 2 * sqrtD := by ring
  have hst := v_add_strict C (neg_ne_zero.mpr hB0) (mul_ne_zero (two_ne C hchar) hS0)
    (by rw [v_neg C hB0, v_two_mul C hchar hS0]; omega)
  rw [← hsum, v_two_mul C hchar hS0] at hst
  obtain ⟨hP0, hvP⟩ := hst
  have hM0 : C.embed f.b - sqrtD ≠ 0 := by
    intro h0; apply hB0; linear_combination -h0
  have hvM : vv C (C.embed f.b - sqrtD) = vv C (sqrtD - C.embed f.b) := by
    rw [show C.embed f.b - sqrtD = -(sqrtD - C.embed f.b) by ring, v_neg C hB0]
  have hkv := congrArg (vv C) hk
  rw [v_mul C (mul_ne_zero (four_ne C hchar) hea) hec, v_mul C (four_ne C hchar) hea,
    v_four C hchar, v_mul C hM0 hP0, hvM, hvP] at hkv
  have hBC : vv C (sqrtD - C.embed f.b) < vv C (C.embed f.c) := by omega
  have hCS : vv C (C.embed f.c) < vv C sqrtD := by omega
  -- the quotient
  have hE2 : C.embed (2 * f.c) ≠ 0 := by
    rw [embed_two_mul]; exact mul_ne_zero (two_ne C hchar) hec
  have hvE2 : vv C (C.embed (2 * f.c)) = vv C (C.embed f.c) := by
    rw [embed_two_mul, v_two_mul C hchar hec]
  have hP0' : sqrtD + C.embed f.b ≠ 0 := by rw [add_comm]; exact hP0
  have hvP' : vv C (sqrtD + C.embed f.b) = vv C sqrtD := by rw [add_comm]; exact hvP
  have hy0 : (sqrtD + C.embed f.b) / C.embed (2 * f.c) ≠ 0 := div_ne_zero hP0' hE2
  have hvy : vv C ((sqrtD + C.embed f.b) / C.embed (2 * f.c)) =
      vv C sqrtD - vv C (C.embed f.c) := by
    rw [v_div C hP0' hE2, hvP', hvE2]
  have hfl := floor_spec C ((sqrtD + C.embed f.b) / C.embed (2 * f.c))
  have hsq : rhoQuot C sqrtD f = C.floor ((sqrtD + C.embed f.b) / C.embed (2 * f.c)) := rfl
  rw [← hsq] at hfl
  have hes : C.embed (rhoQuot C sqrtD f) ≠ 0 ∧
      vv C (C.embed (rhoQuot C sqrtD f)) = vv C sqrtD - vv C (C.embed f.c) := by
    rcases hfl with h0 | h0
    · have h3 : C.embed (rhoQuot C sqrtD f) = (sqrtD + C.embed f.b) / C.embed (2 * f.c) := by
        linear_combination -h0
      rw [h3]; exact ⟨hy0, hvy⟩
    · have hz := ne_of_v_neg C h0
      have h3 : C.embed (rhoQuot C sqrtD f) =
          -((sqrtD + C.embed f.b) / C.embed (2 * f.c) - C.embed (rhoQuot C sqrtD f)) +
            (sqrtD + C.embed f.b) / C.embed (2 * f.c) := by ring
      have h4 := v_add_strict C (neg_ne_zero.mpr hz) hy0 (by rw [v_neg C hz, hvy]; omega)
      rw [h3]
      exact ⟨h4.1, by rw [h4.2, hvy]⟩
  -- key identity for the new b
  have hy : (sqrtD + C.embed f.b) / C.embed (2 * f.c) * C.embed (2 * f.c) =
      sqrtD + C.embed f.b := by first | (field_simp; done) | (field_simp; ring)
  have e5 : C.embed (-f.b + 2 * f.c * rhoQuot C sqrtD f) =
      -C.embed f.b + C.embed (2 * f.c) * C.embed (rhoQuot C sqrtD f) := by
    simp only [map_add, map_neg, map_mul]
  have key : sqrtD - C.embed (-f.b + 2 * f.c * rhoQuot C sqrtD f) =
      C.embed (2 * f.c) * ((sqrtD + C.embed f.b) / C.embed (2 * f.c) -
        C.embed (rhoQuot C sqrtD f)) := by
    rw [e5]; linear_combination (-1 : L) * hy
  refine ⟨hc0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deg_eq_v C hB0, deg_eq_v C hec]; exact WithBot.coe_lt_coe.mpr hBC
  · rw [deg_eq_v C hec, deg_eq_v C hS0]; exact WithBot.coe_lt_coe.mpr hCS
  · rw [deg_eq_v C hes.1, hes.2]
    exact WithBot.coe_le_coe.mpr (by omega)
  · unfold OMA.S_mo_208408.IsReduced
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (rho C sqrtD f).disc = f.disc from act_disc _ _]; exact hdisc
    · rw [rho_eq]; exact hc0
    · rw [rho_eq]
      show C.deg (sqrtD - C.embed (-f.b + 2 * f.c * rhoQuot C sqrtD f)) < C.deg (C.embed f.c)
      rw [key]
      rcases hfl with h0 | h0
      · rw [h0, mul_zero, C.deg_zero, deg_eq_v C hec]; exact WithBot.bot_lt_coe _
      · have hz := ne_of_v_neg C h0
        rw [deg_eq_v C (mul_ne_zero hE2 hz), deg_eq_v C hec, v_mul C hE2 hz, hvE2]
        exact WithBot.coe_lt_coe.mpr (by omega)
    · rw [rho_eq]
      show C.deg (C.embed f.c) < C.deg sqrtD
      rw [deg_eq_v C hec, deg_eq_v C hS0]; exact WithBot.coe_lt_coe.mpr hCS
  · have hq : rhoInvQuot C sqrtD (rho C sqrtD f) = rhoQuot C sqrtD f := by
      unfold rhoInvQuot
      rw [rho_eq]
      apply floor_unique
      show (sqrtD + C.embed (-f.b + 2 * f.c * rhoQuot C sqrtD f)) / C.embed (2 * f.c) -
        C.embed (rhoQuot C sqrtD f) = 0 ∨ _
      have e4 : (sqrtD + C.embed (-f.b + 2 * f.c * rhoQuot C sqrtD f)) / C.embed (2 * f.c) -
          C.embed (rhoQuot C sqrtD f) = (sqrtD - C.embed f.b) / C.embed (2 * f.c) := by
        rw [e5]
        first | (field_simp; done) | (field_simp; ring)
      right
      rw [e4, v_div C hB0 hE2, hvE2]
      omega
    unfold rhoInv
    rw [hq, rho_eq]
    apply bqf_ext <;> simp only [SL2.act, SL2.stepInv] <;> ring
  · have hE2a : C.embed (2 * f.a) ≠ 0 := by
      rw [embed_two_mul]; exact mul_ne_zero (two_ne C hchar) hea
    have hvE2a : vv C (C.embed (2 * f.a)) = vv C (C.embed f.a) := by
      rw [embed_two_mul, v_two_mul C hchar hea]
    have hq : rhoQuot C sqrtD (rhoInv C sqrtD f) = rhoInvQuot C sqrtD f := by
      unfold rhoQuot
      rw [rhoInv_eq]
      apply floor_unique
      show (sqrtD + C.embed (2 * f.a * rhoInvQuot C sqrtD f - f.b)) / C.embed (2 * f.a) -
        C.embed (rhoInvQuot C sqrtD f) = 0 ∨ _
      have e6 : C.embed (2 * f.a * rhoInvQuot C sqrtD f - f.b) =
          C.embed (2 * f.a) * C.embed (rhoInvQuot C sqrtD f) - C.embed f.b := by
        simp only [map_sub, map_mul]
      have e4 : (sqrtD + C.embed (2 * f.a * rhoInvQuot C sqrtD f - f.b)) / C.embed (2 * f.a) -
          C.embed (rhoInvQuot C sqrtD f) = (sqrtD - C.embed f.b) / C.embed (2 * f.a) := by
        rw [e6]
        first | (field_simp; done) | (field_simp; ring)
      right
      rw [e4, v_div C hB0 hE2a, hvE2a]
      omega
    unfold rho
    rw [hq, rhoInv_eq]
    apply bqf_ext <;> simp only [SL2.act, SL2.step] <;> ring

end P2

section P3
variable {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)

theorem nonsq (hchar : (2 : K) ≠ 0) (p : Polynomial K) : p ^ 2 ≠ Polynomial.X ^ 2 - 4 := by
  intro h
  have h4 : (4 : Polynomial K) = Polynomial.C (1 + 1 + 1 + 1) := by
    rw [map_add, map_add, map_add, map_one]
    norm_num
  rw [h4] at h
  have hdeg : p.natDegree ≤ 1 := by
    have h1 := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_pow_sub_C] at h1
    omega
  have hp := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  rw [hp] at h
  have e2 := congrArg (Polynomial.eval (2 : K)) h
  have em2 := congrArg (Polynomial.eval (-2 : K)) h
  have e0 := congrArg (Polynomial.eval (0 : K)) h
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_sub] at e2 em2 e0
  have hu : (p.coeff 1 * 2 + p.coeff 0) * (p.coeff 1 * 2 + p.coeff 0) = 0 := by
    linear_combination e2
  have hv : (p.coeff 1 * -2 + p.coeff 0) * (p.coeff 1 * -2 + p.coeff 0) = 0 := by
    linear_combination em2
  have hu' := mul_self_eq_zero.mp hu
  have hv' := mul_self_eq_zero.mp hv
  have hb2 : 2 * p.coeff 0 = 0 := by linear_combination hu' + hv'
  have hb : p.coeff 0 = 0 := (mul_eq_zero.mp hb2).resolve_left hchar
  have h22 : (2 : K) * 2 = 0 := by linear_combination e0 - p.coeff 0 * hb
  exact hchar (mul_self_eq_zero.mp h22)

theorem part3 (hchar : (2 : K) ≠ 0) (sqrtD : L)
    (hD : C.embed (Polynomial.X ^ 2 - 4) = sqrtD ^ 2)
    (hX : C.deg (sqrtD - C.embed Polynomial.X) < (0 : WithBot ℤ)) :
    (∀ p : Polynomial K, p ^ 2 ≠ Polynomial.X ^ 2 - 4) ∧
    IsReduced C sqrtD ⟨1, Polynomial.X, 1⟩ ∧
    rho C sqrtD ⟨1, Polynomial.X, 1⟩ = ⟨1, Polynomial.X, 1⟩ := by
  have hX0 : C.embed (Polynomial.X : Polynomial K) ≠ 0 := embed_ne C Polynomial.X_ne_zero
  have hvX : vv C (C.embed (Polynomial.X : Polynomial K)) = 1 := by
    rw [v_embed C Polynomial.X_ne_zero, Polynomial.natDegree_X]
    all_goals (first | rfl | simp)
  have hdiff : sqrtD - C.embed Polynomial.X = 0 ∨ vv C (sqrtD - C.embed Polynomial.X) < 0 := by
    by_cases h0 : sqrtD - C.embed Polynomial.X = 0
    · left; exact h0
    · right
      rw [deg_eq_v C h0] at hX
      exact WithBot.coe_lt_coe.mp hX
  have hS : sqrtD ≠ 0 ∧ vv C sqrtD = 1 := by
    rcases hdiff with h0 | h0
    · have h3 : sqrtD = C.embed Polynomial.X := by linear_combination h0
      rw [h3]; exact ⟨hX0, hvX⟩
    · have hz := ne_of_v_neg C h0
      have h3 : sqrtD = (sqrtD - C.embed Polynomial.X) + C.embed Polynomial.X := by ring
      have h4 := v_add_strict C hz hX0 (by omega)
      rw [h3]
      exact ⟨h4.1, by rw [h4.2, hvX]⟩
  refine ⟨fun p => nonsq hchar p, ?_, ?_⟩
  · unfold OMA.S_mo_208408.IsReduced
    refine ⟨?_, one_ne_zero, ?_, ?_⟩
    · show C.embed (Polynomial.X ^ 2 - 4 * 1 * 1) = sqrtD ^ 2
      rw [show (Polynomial.X ^ 2 - 4 * 1 * 1 : Polynomial K) = Polynomial.X ^ 2 - 4 by ring]
      exact hD
    · show C.deg (sqrtD - C.embed Polynomial.X) < C.deg (C.embed 1)
      rw [map_one, deg_eq_v C one_ne_zero, v_one]
      exact hX
    · show C.deg (C.embed 1) < C.deg sqrtD
      rw [map_one, deg_eq_v C one_ne_zero, v_one, deg_eq_v C hS.1, hS.2]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
  · have hq : rhoQuot C sqrtD ⟨1, Polynomial.X, 1⟩ = Polynomial.X := by
      unfold rhoQuot
      apply floor_unique
      show (sqrtD + C.embed Polynomial.X) / C.embed (2 * 1) - C.embed Polynomial.X = 0 ∨ _
      have h2 : C.embed (2 * 1 : Polynomial K) = 2 := by
        rw [show (2 * 1 : Polynomial K) = 1 + 1 by ring, map_add, map_one]
        norm_num
      have e4 : (sqrtD + C.embed Polynomial.X) / C.embed (2 * 1) - C.embed Polynomial.X =
          (sqrtD - C.embed Polynomial.X) / 2 := by
        rw [h2]
        have h2' := two_ne C hchar
        first | (field_simp; done) | (field_simp; ring)
      rw [e4]
      rcases hdiff with h0 | h0
      · left; rw [h0, zero_div]
      · right
        rw [v_div C (ne_of_v_neg C h0) (two_ne C hchar), v_two C hchar]
        omega
    unfold rho
    rw [hq]
    apply bqf_ext <;> simp only [SL2.act, SL2.step] <;> ring

end P3

section P4
variable {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)

theorem gi_succ (n : ℕ) (x : L) : gaussIter C (n + 1) x = gaussStep C (gaussIter C n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show gaussIter C (n + 1) (gaussStep C x) = gaussStep C (gaussIter C (n + 1) x)
    rw [ih]
    try rfl

theorem gi_add (m k : ℕ) (y : L) : gaussIter C (m + k) y = gaussIter C m (gaussIter C k y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    show gaussIter C (m + k) (gaussStep C y) = gaussIter C m (gaussIter C k (gaussStep C y))
    exact ih _

theorem irr_ne_embed {x : L} (hx : IsIrrational C x) (p : K[X]) : x ≠ C.embed p := by
  intro h
  apply hx p 1 one_ne_zero
  rw [map_one, one_mul, h]

theorem lin_ne {w : L} (hw : IsIrrational C w) (P Q : K[X]) (h : P ≠ 0 ∨ Q ≠ 0) :
    C.embed P * w + C.embed Q ≠ 0 := by
  by_cases hP : P = 0
  · rw [hP, map_zero, zero_mul, zero_add]
    exact embed_ne C (h.resolve_left (not_not.mpr hP))
  · intro h0
    apply hw (-Q) P hP
    rw [map_neg]
    linear_combination h0

theorem irr_step {x : L} (hx : IsIrrational C x) : IsIrrational C (gaussStep C x) := by
  intro p q hq h
  unfold gaussStep at h
  have hu : x - C.embed (C.floor x) ≠ 0 := sub_ne_zero.mpr (irr_ne_embed C hx _)
  have hp : p ≠ 0 := by
    intro hp0
    rw [hp0, map_zero] at h
    exact mul_ne_zero (embed_ne C hq) (inv_ne_zero hu) h
  apply hx (q + p * C.floor x) p hp
  have h2 : C.embed q = C.embed p * (x - C.embed (C.floor x)) := by
    rw [← h]
    first | (field_simp; done) | (field_simp; ring)
  rw [map_add, map_mul]
  linear_combination (-1 : L) * h2

theorem step_v {x : L} (hx : IsIrrational C x) : 1 ≤ vv C (gaussStep C x) := by
  have hu : x - C.embed (C.floor x) ≠ 0 := sub_ne_zero.mpr (irr_ne_embed C hx _)
  rcases floor_spec C x with h0 | h0
  · exact absurd h0 hu
  · unfold gaussStep
    rw [inv_eq_one_div, v_div C one_ne_zero hu, v_one]
    omega

theorem gi_irr {x : L} (hx : IsIrrational C x) (n : ℕ) : IsIrrational C (gaussIter C n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [gi_succ]; exact irr_step C ih

theorem gi_v {x : L} (hx : IsIrrational C x) (n : ℕ) : 1 ≤ vv C (gaussIter C (n + 1) x) := by
  rw [gi_succ]
  exact step_v C (gi_irr C hx n)

theorem floor_deg {w : L} (hw0 : w ≠ 0) (hw1 : 1 ≤ vv C w) :
    C.floor w ≠ 0 ∧ 1 ≤ (C.floor w).natDegree := by
  have h : C.embed (C.floor w) ≠ 0 ∧ vv C (C.embed (C.floor w)) = vv C w := by
    rcases floor_spec C w with h0 | h0
    · have h3 : C.embed (C.floor w) = w := by linear_combination -h0
      rw [h3]; exact ⟨hw0, rfl⟩
    · have hz := ne_of_v_neg C h0
      have h3 : C.embed (C.floor w) = -(w - C.embed (C.floor w)) + w := by ring
      have h4 := v_add_strict C (neg_ne_zero.mpr hz) hw0 (by rw [v_neg C hz]; omega)
      rw [h3]
      exact h4
  have hf : C.floor w ≠ 0 := by
    intro h0; apply h.1; rw [h0, map_zero]
  refine ⟨hf, ?_⟩
  have h5 := h.2
  rw [v_embed C hf] at h5
  omega

/-- Moving the irrational one step: `w = a + 1 / w'`. -/
theorem advance {w : L} (hw : IsIrrational C w) (A B Cc E : K[X]) (hne : Cc ≠ 0 ∨ E ≠ 0) :
    (C.embed A * w + C.embed B) / (C.embed Cc * w + C.embed E) =
      (C.embed (A * C.floor w + B) * gaussStep C w + C.embed A) /
        (C.embed (Cc * C.floor w + E) * gaussStep C w + C.embed Cc) := by
  have hu : w - C.embed (C.floor w) ≠ 0 := sub_ne_zero.mpr (irr_ne_embed C hw _)
  unfold gaussStep
  have hd2 : C.embed (Cc * C.floor w + E) * (w - C.embed (C.floor w))⁻¹ + C.embed Cc =
      (C.embed Cc * w + C.embed E) * (w - C.embed (C.floor w))⁻¹ := by
    rw [map_add, map_mul]
    first | (field_simp; done) | (field_simp; ring)
  have hn2 : C.embed (A * C.floor w + B) * (w - C.embed (C.floor w))⁻¹ + C.embed A =
      (C.embed A * w + C.embed B) * (w - C.embed (C.floor w))⁻¹ := by
    rw [map_add, map_mul]
    first | (field_simp; done) | (field_simp; ring)
  rw [hd2, hn2, mul_div_mul_right _ _ (inv_ne_zero hu)]

theorem RL_step {w : L} (hw : IsIrrational C w) (hw1 : 1 ≤ vv C w)
    (A B Cc E : K[X]) (v0 : K) (hv0 : v0 ≠ 0) (hdet : A * E - B * Cc = Polynomial.C v0)
    (hCc : Cc ≠ 0) (hE : E = 0 ∨ E.natDegree < Cc.natDegree) :
    gaussStep C ((C.embed A * w + C.embed B) / (C.embed Cc * w + C.embed E)) =
      (C.embed Cc * w + C.embed E) / (C.embed (A % Cc) * w + C.embed (B - A / Cc * E)) ∧
    (A % Cc = 0 → ∃ c : K, c ≠ 0 ∧
      (C.embed Cc * w + C.embed E) / (C.embed (A % Cc) * w + C.embed (B - A / Cc * E)) =
        C.embed (Polynomial.C c) * w) ∧
    (A % Cc ≠ 0 → (A % Cc).natDegree < Cc.natDegree ∧
      Cc * (B - A / Cc * E) - E * (A % Cc) = Polynomial.C (-v0) ∧
      (B - A / Cc * E = 0 ∨ (B - A / Cc * E).natDegree < (A % Cc).natDegree)) := by
  have hw0 : w ≠ 0 := by
    have := irr_ne_embed C hw 0
    rwa [map_zero] at this
  have hA : Cc * (A / Cc) + A % Cc = A := EuclideanDomain.div_add_mod A Cc
  have hr : (A % Cc).degree < Cc.degree := Polynomial.degree_mod_lt A hCc
  have hdet' : A % Cc * E - (B - A / Cc * E) * Cc = Polynomial.C v0 := by
    linear_combination hdet + E * hA
  have hEle : E.natDegree ≤ Cc.natDegree := by
    rcases hE with h | h
    · rw [h, Polynomial.natDegree_zero]; omega
    · omega
  have hrle : (A % Cc).natDegree ≤ Cc.natDegree := by
    by_cases hr0 : A % Cc = 0
    · rw [hr0, Polynomial.natDegree_zero]; omega
    · exact (Polynomial.natDegree_lt_natDegree hr0 hr).le
  have hbnd : B - A / Cc * E ≠ 0 →
      (B - A / Cc * E).natDegree + Cc.natDegree ≤ (A % Cc).natDegree + E.natDegree := by
    intro hB'
    have h1 : (B - A / Cc * E) * Cc = A % Cc * E - Polynomial.C v0 := by
      linear_combination (-1 : K[X]) * hdet'
    have h2 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_mul hB' hCc] at h2
    have h3 : (A % Cc * E - Polynomial.C v0).natDegree ≤ (A % Cc).natDegree + E.natDegree :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C]; omega))
    omega
  have hnz : A % Cc ≠ 0 ∨ B - A / Cc * E ≠ 0 := by
    by_cases hr0 : A % Cc = 0
    · right
      intro hb
      have h5 : Polynomial.C v0 = 0 := by rw [← hdet', hr0, hb]; ring
      exact hv0 (Polynomial.C_eq_zero.mp h5)
    · left; exact hr0
  have ht : C.embed Cc * w + C.embed E ≠ 0 := lin_ne C hw Cc E (Or.inl hCc)
  have hn1 : C.embed (A % Cc) * w + C.embed (B - A / Cc * E) ≠ 0 := lin_ne C hw _ _ hnz
  have hCw : C.embed Cc * w ≠ 0 := mul_ne_zero (embed_ne C hCc) hw0
  have hvCw : vv C (C.embed Cc * w) = (Cc.natDegree : ℤ) + vv C w := by
    rw [v_mul C (embed_ne C hCc) hw0, v_embed C hCc]
  have hvt : vv C (C.embed Cc * w + C.embed E) = (Cc.natDegree : ℤ) + vv C w := by
    rcases hE with h | h
    · rw [h, map_zero, add_zero, hvCw]
    · by_cases hE0 : E = 0
      · rw [hE0, map_zero, add_zero, hvCw]
      · rw [v_add_strict' C (embed_ne C hE0) hCw (by rw [v_embed C hE0, hvCw]; omega), hvCw]
  -- z - q = n1 / t
  have hzt : (C.embed A * w + C.embed B) / (C.embed Cc * w + C.embed E) *
      (C.embed Cc * w + C.embed E) = C.embed A * w + C.embed B :=
    div_mul_cancel₀ _ ht
  have hAe := congrArg C.embed hA
  rw [map_add, map_mul] at hAe
  have hB'e : C.embed (B - A / Cc * E) = C.embed B - C.embed (A / Cc) * C.embed E := by
    simp only [map_sub, map_mul]
  have hz : (C.embed A * w + C.embed B) / (C.embed Cc * w + C.embed E) - C.embed (A / Cc) =
      (C.embed (A % Cc) * w + C.embed (B - A / Cc * E)) / (C.embed Cc * w + C.embed E) := by
    rw [eq_div_iff ht]
    linear_combination hzt - w * hAe - hB'e
  -- the bound on the numerator
  have hvn : vv C (C.embed (A % Cc) * w + C.embed (B - A / Cc * E)) <
      (Cc.natDegree : ℤ) + vv C w := by
    by_cases hr0 : A % Cc = 0
    · have hB' : B - A / Cc * E ≠ 0 := hnz.resolve_left (not_not.mpr hr0)
      have hb := hbnd hB'
      rw [hr0, map_zero, zero_mul, zero_add, v_embed C hB']
      rw [hr0, Polynomial.natDegree_zero] at hb
      omega
    · have hrl := Polynomial.natDegree_lt_natDegree hr0 hr
      have hrw : C.embed (A % Cc) * w ≠ 0 := mul_ne_zero (embed_ne C hr0) hw0
      have hvrw : vv C (C.embed (A % Cc) * w) = ((A % Cc).natDegree : ℤ) + vv C w := by
        rw [v_mul C (embed_ne C hr0) hw0, v_embed C hr0]
      by_cases hb0 : B - A / Cc * E = 0
      · rw [hb0, map_zero, add_zero, hvrw]
        omega
      · have hb := hbnd hb0
        have h6 := v_add_le C hrw (embed_ne C hb0) hn1
        rw [hvrw, v_embed C hb0] at h6
        have h7 : max (((A % Cc).natDegree : ℤ) + vv C w) ((B - A / Cc * E).natDegree : ℤ) <
            (Cc.natDegree : ℤ) + vv C w := max_lt (by omega) (by omega)
        exact lt_of_le_of_lt h6 h7
  have hfq : C.floor ((C.embed A * w + C.embed B) / (C.embed Cc * w + C.embed E)) = A / Cc := by
    apply floor_unique
    right
    rw [hz, v_div C hn1 ht, hvt]
    omega
  have hs : gaussStep C ((C.embed A * w + C.embed B) / (C.embed Cc * w + C.embed E)) =
      (C.embed Cc * w + C.embed E) / (C.embed (A % Cc) * w + C.embed (B - A / Cc * E)) := by
    unfold gaussStep
    rw [hfq, hz, inv_div]
  refine ⟨hs, ?_, ?_⟩
  · intro hr0
    have hB' : B - A / Cc * E ≠ 0 := hnz.resolve_left (not_not.mpr hr0)
    have hb := hbnd hB'
    rw [hr0, Polynomial.natDegree_zero] at hb
    have hE0 : E = 0 := by
      rcases hE with h | h
      · exact h
      · omega
    have hE' : E.natDegree = 0 := by rw [hE0, Polynomial.natDegree_zero]
    have hCc0 : Cc.natDegree = 0 := by omega
    have hB0 : (B - A / Cc * E).natDegree = 0 := by omega
    obtain ⟨b0, hb0⟩ : ∃ b0 : K, B - A / Cc * E = Polynomial.C b0 :=
      ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hB0⟩
    obtain ⟨c0, hc0⟩ : ∃ c0 : K, Cc = Polynomial.C c0 :=
      ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hCc0⟩
    have hb0' : b0 ≠ 0 := by
      intro h; apply hB'; rw [hb0, h, map_zero]
    have hc0' : c0 ≠ 0 := by
      intro h; apply hCc; rw [hc0, h, map_zero]
    refine ⟨c0 / b0, div_ne_zero hc0' hb0', ?_⟩
    rw [hr0, hb0, hE0, hc0, map_zero, zero_mul, zero_add, add_zero]
    have hbe : C.embed (Polynomial.C b0) ≠ 0 := embed_ne C (Polynomial.C_ne_zero.mpr hb0')
    rw [div_eq_iff hbe]
    have h8 : c0 / b0 * b0 = c0 := by first | (field_simp; done) | (field_simp; ring)
    have hmul : C.embed (Polynomial.C (c0 / b0)) * C.embed (Polynomial.C b0) =
        C.embed (Polynomial.C c0) := by
      rw [← map_mul, ← Polynomial.C_mul, h8]
    linear_combination (-w) * hmul
  · intro hr0
    refine ⟨Polynomial.natDegree_lt_natDegree hr0 hr, ?_, ?_⟩
    · rw [Polynomial.C_neg]
      linear_combination (-1 : K[X]) * hdet'
    · by_cases hb0 : B - A / Cc * E = 0
      · left; exact hb0
      · right
        have hb := hbnd hb0
        have hrl := Polynomial.natDegree_lt_natDegree hr0 hr
        have hEl : E.natDegree < Cc.natDegree := by
          rcases hE with h | h
          · rw [h, Polynomial.natDegree_zero]; omega
          · exact h
        omega

theorem RL {w : L} (hw : IsIrrational C w) (hw1 : 1 ≤ vv C w) (N : ℕ) :
    ∀ (A B Cc E : K[X]) (v0 : K), v0 ≠ 0 → A * E - B * Cc = Polynomial.C v0 → Cc ≠ 0 →
      Cc.natDegree ≤ N → (E = 0 ∨ E.natDegree < Cc.natDegree) →
      ∃ (m : ℕ) (c : K), c ≠ 0 ∧
        gaussIter C m ((C.embed A * w + C.embed B) / (C.embed Cc * w + C.embed E)) =
          C.embed (Polynomial.C c) * w := by
  induction N with
  | zero =>
    intro A B Cc E v0 hv0 hdet hCc hN hE
    obtain ⟨hs, hunit, hrec⟩ := RL_step C hw hw1 A B Cc E v0 hv0 hdet hCc hE
    by_cases hr0 : A % Cc = 0
    · obtain ⟨c, hc, h⟩ := hunit hr0
      refine ⟨1, c, hc, ?_⟩
      show gaussStep C _ = _
      rw [hs]
      exact h
    · exfalso
      have := (hrec hr0).1
      omega
  | succ N ih =>
    intro A B Cc E v0 hv0 hdet hCc hN hE
    obtain ⟨hs, hunit, hrec⟩ := RL_step C hw hw1 A B Cc E v0 hv0 hdet hCc hE
    by_cases hr0 : A % Cc = 0
    · obtain ⟨c, hc, h⟩ := hunit hr0
      refine ⟨1, c, hc, ?_⟩
      show gaussStep C _ = _
      rw [hs]
      exact h
    · obtain ⟨hlt, hdet', hB'⟩ := hrec hr0
      obtain ⟨m, c, hc, h⟩ := ih Cc E (A % Cc) (B - A / Cc * E) (-v0) (neg_ne_zero.mpr hv0)
        hdet' hr0 (by omega) hB'
      refine ⟨m + 1, c, hc, ?_⟩
      show gaussIter C m (gaussStep C _) = _
      rw [hs]
      exact h


/-- A good Möbius representation of `y` in terms of a tail of `x`. -/
abbrev GoodRep (x y : L) : Prop :=
  ∃ (k' : ℕ) (A' B' Cc' E' : K[X]) (v' : K), v' ≠ 0 ∧ A' * E' - B' * Cc' = Polynomial.C v' ∧
    Cc' ≠ 0 ∧ (E' = 0 ∨ E'.natDegree < Cc'.natDegree) ∧
    y = (C.embed A' * gaussIter C (k' + 1) x + C.embed B') /
      (C.embed Cc' * gaussIter C (k' + 1) x + C.embed E')

theorem adv_k {x : L} (hx : IsIrrational C x) (k : ℕ) (A B Cc E : K[X])
    (hne : Cc ≠ 0 ∨ E ≠ 0) (y : L)
    (hy : y = (C.embed A * gaussIter C (k + 1) x + C.embed B) /
      (C.embed Cc * gaussIter C (k + 1) x + C.embed E)) :
    y = (C.embed (A * C.floor (gaussIter C (k + 1) x) + B) * gaussIter C (k + 1 + 1) x +
        C.embed A) /
      (C.embed (Cc * C.floor (gaussIter C (k + 1) x) + E) * gaussIter C (k + 1 + 1) x +
        C.embed Cc) := by
  rw [hy, advance C (gi_irr C hx (k + 1)) A B Cc E hne, ← gi_succ]

theorem adv_det (A B Cc E a : K[X]) (v0 : K) (hdet : A * E - B * Cc = Polynomial.C v0) :
    (A * a + B) * Cc - A * (Cc * a + E) = Polynomial.C (-v0) := by
  rw [Polynomial.C_neg]
  linear_combination (-1 : K[X]) * hdet

theorem zero_case {x : L} (hx : IsIrrational C x) (k : ℕ) (A B Cc E : K[X]) (v0 : K)
    (hv0 : v0 ≠ 0) (hdet : A * E - B * Cc = Polynomial.C v0) (hCc : Cc = 0) (y : L)
    (hy : y = (C.embed A * gaussIter C (k + 1) x + C.embed B) /
      (C.embed Cc * gaussIter C (k + 1) x + C.embed E)) : GoodRep C x y := by
  have hE : E ≠ 0 := by
    intro hE
    apply hv0
    have h5 : Polynomial.C v0 = 0 := by rw [← hdet, hCc, hE]; ring
    exact Polynomial.C_eq_zero.mp h5
  have hy' := adv_k C hx k A B Cc E (Or.inr hE) y hy
  refine ⟨k + 1, A * C.floor (gaussIter C (k + 1) x) + B, A,
    Cc * C.floor (gaussIter C (k + 1) x) + E, Cc, -v0, neg_ne_zero.mpr hv0,
    adv_det A B Cc E _ v0 hdet, ?_, Or.inl hCc, hy'⟩
  rw [hCc, zero_mul, zero_add]
  exact hE

theorem G {x : L} (hx : IsIrrational C x) (Φ : ℕ) :
    ∀ (k : ℕ) (A B Cc E : K[X]) (v0 : K), v0 ≠ 0 → A * E - B * Cc = Polynomial.C v0 →
      E.natDegree + Cc.natDegree ≤ Φ → ∀ y : L,
      y = (C.embed A * gaussIter C (k + 1) x + C.embed B) /
        (C.embed Cc * gaussIter C (k + 1) x + C.embed E) → GoodRep C x y := by
  refine Nat.strong_induction_on Φ ?_
  intro Φ ih k A B Cc E v0 hv0 hdet hΦ y hy
  by_cases hCc : Cc = 0
  · exact zero_case C hx k A B Cc E v0 hv0 hdet hCc y hy
  by_cases hgood : E = 0 ∨ E.natDegree < Cc.natDegree
  · exact ⟨k, A, B, Cc, E, v0, hv0, hdet, hCc, hgood, hy⟩
  have hE0 : E ≠ 0 := fun h => hgood (Or.inl h)
  have hle : Cc.natDegree ≤ E.natDegree := by
    by_contra h
    exact hgood (Or.inr (by omega))
  have hW0 : gaussIter C (k + 1) x ≠ 0 := by
    have := irr_ne_embed C (gi_irr C hx (k + 1)) 0
    rwa [map_zero] at this
  obtain ⟨ha0, ha1⟩ := floor_deg C hW0 (gi_v C hx k)
  have hy' := adv_k C hx k A B Cc E (Or.inl hCc) y hy
  have hdet' := adv_det A B Cc E (C.floor (gaussIter C (k + 1) x)) v0 hdet
  by_cases hCc'0 : Cc * C.floor (gaussIter C (k + 1) x) + E = 0
  · exact zero_case C hx (k + 1) _ _ _ _ (-v0) (neg_ne_zero.mpr hv0) hdet' hCc'0 y hy'
  by_cases hgood' : Cc = 0 ∨
      Cc.natDegree < (Cc * C.floor (gaussIter C (k + 1) x) + E).natDegree
  · exact ⟨k + 1, _, _, _, _, -v0, neg_ne_zero.mpr hv0, hdet', hCc'0, hgood', hy'⟩
  have hle' : (Cc * C.floor (gaussIter C (k + 1) x) + E).natDegree ≤ Cc.natDegree := by
    by_contra h
    exact hgood' (Or.inr (by omega))
  have hlt : (Cc * C.floor (gaussIter C (k + 1) x) + E).natDegree < E.natDegree := by
    have hm := Polynomial.natDegree_mul hCc ha0
    by_cases h : E.natDegree < (Cc * C.floor (gaussIter C (k + 1) x)).natDegree
    · have h1 := Polynomial.natDegree_add_eq_left_of_natDegree_lt h
      omega
    · omega
  exact ih (Cc.natDegree + (Cc * C.floor (gaussIter C (k + 1) x) + E).natDegree) (by omega)
    (k + 1) _ _ _ _ (-v0) (neg_ne_zero.mpr hv0) hdet' (by omega) y hy'

theorem part4 (α β γ δ : Polynomial K) (u : K) (hu : u ≠ 0)
    (hdet : α * δ - β * γ = Polynomial.C u) (x y : L) (hx : IsIrrational C x)
    (hy : y = (C.embed α * x + C.embed β) / (C.embed γ * x + C.embed δ)) :
    ∃ (m n : ℕ) (c : K), c ≠ 0 ∧
      gaussIter C m y = C.embed (Polynomial.C c) * gaussIter C n x := by
  have hne : γ ≠ 0 ∨ δ ≠ 0 := by
    by_contra h
    apply hu
    have h1 : γ = 0 := by by_contra h1; exact h (Or.inl h1)
    have h2 : δ = 0 := by by_contra h2; exact h (Or.inr h2)
    have h5 : Polynomial.C u = 0 := by rw [← hdet, h1, h2]; ring
    exact Polynomial.C_eq_zero.mp h5
  have hy1 : y = (C.embed (α * C.floor x + β) * gaussIter C (0 + 1) x + C.embed α) /
      (C.embed (γ * C.floor x + δ) * gaussIter C (0 + 1) x + C.embed γ) := by
    rw [hy, advance C hx α β γ δ hne]
    try rfl
  obtain ⟨k', A', B', Cc', E', v', hv', hdet', hCc', hE', hy'⟩ :=
    G C hx _ 0 _ _ _ _ (-u) (neg_ne_zero.mpr hu) (adv_det α β γ δ (C.floor x) u hdet) le_rfl y hy1
  obtain ⟨m, c, hc, hm⟩ := RL C (gi_irr C hx (k' + 1)) (gi_v C hx k') Cc'.natDegree
    A' B' Cc' E' v' hv' hdet' hCc' le_rfl hE'
  refine ⟨m, k' + 1, c, hc, ?_⟩
  rw [hy']
  exact hm

end P4

end OMA.S_mo_208408.Proof

theorem OMA.solution : type_of% @OMA.S_mo_208408.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ M₁ M₂ f
    exact ⟨OMA.S_mo_208408.Proof.act_id f, OMA.S_mo_208408.Proof.act_mul M₁ M₂ f,
      OMA.S_mo_208408.Proof.act_disc M₁ f⟩
  · intro K L _ _ hchar C D sqrtD hD hns f hf
    exact OMA.S_mo_208408.Proof.part2 C hchar D sqrtD hD hns f hf
  · intro K L _ _ hchar C sqrtD
    exact OMA.S_mo_208408.Proof.part3 C hchar sqrtD
  · intro K L _ _ C α β γ δ u hu hdet x y hx hy
    exact OMA.S_mo_208408.Proof.part4 C α β γ δ u hu hdet x y hx hy
