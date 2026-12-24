import OMAReductions.R_mo_235576_R2_H3_R1

-- Reduction mo-235576.R2.H3.R1.H1.R1 of step mo-235576.R2.H3.R1.H1
-- Credit: @Qwert-ly

-- We reduce the three unbounded exponents to 25 explicit triples.
-- For fixed q, p and r have explicit finite ranges. The remaining prime
-- must be S = L / F, and D = L % F determines its exponent.
-- All four hypotheses are arithmetic tests without the divisor-sum function.
-- The finite search per quotient is related to I. A. N. Shnoudi, section 7,
-- https://ai.vixra.org/pdf/2610.0070v1.pdf
-- The bounds here do not require q+1 to be a power of two.

namespace OMA.R_mo_235576_R2_H3_R1_H1_R1

open ArithmeticFunction

-- Balance and positive remainders for individual prime powers.

namespace ThreeOddPrimes

lemma triple_balance {p q X Y Z A B C : ℤ} (hp : 1 < p)
    (ha : (p - 1) * A + 1 = p * X)
    (h : X * (p * q * (B * C) - (q + 1) * (p - 1) * (Y * Z)) = q * (B * C) - (p - 1)) :
    (q + 1) * X * Y * Z = q * A * B * C + 1 := by
  apply mul_left_cancel₀ (show p - 1 ≠ 0 by omega)
  linear_combination -h - q * B * C * ha

lemma isolate_factor {q s U V Z C : ℤ}
    (hs : (s - 1) * C + 1 = s * Z)
    (he : (q + 1) * U * Z = q * V * C + 1) :
    (s * q * V - (s - 1) * (q + 1) * U) * Z = q * V - (s - 1) := by
  linear_combination -(s - 1) * he - q * V * hs

lemma component_id {s L K Z C : ℤ}
    (hs : (s - 1) * C + 1 = s * Z) (he : L * Z = K * C + 1) :
    L = (L - s * (L - K)) * C + s ∧
    L - K = (L - s * (L - K)) * (C - Z) + 1 := by
  constructor
  · linear_combination L * hs + s * he
  · linear_combination (L - K) * hs + he

lemma pos_component {s L K Z C : ℤ} (hne : L ≠ s)
    (hc : Z < C) (hz : 0 < Z) (hk : 0 < K)
    (hg : (s - 1) * C + 1 = s * Z) (he : L * Z = K * C + 1) :
    0 < L - s * (L - K) := by
  obtain ⟨hL,hD⟩ := component_id hg he
  have hlt : K < L := by
    apply lt_of_mul_lt_mul_right _ hz.le
    linarith only [he, mul_lt_mul_of_pos_left hc hk]
  have hd : 0 ≤ (L - s * (L - K)) * (C - Z) := by omega
  have hn := nonneg_of_mul_nonneg_left hd (sub_pos.mpr hc)
  refine lt_of_le_of_ne hn (fun h => hne ?_)
  rw [← h, zero_mul, zero_add] at hL
  exact hL

-- Estimates before and after freezing one prime power.

lemma global_integers {p r s q : ℤ} (hq : 3 < q) (hp : q + 1 < p) (hr : p < r)
    (hs : r < s) (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s) :
    p < 3 * (q + 1) ∧ (p - q - 1) * r < 2 * (q + 1) * (p - 1) := by
  have hQ : 0 < q + 1 := by omega
  have hP : 0 < p - 1 := by omega
  have hS : 0 < s := by omega
  have h₁ : (p - q - 1) * r * s < (q + 1) * (p - 1) * (r + s - 1) := by
    linarith only [hg]
  have h₂ : (p - q - 1) * r < 2 * (q + 1) * (p - 1) := by
    apply lt_of_mul_lt_mul_right _ hS.le
    linarith only [h₁, mul_lt_mul_of_pos_left (show r + s - 1 < 2 * s by omega) (mul_pos hQ hP)]
  have h₃ := mul_lt_mul_of_pos_left hr (show 0 < p - q - 1 by omega)
  have h₄ : p * p < 3 * (q + 1) * p := by linarith only [h₂,h₃,hQ]
  exact ⟨lt_of_mul_lt_mul_right h₄ (by omega), h₂⟩

lemma component_interval {s L K Z C : ℤ}
    (hs : 1 < s) (hc : s + 1 ≤ C - Z)
    (hg : (s - 1) * C + 1 = s * Z) (he : L * Z = K * C + 1)
    (hD : 0 < L - s * (L - K)) :
    s + 2 ≤ L - K ∧ s * (L - K) < L ∧ L < (s + 1) * (L - K) ∧
      (L - s * (L - K)) * (s + 1) < L - K := by
  have hd := (component_id hg he).2
  have h := mul_le_mul_of_nonneg_left hc hD.le
  have h' := mul_le_mul_of_nonneg_right (show 1 ≤ L - s * (L - K) by omega)
    (show 0 ≤ s + 1 by omega)
  have h'' := mul_le_mul_of_nonneg_left (show 1 ≤ s + 1 by omega) hD.le
  refine ⟨by omega, by omega, ?_, by omega⟩
  linarith only [hd, h, h'']

lemma pair_gap {p r s q X Y A B : ℤ}
    (hp : q + 1 < p) (hr : p < r) (hs : r < s) (hq : 3 < q)
    (hx : p ^ 2 ≤ X) (ha : (p - 1) * A + 1 = p * X)
    (hy : r ^ 2 ≤ Y) (hb : (r - 1) * B + 1 = r * Y)
    (hf : s + 2 ≤ (q + 1) * X * Y - q * A * B)
    (hi : (q + 1) * X * Y < (s + 1) * ((q + 1) * X * Y - q * A * B)) :
    (q + 1) * X < r * ((q + 1) * X - q * A) := by
  let L := (q + 1) * X
  let M := L - q * A
  have hr0 : 0 < r := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hb1 : r + 1 ≤ B - Y := by
    apply le_of_mul_le_mul_left _ (show 0 < r - 1 by omega)
    linarith only [hb,hy]
  have hA1 : X < A := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p - 1 by omega)
    nlinarith only [ha,hx,hp0,hq,hp]
  have hM : M < X := by
    dsimp only [M,L]
    linarith only [mul_lt_mul_of_pos_left hA1 hq0]
  change L < r * M
  change s + 2 ≤ L * Y - q * A * B at hf
  change L * Y < (s + 1) * (L * Y - q * A * B) at hi
  have hform : L * Y - q * A * B = M + (r * M - L) * (B - Y) := by
    dsimp only [M]
    linear_combination - (L - q * A) * hb
  by_contra! hbad
  have hle : L * Y - q * A * B ≤ M := by
    rw [hform]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega))
  have hM0 : 0 < M := by omega
  have hsY : r * Y < s + 1 := by
    apply lt_of_mul_lt_mul_right _ hM0.le
    linarith only [hi, mul_le_mul_of_nonneg_right hbad hy0.le,
      mul_le_mul_of_nonneg_left hle (show 0 ≤ s + 1 by omega)]
  have hX : r ^ 3 < X := by
    linarith only [mul_le_mul_of_nonneg_left hy hr0.le, hsY, hf, hle, hM]
  have key : (p - 1) * (r * M - L) =
      ((p - q - 1) * r - (q + 1) * (p - 1)) * X + q * r := by
    dsimp only [M,L]
    linear_combination -q * r * ha
  have ht : (p - q - 1) * r - (q + 1) * (p - 1) ≤ -1 := by
    by_contra! hu
    have hpos := mul_nonneg (show 0 ≤ (p - q - 1) * r - (q + 1) * (p - 1) by omega) hx0.le
    linarith only [hpos,key,mul_pos hq0 hr0,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p - 1 by omega) (show r * M - L ≤ 0 by omega)]
  have hu : X - q * r ≤ (p - 1) * (L - r * M) := by
    linarith only [key,mul_le_mul_of_nonneg_right ht hx0.le]
  have hv : (p - 1) * (L - r * M) * (B - Y) < (p - 1) * M := by
    have hm : (L - r * M) * (B - Y) < M := by linarith only [hform,hf,hs,hr,hp,hq]
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hm (by omega)
  have hw : (X - q * r) * (r + 1) < (p - 1) * X := by
    have hqr : q * r < X := by
      nlinarith only [mul_lt_mul_of_pos_right (show q < r by omega) hr0,
        mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) (sq_nonneg r), hX]
    have hw₁ := mul_le_mul hu hb1 (by omega) (show 0 ≤ (p - 1) * (L - r * M) by omega)
    exact hw₁.trans_lt (hv.trans (mul_lt_mul_of_pos_left hM (by omega)))
  linarith only [hw,hX,hx0,mul_lt_mul_of_pos_right (show q < r - 1 by omega)
    (show 0 < r * (r + 1) by positivity),mul_le_mul_of_nonneg_right (show p ≤ r by omega) hx0.le,hr0]

lemma second_window {p r s q X Y A B : ℤ}
    (hp : q + 1 < p) (hr : p < r) (hs : r < s) (hq : 3 < q)
    (hne : (p - q - 1) * r ≠ (q + 1) * (p - 1))
    (hx : X = p ^ 2 ∨ p ^ 4 ≤ X) (ha : (p - 1) * A + 1 = p * X)
    (hA : 0 < A) (hy : r ^ 2 ≤ Y) (hb : (r - 1) * B + 1 = r * Y)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (hf : s + 2 ≤ (q + 1) * X * Y - q * A * B)
    (hlo : s * ((q + 1) * X * Y - q * A * B) < (q + 1) * X * Y)
    (hi : (q + 1) * X * Y < (s + 1) * ((q + 1) * X * Y - q * A * B)) :
    p < 3 * (q + 1) ∧ r < 2 * p ^ 2 ∧
    s < (q + 1) * p ^ 2 * (r - 1) ∧
    ((p - q - 1) * r ≤ (q + 1) * (p - 1) → X = p ^ 2) := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hr1 : 0 < r - 1 := by omega
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hx2 : p ^ 2 ≤ X := by
    rcases hx with heq | hl
    · exact heq.ge
    · exact (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ p) (by decide : 2 ≤ 4)).trans hl
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hx2
  obtain ⟨hsmall,hrle⟩ := global_integers hq hp hr hs hg
  have hr2 : r < 2 * p ^ 2 := by
    have hv := mul_le_mul_of_nonneg_right (show 1 ≤ p - q - 1 by omega) hr0.le
    linarith only [hrle,hv,mul_lt_mul_of_pos_right hp (show 0 < p - 1 by omega),hp0]
  refine ⟨hsmall,hr2,?_⟩
  by_cases h : (p - q - 1) * r ≤ (q + 1) * (p - 1)
  · have hgap := pair_gap hp hr hs hq hx2 ha hy hb hf hi
    have hx1 : X = p ^ 2 := by
      rcases hx with heq | hl
      · exact heq
      have iden : (p - 1) * (r * ((q + 1) * X - q * A) - (q + 1) * X) =
          ((p - q - 1) * r - (q + 1) * (p - 1)) * X + q * r := by
        linear_combination -q * r * ha
      have hm := mul_le_mul_of_nonneg_left (show 1 ≤ r * ((q + 1) * X - q * A) -
        (q + 1) * X by omega) (show 0 ≤ p - 1 by omega)
      have hu := mul_le_mul_of_nonneg_right
        (show (p - q - 1) * r - (q + 1) * (p - 1) ≤ -1 by omega) hx0.le
      have hqp := mul_lt_mul_of_pos_right (show q < p by omega) hr0
      have hpr := mul_lt_mul_of_pos_left hr2 hp0
      have hpow := mul_le_mul_of_nonneg_right (show 2 ≤ p by omega) (show 0 ≤ p ^ 3 by positivity)
      exfalso
      linarith only [hm,iden,hu,hqp,hpr,hpow,hl,hp0,show 1 < p by omega]
    have hid : (r - 1) * ((q + 1) * X * Y - q * A * B) =
        (r * ((q + 1) * X - q * A) - (q + 1) * X) * Y + q * A := by
      linear_combination -q * A * hb
    refine ⟨?_,fun _ => hx1⟩
    have hle : Y ≤ (r - 1) * ((q + 1) * X * Y - q * A * B) := by
      rw [hid]
      linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ r * ((q + 1) * X - q * A) -
        (q + 1) * X by omega) hy0.le, mul_pos hq0 hA]
    rw [← hx1]
    apply lt_of_mul_lt_mul_right _ hy0.le
    linarith only [mul_le_mul_of_nonneg_left hle hs0.le, mul_lt_mul_of_pos_left hlo hr1]
  · refine ⟨?_,fun h' => False.elim (h h')⟩
    have hs₁ := mul_le_mul_of_nonneg_right
      (show 1 ≤ (p - q - 1) * r - (q + 1) * (p - 1) by omega) hs0.le
    have hs₂ : s < (q + 1) * (p - 1) * (r - 1) := by linarith only [hg,hs₁]
    apply hs₂.trans_le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (p - 1),hp0] : p - 1 ≤ p ^ 2) (by omega)) hr1.le

-- Compare I. A. N. Shnoudi, On the Almost Perfect Number Conjecture, section 7.
-- All bounds here allow an arbitrary odd q, with no restriction on the factorization of q+1.

lemma first_small {p r s q X Y Z A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s) (hq : 0 < q)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    X < 3 * q * r * s ∨ Y < 3 * q * p * s ∨ Z < 3 * q * p * r := by
  let d := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  have hd : 1 ≤ d := by dsimp only [d]; omega
  have hpoly : d * X * Y * Z =
      q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z) -
      q * (p * X + r * Y + s * Z - 1) - (p - 1) * (r - 1) * (s - 1) := by
    dsimp only [d]
    linear_combination -(p - 1) * (r - 1) * (s - 1) * he -
      q * (r - 1) * B * (s - 1) * C * ha -
      q * (p * X - 1) * (s - 1) * C * hb -
      q * (p * X - 1) * (r * Y - 1) * hc
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hsub : 0 < q * (p * X + r * Y + s * Z - 1) :=
    mul_pos hq (by have := mul_pos hp0 hx; have := mul_pos hr0 hy; have := mul_pos hs0 hz; omega)
  have hsub' : 0 < (p - 1) * (r - 1) * (s - 1) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  by_contra! hn
  linarith only [hpoly,hsub,hsub',mul_le_mul_of_nonneg_right hd (show 0 ≤ X * Y * Z by positivity),
    mul_le_mul_of_nonneg_right hn.1 (show 0 ≤ Y * Z by positivity),
    mul_le_mul_of_nonneg_right hn.2.1 (show 0 ≤ X * Z by positivity),
    mul_le_mul_of_nonneg_right hn.2.2 (show 0 ≤ X * Y by positivity)]

lemma second_small {r s L K Y Z B C : ℤ}
    (hr : 1 < r) (hs : 1 < s) (hk : 0 < K)
    (hy : r ≤ Y) (hz : s ≤ Z)
    (hb : (r - 1) * B + 1 = r * Y) (hc : (s - 1) * C + 1 = s * Z)
    (he : L * Y * Z = K * B * C + 1) :
    Y < 2 * K * s ∨ Z < 2 * K * r := by
  let H := K * r * s - L * (r - 1) * (s - 1)
  have hj : H * Y * Z = K * (r * Y + s * Z - 1) - (r - 1) * (s - 1) := by
    dsimp only [H]
    linear_combination -(r - 1) * (s - 1) * he -
      K * (s - 1) * C * hb - K * (r * Y - 1) * hc
  have hy0 : 0 < Y := by omega
  have hz0 : 0 < Z := by omega
  have hpos : (r - 1) * (s - 1) < r * Y + s * Z - 1 := by
    nlinarith only [sq_nonneg (r - s), sq_nonneg r, sq_nonneg s, hr, hs,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ r by omega),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ s by omega)]
  have ht : 0 < (r - 1) * (s - 1) := mul_pos (by omega) (by omega)
  have hu := mul_le_mul_of_nonneg_right (show 1 ≤ K by omega)
    (show 0 ≤ r * Y + s * Z - 1 by omega)
  have hp : 0 < H := by
    by_contra! hn
    linarith only [hj,hpos,hu,mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ Y * Z by positivity)]
  by_contra! hn
  linarith only [hj,hk,ht,mul_le_mul_of_nonneg_right (show 1 ≤ H by omega)
    (show 0 ≤ Y * Z by positivity),mul_le_mul_of_nonneg_right hn.1 hz0.le,
    mul_le_mul_of_nonneg_right hn.2 hy0.le]

lemma last_small {s L K Z C : ℤ} (hs : 0 < s) (hne : L ≠ s)
    (hc : Z < C) (hz : 0 < Z) (hk : 0 < K)
    (hg : (s - 1) * C + 1 = s * Z) (he : L * Z = K * C + 1) :
    Z < L := by
  have hpos := pos_component hne hc hz hk hg he
  have hl := (component_id hg he).1
  linarith only [hl,hs,hc,mul_le_mul_of_nonneg_right
    (show 1 ≤ L - s * (L - K) by omega) (show 0 ≤ C by omega)]

-- Elementary bounds on the three exponents.

lemma cap_ladder {M T X Y Z : ℤ} (hm : 1 ≤ M) (ht : 1 ≤ T)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hmin : X < T ∨ Y < T ∨ Z < T)
    (hpairX : Y < T * X ∨ Z < T * X)
    (hpairY : X < T * Y ∨ Z < T * Y)
    (hpairZ : X < T * Z ∨ Y < T * Z)
    (hX : X < M * Y * Z) (hY : Y < M * X * Z) (hZ : Z < M * X * Y) :
    X < M * T ^ 3 ∧ Y < M * T ^ 3 ∧ Z < M * T ^ 3 := by
  have hsmall {x y z : ℤ} (hx₁ : x < T) (hy₁ : y < T * x)
      (hy₂ : 0 < y) (hlt : z < M * x * y) :
      x < M * T ^ 3 ∧ y < M * T ^ 3 ∧ z < M * T ^ 3 := by
    have ht0 : 0 < T := by omega
    have hm0 : 0 < M := by omega
    have hty : y < T ^ 2 := by
      rw [sq]
      exact hy₁.trans (mul_lt_mul_of_pos_left hx₁ ht0)
    have hc : T ^ 2 ≤ M * T ^ 3 :=
      (pow_le_pow_right₀ ht (by decide : 2 ≤ 3)).trans
        (le_mul_of_one_le_left (by positivity) hm)
    refine ⟨hx₁.trans_le ((le_self_pow₀ ht (by decide : 2 ≠ 0)).trans hc), hty.trans_le hc, hlt.trans_le ?_⟩
    calc
      M * x * y ≤ M * T * T ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_left hx₁.le hm0.le)
        hty.le hy₂.le (by positivity)
      _ = _ := by ring
  rcases hmin with hx₁ | hy₁ | hz₁
  · rcases hpairX with h₂ | h₂
    · exact hsmall hx₁ h₂ hy hZ
    · exact (hsmall hx₁ h₂ hz hY).imp_right And.symm
  · rcases hpairY with h₂ | h₂
    · obtain ⟨a,b,c⟩ := hsmall hy₁ h₂ hx (show Z < M * Y * X by linarith only [hZ])
      exact ⟨b,a,c⟩
    · obtain ⟨a,b,c⟩ := hsmall hy₁ h₂ hz hX
      exact ⟨c,a,b⟩
  · rcases hpairZ with h₂ | h₂
    · obtain ⟨a,b,c⟩ := hsmall hz₁ h₂ hx (show Y < M * Z * X by linarith only [hY])
      exact ⟨b,c,a⟩
    · obtain ⟨a,b,c⟩ := hsmall hz₁ h₂ hy (show X < M * Z * Y by linarith only [hX])
      exact ⟨c,b,a⟩

lemma small_from_pair {q p r s X Y Z A B C : ℤ}
    (hr : 1 < r) (hs : 1 < s) (hq : 0 < q) (hx : 0 < X)
    (hA : 0 < A) (ha : A ≤ 2 * X)
    (hy : r ≤ Y) (hz : s ≤ Z)
    (hb : (r - 1) * B + 1 = r * Y) (hc : (s - 1) * C + 1 = s * Z)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1)
    (hp : r * s ≤ p) :
    Y < 3 * q * p * X ∨ Z < 3 * q * p * X := by
  have hbnd (u : ℤ) (hu : 0 < u) (h : 2 * u ≤ p) : 2 * (q * A) * u ≤ 3 * q * p * X := by
    have h₁ := mul_le_mul_of_nonneg_right ha (show 0 ≤ q * u by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ q * X by positivity)
    linarith only [h₁,h₂,show 0 < q * u * X by positivity]
  rcases second_small hr hs (mul_pos hq hA) hy hz hb hc he with h | h
  · left
    exact h.trans_le (hbnd s (by omega)
      ((mul_le_mul_of_nonneg_right (show 2 ≤ r by omega) (by omega)).trans hp))
  · right
    exact h.trans_le (hbnd r (by omega) (by
      rw [mul_comm 2]
      exact (mul_le_mul_of_nonneg_left (show 2 ≤ s by omega) (by omega)).trans hp))

lemma basic_size {p X A : ℤ} (hp : 1 < p) (hx : p ^ 2 ≤ X)
    (ha : (p - 1) * A + 1 = p * X) :
    p ≤ X ∧ X < A ∧ p + 1 ≤ A - X ∧ A ≤ 2 * X := by
  have hp' : 0 < p - 1 := by omega
  have h₁ : p ≤ X := by nlinarith only [hp,hx]
  have h₂ : p + 1 ≤ A - X := by
    apply le_of_mul_le_mul_left _ hp'
    linarith only [ha,hx]
  refine ⟨h₁, by omega, h₂, ?_⟩
  apply le_of_mul_le_mul_left _ hp'
  linarith only [ha, mul_nonneg (show 0 ≤ p - 2 by omega) (show 0 ≤ X by omega)]

lemma neq_pair {p r q : ℤ} (hp : Odd p) (hr : Odd r) (hq : Odd q) :
    (p - q - 1) * r ≠ (q + 1) * (p - 1) := by
  have h₁ : Odd (p - q - 1) := by
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    exact ⟨i - j - 1, by omega⟩
  intro h
  have he : Even ((p - q - 1) * r) := by
    rw [h]
    exact hq.add_one.mul_right _
  obtain ⟨u, hu⟩ := h₁.mul hr
  obtain ⟨v, hv⟩ := he
  omega

lemma level_ne {q s : ℤ} (hq : Odd q) (hs : Odd s) (X Y : ℤ) :
    (q + 1) * X * Y ≠ s := by
  intro h
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := (hq.add_one.mul_right X).mul_right Y
  omega

set_option maxHeartbeats 800000 in
lemma all_bounds {p r s q X Y Z A B C : ℤ}
    (hp : q + 1 < p) (hr : p < r) (hs : r < s) (hq : 3 < q)
    (hop : Odd p) (hor : Odd r) (hos : Odd s) (hoq : Odd q)
    (hx : X = p ^ 2 ∨ p ^ 4 ≤ X) (hy : r ^ 2 ≤ Y) (hz : s ^ 2 ≤ Z)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    p < 3 * (q + 1) ∧ r < 2 * p ^ 2 ∧ s < (q + 1) * p ^ 2 * (r - 1) ∧
    ((p - q - 1) * r ≤ (q + 1) * (p - 1) → X = p ^ 2) ∧
    X < (q + 1) * (3 * q * r * s) ^ 3 ∧ Y < (q + 1) * (3 * q * r * s) ^ 3 ∧
    Z < (q + 1) * (3 * q * r * s) ^ 3 := by
  have hq0 : 0 < q := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hx2 : p ^ 2 ≤ X := by
    rcases hx with heq | hl
    · exact heq.ge
    · exact (pow_le_pow_right₀ hp1.le (by decide : 2 ≤ 4)).trans hl
  obtain ⟨hpx,hxa,_,hax⟩ := basic_size hp1 hx2 ha
  obtain ⟨hry,hyb,_,hby⟩ := basic_size hr1 hy hb
  obtain ⟨hsz,hzc,hcz,hcz'⟩ := basic_size hs1 hz hc
  have hx0 : 0 < X := hp0.trans_le hpx
  have hy0 : 0 < Y := hr0.trans_le hry
  have hz0 : 0 < Z := hs0.trans_le hsz
  have hA : 0 < A := hx0.trans hxa
  have hB : 0 < B := hy0.trans hyb
  have hC : 0 < C := hz0.trans hzc
  have hxy : (q + 1) * X * Y * Z = q * A * B * C + 1 := he
  have hxz : (q + 1) * X * Z * Y = q * A * C * B + 1 := by linarith only [he]
  have hyz : (q + 1) * Y * Z * X = q * B * C * A + 1 := by linarith only [he]
  have hab := mul_pos (mul_pos hq0 hA) hB
  have hD := pos_component (level_ne hoq hos X Y) hzc hz0 hab hc hxy
  obtain ⟨hf,hlo,hi,_⟩ := component_interval hs1 hcz hc hxy hD
  obtain ⟨hp',hr',hs',hcase⟩ := second_window hp hr hs hq (neq_pair hop hor hoq)
    hx ha hA hy hb hg hf hlo hi
  refine ⟨hp',hr',hs',hcase,?_⟩
  have hX := last_small hp0 (level_ne hoq hop Y Z) hxa hx0
    (mul_pos (mul_pos hq0 hB) hC) ha hyz
  have hY := last_small hr0 (level_ne hoq hor X Z) hyb hy0
    (mul_pos (mul_pos hq0 hA) hC) hb hxz
  have hZ := last_small hs0 (level_ne hoq hos X Y) hzc hz0 hab hc hxy
  have hpr : p * r ≤ r * s := by
    rw [mul_comm p]
    exact mul_le_mul_of_nonneg_left (hr.trans hs).le hr0.le
  have hps : p * s ≤ r * s := mul_le_mul_of_nonneg_right hr.le hs0.le
  have hmin : X < 3 * q * (r * s) ∨ Y < 3 * q * (r * s) ∨ Z < 3 * q * (r * s) := by
    rcases first_small hp1 hr hs hq0 hx0 hy0 hz0 ha hb hc hg he with h | h | h
    · left; linarith only [h]
    · right; left; linarith only [h,mul_le_mul_of_nonneg_left hps (show 0 ≤ 3 * q by positivity)]
    · right; right; linarith only [h,mul_le_mul_of_nonneg_left hpr (show 0 ≤ 3 * q by positivity)]
  rw [mul_assoc (3 * q) r s]
  have hT : 0 < 3 * q * (r * s) := by positivity
  refine cap_ladder (by omega) (by omega) hx0 hy0 hz0 hmin ?_ ?_ ?_ hX hY hZ
  · exact small_from_pair hr1 hs1 hq0 hx0 hA hax hry hsz hb hc he le_rfl
  · have h' : (q + 1) * Y * X * Z = q * B * A * C + 1 := by linarith only [he]
    exact small_from_pair hp1 hs1 hq0 hy0 hB hby hpx hsz ha hc h' hps
  · have h' : (q + 1) * Z * X * Y = q * C * A * B + 1 := by linarith only [he]
    exact small_from_pair hp1 hr1 hq0 hz0 hC hcz' hpx hry ha hb h' hpr

lemma cap_polynomial {p q r s : ℤ} (hq : 3 < q) (hp : q + 1 < p)
    (hr : p < r) (hs : r < s) (hr' : r < 2 * p ^ 2)
    (hs' : s < (q + 1) * p ^ 2 * (r - 1)) :
    (q + 1) * (3 * q * r * s) ^ 3 < p ^ 30 := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hs₂ : s < 2 * p ^ 5 := by
    apply hs'.trans_le
    calc
      (q + 1) * p ^ 2 * (r - 1) ≤ p * p ^ 2 * (2 * p ^ 2) := by gcongr <;> omega
      _ = 2 * p ^ 5 := by ring
  have ht : 3 * q * r * s ≤ 12 * p ^ 8 := by
    calc
      3 * q * r * s ≤ 3 * p * (2 * p ^ 2) * (2 * p ^ 5) := by gcongr; omega
      _ = 12 * p ^ 8 := by ring
  calc
    (q + 1) * (3 * q * r * s) ^ 3 ≤ p * (12 * p ^ 8) ^ 3 := by gcongr
    _ = 1728 * p ^ 25 := by ring
    _ < p ^ 5 * p ^ 25 := by
      have h5 : (6 : ℤ) ^ 5 ≤ p ^ 5 := by gcongr; omega
      exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) h5) (by positivity)
    _ = p ^ 30 := by ring

lemma small_exponent {p t : ℤ} {a : ℕ} (hp : 1 < p) (ht : p ≤ t)
    (hle : (t ^ a) ^ 2 < p ^ 30) : a ≤ 14 := by
  by_contra! hab
  rw [← pow_mul] at hle
  exact hle.not_ge ((pow_le_pow_left₀ (by omega : 0 ≤ p) ht 30).trans
    (pow_le_pow_right₀ (by omega) (by omega : 30 ≤ a * 2)))

lemma recover {q s L K Z C : ℤ} {c : ℕ} (hw : Z = (s ^ c) ^ 2) (hq : Odd q)
    (hs : 1 < s) (hs' : Odd s) (hc : s + 1 ≤ C - Z) (hz : 0 < Z)
    (hk : 0 < K) (hl : (q + 1) ∣ L)
    (hg : (s - 1) * C + 1 = s * Z) (he : L * Z = K * C + 1) :
    let F := L - K
    let D := L % F
    0 < F ∧ s = L / F ∧ 0 < D ∧ D * (s + 1) < F ∧
      D * (s + 1) ∣ F - 1 ∧ Z = 1 + (s - 1) * ((F - 1) / D) := by
  have hne : L ≠ s := by
    obtain ⟨w, hw⟩ := hl
    simpa only [hw,mul_one] using level_ne hq hs' w 1
  have hd := pos_component hne (by omega) hz hk hg he
  obtain ⟨hfl,hi,hj,hdlt⟩ := component_interval hs hc hg he hd
  have hf : 0 < L - K := by omega
  have hdiv : L / (L - K) = s := by
    exact (Int.ediv_eq_iff_of_pos hf).mpr ⟨hi.le, by linarith only [hj]⟩
  have hmod : L % (L - K) = L - s * (L - K) := by
    rw [Int.emod_def,hdiv,mul_comm (L - K)]
  have hcalc := (component_id hg he).2
  dsimp only
  rw [hmod]
  refine ⟨hf,hdiv.symm,hd,hdlt,?_,?_⟩
  · have hws : s + 1 ∣ C - Z := by
      have hsq : s ^ 2 - 1 ∣ Z - 1 := by
        rw [hw, ← pow_mul, mul_comm c, pow_mul]
        exact sub_one_dvd_pow_sub_one (s ^ 2) c
      obtain ⟨u,hu⟩ := hsq
      refine ⟨u, ?_⟩
      apply mul_left_cancel₀ (show s - 1 ≠ 0 by omega)
      linear_combination hg + hu
    rw [show L - K - 1 = (L - s * (L - K)) * (C - Z) by omega]
    exact mul_dvd_mul_left _ hws
  · rw [show L - K - 1 = (L - s * (L - K)) * (C - Z) by omega,
      Int.mul_ediv_cancel_left _ hd.ne']
    linarith only [hg]

-- The two smaller primes and their exponents determine the third prime and its power.

lemma positive_square {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (p : ℤ) ^ 2 ≤ ((p : ℤ) ^ a) ^ 2 := by
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

lemma geometric_formula {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (sigma 1 ((p ^ a) ^ 2) : ℤ) =
      ((p : ℤ) * ((p : ℤ) ^ a) ^ 2 - 1) / ((p : ℤ) - 1) := by
  have hp' := hp.two_le
  have h := OMA.R_mo_235576_R2.geometric_int hp a
  have ha : (p : ℤ) * ((p : ℤ) ^ a) ^ 2 - 1 =
      ((p : ℤ) - 1) * (sigma 1 ((p ^ a) ^ 2) : ℤ) := by omega
  rw [ha,Int.mul_ediv_cancel_left _ (by omega)]

lemma quotient_sign {q P A : ℤ} (hq : Prime q)
    (he : (q + 1) * P ^ 2 = q * A + 1) : q ∣ P - 1 ∨ q ∣ P + 1 := by
  apply hq.dvd_or_dvd
  exact ⟨A - P ^ 2,by linear_combination he⟩

set_option maxHeartbeats 900000 in
lemma necessary {p r s q a b c : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (hq3 : 3 < q) (hqp : q + 1 < p) (hpr : p < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (h : ((p : ℤ) ^ a) ^ 2 *
      ((p : ℤ) * q * ((sigma 1 ((r ^ b) ^ 2) : ℤ) * (sigma 1 ((s ^ c) ^ 2) : ℤ)) -
        ((q : ℤ) + 1) * ((p : ℤ) - 1) * (((r : ℤ) ^ b) ^ 2 * ((s : ℤ) ^ c) ^ 2)) =
        (q : ℤ) * ((sigma 1 ((r ^ b) ^ 2) : ℤ) * (sigma 1 ((s ^ c) ^ 2) : ℤ)) - ((p : ℤ) - 1)) :
    p < 3 * (q + 1) ∧ (p - q - 1) * r < 2 * (q + 1) * (p - 1) ∧
    s < (q + 1) * p ^ 2 * (r - 1) ∧ a ≤ 14 ∧ b ≤ 14 ∧ c ≤ 14 ∧
    ((p - q - 1) * r ≤ (q + 1) * (p - 1) → a = 1) ∧
    let X := ((p : ℤ) ^ a) ^ 2
    let Y := ((r : ℤ) ^ b) ^ 2
    let A := ((p : ℤ) * X - 1) / ((p : ℤ) - 1)
    let B := ((r : ℤ) * Y - 1) / ((r : ℤ) - 1)
    let L := ((q : ℤ) + 1) * X * Y
    let F := L - (q : ℤ) * A * B
    let D := L % F
    0 < F ∧ (s : ℤ) = L / F ∧ 0 < D ∧ D * (s + 1 : ℤ) < F ∧
      D * (s + 1 : ℤ) ∣ F - 1 ∧ ((s : ℤ) ^ c) ^ 2 =
      1 + ((s : ℤ) - 1) * ((F - 1) / D) ∧
    ((q : ℤ) ∣ (p : ℤ) ^ a * (r : ℤ) ^ b * (s : ℤ) ^ c - 1 ∨
     (q : ℤ) ∣ (p : ℤ) ^ a * (r : ℤ) ^ b * (s : ℤ) ^ c + 1) := by
  have hqz : (3 : ℤ) < q := by omega
  have hpz : (q : ℤ) + 1 < p := by omega
  have hrz : (p : ℤ) < r := by omega
  have hsz : (r : ℤ) < s := by omega
  have hoq : Odd (q : ℤ) := (hq.odd_of_ne_two (by omega)).natCast
  have hop : Odd (p : ℤ) := (hp.odd_of_ne_two (by omega)).natCast
  have hor : Odd (r : ℤ) := (hr.odd_of_ne_two (by omega)).natCast
  have hos : Odd (s : ℤ) := (hs.odd_of_ne_two (by omega)).natCast
  have hp1 : 1 < (p : ℤ) := by omega
  have hr1 : 1 < (r : ℤ) := by omega
  have hs1 : 1 < (s : ℤ) := by omega
  have hga := OMA.R_mo_235576_R2.geometric_int hp a
  have hgb := OMA.R_mo_235576_R2.geometric_int hr b
  have hgc := OMA.R_mo_235576_R2.geometric_int hs c
  have he := triple_balance hp1 hga h
  have hx := positive_square hp ha
  have hy := positive_square hr hb
  have hz := positive_square hs hc
  have hx' : ((p : ℤ) ^ a) ^ 2 = (p : ℤ) ^ 2 ∨ (p : ℤ) ^ 4 ≤ ((p : ℤ) ^ a) ^ 2 := by
    by_cases h1 : a = 1
    · left; rw [h1,pow_one]
    · right; rw [← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
  zify [show 1 ≤ p by omega,show 1 ≤ r by omega,show 1 ≤ s by omega] at hg
  obtain ⟨hp',hr',hs',hxy,hx',hy',hz'⟩ :=
    all_bounds hpz hrz hsz hqz hop hor hos hoq hx' hy hz hga hgb hgc hg he
  have hcap := cap_polynomial hqz hpz hrz hsz hr' hs'
  have ha' := small_exponent hp1 le_rfl (hx'.trans hcap)
  have hb' := small_exponent hp1 hrz.le (hy'.trans hcap)
  have hc' := small_exponent hp1 (hrz.trans hsz).le (hz'.trans hcap)
  refine ⟨by omega,?_,?_,ha',hb',hc',?_,?_⟩
  · have hl := (global_integers hqz hpz hrz hsz hg).2
    zify [show q ≤ p by omega,show 1 ≤ p - q by omega,show 1 ≤ p by omega]
    exact hl
  · zify [show 1 ≤ r by omega]; exact hs'
  · intro hcond
    zify [show q ≤ p by omega,show 1 ≤ p - q by omega,show 1 ≤ p by omega] at hcond
    have haeq := hxy hcond
    rw [← pow_mul] at haeq
    have := (pow_right_strictMono₀ hp1).injective haeq
    omega
  · obtain ⟨hxp,hxa,_,_⟩ := basic_size hp1 hx hga
    obtain ⟨hyr,hyb,_,_⟩ := basic_size hr1 hy hgb
    obtain ⟨hzs,_,hcz,_⟩ := basic_size hs1 hz hgc
    have hrec := recover (c := c) rfl hoq hs1 hos hcz (by omega)
      (mul_pos (mul_pos (show 0 < (q : ℤ) by omega)
        (show 0 < (sigma 1 ((p ^ a) ^ 2) : ℤ) by omega))
        (show 0 < (sigma 1 ((r ^ b) ^ 2) : ℤ) by omega))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hgc he
    dsimp only at hrec ⊢
    rw [← geometric_formula hp a,← geometric_formula hr b]
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hrec
    refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
    apply quotient_sign (Nat.prime_iff_prime_int.mp hq)
      (A := (sigma 1 ((p ^ a) ^ 2) : ℤ) * (sigma 1 ((r ^ b) ^ 2) : ℤ) *
        (sigma 1 ((s ^ c) ^ 2) : ℤ))
    linear_combination he

-- Refining the exponent bounds.

lemma fourth_floor {q p : ℤ} (hq : 5 ≤ q) (hp : q + 1 < p) :
    15 * q ^ 2 * (q + 1) < p ^ 4 := by
  have ht : 0 ≤ q - 5 := by omega
  calc
    15 * q ^ 2 * (q + 1) < (q + 2) ^ 4 := by
      have h : (q + 2) ^ 4 - 15 * q ^ 2 * (q + 1) =
          (q - 5) ^ 4 + 13 * (q - 5) ^ 3 + 54 * (q - 5) ^ 2 + 97 * (q - 5) + 151 := by ring
      rw [← sub_pos,h]
      positivity
    _ ≤ p ^ 4 := pow_le_pow_left₀ (by omega) (by omega) _

set_option maxHeartbeats 1200000 in
lemma no_eighth {q i j s X Y Z : ℤ}
    (hq : 5 ≤ q) (hi : q + 1 < i) (hj : q + 1 < j)
    (his : i < s) (hjs : j < s)
    (hxi : X = i ^ 2 ∨ i ^ 4 ≤ X)
    (hyj : Y ≤ j ^ 4 ∨ j ^ 6 ≤ Y)
    (hx : 0 < X) (hy : 0 < Y)
    (h₁ : X < 3 * q * j * s)
    (h₂ : Y < 2 * (q + 1) * X * s ∨ Z < 2 * (q + 1) * X * j)
    (h₃ : Z < (q + 1) * X * Y) (hz : s ^ 8 ≤ Z) : False := by
  have hq0 : 0 < q := by omega
  have hi0 : 0 < i := by omega
  have hj0 : 0 < j := by omega
  have hs0 : 0 < s := by omega
  have hq1 : 0 < q + 1 := by omega
  have hv : Y < 2 * (q + 1) * X * s := by
    refine h₂.resolve_right (fun ht => ?_)
    have hsm : 2 * (q + 1) * X * j ≤ s ^ 8 := by
      calc
        2 * (q + 1) * X * j ≤ 2 * s * (3 * s * s * s) * s := by
          have hxx : X ≤ 3 * s * s * s := h₁.le.trans (by gcongr; omega)
          gcongr; omega
        _ = 6 * s ^ 5 := by ring
        _ ≤ s ^ 3 * s ^ 5 :=
          mul_le_mul_of_nonneg_right ((show (6 : ℤ) ≤ s by omega).trans
            (le_self_pow₀ (by omega) (by decide : 3 ≠ 0))) (by positivity)
        _ = _ := by ring
    exact ht.not_ge (hsm.trans hz)
  have h₇ : s ^ 7 < 2 * (q + 1) ^ 2 * X ^ 2 := by
    apply lt_of_mul_lt_mul_right _ hs0.le
    linarith only [hz,h₃,mul_lt_mul_of_pos_left hv (show 0 < (q + 1) * X by positivity)]
  have hxl : 15 * q ^ 2 * (q + 1) < X := by
    rcases hxi with he | he
    · have hv' : 2 * (q + 1) ^ 2 * X ^ 2 ≤ s ^ 7 := by
        rw [he]
        calc
          2 * (q + 1) ^ 2 * (i ^ 2) ^ 2 ≤ s * s ^ 2 * (s ^ 2) ^ 2 := by gcongr <;> omega
          _ = _ := by ring
      exact (h₇.not_ge hv').elim
    · exact (fourth_floor hq hi).trans_le he
  rcases hyj with hsmall | hlarge
  · have hv' : s ^ 2 < 3 * q * (q + 1) := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ s ^ 6 by positivity)
      calc
        s ^ 2 * s ^ 6 = s ^ 8 := by ring
        _ < (q + 1) * X * Y := hz.trans_lt h₃
        _ ≤ (q + 1) * (3 * q * s * s) * s ^ 4 := by
          have hxx : X ≤ 3 * q * s * s := h₁.le.trans (by gcongr)
          have hyy : Y ≤ s ^ 4 := hsmall.trans (by gcongr)
          gcongr
        _ = _ := by ring
    have hc : X < 15 * q ^ 2 * (q + 1) := by
      calc
        X < 3 * q * j * s := h₁
        _ ≤ 3 * q * s * s := by gcongr
        _ = 3 * q * s ^ 2 := by ring
        _ < 3 * q * (3 * q * (q + 1)) := mul_lt_mul_of_pos_left hv' (by positivity)
        _ ≤ _ := by linarith only [show 0 < q ^ 2 * (q + 1) by positivity]
    exact hc.not_ge hxl.le
  · have hc : X ^ 5 < 1458 * q ^ 6 * (q + 1) * s ^ 7 := by
      apply lt_of_mul_lt_mul_right _ hx.le
      calc
        X ^ 5 * X = X ^ 6 := by ring
        _ ≤ (3 * q * j * s) ^ 6 := by gcongr
        _ = (3 * q * s) ^ 6 * j ^ 6 := by ring
        _ < (3 * q * s) ^ 6 * (2 * (q + 1) * X * s) :=
          mul_lt_mul_of_pos_left (hlarge.trans_lt hv) (by positivity)
        _ = _ := by ring
    have hc' : X ^ 3 < 2916 * q ^ 6 * (q + 1) ^ 3 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg X)
      linarith only [hc,mul_lt_mul_of_pos_left h₇ (show 0 < 1458 * q ^ 6 * (q + 1) by positivity)]
    have hlo : (15 * q ^ 2 * (q + 1)) ^ 3 ≤ X ^ 3 := by gcongr
    linarith only [hc',hlo,show 0 < q ^ 6 * (q + 1) ^ 3 by positivity]

lemma level_factor {p q X A : ℤ} (hq : 0 < q) (hp : q + 1 < p)
    (hx : p ^ 2 ≤ X) (ha : (p - 1) * A + 1 = p * X) : q * A < (q + 1) * X := by
  have h := (basic_size (by omega) hx ha).2.1
  linarith only [mul_lt_mul_of_pos_right (show q < p - 1 by omega) (sub_pos.mpr h),ha]

lemma high_or_low {a : ℕ} {p : ℤ} (hp : 1 ≤ p) :
    (p ^ a) ^ 2 ≤ p ^ 4 ∨ p ^ 6 ≤ (p ^ a) ^ 2 := by
  rw [← pow_mul]
  rcases le_or_gt a 2 with h | h
  · exact Or.inl (pow_le_pow_right₀ hp (by omega))
  · exact Or.inr (pow_le_pow_right₀ hp (by omega))

lemma first_or_high {a : ℕ} {p : ℤ} (ha : 0 < a) (hp : 1 ≤ p) :
    (p ^ a) ^ 2 = p ^ 2 ∨ p ^ 4 ≤ (p ^ a) ^ 2 := by
  by_cases h : a = 1
  · left; rw [h,pow_one]
  · right; rw [← pow_mul]; exact pow_le_pow_right₀ hp (by omega)

set_option maxHeartbeats 700000 in
lemma last_exponent {p r s q X Y Z A B C : ℤ} {a b c : ℕ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hos : Odd s)
    (ha : 0 < a) (hb : 0 < b)
    (hX : X = (p ^ a) ^ 2) (hY : Y = (r ^ b) ^ 2) (hZ : Z = (s ^ c) ^ 2)
    (hA : (p - 1) * A + 1 = p * X) (hB : (r - 1) * B + 1 = r * Y)
    (hC : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) : c ≤ 3 := by
  by_contra! hbig
  have hq0 : 0 < q := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hx : p ^ 2 ≤ X := by
    rw [hX, ← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
  have hy : r ^ 2 ≤ Y := by
    rw [hY, ← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
  have hz : s ^ 8 ≤ Z := by
    rw [hZ, ← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
  have hz' : s ^ 2 ≤ Z := (pow_le_pow_right₀ hs1.le (by decide : 2 ≤ 8)).trans hz
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx hA
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 hy hB
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 hz' hC
  have hx0 := hp0.trans_le hpx
  have hy0 := hr0.trans_le hry
  have hz0 := hs0.trans_le hsz
  have hqa := mul_pos hq0 (hx0.trans hxa)
  have hqb := mul_pos hq0 (hy0.trans hyb)
  have h₃ := last_small hs0 (level_ne hoq hos X Y) hzc hz0
    (mul_pos hqa (hy0.trans hyb)) hC he
  have he' : (q + 1) * Y * X * Z = q * B * A * C + 1 := by linarith only [he]
  rcases first_small hp1 hr hs hq0 hx0 hy0 hz0 hA hB hC hg he with h1 | h1 | h1
  · have h₂ := second_small hr1 hs1 hqa hry hsz hB hC he
    have hk := level_factor hq0 hp hx hA
    refine no_eighth hq hp (hp.trans hr) (hr.trans hs) hs
      (by rw [hX]; exact first_or_high ha hp1.le) (by rw [hY]; exact high_or_low hr1.le) hx0 hy0 h1 ?_ h₃ hz
    rcases h₂ with h₂ | h₂
    · left; linarith only [h₂,mul_lt_mul_of_pos_right hk hs0]
    · right; linarith only [h₂,mul_lt_mul_of_pos_right hk hr0]
  · have h₂ := second_small hp1 hs1 hqb hpx hsz hA hC he'
    have hk := level_factor hq0 (hp.trans hr) hy hB
    have h₃' : Z < (q + 1) * Y * X := by linarith only [h₃]
    refine no_eighth hq (hp.trans hr) hp hs (hr.trans hs)
      (by rw [hY]; exact first_or_high hb hr1.le) (by rw [hX]; exact high_or_low hp1.le) hy0 hx0 h1 ?_ h₃' hz
    rcases h₂ with h₂ | h₂
    · left; linarith only [h₂,mul_lt_mul_of_pos_right hk hs0]
    · right; linarith only [h₂,mul_lt_mul_of_pos_right hk hp0]
  · have hv : 3 * q * p * r ≤ s ^ 8 := by
      calc
        3 * q * p * r ≤ s * s * s * s := by gcongr <;> omega
        _ = s ^ 4 := by ring
        _ ≤ s ^ 8 := pow_le_pow_right₀ hs1.le (by decide)
    exact h1.not_ge (hv.trans hz)

lemma strong_window {p r s q X : ℤ} (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r)
    (hs : r < s)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (hcase : (p - q - 1) * r ≤ (q + 1) * (p - 1) → X = p ^ 2)
    (hX : p ^ 4 ≤ X) :
    s < (q + 1) * (p - 1) * r ∧ s < p ^ 2 * r ∧ r * s < p ^ 6 := by
  let u := (q + 1) * (p - 1)
  let g := (p - q - 1) * r - u
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hu : 0 < u := mul_pos (by omega) (by omega)
  have hug : g < u := by
    have h := (global_integers (by omega) hp hr hs hg).2
    dsimp only [u,g]
    linarith only [h]
  have hg1 : 1 ≤ g := by
    by_contra! hh
    have hle : (p - q - 1) * r ≤ u := by dsimp only [g] at hh; omega
    have hlt : p ^ 2 < p ^ 4 := pow_lt_pow_right₀ (by omega) (by decide)
    exact hlt.not_ge (hX.trans (hcase hle).le)
  have hg0 : 0 < g := by omega
  have hgs : g * s < u * r := by
    dsimp only [g,u] at *
    linarith only [hg,hu]
  have hs' : s < u * r :=
    (le_mul_of_one_le_left hs0.le hg1).trans_lt hgs
  have hu2 : u < p ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp (by omega) (by omega) hp0
  have hr' : r ≤ u + g := by
    have hh := le_mul_of_one_le_left hr0.le (show 1 ≤ p - q - 1 by omega)
    dsimp only [g]
    linarith only [hh]
  have hv : r ^ 2 ≤ g * (p ^ 2) ^ 2 := by
    calc
      r ^ 2 ≤ (u + g) ^ 2 := by gcongr
      _ ≤ g * (u + 1) ^ 2 := by
        have hh : g ≤ u ^ 2 :=
          hug.le.trans (le_self_pow₀ (by omega) (by decide : 2 ≠ 0))
        linarith only [mul_nonneg (sub_nonneg.mpr hg1) (sub_nonneg.mpr hh)]
      _ ≤ g * (p ^ 2) ^ 2 := by gcongr; omega
  refine ⟨hs',hs'.trans (mul_lt_mul_of_pos_right hu2 hr0),?_⟩
  apply lt_of_mul_lt_mul_left _ hg0.le
  calc
    g * (r * s) = g * s * r := by ring
    _ < u * r * r := mul_lt_mul_of_pos_right hgs hr0
    _ = u * r ^ 2 := by ring
    _ ≤ p ^ 2 * (g * (p ^ 2) ^ 2) := by gcongr
    _ = g * p ^ 6 := by ring

lemma middle_square {p r s X Y : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s)
    (hss : s < p ^ 3 * r)
    (hss' : p ^ 4 ≤ X → s < p ^ 2 * r)
    (ht : X = p ^ 2 ∨ X = p ^ 4 ∨ p ^ 6 ≤ X)
    (hx : X < 3 * p * r * s) (hy : Y < p * X * s ^ 2) :
    Y < r ^ 12 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have h12 : r ^ 11 ≤ r ^ 12 := pow_le_pow_right₀ (by omega) (by decide)
  refine hy.trans_le ?_
  rcases ht with he | he | he
  · rw [he]
    calc
      p * p ^ 2 * s ^ 2 ≤ r * r ^ 2 * (r ^ 3 * r) ^ 2 := by
        have h : s ≤ r ^ 3 * r := hss.le.trans (by gcongr)
        gcongr
      _ = r ^ 11 := by ring
      _ ≤ _ := h12
  · have h : s ≤ r ^ 2 * r := (hss' he.ge).le.trans (by gcongr)
    rw [he]
    calc
      p * p ^ 4 * s ^ 2 ≤ r * r ^ 4 * (r ^ 2 * r) ^ 2 := by gcongr
      _ = r ^ 11 := by ring
      _ ≤ _ := h12
  · have h := hss' ((pow_le_pow_right₀ (by omega) (by decide : 4 ≤ 6)).trans he)
    have hx' : X ≤ 3 * p ^ 3 * r ^ 2 := by
      calc
        X ≤ 3 * p * r * (p ^ 2 * r) := hx.le.trans (by gcongr)
        _ = _ := by ring
    have hp3 : p ^ 3 ≤ 3 * r ^ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < p ^ 3 by positivity)
      linarith only [he,hx']
    have hc : 27 ≤ r ^ 2 := by nlinarith only [show 8 ≤ r by omega]
    calc
      p * X * s ^ 2 ≤ p * (3 * p ^ 3 * r ^ 2) * (p ^ 2 * r) ^ 2 := by gcongr
      _ = 3 * p ^ 2 * (p ^ 3) ^ 2 * r ^ 4 := by ring
      _ ≤ 3 * r ^ 2 * (3 * r ^ 2) ^ 2 * r ^ 4 := by gcongr
      _ = 27 * r ^ 10 := by ring
      _ ≤ r ^ 2 * r ^ 10 := by gcongr
      _ = _ := by ring

lemma middle_higher {r s X Y Z : ℤ} (hr : 8 ≤ r) (hs : r < s)
    (_hx : 0 < X) (hz : 0 < Z)
    (h₁ : X < 3 * r * r * s)
    (h₂ : Z < 2 * r * X * r)
    (h₃ : Y < r * X * Z) (h₄ : s ^ 4 ≤ Z) : Y < r ^ 12 := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hZ : Z ≤ 6 * r ^ 4 * s := by
    calc
      Z ≤ 2 * r * (3 * r * r * s) * r := h₂.le.trans (by gcongr)
      _ = _ := by ring
  have hs3 : s ^ 3 ≤ 6 * r ^ 4 := by
    apply le_of_mul_le_mul_right _ hs0
    linarith only [hZ,h₄]
  have hs2 : s ^ 2 ≤ 3 * r ^ 3 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    calc
      (s ^ 2) ^ 3 = (s ^ 3) ^ 2 := by ring
      _ ≤ (6 * r ^ 4) ^ 2 := by gcongr
      _ = 36 * r ^ 8 := by ring
      _ ≤ (27 * r) * r ^ 8 := by gcongr; omega
      _ = _ := by ring
  refine h₃.trans_le ?_
  calc
    r * X * Z ≤ r * (3 * r * r * s) * (6 * r ^ 4 * s) := by gcongr
    _ = 18 * r ^ 7 * s ^ 2 := by ring
    _ ≤ 18 * r ^ 7 * (3 * r ^ 3) := by gcongr
    _ = 54 * r ^ 10 := by ring
    _ ≤ r ^ 2 * r ^ 10 := by gcongr; nlinarith only [hr]
    _ = _ := by ring

set_option maxHeartbeats 700000 in
lemma middle_bound {p r s X Y Z : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s)
    (hss : s < p ^ 3 * r)
    (hss' : p ^ 4 ≤ X → s < p ^ 2 * r)
    (ht : X = p ^ 2 ∨ X = p ^ 4 ∨ p ^ 6 ≤ X)
    (hct : Z = s ^ 2 ∨ s ^ 4 ≤ Z)
    (hx : 0 < X) (hz : 0 < Z)
    (h₁ : X < 3 * p * r * s ∨ Y < 3 * p * p * s ∨ Z < 3 * p * p * r)
    (h₂ : Y < 2 * p * X * s ∨ Z < 2 * p * X * r)
    (h₂' : X < 2 * p * Z * r ∨ Y < 2 * p * Z * p)
    (h₃ : Y < p * X * Z) : Y < r ^ 12 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hr8 : 8 ≤ r := by omega
  have hs4 : s ≤ r ^ 4 := by
    calc
      s ≤ r ^ 3 * r := hss.le.trans (by gcongr)
      _ = _ := by ring
  have hr₂ : 18 ≤ r ^ 2 := by nlinarith only [hr8]
  have hb : 18 * r ^ 9 ≤ r ^ 12 := by
    calc
      18 * r ^ 9 ≤ r ^ 2 * r ^ 9 := by gcongr
      _ = r ^ 11 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  rcases h₁ with hu | hu | hu
  · have hX : X < 3 * r * r * s := hu.trans_le (by gcongr)
    rcases h₂ with hv | hv
    · refine hv.trans_le ?_
      calc
        2 * p * X * s ≤ 2 * r * (3 * r * r * s) * s := by gcongr
        _ = 6 * r ^ 3 * s ^ 2 := by ring
        _ ≤ r * r ^ 3 * (r ^ 4) ^ 2 := by gcongr; omega
        _ = _ := by ring
    · rcases hct with he | he
      · rw [he] at h₃
        exact middle_square hp hr hs hss hss' ht hu h₃
      · exact middle_higher hr8 hs hx hz hX (hv.trans_le (by gcongr)) (h₃.trans_le (by gcongr)) he
  · refine hu.trans_le ?_
    calc
      3 * p * p * s ≤ r * r * r * r ^ 4 := by gcongr; omega
      _ = r ^ 7 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  · have hZ : Z ≤ 3 * r ^ 3 := by
      calc
        Z ≤ 3 * r * r * r := hu.le.trans (by gcongr)
        _ = _ := by ring
    rcases h₂' with hv | hv
    · refine h₃.trans_le ?_
      calc
        p * X * Z ≤ r * (2 * r * (3 * r ^ 3) * r) * (3 * r ^ 3) := by
          have hX : X ≤ 2 * r * (3 * r ^ 3) * r := hv.le.trans (by gcongr)
          gcongr
        _ = 18 * r ^ 9 := by ring
        _ ≤ _ := hb
    · refine hv.trans_le ?_
      calc
        2 * p * Z * p ≤ r * r * (r * r ^ 3) * r := by
          have hZ' : Z ≤ r * r ^ 3 := hZ.trans (by gcongr; omega)
          gcongr; omega
        _ = r ^ 7 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

lemma first_square_last {q p r s X Y : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hss : s < (q + 1) * (p - 1) * r) (hrs : r * s < p ^ 6)
    (ht : Y = r ^ 2 ∨ r ^ 4 ≤ Y)
    (_hy : 0 < Y) (h₁ : Y < 3 * q * p * s) (h₃ : X < (q + 1) * Y * s ^ 2) :
    X < p ^ 14 := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp' : 0 < p - 1 := by omega
  refine h₃.trans_le ?_
  rcases ht with h | h
  · rw [h]
    calc
      (q + 1) * r ^ 2 * s ^ 2 = (q + 1) * (r * s) ^ 2 := by ring
      _ ≤ p * (p ^ 6) ^ 2 := by gcongr
      _ = p ^ 13 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  · have hr3 : r ^ 3 ≤ 3 * q * p * ((q + 1) * (p - 1)) := by
      apply le_of_mul_le_mul_right _ hr0
      calc
        r ^ 3 * r = r ^ 4 := by ring
        _ ≤ 3 * q * p * s := h.trans h₁.le
        _ ≤ 3 * q * p * ((q + 1) * (p - 1) * r) := by gcongr
        _ = _ := by ring
    have hu : 9 * q ^ 2 * (q + 1) ≤ p ^ 4 := by
      linarith only [fourth_floor hq hp,show 0 < q ^ 2 * (q + 1) by positivity]
    calc
      (q + 1) * Y * s ^ 2 ≤ (q + 1) * (3 * q * p * s) * s ^ 2 := by gcongr
      _ = 3 * q * p * (q + 1) * s ^ 3 := by ring
      _ ≤ 3 * q * p * (q + 1) * ((q + 1) * (p - 1) * r) ^ 3 := by gcongr
      _ = 3 * q * p * (q + 1) ^ 4 * (p - 1) ^ 3 * r ^ 3 := by ring
      _ ≤ 3 * q * p * (q + 1) ^ 4 * (p - 1) ^ 3 *
          (3 * q * p * ((q + 1) * (p - 1))) := by gcongr
      _ = (9 * q ^ 2 * (q + 1)) * p ^ 2 * (q + 1) ^ 4 * (p - 1) ^ 4 := by ring
      _ ≤ p ^ 4 * p ^ 2 * p ^ 4 * p ^ 4 := by gcongr; omega
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
lemma first_bound {q p r s X Y Z : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hr' : r < 2 * p ^ 2) (hss : s < (q + 1) * (p - 1) * r)
    (hss' : s < p ^ 2 * r) (hrs : r * s < p ^ 6)
    (ht : Y = r ^ 2 ∨ r ^ 4 ≤ Y) (ht' : Z = s ^ 2 ∨ s ^ 4 ≤ Z)
    (hy : 0 < Y) (hz : 0 < Z)
    (h₁ : X < 3 * q * r * s ∨ Y < 3 * q * p * s ∨ Z < 3 * q * p * r)
    (h₂ : X < 2 * p * Y * s ∨ Z < 2 * p * Y * p)
    (h₂' : X < 2 * p * Z * r ∨ Y < 2 * p * Z * p)
    (h₃ : X < (q + 1) * Y * Z) : X < p ^ 14 := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp7 : 7 ≤ p := by omega
  have hlim : 72 * p ^ 11 ≤ p ^ 14 := by
    have h : (7 : ℤ) ^ 3 ≤ p ^ 3 := by gcongr
    calc
      72 * p ^ 11 ≤ p ^ 3 * p ^ 11 := by gcongr; omega
      _ = _ := by ring
  have hlim' : 24 * p ^ 7 ≤ p ^ 14 := by
    apply le_trans _ hlim
    gcongr <;> omega
  rcases h₁ with hu | hu | hu
  · refine hu.trans_le (le_trans ?_ hlim')
    calc
      3 * q * r * s = 3 * q * (r * s) := by ring
      _ ≤ 3 * p * p ^ 6 := by gcongr; omega
      _ = 3 * p ^ 7 := by ring
      _ ≤ _ := by gcongr; omega
  · rcases ht' with he | he
    · rw [he] at h₃
      exact first_square_last hq hp hr hs hss hrs ht hy hu h₃
    have hv : Y ≤ 3 * p ^ 2 * s := by
      calc
        Y ≤ 3 * p * p * s := hu.le.trans (by gcongr; omega)
        _ = _ := by ring
    rcases h₂ with hw | hw
    · have hs' : s ≤ 2 * p ^ 4 := by
        calc
          s ≤ p ^ 2 * (2 * p ^ 2) := hss'.le.trans (by gcongr)
          _ = _ := by ring
      refine hw.trans_le (le_trans ?_ hlim)
      calc
        2 * p * Y * s ≤ 2 * p * (3 * p ^ 2 * s) * s := by gcongr
        _ = 6 * p ^ 3 * s ^ 2 := by ring
        _ ≤ 6 * p ^ 3 * (2 * p ^ 4) ^ 2 := by gcongr
        _ = 24 * p ^ 11 := by ring
        _ ≤ _ := by gcongr; omega
    · have hZ : Z ≤ 6 * p ^ 4 * s := by
        calc
          Z ≤ 2 * p * (3 * p ^ 2 * s) * p := hw.le.trans (by gcongr)
          _ = _ := by ring
      have hs2 : s ^ 2 ≤ p ^ 4 := by
        apply le_of_mul_le_mul_right _ (show 0 < s ^ 2 by positivity)
        calc
          s ^ 2 * s ^ 2 = s ^ 4 := by ring
          _ ≤ 6 * p ^ 4 * s := he.trans hZ
          _ ≤ s * p ^ 4 * s := by gcongr; omega
          _ = _ := by ring
      refine h₃.trans_le (le_trans ?_ hlim)
      calc
        (q + 1) * Y * Z ≤ p * (3 * p ^ 2 * s) * (6 * p ^ 4 * s) := by gcongr
        _ = 18 * p ^ 7 * s ^ 2 := by ring
        _ ≤ 72 * p ^ 7 * p ^ 4 := by gcongr; omega
        _ = _ := by ring
  · have hZ : Z ≤ 6 * p ^ 4 := by
      calc
        Z ≤ 3 * p * p * (2 * p ^ 2) := hu.le.trans (by gcongr; omega)
        _ = _ := by ring
    rcases h₂' with hw | hw
    · refine hw.trans_le (le_trans ?_ hlim')
      calc
        2 * p * Z * r ≤ 2 * p * (6 * p ^ 4) * (2 * p ^ 2) := by gcongr
        _ = _ := by ring
    · have hY : Y ≤ 12 * p ^ 6 := by
        calc
          Y ≤ 2 * p * (6 * p ^ 4) * p := hw.le.trans (by gcongr)
          _ = _ := by ring
      refine h₃.trans_le (le_trans ?_ hlim)
      calc
        (q + 1) * Y * Z ≤ p * (12 * p ^ 6) * (6 * p ^ 4) := by gcongr
        _ = _ := by ring

lemma second_small' {p r s q X Y Z A B C : ℤ}
    (hp : q + 1 < p) (hq : 0 < q) (hr : 1 < r) (hs : 1 < s)
    (hx : p ^ 2 ≤ X) (hy : r ≤ Y) (hz : s ≤ Z)
    (ha : (p - 1) * A + 1 = p * X)
    (hb : (r - 1) * B + 1 = r * Y) (hc : (s - 1) * C + 1 = s * Z)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1)
    {m : ℤ} (hm : q + 1 ≤ m) :
    Y < 2 * m * X * s ∨ Z < 2 * m * X * r := by
  obtain ⟨hpx,hxa,_,_⟩ := basic_size (by omega) hx ha
  have hA : 0 < A := by omega
  have hlt := level_factor hq hp hx ha
  have hlt' := hlt.trans_le (mul_le_mul_of_nonneg_right hm (by omega))
  rcases second_small hr hs (mul_pos hq hA) hy hz hb hc he with h | h
  · left; linarith only [h,mul_lt_mul_of_pos_right hlt' (show 0 < s by omega)]
  · right; linarith only [h,mul_lt_mul_of_pos_right hlt' (show 0 < r by omega)]

set_option maxHeartbeats 1100000 in
lemma all_exponents {p r s q X Y Z A B C : ℤ} {a b c : ℕ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : X = (p ^ a) ^ 2) (hY : Y = (r ^ b) ^ 2) (hZ : Z = (s ^ c) ^ 2)
    (hA : (p - 1) * A + 1 = p * X) (hB : (r - 1) * B + 1 = r * Y)
    (hC : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    p < 3 * (q + 1) ∧ (p - q - 1) * r < 2 * (q + 1) * (p - 1) ∧
    s < (q + 1) * p ^ 2 * (r - 1) ∧
    (1 < a → 0 < (p - q - 1) * r - (q + 1) * (p - 1) ∧
      s < (q + 1) * (p - 1) * r ∧ r * s < p ^ 6) ∧
    a ≤ 6 ∧ b ≤ 5 ∧ c ≤ 3 := by
  have hq0 : 0 < q := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hx : p ^ 2 ≤ X := by
    rw [hX, ← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
  have hy : r ^ 2 ≤ Y := by
    rw [hY, ← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
  have hz : s ^ 2 ≤ Z := by
    rw [hZ, ← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx hA
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 hy hB
  obtain ⟨hsz,hzc,hcz,_⟩ := basic_size hs1 hz hC
  have hx0 := hp0.trans_le hpx
  have hy0 := hr0.trans_le hry
  have hz0 := hs0.trans_le hsz
  have hqa := mul_pos hq0 (hx0.trans hxa)
  have hqb := mul_pos hq0 (hy0.trans hyb)
  have hxy := mul_pos hqa (hy0.trans hyb)
  have hd := pos_component (level_ne hoq hos X Y) hzc hz0 hxy hC he
  obtain ⟨hf,hlo,hi,_⟩ := component_interval hs1 hcz hC he hd
  obtain ⟨hp',hr',hs',hcase⟩ := second_window hp hr hs (by omega) (neq_pair hop hor hoq)
    (by rw [hX]; exact first_or_high ha hp1.le) hA (hx0.trans hxa) hy hB hg hf hlo hi
  have hstrong := strong_window hq hp hr hs hg hcase
  have h₁ := first_small hp1 hr hs hq0 hx0 hy0 hz0 hA hB hC hg he
  have h₂' := second_small' (hp.trans (hr.trans hs)) hq0 hp1 hr1 hz hpx hry hC hA hB
    (by linarith only [he]) hp.le
  have hyt : Y = r ^ 2 ∨ r ^ 4 ≤ Y := by rw [hY]; exact first_or_high hb hr1.le
  have hzt : Z = s ^ 2 ∨ s ^ 4 ≤ Z := by rw [hZ]; exact first_or_high hc hs1.le
  refine ⟨hp',(global_integers (by omega) hp hr hs hg).2,hs',?_,?_,?_,
    last_exponent hq hp hr hs hoq hos ha hb hX hY hZ hA hB hC hg he⟩
  · intro ht
    have ht4 : p ^ 4 ≤ X := by
      rw [hX, ← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
    obtain ⟨h,_,h'⟩ := hstrong ht4
    refine ⟨?_,h,h'⟩
    by_contra! hh
    have hl := hcase (by omega)
    exact (pow_lt_pow_right₀ hp1 (by decide : 2 < 4)).not_ge (ht4.trans hl.le)
  · by_contra! ht
    have ht14 : p ^ 14 ≤ X := by
      rw [hX, ← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
    obtain ⟨hw,hw',hw''⟩ := hstrong ((pow_le_pow_right₀ hp1.le (by decide : 4 ≤ 14)).trans ht14)
    have h₂ := second_small' (hp.trans hr) hq0 hp1 hs1 hy hpx hsz hB hA hC
      (by linarith only [he]) hp.le
    have h₃ := last_small hp0 (level_ne hoq hop Y Z) hxa hx0
      (mul_pos hqb (hz0.trans hzc)) hA (by linarith only [he])
    exact (first_bound hq hp hr hs hr' hw hw' hw'' hyt hzt hy0 hz0 h₁ h₂ h₂' h₃).not_ge ht14
  · by_contra! ht
    have ht12 : r ^ 12 ≤ Y := by
      rw [hY, ← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
    have h₂ := second_small' hp hq0 hr1 hs1 hx hry hsz hA hB hC he hp.le
    have h₃ := last_small hr0 (level_ne hoq hor X Z) hyb hy0
      (mul_pos hqa (hz0.trans hzc)) hB (by linarith only [he])
    have hss : s < p ^ 3 * r := by
      calc
        s < (q + 1) * p ^ 2 * (r - 1) := hs'
        _ ≤ p * p ^ 2 * r := by gcongr; omega
        _ = _ := by ring
    have hxt : X = p ^ 2 ∨ X = p ^ 4 ∨ p ^ 6 ≤ X := by
      rw [hX, ← pow_mul]
      rcases lt_or_ge a 3 with h | h
      · interval_cases a <;> norm_num
      · exact Or.inr (Or.inr (pow_le_pow_right₀ hp1.le (by omega)))
    refine (middle_bound (by omega) hr hs hss (fun h => (hstrong h).2.1)
      hxt hzt hx0 hz0 ?_ h₂ h₂' (h₃.trans_le (by gcongr))).not_ge ht12
    rcases h₁ with h | h | h
    · left; exact h.trans_le (by gcongr; omega)
    · right; left; exact h.trans_le (by gcongr; omega)
    · right; right; exact h.trans_le (by gcongr; omega)

-- The harmonic mean bound and the first strict inequality for the powers.

lemma harmonic_level {p r s q X Y Z A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s) (hq : 0 < q)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hxa : X < A) (hyb : Y < B) (hzc : Z < C)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    q * (p * r + p * s + r * s) < p * r * s := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp' : (p + 1) * X ≤ p * A := by linarith only [hxa,ha]
  have hr' : (r + 1) * Y ≤ r * B := by linarith only [hyb,hb]
  have hs' : (s + 1) * Z ≤ s * C := by linarith only [hzc,hc]
  have hA := hx.trans hxa
  have hB := hy.trans hyb
  have habc : q * ((p + 1) * X) * ((r + 1) * Y) * ((s + 1) * Z) ≤
      q * (p * A) * (r * B) * (s * C) := by gcongr
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ X * Y * Z by positivity)
  have hpos : 0 < q * (p + r + s + 1) * X * Y * Z := by positivity
  linarith only [habc,congrArg (fun x => x * (p * r * s)) he,hpos,
    show 0 < p * r * s by positivity]

lemma locate_level {p r s q : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s) (hq : 0 < q)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (hl : q * (p * r + p * s + r * s) < p * r * s) :
    q = p * r * s / (p * r + p * s + r * s) ∧
    q = p * r * s / (p * r + p * s + r * s - p - r - s + 1) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hV : 0 < p * r + p * s + r * s := by positivity
  have hE : 0 < p * r + p * s + r * s - p - r - s + 1 := by
    linarith only [mul_pos (show 0 < p - 1 by omega) (show 0 < r - 1 by omega),
      mul_pos (show 0 < p + r - 1 by omega) hs0]
  constructor
  · symm
    exact (Int.ediv_eq_iff_of_pos hV).mpr ⟨hl.le,by
      linarith only [hg,mul_pos (show 0 < q + 1 by omega) (show 0 < p + r + s - 1 by omega)]⟩
  · symm
    exact (Int.ediv_eq_iff_of_pos hE).mpr
      ⟨by linarith only [hl,mul_pos hq (show 0 < p + r + s - 1 by omega)],by linarith only [hg]⟩

lemma first_weighted {p r s q X Y Z A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s) (hq : 0 < q)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1)
    (hl : q * (p * r + p * s + r * s) < p * r * s) :
    X < p * r * s ∨ Y < p * r * s ∨ Z < p * r * s := by
  let d := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  have hd : 1 ≤ d := by dsimp only [d]; omega
  have hpoly : d * X * Y * Z =
      q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z) -
      q * (p * X + r * Y + s * Z - 1) - (p - 1) * (r - 1) * (s - 1) := by
    dsimp only [d]
    linear_combination -(p - 1) * (r - 1) * (s - 1) * he -
      q * (r - 1) * B * (s - 1) * C * ha -
      q * (p * X - 1) * (s - 1) * C * hb -
      q * (p * X - 1) * (r * Y - 1) * hc
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hsub : 0 < q * (p * X + r * Y + s * Z - 1) :=
    mul_pos hq (by have := mul_pos hp0 hx; have := mul_pos hr0 hy; have := mul_pos hs0 hz; omega)
  have hsub' : 0 < (p - 1) * (r - 1) * (s - 1) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hlt : X * Y * Z < q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z) := by
    linarith only [hpoly,hsub,hsub',mul_le_mul_of_nonneg_right hd (show 0 ≤ X * Y * Z by positivity)]
  by_contra! hn
  linarith only [mul_lt_mul_of_pos_left hlt (show 0 < p * r * s by positivity),
    mul_lt_mul_of_pos_right hl (show 0 < X * Y * Z by positivity),
    mul_le_mul_of_nonneg_right hn.1 (show 0 ≤ q * r * s * Y * Z by positivity),
    mul_le_mul_of_nonneg_right hn.2.1 (show 0 ≤ q * p * s * X * Z by positivity),
    mul_le_mul_of_nonneg_right hn.2.2 (show 0 ≤ q * p * r * X * Y by positivity)]

lemma pair_size {p r s q X Y Z A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s) (hq : 0 < q)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hxa : X < A) (hyb : Y < B) (hzc : Z < C)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    q * A * (2 * s + r) < X * r * s := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hA := hx.trans hxa
  have hB := hy.trans hyb
  have hr' : (r + 1) * Y ≤ r * B := by linarith only [hyb,hb]
  have hs' : (s + 1) * Z ≤ s * C := by linarith only [hzc,hc]
  have hbc : q * A * ((r + 1) * Y) * ((s + 1) * Z) ≤
      q * A * (r * B) * (s * C) := by gcongr
  have hlt : q * A * (r + 1) * (s + 1) < (q + 1) * X * r * s := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ Y * Z by positivity)
    linarith only [hbc,congrArg (fun x => x * (r * s)) he,mul_pos hr0 hs0]
  have hcmp : A ≤ r * (A - X) := by
    linarith only [ha,hxa,mul_le_mul_of_nonneg_right (show p + 1 ≤ r by omega)
      (sub_nonneg.mpr hxa.le)]
  linarith only [hlt,mul_le_mul_of_nonneg_left hcmp (show 0 ≤ q * s by positivity),
    mul_pos hq hA]

lemma pair_residual {r s Y Z L K B C : ℤ}
    (hr : 1 < r) (hs : 1 < s) (hk : 0 < K)
    (hy : r ≤ Y) (hz : s ≤ Z)
    (hb : (r - 1) * B + 1 = r * Y) (hc : (s - 1) * C + 1 = s * Z)
    (he : L * Y * Z = K * B * C + 1)
    : Y * Z < K * (r * Y + s * Z) := by
  let H := K * r * s - L * (r - 1) * (s - 1)
  have hj : H * Y * Z = K * (r * Y + s * Z - 1) - (r - 1) * (s - 1) := by
    dsimp only [H]
    linear_combination -(r - 1) * (s - 1) * he -
      K * (s - 1) * C * hb - K * (r * Y - 1) * hc
  have hy0 : 0 < Y := by omega
  have hz0 : 0 < Z := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hpos : (r - 1) * (s - 1) < r * Y + s * Z - 1 := by
    nlinarith only [sq_nonneg (r - s), sq_nonneg r, sq_nonneg s, hr, hs,
      mul_le_mul_of_nonneg_left hy hr0.le,mul_le_mul_of_nonneg_left hz hs0.le]
  have ht : 0 < (r - 1) * (s - 1) := mul_pos (by omega) (by omega)
  have hu := mul_le_mul_of_nonneg_right (show 1 ≤ K by omega)
    (show 0 ≤ r * Y + s * Z - 1 by omega)
  have hp : 0 < H := by
    by_contra! hn
    linarith only [hj,hpos,hu,mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ Y * Z by positivity)]
  have hlt : Y * Z < K * (r * Y + s * Z) := by
    linarith only [hj,hk,ht,mul_le_mul_of_nonneg_right (show 1 ≤ H by omega)
      (show 0 ≤ Y * Z by positivity)]
  exact hlt

lemma pair_weighted {r s X Y Z L K B C : ℤ}
    (hr : 1 < r) (hs : 1 < s) (hk : 0 < K)
    (hy : r ≤ Y) (hz : s ≤ Z)
    (hb : (r - 1) * B + 1 = r * Y) (hc : (s - 1) * C + 1 = s * Z)
    (he : L * Y * Z = K * B * C + 1)
    (hl : K * (2 * s + r) < X * r * s) :
    (2 * s + r) * Y * Z < X * r * s * (r * Y + s * Z) := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hy0 : 0 < Y := by omega
  have hz0 : 0 < Z := by omega
  have hlt := pair_residual hr hs hk hy hz hb hc he
  linarith only [mul_lt_mul_of_pos_left hlt (show 0 < 2 * s + r by positivity),
    mul_lt_mul_of_pos_right hl (show 0 < r * Y + s * Z by positivity)]

lemma ratio_polynomial {r s : ℤ} (hr : 0 < r) (hs : r < s) (hrat : 3 * s ≤ 7 * r) :
    s ^ 5 + r ^ 5 ≤ (2 * s + r) * r * s ^ 3 := by
  have hs0 : 0 < s := by omega
  rcases le_or_gt s (2 * r) with h | h
  · have h' : r ^ 3 ≤ s ^ 3 := by gcongr
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ s ^ 4 by positivity),
      mul_le_mul_of_nonneg_left h' (sq_nonneg r)]
  · have h' : (2 * r) ^ 3 ≤ s ^ 3 := by gcongr
    have h'' : 9 * s * (s - 2 * r) ≤ 7 * r ^ 2 := by
      linarith only [mul_le_mul hrat (show 3 * (s - 2 * r) ≤ r by omega) (by omega)
        (show 0 ≤ 7 * r by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h'' (show 0 ≤ s ^ 3 by positivity),
      mul_le_mul_of_nonneg_left h' (sq_nonneg r),show 0 < r ^ 5 by positivity]

lemma pair_separation {r s X Y Z : ℤ} (hr : 1 < r) (hs : r < s)
    (hx : X ≤ r ^ 2) (hy : r ^ 4 ≤ Y) (hz : s ^ 4 ≤ Z)
    (hlt : (2 * s + r) * Y * Z < X * r * s * (r * Y + s * Z)) :
    7 * r < 3 * s := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hz0 : 0 < Z := lt_of_lt_of_le (by positivity) hz
  by_contra! hr'
  have hlt' : (2 * s + r) * Y * Z < r ^ 2 * r * s * (r * Y + s * Z) :=
    hlt.trans_le (by gcongr)
  have h := ratio_polynomial hr0 hs hr'
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ Y * Z by positivity),
    mul_lt_mul_of_pos_left hlt' (show 0 < r * s ^ 3 by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ s ^ 5 * Z by positivity),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ r ^ 5 * Y by positivity)]

lemma rescale_pair {p j s X Y Z K : ℤ}
    (hp : 1 < p) (hj : 0 < j) (hs : 0 < s)
    (_hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) (_hk : 0 < K)
    (hg : K ≤ (p - 1) * X) (h : Y * Z < K * (j * Y + s * Z))
    (hw : p ^ 2 * X * j ≤ Z) :
    Y < p * X * s := by
  have hp0 : 0 < p := by omega
  have hp' : 0 < p - 1 := by omega
  by_contra! hn
  have hu : p ^ 2 * K * j * Y ≤ (p - 1) * Y * Z := by
    calc
      p ^ 2 * K * j * Y ≤ p ^ 2 * ((p - 1) * X) * j * Y := by gcongr
      _ = (p - 1) * Y * (p ^ 2 * X * j) := by ring
      _ ≤ _ := by gcongr
  have hv : p ^ 2 * K * s * Z ≤ p * (p - 1) * Y * Z := by
    calc
      p ^ 2 * K * s * Z ≤ p ^ 2 * ((p - 1) * X) * s * Z := by gcongr
      _ = p * (p - 1) * (p * X * s) * Z := by ring
      _ ≤ _ := by gcongr
  linarith only [hu,hv,mul_lt_mul_of_pos_left h (show 0 < p ^ 2 by positivity),mul_pos hy hz]

lemma big_last_pair {p r s j X Y Z K : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (hj : 0 < j) (hj' : j ≤ r) (hx : 0 < X) (hy : 0 < Y)
    (hz : s ^ 6 ≤ Z) (hk : 0 < K)
    (hg : K ≤ (p - 1) * X) (h : Y * Z < K * (j * Y + s * Z))
    (hxsm : X < p * r * s) (hzsm : Z < p * X * Y) :
    Y < p * X * s ∧ Z < p ^ 2 * X ^ 2 * s ∧ s ^ 3 < p ^ 4 * r ^ 2 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hz0 : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hw : p ^ 2 * X * j ≤ Z := by
    have hX : X ≤ s * s * s := hxsm.le.trans (by gcongr; omega)
    calc
      p ^ 2 * X * j ≤ s ^ 2 * (s * s * s) * s := by gcongr <;> omega
      _ = s ^ 6 := by ring
      _ ≤ _ := hz
  have hY := rescale_pair hp hj hs0 hx hy hz0 hk hg h hw
  have hZ : Z < p ^ 2 * X ^ 2 * s := by
    linarith only [hzsm,mul_lt_mul_of_pos_left hY (mul_pos hp0 hx)]
  refine ⟨hY,hZ,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ s ^ 3 by positivity)
  calc
    s ^ 3 * s ^ 3 = s ^ 6 := by ring
    _ < p ^ 2 * X ^ 2 * s := hz.trans_lt hZ
    _ ≤ p ^ 2 * (p * r * s) ^ 2 * s := by gcongr
    _ = _ := by ring

lemma deep_middle {p r s : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (h : s ^ 3 < p ^ 4 * r ^ 2) :
    p * r * s ≤ r ^ 4 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hs2 : s ≤ r ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (sq_nonneg r)
    calc
      s ^ 3 ≤ r ^ 4 * r ^ 2 := h.le.trans (by gcongr)
      _ = _ := by ring
  calc
    p * r * s ≤ r * r * r ^ 2 := by gcongr
    _ = _ := by ring

lemma deep_first {p r s q : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (h : s ^ 3 < p ^ 4 * r ^ 2) :
    p * r * s ≤ p ^ 6 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 0 < p - 1 := by omega
  have hp7 : 7 ≤ p := by omega
  let u := (q + 1) * (p - 1)
  have hu : 0 < u := by dsimp only [u]; positivity
  have hu' : u ≤ p * (p - 1) := by dsimp only [u]; gcongr
  have hsq : (p + 1) * (p - 1) ≤ p ^ 2 := by nlinarith only []
  rcases le_or_gt (2 * r) (3 * u) with hl | hl
  · have hr5 : r ^ 5 ≤ p ^ 11 := by
      have hp' : 243 * (p - 1) ≤ 32 * p ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_right (show (243 : ℤ) ≤ 32 * (p + 1) by omega) hp1.le,hsq]
      apply le_of_mul_le_mul_left _ (by decide : (0 : ℤ) < 32)
      calc
        32 * r ^ 5 = (2 * r) ^ 5 := by ring
        _ ≤ (3 * (p * (p - 1))) ^ 5 := pow_le_pow_left₀ (by positivity) (by omega) _
        _ = (243 * (p - 1)) * p ^ 5 * (p - 1) ^ 4 := by ring
        _ ≤ (32 * p ^ 2) * p ^ 5 * p ^ 4 := by gcongr; omega
        _ = _ := by ring
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    calc
      (p * r * s) ^ 3 = (p * r) ^ 3 * s ^ 3 := by ring
      _ ≤ (p * r) ^ 3 * (p ^ 4 * r ^ 2) := by gcongr
      _ = p ^ 7 * r ^ 5 := by ring
      _ ≤ p ^ 7 * p ^ 11 := by gcongr
      _ = _ := by ring
  · have hr2 : r < 2 * u := by
      have hl' := (global_integers (by omega) hp hr hs hg).2
      have hv := le_mul_of_one_le_left hr0.le (show 1 ≤ p - q - 1 by omega)
      dsimp only [u]
      linarith only [hl',hv]
    have hs2 : s ≤ 2 * r := by
      apply le_of_mul_le_mul_left _ hu
      have hv := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hr0.le (show 1 ≤ p - q - 1 by omega)) hs0.le
      have hw := mul_lt_mul_of_pos_right hl hs0
      dsimp only [u] at *
      linarith only [hg,hv,hw,hu]
    have hc : 8 * (p - 1) ≤ p ^ 2 := by
      linarith only [hsq,mul_le_mul_of_nonneg_right (show 8 ≤ p + 1 by omega) hp1.le]
    calc
      p * r * s ≤ p * (2 * u) * (2 * (2 * u)) := by gcongr; omega
      _ ≤ p * (2 * (p * (p - 1))) * (2 * (2 * (p * (p - 1)))) := by gcongr
      _ = (8 * (p - 1)) * p ^ 3 * (p - 1) := by ring
      _ ≤ p ^ 2 * p ^ 3 * p := by gcongr; omega
      _ = _ := by ring

-- Restrictions when the last exponent is at least three.

lemma cube_size {p s W : ℤ} (hp : 1 < p) (hs : p < s) (hw : 0 < W)
    (hw' : W ≤ p ^ 4) (hl : s ^ 6 < p ^ 2 * W ^ 2 * s) : s < p ^ 2 := by
  have hp0 : 0 < p := by omega
  have hs0 : 0 < s := by omega
  by_contra! hb
  have h : p ^ 2 * W ^ 2 ≤ s ^ 5 := by
    calc
      p ^ 2 * W ^ 2 ≤ p ^ 2 * (p ^ 4) ^ 2 := by gcongr
      _ = (p ^ 2) ^ 5 := by ring
      _ ≤ _ := by gcongr
  linarith only [hl,mul_le_mul_of_nonneg_right h hs0.le]

lemma cap_from_power {p : ℤ} {a n : ℕ} (hp : 1 < p)
    (h : (p ^ a) ^ 2 < p ^ n) : a * 2 < n := by
  rw [← pow_mul] at h
  exact (pow_right_strictMono₀ hp).lt_iff_lt.mp h

set_option maxHeartbeats 1000000 in
lemma high_shapes {p r s q X Y Z : ℤ} {a b c : ℕ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 3 ≤ c)
    (hX : X = (p ^ a) ^ 2) (hY : Y = (r ^ b) ^ 2) (hZ : Z = (s ^ c) ^ 2)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (h₁ : X < p * r * s ∨ Y < p * r * s ∨ Z < p * r * s)
    (hl : Z < p * X * Y)
    (hxsm : X < p * r * s → Y < p * X * s ∧ Z < p ^ 2 * X ^ 2 * s ∧
      s ^ 3 < p ^ 4 * r ^ 2)
    (hysm : Y < p * r * s → X < p * Y * s ∧ Z < p ^ 2 * Y ^ 2 * s ∧
      s ^ 3 < p ^ 4 * r ^ 2) :
    c = 3 ∧ s < p ^ 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b ≤ 3) ∨ (a = 3 ∧ b = 1)) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hps := hr.trans hs
  have hz6 : s ^ 6 ≤ Z := by
    rw [hZ,← pow_mul]
    exact pow_le_pow_right₀ hs1.le (by omega)
  have hcu : Z < s ^ 8 → c = 3 := by
    intro hl'
    rw [hZ] at hl'
    have hc' := cap_from_power hs1 hl'
    omega
  by_cases hb1 : b = 1
  · have hy := show Y = r ^ 2 by rw [hY,hb1,pow_one]
    have hys : Y < p * r * s := by
      rw [hy,sq]
      exact (mul_lt_mul_of_pos_left hs hr0).trans_le (by
        rw [mul_assoc p]; exact le_mul_of_one_le_left (by positivity) hp1.le)
    obtain ⟨hxs,hzs,_⟩ := hysm hys
    rw [hy] at hxs hzs hl
    have hzs' : Z < s ^ 7 := by
      calc
        Z < p ^ 2 * (r ^ 2) ^ 2 * s := hzs
        _ ≤ s ^ 2 * (s ^ 2) ^ 2 * s := by gcongr
        _ = _ := by ring
    have hs2 : s < p ^ 2 := by
      by_contra! hbad
      have hlt : Z < s ^ 6 := by
        calc
          Z < p ^ 2 * (r ^ 2) ^ 2 * s := hzs
          _ ≤ s * (s ^ 2) ^ 2 * s := by gcongr
          _ = _ := by ring
      exact hlt.not_ge hz6
    have hx8 : X < p ^ 8 := by
      calc
        X < p * r ^ 2 * s := hxs
        _ ≤ p * (p ^ 2) ^ 2 * p ^ 2 := by gcongr; omega
        _ = p ^ 7 := by ring
        _ ≤ _ := pow_le_pow_right₀ hp1.le (by decide)
    rw [hX] at hx8
    have ha' := cap_from_power hp1 hx8
    have hne : a ≠ 1 := by
      intro h
      rw [hX,h,pow_one] at hl
      have hv : p * p ^ 2 * r ^ 2 ≤ s ^ 6 := by
        calc
          p * p ^ 2 * r ^ 2 ≤ s * s ^ 2 * s ^ 2 := by gcongr
          _ = s ^ 5 := by ring
          _ ≤ _ := pow_le_pow_right₀ hs1.le (by decide)
      exact hl.not_ge (hv.trans hz6)
    exact ⟨hcu (hzs'.trans_le (pow_le_pow_right₀ hs1.le (by decide))),hs2,by omega⟩
  have hy4 : r ^ 4 ≤ Y := by rw [hY,← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
  have hxs : X < p * r * s := by
    rcases h₁ with h | h | h
    · exact h
    · exact (h.not_ge ((deep_middle hp1 hr hs (hysm h).2.2).trans hy4)).elim
    · have hle : p * r * s ≤ s ^ 6 := by
        calc
          p * r * s ≤ s * s * s := by gcongr
          _ = s ^ 3 := by ring
          _ ≤ _ := pow_le_pow_right₀ hs1.le (by decide)
      exact (h.not_ge (hle.trans hz6)).elim
  obtain ⟨hys,hzs,hdeep⟩ := hxsm hxs
  have hx6 := hxs.trans_le (deep_first hq hp hr hs hg hdeep)
  rw [hX] at hx6
  have ha' := cap_from_power hp1 hx6
  have hx4 : X ≤ p ^ 4 := by
    rw [hX,← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
  have hx0 : 0 < X := by rw [hX]; positivity
  have hs2 := cube_size hp1 hps hx0 hx4 (hz6.trans_lt hzs)
  have hy8 : Y < r ^ 8 := by
    calc
      Y < p * X * s := hys
      _ ≤ p * p ^ 4 * p ^ 2 := by gcongr
      _ = p ^ 7 := by ring
      _ ≤ r ^ 7 := by gcongr
      _ ≤ r ^ 8 := pow_le_pow_right₀ hr1.le (by decide)
  rw [hY] at hy8
  have hb' := cap_from_power hr1 hy8
  by_cases ha1 : a = 1
  · rw [hX,ha1,pow_one] at hys hzs
    have hy6 : Y < r ^ 6 := by
      calc
        Y < p * p ^ 2 * s := hys
        _ ≤ p * p ^ 2 * p ^ 2 := by gcongr
        _ = p ^ 5 := by ring
        _ ≤ r ^ 5 := by gcongr
        _ ≤ r ^ 6 := pow_le_pow_right₀ hr1.le (by decide)
    rw [hY] at hy6
    have hb'' := cap_from_power hr1 hy6
    have hlt : Z < s ^ 8 := by
      calc
        Z < p ^ 2 * (p ^ 2) ^ 2 * s := hzs
        _ ≤ s ^ 2 * (s ^ 2) ^ 2 * s := by gcongr
        _ = s ^ 7 := by ring
        _ ≤ _ := pow_le_pow_right₀ hs1.le (by decide)
    exact ⟨hcu hlt,hs2,by omega⟩
  · have ha2 : a = 2 := by omega
    have hp3 : p ^ 3 ≤ s ^ 2 := by
      apply le_of_mul_le_mul_left _ hp0
      calc
        p * p ^ 3 = X := by rw [hX,ha2]; ring
        _ ≤ p * r * s := hxs.le
        _ ≤ p * s * s := by gcongr
        _ = _ := by ring
    have hlt : Z < s ^ 8 := by
      calc
        Z < p ^ 2 * X ^ 2 * s := hzs
        _ ≤ p ^ 2 * (p ^ 4) ^ 2 * s := by gcongr
        _ = p * (p ^ 3) ^ 3 * s := by ring
        _ ≤ s * (s ^ 2) ^ 3 * s := by gcongr
        _ = _ := by ring
    exact ⟨hcu hlt,hs2,by omega⟩

lemma middle_large_first_square {p r s X Y Z : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (hx : X = p ^ 2) (hy : r ^ 6 ≤ Y) (hz : s ^ 4 ≤ Z)
    (hw : (2 * s + r) * Y * Z < X * r * s * (r * Y + s * Z))
    (hl : Z < p * X * Y) : False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hz0 : 0 < Z := lt_of_lt_of_le (by positivity) hz
  rw [hx] at hw hl
  have hv : p ^ 2 * r * s * (r * Y) ≤ r * Y * Z := by
    calc
      p ^ 2 * r * s * (r * Y) ≤ s ^ 2 * s * s * (r * Y) := by gcongr; omega
      _ = r * Y * s ^ 4 := by ring
      _ ≤ _ := by gcongr
  have hY : Y < p ^ 2 * r * s := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ s * Z by positivity)
    linarith only [hv,hw,show 0 < s * Y * Z by positivity]
  have hr3 : r ^ 3 < s := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ r ^ 3 by positivity)
    calc
      r ^ 3 * r ^ 3 = r ^ 6 := by ring
      _ < p ^ 2 * r * s := hy.trans_lt hY
      _ ≤ r ^ 2 * r * s := by gcongr
      _ = _ := by ring
  have h : p * p ^ 2 * Y ≤ s ^ 4 := by
    calc
      p * p ^ 2 * Y ≤ p * p ^ 2 * (p ^ 2 * r * s) := by gcongr
      _ ≤ r * r ^ 2 * (r ^ 2 * r * s) := by gcongr
      _ = (r ^ 3) ^ 2 * s := by ring
      _ ≤ s ^ 2 * s := by gcongr
      _ = s ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  exact hl.not_ge (h.trans hz)

lemma first_high_middle {p r s X Y Z : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (hx : p ^ 4 ≤ X) (hy : r ^ 4 ≤ Y) (hz : s ^ 4 ≤ Z)
    (h₁ : X < p * r * s ∨ Y < p * r * s ∨ Z < p * r * s) :
    p ^ 3 < r * s := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have h : p ^ 4 < p * r * s := by
    rcases h₁ with h | h | h
    · exact hx.trans_lt h
    · exact lt_of_le_of_lt (by gcongr) (hy.trans_lt h)
    · have hps := hr.trans hs
      exact lt_of_le_of_lt (by gcongr) (hz.trans_lt h)
  apply lt_of_mul_lt_mul_left _ hp0.le
  linarith only [h]

lemma fourth_corners {p r s X Y Z : ℤ} {a b : ℕ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (hpa : 2 ≤ a) (hpb : 2 ≤ b)
    (hX : X = (p ^ a) ^ 2) (hY : Y = (r ^ b) ^ 2) (hz : s ^ 4 ≤ Z)
    (hgr : r * s < p ^ 6) (hgs : s < p ^ 2 * r)
    (h₁ : X < p * r * s ∨ Y < p * r * s ∨ Z < p * r * s) :
    p ^ 3 < r * s ∧ (a ≤ 3 ∨ b = 2) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hx : p ^ 4 ≤ X := by rw [hX,← pow_mul]; exact pow_le_pow_right₀ hp.le (by omega)
  have hy : r ^ 4 ≤ Y := by rw [hY,← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  refine ⟨first_high_middle hp hr hs hx hy hz h₁,?_⟩
  rcases h₁ with h | h | h
  · have hx' : X < p ^ 7 := by
      calc
        X < p * r * s := h
        _ = p * (r * s) := by ring
        _ ≤ p * p ^ 6 := by gcongr
        _ = _ := by ring
    rw [hX] at hx'
    have := cap_from_power hp hx'
    omega
  · have hy' : Y < r ^ 5 := by
      calc
        Y < p * r * s := h
        _ ≤ r * r * (r ^ 2 * r) := by
          have : s ≤ r ^ 2 * r := hgs.le.trans (by gcongr)
          gcongr
        _ = _ := by ring
    rw [hY] at hy'
    have := cap_from_power (by omega : 1 < r) hy'
    omega
  · have hv : p * r * s ≤ s ^ 4 := by
      have hps := hr.trans hs
      calc
        p * r * s ≤ s * s * s := by gcongr
        _ = s ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
    exact (h.not_ge (hv.trans hz)).elim

set_option maxHeartbeats 1800000 in
lemma sharp_parameters {p r s q X Y Z A B C : ℤ} {a b c : ℕ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : X = (p ^ a) ^ 2) (hY : Y = (r ^ b) ^ 2) (hZ : Z = (s ^ c) ^ 2)
    (hA : (p - 1) * A + 1 = p * X) (hB : (r - 1) * B + 1 = r * Y)
    (hC : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    p < 3 * (q + 1) ∧ (p - q - 1) * r < 2 * (q + 1) * (p - 1) ∧
    s < (q + 1) * p ^ 2 * (r - 1) ∧
    (1 < a → 0 < (p - q - 1) * r - (q + 1) * (p - 1) ∧
      s < (q + 1) * (p - 1) * r ∧ r * s < p ^ 6) ∧
    a ≤ 6 ∧ b ≤ 5 ∧ c ≤ 3 ∧
    q = p * r * s / (p * r + p * s + r * s) ∧
    q = p * r * s / (p * r + p * s + r * s - p - r - s + 1) ∧
    (2 ≤ b → 2 ≤ c → ((a = 1 ∧ b = 2 ∧ 7 * r < 3 * s) ∨
      (2 ≤ a ∧ p ^ 3 < r * s ∧ (a ≤ 3 ∨ b = 2)))) ∧
    (3 ≤ c → s < p ^ 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b ≤ 3) ∨ (a = 3 ∧ b = 1))) := by
  have hq0 : 0 < q := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hx : p ^ 2 ≤ X := by
    rw [hX, ← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
  have hy : r ^ 2 ≤ Y := by
    rw [hY, ← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
  have hz : s ^ 2 ≤ Z := by
    rw [hZ, ← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx hA
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 hy hB
  obtain ⟨hsz,hzc,hcz,_⟩ := basic_size hs1 hz hC
  have hx0 := hp0.trans_le hpx
  have hy0 := hr0.trans_le hry
  have hz0 := hs0.trans_le hsz
  have hqa := mul_pos hq0 (hx0.trans hxa)
  have hqb := mul_pos hq0 (hy0.trans hyb)
  have hxy := mul_pos hqa (hy0.trans hyb)
  obtain ⟨hp',hr',hs',hc',hca,hcb,hcc⟩ := all_exponents hq hp hr hs hoq hop hor hos
    ha hb hc hX hY hZ hA hB hC hg he
  have hlev := harmonic_level hp1 hr hs hq0 hx0 hy0 hz0 hxa hyb hzc hA hB hC he
  obtain ⟨hql,hqu⟩ := locate_level hp1 hr hs hq0 hg hlev
  have h₁ := first_weighted hp1 hr hs hq0 hx0 hy0 hz0 hA hB hC hg he hlev
  have hZlast := last_small hs0 (level_ne hoq hos X Y) hzc hz0 hxy hC he
  have hZp : Z < p * X * Y := hZlast.trans_le (by gcongr)
  refine ⟨hp',hr',hs',hc',hca,hcb,hcc,hql,hqu,?_,?_⟩
  · intro hb2 hc2
    have hz4 : s ^ 4 ≤ Z := by rw [hZ,← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
    have hy4 : r ^ 4 ≤ Y := by rw [hY,← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
    by_cases ha1 : a = 1
    · have hx2 : X = p ^ 2 := by rw [hX,ha1,pow_one]
      have hk := pair_size hp1 hr hs hq0 hx0 hy0 hz0 hxa hyb hzc hA hB hC he
      have hw := pair_weighted hr1 hs1 hqa hry hsz hB hC he hk
      refine Or.inl ⟨ha1,?_,pair_separation hr1 hs (hx2.le.trans (by gcongr)) hy4 hz4 hw⟩
      by_contra! h
      have hy6 : r ^ 6 ≤ Y := by rw [hY,← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
      exact middle_large_first_square hp1 hr hs hx2 hy6 hz4 hw hZp
    · obtain ⟨_,hss,hrs⟩ := hc' (by omega)
      have hss' : s < p ^ 2 * r := by
        calc
          s < (q + 1) * (p - 1) * r := hss
          _ ≤ p * p * r := by gcongr; omega
          _ = _ := by ring
      exact Or.inr ⟨by omega,
        fourth_corners hp1 hr hs (by omega) hb2 hX hY hz4 hrs hss' h₁⟩
  · intro hc3
    have hz6 : s ^ 6 ≤ Z := by rw [hZ,← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
    have hqA : q * A ≤ (p - 1) * X :=
      (level_factor hq0 hp hx hA).le.trans (mul_le_mul_of_nonneg_right (by omega) hx0.le)
    have hqB : q * B ≤ (p - 1) * Y :=
      (level_factor hq0 (hp.trans hr) hy hB).le.trans (mul_le_mul_of_nonneg_right (by omega) hy0.le)
    have hxsm := big_last_pair hp1 hr hs hr0 le_rfl hx0 hy0 hz6 hqa hqA
      (pair_residual hr1 hs1 hqa hry hsz hB hC he) (hzsm := hZp)
    have hrev : (q + 1) * Y * X * Z = q * B * A * C + 1 := by linarith only [he]
    have hysm := big_last_pair hp1 hr hs hp0 hr.le hy0 hx0 hz6 hqb hqB
      (pair_residual hp1 hs1 hqb hpx hsz hA hC hrev) (hzsm := by linarith only [hZp])
    exact (high_shapes hq hp hr hs ha hb hc3 hX hY hZ hg h₁ hZp hxsm hysm).2

-- The extreme values of the first and second exponents.

lemma window_pair {p q r s : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s) :
    r < 2 * (p - 1) ^ 2 ∧ (s ≤ 2 * r ∨ 2 * r < 3 * (p - 1) ^ 2) := by
  have hl := (global_integers (by omega) hp hr hs hg).2
  have hv := le_mul_of_one_le_left (show 0 ≤ r by omega) (show 1 ≤ p - q - 1 by omega)
  have hu := mul_le_mul_of_nonneg_right (show q + 1 ≤ p - 1 by omega) (show 0 ≤ p - 1 by omega)
  refine ⟨by linarith only [hl,hv,hu],?_⟩
  rcases le_or_gt s (2 * r) with h | h
  · exact Or.inl h
  right
  have hpos := mul_pos (show 0 < q + 1 by omega) (show 0 < p - 1 by omega)
  have hs0 : 0 < s := by omega
  apply lt_of_mul_lt_mul_right _ hs0.le
  linarith only [hg,hpos,mul_le_mul_of_nonneg_right hv hs0.le,
    mul_le_mul_of_nonneg_right hu hs0.le,mul_lt_mul_of_pos_left h hpos]

lemma large_requires_small {p r s X Y Z K : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (_hs : r < s)
    (hr2 : r < 2 * (p - 1) ^ 2)
    (hx : p ^ 8 ≤ X) (hy : r ^ 6 ≤ Y) (hz : 0 < Z)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * Z)
    (h : X * Y < K * (p * X + r * Y))
    (h₂ : X < 2 * p * Z * r ∨ Y < 2 * p * Z * p)
    (hz' : Z < 3 * (p - 1) * p * r) : False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hp' : 0 < p - 1 := by omega
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hz₁ : Z ≤ 3 * p ^ 2 * r := by
    calc
      Z ≤ 3 * p * p * r := hz'.le.trans (by gcongr; omega)
      _ = _ := by ring
  rcases le_or_gt r (2 * p) with hsmall | hlarge
  · rcases h₂ with h₂ | h₂
    · have hh : 24 ≤ p ^ 3 := by
        have ht : (7 : ℤ) ^ 3 ≤ p ^ 3 := by gcongr
        omega
      apply h₂.not_ge
      refine le_trans ?_ hx
      calc
        2 * p * Z * r ≤ 2 * p * (3 * p ^ 2 * r) * r := by gcongr
        _ ≤ 2 * p * (3 * p ^ 2 * (2 * p)) * (2 * p) := by gcongr
        _ = 24 * p ^ 5 := by ring
        _ ≤ p ^ 3 * p ^ 5 := by gcongr
        _ = _ := by ring
    · apply h₂.not_ge
      refine le_trans ?_ hy
      calc
        2 * p * Z * p ≤ 2 * p * (3 * p ^ 2 * r) * p := by gcongr
        _ = 6 * p ^ 4 * r := by ring
        _ ≤ r * r ^ 4 * r := by gcongr; omega
        _ = _ := by ring
  · have hwide : p ^ 2 * Z * p ≤ Y := by
      calc
        p ^ 2 * Z * p ≤ p ^ 2 * (3 * p ^ 2 * r) * p := by gcongr
        _ = 3 * p ^ 5 * r := by ring
        _ ≤ (2 * p) ^ 5 * r := by
          linarith only [show 0 < p ^ 5 * r by positivity]
        _ ≤ r ^ 5 * r := by gcongr
        _ = r ^ 6 := by ring
        _ ≤ Y := hy
    have h₃ := rescale_pair (by omega) hp0 hr0 hz hx0 hy0 hk hk' h hwide
    have hb : 12 * (p - 1) ^ 5 ≤ p ^ 6 := by
      have hid : p ^ 6 = (p + 5) * (p - 1) ^ 5 + 15 * (p - 1) ^ 4 +
          20 * (p - 1) ^ 3 + 15 * (p - 1) ^ 2 + 6 * (p - 1) + 1 := by ring
      linarith only [hid,mul_le_mul_of_nonneg_right (show 12 ≤ p + 5 by omega)
        (show 0 ≤ (p - 1) ^ 5 by positivity),sq_nonneg (p - 1),hp',
        show 0 < (p - 1) ^ 4 by positivity,show 0 < (p - 1) ^ 3 by positivity]
    apply h₃.not_ge
    refine le_trans ?_ hx
    calc
      p * Z * r ≤ p * (3 * (p - 1) * p * r) * r := by gcongr
      _ ≤ p * (3 * (p - 1) * p * (2 * (p - 1) ^ 2)) * (2 * (p - 1) ^ 2) := by gcongr
      _ = p ^ 2 * (12 * (p - 1) ^ 5) := by ring
      _ ≤ p ^ 2 * p ^ 6 := by gcongr
      _ = _ := by ring

lemma fifth_middle {p r X Y Z K : ℤ} (hp : 7 ≤ p) (hr : p < r)
    (hx : X = p ^ 6) (hy : r ^ 10 ≤ Y) (hz : 0 < Z)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * Z)
    (h : X * Y < K * (p * X + r * Y))
    (h₃ : Y < p * X * Z)
    (hz' : Z < 3 * p ^ 2 * r) : False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hx0 : 0 < X := by rw [hx]; positivity
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have h3 : 3 ≤ r ^ 4 := by
    have ht : (7 : ℤ) ^ 4 ≤ r ^ 4 := by gcongr; omega
    omega
  have hwide : p ^ 2 * Z * p ≤ Y := by
    calc
      p ^ 2 * Z * p ≤ p ^ 2 * (3 * p ^ 2 * r) * p := by gcongr
      _ = 3 * p ^ 5 * r := by ring
      _ ≤ r ^ 4 * r ^ 5 * r := by gcongr
      _ = r ^ 10 := by ring
      _ ≤ Y := hy
  have h₄ := rescale_pair (by omega) hp0 hr0 hz hx0 hy0 hk hk' h hwide
  rw [hx] at h₃ h₄
  have hr2 : r ^ 2 ≤ 2 * p ^ 2 := by
    by_contra! hb
    have hlt : p * p ^ 6 * Z ≤ r ^ 10 := by
      calc
        p * p ^ 6 * Z ≤ p * p ^ 6 * (3 * p ^ 2 * r) := by gcongr
        _ = 3 * p ^ 9 * r := by ring
        _ ≤ (2 * p ^ 2) ^ 2 * p ^ 5 * r := by linarith only [show 0 < p ^ 9 * r by positivity]
        _ ≤ (r ^ 2) ^ 2 * r ^ 5 * r := by gcongr
        _ = _ := by ring
    exact h₃.not_ge (hlt.trans hy)
  apply h₄.not_ge
  calc
    p * Z * r ≤ p * (3 * p ^ 2 * r) * r := by gcongr
    _ = 3 * p ^ 3 * r ^ 2 := by ring
    _ ≤ 3 * p ^ 3 * (2 * p ^ 2) := by gcongr
    _ = 6 * p ^ 5 := by ring
    _ ≤ p * p ^ 5 := by gcongr; omega
    _ = _ := by ring

lemma middle_at_most_three {p r s X Y Z : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s)
    (hs3 : s < p ^ 3 * r) (hx : X = p ^ 2)
    (h₂ : Y < 2 * p * X * s ∨ Z < 2 * p * X * r)
    (h₃ : Y < p * X * Z) : Y < r ^ 8 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  rw [hx] at h₂ h₃
  rcases h₂ with h | h
  · refine h.trans_le ?_
    calc
      2 * p * p ^ 2 * s ≤ 2 * p * p ^ 2 * (p ^ 3 * r) := by gcongr
      _ = 2 * p ^ 6 * r := by ring
      _ ≤ r * r ^ 6 * r := by gcongr; omega
      _ = _ := by ring
  · refine h₃.trans_le ?_
    calc
      p * p ^ 2 * Z ≤ p * p ^ 2 * (2 * p * p ^ 2 * r) :=
        mul_le_mul_of_nonneg_left h.le (by positivity)
      _ = 2 * p ^ 6 * r := by ring
      _ ≤ r * r ^ 6 * r := by gcongr; omega
      _ = _ := by ring

lemma fourth_interior {p r s X Y Z : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s)
    (hr2 : r < 2 * p ^ 2) (hss : s < p ^ 2 * r)
    (hx : X = p ^ 6) (hy : r ^ 8 ≤ Y) (hz : s ^ 4 ≤ Z)
    (h₁ : X < p * r * s ∨ Y < p * r * s ∨ Z < p * r * s)
    (h₂ : Y < 2 * p * X * s ∨ Z < 2 * p * X * r) : False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hps := hr.trans hs
  have hy' : p * r * s ≤ Y := by
    calc
      p * r * s ≤ p * r * (p ^ 2 * r) := by gcongr
      _ ≤ r * r * (r ^ 2 * r) := by gcongr
      _ = r ^ 5 := by ring
      _ ≤ r ^ 8 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ _ := hy
  have hz' : p * r * s ≤ Z := by
    calc
      p * r * s ≤ s * s * s := by gcongr
      _ = s ^ 3 := by ring
      _ ≤ s ^ 4 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ _ := hz
  have hx' : X < p * r * s := by omega
  rw [hx] at hx' h₂
  have h5 : p ^ 5 < r * s := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [hx']
  rcases h₂ with h | h
  · have hr3 : p ^ 3 < r ^ 2 := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
      linarith only [h5,mul_lt_mul_of_pos_left hss hr0]
    have hle : 2 * p * p ^ 6 * s ≤ r ^ 8 := by
      calc
        2 * p * p ^ 6 * s ≤ 2 * p * p ^ 6 * (p ^ 2 * r) := by gcongr
        _ = 2 * (p ^ 3) ^ 3 * r := by ring
        _ ≤ r * (r ^ 2) ^ 3 * r := by gcongr; omega
        _ = _ := by ring
    exact h.not_ge (hle.trans hy)
  · have h64 : 64 ≤ p ^ 3 := by
      have ht : (7 : ℤ) ^ 3 ≤ p ^ 3 := by gcongr
      omega
    apply (pow_lt_pow_left₀ h5 (by positivity) (by decide : 4 ≠ 0)).not_ge
    calc
      (r * s) ^ 4 = r ^ 4 * s ^ 4 := by ring
      _ ≤ r ^ 4 * (2 * p * p ^ 6 * r) := mul_le_mul_of_nonneg_left (hz.trans h.le) (by positivity)
      _ = 2 * p ^ 7 * r ^ 5 := by ring
      _ ≤ 2 * p ^ 7 * (2 * p ^ 2) ^ 5 := by gcongr
      _ = 64 * p ^ 17 := by ring
      _ ≤ p ^ 3 * p ^ 17 := by gcongr
      _ = _ := by ring

lemma fifth_interior {p r s X Y Z : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s)
    (hss : s < p ^ 2 * r)
    (hx : X = p ^ 4) (hy : r ^ 10 ≤ Y) (hz : s ^ 4 ≤ Z)
    (h₁ : X < p * r * s ∨ Y < p * r * s ∨ Z < p * r * s)
    (h₂ : Y < 2 * p * X * s ∨ Z < 2 * p * X * r)
    (h₃ : Y < p * X * Z) : False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have h3 := first_high_middle (by omega) hr hs hx.ge
    ((pow_le_pow_right₀ (by omega) (by decide : 4 ≤ 10)).trans hy) hz h₁
  rw [hx] at h₂ h₃
  rcases h₂ with h | h
  · have hle : 2 * p * p ^ 4 * s ≤ r ^ 10 := by
      calc
        2 * p * p ^ 4 * s ≤ 2 * p * p ^ 4 * (p ^ 2 * r) := by gcongr
        _ = 2 * p ^ 7 * r := by ring
        _ ≤ r * r ^ 7 * r := by gcongr; omega
        _ = r ^ 9 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
    exact h.not_ge (hle.trans hy)
  · have h7 : p ^ 7 < 2 * r ^ 5 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 5 by positivity)
      calc
        p ^ 5 * p ^ 7 = (p ^ 3) ^ 4 := by ring
        _ < (r * s) ^ 4 := by gcongr
        _ = r ^ 4 * s ^ 4 := by ring
        _ ≤ r ^ 4 * (2 * p * p ^ 4 * r) := mul_le_mul_of_nonneg_left (hz.trans h.le) (by positivity)
        _ = _ := by ring
    have h9 : r ^ 9 < 2 * p ^ 10 := by
      apply lt_of_mul_lt_mul_right _ hr0.le
      linarith only [hy,h₃,mul_lt_mul_of_pos_left h (show 0 < p * p ^ 4 by positivity)]
    have hc : 16384 ≤ p ^ 13 := by
      have ht : (7 : ℤ) ^ 13 ≤ p ^ 13 := by gcongr
      omega
    apply (pow_lt_pow_left₀ h7 (by positivity) (by decide : 9 ≠ 0)).not_ge
    calc
      (2 * r ^ 5) ^ 9 = 512 * (r ^ 9) ^ 5 := by ring
      _ ≤ 512 * (2 * p ^ 10) ^ 5 := by gcongr
      _ = 16384 * p ^ 50 := by ring
      _ ≤ p ^ 13 * p ^ 50 := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 900000 in
lemma middle_square_bounds {p r s X Y Z : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s)
    (hr2 : r < 2 * p ^ 2) (ht : s ≤ 2 * r ∨ 2 * r < 3 * (p - 1) ^ 2)
    (hss : s < p ^ 2 * r)
    (hy : Y = r ^ 2) (hz : Z = s ^ 2 ∨ s ^ 4 ≤ Z)
    (h₂ : X < 2 * p * Y * s ∨ Z < 2 * p * Y * p)
    (h₃ : X < p * Y * Z) :
    X < p ^ 12 ∧ (s ^ 4 ≤ Z → X < p ^ 10) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp' : 0 < p - 1 := by omega
  have h10 : p ^ 10 ≤ p ^ 12 := pow_le_pow_right₀ (by omega) (by decide)
  have h32 : 32 ≤ p ^ 3 := by
    have ht' : (7 : ℤ) ^ 3 ≤ p ^ 3 := by gcongr
    omega
  rw [hy] at h₂ h₃
  rcases h₂ with h | h
  · suffices hx : X < p ^ 10 from ⟨hx.trans_le h10,fun _ => hx⟩
    refine h.trans_le ?_
    rcases ht with ht | ht
    · calc
        2 * p * r ^ 2 * s ≤ 2 * p * r ^ 2 * (2 * r) := by gcongr
        _ = 4 * p * r ^ 3 := by ring
        _ ≤ 4 * p * (2 * p ^ 2) ^ 3 := by gcongr
        _ = 32 * p ^ 7 := by ring
        _ ≤ p ^ 3 * p ^ 7 := by gcongr
        _ = _ := by ring
    · have hr' : 2 * r ≤ 3 * p ^ 2 := ht.le.trans (by gcongr; omega)
      apply le_of_mul_le_mul_left _ (by decide : (0 : ℤ) < 4)
      calc
        4 * (2 * p * r ^ 2 * s) ≤ 4 * (2 * p * r ^ 2 * (p ^ 2 * r)) := by gcongr
        _ = p ^ 3 * (2 * r) ^ 3 := by ring
        _ ≤ p ^ 3 * (3 * p ^ 2) ^ 3 := by gcongr
        _ = 27 * p ^ 9 := by ring
        _ ≤ (4 * p) * p ^ 9 := by gcongr; omega
        _ = _ := by ring
  · have hx : X < 2 * p ^ 3 * r ^ 4 := by
      linarith only [h₃,mul_lt_mul_of_pos_left h (show 0 < p * r ^ 2 by positivity)]
    have hhigh : s ^ 4 ≤ Z → X < p ^ 10 := by
      intro hZ
      have hr'' : r ^ 2 ≤ 2 * p ^ 2 := by
        apply le_of_mul_le_mul_right _ (show 0 < r ^ 2 by positivity)
        calc
          r ^ 2 * r ^ 2 = r ^ 4 := by ring
          _ ≤ s ^ 4 := by gcongr
          _ ≤ 2 * p * r ^ 2 * p := hZ.trans h.le
          _ = _ := by ring
      refine hx.trans_le ?_
      calc
        2 * p ^ 3 * r ^ 4 = 2 * p ^ 3 * (r ^ 2) ^ 2 := by ring
        _ ≤ 2 * p ^ 3 * (2 * p ^ 2) ^ 2 := by gcongr
        _ = 8 * p ^ 7 := by ring
        _ ≤ p ^ 3 * p ^ 7 := by gcongr; omega
        _ = _ := by ring
    refine ⟨?_,hhigh⟩
    rcases hz with hz | hz
    · rcases ht with ht | ht
      · have h64 : 64 ≤ p ^ 3 := by
          have : (7 : ℤ) ^ 3 ≤ p ^ 3 := by gcongr
          omega
        rw [hz] at h₃
        refine h₃.trans_le ?_
        calc
          p * r ^ 2 * s ^ 2 ≤ p * r ^ 2 * (2 * r) ^ 2 := by gcongr
          _ = 4 * p * r ^ 4 := by ring
          _ ≤ 4 * p * (2 * p ^ 2) ^ 4 := by gcongr
          _ = 64 * p ^ 9 := by ring
          _ ≤ p ^ 3 * p ^ 9 := by gcongr
          _ = _ := by ring
      · have hb : 81 * (p - 1) ^ 8 ≤ 8 * p ^ 9 := by
          have hid : p ^ 5 = (p + 4) * (p - 1) ^ 4 + 10 * (p - 1) ^ 3 +
              10 * (p - 1) ^ 2 + 5 * (p - 1) + 1 := by ring
          have hp2 : 81 * (p - 1) ^ 4 ≤ 8 * p ^ 5 := by
            linarith only [hid,mul_le_mul_of_nonneg_right (show 81 ≤ 8 * (p + 4) by omega)
              (show 0 ≤ (p - 1) ^ 4 by positivity),sq_nonneg (p - 1),hp',
              show 0 < (p - 1) ^ 3 by positivity]
          calc
            81 * (p - 1) ^ 8 = (81 * (p - 1) ^ 4) * (p - 1) ^ 4 := by ring
            _ ≤ (8 * p ^ 5) * p ^ 4 := by gcongr; omega
            _ = _ := by ring
        refine hx.trans_le ?_
        apply le_of_mul_le_mul_left _ (by decide : (0 : ℤ) < 8)
        calc
          8 * (2 * p ^ 3 * r ^ 4) = p ^ 3 * (2 * r) ^ 4 := by ring
          _ ≤ p ^ 3 * (3 * (p - 1) ^ 2) ^ 4 := by gcongr
          _ = p ^ 3 * (81 * (p - 1) ^ 8) := by ring
          _ ≤ p ^ 3 * (8 * p ^ 9) := by gcongr
          _ = _ := by ring
    · exact (hhigh hz).trans_le h10

lemma weight_sum {p r s q X Y Z A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s) (hq : 0 < q)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1)
    : X * Y * Z < q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z) := by
  let d := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  have hd : 1 ≤ d := by dsimp only [d]; omega
  have hpoly : d * X * Y * Z =
      q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z) -
      q * (p * X + r * Y + s * Z - 1) - (p - 1) * (r - 1) * (s - 1) := by
    dsimp only [d]
    linear_combination -(p - 1) * (r - 1) * (s - 1) * he -
      q * (r - 1) * B * (s - 1) * C * ha -
      q * (p * X - 1) * (s - 1) * C * hb -
      q * (p * X - 1) * (r * Y - 1) * hc
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hsub : 0 < q * (p * X + r * Y + s * Z - 1) :=
    mul_pos hq (by have := mul_pos hp0 hx; have := mul_pos hr0 hy; have := mul_pos hs0 hz; omega)
  have hsub' : 0 < (p - 1) * (r - 1) * (s - 1) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hlt : X * Y * Z < q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z) := by
    linarith only [hpoly,hsub,hsub',mul_le_mul_of_nonneg_right hd (show 0 ≤ X * Y * Z by positivity)]
  exact hlt

lemma extra_weight {p r s q X Y Z : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hsx : p ^ 2 * r * s ≤ X) (hsz : p ^ 3 * r ≤ Z)
    (hlt : X * Y * Z < q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z)) :
    Y < p ^ 2 * s := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  by_contra! h
  have h₁ : p * q * r * s ≤ X := by
    apply le_trans _ hsx
    rw [sq]
    gcongr; omega
  have h₂ : p * q * p * s ≤ (p - 2) * Y := by
    calc
      p * q * p * s = q * (p ^ 2 * s) := by ring
      _ ≤ (p - 2) * Y := by gcongr <;> omega
  have h₃ : p * q * p * r ≤ Z := by
    calc
      p * q * p * r ≤ p * p * p * r := by gcongr; omega
      _ = p ^ 3 * r := by ring
      _ ≤ _ := hsz
  linarith only [mul_lt_mul_of_pos_left hlt hp0,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ Y * Z by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ X * Z by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ X * Y by positivity)]

lemma double_middle_cap {p r s q X Y Z K : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hss : s < p ^ 2 * r) (hrs : r * s < p ^ 6)
    (hx : p ^ 10 ≤ X) (hy : Y = r ^ 4) (hz : s ^ 4 ≤ Z)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * Y)
    (h : X * Z < K * (p * X + s * Z))
    (h₁ : X < p * r * s ∨ Y < p * r * s ∨ Z < p * r * s)
    (hlt : X * Y * Z < q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z)) :
    False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hps := hr.trans hs
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hy0 : 0 < Y := by rw [hy]; positivity
  have hz0 : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hx' : p ^ 2 * r * s ≤ X := by
    calc
      p ^ 2 * r * s = p ^ 2 * (r * s) := by ring
      _ ≤ p ^ 2 * p ^ 6 := by gcongr
      _ = p ^ 8 := by ring
      _ ≤ p ^ 10 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ _ := hx
  have h3 : r ^ 3 < p * s := by
    have hn : p * r * s ≤ X := le_trans (by
      have hv : p ≤ p ^ 2 := le_self_pow₀ (by omega) (by decide)
      gcongr) hx'
    have hn' : p * r * s ≤ Z := by
      calc
        p * r * s ≤ s * s * s := by gcongr
        _ = s ^ 3 := by ring
        _ ≤ s ^ 4 := pow_le_pow_right₀ (by omega) (by decide)
        _ ≤ _ := hz
    have hys : Y < p * r * s := by omega
    apply lt_of_mul_lt_mul_left _ hr0.le
    linarith only [hys,hy]
  have hs2 : r ^ 2 < s := by
    apply lt_of_mul_lt_mul_left _ hr0.le
    linarith only [h3,mul_lt_mul_of_pos_right hr hs0]
  have hz' : p ^ 3 * r ≤ Z := by
    calc
      p ^ 3 * r ≤ s ^ 3 * s := by gcongr
      _ = s ^ 4 := by ring
      _ ≤ _ := hz
  have hY := extra_weight hq hp hr hs hx0 hy0 hz0 hx' hz' hlt
  have h4 : r ^ 3 ≤ p ^ 4 := by
    apply le_of_mul_le_mul_right _ hr0
    linarith only [hY,hy,mul_lt_mul_of_pos_left hss (show 0 < p ^ 2 by positivity)]
  have hsmall : r ^ 2 ≤ p ^ 3 := by
    apply le_of_mul_le_mul_right _ hr0
    linarith only [h3,mul_lt_mul_of_pos_left hss hp0]
  have hwide : p ^ 2 * Y * p ≤ Z := by
    rw [hy]
    calc
      p ^ 2 * r ^ 4 * p ≤ r ^ 2 * r ^ 4 * r := by gcongr
      _ = r ^ 7 := by ring
      _ ≤ r ^ 8 := pow_le_pow_right₀ (by omega) (by decide)
      _ = (r ^ 2) ^ 4 := by ring
      _ ≤ s ^ 4 := by gcongr
      _ ≤ _ := hz
  have hX := rescale_pair (by omega) hp0 hs0 hy0 hx0 hz0 hk hk' h hwide
  apply hX.not_ge
  refine le_trans ?_ hx
  rw [hy]
  calc
    p * r ^ 4 * s ≤ p * r ^ 4 * (p ^ 2 * r) := by gcongr
    _ = p ^ 3 * r ^ 3 * r ^ 2 := by ring
    _ ≤ p ^ 3 * p ^ 4 * p ^ 3 := by gcongr
    _ = _ := by ring

lemma outside_corner {p q r s X Y Z K : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hr2 : r < 2 * (p - 1) ^ 2)
    (hss : s < p ^ 2 * r) (hrs : r * s < p ^ 6)
    (hx : p ^ 8 ≤ X) (hy : r ^ 6 ≤ Y) (hz : 0 < Z)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * Z)
    (h : X * Y < K * (p * X + r * Y))
    (h₂ : X < 2 * p * Z * r ∨ Y < 2 * p * Z * p)
    (h₁ : X < 3 * q * r * s ∨ Y < 3 * q * p * s ∨ Z < 3 * q * p * r) :
    False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hq0 : 0 < q := by omega
  rcases h₁ with h' | h' | h'
  · apply h'.not_ge
    refine le_trans ?_ hx
    calc
      3 * q * r * s = 3 * q * (r * s) := by ring
      _ ≤ p * p * p ^ 6 := by gcongr <;> omega
      _ = _ := by ring
  · apply h'.not_ge
    refine le_trans ?_ hy
    calc
      3 * q * p * s ≤ 3 * q * p * (p ^ 2 * r) := by gcongr
      _ ≤ r * r * r * (r ^ 2 * r) := by gcongr <;> omega
      _ = _ := by ring
  · exact large_requires_small (by omega) hr hs hr2 hx hy hz hk hk' h h₂
      (h'.trans_le (by gcongr; omega))

lemma middle_five_first_three {p q r s X Y Z K : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hss : s < p ^ 2 * r) (hx : X = p ^ 6) (hy : r ^ 10 ≤ Y) (hz : Z = s ^ 2)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * Z)
    (h : X * Y < K * (p * X + r * Y))
    (h₃ : Y < p * X * Z)
    (h₁ : X < 3 * q * r * s ∨ Y < 3 * q * p * s ∨ Z < 3 * q * p * r)
    (h₁' : X < p * r * s ∨ Y < p * r * s ∨ Z < p * r * s) :
    False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hq0 : 0 < q := by omega
  have hz0 : 0 < Z := by rw [hz]; positivity
  have hr3 : r ^ 2 ≤ p ^ 3 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < r ^ 2 by positivity)
    calc
      (r ^ 2) ^ 4 * r ^ 2 = r ^ 10 := by ring
      _ ≤ Y := hy
      _ ≤ p * X * Z := h₃.le
      _ = p * p ^ 6 * s ^ 2 := by rw [hx,hz]
      _ ≤ p * p ^ 6 * (p ^ 2 * r) ^ 2 := by gcongr
      _ = p ^ 11 * r ^ 2 := by ring
      _ ≤ p ^ 12 * r ^ 2 := by gcongr; omega
      _ = _ := by ring
  have hpx : p * r * s ≤ X := by
    rw [hx]
    calc
      p * r * s ≤ p * r * (p ^ 2 * r) := by gcongr
      _ = p ^ 3 * r ^ 2 := by ring
      _ ≤ p ^ 3 * p ^ 3 := by gcongr
      _ = _ := by ring
  have hpy : 3 * p * p * s ≤ Y := by
    calc
      3 * p * p * s ≤ 3 * p * p * (p ^ 2 * r) := by gcongr
      _ ≤ r * r * r * (r ^ 2 * r) := by gcongr; omega
      _ = r ^ 6 := by ring
      _ ≤ r ^ 10 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ _ := hy
  have hpyr : p * r * s ≤ Y := by
    calc
      p * r * s ≤ p * r * (p ^ 2 * r) := by gcongr
      _ ≤ r * r * (r ^ 2 * r) := by gcongr
      _ = r ^ 5 := by ring
      _ ≤ r ^ 10 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ _ := hy
  have hsz : Z < p * r * s := by omega
  have hpr : s < p * r := by
    apply lt_of_mul_lt_mul_right _ hs0.le
    linarith only [hsz,hz]
  rcases h₁ with h' | h' | h'
  · apply h'.not_ge
    rw [hx]
    calc
      3 * q * r * s ≤ 3 * p * r * (p * r) := by gcongr; omega
      _ = 3 * p ^ 2 * r ^ 2 := by ring
      _ ≤ p * p ^ 2 * p ^ 3 := by gcongr; omega
      _ = _ := by ring
  · exact h'.not_ge (le_trans (by gcongr; omega) hpy)
  · apply fifth_middle (by omega) hr hx hy hz0 hk hk' h h₃
    calc
      Z < 3 * q * p * r := h'
      _ ≤ 3 * p * p * r := by gcongr; omega
      _ = _ := by ring

-- First classification into 33 exponent triples.

set_option maxHeartbeats 3200000 in
lemma bounded_shapes {p r s q X Y Z A B C : ℤ} {a b c : ℕ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : X = (p ^ a) ^ 2) (hY : Y = (r ^ b) ^ 2) (hZ : Z = (s ^ c) ^ 2)
    (hA : (p - 1) * A + 1 = p * X) (hB : (r - 1) * B + 1 = r * Y)
    (hC : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    p < 3 * (q + 1) ∧ (p - q - 1) * r < 2 * (q + 1) * (p - 1) ∧
    s < (q + 1) * p ^ 2 * (r - 1) ∧
    (1 < a → 0 < (p - q - 1) * r - (q + 1) * (p - 1) ∧
      s < (q + 1) * (p - 1) * r ∧ r * s < p ^ 6) ∧
    a ≤ 6 ∧ b ≤ 5 ∧ c ≤ 3 ∧
    q = p * r * s / (p * r + p * s + r * s) ∧
    q = p * r * s / (p * r + p * s + r * s - p - r - s + 1) ∧
    (2 ≤ b → 2 ≤ c → ((a = 1 ∧ b = 2 ∧ 7 * r < 3 * s) ∨
      (2 ≤ a ∧ p ^ 3 < r * s ∧ (a ≤ 3 ∨ b = 2)))) ∧
    ((c = 1 ∧ ((b = 1 ∧ a ≤ 5) ∨ b = 2 ∨ (b = 3 ∧ a ≤ 3) ∨
       (b = 4 ∧ 2 ≤ a ∧ a ≤ 3) ∨ (b = 5 ∧ a = 2))) ∨
     (c = 2 ∧ ((b ≤ 2 ∧ a ≤ 4) ∨ (b = 3 ∧ 2 ≤ a ∧ a ≤ 3) ∨ (b = 4 ∧ a = 2))) ∨
     (c = 3 ∧ s < p ^ 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b ≤ 3) ∨ (a = 3 ∧ b = 1)))) := by
  have hq0 : 0 < q := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hx : p ^ 2 ≤ X := by
    rw [hX, ← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
  have hy : r ^ 2 ≤ Y := by
    rw [hY, ← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
  have hz : s ^ 2 ≤ Z := by
    rw [hZ, ← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx hA
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 hy hB
  obtain ⟨hsz,hzc,hcz,_⟩ := basic_size hs1 hz hC
  have hx0 := hp0.trans_le hpx
  have hy0 := hr0.trans_le hry
  have hz0 := hs0.trans_le hsz
  have hqa := mul_pos hq0 (hx0.trans hxa)
  have hqb := mul_pos hq0 (hy0.trans hyb)
  have hxy := mul_pos hqa (hy0.trans hyb)
  obtain ⟨hp',hr',hs',ha',hca,hcb,hcc,hql,hqu,hpair,hhigh⟩ :=
    sharp_parameters hq hp hr hs hoq hop hor hos ha hb hc hX hY hZ hA hB hC hg he
  refine ⟨hp',hr',hs',ha',hca,hcb,hcc,hql,hqu,hpair,?_⟩
  rcases lt_or_ge c 3 with hcsmall | hc3
  case inr => exact Or.inr (Or.inr ⟨by omega,hhigh hc3⟩)
  have hp7 : 7 ≤ p := by omega
  have hqC := mul_pos hq0 (hz0.trans hzc)
  have hrev : (q + 1) * Z * X * Y = q * C * A * B + 1 := by linarith only [he]
  have hrev' : (q + 1) * Y * X * Z = q * B * A * C + 1 := by linarith only [he]
  have hleB : q * B ≤ (p - 1) * Y :=
    (level_factor hq0 (hp.trans hr) hy hB).le.trans (mul_le_mul_of_nonneg_right (by omega) hy0.le)
  have hleC : q * C ≤ (p - 1) * Z :=
    (level_factor hq0 (hp.trans (hr.trans hs)) hz hC).le.trans
      (mul_le_mul_of_nonneg_right (by omega) hz0.le)
  have hpr' := pair_residual hp1 hr1 hqC hpx hry hA hB hrev
  have hps' := pair_residual hp1 hs1 hqb hpx hsz hA hC hrev'
  have hlev := harmonic_level hp1 hr hs hq0 hx0 hy0 hz0 hxa hyb hzc hA hB hC he
  have h₁ := first_small hp1 hr hs hq0 hx0 hy0 hz0 hA hB hC hg he
  have h₁' := first_weighted hp1 hr hs hq0 hx0 hy0 hz0 hA hB hC hg he hlev
  have h₂ := second_small' hp hq0 hr1 hs1 hx hry hsz hA hB hC he hp.le
  have h₂' := second_small' (hp.trans hr) hq0 hp1 hs1 hy hpx hsz hB hA hC hrev' hp.le
  have h₂'' := second_small' (hp.trans (hr.trans hs)) hq0 hp1 hr1 hz hpx hry hC hA hB hrev hp.le
  have h₃x : X < p * Y * Z := by
    have hlast := last_small hp0 (level_ne hoq hop Y Z) hxa hx0
      (mul_pos hqb (hz0.trans hzc)) hA (by linarith only [he])
    exact hlast.trans_le (by gcongr)
  have h₃y : Y < p * X * Z := by
    have hlast := last_small hr0 (level_ne hoq hor X Z) hyb hy0
      (mul_pos hqa (hz0.trans hzc)) hB (by linarith only [he])
    exact hlast.trans_le (by gcongr)
  have hs3 : s < p ^ 3 * r := by
    calc
      s < (q + 1) * p ^ 2 * (r - 1) := hs'
      _ ≤ p * p ^ 2 * r := by gcongr; omega
      _ = _ := by ring
  have hif : 2 ≤ a → s < p ^ 2 * r ∧ r * s < p ^ 6 := by
    intro h
    obtain ⟨_,hle,hrs⟩ := ha' h
    refine ⟨hle.trans_le ?_,hrs⟩
    calc
      (q + 1) * (p - 1) * r ≤ p * p * r := by gcongr; omega
      _ = _ := by ring
  obtain ⟨hr2,ht⟩ := window_pair hq hp hr hs hg
  have hr2' : r < 2 * p ^ 2 := hr2.trans_le (by gcongr; omega)
  have h1 : a = 1 → b ≤ 3 := by
    intro ha1
    have hmid := middle_at_most_three hp7 hr hs hs3 (by rw [hX,ha1,pow_one]) h₂ h₃y
    rw [hY] at hmid
    have := cap_from_power hr1 hmid
    omega
  have h2 : b = 1 → a ≤ 5 ∧ (2 ≤ c → a ≤ 4) := by
    intro hb1
    rcases lt_or_ge a 2 with hlow | hbig
    · omega
    obtain ⟨hs2,_⟩ := hif hbig
    have hzt : Z = s ^ 2 ∨ s ^ 4 ≤ Z := by rw [hZ]; exact first_or_high hc hs1.le
    obtain ⟨hx12,hx10⟩ := middle_square_bounds hp7 hr hs hr2' ht hs2
      (by rw [hY,hb1,pow_one]) hzt h₂' h₃x
    rw [hX] at hx12 hx10
    have := cap_from_power hp1 hx12
    refine ⟨by omega,?_⟩
    intro hc2
    have hz4 : s ^ 4 ≤ Z := by rw [hZ,← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
    have := cap_from_power hp1 (hx10 hz4)
    omega
  have h3 : 4 ≤ a → b ≤ 2 := by
    intro ha4
    by_contra! hb3
    obtain ⟨hs2,hrs⟩ := hif (by omega)
    have hx8 : p ^ 8 ≤ X := by rw [hX,← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
    have hy6 : r ^ 6 ≤ Y := by rw [hY,← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
    exact outside_corner hq hp hr hs hr2 hs2 hrs hx8 hy6 hz0 hqC hleC hpr' h₂'' h₁
  rcases lt_or_ge c 2 with hc1 | hc2
  · have hc' : c = 1 := by omega
    have h4 : a = 3 → b ≤ 4 := by
      intro ha3
      by_contra! hb5
      obtain ⟨hs2,_⟩ := hif (by omega)
      have hx6 : X = p ^ 6 := by rw [hX,ha3]; ring
      have hy10 : r ^ 10 ≤ Y := by rw [hY,← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
      have hz2 : Z = s ^ 2 := by rw [hZ,hc',pow_one]
      exact middle_five_first_three hq hp hr hs hs2 hx6 hy10 hz2 hqC hleC hpr' h₃y h₁ h₁'
    left
    refine ⟨hc',?_⟩
    by_cases h : b = 1
    · exact Or.inl ⟨h,(h2 h).1⟩
    omega
  · right; left
    refine ⟨by omega,?_⟩
    have hz4 : s ^ 4 ≤ Z := by rw [hZ,← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
    have h4 : a = 2 → b ≤ 4 := by
      intro ha2
      by_contra! hb5
      obtain ⟨hs2,_⟩ := hif (by omega)
      have hx4 : X = p ^ 4 := by rw [hX,ha2]; ring
      have hy10 : r ^ 10 ≤ Y := by rw [hY,← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
      exact fifth_interior hp7 hr hs hs2 hx4 hy10 hz4 h₁' h₂ h₃y
    have h5 : a = 3 → b ≤ 3 := by
      intro ha3
      by_contra! hb4
      obtain ⟨hs2,_⟩ := hif (by omega)
      have hx6 : X = p ^ 6 := by rw [hX,ha3]; ring
      have hy8 : r ^ 8 ≤ Y := by rw [hY,← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
      exact fourth_interior hp7 hr hs hr2' hs2 hx6 hy8 hz4 h₁' h₂
    have h6 : b = 2 → a ≤ 4 := by
      intro hb2
      by_contra! ha5
      obtain ⟨hs2,hrs⟩ := hif (by omega)
      have hx10 : p ^ 10 ≤ X := by rw [hX,← pow_mul]; exact pow_le_pow_right₀ hp1.le (by omega)
      have hy4 : Y = r ^ 4 := by rw [hY,hb2]; ring
      have hlt := weight_sum hp1 hr hs hq0 hx0 hy0 hz0 hA hB hC hg he
      exact double_middle_cap hq hp hr hs hs2 hrs hx10 hy4 hz4 hqb hleB hps' h₁' hlt
    by_cases h : b = 1
    · exact Or.inl ⟨by omega,(h2 h).2 hc2⟩
    have h' := hpair (by omega) hc2
    omega

-- The range p^5 < r*s for a = 3 and b ≥ 3. Put d = p-q-1, u = (q+1)(p-1), g = d*r-u.

lemma far_window {p r s d u g : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s) (hd : 1 ≤ d)
    (hu : 0 < u) (hu' : u ≤ (p - 1) ^ 2) (hg : 0 < g)
    (hgr : d * r = u + g) (hr2 : d * r < 2 * u)
    (hgs : g * s < u * r) (h5 : p ^ 5 < r * s) :
    u + g < p ^ 2 ∧ d ^ 2 * g < p ∧ p ^ 3 < r ^ 2 ∧ p ^ 3 < s ∧ r < p ^ 2 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hd0 : 0 < d := by omega
  have hp1 : 0 < p - 1 := by omega
  have hu2 : u < p ^ 2 := hu'.trans_lt (by nlinarith only [hp])
  have hb : d ^ 2 * g * p ^ 5 < u * (u + g) ^ 2 := by
    calc
      d ^ 2 * g * p ^ 5 < d ^ 2 * g * (r * s) := by gcongr
      _ = d ^ 2 * r * (g * s) := by ring
      _ ≤ d ^ 2 * r * (u * r) := by gcongr
      _ = u * (d * r) ^ 2 := by ring
      _ = _ := by rw [hgr]
  have hd2 : 1 ≤ d ^ 2 := one_le_pow₀ hd
  have hb' : g * p ^ 5 < u * (u + g) ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hg.le hd2)
      (by positivity)) hb
  have h4 : g < 4 * p := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 5 by positivity)
    calc
      g * p ^ 5 < u * (u + g) ^ 2 := hb'
      _ ≤ p ^ 2 * (2 * p ^ 2) ^ 2 := by gcongr; omega
      _ = _ := by ring
  have hz1 : u + g < (p + 1) ^ 2 := by linarith only [hu',h4]
  have hg' : g < p + 3 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 5 by positivity)
    calc
      g * p ^ 5 < u * (u + g) ^ 2 := hb'
      _ ≤ (p - 1) ^ 2 * ((p + 1) ^ 2) ^ 2 := by gcongr
      _ = (p ^ 2 - 1) ^ 2 * (p + 1) ^ 2 := by ring
      _ ≤ (p ^ 2) ^ 2 * (p + 1) ^ 2 := by
        have h : 0 ≤ p ^ 2 - 1 := by nlinarith only [hp]
        gcongr; omega
      _ ≤ _ := by linarith only [show 0 < p ^ 4 * (p - 1) by positivity]
  have hz : u + g < p ^ 2 := by linarith only [hu',hg',hp]
  have hr' : r < p ^ 2 := by
    linarith only [le_mul_of_one_le_left hr0.le hd,hgr,hz]
  refine ⟨hz,?_,?_,?_,hr'⟩
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 5 by positivity)
    calc
      d ^ 2 * g * p ^ 5 < u * (u + g) ^ 2 := hb
      _ ≤ p ^ 2 * (p ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  · have hs' : s < p ^ 2 * r :=
      (le_mul_of_one_le_left hs0.le (show 1 ≤ g by omega)).trans_lt
        (hgs.trans (mul_lt_mul_of_pos_right hu2 hr0))
    apply lt_of_mul_lt_mul_right _ (sq_nonneg p)
    linarith only [h5,mul_lt_mul_of_pos_left hs' hr0]
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg p)
    linarith only [h5,mul_lt_mul_of_pos_right hr' hs0]

lemma far_residual {p r s q X Y Z A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (hK : 0 < q * A) (hy : r ≤ Y) (hz : s ≤ Z)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    let H := q * A * r * s - (q + 1) * X * (r - 1) * (s - 1)
    let j := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
    j * X = q * r * s + (p - 1) * H ∧
    0 < H ∧ H * Y * Z < q * A * (r * Y + s * Z) := by
  let H := q * A * r * s - (q + 1) * X * (r - 1) * (s - 1)
  have hj : H * Y * Z = q * A * (r * Y + s * Z - 1) - (r - 1) * (s - 1) := by
    dsimp only [H]
    linear_combination -(r - 1) * (s - 1) * he -
      q * A * (s - 1) * C * hb - q * A * (r * Y - 1) * hc
  have ht : 0 < (r - 1) * (s - 1) := mul_pos (by omega) (by omega)
  have hpos : (r - 1) * (s - 1) < r * Y + s * Z - 1 := by
    nlinarith only [sq_nonneg (r - s),sq_nonneg r,sq_nonneg s,hp,hr,hs,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ r by omega),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ s by omega)]
  have hu := mul_le_mul_of_nonneg_right (show 1 ≤ q * A by omega)
    (show 0 ≤ r * Y + s * Z - 1 by omega)
  have hH : 0 < H := by
    by_contra! hn
    linarith only [hj,hpos,hu,mul_nonpos_of_nonpos_of_nonneg hn
      (mul_nonneg (show 0 ≤ Y by omega) (show 0 ≤ Z by omega))]
  dsimp only
  refine ⟨?_,hH,?_⟩
  · linear_combination - q * r * s * ha
  · dsimp only [H] at hj
    linarith only [hj,ht,hK]

-- An interval for d^2*g*J-p+4(d+1), with J = p*q*r*s-(q+1)(p-1)(r-1)(s-1).

lemma expand_quotient {p q w : ℤ} (hq : 0 < q) (hw : 0 < w) (he : p = q + w) :
    p ^ 4 - 4 * w * p ^ 3 + 2 * w ^ 2 * p ^ 2 ≤ q ^ 4 ∧
    q ^ 4 ≤ p ^ 4 - 4 * w * p ^ 3 + 6 * w ^ 2 * p ^ 2 := by
  rw [he]
  constructor
  · rw [← sub_nonneg]
    ring_nf
    positivity
  · rw [← sub_nonneg]
    ring_nf
    positivity

lemma far_sandwich {p q r s d g j u E : ℤ}
    (hp : 7 ≤ p) (hq : 0 < q) (_hr : p < r) (_hs : r < s)
    (hd : 1 ≤ d) (hg : 0 < g) (hj : 0 < j) (hu : 0 < u)
    (hpq : p = q + d + 1) (huq : u = (q + 1) * (p - 1))
    (hgr : d * r = u + g) (hgs : j = u * (r - 1) - g * s)
    (hz : u + g < p ^ 2)
    (he : E = d ^ 2 * g * j)
    (hl : q * r * s * d ^ 2 * g < E * p ^ 6)
    (hh : E * p ^ 6 < q * r * s * d ^ 2 * g + p ^ 5) :
    E < p ∧ p - 4 * (d + 1) < E ∧
    (E - p + 4 * (d + 1)) * p < 6 * d ^ 2 + 15 * d + 8 + 2 * g := by
  let z := u + g
  have hz0 : 0 < z := by dsimp only [z]; omega
  have hz2 : z < p ^ 2 := hz
  have hp0 : 0 < p := by omega
  have hp1 : 0 < p - 1 := by omega
  have hu2 : u < p ^ 2 := by omega
  have hd0 : 0 < d := by omega
  have hqp : q < p := by omega
  have hpu : u = p * q + d := by rw [huq,hpq]; ring
  have hds : d * g * s = u * (z - d) - d * j := by
    dsimp only [z]
    linear_combination u * hgr + d * hgs
  have main : q * r * s * d ^ 2 * g = q * z * (u * (z - d) - d * j) := by
    rw [← hds,show z = d * r from hgr.symm]
    ring
  have hlt : q * r * s * d ^ 2 * g < q * u * z ^ 2 := by
    rw [main]
    linarith only [show 0 < q * z * d * (u + j) by positivity]
  have hE : E < p := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 6 by positivity)
    calc
      E * p ^ 6 < q * r * s * d ^ 2 * g + p ^ 5 := hh
      _ ≤ q * u * z ^ 2 + p ^ 5 := by gcongr
      _ ≤ (p - 1) * p ^ 2 * (p ^ 2) ^ 2 + p ^ 5 := by gcongr; omega
      _ < _ := by linarith only [show 0 < p ^ 5 * (p - 1) by positivity]
  have hdj : d * j ≤ p := by
    calc
      d * j = d * 1 * 1 * j := by ring
      _ ≤ d * d * g * j := by gcongr; omega
      _ = E := by rw [he]; ring
      _ ≤ _ := hE.le
  have he4 := expand_quotient hq (show 0 < d + 1 by omega) (show p = q + (d + 1) by omega)
  refine ⟨hE,?_,?_⟩
  · have h0 : q * z * (d * u + d * j) ≤ 2 * d * p ^ 5 := by
      have hp2 : d * j ≤ d * p ^ 2 :=
        hdj.trans ((le_self_pow₀ (by omega) (by decide : 2 ≠ 0)).trans
          (le_mul_of_one_le_left (sq_nonneg p) hd))
      calc
        q * z * (d * u + d * j) ≤ p * p ^ 2 * (d * p ^ 2 + d * p ^ 2) := by gcongr
        _ = _ := by ring
    have hlow : p ^ 3 * q ^ 4 ≤ q * u * z ^ 2 := by
      have hu' : p * q ≤ u := by omega
      have hz' : p * q ≤ z := by dsimp only [z]; omega
      calc
        p ^ 3 * q ^ 4 = q * (p * q) * (p * q) ^ 2 := by ring
        _ ≤ _ := by gcongr
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 6 by positivity)
    linarith only [hl,main,h0,hlow,
      mul_le_mul_of_nonneg_right he4.1 (show 0 ≤ p ^ 3 by positivity),
      show 0 < (d ^ 2 + d + 1) * p ^ 5 by positivity]
  · have hpq' : p * q ≤ p ^ 2 := by rw [sq]; gcongr
    have hz' : z = p * q + d + g := by dsimp only [z]; rw [hpu]
    have hhigh : q * u * z ^ 2 ≤ p ^ 3 * q ^ 4 + (3 * d + 2 * g) * p ^ 5 := by
      have id' : q * u * z ^ 2 = p ^ 3 * q ^ 4 +
          q * (d * z ^ 2 + (d + g) * (p * q) * (z + p * q)) := by rw [hpu,hz']; ring
      calc
        q * u * z ^ 2 = p ^ 3 * q ^ 4 +
            q * (d * z ^ 2 + (d + g) * (p * q) * (z + p * q)) := id'
        _ ≤ p ^ 3 * q ^ 4 +
            p * (d * (p ^ 2) ^ 2 + (d + g) * (p ^ 2) * (p ^ 2 + p ^ 2)) := by gcongr
        _ = _ := by ring
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 5 by positivity)
    linarith only [hh,hlt,hhigh,show 0 < p ^ 5 by positivity,
      mul_le_mul_of_nonneg_right he4.2 (show 0 ≤ p ^ 3 by positivity)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma far_low_values :
    ∀ a : Fin 5, ∀ b c : Fin 3, ∀ i : Fin 6,
      let d := 2 * (a.val : ℤ) + 3
      let g := 2 * (b.val : ℤ) + 1
      let j := 2 * (c.val : ℤ) + 1
      let t := 2 * (i.val : ℤ) + 2
      let p := d ^ 2 * g * j + 4 * (d + 1) - t
      let q := p - d - 1
      let u := (q + 1) * (p - 1)
      13 ≤ q → t * p < 6 * d ^ 2 + 15 * d + 8 + 2 * g →
      d ∣ u + g → 3 ∣ (u + g) / d := by decide +kernel

lemma far_low_apply {p q r d u g j t : ℤ}
    (hq : 13 ≤ q) (hqr : ¬ (3 : ℤ) ∣ r)
    (hpq : p = q + d + 1) (hu : u = (q + 1) * (p - 1))
    (hgr : d * r = u + g) (hpt : p = d ^ 2 * g * j + 4 * (d + 1) - t)
    (htp : t * p < 6 * d ^ 2 + 15 * d + 8 + 2 * g)
    (hod : Odd d) (hog : Odd g) (hoj : Odd j) (hot : Even t)
    (hd : 3 ≤ d) (hg : 0 < g) (hj : 0 < j) (ht : 0 < t)
    (hd' : d < 13) (hg' : g ≤ 6) (hj' : j ≤ 6) (ht' : t ≤ 12) :
    False := by
  obtain ⟨a,had⟩ := hod
  obtain ⟨b,hbg⟩ := hog
  obtain ⟨c,hcj⟩ := hoj
  obtain ⟨i,hit⟩ := hot
  let A : Fin 5 := ⟨(a - 1).toNat, by omega⟩
  let B : Fin 3 := ⟨b.toNat, by omega⟩
  let C : Fin 3 := ⟨c.toNat, by omega⟩
  let I : Fin 6 := ⟨(i - 1).toNat, by omega⟩
  have hD : 2 * (A.val : ℤ) + 3 = d := by dsimp [A]; omega
  have hG : 2 * (B.val : ℤ) + 1 = g := by dsimp [B]; omega
  have hJ : 2 * (C.val : ℤ) + 1 = j := by dsimp [C]; omega
  have hT : 2 * (I.val : ℤ) + 2 = t := by dsimp [I]; omega
  have hQ : p - d - 1 = q := by omega
  have h := far_low_values A B C I
  dsimp only at h
  rw [hD,hG,hJ,hT,← hpt,hQ,← hu] at h
  have hl := h hq htp (by rw [← hgr]; exact dvd_mul_right _ _)
  rw [← hgr,Int.mul_ediv_cancel_left _ (by omega)] at hl
  exact hqr hl

lemma far_gap_one {p q r s u g j t : ℤ}
    (hq : 13 ≤ q) (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q)
    (hop : Odd p) (hoj : Odd j) (hot : Even t)
    (hpq : p = q + 1 + 1) (hu : u = (q + 1) * (p - 1)) (hgr : 1 * r = u + g)
    (hjg : j = u * (r - 1) - g * s)
    (hpt : p = 1 ^ 2 * g * j + 4 * (1 + 1) - t)
    (htp : t * p < 6 * 1 ^ 2 + 15 * 1 + 8 + 2 * g)
    (hg : 0 < g) (hj : 0 < j) (ht : 0 < t) (hg' : g < p) : False := by
  obtain ⟨v,hv⟩ := hop
  obtain ⟨i,hi⟩ := hot
  obtain ⟨l,hl⟩ := hoj
  norm_num at hpt htp hgr
  have hp : 19 ≤ p := by
    by_contra! h
    have h' : p = 15 ∨ q = 15 := by omega
    rcases h' with h' | h'
    · exact h3p ⟨5,by omega⟩
    · exact h3q ⟨5,by omega⟩
  have ht2 : t = 2 := by
    by_contra! ht'
    linarith only [htp,hg',hp,mul_le_mul_of_nonneg_right (show 4 ≤ t by omega)
      (show 0 ≤ p by omega)]
  rw [ht2] at hpt htp
  have hj1 : j = 1 := by
    by_contra! h
    linarith only [hpt,htp,hp,mul_le_mul_of_nonneg_left (show 3 ≤ j by omega) hg.le]
  rw [hj1,mul_one] at hpt
  have hp' : p = g + 6 := by omega
  have hq' : q = g + 4 := by omega
  have hu' : u = 25 + g * (g + 10) := by rw [hu,hp',hq']; ring
  have hdv : g ∣ (599 : ℤ) := by
    refine ⟨s - (g + 10) * (r - 1) - 25 * (g + 11),?_⟩
    rw [hj1] at hjg
    linear_combination -hjg - (r - 1 + 25) * hu' - 25 * hgr
  have hprime : Nat.Prime 599 := by norm_num
  have hv' : g.toNat ∣ 599 := by
    have hz : (g.toNat : ℤ) ∣ ((599 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hg.le]; exact hdv
    exact_mod_cast hz
  rcases (Nat.dvd_prime hprime).mp hv' with h | h <;> omega

lemma far_gap_dvd {p q r d u g j t : ℤ}
    (hpq : p = q + d + 1) (hu : u = (q + 1) * (p - 1))
    (hgr : d * r = u + g) (hpt : p = d ^ 2 * g * j + 4 * (d + 1) - t) :
    d ∣ g + (4 - t) * (3 - t) := by
  let L := d * g * j + 4
  have hp : p = d * L + 4 - t := by dsimp only [L]; linarith only [hpt]
  have hn : q + 1 = d * (L - 1) + (4 - t) := by linarith only [hpq,hp]
  refine ⟨r - ((L - 1) * (p - 1) + (4 - t) * L),?_⟩
  linear_combination - hgr - hu - (p - 1) * hn - (4 - t) * hp

lemma far_big_gap {p q r d u g j t : ℤ}
    (hq : 13 ≤ q) (hqr : ¬ (3 : ℤ) ∣ r)
    (hpq : p = q + d + 1) (hu : u = (q + 1) * (p - 1))
    (hgr : d * r = u + g) (hpt : p = d ^ 2 * g * j + 4 * (d + 1) - t)
    (htp : t * p < 6 * d ^ 2 + 15 * d + 8 + 2 * g)
    (hod : Odd d) (hog : Odd g) (hoj : Odd j) (hot : Even t)
    (hd : 3 ≤ d) (hg : 0 < g) (hj : 0 < j) (ht : 0 < t)
    (hle : d ^ 2 * g * j ≤ p) : False := by
  have h0 : 0 < d := by omega
  have h9 : 9 ≤ d ^ 2 := by nlinarith only [hd]
  have ht2 : 2 ≤ t := by obtain ⟨i,hi⟩ := hot; omega
  have htgj : 9 * t * g * j < 107 + 2 * g := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg d)
    linarith only [htp,mul_le_mul_of_nonneg_left hle ht.le,
      mul_le_mul_of_nonneg_right hd h0.le, h9, mul_le_mul_of_nonneg_right h9 hg.le]
  have hg' : g ≤ 6 := by
    have h : 18 * g ≤ 9 * t * g * j := by
      calc
        18 * g = 9 * 2 * g * 1 := by ring
        _ ≤ _ := by gcongr; omega
    omega
  have hj' : j ≤ 6 := by
    have h : 18 * j ≤ 9 * t * g * j := by
      calc
        18 * j = 9 * 2 * 1 * j := by ring
        _ ≤ _ := by gcongr; omega
    omega
  have ht' : t ≤ 12 := by
    have h : 9 * t ≤ 9 * t * g * j := by
      calc
        9 * t = 9 * t * 1 * 1 := by ring
        _ ≤ _ := by gcongr <;> omega
    obtain ⟨i,hi⟩ := hot
    omega
  apply far_low_apply hq hqr hpq hu hgr hpt htp hod hog hoj hot hd hg hj ht _ hg' hj' ht'
  by_contra! hd'
  have hs : t * g * j < 8 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg d)
    have h20 : 15 * d + 20 ≤ 2 * d ^ 2 := by nlinarith only [hd']
    linarith only [htp,mul_le_mul_of_nonneg_left hle ht.le,hg',h20]
  have ht'' : t < 8 := by
    apply lt_of_le_of_lt _ hs
    exact (le_mul_of_one_le_right ht.le (show 1 ≤ g by omega)).trans
      (le_mul_of_one_le_right (by positivity) (show 1 ≤ j by omega))
  have hg'' : g ≤ 3 := by
    have hh : 2 * g ≤ t * g * j :=
      (mul_le_mul_of_nonneg_right ht2 hg.le).trans
        (le_mul_of_one_le_right (by positivity) (show 1 ≤ j by omega))
    omega
  have hdv := far_gap_dvd hpq hu hgr hpt
  have hv : 0 < g + (4 - t) * (3 - t) ∧ g + (4 - t) * (3 - t) < d := by
    obtain ⟨i,hi⟩ := hot
    have hc : t = 2 ∨ t = 4 ∨ t = 6 := by omega
    rcases hc with rfl | rfl | rfl <;> omega
  exact hv.2.not_ge (Int.le_of_dvd hv.1 hdv)

lemma odd_sub_even {x y : ℤ} (hx : Odd x) (hy : Even y) : Odd (x - y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by ring⟩

lemma parity_term {d g j p : ℤ} (hd : Odd d) (hg : Odd g) (hj : Odd j) (hp : Odd p) :
    Even (d ^ 2 * g * j - p + 4 * (d + 1)) := by
  have ho : Odd (d ^ 2 * g * j) := ((hd.pow).mul hg).mul hj
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hp
  exact ⟨a - b + 2 * (d + 1),by omega⟩

lemma far_error_square {p r s d g K H Y Z : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s)
    (hd : 1 ≤ d) (hg : 0 < g) (hdg : d ^ 2 * g < p)
    (hr' : p ^ 3 < r ^ 2) (hs' : p ^ 3 < s) (hrs : r < p ^ 2)
    (hgs : g * s < p ^ 2 * r)
    (hy : r ^ 6 ≤ Y) (hz : s ^ 2 ≤ Z)
    (_hk : 0 < K) (hk' : K < p ^ 7)
    (hH : H * Y * Z < K * (r * Y + s * Z)) :
    d ^ 2 * g * (p - 1) * H < p ^ 5 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hd0 : 0 < d := by omega
  have hp1 : 0 < p - 1 := by omega
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hz0 : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hd2 : d ^ 2 < p := lt_of_le_of_lt (le_mul_of_one_le_right
    (sq_nonneg d) (show 1 ≤ g by omega)) hdg
  have hys : p * d ^ 2 * g * p ^ 3 * s ≤ Y := by
    calc
      p * d ^ 2 * g * p ^ 3 * s = p * d ^ 2 * p ^ 3 * (g * s) := by ring
      _ ≤ p * p * p ^ 3 * (p ^ 2 * r) := by gcongr
      _ = p * (p ^ 3) ^ 2 * r := by ring
      _ ≤ r * (r ^ 2) ^ 2 * r := by gcongr
      _ = r ^ 6 := by ring
      _ ≤ _ := hy
  have hzr : p * d ^ 2 * g * p ^ 3 * r ≤ (p - 1) * Z := by
    calc
      p * d ^ 2 * g * p ^ 3 * r = (d ^ 2 * g) * p ^ 4 * r := by ring
      _ ≤ (p - 1) * p ^ 4 * p ^ 2 := by gcongr; omega
      _ = (p - 1) * (p ^ 3) ^ 2 := by ring
      _ ≤ (p - 1) * s ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have hh : H * Y * Z < p ^ 7 * (r * Y + s * Z) := hH.trans_le (by gcongr)
  have h0 : p * d ^ 2 * g * (p - 1) * (H * Y * Z) <
      p * d ^ 2 * g * p * (p ^ 7 * (r * Y + s * Z)) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hh
      (show 0 < p * d ^ 2 * g * (p - 1) by positivity))
    gcongr; omega
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ p * Y * Z by positivity)
  linarith only [h0,mul_le_mul_of_nonneg_right hys (show 0 ≤ p ^ 5 * Z by positivity),
    mul_le_mul_of_nonneg_right hzr (show 0 ≤ p ^ 5 * Y by positivity)]

set_option maxHeartbeats 2100000 in
lemma no_wide_triple {p q r s X Y Z A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q) (h3r : ¬ (3 : ℤ) ∣ r)
    (hx : X = p ^ 6) (hy : r ^ 6 ≤ Y) (hz : s ^ 2 ≤ Z) (h5 : p ^ 5 < r * s)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1)
    (hpos : 0 < (p - q - 1) * r - (q + 1) * (p - 1)) : False := by
  let d := p - q - 1
  let u := (q + 1) * (p - 1)
  let g := d * r - u
  let j := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  let H := q * A * r * s - (q + 1) * X * (r - 1) * (s - 1)
  let E := d ^ 2 * g * j
  let t := E - p + 4 * (d + 1)
  have hp7 : 7 ≤ p := by omega
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hps := hr.trans hs
  have hd : 1 ≤ d := by dsimp only [d]; omega
  have hu : 0 < u := mul_pos (by omega) (by omega)
  have hg0 : 0 < g := hpos
  have hj : 0 < j := sub_pos.mpr hg
  have hgr : d * r = u + g := by dsimp only [g]; ring
  have hu' : u ≤ (p - 1) ^ 2 := by dsimp only [u]; rw [sq]; gcongr; omega
  have hr2 : d * r < 2 * u := by
    dsimp only [d,u]
    linarith only [(global_integers (by omega) hp hr hs hg).2]
  have hjg : j = u * (r - 1) - g * s := by dsimp only [j,g,d,u]; ring
  have hgs : g * s < u * r := by linarith only [hjg,hu,hj]
  have hpq : p = q + d + 1 := by dsimp only [d]; omega
  have hx2 : p ^ 2 ≤ X := by rw [hx]; exact pow_le_pow_right₀ hp1.le (by decide)
  have hy2 := (pow_le_pow_right₀ (by omega : 1 ≤ r) (by decide : 2 ≤ 6)).trans hy
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx2 ha
  obtain ⟨hry,hyb,_,_⟩ := basic_size (by omega) hy2 hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size (by omega) hz hc
  have hx0 := hp0.trans_le hpx
  have hy0 := hr0.trans_le hry
  have hz0 := hs0.trans_le hsz
  have hk := mul_pos hq0 (hx0.trans hxa)
  obtain ⟨hzu,hdg,hr3,hs3,hr2'⟩ := far_window hp7 hr hs hd hu hu' hg0 hgr hr2 hgs h5
  obtain ⟨heX,hH,hH'⟩ := far_residual hp1 hr hs hk hry hsz ha hb hc he
  change j * X = q * r * s + (p - 1) * H at heX
  change 0 < H at hH
  have hk' : q * A < p ^ 7 := by
    calc
      q * A < (q + 1) * X := level_factor hq0 hp hx2 ha
      _ ≤ p * X := by gcongr
      _ = _ := by rw [hx]; ring
  have hgs' : g * s < p ^ 2 * r := hgs.trans_le
    (mul_le_mul_of_nonneg_right (by omega) hr0.le)
  have herr : d ^ 2 * g * (p - 1) * H < p ^ 5 :=
    far_error_square hp7 hr hs hd hg0 hdg hr3 hs3 hr2' hgs' hy hz hk hk' hH'
  have heq : E * p ^ 6 = q * r * s * d ^ 2 * g + d ^ 2 * g * (p - 1) * H := by
    dsimp only [E]
    rw [hx] at heX
    linear_combination d ^ 2 * g * heX
  have hl : q * r * s * d ^ 2 * g < E * p ^ 6 := by
    have hp' : 0 < p - 1 := by omega
    have hd0 : 0 < d := by omega
    rw [heq]
    exact lt_add_of_pos_right _ (by positivity)
  have hh : E * p ^ 6 < q * r * s * d ^ 2 * g + p ^ 5 := by omega
  obtain ⟨hE,hpos',htp⟩ := far_sandwich hp7 hq0 hr hs hd hg0 hj hu hpq rfl hgr hjg
    hzu (show E = d ^ 2 * g * j from rfl) hl hh
  have ht : 0 < t := by dsimp only [t]; omega
  have hpt : p = d ^ 2 * g * j + 4 * (d + 1) - t := by dsimp only [t,E]; ring
  have hod : Odd d := by
    have huq := odd_sub_even hop hoq.add_one
    convert huq using 1
    dsimp only [d]; ring
  have hog : Odd g := odd_sub_even (hod.mul hor) (hoq.add_one.mul_right _)
  have hoj : Odd j := odd_sub_even (((hop.mul hoq).mul hor).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  have hot : Even t := parity_term hod hog hoj hop
  rcases eq_or_ne d 1 with he1 | he1
  · have hg' : g < p := by rw [he1] at hdg; simpa using hdg
    have huq : u = (q + 1) * (p - 1) := rfl
    change t * p < 6 * d ^ 2 + 15 * d + 8 + 2 * g at htp
    rw [he1] at hpq hgr hpt htp
    exact far_gap_one hq h3p h3q hop hoj hot hpq huq hgr hjg hpt htp hg0 hj ht hg'
  · have hd3 : 3 ≤ d := by obtain ⟨v,hv⟩ := hod; omega
    exact far_big_gap hq h3r hpq rfl hgr hpt htp hod hog hoj hot hd3 hg0 hj ht hE.le

-- For a = 3 and b ≥ 3 only (3,3,1) can remain.

lemma near_large {p q r s X Y Z K : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hx : X = p ^ 6) (hy : r ^ 6 ≤ Y) (hz : s ^ 2 ≤ Z)
    (hr2 : r ^ 2 ≤ p ^ 3)
    (hpr : Z < p * r * s)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * Z)
    (h : X * Y < K * (p * X + r * Y))
    (hlt : X * Y * Z < q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z)) :
    False := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hq0 : 0 < q := by omega
  have hx0 : 0 < X := by rw [hx]; positivity
  have hy0 : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hz0 : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hs' : s < p * r := by
    apply lt_of_mul_lt_mul_right _ hs0.le
    linarith only [hz,hpr]
  have hX : p * q * r * s ≤ X := by
    calc
      p * q * r * s ≤ p * p * r * (p * r) := by gcongr; omega
      _ = p ^ 3 * r ^ 2 := by ring
      _ ≤ p ^ 3 * p ^ 3 := by gcongr
      _ = X := by rw [hx]; ring
  have hY : p * q * p * s ≤ Y := by
    calc
      p * q * p * s ≤ p * p * p * (p * r) := by gcongr; omega
      _ ≤ r * r * r * (r * r) := by gcongr
      _ = r ^ 5 := by ring
      _ ≤ r ^ 6 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ _ := hy
  have hZ : Z < p ^ 2 * r := by
    by_contra! hu
    have h' : p * q * p * r ≤ (p - 2) * Z := by
      calc
        p * q * p * r = q * (p ^ 2 * r) := by ring
        _ ≤ (p - 2) * Z := by gcongr <;> omega
    linarith only [mul_lt_mul_of_pos_left hlt hp0,
      mul_le_mul_of_nonneg_right hX (show 0 ≤ Y * Z by positivity),
      mul_le_mul_of_nonneg_right hY (show 0 ≤ X * Z by positivity),
      mul_le_mul_of_nonneg_right h' (show 0 ≤ X * Y by positivity)]
  have hw : p ^ 2 * Z * p ≤ Y := by
    calc
      p ^ 2 * Z * p ≤ p ^ 2 * (p ^ 2 * r) * p := by gcongr
      _ ≤ r ^ 2 * (r ^ 2 * r) * r := by gcongr
      _ = r ^ 6 := by ring
      _ ≤ _ := hy
  have h' := rescale_pair (by omega) hp0 hr0 hz0 hx0 hy0 hk hk' h hw
  apply h'.not_ge
  calc
    p * Z * r ≤ p * (p ^ 2 * r) * r := by gcongr
    _ = p ^ 3 * r ^ 2 := by ring
    _ ≤ p ^ 3 * p ^ 3 := by gcongr
    _ = X := by rw [hx]; ring

set_option maxHeartbeats 1300000 in
lemma restrict_triple {p q r s X Y Z A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q) (h3r : ¬ (3 : ℤ) ∣ r)
    (hx : X = p ^ 6) (hy : r ^ 6 ≤ Y) (hz : s ^ 2 ≤ Z)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1)
    (hpos : 0 < (p - q - 1) * r - (q + 1) * (p - 1)) :
    p ^ 3 < r ^ 2 ∧ Y < r ^ 8 ∧ Z < s ^ 4 ∧ s < p * r := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hps := hr.trans hs
  have hx2 : p ^ 2 ≤ X := by rw [hx]; exact pow_le_pow_right₀ hp1.le (by decide)
  have hy2 := (pow_le_pow_right₀ (by omega : 1 ≤ r) (by decide : 2 ≤ 6)).trans hy
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx2 ha
  obtain ⟨hry,hyb,_,_⟩ := basic_size (by omega) hy2 hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size (by omega) hz hc
  have hx0 := hp0.trans_le hpx
  have hy0 := hr0.trans_le hry
  have hz0 := hs0.trans_le hsz
  have h5 : r * s ≤ p ^ 5 := by
    by_contra! h
    exact no_wide_triple hq hp hr hs hoq hop hor hos h3p h3q h3r hx hy hz h ha hb hc hg he hpos
  have hlev := harmonic_level hp1 hr hs hq0 hx0 hy0 hz0 hxa hyb hzc ha hb hc he
  have h₁ := first_weighted hp1 hr hs hq0 hx0 hy0 hz0 ha hb hc hg he hlev
  have hx' : p * r * s ≤ X := by
    linarith only [hx,mul_le_mul_of_nonneg_left h5 hp0.le]
  have hxy : X ≤ Y := by rw [hx]; exact (pow_le_pow_left₀ hp0.le hr.le _).trans hy
  have hZ : Z < p * r * s := by omega
  have hs' : s < p * r := by
    apply lt_of_mul_lt_mul_right _ hs0.le
    linarith only [hz,hZ]
  have hr' : p ^ 3 < r ^ 2 := by
    by_contra! hr'
    have hk := mul_pos hq0 (hz0.trans hzc)
    have hk' : q * C ≤ (p - 1) * Z :=
      (level_factor hq0 (hp.trans hps) hz hc).le.trans (mul_le_mul_of_nonneg_right (by omega) hz0.le)
    have h := pair_residual (by omega) (by omega) hk hpx hry ha hb
      (show (q + 1) * Z * X * Y = q * C * A * B + 1 by linarith only [he])
    exact near_large (by omega) hp hr hs hx hy hz hr' hZ hk hk' h
      (weight_sum hp1 hr hs hq0 hx0 hy0 hz0 ha hb hc hg he)
  refine ⟨hr',?_,?_,hs'⟩
  · have hY : Y < (q + 1) * X * Z :=
      last_small hr0 (level_ne hoq hor X Z) hyb hy0
        (mul_pos (mul_pos hq0 (hx0.trans hxa)) (hz0.trans hzc)) hb (by linarith only [he])
    calc
      Y < (q + 1) * X * Z := hY
      _ ≤ p * X * (p * r * s) := by gcongr
      _ ≤ p * X * (p * r * (p * r)) := by gcongr
      _ = (p ^ 3) ^ 3 * r ^ 2 := by rw [hx]; ring
      _ ≤ (r ^ 2) ^ 3 * r ^ 2 := by gcongr
      _ = _ := by ring
  · calc
      Z < p * r * s := hZ
      _ ≤ s * s * s := by gcongr
      _ = s ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

-- For (2,4,2), estimate a polynomial in the three odd remainders J, H and D.

set_option maxHeartbeats 1700000 in
lemma reciprocal_bounds {w v : ℚ} (hw : 0 ≤ w) (hv : v * (1 + w) = 1) (n : ℕ) :
    let a := (n : ℚ)
    let b := 1 - a * w
    let c := b + a * (a + 1) / 2 * w ^ 2
    let d := c - a * (a + 1) * (a + 2) / 6 * w ^ 3
    let e := d + a * (a + 1) * (a + 2) * (a + 3) / 24 * w ^ 4
    b ≤ v ^ n ∧ v ^ n ≤ c ∧ d ≤ v ^ n ∧ v ^ n ≤ e := by
  have hw1 : 0 < 1 + w := by linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    have he : v ^ (n + 1) * (1 + w) = v ^ n := by
      rw [pow_succ,mul_assoc,hv,mul_one]
    push_cast
    refine ⟨?_,?_,?_,?_⟩
    · apply le_of_mul_le_mul_right _ hw1
      have hm : 0 ≤ ((n : ℚ) + 1) * w ^ 2 := by positivity
      linarith only [he,h₁,hm]
    · apply le_of_mul_le_mul_right _ hw1
      have hm : 0 ≤ ((n : ℚ) + 1) * ((n : ℚ) + 2) * w ^ 3 := by positivity
      linarith only [he,h₂,hm]
    · apply le_of_mul_le_mul_right _ hw1
      have hm : 0 ≤ ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * w ^ 4 := by positivity
      linarith only [he,h₃,hm]
    · apply le_of_mul_le_mul_right _ hw1
      have hm : 0 ≤ ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) *
          ((n : ℚ) + 4) * w ^ 5 := by positivity
      linarith only [he,h₄,hm]

set_option maxHeartbeats 2200000 in
lemma taylor_combine {x y v : ℚ} (hx : 0 < x) (hy : 0 < y) (hv : v * (1 + (x + y)) = 1) :
    let F := v ^ 45 + 45 * x * v ^ 26 + 45 * y * v ^ 18 + 135 * x ^ 2 * v ^ 7 - 1
    let S := 90 * x * y + 225 * y ^ 2 -
      15 * (x + y) * (91 * x ^ 2 + 596 * x * y + 568 * y ^ 2)
    S - 200000 * (x + y) ^ 4 ≤ F ∧ F ≤ S + 200000 * (x + y) ^ 4 := by
  have hw : 0 ≤ x + y := by positivity
  have a := reciprocal_bounds hw hv 45
  have b := reciprocal_bounds hw hv 26
  have c := reciprocal_bounds hw hv 18
  have d := reciprocal_bounds hw hv 7
  norm_num at a b c d
  have h₁ : 0 ≤ x * (x + y) ^ 3 := by positivity
  have h₂ : 0 ≤ y * (x + y) ^ 3 := by positivity
  have h₃ : 0 ≤ x ^ 2 * (x + y) ^ 2 := by positivity
  have h₄ : 0 ≤ x * y * (x + y) ^ 2 := by positivity
  have h₅ : 0 ≤ y ^ 2 * (x + y) ^ 2 := by positivity
  dsimp only
  constructor
  · linarith only [a.2.2.1, mul_le_mul_of_nonneg_left b.2.2.1 hx.le,
      mul_le_mul_of_nonneg_left c.2.2.1 hy.le, mul_le_mul_of_nonneg_left d.1 (sq_nonneg x),
      h₁,h₂]
  · linarith only [a.2.2.2, mul_le_mul_of_nonneg_left b.2.1 hx.le,
      mul_le_mul_of_nonneg_left c.2.1 hy.le, mul_le_mul_of_nonneg_left d.2.1 (sq_nonneg x),
      h₃,h₄,h₅]

lemma taylor_interval {x y v : ℚ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 900000 * x ≤ 1) (hy' : 289 * y ≤ x) (hxy : 3179 * x ^ 2 ≤ y)
    (hv : v * (1 + (x + y)) = 1) :
    let F := v ^ 45 + 45 * x * v ^ 26 + 45 * y * v ^ 18 + 135 * x ^ 2 * v ^ 7 - 1
    894 * x * y ≤ 10 * F ∧ 10 * F ≤ 908 * x * y := by
  have hw : 100 * (x + y) ≤ 101 * x := by linarith only [hy',hy]
  have hw4 : 200000 * (x + y) ^ 4 ≤ x ^ 3 := by
    have h : (100 * (x + y)) ^ 4 ≤ (101 * x) ^ 4 := by gcongr
    linarith only [h,mul_le_mul_of_nonneg_right hx' (show 0 ≤ x ^ 3 by positivity),
      show 0 < x ^ 3 by positivity]
  have hq : 91 * x ^ 2 + 596 * x * y + 568 * y ^ 2 ≤ 95 * x ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hy' hx.le,
      mul_le_mul_of_nonneg_right hy' hy.le,sq_nonneg x]
  have ht : 15 * (x + y) * (91 * x ^ 2 + 596 * x * y + 568 * y ^ 2) ≤ 1500 * x ^ 3 := by
    have h := mul_le_mul hw hq (by positivity) (by positivity)
    linarith only [h,show 0 < x ^ 3 by positivity]
  obtain ⟨h₁,h₂⟩ := taylor_combine hx hy hv
  dsimp only at h₁ h₂ ⊢
  have h3 := mul_le_mul_of_nonneg_left hxy hx.le
  have h4 := mul_le_mul_of_nonneg_right hy' hy.le
  constructor
  · linarith only [hw4,ht,h₁,h3,sq_nonneg y,show 0 < x ^ 3 by positivity]
  · linarith only [hw4,h₂,h3,h4,show 0 < x ^ 3 by positivity,
      show 0 < 15 * (x + y) * (91 * x ^ 2 + 596 * x * y + 568 * y ^ 2) by positivity,
      show 0 < x * y by positivity]

lemma unit_product {a b c d : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  calc
    |a * b - c * d| = |(a - c) * d + a * (b - d)| := by ring_nf
    _ ≤ |(a - c) * d| + |a * (b - d)| := abs_add_le _ _
    _ = |a - c| * d + a * |b - d| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hd]
    _ ≤ |a - c| * 1 + 1 * |b - d| := by gcongr
    _ = _ := by ring

lemma unit_power {a b : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (n : ℕ) : |a ^ n - b ^ n| ≤ n * |a - b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have h := unit_product (b := a) (c := b ^ n) (pow_nonneg ha n)
      (pow_le_one₀ ha ha') hb hb'
    push_cast
    linarith only [h,ih]

lemma unit_monomial {a b c u v δ : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (haδ : |a - u| ≤ δ) (hbδ : |b - v| ≤ δ) (hcδ : |c - v| ≤ δ)
    (i j k : ℕ) : |a ^ i * b ^ j * c ^ k - u ^ i * v ^ j * v ^ k| ≤
      ((i : ℚ) + j + k) * δ := by
  refine (unit_product (mul_nonneg (pow_nonneg ha i) (pow_nonneg hb j))
    (mul_le_one₀ (pow_le_one₀ ha ha') (pow_nonneg hb j) (pow_le_one₀ hb hb'))
    (pow_nonneg hv k) (pow_le_one₀ hv hv')).trans ?_
  have hx := unit_product (b := b ^ j) (c := u ^ i) (pow_nonneg ha i)
    (pow_le_one₀ ha ha') (pow_nonneg hv j) (pow_le_one₀ hv hv')
  have h₁ := (unit_power ha ha' hu hu' i).trans (mul_le_mul_of_nonneg_left haδ (by positivity))
  have h₂ := (unit_power hb hb' hv hv' j).trans (mul_le_mul_of_nonneg_left hbδ (by positivity))
  have h₃ := (unit_power hc hc' hv hv' k).trans (mul_le_mul_of_nonneg_left hcδ (by positivity))
  linarith only [hx,h₁,h₂,h₃]

lemma unit_lower {u v : ℚ} (hu : 0 ≤ u) (h : u ≤ v)
    (n : ℕ) : ((n : ℚ) + 1) * (v - u) * u ^ n ≤ v ^ (n + 1) - u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have hl : u ^ (n + 1) ≤ v ^ (n + 1) := by gcongr
    have h₁ := mul_le_mul_of_nonneg_right ih hu
    have h₂ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
    rw [pow_succ u n] at h₂ ⊢
    rw [pow_succ v (n + 1),pow_succ u (n + 1)]
    linarith only [h₁,h₂]

set_option maxHeartbeats 800000 in
lemma unit_shift {x z v : ℚ} (_hx : 0 < x) (hz : 0 < z) (hz' : z ≤ x)
    (hv' : v ≤ 1) (hvu : z ≤ v) (hl : 1 - 2 * x ≤ v) :
    |(v - z) ^ 28 * v ^ 17 + 28 * z - v ^ 45| ≤ 3220 * x * z := by
  let u := v - z
  have hu : 0 ≤ u := sub_nonneg.mpr hvu
  have huv : u ≤ v := by dsimp only [u]; linarith only [hz]
  have hu' := huv.trans hv'
  have hv : 0 ≤ v := hu.trans huv
  have hv17 : v ^ 17 ≤ 1 := pow_le_one₀ hv hv'
  have h₁ : 28 * z * (u ^ 27 * v ^ 17) ≤ v ^ 45 - u ^ 28 * v ^ 17 := by
    have h := unit_lower hu huv 27
    norm_num at h
    rw [show v - u = z by dsimp only [u]; ring] at h
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ v ^ 17 by positivity)]
  have h₂ : v ^ 45 - u ^ 28 * v ^ 17 ≤ 28 * z := by
    have h := unit_power hv hv' hu hu' 28
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu huv _)),
      abs_of_nonneg (sub_nonneg.mpr huv),show v - u = z by dsimp only [u]; ring] at h
    norm_num at h
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ v ^ 17 by positivity),
      mul_le_mul_of_nonneg_left hv17 hz.le]
  have h₃ : 1 - 115 * x ≤ u ^ 27 * v ^ 17 := by
    have hh := unit_power (show (0 : ℚ) ≤ 1 by norm_num) le_rfl hu hu' 27
    have hh' := unit_power (show (0 : ℚ) ≤ 1 by norm_num) le_rfl hv hv' 17
    rw [one_pow,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hu hu')),
      abs_of_nonneg (sub_nonneg.mpr hu')] at hh
    rw [one_pow,abs_of_nonneg (sub_nonneg.mpr hv17),abs_of_nonneg (sub_nonneg.mpr hv')] at hh'
    norm_num at hh hh'
    have hprod := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hu hu' (n := 27))) (sub_nonneg.mpr hv17)
    have h₄ : 1 - 3 * x ≤ u := by dsimp only [u]; linarith only [hl,hz']
    linarith only [hh,hh',hl,h₄,hprod]
  change |u ^ 28 * v ^ 17 + 28 * z - v ^ 45| ≤ _
  rw [abs_of_nonneg (by linarith only [h₂] : 0 ≤ u ^ 28 * v ^ 17 + 28 * z - v ^ 45)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₃ hz.le]

set_option maxHeartbeats 2000000 in
lemma product_error {a b c x y z v : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 900000 * x ≤ 1) (hy' : 289 * y ≤ x) (hz' : 400000 * z ≤ y)
    (hv' : v ≤ 1) (hl : 1 - 2 * x ≤ v)
    (haδ : |a - (v - z)| ≤ 5 * x * z) (hbδ : |b - v| ≤ 5 * x * z)
    (hcδ : |c - v| ≤ 5 * x * z) :
    let F := a ^ 28 * b ^ 12 * c ^ 5 +
      45 * x * (a ^ 16 * b ^ 7 * c ^ 3) + 45 * y * (a ^ 11 * b ^ 5 * c ^ 2) +
      135 * x ^ 2 * (a ^ 4 * b ^ 2 * c) + 28 * z - 1
    let F₀ := v ^ 45 + 45 * x * v ^ 26 + 45 * y * v ^ 18 + 135 * x ^ 2 * v ^ 7 - 1
    |F - F₀| ≤ 10000 * x * z := by
  have hzy : z ≤ x := by linarith only [hz',hy',hz]
  have hzx : z ≤ v := by linarith only [hzy,hl,hx']
  have hv0 := hz.le.trans hzx
  have hu0 := sub_nonneg.mpr hzx
  have hu1 : v - z ≤ 1 := by linarith only [hv',hz]
  have ht : 5 * x * z ≤ z := by
    linarith only [mul_le_mul_of_nonneg_right hx' hz.le,hz]
  have hu := unit_monomial ha ha' hb hb' hc hc' hu0 hu1 hv0 hv' haδ hbδ hcδ 28 12 5
  have h1 : |a - v| ≤ 2 * z := by
    rw [abs_le] at haδ ⊢
    constructor <;> linarith only [haδ.1,haδ.2,ht,hz]
  have h2 : |b - v| ≤ 2 * z := by linarith only [hbδ,ht,hz]
  have h3 : |c - v| ≤ 2 * z := by linarith only [hcδ,ht,hz]
  have hm := unit_monomial ha ha' hb hb' hc hc' hv0 hv' hv0 hv' h1 h2 h3
  have hA := hm 16 7 3
  have hB := hm 11 5 2
  have hC := hm 4 2 1
  rw [show (v-z) ^ 28 * v ^ 12 * v ^ 5 = (v-z) ^ 28 * v ^ 17 by ring] at hu
  rw [show v ^ 16 * v ^ 7 * v ^ 3 = v ^ 26 by ring] at hA
  rw [show v ^ 11 * v ^ 5 * v ^ 2 = v ^ 18 by ring] at hB
  rw [show v ^ 4 * v ^ 2 * v ^ 1 = v ^ 7 by ring] at hC
  have hS := unit_shift hx hz hzy hv' hzx hl
  norm_num at hu hA hB hC
  rw [abs_le] at hu hA hB hC hS
  have ha2 := mul_le_mul_of_nonneg_left hA.1 hx.le
  have ha3 := mul_le_mul_of_nonneg_left hA.2 hx.le
  have hb2 := mul_le_mul_of_nonneg_left hB.1 hy.le
  have hb3 := mul_le_mul_of_nonneg_left hB.2 hy.le
  have hc2 := mul_le_mul_of_nonneg_left hC.1 (sq_nonneg x)
  have hc3 := mul_le_mul_of_nonneg_left hC.2 (sq_nonneg x)
  have hyz := mul_le_mul_of_nonneg_right hy' hz.le
  have hxz := mul_le_mul_of_nonneg_right hx' (show 0 ≤ x * z by positivity)
  dsimp only
  rw [abs_le]
  constructor
  · linarith only [hu.1,hS.1,ha2,hb2,hc2,hyz,hxz,mul_pos hx hz,mul_pos hy hz]
  · linarith only [hu.2,hS.2,ha3,hb3,hc3,hyz,hxz,mul_pos hx hz,mul_pos hy hz]

set_option maxHeartbeats 800000 in
lemma normalized_interval {a b c x y z v : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 900000 * x ≤ 1) (hy' : 289 * y ≤ x) (hz' : 400000 * z ≤ y)
    (hxy : 3179 * x ^ 2 ≤ y)
    (hv' : v ≤ 1) (hl : 1 - 2 * x ≤ v) (hv : v * (1 + (x + y)) = 1)
    (haδ : |a - (v - z)| ≤ 5 * x * z) (hbδ : |b - v| ≤ 5 * x * z)
    (hcδ : |c - v| ≤ 5 * x * z) :
    let F := a ^ 28 * b ^ 12 * c ^ 5 +
      45 * x * (a ^ 16 * b ^ 7 * c ^ 3) + 45 * y * (a ^ 11 * b ^ 5 * c ^ 2) +
      135 * x ^ 2 * (a ^ 4 * b ^ 2 * c) + 28 * z - 1
    89 * x * y < a * F ∧ a * F < 91 * x * y := by
  have hdiff := product_error ha ha' hb hb' hc hc' hx hy hz hx' hy' hz' hv' hl haδ hbδ hcδ
  obtain ⟨h₁,h₂⟩ := taylor_interval hx hy hx' hy' hxy hv
  have hzx : z ≤ x := by linarith only [hz',hy',hz]
  have ht : 5 * x * z ≤ z := by
    linarith only [mul_le_mul_of_nonneg_right hx' hz.le,hz]
  have ha99 : 999 ≤ 1000 * a := by
    rw [abs_le] at haδ
    linarith only [haδ.1,hl,hzx,hx',ht]
  let F := a ^ 28 * b ^ 12 * c ^ 5 +
      45 * x * (a ^ 16 * b ^ 7 * c ^ 3) + 45 * y * (a ^ 11 * b ^ 5 * c ^ 2) +
      135 * x ^ 2 * (a ^ 4 * b ^ 2 * c) + 28 * z - 1
  dsimp only at hdiff h₁ h₂
  rw [abs_le] at hdiff
  have hxz := mul_le_mul_of_nonneg_left hz' hx.le
  have hh : 893 * x * y < 10 * F ∧ 10 * F < 909 * x * y := by
    dsimp only [F]
    constructor
    · linarith only [hdiff.1,h₁,hxz,mul_pos hx hy]
    · linarith only [hdiff.2,h₂,hxz,mul_pos hx hy]
  have hF : 0 < F := by linarith only [hh.1,mul_pos hx hy]
  change 89 * x * y < a * F ∧ a * F < 91 * x * y
  constructor
  · linarith only [hh.1,mul_le_mul_of_nonneg_right ha99 hF.le,mul_pos hx hy]
  · linarith only [hh.2,mul_le_mul_of_nonneg_right ha' hF.le,mul_pos hx hy]

-- Rescale by x = p/r, y = p/s and z = 1/p.

lemma scale_control {a b c j h d x y z : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 289 ≤ j ^ 5 * h ^ 2 * d) (hv : 11 ≤ j ^ 2 * h) (hu : 5 ≤ j * h)
    (hx' : j ^ 5 * h ^ 2 * d * y = a ^ 5 * b ^ 2 * c * x)
    (hy' : j ^ 2 * h * (j ^ 5 * h ^ 2 * d) * x ^ 2 = a ^ 7 * b ^ 3 * c * y)
    (hz' : (j ^ 5 * h ^ 2 * d) ^ 2 * (j * h) * z = a ^ 11 * b ^ 5 * c ^ 2 * y) :
    900000 * x ≤ 1 ∧ 289 * y ≤ x ∧ 400000 * z ≤ y ∧ 3179 * x ^ 2 ≤ y := by
  have hm (i k l : ℕ) : a ^ i * b ^ k * c ^ l ≤ 1 := by
    exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ ha ha') (pow_nonneg hb k) (pow_le_one₀ hb hb'))
      (pow_nonneg hc l) (pow_le_one₀ hc hc')
  have h1 : 289 * y ≤ x := by
    have hh := hm 5 2 1
    rw [pow_one] at hh
    linarith only [hx',mul_le_mul_of_nonneg_right hh hx.le,mul_le_mul_of_nonneg_right hw hy.le]
  have h2 : 3179 * x ^ 2 ≤ y := by
    have hh := hm 7 3 1
    rw [pow_one] at hh
    have hle := mul_le_mul hv hw (by norm_num) (by linarith only [hv])
    linarith only [hy',mul_le_mul_of_nonneg_right hh hy.le,
      mul_le_mul_of_nonneg_right hle (sq_nonneg x)]
  have h3 : 400000 * z ≤ y := by
    have hle : (289 : ℚ) ^ 2 * 5 ≤ (j ^ 5 * h ^ 2 * d) ^ 2 * (j * h) := by gcongr
    linarith only [hz',mul_le_mul_of_nonneg_right (hm 11 5 2) hy.le,
      mul_le_mul_of_nonneg_right hle hz.le,hz]
  refine ⟨?_,h1,h3,h2⟩
  apply le_of_mul_le_mul_right _ hx
  linarith only [h1,h2,sq_nonneg x]

lemma factors_close {a b c u k x y z : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 900000 * x ≤ 1) (hy' : 289 * y ≤ x) (hz' : 400000 * z ≤ y)
    (hu : 0 < u) (hu' : u + z ≤ 1)
    (hk : u * (1 + z) ≤ k) (hk' : k ≤ u + z)
    (hxz : x * y ≤ z)
    (ha₁ : u ≤ a) (ha₂ : a ≤ u + y ^ 5)
    (hb₁ : k ≤ b) (hb₂ : b ≤ k + x * z)
    (hc₁ : u + z - 2 * x * z ≤ c) (hc₂ : c ≤ u + z)
    (he : (u + z) * (1 + x + y - (x + y + x * y) * z + x * y * z ^ 2) = 1 + a * z ^ 4) :
    ∃ v : ℚ, v ≤ 1 ∧ 1 - 2 * x ≤ v ∧ v * (1 + (x + y)) = 1 ∧
      |a - (v - z)| ≤ 5 * x * z ∧ |b - v| ≤ 5 * x * z ∧ |c - v| ≤ 5 * x * z := by
  let v := 1 / (1 + (x + y))
  have hv : v * (1 + (x + y)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hv0 : 0 < v := by dsimp only [v]; positivity
  have hv1 : v ≤ 1 := by linarith only [hv,mul_pos hv0 (add_pos hx hy)]
  have hv2 : 1 - 2 * x ≤ v := by
    linarith only [hv,hy',hy,mul_le_mul_of_nonneg_right hv1 (add_pos hx hy).le]
  have hyx : y ≤ x := by linarith only [hy',hy]
  have hzy : z ≤ y := by linarith only [hz',hz]
  have hzx := hzy.trans hyx
  have hxo : x ≤ 1 := by linarith only [hx',hx]
  have hyo := hyx.trans hxo
  have hzo := hzy.trans hyo
  have hxy : x * y ≤ x := mul_le_of_le_one_right hx.le hyo
  have hl : v ≤ u + z := by
    have hu0 := add_pos hu hz
    apply le_of_mul_le_mul_right _ (show 0 < 1 + (x + y) by positivity)
    have hpos : 0 ≤ (u + z) * (x + y) * z := by positivity
    have hrem : 0 ≤ (u + z) * x * y * z * (1 - z) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hzo)
    linarith only [he,hv,hpos,hrem,show 0 ≤ a * z ^ 4 by positivity]
  have hh : u + z ≤ v + 4 * x * z := by
    have h₁ : a * z ^ 4 ≤ x * z := by
      calc
        a * z ^ 4 ≤ 1 * z ^ 4 := by gcongr
        _ ≤ x * z := by
          rw [one_mul,show z ^ 4 = z ^ 3 * z by ring]
          exact mul_le_mul_of_nonneg_right
            ((pow_le_of_le_one hz.le hzo (by decide : 3 ≠ 0)).trans hzx) hz.le
    have h₂ : (u + z) * (x + y + x * y) * z ≤ 3 * x * z := by
      calc
        (u + z) * (x + y + x * y) * z ≤ 1 * (3 * x) * z := by
          have ht : x + y + x * y ≤ 3 * x := by linarith only [hyx,hxy]
          gcongr
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ (show 0 < 1 + (x + y) by positivity)
    linarith only [he,hv,h₁,h₂,show 0 < (u + z) * x * y * z ^ 2 by positivity,
      show 0 < x * z * (x + y) by positivity]
  have h5 : y ^ 5 ≤ x * z := by
    calc
      y ^ 5 ≤ y ^ 3 := pow_le_pow_of_le_one hy.le hyo (by decide)
      _ = y * (y * y) := by ring
      _ ≤ x * (x * y) := by gcongr
      _ ≤ _ := by gcongr
  have hu'' : 1 - 3 * x ≤ u := by linarith only [hl,hv2,hzx]
  have hxz0 := mul_pos hx hz
  refine ⟨v,hv1,hv2,hv,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hl,ha₁,hxz0]
  · linarith only [hh,ha₂,h5]
  · linarith only [hl,hk,hb₁,mul_le_mul_of_nonneg_right hu'' hz.le,hxz0]
  · linarith only [hh,hb₂,hk']
  · linarith only [hl,hc₁,hxz0]
  · linarith only [hh,hc₂,hxz0]

lemma last_unit {p r s q B D : ℚ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s) (_hq : 0 < q) (hn : q + 1 ≤ p - 1)
    (hb : (r - 1) * B + 1 = r * r ^ 8)
    (hd : 0 < D) (hd' : D * B = (q + 1) * p ^ 4 * s ^ 4 - r) :
    D * r ^ 8 < p ^ 5 * s ^ 4 ∧
    D * r ^ 8 / (p ^ 5 * s ^ 4) ≤ q / p + 1 / p ∧
    q / p + 1 / p - 2 * (p / r) * (1 / p) ≤ D * r ^ 8 / (p ^ 5 * s ^ 4) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hB : r ^ 8 ≤ B := by
    apply le_of_mul_le_mul_left _ (show 0 < r - 1 by linarith)
    have hh : 1 ≤ r ^ 8 := one_le_pow₀ (by linarith)
    linarith only [hb,hh]
  have hD : D * r ^ 8 ≤ (q + 1) * p ^ 4 * s ^ 4 := by
    linarith only [hd',hr0,mul_le_mul_of_nonneg_left hB hd.le]
  have hlim : (q + 1) * p ^ 4 * s ^ 4 < p ^ 5 * s ^ 4 := by
    have hqp : q + 1 < p := by linarith only [hn]
    linarith only [mul_lt_mul_of_pos_right hqp (show 0 < p ^ 4 * s ^ 4 by positivity)]
  refine ⟨hD.trans_lt hlim,?_,?_⟩
  · field_simp
    linarith only [hD]
  · have hrs : r ^ 2 ≤ p ^ 5 * s ^ 4 := by
      calc
        r ^ 2 ≤ s ^ 2 := by gcongr
        _ ≤ s ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ p ^ 5 * s ^ 4 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
    have h : r * D * (B - r ^ 8) = D * B - D := by
      linear_combination D * hb
    have h' : (q + 1) * p ^ 4 * s ^ 4 * r - 2 * p ^ 5 * s ^ 4 ≤ r * D * r ^ 8 := by
      linarith only [h,hd',congrArg (fun t => t * r) hd',hrs,hlim,hd,hr0]
    field_simp
    linarith only [h']

lemma middle_unit {p r s q A D H : ℚ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s) (hq : 0 < q) (hn : q + 1 ≤ p - 1)
    (ha : (p - 1) * A + 1 = p * p ^ 4) (ha' : q * A < (q + 1) * p ^ 4)
    (hd : 0 < D) (hd' : D * r ^ 8 < p ^ 5 * s ^ 4)
    (hh : H * s ^ 4 = q * A * r + (s - 1) * D)
    (hs2 : s < p ^ 2) (hs4 : s ^ 4 < p ^ 5 * r) :
    let k := q * A / p ^ 5
    let b := H * s ^ 4 / (p ^ 5 * r)
    q / p * (1 + 1 / p) ≤ k ∧ k ≤ q / p + 1 / p ∧
      k ≤ b ∧ b ≤ k + p / r * (1 / p) ∧ b ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hA : p ^ 4 + p ^ 3 ≤ A := by
    apply le_of_mul_le_mul_left _ (show 0 < p - 1 by linarith)
    linarith only [ha,show 1 ≤ p ^ 3 from one_le_pow₀ (by linarith)]
  have hs5 : s ^ 5 ≤ r ^ 8 := by
    calc
      s ^ 5 = s ^ 4 * s := by ring
      _ ≤ p ^ 5 * r * p ^ 2 := by gcongr
      _ ≤ r ^ 5 * r * r ^ 2 := by gcongr
      _ = _ := by ring
  have hD : (s - 1) * D ≤ p ^ 5 := by
    apply le_of_mul_le_mul_right _ (show 0 < r ^ 8 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hs5 (show 0 ≤ p ^ 5 by positivity),
      mul_lt_mul_of_pos_left hd' hs0,show 0 < D * r ^ 8 by positivity]
  have hD0 : 0 < (s - 1) * D := mul_pos (by linarith) hd
  have hk : q * A / p ^ 5 ≤ q / p + 1 / p := by
    field_simp
    linarith only [ha']
  have hb : H * s ^ 4 / (p ^ 5 * r) ≤ q * A / p ^ 5 + p / r * (1 / p) := by
    field_simp
    linarith only [hh,hD]
  refine ⟨?_,hk,?_,hb,?_⟩
  · field_simp
    linarith only [hA]
  · field_simp
    linarith only [hh,hD0]
  · have hq' : q / p + 1 / p ≤ 1 - 1 / p := by field_simp; linarith only [hn]
    have hpr : p / r * (1 / p) ≤ 1 / p := by field_simp; linarith only [hr]
    linarith only [hb,hk,hq',hpr]

lemma first_unit {p r s q H J : ℚ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s) (hn : q + 1 ≤ p - 1)
    (hh : 0 < H) (hh' : H * s ^ 4 / (p ^ 5 * r) ≤ 1)
    (hj : J * p ^ 4 = q * r * s + (p - 1) * H)
    (hp3 : p ^ 3 < r * s) :
    q / p ≤ J * p ^ 3 / (r * s) ∧
    J * p ^ 3 / (r * s) ≤ q / p + (p / s) ^ 5 ∧
    J * p ^ 3 / (r * s) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hps := hr.trans hs
  have hh0 := (div_le_iff₀ (show 0 < p ^ 5 * r by positivity)).mp hh'
  have ha : J * p ^ 3 / (r * s) = q / p + (p - 1) * H / (p * r * s) := by
    field_simp
    linarith only [hj]
  have hlim : (p - 1) * H / (p * r * s) ≤ (p / s) ^ 5 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh0 hp0.le,show 0 < H * s ^ 4 by positivity]
  have hl : (p / s) ^ 5 ≤ 1 / p := by
    have h₁ : p ^ 3 ≤ s ^ 2 := by
      rw [sq]; exact hp3.le.trans (by gcongr)
    have h₂ : p ^ 6 ≤ s ^ 5 := by
      calc
        p ^ 6 = (p ^ 3) ^ 2 := by ring
        _ ≤ (s ^ 2) ^ 2 := by gcongr
        _ = s ^ 4 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    field_simp
    linarith only [h₂]
  have hq' : q / p + 1 / p ≤ 1 := by field_simp; linarith only [hn]
  have h0 : 0 < (p - 1) * H / (p * r * s) := by
    have hp' : 0 < p - 1 := by linarith
    positivity
  exact ⟨by linarith only [ha,h0],by linarith only [ha,hlim],
    by linarith only [ha,hlim,hl,hq']⟩

set_option maxHeartbeats 3200000 in
lemma monomial_interval {p r s q A B J H D : ℚ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s) (hq : 0 < q) (hn : q + 1 ≤ p - 1)
    (ha : (p - 1) * A + 1 = p * p ^ 4) (ha' : q * A < (q + 1) * p ^ 4)
    (hb : (r - 1) * B + 1 = r * r ^ 8)
    (hj : 0 < J) (hh : 0 < H) (hd : 0 < D)
    (hj' : J * p ^ 4 = q * r * s + (p - 1) * H)
    (hh' : H * s ^ 4 = q * A * r + (s - 1) * D)
    (hd' : D * B = (q + 1) * p ^ 4 * s ^ 4 - r)
    (hje : J = p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1))
    (hp3 : p ^ 3 < r * s) (hs2 : s < p ^ 2) (hs4 : s ^ 4 < p ^ 5 * r)
    (hw : 289 ≤ J ^ 5 * H ^ 2 * D) (hv : 11 ≤ J ^ 2 * H) (hu : 5 ≤ J * H) :
    let T := J * (J ^ 28 * H ^ 12 * D ^ 5 +
        45 * (J ^ 16 * H ^ 7 * D ^ 3 + J ^ 11 * H ^ 5 * D ^ 2) +
        135 * (J ^ 4 * H ^ 2 * D) + 28 - p)
    89 < T ∧ T < 91 := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  let a := J * p ^ 3 / (r * s)
  let b := H * s ^ 4 / (p ^ 5 * r)
  let c := D * r ^ 8 / (p ^ 5 * s ^ 4)
  let x := p / r
  let y := p / s
  let z := 1 / p
  let u := q / p
  let k := q * A / p ^ 5
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hx : 0 < x := by dsimp only [x]; positivity
  have hy : 0 < y := by dsimp only [y]; positivity
  have hz : 0 < z := by dsimp only [z]; positivity
  have hu0 : 0 < u := by dsimp only [u]; positivity
  have hu' : u + z ≤ 1 := by dsimp only [u,z]; field_simp; linarith only [hn]
  obtain ⟨hdB,hc₂,hc₁⟩ := last_unit hp hr hs hq hn hb hd hd'
  obtain ⟨hk,hk',hb₁,hb₂,hb1⟩ := middle_unit hp hr hs hq hn ha ha' hd hdB hh' hs2 hs4
  obtain ⟨ha₁,ha₂,ha1⟩ := first_unit hp hr hs hn hh hb1 hj' hp3
  have hc1 := hc₂.trans hu'
  have hx' : J ^ 5 * H ^ 2 * D * y = a ^ 5 * b ^ 2 * c * x := by
    dsimp only [a,b,c,x,y]
    field_simp

  have hy' : J ^ 2 * H * (J ^ 5 * H ^ 2 * D) * x ^ 2 = a ^ 7 * b ^ 3 * c * y := by
    dsimp only [a,b,c,x,y]
    field_simp

  have hz' : (J ^ 5 * H ^ 2 * D) ^ 2 * (J * H) * z = a ^ 11 * b ^ 5 * c ^ 2 * y := by
    dsimp only [a,b,c,y,z]
    field_simp

  obtain ⟨hX,hY,hZ,hXY⟩ := scale_control ha0 ha1 hb0 hb1 hc0 hc1 hx hy hz hw hv hu hx' hy' hz'
  have hxz : x * y ≤ z := by
    dsimp only [x,y,z]
    field_simp
    linarith only [hp3]
  have he : (u + z) * (1 + x + y - (x + y + x * y) * z + x * y * z ^ 2) = 1 + a * z ^ 4 := by
    dsimp only [a,x,y,z,u]
    rw [hje]
    field_simp
    ring
  obtain ⟨v,hv',hl,hv0,haδ,hbδ,hcδ⟩ := factors_close ha0 ha1 hx hy hz hX hY hZ
    hu0 hu' hk hk' hxz ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ he
  obtain ⟨hlo,hhi⟩ := normalized_interval ha0 ha1 hb0 hb1 hc0 hc1 hx hy hz hX hY hZ hXY
    hv' hl hv0 haδ hbδ hcδ
  let T := J * (J ^ 28 * H ^ 12 * D ^ 5 +
        45 * (J ^ 16 * H ^ 7 * D ^ 3 + J ^ 11 * H ^ 5 * D ^ 2) +
        135 * (J ^ 4 * H ^ 2 * D) + 28 - p)
  have id : a * (a ^ 28 * b ^ 12 * c ^ 5 +
      45 * x * (a ^ 16 * b ^ 7 * c ^ 3) + 45 * y * (a ^ 11 * b ^ 5 * c ^ 2) +
      135 * x ^ 2 * (a ^ 4 * b ^ 2 * c) + 28 * z - 1) = T * x * y := by
    have hJ : a = J * p * x * y := by dsimp only [a,x,y]; field_simp
    have h₁ : p * (a ^ 28 * b ^ 12 * c ^ 5) = J ^ 28 * H ^ 12 * D ^ 5 := by
      dsimp only [a,b,c]; field_simp
    have h₂ : p * x * (a ^ 16 * b ^ 7 * c ^ 3) = J ^ 16 * H ^ 7 * D ^ 3 := by
      dsimp only [a,b,c,x]; field_simp
    have h₃ : p * y * (a ^ 11 * b ^ 5 * c ^ 2) = J ^ 11 * H ^ 5 * D ^ 2 := by
      dsimp only [a,b,c,y]; field_simp
    have h₄ : p * x ^ 2 * (a ^ 4 * b ^ 2 * c) = J ^ 4 * H ^ 2 * D := by
      dsimp only [a,b,c,x]; field_simp
    have h₅ : p * z = 1 := by dsimp only [z]; field_simp
    dsimp only [T]
    rw [← h₁,← h₂,← h₃,← h₄,hJ]
    linear_combination 28 * J * x * y * h₅
  rw [id] at hlo hhi
  exact ⟨lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right hlo hy.le) hx.le,
    lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right hhi hy.le) hx.le⟩

-- Residues modulo 3 and 5 ensure that the approximation is sufficiently sharp.

lemma geom_four {p A : ℤ} (hp : 1 < p) (ha : (p - 1) * A + 1 = p * p ^ 4) :
    A = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 := by
  apply mul_left_cancel₀ (show p - 1 ≠ 0 by omega)
  linear_combination ha

lemma geom_eight {r B : ℤ} (hr : 1 < r) (hb : (r - 1) * B + 1 = r * r ^ 8) :
    B = 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7 + r ^ 8 := by
  apply mul_left_cancel₀ (show r - 1 ≠ 0 by omega)
  linear_combination hb

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
lemma residues_3 : ∀ p r s q : ZMod 3,
    p ≠ 0 → r ≠ 0 → s ≠ 0 → q ≠ 0 →
    let A := 1 + p + p ^ 2 + p ^ 3 + p ^ 4
    let B := 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7 + r ^ 8
    let C := 1 + s + s ^ 2 + s ^ 3 + s ^ 4
    (q + 1) * p ^ 4 * r ^ 8 * s ^ 4 = q * A * B * C + 1 →
    let j := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
    let h := q * A * r * s - (q + 1) * p ^ 4 * (r - 1) * (s - 1)
    let d := (q + 1) * p ^ 4 * s ^ 4 - r * ((q + 1) * p ^ 4 * s ^ 4 - q * A * C)
    (j = 1 → h = 2 ∧ d = 1) ∧ (j = 0 → h = 2) := by
  have h1 : ∀ p r s q : ZMod 3,
    p ≠ 0 → r ≠ 0 → s ≠ 0 → q ≠ 0 →
    let A := 1 + p + p ^ 2 + p ^ 3 + p ^ 4
    let B := 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7 + r ^ 8
    let C := 1 + s + s ^ 2 + s ^ 3 + s ^ 4
    (q + 1) * p ^ 4 * r ^ 8 * s ^ 4 = q * A * B * C + 1 →
    let j := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
    let h := q * A * r * s - (q + 1) * p ^ 4 * (r - 1) * (s - 1)
    let d := (q + 1) * p ^ 4 * s ^ 4 - r * ((q + 1) * p ^ 4 * s ^ 4 - q * A * C)
    j = 1 → h = 2 ∧ d = 1 := by decide +kernel
  have h0 : ∀ p r s q : ZMod 3,
    p ≠ 0 → r ≠ 0 → s ≠ 0 → q ≠ 0 →
    let A := 1 + p + p ^ 2 + p ^ 3 + p ^ 4
    let B := 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7 + r ^ 8
    let C := 1 + s + s ^ 2 + s ^ 3 + s ^ 4
    (q + 1) * p ^ 4 * r ^ 8 * s ^ 4 = q * A * B * C + 1 →
    let j := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
    let h := q * A * r * s - (q + 1) * p ^ 4 * (r - 1) * (s - 1)
    let d := (q + 1) * p ^ 4 * s ^ 4 - r * ((q + 1) * p ^ 4 * s ^ 4 - q * A * C)
    j = 0 → h = 2 := by decide +kernel
  intro p r s q hp hr hs hq A B C he
  exact ⟨h1 p r s q hp hr hs hq he,h0 p r s q hp hr hs hq he⟩

lemma residues_3_int {p r s q A B C j h d : ℤ}
    (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (hp' : ¬ (3 : ℤ) ∣ p) (hr' : ¬ (3 : ℤ) ∣ r) (hs' : ¬ (3 : ℤ) ∣ s) (hq' : ¬ (3 : ℤ) ∣ q)
    (ha : (p - 1) * A + 1 = p * p ^ 4)
    (hb : (r - 1) * B + 1 = r * r ^ 8)
    (hc : (s - 1) * C + 1 = s * s ^ 4)
    (he : (q + 1) * p ^ 4 * r ^ 8 * s ^ 4 = q * A * B * C + 1)
    (hj : j = p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1))
    (hh : h = q * A * r * s - (q + 1) * p ^ 4 * (r - 1) * (s - 1))
    (hd : d = (q + 1) * p ^ 4 * s ^ 4 - r * ((q + 1) * p ^ 4 * s ^ 4 - q * A * C)) :
    (j % 3 = 1 → h % 3 = 2 ∧ d % 3 = 1) ∧ (j % 3 = 0 → h % 3 = 2) := by
  have nz : ∀ t : ℤ, ¬ (3 : ℤ) ∣ t → (t : ZMod 3) ≠ 0 := by
    intro t ht
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ht
  have hk := residues_3 p r s q (nz p hp') (nz r hr') (nz s hs') (nz q hq')
  have hedge := congrArg (fun t : ℤ => (t : ZMod 3)) he
  rw [geom_four hp ha,geom_eight hr hb,geom_four hs hc] at hedge
  push_cast at hedge
  have ht := hk hedge
  have hj' := congrArg (fun t : ℤ => (t : ZMod 3)) hj
  have hh' := congrArg (fun t : ℤ => (t : ZMod 3)) hh
  have hd' := congrArg (fun t : ℤ => (t : ZMod 3)) hd
  rw [geom_four hp ha] at hh' hd'
  rw [geom_four hs hc] at hd'
  push_cast at hj' hh' hd'
  dsimp only at ht
  rw [← hj',← hh',← hd'] at ht
  have cv (t i : ℤ) : (t : ZMod 3) = (i : ZMod 3) ↔ t % 3 = i % 3 :=
    ZMod.intCast_eq_intCast_iff' t i 3
  have c₀ := cv j 0
  have c₁ := cv j 1
  have c₂ := cv h 2
  have c₃ := cv d 1
  norm_num at c₀ c₁ c₂ c₃
  rw [c₀,c₁,c₂,c₃] at ht
  simpa using ht

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
lemma residues_5 : ∀ p r s q : ZMod 5,
    p ≠ 0 → r ≠ 0 → s ≠ 0 → q ≠ 0 →
    let A := 1 + p + p ^ 2 + p ^ 3 + p ^ 4
    let B := 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7 + r ^ 8
    let C := 1 + s + s ^ 2 + s ^ 3 + s ^ 4
    (q + 1) * p ^ 4 * r ^ 8 * s ^ 4 = q * A * B * C + 1 →
    let j := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
    let h := q * A * r * s - (q + 1) * p ^ 4 * (r - 1) * (s - 1)
    let d := (q + 1) * p ^ 4 * s ^ 4 - r * ((q + 1) * p ^ 4 * s ^ 4 - q * A * C)
    j = 1 → h ≠ 0 ∧ (h = 1 → d = 0 ∨ d = 4) := by decide +kernel

lemma residues_5_int {p r s q A B C j h d : ℤ}
    (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (hp' : ¬ (5 : ℤ) ∣ p) (hr' : ¬ (5 : ℤ) ∣ r) (hs' : ¬ (5 : ℤ) ∣ s) (hq' : ¬ (5 : ℤ) ∣ q)
    (ha : (p - 1) * A + 1 = p * p ^ 4)
    (hb : (r - 1) * B + 1 = r * r ^ 8)
    (hc : (s - 1) * C + 1 = s * s ^ 4)
    (he : (q + 1) * p ^ 4 * r ^ 8 * s ^ 4 = q * A * B * C + 1)
    (hj : j = p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1))
    (hh : h = q * A * r * s - (q + 1) * p ^ 4 * (r - 1) * (s - 1))
    (hd : d = (q + 1) * p ^ 4 * s ^ 4 - r * ((q + 1) * p ^ 4 * s ^ 4 - q * A * C)) :
    j % 5 = 1 → h % 5 ≠ 0 ∧ (h % 5 = 1 → d % 5 = 0 ∨ d % 5 = 4) := by
  have nz : ∀ t : ℤ, ¬ (5 : ℤ) ∣ t → (t : ZMod 5) ≠ 0 := by
    intro t ht
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ht
  have hk := residues_5 p r s q (nz p hp') (nz r hr') (nz s hs') (nz q hq')
  have hedge := congrArg (fun t : ℤ => (t : ZMod 5)) he
  rw [geom_four hp ha,geom_eight hr hb,geom_four hs hc] at hedge
  push_cast at hedge
  have ht := hk hedge
  have hj' := congrArg (fun t : ℤ => (t : ZMod 5)) hj
  have hh' := congrArg (fun t : ℤ => (t : ZMod 5)) hh
  have hd' := congrArg (fun t : ℤ => (t : ZMod 5)) hd
  rw [geom_four hp ha] at hh' hd'
  rw [geom_four hs hc] at hd'
  push_cast at hj' hh' hd'
  dsimp only at ht
  rw [← hj',← hh',← hd'] at ht
  have cv (t i : ℤ) : (t : ZMod 5) = (i : ZMod 5) ↔ t % 5 = i % 5 :=
    ZMod.intCast_eq_intCast_iff' t i 5
  have c₀ := cv h 0
  have c₁ := cv j 1
  have c₂ := cv h 1
  have c₃ := cv d 0
  have c₄ := cv d 4
  norm_num at c₀ c₁ c₂ c₃ c₄
  rw [Ne,c₀,c₁,c₂,c₃,c₄] at ht
  simpa using ht

lemma size_242 {j h d : ℤ}
    (hj : 0 < j) (hh : 0 < h) (hd : 0 < d)
    (hoj : Odd j) (hoh : Odd h) (hod : Odd d)
    (h₃ : (j % 3 = 1 → h % 3 = 2 ∧ d % 3 = 1) ∧ (j % 3 = 0 → h % 3 = 2))
    (h₅ : j % 5 = 1 → h % 5 ≠ 0 ∧ (h % 5 = 1 → d % 5 = 0 ∨ d % 5 = 4)) :
    289 ≤ j ^ 5 * h ^ 2 * d ∧ 11 ≤ j ^ 2 * h ∧ 5 ≤ j * h := by
  obtain ⟨a,ha⟩ := hoj
  obtain ⟨b,hb⟩ := hoh
  obtain ⟨c,hc⟩ := hod
  have lift' (u v w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (hu' : u ≤ j) (hv' : v ≤ h) (hw' : w ≤ d)
      (hl : 289 ≤ u ^ 5 * v ^ 2 * w ∧ 11 ≤ u ^ 2 * v ∧ 5 ≤ u * v) :
      289 ≤ j ^ 5 * h ^ 2 * d ∧ 11 ≤ j ^ 2 * h ∧ 5 ≤ j * h :=
    ⟨hl.1.trans (by gcongr),hl.2.1.trans (by gcongr),hl.2.2.trans (by gcongr)⟩
  rcases lt_or_ge j 5 with hjl | hjh
  case inr => exact lift' 5 1 1 (by decide) (by decide) (by decide) hjh hh hd (by decide)
  have ht : j = 1 ∨ j = 3 := by omega
  rcases ht with h1 | h1
  · have hv := h₃.1 (by omega)
    have hw := h₅ (by omega)
    have hs : 11 ≤ h := by omega
    rcases lt_or_ge h 17 with hsmall | hbig
    · have h11 : h = 11 := by omega
      have hd7 : 7 ≤ d := by have := hw.2 (by omega); omega
      exact lift' 1 11 7 (by decide) (by decide) (by decide) hj hs hd7 (by decide)
    · exact lift' 1 17 1 (by decide) (by decide) (by decide) hj hbig hd (by decide)
  · have hv := h₃.2 (by omega)
    exact lift' 3 5 1 (by decide) (by decide) (by decide) h1.ge (by omega) hd (by decide)

-- An odd integer strictly between 89 and 91 is impossible.

lemma odd_midpoint {p J H D : ℤ} (hop : Odd p) (hoj : Odd J) (hoh : Odd H) (hod : Odd D) :
    Odd (J * (J ^ 28 * H ^ 12 * D ^ 5 +
        45 * (J ^ 16 * H ^ 7 * D ^ 3 + J ^ 11 * H ^ 5 * D ^ 2) +
        135 * (J ^ 4 * H ^ 2 * D) + 28 - p)) := by
  have ho (i k l : ℕ) : Odd (J ^ i * H ^ k * D ^ l) :=
    (hoj.pow.mul hoh.pow).mul hod.pow
  have h₁ := ho 28 12 5
  have h₂ := ((ho 16 7 3).add_odd (ho 11 5 2)).mul_left 45
  have h₃ := (show Odd (135 : ℤ) from ⟨67,rfl⟩).mul (ho 4 2 1)
  rw [pow_one] at h₃
  apply hoj.mul
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨c,hc⟩ := h₃
  obtain ⟨v,hv⟩ := hop
  exact ⟨a + b + c + 14 - v,by linear_combination ha + hb + hc - hv⟩

set_option maxHeartbeats 900000 in
lemma integral_contradiction {p r s q A B J H D : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s) (hq : 0 < q) (hn : q + 1 ≤ p - 1)
    (ha : (p - 1) * A + 1 = p * p ^ 4) (ha' : q * A < (q + 1) * p ^ 4)
    (hb : (r - 1) * B + 1 = r * r ^ 8)
    (hj : 0 < J) (hh : 0 < H) (hd : 0 < D)
    (hj' : J * p ^ 4 = q * r * s + (p - 1) * H)
    (hh' : H * s ^ 4 = q * A * r + (s - 1) * D)
    (hd' : D * B = (q + 1) * p ^ 4 * s ^ 4 - r)
    (hje : J = p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1))
    (hp3 : p ^ 3 < r * s) (hs2 : s < p ^ 2) (hs4 : s ^ 4 < p ^ 5 * r)
    (hw : 289 ≤ J ^ 5 * H ^ 2 * D) (hv : 11 ≤ J ^ 2 * H) (hu : 5 ≤ J * H)
    (hop : Odd p) (hoj : Odd J) (hoh : Odd H) (hod : Odd D) : False := by
  let T := J * (J ^ 28 * H ^ 12 * D ^ 5 +
        45 * (J ^ 16 * H ^ 7 * D ^ 3 + J ^ 11 * H ^ 5 * D ^ 2) +
        135 * (J ^ 4 * H ^ 2 * D) + 28 - p)
  have hT : 89 < T ∧ T < 91 := by
    have hQ := monomial_interval (p := p) (q := q) (r := r) (s := s)
      (A := A) (B := B) (J := J) (H := H) (D := D)
      (by exact_mod_cast hp) (by exact_mod_cast hr) (by exact_mod_cast hs)
      (by exact_mod_cast hq) (by exact_mod_cast hn) (by exact_mod_cast ha)
      (by exact_mod_cast ha') (by exact_mod_cast hb) (by exact_mod_cast hj)
      (by exact_mod_cast hh) (by exact_mod_cast hd) (by exact_mod_cast hj')
      (by exact_mod_cast hh') (by exact_mod_cast hd') (by exact_mod_cast hje)
      (by exact_mod_cast hp3) (by exact_mod_cast hs2) (by exact_mod_cast hs4)
      (by exact_mod_cast hw) (by exact_mod_cast hv) (by exact_mod_cast hu)
    dsimp only at hQ
    dsimp only [T]
    exact_mod_cast hQ
  have hodd : Odd T := odd_midpoint hop hoj hoh hod
  obtain ⟨i,hi⟩ := hodd
  omega

lemma fourth_last_window {p r s K : ℤ}
    (hp : 7 ≤ p) (hr : p < r) (hs : r < s) (hss : s < p ^ 2 * r)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * p ^ 4)
    (h : r ^ 8 * s ^ 4 < K * (r * r ^ 8 + s * s ^ 4)) :
    s < p ^ 2 ∧ s ^ 4 < p ^ 5 * r := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hs2 : s < p ^ 2 := by
    by_contra! hu
    have hw : p ^ 2 * p ^ 4 * r ≤ s ^ 4 := by
      calc
        p ^ 2 * p ^ 4 * r = (p ^ 2) ^ 3 * r := by ring
        _ ≤ s ^ 3 * s := by gcongr
        _ = _ := by ring
    have hr8 := rescale_pair (by omega) hr0 hs0 (by positivity)
      (by positivity) (by positivity) hk hk' h hw
    apply hr8.not_ge
    calc
      p * p ^ 4 * s ≤ p * p ^ 4 * (p ^ 2 * r) := by gcongr
      _ ≤ r * r ^ 4 * (r ^ 2 * r) := by gcongr
      _ = _ := by ring
  have hw : p ^ 2 * p ^ 4 * s ≤ r ^ 8 := by
    calc
      p ^ 2 * p ^ 4 * s ≤ p ^ 2 * p ^ 4 * p ^ 2 := by gcongr
      _ = p ^ 8 := by ring
      _ ≤ _ := by gcongr
  have h' : s ^ 4 * r ^ 8 < K * (s * s ^ 4 + r * r ^ 8) := by linarith only [h]
  have hs4 := rescale_pair (by omega) hs0 hr0 (by positivity)
    (by positivity) (by positivity) hk hk' h' hw
  exact ⟨hs2,by linarith only [hs4]⟩

set_option maxHeartbeats 1600000 in
lemma no_two_four_two {p q r s A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q)
    (h3r : ¬ (3 : ℤ) ∣ r) (h3s : ¬ (3 : ℤ) ∣ s)
    (h5p : ¬ (5 : ℤ) ∣ p) (h5q : ¬ (5 : ℤ) ∣ q)
    (h5r : ¬ (5 : ℤ) ∣ r) (h5s : ¬ (5 : ℤ) ∣ s)
    (ha : (p - 1) * A + 1 = p * p ^ 4)
    (hb : (r - 1) * B + 1 = r * r ^ 8)
    (hc : (s - 1) * C + 1 = s * s ^ 4)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * p ^ 4 * r ^ 8 * s ^ 4 = q * A * B * C + 1)
    (hss : s < p ^ 2 * r) (hp3 : p ^ 3 < r * s) : False := by
  let J := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  let H := q * A * r * s - (q + 1) * p ^ 4 * (r - 1) * (s - 1)
  let L := (q + 1) * p ^ 4 * s ^ 4
  let D := L - r * (L - q * A * C)
  have hp7 : 7 ≤ p := by omega
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hxp : p ^ 2 ≤ p ^ 4 := pow_le_pow_right₀ hp1.le (by decide)
  have hyr : r ^ 2 ≤ r ^ 8 := pow_le_pow_right₀ hr1.le (by decide)
  have hzs : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1.le (by decide)
  obtain ⟨_,hxa,_,_⟩ := basic_size hp1 hxp ha
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 hyr hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 hzs hc
  have hA : 0 < A := lt_trans (by positivity) hxa
  have hC : 0 < C := lt_trans (by positivity) hzc
  have hk := mul_pos hq0 hA
  have hK := level_factor hq0 hp hxp ha
  have hk' : q * A ≤ (p - 1) * p ^ 4 :=
    hK.le.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))
  have hpair := pair_residual hr1 hs1 hk hry hsz hb hc he
  obtain ⟨hs2,hs4⟩ := fourth_last_window hp7 hr hs hss hk hk' hpair
  have hJ : 0 < J := sub_pos.mpr hg
  obtain ⟨hjq,hh,_⟩ := far_residual hp1 hr hs hk hry hsz ha hb hc he
  change 0 < H at hh
  change J * p ^ 4 = q * r * s + (p - 1) * H at hjq
  have her : L * r ^ 8 = q * A * C * B + 1 := by dsimp only [L]; linarith only [he]
  have hd : 0 < D := pos_component (level_ne hoq hor (p ^ 4) (s ^ 4)) hyb
    (by positivity) (mul_pos hk hC) hb her
  have hdB : D * B = (q + 1) * p ^ 4 * s ^ 4 - r := by
    have hcase := (component_id hb her).1
    change L = D * B + r at hcase
    change D * B = L - r
    omega
  have hhZ : H * s ^ 4 = q * A * r + (s - 1) * D := by
    dsimp only [H,D,L]
    linear_combination -q * A * r * hc
  have h₃ := residues_3_int hp1 hr1 hs1 h3p h3r h3s h3q ha hb hc he
    (show J = _ from rfl) (show H = _ from rfl) (show D = _ from rfl)
  have h₅ := residues_5_int hp1 hr1 hs1 h5p h5r h5s h5q ha hb hc he
    (show J = _ from rfl) (show H = _ from rfl) (show D = _ from rfl)
  have hAodd : Odd A := by
    have ha' : A = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 := geom_four hp1 ha
    rw [ha']
    exact ((((odd_one.add_odd hop).add_odd hop.pow).add_odd hop.pow).add_odd hop.pow)
  have hCodd : Odd C := by
    have hc' : C = 1 + s + s ^ 2 + s ^ 3 + s ^ 4 := geom_four hs1 hc
    rw [hc']
    exact ((((odd_one.add_odd hos).add_odd hos.pow).add_odd hos.pow).add_odd hos.pow)
  have hoj : Odd J := odd_sub_even (((hop.mul hoq).mul hor).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  have hoh : Odd H := odd_sub_even (((hoq.mul hAodd).mul hor).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  have hod : Odd D := by
    have hL : Even L := (hoq.add_one.mul_right _).mul_right _
    have heven := hL.sub (hL.mul_left r)
    have hodd := hor.mul ((hoq.mul hAodd).mul hCodd)
    have hD : D = L - r * L + r * (q * A * C) := by dsimp only [D]; ring
    rw [hD]
    exact heven.add_odd hodd
  obtain ⟨hw,hv,hu⟩ := size_242 hJ hh hd hoj hoh hod h₃ h₅
  exact integral_contradiction hp7 hr hs hq0 (by omega) ha hK hb hJ hh hd hjq hhZ hdB rfl
    hp3 hs2 hs4 hw hv hu hop hoj hoh hod

-- For (6,2,1) the second residual forces a positive even gap smaller than two.

lemma second_residual {p r s q X Y Z A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (hK : 0 < q * B) (hx : p ≤ X) (hz : s ≤ Z)
    (ha : (p - 1) * A + 1 = p * X) (hb : (r - 1) * B + 1 = r * Y)
    (hc : (s - 1) * C + 1 = s * Z)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    let H := q * B * p * s - (q + 1) * Y * (p - 1) * (s - 1)
    let j := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
    j * Y = p * q * s + (r - 1) * H ∧
    0 < H ∧ H * X * Z < q * B * (p * X + s * Z) := by
  let H := q * B * p * s - (q + 1) * Y * (p - 1) * (s - 1)
  have hj : H * X * Z = q * B * (p * X + s * Z - 1) - (p - 1) * (s - 1) := by
    dsimp only [H]
    linear_combination -(p - 1) * (s - 1) * he -
      q * B * (s - 1) * C * ha - q * B * (p * X - 1) * hc
  have ht : 0 < (p - 1) * (s - 1) := mul_pos (by omega) (by omega)
  have hpos : (p - 1) * (s - 1) < p * X + s * Z - 1 := by
    nlinarith only [sq_nonneg (p - s),sq_nonneg p,sq_nonneg s,hp,hr,hs,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ p by omega),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ s by omega)]
  have hu := mul_le_mul_of_nonneg_right (show 1 ≤ q * B by omega)
    (show 0 ≤ p * X + s * Z - 1 by omega)
  have hH : 0 < H := by
    by_contra! hn
    linarith only [hj,hpos,hu,mul_nonpos_of_nonpos_of_nonneg hn
      (mul_nonneg (show 0 ≤ X by omega) (show 0 ≤ Z by omega))]
  dsimp only
  refine ⟨?_,hH,?_⟩
  · linear_combination - q * p * s * hb
  · dsimp only [H] at hj
    linarith only [hj,ht,hK]

lemma small_even_gap {d g J P H r s : ℤ}
    (hd : 0 < d) (hg : 0 < g) (hj : 0 < J) (hp : 0 < P) (hr : 23 ≤ r)
    (hod : Odd d) (hog : Odd g) (hoj : Odd J) (hor : Odd r)
    (hd' : d * (r - 1) = P + g) (hj' : J = P * r - g * (s - 1))
    (he : J * r ^ 4 = P * s + (r - 1) * H) (hh : 0 < H) (hh' : H < 2 * P)
    (hgd : g < d) (hdr : 15 * d < 4 * r) (hpg' : r < d ^ 2 → 3 * P * g < 2 * r ^ 2) : False := by
  let m := g * J
  let L := d ^ 2 - (r + 2) * m
  have hr0 : 0 < r := by omega
  have hm0 : 0 < m := mul_pos hg hj
  have hm : m * r ^ 4 = P ^ 2 * r + P * (g - J) + (r - 1) * g * H := by
    dsimp only [m]
    linear_combination g * he + P * hj'
  have hm' : m * r ^ 3 < d ^ 2 * (r - 1) ^ 2 := by
    rw [← mul_pow,hd']
    apply lt_of_mul_lt_mul_right _ hr0.le
    linarith only [hm,mul_lt_mul_of_pos_left hh' (show 0 < (r - 1) * g by
      exact mul_pos (by omega) hg),mul_pos hp hg,mul_pos hp hj,
      mul_pos (sq_pos_of_pos hg) hr0]
  have hL : 0 < L := by
    dsimp only [L]
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (r-1)^2 by positivity)
    linarith only [hm',mul_pos hm0 (show 0 < 3 * r - 2 by omega)]
  have heven : Even L := hod.pow.sub_odd ((hor.add_even (show Even (2 : ℤ) from ⟨1,rfl⟩)).mul
    (hog.mul hoj))
  have htwo : 2 ≤ L := by obtain ⟨k,hk⟩ := heven; omega
  have hmr : m * r < d ^ 2 := by dsimp only [L] at hL; linarith only [hL,hm0]
  have hpg := hpg' (lt_of_le_of_lt (le_mul_of_one_le_left hr0.le hm0) hmr)
  have hpr : P < r ^ 2 := by
    nlinarith only [hd',hg,hd,mul_pos (show 0 < r - d by omega) hr0]
  have hjm : J ≤ m := by dsimp only [m]; exact le_mul_of_one_le_left hj.le hg
  have hpm : P ^ 2 - m * r ^ 3 < r * m := by
    apply lt_of_mul_lt_mul_right _ hr0.le
    have hu := mul_le_mul_of_nonneg_left hjm hp.le
    linarith only [hm,hu,mul_lt_mul_of_pos_right hpr hm0,mul_pos hp hg,
      mul_pos (mul_pos (show 0 < r-1 by omega) hg) hh]
  have hi : L * (r - 1) ^ 2 = 2 * P * g + g ^ 2 + P ^ 2 - m * r ^ 3 + (3 * r - 2) * m := by
    dsimp only [L]
    linear_combination (d * (r - 1) + (P + g)) * hd'
  have hd2 : (15 * d)^2 < (4 * r)^2 := by gcongr
  have hg2 : g ^ 2 < d ^ 2 := by gcongr
  have hr2 : 23 * r ≤ r ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hr0.le]
  linarith only [hi,hr2,hd2,hg2,hpm,hmr,hpg,hm0,
    mul_le_mul_of_nonneg_right htwo (sq_nonneg (r - 1)),hr]

set_option maxHeartbeats 900000 in
lemma square_dominance {p q r s : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hrs : r * s < p ^ 6)
    (h₁ : p ^ 12 < 3 * q * r * s ∨ r ^ 4 < 3 * q * p * s ∨ s ^ 2 < 3 * q * p * r)
    (h₂ : p ^ 12 < 2 * p * s ^ 2 * r ∨ r ^ 4 < 2 * p * s ^ 2 * p)
    (hl : p ^ 11 < r ^ 4 * s ^ 2) : r ^ 2 < s := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hq0 : 0 < q := by omega
  have hp15 : 15 ≤ p := by omega
  have h3 : (15 : ℤ) ^ 3 ≤ p ^ 3 := by gcongr
  have h5 : (15 : ℤ) ^ 5 ≤ p ^ 5 := by gcongr
  by_contra! hsr
  have hm : p ^ 11 < r ^ 8 := by
    calc
      p ^ 11 < r ^ 4 * s ^ 2 := hl
      _ ≤ r ^ 4 * (r ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have hn : ¬ r ^ 4 < 3 * q * p * s := by
    intro hu
    have hr2 : r ^ 2 < 3 * p ^ 2 := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ r ^ 2 by positivity)
      calc
        r ^ 2 * r ^ 2 = r ^ 4 := by ring
        _ < 3 * q * p * s := hu
        _ ≤ 3 * p * p * r ^ 2 := by gcongr; omega
        _ = _ := by ring
    have h' : (r ^ 2) ^ 4 ≤ (3 * p ^ 2) ^ 4 := by gcongr
    linarith only [h',hm,mul_le_mul_of_nonneg_right h3 (show 0 ≤ p ^ 8 by positivity),
      show 0 < p ^ 8 by positivity]
  have hz : s ^ 2 < 3 * p ^ 2 * r := by
    rcases h₁ with h | h | h
    · have hv : 3 * q * (r * s) ≤ 3 * p * p ^ 6 := by gcongr; omega
      linarith only [h,hv,mul_le_mul_of_nonneg_right h5 (show 0 ≤ p ^ 7 by positivity),
        show 0 < p ^ 7 by positivity]
    · exact (hn h).elim
    · apply h.trans_le
      rw [sq]
      calc
        3 * q * p * r ≤ 3 * p * p * r := by gcongr; omega
        _ = _ := by ring
  have hr3 : r ^ 3 < 6 * p ^ 4 := by
    rcases h₂ with h | h
    · exfalso
      have h' : r ^ 2 ≤ r * s := by rw [sq]; gcongr
      have h'' : r < p ^ 3 := by
        by_contra! hu
        have : (p ^ 3) ^ 2 ≤ r ^ 2 := by gcongr
        linarith only [this,hrs,h']
      have hz' : s ^ 2 ≤ 3 * p ^ 2 * p ^ 3 := by exact hz.le.trans (by gcongr)
      have : 2 * p * s ^ 2 * r ≤ 2 * p * (3 * p ^ 2 * p ^ 3) * p ^ 3 := by gcongr
      linarith only [h,this,mul_le_mul_of_nonneg_right h3 (show 0 ≤ p ^ 9 by positivity),
        show 0 < p ^ 9 by positivity]
    · apply lt_of_mul_lt_mul_right _ hr0.le
      linarith only [h,mul_lt_mul_of_pos_right hz (show 0 < 2 * p ^ 2 by positivity)]
  have h9 : p ^ 9 < 3 * r ^ 5 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 2 by positivity)
    linarith only [hl,mul_lt_mul_of_pos_left hz (show 0 < r ^ 4 by positivity)]
  have h' : (p ^ 9) ^ 3 ≤ (3 * r ^ 5) ^ 3 := by gcongr
  have h'' : (r ^ 3) ^ 5 ≤ (6 * p ^ 4) ^ 5 := by gcongr
  have h7 : (15 : ℤ) ^ 7 ≤ p ^ 7 := by gcongr
  linarith only [h',h'',mul_le_mul_of_nonneg_right h7 (show 0 ≤ p ^ 20 by positivity),
    show 0 < p ^ 20 by positivity]

lemma sixth_gap {p q r s g J d : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r)
    (hd : d = p - q - 1) (hg : 0 < g) (hj : 0 < J)
    (hd' : d * (r - 1) = p * q + g) (hj' : J = p * q * r - g * (s - 1))
    (hl : p ^ 11 < r ^ 4 * s ^ 2) (hz : r ^ 2 < s) :
    23 ≤ r ∧ g < d ∧ 15 * d < 4 * r ∧
      (r < d ^ 2 → 3 * (p * q) * g < 2 * r ^ 2) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg _) hz
  have hq0 : 0 < q := by omega
  have hd0 : 0 < d := by omega
  have hgr : g * r < p * q := by
    apply lt_of_mul_lt_mul_right _ hr0.le
    linarith only [hj',hj,mul_le_mul_of_nonneg_left (show r ^ 2 ≤ s - 1 by omega) hg.le]
  have hgd : g < d := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ r - 1 by omega)
    linarith only [hgr,hd',hg]
  have hdp : d * r < p ^ 2 := by
    linarith only [hd',hgd,mul_pos hp0 (show 0 < p - q - 1 by omega),
      mul_nonneg (show 0 ≤ p-2 by omega) hd0.le,
      congrArg (fun t => p * t) hd,hp0]
  have hgs : g * s < p ^ 2 * r := by
    have hqr : p * q * r ≤ p * (p - 1) * r := by gcongr; omega
    have h' : g < p * r := by
      calc
        g < p := by omega
        _ ≤ p * r := le_mul_of_one_le_right hp0.le (by omega)
    linarith only [hj',hj,hqr,h']
  have hg2 : p ^ 7 * g ^ 2 < r ^ 6 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 4 by positivity)
    have hm : (g * s) ^ 2 < (p ^ 2 * r) ^ 2 := by gcongr
    linarith only [mul_lt_mul_of_pos_left hm (show 0 < r ^ 4 by positivity),
      mul_lt_mul_of_pos_right hl (show 0 < g ^ 2 by positivity)]
  have hr6 : p ^ 7 < r ^ 6 := by
    have h1 : 1 ≤ g ^ 2 := one_le_pow₀ hg
    exact (le_mul_of_one_le_right (show 0 ≤ p ^ 7 by positivity) h1).trans_lt hg2
  have hr' : 3 * p < 2 * r := by
    by_contra! h
    have h6 : (2 * r) ^ 6 ≤ (3 * p) ^ 6 := by gcongr
    linarith only [h6,hr6,mul_le_mul_of_nonneg_right (show 15 ≤ p by omega)
      (show 0 ≤ p ^ 6 by positivity),show 0 < p ^ 6 by positivity]
  have hd2 : 2 * d ≤ p := by
    apply le_of_mul_le_mul_right _ hp0
    linarith only [hd',show g < p by omega,mul_le_mul_of_nonneg_left
      (show p ≤ r - 1 by omega) hd0.le,congrArg (fun t => p * t) hd]
  have hd3 : 15 * d < 4 * r := by
    have h : d * (r + p) < p ^ 2 := by
      linarith only [hd',hgd,hd2,congrArg (fun t => p * t) hd]
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [h,mul_lt_mul_of_pos_right hr' hd0,mul_lt_mul_of_pos_right hr' hp0]
  refine ⟨by omega,hgd,hd3,?_⟩
  intro hrd
  have hr3 : r ^ 3 < p ^ 4 := by
    have h2 : (d * r) ^ 2 < (p ^ 2) ^ 2 := by gcongr
    linarith only [h2,mul_lt_mul_of_pos_right hrd (show 0 < r ^ 2 by positivity)]
  have h9 : 9 * r ^ 2 < 4 * p ^ 3 := by
    by_contra! h
    have hc : (4 * p ^ 3) ^ 3 ≤ (9 * r ^ 2) ^ 3 := by gcongr
    have h6 : (r ^ 3) ^ 2 < (p ^ 4) ^ 2 := by gcongr
    linarith only [hc,h6,mul_le_mul_of_nonneg_right (show 15 ≤ p by omega)
      (show 0 ≤ p ^ 8 by positivity),show 0 < p ^ 8 by positivity]
  have h3 : 3 * p ^ 2 * g < 2 * r ^ 2 := by
    by_contra! h
    have h2 : (2 * r ^ 2) ^ 2 ≤ (3 * p ^ 2 * g) ^ 2 := by gcongr
    linarith only [hg2,mul_le_mul_of_nonneg_right h2 (show 0 ≤ p ^ 3 by positivity),
      mul_lt_mul_of_pos_right h9 (show 0 < r ^ 4 by positivity)]
  apply lt_of_le_of_lt _ h3
  rw [sq]
  gcongr
  omega

lemma residual_size {p q r s H K : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hr2 : r < 2 * p ^ 2) (hss : s < p ^ 2 * r) (hz : r ^ 2 < s)
    (hk : K < (q + 1) * r ^ 4)
    (hH : H * p ^ 12 * s ^ 2 < K * (p * p ^ 12 + s * s ^ 2)) :
    H < 2 * (p * q) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hs4 : s < 2 * p ^ 4 := by
    apply hss.trans_le
    calc
      p ^ 2 * r ≤ p ^ 2 * (2 * p ^ 2) := by gcongr
      _ = _ := by ring
  have hs3 : p * p ^ 12 + s * s ^ 2 ≤ (p + 8) * p ^ 12 := by
    have ht : s ^ 3 ≤ (2 * p ^ 4) ^ 3 := by gcongr
    linarith only [ht]
  have hr4 : r ^ 4 ≤ s ^ 2 := by
    have ht : (r ^ 2) ^ 2 ≤ s ^ 2 := by gcongr
    linarith only [ht]
  have hqp : (q + 1) * (p + 8) ≤ 2 * (p * q) := by
    nlinarith only [hq,hp,mul_nonneg (show 0 ≤ q-13 by omega) (show 0 ≤ p-15 by omega)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 12 * s ^ 2 by positivity)
  rw [← mul_assoc H]
  apply hH.trans_le
  calc
    K * (p * p ^ 12 + s * s ^ 2) ≤ (q + 1) * s ^ 2 * ((p + 8) * p ^ 12) :=
      mul_le_mul (hk.le.trans (by gcongr)) hs3 (by positivity) (by positivity)
    _ = (q + 1) * (p + 8) * (p ^ 12 * s ^ 2) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1200000 in
lemma no_six_two_one {p q r s A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (ha : (p - 1) * A + 1 = p * p ^ 12)
    (hb : (r - 1) * B + 1 = r * r ^ 4)
    (hc : (s - 1) * C + 1 = s * s ^ 2)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * p ^ 12 * r ^ 4 * s ^ 2 = q * A * B * C + 1)
    (hpos : 0 < (p - q - 1) * r - (q + 1) * (p - 1))
    (hss : s < p ^ 2 * r) (hrs : r * s < p ^ 6) : False := by
  let d := p - q - 1
  let g := d * r - (q + 1) * (p - 1)
  let J := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  let H := q * B * p * s - (q + 1) * r ^ 4 * (p - 1) * (s - 1)
  have hd : 0 < d := by dsimp only [d]; omega
  have hg0 : 0 < g := hpos
  have hj : 0 < J := sub_pos.mpr hg
  have hd' : d * (r - 1) = p * q + g := by dsimp only [g,d]; ring
  have hj' : J = p * q * r - g * (s - 1) := by dsimp only [J,g,d]; ring
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hx2 : p ^ 2 ≤ p ^ 12 := pow_le_pow_right₀ hp1.le (by decide)
  have hy2 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr1.le (by decide)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx2 ha
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 hy2 hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 le_rfl hc
  have hqb := mul_pos hq0 ((hr0.trans_le hry).trans hyb)
  have hK := mul_pos hqb ((hs0.trans_le hsz).trans hzc)
  have h₁ := first_small hp1 hr hs hq0 (hp0.trans_le hpx) (hr0.trans_le hry)
    (hs0.trans_le hsz) ha hb hc hg he
  have h₂ := second_small' (hp.trans (hr.trans hs)) hq0 hp1 hr1 le_rfl hpx hry hc ha hb
    (show (q + 1) * s ^ 2 * p ^ 12 * r ^ 4 = q * C * A * B + 1 by linarith only [he]) hp.le
  have h₃ : p ^ 12 < (q + 1) * r ^ 4 * s ^ 2 := last_small hp0
    (level_ne hoq hop _ _) hxa (hp0.trans_le hpx) hK ha (by linarith only [he])
  have hl : p ^ 11 < r ^ 4 * s ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [h₃,mul_le_mul_of_nonneg_right hp.le (show 0 ≤ r ^ 4 * s ^ 2 by positivity)]
  have hz := square_dominance hq hp hr hs hrs h₁ h₂ hl
  obtain ⟨hr23,hgd,hdr,hpg⟩ := sixth_gap hq hp hr rfl hg0 hj hd' hj' hl hz
  obtain ⟨heY,hH,hH'⟩ := second_residual hp1 hr hs hqb hpx hsz ha hb hc he
  change J * r ^ 4 = p * q * s + (r - 1) * H at heY
  have hr2 : r < 2 * p ^ 2 := (window_pair (by omega) hp hr hs hg).1.trans_le (by gcongr; omega)
  have hh := residual_size hq hp hr hs hr2 hss hz (level_factor hq0 (hp.trans hr) hy2 hb) hH'
  have hod : Odd d := by
    convert odd_sub_even hop hoq.add_one using 1
    dsimp only [d]; ring
  have hog : Odd g := odd_sub_even (hod.mul hor) (hoq.add_one.mul_right _)
  have hoj : Odd J := odd_sub_even (((hop.mul hoq).mul hor).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  exact small_even_gap hd hg0 hj (mul_pos hp0 hq0) hr23 hod hog hoj hor hd' hj' heY hH hh
    hgd hdr hpg

-- For (5,1,1), use the exact odd integer ((J+3d)P+2dJ-d²(r+s-1)) to rule out both signs.

lemma geo_ten {p A : ℤ} (hp : 1 < p) (ha : (p - 1) * A + 1 = p * p ^ 10) :
    A = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10 := by
  apply mul_left_cancel₀ (show p - 1 ≠ 0 by omega)
  linear_combination ha

lemma geo_two {p A : ℤ} (hp : 1 < p) (ha : (p - 1) * A + 1 = p * p ^ 2) :
    A = 1 + p + p ^ 2 := by
  apply mul_left_cancel₀ (show p - 1 ≠ 0 by omega)
  linear_combination ha

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma mod_three_511 : ∀ p r s q : ZMod 3,
    p ≠ 0 → r ≠ 0 → s ≠ 0 → q ≠ 0 →
    let A := 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10
    let B := 1 + r + r ^ 2
    let C := 1 + s + s ^ 2
    (q + 1) * p ^ 10 * r ^ 2 * s ^ 2 = q * A * B * C + 1 →
    let d := p - q - 1
    let H := q * B * p * s - (q + 1) * r ^ 2 * (p - 1) * (s - 1)
    let L := (q + 1) * r ^ 2 * s ^ 2
    let D := L - p * (L - q * B * C)
    d ≠ 1 ∧ H = 2 ∧ (d = 0 → D = 0) := by
  intro p r s q hp hr hs hq A B C he d H L D
  have h1 : ∀ t : ZMod 3, t ≠ 0 →
      let a := 1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6 + t ^ 7 + t ^ 8 + t ^ 9 + t ^ 10
      (a = 1 → t = 2) ∧ t ^ 10 = 1 := by decide
  have h2 : ∀ t : ZMod 3, t ≠ 0 →
      let a := 1 + t + t ^ 2
      (a = 0 ∨ (a = 1 ∧ t = 2)) ∧ t ^ 2 = 1 := by decide
  rw [(h1 p hp).2,(h2 r hr).2,(h2 s hs).2] at he
  have he' : A * B * C = 1 := by
    apply mul_left_cancel₀ hq
    linear_combination -he
  have hne : B ≠ 0 := by intro hz; rw [hz,mul_zero,zero_mul] at he'; exact zero_ne_one he'
  have hne' : C ≠ 0 := by intro hz; rw [hz,mul_zero] at he'; exact zero_ne_one he'
  obtain ⟨hb,hr'⟩ := (h2 r hr).1.resolve_left hne
  obtain ⟨hc,hs'⟩ := (h2 s hs).1.resolve_left hne'
  change B = 1 at hb
  change C = 1 at hc
  rw [hb,hc,mul_one,mul_one] at he'
  have hp' := (h1 p hp).1 he'
  dsimp only [D,H,L,d]
  rw [hp',hr',hs',hb,hc]
  exact (show ∀ k : ZMod 3, k ≠ 0 →
      (2 - k - 1 ≠ 1 ∧
       k * 1 * 2 * 2 - (k + 1) * 2 ^ 2 * (2 - 1) * (2 - 1) = 2 ∧
       (2 - k - 1 = 0 → (k + 1) * 2 ^ 2 * 2 ^ 2 -
         2 * ((k + 1) * 2 ^ 2 * 2 ^ 2 - k * 1 * 1) = 0)) by decide) q hq

set_option maxHeartbeats 900000 in
lemma residue_constraints {p q r s d H D A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3r : ¬ (3 : ℤ) ∣ r)
    (h3s : ¬ (3 : ℤ) ∣ s) (h3q : ¬ (3 : ℤ) ∣ q)
    (hd : 0 < d) (hh : 0 < H) (hD : 0 < D)
    (hod : Odd d) (hoh : Odd H)
    (ha : (p - 1) * A + 1 = p * p ^ 10)
    (hb : (r - 1) * B + 1 = r * r ^ 2)
    (hc : (s - 1) * C + 1 = s * s ^ 2)
    (he : (q + 1) * p ^ 10 * r ^ 2 * s ^ 2 = q * A * B * C + 1)
    (hd' : d = p - q - 1)
    (hh' : H = q * B * p * s - (q + 1) * r ^ 2 * (p - 1) * (s - 1))
    (hD' : D = (q + 1) * r ^ 2 * s ^ 2 - p * ((q + 1) * r ^ 2 * s ^ 2 - q * B * C)) :
    3 ≤ d ∧ 5 ≤ H ∧ 0 < D := by
  have nz : ∀ t : ℤ, ¬ (3 : ℤ) ∣ t → (t : ZMod 3) ≠ 0 := by
    intro t ht
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ht
  have hz := mod_three_511 p r s q (nz p h3p) (nz r h3r) (nz s h3s) (nz q h3q)
  have he' := congrArg (fun t : ℤ => (t : ZMod 3)) he
  have hA := geo_ten hp ha
  have hB := geo_two (by omega) hb
  have hC := geo_two (by omega) hc
  rw [hA,hB,hC] at he'
  push_cast at he'
  have hdata : (d : ZMod 3) ≠ 1 ∧ (H : ZMod 3) = 2 ∧ ((d : ZMod 3) = 0 → (D : ZMod 3) = 0) := by
    rw [hd',hh',hD',hB,hC]
    push_cast
    exact hz he'
  obtain ⟨hd3,hh3,_⟩ := hdata
  have hd1 : d ≠ 1 := by intro h; rw [h] at hd3; norm_num at hd3
  have hd2 : 3 ≤ d := by obtain ⟨k,hk⟩ := hod; omega
  have hH5 : 5 ≤ H := by
    have hH2 : H % 3 = 2 := by
      have h := (ZMod.intCast_eq_intCast_iff' H 2 3).mp (by simpa)
      norm_num at h
      exact h
    obtain ⟨k,hk⟩ := hoh
    omega
  exact ⟨hd2,hH5,hD⟩

-- A symmetric identity when the last two exponents are both one.
lemma symmetric_gap {d P r s J D : ℤ}
    (hd : Odd d) (hr : Odd r) (hs : Odd s) (hj : Odd J)
    (hr1 : 1 < r) (hs1 : 1 < s)
    (he : J = P*r*s - (P+d)*(r-1)*(s-1))
    (he' : D = P*(1+r+r^2)*(1+s+s^2) - (P+d)*r^2*s^2) :
    r+s-1+3*d*P ≤ J^2+d*D ∨ r+s-1+J^2+d*D ≤ 3*d*P := by
  let U := r+s-1
  let I := (J+3*d)*P+2*d*J-d^2*U
  have hI : Odd I := by
    have hU : Odd U := (hr.add_odd hs).sub_odd odd_one
    have hv := hj.add_odd ((show Odd (3 : ℤ) from ⟨1,rfl⟩).mul hd)
    exact ((hv.mul_right P).add (((even_two (α := ℤ)).mul_right d).mul_right J)).sub_odd
      (hd.pow.mul hU)
  have hid : I * U = J^2 + d*D - 3*d*P := by
    dsimp only [I,U]
    rw [he,he']
    ring
  have hu : 0 < U := by dsimp only [U]; omega
  change U+3*d*P ≤ J^2+d*D ∨ U+J^2+d*D ≤ 3*d*P
  have hn : I ≠ 0 := by obtain ⟨k,hk⟩ := hI; omega
  rcases lt_or_gt_of_ne hn with hi | hi
  · right
    linarith only [hid,mul_le_mul_of_nonneg_right (show I ≤ -1 by omega) hu.le]
  · left
    linarith only [hid,mul_le_mul_of_nonneg_right (show 1 ≤ I by omega) hu.le]

set_option maxHeartbeats 1300000 in
lemma fifth_symmetric_size {p q d g J H D B r s : ℤ}
    (hp : 15 ≤ p) (hq : 0 < q) (hqp : q+1 < p) (hr : p < r) (hs : r < s)
    (hd : 3 ≤ d) (hhr : d*r < 2*p^2) (hd' : d*r = (q+1)*(p-1)+g)
    (hgs : g*s < p^2*r) (hss : s < p^2*r)
    (hj : 0 < J) (hD : 0 < D) (hh : 5 ≤ H)
    (he : J*r^2 = p*q*s+(r-1)*H)
    (he' : H*s^2 = p*q*B+(s-1)*D) (hb : B = 1+r+r^2)
    (hl : p^9 < r^2*s^2) (hu : D*p^9 < r^2*s^2) :
    3*d*(p*q) < s ∧ J^2+d*D < s := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hd0 : 0 < d := by omega
  have hh0 : 0 < H := by omega
  have h2 : 3*r < 2*p^2 := by linarith only [hhr,mul_le_mul_of_nonneg_right hd hr0.le]
  have hr2 : r < p^2 := by linarith only [h2,hr0]
  have hrs : 7*p^4 < 2*r*s := by
    by_contra! hn
    have h1 : (2*r*s)^2 ≤ (7*p^4)^2 := by gcongr
    linarith only [hl,h1,mul_le_mul_of_nonneg_right hp (show 0 ≤ p^8 by positivity),
      show 0 < p^8 by positivity]
  have h6 : 6*r < s := by
    have hr4 : (3*r)^2 < (2*p^2)^2 := by gcongr
    apply lt_of_mul_lt_mul_left _ hr0.le
    linarith only [hr4,hrs,show 0 < p^4 by positivity]
  have hd6 : 6*d*r < 7*p^2 := by
    have hg : 6*g < p^2 := by
      by_cases hg : 0 < g
      · apply lt_of_mul_lt_mul_right _ hr0.le
        linarith only [hgs,mul_lt_mul_of_pos_left h6 hg]
      · linarith only [mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 6 by decide) (le_of_not_gt hg),
          sq_pos_of_pos hp0]
    have hm : (q+1)*(p-1) ≤ p*p := by gcongr <;> omega
    linarith only [hg,hd',hm]
  have hP : p*q < p^2 := by nlinarith only [hp0,hqp]
  refine ⟨?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hr0.le
    have hm : (6*d*r)*(p*q) < 7*p^2*p^2 := by gcongr
    linarith only [hm,hrs]
  have hD1 : D < s := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^9 by positivity)
    have h1 : r^2*s^2 < (p^2)^2*(p^2*p^2)*s := by
      rw [sq s, ← mul_assoc]
      gcongr
      exact hss.trans (by gcongr)
    linarith only [hu,h1,mul_lt_mul_of_pos_right (show 1 < p by omega)
      (show 0 < p^8*s by positivity)]
  have hh2 : H*s^2 < 2*p^2*r^2 + s^2 := by
    have hb' : B < 2*r^2 := by nlinarith only [hb,show 16 ≤ r by omega]
    have h1 : p*q*B < p^2*(2*r^2) := by gcongr; nlinarith only [hb,hr0,sq_nonneg r]
    linarith only [he',h1,mul_lt_mul_of_pos_left hD1 hs0,hD]
  have hsp : s < p*r := by
    by_contra! hn
    have h1 : (p*r)^2 ≤ s^2 := by gcongr
    linarith only [h1,hh2,mul_le_mul_of_nonneg_right hh (sq_nonneg s),sq_nonneg s]
  have hh3 : H < p^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg s)
    have h1 : p^2*(6*r)^2 < p^2*s^2 := by gcongr
    have h2 : 2*s^2 ≤ p^2*s^2 := by gcongr; nlinarith only [hp]
    linarith only [hh2,h1,h2,show 0 < p^2*r^2 by positivity]
  have hj1 : 5*J*r^2 < 6*p^2*s := by
    have h1 : (r-1)*H ≤ r*p^2 := by gcongr; omega
    linarith only [he,h1,mul_lt_mul_of_pos_right hP hs0,
      mul_lt_mul_of_pos_left h6 (sq_pos_of_pos hp0),show 0 < p^2*r by positivity]
  have hr4 : p^7 < r^4 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
    have h1 : r^2*s^2 < r^2*(p*r)^2 := by gcongr
    linarith only [h1,hl]
  have hr3 : 7*p^5 < 4*r^3 := by
    by_contra! hn
    have h1 : (4*r^3)^4 ≤ (7*p^5)^4 := by gcongr
    have h2 : (p^7)^3 ≤ (r^4)^3 := by gcongr
    linarith only [h1,h2,mul_le_mul_of_nonneg_right hp (show 0 ≤ p^20 by positivity),
      show 0 < p^20 by positivity]
  have hj2 : 10*J^2 < 9*s := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ r^4 by positivity)
    have h1 : (5*J*r^2)^2 < (6*p^2*s)^2 := by gcongr
    have h2 : p^4*s^2 < p^4*(p*r)*s := by
      rw [sq s,← mul_assoc]; gcongr
    linarith only [h1,h2,mul_lt_mul_of_pos_right hr3 (mul_pos hr0 hs0),
      show 0 < p^5*r*s by positivity]
  have hD2 : 10*d*D < s := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^9 by positivity)
    have h1 : (d*r)*r*s*s ≤ (2*p^2)*p^2*(p*p^2)*s := by
      gcongr
      exact hsp.le.trans (by gcongr)
    have h2 : 20 ≤ p^2 := by nlinarith only [hp]
    linarith only [mul_lt_mul_of_pos_left hu hd0,h1,
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ p^7*s by positivity)]
  linarith only [hj2,hD2]

set_option maxHeartbeats 2400000 in
lemma no_five_one_one {p q r s A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q)
    (h3r : ¬ (3 : ℤ) ∣ r) (h3s : ¬ (3 : ℤ) ∣ s)
    (ha : (p - 1) * A + 1 = p * p ^ 10)
    (hb : (r - 1) * B + 1 = r * r ^ 2)
    (hc : (s - 1) * C + 1 = s * s ^ 2)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * p ^ 10 * r ^ 2 * s ^ 2 = q * A * B * C + 1)
    (hpos : 0 < (p - q - 1) * r - (q + 1) * (p - 1))
    (hss : s < p ^ 2 * r) : False := by
  let d := p - q - 1
  let g := d * r - (q + 1) * (p - 1)
  let J := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  let H := q * B * p * s - (q + 1) * r ^ 2 * (p - 1) * (s - 1)
  let L := (q + 1) * r ^ 2 * s ^ 2
  let D := L - p * (L - q * B * C)
  have hp15 : 15 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hd : 0 < d := by dsimp only [d]; omega
  have hg0 : 0 < g := hpos
  have hj : 0 < J := sub_pos.mpr hg
  have hd' : d * r = (q + 1) * (p - 1) + g := by dsimp only [g]; ring
  have hj' : J = p * q * r - g * (s - 1) := by dsimp only [J,g,d]; ring
  have hdr : d * r < 2 * p ^ 2 := by
    have hw := (global_integers (by omega) hp hr hs hg).2
    dsimp only [d]
    apply hw.trans_le
    rw [sq]
    calc
      _ ≤ 2 * p * p := by gcongr; omega
      _ = _ := by ring
  have hgs : g * s < p ^ 2 * r := by
    have h1 : J = (q+1)*(p-1)*(r-1)-g*s := by dsimp only [J,g,d]; ring
    have h2 : (q+1)*(p-1)*(r-1) ≤ p*p*r := by gcongr <;> omega
    linarith only [h1,h2,hj]
  have hx2 : p ^ 2 ≤ p ^ 10 := pow_le_pow_right₀ hp1.le (by decide)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx2 ha
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 le_rfl hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 le_rfl hc
  have hk := mul_pos hq0 ((hr0.trans_le hry).trans hyb)
  have hK := mul_pos hk ((hs0.trans_le hsz).trans hzc)
  have he' : L * p ^ 10 = q * B * C * A + 1 := by dsimp only [L]; linarith only [he]
  have hD : 0 < D := pos_component (level_ne hoq hop _ _) hxa (hp0.trans_le hpx) hK ha he'
  have hAD : D * A = (q + 1) * r ^ 2 * s ^ 2 - p := by
    have := (component_id ha he').1
    change L = D * A + p at this
    change D * A = L - p
    omega
  have hD9 : D * p ^ 9 < r ^ 2 * s ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [hAD,mul_lt_mul_of_pos_left hxa hD,hp0,
      mul_le_mul_of_nonneg_right hp.le (show 0 ≤ r ^ 2 * s ^ 2 by positivity)]
  have hl : p ^ 9 < r ^ 2 * s ^ 2 :=
    lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (show 1 ≤ D by omega)) hD9
  obtain ⟨hJ,hH,_⟩ := second_residual hp1 hr hs hk hpx hsz ha hb hc he
  change 0 < H at hH
  change J * r ^ 2 = p * q * s + (r - 1) * H at hJ
  have heH : H * s ^ 2 = p * q * B + (s - 1) * D := by
    dsimp only [H,D,L]
    linear_combination -q * B * p * hc
  have hod : Odd d := by
    convert odd_sub_even hop hoq.add_one using 1
    dsimp only [d]; ring
  have hB := geo_two hr1 hb
  have hC := geo_two hs1 hc
  have hob : Odd B := hB.symm ▸ ((odd_one.add_odd hor).add_odd hor.pow)
  have hoh : Odd H := odd_sub_even (((hoq.mul hob).mul hop).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  obtain ⟨hd3,hh5,_⟩ := residue_constraints hp1 hr hs h3p h3r h3s h3q hd hH hD hod hoh
    ha hb hc he rfl rfl rfl
  have hoj : Odd J := odd_sub_even (((hop.mul hoq).mul hor).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  obtain ⟨h₁,h₂⟩ := fifth_symmetric_size hp15 hq0 hp hr hs hd3 hdr hd' hgs hss hj hD hh5
    hJ heH hB hl hD9
  have heJ : J = p*q*r*s - (p*q+d)*(r-1)*(s-1) := by dsimp only [J,d]; ring
  have heD : D = p*q*(1+r+r^2)*(1+s+s^2) - (p*q+d)*r^2*s^2 := by
    dsimp only [D,L,d]
    rw [hB,hC]
    ring
  rcases symmetric_gap hod hor hos hoj hr1 hs1 heJ heD with h|h
  · linarith only [h,h₂,hr1,show 0 < d*(p*q) by positivity]
  · linarith only [h,h₁,hr1,sq_nonneg J,mul_pos hd hD]

-- For (4,1,1), assuming s ≥ pr gives 3d³g < p. An auxiliary integer must vanish.

-- A second exact identity for two exponents equal to one.
lemma edge_relation {P r s d g H J : ℤ}
    (hp : 0 < P) (hg : 0 < g) (hd : d*r = P+d+g)
    (hj : J = P*r-g*(s-1)) (he : J*r^2 = P*s+(r-1)*H) :
    let K := d*(P-d)-g*(d+J)
    K*(P*g+(g+d)^2) = d*(d^2*P-(g+d)^3-H*g^2) := by
  intro K
  have h0 : g*J*r^2 = P^2*r+P*(g-J)+(r-1)*g*H := by
    linear_combination g*he + P*hj
  have h1 : J*(P*g+(g+d)^2) = d*(P^2+P*d+H*g) := by
    apply mul_left_cancel₀ (add_pos hp hg).ne'
    linear_combination d^2 * h0 - (g*J*(d*r+(P+d+g))-d*P^2-d*g*H)*hd
  dsimp only [K]
  linear_combination -g * h1

set_option maxHeartbeats 950000 in
lemma fourth_large_window {p q r s d g D H B : ℤ}
    (hp : 15 ≤ p) (hq : 0 < q) (hd : 3 ≤ d) (hdp : d = p-q-1)
    (hr : p < r) (hs : p*r ≤ s) (hg : 0 < g) (hD : 0 < D) (hh : 5 ≤ H)
    (hd' : d*r = p*q+d+g) (hgs : g*s < p^2*r)
    (hb : B = 1+r+r^2) (he : H*s^2 = p*q*B+(s-1)*D)
    (hu : D*p^7 < r^2*s^2) :
    3*d^3*g < p ∧ d^3*g*H < 2*p ∧ 8*p^2 < 9*(p*q) ∧ (d^3 < g → 40*(d+g) < p) := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hd0 : 0 < d := by omega
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hgp : g < p := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p*r by positivity)
    linarith only [hgs,mul_le_mul_of_nonneg_left hs hg.le]
  have hdr : d*r < p^2 := by
    have h0 : p*q ≤ p*(p-4) := by gcongr; omega
    linarith only [hd',h0,hgp,hdp,hq,hp0]
  have hB : p*q*B < 2*s^2 := by
    have h1 : B < 2*r^2 := by nlinarith only [hb,show 16 ≤ r by omega]
    have h2 : p*q*B < p*p*(2*r^2) := by gcongr <;> nlinarith only [hb,hr0,sq_nonneg r,hdp,hd]
    have h3 : (p*r)^2 ≤ s^2 := by gcongr
    linarith only [h2,h3]
  have hm : (H-2)*s < D := by
    apply lt_of_mul_lt_mul_right _ hs0.le
    linarith only [he,hB,hD]
  have hlt : d^3*g*(H-2) < p := by
    have h₁ : (H-2)*p^7 < r^2*s := by
      apply lt_of_mul_lt_mul_right _ hs0.le
      linarith only [hu,mul_lt_mul_of_pos_right hm (show 0 < p^7 by positivity)]
    have h₂ : d^3*r^2*(g*s) < (d*r)^3*p^2 := by
      linarith only [mul_lt_mul_of_pos_left hgs (show 0 < d^3*r^2 by positivity)]
    have h₃ : (d*r)^3*p^2 ≤ (p^2)^3*p^2 := by gcongr
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^7 by positivity)
    linarith only [h₂,h₃,mul_lt_mul_of_pos_left h₁ (show 0 < d^3*g by positivity)]
  have ht : 3*d^3*g < p := by
    linarith only [hlt,mul_le_mul_of_nonneg_left hh (show 0 ≤ d^3*g by positivity)]
  have h3 : 27*g ≤ d^3*g := by
    change (3:ℤ)^3*g ≤ _
    gcongr
  have h4 : 9*d ≤ d^3*g := by
    have h5 : (3:ℤ)^2*d*1 ≤ d^2*d*g := by gcongr; omega
    linarith only [h5]
  have h5 : 8*p^2 < 9*(p*q) := by
    have h6 : 8*p < 9*q := by linarith only [hdp,ht,h4,hd]
    linarith only [mul_lt_mul_of_pos_left h6 hp0]
  have h6 : 40*(d+g) < p ∨ g ≤ d^3 := by
    by_cases h : g ≤ d^3
    · exact Or.inr h
    · left
      have h7 : d ≤ d^3 := le_self_pow₀ (by omega) (by decide)
      linarith only [ht,h3,h7,not_le.mp h,hg]
  exact ⟨ht,by linarith only [ht,hlt,hp0],h5,fun h => h6.resolve_right (not_le_of_gt h)⟩

set_option maxHeartbeats 1200000 in
lemma vanishing_edge {p P d g H J K : ℤ}
    (hp : 0 < p) (hP : 8*p^2 < 9*P) (hd : 3 ≤ d) (hg : 0 < g) (hh : 0 < H)
    (ht : 3*d^3*g < p) (hu : d^3*g*H < 2*p)
    (hk : K = d*(P-d)-g*(d+J))
    (he : K*(P*g+(g+d)^2) = d*(d^2*P-(g+d)^3-H*g^2)) :
    d^3 < g ∧ K = 0 ∧ g*J < d*P ∧ d^2*P = (g+d)^3 + H*g^2 ∧
      (d^5-1)*P < d^3*g^3 := by
  have hd0 : 0 < d := by omega
  have hp0 : 0 < P := by have := sq_pos_of_pos hp; omega
  have hd1 : 1 ≤ d := by omega
  have hg1 : 1 ≤ g := by omega
  have h1 : 24*d^5*g^2 < p^2 := by
    have h : (3*d^3*g)^2 < p^2 := by gcongr
    linarith only [h,mul_le_mul_of_nonneg_right hd (show 0 ≤ d^5*g^2 by positivity),
      show 0 < d^5*g^2 by positivity]
  have h2 : 8*d^3*H*g^2 < p^2 := by
    have h0 : 27*g ≤ d^3*g := by change (3:ℤ)^3*g ≤ _; gcongr
    linarith only [mul_lt_mul_of_pos_right hu hg,
      mul_lt_mul_of_pos_left (show 16*g < p by linarith only [ht,h0,hg]) hp]
  have hm : 12*d^5*g^2 + d^3*H*g^2 < P := by
    linarith only [hP,h1,h2,sq_nonneg p]
  let T := P*g+(g+d)^2
  have hs : P*g < T := by
    dsimp only [T]
    exact lt_add_of_pos_right _ (sq_pos_of_pos (by omega))
  have hT : 0 < T := (mul_pos hp0 hg).trans hs
  have h3 : (d^3-g*K)*T =
      d*(d+g)^2*(d^2+g*(d+g))+d*H*g^3 := by
    dsimp only [T]
    linear_combination -g*he
  have h4 : g*K < d^3 := sub_pos.mp (pos_of_mul_pos_left
    (show 0 < (d^3-g*K)*T by rw [h3]; positivity) hT.le)
  have hdg : d^3 < g := by
    by_contra! hle
    have h0 : (d+g)^2*(d^2+g*(d+g)) ≤ 12*d^4*g^3 := by
      have a : d^4 ≤ d^4*g^3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hg1)
      have b : d^3*g ≤ d^4*g^3 := by
        have h' : d^3*g^1 ≤ d^4*g^3 := by gcongr <;> decide
        simpa using h'
      have c : d^2*g^2 ≤ d^4*g^3 := by gcongr <;> decide
      have e : d*g^3 ≤ d^4*g^3 := by
        gcongr
        exact le_self_pow₀ hd1 (by decide)
      have f : g^4 ≤ d^4*g^3 := by
        have h' : g ≤ d^4 := hle.trans (pow_le_pow_right₀ hd1 (by decide))
        linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ g^3 by positivity)]
      linarith only [a,b,c,e,f]
    have h5 : d*H*g^3 ≤ d^3*H*g^3 := by
      gcongr
      exact le_self_pow₀ hd1 (by decide)
    have hn : T ≤ (d^3-g*K)*T := le_mul_of_one_le_left hT.le (by omega)
    linarith only [hn,hs,h3,mul_le_mul_of_nonneg_left h0 hd0.le,
      h5,mul_lt_mul_of_pos_right hm hg]
  have hK : K = 0 := by
    have hkup : K < 1 := by
      by_contra! hn
      linarith only [hdg,h4,le_mul_of_one_le_right hg.le hn]
    have hdg' : d ≤ g := (le_self_pow₀ hd1 (by decide : (3:ℕ) ≠ 0)).trans hdg.le
    have hlow : -1 < K := by
      by_contra! hn
      have h5 : d*(g+d)^3 ≤ d^5*(2*g)^3 := by
        have hdd : d ≤ d^5 := le_self_pow₀ hd1 (by decide)
        gcongr; omega
      have h6 : d*H*g^2 ≤ d^3*H*g^2*g := by
        have hdd : d ≤ d^3 := le_self_pow₀ hd1 (by decide)
        calc
          _ ≤ d^3*H*g^2 := by gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hg1
      change K*T = _ at he
      linarith only [he,h5,h6,mul_lt_mul_of_pos_right hm hg,hs,
        mul_le_mul_of_nonneg_right hn hT.le,show 0 < d^5*g^3 by positivity,
        show 0 < d^3*P by positivity]
    omega
  have hkj : g*J < d*P := by
    linarith only [hk,hK,sq_pos_of_pos hd0,mul_pos hd0 hg]
  have hkp : d^2*P = (g+d)^3 + H*g^2 := by
    rw [hK,zero_mul] at he
    exact sub_eq_zero.mp (show d^2*P-((g+d)^3+H*g^2) = 0 by
      have := (mul_eq_zero.mp he.symm).resolve_left hd0.ne'
      linarith only [this])
  refine ⟨hdg,hK,hkj,hkp,?_⟩
  have hdg' : d ≤ g := (le_self_pow₀ hd1 (by decide : (3:ℕ) ≠ 0)).trans hdg.le
  have h5 : d^4*g^2 ≤ d^5*g^2 := by gcongr; decide
  have h6 : d^5*g*d ≤ d^5*g*g := by gcongr
  have h7 : d^4*g*d ≤ d^4*g*g := by gcongr
  have h8 : d^4*d*d ≤ d^4*g*g := by gcongr
  linarith only [congrArg (fun x => d^3*x) hkp,h5,h6,h7,h8,hm,
    show 0 < d^5*g^2 by positivity]

-- The fifth powers P⁵ and (P+d+g)⁵ bound the remaining correction.

lemma fifth_tangent {x y : ℤ} (hy : 0 < y) (h : y ≤ x) :
    0 ≤ y^5-x^5+5*(x-y)*x^4 ∧ y^5-x^5+5*(x-y)*x^4 ≤ 10*(x-y)^2*x^3 := by
  have hx := hy.trans_le h
  have he : y^5-x^5+5*(x-y)*x^4 = (x-y)^2*(4*x^3+3*y*x^2+2*y^2*x+y^3) := by ring
  rw [he]
  refine ⟨by positivity,?_⟩
  have hu : 4*x^3+3*y*x^2+2*y^2*x+y^3 ≤ 4*x^3+3*x*x^2+2*x^2*x+x^3 := by gcongr
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (x-y))]

set_option maxHeartbeats 900000 in
lemma fifth_level_tangent {p q d g : ℤ}
    (hp : 15 ≤ p) (hq : 0 < q) (hd : 3 ≤ d) (hdp : d = p-q-1)
    (ht : 3*d^3*g < p) (hg : d^3 < g) (h40 : 40*(d+g) < p) :
    (p-5*(d+1))*(p^9-1) < (p*q)^5 ∧
    (p*q+d+g)^5 < (p-5*(d+1)+1)*(p^9-1) := by
  have hp0 : 0 < p := by omega
  have hd0 : 0 < d := by omega
  have hg0 : 0 < g := lt_trans (by positivity) hg
  have h0 : d ≤ d^3 := le_self_pow₀ (by omega) (by decide)
  have hq1 : p*q < p^2 := by nlinarith only [hd,hdp,hp]
  have hq2 : p*q+d+g < p^2 := by
    linarith only [congrArg (fun x => p*x) hdp,h40,hp,mul_pos hp0 hd0]
  have hp' : 40*(d+1)^2 < p := by
    have h1 : d+1 ≤ 2*d := by omega
    have h2 : (d+1)^2 ≤ (2*d)^2 := by gcongr
    have h3 : (3:ℤ)^4*d^2 ≤ d^4*d^2 := by gcongr
    linarith only [ht,h2,h3,mul_lt_mul_of_pos_left hg (show 0 < d^3 by positivity),sq_nonneg d]
  constructor
  · have h1 := (fifth_tangent (mul_pos hp0 hq) hq1.le).1
    linarith only [h1,congrArg (fun x => p^9*x) hdp,show 5*(d+1) < p by omega]
  · have h1 := (fifth_tangent (show 0 < p*q+d+g by positivity) hq2.le).2
    have h2 : (p^2-(p*q+d+g))^2 ≤ (p*(d+1))^2 := by
      have h3 : p^2-(p*q+d+g) ≤ p*(d+1) := by
        linarith only [congrArg (fun x => p*x) hdp,hd,hg0]
      gcongr
    have h3 : p ≤ p^8 := le_self_pow₀ (by omega) (by decide)
    have h4 : 15*p ≤ p^9 := by
      linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ p^8 by positivity),h3]
    linarith only [h1,h4,hd,hp0,mul_le_mul_of_nonneg_right h2 (show 0 ≤ p^6 by positivity),
      mul_lt_mul_of_pos_right hp' (show 0 < p^8 by positivity),
      mul_lt_mul_of_pos_right h40 (show 0 < p^8 by positivity),congrArg (fun x => p^9*x) hdp]

-- Compare d³g P(1+r+r²)/s² with d⁵ to within one.

set_option maxHeartbeats 850000 in
lemma fourth_square_window {P d g r s B J H : ℤ}
    (hp : 0 < P) (hd : 3 ≤ d) (hg : d^3 < g) (hr : 0 < r) (hs : 0 < s)
    (hg' : 2*g < P) (hh : 0 < H) (hj : 0 < J) (hb : B = 1+r+r^2)
    (hd' : d*r = P+d+g) (hj' : J = P*r-g*(s-1)) (hkj : g*J < d*P)
    (hkp : d^2*P = (g+d)^3+H*g^2) (hl : (d^5-1)*P < d^3*g^3)
    :
    (d^5-1)*s^2 < d^3*g*P*B ∧ d^3*g*P*B < d^5*s^2 := by
  have hd0 : 0 < d := by omega
  have hg0 : 0 < g := lt_trans (by positivity) hg
  have h1 : 2*g*s < P*(2*r+1) := by linarith only [hj',hg',hj]
  have h2 : g^2*s^2 < P^2*B := by
    have h : (2*g*s)^2 ≤ (P*(2*r+1))^2 := by gcongr
    rw [hb]
    linarith only [h,sq_pos_of_pos hp]
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [mul_lt_mul_of_pos_right hl (sq_pos_of_pos hs),
      mul_lt_mul_of_pos_left h2 (show 0 < d^3*g by positivity)]
  have hdg : d ≤ g := (show d ≤ d^3 by exact le_self_pow₀ (by omega) (by decide)).trans hg.le
  have hjp : J < P := by
    apply lt_of_mul_lt_mul_left _ hg0.le
    linarith only [hkj,mul_le_mul_of_nonneg_right hdg hp.le]
  have hds : P+J < d*s+g := by
    apply lt_of_mul_lt_mul_right _ hg0.le
    linarith only [congrArg (fun x => d*x) hj',congrArg (fun x => P*x) hd',
      mul_lt_mul_of_pos_left hjp hg0,mul_lt_mul_of_pos_left hjp hd0,mul_pos hd0 hg0,
      sq_nonneg g,mul_lt_mul_of_pos_right hg' hp,mul_pos hg0 hp]
  have h4 : P*(r+1) < (g+d)*s := by linarith only [hds,hj']
  have h5 : P^2*B < (g+d)^2*s^2 := by
    have h6 : (P*(r+1))^2 ≤ ((g+d)*s)^2 := by gcongr
    rw [hb]
    linarith only [h6,mul_pos (sq_pos_of_pos hp) hr]
  have h6 : g*(g+d)^2 < d^2*P := by
    linarith only [hkp,mul_pos hd0 (sq_pos_of_pos (show 0 < g+d by positivity)),
      mul_pos hh (sq_pos_of_pos hg0)]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mul_lt_mul_of_pos_left h5 (show 0 < d^3*g by positivity),
    mul_lt_mul_of_pos_right h6 (show 0 < d^3*s^2 by positivity)]

set_option maxHeartbeats 1000000 in
lemma fourth_last_size {p q d g r s A D J : ℤ}
    (hp : 15 ≤ p) (hq : 0 < q) (hd : 3 ≤ d) (hdp : d = p-q-1)
    (hr : p < r) (hs : p*r ≤ s)
    (ht : 3*d^3*g < p) (hg : d^3 < g) (h40 : 40*(d+g) < p)
    (hd' : d*r = p*q+d+g) (hj : 0 < J) (hj' : J = p*q*r-g*(s-1))
    (hkj : g*J < d*(p*q)) (ha : (p-1)*A+1 = p*p^8)
    (hAD : D*A = (q+1)*r^2*s^2-p) :
    (p-5*(d+1))*s^2 < d^3*g*(s-1)*D ∧
    d^3*g*(s-1)*D < (p-5*(d+1)+1)*s^2 := by
  let P := p*q
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hd0 : 0 < d := by omega
  have hg0 : 0 < g := lt_trans (by positivity) hg
  have hP : 0 < P := mul_pos hp0 hq
  have hdg : d ≤ g := (show d ≤ d^3 by exact le_self_pow₀ (by omega) (by decide)).trans hg.le
  have hjp : J < P := by
    apply lt_of_mul_lt_mul_left _ hg0.le
    change g*J < d*P at hkj
    linarith only [hkj,mul_le_mul_of_nonneg_right hdg hP.le]
  have ha' : D*(p^9-1) = (P+d)*r^2*s^2-p*(p-1) := by
    have hu : P+d = (q+1)*(p-1) := by dsimp only [P]; linarith only [hdp]
    rw [hu]
    linear_combination -D*ha+(p-1)*hAD
  have hid : d^3*g*(s-1)*D*(p^9-1) =
      (P+d)*(d*r)^2*(P*(d*r)-d*J)*s^2 - d^3*g*(s-1)*p*(p-1) := by
    change J = P*r-g*(s-1) at hj'
    linear_combination d^3*g*(s-1)*ha'+(P+d)*(d*r)^2*d*s^2*hj'
  have ht1 : 1 < p^9 := one_lt_pow₀ (by omega) (by decide)
  have ha0 : s > p^2 := by linarith only [hs,mul_lt_mul_of_pos_left hr hp0]
  have hs1 : 1 < s := by nlinarith only [ha0,hp]
  have hs3 : p^3 < s := by
    have h₁ : 2*p^2 < 3*P := by
      dsimp only [P]
      linarith only [congrArg (fun t => p*t) hdp,
        mul_lt_mul_of_pos_left (show 3*(d+1) < p by omega) hp0]
    have h₂ : (2*p^2)^2 < (3*P)^2 := by gcongr
    have h₃ : P^2 < d*g*s := by
      change J = P*r-g*(s-1) at hj'
      change d*r = P+d+g at hd'
      linarith only [congrArg (fun t => d*t) hj', congrArg (fun t => P*t) hd',
        mul_lt_mul_of_pos_left hjp hd0,mul_pos hd0 hg0,mul_pos hP hg0]
    have h₄ : d*g ≤ d^3*g := by
      gcongr
      exact le_self_pow₀ (by omega) (by decide)
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [h₂,h₃,mul_lt_mul_of_pos_right (show 3*d*g < p by linarith only [ht,h₄]) hs0,
      show 0 < p^4 by positivity]
  have hl : d^3*g*(s-1)*p*(p-1) < s^2 := by
    have h1 : d^3*g*p < s := by
      linarith only [mul_lt_mul_of_pos_right ht hp0,ha0,sq_nonneg p]
    have h2 : d^3*g*p*(p-1) < s := by
      have h3 : d^3*g*p < p*p := by
        linarith only [mul_lt_mul_of_pos_right ht hp0,sq_pos_of_pos hp0]
      linarith only [h3,h1,ha0,hs3,mul_lt_mul_of_pos_right h3 hp0,
        show 0 < d^3*g*p by positivity]
    linarith only [mul_lt_mul_of_pos_right h2 hs0,
      show 0 < d^3*g*p*(p-1) by exact mul_pos (by positivity) (by omega)]
  obtain ⟨hlo,hhi⟩ := fifth_level_tangent hp hq hd hdp ht hg h40
  change d*r = P+d+g at hd'
  change _ < P^5 at hlo
  change (P+d+g)^5 < _ at hhi
  constructor
  · have h₁ : P^2 < P*(d*r)-d*J := by
      rw [hd']
      linarith only [mul_lt_mul_of_pos_left hjp hd0,mul_pos hP hg0]
    have h₂ : P*P^2*P^2 ≤ (P+d)*(d*r)^2*(P*(d*r)-d*J) := by gcongr <;> omega
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^9-1 by omega)
    linarith only [hid,mul_le_mul_of_nonneg_right h₂ (sq_nonneg s),
      mul_le_mul_of_nonneg_right (show (p-5*(d+1))*(p^9-1)+1 ≤ P^5 by omega)
        (sq_nonneg s),hl]
  · have h₁ : P*(d*r)-d*J ≤ (d*r)^2 := by
      linarith only [mul_le_mul_of_nonneg_right (show P ≤ d*r by omega) (mul_pos hd0 hr0).le,
        mul_pos hd0 hj]
    have h₂ : (P+d)*(d*r)^2*(P*(d*r)-d*J) ≤ (P+d+g)*(P+d+g)^2*(P+d+g)^2 := by
      have h₃ : 0 < P*(d*r)-d*J := by
        rw [hd']
        linarith only [mul_lt_mul_of_pos_left hjp hd0,mul_pos hP hg0,sq_nonneg P]
      rw [hd'] at h₁ h₃ ⊢
      gcongr; omega
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^9-1 by omega)
    linarith only [hid,mul_le_mul_of_nonneg_right h₂ (sq_nonneg s),
      mul_lt_mul_of_pos_right hhi (sq_pos_of_pos hs0),
      show 0 < d^3*g*(s-1)*p*(p-1) by
        exact mul_pos (mul_pos (mul_pos (by positivity) (by omega)) hp0) (by omega)]

-- A parity contradiction gives s < pr, hence p⁵ < r⁴.

lemma geo_eight {p A : ℤ} (hp : 1 < p) (ha : (p - 1) * A + 1 = p * p ^ 8) :
    A = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 := by
  apply mul_left_cancel₀ (show p - 1 ≠ 0 by omega)
  linear_combination ha

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma mod_three_411 : ∀ p r s q : ZMod 3,
    p ≠ 0 → r ≠ 0 → s ≠ 0 → q ≠ 0 →
    let A := 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8
    let B := 1 + r + r ^ 2
    let C := 1 + s + s ^ 2
    (q + 1) * p ^ 8 * r ^ 2 * s ^ 2 = q * A * B * C + 1 →
    let d := p - q - 1
    let H := q * B * p * s - (q + 1) * r ^ 2 * (p - 1) * (s - 1)
    let L := (q + 1) * r ^ 2 * s ^ 2
    let D := L - p * (L - q * B * C)
    d ≠ 1 ∧ H = 2 ∧ (d = 0 → D = 0) := by
  intro p r s q hp hr hs hq A B C he d H L D
  have h1 : ∀ t : ZMod 3, t ≠ 0 →
      let a := 1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6 + t ^ 7 + t ^ 8
      (a = 1 → t = 2) ∧ t ^ 8 = 1 := by decide
  have h2 : ∀ t : ZMod 3, t ≠ 0 →
      let a := 1 + t + t ^ 2
      (a = 0 ∨ (a = 1 ∧ t = 2)) ∧ t ^ 2 = 1 := by decide
  rw [(h1 p hp).2,(h2 r hr).2,(h2 s hs).2] at he
  have he' : A * B * C = 1 := by
    apply mul_left_cancel₀ hq
    linear_combination -he
  have hne : B ≠ 0 := by intro hz; rw [hz,mul_zero,zero_mul] at he'; exact zero_ne_one he'
  have hne' : C ≠ 0 := by intro hz; rw [hz,mul_zero] at he'; exact zero_ne_one he'
  obtain ⟨hb,hr'⟩ := (h2 r hr).1.resolve_left hne
  obtain ⟨hc,hs'⟩ := (h2 s hs).1.resolve_left hne'
  change B = 1 at hb
  change C = 1 at hc
  rw [hb,hc,mul_one,mul_one] at he'
  have hp' := (h1 p hp).1 he'
  dsimp only [D,H,L,d]
  rw [hp',hr',hs',hb,hc]
  exact (show ∀ k : ZMod 3, k ≠ 0 →
      (2 - k - 1 ≠ 1 ∧
       k * 1 * 2 * 2 - (k + 1) * 2 ^ 2 * (2 - 1) * (2 - 1) = 2 ∧
       (2 - k - 1 = 0 → (k + 1) * 2 ^ 2 * 2 ^ 2 -
         2 * ((k + 1) * 2 ^ 2 * 2 ^ 2 - k * 1 * 1) = 0)) by decide) q hq

set_option maxHeartbeats 900000 in
lemma fourth_residues {p q r s d H D A B C : ℤ}
    (hp : 1 < p) (hr : p < r) (hs : r < s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3r : ¬ (3 : ℤ) ∣ r)
    (h3s : ¬ (3 : ℤ) ∣ s) (h3q : ¬ (3 : ℤ) ∣ q)
    (hd : 0 < d) (hh : 0 < H) (hD : 0 < D)
    (hod : Odd d) (hoh : Odd H)
    (ha : (p - 1) * A + 1 = p * p ^ 8)
    (hb : (r - 1) * B + 1 = r * r ^ 2)
    (hc : (s - 1) * C + 1 = s * s ^ 2)
    (he : (q + 1) * p ^ 8 * r ^ 2 * s ^ 2 = q * A * B * C + 1)
    (hd' : d = p - q - 1)
    (hh' : H = q * B * p * s - (q + 1) * r ^ 2 * (p - 1) * (s - 1))
    (hD' : D = (q + 1) * r ^ 2 * s ^ 2 - p * ((q + 1) * r ^ 2 * s ^ 2 - q * B * C)) :
    3 ≤ d ∧ 5 ≤ H ∧ 0 < D := by
  have nz : ∀ t : ℤ, ¬ (3 : ℤ) ∣ t → (t : ZMod 3) ≠ 0 := by
    intro t ht
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ht
  have hz := mod_three_411 p r s q (nz p h3p) (nz r h3r) (nz s h3s) (nz q h3q)
  have he' := congrArg (fun t : ℤ => (t : ZMod 3)) he
  have hA := geo_eight hp ha
  have hB := geo_two (by omega) hb
  have hC := geo_two (by omega) hc
  rw [hA,hB,hC] at he'
  push_cast at he'
  have hdata : (d : ZMod 3) ≠ 1 ∧ (H : ZMod 3) = 2 ∧ ((d : ZMod 3) = 0 → (D : ZMod 3) = 0) := by
    rw [hd',hh',hD',hB,hC]
    push_cast
    exact hz he'
  obtain ⟨hd3,hh3,_⟩ := hdata
  have hd1 : d ≠ 1 := by intro h; rw [h] at hd3; norm_num at hd3
  have hd2 : 3 ≤ d := by obtain ⟨k,hk⟩ := hod; omega
  have hH5 : 5 ≤ H := by
    have hH2 : H % 3 = 2 := by
      have h := (ZMod.intCast_eq_intCast_iff' H 2 3).mp (by simpa)
      norm_num at h
      exact h
    obtain ⟨k,hk⟩ := hoh
    omega
  exact ⟨hd2,hH5,hD⟩

set_option maxHeartbeats 2400000 in
lemma fourth_spacing {p q r s A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q)
    (h3r : ¬ (3 : ℤ) ∣ r) (h3s : ¬ (3 : ℤ) ∣ s)
    (ha : (p - 1) * A + 1 = p * p ^ 8)
    (hb : (r - 1) * B + 1 = r * r ^ 2)
    (hc : (s - 1) * C + 1 = s * s ^ 2)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * p ^ 8 * r ^ 2 * s ^ 2 = q * A * B * C + 1)
    (hpos : 0 < (p - q - 1) * r - (q + 1) * (p - 1)) : s < p*r ∧ p^5 < r^4 := by
  let d := p - q - 1
  let g := d * r - (q + 1) * (p - 1)
  let J := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  let H := q * B * p * s - (q + 1) * r ^ 2 * (p - 1) * (s - 1)
  let L := (q + 1) * r ^ 2 * s ^ 2
  let D := L - p * (L - q * B * C)
  have hp15 : 15 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hd : 0 < d := by dsimp only [d]; omega
  have hg0 : 0 < g := hpos
  have hj : 0 < J := sub_pos.mpr hg
  have hj' : J = p * q * r - g * (s - 1) := by dsimp only [J,g,d]; ring
  have hgs : g * s < p ^ 2 * r := by
    have h1 : J = (q+1)*(p-1)*(r-1)-g*s := by dsimp only [J,g,d]; ring
    have h2 : (q+1)*(p-1)*(r-1) ≤ p*p*r := by gcongr <;> omega
    linarith only [h1,h2,hj]
  have hx2 : p ^ 2 ≤ p ^ 8 := pow_le_pow_right₀ hp1.le (by decide)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx2 ha
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 le_rfl hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 le_rfl hc
  have hk := mul_pos hq0 ((hr0.trans_le hry).trans hyb)
  have hK := mul_pos hk ((hs0.trans_le hsz).trans hzc)
  have he' : L * p ^ 8 = q * B * C * A + 1 := by dsimp only [L]; linarith only [he]
  have hD : 0 < D := pos_component (level_ne hoq hop _ _) hxa (hp0.trans_le hpx) hK ha he'
  have hAD : D * A = (q + 1) * r ^ 2 * s ^ 2 - p := by
    have := (component_id ha he').1
    change L = D * A + p at this
    change D * A = L - p
    omega
  have hD7 : D * p ^ 7 < r ^ 2 * s ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [hAD,mul_lt_mul_of_pos_left hxa hD,hp0,
      mul_le_mul_of_nonneg_right hp.le (show 0 ≤ r ^ 2 * s ^ 2 by positivity)]
  suffices hsp : s < p*r by
    refine ⟨hsp,?_⟩
    have h₁ : r^2*s^2 ≤ r^2*(p*r)^2 := by gcongr
    apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
    linarith only [hD7,h₁,mul_le_mul_of_nonneg_right (show 1 ≤ D by omega)
      (show 0 ≤ p^7 by positivity)]
  by_contra! hsp
  obtain ⟨hJ,hH,_⟩ := second_residual hp1 hr hs hk hpx hsz ha hb hc he
  change 0 < H at hH
  change J * r ^ 2 = p * q * s + (r - 1) * H at hJ
  have heH : H * s ^ 2 = p * q * B + (s - 1) * D := by
    dsimp only [H,D,L]
    linear_combination -q * B * p * hc
  have hod : Odd d := by
    convert odd_sub_even hop hoq.add_one using 1
    dsimp only [d]; ring
  have hB := geo_two hr1 hb
  have hob : Odd B := hB.symm ▸ ((odd_one.add_odd hor).add_odd hor.pow)
  have hoh : Odd H := odd_sub_even (((hoq.mul hob).mul hop).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  obtain ⟨hd3,hh5,_⟩ := fourth_residues hp1 hr hs h3p h3r h3s h3q hd hH hD hod hoh
    ha hb hc he rfl rfl rfl
  have hdr : d*r = p*q+d+g := by dsimp only [g,d]; ring
  obtain ⟨ht,hu,hP,h40⟩ := fourth_large_window hp15 hq0 hd3 rfl hr hsp hg0 hD hh5 hdr hgs hB heH hD7
  have hK0 := edge_relation (mul_pos hp0 hq0) hg0 hdr hj' hJ
  obtain ⟨hg3,_,hkj,hkp,hl⟩ := vanishing_edge hp0 hP hd3 hg0 hH ht hu rfl hK0
  have h40' := h40 hg3
  have hgq : 2*g < p*q := by nlinarith only [hg0,h40',hd3,hP,sq_nonneg (p-1)]
  obtain ⟨hb₁,hb₂⟩ := fourth_square_window (mul_pos hp0 hq0) hd3 hg3 hr0 hs0 hgq hH hj hB
    hdr hj' hkj hkp hl
  obtain ⟨hc₁,hc₂⟩ := fourth_last_size hp15 hq0 hd3 (show d = p-q-1 from rfl) hr hsp ht hg3
    h40' hdr hj hj' hkj ha hAD
  let E := d^3*g*H - d^5 - p + 5*(d+1)
  have he₁ : -1 < E := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg s)
    dsimp only [E]
    linarith only [hb₁,hc₁,congrArg (fun t => d^3*g*t) heH]
  have he₂ : E < 1 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg s)
    dsimp only [E]
    linarith only [hb₂,hc₂,congrArg (fun t => d^3*g*t) heH]
  have hog : Odd g := odd_sub_even (hod.mul hor) (hoq.add_one.mul_right _)
  have ho : Odd E := (((hod.pow.mul hog).mul hoh).sub_odd hod.pow).sub_odd hop
    |>.add_even (hod.add_one.mul_left 5)
  obtain ⟨k,hk⟩ := ho
  omega

-- For (4,1,2), d^10 H^4 D differs from p - 15d - 14 by strictly between zero and one.

lemma power_difference_bounds {p q : ℚ} (hp : 0 < p) (hq : 0 < q)
    (hle : q ≤ p) (n : ℕ) :
    (n : ℚ) * (p - q) * q ^ n ≤ p * (p ^ n - q ^ n) ∧
    p * (p ^ n - q ^ n) ≤ (n : ℚ) * (p - q) * p ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih.1 hq.le
    have h2 := mul_le_mul_of_nonneg_left ih.2 hp.le
    have h3 := mul_le_mul_of_nonneg_left
      (show q ^ (n+1) ≤ p ^ (n+1) by gcongr) (sub_nonneg.mpr hle)
    push_cast
    rw [pow_succ,pow_succ]
    rw [pow_succ,pow_succ] at h3
    constructor
    · linarith only [h1,h3]
    · linarith only [h2,mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ p * (p ^ n - q ^ n) by
          exact mul_nonneg hp.le (sub_nonneg.mpr (by gcongr)))]

lemma power_level {p q N : ℚ} (hp : 0 < p) (hq : 0 < q)
    (hle : q ≤ p) (hn : N ≤ p) :
    (14 * (p - q) + (p - N)) * q ^ 14 ≤ p ^ 15 - q ^ 14 * N ∧
    p ^ 15 - q ^ 14 * N ≤ (14 * (p - q) + (p - N)) * p ^ 14 := by
  obtain ⟨hl,hu⟩ := power_difference_bounds hp hq hle 14
  norm_num only [Nat.cast_ofNat] at hl hu
  constructor
  · linarith only [hl]
  · linarith only [hu,mul_le_mul_of_nonneg_left
      (show q ^ 14 ≤ p ^ 14 by gcongr) (sub_nonneg.mpr hn)]

set_option maxHeartbeats 800000 in
lemma short_power_window {p q d E : ℚ}
    (hp : 0 < p) (hq : 0 < q) (hd : 3 ≤ d) (hd' : d = p - q - 1)
    (hlarge : 1000 * (d + 1) ^ 2 ≤ p)
    (hl : q ^ 14 * (q + 1) < E * p ^ 14)
    (hu : E * p ^ 14 < (q + 1/25) ^ 14 * (q + 1)) :
    0 < E - p + 15 * d + 14 ∧ E - p + 15 * d + 14 < 1 := by
  let Q := q + 1/25
  let a := 14 * (p - Q) + (p - (q + 1))
  have hn : q + 1 ≤ p := by linarith
  have hq' : Q ≤ p := by dsimp only [Q]; linarith
  have hq0 : 0 < Q := by dsimp only [Q]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have ha' : a = 15 * d + 14 - 14/25 := by dsimp only [a,Q]; linarith
  have h₁ := (power_level hp hq (by linarith) hn).2
  have h₂ := (power_level hp hq0 hq' hn).1
  change a * Q ^ 14 ≤ p ^ 15 - Q ^ 14 * (q + 1) at h₂
  have h₃ := (power_difference_bounds hp hq0 hq' 14).2
  norm_num only [Nat.cast_ofNat] at h₃
  have h₄ : a * (14 * (p - Q)) ≤ 21/100 * p := by
    have h : a * (14 * (p - Q)) ≤ 15 * (d + 1) * (14 * (d + 1)) := by
      have hm : 0 ≤ p - Q := sub_nonneg.mpr hq'
      dsimp only [Q] at *
      gcongr <;> linarith
    linarith only [h,hlarge]
  have h₅ : a * p ^ 14 ≤ a * Q ^ 14 + 21/100 * p ^ 14 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left h₃ ha,
      mul_le_mul_of_nonneg_right h₄ (show 0 ≤ p ^ 14 by positivity)]
  change E * p ^ 14 < Q ^ 14 * (q + 1) at hu
  constructor
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 14 by positivity)
    linarith only [h₁,hl,congrArg (fun t => t * p ^ 14) hd']
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 14 by positivity)
    linarith only [h₂,h₅,hu,congrArg (fun t => t * p ^ 14) ha',
      show 0 < p ^ 14 by positivity]

set_option maxHeartbeats 1600000 in
lemma geometry_412 {p r s d g K : ℤ}
    (hp : 15 ≤ p) (hr : p < r) (hs : r < s)
    (hd : 3 ≤ d) (hg : 0 < g) (hdr : d * r < 2 * p ^ 2)
    (hz : d * r ≤ (p - 1) ^ 2 + g) (hgs : g * s < p ^ 2 * r)
    (h₁ : p ^ 7 < r ^ 2 * s ^ 4) (h₂ : s ^ 4 < p ^ 9 * r ^ 2)
    (h₃ : p ^ 8 < 2 * p * r ^ 2 * s ∨ s ^ 4 < 2 * p * r ^ 2 * p)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * r ^ 2)
    (h : p ^ 8 * s ^ 4 < K * (p * p ^ 8 + s * s ^ 4)) :
    r < p ^ 2 ∧ p ^ 3 < s ∧ d ^ 10 < p ∧ d ^ 3 * g < p := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hd0 : 0 < d := by omega
  have hr2 : r < p ^ 2 := by
    linarith only [hdr,mul_le_mul_of_nonneg_right hd hr0.le,hr0]
  have hs' : p ^ 3 < 2 * s := by
    rcases h₃ with hu | hu
    · apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 5 by positivity)
      have hv : r ^ 2 ≤ (p ^ 2) ^ 2 := by gcongr
      linarith only [hu,mul_le_mul_of_nonneg_right hv (show 0 ≤ 2 * p * s by positivity)]
    · have hr' : r ^ 2 < 2 * p ^ 2 := by
        apply lt_of_mul_lt_mul_right _ (show 0 ≤ r ^ 2 by positivity)
        have h4 : r ^ 4 ≤ s ^ 4 := by gcongr
        linarith only [hu,h4]
      have hl : (r ^ 2) ^ 2 ≤ (2 * p ^ 2) ^ 2 := by gcongr
      linarith only [h₁,mul_lt_mul_of_pos_left hu (show 0 < r ^ 2 by positivity),
        mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * p ^ 2 by positivity),
        mul_le_mul_of_nonneg_right hp (show 0 ≤ p ^ 6 by positivity),show 0 < p ^ 6 by positivity]
  have hz' : p ^ 2 * r ^ 2 * p ≤ s ^ 4 := by
    have hv : p ^ 2 * r ^ 2 * p ≤ p ^ 2 * (p ^ 2) ^ 2 * p := by gcongr
    have hl : (p ^ 3) ^ 4 ≤ (2 * s) ^ 4 := by gcongr
    have hp5 : (15:ℤ) ^ 5 ≤ p ^ 5 := by gcongr
    linarith only [hv,hl,mul_le_mul_of_nonneg_right hp5 (show 0 ≤ p ^ 7 by positivity),
      show 0 < p ^ 7 by positivity]
  have h7 : p ^ 7 < r ^ 2 * s := by
    have ht := rescale_pair (by omega) hp0 hs0 (by positivity) (by positivity)
      (by positivity) hk hk' h hz'
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [ht]
  have hs3 : p ^ 3 < s := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 4 by positivity)
    linarith only [h7,mul_le_mul_of_nonneg_right (show r ^ 2 ≤ (p ^ 2) ^ 2 by gcongr) hs0.le]
  have hgp : g * p ^ 5 < r ^ 3 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 2 by positivity)
    linarith only [mul_lt_mul_of_pos_left h7 hg,
      mul_lt_mul_of_pos_left hgs (show 0 < r ^ 2 by positivity)]
  have hgp' : g < p := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 5 by positivity)
    linarith only [hgp,show r ^ 3 ≤ (p ^ 2) ^ 3 by gcongr]
  have hdp : d * r < p ^ 2 := by linarith only [hz,hgp',hp]
  refine ⟨hr2,hs3,?_,?_⟩
  · have h19 : p ^ 19 < r ^ 10 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 9 by positivity)
      have ht : (p ^ 7) ^ 4 < (r ^ 2 * s) ^ 4 := by gcongr
      linarith only [ht,mul_lt_mul_of_pos_left h₂ (show 0 < r ^ 8 by positivity)]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 19 by positivity)
    linarith only [mul_lt_mul_of_pos_left h19 (show 0 < d ^ 10 by positivity),
      show (d * r) ^ 10 ≤ (p ^ 2) ^ 10 by gcongr]
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 5 by positivity)
    linarith only [mul_lt_mul_of_pos_left hgp (show 0 < d ^ 3 by positivity),
      show (d * r) ^ 3 ≤ (p ^ 2) ^ 3 by gcongr]

set_option maxHeartbeats 850000 in
lemma final_window {p q d r g E : ℤ}
    (hp : 15 ≤ p) (hq : 13 ≤ q) (hd : 3 ≤ d) (hg : 0 < g)
    (hdp : d = p - q - 1) (hgr : d * r = p * q + d + g)
    (hlarge : d ^ 10 < p) (hgp : d ^ 3 * g < p)
    (hl : q ^ 14 * (q + 1) < E * p ^ 14)
    (hu : E * p ^ 24 < q ^ 4 * (q + 1) * (d * (r + 1)) ^ 10) : False := by
  have hd0 : 0 < d := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have h₉ : (3:ℤ) ^ 9 ≤ d ^ 9 := by gcongr
  have h₈ : (3:ℤ) ^ 8 ≤ d ^ 8 := by gcongr
  have h₃ : (3:ℤ) ^ 3 ≤ d ^ 3 := by gcongr
  have hs : 25 * (2 * d + g) < p := by
    linarith only [hgp,hlarge,mul_le_mul_of_nonneg_right h₉ hd0.le,
      mul_le_mul_of_nonneg_right h₃ hg.le,hd0]
  have hlarge' : 1000 * (d + 1) ^ 2 ≤ p := by
    have h2 : (d + 1) ^ 2 ≤ 2 * d ^ 2 := by nlinarith only [hd]
    linarith only [h2,hlarge,mul_le_mul_of_nonneg_right h₈ (sq_nonneg d),sq_nonneg d]
  have hrat : (E : ℚ) * p ^ 14 < ((q : ℚ) + 1/25) ^ 14 * (q + 1) := by
    have hu' : (E:ℚ) * p ^ 24 < (q:ℚ) ^ 4 * (q + 1) * (d * (r + 1) : ℚ) ^ 10 := by
      exact_mod_cast hu
    have hh : 25 * (d * ((r:ℚ) + 1)) < (p:ℚ) * (25 * q + 1) := by
      have hi : 25 * (d * (r + 1)) < p * (25 * q + 1) := by linarith only [hs,hgr]
      exact_mod_cast hi
    have hx : (d:ℚ) * (r + 1) ≤ (p:ℚ) * (q + 1/25) := by linarith only [hh]
    have hd1 : 0 < (d:ℚ) * (r + 1) := by
      have hi : 0 < d * (r + 1) := by
        linarith only [hgr,hg,hd0,mul_pos hp0 hq0]
      exact_mod_cast hi
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (p : ℚ) ^ 10 by positivity)
    calc
      (E:ℚ) * p ^ 14 * p ^ 10 = (E:ℚ) * p ^ 24 := by ring
      _ < (q:ℚ) ^ 4 * (q + 1) * (d * (r + 1) : ℚ) ^ 10 := hu'
      _ ≤ ((q:ℚ) + 1/25) ^ 4 * (q + 1) * (p * (q + 1/25) : ℚ) ^ 10 := by
        gcongr; linarith
      _ = _ := by ring
  have h := short_power_window (p := p) (q := q) (d := d) (E := E)
    (by exact_mod_cast hp0) (by exact_mod_cast hq0) (by exact_mod_cast hd)
    (by exact_mod_cast hdp) (by exact_mod_cast hlarge') (by exact_mod_cast hl) hrat
  have h' : 0 < E - p + 15 * d + 14 ∧ E - p + 15 * d + 14 < 1 := by exact_mod_cast h
  omega

lemma odd_gap_four {p q r s d A B C : ℤ}
    (hp : 1 < p)
    (h3p : ¬ (3:ℤ) ∣ p) (h3q : ¬ (3:ℤ) ∣ q) (h3r : ¬ (3:ℤ) ∣ r)
    (h3s : ¬ (3:ℤ) ∣ s) (hod : Odd d) (hd : 0 < d) (hd' : d = p - q - 1)
    (ha : (p - 1) * A + 1 = p * p ^ 8)
    (he : (q + 1) * p ^ 8 * r ^ 2 * s ^ 4 = q * A * B * C + 1) :
    3 ≤ d := by
  have hA : A = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 := by
    apply mul_left_cancel₀ (show p - 1 ≠ 0 by omega)
    linear_combination ha
  have nz : ∀ t : ℤ, ¬ (3 : ℤ) ∣ t → (t : ZMod 3) ≠ 0 := by
    intro t ht
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ht
  by_contra! h
  have h1 : d = 1 := by obtain ⟨k,hk⟩ := hod; omega
  have h2 : p = q + 2 := by omega
  have hu : (p : ZMod 3) = 1 ∧ (q : ZMod 3) = 2 :=
    (show ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x = y + 2 → x = 1 ∧ y = 2 by decide)
      p q (nz p h3p) (nz q h3q) (by rw [h2];push_cast; rfl)
  have hsq : ∀ t : ZMod 3, t ≠ 0 → t ^ 2 = 1 ∧ t ^ 4 = 1 := by decide
  have he' := congrArg (fun t : ℤ => (t : ZMod 3)) he
  rw [hA] at he'
  push_cast at he'
  rw [hu.1,hu.2,(hsq r (nz r h3r)).1,(hsq s (nz s h3s)).2] at he'
  have hs0 : (1 + (1:ZMod 3) + 1 ^ 2 + 1 ^ 3 + 1 ^ 4 + 1 ^ 5 + 1 ^ 6 + 1 ^ 7 + 1 ^ 8) = 0 :=
    by decide
  rw [hs0,mul_zero,zero_mul,zero_mul] at he'
  exact (by decide : (2 + 1 : ZMod 3) * 1 ^ 8 * 1 * 1 ≠ 0 + 1) he'

set_option maxHeartbeats 1500000 in
lemma product_412 {p q r s d H D B C : ℤ}
    (hp : 15 ≤ p) (hq : 13 ≤ q) (hq' : q + 1 < p) (hr : p < r) (hs : r < s)
    (hd : 3 ≤ d) (hh : 0 < H) (hD : 0 < D)
    (hr2 : r < p ^ 2) (hs3 : p ^ 3 < s) (hss : s < p ^ 2 * r)
    (hb : B = 1 + r + r ^ 2)
    (hc : (s - 1) * C + 1 = s * s ^ 4)
    (he : H * p ^ 8 = q * B * s + (p - 1) * D)
    (hDC : D * C = (q + 1) * p ^ 8 * r ^ 2 - s)
    (hz : p * q < d * r) :
    let E := d ^ 10 * H ^ 4 * D
    q ^ 14 * (q + 1) < E * p ^ 14 ∧
      E * p ^ 24 < q ^ 4 * (q + 1) * (d * (r + 1)) ^ 10 := by
  intro E
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hd0 : 0 < d := by omega
  have hs1 : 1 < s := by omega
  have hp1 : 1 < p := by omega
  have h4 : p ^ 4 ≤ p ^ 8 := pow_le_pow_right₀ hp1.le (by decide)
  let W := (q + 1) * p ^ 8
  have hw : 0 < W := by dsimp only [W]; positivity
  have hs2 : s ^ 2 < W * r ^ 2 := by
    calc
      s ^ 2 < (p ^ 2 * r) ^ 2 := by gcongr
      _ = p ^ 4 * r ^ 2 := by ring
      _ ≤ W * r ^ 2 := mul_le_mul_of_nonneg_right (h4.trans
        (le_mul_of_one_le_left (by positivity) (show 1 ≤ q+1 by omega))) (sq_nonneg _)
  have hd1 : D * s ^ 4 < W * r ^ 2 := by
    obtain ⟨_,hzc,_,_⟩ := basic_size hs1 (pow_le_pow_right₀ hs1.le (by decide : 2 ≤ 4)) hc
    dsimp only [W]
    linarith only [hDC,hs0,mul_lt_mul_of_pos_left hzc hD]
  have hd2 : W * (r - 1) ^ 2 < D * s ^ 4 := by
    have ht : (s - 2) * (W * r ^ 2) < s * (D * s ^ 4) := by
      have hz' : s * (D * s ^ 4) = (s - 1) * (W * r ^ 2 - s) + D := by
        dsimp only [W]
        linear_combination -D * hc + (s - 1) * hDC
      linarith only [hz',hs2,hD,hs0]
    have hsr : 2 * r < s := by
      have h' : 2 * p ^ 2 ≤ p ^ 3 := by
        linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg p),sq_nonneg p]
      omega
    have hl : s * (r - 1) ^ 2 ≤ (s - 2) * r ^ 2 := by
      linarith only [mul_nonneg (show 0 ≤ s - 2 * r by omega)
        (show 0 ≤ 2 * r - 1 by omega),mul_nonneg hr0.le (show 0 ≤ r - 1 by omega)]
    apply lt_of_mul_lt_mul_left _ hs0.le
    linarith only [ht,mul_le_mul_of_nonneg_left hl hw.le]
  have hd3 : D < p := by
    have hr4 : r ^ 2 ≤ (p ^ 2) ^ 2 := by gcongr
    have hv : W * r ^ 2 ≤ p * p ^ 8 * (p ^ 2) ^ 2 := by dsimp only [W]; gcongr
    have hw' : (p ^ 3) ^ 4 ≤ s ^ 4 := by gcongr
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ s ^ 4 by positivity)
    linarith only [hd1,hv,mul_le_mul_of_nonneg_left hw' hp0.le]
  have hh1 : q * (r ^ 2 + r) * s < H * p ^ 8 := by
    rw [hb] at he
    linarith only [he,mul_pos (show 0 < p-1 by omega) hD,mul_pos hq0 hs0]
  have hh2 : H * p ^ 8 < q * (r + 1) ^ 2 * s := by
    have h₁ : (p - 1) * D < p * p := by gcongr; omega
    have h₂ : p * p ≤ q * r * s := by
      calc
        p * p ≤ r * s := by gcongr; omega
        _ ≤ q * (r * s) := le_mul_of_one_le_left (by positivity) hq0
        _ = _ := by ring
    rw [hb] at he
    linarith only [he,h₁,h₂,mul_pos hq0 hs0]
  have hmid : r ^ 10 ≤ (r ^ 2 + r) ^ 4 * (r - 1) ^ 2 := by
    have h₁ : r ^ 5 ≤ (r ^ 2 + r) ^ 2 * (r - 1) := by
      have h' : r + 1 ≤ r ^ 2 := by nlinarith only [hr,hp]
      linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg r)]
    have h₂ : (r ^ 5) ^ 2 ≤ ((r ^ 2 + r) ^ 2 * (r - 1)) ^ 2 := by gcongr
    linarith only [h₂]
  constructor
  · have hb' : (q * (r ^ 2 + r) * s) ^ 4 * (W * (r - 1) ^ 2) <
        (H * p ^ 8) ^ 4 * (D * s ^ 4) := by gcongr
    have hz' : (p * q) ^ 10 ≤ (d * r) ^ 10 := by gcongr
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 18 * s ^ 4 by positivity)
    dsimp only [E,W] at *
    linarith only [mul_lt_mul_of_pos_left hb' (show 0 < d ^ 10 by positivity),
      mul_le_mul_of_nonneg_right hmid (show 0 ≤ d ^ 10 * q ^ 4 * s ^ 4 *
        ((q+1) * p ^ 8) by positivity),
      mul_le_mul_of_nonneg_right hz' (show 0 ≤ q ^ 4 * s ^ 4 * ((q+1) * p ^ 8) by positivity)]
  · have hD' : D * s ^ 4 < W * (r + 1) ^ 2 := hd1.trans_le (by gcongr; omega)
    have hb' : (H * p ^ 8) ^ 4 * (D * s ^ 4) <
        (q * (r + 1) ^ 2 * s) ^ 4 * (W * (r + 1) ^ 2) := by gcongr
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 8 * s ^ 4 by positivity)
    dsimp only [E,W] at *
    linarith only [mul_lt_mul_of_pos_left hb' (show 0 < d ^ 10 by positivity)]

set_option maxHeartbeats 1800000 in
lemma no_four_one_two {p q r s A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hos : Odd s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q)
    (h3r : ¬ (3 : ℤ) ∣ r) (h3s : ¬ (3 : ℤ) ∣ s)
    (ha : (p - 1) * A + 1 = p * p ^ 8)
    (hb : (r - 1) * B + 1 = r * r ^ 2)
    (hc : (s - 1) * C + 1 = s * s ^ 4)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * p ^ 8 * r ^ 2 * s ^ 4 = q * A * B * C + 1)
    (hpos : 0 < (p - q - 1) * r - (q + 1) * (p - 1))
    (hss : s < p ^ 2 * r) : False := by
  let d := p - q - 1
  let g := d * r - (q + 1) * (p - 1)
  let H := q * B * p * s - (q + 1) * r ^ 2 * (p - 1) * (s - 1)
  let L := (q + 1) * p ^ 8 * r ^ 2
  let D := L - s * (L - q * A * B)
  have hp15 : 15 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hd : 0 < d := by dsimp only [d]; omega
  have hg0 : 0 < g := hpos
  have hgr : d * r = p * q + d + g := by dsimp only [g,d]; ring
  have hdr : d * r < 2 * p ^ 2 := by
    have hw := (global_integers (by omega) hp hr hs hg).2
    dsimp only [d]
    apply hw.trans_le
    rw [sq]
    calc
      _ ≤ 2 * p * p := by gcongr; omega
      _ = _ := by ring
  have hgs : g * s < p ^ 2 * r := by
    have h₂ : (q+1)*(p-1)*(r-1) ≤ p*p*r := by gcongr <;> omega
    dsimp only [g,d]
    linarith only [h₂,hg]
  have hz : d * r ≤ (p - 1) ^ 2 + g := by
    have hu : (q+1)*(p-1) ≤ (p-1)^2 := by rw [sq];gcongr;omega
    dsimp only [g]; linarith only [hu]
  have hod : Odd d := by
    convert odd_sub_even hop hoq.add_one using 1
    dsimp only [d]; ring
  have hd3 := odd_gap_four hp1 h3p h3q h3r h3s hod hd rfl ha he
  have hx2 : p ^ 2 ≤ p ^ 8 := pow_le_pow_right₀ hp1.le (by decide)
  have hz2 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1.le (by decide)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx2 ha
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 le_rfl hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 hz2 hc
  have hk := mul_pos hq0 ((hr0.trans_le hry).trans hyb)
  have hK := mul_pos hk ((hs0.trans_le hsz).trans hzc)
  have hK' := mul_pos (mul_pos hq0 ((hp0.trans_le hpx).trans hxa)) ((hr0.trans_le hry).trans hyb)
  have hD : 0 < D := pos_component (level_ne hoq hos _ _) hzc (hs0.trans_le hsz) hK' hc he
  have hDC : D * C = (q + 1) * p ^ 8 * r ^ 2 - s := by
    have := (component_id hc he).1
    change L = D * C + s at this
    change D * C = L - s
    omega
  have hX : p ^ 8 < (q + 1) * r ^ 2 * s ^ 4 := last_small hp0
    (level_ne hoq hop _ _) hxa (hp0.trans_le hpx) hK ha (by linarith only [he])
  have h₁ : p ^ 7 < r ^ 2 * s ^ 4 := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [hX,mul_le_mul_of_nonneg_right hp.le (show 0 ≤ r ^ 2 * s ^ 4 by positivity)]
  have h₂ : s ^ 4 < p ^ 9 * r ^ 2 := by
    have hh := last_small hs0 (level_ne hoq hos _ _) hzc (hs0.trans_le hsz) hK' hc he
    linarith only [hh,mul_le_mul_of_nonneg_right hp.le (show 0 ≤ p ^ 8 * r ^ 2 by positivity)]
  have he' : (q + 1) * r ^ 2 * p ^ 8 * s ^ 4 = q * B * A * C + 1 := by
    linarith only [he]
  have h₃ := second_small' (hp.trans hr) hq0 hp1 hs1 le_rfl hpx hsz hb ha hc he' hp.le
  have hk' : q * B ≤ (p - 1) * r ^ 2 :=
    (level_factor hq0 (hp.trans hr) le_rfl hb).le.trans
      (mul_le_mul_of_nonneg_right (by omega) (by positivity))
  have h := pair_residual hp1 hs1 hk hpx hsz ha hc he'
  obtain ⟨hr2,hs3,hlarge,hgp⟩ := geometry_412 hp15 hr hs hd3 hg0 hdr hz hgs h₁ h₂ h₃ hk hk' h
  have hH : 0 < H := (second_residual hp1 hr hs hk hpx hsz ha hb hc he).2.1
  have hB : B = 1 + r + r ^ 2 := by
    apply mul_left_cancel₀ (show r - 1 ≠ 0 by omega)
    linear_combination hb
  have heH : H * p ^ 8 = q * B * s + (p - 1) * D := by
    dsimp only [H,D,L]
    linear_combination -q * B * s * ha
  obtain ⟨hl,hu⟩ := product_412 hp15 hq hp hr hs hd3 hH hD hr2 hs3 hss hB hc heH hDC
    (show p * q < d * r by omega)
  exact final_window hp15 hq hd3 hg0 rfl hgr hlarge hgp hl hu

-- For (5,2,1), s > r^2. The positive even gap then controls g.

lemma reverse_weight {p r s q X Y Z : ℤ}
    (hq : 5 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : p < s)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hsx : p ^ 2 * r * s ≤ X) (hsz : p ^ 3 * r ≤ Z)
    (hlt : X * Y * Z < q * (p * r * X * Y + p * s * X * Z + r * s * Y * Z)) :
    Y < p ^ 2 * s := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  by_contra! h
  have h₁ : p * q * r * s ≤ X := by
    apply le_trans _ hsx
    rw [sq]
    gcongr; omega
  have h₂ : p * q * p * s ≤ (p - 2) * Y := by
    calc
      p * q * p * s = q * (p ^ 2 * s) := by ring
      _ ≤ (p - 2) * Y := by gcongr <;> omega
  have h₃ : p * q * p * r ≤ Z := by
    calc
      p * q * p * r ≤ p * p * p * r := by gcongr; omega
      _ = p ^ 3 * r := by ring
      _ ≤ _ := hsz
  linarith only [mul_lt_mul_of_pos_left hlt hp0,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ Y * Z by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ X * Z by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ X * Y by positivity)]

set_option maxHeartbeats 1200000 in
lemma square_space {p q r s K : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hr2 : r < 2 * p ^ 2) (hrs : r * s < p ^ 6)
    (hk : 0 < K) (hk' : K ≤ (p - 1) * s ^ 2)
    (h : r ^ 4 * p ^ 10 < K * (r * r ^ 4 + p * p ^ 10))
    (hl : p ^ 9 < r ^ 4 * s ^ 2)
    (hw : p ^ 10 * r ^ 4 * s ^ 2 <
      q * (p * r * p ^ 10 * r ^ 4 + p * s * p ^ 10 * s ^ 2 + r * s * r ^ 4 * s ^ 2)) :
    r ^ 2 < s := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hq0 : 0 < q := by omega
  have hp15 : 15 ≤ p := by omega
  have hx : p ^ 2 * r * s ≤ p ^ 10 := by
    calc
      p ^ 2 * r * s = p ^ 2 * (r * s) := by ring
      _ ≤ p ^ 2 * p ^ 6 := by gcongr
      _ = p ^ 8 := by ring
      _ ≤ p ^ 10 := pow_le_pow_right₀ (by omega) (by decide)
  by_contra! hsr
  have hu : s ^ 2 < p ^ 3 * r := by
    by_contra! hnot
    have hy := extra_weight (by omega) hp hr hs (by positivity) (by positivity) (by positivity)
      hx hnot hw
    have he : p ^ 2 * s ≤ r ^ 2 * r ^ 2 := by gcongr
    linarith only [he,hy]
  have h6 : p ^ 6 < r ^ 5 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 3 by positivity)
    linarith only [hl,mul_lt_mul_of_pos_left hu (show 0 < r ^ 4 by positivity)]
  have hrr : 8 * p ^ 2 ≤ 3 * r ^ 2 := by
    by_contra! hn
    have h1 : (3 * r ^ 2) ^ 5 ≤ (8 * p ^ 2) ^ 5 := by gcongr
    have h2 : (p ^ 6) ^ 2 ≤ (r ^ 5) ^ 2 := by gcongr
    have h3 : 15 ^ 2 ≤ p ^ 2 := by gcongr
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (show 0 ≤ p ^ 10 by positivity),
      show 0 < p ^ 10 by positivity]
  have hz : s ^ 2 < 2 * p ^ 2 * r := by
    by_contra! hn
    have h1 : 8 * q * p * s ≤ 3 * r ^ 4 := by
      calc
        8 * q * p * s ≤ 8 * p * p * r ^ 2 := by gcongr; omega
        _ = 8 * p ^ 2 * r ^ 2 := by ring
        _ ≤ 3 * r ^ 2 * r ^ 2 := by gcongr
        _ = _ := by ring
    have h2 : 8 * q * r * s ≤ p ^ 10 := by
      calc
        8 * q * r * s ≤ p * p * r * s := by gcongr <;> omega
        _ ≤ p ^ 10 := by linarith only [hx]
    have h3 : 2 * q * p * r ≤ s ^ 2 := by
      calc
        2 * q * p * r ≤ 2 * p * p * r := by gcongr; omega
        _ ≤ _ := by linarith only [hn]
    linarith only [hw,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ p ^ 10 * s ^ 2 by positivity),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ r ^ 4 * s ^ 2 by positivity),
      mul_le_mul_of_nonneg_right h3 (show 0 ≤ p ^ 10 * r ^ 4 by positivity)]
  have h7 : p ^ 7 < 2 * r ^ 5 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p ^ 2 by positivity)
    linarith only [hl,mul_lt_mul_of_pos_left hz (show 0 < r ^ 4 by positivity)]
  have h4 : p ^ 4 < r ^ 3 := by
    by_contra! hn
    have h1 : (p ^ 7) ^ 3 ≤ (2 * r ^ 5) ^ 3 := by gcongr
    have h2 : (r ^ 3) ^ 5 ≤ (p ^ 4) ^ 5 := by gcongr
    linarith only [h1,h2,mul_le_mul_of_nonneg_right hp15 (show 0 ≤ p ^ 20 by positivity),
      show 0 < p ^ 20 by positivity]
  have h8 : 2 * p ^ 8 < r ^ 7 := by
    have h1 : (p ^ 4) ^ 2 ≤ (r ^ 3) ^ 2 := by gcongr
    linarith only [h1,mul_lt_mul_of_pos_right (show 2 < r by omega)
      (show 0 < r ^ 6 by positivity)]
  have hY : p ^ 3 * s ≤ r ^ 4 := by
    by_contra! hn
    have he : (r ^ 4) ^ 2 ≤ (p ^ 3 * s) ^ 2 := by gcongr
    linarith only [he,mul_lt_mul_of_pos_left hz (show 0 < p ^ 6 by positivity),
      mul_lt_mul_of_pos_right h8 hr0]
  have hz' := reverse_weight (show 5 ≤ q by omega) hp (hr.trans hs) hr
    (show 0 < p ^ 10 by positivity) (show 0 < s ^ 2 by positivity) (show 0 < r ^ 4 by positivity)
    (by linarith only [hx]) hY (by linarith only [hw])
  have hX : p ^ 2 * s ^ 2 * r ≤ p ^ 10 := by
    calc
      p ^ 2 * s ^ 2 * r ≤ p ^ 2 * (p ^ 2 * r) * r := by gcongr
      _ ≤ p ^ 2 * (p ^ 2 * (2 * p ^ 2)) * (2 * p ^ 2) := by gcongr
      _ = 4 * p ^ 8 := by ring
      _ ≤ p ^ 10 := by
        have h2 : 2 ^ 2 ≤ p ^ 2 := by gcongr; omega
        linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ p ^ 8 by positivity)]
  have he := rescale_pair hp1 hr0 hp0 (by positivity) (by positivity) (by positivity) hk hk' h hX
  linarith only [he,mul_lt_mul_of_pos_left hz' (show 0 < p ^ 2 by positivity),
    mul_lt_mul_of_pos_right h4 hr0]

lemma strictly_larger_gap {d g J P H r s p : ℤ}
    (hd : 0 < d) (hg : 0 < g) (hj : 0 < J) (hp : 0 < P) (hr : 15 ≤ r)
    (hod : Odd d) (hog : Odd g) (hoj : Odd J) (hor : Odd r)
    (hd' : d * (r - 1) = P + g) (hj' : J = P * r - g * (s - 1))
    (he : J * r ^ 4 = P * s + (r - 1) * H) (hh : 0 < H) (hh' : H < 2 * P)
    (hdr : 2 * d + 1 < r) (hp0 : 0 < p)
    (hp2 : d * r < p ^ 2) : 3 ≤ g ∧ r ≤ g * p := by
  let m := g * J
  let L := d ^ 2 - (r + 2) * m
  have hr0 : 0 < r := by omega
  have hm0 : 0 < m := mul_pos hg hj
  have hm : m * r ^ 4 = P ^ 2 * r + P * (g - J) + (r - 1) * g * H := by
    dsimp only [m]
    linear_combination g * he + P * hj'
  have hm' : m * r ^ 3 < d ^ 2 * (r - 1) ^ 2 := by
    rw [← mul_pow,hd']
    apply lt_of_mul_lt_mul_right _ hr0.le
    linarith only [hm,mul_lt_mul_of_pos_left hh' (show 0 < (r - 1) * g by
      exact mul_pos (by omega) hg),mul_pos hp hg,mul_pos hp hj,
      mul_pos (sq_pos_of_pos hg) hr0]
  have hL : 0 < L := by
    dsimp only [L]
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (r-1)^2 by positivity)
    linarith only [hm',mul_pos hm0 (show 0 < 3 * r - 2 by omega)]
  have heven : Even L := hod.pow.sub_odd ((hor.add_even (show Even (2 : ℤ) from ⟨1,rfl⟩)).mul
    (hog.mul hoj))
  have htwo : 2 ≤ L := by obtain ⟨k,hk⟩ := heven; omega
  have hmr : m * r < d ^ 2 := by dsimp only [L] at hL; linarith only [hL,hm0]
  have hpr : P < r ^ 2 := by
    nlinarith only [hd',hg,hd,mul_pos (show 0 < r - d by omega) hr0]
  have hjm : J ≤ m := by dsimp only [m]; exact le_mul_of_one_le_left hj.le hg
  have hpm : P ^ 2 - m * r ^ 3 < r * m := by
    apply lt_of_mul_lt_mul_right _ hr0.le
    have hu := mul_le_mul_of_nonneg_left hjm hp.le
    linarith only [hm,hu,mul_lt_mul_of_pos_right hpr hm0,mul_pos hp hg,
      mul_pos (mul_pos (show 0 < r-1 by omega) hg) hh]
  have hi : L * (r - 1) ^ 2 = 2 * P * g + g ^ 2 + P ^ 2 - m * r ^ 3 + (3 * r - 2) * m := by
    dsimp only [L]
    linear_combination (d * (r - 1) + (P + g)) * hd'
  have hd2 : (2 * d)^2 < (r - 1)^2 := by gcongr; omega
  have hu : (r - 1)^2 < 2 * P * g + g ^ 2 := by
    linarith only [hi,hd2,hpm,hmr,hm0,
      mul_le_mul_of_nonneg_right htwo (sq_nonneg (r - 1))]
  have h3 : 3 ≤ g := by
    by_contra! hn
    have he : g = 1 := by obtain ⟨k,hk⟩ := hog; omega
    rw [he] at hu hd'
    linarith only [hu,hd',mul_lt_mul_of_pos_right (show 2 * d < r-1 by omega)
      (show 0 < r-1 by omega)]
  have hv : (r - 1)^2 < 2 * (p ^ 2) * g := by
    linarith only [hu,mul_lt_mul_of_pos_right hp2 hg,congrArg (fun x => x * g) hd',
      mul_pos hd hg,sq_nonneg g]
  have hw : 2 * g ≤ g ^ 2 := by nlinarith only [h3]
  refine ⟨h3,?_⟩
  by_contra! hn
  have hsq : (g * p)^2 ≤ (r - 1)^2 := by gcongr; omega
  linarith only [hv,hsq,mul_le_mul_of_nonneg_left hw (sq_nonneg p)]

lemma cross_identity {P r s d g J D H : ℤ}
    (hr : 1 < r) (hs : 1 < s)
    (hd : d * (r - 1) = P + g) (hj : J = P * r - g * (s - 1))
    (he : J * r ^ 4 = P * s + (r - 1) * H)
    (he' : H * s ^ 2 = P * (1 + r + r^2 + r^3 + r^4) + (s - 1) * D) :
    (g*d - J*H) * (s+1) = g * (P + 2*d - H) - J * (d + D) ∧
    H * (s+1) = g * (1 + r + r^2 + r^3) + d + D := by
  have h₁ : d*s + H = J * (1 + r + r^2 + r^3) + d*r - g := by
    apply mul_left_cancel₀ (show r - 1 ≠ 0 by omega)
    linear_combination (s - r) * hd - he + hj
  have h₂ : H * (s+1) = g * (1 + r + r^2 + r^3) + d + D := by
    apply mul_left_cancel₀ (show s-1 ≠ 0 by omega)
    apply mul_left_cancel₀ (show r-1 ≠ 0 by omega)
    linear_combination (r-1) * he' + he - r^4 * hj - (s-1) * hd
  refine ⟨?_,h₂⟩
  linear_combination g * h₁ - J * h₂ + g * hd

end ThreeOddPrimes

-- To check a large polynomial identity, evaluate at one integer tuple. Bound the sums of absolute
-- coefficients and prove injectivity of the digit encoding by induction.

namespace ThreeOddPrimes

-- Equality of two sparse integer polynomials can be checked by a single
-- sufficiently large evaluation. First strip one digit at a time.
lemma digit_sum {ι : Type} {B : ℤ} (hB : 0 < B)
    (n : ℕ) (s : Finset ι) (e : ι → ℕ) (c : ι → ℤ)
    (hn : ∀ i ∈ s, e i ≤ n)
    (hc : (∑ i ∈ s, |c i|) < B)
    (he : (∑ i ∈ s, c i * B ^ e i) = 0) (f : ℕ → ℚ) :
    (∑ i ∈ s, (c i : ℚ) * f (e i)) = 0 := by
  classical
  induction n generalizing s e f with
  | zero =>
    have h : (∑ i ∈ s, c i) = 0 := by
      convert he using 1
      exact Finset.sum_congr rfl fun i hi => by rw [Nat.eq_zero_of_le_zero (hn i hi),pow_zero,mul_one]
    calc
      _ = ∑ i ∈ s, (c i : ℚ) * f 0 := Finset.sum_congr rfl fun i hi => by
        rw [Nat.eq_zero_of_le_zero (hn i hi)]
      _ = 0 := by rw [← Finset.sum_mul,← Int.cast_sum,h,Int.cast_zero,zero_mul]
  | succ n ih =>
    let a := s.filter (fun i => e i = 0)
    let b := s.filter (fun i => ¬ e i = 0)
    have hsplit : ∀ {R : Type} [AddCommMonoid R] (g : ι → R),
        (∑ i ∈ s, g i) = (∑ i ∈ a, g i) + ∑ i ∈ b, g i :=
      fun g => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    let e' := fun i => e i - 1
    have ha : ∀ i ∈ a, e i = 0 := fun _ hi => (Finset.mem_filter.mp hi).2
    have hb : ∀ i ∈ b, e i = e' i + 1 := fun _ hi =>
      (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2)).symm
    have ht : ∀ u ⊆ s, (∑ i ∈ u, |c i|) < B := by
      intro u hu
      exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hu
        (fun _ _ _ => abs_nonneg _)) hc
    have h : (∑ i ∈ a, c i) + (∑ i ∈ b, c i * B ^ e' i) * B = 0 := by
      rw [hsplit] at he
      rw [Finset.sum_mul]
      convert he using 1
      apply congrArg₂ (· + ·)
      · exact Finset.sum_congr rfl fun i hi => by rw [ha i hi,pow_zero,mul_one]
      · exact Finset.sum_congr rfl fun i hi => by rw [hb i hi,pow_succ,mul_assoc]
    have h0 : (∑ i ∈ a, c i) = 0 := by
      have hlt := lt_of_le_of_lt (Finset.abs_sum_le_sum_abs c a) (ht a (Finset.filter_subset _ _))
      have hdvd : B ∣ ∑ i ∈ a, c i := ⟨-(∑ i ∈ b, c i * B ^ e' i),by linarith only [h]⟩
      by_contra hne
      exact (not_le_of_gt hlt) (Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd))
    have h1 : (∑ i ∈ b, c i * B ^ e' i) = 0 := by
      rw [h0,zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hB.ne'
    have hn' : ∀ i ∈ b, e' i ≤ n := by
      intro i hi
      have hh := hn i (Finset.mem_filter.mp hi).1
      rw [hb i hi] at hh
      omega
    have htail := ih b e' hn' (ht b (Finset.filter_subset _ _)) h1 (fun j => f (j+1))
    rw [hsplit]
    have hhead : (∑ i ∈ a, (c i : ℚ) * f (e i)) = 0 := by
      calc
        _ = ∑ i ∈ a, (c i : ℚ) * f 0 := Finset.sum_congr rfl fun i hi => by rw [ha i hi]
        _ = 0 := by rw [← Finset.sum_mul,← Int.cast_sum,h0,Int.cast_zero,zero_mul]
    rw [hhead,zero_add]
    convert htail using 1
    exact Finset.sum_congr rfl fun i hi => by rw [hb i hi]

-- Use the exponent i*128+j*8+k for t^i*z^j*w^k. As long as j<16
-- and k<8 the digits recover all three exponents uniquely.
set_option maxHeartbeats 1400000 in
lemma polynomial_arithmetic (t z w : ℚ) (B : ℤ) (hB : 0 < B) :
    ∃ R : ℚ → ℤ → ℤ → ℕ → ℕ → Prop,
    (∀ (c : ℤ) (i j k : ℕ), R ((c:ℚ) * t^i * z^j * w^k)
       (c * B^(128*i+8*j+k)) |c| j k) ∧
    (∀ {x y a b m n i j k l}, R x a m i j → R y b n k l →
       R (x+y) (a+b) (m+n) (max i k) (max j l)) ∧
    (∀ {x y a b m n i j k l}, R x a m i j → R y b n k l →
       R (x*y) (a*b) (m*n) (i+k) (j+l)) ∧
    (∀ {x a m i j}, R x a m i j → i < 16 → j < 8 → m < B → a = 0 → x = 0) := by
  classical
  let R (x : ℚ) (a m : ℤ) (i j : ℕ) : Prop :=
    ∃ (I : Type) (s : Finset I) (c : I → ℤ) (u v h : I → ℕ),
      (∀ y ∈ s, v y ≤ i ∧ h y ≤ j) ∧
      (∑ y ∈ s, |c y|) ≤ m ∧
      (∑ y ∈ s, c y * B^(128*u y+8*v y+h y)) = a ∧
      (∑ y ∈ s, (c y:ℚ) * t^u y * z^v y * w^h y) = x
  refine ⟨R,?_,?_,?_,?_⟩
  · intro c i j k
    exact ⟨Unit,{()},fun _ => c,fun _ => i,fun _ => j,fun _ => k,by simp⟩
  · rintro x y a b m n i j k l ⟨I,s,c,p,q,r,h,hc,ha,hx⟩ ⟨J,u,d,f,g,v,h',hd,hb,hy⟩
    refine ⟨I ⊕ J,s.disjSum u,Sum.elim c d,Sum.elim p f,Sum.elim q g,Sum.elim r v,?_,?_,?_,?_⟩
    · rintro (e|e) he
      · have hu := h e (by simpa using he)
        exact ⟨le_max_of_le_left hu.1,le_max_of_le_left hu.2⟩
      · have hu := h' e (by simpa using he)
        exact ⟨le_max_of_le_right hu.1,le_max_of_le_right hu.2⟩
    · rw [Finset.sum_disjSum]
      exact add_le_add hc hd
    · rw [Finset.sum_disjSum]
      exact congrArg₂ (· + ·) ha hb
    · rw [Finset.sum_disjSum]
      exact congrArg₂ (· + ·) hx hy
  · rintro x y a b m n i j k l ⟨I,s,c,p,q,r,h,hc,ha,hx⟩ ⟨J,u,d,f,g,v,h',hd,hb,hy⟩
    refine ⟨I × J,s ×ˢ u,fun e => c e.1 * d e.2,fun e => p e.1 + f e.2,
      fun e => q e.1 + g e.2,fun e => r e.1 + v e.2,?_,?_,?_,?_⟩
    · intro e he
      obtain ⟨he₁,he₂⟩ := Finset.mem_product.mp he
      exact ⟨Nat.add_le_add (h _ he₁).1 (h' _ he₂).1,Nat.add_le_add (h _ he₁).2 (h' _ he₂).2⟩
    · have hm : 0 ≤ m := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) hc
      have hu := mul_le_mul hc hd (Finset.sum_nonneg fun _ _ => abs_nonneg _) hm
      rw [Finset.sum_product]
      rw [Finset.sum_mul] at hu
      simpa only [Finset.mul_sum,abs_mul] using hu
    · rw [← ha,← hb,Finset.sum_product,Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [show 128 * (p e + f b) + 8 * (q e + g b) + (r e + v b) =
        (128*p e+8*q e+r e) + (128*f b+8*g b+v b) by omega,pow_add]
      ring
    · rw [← hx,← hy,Finset.sum_product,Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      simp only [Int.cast_mul,pow_add]
      ring
  · rintro x a m i j ⟨I,s,c,p,q,r,h,hc,ha,hx⟩ hi hj hm rfl
    let e := fun y => 128 * p y + 8 * q y + r y
    let F := fun n : ℕ => t^(n/128) * z^(n/8%16) * w^(n%8)
    have hh := digit_sum hB (s.sup e) s e c (fun _ hy => Finset.le_sup hy) (hc.trans_lt hm) ha F
    rw [← hx,← hh]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨h₁,h₂⟩ := h y hy
    dsimp only [F,e]
    rw [show (128 * p y + 8*q y + r y)/128 = p y by omega,
      show (128 * p y + 8*q y + r y)/8%16 = q y by omega,
      show (128 * p y + 8*q y + r y)%8 = r y by omega]
    ring

-- The coefficient lists below use (c,i,j,k) to denote c*t^i*z^j*w^k.
lemma polynomial_table {t z w : ℚ} {B : ℤ}
    (R : ℚ → ℤ → ℤ → ℕ → ℕ → Prop)
    (ht : ∀ (c : ℤ) (i j k : ℕ), R ((c:ℚ) * t^i * z^j * w^k)
       (c * B^(128*i+8*j+k)) |c| j k)
    (ha : ∀ {x y a b m n i j k l}, R x a m i j → R y b n k l →
       R (x+y) (a+b) (m+n) (max i k) (max j l))
    (L : List (ℤ × ℕ × ℕ × ℕ)) :
    R (L.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum
      (L.map (fun e => e.1 * B^(128*e.2.1+8*e.2.2.1+e.2.2.2))).sum
      (L.map fun e => |e.1|).sum
      (L.foldr (fun e u => max e.2.2.1 u) 0)
      (L.foldr (fun e u => max e.2.2.2 u) 0) := by
  induction L with
  | nil => simpa using ht 0 0 0 0
  | cons e L ih =>
    simp only [List.map_cons,List.sum_cons,List.foldr_cons]
    exact ha (ht _ _ _ _) ih

lemma majorize_entry {t z w : ℚ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (ht' : t ≤ 1/512) (hz' : z ≤ 1/4) (hw' : w ≤ 1/128)
    (c : ℤ) (i j k : ℕ) :
    (2:ℚ)^240 * ((c:ℚ) * t^i * z^j * w^k) ≤
    ((max c 0 * 2^(240-(9*i+2*j+7*k)) : ℤ):ℚ) := by
  have h1 : t^i * z^j * w^k ≤ 1 / (2:ℚ)^(9*i+2*j+7*k) := by
    refine le_trans (b := (1/512:ℚ)^i * (1/4:ℚ)^j * (1/128:ℚ)^k) (by gcongr) ?_
    rw [pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    norm_num [div_pow,div_mul_div_comm]
    exact le_of_eq (by ac_rfl)
  have h2 : (2:ℚ)^240 * (t^i * z^j * w^k) ≤ 2^(240-(9*i+2*j+7*k)) := by
    let n := 9*i+2*j+7*k
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℚ)^n by positivity)
    have h3 : (2:ℚ)^240 ≤ 2^(240-n+n) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at h3
    apply le_trans _ h3
    have h4 := (le_div_iff₀ (show 0 < (2:ℚ)^n by positivity)).mp h1
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) h4
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  calc
    _ = (c:ℚ) * (2^240 * (t^i * z^j * w^k)) := by ring
    _ ≤ (max c 0 : ℤ) * ((2:ℚ)^(240-(9*i+2*j+7*k))) :=
      mul_le_mul (by exact_mod_cast le_max_left c 0) h2 (by positivity)
        (by exact_mod_cast le_max_right c 0)

lemma bound_table {t z w : ℚ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (ht' : t ≤ 1/512) (hz' : z ≤ 1/4) (hw' : w ≤ 1/128)
    (L : List (ℤ × ℕ × ℕ × ℕ)) (a b : ℤ)
    (lo : 100 * (L.map (fun e => max (-e.1) 0 * (2:ℤ)^(240-(9*e.2.1+2*e.2.2.1+7*e.2.2.2)))).sum ≤
      a * 2^240)
    (hi : 100 * (L.map (fun e => max e.1 0 * (2:ℤ)^(240-(9*e.2.1+2*e.2.2.1+7*e.2.2.2)))).sum ≤
      b * 2^240) :
    let x := (L.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum
    (-(a:ℚ)/100) ≤ x ∧ x ≤ (b:ℚ)/100 := by
  intro x
  have hu : ∀ f : ℤ → ℤ, ∀ M : List (ℤ × ℕ × ℕ × ℕ),
      (2:ℚ)^240 * (M.map (fun e => (f e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum ≤
        ((M.map (fun e => max (f e.1) 0 * (2:ℤ)^(240-(9*e.2.1+2*e.2.2.1+7*e.2.2.2)))).sum:ℚ) := by
    intro f M
    induction M with
    | nil => simp
    | cons e M ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,Int.cast_add]
      exact add_le_add (majorize_entry ht hz hw ht' hz' hw' _ _ _ _) ih
  have tr : ∀ {y : ℚ} {d b : ℤ}, (2:ℚ)^240 * y ≤ d → 100 * d ≤ b * 2^240 → y ≤ b/100 := by
    intro y d h h1 h2
    have h3 : 100 * (d:ℚ) ≤ (h:ℚ) * 2^240 := by exact_mod_cast h2
    linarith only [h1,h3]
  refine ⟨?_,tr (hu id L) hi⟩
  have h := tr (hu Neg.neg L) lo
  have hn : ∀ M : List (ℤ × ℕ × ℕ × ℕ),
      (M.map (fun e => ((-e.1:ℤ):ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum =
      -(M.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum := by
    intro M
    induction M with
    | nil => simp
    | cons e L ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      simp only [Int.cast_neg,neg_mul,neg_add]
  rw [hn] at h
  linarith only [h]

-- Size bounds for the normalized variables in the quartic estimate.

set_option maxHeartbeats 1100000 in
lemma first_space_bounds {p q r s d g J P D H : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p+2 ≤ r) (hs : r^2 < s)
    (hd : d = p-q-1) (hP : P = p*q) (hg : 0 < g) (hj : 0 < J)
    (hh : 0 < H) (hD : 0 < D)
    (hd' : d * (r - 1) = P + g) (hj' : J = P * r - g * (s - 1))
    (he : J * r ^ 4 = P * s + (r - 1) * H)
    (he' : H * s ^ 2 = P * (1 + r + r^2 + r^3 + r^4) + (s - 1) * D)
    (hr3 : r ^ 3 < p ^ 4) (hss : s < p ^ 2 * r) (hdp : D * p ^ 9 < r ^ 4 * s ^ 2) :
    g < d ∧ 2*d + 1 < r ∧ d*r < p^2 ∧ g*s < p^2*r ∧
    P < r^2 ∧ 2*r^2 < s ∧ 3*H < P ∧ 5*J*r^4 < 6*P*s := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by nlinarith only [hs,sq_nonneg r]
  have hd0 : 0 < d := by omega
  have hP0 : 0 < P := hP.symm ▸ mul_pos hp0 hq0
  have hgr : g*r < P := by
    apply lt_of_mul_lt_mul_right _ hr0.le
    linarith only [hj',hj,mul_le_mul_of_nonneg_left (show r^2 ≤ s-1 by omega) hg.le]
  have hgd : g < d := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ r-1 by omega)
    linarith only [hd',hgr,hg]
  have hdp' : d < q := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [hd',hgd,hP,mul_le_mul_of_nonneg_left (show p ≤ r-2 by omega) hd0.le]
  have hdr : d*r < p^2 := by
    linarith only [hP,hd',hgd,congrArg (fun t => p*t) hd,
      mul_nonneg (show 0 ≤ p-2 by omega) hd0.le,hp0]
  have hpr : 2 * P + 3 * r < r ^ 2 := by
    have h₁ : 2 * d ≤ r-4 := by omega
    linarith only [hd',mul_le_mul_of_nonneg_right h₁ (show 0 ≤ r-1 by omega),show 15 ≤ r by omega,hg]
  have hgs : g * s < p^2*r := by
    have h' : g < p*r := lt_of_lt_of_le (show g < p by omega)
      (le_mul_of_one_le_right hp0.le hr0)
    linarith only [hj,hj',congrArg (fun x => x*r) hP,h',mul_pos
      (show 0 < p-q-1 by omega) (mul_pos hp0 hr0)]
  have h5 : r^5 < p^7 := by
    by_contra! hn
    have hv : (r^3)^5 ≤ (p^4)^5 := by gcongr
    have hu : (p^7)^3 ≤ (r^5)^3 := by gcongr
    linarith only [hv,hu,mul_le_mul_of_nonneg_right (show 2 ≤ p by omega)
      (show 0 ≤ p^20 by positivity),show 0 < p^20 by positivity]
  have hds : D < s := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 9 by positivity)
    apply hdp.trans_le
    have hu : r^4 * s < p^9 := by
      linarith only [mul_lt_mul_of_pos_left hss (show 0 < r ^ 4 by positivity),
        mul_lt_mul_of_pos_left h5 (show 0 < p^2 by positivity)]
    linarith only [mul_lt_mul_of_pos_right hu hs0]
  have hds' : (s-1) * D < s^2 := by
    have hs1 : 0 < s-1 := by have h : 1 ≤ r^2 := one_le_pow₀ hr0; omega
    linarith only [mul_lt_mul_of_pos_left hds hs1,hs0]
  have hB : 15 * (1 + r + r^2 + r^3 + r^4) ≤ 16 * r^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < r-1 by omega)
    linarith only [mul_le_mul_of_nonneg_right (show 16 ≤ r by omega)
      (show 0 ≤ r^4 by positivity)]
  have hP15 : 15 < P := by nlinarith only [hP,hp,hq]
  have hm : 15 * H * s^2 < 16 * P * r^4 + 15 * s^2 := by
    linarith only [he',mul_le_mul_of_nonneg_left hB hP0.le,hds']
  have hh' : H < 2*P := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg s)
    have h1 : (r^2)^2 ≤ s^2 := by gcongr
    linarith only [hm,mul_le_mul_of_nonneg_left h1 hP0.le,mul_lt_mul_of_pos_right hP15
      (sq_pos_of_pos hs0),mul_pos hP0 (sq_pos_of_pos hs0)]
  have hs2 : 2*r^2 < s := by
    by_contra! hn
    have h1 : r^2 ≤ J*r^2 := le_mul_of_one_le_left (sq_nonneg r) hj
    linarith only [he,mul_le_mul_of_nonneg_left hn hP0.le,
      mul_lt_mul_of_pos_left hh' (show 0 < r-1 by omega),
      mul_lt_mul_of_pos_right hpr (sq_pos_of_pos hr0),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg r),
      mul_lt_mul_of_pos_right hpr hr0,hP0,show 0 < r^3 by positivity,sq_nonneg r]
  have hh3 : 3*H < P := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg s)
    have h1 : (2*r^2)^2 ≤ s^2 := by gcongr
    linarith only [hm,mul_le_mul_of_nonneg_left h1 hP0.le,mul_lt_mul_of_pos_right hP15
      (sq_pos_of_pos hs0)]
  refine ⟨hgd,by omega,hdr,hgs,by omega,hs2,hh3,?_⟩
  have h₁ : 5 * r < s := by nlinarith only [hs,mul_pos (show 0 < r-5 by omega) hr0]
  linarith only [he,hh,mul_lt_mul_of_pos_right hh3 hr0,mul_lt_mul_of_pos_left h₁ hP0,
    mul_pos hr0 hh]

-- Group the polynomial into six terms with bounded coefficients. All evaluations are checked in the kernel.

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
lemma scaled_certificate {t z w : ℚ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (ht' : t ≤ 1/512) (hz' : z ≤ 1/4) (hw' : w ≤ 1/128) :
    let B := (((((1 : ℚ) + t) + (t ^ 2)) + (t ^ 3)) + (t ^ 4))
    let u := ((t ^ 2) * z)
    let H := (((z ^ 2) * B) + (((w * z) * (t ^ 3)) * ((1 : ℚ) - u)))
    let J := ((1 : ℚ) + (((z * t) * ((1 : ℚ) - t)) * H))
    let g := (((z * ((1 : ℚ) + u)) - ((t ^ 3) * (((1 : ℚ) + u) + (u ^ 2)))) - (((w * (t ^ 7)) * (z ^ 2)) * ((1 :
      ℚ) - t)))
    let d := ((((((1 : ℚ) + t) + (t ^ 2)) + (t ^ 3)) + (((t * z) * ((1 : ℚ) + u)) * B)) - ((w * (z ^ 2)) * (t ^
      8)))
    let L := ((z * (d ^ 2)) - ((((1 : ℚ) + ((2 : ℚ) * t)) * g) * J))
    let l := ((d * H) - (((1 : ℚ) + ((2 : ℚ) * t)) * (g ^ 2)))
    let F := (((z * g) * d) - (J * H))
    let v0 := ((((((((((134 : ℚ) * ((((t ^ 3) * (z ^ 2)) * (d ^ 2)) * F)) + ((114 : ℚ) * (((((t ^ 2) * (z ^ 2)) *
      H) * d) * F))) + ((15 : ℚ) * (((t * (z ^ 2)) * l) * F))) + ((33 : ℚ) * ((t * (z ^ 3)) * (l ^
      2)))) + ((6 : ℚ) * ((((t ^ 3) * z) * L) * F))) + ((26 : ℚ) * (((((t ^ 3) * (z ^ 2)) * L) * d)
      * w))) + ((48 : ℚ) * (((((t ^ 2) * (z ^ 2)) * L) * H) * d))) + ((21 : ℚ) * (((t * (z ^ 2)) *
      L) * l))) + ((186 : ℚ) * (((t ^ 3) * z) * (L ^ 2))))
    let v1 := ((((((((((513 : ℚ) * (((((t ^ 4) * z) * J) * d) * F)) + ((113 : ℚ) * (((((t ^ 3) * (z ^ 2)) * J) *
      l) * d))) + (((((t ^ 4) * z) * J) * L) * d)) + (((t ^ 4) * (J ^ 2)) * F)) + ((519 : ℚ) * ((((t
      ^ 4) * z) * (J ^ 2)) * l))) + ((64 : ℚ) * ((((t ^ 3) * z) * (J ^ 2)) * l))) + ((18 : ℚ) *
      (((((t ^ 3) * (z ^ 3)) * g) * (d ^ 2)) * w))) + ((18 : ℚ) * ((((t * (z ^ 3)) * g) * l) * H)))
      + ((128 : ℚ) * (((((t ^ 4) * z) * g) * J) * F)))
    let v2 := ((((((((((27 : ℚ) * ((((((t ^ 4) * (z ^ 2)) * g) * J) * d) * w)) + ((9 : ℚ) * (((((t ^ 5) * z) * g)
      * (J ^ 2)) * w))) + ((103 : ℚ) * ((((t ^ 2) * (z ^ 3)) * (g ^ 2)) * l))) + ((198 : ℚ) * (((((t
      ^ 4) * (z ^ 2)) * (g ^ 2)) * J) * d))) + ((198 : ℚ) * ((((t ^ 5) * z) * (g ^ 2)) * (J ^ 2))))
      + ((((t ^ 2) * (z ^ 3)) * (g ^ 3)) * H)) + ((43 : ℚ) * ((((t ^ 4) * (z ^ 2)) * (g ^ 3)) * J)))
      + ((17 : ℚ) * (((t ^ 3) * (z ^ 3)) * (g ^ 4)))) - ((9 : ℚ) * (((((t ^ 3) * (z ^ 2)) * d) * w)
      * F)))
    let v3 := ((((((((((0 : ℚ) - ((108 : ℚ) * ((((t ^ 2) * (z ^ 2)) * l) * F))) - ((86 : ℚ) * ((((t ^ 2) * (z ^
      3)) * l) * (d ^ 2)))) - ((((t * (z ^ 3)) * l) * H) * d)) - ((18 : ℚ) * ((z ^ 3) * (l ^ 2)))) -
      ((9 : ℚ) * ((((t ^ 2) * z) * L) * F))) - ((9 : ℚ) * (((((t ^ 2) * (z ^ 2)) * L) * d) * w))) -
      ((131 : ℚ) * ((((t ^ 3) * (z ^ 2)) * L) * (d ^ 2)))) - ((14 : ℚ) * ((((t ^ 2) * (z ^ 2)) * L)
      * l))) - ((44 : ℚ) * (((t ^ 2) * z) * (L ^ 2))))
    let v4 := ((((((((((0 : ℚ) - ((17 : ℚ) * (((((t ^ 4) * z) * J) * w) * F))) - ((21 : ℚ) * (((((t ^ 4) * z) * J)
      * L) * w))) - ((30 : ℚ) * (((t ^ 5) * (J ^ 2)) * F))) - ((125 : ℚ) * (((((t ^ 3) * (z ^ 2)) *
      g) * d) * F))) - ((15 : ℚ) * (((((t ^ 2) * (z ^ 2)) * g) * H) * F))) - ((85 : ℚ) * (((((t ^ 2)
      * (z ^ 2)) * g) * L) * H))) - ((74 : ℚ) * (((((t ^ 3) * (z ^ 2)) * g) * J) * l))) - ((216 : ℚ)
      * ((((t ^ 3) * (z ^ 2)) * (g ^ 2)) * F))) - ((43 : ℚ) * (((((t ^ 4) * (z ^ 2)) * (g ^ 2)) * J)
      * w)))
    let v5 := (((0 : ℚ) - ((9 : ℚ) * ((((t ^ 3) * (z ^ 3)) * (g ^ 3)) * w))) - ((10 : ℚ) * ((((t ^ 3) * (z ^ 3)) *
      (g ^ 3)) * d)))
    let P := (((((v0 + v1) + v2) + v3) + v4) + v5)
    ∃ a0 a1 a2 a3 a4 a5 : ℚ,
    -(155:ℚ)/100 ≤ a0 ∧ a0 ≤ 105/100 ∧
    -(810:ℚ)/100 ≤ a1 ∧ a1 ≤ 245/100 ∧
    -(330:ℚ)/100 ≤ a2 ∧ a2 ≤ 2760/100 ∧
    -(4800:ℚ)/100 ≤ a3 ∧ a3 ≤ 0/100 ∧
    -(2300:ℚ)/100 ≤ a4 ∧ a4 ≤ 700/100 ∧
    -(1500:ℚ)/100 ≤ a5 ∧ a5 ≤ 0/100 ∧
    P = (((t ^ 5) * z) * ((((((((z ^ 6) * w) * a0) + ((t * (z ^ 5)) * a1)) + (((t * (z ^ 2)) * w) * a2)) +
      (((t ^ 2) * (z ^ 2)) * a3)) + (((t ^ 2) * w) * a4)) + ((t ^ 3) * a5))) := by
  intro B u H J g d L l F v0 v1 v2 v3 v4 v5 P
  let b : ℤ := 2^32
  obtain ⟨R,term,ad,mu,eq⟩ := polynomial_arithmetic t z w b (by decide)
  have cn : ∀ c : ℕ, R c c c 0 0 := by
    intro c
    simpa using term c 0 0 0
  have T : R t (b^128) 1 0 0 := by simpa using term 1 1 0 0
  have Z : R z (b^8) 1 1 0 := by simpa using term 1 0 1 0
  have W : R w b 1 0 1 := by simpa using term 1 0 0 1
  have sb : ∀ {x y a h m n i j k l}, R x a m i j → R y h n k l →
      R (x-y) (a-h) (m+n) (max i k) (max j l) := by
    intro x y a h m n i j k l hx hy
    have hneg : R (-1) (-1) 1 0 0 := by simpa using term (-1) 0 0 0
    simpa [sub_eq_add_neg] using ad hx (mu hneg hy)
  have pw : ∀ {x a m i j}, R x a m i j → ∀ k : ℕ, R (x^k) (a^k) (m^k) (i*k) (j*k) := by
    intro x a m i j hx k
    induction k with
    | zero => simpa using cn 1
    | succ k ih => simpa only [pow_succ,Nat.mul_succ] using mu ih hx
  have h_B := (ad (ad (ad (ad (cn 1) T) (pw T 2)) (pw T 3)) (pw T 4))
  have h_u := (mu (pw T 2) Z)
  have h_H := (ad (mu (pw Z 2) h_B) (mu (mu (mu W Z) (pw T 3)) (sb (cn 1) h_u)))
  have h_J := (ad (cn 1) (mu (mu (mu Z T) (sb (cn 1) T)) h_H))
  have h_g := (sb (sb (mu Z (ad (cn 1) h_u)) (mu (pw T 3) (ad (ad (cn 1) h_u) (pw h_u 2)))) (mu (mu (mu W (pw T
      7)) (pw Z 2)) (sb (cn 1) T)))
  have h_d := (sb (ad (ad (ad (ad (cn 1) T) (pw T 2)) (pw T 3)) (mu (mu (mu T Z) (ad (cn 1) h_u)) h_B)) (mu (mu W
      (pw Z 2)) (pw T 8)))
  have h_L := (sb (mu Z (pw h_d 2)) (mu (mu (ad (cn 1) (mu (cn 2) T)) h_g) h_J))
  have h_l := (sb (mu h_d h_H) (mu (ad (cn 1) (mu (cn 2) T)) (pw h_g 2)))
  have h_F := (sb (mu (mu Z h_g) h_d) (mu h_J h_H))
  have h_v0 := (ad (ad (ad (ad (ad (ad (ad (ad (mu (cn 134) (mu (mu (mu (pw T 3) (pw Z 2)) (pw h_d 2)) h_F)) (mu
      (cn 114) (mu (mu (mu (mu (pw T 2) (pw Z 2)) h_H) h_d) h_F))) (mu (cn 15) (mu (mu (mu T (pw Z
      2)) h_l) h_F))) (mu (cn 33) (mu (mu T (pw Z 3)) (pw h_l 2)))) (mu (cn 6) (mu (mu (mu (pw T 3)
      Z) h_L) h_F))) (mu (cn 26) (mu (mu (mu (mu (pw T 3) (pw Z 2)) h_L) h_d) W))) (mu (cn 48) (mu
      (mu (mu (mu (pw T 2) (pw Z 2)) h_L) h_H) h_d))) (mu (cn 21) (mu (mu (mu T (pw Z 2)) h_L)
      h_l))) (mu (cn 186) (mu (mu (pw T 3) Z) (pw h_L 2))))
  have h_v1 := (ad (ad (ad (ad (ad (ad (ad (ad (mu (cn 513) (mu (mu (mu (mu (pw T 4) Z) h_J) h_d) h_F)) (mu (cn
      113) (mu (mu (mu (mu (pw T 3) (pw Z 2)) h_J) h_l) h_d))) (mu (mu (mu (mu (pw T 4) Z) h_J) h_L)
      h_d)) (mu (mu (pw T 4) (pw h_J 2)) h_F)) (mu (cn 519) (mu (mu (mu (pw T 4) Z) (pw h_J 2))
      h_l))) (mu (cn 64) (mu (mu (mu (pw T 3) Z) (pw h_J 2)) h_l))) (mu (cn 18) (mu (mu (mu (mu (pw
      T 3) (pw Z 3)) h_g) (pw h_d 2)) W))) (mu (cn 18) (mu (mu (mu (mu T (pw Z 3)) h_g) h_l) h_H)))
      (mu (cn 128) (mu (mu (mu (mu (pw T 4) Z) h_g) h_J) h_F)))
  have h_v2 := (sb (ad (ad (ad (ad (ad (ad (ad (mu (cn 27) (mu (mu (mu (mu (mu (pw T 4) (pw Z 2)) h_g) h_J) h_d)
      W)) (mu (cn 9) (mu (mu (mu (mu (pw T 5) Z) h_g) (pw h_J 2)) W))) (mu (cn 103) (mu (mu (mu (pw
      T 2) (pw Z 3)) (pw h_g 2)) h_l))) (mu (cn 198) (mu (mu (mu (mu (pw T 4) (pw Z 2)) (pw h_g 2))
      h_J) h_d))) (mu (cn 198) (mu (mu (mu (pw T 5) Z) (pw h_g 2)) (pw h_J 2)))) (mu (mu (mu (pw T
      2) (pw Z 3)) (pw h_g 3)) h_H)) (mu (cn 43) (mu (mu (mu (pw T 4) (pw Z 2)) (pw h_g 3)) h_J)))
      (mu (cn 17) (mu (mu (pw T 3) (pw Z 3)) (pw h_g 4)))) (mu (cn 9) (mu (mu (mu (mu (pw T 3) (pw Z
      2)) h_d) W) h_F)))
  have h_v3 := (sb (sb (sb (sb (sb (sb (sb (sb (sb (cn 0) (mu (cn 108) (mu (mu (mu (pw T 2) (pw Z 2)) h_l) h_F)))
      (mu (cn 86) (mu (mu (mu (pw T 2) (pw Z 3)) h_l) (pw h_d 2)))) (mu (mu (mu (mu T (pw Z 3)) h_l)
      h_H) h_d)) (mu (cn 18) (mu (pw Z 3) (pw h_l 2)))) (mu (cn 9) (mu (mu (mu (pw T 2) Z) h_L)
      h_F))) (mu (cn 9) (mu (mu (mu (mu (pw T 2) (pw Z 2)) h_L) h_d) W))) (mu (cn 131) (mu (mu (mu
      (pw T 3) (pw Z 2)) h_L) (pw h_d 2)))) (mu (cn 14) (mu (mu (mu (pw T 2) (pw Z 2)) h_L) h_l)))
      (mu (cn 44) (mu (mu (pw T 2) Z) (pw h_L 2))))
  have h_v4 := (sb (sb (sb (sb (sb (sb (sb (sb (sb (cn 0) (mu (cn 17) (mu (mu (mu (mu (pw T 4) Z) h_J) W) h_F)))
      (mu (cn 21) (mu (mu (mu (mu (pw T 4) Z) h_J) h_L) W))) (mu (cn 30) (mu (mu (pw T 5) (pw h_J
      2)) h_F))) (mu (cn 125) (mu (mu (mu (mu (pw T 3) (pw Z 2)) h_g) h_d) h_F))) (mu (cn 15) (mu
      (mu (mu (mu (pw T 2) (pw Z 2)) h_g) h_H) h_F))) (mu (cn 85) (mu (mu (mu (mu (pw T 2) (pw Z 2))
      h_g) h_L) h_H))) (mu (cn 74) (mu (mu (mu (mu (pw T 3) (pw Z 2)) h_g) h_J) h_l))) (mu (cn 216)
      (mu (mu (mu (pw T 3) (pw Z 2)) (pw h_g 2)) h_F))) (mu (cn 43) (mu (mu (mu (mu (pw T 4) (pw Z
      2)) (pw h_g 2)) h_J) W)))
  have h_v5 := (sb (sb (cn 0) (mu (cn 9) (mu (mu (mu (pw T 3) (pw Z 3)) (pw h_g 3)) W))) (mu (cn 10) (mu (mu (mu
      (pw T 3) (pw Z 3)) (pw h_g 3)) h_d)))
  have h_P := (ad (ad (ad (ad (ad h_v0 h_v1) h_v2) h_v3) h_v4) h_v5)
  let L0 : List (ℤ × ℕ × ℕ × ℕ) := [(1,0,0,0), (-6,0,1,0), (5,1,0,0), (-15,1,1,0), (17,1,2,0), (2,2,0,0), (-40,2,1,0), (11,2,2,0),
      (-210,3,0,0), (-12,3,0,1), (-65,3,1,0), (11,3,2,0), (-407,4,0,0), (-9,4,0,1), (-171,4,1,0),
      (51,4,1,1), (120,4,2,0), (-60,4,3,0), (-463,5,0,0), (-53,5,0,1), (-141,5,1,0), (79,5,2,0),
      (-148,5,3,0), (-407,6,0,0), (-65,6,0,1), (42,6,1,0), (27,6,1,1), (8,6,2,0), (-51,6,2,1),
      (-180,6,3,0), (60,6,4,0), (-221,7,0,0), (8,7,0,1), (51,7,0,2), (65,7,1,0), (150,7,1,1),
      (-224,7,2,0), (-72,7,2,1), (-144,7,3,0), (148,7,4,0), (533,8,0,0), (363,8,0,1), (-45,8,0,2),
      (-28,8,1,0), (-6,8,1,1), (29,8,2,0), (-132,8,2,1), (148,8,3,0), (12,8,4,0), (681,9,0,0),
      (396,9,0,1), (12,9,0,2), (-247,9,1,0), (-60,9,1,1), (-102,9,1,2), (79,9,2,0), (-123,9,2,1),
      (104,9,3,0), (180,9,3,1), (4,9,4,0), (162,10,0,0), (-146,10,0,1), (76,10,0,2), (416,10,1,0),
      (18,10,1,1), (60,10,1,2), (32,10,2,0), (135,10,2,1), (480,10,3,0), (264,10,3,1), (192,10,4,0),
      (476,11,0,0), (-43,11,0,1), (-43,11,0,2), (-790,11,1,0), (-21,11,1,1), (-73,11,1,2),
      (-492,11,2,0), (348,11,2,1), (51,11,2,2), (748,11,3,0), (-156,11,3,1), (-12,11,4,0), (-90,11,4,1),
      (1121,12,0,0), (-263,12,0,1), (-145,12,0,2), (-51,12,0,3), (-904,12,1,0), (3,12,1,1), (26,12,1,2),
      (487,12,2,0), (342,12,2,1), (111,12,2,2), (548,12,3,0), (-66,12,3,1), (-348,12,4,0),
      (-132,12,4,1), (363,13,0,0), (-531,13,0,1), (-24,13,0,2), (93,13,0,3), (-10,13,1,0), (144,13,1,1),
      (184,13,1,2), (-274,13,2,0), (27,13,2,1), (102,13,2,2), (-360,13,3,0), (-156,13,3,1),
      (236,13,4,0), (204,13,4,1), (1456,14,0,0), (-855,14,0,1), (-54,14,0,2), (-64,14,0,3),
      (1379,14,1,0), (-39,14,1,1), (53,14,1,2), (51,14,1,3), (-864,14,2,0), (-39,14,2,1), (-345,14,2,2),
      (160,14,3,0), (-60,14,3,1), (-180,14,3,2), (284,14,4,0), (12,14,4,1), (3194,15,0,0), (792,15,0,1),
      (348,15,0,2), (45,15,0,3), (620,15,1,0), (-456,15,1,1), (-154,15,1,2), (-54,15,1,3),
      (-110,15,2,0), (-114,15,2,1), (-66,15,2,2), (-352,15,3,0), (-804,15,3,1), (-84,15,3,2),
      (-232,15,4,0), (-282,15,4,1), (2820,16,0,0), (-54,16,0,1), (-127,16,0,2), (-3,16,0,3),
      (3152,16,1,0), (678,16,1,1), (-1,16,1,2), (52,16,1,3), (1620,16,2,0), (108,16,2,1), (-24,16,2,2),
      (-17,16,2,3), (-816,16,3,0), (318,16,3,1), (504,16,3,2), (92,16,4,0), (216,16,4,1), (60,16,4,2),
      (1992,17,0,0), (-192,17,0,1), (-68,17,0,2), (-41,17,0,3), (4044,17,1,0), (-81,17,1,1),
      (-54,17,1,2), (-182,17,1,3), (919,17,2,0), (-669,17,2,1), (-29,17,2,2), (-50,17,2,3),
      (-224,17,3,0), (306,17,3,1), (-188,17,3,2), (668,17,4,0), (372,17,4,1), (28,17,4,2),
      (2208,18,0,0), (180,18,0,1), (92,18,0,2), (21,18,0,3), (3268,18,1,0), (-444,18,1,1), (-82,18,1,2),
      (105,18,1,3), (2219,18,2,0), (420,18,2,1), (-73,18,2,2), (19,18,2,3), (1016,18,3,0), (432,18,3,1),
      (-136,18,3,2), (-148,18,4,0), (-672,18,4,1), (-224,18,4,2), (1164,19,0,0), (126,19,0,1),
      (292,19,0,2), (2204,19,1,0), (-258,19,1,1), (272,19,1,2), (110,19,1,3), (3350,19,2,0),
      (339,19,2,1), (533,19,2,2), (275,19,2,3), (648,19,3,0), (-354,19,3,1), (88,19,3,2), (60,19,3,3),
      (-100,19,4,0), (-60,19,4,1), (128,19,4,2), (-804,20,0,1), (-580,20,0,2), (2276,20,1,0),
      (132,20,1,1), (-40,20,1,2), (-82,20,1,3), (2684,20,2,0), (-408,20,2,1), (-127,20,2,2),
      (-269,20,2,3), (1196,20,3,0), (828,20,3,1), (516,20,3,2), (-32,20,3,3), (488,20,4,0),
      (492,20,4,1), (196,20,4,2), (256,21,0,2), (776,21,1,0), (-990,21,1,1), (-200,21,1,2),
      (1532,21,2,0), (-792,21,2,1), (-198,21,2,2), (-39,21,2,3), (1748,21,3,0), (-210,21,3,1),
      (-940,21,3,2), (-210,21,3,3), (332,21,4,0), (-270,21,4,1), (-272,21,4,2), (-15,21,4,3),
      (-378,22,1,1), (92,22,1,2), (1492,22,2,0), (12,22,2,1), (196,22,2,2), (101,22,2,3), (1320,22,3,0),
      (-510,22,3,1), (228,22,3,2), (261,22,3,3), (-44,22,4,0), (-492,22,4,1), (-76,22,4,2), (8,22,4,3),
      (52,23,1,2), (700,23,2,0), (-702,23,2,1), (-128,23,2,2), (50,23,2,3), (696,23,3,0), (-546,23,3,1),
      (148,23,3,2), (4,23,3,3), (500,23,4,0), (552,23,4,1), (472,23,4,2), (63,23,4,3), (-564,24,2,1),
      (-132,24,2,2), (-218,24,2,3), (648,24,3,0), (-36,24,3,1), (104,24,3,2), (-113,24,3,3),
      (412,24,4,0), (-132,24,4,1), (-280,24,4,2), (-88,24,4,3), (228,25,2,2), (209,25,2,3),
      (324,25,3,0), (-558,25,3,1), (-420,25,3,2), (-90,25,3,3), (152,25,4,0), (-390,25,4,1),
      (-172,25,4,2), (-17,25,4,3), (-64,26,2,3), (-222,26,3,1), (448,26,3,2), (291,26,3,3),
      (128,26,4,0), (-36,26,4,1), (236,26,4,2), (102,26,4,3), (-28,27,3,2), (-219,27,3,3), (176,27,4,0),
      (72,27,4,1), (72,27,4,2), (-41,27,4,3), (51,28,3,3), (-264,28,4,1), (-224,28,4,2), (-74,28,4,3),
      (176,29,4,2), (100,29,4,3), (-44,30,4,3)]
  let a0 := (L0.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum
  have b0 := bound_table ht hz hw ht' hz' hw' L0 155 105
    (by dsimp only [L0]; decide +kernel) (by dsimp only [L0]; decide +kernel)
  have h_a0 := polynomial_table R term ad L0
  let L1 : List (ℤ × ℕ × ℕ × ℕ) := [(-1,0,0,0), (-57,0,0,1), (8,0,1,0), (-85,0,2,0), (-78,0,3,0), (42,0,4,0), (-15,0,5,0), (82,1,0,0),
      (-50,1,0,1), (9,1,0,2), (145,1,1,0), (-289,1,2,0), (-58,1,3,0), (77,1,4,0), (-52,1,5,0),
      (341,2,0,0), (17,2,0,1), (-8,2,0,2), (35,2,1,0), (-427,2,2,0), (-107,2,3,0), (-8,2,4,0),
      (-55,2,5,0), (424,3,0,0), (-66,3,0,1), (-11,3,0,2), (232,3,1,0), (-215,3,2,0), (-341,3,3,0),
      (-31,3,4,0), (-56,3,5,0), (-32,4,0,0), (-20,4,0,1), (-24,4,0,2), (693,4,1,0), (-359,4,2,0),
      (-522,4,3,0), (-64,4,4,0), (-104,4,5,0), (-340,5,0,0), (226,5,0,1), (-80,5,0,2), (-6,5,0,3),
      (783,5,1,0), (46,5,2,0), (-194,5,3,0), (-352,5,4,0), (-86,5,5,0), (-1551,6,0,0), (560,6,0,1),
      (-189,6,0,2), (-3,6,0,3), (-146,6,1,0), (898,6,2,0), (-366,6,3,0), (-595,6,4,0), (38,6,5,0),
      (-3873,7,0,0), (200,7,0,1), (6,7,0,2), (-519,7,1,0), (1192,7,2,0), (-298,7,3,0), (-362,7,4,0),
      (-18,7,5,0), (-5843,8,0,0), (520,8,0,1), (279,8,0,2), (-2340,8,1,0), (76,8,2,0), (391,8,3,0),
      (-402,8,4,0), (-88,8,5,0), (-6735,9,0,0), (738,9,0,1), (106,9,0,2), (61,9,0,3), (17,9,0,4),
      (-5349,9,1,0), (-332,9,2,0), (687,9,3,0), (-448,9,4,0), (18,9,5,0), (-7920,10,0,0), (253,10,0,1),
      (-126,10,0,2), (47,10,0,3), (-34,10,0,4), (-7640,10,1,0), (-2237,10,2,0), (-310,10,3,0),
      (39,10,4,0), (-8,10,5,0), (-7551,11,0,0), (308,11,0,1), (-276,11,0,2), (81,11,0,3), (17,11,0,4),
      (-8280,11,1,0), (-5129,11,2,0), (-629,11,3,0), (328,11,4,0), (-262,11,5,0), (-5488,12,0,0),
      (1697,12,0,1), (84,12,0,2), (-330,12,0,3), (-9291,12,1,0), (-7103,12,2,0), (-1488,12,3,0),
      (-196,12,4,0), (-166,12,5,0), (-3601,13,0,0), (1460,13,0,1), (-339,13,0,2), (-24,13,0,3),
      (-8327,13,1,0), (-7307,13,2,0), (-3334,13,3,0), (-378,13,4,0), (-70,13,5,0), (-2253,14,0,0),
      (1196,14,0,1), (54,14,0,2), (183,14,0,3), (-5779,14,1,0), (-7859,14,2,0), (-4553,14,3,0),
      (-587,14,4,0), (-250,14,5,0), (-759,15,0,0), (1492,15,0,1), (132,15,0,2), (-3586,15,1,0),
      (-6724,15,2,0), (-4401,15,3,0), (-1390,15,4,0), (-310,15,5,0), (1096,16,0,1), (270,16,0,2),
      (-2154,16,1,0), (-4480,16,2,0), (-4497,16,3,0), (-1904,16,4,0), (-132,16,5,0), (-462,17,0,2),
      (-660,17,1,0), (-2662,17,2,0), (-3957,17,3,0), (-1740,17,4,0), (-294,17,5,0), (-1554,18,2,0),
      (-2566,18,3,0), (-1689,18,4,0), (-422,18,5,0), (-450,19,2,0), (-1462,19,3,0), (-1526,19,4,0),
      (-338,19,5,0), (-867,20,3,0), (-964,20,4,0), (-287,20,5,0), (-300,21,3,0), (-531,21,4,0),
      (-342,21,5,0), (-319,22,4,0), (-217,22,5,0), (-125,23,4,0), (-114,23,5,0), (-76,24,5,0),
      (-44,25,5,0)]
  let a1 := (L1.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum
  have b1 := bound_table ht hz hw ht' hz' hw' L1 810 245
    (by dsimp only [L1]; decide +kernel) (by dsimp only [L1]; decide +kernel)
  have h_a1 := polynomial_table R term ad L1
  let L2 : List (ℤ × ℕ × ℕ × ℕ) := [(17,0,0,0), (9,0,0,1), (41,0,1,0), (-52,0,2,0), (-9,0,2,1), (104,1,0,0), (9,1,0,1), (20,1,1,0),
      (-6,1,1,1), (-107,1,2,0), (-12,1,2,1), (142,2,0,0), (9,2,0,1), (-26,2,1,0), (-39,2,2,0),
      (36,2,2,1), (117,3,0,0), (-8,3,0,1), (94,3,1,0), (205,3,2,0), (-18,3,2,1), (124,4,0,0),
      (300,4,1,0), (425,4,2,0), (14,4,2,1), (9,4,2,2), (101,5,0,0), (-66,5,0,1), (338,5,1,0),
      (54,5,1,1), (34,5,1,2), (492,5,2,0), (157,5,2,1), (11,6,0,0), (3,6,0,1), (285,6,1,0), (90,6,1,1),
      (-34,6,1,2), (662,6,2,0), (62,6,2,1), (-40,7,0,0), (63,7,0,1), (-2,7,1,0), (105,7,1,1),
      (581,7,2,0), (-149,7,2,1), (-68,7,2,2), (-100,8,0,0), (137,8,1,0), (-156,8,1,1), (287,8,2,0),
      (-69,8,2,1), (50,8,2,2), (-68,9,0,0), (-36,9,1,0), (-120,9,1,1), (-550,9,2,0), (-108,9,2,1),
      (-66,9,2,2), (256,10,0,0), (-60,10,1,0), (495,10,2,0), (-45,10,2,1), (69,10,2,2), (60,11,1,0),
      (424,11,2,0), (-108,11,2,1), (60,11,2,2), (564,12,1,0), (272,12,2,0), (-90,12,2,1), (-63,12,2,2),
      (512,13,2,0), (48,13,2,1), (1100,14,2,0), (486,14,2,1), (-384,15,2,1)]
  let a2 := (L2.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum
  have b2 := bound_table ht hz hw ht' hz' hw' L2 330 2760
    (by dsimp only [L2]; decide +kernel) (by dsimp only [L2]; decide +kernel)
  have h_a2 := polynomial_table R term ad L2
  let L3 : List (ℤ × ℕ × ℕ × ℕ) := [(-29,0,0,0), (-72,0,1,0), (-11,0,2,0), (-107,1,0,0), (-112,1,1,0), (-168,1,2,0), (-195,2,0,0),
      (-497,2,1,0), (-327,2,2,0), (-318,3,0,0), (-959,3,1,0), (-670,3,2,0), (-750,4,0,0), (-1311,4,1,0),
      (-1813,4,2,0), (-721,5,0,0), (-1755,5,1,0), (-2978,5,2,0), (-634,6,0,0), (-2405,6,1,0),
      (-3686,6,2,0), (-606,7,0,0), (-2020,7,1,0), (-4580,7,2,0), (-480,8,0,0), (-1558,8,1,0),
      (-5077,8,2,0), (-1206,9,1,0), (-3934,9,2,0), (-690,10,1,0), (-2758,10,2,0), (-1893,11,2,0),
      (-840,12,2,0)]
  let a3 := (L3.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum
  have b3 := bound_table ht hz hw ht' hz' hw' L3 4800 0
    (by dsimp only [L3]; decide +kernel) (by dsimp only [L3]; decide +kernel)
  have h_a3 := polynomial_table R term ad L3
  let L4 : List (ℤ × ℕ × ℕ × ℕ) := [(-22,0,0,0), (27,0,1,0), (17,0,1,1), (-21,1,0,0), (57,1,1,0), (70,2,1,0), (19,3,1,0)]
  let a4 := (L4.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum
  have b4 := bound_table ht hz hw ht' hz' hw' L4 2300 700
    (by dsimp only [L4]; decide +kernel) (by dsimp only [L4]; decide +kernel)
  have h_a4 := polynomial_table R term ad L4
  let L5 : List (ℤ × ℕ × ℕ × ℕ) := [(-12,0,0,0), (-9,0,1,0), (-22,1,0,0), (-115,1,1,0), (-47,2,0,0), (-144,2,1,0), (-64,3,0,0),
      (-163,3,1,0), (-203,4,1,0), (-205,5,1,0)]
  let a5 := (L5.map (fun e => (e.1:ℚ) * t^e.2.1 * z^e.2.2.1 * w^e.2.2.2)).sum
  have b5 := bound_table ht hz hw ht' hz' hw' L5 1500 0
    (by dsimp only [L5]; decide +kernel) (by dsimp only [L5]; decide +kernel)
  have h_a5 := polynomial_table R term ad L5
  have hQ := (mu (mu (pw T 5) Z) (ad (ad (ad (ad (ad (mu (mu (pw Z 6) W) h_a0) (mu (mu T (pw Z 5)) h_a1)) (mu (mu
      (mu T (pw Z 2)) W) h_a2)) (mu (mu (pw T 2) (pw Z 2)) h_a3)) (mu (mu (pw T 2) W) h_a4)) (mu (pw
      T 3) h_a5)))
  have hpq := sb h_P hQ
  have hval := eq hpq (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨a0,a1,a2,a3,a4,a5,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,sub_eq_zero.mp hval⟩
  all_goals first | exact b0.1 | exact b0.2 | exact b1.1 | exact b1.2 | exact b2.1 | exact b2.2
                  | exact b3.1 | exact b3.2 | exact b4.1 | exact b4.2 | exact b5.1 | exact b5.2

-- The cross term gd - JH is positive and divisible by four.

lemma residual_four {p q r s : ℤ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (hs : Odd s) :
    let d := p-q-1
    let g := d*r - (q+1)*(p-1)
    let J := p*q*r*s - (q+1)*(p-1)*(r-1)*(s-1)
    let H := q*(1+r+r^2+r^3+r^4)*p*s - (q+1)*r^4*(p-1)*(s-1)
    4 ∣ g*d - J*H := by
  intro d g J H
  have e : ∀ x : ℤ, Odd x → (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
    rintro x ⟨k,rfl⟩
    push_cast
    exact (show ∀ z : ZMod 4, 2*z+1 = 1 ∨ 2*z+1 = 3 by decide) k
  change ((4:ℕ):ℤ) ∣ g*d - J*H
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  dsimp only [g,d,J,H]
  push_cast
  rcases e p hp with h|h <;> rcases e q hq with h'|h' <;>
    rcases e r hr with h''|h'' <;> rcases e s hs with h'''|h''' <;>
    rw [h,h',h'',h'''] <;> decide

set_option maxHeartbeats 900000 in
lemma residual_lower_bound {p r s P g d J D H F : ℤ}
    (hp : 15 ≤ p) (hr : p < r) (hs : r < s) (hP : 0 < P)
    (hg : 3 ≤ g) (hd : 0 < d) (hj : 0 < J) (hD : 0 < D) (hh : 0 < H)
    (hgp : r ≤ g*p) (hdr : 2*d + 1 < r) (hgs : g*s < p^2*r)
    (hjs : 5*J*r^4 < 6*P*s) (hH : 3*H < P) (hD' : D*p^9 < r^4*s^2)
    (hd' : d * (r - 1) = P + g) (hgd : g < d)
    (hj' : J = P*r - g*(s-1)) (hF : 4 ∣ F)
    (he : F*(s+1) = g*(P+2*d-H)-J*(d+D)) :
    4 ≤ F ∧ 4 * (r-2) * (s^2-1) < P^2 * r^2 := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hg0 : 0 < g := by omega
  have hJd : 5 * J * d < g * P := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ g * r^4 by positivity)
    have h1 : 5 * J * r^4 * (g*d) < 6 * P * (p^2*r) * d := by
      calc
        5 * J * r^4 * (g*d) < 6 * P * s * (g*d) := by gcongr
        _ = 6 * P * (g*s) * d := by ring
        _ ≤ _ := by gcongr
    have h2 : (3:ℤ)^2 * P * p^2 * r * d ≤ g^2 * P * r^2 * r * r := by gcongr; omega
    linarith only [h1,h2,show 0 < P * p^2 * r * d by positivity]
  have hs' : s < p ^ 3 := by
    apply lt_of_mul_lt_mul_left _ hg0.le
    linarith only [hgs,mul_le_mul_of_nonneg_left hgp (sq_nonneg p)]
  have hJD : 5 * J * D < 2 * g * P := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p ^ 9 * r ^ 4 by positivity)
    have h1 : 5 * J * r^4 * (D*p^9) < 6 * P * s * (r^4*s^2) := by gcongr
    have h2 : 3 * P * r^4 * s^3 ≤ g * P * r^4 * (p^3)^3 := by gcongr
    linarith only [h1,h2]
  have h0 : 0 < F := by
    apply pos_of_mul_pos_left _ (show 0 ≤ s+1 by omega)
    linarith only [he,hJd,hJD,mul_lt_mul_of_pos_left hH hg0,mul_pos hg0 hd,mul_pos hg0 hP]
  refine ⟨by obtain ⟨k,hk⟩ := hF; omega,?_⟩
  have hup : F * (s+1) < g * (P+2*d) := by
    linarith only [he,mul_pos hg0 hh,mul_pos hj hd,mul_pos hj hD]
  have h1 : F * (s+1) * (s-1) < P * r * (P + 2*d) := by
    calc
      F * (s+1) * (s-1) < g * (P+2*d) * (s-1) := by gcongr; omega
      _ = g * (s-1) * (P+2*d) := by ring
      _ ≤ P * r * (P+2*d) := mul_le_mul_of_nonneg_right (by linarith only [hj',hj]) (by omega)
  have h2 : (P+2*d) * (r-2) ≤ P * r := by linarith only [hd',hgd]
  have h4 : 4 ≤ F := by obtain ⟨k,hk⟩ := hF; omega
  have hu : 4 * (s+1) * (s-1) ≤ F * (s+1) * (s-1) := by gcongr; omega
  linarith only [mul_lt_mul_of_pos_right h1 (show 0 < r-2 by omega),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ r-2 by omega),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ P * r by positivity)]

lemma bound_weighted_power {a b W : ℚ} (ha : 0 < a) (_hb : 0 < b)
    (h : a * (1+b) ≤ 1) (hW : 13 * W ≤ 14 * a^6 * b) :
    W ≤ 73/1000 ∧ (5/8 < a ∨ W ≤ 21/500) := by
  have ht : 13*W ≤ 14*a^5*(1-a) := by
    linarith only [hW,mul_le_mul_of_nonneg_left h (show 0 ≤ a^5 by positivity)]
  constructor
  · have h1 : 46656*a^5*(1-a) ≤ 3125 := by
      have h2 : 0 ≤ (6*a-5)^2 * (1296*a^4+864*a^3+540*a^2+300*a+125) := by positivity
      linarith only [h2]
    linarith only [ht,h1]
  · by_cases hu : 5/8 < a
    · exact Or.inl hu
    have h1 : a^4 ≤ (5/8:ℚ)^4 := by gcongr; linarith only [hu]
    have h2 : a * (1-a) ≤ 1/4 := by nlinarith only [sq_nonneg (2*a-1)]
    have h3 : a^4 * (a*(1-a)) ≤ (5/8:ℚ)^4 * (1/4) := by
      apply mul_le_mul h1 h2 (mul_nonneg ha.le (by linarith only [hu])) (by positivity)
    exact Or.inr (by linarith only [ht,h3])

set_option maxHeartbeats 800000 in
lemma normalize_sizes {x a b U W T r : ℚ}
    (hr : 15 ≤ r) (ha : 0 < a) (hb : 0 < b) (h : a * (1+b) ≤ 1)
    (hx : x = a*b^2) (hu : 0 < U) (ht : 0 < T)
    (hW : 13 * W ≤ 14*a^6*b) (hxW : x^3 ≤ W*U)
    (hU : 4 * (r-3) * U ≤ r) (hT : 5*T ≤ 6) (hT' : (r-1)*T ≤ r)
    (he : U*x^4*T^2*r = 1) :
    x ≤ 23/100 ∧ U ≤ 13/50 ∧ W ≤ 73/1000 ∧ T ≤ 101/100 ∧ 512 ≤ r := by
  have hr0 : 0 < r := by linarith only [hr]
  have hx0 : 0 < x := hx.symm ▸ by positivity
  obtain ⟨hw,hor⟩ := bound_weighted_power ha hb h hW
  have hu' : U ≤ 1/3 := by
    apply le_of_mul_le_mul_left _ (show 0 < r-3 by linarith only [hr])
    linarith only [hr,hU]
  have hx1 : x ≤ 3/10 := by
    by_contra! hn
    have h1 : (3/10:ℚ)^3 ≤ x^3 := by gcongr
    linarith only [h1,hxW,mul_le_mul_of_nonneg_right hw hu.le,hu']
  have hr1 : 200 ≤ r := by
    have ht' : T ≤ 6/5 := by linarith only [hT]
    have h1 : U*x^4*T^2*r ≤ (1/3)*(3/10)^4*(6/5)^2*r := by gcongr
    linarith only [h1,he]
  have hU' : U ≤ 13/50 := by
    apply le_of_mul_le_mul_left _ (show 0 < r-3 by linarith only [hr])
    linarith only [hU,hr1]
  have hT1 : T ≤ 101/100 := by
    apply le_of_mul_le_mul_left _ (show 0 < r-1 by linarith only [hr])
    linarith only [hT',hr1]
  have hx2 : x ≤ 23/100 := by
    rcases hor with h1|h1
    · have hb' : b ≤ 3/5 := by
        linarith only [h,h1,mul_lt_mul_of_pos_right h1 hb]
      linarith only [hx,h,hb',mul_le_mul_of_nonneg_right h hb.le,
        mul_lt_mul_of_pos_right h1 hb]
    · by_contra! hn
      have h2 : (23/100:ℚ)^3 ≤ x^3 := by gcongr
      linarith only [hxW,h2,mul_le_mul_of_nonneg_right h1 hu.le,hU']
  refine ⟨hx2,hU',hw,hT1,?_⟩
  have h1 : U*x^4*T^2*r ≤ (13/50)*(23/100)^4*(101/100)^2*r := by gcongr
  linarith only [h1,he]

lemma two_sided_term {c a b k K : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hK : k ≤ K)
    (hl : -a ≤ c) (hu : c ≤ b) :
    -(K*a) ≤ k * c ∧ k * c ≤ K*b := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hk,mul_le_mul_of_nonneg_right hK ha]
  · exact mul_le_mul_of_nonneg_left hu hk |>.trans (mul_le_mul_of_nonneg_right hK hb)

set_option maxHeartbeats 600000 in
lemma certificate_interval {x U V W T a b c d e f : ℚ}
    (hx : 0 < x) (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (ht : 0 < T)
    (hx' : x ≤ 23/100) (hu' : U ≤ 13/50) (hv' : V ≤ W) (hw' : W ≤ 73/1000)
    (ht' : T ≤ 101/100)
    (ha : -155/100 ≤ a) (ha' : a ≤ 105/100)
    (hb : -810/100 ≤ b) (hb' : b ≤ 245/100)
    (hc : -330/100 ≤ c) (hc' : c ≤ 2760/100)
    (hd : -4800/100 ≤ d) (hd' : d ≤ 0/100)
    (he : -2300/100 ≤ e) (he' : e ≤ 700/100)
    (hf : -1500/100 ≤ f) (hf' : f ≤ 0/100) :
    |W*T^2*a + V*T*b + W*U*c + x^4*d + x^2*W*U^2*e + x^6*U*f| < 1 := by
  have hv1 := hv'.trans hw'
  rw [neg_div] at ha hb hc hd he hf
  have h1 := two_sided_term (by norm_num) (by norm_num) (by positivity)
    (show W*T^2 ≤ 73/1000*(101/100)^2 by gcongr) ha ha'
  have h2 := two_sided_term (by norm_num) (by norm_num) (by positivity)
    (show V*T ≤ 73/1000*(101/100) by gcongr) hb hb'
  have h3 := two_sided_term (by norm_num) (by norm_num) (by positivity)
    (show W*U ≤ 73/1000*(13/50) by gcongr) hc hc'
  have h4 := two_sided_term (by norm_num) (by norm_num) (by positivity)
    (show x^4 ≤ (23/100)^4 by gcongr) hd hd'
  have h5 := two_sided_term (by norm_num) (by norm_num) (by positivity)
    (show x^2*W*U^2 ≤ (23/100)^2*(73/1000)*(13/50)^2 by gcongr) he he'
  have h6 := two_sided_term (by norm_num) (by norm_num) (by positivity)
    (show x^6*U ≤ (23/100)^6*(13/50) by gcongr) hf hf'
  rw [abs_lt]
  constructor <;> linarith only [h1.1,h2.1,h3.1,h4.1,h5.1,h6.1,h1.2,h2.2,h3.2,h4.2,h5.2,h6.2]

set_option maxHeartbeats 1300000 in
lemma primary_scaling {P r s d g J D H x t z w : ℚ}
    (hr : 1 < r) (hs : 1 < s) (hp : 0 < P)
    (hd : d * (r - 1) = P + g) (hj : J = P * r - g * (s - 1))
    (he : J * r ^ 4 = P * s + (r - 1) * H)
    (he' : H * s ^ 2 = P * (1 + r + r^2 + r^3 + r^4) + (s - 1) * D)
    (hx : x = P/r^2) (ht : t = 1/r) (hz : z = r^2/s) (hw : w = D*t/x) :
    let B := 1+t+t^2+t^3+t^4
    let a := t^2*z
    let h := z^2*B + w*z*t^3*(1-a)
    let j := 1 + z*t*(1-t)*h
    let G := z*(1+a) - t^3*(1+a+a^2) - w*t^7*z^2*(1-t)
    let E := 1 + t + t^2 + t^3 + t*z*(1+a)*B - w*z^2*t^8
    h = t^2*H/x ∧ j = z*J/x ∧ G = t*g/x ∧ E = t*d/x := by
  have hr0 : 0 < r := by linarith only [hr]
  have hs0 : 0 < s := by linarith only [hs]
  have hG : g * (r^4*s^2) =
      P*r^5*(s+1) - P*(s^2+s+1) - (r-1)*D := by
    apply mul_left_cancel₀ (show s-1 ≠ 0 by linarith only [hs])
    linear_combination r^4*s^2*hj - s^2*he - (r-1)*he'
  have hE : d * (r^4*s^2) =
      P*((1+r+r^2+r^3)*s^2 + (1+r+r^2+r^3+r^4)*(s+1))-D := by
    apply mul_left_cancel₀ (show r-1 ≠ 0 by linarith only [hr])
    linear_combination r^4*s^2*hd + hG
  intro B a h j G E
  have hh : h = t^2*H/x := by
    dsimp only [h,B,a]
    rw [hw,hx,ht,hz,(eq_div_iff (show s^2 ≠ 0 by positivity)).mpr he']
    field_simp
    ring
  refine ⟨hh,?_,?_,?_⟩
  · dsimp only [j]
    rw [hh,hx,ht,hz,(eq_div_iff (show r^4 ≠ 0 by positivity)).mpr he]
    field_simp
  · dsimp only [G,a]
    rw [hw,hx,ht,hz,(eq_div_iff (show r^4*s^2 ≠ 0 by positivity)).mpr hG]
    field_simp
  · dsimp only [E,B,a]
    rw [hw,hx,ht,hz,(eq_div_iff (show r^4*s^2 ≠ 0 by positivity)).mpr hE]
    field_simp
    ring

lemma secondary_scaling {r d g J H x t z : ℚ}
    (hr : t*r=1) (hx : 0 < x) :
    let G := t*g/x
    let E := t*d/x
    let h := t^2*H/x
    let j := z*J/x
    z*E^2-(1+2*t)*G*j = t^2*z*(d^2-(r+2)*g*J)/x^2 ∧
    E*h-(1+2*t)*G^2 = t^3*(d*H-(r+2)*g^2)/x^2 ∧
    z*G*E-j*h = t^2*z*(g*d-J*H)/x^2 := by
  intro G E h j
  dsimp only [G,E,h,j]
  constructor
  · field_simp
    linear_combination t*z*g*J*hr
  constructor
  · field_simp
    linear_combination t^2*g^2*hr
  · field_simp

-- The integer to be estimated is odd.

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
lemma unscale_quartic {r t z x d g J H D L l F : ℚ} (ht : 0 < t) (hx : 0 < x)
    (hr : t*r=1) :
    let V := -9 * d * D * F + 134 * d ^ 2 * F + 114 * H * d * F - 108 * l * F + 15 * l * r * F - 86 * l * d ^ 2 -
        l * H * d + 33 * l ^ 2 - 18 * l ^ 2 * r + 6 * L * F - 9 * L * r * F + 26 * L * d * D - 9 * L
        * d * r * D - 131 * L * d ^ 2 + 48 * L * H * d - 14 * L * l + 21 * L * l * r + 186 * L ^ 2 -
        44 * L ^ 2 * r - 17 * J * D * F + 513 * J * d * F + 113 * J * l * d - 21 * J * L * D + J * L
        * d - 30 * J ^ 2 * F + J ^ 2 * r * F + 519 * J ^ 2 * l + 64 * J ^ 2 * l * r - 125 * g * d *
        F + 18 * g * d ^ 2 * D - 15 * g * H * F + 18 * g * l * H - 85 * g * L * H + 128 * g * J * F
        + 27 * g * J * d * D - 74 * g * J * l + 9 * g * J ^ 2 * D - 216 * g ^ 2 * F + 103 * g ^ 2 *
        l - 43 * g ^ 2 * J * D + 198 * g ^ 2 * J * d + 198 * g ^ 2 * J ^ 2 - 9 * g ^ 3 * D - 10 * g
        ^ 3 * d + g ^ 3 * H + 43 * g ^ 3 * J + 17 * g ^ 4
    let w := D*t/x
    let d := t*d/x
    let g := t*g/x
    let J := z*J/x
    let H := t^2*H/x
    let L := t^2*z*L/x^2
    let l := t^3*l/x^2
    let F := t^2*z*F/x^2
    let v0 := ((((((((((134 : ℚ) * ((((t ^ 3) * (z ^ 2)) * (d ^ 2)) * F)) + ((114 : ℚ) * (((((t ^ 2) * (z ^ 2)) *
      H) * d) * F))) + ((15 : ℚ) * (((t * (z ^ 2)) * l) * F))) + ((33 : ℚ) * ((t * (z ^ 3)) * (l ^
      2)))) + ((6 : ℚ) * ((((t ^ 3) * z) * L) * F))) + ((26 : ℚ) * (((((t ^ 3) * (z ^ 2)) * L) * d)
      * w))) + ((48 : ℚ) * (((((t ^ 2) * (z ^ 2)) * L) * H) * d))) + ((21 : ℚ) * (((t * (z ^ 2)) *
      L) * l))) + ((186 : ℚ) * (((t ^ 3) * z) * (L ^ 2))))
    let v1 := ((((((((((513 : ℚ) * (((((t ^ 4) * z) * J) * d) * F)) + ((113 : ℚ) * (((((t ^ 3) * (z ^ 2)) * J) *
      l) * d))) + (((((t ^ 4) * z) * J) * L) * d)) + (((t ^ 4) * (J ^ 2)) * F)) + ((519 : ℚ) * ((((t
      ^ 4) * z) * (J ^ 2)) * l))) + ((64 : ℚ) * ((((t ^ 3) * z) * (J ^ 2)) * l))) + ((18 : ℚ) *
      (((((t ^ 3) * (z ^ 3)) * g) * (d ^ 2)) * w))) + ((18 : ℚ) * ((((t * (z ^ 3)) * g) * l) * H)))
      + ((128 : ℚ) * (((((t ^ 4) * z) * g) * J) * F)))
    let v2 := ((((((((((27 : ℚ) * ((((((t ^ 4) * (z ^ 2)) * g) * J) * d) * w)) + ((9 : ℚ) * (((((t ^ 5) * z) * g)
      * (J ^ 2)) * w))) + ((103 : ℚ) * ((((t ^ 2) * (z ^ 3)) * (g ^ 2)) * l))) + ((198 : ℚ) * (((((t
      ^ 4) * (z ^ 2)) * (g ^ 2)) * J) * d))) + ((198 : ℚ) * ((((t ^ 5) * z) * (g ^ 2)) * (J ^ 2))))
      + ((((t ^ 2) * (z ^ 3)) * (g ^ 3)) * H)) + ((43 : ℚ) * ((((t ^ 4) * (z ^ 2)) * (g ^ 3)) * J)))
      + ((17 : ℚ) * (((t ^ 3) * (z ^ 3)) * (g ^ 4)))) - ((9 : ℚ) * (((((t ^ 3) * (z ^ 2)) * d) * w)
      * F)))
    let v3 := ((((((((((0 : ℚ) - ((108 : ℚ) * ((((t ^ 2) * (z ^ 2)) * l) * F))) - ((86 : ℚ) * ((((t ^ 2) * (z ^
      3)) * l) * (d ^ 2)))) - ((((t * (z ^ 3)) * l) * H) * d)) - ((18 : ℚ) * ((z ^ 3) * (l ^ 2)))) -
      ((9 : ℚ) * ((((t ^ 2) * z) * L) * F))) - ((9 : ℚ) * (((((t ^ 2) * (z ^ 2)) * L) * d) * w))) -
      ((131 : ℚ) * ((((t ^ 3) * (z ^ 2)) * L) * (d ^ 2)))) - ((14 : ℚ) * ((((t ^ 2) * (z ^ 2)) * L)
      * l))) - ((44 : ℚ) * (((t ^ 2) * z) * (L ^ 2))))
    let v4 := ((((((((((0 : ℚ) - ((17 : ℚ) * (((((t ^ 4) * z) * J) * w) * F))) - ((21 : ℚ) * (((((t ^ 4) * z) * J)
      * L) * w))) - ((30 : ℚ) * (((t ^ 5) * (J ^ 2)) * F))) - ((125 : ℚ) * (((((t ^ 3) * (z ^ 2)) *
      g) * d) * F))) - ((15 : ℚ) * (((((t ^ 2) * (z ^ 2)) * g) * H) * F))) - ((85 : ℚ) * (((((t ^ 2)
      * (z ^ 2)) * g) * L) * H))) - ((74 : ℚ) * (((((t ^ 3) * (z ^ 2)) * g) * J) * l))) - ((216 : ℚ)
      * ((((t ^ 3) * (z ^ 2)) * (g ^ 2)) * F))) - ((43 : ℚ) * (((((t ^ 4) * (z ^ 2)) * (g ^ 2)) * J)
      * w)))
    let v5 := (((0 : ℚ) - ((9 : ℚ) * ((((t ^ 3) * (z ^ 3)) * (g ^ 3)) * w))) - ((10 : ℚ) * ((((t ^ 3) * (z ^ 3)) *
      (g ^ 3)) * d)))
    let P := (((((v0 + v1) + v2) + v3) + v4) + v5)
    P = t^7*z^3*V/x^4 := by
  dsimp only
  rw [show r=1/t by apply (eq_div_iff ht.ne').mpr; linarith only [hr]]
  field_simp
  ring

set_option maxHeartbeats 2200000 in
lemma nonzero_quartic {r d g J H D L l F : ℤ}
    (hr : Odd r) (hd : Odd d) (hg : Odd g) (hj : Odd J) (hh : Odd H) (hD : Odd D)
    (hL : Even L) (hl : Even l) (hF : Even F) :
    let V : ℤ := -9 * d * D * F + 134 * d ^ 2 * F + 114 * H * d * F - 108 * l * F + 15 * l * r * F - 86 * l * d ^ 2 -
        l * H * d + 33 * l ^ 2 - 18 * l ^ 2 * r + 6 * L * F - 9 * L * r * F + 26 * L * d * D - 9 * L
        * d * r * D - 131 * L * d ^ 2 + 48 * L * H * d - 14 * L * l + 21 * L * l * r + 186 * L ^ 2 -
        44 * L ^ 2 * r - 17 * J * D * F + 513 * J * d * F + 113 * J * l * d - 21 * J * L * D + J * L
        * d - 30 * J ^ 2 * F + J ^ 2 * r * F + 519 * J ^ 2 * l + 64 * J ^ 2 * l * r - 125 * g * d *
        F + 18 * g * d ^ 2 * D - 15 * g * H * F + 18 * g * l * H - 85 * g * L * H + 128 * g * J * F
        + 27 * g * J * d * D - 74 * g * J * l + 9 * g * J ^ 2 * D - 216 * g ^ 2 * F + 103 * g ^ 2 *
        l - 43 * g ^ 2 * J * D + 198 * g ^ 2 * J * d + 198 * g ^ 2 * J ^ 2 - 9 * g ^ 3 * D - 10 * g
        ^ 3 * d + g ^ 3 * H + 43 * g ^ 3 * J + 17 * g ^ 4
    1 ≤ |(V:ℚ)| := by
  intro V
  have co : ∀ a : ℤ, Odd a → (a:ZMod 2) = 1 := by
    rintro a ⟨k,rfl⟩
    push_cast
    exact (show ∀ u : ZMod 2, 2*u+1 = 1 by decide) k
  have ce : ∀ a : ℤ, Even a → (a:ZMod 2) = 0 := by
    rintro a ⟨k,rfl⟩
    push_cast
    exact (show ∀ u : ZMod 2, u+u = 0 by decide) k
  have hv : (V:ZMod 2) = 1 := by
    dsimp only [V]
    push_cast
    rw [co _ hr,co _ hd,co _ hg,co _ hj,co _ hh,co _ hD,ce _ hL,ce _ hl,ce _ hF]
    decide
  have hn : V ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hv
    exact zero_ne_one hv
  have hl : (1:ℤ) ≤ |V| := abs_pos.mpr hn
  exact_mod_cast hl

lemma control_parameters {x U V W T t z w D : ℚ}
    (hx : 0 < x) (ht : 0 < t) (hz : 0 < z) (hD : 0 < D)
    (hT : T=z/x) (hU : U=t/(x^2*z^2)) (hV : V=x^3/U) (hW : W=D*V) (hw : w=D*t/x)
    (hx' : x ≤ 23/100) (hu : U ≤ 13/50) (hW' : W ≤ 73/1000)
    (hT' : T ≤ 101/100) :
    z ≤ 1/4 ∧ w ≤ 1/128 := by
  have hu0 : 0 < U := hU.symm ▸ by positivity
  have ht0 : 0 < T := hT.symm ▸ by positivity
  have hw0 : 0 < W := by rw [hW,hV]; positivity
  have he : w = W*U^2*T^2 := by
    rw [hw,hW,hV,hU,hT]
    field_simp
  constructor
  · calc
      z = x*T := by rw [hT]; field_simp
      _ ≤ 23/100*(101/100) := by gcongr
      _ ≤ 1/4 := by norm_num
  · calc
      w = W*U^2*T^2 := he
      _ ≤ 73/1000*(13/50)^2*(101/100)^2 := by gcongr
      _ ≤ 1/128 := by norm_num

lemma invert_quartic {x U V W T t z w D a b c d e f K : ℚ}
    (hx : 0 < x) (ht : 0 < t) (hz : 0 < z)
    (hT : T=z/x) (hU : U=t/(x^2*z^2)) (hV : V=x^3/U) (hW : W=D*V) (hw : w=D*t/x)
    (he : t^7*z^3*K/x^4 = t^5*z * (z^6*w*a+t*z^5*b+t*z^2*w*c+t^2*z^2*d+t^2*w*e+t^3*f)) :
    K = W*T^2*a + V*T*b + W*U*c + x^4*d + x^2*W*U^2*e + x^6*U*f := by
  apply mul_left_cancel₀ (show t^7*z^3 ≠ 0 by positivity)
  apply (div_left_inj' (show x^4 ≠ 0 by positivity)).mp
  rw [he,hw,hW,hV,hU,hT]
  field_simp

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 18000 in
lemma exclude_quartic {P r s d g J D H x t z w T U V W : ℚ}
    (hr : 1 < r) (hs : 1 < s) (hp : 0 < P) (hD : 1 ≤ D)
    (hd : d * (r - 1) = P + g) (hj : J = P * r - g * (s - 1))
    (he : J * r ^ 4 = P * s + (r - 1) * H)
    (he' : H * s ^ 2 = P * (1 + r + r^2 + r^3 + r^4) + (s - 1) * D)
    (hx : x = P/r^2) (ht : t = 1/r) (hz : z = r^2/s) (hw : w = D*t/x)
    (hT : T=z/x) (hU : U=t/(x^2*z^2)) (hV : V=x^3/U) (hW : W=D*V)
    (hX : x ≤ 23/100) (hu : U ≤ 13/50) (hW' : W ≤ 73/1000)
    (hT' : T ≤ 101/100) (ht' : t ≤ 1/512) :
    let L := d^2-(r+2)*g*J
    let l := d*H-(r+2)*g^2
    let F := g*d-J*H
    let K := -9 * d * D * F + 134 * d ^ 2 * F + 114 * H * d * F - 108 * l * F + 15 * l * r * F - 86 * l * d ^ 2 -
        l * H * d + 33 * l ^ 2 - 18 * l ^ 2 * r + 6 * L * F - 9 * L * r * F + 26 * L * d * D - 9 * L
        * d * r * D - 131 * L * d ^ 2 + 48 * L * H * d - 14 * L * l + 21 * L * l * r + 186 * L ^ 2 -
        44 * L ^ 2 * r - 17 * J * D * F + 513 * J * d * F + 113 * J * l * d - 21 * J * L * D + J * L
        * d - 30 * J ^ 2 * F + J ^ 2 * r * F + 519 * J ^ 2 * l + 64 * J ^ 2 * l * r - 125 * g * d *
        F + 18 * g * d ^ 2 * D - 15 * g * H * F + 18 * g * l * H - 85 * g * L * H + 128 * g * J * F
        + 27 * g * J * d * D - 74 * g * J * l + 9 * g * J ^ 2 * D - 216 * g ^ 2 * F + 103 * g ^ 2 *
        l - 43 * g ^ 2 * J * D + 198 * g ^ 2 * J * d + 198 * g ^ 2 * J ^ 2 - 9 * g ^ 3 * D - 10 * g
        ^ 3 * d + g ^ 3 * H + 43 * g ^ 3 * J + 17 * g ^ 4
    |K| < 1 := by
  intro L l F K
  have hr0 : 0 < r := by linarith only [hr]
  have hs0 : 0 < s := by linarith only [hs]
  have hD0 : 0 < D := by linarith only [hD]
  have ht0 : 0 < t := ht.symm ▸ by positivity
  have hz0 : 0 < z := hz.symm ▸ by positivity
  have hx0 : 0 < x := hx.symm ▸ by positivity
  have hw0 : 0 < w := hw.symm ▸ by positivity
  have hT0 : 0 < T := hT.symm ▸ by positivity
  have hu0 : 0 < U := hU.symm ▸ by positivity
  have hv0 : 0 < V := hV.symm ▸ by positivity
  have hW0 : 0 < W := hW.symm ▸ by positivity
  have hvw : V ≤ W := by rw [hW]; exact le_mul_of_one_le_left hv0.le hD
  obtain ⟨hz',hw'⟩ := control_parameters hx0 ht0 hz0 hD0 hT hU hV hW hw hX hu hW' hT'
  have htr : t*r=1 := by rw [ht]; field_simp
  obtain ⟨a,b,c,d₀,e,f,ha,ha',hb,hb',hc,hc',hd₀,hd₀',he₀,he₀',hf,hf',hcert⟩ :=
    scaled_certificate ht0.le hz0.le hw0.le ht' hz' hw'
  obtain ⟨h1,h2,h3,h4⟩ := primary_scaling hr hs hp hd hj he he' hx ht hz hw
  obtain ⟨h5,h6,h7⟩ := secondary_scaling (d := d) (g := g) (J := J) (H := H)
    (z := z) htr hx0
  rw [h2,h1,h3,h4,h5,h6,h7] at hcert
  have hc'₀ := unscale_quartic (z := z) (d := d) (g := g) (J := J) (H := H)
    (D := D) (L := L) (l := l) (F := F) ht0 hx0 htr
  rw [hw] at hcert
  have hk : t^7*z^3*K/x^4 =
      t^5*z*(z^6*(D*t/x)*a+t*z^5*b+t*z^2*(D*t/x)*c+t^2*z^2*d₀+t^2*(D*t/x)*e+t^3*f) :=
    hc'₀.symm.trans hcert
  have heq := invert_quartic hx0 ht0 hz0 hT hU hV hW rfl hk
  rw [heq]
  exact certificate_interval hx0 hu0 hv0 hW0 hT0 hX hu hvw hW' hT'
    ha ha' hb hb' hc hc' hd₀ hd₀' he₀ he₀' hf hf'

set_option maxHeartbeats 1600000 in
lemma initial_scaling {p q r s d g J H D : ℚ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r^2 < s) (hr15 : 15 ≤ r)
    (hD : 1 ≤ D) (hj : 1 ≤ J)
    (hD' : D*p^10 < (q+1)*r^4*s^2)
    (hq' : q*(p*r+p*s+r*s) < p*r*s)
    (hH : 3*H < p*q) (h3 : 5*J*r^4 < 6*(p*q)*s)
    (h4 : 4*(r-2)*(s^2-1) < (p*q)^2*r^2)
    (hd : d * (r - 1) = p*q + g) (hJ : J = p*q*r - g*(s-1))
    (he : J*r^4 = p*q*s + (r-1)*H)
    (he' : H*s^2 = p*q*(1+r+r^2+r^3+r^4) + (s-1)*D) :
    let L := d^2-(r+2)*g*J
    let l := d*H-(r+2)*g^2
    let F := g*d-J*H
    let K := -9 * d * D * F + 134 * d ^ 2 * F + 114 * H * d * F - 108 * l * F + 15 * l * r * F - 86 * l * d ^ 2 -
        l * H * d + 33 * l ^ 2 - 18 * l ^ 2 * r + 6 * L * F - 9 * L * r * F + 26 * L * d * D - 9 * L
        * d * r * D - 131 * L * d ^ 2 + 48 * L * H * d - 14 * L * l + 21 * L * l * r + 186 * L ^ 2 -
        44 * L ^ 2 * r - 17 * J * D * F + 513 * J * d * F + 113 * J * l * d - 21 * J * L * D + J * L
        * d - 30 * J ^ 2 * F + J ^ 2 * r * F + 519 * J ^ 2 * l + 64 * J ^ 2 * l * r - 125 * g * d *
        F + 18 * g * d ^ 2 * D - 15 * g * H * F + 18 * g * l * H - 85 * g * L * H + 128 * g * J * F
        + 27 * g * J * d * D - 74 * g * J * l + 9 * g * J ^ 2 * D - 216 * g ^ 2 * F + 103 * g ^ 2 *
        l - 43 * g ^ 2 * J * D + 198 * g ^ 2 * J * d + 198 * g ^ 2 * J ^ 2 - 9 * g ^ 3 * D - 10 * g
        ^ 3 * d + g ^ 3 * H + 43 * g ^ 3 * J + 17 * g ^ 4
    |K| < 1 := by
  intro L l F K
  have hr0 : 0 < r := by linarith only [hr15]
  have hp0 : 0 < p := by linarith only [hp,hq]
  have hq0 : 0 < q := by linarith only [hq]
  have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  have h1 : 1 < r := by linarith only [hr15]
  have h2 : 1 < s := by nlinarith only [hs,hr15]
  let a := q/p
  let b := p/r
  let x := p*q/r^2
  let t := 1/r
  let z := r^2/s
  let T := z/x
  let U := t/(x^2*z^2)
  let V := x^3/U
  let W := D*V
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hx : 0 < x := by dsimp only [x]; positivity
  have hu : 0 < U := by dsimp only [U,t,z]; positivity
  have ht : 0 < T := by dsimp only [T,z]; positivity
  have ht' : T = r^4/(p*q*s) := by dsimp only [T,z,x]; field_simp
  have hu' : U = s^2/((p*q)^2*r) := by dsimp only [U,t,z,x]; field_simp
  have hw' : W = D*(p*q)^5/(r^5*s^2) := by
    dsimp only [W,V]
    rw [hu']
    dsimp only [x]
    field_simp
  have hab : a*(1+b) ≤ 1 := by
    dsimp only [a,b]
    field_simp
    apply le_of_mul_le_mul_right _ hs0
    linarith only [hq',mul_pos hq0 (mul_pos hp0 hr0)]
  have hW : 13*W ≤ 14*a^6*b := by
    rw [hw']
    dsimp only [a,b]
    field_simp
    have h1 : 13*(D*p^10) < 14*q*r^4*s^2 := by
      linarith only [hD',mul_le_mul_of_nonneg_right hq (show 0 ≤ r^4*s^2 by positivity)]
    linarith only [h1]
  have hxW : x^3 ≤ W*U := by
    dsimp only [W,V]
    rw [mul_assoc,div_mul_cancel₀ _ hu.ne']
    exact le_mul_of_one_le_left (by positivity) hD
  have hU : 4*(r-3)*U ≤ r := by
    rw [hu']
    field_simp
    have h : r-2 ≤ s^2 := by nlinarith only [hs,hr15,h2]
    linarith only [h4,h]
  have hT : 5*T ≤ 6 := by
    rw [ht']
    field_simp
    linarith only [h3,mul_le_mul_of_nonneg_right hj (show 0 ≤ r^4 by positivity)]
  have hT1 : (r-1)*T ≤ r := by
    rw [ht']
    field_simp
    have hn : (r-1)*H ≤ r * (p*q) := by
      linarith only [mul_lt_mul_of_pos_left hH (show 0 < r-1 by linarith only [h1]),
        mul_pos hp0 hq0,mul_pos hr0 (mul_pos hp0 hq0)]
    have h₁ : r^4 ≤ p*q*s + r*(p*q) := by
      linarith only [he,hn,mul_le_mul_of_nonneg_right hj (show 0 ≤ r^4 by positivity)]
    have h₂ : p*q < r*r := by gcongr; linarith only [hp,hr]
    linarith only [h₁,mul_lt_mul_of_pos_left h₂ hr0]
  have heq : U*x^4*T^2*r = 1 := by rw [hu',ht']; dsimp only [x]; field_simp
  obtain ⟨hX,hU',hW',hT',hr5⟩ := normalize_sizes hr15 ha hb hab
    (show x = a*b^2 by dsimp only [x,a,b]; field_simp) hu ht hW hxW hU hT hT1 heq
  have ht1 : t ≤ 1/512 := one_div_le_one_div_of_le (by norm_num) hr5
  exact exclude_quartic (P := p*q) (w := D*t/x) (x := x) (z := z)
    (T := T) (U := U) (V := V) (W := W)
    h1 h2 (mul_pos hp0 hq0) hD hd hJ he he' rfl rfl rfl rfl rfl rfl rfl rfl hX hU' hW' hT' ht1

-- Apply the quartic estimate to the prime powers.

set_option maxHeartbeats 2400000 in
lemma no_five_two_one {p q r s A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (ha : (p - 1) * A + 1 = p * p ^ 10)
    (hb : (r - 1) * B + 1 = r * r ^ 4)
    (hc : (s - 1) * C + 1 = s * s ^ 2)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * p ^ 10 * r ^ 4 * s ^ 2 = q * A * B * C + 1)
    (hpos : 0 < (p - q - 1) * r - (q + 1) * (p - 1))
    (hss : s < p ^ 2 * r) (hrs : r * s < p ^ 6) : False := by
  let d := p - q - 1
  let g := d * r - (q + 1) * (p - 1)
  let J := p * q * r * s - (q + 1) * (p - 1) * (r - 1) * (s - 1)
  let H := q * B * p * s - (q + 1) * r ^ 4 * (p - 1) * (s - 1)
  let L := (q + 1) * r ^ 4 * s ^ 2
  let D := L - p * (L - q * B * C)
  have hp15 : 15 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hd : 0 < d := by dsimp only [d]; omega
  have hg0 : 0 < g := hpos
  have hj : 0 < J := sub_pos.mpr hg
  have hd' : d * r = (q + 1) * (p - 1) + g := by dsimp only [g]; ring
  have hj' : J = p * q * r - g * (s - 1) := by dsimp only [J,g,d]; ring
  have hx2 : p ^ 2 ≤ p ^ 10 := pow_le_pow_right₀ hp1.le (by decide)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx2 ha
  have hy2 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr1.le (by decide)
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 hy2 hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 le_rfl hc
  have hk := mul_pos hq0 ((hr0.trans_le hry).trans hyb)
  have hK := mul_pos hk ((hs0.trans_le hsz).trans hzc)
  have he' : L * p ^ 10 = q * B * C * A + 1 := by dsimp only [L]; linarith only [he]
  have hD : 0 < D := pos_component (level_ne hoq hop _ _) hxa (hp0.trans_le hpx) hK ha he'
  have hAD : D * A = (q + 1) * r ^ 4 * s ^ 2 - p := by
    have := (component_id ha he').1
    change L = D * A + p at this
    change D * A = L - p
    omega
  have hD9 : D * p ^ 9 < r ^ 4 * s ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hp0.le
    linarith only [hAD,mul_lt_mul_of_pos_left hxa hD,hp0,
      mul_le_mul_of_nonneg_right hp.le (show 0 ≤ r ^ 4 * s ^ 2 by positivity)]
  have hl : p ^ 9 < r ^ 4 * s ^ 2 :=
    lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (show 1 ≤ D by omega)) hD9
  obtain ⟨hJ,hH,_⟩ := second_residual hp1 hr hs hk hpx hsz ha hb hc he
  change 0 < H at hH
  change J * r ^ 4 = p * q * s + (r - 1) * H at hJ
  have heH : H * s ^ 2 = p * q * B + (s - 1) * D := by
    dsimp only [H,D,L]
    linear_combination -q * B * p * hc
  have hod : Odd d := by
    convert odd_sub_even hop hoq.add_one using 1
    dsimp only [d]; ring
  have hB : B = 1+r+r^2+r^3+r^4 := by
    apply mul_left_cancel₀ (show r-1 ≠ 0 by omega)
    linear_combination hb
  have hC : C = 1+s+s^2 := by
    apply mul_left_cancel₀ (show s-1 ≠ 0 by omega)
    linear_combination hc
  have hob : Odd B := hB.symm ▸
    ((((odd_one.add_odd hor).add_odd hor.pow).add_odd hor.pow).add_odd hor.pow)
  have hoc : Odd C := hC.symm ▸ ((odd_one.add_odd hos).add_odd hos.pow)
  have hoh : Odd H := odd_sub_even (((hoq.mul hob).mul hop).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  have hoD : Odd D := by
    have hL : Even L := (hoq.add_one.mul_right _).mul_right _
    have h' : D = L - p * L + p * (q * B * C) := by dsimp only [D]; ring
    rw [h']
    exact (hL.sub (hL.mul_left p)).add_odd (hop.mul ((hoq.mul hob).mul hoc))
  have hog : Odd g := odd_sub_even (hod.mul hor) (hoq.add_one.mul_right _)
  have hoj : Odd J := odd_sub_even (((hop.mul hoq).mul hor).mul hos)
    (((hoq.add_one.mul_right _).mul_right _).mul_right _)
  have hd₁ : d*(r-1) = p*q+g := by dsimp only [g,d]; ring
  have hr' : p + 2 ≤ r := by obtain ⟨a,ha⟩ := hop; obtain ⟨b,hb⟩ := hor; omega
  have hD10 : D*p^10 < (q+1)*r^4*s^2 := by linarith only [hAD,mul_lt_mul_of_pos_left hxa hD,hp0]
  have hharm := harmonic_level hp1 hr hs hq0 (hp0.trans_le hpx) (hr0.trans_le hry)
    (hs0.trans_le hsz) hxa hyb hzc ha hb hc he
  have hw := weight_sum hp1 hr hs hq0 (hp0.trans_le hpx) (hr0.trans_le hry)
    (hs0.trans_le hsz) ha hb hc hg he
  have hr2 : r < 2 * p ^ 2 := (window_pair (by omega) hp hr hs hg).1.trans_le (by gcongr; omega)
  have hkc := mul_pos hq0 ((hs0.trans_le hsz).trans hzc)
  have hpairs := pair_residual hr1 hp1 hkc hry hpx hb ha
    (show (q+1)*s^2*r^4*p^10 = q*C*B*A+1 by linarith only [he])
  have hk' : q * C ≤ (p - 1) * s ^ 2 := by
    have h₁ := level_factor hq0 (hp.trans (hr.trans hs)) le_rfl hc
    exact h₁.le.trans (mul_le_mul_of_nonneg_right (show q+1 ≤ p-1 by omega) (sq_nonneg s))
  have hs2 := square_space hq hp hr hs hr2 hrs hkc hk' hpairs hl hw
  have hr3 : r ^ 3 < p ^ 4 := by
    have hx₁ : p ^ 2 * r * s ≤ p ^ 10 := by
      calc
        p ^ 2 * r * s = p ^ 2 * (r * s) := by ring
        _ ≤ p ^ 2 * p ^ 6 := by gcongr
        _ = p ^ 8 := by ring
        _ ≤ p ^ 10 := pow_le_pow_right₀ hp1.le (by decide)
    have hz₁ : p ^ 3 * r ≤ s ^ 2 := by
      calc
        p ^ 3 * r ≤ r ^ 3 * r := by gcongr
        _ = (r ^ 2) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have hY := extra_weight (by omega) hp hr hs (hp0.trans_le hpx) (hr0.trans_le hry)
      (hs0.trans_le hsz) hx₁ hz₁ hw
    apply lt_of_mul_lt_mul_right _ hr0.le
    linarith only [hY,mul_lt_mul_of_pos_left hss (sq_pos_of_pos hp0)]
  rw [hB] at heH
  obtain ⟨hgd,hdr,hdp,hgs,_,_,hh3,hj5⟩ :=
    first_space_bounds hq hp hr' hs2 (show d = p-q-1 from rfl) rfl hg0 hj hH hD hd₁ hj' hJ heH hr3 hss hD9
  have hP := mul_pos hp0 hq0
  obtain ⟨hg3,hgp⟩ := strictly_larger_gap hd hg0 hj hP (by omega) hod hog hoj hor hd₁ hj'
    hJ hH (by omega) hdr hp0 hdp
  have hF : 4 ∣ g*d-J*H := by
    dsimp only [H]
    rw [hB]
    exact residual_four hop hoq hor hos
  have hc' := (cross_identity hr1 hs1 hd₁ hj' hJ heH).1
  obtain ⟨_,hm⟩ := residual_lower_bound hp15 hr hs hP hg3 hd hj hD hH hgp hdr hgs
    hj5 hh3 hD9 hd₁ hgd hj' hF hc'
  have hL : Even (d^2-(r+2)*g*J) := hod.pow.sub_odd
    (((hor.add_even (show Even (2:ℤ) from ⟨1,rfl⟩)).mul hog).mul hoj)
  have hℓ : Even (d*H-(r+2)*g^2) := (hod.mul hoh).sub_odd
    ((hor.add_even (show Even (2:ℤ) from ⟨1,rfl⟩)).mul hog.pow)
  have hn := nonzero_quartic hor hod hog hoj hoh hoD hL hℓ ((hog.mul hod).sub_odd (hoj.mul hoh))
  push_cast at hn
  exact (not_lt_of_ge hn) (initial_scaling (p := p) (q := q) (r := r) (s := s)
    (d := d) (g := g) (J := J) (D := D) (H := H)
    (by exact_mod_cast hq) (by exact_mod_cast hp) (by exact_mod_cast hr) (by exact_mod_cast hs2)
    (by exact_mod_cast (show 15 ≤ r by omega))
    (by exact_mod_cast (show 1 ≤ D by omega)) (by exact_mod_cast (show 1 ≤ J by omega))
    (by exact_mod_cast hD10) (by exact_mod_cast hharm) (by exact_mod_cast hh3)
    (by exact_mod_cast hj5) (by exact_mod_cast hm) (by exact_mod_cast hd₁) (by exact_mod_cast hj')
    (by exact_mod_cast hJ) (by exact_mod_cast heH))

-- For (2,5,1), interchange the first two primes in the cross term. Its absolute value must be below one.

set_option maxHeartbeats 1000000 in
lemma fifth_range {p q r s D : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hss : s < (q+1)*(p-1)*r) (hD : 0 < D)
    (hu : D*r^10 < (q+1)*p^4*s^2) :
    D < p ∧ 8*r < p*q ∧ 4*r^2 < p^3 ∧ 4*p*r < s ∧
    p^5 < s*(s-1) ∧ (q+1)*(q+2)*r^2*p < s^2 := by
  have hp15 : 15 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hss' : s < (q+1)*p*r := hss.trans_le (by gcongr; omega)
  have ht : D*r^8 < (q+1)*p^8 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg r)
    have ht₁ : (q+1)*p^4*s^2 ≤ (q+1)*p^4*(p*p*r)^2 := by
      gcongr
      exact hss'.le.trans (by gcongr)
    linarith only [hu,ht₁]
  have h0 : r^8 < (q+1)*p^8 := lt_of_le_of_lt
    (le_mul_of_one_le_left (by positivity) (by omega)) ht
  have h1 : D < p := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^8 by positivity)
    have h2 : D*p^8 ≤ D*r^8 := by gcongr
    linarith only [h2,ht,mul_le_mul_of_nonneg_right hp.le (show 0 ≤ p^8 by positivity)]
  have h2 : 8*r < p*q := by
    have hq8 : 8^8*(q+1) ≤ q^8 := by
      have hq7 : (13:ℤ)^7 ≤ q^7 := by gcongr
      linarith only [hq,mul_le_mul_of_nonneg_right hq7 hq0.le]
    by_contra! h
    have h3 : (p*q)^8 ≤ (8*r)^8 := by gcongr
    linarith only [h3,h0,mul_le_mul_of_nonneg_right hq8 (show 0 ≤ p^8 by positivity)]
  have h3 : 4*r^2 < p^3 := by
    by_contra! h
    have h4 : (p^3)^4 ≤ (4*r^2)^4 := by gcongr
    have h5 : (15:ℤ)^3 ≤ p^3 := by gcongr
    linarith only [h4,h0,mul_le_mul_of_nonneg_right hp.le (show 0 ≤ p^8 by positivity),
      mul_le_mul_of_nonneg_right h5 (show 0 ≤ p^9 by positivity),show 0 < p^9 by positivity]
  have hl : r^10 < p^5*s^2 := by
    linarith only [hu,le_mul_of_one_le_left (show 0 ≤ r^10 by positivity) (show 1 ≤ D by omega),
      mul_le_mul_of_nonneg_right hp.le (show 0 ≤ p^4*s^2 by positivity)]
  have h4 : 4*p*r < s := by
    have h5 : 16*p^7*r^2 ≤ r*r^7*r^2 := by gcongr; omega
    by_contra! hn
    have h6 : p^5*s^2 ≤ p^5*(4*p*r)^2 := by gcongr
    linarith only [h5,h6,hl]
  have h5 : p^5 < s*(s-1) := by
    have h6 : (p+1)*p^9 ≤ r*r^9 := by gcongr; omega
    have h7 : s < p^4 := by
      have h8 : r < p^2 := by
        by_contra! hr2
        have h9 : p*p^2 ≤ r*r := by gcongr
        linarith only [h3,h9,sq_nonneg r]
      calc
        _ < _ := hss'
        _ ≤ p*p*p^2 := by gcongr
        _ = _ := by ring
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^5 by positivity)
    linarith only [hl,h6,mul_lt_mul_of_pos_left h7 (show 0 < p^5 by positivity)]
  have h6 : (q+1)*(q+2)*r^2*p < s^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p^5 by positivity)
    have h7 : p^5*((q+1)*(q+2)*r^2*p) ≤ r^5*(r*r*r^2*r) := by gcongr <;> omega
    linarith only [h7,hl]
  exact ⟨h1,h2,h3,h4,h5,h6⟩

set_option maxHeartbeats 1300000 in
lemma force_zero_cross {p q r s D H g J d : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hd : d = r-q-1) (hg : 0 < g) (hj : 0 < J) (hh : 0 < H)
    (hD : 0 < D) (hD' : D < p) (hr2 : 4*r^2 < p^3)
    (hs' : 4*p*r < s) (hss : p^5 < s*(s-1))
    (hss' : (q+1)*(q+2)*r^2*p < s^2)
    (hj' : J = q*r*p - g*(s-1))
    (he : J*p^4 = q*r*s + (p-1)*H)
    (he' : H*s^2 = q*r*(1+p+p^2+p^3+p^4) + (s-1)*D)
    (hf : (g*d-J*H)*(s+1) = g*(q*r+2*d-H)-J*(d+D)) :
    4*g < q ∧ H < d ∧ g*d = J*H := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hP := mul_pos hq0 hr0
  have hd0 : 0 < d := by omega
  have hg1 : 4*g < q := by
    apply lt_of_mul_lt_mul_right _ (mul_nonneg hp0.le hr0.le)
    linarith only [hj',hj,mul_le_mul_of_nonneg_left (show 4*p*r ≤ s-1 by omega) hg.le]
  have hgJ : g < J := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^4*(s-1) by apply mul_nonneg (by positivity); omega)
    linarith only [mul_lt_mul_of_pos_left hss hP,
      mul_lt_mul_of_pos_right (show g*(s-1) < q*r*p by linarith only [hj',hj])
        (show 0 < p^4 by positivity),
      mul_lt_mul_of_pos_right (show q*r*s < J*p^4 by
        linarith only [he,mul_pos (show 0 < p-1 by omega) hh]) (show 0 < s-1 by omega)]
  have hs1 : 4*p^2 < s := by
    linarith only [hs',mul_lt_mul_of_pos_left hr hp0]
  have hH : H < q*r := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg s)
    have hA : 2*(1+p+p^2+p^3+p^4) ≤ s^2 := by
      have h₁ : (4*p^2)^2 ≤ s^2 := by gcongr
      have h₂ : 1 ≤ p^4 := one_le_pow₀ (by omega)
      have h₃ : p ≤ p^4 := le_self_pow₀ (by omega) (by decide)
      have h₄ : p^2 ≤ p^4 := pow_le_pow_right₀ (by omega) (by decide)
      have h₅ : p^3 ≤ p^4 := pow_le_pow_right₀ (by omega) (by decide)
      linarith only [h₁,h₂,h₃,h₄,h₅]
    have hB : 2*D < s := by nlinarith only [hs1,hD',show 15 ≤ p by omega]
    linarith only [he',mul_le_mul_of_nonneg_left hA hP.le,mul_lt_mul_of_pos_left hB hs0,hD,
      le_mul_of_one_le_left (sq_nonneg s) (show 1 ≤ q*r by omega)]
  have hj2 : J*p^4 < 2*(q*r)*s := by
    have h1 : (p-1)*H < s*(q*r) := by gcongr <;> omega
    linarith only [he,h1]
  have hjr : 2*J*r < s := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^4 by positivity)
    have ht : q*(4*r^2) < p*p^3 := by gcongr; omega
    linarith only [mul_lt_mul_of_pos_right hj2 hr0,mul_lt_mul_of_pos_right ht hs0]
  have hlow : -1 < g*d-J*H := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ s+1 by omega)
    linarith only [hf,hjr,mul_pos hg (show 0 < q*r+2*d-H by omega),
      mul_lt_mul_of_pos_left (show d+D < 2*r by omega) hj]
  have hhigh : g*d-J*H < 1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (s+1)*s by apply mul_nonneg <;> omega)
    have hgs : g*s < (q+1)*r*p := by
      have h1 : r ≤ r*p := le_mul_of_one_le_right hr0.le (by omega)
      linarith only [hj',hj,h1,hr,hp,hg1,hg]
    have hm : (g*d-J*H)*(s+1) < g*((q+2)*r) := by
      linarith only [hf,mul_pos hj (show 0 < d+D by omega),
        mul_lt_mul_of_pos_left (show q*r+2*d-H < (q+2)*r by linarith only [hd,hq,hh]) hg]
    linarith only [mul_lt_mul_of_pos_right hm hs0,hs0,hss',
      mul_lt_mul_of_pos_right hgs (show 0 < (q+2)*r by positivity)]
  have hF : g*d = J*H := by omega
  have hh' : H < d := by
    apply lt_of_mul_lt_mul_left _ hj.le
    linarith only [hF,mul_lt_mul_of_pos_right hgJ hd0]
  exact ⟨hg1,hh',hF⟩

-- If the cross term vanishes, d divides the strictly smaller positive integer H(g+H).

set_option maxHeartbeats 900000 in
lemma zero_cross_absurd {p q r g d J H D : ℤ}
    (hq : 13 ≤ q) (hp : q+1 < p) (hr : p < r) (hd : d = r-q-1)
    (hd' : d*(p-1) = q*r+g)
    (hg : 0 < g) (hh : 0 < H) (hD : D < p)
    (hs : 8*r < p*q) (hg4 : 4*g < q) (hh' : H < d)
    (hf : g*d = J*H) (he : g*(q*r+2*d-H) = J*(d+D)) : False := by
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hd0 : 0 < d := by omega
  have he' : H*(q*r+2*d-H) = d*(d+D) := by
    apply mul_left_cancel₀ hg.ne'
    linear_combination H*he - (d+D)*hf
  have hhq : H*q < 2*d := by
    apply lt_of_mul_lt_mul_right _ hr0.le
    linarith only [he',mul_lt_mul_of_pos_left (show d+D < 2*r by omega) hd0,
      mul_pos hh (show 0 < 2*d-H by omega)]
  have hqd : q < d := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p-1 by omega)
    linarith only [hd',hg,hq0,mul_lt_mul_of_pos_left hr hq0]
  have hgh : g+H < d := by
    linarith only [mul_le_mul_of_nonneg_right hq hh.le,hhq,hg4,hqd,hd0]
  have hhp : H*p < 2*r := by
    apply lt_of_mul_lt_mul_left _ hd0.le
    have h1 : d*p < q*r+2*d-H := by linarith only [hd',hgh]
    linarith only [he',mul_lt_mul_of_pos_left h1 hh,
      mul_lt_mul_of_pos_left (show d+D < 2*r by omega) hd0]
  have hh4 : 4*H < q := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [hhp,hs]
  have ht : H*(g+H) < d := by
    linarith only [hhq,mul_lt_mul_of_pos_left (show 2*(g+H) < q by omega) hh]
  have heq : H*(g+H) = d*((p+1)*H-d-D) := by
    linear_combination -he' - H*hd'
  have h1 : 0 < (p+1)*H-d-D := by
    apply pos_of_mul_pos_right _ hd0.le
    rw [← heq]
    exact mul_pos hh (by omega)
  linarith only [heq,ht,le_mul_of_one_le_right hd0.le (show 1 ≤ (p+1)*H-d-D by omega)]

set_option maxHeartbeats 1100000 in
lemma no_two_five_one {p q r s A B C : ℤ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hor : Odd r)
    (ha : (p - 1) * A + 1 = p * p ^ 4)
    (hb : (r - 1) * B + 1 = r * r ^ 10)
    (hc : (s - 1) * C + 1 = s * s ^ 2)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * p ^ 4 * r ^ 10 * s ^ 2 = q * A * B * C + 1)
    (hpos : 0 < (p - q - 1) * r - (q + 1) * (p - 1))
    (hss : s < (q + 1)*(p - 1)*r) : False := by
  let d := r-q-1
  let g := (p-q-1)*r - (q+1)*(p-1)
  let J := p*q*r*s - (q+1)*(p-1)*(r-1)*(s-1)
  let H := q*A*r*s - (q+1)*p^4*(r-1)*(s-1)
  let L := (q+1)*p^4*s^2
  let D := L - r*(L-q*A*C)
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have hd : d*(p-1) = q*r+g := by dsimp only [d,g]; ring
  have hj' : J = q*r*p-g*(s-1) := by dsimp only [g,J]; ring
  have hx : p^2 ≤ p^4 := pow_le_pow_right₀ hp1.le (by decide)
  have hy : r^2 ≤ r^10 := pow_le_pow_right₀ hr1.le (by decide)
  obtain ⟨hpx,hxa,_,_⟩ := basic_size hp1 hx ha
  obtain ⟨hry,hyb,_,_⟩ := basic_size hr1 hy hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 le_rfl hc
  have hk := mul_pos hq0 ((hp0.trans_le hpx).trans hxa)
  have hj : 0 < J := sub_pos.mpr hg
  obtain ⟨heJ,hh,_⟩ := far_residual hp1 hr hs hk hry hsz ha hb hc he
  change 0 < H at hh
  change J*p^4 = q*r*s+(p-1)*H at heJ
  have her : L*r^10 = q*A*C*B+1 := by dsimp only [L]; linarith only [he]
  have hD : 0 < D := pos_component (level_ne hoq hor (p^4) (s^2)) hyb
    (hr0.trans_le hry) (mul_pos hk ((hs0.trans_le hsz).trans hzc)) hb her
  have hD' : D*r^10 < (q+1)*p^4*s^2 := by
    have h := (component_id hb her).1
    change (q+1)*p^4*s^2 = D*B+r at h
    linarith only [h,hr0,mul_lt_mul_of_pos_left hyb hD]
  have heH : H*s^2 = q*r*(1+p+p^2+p^3+p^4)+(s-1)*D := by
    have hA : 1+p+p^2+p^3+p^4 = A := by
      apply mul_left_cancel₀ (show p-1 ≠ 0 by omega)
      linear_combination -ha
    rw [hA]
    dsimp only [H,D,L]
    linear_combination -q*A*r*hc
  have hf := (cross_identity hp1 hs1 hd hj' heJ heH).1
  obtain ⟨hu,hu1,hu2,hu3,hu4,hu5⟩ := fifth_range hq hp hr hs hss hD hD'
  obtain ⟨hg4,hh',hf'⟩ := force_zero_cross hq hp hr hs (show d = r-q-1 from rfl)
    hpos hj hh hD hu hu2 hu3 hu4 hu5 hj' heJ heH hf
  apply zero_cross_absurd hq hp hr (show d = r-q-1 from rfl) hd hpos hh hu hu1 hg4 hh' hf'
  rw [hf',sub_self,zero_mul] at hf
  exact sub_eq_zero.mp hf.symm

-- Small quotients, by bounded kernel computation.

lemma int_residual {L K s r : ℕ} (hrs : r < s)
    (he : 0 < (L : ℤ) - K)
    (hs : (s : ℤ) = L / ((L : ℤ) - K))
    (hd : 0 < (L : ℤ) % ((L : ℤ) - K))
    (hdiv : ((L : ℤ) % ((L : ℤ) - K)) * (s + 1 : ℤ) ∣ (L : ℤ) - K - 1) :
    ((L - K == 0) || L / (L - K) ≤ r || L % (L - K) == 0 ||
      (L - K - 1) % ((L % (L - K)) * (L / (L - K) + 1)) != 0) = false := by
  have he' : K < L := by omega
  have hs' : s = L / (L - K) := by
    have hs₁ : (s : ℤ) = ((L / (L - K) : ℕ) : ℤ) := by
      rw [Int.natCast_ediv,Int.natCast_sub he'.le]
      exact hs
    exact_mod_cast hs₁
  have hd' : 0 < L % (L - K) := by
    have hd₁ : (0 : ℤ) < ((L % (L - K) : ℕ) : ℤ) := by
      rw [Int.natCast_emod,Int.natCast_sub he'.le]
      exact hd
    exact_mod_cast hd₁
  have hdiv' : (L % (L - K)) * (s + 1) ∣ L - K - 1 := by
    zify [show 1 ≤ L - K by omega,he'.le]
    exact hdiv
  rw [← hs']
  have hz := Nat.mod_eq_zero_of_dvd hdiv'
  simp [hz, ne_of_gt hd', not_le.mpr hrs, show L - K ≠ 0 by omega]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
lemma small_quotient {p r s q a b c : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (hq3 : 3 < q) (hqp : q + 1 < p) (hpr : p < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (h : ((p : ℤ) ^ a) ^ 2 *
      ((p : ℤ) * q * ((sigma 1 ((r ^ b) ^ 2) : ℤ) * (sigma 1 ((s ^ c) ^ 2) : ℤ)) -
        ((q : ℤ) + 1) * ((p : ℤ) - 1) * (((r : ℤ) ^ b) ^ 2 * ((s : ℤ) ^ c) ^ 2)) =
        (q : ℤ) * ((sigma 1 ((r ^ b) ^ 2) : ℤ) * (sigma 1 ((s ^ c) ^ 2) : ℤ)) - ((p : ℤ) - 1)) :
    a ≤ 6 → b ≤ 5 → 12 < q := by
  let excluded (q p r a b : ℕ) : Bool :=
    let X := (p ^ a) ^ 2
    let Y := (r ^ b) ^ 2
    let A := (p * X - 1) / (p - 1)
    let B := (r * Y - 1) / (r - 1)
    let L := (q + 1) * X * Y
    let F := L - q * A * B
    let D := L % F
    let s := L / F
    F == 0 || s ≤ r || D == 0 || (F - 1) % (D * (s + 1)) != 0

  let sweep (q : ℕ) : Bool :=
    (List.range (3 * (q + 1))).all fun p =>
      p ≤ q + 1 || p % 2 == 0 || p % 3 == 0 ||
      (List.range (2 * (q + 1) * (p - 1) / (p - q - 1) + 1)).all fun r =>
        r ≤ p || r % 2 == 0 || r % 3 == 0 ||
        (List.range 6).all fun i =>
          (0 < i && (p - q - 1) * r ≤ (q + 1) * (p - 1)) ||
          (List.range 5).all fun j => excluded q p r (i+1) (j+1)

  have excludes_at {p r q a b : ℕ} (hp : p.Prime) (hr : r.Prime)
      (hqp : q + 1 < p) (hpr : p < r) (h3 : 3 < q)
      (ha : 0 < a) (hb : 0 < b)
      (hpb : p < 3 * (q + 1)) (hrb : (p - q - 1) * r < 2 * (q + 1) * (p - 1))
      (ha' : a ≤ 6) (hb' : b ≤ 5)
      (hcase : (p - q - 1) * r ≤ (q + 1) * (p - 1) → a = 1)
      (h : sweep q = true) :
      excluded q p r a b = true := by
    have h₂ {n : ℕ} (hn : n.Prime) (hgt : 3 < n) : n % 2 ≠ 0 ∧ n % 3 ≠ 0 := by
      constructor
      · intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp (Nat.dvd_of_mod_eq_zero hd)
        omega
      · intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).mp (Nat.dvd_of_mod_eq_zero hd)
        omega
    have hp' := h₂ hp (by omega)
    have hr' := h₂ hr (by omega)
    have hbound : r < 2 * (q + 1) * (p - 1) / (p - q - 1) + 1 := by
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < p - q - 1)).mpr
        (by rw [mul_comm r];exact hrb.le))
    have h1 := List.all_eq_true.mp h p (List.mem_range.mpr hpb)
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hp'.1, hp'.2, not_le.mpr hqp,
      false_or] at h1
    have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr hbound)
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hr'.1, hr'.2, not_le.mpr hpr,
      false_or] at h2
    have h4 := List.all_eq_true.mp h2 (a - 1) (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true,Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h4
    rcases h4 with hh | hh
    · have := hcase hh.2
      omega
    · have h5 := List.all_eq_true.mp hh (b - 1) (List.mem_range.mpr (by omega))
      rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at h5

  have residual_nat {p r s q a b : ℕ} (hp : 1 < p) (hr : 1 < r) (hrs : r < s)
      (h :
      let X := ((p : ℤ) ^ a) ^ 2
      let Y := ((r : ℤ) ^ b) ^ 2
      let A := ((p : ℤ) * X - 1) / ((p : ℤ) - 1)
      let B := ((r : ℤ) * Y - 1) / ((r : ℤ) - 1)
      let L := ((q : ℤ) + 1) * X * Y
      let F := L - (q : ℤ) * A * B
      let D := L % F
      0 < F ∧ (s : ℤ) = L / F ∧ 0 < D ∧ D * (s + 1 : ℤ) ∣ F - 1) :
      excluded q p r a b = false := by
    have hp0 : 0 < p := by omega
    have hr0 : 0 < r := by omega
    have hpA : 1 ≤ p * (p ^ a) ^ 2 := by
      exact Nat.succ_le_of_lt (by positivity)
    have hrB : 1 ≤ r * (r ^ b) ^ 2 := by
      exact Nat.succ_le_of_lt (by positivity)
    dsimp only at h
    dsimp only [excluded]
    apply int_residual hrs
    all_goals
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.natCast_pow,
        Int.natCast_ediv, Int.natCast_sub hpA, Int.natCast_sub hrB, Int.natCast_sub hp.le,
        Int.natCast_sub hr.le]
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  intro hca hcb
  by_contra! hle
  have hsw : sweep q = true := by
    have hq' : q = 5 ∨ q = 7 ∨ q = 11 := by
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
      have hne : q ≠ 9 := by intro h; rw [h] at hq; revert hq; decide
      omega
    rcases hq' with rfl | rfl | rfl
    · dsimp only [sweep,excluded]; decide +kernel
    · dsimp only [sweep,excluded]; decide +kernel
    · dsimp only [sweep,excluded]; decide +kernel
  obtain ⟨hpb,hrb,_,_,_,_,hcase,rest⟩ := necessary hp hr hs hq hq3 hqp hpr hrs ha hb hc hg h
  have h₁ := excludes_at hp hr hqp hpr hq3 ha hb hpb hrb hca hcb hcase hsw
  have h₂ := residual_nat (q := q) (a := a) (b := b) hp.one_lt hr.one_lt hrs
    ⟨rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.2.1⟩
  rw [h₁] at h₂
  contradiction

end ThreeOddPrimes

-- A symmetric polynomial bound in the squarefree case.

namespace TripleSign

lemma sign_choice {q P A : ℤ} (hq : Prime q) (h : (q+1)*P^2 = q*A+1) :
    (∃ a : ℤ, P-1=q*a) ∨ (∃ a : ℤ, P+1=q*a) := by
  apply hq.dvd_or_dvd
  exact ⟨A-P^2, by linarith only [h]⟩

lemma modThree_nz {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ((p : ℤ) : ZMod 3) ≠ 0 := by
  rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Nat.prime_three hp]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma low_neg (gap : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ)
    (hgap : ∀ x y z e t, gap x y z e t =
      let P := x*y*z
      let S := x+y+z
      let T := x*y+x*z+y*z
      let F := (x^2+x+1) * (y^2+y+1) * (z^2+z+1) - P^2
      let D := T-S-2
      let G := S^2 + S*T + T^2 + S-T+1
      (G-e*D)*(P^2-1+F) - (t+T+2*S-2*e+1)*(P+e)*F)
    (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < gap a (a+b) (a+b+c) (-1) 8 := by
  rw [hgap]
  dsimp only
  ring_nf
  positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma low_pos (gap : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ)
    (hgap : ∀ x y z e t, gap x y z e t =
      let P := x*y*z
      let S := x+y+z
      let T := x*y+x*z+y*z
      let F := (x^2+x+1) * (y^2+y+1) * (z^2+z+1) - P^2
      let D := T-S-2
      let G := S^2 + S*T + T^2 + S-T+1
      (G-e*D)*(P^2-1+F) - (t+T+2*S-2*e+1)*(P+e)*F)
    (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < gap (a+2) (a+b+2) (a+b+c+2) 1 8 := by
  rw [hgap]
  dsimp only
  ring_nf
  positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma high_pos (gap : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ)
    (hgap : ∀ x y z e t, gap x y z e t =
      let P := x*y*z
      let S := x+y+z
      let T := x*y+x*z+y*z
      let F := (x^2+x+1) * (y^2+y+1) * (z^2+z+1) - P^2
      let D := T-S-2
      let G := S^2 + S*T + T^2 + S-T+1
      (G-e*D)*(P^2-1+F) - (t+T+2*S-2*e+1)*(P+e)*F)
    (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < -gap (a+4*b+4*c+4) (a+11*b+4*c+7) (a+11*b+11*c+11) 1 16 := by
  rw [hgap]
  dsimp only
  ring_nf
  positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma high_neg (gap : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ)
    (hgap : ∀ x y z e t, gap x y z e t =
      let P := x*y*z
      let S := x+y+z
      let T := x*y+x*z+y*z
      let F := (x^2+x+1) * (y^2+y+1) * (z^2+z+1) - P^2
      let D := T-S-2
      let G := S^2 + S*T + T^2 + S-T+1
      (G-e*D)*(P^2-1+F) - (t+T+2*S-2*e+1)*(P+e)*F)
    (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < -gap (a+3*b+3*c+6) (a+7*b+3*c+10) (a+7*b+7*c+14) (-1) 12 := by
  rw [hgap]
  dsimp only
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem squarefree_spread {x y z q : ℤ} (hx : 1 < x) (hy : x < y) (hz : y < z)
    (hxo : Odd x) (hyo : Odd y) (hzo : Odd z) (hqo : Odd q)
    (hxn : (x : ZMod 3) ≠ 0) (hyn : (y : ZMod 3) ≠ 0)
    (hzn : (z : ZMod 3) ≠ 0) (hqn : (q : ZMod 3) ≠ 0)
    (hq : Prime q) (hb : (q+1)*(x*y*z)^2 = q*((x^2+x+1)*(y^2+y+1)*(z^2+z+1))+1) :
    (q ∣ x*y*z-1 ∧ 11*x < 4*z) ∨ (q ∣ x*y*z+1 ∧ 7*x < 3*z) := by
  let phi {R : Type} [CommRing R] (a : R) := a ^ 2 + a + 1

  let gap {R : Type} [CommRing R] (x y z e t : R) : R :=
    let P := x*y*z
    let S := x+y+z
    let T := x*y+x*z+y*z
    let F := phi x * phi y * phi z - P^2
    let D := T-S-2
    let G := S^2 + S*T + T^2 + S-T+1
    (G-e*D)*(P^2-1+F) - (t+T+2*S-2*e+1)*(P+e)*F

  let index (x y z q h e : ℤ) : ℤ :=
    let S := x+y+z
    let T := x*y+x*z+y*z
    (q+1)*(h-(T-S-2)) - T - 2*S + 2*e - 1

  have index_eq {x y z q h e : ℤ} (hq : q ≠ 0) (he : e^2=1)
      (hh : x*y*z-e = q*h)
      (hb : (q+1)*(x*y*z)^2 = q*(phi x*phi y*phi z)+1) (u : ℤ) :
      gap x y z e u =
        (index x y z q h e - u)*(x*y*z+e)*(phi x*phi y*phi z-(x*y*z)^2) := by
    let P := x*y*z
    let S := x+y+z
    let T := x*y+x*z+y*z
    let D := T-S-2
    let G := S^2 + S*T + T^2 + S-T+1
    let F := phi x*phi y*phi z - P^2
    have hF : F = P*D+G := by unfold F P D G S T phi; ring
    have hqF : q*F = P^2-1 := by unfold F P; linarith only [hb]
    have hs : (P+e)*h = F := by
      apply mul_left_cancel₀ hq
      change P-e=q*h at hh
      linear_combination -(P+e)*hh - he - hqF
    have hG : G-e*D = (h-D)*(P+e) := by linear_combination -hs - hF
    change (G-e*D)*(P^2-1+F) - (u+T+2*S-2*e+1)*(P+e)*F =
      ((q+1)*(h-D)-T-2*S+2*e-1-u)*(P+e)*F
    rw [hG, ← hqF]
    ring

  have gap_denom {x y z e : ℤ} (hx : 1 < x) (hy : x < y) (hz : y < z) (he : -1 ≤ e) :
      0 < (x*y*z+e)*(phi x*phi y*phi z-(x*y*z)^2) := by
    have hx0 : 0 < x := by omega
    have hy0 : 0 < y := by omega
    have hz0 : 0 < z := by omega
    have hxyz : 1 < x*y*z := one_lt_mul_of_lt_of_le
      (one_lt_mul_of_lt_of_le hx (by omega)) (by omega)
    apply mul_pos (by omega)
    unfold phi
    ring_nf
    positivity

  have index_multiple {x y z q h e : ℤ} (hx : Odd x) (hy : Odd y) (hz : Odd z)
      (hq : Odd q) (he : Odd e) (hh : x*y*z-e = q*h) :
      4 ∣ index x y z q h e := by
    have h0 : Even h := by
      have h₁ : Even (q*h) := hh ▸ ((hx.mul hy).mul hz).sub_odd he
      exact (Int.even_mul.mp h₁).resolve_left (Int.not_even_iff_odd.mpr hq)
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨c,rfl⟩ := hz
    obtain ⟨d,rfl⟩ := hq
    obtain ⟨i,rfl⟩ := he
    obtain ⟨j,rfl⟩ := h0
    unfold index
    dsimp only
    ring_nf
    omega

  have modThree {x y z q : ℤ}
      (hx : (x : ZMod 3) ≠ 0) (hy : (y : ZMod 3) ≠ 0)
      (hz : (z : ZMod 3) ≠ 0) (hq : (q : ZMod 3) ≠ 0)
      (hb : (q+1)*(x*y*z)^2 = q*(phi x*phi y*phi z)+1) :
      x%3 = 2 ∧ y%3 = 2 ∧ z%3 = 2 := by
    have h₀ : ∀ a b c d : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
        (d+1)*(a*b*c)^2 = d*(phi a*phi b*phi c)+1 →
        a = 2 ∧ b = 2 ∧ c = 2 := by dsimp only [phi]; decide
    have h₁ := congrArg (fun t : ℤ => (t : ZMod 3)) hb
    dsimp only [phi] at h₁
    push_cast at h₁
    have h₂ := h₀ x y z q hx hy hz hq h₁
    have cv : ∀ t : ℤ, (t : ZMod 3) = 2 → t%3 = 2 := by
      intro t ht
      have h := (ZMod.intCast_eq_intCast_iff' t 2 3).mp (by simpa)
      norm_num at h
      exact h
    exact ⟨cv x h₂.1, cv y h₂.2.1, cv z h₂.2.2⟩

  have pos_index_three {x y z q h : ℤ}
      (hx : x%3=2) (hy : y%3=2) (hz : z%3=2) (hq : (q : ZMod 3) ≠ 0)
      (hh : x*y*z-1=q*h) : index x y z q h 1 % 3 = 1 := by
    have cv : ∀ t : ℤ, t%3=2 → (t : ZMod 3) = 2 := by
      intro t ht
      have h₀ := (ZMod.intCast_eq_intCast_iff' t 2 3).mpr (by norm_num; exact ht)
      simpa using h₀
    have h₁ := congrArg (fun t : ℤ => (t : ZMod 3)) hh
    push_cast at h₁
    rw [cv x hx, cv y hy, cv z hz] at h₁
    have h₂ : ∀ a b : ZMod 3, a ≠ 0 → 2*2*2-1=a*b →
      (a+1)*(b-(2*2+2*2+2*2-(2+2+2)-2)) -
          (2*2+2*2+2*2) - 2*(2+2+2) + 2*1 - 1 = 1 := by decide
    have h₃ : ((index x y z q h 1 : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by
      dsimp only [index]
      push_cast
      rw [cv x hx, cv y hy, cv z hz]
      exact h₂ q h hq h₁
    exact (ZMod.intCast_eq_intCast_iff' _ 1 3).mp h₃

  have cast_gap (x y z e t : ℤ) :
      (gap x y z e t : ℤ) = (gap (x:ℚ) y z e t : ℚ) := by
    dsimp [gap, phi]
    push_cast
    rfl

  have upper_pos {x y z : ℤ} (hy : x+3 ≤ y) (hz : y+4 ≤ z) (h : 4*z ≤ 11*x) :
      gap x y z 1 16 < 0 := by
    have hu : 0 ≤ (11*(x:ℚ)-4*z)/7 := by
      have h' : (4:ℚ)*z ≤ 11*x := by exact_mod_cast h
      linarith
    have hv : 0 ≤ ((y:ℚ)-x-3)/7 := by
      have h' : (x:ℚ)+3 ≤ y := by exact_mod_cast hy
      linarith
    have hw : 0 ≤ ((z:ℚ)-y-4)/7 := by
      have h' : (y:ℚ)+4 ≤ z := by exact_mod_cast hz
      linarith
    have h1 := high_pos gap (fun _ _ _ _ _ => rfl) _ _ _ hu hv hw
    have h2 : 0 < -gap (x:ℚ) y z 1 16 := by
      convert h1 using 3 <;> ring
    have h3 : ((gap x y z 1 16 : ℤ) : ℚ) < 0 := by
      rw [cast_gap]
      push_cast
      exact neg_pos.mp h2
    exact_mod_cast h3

  have upper_neg {x y z : ℤ} (hy : x+4 ≤ y) (hz : y+4 ≤ z) (h : 3*z ≤ 7*x) :
      gap x y z (-1) 12 < 0 := by
    have hu : 0 ≤ (7*(x:ℚ)-3*z)/4 := by
      have h' : (3:ℚ)*z ≤ 7*x := by exact_mod_cast h
      linarith
    have hv : 0 ≤ ((y:ℚ)-x-4)/4 := by
      have h' : (x:ℚ)+4 ≤ y := by exact_mod_cast hy
      linarith
    have hw : 0 ≤ ((z:ℚ)-y-4)/4 := by
      have h' : (y:ℚ)+4 ≤ z := by exact_mod_cast hz
      linarith
    have h1 := high_neg gap (fun _ _ _ _ _ => rfl) _ _ _ hu hv hw
    have h2 : 0 < -gap (x:ℚ) y z (-1) 12 := by
      convert h1 using 3 <;> ring
    have h3 : ((gap x y z (-1) 12 : ℤ) : ℚ) < 0 := by
      rw [cast_gap]
      push_cast
      exact neg_pos.mp h2
    exact_mod_cast h3

  obtain ⟨hx₃,hy₃,hz₃⟩ := modThree hxn hyn hzn hqn hb
  rcases sign_choice hq hb with ⟨h,hh⟩ | ⟨h,hh⟩
  · left
    refine ⟨⟨h,hh⟩, ?_⟩
    by_contra! hbad
    have lo := low_pos gap (fun _ _ _ _ _ => rfl) (x-2) (y-x) (z-y) (by omega) (by omega) (by omega)
    rw [show x-2+2=x by ring, show x-2+(y-x)+2=y by ring,
      show x-2+(y-x)+(z-y)+2=z by ring] at lo
    have ho₁ := Int.odd_iff.mp hxo
    have ho₂ := Int.odd_iff.mp hyo
    have ho₃ := Int.odd_iff.mp hzo
    have hi := upper_pos (y := y) (by omega) (by omega) hbad
    have hrel := index_eq hq.ne_zero (by decide : (1:ℤ)^2=1) hh hb
    rw [hrel, mul_assoc (_ - _)] at lo hi
    have hden := gap_denom hx hy hz (by decide : (-1:ℤ) ≤ 1)
    have ll := pos_of_mul_pos_left lo hden.le
    have uu := neg_of_mul_neg_left hi hden.le
    have hd := index_multiple hxo hyo hzo hqo (by decide : Odd (1:ℤ)) hh
    have ht := pos_index_three hx₃ hy₃ hz₃ hqn hh
    omega
  · right
    refine ⟨⟨h,hh⟩, ?_⟩
    by_contra! hbad
    have hh' : x*y*z-(-1)=q*h := by omega
    have lo := low_neg gap (fun _ _ _ _ _ => rfl) x (y-x) (z-y) (by omega) (by omega) (by omega)
    rw [show x+(y-x)=y by ring, show y+(z-y)=z by ring] at lo
    have hy' : x+4 ≤ y := by
      have := Int.odd_iff.mp hxo
      have := Int.odd_iff.mp hyo
      omega
    have hz' : y+4 ≤ z := by
      have := Int.odd_iff.mp hyo
      have := Int.odd_iff.mp hzo
      omega
    have hi := upper_neg hy' hz' hbad
    have hrel := index_eq hq.ne_zero (by decide : (-1:ℤ)^2=1) hh' hb
    rw [hrel, mul_assoc (_ - _)] at lo hi
    have hden := gap_denom hx hy hz (le_refl (-1))
    have ll := pos_of_mul_pos_left lo hden.le
    have uu := neg_of_mul_neg_left hi hden.le
    have hd := index_multiple hxo hyo hzo hqo (by decide : Odd (-1:ℤ)) hh'
    omega

end TripleSign
namespace ThreeOddPrimes

lemma one_geo {p : ℕ} (hp : p.Prime) :
    (sigma 1 ((p ^ 1) ^ 2) : ℤ) = ((p : ℤ) ^ 2 + p + 1) := by
  rw [OMA.R_mo_235576_R2_H3_R1.sigma_sq_one hp]
  push_cast; rfl

lemma connected_spread {p r s q : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (hq3 : 3 < q) (hqp : q + 1 < p) (hpr : p < r) (hrs : r < s)
    (h : ((p : ℤ) ^ 1) ^ 2 *
      ((p : ℤ) * q * ((sigma 1 ((r ^ 1) ^ 2) : ℤ) * (sigma 1 ((s ^ 1) ^ 2) : ℤ)) -
        ((q : ℤ) + 1) * ((p : ℤ) - 1) * (((r : ℤ) ^ 1) ^ 2 * ((s : ℤ) ^ 1) ^ 2)) =
        (q : ℤ) * ((sigma 1 ((r ^ 1) ^ 2) : ℤ) * (sigma 1 ((s ^ 1) ^ 2) : ℤ)) - ((p : ℤ) - 1)) :
    ((q : ℤ) ∣ (p : ℤ) * r * s - 1 ∧ 11 * p < 4 * s) ∨
    ((q : ℤ) ∣ (p : ℤ) * r * s + 1 ∧ 7 * p < 3 * s) := by
  have hp1 : 1 < (p : ℤ) := by omega
  have hbal := triple_balance hp1 (OMA.R_mo_235576_R2.geometric_int hp 1) h
  rw [one_geo hp, one_geo hr, one_geo hs] at hbal
  simp only [pow_one] at hbal
  have hi : ((q : ℤ) + 1) * ((p : ℤ) * r * s) ^ 2 =
      (q : ℤ) * (((p : ℤ) ^ 2 + p + 1) * ((r : ℤ) ^ 2 + r + 1) * ((s : ℤ) ^ 2 + s + 1)) + 1 := by
    linear_combination hbal
  have hsp := TripleSign.squarefree_spread hp1 (show (p : ℤ) < r by omega)
    (show (r : ℤ) < s by omega)
    (hp.odd_of_ne_two (by omega)).natCast (hr.odd_of_ne_two (by omega)).natCast
    (hs.odd_of_ne_two (by omega)).natCast (hq.odd_of_ne_two (by omega)).natCast
    (TripleSign.modThree_nz hp (by omega)) (TripleSign.modThree_nz hr (by omega))
    (TripleSign.modThree_nz hs (by omega)) (TripleSign.modThree_nz hq hq3)
    (Nat.prime_iff_prime_int.mp hq) hi
  rcases hsp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁, by omega⟩
  · exact Or.inr ⟨h₁, by omega⟩

-- Combine the classification, the stronger exclusions and the exact remainders.

set_option maxHeartbeats 3200000 in
lemma classified_shapes {p r s q X Y Z A B C : ℤ} {a b c : ℕ}
    (hq : 13 ≤ q) (hp : q + 1 < p) (hr : p < r) (hs : r < s)
    (hoq : Odd q) (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q)
    (h3r : ¬ (3 : ℤ) ∣ r) (h3s : ¬ (3 : ℤ) ∣ s)
    (h5p : ¬ (5 : ℤ) ∣ p) (h5q : ¬ (5 : ℤ) ∣ q)
    (h5r : ¬ (5 : ℤ) ∣ r) (h5s : ¬ (5 : ℤ) ∣ s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : X = (p ^ a) ^ 2) (hY : Y = (r ^ b) ^ 2) (hZ : Z = (s ^ c) ^ 2)
    (hA : (p - 1) * A + 1 = p * X) (hB : (r - 1) * B + 1 = r * Y)
    (hC : (s - 1) * C + 1 = s * Z)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (he : (q + 1) * X * Y * Z = q * A * B * C + 1) :
    p < 3 * (q + 1) ∧ (p - q - 1) * r < 2 * (q + 1) * (p - 1) ∧
    s < (q + 1) * p ^ 2 * (r - 1) ∧
    (1 < a → 0 < (p - q - 1) * r - (q + 1) * (p - 1) ∧
      s < (q + 1) * (p - 1) * r ∧ r * s < p ^ 6) ∧
    a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 3 ∧
    q = p * r * s / (p * r + p * s + r * s) ∧
    q = p * r * s / (p * r + p * s + r * s - p - r - s + 1) ∧
    (2 ≤ b → 2 ≤ c → ((a = 1 ∧ b = 2 ∧ 7 * r < 3 * s) ∨
      (2 ≤ a ∧ p ^ 3 < r * s ∧ (a ≤ 3 ∨ b = 2)))) ∧
    (a = 3 → 3 ≤ b → p ^ 3 < r ^ 2 ∧ s < p * r) ∧
    (a = 4 → b = 1 → s < p * r ∧ p ^ 5 < r ^ 4) ∧
    ((c = 1 ∧ ((b = 1 ∧ a ≤ 4) ∨ b = 2 ∨ (b = 3 ∧ a ≤ 3) ∨
       (b = 4 ∧ a = 2))) ∨
     (c = 2 ∧ ((b = 1 ∧ a ≤ 3) ∨ (b = 2 ∧ a ≤ 4) ∨ (b = 3 ∧ a = 2))) ∨
     (c = 3 ∧ s < p ^ 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b ≤ 3) ∨ (a = 3 ∧ b = 1)))) := by
  obtain ⟨hp',hr',hs',ha',hca,hcb,hcc,hql,hqu,hpair,hsh⟩ :=
    bounded_shapes (by omega) hp hr hs hoq hop hor hos ha hb hc hX hY hZ hA hB hC hg he
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  have h₃ : a = 3 → 3 ≤ b → p ^ 3 < r ^ 2 ∧ s < p * r ∧ b = 3 ∧ c = 1 := by
    intro ha3 hb3
    have hx : X = p ^ 6 := by rw [hX,ha3]; ring
    have hy : r ^ 6 ≤ Y := by rw [hY, ← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
    have hz : s ^ 2 ≤ Z := by rw [hZ, ← pow_mul]; exact pow_le_pow_right₀ hs1.le (by omega)
    obtain ⟨hr2,hy8,hz4,hsp⟩ := restrict_triple hq hp hr hs hoq hop hor hos h3p h3q h3r hx hy hz
      hA hB hC hg he (ha' (by omega)).1
    rw [hY] at hy8
    rw [hZ] at hz4
    have hby := cap_from_power hr1 hy8
    have hcz := cap_from_power hs1 hz4
    exact ⟨hr2,hsp,by omega,by omega⟩
  have h₂ : a = 2 → b = 4 → c = 2 → False := by
    intro ha2 hb4 hc2
    have hss : s < p ^ 2 * r := by
      calc
        s < (q + 1) * (p - 1) * r := (ha' (by omega)).2.1
        _ ≤ p * p * r := by gcongr <;> omega
        _ = _ := by ring
    have hpsum : p ^ 3 < r * s := by
      rcases hpair (by omega) (by omega) with h | h
      · omega
      · exact h.2.1
    have hx : X = p ^ 4 := by rw [hX,ha2]; ring
    have hy : Y = r ^ 8 := by rw [hY,hb4]; ring
    have hz : Z = s ^ 4 := by rw [hZ,hc2]; ring
    rw [hx] at hA he
    rw [hy] at hB he
    rw [hz] at hC he
    exact no_two_four_two hq hp hr hs hoq hop hor hos h3p h3q h3r h3s h5p h5q h5r h5s
      hA hB hC hg he hss hpsum
  have h₆ : a ≤ 5 := by
    by_contra! ha6
    have ha6' : a = 6 := by omega
    have hb2 : b = 2 := by omega
    have hc1 : c = 1 := by omega
    have hx : X = p ^ 12 := by rw [hX,ha6']; ring
    have hy : Y = r ^ 4 := by rw [hY,hb2]; ring
    have hz : Z = s ^ 2 := by rw [hZ,hc1,pow_one]
    rw [hx] at hA he
    rw [hy] at hB he
    rw [hz] at hC he
    obtain ⟨hpos,hsp,hrs⟩ := ha' (by omega)
    have hss : s < p ^ 2 * r := by
      calc
        s < (q + 1) * (p - 1) * r := hsp
        _ ≤ p * p * r := by gcongr <;> omega
        _ = _ := by ring
    exact no_six_two_one hq hp hr hs hoq hop hor hos hA hB hC hg he hpos hss hrs
  have hone : b = 1 → a ≤ 4 ∧ (c = 2 → a ≤ 3) := by
    intro hb1
    have hhs : 2 ≤ a → s < p ^ 2 * r := by
      intro h
      calc
        s < (q + 1) * (p - 1) * r := (ha' h).2.1
        _ ≤ p * p * r := by gcongr <;> omega
        _ = _ := by ring
    have hy : Y = r ^ 2 := by rw [hY,hb1,pow_one]
    rw [hy] at hB he
    have ha4 : a ≤ 4 := by
      by_contra! h5
      have ha5 : a = 5 := by omega
      have hc1 : c = 1 := by omega
      have hx : X = p ^ 10 := by rw [hX,ha5]; ring
      have hz : Z = s ^ 2 := by rw [hZ,hc1,pow_one]
      rw [hx] at hA he
      rw [hz] at hC he
      exact no_five_one_one hq hp hr hs hoq hop hor hos h3p h3q h3r h3s hA hB hC hg he
        (ha' (by omega)).1 (hhs (by omega))
    refine ⟨ha4,?_⟩
    intro hc2
    by_contra! h4
    have ha4' : a = 4 := by omega
    have hx : X = p ^ 8 := by rw [hX,ha4']; ring
    have hz : Z = s ^ 4 := by rw [hZ,hc2]; ring
    rw [hx] at hA he
    rw [hz] at hC he
    exact no_four_one_two hq hp hr hs hoq hop hos h3p h3q h3r h3s hA hB hC hg he
      (ha' (by omega)).1 (hhs (by omega))
  have ha4 : a ≤ 4 := by
    by_contra! hh
    have ha5 : a = 5 := by omega
    have hb2 : b = 2 := by
      have hn : b ≠ 1 := fun h => (not_le_of_gt hh) (hone h).1
      omega
    have hc1 : c = 1 := by omega
    have hx : X = p ^ 10 := by rw [hX,ha5]; ring
    have hy : Y = r ^ 4 := by rw [hY,hb2]; ring
    have hz : Z = s ^ 2 := by rw [hZ,hc1,pow_one]
    rw [hx] at hA he
    rw [hy] at hB he
    rw [hz] at hC he
    obtain ⟨hpos,hsp,hrs⟩ := ha' (by omega)
    have hss : s < p ^ 2 * r := by
      calc
        s < (q + 1) * (p - 1) * r := hsp
        _ ≤ p * p * r := by gcongr <;> omega
        _ = _ := by ring
    exact no_five_two_one hq hp hr hs hoq hop hor hos hA hB hC hg he hpos hss hrs
  have hb4 : b ≤ 4 := by
    by_contra! hh
    have hb5 : b = 5 := by omega
    have ha2 : a = 2 := by
      have h₃' : a = 3 → b = 3 := fun h => (h₃ h (by omega)).2.2.1
      omega
    have hc1 : c = 1 := by omega
    have hx : X = p ^ 4 := by rw [hX,ha2]; ring
    have hy : Y = r ^ 10 := by rw [hY,hb5]; ring
    have hz : Z = s ^ 2 := by rw [hZ,hc1,pow_one]
    rw [hx] at hA he
    rw [hy] at hB he
    rw [hz] at hC he
    obtain ⟨hpos,hsp,_⟩ := ha' (by omega)
    exact no_two_five_one hq hp hr hs hoq hor hA hB hC hg he hpos hsp
  refine ⟨hp',hr',hs',ha',ha4,hb4,hcc,hql,hqu,hpair,?_,?_,?_⟩
  · intro ha3 hb3
    exact ⟨(h₃ ha3 hb3).1,(h₃ ha3 hb3).2.1⟩
  · intro ha4 hb1
    have hc1 : c = 1 := by
      have := (hone hb1).2
      omega
    have hx : X = p ^ 8 := by rw [hX,ha4]; ring
    have hy : Y = r ^ 2 := by rw [hY,hb1,pow_one]
    have hz : Z = s ^ 2 := by rw [hZ,hc1,pow_one]
    rw [hx] at hA he
    rw [hy] at hB he
    rw [hz] at hC he
    exact fourth_spacing hq hp hr hs hoq hop hor hos h3p h3q h3r h3s hA hB hC hg he
      (ha' (by omega)).1
  have h₃' : a = 3 → 3 ≤ b → b = 3 ∧ c = 1 := fun h h' => (h₃ h h').2.2
  rcases hsh with h | h | h
  · left; omega
  · right; left
    have h' : a = 2 → b ≠ 4 := fun ha2 hb4 => h₂ ha2 hb4 h.1
    omega
  · exact Or.inr (Or.inr h)

lemma prime_not_dvd_cast {p m : ℕ} (hp : p.Prime) (hm : m.Prime) (h : m < p) :
    ¬ (m : ℤ) ∣ (p : ℤ) := by
  exact_mod_cast (mt (Nat.prime_dvd_prime_iff_eq hm hp).mp h.ne)

set_option maxHeartbeats 900000 in
lemma constraints {p r s q a b c : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (hq3 : 3 < q) (hqp : q + 1 < p) (hpr : p < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hg : (q + 1) * (p - 1) * (r - 1) * (s - 1) < p * q * r * s)
    (h : ((p : ℤ) ^ a) ^ 2 *
      ((p : ℤ) * q * ((sigma 1 ((r ^ b) ^ 2) : ℤ) * (sigma 1 ((s ^ c) ^ 2) : ℤ)) -
        ((q : ℤ) + 1) * ((p : ℤ) - 1) * (((r : ℤ) ^ b) ^ 2 * ((s : ℤ) ^ c) ^ 2)) =
        (q : ℤ) * ((sigma 1 ((r ^ b) ^ 2) : ℤ) * (sigma 1 ((s ^ c) ^ 2) : ℤ)) - ((p : ℤ) - 1)) :
    12 < q ∧
    (a = 1 → b = 1 → c = 1 →
      (((q : ℤ) ∣ (p : ℤ) * r * s - 1 ∧ 11 * p < 4 * s) ∨
       ((q : ℤ) ∣ (p : ℤ) * r * s + 1 ∧ 7 * p < 3 * s))) ∧
    (let P := (p : ℤ)
     let R := (r : ℤ)
     let S := (s : ℤ)
     let Q := (q : ℤ)
     P < 3 * (Q + 1) ∧ (P - Q - 1) * R < 2 * (Q + 1) * (P - 1) ∧
     S < (Q + 1) * P ^ 2 * (R - 1) ∧
     (1 < a → 0 < (P - Q - 1) * R - (Q + 1) * (P - 1) ∧
       S < (Q + 1) * (P - 1) * R ∧ R * S < P ^ 6) ∧
     a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 3 ∧
     Q = P * R * S / (P * R + P * S + R * S) ∧
     Q = P * R * S / (P * R + P * S + R * S - P - R - S + 1) ∧
     (2 ≤ b → 2 ≤ c → ((a = 1 ∧ b = 2 ∧ 7 * R < 3 * S) ∨
       (2 ≤ a ∧ P ^ 3 < R * S ∧ (a ≤ 3 ∨ b = 2)))) ∧
     (a = 3 → 3 ≤ b → P ^ 3 < R ^ 2 ∧ S < P * R) ∧
     (a = 4 → b = 1 → S < P * R ∧ P ^ 5 < R ^ 4) ∧
    ((c = 1 ∧ ((b = 1 ∧ a ≤ 4) ∨ b = 2 ∨ (b = 3 ∧ a ≤ 3) ∨
        (b = 4 ∧ a = 2))) ∨
      (c = 2 ∧ ((b = 1 ∧ a ≤ 3) ∨ (b = 2 ∧ a ≤ 4) ∨ (b = 3 ∧ a = 2))) ∨
      (c = 3 ∧ S < P ^ 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b ≤ 3) ∨ (a = 3 ∧ b = 1))))) ∧
    let X := ((p : ℤ) ^ a) ^ 2
    let Y := ((r : ℤ) ^ b) ^ 2
    let A := ((p : ℤ) * X - 1) / ((p : ℤ) - 1)
    let B := ((r : ℤ) * Y - 1) / ((r : ℤ) - 1)
    let L := ((q : ℤ) + 1) * X * Y
    let F := L - (q : ℤ) * A * B
    let D := L % F
    0 < F ∧ (s : ℤ) = L / F ∧ 0 < D ∧ D * (s + 1 : ℤ) < F ∧
      D * (s + 1 : ℤ) ∣ F - 1 ∧ ((s : ℤ) ^ c) ^ 2 =
      1 + ((s : ℤ) - 1) * ((F - 1) / D) ∧
    ((q : ℤ) ∣ (p : ℤ) ^ a * (r : ℤ) ^ b * (s : ℤ) ^ c - 1 ∨
     (q : ℤ) ∣ (p : ℤ) ^ a * (r : ℤ) ^ b * (s : ℤ) ^ c + 1) := by
  have hqz : (3 : ℤ) < q := by omega
  have hpz : (q : ℤ) + 1 < p := by omega
  have hrz : (p : ℤ) < r := by omega
  have hsz : (r : ℤ) < s := by omega
  have hoq : Odd (q : ℤ) := (hq.odd_of_ne_two (by omega)).natCast
  have hop : Odd (p : ℤ) := (hp.odd_of_ne_two (by omega)).natCast
  have hor : Odd (r : ℤ) := (hr.odd_of_ne_two (by omega)).natCast
  have hos : Odd (s : ℤ) := (hs.odd_of_ne_two (by omega)).natCast
  have hp1 : 1 < (p : ℤ) := by omega
  have hr1 : 1 < (r : ℤ) := by omega
  have hs1 : 1 < (s : ℤ) := by omega
  have hga := OMA.R_mo_235576_R2.geometric_int hp a
  have hgb := OMA.R_mo_235576_R2.geometric_int hr b
  have hgc := OMA.R_mo_235576_R2.geometric_int hs c
  have he := triple_balance hp1 hga h
  have hga0 := hg
  zify [show 1 ≤ p by omega,show 1 ≤ r by omega,show 1 ≤ s by omega] at hg
  have hq5 : (5 : ℤ) ≤ q := by obtain ⟨k,hk⟩ := hoq; omega
  obtain ⟨_,_,_,_,hca,hcb,_⟩ := bounded_shapes hq5 hpz hrz hsz hoq hop hor hos ha hb hc
    rfl rfl rfl hga hgb hgc hg he
  have hq12 := small_quotient hp hr hs hq hq3 hqp hpr hrs ha hb hc hga0 h hca hcb
  obtain ⟨_,_,_,_,_,_,_,hrest⟩ := necessary hp hr hs hq hq3 hqp hpr hrs ha hb hc hga0 h
  refine ⟨hq12,?_,?_,hrest⟩
  · rintro rfl rfl rfl
    exact connected_spread hp hr hs hq hq3 hqp hpr hrs h
  have five : Nat.Prime 5 := by decide
  exact classified_shapes (by omega) hpz hrz hsz hoq hop hor hos
    (prime_not_dvd_cast hp Nat.prime_three (show 3 < p by omega)) (prime_not_dvd_cast hq Nat.prime_three hq3)
    (prime_not_dvd_cast hr Nat.prime_three (show 3 < r by omega)) (prime_not_dvd_cast hs Nat.prime_three (show 3 < s by omega))
    (prime_not_dvd_cast hp five (show 5 < p by omega)) (prime_not_dvd_cast hq five (show 5 < q by omega))
    (prime_not_dvd_cast hr five (show 5 < r by omega)) (prime_not_dvd_cast hs five (show 5 < s by omega))
    ha hb hc rfl rfl rfl
    hga hgb hgc hg he

end ThreeOddPrimes

namespace ThreeOddPrimes

lemma quotient_nonsquare {q t v : ℤ}
    (hq : Prime q) (hq3 : 3 < q) (ht : 0 < t) (hv : 0 < v)
    (he : (q+1)*t^2 = v^2) : False := by
  have hdiv : t ∣ v := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp
    exact ⟨q+1,by rw [← he, mul_comm]⟩
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 0 < k := pos_of_mul_pos_right (hk ▸ hv : 0 < t*k) ht.le
  have h : q+1 = k^2 := by
    apply mul_right_cancel₀ (show t^2 ≠ 0 by positivity)
    rw [he,hk,mul_pow,mul_comm]
  have hk3 : 3 ≤ k := by
    by_contra! hn
    have : k^2 ≤ (2:ℤ)^2 := by gcongr; omega
    omega
  have hl : k+1 < q := by nlinarith only [h,hk3]
  have hd : q ∣ (k-1)*(k+1) := ⟨1,by linear_combination -h⟩
  rcases hq.dvd_or_dvd hd with h₁|h₂
  · have := Int.le_of_dvd (by omega) h₁
    omega
  · have := Int.le_of_dvd (by omega) h₂
    omega

lemma split_unit_factor {s C : ℤ} {c : ℕ} (hs : 1 < s)
    (hc : 2 ≤ c) (hc4 : c ≤ 4)
    (he : (s-1)*C+1 = s*(s^c)^2) :
    ∃ U : ℤ, C+s=(s+1)*U ∧ s+1 ∣ U+(c:ℤ)-1 := by
  have hne : s-1 ≠ 0 := by omega
  interval_cases c
  · refine ⟨s^3+s+1, ?_, s^2-s+2,?_⟩
    · apply mul_left_cancel₀ hne
      linear_combination he
    · push_cast
      ring
  · refine ⟨s^5+s^3+s+1, ?_, s^4-s^3+2*s^2-2*s+3,?_⟩
    · apply mul_left_cancel₀ hne
      linear_combination he
    · push_cast
      ring
  · refine ⟨s^7+s^5+s^3+s+1, ?_, s^6-s^5+2*s^4-2*s^3+3*s^2-3*s+4,?_⟩
    · apply mul_left_cancel₀ hne
      linear_combination he
    · push_cast
      ring

lemma avoid_unit_power {t s U W : ℤ} {c a : ℕ} (ht : Prime t) (ht3 : 3 < t)
    (hs : 1 < s) (ho : Odd t) (hs' : Odd s) (hc : 2 ≤ c) (hc4 : c ≤ 4)
    (hU : s+1 ∣ U+(c:ℤ)-1)
    (he : W*(t^a)^2 = (s+1)*U) (hgap : s < (t^a)^2) :
    ¬t ∣ s+1 := by
  have hx : (t^a)^2 ∣ (s+1)*U := ⟨W, by rw [← he,mul_comm]⟩
  rw [← pow_mul] at hx
  intro h
  have hn : ¬ t ∣ U := by
    intro h'
    have hh : t ∣ (c:ℤ)-1 := by
      rw [show (c:ℤ)-1 = (U+(c:ℤ)-1)-U by ring]
      exact dvd_sub (h.trans hU) h'
    have := Int.le_of_dvd (by omega) hh
    omega
  have hh := ht.pow_dvd_of_dvd_mul_right _ hn hx
  rw [pow_mul] at hh
  have heq := Int.le_of_dvd (by omega) hh
  have ho' : Odd ((t^a)^2) := ho.pow.pow
  obtain ⟨k,hk⟩ := ho'
  obtain ⟨u,hu⟩ := hs'
  omega

lemma strip_unit_power {t s U W : ℤ} {a : ℕ} (ht : Prime t) (ht3 : 3 < t)
    (hn : ¬ t ∣ s+1) (he : W*(t^a)^2 = (s+1)*U) : ∃ V : ℤ, W=(s+1)*V := by
  have ht0 : 0 < t := by omega
  have hx : (t^a)^2 ∣ (s+1)*U := ⟨W, by rw [← he,mul_comm]⟩
  rw [← pow_mul] at hx
  obtain ⟨v,hv⟩ := ht.pow_dvd_of_dvd_mul_left _ hn hx
  rw [pow_mul] at hv
  refine ⟨v,?_⟩
  apply mul_right_cancel₀ (show (t^a)^2 ≠ 0 by positivity)
  rw [he,hv]
  ring

set_option maxHeartbeats 900000 in
lemma unit_pair_size {q p r s X Y Z A B C : ℤ} {c : ℕ}
    (hq : 3 < q) (hp : q+1 < p) (hr : 1 < r) (hs : 1 < s)
    (hc : 2 ≤ c) (hx : p^2 ≤ X) (hy : r^2 ≤ Y) (hz : Z = (s^c)^2)
    (ha : (p-1)*A+1=p*X) (hb : (r-1)*B+1=r*Y) (hC : (s-1)*C+1=s*Z)
    (he : (q+1)*X*Y*Z=q*A*B*C+1) (hu : (q+1)*X*Y=C+s) : s < X := by
  have hp1 : 1 < p := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hs2 : s^2 ≤ s^c := pow_le_pow_right₀ hs.le hc
  have hsz : s^2 ≤ Z := by
    rw [hz,← pow_mul]
    exact pow_le_pow_right₀ hs.le (by omega)
  obtain ⟨hpX,hxA,_,_⟩ := basic_size hp1 hx ha
  have hrY := (basic_size hr hy hb).1
  obtain ⟨hsZ,hzC,_,hC'⟩ := basic_size hs hsz hC
  have hX : 0 < X := by omega
  have hY : 0 < Y := by omega
  have hZ : 0 < Z := by omega
  have hk : 0 < q*A := mul_pos hq0 (by omega)
  have hY' : Y < Z := by
    have h1 : 4*Y ≤ (q+1)*X*Y := by
      have h2 : 4 ≤ (q+1)*X := by nlinarith only [hq,hX]
      gcongr
    linarith only [hu,h1,hC',hsZ,hZ]
  have hrs : r ≤ s^c := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hy.trans (hY'.le.trans hz.le)
  by_contra! hxs
  have hw : p^2*X*r ≤ Z := by
    calc
      p^2*X*r ≤ s*s*s^c := by gcongr; omega
      _ ≤ s^c*s^c := by rw [← sq s]; gcongr
      _ = Z := by rw [hz,sq (s^c)]
  have hK : q*A ≤ (p-1)*X :=
    (level_factor hq0 hp hx ha).le.trans (mul_le_mul_of_nonneg_right (by omega) hX.le)
  have h := pair_residual hr hs hk hrY hsZ hb hC he
  have hy' := rescale_pair hp1 hr0 hs0 hX hY hZ hk hK h hw
  have hlu : (q+1)*X*Y ≤ Z := by
    calc
      (q+1)*X*Y ≤ p*X*(p*X*s) := by gcongr
      _ = p^2*X^2*s := by ring
      _ ≤ s*s^2*s := by gcongr; omega
      _ = (s^2)^2 := by ring
      _ ≤ (s^c)^2 := by gcongr
      _ = Z := hz.symm
  omega

set_option maxHeartbeats 1300000 in
lemma not_unit {p r s q X Y Z A B C : ℤ} {a b c : ℕ}
    (hpp : Prime p) (hrr : Prime r) (hqq : Prime q)
    (hq : 3 < q) (hp : q+1 < p) (hr : q+1 < r) (hs : q+1 < s)
    (hop : Odd p) (hor : Odd r) (hos : Odd s)
    (hx : p^2 ≤ X) (hy : r^2 ≤ Y)
    (hX : X=(p^a)^2) (hY : Y=(r^b)^2) (hZ : Z=(s^c)^2)
    (hc : 0 < c) (hc4 : c ≤ 4)
    (ha : (p-1)*A+1=p*X) (hb : (r-1)*B+1=r*Y) (hC : (s-1)*C+1=s*Z)
    (he : (q+1)*X*Y*Z=q*A*B*C+1) (hu : (q+1)*X*Y=C+s) : False := by
  have hs1 : 1 < s := by omega
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hC' : (s-1)*C+1=s*(s^c)^2 := by rwa [← hZ]
  by_cases h1 : c = 1
  · rw [h1,pow_one] at hC'
    apply quotient_nonsquare (t:=p^a*r^b) (v:=s+1) hqq hq (by positivity) (by omega)
    apply mul_left_cancel₀ (show s-1 ≠ 0 by omega)
    rw [mul_pow,← hX,← hY,← mul_assoc (q+1),hu]
    linear_combination hC'
  have hc2 : 2 ≤ c := by omega
  have hsx := unit_pair_size hq hp (by omega) hs1 hc2 hx hy hZ ha hb hC he hu
  have hsy : s < Y := by
    apply unit_pair_size hq hr (by omega) hs1 hc2 hy hx hZ hb ha hC
    · linarith only [he]
    · linarith only [hu]
  obtain ⟨U,heU,hU⟩ := split_unit_factor hs1 hc2 hc4 hC'
  rw [heU,hX,hY] at hu
  rw [hY] at hsy
  rw [hX] at hsx
  have hu' : (q+1)*(r^b)^2*(p^a)^2=(s+1)*U := by linarith only [hu]
  have hnr := avoid_unit_power hrr (by omega) hs1 hor hos hc2 hc4 hU hu hsy
  have hnp := avoid_unit_power hpp (by omega) hs1 hop hos hc2 hc4 hU hu' hsx
  obtain ⟨V,hV⟩ := strip_unit_power hrr (by omega) hnr hu
  obtain ⟨k,hk⟩ := strip_unit_power hpp (by omega) hnp hV
  have := Int.le_of_dvd (show 0 < q+1 by omega) (show s+1 ∣ q+1 from ⟨k,hk⟩)
  omega

set_option maxHeartbeats 1000000 in
lemma sharp_component {p r s q X Y Z A B C : ℤ} {a b c : ℕ}
    (hpp : Prime p) (hrr : Prime r) (hqq : Prime q)
    (hq : 3 < q) (hp : q+1 < p) (hr : q+1 < r) (hs : q+1 < s)
    (hop : Odd p) (hor : Odd r) (hos : Odd s) (hoq : Odd q)
    (hx : p^2 ≤ X) (hy : r^2 ≤ Y) (hz : s^2 ≤ Z)
    (hX : X=(p^a)^2) (hY : Y=(r^b)^2) (hZ : Z=(s^c)^2)
    (hc : 0 < c) (hc4 : c ≤ 4)
    (ha : (p-1)*A+1=p*X) (hb : (r-1)*B+1=r*Y) (hC : (s-1)*C+1=s*Z)
    (he : (q+1)*X*Y*Z=q*A*B*C+1) :
    let L := (q+1)*X*Y
    3 ≤ L-s*(L-q*A*B) ∧ 3*Z < L := by
  let L := (q+1)*X*Y
  let D := L-s*(L-q*A*B)
  have hp1 : 1 < p := by omega
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  obtain ⟨_,hxa,_,_⟩ := basic_size hp1 hx ha
  obtain ⟨_,hyb,_,_⟩ := basic_size hr1 hy hb
  obtain ⟨hsz,hzc,_,_⟩ := basic_size hs1 hz hC
  have hq0 : 0 < q := by omega
  have ha0 : 0 < A := lt_of_le_of_lt ((sq_nonneg p).trans hx) hxa
  have hb0 : 0 < B := lt_of_le_of_lt ((sq_nonneg r).trans hy) hyb
  have hD : 0 < D := pos_component (level_ne hoq hos X Y) hzc (by omega) (by positivity) hC he
  have hDC : L = D*C+s := (component_id hC he).1
  have h1 : D ≠ 1 := by
    intro h
    rw [h,one_mul] at hDC
    exact not_unit hpp hrr hqq hq hp hr hs hop hor hos hx hy hX hY hZ hc hc4 ha hb hC he hDC
  have heL : Even L := (hoq.add_one.mul_right _).mul_right _
  have hD3 : 3 ≤ D := by
    by_contra! hn
    rw [show D=2 by omega] at hDC
    obtain ⟨k,hk⟩ := heL
    obtain ⟨m,hm⟩ := hos
    omega
  refine ⟨hD3,?_⟩
  change 3*Z < L
  linarith only [hDC,hzc,hs1,mul_le_mul_of_nonneg_right hD3 (show 0 ≤ C by omega)]

set_option maxHeartbeats 1050000 in
lemma last_gap {p r s q a b c : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (hq3 : 3 < q) (hqp : q + 1 < p) (hpr : p < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hc3 : c ≤ 3)
    (h : ((p : ℤ) ^ a) ^ 2 *
      ((p : ℤ) * q * ((sigma 1 ((r ^ b) ^ 2) : ℤ) * (sigma 1 ((s ^ c) ^ 2) : ℤ)) -
        ((q : ℤ) + 1) * ((p : ℤ) - 1) * (((r : ℤ) ^ b) ^ 2 * ((s : ℤ) ^ c) ^ 2)) =
        (q : ℤ) * ((sigma 1 ((r ^ b) ^ 2) : ℤ) * (sigma 1 ((s ^ c) ^ 2) : ℤ)) - ((p : ℤ) - 1)) :
    let X := ((p : ℤ) ^ a) ^ 2
    let Y := ((r : ℤ) ^ b) ^ 2
    let A := ((p : ℤ) * X - 1) / ((p : ℤ) - 1)
    let B := ((r : ℤ) * Y - 1) / ((r : ℤ) - 1)
    let L := ((q : ℤ) + 1) * X * Y
    let F := L - (q : ℤ) * A * B
    let D := L % F
    (s : ℤ) = L / F → 3 ≤ D := by
  have hqz : (3 : ℤ) < q := by omega
  have hpz : (q : ℤ) + 1 < p := by omega
  have hrz : (p : ℤ) < r := by omega
  have hsz : (r : ℤ) < s := by omega
  have hoq : Odd (q : ℤ) := (hq.odd_of_ne_two (by omega)).natCast
  have hop : Odd (p : ℤ) := (hp.odd_of_ne_two (by omega)).natCast
  have hor : Odd (r : ℤ) := (hr.odd_of_ne_two (by omega)).natCast
  have hos : Odd (s : ℤ) := (hs.odd_of_ne_two (by omega)).natCast
  have hp1 : 1 < (p : ℤ) := by omega
  have hr1 : 1 < (r : ℤ) := by omega
  have hs1 : 1 < (s : ℤ) := by omega
  have hga := OMA.R_mo_235576_R2.geometric_int hp a
  have hgb := OMA.R_mo_235576_R2.geometric_int hr b
  have hgc := OMA.R_mo_235576_R2.geometric_int hs c
  have he := triple_balance hp1 hga h
  have hsh := sharp_component (Nat.prime_iff_prime_int.mp hp) (Nat.prime_iff_prime_int.mp hr)
    (Nat.prime_iff_prime_int.mp hq) hqz hpz (by omega) (by omega) hop hor hos hoq
    (positive_square hp ha) (positive_square hr hb) (positive_square hs hc)
    rfl rfl rfl hc (by omega) hga hgb hgc he
  dsimp only
  rw [← geometric_formula hp a,← geometric_formula hr b]
  intro hsf
  rw [Int.emod_def,← hsf,mul_comm _ (s : ℤ)]
  exact hsh.1

end ThreeOddPrimes

-- The squarefree case, with the two signs separated by their spacing bounds.
def H1 : Prop :=
  ∀ p r q a b : ℕ, p.Prime → r.Prime → q.Prime →
    12 < q → q+1 < p → p < r → 0 < a → 0 < b →
    a = 1 ∧ b = 1 →
    let P := (p : ℤ)
    let R := (r : ℤ)
    let Q := (q : ℤ)
    let X := (P^a)^2
    let Y := (R^b)^2
    let A := (P*X-1)/(P-1)
    let B := (R*Y-1)/(R-1)
    let L := (Q+1)*X*Y
    let F := L-Q*A*B
    let S := L/F
    let D := L%F
    P < 3*(Q+1) → (P-Q-1)*R < 2*(Q+1)*(P-1) →
    0 < F → R < S → S.toNat.Prime → S < (Q+1)*P^2*(R-1) →
    (1 < a → 0 < (P-Q-1)*R-(Q+1)*(P-1) ∧ S < (Q+1)*(P-1)*R ∧ R*S < P^6) →
    Q = P*R*S/(P*R+P*S+R*S) →
    Q = P*R*S/(P*R+P*S+R*S-P-R-S+1) →
    ((Q ∣ P * R * S - 1 ∧ 11*p < 4*S.toNat) ∨
      (Q ∣ P * R * S + 1 ∧ 7*p < 3*S.toNat)) →
    3 ≤ D → D*(S+1) < F → D*(S+1) ∣ F-1 →
    (S^1)^2 ≠ 1+(S-1)*((F-1)/D)

-- Third exponent one with at least one larger exponent.
def H2 : Prop :=
  ∀ p r q a b : ℕ, p.Prime → r.Prime → q.Prime →
    12 < q → q+1 < p → p < r → 0 < a → 0 < b →
    ((b = 1 ∧ 2 ≤ a ∧ a ≤ 4) ∨ (b = 2 ∧ a ≤ 4) ∨ (b = 3 ∧ a ≤ 3) ∨ (b = 4 ∧ a = 2)) →
    let P := (p : ℤ)
    let R := (r : ℤ)
    let Q := (q : ℤ)
    let X := (P^a)^2
    let Y := (R^b)^2
    let A := (P*X-1)/(P-1)
    let B := (R*Y-1)/(R-1)
    let L := (Q+1)*X*Y
    let F := L-Q*A*B
    let S := L/F
    let D := L%F
    P < 3*(Q+1) → (P-Q-1)*R < 2*(Q+1)*(P-1) →
    0 < F → R < S → S.toNat.Prime → S < (Q+1)*P^2*(R-1) →
    (1 < a → 0 < (P-Q-1)*R-(Q+1)*(P-1) ∧ S < (Q+1)*(P-1)*R ∧ R*S < P^6) →
    Q = P*R*S/(P*R+P*S+R*S) →
    Q = P*R*S/(P*R+P*S+R*S-P-R-S+1) →
    (Q ∣ P^a * R^b * S^1 - 1 ∨ Q ∣ P^a * R^b * S^1 + 1) →
    (a = 3 → 3 ≤ b → P^3 < R^2 ∧ S < P*R) →
    (a = 4 → b = 1 → S < P*R ∧ P^5 < R^4) →
    3 ≤ D → D*(S+1) < F → D*(S+1) ∣ F-1 →
    (S^1)^2 ≠ 1+(S-1)*((F-1)/D)

-- Third exponent two.
def H3 : Prop :=
  ∀ p r q a b : ℕ, p.Prime → r.Prime → q.Prime →
    12 < q → q+1 < p → p < r → 0 < a → 0 < b →
    ((b = 1 ∧ a ≤ 3) ∨ (b = 2 ∧ a ≤ 4) ∨ (b = 3 ∧ a = 2)) →
    let P := (p : ℤ)
    let R := (r : ℤ)
    let Q := (q : ℤ)
    let X := (P^a)^2
    let Y := (R^b)^2
    let A := (P*X-1)/(P-1)
    let B := (R*Y-1)/(R-1)
    let L := (Q+1)*X*Y
    let F := L-Q*A*B
    let S := L/F
    let D := L%F
    P < 3*(Q+1) → (P-Q-1)*R < 2*(Q+1)*(P-1) →
    0 < F → R < S → S.toNat.Prime → S < (Q+1)*P^2*(R-1) →
    (1 < a → 0 < (P-Q-1)*R-(Q+1)*(P-1) ∧ S < (Q+1)*(P-1)*R ∧ R*S < P^6) →
    Q = P*R*S/(P*R+P*S+R*S) →
    Q = P*R*S/(P*R+P*S+R*S-P-R-S+1) →
    (Q ∣ P^a * R^b * S^2 - 1 ∨ Q ∣ P^a * R^b * S^2 + 1) →
    (2 ≤ b → ((a = 1 ∧ b = 2 ∧ 7*R < 3*S) ∨
      (2 ≤ a ∧ P^3 < R*S ∧ (a ≤ 3 ∨ b = 2)))) →
    3 ≤ D → D*(S+1) < F → D*(S+1) ∣ F-1 →
    (S^2)^2 ≠ 1+(S-1)*((F-1)/D)

-- Third exponent three.
def H4 : Prop :=
  ∀ p r q a b : ℕ, p.Prime → r.Prime → q.Prime →
    12 < q → q+1 < p → p < r → 0 < a → 0 < b →
    ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b ≤ 3) ∨ (a = 3 ∧ b = 1)) →
    let P := (p : ℤ)
    let R := (r : ℤ)
    let Q := (q : ℤ)
    let X := (P^a)^2
    let Y := (R^b)^2
    let A := (P*X-1)/(P-1)
    let B := (R*Y-1)/(R-1)
    let L := (Q+1)*X*Y
    let F := L-Q*A*B
    let S := L/F
    let D := L%F
    P < 3*(Q+1) → (P-Q-1)*R < 2*(Q+1)*(P-1) →
    0 < F → R < S → S.toNat.Prime → S < (Q+1)*P^2*(R-1) →
    (1 < a → 0 < (P-Q-1)*R-(Q+1)*(P-1) ∧ S < (Q+1)*(P-1)*R ∧ R*S < P^6) →
    Q = P*R*S/(P*R+P*S+R*S) →
    Q = P*R*S/(P*R+P*S+R*S-P-R-S+1) →
    (Q ∣ P^a * R^b * S^3 - 1 ∨ Q ∣ P^a * R^b * S^3 + 1) →
    S < P^2 →
    (2 ≤ b → ((a = 1 ∧ b = 2 ∧ 7*R < 3*S) ∨
      (2 ≤ a ∧ P^3 < R*S ∧ (a ≤ 3 ∨ b = 2)))) →
    3 ≤ D → D*(S+1) < F → D*(S+1) ∣ F-1 →
    (S^3)^2 ≠ 1+(S-1)*((F-1)/D)

set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_235576_R2_H3_R1.H1 := by
  intro h₁ h₂ h₃ h₄ p a r b s c q hp hr hs hq hq3 hqp hpr hrs ha hb hc hg
  dsimp only
  intro _ h
  obtain ⟨hq12,hspread,hshape,hex⟩ :=
    ThreeOddPrimes.constraints hp hr hs hq hq3 hqp hpr hrs ha hb hc hg h
  obtain ⟨hpl,hrl,hsl,haa,ha4,_,hc3,hql,hqu,hpair,h33,h41,ht⟩ := hshape
  obtain ⟨hf,hsf,hd,hds,hdv,hval,hsign⟩ := hex
  have hrs' : (r : ℤ) < s := by omega

  have hd3 := ThreeOddPrimes.last_gap hp hr hs hq hq3 hqp hpr hrs ha hb hc hc3 h hsf

  rcases ht with h1 | h2 | h3
  · obtain ⟨rfl,hab⟩ := h1
    by_cases hh : a = 1 ∧ b = 1
    · have hh₁ := h₁ p r q a b hp hr hq hq12 hqp hpr ha hb hh
      dsimp only at hh₁
      rw [← hsf, Int.toNat_natCast] at hh₁
      exact hh₁ hpl hrl hf hrs' hs hsl haa hql hqu (hspread hh.1 hh.2 rfl) hd3 hds hdv hval
    · have hh₂ := h₂ p r q a b hp hr hq hq12 hqp hpr ha hb (by omega)
      dsimp only at hh₂
      rw [← hsf, Int.toNat_natCast] at hh₂
      exact hh₂ hpl hrl hf hrs' hs hsl haa hql hqu hsign h33 h41 hd3 hds hdv hval
  · obtain ⟨rfl,hab⟩ := h2
    have hh₃ := h₃ p r q a b hp hr hq hq12 hqp hpr ha hb hab
    dsimp only at hh₃
    rw [← hsf, Int.toNat_natCast] at hh₃
    exact hh₃ hpl hrl hf hrs' hs hsl haa hql hqu hsign (fun hb2 => hpair hb2 le_rfl) hd3 hds hdv hval
  · obtain ⟨rfl,hsp,hab⟩ := h3
    have hh₄ := h₄ p r q a b hp hr hq hq12 hqp hpr ha hb hab
    dsimp only at hh₄
    rw [← hsf, Int.toNat_natCast] at hh₄
    exact hh₄ hpl hrl hf hrs' hs hsl haa hql hqu hsign hsp
      (fun hb2 => hpair hb2 (by decide)) hd3 hds hdv hval

end OMA.R_mo_235576_R2_H3_R1_H1_R1
