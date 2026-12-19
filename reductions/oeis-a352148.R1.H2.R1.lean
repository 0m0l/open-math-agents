import OMAReductions.R_oeis_a352148_R1

import Mathlib.Data.Nat.Sqrt


/-! Decimal leading and trailing blocks for odd cores in OEIS A352148. -/

namespace A352148

open OMA.S_oeis_a352148 (P)

/-- Multiplying a decimal 0/1 mask by a single digit produces no carries. -/
theorem allowed_of_mask {d m : ℕ} (hd : d < 10)
    (hm : ∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1) :
    ∀ x ∈ Nat.digits 10 (d * m), x = 0 ∨ x = d := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · simpa [hz] using allowed_zero d
    obtain ⟨hunit, htail⟩ := (allowed_step 1 m).1 hm
    have htail' := ih (m / 10) (Nat.div_lt_self (by omega) (by decide)) htail
    have hsplit : d * m = d * (m % 10) + 10 * (d * (m / 10)) := by
      calc
        d * m = d * (m % 10 + 10 * (m / 10)) := congrArg (d * ·) (Nat.mod_add_div m 10).symm
        _ = _ := by ring
    rw [hsplit]
    rcases hunit with hunit | hunit
    · rw [hunit, Nat.mul_zero]
      exact (allowed_cons (by decide : 0 < 10)).2 ⟨Or.inl rfl, htail'⟩
    · rw [hunit, Nat.mul_one]
      exact (allowed_cons hd).2 ⟨Or.inr rfl, htail'⟩

private theorem square_triangular (h : ℕ) :
    (2 * h + 1)^2 = 1 + 8 * (h * (h + 1) / 2) := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self h
  have hprod : h * (h + 1) = 2 * (h * (h + 1) / 2) := by omega
  calc
    (2 * h + 1)^2 = 1 + 4 * (h * (h + 1)) := by ring
    _ = _ := by omega

/-- Positive triangular indices with agreeing nonzero digits have a decimal-mask
square certificate. Conversely, the certificate restores those digits. -/
theorem p_iff_square_mask {h : ℕ} (hh : 0 < h) :
    P h ↔ ∃ d m : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1) ∧
      (2 * h + 1)^2 = 1 + 8 * d * m := by
  constructor
  · rintro ⟨d, hd⟩
    have hpos : 0 < h * (h + 1) / 2 := by
      have hb := Nat.mul_le_mul (show 1 ≤ h by omega) (show 2 ≤ h + 1 by omega)
      omega
    have hrange : 1 ≤ d ∧ d ≤ 9 := by
      by_contra hbad
      have hallzero : ∀ x ∈ Nat.digits 10 (h * (h + 1) / 2), x = 0 ∨ x = 0 := by
        intro x hx
        have hlt := Nat.digits_lt_base (by decide : 1 < 10) hx
        rcases hd x hx with he | he
        · exact Or.inl he
        · omega
      obtain ⟨m, he, _⟩ := mask_of_allowed hallzero
      simp at he
      omega
    obtain ⟨m, he, hm⟩ := mask_of_allowed hd
    refine ⟨d, m, hrange.1, hrange.2, hm, ?_⟩
    rw [square_triangular, he]
    ring
  · rintro ⟨d, m, _, hd, hm, he⟩
    rw [square_triangular, Nat.mul_assoc 8 d m] at he
    have htri : h * (h + 1) / 2 = d * m := by omega
    refine ⟨d, ?_⟩
    rw [htri]
    exact allowed_of_mask (by omega) hm

/-- A square root congruent to 3 modulo 4 gives the odd index `(r - 1) / 2`. -/
theorem odd_p_of_square_mask {r d m : ℕ} (hr : r % 4 = 3) (hd : 1 ≤ d) (hd' : d ≤ 9)
    (hm : ∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1)
    (he : r^2 = 1 + 8 * d * m) :
    ∃ h : ℕ, h % 2 = 1 ∧ 2 * h + 1 = r ∧ P h := by
  let h := (r - 1) / 2
  have hh : h % 2 = 1 := by dsimp [h]; omega
  have hr' : 2 * h + 1 = r := by dsimp [h]; omega
  refine ⟨h, hh, hr', (p_iff_square_mask (by omega)).2 ⟨d, m, hd, hd', hm, ?_⟩⟩
  simpa only [hr'] using he

end A352148

namespace A352148
open OMA.S_oeis_a352148

private theorem odd_mask_last {h k : ℕ} (hk : 1 ≤ k) :
    (h + 10 ^ k * h ^ 2) % 10 = h % 10 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : h + 10 ^ (1 + j) * h ^ 2 = h + 10 * (10 ^ j * h ^ 2) := by
    rw [pow_add, pow_one, Nat.mul_assoc]
  rw [hm]
  omega

/-- For a shifted odd core, the triangular-number digit test is a mask test. -/
theorem odd_shift_iff_mask {h k : ℕ} (hk : 1 ≤ k) (ho : h % 2 = 1) :
    P (h * 10 ^ k) ↔ (∀ x ∈ Nat.digits 10 (h + 10 ^ k * h ^ 2), x = 0 ∨ x = 1) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have hk' : k = j + 1 := by omega
  let n := h + 10 ^ k * h ^ 2
  have he : (h * 10 ^ k) * (h * 10 ^ k + 1) / 2 = 10 ^ j * (5 * n) := by
    dsimp [n]
    rw [hk', triangular_shift]
    ring
  constructor
  · rintro ⟨d, hd⟩
    change (∀ x ∈ Nat.digits 10 ((h * 10 ^ k) * (h * 10 ^ k + 1) / 2),
      x = 0 ∨ x = d) at hd
    rw [he, allowed_shift] at hd
    have hnmod : n % 10 = h % 10 := odd_mask_last hk
    have hu : (5 * n) % 10 = 5 := by omega
    have hd5 : d = 5 := by
      have := ((allowed_step d _).1 hd).1
      omega
    subst d
    obtain ⟨m, hm, hmask⟩ := mask_of_allowed hd
    have hnm : n = m := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hm
    change ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = 1
    rwa [hnm]
  · intro hm
    refine ⟨5, ?_⟩
    rw [he, allowed_shift]
    exact allowed_of_mask (by decide : 5 < 10) hm

theorem odd_shift_core_last {h k : ℕ} (hk : 1 ≤ k) (ho : h % 2 = 1)
    (hp : P (h * 10 ^ k)) : h % 10 = 1 := by
  have hm := (odd_shift_iff_mask hk ho).1 hp
  have hl := ((allowed_step 1 _).1 hm).1
  rw [odd_mask_last hk] at hl
  omega


end A352148

namespace A352148

theorem mask_parts {n : ℕ} (k : ℕ)
    (hm : ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = 1) :
    (∀ x ∈ Nat.digits 10 (n % 10 ^ k), x = 0 ∨ x = 1) ∧
    (∀ x ∈ Nat.digits 10 (n / 10 ^ k), x = 0 ∨ x = 1) := by
  apply (allowed_blocks k (Nat.mod_lt _ (by positivity))).mp
  simpa only [Nat.mod_add_div] using hm

/-- Splitting at the shift gives two exact, and independent, digit tests. -/
theorem overlap_masks (h k : ℕ) :
    (∀ x ∈ Nat.digits 10 (h + 10 ^ k * h ^ 2), x = 0 ∨ x = 1) ↔
    (∀ x ∈ Nat.digits 10 (h % 10 ^ k), x = 0 ∨ x = 1) ∧
    (∀ x ∈ Nat.digits 10 (h ^ 2 + h / 10 ^ k), x = 0 ∨ x = 1) := by
  have e : h + 10 ^ k * h ^ 2 =
      h % 10 ^ k + 10 ^ k * (h ^ 2 + h / 10 ^ k) := by
    have ha := Nat.mod_add_div h (10 ^ k)
    nlinarith only [ha]
  rw [e]
  exact allowed_blocks _ (Nat.mod_lt _ (by positivity))

/-- The leading block of the mask has the scaled core as its integer square root. -/
theorem leading_mask (h k : ℕ)
    (hm : ∀ x ∈ Nat.digits 10 (h + 10 ^ k * h ^ 2), x = 0 ∨ x = 1) :
    ∃ c, (∀ x ∈ Nat.digits 10 c, x = 0 ∨ x = 1) ∧ h / 10^k = Nat.sqrt c ∧
      c < (h / 10^k + 1)^2 := by
  let Q := 10^k
  let b := h / Q
  let n := h + Q * h^2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have he : 10^(k*3) = Q^3 := pow_mul _ _ _
  have cm := (mask_parts (k*3) hm).2
  rw [he] at cm
  refine ⟨n/Q^3, cm, ?_⟩
  have hb : Q*b ≤ h := Nat.mul_div_le _ _
  have hup : h+1 ≤ Q*(b+1) := by
    have hr := Nat.mod_lt h hQ
    have eqn := Nat.mod_add_div h Q
    dsimp [b]
    nlinarith only [hr,eqn]
  have low : b^2 ≤ n / Q^3 := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < Q^3)).2
    calc
      b^2 * Q^3 = Q*(Q*b)^2 := by ring
      _ ≤ Q*h^2 := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hb _)
      _ ≤ n := Nat.le_add_left _ _
  have high : n / Q^3 < (b+1)^2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < Q^3)).2
    calc
      n < Q*(h+1)^2 := by
        dsimp [n]
        have aux := Nat.le_mul_of_pos_left (2*h+1) hQ
        nlinarith only [aux]
      _ ≤ Q*(Q*(b+1))^2 := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hup _)
      _ = (b+1)^2*Q^3 := by ring
  exact ⟨Nat.eq_sqrt'.2 ⟨low,high⟩, high⟩

/-- All suffix widths yield necessary conditions on the same quotient. -/
theorem suffix_mask {h k w : ℕ} (hk : 0 < k) (hw : 0 < w) (hu : h % 10 = 1)
    (hm : ∀ x ∈ Nat.digits 10 (h + 10 ^ k * h ^ 2), x = 0 ∨ x = 1) :
    ∃ j x : ℕ, 1 ≤ j ∧ j ≤ w ∧ x < 10^j ∧ x % 10 = 1 ∧
      (∀ d ∈ Nat.digits 10 x, d = 0 ∨ d = 1) ∧
      (∀ d ∈ Nat.digits 10 (((x+10^j*(h/10^k))^2+h/10^k) % 10^w), d=0 ∨ d=1) := by
  let a := h%10^k
  let b := h/10^k
  let j := min k w
  let x := a % 10^w
  have ha := (overlap_masks h k).1 hm
  have hx := (mask_parts w ha.1).1
  have hj : 0 < j := lt_min hk hw
  have qeq : 10^k ≡ 10^j [MOD 10^w] := by
    by_cases hkw : k ≤ w
    · rw [show j=k from min_eq_left hkw]
    · have hd : 10^w ∣ (10^k : ℕ) := pow_dvd_pow _ (by omega)
      change 10^k % 10^w = 10^j % 10^w
      rw [Nat.mod_eq_zero_of_dvd hd]
      simp [j,min_eq_right (by omega : w ≤ k)]
  have hval : h ≡ x+10^j*b [MOD 10^w] := by
    calc
      h = a+10^k*b := (Nat.mod_add_div ..).symm
      _ ≡ x+10^j*b [MOD 10^w] := (Nat.mod_modEq a _).symm.add (qeq.mul_right b)
  have hdig : 10 ∣ (10^w : ℕ) := dvd_pow_self _ (by omega)
  have hxunit : x%10=1 := by
    have hdig' : 10 ∣ (10^k : ℕ) := dvd_pow_self _ (by omega)
    simpa only [x,a,Nat.mod_mod_of_dvd _ hdig,Nat.mod_mod_of_dvd _ hdig'] using hu
  have hlt : x < 10^j := by
    by_cases hkw : k ≤ w
    · rw [show j=k from min_eq_left hkw]
      exact (Nat.mod_le ..).trans_lt (Nat.mod_lt h (by positivity))
    · rw [show j=w from min_eq_right (by omega)]
      exact Nat.mod_lt _ (by positivity)
  have hs := (mask_parts w ha.2).1
  have heq : (h^2+b)%10^w = ((x+10^j*b)^2+b)%10^w :=
    (hval.pow 2).add_right b
  refine ⟨j,x,hj,min_le_right ..,hlt,hxunit,hx,?_⟩
  change ∀ d ∈ Nat.digits 10 (((x+10^j*b)^2+b)%10^w), d = 0 ∨ d = 1
  rw [← heq]
  exact hs

end A352148

namespace A352148

private theorem mask_drop_units {n : ℕ} (hn : ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = 1) (hunit : n % 10 = 1) :
    ∀ x ∈ Nat.digits 10 (n - 1), x = 0 ∨ x = 1 := by
  have htail := ((allowed_step 1 n).1 hn).2
  have he : n - 1 = 0 + 10 * (n / 10) := by omega
  rw [he]
  exact (allowed_cons (by decide : 0 < 10)).2 ⟨Or.inl rfl, htail⟩

private theorem mask_upper {n : ℕ} (hn : ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = 1) (k : ℕ) :
    ∀ x ∈ Nat.digits 10 (n / 10 ^ k), x = 0 ∨ x = 1 := by
  have hpos : 0 < 10 ^ k := by positivity
  have hmod := Nat.mod_lt n hpos
  have he := Nat.mod_add_div n (10 ^ k)
  exact ((allowed_blocks k hmod).1 (he.symm ▸ hn)).2

private theorem mask_upper_add {n u k : ℕ} (hn : ∀ x ∈ Nat.digits 10 (n + 10 ^ k * u), x = 0 ∨ x = 1) :
    ∀ x ∈ Nat.digits 10 (n / 10 ^ k + u), x = 0 ∨ x = 1 := by
  have hpos : 0 < 10 ^ k := by positivity
  have he : n + 10 ^ k * u = n % 10 ^ k + 10 ^ k * (n / 10 ^ k + u) := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
  rw [he] at hn
  exact ((allowed_blocks k (Nat.mod_lt n hpos)).1 hn).2

/-- A decimal mask ending in 1 has no shifted quadratic mask unless it is 1. -/
theorem core_mask_excluded {h k : ℕ} (hu : h % 10 = 1)
    (hn : h ≠ 1) (hm : ∀ x ∈ Nat.digits 10 h, x = 0 ∨ x = 1)
    (hy : ∀ x ∈ Nat.digits 10 (h + 10 ^ k * h ^ 2), x = 0 ∨ x = 1) : False := by
  obtain ⟨u, t, hu0, hsplit⟩ := decimal_core (m := h - 1) (by omega)
  rw [Nat.mul_comm] at hsplit
  have hcore : ∀ x ∈ Nat.digits 10 u, x = 0 ∨ x = 1 := (allowed_shift 1 u t).1 (hsplit ▸ mask_drop_units hm hu)
  have hu1 : u % 10 = 1 := by
    have := ((allowed_step 1 u).1 hcore).1
    omega
  let a := h / 10 ^ k
  have ha : ∀ x ∈ Nat.digits 10 a, x = 0 ∨ x = 1 := mask_upper hm k
  have hab : ∀ x ∈ Nat.digits 10 (a + h ^ 2), x = 0 ∨ x = 1 := mask_upper_add hy
  have hsquare : h ^ 2 % 10 = 1 := by
    simp [pow_two, Nat.mul_mod h h 10, hu]
  have hunit : (a + h ^ 2) % 10 = 1 := by
    have h1 := ((allowed_step 1 a).1 ha).1
    have h2 := ((allowed_step 1 (a + h ^ 2)).1 hab).1
    omega
  have he : a + h ^ 2 - 1 = a + 10 ^ t * ((h + 1) * u) := by
    have hh : h = 1 + 10 ^ t * u := by omega
    have hsq : h ^ 2 = 1 + 10 ^ t * ((h + 1) * u) := by
      calc
        h ^ 2 = h * h := pow_two h
        _ = h * (1 + 10 ^ t * u) := congrArg (h * ·) hh
        _ = h + h * (10 ^ t * u) := by ring
        _ = 1 + 10 ^ t * ((h + 1) * u) := by nth_rw 1 [hh]; ring
    rw [hsq, ← Nat.add_assoc, Nat.add_comm a 1, Nat.add_assoc, Nat.add_sub_cancel_left]
  have hb := mask_drop_units hab hunit
  rw [he] at hb
  have hc := (allowed_step 1 _).1 (mask_upper ha t)
  have hd := (allowed_step 1 _).1 (mask_upper_add hb)
  have hz : ((h + 1) * u) % 10 = 2 := by
    have hh : (h + 1) % 10 = 2 := by omega
    rw [Nat.mul_mod, hh, hu1]
  omega


end A352148

namespace A352148
open OMA.S_oeis_a352148

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Above 1095, every index whose triangular number has at most fourteen digits
and has equal nonzero digits is a power of ten. -/
theorem bounded_fourteen_digits_inline {m : ℕ} (hm : 1095 < m)
    (hbound : m * (m + 1) / 2 < 10 ^ 14) (hp : P m) :
    ∃ k : ℕ, m = 10 ^ k := by
  let checkTriangle (t : ℕ) : Bool :=
    let discriminant := 8 * t + 1
    let root := discriminant.sqrt
    decide (root ^ 2 ≠ discriminant ∨ root ≤ 2191 ∨
      root = 20001 ∨ root = 200001 ∨ root = 2000001 ∨ root = 20000001)
  let checkMasks (d n : ℕ) : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun acc _ => checkTriangle acc)
      (fun _ scan acc place =>
        scan acc (10 * place) && scan (acc + place * d) (10 * place)) n

  have checkMasks_sound (d n acc place t : ℕ)
      (ht : t < 10 ^ n) (hd : ∀ x ∈ Nat.digits 10 t, x = 0 ∨ x = d)
      (hc : checkMasks d n acc place = true) :
      checkTriangle (acc + place * t) = true := by
    induction n generalizing acc place t with
    | zero =>
      have hz : t = 0 := by simpa using ht
      simpa [hz, checkMasks] using hc
    | succ n ih =>
      have ht' : t / 10 < 10 ^ n := by rw [pow_succ] at ht; omega
      obtain ⟨hl, hd'⟩ := (allowed_step d t).1 hd
      have hc' := Bool.and_eq_true_iff.mp hc
      have he : acc + place * t =
          acc + place * (t % 10) + (10 * place) * (t / 10) := by
        conv_lhs => rw [← Nat.mod_add_div t 10]
        ring
      rw [he]
      rcases hl with hl | hl
      · simpa [hl] using ih _ _ _ ht' hd' hc'.1
      · simpa [hl] using ih _ _ _ ht' hd' hc'.2

  have checkMasks_ok (d : ℕ) (hd : d < 10) :
      checkMasks d 14 0 1 = true := by
    interval_cases d <;> decide +kernel

  have discriminant_triangle (m : ℕ) :
      8 * (m * (m + 1) / 2) + 1 = (2 * m + 1) ^ 2 := by
    have he : m * (m + 1) % 2 = 0 := by
      rw [Nat.mul_mod]
      have h : m % 2 = 0 ∨ (m + 1) % 2 = 0 := by omega
      rcases h with h | h <;> simp [h]
    have hh : m * (m + 1) = 2 * (m * (m + 1) / 2) := by omega
    calc
      _ = 4 * (2 * (m * (m + 1) / 2)) + 1 := by ring
      _ = _ := by rw [← hh]; ring

  obtain ⟨d, hd⟩ := hp
  let digit := d % 10
  have hd' : ∀ x ∈ Nat.digits 10 (m * (m + 1) / 2), x = 0 ∨ x = digit := by
    intro x hx
    rcases hd x hx with h | h
    · exact Or.inl h
    · have hlt : x < 10 := Nat.digits_lt_base (by decide) hx
      exact Or.inr (by simp [digit, ← h, Nat.mod_eq_of_lt hlt])
  have hc := checkMasks_sound digit 14 0 1 _ hbound hd'
    (checkMasks_ok digit (Nat.mod_lt _ (by decide)))
  simp only [zero_add, one_mul, checkTriangle, decide_eq_true_eq,
    discriminant_triangle, Nat.sqrt_eq', ne_self_iff_false, false_or] at hc
  rcases hc with h | h | h | h | h
  · omega
  · exact ⟨4, by norm_num; omega⟩
  · exact ⟨5, by norm_num; omega⟩
  · exact ⟨6, by norm_num; omega⟩
  · exact ⟨7, by norm_num; omega⟩

/-- The largest index whose triangular number is below one hundred trillion is 14142135. -/
theorem bounded_fourteen_digits_inline_index {m : ℕ} (hm : 1095 < m)
    (hbound : m ≤ 14142135) (hp : P m) : ∃ k : ℕ, m = 10 ^ k := by
  apply bounded_fourteen_digits_inline hm _ hp
  have hb : m * (m + 1) ≤ 14142135 * (14142135 + 1) :=
    Nat.mul_le_mul hbound (Nat.add_le_add_right hbound 1)
  norm_num at hb ⊢
  omega


end A352148

namespace A352148

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ratio_impossible_sharp {b c x j : ℕ} (hb : b < 10049880) (hs : b = Nat.sqrt c)
    (hcm : (∀ d ∈ Nat.digits 10 c, d = 0 ∨ d = 1)) (hnb : ¬ (∀ d ∈ Nat.digits 10 b, d = 0 ∨ d = 1)) (hj0 : 1 ≤ j) (hj5 : j ≤ 5)
    (hx : x < 10^j) (hxm : (∀ d ∈ Nat.digits 10 x, d = 0 ∨ d = 1)) (hx1 : x % 10 = 1)
    (ht : (∀ d ∈ Nat.digits 10 (((x + 10^j*b)^2 + b) % 10^5), d = 0 ∨ d = 1)) : False := by
  let mask (n : ℕ) : Prop := ∀ d ∈ Nat.digits 10 n, d = 0 ∨ d = 1
  let checkMask : ℕ → ℕ → Bool :=
    fun fuel => Nat.rec (motive := fun _ => ℕ → Bool)
      (fun n => n == 0)
      (fun _ step n => if n % 10 ≤ 1 then step (n / 10) else false)
      fuel
  have checkMask_succ (fuel n : ℕ) :
      checkMask (fuel + 1) n =
        (if n % 10 ≤ 1 then checkMask fuel (n / 10) else false) := rfl

  have checkMask_sound : ∀ (fuel n : ℕ)
      (h : checkMask fuel n = true), mask n := by
    intro fuel n h
    induction fuel generalizing n with
    | zero =>
      have hn : n = 0 := by simpa [checkMask] using h
      exact hn ▸ allowed_zero 1
    | succ fuel ih =>
      rw [checkMask_succ] at h
      split at h
      next hd => exact (allowed_step 1 n).2 ⟨by omega, ih _ h⟩
      next => contradiction

  have checkMask_complete : ∀ (fuel n : ℕ) (hn : n < 10^fuel)
      (h : mask n), checkMask fuel n = true := by
    intro fuel n hn h
    induction fuel generalizing n with
    | zero =>
      have hz : n = 0 := by simpa using hn
      simp [checkMask, hz]
    | succ fuel ih =>
      obtain ⟨hd, ht⟩ := (allowed_step 1 n).1 h
      have hlt : n / 10 < 10^fuel := by rw [pow_succ] at hn; omega
      have hd' : n % 10 ≤ 1 := by omega
      simpa [checkMask_succ, hd'] using ih _ hlt ht

  let checkCandidates (check : ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
    fun fuel => Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
      (fun accum _ => check accum)
      (fun _ step accum place => step accum (10 * place) &&
        step (accum + place) (10 * place))
      fuel
  have checkCandidates_succ (check : ℕ → Bool) (n accum place : ℕ) :
      checkCandidates check (n + 1) accum place =
        (checkCandidates check n accum (10 * place) &&
          checkCandidates check n (accum + place) (10 * place)) := rfl
  have checkCandidates_zero (check : ℕ → Bool) (accum place : ℕ) :
      checkCandidates check 0 accum place = check accum := rfl

  have checkCandidates_sound : ∀ (check : ℕ → Bool) (fuel accum place n : ℕ)
      (hn : n < 10^fuel) (hm : mask n)
      (hall : checkCandidates check fuel accum place = true),
      check (accum + place * n) = true := by
    intro check fuel accum place n hn hm hall
    induction fuel generalizing accum place n with
    | zero =>
      have hz : n = 0 := by simpa using hn
      simpa [hz, checkCandidates] using hall
    | succ fuel ih =>
      have hlt : n / 10 < 10^fuel := by rw [pow_succ] at hn; omega
      obtain ⟨hd, ht⟩ := (allowed_step 1 n).1 hm
      rw [checkCandidates_succ] at hall
      have hs := Bool.and_eq_true_iff.mp hall
      have he : accum + place * n =
          accum + place * (n % 10) + (10 * place) * (n / 10) := by
        conv_lhs => rw [← Nat.mod_add_div n 10]
        ring
      rw [he]
      rcases hd with hd | hd
      · simpa [hd] using ih _ _ _ hlt ht hs.1
      · simpa [hd] using ih _ _ _ hlt ht hs.2

  let checkX (fuel b : ℕ) : Bool :=
    checkCandidates
      (fun x => !checkMask 5 (((x + 10^(fuel + 1)*b)^2 + b) % 10^5))
      fuel 1 10

  let checkC (b : ℕ) : Bool :=
    if b < 10049880 ∧ (b % 10 = 0 ∨ b % 10 = 9) then
      checkMask 8 b || (checkX 0 b && checkX 1 b && checkX 2 b && checkX 3 b && checkX 4 b)
    else true

  have mask_bound (fuel n : ℕ) (hn : n < 10^fuel) (hm : mask n) :
      9 * n < 10^fuel := by
    induction fuel generalizing n with
    | zero =>
      have hz : n = 0 := by simpa using hn
      simp [hz]
    | succ fuel ih =>
      rw [pow_succ] at hn ⊢
      obtain ⟨hd, ht⟩ := (allowed_step 1 n).1 hm
      have hn' : n / 10 < 10^fuel := by omega
      have h := ih _ hn' ht
      omega

  let checkBlock (fuel : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun lo => checkC lo.sqrt)
      (fun n scan lo =>
        let lower := lo.sqrt
        let upper := (lo + (10^(n+1) - 1) / 9).sqrt
        if lower ≥ 10049880 then true
        else if lower = upper then checkC lower
        else scan lo && scan (lo + 10^n)) fuel

  have checkBlock_succ (n lo : ℕ) :
      checkBlock (n + 1) lo =
        (if lo.sqrt ≥ 10049880 then true
         else if lo.sqrt = (lo + (10^(n+1) - 1) / 9).sqrt then checkC lo.sqrt
         else checkBlock n lo && checkBlock n (lo + 10^n)) := rfl

  have checkBlock_sound (fuel lo n : ℕ) (hn : n < 10^fuel) (hm : mask n)
      (h : checkBlock fuel lo = true) : checkC (lo + n).sqrt = true := by
    induction fuel generalizing lo n with
    | zero =>
      have hz : n = 0 := by simpa using hn
      simpa [hz, checkBlock] using h
    | succ fuel ih =>
      rw [checkBlock_succ] at h
      split at h
      next hlo =>
        have hroot := Nat.sqrt_le_sqrt (show lo ≤ lo + n by omega)
        have hbound : ¬ (lo + n).sqrt < 10049880 := by omega
        simp [checkC, hbound]
      next hlo =>
        split at h
        next he =>
          have hl := Nat.sqrt_le_sqrt (show lo ≤ lo + n by omega)
          have hmBound := mask_bound _ _ hn hm
          have hu := Nat.sqrt_le_sqrt (show lo + n ≤ lo + (10^(fuel+1) - 1) / 9 by omega)
          have he' : (lo + n).sqrt = lo.sqrt := by omega
          rw [he']
          exact h
        next he =>
          have hsplit := Bool.and_eq_true_iff.mp h
          have hn' : n % 10^fuel < 10^fuel := Nat.mod_lt _ (by positivity)
          have hsum := Nat.mod_add_div n (10^fuel)
          have hn'' : n / 10^fuel < 10 := by
            rw [pow_succ] at hn
            exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [Nat.mul_comm] using hn)
          have hparts : mask (n % 10^fuel) ∧ mask (n / 10^fuel) := by
            apply (allowed_blocks fuel hn').1
            simpa only [hsum] using hm
          have hlast := ((allowed_step 1 _).1 hparts.2).1
          rw [Nat.mod_eq_of_lt hn''] at hlast
          rcases hlast with hlast | hlast
          · have he : n = n % 10^fuel := by rwa [hlast, mul_zero, add_zero, eq_comm] at hsum
            conv_lhs => rw [he]
            exact ih _ _ hn' hparts.1 hsplit.1
          · have he : lo + n = (lo + 10^fuel) + (n % 10^fuel) := by
              rw [hlast, mul_one] at hsum
              omega
            rw [he]
            exact ih _ _ hn' hparts.1 hsplit.2

  have certificate : checkBlock 15 0 = true := by decide +kernel

  let fuel := j - 1
  have hj : j = fuel + 1 := by omega
  have hfuel : fuel < 5 := by omega
  have hq : 10^j % 10 = 0 := by simp [hj, pow_succ]
  have hlast : (((x + 10^j*b)^2 + b) % 10^5) % 10 = (1 + b % 10) % 10 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 10^5), Nat.add_mod, Nat.pow_mod]
    congr 2
    rw [Nat.add_mod, Nat.mul_mod, hx1, hq]
    simp
  have hbLast : b % 10 = 0 ∨ b % 10 = 9 := by
    have hm := ((allowed_step 1 _).1 ht).1
    rw [hlast] at hm
    omega
  have hc : c < 10^15 := by
    have hle := Nat.lt_succ_sqrt' c
    change c < (c.sqrt + 1)^2 at hle
    rw [← hs] at hle
    have hb' : b + 1 ≤ 10049880 := by omega
    have hupper := Nat.pow_le_pow_left hb' 2
    norm_num at hupper ⊢
    omega
  have hC := checkBlock_sound 15 0 c hc hcm certificate
  have hC' : (checkMask 8 b ||
      (checkX 0 b && checkX 1 b && checkX 2 b && checkX 3 b && checkX 4 b)) = true := by
    have hcond : b < 10049880 ∧ (b % 10 = 0 ∨ b % 10 = 9) := ⟨hb, hbLast⟩
    simpa only [zero_add, ← hs, checkC, if_pos hcond] using hC
  have hX : checkX fuel b = true := by
    rcases Bool.or_eq_true_iff.mp hC' with hb | hx
    · exact (hnb (checkMask_sound 8 b hb)).elim
    · simp only [Bool.and_eq_true_iff] at hx
      interval_cases fuel <;> aesop
  have htail : mask (x / 10) := ((allowed_step 1 x).1 hxm).2
  have hxl : x / 10 < 10^fuel := by rw [hj, pow_succ] at hx; omega
  have hX' :
      (!checkMask 5 (((1 + 10 * (x / 10) + 10^(fuel + 1)*b)^2 + b) % 10^5)) = true :=
    checkCandidates_sound _ _ _ _ _ hxl htail hX
  have hex : 1 + 10 * (x / 10) = x := by
    have he := Nat.mod_add_div x 10
    omega
  rw [hex, ← hj] at hX'
  have hchecked : checkMask 5 (((x + 10^j*b)^2 + b) % 10^5) = true :=
    checkMask_complete 5 _ (Nat.mod_lt _ (by decide)) ht
  rw [hchecked] at hX'
  contradiction

end A352148

namespace OMA.R_oeis_a352148_R1_H2_R1

open A352148 OMA.S_oeis_a352148

/-- Every nontrivial shifted odd solution has a quotient at least 10,049,880.
Its quotient is the integer square root of a decimal 0/1 number, and is not
itself such a number. This holds uniformly in the number of trailing zeros. -/
theorem quotient_certificate {h k : ℕ} (hk' : 0 < k) (ho : h % 2 = 1) (hne : h ≠ 1)
    (hp : P (h*10^k)) :
    ∃ c, (∀ z ∈ Nat.digits 10 c, z = 0 ∨ z = 1) ∧ h/10^k = Nat.sqrt c ∧
      (¬ ∀ z ∈ Nat.digits 10 (h/10^k), z = 0 ∨ z = 1) ∧ 10049880 ≤ h/10^k := by
  have hm := (odd_shift_iff_mask hk' ho).1 hp
  have hu := odd_shift_core_last hk' ho hp
  let b := h/10^k
  let a := h%10^k
  have split := (overlap_masks h k).1 hm
  have ha : a < 10^k := Nat.mod_lt _ (by positivity)
  have he : a+10^k*b=h := Nat.mod_add_div .. 
  have hnb : ¬ ∀ z ∈ Nat.digits 10 b, z = 0 ∨ z = 1 := by
    intro hb
    have hmask := (allowed_blocks k ha).2 ⟨split.1,hb⟩
    rw [he] at hmask
    exact core_mask_excluded hu hne hmask hm
  obtain ⟨c, hc, hb, hchi⟩ := leading_mask h k hm
  have hb' : b = Nat.sqrt c := hb
  have ratio : 10049880 ≤ b := by
    by_contra! hlt
    obtain ⟨j,x,hj1,hj5,hx,hu1,hxm,hyes⟩ :=
      suffix_mask hk' (by decide : 0 < 5) hu hm
    exact ratio_impossible_sharp hlt hb' hc hnb hj1 hj5 hx hxm hu1 hyes
  exact ⟨c,hc,hb',hnb,ratio⟩

/-- The unshifted odd case, beyond the kernel-checked prefix of triangular numbers. -/
def H1 : Prop :=
  ∀ d M root : ℕ, 1 ≤ d → d ≤ 9 →
    (∀ z ∈ Nat.digits 10 M, z = 0 ∨ z = 1) → 10^14 ≤ d*M →
    root % 4 = 3 → root^2 ≠ 1+8*d*M

/-- For a positive shift, the leading quotient is a square root of a decimal mask.
Only quotients of at least 10,049,880 that are not masks can survive. -/
def H2 : Prop :=
  ∀ k c a : ℕ, 0 < k →
    (∀ z ∈ Nat.digits 10 c, z = 0 ∨ z = 1) → 10049880 ≤ Nat.sqrt c →
    (¬ ∀ z ∈ Nat.digits 10 (Nat.sqrt c), z = 0 ∨ z = 1) →
    a < 10^k → a % 10 = 1 → (∀ z ∈ Nat.digits 10 a, z = 0 ∨ z = 1) →
    ¬ ∀ z ∈ Nat.digits 10 ((a+10^k*Nat.sqrt c)^2+Nat.sqrt c), z = 0 ∨ z = 1

theorem main : H1 → H2 → OMA.R_oeis_a352148_R1.H2 := by
  intro bare shifted h k hn ho hne hbig _ hp
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, Nat.mul_one] at hbig hp
    obtain ⟨d, M, hd, hd', hm, he⟩ := (p_iff_square_mask (by omega : 0<h)).mp hp
    have htri : h*(h+1)/2 = d*M := by
      obtain ⟨s, hs⟩ := Nat.even_mul_succ_self h
      have hh : h*(h+1) = 2*(h*(h+1)/2) := by omega
      nlinarith only [he,hh]
    by_cases large : 10^14 ≤ d*M
    · exact bare d M (2*h+1) hd hd' hm large (by omega) he
    · have bound : h*(h+1)/2 < 10^14 := by omega
      obtain ⟨j, hj⟩ := bounded_fourteen_digits_inline hbig bound hp
      rcases j with _ | j
      · simp [hj] at hbig
      · rw [hj, pow_succ] at ho
        omega
  · have hk' : 0 < k := by omega
    have hm := (odd_shift_iff_mask hk' ho).1 hp
    have hu := odd_shift_core_last hk' ho hp
    let b := h/10^k
    let a := h%10^k
    have split := (overlap_masks h k).1 hm
    have ha : a < 10^k := Nat.mod_lt _ (by positivity)
    have he : a+10^k*b=h := Nat.mod_add_div .. 
    obtain ⟨c, hc, hb', hnb, ratio⟩ := quotient_certificate hk' ho hne hp
    have haunit : a%10 = 1 := by
      have hdiv : 10 ∣ (10^k : ℕ) := dvd_pow_self _ (by omega)
      simpa only [a,Nat.mod_mod_of_dvd _ hdiv] using hu
    have hfail := shifted k c a hk' hc (hb' ▸ ratio) (hb' ▸ hnb) ha haunit split.1
    rw [← hb', he] at hfail
    exact hfail split.2

theorem necessary (old : OMA.R_oeis_a352148_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro d M root hd hd' hm large hr he
    obtain ⟨h, ho, hroot, hp⟩ := odd_p_of_square_mask hr hd hd' hm he
    have hbig : 1095 < h := by
      by_contra! hsmall
      have hbound : root^2 ≤ 2191^2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have hbad := old h 0 (by omega) ho (by omega) (by simpa using hbig)
      (by simp only [pow_zero]; omega)
    exact hbad (by simpa using hp)
  · intro k c a hk _ large _ ha hu hma htest
    let h := a+10^k*Nat.sqrt c
    have hsplit : h%10^k=a ∧ h/10^k=Nat.sqrt c := by
      dsimp [h]
      simp [Nat.add_mul_div_left, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha,
        show 0 < (10:ℕ)^k by positivity]
    have hlow : h%10=1 := by
      have hdiv : 10 ∣ (10^k : ℕ) := dvd_pow_self _ (by omega)
      calc
        _ = h%10^k%10 := (Nat.mod_mod_of_dvd _ hdiv).symm
        _ = 1 := by rw [hsplit.1, hu]
    have mask := (overlap_masks h k).2 (by simpa only [hsplit.1,hsplit.2] using And.intro hma htest)
    have hp := (odd_shift_iff_mask (h:=h) hk (by omega)).2 mask
    have qpos : 0 < (10:ℕ)^k := by positivity
    have hlarge : 10049880 ≤ h :=
      large.trans ((Nat.le_mul_of_pos_left _ qpos).trans (Nat.le_add_left _ _))
    have hq : 10^k ≤ h := (Nat.le_mul_of_pos_right _ (by omega : 0 < Nat.sqrt c)).trans
      (Nat.le_add_left _ _)
    exact old h k (by omega) (by omega) (by omega)
      (lt_of_lt_of_le (by omega : 1095 < h) (Nat.le_mul_of_pos_right _ qpos))
      (by omega) hp

end OMA.R_oeis_a352148_R1_H2_R1
