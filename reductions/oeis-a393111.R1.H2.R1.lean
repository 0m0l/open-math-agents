import OMAReductions.R_oeis_a393111_R1
import Mathlib

namespace OMA.R_oeis_a393111_R1_H2_R1

lemma ofDigits10_append (xs ys : List ℕ) :
    Nat.ofDigits 10 (xs ++ ys) = Nat.ofDigits 10 xs + 10 ^ xs.length * Nat.ofDigits 10 ys := by
  induction xs with
  | nil => simp
  | cons d tl ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, pow_succ, ih]
    ring

lemma ofDigits10_lt_pow (ds : List ℕ) (hbd : ∀ x ∈ ds, x < 10) :
    Nat.ofDigits 10 ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    have hd : d < 10 := hbd d List.mem_cons_self
    have htl : Nat.ofDigits 10 tl < 10 ^ tl.length :=
      ih (fun x hx => hbd x (List.mem_cons_of_mem d hx))
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

lemma pow_pred_le_ofDigits10 (ds : List ℕ) (hne : ds ≠ []) (hlast : ds.getLast hne ≠ 0) :
    10 ^ (ds.length - 1) ≤ Nat.ofDigits 10 ds := by
  induction ds with
  | nil => contradiction
  | cons d tl ih =>
    by_cases htl : tl = []
    · subst htl
      simp only [List.length_singleton, Nat.sub_self, pow_zero, Nat.ofDigits_cons,
        Nat.ofDigits_nil, mul_zero, add_zero]
      simp only [List.getLast_singleton] at hlast
      omega
    · have hlast' : tl.getLast htl ≠ 0 := by
        simpa [List.getLast_cons htl] using hlast
      have hih := ih htl hlast'
      have hlen_pos : 1 ≤ tl.length := List.length_pos_of_ne_nil htl
      have hpow : 10 ^ tl.length = 10 ^ (tl.length - 1) * 10 := by
        conv_lhs => rw [← Nat.sub_add_cancel hlen_pos, pow_succ]
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.ofDigits_cons]
      omega

/-- Exact Archimedean characterization of base-10 digit length. -/
lemma digits10_len_eq_of_bounds {m L : ℕ} (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ m) (hhi : m < 10 ^ L) :
    (Nat.digits 10 m).length = L := by
  have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos (by decide) (L - 1)) hlo
  set ds := Nat.digits 10 m
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm_pos.ne'
  have hlast : ds.getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hm_pos.ne'
  have hbd : ∀ x ∈ ds, x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  have hval : Nat.ofDigits 10 ds = m := Nat.ofDigits_digits 10 m
  have h_upper : m < 10 ^ ds.length := by rw [← hval]; exact ofDigits10_lt_pow ds hbd
  have h_lower : 10 ^ (ds.length - 1) ≤ m := by rw [← hval]; exact pow_pred_le_ofDigits10 ds hne hlast
  by_contra hne_L
  rcases lt_or_gt_of_ne hne_L with hlt | hgt
  · have hle : ds.length ≤ L - 1 := by omega
    have hpow_le : 10 ^ ds.length ≤ 10 ^ (L - 1) := Nat.pow_le_pow_right (by decide) hle
    omega
  · have hle : L ≤ ds.length - 1 := by omega
    have hpow_le : 10 ^ L ≤ 10 ^ (ds.length - 1) := Nat.pow_le_pow_right (by decide) hle
    omega

/-! ### Section 1: Mod-11 Fock Parity Gauge & Even-Band Annihilator -/

private lemma ten_zmod11 : ((10 : ℕ) : ZMod 11) = -1 := by decide

/-- `ℤ₂`-graded reversal trace in `ZMod 11`: reversing base-10 digits flips sign by `(-1)^(len - 1)`. -/
lemma ofDigits10_reverse_zmod11 (ds : List ℕ) :
    -((Nat.ofDigits 10 ds.reverse : ℕ) : ZMod 11) =
      (-1 : ZMod 11) ^ ds.length * ((Nat.ofDigits 10 ds : ℕ) : ZMod 11) := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    rw [List.reverse_cons, ofDigits10_append]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero,
      List.length_cons, List.length_reverse, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      ten_zmod11, pow_succ]
    calc
      -(((Nat.ofDigits 10 tl.reverse : ℕ) : ZMod 11) + (-1 : ZMod 11) ^ tl.length * (d : ZMod 11))
          = -((Nat.ofDigits 10 tl.reverse : ℕ) : ZMod 11) - (-1 : ZMod 11) ^ tl.length * (d : ZMod 11) := by ring
      _ = (-1 : ZMod 11) ^ tl.length * ((Nat.ofDigits 10 tl : ℕ) : ZMod 11) -
            (-1 : ZMod 11) ^ tl.length * (d : ZMod 11) := by rw [ih]
      _ = (-1 : ZMod 11) ^ tl.length * (-1) * ((d : ZMod 11) + (-1) * ((Nat.ofDigits 10 tl : ℕ) : ZMod 11)) := by ring

/-- Every even-length base-10 palindrome is divisible by `11`. -/
theorem even_len_palindrome_dvd_eleven {m : ℕ}
    (hpal : (Nat.digits 10 m).Palindrome)
    (heven : Even (Nat.digits 10 m).length) : 11 ∣ m := by
  have hrev : (Nat.digits 10 m).reverse = Nat.digits 10 m :=
    List.Palindrome.iff_reverse_eq.mp hpal
  have hz := ofDigits10_reverse_zmod11 (Nat.digits 10 m)
  rw [hrev, Nat.ofDigits_digits 10 m] at hz
  obtain ⟨r, hr⟩ := heven
  have hpow : (-1 : ZMod 11) ^ (Nat.digits 10 m).length = 1 := by
    rw [hr, ← two_mul, pow_mul]
    norm_num
  rw [hpow, one_mul] at hz
  have h2 : (2 : ZMod 11) * (m : ZMod 11) = 0 := by
    calc
      (2 : ZMod 11) * (m : ZMod 11) = (m : ZMod 11) - -(m : ZMod 11) := by ring
      _ = (m : ZMod 11) - (m : ZMod 11) := by rw [hz]
      _ = 0 := sub_self _
  have hm0 : (m : ZMod 11) = 0 := by
    calc
      (m : ZMod 11) = (6 : ZMod 11) * ((2 : ZMod 11) * (m : ZMod 11)) := by
        rw [← mul_assoc]
        have h62 : (6 : ZMod 11) * 2 = 1 := by decide
        rw [h62, one_mul]
      _ = 0 := by rw [h2, mul_zero]
  exact (ZMod.natCast_eq_zero_iff m 11).mp hm0

/-- If `11 ∤ b`, any palindromic power `b ^ k` MUST have odd decimal length. -/
theorem pow_palindrome_odd_len {b k : ℕ} (hb11 : b % 11 ≠ 0)
    (hpal : (Nat.digits 10 (b ^ k)).Palindrome) :
    Odd (Nat.digits 10 (b ^ k)).length := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have hdvd11 : 11 ∣ b ^ k := even_len_palindrome_dvd_eleven hpal heven
  have hprime11 : Nat.Prime 11 := by decide
  have hdvd_b : 11 ∣ b := hprime11.dvd_of_dvd_pow hdvd11
  exact hb11 (Nat.mod_eq_zero_of_dvd hdvd_b)

/-- Infinite Family 1 (Even-Band Annihilator): `b ^ k` in `[10^(2r-1), 10^(2r))` is never a palindrome when `11 ∤ b`. -/
theorem even_band_no_palindrome {b k r : ℕ} (hr : 1 ≤ r) (hb11 : b % 11 ≠ 0)
    (hlo : 10 ^ (2 * r - 1) ≤ b ^ k) (hhi : b ^ k < 10 ^ (2 * r)) :
    ¬ (Nat.digits 10 (b ^ k)).Palindrome := by
  intro hpal
  have hlen : (Nat.digits 10 (b ^ k)).length = 2 * r :=
    digits10_len_eq_of_bounds (by omega) hlo hhi
  have hodd : Odd (Nat.digits 10 (b ^ k)).length := pow_palindrome_odd_len hb11 hpal
  rw [hlen] at hodd
  obtain ⟨t, ht⟩ := hodd
  omega

/-! ### Section 2: Bilateral 10-Adic ↔ Archimedean Gauge Clamp -/

lemma ofDigits10_div_pow (ds : List ℕ) (n : ℕ) (hbd : ∀ x ∈ ds, x < 10) :
    Nat.ofDigits 10 ds / 10 ^ n = Nat.ofDigits 10 (ds.drop n) := by
  induction n generalizing ds with
  | zero => simp
  | succ n ih =>
    cases ds with
    | nil => simp
    | cons d tl =>
      have hd : d < 10 := hbd d List.mem_cons_self
      have htl : ∀ x ∈ tl, x < 10 := fun x hx => hbd x (List.mem_cons_of_mem d hx)
      have hpow : 10 ^ (n + 1) = 10 * 10 ^ n := by rw [pow_succ, mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv10 : Nat.ofDigits 10 (d :: tl) / 10 = Nat.ofDigits 10 tl := by
        simp only [Nat.ofDigits_cons]
        omega
      rw [hdiv10, ih tl htl]
      simp

lemma ofDigits10_mod_pow (ds : List ℕ) (n : ℕ) (hbd : ∀ x ∈ ds, x < 10) :
    Nat.ofDigits 10 ds % 10 ^ n = Nat.ofDigits 10 (ds.take n) := by
  by_cases hle : n ≤ ds.length
  · conv_lhs => rw [← List.take_append_drop n ds, ofDigits10_append]
    have hlen : (ds.take n).length = n := List.length_take_of_le hle
    have hbd_take : ∀ x ∈ ds.take n, x < 10 :=
      fun x hx => hbd x (List.mem_of_mem_take hx)
    have hlt : Nat.ofDigits 10 (ds.take n) < 10 ^ n := by
      have h := ofDigits10_lt_pow (ds.take n) hbd_take
      rwa [hlen] at h
    rw [hlen, Nat.mul_comm (10 ^ n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · have hlt_len : ds.length < n := by omega
    have htake : ds.take n = ds := List.take_of_length_le (by omega)
    have hlt : Nat.ofDigits 10 ds < 10 ^ n :=
      lt_of_lt_of_le (ofDigits10_lt_pow ds hbd) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [htake, Nat.mod_eq_of_lt hlt]

private lemma drop_sub_eq_reverse_take_of_reverse_eq {ds : List ℕ} {d : ℕ}
    (hd : d ≤ ds.length) (hrev : ds.reverse = ds) :
    ds.drop (ds.length - d) = (ds.take d).reverse := by
  have hsplit : ds = ds.take (ds.length - d) ++ ds.drop (ds.length - d) :=
    (List.take_append_drop (ds.length - d) ds).symm
  have hrev_split : ds = (ds.drop (ds.length - d)).reverse ++ (ds.take (ds.length - d)).reverse := by
    calc
      ds = ds.reverse := hrev.symm
      _ = (ds.take (ds.length - d) ++ ds.drop (ds.length - d)).reverse := by rw [← hsplit]
      _ = (ds.drop (ds.length - d)).reverse ++ (ds.take (ds.length - d)).reverse := List.reverse_append
  have hlen_drop_rev : (ds.drop (ds.length - d)).reverse.length = d := by
    simp only [List.length_reverse, List.length_drop]
    omega
  have htake : ds.take d = (ds.drop (ds.length - d)).reverse := by
    conv_lhs => rw [hrev_split]
    exact (List.take_append_of_le_length (by omega)).trans (List.take_of_length_le (by omega))
  exact ((congrArg List.reverse htake).trans (List.reverse_reverse _)).symm

/-- Universal Bilateral Clamp: top `d` digits of a length-`L` palindrome equal the reversal of its bottom `d` digits. -/
theorem palindrome_div_pow10_eq_take_rev {m L d : ℕ}
    (hL : 1 ≤ L) (hd : d ≤ L)
    (hlo : 10 ^ (L - 1) ≤ m) (hhi : m < 10 ^ L)
    (hpal : (Nat.digits 10 m).Palindrome) :
    m / 10 ^ (L - d) = Nat.ofDigits 10 ((Nat.digits 10 m).take d).reverse := by
  set ds := Nat.digits 10 m
  have hlen : ds.length = L := digits10_len_eq_of_bounds hL hlo hhi
  have hbd : ∀ x ∈ ds, x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  have hrev : ds.reverse = ds := List.Palindrome.iff_reverse_eq.mp hpal
  calc
    m / 10 ^ (L - d) = Nat.ofDigits 10 ds / 10 ^ (L - d) := by rw [Nat.ofDigits_digits 10 m]
    _ = Nat.ofDigits 10 (ds.drop (L - d)) := ofDigits10_div_pow ds (L - d) hbd
    _ = Nat.ofDigits 10 (ds.drop (ds.length - d)) := by rw [hlen]
    _ = Nat.ofDigits 10 (ds.take d).reverse := by
      rw [drop_sub_eq_reverse_take_of_reverse_eq (by omega) hrev]

/-- Leading digit equals units digit for any base-10 palindrome in `[10^(L-1), 10^L)`. -/
theorem palindrome_lead_eq_mod10 {m L : ℕ} (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ m) (hhi : m < 10 ^ L)
    (hpal : (Nat.digits 10 m).Palindrome) :
    m / 10 ^ (L - 1) = m % 10 := by
  have h1 := palindrome_div_pow10_eq_take_rev hL hL hlo hhi hpal
  set ds := Nat.digits 10 m
  have hlen : ds.length = L := digits10_len_eq_of_bounds hL hlo hhi
  have hbd : ∀ x ∈ ds, x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  have hmod : m % 10 = Nat.ofDigits 10 (ds.take 1) := by
    calc
      m % 10 = Nat.ofDigits 10 ds % 10 ^ 1 := by rw [pow_one, Nat.ofDigits_digits 10 m]
      _ = Nat.ofDigits 10 (ds.take 1) := ofDigits10_mod_pow ds 1 hbd
  have hlen_take : (ds.take 1).length = 1 := List.length_take_of_le (by omega)
  rcases htake : ds.take 1 with _ | ⟨d0, _ | _⟩
  · simp [htake] at hlen_take
  · rw [h1, hmod, htake]
    rfl
  · simp [htake] at hlen_take

/-- Exact 5-digit Bilateral Clamp for `p5 = 10 ^ s` with `10000 * p5 ≤ m < 100000 * p5`. -/
theorem palindrome_five_digit_clamp {m s : ℕ}
    (hlo : 10000 * 10 ^ s ≤ m) (hhi : m < 100000 * 10 ^ s)
    (hpal : (Nat.digits 10 m).Palindrome) :
    ((((m % 100000 % 10 * 10 + m % 100000 / 10 % 10) * 10 + m % 100000 / 100 % 10) * 10 +
        m % 100000 / 1000 % 10) * 10 + m % 100000 / 10000 % 10) * 10 ^ s ≤ m ∧
      m < (((((m % 100000 % 10 * 10 + m % 100000 / 10 % 10) * 10 + m % 100000 / 100 % 10) * 10 +
        m % 100000 / 1000 % 10) * 10 + m % 100000 / 10000 % 10) + 1) * 10 ^ s := by
  have hlo' : 10 ^ (s + 4) ≤ m := by
    have hp : 10 ^ (s + 4) = 10000 * 10 ^ s := by ring
    omega
  have hhi' : m < 10 ^ (s + 5) := by
    have hp : 10 ^ (s + 5) = 100000 * 10 ^ s := by ring
    omega
  have hdiv := palindrome_div_pow10_eq_take_rev (L := s + 5) (d := 5) (by omega) (by omega) hlo' hhi' hpal
  simp only [Nat.add_sub_cancel] at hdiv
  set ds := Nat.digits 10 m
  have hlen : ds.length = s + 5 := digits10_len_eq_of_bounds (L := s + 5) (by omega) hlo' hhi'
  have hbd : ∀ x ∈ ds, x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  have hmod : m % 100000 = Nat.ofDigits 10 (ds.take 5) := by
    calc
      m % 100000 = Nat.ofDigits 10 ds % 10 ^ 5 := by rw [Nat.ofDigits_digits 10 m]; norm_num
      _ = Nat.ofDigits 10 (ds.take 5) := ofDigits10_mod_pow ds 5 hbd
  have hlen5 : (ds.take 5).length = 5 := List.length_take_of_le (by omega)
  rcases htake : ds.take 5 with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp [htake] at hlen5)
  have hd0 : d0 < 10 := hbd d0 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd1 : d1 < 10 := hbd d1 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd2 : d2 < 10 := hbd d2 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd3 : d3 < 10 := hbd d3 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd4 : d4 < 10 := hbd d4 (List.mem_of_mem_take (by rw [htake]; simp))
  set r := m % 100000
  have hr_val : r = d0 + 10 * (d1 + 10 * (d2 + 10 * (d3 + 10 * d4))) := by
    rw [hmod, htake]
    simp [Nat.ofDigits]
  have hr0 : r % 10 = d0 := by omega
  have hr1 : r / 10 % 10 = d1 := by omega
  have hr2 : r / 100 % 10 = d2 := by omega
  have hr3 : r / 1000 % 10 = d3 := by omega
  have hr4 : r / 10000 % 10 = d4 := by omega
  have hrev_eq : Nat.ofDigits 10 [d0, d1, d2, d3, d4].reverse =
      (((r % 10 * 10 + r / 10 % 10) * 10 + r / 100 % 10) * 10 + r / 1000 % 10) * 10 + r / 10000 % 10 := by
    rw [hr0, hr1, hr2, hr3, hr4]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  rw [htake, hrev_eq] at hdiv
  have hps_pos : 0 < 10 ^ s := pow_pos (by decide) s
  have h1 : m / 10 ^ s * 10 ^ s ≤ m := Nat.div_mul_le_self m (10 ^ s)
  have h2 : m < (m / 10 ^ s + 1) * 10 ^ s := by
    rw [add_one_mul]
    have hdm := Nat.div_add_mod m (10 ^ s)
    have hlt_rem : m % 10 ^ s < 10 ^ s := Nat.mod_lt m hps_pos
    rw [mul_comm (10 ^ s)] at hdm
    omega
  rw [← hdiv]
  exact ⟨h1, h2⟩

/-- Exact 6-digit Bilateral Clamp for `p6 = 10 ^ s` with `100000 * p6 ≤ m < 1000000 * p6`. -/
theorem palindrome_six_digit_clamp {m s : ℕ}
    (hlo : 100000 * 10 ^ s ≤ m) (hhi : m < 1000000 * 10 ^ s)
    (hpal : (Nat.digits 10 m).Palindrome) :
    (((((m % 1000000 % 10 * 10 + m % 1000000 / 10 % 10) * 10 + m % 1000000 / 100 % 10) * 10 +
        m % 1000000 / 1000 % 10) * 10 + m % 1000000 / 10000 % 10) * 10 +
        m % 1000000 / 100000 % 10) * 10 ^ s ≤ m ∧
      m < ((((((m % 1000000 % 10 * 10 + m % 1000000 / 10 % 10) * 10 + m % 1000000 / 100 % 10) * 10 +
        m % 1000000 / 1000 % 10) * 10 + m % 1000000 / 10000 % 10) * 10 +
        m % 1000000 / 100000 % 10) + 1) * 10 ^ s := by
  have hlo' : 10 ^ (s + 5) ≤ m := by
    have hp : 10 ^ (s + 5) = 100000 * 10 ^ s := by ring
    omega
  have hhi' : m < 10 ^ (s + 6) := by
    have hp : 10 ^ (s + 6) = 1000000 * 10 ^ s := by ring
    omega
  have hdiv := palindrome_div_pow10_eq_take_rev (L := s + 6) (d := 6) (by omega) (by omega) hlo' hhi' hpal
  simp only [Nat.add_sub_cancel] at hdiv
  set ds := Nat.digits 10 m
  have hlen : ds.length = s + 6 := digits10_len_eq_of_bounds (L := s + 6) (by omega) hlo' hhi'
  have hbd : ∀ x ∈ ds, x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  have hmod : m % 1000000 = Nat.ofDigits 10 (ds.take 6) := by
    calc
      m % 1000000 = Nat.ofDigits 10 ds % 10 ^ 6 := by rw [Nat.ofDigits_digits 10 m]; norm_num
      _ = Nat.ofDigits 10 (ds.take 6) := ofDigits10_mod_pow ds 6 hbd
  have hlen6 : (ds.take 6).length = 6 := List.length_take_of_le (by omega)
  rcases htake : ds.take 6 with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp [htake] at hlen6)
  have hd0 : d0 < 10 := hbd d0 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd1 : d1 < 10 := hbd d1 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd2 : d2 < 10 := hbd d2 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd3 : d3 < 10 := hbd d3 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd4 : d4 < 10 := hbd d4 (List.mem_of_mem_take (by rw [htake]; simp))
  have hd5 : d5 < 10 := hbd d5 (List.mem_of_mem_take (by rw [htake]; simp))
  set r := m % 1000000
  have hr_val : r = d0 + 10 * (d1 + 10 * (d2 + 10 * (d3 + 10 * (d4 + 10 * d5)))) := by
    rw [hmod, htake]
    simp [Nat.ofDigits]
  have hr0 : r % 10 = d0 := by omega
  have hr1 : r / 10 % 10 = d1 := by omega
  have hr2 : r / 100 % 10 = d2 := by omega
  have hr3 : r / 1000 % 10 = d3 := by omega
  have hr4 : r / 10000 % 10 = d4 := by omega
  have hr5 : r / 100000 % 10 = d5 := by omega
  have hrev_eq : Nat.ofDigits 10 [d0, d1, d2, d3, d4, d5].reverse =
      ((((r % 10 * 10 + r / 10 % 10) * 10 + r / 100 % 10) * 10 + r / 1000 % 10) * 10 +
        r / 10000 % 10) * 10 + r / 100000 % 10 := by
    rw [hr0, hr1, hr2, hr3, hr4, hr5]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring
  rw [htake, hrev_eq] at hdiv
  have hps_pos : 0 < 10 ^ s := pow_pos (by decide) s
  have h1 : m / 10 ^ s * 10 ^ s ≤ m := Nat.div_mul_le_self m (10 ^ s)
  have h2 : m < (m / 10 ^ s + 1) * 10 ^ s := by
    rw [add_one_mul]
    have hdm := Nat.div_add_mod m (10 ^ s)
    have hlt_rem : m % 10 ^ s < 10 ^ s := Nat.mod_lt m hps_pos
    rw [mul_comm (10 ^ s)] at hdm
    omega
  rw [← hdiv]
  exact ⟨h1, h2⟩

/-! ### Section 3: Simmons' k = 5 Phase-Transition Curve & Bernoulli Repdigit Wedge -/

/-- Infinite Family 2: `(10^s + 1)^5` is NEVER a base-10 palindrome for any `s ≥ 1`
    (resolving the exact `k = 5` phase transition above `(10^s + 1)^{2,3,4}`). -/
theorem simmons_ten_pow_add_one_fifth {s : ℕ} (hs : 1 ≤ s) :
    ¬ (Nat.digits 10 ((10 ^ s + 1) ^ 5)).Palindrome := by
  by_cases hs1 : s = 1
  · subst hs1
    intro hpal
    have hval : (10 ^ 1 + 1) ^ 5 = Nat.ofDigits 10 [1, 5, 0, 1, 6, 1] := by norm_num [Nat.ofDigits]
    rw [hval, Nat.digits_ofDigits 10 (by decide) [1, 5, 0, 1, 6, 1] (by decide) (by decide),
      List.Palindrome.iff_reverse_eq] at hpal
    revert hpal; decide
  · have hs2 : 2 ≤ s := by omega
    intro hpal
    set X := 10 ^ s
    have hX100 : 100 ≤ X := by
      calc 100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ s := Nat.pow_le_pow_right (by decide) hs2
    set m := (X + 1) ^ 5
    have hexp : m = X ^ 5 + 5 * X ^ 4 + 10 * X ^ 3 + 10 * X ^ 2 + 5 * X + 1 := by ring
    have hlo : 10 ^ (5 * s) ≤ m := by
      have hp : 10 ^ (5 * s) = X ^ 5 := by rw [mul_comm 5 s, pow_mul]
      omega
    have hhi : m < 10 ^ (5 * s + 1) := by
      have hp : 10 ^ (5 * s + 1) = 10 * X ^ 5 := by rw [pow_succ, mul_comm 5 s, pow_mul]; ring
      rw [hp, hexp]
      nlinarith
    have hdiv := palindrome_div_pow10_eq_take_rev (L := 5 * s + 1) (d := 2 * s)
      (by omega) (by omega) (by simpa using hlo) hhi hpal
    have hsub : 5 * s + 1 - 2 * s = 3 * s + 1 := by omega
    rw [hsub] at hdiv
    -- Compute `(m / 10 ^ (3 * s + 1)) % 10 = 1`
    set Y := 10 ^ (s - 1)
    have hY_pos : 10 ≤ Y := by
      calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hX_eq : X = 10 * Y := by
      dsimp [X, Y]
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
    have hp3s1 : 10 ^ (3 * s + 1) = 10 * X ^ 3 := by
      rw [pow_succ, mul_comm 3 s, pow_mul]; ring
    have hm_decomp : m = (10 * X ^ 3) * (10 * Y ^ 2 + 5 * Y + 1) + (10 * X ^ 2 + 5 * X + 1) := by
      rw [hexp, hX_eq]; ring
    have hrem_lt : 10 * X ^ 2 + 5 * X + 1 < 10 * X ^ 3 := by nlinarith
    have hquot : m / 10 ^ (3 * s + 1) = 10 * Y ^ 2 + 5 * Y + 1 := by
      rw [hp3s1, hm_decomp, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hrem_lt, add_zero]
    have hquot_mod10 : (m / 10 ^ (3 * s + 1)) % 10 = 1 := by
      rw [hquot]
      obtain ⟨u, hu⟩ : 10 ∣ Y := ⟨10 ^ (s - 2), by
        dsimp [Y]
        have hs_eq : s - 1 = (s - 2) + 1 := by omega
        rw [hs_eq, pow_succ, mul_comm]⟩
      rw [hu]
      omega
    -- Show `Nat.ofDigits 10 ((Nat.digits 10 m).take (2 * s)).reverse % 10 = 0`
    set ds := Nat.digits 10 m
    have hlen : ds.length = 5 * s + 1 :=
      digits10_len_eq_of_bounds (L := 5 * s + 1) (by omega) (by simpa using hlo) hhi
    have hbd : ∀ x ∈ ds, x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
    have hmod2s : m % 10 ^ (2 * s) = Nat.ofDigits 10 (ds.take (2 * s)) := by
      calc
        m % 10 ^ (2 * s) = Nat.ofDigits 10 ds % 10 ^ (2 * s) := by rw [Nat.ofDigits_digits 10 m]
        _ = Nat.ofDigits 10 (ds.take (2 * s)) := ofDigits10_mod_pow ds (2 * s) hbd
    have hp2s : 10 ^ (2 * s) = X ^ 2 := by rw [mul_comm 2 s, pow_mul]
    have hm_mod2s : m % 10 ^ (2 * s) = 5 * X + 1 := by
      have hsplit : m = (5 * X + 1) + X ^ 2 * (X ^ 3 + 5 * X ^ 2 + 10 * X + 10) := by
        rw [hexp]; ring
      have hlt2s : 5 * X + 1 < X ^ 2 := by nlinarith
      rw [hp2s, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2s]
    have hrev_ne : (ds.take (2 * s)).reverse ≠ [] := by
      intro hnil
      have hl : (ds.take (2 * s)).reverse.length = 2 * s := by
        rw [List.length_reverse, List.length_take_of_le (by omega)]
      rw [hnil] at hl
      simp at hl; omega
    obtain ⟨d_top, rev_init, hcons⟩ := List.exists_cons_of_ne_nil hrev_ne
    have hsnoc : ds.take (2 * s) = rev_init.reverse ++ [d_top] := by
      calc
        ds.take (2 * s) = (ds.take (2 * s)).reverse.reverse := (List.reverse_reverse _).symm
        _ = (d_top :: rev_init).reverse := by rw [hcons]
        _ = rev_init.reverse ++ [d_top] := List.reverse_cons
    have hinit_len : rev_init.reverse.length = 2 * s - 1 := by
      have hl : (ds.take (2 * s)).length = 2 * s := List.length_take_of_le (by omega)
      rw [hsnoc, List.length_append, List.length_singleton] at hl
      omega
    have hp2s_sub1 : 5 * X + 1 < 10 ^ (2 * s - 1) := by
      have hp_eq : 10 ^ (2 * s - 1) = X * Y := by
        dsimp [X, Y]
        rw [← pow_add]
        congr 1; omega
      rw [hp_eq]
      nlinarith
    have hd_top_zero : d_top = 0 := by
      have hv : Nat.ofDigits 10 (rev_init.reverse ++ [d_top]) = 5 * X + 1 := by
        rw [← hsnoc, ← hmod2s, hm_mod2s]
      rw [ofDigits10_append, hinit_len, Nat.ofDigits_singleton] at hv
      by_contra hnz
      have hge : 10 ^ (2 * s - 1) ≤ 10 ^ (2 * s - 1) * d_top :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hnz)
      omega
    have hrev_mod10 : Nat.ofDigits 10 (ds.take (2 * s)).reverse % 10 = 0 := by
      rw [hcons, hd_top_zero, Nat.ofDigits_cons]
      omega
    rw [hdiv] at hquot_mod10
    omega

private lemma bernoulli_sub_one_pow (A k : ℕ) (hA : k ≤ A) :
    A ^ k ≤ (A - 1) ^ k + k * A ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp; omega
    · have hk1 : 1 ≤ k := by omega
      have hih := ih (by omega)
      have hpowA : A ^ k = A * A ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ, mul_comm]
      have hA1 : 1 ≤ A := by omega
      have hmul : (A - 1) * A ^ k ≤ (A - 1) * (A - 1) ^ k + (A - 1) * (k * A ^ (k - 1)) := by
        have hm := Nat.mul_le_mul_left (A - 1) hih
        rwa [mul_add] at hm
      have hrhs : (A - 1) ^ (k + 1) = (A - 1) * (A - 1) ^ k := by rw [pow_succ, mul_comm]
      have hlhs : A ^ (k + 1) = A * A ^ k := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel]
      rw [hlhs, hrhs]
      have hpos_term : 0 ≤ k * A ^ (k - 1) := Nat.zero_le _
      zify [hA1] at hmul hpowA hpos_term ⊢
      nlinarith

private lemma repdigit_nine_even_mod10 (s m : ℕ) (hs : 1 ≤ s) :
    (10 ^ s - 1) ^ (2 * m) % 10 = 1 := by
  have h10 : 10 ∣ 10 ^ s := dvd_pow_self 10 (by omega)
  obtain ⟨q, hq⟩ := h10
  have hq1 : 1 ≤ q := by
    have hp : 10 ≤ 10 ^ s := le_self_pow₀ (by decide) (by omega)
    omega
  have hsub : 10 ^ s - 1 = 10 * (q - 1) + 9 := by omega
  have hsq : (10 ^ s - 1) ^ 2 % 10 = 1 := by
    rw [hsub]
    have hring : (10 * (q - 1) + 9) ^ 2 = 10 * (10 * (q - 1) ^ 2 + 18 * (q - 1) + 8) + 1 := by ring
    rw [hring]
    omega
  rw [pow_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih, hsq]

/-- Infinite Family 3 (Bernoulli Repdigit Wedge): `(10^s - 1)^(2m)` is NEVER a palindrome
    whenever `2m ≤ 8 * 10^(s - 1)`. -/
theorem repdigit_nine_even_pow {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hwedge : 2 * m ≤ 8 * 10 ^ (s - 1)) :
    ¬ (Nat.digits 10 ((10 ^ s - 1) ^ (2 * m))).Palindrome := by
  intro hpal
  set A := 10 ^ s
  set k := 2 * m
  have hk2 : 2 ≤ k := by omega
  have hA_eq : A = 10 * 10 ^ (s - 1) := by
    dsimp [A]
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
  have hk_le_A : k ≤ A := by omega
  have hbern := bernoulli_sub_one_pow A k hk_le_A
  have hlo2 : 2 * 10 ^ (s * k - 1) ≤ (A - 1) ^ k := by
    have hAk : A ^ k = 10 * 10 ^ (s * k - 1) := by
      have hsk_pos : 1 ≤ s * k := by nlinarith
      dsimp [A]
      rw [← pow_mul]
      conv_lhs => rw [← Nat.sub_add_cancel hsk_pos, pow_succ, mul_comm]
    have hAk1 : A ^ (k - 1) = 10 ^ (s * (k - 1)) := by
      dsimp [A]; rw [← pow_mul]
    have hpow_split : 10 ^ (s * k - 1) = 10 ^ (s - 1) * 10 ^ (s * (k - 1)) := by
      rw [← pow_add]
      congr 1
      have hsk : s * k = s + s * (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
        ring
      omega
    have hkAk1 : k * A ^ (k - 1) ≤ 8 * 10 ^ (s * k - 1) := by
      rw [hAk1, hpow_split, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hwedge
    omega
  have hlo1 : 10 ^ (s * k - 1) ≤ (A - 1) ^ k := by omega
  have hhi : (A - 1) ^ k < 10 ^ (s * k) := by
    have hltA : A - 1 < A := by omega
    have hpow_lt : (A - 1) ^ k < A ^ k :=
      Nat.pow_lt_pow_left hltA (by omega)
    have hAk : A ^ k = 10 ^ (s * k) := by dsimp [A]; rw [← pow_mul]
    omega
  have hlead := palindrome_lead_eq_mod10 (L := s * k) (by nlinarith) hlo1 hhi hpal
  have hmod1 : (A - 1) ^ k % 10 = 1 := repdigit_nine_even_mod10 s m hs
  have hge2 : 2 ≤ (A - 1) ^ k / 10 ^ (s * k - 1) := by
    have hp_pos : 0 < 10 ^ (s * k - 1) := pow_pos (by decide) _
    exact (Nat.le_div_iff_mul_le hp_pos).mpr hlo2
  omega

/-! ### Section 4: Second-Level Quantum-Gauge Reduction of `OMA.R_oeis_a393111_R1.H2` -/

/-- Expanded certified frontier: full 2D box `2 ≤ b ≤ 100, 5 ≤ k ≤ 100` (`b % 10 ≠ 0`)
    PLUS the deep OEIS A393111 dyadic corridor `b = 2, 5 ≤ k ≤ 4112` (`> 10^1237`). -/
def H1 : Prop :=
  (∀ b k : ℕ, 2 ≤ b → b ≤ 100 → 5 ≤ k → k ≤ 100 → b % 10 ≠ 0 →
    ¬ (Nat.digits 10 (b ^ k)).Palindrome) ∧
  (∀ k : ℕ, 5 ≤ k → k ≤ 4112 → ¬ (Nat.digits 10 (2 ^ k)).Palindrome)

/-- Compressed residual core outside the `(100, 100)` box, outside `2^k (k ≤ 4112)`,
    outside `(10^s + 1)^5`, and outside `(10^s - 1)^(2m)`, equipped with the Mod-11 odd-length
    lock and the universal all-depth Bilateral `10`-Adic ↔ Archimedean Clamp. -/
def H2 : Prop :=
  ∀ b k : ℕ, 2 ≤ b → 5 ≤ k → b % 10 ≠ 0 →
    (100 < b ∨ 100 < k) →
    (b = 2 → 4112 < k) →
    (∀ s : ℕ, 1 ≤ s → ¬ (b = 10 ^ s + 1 ∧ k = 5)) →
    (∀ s m : ℕ, 1 ≤ s → 1 ≤ m → 2 * m ≤ 8 * 10 ^ (s - 1) → ¬ (b = 10 ^ s - 1 ∧ k = 2 * m)) →
    (b % 11 ≠ 0 → Odd (Nat.digits 10 (b ^ k)).length) →
    (∀ L d : ℕ, 1 ≤ L → d ≤ L → 10 ^ (L - 1) ≤ b ^ k → b ^ k < 10 ^ L →
      b ^ k / 10 ^ (L - d) = Nat.ofDigits 10 ((Nat.digits 10 (b ^ k)).take d).reverse) →
    ¬ (Nat.digits 10 (b ^ k)).Palindrome

theorem main : H1 → H2 → OMA.R_oeis_a393111_R1.H2 := by
  intro h1 h2 b k hb hk _htail hb10
  by_cases hbox : b ≤ 100 ∧ k ≤ 100
  · exact h1.1 b k hb hbox.1 hk hbox.2 hb10
  · by_cases hb2 : b = 2 ∧ k ≤ 4112
    · rcases hb2 with ⟨rfl, hk4112⟩
      exact h1.2 k hk hk4112
    · by_cases hsim : ∃ s : ℕ, 1 ≤ s ∧ b = 10 ^ s + 1 ∧ k = 5
      · rcases hsim with ⟨s, hs, rfl, rfl⟩
        exact simmons_ten_pow_add_one_fifth hs
      · by_cases hrep : ∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ 2 * m ≤ 8 * 10 ^ (s - 1) ∧
            b = 10 ^ s - 1 ∧ k = 2 * m
        · rcases hrep with ⟨s, m, hs, hm, hw, rfl, rfl⟩
          exact repdigit_nine_even_pow hs hm hw
        · intro hpal
          have hout_box : 100 < b ∨ 100 < k := by omega
          have hout_b2 : b = 2 → 4112 < k := fun h => by omega
          have hno_sim : ∀ s : ℕ, 1 ≤ s → ¬ (b = 10 ^ s + 1 ∧ k = 5) :=
            fun s hs hc => hsim ⟨s, hs, hc.1, hc.2⟩
          have hno_rep : ∀ s m : ℕ, 1 ≤ s → 1 ≤ m → 2 * m ≤ 8 * 10 ^ (s - 1) →
              ¬ (b = 10 ^ s - 1 ∧ k = 2 * m) :=
            fun s m hs hm hw hc => hrep ⟨s, m, hs, hm, hw, hc.1, hc.2⟩
          have hodd : b % 11 ≠ 0 → Odd (Nat.digits 10 (b ^ k)).length :=
            fun hb11 => pow_palindrome_odd_len hb11 hpal
          have hclamp : ∀ L d : ℕ, 1 ≤ L → d ≤ L → 10 ^ (L - 1) ≤ b ^ k → b ^ k < 10 ^ L →
              b ^ k / 10 ^ (L - d) = Nat.ofDigits 10 ((Nat.digits 10 (b ^ k)).take d).reverse :=
            fun _ _ hL hd hlo hhi => palindrome_div_pow10_eq_take_rev hL hd hlo hhi hpal
          exact h2 b k hb hk hb10 hout_box hout_b2 hno_sim hno_rep hodd hclamp hpal

end OMA.R_oeis_a393111_R1_H2_R1
