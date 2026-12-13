import OMAStatements.S_oeis_a259663
import Mathlib

open OMA.S_oeis_a259663

namespace OMA.P259663

/-- The 2-adic valuation is `n` exactly when `2 ^ n` divides and `2 ^ (n + 1)` does not. -/
lemma val_eq_iff (N n : ℕ) (hN : N ≠ 0) :
    padicValNat 2 N = n ↔ 2 ^ n ∣ N ∧ ¬ 2 ^ (n + 1) ∣ N := by
  constructor
  · intro h
    subst h
    refine ⟨(padicValNat_dvd_iff_le hN).mpr le_rfl, fun h => ?_⟩
    have := (padicValNat_dvd_iff_le hN).mp h
    omega
  · rintro ⟨h1, h2⟩
    have a := (padicValNat_dvd_iff_le hN).mp h1
    have b : ¬ (n + 1 ≤ padicValNat 2 N) :=
      fun h => h2 ((padicValNat_dvd_iff_le hN).mpr h)
    omega

lemma val_one (N : ℕ) (h : N % 4 = 2) : padicValNat 2 N = 1 := by
  rw [val_eq_iff N 1 (by omega)]
  have e1 : (2 : ℕ) ^ 1 = 2 := by norm_num
  have e2 : (2 : ℕ) ^ (1 + 1) = 4 := by norm_num
  rw [e1, e2]
  omega

lemma val_two_iff (N : ℕ) (hN : N ≠ 0) : padicValNat 2 N = 2 ↔ N % 8 = 4 := by
  rw [val_eq_iff N 2 hN]
  have e1 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have e2 : (2 : ℕ) ^ (2 + 1) = 8 := by norm_num
  rw [e1, e2]
  omega

lemma val_three_iff (N : ℕ) (hN : N ≠ 0) : padicValNat 2 N = 3 ↔ N % 16 = 8 := by
  rw [val_eq_iff N 3 hN]
  have e1 : (2 : ℕ) ^ 3 = 8 := by norm_num
  have e2 : (2 : ℕ) ^ (3 + 1) = 16 := by norm_num
  rw [e1, e2]
  omega

/-- A rising step: if `x + 1 = 4 * q` then `red x + 1 = 6 * q`. -/
lemma red_rise (x q : ℕ) (hx : x + 1 = 4 * q) : red x + 1 = 6 * q := by
  have hv : padicValNat 2 (3 * x + 1) = 1 := val_one _ (by omega)
  unfold red
  rw [hv, pow_one]
  omega

/-- A dropping step: if `x ≡ 1 (mod 4)` and `x > 1` then `red x < x`. -/
lemma red_drop (x : ℕ) (hx : x % 4 = 1) (h1 : 1 < x) : red x < x := by
  have e1 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have h4 : 2 ^ 2 ∣ 3 * x + 1 := by
    rw [e1]; omega
  have hv : 2 ≤ padicValNat 2 (3 * x + 1) := (padicValNat_dvd_iff_le (by omega)).mp h4
  have hpow : 2 ^ 2 ≤ 2 ^ padicValNat 2 (3 * x + 1) := Nat.pow_le_pow_right (by norm_num) hv
  have hle : (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1) ≤ (3 * x + 1) / 2 ^ 2 :=
    Nat.div_le_div_left hpow (by norm_num)
  rw [e1] at hle
  have hlt : (3 * x + 1) / 4 < x := by omega
  unfold red
  exact lt_of_le_of_lt hle hlt

lemma R_succ (S i : ℕ) : R S (i + 1) = red (R S i) := by
  unfold R
  rw [Function.iterate_succ_apply']

/-- While the 2-adic valuation of `R S i + 1` is at least 2, each step lowers it by one and
multiplies the odd part by 3. -/
lemma chain (S j m : ℕ) (hS : S + 1 = 2 ^ (j + 1) * m) :
    ∀ i d : ℕ, i + d = j → R S i + 1 = 2 ^ (d + 1) * (3 ^ i * m) := by
  intro i
  induction i with
  | zero =>
    intro d hd
    have hdj : d = j := by omega
    rw [hdj]
    show S + 1 = 2 ^ (j + 1) * (3 ^ 0 * m)
    rw [hS]; ring
  | succ i ih =>
    intro d hd
    have h := ih (d + 1) (by omega)
    have h4 : R S i + 1 = 4 * (2 ^ d * (3 ^ i * m)) := by rw [h]; ring
    rw [R_succ, red_rise _ _ h4]
    ring

lemma top (S j m : ℕ) (hS : S + 1 = 2 ^ (j + 1) * m) : R S j + 1 = 2 * (3 ^ j * m) := by
  have h := chain S j m hS j 0 (by omega)
  rw [h]; ring

lemma rise_all (S j m : ℕ) (hS : S + 1 = 2 ^ (j + 1) * m) :
    ∀ i : ℕ, 1 ≤ i → i < j + 1 → R S (i - 1) ≤ R S i := by
  intro i hi1 hi2
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, t + 1 + d = j := ⟨j - (t + 1), by omega⟩
  have ha := chain S j m hS t (d + 1) (by omega)
  have hb := chain S j m hS (t + 1) d (by omega)
  have ha' : R S t + 1 = 2 * (2 ^ (d + 1) * (3 ^ t * m)) := by rw [ha]; ring
  have hb' : R S (t + 1) + 1 = 3 * (2 ^ (d + 1) * (3 ^ t * m)) := by rw [hb]; ring
  have e : t + 1 - 1 = t := by omega
  rw [e]
  omega

lemma top_mod (x M : ℕ) (hx : x + 1 = 2 * M) (hM : M % 2 = 1) : x % 4 = 1 := by omega

lemma odd_top (j m : ℕ) (hm : Odd m) : (3 ^ j * m) % 2 = 1 :=
  Nat.odd_iff.mp ((Odd.pow (⟨1, rfl⟩ : Odd 3)).mul hm)

lemma drop_at (S j m : ℕ) (hS : S + 1 = 2 ^ (j + 1) * m) (hm : Odd m) (h1 : 1 < S) :
    R S (j + 1) < R S j := by
  have hx := top S j m hS
  have hM := odd_top j m hm
  have hge : S ≤ R S j := by
    have h23 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have h23m : 2 ^ j * m ≤ 3 ^ j * m := Nat.mul_le_mul_right m h23
    have e : S + 1 = 2 * (2 ^ j * m) := by rw [hS]; ring
    omega
  rw [R_succ]
  exact red_drop _ (top_mod _ _ hx hM) (lt_of_lt_of_le h1 hge)

/-- With `S + 1 = 2 ^ (j + 1) * m`, `m` odd, the first drop happens at index `j + 1`. -/
lemma inclass_iff (S j m : ℕ) (hS : S + 1 = 2 ^ (j + 1) * m) (hm : Odd m) (h1 : 1 < S)
    (n : ℕ) : InClass n (j + 1) S ↔ padicValNat 2 (3 * R S j + 1) = n := by
  have hrise := rise_all S j m hS
  have hdrop := drop_at S j m hS hm h1
  have e : j + 1 - 1 = j := by omega
  unfold InClass
  rw [e]
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · intro h
    exact ⟨by omega, hrise, hdrop, h⟩

lemma decomp_of_inclass (n k S : ℕ) (hodd : Odd S) (h1 : 1 < S) (h : InClass n k S) :
    ∃ j m : ℕ, k = j + 1 ∧ Odd m ∧ S + 1 = 2 ^ (j + 1) * m := by
  obtain ⟨a, m, hm, hSa⟩ := Nat.exists_eq_two_pow_mul_odd (n := S + 1) (by omega)
  have ha : a ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hSa
    have hS2 := Nat.odd_iff.mp hodd
    have hm2 := Nat.odd_iff.mp hm
    omega
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  refine ⟨j, m, ?_, hm, hSa⟩
  obtain ⟨hk1, hr, hd, _⟩ := h
  have hrise := rise_all S j m hSa
  have hdrop := drop_at S j m hSa hm h1
  rcases Nat.lt_trichotomy k (j + 1) with hlt | heq | hgt
  · have h2 := hrise k hk1 hlt
    omega
  · exact heq
  · have h2 := hr (j + 1) (by omega) hgt
    have e : j + 1 - 1 = j := by omega
    rw [e] at h2
    omega

lemma decomp_of_mod (S P D c : ℕ) (hP : 1 ≤ P) (hc : 1 ≤ c) (h : S % (D * P) = c * P - 1) :
    S + 1 = P * (D * (S / (D * P)) + c) := by
  have h1 := Nat.div_add_mod S (D * P)
  have hcP : 1 ≤ c * P := Nat.mul_pos hc hP
  rw [h] at h1
  have e : P * (D * (S / (D * P)) + c) = D * P * (S / (D * P)) + c * P := by ring
  rw [e]
  omega

lemma odd_aux (D q c : ℕ) (hD : D % 2 = 0) (hc : c % 2 = 1) : (D * q + c) % 2 = 1 := by
  rw [Nat.add_mod, Nat.mul_mod, hD, hc]
  simp

lemma decomp_of_res (S k D c : ℕ) (hk : 1 ≤ k) (hc : c % 2 = 1) (hD : D % 2 = 0)
    (h : S % (D * 2 ^ k) = c * 2 ^ k - 1) :
    ∃ j m : ℕ, k = j + 1 ∧ Odd m ∧ S + 1 = 2 ^ (j + 1) * m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨j, D * (S / (D * 2 ^ (j + 1))) + c, rfl, Nat.odd_iff.mpr (odd_aux _ _ _ hD hc),
    decomp_of_mod S (2 ^ (j + 1)) D c Nat.one_le_two_pow (by omega) h⟩

/-- The residue of `S` modulo `D * P` when `S + 1 = P * m`. -/
lemma res (S P m D c : ℕ) (hP : 1 ≤ P) (hS : S + 1 = P * m) (hc : m % D = c) (hc1 : 1 ≤ c)
    (hD : 0 < D) : S % (D * P) = c * P - 1 := by
  have hcD : c + 1 ≤ D := by
    have h := Nat.mod_lt m hD
    omega
  have hm : D * (m / D) + c = m := by
    rw [← hc]; exact Nat.div_add_mod m D
  have hcP : 1 ≤ c * P := Nat.mul_pos hc1 hP
  have h2 : (c + 1) * P ≤ D * P := Nat.mul_le_mul_right P hcD
  have h3 : (c + 1) * P = c * P + P := by ring
  have e : S + 1 = D * P * (m / D) + c * P := by
    have hPm : P * m = P * (D * (m / D) + c) := by rw [hm]
    rw [hS, hPm]; ring
  have h : S = D * P * (m / D) + (c * P - 1) := by omega
  have hlt : c * P - 1 < D * P := by omega
  rw [h, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hlt

lemma pow3 (j : ℕ) : 3 ^ j % 8 = if j % 2 = 0 then 1 else 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

lemma Mmod (j m : ℕ) : (3 ^ j * m) % 8 = (if j % 2 = 0 then 1 else 3) * (m % 8) % 8 := by
  rw [Nat.mul_mod, pow3]

lemma arith2 (x M : ℕ) (hx : x + 1 = 2 * M) (hM : M % 2 = 1) :
    ((3 * x + 1) % 8 = 4 ↔ M % 4 = 1) ∧ ((3 * x + 1) % 16 = 8 ↔ M % 8 = 7) := by
  constructor <;> omega

lemma final_arith (j m M P r4 r8 : ℕ) (hm : m % 2 = 1) (hP : 1 ≤ P)
    (hM : M % 8 = (if j % 2 = 0 then 1 else 3) * (m % 8) % 8)
    (h4 : r4 = m % 4 * P - 1) (h8 : r8 = m % 8 * P - 1) :
    (M % 4 = 1 ↔ r4 = if (j + 1) % 2 = 1 then P - 1 else 3 * P - 1) ∧
    (M % 8 = 7 ↔ r8 = if (j + 1) % 2 = 1 then 7 * P - 1 else 5 * P - 1) := by
  have hc : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rcases hc with hc | hc | hc | hc
  · have hc4 : m % 4 = 1 := by omega
    rw [hc4] at h4
    rw [hc] at h8 hM
    split_ifs at hM ⊢ <;> constructor <;> omega
  · have hc4 : m % 4 = 3 := by omega
    rw [hc4] at h4
    rw [hc] at h8 hM
    split_ifs at hM ⊢ <;> constructor <;> omega
  · have hc4 : m % 4 = 1 := by omega
    rw [hc4] at h4
    rw [hc] at h8 hM
    split_ifs at hM ⊢ <;> constructor <;> omega
  · have hc4 : m % 4 = 3 := by omega
    rw [hc4] at h4
    rw [hc] at h8 hM
    split_ifs at hM ⊢ <;> constructor <;> omega

lemma core (S j m : ℕ) (hS : S + 1 = 2 ^ (j + 1) * m) (hm : Odd m) (h1 : 1 < S) :
    (InClass 2 (j + 1) S ↔ S % 2 ^ (2 + (j + 1)) = T2 (j + 1)) ∧
    (InClass 3 (j + 1) S ↔ S % 2 ^ (3 + (j + 1)) = T3 (j + 1)) := by
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hP : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have hx := top S j m hS
  have hMo := odd_top j m hm
  have hx0 : 3 * R S j + 1 ≠ 0 := by omega
  have e4 : 2 ^ (2 + (j + 1)) = 4 * 2 ^ (j + 1) := by rw [pow_add]; norm_num
  have e8 : 2 ^ (3 + (j + 1)) = 8 * 2 ^ (j + 1) := by rw [pow_add]; norm_num
  have r4 := res S (2 ^ (j + 1)) m 4 (m % 4) hP hS rfl (by omega) (by norm_num)
  have r8 := res S (2 ^ (j + 1)) m 8 (m % 8) hP hS rfl (by omega) (by norm_num)
  have ha := arith2 (R S j) (3 ^ j * m) hx hMo
  have hf := final_arith j m (3 ^ j * m) (2 ^ (j + 1)) _ _ hm2 hP (Mmod j m) r4 r8
  rw [inclass_iff S j m hS hm h1 2, inclass_iff S j m hS hm h1 3, val_two_iff _ hx0,
    val_three_iff _ hx0, e4, e8, ha.1, ha.2]
  exact hf

end OMA.P259663

open OMA.P259663 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259663.main := by
  intro k hk S hodd h1
  have e4 : 2 ^ (2 + k) = 4 * 2 ^ k := by rw [pow_add]; norm_num
  have e8 : 2 ^ (3 + k) = 8 * 2 ^ k := by rw [pow_add]; norm_num
  constructor
  · constructor
    · intro h
      obtain ⟨j, m, rfl, hm, hS⟩ := decomp_of_inclass 2 k S hodd h1 h
      exact (core S j m hS hm h1).1.mp h
    · intro h
      have h' : ∃ c : ℕ, c % 2 = 1 ∧ S % (4 * 2 ^ k) = c * 2 ^ k - 1 := by
        rw [e4] at h
        unfold T2 at h
        split_ifs at h
        · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
        · exact ⟨3, by norm_num, h⟩
      obtain ⟨c, hc, hres⟩ := h'
      obtain ⟨j, m, rfl, hm, hS⟩ := decomp_of_res S k 4 c hk hc (by norm_num) hres
      exact (core S j m hS hm h1).1.mpr h
  · constructor
    · intro h
      obtain ⟨j, m, rfl, hm, hS⟩ := decomp_of_inclass 3 k S hodd h1 h
      exact (core S j m hS hm h1).2.mp h
    · intro h
      have h' : ∃ c : ℕ, c % 2 = 1 ∧ S % (8 * 2 ^ k) = c * 2 ^ k - 1 := by
        rw [e8] at h
        unfold T3 at h
        split_ifs at h
        · exact ⟨7, by norm_num, h⟩
        · exact ⟨5, by norm_num, h⟩
      obtain ⟨c, hc, hres⟩ := h'
      obtain ⟨j, m, rfl, hm, hS⟩ := decomp_of_res S k 8 c hk hc (by norm_num) hres
      exact (core S j m hS hm h1).2.mpr h
