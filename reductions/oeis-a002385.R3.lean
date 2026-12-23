import OMAStatements.S_oeis_a002385
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.Nat.Digits.Lemmas

/-!
Let d be the number of decimal digits of p, and let g be the number of digits lost
on passing to its prime index. The two Chebyshev estimates below confine every fixed
gap to the finite window 10^g < 40(d-1) and 2d < 3·10^(g+1). In particular the
cases with gap at most two end before 1500 digits. Within the larger-gap windows,
rank parity also removes the entire upper part of a family of decimal intervals.
The small-prime check and odd-length argument are reused from the first reduction.
-/

namespace OMA.R_oeis_a002385_R3

open OMA.S_oeis_a002385

private theorem index_le_power (k : ℕ) : k + 1 ≤ 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem primeCounting_pow_ten_lt (d k : ℕ) (hd : 3 * 10 ^ k ≤ 2 * d) :
    (10 ^ d).primeCounting < 10 ^ (d - k) := by
  let X := (10 : ℝ) ^ d
  let M := (10 : ℝ) ^ k
  have hki := index_le_power k
  have hkd : 2 * (k + 1) ≤ d := by
    cases k with
    | zero => norm_num at hd ⊢; omega
    | succ j =>
      have hi := index_le_power j
      rw [pow_succ] at hd
      omega
  have hM : 0 < M := by dsimp [M]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 < X := one_lt_pow₀ (by norm_num) (by omega)
  have hMle : 3 * M ≤ 2 * (d : ℝ) := by
    dsimp [M]
    exact_mod_cast hd
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 ≤ 5 / 8 * Real.log 10 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 4^8) (by norm_num : (4 : ℝ)^8 ≤ 10^5)
    rw [Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    linarith
  have hden : (3 / 4 * M) * Real.log 10 ≤ Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hX.le]
    dsimp [X]
    rw [Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right hMle hlog.le]
  have hD : 0 < (3 / 4 * M) * Real.log 10 := by positivity
  have hterm : Real.log 4 * X / Real.log (Real.sqrt X) ≤ (5 / 6) * (X / M) := by
    calc
      _ ≤ ((5 / 8) * Real.log 10 * X) / ((3 / 4 * M) * Real.log 10) := by
        apply div_le_div_of_nonneg_left (by positivity) hD hden |>.trans'
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hX.le)
          (le_trans hD.le hden)
      _ = _ := by field_simp; ring
  have hs : (10 * M)^2 ≤ X := by
    calc
      (10 * M)^2 = (10 : ℝ)^((k+1)*2) := by dsimp [M]; rw [pow_mul, pow_succ]; ring
      _ ≤ X := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : Real.sqrt X ≤ (1 / 10) * (X / M) := by
    have hb : 10 * M ≤ Real.sqrt X := (Real.le_sqrt (by positivity) hX.le).mpr hs
    have hprod := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg X)
    rw [Real.mul_self_sqrt hX.le] at hprod
    rw [← mul_div_assoc, le_div_iff₀ hM]
    linarith
  have h := Chebyshev.pi_le_log4_mul_div hX1
  have hf : ⌊X⌋₊ = 10^d := by
    dsimp [X]
    exact_mod_cast Nat.floor_natCast (10^d)
  rw [hf] at h
  have hlow : 0 < X / M := div_pos hX hM
  have hend : (Nat.primeCounting (10^d) : ℝ) < X / M := by linarith
  have heq : (10 : ℝ) ^ (d - k) = X / M := by
    rw [eq_div_iff hM.ne']
    dsimp [X,M]
    rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ d)]
  rw [← heq] at hend
  exact_mod_cast hend

theorem digit_gap_bound (p k : ℕ)
    (hgap : (Nat.digits 10 p).length ≤ (Nat.digits 10 p.primeCounting).length + k) :
    2 * (Nat.digits 10 p).length < 3 * 10 ^ (k + 1) := by
  let d := (Nat.digits 10 p).length
  change 2 * d < _
  by_contra! hd
  have hb := primeCounting_pow_ten_lt d (k + 1) hd
  have hp : p < 10 ^ d := Nat.lt_base_pow_length_digits (by norm_num)
  have hl := (Nat.digits_length_le_iff (b := 10) (by norm_num) p.primeCounting).2
    ((Nat.monotone_primeCounting hp.le).trans_lt hb)
  have hkd := index_le_power (k + 1)
  change d ≤ _ + k at hgap
  omega

lemma primeCounting_seven_tenths_lower (m k : ℕ) (hk : 1 ≤ k)
    (hmlo : k + 3 ≤ m) (hmhi : 10 * (m + 1) ≤ 21 * 10^k) :
    10 ^ (m - k) ≤ (7 * 10 ^ m).primeCounting := by
  let M := (10 : ℝ) ^ k
  let X := (10 : ℝ) ^ m
  have h10n : 10 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have h10 : 10 ≤ M := by dsimp [M]; exact_mod_cast h10n
  have hm : 10 * ((m : ℝ) + 1) ≤ 21 * M := by dsimp [M]; exact_mod_cast hmhi
  have hXge : 1000 * M ≤ X := calc
    _ = (10 : ℝ) ^ (k+3) := by dsimp [M]; rw [pow_add]; ring
    _ ≤ X := pow_le_pow_right₀ (by norm_num) hmlo
  have hX1 : 1 < X := by linarith
  have hX : 0 < X := by linarith
  have hM : 0 < M := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl10 : Real.log 10 ≤ 103 / 31 * Real.log 2 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 10^31) (by norm_num : (10 : ℝ)^31 ≤ 2^103)
    rw [Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    linarith
  have h7 : 1 < 7*X := by linarith
  have hlarge : 7 * X + 1 ≤ (10 : ℝ)^(m+1) := by rw [pow_succ]; change 7 * X + 1 ≤ X * 10; linarith
  have hlog := Real.log_le_log (by linarith : 0 < 7*X + 1) hlarge
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hlogb : Real.log (7 * X + 1) ≤ (699/100 * M) * Real.log 2 := calc
    _ ≤ (m + 1 : ℝ) * Real.log 10 := hlog
    _ ≤ (m + 1 : ℝ) * (103/31 * Real.log 2) := by gcongr
    _ = ((m + 1 : ℝ) * (103/31)) * Real.log 2 := by ring
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hl2.le; linarith
  have han : Real.log (7 * X) ≤ Real.log (7 * X + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hterm : (X/M) * Real.log (7*X) ≤ (699/100 * X) * Real.log 2 := calc
    _ ≤ (X/M) * ((699/100 * M) * Real.log 2) := by gcongr; exact han.trans hlogb
    _ = _ := by field_simp
  have herr : Real.log (7*X + 1) ≤ (1/100 * X) * Real.log 2 := by
    apply hlogb.trans
    apply mul_le_mul_of_nonneg_right _ hl2.le
    linarith
  have htotal : (X/M) * Real.log (7*X) ≤ (7*X) * Real.log 2 - Real.log (7*X+1) := by
    linarith [mul_pos hX hl2]
  have hpi := Chebyshev.pi_ge (7 * (10^m))
  push_cast at hpi
  change ((7*X) * Real.log 2 - Real.log (7*X+1)) / Real.log (7*X) ≤ _ at hpi
  have hxpi := ((le_div_iff₀ (Real.log_pos h7)).mpr htotal).trans hpi
  have he : (10 : ℝ) ^ (m - k) = X / M := by
    rw [eq_div_iff hM.ne']
    dsimp [X,M]
    rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ m)]
  rw [← he] at hxpi
  exact_mod_cast hxpi

theorem rank_excluded_on_bands (p m k : ℕ) (hk : 1 ≤ k) (ho : Odd k) (he : Even m)
    (hmin : 3 * 10^k ≤ 2 * (m+1)) (hmax : 10 * (m+1) ≤ 21 * 10^k)
    (hlo : 7 * 10^m ≤ p) (hhi : p < 10^(m+1)) :
    ¬ (p.primeCounting.Prime ∧ (Nat.digits 10 p.primeCounting).Palindrome) := by
  have hm : k + 3 ≤ m := by
    cases k with
    | zero => omega
    | succ j =>
      have h := index_le_power j
      rw [pow_succ] at hmin
      omega
  have hlow := (primeCounting_seven_tenths_lower m k hk hm hmax).trans (Nat.monotone_primeCounting hlo)
  have hu := (Nat.monotone_primeCounting hhi.le).trans_lt (primeCounting_pow_ten_lt (m+1) k hmin)
  have hdl := (Nat.lt_digits_length_iff (b := 10) (by norm_num) p.primeCounting).2 hlow
  have hdu := (Nat.digits_length_le_iff (b := 10) (by norm_num) p.primeCounting).2 hu
  change m - k < _ at hdl
  have hlen : (Nat.digits 10 p.primeCounting).length = m+1-k := by omega
  have heven : Even (Nat.digits 10 p.primeCounting).length := by
    rw [hlen]
    obtain ⟨a,ha⟩ := ho
    obtain ⟨j,hj⟩ := he
    refine ⟨j-a, ?_⟩
    omega
  have h100 : 100 ≤ 10 ^ (m-k) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ m-k)
  intro h
  have hdiv := Nat.eleven_dvd_of_palindrome h.2 heven
  have heq := (h.1.dvd_iff_eq (by decide : (11 : ℕ) ≠ 1)).mp hdiv
  change 10 ^ (m-k) ≤ _ at hlow
  omega


private theorem exponential_lower (m : ℕ) (hm : 2 ≤ m) : 20*(m+1) ≤ 10^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

lemma four_mul_digits_primeCounting (m : ℕ) (hm : 2 ≤ m) :
    10^m ≤ 4*m*(10^m).primeCounting := by
  let X := (10 : ℝ)^m
  have hX : 1 < X := one_lt_pow₀ (by norm_num) (by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h20 : 20*((m : ℝ)+1) ≤ X := by dsimp [X]; exact_mod_cast exponential_lower m hm
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h10 : Real.log 10 ≤ 10/3 * Real.log 2 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 10^3) (by norm_num : (10 : ℝ)^3 ≤ 2^10)
    rw [Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    linarith
  have hlog : Real.log X = m * Real.log 10 := by dsimp [X]; rw [Real.log_pow]
  have hmax : X + 1 ≤ (10 : ℝ)^(m+1) := by rw [pow_succ]; change X + 1 ≤ X * 10; linarith
  have hse := Real.log_le_log (by linarith : 0 < X+1) hmax
  rw [Real.log_pow] at hse
  push_cast at hse
  have herr : Real.log (X+1) ≤ (X/6)*Real.log 2 := calc
    _ ≤ (m+1 : ℝ)*Real.log 10 := hse
    _ ≤ (m+1 : ℝ)*(10/3*Real.log 2) := by gcongr
    _ = ((m+1 : ℝ)*(10/3)) * Real.log 2 := by ring
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ h2.le; linarith
  have hterm : (X/(4*m))*Real.log X ≤ (5/6*X)*Real.log 2 := calc
    _ = X/4 * Real.log 10 := by rw [hlog]; field_simp
    _ ≤ X/4 * (10/3 * Real.log 2) := by gcongr
    _ = _ := by ring
  have hnum : (X/(4*m))*Real.log X ≤ X*Real.log 2 - Real.log (X+1) := by linarith
  have hpi := Chebyshev.pi_ge (10^m)
  push_cast at hpi
  change (X * Real.log 2 - Real.log (X+1)) / Real.log X ≤ _ at hpi
  have hq := ((le_div_iff₀ (Real.log_pos hX)).2 hnum).trans hpi
  rw [div_le_iff₀ (by positivity)] at hq
  have hqn : 10^m ≤ (10^m).primeCounting * (4*m) := by dsimp [X] at hq; exact_mod_cast hq
  simpa [mul_comm] using hqn

theorem digit_gap_lower (p g : ℕ) (hd : 3 ≤ (Nat.digits 10 p).length)
    (hg : (Nat.digits 10 p.primeCounting).length + g = (Nat.digits 10 p).length) :
    10^g < 40 * ((Nat.digits 10 p).length - 1) := by
  let m := (Nat.digits 10 p).length - 1
  let e := (Nat.digits 10 p.primeCounting).length
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hp : 10^m ≤ p := (Nat.lt_digits_length_iff (b := 10) (by norm_num) p).1 (by dsimp [m]; omega)
  have hq : p.primeCounting < 10^e := Nat.lt_base_pow_length_digits (by norm_num)
  have hcount := four_mul_digits_primeCounting m hm
  have hlow := hcount.trans (Nat.mul_le_mul_left (4*m) (Nat.monotone_primeCounting hp))
  have hstrict := hlow.trans_lt (Nat.mul_lt_mul_of_pos_left hq (by omega : 0 < 4*m))
  have hten := Nat.mul_lt_mul_of_pos_right hstrict (by decide : 0 < 10)
  have hex : e+g = m+1 := by dsimp [m,e]; omega
  have hfull : (10:ℕ)^e * 10^g < (10:ℕ)^e * (40*m) := calc
    _ = 10^m * 10 := by rw [← pow_add, hex, pow_succ]
    _ < _ := by convert hten using 1; ring
  exact (Nat.mul_lt_mul_left (by positivity : 0 < (10:ℕ)^e)).mp hfull

private theorem prefixCheck : ∀ p < 100,
    (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting) ↔ p=3 ∨ p=5 ∨ p=11 := by
  simp only [IsPalindromicPrime]
  decide +kernel

private theorem oddLength {p : ℕ} (hp : IsPalindromicPrime p) (hgt : 11 < p) :
    Odd (Nat.digits 10 p).length := by
  rcases Nat.even_or_odd (Nat.digits 10 p).length with he | ho
  · have hd := Nat.eleven_dvd_of_palindrome hp.2 he
    have h := (hp.1.dvd_iff_eq (by decide : (11:ℕ) ≠ 1)).mp hd
    omega
  · exact ho

/-- Exhaust the finite search for a prime and index at most two digits apart. -/
def H1 : Prop :=
  ∀ p : ℕ, 100 ≤ p → (Nat.digits 10 p).length < 1500 →
    (Nat.digits 10 p).length ≤ (Nat.digits 10 p.primeCounting).length + 2 →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

/-- For each larger even gap, only a finite range of lengths and part of each indicated
    decimal interval still need to be searched. Here m is one less than the prime's length. -/
def H2 : Prop :=
  ∀ p m g : ℕ, Even m → Even g → 4 ≤ g → (Nat.digits 10 p).length = m + 1 →
    (Nat.digits 10 p.primeCounting).length + g = m + 1 →
    10^g < 40*m → 2*(m+1) < 3*10^(g+1) →
    (∀ k : ℕ, Odd k → 3*10^k ≤ 2*(m+1) → 10*(m+1) ≤ 21*10^k → p < 7*10^m) →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002385.main := by
  intro hsmall hlarge
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hp : p < 100
  · exact prefixCheck p hp
  constructor
  · intro h
    exfalso
    let d := (Nat.digits 10 p).length
    let e := (Nat.digits 10 p.primeCounting).length
    have hd : 3 ≤ d := (Nat.lt_digits_length_iff (b := 10) (k := 2) (by norm_num) p).2 (by omega)
    have hdOdd : Odd d := oddLength h.1 (by omega)
    have heOdd : Odd e := oddLength h.2 ((by decide +kernel : 11 < Nat.primeCounting 100).trans_le
      (Nat.monotone_primeCounting (by omega)))
    by_cases hs : d ≤ e + 2
    · have hb := digit_gap_bound p 2 hs
      change 2*d < 3 * 10 ^ (2 + 1) at hb
      exact hsmall p (by omega) (by omega) hs h
    · let m := d - 1
      let g := d - e
      have hm : d = m+1 := by dsimp [m]; omega
      have hg : e+g = d := by dsimp [g]; omega
      obtain ⟨a, ha⟩ := hdOdd
      obtain ⟨b, hb⟩ := heOdd
      have hme : Even m := ⟨a, by omega⟩
      have hge : Even g := ⟨a-b, by omega⟩
      have h4 : 4 ≤ g := by omega
      have hlo := digit_gap_lower p g hd hg
      have hhi := digit_gap_bound p g (le_of_eq hg.symm)
      change 2*d < 3*10^(g+1) at hhi
      refine hlarge p m g hme hge h4 hm (hg.trans hm) hlo (by simpa only [← hm] using hhi) ?_ h
      intro k hk1 hmin hmax
      by_contra! hup
      have hlt : p < 10^(m+1) := hm ▸ (Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide))
      have hkpos : 1 ≤ k := by obtain ⟨c, hc⟩ := hk1; omega
      exact rank_excluded_on_bands p m k hkpos hk1 hme hmin hmax hup hlt h.2
  · omega

end OMA.R_oeis_a002385_R3
