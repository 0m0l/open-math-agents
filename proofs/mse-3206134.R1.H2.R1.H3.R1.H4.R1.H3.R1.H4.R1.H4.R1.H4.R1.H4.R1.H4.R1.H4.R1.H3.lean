import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite band (H3). `P = ∏ (a + i * d)` satisfies `4 ∣ P`, so `a % 25` and `d % 50` fix `P % 100`,
and a palindrome then has a known leading pair of digits. For each class the kernel sweeps only the
pairs `(a, d)` whose product has that leading pair. The window ends are linear certificates that the
kernel checks at each outer index.
-/

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open Finset OMA.S_mse_3206134

def pr : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, a, d => pr k a d * (a + k * d)

theorem pr_eq (n a d : ℕ) : pr n a d = ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ← ih]; rfl

theorem pr_mono (n : ℕ) {a b d e : ℕ} (h : a ≤ b) (h' : d ≤ e) : pr n a d ≤ pr n b e := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.mul_le_mul ih (Nat.add_le_add h (Nat.mul_le_mul_left _ h'))

theorem pr_mono_n (a d : ℕ) (ha : 1 ≤ a) {m n : ℕ} (h : m ≤ n) : pr m a d ≤ pr n a d := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem pr_mod (n a d m : ℕ) : pr n a d % m = pr n (a % m) (d % m) % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.ModEq m (pr n a d * (a + n * d)) (pr n (a % m) (d % m) * (a % m + n * (d % m)))
    exact Nat.ModEq.mul ih (Nat.ModEq.add (Nat.mod_modEq a m).symm
      (Nat.ModEq.mul_left n (Nat.mod_modEq d m).symm))

/-- The outer `f` digit pairs of `P`, read as an `L`-digit numeral, agree. -/
def out (P L : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => out P L f && Nat.beq (P / 10 ^ f % 10) (P / 10 ^ (L - 1 - f) % 10)

theorem digit_symm {P L i : ℕ} (hpal : IsPalindrome P) (hL : (Nat.digits 10 P).length = L)
    (hi : i < L) : P / 10 ^ i % 10 = P / 10 ^ (L - 1 - i) % 10 := by
  rw [← Nat.getD_digits P i (by decide), ← Nat.getD_digits P (L - 1 - i) (by decide)]
  unfold IsPalindrome at hpal
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have h := List.getElem_reverse (l := Nat.digits 10 P) (i := i) (by simpa using by omega)
  simp only [hpal, hL] at h
  exact h

theorem out_true {P L : ℕ} (hpal : IsPalindrome P) (hL : (Nat.digits 10 P).length = L) :
    ∀ f, f ≤ L → out P L f = true
  | 0, _ => rfl
  | f + 1, hf => by
    rw [out, out_true hpal hL f (by omega), Bool.true_and, Nat.beq_eq]
    exact digit_symm hpal hL (by omega)

theorem digits_len {P L : ℕ} (h1 : 1 ≤ L) (hlo : 10 ^ (L - 1) ≤ P) (hhi : P < 10 ^ L) :
    (Nat.digits 10 P).length = L := by
  have hle : (Nat.digits 10 P).length ≤ L :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) P).mpr hhi
  have hgt : L - 1 < (Nat.digits 10 P).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) P).mpr hlo
  omega

/-- Digit `10 ^ i` of `P` against the digit at the power `y`. -/
def eqd (P x y : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div P x) 10) (Nat.mod (Nat.div P y) 10)

/-- One-term test: the third pair, the fourth pair, then the outer fourteen pairs. -/
def tst (L L3 L4 P : ℕ) : Bool :=
  cond (eqd P 100 L3) (cond (eqd P 1000 L4) (!(out P L 14)) true) true

theorem tst_false {P L L3 L4 : ℕ} (hL8 : 14 ≤ L) (h3 : L3 = 10 ^ (L - 3)) (h4 : L4 = 10 ^ (L - 4))
    (hpal : IsPalindrome P) (hL : (Nat.digits 10 P).length = L) : tst L L3 L4 P = false := by
  have e3 : eqd P 100 L3 = true := by
    have h := digit_symm hpal hL (show 2 < L by omega)
    rw [show L - 1 - 2 = L - 3 by omega] at h
    rw [h3]
    exact Nat.beq_eq.mpr h
  have e4 : eqd P 1000 L4 = true := by
    have h := digit_symm hpal hL (show 3 < L by omega)
    rw [show L - 1 - 3 = L - 4 by omega] at h
    rw [h4]
    exact Nat.beq_eq.mpr h
  rw [tst, e3, e4, out_true hpal hL 14 hL8]
  rfl

/-- `t` holds on `[s, s + len)`. -/
def allb (t : ℕ → Bool) (s len : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => cond (t (Nat.add s k)) ih false) len

theorem allb_sound {t : ℕ → Bool} {s i : ℕ} :
    ∀ len, allb t s len = true → s ≤ i → i < s + len → t i = true
  | 0, _, h1, h2 => by omega
  | k + 1, h, h1, h2 => by
    change cond (t (s + k)) (allb t s k) false = true at h
    cases ht : t (s + k) with
    | false => rw [ht] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [ht] at h
      by_cases hc : i = s + k
      · rw [hc]; exact ht
      · exact allb_sound k h h1 (by omega)

/-- Fixed outer variable: `G x` reaches `[lo, hi)` only at inner indices in `[s, e)`, and `t`
holds there. `f j` is the value at the inner index `j`. -/
def one (t : ℕ → Bool) (lo hi : ℕ) (f : ℕ → ℕ) (s e : ℕ) : Bool :=
  cond (cond (Nat.beq s 0) true (Nat.ble (Nat.succ (f (Nat.sub s 1))) lo))
    (cond (Nat.ble hi (f e)) (allb (fun j => t (f j)) s (Nat.sub e s)) false) false

theorem one_sound {t : ℕ → Bool} {lo hi : ℕ} {f : ℕ → ℕ} {s e j : ℕ} (hf : Monotone f)
    (h : one t lo hi f s e = true) (h1 : lo ≤ f j) (h2 : f j < hi) : t (f j) = true := by
  unfold one at h
  cases c1 : (cond (Nat.beq s 0) true (Nat.ble (Nat.succ (f (Nat.sub s 1))) lo)) with
  | false => rw [c1] at h; exact absurd h Bool.false_ne_true
  | true =>
  cases c2 : Nat.ble hi (f e) with
  | false => rw [c1, c2] at h; exact absurd h Bool.false_ne_true
  | true =>
  rw [c1, c2] at h
  have he : j < e := by
    by_contra hc
    have := hf (not_lt.mp hc)
    have := Nat.le_of_ble_eq_true c2
    omega
  have hs : s ≤ j := by
    by_contra hc
    have hb : Nat.beq s 0 = false := by
      cases hb : Nat.beq s 0 with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true hb; omega
    rw [hb] at c1
    have c1 : f (s - 1) + 1 ≤ lo := Nat.le_of_ble_eq_true c1
    have := hf (show j ≤ s - 1 by omega)
    omega
  exact allb_sound (t := fun j => t (f j)) _ h hs (by change j < s + (e - s); omega)

/-- Outer indices `i0, i0 + 1, ...`: each segment `(len, s, u, e, v)` has the windows
`[s - u * k / 2 ^ 16, e - v * k / 2 ^ 16)` for `k < len`. -/
def run (t : ℕ → Bool) (lo hi : ℕ) (F : ℕ → ℕ → ℕ) (i1 : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | i0, [] => Nat.beq i0 i1
  | i0, (len, s, u, e, v) :: l =>
    cond (allb (fun k => one t lo hi (F (Nat.add i0 k)) (Nat.sub s (Nat.div (Nat.mul u k) 65536))
      (Nat.sub e (Nat.div (Nat.mul v k) 65536))) 0 len) (run t lo hi F i1 (Nat.add i0 len) l) false

/-- `t` holds at every value in `[lo, hi)` with outer index in `[i0, i1)`. -/
def Cov (t : ℕ → Bool) (lo hi : ℕ) (F : ℕ → ℕ → ℕ) (i0 i1 : ℕ) : Prop :=
  ∀ i j, i0 ≤ i → i < i1 → lo ≤ F i j → F i j < hi → t (F i j) = true

theorem run_sound {t : ℕ → Bool} {lo hi : ℕ} {F : ℕ → ℕ → ℕ} {i1 : ℕ} (hF : ∀ i, Monotone (F i)) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i0 : ℕ), run t lo hi F i1 i0 l = true →
      Cov t lo hi F i0 i1
  | [], i0, h => by
    intro i j a1 a2
    have := Nat.eq_of_beq_eq_true h
    omega
  | (len, s, u, e, v) :: l, i0, h => by
    intro i j a1 a2 h1 h2
    unfold run at h
    generalize hA : allb _ 0 len = A at h
    cases A with
    | false => exact absurd h Bool.false_ne_true
    | true =>
    by_cases hi : i < i0 + len
    · have h3 := allb_sound (i := i - i0) _ hA (Nat.zero_le _) (by omega)
      beta_reduce at h3
      rw [show Nat.add i0 (i - i0) = i from Nat.add_sub_cancel' a1] at h3
      exact one_sound (hF i) h3 h1 h2
    · exact run_sound hF l _ h i j (not_lt.mp hi) a2 h1 h2

theorem Cov.app {t : ℕ → Bool} {lo hi : ℕ} {F : ℕ → ℕ → ℕ} {i0 i1 i2 : ℕ}
    (h : Cov t lo hi F i0 i1) (h' : Cov t lo hi F i1 i2) : Cov t lo hi F i0 i2 := by
  intro i j a1 a2
  by_cases hc : i < i1
  · exact h i j a1 hc
  · exact h' i j (not_lt.mp hc) a2

theorem Cov.all {t : ℕ → Bool} {lo hi : ℕ} {F : ℕ → ℕ → ℕ} {i1 : ℕ} (h : Cov t lo hi F 0 i1)
    (hF : ∀ i, Monotone (F i)) (hF' : ∀ j, Monotone (fun i => F i j)) (he : hi ≤ F i1 0) :
    ∀ i j, lo ≤ F i j → F i j < hi → t (F i j) = true := by
  intro i j h1 h2
  refine h i j (Nat.zero_le _) ?_ h1 h2
  by_contra hc
  have h3 : F i1 j ≤ F i j := hF' j (not_lt.mp hc)
  have h4 := hF i1 (Nat.zero_le j)
  omega

/-- Reverse of a two-digit block. -/
def rev2 (x : ℕ) : ℕ := x % 10 * 10 + x / 10 % 10

theorem lead2 {P L : ℕ} (hpal : IsPalindrome P) (hL : (Nat.digits 10 P).length = L) (hL8 : 14 ≤ L)
    (hhi : P < 10 ^ L) : P / 10 ^ (L - 2) = rev2 (P % 100) := by
  have h0 := digit_symm hpal hL (i := 0) (by omega)
  have h1 := digit_symm hpal hL (i := 1) (by omega)
  have e0 : P / 10 ^ (L - 1 - 0) = P / 10 ^ (L - 2) / 10 := by
    rw [Nat.div_div_eq_div_mul, show L - 1 - 0 = (L - 2) + 1 by omega, pow_succ]
  have hq : P / 10 ^ (L - 2) < 100 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc P < 10 ^ L := hhi
      _ = 10 ^ 2 * 10 ^ (L - 2) := by
        rw [← pow_add]
        congr 1
        omega
      _ = 100 * 10 ^ (L - 2) := by norm_num
  rw [e0] at h0
  rw [show L - 1 - 1 = L - 2 by omega] at h1
  rw [pow_zero, Nat.div_one] at h0
  rw [pow_one] at h1
  clear e0
  generalize P / 10 ^ (L - 2) = Q at *
  have r0 : P % 100 % 10 = P % 10 := Nat.mod_mod_of_dvd P (by norm_num)
  have r1 : P % 100 / 10 % 10 = P / 10 % 10 := by omega
  unfold rev2
  rw [r0, r1, h0, h1]
  omega

/-- The class `a = u (mod 25)`, `d = v (mod D)`: `tst` holds at each product whose leading two
digits are the reversed last two digits. -/
def Cl (n L D u v : ℕ) : Prop := ∀ a d, a % 25 = u → d % D = v →
  rev2 (76 * pr n u v % 100) * 10 ^ (L - 2) ≤ pr n a d →
  pr n a d < (rev2 (76 * pr n u v % 100) + 1) * 10 ^ (L - 2) →
  tst L (10 ^ (L - 3)) (10 ^ (L - 4)) (pr n a d) = true

/-- Side conditions of one class, all on literals. -/
def side (n L u v lo hi L3 L4 : ℕ) : Bool :=
  (Nat.beq lo (rev2 (76 * pr n u v % 100) * 10 ^ (L - 2)) &&
    Nat.beq hi ((rev2 (76 * pr n u v % 100) + 1) * 10 ^ (L - 2))) &&
  (Nat.beq L3 (10 ^ (L - 3)) && Nat.beq L4 (10 ^ (L - 4)))

/-- Outer variable `a`. -/
def Fa (g : ℕ → ℕ → ℕ) (D u v i j : ℕ) : ℕ :=
  g (Nat.add u (Nat.mul 25 i)) (Nat.add v (Nat.mul D j))

/-- Outer variable `d`. -/
def Fd (g : ℕ → ℕ → ℕ) (D u v i j : ℕ) : ℕ :=
  g (Nat.add u (Nat.mul 25 j)) (Nat.add v (Nat.mul D i))

theorem Fa1 {g : ℕ → ℕ → ℕ} {n : ℕ} (hg : ∀ a d, g a d = pr n a d) (D u v i : ℕ) :
    Monotone (Fa g D u v i) := by
  intro x y h
  unfold Fa
  rw [hg, hg]
  exact pr_mono n le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

theorem Fa2 {g : ℕ → ℕ → ℕ} {n : ℕ} (hg : ∀ a d, g a d = pr n a d) (D u v j : ℕ) :
    Monotone (fun i => Fa g D u v i j) := by
  intro x y h
  change Fa g D u v x j ≤ Fa g D u v y j
  unfold Fa
  rw [hg, hg]
  exact pr_mono n (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) le_rfl

theorem Cl_a {g : ℕ → ℕ → ℕ} {n L D u v lo hi L3 L4 i1 : ℕ} (hg : ∀ a d, g a d = pr n a d)
    (hs : side n L u v lo hi L3 L4 = true) (h : Cov (tst L L3 L4) lo hi (Fa g D u v) 0 i1)
    (he : Nat.ble hi (Fa g D u v i1 0) = true) : Cl n L D u v := by
  simp only [side, Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hs
  intro a d ha hd h1 h2
  have e : Fa g D u v (a / 25) (d / D) = pr n a d := by
    unfold Fa
    rw [hg, ← ha, ← hd]
    congr 1
    · exact Nat.mod_add_div a 25
    · exact Nat.mod_add_div d D
  rw [← e] at h1 h2 ⊢
  exact h.all (Fa1 hg D u v) (Fa2 hg D u v) (Nat.le_of_ble_eq_true he) _ _ h1 h2

theorem Cl_d {g : ℕ → ℕ → ℕ} {n L D u v lo hi L3 L4 i1 : ℕ} (hg : ∀ a d, g a d = pr n a d)
    (hs : side n L u v lo hi L3 L4 = true) (h : Cov (tst L L3 L4) lo hi (Fd g D u v) 0 i1)
    (he : Nat.ble hi (Fd g D u v i1 0) = true) : Cl n L D u v := by
  simp only [side, Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hs
  intro a d ha hd h1 h2
  have e : Fd g D u v (d / D) (a / 25) = pr n a d := by
    unfold Fd
    rw [hg, ← ha, ← hd]
    congr 1
    · exact Nat.mod_add_div a 25
    · exact Nat.mod_add_div d D
  rw [← e] at h1 h2 ⊢
  exact h.all (fun i => Fa2 hg D u v i) (fun j => Fa1 hg D u v j) (Nat.le_of_ble_eq_true he) _ _ h1 h2

/-- The last two digits of the product, from the class of `(a, d)`. -/
def Hm (n D : ℕ) : Prop := ∀ a < 100, ∀ d < 10, a % 5 ≠ 0 →
  pr n a (10 * d + 5) % 100 = 76 * pr n (a % 25) ((10 * d + 5) % D) % 100

theorem fin_sound {n L D a d : ℕ} (hD : D ∣ 100) (hm : Hm n D) (hL8 : 14 ≤ L)
    (hc : Cl n L D (a % 25) (d % D)) (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0)
    (h1 : 10 ^ (L - 1) ≤ pr n a d) (h2 : pr n a d < 10 ^ L) : ¬ IsPalindrome (pr n a d) := by
  intro hpal
  have hlen := digits_len (by omega) h1 h2
  have hq := lead2 hpal hlen hL8 h2
  have hr : pr n a d % 100 = 76 * pr n (a % 25) (d % D) % 100 := by
    have h := hm (a % 100) (by omega) (d % 100 / 10) (by omega) (by omega)
    rw [show 10 * (d % 100 / 10) + 5 = d % 100 by omega, Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 100),
      Nat.mod_mod_of_dvd _ hD] at h
    rw [pr_mod, h]
  rw [hr] at hq
  have h3 := hc a d rfl rfl (by rw [← hq]; exact Nat.div_mul_le_self _ _)
    (by rw [← hq]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _))
  rw [tst_false hL8 rfl rfl hpal hlen] at h3
  exact Bool.false_ne_true h3

/-- All pairs `(a + 1, 10 * i + 5)` with `a < A` and `i < I`, for progressions with many terms. -/
def rect (g : ℕ → ℕ → ℕ) (L lo hi L3 L4 A I : ℕ) : Bool :=
  allb (fun i => allb (fun a => cond (Nat.ble hi (g (Nat.succ a) (Nat.add (Nat.mul 10 i) 5))) true
    (cond (Nat.ble (Nat.succ (g (Nat.succ a) (Nat.add (Nat.mul 10 i) 5))) lo) true
      (tst L L3 L4 (g (Nat.succ a) (Nat.add (Nat.mul 10 i) 5))))) 0 A) 0 I

theorem rect_sound {g : ℕ → ℕ → ℕ} {n L lo hi L3 L4 A I a d : ℕ} (hg : ∀ a d, g a d = pr n a d)
    (h : rect g L lo hi L3 L4 A I = true) (hlo : lo = 10 ^ (L - 1)) (hhi : hi = 10 ^ L)
    (h3 : L3 = 10 ^ (L - 3)) (h4 : L4 = 10 ^ (L - 4)) (hL : 14 ≤ L)
    (hA : hi ≤ pr n (A + 1) 5) (hI : hi ≤ pr n 1 (10 * I + 5))
    (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ (L - 1) ≤ pr n a d) (h2 : pr n a d < 10 ^ L) :
    ¬ IsPalindrome (pr n a d) := by
  intro hpal
  rw [← hlo] at h1
  rw [← hhi] at h2
  have a1 : a - 1 < A := by
    by_contra hc
    have := pr_mono n (show A + 1 ≤ a by omega) (show 5 ≤ d by omega)
    omega
  have a2 : d / 10 < I := by
    by_contra hc
    have := pr_mono n ha (show 10 * I + 5 ≤ d by omega)
    omega
  have h5 := allb_sound (i := d / 10) _ h (Nat.zero_le _) (by omega)
  have h6 := allb_sound (i := a - 1) _ h5 (Nat.zero_le _) (by omega)
  beta_reduce at h6
  rw [show Nat.succ (a - 1) = a by omega, show Nat.add (Nat.mul 10 (d / 10)) 5 = d by
    change 10 * (d / 10) + 5 = d
    omega, hg] at h6
  have c1 : Nat.ble hi (pr n a d) = false := by
    cases hb : Nat.ble hi (pr n a d) with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true hb; omega
  have c2 : Nat.ble (Nat.succ (pr n a d)) lo = false := by
    cases hb : Nat.ble (Nat.succ (pr n a d)) lo with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true hb; omega
  rw [c1, c2, tst_false hL h3 h4 hpal (digits_len (by omega) (hlo ▸ h1) (hhi ▸ h2))] at h6
  exact Bool.false_ne_true h6

def h8 (x y : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (x) (Nat.add x (Nat.mul 6 y))) (Nat.add x (Nat.mul 10 y))) (Nat.add x (Nat.mul 12 y))

def g8 (a d : ℕ) : ℕ := h8 (Nat.mul a (Nat.add a (Nat.mul 7 d))) (Nat.mul d d)

theorem e8 (a d : ℕ) : g8 a d = pr 8 a d := by
  simp only [g8, h8, pr, Nat.mul_eq, Nat.add_eq]
  ring

theorem hm8 : Hm 8 50 := by
  unfold Hm
  decide +kernel

private def c8_38_1_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 1 5) 1483 0 [(38, 2112, 446353, 2119, 448124), (44, 1853, 420649, 1860, 420649), (45, 1571, 390237, 1578, 390237), (39, 1304, 360448, 1311, 362172), (34, 1090, 335623, 1096, 335623), (35, 916, 308404, 922, 308404), (40, 751, 277267, 758, 278948), (37, 582, 243939, 588, 243939), (29, 446, 212992, 451, 212992), (33, 351, 180224, 357, 182272), (31, 261, 146363, 266, 148548), (36, 191, 112347, 196, 114219), (33, 130, 81920, 134, 83968), (36, 88, 56173, 92, 58046), (56, 57, 33363, 61, 34555), (70, 29, 15196, 32, 16146), (154, 12, 4711, 15, 4711), (693, 1, 378, 4, 284)] = true := by
  decide +kernel

private theorem C8_38_1_5 : Cl 8 38 50 1 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 5 i) _ _ c8_38_1_5_0) (by decide +kernel)

private def c8_38_1_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 1 15) 1509 0 [(35, 2143, 447186, 2150, 449114), (38, 1905, 425098, 1911, 425098), (38, 1658, 398529, 1665, 400300), (42, 1427, 372436, 1434, 374034), (45, 1188, 341085, 1195, 342574), (35, 954, 312259, 960, 312259), (33, 788, 284672, 794, 286720), (39, 644, 255245, 650, 255245), (33, 493, 221184, 499, 223232), (31, 382, 190054, 387, 190054), (35, 292, 156129, 297, 156129), (36, 209, 121709, 213, 119837), (38, 143, 86790, 147, 86790), (44, 93, 56391, 97, 57915), (55, 56, 32768, 59, 32768), (68, 29, 15650, 32, 16628), (176, 12, 4493, 15, 4493), (688, 1, 286, 3, 190)] = true := by
  decide +kernel

private theorem C8_38_1_15 : Cl 8 38 50 1 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 15 i) _ _ c8_38_1_15_0) (by decide +kernel)

private def c8_38_1_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 1 25) 1502 0 [(40, 2134, 445308, 2140, 445308), (36, 1862, 421302, 1869, 423175), (41, 1630, 394854, 1637, 396492), (42, 1383, 367640, 1390, 369239), (40, 1147, 337762, 1154, 339442), (40, 941, 309195, 947, 309195), (40, 753, 277267, 759, 277267), (39, 584, 241448, 590, 241448), (35, 441, 206245, 446, 206245), (35, 331, 171550, 336, 171550), (31, 240, 137625, 245, 139810), (37, 175, 103765, 180, 105585), (37, 117, 72817, 121, 74638), (48, 76, 46014, 80, 47409), (54, 43, 24730, 46, 25967), (94, 22, 10570, 25, 10570), (201, 7, 2293, 10, 2621), (612, 1, 214, 2, 107)] = true := by
  decide +kernel

private theorem C8_38_1_25 : Cl 8 38 50 1 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 25 i) _ _ c8_38_1_25_0) (by decide +kernel)

private def c8_38_1_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 1 35) 1496 0 [(48, 2124, 443413, 2131, 443413), (43, 1800, 413500, 1807, 413500), (44, 1529, 385595, 1536, 385595), (33, 1272, 358400, 1278, 358400), (35, 1091, 333462, 1098, 335390), (35, 913, 306477, 920, 308404), (33, 750, 278528, 756, 280576), (39, 609, 248346, 615, 248346), (30, 463, 216946, 468, 216946), (31, 363, 183500, 369, 185685), (27, 277, 153757, 282, 156278), (29, 213, 126390, 218, 128731), (37, 157, 94663, 162, 96483), (42, 103, 62339, 108, 65536), (41, 63, 39321, 67, 40960), (61, 38, 21845, 42, 22937), (116, 18, 7978, 21, 7978), (381, 4, 1034, 7, 1034), (391, 0, 168, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_1_35 : Cl 8 38 50 1 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 35 i) _ _ c8_38_1_35_0) (by decide +kernel)

private def c8_38_1_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 1 45) 1489 0 [(47, 2114, 443080, 2121, 443080), (45, 1797, 414068, 1804, 414068), (46, 1513, 383021, 1520, 383021), (34, 1246, 355483, 1252, 355483), (43, 1061, 326119, 1068, 327680), (40, 847, 294071, 854, 295752), (39, 668, 262144, 674, 262144), (36, 512, 224694, 519, 228439), (31, 388, 192238, 394, 194423), (31, 297, 161655, 303, 163840), (35, 221, 127216, 226, 129144), (38, 153, 92104, 158, 93875), (36, 99, 61791, 104, 65536), (41, 65, 40960, 69, 42598), (64, 39, 21845, 43, 22885), (114, 18, 8119, 21, 8119), (381, 4, 1034, 7, 1034), (388, 0, 169, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_1_45 : Cl 8 38 50 1 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 45 i) _ _ c8_38_1_45_0) (by decide +kernel)

private def c8_38_2_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 2 5) 1361 0 [(39, 2137, 446679, 2143, 446679), (36, 1872, 423175, 1878, 423175), (39, 1639, 396665, 1646, 398389), (33, 1404, 374784, 1410, 374784), (36, 1216, 350149, 1222, 350149), (38, 1024, 322366, 1030, 322366), (38, 837, 292255, 843, 292255), (38, 668, 260372, 674, 262144), (36, 517, 226567, 523, 228439), (35, 392, 190825, 398, 192752), (30, 291, 158190, 296, 160450), (32, 218, 126843, 223, 128957), (34, 156, 95325, 161, 97311), (46, 106, 64079, 111, 65536), (48, 62, 37648, 66, 39042), (63, 35, 19026, 38, 20083), (126, 16, 6815, 19, 6815), (473, 3, 694, 6, 694), (141, 0, 468, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_2_5 : Cl 8 38 50 2 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 5 i) _ _ c8_38_2_5_0) (by decide +kernel)

private def c8_38_2_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 2 15) 1343 0 [(41, 2110, 445644, 2117, 445644), (39, 1832, 419085, 1839, 420810), (44, 1582, 391691, 1589, 391691), (38, 1320, 363104, 1327, 364876), (40, 1109, 336082, 1116, 336082), (40, 905, 305834, 911, 304154), (33, 720, 274432, 726, 276480), (40, 581, 241979, 587, 241979), (33, 434, 206848, 440, 208896), (32, 330, 173353, 336, 175467), (28, 246, 140781, 251, 143208), (36, 185, 110474, 190, 112347), (33, 125, 77824, 129, 79872), (40, 85, 53773, 89, 55453), (55, 52, 30340, 56, 31554), (70, 27, 14246, 30, 15196), (174, 11, 4167, 14, 4167), (527, 1, 373, 3, 249)] = true := by
  decide +kernel

private theorem C8_38_2_15 : Cl 8 38 50 2 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 15 i) _ _ c8_38_2_15_0) (by decide +kernel)

private def c8_38_2_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 2 25) 1355 0 [(47, 2125, 443080, 2132, 443080), (41, 1808, 414515, 1815, 416153), (37, 1549, 389575, 1555, 389575), (34, 1330, 365412, 1336, 365412), (33, 1141, 342016, 1147, 342016), (42, 968, 311695, 975, 313294), (33, 769, 282624, 775, 284672), (39, 626, 251796, 632, 251796), (29, 477, 220013, 483, 222354), (33, 379, 188416, 385, 190464), (30, 285, 155930, 290, 158190), (32, 213, 124729, 218, 126843), (32, 153, 95132, 157, 95132), (47, 106, 64111, 110, 64111), (44, 61, 38102, 65, 39626), (64, 36, 19764, 39, 20805), (138, 16, 6697, 19, 6697), (600, 2, 547, 5, 437)] = true := by
  decide +kernel

private theorem C8_38_2_25 : Cl 8 38 50 2 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 25 i) _ _ c8_38_2_25_0) (by decide +kernel)

private def c8_38_2_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 2 35) 1366 0 [(37, 2140, 446008, 2147, 447829), (38, 1889, 423327, 1895, 423327), (39, 1643, 396665, 1650, 398389), (35, 1407, 372013, 1414, 373940), (42, 1208, 345262, 1215, 346861), (42, 987, 314892, 993, 314892), (35, 786, 283346, 792, 285274), (38, 634, 253287, 640, 253287), (36, 488, 219077, 493, 219077), (36, 368, 183500, 373, 183500), (33, 268, 147456, 273, 149504), (40, 193, 110907, 198, 112587), (42, 126, 76725, 130, 76725), (52, 77, 44975, 81, 46260), (56, 42, 23831, 45, 25022), (103, 21, 9637, 24, 9637), (210, 6, 1881, 9, 2194), (452, 1, 290, 2, 145)] = true := by
  decide +kernel

private theorem C8_38_2_35 : Cl 8 38 50 2 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 35 i) _ _ c8_38_2_35_0) (by decide +kernel)

private def c8_38_2_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 2 45) 1349 0 [(47, 2114, 443080, 2121, 443080), (44, 1797, 414553, 1804, 414553), (47, 1519, 383243, 1526, 383243), (34, 1246, 355483, 1252, 355483), (43, 1061, 326119, 1068, 327680), (40, 847, 294071, 854, 295752), (39, 667, 260419, 674, 262144), (32, 513, 228318, 519, 230433), (35, 401, 194680, 407, 196608), (31, 297, 161655, 303, 163840), (31, 221, 128887, 226, 131072), (37, 160, 96483, 165, 98304), (45, 105, 64046, 110, 65536), (52, 62, 37265, 66, 38550), (71, 33, 17788, 36, 17788), (110, 14, 6012, 17, 6613), (473, 3, 694, 6, 694), (138, 0, 478, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_2_45 : Cl 8 38 50 2 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 45 i) _ _ c8_38_2_45_0) (by decide +kernel)

private def c8_38_3_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 3 5) 1268 0 [(39, 2112, 446679, 2119, 446679), (44, 1846, 419125, 1853, 419125), (41, 1565, 391577, 1572, 391577), (38, 1321, 363104, 1328, 364876), (40, 1110, 336082, 1117, 336082), (42, 906, 305301, 912, 303703), (30, 712, 273443, 718, 275703), (38, 586, 244431, 592, 244431), (29, 446, 212992, 451, 212992), (31, 351, 181316, 357, 183500), (30, 266, 149150, 271, 151410), (31, 197, 117964, 202, 120149), (34, 141, 87381, 146, 89367), (39, 96, 60362, 100, 62086), (41, 61, 39321, 64, 39321), (56, 37, 21448, 40, 22639), (123, 18, 8057, 21, 8057), (482, 3, 681, 6, 681), (60, 0, 1110, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_3_5 : Cl 8 38 50 3 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 5 i) _ _ c8_38_3_5_0) (by decide +kernel)

private def c8_38_3_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 3 15) 1284 0 [(45, 2135, 445346, 2142, 445346), (37, 1831, 418702, 1837, 418702), (39, 1595, 393216, 1601, 393216), (38, 1361, 366647, 1368, 368418), (41, 1148, 337510, 1155, 339148), (35, 937, 310332, 943, 310332), (34, 772, 282003, 778, 283989), (41, 625, 250675, 631, 250675), (37, 469, 212992, 475, 214812), (36, 349, 177883, 354, 177883), (33, 252, 141312, 257, 143360), (31, 181, 109226, 186, 111411), (34, 130, 81423, 134, 83409), (48, 87, 51592, 91, 52986), (51, 49, 28835, 53, 30146), (70, 27, 14246, 30, 15196), (177, 11, 4096, 14, 4096), (457, 1, 431, 3, 287)] = true := by
  decide +kernel

private theorem C8_38_3_15 : Cl 8 38 50 3 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 15 i) _ _ c8_38_3_15_0) (by decide +kernel)

private def c8_38_3_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 3 25) 1273 0 [(43, 2117, 444708, 2124, 444708), (38, 1826, 418013, 1833, 419784), (44, 1583, 391691, 1590, 391691), (42, 1321, 361247, 1328, 362845), (39, 1089, 331129, 1096, 332853), (39, 892, 301810, 899, 303535), (33, 713, 272384, 719, 274432), (40, 575, 240298, 581, 240298), (33, 429, 204800, 435, 206848), (35, 326, 169622, 332, 171550), (28, 236, 135926, 241, 138353), (35, 177, 106014, 182, 107941), (32, 121, 76106, 125, 78220), (40, 83, 52092, 87, 53773), (56, 51, 29789, 55, 30980), (80, 26, 13273, 29, 14102), (213, 9, 3091, 12, 3091), (403, 1, 326, 2, 163)] = true := by
  decide +kernel

private theorem C8_38_3_25 : Cl 8 38 50 3 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 25 i) _ _ c8_38_3_25_0) (by decide +kernel)

private def c8_38_3_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 3 35) 1289 0 [(40, 2140, 445308, 2147, 446989), (38, 1868, 419784, 1875, 421555), (47, 1624, 391791, 1631, 393216), (40, 1343, 362968, 1350, 364649), (36, 1122, 335169, 1128, 337042), (42, 937, 306900, 943, 306900), (37, 741, 274887, 747, 274887), (29, 587, 248100, 592, 248100), (36, 477, 215332, 483, 217205), (31, 359, 183500, 364, 183500), (33, 273, 149504, 278, 151552), (38, 197, 113359, 202, 115130), (34, 132, 81423, 136, 83409), (39, 89, 55188, 93, 56912), (58, 56, 32193, 60, 33342), (88, 28, 14312, 31, 14312), (215, 9, 3062, 12, 3062), (408, 1, 322, 2, 161)] = true := by
  decide +kernel

private theorem C8_38_3_35 : Cl 8 38 50 3 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 35 i) _ _ c8_38_3_35_0) (by decide +kernel)

private def c8_38_3_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 3 45) 1278 0 [(44, 2123, 445035, 2130, 445035), (40, 1825, 416741, 1832, 418422), (45, 1570, 388747, 1577, 388747), (42, 1304, 359648, 1310, 358050), (33, 1074, 331776, 1081, 333824), (39, 907, 303535, 914, 305259), (33, 727, 274432, 733, 276480), (37, 588, 243939, 594, 243939), (35, 451, 210100, 456, 210100), (36, 339, 174138, 344, 174138), (36, 244, 138561, 249, 138561), (38, 169, 100960, 173, 100960), (42, 111, 68732, 115, 68732), (48, 67, 40437, 71, 41831), (60, 38, 21104, 41, 22215), (115, 18, 8048, 21, 8048), (369, 4, 1068, 7, 1068), (186, 0, 354, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_3_45 : Cl 8 38 50 3 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 45 i) _ _ c8_38_3_45_0) (by decide +kernel)

private def c8_38_4_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 4 5) 1238 0 [(40, 2144, 445308, 2151, 446989), (35, 1873, 422128, 1879, 422128), (35, 1647, 398998, 1654, 400926), (37, 1434, 375011, 1441, 376832), (38, 1223, 348934, 1229, 348934), (36, 1021, 322062, 1027, 322062), (39, 844, 293187, 850, 293187), (40, 670, 260463, 676, 260463), (37, 512, 225735, 517, 223914), (33, 385, 190464, 391, 192512), (35, 290, 156129, 295, 156129), (31, 207, 122333, 212, 124518), (33, 150, 92160, 154, 94208), (46, 103, 62623, 107, 62623), (56, 60, 34555, 64, 35746), (73, 31, 16384, 34, 16384), (176, 12, 4493, 15, 4493), (418, 1, 471, 3, 314)] = true := by
  decide +kernel

private theorem C8_38_4_5 : Cl 8 38 50 4 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 5 i) _ _ c8_38_4_5_0) (by decide +kernel)

private def c8_38_4_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 4 15) 1216 0 [(44, 2110, 445035, 2117, 445035), (39, 1812, 417360, 1819, 417360), (38, 1564, 391444, 1571, 393216), (44, 1337, 364258, 1344, 364258), (34, 1094, 335623, 1100, 335623), (42, 919, 305301, 926, 306900), (35, 723, 273709, 730, 275636), (37, 577, 242119, 583, 242119), (33, 441, 208896, 447, 210944), (33, 336, 176128, 341, 176128), (37, 248, 140174, 253, 140174), (38, 170, 102732, 174, 100960), (53, 111, 65536, 115, 65536), (58, 59, 34492, 63, 35642), (79, 29, 15123, 32, 15123), (135, 11, 4401, 14, 4890), (437, 2, 601, 4, 450)] = true := by
  decide +kernel

private theorem C8_38_4_15 : Cl 8 38 50 4 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 15 i) _ _ c8_38_4_15_0) (by decide +kernel)

private def c8_38_4_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 4 25) 1222 0 [(43, 2117, 444708, 2124, 444708), (38, 1826, 418013, 1833, 419784), (44, 1583, 391691, 1590, 391691), (42, 1321, 361247, 1328, 362845), (40, 1089, 331040, 1096, 332721), (40, 887, 300793, 894, 302473), (34, 704, 270087, 710, 270087), (32, 564, 241003, 570, 243117), (30, 447, 212427, 452, 212427), (31, 349, 179131, 355, 181316), (30, 265, 149150, 270, 151410), (34, 196, 115184, 201, 117170), (33, 137, 86016, 141, 88064), (38, 93, 58451, 97, 60222), (46, 59, 36408, 63, 37865), (68, 34, 18584, 37, 18584), (154, 14, 5568, 17, 5568), (445, 2, 590, 4, 442)] = true := by
  decide +kernel

private theorem C8_38_4_25 : Cl 8 38 50 4 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 25 i) _ _ c8_38_4_25_0) (by decide +kernel)

private def c8_38_4_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 4 35) 1227 0 [(46, 2124, 444188, 2131, 444188), (44, 1813, 414553, 1820, 414553), (36, 1536, 389471, 1542, 389471), (34, 1322, 363426, 1329, 365412), (36, 1134, 338914, 1140, 338914), (40, 947, 309195, 954, 310875), (33, 759, 280576, 765, 282624), (39, 617, 250071, 623, 250071), (30, 470, 219206, 475, 219206), (38, 369, 182438, 375, 184209), (30, 264, 146891, 269, 149150), (30, 196, 117512, 201, 119772), (31, 143, 89565, 147, 91750), (46, 100, 61166, 104, 61166), (56, 58, 34555, 61, 33363), (86, 29, 14649, 32, 14649), (196, 10, 3696, 13, 3696), (376, 1, 349, 2, 174)] = true := by
  decide +kernel

private theorem C8_38_4_35 : Cl 8 38 50 4 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 35 i) _ _ c8_38_4_35_0) (by decide +kernel)

private def c8_38_4_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 4 45) 1232 0 [(34, 2132, 448822, 2138, 448822), (44, 1899, 423697, 1906, 423697), (46, 1615, 391759, 1622, 393216), (40, 1340, 362968, 1347, 364649), (34, 1119, 335623, 1125, 337609), (38, 944, 309967, 950, 309967), (31, 765, 281804, 771, 283989), (38, 631, 253287, 637, 253287), (36, 485, 219077, 490, 217205), (29, 366, 187245, 371, 187245), (36, 283, 153541, 288, 153541), (33, 199, 116736, 204, 118784), (31, 140, 87381, 145, 89565), (45, 99, 61067, 103, 61067), (56, 58, 34555, 61, 33363), (87, 29, 14478, 32, 14478), (193, 10, 3754, 13, 3754), (381, 1, 344, 2, 172)] = true := by
  decide +kernel

private theorem C8_38_4_45 : Cl 8 38 50 4 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 45 i) _ _ c8_38_4_45_0) (by decide +kernel)

private def c8_38_6_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 6 5) 1158 0 [(46, 2128, 444188, 2135, 444188), (39, 1817, 415636, 1824, 417360), (39, 1570, 391491, 1576, 391491), (34, 1338, 367398, 1344, 367398), (35, 1148, 341172, 1154, 341172), (42, 965, 311695, 972, 313294), (31, 766, 281804, 772, 283989), (31, 632, 257774, 638, 257774), (34, 511, 226397, 517, 228383), (37, 393, 191146, 399, 192967), (32, 286, 156440, 291, 158554), (31, 209, 122333, 214, 124518), (32, 152, 95132, 156, 95132), (45, 105, 64046, 109, 64046), (54, 62, 37095, 65, 35859), (63, 32, 17969, 35, 17969), (108, 15, 6737, 18, 7349), (425, 3, 927, 6, 772)] = true := by
  decide +kernel

private theorem C8_38_6_5 : Cl 8 38 50 6 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 5 i) _ _ c8_38_6_5_0) (by decide +kernel)

private def c8_38_6_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 6 15) 1153 0 [(45, 2118, 443857, 2125, 443857), (38, 1814, 416242, 1821, 418013), (45, 1572, 390237, 1579, 390237), (44, 1305, 359685, 1312, 359685), (45, 1064, 326190, 1071, 327680), (40, 840, 292391, 847, 294071), (37, 662, 260323, 668, 262144), (36, 515, 228439, 521, 228439), (36, 390, 190990, 396, 192863), (30, 286, 158190, 291, 158190), (31, 213, 124518, 218, 126702), (38, 154, 93875, 159, 95647), (46, 100, 61166, 104, 61166), (58, 58, 34492, 61, 33342), (63, 29, 15855, 32, 16912), (147, 13, 5386, 16, 5386), (374, 2, 702, 4, 527)] = true := by
  decide +kernel

private theorem C8_38_6_15 : Cl 8 38 50 6 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 15 i) _ _ c8_38_6_15_0) (by decide +kernel)

private def c8_38_6_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 6 25) 1148 0 [(35, 2109, 447186, 2116, 447186), (44, 1870, 422173, 1877, 422173), (47, 1587, 391791, 1594, 391791), (43, 1307, 360448, 1314, 360448), (35, 1071, 331535, 1078, 333462), (33, 894, 305152, 901, 307200), (39, 740, 275941, 747, 277665), (32, 577, 245231, 583, 245231), (36, 457, 211587, 463, 213460), (36, 341, 176010, 347, 177883), (34, 245, 139015, 250, 139015), (34, 173, 105254, 178, 107240), (37, 119, 74638, 123, 74638), (35, 78, 52043, 81, 52043), (49, 51, 31402, 54, 31402), (70, 28, 15196, 31, 16146), (174, 11, 4167, 14, 4167), (335, 1, 588, 3, 392)] = true := by
  decide +kernel

private theorem C8_38_6_25 : Cl 8 38 50 6 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 25 i) _ _ c8_38_6_25_0) (by decide +kernel)

private def c8_38_6_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 6 35) 1168 0 [(34, 2141, 448822, 2147, 448822), (37, 1909, 425984, 1915, 425984), (34, 1669, 401159, 1675, 403145), (38, 1460, 377274, 1467, 379046), (35, 1242, 352737, 1248, 352737), (39, 1054, 325955, 1060, 325955), (41, 860, 294912, 866, 294912), (40, 676, 262144, 682, 262144), (36, 517, 226567, 523, 228439), (31, 393, 194423, 398, 194423), (31, 301, 161655, 307, 163840), (33, 225, 129024, 230, 131072), (33, 161, 98304, 165, 100352), (52, 110, 64250, 115, 65536), (58, 60, 34492, 64, 35642), (63, 30, 16912, 33, 16912), (110, 14, 6012, 17, 6613), (423, 3, 931, 6, 776)] = true := by
  decide +kernel

private theorem C8_38_6_35 : Cl 8 38 50 6 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 35 i) _ _ c8_38_6_35_0) (by decide +kernel)

private def c8_38_6_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 6 45) 1163 0 [(40, 2131, 445308, 2137, 445308), (35, 1860, 422128, 1866, 422128), (38, 1634, 396758, 1641, 398529), (33, 1405, 374784, 1411, 374784), (42, 1216, 346861, 1223, 348459), (41, 994, 317849, 1000, 316211), (39, 796, 284564, 802, 284564), (38, 627, 253287, 633, 253287), (31, 482, 220637, 487, 220637), (30, 378, 189828, 383, 189828), (36, 291, 157286, 296, 157286), (31, 205, 120149, 210, 122333), (32, 149, 93018, 153, 93018), (46, 103, 62623, 107, 62623), (56, 60, 35746, 63, 34555), (83, 30, 15185, 33, 15185), (168, 11, 4316, 14, 4316), (344, 1, 573, 3, 382)] = true := by
  decide +kernel

private theorem C8_38_6_45 : Cl 8 38 50 6 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 45 i) _ _ c8_38_6_45_0) (by decide +kernel)

private def c8_38_7_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 7 5) 1143 0 [(37, 2145, 447829, 2151, 447829), (36, 1893, 425047, 1899, 425047), (39, 1659, 398389, 1666, 400114), (35, 1422, 373940, 1429, 375868), (36, 1223, 350149, 1229, 350149), (35, 1031, 323824, 1037, 323824), (41, 858, 294912, 864, 294912), (42, 674, 260545, 680, 260545), (30, 509, 228246, 514, 228246), (36, 404, 194735, 410, 196608), (30, 298, 160450, 303, 162710), (36, 224, 127327, 229, 129199), (32, 155, 95132, 159, 97246), (47, 107, 64111, 112, 65536), (48, 62, 37648, 66, 39042), (59, 35, 19208, 38, 20338), (111, 17, 7745, 20, 7745), (288, 4, 1141, 7, 1370), (125, 0, 528, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_7_5 : Cl 8 38 50 7 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 5 i) _ _ c8_38_7_5_0) (by decide +kernel)

private def c8_38_7_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 7 15) 1128 0 [(48, 2118, 443413, 2125, 443413), (43, 1794, 413500, 1801, 413500), (44, 1523, 385595, 1530, 385595), (36, 1266, 357639, 1272, 357639), (46, 1069, 326223, 1076, 327680), (40, 840, 292391, 847, 294071), (38, 662, 260372, 668, 260372), (36, 511, 226567, 517, 226567), (32, 387, 192379, 393, 194493), (30, 294, 160450, 299, 162710), (31, 220, 128887, 225, 131072), (35, 160, 98304, 164, 98304), (49, 107, 64170, 112, 65536), (41, 61, 39321, 64, 39321), (56, 37, 21448, 40, 22639), (123, 18, 8057, 21, 8057), (400, 3, 985, 6, 821)] = true := by
  decide +kernel

private theorem C8_38_7_15 : Cl 8 38 50 7 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 15 i) _ _ c8_38_7_15_0) (by decide +kernel)

private def c8_38_7_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 7 25) 1138 0 [(39, 2133, 444954, 2140, 446679), (37, 1869, 422343, 1875, 422343), (35, 1630, 397071, 1637, 398998), (35, 1418, 373940, 1425, 375868), (42, 1218, 346861, 1225, 348459), (41, 996, 317849, 1002, 316211), (40, 798, 285669, 804, 285669), (40, 624, 250381, 630, 250381), (30, 473, 219206, 478, 219206), (35, 372, 185042, 378, 186970), (31, 274, 150732, 279, 152917), (30, 202, 119772, 207, 122032), (31, 147, 91750, 152, 93934), (45, 104, 64046, 108, 64046), (55, 61, 36408, 64, 35195), (79, 31, 15963, 34, 15963), (132, 12, 5002, 15, 5503), (361, 2, 728, 4, 546)] = true := by
  decide +kernel

private theorem C8_38_7_25 : Cl 8 38 50 7 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 25 i) _ _ c8_38_7_25_0) (by decide +kernel)

private def c8_38_7_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 7 35) 1123 0 [(43, 2107, 444708, 2114, 444708), (38, 1816, 418013, 1823, 418013), (49, 1573, 389120, 1580, 389120), (42, 1283, 358050, 1290, 358050), (42, 1054, 326081, 1061, 327680), (40, 845, 294071, 852, 295752), (40, 665, 260463, 672, 262144), (36, 507, 226567, 513, 226567), (30, 383, 192088, 389, 194348), (31, 295, 161655, 301, 163840), (34, 219, 127100, 224, 129086), (37, 153, 92842, 158, 94663), (38, 101, 63764, 105, 65536), (50, 64, 38786, 68, 40124), (64, 35, 19764, 38, 19764), (137, 15, 6264, 18, 6264), (372, 3, 883, 5, 706)] = true := by
  decide +kernel

private theorem C8_38_7_35 : Cl 8 38 50 7 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 35 i) _ _ c8_38_7_35_0) (by decide +kernel)

private def c8_38_7_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 7 45) 1132 0 [(47, 2122, 443080, 2129, 443080), (45, 1805, 414068, 1812, 414068), (35, 1522, 387433, 1528, 387433), (38, 1315, 361333, 1322, 363104), (40, 1105, 332721, 1112, 334401), (40, 902, 302473, 909, 304154), (32, 718, 272714, 724, 274828), (39, 584, 243173, 590, 243173), (36, 440, 205970, 446, 207842), (32, 327, 171239, 333, 173353), (31, 243, 137625, 249, 141994), (36, 178, 106730, 183, 108602), (41, 120, 73728, 124, 73728), (50, 74, 44136, 78, 45473), (57, 40, 23405, 44, 24576), (112, 20, 9446, 23, 9446), (378, 4, 1043, 7, 1043), (43, 0, 1560, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_7_45 : Cl 8 38 50 7 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 45 i) _ _ c8_38_7_45_0) (by decide +kernel)

private def c8_38_8_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 8 5) 1121 0 [(35, 2144, 447186, 2151, 449114), (38, 1906, 425098, 1912, 425098), (39, 1659, 398389, 1666, 400114), (35, 1422, 373940, 1429, 375868), (36, 1223, 350149, 1229, 350149), (35, 1031, 323824, 1037, 323824), (41, 858, 294912, 864, 294912), (42, 674, 260545, 680, 260545), (33, 508, 225280, 514, 227328), (36, 394, 190990, 400, 192863), (31, 290, 157286, 295, 159470), (32, 215, 124729, 220, 126843), (34, 155, 95325, 159, 95325), (44, 105, 64011, 109, 64011), (51, 63, 38010, 66, 38010), (62, 34, 19338, 37, 19338), (101, 16, 7208, 19, 7864), (354, 4, 1113, 7, 1113), (42, 0, 1598, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_8_5 : Cl 8 38 50 8 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 5 i) _ _ c8_38_8_5_0) (by decide +kernel)

private def c8_38_8_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 8 15) 1112 0 [(43, 2127, 446268, 2134, 446268), (46, 1835, 416517, 1842, 416517), (36, 1544, 389471, 1550, 389471), (31, 1331, 367001, 1337, 367001), (34, 1158, 343567, 1164, 343567), (41, 979, 314572, 986, 316211), (34, 782, 283989, 789, 285975), (38, 635, 255059, 641, 255059), (29, 489, 224694, 494, 224694), (35, 389, 190825, 395, 192752), (31, 288, 157286, 293, 159470), (31, 213, 124518, 218, 126702), (31, 154, 96119, 159, 98304), (50, 108, 64198, 113, 65536), (53, 60, 35288, 64, 36548), (64, 32, 17684, 35, 18724), (148, 14, 5795, 17, 5795), (337, 2, 780, 4, 585)] = true := by
  decide +kernel

private theorem C8_38_8_15 : Cl 8 38 50 8 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 15 i) _ _ c8_38_8_15_0) (by decide +kernel)

private def c8_38_8_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 8 25) 1102 0 [(35, 2109, 447186, 2116, 449114), (44, 1870, 422173, 1877, 422173), (47, 1587, 391791, 1594, 391791), (43, 1307, 360448, 1314, 360448), (36, 1071, 331424, 1078, 333297), (36, 889, 303338, 896, 305210), (35, 722, 273709, 729, 275636), (33, 576, 243712, 582, 243712), (30, 454, 212427, 460, 214686), (36, 356, 181628, 361, 179755), (37, 257, 143815, 262, 143815), (38, 176, 104503, 181, 106274), (40, 116, 72257, 120, 72257), (42, 73, 46354, 76, 46354), (55, 43, 25486, 47, 26699), (86, 22, 10794, 25, 11565), (252, 7, 2349, 10, 2349), (177, 0, 372, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_8_25 : Cl 8 38 50 8 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 25 i) _ _ c8_38_8_25_0) (by decide +kernel)

private def c8_38_8_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 8 35) 1116 0 [(37, 2133, 447829, 2139, 447829), (35, 1881, 424056, 1887, 424056), (41, 1654, 398131, 1661, 399769), (35, 1406, 373940, 1412, 373940), (41, 1206, 345702, 1213, 347340), (39, 989, 315607, 996, 317332), (35, 802, 287201, 808, 289129), (38, 648, 256830, 654, 256830), (28, 501, 228162, 506, 228162), (36, 403, 194735, 409, 196608), (30, 297, 160450, 302, 162710), (36, 223, 127327, 228, 129199), (32, 154, 95132, 158, 97246), (49, 107, 64170, 111, 64170), (52, 60, 35980, 64, 37265), (62, 32, 18264, 35, 18264), (110, 15, 6613, 18, 7214), (380, 3, 1037, 6, 864)] = true := by
  decide +kernel

private theorem C8_38_8_35 : Cl 8 38 50 8 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 35 i) _ _ c8_38_8_35_0) (by decide +kernel)

private def c8_38_8_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 8 45) 1106 0 [(45, 2114, 443857, 2121, 443857), (39, 1810, 415636, 1817, 417360), (46, 1562, 388846, 1569, 388846), (37, 1291, 360448, 1297, 360448), (40, 1087, 331040, 1094, 332721), (40, 885, 300793, 892, 302473), (31, 702, 273066, 708, 270882), (32, 574, 243117, 580, 245231), (28, 456, 216026, 461, 216026), (37, 363, 182044, 369, 183864), (36, 261, 146051, 266, 146051), (40, 181, 105865, 186, 107546), (40, 117, 72257, 121, 72257), (39, 73, 46565, 77, 48289), (66, 45, 25206, 49, 26214), (95, 20, 9760, 23, 9760), (229, 6, 2012, 9, 2299), (186, 0, 354, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_8_45 : Cl 8 38 50 8 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 45 i) _ _ c8_38_8_45_0) (by decide +kernel)

private def c8_38_9_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 9 5) 1093 0 [(44, 2128, 445035, 2135, 445035), (39, 1830, 417360, 1837, 419085), (42, 1582, 391617, 1588, 391617), (35, 1331, 364303, 1338, 366230), (34, 1137, 339595, 1143, 339595), (35, 960, 314187, 967, 316114), (34, 793, 285975, 799, 287961), (38, 644, 256830, 650, 256830), (30, 497, 225986, 502, 225986), (34, 393, 192636, 399, 194622), (30, 294, 160450, 299, 162710), (33, 220, 126976, 225, 129024), (37, 156, 94663, 161, 96483), (44, 103, 64011, 107, 64011), (46, 61, 37865, 65, 39321), (62, 35, 19338, 38, 20412), (131, 16, 7057, 19, 7057), (345, 3, 952, 5, 762)] = true := by
  decide +kernel

private theorem C8_38_9_5 : Cl 8 38 50 9 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 5 i) _ _ c8_38_9_5_0) (by decide +kernel)

private def c8_38_9_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 9 15) 1098 0 [(35, 2136, 449114, 2142, 449114), (38, 1897, 425098, 1903, 425098), (37, 1650, 398677, 1657, 400497), (36, 1425, 374491, 1432, 376363), (42, 1219, 346861, 1226, 348459), (39, 997, 319056, 1003, 317332), (40, 808, 287350, 814, 287350), (39, 633, 253520, 639, 253520), (30, 484, 221466, 489, 221466), (35, 382, 188897, 388, 190825), (36, 282, 153541, 287, 153541), (33, 198, 116736, 203, 118784), (32, 140, 86676, 144, 88790), (42, 97, 60740, 101, 60740), (57, 59, 35108, 62, 33938), (86, 29, 14649, 32, 14649), (173, 10, 3810, 13, 3810), (268, 1, 736, 3, 490)] = true := by
  decide +kernel

private theorem C8_38_9_15 : Cl 8 38 50 9 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 15 i) _ _ c8_38_9_15_0) (by decide +kernel)

private def c8_38_9_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 9 25) 1102 0 [(37, 2141, 446008, 2148, 447829), (38, 1890, 423327, 1896, 423327), (40, 1644, 396576, 1651, 398257), (36, 1403, 372618, 1409, 372618), (40, 1198, 344484, 1205, 346164), (40, 988, 315917, 994, 315917), (34, 796, 285975, 802, 287961), (40, 647, 255422, 653, 255422), (33, 492, 221184, 498, 223232), (34, 380, 186678, 386, 188664), (35, 283, 152274, 288, 152274), (36, 202, 117964, 206, 117964), (31, 138, 85196, 142, 87381), (35, 97, 61680, 101, 63608), (48, 64, 39042, 68, 40437), (64, 36, 19764, 39, 20805), (136, 16, 6796, 19, 6796), (345, 3, 952, 5, 762)] = true := by
  decide +kernel

private theorem C8_38_9_25 : Cl 8 38 50 9 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 25 i) _ _ c8_38_9_25_0) (by decide +kernel)

private def c8_38_9_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 9 35) 1083 0 [(41, 2107, 445644, 2114, 445644), (40, 1829, 418422, 1836, 418422), (46, 1573, 390303, 1580, 390303), (44, 1300, 359685, 1307, 359685), (43, 1060, 327680, 1066, 327680), (36, 845, 295848, 852, 297720), (40, 682, 263824, 689, 265504), (35, 522, 229376, 528, 231303), (36, 399, 194735, 405, 196608), (27, 293, 161319, 298, 163840), (39, 226, 129347, 231, 129347), (38, 150, 92104, 154, 92104), (43, 97, 60854, 101, 60854), (58, 58, 34492, 61, 33342), (88, 28, 14312, 31, 14312), (200, 9, 3293, 12, 3293), (229, 1, 574, 2, 287)] = true := by
  decide +kernel

private theorem C8_38_9_35 : Cl 8 38 50 9 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 35 i) _ _ c8_38_9_35_0) (by decide +kernel)

private def c8_38_9_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 9 45) 1088 0 [(48, 2114, 443413, 2121, 443413), (45, 1790, 412578, 1797, 412578), (45, 1507, 382789, 1514, 382789), (40, 1245, 352886, 1252, 352886), (41, 1030, 324403, 1036, 322764), (39, 828, 291462, 834, 291462), (37, 655, 260323, 661, 260323), (34, 509, 226397, 515, 228383), (36, 391, 190990, 397, 192863), (27, 287, 158798, 292, 161319), (32, 221, 128957, 226, 131072), (35, 158, 96376, 163, 98304), (47, 106, 64111, 111, 65536), (54, 61, 37095, 64, 35859), (59, 32, 18078, 35, 19208), (133, 15, 6454, 18, 6454), (336, 3, 978, 5, 782)] = true := by
  decide +kernel

private theorem C8_38_9_45 : Cl 8 38 50 9 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 45 i) _ _ c8_38_9_45_0) (by decide +kernel)

private def c8_38_11_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 11 5) 1071 0 [(35, 2145, 449114, 2151, 449114), (38, 1906, 425098, 1912, 425098), (40, 1659, 398257, 1666, 399937), (42, 1416, 370837, 1423, 372436), (38, 1179, 343621, 1185, 343621), (36, 979, 314572, 986, 316445), (42, 806, 284522, 812, 284522), (31, 624, 253405, 630, 255590), (36, 504, 222822, 510, 224694), (36, 382, 189118, 387, 187245), (37, 279, 151096, 284, 151096), (33, 194, 114688, 199, 116736), (36, 137, 84260, 141, 84260), (40, 90, 55453, 94, 57133), (52, 56, 33410, 60, 34695), (63, 30, 16912, 33, 16912), (117, 14, 6214, 17, 6779), (319, 3, 1030, 5, 824)] = true := by
  decide +kernel

private theorem C8_38_11_5 : Cl 8 38 50 11 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 5 i) _ _ c8_38_11_5_0) (by decide +kernel)

private def c8_38_11_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 11 15) 1067 0 [(41, 2135, 445644, 2141, 445644), (36, 1857, 421302, 1863, 421302), (34, 1625, 397187, 1632, 399173), (35, 1420, 375868, 1426, 375868), (41, 1219, 347340, 1226, 348979), (39, 1001, 317332, 1008, 319056), (34, 813, 289947, 819, 289947), (40, 662, 258783, 668, 258783), (30, 506, 228246, 511, 228246), (35, 401, 194680, 407, 196608), (32, 298, 160668, 303, 162782), (32, 219, 126843, 224, 128957), (33, 157, 96256, 162, 98304), (50, 108, 64198, 113, 65536), (53, 60, 35288, 64, 36548), (68, 32, 17606, 35, 17606), (152, 13, 5208, 16, 5208), (282, 2, 932, 4, 699)] = true := by
  decide +kernel

private theorem C8_38_11_15 : Cl 8 38 50 11 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 15 i) _ _ c8_38_11_15_0) (by decide +kernel)

private def c8_38_11_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 11 25) 1062 0 [(46, 2125, 444188, 2132, 444188), (47, 1814, 414586, 1821, 414586), (40, 1518, 384813, 1524, 384813), (36, 1284, 359511, 1290, 359511), (37, 1086, 331320, 1093, 333141), (40, 899, 302473, 906, 304154), (35, 715, 271781, 721, 271781), (38, 570, 240889, 576, 240889), (33, 431, 204800, 437, 206848), (30, 329, 174009, 334, 174009), (35, 249, 140709, 254, 140709), (35, 175, 106014, 179, 106014), (43, 119, 73337, 123, 73337), (45, 71, 43194, 75, 44683), (54, 42, 24730, 45, 24730), (108, 21, 9799, 24, 9799), (297, 5, 1549, 8, 1549), (63, 0, 1057, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_11_25 : Cl 8 38 50 11 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 25 i) _ _ c8_38_11_25_0) (by decide +kernel)

private def c8_38_11_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 11 35) 1057 0 [(47, 2115, 443080, 2122, 443080), (44, 1798, 414553, 1805, 414553), (45, 1520, 384279, 1527, 384279), (34, 1258, 357469, 1264, 357469), (34, 1073, 331651, 1079, 331651), (42, 900, 302104, 907, 303703), (35, 707, 271781, 713, 271781), (32, 563, 241003, 569, 243117), (31, 446, 211899, 451, 211899), (31, 346, 179131, 351, 179131), (35, 261, 144564, 266, 144564), (32, 184, 112045, 189, 114159), (37, 129, 80099, 134, 81920), (41, 84, 52428, 88, 54067), (59, 51, 29378, 55, 30508), (77, 25, 12934, 28, 13797), (198, 9, 3326, 12, 3326), (203, 1, 648, 2, 324)] = true := by
  decide +kernel

private theorem C8_38_11_35 : Cl 8 38 50 11 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 35 i) _ _ c8_38_11_35_0) (by decide +kernel)

private def c8_38_11_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 11 45) 1052 0 [(40, 2106, 445308, 2113, 445308), (42, 1834, 418791, 1841, 418791), (42, 1566, 391617, 1573, 391617), (42, 1316, 362845, 1323, 362845), (39, 1084, 331129, 1091, 332853), (36, 887, 303338, 894, 305210), (42, 720, 270136, 727, 271734), (37, 547, 234837, 553, 234837), (29, 415, 203629, 421, 205970), (36, 325, 170393, 331, 172266), (41, 232, 131072, 237, 131072), (38, 151, 92104, 156, 93875), (45, 98, 61067, 102, 61067), (56, 57, 34555, 60, 33363), (66, 29, 16131, 32, 17140), (164, 12, 4824, 15, 4824), (257, 2, 768, 3, 512)] = true := by
  decide +kernel

private theorem C8_38_11_45 : Cl 8 38 50 11 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 45 i) _ _ c8_38_11_45_0) (by decide +kernel)

private def c8_38_12_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 12 5) 1040 0 [(46, 2111, 444188, 2118, 444188), (39, 1800, 415636, 1807, 417360), (44, 1552, 388643, 1559, 388643), (42, 1292, 359648, 1299, 359648), (45, 1062, 326190, 1069, 327680), (39, 838, 293187, 845, 294912), (38, 663, 260372, 670, 262144), (34, 513, 228383, 519, 230368), (35, 394, 192752, 400, 194680), (27, 292, 161319, 297, 163840), (39, 225, 129347, 230, 129347), (36, 149, 91750, 154, 93622), (43, 99, 62415, 103, 62415), (56, 59, 35746, 62, 34555), (69, 30, 16384, 33, 17347), (164, 12, 4824, 15, 4824), (244, 2, 809, 3, 539)] = true := by
  decide +kernel

private theorem C8_38_12_5 : Cl 8 38 50 12 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 5 i) _ _ c8_38_12_5_0) (by decide +kernel)

private def c8_38_12_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 12 15) 1049 0 [(50, 2126, 442702, 2133, 442702), (46, 1789, 412148, 1796, 412148), (40, 1500, 381453, 1507, 383133), (41, 1267, 353894, 1274, 355532), (40, 1045, 324319, 1052, 325999), (37, 848, 294912, 854, 296732), (43, 681, 262144, 687, 262144), (34, 510, 226397, 516, 228383), (36, 392, 190990, 398, 192863), (30, 288, 158190, 293, 160450), (30, 215, 126552, 220, 128812), (37, 157, 94663, 162, 96483), (42, 104, 63937, 108, 65536), (44, 63, 39626, 67, 41150), (64, 37, 20805, 40, 20805), (98, 17, 8107, 20, 8783), (335, 4, 1177, 7, 1177), (2, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_12_15 : Cl 8 38 50 12 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 15 i) _ _ c8_38_12_15_0) (by decide +kernel)

private def c8_38_12_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 12 25) 1058 0 [(40, 2141, 445308, 2148, 446989), (35, 1870, 422128, 1876, 422128), (41, 1644, 396492, 1651, 398131), (38, 1396, 370189, 1403, 371961), (38, 1182, 343621, 1188, 343621), (36, 983, 316445, 989, 316445), (38, 809, 286941, 815, 286941), (37, 643, 256682, 649, 256682), (30, 500, 225986, 505, 225986), (32, 397, 194493, 402, 194493), (36, 302, 161031, 307, 161031), (35, 214, 123361, 219, 125289), (31, 149, 91750, 153, 93934), (46, 105, 64079, 109, 64079), (55, 61, 36408, 64, 35195), (82, 31, 16181, 34, 16181), (170, 11, 4265, 14, 4265), (238, 1, 829, 3, 553)] = true := by
  decide +kernel

private theorem C8_38_12_25 : Cl 8 38 50 12 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 25 i) _ _ c8_38_12_25_0) (by decide +kernel)

private def c8_38_12_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 12 35) 1044 0 [(47, 2115, 443080, 2122, 443080), (44, 1798, 414553, 1805, 414553), (45, 1520, 384279, 1527, 384279), (34, 1258, 357469, 1264, 357469), (34, 1073, 331651, 1079, 331651), (42, 900, 302104, 907, 303703), (36, 707, 271506, 713, 271506), (31, 559, 240298, 565, 242483), (31, 446, 211899, 451, 211899), (34, 345, 176748, 351, 178734), (31, 253, 141994, 259, 146363), (31, 186, 113595, 191, 115780), (35, 133, 82883, 137, 84811), (35, 89, 57825, 92, 57825), (45, 59, 37236, 62, 37236), (58, 34, 19545, 37, 20695), (130, 16, 7112, 19, 7112), (301, 3, 1092, 5, 873)] = true := by
  decide +kernel

private theorem C8_38_12_35 : Cl 8 38 50 12 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 35 i) _ _ c8_38_12_35_0) (by decide +kernel)

private def c8_38_12_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 12 45) 1053 0 [(47, 2130, 443080, 2137, 443080), (44, 1813, 414553, 1819, 413029), (38, 1535, 386131, 1542, 387902), (44, 1311, 358161, 1318, 359685), (43, 1070, 326119, 1077, 327680), (34, 857, 297890, 863, 297890), (40, 702, 267185, 708, 267185), (32, 540, 234661, 546, 236775), (36, 425, 200352, 431, 202225), (39, 315, 163840, 320, 163840), (32, 218, 126843, 223, 128957), (33, 156, 96256, 161, 98304), (48, 107, 64141, 112, 65536), (45, 62, 38725, 65, 38725), (55, 36, 20631, 39, 21845), (110, 18, 8417, 21, 8417), (330, 4, 1195, 7, 1195), (3, 0, 32768, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_12_45 : Cl 8 38 50 12 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 45 i) _ _ c8_38_12_45_0) (by decide +kernel)

private def c8_38_13_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 13 5) 1042 0 [(35, 2136, 447186, 2143, 449114), (38, 1898, 425098, 1904, 425098), (36, 1651, 398833, 1658, 400705), (35, 1432, 375868, 1439, 377795), (43, 1231, 347964, 1238, 349525), (39, 1002, 317332, 1009, 319056), (33, 814, 290816, 820, 290816), (39, 667, 260419, 673, 260419), (31, 514, 229376, 519, 229376), (37, 405, 194787, 411, 196608), (30, 296, 160450, 301, 162710), (32, 222, 128957, 227, 131072), (35, 159, 96376, 164, 98304), (48, 107, 64141, 112, 65536), (46, 61, 37865, 65, 39321), (62, 35, 19338, 38, 20412), (131, 16, 7057, 19, 7057), (292, 3, 1126, 5, 900)] = true := by
  decide +kernel

private theorem C8_38_13_5 : Cl 8 38 50 13 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 5 i) _ _ c8_38_13_5_0) (by decide +kernel)

private def c8_38_13_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 13 15) 1033 0 [(46, 2118, 444188, 2125, 444188), (42, 1807, 415594, 1814, 415594), (44, 1541, 387119, 1548, 387119), (35, 1283, 360448, 1289, 360448), (35, 1090, 333462, 1097, 335390), (33, 913, 309248, 919, 309248), (31, 758, 281804, 764, 283989), (38, 624, 253287, 630, 253287), (30, 479, 221466, 484, 221466), (36, 377, 187245, 383, 189118), (32, 275, 152212, 280, 154326), (34, 200, 117170, 205, 119156), (34, 139, 87381, 144, 89367), (45, 94, 58088, 98, 58088), (56, 55, 33363, 58, 32172), (69, 28, 15420, 31, 16384), (170, 11, 4265, 14, 4265), (223, 1, 885, 3, 590)] = true := by
  decide +kernel

private theorem C8_38_13_15 : Cl 8 38 50 13 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 15 i) _ _ c8_38_13_15_0) (by decide +kernel)

private def c8_38_13_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 13 25) 1046 0 [(40, 2141, 445308, 2148, 446989), (35, 1870, 422128, 1876, 422128), (41, 1644, 396492, 1651, 398131), (38, 1396, 370189, 1403, 371961), (38, 1182, 343621, 1188, 343621), (42, 982, 313294, 989, 314892), (35, 782, 283346, 788, 285274), (31, 631, 255590, 636, 255590), (36, 510, 224694, 516, 226567), (35, 387, 190825, 392, 190825), (31, 286, 155101, 291, 157286), (31, 212, 124518, 217, 126702), (33, 154, 94208, 158, 96256), (44, 106, 64011, 110, 65536), (41, 63, 39321, 67, 40960), (61, 38, 21845, 42, 22937), (121, 18, 8192, 21, 8192), (313, 3, 1260, 6, 1050)] = true := by
  decide +kernel

private theorem C8_38_13_25 : Cl 8 38 50 13 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 25 i) _ _ c8_38_13_25_0) (by decide +kernel)

private def c8_38_13_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 13 35) 1037 0 [(45, 2124, 445346, 2131, 445346), (47, 1819, 414586, 1826, 414586), (35, 1523, 387433, 1529, 387433), (33, 1317, 364544, 1323, 364544), (33, 1134, 339968, 1140, 339968), (40, 962, 312556, 969, 314236), (33, 772, 282624, 778, 284672), (38, 629, 253287, 635, 253287), (33, 483, 219136, 489, 221184), (31, 372, 187869, 378, 190054), (31, 284, 155101, 289, 157286), (30, 210, 124292, 215, 126552), (36, 153, 93622, 158, 95495), (42, 102, 63937, 106, 63937), (54, 62, 37095, 65, 37095), (78, 32, 17022, 35, 17022), (159, 12, 4977, 15, 4977), (239, 2, 826, 3, 550)] = true := by
  decide +kernel

private theorem C8_38_13_35 : Cl 8 38 50 13 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 35 i) _ _ c8_38_13_35_0) (by decide +kernel)

private def c8_38_13_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 13 45) 1027 0 [(35, 2106, 447186, 2113, 447186), (42, 1867, 421987, 1874, 421987), (47, 1597, 393216, 1604, 393216), (37, 1316, 362268, 1323, 364088), (34, 1111, 337609, 1118, 339595), (34, 936, 311792, 943, 313778), (36, 774, 282741, 781, 284613), (35, 618, 252506, 625, 254433), (37, 484, 220273, 490, 220273), (31, 360, 183500, 366, 185685), (27, 274, 153757, 279, 156278), (28, 210, 126217, 215, 128644), (36, 156, 95495, 161, 97367), (43, 104, 63975, 108, 65536), (41, 63, 40960, 66, 40960), (60, 38, 22215, 41, 22215), (98, 18, 8783, 21, 9458), (324, 4, 1217, 7, 1217), (2, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_13_45 : Cl 8 38 50 13 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 45 i) _ _ c8_38_13_45_0) (by decide +kernel)

private def c8_38_14_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 14 5) 1017 0 [(39, 2111, 446679, 2118, 446679), (37, 1846, 420522, 1853, 422343), (50, 1608, 393216, 1615, 393216), (45, 1309, 360448, 1316, 360448), (36, 1062, 329552, 1069, 331424), (33, 881, 303104, 888, 305152), (40, 728, 272226, 735, 273906), (38, 562, 239117, 568, 239117), (29, 424, 205970, 430, 208310), (33, 333, 174080, 339, 176128), (28, 246, 140781, 251, 143208), (30, 186, 115252, 190, 115252), (31, 134, 85196, 138, 87381), (45, 93, 58088, 97, 58088), (58, 54, 32193, 57, 31043), (90, 26, 13254, 29, 13254), (201, 8, 2949, 11, 2949), (154, 1, 856, 2, 428)] = true := by
  decide +kernel

private theorem C8_38_14_5 : Cl 8 38 50 14 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 5 i) _ _ c8_38_14_5_0) (by decide +kernel)

private def c8_38_14_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 14 15) 1022 0 [(46, 2118, 444188, 2125, 444188), (42, 1807, 415594, 1814, 415594), (45, 1541, 387258, 1548, 387258), (40, 1276, 356246, 1283, 357927), (41, 1058, 326041, 1065, 327680), (35, 854, 296839, 861, 298767), (37, 695, 267605, 702, 269425), (33, 545, 235520, 551, 237568), (30, 426, 205647, 432, 207907), (36, 332, 172266, 338, 174138), (35, 238, 136854, 243, 136854), (38, 166, 100960, 170, 99189), (48, 107, 64141, 112, 65536), (49, 61, 36864, 65, 38229), (59, 34, 19208, 37, 20338), (117, 16, 7344, 19, 7344), (291, 3, 1355, 6, 1129)] = true := by
  decide +kernel

private theorem C8_38_14_15 : Cl 8 38 50 14 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 15 i) _ _ c8_38_14_15_0) (by decide +kernel)

private def c8_38_14_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 14 25) 1026 0 [(46, 2125, 444188, 2132, 444188), (42, 1814, 415594, 1821, 415594), (42, 1548, 388420, 1555, 388420), (39, 1301, 360448, 1307, 360448), (38, 1086, 331222, 1093, 332993), (36, 894, 303338, 901, 305210), (34, 728, 274059, 734, 276045), (40, 585, 241979, 591, 241979), (30, 439, 210167, 444, 210167), (31, 343, 176947, 348, 179131), (35, 259, 144564, 264, 144564), (37, 182, 107406, 187, 109226), (36, 122, 76770, 126, 76770), (35, 80, 52043, 84, 53970), (55, 52, 30340, 56, 31554), (73, 27, 14563, 30, 15473), (193, 10, 3754, 13, 3754), (184, 1, 716, 2, 358)] = true := by
  decide +kernel

private theorem C8_38_14_25 : Cl 8 38 50 14 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 25 i) _ _ c8_38_14_25_0) (by decide +kernel)

private def c8_38_14_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 14 35) 1030 0 [(35, 2133, 449114, 2139, 449114), (36, 1894, 425047, 1900, 425047), (33, 1661, 401408, 1667, 401408), (36, 1458, 378236, 1465, 380108), (35, 1251, 354665, 1257, 354665), (41, 1061, 326041, 1068, 327680), (34, 858, 297890, 864, 297890), (41, 703, 267059, 709, 267059), (34, 537, 232354, 543, 234340), (37, 416, 198428, 422, 200248), (32, 305, 162782, 310, 164897), (34, 225, 129086, 230, 131072), (35, 158, 96376, 163, 98304), (46, 107, 65536, 111, 65536), (52, 62, 37265, 66, 38550), (74, 33, 17955, 36, 17955), (126, 13, 5767, 16, 5767), (269, 2, 978, 5, 978)] = true := by
  decide +kernel

private theorem C8_38_14_35 : Cl 8 38 50 14 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 35 i) _ _ c8_38_14_35_0) (by decide +kernel)

private def c8_38_14_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 14 45) 1034 0 [(36, 2139, 447517, 2145, 447517), (36, 1894, 425047, 1900, 425047), (39, 1660, 398389, 1667, 400114), (35, 1423, 373940, 1430, 375868), (42, 1223, 346861, 1230, 348459), (41, 1000, 316211, 1007, 317849), (33, 803, 286720, 809, 288768), (36, 658, 260271, 664, 260271), (38, 516, 226719, 521, 224947), (30, 386, 192088, 391, 192088), (36, 298, 159158, 303, 159158), (36, 211, 121709, 216, 123582), (34, 145, 89367, 149, 91353), (43, 98, 59294, 102, 60854), (56, 59, 34555, 63, 35746), (66, 30, 16131, 33, 17140), (127, 13, 5721, 16, 5721), (270, 2, 974, 5, 974)] = true := by
  decide +kernel

private theorem C8_38_14_45 : Cl 8 38 50 14 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 45 i) _ _ c8_38_14_45_0) (by decide +kernel)

private def c8_38_16_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 16 5) 1003 0 [(48, 2119, 443413, 2126, 443413), (43, 1795, 413500, 1802, 413500), (44, 1524, 385595, 1531, 385595), (34, 1266, 357469, 1273, 359455), (41, 1080, 329318, 1087, 330956), (40, 874, 299113, 881, 300793), (38, 692, 267457, 698, 267457), (33, 538, 233472, 544, 235520), (33, 420, 202752, 426, 204800), (27, 319, 171401, 324, 173922), (35, 248, 140709, 253, 140709), (33, 173, 104448, 178, 106496), (30, 121, 76835, 125, 79095), (40, 85, 53773, 89, 55453), (57, 52, 30427, 56, 31597), (78, 26, 13617, 29, 14468), (195, 9, 3378, 12, 3378), (154, 1, 856, 2, 428)] = true := by
  decide +kernel

private theorem C8_38_16_5 : Cl 8 38 50 16 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 5 i) _ _ c8_38_16_5_0) (by decide +kernel)

private def c8_38_16_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 16 15) 998 0 [(35, 2110, 447186, 2117, 449114), (41, 1871, 422707, 1878, 422707), (51, 1606, 391905, 1614, 393216), (44, 1302, 359685, 1309, 359685), (36, 1061, 329552, 1068, 331424), (33, 880, 303104, 887, 305152), (40, 727, 272226, 734, 273906), (38, 561, 239117, 567, 239117), (30, 424, 205647, 429, 205647), (30, 330, 174009, 335, 176269), (35, 250, 142637, 255, 142637), (32, 175, 107817, 180, 109931), (34, 123, 77451, 127, 79437), (39, 83, 53463, 86, 53463), (52, 51, 30840, 55, 32125), (74, 27, 14364, 30, 15261), (187, 10, 3875, 13, 3875), (167, 1, 789, 2, 394)] = true := by
  decide +kernel

private theorem C8_38_16_15 : Cl 8 38 50 16 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 15 i) _ _ c8_38_16_15_0) (by decide +kernel)

private def c8_38_16_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 16 25) 1015 0 [(35, 2141, 447186, 2148, 449114), (38, 1902, 423327, 1909, 425098), (38, 1657, 398529, 1663, 398529), (37, 1425, 373191, 1432, 375011), (39, 1214, 346650, 1221, 348375), (43, 1007, 316757, 1014, 318317), (40, 800, 285669, 806, 285669), (31, 626, 253405, 632, 255590), (31, 507, 227191, 512, 227191), (34, 400, 194622, 405, 194622), (35, 299, 159984, 304, 159984), (32, 214, 124729, 219, 126843), (32, 154, 95132, 158, 97246), (49, 107, 64170, 111, 64170), (45, 60, 37236, 64, 38725), (65, 35, 19456, 38, 19456), (145, 15, 6371, 18, 6371), (246, 2, 1069, 4, 802)] = true := by
  decide +kernel

private theorem C8_38_16_25 : Cl 8 38 50 16 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 25 i) _ _ c8_38_16_25_0) (by decide +kernel)

private def c8_38_16_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 16 35) 1011 0 [(40, 2132, 445308, 2138, 445308), (34, 1861, 423005, 1867, 423005), (39, 1642, 398389, 1648, 398389), (42, 1404, 369239, 1411, 370837), (36, 1168, 342659, 1174, 342659), (40, 979, 314236, 986, 315917), (34, 788, 285975, 794, 285975), (31, 640, 257774, 646, 259959), (33, 519, 229376, 524, 229376), (37, 403, 194787, 409, 196608), (29, 294, 159158, 299, 161499), (33, 223, 129024, 228, 131072), (31, 159, 98304, 163, 100488), (40, 112, 70577, 116, 70577), (39, 70, 44840, 74, 46565), (51, 44, 26214, 47, 27525), (100, 23, 11253, 26, 11253), (259, 6, 2032, 9, 2032), (63, 0, 1057, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_16_35 : Cl 8 38 50 16 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 35 i) _ _ c8_38_16_35_0) (by decide +kernel)

private def c8_38_16_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 16 45) 1006 0 [(48, 2122, 443413, 2129, 443413), (44, 1798, 413029, 1805, 413029), (36, 1522, 387598, 1528, 387598), (36, 1309, 361384, 1316, 363256), (34, 1111, 335623, 1117, 337609), (35, 936, 310332, 943, 312259), (33, 771, 282624, 777, 284672), (35, 628, 254433, 634, 254433), (33, 493, 221184, 499, 223232), (36, 381, 189118, 386, 187245), (35, 278, 152274, 283, 152274), (31, 197, 117964, 202, 120149), (34, 141, 87381, 146, 89367), (35, 96, 61680, 100, 63608), (45, 64, 40215, 67, 40215), (59, 37, 21468, 40, 21468), (130, 17, 7620, 20, 7620), (267, 3, 1231, 5, 985)] = true := by
  decide +kernel

private theorem C8_38_16_45 : Cl 8 38 50 16 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 45 i) _ _ c8_38_16_45_0) (by decide +kernel)

private def c8_38_17_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 17 5) 994 0 [(48, 2119, 443413, 2126, 443413), (43, 1795, 413500, 1802, 413500), (44, 1524, 385595, 1531, 385595), (34, 1266, 357469, 1273, 359455), (35, 1080, 331535, 1087, 333462), (39, 903, 303535, 910, 305259), (33, 723, 274432, 729, 276480), (39, 584, 243173, 590, 243173), (28, 441, 211171, 446, 211171), (36, 350, 177883, 356, 179755), (31, 252, 141994, 258, 146363), (34, 185, 111212, 190, 113198), (36, 128, 80515, 132, 80515), (42, 83, 51150, 88, 54346), (60, 50, 28880, 54, 29991), (81, 24, 12288, 27, 13107), (201, 8, 2949, 11, 2949), (130, 1, 1016, 2, 508)] = true := by
  decide +kernel

private theorem C8_38_17_5 : Cl 8 38 50 17 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 5 i) _ _ c8_38_17_5_0) (by decide +kernel)

private def c8_38_17_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 17 15) 1002 0 [(39, 2135, 446679, 2141, 446679), (36, 1870, 423175, 1876, 423175), (38, 1637, 396758, 1644, 398529), (40, 1407, 371370, 1414, 373051), (37, 1181, 344064, 1187, 344064), (37, 986, 316757, 993, 318577), (36, 808, 288358, 814, 288358), (31, 650, 259959, 656, 262144), (28, 527, 233016, 533, 235444), (35, 427, 202390, 433, 204318), (30, 320, 169489, 325, 171749), (33, 242, 137216, 247, 139264), (35, 173, 104086, 178, 106014), (34, 118, 73479, 122, 75465), (39, 79, 50014, 83, 51738), (53, 49, 28987, 53, 30247), (78, 26, 13617, 29, 14468), (198, 9, 3326, 12, 3326), (145, 1, 910, 2, 455)] = true := by
  decide +kernel

private theorem C8_38_17_15 : Cl 8 38 50 17 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 15 i) _ _ c8_38_17_15_0) (by decide +kernel)

private def c8_38_17_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 17 25) 989 0 [(41, 2108, 445644, 2115, 445644), (40, 1830, 418422, 1837, 420102), (42, 1574, 391617, 1581, 391617), (35, 1324, 364303, 1331, 366230), (40, 1129, 337762, 1136, 339442), (39, 923, 308709, 929, 306984), (38, 740, 276313, 746, 276313), (37, 580, 243939, 586, 243939), (29, 444, 212992, 449, 212992), (38, 349, 177124, 355, 178895), (36, 247, 140434, 252, 140434), (36, 171, 104857, 175, 102985), (45, 114, 70004, 118, 70004), (52, 67, 41120, 70, 39835), (59, 35, 20338, 38, 20338), (97, 17, 8192, 20, 8874), (283, 4, 1394, 7, 1394), (2, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_17_25 : Cl 8 38 50 17 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 25 i) _ _ c8_38_17_25_0) (by decide +kernel)

private def c8_38_17_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 17 35) 998 0 [(47, 2123, 443080, 2130, 443080), (44, 1806, 414553, 1813, 414553), (37, 1528, 385934, 1535, 387754), (36, 1310, 361384, 1317, 363256), (35, 1111, 335390, 1118, 337317), (40, 932, 307515, 939, 309195), (34, 745, 278031, 751, 280017), (40, 600, 245339, 606, 245339), (35, 451, 210100, 457, 212028), (29, 339, 177883, 344, 177883), (32, 261, 145870, 266, 147984), (33, 189, 112640, 194, 114688), (34, 133, 83409, 137, 85395), (40, 89, 55453, 93, 57133), (58, 55, 32193, 59, 33342), (79, 27, 14283, 30, 14283), (145, 10, 4096, 13, 4551), (200, 2, 987, 3, 658)] = true := by
  decide +kernel

private theorem C8_38_17_35 : Cl 8 38 50 17 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 35 i) _ _ c8_38_17_35_0) (by decide +kernel)

private def c8_38_17_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 17 45) 1006 0 [(37, 2138, 446008, 2145, 447829), (38, 1887, 423327, 1893, 423327), (38, 1641, 396758, 1648, 398529), (37, 1412, 373191, 1418, 373191), (36, 1201, 346404, 1208, 348277), (41, 1010, 317849, 1017, 319488), (36, 812, 288358, 818, 288358), (39, 653, 256970, 659, 256970), (32, 501, 224090, 507, 226204), (34, 391, 190650, 397, 192636), (40, 292, 154597, 297, 154597), (35, 198, 115651, 203, 117579), (36, 137, 84260, 141, 84260), (40, 90, 55453, 94, 57133), (45, 57, 35746, 60, 35746), (65, 33, 18432, 36, 19456), (146, 14, 5875, 17, 5875), (231, 2, 1139, 4, 854)] = true := by
  decide +kernel

private theorem C8_38_17_45 : Cl 8 38 50 17 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 45 i) _ _ c8_38_17_45_0) (by decide +kernel)

private def c8_38_18_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 18 5) 990 0 [(43, 2128, 446268, 2135, 446268), (44, 1836, 417601, 1843, 417601), (35, 1557, 391288, 1563, 391288), (31, 1349, 369186, 1355, 369186), (41, 1174, 342425, 1181, 344064), (41, 960, 312934, 966, 311296), (38, 765, 279856, 771, 279856), (38, 603, 247974, 609, 247974), (30, 460, 214686, 466, 216946), (33, 361, 182272, 367, 184320), (32, 270, 150098, 275, 152212), (38, 196, 113359, 201, 115130), (33, 131, 81920, 135, 83968), (37, 90, 58254, 93, 58254), (58, 57, 33342, 61, 34492), (85, 28, 14823, 31, 14823), (193, 9, 3413, 12, 3413), (140, 1, 942, 2, 471)] = true := by
  decide +kernel

private theorem C8_38_18_5 : Cl 8 38 50 18 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 5 i) _ _ c8_38_18_5_0) (by decide +kernel)

private def c8_38_18_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 18 15) 981 0 [(38, 2110, 446353, 2117, 448124), (44, 1851, 420649, 1858, 420649), (48, 1569, 389032, 1576, 389032), (37, 1285, 358627, 1292, 360448), (40, 1082, 331040, 1089, 332721), (31, 881, 305834, 887, 305834), (34, 737, 278031, 743, 278031), (31, 593, 249036, 599, 249036), (37, 475, 216632, 481, 216632), (36, 353, 179755, 359, 181628), (30, 255, 144631, 260, 146891), (31, 188, 113595, 193, 115780), (30, 135, 85874, 139, 88134), (45, 95, 59578, 99, 59578), (45, 56, 35746, 59, 35746), (62, 32, 18264, 35, 19338), (141, 14, 6085, 17, 6085), (221, 2, 1191, 4, 893)] = true := by
  decide +kernel

private theorem C8_38_18_15 : Cl 8 38 50 18 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 15 i) _ _ c8_38_18_15_0) (by decide +kernel)

private def c8_38_18_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 18 25) 994 0 [(34, 2134, 448822, 2140, 448822), (35, 1902, 425984, 1908, 425984), (32, 1675, 403786, 1681, 403786), (37, 1477, 380472, 1484, 382293), (40, 1262, 352886, 1269, 354566), (39, 1046, 324230, 1053, 325955), (32, 854, 298083, 860, 298083), (39, 708, 269042, 714, 269042), (33, 549, 235520, 555, 237568), (33, 430, 204800, 436, 206848), (29, 328, 173202, 333, 175542), (32, 251, 141642, 256, 143756), (36, 182, 108602, 187, 110474), (38, 123, 76163, 127, 76163), (37, 79, 50972, 83, 52792), (55, 50, 29127, 54, 30340), (76, 26, 13981, 29, 13981), (200, 9, 3293, 12, 3293), (137, 1, 963, 2, 481)] = true := by
  decide +kernel

private theorem C8_38_18_25 : Cl 8 38 50 18 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 25 i) _ _ c8_38_18_25_0) (by decide +kernel)

private def c8_38_18_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 18 35) 985 0 [(48, 2115, 443413, 2122, 443413), (44, 1791, 413029, 1798, 413029), (44, 1514, 384071, 1521, 384071), (36, 1257, 355766, 1264, 357639), (42, 1061, 326081, 1068, 327680), (35, 852, 296839, 859, 298767), (36, 694, 267761, 700, 267761), (38, 547, 235575, 553, 235575), (29, 411, 201289, 417, 203629), (29, 323, 173202, 328, 173202), (38, 246, 138156, 251, 138156), (40, 167, 100824, 171, 99144), (48, 106, 64141, 111, 65536), (44, 60, 38102, 64, 39626), (65, 35, 19456, 38, 20480), (130, 15, 6604, 18, 6604), (239, 3, 1376, 5, 1101)] = true := by
  decide +kernel

private theorem C8_38_18_35 : Cl 8 38 50 18 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 35 i) _ _ c8_38_18_35_0) (by decide +kernel)

private def c8_38_18_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 18 45) 998 0 [(37, 2138, 446008, 2145, 447829), (38, 1887, 423327, 1893, 423327), (38, 1641, 396758, 1648, 398529), (38, 1411, 371961, 1418, 373732), (38, 1196, 345392, 1202, 345392), (43, 995, 315196, 1002, 316757), (33, 789, 284672, 795, 286720), (40, 645, 255422, 651, 255422), (30, 491, 223726, 496, 223726), (35, 388, 188897, 394, 190825), (34, 287, 154903, 292, 154903), (28, 207, 123790, 212, 126217), (31, 154, 96119, 159, 98304), (49, 108, 64170, 113, 65536), (47, 61, 37042, 65, 38466), (64, 35, 19764, 38, 19764), (145, 15, 6371, 18, 6371), (230, 2, 1144, 4, 858)] = true := by
  decide +kernel

private theorem C8_38_18_45 : Cl 8 38 50 18 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 45 i) _ _ c8_38_18_45_0) (by decide +kernel)

private def c8_38_19_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 19 5) 987 0 [(43, 2136, 446268, 2143, 446268), (34, 1845, 421019, 1851, 421019), (35, 1626, 397071, 1633, 398998), (35, 1414, 373940, 1421, 375868), (38, 1215, 348934, 1221, 348934), (36, 1012, 320190, 1019, 322062), (35, 836, 292984, 843, 294912), (43, 680, 262144, 686, 262144), (29, 510, 229376, 515, 229376), (39, 408, 194883, 414, 196608), (28, 293, 160199, 298, 162626), (34, 224, 129086, 229, 131072), (35, 157, 96376, 162, 98304), (48, 106, 64141, 110, 64141), (41, 61, 39321, 64, 39321), (59, 37, 21468, 40, 21468), (130, 17, 7620, 20, 7620), (245, 3, 1342, 5, 1074)] = true := by
  decide +kernel

private theorem C8_38_19_5 : Cl 8 38 50 19 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 5 i) _ _ c8_38_19_5_0) (by decide +kernel)

private def c8_38_19_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 19 15) 991 0 [(40, 2142, 445308, 2149, 446989), (35, 1871, 422128, 1877, 422128), (36, 1646, 398833, 1652, 398833), (37, 1426, 373191, 1433, 375011), (38, 1215, 347163, 1222, 348934), (39, 1013, 319056, 1020, 320781), (33, 824, 290816, 830, 292864), (41, 676, 260505, 683, 262144), (35, 514, 225520, 520, 227448), (36, 393, 190990, 399, 192863), (32, 289, 156440, 294, 158554), (36, 212, 121709, 217, 123582), (33, 146, 90112, 150, 92160), (46, 100, 61166, 104, 61166), (58, 58, 34492, 61, 33342), (89, 28, 14149, 31, 14149), (158, 9, 3756, 12, 3756), (169, 1, 780, 3, 780)] = true := by
  decide +kernel

private theorem C8_38_19_15 : Cl 8 38 50 19 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 15 i) _ _ c8_38_19_15_0) (by decide +kernel)

private def c8_38_19_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 19 25) 973 0 [(41, 2108, 445644, 2115, 445644), (36, 1830, 419430, 1837, 421302), (47, 1599, 393216, 1606, 393216), (42, 1318, 362845, 1325, 362845), (34, 1086, 333637, 1093, 335623), (34, 914, 309806, 920, 309806), (38, 753, 278085, 760, 279856), (32, 592, 247345, 598, 249459), (37, 471, 216632, 477, 216632), (36, 349, 177883, 355, 179755), (29, 252, 142774, 257, 145115), (34, 188, 113198, 193, 115184), (33, 130, 81920, 134, 83968), (40, 88, 55453, 92, 57133), (56, 54, 32172, 58, 33363), (88, 27, 14312, 30, 14312), (223, 8, 2952, 11, 2952), (93, 0, 712, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_19_25 : Cl 8 38 50 19 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 25 i) _ _ c8_38_19_25_0) (by decide +kernel)

private def c8_38_19_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 19 35) 978 0 [(48, 2115, 443413, 2122, 443413), (43, 1791, 413500, 1798, 413500), (43, 1520, 385414, 1527, 385414), (34, 1268, 357469, 1275, 359455), (36, 1082, 331424, 1089, 333297), (33, 901, 307200, 907, 307200), (30, 747, 280222, 753, 282482), (38, 618, 251516, 624, 251516), (31, 473, 218453, 479, 220637), (37, 369, 183864, 375, 185685), (37, 266, 147456, 271, 147456), (38, 183, 108045, 188, 109817), (42, 121, 75126, 125, 75126), (43, 73, 45251, 77, 46811), (56, 44, 26214, 47, 26214), (88, 22, 11299, 25, 11299), (264, 6, 1993, 9, 1993), (37, 0, 1820, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_19_35 : Cl 8 38 50 19 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 35 i) _ _ c8_38_19_35_0) (by decide +kernel)

private def c8_38_19_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 19 45) 982 0 [(46, 2122, 444188, 2129, 444188), (44, 1811, 414553, 1818, 414553), (35, 1534, 389360, 1540, 389360), (36, 1326, 363256, 1333, 365129), (39, 1126, 336303, 1133, 338027), (33, 926, 309248, 933, 311296), (32, 771, 283284, 777, 285398), (39, 632, 253520, 638, 253520), (28, 483, 223307, 488, 223307), (35, 387, 190825, 393, 192752), (32, 286, 156440, 291, 158554), (32, 209, 122615, 214, 124729), (36, 149, 91750, 154, 93622), (45, 99, 61067, 103, 61067), (56, 58, 34555, 61, 34555), (82, 29, 15372, 32, 15372), (181, 10, 4004, 13, 4004), (151, 1, 873, 2, 436)] = true := by
  decide +kernel

private theorem C8_38_19_45 : Cl 8 38 50 19 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 45 i) _ _ c8_38_19_45_0) (by decide +kernel)

private def c8_38_21_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 21 5) 973 0 [(35, 2136, 447186, 2142, 447186), (40, 1897, 423463, 1904, 425143), (38, 1638, 396758, 1645, 398529), (40, 1408, 371370, 1415, 373051), (44, 1181, 341396, 1188, 342920), (42, 952, 310097, 958, 310097), (39, 754, 277665, 760, 277665), (39, 589, 243173, 595, 243173), (36, 445, 207842, 450, 207842), (33, 331, 172032, 336, 172032), (33, 244, 137216, 250, 141312), (30, 176, 108473, 180, 108473), (40, 126, 77298, 130, 77298), (39, 79, 50014, 83, 51738), (53, 49, 28987, 53, 30247), (71, 26, 14043, 29, 14979), (182, 10, 3982, 13, 3982), (139, 1, 949, 2, 474)] = true := by
  decide +kernel

private theorem C8_38_21_5 : Cl 8 38 50 21 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 5 i) _ _ c8_38_21_5_0) (by decide +kernel)

private def c8_38_21_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 21 15) 968 0 [(46, 2126, 444188, 2133, 444188), (45, 1815, 415557, 1822, 415557), (40, 1530, 384813, 1537, 386494), (40, 1295, 357927, 1302, 359607), (38, 1076, 329451, 1083, 331222), (39, 885, 300085, 892, 301810), (33, 707, 270336, 713, 272384), (37, 570, 240298, 576, 240298), (32, 435, 207178, 441, 209292), (29, 334, 175542, 340, 177883), (30, 257, 144631, 262, 146891), (36, 190, 112347, 195, 114219), (37, 128, 80099, 133, 81920), (39, 84, 53463, 87, 53463), (57, 52, 30427, 56, 31597), (76, 26, 13981, 29, 13981), (195, 9, 3378, 12, 3378), (119, 1, 1110, 2, 555)] = true := by
  decide +kernel

private theorem C8_38_21_15 : Cl 8 38 50 21 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 15 i) _ _ c8_38_21_15_0) (by decide +kernel)

private def c8_38_21_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 21 25) 964 0 [(47, 2116, 443080, 2123, 443080), (41, 1799, 414515, 1806, 416153), (46, 1539, 385934, 1546, 385934), (34, 1269, 357469, 1276, 359455), (36, 1083, 331424, 1090, 333297), (36, 901, 305210, 908, 307082), (35, 734, 275636, 740, 275636), (31, 587, 246852, 593, 249036), (28, 471, 220880, 476, 220880), (31, 377, 190054, 382, 190054), (35, 287, 156129, 292, 156129), (30, 204, 122032, 209, 124292), (36, 148, 91750, 153, 93622), (44, 98, 60963, 102, 60963), (57, 58, 35108, 61, 33938), (66, 29, 16131, 32, 17140), (156, 12, 5073, 15, 5073), (175, 2, 1129, 3, 753)] = true := by
  decide +kernel

private theorem C8_38_21_25 : Cl 8 38 50 21 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 25 i) _ _ c8_38_21_25_0) (by decide +kernel)

private def c8_38_21_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 21 35) 959 0 [(35, 2107, 447186, 2114, 447186), (44, 1868, 422173, 1875, 422173), (46, 1585, 391759, 1592, 391759), (45, 1311, 360448, 1318, 360448), (30, 1065, 332199, 1071, 334459), (38, 912, 306425, 919, 308196), (36, 734, 275251, 741, 277123), (38, 583, 244431, 589, 244431), (35, 442, 208173, 448, 210100), (29, 331, 175542, 337, 177883), (30, 254, 144631, 259, 146891), (33, 187, 112640, 192, 114688), (33, 131, 81920, 135, 83968), (47, 89, 55563, 93, 55563), (56, 50, 29789, 54, 30980), (80, 25, 13273, 28, 13273), (223, 8, 2952, 11, 2952), (81, 0, 819, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_21_35 : Cl 8 38 50 21 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 35 i) _ _ c8_38_21_35_0) (by decide +kernel)

private def c8_38_21_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 21 45) 976 0 [(40, 2138, 445308, 2145, 446989), (38, 1866, 419784, 1873, 421555), (46, 1622, 391759, 1629, 393216), (36, 1347, 365129, 1354, 367001), (36, 1147, 338914, 1153, 340787), (35, 961, 314187, 967, 314187), (41, 793, 283443, 799, 283443), (31, 616, 251221, 622, 253405), (37, 497, 220273, 503, 222094), (34, 373, 186678, 378, 186678), (32, 277, 152212, 282, 154326), (32, 202, 118387, 207, 120501), (40, 144, 87381, 149, 89061), (48, 91, 54380, 95, 55775), (59, 51, 29378, 55, 30508), (77, 25, 12934, 28, 13797), (188, 9, 3504, 12, 3504), (126, 1, 1048, 2, 524)] = true := by
  decide +kernel

private theorem C8_38_21_45 : Cl 8 38 50 21 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 45 i) _ _ c8_38_21_45_0) (by decide +kernel)

private def c8_38_22_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 22 5) 962 0 [(48, 2127, 443413, 2134, 443413), (46, 1803, 413604, 1810, 413604), (40, 1513, 383133, 1520, 384813), (34, 1280, 359455, 1286, 359455), (42, 1093, 330876, 1100, 332475), (42, 881, 298908, 888, 300506), (35, 690, 267926, 696, 267926), (33, 548, 235520, 554, 237568), (34, 429, 204551, 435, 206537), (29, 324, 173202, 329, 173202), (38, 247, 138156, 252, 138156), (37, 168, 101944, 172, 101944), (44, 111, 68584, 115, 68584), (51, 66, 40632, 69, 39321), (59, 35, 20338, 38, 20338), (105, 17, 8192, 20, 8822), (245, 4, 1611, 6, 1342)] = true := by
  decide +kernel

private theorem C8_38_22_5 : Cl 8 38 50 22 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 5 i) _ _ c8_38_22_5_0) (by decide +kernel)

private def c8_38_22_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 22 15) 970 0 [(37, 2143, 447829, 2149, 447829), (40, 1890, 421782, 1897, 423463), (40, 1632, 394896, 1639, 396576), (33, 1392, 372736, 1398, 372736), (36, 1205, 348277, 1211, 348277), (38, 1013, 318823, 1020, 320595), (35, 828, 291056, 834, 291056), (40, 672, 260463, 679, 262144), (31, 515, 229376, 520, 229376), (37, 406, 194787, 412, 196608), (30, 297, 160450, 302, 162710), (36, 223, 127327, 228, 129199), (32, 154, 95132, 158, 97246), (46, 107, 64079, 111, 65536), (53, 62, 36548, 66, 37809), (65, 33, 18432, 36, 19456), (141, 14, 6085, 17, 6085), (200, 2, 1317, 4, 987)] = true := by
  decide +kernel

private theorem C8_38_22_15 : Cl 8 38 50 22 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 15 i) _ _ c8_38_22_15_0) (by decide +kernel)

private def c8_38_22_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 22 25) 958 0 [(45, 2116, 443857, 2123, 443857), (45, 1812, 415557, 1819, 415557), (44, 1527, 385595, 1534, 385595), (34, 1270, 359455, 1276, 359455), (37, 1083, 331320, 1090, 333141), (40, 896, 302473, 903, 304154), (41, 711, 268697, 718, 270336), (32, 544, 236775, 550, 238889), (30, 428, 205647, 434, 207907), (33, 334, 174080, 340, 176128), (29, 246, 140434, 252, 145115), (36, 184, 110474, 189, 112347), (40, 124, 77298, 128, 77298), (42, 77, 47953, 81, 49551), (56, 46, 27405, 50, 28597), (90, 23, 11781, 26, 11781), (219, 7, 2705, 10, 2705), (65, 0, 1024, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_22_25 : Cl 8 38 50 22 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 25 i) _ _ c8_38_22_25_0) (by decide +kernel)

private def c8_38_22_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 22 35) 966 0 [(38, 2132, 446353, 2138, 446353), (35, 1874, 424056, 1880, 424056), (35, 1647, 398998, 1654, 400926), (35, 1435, 377795, 1441, 377795), (40, 1233, 349525, 1240, 351205), (38, 1019, 320595, 1026, 322366), (35, 833, 292984, 840, 294912), (41, 677, 262144, 683, 262144), (31, 515, 229376, 520, 229376), (38, 406, 194836, 412, 196608), (30, 294, 160450, 299, 162710), (36, 220, 125454, 225, 127327), (32, 152, 95132, 156, 95132), (46, 105, 64079, 109, 64079), (54, 61, 37095, 64, 35859), (82, 31, 16181, 34, 16181), (157, 11, 4621, 14, 4621), (163, 2, 1213, 3, 809)] = true := by
  decide +kernel

private theorem C8_38_22_35 : Cl 8 38 50 22 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 35 i) _ _ c8_38_22_35_0) (by decide +kernel)

private def c8_38_22_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 22 45) 953 0 [(43, 2105, 444708, 2112, 444708), (40, 1814, 416741, 1821, 418422), (46, 1559, 388846, 1566, 388846), (44, 1287, 358161, 1294, 358161), (39, 1048, 327680, 1054, 327680), (40, 853, 295752, 860, 297432), (43, 672, 260583, 679, 262144), (35, 502, 225520, 508, 225520), (31, 382, 192238, 388, 194423), (27, 292, 161319, 297, 163840), (39, 225, 129347, 230, 129347), (39, 149, 91405, 153, 91405), (48, 95, 58564, 99, 58564), (55, 53, 31554, 57, 32768), (72, 27, 14768, 30, 15691), (182, 10, 3982, 13, 3982), (130, 1, 1016, 2, 508)] = true := by
  decide +kernel

private theorem C8_38_22_45 : Cl 8 38 50 22 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 45 i) _ _ c8_38_22_45_0) (by decide +kernel)

private def c8_38_23_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 23 5) 952 0 [(46, 2119, 444188, 2126, 444188), (42, 1808, 415594, 1815, 415594), (42, 1542, 388420, 1549, 388420), (33, 1295, 362496, 1301, 362496), (33, 1113, 337920, 1119, 337920), (36, 942, 310827, 949, 312700), (40, 771, 280628, 778, 282308), (40, 600, 247020, 606, 247020), (33, 450, 210944, 456, 212992), (31, 344, 179131, 350, 181316), (32, 260, 145870, 265, 147984), (33, 188, 112640, 193, 114688), (37, 132, 81920, 136, 83740), (39, 85, 53463, 89, 55188), (53, 54, 32768, 57, 32768), (69, 27, 15420, 31, 16384), (159, 11, 4562, 14, 4562), (154, 2, 1285, 3, 856)] = true := by
  decide +kernel

private theorem C8_38_23_5 : Cl 8 38 50 23 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 5 i) _ _ c8_38_23_5_0) (by decide +kernel)

private def c8_38_23_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 23 15) 964 0 [(37, 2143, 447829, 2149, 447829), (36, 1890, 423175, 1897, 425047), (37, 1657, 398677, 1664, 400497), (36, 1433, 376363, 1439, 376363), (39, 1226, 348375, 1233, 350100), (35, 1019, 321897, 1025, 321897), (40, 847, 294071, 853, 294071), (39, 668, 260419, 674, 260419), (31, 515, 229376, 520, 229376), (37, 406, 194787, 412, 196608), (27, 297, 161319, 302, 163840), (26, 231, 136314, 235, 136314), (38, 176, 104503, 181, 106274), (45, 116, 70004, 120, 70004), (43, 68, 42130, 72, 43690), (53, 41, 23945, 44, 25206), (95, 21, 10457, 24, 10457), (203, 6, 2271, 9, 2595), (67, 0, 992, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_23_15 : Cl 8 38 50 23 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 15 i) _ _ c8_38_23_15_0) (by decide +kernel)

private def c8_38_23_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 23 25) 956 0 [(43, 2125, 446268, 2132, 446268), (43, 1833, 416621, 1840, 416621), (45, 1560, 388747, 1567, 388747), (37, 1295, 360448, 1301, 360448), (41, 1091, 330956, 1098, 332595), (39, 884, 300085, 891, 301810), (33, 706, 270336, 712, 272384), (40, 569, 238618, 575, 238618), (34, 424, 202565, 430, 204551), (29, 320, 170861, 325, 173202), (36, 244, 138561, 249, 138561), (36, 169, 102985, 173, 102985), (43, 113, 70217, 117, 70217), (50, 68, 41461, 72, 42799), (60, 37, 21104, 40, 22215), (117, 17, 7909, 20, 7909), (230, 4, 1717, 6, 1430)] = true := by
  decide +kernel

private theorem C8_38_23_25 : Cl 8 38 50 23 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 25 i) _ _ c8_38_23_25_0) (by decide +kernel)

private def c8_38_23_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 23 35) 947 0 [(38, 2107, 446353, 2114, 446353), (39, 1848, 420810, 1855, 420810), (48, 1597, 391821, 1605, 393216), (45, 1311, 360448, 1318, 360448), (31, 1064, 332049, 1071, 334233), (31, 908, 310203, 914, 310203), (38, 761, 279856, 768, 281627), (31, 599, 251221, 605, 251221), (31, 481, 220637, 487, 222822), (31, 376, 190054, 382, 192238), (30, 287, 158190, 292, 160450), (36, 214, 125454, 219, 125454), (38, 146, 90333, 150, 90333), (46, 94, 58254, 98, 58254), (60, 54, 32212, 57, 31101), (94, 25, 12684, 28, 12684), (225, 7, 2633, 10, 2633), (55, 0, 1213, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_23_35 : Cl 8 38 50 23 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 35 i) _ _ c8_38_23_35_0) (by decide +kernel)

private def c8_38_23_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 23 45) 959 0 [(37, 2130, 446008, 2137, 447829), (38, 1879, 423327, 1885, 423327), (36, 1633, 396960, 1640, 398833), (35, 1415, 373940, 1422, 375868), (38, 1216, 348934, 1222, 348934), (37, 1013, 320398, 1020, 322218), (35, 832, 292984, 839, 294912), (43, 676, 260583, 682, 260583), (32, 506, 226204, 512, 228318), (37, 395, 191146, 401, 192967), (31, 288, 157286, 293, 159470), (31, 213, 124518, 218, 126702), (31, 154, 96119, 159, 98304), (50, 109, 65536, 113, 65536), (43, 61, 39009, 64, 39009), (61, 36, 20753, 39, 20753), (129, 16, 7168, 19, 7168), (215, 3, 1531, 5, 1224)] = true := by
  decide +kernel

private theorem C8_38_23_45 : Cl 8 38 50 23 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 45 i) _ _ c8_38_23_45_0) (by decide +kernel)

private def c8_38_24_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g8 50 24 5) 946 0 [(46, 2119, 444188, 2126, 444188), (39, 1808, 415636, 1815, 417360), (45, 1560, 388747, 1567, 388747), (32, 1295, 363619, 1301, 363619), (34, 1118, 337609, 1124, 337609), (34, 942, 311792, 949, 313778), (34, 781, 285975, 787, 285975), (34, 633, 256186, 639, 256186), (38, 500, 223176, 506, 223176), (31, 371, 187869, 377, 190054), (30, 283, 155930, 288, 158190), (28, 211, 126217, 216, 128644), (35, 157, 96376, 162, 98304), (46, 105, 64079, 110, 65536), (56, 61, 36938, 64, 35746), (84, 30, 15791, 33, 15791), (177, 10, 4096, 13, 4096), (123, 1, 1074, 2, 537)] = true := by
  decide +kernel

private theorem C8_38_24_5 : Cl 8 38 50 24 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 5 i) _ _ c8_38_24_5_0) (by decide +kernel)

private def c8_38_24_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g8 50 24 15) 950 0 [(46, 2126, 444188, 2133, 444188), (39, 1815, 415636, 1822, 417360), (43, 1567, 388534, 1574, 390095), (36, 1313, 363256, 1319, 363256), (39, 1113, 334578, 1120, 336303), (35, 914, 306477, 921, 308404), (33, 751, 278528, 757, 280576), (38, 610, 249745, 616, 249745), (35, 466, 213955, 472, 215883), (36, 352, 179755, 357, 179755), (36, 254, 142306, 259, 142306), (38, 176, 104503, 181, 106274), (42, 116, 71929, 120, 71929), (45, 70, 43194, 74, 44683), (58, 41, 24144, 44, 24144), (84, 20, 10264, 23, 11054), (243, 6, 2166, 9, 2166), (24, 0, 2849, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_24_15 : Cl 8 38 50 24 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 15 i) _ _ c8_38_24_15_0) (by decide +kernel)

private def c8_38_24_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g8 50 24 25) 954 0 [(35, 2134, 449114, 2140, 449114), (44, 1894, 422173, 1901, 422173), (37, 1611, 395036, 1618, 396856), (33, 1389, 372736, 1395, 372736), (35, 1202, 348882, 1208, 348882), (37, 1015, 320398, 1022, 322218), (40, 834, 290710, 840, 290710), (37, 657, 260323, 663, 260323), (31, 512, 229376, 517, 229376), (36, 403, 194735, 409, 196608), (32, 297, 160668, 302, 160668), (31, 218, 126702, 223, 128887), (31, 159, 98304, 163, 100488), (41, 112, 70451, 116, 70451), (40, 70, 45371, 73, 45371), (49, 43, 25941, 46, 27306), (96, 23, 11727, 26, 11727), (246, 6, 2139, 9, 2139), (23, 0, 2978, 1, 0)] = true := by
  decide +kernel

private theorem C8_38_24_25 : Cl 8 38 50 24 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 25 i) _ _ c8_38_24_25_0) (by decide +kernel)

private def c8_38_24_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g8 50 24 35) 958 0 [(36, 2140, 447517, 2146, 447517), (36, 1895, 425047, 1901, 425047), (41, 1661, 398131, 1668, 399769), (42, 1412, 370837, 1419, 372436), (45, 1174, 339595, 1181, 341085), (37, 941, 309475, 948, 311296), (34, 767, 280017, 773, 282003), (30, 621, 253104, 627, 255364), (31, 506, 227191, 511, 227191), (34, 399, 194622, 404, 194622), (36, 298, 159158, 303, 159158), (36, 211, 121709, 216, 123582), (34, 145, 89367, 149, 91353), (36, 98, 61791, 102, 63663), (52, 64, 38550, 68, 39835), (70, 34, 18995, 37, 18995), (136, 14, 6310, 17, 6310), (192, 2, 1372, 4, 1029)] = true := by
  decide +kernel

private theorem C8_38_24_35 : Cl 8 38 50 24 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 35 i) _ _ c8_38_24_35_0) (by decide +kernel)

private def c8_38_24_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g8 50 24 45) 941 0 [(43, 2105, 444708, 2112, 444708), (39, 1814, 417360, 1821, 417360), (47, 1565, 388941, 1572, 388941), (41, 1287, 358809, 1294, 358809), (31, 1063, 332049, 1070, 334233), (31, 907, 310203, 913, 310203), (40, 760, 278948, 767, 280628), (38, 590, 246202, 596, 246202), (37, 448, 209351, 454, 209351), (32, 330, 173353, 336, 175467), (28, 246, 140781, 251, 143208), (30, 186, 115252, 190, 115252), (30, 134, 85874, 138, 88134), (44, 94, 59439, 98, 59439), (45, 56, 35746, 59, 35746), (61, 32, 18568, 35, 19660), (138, 14, 6218, 17, 6218), (186, 2, 1416, 4, 1062)] = true := by
  decide +kernel

private theorem C8_38_24_45 : Cl 8 38 50 24 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 45 i) _ _ c8_38_24_45_0) (by decide +kernel)

theorem r8_38 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 37 ≤ pr 8 a d)
    (h2 : pr 8 a d < 10 ^ 38) : ¬ IsPalindrome (pr 8 a d) := by
  refine fin_sound (L := 38) (by decide) hm8 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 50 = 5 ∨ d % 50 = 15 ∨ d % 50 = 25 ∨ d % 50 = 35 ∨ d % 50 = 45 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv <;> rw [hu, hv]
  · exact C8_38_1_5
  · exact C8_38_1_15
  · exact C8_38_1_25
  · exact C8_38_1_35
  · exact C8_38_1_45
  · exact C8_38_2_5
  · exact C8_38_2_15
  · exact C8_38_2_25
  · exact C8_38_2_35
  · exact C8_38_2_45
  · exact C8_38_3_5
  · exact C8_38_3_15
  · exact C8_38_3_25
  · exact C8_38_3_35
  · exact C8_38_3_45
  · exact C8_38_4_5
  · exact C8_38_4_15
  · exact C8_38_4_25
  · exact C8_38_4_35
  · exact C8_38_4_45
  · exact C8_38_6_5
  · exact C8_38_6_15
  · exact C8_38_6_25
  · exact C8_38_6_35
  · exact C8_38_6_45
  · exact C8_38_7_5
  · exact C8_38_7_15
  · exact C8_38_7_25
  · exact C8_38_7_35
  · exact C8_38_7_45
  · exact C8_38_8_5
  · exact C8_38_8_15
  · exact C8_38_8_25
  · exact C8_38_8_35
  · exact C8_38_8_45
  · exact C8_38_9_5
  · exact C8_38_9_15
  · exact C8_38_9_25
  · exact C8_38_9_35
  · exact C8_38_9_45
  · exact C8_38_11_5
  · exact C8_38_11_15
  · exact C8_38_11_25
  · exact C8_38_11_35
  · exact C8_38_11_45
  · exact C8_38_12_5
  · exact C8_38_12_15
  · exact C8_38_12_25
  · exact C8_38_12_35
  · exact C8_38_12_45
  · exact C8_38_13_5
  · exact C8_38_13_15
  · exact C8_38_13_25
  · exact C8_38_13_35
  · exact C8_38_13_45
  · exact C8_38_14_5
  · exact C8_38_14_15
  · exact C8_38_14_25
  · exact C8_38_14_35
  · exact C8_38_14_45
  · exact C8_38_16_5
  · exact C8_38_16_15
  · exact C8_38_16_25
  · exact C8_38_16_35
  · exact C8_38_16_45
  · exact C8_38_17_5
  · exact C8_38_17_15
  · exact C8_38_17_25
  · exact C8_38_17_35
  · exact C8_38_17_45
  · exact C8_38_18_5
  · exact C8_38_18_15
  · exact C8_38_18_25
  · exact C8_38_18_35
  · exact C8_38_18_45
  · exact C8_38_19_5
  · exact C8_38_19_15
  · exact C8_38_19_25
  · exact C8_38_19_35
  · exact C8_38_19_45
  · exact C8_38_21_5
  · exact C8_38_21_15
  · exact C8_38_21_25
  · exact C8_38_21_35
  · exact C8_38_21_45
  · exact C8_38_22_5
  · exact C8_38_22_15
  · exact C8_38_22_25
  · exact C8_38_22_35
  · exact C8_38_22_45
  · exact C8_38_23_5
  · exact C8_38_23_15
  · exact C8_38_23_25
  · exact C8_38_23_35
  · exact C8_38_23_45
  · exact C8_38_24_5
  · exact C8_38_24_15
  · exact C8_38_24_25
  · exact C8_38_24_35
  · exact C8_38_24_45

private def c8_39_1_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 1 5) 2060 0 [(52, 2817, 447186, 2825, 445901), (52, 2463, 421486, 2471, 420201), (45, 2129, 396194, 2138, 397684), (50, 1857, 371816, 1866, 373153), (40, 1574, 347844, 1582, 349525), (50, 1361, 323667, 1369, 323667), (38, 1115, 297568, 1123, 299340), (44, 942, 271288, 950, 272812), (37, 760, 243939, 768, 245760), (45, 622, 215970, 629, 215970), (37, 474, 183864, 481, 185685), (36, 371, 155413, 377, 157286), (41, 285, 126156, 291, 127795), (40, 207, 97463, 212, 99144), (47, 147, 69810, 152, 71234), (48, 98, 47409, 102, 48803), (55, 64, 30340, 67, 30340), (81, 39, 16384, 42, 16384), (174, 18, 5682, 21, 5682), (698, 3, 470, 6, 470), (350, 0, 187, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_1_5 : Cl 8 39 50 1 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 5 i) _ _ c8_39_1_5_0) (by decide +kernel)

private def c8_39_1_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 1 15) 2096 0 [(53, 2859, 446148, 2867, 446148), (44, 2499, 422173, 2507, 423697), (54, 2215, 399398, 2223, 399398), (40, 1888, 376411, 1895, 376411), (39, 1659, 355274, 1666, 355274), (49, 1447, 330410, 1455, 331776), (39, 1200, 305259, 1208, 306984), (40, 1019, 282308, 1026, 282308), (38, 847, 256830, 854, 258601), (44, 698, 230138, 704, 228613), (42, 544, 198206, 551, 199804), (35, 418, 167695, 424, 169622), (41, 328, 139264, 334, 140902), (43, 241, 109226, 246, 109226), (45, 170, 78941, 175, 80430), (51, 116, 55050, 120, 55050), (64, 74, 33288, 78, 34328), (80, 42, 17420, 45, 17420), (165, 20, 6393, 23, 6393), (561, 4, 702, 7, 702), (529, 0, 124, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_1_15 : Cl 8 39 50 1 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 15 i) _ _ c8_39_1_15_0) (by decide +kernel)

private def c8_39_1_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 1 25) 2087 0 [(47, 2847, 447354, 2855, 447354), (45, 2526, 424494, 2535, 425984), (51, 2235, 402391, 2243, 402391), (43, 1923, 377612, 1931, 379172), (38, 1676, 357791, 1683, 357791), (38, 1469, 336536, 1476, 336536), (43, 1273, 313636, 1281, 315196), (41, 1067, 288358, 1075, 289996), (49, 887, 260778, 894, 260778), (40, 693, 230216, 700, 231896), (39, 552, 200057, 559, 201781), (42, 433, 171032, 439, 171032), (36, 324, 140434, 330, 142306), (36, 248, 114219, 253, 114219), (42, 185, 86315, 190, 87914), (43, 130, 62415, 134, 62415), (44, 90, 44198, 93, 44198), (71, 60, 26214, 64, 27150), (96, 32, 12417, 35, 12417), (219, 13, 3607, 16, 3607), (984, 1, 266, 4, 200)] = true := by
  decide +kernel

private theorem C8_39_1_25 : Cl 8 39 50 1 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 25 i) _ _ c8_39_1_25_0) (by decide +kernel)

private def c8_39_1_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 1 35) 2078 0 [(47, 2835, 447354, 2843, 447354), (45, 2514, 424494, 2523, 425984), (42, 2224, 404405, 2231, 402806), (43, 1965, 382293, 1973, 382293), (50, 1714, 358441, 1722, 358441), (42, 1441, 332475, 1449, 334073), (38, 1229, 311738, 1236, 311738), (39, 1049, 288013, 1056, 288013), (45, 877, 260654, 885, 262144), (38, 699, 232032, 706, 233804), (43, 564, 202849, 571, 204409), (35, 432, 173477, 438, 175405), (34, 340, 146959, 345, 146959), (36, 264, 119837, 269, 119837), (36, 199, 95495, 203, 95495), (42, 147, 70331, 151, 71929), (62, 101, 46197, 105, 46197), (71, 58, 25278, 62, 26214), (94, 31, 11979, 34, 12684), (190, 13, 3814, 16, 3814), (690, 2, 285, 5, 380), (316, 0, 208, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_1_35 : Cl 8 39 50 1 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 35 i) _ _ c8_39_1_35_0) (by decide +kernel)

private def c8_39_1_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 1 45) 2069 0 [(50, 2822, 445377, 2831, 446714), (46, 2482, 422343, 2491, 423799), (51, 2185, 398458, 2194, 399769), (39, 1876, 375969, 1884, 377694), (49, 1652, 353621, 1660, 353621), (50, 1388, 326342, 1396, 326342), (38, 1141, 301111, 1148, 301111), (44, 966, 274336, 974, 275860), (43, 782, 246540, 789, 246540), (37, 621, 216632, 628, 218453), (35, 498, 190825, 505, 192752), (38, 397, 162954, 403, 164725), (46, 302, 129615, 308, 131072), (41, 212, 98304, 217, 99942), (47, 150, 71234, 155, 72659), (47, 100, 48439, 104, 49864), (67, 65, 28796, 69, 29789), (81, 36, 14745, 39, 15564), (158, 17, 5426, 20, 5426), (425, 4, 772, 7, 927), (637, 0, 103, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_1_45 : Cl 8 39 50 1 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 1 45 i) _ _ c8_39_1_45_0) (by decide +kernel)

private def c8_39_2_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 2 5) 1891 0 [(51, 2850, 446955, 2858, 446955), (43, 2503, 422863, 2511, 424423), (49, 2225, 401408, 2233, 401408), (52, 1925, 376510, 1933, 376510), (41, 1628, 352256, 1635, 352256), (50, 1407, 326342, 1415, 327680), (48, 1158, 298397, 1166, 299792), (39, 940, 272491, 947, 272491), (38, 779, 246202, 786, 247974), (40, 636, 218453, 643, 220133), (35, 503, 190825, 509, 190825), (38, 401, 162954, 407, 164725), (48, 306, 129677, 312, 131072), (39, 212, 98304, 217, 100028), (42, 153, 73528, 158, 75126), (44, 107, 51819, 111, 53343), (66, 72, 32263, 76, 33272), (82, 40, 16181, 43, 16990), (159, 19, 6221, 22, 6221), (543, 4, 725, 7, 725), (344, 0, 191, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_2_5 : Cl 8 39 50 2 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 5 i) _ _ c8_39_2_5_0) (by decide +kernel)

private def c8_39_2_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 2 15) 1866 0 [(48, 2815, 446202, 2824, 447596), (46, 2488, 423799, 2497, 425255), (44, 2190, 400836, 2199, 402360), (52, 1921, 377795, 1929, 376510), (49, 1622, 350890, 1630, 350890), (50, 1360, 323667, 1368, 323667), (44, 1114, 295674, 1122, 297198), (46, 915, 266513, 923, 267969), (36, 729, 239674, 736, 241546), (41, 597, 211353, 604, 212992), (40, 465, 181484, 471, 181484), (39, 355, 150042, 361, 151767), (40, 266, 120989, 271, 119309), (45, 193, 90856, 198, 90856), (44, 132, 64011, 136, 64011), (57, 89, 42130, 93, 42130), (76, 53, 22719, 57, 23592), (96, 27, 10347, 30, 11037), (240, 11, 3016, 14, 3016), (733, 1, 268, 3, 179)] = true := by
  decide +kernel

private theorem C8_39_2_15 : Cl 8 39 50 2 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 15 i) _ _ c8_39_2_15_0) (by decide +kernel)

private def c8_39_2_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 2 25) 1883 0 [(45, 2836, 446836, 2845, 448325), (52, 2529, 424056, 2537, 424056), (40, 2193, 399937, 2201, 401618), (47, 1948, 380393, 1956, 380393), (48, 1676, 355567, 1684, 355567), (37, 1416, 331320, 1424, 333141), (39, 1229, 310433, 1237, 312158), (41, 1044, 285081, 1052, 286720), (40, 866, 260463, 873, 260463), (41, 707, 232652, 714, 234291), (35, 561, 204318, 568, 206245), (41, 452, 176947, 458, 176947), (40, 342, 144515, 348, 146195), (44, 254, 114306, 259, 114306), (35, 179, 86738, 183, 86738), (45, 133, 64046, 137, 64046), (59, 89, 41807, 93, 41807), (67, 52, 22838, 56, 23831), (94, 29, 11275, 32, 11979), (218, 12, 3322, 15, 3322), (775, 1, 338, 4, 254)] = true := by
  decide +kernel

private theorem C8_39_2_25 : Cl 8 39 50 2 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 25 i) _ _ c8_39_2_25_0) (by decide +kernel)

private def c8_39_2_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 2 35) 1898 0 [(47, 2856, 447354, 2864, 447354), (45, 2536, 424494, 2544, 425984), (53, 2244, 402038, 2252, 402038), (36, 1921, 380108, 1928, 380108), (39, 1713, 360448, 1720, 360448), (40, 1499, 339442, 1506, 339442), (44, 1291, 313963, 1299, 315487), (37, 1081, 291271, 1088, 293091), (44, 916, 266716, 923, 266716), (36, 738, 239674, 745, 241546), (45, 606, 210013, 613, 211502), (43, 462, 177883, 468, 177883), (37, 347, 147456, 352, 147456), (35, 264, 119506, 269, 121434), (38, 200, 93875, 205, 95647), (52, 145, 66821, 150, 68106), (49, 93, 43690, 97, 45056), (73, 60, 26396, 63, 25486), (114, 31, 11599, 34, 11599), (247, 11, 2930, 14, 2930), (744, 1, 264, 3, 176)] = true := by
  decide +kernel

private theorem C8_39_2_35 : Cl 8 39 50 2 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 35 i) _ _ c8_39_2_35_0) (by decide +kernel)

private def c8_39_2_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 2 45) 1874 0 [(50, 2822, 445377, 2831, 446714), (43, 2483, 424423, 2491, 424423), (54, 2204, 399398, 2213, 400635), (39, 1876, 375969, 1884, 377694), (49, 1652, 353621, 1660, 353621), (50, 1388, 326342, 1396, 326342), (35, 1141, 302622, 1148, 302622), (45, 979, 275549, 987, 277038), (41, 790, 249036, 797, 249036), (42, 635, 218986, 642, 218986), (41, 495, 188416, 501, 188416), (39, 378, 156941, 384, 156941), (38, 285, 127529, 290, 127529), (41, 212, 98304, 217, 99942), (48, 150, 71113, 155, 72507), (48, 99, 47409, 103, 48803), (65, 64, 28672, 68, 29696), (80, 36, 14932, 39, 15761), (158, 17, 5426, 20, 5426), (418, 4, 785, 7, 942), (450, 0, 145, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_2_45 : Cl 8 39 50 2 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 2 45 i) _ _ c8_39_2_45_0) (by decide +kernel)

private def c8_39_3_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 3 5) 1761 0 [(52, 2817, 447186, 2825, 445901), (52, 2463, 421486, 2471, 420201), (45, 2129, 396194, 2138, 397684), (50, 1857, 371816, 1866, 373153), (40, 1574, 347844, 1582, 349525), (51, 1361, 323747, 1369, 323747), (38, 1111, 297568, 1118, 297568), (44, 938, 271288, 946, 272812), (37, 756, 243939, 764, 245760), (36, 619, 217205, 626, 219077), (36, 499, 190990, 506, 192863), (33, 395, 163840, 401, 165888), (30, 313, 140111, 318, 140111), (35, 248, 115651, 254, 117579), (45, 187, 87877, 192, 87877), (52, 127, 60395, 131, 60395), (55, 80, 37622, 84, 38836), (69, 48, 21202, 52, 22166), (117, 26, 9604, 29, 9604), (275, 9, 2391, 12, 2391), (569, 1, 230, 2, 115)] = true := by
  decide +kernel

private theorem C8_39_3_5 : Cl 8 39 50 3 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 5 i) _ _ c8_39_3_5_0) (by decide +kernel)

private def c8_39_3_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 3 15) 1784 0 [(44, 2849, 448083, 2857, 448083), (52, 2548, 425341, 2556, 425341), (49, 2211, 400042, 2219, 400042), (50, 1912, 375828, 1920, 375828), (44, 1626, 350541, 1634, 352065), (47, 1390, 324830, 1398, 326255), (39, 1157, 300085, 1165, 301810), (40, 979, 277267, 986, 277267), (38, 810, 251516, 817, 253287), (35, 665, 227448, 671, 227448), (41, 543, 198246, 550, 199884), (40, 419, 166360, 426, 169721), (40, 317, 136113, 323, 137793), (36, 235, 108602, 240, 110474), (38, 176, 85019, 180, 85019), (44, 127, 60963, 131, 62487), (45, 86, 41704, 90, 43194), (76, 57, 24466, 61, 25340), (110, 29, 10822, 32, 10822), (189, 11, 3137, 14, 3485), (687, 2, 382, 4, 286)] = true := by
  decide +kernel

private theorem C8_39_3_15 : Cl 8 39 50 3 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 15 i) _ _ c8_39_3_15_0) (by decide +kernel)

private def c8_39_3_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 3 25) 1769 0 [(46, 2825, 447101, 2834, 448557), (48, 2511, 423892, 2520, 425286), (41, 2201, 401408, 2209, 403046), (50, 1949, 379841, 1957, 379841), (44, 1660, 355113, 1668, 355113), (57, 1420, 326509, 1429, 327680), (40, 1137, 299113, 1145, 300793), (39, 955, 274216, 962, 274216), (38, 792, 249745, 799, 249745), (41, 647, 221184, 654, 222822), (38, 508, 191294, 515, 193065), (35, 398, 163840, 404, 165767), (40, 310, 134432, 316, 136113), (43, 228, 104545, 233, 104545), (45, 160, 75962, 165, 77451), (55, 108, 50972, 112, 50972), (56, 66, 30980, 70, 32172), (85, 40, 16384, 43, 16384), (174, 18, 5682, 21, 5682), (669, 3, 490, 6, 490), (85, 0, 780, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_3_25 : Cl 8 39 50 3 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 25 i) _ _ c8_39_3_25_0) (by decide +kernel)

private def c8_39_3_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 3 35) 1791 0 [(47, 2856, 447354, 2864, 447354), (44, 2536, 425221, 2544, 426746), (54, 2250, 401871, 2258, 401871), (37, 1920, 378652, 1928, 380472), (40, 1707, 359607, 1714, 359607), (49, 1487, 334506, 1495, 335872), (41, 1237, 309657, 1245, 311296), (39, 1044, 284564, 1051, 286288), (44, 874, 260619, 881, 260619), (36, 700, 232184, 707, 234057), (36, 572, 205970, 579, 207842), (44, 459, 176794, 465, 176794), (36, 342, 146051, 347, 146051), (37, 262, 118328, 267, 118328), (44, 195, 89921, 200, 91445), (49, 135, 64170, 139, 64170), (48, 89, 43225, 92, 43225), (63, 57, 25368, 61, 26425), (85, 33, 13263, 36, 14043), (191, 15, 4484, 18, 4484), (727, 2, 451, 5, 361)] = true := by
  decide +kernel

private theorem C8_39_3_35 : Cl 8 39 50 3 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 35 i) _ _ c8_39_3_35_0) (by decide +kernel)

private def c8_39_3_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 3 45) 1776 0 [(43, 2834, 447829, 2842, 447829), (49, 2540, 425984, 2548, 425984), (44, 2222, 402360, 2230, 403884), (51, 1951, 378798, 1959, 378798), (44, 1657, 353589, 1665, 355113), (38, 1419, 331222, 1427, 332993), (38, 1228, 311738, 1235, 311738), (48, 1047, 284454, 1055, 285848), (39, 839, 256970, 846, 256970), (37, 687, 229376, 694, 231196), (41, 557, 203161, 563, 201523), (41, 431, 172032, 437, 172032), (36, 324, 140434, 330, 142306), (37, 247, 112867, 253, 114688), (39, 183, 86231, 188, 87956), (55, 131, 60681, 136, 61895), (49, 82, 39594, 85, 39594), (63, 53, 24311, 56, 24311), (90, 30, 11781, 33, 12518), (209, 13, 3780, 16, 3780), (685, 2, 383, 4, 287)] = true := by
  decide +kernel

private theorem C8_39_3_45 : Cl 8 39 50 3 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 3 45 i) _ _ c8_39_3_45_0) (by decide +kernel)

private def c8_39_4_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 4 5) 1720 0 [(47, 2860, 447354, 2868, 447354), (46, 2540, 425255, 2548, 425255), (54, 2241, 400635, 2249, 400635), (44, 1912, 376450, 1919, 376450), (39, 1660, 355274, 1667, 355274), (42, 1448, 332475, 1456, 334073), (47, 1235, 307734, 1243, 309158), (44, 1015, 280433, 1022, 280433), (44, 827, 252999, 834, 252999), (35, 659, 225520, 665, 225520), (46, 538, 195151, 545, 196608), (38, 402, 162954, 408, 164725), (36, 308, 134816, 313, 134816), (42, 234, 107095, 239, 107095), (45, 166, 77451, 171, 78941), (54, 113, 53170, 117, 53170), (66, 70, 31255, 74, 32263), (85, 38, 15603, 42, 16384), (142, 18, 6042, 21, 6042), (372, 5, 1059, 8, 1236), (352, 0, 186, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_4_5 : Cl 8 39 50 4 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 5 i) _ _ c8_39_4_5_0) (by decide +kernel)

private def c8_39_4_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 4 15) 1690 0 [(43, 2815, 447829, 2824, 449389), (48, 2521, 425286, 2530, 426681), (48, 2209, 401582, 2218, 402976), (51, 1915, 377487, 1923, 376176), (49, 1622, 350890, 1630, 350890), (50, 1360, 323667, 1368, 323667), (43, 1114, 294912, 1122, 296472), (43, 920, 269945, 927, 268385), (42, 744, 241364, 751, 241364), (40, 590, 210051, 597, 211731), (39, 462, 181086, 468, 181086), (34, 355, 150931, 361, 152917), (39, 276, 124173, 282, 125898), (44, 202, 92969, 208, 96017), (55, 139, 64322, 144, 65536), (56, 85, 39321, 90, 41704), (84, 51, 21318, 55, 22108), (130, 24, 8636, 27, 8636), (360, 7, 1642, 10, 1642), (392, 0, 167, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_4_15 : Cl 8 39 50 4 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 15 i) _ _ c8_39_4_15_0) (by decide +kernel)

private def c8_39_4_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 4 25) 1698 0 [(43, 2825, 447829, 2834, 449389), (51, 2531, 424673, 2540, 425984), (41, 2201, 401408, 2209, 403046), (48, 1949, 380666, 1957, 380666), (42, 1671, 356451, 1679, 356451), (51, 1442, 331612, 1450, 331612), (35, 1185, 306477, 1193, 308404), (39, 1022, 284564, 1029, 284564), (44, 852, 257571, 860, 259095), (42, 680, 228576, 687, 228576), (38, 534, 198379, 541, 200150), (36, 420, 170393, 426, 170393), (43, 326, 138873, 332, 140434), (33, 236, 110592, 241, 112640), (40, 180, 85700, 185, 87381), (46, 128, 61166, 132, 61166), (60, 85, 39988, 89, 39988), (84, 49, 20529, 53, 21318), (139, 23, 8073, 26, 8073), (400, 6, 1314, 9, 1314), (343, 0, 191, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_4_25 : Cl 8 39 50 4 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 25 i) _ _ c8_39_4_25_0) (by decide +kernel)

private def c8_39_4_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 4 35) 1705 0 [(44, 2835, 448083, 2843, 448083), (45, 2535, 425984, 2543, 427473), (52, 2242, 403496, 2250, 402211), (44, 1923, 377975, 1931, 379499), (50, 1669, 354429, 1677, 354429), (48, 1399, 326285, 1407, 327680), (44, 1160, 300246, 1168, 301770), (43, 958, 273066, 966, 274627), (45, 779, 244270, 786, 244270), (35, 612, 215883, 619, 217810), (44, 496, 185939, 503, 187463), (37, 372, 154737, 378, 156558), (39, 284, 125898, 290, 127622), (37, 210, 98304, 215, 100124), (48, 154, 72507, 159, 73902), (60, 101, 46652, 105, 46652), (62, 59, 26859, 63, 27933), (88, 34, 13559, 37, 14312), (189, 15, 4531, 18, 4531), (651, 2, 504, 5, 403)] = true := by
  decide +kernel

private theorem C8_39_4_35 : Cl 8 39 50 4 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 35 i) _ _ c8_39_4_35_0) (by decide +kernel)

private def c8_39_4_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 4 45) 1712 0 [(52, 2844, 445901, 2852, 445901), (44, 2491, 422173, 2499, 423697), (52, 2207, 399641, 2215, 399641), (44, 1891, 374926, 1899, 376450), (39, 1640, 353549, 1647, 353549), (43, 1429, 330800, 1437, 332361), (44, 1212, 306342, 1220, 307866), (41, 1007, 280166, 1014, 280166), (47, 831, 252171, 838, 252171), (41, 651, 221184, 658, 222822), (36, 513, 192863, 519, 192863), (41, 407, 163840, 413, 163840), (46, 305, 131072, 310, 131072), (41, 214, 98304, 219, 99942), (38, 153, 74392, 157, 76163), (44, 110, 53343, 114, 54867), (64, 74, 33288, 78, 34328), (75, 42, 17712, 45, 18598), (150, 21, 7037, 24, 7037), (455, 5, 1010, 8, 1010), (275, 0, 239, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_4_45 : Cl 8 39 50 4 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 4 45 i) _ _ c8_39_4_45_0) (by decide +kernel)

private def c8_39_6_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 6 5) 1610 0 [(45, 2839, 448325, 2847, 448325), (49, 2531, 424618, 2540, 425984), (51, 2214, 401080, 2222, 401080), (44, 1903, 376450, 1911, 377975), (49, 1650, 352256, 1658, 352256), (46, 1387, 326223, 1395, 327680), (42, 1158, 300506, 1166, 302104), (40, 966, 275587, 973, 275587), (35, 798, 250578, 805, 252506), (34, 665, 228383, 671, 228383), (45, 546, 198097, 553, 199586), (38, 410, 164725, 417, 168268), (38, 314, 136385, 320, 138156), (33, 236, 110592, 241, 112640), (42, 180, 84717, 185, 86315), (43, 126, 60854, 130, 60854), (45, 87, 43194, 90, 43194), (63, 58, 26425, 61, 26425), (78, 33, 13617, 36, 14468), (182, 16, 5069, 19, 5069), (568, 3, 577, 5, 462)] = true := by
  decide +kernel

private theorem C8_39_6_5 : Cl 8 39 50 6 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 5 i) _ _ c8_39_6_5_0) (by decide +kernel)

private def c8_39_6_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 6 15) 1602 0 [(48, 2826, 446202, 2835, 447596), (46, 2499, 423799, 2508, 425255), (42, 2202, 401208, 2210, 402806), (47, 1944, 380393, 1952, 380393), (42, 1672, 356451, 1680, 356451), (52, 1443, 331535, 1451, 331535), (38, 1182, 306425, 1189, 306425), (38, 1004, 281627, 1012, 283398), (39, 841, 256970, 848, 256970), (43, 688, 229376, 695, 229376), (42, 538, 198206, 545, 199804), (33, 412, 167936, 418, 169984), (39, 327, 141419, 333, 143144), (35, 244, 113724, 249, 113724), (37, 184, 89201, 188, 89201), (46, 134, 64079, 138, 64079), (57, 89, 42130, 93, 42130), (76, 53, 22719, 57, 23592), (102, 27, 10381, 30, 11030), (252, 10, 2610, 13, 2610), (448, 1, 439, 3, 293)] = true := by
  decide +kernel

private theorem C8_39_6_15 : Cl 8 39 50 6 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 15 i) _ _ c8_39_6_15_0) (by decide +kernel)

private def c8_39_6_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 6 25) 1595 0 [(52, 2814, 447186, 2822, 445901), (48, 2460, 421103, 2469, 422498), (44, 2151, 397788, 2160, 399312), (50, 1884, 374491, 1893, 375828), (43, 1598, 349525, 1607, 351085), (53, 1369, 323899, 1377, 323899), (40, 1108, 295752, 1116, 297432), (39, 928, 270767, 935, 270767), (35, 767, 246723, 774, 248651), (43, 635, 220013, 642, 220013), (41, 491, 186777, 498, 188416), (36, 375, 157286, 381, 159158), (39, 288, 127622, 294, 129347), (36, 213, 101112, 218, 102985), (46, 157, 74274, 162, 75730), (55, 105, 49758, 109, 49758), (64, 64, 29127, 68, 30167), (85, 36, 14823, 39, 14823), (174, 16, 4924, 19, 4924), (470, 3, 558, 6, 698), (102, 0, 648, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_6_25 : Cl 8 39 50 6 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 25 i) _ _ c8_39_6_25_0) (by decide +kernel)

private def c8_39_6_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 6 35) 1622 0 [(53, 2856, 446148, 2864, 446148), (52, 2496, 421486, 2504, 421486), (60, 2162, 393216, 2170, 393216), (37, 1804, 369550, 1811, 369550), (48, 1595, 345806, 1603, 347201), (48, 1342, 320708, 1349, 319313), (46, 1108, 292727, 1115, 292727), (52, 902, 260858, 910, 262144), (44, 696, 228613, 703, 230138), (47, 542, 195183, 549, 196608), (37, 403, 163840, 409, 165660), (43, 310, 132632, 316, 134192), (35, 224, 104086, 229, 106014), (38, 169, 81477, 173, 81477), (42, 122, 59142, 126, 60740), (43, 85, 42130, 88, 42130), (63, 58, 26425, 61, 26425), (85, 33, 13263, 36, 14043), (187, 15, 4580, 18, 4580), (562, 2, 584, 5, 467)] = true := by
  decide +kernel

private theorem C8_39_6_35 : Cl 8 39 50 6 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 35 i) _ _ c8_39_6_35_0) (by decide +kernel)

private def c8_39_6_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 6 45) 1616 0 [(52, 2844, 445901, 2852, 445901), (46, 2491, 422343, 2499, 422343), (51, 2194, 398458, 2202, 398458), (43, 1885, 374491, 1893, 376051), (39, 1640, 353549, 1647, 353549), (43, 1429, 330800, 1437, 332361), (46, 1212, 305834, 1220, 307291), (41, 998, 278528, 1005, 280166), (45, 823, 251717, 830, 251717), (40, 651, 221814, 658, 223494), (33, 516, 194560, 522, 194560), (40, 418, 168041, 424, 168041), (40, 316, 136113, 322, 137793), (43, 233, 106105, 238, 106105), (48, 164, 76691, 169, 78085), (57, 108, 50322, 112, 50322), (64, 65, 29127, 69, 30167), (78, 37, 15320, 40, 16171), (158, 18, 5843, 21, 5843), (492, 4, 800, 7, 800), (117, 0, 564, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_6_45 : Cl 8 39 50 6 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 6 45 i) _ _ c8_39_6_45_0) (by decide +kernel)

private def c8_39_7_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 7 5) 1588 0 [(53, 2860, 446148, 2868, 446148), (44, 2500, 422173, 2508, 423697), (54, 2216, 399398, 2224, 399398), (40, 1889, 376411, 1896, 376411), (38, 1660, 356019, 1667, 356019), (44, 1453, 332252, 1461, 333776), (48, 1230, 306764, 1238, 308158), (42, 1006, 279726, 1013, 279726), (44, 827, 252999, 834, 252999), (37, 658, 223914, 665, 225735), (41, 532, 194969, 538, 196608), (40, 410, 164680, 416, 166360), (42, 309, 132670, 315, 134268), (37, 225, 103765, 230, 105585), (42, 166, 78323, 171, 79921), (52, 116, 55255, 120, 55255), (51, 74, 35389, 77, 35389), (70, 46, 19945, 50, 20895), (107, 25, 9273, 28, 9892), (288, 9, 2283, 12, 2283), (374, 1, 351, 2, 175)] = true := by
  decide +kernel

private theorem C8_39_7_5 : Cl 8 39 50 7 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 5 i) _ _ c8_39_7_5_0) (by decide +kernel)

private def c8_39_7_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 7 15) 1567 0 [(48, 2826, 446202, 2835, 447596), (46, 2499, 423799, 2508, 425255), (42, 2202, 401208, 2210, 402806), (47, 1944, 380393, 1952, 380393), (42, 1672, 356451, 1680, 356451), (52, 1443, 331535, 1451, 331535), (38, 1182, 306425, 1189, 306425), (38, 1004, 281627, 1012, 283398), (39, 841, 256970, 848, 256970), (43, 688, 229376, 695, 229376), (42, 538, 198206, 545, 199804), (35, 412, 167695, 418, 169622), (38, 322, 139928, 328, 141699), (34, 242, 113198, 247, 115184), (37, 184, 89201, 188, 89201), (46, 134, 64079, 138, 64079), (56, 89, 41704, 93, 42896), (84, 53, 22108, 57, 22898), (123, 25, 9132, 28, 9132), (291, 8, 2033, 11, 2033), (346, 1, 379, 2, 189)] = true := by
  decide +kernel

private theorem C8_39_7_15 : Cl 8 39 50 7 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 15 i) _ _ c8_39_7_15_0) (by decide +kernel)

private def c8_39_7_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 7 25) 1581 0 [(50, 2847, 446714, 2855, 446714), (44, 2507, 423697, 2515, 425221), (52, 2222, 400926, 2230, 400926), (43, 1905, 376051, 1913, 377612), (44, 1658, 353589, 1666, 355113), (53, 1420, 326419, 1428, 327680), (39, 1157, 301810, 1164, 301810), (40, 978, 277267, 985, 277267), (38, 808, 249745, 816, 253287), (36, 664, 226567, 670, 226567), (47, 539, 195183, 546, 196608), (38, 399, 161183, 406, 164725), (48, 305, 129677, 311, 131072), (36, 211, 99240, 216, 101112), (52, 156, 71961, 161, 73246), (56, 99, 45279, 104, 47662), (68, 60, 26410, 64, 27388), (85, 33, 13263, 36, 14043), (187, 15, 4580, 18, 4580), (525, 3, 625, 5, 500)] = true := by
  decide +kernel

private theorem C8_39_7_25 : Cl 8 39 50 7 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 25 i) _ _ c8_39_7_25_0) (by decide +kernel)

private def c8_39_7_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 7 35) 1560 0 [(48, 2812, 446202, 2821, 447596), (44, 2485, 423697, 2494, 425221), (44, 2201, 402360, 2209, 402360), (47, 1930, 378969, 1939, 380393), (41, 1659, 355532, 1667, 357171), (46, 1436, 333505, 1444, 333505), (40, 1203, 307515, 1211, 309195), (37, 1016, 285809, 1023, 285809), (44, 854, 257571, 862, 259095), (39, 682, 229376, 689, 231100), (35, 545, 202390, 552, 204318), (35, 437, 175405, 444, 177332), (38, 344, 147013, 350, 148784), (40, 258, 115948, 264, 117628), (47, 187, 86906, 192, 86906), (49, 125, 60074, 130, 61440), (54, 80, 37095, 85, 39568), (84, 49, 20529, 53, 21318), (137, 23, 8192, 26, 8192), (387, 6, 1358, 9, 1358), (224, 0, 293, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_7_35 : Cl 8 39 50 7 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 35 i) _ _ c8_39_7_35_0) (by decide +kernel)

private def c8_39_7_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 7 45) 1574 0 [(45, 2833, 446836, 2842, 448325), (47, 2526, 424559, 2534, 424559), (42, 2222, 402806, 2230, 404405), (51, 1963, 380108, 1971, 380108), (44, 1668, 355113, 1676, 356637), (42, 1429, 330876, 1437, 332475), (37, 1217, 309475, 1225, 311296), (42, 1042, 284522, 1050, 286120), (44, 859, 257571, 867, 259095), (39, 687, 229376, 693, 229376), (37, 550, 202069, 557, 203889), (36, 437, 174138, 443, 176010), (40, 341, 144515, 347, 146195), (41, 253, 114688, 258, 114688), (37, 182, 87381, 187, 89201), (52, 132, 61680, 137, 62965), (49, 84, 39594, 88, 40960), (76, 54, 23592, 57, 23592), (120, 27, 9913, 30, 9913), (275, 9, 2391, 12, 2391), (378, 1, 347, 2, 173)] = true := by
  decide +kernel

private theorem C8_39_7_45 : Cl 8 39 50 7 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 45 i) _ _ c8_39_7_45_0) (by decide +kernel)

private def c8_39_8_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 8 5) 1558 0 [(53, 2860, 446148, 2868, 446148), (44, 2500, 422173, 2508, 423697), (53, 2216, 399517, 2224, 399517), (46, 1893, 372827, 1901, 374283), (41, 1631, 350617, 1639, 352256), (49, 1411, 326314, 1419, 327680), (39, 1168, 301810, 1175, 301810), (38, 988, 278085, 995, 278085), (39, 827, 253520, 834, 255245), (38, 676, 226719, 683, 228490), (49, 544, 195242, 551, 196608), (40, 399, 161319, 405, 162999), (42, 300, 129473, 306, 131072), (40, 217, 99144, 223, 102505), (37, 157, 74638, 161, 76458), (53, 114, 54193, 118, 54193), (54, 71, 33386, 75, 34622), (76, 44, 18350, 47, 19223), (140, 22, 7543, 25, 7543), (376, 6, 1398, 9, 1398), (211, 0, 312, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_8_5 : Cl 8 39 50 8 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 5 i) _ _ c8_39_8_5_0) (by decide +kernel)

private def c8_39_8_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 8 15) 1544 0 [(44, 2838, 448083, 2846, 448083), (47, 2537, 425984, 2545, 425984), (46, 2232, 403410, 2240, 403410), (47, 1949, 380393, 1957, 380393), (42, 1677, 356451, 1685, 358050), (46, 1448, 332049, 1456, 333505), (39, 1215, 308709, 1223, 310433), (48, 1031, 281665, 1039, 283059), (44, 825, 252999, 832, 252999), (40, 656, 223494, 663, 225174), (39, 519, 193158, 526, 194883), (39, 405, 163840, 411, 165564), (38, 307, 134614, 313, 136385), (36, 230, 106730, 235, 108602), (44, 171, 80776, 176, 82301), (53, 117, 55453, 121, 55453), (54, 73, 34622, 77, 35859), (90, 44, 17672, 48, 18408), (123, 20, 6983, 23, 7520), (384, 6, 1368, 9, 1368), (201, 0, 327, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_8_15 : Cl 8 39 50 8 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 15 i) _ _ c8_39_8_15_0) (by decide +kernel)

private def c8_39_8_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 8 25) 1531 0 [(52, 2814, 447186, 2822, 445901), (48, 2460, 421103, 2469, 422498), (45, 2151, 397684, 2160, 399173), (45, 1878, 375342, 1887, 376832), (42, 1621, 351656, 1629, 353255), (50, 1395, 327680, 1403, 327680), (40, 1146, 300793, 1154, 302473), (46, 962, 273794, 970, 275251), (36, 771, 247164, 778, 249036), (43, 635, 220013, 642, 220013), (44, 491, 185939, 498, 187463), (40, 367, 154597, 373, 154597), (39, 273, 122448, 279, 124173), (38, 201, 95647, 206, 97418), (50, 145, 68210, 150, 69548), (64, 93, 42650, 97, 42650), (63, 53, 24311, 56, 24311), (87, 30, 12192, 33, 12954), (204, 13, 3874, 16, 3874), (455, 2, 577, 4, 433)] = true := by
  decide +kernel

private theorem C8_39_8_25 : Cl 8 39 50 8 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 25 i) _ _ c8_39_8_25_0) (by decide +kernel)

private def c8_39_8_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 8 35) 1551 0 [(44, 2846, 448083, 2854, 448083), (47, 2545, 425984, 2553, 425984), (41, 2240, 403046, 2248, 404684), (50, 1987, 382516, 1995, 382516), (49, 1696, 356352, 1704, 356352), (39, 1431, 332853, 1438, 332853), (48, 1232, 306764, 1240, 308158), (35, 1008, 281419, 1015, 283346), (46, 857, 257774, 864, 257774), (40, 677, 226855, 684, 228535), (46, 538, 195151, 545, 196608), (37, 402, 163840, 408, 165660), (43, 309, 132632, 315, 134192), (35, 223, 104086, 228, 106014), (38, 168, 81477, 172, 81477), (45, 121, 58088, 125, 59578), (50, 81, 38786, 85, 40124), (84, 51, 21318, 55, 22108), (132, 24, 8504, 27, 8504), (351, 7, 1685, 10, 1685), (251, 0, 262, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_8_35 : Cl 8 39 50 8 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 35 i) _ _ c8_39_8_35_0) (by decide +kernel)

private def c8_39_8_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 8 45) 1537 0 [(48, 2822, 446202, 2831, 447596), (46, 2495, 423799, 2504, 425255), (50, 2198, 401240, 2206, 399903), (47, 1893, 376119, 1901, 376119), (43, 1624, 351085, 1632, 352646), (52, 1393, 326394, 1401, 326394), (38, 1135, 299340, 1143, 301111), (40, 962, 275587, 969, 275587), (35, 794, 250578, 801, 252506), (41, 660, 224460, 667, 224460), (41, 520, 194969, 526, 193331), (42, 399, 163040, 405, 163040), (40, 295, 129391, 301, 131072), (35, 217, 102159, 222, 104086), (36, 163, 80515, 167, 80515), (45, 118, 56599, 123, 58088), (54, 79, 37095, 83, 38332), (69, 48, 21202, 52, 22166), (124, 26, 9590, 29, 9590), (295, 8, 2006, 11, 2006), (316, 1, 416, 2, 208)] = true := by
  decide +kernel

private theorem C8_39_8_45 : Cl 8 39 50 8 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 45 i) _ _ c8_39_8_45_0) (by decide +kernel)

private def c8_39_9_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 9 5) 1519 0 [(51, 2839, 446955, 2847, 446955), (43, 2492, 422863, 2500, 424423), (50, 2214, 401240, 2222, 401240), (47, 1908, 376119, 1916, 376119), (41, 1639, 352256, 1647, 353894), (40, 1418, 331040, 1426, 332721), (37, 1216, 309475, 1224, 311296), (42, 1041, 284522, 1049, 286120), (37, 859, 260323, 866, 260323), (44, 712, 233186, 719, 233186), (35, 556, 204318, 563, 206245), (43, 447, 174762, 453, 174762), (33, 334, 145408, 339, 145408), (36, 260, 117964, 266, 119837), (37, 196, 92842, 200, 92842), (41, 144, 70451, 148, 70451), (55, 100, 47331, 104, 47331), (71, 61, 27150, 64, 27150), (106, 32, 12483, 35, 12483), (228, 12, 3464, 15, 3464), (402, 2, 490, 3, 326)] = true := by
  decide +kernel

private theorem C8_39_9_5 : Cl 8 39 50 9 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 5 i) _ _ c8_39_9_5_0) (by decide +kernel)

private def c8_39_9_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 9 15) 1525 0 [(47, 2848, 447354, 2856, 447354), (45, 2527, 424494, 2536, 425984), (52, 2236, 402211, 2244, 402211), (54, 1917, 374668, 1925, 374668), (40, 1609, 349525, 1617, 351205), (49, 1395, 324949, 1403, 326314), (45, 1152, 297890, 1160, 299380), (38, 948, 272771, 955, 274542), (45, 789, 245760, 796, 245760), (37, 621, 216632, 628, 218453), (39, 498, 187984, 505, 189709), (36, 387, 159158, 393, 161031), (44, 299, 129547, 305, 131072), (43, 213, 98304, 218, 98304), (45, 149, 71493, 153, 71493), (47, 101, 48439, 105, 49864), (57, 66, 30427, 70, 31597), (74, 40, 17057, 43, 17955), (148, 20, 6687, 23, 6687), (416, 5, 1105, 8, 1105), (124, 0, 532, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_9_15 : Cl 8 39 50 9 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 15 i) _ _ c8_39_9_15_0) (by decide +kernel)

private def c8_39_9_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 9 25) 1531 0 [(52, 2857, 445901, 2865, 445901), (43, 2504, 422863, 2512, 424423), (51, 2226, 401080, 2234, 401080), (39, 1915, 377694, 1923, 379418), (40, 1691, 357927, 1698, 357927), (48, 1472, 333257, 1480, 334651), (39, 1228, 308709, 1236, 310433), (40, 1045, 285669, 1052, 287350), (48, 870, 257960, 877, 257960), (39, 682, 227651, 689, 229376), (40, 546, 198288, 553, 199968), (40, 425, 168041, 431, 169721), (35, 322, 138782, 328, 140709), (42, 248, 111890, 253, 111890), (46, 177, 83012, 181, 81555), (44, 120, 57915, 124, 59439), (45, 82, 40215, 85, 40215), (63, 54, 24311, 58, 25368), (87, 31, 12192, 34, 12954), (201, 14, 4259, 17, 4259), (449, 2, 585, 4, 438)] = true := by
  decide +kernel

private theorem C8_39_9_25 : Cl 8 39 50 9 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 25 i) _ _ c8_39_9_25_0) (by decide +kernel)

private def c8_39_9_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 9 35) 1505 0 [(48, 2812, 446202, 2821, 447596), (44, 2486, 425221, 2494, 425221), (42, 2201, 402806, 2209, 402806), (46, 1942, 380108, 1951, 381565), (42, 1676, 358050, 1684, 358050), (49, 1446, 333141, 1454, 333141), (39, 1198, 306984, 1206, 308709), (37, 1016, 285809, 1023, 285809), (45, 854, 257675, 862, 259165), (40, 678, 228535, 685, 230216), (40, 538, 198288, 545, 199968), (34, 418, 170790, 424, 172776), (33, 330, 145408, 335, 145408), (40, 256, 115948, 262, 117628), (42, 186, 87914, 191, 89512), (53, 129, 60494, 134, 61755), (54, 81, 38332, 85, 39568), (80, 49, 20739, 53, 21568), (111, 24, 8936, 27, 9532), (295, 8, 2006, 11, 2006), (291, 1, 451, 2, 225)] = true := by
  decide +kernel

private theorem C8_39_9_35 : Cl 8 39 50 9 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 35 i) _ _ c8_39_9_35_0) (by decide +kernel)

private def c8_39_9_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 9 45) 1511 0 [(48, 2822, 446202, 2831, 447596), (47, 2495, 423134, 2504, 424559), (44, 2192, 400836, 2200, 400836), (41, 1923, 380108, 1931, 380108), (49, 1685, 356352, 1693, 356352), (57, 1419, 327680, 1427, 327680), (40, 1135, 299113, 1143, 300793), (40, 953, 273906, 960, 273906), (39, 786, 248346, 793, 248346), (36, 638, 220949, 645, 222822), (39, 516, 193158, 523, 194883), (37, 402, 163840, 408, 165660), (35, 309, 136854, 315, 138782), (36, 237, 110474, 242, 112347), (41, 176, 83558, 181, 85196), (54, 123, 56880, 128, 58116), (64, 76, 34328, 80, 35368), (83, 42, 17582, 46, 18382), (154, 20, 6853, 23, 6853), (504, 4, 781, 7, 781), (23, 0, 2978, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_9_45 : Cl 8 39 50 9 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 45 i) _ _ c8_39_9_45_0) (by decide +kernel)

private def c8_39_11_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 11 5) 1488 0 [(51, 2860, 446955, 2868, 446955), (52, 2513, 422771, 2521, 422771), (50, 2178, 397228, 2186, 397228), (39, 1876, 374245, 1884, 375969), (44, 1653, 352065, 1661, 353589), (50, 1416, 326342, 1424, 327680), (45, 1167, 299380, 1175, 300869), (39, 962, 274216, 969, 275941), (38, 798, 247974, 805, 249745), (41, 654, 221184, 661, 222822), (37, 516, 192967, 522, 192967), (31, 408, 168209, 413, 168209), (41, 328, 139264, 334, 140902), (43, 241, 109226, 246, 109226), (42, 170, 79921, 175, 81520), (46, 119, 56797, 123, 58254), (54, 79, 37095, 83, 38332), (72, 49, 21229, 52, 21229), (135, 25, 8803, 28, 8803), (351, 7, 1685, 10, 1685), (187, 0, 352, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_11_5 : Cl 8 39 50 11 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 5 i) _ _ c8_39_11_5_0) (by decide +kernel)

private def c8_39_11_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 11 15) 1482 0 [(47, 2848, 447354, 2856, 447354), (45, 2527, 424494, 2536, 425984), (51, 2236, 402391, 2244, 402391), (53, 1923, 375571, 1931, 375571), (38, 1621, 352477, 1628, 352477), (42, 1416, 329278, 1424, 330876), (39, 1205, 306984, 1213, 308709), (35, 1023, 283346, 1030, 285274), (44, 871, 260619, 878, 260619), (36, 697, 232184, 704, 234057), (35, 570, 206245, 576, 208173), (34, 460, 180720, 466, 182706), (36, 366, 153541, 372, 155413), (37, 282, 125610, 287, 125610), (44, 211, 97541, 216, 97541), (48, 146, 68324, 151, 69719), (58, 96, 44840, 100, 44840), (72, 57, 24922, 61, 25845), (96, 30, 11727, 33, 12417), (231, 12, 3419, 15, 3419), (361, 2, 546, 3, 364)] = true := by
  decide +kernel

private theorem C8_39_11_15 : Cl 8 39 50 11 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 15 i) _ _ c8_39_11_15_0) (by decide +kernel)

private def c8_39_11_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 11 25) 1476 0 [(47, 2836, 447354, 2844, 447354), (45, 2515, 424494, 2524, 425984), (46, 2224, 403410, 2232, 403410), (42, 1942, 380428, 1950, 382026), (50, 1698, 357104, 1706, 357104), (43, 1426, 330800, 1434, 332361), (46, 1209, 305834, 1217, 307291), (43, 994, 277747, 1002, 279308), (44, 812, 251475, 819, 251475), (35, 645, 223593, 651, 223593), (40, 525, 194927, 532, 196608), (40, 406, 162999, 413, 166360), (41, 306, 132710, 312, 134348), (38, 223, 102732, 229, 106274), (40, 164, 78979, 168, 78979), (44, 116, 56391, 120, 56391), (64, 78, 35368, 82, 36408), (81, 43, 18022, 47, 18841), (144, 21, 7332, 24, 7332), (418, 5, 1100, 8, 1100), (85, 0, 780, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_11_25 : Cl 8 39 50 11 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 25 i) _ _ c8_39_11_25_0) (by decide +kernel)

private def c8_39_11_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 11 35) 1469 0 [(50, 2823, 445377, 2832, 446714), (52, 2483, 421486, 2492, 422771), (50, 2149, 397228, 2157, 395890), (41, 1847, 373555, 1855, 373555), (44, 1614, 350541, 1622, 350541), (46, 1378, 324767, 1386, 326223), (40, 1150, 300793, 1158, 302473), (46, 966, 273794, 974, 275251), (36, 775, 247164, 782, 249036), (34, 639, 222425, 646, 224411), (41, 524, 194969, 530, 194969), (42, 402, 163040, 408, 163040), (44, 298, 129547, 304, 131072), (41, 212, 98304, 217, 99942), (48, 150, 71113, 155, 72507), (60, 98, 45541, 102, 45541), (72, 57, 24922, 61, 25845), (89, 30, 11915, 33, 12660), (200, 13, 3951, 16, 3951), (393, 2, 668, 4, 501)] = true := by
  decide +kernel

private theorem C8_39_11_35 : Cl 8 39 50 11 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 35 i) _ _ c8_39_11_35_0) (by decide +kernel)

private def c8_39_11_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 11 45) 1462 0 [(51, 2811, 446955, 2819, 445644), (52, 2464, 421486, 2472, 420201), (46, 2130, 396128, 2139, 397585), (50, 1852, 371816, 1861, 373153), (47, 1569, 346201, 1577, 346201), (47, 1321, 320556, 1329, 320556), (39, 1093, 294912, 1100, 294912), (35, 918, 271781, 925, 271781), (36, 773, 247164, 780, 249036), (42, 637, 220584, 644, 220584), (36, 497, 190990, 503, 190990), (42, 392, 161442, 398, 161442), (44, 289, 126499, 295, 128023), (38, 204, 95647, 210, 99189), (50, 148, 69548, 153, 70885), (46, 96, 46603, 100, 48059), (56, 63, 29789, 67, 30980), (85, 37, 15603, 41, 16384), (168, 17, 5494, 20, 5494), (452, 3, 871, 6, 726)] = true := by
  decide +kernel

private theorem C8_39_11_45 : Cl 8 39 50 11 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 45 i) _ _ c8_39_11_45_0) (by decide +kernel)

private def c8_39_12_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 12 5) 1445 0 [(46, 2816, 447101, 2825, 448557), (48, 2502, 423892, 2511, 425286), (46, 2191, 400497, 2200, 401954), (51, 1910, 377487, 1918, 376176), (48, 1617, 349990, 1625, 349990), (40, 1361, 325999, 1369, 325999), (42, 1162, 302104, 1170, 303703), (39, 969, 277665, 976, 277665), (42, 803, 249356, 811, 250954), (44, 643, 220993, 650, 220993), (42, 495, 187017, 502, 188615), (34, 376, 158875, 382, 160861), (40, 293, 129391, 299, 131072), (40, 214, 99144, 220, 102505), (46, 153, 72817, 158, 74274), (45, 103, 50641, 107, 52130), (55, 69, 32768, 72, 32768), (71, 42, 18724, 45, 18724), (113, 22, 8192, 25, 8777), (345, 7, 1714, 10, 1714), (168, 0, 392, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_12_5 : Cl 8 39 50 12 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 5 i) _ _ c8_39_12_5_0) (by decide +kernel)

private def c8_39_12_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 12 15) 1458 0 [(48, 2837, 446202, 2846, 447596), (52, 2510, 422771, 2518, 422771), (50, 2175, 398565, 2183, 398565), (42, 1872, 374034, 1880, 375633), (49, 1632, 350890, 1640, 350890), (48, 1370, 323496, 1378, 324891), (48, 1133, 295609, 1141, 297003), (43, 917, 268385, 924, 268385), (37, 742, 240298, 749, 242119), (34, 607, 216467, 613, 216467), (36, 495, 189118, 501, 189118), (41, 391, 160563, 397, 160563), (38, 292, 129300, 297, 129300), (44, 217, 100590, 222, 100590), (45, 150, 71493, 155, 72983), (60, 101, 46652, 105, 46652), (59, 59, 27118, 63, 28248), (82, 35, 14563, 38, 15372), (182, 16, 5069, 19, 5069), (420, 3, 782, 5, 625)] = true := by
  decide +kernel

private theorem C8_39_12_15 : Cl 8 39 50 12 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 15 i) _ _ c8_39_12_15_0) (by decide +kernel)

private def c8_39_12_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 12 25) 1470 0 [(47, 2857, 447354, 2865, 447354), (44, 2537, 425221, 2545, 426746), (54, 2251, 401871, 2259, 401871), (45, 1921, 376832, 1928, 376832), (39, 1663, 355274, 1670, 355274), (45, 1451, 332148, 1459, 333637), (41, 1223, 308019, 1231, 309657), (38, 1031, 283398, 1038, 285170), (47, 866, 257869, 873, 257869), (44, 682, 227089, 688, 225565), (42, 530, 195009, 537, 196608), (31, 407, 168209, 412, 168209), (43, 327, 138873, 333, 140434), (37, 237, 109226, 242, 111047), (48, 175, 80874, 180, 82268), (54, 116, 54407, 120, 54407), (58, 72, 33342, 76, 34492), (85, 42, 17164, 46, 17944), (123, 20, 6983, 23, 7520), (374, 6, 1405, 9, 1405), (131, 0, 504, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_12_25 : Cl 8 39 50 12 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 25 i) _ _ c8_39_12_25_0) (by decide +kernel)

private def c8_39_12_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 12 35) 1451 0 [(51, 2823, 445644, 2832, 446955), (52, 2476, 420201, 2485, 421486), (46, 2142, 396128, 2151, 397585), (40, 1865, 374731, 1873, 376411), (49, 1636, 352256, 1644, 352256), (52, 1373, 323824, 1381, 323824), (47, 1117, 294912, 1124, 293487), (45, 906, 266612, 913, 265122), (44, 724, 236234, 731, 236234), (40, 566, 205010, 573, 206690), (34, 442, 176748, 448, 178734), (32, 351, 152212, 356, 152212), (36, 277, 125454, 282, 125454), (43, 208, 96743, 213, 96743), (48, 145, 69719, 149, 68324), (58, 95, 44840, 99, 44840), (63, 56, 25368, 60, 26425), (87, 32, 12954, 35, 13716), (198, 14, 4324, 17, 4324), (386, 2, 680, 4, 510)] = true := by
  decide +kernel

private theorem C8_39_12_35 : Cl 8 39 50 12 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 35 i) _ _ c8_39_12_35_0) (by decide +kernel)

private def c8_39_12_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 12 45) 1463 0 [(47, 2844, 447354, 2852, 447354), (45, 2523, 424494, 2532, 425984), (47, 2232, 403188, 2240, 403188), (44, 1944, 379499, 1952, 381023), (48, 1689, 355567, 1697, 355567), (48, 1429, 330468, 1436, 329074), (48, 1187, 301186, 1195, 302581), (37, 967, 274887, 974, 276707), (43, 811, 251221, 818, 251221), (34, 648, 224411, 654, 224411), (43, 531, 195047, 538, 196608), (39, 404, 163840, 410, 165564), (48, 306, 129677, 312, 131072), (39, 212, 98304, 217, 100028), (38, 153, 74392, 158, 76163), (54, 110, 51934, 114, 51934), (55, 69, 32768, 72, 32768), (77, 42, 18108, 45, 18108), (122, 21, 7582, 24, 8124), (384, 6, 1368, 9, 1368), (123, 0, 537, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_12_45 : Cl 8 39 50 12 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 45 i) _ _ c8_39_12_45_0) (by decide +kernel)

private def c8_39_13_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 13 5) 1447 0 [(44, 2850, 448083, 2858, 448083), (49, 2549, 425984, 2557, 425984), (44, 2231, 402360, 2239, 403884), (52, 1960, 379080, 1968, 379080), (47, 1660, 353324, 1668, 353324), (47, 1407, 327680, 1414, 327680), (40, 1172, 302473, 1180, 304154), (38, 988, 278085, 995, 279856), (46, 826, 251949, 833, 251949), (41, 650, 221184, 657, 222822), (36, 512, 192863, 518, 192863), (41, 406, 163840, 412, 163840), (45, 304, 131072, 309, 131072), (43, 215, 98304, 220, 99864), (35, 150, 73246, 155, 75173), (53, 111, 52932, 115, 52932), (64, 69, 31207, 73, 32247), (78, 39, 16171, 42, 17022), (142, 19, 6507, 22, 6507), (334, 5, 1180, 8, 1377), (128, 0, 516, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_13_5 : Cl 8 39 50 13 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 5 i) _ _ c8_39_13_5_0) (by decide +kernel)

private def c8_39_13_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 13 15) 1435 0 [(46, 2826, 447101, 2835, 448557), (51, 2512, 423362, 2521, 424673), (45, 2182, 399173, 2191, 400663), (49, 1908, 376832, 1916, 376832), (49, 1627, 350890, 1635, 350890), (51, 1365, 323747, 1373, 323747), (39, 1114, 296636, 1122, 298361), (36, 937, 271506, 945, 273378), (43, 788, 248100, 795, 248100), (36, 626, 219077, 633, 220949), (38, 506, 191294, 512, 191294), (42, 395, 161442, 401, 161442), (39, 292, 129347, 298, 131072), (40, 216, 100824, 221, 102505), (50, 154, 72223, 159, 73560), (47, 100, 48439, 104, 49864), (55, 66, 31554, 69, 31554), (74, 40, 17057, 43, 17955), (142, 20, 6971, 23, 6971), (397, 5, 1158, 8, 1158), (66, 0, 1008, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_13_15 : Cl 8 39 50 13 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 15 i) _ _ c8_39_13_15_0) (by decide +kernel)

private def c8_39_13_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 13 25) 1453 0 [(47, 2857, 447354, 2865, 447354), (44, 2537, 425221, 2545, 426746), (54, 2251, 401871, 2259, 401871), (43, 1920, 376051, 1928, 377612), (40, 1674, 356246, 1681, 356246), (47, 1456, 331954, 1464, 333378), (48, 1218, 305369, 1226, 306764), (42, 995, 278128, 1002, 278128), (36, 818, 254654, 824, 254654), (41, 678, 226099, 685, 227737), (44, 536, 195083, 543, 196608), (37, 406, 163840, 412, 165660), (40, 313, 134432, 319, 136113), (44, 231, 105162, 236, 105162), (43, 161, 76458, 166, 78019), (55, 111, 52186, 115, 52186), (60, 68, 31101, 72, 32212), (85, 40, 16384, 43, 16384), (158, 18, 5843, 21, 5843), (442, 4, 891, 7, 891), (3, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_13_25 : Cl 8 39 50 13 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 25 i) _ _ c8_39_13_25_0) (by decide +kernel)

private def c8_39_13_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 13 35) 1441 0 [(45, 2834, 446836, 2843, 448325), (43, 2528, 425984, 2536, 427544), (50, 2248, 403915, 2256, 403915), (47, 1940, 378969, 1948, 378969), (41, 1669, 355532, 1677, 357171), (51, 1446, 331612, 1454, 331612), (42, 1188, 303703, 1196, 305301), (47, 993, 276390, 1001, 277815), (44, 795, 248427, 802, 248427), (37, 629, 218453, 636, 220273), (37, 506, 191146, 512, 191146), (40, 398, 162999, 404, 162999), (44, 299, 129547, 305, 131072), (41, 213, 98304, 218, 99942), (38, 152, 74392, 156, 76163), (44, 109, 53343, 113, 54867), (52, 73, 34695, 77, 35980), (86, 45, 18504, 49, 19275), (124, 21, 7459, 24, 7992), (374, 6, 1405, 9, 1405), (114, 0, 579, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_13_35 : Cl 8 39 50 13 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 35 i) _ _ c8_39_13_35_0) (by decide +kernel)

private def c8_39_13_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 13 45) 1428 0 [(49, 2811, 447829, 2819, 446464), (48, 2477, 422498, 2486, 423892), (42, 2168, 399609, 2176, 401208), (52, 1911, 376510, 1919, 376510), (43, 1613, 351085, 1621, 351085), (49, 1382, 326314, 1390, 326314), (35, 1140, 302622, 1147, 302622), (38, 979, 279856, 986, 279856), (39, 816, 253520, 824, 255245), (38, 666, 226719, 673, 228490), (38, 534, 198379, 541, 200150), (33, 420, 172032, 426, 172032), (38, 333, 143470, 339, 145241), (42, 250, 113489, 256, 115087), (37, 178, 85560, 183, 87381), (43, 130, 63975, 134, 63975), (60, 88, 41098, 92, 41098), (84, 51, 22108, 54, 21318), (100, 24, 9267, 27, 9929), (268, 9, 2454, 12, 2454), (252, 1, 522, 2, 261)] = true := by
  decide +kernel

private theorem C8_39_13_45 : Cl 8 39 50 13 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 45 i) _ _ c8_39_13_45_0) (by decide +kernel)

private def c8_39_14_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 14 5) 1413 0 [(43, 2816, 447829, 2825, 449389), (44, 2522, 426746, 2531, 428270), (46, 2236, 404866, 2244, 404866), (42, 1952, 382026, 1960, 382026), (48, 1707, 359750, 1715, 359750), (50, 1444, 333029, 1452, 333029), (42, 1191, 305301, 1199, 306900), (41, 995, 280166, 1003, 281804), (45, 819, 251717, 827, 253207), (41, 647, 222822, 654, 222822), (41, 508, 191692, 515, 193331), (36, 389, 161031, 395, 162903), (31, 300, 135441, 306, 137625), (34, 237, 111212, 242, 113198), (31, 180, 89565, 184, 89565), (54, 137, 64299, 142, 65536), (49, 85, 40960, 89, 42325), (59, 55, 25988, 58, 25988), (86, 31, 13107, 35, 13878), (198, 14, 4324, 17, 4324), (352, 2, 746, 4, 560)] = true := by
  decide +kernel

private theorem C8_39_14_5 : Cl 8 39 50 14 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 5 i) _ _ c8_39_14_5_0) (by decide +kernel)

private def c8_39_14_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 14 15) 1420 0 [(43, 2826, 447829, 2835, 449389), (44, 2532, 426746, 2541, 428270), (46, 2246, 404866, 2254, 404866), (43, 1962, 382293, 1970, 382293), (46, 1711, 359719, 1719, 359719), (50, 1459, 334367, 1467, 334367), (44, 1205, 306342, 1213, 307866), (44, 999, 278909, 1007, 280433), (44, 812, 251475, 819, 251475), (37, 644, 222094, 651, 223914), (39, 519, 194883, 525, 194883), (44, 403, 163077, 409, 163077), (40, 294, 129391, 300, 131072), (33, 216, 102400, 221, 104448), (39, 164, 79333, 169, 81057), (45, 117, 56599, 121, 56599), (52, 78, 37265, 82, 38550), (74, 48, 20648, 52, 21546), (112, 25, 9446, 28, 9446), (325, 8, 2022, 11, 2022), (176, 0, 374, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_14_15 : Cl 8 39 50 14 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 15 i) _ _ c8_39_14_15_0) (by decide +kernel)

private def c8_39_14_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 14 25) 1426 0 [(44, 2836, 448083, 2844, 448083), (47, 2536, 425984, 2544, 427408), (50, 2230, 402578, 2238, 402578), (42, 1924, 378830, 1932, 380428), (50, 1681, 355766, 1689, 355766), (52, 1410, 326394, 1418, 327680), (37, 1152, 302193, 1159, 302193), (41, 981, 276889, 989, 278528), (43, 808, 251221, 815, 251221), (34, 645, 224411, 651, 224411), (42, 528, 195009, 535, 196608), (37, 404, 163840, 410, 165660), (37, 311, 136533, 317, 138353), (33, 235, 110592, 240, 112640), (38, 180, 86790, 184, 86790), (48, 129, 61352, 134, 62747), (51, 85, 40632, 88, 40632), (76, 53, 22719, 57, 23592), (95, 27, 10457, 30, 11155), (226, 11, 3203, 14, 3203), (303, 2, 651, 3, 434)] = true := by
  decide +kernel

private theorem C8_39_14_25 : Cl 8 39 50 14 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 25 i) _ _ c8_39_14_25_0) (by decide +kernel)

private def c8_39_14_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 14 35) 1431 0 [(52, 2845, 445901, 2853, 445901), (46, 2492, 422343, 2500, 422343), (52, 2195, 398356, 2203, 398356), (42, 1880, 374034, 1888, 375633), (48, 1640, 351384, 1648, 351384), (43, 1383, 326119, 1391, 327680), (48, 1169, 299792, 1177, 301186), (36, 950, 275251, 957, 273378), (38, 800, 249745, 807, 251516), (34, 656, 226397, 662, 226397), (47, 538, 195183, 545, 196608), (32, 399, 164897, 405, 167011), (43, 318, 135753, 324, 137313), (40, 229, 104185, 235, 107546), (48, 165, 76691, 170, 78085), (58, 109, 50589, 113, 50589), (55, 65, 30340, 69, 31554), (74, 40, 17057, 43, 17955), (155, 20, 6808, 23, 6808), (437, 4, 901, 7, 901), (3, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_14_35 : Cl 8 39 50 14 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 35 i) _ _ c8_39_14_35_0) (by decide +kernel)

private def c8_39_14_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 14 45) 1437 0 [(55, 2854, 445402, 2862, 445402), (53, 2481, 419682, 2489, 419682), (55, 2142, 393216, 2150, 393216), (44, 1813, 367306, 1821, 368830), (42, 1567, 345262, 1574, 345262), (48, 1345, 319313, 1353, 320708), (43, 1111, 293351, 1119, 294912), (47, 919, 266418, 926, 266418), (36, 729, 237802, 736, 239674), (39, 598, 210405, 605, 212129), (43, 473, 181004, 479, 181004), (41, 355, 147456, 361, 149094), (42, 263, 118284, 268, 118284), (38, 189, 90333, 193, 90333), (49, 136, 64170, 141, 65536), (51, 89, 41943, 93, 43253), (67, 56, 24824, 60, 25817), (86, 31, 12336, 34, 13107), (195, 14, 4391, 17, 4391), (363, 2, 724, 4, 543)] = true := by
  decide +kernel

private theorem C8_39_14_45 : Cl 8 39 50 14 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 45 i) _ _ c8_39_14_45_0) (by decide +kernel)

private def c8_39_16_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 16 5) 1393 0 [(48, 2827, 446202, 2836, 447596), (46, 2500, 423799, 2509, 425255), (41, 2203, 401408, 2211, 403046), (48, 1951, 380666, 1959, 380666), (39, 1673, 356998, 1681, 358723), (50, 1460, 334367, 1468, 334367), (42, 1206, 306900, 1213, 306900), (43, 1009, 280868, 1017, 282428), (43, 825, 254342, 832, 254342), (41, 659, 224460, 666, 224460), (41, 519, 194969, 525, 193331), (40, 398, 162999, 404, 162999), (45, 299, 129582, 305, 131072), (41, 211, 98304, 216, 99942), (37, 149, 72817, 154, 74638), (56, 108, 51237, 112, 51237), (55, 66, 31554, 69, 31554), (76, 40, 17476, 43, 17476), (117, 20, 7344, 23, 7909), (360, 6, 1460, 9, 1460), (84, 0, 789, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_16_5 : Cl 8 39 50 16 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 5 i) _ _ c8_39_16_5_0) (by decide +kernel)

private def c8_39_16_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 16 15) 1386 0 [(52, 2815, 447186, 2823, 445901), (44, 2461, 422173, 2470, 423697), (51, 2177, 398458, 2186, 399769), (43, 1867, 374491, 1876, 376051), (41, 1622, 352256, 1630, 353894), (53, 1401, 327680, 1409, 327680), (42, 1137, 298908, 1145, 300506), (39, 946, 274216, 953, 274216), (38, 783, 247974, 790, 249745), (41, 639, 221184, 646, 221184), (41, 501, 190054, 508, 191692), (33, 383, 159744, 389, 161792), (41, 302, 132710, 308, 134348), (34, 220, 105254, 225, 105254), (40, 166, 80659, 170, 80659), (46, 117, 56797, 121, 56797), (45, 78, 38725, 81, 38725), (63, 51, 23254, 55, 24311), (97, 29, 11605, 32, 11605), (231, 11, 3134, 14, 3134), (271, 2, 728, 3, 485)] = true := by
  decide +kernel

private theorem C8_39_16_15 : Cl 8 39 50 16 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 15 i) _ _ c8_39_16_15_0) (by decide +kernel)

private def c8_39_16_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 16 25) 1410 0 [(53, 2857, 446148, 2865, 446148), (44, 2497, 422173, 2505, 423697), (52, 2213, 399641, 2221, 399641), (39, 1898, 377694, 1905, 377694), (42, 1673, 354853, 1681, 356451), (46, 1445, 330592, 1453, 332049), (41, 1213, 306380, 1221, 308019), (40, 1022, 282308, 1029, 283989), (47, 849, 255020, 856, 255020), (34, 667, 226397, 674, 228383), (35, 549, 200463, 556, 202390), (41, 442, 173670, 448, 173670), (33, 335, 145408, 340, 145408), (34, 262, 119156, 267, 121142), (34, 201, 97311, 205, 97311), (38, 151, 72620, 155, 74392), (57, 108, 50322, 112, 50322), (53, 66, 31507, 69, 31507), (67, 41, 17873, 44, 18866), (134, 22, 7884, 25, 7884), (355, 6, 1481, 9, 1481), (91, 0, 728, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_16_25 : Cl 8 39 50 16 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 25 i) _ _ c8_39_16_25_0) (by decide +kernel)

private def c8_39_16_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 16 35) 1404 0 [(47, 2845, 447354, 2853, 447354), (45, 2525, 424494, 2533, 425984), (47, 2233, 403188, 2241, 403188), (44, 1945, 379499, 1953, 381023), (50, 1690, 355766, 1698, 355766), (38, 1420, 331222, 1427, 331222), (48, 1227, 306764, 1235, 308158), (38, 1003, 279856, 1010, 281627), (46, 840, 254862, 847, 254862), (39, 662, 224202, 669, 225926), (41, 529, 194969, 535, 194969), (35, 407, 165767, 413, 167695), (43, 318, 135753, 324, 137313), (38, 230, 106274, 235, 108045), (47, 168, 78358, 173, 79782), (54, 112, 53170, 116, 53170), (64, 69, 31207, 73, 32247), (82, 39, 16181, 42, 16990), (168, 18, 5886, 21, 5886), (390, 4, 1010, 6, 842)] = true := by
  decide +kernel

private theorem C8_39_16_35 : Cl 8 39 50 16 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 35 i) _ _ c8_39_16_35_0) (by decide +kernel)

private def c8_39_16_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 16 45) 1398 0 [(47, 2833, 447354, 2841, 447354), (44, 2513, 425221, 2521, 425221), (39, 2228, 403563, 2236, 405288), (48, 1987, 383455, 1995, 383455), (46, 1707, 358263, 1715, 359719), (38, 1455, 334764, 1463, 336536), (36, 1262, 316445, 1269, 316445), (44, 1088, 291101, 1096, 292625), (50, 893, 262144, 900, 262144), (37, 694, 231196, 701, 233016), (40, 563, 203329, 570, 205010), (39, 439, 174187, 445, 174187), (33, 337, 147456, 342, 147456), (36, 263, 119837, 268, 119837), (44, 197, 91445, 202, 92969), (52, 136, 64250, 140, 64250), (49, 86, 40960, 90, 42325), (80, 55, 24057, 58, 23227), (94, 27, 10570, 30, 11275), (225, 11, 3218, 14, 3218), (277, 2, 712, 3, 474)] = true := by
  decide +kernel

private theorem C8_39_16_45 : Cl 8 39 50 16 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 45 i) _ _ c8_39_16_45_0) (by decide +kernel)

private def c8_39_17_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 17 5) 1381 0 [(48, 2827, 446202, 2836, 447596), (46, 2500, 423799, 2509, 425255), (42, 2203, 402806, 2211, 402806), (48, 1945, 380666, 1953, 380666), (48, 1667, 355567, 1675, 355567), (52, 1407, 327680, 1415, 327680), (40, 1148, 300793, 1156, 302473), (40, 965, 275587, 972, 275587), (37, 797, 251221, 804, 251221), (41, 655, 222822, 662, 224460), (38, 515, 193065, 522, 194836), (34, 404, 166818, 410, 168804), (36, 317, 138561, 323, 140434), (34, 242, 113198, 247, 115184), (41, 183, 86835, 188, 88473), (48, 129, 61352, 133, 61352), (48, 85, 41831, 88, 41831), (62, 54, 24710, 58, 25784), (96, 31, 12417, 34, 12417), (226, 12, 3495, 15, 3495), (276, 2, 714, 3, 476)] = true := by
  decide +kernel

private theorem C8_39_17_5 : Cl 8 39 50 17 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 5 i) _ _ c8_39_17_5_0) (by decide +kernel)

private def c8_39_17_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 17 15) 1393 0 [(51, 2848, 446955, 2856, 446955), (50, 2501, 422640, 2509, 422640), (47, 2179, 398914, 2187, 398914), (44, 1894, 374926, 1902, 376450), (44, 1642, 352065, 1650, 353589), (48, 1405, 326285, 1413, 327680), (46, 1166, 300009, 1174, 301465), (45, 956, 272570, 963, 272570), (46, 769, 241755, 776, 241755), (40, 600, 211731, 606, 211731), (41, 471, 181862, 477, 181862), (40, 358, 149556, 364, 151236), (41, 267, 119603, 272, 119603), (40, 193, 90742, 198, 92422), (51, 137, 64225, 142, 65536), (51, 88, 41943, 92, 43253), (76, 55, 23592, 59, 24466), (104, 28, 10816, 31, 10816), (264, 10, 2741, 13, 2741), (224, 1, 587, 2, 293)] = true := by
  decide +kernel

private theorem C8_39_17_15 : Cl 8 39 50 17 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 15 i) _ _ c8_39_17_15_0) (by decide +kernel)

private def c8_39_17_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 17 25) 1374 0 [(48, 2813, 446202, 2822, 447596), (47, 2486, 423134, 2495, 424559), (44, 2183, 400836, 2191, 400836), (44, 1913, 377975, 1922, 379499), (39, 1660, 356998, 1668, 358723), (48, 1447, 333257, 1455, 333257), (49, 1203, 305834, 1211, 305834), (42, 975, 276529, 983, 278128), (37, 798, 251221, 805, 251221), (42, 656, 223781, 663, 223781), (40, 513, 193247, 520, 194927), (35, 396, 163840, 402, 165767), (40, 308, 134432, 314, 136113), (43, 226, 104545, 231, 104545), (37, 159, 78279, 163, 78279), (44, 115, 56391, 119, 57915), (48, 77, 37648, 81, 39042), (84, 49, 20529, 53, 21318), (108, 23, 8574, 26, 9187), (273, 8, 2168, 11, 2168), (182, 1, 724, 2, 362)] = true := by
  decide +kernel

private theorem C8_39_17_25 : Cl 8 39 50 17 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 25 i) _ _ c8_39_17_25_0) (by decide +kernel)

private def c8_39_17_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 17 35) 1386 0 [(44, 2835, 448083, 2843, 448083), (47, 2534, 425984, 2542, 425984), (42, 2229, 402806, 2237, 404405), (50, 1970, 381178, 1978, 381178), (42, 1680, 356451, 1688, 358050), (38, 1451, 334764, 1459, 336536), (38, 1258, 315281, 1265, 315281), (44, 1075, 289577, 1083, 291101), (48, 881, 260749, 888, 260749), (41, 691, 229376, 698, 231014), (36, 548, 202225, 554, 202225), (36, 437, 174138, 443, 176010), (40, 341, 144515, 347, 146195), (39, 253, 115550, 258, 115550), (41, 185, 86835, 190, 88473), (43, 131, 63975, 135, 63975), (59, 89, 41807, 93, 41807), (76, 52, 22719, 56, 23592), (94, 26, 10570, 29, 10570), (198, 11, 3326, 14, 3659), (290, 2, 680, 3, 453)] = true := by
  decide +kernel

private theorem C8_39_17_35 : Cl 8 39 50 17 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 35 i) _ _ c8_39_17_35_0) (by decide +kernel)

private def c8_39_17_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 17 45) 1398 0 [(52, 2854, 445901, 2862, 445901), (46, 2501, 422343, 2509, 423799), (54, 2204, 398162, 2212, 398162), (39, 1878, 375969, 1885, 375969), (48, 1654, 351384, 1662, 352778), (52, 1396, 323824, 1404, 325109), (41, 1140, 298188, 1147, 298188), (49, 953, 270336, 960, 270336), (34, 753, 244270, 759, 244270), (36, 626, 217205, 633, 219077), (36, 507, 190990, 513, 192863), (34, 402, 164832, 408, 166818), (39, 316, 136245, 322, 137970), (36, 236, 108602, 241, 110474), (44, 176, 82301, 181, 83825), (51, 121, 57671, 125, 57671), (45, 78, 38725, 81, 38725), (80, 51, 21568, 55, 22398), (112, 25, 9446, 28, 9446), (228, 9, 2598, 12, 2887), (242, 1, 543, 2, 271)] = true := by
  decide +kernel

private theorem C8_39_17_45 : Cl 8 39 50 17 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 45 i) _ _ c8_39_17_45_0) (by decide +kernel)

private def c8_39_18_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 18 5) 1376 0 [(44, 2839, 448083, 2847, 448083), (47, 2538, 427408, 2546, 425984), (44, 2233, 403884, 2241, 403884), (42, 1962, 382026, 1970, 383625), (48, 1717, 359750, 1725, 359750), (40, 1454, 334401, 1462, 336082), (42, 1250, 311695, 1258, 313294), (42, 1050, 286120, 1058, 287719), (40, 867, 260463, 874, 260463), (44, 708, 233186, 715, 233186), (38, 552, 201921, 559, 203692), (36, 436, 174138, 442, 176010), (40, 340, 144515, 346, 146195), (43, 252, 113907, 257, 113907), (38, 179, 86790, 183, 86790), (44, 129, 62487, 133, 62487), (57, 87, 40960, 91, 40960), (79, 52, 22685, 55, 22685), (130, 25, 9144, 28, 9144), (331, 7, 1787, 10, 1787), (107, 0, 618, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_18_5 : Cl 8 39 50 18 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 5 i) _ _ c8_39_18_5_0) (by decide +kernel)

private def c8_39_18_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 18 15) 1363 0 [(52, 2815, 447186, 2823, 445901), (52, 2461, 421486, 2469, 420201), (43, 2127, 396336, 2136, 397897), (43, 1867, 374491, 1876, 376051), (40, 1622, 352886, 1630, 354566), (54, 1406, 327680, 1414, 327680), (39, 1137, 300085, 1145, 301810), (38, 959, 276313, 966, 276313), (39, 798, 250071, 806, 251796), (40, 649, 221814, 657, 225174), (38, 513, 193065, 520, 194836), (33, 402, 165888, 408, 167936), (32, 318, 141642, 324, 143756), (35, 249, 115651, 255, 117579), (38, 188, 90333, 192, 90333), (50, 135, 64198, 140, 65536), (50, 87, 41461, 91, 42799), (76, 55, 24466, 58, 23592), (117, 27, 10169, 30, 10169), (255, 9, 2580, 12, 2580), (199, 1, 661, 2, 330)] = true := by
  decide +kernel

private theorem C8_39_18_15 : Cl 8 39 50 18 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 15 i) _ _ c8_39_18_15_0) (by decide +kernel)

private def c8_39_18_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 18 25) 1381 0 [(44, 2847, 448083, 2855, 448083), (47, 2546, 425984, 2554, 425984), (46, 2241, 403410, 2249, 403410), (43, 1958, 380732, 1966, 382293), (49, 1708, 357717, 1716, 357717), (41, 1441, 332595, 1449, 334233), (39, 1233, 310433, 1241, 312158), (39, 1048, 286288, 1056, 288013), (46, 878, 260687, 885, 260687), (36, 696, 232184, 703, 234057), (44, 568, 202704, 575, 204228), (35, 433, 173477, 439, 175405), (34, 341, 146959, 346, 146959), (37, 265, 120149, 270, 120149), (40, 197, 92422, 202, 94102), (55, 140, 64322, 145, 65536), (54, 87, 40805, 91, 42041), (79, 53, 22685, 57, 23525), (94, 26, 10570, 29, 10570), (198, 11, 3326, 14, 3659), (281, 2, 702, 3, 468)] = true := by
  decide +kernel

private theorem C8_39_18_25 : Cl 8 39 50 18 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 25 i) _ _ c8_39_18_25_0) (by decide +kernel)

private def c8_39_18_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 18 35) 1369 0 [(48, 2823, 446202, 2832, 447596), (52, 2496, 422771, 2504, 421486), (51, 2161, 397148, 2169, 397148), (41, 1853, 373555, 1861, 375193), (51, 1619, 349962, 1627, 349962), (51, 1347, 321126, 1355, 321126), (48, 1098, 292820, 1105, 291426), (49, 884, 260778, 892, 262144), (35, 690, 231303, 697, 233231), (41, 566, 204800, 573, 206438), (41, 438, 173670, 444, 173670), (40, 330, 141154, 336, 142834), (42, 244, 111890, 249, 111890), (38, 173, 83248, 178, 85019), (43, 125, 60854, 129, 60854), (49, 85, 40960, 89, 42325), (63, 55, 25368, 58, 25368), (89, 31, 12660, 34, 13405), (200, 13, 3951, 16, 3951), (297, 2, 885, 4, 664)] = true := by
  decide +kernel

private theorem C8_39_18_35 : Cl 8 39 50 18 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 35 i) _ _ c8_39_18_35_0) (by decide +kernel)

private def c8_39_18_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 18 45) 1386 0 [(52, 2854, 445901, 2862, 445901), (46, 2501, 422343, 2509, 423799), (54, 2204, 398162, 2212, 398162), (37, 1877, 375011, 1885, 376832), (39, 1666, 355274, 1673, 355274), (48, 1454, 331863, 1462, 333257), (41, 1211, 306380, 1219, 308019), (40, 1020, 282308, 1027, 282308), (39, 848, 256970, 855, 258694), (40, 695, 230216, 702, 231896), (38, 555, 201921, 561, 201921), (42, 438, 172631, 444, 172631), (43, 328, 138873, 334, 140434), (46, 237, 106313, 242, 106313), (38, 164, 79705, 168, 79705), (45, 118, 56599, 122, 58088), (56, 79, 36938, 83, 38130), (71, 47, 20597, 51, 21533), (129, 25, 9216, 28, 9216), (338, 7, 1750, 10, 1750), (104, 0, 636, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_18_45 : Cl 8 39 50 18 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 45 i) _ _ c8_39_18_45_0) (by decide +kernel)

private def c8_39_19_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 19 5) 1371 0 [(47, 2849, 447354, 2857, 447354), (47, 2528, 424559, 2537, 425984), (53, 2224, 400777, 2232, 400777), (43, 1901, 376051, 1909, 377612), (39, 1655, 355274, 1662, 355274), (42, 1443, 332475, 1451, 334073), (40, 1230, 309195, 1238, 310875), (43, 1041, 283989, 1049, 285549), (39, 855, 258694, 862, 258694), (35, 701, 233231, 708, 235158), (36, 577, 207842, 583, 207842), (35, 463, 181187, 469, 183115), (37, 366, 152917, 372, 154737), (37, 279, 123790, 285, 125610), (41, 209, 96665, 214, 98304), (47, 148, 69810, 153, 71234), (48, 99, 47409, 103, 48803), (64, 64, 29127, 68, 30167), (85, 36, 14823, 39, 15603), (180, 16, 5125, 19, 5125), (333, 3, 986, 5, 789)] = true := by
  decide +kernel

private theorem C8_39_19_5 : Cl 8 39 50 19 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 5 i) _ _ c8_39_19_5_0) (by decide +kernel)

private def c8_39_19_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 19 15) 1376 0 [(47, 2858, 447354, 2866, 447354), (44, 2538, 425221, 2546, 426746), (53, 2252, 402038, 2260, 402038), (44, 1928, 377975, 1935, 377975), (42, 1674, 354853, 1682, 356451), (47, 1446, 330529, 1454, 331954), (43, 1209, 305834, 1217, 307395), (46, 1009, 279620, 1016, 279620), (46, 813, 249036, 820, 249036), (42, 639, 218986, 645, 218986), (41, 499, 188416, 505, 188416), (40, 382, 156278, 388, 157958), (36, 287, 127327, 292, 127327), (38, 217, 100960, 222, 102732), (42, 158, 75126, 163, 76725), (56, 110, 51237, 114, 51237), (70, 67, 30393, 70, 29443), (75, 36, 15055, 39, 15941), (161, 18, 6144, 21, 6144), (363, 4, 1086, 6, 905)] = true := by
  decide +kernel

private theorem C8_39_19_15 : Cl 8 39 50 19 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 15 i) _ _ c8_39_19_15_0) (by decide +kernel)

private def c8_39_19_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 19 25) 1353 0 [(45, 2814, 448325, 2822, 448325), (47, 2507, 425984, 2515, 425984), (44, 2201, 402360, 2210, 403884), (50, 1931, 378503, 1940, 379841), (42, 1643, 354853, 1651, 354853), (39, 1416, 332853, 1424, 332853), (48, 1218, 308158, 1226, 308158), (43, 993, 279308, 1001, 280868), (43, 810, 252781, 817, 251221), (44, 645, 220993, 652, 220993), (35, 497, 190825, 504, 192752), (35, 396, 163840, 402, 165767), (35, 308, 136854, 314, 138782), (40, 235, 109226, 241, 110907), (38, 170, 83248, 174, 83248), (47, 121, 58412, 126, 59837), (51, 80, 38010, 84, 39321), (75, 50, 22140, 53, 22140), (119, 25, 9441, 28, 9441), (295, 8, 2229, 11, 2229), (138, 0, 478, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_19_25 : Cl 8 39 50 19 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 25 i) _ _ c8_39_19_25_0) (by decide +kernel)

private def c8_39_19_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 19 35) 1359 0 [(48, 2823, 446202, 2832, 447596), (52, 2496, 422771, 2504, 421486), (51, 2161, 397148, 2169, 397148), (39, 1853, 374245, 1861, 374245), (52, 1630, 350810, 1638, 350810), (52, 1352, 321254, 1360, 321254), (48, 1098, 292820, 1105, 291426), (49, 884, 260778, 892, 262144), (37, 690, 231196, 697, 233016), (40, 559, 203329, 566, 205010), (35, 436, 175405, 442, 177332), (34, 343, 148945, 348, 148945), (35, 266, 121434, 271, 121434), (45, 201, 93835, 206, 93835), (53, 137, 64275, 142, 65536), (56, 85, 39321, 90, 41704), (83, 51, 21578, 55, 22378), (95, 24, 9760, 27, 9760), (196, 10, 3024, 13, 3360), (259, 2, 762, 3, 508)] = true := by
  decide +kernel

private theorem C8_39_19_35 : Cl 8 39 50 19 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 35 i) _ _ c8_39_19_35_0) (by decide +kernel)

private def c8_39_19_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 19 45) 1364 0 [(47, 2833, 447354, 2841, 447354), (45, 2512, 424494, 2521, 425984), (49, 2221, 401408, 2229, 401408), (50, 1921, 377166, 1929, 377166), (48, 1634, 351384, 1642, 351384), (42, 1377, 326081, 1385, 327680), (40, 1168, 302473, 1176, 304154), (38, 984, 278085, 991, 279856), (43, 822, 252781, 829, 252781), (32, 658, 228318, 664, 228318), (39, 546, 200057, 553, 201781), (36, 428, 172266, 434, 174138), (35, 334, 144564, 339, 144564), (37, 256, 116508, 262, 118328), (41, 191, 90112, 195, 90112), (48, 135, 64141, 139, 64141), (51, 88, 41943, 92, 43253), (75, 55, 23911, 59, 24797), (110, 28, 10822, 31, 10822), (223, 10, 2952, 13, 2952), (235, 1, 840, 3, 560)] = true := by
  decide +kernel

private theorem C8_39_19_45 : Cl 8 39 50 19 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 45 i) _ _ c8_39_19_45_0) (by decide +kernel)

private def c8_39_21_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 21 5) 1351 0 [(47, 2849, 447354, 2857, 447354), (47, 2528, 424559, 2537, 425984), (52, 2224, 400926, 2232, 400926), (53, 1906, 374311, 1914, 374311), (42, 1604, 348459, 1612, 350058), (48, 1380, 323496, 1388, 324891), (39, 1144, 300085, 1151, 300085), (40, 966, 275587, 973, 275587), (40, 798, 248700, 805, 250381), (34, 647, 224411, 653, 224411), (42, 530, 195009, 537, 196608), (39, 406, 163840, 412, 165564), (36, 308, 134816, 314, 136689), (44, 234, 106686, 239, 106686), (38, 164, 79705, 168, 79705), (43, 117, 56173, 122, 57734), (49, 80, 38229, 84, 39594), (80, 51, 21568, 55, 22398), (104, 25, 9544, 28, 10180), (260, 9, 2530, 12, 2530), (174, 1, 757, 2, 378)] = true := by
  decide +kernel

private theorem C8_39_21_5 : Cl 8 39 50 21 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 5 i) _ _ c8_39_21_5_0) (by decide +kernel)

private def c8_39_21_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 21 15) 1346 0 [(44, 2837, 448083, 2845, 448083), (47, 2537, 425984, 2545, 427408), (51, 2231, 402391, 2239, 402391), (44, 1919, 377975, 1927, 379499), (50, 1665, 354429, 1673, 354429), (46, 1395, 326223, 1403, 327680), (38, 1166, 302882, 1174, 304653), (47, 990, 276390, 998, 277815), (45, 792, 247249, 799, 247249), (36, 624, 219077, 630, 219077), (37, 504, 191146, 510, 191146), (40, 396, 161319, 402, 162999), (42, 297, 129473, 303, 131072), (38, 214, 99189, 220, 102732), (40, 157, 75618, 161, 75618), (43, 111, 54613, 115, 56173), (50, 75, 36111, 79, 37449), (88, 47, 19585, 51, 20338), (142, 21, 7436, 24, 7436), (374, 5, 1229, 8, 1229), (4, 0, 21845, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_21_15 : Cl 8 39 50 21 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 15 i) _ _ c8_39_21_15_0) (by decide +kernel)

private def c8_39_21_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 21 25) 1339 0 [(51, 2824, 445644, 2833, 446955), (50, 2477, 421302, 2486, 422640), (50, 2156, 397228, 2164, 397228), (41, 1854, 373555, 1862, 375193), (46, 1620, 350981, 1628, 350981), (46, 1374, 326223, 1382, 326223), (45, 1146, 299380, 1153, 297890), (42, 941, 271734, 948, 271734), (42, 767, 244561, 774, 244561), (33, 611, 217088, 618, 219136), (39, 501, 189709, 508, 191434), (36, 389, 161031, 395, 162903), (46, 300, 129615, 306, 131072), (39, 210, 98304, 215, 100028), (40, 151, 73938, 156, 75618), (43, 107, 53052, 111, 53052), (51, 73, 35389, 76, 35389), (70, 45, 19945, 49, 20895), (100, 24, 9267, 27, 9929), (255, 9, 2580, 12, 2580), (174, 1, 757, 2, 378)] = true := by
  decide +kernel

private theorem C8_39_21_25 : Cl 8 39 50 21 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 25 i) _ _ c8_39_21_25_0) (by decide +kernel)

private def c8_39_21_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 21 35) 1333 0 [(51, 2812, 446955, 2820, 445644), (49, 2465, 421888, 2473, 421888), (42, 2150, 399609, 2158, 399609), (44, 1894, 376450, 1903, 377975), (49, 1641, 352256, 1649, 352256), (49, 1378, 326314, 1386, 326314), (37, 1135, 300373, 1143, 302193), (44, 965, 274336, 973, 275860), (37, 781, 249400, 788, 249400), (37, 641, 222094, 648, 223914), (40, 515, 193247, 522, 194927), (35, 398, 163840, 404, 165767), (30, 311, 140111, 316, 140111), (34, 247, 115184, 252, 117170), (43, 187, 88941, 192, 88941), (47, 129, 62686, 133, 62686), (49, 85, 40960, 89, 42325), (72, 54, 23999, 58, 24922), (96, 28, 11037, 31, 11727), (220, 11, 3291, 14, 3291), (228, 2, 866, 3, 577)] = true := by
  decide +kernel

private theorem C8_39_21_35 : Cl 8 39 50 21 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 35 i) _ _ c8_39_21_35_0) (by decide +kernel)

private def c8_39_21_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 21 45) 1356 0 [(47, 2854, 447354, 2862, 447354), (44, 2534, 425221, 2542, 426746), (53, 2248, 402038, 2256, 402038), (49, 1924, 376832, 1932, 376832), (40, 1643, 352886, 1651, 354566), (54, 1427, 326443, 1435, 327680), (38, 1159, 301111, 1166, 302882), (43, 984, 276187, 991, 276187), (41, 803, 249036, 810, 250675), (41, 647, 219545, 654, 221184), (38, 510, 191294, 516, 193065), (40, 399, 161319, 405, 162999), (43, 300, 129511, 306, 131072), (37, 216, 100124, 221, 101944), (48, 159, 75296, 163, 73902), (55, 105, 49758, 109, 49758), (64, 64, 29127, 68, 30167), (86, 36, 14649, 39, 15420), (178, 16, 5183, 19, 5183), (317, 3, 1036, 5, 829)] = true := by
  decide +kernel

private theorem C8_39_21_45 : Cl 8 39 50 21 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 45 i) _ _ c8_39_21_45_0) (by decide +kernel)

private def c8_39_22_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 22 5) 1337 0 [(46, 2838, 447101, 2847, 448557), (43, 2525, 425984, 2533, 427544), (51, 2245, 403701, 2253, 403701), (41, 1932, 380108, 1940, 380108), (49, 1694, 356352, 1702, 356352), (37, 1428, 333141, 1436, 334961), (38, 1240, 311738, 1248, 313510), (39, 1060, 289738, 1067, 289738), (49, 887, 260778, 895, 262144), (41, 693, 229376, 700, 231014), (41, 549, 201523, 555, 199884), (42, 424, 169434, 430, 169434), (43, 316, 135753, 322, 137313), (38, 228, 106274, 233, 108045), (40, 167, 80659, 171, 80659), (43, 118, 57734, 122, 57734), (55, 80, 37622, 84, 38836), (82, 48, 20227, 52, 21036), (108, 23, 8574, 26, 9187), (295, 8, 2229, 11, 2229), (116, 0, 569, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_22_5 : Cl 8 39 50 22 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 5 i) _ _ c8_39_22_5_0) (by decide +kernel)

private def c8_39_22_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 22 15) 1348 0 [(53, 2858, 446148, 2866, 446148), (52, 2498, 421486, 2506, 421486), (62, 2163, 392141, 2172, 393216), (42, 1793, 366042, 1801, 367640), (50, 1558, 341054, 1566, 342392), (43, 1298, 316757, 1305, 316757), (39, 1091, 291462, 1098, 293187), (46, 917, 266513, 924, 266513), (40, 731, 236937, 738, 238618), (38, 587, 209006, 593, 209006), (42, 465, 177426, 472, 180623), (36, 351, 147924, 357, 149796), (41, 270, 121241, 275, 121241), (35, 196, 94448, 200, 94448), (43, 146, 70217, 150, 70217), (55, 100, 47331, 104, 47331), (71, 61, 27150, 64, 27150), (104, 32, 12725, 35, 12725), (216, 12, 3657, 15, 3657), (240, 2, 822, 3, 548)] = true := by
  decide +kernel

private theorem C8_39_22_15 : Cl 8 39 50 22 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 15 i) _ _ c8_39_22_15_0) (by decide +kernel)

private def c8_39_22_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 22 25) 1331 0 [(48, 2824, 446202, 2833, 447596), (47, 2497, 423134, 2506, 424559), (42, 2194, 401208, 2202, 402806), (50, 1936, 378503, 1944, 378503), (40, 1648, 354566, 1656, 356246), (47, 1431, 331954, 1439, 331954), (36, 1195, 308955, 1202, 308955), (40, 1025, 283989, 1033, 285669), (40, 852, 258783, 859, 258783), (47, 694, 229376, 701, 229376), (44, 530, 195083, 537, 196608), (37, 400, 163840, 406, 165660), (33, 308, 137216, 313, 137216), (35, 239, 111796, 244, 113724), (42, 179, 84717, 184, 86315), (43, 125, 60854, 129, 60854), (58, 85, 40241, 89, 40241), (83, 50, 21578, 53, 20779), (126, 23, 8388, 26, 8388), (270, 7, 1949, 10, 2192), (123, 0, 537, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_22_25 : Cl 8 39 50 22 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 25 i) _ _ c8_39_22_25_0) (by decide +kernel)

private def c8_39_22_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 22 35) 1342 0 [(50, 2845, 446714, 2853, 446714), (44, 2505, 423697, 2513, 425221), (49, 2220, 401408, 2228, 401408), (43, 1921, 377612, 1929, 379172), (38, 1674, 357791, 1681, 357791), (48, 1466, 333257, 1474, 334651), (39, 1222, 308709, 1230, 310433), (40, 1039, 285669, 1046, 285669), (39, 865, 260419, 872, 262144), (35, 710, 235158, 717, 237086), (37, 585, 209351, 591, 209351), (36, 467, 181628, 473, 183500), (35, 367, 154202, 373, 156129), (35, 285, 127216, 290, 127216), (44, 217, 100590, 222, 100590), (36, 151, 73025, 155, 74898), (55, 110, 52186, 114, 52186), (60, 67, 31101, 71, 32212), (82, 39, 16181, 42, 16990), (163, 18, 6068, 21, 6068), (334, 4, 1180, 6, 984)] = true := by
  decide +kernel

private theorem C8_39_22_35 : Cl 8 39 50 22 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 35 i) _ _ c8_39_22_35_0) (by decide +kernel)

private def c8_39_22_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 22 45) 1324 0 [(48, 2810, 446202, 2819, 447596), (48, 2483, 422498, 2492, 423892), (48, 2173, 398793, 2182, 400187), (43, 1881, 376051, 1890, 377612), (41, 1635, 353894, 1643, 353894), (56, 1413, 327680, 1421, 327680), (37, 1134, 300373, 1142, 302193), (46, 964, 273794, 972, 275251), (39, 772, 246622, 779, 246622), (40, 625, 216772, 633, 220133), (44, 492, 185939, 499, 187463), (40, 368, 154597, 374, 154597), (40, 274, 122669, 280, 124350), (47, 199, 92605, 204, 92605), (47, 133, 64111, 138, 65536), (47, 88, 42740, 92, 44165), (55, 58, 27913, 61, 27913), (75, 35, 15055, 38, 15941), (142, 17, 6042, 20, 6042), (330, 4, 995, 7, 1195), (11, 0, 6553, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_22_45 : Cl 8 39 50 22 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 45 i) _ _ c8_39_22_45_0) (by decide +kernel)

private def c8_39_23_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 23 5) 1322 0 [(43, 2827, 447829, 2836, 449389), (44, 2533, 426746, 2542, 428270), (44, 2247, 405408, 2255, 405408), (50, 1974, 381178, 1983, 382516), (51, 1683, 355205, 1691, 355205), (53, 1407, 327680, 1415, 327680), (35, 1144, 302622, 1151, 302622), (36, 983, 280868, 990, 280868), (36, 829, 256526, 836, 256526), (43, 688, 229376, 695, 229376), (42, 538, 198206, 545, 199804), (34, 412, 168804, 418, 170790), (42, 324, 139064, 330, 140662), (38, 236, 109817, 241, 109817), (42, 172, 81520, 177, 83118), (45, 120, 58088, 124, 58088), (48, 80, 39042, 84, 40437), (71, 51, 22469, 55, 23405), (94, 27, 10570, 30, 11275), (214, 11, 3384, 14, 3384), (217, 2, 910, 3, 606)] = true := by
  decide +kernel

private theorem C8_39_23_5 : Cl 8 39 50 23 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 5 i) _ _ c8_39_23_5_0) (by decide +kernel)

private def c8_39_23_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 23 15) 1339 0 [(53, 2858, 446148, 2866, 446148), (49, 2498, 421888, 2506, 421888), (54, 2183, 396925, 2191, 396925), (43, 1857, 371370, 1864, 371370), (40, 1614, 351205, 1621, 351205), (47, 1400, 326255, 1407, 326255), (39, 1166, 301810, 1173, 301810), (38, 987, 278085, 994, 279856), (37, 825, 253041, 832, 254862), (37, 683, 229376, 689, 229376), (38, 553, 201921, 560, 203692), (34, 436, 172776, 443, 176748), (37, 347, 147456, 352, 147456), (35, 264, 119506, 269, 121434), (34, 201, 97311, 205, 97311), (38, 151, 72620, 155, 74392), (55, 108, 50972, 112, 50972), (65, 66, 29696, 70, 30720), (81, 37, 15564, 40, 16384), (178, 17, 5553, 20, 5553), (307, 3, 1070, 5, 856)] = true := by
  decide +kernel

private theorem C8_39_23_15 : Cl 8 39 50 23 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 15 i) _ _ c8_39_23_15_0) (by decide +kernel)

private def c8_39_23_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 23 25) 1328 0 [(44, 2836, 448083, 2844, 448083), (47, 2535, 425984, 2543, 425984), (42, 2230, 402806, 2238, 404405), (48, 1971, 382060, 1979, 382060), (50, 1692, 357104, 1700, 357104), (38, 1421, 331222, 1428, 331222), (40, 1229, 310875, 1236, 310875), (41, 1039, 285081, 1047, 286720), (38, 861, 260372, 868, 260372), (44, 710, 233186, 717, 233186), (42, 554, 201403, 561, 203001), (33, 426, 172032, 432, 174080), (40, 339, 144515, 345, 146195), (42, 251, 113489, 256, 113489), (38, 179, 85019, 184, 86790), (51, 129, 61603, 133, 61603), (47, 82, 39891, 86, 41316), (71, 53, 23405, 57, 24341), (96, 28, 11037, 31, 11727), (220, 11, 3291, 14, 3291), (216, 2, 914, 3, 609)] = true := by
  decide +kernel

private theorem C8_39_23_25 : Cl 8 39 50 23 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 25 i) _ _ c8_39_23_25_0) (by decide +kernel)

private def c8_39_23_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 23 35) 1316 0 [(52, 2812, 447186, 2820, 445901), (48, 2458, 421103, 2467, 422498), (49, 2149, 395946, 2158, 397312), (47, 1853, 373270, 1861, 371845), (46, 1586, 348068, 1594, 348068), (46, 1342, 323310, 1350, 323310), (35, 1116, 298767, 1124, 300694), (40, 957, 275587, 964, 275587), (40, 789, 248700, 796, 248700), (40, 637, 220133, 644, 221814), (43, 502, 188806, 509, 190366), (34, 379, 158875, 385, 160861), (44, 296, 129547, 302, 131072), (39, 210, 98304, 215, 100028), (44, 151, 73156, 156, 74680), (60, 102, 47763, 106, 47763), (64, 59, 27046, 63, 28086), (88, 33, 13559, 36, 14312), (173, 14, 4572, 17, 4572), (284, 3, 926, 5, 926)] = true := by
  decide +kernel

private theorem C8_39_23_35 : Cl 8 39 50 23 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 35 i) _ _ c8_39_23_35_0) (by decide +kernel)

private def c8_39_23_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 23 45) 1333 0 [(44, 2844, 448083, 2852, 448083), (50, 2543, 425315, 2551, 425315), (52, 2219, 400926, 2227, 400926), (43, 1902, 376051, 1910, 377612), (41, 1655, 353894, 1663, 355532), (49, 1433, 329045, 1441, 330410), (45, 1187, 302359, 1195, 303848), (38, 980, 278085, 987, 278085), (35, 819, 254433, 826, 256361), (39, 684, 229376, 690, 229376), (36, 548, 202225, 554, 202225), (40, 437, 173082, 443, 173082), (42, 332, 142261, 337, 140662), (44, 242, 109734, 247, 109734), (40, 169, 80659, 174, 82340), (48, 120, 57169, 124, 58564), (52, 78, 37265, 82, 38550), (74, 48, 20648, 52, 21546), (103, 25, 9637, 28, 10280), (260, 9, 2530, 12, 2530), (158, 1, 834, 2, 417)] = true := by
  decide +kernel

private theorem C8_39_23_45 : Cl 8 39 50 23 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 45 i) _ _ c8_39_23_45_0) (by decide +kernel)

private def c8_39_24_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g8 50 24 5) 1314 0 [(43, 2827, 447829, 2836, 449389), (46, 2533, 426712, 2542, 428168), (52, 2234, 403496, 2242, 402211), (44, 1915, 377975, 1923, 377975), (50, 1661, 354429, 1669, 354429), (50, 1391, 326342, 1399, 326342), (36, 1143, 301465, 1151, 303338), (47, 977, 274966, 985, 276390), (45, 780, 245760, 787, 245760), (35, 613, 217810, 619, 217810), (43, 496, 187245, 503, 188806), (41, 374, 155648, 380, 155648), (39, 277, 124173, 283, 125898), (36, 204, 97367, 209, 99240), (49, 150, 70997, 155, 72362), (48, 98, 47409, 102, 48803), (56, 63, 29789, 67, 30980), (78, 38, 16171, 41, 17022), (161, 18, 6144, 21, 6144), (315, 4, 1252, 6, 1043)] = true := by
  decide +kernel

private theorem C8_39_24_5 : Cl 8 39 50 24 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 5 i) _ _ c8_39_24_5_0) (by decide +kernel)

private def c8_39_24_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g8 50 24 15) 1320 0 [(50, 2837, 446714, 2845, 446714), (46, 2497, 423799, 2505, 423799), (48, 2199, 400187, 2207, 400187), (42, 1907, 377231, 1915, 378830), (50, 1665, 354429, 1673, 354429), (46, 1395, 326223, 1403, 327680), (40, 1166, 302473, 1174, 304154), (41, 981, 276889, 989, 278528), (44, 808, 249951, 815, 249951), (36, 641, 220949, 648, 222822), (38, 519, 194836, 526, 196608), (34, 407, 166818, 413, 168804), (42, 320, 137465, 326, 139064), (40, 232, 105865, 238, 109226), (49, 167, 77824, 172, 79189), (56, 109, 51237, 113, 51237), (64, 66, 30167, 70, 31207), (81, 37, 15564, 40, 16384), (162, 17, 5698, 20, 5698), (311, 4, 1268, 6, 1057)] = true := by
  decide +kernel

private theorem C8_39_24_15 : Cl 8 39 50 24 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 15 i) _ _ c8_39_24_15_0) (by decide +kernel)

private def c8_39_24_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g8 50 24 25) 1326 0 [(47, 2846, 447354, 2854, 447354), (45, 2525, 424494, 2534, 425984), (50, 2234, 402578, 2242, 402578), (44, 1928, 377975, 1936, 379499), (38, 1675, 357791, 1682, 357791), (48, 1467, 333257, 1475, 334651), (47, 1223, 307734, 1230, 306309), (34, 1004, 282003, 1011, 283989), (46, 857, 257774, 864, 257774), (40, 677, 226855, 684, 228535), (46, 538, 195151, 545, 196608), (40, 401, 161319, 408, 164680), (45, 302, 129582, 308, 131072), (35, 214, 100231, 219, 102159), (45, 160, 75962, 164, 75962), (55, 108, 50972, 112, 50972), (69, 66, 29876, 69, 28912), (98, 35, 14188, 38, 14188), (173, 14, 4572, 17, 4572), (281, 3, 936, 5, 936)] = true := by
  decide +kernel

private theorem C8_39_24_25 : Cl 8 39 50 24 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 25 i) _ _ c8_39_24_25_0) (by decide +kernel)

private def c8_39_24_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g8 50 24 35) 1331 0 [(55, 2855, 445402, 2863, 445402), (52, 2482, 420201, 2490, 420201), (57, 2149, 393216, 2157, 393216), (40, 1808, 368009, 1816, 369690), (50, 1583, 343729, 1591, 345067), (38, 1321, 320595, 1328, 320595), (42, 1136, 297309, 1143, 297309), (47, 945, 269267, 952, 269267), (35, 753, 242868, 759, 242868), (38, 623, 216091, 630, 217862), (36, 498, 189118, 504, 190990), (33, 395, 163840, 400, 163840), (36, 313, 136689, 318, 138561), (33, 238, 110592, 243, 112640), (38, 182, 86790, 187, 88562), (45, 131, 62557, 136, 64046), (62, 88, 39751, 92, 40825), (67, 51, 22838, 54, 22838), (94, 28, 11275, 31, 11979), (245, 11, 3223, 14, 3223), (188, 1, 700, 2, 350)] = true := by
  decide +kernel

private theorem C8_39_24_35 : Cl 8 39 50 24 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 35 i) _ _ c8_39_24_35_0) (by decide +kernel)

private def c8_39_24_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g8 50 24 45) 1308 0 [(48, 2810, 446202, 2819, 447596), (44, 2483, 423697, 2492, 425221), (44, 2199, 402360, 2207, 402360), (43, 1928, 379172, 1937, 380732), (43, 1679, 357327, 1687, 357327), (42, 1445, 334073, 1453, 335672), (47, 1230, 309158, 1238, 309158), (39, 1009, 282839, 1017, 284564), (41, 841, 257228, 848, 257228), (44, 680, 228613, 687, 228613), (43, 527, 195047, 534, 196608), (37, 400, 163840, 406, 165660), (34, 307, 137029, 313, 139015), (40, 236, 109226, 242, 110907), (42, 170, 81520, 175, 83118), (50, 118, 57511, 122, 57511), (54, 75, 35859, 79, 37095), (88, 45, 18832, 49, 19585), (147, 20, 7182, 23, 7182), (335, 4, 1177, 7, 1177), (3, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C8_39_24_45 : Cl 8 39 50 24 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 45 i) _ _ c8_39_24_45_0) (by decide +kernel)

theorem r8_39 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 38 ≤ pr 8 a d)
    (h2 : pr 8 a d < 10 ^ 39) : ¬ IsPalindrome (pr 8 a d) := by
  refine fin_sound (L := 39) (by decide) hm8 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 50 = 5 ∨ d % 50 = 15 ∨ d % 50 = 25 ∨ d % 50 = 35 ∨ d % 50 = 45 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv <;> rw [hu, hv]
  · exact C8_39_1_5
  · exact C8_39_1_15
  · exact C8_39_1_25
  · exact C8_39_1_35
  · exact C8_39_1_45
  · exact C8_39_2_5
  · exact C8_39_2_15
  · exact C8_39_2_25
  · exact C8_39_2_35
  · exact C8_39_2_45
  · exact C8_39_3_5
  · exact C8_39_3_15
  · exact C8_39_3_25
  · exact C8_39_3_35
  · exact C8_39_3_45
  · exact C8_39_4_5
  · exact C8_39_4_15
  · exact C8_39_4_25
  · exact C8_39_4_35
  · exact C8_39_4_45
  · exact C8_39_6_5
  · exact C8_39_6_15
  · exact C8_39_6_25
  · exact C8_39_6_35
  · exact C8_39_6_45
  · exact C8_39_7_5
  · exact C8_39_7_15
  · exact C8_39_7_25
  · exact C8_39_7_35
  · exact C8_39_7_45
  · exact C8_39_8_5
  · exact C8_39_8_15
  · exact C8_39_8_25
  · exact C8_39_8_35
  · exact C8_39_8_45
  · exact C8_39_9_5
  · exact C8_39_9_15
  · exact C8_39_9_25
  · exact C8_39_9_35
  · exact C8_39_9_45
  · exact C8_39_11_5
  · exact C8_39_11_15
  · exact C8_39_11_25
  · exact C8_39_11_35
  · exact C8_39_11_45
  · exact C8_39_12_5
  · exact C8_39_12_15
  · exact C8_39_12_25
  · exact C8_39_12_35
  · exact C8_39_12_45
  · exact C8_39_13_5
  · exact C8_39_13_15
  · exact C8_39_13_25
  · exact C8_39_13_35
  · exact C8_39_13_45
  · exact C8_39_14_5
  · exact C8_39_14_15
  · exact C8_39_14_25
  · exact C8_39_14_35
  · exact C8_39_14_45
  · exact C8_39_16_5
  · exact C8_39_16_15
  · exact C8_39_16_25
  · exact C8_39_16_35
  · exact C8_39_16_45
  · exact C8_39_17_5
  · exact C8_39_17_15
  · exact C8_39_17_25
  · exact C8_39_17_35
  · exact C8_39_17_45
  · exact C8_39_18_5
  · exact C8_39_18_15
  · exact C8_39_18_25
  · exact C8_39_18_35
  · exact C8_39_18_45
  · exact C8_39_19_5
  · exact C8_39_19_15
  · exact C8_39_19_25
  · exact C8_39_19_35
  · exact C8_39_19_45
  · exact C8_39_21_5
  · exact C8_39_21_15
  · exact C8_39_21_25
  · exact C8_39_21_35
  · exact C8_39_21_45
  · exact C8_39_22_5
  · exact C8_39_22_15
  · exact C8_39_22_25
  · exact C8_39_22_35
  · exact C8_39_22_45
  · exact C8_39_23_5
  · exact C8_39_23_15
  · exact C8_39_23_25
  · exact C8_39_23_35
  · exact C8_39_23_45
  · exact C8_39_24_5
  · exact C8_39_24_15
  · exact C8_39_24_25
  · exact C8_39_24_35
  · exact C8_39_24_45

def h9 (x y : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (x) (Nat.add x (Nat.mul 7 y))) (Nat.add x (Nat.mul 12 y))) (Nat.add x (Nat.mul 15 y))

def g9 (a d : ℕ) : ℕ := Nat.mul (h9 (Nat.mul a (Nat.add a (Nat.mul 8 d))) (Nat.mul d d)) (Nat.add a (Nat.mul 4 d))

theorem e9 (a d : ℕ) : g9 a d = pr 9 a d := by
  simp only [g9, h9, pr, Nat.mul_eq, Nat.add_eq]
  ring

theorem hm9 : Hm 9 50 := by
  unfold Hm
  decide +kernel

private def c9_38_1_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g9 50 1 5) 284 0 [(15, 634, 505563, 637, 505563), (20, 519, 458752, 522, 458752), (15, 380, 407259, 383, 407259), (16, 288, 358263, 291, 358263), (17, 201, 294912, 204, 294912), (16, 125, 227191, 128, 227191), (14, 70, 151236, 73, 156278), (15, 38, 93622, 40, 93622), (24, 17, 37042, 19, 37042), (53, 4, 6301, 6, 6301), (79, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_1_5 : Cl 9 38 50 1 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 5 i) _ _ c9_38_1_5_0) (by decide +kernel)

private def c9_38_1_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g9 50 1 15) 282 0 [(15, 628, 505563, 631, 505563), (19, 513, 458752, 516, 458752), (17, 381, 405504, 384, 405504), (14, 277, 352886, 280, 352886), (17, 201, 299008, 204, 294912), (15, 125, 229376, 128, 229376), (14, 73, 161319, 76, 161319), (17, 39, 90112, 42, 94208), (22, 16, 37449, 18, 37449), (55, 4, 6068, 6, 6068), (77, 0, 862, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_1_15 : Cl 9 38 50 1 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 15 i) _ _ c9_38_1_15_0) (by decide +kernel)

private def c9_38_1_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g9 50 1 25) 285 0 [(18, 633, 501157, 636, 501157), (18, 496, 451041, 499, 451041), (21, 373, 393216, 376, 393216), (18, 248, 327680, 251, 327680), (17, 158, 258048, 162, 262144), (15, 92, 187245, 95, 187245), (14, 50, 115948, 53, 120989), (17, 25, 61440, 28, 65536), (29, 10, 21065, 12, 21065), (118, 1, 1680, 3, 1120)] = true := by
  decide +kernel

private theorem C9_38_1_25 : Cl 9 38 50 1 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 25 i) _ _ c9_38_1_25_0) (by decide +kernel)

private def c9_38_1_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g9 50 1 35) 282 0 [(18, 627, 501157, 630, 501157), (19, 490, 447829, 493, 447829), (20, 361, 389766, 364, 389766), (17, 243, 327680, 246, 327680), (17, 158, 258048, 162, 262144), (13, 92, 191146, 95, 191146), (13, 55, 131072, 57, 131072), (17, 29, 69632, 32, 73728), (27, 11, 22685, 14, 25206), (78, 2, 2553, 4, 2553), (43, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_1_35 : Cl 9 38 50 1 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 35 i) _ _ c9_38_1_35_0) (by decide +kernel)

private def c9_38_1_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g9 50 1 45) 285 0 [(18, 632, 501157, 635, 501157), (19, 495, 447829, 498, 447829), (19, 365, 389575, 369, 393216), (20, 252, 324230, 256, 327680), (15, 154, 257462, 157, 257462), (15, 95, 191926, 98, 191926), (15, 52, 117028, 55, 121709), (19, 25, 58254, 28, 61895), (30, 9, 18078, 11, 18078), (115, 1, 1149, 3, 1149)] = true := by
  decide +kernel

private theorem C9_38_1_45 : Cl 9 38 50 1 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 45 i) _ _ c9_38_1_45_0) (by decide +kernel)

private def c9_38_2_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 29000000000000000000000000000000000000 30000000000000000000000000000000000000 (Fd g9 50 2 5) 236 0 [(17, 579, 499712, 583, 499712), (16, 450, 450013, 454, 450013), (20, 341, 393216, 345, 393216), (17, 222, 323584, 226, 323584), (15, 139, 257462, 142, 252781), (14, 81, 181484, 84, 181484), (14, 43, 110907, 46, 110907), (17, 20, 53248, 22, 53248), (31, 7, 15291, 9, 15291), (75, 1, 1771, 2, 885)] = true := by
  decide +kernel

private theorem C9_38_2_5 : Cl 9 38 50 2 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 5 i) _ _ c9_38_2_5_0) (by decide +kernel)

private def c9_38_2_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 25000000000000000000000000000000000000 26000000000000000000000000000000000000 (Fd g9 50 2 15) 232 0 [(17, 568, 499712, 573, 499712), (17, 439, 446464, 443, 442368), (18, 324, 389360, 328, 389360), (17, 218, 323584, 222, 323584), (14, 135, 257102, 139, 257102), (14, 81, 181484, 85, 186525), (13, 43, 114688, 46, 114688), (22, 20, 49932, 23, 49932), (42, 5, 9590, 7, 9590), (58, 0, 1149, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_2_15 : Cl 9 38 50 2 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 15 i) _ _ c9_38_2_15_0) (by decide +kernel)

private def c9_38_2_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 21000000000000000000000000000000000000 22000000000000000000000000000000000000 (Fd g9 50 2 25) 227 0 [(19, 555, 491520, 560, 495160), (18, 412, 435621, 417, 435621), (17, 293, 372736, 298, 376832), (14, 197, 317597, 201, 312556), (14, 130, 252061, 134, 252061), (11, 77, 183500, 81, 190054), (14, 46, 120989, 50, 126030), (17, 21, 57344, 24, 57344), (31, 7, 15291, 9, 15291), (72, 1, 1846, 2, 923)] = true := by
  decide +kernel

private theorem C9_38_2_25 : Cl 9 38 50 2 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 25 i) _ _ c9_38_2_25_0) (by decide +kernel)

private def c9_38_2_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 27000000000000000000000000000000000000 28000000000000000000000000000000000000 (Fd g9 50 2 35) 233 0 [(17, 570, 499712, 574, 499712), (17, 441, 446464, 445, 442368), (18, 326, 389360, 330, 385505), (17, 220, 323584, 224, 323584), (14, 137, 257102, 141, 257102), (12, 83, 190650, 86, 190650), (14, 49, 126030, 52, 126030), (17, 23, 61440, 26, 61440), (26, 8, 18350, 10, 18350), (81, 1, 2457, 3, 1638)] = true := by
  decide +kernel

private theorem C9_38_2_35 : Cl 9 38 50 2 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 35 i) _ _ c9_38_2_35_0) (by decide +kernel)

private def c9_38_2_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 23000000000000000000000000000000000000 24000000000000000000000000000000000000 (Fd g9 50 2 45) 229 0 [(18, 558, 497302, 563, 497302), (17, 422, 438272, 427, 438272), (19, 308, 378652, 313, 378652), (16, 199, 310203, 204, 314572), (14, 124, 241979, 128, 241979), (12, 73, 178734, 76, 172776), (13, 41, 109226, 44, 109226), (18, 20, 53970, 22, 50115), (33, 6, 12288, 8, 12288), (69, 1, 1927, 2, 963)] = true := by
  decide +kernel

private theorem C9_38_2_45 : Cl 9 38 50 2 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 45 i) _ _ c9_38_2_45_0) (by decide +kernel)

private def c9_38_3_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 88000000000000000000000000000000000000 89000000000000000000000000000000000000 (Fd g9 50 3 5) 257 0 [(19, 655, 498801, 658, 498801), (18, 511, 451041, 514, 451041), (15, 387, 402578, 390, 402578), (17, 296, 356352, 299, 356352), (18, 204, 292984, 207, 292984), (16, 124, 222822, 127, 222822), (14, 71, 151236, 74, 156278), (15, 39, 93622, 41, 93622), (22, 18, 40569, 20, 40569), (49, 5, 8192, 7, 8192), (54, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_3_5 : Cl 9 38 50 3 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 5 i) _ _ c9_38_3_5_0) (by decide +kernel)

private def c9_38_3_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 84000000000000000000000000000000000000 85000000000000000000000000000000000000 (Fd g9 50 3 15) 255 0 [(20, 650, 496693, 653, 496693), (18, 499, 447186, 502, 447186), (20, 377, 393216, 380, 393216), (21, 257, 324403, 261, 327680), (15, 154, 252781, 157, 257462), (16, 96, 187869, 99, 187869), (15, 51, 117028, 54, 121709), (17, 25, 61440, 27, 61440), (30, 10, 20338, 12, 20338), (83, 1, 1598, 3, 1598)] = true := by
  decide +kernel

private theorem C9_38_3_15 : Cl 9 38 50 3 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 15 i) _ _ c9_38_3_15_0) (by decide +kernel)

private def c9_38_3_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 80000000000000000000000000000000000000 81000000000000000000000000000000000000 (Fd g9 50 3 25) 254 0 [(19, 645, 498801, 648, 498801), (19, 501, 447829, 504, 447829), (19, 371, 389575, 375, 393216), (21, 258, 324403, 262, 327680), (15, 155, 257462, 158, 257462), (15, 97, 191926, 99, 191926), (14, 54, 126030, 56, 126030), (19, 28, 65536, 30, 65536), (30, 10, 20338, 12, 20338), (83, 1, 2397, 3, 1598)] = true := by
  decide +kernel

private theorem C9_38_3_25 : Cl 9 38 50 3 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 25 i) _ _ c9_38_3_25_0) (by decide +kernel)

private def c9_38_3_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 86000000000000000000000000000000000000 87000000000000000000000000000000000000 (Fd g9 50 3 35) 256 0 [(18, 649, 501157, 652, 501157), (18, 512, 451041, 515, 451041), (22, 388, 393216, 391, 393216), (20, 256, 324230, 260, 327680), (15, 158, 257462, 161, 257462), (16, 99, 192238, 102, 192238), (16, 53, 117964, 56, 122333), (17, 25, 61440, 27, 61440), (30, 10, 20338, 12, 20338), (84, 1, 2368, 3, 1579)] = true := by
  decide +kernel

private theorem C9_38_3_35 : Cl 9 38 50 3 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 35 i) _ _ c9_38_3_35_0) (by decide +kernel)

private def c9_38_3_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 82000000000000000000000000000000000000 83000000000000000000000000000000000000 (Fd g9 50 3 45) 254 0 [(18, 644, 501157, 647, 501157), (19, 507, 447829, 510, 447829), (21, 378, 393216, 380, 389939), (19, 252, 324039, 256, 327680), (16, 159, 257774, 162, 257774), (13, 97, 196608, 99, 196608), (16, 58, 126702, 61, 131072), (19, 28, 65536, 30, 65536), (30, 10, 20338, 12, 20338), (83, 1, 1598, 3, 1598)] = true := by
  decide +kernel

private theorem C9_38_3_45 : Cl 9 38 50 3 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 45 i) _ _ c9_38_3_45_0) (by decide +kernel)

private def c9_38_4_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fd g9 50 4 5) 226 0 [(18, 603, 497302, 607, 501157), (19, 466, 444188, 470, 444188), (17, 338, 389120, 342, 389120), (18, 238, 327680, 241, 327680), (15, 149, 262144, 152, 262144), (14, 90, 191566, 93, 191566), (17, 49, 114688, 52, 114688), (20, 20, 48289, 23, 51738), (40, 6, 11762, 8, 11762), (48, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_4_5 : Cl 9 38 50 4 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 5 i) _ _ c9_38_4_5_0) (by decide +kernel)

private def c9_38_4_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 48000000000000000000000000000000000000 49000000000000000000000000000000000000 (Fd g9 50 4 15) 230 0 [(18, 611, 501157, 614, 497302), (15, 474, 449389, 478, 454070), (18, 371, 400926, 375, 404781), (14, 262, 347844, 265, 347844), (15, 188, 294912, 191, 294912), (15, 121, 229376, 124, 229376), (15, 69, 154477, 72, 154477), (15, 35, 88941, 37, 88941), (25, 15, 32768, 17, 32768), (58, 3, 4599, 5, 4599), (22, 0, 3120, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_4_15 : Cl 9 38 50 4 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 15 i) _ _ c9_38_4_15_0) (by decide +kernel)

private def c9_38_4_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 44000000000000000000000000000000000000 45000000000000000000000000000000000000 (Fd g9 50 4 25) 227 0 [(18, 603, 497302, 607, 497302), (18, 467, 447186, 470, 443331), (19, 345, 389575, 348, 385934), (18, 233, 323824, 236, 323824), (15, 145, 257462, 148, 257462), (14, 87, 186525, 90, 186525), (13, 48, 120149, 51, 125610), (16, 25, 65536, 27, 65536), (30, 9, 18078, 12, 20338), (66, 1, 2016, 3, 2016)] = true := by
  decide +kernel

private theorem C9_38_4_25 : Cl 9 38 50 4 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 25 i) _ _ c9_38_4_25_0) (by decide +kernel)

private def c9_38_4_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 40000000000000000000000000000000000000 41000000000000000000000000000000000000 (Fd g9 50 4 35) 225 0 [(18, 595, 497302, 599, 497302), (17, 459, 446464, 463, 446464), (13, 344, 398677, 348, 404138), (17, 265, 348160, 269, 348160), (14, 176, 292391, 179, 287350), (13, 115, 229376, 118, 229376), (14, 70, 161319, 73, 161319), (15, 36, 88941, 39, 93622), (19, 16, 40049, 18, 40049), (42, 5, 9590, 7, 9590), (43, 0, 1560, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_4_35 : Cl 9 38 50 4 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 35 i) _ _ c9_38_4_35_0) (by decide +kernel)

private def c9_38_4_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 46000000000000000000000000000000000000 47000000000000000000000000000000000000 (Fd g9 50 4 45) 228 0 [(18, 603, 497302, 607, 497302), (17, 467, 446464, 470, 446464), (18, 352, 393216, 355, 393216), (16, 244, 332049, 248, 336418), (15, 163, 271506, 167, 276187), (13, 102, 212992, 105, 212992), (15, 60, 140434, 63, 140434), (15, 29, 74898, 32, 79579), (26, 12, 26214, 15, 28835), (72, 2, 2769, 4, 2769), (3, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_4_45 : Cl 9 38 50 4 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 45 i) _ _ c9_38_4_45_0) (by decide +kernel)

private def c9_38_6_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g9 50 6 5) 228 0 [(17, 636, 503808, 639, 503808), (18, 506, 454896, 509, 454896), (16, 382, 406323, 385, 406323), (14, 284, 357927, 287, 357927), (15, 208, 304274, 211, 304274), (16, 138, 240298, 141, 240298), (17, 80, 163840, 83, 163840), (14, 38, 90742, 41, 95783), (22, 18, 40569, 21, 43690), (45, 5, 8936, 7, 8936), (34, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_6_5 : Cl 9 38 50 6 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 5 i) _ _ c9_38_6_5_0) (by decide +kernel)

private def c9_38_6_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g9 50 6 15) 226 0 [(18, 630, 501157, 633, 501157), (16, 493, 454382, 496, 454382), (18, 383, 404781, 386, 404781), (17, 273, 348160, 276, 348160), (13, 184, 289450, 187, 294912), (14, 127, 236937, 129, 231896), (15, 77, 163840, 80, 168521), (16, 40, 96119, 43, 96119), (19, 17, 40049, 20, 43690), (49, 5, 8192, 8, 9557), (31, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_6_15 : Cl 9 38 50 6 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 15 i) _ _ c9_38_6_15_0) (by decide +kernel)

private def c9_38_6_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g9 50 6 25) 228 0 [(15, 635, 505563, 638, 505563), (19, 520, 458752, 523, 458752), (17, 388, 405504, 391, 405504), (15, 283, 351085, 286, 351085), (14, 203, 302473, 206, 302473), (16, 138, 240298, 141, 240298), (17, 80, 163840, 83, 163840), (15, 38, 88941, 41, 93622), (18, 18, 46260, 20, 46260), (42, 6, 11189, 8, 11189), (40, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_6_25 : Cl 9 38 50 6 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 25 i) _ _ c9_38_6_25_0) (by decide +kernel)

private def c9_38_6_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g9 50 6 35) 226 0 [(18, 629, 501157, 632, 501157), (19, 492, 447829, 495, 447829), (18, 363, 393216, 366, 393216), (14, 256, 342803, 259, 342803), (16, 183, 283989, 186, 283989), (14, 115, 221814, 118, 221814), (17, 68, 147456, 71, 147456), (18, 31, 73246, 34, 77101), (24, 12, 28493, 14, 28493), (68, 2, 2934, 4, 2934)] = true := by
  decide +kernel

private theorem C9_38_6_35 : Cl 9 38 50 6 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 35 i) _ _ c9_38_6_35_0) (by decide +kernel)

private def c9_38_6_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g9 50 6 45) 225 0 [(18, 623, 501157, 626, 497302), (18, 486, 447186, 489, 447186), (19, 364, 393216, 367, 393216), (14, 251, 337762, 254, 337762), (14, 179, 282308, 182, 287350), (14, 119, 226855, 121, 221814), (14, 71, 156278, 74, 161319), (17, 38, 90112, 40, 90112), (22, 15, 34328, 18, 37449), (48, 4, 6971, 6, 6971), (27, 0, 2520, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_6_45 : Cl 9 38 50 6 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 45 i) _ _ c9_38_6_45_0) (by decide +kernel)

private def c9_38_7_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 21000000000000000000000000000000000000 22000000000000000000000000000000000000 (Fd g9 50 7 5) 194 0 [(18, 558, 497302, 563, 497302), (18, 422, 439476, 427, 439476), (15, 302, 383853, 307, 383853), (17, 214, 323584, 219, 323584), (15, 131, 248100, 136, 252781), (12, 75, 178734, 79, 184692), (14, 42, 110907, 46, 115948), (16, 19, 52428, 22, 56797), (40, 6, 11762, 9, 13443), (29, 0, 2340, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_7_5 : Cl 9 38 50 7 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 5 i) _ _ c9_38_7_5_0) (by decide +kernel)

private def c9_38_7_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 27000000000000000000000000000000000000 28000000000000000000000000000000000000 (Fd g9 50 7 15) 200 0 [(17, 573, 499712, 577, 499712), (16, 444, 450013, 448, 450013), (19, 335, 393216, 339, 393216), (16, 222, 327680, 226, 327680), (16, 142, 257774, 147, 262144), (12, 81, 190650, 84, 190650), (14, 47, 120989, 50, 120989), (17, 21, 57344, 24, 57344), (33, 7, 14336, 10, 16384), (40, 1, 3360, 2, 1680)] = true := by
  decide +kernel

private theorem C9_38_7_15 : Cl 9 38 50 7 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 15 i) _ _ c9_38_7_15_0) (by decide +kernel)

private def c9_38_7_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 23000000000000000000000000000000000000 24000000000000000000000000000000000000 (Fd g9 50 7 25) 196 0 [(18, 561, 497302, 566, 497302), (17, 425, 442368, 430, 442368), (15, 311, 388534, 316, 388534), (17, 223, 327680, 227, 327680), (14, 138, 257102, 143, 262144), (14, 84, 191566, 87, 186525), (16, 43, 109226, 47, 113595), (18, 18, 50115, 20, 46260), (42, 5, 9590, 7, 9590), (25, 0, 2730, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_7_25 : Cl 9 38 50 7 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 25 i) _ _ c9_38_7_25_0) (by decide +kernel)

private def c9_38_7_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 29000000000000000000000000000000000000 30000000000000000000000000000000000000 (Fd g9 50 7 35) 201 0 [(18, 574, 497302, 578, 497302), (17, 438, 442368, 442, 442368), (17, 324, 389120, 328, 389120), (17, 223, 323584, 228, 327680), (14, 140, 257102, 144, 262144), (14, 86, 191566, 89, 191566), (13, 46, 120149, 49, 120149), (17, 23, 61440, 25, 57344), (30, 8, 18078, 10, 18078), (44, 1, 3048, 2, 1524)] = true := by
  decide +kernel

private theorem C9_38_7_35 : Cl 9 38 50 7 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 35 i) _ _ c9_38_7_35_0) (by decide +kernel)

private def c9_38_7_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 25000000000000000000000000000000000000 26000000000000000000000000000000000000 (Fd g9 50 7 45) 198 0 [(16, 563, 498073, 568, 502442), (16, 442, 450013, 446, 450013), (19, 333, 393216, 337, 393216), (16, 220, 327680, 224, 327680), (15, 140, 257462, 145, 262144), (11, 82, 190054, 86, 196608), (14, 50, 126030, 54, 131072), (20, 23, 58637, 26, 58637), (40, 6, 11762, 9, 13443), (31, 0, 2184, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_7_45 : Cl 9 38 50 7 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 45 i) _ _ c9_38_7_45_0) (by decide +kernel)

private def c9_38_8_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 80000000000000000000000000000000000000 81000000000000000000000000000000000000 (Fd g9 50 8 5) 225 0 [(19, 648, 498801, 651, 498801), (18, 504, 451041, 507, 451041), (22, 380, 390095, 384, 393216), (18, 249, 323824, 253, 327680), (17, 161, 258048, 164, 258048), (15, 95, 191926, 97, 187245), (14, 52, 120989, 55, 126030), (18, 27, 65536, 29, 65536), (29, 10, 21065, 12, 21065), (55, 1, 3640, 3, 2427)] = true := by
  decide +kernel

private theorem C9_38_8_5 : Cl 9 38 50 8 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 5 i) _ _ c9_38_8_5_0) (by decide +kernel)

private def c9_38_8_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 86000000000000000000000000000000000000 87000000000000000000000000000000000000 (Fd g9 50 8 15) 227 0 [(18, 652, 501157, 655, 501157), (17, 515, 454656, 518, 454656), (17, 397, 405504, 400, 405504), (17, 293, 352256, 296, 352256), (15, 202, 294912, 205, 299593), (14, 135, 241979, 137, 236937), (13, 84, 174762, 87, 180224), (14, 49, 115948, 52, 115948), (19, 25, 58254, 27, 58254), (28, 9, 19418, 11, 19418), (55, 1, 3640, 3, 2427)] = true := by
  decide +kernel

private theorem C9_38_8_15 : Cl 9 38 50 8 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 15 i) _ _ c9_38_8_15_0) (by decide +kernel)

private def c9_38_8_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 82000000000000000000000000000000000000 83000000000000000000000000000000000000 (Fd g9 50 8 25) 225 0 [(18, 647, 501157, 650, 501157), (17, 510, 454656, 513, 454656), (17, 393, 405504, 396, 405504), (15, 289, 355766, 291, 351085), (16, 208, 301465, 211, 301465), (14, 135, 236937, 138, 241979), (13, 85, 180224, 87, 180224), (15, 50, 117028, 52, 112347), (18, 24, 57825, 26, 57825), (28, 9, 19418, 11, 19418), (54, 1, 2473, 3, 2473)] = true := by
  decide +kernel

private theorem C9_38_8_25 : Cl 9 38 50 8 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 25 i) _ _ c9_38_8_25_0) (by decide +kernel)

private def c9_38_8_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 88000000000000000000000000000000000000 89000000000000000000000000000000000000 (Fd g9 50 8 35) 227 0 [(20, 650, 496693, 653, 496693), (17, 499, 446464, 502, 446464), (20, 383, 396665, 386, 393216), (17, 264, 335872, 267, 335872), (16, 177, 275251, 180, 275251), (14, 111, 211731, 114, 211731), (16, 66, 144179, 69, 144179), (18, 32, 73246, 35, 77101), (28, 12, 24272, 15, 26699), (61, 2, 4369, 4, 3276)] = true := by
  decide +kernel

private theorem C9_38_8_35 : Cl 9 38 50 8 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 35 i) _ _ c9_38_8_35_0) (by decide +kernel)

private def c9_38_8_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 84000000000000000000000000000000000000 85000000000000000000000000000000000000 (Fd g9 50 8 45) 225 0 [(18, 645, 497302, 648, 497302), (17, 509, 454656, 512, 454656), (17, 392, 401408, 395, 405504), (17, 288, 352256, 291, 352256), (15, 198, 294912, 200, 290230), (14, 131, 236937, 134, 236937), (17, 81, 163840, 84, 163840), (13, 39, 92842, 42, 98304), (21, 20, 45875, 23, 49152), (42, 6, 11189, 8, 11189), (34, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_8_45 : Cl 9 38 50 8 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 45 i) _ _ c9_38_8_45_0) (by decide +kernel)

private def c9_38_9_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 44000000000000000000000000000000000000 45000000000000000000000000000000000000 (Fd g9 50 9 5) 206 0 [(15, 606, 500882, 610, 505563), (18, 491, 454896, 495, 454896), (16, 367, 406323, 370, 401954), (15, 269, 355766, 272, 351085), (16, 188, 292727, 192, 297096), (16, 116, 218453, 120, 222822), (14, 64, 151236, 67, 151236), (14, 33, 85700, 35, 85700), (20, 15, 37941, 17, 37941), (45, 4, 7447, 6, 7447), (17, 1, 4096, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_9_5 : Cl 9 38 50 9 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 5 i) _ _ c9_38_9_5_0) (by decide +kernel)

private def c9_38_9_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 40000000000000000000000000000000000000 41000000000000000000000000000000000000 (Fd g9 50 9 15) 203 0 [(18, 598, 497302, 602, 497302), (18, 462, 447186, 465, 443331), (17, 340, 389120, 344, 393216), (16, 239, 332049, 243, 336418), (16, 158, 266513, 162, 270882), (15, 94, 196608, 97, 196608), (14, 50, 126030, 53, 126030), (17, 24, 61440, 27, 65536), (34, 8, 15887, 11, 17873), (38, 1, 1771, 2, 1771)] = true := by
  decide +kernel

private theorem C9_38_9_15 : Cl 9 38 50 9 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 15 i) _ _ c9_38_9_15_0) (by decide +kernel)

private def c9_38_9_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 46000000000000000000000000000000000000 47000000000000000000000000000000000000 (Fd g9 50 9 25) 207 0 [(18, 606, 497302, 610, 501157), (18, 469, 447186, 473, 447186), (18, 348, 393216, 351, 389360), (18, 241, 327680, 244, 327680), (16, 151, 257774, 155, 262144), (14, 89, 191566, 92, 191566), (14, 49, 120989, 52, 120989), (17, 24, 61440, 26, 61440), (26, 9, 20971, 11, 20971), (48, 1, 4183, 3, 2788)] = true := by
  decide +kernel

private theorem C9_38_9_25 : Cl 9 38 50 9 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 25 i) _ _ c9_38_9_25_0) (by decide +kernel)

private def c9_38_9_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fd g9 50 9 35) 204 0 [(19, 598, 495160, 602, 495160), (17, 455, 442368, 459, 446464), (17, 341, 393216, 344, 389120), (19, 240, 327680, 243, 327680), (15, 146, 257462, 149, 257462), (16, 87, 183500, 91, 187869), (14, 43, 110907, 46, 110907), (16, 21, 56797, 23, 56797), (30, 8, 18078, 10, 18078), (41, 1, 3276, 2, 1638)] = true := by
  decide +kernel

private theorem C9_38_9_35 : Cl 9 38 50 9 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 35 i) _ _ c9_38_9_35_0) (by decide +kernel)

private def c9_38_9_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 48000000000000000000000000000000000000 49000000000000000000000000000000000000 (Fd g9 50 9 45) 207 0 [(18, 606, 497302, 609, 497302), (16, 470, 450013, 473, 450013), (20, 361, 393216, 364, 393216), (15, 241, 332361, 245, 337042), (13, 166, 278528, 169, 278528), (13, 111, 223914, 114, 223914), (13, 67, 158378, 70, 158378), (15, 37, 93622, 40, 93622), (22, 16, 37449, 19, 40569), (45, 4, 7447, 6, 7447), (17, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_9_45 : Cl 9 38 50 9 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 45 i) _ _ c9_38_9_45_0) (by decide +kernel)

private def c9_38_11_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g9 50 11 5) 212 0 [(17, 638, 503808, 641, 503808), (19, 508, 455111, 511, 455111), (22, 376, 390095, 380, 393216), (17, 246, 327680, 249, 327680), (18, 162, 262144, 165, 262144), (14, 91, 186525, 94, 191566), (14, 52, 126030, 54, 120989), (19, 26, 61895, 28, 61895), (27, 9, 20164, 11, 20164), (45, 1, 2978, 3, 2978)] = true := by
  decide +kernel

private theorem C9_38_11_5 : Cl 9 38 50 11 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 5 i) _ _ c9_38_11_5_0) (by decide +kernel)

private def c9_38_11_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g9 50 11 15) 210 0 [(18, 632, 501157, 635, 501157), (16, 495, 454382, 498, 454382), (18, 385, 404781, 388, 404781), (15, 275, 351085, 278, 351085), (16, 195, 292727, 198, 292727), (15, 124, 229376, 127, 229376), (14, 72, 156278, 75, 161319), (14, 39, 95783, 41, 95783), (17, 19, 49152, 21, 49152), (32, 7, 14798, 9, 14798), (35, 1, 1927, 2, 1927)] = true := by
  decide +kernel

private theorem C9_38_11_15 : Cl 9 38 50 11 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 15 i) _ _ c9_38_11_15_0) (by decide +kernel)

private def c9_38_11_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g9 50 11 25) 208 0 [(18, 626, 501157, 629, 501157), (17, 489, 450560, 492, 450560), (14, 373, 408339, 376, 408339), (16, 287, 358263, 290, 358263), (17, 200, 294912, 203, 294912), (15, 124, 229376, 127, 229376), (14, 72, 161319, 75, 161319), (15, 39, 98304, 41, 93622), (21, 17, 39321, 20, 42598), (39, 5, 10347, 7, 10347), (22, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_11_25 : Cl 9 38 50 11 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 25 i) _ _ c9_38_11_25_0) (by decide +kernel)

private def c9_38_11_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g9 50 11 35) 211 0 [(18, 631, 501157, 634, 501157), (17, 494, 450560, 497, 450560), (15, 378, 407259, 381, 407259), (14, 286, 357927, 289, 357927), (15, 210, 308955, 213, 308955), (14, 140, 247020, 143, 247020), (14, 87, 181484, 90, 181484), (14, 49, 115948, 52, 120989), (18, 25, 61680, 27, 61680), (27, 9, 20164, 11, 20164), (45, 2, 4468, 3, 2978)] = true := by
  decide +kernel

private theorem C9_38_11_35 : Cl 9 38 50 11 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 35 i) _ _ c9_38_11_35_0) (by decide +kernel)

private def c9_38_11_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g9 50 11 45) 209 0 [(18, 625, 501157, 628, 497302), (18, 488, 447186, 491, 447186), (20, 366, 393216, 369, 393216), (19, 246, 324039, 250, 327680), (16, 153, 257774, 156, 257774), (13, 91, 191146, 94, 191146), (15, 54, 126390, 56, 126390), (17, 26, 65536, 28, 65536), (27, 10, 22685, 12, 22685), (46, 2, 4369, 3, 2912)] = true := by
  decide +kernel

private theorem C9_38_11_45 : Cl 9 38 50 11 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 45 i) _ _ c9_38_11_45_0) (by decide +kernel)

private def c9_38_12_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 23000000000000000000000000000000000000 24000000000000000000000000000000000000 (Fd g9 50 12 5) 184 0 [(17, 564, 499712, 569, 499712), (18, 434, 443331, 439, 443331), (16, 313, 384477, 318, 388846), (17, 219, 323584, 224, 327680), (15, 136, 257462, 140, 257462), (13, 78, 180224, 82, 185685), (14, 42, 110907, 46, 115948), (18, 19, 50115, 22, 53970), (40, 5, 10082, 8, 11762), (16, 0, 4369, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_12_5 : Cl 9 38 50 12 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 5 i) _ _ c9_38_12_5_0) (by decide +kernel)

private def c9_38_12_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 29000000000000000000000000000000000000 30000000000000000000000000000000000000 (Fd g9 50 12 15) 189 0 [(18, 577, 497302, 581, 497302), (17, 441, 446464, 445, 442368), (17, 326, 389120, 330, 389120), (18, 225, 323824, 230, 327680), (14, 137, 252061, 141, 257102), (13, 83, 185685, 87, 191146), (13, 47, 125610, 50, 125610), (17, 23, 61440, 26, 61440), (28, 8, 19418, 10, 19418), (34, 1, 3971, 2, 1985)] = true := by
  decide +kernel

private theorem C9_38_12_15 : Cl 9 38 50 12 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 15 i) _ _ c9_38_12_15_0) (by decide +kernel)

private def c9_38_12_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 25000000000000000000000000000000000000 26000000000000000000000000000000000000 (Fd g9 50 12 25) 185 0 [(18, 566, 497302, 571, 497302), (17, 430, 442368, 434, 438272), (16, 316, 388846, 320, 388846), (17, 222, 327680, 226, 327680), (15, 138, 257462, 142, 257462), (14, 80, 181484, 84, 186525), (14, 42, 110907, 45, 110907), (17, 19, 53248, 21, 49152), (30, 6, 13559, 8, 13559), (27, 1, 5041, 2, 2520)] = true := by
  decide +kernel

private theorem C9_38_12_25 : Cl 9 38 50 12 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 25 i) _ _ c9_38_12_25_0) (by decide +kernel)

private def c9_38_12_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 21000000000000000000000000000000000000 22000000000000000000000000000000000000 (Fd g9 50 12 35) 181 0 [(19, 553, 491520, 558, 491520), (17, 411, 438272, 416, 438272), (16, 298, 380108, 303, 380108), (15, 206, 322998, 210, 318317), (14, 133, 257102, 137, 257102), (14, 79, 181484, 83, 186525), (14, 41, 110907, 44, 110907), (19, 18, 47331, 21, 50972), (36, 5, 11234, 7, 11234), (17, 1, 4096, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_12_35 : Cl 9 38 50 12 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 35 i) _ _ c9_38_12_35_0) (by decide +kernel)

private def c9_38_12_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 27000000000000000000000000000000000000 28000000000000000000000000000000000000 (Fd g9 50 12 45) 186 0 [(15, 568, 500882, 572, 500882), (16, 454, 454382, 458, 454382), (14, 344, 408339, 348, 403298), (15, 258, 355766, 262, 355766), (15, 176, 290230, 181, 294912), (14, 111, 226855, 114, 221814), (14, 63, 151236, 67, 156278), (15, 31, 84260, 34, 84260), (23, 13, 32768, 15, 32768), (45, 2, 5957, 4, 4468)] = true := by
  decide +kernel

private theorem C9_38_12_45 : Cl 9 38 50 12 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 45 i) _ _ c9_38_12_45_0) (by decide +kernel)

private def c9_38_13_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 82000000000000000000000000000000000000 83000000000000000000000000000000000000 (Fd g9 50 13 5) 212 0 [(18, 650, 501157, 653, 501157), (18, 513, 454896, 515, 451041), (16, 389, 406323, 392, 406323), (16, 290, 353894, 293, 353894), (14, 205, 302473, 208, 302473), (14, 141, 247020, 143, 241979), (15, 89, 182564, 91, 177883), (11, 48, 117964, 51, 124518), (21, 28, 62259, 31, 65536), (27, 9, 20164, 11, 20164), (42, 1, 3196, 3, 3196)] = true := by
  decide +kernel

private theorem C9_38_13_5 : Cl 9 38 50 13 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 5 i) _ _ c9_38_13_5_0) (by decide +kernel)

private def c9_38_13_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 88000000000000000000000000000000000000 89000000000000000000000000000000000000 (Fd g9 50 13 15) 214 0 [(19, 653, 498801, 656, 498801), (18, 509, 451041, 512, 451041), (22, 386, 393216, 389, 393216), (19, 255, 327680, 258, 327680), (16, 161, 257774, 164, 262144), (15, 98, 191926, 101, 191926), (15, 55, 126390, 57, 121709), (20, 27, 62086, 29, 62086), (32, 9, 19026, 11, 19026), (38, 1, 3542, 2, 1771)] = true := by
  decide +kernel

private theorem C9_38_13_15 : Cl 9 38 50 13 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 15 i) _ _ c9_38_13_15_0) (by decide +kernel)

private def c9_38_13_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 84000000000000000000000000000000000000 85000000000000000000000000000000000000 (Fd g9 50 13 25) 212 0 [(20, 648, 496693, 651, 496693), (18, 497, 447186, 500, 447186), (19, 375, 393216, 378, 393216), (14, 262, 342803, 265, 342803), (15, 190, 290230, 192, 285549), (16, 124, 222822, 127, 222822), (13, 71, 158378, 73, 158378), (14, 40, 95783, 42, 95783), (18, 20, 50115, 22, 50115), (33, 7, 14336, 9, 14336), (32, 1, 2114, 2, 2114)] = true := by
  decide +kernel

private theorem C9_38_13_25 : Cl 9 38 50 13 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 25 i) _ _ c9_38_13_25_0) (by decide +kernel)

private def c9_38_13_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 80000000000000000000000000000000000000 81000000000000000000000000000000000000 (Fd g9 50 13 35) 211 0 [(20, 643, 496693, 646, 496693), (17, 492, 446464, 495, 446464), (21, 376, 389939, 380, 393216), (19, 251, 324039, 255, 327680), (16, 158, 257774, 161, 257774), (15, 96, 191926, 98, 187245), (14, 53, 126030, 55, 120989), (20, 27, 62086, 29, 62086), (27, 9, 20164, 11, 20164), (42, 1, 3196, 3, 3196)] = true := by
  decide +kernel

private theorem C9_38_13_35 : Cl 9 38 50 13 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 35 i) _ _ c9_38_13_35_0) (by decide +kernel)

private def c9_38_13_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 86000000000000000000000000000000000000 87000000000000000000000000000000000000 (Fd g9 50 13 45) 213 0 [(19, 647, 498801, 650, 498801), (19, 503, 447829, 506, 447829), (19, 373, 389575, 377, 393216), (21, 260, 324403, 264, 327680), (16, 157, 257774, 160, 257774), (14, 95, 191566, 98, 191566), (15, 55, 126390, 57, 121709), (20, 27, 62086, 29, 62086), (32, 9, 19026, 11, 19026), (38, 1, 3542, 2, 1771)] = true := by
  decide +kernel

private theorem C9_38_13_45 : Cl 9 38 50 13 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 45 i) _ _ c9_38_13_45_0) (by decide +kernel)

private def c9_38_14_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 46000000000000000000000000000000000000 47000000000000000000000000000000000000 (Fd g9 50 14 5) 196 0 [(17, 609, 499712, 613, 503808), (17, 480, 454656, 483, 450560), (17, 363, 401408, 366, 397312), (14, 260, 347844, 263, 347844), (16, 186, 292727, 189, 292727), (15, 115, 220013, 118, 220013), (14, 65, 151236, 68, 151236), (17, 33, 81920, 36, 81920), (24, 13, 31343, 15, 31343), (45, 2, 5957, 4, 4468)] = true := by
  decide +kernel

private theorem C9_38_14_5 : Cl 9 38 50 14 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 5 i) _ _ c9_38_14_5_0) (by decide +kernel)

private def c9_38_14_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fd g9 50 14 15) 193 0 [(18, 601, 497302, 605, 497302), (18, 465, 447186, 468, 443331), (19, 343, 389575, 346, 385934), (18, 231, 323824, 234, 319969), (14, 143, 257102, 146, 257102), (14, 89, 191566, 92, 191566), (14, 48, 120989, 51, 120989), (20, 23, 55188, 26, 58637), (31, 7, 15291, 9, 15291), (27, 1, 2520, 2, 2520)] = true := by
  decide +kernel

private theorem C9_38_14_15 : Cl 9 38 50 14 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 15 i) _ _ c9_38_14_15_0) (by decide +kernel)

private def c9_38_14_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 48000000000000000000000000000000000000 49000000000000000000000000000000000000 (Fd g9 50 14 25) 196 0 [(17, 609, 499712, 612, 499712), (16, 480, 454382, 483, 454382), (17, 370, 405504, 373, 401408), (15, 266, 351085, 269, 351085), (14, 186, 292391, 189, 292391), (14, 124, 236937, 127, 236937), (15, 74, 163840, 77, 163840), (15, 38, 98304, 40, 93622), (22, 16, 37449, 19, 40569), (43, 4, 7801, 6, 7801), (8, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_14_25 : Cl 9 38 50 14 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 25 i) _ _ c9_38_14_25_0) (by decide +kernel)

private def c9_38_14_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 44000000000000000000000000000000000000 45000000000000000000000000000000000000 (Fd g9 50 14 35) 194 0 [(18, 601, 497302, 605, 497302), (16, 465, 445644, 469, 450013), (20, 356, 393216, 360, 393216), (17, 237, 327680, 240, 327680), (17, 152, 258048, 156, 262144), (14, 86, 186525, 89, 186525), (14, 47, 115948, 50, 120989), (17, 23, 61440, 25, 57344), (30, 8, 18078, 10, 18078), (31, 1, 2184, 2, 2184)] = true := by
  decide +kernel

private theorem C9_38_14_35 : Cl 9 38 50 14 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 35 i) _ _ c9_38_14_35_0) (by decide +kernel)

private def c9_38_14_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 40000000000000000000000000000000000000 41000000000000000000000000000000000000 (Fd g9 50 14 45) 192 0 [(21, 593, 491520, 597, 491520), (18, 436, 435621, 440, 435621), (17, 317, 376832, 321, 380928), (15, 220, 322998, 223, 322998), (15, 147, 262144, 150, 262144), (14, 88, 191566, 91, 191566), (15, 48, 117028, 51, 117028), (18, 22, 57825, 24, 53970), (31, 7, 15291, 9, 15291), (28, 1, 4854, 2, 2427)] = true := by
  decide +kernel

private theorem C9_38_14_45 : Cl 9 38 50 14 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 45 i) _ _ c9_38_14_45_0) (by decide +kernel)

private def c9_38_16_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g9 50 16 5) 199 0 [(17, 629, 503808, 632, 503808), (18, 499, 454896, 502, 451041), (18, 375, 400926, 378, 400926), (17, 266, 344064, 269, 344064), (15, 178, 285549, 181, 285549), (16, 113, 214084, 116, 214084), (13, 62, 147456, 65, 147456), (14, 34, 85700, 36, 85700), (19, 16, 40049, 18, 40049), (38, 5, 10627, 7, 10627), (14, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_16_5 : Cl 9 38 50 16 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 5 i) _ _ c9_38_16_5_0) (by decide +kernel)

private def c9_38_16_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g9 50 16 15) 201 0 [(15, 634, 505563, 637, 505563), (19, 519, 458752, 522, 458752), (15, 387, 411940, 390, 411940), (15, 294, 360448, 297, 360448), (16, 211, 305834, 214, 305834), (15, 137, 238738, 140, 243419), (14, 82, 176443, 85, 176443), (13, 46, 114688, 48, 114688), (17, 24, 61440, 26, 61440), (26, 9, 20971, 11, 20971), (36, 1, 3744, 3, 3744)] = true := by
  decide +kernel

private theorem C9_38_16_15 : Cl 9 38 50 16 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 15 i) _ _ c9_38_16_15_0) (by decide +kernel)

private def c9_38_16_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g9 50 16 25) 200 0 [(18, 628, 501157, 631, 501157), (17, 491, 450560, 494, 450560), (15, 375, 407259, 378, 407259), (15, 283, 355766, 286, 355766), (16, 202, 301465, 205, 301465), (17, 129, 229376, 132, 229376), (15, 70, 154477, 73, 154477), (13, 36, 92842, 38, 92842), (20, 18, 44840, 20, 44840), (42, 5, 9590, 7, 9590), (12, 0, 5957, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_16_25 : Cl 9 38 50 16 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 25 i) _ _ c9_38_16_25_0) (by decide +kernel)

private def c9_38_16_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g9 50 16 35) 202 0 [(15, 633, 505563, 636, 505563), (19, 518, 458752, 521, 458752), (17, 386, 405504, 389, 405504), (17, 282, 352256, 285, 352256), (17, 191, 286720, 194, 286720), (14, 117, 221814, 120, 221814), (12, 71, 160861, 73, 160861), (14, 42, 105865, 44, 100824), (20, 20, 48289, 22, 48289), (38, 6, 12398, 8, 12398), (19, 0, 3640, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_16_35 : Cl 9 38 50 16 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 35 i) _ _ c9_38_16_35_0) (by decide +kernel)

private def c9_38_16_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g9 50 16 45) 200 0 [(18, 627, 501157, 630, 497302), (18, 490, 447186, 493, 447186), (20, 368, 393216, 371, 393216), (19, 249, 327680, 252, 327680), (16, 154, 257774, 158, 262144), (13, 92, 191146, 95, 191146), (14, 55, 131072, 57, 131072), (20, 28, 65536, 30, 65536), (26, 9, 20971, 11, 20971), (36, 1, 3744, 3, 3744)] = true := by
  decide +kernel

private theorem C9_38_16_45 : Cl 9 38 50 16 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 45 i) _ _ c9_38_16_45_0) (by decide +kernel)

private def c9_38_17_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 25000000000000000000000000000000000000 26000000000000000000000000000000000000 (Fd g9 50 17 5) 177 0 [(17, 569, 499712, 574, 499712), (18, 440, 447186, 444, 443331), (16, 318, 388846, 322, 388846), (18, 223, 323824, 228, 327680), (13, 135, 256682, 139, 256682), (12, 85, 196608, 88, 196608), (14, 49, 126030, 53, 131072), (17, 23, 61440, 26, 65536), (23, 7, 17873, 10, 20852), (29, 1, 2340, 3, 4681)] = true := by
  decide +kernel

private theorem C9_38_17_5 : Cl 9 38 50 17 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 5 i) _ _ c9_38_17_5_0) (by decide +kernel)

private def c9_38_17_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 21000000000000000000000000000000000000 22000000000000000000000000000000000000 (Fd g9 50 17 15) 174 0 [(17, 556, 495616, 561, 495616), (16, 427, 445644, 432, 445644), (18, 319, 389360, 324, 389360), (16, 213, 323310, 218, 327680), (15, 135, 257462, 139, 257462), (13, 77, 180224, 81, 185685), (15, 41, 107666, 45, 112347), (20, 17, 44840, 20, 48289), (38, 4, 8856, 6, 8856), (6, 0, 13107, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_17_15 : Cl 9 38 50 17 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 15 i) _ _ c9_38_17_15_0) (by decide +kernel)

private def c9_38_17_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 27000000000000000000000000000000000000 28000000000000000000000000000000000000 (Fd g9 50 17 25) 179 0 [(17, 571, 499712, 575, 499712), (17, 442, 446464, 446, 446464), (17, 327, 393216, 331, 393216), (18, 225, 323824, 230, 327680), (14, 137, 257102, 141, 257102), (14, 82, 186525, 86, 186525), (16, 43, 109226, 47, 113595), (18, 18, 50115, 20, 46260), (38, 5, 10627, 7, 10627), (10, 0, 7281, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_17_25 : Cl 9 38 50 17 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 25 i) _ _ c9_38_17_25_0) (by decide +kernel)

private def c9_38_17_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 23000000000000000000000000000000000000 24000000000000000000000000000000000000 (Fd g9 50 17 35) 175 0 [(18, 559, 497302, 564, 497302), (18, 423, 439476, 428, 439476), (16, 303, 380108, 308, 384477), (16, 211, 323310, 215, 323310), (13, 133, 256682, 137, 256682), (14, 83, 191566, 86, 186525), (13, 43, 114688, 46, 114688), (17, 20, 57344, 23, 57344), (35, 6, 13492, 9, 15420), (15, 0, 4681, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_17_35 : Cl 9 38 50 17 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 35 i) _ _ c9_38_17_35_0) (by decide +kernel)

private def c9_38_17_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 29000000000000000000000000000000000000 30000000000000000000000000000000000000 (Fd g9 50 17 45) 180 0 [(18, 572, 497302, 576, 493447), (18, 436, 439476, 441, 443331), (15, 316, 388534, 320, 388534), (18, 228, 327680, 232, 327680), (14, 139, 257102, 143, 262144), (14, 85, 191566, 88, 191566), (14, 45, 115948, 48, 115948), (22, 20, 49932, 23, 49932), (43, 4, 7801, 7, 9362), (4, 0, 21845, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_17_45 : Cl 9 38 50 17 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 45 i) _ _ c9_38_17_45_0) (by decide +kernel)

private def c9_38_18_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 84000000000000000000000000000000000000 85000000000000000000000000000000000000 (Fd g9 50 18 5) 204 0 [(19, 651, 498801, 654, 498801), (18, 507, 451041, 510, 451041), (22, 384, 393216, 387, 393216), (19, 252, 324039, 256, 327680), (17, 159, 258048, 162, 258048), (13, 93, 191146, 96, 191146), (16, 56, 126702, 58, 122333), (19, 26, 61895, 28, 61895), (27, 9, 20164, 11, 20164), (34, 1, 3971, 3, 3971)] = true := by
  decide +kernel

private theorem C9_38_18_5 : Cl 9 38 50 18 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 5 i) _ _ c9_38_18_5_0) (by decide +kernel)

private def c9_38_18_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 80000000000000000000000000000000000000 81000000000000000000000000000000000000 (Fd g9 50 18 15) 203 0 [(19, 646, 498801, 649, 498801), (17, 502, 450560, 505, 450560), (22, 385, 393216, 388, 393216), (19, 254, 327680, 257, 327680), (17, 159, 258048, 163, 262144), (14, 94, 191566, 96, 191566), (15, 54, 126390, 56, 121709), (19, 26, 61895, 28, 61895), (26, 9, 20971, 11, 20971), (35, 1, 3855, 3, 3855)] = true := by
  decide +kernel

private theorem C9_38_18_15 : Cl 9 38 50 18 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 15 i) _ _ c9_38_18_15_0) (by decide +kernel)

private def c9_38_18_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 86000000000000000000000000000000000000 87000000000000000000000000000000000000 (Fd g9 50 18 25) 204 0 [(18, 650, 501157, 653, 501157), (17, 513, 454656, 516, 454656), (18, 396, 404781, 399, 404781), (18, 285, 346955, 288, 346955), (16, 191, 288358, 194, 288358), (14, 122, 226855, 124, 221814), (13, 75, 163840, 77, 163840), (16, 42, 96119, 45, 100488), (20, 19, 44840, 21, 44840), (38, 6, 12398, 8, 12398), (16, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_18_25 : Cl 9 38 50 18 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 25 i) _ _ c9_38_18_25_0) (by decide +kernel)

private def c9_38_18_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 82000000000000000000000000000000000000 83000000000000000000000000000000000000 (Fd g9 50 18 35) 203 0 [(18, 645, 501157, 648, 501157), (18, 508, 451041, 511, 451041), (17, 385, 401408, 388, 401408), (17, 281, 344064, 284, 348160), (15, 192, 290230, 195, 290230), (15, 126, 229376, 129, 229376), (13, 75, 163840, 77, 163840), (14, 43, 105865, 45, 105865), (19, 21, 50972, 23, 50972), (33, 7, 14336, 9, 14336), (24, 1, 2849, 2, 2849)] = true := by
  decide +kernel

private theorem C9_38_18_35 : Cl 9 38 50 18 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 35 i) _ _ c9_38_18_35_0) (by decide +kernel)

private def c9_38_18_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 88000000000000000000000000000000000000 89000000000000000000000000000000000000 (Fd g9 50 18 45) 205 0 [(20, 648, 496693, 651, 496693), (19, 497, 444188, 500, 444188), (19, 369, 389575, 372, 389575), (20, 256, 324230, 260, 327680), (16, 158, 257774, 161, 257774), (15, 96, 191926, 98, 187245), (15, 53, 121709, 55, 121709), (19, 26, 61895, 28, 61895), (27, 9, 20164, 11, 20164), (35, 2, 5782, 3, 3855)] = true := by
  decide +kernel

private theorem C9_38_18_45 : Cl 9 38 50 18 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 45 i) _ _ c9_38_18_45_0) (by decide +kernel)

private def c9_38_19_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 48000000000000000000000000000000000000 49000000000000000000000000000000000000 (Fd g9 50 19 5) 189 0 [(18, 612, 501157, 615, 497302), (18, 475, 447186, 478, 447186), (18, 353, 393216, 356, 393216), (17, 245, 331776, 249, 335872), (12, 160, 280017, 163, 280017), (13, 110, 223914, 113, 223914), (17, 66, 147456, 69, 147456), (19, 29, 69176, 32, 72817), (32, 9, 19026, 12, 21140), (25, 1, 2730, 2, 2730)] = true := by
  decide +kernel

private theorem C9_38_19_5 : Cl 9 38 50 19 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 5 i) _ _ c9_38_19_5_0) (by decide +kernel)

private def c9_38_19_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 44000000000000000000000000000000000000 45000000000000000000000000000000000000 (Fd g9 50 19 15) 187 0 [(18, 604, 497302, 608, 501157), (19, 467, 444188, 471, 444188), (17, 339, 389120, 343, 389120), (18, 239, 327680, 242, 327680), (16, 149, 257774, 153, 262144), (14, 87, 186525, 90, 186525), (16, 47, 113595, 50, 113595), (20, 20, 48289, 23, 51738), (42, 5, 9590, 8, 11189), (7, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_19_15 : Cl 9 38 50 19 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 15 i) _ _ c9_38_19_15_0) (by decide +kernel)

private def c9_38_19_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 40000000000000000000000000000000000000 41000000000000000000000000000000000000 (Fd g9 50 19 25) 185 0 [(18, 596, 497302, 600, 497302), (16, 460, 445644, 464, 450013), (20, 350, 389766, 355, 393216), (18, 232, 323824, 236, 327680), (15, 144, 257462, 147, 257462), (13, 86, 191146, 89, 191146), (13, 49, 125610, 52, 125610), (17, 25, 65536, 27, 65536), (24, 9, 22795, 11, 22795), (31, 2, 6553, 3, 4369)] = true := by
  decide +kernel

private theorem C9_38_19_25 : Cl 9 38 50 19 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 25 i) _ _ c9_38_19_25_0) (by decide +kernel)

private def c9_38_19_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 46000000000000000000000000000000000000 47000000000000000000000000000000000000 (Fd g9 50 19 35) 188 0 [(18, 604, 497302, 608, 497302), (18, 468, 447186, 471, 443331), (19, 346, 389575, 349, 385934), (16, 234, 327680, 237, 327680), (17, 155, 262144, 158, 262144), (13, 88, 191146, 91, 191146), (14, 51, 126030, 53, 126030), (17, 25, 65536, 27, 65536), (24, 9, 22795, 11, 22795), (32, 2, 6342, 3, 4228)] = true := by
  decide +kernel

private theorem C9_38_19_35 : Cl 9 38 50 19 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 35 i) _ _ c9_38_19_35_0) (by decide +kernel)

private def c9_38_19_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fd g9 50 19 45) 186 0 [(21, 596, 491520, 600, 491520), (18, 439, 435621, 443, 435621), (16, 320, 380108, 324, 384477), (15, 228, 327680, 231, 327680), (14, 153, 267185, 157, 272226), (17, 97, 196608, 100, 196608), (14, 47, 115948, 50, 120989), (19, 22, 54613, 25, 58254), (29, 7, 16384, 9, 16384), (23, 1, 5957, 2, 2978)] = true := by
  decide +kernel

private theorem C9_38_19_45 : Cl 9 38 50 19 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 45 i) _ _ c9_38_19_45_0) (by decide +kernel)

private def c9_38_21_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g9 50 21 5) 193 0 [(15, 631, 505563, 634, 505563), (20, 516, 458752, 519, 458752), (17, 377, 401408, 380, 401408), (17, 273, 344064, 276, 344064), (15, 184, 285549, 187, 285549), (14, 119, 226855, 122, 226855), (14, 71, 156278, 74, 161319), (14, 38, 95783, 40, 95783), (20, 18, 44840, 20, 44840), (38, 5, 10627, 7, 10627), (9, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_21_5 : Cl 9 38 50 21 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 5 i) _ _ c9_38_21_5_0) (by decide +kernel)

private def c9_38_21_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g9 50 21 15) 195 0 [(17, 636, 503808, 639, 503808), (18, 506, 454896, 509, 454896), (16, 382, 406323, 385, 406323), (17, 284, 352256, 287, 352256), (14, 193, 292391, 196, 297432), (14, 130, 236937, 133, 236937), (15, 80, 168521, 83, 168521), (17, 42, 98304, 45, 102400), (22, 17, 40569, 19, 40569), (43, 4, 7801, 6, 7801), (2, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_21_15 : Cl 9 38 50 21 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 15 i) _ _ c9_38_21_15_0) (by decide +kernel)

private def c9_38_21_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g9 50 21 25) 194 0 [(18, 630, 501157, 633, 501157), (18, 493, 451041, 496, 451041), (20, 370, 393216, 373, 393216), (16, 251, 336418, 254, 336418), (15, 170, 276187, 173, 276187), (14, 107, 211731, 110, 211731), (14, 63, 146195, 66, 146195), (17, 33, 81920, 35, 77824), (24, 13, 31343, 15, 31343), (38, 3, 7084, 4, 5313)] = true := by
  decide +kernel

private theorem C9_38_21_25 : Cl 9 38 50 21 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 25 i) _ _ c9_38_21_25_0) (by decide +kernel)

private def c9_38_21_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g9 50 21 35) 192 0 [(18, 624, 501157, 627, 501157), (19, 487, 447829, 490, 444188), (19, 358, 389575, 361, 389575), (19, 246, 327680, 249, 327680), (16, 152, 257774, 155, 257774), (13, 90, 191146, 93, 191146), (15, 53, 126390, 55, 121709), (19, 25, 61895, 27, 58254), (30, 8, 18078, 10, 18078), (24, 1, 2849, 2, 2849)] = true := by
  decide +kernel

private theorem C9_38_21_35 : Cl 9 38 50 21 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 35 i) _ _ c9_38_21_35_0) (by decide +kernel)

private def c9_38_21_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g9 50 21 45) 194 0 [(18, 629, 501157, 632, 501157), (19, 492, 447829, 495, 447829), (20, 363, 389766, 366, 389766), (18, 244, 323824, 248, 327680), (17, 156, 258048, 159, 258048), (14, 90, 186525, 93, 186525), (13, 51, 125610, 53, 125610), (19, 27, 65536, 29, 65536), (26, 9, 20971, 11, 20971), (30, 1, 4519, 3, 4519)] = true := by
  decide +kernel

private theorem C9_38_21_45 : Cl 9 38 50 21 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 45 i) _ _ c9_38_21_45_0) (by decide +kernel)

private def c9_38_22_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 27000000000000000000000000000000000000 28000000000000000000000000000000000000 (Fd g9 50 22 5) 173 0 [(18, 574, 501157, 578, 497302), (13, 437, 447829, 442, 453290), (19, 348, 396856, 353, 400497), (18, 233, 327680, 238, 335390), (16, 143, 257774, 147, 257774), (14, 81, 186525, 84, 181484), (15, 42, 107666, 45, 107666), (18, 18, 50115, 20, 46260), (36, 5, 11234, 7, 11234), (6, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_22_5 : Cl 9 38 50 22 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 5 i) _ _ c9_38_22_5_0) (by decide +kernel)

private def c9_38_22_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 23000000000000000000000000000000000000 24000000000000000000000000000000000000 (Fd g9 50 22 15) 170 0 [(17, 562, 499712, 567, 499712), (16, 433, 445644, 438, 450013), (18, 324, 389360, 329, 389360), (16, 218, 327680, 222, 327680), (15, 138, 257462, 143, 262144), (14, 80, 181484, 84, 186525), (14, 41, 110907, 45, 115948), (19, 18, 47331, 21, 50972), (33, 5, 12288, 7, 12288), (8, 0, 9362, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_22_15 : Cl 9 38 50 22 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 15 i) _ _ c9_38_22_15_0) (by decide +kernel)

private def c9_38_22_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 29000000000000000000000000000000000000 30000000000000000000000000000000000000 (Fd g9 50 22 25) 175 0 [(18, 575, 497302, 579, 497302), (18, 439, 443331, 443, 443331), (17, 318, 385024, 322, 385024), (16, 219, 323310, 223, 323310), (15, 140, 257462, 144, 257462), (15, 82, 182564, 86, 187245), (16, 41, 104857, 44, 104857), (20, 16, 41391, 19, 44840), (40, 4, 10082, 6, 8402)] = true := by
  decide +kernel

private theorem C9_38_22_25 : Cl 9 38 50 22 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 25 i) _ _ c9_38_22_25_0) (by decide +kernel)

private def c9_38_22_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 25000000000000000000000000000000000000 26000000000000000000000000000000000000 (Fd g9 50 22 35) 171 0 [(18, 564, 497302, 569, 497302), (18, 428, 439476, 433, 439476), (16, 308, 384477, 312, 380108), (16, 215, 323310, 219, 323310), (15, 137, 257462, 141, 257462), (14, 79, 181484, 83, 186525), (14, 41, 110907, 44, 110907), (19, 18, 47331, 21, 50972), (33, 5, 12288, 7, 12288), (8, 0, 9362, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_22_35 : Cl 9 38 50 22 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 35 i) _ _ c9_38_22_35_0) (by decide +kernel)

private def c9_38_22_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 21000000000000000000000000000000000000 22000000000000000000000000000000000000 (Fd g9 50 22 45) 167 0 [(19, 551, 491520, 556, 491520), (15, 409, 440027, 414, 440027), (16, 309, 388846, 314, 388846), (17, 215, 323584, 220, 327680), (14, 132, 257102, 136, 257102), (14, 78, 181484, 82, 186525), (13, 40, 109226, 43, 109226), (22, 18, 46811, 21, 46811), (36, 3, 7489, 6, 9362), (1, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_22_45 : Cl 9 38 50 22 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 45 i) _ _ c9_38_22_45_0) (by decide +kernel)

private def c9_38_23_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 86000000000000000000000000000000000000 87000000000000000000000000000000000000 (Fd g9 50 23 5) 199 0 [(18, 653, 501157, 656, 501157), (18, 516, 454896, 518, 451041), (17, 392, 405504, 395, 405504), (20, 287, 344926, 290, 344926), (14, 183, 282308, 186, 287350), (14, 123, 226855, 125, 221814), (14, 75, 161319, 78, 166360), (16, 41, 96119, 43, 96119), (21, 18, 42598, 20, 42598), (38, 5, 10627, 7, 10627), (9, 1, 8192, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_23_5 : Cl 9 38 50 23 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 5 i) _ _ c9_38_23_5_0) (by decide +kernel)

private def c9_38_23_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 82000000000000000000000000000000000000 83000000000000000000000000000000000000 (Fd g9 50 23 15) 197 0 [(18, 648, 501157, 651, 501157), (17, 511, 454656, 514, 454656), (17, 394, 405504, 396, 401408), (18, 289, 350810, 292, 350810), (18, 193, 285274, 196, 285274), (12, 116, 226397, 118, 220439), (15, 76, 163840, 78, 159158), (17, 39, 90112, 42, 94208), (24, 16, 37042, 18, 37042), (41, 3, 6553, 5, 6553)] = true := by
  decide +kernel

private theorem C9_38_23_15 : Cl 9 38 50 23 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 15 i) _ _ c9_38_23_15_0) (by decide +kernel)

private def c9_38_23_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 88000000000000000000000000000000000000 89000000000000000000000000000000000000 (Fd g9 50 23 25) 199 0 [(20, 651, 496693, 654, 496693), (18, 500, 447186, 503, 447186), (20, 378, 393216, 381, 393216), (21, 258, 324403, 262, 327680), (15, 155, 257462, 158, 257462), (14, 97, 191566, 100, 196608), (15, 56, 126390, 59, 131072), (20, 28, 65536, 30, 65536), (26, 9, 20971, 11, 20971), (30, 1, 4519, 3, 4519)] = true := by
  decide +kernel

private theorem C9_38_23_25 : Cl 9 38 50 23 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 25 i) _ _ c9_38_23_25_0) (by decide +kernel)

private def c9_38_23_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 84000000000000000000000000000000000000 85000000000000000000000000000000000000 (Fd g9 50 23 35) 197 0 [(20, 646, 496693, 649, 496693), (19, 495, 444188, 498, 444188), (19, 367, 389575, 370, 389575), (20, 254, 324230, 258, 327680), (15, 156, 257462, 159, 257462), (14, 98, 196608, 100, 196608), (16, 56, 126702, 59, 126702), (19, 26, 61895, 29, 65536), (26, 9, 20971, 11, 20971), (29, 1, 4681, 3, 4681)] = true := by
  decide +kernel

private theorem C9_38_23_35 : Cl 9 38 50 23 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 35 i) _ _ c9_38_23_35_0) (by decide +kernel)

private def c9_38_23_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 80000000000000000000000000000000000000 81000000000000000000000000000000000000 (Fd g9 50 23 45) 196 0 [(20, 641, 496693, 644, 496693), (20, 490, 441505, 493, 441505), (16, 356, 388846, 359, 388846), (21, 261, 330956, 264, 327680), (16, 157, 257774, 160, 257774), (15, 95, 191926, 97, 187245), (16, 51, 117964, 54, 117964), (17, 24, 61440, 26, 61440), (26, 9, 20971, 11, 20971), (29, 1, 4681, 3, 4681)] = true := by
  decide +kernel

private theorem C9_38_23_45 : Cl 9 38 50 23 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 45 i) _ _ c9_38_23_45_0) (by decide +kernel)

private def c9_38_24_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 40000000000000000000000000000000000000 41000000000000000000000000000000000000 (Fd g9 50 24 5) 180 0 [(20, 599, 496693, 603, 496693), (18, 448, 439476, 452, 439476), (15, 328, 388534, 332, 388534), (15, 239, 337042, 243, 337042), (13, 163, 278528, 167, 283989), (15, 108, 215332, 112, 220013), (14, 60, 146195, 63, 146195), (15, 30, 79579, 32, 79579), (23, 12, 29789, 14, 29789), (32, 2, 8456, 4, 6342)] = true := by
  decide +kernel

private theorem C9_38_24_5 : Cl 9 38 50 24 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 5 i) _ _ c9_38_24_5_0) (by decide +kernel)

private def c9_38_24_15_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 46000000000000000000000000000000000000 47000000000000000000000000000000000000 (Fd g9 50 24 15) 183 0 [(20, 607, 496693, 611, 496693), (18, 456, 439476, 460, 443331), (17, 336, 389120, 339, 385024), (17, 236, 327680, 239, 327680), (16, 152, 262144, 155, 262144), (14, 89, 191566, 92, 191566), (14, 49, 120989, 52, 126030), (18, 24, 61680, 26, 61680), (27, 8, 20164, 10, 20164), (22, 1, 6241, 2, 3120)] = true := by
  decide +kernel

private theorem C9_38_24_15 : Cl 9 38 50 24 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 15 i) _ _ c9_38_24_15_0) (by decide +kernel)

private def c9_38_24_25_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fd g9 50 24 25) 181 0 [(18, 599, 497302, 603, 497302), (15, 463, 449389, 467, 454070), (17, 360, 397312, 364, 401408), (16, 257, 345156, 261, 345156), (13, 174, 289450, 177, 289450), (14, 117, 226855, 120, 226855), (14, 69, 161319, 72, 161319), (15, 35, 88941, 38, 93622), (21, 15, 39321, 17, 36044), (38, 3, 8856, 5, 7084)] = true := by
  decide +kernel

private theorem C9_38_24_25 : Cl 9 38 50 24 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 25 i) _ _ c9_38_24_25_0) (by decide +kernel)

private def c9_38_24_35_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 48000000000000000000000000000000000000 49000000000000000000000000000000000000 (Fd g9 50 24 35) 183 0 [(17, 607, 499712, 610, 499712), (20, 477, 444954, 481, 444954), (16, 342, 388846, 346, 393216), (15, 247, 337042, 251, 341723), (17, 170, 274432, 174, 278528), (14, 100, 206690, 103, 206690), (16, 57, 131072, 59, 131072), (19, 25, 61895, 28, 65536), (28, 8, 19418, 10, 19418), (21, 1, 3276, 2, 3276)] = true := by
  decide +kernel

private theorem C9_38_24_35 : Cl 9 38 50 24 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 35 i) _ _ c9_38_24_35_0) (by decide +kernel)

private def c9_38_24_45_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 44000000000000000000000000000000000000 45000000000000000000000000000000000000 (Fd g9 50 24 45) 181 0 [(21, 599, 491520, 603, 491520), (18, 442, 435621, 445, 435621), (17, 323, 380928, 326, 380928), (16, 225, 323310, 228, 323310), (16, 147, 257774, 150, 257774), (14, 85, 186525, 88, 186525), (14, 46, 115948, 49, 115948), (19, 21, 54613, 24, 54613), (38, 6, 12398, 9, 14169), (8, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_38_24_45 : Cl 9 38 50 24 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 45 i) _ _ c9_38_24_45_0) (by decide +kernel)

theorem r9_38 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 37 ≤ pr 9 a d)
    (h2 : pr 9 a d < 10 ^ 38) : ¬ IsPalindrome (pr 9 a d) := by
  refine fin_sound (L := 38) (by decide) hm9 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 50 = 5 ∨ d % 50 = 15 ∨ d % 50 = 25 ∨ d % 50 = 35 ∨ d % 50 = 45 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv <;> rw [hu, hv]
  · exact C9_38_1_5
  · exact C9_38_1_15
  · exact C9_38_1_25
  · exact C9_38_1_35
  · exact C9_38_1_45
  · exact C9_38_2_5
  · exact C9_38_2_15
  · exact C9_38_2_25
  · exact C9_38_2_35
  · exact C9_38_2_45
  · exact C9_38_3_5
  · exact C9_38_3_15
  · exact C9_38_3_25
  · exact C9_38_3_35
  · exact C9_38_3_45
  · exact C9_38_4_5
  · exact C9_38_4_15
  · exact C9_38_4_25
  · exact C9_38_4_35
  · exact C9_38_4_45
  · exact C9_38_6_5
  · exact C9_38_6_15
  · exact C9_38_6_25
  · exact C9_38_6_35
  · exact C9_38_6_45
  · exact C9_38_7_5
  · exact C9_38_7_15
  · exact C9_38_7_25
  · exact C9_38_7_35
  · exact C9_38_7_45
  · exact C9_38_8_5
  · exact C9_38_8_15
  · exact C9_38_8_25
  · exact C9_38_8_35
  · exact C9_38_8_45
  · exact C9_38_9_5
  · exact C9_38_9_15
  · exact C9_38_9_25
  · exact C9_38_9_35
  · exact C9_38_9_45
  · exact C9_38_11_5
  · exact C9_38_11_15
  · exact C9_38_11_25
  · exact C9_38_11_35
  · exact C9_38_11_45
  · exact C9_38_12_5
  · exact C9_38_12_15
  · exact C9_38_12_25
  · exact C9_38_12_35
  · exact C9_38_12_45
  · exact C9_38_13_5
  · exact C9_38_13_15
  · exact C9_38_13_25
  · exact C9_38_13_35
  · exact C9_38_13_45
  · exact C9_38_14_5
  · exact C9_38_14_15
  · exact C9_38_14_25
  · exact C9_38_14_35
  · exact C9_38_14_45
  · exact C9_38_16_5
  · exact C9_38_16_15
  · exact C9_38_16_25
  · exact C9_38_16_35
  · exact C9_38_16_45
  · exact C9_38_17_5
  · exact C9_38_17_15
  · exact C9_38_17_25
  · exact C9_38_17_35
  · exact C9_38_17_45
  · exact C9_38_18_5
  · exact C9_38_18_15
  · exact C9_38_18_25
  · exact C9_38_18_35
  · exact C9_38_18_45
  · exact C9_38_19_5
  · exact C9_38_19_15
  · exact C9_38_19_25
  · exact C9_38_19_35
  · exact C9_38_19_45
  · exact C9_38_21_5
  · exact C9_38_21_15
  · exact C9_38_21_25
  · exact C9_38_21_35
  · exact C9_38_21_45
  · exact C9_38_22_5
  · exact C9_38_22_15
  · exact C9_38_22_25
  · exact C9_38_22_35
  · exact C9_38_22_45
  · exact C9_38_23_5
  · exact C9_38_23_15
  · exact C9_38_23_25
  · exact C9_38_23_35
  · exact C9_38_23_45
  · exact C9_38_24_5
  · exact C9_38_24_15
  · exact C9_38_24_25
  · exact C9_38_24_35
  · exact C9_38_24_45

private def c9_39_1_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g9 50 1 5) 379 0 [(22, 819, 502442, 823, 502442), (21, 651, 455475, 654, 452198), (18, 506, 412491, 509, 412491), (20, 393, 365621, 396, 365621), (17, 282, 315392, 285, 315392), (19, 201, 262144, 204, 262144), (19, 125, 192967, 129, 196608), (17, 70, 126976, 73, 126976), (17, 38, 77824, 40, 73728), (22, 19, 37449, 21, 37449), (47, 7, 9972, 9, 9972), (140, 1, 942, 2, 471)] = true := by
  decide +kernel

private theorem C9_39_1_5 : Cl 9 39 50 1 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 5 i) _ _ c9_39_1_5_0) (by decide +kernel)

private def c9_39_1_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g9 50 1 15) 376 0 [(20, 812, 503592, 815, 503592), (22, 659, 458752, 662, 458752), (15, 505, 411940, 509, 416621), (20, 410, 372520, 414, 372520), (18, 297, 323824, 300, 323824), (16, 209, 275251, 212, 270882), (15, 143, 220013, 146, 220013), (16, 93, 161655, 96, 161655), (17, 54, 102400, 57, 106496), (20, 28, 55188, 30, 55188), (33, 12, 20480, 14, 20480), (111, 2, 1787, 4, 1787), (53, 0, 1260, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_1_15 : Cl 9 39 50 1 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 15 i) _ _ c9_39_1_15_0) (by decide +kernel)

private def c9_39_1_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g9 50 1 25) 380 0 [(20, 819, 503592, 822, 503592), (22, 666, 458752, 669, 458752), (20, 512, 410462, 516, 413911), (19, 387, 360448, 391, 364088), (20, 282, 310433, 286, 313882), (17, 188, 253952, 191, 253952), (17, 122, 192512, 126, 196608), (19, 72, 127431, 76, 131072), (24, 35, 62686, 39, 65536), (32, 13, 21140, 15, 21140), (84, 3, 3158, 5, 3158), (86, 0, 771, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_1_25 : Cl 9 39 50 1 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 25 i) _ _ c9_39_1_25_0) (by decide +kernel)

private def c9_39_1_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g9 50 1 35) 377 0 [(17, 812, 507904, 815, 507904), (19, 681, 469674, 684, 466033), (19, 546, 425984, 549, 425984), (20, 423, 379418, 426, 375969), (19, 308, 327680, 311, 327680), (17, 214, 274432, 217, 274432), (17, 143, 212992, 146, 212992), (14, 88, 156278, 91, 161319), (17, 55, 106496, 57, 102400), (22, 28, 53052, 30, 53052), (33, 11, 18432, 13, 18432), (108, 2, 1837, 4, 1837), (55, 0, 1213, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_1_35 : Cl 9 39 50 1 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 35 i) _ _ c9_39_1_35_0) (by decide +kernel)

private def c9_39_1_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g9 50 1 45) 381 0 [(22, 818, 499321, 822, 502442), (21, 651, 455475, 654, 455475), (20, 506, 410462, 509, 407013), (20, 382, 362172, 385, 358723), (19, 272, 305834, 276, 309475), (15, 184, 252781, 187, 252781), (19, 127, 196608, 129, 192967), (17, 71, 126976, 74, 131072), (19, 38, 72817, 41, 76458), (28, 17, 29127, 20, 31554), (60, 5, 6664, 7, 6664), (121, 0, 546, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_1_45 : Cl 9 39 50 1 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 45 i) _ _ c9_39_1_45_0) (by decide +kernel)

private def c9_39_2_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 290000000000000000000000000000000000000 300000000000000000000000000000000000000 (Fd g9 50 2 5) 315 0 [(19, 749, 506083, 753, 502442), (21, 603, 455475, 608, 455475), (17, 458, 409600, 462, 409600), (19, 352, 360448, 356, 360448), (16, 248, 310203, 252, 310203), (15, 173, 257462, 177, 257462), (18, 114, 192752, 119, 196608), (16, 62, 122333, 66, 126702), (24, 32, 62686, 35, 62686), (30, 11, 20338, 13, 20338), (93, 2, 2137, 4, 2137), (27, 0, 2520, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_2_5 : Cl 9 39 50 2 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 5 i) _ _ c9_39_2_5_0) (by decide +kernel)

private def c9_39_2_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 250000000000000000000000000000000000000 260000000000000000000000000000000000000 (Fd g9 50 2 15) 309 0 [(18, 735, 505012, 740, 505012), (20, 597, 458752, 602, 458752), (18, 458, 412491, 463, 412491), (20, 345, 358723, 350, 358723), (17, 236, 299008, 241, 303104), (15, 159, 248100, 163, 248100), (13, 103, 191146, 107, 191146), (17, 66, 131072, 69, 131072), (24, 32, 62686, 36, 65536), (37, 10, 16384, 13, 18204), (110, 1, 1803, 3, 1202)] = true := by
  decide +kernel

private theorem C9_39_2_15 : Cl 9 39 50 2 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 15 i) _ _ c9_39_2_15_0) (by decide +kernel)

private def c9_39_2_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 210000000000000000000000000000000000000 220000000000000000000000000000000000000 (Fd g9 50 2 25) 302 0 [(19, 719, 502442, 725, 502442), (19, 574, 455111, 580, 455111), (17, 443, 409600, 448, 409600), (17, 337, 360448, 342, 360448), (17, 244, 311296, 249, 311296), (15, 164, 252781, 169, 257462), (15, 107, 196608, 111, 196608), (17, 63, 126976, 67, 131072), (21, 30, 62259, 34, 65536), (30, 11, 20338, 14, 22598), (90, 2, 2209, 4, 2209), (25, 0, 2730, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_2_25 : Cl 9 39 50 2 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 25 i) _ _ c9_39_2_25_0) (by decide +kernel)

private def c9_39_2_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 270000000000000000000000000000000000000 280000000000000000000000000000000000000 (Fd g9 50 2 35) 311 0 [(19, 738, 502442, 743, 502442), (21, 593, 455475, 598, 455475), (20, 448, 403563, 453, 403563), (17, 326, 352256, 330, 352256), (15, 235, 304274, 239, 304274), (15, 166, 252781, 170, 252781), (16, 109, 192238, 113, 192238), (16, 63, 126702, 66, 126702), (24, 32, 62686, 36, 65536), (37, 10, 16384, 13, 18204), (111, 1, 1787, 3, 1191)] = true := by
  decide +kernel

private theorem C9_39_2_35 : Cl 9 39 50 2 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 35 i) _ _ c9_39_2_35_0) (by decide +kernel)

private def c9_39_2_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 230000000000000000000000000000000000000 240000000000000000000000000000000000000 (Fd g9 50 2 45) 305 0 [(20, 723, 500143, 729, 500143), (19, 571, 451470, 577, 455111), (18, 440, 400926, 446, 404781), (16, 330, 358263, 335, 358263), (16, 243, 310203, 248, 310203), (18, 167, 250578, 172, 250578), (15, 100, 182564, 104, 182564), (14, 59, 126030, 62, 126030), (17, 33, 73728, 36, 73728), (24, 15, 31343, 17, 31343), (63, 4, 5285, 6, 5285), (65, 1, 1024, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_2_45 : Cl 9 39 50 2 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 45 i) _ _ c9_39_2_45_0) (by decide +kernel)

private def c9_39_3_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 880000000000000000000000000000000000000 890000000000000000000000000000000000000 (Fd g9 50 3 5) 343 0 [(20, 847, 503592, 850, 503592), (20, 694, 465650, 697, 465650), (19, 553, 422343, 556, 422343), (20, 431, 375969, 434, 375969), (20, 316, 324230, 320, 327680), (17, 218, 270336, 221, 274432), (17, 148, 217088, 151, 217088), (14, 93, 161319, 95, 161319), (15, 59, 112347, 61, 112347), (19, 34, 65536, 36, 65536), (23, 15, 26810, 18, 29789), (69, 5, 5782, 8, 6746), (70, 0, 949, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_3_5 : Cl 9 39 50 3 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 5 i) _ _ c9_39_3_5_0) (by decide +kernel)

private def c9_39_3_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 840000000000000000000000000000000000000 850000000000000000000000000000000000000 (Fd g9 50 3 15) 340 0 [(22, 841, 502442, 844, 502442), (23, 673, 455773, 676, 452794), (18, 514, 408636, 517, 408636), (17, 402, 368640, 405, 368640), (19, 307, 324039, 310, 324039), (14, 214, 277267, 217, 277267), (16, 156, 227191, 158, 222822), (15, 101, 168521, 104, 173202), (16, 62, 117964, 65, 117964), (21, 35, 65536, 37, 65536), (28, 15, 26699, 17, 26699), (70, 4, 4748, 6, 4748), (61, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_3_15 : Cl 9 39 50 3 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 15 i) _ _ c9_39_3_15_0) (by decide +kernel)

private def c9_39_3_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 800000000000000000000000000000000000000 810000000000000000000000000000000000000 (Fd g9 50 3 25) 338 0 [(20, 835, 503592, 838, 503592), (24, 682, 458752, 685, 458752), (20, 515, 410462, 518, 410462), (18, 391, 366230, 394, 366230), (18, 291, 316114, 294, 316114), (19, 205, 262144, 208, 262144), (20, 129, 193158, 133, 196608), (17, 71, 126976, 74, 126976), (18, 39, 77101, 41, 73246), (27, 19, 32768, 21, 32768), (45, 6, 8936, 8, 8936), (92, 1, 720, 2, 720)] = true := by
  decide +kernel

private theorem C9_39_3_25 : Cl 9 39 50 3 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 25 i) _ _ c9_39_3_25_0) (by decide +kernel)

private def c9_39_3_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 860000000000000000000000000000000000000 870000000000000000000000000000000000000 (Fd g9 50 3 35) 341 0 [(21, 840, 501350, 843, 501350), (22, 680, 458752, 683, 458752), (20, 527, 413911, 530, 413911), (21, 401, 360448, 404, 360448), (17, 286, 315392, 289, 315392), (19, 204, 258503, 208, 262144), (19, 129, 192967, 133, 196608), (18, 73, 127216, 77, 131072), (18, 39, 73246, 41, 73246), (27, 19, 32768, 21, 32768), (57, 6, 8192, 8, 8192), (82, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_3_35 : Cl 9 39 50 3 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 35 i) _ _ c9_39_3_35_0) (by decide +kernel)

private def c9_39_3_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 820000000000000000000000000000000000000 830000000000000000000000000000000000000 (Fd g9 50 3 45) 339 0 [(21, 834, 501350, 837, 501350), (21, 674, 458752, 677, 458752), (18, 528, 416346, 531, 416346), (18, 414, 373940, 417, 373940), (20, 312, 324230, 315, 324230), (15, 214, 276187, 217, 276187), (15, 152, 224694, 154, 220013), (16, 101, 170393, 104, 170393), (15, 60, 112347, 63, 117028), (21, 35, 65536, 37, 65536), (33, 14, 22528, 17, 24576), (86, 3, 3084, 5, 3084), (40, 0, 1680, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_3_45 : Cl 9 39 50 3 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 45 i) _ _ c9_39_3_45_0) (by decide +kernel)

private def c9_39_4_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fd g9 50 4 5) 302 0 [(21, 780, 501350, 784, 501350), (21, 620, 455475, 624, 455475), (18, 475, 408636, 479, 408636), (19, 363, 360448, 367, 360448), (18, 259, 308404, 263, 308404), (16, 175, 249036, 179, 253405), (15, 114, 191926, 118, 196608), (19, 70, 127431, 74, 131072), (24, 33, 62686, 36, 62686), (34, 11, 17873, 14, 19859), (90, 2, 2209, 4, 2209), (7, 0, 10922, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_4_5 : Cl 9 39 50 4 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 5 i) _ _ c9_39_4_5_0) (by decide +kernel)

private def c9_39_4_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 480000000000000000000000000000000000000 490000000000000000000000000000000000000 (Fd g9 50 4 15) 307 0 [(21, 790, 501350, 794, 501350), (21, 630, 455475, 634, 455475), (20, 484, 407013, 488, 407013), (18, 361, 358520, 365, 358520), (16, 263, 310203, 266, 310203), (16, 188, 262144, 191, 262144), (16, 124, 200977, 128, 205346), (15, 76, 145115, 79, 145115), (22, 43, 81139, 46, 81139), (26, 17, 31457, 19, 31457), (57, 5, 7021, 7, 7021), (59, 0, 1129, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_4_15 : Cl 9 39 50 4 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 15 i) _ _ c9_39_4_15_0) (by decide +kernel)

private def c9_39_4_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 440000000000000000000000000000000000000 450000000000000000000000000000000000000 (Fd g9 50 4 25) 303 0 [(21, 781, 501350, 785, 501350), (21, 621, 455475, 625, 455475), (19, 476, 407779, 480, 407779), (19, 359, 360448, 362, 356807), (17, 255, 303104, 259, 307200), (18, 176, 250578, 180, 250578), (15, 109, 187245, 112, 187245), (16, 67, 131072, 70, 131072), (18, 36, 73246, 39, 77101), (28, 16, 29127, 19, 31554), (65, 4, 5120, 6, 5120), (46, 0, 1456, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_4_25 : Cl 9 39 50 4 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 25 i) _ _ c9_39_4_25_0) (by decide +kernel)

private def c9_39_4_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 400000000000000000000000000000000000000 410000000000000000000000000000000000000 (Fd g9 50 4 35) 299 0 [(19, 771, 502442, 775, 502442), (21, 626, 458752, 630, 458752), (19, 480, 411420, 484, 411420), (20, 361, 358723, 365, 358723), (18, 252, 300694, 256, 304549), (20, 169, 241448, 173, 241448), (15, 97, 173202, 100, 173202), (15, 58, 117028, 61, 117028), (24, 31, 59837, 34, 59837), (30, 11, 20338, 13, 20338), (97, 2, 2048, 4, 2048), (1, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_4_35 : Cl 9 39 50 4 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 35 i) _ _ c9_39_4_35_0) (by decide +kernel)

private def c9_39_4_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 460000000000000000000000000000000000000 470000000000000000000000000000000000000 (Fd g9 50 4 45) 304 0 [(20, 782, 503592, 786, 503592), (21, 629, 455475, 633, 455475), (20, 483, 407013, 487, 407013), (18, 360, 358520, 364, 362375), (17, 262, 311296, 265, 307200), (15, 182, 257462, 186, 262144), (15, 124, 205970, 127, 205970), (14, 78, 151236, 81, 151236), (18, 46, 92521, 49, 92521), (24, 22, 42740, 24, 39891), (45, 7, 10426, 9, 10426), (77, 1, 862, 2, 862)] = true := by
  decide +kernel

private theorem C9_39_4_45 : Cl 9 39 50 4 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 45 i) _ _ c9_39_4_45_0) (by decide +kernel)

private def c9_39_6_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g9 50 6 5) 304 0 [(19, 822, 506083, 825, 506083), (20, 676, 465650, 679, 462201), (20, 535, 420810, 538, 417360), (19, 407, 371370, 411, 375011), (18, 300, 323824, 303, 323824), (17, 212, 274432, 215, 274432), (16, 142, 218453, 145, 218453), (17, 89, 155648, 92, 155648), (16, 50, 96119, 53, 100488), (19, 27, 54613, 29, 54613), (33, 12, 20480, 14, 20480), (90, 2, 2945, 4, 2209)] = true := by
  decide +kernel

private theorem C9_39_6_5 : Cl 9 39 50 6 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 5 i) _ _ c9_39_6_5_0) (by decide +kernel)

private def c9_39_6_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g9 50 6 15) 301 0 [(19, 815, 506083, 818, 506083), (24, 669, 458752, 672, 458752), (20, 501, 407013, 505, 410462), (18, 377, 358520, 381, 362375), (17, 278, 311296, 282, 315392), (19, 196, 254862, 201, 262144), (17, 123, 196608, 126, 196608), (19, 72, 127431, 76, 131072), (15, 36, 74898, 39, 79579), (26, 19, 34078, 22, 36700), (45, 6, 8936, 8, 8936), (62, 1, 1074, 2, 1074)] = true := by
  decide +kernel

private theorem C9_39_6_15 : Cl 9 39 50 6 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 15 i) _ _ c9_39_6_15_0) (by decide +kernel)

private def c9_39_6_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g9 50 6 25) 305 0 [(19, 821, 502442, 825, 506083), (20, 675, 462201, 679, 462201), (17, 535, 421888, 538, 421888), (18, 426, 381650, 429, 381650), (15, 322, 341723, 325, 341723), (17, 245, 294912, 248, 294912), (17, 169, 237568, 172, 237568), (16, 108, 179131, 111, 179131), (16, 65, 122333, 67, 122333), (23, 36, 65536, 38, 65536), (32, 13, 21140, 16, 23254), (74, 3, 3591, 5, 3591), (21, 0, 3276, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_6_25 : Cl 9 39 50 6 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 25 i) _ _ c9_39_6_25_0) (by decide +kernel)

private def c9_39_6_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g9 50 6 35) 302 0 [(21, 814, 501350, 818, 501350), (23, 654, 455773, 657, 452794), (19, 495, 407779, 498, 404138), (19, 378, 360448, 381, 360448), (18, 274, 312259, 277, 308404), (17, 189, 253952, 192, 253952), (18, 124, 196608, 126, 192752), (12, 71, 137029, 74, 142987), (18, 46, 88666, 49, 88666), (24, 22, 39891, 25, 42740), (49, 7, 9557, 10, 10922), (64, 1, 1040, 2, 1040)] = true := by
  decide +kernel

private theorem C9_39_6_35 : Cl 9 39 50 6 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 35 i) _ _ c9_39_6_35_0) (by decide +kernel)

private def c9_39_6_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g9 50 6 45) 300 0 [(20, 807, 503592, 810, 500143), (20, 654, 458752, 657, 458752), (19, 514, 411420, 518, 415061), (18, 395, 370085, 398, 370085), (18, 294, 323824, 297, 323824), (17, 206, 270336, 209, 270336), (16, 137, 214084, 140, 214084), (14, 86, 156278, 88, 156278), (16, 53, 104857, 55, 100488), (20, 28, 55188, 30, 55188), (33, 12, 20480, 14, 20480), (89, 2, 2978, 4, 2234)] = true := by
  decide +kernel

private theorem C9_39_6_45 : Cl 9 39 50 6 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 45 i) _ _ c9_39_6_45_0) (by decide +kernel)

private def c9_39_7_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 210000000000000000000000000000000000000 220000000000000000000000000000000000000 (Fd g9 50 7 5) 259 0 [(19, 722, 502442, 728, 502442), (21, 577, 455475, 582, 452198), (18, 432, 404781, 438, 404781), (17, 322, 356352, 327, 356352), (20, 229, 293187, 235, 296636), (17, 141, 229376, 145, 225280), (15, 83, 163840, 87, 163840), (18, 46, 96376, 50, 100231), (24, 20, 39891, 23, 42740), (39, 6, 10347, 8, 10347), (51, 1, 2621, 2, 1310)] = true := by
  decide +kernel

private theorem C9_39_7_5 : Cl 9 39 50 7 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 5 i) _ _ c9_39_7_5_0) (by decide +kernel)

private def c9_39_7_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 270000000000000000000000000000000000000 280000000000000000000000000000000000000 (Fd g9 50 7 15) 267 0 [(18, 741, 505012, 746, 505012), (21, 603, 458752, 608, 458752), (18, 457, 408636, 462, 408636), (20, 345, 358723, 350, 358723), (15, 236, 299593, 241, 304274), (16, 167, 249036, 172, 253405), (15, 107, 191926, 111, 191926), (15, 64, 131072, 67, 131072), (17, 35, 77824, 38, 77824), (23, 16, 32768, 18, 32768), (51, 5, 7864, 7, 7864), (38, 0, 1771, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_7_15 : Cl 9 39 50 7 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 15 i) _ _ c9_39_7_15_0) (by decide +kernel)

private def c9_39_7_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 230000000000000000000000000000000000000 240000000000000000000000000000000000000 (Fd g9 50 7 25) 261 0 [(20, 726, 500143, 732, 500143), (19, 574, 455111, 579, 451470), (17, 443, 405504, 448, 405504), (17, 338, 360448, 343, 360448), (17, 245, 311296, 249, 307200), (15, 165, 252781, 170, 257462), (16, 108, 192238, 112, 192238), (17, 62, 126976, 65, 122880), (21, 30, 62259, 33, 62259), (29, 11, 21065, 13, 21065), (73, 2, 3640, 4, 2730)] = true := by
  decide +kernel

private theorem C9_39_7_25 : Cl 9 39 50 7 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 25 i) _ _ c9_39_7_25_0) (by decide +kernel)

private def c9_39_7_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 290000000000000000000000000000000000000 300000000000000000000000000000000000000 (Fd g9 50 7 35) 268 0 [(20, 743, 500143, 748, 500143), (18, 591, 454896, 596, 454896), (17, 467, 413696, 471, 413696), (18, 360, 366230, 365, 370085), (17, 260, 315392, 264, 315392), (16, 179, 262144, 183, 262144), (18, 115, 192752, 120, 196608), (16, 63, 126702, 67, 131072), (24, 32, 62686, 36, 65536), (29, 11, 21065, 13, 21065), (75, 2, 3542, 4, 2656)] = true := by
  decide +kernel

private theorem C9_39_7_35 : Cl 9 39 50 7 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 35 i) _ _ c9_39_7_35_0) (by decide +kernel)

private def c9_39_7_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 250000000000000000000000000000000000000 260000000000000000000000000000000000000 (Fd g9 50 7 45) 264 0 [(19, 730, 502442, 735, 502442), (20, 585, 455302, 590, 455302), (18, 446, 404781, 452, 408636), (18, 336, 358520, 341, 358520), (17, 238, 303104, 243, 303104), (16, 160, 244667, 164, 244667), (14, 101, 186525, 105, 186525), (16, 62, 126702, 65, 126702), (23, 31, 62557, 35, 65536), (31, 10, 17476, 13, 19660), (72, 2, 2769, 4, 2769)] = true := by
  decide +kernel

private theorem C9_39_7_45 : Cl 9 39 50 7 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 45 i) _ _ c9_39_7_45_0) (by decide +kernel)

private def c9_39_8_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 800000000000000000000000000000000000000 810000000000000000000000000000000000000 (Fd g9 50 8 5) 300 0 [(21, 838, 504627, 841, 501350), (21, 677, 458752, 680, 458752), (17, 530, 413696, 534, 417792), (20, 422, 372520, 426, 375969), (20, 309, 324230, 312, 324230), (22, 210, 259023, 214, 262144), (18, 124, 192752, 127, 192752), (18, 72, 127216, 75, 131072), (16, 38, 78643, 40, 74274), (21, 20, 39321, 22, 39321), (42, 8, 12787, 10, 12787), (64, 1, 2080, 2, 1040)] = true := by
  decide +kernel

private theorem C9_39_8_5 : Cl 9 39 50 8 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 5 i) _ _ c9_39_8_5_0) (by decide +kernel)

private def c9_39_8_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 860000000000000000000000000000000000000 870000000000000000000000000000000000000 (Fd g9 50 8 15) 302 0 [(22, 843, 502442, 846, 502442), (23, 675, 455773, 678, 455773), (18, 516, 408636, 519, 408636), (18, 404, 370085, 407, 370085), (17, 303, 323584, 306, 323584), (18, 220, 273709, 223, 273709), (15, 146, 220013, 148, 215332), (16, 96, 161655, 99, 161655), (17, 57, 106496, 60, 106496), (22, 30, 56173, 32, 53052), (33, 12, 20480, 14, 20480), (83, 2, 2397, 4, 2397)] = true := by
  decide +kernel

private theorem C9_39_8_15 : Cl 9 39 50 8 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 15 i) _ _ c9_39_8_15_0) (by decide +kernel)

private def c9_39_8_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 820000000000000000000000000000000000000 830000000000000000000000000000000000000 (Fd g9 50 8 25) 300 0 [(22, 837, 502442, 840, 499321), (22, 669, 455631, 672, 455631), (21, 517, 409600, 520, 409600), (19, 387, 360448, 390, 360448), (17, 283, 315392, 286, 315392), (19, 202, 258503, 205, 258503), (19, 127, 192967, 130, 192967), (17, 72, 126976, 75, 131072), (18, 39, 73246, 42, 77101), (29, 19, 32768, 21, 32768), (60, 5, 6664, 7, 6664), (37, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_8_25 : Cl 9 39 50 8 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 25 i) _ _ c9_39_8_25_0) (by decide +kernel)

private def c9_39_8_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 880000000000000000000000000000000000000 890000000000000000000000000000000000000 (Fd g9 50 8 35) 303 0 [(21, 842, 501350, 845, 501350), (23, 682, 458752, 685, 458752), (21, 522, 409600, 525, 409600), (20, 391, 358723, 394, 358723), (18, 282, 308404, 285, 308404), (18, 198, 258288, 200, 254433), (19, 127, 192967, 131, 196608), (18, 72, 127216, 75, 127216), (25, 38, 65536, 40, 65536), (27, 14, 25206, 16, 25206), (63, 4, 5285, 6, 5285), (30, 0, 2259, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_8_35 : Cl 9 39 50 8 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 35 i) _ _ c9_39_8_35_0) (by decide +kernel)

private def c9_39_8_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 840000000000000000000000000000000000000 850000000000000000000000000000000000000 (Fd g9 50 8 45) 301 0 [(21, 836, 501350, 839, 501350), (21, 676, 458752, 679, 458752), (18, 530, 416346, 533, 416346), (20, 416, 372520, 419, 372520), (19, 303, 320398, 306, 320398), (22, 210, 259023, 214, 262144), (17, 124, 192512, 127, 192512), (18, 75, 131072, 77, 131072), (20, 39, 72434, 42, 75883), (28, 17, 29127, 20, 31554), (57, 5, 7021, 7, 7021), (40, 0, 1680, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_8_45 : Cl 9 39 50 8 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 45 i) _ _ c9_39_8_45_0) (by decide +kernel)

private def c9_39_9_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 440000000000000000000000000000000000000 450000000000000000000000000000000000000 (Fd g9 50 9 5) 274 0 [(20, 784, 503592, 788, 503592), (21, 631, 458752, 635, 458752), (19, 485, 411420, 489, 411420), (19, 366, 364088, 370, 360448), (18, 262, 308404, 266, 308404), (16, 178, 253405, 182, 257774), (16, 117, 196608, 120, 196608), (19, 69, 127431, 73, 131072), (22, 33, 62415, 36, 65536), (33, 12, 20480, 15, 22528), (71, 2, 2808, 4, 2808)] = true := by
  decide +kernel

private theorem C9_39_9_5 : Cl 9 39 50 9 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 5 i) _ _ c9_39_9_5_0) (by decide +kernel)

private def c9_39_9_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 400000000000000000000000000000000000000 410000000000000000000000000000000000000 (Fd g9 50 9 15) 271 0 [(21, 774, 501350, 778, 501350), (20, 614, 455302, 618, 455302), (17, 476, 413696, 480, 413696), (17, 370, 368640, 374, 368640), (15, 275, 322998, 279, 322998), (17, 202, 274432, 205, 270336), (16, 132, 214084, 135, 209715), (15, 81, 154477, 84, 154477), (17, 46, 90112, 49, 94208), (20, 23, 48289, 25, 48289), (34, 9, 15887, 11, 15887), (62, 1, 3223, 3, 2148)] = true := by
  decide +kernel

private theorem C9_39_9_15 : Cl 9 39 50 9 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 15 i) _ _ c9_39_9_15_0) (by decide +kernel)

private def c9_39_9_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 460000000000000000000000000000000000000 470000000000000000000000000000000000000 (Fd g9 50 9 25) 275 0 [(20, 785, 503592, 789, 503592), (21, 631, 455475, 636, 458752), (18, 486, 408636, 490, 412491), (22, 373, 358887, 377, 358887), (15, 254, 308955, 257, 308955), (17, 184, 258048, 187, 253952), (16, 118, 196608, 121, 196608), (19, 70, 127431, 74, 131072), (24, 33, 62686, 37, 65536), (27, 12, 22685, 14, 22685), (66, 3, 4032, 5, 4032), (10, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_9_25 : Cl 9 39 50 9 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 25 i) _ _ c9_39_9_25_0) (by decide +kernel)

private def c9_39_9_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fd g9 50 9 35) 272 0 [(19, 775, 502442, 779, 502442), (21, 630, 458752, 634, 458752), (18, 484, 412491, 488, 412491), (18, 371, 366230, 375, 366230), (17, 271, 315392, 275, 315392), (19, 189, 258503, 193, 258503), (16, 116, 196608, 119, 196608), (18, 68, 127216, 72, 131072), (24, 33, 62686, 37, 65536), (36, 11, 18724, 14, 20597), (66, 2, 3024, 3, 2016)] = true := by
  decide +kernel

private theorem C9_39_9_35 : Cl 9 39 50 9 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 35 i) _ _ c9_39_9_35_0) (by decide +kernel)

private def c9_39_9_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 480000000000000000000000000000000000000 490000000000000000000000000000000000000 (Fd g9 50 9 45) 276 0 [(22, 785, 499321, 789, 499321), (21, 618, 452198, 622, 452198), (21, 474, 403046, 478, 403046), (18, 345, 350810, 349, 350810), (17, 250, 303104, 253, 299008), (15, 172, 248100, 175, 248100), (15, 116, 196608, 119, 196608), (20, 71, 127622, 75, 131072), (22, 33, 62415, 36, 65536), (34, 12, 19859, 15, 21845), (71, 2, 2808, 4, 2808)] = true := by
  decide +kernel

private theorem C9_39_9_45 : Cl 9 39 50 9 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 45 i) _ _ c9_39_9_45_0) (by decide +kernel)

private def c9_39_11_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g9 50 11 5) 283 0 [(21, 824, 501350, 828, 504627), (22, 663, 455631, 667, 458752), (20, 510, 407013, 514, 410462), (21, 386, 360448, 389, 360448), (18, 271, 308404, 274, 308404), (18, 187, 250578, 190, 250578), (17, 119, 192512, 122, 192512), (18, 70, 127216, 73, 127216), (23, 36, 65536, 38, 65536), (35, 13, 21202, 16, 23130), (70, 2, 3799, 4, 2849)] = true := by
  decide +kernel

private theorem C9_39_11_5 : Cl 9 39 50 11 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 5 i) _ _ c9_39_11_5_0) (by decide +kernel)

private def c9_39_11_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g9 50 11 15) 280 0 [(21, 817, 501350, 821, 504627), (23, 656, 455773, 660, 455773), (14, 498, 413380, 501, 413380), (19, 409, 371370, 413, 375011), (18, 302, 327680, 305, 327680), (17, 213, 274432, 216, 274432), (15, 143, 220013, 146, 220013), (16, 93, 161655, 96, 161655), (17, 54, 102400, 57, 106496), (21, 28, 55705, 30, 52428), (32, 11, 19026, 13, 19026), (67, 2, 2978, 4, 2978)] = true := by
  decide +kernel

private theorem C9_39_11_15 : Cl 9 39 50 11 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 15 i) _ _ c9_39_11_15_0) (by decide +kernel)

private def c9_39_11_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g9 50 11 25) 278 0 [(20, 810, 503592, 813, 503592), (24, 656, 455902, 660, 455902), (18, 491, 408636, 494, 408636), (19, 379, 360448, 382, 360448), (17, 275, 315392, 278, 311296), (18, 194, 258288, 197, 258288), (18, 124, 196608, 127, 196608), (18, 70, 127216, 74, 131072), (20, 36, 68985, 39, 72434), (29, 15, 25746, 18, 28086), (58, 4, 5748, 6, 5748), (19, 0, 3640, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_11_25 : Cl 9 39 50 11 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 25 i) _ _ c9_39_11_25_0) (by decide +kernel)

private def c9_39_11_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g9 50 11 35) 281 0 [(20, 817, 503592, 820, 503592), (22, 664, 458752, 667, 458752), (17, 511, 413696, 514, 413696), (18, 404, 373940, 407, 373940), (19, 302, 324039, 305, 324039), (14, 209, 277267, 212, 277267), (16, 151, 227191, 153, 222822), (18, 96, 161912, 99, 161912), (18, 52, 96376, 55, 100231), (20, 26, 51738, 28, 51738), (30, 11, 20338, 13, 20338), (69, 2, 2891, 4, 2891)] = true := by
  decide +kernel

private theorem C9_39_11_35 : Cl 9 39 50 11 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 35 i) _ _ c9_39_11_35_0) (by decide +kernel)

private def c9_39_11_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g9 50 11 45) 279 0 [(19, 810, 506083, 813, 502442), (24, 663, 455902, 667, 455902), (20, 497, 407013, 501, 407013), (19, 374, 360448, 377, 360448), (18, 270, 308404, 273, 308404), (15, 186, 257462, 189, 257462), (15, 128, 205970, 131, 205970), (15, 81, 149796, 84, 149796), (18, 48, 92521, 51, 96376), (24, 23, 42740, 25, 42740), (40, 8, 13443, 10, 13443), (52, 1, 2570, 2, 1285)] = true := by
  decide +kernel

private theorem C9_39_11_45 : Cl 9 39 50 11 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 45 i) _ _ c9_39_11_45_0) (by decide +kernel)

private def c9_39_12_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 230000000000000000000000000000000000000 240000000000000000000000000000000000000 (Fd g9 50 12 5) 245 0 [(19, 729, 502442, 735, 502442), (21, 584, 455475, 589, 452198), (18, 439, 404781, 444, 404781), (19, 328, 353166, 333, 353166), (17, 226, 294912, 231, 294912), (15, 150, 238738, 154, 238738), (14, 96, 181484, 100, 181484), (18, 57, 115651, 61, 115651), (22, 26, 53052, 29, 53052), (37, 9, 16384, 11, 16384), (45, 1, 2978, 2, 1489)] = true := by
  decide +kernel

private theorem C9_39_12_5 : Cl 9 39 50 12 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 5 i) _ _ c9_39_12_5_0) (by decide +kernel)

private def c9_39_12_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 290000000000000000000000000000000000000 300000000000000000000000000000000000000 (Fd g9 50 12 15) 251 0 [(20, 747, 503592, 751, 500143), (20, 594, 455302, 599, 455302), (19, 456, 407779, 461, 407779), (18, 339, 358520, 343, 354665), (18, 241, 300694, 246, 304549), (15, 159, 243419, 163, 243419), (18, 103, 181187, 107, 181187), (16, 55, 113595, 58, 113595), (18, 28, 61680, 31, 61680), (28, 12, 24272, 14, 24272), (61, 2, 4369, 4, 3276)] = true := by
  decide +kernel

private theorem C9_39_12_15 : Cl 9 39 50 12 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 15 i) _ _ c9_39_12_15_0) (by decide +kernel)

private def c9_39_12_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 250000000000000000000000000000000000000 260000000000000000000000000000000000000 (Fd g9 50 12 25) 247 0 [(18, 733, 505012, 738, 501157), (19, 595, 458752, 600, 458752), (18, 462, 412491, 468, 416346), (18, 350, 366230, 355, 366230), (17, 250, 311296, 255, 311296), (18, 169, 250578, 174, 250578), (15, 102, 187245, 106, 187245), (15, 60, 126390, 63, 121709), (23, 31, 62557, 35, 65536), (34, 10, 17873, 13, 19859), (52, 2, 3855, 3, 2570)] = true := by
  decide +kernel

private theorem C9_39_12_25 : Cl 9 39 50 12 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 25 i) _ _ c9_39_12_25_0) (by decide +kernel)

private def c9_39_12_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 210000000000000000000000000000000000000 220000000000000000000000000000000000000 (Fd g9 50 12 35) 241 0 [(20, 717, 500143, 723, 500143), (18, 565, 454896, 571, 454896), (21, 440, 403046, 446, 403046), (19, 312, 345884, 318, 349525), (16, 212, 288358, 218, 292727), (17, 142, 229376, 147, 229376), (15, 83, 159158, 88, 168521), (20, 46, 93130, 50, 96579), (23, 18, 38725, 21, 38725), (52, 5, 7710, 8, 8995), (20, 0, 3449, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_12_35 : Cl 9 39 50 12 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 35 i) _ _ c9_39_12_35_0) (by decide +kernel)

private def c9_39_12_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 270000000000000000000000000000000000000 280000000000000000000000000000000000000 (Fd g9 50 12 45) 249 0 [(19, 736, 502442, 741, 502442), (20, 591, 455302, 596, 455302), (18, 453, 408636, 458, 408636), (20, 341, 355274, 346, 355274), (19, 233, 294912, 238, 298552), (17, 148, 229376, 152, 229376), (14, 89, 171401, 93, 171401), (15, 53, 112347, 56, 112347), (18, 28, 61680, 31, 61680), (28, 12, 24272, 14, 24272), (61, 2, 4369, 4, 3276)] = true := by
  decide +kernel

private theorem C9_39_12_45 : Cl 9 39 50 12 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 45 i) _ _ c9_39_12_45_0) (by decide +kernel)

private def c9_39_13_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 820000000000000000000000000000000000000 830000000000000000000000000000000000000 (Fd g9 50 13 5) 283 0 [(20, 840, 503592, 843, 503592), (25, 687, 458752, 690, 458752), (19, 513, 411420, 516, 407779), (18, 395, 366230, 398, 366230), (18, 295, 319969, 298, 319969), (20, 208, 262144, 211, 262144), (19, 129, 196608, 132, 196608), (18, 72, 127216, 76, 131072), (20, 38, 72434, 40, 68985), (26, 17, 31457, 19, 31457), (57, 5, 7021, 7, 7021), (23, 0, 2978, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_13_5 : Cl 9 39 50 13 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 5 i) _ _ c9_39_13_5_0) (by decide +kernel)

private def c9_39_13_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 880000000000000000000000000000000000000 890000000000000000000000000000000000000 (Fd g9 50 13 15) 285 0 [(22, 845, 502442, 848, 502442), (23, 677, 455773, 680, 455773), (19, 518, 411420, 521, 411420), (17, 400, 368640, 402, 364544), (18, 305, 323824, 308, 323824), (16, 217, 275251, 220, 275251), (15, 151, 224694, 153, 220013), (17, 100, 163840, 103, 167936), (15, 58, 112347, 60, 107666), (21, 33, 62259, 35, 62259), (26, 14, 26214, 16, 26214), (60, 4, 5553, 6, 5553), (16, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_13_15 : Cl 9 39 50 13 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 15 i) _ _ c9_39_13_15_0) (by decide +kernel)

private def c9_39_13_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 840000000000000000000000000000000000000 850000000000000000000000000000000000000 (Fd g9 50 13 25) 283 0 [(21, 839, 501350, 842, 501350), (23, 679, 458752, 682, 458752), (21, 519, 409600, 522, 409600), (21, 388, 357171, 391, 357171), (18, 274, 304549, 277, 304549), (18, 190, 250578, 193, 250578), (16, 122, 192238, 125, 192238), (19, 76, 131072, 78, 131072), (22, 38, 68656, 41, 71777), (32, 15, 25368, 18, 27482), (72, 3, 3692, 5, 3692)] = true := by
  decide +kernel

private theorem C9_39_13_25 : Cl 9 39 50 13 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 25 i) _ _ c9_39_13_25_0) (by decide +kernel)

private def c9_39_13_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 800000000000000000000000000000000000000 810000000000000000000000000000000000000 (Fd g9 50 13 35) 281 0 [(21, 833, 501350, 836, 501350), (22, 673, 458752, 676, 458752), (17, 520, 413696, 523, 413696), (20, 413, 372520, 416, 372520), (19, 300, 320398, 303, 320398), (20, 208, 262144, 211, 262144), (20, 128, 193158, 132, 196608), (17, 70, 126976, 73, 126976), (18, 38, 73246, 40, 73246), (28, 18, 31554, 20, 31554), (56, 5, 7149, 7, 7149), (23, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_13_35 : Cl 9 39 50 13 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 35 i) _ _ c9_39_13_35_0) (by decide +kernel)

private def c9_39_13_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 860000000000000000000000000000000000000 870000000000000000000000000000000000000 (Fd g9 50 13 45) 284 0 [(21, 838, 501350, 841, 501350), (21, 678, 458752, 681, 458752), (20, 531, 410462, 535, 413911), (18, 406, 370085, 409, 370085), (18, 305, 323824, 308, 323824), (16, 217, 275251, 220, 275251), (15, 151, 224694, 153, 220013), (17, 100, 163840, 103, 167936), (15, 58, 112347, 60, 112347), (21, 33, 62259, 35, 62259), (26, 14, 26214, 16, 26214), (60, 4, 5553, 6, 5553), (16, 0, 4369, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_13_45 : Cl 9 39 50 13 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 45 i) _ _ c9_39_13_45_0) (by decide +kernel)

private def c9_39_14_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 460000000000000000000000000000000000000 470000000000000000000000000000000000000 (Fd g9 50 14 5) 261 0 [(19, 788, 506083, 792, 506083), (23, 642, 458752, 646, 458752), (18, 482, 408636, 486, 408636), (21, 370, 360448, 374, 360448), (17, 255, 303104, 259, 307200), (14, 177, 257102, 180, 257102), (15, 123, 205970, 126, 205970), (15, 77, 145115, 80, 145115), (18, 44, 88666, 47, 88666), (26, 20, 36700, 23, 39321), (47, 6, 9972, 8, 9972), (28, 0, 2427, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_14_5 : Cl 9 39 50 14 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 5 i) _ _ c9_39_14_5_0) (by decide +kernel)

private def c9_39_14_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fd g9 50 14 15) 258 0 [(21, 778, 501350, 782, 501350), (21, 618, 455475, 622, 455475), (19, 473, 407779, 477, 407779), (17, 356, 360448, 360, 360448), (17, 263, 311296, 267, 315392), (17, 183, 258048, 186, 258048), (16, 117, 196608, 120, 196608), (19, 69, 127431, 73, 131072), (23, 32, 62557, 36, 65536), (36, 11, 18724, 14, 20597), (52, 2, 3855, 3, 2570)] = true := by
  decide +kernel

private theorem C9_39_14_15 : Cl 9 39 50 14 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 15 i) _ _ c9_39_14_15_0) (by decide +kernel)

private def c9_39_14_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 480000000000000000000000000000000000000 490000000000000000000000000000000000000 (Fd g9 50 14 25) 262 0 [(19, 788, 502442, 792, 502442), (23, 643, 458752, 646, 455773), (18, 483, 408636, 487, 408636), (19, 371, 360448, 375, 364088), (16, 267, 314572, 270, 314572), (17, 191, 262144, 194, 262144), (15, 124, 205970, 127, 205970), (14, 78, 151236, 81, 151236), (16, 47, 96119, 49, 96119), (21, 24, 49152, 26, 45875), (34, 9, 15887, 11, 15887), (50, 2, 4012, 3, 2674)] = true := by
  decide +kernel

private theorem C9_39_14_25 : Cl 9 39 50 14 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 25 i) _ _ c9_39_14_25_0) (by decide +kernel)

private def c9_39_14_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 440000000000000000000000000000000000000 450000000000000000000000000000000000000 (Fd g9 50 14 35) 259 0 [(19, 779, 502442, 783, 502442), (22, 634, 458752, 638, 458752), (17, 481, 409600, 485, 413696), (18, 374, 366230, 378, 366230), (19, 274, 313116, 278, 313116), (17, 184, 258048, 187, 253952), (16, 118, 196608, 121, 196608), (20, 70, 127622, 74, 131072), (21, 32, 62259, 35, 65536), (33, 12, 20480, 15, 22528), (57, 2, 4681, 4, 3510)] = true := by
  decide +kernel

private theorem C9_39_14_35 : Cl 9 39 50 14 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 35 i) _ _ c9_39_14_35_0) (by decide +kernel)

private def c9_39_14_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 400000000000000000000000000000000000000 410000000000000000000000000000000000000 (Fd g9 50 14 45) 256 0 [(20, 769, 500143, 773, 500143), (19, 617, 458752, 621, 458752), (17, 485, 413696, 489, 413696), (18, 378, 370085, 382, 370085), (16, 277, 323310, 281, 323310), (21, 198, 262144, 202, 262144), (16, 115, 192238, 119, 196608), (18, 68, 127216, 72, 131072), (22, 34, 65536, 36, 65536), (32, 12, 21140, 15, 23254), (57, 2, 4681, 4, 3510)] = true := by
  decide +kernel

private theorem C9_39_14_45 : Cl 9 39 50 14 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 45 i) _ _ c9_39_14_45_0) (by decide +kernel)

private def c9_39_16_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g9 50 16 5) 266 0 [(19, 813, 506083, 816, 502442), (24, 667, 458752, 670, 458752), (19, 499, 407779, 503, 411420), (15, 381, 365129, 385, 369810), (17, 297, 323584, 301, 327680), (16, 214, 279620, 217, 279620), (14, 147, 226855, 150, 226855), (16, 99, 170393, 102, 170393), (17, 58, 110592, 61, 114688), (19, 30, 61895, 32, 58254), (28, 13, 24272, 15, 24272), (62, 3, 5371, 5, 4297)] = true := by
  decide +kernel

private theorem C9_39_16_5 : Cl 9 39 50 16 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 5 i) _ _ c9_39_16_5_0) (by decide +kernel)

private def c9_39_16_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g9 50 16 15) 269 0 [(19, 820, 506083, 823, 502442), (24, 674, 458752, 677, 458752), (20, 506, 407013, 510, 410462), (19, 382, 360448, 385, 360448), (17, 278, 315392, 281, 315392), (19, 197, 258503, 200, 258503), (17, 123, 196608, 126, 196608), (19, 72, 127431, 76, 131072), (20, 36, 68985, 39, 72434), (28, 15, 26699, 18, 29127), (55, 4, 6068, 6, 6068), (12, 0, 5957, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_16_15 : Cl 9 39 50 16 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 15 i) _ _ c9_39_16_15_0) (by decide +kernel)

private def c9_39_16_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g9 50 16 25) 266 0 [(17, 813, 507904, 816, 507904), (20, 682, 469099, 685, 465650), (20, 540, 424259, 543, 420810), (20, 411, 372520, 415, 375969), (19, 298, 324039, 301, 320398), (21, 205, 262144, 208, 262144), (17, 121, 192512, 125, 196608), (19, 71, 127431, 75, 131072), (22, 35, 65536, 38, 68656), (28, 14, 26699, 16, 26699), (63, 3, 4228, 5, 4228)] = true := by
  decide +kernel

private theorem C9_39_16_25 : Cl 9 39 50 16 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 25 i) _ _ c9_39_16_25_0) (by decide +kernel)

private def c9_39_16_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g9 50 16 35) 269 0 [(21, 819, 501350, 823, 504627), (20, 659, 458752, 662, 458752), (18, 520, 416346, 523, 416346), (18, 406, 373940, 409, 373940), (19, 304, 324039, 307, 324039), (16, 211, 275251, 214, 275251), (15, 145, 220013, 148, 224694), (17, 95, 163840, 98, 163840), (16, 53, 100488, 56, 104857), (24, 28, 51289, 31, 54138), (30, 10, 18078, 12, 18078), (55, 2, 3640, 4, 3640)] = true := by
  decide +kernel

private theorem C9_39_16_35 : Cl 9 39 50 16 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 35 i) _ _ c9_39_16_35_0) (by decide +kernel)

private def c9_39_16_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g9 50 16 45) 267 0 [(19, 812, 502442, 816, 506083), (23, 667, 458752, 670, 458752), (20, 506, 407013, 510, 410462), (21, 382, 360448, 385, 360448), (18, 267, 304549, 270, 304549), (15, 184, 257462, 187, 257462), (19, 125, 192967, 129, 196608), (17, 70, 126976, 73, 131072), (22, 37, 68656, 40, 71777), (31, 14, 24029, 17, 26214), (62, 3, 5371, 5, 4297)] = true := by
  decide +kernel

private theorem C9_39_16_45 : Cl 9 39 50 16 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 45 i) _ _ c9_39_16_45_0) (by decide +kernel)

private def c9_39_17_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 250000000000000000000000000000000000000 260000000000000000000000000000000000000 (Fd g9 50 17 5) 237 0 [(20, 736, 503592, 741, 500143), (19, 583, 455111, 588, 455111), (17, 452, 409600, 457, 409600), (19, 346, 360448, 351, 360448), (17, 242, 307200, 247, 307200), (16, 163, 249036, 167, 249036), (14, 103, 191566, 107, 191566), (17, 63, 126976, 67, 131072), (22, 30, 62415, 34, 65536), (34, 10, 17873, 13, 19859), (42, 2, 4795, 3, 3196)] = true := by
  decide +kernel

private theorem C9_39_17_5 : Cl 9 39 50 17 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 5 i) _ _ c9_39_17_5_0) (by decide +kernel)

private def c9_39_17_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 210000000000000000000000000000000000000 220000000000000000000000000000000000000 (Fd g9 50 17 15) 231 0 [(19, 720, 502442, 726, 502442), (20, 575, 455302, 581, 455302), (19, 436, 404138, 442, 404138), (18, 320, 350810, 326, 354665), (17, 224, 294912, 229, 299008), (14, 148, 241979, 152, 241979), (15, 97, 182564, 101, 182564), (14, 56, 120989, 60, 126030), (21, 30, 62259, 34, 65536), (27, 11, 22685, 13, 22685), (47, 2, 5698, 4, 4274)] = true := by
  decide +kernel

private theorem C9_39_17_15 : Cl 9 39 50 17 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 15 i) _ _ c9_39_17_15_0) (by decide +kernel)

private def c9_39_17_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 270000000000000000000000000000000000000 280000000000000000000000000000000000000 (Fd g9 50 17 25) 238 0 [(19, 739, 502442, 744, 502442), (21, 594, 455475, 599, 455475), (19, 448, 404138, 453, 404138), (18, 332, 354665, 337, 354665), (16, 235, 301465, 240, 305834), (15, 162, 248100, 166, 248100), (16, 105, 187869, 109, 187869), (17, 60, 118784, 64, 122880), (23, 29, 59578, 32, 59578), (34, 9, 15887, 12, 17873), (40, 2, 5041, 3, 3360)] = true := by
  decide +kernel

private theorem C9_39_17_25 : Cl 9 39 50 17 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 25 i) _ _ c9_39_17_25_0) (by decide +kernel)

private def c9_39_17_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 230000000000000000000000000000000000000 240000000000000000000000000000000000000 (Fd g9 50 17 35) 234 0 [(20, 724, 500143, 730, 500143), (19, 571, 451470, 577, 451470), (19, 441, 404138, 447, 407779), (18, 324, 350810, 330, 354665), (19, 228, 294912, 233, 294912), (15, 143, 229376, 148, 234057), (14, 91, 176443, 95, 176443), (16, 54, 113595, 57, 113595), (18, 27, 61680, 30, 61680), (27, 11, 22685, 13, 22685), (49, 2, 5461, 4, 4096)] = true := by
  decide +kernel

private theorem C9_39_17_35 : Cl 9 39 50 17 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 35 i) _ _ c9_39_17_35_0) (by decide +kernel)

private def c9_39_17_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 290000000000000000000000000000000000000 300000000000000000000000000000000000000 (Fd g9 50 17 45) 240 0 [(18, 742, 505012, 747, 505012), (22, 604, 455631, 609, 455631), (20, 451, 403563, 456, 403563), (18, 329, 350810, 334, 354665), (19, 233, 294912, 237, 294912), (17, 148, 229376, 152, 229376), (17, 89, 163840, 93, 167936), (18, 47, 96376, 50, 96376), (21, 21, 42598, 24, 45875), (31, 7, 13107, 10, 15291), (39, 1, 3449, 3, 3449)] = true := by
  decide +kernel

private theorem C9_39_17_45 : Cl 9 39 50 17 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 45 i) _ _ c9_39_17_45_0) (by decide +kernel)

private def c9_39_18_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 840000000000000000000000000000000000000 850000000000000000000000000000000000000 (Fd g9 50 18 5) 272 0 [(22, 842, 502442, 845, 502442), (23, 674, 455773, 677, 455773), (20, 515, 410462, 518, 410462), (17, 391, 364544, 394, 364544), (17, 296, 319488, 299, 319488), (18, 214, 269854, 217, 269854), (16, 141, 214084, 144, 214084), (14, 90, 161319, 92, 156278), (18, 56, 104086, 59, 104086), (22, 28, 53052, 30, 53052), (32, 11, 19026, 13, 19026), (53, 2, 3780, 4, 3780)] = true := by
  decide +kernel

private theorem C9_39_18_5 : Cl 9 39 50 18 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 5 i) _ _ c9_39_18_5_0) (by decide +kernel)

private def c9_39_18_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 800000000000000000000000000000000000000 810000000000000000000000000000000000000 (Fd g9 50 18 15) 270 0 [(20, 836, 503592, 839, 503592), (24, 683, 458752, 686, 458752), (22, 515, 405699, 519, 408819), (20, 379, 355274, 382, 355274), (18, 271, 304549, 274, 304549), (17, 188, 253952, 191, 253952), (17, 123, 192512, 126, 192512), (18, 74, 131072, 76, 131072), (19, 38, 72817, 41, 76458), (30, 17, 29378, 20, 31638), (58, 4, 5748, 6, 5748), (7, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_18_15 : Cl 9 39 50 18 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 15 i) _ _ c9_39_18_15_0) (by decide +kernel)

private def c9_39_18_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 860000000000000000000000000000000000000 870000000000000000000000000000000000000 (Fd g9 50 18 25) 273 0 [(21, 841, 501350, 844, 501350), (23, 681, 458752, 684, 458752), (19, 521, 411420, 524, 411420), (20, 402, 365621, 405, 365621), (18, 291, 316114, 294, 316114), (19, 204, 258503, 208, 262144), (19, 130, 196608, 133, 196608), (19, 73, 127431, 77, 131072), (21, 37, 68812, 40, 72089), (25, 16, 30037, 18, 30037), (51, 5, 7864, 7, 7864), (18, 0, 3855, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_18_25 : Cl 9 39 50 18 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 25 i) _ _ c9_39_18_25_0) (by decide +kernel)

private def c9_39_18_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 820000000000000000000000000000000000000 830000000000000000000000000000000000000 (Fd g9 50 18 35) 271 0 [(21, 835, 501350, 838, 501350), (22, 675, 458752, 678, 458752), (17, 522, 413696, 525, 413696), (17, 415, 376832, 418, 376832), (21, 317, 324403, 321, 327680), (18, 214, 269854, 217, 269854), (18, 140, 208173, 143, 208173), (17, 84, 147456, 87, 147456), (17, 47, 90112, 49, 90112), (22, 24, 46811, 26, 46811), (35, 9, 15420, 11, 15420), (46, 2, 4369, 3, 2912)] = true := by
  decide +kernel

private theorem C9_39_18_35 : Cl 9 39 50 18 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 35 i) _ _ c9_39_18_35_0) (by decide +kernel)

private def c9_39_18_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 880000000000000000000000000000000000000 890000000000000000000000000000000000000 (Fd g9 50 18 45) 273 0 [(21, 840, 501350, 843, 501350), (22, 680, 458752, 683, 458752), (17, 527, 413696, 530, 413696), (17, 420, 376832, 423, 376832), (22, 323, 327680, 326, 327680), (17, 214, 270336, 217, 270336), (17, 144, 212992, 147, 212992), (20, 89, 148318, 92, 148318), (19, 45, 83740, 48, 87381), (24, 21, 39891, 23, 37042), (44, 7, 10668, 9, 10668), (33, 1, 2048, 2, 2048)] = true := by
  decide +kernel

private theorem C9_39_18_45 : Cl 9 39 50 18 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 45 i) _ _ c9_39_18_45_0) (by decide +kernel)

private def c9_39_19_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 480000000000000000000000000000000000000 490000000000000000000000000000000000000 (Fd g9 50 19 5) 252 0 [(21, 791, 501350, 795, 501350), (22, 631, 455631, 635, 455631), (21, 478, 403046, 482, 403046), (19, 350, 353166, 354, 353166), (19, 248, 294912, 252, 298552), (15, 163, 243419, 166, 243419), (15, 108, 187245, 111, 187245), (17, 66, 126976, 69, 126976), (19, 34, 69176, 37, 72817), (30, 14, 24858, 17, 27118), (54, 3, 4946, 5, 4946)] = true := by
  decide +kernel

private theorem C9_39_19_5 : Cl 9 39 50 19 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 5 i) _ _ c9_39_19_5_0) (by decide +kernel)

private def c9_39_19_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 440000000000000000000000000000000000000 450000000000000000000000000000000000000 (Fd g9 50 19 15) 250 0 [(20, 782, 503592, 786, 503592), (22, 629, 455631, 633, 455631), (18, 477, 408636, 481, 408636), (19, 365, 360448, 369, 360448), (17, 261, 311296, 265, 311296), (15, 181, 257462, 185, 262144), (14, 123, 206690, 126, 206690), (15, 79, 149796, 82, 149796), (19, 45, 91022, 48, 91022), (22, 20, 40569, 23, 43690), (38, 7, 12398, 9, 12398), (31, 1, 4369, 2, 2184)] = true := by
  decide +kernel

private theorem C9_39_19_15 : Cl 9 39 50 19 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 15 i) _ _ c9_39_19_15_0) (by decide +kernel)

private def c9_39_19_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 400000000000000000000000000000000000000 410000000000000000000000000000000000000 (Fd g9 50 19 25) 247 0 [(19, 772, 502442, 776, 502442), (21, 627, 458752, 631, 458752), (15, 480, 411940, 485, 416621), (18, 386, 373940, 390, 373940), (18, 284, 323824, 288, 323824), (16, 196, 270882, 199, 266513), (16, 131, 214084, 134, 209715), (15, 80, 154477, 83, 154477), (20, 45, 89680, 48, 89680), (26, 19, 36700, 22, 39321), (50, 5, 8024, 7, 8024), (13, 0, 5461, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_19_25 : Cl 9 39 50 19 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 25 i) _ _ c9_39_19_25_0) (by decide +kernel)

private def c9_39_19_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 460000000000000000000000000000000000000 470000000000000000000000000000000000000 (Fd g9 50 19 35) 251 0 [(20, 783, 503592, 787, 503592), (22, 630, 455631, 634, 455631), (18, 478, 408636, 482, 408636), (20, 366, 358723, 370, 358723), (18, 257, 304549, 261, 304549), (15, 174, 252781, 177, 252781), (16, 117, 196608, 120, 196608), (19, 69, 127431, 73, 131072), (23, 33, 62557, 36, 65536), (30, 12, 22598, 14, 22598), (50, 2, 5349, 4, 4012)] = true := by
  decide +kernel

private theorem C9_39_19_35 : Cl 9 39 50 19 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 35 i) _ _ c9_39_19_35_0) (by decide +kernel)

private def c9_39_19_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fd g9 50 19 45) 248 0 [(20, 773, 500143, 777, 500143), (20, 620, 455302, 625, 458752), (18, 482, 412491, 486, 412491), (21, 369, 360448, 373, 360448), (19, 254, 302193, 258, 302193), (16, 167, 244667, 171, 249036), (14, 108, 191566, 111, 191566), (17, 68, 131072, 71, 131072), (17, 35, 73728, 38, 77824), (26, 16, 31457, 19, 34078), (55, 4, 6068, 6, 6068), (5, 1, 16384, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_19_45 : Cl 9 39 50 19 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 45 i) _ _ c9_39_19_45_0) (by decide +kernel)

private def c9_39_21_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g9 50 21 5) 258 0 [(20, 816, 507041, 819, 503592), (22, 662, 458752, 666, 458752), (17, 509, 413696, 512, 413696), (17, 402, 376832, 405, 372736), (20, 305, 324230, 308, 324230), (15, 207, 276187, 210, 276187), (15, 145, 224694, 148, 224694), (15, 94, 168521, 97, 163840), (15, 57, 112347, 60, 117028), (22, 32, 62415, 34, 59294), (27, 12, 22685, 14, 22685), (53, 3, 6301, 5, 5041)] = true := by
  decide +kernel

private theorem C9_39_21_5 : Cl 9 39 50 21 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 5 i) _ _ c9_39_21_5_0) (by decide +kernel)

private def c9_39_21_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g9 50 21 15) 260 0 [(19, 822, 502442, 826, 506083), (14, 677, 468834, 680, 473875), (15, 576, 435346, 580, 440027), (20, 476, 396665, 480, 400114), (18, 355, 346955, 359, 350810), (17, 260, 303104, 263, 303104), (16, 182, 253405, 185, 253405), (17, 121, 192512, 124, 192512), (19, 71, 127431, 74, 127431), (20, 35, 65536, 38, 68985), (27, 15, 27726, 17, 27726), (53, 4, 6301, 6, 6301), (5, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_21_15 : Cl 9 39 50 21 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 15 i) _ _ c9_39_21_15_0) (by decide +kernel)

private def c9_39_21_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g9 50 21 25) 258 0 [(21, 815, 501350, 819, 504627), (22, 654, 455631, 658, 455631), (20, 502, 407013, 506, 410462), (20, 378, 358723, 381, 358723), (18, 269, 308404, 272, 308404), (18, 185, 250578, 188, 250578), (16, 117, 192238, 120, 192238), (18, 70, 127216, 74, 131072), (21, 36, 68812, 39, 72089), (25, 15, 30037, 17, 30037), (55, 4, 6068, 6, 6068), (4, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_21_25 : Cl 9 39 50 21 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 25 i) _ _ c9_39_21_25_0) (by decide +kernel)

private def c9_39_21_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g9 50 21 35) 256 0 [(20, 808, 503592, 811, 500143), (23, 654, 455773, 658, 455773), (20, 495, 407013, 499, 407013), (19, 372, 360448, 375, 356807), (18, 268, 308404, 271, 304549), (18, 184, 250578, 187, 250578), (16, 116, 192238, 119, 192238), (18, 69, 127216, 73, 131072), (25, 34, 62805, 38, 65536), (27, 12, 22685, 14, 22685), (52, 3, 5140, 5, 5140)] = true := by
  decide +kernel

private theorem C9_39_21_35 : Cl 9 39 50 21 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 35 i) _ _ c9_39_21_35_0) (by decide +kernel)

private def c9_39_21_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g9 50 21 45) 259 0 [(20, 815, 503592, 818, 503592), (22, 662, 458752, 665, 455631), (19, 509, 411420, 512, 411420), (18, 390, 366230, 393, 366230), (18, 290, 319969, 293, 319969), (20, 203, 262144, 206, 262144), (18, 123, 192752, 127, 196608), (18, 71, 127216, 74, 131072), (15, 36, 74898, 39, 79579), (28, 19, 33981, 22, 36408), (51, 5, 7864, 7, 7864), (12, 0, 5957, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_21_45 : Cl 9 39 50 21 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 45 i) _ _ c9_39_21_45_0) (by decide +kernel)

private def c9_39_22_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 270000000000000000000000000000000000000 280000000000000000000000000000000000000 (Fd g9 50 22 5) 231 0 [(20, 742, 503592, 747, 503592), (19, 589, 455111, 594, 455111), (20, 457, 407013, 462, 407013), (18, 334, 354665, 339, 358520), (15, 237, 304274, 241, 304274), (15, 168, 257462, 172, 257462), (16, 110, 192238, 114, 196608), (16, 64, 131072, 67, 131072), (15, 33, 74898, 36, 79579), (23, 16, 32768, 19, 35746), (53, 4, 6301, 7, 7561), (1, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_22_5 : Cl 9 39 50 22 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 5 i) _ _ c9_39_22_5_0) (by decide +kernel)

private def c9_39_22_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 230000000000000000000000000000000000000 240000000000000000000000000000000000000 (Fd g9 50 22 15) 227 0 [(19, 727, 502442, 733, 502442), (20, 582, 455302, 587, 455302), (18, 444, 408636, 449, 408636), (18, 332, 354665, 338, 358520), (17, 235, 303104, 240, 303104), (15, 157, 248100, 161, 243419), (16, 101, 183500, 105, 183500), (15, 57, 121709, 60, 121709), (21, 29, 62259, 33, 65536), (32, 10, 19026, 13, 21140), (36, 2, 5617, 3, 3744)] = true := by
  decide +kernel

private theorem C9_39_22_15 : Cl 9 39 50 22 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 15 i) _ _ c9_39_22_15_0) (by decide +kernel)

private def c9_39_22_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 290000000000000000000000000000000000000 300000000000000000000000000000000000000 (Fd g9 50 22 25) 233 0 [(20, 745, 503592, 749, 500143), (19, 592, 455111, 597, 455111), (20, 460, 407013, 465, 407013), (18, 337, 354665, 342, 358520), (17, 240, 303104, 244, 303104), (15, 162, 248100, 166, 248100), (15, 106, 191926, 110, 191926), (16, 63, 126702, 66, 126702), (22, 32, 65536, 35, 65536), (33, 11, 20480, 14, 22528), (38, 2, 5313, 3, 3542)] = true := by
  decide +kernel

private theorem C9_39_22_25 : Cl 9 39 50 22 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 25 i) _ _ c9_39_22_25_0) (by decide +kernel)

private def c9_39_22_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 250000000000000000000000000000000000000 260000000000000000000000000000000000000 (Fd g9 50 22 35) 228 0 [(18, 731, 505012, 736, 501157), (21, 593, 455475, 598, 455475), (17, 448, 409600, 453, 409600), (19, 341, 356807, 347, 360448), (15, 239, 308955, 243, 308955), (15, 169, 257462, 173, 257462), (17, 110, 192512, 115, 196608), (15, 61, 126390, 65, 131072), (18, 33, 73246, 36, 73246), (25, 14, 30037, 16, 30037), (48, 3, 6971, 5, 5577)] = true := by
  decide +kernel

private theorem C9_39_22_35 : Cl 9 39 50 22 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 35 i) _ _ c9_39_22_35_0) (by decide +kernel)

private def c9_39_22_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 210000000000000000000000000000000000000 220000000000000000000000000000000000000 (Fd g9 50 22 45) 223 0 [(20, 715, 500143, 721, 500143), (19, 563, 451470, 569, 451470), (18, 433, 404781, 438, 404781), (17, 322, 352256, 328, 356352), (17, 231, 303104, 236, 303104), (15, 153, 243419, 158, 248100), (16, 97, 179131, 102, 183500), (16, 54, 113595, 58, 117964), (18, 27, 61680, 30, 61680), (27, 11, 22685, 13, 22685), (40, 2, 6721, 4, 5041)] = true := by
  decide +kernel

private theorem C9_39_22_45 : Cl 9 39 50 22 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 45 i) _ _ c9_39_22_45_0) (by decide +kernel)

private def c9_39_23_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 860000000000000000000000000000000000000 870000000000000000000000000000000000000 (Fd g9 50 23 5) 265 0 [(22, 844, 502442, 847, 502442), (23, 676, 455773, 679, 455773), (21, 517, 409600, 520, 409600), (19, 387, 360448, 390, 360448), (18, 283, 312259, 286, 312259), (18, 198, 258288, 201, 258288), (19, 127, 192967, 131, 196608), (17, 72, 126976, 75, 131072), (16, 39, 78643, 42, 83012), (26, 20, 36700, 23, 39321), (49, 6, 9557, 8, 9557), (17, 1, 4096, 1, 0)] = true := by
  decide +kernel

private theorem C9_39_23_5 : Cl 9 39 50 23 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 5 i) _ _ c9_39_23_5_0) (by decide +kernel)

private def c9_39_23_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 820000000000000000000000000000000000000 830000000000000000000000000000000000000 (Fd g9 50 23 15) 263 0 [(22, 838, 502442, 841, 502442), (22, 670, 455631, 673, 455631), (18, 518, 412491, 521, 412491), (18, 405, 370085, 408, 370085), (18, 304, 323824, 307, 323824), (17, 216, 274432, 219, 274432), (16, 145, 218453, 148, 214084), (15, 93, 159158, 96, 163840), (15, 57, 112347, 59, 107666), (21, 32, 62259, 34, 58982), (28, 13, 24272, 15, 24272), (53, 3, 5041, 5, 5041)] = true := by
  decide +kernel

private theorem C9_39_23_15 : Cl 9 39 50 23 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 15 i) _ _ c9_39_23_15_0) (by decide +kernel)

private def c9_39_23_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 880000000000000000000000000000000000000 890000000000000000000000000000000000000 (Fd g9 50 23 25) 265 0 [(22, 843, 502442, 846, 499321), (22, 675, 455631, 678, 455631), (18, 523, 412491, 526, 412491), (18, 410, 370085, 413, 370085), (18, 308, 323824, 311, 323824), (18, 220, 273709, 223, 273709), (19, 145, 211171, 148, 211171), (17, 85, 147456, 88, 147456), (14, 47, 90742, 50, 95783), (22, 27, 49932, 30, 53052), (38, 10, 15941, 13, 17712), (39, 1, 3449, 3, 3449)] = true := by
  decide +kernel

private theorem C9_39_23_25 : Cl 9 39 50 23 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 25 i) _ _ c9_39_23_25_0) (by decide +kernel)

private def c9_39_23_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 840000000000000000000000000000000000000 850000000000000000000000000000000000000 (Fd g9 50 23 35) 263 0 [(21, 837, 501350, 840, 501350), (22, 677, 458752, 680, 458752), (19, 524, 415061, 527, 411420), (18, 405, 370085, 408, 370085), (18, 304, 323824, 307, 323824), (18, 215, 269854, 218, 269854), (17, 142, 212992, 145, 212992), (15, 88, 154477, 90, 154477), (19, 53, 98304, 55, 98304), (23, 25, 47662, 27, 47662), (35, 9, 15420, 11, 15420), (38, 1, 3542, 3, 3542)] = true := by
  decide +kernel

private theorem C9_39_23_35 : Cl 9 39 50 23 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 35 i) _ _ c9_39_23_35_0) (by decide +kernel)

private def c9_39_23_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 800000000000000000000000000000000000000 810000000000000000000000000000000000000 (Fd g9 50 23 45) 262 0 [(21, 831, 501350, 834, 501350), (21, 671, 458752, 674, 458752), (18, 525, 416346, 528, 416346), (19, 411, 371370, 414, 371370), (18, 304, 323824, 307, 323824), (17, 216, 274432, 219, 274432), (15, 146, 220013, 148, 220013), (17, 96, 163840, 99, 163840), (15, 54, 102985, 57, 107666), (19, 30, 58254, 33, 61895), (33, 13, 22528, 16, 24576), (49, 3, 5461, 4, 4096)] = true := by
  decide +kernel

private theorem C9_39_23_45 : Cl 9 39 50 23 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 45 i) _ _ c9_39_23_45_0) (by decide +kernel)

private def c9_39_24_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 400000000000000000000000000000000000000 410000000000000000000000000000000000000 (Fd g9 50 24 5) 240 0 [(21, 775, 501350, 779, 501350), (21, 615, 455475, 619, 455475), (19, 470, 407779, 474, 407779), (17, 353, 360448, 357, 360448), (17, 260, 311296, 264, 311296), (17, 179, 253952, 183, 253952), (16, 114, 192238, 118, 196608), (18, 67, 127216, 71, 131072), (24, 32, 62686, 36, 65536), (27, 11, 22685, 13, 22685), (43, 2, 6241, 4, 4681)] = true := by
  decide +kernel

private theorem C9_39_24_5 : Cl 9 39 50 24 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 5 i) _ _ c9_39_24_5_0) (by decide +kernel)

private def c9_39_24_15_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 460000000000000000000000000000000000000 470000000000000000000000000000000000000 (Fd g9 50 24 15) 244 0 [(19, 786, 506083, 790, 506083), (22, 640, 458752, 644, 458752), (21, 486, 406323, 491, 409600), (21, 356, 353894, 360, 353894), (19, 244, 294912, 248, 298552), (15, 159, 238738, 162, 238738), (16, 105, 183500, 108, 183500), (17, 61, 118784, 64, 118784), (20, 31, 62086, 34, 65536), (27, 12, 22685, 15, 25206), (47, 3, 5698, 5, 5698)] = true := by
  decide +kernel

private theorem C9_39_24_15 : Cl 9 39 50 24 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 15 i) _ _ c9_39_24_15_0) (by decide +kernel)

private def c9_39_24_25_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fd g9 50 24 25) 241 0 [(19, 776, 502442, 780, 502442), (22, 631, 458752, 635, 458752), (17, 478, 409600, 482, 409600), (17, 372, 368640, 376, 368640), (18, 277, 319969, 281, 319969), (18, 189, 258288, 194, 262144), (17, 119, 196608, 122, 196608), (19, 68, 127431, 72, 131072), (22, 32, 62415, 35, 65536), (28, 12, 24272, 14, 24272), (44, 3, 6096, 4, 4572)] = true := by
  decide +kernel

private theorem C9_39_24_25 : Cl 9 39 50 24 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 25 i) _ _ c9_39_24_25_0) (by decide +kernel)

private def c9_39_24_35_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 480000000000000000000000000000000000000 490000000000000000000000000000000000000 (Fd g9 50 24 35) 245 0 [(21, 786, 501350, 790, 501350), (20, 626, 455302, 630, 455302), (22, 487, 405699, 491, 405699), (18, 352, 354665, 356, 354665), (18, 255, 304549, 259, 304549), (17, 172, 245760, 176, 249856), (15, 109, 187245, 112, 187245), (17, 66, 126976, 70, 131072), (24, 33, 62686, 37, 65536), (31, 11, 19660, 14, 21845), (42, 2, 6393, 4, 4795)] = true := by
  decide +kernel

private theorem C9_39_24_35 : Cl 9 39 50 24 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 35 i) _ _ c9_39_24_35_0) (by decide +kernel)

private def c9_39_24_45_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 440000000000000000000000000000000000000 450000000000000000000000000000000000000 (Fd g9 50 24 45) 242 0 [(19, 777, 502442, 781, 502442), (21, 632, 458752, 636, 458752), (18, 486, 412491, 490, 412491), (18, 373, 366230, 377, 366230), (18, 273, 316114, 277, 316114), (18, 187, 258288, 190, 254433), (16, 117, 196608, 120, 196608), (19, 69, 127431, 73, 131072), (23, 32, 62557, 36, 65536), (31, 11, 19660, 14, 21845), (41, 2, 4915, 4, 4915)] = true := by
  decide +kernel

private theorem C9_39_24_45 : Cl 9 39 50 24 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 45 i) _ _ c9_39_24_45_0) (by decide +kernel)

theorem r9_39 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 38 ≤ pr 9 a d)
    (h2 : pr 9 a d < 10 ^ 39) : ¬ IsPalindrome (pr 9 a d) := by
  refine fin_sound (L := 39) (by decide) hm9 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 50 = 5 ∨ d % 50 = 15 ∨ d % 50 = 25 ∨ d % 50 = 35 ∨ d % 50 = 45 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv <;> rw [hu, hv]
  · exact C9_39_1_5
  · exact C9_39_1_15
  · exact C9_39_1_25
  · exact C9_39_1_35
  · exact C9_39_1_45
  · exact C9_39_2_5
  · exact C9_39_2_15
  · exact C9_39_2_25
  · exact C9_39_2_35
  · exact C9_39_2_45
  · exact C9_39_3_5
  · exact C9_39_3_15
  · exact C9_39_3_25
  · exact C9_39_3_35
  · exact C9_39_3_45
  · exact C9_39_4_5
  · exact C9_39_4_15
  · exact C9_39_4_25
  · exact C9_39_4_35
  · exact C9_39_4_45
  · exact C9_39_6_5
  · exact C9_39_6_15
  · exact C9_39_6_25
  · exact C9_39_6_35
  · exact C9_39_6_45
  · exact C9_39_7_5
  · exact C9_39_7_15
  · exact C9_39_7_25
  · exact C9_39_7_35
  · exact C9_39_7_45
  · exact C9_39_8_5
  · exact C9_39_8_15
  · exact C9_39_8_25
  · exact C9_39_8_35
  · exact C9_39_8_45
  · exact C9_39_9_5
  · exact C9_39_9_15
  · exact C9_39_9_25
  · exact C9_39_9_35
  · exact C9_39_9_45
  · exact C9_39_11_5
  · exact C9_39_11_15
  · exact C9_39_11_25
  · exact C9_39_11_35
  · exact C9_39_11_45
  · exact C9_39_12_5
  · exact C9_39_12_15
  · exact C9_39_12_25
  · exact C9_39_12_35
  · exact C9_39_12_45
  · exact C9_39_13_5
  · exact C9_39_13_15
  · exact C9_39_13_25
  · exact C9_39_13_35
  · exact C9_39_13_45
  · exact C9_39_14_5
  · exact C9_39_14_15
  · exact C9_39_14_25
  · exact C9_39_14_35
  · exact C9_39_14_45
  · exact C9_39_16_5
  · exact C9_39_16_15
  · exact C9_39_16_25
  · exact C9_39_16_35
  · exact C9_39_16_45
  · exact C9_39_17_5
  · exact C9_39_17_15
  · exact C9_39_17_25
  · exact C9_39_17_35
  · exact C9_39_17_45
  · exact C9_39_18_5
  · exact C9_39_18_15
  · exact C9_39_18_25
  · exact C9_39_18_35
  · exact C9_39_18_45
  · exact C9_39_19_5
  · exact C9_39_19_15
  · exact C9_39_19_25
  · exact C9_39_19_35
  · exact C9_39_19_45
  · exact C9_39_21_5
  · exact C9_39_21_15
  · exact C9_39_21_25
  · exact C9_39_21_35
  · exact C9_39_21_45
  · exact C9_39_22_5
  · exact C9_39_22_15
  · exact C9_39_22_25
  · exact C9_39_22_35
  · exact C9_39_22_45
  · exact C9_39_23_5
  · exact C9_39_23_15
  · exact C9_39_23_25
  · exact C9_39_23_35
  · exact C9_39_23_45
  · exact C9_39_24_5
  · exact C9_39_24_15
  · exact C9_39_24_25
  · exact C9_39_24_35
  · exact C9_39_24_45

def g10 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))

theorem e10 (a d : ℕ) : g10 a d = pr 10 a d := by
  change _ = ((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

theorem hm10 : Hm 10 10 := by
  unfold Hm
  decide +kernel

private def c10_38_1_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 1 5) 242 0 [(2, 385, 7733248, 385, 7733248), (2, 247, 786432, 247, 720896), (4, 226, 349525, 228, 371370), (7, 205, 185685, 208, 196608), (11, 186, 117964, 188, 124518), (13, 167, 92842, 168, 87381), (34, 148, 67521, 150, 67521), (37, 114, 54613, 115, 52792), (32, 84, 48623, 85, 46509), (15, 61, 46811, 62, 46811), (39, 51, 43115, 52, 41391), (46, 26, 37865, 27, 37865)] = true := by
  decide +kernel

private theorem C10_38_1_5 : Cl 10 38 10 1 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 1 5 i) _ _ c10_38_1_5_0) (by decide +kernel)

private def c10_38_2_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 2 5) 231 0 [(2, 338, 5636096, 339, 5636096), (2, 234, 720896, 234, 655360), (4, 214, 327680, 216, 327680), (6, 195, 183500, 197, 196608), (12, 178, 119156, 180, 119156), (14, 157, 85700, 159, 90742), (36, 139, 65536, 140, 65536), (22, 103, 53052, 105, 56173), (31, 85, 48059, 87, 50244), (7, 62, 43690, 64, 54613), (15, 57, 42130, 59, 46811), (53, 47, 40329, 49, 41590), (27, 15, 37809, 16, 37809)] = true := by
  decide +kernel

private theorem C10_38_2_5 : Cl 10 38 10 2 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 2 5 i) _ _ c10_38_2_5_0) (by decide +kernel)

private def c10_38_3_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 3 5) 231 0 [(2, 323, 4718592, 324, 4718592), (3, 232, 589824, 234, 589824), (6, 207, 249036, 210, 262144), (6, 186, 157286, 187, 144179), (14, 172, 105865, 174, 105865), (17, 150, 77824, 151, 77824), (31, 130, 63351, 131, 61166), (26, 101, 55050, 102, 52428), (35, 80, 48188, 81, 46260), (31, 55, 43690, 56, 43690), (31, 35, 41506, 36, 39321), (29, 16, 37449, 17, 37449)] = true := by
  decide +kernel

private theorem C10_38_3_5 : Cl 10 38 10 3 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 3 5 i) _ _ c10_38_3_5_0) (by decide +kernel)

private def c10_38_4_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 4 5) 242 0 [(2, 330, 4325376, 330, 4325376), (2, 245, 720896, 246, 720896), (4, 225, 327680, 227, 349525), (6, 206, 196608, 207, 196608), (10, 188, 123790, 190, 131072), (11, 170, 98304, 171, 98304), (18, 154, 77101, 155, 73246), (23, 133, 62557, 135, 65536), (7, 111, 54613, 113, 65536), (7, 105, 54613, 107, 65536), (15, 99, 51492, 101, 56173), (43, 87, 46811, 89, 48371), (23, 56, 41704, 58, 44683), (63, 41, 39110, 43, 40167), (8, 4, 37449, 5, 37449)] = true := by
  decide +kernel

private theorem C10_38_4_5 : Cl 10 38 10 4 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 4 5 i) _ _ c10_38_4_5_0) (by decide +kernel)

private def c10_38_6_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 6 5) 242 0 [(2, 315, 3473408, 316, 3538944), (3, 243, 589824, 245, 622592), (4, 219, 305834, 220, 283989), (6, 202, 183500, 203, 170393), (10, 186, 123790, 187, 116508), (13, 168, 92842, 169, 87381), (20, 150, 72434, 151, 72434), (34, 128, 59578, 129, 57592), (26, 98, 52428, 99, 49807), (31, 78, 48059, 79, 45875), (39, 56, 43115, 57, 43115), (49, 31, 39594, 32, 38229), (5, 2, 32768, 3, 32768)] = true := by
  decide +kernel

private theorem C10_38_6_5 : Cl 10 38 10 6 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 6 5 i) _ _ c10_38_6_5_0) (by decide +kernel)

private def c10_38_7_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 7 5) 231 0 [(2, 294, 3014656, 295, 3080192), (2, 231, 655360, 232, 655360), (4, 213, 327680, 215, 327680), (8, 194, 177883, 196, 177883), (10, 174, 116508, 175, 109226), (14, 156, 85700, 158, 85700), (16, 139, 74274, 140, 69905), (24, 122, 62686, 123, 59837), (33, 100, 53248, 101, 51200), (36, 74, 46811, 75, 44938), (38, 49, 42509, 50, 42509), (41, 25, 39321, 26, 37683), (3, 1, 32768, 2, 32768)] = true := by
  decide +kernel

private theorem C10_38_7_5 : Cl 10 38 10 7 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 7 5 i) _ _ c10_38_7_5_0) (by decide +kernel)

private def c10_38_8_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 8 5) 231 0 [(2, 290, 2818048, 290, 2818048), (2, 231, 655360, 231, 589824), (4, 213, 327680, 214, 305834), (6, 194, 183500, 196, 183500), (9, 178, 122880, 180, 131072), (15, 161, 88941, 163, 88941), (21, 141, 72089, 142, 68812), (21, 119, 62259, 120, 58982), (33, 100, 53248, 101, 51200), (36, 74, 46811, 75, 44938), (38, 49, 42509, 50, 42509), (41, 25, 39321, 26, 37683), (3, 1, 32768, 2, 32768)] = true := by
  decide +kernel

private theorem C10_38_8_5 : Cl 10 38 10 8 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 8 5 i) _ _ c10_38_8_5_0) (by decide +kernel)

private def c10_38_9_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 9 5) 242 0 [(2, 301, 2752512, 302, 2818048), (3, 242, 589824, 243, 589824), (5, 218, 262144, 219, 262144), (6, 198, 157286, 200, 170393), (9, 184, 122880, 185, 114688), (13, 168, 92842, 169, 92842), (18, 150, 73246, 151, 73246), (23, 130, 62557, 131, 59578), (32, 109, 54965, 110, 52851), (35, 83, 48188, 84, 46260), (42, 58, 43157, 59, 43157), (35, 31, 40478, 32, 38550), (19, 10, 36408, 11, 36408)] = true := by
  decide +kernel

private theorem C10_38_9_5 : Cl 10 38 10 9 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 9 5 i) _ _ c10_38_9_5_0) (by decide +kernel)

private def c10_38_11_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 11 5) 242 0 [(2, 294, 2424832, 295, 2424832), (2, 242, 655360, 242, 655360), (4, 224, 349525, 225, 327680), (8, 204, 177883, 206, 177883), (12, 183, 113198, 185, 113198), (21, 163, 81920, 164, 78643), (31, 137, 63351, 138, 61166), (22, 108, 56173, 109, 53052), (31, 90, 50244, 91, 48059), (50, 67, 44136, 68, 44136), (45, 34, 40215, 35, 38725), (14, 7, 35288, 8, 35288)] = true := by
  decide +kernel

private theorem C10_38_11_5 : Cl 10 38 10 11 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 11 5 i) _ _ c10_38_11_5_0) (by decide +kernel)

private def c10_38_12_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 12 5) 231 0 [(2, 277, 2228224, 277, 2162688), (3, 228, 524288, 230, 557056), (4, 206, 262144, 208, 283989), (5, 191, 180224, 192, 180224), (7, 178, 131072, 179, 131072), (13, 164, 92842, 166, 98304), (18, 146, 77101, 147, 73246), (29, 125, 60854, 127, 60854), (33, 99, 53248, 100, 51200), (39, 73, 46565, 74, 44840), (47, 46, 41316, 47, 39891), (31, 17, 37137, 18, 37137)] = true := by
  decide +kernel

private theorem C10_38_12_5 : Cl 10 38 10 12 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 12 5 i) _ _ c10_38_12_5_0) (by decide +kernel)

private def c10_38_13_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 13 5) 231 0 [(2, 274, 2031616, 275, 2097152), (2, 229, 655360, 229, 589824), (4, 211, 305834, 213, 305834), (5, 194, 196608, 195, 180224), (9, 180, 131072, 181, 122880), (11, 163, 98304, 164, 91750), (18, 147, 77101, 148, 73246), (30, 126, 61016, 128, 61016), (33, 99, 53248, 100, 51200), (39, 73, 46565, 74, 44840), (47, 46, 41316, 47, 39891), (31, 17, 39321, 18, 37137)] = true := by
  decide +kernel

private theorem C10_38_13_5 : Cl 10 38 10 13 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 13 5 i) _ _ c10_38_13_5_0) (by decide +kernel)

private def c10_38_14_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 14 5) 242 0 [(2, 287, 2097152, 287, 2097152), (3, 239, 524288, 241, 557056), (5, 217, 262144, 218, 262144), (7, 198, 163840, 199, 152917), (9, 181, 114688, 183, 114688), (15, 166, 88941, 167, 88941), (38, 146, 65536, 147, 65536), (7, 108, 54613, 110, 65536), (43, 102, 49932, 104, 51492), (7, 69, 43690, 71, 54613), (47, 64, 42740, 66, 44165), (45, 34, 40215, 35, 38725), (14, 7, 35288, 8, 35288)] = true := by
  decide +kernel

private theorem C10_38_14_5 : Cl 10 38 10 14 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 14 5 i) _ _ c10_38_14_5_0) (by decide +kernel)

private def c10_38_16_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 16 5) 242 0 [(2, 282, 1900544, 283, 1900544), (3, 238, 524288, 240, 524288), (5, 217, 262144, 218, 262144), (7, 198, 163840, 199, 163840), (9, 181, 114688, 182, 114688), (15, 166, 88941, 167, 88941), (38, 146, 65536, 147, 65536), (7, 108, 54613, 110, 65536), (40, 102, 50412, 104, 52092), (7, 71, 43690, 73, 54613), (39, 66, 43115, 68, 44840), (31, 40, 39321, 42, 41506), (31, 21, 37137, 23, 39321), (7, 4, 32768, 5, 43690), (1, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C10_38_16_5 : Cl 10 38 10 16 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 16 5 i) _ _ c10_38_16_5_0) (by decide +kernel)

private def c10_38_17_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 17 5) 231 0 [(2, 266, 1703936, 267, 1769472), (2, 227, 589824, 227, 524288), (3, 211, 327680, 212, 327680), (7, 197, 196608, 198, 185685), (9, 177, 122880, 179, 122880), (13, 161, 92842, 162, 87381), (43, 142, 65536, 144, 65536), (26, 100, 52428, 102, 55050), (11, 79, 45875, 81, 52428), (11, 71, 45875, 73, 52428), (31, 63, 43690, 65, 45875), (61, 42, 39321, 44, 40413), (12, 6, 41704, 7, 35746)] = true := by
  decide +kernel

private theorem C10_38_17_5 : Cl 10 38 10 17 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 17 5 i) _ _ c10_38_17_5_0) (by decide +kernel)

private def c10_38_18_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 18 5) 231 0 [(2, 264, 1638400, 265, 1638400), (3, 225, 491520, 227, 491520), (4, 205, 262144, 207, 262144), (7, 190, 163840, 191, 163840), (14, 172, 105865, 174, 105865), (27, 150, 75618, 152, 75618), (31, 120, 58982, 122, 58982), (26, 93, 52428, 94, 49807), (27, 73, 47891, 74, 45371), (31, 54, 43690, 55, 43690), (31, 34, 41506, 35, 39321), (28, 15, 38836, 16, 36408)] = true := by
  decide +kernel

private theorem C10_38_18_5 : Cl 10 38 10 18 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 18 5 i) _ _ c10_38_18_5_0) (by decide +kernel)

private def c10_38_19_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 19 5) 242 0 [(2, 277, 1703936, 277, 1638400), (2, 238, 589824, 239, 589824), (4, 222, 327680, 223, 305834), (8, 203, 177883, 205, 177883), (8, 183, 121709, 184, 121709), (9, 169, 98304, 170, 98304), (15, 156, 79579, 157, 79579), (34, 138, 63550, 139, 61564), (26, 106, 55050, 107, 52428), (36, 85, 48683, 86, 46811), (50, 59, 42799, 60, 42799), (48, 27, 39042, 28, 37648)] = true := by
  decide +kernel

private theorem C10_38_19_5 : Cl 10 38 10 19 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 19 5 i) _ _ c10_38_19_5_0) (by decide +kernel)

private def c10_38_21_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 21 5) 242 0 [(2, 274, 1572864, 274, 1572864), (3, 236, 491520, 238, 524288), (5, 216, 262144, 217, 262144), (6, 197, 157286, 198, 157286), (9, 183, 122880, 184, 114688), (15, 167, 88941, 168, 88941), (19, 147, 72817, 148, 69176), (23, 127, 62557, 128, 59578), (22, 106, 56173, 107, 53052), (40, 88, 48731, 89, 47051), (50, 59, 42799, 60, 42799), (48, 27, 39042, 28, 37648)] = true := by
  decide +kernel

private theorem C10_38_21_5 : Cl 10 38 10 21 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 21 5 i) _ _ c10_38_21_5_0) (by decide +kernel)

private def c10_38_22_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 22 5) 231 0 [(2, 258, 1376256, 259, 1441792), (3, 224, 491520, 225, 458752), (4, 204, 240298, 206, 262144), (6, 189, 157286, 191, 170393), (9, 175, 122880, 176, 114688), (15, 159, 88941, 160, 84260), (23, 139, 68514, 141, 71493), (32, 115, 57079, 117, 57079), (31, 88, 50244, 89, 48059), (31, 65, 45875, 66, 43690), (45, 44, 41704, 45, 40215), (30, 16, 38417, 17, 36157)] = true := by
  decide +kernel

private theorem C10_38_22_5 : Cl 10 38 10 22 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 22 5 i) _ _ c10_38_22_5_0) (by decide +kernel)

private def c10_38_23_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fa g10 10 23 5) 231 0 [(2, 257, 1376256, 258, 1376256), (3, 223, 458752, 225, 458752), (5, 204, 245760, 206, 245760), (10, 186, 138353, 188, 145635), (12, 165, 95325, 167, 101282), (15, 148, 79579, 149, 74898), (26, 130, 62914, 132, 65536), (32, 105, 52851, 107, 54965), (39, 79, 46565, 81, 48289), (58, 51, 40241, 53, 41391), (28, 15, 36408, 17, 38836), (1, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C10_38_23_5 : Cl 10 38 10 23 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 23 5 i) _ _ c10_38_23_5_0) (by decide +kernel)

private def c10_38_24_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fa g10 10 24 5) 241 0 [(2, 270, 1441792, 270, 1376256), (4, 234, 436906, 237, 458752), (6, 210, 209715, 212, 222822), (9, 191, 131072, 193, 139264), (14, 173, 95783, 174, 95783), (14, 153, 75618, 154, 75618), (28, 136, 63108, 138, 63108), (36, 110, 54301, 111, 52428), (31, 81, 48059, 82, 45875), (48, 59, 43225, 60, 41831), (48, 28, 39042, 29, 37648), (1, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C10_38_24_5 : Cl 10 38 10 24 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 24 5 i) _ _ c10_38_24_5_0) (by decide +kernel)

theorem r10_38 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 37 ≤ pr 10 a d)
    (h2 : pr 10 a d < 10 ^ 38) : ¬ IsPalindrome (pr 10 a d) := by
  refine fin_sound (L := 38) (by decide) hm10 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 10 = 5 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;> rw [hu, hv]
  · exact C10_38_1_5
  · exact C10_38_2_5
  · exact C10_38_3_5
  · exact C10_38_4_5
  · exact C10_38_6_5
  · exact C10_38_7_5
  · exact C10_38_8_5
  · exact C10_38_9_5
  · exact C10_38_11_5
  · exact C10_38_12_5
  · exact C10_38_13_5
  · exact C10_38_14_5
  · exact C10_38_16_5
  · exact C10_38_17_5
  · exact C10_38_18_5
  · exact C10_38_19_5
  · exact C10_38_21_5
  · exact C10_38_22_5
  · exact C10_38_23_5
  · exact C10_38_24_5

private def c10_39_1_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 1 5) 305 0 [(2, 497, 9961472, 498, 9961472), (2, 319, 917504, 320, 983040), (3, 293, 458752, 295, 491520), (6, 273, 262144, 275, 262144), (7, 250, 163840, 252, 174762), (11, 233, 124518, 234, 117964), (14, 213, 95783, 214, 90742), (21, 193, 75366, 194, 75366), (33, 169, 63488, 170, 61440), (33, 138, 55296, 139, 53248), (31, 111, 50244, 112, 48059), (35, 88, 46260, 89, 44333), (49, 64, 42325, 65, 40960), (55, 33, 38836, 34, 37622), (3, 1, 32768, 2, 32768)] = true := by
  decide +kernel

private theorem C10_39_1_5 : Cl 10 39 10 1 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 1 5 i) _ _ c10_39_1_5_0) (by decide +kernel)

private def c10_39_2_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 2 5) 292 0 [(2, 437, 7274496, 438, 7274496), (2, 302, 851968, 303, 917504), (3, 278, 458752, 280, 458752), (6, 258, 249036, 261, 262144), (7, 237, 163840, 238, 152917), (9, 220, 122880, 222, 122880), (21, 203, 88473, 205, 88473), (47, 174, 64111, 177, 65536), (40, 129, 52092, 131, 53773), (48, 97, 46014, 99, 47409), (14, 63, 40329, 65, 45371), (53, 54, 40329, 56, 41590), (7, 22, 32768, 23, 43690), (32, 17, 35939, 19, 38053), (1, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C10_39_2_5 : Cl 10 39 10 2 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 2 5 i) _ _ c10_39_2_5_0) (by decide +kernel)

private def c10_39_3_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 3 5) 291 0 [(2, 417, 6029312, 419, 6094848), (2, 302, 917504, 303, 917504), (4, 277, 415061, 279, 415061), (5, 254, 229376, 256, 245760), (7, 237, 163840, 238, 152917), (9, 220, 122880, 222, 122880), (14, 204, 95783, 205, 90742), (21, 184, 75366, 186, 75366), (29, 160, 63195, 162, 63195), (25, 133, 57344, 134, 54613), (43, 112, 49932, 113, 48371), (56, 80, 44087, 81, 42896), (64, 43, 39529, 44, 38489), (10, 5, 36408, 6, 36408)] = true := by
  decide +kernel

private theorem C10_39_3_5 : Cl 10 39 10 3 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 3 5 i) _ _ c10_39_3_5_0) (by decide +kernel)

private def c10_39_4_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 4 5) 305 0 [(2, 426, 5570560, 427, 5636096), (2, 317, 917504, 318, 917504), (3, 293, 458752, 294, 458752), (6, 273, 262144, 274, 262144), (9, 250, 163840, 251, 155648), (14, 228, 110907, 230, 110907), (18, 205, 84811, 206, 84811), (43, 182, 65536, 183, 65536), (7, 139, 54613, 141, 65536), (7, 133, 54613, 135, 65536), (48, 127, 50197, 129, 51592), (7, 90, 43690, 92, 54613), (7, 85, 43690, 87, 54613), (15, 80, 42130, 82, 46811), (15, 70, 42130, 72, 46811), (61, 60, 40413, 62, 41506), (7, 23, 32768, 24, 43690), (5, 19, 32768, 20, 49152), (7, 16, 32768, 17, 43690), (7, 12, 32768, 13, 43690), (9, 8, 32768, 9, 40960), (6, 2, 26214, 4, 39321)] = true := by
  decide +kernel

private theorem C10_39_4_5 : Cl 10 39 10 4 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 4 5 i) _ _ c10_39_4_5_0) (by decide +kernel)

private def c10_39_6_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 6 5) 305 0 [(2, 407, 4521984, 408, 4521984), (2, 316, 917504, 316, 851968), (3, 292, 458752, 293, 458752), (6, 271, 249036, 274, 262144), (5, 250, 180224, 251, 180224), (13, 236, 125610, 238, 125610), (15, 212, 88941, 214, 93622), (22, 191, 71777, 193, 74898), (32, 167, 63421, 168, 61307), (33, 137, 55296, 138, 53248), (44, 110, 48770, 111, 47246), (39, 78, 44840, 79, 43115), (61, 52, 40413, 53, 39321), (28, 15, 36408, 16, 36408)] = true := by
  decide +kernel

private theorem C10_39_6_5 : Cl 10 39 10 6 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 6 5 i) _ _ c10_39_6_5_0) (by decide +kernel)

private def c10_39_7_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 7 5) 291 0 [(2, 380, 3932160, 381, 3932160), (3, 298, 720896, 300, 720896), (5, 269, 327680, 271, 327680), (7, 246, 196608, 247, 185685), (11, 226, 124518, 228, 131072), (14, 205, 95783, 207, 95783), (21, 185, 75366, 187, 78643), (31, 161, 63351, 162, 61166), (24, 132, 56987, 133, 54138), (37, 112, 50972, 113, 49152), (52, 84, 44975, 85, 43690), (60, 49, 39988, 50, 38877), (24, 13, 37042, 14, 37042)] = true := by
  decide +kernel

private theorem C10_39_7_5 : Cl 10 39 10 7 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 7 5 i) _ _ c10_39_7_5_0) (by decide +kernel)

private def c10_39_8_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 8 5) 291 0 [(2, 374, 3604480, 375, 3604480), (2, 299, 851968, 299, 786432), (4, 276, 393216, 278, 415061), (6, 253, 222822, 255, 222822), (8, 233, 149796, 235, 149796), (18, 215, 104086, 217, 104086), (30, 187, 74575, 189, 74575), (44, 153, 57915, 155, 57915), (37, 115, 50972, 116, 49152), (39, 87, 46565, 88, 44840), (61, 60, 41506, 61, 40413), (40, 22, 36969, 23, 36969)] = true := by
  decide +kernel

private theorem C10_39_8_5 : Cl 10 39 10 8 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 8 5 i) _ _ c10_39_8_5_0) (by decide +kernel)

private def c10_39_9_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 9 5) 305 0 [(2, 389, 3538944, 390, 3604480), (2, 314, 851968, 315, 851968), (3, 291, 458752, 292, 458752), (5, 272, 278528, 273, 262144), (9, 252, 163840, 254, 172032), (9, 230, 122880, 231, 114688), (14, 214, 95783, 215, 90742), (18, 194, 77101, 195, 77101), (26, 173, 65536, 174, 65536), (29, 147, 56173, 149, 58514), (15, 122, 51492, 124, 56173), (27, 110, 47891, 112, 50412), (7, 90, 43690, 92, 54613), (7, 85, 43690, 87, 54613), (31, 80, 43690, 82, 45875), (75, 59, 39852, 61, 40738), (26, 14, 39321, 15, 36700)] = true := by
  decide +kernel

private theorem C10_39_9_5 : Cl 10 39 10 9 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 9 5 i) _ _ c10_39_9_5_0) (by decide +kernel)

private def c10_39_11_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 11 5) 305 0 [(2, 380, 3080192, 381, 3145728), (2, 313, 851968, 313, 786432), (4, 289, 415061, 291, 393216), (4, 267, 262144, 268, 240298), (8, 251, 168521, 253, 168521), (10, 232, 123790, 233, 116508), (11, 214, 98304, 215, 98304), (17, 198, 81920, 199, 77824), (31, 177, 65536, 178, 65536), (34, 146, 55606, 148, 57592), (47, 117, 48439, 119, 49864), (31, 82, 43690, 84, 45875), (61, 61, 40413, 63, 41506), (31, 24, 39321, 25, 39321), (12, 6, 41704, 7, 35746)] = true := by
  decide +kernel

private theorem C10_39_11_5 : Cl 10 39 10 11 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 11 5 i) _ _ c10_39_11_5_0) (by decide +kernel)

private def c10_39_12_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 12 5) 291 0 [(2, 358, 2818048, 359, 2818048), (2, 296, 786432, 297, 786432), (4, 275, 393216, 277, 393216), (5, 253, 229376, 254, 229376), (7, 236, 163840, 237, 152917), (12, 219, 113198, 221, 113198), (22, 198, 84260, 200, 84260), (38, 170, 63764, 172, 65536), (44, 133, 53343, 135, 53343), (36, 98, 48683, 99, 46811), (56, 72, 42896, 73, 41704), (60, 36, 38877, 37, 37766), (3, 2, 65536, 2, 32768)] = true := by
  decide +kernel

private theorem C10_39_12_5 : Cl 10 39 10 12 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 12 5 i) _ _ c10_39_12_5_0) (by decide +kernel)

private def c10_39_13_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 13 5) 291 0 [(2, 354, 2621440, 355, 2621440), (2, 296, 786432, 297, 786432), (4, 274, 371370, 276, 393216), (5, 252, 229376, 254, 229376), (7, 236, 163840, 237, 152917), (10, 219, 116508, 221, 116508), (11, 202, 98304, 203, 91750), (20, 186, 75883, 188, 79333), (35, 163, 63608, 164, 61680), (32, 130, 54965, 131, 52851), (27, 104, 50412, 105, 47891), (35, 84, 46260, 85, 44333), (56, 60, 41704, 61, 40513), (45, 25, 38725, 26, 37236)] = true := by
  decide +kernel

private theorem C10_39_13_5 : Cl 10 39 10 13 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 13 5 i) _ _ c10_39_13_5_0) (by decide +kernel)

private def c10_39_14_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 14 5) 305 0 [(2, 370, 2621440, 371, 2686976), (2, 311, 786432, 312, 851968), (4, 289, 393216, 290, 393216), (5, 266, 229376, 268, 245760), (7, 249, 163840, 250, 163840), (8, 232, 131072, 233, 121709), (15, 217, 98304, 218, 93622), (17, 195, 77824, 196, 77824), (39, 174, 63811, 176, 63811), (34, 137, 53620, 139, 55606), (47, 109, 47014, 111, 48439), (15, 75, 42130, 77, 46811), (15, 65, 42130, 67, 46811), (69, 55, 39514, 57, 40478), (26, 14, 39321, 15, 36700)] = true := by
  decide +kernel

private theorem C10_39_14_5 : Cl 10 39 10 14 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 14 5 i) _ _ c10_39_14_5_0) (by decide +kernel)

private def c10_39_16_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 16 5) 305 0 [(2, 365, 2424832, 365, 2424832), (2, 310, 786432, 310, 720896), (4, 288, 393216, 290, 393216), (6, 266, 235929, 267, 222822), (7, 246, 163840, 247, 152917), (14, 229, 110907, 231, 110907), (15, 206, 88941, 207, 84260), (26, 186, 70778, 187, 68157), (26, 158, 60293, 160, 60293), (32, 135, 54965, 136, 52851), (27, 109, 50412, 110, 47891), (35, 89, 46260, 90, 44333), (31, 65, 43690, 66, 41506), (64, 45, 39529, 46, 39529), (14, 7, 40329, 8, 35288)] = true := by
  decide +kernel

private theorem C10_39_16_5 : Cl 10 39 10 16 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 16 5 i) _ _ c10_39_16_5_0) (by decide +kernel)

private def c10_39_17_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 17 5) 291 0 [(2, 344, 2228224, 345, 2228224), (3, 293, 655360, 294, 622592), (4, 267, 327680, 268, 327680), (8, 248, 196608, 250, 196608), (12, 225, 125114, 227, 125114), (14, 202, 90742, 204, 90742), (27, 183, 73097, 185, 73097), (40, 153, 58814, 155, 58814), (38, 118, 51366, 119, 49594), (27, 89, 47891, 90, 45371), (48, 70, 43225, 71, 41831), (45, 39, 40215, 40, 38725), (23, 12, 38725, 13, 35746)] = true := by
  decide +kernel

private theorem C10_39_17_5 : Cl 10 39 10 17 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 17 5 i) _ _ c10_39_17_5_0) (by decide +kernel)

private def c10_39_18_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 18 5) 291 0 [(2, 342, 2162688, 343, 2162688), (2, 293, 720896, 294, 720896), (3, 273, 393216, 275, 425984), (5, 256, 245760, 258, 245760), (8, 237, 159158, 239, 159158), (16, 218, 109226, 220, 109226), (15, 192, 79579, 194, 84260), (42, 173, 65536, 175, 65536), (44, 132, 53343, 134, 53343), (32, 97, 48623, 98, 46509), (54, 74, 43278, 75, 42041), (45, 39, 40215, 40, 38725), (23, 12, 38725, 13, 35746)] = true := by
  decide +kernel

private theorem C10_39_18_5 : Cl 10 39 10 18 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 18 5 i) _ _ c10_39_18_5_0) (by decide +kernel)

private def c10_39_19_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 19 5) 305 0 [(2, 358, 2162688, 358, 2162688), (3, 307, 655360, 309, 655360), (5, 281, 327680, 282, 311296), (6, 258, 196608, 259, 196608), (14, 239, 126030, 242, 131072), (17, 213, 90112, 215, 94208), (18, 190, 77101, 191, 73246), (27, 169, 63015, 171, 65536), (37, 143, 54613, 145, 56433), (31, 112, 48059, 114, 50244), (7, 89, 43690, 91, 54613), (7, 84, 43690, 86, 54613), (39, 79, 43115, 81, 44840), (68, 53, 39125, 55, 40104), (5, 13, 32768, 14, 49152), (7, 10, 32768, 11, 43690), (9, 6, 32768, 7, 40960), (3, 1, 32768, 2, 32768)] = true := by
  decide +kernel

private theorem C10_39_19_5 : Cl 10 39 10 19 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 19 5 i) _ _ c10_39_19_5_0) (by decide +kernel)

private def c10_39_21_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 21 5) 304 0 [(2, 354, 2031616, 354, 1966080), (2, 307, 720896, 308, 720896), (5, 286, 360448, 288, 360448), (8, 261, 196608, 262, 196608), (11, 238, 131072, 239, 131072), (14, 216, 95783, 218, 100824), (15, 196, 79579, 197, 79579), (36, 178, 65536, 179, 65536), (15, 142, 56173, 144, 60854), (38, 129, 51366, 131, 53137), (7, 99, 43690, 101, 54613), (11, 94, 45875, 96, 52428), (7, 86, 43690, 88, 54613), (31, 81, 43690, 83, 45875), (53, 60, 40329, 62, 41590), (31, 27, 37137, 29, 39321), (7, 10, 32768, 11, 43690), (7, 6, 32768, 7, 43690), (4, 1, 21845, 3, 43690)] = true := by
  decide +kernel

private theorem C10_39_21_5 : Cl 10 39 10 21 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 21 5 i) _ _ c10_39_21_5_0) (by decide +kernel)

private def c10_39_22_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 22 5) 291 0 [(2, 334, 1835008, 335, 1835008), (3, 290, 589824, 292, 589824), (5, 265, 294912, 267, 294912), (9, 243, 172032, 245, 172032), (13, 220, 114688, 222, 114688), (12, 198, 89367, 200, 89367), (14, 182, 75618, 183, 75618), (37, 165, 63715, 167, 63715), (34, 130, 53620, 132, 53620), (27, 103, 50412, 104, 47891), (58, 82, 43690, 84, 43690), (61, 44, 39321, 45, 38229), (16, 8, 39321, 9, 34952)] = true := by
  decide +kernel

private theorem C10_39_22_5 : Cl 10 39 10 22 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 22 5 i) _ _ c10_39_22_5_0) (by decide +kernel)

private def c10_39_23_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fa g10 10 23 5) 291 0 [(2, 332, 1769472, 333, 1769472), (2, 291, 720896, 291, 655360), (3, 272, 393216, 273, 393216), (5, 255, 245760, 257, 245760), (9, 237, 155648, 239, 155648), (13, 216, 109226, 218, 109226), (14, 195, 85700, 197, 85700), (22, 177, 71777, 178, 68656), (35, 153, 59753, 155, 59753), (34, 121, 51634, 123, 51634), (52, 95, 46260, 96, 44975), (60, 59, 41098, 60, 39988), (40, 22, 38649, 23, 36969)] = true := by
  decide +kernel

private theorem C10_39_23_5 : Cl 10 39 10 23 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 23 5 i) _ _ c10_39_23_5_0) (by decide +kernel)

private def c10_39_24_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fa g10 10 24 5) 304 0 [(2, 348, 1769472, 349, 1835008), (2, 306, 720896, 306, 655360), (3, 286, 393216, 287, 393216), (5, 269, 262144, 270, 245760), (8, 250, 159158, 252, 168521), (10, 231, 123790, 232, 116508), (14, 213, 95783, 214, 90742), (23, 193, 74472, 194, 74472), (30, 167, 63276, 168, 61016), (29, 139, 56173, 140, 53833), (39, 115, 50014, 116, 48289), (35, 86, 46260, 87, 44333), (56, 62, 41704, 63, 40513), (48, 27, 37648, 28, 37648)] = true := by
  decide +kernel

private theorem C10_39_24_5 : Cl 10 39 10 24 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 24 5 i) _ _ c10_39_24_5_0) (by decide +kernel)

theorem r10_39 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 38 ≤ pr 10 a d)
    (h2 : pr 10 a d < 10 ^ 39) : ¬ IsPalindrome (pr 10 a d) := by
  refine fin_sound (L := 39) (by decide) hm10 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 10 = 5 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;> rw [hu, hv]
  · exact C10_39_1_5
  · exact C10_39_2_5
  · exact C10_39_3_5
  · exact C10_39_4_5
  · exact C10_39_6_5
  · exact C10_39_7_5
  · exact C10_39_8_5
  · exact C10_39_9_5
  · exact C10_39_11_5
  · exact C10_39_12_5
  · exact C10_39_13_5
  · exact C10_39_14_5
  · exact C10_39_16_5
  · exact C10_39_17_5
  · exact C10_39_18_5
  · exact C10_39_19_5
  · exact C10_39_21_5
  · exact C10_39_22_5
  · exact C10_39_23_5
  · exact C10_39_24_5

def g11 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))

theorem e11 (a d : ℕ) : g11 a d = pr 11 a d := by
  change _ = (((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

theorem hm11 : Hm 11 10 := by
  unfold Hm
  decide +kernel

private def c11_38_1_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 67000000000000000000000000000000000000 68000000000000000000000000000000000000 (Fd g11 10 1 5) 134 0 [(21, 108, 121241, 109, 117964), (14, 70, 105865, 71, 105865), (15, 48, 88941, 49, 88941), (18, 28, 65536, 29, 65536), (8, 11, 46811, 12, 46811), (10, 6, 29127, 7, 29127), (20, 2, 6898, 3, 6898), (28, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_1_5 : Cl 11 38 10 1 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 1 5 i) _ _ c11_38_1_5_0) (by decide +kernel)

private def c11_38_2_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 84000000000000000000000000000000000000 85000000000000000000000000000000000000 (Fd g11 10 2 5) 128 0 [(16, 111, 126702, 112, 126702), (15, 81, 112347, 82, 112347), (14, 56, 95783, 57, 95783), (14, 36, 75618, 37, 75618), (12, 20, 59578, 21, 59578), (9, 10, 40960, 11, 40960), (12, 5, 23831, 6, 23831), (36, 1, 1872, 2, 1872)] = true := by
  decide +kernel

private theorem C11_38_2_5 : Cl 11 38 10 2 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 2 5 i) _ _ c11_38_2_5_0) (by decide +kernel)

private def c11_38_3_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 27000000000000000000000000000000000000 28000000000000000000000000000000000000 (Fd g11 10 3 5) 110 0 [(16, 100, 126702, 101, 122333), (13, 70, 109226, 71, 109226), (14, 49, 95783, 50, 90742), (21, 29, 65536, 30, 65536), (15, 9, 32768, 10, 32768), (17, 2, 8192, 3, 8192), (14, 0, 5041, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_3_5 : Cl 11 38 10 3 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 3 5 i) _ _ c11_38_3_5_0) (by decide +kernel)

private def c11_38_4_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 40000000000000000000000000000000000000 41000000000000000000000000000000000000 (Fd g11 10 4 5) 111 0 [(21, 103, 121241, 104, 117964), (14, 65, 105865, 66, 100824), (17, 43, 81920, 44, 81920), (16, 22, 61166, 23, 56797), (11, 8, 32768, 9, 32768), (15, 3, 14043, 4, 14043), (17, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_4_5 : Cl 11 38 10 4 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 4 5 i) _ _ c11_38_4_5_0) (by decide +kernel)

private def c11_38_6_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 65000000000000000000000000000000000000 66000000000000000000000000000000000000 (Fd g11 10 6 5) 112 0 [(15, 108, 126390, 109, 126390), (15, 80, 112347, 81, 112347), (14, 55, 95783, 56, 95783), (12, 35, 77451, 36, 77451), (14, 21, 60494, 22, 55453), (13, 9, 32768, 10, 32768), (15, 3, 14043, 4, 14043), (14, 0, 5041, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_6_5 : Cl 11 38 10 6 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 6 5 i) _ _ c11_38_6_5_0) (by decide +kernel)

private def c11_38_7_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 86000000000000000000000000000000000000 87000000000000000000000000000000000000 (Fd g11 10 7 5) 113 0 [(16, 111, 126702, 112, 126702), (15, 81, 112347, 82, 112347), (14, 56, 95783, 57, 95783), (14, 36, 75618, 37, 75618), (12, 20, 59578, 21, 59578), (10, 10, 43690, 11, 36408), (18, 4, 15420, 5, 15420), (14, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_7_5 : Cl 11 38 10 7 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 7 5 i) _ _ c11_38_7_5_0) (by decide +kernel)

private def c11_38_8_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 29000000000000000000000000000000000000 30000000000000000000000000000000000000 (Fd g11 10 8 5) 100 0 [(18, 100, 123361, 101, 119506), (15, 67, 107666, 68, 102985), (14, 43, 85700, 44, 85700), (16, 25, 65536, 26, 65536), (16, 9, 30583, 11, 34952), (14, 2, 10082, 3, 10082), (7, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_8_5 : Cl 11 38 10 8 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 8 5 i) _ _ c11_38_8_5_0) (by decide +kernel)

private def c11_38_9_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 48000000000000000000000000000000000000 49000000000000000000000000000000000000 (Fd g11 10 9 5) 104 0 [(15, 105, 126390, 106, 126390), (15, 77, 112347, 78, 107666), (13, 52, 92842, 53, 92842), (10, 34, 80099, 35, 80099), (16, 22, 61166, 23, 56797), (11, 8, 32768, 9, 32768), (13, 3, 16384, 4, 16384), (11, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_9_5 : Cl 11 38 10 9 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 9 5 i) _ _ c11_38_9_5_0) (by decide +kernel)

private def c11_38_11_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 63000000000000000000000000000000000000 64000000000000000000000000000000000000 (Fd g11 10 11 5) 105 0 [(21, 107, 121241, 108, 117964), (18, 69, 104086, 70, 100231), (14, 41, 80659, 42, 80659), (14, 24, 65536, 25, 65536), (9, 11, 49152, 12, 40960), (14, 5, 20164, 6, 20164), (15, 1, 9362, 2, 4681)] = true := by
  decide +kernel

private theorem C11_38_11_5 : Cl 11 38 10 11 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 11 5 i) _ _ c11_38_11_5_0) (by decide +kernel)

private def c11_38_12_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 88000000000000000000000000000000000000 89000000000000000000000000000000000000 (Fd g11 10 12 5) 107 0 [(16, 111, 126702, 112, 126702), (15, 81, 112347, 82, 112347), (14, 56, 95783, 57, 95783), (14, 36, 75618, 37, 75618), (13, 20, 60074, 21, 54613), (15, 9, 32768, 10, 32768), (17, 2, 8192, 3, 8192), (3, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_12_5 : Cl 11 38 10 12 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 12 5 i) _ _ c11_38_12_5_0) (by decide +kernel)

private def c11_38_13_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 21000000000000000000000000000000000000 22000000000000000000000000000000000000 (Fd g11 10 13 5) 92 0 [(14, 97, 126030, 98, 120989), (14, 71, 110907, 72, 110907), (14, 48, 95783, 49, 90742), (20, 28, 65536, 29, 65536), (16, 8, 30583, 10, 34952), (14, 1, 5041, 2, 5041)] = true := by
  decide +kernel

private theorem C11_38_13_5 : Cl 11 38 10 13 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 13 5 i) _ _ c11_38_13_5_0) (by decide +kernel)

private def c11_38_14_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 46000000000000000000000000000000000000 47000000000000000000000000000000000000 (Fd g11 10 14 5) 99 0 [(18, 104, 123361, 105, 119506), (13, 71, 109226, 72, 109226), (13, 50, 92842, 51, 92842), (12, 32, 77451, 33, 77451), (14, 18, 55453, 19, 55453), (14, 7, 30247, 8, 30247), (15, 1, 4681, 2, 4681)] = true := by
  decide +kernel

private theorem C11_38_14_5 : Cl 11 38 10 14 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 14 5 i) _ _ c11_38_14_5_0) (by decide +kernel)

private def c11_38_16_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 61000000000000000000000000000000000000 62000000000000000000000000000000000000 (Fd g11 10 16 5) 100 0 [(15, 107, 126390, 108, 126390), (15, 79, 112347, 80, 112347), (14, 54, 95783, 55, 95783), (14, 34, 75618, 35, 75618), (11, 18, 58982, 19, 58982), (15, 9, 32768, 10, 32768), (12, 2, 11915, 3, 11915), (4, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_16_5 : Cl 11 38 10 16 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 16 5 i) _ _ c11_38_16_5_0) (by decide +kernel)

private def c11_38_17_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 80000000000000000000000000000000000000 81000000000000000000000000000000000000 (Fd g11 10 17 5) 102 0 [(20, 109, 120724, 111, 124173), (22, 72, 99864, 74, 102985), (15, 39, 79579, 40, 79579), (14, 21, 60494, 22, 60494), (15, 9, 32768, 10, 32768), (14, 2, 10082, 3, 10082), (2, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_17_5 : Cl 11 38 10 17 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 17 5 i) _ _ c11_38_17_5_0) (by decide +kernel)

private def c11_38_18_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 23000000000000000000000000000000000000 24000000000000000000000000000000000000 (Fd g11 10 18 5) 90 0 [(14, 97, 120989, 99, 126030), (15, 71, 107666, 73, 112347), (13, 47, 92842, 48, 92842), (20, 28, 68985, 30, 65536), (10, 9, 43690, 10, 36408), (14, 3, 15123, 4, 15123), (4, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_18_5 : Cl 11 38 10 18 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 18 5 i) _ _ c11_38_18_5_0) (by decide +kernel)

private def c11_38_19_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 44000000000000000000000000000000000000 45000000000000000000000000000000000000 (Fd g11 10 19 5) 95 0 [(10, 103, 123790, 105, 131072), (15, 84, 112347, 86, 117028), (15, 58, 93622, 60, 98304), (7, 36, 76458, 38, 87381), (21, 27, 62259, 29, 65536), (13, 8, 32768, 9, 32768), (12, 2, 11915, 3, 11915), (2, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_19_5 : Cl 11 38 10 19 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 19 5 i) _ _ c11_38_19_5_0) (by decide +kernel)

private def c11_38_21_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 69000000000000000000000000000000000000 70000000000000000000000000000000000000 (Fd g11 10 21 5) 99 0 [(15, 108, 126390, 109, 126390), (15, 80, 112347, 81, 112347), (16, 55, 96119, 56, 91750), (24, 32, 65536, 33, 65536), (14, 8, 30247, 10, 35288), (12, 2, 11915, 3, 11915), (3, 1, 32768, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_21_5 : Cl 11 38 10 21 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 21 5 i) _ _ c11_38_21_5_0) (by decide +kernel)

private def c11_38_22_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 82000000000000000000000000000000000000 83000000000000000000000000000000000000 (Fd g11 10 22 5) 100 0 [(17, 110, 126976, 111, 122880), (14, 78, 110907, 79, 110907), (14, 55, 95783, 56, 95783), (14, 35, 75618, 36, 75618), (12, 19, 59578, 20, 59578), (15, 9, 32768, 10, 32768), (12, 2, 11915, 3, 11915), (2, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_22_5 : Cl 11 38 10 22 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 22 5 i) _ _ c11_38_22_5_0) (by decide +kernel)

private def c11_38_23_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 25000000000000000000000000000000000000 26000000000000000000000000000000000000 (Fd g11 10 23 5) 88 0 [(18, 98, 123361, 99, 119506), (14, 65, 105865, 66, 105865), (15, 43, 88941, 44, 88941), (18, 23, 61680, 24, 57825), (11, 7, 32768, 8, 32768), (10, 2, 14563, 3, 14563), (2, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_23_5 : Cl 11 38 10 23 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 23 5 i) _ _ c11_38_23_5_0) (by decide +kernel)

private def c11_38_24_5_0 : run (tst 38 100000000000000000000000000000000000 10000000000000000000000000000000000) 42000000000000000000000000000000000000 43000000000000000000000000000000000000 (Fd g11 10 24 5) 92 0 [(15, 103, 126390, 104, 121709), (14, 75, 110907, 76, 110907), (14, 52, 95783, 53, 95783), (14, 32, 75618, 33, 75618), (15, 16, 51492, 17, 51492), (15, 5, 23405, 6, 23405), (5, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_38_24_5 : Cl 11 38 10 24 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 24 5 i) _ _ c11_38_24_5_0) (by decide +kernel)

theorem r11_38 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 37 ≤ pr 11 a d)
    (h2 : pr 11 a d < 10 ^ 38) : ¬ IsPalindrome (pr 11 a d) := by
  refine fin_sound (L := 38) (by decide) hm11 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 10 = 5 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;> rw [hu, hv]
  · exact C11_38_1_5
  · exact C11_38_2_5
  · exact C11_38_3_5
  · exact C11_38_4_5
  · exact C11_38_6_5
  · exact C11_38_7_5
  · exact C11_38_8_5
  · exact C11_38_9_5
  · exact C11_38_11_5
  · exact C11_38_12_5
  · exact C11_38_13_5
  · exact C11_38_14_5
  · exact C11_38_16_5
  · exact C11_38_17_5
  · exact C11_38_18_5
  · exact C11_38_19_5
  · exact C11_38_21_5
  · exact C11_38_22_5
  · exact C11_38_23_5
  · exact C11_38_24_5

private def c11_39_1_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 670000000000000000000000000000000000000 680000000000000000000000000000000000000 (Fd g11 10 1 5) 169 0 [(21, 134, 124518, 135, 121241), (15, 95, 112347, 96, 107666), (18, 70, 96376, 71, 92521), (21, 44, 75366, 45, 72089), (11, 21, 58982, 22, 58982), (11, 12, 39321, 13, 39321), (12, 6, 23831, 7, 23831), (24, 2, 5698, 3, 5698), (36, 0, 1872, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_1_5 : Cl 11 39 10 1 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 1 5 i) _ _ c11_39_1_5_0) (by decide +kernel)

private def c11_39_2_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 840000000000000000000000000000000000000 850000000000000000000000000000000000000 (Fd g11 10 2 5) 161 0 [(18, 137, 127216, 138, 123361), (16, 103, 113595, 104, 113595), (17, 76, 98304, 77, 98304), (14, 51, 85700, 52, 85700), (19, 33, 65536, 34, 65536), (9, 15, 49152, 16, 49152), (14, 9, 30247, 10, 30247), (25, 3, 8192, 4, 8192), (29, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_2_5 : Cl 11 39 10 2 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 2 5 i) _ _ c11_39_2_5_0) (by decide +kernel)

private def c11_39_3_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 270000000000000000000000000000000000000 280000000000000000000000000000000000000 (Fd g11 10 3 5) 138 0 [(19, 123, 123790, 124, 120149), (15, 88, 112347, 89, 107666), (17, 63, 94208, 64, 94208), (12, 39, 77451, 40, 77451), (16, 25, 61166, 26, 56797), (17, 11, 32768, 12, 32768), (18, 3, 11565, 4, 11565), (24, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_3_5 : Cl 11 39 10 3 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 3 5 i) _ _ c11_39_3_5_0) (by decide +kernel)

private def c11_39_4_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 400000000000000000000000000000000000000 410000000000000000000000000000000000000 (Fd g11 10 4 5) 140 0 [(18, 128, 127216, 129, 123361), (15, 94, 112347, 95, 112347), (15, 69, 98304, 70, 98304), (17, 47, 81920, 48, 81920), (16, 26, 61166, 27, 56797), (12, 12, 41704, 13, 35746), (17, 5, 16384, 6, 16384), (30, 1, 4519, 2, 2259)] = true := by
  decide +kernel

private theorem C11_39_4_5 : Cl 11 39 10 4 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 4 5 i) _ _ c11_39_4_5_0) (by decide +kernel)

private def c11_39_6_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 650000000000000000000000000000000000000 660000000000000000000000000000000000000 (Fd g11 10 6 5) 140 0 [(18, 133, 123361, 135, 127216), (21, 99, 108134, 101, 111411), (14, 65, 95783, 66, 95783), (17, 45, 77824, 46, 77824), (14, 25, 60494, 26, 60494), (14, 13, 40329, 14, 40329), (17, 5, 16384, 6, 16384), (25, 1, 2730, 2, 2730)] = true := by
  decide +kernel

private theorem C11_39_6_5 : Cl 11 39 10 6 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 6 5 i) _ _ c11_39_6_5_0) (by decide +kernel)

private def c11_39_7_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 860000000000000000000000000000000000000 870000000000000000000000000000000000000 (Fd g11 10 7 5) 142 0 [(17, 137, 126976, 138, 126976), (14, 105, 115948, 106, 115948), (14, 81, 105865, 82, 100824), (20, 59, 86231, 60, 86231), (19, 33, 65536, 34, 65536), (14, 15, 45371, 16, 40329), (14, 6, 20164, 7, 20164), (18, 2, 7710, 3, 7710), (12, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_7_5 : Cl 11 39 10 7 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 7 5 i) _ _ c11_39_7_5_0) (by decide +kernel)

private def c11_39_8_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 290000000000000000000000000000000000000 300000000000000000000000000000000000000 (Fd g11 10 8 5) 126 0 [(17, 124, 126976, 125, 122880), (15, 92, 112347, 93, 112347), (15, 67, 98304, 68, 98304), (17, 45, 81920, 46, 81920), (14, 24, 60494, 25, 55453), (14, 12, 40329, 13, 35288), (15, 4, 14043, 5, 14043), (19, 1, 3640, 2, 3640)] = true := by
  decide +kernel

private theorem C11_39_8_5 : Cl 11 39 10 8 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 8 5 i) _ _ c11_39_8_5_0) (by decide +kernel)

private def c11_39_9_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 480000000000000000000000000000000000000 490000000000000000000000000000000000000 (Fd g11 10 9 5) 131 0 [(18, 130, 127216, 131, 123361), (20, 96, 110376, 97, 110376), (14, 63, 95783, 64, 90742), (18, 43, 77101, 44, 77101), (14, 22, 55453, 23, 55453), (9, 11, 40960, 12, 40960), (12, 6, 23831, 7, 23831), (18, 2, 7710, 3, 7710), (8, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_9_5 : Cl 11 39 10 9 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 9 5 i) _ _ c11_39_9_5_0) (by decide +kernel)

private def c11_39_11_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 630000000000000000000000000000000000000 640000000000000000000000000000000000000 (Fd g11 10 11 5) 132 0 [(17, 133, 126976, 134, 122880), (11, 101, 117964, 102, 117964), (14, 82, 105865, 83, 105865), (17, 60, 90112, 61, 90112), (14, 37, 75618, 38, 70577), (12, 22, 59578, 23, 59578), (12, 12, 41704, 13, 41704), (21, 5, 16384, 6, 16384), (14, 0, 5041, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_11_5 : Cl 11 39 10 11 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 11 5 i) _ _ c11_39_11_5_0) (by decide +kernel)

private def c11_39_12_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 880000000000000000000000000000000000000 890000000000000000000000000000000000000 (Fd g11 10 12 5) 135 0 [(17, 137, 126976, 138, 122880), (16, 105, 113595, 106, 113595), (7, 78, 98304, 79, 109226), (24, 66, 88331, 68, 91180), (20, 34, 65536, 35, 65536), (14, 15, 45371, 16, 45371), (17, 6, 20480, 7, 20480), (20, 1, 3449, 2, 3449)] = true := by
  decide +kernel

private theorem C11_39_12_5 : Cl 11 39 10 12 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 12 5 i) _ _ c11_39_12_5_0) (by decide +kernel)

private def c11_39_13_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 210000000000000000000000000000000000000 220000000000000000000000000000000000000 (Fd g11 10 13 5) 116 0 [(20, 120, 124173, 121, 120724), (18, 83, 107941, 84, 104086), (15, 54, 88941, 55, 88941), (14, 34, 75618, 35, 70577), (7, 18, 54613, 20, 65536), (11, 12, 39321, 14, 45875), (21, 5, 16384, 7, 19660), (10, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_13_5 : Cl 11 39 10 13 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 13 5 i) _ _ c11_39_13_5_0) (by decide +kernel)

private def c11_39_14_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 460000000000000000000000000000000000000 470000000000000000000000000000000000000 (Fd g11 10 14 5) 125 0 [(17, 129, 126976, 130, 122880), (18, 97, 111796, 98, 111796), (18, 67, 96376, 68, 92521), (14, 41, 75618, 42, 75618), (16, 25, 61166, 26, 56797), (17, 11, 32768, 12, 32768), (15, 3, 14043, 4, 14043), (10, 0, 7281, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_14_5 : Cl 11 39 10 14 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 14 5 i) _ _ c11_39_14_5_0) (by decide +kernel)

private def c11_39_16_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 610000000000000000000000000000000000000 620000000000000000000000000000000000000 (Fd g11 10 16 5) 126 0 [(24, 132, 122523, 133, 119674), (15, 88, 107666, 89, 107666), (14, 64, 95783, 65, 95783), (17, 44, 77824, 45, 77824), (17, 24, 57344, 25, 53248), (15, 10, 32768, 11, 32768), (18, 3, 11565, 4, 11565), (6, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_16_5 : Cl 11 39 10 16 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 16 5 i) _ _ c11_39_16_5_0) (by decide +kernel)

private def c11_39_17_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 800000000000000000000000000000000000000 810000000000000000000000000000000000000 (Fd g11 10 17 5) 129 0 [(22, 135, 121709, 137, 124830), (18, 94, 104086, 96, 107941), (20, 65, 89680, 66, 89680), (17, 38, 73728, 39, 69632), (11, 20, 58982, 21, 52428), (17, 11, 32768, 12, 32768), (18, 3, 11565, 4, 11565), (6, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_17_5 : Cl 11 39 10 17 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 17 5 i) _ _ c11_39_17_5_0) (by decide +kernel)

private def c11_39_18_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 230000000000000000000000000000000000000 240000000000000000000000000000000000000 (Fd g11 10 18 5) 113 0 [(17, 121, 126976, 122, 122880), (15, 89, 112347, 90, 107666), (18, 64, 96376, 65, 92521), (14, 38, 75618, 39, 75618), (13, 22, 60074, 23, 54613), (12, 11, 41704, 12, 41704), (17, 4, 16384, 5, 16384), (7, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_18_5 : Cl 11 39 10 18 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 18 5 i) _ _ c11_39_18_5_0) (by decide +kernel)

private def c11_39_19_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 440000000000000000000000000000000000000 450000000000000000000000000000000000000 (Fd g11 10 19 5) 120 0 [(20, 128, 124173, 129, 120724), (14, 91, 110907, 92, 110907), (15, 68, 98304, 69, 98304), (17, 46, 81920, 47, 81920), (15, 25, 60854, 26, 56173), (14, 12, 40329, 13, 40329), (18, 4, 15420, 5, 15420), (7, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_19_5 : Cl 11 39 10 19 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 19 5 i) _ _ c11_39_19_5_0) (by decide +kernel)

private def c11_39_21_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 690000000000000000000000000000000000000 700000000000000000000000000000000000000 (Fd g11 10 21 5) 124 0 [(22, 133, 121709, 135, 124830), (20, 92, 103477, 94, 106927), (7, 60, 87381, 62, 98304), (15, 50, 79579, 52, 84260), (20, 31, 62086, 33, 65536), (18, 12, 34695, 14, 38550), (18, 3, 11565, 4, 11565), (4, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_21_5 : Cl 11 39 10 21 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 21 5 i) _ _ c11_39_21_5_0) (by decide +kernel)

private def c11_39_22_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 820000000000000000000000000000000000000 830000000000000000000000000000000000000 (Fd g11 10 22 5) 126 0 [(18, 136, 127216, 137, 127216), (16, 102, 113595, 103, 113595), (19, 75, 98304, 76, 98304), (14, 47, 80659, 48, 80659), (16, 30, 65536, 31, 65536), (7, 14, 43690, 16, 54613), (15, 9, 28086, 11, 32768), (15, 3, 14043, 4, 14043), (6, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_22_5 : Cl 11 39 10 22 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 22 5 i) _ _ c11_39_22_5_0) (by decide +kernel)

private def c11_39_23_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 250000000000000000000000000000000000000 260000000000000000000000000000000000000 (Fd g11 10 23 5) 111 0 [(22, 121, 121709, 123, 121709), (13, 81, 109226, 82, 103765), (14, 60, 95783, 61, 90742), (24, 39, 71234, 41, 71234), (14, 14, 45371, 15, 40329), (17, 5, 20480, 6, 20480), (7, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_39_23_5 : Cl 11 39 10 23 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 23 5 i) _ _ c11_39_23_5_0) (by decide +kernel)

private def c11_39_24_5_0 : run (tst 39 1000000000000000000000000000000000000 100000000000000000000000000000000000) 420000000000000000000000000000000000000 430000000000000000000000000000000000000 (Fd g11 10 24 5) 117 0 [(17, 127, 122880, 129, 126976), (18, 95, 107941, 97, 111796), (13, 65, 92842, 67, 98304), (17, 46, 77824, 48, 81920), (13, 26, 65536, 27, 65536), (17, 13, 36864, 15, 40960), (11, 4, 19660, 5, 19660), (11, 1, 13107, 2, 6553)] = true := by
  decide +kernel

private theorem C11_39_24_5 : Cl 11 39 10 24 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 24 5 i) _ _ c11_39_24_5_0) (by decide +kernel)

theorem r11_39 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 38 ≤ pr 11 a d)
    (h2 : pr 11 a d < 10 ^ 39) : ¬ IsPalindrome (pr 11 a d) := by
  refine fin_sound (L := 39) (by decide) hm11 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 10 = 5 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;> rw [hu, hv]
  · exact C11_39_1_5
  · exact C11_39_2_5
  · exact C11_39_3_5
  · exact C11_39_4_5
  · exact C11_39_6_5
  · exact C11_39_7_5
  · exact C11_39_8_5
  · exact C11_39_9_5
  · exact C11_39_11_5
  · exact C11_39_12_5
  · exact C11_39_13_5
  · exact C11_39_14_5
  · exact C11_39_16_5
  · exact C11_39_17_5
  · exact C11_39_18_5
  · exact C11_39_19_5
  · exact C11_39_21_5
  · exact C11_39_22_5
  · exact C11_39_23_5
  · exact C11_39_24_5

def g12 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))

theorem e12 (a d : ℕ) : g12 a d = pr 12 a d := by
  change _ = ((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q12_38 : rect g12 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 1440 58 = true := by
  decide +kernel

theorem r12_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 12 a d)
    (h2 : pr 12 a d < 10 ^ 38) : ¬ IsPalindrome (pr 12 a d) :=
  rect_sound e12 q12_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q12_39 : rect g12 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 1750 71 = true := by
  decide +kernel

theorem r12_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 12 a d)
    (h2 : pr 12 a d < 10 ^ 39) : ¬ IsPalindrome (pr 12 a d) :=
  rect_sound e12 q12_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g13 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))

theorem e13 (a d : ℕ) : g13 a d = pr 13 a d := by
  change _ = (((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q13_38 : rect g13 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 807 28 = true := by
  decide +kernel

theorem r13_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 13 a d)
    (h2 : pr 13 a d < 10 ^ 38) : ¬ IsPalindrome (pr 13 a d) :=
  rect_sound e13 q13_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q13_39 : rect g13 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 970 34 = true := by
  decide +kernel

theorem r13_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 13 a d)
    (h2 : pr 13 a d < 10 ^ 39) : ¬ IsPalindrome (pr 13 a d) :=
  rect_sound e13 q13_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g14 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))

theorem e14 (a d : ℕ) : g14 a d = pr 14 a d := by
  change _ = ((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q14_38 : rect g14 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 485 15 = true := by
  decide +kernel

theorem r14_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 14 a d)
    (h2 : pr 14 a d < 10 ^ 38) : ¬ IsPalindrome (pr 14 a d) :=
  rect_sound e14 q14_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q14_39 : rect g14 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 578 18 = true := by
  decide +kernel

theorem r14_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 14 a d)
    (h2 : pr 14 a d < 10 ^ 39) : ¬ IsPalindrome (pr 14 a d) :=
  rect_sound e14 q14_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g15 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))

theorem e15 (a d : ℕ) : g15 a d = pr 15 a d := by
  change _ = (((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q15_38 : rect g15 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 307 9 = true := by
  decide +kernel

theorem r15_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 15 a d)
    (h2 : pr 15 a d < 10 ^ 38) : ¬ IsPalindrome (pr 15 a d) :=
  rect_sound e15 q15_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q15_39 : rect g15 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 363 10 = true := by
  decide +kernel

theorem r15_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 15 a d)
    (h2 : pr 15 a d < 10 ^ 39) : ¬ IsPalindrome (pr 15 a d) :=
  rect_sound e15 q15_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g16 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))

theorem e16 (a d : ℕ) : g16 a d = pr 16 a d := by
  change _ = ((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q16_38 : rect g16 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 200 5 = true := by
  decide +kernel

theorem r16_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 16 a d)
    (h2 : pr 16 a d < 10 ^ 38) : ¬ IsPalindrome (pr 16 a d) :=
  rect_sound e16 q16_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q16_39 : rect g16 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 237 6 = true := by
  decide +kernel

theorem r16_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 16 a d)
    (h2 : pr 16 a d < 10 ^ 39) : ¬ IsPalindrome (pr 16 a d) :=
  rect_sound e16 q16_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g17 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))

theorem e17 (a d : ℕ) : g17 a d = pr 17 a d := by
  change _ = (((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q17_38 : rect g17 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 133 3 = true := by
  decide +kernel

theorem r17_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 17 a d)
    (h2 : pr 17 a d < 10 ^ 38) : ¬ IsPalindrome (pr 17 a d) :=
  rect_sound e17 q17_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q17_39 : rect g17 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 158 4 = true := by
  decide +kernel

theorem r17_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 17 a d)
    (h2 : pr 17 a d < 10 ^ 39) : ¬ IsPalindrome (pr 17 a d) :=
  rect_sound e17 q17_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g18 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))

theorem e18 (a d : ℕ) : g18 a d = pr 18 a d := by
  change _ = ((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q18_38 : rect g18 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 89 2 = true := by
  decide +kernel

theorem r18_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 18 a d)
    (h2 : pr 18 a d < 10 ^ 38) : ¬ IsPalindrome (pr 18 a d) :=
  rect_sound e18 q18_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q18_39 : rect g18 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 106 3 = true := by
  decide +kernel

theorem r18_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 18 a d)
    (h2 : pr 18 a d < 10 ^ 39) : ¬ IsPalindrome (pr 18 a d) :=
  rect_sound e18 q18_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g19 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))

theorem e19 (a d : ℕ) : g19 a d = pr 19 a d := by
  change _ = (((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q19_38 : rect g19 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 58 2 = true := by
  decide +kernel

theorem r19_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 19 a d)
    (h2 : pr 19 a d < 10 ^ 38) : ¬ IsPalindrome (pr 19 a d) :=
  rect_sound e19 q19_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q19_39 : rect g19 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 71 2 = true := by
  decide +kernel

theorem r19_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 19 a d)
    (h2 : pr 19 a d < 10 ^ 39) : ¬ IsPalindrome (pr 19 a d) :=
  rect_sound e19 q19_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g20 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))

theorem e20 (a d : ℕ) : g20 a d = pr 20 a d := by
  change _ = ((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q20_38 : rect g20 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 37 1 = true := by
  decide +kernel

theorem r20_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 20 a d)
    (h2 : pr 20 a d < 10 ^ 38) : ¬ IsPalindrome (pr 20 a d) :=
  rect_sound e20 q20_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q20_39 : rect g20 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 46 1 = true := by
  decide +kernel

theorem r20_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 20 a d)
    (h2 : pr 20 a d < 10 ^ 39) : ¬ IsPalindrome (pr 20 a d) :=
  rect_sound e20 q20_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g21 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))) (Nat.add a (Nat.mul 20 d))

theorem e21 (a d : ℕ) : g21 a d = pr 21 a d := by
  change _ = (((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q21_38 : rect g21 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 21 1 = true := by
  decide +kernel

theorem r21_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 21 a d)
    (h2 : pr 21 a d < 10 ^ 38) : ¬ IsPalindrome (pr 21 a d) :=
  rect_sound e21 q21_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q21_39 : rect g21 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 28 1 = true := by
  decide +kernel

theorem r21_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 21 a d)
    (h2 : pr 21 a d < 10 ^ 39) : ¬ IsPalindrome (pr 21 a d) :=
  rect_sound e21 q21_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g22 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))) (Nat.add a (Nat.mul 20 d))) (Nat.add a (Nat.mul 21 d))

theorem e22 (a d : ℕ) : g22 a d = pr 22 a d := by
  change _ = ((((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d)) * (a + 21 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q22_38 : rect g22 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 10 1 = true := by
  decide +kernel

theorem r22_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 22 a d)
    (h2 : pr 22 a d < 10 ^ 38) : ¬ IsPalindrome (pr 22 a d) :=
  rect_sound e22 q22_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q22_39 : rect g22 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 15 1 = true := by
  decide +kernel

theorem r22_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 22 a d)
    (h2 : pr 22 a d < 10 ^ 39) : ¬ IsPalindrome (pr 22 a d) :=
  rect_sound e22 q22_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g23 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))) (Nat.add a (Nat.mul 20 d))) (Nat.add a (Nat.mul 21 d))) (Nat.add a (Nat.mul 22 d))

theorem e23 (a d : ℕ) : g23 a d = pr 23 a d := by
  change _ = (((((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d)) * (a + 21 * d)) * (a + 22 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q23_38 : rect g23 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 3 1 = true := by
  decide +kernel

theorem r23_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 23 a d)
    (h2 : pr 23 a d < 10 ^ 38) : ¬ IsPalindrome (pr 23 a d) :=
  rect_sound e23 q23_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q23_39 : rect g23 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 6 1 = true := by
  decide +kernel

theorem r23_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 23 a d)
    (h2 : pr 23 a d < 10 ^ 39) : ¬ IsPalindrome (pr 23 a d) :=
  rect_sound e23 q23_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g24 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))) (Nat.add a (Nat.mul 20 d))) (Nat.add a (Nat.mul 21 d))) (Nat.add a (Nat.mul 22 d))) (Nat.add a (Nat.mul 23 d))

theorem e24 (a d : ℕ) : g24 a d = pr 24 a d := by
  change _ = ((((((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d)) * (a + 21 * d)) * (a + 22 * d)) * (a + 23 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q24_38 : rect g24 38 10000000000000000000000000000000000000 100000000000000000000000000000000000000 100000000000000000000000000000000000 10000000000000000000000000000000000 0 0 = true := by
  decide +kernel

theorem r24_38 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 37 ≤ pr 24 a d)
    (h2 : pr 24 a d < 10 ^ 38) : ¬ IsPalindrome (pr 24 a d) :=
  rect_sound e24 q24_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

private def q24_39 : rect g24 39 100000000000000000000000000000000000000 1000000000000000000000000000000000000000 1000000000000000000000000000000000000 100000000000000000000000000000000000 1 1 = true := by
  decide +kernel

theorem r24_39 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 38 ≤ pr 24 a d)
    (h2 : pr 24 a d < 10 ^ 39) : ¬ IsPalindrome (pr 24 a d) :=
  rect_sound e24 q24_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro n a d hn ha hd10 ha5 hw P h1 h2 hpal
  change 10 ^ 37 ≤ ∏ i ∈ range n, (a + i * d) at h1
  change ∏ i ∈ range n, (a + i * d) < 10 ^ 39 at h2
  change IsPalindrome (∏ i ∈ range n, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  have hN : n < 25 := by
    by_contra hc
    have h3 : 10 ^ 39 ≤ pr 25 1 5 := by decide +kernel
    have h4 := (pr_mono 25 ha (show 5 ≤ d by omega)).trans (pr_mono_n a d ha (not_lt.mp hc))
    omega
  have hn' : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases Nat.lt_or_ge (pr n a d) (10 ^ 38) with hc | hc
  · rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r8_38 hd10 ha5 h1 hc hpal
    · exact r9_38 hd10 ha5 h1 hc hpal
    · exact r10_38 hd10 ha5 h1 hc hpal
    · exact r11_38 hd10 ha5 h1 hc hpal
    · exact r12_38 ha hd10 h1 hc hpal
    · exact r13_38 ha hd10 h1 hc hpal
    · exact r14_38 ha hd10 h1 hc hpal
    · exact r15_38 ha hd10 h1 hc hpal
    · exact r16_38 ha hd10 h1 hc hpal
    · exact r17_38 ha hd10 h1 hc hpal
    · exact r18_38 ha hd10 h1 hc hpal
    · exact r19_38 ha hd10 h1 hc hpal
    · exact r20_38 ha hd10 h1 hc hpal
    · exact r21_38 ha hd10 h1 hc hpal
    · exact r22_38 ha hd10 h1 hc hpal
    · exact r23_38 ha hd10 h1 hc hpal
    · exact r24_38 ha hd10 h1 hc hpal
  · rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r8_39 hd10 ha5 hc h2 hpal
    · exact r9_39 hd10 ha5 hc h2 hpal
    · exact r10_39 hd10 ha5 hc h2 hpal
    · exact r11_39 hd10 ha5 hc h2 hpal
    · exact r12_39 ha hd10 hc h2 hpal
    · exact r13_39 ha hd10 hc h2 hpal
    · exact r14_39 ha hd10 hc h2 hpal
    · exact r15_39 ha hd10 hc h2 hpal
    · exact r16_39 ha hd10 hc h2 hpal
    · exact r17_39 ha hd10 hc h2 hpal
    · exact r18_39 ha hd10 hc h2 hpal
    · exact r19_39 ha hd10 hc h2 hpal
    · exact r20_39 ha hd10 hc h2 hpal
    · exact r21_39 ha hd10 hc h2 hpal
    · exact r22_39 ha hd10 hc h2 hpal
    · exact r23_39 ha hd10 hc h2 hpal
    · exact r24_39 ha hd10 hc h2 hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3.result
