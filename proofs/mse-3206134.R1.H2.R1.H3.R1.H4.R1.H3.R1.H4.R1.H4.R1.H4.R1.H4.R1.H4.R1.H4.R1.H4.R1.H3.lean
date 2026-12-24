import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite band (H3). `P = ∏ (a + i * d)` satisfies `4 ∣ P`, so `a % 25` and `d % 50` fix `P % 100`,
and a palindrome then has a known leading pair of digits. For each class the kernel sweeps only the
pairs `(a, d)` whose product has that leading pair. The window ends are linear certificates that the
kernel checks at each outer index.
-/

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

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

private def c8_40_1_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 1 5) 1467 0 [(60, 3757, 447644, 3768, 448754), (54, 3347, 426602, 3358, 427838), (55, 2996, 407779, 3006, 406565), (60, 2654, 384329, 2665, 385440), (50, 2303, 363791, 2313, 363791), (57, 2025, 341723, 2035, 341723), (52, 1728, 318684, 1738, 319969), (47, 1475, 296336, 1485, 297761), (44, 1263, 275860, 1272, 277384), (48, 1077, 252383, 1086, 253777), (47, 892, 227951, 901, 229376), (48, 728, 200791, 737, 203579), (45, 581, 175755, 589, 177245), (44, 461, 149361, 468, 150885), (47, 361, 123948, 367, 123948), (48, 273, 97606, 279, 99001), (56, 202, 73876, 207, 73876), (61, 140, 51336, 144, 50244), (80, 93, 32353, 97, 32353), (86, 55, 18504, 58, 18504), (118, 31, 8962, 34, 9522), (260, 14, 3036, 17, 3036)] = true := by
  decide +kernel

private def c8_40_1_5_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 1 5) 2863 1467 [(1298, 2, 202, 5, 202), (98, 0, 675, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_1_5 : Cl 8 40 50 1 5 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 1 5 i) _ _ c8_40_1_5_0).app
    (run_sound (fun i => Fa2 e8 50 1 5 i) _ _ c8_40_1_5_1)) (by decide +kernel)

private def c8_40_1_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 1 15) 1480 0 [(49, 3815, 450560, 3824, 450560), (48, 3478, 432258, 3488, 433653), (50, 3162, 414615, 3171, 414615), (50, 2845, 395890, 2855, 397228), (47, 2543, 377544, 2553, 378969), (56, 2272, 357469, 2282, 358660), (46, 1967, 336418, 1976, 337874), (56, 1730, 316955, 1739, 316955), (43, 1461, 294912, 1469, 294912), (52, 1267, 272424, 1276, 273709), (51, 1051, 247726, 1059, 247726), (38, 860, 224947, 867, 224947), (46, 729, 200977, 737, 202433), (41, 588, 175308, 596, 178585), (48, 478, 150593, 485, 151987), (47, 368, 123948, 374, 123948), (51, 280, 98304, 285, 98304), (53, 204, 73097, 209, 74358), (60, 145, 52206, 150, 53317), (72, 97, 33229, 102, 35075), (94, 60, 19026, 64, 19731), (119, 33, 9441, 36, 9997), (263, 15, 3251, 18, 3251)] = true := by
  decide +kernel

private def c8_40_1_15_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 1 15) 2913 1480 [(1380, 2, 190, 5, 190), (53, 0, 1260, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_1_15 : Cl 8 40 50 1 15 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 1 15 i) _ _ c8_40_1_15_0).app
    (run_sound (fun i => Fa2 e8 50 1 15 i) _ _ c8_40_1_15_1)) (by decide +kernel)

private def c8_40_1_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 1 25) 1574 0 [(60, 3799, 448754, 3809, 448754), (59, 3389, 425984, 3399, 427113), (52, 3006, 406066, 3015, 406066), (56, 2683, 384875, 2693, 386066), (50, 2354, 365129, 2364, 366466), (56, 2075, 343170, 2085, 344361), (45, 1782, 323211, 1791, 323211), (54, 1560, 302949, 1569, 302949), (46, 1312, 279620, 1320, 279620), (45, 1115, 256186, 1124, 257675), (52, 939, 232588, 947, 232588), (40, 756, 208370, 763, 208370), (43, 629, 184124, 636, 184124), (44, 508, 158505, 515, 160029), (57, 401, 129901, 408, 131072), (46, 289, 101944, 295, 103401), (45, 218, 78941, 223, 80430), (50, 163, 60186, 168, 61523), (58, 118, 42540, 122, 43690), (61, 81, 29491, 84, 29491), (94, 53, 16912, 57, 17617), (132, 29, 8004, 32, 8504), (329, 12, 2397, 15, 2397)] = true := by
  decide +kernel

private def c8_40_1_25_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 1 25) 2900 1574 [(1326, 1, 148, 3, 98)] = true := by
  decide +kernel

private theorem C8_40_1_25 : Cl 8 40 50 1 25 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 1 25 i) _ _ c8_40_1_25_0).app
    (run_sound (fun i => Fa2 e8 50 1 25 i) _ _ c8_40_1_25_1)) (by decide +kernel)

private def c8_40_1_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 1 35) 1686 0 [(55, 3783, 449042, 3793, 449042), (52, 3407, 429196, 3417, 429196), (62, 3066, 408257, 3076, 408257), (60, 2680, 385440, 2690, 385440), (58, 2328, 363322, 2337, 362172), (46, 2008, 342243, 2017, 342243), (51, 1767, 321126, 1777, 322437), (48, 1518, 299792, 1527, 301186), (43, 1299, 279308, 1307, 279308), (41, 1116, 258867, 1124, 258867), (47, 954, 236499, 962, 236499), (43, 784, 210651, 793, 213772), (46, 646, 187869, 653, 186413), (48, 515, 160354, 522, 160354), (47, 398, 132496, 405, 133921), (44, 304, 106686, 310, 108210), (54, 232, 82847, 237, 82847), (60, 164, 58871, 169, 59982), (60, 111, 39988, 115, 41098), (76, 74, 25340, 78, 26214), (98, 45, 14188, 48, 14188), (142, 24, 6507, 27, 6971), (405, 9, 1622, 12, 1622)] = true := by
  decide +kernel

private def c8_40_1_35_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 1 35) 2888 1686 [(1202, 1, 109, 2, 54)] = true := by
  decide +kernel

private theorem C8_40_1_35 : Cl 8 40 50 1 35 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 1 35 i) _ _ c8_40_1_35_0).app
    (run_sound (fun i => Fa2 e8 50 1 35 i) _ _ c8_40_1_35_1)) (by decide +kernel)

private def c8_40_1_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 1 45) 1891 0 [(51, 3767, 449576, 3777, 449576), (50, 3417, 430665, 3428, 432002), (55, 3089, 411420, 3099, 411420), (49, 2744, 391850, 2754, 391850), (55, 2451, 372584, 2461, 372584), (44, 2140, 353589, 2149, 353589), (47, 1902, 333378, 1912, 334803), (50, 1663, 312967, 1673, 314305), (44, 1425, 292625, 1434, 292625), (53, 1228, 269705, 1237, 269705), (47, 1011, 245047, 1019, 243622), (49, 836, 219818, 844, 219818), (48, 672, 191030, 680, 192424), (42, 533, 166237, 540, 166237), (44, 426, 140216, 433, 141740), (39, 333, 117274, 339, 118999), (43, 263, 95183, 269, 96743), (51, 200, 72089, 206, 74711), (51, 144, 53739, 149, 55050), (57, 103, 37449, 107, 38619), (70, 70, 24694, 74, 25644), (103, 44, 13492, 47, 14135), (194, 22, 5433, 25, 5433), (555, 6, 946, 9, 946)] = true := by
  decide +kernel

private def c8_40_1_45_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 1 45) 2875 1891 [(984, 0, 66, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_1_45 : Cl 8 40 50 1 45 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 1 45 i) _ _ c8_40_1_45_0).app
    (run_sound (fun i => Fa2 e8 50 1 45 i) _ _ c8_40_1_45_1)) (by decide +kernel)

private def c8_40_2_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 2 5) 1742 0 [(64, 3801, 447309, 3811, 447309), (60, 3365, 425428, 3375, 425428), (46, 2977, 404866, 2986, 404866), (56, 2692, 386066, 2702, 387258), (54, 2362, 364775, 2372, 366012), (53, 2061, 342803, 2071, 344064), (46, 1784, 323310, 1793, 323310), (51, 1557, 302776, 1566, 302776), (43, 1322, 280868, 1331, 282428), (53, 1137, 257102, 1146, 258363), (42, 930, 233372, 938, 234970), (45, 780, 210013, 788, 211502), (47, 636, 185210, 643, 185210), (38, 504, 159411, 511, 161183), (48, 411, 133860, 418, 135255), (37, 313, 111047, 319, 112867), (45, 251, 90856, 256, 90856), (49, 188, 68266, 193, 69632), (59, 137, 49716, 142, 50846), (74, 92, 31421, 97, 33216), (112, 56, 17122, 60, 17712), (176, 27, 7115, 30, 7115), (444, 8, 1331, 11, 1331)] = true := by
  decide +kernel

private def c8_40_2_5_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 2 5) 2627 1742 [(885, 1, 148, 2, 74)] = true := by
  decide +kernel

private theorem C8_40_2_5 : Cl 8 40 50 2 5 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 2 5 i) _ _ c8_40_2_5_0).app
    (run_sound (fun i => Fa2 e8 50 2 5 i) _ _ c8_40_2_5_1)) (by decide +kernel)

private def c8_40_2_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 2 15) 1895 0 [(60, 3756, 448754, 3766, 447644), (59, 3346, 425984, 3356, 425984), (56, 2963, 405131, 2973, 405131), (55, 2617, 383506, 2627, 383506), (45, 2296, 363426, 2306, 364916), (57, 2046, 344064, 2056, 344064), (44, 1747, 321583, 1757, 323107), (44, 1531, 303294, 1541, 304818), (48, 1328, 281665, 1337, 281665), (50, 1121, 258131, 1130, 258131), (47, 925, 233650, 933, 233650), (48, 758, 207763, 766, 207763), (47, 606, 179511, 614, 180936), (45, 478, 153413, 485, 153413), (43, 373, 127951, 380, 129511), (42, 290, 103898, 296, 105496), (42, 224, 83118, 229, 84717), (50, 170, 62861, 175, 64198), (64, 122, 43690, 127, 44730), (82, 79, 26699, 83, 27508), (119, 45, 13329, 49, 13884), (172, 21, 5365, 24, 5748), (576, 6, 911, 9, 911)] = true := by
  decide +kernel

private def c8_40_2_15_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 2 15) 2593 1895 [(698, 0, 94, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_2_15 : Cl 8 40 50 2 15 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 2 15 i) _ _ c8_40_2_15_0).app
    (run_sound (fun i => Fa2 e8 50 2 15 i) _ _ c8_40_2_15_1)) (by decide +kernel)

private def c8_40_2_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 2 25) 1624 0 [(60, 3784, 447644, 3794, 447644), (49, 3375, 427349, 3385, 428714), (47, 3055, 410312, 3065, 410312), (51, 2761, 391905, 2771, 393216), (42, 2457, 375633, 2466, 375633), (47, 2217, 357598, 2226, 357598), (50, 1960, 337042, 1970, 338379), (50, 1703, 315642, 1713, 316980), (56, 1462, 293124, 1471, 293124), (49, 1212, 267605, 1221, 268970), (50, 1012, 243419, 1021, 244756), (47, 827, 217978, 835, 217978), (45, 671, 192139, 679, 193629), (37, 540, 167480, 547, 169301), (45, 445, 144477, 452, 145966), (49, 346, 118784, 352, 118784), (52, 258, 91236, 264, 92521), (62, 186, 66610, 191, 66610), (64, 124, 44730, 128, 44730), (69, 81, 27949, 85, 28912), (112, 51, 15941, 54, 15350), (173, 24, 6096, 27, 6096), (318, 8, 1447, 11, 1653)] = true := by
  decide +kernel

private def c8_40_2_25_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 2 25) 2616 1624 [(992, 1, 198, 3, 132)] = true := by
  decide +kernel

private theorem C8_40_2_25 : Cl 8 40 50 2 25 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 2 25 i) _ _ c8_40_2_25_0).app
    (run_sound (fun i => Fa2 e8 50 2 25 i) _ _ c8_40_2_25_1)) (by decide +kernel)

private def c8_40_2_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 2 35) 1477 0 [(52, 3811, 448471, 3821, 449756), (48, 3455, 430864, 3465, 432258), (49, 3140, 413696, 3149, 413696), (64, 2830, 392175, 2840, 393216), (56, 2447, 369384, 2457, 370576), (48, 2132, 349990, 2141, 349990), (63, 1875, 326622, 1885, 327680), (48, 1562, 302581, 1571, 303975), (44, 1340, 281957, 1349, 283481), (53, 1150, 258363, 1159, 259623), (42, 942, 234970, 950, 236568), (50, 791, 209982, 799, 211320), (49, 631, 182954, 638, 182954), (37, 496, 158378, 502, 158378), (41, 407, 135987, 413, 135987), (40, 322, 112587, 328, 114267), (41, 253, 91750, 259, 93388), (54, 196, 70482, 201, 71718), (60, 138, 49985, 143, 51095), (78, 93, 32342, 97, 32342), (90, 55, 17672, 59, 18408), (136, 31, 8738, 34, 8738), (234, 13, 2812, 16, 3093)] = true := by
  decide +kernel

private def c8_40_2_35_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 2 35) 2638 1477 [(1161, 2, 282, 5, 225)] = true := by
  decide +kernel

private theorem C8_40_2_35 : Cl 8 40 50 2 35 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 2 35 i) _ _ c8_40_2_35_0).app
    (run_sound (fun i => Fa2 e8 50 2 35 i) _ _ c8_40_2_35_1)) (by decide +kernel)

private def c8_40_2_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 2 45) 1473 0 [(51, 3767, 449576, 3777, 449576), (50, 3417, 430665, 3428, 432002), (55, 3089, 411420, 3099, 411420), (49, 2744, 391850, 2754, 391850), (53, 2451, 373051, 2461, 373051), (45, 2150, 353000, 2160, 354490), (48, 1907, 333257, 1917, 334651), (50, 1663, 312967, 1673, 314305), (44, 1425, 292625, 1434, 292625), (54, 1228, 269563, 1237, 269563), (49, 1007, 244394, 1015, 243029), (49, 825, 217088, 833, 217088), (37, 663, 192967, 671, 194787), (40, 555, 171401, 562, 173082), (48, 450, 145015, 457, 146410), (50, 344, 117697, 350, 117697), (49, 255, 91477, 261, 92842), (52, 187, 69391, 192, 69391), (62, 133, 48346, 137, 48346), (68, 87, 30322, 92, 32278), (90, 56, 18408, 59, 18408), (118, 31, 8962, 34, 9522), (262, 14, 3013, 17, 3013)] = true := by
  decide +kernel

private def c8_40_2_45_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 2 45) 2604 1473 [(1131, 2, 289, 5, 231)] = true := by
  decide +kernel

private theorem C8_40_2_45 : Cl 8 40 50 2 45 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 2 45 i) _ _ c8_40_2_45_0).app
    (run_sound (fun i => Fa2 e8 50 2 45 i) _ _ c8_40_2_45_1)) (by decide +kernel)

private def c8_40_3_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 3 5) 1372 0 [(50, 3757, 449389, 3768, 450727), (54, 3414, 430311, 3425, 431548), (52, 3059, 409921, 3070, 411206), (58, 2733, 389766, 2744, 390916), (47, 2389, 370420, 2399, 370420), (59, 2123, 349148, 2133, 349148), (52, 1809, 325109, 1819, 326394), (52, 1551, 303264, 1561, 304549), (44, 1311, 280433, 1320, 281957), (52, 1122, 258288, 1131, 258288), (50, 918, 231382, 927, 232719), (49, 742, 204800, 750, 204800), (50, 589, 175208, 597, 176545), (49, 456, 147456, 463, 147456), (40, 347, 120989, 353, 122669), (48, 273, 97606, 279, 99001), (49, 202, 73728, 207, 75093), (59, 146, 53106, 151, 54236), (64, 99, 35368, 103, 36408), (76, 65, 22719, 68, 22719), (108, 38, 11637, 42, 12249), (210, 19, 4703, 22, 4703)] = true := by
  decide +kernel

private def c8_40_3_5_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 3 5) 2447 1372 [(744, 4, 529, 7, 529), (331, 0, 198, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_3_5 : Cl 8 40 50 3 5 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 3 5 i) _ _ c8_40_3_5_0).app
    (run_sound (fun i => Fa2 e8 50 3 5 i) _ _ c8_40_3_5_1)) (by decide +kernel)

private def c8_40_3_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 3 15) 1570 0 [(62, 3800, 448008, 3810, 448008), (64, 3377, 425463, 3387, 425463), (50, 2963, 403915, 2972, 403915), (51, 2654, 384040, 2664, 385351), (50, 2355, 365129, 2365, 366466), (55, 2076, 343457, 2086, 344670), (47, 1788, 323405, 1797, 323405), (53, 1556, 302473, 1565, 302473), (44, 1313, 280433, 1321, 280433), (43, 1125, 259023, 1133, 259023), (49, 955, 236202, 963, 236202), (40, 780, 211731, 787, 211731), (48, 650, 186847, 658, 188241), (40, 514, 161319, 521, 162999), (41, 415, 137625, 422, 139264), (52, 329, 111796, 335, 111796), (52, 241, 86096, 246, 86096), (53, 173, 63015, 178, 64275), (64, 122, 43690, 127, 44730), (61, 81, 29491, 84, 29491), (94, 53, 16912, 57, 17617), (130, 29, 8128, 32, 8636), (327, 12, 2412, 15, 2412)] = true := by
  decide +kernel

private def c8_40_3_15_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 3 15) 2479 1570 [(909, 1, 216, 3, 144)] = true := by
  decide +kernel

private theorem C8_40_3_15 : Cl 8 40 50 3 15 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 3 15 i) _ _ c8_40_3_15_0).app
    (run_sound (fun i => Fa2 e8 50 3 15 i) _ _ c8_40_3_15_1)) (by decide +kernel)

private def c8_40_3_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 3 25) 1717 0 [(50, 3770, 449389, 3780, 449389), (53, 3427, 431025, 3437, 431025), (47, 3079, 411737, 3089, 413161), (64, 2783, 392175, 2793, 392175), (58, 2401, 369071, 2411, 369071), (47, 2076, 347625, 2085, 347625), (56, 1826, 325296, 1836, 326488), (45, 1548, 303848, 1558, 305338), (52, 1340, 282704, 1349, 282704), (52, 1116, 255718, 1125, 257003), (40, 914, 233577, 922, 233577), (52, 771, 208173, 779, 208173), (46, 607, 180588, 614, 180588), (40, 481, 154597, 488, 156278), (46, 387, 129615, 393, 129615), (46, 296, 104857, 302, 106313), (42, 223, 81520, 228, 83118), (56, 170, 61961, 175, 63152), (55, 118, 43690, 122, 43690), (63, 82, 29596, 85, 29596), (108, 53, 16537, 57, 17149), (171, 26, 6939, 29, 6939), (428, 8, 1381, 11, 1381)] = true := by
  decide +kernel

private def c8_40_3_25_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 3 25) 2458 1717 [(741, 1, 177, 2, 88)] = true := by
  decide +kernel

private theorem C8_40_3_25 : Cl 8 40 50 3 25 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 3 25 i) _ _ c8_40_3_25_0).app
    (run_sound (fun i => Fa2 e8 50 3 25 i) _ _ c8_40_3_25_1)) (by decide +kernel)

private def c8_40_3_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 3 35) 1850 0 [(52, 3811, 448471, 3821, 449756), (48, 3455, 430864, 3465, 432258), (53, 3139, 412120, 3149, 413380), (60, 2805, 390994, 2815, 392105), (56, 2447, 369384, 2457, 370576), (48, 2132, 349990, 2141, 349990), (64, 1875, 326639, 1885, 327680), (46, 1557, 302921, 1566, 304378), (46, 1345, 282532, 1353, 282532), (52, 1146, 258288, 1155, 259573), (44, 941, 233186, 950, 236234), (50, 784, 208645, 792, 209982), (47, 625, 182361, 632, 182361), (39, 495, 156941, 502, 158666), (56, 401, 129880, 408, 131072), (48, 291, 101789, 297, 103184), (47, 217, 78358, 222, 79782), (61, 160, 56797, 165, 57890), (62, 108, 38676, 112, 39751), (74, 71, 24239, 75, 25137), (108, 44, 13474, 47, 13474), (161, 22, 5734, 25, 6144), (528, 7, 1119, 10, 1119)] = true := by
  decide +kernel

private def c8_40_3_35_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 3 35) 2489 1850 [(639, 0, 102, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_3_35 : Cl 8 40 50 3 35 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 3 35 i) _ _ c8_40_3_35_0).app
    (run_sound (fun i => Fa2 e8 50 3 35 i) _ _ c8_40_3_35_1)) (by decide +kernel)

private def c8_40_3_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 3 45) 1588 0 [(50, 3782, 449389, 3792, 449389), (57, 3439, 430665, 3449, 430665), (58, 3065, 409312, 3075, 409312), (58, 2703, 387467, 2713, 387467), (48, 2361, 366722, 2371, 368117), (46, 2093, 348068, 2102, 348068), (58, 1848, 326530, 1858, 327680), (46, 1560, 304378, 1569, 304378), (51, 1346, 281804, 1355, 281804), (52, 1127, 258288, 1135, 257003), (52, 923, 231303, 931, 231303), (40, 740, 205010, 748, 206690), (45, 615, 181713, 623, 183202), (47, 491, 155291, 498, 155291), (42, 381, 129473, 387, 129473), (48, 298, 104578, 304, 105973), (44, 222, 80776, 227, 82301), (50, 167, 61523, 172, 62861), (52, 121, 44975, 125, 46260), (79, 85, 29407, 89, 29407), (90, 50, 16199, 54, 16936), (136, 28, 7767, 31, 8252), (339, 11, 2132, 14, 2132)] = true := by
  decide +kernel

private def c8_40_3_45_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 3 45) 2468 1588 [(880, 1, 223, 3, 149)] = true := by
  decide +kernel

private theorem C8_40_3_45 : Cl 8 40 50 3 45 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 3 45 i) _ _ c8_40_3_45_0).app
    (run_sound (fun i => Fa2 e8 50 3 45 i) _ _ c8_40_3_45_1)) (by decide +kernel)

private def c8_40_4_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 4 5) 1480 0 [(52, 3815, 448471, 3825, 449756), (52, 3459, 430481, 3469, 431766), (49, 3118, 412330, 3127, 412330), (58, 2809, 392066, 2819, 393216), (56, 2462, 370576, 2472, 371767), (49, 2145, 349525, 2155, 350890), (65, 1884, 327680, 1893, 327680), (52, 1559, 300694, 1569, 303264), (44, 1321, 280433, 1329, 280433), (44, 1133, 259095, 1141, 259095), (47, 959, 236499, 967, 236499), (46, 790, 211171, 797, 211171), (48, 642, 185452, 649, 185452), (44, 507, 158505, 514, 160029), (55, 400, 129858, 407, 131072), (50, 292, 101647, 298, 102985), (51, 215, 77332, 220, 78643), (59, 155, 56496, 159, 55366), (76, 105, 36700, 109, 36700), (96, 63, 20005, 67, 20695), (120, 34, 9913, 37, 10463), (267, 15, 3202, 18, 3202)] = true := by
  decide +kernel

private def c8_40_4_5_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 4 5) 2390 1480 [(910, 2, 360, 5, 288)] = true := by
  decide +kernel

private theorem C8_40_4_5 : Cl 8 40 50 4 5 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 4 5 i) _ _ c8_40_4_5_0).app
    (run_sound (fun i => Fa2 e8 50 4 5 i) _ _ c8_40_4_5_1)) (by decide +kernel)

private def c8_40_4_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 4 15) 1749 0 [(60, 3756, 448754, 3766, 447644), (60, 3346, 426539, 3356, 425428), (60, 2956, 403213, 2967, 404323), (56, 2587, 381300, 2597, 381300), (49, 2262, 360448, 2272, 361813), (54, 1992, 340045, 2002, 340045), (42, 1712, 319687, 1722, 321286), (48, 1507, 299792, 1517, 301186), (48, 1288, 277482, 1297, 277482), (46, 1084, 253405, 1093, 254862), (48, 906, 230073, 915, 231467), (47, 738, 205156, 746, 205156), (47, 592, 178086, 599, 176662), (48, 465, 149198, 472, 149198), (40, 357, 124350, 363, 124350), (37, 282, 103765, 287, 103765), (42, 224, 83118, 229, 84717), (56, 170, 61961, 175, 63152), (53, 118, 44110, 122, 44110), (77, 82, 28456, 86, 28456), (107, 49, 15456, 52, 15456), (178, 24, 6294, 27, 6294), (446, 7, 1178, 10, 1178)] = true := by
  decide +kernel

private def c8_40_4_15_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 4 15) 2348 1749 [(599, 1, 219, 2, 109)] = true := by
  decide +kernel

private theorem C8_40_4_15 : Cl 8 40 50 4 15 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 4 15 i) _ _ c8_40_4_15_0).app
    (run_sound (fun i => Fa2 e8 50 4 15 i) _ _ c8_40_4_15_1)) (by decide +kernel)

private def c8_40_4_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 4 25) 1716 0 [(53, 3769, 448669, 3780, 449929), (47, 3407, 430258, 3417, 431682), (56, 3098, 412281, 3108, 412281), (62, 2746, 389992, 2756, 389992), (50, 2378, 367804, 2388, 369141), (45, 2098, 350021, 2107, 350021), (50, 1857, 329017, 1867, 330354), (49, 1606, 308565, 1616, 309930), (53, 1376, 286089, 1385, 286089), (46, 1145, 260687, 1154, 262144), (39, 962, 239723, 971, 241448), (44, 820, 217945, 828, 219469), (49, 673, 191146, 681, 192512), (39, 531, 165564, 538, 167289), (46, 432, 141266, 439, 142722), (50, 333, 115022, 339, 115022), (46, 246, 88837, 252, 90294), (61, 184, 65536, 189, 66628), (68, 123, 44016, 127, 44016), (76, 78, 27088, 82, 27962), (103, 47, 14777, 50, 14777), (154, 24, 6425, 27, 6853), (430, 8, 1374, 11, 1374)] = true := by
  decide +kernel

private def c8_40_4_25_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 4 25) 2359 1716 [(643, 1, 204, 2, 102)] = true := by
  decide +kernel

private theorem C8_40_4_25 : Cl 8 40 50 4 25 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 4 25 i) _ _ c8_40_4_25_0).app
    (run_sound (fun i => Fa2 e8 50 4 25 i) _ _ c8_40_4_25_1)) (by decide +kernel)

private def c8_40_4_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 4 35) 1513 0 [(55, 3783, 449042, 3793, 449042), (52, 3407, 429196, 3417, 429196), (55, 3066, 408993, 3076, 408993), (52, 2723, 389360, 2733, 390645), (45, 2414, 370874, 2424, 372363), (56, 2159, 350319, 2169, 351511), (60, 1859, 326569, 1869, 327680), (46, 1561, 304378, 1570, 305834), (53, 1347, 282308, 1356, 282308), (49, 1119, 256682, 1128, 258048), (39, 928, 234549, 936, 236274), (43, 788, 212211, 796, 213772), (52, 648, 185042, 656, 186327), (42, 502, 158245, 509, 159843), (49, 400, 132437, 407, 133802), (46, 302, 106313, 308, 107770), (43, 228, 82700, 233, 84260), (49, 173, 64170, 178, 65536), (56, 126, 46470, 130, 46470), (66, 87, 31255, 90, 31255), (94, 55, 17617, 59, 18321), (125, 30, 8456, 33, 8984), (286, 13, 2759, 16, 2759)] = true := by
  decide +kernel

private def c8_40_4_35_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 4 35) 2369 1513 [(856, 2, 306, 4, 229)] = true := by
  decide +kernel

private theorem C8_40_4_35 : Cl 8 40 50 4 35 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 4 35 i) _ _ c8_40_4_35_0).app
    (run_sound (fun i => Fa2 e8 50 4 35 i) _ _ c8_40_4_35_1)) (by decide +kernel)

private def c8_40_4_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 4 45) 1522 0 [(59, 3796, 448582, 3806, 448582), (63, 3393, 425984, 3403, 425984), (45, 2985, 406621, 2994, 406621), (49, 2705, 387754, 2715, 389120), (56, 2415, 368193, 2425, 369384), (58, 2100, 344926, 2110, 346076), (47, 1795, 324830, 1804, 324830), (43, 1563, 304274, 1572, 305834), (44, 1363, 285005, 1372, 286529), (54, 1171, 260907, 1180, 262144), (39, 957, 237999, 965, 239723), (39, 815, 217303, 823, 219028), (49, 685, 192512, 693, 193877), (44, 542, 166126, 549, 167650), (42, 430, 140662, 437, 142261), (47, 340, 116825, 346, 116825), (49, 257, 91477, 262, 91477), (47, 188, 68385, 194, 71234), (64, 139, 49932, 143, 49932), (71, 91, 31831, 95, 32768), (98, 56, 17566, 60, 18241), (124, 30, 8525, 33, 9057), (291, 13, 2711, 16, 2711)] = true := by
  decide +kernel

private def c8_40_4_45_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 4 45) 2379 1522 [(857, 2, 306, 4, 229)] = true := by
  decide +kernel

private theorem C8_40_4_45 : Cl 8 40 50 4 45 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 4 45 i) _ _ c8_40_4_45_0).app
    (run_sound (fun i => Fa2 e8 50 4 45 i) _ _ c8_40_4_45_1)) (by decide +kernel)

private def c8_40_6_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 6 5) 1495 0 [(55, 3787, 449042, 3797, 449042), (49, 3411, 430080, 3421, 430080), (61, 3089, 409600, 3099, 409600), (60, 2708, 387662, 2718, 387662), (41, 2355, 368640, 2364, 368640), (49, 2124, 349525, 2134, 350890), (61, 1862, 326587, 1872, 327680), (46, 1559, 304378, 1568, 304378), (51, 1345, 281804, 1354, 281804), (51, 1126, 258211, 1134, 256901), (48, 926, 232861, 934, 232861), (38, 757, 209006, 764, 209006), (48, 635, 184058, 643, 185452), (39, 501, 158666, 508, 160390), (43, 406, 135753, 413, 137313), (42, 318, 111890, 324, 113489), (43, 247, 90502, 252, 90502), (49, 187, 68266, 193, 70997), (64, 136, 48891, 141, 49932), (70, 88, 30393, 93, 32293), (90, 56, 18408, 59, 18408), (118, 31, 8962, 34, 9522), (279, 14, 3064, 17, 3064)] = true := by
  decide +kernel

private def c8_40_6_5_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 6 5) 2236 1495 [(741, 2, 354, 4, 265)] = true := by
  decide +kernel

private theorem C8_40_6_5 : Cl 8 40 50 6 5 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 6 5 i) _ _ c8_40_6_5_0).app
    (run_sound (fun i => Fa2 e8 50 6 5 i) _ _ c8_40_6_5_1)) (by decide +kernel)

private def c8_40_6_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 6 15) 1573 0 [(55, 3771, 449042, 3781, 449042), (49, 3395, 430080, 3405, 430080), (57, 3073, 409600, 3083, 409600), (53, 2717, 389435, 2727, 389435), (58, 2402, 369071, 2412, 369071), (43, 2077, 347964, 2086, 347964), (49, 1848, 329045, 1858, 330410), (52, 1602, 307119, 1612, 308404), (43, 1359, 285549, 1368, 287110), (48, 1171, 263538, 1180, 264932), (50, 978, 239407, 987, 240744), (49, 796, 212992, 804, 212992), (45, 637, 186181, 645, 187671), (41, 510, 160563, 517, 162201), (48, 409, 135255, 416, 136649), (46, 310, 107770, 317, 110683), (43, 235, 85820, 240, 87381), (57, 178, 64365, 183, 65536), (64, 122, 43690, 127, 44730), (70, 79, 27544, 83, 28493), (94, 50, 16207, 53, 16207), (131, 27, 7561, 30, 8065), (328, 11, 2204, 14, 2204)] = true := by
  decide +kernel

private def c8_40_6_15_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 6 15) 2226 1573 [(653, 1, 301, 3, 201)] = true := by
  decide +kernel

private theorem C8_40_6_15 : Cl 8 40 50 6 15 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 6 15 i) _ _ c8_40_6_15_0).app
    (run_sound (fun i => Fa2 e8 50 6 15 i) _ _ c8_40_6_15_1)) (by decide +kernel)

private def c8_40_6_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 6 25) 1653 0 [(56, 3754, 448027, 3765, 449219), (57, 3371, 427154, 3382, 428324), (59, 2999, 405645, 3010, 406775), (56, 2634, 384875, 2644, 384875), (50, 2306, 363791, 2316, 363791), (56, 2028, 341978, 2038, 341978), (43, 1736, 321438, 1746, 322998), (52, 1525, 300694, 1535, 301979), (48, 1287, 277482, 1296, 277482), (45, 1084, 254696, 1093, 256186), (44, 909, 231662, 918, 233186), (44, 754, 207276, 762, 208800), (47, 614, 180936, 622, 182361), (39, 485, 155216, 492, 156941), (37, 392, 134712, 399, 136533), (40, 317, 112587, 323, 114267), (39, 249, 93130, 254, 93130), (42, 194, 71929, 199, 73528), (48, 147, 55775, 152, 57169), (58, 107, 39091, 111, 40241), (63, 73, 26425, 76, 26425), (103, 47, 14777, 51, 15420), (142, 24, 6507, 27, 6971), (385, 9, 1706, 12, 1706)] = true := by
  decide +kernel

private def c8_40_6_25_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 6 25) 2216 1653 [(563, 1, 233, 2, 116)] = true := by
  decide +kernel

private theorem C8_40_6_25 : Cl 8 40 50 6 25 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 6 25 i) _ _ c8_40_6_25_0).app
    (run_sound (fun i => Fa2 e8 50 6 25 i) _ _ c8_40_6_25_1)) (by decide +kernel)

private def c8_40_6_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 6 35) 1513 0 [(56, 3811, 448027, 3821, 449219), (47, 3429, 430258, 3438, 430258), (46, 3121, 413604, 3130, 413604), (53, 2830, 394476, 2840, 395736), (48, 2511, 375089, 2521, 376483), (53, 2236, 355406, 2246, 356667), (44, 1949, 335300, 1958, 336824), (55, 1723, 316757, 1732, 316757), (48, 1458, 292820, 1467, 294214), (48, 1243, 270510, 1252, 271904), (41, 1046, 249036, 1054, 250675), (44, 890, 227089, 898, 228613), (41, 737, 203161, 745, 204800), (49, 610, 178858, 617, 178858), (48, 477, 150593, 484, 151987), (50, 367, 123047, 373, 123047), (52, 274, 96376, 279, 95091), (54, 198, 71718, 203, 71718), (59, 140, 50846, 144, 50846), (80, 94, 31523, 99, 33182), (87, 56, 18289, 59, 18289), (119, 32, 9441, 35, 9997), (291, 14, 2937, 17, 2937)] = true := by
  decide +kernel

private def c8_40_6_35_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 6 35) 2255 1513 [(742, 2, 353, 4, 265)] = true := by
  decide +kernel

private theorem C8_40_6_35 : Cl 8 40 50 6 35 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 6 35 i) _ _ c8_40_6_35_0).app
    (run_sound (fun i => Fa2 e8 50 6 35 i) _ _ c8_40_6_35_1)) (by decide +kernel)

private def c8_40_6_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 6 45) 1486 0 [(59, 3796, 448582, 3806, 448582), (58, 3393, 427708, 3403, 427708), (48, 3016, 407159, 3025, 407159), (56, 2717, 387258, 2727, 388449), (45, 2387, 369384, 2396, 369384), (50, 2133, 349079, 2143, 350416), (61, 1866, 326587, 1876, 327680), (43, 1563, 304274, 1572, 305834), (44, 1363, 285005, 1372, 286529), (55, 1171, 260930, 1180, 262144), (44, 953, 236234, 961, 237758), (40, 794, 213412, 802, 215092), (52, 663, 187612, 671, 188897), (41, 515, 160563, 522, 162201), (34, 415, 139015, 421, 141001), (49, 342, 117418, 348, 117418), (39, 255, 93130, 261, 94854), (55, 200, 72817, 205, 72817), (63, 140, 50737, 144, 49680), (77, 92, 31905, 96, 31905), (93, 55, 17808, 59, 18521), (126, 30, 8388, 33, 8912), (254, 13, 2849, 16, 2849)] = true := by
  decide +kernel

private def c8_40_6_45_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 6 45) 2245 1486 [(759, 2, 345, 5, 345)] = true := by
  decide +kernel

private theorem C8_40_6_45 : Cl 8 40 50 6 45 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 6 45 i) _ _ c8_40_6_45_0).app
    (run_sound (fun i => Fa2 e8 50 6 45 i) _ _ c8_40_6_45_1)) (by decide +kernel)

private def c8_40_7_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 7 5) 2206 0 [(56, 3815, 448027, 3825, 449219), (50, 3432, 429327, 3442, 430665), (52, 3105, 411206, 3114, 411206), (54, 2778, 390742, 2788, 391979), (49, 2456, 371370, 2466, 372736), (50, 2178, 351754, 2188, 353091), (51, 1910, 331612, 1919, 332922), (55, 1651, 309475, 1660, 309475), (43, 1393, 288670, 1401, 288670), (47, 1203, 266418, 1212, 267842), (42, 1013, 244561, 1021, 246159), (38, 857, 224947, 864, 224947), (42, 727, 201403, 734, 203001), (38, 598, 178895, 605, 180666), (39, 494, 156941, 501, 158666), (55, 400, 129858, 407, 131072), (48, 292, 101789, 298, 103184), (43, 218, 79579, 223, 81139), (56, 165, 59578, 170, 60769), (57, 115, 42130, 119, 42130), (72, 78, 26768, 82, 27691), (120, 48, 14318, 52, 14869), (192, 22, 5489, 25, 5489), (533, 6, 985, 9, 985), (324, 0, 202, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_7_5 : Cl 8 40 50 7 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 5 i) _ _ c8_40_7_5_0) (by decide +kernel)

private def c8_40_7_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 7 15) 1875 0 [(55, 3771, 449042, 3781, 449042), (49, 3395, 430080, 3405, 430080), (61, 3073, 409600, 3083, 409600), (61, 2692, 386662, 2702, 386662), (58, 2333, 364472, 2343, 364472), (45, 2012, 342574, 2021, 342574), (47, 1776, 323405, 1786, 324830), (53, 1544, 301213, 1554, 302473), (43, 1301, 279308, 1310, 280868), (41, 1117, 258867, 1126, 260505), (39, 956, 239723, 964, 239723), (49, 813, 215722, 821, 215722), (47, 652, 188059, 660, 189484), (40, 518, 162999, 525, 164680), (41, 418, 139264, 425, 140902), (39, 332, 117274, 338, 118999), (51, 262, 93061, 268, 94371), (59, 190, 68925, 195, 68925), (64, 129, 46811, 133, 46811), (77, 84, 29318, 88, 29318), (109, 50, 15777, 53, 15777), (192, 24, 6176, 27, 6176), (555, 6, 946, 9, 946)] = true := by
  decide +kernel

private def c8_40_7_15_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 7 15) 2178 1875 [(303, 0, 217, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_7_15 : Cl 8 40 50 7 15 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 7 15 i) _ _ c8_40_7_15_0).app
    (run_sound (fun i => Fa2 e8 50 7 15 i) _ _ c8_40_7_15_1)) (by decide +kernel)

private def c8_40_7_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 7 25) 2197 0 [(63, 3798, 447124, 3808, 447124), (62, 3369, 425446, 3379, 425446), (48, 2968, 404371, 2977, 404371), (47, 2671, 386092, 2681, 387517), (52, 2394, 367515, 2404, 368800), (58, 2102, 344926, 2112, 346076), (49, 1797, 323584, 1806, 323584), (51, 1555, 302776, 1564, 302776), (44, 1320, 280433, 1329, 281957), (49, 1132, 258048, 1140, 258048), (49, 939, 233472, 947, 233472), (38, 766, 210777, 773, 210777), (41, 643, 186777, 651, 188416), (43, 526, 162279, 533, 163840), (50, 419, 136421, 426, 137759), (44, 316, 109734, 322, 111258), (50, 242, 86935, 247, 86935), (52, 176, 64250, 181, 65536), (51, 126, 47185, 130, 47185), (66, 90, 32263, 93, 32263), (90, 57, 18408, 61, 19145), (129, 32, 9216, 35, 9216), (323, 13, 2645, 16, 2645), (648, 1, 303, 3, 202)] = true := by
  decide +kernel

private theorem C8_40_7_25 : Cl 8 40 50 7 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 25 i) _ _ c8_40_7_25_0) (by decide +kernel)

private def c8_40_7_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 7 35) 1648 0 [(59, 3753, 448582, 3763, 447452), (62, 3350, 426521, 3360, 425446), (46, 2948, 404866, 2958, 406323), (54, 2663, 387033, 2673, 387033), (50, 2345, 366466, 2355, 366466), (58, 2065, 344926, 2075, 344926), (52, 1760, 321254, 1770, 322539), (49, 1505, 299008, 1515, 300373), (42, 1282, 278128, 1291, 279726), (52, 1103, 255718, 1112, 255718), (49, 901, 229376, 909, 229376), (48, 730, 203579, 738, 203579), (50, 582, 175208, 589, 173871), (48, 449, 145015, 456, 146410), (50, 343, 117697, 349, 117697), (49, 254, 91477, 260, 92842), (52, 186, 69391, 191, 69391), (62, 132, 48346, 136, 48346), (78, 87, 30640, 91, 30640), (96, 51, 16556, 55, 17246), (162, 27, 7327, 30, 7327), (380, 9, 1729, 12, 1729)] = true := by
  decide +kernel

private def c8_40_7_35_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 7 35) 2168 1648 [(520, 1, 252, 2, 126)] = true := by
  decide +kernel

private theorem C8_40_7_35 : Cl 8 40 50 7 35 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 7 35 i) _ _ c8_40_7_35_0).app
    (run_sound (fun i => Fa2 e8 50 7 35 i) _ _ c8_40_7_35_1)) (by decide +kernel)

private def c8_40_7_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 7 45) 2187 0 [(63, 3781, 447124, 3791, 447124), (47, 3352, 427408, 3362, 427408), (52, 3046, 408636, 3056, 409921), (62, 2721, 387844, 2731, 387844), (45, 2356, 367895, 2365, 367895), (47, 2104, 349050, 2113, 349050), (60, 1853, 326569, 1863, 327680), (43, 1555, 304274, 1564, 305834), (50, 1355, 283543, 1364, 283543), (49, 1139, 259413, 1148, 260778), (41, 945, 235929, 954, 237568), (49, 797, 211626, 805, 212992), (39, 639, 187984, 646, 187984), (43, 528, 163840, 535, 165400), (42, 420, 139064, 427, 140662), (50, 331, 113684, 337, 113684), (47, 245, 88331, 250, 88331), (52, 182, 65536, 187, 68106), (51, 130, 48496, 134, 49807), (76, 92, 32331, 96, 32331), (93, 55, 17808, 59, 18521), (124, 30, 8525, 33, 9057), (284, 13, 2778, 16, 2778), (678, 2, 387, 4, 290)] = true := by
  decide +kernel

private theorem C8_40_7_45 : Cl 8 40 50 7 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 7 45 i) _ _ c8_40_7_45_0) (by decide +kernel)

private def c8_40_8_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 8 5) 2099 0 [(56, 3815, 448027, 3825, 449219), (50, 3432, 429327, 3442, 430665), (52, 3105, 411206, 3114, 411206), (54, 2778, 390742, 2788, 391979), (47, 2456, 371845, 2466, 373270), (47, 2189, 353324, 2199, 354749), (58, 1936, 333428, 1945, 333428), (46, 1642, 310203, 1651, 311660), (52, 1424, 289129, 1433, 290414), (49, 1195, 266240, 1203, 264874), (51, 997, 241172, 1005, 241172), (49, 810, 212992, 818, 214357), (46, 651, 187869, 658, 187869), (39, 521, 163840, 527, 163840), (37, 424, 140174, 430, 141994), (39, 344, 118999, 350, 120724), (49, 273, 95573, 279, 96938), (49, 201, 72362, 207, 75093), (60, 147, 53317, 151, 53317), (63, 99, 34882, 103, 35939), (71, 65, 22469, 69, 23405), (105, 41, 12603, 44, 12603), (222, 20, 4744, 23, 4744), (708, 4, 556, 7, 556)] = true := by
  decide +kernel

private def c8_40_8_5_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 8 5) 2164 2099 [(65, 0, 1024, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_8_5 : Cl 8 40 50 8 5 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 8 5 i) _ _ c8_40_8_5_0).app
    (run_sound (fun i => Fa2 e8 50 8 5 i) _ _ c8_40_8_5_1)) (by decide +kernel)

private def c8_40_8_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 8 15) 2146 0 [(47, 3786, 450203, 3796, 450203), (55, 3463, 432052, 3473, 432052), (50, 3101, 411940, 3111, 413278), (61, 2786, 392123, 2796, 392123), (54, 2422, 369721, 2432, 370958), (53, 2117, 347844, 2127, 349105), (54, 1836, 326443, 1845, 326443), (45, 1567, 305338, 1576, 305338), (45, 1358, 284485, 1367, 285975), (53, 1162, 260883, 1171, 262144), (37, 952, 238478, 960, 240298), (47, 817, 216553, 825, 216553), (48, 662, 189636, 670, 191030), (48, 523, 160354, 531, 163142), (42, 405, 134268, 412, 135867), (49, 319, 110592, 325, 110592), (50, 237, 85598, 242, 85598), (53, 172, 63015, 177, 64275), (64, 121, 43690, 126, 44730), (64, 80, 29127, 83, 29127), (94, 52, 16912, 55, 16912), (126, 28, 7864, 31, 8388), (284, 12, 2547, 15, 2547), (623, 2, 421, 4, 316)] = true := by
  decide +kernel

private theorem C8_40_8_15 : Cl 8 40 50 8 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 15 i) _ _ c8_40_8_15_0) (by decide +kernel)

private def c8_40_8_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 8 25) 1930 0 [(56, 3754, 448027, 3765, 449219), (56, 3371, 427771, 3382, 428962), (60, 3005, 405434, 3016, 406545), (56, 2634, 384875, 2644, 384875), (50, 2306, 363791, 2316, 363791), (56, 2028, 341978, 2038, 341978), (43, 1736, 321438, 1746, 322998), (54, 1525, 300476, 1535, 301712), (53, 1278, 276007, 1287, 276007), (48, 1055, 249594, 1064, 250988), (50, 872, 224694, 881, 226032), (44, 701, 198132, 709, 199656), (39, 568, 174187, 576, 175912), (40, 465, 151236, 472, 152917), (49, 372, 125610, 379, 126976), (42, 279, 100701, 285, 102300), (43, 215, 79579, 220, 81139), (57, 162, 59684, 167, 59684), (70, 111, 39891, 115, 39891), (72, 70, 24922, 73, 24922), (113, 42, 12873, 46, 13458), (198, 20, 4990, 23, 4990), (581, 5, 790, 8, 790)] = true := by
  decide +kernel

private def c8_40_8_25_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 8 25) 2127 1930 [(197, 0, 334, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_8_25 : Cl 8 40 50 8 25 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 8 25 i) _ _ c8_40_8_25_0).app
    (run_sound (fun i => Fa2 e8 50 8 25 i) _ _ c8_40_8_25_1)) (by decide +kernel)

private def c8_40_8_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 8 35) 2155 0 [(61, 3797, 447829, 3807, 447829), (55, 3381, 425984, 3391, 427197), (57, 3023, 406089, 3033, 406089), (52, 2670, 385505, 2680, 386790), (56, 2364, 364618, 2374, 365810), (59, 2052, 341239, 2062, 342369), (57, 1745, 318317, 1754, 318317), (54, 1469, 294293, 1478, 294293), (47, 1227, 269267, 1236, 270692), (40, 1035, 248700, 1043, 250381), (48, 883, 225890, 891, 225890), (39, 719, 201781, 726, 203506), (39, 599, 179361, 606, 181086), (36, 493, 159158, 499, 159158), (40, 406, 136113, 412, 136113), (48, 323, 111550, 329, 112945), (43, 241, 87381, 247, 88941), (44, 184, 68584, 189, 70108), (62, 138, 49420, 143, 50494), (79, 91, 31087, 95, 31087), (104, 54, 17179, 57, 17179), (165, 27, 7192, 30, 7192), (383, 9, 1715, 12, 1715), (487, 1, 269, 2, 134)] = true := by
  decide +kernel

private theorem C8_40_8_35 : Cl 8 40 50 8 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 35 i) _ _ c8_40_8_35_0) (by decide +kernel)

private def c8_40_8_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 8 45) 2136 0 [(50, 3767, 449389, 3777, 449389), (58, 3424, 430008, 3434, 430008), (50, 3044, 409265, 3054, 410603), (58, 2731, 389766, 2741, 389766), (49, 2387, 368640, 2397, 370005), (43, 2112, 351085, 2121, 351085), (47, 1881, 331954, 1891, 333378), (44, 1643, 312439, 1653, 313963), (43, 1434, 293351, 1443, 294912), (51, 1241, 271319, 1250, 271319), (42, 1030, 247758, 1039, 249356), (40, 872, 226855, 880, 228535), (46, 733, 203889, 741, 203889), (48, 591, 177086, 598, 175692), (40, 463, 151236, 469, 151236), (39, 371, 127622, 377, 127622), (42, 295, 105496, 301, 107095), (46, 228, 83012, 233, 84468), (48, 169, 62747, 174, 64141), (59, 123, 45197, 128, 46327), (65, 83, 29696, 87, 30720), (93, 53, 17096, 57, 17808), (138, 29, 8132, 32, 8610), (333, 11, 2171, 14, 2171), (564, 1, 349, 3, 232)] = true := by
  decide +kernel

private theorem C8_40_8_45 : Cl 8 40 50 8 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 8 45 i) _ _ c8_40_8_45_0) (by decide +kernel)

private def c8_40_9_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 9 5) 2110 0 [(59, 3787, 448582, 3797, 448582), (52, 3384, 427911, 3394, 427911), (62, 3044, 407182, 3054, 407182), (59, 2659, 384176, 2669, 384176), (44, 2314, 364258, 2324, 365782), (47, 2070, 346201, 2079, 346201), (51, 1822, 326369, 1831, 326369), (53, 1568, 303734, 1577, 303734), (43, 1323, 280868, 1332, 282428), (49, 1138, 259413, 1147, 260778), (42, 945, 236568, 953, 236568), (50, 793, 211320, 801, 211320), (48, 632, 184058, 640, 185452), (44, 498, 156981, 505, 158505), (50, 392, 129734, 399, 131072), (44, 294, 103638, 300, 105162), (53, 224, 80659, 229, 80659), (50, 159, 58848, 164, 60186), (55, 115, 42477, 119, 43690), (65, 80, 28672, 83, 28672), (98, 51, 16215, 55, 16890), (132, 27, 7504, 30, 8004), (322, 11, 2245, 14, 2245), (538, 1, 366, 3, 244)] = true := by
  decide +kernel

private theorem C8_40_9_5 : Cl 8 40 50 9 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 5 i) _ _ c8_40_9_5_0) (by decide +kernel)

private def c8_40_9_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 9 15) 2119 0 [(60, 3800, 448754, 3810, 448754), (56, 3390, 426579, 3400, 427771), (46, 3026, 407779, 3035, 407779), (48, 2739, 390427, 2749, 391821), (47, 2454, 373270, 2463, 373270), (47, 2187, 354749, 2196, 354749), (44, 1933, 335300, 1942, 336824), (55, 1707, 315543, 1716, 315543), (52, 1443, 291699, 1452, 291699), (50, 1212, 267493, 1221, 268831), (42, 1009, 244561, 1017, 246159), (49, 852, 221184, 860, 221184), (44, 688, 195083, 695, 195083), (45, 557, 169797, 564, 169797), (45, 441, 142987, 448, 144477), (49, 343, 117418, 349, 117418), (50, 256, 90947, 261, 90947), (40, 187, 70577, 192, 72257), (60, 144, 52206, 149, 53317), (70, 96, 33242, 101, 35142), (97, 60, 19114, 64, 19797), (130, 32, 9144, 35, 9144), (254, 13, 2849, 16, 2849), (639, 2, 410, 5, 410)] = true := by
  decide +kernel

private theorem C8_40_9_15 : Cl 8 40 50 9 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 15 i) _ _ c8_40_9_15_0) (by decide +kernel)

private def c8_40_9_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 9 25) 2128 0 [(51, 3813, 449576, 3822, 449576), (45, 3464, 433431, 3473, 433431), (57, 3166, 413110, 3176, 414281), (55, 2806, 392002, 2816, 393216), (47, 2477, 373270, 2487, 374694), (48, 2210, 355567, 2219, 355567), (49, 1950, 335872, 1959, 335872), (53, 1699, 315076, 1708, 315076), (44, 1445, 292625, 1454, 294149), (47, 1248, 270692, 1257, 272116), (52, 1054, 248008, 1062, 248008), (38, 859, 224947, 866, 224947), (46, 728, 200977, 736, 202433), (40, 588, 176443, 595, 178123), (46, 480, 151460, 487, 152917), (46, 374, 126702, 380, 126702), (50, 286, 100310, 292, 101647), (56, 210, 75068, 215, 75068), (61, 146, 52428, 151, 53521), (80, 98, 34012, 102, 34012), (90, 57, 18408, 61, 19145), (129, 32, 9216, 35, 9216), (225, 14, 3218, 17, 3510), (673, 3, 487, 5, 390)] = true := by
  decide +kernel

private theorem C8_40_9_25 : Cl 8 40 50 9 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 25 i) _ _ c8_40_9_25_0) (by decide +kernel)

private def c8_40_9_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 9 35) 2091 0 [(59, 3753, 448582, 3763, 447452), (62, 3350, 426521, 3360, 425446), (50, 2948, 405253, 2958, 405253), (61, 2638, 383385, 2649, 384477), (49, 2282, 361813, 2292, 363178), (53, 2011, 341543, 2021, 341543), (43, 1735, 321438, 1745, 322998), (52, 1524, 300694, 1534, 301979), (45, 1285, 277038, 1295, 278528), (51, 1095, 255590, 1104, 255590), (50, 897, 228707, 906, 230044), (53, 723, 200388, 731, 200388), (48, 562, 171509, 569, 170114), (48, 437, 142227, 444, 143621), (50, 333, 115022, 339, 115022), (52, 246, 88666, 252, 89951), (58, 176, 64386, 181, 64386), (67, 120, 43690, 124, 42697), (76, 76, 26214, 80, 27088), (111, 45, 13702, 49, 14298), (158, 22, 5843, 25, 6261), (492, 7, 1201, 10, 1201), (303, 0, 217, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_9_35 : Cl 8 40 50 9 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 35 i) _ _ c8_40_9_35_0) (by decide +kernel)

private def c8_40_9_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 9 45) 2100 0 [(50, 3767, 449389, 3777, 449389), (58, 3424, 430008, 3434, 430008), (50, 3044, 409265, 3054, 410603), (58, 2731, 389766, 2741, 389766), (49, 2387, 368640, 2397, 370005), (43, 2112, 351085, 2121, 351085), (47, 1881, 331954, 1891, 333378), (45, 1643, 312785, 1653, 314274), (45, 1429, 291933, 1438, 293422), (52, 1228, 269854, 1237, 269854), (50, 1014, 243419, 1023, 244756), (40, 829, 220133, 837, 221814), (49, 694, 195242, 702, 196608), (40, 549, 169721, 556, 171401), (45, 445, 144477, 452, 145966), (47, 346, 119674, 352, 119674), (48, 261, 93423, 267, 94818), (51, 192, 69468, 198, 72089), (64, 138, 49932, 143, 50972), (80, 90, 31523, 94, 31523), (90, 52, 16936, 56, 17672), (137, 29, 8192, 32, 8192), (333, 11, 2171, 14, 2171), (529, 1, 372, 3, 248)] = true := by
  decide +kernel

private theorem C8_40_9_45 : Cl 8 40 50 9 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 9 45 i) _ _ c8_40_9_45_0) (by decide +kernel)

private def c8_40_11_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 11 5) 2068 0 [(49, 3816, 450560, 3825, 450560), (52, 3479, 431766, 3489, 433051), (50, 3137, 413278, 3146, 413278), (62, 2821, 392141, 2831, 393216), (51, 2450, 370933, 2460, 372244), (52, 2162, 350810, 2171, 350810), (48, 1884, 330468, 1893, 331863), (60, 1641, 307685, 1650, 307685), (49, 1360, 282624, 1369, 283989), (53, 1148, 258363, 1157, 259623), (41, 940, 234291, 948, 235929), (44, 793, 211848, 801, 213373), (41, 651, 188416, 658, 188416), (42, 533, 164639, 540, 166237), (39, 428, 139695, 434, 141419), (39, 345, 120724, 350, 120724), (50, 273, 96297, 279, 97635), (54, 200, 71718, 205, 72955), (54, 141, 51934, 146, 53170), (64, 99, 35368, 103, 36408), (97, 64, 20480, 68, 21162), (126, 34, 9961, 37, 9961), (226, 15, 3495, 18, 3495), (625, 3, 525, 5, 420)] = true := by
  decide +kernel

private theorem C8_40_11_5 : Cl 8 40 50 11 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 5 i) _ _ c8_40_11_5_0) (by decide +kernel)

private def c8_40_11_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 11 15) 2059 0 [(60, 3800, 448754, 3810, 448754), (63, 3390, 425984, 3400, 425984), (47, 2982, 406038, 2991, 406038), (50, 2690, 386528, 2700, 387866), (54, 2395, 367248, 2405, 368485), (55, 2092, 344670, 2102, 345884), (46, 1803, 324767, 1812, 324767), (54, 1575, 304185, 1584, 304185), (44, 1326, 281957, 1334, 281957), (50, 1136, 258131, 1145, 259469), (44, 940, 234710, 948, 236234), (49, 782, 208896, 790, 210261), (43, 626, 184124, 633, 184124), (41, 506, 158924, 513, 160563), (39, 407, 136245, 413, 137970), (50, 325, 111009, 331, 112347), (44, 241, 86873, 246, 88397), (50, 182, 66873, 187, 68210), (64, 131, 46811, 136, 47851), (70, 85, 29443, 89, 30393), (94, 53, 16912, 57, 17617), (138, 29, 8132, 32, 8610), (333, 11, 2171, 14, 2171), (477, 1, 413, 3, 275)] = true := by
  decide +kernel

private theorem C8_40_11_15 : Cl 8 40 50 11 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 15 i) _ _ c8_40_11_15_0) (by decide +kernel)

private def c8_40_11_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 11 25) 2050 0 [(55, 3784, 449042, 3794, 449042), (52, 3408, 429196, 3418, 429196), (60, 3067, 408766, 3077, 408766), (60, 2693, 386551, 2703, 386551), (46, 2340, 365545, 2350, 367001), (54, 2083, 344991, 2093, 346227), (47, 1799, 324830, 1808, 324830), (47, 1566, 304884, 1575, 304884), (44, 1348, 283481, 1357, 285005), (52, 1157, 260858, 1166, 262144), (39, 951, 237999, 959, 239723), (48, 809, 214734, 817, 214734), (38, 653, 191294, 660, 191294), (50, 542, 165846, 549, 165846), (48, 416, 136649, 423, 138043), (46, 316, 109226, 323, 112139), (43, 239, 87381, 245, 88941), (42, 183, 68732, 187, 68732), (55, 138, 50972, 143, 52186), (66, 95, 33272, 100, 35288), (82, 62, 21036, 65, 21036), (110, 36, 10822, 39, 11423), (229, 17, 4024, 20, 4024), (637, 3, 618, 6, 515)] = true := by
  decide +kernel

private theorem C8_40_11_25 : Cl 8 40 50 11 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 25 i) _ _ c8_40_11_25_0) (by decide +kernel)

private def c8_40_11_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 11 35) 2041 0 [(51, 3768, 449576, 3778, 449576), (47, 3419, 431682, 3429, 431682), (60, 3109, 412099, 3119, 412099), (58, 2732, 389766, 2742, 389766), (49, 2388, 368640, 2398, 370005), (43, 2113, 351085, 2122, 351085), (49, 1882, 331776, 1892, 333141), (53, 1634, 310035, 1644, 311296), (48, 1384, 287242, 1393, 287242), (44, 1174, 265192, 1182, 265192), (50, 995, 240744, 1004, 242081), (40, 812, 216772, 820, 218453), (41, 679, 194969, 687, 196608), (37, 558, 172942, 565, 174762), (41, 460, 149094, 467, 150732), (40, 367, 126030, 373, 127711), (48, 290, 103184, 296, 103184), (56, 215, 77451, 220, 77451), (64, 149, 53052, 154, 54093), (66, 97, 34280, 102, 36296), (96, 62, 20005, 66, 20695), (117, 33, 9604, 36, 10169), (189, 15, 3834, 18, 3834), (517, 4, 635, 7, 762), (137, 0, 481, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_11_35 : Cl 8 40 50 11 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 11 35 i) _ _ c8_40_11_35_0) (by decide +kernel)

private def c8_40_11_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 11 45) 2023 0 [(56, 3751, 448027, 3762, 449219), (55, 3368, 427197, 3379, 428411), (51, 3009, 407633, 3020, 408944), (58, 2692, 388616, 2702, 387467), (47, 2349, 367571, 2359, 367571), (46, 2086, 348068, 2096, 349525), (48, 1841, 329074, 1851, 330468), (46, 1600, 308747, 1610, 310203), (43, 1384, 288670, 1393, 290230), (51, 1194, 267386, 1203, 267386), (44, 987, 242330, 996, 243854), (41, 824, 219545, 833, 221184), (46, 687, 195151, 695, 196608), (38, 551, 171810, 558, 171810), (42, 451, 147056, 458, 148654), (49, 356, 120149, 363, 121514), (48, 266, 94818, 272, 96212), (47, 197, 72659, 202, 74084), (51, 144, 53739, 149, 55050), (62, 103, 37602, 107, 37602), (75, 67, 23026, 71, 23911), (112, 40, 12398, 44, 12989), (213, 19, 4636, 22, 4636), (654, 4, 602, 7, 602)] = true := by
  decide +kernel

private def c8_40_11_45_1 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 11 45) 2032 2023 [(9, 0, 8192, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_11_45 : Cl 8 40 50 11 45 :=
  Cl_d e8 (by decide +kernel)
    ((run_sound (fun i => Fa2 e8 50 11 45 i) _ _ c8_40_11_45_0).app
    (run_sound (fun i => Fa2 e8 50 11 45 i) _ _ c8_40_11_45_1)) (by decide +kernel)

private def c8_40_12_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 12 5) 2007 0 [(60, 3757, 448754, 3767, 447644), (60, 3347, 426539, 3357, 425428), (55, 2957, 404138, 2968, 405352), (56, 2618, 383683, 2628, 383683), (52, 2291, 362375, 2301, 362375), (60, 2003, 339898, 2013, 339898), (52, 1692, 314829, 1702, 316114), (47, 1442, 293487, 1452, 294912), (40, 1232, 272226, 1241, 273906), (40, 1065, 253741, 1074, 255422), (50, 910, 230044, 919, 231382), (47, 735, 203731, 743, 203731), (47, 589, 176662, 597, 178086), (47, 463, 149593, 470, 149593), (42, 356, 123079, 363, 124678), (44, 277, 99066, 283, 100590), (44, 211, 77728, 216, 79252), (50, 158, 58848, 163, 60186), (53, 114, 42850, 118, 42850), (72, 79, 27691, 83, 28614), (113, 48, 14628, 52, 15213), (161, 23, 6144, 26, 6553), (488, 7, 1211, 10, 1211), (227, 0, 289, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_12_5 : Cl 8 40 50 12 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 5 i) _ _ c8_40_12_5_0) (by decide +kernel)

private def c8_40_12_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 12 15) 2025 0 [(60, 3785, 447644, 3795, 447644), (50, 3376, 427990, 3386, 427990), (61, 3049, 407415, 3059, 407415), (59, 2670, 385306, 2680, 385306), (50, 2324, 363791, 2334, 365129), (58, 2046, 341477, 2056, 342626), (51, 1744, 319815, 1753, 319815), (46, 1496, 298552, 1505, 298552), (44, 1287, 277384, 1295, 277384), (43, 1100, 255902, 1109, 257462), (42, 933, 234970, 941, 236568), (41, 783, 212992, 790, 212992), (47, 649, 186635, 657, 188059), (48, 515, 158959, 523, 161748), (55, 398, 129858, 405, 131072), (43, 290, 102985, 296, 104545), (45, 223, 81920, 228, 83409), (54, 166, 60589, 171, 61826), (56, 117, 42896, 121, 44087), (80, 80, 27375, 84, 28205), (115, 46, 13797, 50, 14371), (159, 22, 5806, 25, 6221), (483, 7, 1223, 10, 1223), (235, 0, 280, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_12_15 : Cl 8 40 50 12 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 15 i) _ _ c8_40_12_15_0) (by decide +kernel)

private def c8_40_12_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 12 25) 2042 0 [(52, 3812, 448471, 3822, 449756), (50, 3456, 430665, 3466, 432002), (51, 3128, 412876, 3137, 412876), (56, 2806, 392024, 2816, 393216), (49, 2471, 372736, 2481, 374101), (57, 2192, 351085, 2202, 352256), (47, 1886, 330529, 1896, 331954), (55, 1649, 309475, 1658, 309475), (43, 1391, 288670, 1399, 288670), (47, 1202, 266418, 1210, 266418), (44, 1011, 243854, 1019, 243854), (39, 848, 222477, 855, 222477), (49, 715, 197973, 723, 199338), (39, 568, 172463, 575, 174187), (40, 465, 149556, 472, 151236), (43, 374, 126390, 380, 127951), (50, 291, 101647, 297, 102985), (54, 214, 76664, 219, 76664), (60, 151, 54428, 156, 55538), (66, 101, 35288, 106, 37305), (87, 65, 21337, 69, 22099), (120, 37, 11014, 40, 11014), (174, 17, 4167, 20, 4545), (558, 5, 823, 8, 823), (112, 0, 590, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_12_25 : Cl 8 40 50 12 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 25 i) _ _ c8_40_12_25_0) (by decide +kernel)

private def c8_40_12_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 12 35) 2016 0 [(51, 3768, 449576, 3778, 449576), (47, 3419, 431682, 3429, 431682), (60, 3109, 412099, 3119, 412099), (58, 2732, 389766, 2742, 389766), (49, 2388, 368640, 2398, 370005), (43, 2113, 351085, 2122, 351085), (49, 1882, 331776, 1892, 333141), (51, 1634, 310640, 1644, 311951), (46, 1393, 288358, 1402, 289814), (50, 1190, 266156, 1199, 266156), (47, 988, 242198, 996, 240773), (48, 815, 216129, 823, 216129), (39, 657, 191434, 665, 193158), (37, 544, 169301, 551, 171121), (38, 449, 148784, 455, 148784), (38, 363, 125758, 369, 127529), (38, 291, 106274, 296, 106274), (48, 229, 83662, 235, 85057), (47, 168, 62686, 173, 64111), (58, 123, 44840, 128, 45990), (80, 83, 28205, 87, 29034), (114, 48, 14499, 52, 15079), (161, 23, 6144, 26, 6553), (491, 7, 1203, 10, 1203), (228, 0, 288, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_12_35 : Cl 8 40 50 12 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 35 i) _ _ c8_40_12_35_0) (by decide +kernel)

private def c8_40_12_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 12 45) 2033 0 [(63, 3795, 447124, 3805, 447124), (60, 3366, 425428, 3376, 425428), (50, 2978, 405253, 2987, 405253), (53, 2668, 384393, 2678, 385654), (52, 2357, 364945, 2367, 366230), (59, 2067, 342369, 2077, 343499), (53, 1759, 320118, 1768, 320118), (45, 1501, 297890, 1510, 299380), (42, 1297, 279726, 1305, 279726), (45, 1118, 257675, 1126, 257675), (50, 941, 234057, 949, 234057), (49, 763, 206165, 771, 207530), (40, 610, 181484, 617, 183164), (44, 499, 156981, 506, 158505), (50, 393, 129734, 400, 131072), (39, 296, 106927, 301, 106927), (44, 233, 85349, 238, 86873), (55, 175, 63108, 180, 64322), (64, 122, 43690, 127, 44730), (72, 80, 27691, 84, 28614), (110, 49, 15031, 53, 15632), (154, 24, 6425, 27, 6853), (453, 8, 1449, 11, 1449), (287, 0, 229, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_12_45 : Cl 8 40 50 12 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 12 45 i) _ _ c8_40_12_45_0) (by decide +kernel)

private def c8_40_13_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 13 5) 2011 0 [(59, 3801, 448582, 3811, 448582), (52, 3398, 427911, 3408, 429196), (56, 3058, 407514, 3068, 408706), (53, 2709, 386914, 2719, 388174), (54, 2396, 367248, 2406, 368485), (54, 2093, 344991, 2103, 346227), (48, 1809, 324891, 1818, 324891), (51, 1571, 304087, 1580, 304087), (46, 1335, 281076, 1344, 282532), (47, 1137, 259294, 1146, 260719), (44, 952, 236234, 960, 237758), (42, 794, 214190, 801, 214190), (49, 656, 187050, 664, 188416), (42, 517, 161442, 524, 163040), (38, 414, 138156, 420, 139928), (50, 333, 113684, 339, 113684), (49, 247, 88746, 252, 88746), (61, 181, 64443, 186, 65536), (64, 121, 43690, 126, 44730), (65, 80, 28672, 83, 28672), (98, 51, 16215, 55, 16890), (131, 27, 7561, 30, 8065), (317, 11, 2281, 14, 2281), (441, 2, 446, 3, 297)] = true := by
  decide +kernel

private theorem C8_40_13_5 : Cl 8 40 50 13 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 5 i) _ _ c8_40_13_5_0) (by decide +kernel)

private def c8_40_13_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 13 15) 1993 0 [(47, 3771, 450203, 3781, 450203), (47, 3448, 433107, 3458, 433107), (49, 3137, 415061, 3148, 416426), (56, 2827, 395599, 2837, 395599), (55, 2489, 375011, 2499, 375011), (55, 2175, 353166, 2185, 353166), (49, 1879, 331776, 1889, 333141), (52, 1631, 309689, 1641, 310974), (44, 1386, 288053, 1395, 289577), (48, 1192, 266327, 1201, 267721), (52, 997, 241583, 1006, 242868), (47, 806, 215129, 814, 215129), (48, 652, 188241, 660, 189636), (39, 515, 162115, 522, 163840), (45, 418, 138519, 425, 140008), (41, 323, 113049, 330, 116326), (53, 252, 89481, 258, 90742), (61, 180, 64443, 185, 65536), (53, 121, 45371, 125, 45371), (67, 84, 29789, 88, 30782), (109, 53, 16384, 57, 16990), (147, 26, 7182, 29, 7630), (385, 9, 1706, 12, 1706), (344, 1, 382, 2, 191)] = true := by
  decide +kernel

private theorem C8_40_13_15 : Cl 8 40 50 13 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 15 i) _ _ c8_40_13_15_0) (by decide +kernel)

private def c8_40_13_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 13 25) 2019 0 [(52, 3813, 449756, 3822, 449756), (50, 3456, 430665, 3466, 432002), (57, 3127, 410770, 3137, 411940), (60, 2769, 388772, 2779, 389883), (47, 2413, 368996, 2423, 370420), (46, 2149, 350981, 2158, 352438), (53, 1902, 331460, 1911, 331460), (48, 1635, 309553, 1644, 310947), (43, 1409, 290230, 1417, 290230), (49, 1218, 267605, 1227, 268970), (41, 1019, 245760, 1027, 247398), (39, 866, 225926, 873, 225926), (48, 731, 200791, 739, 202185), (39, 585, 175912, 592, 177637), (39, 480, 153492, 487, 155216), (46, 388, 128159, 395, 131072), (45, 298, 104261, 304, 105751), (43, 227, 82700, 232, 84260), (57, 172, 62025, 177, 63195), (55, 119, 43690, 123, 44904), (65, 83, 29696, 86, 29696), (108, 53, 16537, 57, 17149), (171, 26, 6939, 29, 6939), (401, 8, 1474, 11, 1474), (317, 1, 414, 2, 207)] = true := by
  decide +kernel

private theorem C8_40_13_25 : Cl 8 40 50 13 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 25 i) _ _ c8_40_13_25_0) (by decide +kernel)

private def c8_40_13_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 13 35) 2002 0 [(50, 3783, 449389, 3793, 450727), (55, 3440, 430838, 3450, 430838), (50, 3079, 410603, 3089, 411940), (61, 2765, 391031, 2775, 391031), (43, 2403, 371370, 2412, 371370), (43, 2160, 354206, 2169, 354206), (51, 1927, 334233, 1937, 335544), (56, 1667, 312189, 1676, 312189), (52, 1401, 287844, 1410, 287844), (50, 1173, 263481, 1182, 264818), (44, 972, 239282, 981, 240806), (42, 812, 215789, 820, 217387), (46, 673, 192238, 681, 193695), (39, 539, 167289, 546, 169013), (48, 439, 142227, 446, 143621), (52, 335, 114366, 341, 114366), (51, 245, 87818, 250, 87818), (55, 177, 64322, 182, 65536), (55, 124, 46117, 128, 46117), (72, 85, 29537, 89, 30460), (116, 52, 15956, 56, 16526), (180, 24, 6224, 27, 6224), (465, 7, 1271, 10, 1271), (226, 0, 291, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_13_35 : Cl 8 40 50 13 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 35 i) _ _ c8_40_13_35_0) (by decide +kernel)

private def c8_40_13_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 13 45) 1984 0 [(56, 3751, 448027, 3762, 449219), (54, 3368, 427838, 3379, 429075), (54, 3016, 408054, 3026, 408054), (47, 2680, 388941, 2690, 388941), (55, 2401, 370157, 2411, 370157), (54, 2091, 347464, 2101, 347464), (48, 1805, 326285, 1815, 327680), (52, 1566, 304549, 1576, 305834), (44, 1325, 281957, 1334, 283481), (49, 1135, 260778, 1144, 260778), (50, 941, 235394, 949, 234057), (48, 762, 207763, 770, 207763), (46, 610, 180588, 618, 182044), (41, 484, 155648, 491, 157286), (48, 386, 129677, 393, 131072), (43, 292, 104545, 298, 106105), (44, 223, 82301, 229, 83825), (49, 168, 62805, 173, 64170), (64, 121, 43690, 126, 44730), (72, 79, 27691, 83, 28614), (94, 48, 15503, 52, 16207), (126, 26, 7340, 29, 7864), (308, 11, 2348, 14, 2348), (438, 2, 449, 3, 299)] = true := by
  decide +kernel

private theorem C8_40_13_45 : Cl 8 40 50 13 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 13 45 i) _ _ c8_40_13_45_0) (by decide +kernel)

private def c8_40_14_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 14 5) 1964 0 [(60, 3757, 448754, 3767, 447644), (60, 3347, 426539, 3357, 425428), (55, 2957, 404138, 2968, 405352), (56, 2618, 383683, 2628, 383683), (52, 2291, 362375, 2301, 362375), (59, 2003, 340109, 2013, 340109), (48, 1697, 316524, 1707, 317919), (54, 1465, 294293, 1475, 295530), (50, 1223, 270168, 1232, 270168), (50, 1017, 244756, 1026, 246094), (39, 831, 220752, 839, 222477), (52, 699, 196608, 707, 196608), (43, 544, 168521, 551, 168521), (39, 434, 143144, 441, 146593), (48, 348, 119916, 354, 119916), (40, 261, 95783, 267, 97463), (44, 203, 74680, 208, 76204), (60, 152, 55538, 157, 56649), (57, 102, 37449, 106, 38619), (68, 70, 25431, 73, 25431), (103, 43, 13492, 47, 14135), (158, 22, 5843, 25, 6261), (468, 7, 1263, 10, 1263), (201, 0, 327, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_14_5 : Cl 8 40 50 14 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 5 i) _ _ c8_40_14_5_0) (by decide +kernel)

private def c8_40_14_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 14 15) 1972 0 [(47, 3771, 450203, 3781, 450203), (47, 3448, 433107, 3458, 433107), (49, 3137, 415061, 3148, 416426), (53, 2827, 396996, 2837, 396996), (49, 2507, 376832, 2517, 378197), (58, 2225, 356423, 2235, 356423), (45, 1911, 335127, 1920, 335127), (47, 1680, 314857, 1690, 316282), (45, 1455, 294912, 1464, 296401), (52, 1252, 272424, 1261, 272424), (46, 1036, 247580, 1045, 249036), (42, 863, 225379, 871, 225379), (42, 719, 201403, 726, 201403), (42, 589, 177426, 597, 179025), (44, 476, 152409, 483, 153933), (45, 374, 126603, 380, 126603), (48, 287, 101789, 293, 103184), (50, 213, 77573, 218, 77573), (47, 154, 58412, 159, 59837), (58, 113, 41391, 117, 42540), (72, 76, 26768, 80, 27691), (121, 46, 13653, 50, 14199), (156, 21, 5496, 24, 5919), (459, 7, 1287, 10, 1287), (208, 0, 316, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_14_15 : Cl 8 40 50 14 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 15 i) _ _ c8_40_14_15_0) (by decide +kernel)

private def c8_40_14_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 14 25) 1981 0 [(55, 3784, 449042, 3794, 449042), (54, 3408, 429075, 3418, 429075), (60, 3054, 407656, 3064, 407656), (58, 2681, 386317, 2691, 386317), (48, 2340, 365328, 2350, 366722), (47, 2073, 346201, 2082, 346201), (50, 1824, 326342, 1834, 327680), (46, 1575, 305834, 1585, 307291), (53, 1361, 283569, 1370, 283569), (46, 1132, 259231, 1141, 260687), (39, 951, 237999, 959, 239723), (48, 809, 214734, 817, 214734), (38, 653, 191294, 660, 191294), (47, 542, 166689, 549, 166689), (38, 424, 141699, 430, 141699), (40, 342, 119309, 348, 120989), (43, 269, 96743, 275, 98304), (47, 206, 75508, 211, 76933), (63, 151, 53908, 156, 54965), (57, 100, 36278, 104, 37449), (84, 68, 22898, 72, 23687), (105, 39, 11972, 42, 12603), (213, 19, 4636, 22, 4636), (598, 4, 658, 7, 658), (4, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_14_25 : Cl 8 40 50 14 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 25 i) _ _ c8_40_14_25_0) (by decide +kernel)

private def c8_40_14_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 14 35) 1989 0 [(59, 3797, 448582, 3807, 448582), (58, 3394, 427708, 3404, 427708), (56, 3016, 405131, 3026, 406323), (56, 2669, 383683, 2679, 384875), (45, 2341, 364916, 2351, 366405), (53, 2090, 345324, 2100, 346584), (49, 1811, 324949, 1820, 324949), (53, 1568, 303734, 1577, 303734), (45, 1324, 281506, 1332, 281506), (47, 1130, 257869, 1139, 259294), (41, 946, 235929, 954, 237568), (38, 799, 216091, 806, 216091), (48, 673, 191030, 681, 192424), (45, 534, 163840, 541, 165329), (36, 421, 140434, 428, 142306), (47, 344, 118249, 350, 118249), (52, 260, 92521, 265, 92521), (50, 187, 68210, 192, 69548), (54, 135, 49461, 140, 50697), (82, 94, 32363, 98, 32363), (101, 54, 17039, 58, 17694), (127, 28, 7801, 31, 8322), (300, 12, 2630, 15, 2630), (447, 2, 440, 3, 293)] = true := by
  decide +kernel

private theorem C8_40_14_35 : Cl 8 40 50 14 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 35 i) _ _ c8_40_14_35_0) (by decide +kernel)

private def c8_40_14_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 14 45) 1997 0 [(47, 3810, 450203, 3819, 450203), (47, 3487, 433107, 3497, 434532), (51, 3177, 415498, 3186, 415498), (52, 2853, 395786, 2863, 397071), (54, 2539, 375904, 2549, 377141), (50, 2229, 355766, 2239, 357104), (50, 1958, 335704, 1967, 337042), (46, 1702, 316029, 1711, 317485), (46, 1480, 295640, 1489, 297096), (54, 1272, 272036, 1281, 273272), (52, 1048, 246723, 1056, 246723), (38, 853, 223176, 861, 224947), (45, 723, 199586, 731, 201076), (50, 586, 173871, 593, 173871), (48, 454, 145015, 461, 146410), (44, 348, 118879, 354, 120403), (52, 268, 93806, 274, 95091), (48, 194, 71113, 199, 72507), (64, 142, 50972, 147, 52012), (76, 93, 32331, 97, 32331), (99, 56, 18055, 59, 18055), (157, 29, 7981, 32, 7981), (361, 10, 2002, 13, 2002), (366, 1, 359, 2, 179)] = true := by
  decide +kernel

private theorem C8_40_14_45 : Cl 8 40 50 14 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 14 45 i) _ _ c8_40_14_45_0) (by decide +kernel)

private def c8_40_16_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 16 5) 1935 0 [(55, 3772, 449042, 3782, 449042), (47, 3396, 430258, 3406, 430258), (56, 3087, 411089, 3097, 411089), (56, 2736, 390832, 2746, 390832), (47, 2403, 370420, 2413, 371845), (43, 2138, 352646, 2147, 352646), (43, 1907, 335481, 1916, 335481), (49, 1686, 315392, 1696, 316757), (47, 1450, 293487, 1460, 294912), (48, 1240, 271904, 1249, 273299), (48, 1041, 248200, 1050, 249594), (41, 860, 224460, 868, 226099), (43, 719, 201289, 727, 202849), (41, 587, 176947, 595, 178585), (40, 476, 152917, 483, 154597), (47, 382, 128222, 389, 129647), (44, 291, 103638, 297, 105162), (45, 222, 81920, 227, 83409), (53, 165, 60494, 170, 61755), (55, 117, 43690, 121, 43690), (80, 80, 27375, 84, 28205), (120, 46, 13768, 50, 14318), (192, 21, 5489, 24, 5489), (553, 5, 831, 8, 831), (42, 0, 1598, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_16_5 : Cl 8 40 50 16 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 5 i) _ _ c8_40_16_5_0) (by decide +kernel)

private def c8_40_16_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 16 15) 1926 0 [(56, 3755, 448027, 3766, 449219), (47, 3373, 430258, 3383, 430258), (55, 3064, 410206, 3075, 411420), (47, 2719, 390366, 2730, 391791), (56, 2439, 371767, 2449, 371767), (46, 2122, 350981, 2132, 352438), (46, 1875, 332049, 1885, 333505), (48, 1642, 312341, 1652, 313736), (47, 1413, 290637, 1423, 292062), (52, 1205, 268569, 1214, 268569), (48, 993, 242622, 1002, 244017), (41, 816, 217907, 824, 219545), (46, 679, 193695, 687, 195151), (40, 544, 169721, 551, 169721), (40, 441, 146195, 447, 146195), (44, 351, 120403, 358, 121927), (48, 270, 96212, 276, 97606), (50, 200, 73560, 205, 74898), (64, 143, 50972, 148, 52012), (62, 94, 34379, 98, 35453), (96, 61, 20005, 65, 20695), (125, 32, 9513, 35, 9513), (218, 14, 3322, 17, 3624), (504, 3, 651, 5, 521)] = true := by
  decide +kernel

private theorem C8_40_16_15 : Cl 8 40 50 16 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 15 i) _ _ c8_40_16_15_0) (by decide +kernel)

private def c8_40_16_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 16 25) 1960 0 [(56, 3812, 448027, 3822, 449219), (48, 3429, 429469, 3439, 430864), (49, 3115, 412330, 3124, 412330), (57, 2806, 392045, 2816, 393216), (56, 2465, 370576, 2475, 371767), (46, 2149, 350981, 2158, 352438), (54, 1902, 331389, 1911, 331389), (47, 1630, 309158, 1639, 310583), (42, 1408, 289317, 1417, 290915), (52, 1222, 267284, 1231, 268569), (39, 1011, 244897, 1019, 246622), (39, 866, 225926, 873, 225926), (48, 731, 200791, 739, 202185), (49, 584, 173397, 591, 173397), (46, 455, 145635, 462, 147091), (44, 353, 120403, 359, 121927), (49, 272, 95573, 278, 96938), (45, 201, 72983, 206, 74472), (59, 150, 54236, 155, 55366), (62, 102, 36528, 106, 37602), (72, 68, 23999, 71, 23999), (101, 41, 13107, 45, 13762), (202, 21, 5216, 24, 5216), (549, 5, 837, 8, 837), (49, 0, 1365, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_16_25 : Cl 8 40 50 16 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 25 i) _ _ c8_40_16_25_0) (by decide +kernel)

private def c8_40_16_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 16 35) 1952 0 [(59, 3797, 448582, 3807, 448582), (50, 3394, 427990, 3404, 429327), (46, 3068, 410692, 3077, 410692), (52, 2779, 391930, 2789, 393216), (45, 2468, 373853, 2478, 375342), (47, 2212, 356173, 2221, 356173), (47, 1957, 337652, 1966, 337652), (46, 1715, 317485, 1724, 317485), (59, 1492, 294912, 1501, 294912), (52, 1227, 268569, 1236, 269854), (41, 1015, 245760, 1023, 247398), (49, 861, 222549, 869, 222549), (47, 695, 195183, 703, 196608), (39, 556, 170738, 563, 172463), (46, 454, 145635, 461, 147091), (46, 352, 120877, 358, 120877), (52, 268, 95091, 273, 93806), (61, 193, 68812, 198, 68812), (62, 130, 47271, 134, 47271), (68, 86, 30322, 90, 31300), (106, 54, 16852, 58, 17476), (140, 27, 7543, 30, 8015), (366, 10, 1975, 13, 1975), (326, 1, 403, 2, 201)] = true := by
  decide +kernel

private theorem C8_40_16_35 : Cl 8 40 50 16 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 35 i) _ _ c8_40_16_35_0) (by decide +kernel)

private def c8_40_16_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 16 45) 1943 0 [(61, 3781, 447829, 3791, 447829), (53, 3365, 425984, 3375, 427244), (58, 3020, 407013, 3030, 407013), (60, 2660, 384329, 2670, 384329), (45, 2309, 363426, 2319, 364916), (56, 2059, 343170, 2069, 344361), (54, 1766, 321497, 1775, 320260), (52, 1502, 298124, 1511, 298124), (43, 1267, 276187, 1275, 276187), (52, 1085, 251863, 1094, 253148), (44, 886, 227089, 894, 228613), (46, 733, 202433, 741, 203889), (38, 592, 178895, 599, 180666), (41, 488, 155648, 495, 157286), (49, 390, 129706, 397, 131072), (37, 295, 107406, 300, 107406), (42, 234, 86315, 240, 87914), (59, 179, 64406, 184, 65536), (64, 121, 43690, 126, 44730), (72, 79, 27691, 83, 28614), (114, 48, 14499, 52, 15079), (148, 23, 6241, 26, 6687), (430, 8, 1527, 11, 1527), (225, 0, 292, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_16_45 : Cl 8 40 50 16 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 16 45 i) _ _ c8_40_16_45_0) (by decide +kernel)

private def c8_40_17_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 17 5) 1919 0 [(52, 3772, 449756, 3782, 449756), (52, 3416, 430481, 3426, 430481), (55, 3074, 410206, 3084, 410206), (46, 2730, 391759, 2740, 391759), (58, 2455, 372520, 2465, 372520), (44, 2127, 352065, 2136, 352065), (46, 1891, 333505, 1900, 333505), (56, 1656, 310998, 1666, 312189), (46, 1391, 288358, 1400, 288358), (45, 1189, 266612, 1197, 266612), (50, 1005, 242081, 1014, 243419), (39, 821, 219028, 829, 220752), (47, 690, 195183, 698, 196608), (37, 551, 171121, 558, 172942), (38, 454, 148784, 461, 150555), (41, 368, 126156, 374, 126156), (42, 289, 103898, 295, 105496), (46, 223, 81555, 228, 83012), (53, 165, 60494, 170, 61755), (55, 117, 43690, 121, 43690), (61, 81, 29491, 84, 29491), (102, 53, 16870, 57, 17519), (138, 27, 7653, 30, 8132), (361, 10, 2002, 13, 2002), (309, 1, 425, 2, 212)] = true := by
  decide +kernel

private theorem C8_40_17_5 : Cl 8 40 50 17 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 5 i) _ _ c8_40_17_5_0) (by decide +kernel)

private def c8_40_17_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 17 15) 1935 0 [(63, 3799, 447124, 3809, 447124), (51, 3370, 425984, 3380, 427294), (49, 3039, 409600, 3048, 409600), (53, 2733, 389435, 2742, 389435), (48, 2419, 370905, 2428, 370905), (47, 2148, 351899, 2157, 351899), (48, 1895, 331863, 1905, 333257), (57, 1652, 310125, 1661, 310125), (48, 1383, 285848, 1392, 287242), (55, 1173, 260930, 1182, 262144), (39, 955, 237999, 963, 239723), (41, 814, 217907, 821, 217907), (49, 677, 191146, 685, 192512), (41, 535, 165478, 542, 167116), (40, 432, 142834, 438, 142834), (44, 344, 117355, 351, 120403), (47, 265, 94029, 271, 95454), (54, 197, 70482, 203, 72955), (65, 139, 50176, 143, 49152), (72, 90, 31383, 94, 32306), (94, 55, 17617, 59, 18321), (130, 30, 8636, 33, 9144), (312, 12, 2528, 15, 2528), (388, 2, 508, 3, 338)] = true := by
  decide +kernel

private theorem C8_40_17_15 : Cl 8 40 50 17 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 15 i) _ _ c8_40_17_15_0) (by decide +kernel)

private def c8_40_17_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 17 25) 1910 0 [(59, 3754, 448582, 3764, 447452), (62, 3351, 426521, 3361, 425446), (49, 2949, 405504, 2959, 405504), (59, 2645, 384176, 2656, 385306), (48, 2300, 363933, 2310, 363933), (59, 2033, 342369, 2043, 342369), (47, 1725, 319131, 1735, 320556), (50, 1496, 298255, 1506, 299593), (45, 1269, 275549, 1278, 277038), (42, 1080, 255750, 1088, 255750), (50, 916, 231382, 925, 232719), (49, 740, 204800, 748, 204800), (48, 588, 177086, 595, 175692), (49, 459, 147456, 466, 147456), (40, 350, 122669, 356, 122669), (39, 276, 101753, 281, 101753), (42, 216, 79921, 221, 81520), (49, 164, 61440, 169, 62805), (58, 118, 43690, 123, 44840), (69, 80, 27949, 84, 28912), (103, 50, 16062, 53, 16062), (163, 25, 6877, 28, 6877), (374, 8, 1581, 11, 1581), (257, 1, 512, 2, 256)] = true := by
  decide +kernel

private theorem C8_40_17_25 : Cl 8 40 50 17 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 25 i) _ _ c8_40_17_25_0) (by decide +kernel)

private def c8_40_17_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 17 35) 1926 0 [(63, 3782, 447124, 3792, 447124), (56, 3353, 425388, 3363, 425388), (62, 2989, 403959, 2999, 403959), (51, 2607, 381419, 2617, 382730), (45, 2310, 363426, 2320, 364916), (56, 2060, 343170, 2070, 344361), (54, 1767, 321497, 1776, 320260), (54, 1503, 298003, 1512, 298003), (42, 1259, 274931, 1267, 274931), (52, 1082, 251863, 1091, 253148), (42, 883, 226978, 891, 228576), (37, 738, 205710, 745, 205710), (39, 621, 184535, 629, 186260), (40, 512, 161319, 519, 162999), (37, 413, 138353, 420, 140174), (50, 335, 115022, 341, 115022), (52, 248, 88666, 253, 88666), (57, 178, 64365, 183, 65536), (64, 122, 43690, 127, 44730), (70, 79, 27544, 83, 28493), (110, 49, 15031, 53, 15632), (142, 24, 6507, 27, 6971), (358, 9, 1835, 12, 1835), (293, 1, 448, 2, 224)] = true := by
  decide +kernel

private theorem C8_40_17_35 : Cl 8 40 50 17 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 35 i) _ _ c8_40_17_35_0) (by decide +kernel)

private def c8_40_17_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 17 45) 1943 0 [(52, 3809, 448471, 3819, 449756), (47, 3454, 431682, 3463, 431682), (47, 3145, 414586, 3154, 414586), (52, 2847, 395786, 2857, 397071), (56, 2533, 375342, 2543, 376534), (49, 2212, 354986, 2222, 356352), (51, 1947, 335544, 1956, 335544), (43, 1687, 315196, 1696, 316757), (46, 1480, 295640, 1489, 297096), (54, 1272, 272036, 1281, 273272), (50, 1048, 247431, 1056, 247431), (37, 861, 225735, 868, 225735), (37, 733, 203889, 741, 205710), (47, 618, 180936, 625, 180936), (46, 489, 154373, 495, 154373), (50, 381, 127059, 387, 127059), (48, 285, 100395, 291, 101789), (56, 212, 76260, 217, 76260), (64, 147, 52012, 152, 53052), (80, 96, 32353, 101, 34012), (102, 56, 17519, 60, 18168), (137, 29, 8192, 32, 8673), (322, 11, 2245, 14, 2245), (370, 2, 532, 3, 355)] = true := by
  decide +kernel

private theorem C8_40_17_45 : Cl 8 40 50 17 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 17 45 i) _ _ c8_40_17_45_0) (by decide +kernel)

private def c8_40_18_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 18 5) 1911 0 [(47, 3787, 450203, 3797, 450203), (55, 3464, 432052, 3474, 432052), (49, 3102, 412330, 3112, 413696), (63, 2793, 392158, 2803, 392158), (45, 2418, 372363, 2427, 372363), (46, 2163, 353894, 2172, 353894), (54, 1914, 332626, 1924, 333862), (46, 1641, 311660, 1650, 313116), (52, 1422, 290414, 1431, 290414), (44, 1192, 266716, 1201, 268240), (46, 1013, 244667, 1022, 246124), (42, 842, 220584, 850, 222183), (52, 700, 195322, 708, 196608), (39, 546, 169013, 553, 170738), (38, 446, 147013, 452, 147013), (41, 361, 124518, 367, 126156), (48, 283, 100395, 289, 101789), (54, 210, 76664, 215, 76664), (60, 148, 54428, 152, 53317), (76, 99, 34952, 103, 34952), (93, 59, 19233, 63, 19945), (128, 32, 9288, 35, 9804), (279, 13, 2828, 16, 2828), (414, 2, 634, 4, 476)] = true := by
  decide +kernel

private theorem C8_40_18_5 : Cl 8 40 50 18 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 5 i) _ _ c8_40_18_5_0) (by decide +kernel)

private def c8_40_18_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 18 15) 1894 0 [(60, 3755, 447644, 3766, 448754), (52, 3345, 426626, 3356, 427911), (56, 3006, 406323, 3017, 407514), (54, 2659, 387033, 2669, 387033), (48, 2341, 366722, 2351, 366722), (57, 2072, 345234, 2082, 345234), (52, 1772, 322539, 1782, 323824), (45, 1517, 302359, 1526, 302359), (42, 1310, 281325, 1319, 282923), (51, 1129, 259522, 1138, 259522), (49, 928, 233472, 936, 233472), (46, 754, 206802, 762, 208258), (48, 609, 181269, 616, 179875), (47, 477, 152442, 484, 152442), (39, 368, 127622, 375, 129347), (44, 292, 103638, 299, 106686), (45, 223, 81920, 228, 83409), (50, 166, 61523, 171, 62861), (53, 120, 45371, 124, 45371), (81, 83, 28672, 87, 28672), (112, 48, 15350, 51, 14760), (144, 23, 6416, 26, 6874), (381, 8, 1552, 11, 1552), (238, 1, 553, 2, 276)] = true := by
  decide +kernel

private theorem C8_40_18_15 : Cl 8 40 50 18 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 15 i) _ _ c8_40_18_15_0) (by decide +kernel)

private def c8_40_18_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 18 25) 1919 0 [(55, 3798, 449042, 3808, 449042), (52, 3422, 429196, 3432, 430481), (48, 3082, 411342, 3091, 411342), (52, 2780, 391930, 2790, 393216), (47, 2469, 373270, 2479, 374694), (51, 2201, 353894, 2211, 355205), (55, 1925, 332534, 1935, 333748), (55, 1646, 309475, 1655, 309475), (47, 1387, 286363, 1396, 287788), (44, 1181, 265192, 1190, 266716), (39, 1004, 244897, 1012, 244897), (50, 858, 222019, 866, 222019), (47, 689, 193758, 697, 195183), (49, 550, 166570, 557, 166570), (41, 426, 140902, 433, 142540), (51, 338, 115343, 344, 115343), (52, 249, 88666, 254, 88666), (58, 179, 64386, 184, 65536), (64, 122, 43690, 127, 44730), (80, 79, 26546, 83, 27375), (113, 46, 14043, 50, 14628), (183, 22, 5761, 25, 5761), (483, 6, 1087, 9, 1087), (103, 0, 642, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_18_25 : Cl 8 40 50 18 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 25 i) _ _ c8_40_18_25_0) (by decide +kernel)

private def c8_40_18_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 18 35) 1902 0 [(50, 3768, 449389, 3778, 449389), (56, 3425, 430154, 3435, 430154), (50, 3058, 410603, 3068, 411940), (61, 2744, 389939, 2754, 389939), (50, 2382, 367804, 2392, 369141), (43, 2102, 351085, 2111, 351085), (57, 1871, 328850, 1881, 330020), (54, 1585, 305422, 1595, 306659), (51, 1334, 281804, 1343, 281804), (41, 1115, 258867, 1124, 260505), (44, 953, 237758, 962, 239282), (49, 794, 212992, 802, 212992), (49, 635, 184320, 643, 185685), (43, 498, 157598, 505, 159158), (54, 394, 129835, 401, 131072), (40, 288, 104185, 294, 105865), (45, 225, 81920, 230, 83409), (48, 168, 62747, 173, 64141), (64, 122, 43690, 127, 44730), (72, 79, 27691, 83, 28614), (113, 48, 14628, 52, 15213), (148, 23, 6241, 26, 6687), (378, 8, 1564, 11, 1564), (242, 1, 543, 2, 271)] = true := by
  decide +kernel

private theorem C8_40_18_35 : Cl 8 40 50 18 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 35 i) _ _ c8_40_18_35_0) (by decide +kernel)

private def c8_40_18_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 18 45) 1927 0 [(52, 3809, 448471, 3819, 449756), (47, 3454, 431682, 3463, 431682), (45, 3145, 415557, 3154, 415557), (55, 2859, 395643, 2869, 396856), (50, 2527, 375828, 2537, 377166), (54, 2240, 356120, 2250, 357356), (52, 1947, 335390, 1956, 335390), (48, 1682, 313736, 1691, 315130), (46, 1452, 292727, 1461, 294183), (47, 1246, 270692, 1255, 272116), (49, 1052, 248490, 1060, 248490), (41, 867, 224460, 875, 226099), (44, 727, 201180, 734, 201180), (47, 592, 176662, 599, 176662), (48, 466, 147804, 473, 149198), (43, 358, 121709, 364, 123270), (50, 278, 97635, 284, 98972), (54, 204, 74191, 209, 74191), (61, 144, 52428, 148, 51336), (83, 96, 32768, 100, 32768), (105, 55, 17644, 58, 17014), (166, 27, 7149, 30, 7149), (355, 9, 1851, 12, 1851), (285, 1, 461, 2, 230)] = true := by
  decide +kernel

private theorem C8_40_18_45 : Cl 8 40 50 18 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 18 45 i) _ _ c8_40_18_45_0) (by decide +kernel)

private def c8_40_19_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 19 5) 1905 0 [(60, 3801, 448754, 3811, 448754), (63, 3391, 425984, 3401, 425984), (45, 2983, 406621, 2992, 406621), (48, 2703, 387638, 2713, 389032), (48, 2420, 370905, 2429, 370905), (47, 2149, 351899, 2158, 351899), (51, 1896, 331612, 1906, 332922), (45, 1639, 311296, 1648, 312785), (48, 1425, 290031, 1434, 291426), (45, 1212, 268101, 1221, 269591), (42, 1029, 247758, 1037, 247758), (50, 870, 223357, 878, 223357), (50, 700, 195270, 708, 196608), (42, 551, 167836, 559, 171032), (48, 443, 142227, 450, 143621), (47, 339, 116825, 345, 116825), (52, 256, 91236, 261, 91236), (42, 185, 68732, 189, 70331), (54, 140, 51934, 145, 53170), (63, 98, 34882, 102, 35939), (75, 64, 22140, 68, 23026), (105, 39, 11972, 42, 12603), (224, 19, 4702, 22, 4702), (511, 4, 771, 6, 642)] = true := by
  decide +kernel

private theorem C8_40_19_5 : Cl 8 40 50 19 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 5 i) _ _ c8_40_19_5_0) (by decide +kernel)

private def c8_40_19_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 19 15) 1913 0 [(52, 3813, 448471, 3823, 449756), (50, 3457, 430665, 3467, 432002), (57, 3128, 410770, 3138, 411940), (61, 2770, 388846, 2780, 389939), (58, 2408, 366771, 2418, 367921), (47, 2084, 346201, 2093, 346201), (50, 1836, 326342, 1845, 326342), (53, 1587, 304994, 1596, 304994), (44, 1341, 281957, 1350, 283481), (54, 1151, 258434, 1160, 259670), (41, 939, 234291, 947, 235929), (45, 792, 211502, 800, 212992), (39, 647, 187984, 654, 189709), (36, 535, 166648, 542, 168521), (49, 443, 141994, 450, 143360), (46, 337, 115052, 343, 116508), (39, 257, 93130, 262, 94854), (56, 201, 72685, 206, 72685), (53, 139, 50412, 144, 51672), (78, 98, 34044, 102, 34044), (104, 58, 18451, 62, 19088), (157, 29, 7981, 32, 7981), (318, 10, 2067, 13, 2067), (326, 1, 403, 3, 403)] = true := by
  decide +kernel

private theorem C8_40_19_15 : Cl 8 40 50 19 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 15 i) _ _ c8_40_19_15_0) (by decide +kernel)

private def c8_40_19_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 19 25) 1879 0 [(60, 3754, 448754, 3764, 447644), (59, 3344, 425984, 3354, 425984), (46, 2961, 406323, 2971, 406323), (61, 2675, 385570, 2686, 386662), (47, 2317, 364722, 2327, 366146), (54, 2055, 344991, 2065, 344991), (52, 1771, 322539, 1781, 323824), (45, 1515, 300869, 1525, 302359), (42, 1309, 281325, 1318, 282923), (54, 1128, 258434, 1137, 258434), (52, 916, 231303, 924, 230018), (48, 733, 203579, 741, 203579), (47, 585, 176662, 592, 175237), (49, 459, 147456, 466, 147456), (49, 349, 120149, 355, 120149), (48, 260, 93423, 266, 94818), (51, 191, 69468, 197, 72089), (64, 137, 49932, 142, 50972), (78, 89, 31491, 93, 31491), (94, 52, 16912, 56, 17617), (130, 28, 8128, 31, 8636), (311, 11, 2325, 14, 2325), (338, 2, 583, 3, 388)] = true := by
  decide +kernel

private theorem C8_40_19_25 : Cl 8 40 50 19 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 25 i) _ _ c8_40_19_25_0) (by decide +kernel)

private def c8_40_19_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 19 35) 1888 0 [(50, 3768, 449389, 3778, 449389), (51, 3425, 431226, 3435, 431226), (48, 3090, 412737, 3100, 414131), (64, 2787, 392175, 2797, 392175), (56, 2405, 369384, 2415, 369384), (42, 2091, 350058, 2100, 350058), (56, 1866, 328871, 1876, 330063), (54, 1585, 305422, 1595, 306659), (47, 1334, 282089, 1343, 283514), (45, 1131, 259165, 1140, 260654), (39, 954, 239723, 962, 239723), (47, 811, 215129, 819, 215129), (46, 657, 190782, 664, 189326), (46, 524, 163111, 531, 163111), (35, 410, 138782, 417, 140709), (47, 336, 116825, 342, 116825), (43, 253, 92062, 259, 93622), (48, 193, 71113, 198, 72507), (65, 140, 50176, 145, 51200), (70, 90, 31343, 95, 33242), (86, 57, 19275, 60, 19275), (111, 32, 9532, 35, 10128), (239, 15, 3579, 18, 3579), (453, 3, 724, 5, 579)] = true := by
  decide +kernel

private theorem C8_40_19_35 : Cl 8 40 50 19 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 35 i) _ _ c8_40_19_35_0) (by decide +kernel)

private def c8_40_19_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 19 45) 1896 0 [(55, 3781, 449042, 3791, 449042), (52, 3405, 429196, 3415, 429196), (62, 3064, 408257, 3074, 408257), (57, 2678, 385024, 2688, 386194), (48, 2343, 365328, 2353, 366722), (50, 2075, 345067, 2085, 346404), (54, 1811, 323970, 1821, 325206), (46, 1545, 302921, 1554, 304378), (51, 1332, 280494, 1341, 280494), (51, 1114, 256901, 1122, 255590), (48, 915, 231467, 923, 231467), (40, 747, 206690, 754, 206690), (43, 620, 182564, 628, 184124), (39, 501, 158666, 508, 160390), (45, 406, 135540, 413, 137029), (44, 314, 109734, 320, 111258), (47, 240, 86906, 245, 86906), (58, 177, 63236, 183, 65536), (64, 121, 43690, 126, 44730), (72, 79, 27691, 83, 28614), (95, 49, 16035, 52, 16035), (144, 26, 7332, 29, 7332), (375, 9, 1752, 12, 1752), (256, 1, 514, 2, 257)] = true := by
  decide +kernel

private theorem C8_40_19_45 : Cl 8 40 50 19 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 19 45 i) _ _ c8_40_19_45_0) (by decide +kernel)

private def c8_40_21_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 21 5) 1878 0 [(60, 3801, 448754, 3811, 448754), (63, 3391, 425984, 3401, 425984), (45, 2983, 406621, 2992, 406621), (48, 2704, 389032, 2713, 389032), (44, 2420, 371878, 2429, 371878), (53, 2170, 351625, 2180, 352886), (58, 1885, 328829, 1895, 329979), (45, 1595, 306827, 1604, 308317), (43, 1385, 288670, 1393, 288670), (56, 1195, 263335, 1204, 264527), (49, 970, 237568, 978, 237568), (35, 794, 215883, 801, 215883), (46, 678, 192238, 686, 193695), (48, 543, 165931, 550, 165931), (36, 422, 140434, 429, 142306), (48, 345, 118522, 351, 118522), (47, 259, 92605, 264, 92605), (50, 192, 69548, 198, 72223), (53, 139, 51672, 144, 52932), (64, 97, 34328, 102, 36408), (75, 64, 22140, 67, 22140), (102, 39, 12328, 42, 12977), (227, 19, 4639, 22, 4639), (483, 4, 815, 6, 679)] = true := by
  decide +kernel

private theorem C8_40_21_5 : Cl 8 40 50 21 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 5 i) _ _ c8_40_21_5_0) (by decide +kernel)

private def c8_40_21_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 21 15) 1870 0 [(55, 3785, 449042, 3795, 449042), (54, 3409, 429075, 3419, 429075), (60, 3055, 407656, 3065, 407656), (59, 2682, 386436, 2692, 386436), (43, 2336, 366689, 2345, 366689), (47, 2096, 349050, 2105, 349050), (56, 1845, 326488, 1855, 327680), (43, 1567, 305834, 1576, 305834), (56, 1366, 283592, 1375, 283592), (42, 1124, 258947, 1133, 260545), (40, 959, 238618, 967, 240298), (48, 813, 216129, 821, 216129), (47, 655, 188059, 663, 189484), (42, 521, 163040, 528, 164639), (48, 416, 136649, 423, 138043), (44, 317, 111258, 323, 112782), (43, 243, 88941, 248, 90502), (44, 184, 68584, 189, 70108), (64, 138, 49932, 143, 50972), (80, 90, 31523, 94, 31523), (89, 52, 17128, 56, 17873), (126, 29, 8388, 32, 8912), (300, 12, 2630, 15, 2630), (340, 2, 579, 3, 386)] = true := by
  decide +kernel

private theorem C8_40_21_15 : Cl 8 40 50 21 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 15 i) _ _ c8_40_21_15_0) (by decide +kernel)

private def c8_40_21_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 21 25) 1861 0 [(55, 3769, 449042, 3779, 449042), (52, 3393, 429196, 3403, 429196), (60, 3052, 408766, 3062, 408766), (61, 2678, 385570, 2688, 385570), (52, 2320, 363660, 2330, 364945), (49, 2032, 344064, 2041, 344064), (49, 1774, 322218, 1784, 323584), (47, 1533, 302035, 1543, 303460), (48, 1317, 280270, 1326, 280270), (46, 1111, 256318, 1120, 257774), (39, 932, 236274, 940, 236274), (48, 791, 211946, 799, 211946), (48, 636, 185452, 644, 186847), (39, 501, 158666, 508, 160390), (36, 407, 138561, 413, 138561), (39, 330, 115550, 337, 118999), (48, 261, 93423, 267, 94818), (53, 192, 69316, 198, 71837), (62, 136, 49420, 141, 50494), (68, 89, 31300, 94, 33257), (86, 57, 19275, 60, 19275), (110, 32, 9619, 35, 10221), (257, 15, 3584, 18, 3584), (409, 3, 642, 4, 481)] = true := by
  decide +kernel

private theorem C8_40_21_25 : Cl 8 40 50 21 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 25 i) _ _ c8_40_21_25_0) (by decide +kernel)

private def c8_40_21_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 21 35) 1853 0 [(56, 3752, 448027, 3763, 449219), (54, 3369, 427838, 3380, 429075), (52, 3017, 408636, 3027, 408636), (50, 2693, 389203, 2703, 389203), (58, 2396, 369071, 2406, 369071), (55, 2070, 345884, 2080, 345884), (45, 1780, 324701, 1790, 326190), (45, 1557, 305338, 1567, 306827), (46, 1347, 283989, 1357, 285445), (54, 1148, 260907, 1157, 260907), (47, 934, 235074, 942, 235074), (49, 766, 208896, 774, 208896), (48, 610, 179875, 618, 181269), (44, 478, 152409, 486, 155457), (42, 375, 127875, 382, 129473), (46, 293, 103401, 300, 106313), (42, 221, 81520, 226, 83118), (49, 168, 62805, 173, 64170), (64, 121, 43690, 126, 44730), (88, 78, 26365, 82, 26365), (95, 44, 14641, 46, 13943), (144, 23, 6416, 26, 6874), (413, 8, 1590, 11, 1590), (167, 0, 394, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_21_35 : Cl 8 40 50 21 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 35 i) _ _ c8_40_21_35_0) (by decide +kernel)

private def c8_40_21_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 21 45) 1885 0 [(52, 3810, 449756, 3819, 449756), (50, 3453, 430665, 3463, 432002), (52, 3125, 412491, 3134, 412491), (59, 2797, 390956, 2807, 392086), (58, 2445, 369071, 2455, 370220), (49, 2119, 348160, 2128, 348160), (59, 1858, 326550, 1867, 326550), (51, 1565, 302776, 1574, 304087), (46, 1329, 279620, 1338, 281076), (48, 1133, 257960, 1141, 257960), (50, 944, 234057, 952, 234057), (48, 766, 206368, 774, 207763), (47, 615, 180936, 622, 180936), (47, 486, 152442, 493, 153867), (45, 377, 126603, 383, 128093), (48, 290, 101789, 296, 103184), (54, 216, 77901, 221, 77901), (64, 152, 54093, 157, 55133), (64, 100, 35368, 104, 36408), (71, 66, 23405, 69, 23405), (97, 41, 12970, 44, 13653), (197, 21, 5349, 24, 5349), (523, 5, 878, 8, 878), (6, 0, 13107, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_21_45 : Cl 8 40 50 21 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 21 45 i) _ _ c8_40_21_45_0) (by decide +kernel)

private def c8_40_22_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 22 5) 1857 0 [(64, 3786, 447309, 3796, 447309), (60, 3350, 425428, 3360, 425428), (58, 2961, 402414, 2971, 402414), (58, 2605, 381718, 2615, 381718), (56, 2268, 358660, 2278, 359852), (49, 1962, 337237, 1971, 337237), (54, 1709, 315314, 1719, 316551), (56, 1449, 291933, 1458, 291933), (48, 1200, 266327, 1209, 267721), (49, 1005, 243029, 1014, 244394), (49, 824, 217088, 832, 217088), (48, 662, 189636, 670, 191030), (44, 523, 161553, 531, 164602), (41, 414, 137625, 421, 139264), (49, 328, 113322, 334, 113322), (51, 244, 87818, 249, 87818), (53, 176, 64275, 181, 65536), (56, 125, 46470, 129, 46470), (74, 85, 29625, 89, 30523), (98, 51, 16215, 55, 16890), (138, 27, 7653, 30, 8132), (350, 10, 2065, 13, 2065), (254, 1, 518, 2, 259)] = true := by
  decide +kernel

private theorem C8_40_22_5 : Cl 8 40 50 22 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 5 i) _ _ c8_40_22_5_0) (by decide +kernel)

private def c8_40_22_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 22 15) 1873 0 [(56, 3813, 448027, 3823, 449219), (49, 3431, 430080, 3440, 430080), (53, 3109, 410860, 3119, 412120), (52, 2776, 390645, 2786, 391930), (50, 2466, 371816, 2476, 373153), (56, 2182, 351511, 2192, 352702), (64, 1882, 327680, 1891, 327680), (43, 1563, 304274, 1572, 305834), (49, 1363, 282624, 1372, 283989), (47, 1152, 260719, 1160, 260719), (50, 965, 236732, 973, 236732), (41, 785, 211353, 793, 212992), (44, 652, 187463, 660, 188987), (42, 527, 163040, 534, 164639), (37, 423, 140174, 429, 141994), (39, 343, 118999, 349, 120724), (52, 272, 95091, 278, 96376), (56, 197, 71493, 202, 71493), (63, 137, 49680, 141, 49680), (72, 90, 31383, 94, 32306), (93, 55, 17808, 59, 18521), (130, 30, 8636, 33, 9144), (305, 12, 2586, 15, 2586), (330, 2, 597, 3, 398)] = true := by
  decide +kernel

private theorem C8_40_22_15 : Cl 8 40 50 22 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 15 i) _ _ c8_40_22_15_0) (by decide +kernel)

private def c8_40_22_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 22 25) 1849 0 [(55, 3769, 449042, 3779, 449042), (52, 3393, 429196, 3403, 429196), (55, 3052, 408993, 3062, 408993), (51, 2709, 389283, 2719, 389283), (56, 2406, 369384, 2416, 369384), (45, 2092, 350021, 2101, 350021), (60, 1851, 326569, 1861, 327680), (46, 1553, 304378, 1562, 304378), (51, 1339, 281804, 1348, 281804), (49, 1120, 258048, 1129, 259413), (43, 927, 234057, 936, 235617), (47, 774, 209430, 782, 210854), (45, 624, 184692, 631, 183202), (46, 498, 157286, 505, 157286), (50, 388, 129734, 395, 131072), (42, 290, 103898, 296, 105496), (42, 224, 83118, 229, 84717), (56, 170, 61961, 175, 63152), (53, 118, 44110, 122, 45371), (77, 82, 28456, 86, 29318), (117, 48, 14689, 52, 15254), (192, 22, 5833, 25, 5833), (515, 5, 892, 8, 892), (4, 0, 0, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_22_25 : Cl 8 40 50 22 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 25 i) _ _ c8_40_22_25_0) (by decide +kernel)

private def c8_40_22_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 22 35) 1865 0 [(63, 3796, 447124, 3806, 447124), (62, 3367, 425446, 3377, 425446), (50, 2966, 403915, 2975, 403915), (52, 2657, 384220, 2667, 385505), (48, 2352, 365328, 2362, 366722), (49, 2084, 345429, 2094, 346794), (53, 1826, 326419, 1835, 325159), (54, 1563, 302949, 1572, 302949), (49, 1314, 278528, 1323, 279893), (47, 1105, 255020, 1114, 256445), (46, 923, 231560, 931, 233016), (39, 761, 208680, 768, 208680), (43, 636, 185685, 644, 187245), (40, 515, 161319, 522, 162999), (48, 416, 136649, 423, 138043), (41, 317, 111411, 323, 113049), (51, 247, 87818, 252, 87818), (59, 178, 63276, 184, 65536), (53, 122, 45371, 126, 46631), (63, 85, 30653, 89, 31710), (93, 55, 17808, 59, 18521), (130, 30, 8636, 33, 9144), (303, 12, 2604, 15, 2604), (329, 2, 599, 3, 399)] = true := by
  decide +kernel

private theorem C8_40_22_35 : Cl 8 40 50 22 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 35 i) _ _ c8_40_22_35_0) (by decide +kernel)

private def c8_40_22_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 22 45) 1840 0 [(59, 3751, 448582, 3761, 447452), (61, 3348, 425984, 3358, 425984), (56, 2952, 403940, 2962, 403940), (51, 2607, 384040, 2617, 384040), (45, 2309, 364916, 2319, 366405), (54, 2058, 344991, 2068, 344991), (44, 1774, 324631, 1784, 326155), (45, 1556, 305338, 1566, 306827), (46, 1346, 283989, 1356, 285445), (54, 1147, 260907, 1156, 260907), (48, 933, 234256, 942, 235650), (46, 762, 209715, 770, 209715), (48, 616, 182664, 623, 181269), (46, 483, 154373, 490, 154373), (48, 375, 126888, 382, 128283), (44, 282, 100590, 289, 103638), (44, 215, 79252, 220, 80776), (50, 161, 60186, 166, 61523), (54, 116, 43278, 120, 44515), (76, 80, 27962, 84, 28835), (115, 47, 14371, 51, 14946), (143, 22, 5999, 25, 6461), (398, 8, 1650, 11, 1650), (165, 0, 399, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_22_45 : Cl 8 40 50 22 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 22 45 i) _ _ c8_40_22_45_0) (by decide +kernel)

private def c8_40_23_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 23 5) 1838 0 [(47, 3772, 450203, 3782, 450203), (49, 3449, 432810, 3459, 432810), (47, 3126, 414586, 3136, 416011), (55, 2828, 396856, 2838, 396856), (50, 2496, 375828, 2506, 377166), (49, 2209, 356352, 2219, 357717), (51, 1942, 335544, 1952, 336855), (48, 1681, 315130, 1691, 316524), (43, 1451, 294912, 1460, 296472), (52, 1257, 273709, 1266, 273709), (46, 1040, 247580, 1049, 249036), (39, 867, 225926, 875, 227651), (47, 732, 203731, 740, 203731), (47, 587, 176662, 594, 176662), (39, 461, 150042, 468, 151767), (44, 372, 126499, 378, 126499), (48, 287, 101789, 293, 103184), (49, 213, 77824, 218, 79189), (60, 154, 55538, 159, 56649), (59, 104, 38417, 108, 38417), (73, 70, 24576, 73, 24576), (116, 42, 13107, 46, 13677), (189, 19, 4880, 22, 4880), (414, 5, 952, 8, 1110), (77, 0, 862, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_23_5 : Cl 8 40 50 23 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 5 i) _ _ c8_40_23_5_0) (by decide +kernel)

private def c8_40_23_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 23 15) 1861 0 [(56, 3813, 448027, 3823, 449219), (48, 3430, 429469, 3440, 430864), (49, 3116, 412330, 3125, 412330), (58, 2807, 392066, 2817, 393216), (47, 2460, 371845, 2470, 373270), (48, 2194, 354173, 2203, 354173), (53, 1934, 333981, 1943, 333981), (48, 1665, 312341, 1674, 313736), (46, 1436, 291271, 1445, 292727), (46, 1231, 269425, 1240, 270882), (53, 1042, 245760, 1050, 245760), (39, 845, 222477, 852, 222477), (47, 712, 198032, 720, 199457), (42, 571, 172631, 578, 174229), (48, 460, 146410, 467, 147804), (49, 353, 120149, 359, 120149), (42, 265, 95906, 270, 95906), (48, 203, 73902, 208, 75296), (59, 149, 54236, 154, 55366), (63, 101, 35939, 105, 36996), (84, 66, 22108, 70, 22898), (102, 38, 11679, 41, 12328), (189, 19, 4880, 22, 4880), (420, 5, 938, 8, 1094), (77, 0, 862, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_23_15 : Cl 8 40 50 23 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 15 i) _ _ c8_40_23_15_0) (by decide +kernel)

private def c8_40_23_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 23 25) 1845 0 [(47, 3784, 450203, 3794, 450203), (57, 3461, 431835, 3471, 431835), (58, 3086, 410462, 3096, 410462), (59, 2723, 388696, 2733, 388696), (43, 2375, 369810, 2384, 369810), (44, 2133, 352065, 2142, 352065), (53, 1896, 331460, 1906, 332721), (45, 1629, 311296, 1638, 311296), (53, 1415, 288610, 1424, 288610), (49, 1182, 264874, 1191, 266240), (46, 984, 240298, 993, 241755), (52, 815, 214598, 823, 214598), (49, 645, 185685, 653, 187050), (42, 507, 159843, 514, 161442), (41, 405, 135987, 411, 135987), (46, 320, 112139, 326, 112139), (53, 242, 86961, 247, 86961), (52, 172, 62965, 177, 64250), (64, 122, 43690, 127, 44730), (65, 80, 28672, 83, 28672), (102, 51, 16221, 55, 16870), (144, 26, 7332, 29, 7790), (365, 9, 1800, 12, 1800), (216, 1, 609, 2, 304)] = true := by
  decide +kernel

private theorem C8_40_23_25 : Cl 8 40 50 23 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 25 i) _ _ c8_40_23_25_0) (by decide +kernel)

private def c8_40_23_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 23 35) 1829 0 [(56, 3752, 448027, 3763, 449219), (51, 3369, 428605, 3380, 429916), (54, 3036, 409290, 3046, 409290), (52, 2699, 389360, 2709, 389360), (49, 2390, 370005, 2400, 370005), (48, 2114, 349990, 2124, 351384), (46, 1857, 330592, 1867, 332049), (50, 1625, 310292, 1635, 311630), (46, 1388, 288358, 1398, 289814), (54, 1186, 265853, 1195, 265853), (39, 968, 241448, 977, 243173), (41, 824, 219545, 833, 221184), (46, 687, 195151, 695, 196608), (41, 550, 170393, 558, 172032), (34, 445, 148945, 451, 148945), (39, 367, 127622, 374, 129347), (41, 292, 104857, 298, 106496), (46, 226, 83012, 232, 84468), (50, 168, 62861, 173, 64198), (64, 120, 43690, 125, 44730), (70, 78, 27544, 82, 28493), (110, 48, 15031, 52, 15632), (178, 23, 6294, 26, 6294), (475, 6, 1106, 9, 1106), (49, 0, 1365, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_23_35 : Cl 8 40 50 23 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 35 i) _ _ c8_40_23_35_0) (by decide +kernel)

private def c8_40_23_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 23 45) 1853 0 [(61, 3795, 447829, 3805, 447829), (61, 3379, 425984, 3389, 425984), (47, 2984, 406038, 2993, 406038), (46, 2692, 387390, 2702, 388846), (49, 2420, 370005, 2430, 371370), (54, 2143, 348700, 2153, 349937), (58, 1855, 326530, 1865, 327680), (48, 1567, 303975, 1576, 305369), (48, 1344, 281665, 1353, 283059), (54, 1137, 257197, 1146, 258434), (43, 926, 232496, 934, 234057), (40, 774, 211731, 781, 211731), (41, 644, 186777, 652, 188416), (48, 527, 161748, 534, 161748), (49, 409, 135168, 415, 135168), (38, 310, 111588, 315, 111588), (45, 245, 89367, 251, 90856), (44, 185, 68584, 189, 68584), (55, 138, 50972, 143, 52186), (66, 96, 34280, 100, 35288), (94, 61, 19731, 65, 20435), (120, 33, 9913, 36, 9913), (273, 14, 3132, 17, 3132), (371, 2, 708, 4, 531)] = true := by
  decide +kernel

private theorem C8_40_23_45 : Cl 8 40 50 23 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 23 45 i) _ _ c8_40_23_45_0) (by decide +kernel)

private def c8_40_24_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g8 50 24 5) 1826 0 [(47, 3772, 450203, 3782, 450203), (57, 3449, 431835, 3459, 431835), (58, 3074, 410462, 3084, 410462), (58, 2711, 388616, 2721, 388616), (45, 2368, 367895, 2378, 369384), (48, 2115, 349990, 2125, 351384), (62, 1858, 326605, 1868, 327680), (46, 1550, 304378, 1559, 304378), (47, 1336, 282089, 1345, 282089), (45, 1133, 259165, 1143, 262144), (39, 956, 239723, 964, 239723), (49, 813, 215722, 821, 215722), (44, 652, 188987, 660, 190511), (43, 526, 163840, 533, 165400), (46, 418, 138353, 425, 139810), (42, 322, 113489, 328, 115087), (43, 250, 92062, 255, 92062), (46, 189, 69905, 195, 72817), (55, 140, 52186, 145, 53399), (61, 97, 34952, 101, 36044), (70, 64, 22795, 68, 23744), (95, 40, 12549, 43, 13246), (157, 21, 5881, 24, 5881), (368, 7, 1428, 10, 1607), (155, 0, 425, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_24_5 : Cl 8 40 50 24 5 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 5 i) _ _ c8_40_24_5_0) (by decide +kernel)

private def c8_40_24_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g8 50 24 15) 1834 0 [(59, 3785, 448582, 3795, 448582), (50, 3382, 427990, 3392, 429327), (58, 3055, 408162, 3065, 408162), (58, 2694, 387467, 2704, 387467), (45, 2352, 366405, 2362, 367895), (53, 2100, 346584, 2110, 347844), (56, 1819, 324105, 1829, 325296), (46, 1543, 302921, 1552, 304378), (52, 1330, 280134, 1339, 280134), (39, 1108, 258694, 1117, 260419), (42, 955, 238167, 963, 238167), (50, 802, 212657, 810, 212657), (38, 640, 187751, 648, 189523), (50, 531, 163171, 538, 163171), (45, 407, 135540, 414, 137029), (41, 315, 111411, 321, 113049), (43, 246, 90502, 251, 90502), (47, 186, 68385, 192, 71234), (55, 137, 50972, 142, 52186), (64, 94, 33288, 99, 35368), (93, 61, 19945, 65, 20658), (129, 33, 9728, 36, 9728), (212, 14, 3416, 17, 3727), (409, 3, 803, 5, 642)] = true := by
  decide +kernel

private theorem C8_40_24_15 : Cl 8 40 50 24 15 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 15 i) _ _ c8_40_24_15_0) (by decide +kernel)

private def c8_40_24_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g8 50 24 25) 1842 0 [(59, 3798, 448582, 3808, 448582), (58, 3395, 427708, 3405, 427708), (46, 3018, 407779, 3027, 407779), (45, 2731, 390237, 2741, 391726), (47, 2463, 373270, 2473, 374694), (57, 2195, 352256, 2205, 353426), (59, 1888, 328809, 1898, 329939), (45, 1593, 306827, 1602, 308317), (48, 1382, 285848, 1391, 287242), (56, 1172, 260952, 1181, 262144), (44, 950, 236234, 958, 236234), (48, 791, 210551, 799, 211946), (43, 637, 185685, 644, 185685), (40, 515, 161319, 522, 162999), (38, 417, 138156, 423, 139928), (44, 336, 115831, 342, 117355), (52, 258, 91236, 264, 92521), (51, 186, 68157, 191, 69468), (58, 133, 48289, 138, 49439), (79, 90, 31087, 94, 31087), (110, 53, 16834, 56, 16233), (178, 25, 6664, 28, 6664), (441, 7, 1340, 10, 1340), (96, 0, 689, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_24_25 : Cl 8 40 50 24 25 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 25 i) _ _ c8_40_24_25_0) (by decide +kernel)

private def c8_40_24_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g8 50 24 35) 1849 0 [(51, 3811, 449576, 3820, 449576), (45, 3461, 431941, 3471, 433431), (53, 3165, 414641, 3174, 414641), (64, 2829, 392175, 2839, 393216), (58, 2446, 369071, 2456, 370220), (49, 2120, 348160, 2129, 349525), (60, 1859, 326569, 1868, 326569), (51, 1561, 302776, 1570, 302776), (50, 1326, 279531, 1334, 279531), (52, 1113, 255718, 1121, 254433), (50, 911, 228707, 919, 228707), (46, 737, 202433, 744, 202433), (47, 595, 176662, 602, 176662), (48, 469, 149198, 476, 150593), (47, 360, 121099, 366, 122523), (51, 273, 95682, 279, 96993), (53, 199, 71837, 204, 73097), (61, 141, 51336, 145, 51336), (77, 94, 32768, 98, 32768), (99, 56, 18055, 59, 18055), (153, 29, 8192, 32, 8192), (341, 10, 2120, 13, 2120), (243, 1, 541, 2, 270)] = true := by
  decide +kernel

private theorem C8_40_24_35 : Cl 8 40 50 24 35 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 35 i) _ _ c8_40_24_35_0) (by decide +kernel)

private def c8_40_24_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g8 50 24 45) 1817 0 [(59, 3751, 448582, 3761, 447452), (61, 3348, 425984, 3358, 425984), (54, 2952, 404344, 2962, 404344), (46, 2619, 385934, 2629, 385934), (45, 2349, 367895, 2359, 367895), (57, 2096, 347574, 2106, 347574), (48, 1794, 324891, 1804, 326285), (45, 1556, 305338, 1566, 306827), (46, 1346, 283989, 1356, 285445), (54, 1147, 260907, 1156, 260907), (49, 933, 234837, 941, 233472), (42, 759, 209395, 767, 210993), (50, 624, 181895, 632, 183233), (40, 486, 156278, 493, 157958), (52, 390, 129786, 397, 131072), (43, 288, 102985, 294, 104545), (38, 221, 83248, 226, 85019), (59, 172, 63276, 177, 63276), (70, 116, 41791, 120, 41791), (80, 72, 24887, 76, 25716), (110, 41, 12626, 45, 13227), (160, 20, 5358, 23, 5770), (459, 6, 1144, 9, 1144), (50, 0, 1337, 1, 0)] = true := by
  decide +kernel

private theorem C8_40_24_45 : Cl 8 40 50 24 45 :=
  Cl_d e8 (by decide +kernel)
    (run_sound (fun i => Fa2 e8 50 24 45 i) _ _ c8_40_24_45_0) (by decide +kernel)

theorem r8_40 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 39 ≤ pr 8 a d)
    (h2 : pr 8 a d < 10 ^ 40) : ¬ IsPalindrome (pr 8 a d) := by
  refine fin_sound (L := 40) (by decide) hm8 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 50 = 5 ∨ d % 50 = 15 ∨ d % 50 = 25 ∨ d % 50 = 35 ∨ d % 50 = 45 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv <;> rw [hu, hv]
  · exact C8_40_1_5
  · exact C8_40_1_15
  · exact C8_40_1_25
  · exact C8_40_1_35
  · exact C8_40_1_45
  · exact C8_40_2_5
  · exact C8_40_2_15
  · exact C8_40_2_25
  · exact C8_40_2_35
  · exact C8_40_2_45
  · exact C8_40_3_5
  · exact C8_40_3_15
  · exact C8_40_3_25
  · exact C8_40_3_35
  · exact C8_40_3_45
  · exact C8_40_4_5
  · exact C8_40_4_15
  · exact C8_40_4_25
  · exact C8_40_4_35
  · exact C8_40_4_45
  · exact C8_40_6_5
  · exact C8_40_6_15
  · exact C8_40_6_25
  · exact C8_40_6_35
  · exact C8_40_6_45
  · exact C8_40_7_5
  · exact C8_40_7_15
  · exact C8_40_7_25
  · exact C8_40_7_35
  · exact C8_40_7_45
  · exact C8_40_8_5
  · exact C8_40_8_15
  · exact C8_40_8_25
  · exact C8_40_8_35
  · exact C8_40_8_45
  · exact C8_40_9_5
  · exact C8_40_9_15
  · exact C8_40_9_25
  · exact C8_40_9_35
  · exact C8_40_9_45
  · exact C8_40_11_5
  · exact C8_40_11_15
  · exact C8_40_11_25
  · exact C8_40_11_35
  · exact C8_40_11_45
  · exact C8_40_12_5
  · exact C8_40_12_15
  · exact C8_40_12_25
  · exact C8_40_12_35
  · exact C8_40_12_45
  · exact C8_40_13_5
  · exact C8_40_13_15
  · exact C8_40_13_25
  · exact C8_40_13_35
  · exact C8_40_13_45
  · exact C8_40_14_5
  · exact C8_40_14_15
  · exact C8_40_14_25
  · exact C8_40_14_35
  · exact C8_40_14_45
  · exact C8_40_16_5
  · exact C8_40_16_15
  · exact C8_40_16_25
  · exact C8_40_16_35
  · exact C8_40_16_45
  · exact C8_40_17_5
  · exact C8_40_17_15
  · exact C8_40_17_25
  · exact C8_40_17_35
  · exact C8_40_17_45
  · exact C8_40_18_5
  · exact C8_40_18_15
  · exact C8_40_18_25
  · exact C8_40_18_35
  · exact C8_40_18_45
  · exact C8_40_19_5
  · exact C8_40_19_15
  · exact C8_40_19_25
  · exact C8_40_19_35
  · exact C8_40_19_45
  · exact C8_40_21_5
  · exact C8_40_21_15
  · exact C8_40_21_25
  · exact C8_40_21_35
  · exact C8_40_21_45
  · exact C8_40_22_5
  · exact C8_40_22_15
  · exact C8_40_22_25
  · exact C8_40_22_35
  · exact C8_40_22_45
  · exact C8_40_23_5
  · exact C8_40_23_15
  · exact C8_40_23_25
  · exact C8_40_23_35
  · exact C8_40_23_45
  · exact C8_40_24_5
  · exact C8_40_24_15
  · exact C8_40_24_25
  · exact C8_40_24_35
  · exact C8_40_24_45

def h9 (x y : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (x) (Nat.add x (Nat.mul 7 y))) (Nat.add x (Nat.mul 12 y))) (Nat.add x (Nat.mul 15 y))

def g9 (a d : ℕ) : ℕ := Nat.mul (h9 (Nat.mul a (Nat.add a (Nat.mul 8 d))) (Nat.mul d d)) (Nat.add a (Nat.mul 4 d))

theorem e9 (a d : ℕ) : g9 a d = pr 9 a d := by
  simp only [g9, h9, pr, Nat.mul_eq, Nat.add_eq]
  ring

theorem hm9 : Hm 9 50 := by
  unfold Hm
  decide +kernel

private def c9_40_1_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g9 50 1 5) 505 0 [(22, 1059, 508684, 1062, 505563), (22, 889, 471235, 893, 471235), (24, 731, 430258, 735, 430258), (22, 574, 390095, 578, 390095), (20, 443, 348375, 447, 348375), (20, 338, 306984, 341, 303535), (20, 245, 258694, 248, 255245), (17, 167, 208896, 170, 208896), (16, 114, 161655, 117, 161655), (17, 75, 114688, 78, 114688), (26, 45, 68157, 48, 65536), (30, 20, 29378, 22, 29378), (61, 7, 7645, 9, 7645), (188, 1, 700, 2, 350)] = true := by
  decide +kernel

private theorem C9_40_1_5 : Cl 9 40 50 1 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 5 i) _ _ c9_40_1_5_0) (by decide +kernel)

private def c9_40_1_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g9 50 1 15) 501 0 [(22, 1050, 508684, 1054, 508684), (22, 880, 471235, 884, 471235), (22, 723, 433785, 726, 430665), (24, 578, 390366, 582, 390366), (25, 435, 341333, 439, 341333), (18, 306, 292984, 310, 296839), (18, 226, 250578, 229, 246723), (21, 158, 196608, 161, 196608), (17, 96, 139264, 99, 139264), (20, 60, 93130, 63, 93130), (26, 32, 47185, 35, 49807), (34, 14, 19859, 16, 19859), (90, 4, 3681, 6, 3681), (142, 0, 464, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_1_15 : Cl 9 40 50 1 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 15 i) _ _ c9_40_1_15_0) (by decide +kernel)

private def c9_40_1_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g9 50 1 25) 506 0 [(23, 1059, 506414, 1063, 506414), (24, 882, 467300, 886, 467300), (23, 711, 425984, 715, 425984), (23, 562, 384279, 566, 384279), (18, 428, 343100, 431, 343100), (19, 334, 305834, 337, 302193), (20, 246, 258694, 249, 255245), (18, 168, 208173, 171, 208173), (15, 112, 159158, 115, 163840), (19, 75, 112867, 78, 112867), (25, 43, 62805, 46, 65536), (35, 19, 25057, 22, 26985), (63, 6, 6342, 8, 6342), (181, 1, 728, 2, 364)] = true := by
  decide +kernel

private theorem C9_40_1_25 : Cl 9 40 50 1 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 25 i) _ _ c9_40_1_25_0) (by decide +kernel)

private def c9_40_1_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g9 50 1 35) 502 0 [(24, 1050, 504342, 1054, 504342), (20, 866, 469099, 870, 469099), (22, 724, 433785, 727, 430665), (24, 579, 390366, 583, 390366), (19, 437, 345884, 441, 349525), (17, 337, 311296, 340, 307200), (22, 257, 262144, 260, 262144), (18, 169, 208173, 173, 212028), (17, 113, 159744, 116, 159744), (19, 72, 109226, 75, 109226), (23, 41, 62557, 44, 65536), (31, 19, 26214, 22, 28398), (59, 7, 7909, 9, 7909), (187, 1, 704, 2, 352)] = true := by
  decide +kernel

private theorem C9_40_1_35 : Cl 9 40 50 1 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 35 i) _ _ c9_40_1_35_0) (by decide +kernel)

private def c9_40_1_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g9 50 1 45) 508 0 [(24, 1059, 504342, 1063, 504342), (22, 875, 464993, 879, 468114), (25, 719, 425984, 723, 425984), (18, 557, 385505, 561, 389360), (20, 451, 348375, 455, 351824), (20, 345, 310433, 348, 306984), (21, 251, 258867, 254, 258867), (18, 169, 208173, 172, 208173), (20, 112, 151767, 115, 151767), (22, 66, 96743, 69, 96743), (24, 34, 51289, 37, 54138), (36, 16, 22469, 18, 20597), (100, 4, 3309, 6, 3309), (138, 0, 478, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_1_45 : Cl 9 40 50 1 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 1 45 i) _ _ c9_40_1_45_0) (by decide +kernel)

private def c9_40_2_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2900000000000000000000000000000000000000 3000000000000000000000000000000000000000 (Fd g9 50 2 5) 420 0 [(22, 967, 505563, 973, 505563), (24, 798, 461601, 804, 464450), (20, 629, 420810, 635, 424259), (20, 501, 382868, 506, 382868), (18, 385, 343100, 390, 343100), (16, 292, 301465, 297, 301465), (17, 219, 258048, 224, 258048), (16, 153, 209715, 157, 205346), (17, 103, 155648, 107, 159744), (18, 63, 104086, 66, 104086), (19, 35, 61895, 38, 61895), (28, 18, 29127, 20, 29127), (58, 6, 6898, 8, 6898), (127, 1, 1040, 2, 520)] = true := by
  decide +kernel

private theorem C9_40_2_5 : Cl 9 40 50 2 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 5 i) _ _ c9_40_2_5_0) (by decide +kernel)

private def c9_40_2_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2500000000000000000000000000000000000000 2600000000000000000000000000000000000000 (Fd g9 50 2 15) 412 0 [(21, 950, 504627, 956, 504627), (21, 789, 468582, 795, 468582), (22, 639, 424423, 645, 424423), (21, 497, 383385, 503, 383385), (19, 375, 338602, 381, 338602), (18, 278, 292984, 283, 292984), (18, 198, 242868, 203, 242868), (15, 132, 191926, 137, 196608), (17, 89, 143360, 93, 143360), (19, 53, 91022, 56, 91022), (25, 27, 43690, 30, 43690), (39, 11, 15521, 13, 15521), (123, 2, 1611, 4, 1611), (34, 0, 1985, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_2_15 : Cl 9 40 50 2 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 15 i) _ _ c9_40_2_15_0) (by decide +kernel)

private def c9_40_2_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2100000000000000000000000000000000000000 2200000000000000000000000000000000000000 (Fd g9 50 2 25) 403 0 [(21, 930, 504627, 937, 504627), (20, 769, 465650, 776, 465650), (21, 627, 425984, 634, 425984), (19, 491, 385934, 497, 382293), (18, 380, 343100, 386, 343100), (18, 286, 300694, 292, 300694), (17, 204, 249856, 210, 253952), (20, 139, 193158, 145, 196608), (21, 80, 124518, 86, 131072), (23, 41, 65536, 45, 71493), (28, 18, 29127, 21, 31554), (54, 6, 7419, 8, 7419), (123, 1, 1074, 2, 537)] = true := by
  decide +kernel

private theorem C9_40_2_25 : Cl 9 40 50 2 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 25 i) _ _ c9_40_2_25_0) (by decide +kernel)

private def c9_40_2_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2700000000000000000000000000000000000000 2800000000000000000000000000000000000000 (Fd g9 50 2 35) 415 0 [(21, 955, 504627, 961, 504627), (21, 794, 468582, 800, 468582), (23, 645, 425984, 650, 423005), (19, 496, 382293, 502, 382293), (18, 386, 343100, 391, 343100), (21, 292, 294912, 297, 294912), (17, 198, 241664, 203, 245760), (17, 136, 192512, 140, 192512), (17, 87, 139264, 91, 139264), (17, 52, 90112, 55, 90112), (24, 29, 48439, 32, 48439), (41, 12, 16384, 14, 16384), (126, 2, 1572, 4, 1572), (33, 0, 2048, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_2_35 : Cl 9 40 50 2 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 35 i) _ _ c9_40_2_35_0) (by decide +kernel)

private def c9_40_2_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2300000000000000000000000000000000000000 2400000000000000000000000000000000000000 (Fd g9 50 2 45) 407 0 [(20, 937, 507041, 943, 503592), (22, 783, 468114, 789, 464993), (21, 627, 425984, 633, 425984), (22, 491, 380732, 497, 380732), (26, 363, 325058, 370, 327680), (16, 236, 275251, 241, 270882), (17, 170, 225280, 175, 225280), (19, 112, 163840, 117, 167480), (18, 65, 107941, 69, 111796), (22, 36, 62415, 39, 62415), (30, 16, 24858, 19, 27118), (69, 5, 5782, 7, 5782), (105, 0, 630, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_2_45 : Cl 9 40 50 2 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 2 45 i) _ _ c9_40_2_45_0) (by decide +kernel)

private def c9_40_3_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8800000000000000000000000000000000000000 8900000000000000000000000000000000000000 (Fd g9 50 3 5) 457 0 [(24, 1095, 507191, 1098, 504342), (25, 910, 466944, 913, 464213), (24, 732, 424559, 736, 427408), (21, 577, 386662, 580, 386662), (20, 454, 348375, 457, 348375), (21, 348, 304742, 351, 304742), (19, 251, 258503, 254, 258503), (18, 177, 212028, 180, 212028), (19, 119, 156558, 122, 160199), (17, 74, 110592, 76, 110592), (27, 46, 65536, 48, 65536), (31, 20, 28398, 22, 28398), (63, 7, 7399, 9, 7399), (128, 1, 1032, 2, 516)] = true := by
  decide +kernel

private theorem C9_40_3_5 : Cl 9 40 50 3 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 5 i) _ _ c9_40_3_5_0) (by decide +kernel)

private def c9_40_3_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8400000000000000000000000000000000000000 8500000000000000000000000000000000000000 (Fd g9 50 3 15) 454 0 [(22, 1088, 508684, 1091, 505563), (20, 918, 472549, 921, 472549), (22, 774, 440027, 777, 436906), (21, 627, 403046, 630, 399769), (20, 499, 365621, 502, 362172), (20, 388, 324230, 391, 320781), (21, 290, 278528, 293, 278528), (20, 201, 224202, 204, 224202), (18, 133, 173477, 136, 173477), (22, 85, 118588, 88, 118588), (22, 46, 68656, 49, 71777), (32, 23, 31710, 26, 33825), (54, 8, 8655, 10, 8655), (140, 1, 1414, 3, 942)] = true := by
  decide +kernel

private theorem C9_40_3_15 : Cl 9 40 50 3 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 15 i) _ _ c9_40_3_15_0) (by decide +kernel)

private def c9_40_3_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8000000000000000000000000000000000000000 8100000000000000000000000000000000000000 (Fd g9 50 3 25) 451 0 [(24, 1080, 504342, 1084, 507191), (22, 895, 468114, 899, 468114), (24, 739, 430258, 742, 427408), (20, 582, 389766, 586, 393216), (18, 463, 350810, 467, 354665), (22, 366, 312076, 370, 312076), (22, 262, 262144, 265, 262144), (18, 175, 212028, 178, 212028), (18, 118, 161912, 120, 158057), (19, 74, 109226, 77, 109226), (26, 43, 62914, 45, 60293), (30, 19, 27118, 21, 27118), (61, 7, 7645, 9, 7645), (127, 1, 1040, 2, 520)] = true := by
  decide +kernel

private theorem C9_40_3_25 : Cl 9 40 50 3 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 25 i) _ _ c9_40_3_25_0) (by decide +kernel)

private def c9_40_3_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8600000000000000000000000000000000000000 8700000000000000000000000000000000000000 (Fd g9 50 3 35) 455 0 [(23, 1087, 503435, 1091, 506414), (24, 910, 467300, 914, 470149), (25, 739, 425984, 743, 428714), (22, 577, 386974, 580, 383853), (19, 448, 345884, 451, 345884), (20, 348, 306984, 351, 306984), (21, 255, 258867, 258, 258867), (18, 173, 208173, 176, 208173), (17, 116, 155648, 119, 159744), (17, 76, 114688, 78, 114688), (18, 47, 73246, 49, 73246), (25, 27, 40960, 29, 40960), (44, 12, 15240, 14, 15240), (150, 2, 1319, 4, 1319), (12, 0, 5957, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_3_35 : Cl 9 40 50 3 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 35 i) _ _ c9_40_3_35_0) (by decide +kernel)

private def c9_40_3_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8200000000000000000000000000000000000000 8300000000000000000000000000000000000000 (Fd g9 50 3 45) 452 0 [(23, 1080, 506414, 1083, 503435), (25, 903, 466944, 906, 464213), (19, 725, 425984, 729, 429624), (24, 601, 390366, 605, 393216), (15, 459, 355766, 462, 355766), (21, 377, 317849, 381, 321126), (21, 276, 271974, 279, 271974), (17, 190, 221184, 193, 225280), (18, 132, 173477, 135, 173477), (20, 85, 120724, 88, 120724), (21, 49, 75366, 51, 72089), (32, 25, 33825, 28, 35939), (50, 9, 10699, 11, 10699), (146, 1, 1355, 3, 903)] = true := by
  decide +kernel

private theorem C9_40_3_45 : Cl 9 40 50 3 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 3 45 i) _ _ c9_40_3_45_0) (by decide +kernel)

private def c9_40_4_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fd g9 50 4 5) 402 0 [(24, 1008, 504342, 1013, 504342), (24, 824, 461601, 829, 464450), (23, 655, 420026, 660, 420026), (21, 508, 376832, 513, 376832), (20, 388, 334578, 392, 334578), (21, 286, 285081, 291, 288358), (19, 195, 229376, 199, 233016), (17, 129, 180224, 132, 180224), (19, 83, 127431, 86, 127431), (20, 47, 75883, 50, 79333), (28, 24, 36408, 27, 38836), (46, 9, 11650, 11, 11650), (120, 1, 1652, 3, 1101)] = true := by
  decide +kernel

private theorem C9_40_4_5 : Cl 9 40 50 4 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 5 i) _ _ c9_40_4_5_0) (by decide +kernel)

private def c9_40_4_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4800000000000000000000000000000000000000 4900000000000000000000000000000000000000 (Fd g9 50 4 15) 409 0 [(21, 1022, 507904, 1026, 504627), (22, 860, 471235, 864, 471235), (21, 702, 429260, 707, 432537), (23, 564, 390237, 569, 393216), (20, 428, 348375, 432, 348375), (20, 322, 303535, 326, 303535), (17, 230, 253952, 234, 258048), (17, 164, 208896, 168, 212992), (17, 110, 155648, 114, 159744), (18, 70, 111796, 73, 111796), (22, 40, 62415, 43, 65536), (32, 19, 27482, 22, 29596), (60, 6, 6664, 8, 6664), (99, 1, 1337, 2, 668)] = true := by
  decide +kernel

private theorem C9_40_4_15 : Cl 9 40 50 4 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 15 i) _ _ c9_40_4_15_0) (by decide +kernel)

private def c9_40_4_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4400000000000000000000000000000000000000 4500000000000000000000000000000000000000 (Fd g9 50 4 25) 404 0 [(23, 1010, 503435, 1015, 503435), (22, 834, 468114, 838, 464993), (23, 678, 425984, 682, 425984), (21, 529, 383385, 533, 383385), (18, 407, 343100, 411, 343100), (20, 313, 300085, 317, 300085), (18, 222, 250578, 226, 250578), (17, 154, 204800, 157, 200704), (18, 102, 150347, 105, 150347), (19, 60, 94663, 64, 98304), (24, 33, 54138, 36, 54138), (33, 15, 22528, 17, 22528), (88, 4, 3766, 6, 3766), (60, 0, 1110, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_4_25 : Cl 9 40 50 4 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 25 i) _ _ c9_40_4_25_0) (by decide +kernel)

private def c9_40_4_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4000000000000000000000000000000000000000 4100000000000000000000000000000000000000 (Fd g9 50 4 35) 399 0 [(24, 998, 504342, 1003, 504342), (28, 813, 456324, 819, 458752), (21, 619, 409600, 624, 412876), (19, 488, 375011, 492, 371370), (23, 380, 327680, 384, 327680), (15, 265, 280868, 270, 285549), (19, 201, 236657, 205, 236657), (16, 133, 183500, 137, 187869), (17, 88, 135168, 92, 139264), (17, 54, 90112, 57, 94208), (23, 31, 50641, 33, 47662), (36, 14, 20597, 16, 18724), (106, 3, 2496, 5, 2496), (35, 0, 1927, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_4_35 : Cl 9 40 50 4 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 35 i) _ _ c9_40_4_35_0) (by decide +kernel)

private def c9_40_4_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4600000000000000000000000000000000000000 4700000000000000000000000000000000000000 (Fd g9 50 4 45) 406 0 [(23, 1012, 503435, 1017, 506414), (22, 835, 464993, 840, 464993), (21, 680, 425984, 684, 425984), (20, 544, 389766, 548, 389766), (18, 426, 350810, 430, 350810), (20, 330, 306984, 334, 306984), (20, 237, 258694, 241, 258694), (22, 158, 196608, 162, 196608), (18, 93, 138782, 96, 138782), (22, 55, 84260, 58, 84260), (25, 27, 40960, 30, 43690), (43, 11, 14043, 14, 15603), (126, 2, 1572, 4, 1572), (6, 0, 13107, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_4_45 : Cl 9 40 50 4 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 4 45 i) _ _ c9_40_4_45_0) (by decide +kernel)

private def c9_40_6_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g9 50 6 5) 405 0 [(23, 1062, 506414, 1066, 506414), (23, 884, 467688, 888, 467688), (22, 721, 430665, 725, 430665), (22, 577, 390095, 581, 390095), (25, 446, 344064, 450, 344064), (21, 316, 294912, 319, 291635), (19, 222, 243939, 226, 247580), (19, 152, 192967, 155, 192967), (16, 97, 144179, 100, 144179), (19, 63, 98304, 65, 94663), (23, 35, 53620, 38, 56599), (31, 16, 21845, 19, 24029), (86, 5, 4626, 8, 5397), (56, 0, 1191, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_6_5 : Cl 9 40 50 6 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 5 i) _ _ c9_40_6_5_0) (by decide +kernel)

private def c9_40_6_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g9 50 6 15) 402 0 [(24, 1053, 504342, 1057, 504342), (30, 868, 461011, 872, 458752), (21, 659, 416153, 663, 416153), (22, 526, 374491, 530, 374491), (25, 400, 327680, 404, 327680), (20, 276, 275941, 280, 275941), (18, 193, 227448, 196, 227448), (17, 131, 176128, 134, 176128), (19, 86, 127431, 89, 127431), (25, 49, 73728, 52, 73728), (30, 22, 31638, 25, 33897), (56, 8, 9532, 10, 9532), (95, 1, 1394, 2, 697)] = true := by
  decide +kernel

private theorem C9_40_6_15 : Cl 9 40 50 6 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 15 i) _ _ c9_40_6_15_0) (by decide +kernel)

private def c9_40_6_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g9 50 6 25) 406 0 [(26, 1062, 503316, 1066, 503316), (29, 862, 456411, 867, 458752), (22, 661, 411940, 665, 415061), (24, 522, 370420, 526, 370420), (24, 387, 321981, 391, 321981), (17, 270, 274432, 274, 278528), (18, 199, 227448, 203, 231303), (18, 137, 181187, 140, 181187), (20, 88, 127622, 91, 127622), (24, 49, 74084, 52, 74084), (32, 23, 31710, 26, 33825), (56, 8, 9532, 10, 9532), (96, 1, 1379, 2, 689)] = true := by
  decide +kernel

private theorem C9_40_6_25 : Cl 9 40 50 6 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 25 i) _ _ c9_40_6_25_0) (by decide +kernel)

private def c9_40_6_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g9 50 6 35) 403 0 [(22, 1053, 505563, 1057, 505563), (26, 884, 466616, 888, 466616), (23, 699, 423005, 703, 423005), (23, 551, 381300, 555, 381300), (25, 417, 333141, 421, 333141), (14, 291, 287350, 295, 292391), (19, 229, 247580, 233, 251221), (21, 157, 193331, 161, 196608), (18, 96, 138782, 99, 138782), (20, 58, 86231, 61, 89680), (27, 31, 45371, 34, 47891), (38, 13, 17712, 15, 17712), (102, 3, 2595, 5, 2595), (25, 0, 2730, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_6_35 : Cl 9 40 50 6 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 35 i) _ _ c9_40_6_35_0) (by decide +kernel)

private def c9_40_6_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g9 50 6 45) 400 0 [(21, 1045, 507904, 1049, 507904), (22, 883, 471235, 887, 471235), (24, 725, 430258, 729, 430258), (22, 568, 390095, 572, 390095), (20, 438, 348375, 441, 344926), (20, 332, 303535, 336, 303535), (18, 240, 258288, 243, 258288), (18, 170, 212028, 173, 212028), (16, 113, 161655, 116, 161655), (19, 74, 112867, 77, 112867), (25, 42, 62805, 45, 65536), (28, 19, 29127, 21, 29127), (59, 7, 7909, 9, 7909), (88, 1, 1506, 2, 753)] = true := by
  decide +kernel

private theorem C9_40_6_45 : Cl 9 40 50 6 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 6 45 i) _ _ c9_40_6_45_0) (by decide +kernel)

private def c9_40_7_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2100000000000000000000000000000000000000 2200000000000000000000000000000000000000 (Fd g9 50 7 5) 345 0 [(23, 933, 503435, 940, 503435), (26, 756, 456130, 764, 458752), (21, 576, 409600, 583, 412876), (20, 445, 369071, 451, 365621), (20, 333, 320781, 339, 320781), (17, 236, 270336, 242, 274432), (17, 166, 221184, 171, 221184), (19, 109, 163840, 114, 167480), (18, 62, 104086, 66, 107941), (19, 34, 61895, 37, 61895), (30, 16, 27118, 19, 27118), (66, 5, 6049, 7, 6049), (49, 0, 1365, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_7_5 : Cl 9 40 50 7 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 5 i) _ _ c9_40_7_5_0) (by decide +kernel)

private def c9_40_7_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2700000000000000000000000000000000000000 2800000000000000000000000000000000000000 (Fd g9 50 7 15) 355 0 [(23, 958, 503435, 964, 503435), (21, 782, 465305, 788, 465305), (21, 634, 425984, 639, 422707), (21, 498, 380108, 504, 380108), (18, 377, 339245, 382, 339245), (21, 283, 288358, 289, 291635), (16, 191, 240298, 196, 240298), (17, 134, 192512, 138, 192512), (22, 84, 127951, 89, 131072), (20, 42, 72434, 46, 75883), (29, 21, 32768, 24, 35108), (52, 7, 8995, 9, 8995), (74, 1, 1795, 2, 897)] = true := by
  decide +kernel

private theorem C9_40_7_15 : Cl 9 40 50 7 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 15 i) _ _ c9_40_7_15_0) (by decide +kernel)

private def c9_40_7_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2300000000000000000000000000000000000000 2400000000000000000000000000000000000000 (Fd g9 50 7 25) 348 0 [(21, 940, 507904, 946, 504627), (21, 778, 465305, 785, 468582), (20, 629, 424259, 636, 427708), (18, 500, 389360, 506, 389360), (20, 394, 348375, 400, 348375), (18, 289, 300694, 294, 300694), (18, 207, 250578, 212, 250578), (19, 138, 192967, 144, 196608), (22, 83, 127951, 88, 131072), (23, 41, 65536, 45, 71493), (28, 18, 29127, 21, 31554), (52, 6, 7710, 8, 7710), (68, 1, 1956, 2, 978)] = true := by
  decide +kernel

private theorem C9_40_7_25 : Cl 9 40 50 7 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 25 i) _ _ c9_40_7_25_0) (by decide +kernel)

private def c9_40_7_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2900000000000000000000000000000000000000 3000000000000000000000000000000000000000 (Fd g9 50 7 35) 358 0 [(21, 962, 504627, 968, 504627), (20, 801, 465650, 807, 469099), (20, 659, 431157, 664, 431157), (22, 528, 390095, 533, 386974), (21, 398, 344064, 403, 344064), (19, 287, 291271, 293, 294912), (18, 204, 246723, 208, 242868), (17, 137, 192512, 141, 192512), (18, 88, 138782, 92, 138782), (20, 51, 86231, 54, 86231), (27, 25, 40329, 28, 40329), (39, 9, 12072, 12, 13797), (96, 2, 2069, 4, 2069)] = true := by
  decide +kernel

private theorem C9_40_7_35 : Cl 9 40 50 7 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 35 i) _ _ c9_40_7_35_0) (by decide +kernel)

private def c9_40_7_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2500000000000000000000000000000000000000 2600000000000000000000000000000000000000 (Fd g9 50 7 45) 352 0 [(21, 945, 504627, 951, 504627), (20, 784, 465650, 790, 465650), (23, 642, 425984, 648, 425984), (20, 493, 382868, 499, 382868), (18, 377, 339245, 383, 343100), (20, 284, 293187, 290, 296636), (18, 195, 239013, 200, 239013), (17, 130, 188416, 134, 188416), (20, 81, 127622, 86, 131072), (18, 44, 77101, 47, 77101), (25, 23, 38229, 26, 40960), (42, 9, 12787, 11, 12787), (90, 1, 2209, 3, 1472)] = true := by
  decide +kernel

private theorem C9_40_7_45 : Cl 9 40 50 7 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 7 45 i) _ _ c9_40_7_45_0) (by decide +kernel)

private def c9_40_8_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8000000000000000000000000000000000000000 8100000000000000000000000000000000000000 (Fd g9 50 8 5) 399 0 [(23, 1083, 506414, 1087, 506414), (22, 906, 471235, 909, 468114), (24, 748, 430258, 752, 433107), (24, 591, 390366, 594, 387517), (20, 449, 348375, 452, 348375), (19, 343, 305834, 346, 305834), (20, 255, 262144, 258, 262144), (18, 176, 212028, 179, 212028), (19, 118, 156558, 121, 160199), (24, 72, 102578, 75, 102578), (24, 36, 54138, 38, 54138), (31, 17, 24029, 19, 24029), (57, 6, 7021, 8, 7021), (74, 1, 897, 2, 897)] = true := by
  decide +kernel

private theorem C9_40_8_5 : Cl 9 40 50 8 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 5 i) _ _ c9_40_8_5_0) (by decide +kernel)

private def c9_40_8_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8600000000000000000000000000000000000000 8700000000000000000000000000000000000000 (Fd g9 50 8 15) 403 0 [(24, 1090, 504342, 1094, 507191), (25, 905, 466944, 909, 466944), (24, 728, 424559, 732, 427408), (21, 573, 386662, 576, 383385), (21, 450, 347340, 453, 344064), (19, 340, 305834, 343, 305834), (20, 252, 258694, 255, 258694), (18, 174, 208173, 177, 208173), (19, 117, 156558, 120, 156558), (19, 72, 105585, 75, 109226), (25, 42, 62805, 44, 60074), (33, 19, 26624, 21, 26624), (75, 6, 6199, 8, 6199), (60, 0, 1110, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_8_15 : Cl 9 40 50 8 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 15 i) _ _ c9_40_8_15_0) (by decide +kernel)

private def c9_40_8_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8200000000000000000000000000000000000000 8300000000000000000000000000000000000000 (Fd g9 50 8 25) 400 0 [(23, 1083, 506414, 1086, 503435), (26, 905, 466616, 909, 466616), (19, 721, 425984, 725, 429624), (23, 597, 390237, 601, 393216), (20, 460, 348375, 464, 351824), (19, 354, 313116, 357, 309475), (23, 264, 262144, 267, 262144), (18, 173, 208173, 176, 208173), (19, 116, 156558, 119, 156558), (20, 71, 103477, 74, 106927), (22, 40, 62415, 42, 59294), (31, 20, 28398, 22, 28398), (59, 7, 7909, 9, 7909), (78, 1, 851, 2, 851)] = true := by
  decide +kernel

private theorem C9_40_8_25 : Cl 9 40 50 8 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 25 i) _ _ c9_40_8_25_0) (by decide +kernel)

private def c9_40_8_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8800000000000000000000000000000000000000 8900000000000000000000000000000000000000 (Fd g9 50 8 35) 404 0 [(23, 1090, 506414, 1093, 503435), (26, 912, 466616, 916, 466616), (24, 728, 424559, 731, 424559), (23, 573, 384279, 576, 381300), (20, 439, 341477, 442, 341477), (20, 335, 300085, 338, 300085), (19, 244, 254862, 247, 254862), (17, 171, 208896, 174, 208896), (18, 118, 161912, 120, 158057), (19, 74, 105585, 77, 109226), (24, 43, 62686, 46, 65536), (33, 20, 26624, 23, 28672), (57, 7, 8192, 9, 8192), (81, 1, 1638, 2, 819)] = true := by
  decide +kernel

private theorem C9_40_8_35 : Cl 9 40 50 8 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 35 i) _ _ c9_40_8_35_0) (by decide +kernel)

private def c9_40_8_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8400000000000000000000000000000000000000 8500000000000000000000000000000000000000 (Fd g9 50 8 45) 401 0 [(21, 1083, 507904, 1086, 507904), (23, 921, 473646, 924, 470667), (19, 755, 433265, 759, 436906), (22, 629, 399457, 633, 402578), (21, 495, 360448, 498, 360448), (18, 380, 323824, 383, 323824), (19, 292, 283989, 295, 280348), (17, 211, 237568, 214, 237568), (17, 150, 192512, 153, 192512), (18, 101, 142637, 104, 142637), (19, 62, 91022, 65, 94663), (25, 35, 51882, 38, 51882), (33, 16, 22528, 18, 22528), (78, 5, 5106, 7, 5106), (51, 0, 1310, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_8_45 : Cl 9 40 50 8 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 8 45 i) _ _ c9_40_8_45_0) (by decide +kernel)

private def c9_40_9_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4400000000000000000000000000000000000000 4500000000000000000000000000000000000000 (Fd g9 50 9 5) 366 0 [(24, 1013, 504342, 1018, 504342), (23, 829, 464709, 833, 461730), (22, 667, 424423, 671, 421302), (22, 525, 380732, 529, 380732), (21, 398, 337510, 402, 337510), (20, 290, 286288, 295, 289738), (18, 203, 239013, 207, 239013), (18, 138, 185042, 142, 188897), (21, 87, 127795, 91, 131072), (20, 47, 75883, 50, 79333), (21, 24, 39321, 27, 42598), (48, 11, 13943, 14, 15338), (88, 2, 2259, 3, 1506)] = true := by
  decide +kernel

private theorem C9_40_9_5 : Cl 9 40 50 9 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 5 i) _ _ c9_40_9_5_0) (by decide +kernel)

private def c9_40_9_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4000000000000000000000000000000000000000 4100000000000000000000000000000000000000 (Fd g9 50 9 15) 361 0 [(22, 1001, 505563, 1006, 505563), (21, 832, 468582, 836, 465305), (25, 682, 425984, 687, 425984), (17, 520, 385024, 525, 389120), (21, 420, 344064, 425, 347340), (19, 310, 302193, 314, 302193), (18, 223, 254433, 227, 254433), (22, 154, 196608, 158, 196608), (22, 88, 127951, 92, 131072), (21, 46, 75366, 49, 75366), (26, 23, 36700, 25, 36700), (44, 9, 12192, 11, 12192), (83, 1, 2397, 3, 1598)] = true := by
  decide +kernel

private theorem C9_40_9_15 : Cl 9 40 50 9 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 15 i) _ _ c9_40_9_15_0) (by decide +kernel)

private def c9_40_9_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4600000000000000000000000000000000000000 4700000000000000000000000000000000000000 (Fd g9 50 9 25) 367 0 [(24, 1015, 504342, 1020, 504342), (28, 831, 458752, 835, 458752), (21, 636, 416153, 640, 416153), (21, 503, 373555, 507, 373555), (24, 384, 327680, 388, 327680), (19, 265, 276707, 269, 276707), (18, 186, 227448, 189, 223593), (17, 124, 172032, 128, 176128), (17, 80, 126976, 83, 126976), (19, 48, 80099, 51, 80099), (26, 26, 41943, 28, 39321), (47, 10, 12822, 12, 12822), (86, 2, 2313, 3, 1542)] = true := by
  decide +kernel

private theorem C9_40_9_25 : Cl 9 40 50 9 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 25 i) _ _ c9_40_9_25_0) (by decide +kernel)

private def c9_40_9_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fd g9 50 9 35) 363 0 [(21, 1003, 504627, 1008, 504627), (24, 841, 467300, 846, 467300), (19, 671, 425984, 676, 429624), (19, 547, 389575, 552, 393216), (21, 434, 350617, 439, 353894), (19, 322, 305834, 326, 305834), (19, 234, 258503, 238, 258503), (18, 160, 208173, 163, 204318), (18, 104, 154202, 107, 154202), (15, 62, 102985, 66, 107666), (22, 39, 62415, 42, 65536), (31, 18, 26214, 21, 28398), (54, 6, 7419, 8, 7419), (63, 1, 2114, 2, 1057)] = true := by
  decide +kernel

private theorem C9_40_9_35 : Cl 9 40 50 9 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 35 i) _ _ c9_40_9_35_0) (by decide +kernel)

private def c9_40_9_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4800000000000000000000000000000000000000 4900000000000000000000000000000000000000 (Fd g9 50 9 45) 369 0 [(22, 1017, 505563, 1021, 505563), (21, 848, 468582, 852, 468582), (22, 698, 430665, 702, 427544), (21, 554, 389939, 558, 389939), (18, 430, 350810, 434, 350810), (19, 334, 309475, 338, 309475), (22, 244, 259023, 248, 259023), (15, 158, 205970, 162, 210651), (19, 111, 156558, 115, 160199), (18, 66, 104086, 69, 104086), (21, 38, 62259, 41, 62259), (27, 19, 30247, 21, 30247), (57, 7, 8192, 9, 8192), (67, 1, 1985, 2, 992)] = true := by
  decide +kernel

private theorem C9_40_9_45 : Cl 9 40 50 9 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 9 45 i) _ _ c9_40_9_45_0) (by decide +kernel)

private def c9_40_11_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g9 50 11 5) 377 0 [(24, 1065, 504342, 1069, 504342), (21, 881, 468582, 884, 468582), (21, 731, 432537, 735, 432537), (26, 592, 390594, 596, 390594), (23, 438, 342574, 442, 342574), (18, 319, 300694, 322, 296839), (20, 237, 251796, 240, 251796), (22, 161, 196608, 164, 196608), (18, 96, 138782, 99, 138782), (20, 58, 86231, 61, 89680), (21, 32, 52428, 34, 52428), (36, 16, 22469, 18, 22469), (83, 4, 3996, 6, 3996), (24, 0, 2849, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_11_5 : Cl 9 40 50 11 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 5 i) _ _ c9_40_11_5_0) (by decide +kernel)

private def c9_40_11_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g9 50 11 15) 374 0 [(24, 1057, 507191, 1060, 504342), (22, 872, 464993, 876, 468114), (22, 716, 430665, 720, 430665), (21, 572, 389939, 576, 389939), (21, 448, 350617, 451, 347340), (20, 336, 303535, 340, 306984), (20, 244, 258694, 247, 258694), (17, 166, 208896, 169, 208896), (17, 113, 159744, 116, 159744), (19, 72, 109226, 75, 109226), (24, 41, 62686, 43, 59837), (28, 19, 29127, 21, 29127), (57, 7, 8192, 9, 8192), (62, 1, 2148, 2, 1074)] = true := by
  decide +kernel

private theorem C9_40_11_15 : Cl 9 40 50 11 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 15 i) _ _ c9_40_11_15_0) (by decide +kernel)

private def c9_40_11_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g9 50 11 25) 371 0 [(22, 1048, 508684, 1052, 508684), (23, 878, 467688, 882, 467688), (22, 714, 430665, 718, 430665), (22, 570, 390095, 574, 390095), (20, 440, 348375, 444, 348375), (19, 334, 305834, 338, 309475), (18, 246, 262144, 249, 262144), (19, 174, 211171, 178, 214812), (18, 114, 161912, 117, 161912), (19, 70, 105585, 73, 105585), (23, 40, 62557, 42, 59578), (31, 19, 28398, 21, 28398), (70, 6, 6648, 8, 6648), (45, 0, 1489, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_11_25 : Cl 9 40 50 11 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 25 i) _ _ c9_40_11_25_0) (by decide +kernel)

private def c9_40_11_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g9 50 11 35) 375 0 [(22, 1057, 505563, 1061, 505563), (20, 888, 472549, 891, 469099), (21, 744, 435814, 748, 435814), (27, 604, 393216, 608, 393216), (22, 443, 346404, 447, 346404), (19, 327, 298552, 331, 302193), (19, 240, 254862, 244, 258503), (18, 167, 208173, 170, 208173), (17, 111, 155648, 114, 159744), (18, 70, 107941, 73, 107941), (23, 41, 62557, 44, 62557), (29, 20, 30427, 22, 30427), (59, 7, 7909, 9, 7909), (61, 1, 2184, 2, 1092)] = true := by
  decide +kernel

private theorem C9_40_11_35 : Cl 9 40 50 11 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 35 i) _ _ c9_40_11_35_0) (by decide +kernel)

private def c9_40_11_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g9 50 11 45) 372 0 [(24, 1048, 504342, 1052, 504342), (24, 864, 464450, 868, 464450), (24, 694, 421709, 698, 421709), (23, 540, 378321, 544, 378321), (18, 408, 339245, 412, 339245), (18, 316, 300694, 319, 296839), (20, 234, 251796, 237, 248346), (21, 158, 196608, 161, 196608), (17, 96, 139264, 99, 143360), (20, 60, 93130, 63, 93130), (25, 32, 49152, 35, 49152), (34, 14, 19859, 16, 19859), (78, 4, 4255, 6, 4255), (26, 0, 2621, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_11_45 : Cl 9 40 50 11 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 11 45 i) _ _ c9_40_11_45_0) (by decide +kernel)

private def c9_40_12_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2300000000000000000000000000000000000000 2400000000000000000000000000000000000000 (Fd g9 50 12 5) 326 0 [(19, 943, 509724, 949, 506083), (22, 796, 471235, 802, 468114), (20, 639, 431157, 645, 427708), (19, 508, 389575, 514, 389575), (18, 396, 350810, 402, 350810), (19, 300, 302193, 306, 305834), (17, 213, 258048, 218, 258048), (17, 147, 204800, 152, 204800), (15, 95, 154477, 99, 154477), (21, 60, 98304, 64, 101580), (24, 29, 48439, 32, 48439), (32, 12, 19026, 14, 19026), (78, 3, 3404, 5, 3404), (5, 0, 16384, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_12_5 : Cl 9 40 50 12 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 5 i) _ _ c9_40_12_5_0) (by decide +kernel)

private def c9_40_12_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2900000000000000000000000000000000000000 3000000000000000000000000000000000000000 (Fd g9 50 12 15) 335 0 [(21, 966, 507904, 971, 504627), (22, 804, 468114, 810, 468114), (23, 648, 425984, 653, 423005), (21, 499, 380108, 505, 383385), (19, 378, 338602, 383, 338602), (18, 281, 292984, 286, 292984), (18, 201, 242868, 206, 246723), (16, 135, 192238, 139, 192238), (23, 88, 131072, 92, 131072), (15, 43, 74898, 47, 84260), (21, 26, 45875, 29, 45875), (37, 12, 18204, 14, 18204), (81, 2, 3276, 4, 2457)] = true := by
  decide +kernel

private theorem C9_40_12_15 : Cl 9 40 50 12 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 15 i) _ _ c9_40_12_15_0) (by decide +kernel)

private def c9_40_12_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2500000000000000000000000000000000000000 2600000000000000000000000000000000000000 (Fd g9 50 12 25) 329 0 [(21, 948, 504627, 954, 504627), (21, 787, 468582, 793, 468582), (23, 638, 425984, 644, 425984), (22, 489, 377612, 495, 377612), (23, 363, 327680, 368, 327680), (20, 248, 272491, 254, 275941), (21, 165, 212992, 170, 212992), (17, 98, 151552, 102, 151552), (19, 59, 98304, 63, 101944), (22, 31, 53052, 34, 53052), (30, 14, 22598, 16, 22598), (68, 4, 4890, 6, 4890), (22, 0, 3120, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_12_25 : Cl 9 40 50 12 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 25 i) _ _ c9_40_12_25_0) (by decide +kernel)

private def c9_40_12_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2100000000000000000000000000000000000000 2200000000000000000000000000000000000000 (Fd g9 50 12 35) 322 0 [(24, 928, 501492, 935, 501492), (23, 744, 455773, 752, 458752), (20, 585, 413911, 592, 417360), (20, 459, 372520, 465, 372520), (21, 345, 324403, 352, 327680), (18, 242, 273709, 248, 277564), (18, 167, 219738, 173, 223593), (18, 107, 161912, 112, 165767), (18, 63, 107941, 67, 107941), (22, 34, 59294, 37, 59294), (31, 15, 24029, 17, 24029), (68, 4, 4890, 6, 4890), (21, 0, 3276, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_12_35 : Cl 9 40 50 12 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 35 i) _ _ c9_40_12_35_0) (by decide +kernel)

private def c9_40_12_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2700000000000000000000000000000000000000 2800000000000000000000000000000000000000 (Fd g9 50 12 45) 332 0 [(21, 953, 504627, 959, 504627), (20, 792, 469099, 798, 469099), (24, 649, 424559, 655, 424559), (22, 494, 377612, 500, 377612), (20, 368, 334578, 373, 331129), (18, 267, 285274, 272, 285274), (18, 189, 235158, 194, 235158), (18, 124, 177332, 129, 181187), (17, 76, 122880, 80, 126976), (20, 44, 72434, 48, 79333), (26, 22, 36700, 25, 36700), (50, 8, 10699, 10, 10699), (58, 1, 2299, 2, 1149)] = true := by
  decide +kernel

private theorem C9_40_12_45 : Cl 9 40 50 12 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 12 45 i) _ _ c9_40_12_45_0) (by decide +kernel)

private def c9_40_13_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8200000000000000000000000000000000000000 8300000000000000000000000000000000000000 (Fd g9 50 13 5) 377 0 [(24, 1086, 507191, 1089, 504342), (22, 901, 468114, 905, 471235), (24, 744, 430258, 748, 430258), (22, 587, 390095, 590, 386974), (21, 457, 350617, 460, 347340), (22, 345, 302713, 349, 305834), (19, 244, 254862, 247, 254862), (18, 171, 208173, 174, 208173), (18, 114, 154202, 117, 154202), (20, 72, 106927, 74, 103477), (22, 40, 62415, 42, 59294), (30, 20, 29378, 22, 29378), (59, 7, 7909, 9, 7909), (56, 1, 2383, 2, 1191)] = true := by
  decide +kernel

private theorem C9_40_13_5 : Cl 9 40 50 13 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 5 i) _ _ c9_40_13_5_0) (by decide +kernel)

private def c9_40_13_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8800000000000000000000000000000000000000 8900000000000000000000000000000000000000 (Fd g9 50 13 15) 380 0 [(22, 1093, 508684, 1096, 505563), (22, 923, 471235, 926, 471235), (22, 765, 436906, 768, 433785), (27, 619, 393216, 622, 393216), (18, 458, 350810, 461, 350810), (20, 362, 313882, 365, 313882), (24, 267, 262144, 270, 262144), (18, 172, 208173, 175, 208173), (17, 116, 159744, 118, 155648), (18, 75, 111796, 78, 111796), (25, 45, 65536, 47, 65536), (32, 20, 27482, 23, 29596), (57, 7, 8192, 9, 8192), (58, 1, 1149, 2, 1149)] = true := by
  decide +kernel

private theorem C9_40_13_15 : Cl 9 40 50 13 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 15 i) _ _ c9_40_13_15_0) (by decide +kernel)

private def c9_40_13_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8400000000000000000000000000000000000000 8500000000000000000000000000000000000000 (Fd g9 50 13 25) 378 0 [(24, 1086, 507191, 1089, 504342), (24, 901, 467300, 904, 464450), (20, 731, 431157, 734, 431157), (22, 600, 393216, 603, 393216), (21, 468, 350617, 472, 353894), (20, 356, 310433, 359, 310433), (22, 262, 262144, 265, 262144), (18, 175, 212028, 178, 212028), (18, 118, 161912, 120, 158057), (19, 74, 109226, 77, 109226), (22, 43, 65536, 45, 65536), (33, 21, 28672, 24, 30720), (57, 7, 8192, 9, 8192), (58, 1, 2299, 2, 1149)] = true := by
  decide +kernel

private theorem C9_40_13_25 : Cl 9 40 50 13 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 25 i) _ _ c9_40_13_25_0) (by decide +kernel)

private def c9_40_13_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8000000000000000000000000000000000000000 8100000000000000000000000000000000000000 (Fd g9 50 13 35) 375 0 [(24, 1078, 504342, 1082, 504342), (25, 894, 466944, 897, 464213), (21, 717, 425984, 720, 425984), (22, 581, 390095, 584, 386974), (20, 451, 348375, 454, 348375), (20, 345, 306984, 348, 306984), (20, 252, 258694, 255, 258694), (18, 174, 212028, 177, 212028), (18, 117, 161912, 119, 158057), (20, 73, 106927, 76, 106927), (23, 41, 62557, 43, 62557), (27, 20, 30247, 22, 30247), (47, 8, 9972, 10, 9972), (70, 1, 1899, 3, 1899)] = true := by
  decide +kernel

private theorem C9_40_13_35 : Cl 9 40 50 13 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 35 i) _ _ c9_40_13_35_0) (by decide +kernel)

private def c9_40_13_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8600000000000000000000000000000000000000 8700000000000000000000000000000000000000 (Fd g9 50 13 45) 378 0 [(19, 1085, 506083, 1089, 509724), (24, 938, 472998, 942, 475848), (22, 765, 436906, 768, 433785), (27, 619, 393216, 622, 393216), (23, 457, 345553, 461, 348532), (21, 336, 298188, 340, 301465), (18, 241, 254433, 244, 254433), (25, 171, 196608, 174, 196608), (15, 97, 140434, 100, 145115), (20, 65, 96579, 68, 100028), (24, 36, 54138, 38, 54138), (33, 17, 24576, 19, 24576), (78, 5, 5106, 7, 5106), (29, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_13_45 : Cl 9 40 50 13 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 13 45 i) _ _ c9_40_13_45_0) (by decide +kernel)

private def c9_40_14_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4600000000000000000000000000000000000000 4700000000000000000000000000000000000000 (Fd g9 50 14 5) 348 0 [(22, 1018, 505563, 1023, 508684), (25, 848, 466944, 853, 466944), (22, 671, 421302, 676, 424423), (20, 530, 386317, 534, 382868), (18, 413, 343100, 417, 343100), (19, 319, 305834, 323, 305834), (19, 231, 254862, 235, 254862), (20, 157, 200057, 161, 200057), (20, 97, 141419, 100, 141419), (18, 55, 88666, 58, 92521), (21, 31, 52428, 33, 52428), (33, 15, 22528, 17, 22528), (75, 4, 4428, 6, 4428), (16, 0, 4369, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_14_5 : Cl 9 40 50 14 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 5 i) _ _ c9_40_14_5_0) (by decide +kernel)

private def c9_40_14_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fd g9 50 14 15) 344 0 [(24, 1006, 504342, 1011, 504342), (29, 821, 456411, 827, 458752), (21, 620, 409600, 625, 412876), (20, 489, 372520, 493, 372520), (22, 376, 327680, 380, 327680), (20, 266, 275941, 271, 279390), (16, 183, 227191, 187, 231560), (17, 128, 180224, 131, 176128), (18, 82, 127216, 85, 127216), (18, 48, 80956, 51, 80956), (23, 26, 41704, 29, 44683), (41, 11, 14745, 14, 16384), (75, 2, 3542, 4, 2656)] = true := by
  decide +kernel

private theorem C9_40_14_15 : Cl 9 40 50 14 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 15 i) _ _ c9_40_14_15_0) (by decide +kernel)

private def c9_40_14_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4800000000000000000000000000000000000000 4900000000000000000000000000000000000000 (Fd g9 50 14 25) 349 0 [(23, 1020, 506414, 1024, 503435), (20, 843, 469099, 847, 465650), (20, 701, 434607, 705, 431157), (23, 569, 393216, 573, 393216), (18, 432, 350810, 436, 350810), (19, 336, 313116, 340, 313116), (21, 245, 258867, 250, 262144), (17, 163, 208896, 167, 212992), (18, 109, 154202, 113, 158057), (18, 67, 107941, 70, 107941), (24, 38, 59837, 41, 59837), (32, 17, 25368, 19, 25368), (69, 5, 5782, 7, 5782), (27, 0, 2520, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_14_25 : Cl 9 40 50 14 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 25 i) _ _ c9_40_14_25_0) (by decide +kernel)

private def c9_40_14_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4400000000000000000000000000000000000000 4500000000000000000000000000000000000000 (Fd g9 50 14 35) 345 0 [(21, 1008, 504627, 1013, 507904), (25, 846, 466944, 851, 466944), (21, 669, 422707, 674, 425984), (21, 533, 383385, 538, 386662), (20, 411, 344926, 415, 341477), (18, 307, 300694, 311, 300694), (18, 225, 254433, 229, 254433), (16, 156, 205346, 160, 209715), (18, 106, 154202, 110, 158057), (21, 64, 98304, 67, 98304), (22, 33, 53052, 36, 56173), (31, 15, 21845, 18, 24029), (81, 4, 4096, 7, 4915), (12, 0, 5957, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_14_35 : Cl 9 40 50 14 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 35 i) _ _ c9_40_14_35_0) (by decide +kernel)

private def c9_40_14_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4000000000000000000000000000000000000000 4100000000000000000000000000000000000000 (Fd g9 50 14 45) 341 0 [(23, 996, 503435, 1001, 503435), (21, 819, 465305, 824, 465305), (21, 671, 425984, 676, 429260), (24, 534, 384667, 539, 384667), (18, 395, 339245, 399, 339245), (18, 302, 300694, 306, 296839), (18, 220, 250578, 224, 250578), (20, 152, 196608, 155, 196608), (19, 92, 138353, 96, 141994), (18, 53, 88666, 56, 88666), (23, 29, 47662, 32, 50641), (34, 13, 19859, 15, 19859), (84, 3, 3947, 5, 3158)] = true := by
  decide +kernel

private theorem C9_40_14_45 : Cl 9 40 50 14 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 14 45 i) _ _ c9_40_14_45_0) (by decide +kernel)

private def c9_40_16_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g9 50 16 5) 354 0 [(22, 1051, 508684, 1055, 508684), (23, 881, 470667, 885, 470667), (20, 717, 434607, 720, 431157), (24, 585, 393216, 589, 393216), (20, 442, 348375, 446, 351824), (20, 336, 306984, 339, 303535), (20, 243, 258694, 246, 255245), (17, 165, 208896, 168, 208896), (17, 112, 159744, 115, 159744), (19, 71, 109226, 74, 109226), (22, 40, 62415, 43, 65536), (33, 19, 26624, 22, 28672), (54, 6, 7419, 8, 7419), (43, 1, 3120, 2, 1560)] = true := by
  decide +kernel

private theorem C9_40_16_5 : Cl 9 40 50 16 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 5 i) _ _ c9_40_16_5_0) (by decide +kernel)

private def c9_40_16_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g9 50 16 15) 358 0 [(23, 1060, 506414, 1064, 506414), (25, 883, 466944, 887, 466944), (24, 705, 421709, 709, 424559), (21, 550, 383385, 554, 383385), (22, 428, 340163, 432, 340163), (21, 315, 294912, 318, 294912), (19, 221, 243939, 224, 243939), (19, 151, 192967, 154, 192967), (17, 96, 139264, 99, 143360), (20, 60, 93130, 63, 93130), (25, 32, 49152, 35, 49152), (38, 14, 19483, 16, 19483), (84, 3, 3947, 5, 3158)] = true := by
  decide +kernel

private theorem C9_40_16_15 : Cl 9 40 50 16 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 15 i) _ _ c9_40_16_15_0) (by decide +kernel)

private def c9_40_16_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g9 50 16 25) 355 0 [(24, 1051, 504342, 1055, 504342), (22, 867, 468114, 871, 468114), (23, 710, 428962, 714, 425984), (22, 561, 386974, 565, 386974), (21, 432, 344064, 435, 340787), (19, 322, 298552, 326, 302193), (17, 236, 258048, 239, 258048), (17, 170, 212992, 173, 212992), (18, 115, 158057, 118, 158057), (18, 72, 111796, 75, 111796), (18, 42, 69391, 45, 73246), (23, 23, 35746, 26, 38725), (49, 10, 12288, 13, 13653), (64, 2, 3120, 3, 2080)] = true := by
  decide +kernel

private theorem C9_40_16_25 : Cl 9 40 50 16 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 25 i) _ _ c9_40_16_25_0) (by decide +kernel)

private def c9_40_16_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g9 50 16 35) 359 0 [(24, 1060, 504342, 1064, 504342), (21, 876, 468582, 880, 468582), (22, 726, 430665, 730, 430665), (22, 582, 390095, 586, 390095), (20, 451, 351824, 455, 351824), (19, 345, 309475, 348, 309475), (22, 256, 262144, 259, 262144), (18, 169, 208173, 172, 208173), (18, 112, 154202, 115, 154202), (19, 70, 105585, 73, 109226), (23, 40, 62557, 42, 59578), (31, 19, 28398, 21, 28398), (68, 6, 6847, 8, 6847), (32, 0, 2114, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_16_35 : Cl 9 40 50 16 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 35 i) _ _ c9_40_16_35_0) (by decide +kernel)

private def c9_40_16_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g9 50 16 45) 356 0 [(22, 1051, 505563, 1055, 505563), (25, 881, 464213, 886, 466944), (23, 705, 425984, 708, 423005), (21, 556, 386662, 560, 386662), (21, 433, 344064, 437, 344064), (20, 323, 296636, 327, 300085), (20, 232, 248346, 236, 251796), (20, 157, 196608, 160, 196608), (18, 98, 142637, 101, 142637), (21, 59, 88473, 62, 91750), (24, 31, 48439, 33, 48439), (36, 14, 20597, 16, 20597), (85, 3, 3900, 5, 3120)] = true := by
  decide +kernel

private theorem C9_40_16_45 : Cl 9 40 50 16 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 16 45 i) _ _ c9_40_16_45_0) (by decide +kernel)

private def c9_40_17_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2500000000000000000000000000000000000000 2600000000000000000000000000000000000000 (Fd g9 50 17 5) 315 0 [(23, 951, 503435, 957, 503435), (21, 775, 465305, 781, 465305), (22, 627, 424423, 633, 424423), (21, 485, 376832, 491, 376832), (24, 364, 327680, 370, 327680), (18, 245, 273709, 251, 277564), (17, 171, 225280, 176, 225280), (17, 113, 167936, 118, 172032), (16, 70, 117964, 74, 122333), (22, 41, 68656, 45, 71777), (28, 18, 31554, 21, 31554), (59, 6, 7909, 8, 7909), (27, 0, 2520, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_17_5 : Cl 9 40 50 17 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 5 i) _ _ c9_40_17_5_0) (by decide +kernel)

private def c9_40_17_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2100000000000000000000000000000000000000 2200000000000000000000000000000000000000 (Fd g9 50 17 15) 309 0 [(21, 931, 504627, 938, 504627), (19, 770, 469674, 777, 469674), (22, 634, 427544, 641, 427544), (22, 491, 380732, 498, 383853), (18, 364, 339245, 370, 339245), (18, 272, 292984, 278, 292984), (17, 192, 241664, 198, 245760), (16, 130, 192238, 135, 192238), (22, 83, 127951, 88, 131072), (25, 41, 65536, 45, 70997), (32, 16, 25368, 19, 27482), (65, 4, 5120, 6, 5120), (12, 0, 5957, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_17_15 : Cl 9 40 50 17 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 15 i) _ _ c9_40_17_15_0) (by decide +kernel)

private def c9_40_17_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2700000000000000000000000000000000000000 2800000000000000000000000000000000000000 (Fd g9 50 17 25) 318 0 [(23, 956, 503435, 962, 503435), (27, 780, 458752, 786, 458752), (22, 592, 411940, 598, 411940), (20, 455, 369071, 460, 365621), (18, 343, 323824, 348, 323824), (17, 255, 282624, 260, 282624), (20, 182, 227651, 187, 227651), (18, 114, 169622, 118, 169622), (18, 68, 111796, 72, 115651), (23, 37, 62557, 41, 65536), (30, 16, 24858, 19, 27118), (60, 5, 6664, 7, 6664), (22, 0, 3120, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_17_25 : Cl 9 40 50 17 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 25 i) _ _ c9_40_17_25_0) (by decide +kernel)

private def c9_40_17_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2300000000000000000000000000000000000000 2400000000000000000000000000000000000000 (Fd g9 50 17 35) 312 0 [(20, 938, 507041, 944, 507041), (21, 784, 468582, 790, 468582), (19, 634, 425984, 641, 429624), (22, 510, 386974, 517, 390095), (20, 381, 341477, 387, 341477), (20, 277, 289738, 283, 289738), (18, 189, 235158, 195, 239013), (15, 125, 187245, 129, 187245), (22, 82, 127951, 87, 131072), (18, 41, 73246, 44, 73246), (31, 21, 32768, 24, 34952), (57, 6, 8192, 8, 8192), (29, 0, 2340, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_17_35 : Cl 9 40 50 17 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 35 i) _ _ c9_40_17_35_0) (by decide +kernel)

private def c9_40_17_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2900000000000000000000000000000000000000 3000000000000000000000000000000000000000 (Fd g9 50 17 45) 320 0 [(21, 960, 504627, 966, 504627), (23, 799, 464709, 805, 464709), (22, 637, 424423, 642, 421302), (22, 495, 377612, 501, 380732), (24, 369, 327680, 374, 327680), (17, 250, 278528, 255, 278528), (17, 179, 229376, 183, 229376), (18, 120, 173477, 124, 173477), (15, 73, 121709, 77, 126390), (21, 45, 75366, 49, 78643), (26, 22, 36700, 24, 36700), (48, 8, 11155, 10, 11155), (46, 1, 2912, 2, 1456)] = true := by
  decide +kernel

private theorem C9_40_17_45 : Cl 9 40 50 17 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 17 45 i) _ _ c9_40_17_45_0) (by decide +kernel)

private def c9_40_18_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8400000000000000000000000000000000000000 8500000000000000000000000000000000000000 (Fd g9 50 18 5) 363 0 [(22, 1089, 508684, 1092, 505563), (22, 919, 474355, 922, 471235), (21, 761, 439091, 764, 435814), (28, 621, 393216, 624, 393216), (18, 454, 350810, 457, 350810), (19, 358, 313116, 361, 313116), (17, 268, 270336, 271, 270336), (18, 198, 227448, 201, 227448), (18, 136, 177332, 139, 177332), (19, 88, 127431, 91, 127431), (18, 52, 80956, 54, 80956), (23, 30, 47662, 32, 47662), (34, 14, 19859, 16, 19859), (75, 4, 4428, 6, 4428), (11, 0, 6553, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_18_5 : Cl 9 40 50 18 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 5 i) _ _ c9_40_18_5_0) (by decide +kernel)

private def c9_40_18_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8000000000000000000000000000000000000000 8100000000000000000000000000000000000000 (Fd g9 50 18 15) 361 0 [(23, 1081, 506414, 1085, 506414), (26, 903, 466616, 907, 466616), (22, 719, 424423, 723, 427544), (21, 577, 389939, 580, 386662), (18, 453, 350810, 456, 350810), (19, 357, 313116, 360, 313116), (17, 267, 270336, 270, 270336), (18, 197, 227448, 200, 227448), (18, 135, 177332, 138, 177332), (18, 87, 127216, 90, 127216), (21, 53, 81920, 55, 78643), (28, 27, 38836, 30, 41263), (50, 10, 12037, 13, 13374), (62, 2, 3223, 3, 2148)] = true := by
  decide +kernel

private theorem C9_40_18_15 : Cl 9 40 50 18 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 15 i) _ _ c9_40_18_15_0) (by decide +kernel)

private def c9_40_18_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8600000000000000000000000000000000000000 8700000000000000000000000000000000000000 (Fd g9 50 18 25) 364 0 [(24, 1088, 504342, 1092, 507191), (21, 904, 468582, 907, 468582), (21, 754, 435814, 757, 432537), (26, 615, 393216, 618, 393216), (22, 459, 346404, 463, 349525), (22, 343, 302713, 346, 299593), (20, 242, 251796, 245, 251796), (23, 166, 196608, 169, 196608), (17, 98, 139264, 101, 143360), (20, 62, 93130, 65, 96579), (25, 34, 51882, 36, 49152), (36, 15, 20597, 17, 20597), (75, 4, 4428, 6, 4428), (12, 0, 5957, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_18_25 : Cl 9 40 50 18 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 25 i) _ _ c9_40_18_25_0) (by decide +kernel)

private def c9_40_18_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8200000000000000000000000000000000000000 8300000000000000000000000000000000000000 (Fd g9 50 18 35) 361 0 [(23, 1081, 506414, 1084, 503435), (24, 903, 467300, 907, 467300), (25, 733, 425984, 736, 425984), (22, 570, 383853, 574, 383853), (22, 442, 343283, 445, 340163), (20, 328, 300085, 331, 300085), (19, 237, 251221, 240, 251221), (23, 165, 196608, 168, 196608), (18, 97, 138782, 100, 138782), (17, 60, 94208, 62, 94208), (23, 36, 56599, 38, 53620), (33, 17, 24576, 19, 24576), (72, 5, 5538, 7, 5538), (20, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_18_35 : Cl 9 40 50 18 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 35 i) _ _ c9_40_18_35_0) (by decide +kernel)

private def c9_40_18_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8800000000000000000000000000000000000000 8900000000000000000000000000000000000000 (Fd g9 50 18 45) 364 0 [(23, 1088, 506414, 1091, 503435), (21, 911, 471859, 914, 468582), (22, 761, 436906, 764, 433785), (25, 615, 393216, 618, 393216), (19, 465, 349525, 469, 353166), (22, 363, 308955, 367, 312076), (21, 260, 262144, 263, 262144), (18, 177, 212028, 180, 212028), (18, 119, 158057, 122, 161912), (17, 76, 114688, 78, 114688), (24, 46, 68385, 49, 68385), (32, 22, 31710, 24, 31710), (59, 7, 7909, 9, 7909), (43, 1, 1560, 2, 1560)] = true := by
  decide +kernel

private theorem C9_40_18_45 : Cl 9 40 50 18 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 18 45 i) _ _ c9_40_18_45_0) (by decide +kernel)

private def c9_40_19_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4800000000000000000000000000000000000000 4900000000000000000000000000000000000000 (Fd g9 50 19 5) 337 0 [(21, 1023, 507904, 1027, 507904), (20, 861, 472549, 865, 472549), (21, 717, 435814, 721, 435814), (26, 578, 393216, 582, 393216), (20, 423, 348375, 427, 348375), (19, 317, 302193, 321, 302193), (20, 230, 251796, 234, 251796), (20, 154, 196608, 157, 196608), (19, 94, 138353, 98, 141994), (19, 55, 91022, 57, 87381), (26, 29, 44564, 32, 47185), (38, 12, 17712, 14, 17712), (68, 2, 3912, 4, 2934)] = true := by
  decide +kernel

private theorem C9_40_19_5 : Cl 9 40 50 19 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 5 i) _ _ c9_40_19_5_0) (by decide +kernel)

private def c9_40_19_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4400000000000000000000000000000000000000 4500000000000000000000000000000000000000 (Fd g9 50 19 15) 333 0 [(24, 1011, 504342, 1016, 504342), (24, 827, 461601, 832, 464450), (20, 658, 420810, 663, 424259), (24, 529, 381818, 534, 381818), (18, 391, 339245, 395, 335390), (19, 299, 294912, 303, 294912), (18, 214, 246723, 218, 246723), (17, 147, 196608, 150, 196608), (18, 96, 142637, 100, 146492), (18, 58, 96376, 60, 92521), (24, 32, 51289, 35, 54138), (35, 14, 21202, 16, 21202), (74, 3, 4488, 5, 3591)] = true := by
  decide +kernel

private theorem C9_40_19_15 : Cl 9 40 50 19 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 15 i) _ _ c9_40_19_15_0) (by decide +kernel)

private def c9_40_19_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4000000000000000000000000000000000000000 4100000000000000000000000000000000000000 (Fd g9 50 19 25) 329 0 [(22, 999, 505563, 1004, 505563), (30, 829, 458752, 834, 458752), (22, 620, 411940, 625, 411940), (22, 482, 368249, 487, 368249), (19, 359, 324039, 363, 324039), (19, 266, 280348, 270, 280348), (17, 186, 229376, 190, 229376), (17, 127, 180224, 130, 176128), (18, 81, 127216, 84, 127216), (19, 47, 80099, 50, 80099), (24, 25, 42740, 27, 39891), (43, 10, 14043, 12, 14043), (57, 2, 3510, 3, 2340)] = true := by
  decide +kernel

private theorem C9_40_19_25 : Cl 9 40 50 19 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 25 i) _ _ c9_40_19_25_0) (by decide +kernel)

private def c9_40_19_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4600000000000000000000000000000000000000 4700000000000000000000000000000000000000 (Fd g9 50 19 35) 334 0 [(23, 1013, 503435, 1018, 506414), (22, 837, 468114, 841, 464993), (23, 681, 425984, 685, 425984), (22, 532, 383853, 536, 380732), (18, 404, 343100, 408, 343100), (17, 311, 303104, 315, 303104), (19, 233, 258503, 237, 258503), (17, 159, 204800, 163, 208896), (18, 106, 154202, 109, 154202), (21, 64, 98304, 67, 98304), (23, 33, 53620, 36, 56599), (36, 15, 22469, 17, 20597), (75, 3, 4428, 5, 3542)] = true := by
  decide +kernel

private theorem C9_40_19_35 : Cl 9 40 50 19 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 35 i) _ _ c9_40_19_35_0) (by decide +kernel)

private def c9_40_19_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fd g9 50 19 45) 330 0 [(21, 1001, 504627, 1006, 504627), (23, 839, 467688, 844, 467688), (23, 676, 425984, 681, 425984), (20, 527, 382868, 532, 386317), (20, 410, 341477, 415, 344926), (21, 306, 294912, 310, 294912), (18, 212, 246723, 216, 246723), (18, 145, 192752, 149, 196608), (21, 92, 134348, 96, 137625), (21, 50, 81920, 53, 81920), (21, 24, 39321, 27, 42598), (45, 11, 14894, 14, 16384), (58, 2, 3449, 3, 2299)] = true := by
  decide +kernel

private theorem C9_40_19_45 : Cl 9 40 50 19 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 19 45 i) _ _ c9_40_19_45_0) (by decide +kernel)

private def c9_40_21_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g9 50 21 5) 344 0 [(23, 1054, 506414, 1058, 506414), (25, 877, 466944, 881, 466944), (23, 700, 425984, 703, 423005), (22, 551, 383853, 555, 383853), (20, 423, 341477, 426, 341477), (21, 319, 294912, 323, 298188), (18, 225, 250578, 228, 250578), (20, 157, 196608, 160, 196608), (17, 98, 143360, 101, 143360), (19, 60, 94663, 64, 98304), (24, 34, 54138, 36, 51289), (35, 15, 21202, 17, 21202), (68, 4, 4890, 6, 4890), (9, 1, 8192, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_21_5 : Cl 9 40 50 21 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 5 i) _ _ c9_40_21_5_0) (by decide +kernel)

private def c9_40_21_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g9 50 21 15) 347 0 [(26, 1063, 503316, 1067, 503316), (29, 864, 458752, 868, 458752), (23, 662, 414068, 666, 414068), (22, 517, 368249, 521, 371370), (22, 393, 324559, 397, 327680), (15, 285, 285549, 288, 285549), (18, 219, 242868, 223, 246723), (20, 153, 193158, 156, 193158), (24, 94, 128222, 98, 131072), (19, 48, 76458, 51, 80099), (28, 26, 38836, 29, 41263), (45, 10, 13405, 12, 13405), (56, 1, 2383, 3, 2383)] = true := by
  decide +kernel

private theorem C9_40_21_15 : Cl 9 40 50 21 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 15 i) _ _ c9_40_21_15_0) (by decide +kernel)

private def c9_40_21_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g9 50 21 25) 345 0 [(24, 1054, 504342, 1058, 504342), (24, 870, 464450, 874, 464450), (24, 700, 421709, 704, 421709), (21, 546, 383385, 550, 383385), (24, 423, 336228, 427, 336228), (20, 301, 289738, 304, 286288), (19, 213, 236657, 217, 240298), (17, 145, 192512, 148, 192512), (17, 96, 139264, 99, 143360), (20, 60, 93130, 63, 93130), (23, 32, 50641, 35, 53620), (33, 15, 22528, 17, 22528), (73, 4, 4551, 6, 4551), (6, 0, 13107, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_21_25 : Cl 9 40 50 21 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 25 i) _ _ c9_40_21_25_0) (by decide +kernel)

private def c9_40_21_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g9 50 21 35) 342 0 [(21, 1046, 507904, 1050, 507904), (20, 884, 472549, 887, 469099), (21, 740, 439091, 744, 439091), (29, 599, 390875, 604, 393216), (20, 427, 341477, 431, 344926), (22, 322, 296472, 326, 296472), (20, 223, 244897, 227, 244897), (18, 149, 192752, 152, 192752), (18, 97, 142637, 100, 142637), (21, 58, 88473, 61, 88473), (23, 30, 47662, 33, 50641), (36, 14, 20597, 16, 20597), (73, 3, 4551, 5, 3640)] = true := by
  decide +kernel

private theorem C9_40_21_35 : Cl 9 40 50 21 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 35 i) _ _ c9_40_21_35_0) (by decide +kernel)

private def c9_40_21_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g9 50 21 45) 345 0 [(24, 1055, 504342, 1059, 504342), (21, 871, 468582, 875, 468582), (21, 722, 432537, 725, 429260), (23, 584, 390237, 588, 393216), (20, 447, 348375, 451, 351824), (20, 341, 306984, 344, 306984), (19, 248, 262144, 251, 262144), (17, 173, 212992, 176, 212992), (18, 118, 161912, 121, 161912), (19, 74, 112867, 77, 112867), (18, 42, 69391, 45, 73246), (23, 23, 35746, 26, 38725), (48, 10, 12549, 13, 13943), (54, 1, 2473, 3, 2473)] = true := by
  decide +kernel

private theorem C9_40_21_45 : Cl 9 40 50 21 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 21 45 i) _ _ c9_40_21_45_0) (by decide +kernel)

private def c9_40_22_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2700000000000000000000000000000000000000 2800000000000000000000000000000000000000 (Fd g9 50 22 5) 308 0 [(23, 959, 503435, 965, 503435), (26, 782, 461373, 788, 458752), (20, 601, 413911, 607, 417360), (20, 475, 375969, 480, 372520), (22, 361, 327680, 366, 327680), (17, 252, 278528, 257, 278528), (18, 180, 227448, 185, 231303), (15, 118, 177883, 122, 177883), (18, 78, 127216, 82, 127216), (21, 44, 75366, 47, 75366), (26, 21, 36700, 23, 34078), (56, 7, 9532, 9, 9532), (26, 0, 2621, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_22_5 : Cl 9 40 50 22 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 5 i) _ _ c9_40_22_5_0) (by decide +kernel)

private def c9_40_22_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2300000000000000000000000000000000000000 2400000000000000000000000000000000000000 (Fd g9 50 22 15) 302 0 [(21, 941, 507904, 947, 504627), (22, 778, 464993, 785, 464993), (21, 623, 422707, 630, 425984), (20, 488, 382868, 494, 382868), (20, 372, 338027, 378, 338027), (17, 270, 290816, 275, 290816), (17, 194, 241664, 200, 245760), (18, 132, 188897, 137, 188897), (20, 80, 127622, 85, 131072), (26, 42, 65536, 46, 70778), (32, 16, 25368, 19, 27482), (63, 4, 5285, 6, 5285), (5, 0, 16384, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_22_15 : Cl 9 40 50 22 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 15 i) _ _ c9_40_22_15_0) (by decide +kernel)

private def c9_40_22_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2900000000000000000000000000000000000000 3000000000000000000000000000000000000000 (Fd g9 50 22 25) 310 0 [(21, 964, 507904, 969, 504627), (21, 802, 468582, 808, 468582), (22, 652, 427544, 658, 427544), (20, 510, 386317, 515, 386317), (18, 393, 346955, 398, 343100), (17, 299, 303104, 304, 303104), (18, 221, 258288, 225, 254433), (15, 151, 210651, 155, 210651), (16, 104, 161655, 108, 161655), (19, 65, 105585, 69, 109226), (20, 35, 62086, 38, 62086), (28, 17, 29127, 19, 26699), (62, 5, 6446, 7, 6446), (13, 0, 5461, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_22_25 : Cl 9 40 50 22 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 25 i) _ _ c9_40_22_25_0) (by decide +kernel)

private def c9_40_22_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2500000000000000000000000000000000000000 2600000000000000000000000000000000000000 (Fd g9 50 22 35) 305 0 [(21, 946, 504627, 952, 504627), (20, 785, 469099, 791, 465650), (20, 643, 431157, 649, 431157), (21, 512, 386662, 518, 386662), (23, 388, 339595, 394, 339595), (20, 270, 286288, 276, 289738), (17, 183, 233472, 188, 233472), (18, 123, 177332, 128, 181187), (16, 75, 126702, 79, 126702), (20, 44, 75883, 48, 79333), (23, 22, 38725, 25, 41704), (38, 9, 14169, 11, 14169), (48, 2, 4183, 3, 2788)] = true := by
  decide +kernel

private theorem C9_40_22_35 : Cl 9 40 50 22 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 35 i) _ _ c9_40_22_35_0) (by decide +kernel)

private def c9_40_22_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2100000000000000000000000000000000000000 2200000000000000000000000000000000000000 (Fd g9 50 22 45) 298 0 [(24, 926, 501492, 933, 501492), (24, 743, 455902, 750, 455902), (25, 576, 406869, 583, 406869), (20, 422, 358723, 428, 358723), (19, 313, 313116, 319, 313116), (17, 223, 262144, 229, 266240), (19, 154, 207530, 160, 211171), (18, 95, 150347, 100, 154202), (22, 54, 90502, 58, 90502), (21, 25, 45875, 28, 45875), (34, 11, 17873, 13, 17873), (55, 2, 4854, 4, 3640)] = true := by
  decide +kernel

private theorem C9_40_22_45 : Cl 9 40 50 22 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 22 45 i) _ _ c9_40_22_45_0) (by decide +kernel)

private def c9_40_23_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8600000000000000000000000000000000000000 8700000000000000000000000000000000000000 (Fd g9 50 23 5) 353 0 [(24, 1091, 504342, 1095, 507191), (20, 906, 469099, 910, 472549), (17, 763, 438272, 767, 442368), (22, 649, 405699, 653, 408819), (22, 513, 365129, 517, 368249), (21, 391, 324403, 394, 324403), (21, 288, 278528, 291, 278528), (17, 200, 229376, 203, 229376), (17, 141, 184320, 144, 184320), (23, 93, 128093, 96, 128093), (20, 50, 79333, 52, 75883), (27, 26, 37809, 29, 40329), (50, 10, 12037, 13, 13374), (52, 1, 2570, 3, 2570)] = true := by
  decide +kernel

private theorem C9_40_23_5 : Cl 9 40 50 23 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 5 i) _ _ c9_40_23_5_0) (by decide +kernel)

private def c9_40_23_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8200000000000000000000000000000000000000 8300000000000000000000000000000000000000 (Fd g9 50 23 15) 351 0 [(22, 1084, 508684, 1087, 505563), (24, 914, 470149, 917, 467300), (21, 742, 429260, 746, 432537), (19, 604, 396856, 608, 400497), (20, 489, 358723, 493, 362172), (19, 380, 324039, 383, 320398), (21, 287, 278528, 290, 278528), (17, 199, 229376, 202, 229376), (17, 140, 184320, 143, 184320), (22, 92, 127951, 96, 131072), (23, 50, 74472, 53, 77451), (32, 24, 33825, 27, 35939), (52, 8, 10280, 10, 10280), (42, 1, 3196, 2, 1598)] = true := by
  decide +kernel

private theorem C9_40_23_15 : Cl 9 40 50 23 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 15 i) _ _ c9_40_23_15_0) (by decide +kernel)

private def c9_40_23_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8800000000000000000000000000000000000000 8900000000000000000000000000000000000000 (Fd g9 50 23 25) 354 0 [(21, 1091, 507904, 1094, 507904), (22, 929, 474355, 932, 474355), (24, 770, 435956, 773, 433107), (24, 611, 393216, 614, 393216), (23, 467, 348532, 471, 351511), (22, 345, 302713, 348, 302713), (21, 244, 252313, 247, 252313), (22, 163, 193487, 167, 196608), (18, 99, 138782, 102, 142637), (19, 61, 91022, 64, 94663), (22, 35, 56173, 37, 53052), (36, 17, 24341, 19, 22469), (80, 4, 4977, 6, 4147)] = true := by
  decide +kernel

private theorem C9_40_23_25 : Cl 9 40 50 23 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 25 i) _ _ c9_40_23_25_0) (by decide +kernel)

private def c9_40_23_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8400000000000000000000000000000000000000 8500000000000000000000000000000000000000 (Fd g9 50 23 35) 351 0 [(22, 1084, 508684, 1087, 505563), (24, 914, 470149, 917, 467300), (25, 742, 425984, 746, 428714), (21, 579, 386662, 583, 389939), (21, 456, 350617, 459, 347340), (20, 344, 303535, 348, 306984), (21, 252, 258867, 255, 258867), (17, 170, 208896, 173, 208896), (21, 116, 154009, 119, 154009), (18, 68, 104086, 70, 104086), (23, 40, 62557, 42, 59578), (32, 19, 27482, 21, 27482), (63, 6, 7399, 8, 7399), (23, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C9_40_23_35 : Cl 9 40 50 23 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 35 i) _ _ c9_40_23_35_0) (by decide +kernel)

private def c9_40_23_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8000000000000000000000000000000000000000 8100000000000000000000000000000000000000 (Fd g9 50 23 45) 349 0 [(26, 1076, 503316, 1080, 503316), (24, 877, 461601, 881, 464450), (22, 708, 421302, 712, 424423), (25, 566, 382293, 570, 382293), (21, 422, 337510, 425, 337510), (20, 314, 289738, 317, 289738), (18, 226, 246723, 229, 246723), (20, 159, 196608, 162, 196608), (18, 100, 142637, 103, 142637), (19, 61, 91022, 64, 94663), (26, 34, 49807, 37, 52428), (44, 14, 18289, 17, 19813), (66, 2, 3024, 4, 3024)] = true := by
  decide +kernel

private theorem C9_40_23_45 : Cl 9 40 50 23 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 23 45 i) _ _ c9_40_23_45_0) (by decide +kernel)

private def c9_40_24_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4000000000000000000000000000000000000000 4100000000000000000000000000000000000000 (Fd g9 50 24 5) 320 0 [(22, 1002, 505563, 1007, 505563), (21, 832, 468582, 837, 468582), (22, 683, 430665, 688, 430665), (22, 539, 386974, 544, 386974), (21, 410, 344064, 414, 344064), (20, 300, 293187, 305, 296636), (18, 211, 246723, 215, 246723), (19, 144, 192967, 148, 192967), (22, 89, 131072, 92, 131072), (21, 46, 75366, 49, 75366), (31, 22, 32768, 25, 34952), (47, 7, 9972, 9, 9972), (34, 1, 3971, 2, 1985)] = true := by
  decide +kernel

private theorem C9_40_24_5 : Cl 9 40 50 24 5 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 5 i) _ _ c9_40_24_5_0) (by decide +kernel)

private def c9_40_24_15_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4600000000000000000000000000000000000000 4700000000000000000000000000000000000000 (Fd g9 50 24 15) 325 0 [(24, 1016, 504342, 1021, 504342), (23, 832, 464709, 836, 461730), (22, 670, 424423, 674, 424423), (21, 528, 383385, 532, 380108), (20, 406, 341477, 410, 341477), (21, 303, 294912, 307, 294912), (18, 209, 242868, 213, 242868), (17, 143, 192512, 147, 192512), (18, 94, 142637, 97, 142637), (19, 56, 91022, 59, 91022), (24, 30, 48439, 33, 51289), (33, 13, 20480, 15, 20480), (65, 3, 5120, 5, 4096)] = true := by
  decide +kernel

private theorem C9_40_24_15 : Cl 9 40 50 24 15 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 15 i) _ _ c9_40_24_15_0) (by decide +kernel)

private def c9_40_24_25_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fd g9 50 24 25) 321 0 [(23, 1004, 503435, 1009, 503435), (23, 827, 464709, 832, 464709), (22, 665, 424423, 670, 424423), (22, 523, 380732, 528, 380732), (21, 396, 337510, 400, 337510), (20, 288, 286288, 293, 289738), (18, 201, 239013, 205, 239013), (18, 136, 185042, 140, 188897), (20, 86, 131072, 89, 131072), (18, 47, 80956, 50, 80956), (21, 26, 45875, 28, 45875), (37, 12, 18204, 14, 18204), (58, 3, 4599, 4, 3449)] = true := by
  decide +kernel

private theorem C9_40_24_25 : Cl 9 40 50 24 25 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 25 i) _ _ c9_40_24_25_0) (by decide +kernel)

private def c9_40_24_35_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4800000000000000000000000000000000000000 4900000000000000000000000000000000000000 (Fd g9 50 24 35) 326 0 [(22, 1018, 505563, 1022, 505563), (20, 849, 469099, 853, 469099), (22, 706, 433785, 710, 430665), (23, 561, 390237, 565, 390237), (20, 425, 348375, 429, 348375), (22, 319, 299593, 323, 299593), (20, 219, 244897, 223, 244897), (18, 145, 192752, 148, 192752), (16, 93, 144179, 96, 144179), (22, 58, 90502, 61, 90502), (24, 29, 48439, 31, 45590), (45, 12, 16384, 14, 16384), (52, 2, 3855, 3, 2570)] = true := by
  decide +kernel

private theorem C9_40_24_35 : Cl 9 40 50 24 35 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 35 i) _ _ c9_40_24_35_0) (by decide +kernel)

private def c9_40_24_45_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4400000000000000000000000000000000000000 4500000000000000000000000000000000000000 (Fd g9 50 24 45) 323 0 [(24, 1006, 501492, 1011, 504342), (28, 821, 456324, 827, 458752), (19, 627, 411420, 632, 415061), (21, 507, 373555, 512, 376832), (22, 387, 330800, 392, 333921), (18, 277, 285274, 281, 285274), (18, 199, 235158, 203, 235158), (18, 135, 185042, 138, 181187), (18, 85, 131072, 88, 131072), (21, 50, 81920, 53, 81920), (21, 24, 39321, 27, 42598), (44, 11, 15240, 14, 16765), (51, 2, 3932, 3, 2621)] = true := by
  decide +kernel

private theorem C9_40_24_45 : Cl 9 40 50 24 45 :=
  Cl_d e9 (by decide +kernel)
    (run_sound (fun i => Fa2 e9 50 24 45 i) _ _ c9_40_24_45_0) (by decide +kernel)

theorem r9_40 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 39 ≤ pr 9 a d)
    (h2 : pr 9 a d < 10 ^ 40) : ¬ IsPalindrome (pr 9 a d) := by
  refine fin_sound (L := 40) (by decide) hm9 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 50 = 5 ∨ d % 50 = 15 ∨ d % 50 = 25 ∨ d % 50 = 35 ∨ d % 50 = 45 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;>
    rcases hv with hv | hv | hv | hv | hv <;> rw [hu, hv]
  · exact C9_40_1_5
  · exact C9_40_1_15
  · exact C9_40_1_25
  · exact C9_40_1_35
  · exact C9_40_1_45
  · exact C9_40_2_5
  · exact C9_40_2_15
  · exact C9_40_2_25
  · exact C9_40_2_35
  · exact C9_40_2_45
  · exact C9_40_3_5
  · exact C9_40_3_15
  · exact C9_40_3_25
  · exact C9_40_3_35
  · exact C9_40_3_45
  · exact C9_40_4_5
  · exact C9_40_4_15
  · exact C9_40_4_25
  · exact C9_40_4_35
  · exact C9_40_4_45
  · exact C9_40_6_5
  · exact C9_40_6_15
  · exact C9_40_6_25
  · exact C9_40_6_35
  · exact C9_40_6_45
  · exact C9_40_7_5
  · exact C9_40_7_15
  · exact C9_40_7_25
  · exact C9_40_7_35
  · exact C9_40_7_45
  · exact C9_40_8_5
  · exact C9_40_8_15
  · exact C9_40_8_25
  · exact C9_40_8_35
  · exact C9_40_8_45
  · exact C9_40_9_5
  · exact C9_40_9_15
  · exact C9_40_9_25
  · exact C9_40_9_35
  · exact C9_40_9_45
  · exact C9_40_11_5
  · exact C9_40_11_15
  · exact C9_40_11_25
  · exact C9_40_11_35
  · exact C9_40_11_45
  · exact C9_40_12_5
  · exact C9_40_12_15
  · exact C9_40_12_25
  · exact C9_40_12_35
  · exact C9_40_12_45
  · exact C9_40_13_5
  · exact C9_40_13_15
  · exact C9_40_13_25
  · exact C9_40_13_35
  · exact C9_40_13_45
  · exact C9_40_14_5
  · exact C9_40_14_15
  · exact C9_40_14_25
  · exact C9_40_14_35
  · exact C9_40_14_45
  · exact C9_40_16_5
  · exact C9_40_16_15
  · exact C9_40_16_25
  · exact C9_40_16_35
  · exact C9_40_16_45
  · exact C9_40_17_5
  · exact C9_40_17_15
  · exact C9_40_17_25
  · exact C9_40_17_35
  · exact C9_40_17_45
  · exact C9_40_18_5
  · exact C9_40_18_15
  · exact C9_40_18_25
  · exact C9_40_18_35
  · exact C9_40_18_45
  · exact C9_40_19_5
  · exact C9_40_19_15
  · exact C9_40_19_25
  · exact C9_40_19_35
  · exact C9_40_19_45
  · exact C9_40_21_5
  · exact C9_40_21_15
  · exact C9_40_21_25
  · exact C9_40_21_35
  · exact C9_40_21_45
  · exact C9_40_22_5
  · exact C9_40_22_15
  · exact C9_40_22_25
  · exact C9_40_22_35
  · exact C9_40_22_45
  · exact C9_40_23_5
  · exact C9_40_23_15
  · exact C9_40_23_25
  · exact C9_40_23_35
  · exact C9_40_23_45
  · exact C9_40_24_5
  · exact C9_40_24_15
  · exact C9_40_24_25
  · exact C9_40_24_35
  · exact C9_40_24_45

def g10 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))

theorem e10 (a d : ℕ) : g10 a d = pr 10 a d := by
  change _ = ((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

theorem hm10 : Hm 10 10 := by
  unfold Hm
  decide +kernel

private def c10_40_1_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 1 5) 384 0 [(2, 642, 12845056, 643, 12845056), (2, 413, 1245184, 414, 1245184), (3, 380, 589824, 382, 622592), (3, 356, 393216, 356, 360448), (6, 339, 262144, 340, 249036), (9, 316, 163840, 318, 172032), (14, 293, 120989, 295, 120989), (15, 268, 93622, 270, 98304), (18, 247, 80956, 248, 77101), (44, 225, 65536, 226, 65536), (34, 181, 55606, 183, 57592), (14, 152, 50412, 154, 55453), (43, 141, 48371, 143, 49932), (72, 109, 43382, 111, 44306), (69, 61, 39514, 63, 40478), (36, 20, 37449, 21, 37449)] = true := by
  decide +kernel

private theorem C10_40_1_5 : Cl 10 40 10 1 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 1 5 i) _ _ c10_40_1_5_0) (by decide +kernel)

private def c10_40_2_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 2 5) 367 0 [(2, 564, 9306112, 566, 9371648), (2, 391, 1114112, 392, 1114112), (4, 360, 524288, 362, 524288), (8, 330, 271506, 332, 262144), (8, 299, 159158, 301, 159158), (12, 280, 125114, 281, 119156), (15, 258, 98304, 259, 93622), (15, 236, 79579, 238, 79579), (24, 218, 71234, 219, 68385), (37, 192, 60074, 194, 60074), (72, 158, 50767, 160, 50767), (78, 103, 43406, 105, 43406), (86, 51, 38550, 53, 38550), (4, 1, 43690, 3, 43690)] = true := by
  decide +kernel

private theorem C10_40_2_5 : Cl 10 40 10 2 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 2 5 i) _ _ c10_40_2_5_0) (by decide +kernel)

private def c10_40_3_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 3 5) 367 0 [(2, 539, 7798784, 541, 7864320), (2, 390, 1114112, 391, 1114112), (2, 361, 655360, 362, 655360), (4, 343, 393216, 345, 393216), (8, 320, 224694, 322, 224694), (7, 293, 152917, 296, 163840), (12, 277, 119156, 279, 119156), (14, 256, 95783, 258, 95783), (15, 236, 79579, 238, 84260), (24, 218, 71234, 219, 68385), (37, 192, 60074, 194, 60074), (72, 158, 50767, 160, 50767), (47, 103, 44165, 105, 45590), (77, 71, 40528, 73, 40528), (44, 24, 38102, 25, 36578)] = true := by
  decide +kernel

private theorem C10_40_3_5 : Cl 10 40 10 3 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 3 5 i) _ _ c10_40_3_5_0) (by decide +kernel)

private def c10_40_4_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 4 5) 384 0 [(2, 550, 7143424, 551, 7208960), (2, 410, 1179648, 411, 1179648), (4, 378, 546133, 380, 524288), (5, 348, 294912, 350, 311296), (9, 326, 196608, 327, 188416), (15, 299, 126390, 302, 131072), (18, 271, 96376, 273, 96376), (26, 245, 76021, 247, 76021), (40, 215, 63855, 216, 62175), (31, 177, 56797, 178, 54613), (27, 151, 52932, 152, 50412), (43, 130, 48371, 131, 46811), (56, 99, 44087, 100, 42896), (61, 62, 40413, 63, 39321), (45, 25, 37236, 26, 37236)] = true := by
  decide +kernel

private theorem C10_40_4_5 : Cl 10 40 10 4 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 4 5 i) _ _ c10_40_4_5_0) (by decide +kernel)

private def c10_40_6_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 6 5) 384 0 [(2, 526, 5832704, 527, 5832704), (2, 409, 1179648, 409, 1114112), (3, 378, 589824, 380, 589824), (3, 355, 393216, 355, 360448), (6, 337, 249036, 339, 249036), (6, 316, 183500, 317, 170393), (16, 299, 126702, 301, 126702), (15, 269, 93622, 271, 98304), (18, 248, 80956, 249, 80956), (46, 226, 65536, 227, 65536), (40, 180, 55453, 182, 55453), (26, 147, 52428, 148, 49807), (39, 127, 48289, 128, 46565), (56, 99, 44087, 100, 42896), (68, 62, 40104, 63, 40104), (38, 21, 37196, 22, 37196)] = true := by
  decide +kernel

private theorem C10_40_6_5 : Cl 10 40 10 6 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 6 5 i) _ _ c10_40_6_5_0) (by decide +kernel)

private def c10_40_7_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 7 5) 367 0 [(2, 491, 5046272, 492, 5046272), (2, 387, 1048576, 388, 1048576), (3, 358, 524288, 360, 557056), (4, 335, 327680, 337, 327680), (5, 316, 229376, 318, 229376), (9, 299, 163840, 301, 163840), (14, 277, 115948, 279, 115948), (14, 253, 95783, 254, 90742), (26, 233, 76021, 235, 76021), (34, 203, 63550, 205, 63550), (64, 170, 53052, 172, 53052), (59, 119, 46327, 121, 46327), (63, 77, 41224, 79, 41224), (68, 38, 38147, 40, 38147)] = true := by
  decide +kernel

private theorem C10_40_7_5 : Cl 10 40 10 7 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 7 5 i) _ _ c10_40_7_5_0) (by decide +kernel)

private def c10_40_8_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 8 5) 367 0 [(2, 483, 4653056, 485, 4718592), (2, 386, 1048576, 387, 1048576), (3, 358, 557056, 360, 557056), (5, 334, 311296, 337, 327680), (9, 312, 196608, 314, 196608), (14, 285, 126030, 288, 131072), (18, 259, 96376, 261, 96376), (26, 233, 76021, 235, 76021), (34, 203, 63550, 205, 63550), (64, 170, 53052, 172, 53052), (47, 119, 47014, 121, 47014), (90, 85, 41236, 87, 41236), (53, 29, 37809, 31, 37809)] = true := by
  decide +kernel

private theorem C10_40_8_5 : Cl 10 40 10 8 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 8 5 i) _ _ c10_40_8_5_0) (by decide +kernel)

private def c10_40_9_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 9 5) 384 0 [(2, 502, 4521984, 503, 4587520), (2, 406, 1048576, 407, 1114112), (4, 376, 524288, 378, 524288), (5, 347, 294912, 349, 311296), (8, 325, 196608, 327, 196608), (14, 302, 131072, 303, 131072), (15, 274, 98304, 276, 102985), (14, 252, 85700, 253, 85700), (18, 234, 73246, 235, 73246), (40, 214, 63855, 215, 62175), (26, 176, 57671, 177, 55050), (40, 154, 52092, 155, 50412), (47, 123, 47014, 124, 45590), (57, 90, 43300, 91, 42130), (80, 53, 38989, 54, 38160), (12, 6, 35746, 7, 35746)] = true := by
  decide +kernel

private theorem C10_40_9_5 : Cl 10 40 10 9 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 9 5 i) _ _ c10_40_9_5_0) (by decide +kernel)

private def c10_40_11_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 11 5) 384 0 [(2, 491, 3997696, 492, 3997696), (2, 405, 1048576, 405, 1048576), (3, 376, 557056, 377, 557056), (5, 352, 327680, 354, 327680), (10, 327, 189326, 330, 196608), (14, 299, 126030, 301, 131072), (18, 272, 96376, 274, 96376), (7, 246, 76458, 248, 87381), (22, 237, 71777, 239, 74898), (25, 213, 65536, 214, 65536), (40, 188, 57133, 190, 57133), (44, 154, 51819, 155, 50295), (52, 120, 46260, 121, 44975), (56, 84, 42896, 85, 41704), (63, 48, 39110, 49, 38053), (21, 11, 39321, 12, 36044)] = true := by
  decide +kernel

private theorem C10_40_11_5 : Cl 10 40 10 11 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 11 5 i) _ _ c10_40_11_5_0) (by decide +kernel)

private def c10_40_12_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 12 5) 367 0 [(2, 462, 3604480, 463, 3604480), (2, 383, 983040, 384, 983040), (3, 356, 524288, 358, 524288), (4, 334, 327680, 336, 327680), (6, 315, 222822, 317, 222822), (7, 296, 163840, 297, 152917), (11, 279, 124518, 281, 124518), (24, 258, 91180, 260, 91180), (28, 225, 70390, 227, 70390), (27, 195, 63015, 197, 63015), (64, 169, 53052, 171, 53052), (64, 118, 45771, 120, 45771), (108, 73, 39811, 75, 39811), (17, 8, 36864, 10, 36864)] = true := by
  decide +kernel

private theorem C10_40_12_5 : Cl 10 40 10 12 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 12 5 i) _ _ c10_40_12_5_0) (by decide +kernel)

private def c10_40_13_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 13 5) 367 0 [(2, 458, 3407872, 459, 3407872), (2, 383, 983040, 384, 983040), (3, 356, 524288, 358, 524288), (4, 334, 327680, 336, 327680), (6, 315, 222822, 317, 222822), (9, 295, 147456, 297, 155648), (12, 275, 119156, 276, 113198), (15, 254, 93622, 256, 93622), (22, 233, 78019, 235, 78019), (40, 207, 63855, 209, 63855), (33, 168, 55296, 170, 55296), (43, 141, 49932, 143, 49932), (96, 108, 43460, 110, 43460), (56, 45, 38130, 47, 39321), (24, 12, 37042, 14, 37042)] = true := by
  decide +kernel

private theorem C10_40_13_5 : Cl 10 40 10 13 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 13 5 i) _ _ c10_40_13_5_0) (by decide +kernel)

private def c10_40_14_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 14 5) 384 0 [(2, 478, 3407872, 479, 3407872), (2, 402, 983040, 403, 983040), (3, 375, 557056, 376, 524288), (5, 352, 327680, 353, 327680), (10, 328, 196608, 330, 196608), (14, 298, 126030, 301, 131072), (18, 272, 96376, 274, 96376), (22, 246, 78019, 247, 78019), (42, 219, 63937, 221, 63937), (45, 179, 55109, 180, 53620), (43, 142, 49932, 143, 48371), (35, 110, 46260, 111, 44333), (56, 86, 42896, 87, 41704), (64, 50, 39529, 51, 38489), (23, 12, 38725, 13, 35746)] = true := by
  decide +kernel

private theorem C10_40_14_5 : Cl 10 40 10 14 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 14 5 i) _ _ c10_40_14_5_0) (by decide +kernel)

private def c10_40_16_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 16 5) 384 0 [(2, 471, 3145728, 472, 3145728), (2, 401, 983040, 401, 917504), (3, 374, 557056, 375, 524288), (4, 351, 327680, 353, 349525), (6, 332, 235929, 333, 222822), (9, 312, 163840, 313, 155648), (14, 290, 115948, 292, 115948), (14, 266, 95783, 267, 90742), (15, 246, 79579, 247, 79579), (26, 228, 70778, 229, 68157), (40, 200, 58814, 202, 60494), (27, 164, 52932, 166, 55453), (43, 142, 48371, 144, 49932), (39, 110, 44840, 112, 46565), (23, 83, 41704, 85, 44683), (74, 68, 39501, 70, 40398), (5, 24, 32768, 25, 49152), (35, 20, 36623, 22, 38550), (3, 1, 32768, 2, 32768)] = true := by
  decide +kernel

private theorem C10_40_16_5 : Cl 10 40 10 16 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 16 5 i) _ _ c10_40_16_5_0) (by decide +kernel)

private def c10_40_17_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 17 5) 367 0 [(2, 444, 2818048, 445, 2818048), (2, 380, 917504, 381, 917504), (4, 354, 458752, 356, 458752), (6, 327, 262144, 329, 262144), (7, 304, 185685, 306, 185685), (13, 284, 125610, 287, 131072), (18, 260, 96376, 262, 96376), (22, 234, 78019, 236, 78019), (36, 208, 63663, 210, 65536), (41, 173, 55705, 175, 55705), (27, 138, 50412, 140, 50412), (59, 118, 46327, 120, 46327), (92, 76, 40329, 78, 40329), (38, 20, 37196, 22, 37196)] = true := by
  decide +kernel

private theorem C10_40_17_5 : Cl 10 40 10 17 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 17 5 i) _ _ c10_40_17_5_0) (by decide +kernel)

private def c10_40_18_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 18 5) 367 0 [(2, 441, 2686976, 443, 2752512), (2, 379, 917504, 380, 917504), (3, 354, 491520, 356, 524288), (4, 333, 327680, 334, 305834), (10, 314, 196608, 316, 196608), (13, 284, 125610, 287, 131072), (15, 260, 98304, 262, 98304), (35, 237, 75173, 239, 75173), (49, 197, 60074, 199, 60074), (52, 153, 51400, 155, 51400), (65, 112, 45056, 114, 45056), (90, 68, 39763, 70, 39763), (27, 14, 37809, 15, 35288)] = true := by
  decide +kernel

private theorem C10_40_18_5 : Cl 10 40 10 18 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 18 5 i) _ _ c10_40_18_5_0) (by decide +kernel)

private def c10_40_19_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 19 5) 384 0 [(2, 462, 2752512, 463, 2752512), (2, 399, 983040, 399, 917504), (3, 373, 524288, 374, 524288), (5, 350, 311296, 352, 311296), (10, 326, 189326, 329, 196608), (15, 298, 126390, 300, 126390), (17, 270, 94208, 272, 98304), (15, 246, 79579, 247, 79579), (22, 228, 71777, 229, 68656), (41, 204, 60620, 206, 60620), (36, 167, 54301, 168, 52428), (35, 138, 50115, 139, 48188), (51, 112, 45875, 113, 44564), (66, 77, 41338, 78, 40329), (64, 36, 38489, 37, 37449)] = true := by
  decide +kernel

private theorem C10_40_19_5 : Cl 10 40 10 19 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 19 5 i) _ _ c10_40_19_5_0) (by decide +kernel)

private def c10_40_21_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 21 5) 384 0 [(2, 457, 2555904, 458, 2555904), (2, 397, 917504, 398, 917504), (4, 371, 480597, 373, 480597), (8, 343, 252781, 346, 262144), (10, 313, 160199, 315, 160199), (10, 290, 123790, 291, 116508), (15, 272, 98304, 273, 98304), (21, 250, 81920, 251, 78643), (50, 223, 64198, 225, 64198), (31, 175, 54613, 177, 56797), (27, 149, 50412, 151, 52932), (7, 128, 43690, 130, 54613), (51, 123, 45875, 125, 47185), (15, 87, 42130, 89, 46811), (74, 77, 40398, 79, 41296), (29, 31, 37449, 33, 39789), (23, 14, 35746, 16, 38725), (5, 2, 32768, 3, 32768)] = true := by
  decide +kernel

private theorem C10_40_21_5 : Cl 10 40 10 21 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 21 5 i) _ _ c10_40_21_5_0) (by decide +kernel)

private def c10_40_22_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 22 5) 366 0 [(2, 431, 2293760, 433, 2359296), (2, 377, 917504, 378, 917504), (4, 351, 436906, 354, 458752), (6, 326, 262144, 328, 262144), (6, 303, 183500, 305, 183500), (15, 286, 126390, 289, 131072), (16, 258, 96119, 260, 96119), (22, 235, 78019, 237, 78019), (39, 208, 63811, 211, 65536), (45, 171, 55109, 173, 55109), (47, 133, 48439, 135, 48439), (72, 99, 43382, 101, 43382), (75, 51, 38967, 53, 38967), (15, 7, 37449, 9, 37449)] = true := by
  decide +kernel

private theorem C10_40_22_5 : Cl 10 40 10 22 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 22 5 i) _ _ c10_40_22_5_0) (by decide +kernel)

private def c10_40_23_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fa g10 10 23 5) 366 0 [(2, 429, 2228224, 430, 2228224), (2, 376, 851968, 377, 851968), (4, 352, 458752, 354, 458752), (6, 326, 262144, 328, 262144), (8, 303, 177883, 305, 177883), (12, 282, 125114, 284, 125114), (17, 260, 98304, 261, 94208), (15, 235, 79579, 237, 79579), (46, 216, 65536, 218, 65536), (45, 171, 55109, 173, 55109), (47, 133, 48439, 135, 48439), (72, 99, 43382, 101, 43382), (75, 51, 38967, 53, 38967), (15, 7, 37449, 9, 37449)] = true := by
  decide +kernel

private theorem C10_40_23_5 : Cl 10 40 10 23 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 23 5 i) _ _ c10_40_23_5_0) (by decide +kernel)

private def c10_40_24_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fa g10 10 24 5) 384 0 [(2, 450, 2293760, 451, 2293760), (2, 395, 851968, 396, 851968), (4, 370, 480597, 372, 458752), (6, 343, 275251, 345, 262144), (8, 320, 187245, 321, 177883), (13, 298, 125610, 300, 131072), (20, 273, 96579, 275, 96579), (20, 244, 75883, 246, 79333), (39, 221, 65536, 222, 65536), (34, 182, 55606, 184, 57592), (15, 153, 51492, 155, 56173), (39, 141, 48289, 143, 50014), (62, 112, 44048, 114, 45123), (61, 70, 40413, 72, 41506), (7, 33, 32768, 34, 43690), (31, 28, 37137, 30, 39321), (7, 11, 32768, 12, 43690), (9, 7, 32768, 8, 40960), (5, 2, 32768, 3, 32768)] = true := by
  decide +kernel

private theorem C10_40_24_5 : Cl 10 40 10 24 5 :=
  Cl_a e10 (by decide +kernel)
    (run_sound (fun i => Fa1 e10 10 24 5 i) _ _ c10_40_24_5_0) (by decide +kernel)

theorem r10_40 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 39 ≤ pr 10 a d)
    (h2 : pr 10 a d < 10 ^ 40) : ¬ IsPalindrome (pr 10 a d) := by
  refine fin_sound (L := 40) (by decide) hm10 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 10 = 5 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;> rw [hu, hv]
  · exact C10_40_1_5
  · exact C10_40_2_5
  · exact C10_40_3_5
  · exact C10_40_4_5
  · exact C10_40_6_5
  · exact C10_40_7_5
  · exact C10_40_8_5
  · exact C10_40_9_5
  · exact C10_40_11_5
  · exact C10_40_12_5
  · exact C10_40_13_5
  · exact C10_40_14_5
  · exact C10_40_16_5
  · exact C10_40_17_5
  · exact C10_40_18_5
  · exact C10_40_19_5
  · exact C10_40_21_5
  · exact C10_40_22_5
  · exact C10_40_23_5
  · exact C10_40_24_5

def g11 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))

theorem e11 (a d : ℕ) : g11 a d = pr 11 a d := by
  change _ = (((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

theorem hm11 : Hm 11 10 := by
  unfold Hm
  decide +kernel

private def c11_40_1_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6700000000000000000000000000000000000000 6800000000000000000000000000000000000000 (Fd g11 10 1 5) 212 0 [(24, 165, 122523, 167, 125373), (21, 120, 108134, 122, 111411), (15, 86, 98304, 87, 98304), (12, 64, 89367, 65, 89367), (17, 48, 73728, 49, 73728), (17, 29, 57344, 30, 57344), (14, 15, 40329, 16, 40329), (18, 7, 19275, 8, 19275), (28, 2, 4854, 3, 4854), (46, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_1_5 : Cl 11 40 10 1 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 1 5 i) _ _ c11_40_1_5_0) (by decide +kernel)

private def c11_40_2_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8400000000000000000000000000000000000000 8500000000000000000000000000000000000000 (Fd g11 10 2 5) 203 0 [(24, 169, 125373, 170, 122523), (19, 124, 112867, 125, 109226), (24, 92, 96879, 93, 94029), (22, 57, 78019, 58, 78019), (18, 31, 57825, 32, 53970), (14, 16, 40329, 17, 40329), (15, 8, 23405, 9, 23405), (27, 3, 7561, 4, 7561), (40, 0, 1680, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_2_5 : Cl 11 40 10 2 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 2 5 i) _ _ c11_40_2_5_0) (by decide +kernel)

private def c11_40_3_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2700000000000000000000000000000000000000 2800000000000000000000000000000000000000 (Fd g11 10 3 5) 174 0 [(21, 152, 124518, 154, 124518), (16, 113, 113595, 114, 109226), (21, 86, 98304, 87, 98304), (11, 55, 85196, 56, 85196), (18, 40, 69391, 42, 69391), (13, 22, 54613, 23, 49152), (15, 12, 32768, 13, 32768), (17, 5, 16384, 6, 16384), (42, 1, 3196, 2, 1598)] = true := by
  decide +kernel

private theorem C11_40_3_5 : Cl 11 40 10 3 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 3 5 i) _ _ c11_40_3_5_0) (by decide +kernel)

private def c11_40_4_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4000000000000000000000000000000000000000 4100000000000000000000000000000000000000 (Fd g11 10 4 5) 176 0 [(19, 158, 127431, 159, 123790), (15, 122, 117028, 123, 112347), (20, 96, 103477, 97, 100028), (20, 65, 86231, 66, 82782), (21, 39, 65536, 40, 65536), (15, 18, 42130, 20, 46811), (7, 8, 21845, 10, 32768), (22, 5, 12483, 7, 15603), (37, 1, 3640, 2, 1820)] = true := by
  decide +kernel

private theorem C11_40_4_5 : Cl 11 40 10 4 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 4 5 i) _ _ c11_40_4_5_0) (by decide +kernel)

private def c11_40_6_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6500000000000000000000000000000000000000 6600000000000000000000000000000000000000 (Fd g11 10 6 5) 177 0 [(24, 165, 125373, 166, 122523), (21, 120, 111411, 121, 108134), (18, 85, 96376, 86, 96376), (17, 59, 81920, 60, 81920), (20, 38, 65536, 39, 62086), (12, 19, 47662, 20, 47662), (20, 10, 24144, 12, 27594), (25, 3, 8192, 4, 8192), (20, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_6_5 : Cl 11 40 10 6 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 6 5 i) _ _ c11_40_6_5_0) (by decide +kernel)

private def c11_40_7_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8600000000000000000000000000000000000000 8700000000000000000000000000000000000000 (Fd g11 10 7 5) 179 0 [(23, 169, 125114, 170, 122135), (17, 126, 114688, 127, 110592), (23, 97, 98304, 98, 98304), (18, 63, 84811, 64, 84811), (21, 40, 65536, 41, 65536), (15, 19, 42130, 21, 46811), (14, 10, 30247, 11, 30247), (26, 4, 10485, 5, 10485), (22, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_7_5 : Cl 11 40 10 7 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 7 5 i) _ _ c11_40_7_5_0) (by decide +kernel)

private def c11_40_8_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2900000000000000000000000000000000000000 3000000000000000000000000000000000000000 (Fd g11 10 8 5) 159 0 [(18, 153, 127216, 154, 123361), (20, 119, 113825, 120, 110376), (19, 85, 98304, 86, 98304), (14, 57, 85700, 58, 85700), (23, 39, 65536, 40, 65536), (18, 16, 38550, 18, 42405), (14, 6, 20164, 7, 20164), (22, 2, 6241, 3, 6241), (11, 0, 6553, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_8_5 : Cl 11 40 10 8 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 8 5 i) _ _ c11_40_8_5_0) (by decide +kernel)

private def c11_40_9_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4800000000000000000000000000000000000000 4900000000000000000000000000000000000000 (Fd g11 10 9 5) 165 0 [(22, 160, 124830, 161, 121709), (16, 119, 113595, 120, 113595), (13, 92, 103765, 93, 103765), (15, 72, 93622, 73, 93622), (18, 51, 77101, 52, 77101), (15, 30, 60854, 31, 56173), (14, 17, 45371, 18, 45371), (15, 8, 23405, 9, 23405), (21, 3, 9830, 4, 9830), (16, 0, 4369, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_9_5 : Cl 11 40 10 9 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 9 5 i) _ _ c11_40_9_5_0) (by decide +kernel)

private def c11_40_11_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6300000000000000000000000000000000000000 6400000000000000000000000000000000000000 (Fd g11 10 11 5) 166 0 [(22, 164, 124830, 165, 121709), (11, 123, 117964, 124, 117964), (15, 104, 107666, 105, 107666), (16, 80, 96119, 81, 96119), (18, 57, 80956, 58, 80956), (20, 35, 62086, 36, 62086), (14, 17, 45371, 18, 40329), (15, 8, 23405, 9, 23405), (21, 3, 9830, 4, 9830), (14, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_11_5 : Cl 11 40 10 11 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 11 5 i) _ _ c11_40_11_5_0) (by decide +kernel)

private def c11_40_12_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8800000000000000000000000000000000000000 8900000000000000000000000000000000000000 (Fd g11 10 12 5) 170 0 [(22, 169, 124830, 170, 121709), (15, 128, 117028, 129, 112347), (20, 102, 103477, 103, 100028), (20, 71, 86231, 72, 86231), (17, 45, 73728, 46, 69632), (16, 27, 56797, 28, 56797), (11, 14, 39321, 15, 39321), (10, 8, 29127, 9, 29127), (17, 4, 12288, 5, 12288), (22, 1, 3120, 2, 3120)] = true := by
  decide +kernel

private theorem C11_40_12_5 : Cl 11 40 10 12 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 12 5 i) _ _ c11_40_12_5_0) (by decide +kernel)

private def c11_40_13_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2100000000000000000000000000000000000000 2200000000000000000000000000000000000000 (Fd g11 10 13 5) 146 0 [(25, 148, 122880, 150, 122880), (19, 101, 105585, 103, 105585), (19, 71, 91022, 73, 94663), (12, 45, 77451, 46, 77451), (19, 31, 61895, 32, 58254), (9, 14, 49152, 15, 40960), (17, 8, 24576, 9, 24576), (20, 2, 6898, 3, 6898), (6, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_13_5 : Cl 11 40 10 13 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 13 5 i) _ _ c11_40_13_5_0) (by decide +kernel)

private def c11_40_14_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4600000000000000000000000000000000000000 4700000000000000000000000000000000000000 (Fd g11 10 14 5) 157 0 [(24, 159, 122523, 161, 125373), (7, 114, 109226, 116, 120149), (11, 102, 104857, 104, 111411), (22, 84, 93622, 86, 96743), (15, 53, 79579, 54, 79579), (18, 35, 65536, 36, 61680), (12, 18, 47662, 19, 47662), (21, 9, 22937, 11, 26214), (22, 2, 6241, 3, 6241), (5, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_14_5 : Cl 11 40 10 14 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 14 5 i) _ _ c11_40_14_5_0) (by decide +kernel)

private def c11_40_16_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6100000000000000000000000000000000000000 6200000000000000000000000000000000000000 (Fd g11 10 16 5) 159 0 [(24, 163, 122523, 165, 125373), (21, 118, 108134, 120, 111411), (15, 84, 98304, 85, 98304), (18, 62, 84811, 63, 84811), (21, 39, 65536, 40, 65536), (15, 18, 42130, 20, 46811), (14, 9, 30247, 10, 25206), (25, 3, 8192, 4, 8192), (6, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_16_5 : Cl 11 40 10 16 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 16 5 i) _ _ c11_40_16_5_0) (by decide +kernel)

private def c11_40_17_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8000000000000000000000000000000000000000 8100000000000000000000000000000000000000 (Fd g11 10 17 5) 162 0 [(24, 167, 122523, 169, 125373), (19, 122, 109226, 124, 112867), (19, 91, 98304, 92, 98304), (12, 63, 89367, 64, 89367), (20, 47, 72434, 48, 72434), (19, 25, 50972, 26, 47331), (16, 11, 30583, 12, 30583), (22, 4, 12483, 5, 12483), (11, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_17_5 : Cl 11 40 10 17 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 17 5 i) _ _ c11_40_17_5_0) (by decide +kernel)

private def c11_40_18_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2300000000000000000000000000000000000000 2400000000000000000000000000000000000000 (Fd g11 10 18 5) 143 0 [(25, 149, 122880, 151, 122880), (22, 102, 106105, 104, 106105), (23, 67, 86388, 69, 86388), (25, 36, 62805, 38, 62805), (19, 13, 32768, 15, 36408), (13, 4, 16384, 5, 16384), (16, 1, 8738, 2, 4369)] = true := by
  decide +kernel

private theorem C11_40_18_5 : Cl 11 40 10 18 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 18 5 i) _ _ c11_40_18_5_0) (by decide +kernel)

private def c11_40_19_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4400000000000000000000000000000000000000 4500000000000000000000000000000000000000 (Fd g11 10 19 5) 151 0 [(19, 158, 123790, 160, 127431), (15, 122, 112347, 124, 117028), (21, 96, 98304, 98, 101580), (11, 64, 85196, 66, 91750), (18, 49, 73246, 51, 77101), (16, 29, 61166, 30, 56797), (14, 15, 40329, 16, 40329), (15, 7, 23405, 8, 23405), (18, 2, 7710, 3, 7710), (4, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_19_5 : Cl 11 40 10 19 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 19 5 i) _ _ c11_40_19_5_0) (by decide +kernel)

private def c11_40_21_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 6900000000000000000000000000000000000000 7000000000000000000000000000000000000000 (Fd g11 10 21 5) 157 0 [(23, 165, 125114, 166, 122135), (19, 122, 112867, 123, 109226), (24, 90, 96879, 91, 94029), (22, 55, 78019, 56, 74898), (20, 29, 55188, 31, 58637), (19, 13, 32768, 14, 32768), (15, 4, 14043, 5, 14043), (15, 1, 9362, 2, 4681)] = true := by
  decide +kernel

private theorem C11_40_21_5 : Cl 11 40 10 21 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 21 5 i) _ _ c11_40_21_5_0) (by decide +kernel)

private def c11_40_22_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 8200000000000000000000000000000000000000 8300000000000000000000000000000000000000 (Fd g11 10 22 5) 158 0 [(20, 168, 127622, 169, 124173), (21, 130, 114688, 131, 111411), (21, 94, 98304, 95, 98304), (18, 63, 84811, 64, 84811), (22, 40, 65536, 41, 65536), (15, 18, 42130, 20, 46811), (14, 9, 30247, 10, 25206), (23, 3, 8936, 4, 8936), (4, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_22_5 : Cl 11 40 10 22 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 22 5 i) _ _ c11_40_22_5_0) (by decide +kernel)

private def c11_40_23_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 2500000000000000000000000000000000000000 2600000000000000000000000000000000000000 (Fd g11 10 23 5) 140 0 [(25, 150, 122880, 152, 122880), (14, 104, 110907, 105, 105865), (17, 81, 98304, 82, 98304), (12, 56, 89367, 57, 83409), (19, 40, 69176, 42, 72817), (16, 20, 48059, 22, 52428), (14, 9, 30247, 10, 30247), (18, 3, 11565, 4, 11565), (5, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_23_5 : Cl 11 40 10 23 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 23 5 i) _ _ c11_40_23_5_0) (by decide +kernel)

private def c11_40_24_5_0 : run (tst 40 10000000000000000000000000000000000000 1000000000000000000000000000000000000) 4200000000000000000000000000000000000000 4300000000000000000000000000000000000000 (Fd g11 10 24 5) 147 0 [(20, 158, 127622, 159, 124173), (20, 120, 113825, 121, 110376), (22, 86, 96743, 87, 96743), (18, 54, 80956, 55, 77101), (18, 32, 61680, 33, 57825), (14, 16, 45371, 17, 40329), (15, 7, 23405, 8, 23405), (18, 2, 7710, 3, 7710), (2, 1, 0, 1, 0)] = true := by
  decide +kernel

private theorem C11_40_24_5 : Cl 11 40 10 24 5 :=
  Cl_d e11 (by decide +kernel)
    (run_sound (fun i => Fa2 e11 10 24 5 i) _ _ c11_40_24_5_0) (by decide +kernel)

theorem r11_40 {a d : ℕ} (hd10 : d % 10 = 5) (ha5 : a % 5 ≠ 0) (h1 : 10 ^ 39 ≤ pr 11 a d)
    (h2 : pr 11 a d < 10 ^ 40) : ¬ IsPalindrome (pr 11 a d) := by
  refine fin_sound (L := 40) (by decide) hm11 (by decide) ?_ hd10 ha5 h1 h2
  have hu : a % 25 = 1 ∨ a % 25 = 2 ∨ a % 25 = 3 ∨ a % 25 = 4 ∨ a % 25 = 6 ∨ a % 25 = 7 ∨ a % 25 = 8 ∨ a % 25 = 9 ∨ a % 25 = 11 ∨ a % 25 = 12 ∨ a % 25 = 13 ∨ a % 25 = 14 ∨ a % 25 = 16 ∨ a % 25 = 17 ∨ a % 25 = 18 ∨ a % 25 = 19 ∨ a % 25 = 21 ∨ a % 25 = 22 ∨ a % 25 = 23 ∨ a % 25 = 24 := by omega
  have hv : d % 10 = 5 := by omega
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;> rw [hu, hv]
  · exact C11_40_1_5
  · exact C11_40_2_5
  · exact C11_40_3_5
  · exact C11_40_4_5
  · exact C11_40_6_5
  · exact C11_40_7_5
  · exact C11_40_8_5
  · exact C11_40_9_5
  · exact C11_40_11_5
  · exact C11_40_12_5
  · exact C11_40_13_5
  · exact C11_40_14_5
  · exact C11_40_16_5
  · exact C11_40_17_5
  · exact C11_40_18_5
  · exact C11_40_19_5
  · exact C11_40_21_5
  · exact C11_40_22_5
  · exact C11_40_23_5
  · exact C11_40_24_5

def g12 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))

theorem e12 (a d : ℕ) : g12 a d = pr 12 a d := by
  change _ = ((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q12_40 : rect g12 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 2127 88 = true := by
  decide +kernel

theorem r12_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 12 a d)
    (h2 : pr 12 a d < 10 ^ 40) : ¬ IsPalindrome (pr 12 a d) :=
  rect_sound e12 q12_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g13 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))

theorem e13 (a d : ℕ) : g13 a d = pr 13 a d := by
  change _ = (((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q13_40 : rect g13 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 1163 41 = true := by
  decide +kernel

theorem r13_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 13 a d)
    (h2 : pr 13 a d < 10 ^ 40) : ¬ IsPalindrome (pr 13 a d) :=
  rect_sound e13 q13_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g14 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))

theorem e14 (a d : ℕ) : g14 a d = pr 14 a d := by
  change _ = ((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q14_40 : rect g14 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 687 21 = true := by
  decide +kernel

theorem r14_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 14 a d)
    (h2 : pr 14 a d < 10 ^ 40) : ¬ IsPalindrome (pr 14 a d) :=
  rect_sound e14 q14_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g15 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))

theorem e15 (a d : ℕ) : g15 a d = pr 15 a d := by
  change _ = (((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q15_40 : rect g15 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 429 12 = true := by
  decide +kernel

theorem r15_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 15 a d)
    (h2 : pr 15 a d < 10 ^ 40) : ¬ IsPalindrome (pr 15 a d) :=
  rect_sound e15 q15_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g16 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))

theorem e16 (a d : ℕ) : g16 a d = pr 16 a d := by
  change _ = ((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q16_40 : rect g16 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 279 7 = true := by
  decide +kernel

theorem r16_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 16 a d)
    (h2 : pr 16 a d < 10 ^ 40) : ¬ IsPalindrome (pr 16 a d) :=
  rect_sound e16 q16_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g17 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))

theorem e17 (a d : ℕ) : g17 a d = pr 17 a d := by
  change _ = (((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q17_40 : rect g17 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 186 5 = true := by
  decide +kernel

theorem r17_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 17 a d)
    (h2 : pr 17 a d < 10 ^ 40) : ¬ IsPalindrome (pr 17 a d) :=
  rect_sound e17 q17_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g18 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))

theorem e18 (a d : ℕ) : g18 a d = pr 18 a d := by
  change _ = ((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q18_40 : rect g18 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 126 3 = true := by
  decide +kernel

theorem r18_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 18 a d)
    (h2 : pr 18 a d < 10 ^ 40) : ¬ IsPalindrome (pr 18 a d) :=
  rect_sound e18 q18_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g19 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))

theorem e19 (a d : ℕ) : g19 a d = pr 19 a d := by
  change _ = (((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q19_40 : rect g19 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 85 2 = true := by
  decide +kernel

theorem r19_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 19 a d)
    (h2 : pr 19 a d < 10 ^ 40) : ¬ IsPalindrome (pr 19 a d) :=
  rect_sound e19 q19_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g20 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))

theorem e20 (a d : ℕ) : g20 a d = pr 20 a d := by
  change _ = ((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q20_40 : rect g20 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 56 2 = true := by
  decide +kernel

theorem r20_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 20 a d)
    (h2 : pr 20 a d < 10 ^ 40) : ¬ IsPalindrome (pr 20 a d) :=
  rect_sound e20 q20_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g21 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))) (Nat.add a (Nat.mul 20 d))

theorem e21 (a d : ℕ) : g21 a d = pr 21 a d := by
  change _ = (((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q21_40 : rect g21 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 36 1 = true := by
  decide +kernel

theorem r21_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 21 a d)
    (h2 : pr 21 a d < 10 ^ 40) : ¬ IsPalindrome (pr 21 a d) :=
  rect_sound e21 q21_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g22 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))) (Nat.add a (Nat.mul 20 d))) (Nat.add a (Nat.mul 21 d))

theorem e22 (a d : ℕ) : g22 a d = pr 22 a d := by
  change _ = ((((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d)) * (a + 21 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q22_40 : rect g22 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 21 1 = true := by
  decide +kernel

theorem r22_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 22 a d)
    (h2 : pr 22 a d < 10 ^ 40) : ¬ IsPalindrome (pr 22 a d) :=
  rect_sound e22 q22_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g23 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))) (Nat.add a (Nat.mul 20 d))) (Nat.add a (Nat.mul 21 d))) (Nat.add a (Nat.mul 22 d))

theorem e23 (a d : ℕ) : g23 a d = pr 23 a d := by
  change _ = (((((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d)) * (a + 21 * d)) * (a + 22 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q23_40 : rect g23 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 10 1 = true := by
  decide +kernel

theorem r23_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 23 a d)
    (h2 : pr 23 a d < 10 ^ 40) : ¬ IsPalindrome (pr 23 a d) :=
  rect_sound e23 q23_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

def g24 (a d : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (a) (Nat.add a (Nat.mul 1 d))) (Nat.add a (Nat.mul 2 d))) (Nat.add a (Nat.mul 3 d))) (Nat.add a (Nat.mul 4 d))) (Nat.add a (Nat.mul 5 d))) (Nat.add a (Nat.mul 6 d))) (Nat.add a (Nat.mul 7 d))) (Nat.add a (Nat.mul 8 d))) (Nat.add a (Nat.mul 9 d))) (Nat.add a (Nat.mul 10 d))) (Nat.add a (Nat.mul 11 d))) (Nat.add a (Nat.mul 12 d))) (Nat.add a (Nat.mul 13 d))) (Nat.add a (Nat.mul 14 d))) (Nat.add a (Nat.mul 15 d))) (Nat.add a (Nat.mul 16 d))) (Nat.add a (Nat.mul 17 d))) (Nat.add a (Nat.mul 18 d))) (Nat.add a (Nat.mul 19 d))) (Nat.add a (Nat.mul 20 d))) (Nat.add a (Nat.mul 21 d))) (Nat.add a (Nat.mul 22 d))) (Nat.add a (Nat.mul 23 d))

theorem e24 (a d : ℕ) : g24 a d = pr 24 a d := by
  change _ = ((((((((((((((((((((((((1 * (a + 0 * d)) * (a + 1 * d)) * (a + 2 * d)) * (a + 3 * d)) * (a + 4 * d)) * (a + 5 * d)) * (a + 6 * d)) * (a + 7 * d)) * (a + 8 * d)) * (a + 9 * d)) * (a + 10 * d)) * (a + 11 * d)) * (a + 12 * d)) * (a + 13 * d)) * (a + 14 * d)) * (a + 15 * d)) * (a + 16 * d)) * (a + 17 * d)) * (a + 18 * d)) * (a + 19 * d)) * (a + 20 * d)) * (a + 21 * d)) * (a + 22 * d)) * (a + 23 * d))
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rfl

private def q24_40 : rect g24 40 1000000000000000000000000000000000000000 10000000000000000000000000000000000000000 10000000000000000000000000000000000000 1000000000000000000000000000000000000 3 1 = true := by
  decide +kernel

theorem r24_40 {a d : ℕ} (ha : 1 ≤ a) (hd10 : d % 10 = 5) (h1 : 10 ^ 39 ≤ pr 24 a d)
    (h2 : pr 24 a d < 10 ^ 40) : ¬ IsPalindrome (pr 24 a d) :=
  rect_sound e24 q24_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ha hd10 h1 h2

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro n a d hn ha hd10 ha5 hw P h1 h2 hpal
  change 10 ^ 39 ≤ ∏ i ∈ range n, (a + i * d) at h1
  change ∏ i ∈ range n, (a + i * d) < 10 ^ 40 at h2
  change IsPalindrome (∏ i ∈ range n, (a + i * d)) at hpal
  rw [← pr_eq] at h1 h2 hpal
  have hN : n < 25 := by
    by_contra hc
    have h3 : 10 ^ 40 ≤ pr 25 1 5 := by decide +kernel
    have h4 := (pr_mono 25 ha (show 5 ≤ d by omega)).trans (pr_mono_n a d ha (not_lt.mp hc))
    omega
  have hn' : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r8_40 hd10 ha5 h1 h2 hpal
  · exact r9_40 hd10 ha5 h1 h2 hpal
  · exact r10_40 hd10 ha5 h1 h2 hpal
  · exact r11_40 hd10 ha5 h1 h2 hpal
  · exact r12_40 ha hd10 h1 h2 hpal
  · exact r13_40 ha hd10 h1 h2 hpal
  · exact r14_40 ha hd10 h1 h2 hpal
  · exact r15_40 ha hd10 h1 h2 hpal
  · exact r16_40 ha hd10 h1 h2 hpal
  · exact r17_40 ha hd10 h1 h2 hpal
  · exact r18_40 ha hd10 h1 h2 hpal
  · exact r19_40 ha hd10 h1 h2 hpal
  · exact r20_40 ha hd10 h1 h2 hpal
  · exact r21_40 ha hd10 h1 h2 hpal
  · exact r22_40 ha hd10 h1 h2 hpal
  · exact r23_40 ha hd10 h1 h2 hpal
  · exact r24_40 ha hd10 h1 h2 hpal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3.result
