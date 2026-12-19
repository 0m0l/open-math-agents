import OMAReductions.R_oeis_a395523_R1
import Mathlib

namespace A395523H2

open Function

theorem fib_sub_one (x : ℤ) : Int.fib (x - 1) = Int.fib (x + 1) - Int.fib x := by
  have h := Int.fib_add_two (x - 1)
  rw [show x - 1 + 2 = x + 1 by ring, show x - 1 + 1 = x by ring] at h
  linarith

theorem addmul (H s t : ℤ) (hs : Int.fib H = H * s) (ht : Int.fib (H + 1) = 1 + H * t) :
    ∀ n : ℕ, (H ^ 2 ∣ Int.fib (H * n) - n * H * s) ∧
      (H ^ 2 ∣ Int.fib (H * n + 1) - (1 + n * H * t)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    have e1 : Int.fib (H * ((n + 1 : ℕ) : ℤ)) =
        Int.fib (H * n - 1) * Int.fib H + Int.fib (H * n) * Int.fib (H + 1) := by
      rw [show H * ((n + 1 : ℕ) : ℤ) = H * n + H by push_cast; ring, Int.fib_add]
    have e2 : Int.fib (H * ((n + 1 : ℕ) : ℤ) + 1) =
        Int.fib (H * n - 1) * Int.fib (H + 1) + Int.fib (H * n) * (Int.fib H + Int.fib (H + 1)) := by
      rw [show H * ((n + 1 : ℕ) : ℤ) + 1 = H * n + (H + 1) by push_cast; ring, Int.fib_add,
        show H + 1 + 1 = H + 2 by ring, Int.fib_add_two]
    have e3 := fib_sub_one (H * n)
    have fa : Int.fib (H * n) = n * H * s + H ^ 2 * a := by linarith
    have fb : Int.fib (H * n + 1) = 1 + n * H * t + H ^ 2 * b := by linarith
    rw [e3, fb, fa, hs, ht] at e1 e2
    constructor
    · exact ⟨-H*a*s + H*a*t + H*b*s + a - n*s^2 + 2*n*s*t, by rw [e1]; push_cast; ring⟩
    · exact ⟨H*a*s + H*b*t + b + n*s^2 + n*t^2, by rw [e2]; push_cast; ring⟩

theorem lin_nat (H s t : ℤ) (hs : Int.fib H = H * s) (ht : Int.fib (H + 1) = 1 + H * t)
    (b : ℤ) (n : ℕ) :
    H ^ 2 ∣ Int.fib (b + H * n) - Int.fib b - H * n * (s * Int.fib (b - 1) + t * Int.fib b) := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := addmul H s t hs ht n
  have e := Int.fib_add b (H * n)
  have fa : Int.fib (H * n) = n * H * s + H ^ 2 * a := by linarith
  have fc : Int.fib (H * n + 1) = 1 + n * H * t + H ^ 2 * c := by linarith
  rw [fa, fc] at e
  exact ⟨a * Int.fib (b - 1) + c * Int.fib b, by rw [e]; ring⟩

theorem lin (H s t : ℤ) (hs : Int.fib H = H * s) (ht : Int.fib (H + 1) = 1 + H * t)
    (a b : ℤ) (hab : H ∣ a - b) :
    H ^ 2 ∣ Int.fib a - Int.fib b - (a - b) * (s * Int.fib (b - 1) + t * Int.fib b) := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have ha : a = b + H * n := by linarith
    subst ha
    obtain ⟨X, hX⟩ := lin_nat H s t hs ht b n
    exact ⟨X, by linear_combination hX⟩
  · have hb : b = a + H * n := by linear_combination -hk
    subst hb
    obtain ⟨X, hX⟩ := lin_nat H s t hs ht a n
    obtain ⟨Y, hY⟩ := lin_nat H s t hs ht (a - 1) n
    rw [show a - 1 + H * n = a + H * n - 1 by ring] at hY
    refine ⟨-X + n*n*s*(s*Int.fib (a-1-1) + t*Int.fib (a-1)) + n*s*H*Y
      + t*n*n*(s*Int.fib (a-1) + t*Int.fib a) + t*n*H*X, ?_⟩
    linear_combination (-1 + H*n*t) * hX + (H*n*s) * hY

theorem per (H s t : ℤ) (hs : Int.fib H = H * s) (ht : Int.fib (H + 1) = 1 + H * t)
    (a b : ℤ) (hab : H ∣ a - b) : H ∣ Int.fib a - Int.fib b := by
  obtain ⟨X, hX⟩ := lin H s t hs ht a b hab
  obtain ⟨k, hk⟩ := hab
  rw [hk] at hX
  exact ⟨k * (s * Int.fib (b - 1) + t * Int.fib b) + H * X, by linear_combination hX⟩

def Lev (j : ℕ) (s t : ℤ) : Prop :=
  Int.fib (120 * 5 ^ j) = 120 * 5 ^ j * s ∧ Int.fib (120 * 5 ^ j + 1) = 1 + 120 * 5 ^ j * t ∧
    s % 5 = 2 ∧ t % 5 = 1

theorem lev0 : Lev 0 44652993791591388673932 72250061654232905483766 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [show (120 : ℤ) * 5 ^ 0 = ((120 : ℕ) : ℤ) by norm_num, Int.fib_natCast]; norm_num
  · rw [show (120 : ℤ) * 5 ^ 0 + 1 = ((121 : ℕ) : ℤ) by norm_num, Int.fib_natCast]; norm_num

theorem lev1 : Lev 1 184055117621587070577387077946197143237650395595926010633348153125462836176219123209364007369779699873657048570745863169932 297807436115087587185684488021342843749359740362130074505828063190144472572938789849949619378510007146008074450661963318966 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [show (120 : ℤ) * 5 ^ 1 = ((600 : ℕ) : ℤ) by norm_num, Int.fib_natCast]; norm_num
  · rw [show (120 : ℤ) * 5 ^ 1 + 1 = ((601 : ℕ) : ℤ) by norm_num, Int.fib_natCast]; norm_num

theorem lev_succ (j : ℕ) (s t : ℤ) (h : Lev (j + 1) s t) : ∃ s' t', Lev (j + 2) s' t' := by
  obtain ⟨hs, ht, hs5, ht5⟩ := h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := addmul _ s t hs ht 5
  refine ⟨s + 5 * (24 * 5 ^ j * a), t + 5 * (24 * 5 ^ j * b), ?_, ?_, ?_, ?_⟩
  · rw [show (120 : ℤ) * 5 ^ (j + 2) = 120 * 5 ^ (j + 1) * ((5 : ℕ) : ℤ) by push_cast; ring]
    push_cast at ha ⊢
    linear_combination ha
  · rw [show (120 : ℤ) * 5 ^ (j + 2) = 120 * 5 ^ (j + 1) * ((5 : ℕ) : ℤ) by push_cast; ring]
    push_cast at hb ⊢
    linear_combination hb
  · rw [Int.add_mul_emod_self_left]; exact hs5
  · rw [Int.add_mul_emod_self_left]; exact ht5

theorem lev (j : ℕ) : ∃ s t, Lev j s t := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => exact ⟨_, _, lev0⟩
    | 1, _ => exact ⟨_, _, lev1⟩
    | k + 2, ih =>
      obtain ⟨s, t, h⟩ := ih (k + 1) (by omega)
      exact lev_succ k s t h

theorem perj (j : ℕ) (a b : ℤ) (hab : 120 * 5 ^ j ∣ a - b) :
    120 * 5 ^ j ∣ Int.fib a - Int.fib b := by
  obtain ⟨s, t, hs, ht, -, -⟩ := lev j
  exact per _ s t hs ht a b hab

/-! residues mod 120 -/

def tb : List ℕ := [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 24, 113, 17, 10, 27, 37, 64, 101, 45, 26, 71, 97, 48, 25, 73, 98, 51, 29, 80, 109, 69, 58, 7, 65, 72, 17, 89, 106, 75, 61, 16, 77, 93, 50, 23, 73, 96, 49, 25, 74, 99, 53, 32, 85, 117, 82, 79, 41, 0, 41, 41, 82, 3, 85, 88, 53, 21, 74, 95, 49, 24, 73, 97, 50, 27, 77, 104, 61, 45, 106, 31, 17, 48, 65, 113, 58, 51, 109, 40, 29, 69, 98, 47, 25, 72, 97, 49, 26, 75, 101, 56, 37, 93, 10, 103, 113, 96, 89, 65, 34, 99, 13, 112, 5, 117, 2, 119, 1]

def G (r : ℕ) : ℕ := tb.getD r 0

set_option maxRecDepth 100000 in
theorem tb_rec : ∀ n < 118, G (n + 2) = (G n + G (n + 1)) % 120 := by decide

theorem tb_spec : ∀ n, n < 120 → Nat.fib n % 120 = G n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, ih, hn with
    | 0, _, _ => decide
    | 1, _, _ => decide
    | k + 2, ih, hn =>
      rw [Nat.fib_add_two, Nat.add_mod, ih k (by omega) (by omega),
        ih (k + 1) (by omega) (by omega)]
      exact (tb_rec k (by omega)).symm

def R (y : ℤ) : ℕ := (y % 120).toNat

theorem R_lt (y : ℤ) : R y < 120 := by unfold R; omega

theorem R_cast (y : ℤ) : ((R y : ℕ) : ℤ) = y % 120 := by unfold R; omega

theorem fib_mod (y : ℤ) : Int.fib y % 120 = ((G (R y) : ℕ) : ℤ) := by
  have h0 := R_cast y
  have h1 : (120 : ℤ) * 5 ^ 0 ∣ y - ((R y : ℕ) : ℤ) := by
    simp only [pow_zero, mul_one]; omega
  have h2 := perj 0 _ _ h1
  rw [Int.fib_natCast] at h2
  have h3 := tb_spec (R y) (R_lt y)
  simp only [pow_zero, mul_one] at h2
  omega

theorem R_fib (y : ℤ) : R (Int.fib y) = G (R y) := by
  rw [R, fib_mod y]
  simp

theorem R_iter (x : ℤ) (m : ℕ) : R (Int.fib^[m] x) = G^[m] (R x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', R_fib, ih]

set_option maxRecDepth 100000 in
theorem F1 : ∀ r < 120, G^[8] r = G^[4] r := by decide

theorem per4 (r : ℕ) (hr : r < 120) (m : ℕ) (hm : 4 ≤ m) : G^[m + 4] r = G^[m] r := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  rw [show n + 4 + 4 = n + 8 by ring, iterate_add_apply, F1 r hr, ← iterate_add_apply]

def LN (r : ℕ) : ℕ := (2 * G ((r + 119) % 120) + G r) % 5

set_option maxRecDepth 100000 in
theorem F2 : ∀ r < 120, G^[4] r = r →
    (LN r * LN (G r) * LN (G (G r)) * LN (G (G (G r)))) % 5 = 1 := by decide

set_option maxRecDepth 100000 in
theorem LNnz : ∀ r < 120, LN r ≠ 0 := by decide

theorem LN_lt (r : ℕ) : LN r < 5 := by unfold LN; omega

def Lc (y : ℤ) : ℤ := 2 * Int.fib (y - 1) + Int.fib y

theorem Lc_mod (y : ℤ) : Lc y % 5 = ((LN (R y) : ℕ) : ℤ) := by
  have h1 := fib_mod (y - 1)
  have h2 := fib_mod y
  have h3 : R (y - 1) = (R y + 119) % 120 := by unfold R; omega
  rw [h3] at h1
  unfold Lc LN
  push_cast
  omega

theorem cycR (x : ℤ) (m : ℕ) (hm : 4 ≤ m) : G^[4] (R (Int.fib^[m] x)) = R (Int.fib^[m] x) := by
  rw [R_iter, ← iterate_add_apply, add_comm, per4 _ (R_lt x) m hm]

def cc (s t y : ℤ) : ℤ := s * Int.fib (y - 1) + t * Int.fib y

theorem zcast (a b : ℤ) (n : ℕ) (h : (n : ℤ) ∣ a - b) : (a : ZMod n) = (b : ZMod n) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by linear_combination -hc⟩

theorem zcast2 (a b : ℤ) (n : ℕ) (h : (a : ZMod n) = (b : ZMod n)) : (n : ℤ) ∣ b - a :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h

theorem cc_dvd (s t y : ℤ) (hs : s % 5 = 2) (ht : t % 5 = 1) :
    (5 : ℤ) ∣ cc s t y - ((LN (R y) : ℕ) : ℤ) := by
  obtain ⟨p, hp⟩ : (5 : ℤ) ∣ s - 2 := by omega
  obtain ⟨q, hq⟩ : (5 : ℤ) ∣ t - 1 := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = p * Int.fib (y - 1) + q * Int.fib y := ⟨_, rfl⟩
  have e : cc s t y = Lc y + 5 * P := by
    rw [hP]; unfold cc Lc; linear_combination Int.fib (y - 1) * hp + Int.fib y * hq
  have h := Lc_mod y
  omega

theorem cc_mod (s t y : ℤ) (hs : s % 5 = 2) (ht : t % 5 = 1) :
    ((cc s t y : ℤ) : ZMod 5) = ((LN (R y) : ℕ) : ZMod 5) := by
  have := zcast _ _ 5 (by exact_mod_cast cc_dvd s t y hs ht)
  rw [this]; simp

theorem cc_nd (s t y : ℤ) (hs : s % 5 = 2) (ht : t % 5 = 1) : ¬ (5 : ℤ) ∣ cc s t y := by
  intro h
  have h1 := cc_dvd s t y hs ht
  have h2 := LNnz _ (R_lt y)
  have h3 := LN_lt (R y)
  have h4 : (5 : ℤ) ∣ ((LN (R y) : ℕ) : ℤ) := by
    have := dvd_sub h h1; simpa using this
  omega

def D (x : ℤ) (T m : ℕ) : ℤ := Int.fib^[m + T] x - Int.fib^[m] x

theorem FO1 (H s t : ℤ) (hs : Int.fib H = H * s) (ht : Int.fib (H + 1) = 1 + H * t)
    (x : ℤ) (T m : ℕ) (hA : H ∣ D x T m) :
    H ^ 2 ∣ D x T (m + 1) - D x T m * cc s t (Int.fib^[m] x) := by
  have h := lin H s t hs ht _ _ hA
  unfold D at h ⊢
  rw [show m + 1 + T = (m + T) + 1 by ring, iterate_succ_apply', iterate_succ_apply']
  unfold cc
  exact h

theorem cancelH2 (H a b c : ℤ) (hH : H ≠ 0) (h : H ^ 2 ∣ H * a - H * b * c) : H ∣ a - b * c := by
  rw [show H * a - H * b * c = H * (a - b * c) by ring, pow_two] at h
  exact (mul_dvd_mul_iff_left hH).mp h

theorem cancel5 (H a : ℤ) (hH : H ≠ 0) (h : 5 * H ∣ H * a) : (5 : ℤ) ∣ a := by
  rw [mul_comm 5 H] at h
  exact (mul_dvd_mul_iff_left hH).mp h

theorem kq (H a : ℤ) (h : H ∣ a) : a = H * (a / H) := (Int.mul_ediv_cancel' h).symm

theorem chain4 {A : Type*} [CommRing A] (K0 K1 K2 K3 K4 L0 L1 L2 L3 : A) (h1 : K1 = K0 * L0)
    (h2 : K2 = K1 * L1) (h3 : K3 = K2 * L2) (h4 : K4 = K3 * L3) (hP : L0 * L1 * L2 * L3 = 1) :
    K4 = K0 := by
  rw [h4, h3, h2, h1]; linear_combination K0 * hP

section gen
variable (H s t : ℤ) (hH : H ≠ 0) (h5 : (5 : ℤ) ∣ H) (hs : Int.fib H = H * s)
  (ht : Int.fib (H + 1) = 1 + H * t) (hs5 : s % 5 = 2) (ht5 : t % 5 = 1) (x : ℤ) (T : ℕ)
  (hA : ∀ m, 4 ≤ m → H ∣ D x T m)
include hH h5 hs ht hs5 ht5 hA

theorem Kstep (i : ℕ) (hi : 4 ≤ i) : ((D x T (i + 1) / H : ℤ) : ZMod 5) =
    ((D x T i / H : ℤ) : ZMod 5) * ((LN (R (Int.fib^[i] x)) : ℕ) : ZMod 5) := by
  have h := FO1 H s t hs ht x T i (hA i hi)
  rw [kq H _ (hA (i + 1) (by omega)), kq H (D x T i) (hA i hi)] at h
  have h2 := cancelH2 H _ _ _ hH h
  have h3 : (5 : ℤ) ∣ D x T (i + 1) / H - D x T i / H * cc s t (Int.fib^[i] x) := dvd_trans h5 h2
  have := zcast _ _ 5 (by exact_mod_cast h3)
  rw [this, Int.cast_mul, cc_mod s t _ hs5 ht5]

theorem FO2 (m : ℕ) (hm : 4 ≤ m) : 5 * H ∣ D x T (m + 4) - D x T m := by
  have hP := F2 _ (R_lt _) (cycR x m hm)
  have r1 : R (Int.fib^[m + 1] x) = G (R (Int.fib^[m] x)) := by rw [iterate_succ_apply', R_fib]
  have r2 : R (Int.fib^[m + 2] x) = G (G (R (Int.fib^[m] x))) := by
    rw [iterate_succ_apply', R_fib, r1]
  have r3 : R (Int.fib^[m + 3] x) = G (G (G (R (Int.fib^[m] x)))) := by
    rw [iterate_succ_apply', R_fib, r2]
  have k1 := Kstep H s t hH h5 hs ht hs5 ht5 x T hA m hm
  have k2 : ((D x T (m + 2) / H : ℤ) : ZMod 5) = ((D x T (m + 1) / H : ℤ) : ZMod 5) *
      ((LN (R (Int.fib^[m + 1] x)) : ℕ) : ZMod 5) :=
    Kstep H s t hH h5 hs ht hs5 ht5 x T hA (m + 1) (by omega)
  have k3 : ((D x T (m + 3) / H : ℤ) : ZMod 5) = ((D x T (m + 2) / H : ℤ) : ZMod 5) *
      ((LN (R (Int.fib^[m + 2] x)) : ℕ) : ZMod 5) :=
    Kstep H s t hH h5 hs ht hs5 ht5 x T hA (m + 2) (by omega)
  have k4 : ((D x T (m + 4) / H : ℤ) : ZMod 5) = ((D x T (m + 3) / H : ℤ) : ZMod 5) *
      ((LN (R (Int.fib^[m + 3] x)) : ℕ) : ZMod 5) :=
    Kstep H s t hH h5 hs ht hs5 ht5 x T hA (m + 3) (by omega)
  rw [r1] at k2; rw [r2] at k3; rw [r3] at k4
  have hP' : ((LN (R (Int.fib^[m] x)) : ℕ) : ZMod 5) * ((LN (G (R (Int.fib^[m] x))) : ℕ) : ZMod 5) *
      ((LN (G (G (R (Int.fib^[m] x)))) : ℕ) : ZMod 5) *
      ((LN (G (G (G (R (Int.fib^[m] x))))) : ℕ) : ZMod 5) = 1 := by
    have := congrArg (fun n : ℕ => (n : ZMod 5)) hP
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at this
    exact this
  have e5 := chain4 _ _ _ _ _ _ _ _ _ k1 k2 k3 k4 hP'
  have e6 := zcast2 _ _ 5 e5
  rw [kq H (D x T (m + 4)) (hA (m + 4) (by omega)), kq H (D x T m) (hA m hm)]
  obtain ⟨c, hc⟩ := e6
  exact ⟨-c, by push_cast at hc; linear_combination -H * hc⟩

theorem Dshift (m : ℕ) (hm : 4 ≤ m) : ∀ n : ℕ, 5 * H ∣ D x T (m + 4 * n) - D x T m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := FO2 H s t hH h5 hs ht hs5 ht5 x T hA (m + 4 * n) (by omega)
    rw [show m + 4 * (n + 1) = m + 4 * n + 4 by ring]
    obtain ⟨c, hc⟩ := dvd_add h ih
    exact ⟨c, by linear_combination hc⟩

theorem Wl (q : ℕ) (hT : T = 4 * q) (m : ℕ) (hm : 4 ≤ m) : ∀ w : ℕ,
    5 * H ∣ (Int.fib^[m + w * T] x - Int.fib^[m] x) - w * D x T m := by
  intro w
  induction w with
  | zero => simp
  | succ w ih =>
    have h2 := Dshift H s t hH h5 hs ht hs5 ht5 x T hA m hm (w * q)
    rw [show m + 4 * (w * q) = m + w * T by rw [hT]; ring] at h2
    obtain ⟨c, hc⟩ := dvd_add ih h2
    rw [show m + (w + 1) * T = m + w * T + T by ring]
    unfold D at hc ⊢
    exact ⟨c, by push_cast at hc ⊢; linear_combination hc⟩

theorem Bprop (m : ℕ) (hm : 4 ≤ m) (h : ¬ 5 * H ∣ D x T m) : ¬ 5 * H ∣ D x T (m + 1) := by
  intro h'
  have h1 := FO1 H s t hs ht x T m (hA m hm)
  rw [kq H _ (hA (m + 1) (by omega)), kq H (D x T m) (hA m hm)] at h1
  have h2 := dvd_trans h5 (cancelH2 H _ _ _ hH h1)
  rw [kq H _ (hA (m + 1) (by omega))] at h'
  have h3 := cancel5 H _ hH h'
  have h4 := dvd_sub h3 h2
  rw [sub_sub_cancel] at h4
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  rcases hp.dvd_or_dvd h4 with h6 | h6
  · apply h
    rw [kq H (D x T m) (hA m hm)]
    rw [mul_comm 5 H]
    exact mul_dvd_mul_left H h6
  · exact cc_nd s t _ hs5 ht5 h6

theorem SO (q : ℕ) (hT : T = 4 * q) (h25 : (25 : ℤ) ∣ H)
    (hB : ∀ m, 4 ≤ m → ¬ 5 * H ∣ D x T m) (m : ℕ) (hm : 4 ≤ m) :
    ¬ 5 * (5 * H) ∣ Int.fib^[m + 5 * T] x - Int.fib^[m] x := by
  -- K and C in ZMod 25
  have Kc : ∀ n, 4 ≤ n → ((D x T (n + 1) / H : ℤ) : ZMod 25) =
      ((D x T n / H : ℤ) : ZMod 25) * ((cc s t (Int.fib^[n] x) : ℤ) : ZMod 25) := by
    intro n hn
    have h := FO1 H s t hs ht x T n (hA n hn)
    rw [kq H _ (hA (n + 1) (by omega)), kq H (D x T n) (hA n hn)] at h
    have h3 := dvd_trans h25 (cancelH2 H _ _ _ hH h)
    have := zcast _ _ 25 (by exact_mod_cast h3)
    rw [this, Int.cast_mul]
  have Cp : ∀ n, 4 ≤ n → ((cc s t (Int.fib^[n + T] x) : ℤ) : ZMod 25) =
      ((cc s t (Int.fib^[n] x) : ℤ) : ZMod 25) := by
    intro n hn
    have d0 : H ∣ Int.fib^[n + T] x - Int.fib^[n] x := hA n hn
    have d1 := per H s t hs ht _ _ d0
    have d2 := per H s t hs ht (Int.fib^[n + T] x - 1) (Int.fib^[n] x - 1)
      (by convert d0 using 1; ring)
    have d3 : H ∣ cc s t (Int.fib^[n + T] x) - cc s t (Int.fib^[n] x) := by
      unfold cc
      obtain ⟨c, hc⟩ := dvd_add (dvd_mul_of_dvd_right d2 s) (dvd_mul_of_dvd_right d1 t)
      exact ⟨c, by linear_combination hc⟩
    exact zcast _ _ 25 (by exact_mod_cast dvd_trans h25 d3)
  have prodK : ∀ b, 4 ≤ b → ∀ n, ((D x T (b + n) / H : ℤ) : ZMod 25) =
      ((D x T b / H : ℤ) : ZMod 25) *
        ∏ i ∈ Finset.range n, ((cc s t (Int.fib^[b + i] x) : ℤ) : ZMod 25) := by
    intro b hb n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← add_assoc, Kc (b + n) (by omega), ih]; ring
  have Cshift : ∀ l i, ((cc s t (Int.fib^[m + l * T + i] x) : ℤ) : ZMod 25) =
      ((cc s t (Int.fib^[m + i] x) : ℤ) : ZMod 25) := by
    intro l i
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show m + (l + 1) * T + i = (m + l * T + i) + T by ring, Cp (m + l * T + i) (by omega), ih]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℤ, lam = ∏ i ∈ Finset.range T, cc s t (Int.fib^[m + i] x) :=
    ⟨_, rfl⟩
  have hlc : ((lam : ℤ) : ZMod 25) =
      ∏ i ∈ Finset.range T, ((cc s t (Int.fib^[m + i] x) : ℤ) : ZMod 25) := by
    rw [hlam, Int.cast_prod]
  have Kl : ∀ l, ((D x T (m + l * T) / H : ℤ) : ZMod 25) =
      ((D x T m / H : ℤ) : ZMod 25) * (lam : ZMod 25) ^ l := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show m + (l + 1) * T = (m + l * T) + T by ring, prodK (m + l * T) (by omega) T, ih,
        pow_succ, Finset.prod_congr rfl (fun i _ => Cshift l i), hlc]
      ring
  -- first-order: 5 ∣ lam - 1
  have k0 := kq H (D x T m) (hA m hm)
  have hk5 : ¬ (5 : ℤ) ∣ D x T m / H := by
    intro h; apply hB m hm; rw [k0, mul_comm 5 H]; exact mul_dvd_mul_left H h
  have fo : (5 : ℤ) ∣ D x T (m + 1 * T) / H - D x T m / H := by
    have h := Dshift H s t hH h5 hs ht hs5 ht5 x T hA m hm q
    rw [show m + 4 * q = m + 1 * T by rw [hT]; ring] at h
    rw [kq H (D x T (m + 1 * T)) (hA (m + 1 * T) (by omega)), k0] at h
    rw [show H * (D x T (m + 1 * T) / H) - H * (D x T m / H) =
      H * (D x T (m + 1 * T) / H - D x T m / H) by ring] at h
    exact cancel5 H _ hH h
  have k1 := zcast2 (D x T (m + 1 * T) / H) (D x T m / H * lam) 25 (by rw [Kl 1, Int.cast_mul, pow_one])
  have hl5 : (5 : ℤ) ∣ D x T m / H * (lam - 1) := by
    have : (5 : ℤ) ∣ D x T m / H * lam - D x T (m + 1 * T) / H :=
      dvd_trans (by norm_num) k1
    obtain ⟨c, hc⟩ := dvd_add this fo
    exact ⟨c, by linear_combination hc⟩
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  obtain ⟨F, hF⟩ : (5 : ℤ) ∣ lam - 1 := by
    rcases hp.dvd_or_dvd hl5 with h | h
    · exact absurd h hk5
    · exact h
  -- telescoping
  have tel : Int.fib^[m + 5 * T] x - Int.fib^[m] x = D x T (m + 0 * T) + D x T (m + 1 * T) +
      D x T (m + 2 * T) + D x T (m + 3 * T) + D x T (m + 4 * T) := by
    unfold D
    rw [show m + 0 * T + T = m + 1 * T by ring, show m + 1 * T + T = m + 2 * T by ring,
      show m + 2 * T + T = m + 3 * T by ring, show m + 3 * T + T = m + 4 * T by ring,
      show m + 4 * T + T = m + 5 * T by ring, show m + 0 * T = m by ring]
    ring
  intro hdiv
  rw [tel] at hdiv
  have e : ∀ l, D x T (m + l * T) = H * (D x T (m + l * T) / H) :=
    fun l => kq H _ (hA (m + l * T) (by omega))
  rw [e 0, e 1, e 2, e 3, e 4] at hdiv
  obtain ⟨S, hS⟩ : ∃ S, S = D x T (m + 0 * T) / H + D x T (m + 1 * T) / H + D x T (m + 2 * T) / H +
    D x T (m + 3 * T) / H + D x T (m + 4 * T) / H := ⟨_, rfl⟩
  have hS2 : 5 * (5 * H) ∣ H * S := by
    convert hdiv using 1; rw [hS]; ring
  have hS3 : (25 : ℤ) ∣ S := by
    rw [show 5 * (5 * H) = H * 25 by ring] at hS2
    exact (mul_dvd_mul_iff_left hH).mp hS2
  have hz : (S : ZMod 25) = 5 * ((D x T m / H : ℤ) : ZMod 25) := by
    have h25z : (25 : ZMod 25) = 0 := by decide
    have hl : (lam : ZMod 25) = 1 + 5 * (F : ZMod 25) := by
      have : lam = 1 + 5 * F := by linear_combination hF
      rw [this]; push_cast; ring
    rw [hS]; simp only [Int.cast_add]
    rw [Kl 0, Kl 1, Kl 2, Kl 3, Kl 4, hl]
    linear_combination ((D x T m / H : ℤ) : ZMod 25) *
      (2 * (F : ZMod 25) + 10 * (F : ZMod 25) ^ 2 + 25 * (F : ZMod 25) ^ 3 +
        25 * (F : ZMod 25) ^ 4) * h25z
  have h6 : ((25 : ℕ) : ℤ) ∣ 5 * (D x T m / H) - S :=
    zcast2 S (5 * (D x T m / H)) 25 (by rw [hz]; push_cast; ring)
  push_cast at h6
  generalize D x T m / H = k at h6 hk5
  omega

end gen

theorem H_ne (j : ℕ) : (120 : ℤ) * 5 ^ j ≠ 0 := by positivity

theorem five_dvd_H (j : ℕ) : (5 : ℤ) ∣ 120 * 5 ^ j := ⟨24 * 5 ^ j, by ring⟩

theorem A0 (x : ℤ) (m : ℕ) (hm : 4 ≤ m) : (120 : ℤ) * 5 ^ 0 ∣ D x (4 * 5 ^ 0) m := by
  simp only [pow_zero, mul_one]
  unfold D
  have h1 := R_iter x (m + 4)
  have h2 := R_iter x m
  rw [per4 _ (R_lt x) m hm, ← h2] at h1
  have e1 := R_cast (Int.fib^[m + 4] x)
  have e2 := R_cast (Int.fib^[m] x)
  rw [h1] at e1
  omega

theorem Aall (j : ℕ) : ∀ x m, 4 ≤ m → (120 : ℤ) * 5 ^ j ∣ D x (4 * 5 ^ j) m := by
  induction j with
  | zero => exact A0
  | succ j ih =>
    intro x m hm
    obtain ⟨s, t, hs, ht, hs5, ht5⟩ := lev j
    have hW := Wl _ s t (H_ne j) (five_dvd_H j) hs ht hs5 ht5 x (4 * 5 ^ j) (ih x) (5 ^ j) rfl m hm 5
    have h3 : 5 * (120 * (5 : ℤ) ^ j) ∣ ((5 : ℕ) : ℤ) * D x (4 * 5 ^ j) m := by
      push_cast; exact mul_dvd_mul_left 5 (ih x m hm)
    obtain ⟨c, hc⟩ := dvd_add hW h3
    unfold D
    rw [show m + 4 * 5 ^ (j + 1) = m + 5 * (4 * 5 ^ j) by ring,
      show (120 : ℤ) * 5 ^ (j + 1) = 5 * (120 * 5 ^ j) by ring]
    exact ⟨c, by push_cast at hc; linear_combination hc⟩

theorem zstep (m a b : ℕ) (h : (3000 : ℤ) ∣ Int.fib^[m] 24 - (a : ℤ)) (hf : Nat.fib a % 3000 = b) :
    (3000 : ℤ) ∣ Int.fib^[m + 1] 24 - (b : ℤ) := by
  rw [iterate_succ_apply']
  have h2 := perj 2 (Int.fib^[m] 24) (a : ℤ) (by rw [show (120 : ℤ) * 5 ^ 2 = 3000 by norm_num]; exact h)
  rw [Int.fib_natCast, show (120 : ℤ) * 5 ^ 2 = 3000 by norm_num] at h2
  omega

theorem zbase : (3000 : ℤ) ∣ Int.fib^[4] 24 - ((744 : ℕ) : ℤ) ∧
    (3000 : ℤ) ∣ Int.fib^[8] 24 - ((1464 : ℕ) : ℤ) ∧
    (3000 : ℤ) ∣ Int.fib^[24] 24 - ((1344 : ℕ) : ℤ) := by
  have z0 : (3000 : ℤ) ∣ Int.fib^[0] 24 - ((24 : ℕ) : ℤ) := by simp
  have z1 := zstep 0 24 1368 z0 (by norm_num)
  have z2 := zstep 1 1368 2616 z1 (by norm_num)
  have z3 := zstep 2 2616 312 z2 (by norm_num)
  have z4 := zstep 3 312 744 z3 (by norm_num)
  have z5 := zstep 4 744 1008 z4 (by norm_num)
  have z6 := zstep 5 1008 1896 z5 (by norm_num)
  have z7 := zstep 6 1896 672 z6 (by norm_num)
  have z8 := zstep 7 672 1464 z7 (by norm_num)
  have z9 := zstep 8 1464 648 z8 (by norm_num)
  have z10 := zstep 9 648 1176 z9 (by norm_num)
  have z11 := zstep 10 1176 1032 z10 (by norm_num)
  have z12 := zstep 11 1032 2184 z11 (by norm_num)
  have z13 := zstep 12 2184 288 z12 (by norm_num)
  have z14 := zstep 13 288 456 z13 (by norm_num)
  have z15 := zstep 14 456 1392 z14 (by norm_num)
  have z16 := zstep 15 1392 2904 z15 (by norm_num)
  have z17 := zstep 16 2904 2928 z16 (by norm_num)
  have z18 := zstep 17 2928 2736 z17 (by norm_num)
  have z19 := zstep 18 2736 1752 z18 (by norm_num)
  have z20 := zstep 19 1752 624 z19 (by norm_num)
  have z21 := zstep 20 624 2568 z20 (by norm_num)
  have z22 := zstep 21 2568 2016 z21 (by norm_num)
  have z23 := zstep 22 2016 2112 z22 (by norm_num)
  have z24 := zstep 23 2112 1344 z23 (by norm_num)
  exact ⟨z4, z8, z24⟩

theorem Bfrom (j : ℕ) (hbase : ¬ 5 * ((120 : ℤ) * 5 ^ j) ∣ D 24 (4 * 5 ^ j) 4) :
    ∀ m, 4 ≤ m → ¬ 5 * ((120 : ℤ) * 5 ^ j) ∣ D 24 (4 * 5 ^ j) m := by
  obtain ⟨s, t, hs, ht, hs5, ht5⟩ := lev j
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    exact Bprop _ s t (H_ne j) (five_dvd_H j) hs ht hs5 ht5 24 _ (Aall j 24) n hn ih

theorem Ball (j : ℕ) : ∀ m, 4 ≤ m → ¬ 5 * ((120 : ℤ) * 5 ^ j) ∣ D 24 (4 * 5 ^ j) m := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ =>
      apply Bfrom
      obtain ⟨h4, h8, -⟩ := zbase
      show ¬ 5 * ((120 : ℤ) * 5 ^ 0) ∣ Int.fib^[8] 24 - Int.fib^[4] 24
      rw [show 5 * ((120 : ℤ) * 5 ^ 0) = 600 by norm_num]
      omega
    | 1, _ =>
      apply Bfrom
      obtain ⟨h4, -, h24⟩ := zbase
      show ¬ 5 * ((120 : ℤ) * 5 ^ 1) ∣ Int.fib^[24] 24 - Int.fib^[4] 24
      rw [show 5 * ((120 : ℤ) * 5 ^ 1) = 3000 by norm_num]
      omega
    | k + 2, ih =>
      intro m hm
      obtain ⟨s, t, hs, ht, hs5, ht5⟩ := lev (k + 1)
      have := SO _ s t (H_ne (k + 1)) (five_dvd_H (k + 1)) hs ht hs5 ht5 24 (4 * 5 ^ (k + 1))
        (Aall (k + 1) 24) (5 ^ (k + 1)) rfl ⟨24 * 5 ^ k, by ring⟩ (ih (k + 1) (by omega)) m hm
      unfold D
      rw [show m + 4 * 5 ^ (k + 2) = m + 5 * (4 * 5 ^ (k + 1)) by ring,
        show (120 : ℤ) * 5 ^ (k + 2) = 5 * (120 * 5 ^ (k + 1)) by ring]
      exact this

def zr (k : ℕ) : ℕ := if k = 0 then 24 else if k = 1 then 48 else if k = 2 then 96 else 72

set_option maxRecDepth 100000 in
theorem Gz : ∀ k < 4, G (zr k) = zr ((k + 1) % 4) := by decide

set_option maxRecDepth 100000 in
theorem zr_inj : ∀ a < 4, ∀ b < 4, zr a % 5 = zr b % 5 → a = b := by decide

set_option maxRecDepth 100000 in
theorem zr_lt : ∀ k < 4, zr k < 120 := by decide

theorem Rz (m : ℕ) : R (Int.fib^[m] 24) = zr (m % 4) := by
  induction m with
  | zero => show R 24 = 24; rfl
  | succ m ih =>
    rw [iterate_succ_apply', R_fib, ih, Gz _ (Nat.mod_lt _ (by norm_num))]
    congr 1; omega

end A395523H2

theorem OMA.solution : OMA.R_oeis_a395523_R1.H2 := by
  unfold OMA.R_oeis_a395523_R1.H2 OMA.S_oeis_a395523.conjectureTwo
  intro d e hd he
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega]
  unfold OMA.S_oeis_a395523.leastPeriod OMA.S_oeis_a395523.eventualPeriod
  refine ⟨by positivity, ⟨4, fun m hm x => ?_⟩, ?_⟩
  · rw [Int.modEq_iff_dvd]
    have h := A395523H2.Aall j x m hm
    have hd' : ((d * 5 ^ (j + 1) : ℕ) : ℤ) ∣ 120 * 5 ^ j := by
      obtain ⟨c, hc⟩ := hd
      have hc' : (24 : ℤ) = d * c := by exact_mod_cast hc
      refine ⟨c, ?_⟩
      push_cast
      rw [show (120 : ℤ) * 5 ^ j = 24 * 5 ^ (j + 1) by ring, hc']
      ring
    have := dvd_trans hd' h
    unfold A395523H2.D at this
    rw [← dvd_neg]
    convert this using 1
    ring
  · intro u hu hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨m, hmN⟩ : ∃ m, m = N + 4 := ⟨_, rfl⟩
    have hdiv : ((d * 5 ^ (j + 1) : ℕ) : ℤ) ∣ Int.fib^[m] 24 - Int.fib^[m + u] 24 :=
      Int.ModEq.dvd (hN m (by omega) 24)
    have h5e : (5 : ℤ) ^ (j + 1) ∣ Int.fib^[m] 24 - Int.fib^[m + u] 24 :=
      dvd_trans ⟨d, by push_cast; ring⟩ hdiv
    have h5 : (5 : ℤ) ∣ Int.fib^[m] 24 - Int.fib^[m + u] 24 :=
      dvd_trans (dvd_pow_self 5 (by omega)) h5e
    have c1 := A395523H2.R_cast (Int.fib^[m] 24)
    have c2 := A395523H2.R_cast (Int.fib^[m + u] 24)
    rw [A395523H2.Rz] at c1 c2
    have l1 := A395523H2.zr_lt (m % 4) (Nat.mod_lt _ (by norm_num))
    have l2 := A395523H2.zr_lt ((m + u) % 4) (Nat.mod_lt _ (by norm_num))
    have hmod : A395523H2.zr (m % 4) % 5 = A395523H2.zr ((m + u) % 4) % 5 := by omega
    have heq := A395523H2.zr_inj _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) hmod
    obtain ⟨u', rfl⟩ : 4 ∣ u := by omega
    have hu' : u' ≠ 0 := by omega
    obtain ⟨a, w, hw, hu'eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu' 5 (by norm_num)
    have hw1 : 1 ≤ w := by
      rcases Nat.eq_zero_or_pos w with h | h
      · subst h; simp at hw
      · exact h
    by_cases ha : j ≤ a
    · have h1 : 5 ^ j ≤ 5 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      have h2 : 5 ^ a ≤ 5 ^ a * w := Nat.le_mul_of_pos_right _ hw1
      rw [hu'eq]
      exact Nat.mul_le_mul_left 4 (le_trans h1 h2)
    · push_neg at ha
      exfalso
      obtain ⟨s, t, hs, ht, hs5, ht5⟩ := A395523H2.lev a
      have hW := A395523H2.Wl _ s t (A395523H2.H_ne a) (A395523H2.five_dvd_H a) hs ht hs5 ht5 24
        (4 * 5 ^ a) (A395523H2.Aall a 24) (5 ^ a) rfl m (by omega) w
      have hB := A395523H2.Ball a m (by omega)
      obtain ⟨k, hk⟩ := A395523H2.Aall a 24 m (by omega)
      obtain ⟨r, hr⟩ := hW
      rw [show m + 4 * u' = m + w * (4 * 5 ^ a) by rw [hu'eq]; ring] at h5e
      have h52 : (5 : ℤ) ^ (a + 2) ∣ Int.fib^[m] 24 - Int.fib^[m + w * (4 * 5 ^ a)] 24 :=
        dvd_trans (pow_dvd_pow 5 (by omega)) h5e
      have eq : Int.fib^[m] 24 - Int.fib^[m + w * (4 * 5 ^ a)] 24 =
          5 ^ a * (-(120 * ((w : ℤ) * k + 5 * r))) := by
        linear_combination -hr - (w : ℤ) * hk
      rw [eq, pow_add] at h52
      have h25 : (5 : ℤ) ^ 2 ∣ -(120 * ((w : ℤ) * k + 5 * r)) :=
        (mul_dvd_mul_iff_left (pow_ne_zero a (by norm_num))).mp h52
      rw [show (5 : ℤ) ^ 2 = 25 by norm_num] at h25
      have h5wk : (5 : ℤ) ∣ (w : ℤ) * k := by
        generalize (w : ℤ) * k = X at h25 ⊢
        omega
      have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      rcases hp.dvd_or_dvd h5wk with h | h
      · exact hw (by exact_mod_cast h)
      · obtain ⟨k', hk'⟩ := h
        exact hB ⟨k', by rw [hk, hk']; ring⟩
