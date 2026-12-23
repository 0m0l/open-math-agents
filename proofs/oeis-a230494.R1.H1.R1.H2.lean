import OMAReductions.R_oeis_a230494_R1_H1_R1
import Mathlib

/-! Own elementary proof (D2): Pell reduction to `x_m = 2 s^2` with `m` odd, then
the case `3 | m` by a squeeze and the case `3 !| m` by a Jacobi symbol modulo `2 x_b - 1`. -/

namespace D2Q

def P : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 => (2 * (P n).1 + 3 * (P n).2, (P n).1 + 2 * (P n).2)

def X (n : Nat) : Nat := (P n).1
def U (n : Nat) : Nat := (P n).2

theorem X_zero : X 0 = 1 := rfl
theorem U_zero : U 0 = 0 := rfl
theorem X_succ (n : Nat) : X (n + 1) = 2 * X n + 3 * U n := rfl
theorem U_succ (n : Nat) : U (n + 1) = X n + 2 * U n := rfl

theorem pell (n : Nat) : X n ^ 2 = 3 * U n ^ 2 + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [X_succ, U_succ]; grind

theorem add_XU (m n : Nat) :
    X (m + n) = X m * X n + 3 * U m * U n ∧ U (m + n) = X m * U n + U m * X n := by
  induction n with
  | zero => simp [X_zero, U_zero]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 from rfl]
    simp only [X_succ, U_succ, ih.1, ih.2]
    constructor <;> grind

theorem X_add (m n : Nat) : X (m + n) = X m * X n + 3 * U m * U n := (add_XU m n).1
theorem U_add (m n : Nat) : U (m + n) = X m * U n + U m * X n := (add_XU m n).2

theorem X_pos (n : Nat) : 1 ≤ X n := by
  induction n with
  | zero => decide
  | succ n ih => rw [X_succ]; omega

theorem parity (n : Nat) : (X n + U n) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [X_succ, U_succ]; omega

theorem even_odd (n : Nat) :
    (U (2 * n) % 4 = 0 ∧ X (2 * n) % 2 = 1) ∧ (X (2 * n + 1) % 4 = 2 ∧ U (2 * n + 1) % 2 = 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have e2 : 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 := by omega
    rw [e2, e1]
    simp only [X_succ, U_succ] at ih ⊢
    omega

theorem X_not_three (n : Nat) : X n % 3 ≠ 0 := by
  intro h
  have hp := pell n
  have h1 : X n ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h]
  omega


theorem d2_sq_lt {a b : Nat} (h : a < b) : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left h (by decide)

theorem d2_lt_of_sq {a b : Nat} (h : a ^ 2 < b ^ 2) : a < b := by
  apply Nat.lt_of_not_le
  intro hle
  have := Nat.pow_le_pow_left hle 2
  omega

theorem classify : ∀ y x : Nat, x ^ 2 = 3 * y ^ 2 + 1 → ∃ n, x = X n ∧ y = U n := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x h
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy
      refine ⟨0, ?_, rfl⟩
      have h1 : x ^ 2 = 1 := by omega
      have h2 : x = 1 := by
        rcases Nat.lt_trichotomy x 1 with c | c | c
        · have := d2_sq_lt c; omega
        · exact c
        · have := d2_sq_lt c; omega
      rw [h2]; rfl
    · -- x ≤ 2y, 3y ≤ 2x, y < x
      have a1 : x ≤ 2 * y := by
        apply Nat.le_of_not_lt
        intro c
        have := d2_sq_lt c
        have : (2 * y) ^ 2 = 4 * y ^ 2 := by grind
        have : 1 ≤ y ^ 2 := Nat.pow_pos hy
        omega
      have a2 : 3 * y ≤ 2 * x := by
        apply Nat.le_of_not_lt
        intro c
        have := d2_sq_lt c
        have : (3 * y) ^ 2 = 9 * y ^ 2 := by grind
        have : (2 * x) ^ 2 = 4 * x ^ 2 := by grind
        omega
      have a3 : y < x := by
        apply d2_lt_of_sq
        omega
      have hlt : 2 * y - x < y := by omega
      have key : (2 * x - 3 * y) ^ 2 = 3 * (2 * y - x) ^ 2 + 1 := by
        obtain ⟨s, hs⟩ : ∃ s, 2 * x = 3 * y + s := ⟨2 * x - 3 * y, by omega⟩
        obtain ⟨t, ht⟩ : ∃ t, 2 * y = x + t := ⟨2 * y - x, by omega⟩
        have e1 : 2 * x - 3 * y = s := by omega
        have e2 : 2 * y - x = t := by omega
        rw [e1, e2]
        grind
      obtain ⟨n, hn1, hn2⟩ := ih (2 * y - x) hlt (2 * x - 3 * y) key
      refine ⟨n + 1, ?_, ?_⟩
      · rw [X_succ, ← hn1, ← hn2]; omega
      · rw [U_succ, ← hn1, ← hn2]; omega


/-- Coprime factors of a square are squares (supplied from Mathlib in the final file). -/
def SqCop : Prop := ∀ a b c : Nat, Nat.Coprime a b → a * b = c ^ 2 → ∃ d, a = d ^ 2

theorem X_double (k : Nat) : X (2 * k) = X k ^ 2 + 3 * U k ^ 2 ∧ U (2 * k) = 2 * X k * U k := by
  have h := add_XU k k
  rw [show k + k = 2 * k by omega] at h
  constructor
  · rw [h.1]; grind
  · rw [h.2]; grind

theorem X_triple (k : Nat) : X (3 * k) + 3 * X k = 4 * X k ^ 3 := by
  have h := X_add (2 * k) k
  rw [show 2 * k + k = 3 * k by omega] at h
  have hd := X_double k
  have hp := pell k
  rw [h, hd.1, hd.2]
  grind

theorem coprime_XU (n : Nat) : Nat.Coprime (X n) (U n) := by
  have g1 : Nat.gcd (X n) (U n) ∣ X n ^ 2 :=
    Nat.dvd_trans (Nat.gcd_dvd_left _ _) ⟨X n, Nat.pow_two (X n)⟩
  have g2 : Nat.gcd (X n) (U n) ∣ 3 * U n ^ 2 :=
    Nat.dvd_trans (Nat.gcd_dvd_right _ _) ⟨3 * U n, by rw [Nat.pow_two]; grind⟩
  rw [pell n] at g1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right g2).mp g1)

/-- The case `3 ∣ m`: `x_m = 2 s^2` is impossible for odd `m = 3k`. -/
theorem case_three (hsq : SqCop) (k s : Nat) (hk : k % 2 = 1) (h : X (3 * k) = 2 * s ^ 2) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have hm := (even_odd j).2.1
  obtain ⟨C, hC⟩ : ∃ C, X (2 * j + 1) = 2 * C := ⟨X (2 * j + 1) / 2, by omega⟩
  have hC3 : C % 3 ≠ 0 := by
    have := X_not_three (2 * j + 1)
    omega
  have hCpos : 1 ≤ C := by have := X_pos (2 * j + 1); omega
  have ht := X_triple (2 * j + 1)
  rw [h, hC] at ht
  -- s^2 = C * (16 C^2 - 3)
  obtain ⟨T, hT⟩ : ∃ T, 16 * C ^ 2 = T + 3 := ⟨16 * C ^ 2 - 3, by
    have : 1 ≤ C ^ 2 := Nat.pow_pos hCpos
    omega⟩
  have hs : T * C = s ^ 2 := by
    have e : 2 * s ^ 2 + 3 * (2 * C) = 4 * (2 * C) ^ 3 := ht
    have e2 : 4 * (2 * C) ^ 3 = 2 * (C * T) + 3 * (2 * C) := by grind
    rw [e2] at e
    have : s ^ 2 = C * T := by omega
    rw [this, Nat.mul_comm]
  have hcop : Nat.Coprime T C := by
    have g1 : Nat.gcd T C ∣ T := Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd T C ∣ C := Nat.gcd_dvd_right _ _
    have g3 : Nat.gcd T C ∣ T + 3 := by
      rw [← hT]
      exact Nat.dvd_trans g2 ⟨16 * C, by grind⟩
    have g4 : Nat.gcd T C ∣ 3 := (Nat.dvd_add_right g1).mp g3
    have g5 : Nat.gcd T C ≤ 3 := Nat.le_of_dvd (by decide) g4
    have g6 : Nat.gcd T C ≠ 0 := by
      intro h0
      have := Nat.eq_zero_of_gcd_eq_zero_right h0
      omega
    have g7 : Nat.gcd T C ≠ 2 := by
      intro h2; rw [h2] at g4; exact absurd g4 (by decide)
    have g8 : Nat.gcd T C ≠ 3 := by
      intro h3; rw [h3] at g2
      exact hC3 (Nat.mod_eq_zero_of_dvd g2)
    show Nat.gcd T C = 1
    omega
  obtain ⟨t, rfl⟩ := hsq T C s hcop hs
  -- t^2 + 3 = 16 C^2 is impossible
  have h1 : t < 4 * C := by
    apply d2_lt_of_sq
    have : (4 * C) ^ 2 = 16 * C ^ 2 := by grind
    omega
  have h2 : (t + 1) ^ 2 ≤ (4 * C) ^ 2 := Nat.pow_le_pow_left h1 2
  have : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by grind
  have : (4 * C) ^ 2 = 16 * C ^ 2 := by grind
  have h3 : t ≤ 1 := by omega
  have h4 : t ^ 2 ≤ 1 := by
    have := Nat.pow_le_pow_left h3 2
    omega
  have : 1 ≤ C ^ 2 := Nat.pow_pos hCpos
  omega


theorem mod_of_dvd_two {N a c d : Nat} (h1 : N ∣ a + d) (h2 : N ∣ d + c) : a % N = c % N := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  have e : a + N * k2 = c + N * k1 := by omega
  have := congrArg (· % N) e
  simpa [Nat.add_mul_mod_self_left] using this

/-- Anti-periodicity modulo `N = 2 x_b - 1`, written with `x_b = x' + 1`. -/
theorem anti (b x' j : Nat) (hx : X b = x' + 1) :
    (2 * x' + 1) ∣ X (j + 3 * b) + X j ∧ (2 * x' + 1) ∣ U (j + 3 * b) + U j := by
  have ht := X_triple b
  have hd := X_double b
  have hp := pell b
  have hU3 : U (3 * b) = (2 * x' + 1) * (U b * (2 * X b + 1)) := by
    have h := U_add (2 * b) b
    rw [show 2 * b + b = 3 * b by omega] at h
    rw [h, hd.1, hd.2, hx]
    rw [hx] at hp
    grind
  have hX3 : X (3 * b) + 1 = (2 * x' + 1) * (2 * (x' + 1) ^ 2 + x') := by
    rw [hx] at ht
    grind
  have hXj := X_add j (3 * b)
  have hUj := U_add j (3 * b)
  constructor
  · refine ⟨X j * (2 * (x' + 1) ^ 2 + x') + 3 * U j * (U b * (2 * X b + 1)), ?_⟩
    rw [hXj, hU3]
    grind
  · refine ⟨X j * (U b * (2 * X b + 1)) + U j * (2 * (x' + 1) ^ 2 + x'), ?_⟩
    rw [hUj, hU3]
    grind

theorem shift_even (b x' j : Nat) (hx : X b = x' + 1) :
    ∀ w, X (j + 3 * b * (2 * w)) % (2 * x' + 1) = X j % (2 * x' + 1) ∧
      U (j + 3 * b * (2 * w)) % (2 * x' + 1) = U j % (2 * x' + 1) := by
  intro w
  induction w with
  | zero => simp
  | succ w ih =>
    have e : j + 3 * b * (2 * (w + 1)) = (j + 3 * b * (2 * w) + 3 * b) + 3 * b := by grind
    rw [e]
    have a1 := anti b x' (j + 3 * b * (2 * w) + 3 * b) hx
    have a2 := anti b x' (j + 3 * b * (2 * w)) hx
    constructor
    · rw [← ih.1]; exact mod_of_dvd_two a1.1 a2.1
    · rw [← ih.2]; exact mod_of_dvd_two a1.2 a2.2

theorem shift_odd (b x' j w : Nat) (hx : X b = x' + 1) :
    (X (j + 3 * b * (2 * w + 1)) + X j) % (2 * x' + 1) = 0 := by
  have e : j + 3 * b * (2 * w + 1) = (j + 3 * b * (2 * w)) + 3 * b := by grind
  rw [e]
  obtain ⟨k, hk⟩ := (anti b x' (j + 3 * b * (2 * w)) hx).1
  have h2 := (shift_even b x' j hx w).1
  rw [Nat.add_mod, ← h2, ← Nat.add_mod]
  have : X (j + 3 * b * (2 * w) + 3 * b) + X (j + 3 * b * (2 * w)) = (2 * x' + 1) * k := hk
  rw [this, Nat.mul_mod_right]

theorem two_pow_mod_six (e : Nat) (he : 1 ≤ e) : 2 ^ e % 6 = 2 ∨ 2 ^ e % 6 = 4 := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; decide
    · have := ih h0
      rw [Nat.pow_succ]
      omega

theorem two_pow_odd : ∀ c : Nat, 0 < c → ∃ e b, b % 2 = 1 ∧ c = 2 ^ e * b := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · obtain ⟨e, b, hb, hcb⟩ := ih (c / 2) (by omega) (by omega)
      refine ⟨e + 1, b, hb, ?_⟩
      rw [Nat.pow_succ]
      have : c = 2 * (c / 2) := by omega
      rw [this, hcb]
      grind
    · exact ⟨0, c, h, by simp⟩


/-- The Jacobi-symbol input (proved from Mathlib in the final file): with `b = 2 r + 1`,
`r = 1 mod 3`, neither `-2 + 6 y_b` nor `-2 - 6 y_b` is a square modulo `2 x_b - 1`. -/
def JacKill : Prop :=
  ∀ r : Nat, r % 3 = 1 → ∀ z : Nat,
    (z ^ 2 + 2) % (2 * X (2 * r + 1) - 1) ≠ (6 * U (2 * r + 1)) % (2 * X (2 * r + 1) - 1) ∧
    (z ^ 2 + 2 + 6 * U (2 * r + 1)) % (2 * X (2 * r + 1) - 1) ≠ 0

/-- The residual case `3 ∤ m`, `m ≠ 1`. -/
theorem case_rest (hj : JacKill) (m s : Nat) (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm1 : m ≠ 1)
    (h : X m = 2 * s ^ 2) : False := by
  -- c = m - 1 or m + 1, divisible by 6
  have hc6' : m % 6 = 1 ∨ m % 6 = 5 := by omega
  have hc6 : (m % 6 = 1 ∧ 6 ∣ m - 1) ∨ (m % 6 = 5 ∧ 6 ∣ m + 1) := by
    rcases hc6' with h6 | h6
    · exact Or.inl ⟨h6, Nat.dvd_of_mod_eq_zero (by omega)⟩
    · exact Or.inr ⟨h6, Nat.dvd_of_mod_eq_zero (by omega)⟩
  have key : ∀ c : Nat, 0 < c → 6 ∣ c → (c + 1 = m ∨ m + 1 = c) → False := by
    intro c hc0 hc hcm
    obtain ⟨e, b, hb, hcb⟩ := two_pow_odd c hc0
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at hcb; omega
      · exact h0
    have h3b : 3 ∣ b := by
      have h3c : 3 ∣ 2 ^ e * b := hcb ▸ (Nat.dvd_trans (by decide : 3 ∣ 6) hc)
      exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right e (by decide)) h3c
    obtain ⟨r, rfl⟩ : ∃ r, b = 2 * r + 1 := ⟨b / 2, by omega⟩
    have hr : r % 3 = 1 := by omega
    obtain ⟨x', hx⟩ : ∃ x', X (2 * r + 1) = x' + 1 := ⟨X (2 * r + 1) - 1, by have := X_pos (2 * r + 1); omega⟩
    have hN : 2 * X (2 * r + 1) - 1 = 2 * x' + 1 := by omega
    have hJ := hj r hr (2 * s)
    rw [hN] at hJ
    have hsq : (2 * s) ^ 2 = 2 * X m := by rw [h]; grind
    rw [hsq] at hJ
    -- notation
    have hp := pell (2 * r + 1)
    have hd := X_double (2 * r + 1)
    have hpe := two_pow_mod_six e he
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ e = 6 * w + 2 ^ e % 6 := ⟨2 ^ e / 6, by omega⟩
    rcases hcm with hcm | hcm <;> rcases hpe with hpe | hpe <;> rw [hpe] at hw
    · -- m = (1 + 2b) + 3b(2w)
      have em : m = (1 + 2 * (2 * r + 1)) + 3 * (2 * r + 1) * (2 * w) := by
        rw [← hcm, hcb, hw]; grind
      have hs := (shift_even (2 * r + 1) x' (1 + 2 * (2 * r + 1)) hx w).1
      rw [← em] at hs
      -- 2 X(1 + 2b) + 2 = 6 y + N (4x + 2 + 6y)
      have hX1 : X (1 + 2 * (2 * r + 1)) = 2 * X (2 * (2 * r + 1)) + 3 * U (2 * (2 * r + 1)) := by
        rw [Nat.add_comm, X_succ]
      have hid : 2 * X (1 + 2 * (2 * r + 1)) + 2 =
          6 * U (2 * r + 1) + (2 * x' + 1) * (4 * (x' + 1) + 2 + 6 * U (2 * r + 1)) := by
        rw [hX1, hd.1, hd.2, hx]
        rw [hx] at hp
        grind
      apply hJ.1
      rw [Nat.add_mod, Nat.mul_mod, hs, ← Nat.mul_mod, ← Nat.add_mod, hid, Nat.add_mul_mod_self_left]
    · -- m = (1 + b) + 3b(2w+1)
      have em : m = (1 + (2 * r + 1)) + 3 * (2 * r + 1) * (2 * w + 1) := by
        rw [← hcm, hcb, hw]; grind
      have hs := shift_odd (2 * r + 1) x' (1 + (2 * r + 1)) w hx
      rw [← em] at hs
      have hX1 : X (1 + (2 * r + 1)) = 2 * X (2 * r + 1) + 3 * U (2 * r + 1) := by
        rw [Nat.add_comm, X_succ]
      rw [hX1] at hs
      apply hJ.2
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hs
      have : 2 * X m + 2 + 6 * U (2 * r + 1) + (2 * x' + 1) * 2 = (2 * x' + 1) * (2 * k) := by
        rw [hx] at hk; grind
      have h2 := congrArg (· % (2 * x' + 1)) this
      simp only [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at h2
      exact h2
    · -- m + 1 = c: m = (4r+1) + 3b(2w)
      have em : m = (4 * r + 1) + 3 * (2 * r + 1) * (2 * w) := by
        have : m + 1 = (6 * w + 2) * (2 * r + 1) := by rw [hcm, hcb, hw]
        grind
      have hs := (shift_even (2 * r + 1) x' (4 * r + 1) hx w).1
      rw [← em] at hs
      have hX2 : X (4 * r + 1) + 3 * U (2 * (2 * r + 1)) = 2 * X (2 * (2 * r + 1)) := by
        rw [show 2 * (2 * r + 1) = (4 * r + 1) + 1 by omega, X_succ (4 * r + 1), U_succ (4 * r + 1)]; grind
      have hid : 2 * X (4 * r + 1) + 2 + 6 * U (2 * r + 1) + (2 * x' + 1) * (6 * U (2 * r + 1)) =
          (2 * x' + 1) * (4 * (x' + 1) + 2) := by
        rw [hd.1, hd.2, hx] at hX2
        rw [hx] at hp
        grind
      apply hJ.2
      have h2 := congrArg (· % (2 * x' + 1)) hid
      simp only [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at h2
      rw [Nat.add_mod, Nat.add_mod (2 * X m), Nat.mul_mod, hs, ← Nat.mul_mod, ← Nat.add_mod (2 * X (4 * r + 1)), ← Nat.add_mod]
      exact h2
    · -- m + 1 = c: m = 2r + 3b(2w+1)
      have em : m = 2 * r + 3 * (2 * r + 1) * (2 * w + 1) := by
        have : m + 1 = (6 * w + 4) * (2 * r + 1) := by rw [hcm, hcb, hw]
        grind
      have hs := shift_odd (2 * r + 1) x' (2 * r) w hx
      rw [← em] at hs
      have hX2 : X (2 * r) + 3 * U (2 * r + 1) = 2 * X (2 * r + 1) := by
        rw [X_succ, U_succ]; grind
      apply hJ.1
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hs
      have : 2 * X m + 2 + (2 * x' + 1) * 2 = 6 * U (2 * r + 1) + (2 * x' + 1) * (2 * k) := by
        rw [hx] at hX2; grind
      have h2 := congrArg (· % (2 * x' + 1)) this
      simp only [Nat.add_mul_mod_self_left] at h2
      exact h2
  rcases hc6 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key (m - 1) (by omega) h2 (Or.inl (by omega))
  · exact key (m + 1) (by omega) h2 (Or.inr rfl)


theorem odd_twice_sq (hsq : SqCop) (hj : JacKill) (m s : Nat) (hm2 : m % 2 = 1)
    (h : X m = 2 * s ^ 2) : m = 1 := by
  refine Classical.byContradiction fun hm1 => ?_
  by_cases h3 : m % 3 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
    exact case_three hsq k s (by omega) h
  · exact case_rest hj m s hm2 h3 hm1 h

theorem core_main (hsq : SqCop) (hj : JacKill) :
    ∀ u v : Nat, 200 < u → v ^ 2 + 6 * u ^ 2 ≠ 12 * u ^ 4 + 1 := by
  intro u v hu h
  obtain ⟨y, hy⟩ : ∃ y, y + 1 = 4 * u ^ 2 := ⟨4 * u ^ 2 - 1, by
    have : 1 ≤ u ^ 2 := Nat.pow_pos (by omega)
    omega⟩
  have hpell : (2 * v) ^ 2 = 3 * y ^ 2 + 1 := by grind
  obtain ⟨n, hn1, hn2⟩ := classify y (2 * v) hpell
  -- n is odd
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      have := (even_odd k).1.1
      rw [← hn2] at this
      omega
    · exact ⟨n / 2, by omega⟩
  -- U (2m+1) + 1 = 2 U(m+1) X m
  have hdet : U (2 * m + 1) + 1 = 2 * (U (m + 1) * X m) := by
    have h1 := U_add (m + 1) m
    rw [show m + 1 + m = 2 * m + 1 by omega] at h1
    have hp := pell m
    rw [h1, X_succ, U_succ]
    grind
  have h2u : 2 * u ^ 2 = U (m + 1) * X m := by omega
  -- m is odd
  have hm : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have a1 := (even_odd k).1.2
      have a2 := (even_odd k).2.2
      have : (U (2 * k + 1) * X (2 * k)) % 2 = 1 := by
        rw [Nat.mul_mod, a1, a2]
      omega
    · exact h1
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  have hX4 := (even_odd j).2.1
  obtain ⟨B, hB⟩ : ∃ B, X (2 * j + 1) = 2 * B := ⟨X (2 * j + 1) / 2, by omega⟩
  have hBodd : B % 2 = 1 := by omega
  have hUs : U (2 * j + 1 + 1) = 2 * U (2 * j + 1) + 2 * B := by rw [U_succ, hB]; omega
  have hu2 : B * U (2 * j + 1 + 1) = u ^ 2 := by
    rw [hB] at h2u
    have : U (2 * j + 1 + 1) * (2 * B) = 2 * (B * U (2 * j + 1 + 1)) := by grind
    omega
  have hcop : Nat.Coprime B (U (2 * j + 1 + 1)) := by
    have c1 : Nat.Coprime B (U (2 * j + 1)) :=
      Nat.Coprime.coprime_dvd_left ⟨2, by rw [hB]; grind⟩ (coprime_XU (2 * j + 1))
    have c2 : Nat.Coprime B 2 := by
      show Nat.gcd B 2 = 1
      have : Nat.gcd B 2 ∣ 2 := Nat.gcd_dvd_right _ _
      have hle : Nat.gcd B 2 ≤ 2 := Nat.le_of_dvd (by decide) this
      have hne : Nat.gcd B 2 ≠ 2 := by
        intro he
        have : 2 ∣ B := he ▸ Nat.gcd_dvd_left B 2
        omega
      have hne0 : Nat.gcd B 2 ≠ 0 := by
        intro h0; have := Nat.eq_zero_of_gcd_eq_zero_right h0; omega
      omega
    have c3 : Nat.Coprime B (2 * U (2 * j + 1)) := Nat.Coprime.mul_right c2 c1
    rw [hUs]
    -- gcd B (2U + 2B) = gcd B (2U)
    show Nat.gcd B (2 * U (2 * j + 1) + 2 * B) = 1
    rw [show 2 * U (2 * j + 1) + 2 * B = 2 * U (2 * j + 1) + B * 2 by grind, Nat.gcd_add_mul_left_right]
    exact c3
  obtain ⟨s, hs⟩ := hsq B (U (2 * j + 1 + 1)) u hcop hu2
  have hm1 := odd_twice_sq hsq hj (2 * j + 1) s (by omega) (by rw [hB, hs])
  have hj0 : j = 0 := by omega
  subst hj0
  -- y = U 3 = 15, so 4u^2 = 16
  have : U 3 = 15 := by decide
  have h16 : 4 * u ^ 2 = 16 := by
    rw [← hy, hn2]
    simpa using this ▸ rfl
  have : u ^ 2 ≤ 4 := by omega
  have : 200 ^ 2 < u ^ 2 := Nat.pow_lt_pow_left hu (by decide)
  omega


theorem X12 : X 12 = 3650401 := by decide
theorem U12 : U 12 = 2107560 := by decide

theorem period156 (n : Nat) : X (n + 12) % 156 = X n % 156 ∧ U (n + 12) % 156 = U n % 156 := by
  have h1 := X_add n 12
  have h2 := U_add n 12
  rw [X12, U12] at h1 h2
  constructor <;> omega

theorem class156 (k i : Nat) : X (12 * k + i) % 156 = X i % 156 ∧ U (12 * k + i) % 156 = U i % 156 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 12 * (k + 1) + i = (12 * k + i) + 12 by omega]
    rw [(period156 _).1, (period156 _).2]
    exact ih

theorem half_index (r : Nat) :
    X (2 * r + 1) = 2 * (X r ^ 2 + 3 * U r ^ 2) + 3 * (2 * X r * U r) ∧
    U (2 * r + 1) = (X r ^ 2 + 3 * U r ^ 2) + 2 * (2 * X r * U r) := by
  rw [X_succ, U_succ, (X_double r).1, (X_double r).2]
  exact ⟨rfl, rfl⟩

theorem jdata (r : Nat) (hr : 1 ≤ r) :
    U (2 * r + 1) = (X r + 3 * U r) * (X r + U r) ∧
    2 * X (2 * r + 1) - 1 = 3 * (2 * (X r + U r) ^ 2 - 1) ∧
    3 * (2 * (X r + U r) ^ 2 - 1) = 2 * (X r + 3 * U r) ^ 2 + 1 ∧
    X r ≤ 3 * U r ∧
    3 * (2 * (X r + U r) ^ 2 - 1) = 13 + 2 * (3 * U r - X r) * (5 * X r + 9 * U r) ∧
    2 * (X r + 3 * U r) + 6 * (X r + 3 * U r) ^ 2 * (X r + U r) =
      (3 * U r - X r) + 9 * (X r + U r) * (2 * (X r + U r) ^ 2 - 1) ∧
    2 * (X r + 3 * U r) + 9 * (X r + U r) * (2 * (X r + U r) ^ 2 - 1) =
      (5 * X r + 9 * U r) + 6 * (X r + 3 * U r) ^ 2 * (X r + U r) ∧
    (X r + 3 * U r) % 2 = 1 ∧ (X r + U r) % 2 = 1 ∧ (3 * U r - X r) % 2 = 1 ∧
    (5 * X r + 9 * U r) % 2 = 1 ∧ (2 * (X r + U r) ^ 2 - 1) % 8 = 1 := by
  have hp := pell r
  have hh := half_index r
  have hpar := parity r
  have hU1 : 1 ≤ U r := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [U_succ]; have := X_pos s; omega
  have hle : X r ≤ 3 * U r := by
    apply Nat.le_of_lt_succ
    apply d2_lt_of_sq
    show X r ^ 2 < (3 * U r + 1) ^ 2
    have : (3 * U r + 1) ^ 2 = 9 * U r ^ 2 + 6 * U r + 1 := by grind
    have : 1 ≤ U r ^ 2 := Nat.pow_pos (by omega)
    omega
  obtain ⟨w, hw⟩ : ∃ w, 3 * U r = X r + w := ⟨3 * U r - X r, by omega⟩
  have ew : 3 * U r - X r = w := by omega
  have hq1 : 1 ≤ (X r + U r) ^ 2 := Nat.pow_pos (by have := X_pos r; omega)
  obtain ⟨M, hM⟩ : ∃ M, 2 * (X r + U r) ^ 2 = M + 1 := ⟨2 * (X r + U r) ^ 2 - 1, by omega⟩
  have eM : 2 * (X r + U r) ^ 2 - 1 = M := by omega
  rw [ew, eM]
  have hq8 : (X r + U r) ^ 2 % 8 = 1 := by
    have : (X r + U r) % 8 = 1 ∨ (X r + U r) % 8 = 3 ∨ (X r + U r) % 8 = 5 ∨ (X r + U r) % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases this with h | h | h | h <;> rw [h]
  refine ⟨?_, ?_, ?_, hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh.2]; grind
  · rw [hh.1]
    have : 3 * M + 1 = 2 * (2 * (X r ^ 2 + 3 * U r ^ 2) + 3 * (2 * X r * U r)) := by grind
    omega
  · grind
  · grind
  · grind
  · grind
  · omega
  · omega
  · omega
  · omega
  · omega


theorem solveJ (A B C jMp jpM e1 T J2 jw jMw : Int) (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1)
    (E1 : A * jMp = 1) (E2 : jpM = jMp) (E3 : jpM * e1 = T) (E4 : J2 * T = jw) (E5 : J2 = 1)
    (E6 : jw = jMw) (E7 : B * jMw = C) : e1 = A * B * C := by
  subst E2 E5 E6
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · have h1 : jpM = 1 := by omega
    subst h1; omega
  · have h1 : jpM = 1 := by omega
    subst h1; omega
  · have h1 : jpM = -1 := by omega
    subst h1; omega
  · have h1 : jpM = -1 := by omega
    subst h1; omega

theorem sqcop : SqCop := by
  intro a b c hc h
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) h

theorem jnat (a : ℕ) {b : ℕ} (hb : Odd b) : jacobiSym (a : ℤ) b = jacobiSym (a : ℤ) (b % (4 * a)) :=
  jacobiSym.mod_right' a hb

theorem jac_core (p q M w w' : ℕ) (hpo : p % 2 = 1) (hwo : w % 2 = 1) (hw'o : w' % 2 = 1)
    (hM8 : M % 8 = 1) (f4 : 3 * M = 2 * p ^ 2 + 1) (f6 : 3 * M = 13 + 2 * w * w')
    (f7 : 2 * p + 6 * p ^ 2 * q = w + 9 * q * M) (f8 : 2 * p + 9 * q * M = w' + 6 * p ^ 2 * q)
    (A B C B' C' : ℤ) (hA : jacobiSym 3 p = A) (hB : jacobiSym 3 w = B) (hC : jacobiSym 13 w = C)
    (hB' : jacobiSym 3 w' = B') (hC' : jacobiSym 13 w' = C')
    (hAv : A = 1 ∨ A = -1) (hBv : B = 1 ∨ B = -1) (hB'v : B' = 1 ∨ B' = -1) :
    jacobiSym (1 + 3 * ((p : ℤ) * q)) M = A * B * C ∧
      jacobiSym (1 - 3 * ((p : ℤ) * q)) M = A * B' * C' := by
  have hMo : Odd M := Nat.odd_iff.mpr (by omega)
  have hpodd : Odd p := Nat.odd_iff.mpr hpo
  have hwodd : Odd w := Nat.odd_iff.mpr hwo
  have hw'odd : Odd w' := Nat.odd_iff.mpr hw'o
  have hM4 : M % 4 = 1 := by omega
  have f4z : (3 : ℤ) * M = 2 * (p : ℤ) ^ 2 + 1 := by exact_mod_cast f4
  have f6z : (3 : ℤ) * M = 13 + 2 * (w : ℤ) * w' := by exact_mod_cast f6
  have f7z : 2 * (p : ℤ) + 6 * (p : ℤ) ^ 2 * q = w + 9 * (q : ℤ) * M := by exact_mod_cast f7
  have f8z : 2 * (p : ℤ) + 9 * (q : ℤ) * M = w' + 6 * (p : ℤ) ^ 2 * q := by exact_mod_cast f8
  -- J(2 | M) = 1
  have J2 : jacobiSym 2 M = 1 := by
    have h := jnat 2 hMo
    simp only [Nat.cast_ofNat, Nat.reduceMul] at h
    rw [h, show M % 8 = 1 by omega, jacobiSym.one_right]
  -- J(p | M) = J(M | p)
  have hpM : jacobiSym p M = jacobiSym M p := jacobiSym.quadratic_reciprocity_one_mod_four' hpodd hM4
  -- J(3 | p) * J(M | p) = 1
  have h3p : jacobiSym 3 p * jacobiSym M p = 1 := by
    rw [← jacobiSym.mul_left]
    have e : ((3 : ℤ) * M) % (p : ℤ) = 1 % (p : ℤ) := by
      rw [show (3 : ℤ) * M = 1 + (p : ℤ) * (2 * p) by rw [f4z]; ring, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' e, jacobiSym.one_left]
  constructor
  · have hT : jacobiSym p M * jacobiSym (1 + 3 * ((p : ℤ) * q)) M =
        jacobiSym ((p : ℤ) + 3 * (p : ℤ) ^ 2 * q) M := by
      rw [← jacobiSym.mul_left]; congr 1; ring
    have hW : jacobiSym 2 M * jacobiSym ((p : ℤ) + 3 * (p : ℤ) ^ 2 * q) M = jacobiSym w M := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      rw [show (2 : ℤ) * ((p : ℤ) + 3 * (p : ℤ) ^ 2 * q) = (w : ℤ) + (M : ℤ) * (9 * q) by
        linear_combination f7z, Int.add_mul_emod_self_left]
    have hwM : jacobiSym w M = jacobiSym M w := jacobiSym.quadratic_reciprocity_one_mod_four' hwodd hM4
    have h3w : jacobiSym 3 w * jacobiSym M w = jacobiSym 13 w := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      rw [show (3 : ℤ) * M = 13 + (w : ℤ) * (2 * w') by rw [f6z]; ring, Int.add_mul_emod_self_left]
    rw [hA] at h3p
    rw [hB, hC] at h3w
    exact solveJ A B C _ _ _ _ _ _ _ hAv hBv h3p hpM hT hW J2 hwM h3w
  · have hT : jacobiSym p M * jacobiSym (1 - 3 * ((p : ℤ) * q)) M =
        jacobiSym ((p : ℤ) - 3 * (p : ℤ) ^ 2 * q) M := by
      rw [← jacobiSym.mul_left]; congr 1; ring
    have hW : jacobiSym 2 M * jacobiSym ((p : ℤ) - 3 * (p : ℤ) ^ 2 * q) M = jacobiSym w' M := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      rw [show (2 : ℤ) * ((p : ℤ) - 3 * (p : ℤ) ^ 2 * q) = (w' : ℤ) + (M : ℤ) * (-(9 * q)) by
        linear_combination f8z, Int.add_mul_emod_self_left]
    have hwM : jacobiSym w' M = jacobiSym M w' :=
      jacobiSym.quadratic_reciprocity_one_mod_four' hw'odd hM4
    have h3w : jacobiSym 3 w' * jacobiSym M w' = jacobiSym 13 w' := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      rw [show (3 : ℤ) * M = 13 + (w' : ℤ) * (2 * w) by rw [f6z]; ring, Int.add_mul_emod_self_left]
    rw [hA] at h3p
    rw [hB', hC'] at h3w
    exact solveJ A B' C' _ _ _ _ _ _ _ hAv hB'v h3p hpM hT hW J2 hwM h3w

theorem j3 {n : ℕ} (hn : Odd n) : jacobiSym 3 n = jacobiSym 3 (n % 12) := by
  have h := jnat 3 hn
  simp only [Nat.cast_ofNat, Nat.reduceMul] at h
  rw [h]

theorem j13 {n : ℕ} (hn : Odd n) : jacobiSym 13 n = jacobiSym 13 (n % 52) := by
  have h := jnat 13 hn
  simp only [Nat.cast_ofNat, Nat.reduceMul] at h
  rw [h]

/-- Both residues `1 + 3 p q` and `1 - 3 p q` are Jacobi non-residues modulo `M`. -/
theorem jac_pm (r : ℕ) (hr : r % 3 = 1) :
    jacobiSym (1 + 3 * (((X r + 3 * U r : ℕ) : ℤ) * ((X r + U r : ℕ) : ℤ))) (2 * (X r + U r) ^ 2 - 1) = -1 ∧
    jacobiSym (1 - 3 * (((X r + 3 * U r : ℕ) : ℤ) * ((X r + U r : ℕ) : ℤ))) (2 * (X r + U r) ^ 2 - 1) = -1 := by
  have d := jdata r (by omega)
  obtain ⟨_, _, f4, hle, f6, f7, f8, hpo, _, hwo, hw'o, hM8⟩ := d
  have hpodd : Odd (X r + 3 * U r) := Nat.odd_iff.mpr hpo
  have hwodd : Odd (3 * U r - X r) := Nat.odd_iff.mpr hwo
  have hw'odd : Odd (5 * X r + 9 * U r) := Nat.odd_iff.mpr hw'o
  have hcl : r % 12 = 1 ∨ r % 12 = 4 ∨ r % 12 = 7 ∨ r % 12 = 10 := by omega
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i, i < 12 ∧ r = 12 * k + i := ⟨r / 12, r % 12, Nat.mod_lt _ (by decide), by omega⟩
  have hc := class156 k i
  rw [show (12 * k + i) % 12 = i by omega] at hcl
  rcases hcl with rfl | rfl | rfl | rfl
  · have hx : X 1 = 2 := by decide
    have hy : U 1 = 1 := by decide
    rw [hx, hy] at hc
    have e1 := jac_core _ _ _ _ _ hpo hwo hw'o hM8 f4 f6 f7 f8 (-1) 1 1 (-1) (-1)
      (by rw [j3 hpodd, show (X (12 * k + 1) + 3 * U (12 * k + 1)) % 12 = 5 by omega]; norm_num)
      (by rw [j3 hwodd, show (3 * U (12 * k + 1) - X (12 * k + 1)) % 12 = 1 by omega]; norm_num)
      (by rw [j13 hwodd, show (3 * U (12 * k + 1) - X (12 * k + 1)) % 52 = 1 by omega]; norm_num)
      (by rw [j3 hw'odd, show (5 * X (12 * k + 1) + 9 * U (12 * k + 1)) % 12 = 7 by omega]; norm_num)
      (by rw [j13 hw'odd, show (5 * X (12 * k + 1) + 9 * U (12 * k + 1)) % 52 = 19 by omega]; norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by rw [e1.1]; norm_num, by rw [e1.2]; norm_num⟩
  · have hx : X 4 = 97 := by decide
    have hy : U 4 = 56 := by decide
    rw [hx, hy] at hc
    have e1 := jac_core _ _ _ _ _ hpo hwo hw'o hM8 f4 f6 f7 f8 1 1 (-1) (-1) 1
      (by rw [j3 hpodd, show (X (12 * k + 4) + 3 * U (12 * k + 4)) % 12 = 1 by omega]; norm_num)
      (by rw [j3 hwodd, show (3 * U (12 * k + 4) - X (12 * k + 4)) % 12 = 11 by omega]; norm_num)
      (by rw [j13 hwodd, show (3 * U (12 * k + 4) - X (12 * k + 4)) % 52 = 19 by omega]; norm_num)
      (by rw [j3 hw'odd, show (5 * X (12 * k + 4) + 9 * U (12 * k + 4)) % 12 = 5 by omega]; norm_num)
      (by rw [j13 hw'odd, show (5 * X (12 * k + 4) + 9 * U (12 * k + 4)) % 52 = 1 by omega]; norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by rw [e1.1]; norm_num, by rw [e1.2]; norm_num⟩
  · have hx : X 7 = 5042 := by decide
    have hy : U 7 = 2911 := by decide
    rw [hx, hy] at hc
    have e1 := jac_core _ _ _ _ _ hpo hwo hw'o hM8 f4 f6 f7 f8 1 (-1) 1 1 (-1)
      (by rw [j3 hpodd, show (X (12 * k + 7) + 3 * U (12 * k + 7)) % 12 = 11 by omega]; norm_num)
      (by rw [j3 hwodd, show (3 * U (12 * k + 7) - X (12 * k + 7)) % 12 = 7 by omega]; norm_num)
      (by rw [j13 hwodd, show (3 * U (12 * k + 7) - X (12 * k + 7)) % 52 = 51 by omega]; norm_num)
      (by rw [j3 hw'odd, show (5 * X (12 * k + 7) + 9 * U (12 * k + 7)) % 12 = 1 by omega]; norm_num)
      (by rw [j13 hw'odd, show (5 * X (12 * k + 7) + 9 * U (12 * k + 7)) % 52 = 33 by omega]; norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by rw [e1.1]; norm_num, by rw [e1.2]; norm_num⟩
  · have hx : X 10 = 262087 := by decide
    have hy : U 10 = 151316 := by decide
    rw [hx, hy] at hc
    have e1 := jac_core _ _ _ _ _ hpo hwo hw'o hM8 f4 f6 f7 f8 (-1) (-1) (-1) 1 1
      (by rw [j3 hpodd, show (X (12 * k + 10) + 3 * U (12 * k + 10)) % 12 = 7 by omega]; norm_num)
      (by rw [j3 hwodd, show (3 * U (12 * k + 10) - X (12 * k + 10)) % 12 = 5 by omega]; norm_num)
      (by rw [j13 hwodd, show (3 * U (12 * k + 10) - X (12 * k + 10)) % 52 = 33 by omega]; norm_num)
      (by rw [j3 hw'odd, show (5 * X (12 * k + 10) + 9 * U (12 * k + 10)) % 12 = 11 by omega]; norm_num)
      (by rw [j13 hw'odd, show (5 * X (12 * k + 10) + 9 * U (12 * k + 10)) % 52 = 51 by omega]; norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by rw [e1.1]; norm_num, by rw [e1.2]; norm_num⟩

theorem jackill : JacKill := by
  intro r hr z
  have d := jdata r (by omega)
  have hN := d.2.1
  have hUb := d.1
  have hM8 := d.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨jp, jm⟩ := jac_pm r hr
  set M := 2 * (X r + U r) ^ 2 - 1 with hMdef
  have hMo : Odd M := Nat.odd_iff.mpr (by omega)
  haveI : NeZero M := ⟨by omega⟩
  haveI : NeZero (3 : ℕ) := ⟨by decide⟩
  have hUz : ((U (2 * r + 1) : ℕ) : ℤ) = ((X r + 3 * U r : ℕ) : ℤ) * ((X r + U r : ℕ) : ℤ) := by
    rw [hUb, Nat.cast_mul]
  have jneg2 : jacobiSym (-2) M = 1 := by
    rw [jacobiSym.mod_right (-2) hMo, show (-2 : ℤ).natAbs = 2 by decide,
      show M % (4 * 2) = 1 by omega, jacobiSym.one_right]
  -- the two target symbols
  have T1 : jacobiSym (-2 + 6 * ((U (2 * r + 1) : ℕ) : ℤ)) (3 * M) = -1 := by
    rw [jacobiSym.mul_right]
    have a3 : jacobiSym (-2 + 6 * ((U (2 * r + 1) : ℕ) : ℤ)) 3 = 1 := by
      rw [jacobiSym.mod_left' (b := 3) (a₂ := 1) (by push_cast; omega), jacobiSym.one_left]
    rw [a3, one_mul, hUz,
      show (-2 : ℤ) + 6 * (((X r + 3 * U r : ℕ) : ℤ) * ((X r + U r : ℕ) : ℤ)) =
        (-2) * (1 - 3 * (((X r + 3 * U r : ℕ) : ℤ) * ((X r + U r : ℕ) : ℤ))) by ring,
      jacobiSym.mul_left, jneg2, one_mul, jm]
  have T2 : jacobiSym (-2 - 6 * ((U (2 * r + 1) : ℕ) : ℤ)) (3 * M) = -1 := by
    rw [jacobiSym.mul_right]
    have a3 : jacobiSym (-2 - 6 * ((U (2 * r + 1) : ℕ) : ℤ)) 3 = 1 := by
      rw [jacobiSym.mod_left' (b := 3) (a₂ := 1) (by push_cast; omega), jacobiSym.one_left]
    rw [a3, one_mul, hUz,
      show (-2 : ℤ) - 6 * (((X r + 3 * U r : ℕ) : ℤ) * ((X r + U r : ℕ) : ℤ)) =
        (-2) * (1 + 3 * (((X r + 3 * U r : ℕ) : ℤ) * ((X r + U r : ℕ) : ℤ))) by ring,
      jacobiSym.mul_left, jneg2, one_mul, jp]
  rw [hN]
  constructor
  · intro h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    push_cast at h'
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one T1
    refine ⟨(z : ZMod (3 * M)), ?_⟩
    push_cast
    linear_combination (-1 : ZMod (3 * M)) * h'
  · intro h
    have h' := (ZMod.natCast_eq_natCast_iff' (z ^ 2 + 2 + 6 * U (2 * r + 1)) 0 (3 * M)).mpr
      (by rw [h]; simp)
    push_cast at h'
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one T2
    refine ⟨(z : ZMod (3 * M)), ?_⟩
    push_cast
    linear_combination (-1 : ZMod (3 * M)) * h'

end D2Q

theorem OMA.solution : OMA.R_oeis_a230494_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a230494_R1_H1_R1.H2
  exact D2Q.core_main D2Q.sqcop D2Q.jackill
