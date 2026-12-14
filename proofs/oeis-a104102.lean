import OMAStatements.S_oeis_a104102

open OMA.S_oeis_a104102

/-! Kernel arithmetic: `Nat.rec` and the raw operations `Nat.mul`, `Nat.mod`, ..., which the kernel
evaluates on literals directly. `pm m f b e acc = acc * b ^ e % m` when `e < 2 ^ f`. -/
def pm (m f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => Nat.mod acc m)
    (fun _ ih b e acc => cond (Nat.beq e 0) (Nat.mod acc m)
      (ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
        (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc))) f

theorem ps m f : ∀ b e acc, e < 2 ^ f → pm m f b e acc = acc * b ^ e % m := by
  induction f with
  | zero =>
    intro b e acc he
    obtain rfl : e = 0 := by simpa using he
    show acc % m = _; simp
  | succ f ih =>
    intro b e acc he
    show cond (Nat.beq e 0) _ (pm m f (b * b % m) (e / 2) (cond (Nat.beq (e % 2) 1) (acc * b % m) acc)) = _
    simp only [cond_eq_ite, Nat.beq_eq]
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · simp; rfl
    rw [if_neg h0.ne', ih _ _ _ (by rw [pow_succ] at he; omega)]
    have hb : (b * b % m) ^ (e / 2) ≡ b ^ (2 * (e / 2)) [MOD m] := by
      rw [pow_mul, sq]; exact (Nat.mod_modEq _ _).pow _
    rcases Nat.mod_two_eq_zero_or_one e with hr | hr
    · rw [if_neg (by omega)]
      have := hb.mul_left acc
      rwa [← (by omega : e = 2 * (e / 2))] at this
    · rw [if_pos hr, show b ^ e = b * b ^ (2 * (e / 2)) by rw [← pow_succ']; congr 1; omega,
        ← mul_assoc]
      exact (Nat.mod_modEq (acc * b) m).mul hb

/-- `151#`, the product of the first 36 primes. -/
def P : ℕ := 225319534991831177328890236228992001350685163362356544091910

/-- A prime `m > 151` is coprime to `151#` and passes Fermat's test to base 2. -/
def T (m : ℕ) : Bool := Nat.beq (Nat.gcd m P) 1 && Nat.beq (pm m 200 2 (Nat.sub m 1) 1) 1

theorem tp {m : ℕ} (hm : m.Prime) (hl : 151 < m) (hs : m < 2 ^ 200) : T m := by
  have := Fact.mk hm
  have h2 : (2 : ZMod m) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 m).1 (by simpa using h)
    have := Nat.le_of_dvd two_pos this; omega
  have h := ZMod.pow_card_sub_one_eq_one h2
  have : ((2 ^ (m - 1) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm.one_lt] at this
  have hc : Nat.gcd m P = 1 := hm.coprime_iff_not_dvd.2 fun hd => by
    rw [show P = primorial 151 by decide +kernel, hm.dvd_primorial_iff] at hd; omega
  simp [T, hc, ps m 200 2 (m - 1) 1 (by omega), this]

/-- The number of `m ∈ [s, s + L)` that pass `T`. -/
def C (s L : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun L ih => Nat.add ih (cond (T (Nat.add s L)) 1 0)) L

theorem cs s L : C s (L + 1) = C s L + if T (s + L) then 1 else 0 := by
  show Nat.add (C s L) (cond (T (Nat.add s L)) 1 0) = _
  cases T (s + L) <;> rfl

theorem cl s (hs : 151 < s) L (h : s + L ≤ 2 ^ 200) :
    ((Finset.Ico s (s + L)).filter Nat.Prime).card ≤ C s L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← add_assoc, ← Finset.insert_Ico_right_eq_Ico_add_one (Nat.le_add_right s L),
      Finset.filter_insert, cs]
    have := ih (by omega)
    split_ifs with hp ht
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · exact absurd (tp hp (by omega) (by omega)) ht
    all_goals omega

theorem ca s L₁ L₂ : C s (L₁ + L₂) = C s L₁ + C (s + L₁) L₂ := by
  induction L₂ with
  | zero => rfl
  | succ L ih => rw [← add_assoc, cs, ih, cs, add_assoc s L₁ L]; ring

/-! Each block is a separate declaration, so the kernel frees its cache between blocks. -/

theorem b0 : C P 2000 = 13 := by decide +kernel
theorem b1 : C (P + 2000) 2000 = 11 := by decide +kernel
theorem b2 : C (P + 4000) 2000 = 7 := by decide +kernel
theorem b3 : C (P + 6000) 2000 = 14 := by decide +kernel
theorem b4 : C (P + 8000) 2000 = 12 := by decide +kernel
theorem b5 : C (P + 10000) 2000 = 13 := by decide +kernel
theorem b6 : C (P + 12000) 2000 = 19 := by decide +kernel
theorem b7 : C (P + 14000) 2000 = 12 := by decide +kernel
theorem b8 : C (P + 16000) 2000 = 11 := by decide +kernel
theorem b9 : C (P + 18000) 2000 = 14 := by decide +kernel
theorem c0 : C (P + 20000) 2000 = 12 := by decide +kernel
theorem c1 : C (P + 22000) 2000 = 16 := by decide +kernel
theorem c2 : C (P + 24000) 649 = 2 := by decide +kernel

theorem pn {k m} (h : Nat.count Nat.Prime m = k) (hm : m.Prime) : Nat.nth Nat.Prime k = m :=
  h ▸ Nat.nth_count hm

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a104102.main) := fun h => by
  have := h 36 (by norm_num)
  have h37 : p 37 = 157 := pn (by decide +kernel) (by norm_num)
  rw [h37, a, h37, show p 36 = 151 from pn (by decide +kernel) (by norm_num),
    show primorial 151 = P by decide +kernel] at this
  have h1 := cl P (by norm_num [P]) (2000 + 2000 + 2000 + 2000 + 2000 + 2000 + 2000 + 2000 + 2000
    + 2000 + 2000 + 2000 + 649) (by norm_num [P])
  simp only [ca, b0] at h1
  norm_num only [b1, b2, b3, b4, b5, b6, b7, b8, b9, c0, c1, c2] at h1 this
  omega
