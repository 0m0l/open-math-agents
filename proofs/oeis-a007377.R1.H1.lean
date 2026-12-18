import OMAReductions.R_oeis_a007377_R1

-- Step oeis-a007377.R1.H1: hypothesis H1 of reduction oeis-a007377.R1
-- Credit: @masmt555
-- H1 := ∀ k : ℕ, 62588 ≤ k → k ≤ 10 ^ 9 → 0 ∈ Nat.digits 10 (2 ^ k)

namespace A7377

/-- One bignum sweep.  Bits `p, p-1, ...` of `T = 2^(k0+L) / 10^m` are the binary digits of
`frac (2^k / 10^m)`; `S` keeps the positions whose digit was not yet certified to be `0`. -/
def go (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ S => Nat.beq S 0)
    (fun _ ih T S =>
      ih (Nat.div T 10)
        (Nat.land S (Nat.lor (Nat.lor (Nat.lor T (Nat.mul T 2)) (Nat.mul T 4))
          (Nat.mul (Nat.land T (Nat.mul T 2)) 8)))) n

def start (W N j : Nat) : Nat :=
  Nat.mod (Nat.pow (Nat.mod (Nat.pow 2 W) (Nat.pow 10 N)) j) (Nat.pow 10 N)

def chk (W N n j : Nat) : Bool :=
  go n (Nat.div (Nat.shiftLeft (start W N j) (Nat.add W 4)) 10)
    (Nat.mul (Nat.sub (Nat.pow 2 W) 1) 16)

theorem go_succ (n T S : Nat) : go (n+1) T S = go n (T / 10)
    (S &&& (((T ||| T * 2) ||| T * 4) ||| ((T &&& T * 2) * 8))) := rfl

theorem tb (T c p : Nat) (h : c ≤ p) : (T * 2 ^ c).testBit p = T.testBit (p - c) := by
  rw [mul_comm, Nat.testBit_two_pow_mul]; simp [h]

theorem go_sound (n : Nat) : ∀ T S p : Nat, go n T S = true → S.testBit p = true → 4 ≤ p →
    ∃ m < n, (T / 10 ^ m).testBit p = false ∧ (T / 10 ^ m).testBit (p-1) = false ∧
      (T / 10 ^ m).testBit (p-2) = false ∧
      ((T / 10 ^ m).testBit (p-3) = false ∨ (T / 10 ^ m).testBit (p-4) = false) := by
  induction n with
  | zero =>
    intro T S p h hS hp
    have : S = 0 := Nat.eq_of_beq_eq_true h
    simp [this] at hS
  | succ n ih =>
    intro T S p h hS hp
    rw [go_succ] at h
    by_cases hO : (((T ||| T * 2) ||| T * 4) ||| ((T &&& T * 2) * 8)).testBit p = true
    · obtain ⟨m, hm, h'⟩ := ih _ _ p h (by rw [Nat.testBit_and, hS, hO]; rfl) hp
      refine ⟨m+1, by omega, ?_⟩
      rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h'
      exact h'
    · refine ⟨0, by omega, ?_⟩
      have e1 : (T * 2).testBit p = T.testBit (p-1) := tb T 1 p (by omega)
      have e2 : (T * 4).testBit p = T.testBit (p-2) := tb T 2 p (by omega)
      have e3 : ((T &&& T * 2) * 8).testBit p = (T &&& T*2).testBit (p-3) :=
        tb _ 3 p (by omega)
      have e4 : (T * 2).testBit (p-3) = T.testBit (p-4) := by
        have := tb T 1 (p-3) (by omega)
        rw [show p - 3 - 1 = p - 4 by omega] at this
        simpa using this
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, e1, e2, e3, Nat.testBit_and, e4] at hO
      simp only [pow_zero, Nat.div_one]
      revert hO
      cases T.testBit p <;> cases T.testBit (p-1) <;> cases T.testBit (p-2) <;>
        cases T.testBit (p-3) <;> cases T.testBit (p-4) <;> simp

theorem small_mod (V : Nat) (h4 : V.testBit 4 = false) (h3 : V.testBit 3 = false)
    (h2 : V.testBit 2 = false) (h1 : V.testBit 1 = false ∨ V.testBit 0 = false) : V % 32 < 3 := by
  have key : ∀ r < 32, r.testBit 4 = false → r.testBit 3 = false → r.testBit 2 = false →
      (r.testBit 1 = false ∨ r.testBit 0 = false) → r < 3 := by decide
  have e : ∀ i, i < 5 → (V % 32).testBit i = V.testBit i := by
    intro i hi
    have := Nat.testBit_mod_two_pow V 5 i
    simpa [hi] using this
  exact key _ (Nat.mod_lt _ (by norm_num)) (by rw [e 4 (by omega)]; exact h4)
    (by rw [e 3 (by omega)]; exact h3) (by rw [e 2 (by omega)]; exact h2)
    (by rw [e 1 (by omega), e 0 (by omega)]; exact h1)

theorem frac_small (X D : Nat) (hD : 0 < D) (h : 32 * X / D % 32 < 3) : 10 * (X % D) < D := by
  have hX := Nat.div_add_mod X D
  have hv := Nat.mod_lt X hD
  set u := X / D
  set v := X % D
  have e : 32 * X / D = 32 * v / D + 32 * u := by
    rw [← hX, show 32 * (D * u + v) = 32 * v + D * (32 * u) by ring, Nat.add_mul_div_left _ _ hD]
  rw [e, Nat.add_mul_mod_self_left] at h
  have h32 : 32 * v / D < 32 := by rw [Nat.div_lt_iff_lt_mul hD]; omega
  rw [Nat.mod_eq_of_lt h32, Nat.div_lt_iff_lt_mul hD] at h
  omega

theorem bits_zero (a L p m : Nat) (hp : 4 ≤ p) (hL : p + 1 ≤ L)
    (h0 : (a * 2 ^ L / 10 ^ m).testBit p = false)
    (h1 : (a * 2 ^ L / 10 ^ m).testBit (p-1) = false)
    (h2 : (a * 2 ^ L / 10 ^ m).testBit (p-2) = false)
    (h3 : (a * 2 ^ L / 10 ^ m).testBit (p-3) = false ∨
      (a * 2 ^ L / 10 ^ m).testBit (p-4) = false) :
    10 * ((a * 2 ^ (L - 1 - p)) % 10 ^ m) < 10 ^ m := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 4 := ⟨p - 4, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, L = q + 5 + i := ⟨L - (q + 5), by omega⟩
  rw [show q + 5 + i - 1 - (q + 4) = i by omega]
  apply frac_small _ _ (by positivity)
  have hV : 32 * (a * 2 ^ i) / 10 ^ m = a * 2 ^ (q + 5 + i) / 10 ^ m / 2 ^ q := by
    rw [Nat.div_div_eq_div_mul,
      show a * 2 ^ (q + 5 + i) = (32 * (a * 2 ^ i)) * 2 ^ q by rw [pow_add, pow_add]; ring,
      Nat.mul_div_mul_right _ _ (by positivity)]
  rw [hV]
  generalize a * 2 ^ (q + 5 + i) / 10 ^ m = U at *
  have e : ∀ t, (U / 2 ^ q).testBit t = U.testBit (q + t) := by
    intro t; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  apply small_mod <;> simp only [e]
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem start_modEq (W N j m : Nat) (hm : m ≤ N) :
    start W N j ≡ 2 ^ (W * j) [MOD 10 ^ m] := by
  have h : start W N j = ((2 ^ W % 10 ^ N) ^ j) % 10 ^ N := rfl
  rw [h, pow_mul]
  have : ((2 ^ W % 10 ^ N) ^ j) % 10 ^ N ≡ (2 ^ W) ^ j [MOD 10 ^ N] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).pow j)
  exact this.of_dvd (pow_dvd_pow 10 hm)

theorem digit_zero (k m : Nat) (hk : 10 ^ m ≤ 2 ^ k)
    (h : 10 * (2 ^ k % 10 ^ (m+1)) < 10 ^ (m+1)) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have hl : m < (Nat.digits 10 (2 ^ k)).length :=
    (Nat.lt_digits_length_iff (by norm_num) _).2 hk
  have hg := Nat.getD_digits (2 ^ k) m (b := 10) (by norm_num)
  have hz : 2 ^ k / 10 ^ m % 10 = 0 := by
    have : 2 ^ k % 10 ^ (m+1) / 10 ^ m = 2 ^ k / 10 ^ m % 10 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [← this]
    apply Nat.div_eq_of_lt
    rw [pow_succ] at h
    rw [pow_succ]
    omega
  rw [hz, List.getD_eq_getElem _ _ hl] at hg
  rw [← hg]
  exact List.getElem_mem hl

theorem chk_sound (W N n j i : Nat) (hc : chk W N n j = true) (hn : n ≤ N) (hi : i < W)
    (hk : 10 ^ n ≤ 2 ^ (W * j + i)) : 0 ∈ Nat.digits 10 (2 ^ (W * j + i)) := by
  have hc' : go n ((start W N j) <<< (W + 4) / 10) ((2 ^ W - 1) * 2 ^ 4) = true := hc
  have hS : ((2 ^ W - 1) * 2 ^ 4).testBit (W + 3 - i) = true := by
    rw [tb _ _ _ (by omega), Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨m, hm, h0, h1, h2, h3⟩ := go_sound n _ _ _ hc' hS (by omega)
  rw [Nat.shiftLeft_eq, Nat.div_div_eq_div_mul, ← pow_succ'] at h0 h1 h2 h3
  have := bits_zero _ _ _ _ (by omega) (by omega) h0 h1 h2 h3
  rw [show W + 4 - 1 - (W + 3 - i) = i by omega] at this
  have hmod : start W N j * 2 ^ i ≡ 2 ^ (W * j + i) [MOD 10 ^ (m+1)] := by
    rw [pow_add 2 (W * j) i]; exact (start_modEq W N j (m+1) (by omega)).mul_right _
  rw [hmod] at this
  exact digit_zero _ m (le_trans (Nat.pow_le_pow_right (by norm_num) hm.le) hk) this

set_option maxHeartbeats 400000000 in
theorem all (j : Nat) (hj : j < 500) : chk 2000001 224 218 j = true := by
  interval_cases j <;> decide +kernel

theorem main (k : Nat) (h1 : 62588 ≤ k) (h2 : k ≤ 10 ^ 9) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have hj : k / 2000001 < 500 := by omega
  have e : 2000001 * (k / 2000001) + k % 2000001 = k := Nat.div_add_mod k 2000001
  have hk : 10 ^ 218 ≤ 2 ^ k := by
    calc 10 ^ 218 ≤ (2 ^ 4) ^ 218 := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ 872 := by rw [← pow_mul]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := chk_sound 2000001 224 218 (k / 2000001) (k % 2000001) (all _ hj) (by norm_num)
    (Nat.mod_lt _ (by norm_num)) (by rw [e]; exact hk)
  rwa [e] at this

end A7377

theorem OMA.solution : OMA.R_oeis_a007377_R1.H1 := by
  intro k h1 h2
  exact A7377.main k h1 h2
