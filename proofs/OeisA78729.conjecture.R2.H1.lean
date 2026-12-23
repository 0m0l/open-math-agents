import OMAReductions.R_OeisA78729_conjecture_R2

-- Step OeisA78729.conjecture.R2.H1: hypothesis H1 of reduction OeisA78729.conjecture.R2
-- Credit: @markgoho
-- Each witness k is certified by Lucas' test: N - 1 is a product of consecutive integers, so all
-- its prime factors are at most k + n, and a primitive root a is checked by binary modular powers.

namespace OMA.A78729

def mp (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc => mp N f (b * b % N) (e / 2) (if e % 2 = 1 then acc * b % N else acc)

theorem mp_spec (N : ℕ) : ∀ f b e acc, e < 2 ^ f → mp N f b e acc ≡ acc * b ^ e [MOD N] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp only [mp, pow_zero, mul_one]
    exact Nat.ModEq.refl _
  | succ f ih =>
    intro b e acc he
    simp only [mp]
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    refine (ih (b * b % N) (e / 2) _ he2).trans ?_
    have hb : (b * b % N) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD N] := (Nat.mod_modEq _ _).pow _
    have hbe : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [if_neg (by omega), hbe, h, pow_zero, mul_one]
      exact hb.mul_left acc
    · rw [if_pos h, hbe, h, pow_one]
      have h1 := (Nat.mod_modEq (acc * b) N).mul hb
      have e2 : acc * b * (b * b) ^ (e / 2) = acc * ((b * b) ^ (e / 2) * b) := by ring
      rw [e2] at h1
      exact h1

theorem mp_iff (N f a e : ℕ) (hN : 1 < N) (he : e < 2 ^ f) :
    mp N f a e 1 % N = 1 ↔ ((a : ℕ) : ZMod N) ^ e = 1 := by
  have h := mp_spec N f a e 1 he
  rw [one_mul] at h
  have h1 : ((a : ℕ) : ZMod N) ^ e = 1 ↔ a ^ e ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  rw [h1]
  have h2 : 1 % N = 1 := Nat.mod_eq_of_lt hN
  constructor
  · intro hm
    have : a ^ e % N = 1 % N := by rw [h2, ← hm]; exact h.symm
    exact this
  · intro hm
    have : mp N f a e 1 % N = 1 % N := h.trans hm
    rw [this, h2]

def prodc (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodc k n * (k + n + 1)

theorem prodc_eq (k n : ℕ) : ∏ i ∈ Finset.range n, (k + i + 1) = prodc k n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.prod_range_succ, ih, prodc]

theorem prime_le (k q : ℕ) (hq : q.Prime) : ∀ n, q ∣ prodc k n → q ≤ k + n := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [prodc, Nat.dvd_one] at h
    exact absurd h hq.ne_one
  | succ n ih =>
    intro h
    rw [prodc] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := ih h; omega
    · exact Nat.le_of_dvd (by omega) h

def Chk (n k a : ℕ) : Prop :=
  1 ≤ prodc k n ∧ prodc k n < 2 ^ (9 * n) ∧
  mp (prodc k n + 1) (9 * n) a (prodc k n) 1 % (prodc k n + 1) = 1 ∧
  ∀ q < k + n + 1, 2 ≤ q → prodc k n % q = 0 →
    mp (prodc k n + 1) (9 * n) a (prodc k n / q) 1 % (prodc k n + 1) ≠ 1

instance (n k a : ℕ) : Decidable (Chk n k a) := by
  unfold Chk
  infer_instance

theorem fin (n k a : ℕ) (hk : 0 < k) (h : Chk n k a) :
    ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range n, (k + i + 1)).Prime := by
  refine ⟨k, hk, ?_⟩
  rw [prodc_eq, add_comm]
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hN : 1 < prodc k n + 1 := by omega
  apply lucas_primality (prodc k n + 1) ((a : ℕ) : ZMod (prodc k n + 1))
  · rw [Nat.add_sub_cancel]
    exact (mp_iff _ _ a _ hN h2).mp h3
  · intro q hq hdvd
    rw [Nat.add_sub_cancel] at hdvd ⊢
    intro hc
    have hle := prime_le k q hq n hdvd
    have hlt : prodc k n / q < 2 ^ (9 * n) := lt_of_le_of_lt (Nat.div_le_self _ _) h2
    exact h4 q (by omega) hq.two_le (Nat.mod_eq_zero_of_dvd hdvd) ((mp_iff _ _ a _ hN hlt).mpr hc)

set_option maxHeartbeats 0 in
theorem c1 : Chk 1 1 2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : Chk 2 1 3 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : Chk 3 2 2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : Chk 5 2 17 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : Chk 6 2 13 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : Chk 7 3 11 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : Chk 8 3 31 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : Chk 9 5 31 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : Chk 10 1 26 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c11 : Chk 11 2 41 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c12 : Chk 12 9 23 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c13 : Chk 13 4 23 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14 : Chk 14 2 46 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c15 : Chk 15 8 41 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c16 : Chk 16 5 23 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c17 : Chk 17 5 71 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c18 : Chk 18 3 23 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c19 : Chk 19 4 37 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c20 : Chk 20 7 43 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c21 : Chk 21 5 31 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c22 : Chk 22 6 61 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c23 : Chk 23 18 73 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c24 : Chk 24 24 137 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c25 : Chk 25 10 41 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c26 : Chk 26 1 37 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c27 : Chk 27 11 61 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c28 : Chk 28 2 61 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c29 : Chk 29 8 47 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c30 : Chk 30 22 71 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c31 : Chk 31 6 82 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c32 : Chk 32 6 73 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c33 : Chk 33 38 113 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c34 : Chk 34 4 67 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c35 : Chk 35 6 137 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c36 : Chk 36 1 67 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c37 : Chk 37 13 53 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c38 : Chk 38 4 71 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c39 : Chk 39 77 61 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c40 : Chk 40 1 43 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c41 : Chk 41 2 67 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c42 : Chk 42 14 101 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c43 : Chk 43 18 137 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c44 : Chk 44 11 97 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c45 : Chk 45 16 103 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c46 : Chk 46 5 53 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c47 : Chk 47 2 53 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c48 : Chk 48 13 97 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c49 : Chk 49 7 59 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c50 : Chk 50 20 71 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c51 : Chk 51 22 83 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c52 : Chk 52 16 71 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c53 : Chk 53 13 71 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c54 : Chk 54 39 113 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c55 : Chk 55 15 113 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c56 : Chk 56 5 79 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c57 : Chk 57 7 67 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c58 : Chk 58 12 179 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c59 : Chk 59 14 113 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c60 : Chk 60 4 127 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c61 : Chk 61 14 107 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c62 : Chk 62 81 158 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c63 : Chk 63 45 163 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c64 : Chk 64 50 163 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c65 : Chk 65 38 113 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c66 : Chk 66 42 109 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c67 : Chk 67 5 163 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c68 : Chk 68 10 173 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c69 : Chk 69 60 163 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c70 : Chk 70 56 137 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c71 : Chk 71 15 163 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c72 : Chk 72 1 149 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c73 : Chk 73 45 167 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c74 : Chk 74 25 131 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c75 : Chk 75 53 131 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c76 : Chk 76 1 89 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c77 : Chk 77 23 109 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c78 : Chk 78 12 97 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c79 : Chk 79 3 127 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c80 : Chk 80 61 271 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c81 : Chk 81 30 157 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c82 : Chk 82 68 163 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c83 : Chk 83 26 113 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c84 : Chk 84 154 317 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c85 : Chk 85 20 181 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c86 : Chk 86 15 139 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c87 : Chk 87 124 214 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c88 : Chk 88 18 131 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c89 : Chk 89 2 101 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c90 : Chk 90 77 229 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c91 : Chk 91 205 193 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c92 : Chk 92 13 197 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c93 : Chk 93 105 101 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c94 : Chk 94 37 137 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c95 : Chk 95 5 163 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c96 : Chk 96 93 193 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c97 : Chk 97 6 109 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c98 : Chk 98 23 131 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c99 : Chk 99 6 107 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c100 : Chk 100 54 191 := by decide +kernel

end OMA.A78729

theorem OMA.solution : OMA.R_OeisA78729_conjecture_R2.H1 := by
  intro n h0 h100 h4
  interval_cases n
  · exact OMA.A78729.fin 1 1 2 (by norm_num) OMA.A78729.c1
  · exact OMA.A78729.fin 2 1 3 (by norm_num) OMA.A78729.c2
  · exact OMA.A78729.fin 3 2 2 (by norm_num) OMA.A78729.c3
  · omega
  · exact OMA.A78729.fin 5 2 17 (by norm_num) OMA.A78729.c5
  · exact OMA.A78729.fin 6 2 13 (by norm_num) OMA.A78729.c6
  · exact OMA.A78729.fin 7 3 11 (by norm_num) OMA.A78729.c7
  · exact OMA.A78729.fin 8 3 31 (by norm_num) OMA.A78729.c8
  · exact OMA.A78729.fin 9 5 31 (by norm_num) OMA.A78729.c9
  · exact OMA.A78729.fin 10 1 26 (by norm_num) OMA.A78729.c10
  · exact OMA.A78729.fin 11 2 41 (by norm_num) OMA.A78729.c11
  · exact OMA.A78729.fin 12 9 23 (by norm_num) OMA.A78729.c12
  · exact OMA.A78729.fin 13 4 23 (by norm_num) OMA.A78729.c13
  · exact OMA.A78729.fin 14 2 46 (by norm_num) OMA.A78729.c14
  · exact OMA.A78729.fin 15 8 41 (by norm_num) OMA.A78729.c15
  · exact OMA.A78729.fin 16 5 23 (by norm_num) OMA.A78729.c16
  · exact OMA.A78729.fin 17 5 71 (by norm_num) OMA.A78729.c17
  · exact OMA.A78729.fin 18 3 23 (by norm_num) OMA.A78729.c18
  · exact OMA.A78729.fin 19 4 37 (by norm_num) OMA.A78729.c19
  · exact OMA.A78729.fin 20 7 43 (by norm_num) OMA.A78729.c20
  · exact OMA.A78729.fin 21 5 31 (by norm_num) OMA.A78729.c21
  · exact OMA.A78729.fin 22 6 61 (by norm_num) OMA.A78729.c22
  · exact OMA.A78729.fin 23 18 73 (by norm_num) OMA.A78729.c23
  · exact OMA.A78729.fin 24 24 137 (by norm_num) OMA.A78729.c24
  · exact OMA.A78729.fin 25 10 41 (by norm_num) OMA.A78729.c25
  · exact OMA.A78729.fin 26 1 37 (by norm_num) OMA.A78729.c26
  · exact OMA.A78729.fin 27 11 61 (by norm_num) OMA.A78729.c27
  · exact OMA.A78729.fin 28 2 61 (by norm_num) OMA.A78729.c28
  · exact OMA.A78729.fin 29 8 47 (by norm_num) OMA.A78729.c29
  · exact OMA.A78729.fin 30 22 71 (by norm_num) OMA.A78729.c30
  · exact OMA.A78729.fin 31 6 82 (by norm_num) OMA.A78729.c31
  · exact OMA.A78729.fin 32 6 73 (by norm_num) OMA.A78729.c32
  · exact OMA.A78729.fin 33 38 113 (by norm_num) OMA.A78729.c33
  · exact OMA.A78729.fin 34 4 67 (by norm_num) OMA.A78729.c34
  · exact OMA.A78729.fin 35 6 137 (by norm_num) OMA.A78729.c35
  · exact OMA.A78729.fin 36 1 67 (by norm_num) OMA.A78729.c36
  · exact OMA.A78729.fin 37 13 53 (by norm_num) OMA.A78729.c37
  · exact OMA.A78729.fin 38 4 71 (by norm_num) OMA.A78729.c38
  · exact OMA.A78729.fin 39 77 61 (by norm_num) OMA.A78729.c39
  · exact OMA.A78729.fin 40 1 43 (by norm_num) OMA.A78729.c40
  · exact OMA.A78729.fin 41 2 67 (by norm_num) OMA.A78729.c41
  · exact OMA.A78729.fin 42 14 101 (by norm_num) OMA.A78729.c42
  · exact OMA.A78729.fin 43 18 137 (by norm_num) OMA.A78729.c43
  · exact OMA.A78729.fin 44 11 97 (by norm_num) OMA.A78729.c44
  · exact OMA.A78729.fin 45 16 103 (by norm_num) OMA.A78729.c45
  · exact OMA.A78729.fin 46 5 53 (by norm_num) OMA.A78729.c46
  · exact OMA.A78729.fin 47 2 53 (by norm_num) OMA.A78729.c47
  · exact OMA.A78729.fin 48 13 97 (by norm_num) OMA.A78729.c48
  · exact OMA.A78729.fin 49 7 59 (by norm_num) OMA.A78729.c49
  · exact OMA.A78729.fin 50 20 71 (by norm_num) OMA.A78729.c50
  · exact OMA.A78729.fin 51 22 83 (by norm_num) OMA.A78729.c51
  · exact OMA.A78729.fin 52 16 71 (by norm_num) OMA.A78729.c52
  · exact OMA.A78729.fin 53 13 71 (by norm_num) OMA.A78729.c53
  · exact OMA.A78729.fin 54 39 113 (by norm_num) OMA.A78729.c54
  · exact OMA.A78729.fin 55 15 113 (by norm_num) OMA.A78729.c55
  · exact OMA.A78729.fin 56 5 79 (by norm_num) OMA.A78729.c56
  · exact OMA.A78729.fin 57 7 67 (by norm_num) OMA.A78729.c57
  · exact OMA.A78729.fin 58 12 179 (by norm_num) OMA.A78729.c58
  · exact OMA.A78729.fin 59 14 113 (by norm_num) OMA.A78729.c59
  · exact OMA.A78729.fin 60 4 127 (by norm_num) OMA.A78729.c60
  · exact OMA.A78729.fin 61 14 107 (by norm_num) OMA.A78729.c61
  · exact OMA.A78729.fin 62 81 158 (by norm_num) OMA.A78729.c62
  · exact OMA.A78729.fin 63 45 163 (by norm_num) OMA.A78729.c63
  · exact OMA.A78729.fin 64 50 163 (by norm_num) OMA.A78729.c64
  · exact OMA.A78729.fin 65 38 113 (by norm_num) OMA.A78729.c65
  · exact OMA.A78729.fin 66 42 109 (by norm_num) OMA.A78729.c66
  · exact OMA.A78729.fin 67 5 163 (by norm_num) OMA.A78729.c67
  · exact OMA.A78729.fin 68 10 173 (by norm_num) OMA.A78729.c68
  · exact OMA.A78729.fin 69 60 163 (by norm_num) OMA.A78729.c69
  · exact OMA.A78729.fin 70 56 137 (by norm_num) OMA.A78729.c70
  · exact OMA.A78729.fin 71 15 163 (by norm_num) OMA.A78729.c71
  · exact OMA.A78729.fin 72 1 149 (by norm_num) OMA.A78729.c72
  · exact OMA.A78729.fin 73 45 167 (by norm_num) OMA.A78729.c73
  · exact OMA.A78729.fin 74 25 131 (by norm_num) OMA.A78729.c74
  · exact OMA.A78729.fin 75 53 131 (by norm_num) OMA.A78729.c75
  · exact OMA.A78729.fin 76 1 89 (by norm_num) OMA.A78729.c76
  · exact OMA.A78729.fin 77 23 109 (by norm_num) OMA.A78729.c77
  · exact OMA.A78729.fin 78 12 97 (by norm_num) OMA.A78729.c78
  · exact OMA.A78729.fin 79 3 127 (by norm_num) OMA.A78729.c79
  · exact OMA.A78729.fin 80 61 271 (by norm_num) OMA.A78729.c80
  · exact OMA.A78729.fin 81 30 157 (by norm_num) OMA.A78729.c81
  · exact OMA.A78729.fin 82 68 163 (by norm_num) OMA.A78729.c82
  · exact OMA.A78729.fin 83 26 113 (by norm_num) OMA.A78729.c83
  · exact OMA.A78729.fin 84 154 317 (by norm_num) OMA.A78729.c84
  · exact OMA.A78729.fin 85 20 181 (by norm_num) OMA.A78729.c85
  · exact OMA.A78729.fin 86 15 139 (by norm_num) OMA.A78729.c86
  · exact OMA.A78729.fin 87 124 214 (by norm_num) OMA.A78729.c87
  · exact OMA.A78729.fin 88 18 131 (by norm_num) OMA.A78729.c88
  · exact OMA.A78729.fin 89 2 101 (by norm_num) OMA.A78729.c89
  · exact OMA.A78729.fin 90 77 229 (by norm_num) OMA.A78729.c90
  · exact OMA.A78729.fin 91 205 193 (by norm_num) OMA.A78729.c91
  · exact OMA.A78729.fin 92 13 197 (by norm_num) OMA.A78729.c92
  · exact OMA.A78729.fin 93 105 101 (by norm_num) OMA.A78729.c93
  · exact OMA.A78729.fin 94 37 137 (by norm_num) OMA.A78729.c94
  · exact OMA.A78729.fin 95 5 163 (by norm_num) OMA.A78729.c95
  · exact OMA.A78729.fin 96 93 193 (by norm_num) OMA.A78729.c96
  · exact OMA.A78729.fin 97 6 109 (by norm_num) OMA.A78729.c97
  · exact OMA.A78729.fin 98 23 131 (by norm_num) OMA.A78729.c98
  · exact OMA.A78729.fin 99 6 107 (by norm_num) OMA.A78729.c99
  · exact OMA.A78729.fin 100 54 191 (by norm_num) OMA.A78729.c100
