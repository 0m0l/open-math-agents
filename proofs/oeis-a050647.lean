import OMAStatements.S_oeis_a050647

namespace OMA.A050647

open OMA.S_oeis_a050647

def e : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * e n + 1

def A : ℕ → ℕ
  | 0 => 1
  | n + 1 => A n + 10 ^ e (n + 1)

theorem t (n : ℕ) : 2 * e n + 1 = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ← ih]; simp only [e]; ring

theorem m1 (n : ℕ) : A n % 10 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [A, e]; rw [pow_succ]; omega

theorem lb (n : ℕ) : 10 ^ e n ≤ A n := by
  cases n with
  | zero => simp [A, e]
  | succ k => exact Nat.le_add_left _ _

theorem ub (n : ℕ) : A n < 2 * 10 ^ e n := by
  induction n with
  | zero => simp [A, e]
  | succ k ih =>
    have h1 : 10 ^ e k ≤ 10 ^ (3 * e k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 10 ^ e (k + 1) = 10 * 10 ^ (3 * e k) := by simp only [e]; rw [pow_succ]; ring
    simp only [A]
    rw [h2]; omega

theorem ld (m k : ℕ) (h1 : 10 ^ k ≤ m) (h2 : m < 10 ^ (k + 1)) :
    (Nat.digits 10 m).length = k + 1 := by
  rw [Nat.length_digits 10 m (by norm_num) (lt_of_lt_of_le (by positivity) h1).ne',
    Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

theorem ei (x y : ℕ) :
    EndsWith x y ↔ ∃ q, x = y + 10 ^ (Nat.digits 10 y).length * q := by
  unfold EndsWith
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Nat.ofDigits 10 t, ?_⟩
    have := congrArg (Nat.ofDigits 10) ht
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits] at this
    exact this.symm
  · rintro ⟨q, rfl⟩
    rw [← Nat.digits_append_digits (by norm_num)]
    exact List.prefix_append _ _

theorem ky (x y K q : ℕ) (hK : 1 ≤ K) (hy : y % 10 = 1) (hxy : y < x)
    (h : x ^ 3 = y ^ 3 + 10 ^ K * q) : y + 10 ^ K ≤ x := by
  have hy3 : y ^ 3 % 10 = 1 := by rw [Nat.pow_mod, hy]
  have hx3 : x ^ 3 % 10 = 1 := by
    have : 10 ∣ 10 ^ K * q := (dvd_pow_self 10 (by omega)).mul_right q
    omega
  have hx : x % 10 = 1 := by
    have hlt := Nat.mod_lt x (show 0 < 10 by norm_num)
    rw [Nat.pow_mod] at hx3
    generalize x % 10 = r at hx3 hlt
    interval_cases r <;> simp_all
  have hN : (x ^ 2 + x * y + y ^ 2) % 10 = 3 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hx, hy]
  obtain ⟨d, hd'⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
  have hd : d * (x ^ 2 + x * y + y ^ 2) = 10 ^ K * q := by
    subst hd'; linear_combination h
  have := Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_right
    (Nat.Coprime.pow_left _ (by rw [Nat.Coprime, Nat.gcd_rec, hN]; rfl) : Nat.Coprime (10 ^ K) _)
    ⟨q, hd⟩)
  omega

theorem ae (n : ℕ) : a (n + 1) = A n := by
  induction n with
  | zero => simp [a, A]
  | succ k ih =>
    have hlen : (Nat.digits 10 (A k ^ 3)).length = e (k + 1) := by
      simp only [e]
      apply ld
      · rw [pow_mul']
        exact Nat.pow_le_pow_left (lb k) 3
      · have := Nat.pow_lt_pow_left (ub k) (by norm_num : 3 ≠ 0)
        rw [mul_pow, ← pow_mul, mul_comm (e k) 3] at this
        rw [pow_succ 10]; omega
    rw [a, ih]
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨Nat.lt_add_of_pos_right (by positivity), (ei _ _).mpr
        ⟨3 * A k ^ 2 + 3 * A k * 10 ^ e (k + 1) + 10 ^ (2 * e (k + 1)), ?_⟩⟩
      rw [hlen]
      simp only [A]
      ring
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨q, hq⟩ := (ei _ _).mp hx2
      rw [hlen] at hq
      exact ky x (A k) (e (k + 1)) q (by simp [e]) (m1 k) hx1 hq

end OMA.A050647

open OMA.S_oeis_a050647 OMA.A050647 in
theorem OMA.solution : type_of% @OMA.S_oeis_a050647.main := by
  rintro (_|_|m) h
  · omega
  · omega
  show a (m + 2) = concat (10 ^ (3 ^ m - 1)) (a (m + 1))
  rw [ae, ae]
  unfold concat
  rw [ld _ _ (lb m) (by have := ub m; rw [pow_succ]; omega), ← pow_add,
    show 3 ^ m - 1 + (e m + 1) = e (m + 1) by have := t m; simp only [e]; omega, A, add_comm]
