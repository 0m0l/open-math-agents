import OMAReductions.R_oeis_a305237_R1
import Mathlib

namespace A305237H4

def mul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem mul_fst (x y : ℤ × ℤ) : (mul x y).1 = x.1 * y.1 - 2 * x.2 * y.2 := rfl

theorem mul_snd (x y : ℤ × ℤ) : (mul x y).2 = x.1 * y.2 + x.2 * y.1 := rfl

theorem mul_assoc' (x y z : ℤ × ℤ) : mul (mul x y) z = mul x (mul y z) :=
  Prod.ext (by simp only [mul_fst, mul_snd]; ring) (by simp only [mul_fst, mul_snd]; ring)

theorem mul_one' (x : ℤ × ℤ) : mul x (1, 0) = x :=
  Prod.ext (by simp only [mul_fst]; ring) (by simp only [mul_snd]; ring)

def AB : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => mul (AB n) (1, 1)

def Sg : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => mul (Sg k) (-7, -4)

theorem AB_succ (n : ℕ) : AB (n + 1) = mul (AB n) (1, 1) := rfl

theorem AB_add2 (n : ℕ) : AB (n + 2) = mul (AB n) (-1, 2) := by
  show mul (mul (AB n) (1, 1)) (1, 1) = mul (AB n) (-1, 2)
  rw [mul_assoc']
  rfl

theorem AB_add4 (n : ℕ) : AB (n + 4) = mul (AB n) (-7, -4) := by
  rw [show n + 4 = (n + 2) + 2 by ring, AB_add2, AB_add2, mul_assoc']
  rfl

theorem AB3 : AB 3 = (-5, 1) := rfl

theorem Sg_add (a b : ℕ) : Sg (a + b) = mul (Sg a) (Sg b) := by
  induction b with
  | zero =>
    show Sg a = mul (Sg a) (1, 0)
    exact (mul_one' _).symm
  | succ b ih =>
    show mul (Sg (a + b)) (-7, -4) = mul (Sg a) (mul (Sg b) (-7, -4))
    rw [ih, mul_assoc']

theorem AB_4k1 (k : ℕ) : AB (4 * k + 1) = mul (1, 1) (Sg k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring, AB_add4, ih, mul_assoc']
    rfl

theorem AB_4k3 (k : ℕ) : AB (4 * k + 3) = mul (AB 3) (Sg k) := by
  induction k with
  | zero =>
    show AB 3 = mul (AB 3) (1, 0)
    exact (mul_one' _).symm
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by ring, AB_add4, ih, mul_assoc']
    rfl

theorem B_even (k : ℕ) : (2 : ℤ) ∣ (AB (2 * k)).2 := by
  induction k with
  | zero => exact dvd_zero 2
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, AB_add2, mul_snd]
    simp only
    omega

theorem B_mod3 (k : ℕ) :
    (3 : ℤ) ∣ (AB (2 * k + 1)).2 - 1 ∧ (3 : ℤ) ∣ (AB (2 * k + 1)).1 - (AB (2 * k + 1)).2 := by
  induction k with
  | zero => exact ⟨dvd_zero 3, dvd_zero 3⟩
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, AB_add2, mul_fst, mul_snd]
    simp only
    obtain ⟨h1, h2⟩ := ih
    constructor <;> omega

theorem AB_mod3' (m : ℕ) : (3 : ℤ) ∣ (AB (m + 1)).1 - (AB (m + 1)).2 := by
  rw [AB_succ, mul_fst, mul_snd]
  simp only
  omega

theorem Sg_odd (m : ℕ) :
    ∃ α β : ℤ, (Sg (2 * m + 1)).1 = 1 + 8 * α ∧ (Sg (2 * m + 1)).2 = 4 * (2 * β + 1) := by
  induction m with
  | zero => exact ⟨-1, -1, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨α, β, h1, h2⟩ := ih
    have hs : Sg (2 * (m + 1) + 1) = mul (Sg (2 * m + 1)) (17, 56) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Sg_add]
      rfl
    refine ⟨17 * α - 112 * β - 54, 15 + 56 * α + 17 * β, ?_, ?_⟩
    · simp only [hs, mul_fst, h1, h2]; ring
    · simp only [hs, mul_snd, h1, h2]; ring

def Good (k : ℕ) : Prop :=
  ∃ f : ℕ, ∃ α β : ℤ, (Sg k).1 = 1 + 2 ^ (f + 2) * α ∧ (Sg k).2 = 2 ^ (f + 1) * (2 * β + 1)

theorem Good_sq (m : ℕ) (h : Good m) : Good (2 * m) := by
  obtain ⟨f, α, β, hP, hQ⟩ := h
  have hs : Sg (2 * m) = mul (Sg m) (Sg m) := by rw [two_mul, Sg_add]
  refine ⟨f + 1, α + 2 ^ (f + 1) * α ^ 2 - 2 ^ f * (2 * β + 1) ^ 2,
    β + (2 * β + 1) * 2 ^ (f + 1) * α, ?_, ?_⟩
  · simp only [hs, mul_fst, hP, hQ]; ring
  · simp only [hs, mul_snd, hP, hQ]; ring

theorem Good_all (k : ℕ) : 0 < k → Good k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact Good_sq m (ih m (by omega) (by omega))
    · obtain ⟨α, β, h1, h2⟩ := Sg_odd m
      exact ⟨1, α, β, by rw [h1]; norm_num, by rw [h2]; norm_num⟩

theorem prime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem stepCase (n : ℕ)
    (IH : ∀ a b : ℤ, a ^ 2 + 2 * b ^ 2 = 3 ^ n → ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b) →
      ∃ s e : ℤ, (s = 1 ∨ s = -1) ∧ (e = 1 ∨ e = -1) ∧ a = s * (AB n).1 ∧ b = s * e * (AB n).2)
    (a b : ℤ) (h : a ^ 2 + 2 * b ^ 2 = 3 ^ (n + 1)) (hn3 : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b))
    (hd : (3 : ℤ) ∣ a - b) :
    ∃ s e : ℤ, (s = 1 ∨ s = -1) ∧ (e = 1 ∨ e = -1) ∧
      a = s * (AB (n + 1)).1 ∧ b = s * e * (AB (n + 1)).2 := by
  obtain ⟨c, hc⟩ := hd
  have ha : a = 3 * c + b := by linarith
  subst ha
  have h3 : (3 : ℤ) * ((c + b) ^ 2 + 2 * (-c) ^ 2) = 3 * 3 ^ n := by
    rw [pow_succ] at h
    linear_combination h
  have h' : (c + b) ^ 2 + 2 * (-c) ^ 2 = 3 ^ n := mul_left_cancel₀ (by norm_num) h3
  have hn3' : ¬ ((3 : ℤ) ∣ c + b ∧ (3 : ℤ) ∣ -c) := by
    rintro ⟨h1, h2⟩
    apply hn3
    constructor <;> omega
  obtain ⟨s, e, hs, he, h1, h2⟩ := IH (c + b) (-c) h' hn3'
  rw [AB_succ, mul_fst, mul_snd]
  simp only
  rcases he with rfl | rfl
  · refine ⟨s, 1, hs, Or.inl rfl, ?_, ?_⟩
    · linear_combination h1 - 2 * h2
    · linear_combination h1 + h2
  · cases n with
    | zero =>
      have hB : (AB 0).2 = 0 := rfl
      refine ⟨s, 1, hs, Or.inl rfl, ?_, ?_⟩
      · linear_combination h1 - 2 * h2 + 4 * s * hB
      · linear_combination h1 + h2 - 2 * s * hB
    | succ m =>
      exfalso
      apply hn3
      have hm := AB_mod3' m
      rcases hs with rfl | rfl <;> constructor <;> omega

theorem desc : ∀ n : ℕ, ∀ a b : ℤ, a ^ 2 + 2 * b ^ 2 = 3 ^ n → ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b) →
    ∃ s e : ℤ, (s = 1 ∨ s = -1) ∧ (e = 1 ∨ e = -1) ∧ a = s * (AB n).1 ∧ b = s * e * (AB n).2 := by
  intro n
  induction n with
  | zero =>
    intro a b h _
    rw [pow_zero] at h
    have hA : (AB 0).1 = 1 := rfl
    have hB : (AB 0).2 = 0 := rfl
    rw [hA, hB]
    have hb : b = 0 := by
      by_contra hne
      have hpos : 0 < b ^ 2 := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hne))
      have h1b : 0 + 1 ≤ b ^ 2 := Int.add_one_le_iff.mpr hpos
      nlinarith [sq_nonneg a]
    subst hb
    have hq : (a - 1) * (a + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hq with h1 | h1
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by linarith, by ring⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by linarith, by ring⟩
  | succ n ih =>
    intro a b h hn3
    have h3 : (3 : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
      rw [h]
      exact dvd_pow_self 3 (Nat.succ_ne_zero n)
    have hprod : (3 : ℤ) ∣ (a - b) * (a + b) := by
      have e : (a - b) * (a + b) = (a ^ 2 + 2 * b ^ 2) - 3 * b ^ 2 := by ring
      rw [e]
      exact dvd_sub h3 (dvd_mul_right 3 _)
    rcases prime3.dvd_or_dvd hprod with hd | hd
    · exact stepCase n ih a b h hn3 hd
    · have h' : a ^ 2 + 2 * (-b) ^ 2 = 3 ^ (n + 1) := by linear_combination h
      have hn3' : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ -b) := by
        rintro ⟨h1, h2⟩
        apply hn3
        constructor <;> omega
      have hd' : (3 : ℤ) ∣ a - -b := by simpa using hd
      obtain ⟨s, e, hs, he, h1, h2⟩ := stepCase n ih a (-b) h' hn3' hd'
      refine ⟨s, -e, hs, ?_, h1, ?_⟩
      · rcases he with rfl | rfl
        · right; rfl
        · left; ring
      · linear_combination -h2

end A305237H4

theorem OMA.solution : OMA.R_oeis_a305237_R1.H4 := by
  intro x j h
  have hz : (x : ℤ) ^ 2 + 2 * 1 ^ 2 = 3 ^ j := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at this
    linarith
  obtain ⟨s, e, hs, he, -, hb⟩ := A305237H4.desc j x 1 hz (by rintro ⟨-, h1⟩; omega)
  have hB : (A305237H4.AB j).2 = 1 ∨ (A305237H4.AB j).2 = -1 := by
    rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;> omega
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · exfalso
    have := A305237H4.B_even k
    omega
  · have h3 := (A305237H4.B_mod3 k).1
    have hB1 : (A305237H4.AB (2 * k + 1)).2 = 1 := by omega
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      exfalso
      rw [show 2 * (2 * m) + 1 = 4 * m + 1 by ring, A305237H4.AB_4k1, A305237H4.mul_snd] at hB1
      obtain ⟨f, α, β, hP, hQ⟩ := A305237H4.Good_all m hm
      simp only [hP, hQ] at hB1
      have hz2 : (2 : ℤ) ^ (f + 1) * (2 * β + 1 + 2 * α) = 0 := by
        linear_combination hB1
      rcases mul_eq_zero.mp hz2 with h0 | h0
      · exact absurd h0 (pow_ne_zero _ (by norm_num))
      · omega
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      exfalso
      rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by ring, A305237H4.AB_4k3, A305237H4.mul_snd,
        A305237H4.AB3] at hB1
      obtain ⟨f, α, β, hP, hQ⟩ := A305237H4.Good_all m hm
      simp only [hP, hQ] at hB1
      have hz2 : (2 : ℤ) ^ (f + 1) * (2 * α - 10 * β - 5) = 0 := by
        linear_combination hB1
      rcases mul_eq_zero.mp hz2 with h0 | h0
      · exact absurd h0 (pow_ne_zero _ (by norm_num))
      · omega
