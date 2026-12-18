import OMAReductions.R_oeis_a300869_R1_H1_R1

-- Step oeis-a300869.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a300869.R1.H1.R1
-- Credit: @eitan654

namespace OMA.P_oeis_a300869_R1_H1_R1_H1

-- Ring Z[ω] where ω = (1 + √-7)/2 satisfies ω^2 = ω - 2.
private structure ZO where
  a : ℤ
  b : ℤ
deriving DecidableEq

private def ZO.mul (z w : ZO) : ZO :=
  ⟨z.a * w.a - 2 * z.b * w.b, z.a * w.b + z.b * w.a + z.b * w.b⟩

private def ZO.conj (z : ZO) : ZO :=
  ⟨z.a + z.b, -z.b⟩

private def ZO.norm (z : ZO) : ℤ :=
  z.a ^ 2 + z.a * z.b + 2 * z.b ^ 2

private def ZO.one : ZO := ⟨1, 0⟩
private def ZO.omega : ZO := ⟨0, 1⟩
private def ZO.omegaBar : ZO := ⟨1, -1⟩

private def ZO.pow (z : ZO) : ℕ → ZO
  | 0 => ZO.one
  | n + 1 => ZO.mul (ZO.pow z n) z

private lemma ZO.mul_comm (z w : ZO) : ZO.mul z w = ZO.mul w z := by
  cases z; cases w; simp only [ZO.mul, ZO.mk.injEq]; constructor <;> ring

private lemma ZO.mul_assoc (x y z : ZO) : ZO.mul (ZO.mul x y) z = ZO.mul x (ZO.mul y z) := by
  cases x; cases y; cases z; simp only [ZO.mul, ZO.mk.injEq]; constructor <;> ring

private lemma ZO.one_mul (z : ZO) : ZO.mul ZO.one z = z := by
  cases z; simp only [ZO.mul, ZO.one, ZO.mk.injEq]; constructor <;> ring

private lemma ZO.mul_one (z : ZO) : ZO.mul z ZO.one = z := by
  cases z; simp only [ZO.mul, ZO.one, ZO.mk.injEq]; constructor <;> ring

private lemma ZO.norm_mul (z w : ZO) : ZO.norm (ZO.mul z w) = ZO.norm z * ZO.norm w := by
  cases z; cases w; simp only [ZO.norm, ZO.mul]; ring

private lemma ZO.norm_omega : ZO.norm ZO.omega = 2 := by
  simp [ZO.norm, ZO.omega]

private lemma ZO.norm_omegaBar : ZO.norm ZO.omegaBar = 2 := by
  simp [ZO.norm, ZO.omegaBar]

private lemma ZO.omega_mul_omegaBar : ZO.mul ZO.omega ZO.omegaBar = ⟨2, 0⟩ := by
  simp [ZO.mul, ZO.omega, ZO.omegaBar]

private lemma ZO.conj_mul (z w : ZO) : ZO.conj (ZO.mul z w) = ZO.mul (ZO.conj z) (ZO.conj w) := by
  cases z; cases w; simp only [ZO.conj, ZO.mul, ZO.mk.injEq]; constructor <;> ring

private lemma ZO.conj_omega : ZO.conj ZO.omega = ZO.omegaBar := by
  simp [ZO.conj, ZO.omega, ZO.omegaBar]

private lemma ZO.conj_pow (z : ZO) (n : ℕ) : ZO.conj (ZO.pow z n) = ZO.pow (ZO.conj z) n := by
  induction n with
  | zero => simp [ZO.pow, ZO.one, ZO.conj]
  | succ n ih => simp [ZO.pow, ZO.conj_mul, ih]

private lemma ZO.norm_eq_one_iff (z : ZO) : ZO.norm z = 1 ↔ z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ := by
  cases z with
  | mk a b =>
    simp only [ZO.norm, ZO.mk.injEq]
    constructor
    · intro h
      have h4 : (2 * a + b) ^ 2 + 7 * b ^ 2 = 4 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      subst hb0
      have ha : a ^ 2 = 1 := by linarith
      have : a = 1 ∨ a = -1 := sq_eq_one_iff.mp ha
      rcases this with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

private lemma ZO.div_omega {z : ZO} (h : 2 ∣ z.a) :
    ∃ w : ZO, z = ZO.mul w ZO.omega := by
  rcases h with ⟨k, hk⟩
  refine ⟨⟨z.b + k, -k⟩, ?_⟩
  cases z with
  | mk a b =>
    simp only [ZO.mul, ZO.omega, ZO.mk.injEq]
    dsimp only at hk
    constructor <;> omega

private lemma ZO.div_omegaBar {z : ZO} (h : 2 ∣ z.a + z.b) :
    ∃ w : ZO, z = ZO.mul w ZO.omegaBar := by
  rcases h with ⟨k, hk⟩
  refine ⟨⟨-z.b, k⟩, ?_⟩
  cases z with
  | mk a b =>
    simp only [ZO.mul, ZO.omegaBar, ZO.mk.injEq]
    dsimp only at hk
    constructor <;> omega

private lemma ZO.not_two_dvd_of_odd_b {z : ZO} (hb : ¬ 2 ∣ z.b) :
    ¬ ∃ w : ZO, z = ZO.mul w ⟨2, 0⟩ := by
  rintro ⟨w, hw⟩
  apply hb
  have : z.b = 2 * w.b := by
    have := congrArg ZO.b hw
    simp [ZO.mul] at this
    linarith
  exact ⟨w.b, this⟩

private lemma ZO.pow_of_norm_two_pow :
    ∀ m (z : ZO), ZO.norm z = 2 ^ m → (¬ 2 ∣ z.b) →
      (z = ZO.pow ZO.omega m ∨ z = ZO.mul ⟨-1, 0⟩ (ZO.pow ZO.omega m)) ∨
      (z = ZO.pow ZO.omegaBar m ∨ z = ZO.mul ⟨-1, 0⟩ (ZO.pow ZO.omegaBar m)) := by
  intro m
  induction m with
  | zero =>
    intro z hnorm _
    simp only [pow_zero] at hnorm
    rcases (ZO.norm_eq_one_iff z).mp hnorm with rfl | rfl
    · left; left; rfl
    · left; right; simp [ZO.pow, ZO.one, ZO.mul]
  | succ m ih =>
    intro z hnorm hodd
    have h2n : 2 ∣ z.a ^ 2 + z.a * z.b + 2 * z.b ^ 2 := by
      change 2 ∣ ZO.norm z
      rw [hnorm, pow_succ']
      exact dvd_mul_right 2 _
    have h2ab : 2 ∣ z.a * (z.a + z.b) := by
      have : z.a * (z.a + z.b) = (z.a ^ 2 + z.a * z.b + 2 * z.b ^ 2) - 2 * z.b ^ 2 := by ring
      rw [this]
      exact dvd_sub h2n (dvd_mul_right 2 _)
    have hprime2 : Prime (2 : ℤ) := Int.prime_two
    rcases hprime2.dvd_or_dvd h2ab with h2a | h2apb
    · rcases ZO.div_omega h2a with ⟨w, rfl⟩
      have hwnorm : ZO.norm w = 2 ^ m := by
        rw [ZO.norm_mul, ZO.norm_omega, pow_succ] at hnorm
        linarith
      by_cases hm : m = 0
      · subst hm
        simp only [pow_zero] at hwnorm
        rcases (ZO.norm_eq_one_iff w).mp hwnorm with rfl | rfl
        · left; left; decide
        · left; right; decide
      have hwodd : ¬ 2 ∣ w.b := by
        intro h2wb
        apply hodd
        have : (ZO.mul w ZO.omega).b = w.a + w.b := by simp [ZO.mul, ZO.omega]
        rw [this]
        have h2wa : 2 ∣ w.a := by
          rcases h2wb with ⟨t, ht⟩
          have h2wn : 2 ∣ ZO.norm w := by
            rw [hwnorm]
            exact dvd_pow_self 2 hm
          have : w.a ^ 2 = ZO.norm w - w.a * w.b - 2 * w.b ^ 2 := by simp [ZO.norm]; ring
          have h2wa2 : 2 ∣ w.a ^ 2 := by
            rw [this, ht]
            have h1 : 2 ∣ w.a * (2 * t) := ⟨w.a * t, by ring⟩
            have h2 : 2 ∣ 2 * (2 * t) ^ 2 := dvd_mul_right 2 _
            exact dvd_sub (dvd_sub h2wn h1) h2
          exact hprime2.dvd_of_dvd_pow h2wa2
        exact dvd_add h2wa h2wb
      rcases ih w hwnorm hwodd with (rfl | rfl) | (rfl | rfl)
      · left; left; rfl
      · left; right; rw [ZO.pow, ZO.mul_assoc]
      · cases m with
        | zero =>
          left; left; simp [ZO.pow, ZO.one]
        | succ k =>
          exfalso
          apply ZO.not_two_dvd_of_odd_b hodd
          refine ⟨ZO.pow ZO.omegaBar k, ?_⟩
          rw [ZO.pow, ZO.mul_assoc, ZO.mul_comm ZO.omegaBar ZO.omega, ZO.omega_mul_omegaBar]
      · cases m with
        | zero =>
          left; right; simp [ZO.pow, ZO.one, ZO.mul_assoc]
        | succ k =>
          exfalso
          apply ZO.not_two_dvd_of_odd_b hodd
          refine ⟨ZO.mul ⟨-1, 0⟩ (ZO.pow ZO.omegaBar k), ?_⟩
          rw [ZO.pow, ZO.mul_assoc, ZO.mul_assoc, ZO.mul_comm ZO.omegaBar ZO.omega,
            ZO.omega_mul_omegaBar, ZO.mul_assoc]
    · rcases ZO.div_omegaBar h2apb with ⟨w, rfl⟩
      have hwnorm : ZO.norm w = 2 ^ m := by
        rw [ZO.norm_mul, ZO.norm_omegaBar, pow_succ] at hnorm
        linarith
      by_cases hm : m = 0
      · subst hm
        simp only [pow_zero] at hwnorm
        rcases (ZO.norm_eq_one_iff w).mp hwnorm with rfl | rfl
        · right; left; decide
        · right; right; decide
      have hwodd : ¬ 2 ∣ w.b := by
        intro h2wb
        apply hodd
        have : (ZO.mul w ZO.omegaBar).b = -w.a := by simp [ZO.mul, ZO.omegaBar]
        rw [this]
        have h2wa : 2 ∣ w.a := by
          rcases h2wb with ⟨t, ht⟩
          have h2wn : 2 ∣ ZO.norm w := by
            rw [hwnorm]
            exact dvd_pow_self 2 hm
          have : w.a ^ 2 = ZO.norm w - w.a * w.b - 2 * w.b ^ 2 := by simp [ZO.norm]; ring
          have h2wa2 : 2 ∣ w.a ^ 2 := by
            rw [this, ht]
            have h1 : 2 ∣ w.a * (2 * t) := ⟨w.a * t, by ring⟩
            have h2 : 2 ∣ 2 * (2 * t) ^ 2 := dvd_mul_right 2 _
            exact dvd_sub (dvd_sub h2wn h1) h2
          exact hprime2.dvd_of_dvd_pow h2wa2
        exact dvd_neg.mpr h2wa
      rcases ih w hwnorm hwodd with (rfl | rfl) | (rfl | rfl)
      · cases m with
        | zero => right; left; simp [ZO.pow, ZO.one]
        | succ k =>
          exfalso
          apply ZO.not_two_dvd_of_odd_b hodd
          refine ⟨ZO.pow ZO.omega k, ?_⟩
          rw [ZO.pow, ZO.mul_assoc, ZO.omega_mul_omegaBar]
      · cases m with
        | zero => right; right; simp [ZO.pow, ZO.one, ZO.mul_assoc]
        | succ k =>
          exfalso
          apply ZO.not_two_dvd_of_odd_b hodd
          refine ⟨ZO.mul ⟨-1, 0⟩ (ZO.pow ZO.omega k), ?_⟩
          rw [ZO.pow, ZO.mul_assoc, ZO.mul_assoc, ZO.omega_mul_omegaBar, ZO.mul_assoc]
      · right; left; rfl
      · right; right; rw [ZO.pow, ZO.mul_assoc]

-- Fix the m = 0 branch in the first case cleanly (note ZO.pow ZO.omegaBar 0 = ZO.one = ZO.pow ZO.omega 0).
private def U (n : ℕ) : ℤ := (ZO.pow ZO.omega n).b

private lemma U_zero : U 0 = 0 := rfl
private lemma U_one : U 1 = 1 := rfl

private lemma U_recurrence (n : ℕ) : U (n + 2) = U (n + 1) - 2 * U n := by
  simp only [U, ZO.pow, ZO.mul, ZO.omega]
  ring

private lemma U_mod_four_odd : ∀ k : ℕ, U (2 * k + 3) % 4 = 3 ∧ U (2 * k + 4) % 4 = 1 := by
  intro k
  induction k with
  | zero =>
    change U 3 % 4 = 3 ∧ U 4 % 4 = 1
    have h3 : U 3 = -1 := by decide
    have h4 : U 4 = -3 := by decide
    omega
  | succ k ih =>
    have h1 : U (2 * (k + 1) + 3) = U (2 * k + 4) - 2 * U (2 * k + 3) := U_recurrence (2 * k + 3)
    have h2 : U (2 * (k + 1) + 4) = U (2 * (k + 1) + 3) - 2 * U (2 * k + 4) := U_recurrence (2 * k + 4)
    omega

-- Ring Z[√-7] for the binomial identity 2^(m-1) * U m = ∑ j, C(m, 2j+1) * (-7)^j.
private structure ZS where
  x : ℤ
  y : ℤ
deriving DecidableEq

private def ZS.mul (z w : ZS) : ZS :=
  ⟨z.x * w.x - 7 * z.y * w.y, z.x * w.y + z.y * w.x⟩

private def ZS.pow (z : ZS) : ℕ → ZS
  | 0 => ⟨1, 0⟩
  | n + 1 => ZS.mul (ZS.pow z n) z

private lemma ZS_pow_one_one_eq_ZO :
    ∀ n : ℕ, ZS.pow ⟨1, 1⟩ (n + 1) =
      ⟨2 ^ n * (2 * (ZO.pow ZO.omega (n + 1)).a + (ZO.pow ZO.omega (n + 1)).b),
       2 ^ n * (ZO.pow ZO.omega (n + 1)).b⟩ := by
  intro n
  induction n with
  | zero => simp [ZS.pow, ZS.mul, ZO.pow, ZO.one, ZO.omega, ZO.mul]
  | succ n ih =>
    rw [ZS.pow, ih]
    simp only [ZS.mul, ZO.pow, ZO.mul, ZO.omega, ZS.mk.injEq]
    constructor <;> ring

private def binomPair (m : ℕ) : ZS :=
  ⟨∑ j ∈ Finset.range (m / 2 + 1), (m.choose (2 * j) : ℤ) * (-7) ^ j,
   ∑ j ∈ Finset.range ((m + 1) / 2), (m.choose (2 * j + 1) : ℤ) * (-7) ^ j⟩

private lemma ZS_pow_one_one_eq_binom : ∀ m : ℕ, ZS.pow ⟨1, 1⟩ m = binomPair m := by
  intro m
  induction m with
  | zero =>
    simp [ZS.pow, binomPair]
  | succ m ih =>
    rw [ZS.pow, ih]
    simp only [binomPair, ZS.mul, ZS.mk.injEq]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- m = k + k (even), m + 1 = 2*k + 1
      have h1 : (k + k) / 2 + 1 = k + 1 := by omega
      have h2 : (k + k + 1) / 2 = k := by omega
      have h4 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, h4]
      constructor
      · -- x-component: ∑_{j≤k} C(2k,2j)(-7)^j - 7 * ∑_{j<k} C(2k,2j+1)(-7)^j = ∑_{j≤k} C(2k+1,2j)(-7)^j
        rw [Finset.sum_range_succ', Finset.sum_range_succ' _ k]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, mul_zero]
        rw [add_comm _ 1, add_sub_assoc, add_comm 1 _]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hch : (k + k + 1).choose (2 * (j + 1)) = (k + k).choose (2 * (j + 1)) + (k + k).choose (2 * j + 1) := by
          have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [this, Nat.choose_succ_succ, add_comm]
        rw [hch, Nat.cast_add]
        ring
      · -- y-component: ∑_{j≤k} C(2k,2j)(-7)^j + ∑_{j<k} C(2k,2j+1)(-7)^j = ∑_{j≤k} C(2k+1,2j+1)(-7)^j
        rw [Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
        have hlast : (k + k + 1).choose (2 * k + 1) = (k + k).choose (2 * k) := by
          have h1' : k + k = 2 * k := by omega
          rw [h1', Nat.choose_self, Nat.choose_self]
        rw [hlast]
        simp only [mul_one]
        rw [add_right_comm, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have hch : (k + k + 1).choose (2 * j + 1) = (k + k).choose (2 * j) + (k + k).choose (2 * j + 1) := by
          rw [Nat.choose_succ_succ]
        rw [hch, Nat.cast_add]
        ring
    · -- m = 2*k + 1 (odd), m + 1 = 2*k + 2
      have h1 : (2 * k + 1) / 2 + 1 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h4 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, h4]
      constructor
      · -- x-component
        rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ' _ (k + 1),
          Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, mul_zero]
        have hlast : (2 * k + 1 + 1).choose (2 * (k + 1)) = (2 * k + 1).choose (2 * k + 1) := by
          have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          rw [this, Nat.choose_self, Nat.choose_self]
        rw [hlast]
        rw [mul_add, Finset.mul_sum]
        have hmid :
            (∑ j ∈ Finset.range k, ((2 * k + 1).choose (2 * (j + 1)) : ℤ) * (-7) ^ (j + 1)) -
            (∑ j ∈ Finset.range k, 7 * (((2 * k + 1).choose (2 * j + 1) : ℤ) * (-7) ^ j)) =
            ∑ j ∈ Finset.range k, ((2 * k + 1 + 1).choose (2 * (j + 1)) : ℤ) * (-7) ^ (j + 1) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hch : (2 * k + 1 + 1).choose (2 * (j + 1)) =
              (2 * k + 1).choose (2 * (j + 1)) + (2 * k + 1).choose (2 * j + 1) := by
            have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
            rw [this, Nat.choose_succ_succ, add_comm]
          rw [hch, Nat.cast_add]
          ring
        have hlast_term : ((2 * k + 1).choose (2 * k + 1) : ℤ) * (-7) ^ (k + 1) =
            -(7 * (((2 * k + 1).choose (2 * k + 1) : ℤ) * (-7) ^ k)) := by ring
        linarith
      · -- y-component
        simp only [mul_one]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hch : (2 * k + 1 + 1).choose (2 * j + 1) =
            (2 * k + 1).choose (2 * j) + (2 * k + 1).choose (2 * j + 1) := by
          rw [Nat.choose_succ_succ]
        rw [hch, Nat.cast_add]
        ring

private lemma two_pow_mul_U (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℤ) ^ (m - 1) * U m =
      ∑ j ∈ Finset.range ((m + 1) / 2), (m.choose (2 * j + 1) : ℤ) * (-7) ^ j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 := ZS_pow_one_one_eq_ZO n
  have h2 := ZS_pow_one_one_eq_binom (n + 1)
  have heq := h1.symm.trans h2
  have hy := congrArg ZS.y heq
  simpa [U, binomPair] using hy

-- Elementary 7-adic lemmas
private lemma pow_seven_lift {a : ℤ} {k : ℕ} (hk : 1 ≤ k) (h : (7 : ℤ) ^ k ∣ a - 1) :
    (7 : ℤ) ^ (k + 1) ∣ a ^ 7 - 1 := by
  rcases h with ⟨t, ht⟩
  have ha : a = 1 + 7 ^ k * t := by linarith
  rw [ha]
  set s : ℤ := (7 : ℤ) ^ k
  have h1 : (7 : ℤ) ^ (k + 1) ∣ 7 * s * t := by
    refine ⟨t, ?_⟩
    simp only [s, pow_succ]
    ring
  have h2 : (7 : ℤ) ^ (k + 1) ∣ s ^ 2 := by
    refine ⟨(7 : ℤ) ^ (k - 1), ?_⟩
    simp only [s, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hexp : (1 + s * t) ^ 7 - 1 = 7 * s * t +
      s ^ 2 * (21 * t ^ 2 + 35 * s * t ^ 3 + 35 * s ^ 2 * t ^ 4 +
        21 * s ^ 3 * t ^ 5 + 7 * s ^ 4 * t ^ 6 + s ^ 5 * t ^ 7) := by ring
  rw [hexp]
  exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)

private lemma two_pow_six_mul_seven_pow (r : ℕ) :
    (7 : ℤ) ^ (r + 1) ∣ (2 : ℤ) ^ (6 * 7 ^ r) - 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h1 : (2 : ℤ) ^ (6 * 7 ^ (r + 1)) = ((2 : ℤ) ^ (6 * 7 ^ r)) ^ 7 := by
      rw [← pow_mul, pow_succ, mul_assoc]
    rw [h1]
    exact pow_seven_lift (by omega) ih

private lemma six_mul_padicValNat_factorial_le (n : ℕ) :
    6 * padicValNat 7 (Nat.factorial n) ≤ n := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 7
    · have hndvd : ¬ 7 ∣ Nat.factorial n := by
        rw [Nat.Prime.dvd_factorial (by norm_num)]
        omega
      have h0 : padicValNat 7 (Nat.factorial n) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      omega
    · have hrec : padicValNat 7 (Nat.factorial n) = n / 7 + padicValNat 7 (Nat.factorial (n / 7)) := by
        rw [padicValNat_factorial (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self 7 n))]
        rw [padicValNat_factorial (b := n) (Nat.lt_of_le_of_lt (Nat.log_le_self 7 (n / 7))
          (Nat.div_lt_self (by omega) (by norm_num)))]
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        have hlen1 : n + 1 - 1 = n := by omega
        rw [hlen1]
        cases n with
        | zero => omega
        | succ m =>
          rw [Finset.sum_range_succ']
          simp only [add_zero, pow_one, Nat.succ_sub_one]
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          congr 1
      have hlt : n / 7 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih (n / 7) hlt
      omega

private lemma dvd_choose_sub_mul_seven_pow {m m0 r j : ℕ} (hj : 1 ≤ j)
    (hdvd : (7 : ℤ) ^ r ∣ (m : ℤ) - (m0 : ℤ)) :
    (7 : ℤ) ^ (r + 1) ∣ ((m.choose (2 * j + 1) : ℤ) - (m0.choose (2 * j + 1) : ℤ)) * (-7) ^ j := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set k := 2 * j + 1
  set v := padicValNat 7 (Nat.factorial k)
  have hvlt : v < j := by
    have hle := six_mul_padicValNat_factorial_le k
    omega
  have hfact_ne : Nat.factorial k ≠ 0 := Nat.factorial_ne_zero k
  have hv_dvd : 7 ^ v ∣ Nat.factorial k := pow_padicValNat_dvd
  rcases hv_dvd with ⟨c, hc⟩
  have hc_not_dvd : ¬ 7 ∣ c := by
    intro h7c
    rcases h7c with ⟨d, rfl⟩
    have hpow : 7 ^ (v + 1) ∣ Nat.factorial k := ⟨d, by rw [hc, pow_succ]; ring⟩
    have hle : v + 1 ≤ v := (padicValNat_dvd_iff_le hfact_ne).mp hpow
    omega
  have hcop : IsCoprime (c : ℤ) ((7 : ℤ) ^ r) := by
    have hc7 : Nat.Coprime c 7 := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hc_not_dvd |>.symm
    exact (hc7.pow_right r).isCoprime
  have hdesc_eq : ∀ n : ℕ, (Nat.factorial k : ℤ) * (n.choose k : ℤ) =
      ∏ i ∈ Finset.range k, ((n : ℤ) - (i : ℤ)) := by
    intro n
    have hnat : Nat.factorial k * n.choose k = n.descFactorial k := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    rw [← Nat.cast_mul, hnat]
    clear hnat
    induction k with
    | zero => simp
    | succ t iht =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ← iht]
      by_cases hnt : t ≤ n
      · rw [Nat.cast_sub hnt]; ring
      · have hgt : n < t := by omega
        have hzero : n.descFactorial t = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
        rw [hzero]
        simp
  have hprod_dvd : (7 : ℤ) ^ r ∣
      (∏ i ∈ Finset.range k, ((m : ℤ) - (i : ℤ))) -
      (∏ i ∈ Finset.range k, ((m0 : ℤ) - (i : ℤ))) := by
    have hcongr : ∀ t : ℕ,
        (7 : ℤ) ^ r ∣ (∏ i ∈ Finset.range t, ((m : ℤ) - (i : ℤ))) -
                      (∏ i ∈ Finset.range t, ((m0 : ℤ) - (i : ℤ))) := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hsplit :
            (∏ i ∈ Finset.range t, ((m : ℤ) - (i : ℤ))) * ((m : ℤ) - (t : ℤ)) -
            (∏ i ∈ Finset.range t, ((m0 : ℤ) - (i : ℤ))) * ((m0 : ℤ) - (t : ℤ)) =
            ((∏ i ∈ Finset.range t, ((m : ℤ) - (i : ℤ))) -
             (∏ i ∈ Finset.range t, ((m0 : ℤ) - (i : ℤ)))) * ((m : ℤ) - (t : ℤ)) +
            (∏ i ∈ Finset.range t, ((m0 : ℤ) - (i : ℤ))) * (((m : ℤ) - (m0 : ℤ))) := by ring
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_left iht _) (dvd_mul_of_dvd_right hdvd _)
    exact hcongr k
  have hfact_dvd : (7 : ℤ) ^ r ∣ (Nat.factorial k : ℤ) *
      ((m.choose k : ℤ) - (m0.choose k : ℤ)) := by
    rw [mul_sub, hdesc_eq m, hdesc_eq m0]
    exact hprod_dvd
  rw [hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hfact_dvd
  have hreorder : (7 : ℤ) ^ r ∣ (c : ℤ) * ((7 : ℤ) ^ v * ((m.choose k : ℤ) - (m0.choose k : ℤ))) := by
    simpa [mul_assoc, mul_left_comm] using hfact_dvd
  have h7v_dvd : (7 : ℤ) ^ r ∣ (7 : ℤ) ^ v * ((m.choose k : ℤ) - (m0.choose k : ℤ)) :=
    hcop.symm.dvd_of_dvd_mul_left hreorder
  rcases h7v_dvd with ⟨q, hq⟩
  have hmul : (7 : ℤ) ^ v * (((m.choose k : ℤ) - (m0.choose k : ℤ)) * (-7) ^ j) =
      (7 : ℤ) ^ v * ((7 : ℤ) ^ (r + 1) * (q * (-1 : ℤ) ^ j * (7 : ℤ) ^ (j - v - 1))) := by
    have hneg : (-7 : ℤ) ^ j = (-1 : ℤ) ^ j * (7 : ℤ) ^ j := by rw [← mul_pow]; norm_num
    have h7j : (7 : ℤ) ^ j = (7 : ℤ) ^ v * (7 : ℤ) * (7 : ℤ) ^ (j - v - 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc
      (7 : ℤ) ^ v * (((m.choose k : ℤ) - (m0.choose k : ℤ)) * (-7) ^ j)
        = ((7 : ℤ) ^ v * ((m.choose k : ℤ) - (m0.choose k : ℤ))) * ((-1 : ℤ) ^ j * (7 : ℤ) ^ j) := by
          rw [hneg]; ring
      _ = ((7 : ℤ) ^ r * q) * ((-1 : ℤ) ^ j * ((7 : ℤ) ^ v * (7 : ℤ) * (7 : ℤ) ^ (j - v - 1))) := by
          rw [hq, h7j]
      _ = (7 : ℤ) ^ v * ((7 : ℤ) ^ (r + 1) * (q * (-1 : ℤ) ^ j * (7 : ℤ) ^ (j - v - 1))) := by
          rw [pow_succ]; ring
  have h7v_ne : (7 : ℤ) ^ v ≠ 0 := by positivity
  exact ⟨q * (-1 : ℤ) ^ j * (7 : ℤ) ^ (j - v - 1), mul_left_cancel₀ h7v_ne hmul⟩

private lemma ramanujan_nagell_U_neg_one (m : ℕ) (hmodd : Odd m) (hm3 : 3 ≤ m)
    (hU : U m = -1) : m = 3 ∨ m = 5 ∨ m = 13 := by
  have heq_m := two_pow_mul_U m (by omega)
  rw [hU, mul_neg_one] at heq_m
  -- Step 1: modulo 7, -2^(m-1) ≡ m (mod 7)
  have hmod7 : (7 : ℤ) ∣ -((2 : ℤ) ^ (m - 1)) - (m : ℤ) := by
    rw [heq_m]
    have hlen : (m + 1) / 2 = ((m + 1) / 2 - 1) + 1 := by omega
    rw [hlen, Finset.sum_range_succ']
    simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, add_sub_cancel_right]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (dvd_pow_self (-7 : ℤ) (by omega) |> dvd_trans (by norm_num : (7 : ℤ) ∣ -7)) _
  -- Step 2: deduce m % 42 ∈ {3, 5, 13}
  have hmod42 : m % 42 = 3 ∨ m % 42 = 5 ∨ m % 42 = 13 := by
    have hm6 : m % 6 = 1 ∨ m % 6 = 3 ∨ m % 6 = 5 := by
      rcases hmodd with ⟨k, rfl⟩; omega
    have h2pow : ∀ k : ℕ, ((2 : ℤ) ^ k) % 7 = ((2 : ℤ) ^ (k % 3)) % 7 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        by_cases hk : k < 3
        · rw [Nat.mod_eq_of_lt hk]
        · have hsub : k = (k - 3) + 3 := by omega
          conv_lhs => rw [hsub, pow_add, Int.mul_emod, ih (k - 3) (by omega)]
          have hmod3 : k % 3 = (k - 3) % 3 := by omega
          rw [hmod3]
          have h8 : ((2 : ℤ) ^ 3) % 7 = 1 := by norm_num
          rw [h8, mul_one, Int.emod_emod]
    have h7m : (-(2 : ℤ) ^ ((m - 1) % 3) - (m : ℤ)) % 7 = 0 := by
      have h1 : (-(2 : ℤ) ^ (m - 1) - (m : ℤ)) % 7 = 0 := Int.emod_eq_zero_of_dvd hmod7
      rw [Int.sub_emod, Int.neg_emod] at h1 ⊢
      have := h2pow (m - 1)
      omega
    rcases hm6 with h6 | h6 | h6
    · have h3 : (m - 1) % 3 = 0 := by omega
      rw [h3] at h7m; norm_num at h7m; omega
    · have h3 : (m - 1) % 3 = 2 := by omega
      rw [h3] at h7m; norm_num at h7m; omega
    · have h3 : (m - 1) % 3 = 1 := by omega
      rw [h3] at h7m; norm_num at h7m; omega
  -- Step 3: for whichever m0 ∈ {3, 5, 13} matches m mod 42, prove m = m0 by 7-adic valuation.
  have hkill : ∀ m0 : ℕ, m0 ∈ ({3, 5, 13} : Finset ℕ) → m % 42 = m0 → m = m0 := by
    intro m0 hm0 hcong42
    by_contra hne
    have hm0_lt : m0 < m := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
      rcases hm0 with rfl | rfl | rfl <;> omega
    have hU0 : U m0 = -1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
      rcases hm0 with rfl | rfl | rfl <;> decide
    have heq_m0 := two_pow_mul_U m0 (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
      rcases hm0 with rfl | rfl | rfl <;> omega)
    rw [hU0, mul_neg_one] at heq_m0
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    set r := padicValNat 7 (m - m0)
    have hdiff_ne : m - m0 ≠ 0 := by omega
    have h7_dvd_diff : 7 ∣ m - m0 := by omega
    have hr1 : 1 ≤ r := (padicValNat_dvd_iff_le hdiff_ne).mp (by simpa using h7_dvd_diff)
    have h7r_nat : 7 ^ r ∣ m - m0 := pow_padicValNat_dvd
    have h7r1_not : ¬ 7 ^ (r + 1) ∣ m - m0 := by
      intro h
      have := (padicValNat_dvd_iff_le hdiff_ne).mp h
      omega
    have h7r_int : (7 : ℤ) ^ r ∣ (m : ℤ) - (m0 : ℤ) := by
      rcases h7r_nat with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hcast := congrArg (Nat.cast (R := ℤ)) ht
      rw [Nat.cast_sub (le_of_lt hm0_lt), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
      exact hcast
    -- 6 * 7^r divides m - m0
    have h6_dvd : 6 ∣ m - m0 := by omega
    have h67r : 6 * 7 ^ r ∣ m - m0 :=
      (Nat.Coprime.pow_right r (by decide : Nat.Coprime 6 7)).mul_dvd_of_dvd_of_dvd h6_dvd h7r_nat
    rcases h67r with ⟨u, hu⟩
    -- LHS difference: 2^(m0-1) - 2^(m-1) is divisible by 7^(r+1)
    have hlhs : (7 : ℤ) ^ (r + 1) ∣ (-(2 : ℤ) ^ (m - 1)) - (-(2 : ℤ) ^ (m0 - 1)) := by
      have hpow_eq : (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ (m0 - 1) * ((2 : ℤ) ^ (6 * 7 ^ r)) ^ u := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have hdiff_eq : (-(2 : ℤ) ^ (m - 1)) - (-(2 : ℤ) ^ (m0 - 1)) =
          -((2 : ℤ) ^ (m0 - 1) * (((2 : ℤ) ^ (6 * 7 ^ r)) ^ u - 1)) := by
        rw [hpow_eq]; ring
      rw [hdiff_eq]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_trans (two_pow_six_mul_seven_pow r)
        (sub_one_dvd_pow_sub_one _ u)) _)
    -- RHS difference: (m - m0) + ∑_{j ≥ 1} (C(m, 2j+1) - C(m0, 2j+1)) (-7)^j
    have hpad : (∑ j ∈ Finset.range ((m0 + 1) / 2), (m0.choose (2 * j + 1) : ℤ) * (-7) ^ j) =
        ∑ j ∈ Finset.range ((m + 1) / 2), (m0.choose (2 * j + 1) : ℤ) * (-7) ^ j := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hjnot
      rw [Finset.mem_range] at hjnot
      have hgt : m0 < 2 * j + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
    have hrhs_eq : (-(2 : ℤ) ^ (m - 1)) - (-(2 : ℤ) ^ (m0 - 1)) =
        ((m : ℤ) - (m0 : ℤ)) +
        ∑ j ∈ Finset.range ((m + 1) / 2 - 1),
          ((m.choose (2 * (j + 1) + 1) : ℤ) - (m0.choose (2 * (j + 1) + 1) : ℤ)) * (-7) ^ (j + 1) := by
      rw [heq_m, heq_m0, hpad, ← Finset.sum_sub_distrib]
      have hlen : (m + 1) / 2 - 1 + 1 = (m + 1) / 2 := by omega
      conv_lhs => rw [← hlen, Finset.sum_range_succ']
      simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, ← sub_mul]
      rw [add_comm]
    have hsum_dvd : (7 : ℤ) ^ (r + 1) ∣
        ∑ j ∈ Finset.range ((m + 1) / 2 - 1),
          ((m.choose (2 * (j + 1) + 1) : ℤ) - (m0.choose (2 * (j + 1) + 1) : ℤ)) * (-7) ^ (j + 1) := by
      apply Finset.dvd_sum
      intro j _
      exact dvd_choose_sub_mul_seven_pow (by omega) h7r_int
    rw [hrhs_eq] at hlhs
    have h7r1_int : (7 : ℤ) ^ (r + 1) ∣ (m : ℤ) - (m0 : ℤ) :=
      (dvd_add_left hsum_dvd).mp hlhs
    apply h7r1_not
    have h7r1_nat : ((7 ^ (r + 1) : ℕ) : ℤ) ∣ ((m - m0 : ℕ) : ℤ) := by
      simpa [Nat.cast_sub (le_of_lt hm0_lt)] using h7r1_int
    exact Int.ofNat_dvd.mp h7r1_nat
  rcases hmod42 with h3 | h5 | h13
  · left; exact hkill 3 (by decide) h3
  · right; left; exact hkill 5 (by decide) h5
  · right; right; exact hkill 13 (by decide) h13

end OMA.P_oeis_a300869_R1_H1_R1_H1

open OMA.P_oeis_a300869_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a300869_R1_H1_R1.H1 := by
  intro q b hq hq2 hb heq hp
  have hsumq : ∑ i ∈ Finset.range 3, q ^ i = 1 + q + q ^ 2 := by
    simp [Finset.sum_range_succ]
  have hsum2 : ∑ i ∈ Finset.range (b + 1), 2 ^ i = 2 ^ (b + 1) - 1 := by
    have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
        omega
    exact h (b + 1)
  rw [hsumq] at hp ⊢
  rw [hsumq, hsum2] at heq
  have h2ge : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h1z : (1 + (q : ℤ) + (q : ℤ) ^ 2) = (2 : ℤ) ^ (b + 1) - 1 := by
    have hcast := congrArg (Nat.cast (R := ℤ)) heq
    push_cast [Nat.cast_sub h2ge] at hcast
    exact hcast
  have hRN : ((2 * q + 1 : ℤ)) ^ 2 + 7 = (2 : ℤ) ^ (b + 3) := by
    have h2 : (2 : ℤ) ^ (b + 3) = 4 * (2 : ℤ) ^ (b + 1) := by
      rw [show b + 3 = (b + 1) + 2 by omega, pow_add]; ring
    linarith
  -- If b + 1 is even, then b + 3 = 2k is even, impossible for prime q.
  have hmb_odd : Odd (b + 1) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, hk⟩
    have hk1 : b + 3 = 2 * (k + 1) := by omega
    have hdiff : ((2 : ℤ) ^ (k + 1) - (2 * q + 1 : ℤ)) * ((2 : ℤ) ^ (k + 1) + (2 * q + 1 : ℤ)) = 7 := by
      have : ((2 : ℤ) ^ (k + 1)) ^ 2 = (2 : ℤ) ^ (b + 3) := by
        rw [← pow_mul, mul_comm, hk1]
      linarith
    have hpos2 : (2 : ℤ) ^ (k + 1) + (2 * q + 1 : ℤ) > 0 := by positivity
    have hpos1 : (2 : ℤ) ^ (k + 1) - (2 * q + 1 : ℤ) > 0 := by nlinarith
    have hle7 : (2 : ℤ) ^ (k + 1) + (2 * q + 1 : ℤ) ≤ 7 := by nlinarith
    have hqge3 : 3 ≤ q := by
      have := hq.two_le; omega
    have hkge2 : 2 ≤ k := by omega
    have h2k : (8 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := by
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  -- Factor α = (q, 1) in Z[ω] with norm 2^(b+1).
  let α : ZO := ⟨(q : ℤ), 1⟩
  have hα_norm : ZO.norm α = (2 : ℤ) ^ (b + 1) := by
    simp only [α, ZO.norm]
    linarith
  have hα_odd : ¬ (2 : ℤ) ∣ α.b := by simp [α]
  have hUpm : U (b + 1) = 1 ∨ U (b + 1) = -1 := by
    rcases ZO.pow_of_norm_two_pow (b + 1) α hα_norm hα_odd with (h | h) | (h | h)
    · left; have := congrArg ZO.b h; simpa [α, U] using this.symm
    · right
      have := congrArg ZO.b h
      simp only [α, ZO.mul] at this
      simp only [U]
      linarith
    · right
      have hconj : ZO.pow ZO.omegaBar (b + 1) = ZO.conj (ZO.pow ZO.omega (b + 1)) := by
        rw [ZO.conj_pow, ZO.conj_omega]
      rw [hconj] at h
      have := congrArg ZO.b h
      simp only [α, ZO.conj] at this
      simp only [U]
      linarith
    · left
      have hconj : ZO.pow ZO.omegaBar (b + 1) = ZO.conj (ZO.pow ZO.omega (b + 1)) := by
        rw [ZO.conj_pow, ZO.conj_omega]
      rw [hconj] at h
      have := congrArg ZO.b h
      simp only [α, ZO.mul, ZO.conj] at this
      simp only [U]
      linarith
  have hUneg : U (b + 1) = -1 := by
    rcases hUpm with hpos | hneg
    · exfalso
      rcases hmb_odd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      have hmod := (U_mod_four_odd (k - 1)).1
      have hidx : 2 * (k - 1) + 3 = b + 1 := by omega
      rw [hidx, hpos] at hmod
      omega
    · exact hneg
  rcases ramanujan_nagell_U_neg_one (b + 1) hmb_odd (by omega) hUneg with h3 | h5 | h13
  · omega
  · rw [h5] at heq; norm_num at heq; exact heq
  · rw [h13] at heq
    norm_num at heq
    have hq90 : q = 90 := by nlinarith
    subst hq90
    exact absurd hq (by decide)
