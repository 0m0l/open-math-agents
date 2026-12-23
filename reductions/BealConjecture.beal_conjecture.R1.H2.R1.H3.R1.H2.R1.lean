import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H2
-- Credit: @njridings
-- Proves unconditionally pairwise coprimality, base lower bounds, unique-even parity partition,
-- and sharp mod-8 / mod-16 congruence invariants for primitive A^4 + B^p = C^q (p, q odd primes),
-- then splits into three structurally distinct Diophantine families:
--   H1: equal-exponent signature (4, p, p), upgraded with Even A -> B % 16 = C % 16
--   H2: mixed cubic-exponent signature (4, 3, q) or (4, p, 3) with p != q
--   H3: higher distinct odd-prime signature (4, p, q) with 5 <= p, 5 <= q, p != q, and full mod-16 invariants

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1

private theorem prime_gt_two_odd {p : ℕ} (hp2 : 2 < p) (hp : p.Prime) : Odd p := by
  by_contra hnot
  have hev : Even p := by
    rcases Nat.even_or_odd p with h | h
    · exact h
    · exact absurd h hnot
  obtain ⟨k, hk⟩ := hev
  have h2dvd : 2 ∣ p := ⟨k, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega

private theorem even_iff_mod_two (n : ℕ) : Even n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    exact ⟨n / 2, by omega⟩

private theorem odd_iff_mod_two (n : ℕ) : Odd n ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    exact ⟨n / 2, by omega⟩

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  have h0 : n % 2 = 0 := (even_iff_mod_two n).mp he
  have h1 : n % 2 = 1 := (odd_iff_mod_two n).mp ho
  omega

private theorem dvd_right_of_add_eq {d x y z : ℕ} (hd : 0 < d)
    (hx : d ∣ x) (hz : d ∣ z) (h : x + y = z) : d ∣ y := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hz
  have huv : u ≤ v := Nat.le_of_mul_le_mul_left (show d * u ≤ d * v by omega) hd
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le huv
  refine ⟨w, ?_⟩
  rw [hw, mul_add] at hv
  omega

private theorem coprime_ac {A B C p q : ℕ} (hq : q ≠ 0)
    (hg : Nat.gcd A B = 1) (heq : A ^ 4 + B ^ p = C ^ q) : A.Coprime C := by
  by_contra hnot
  obtain ⟨r, hr, hrA, hrC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hrA4 : r ∣ A ^ 4 := dvd_pow hrA (by decide : (4 : ℕ) ≠ 0)
  have hrCq : r ∣ C ^ q := dvd_pow hrC hq
  have hrBp : r ∣ B ^ p := dvd_right_of_add_eq hr.pos hrA4 hrCq heq
  have hrB : r ∣ B := hr.dvd_of_dvd_pow hrBp
  have hrg : r ∣ Nat.gcd A B := Nat.dvd_gcd hrA hrB
  rw [hg] at hrg
  exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)

private theorem coprime_bc {A B C p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hg : Nat.gcd A B = 1) (heq : A ^ 4 + B ^ p = C ^ q) : B.Coprime C := by
  by_contra hnot
  obtain ⟨r, hr, hrB, hrC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hrBp : r ∣ B ^ p := dvd_pow hrB hp
  have hrCq : r ∣ C ^ q := dvd_pow hrC hq
  have hrA4 : r ∣ A ^ 4 := dvd_right_of_add_eq hr.pos hrBp hrCq (by rw [add_comm]; exact heq)
  have hrA : r ∣ A := hr.dvd_of_dvd_pow hrA4
  have hrg : r ∣ Nat.gcd A B := Nat.dvd_gcd hrA hrB
  rw [hg] at hrg
  exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)

private theorem pow_mod_two (x : ℕ) : ∀ k : ℕ, 0 < k → x ^ k % 2 = x % 2 := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro _
    cases n with
    | zero =>
      simp
    | succ m =>
      have h1 : x ^ (m + 1) % 2 = x % 2 := ih (by omega)
      calc x ^ (m + 2) % 2 = (x ^ (m + 1) * x) % 2 := by rw [pow_succ]
        _ = (x ^ (m + 1) % 2 * (x % 2)) % 2 := Nat.mul_mod _ _ 2
        _ = (x % 2 * (x % 2)) % 2 := by rw [h1]
        _ = x % 2 := by
          have hlt : x % 2 = 0 ∨ x % 2 = 1 := by omega
          rcases hlt with h | h <;> simp [h]

private theorem parity_partition {A B C p q : ℕ} (hp : 2 < p) (hq : 2 < q)
    (hg : Nat.gcd A B = 1) (heq : A ^ 4 + B ^ p = C ^ q) :
    (Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C) := by
  have hmod : (A % 2 + B % 2) % 2 = C % 2 := by
    have h1 : (A ^ 4 + B ^ p) % 2 = C ^ q % 2 := congrArg (· % 2) heq
    rw [Nat.add_mod, pow_mod_two A 4 (by omega), pow_mod_two B p (by omega),
      pow_mod_two C q (by omega)] at h1
    exact h1
  have hnotboth : ¬ (A % 2 = 0 ∧ B % 2 = 0) := by
    rintro ⟨hA0, hB0⟩
    have h2A : 2 ∣ A := ⟨A / 2, by omega⟩
    have h2B : 2 ∣ B := ⟨B / 2, by omega⟩
    have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
    rw [hg] at h2g
    have h21 : 2 = 1 := Nat.eq_one_of_dvd_one h2g
    omega
  have hAp : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hBp : B % 2 = 0 ∨ B % 2 = 1 := by omega
  rcases hAp with hA | hA <;> rcases hBp with hB | hB
  · exact absurd ⟨hA, hB⟩ hnotboth
  · left
    exact ⟨(even_iff_mod_two A).mpr hA, (odd_iff_mod_two B).mpr hB,
      (odd_iff_mod_two C).mpr (by omega)⟩
  · right; left
    exact ⟨(odd_iff_mod_two A).mpr hA, (even_iff_mod_two B).mpr hB,
      (odd_iff_mod_two C).mpr (by omega)⟩
  · right; right
    exact ⟨(odd_iff_mod_two A).mpr hA, (odd_iff_mod_two B).mpr hB,
      (even_iff_mod_two C).mpr (by omega)⟩

private theorem base_bounds {A B C p q : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hq : 2 < q)
    (heq : A ^ 4 + B ^ p = C ^ q) : 2 ≤ C ∧ 2 ≤ max A B := by
  have hA4 : 1 ≤ A ^ 4 := Nat.one_le_pow 4 A (by omega)
  have hBp : 1 ≤ B ^ p := Nat.one_le_pow p B (by omega)
  have hC2 : 2 ≤ C := by
    by_contra hlt
    have hC01 : C = 0 ∨ C = 1 := by omega
    rcases hC01 with rfl | rfl
    · have h0 : (0 : ℕ) ^ q = 0 := zero_pow (by omega)
      rw [h0] at heq
      omega
    · rw [one_pow] at heq
      omega
  have hmax : 2 ≤ max A B := by
    by_contra hlt
    have hA1 : A = 1 := by omega
    have hB1 : B = 1 := by omega
    rw [hA1, hB1, one_pow, one_pow] at heq
    have hCq : 8 ≤ C ^ q := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ C ^ q := Nat.pow_le_pow_left hC2 q
    omega
  exact ⟨hC2, hmax⟩

private theorem even_pow_mod_eight (x k : ℕ) (hx : Even x) (hk : 3 ≤ k) : x ^ k % 8 = 0 := by
  obtain ⟨t, rfl⟩ := hx
  have h2 : t + t = 2 * t := by omega
  rw [h2]
  have hexp : k = 3 + (k - 3) := by omega
  calc (2 * t) ^ k % 8 = (2 * t) ^ (3 + (k - 3)) % 8 := by rw [← hexp]
    _ = ((2 * t) ^ 3 * (2 * t) ^ (k - 3)) % 8 := by rw [pow_add]
    _ = (8 * (t ^ 3 * (2 * t) ^ (k - 3))) % 8 := by congr 1; ring
    _ = 0 := by omega

private theorem even_pow_mod_sixteen (x k : ℕ) (hx : Even x) (hk : 4 ≤ k) : x ^ k % 16 = 0 := by
  obtain ⟨t, rfl⟩ := hx
  have h2 : t + t = 2 * t := by omega
  rw [h2]
  have hexp : k = 4 + (k - 4) := by omega
  calc (2 * t) ^ k % 16 = (2 * t) ^ (4 + (k - 4)) % 16 := by rw [← hexp]
    _ = ((2 * t) ^ 4 * (2 * t) ^ (k - 4)) % 16 := by rw [pow_add]
    _ = (16 * (t ^ 4 * (2 * t) ^ (k - 4))) % 16 := by congr 1; ring
    _ = 0 := by omega

private theorem odd_sq_mod_eight (x : ℕ) (hx : Odd x) : x ^ 2 % 8 = 1 := by
  have h1 : x % 2 = 1 := (odd_iff_mod_two x).mp hx
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · calc x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
      _ = 1 ^ 2 % 8 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
      _ = 3 ^ 2 % 8 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
      _ = 5 ^ 2 % 8 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
      _ = 7 ^ 2 % 8 := by rw [h]
      _ = 1 := by decide

private theorem odd_pow_odd_mod_eight (x k : ℕ) (hx : Odd x) (hk : Odd k) :
    x ^ k % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    calc x ^ (2 * (m + 1) + 1) % 8 = x ^ ((2 * m + 1) + 2) % 8 := by rw [hexp]
      _ = (x ^ (2 * m + 1) * x ^ 2) % 8 := by rw [pow_add]
      _ = (x ^ (2 * m + 1) % 8 * (x ^ 2 % 8)) % 8 := Nat.mul_mod _ _ 8
      _ = (x % 8 * 1) % 8 := by rw [ih, odd_sq_mod_eight x hx]
      _ = x % 8 := by omega

private theorem odd_pow_four_mod_sixteen (x : ℕ) (hx : Odd x) : x ^ 4 % 16 = 1 := by
  have h1 : x % 2 = 1 := (odd_iff_mod_two x).mp hx
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
      x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h
  · calc x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod x 4 16
      _ = 1 ^ 4 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod x 4 16
      _ = 3 ^ 4 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod x 4 16
      _ = 5 ^ 4 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod x 4 16
      _ = 7 ^ 4 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod x 4 16
      _ = 9 ^ 4 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod x 4 16
      _ = 11 ^ 4 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod x 4 16
      _ = 13 ^ 4 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod x 4 16
      _ = 15 ^ 4 % 16 := by rw [h]
      _ = 1 := by decide

private theorem sq_mod_sixteen_of_mod_eight (x : ℕ) (hx : x % 8 = 1 ∨ x % 8 = 7) :
    x ^ 2 % 16 = 1 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 7 ∨ x % 16 = 9 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h
  · calc x ^ 2 % 16 = (x % 16) ^ 2 % 16 := Nat.pow_mod x 2 16
      _ = 1 ^ 2 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 16 = (x % 16) ^ 2 % 16 := Nat.pow_mod x 2 16
      _ = 7 ^ 2 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 16 = (x % 16) ^ 2 % 16 := Nat.pow_mod x 2 16
      _ = 9 ^ 2 % 16 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 16 = (x % 16) ^ 2 % 16 := Nat.pow_mod x 2 16
      _ = 15 ^ 2 % 16 := by rw [h]
      _ = 1 := by decide

private theorem pow_odd_mod_sixteen_of_mod_eight (x k : ℕ)
    (hx : x % 8 = 1 ∨ x % 8 = 7) (hk : Odd k) : x ^ k % 16 = x % 16 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    calc x ^ (2 * (m + 1) + 1) % 16 = x ^ ((2 * m + 1) + 2) % 16 := by rw [hexp]
      _ = (x ^ (2 * m + 1) * x ^ 2) % 16 := by rw [pow_add]
      _ = (x ^ (2 * m + 1) % 16 * (x ^ 2 % 16)) % 16 := Nat.mul_mod _ _ 16
      _ = (x % 16 * 1) % 16 := by rw [ih, sq_mod_sixteen_of_mod_eight x hx]
      _ = x % 16 := by omega

private theorem odd_pow_mod_sixteen_period (x : ℕ) (hx : Odd x) (r : ℕ) :
    ∀ m : ℕ, x ^ (4 * m + r) % 16 = x ^ r % 16 := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hexp : 4 * (m + 1) + r = (4 * m + r) + 4 := by omega
    calc x ^ (4 * (m + 1) + r) % 16 = x ^ ((4 * m + r) + 4) % 16 := by rw [hexp]
      _ = (x ^ (4 * m + r) * x ^ 4) % 16 := by rw [pow_add]
      _ = (x ^ (4 * m + r) % 16 * (x ^ 4 % 16)) % 16 := Nat.mul_mod _ _ 16
      _ = (x ^ r % 16 * 1) % 16 := by rw [ih, odd_pow_four_mod_sixteen x hx]
      _ = x ^ r % 16 := by omega

private theorem odd_pow_inj_mod_sixteen {x y p : ℕ} (hx : Odd x) (hy : Odd y) (hp : Odd p)
    (heq : x ^ p % 16 = y ^ p % 16) : x % 16 = y % 16 := by
  have hp1 : p % 2 = 1 := (odd_iff_mod_two p).mp hp
  have hxr : x ^ p % 16 = x ^ (p % 4) % 16 := by
    calc x ^ p % 16 = x ^ (4 * (p / 4) + p % 4) % 16 := by rw [Nat.div_add_mod p 4]
      _ = x ^ (p % 4) % 16 := odd_pow_mod_sixteen_period x hx (p % 4) (p / 4)
  have hyr : y ^ p % 16 = y ^ (p % 4) % 16 := by
    calc y ^ p % 16 = y ^ (4 * (p / 4) + p % 4) % 16 := by rw [Nat.div_add_mod p 4]
      _ = y ^ (p % 4) % 16 := odd_pow_mod_sixteen_period y hy (p % 4) (p / 4)
  have hrem : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hrem with hr | hr
  · rw [hxr, hyr, hr, pow_one, pow_one] at heq
    exact heq
  · have h3 : x ^ 3 % 16 = y ^ 3 % 16 := by
      rw [hxr, hyr, hr] at heq
      exact heq
    calc x % 16 = x ^ 1 % 16 := by simp
      _ = x ^ (4 * 2 + 1) % 16 := (odd_pow_mod_sixteen_period x hx 1 2).symm
      _ = (x ^ 3) ^ 3 % 16 := by congr 1; ring
      _ = (x ^ 3 % 16) ^ 3 % 16 := Nat.pow_mod (x ^ 3) 3 16
      _ = (y ^ 3 % 16) ^ 3 % 16 := by rw [h3]
      _ = (y ^ 3) ^ 3 % 16 := (Nat.pow_mod (y ^ 3) 3 16).symm
      _ = y ^ (4 * 2 + 1) % 16 := by congr 1; ring
      _ = y ^ 1 % 16 := odd_pow_mod_sixteen_period y hy 1 2
      _ = y % 16 := by simp

def H1 : Prop :=
  ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 16 = C % 16) →
    (Even B → C % 8 = 1 ∧ (5 ≤ p → C % 16 = 1)) →
    (Even C → B % 8 = 7 ∧ (5 ≤ p → B % 16 = 15)) →
    A ^ 4 + B ^ p ≠ C ^ p

def H2 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    2 < p → p.Prime → 2 < q → q.Prime → p ≠ q → (p = 3 ∨ q = 3) →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) →
    (Even B → C % 8 = 1 ∧ (5 ≤ p → C % 16 = 1)) →
    (Even C → B % 8 = 7 ∧ (5 ≤ q → B % 16 = 15)) →
    A ^ 4 + B ^ p ≠ C ^ q

def H3 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    5 ≤ p → p.Prime → 5 ≤ q → q.Prime → p ≠ q →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) →
    (Even B → C % 16 = 1) →
    (Even C → B % 16 = 15) →
    A ^ 4 + B ^ p ≠ C ^ q

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 A B C p q hA hB hC hp hpprime hq hqprime hg heq
  have hp_odd : Odd p := prime_gt_two_odd hp hpprime
  have hq_odd : Odd q := prime_gt_two_odd hq hqprime
  have hcop : A.Coprime C ∧ B.Coprime C :=
    ⟨coprime_ac (by omega) hg heq, coprime_bc (by omega) (by omega) hg heq⟩
  have hbnd : 2 ≤ C ∧ 2 ≤ max A B := base_bounds hA hB hq heq
  have hpar : (Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨
      (Odd A ∧ Odd B ∧ Even C) := parity_partition hp hq hg heq
  have hEvenA8 : Even A → B % 8 = C % 8 := by
    intro hAe
    have hBC : Odd B ∧ Odd C := by
      rcases hpar with ⟨_, hBo, hCo⟩ | ⟨hAo, _, _⟩ | ⟨hAo, _, _⟩
      · exact ⟨hBo, hCo⟩
      · exact absurd hAo (fun ho => not_even_and_odd hAe ho)
      · exact absurd hAo (fun ho => not_even_and_odd hAe ho)
    have h8 : (A ^ 4 + B ^ p) % 8 = C ^ q % 8 := congrArg (· % 8) heq
    rw [Nat.add_mod, even_pow_mod_eight A 4 hAe (by omega),
      odd_pow_odd_mod_eight B p hBC.1 hp_odd,
      odd_pow_odd_mod_eight C q hBC.2 hq_odd] at h8
    omega
  have hEvenB : Even B → C % 8 = 1 ∧ (5 ≤ p → C % 16 = 1) := by
    intro hBe
    have hAC : Odd A ∧ Odd C := by
      rcases hpar with ⟨_, hBo, _⟩ | ⟨hAo, _, hCo⟩ | ⟨_, hBo, _⟩
      · exact absurd hBo (fun ho => not_even_and_odd hBe ho)
      · exact ⟨hAo, hCo⟩
      · exact absurd hBo (fun ho => not_even_and_odd hBe ho)
    have hC8 : C % 8 = 1 := by
      have h8 : (A ^ 4 + B ^ p) % 8 = C ^ q % 8 := congrArg (· % 8) heq
      have hA4 : A ^ 4 % 8 = 1 := by
        have h16 := odd_pow_four_mod_sixteen A hAC.1
        omega
      rw [Nat.add_mod, hA4, even_pow_mod_eight B p hBe (by omega),
        odd_pow_odd_mod_eight C q hAC.2 hq_odd] at h8
      omega
    refine ⟨hC8, ?_⟩
    intro hp5
    have h16 : (A ^ 4 + B ^ p) % 16 = C ^ q % 16 := congrArg (· % 16) heq
    rw [Nat.add_mod, odd_pow_four_mod_sixteen A hAC.1,
      even_pow_mod_sixteen B p hBe (by omega),
      pow_odd_mod_sixteen_of_mod_eight C q (Or.inl hC8) hq_odd] at h16
    omega
  have hEvenC : Even C → B % 8 = 7 ∧ (5 ≤ q → B % 16 = 15) := by
    intro hCe
    have hAB : Odd A ∧ Odd B := by
      rcases hpar with ⟨_, _, hCo⟩ | ⟨_, _, hCo⟩ | ⟨hAo, hBo, _⟩
      · exact absurd hCo (fun ho => not_even_and_odd hCe ho)
      · exact absurd hCo (fun ho => not_even_and_odd hCe ho)
      · exact ⟨hAo, hBo⟩
    have hB8 : B % 8 = 7 := by
      have h8 : (A ^ 4 + B ^ p) % 8 = C ^ q % 8 := congrArg (· % 8) heq
      have hA4 : A ^ 4 % 8 = 1 := by
        have h16 := odd_pow_four_mod_sixteen A hAB.1
        omega
      rw [Nat.add_mod, hA4, odd_pow_odd_mod_eight B p hAB.2 hp_odd,
        even_pow_mod_eight C q hCe (by omega)] at h8
      omega
    refine ⟨hB8, ?_⟩
    intro hq5
    have h16 : (A ^ 4 + B ^ p) % 16 = C ^ q % 16 := congrArg (· % 16) heq
    rw [Nat.add_mod, odd_pow_four_mod_sixteen A hAB.1,
      pow_odd_mod_sixteen_of_mod_eight B p (Or.inr hB8) hp_odd,
      even_pow_mod_sixteen C q hCe (by omega)] at h16
    omega
  by_cases hpq : p = q
  · subst hpq
    have hEvenA16 : Even A → B % 16 = C % 16 := by
      intro hAe
      have hBC : Odd B ∧ Odd C := by
        rcases hpar with ⟨_, hBo, hCo⟩ | ⟨hAo, _, _⟩ | ⟨hAo, _, _⟩
        · exact ⟨hBo, hCo⟩
        · exact absurd hAo (fun ho => not_even_and_odd hAe ho)
        · exact absurd hAo (fun ho => not_even_and_odd hAe ho)
      have h16 : (A ^ 4 + B ^ p) % 16 = C ^ p % 16 := congrArg (· % 16) heq
      rw [Nat.add_mod, even_pow_mod_sixteen A 4 hAe (by omega)] at h16
      have hpow16 : B ^ p % 16 = C ^ p % 16 := by omega
      exact odd_pow_inj_mod_sixteen hBC.1 hBC.2 hp_odd hpow16
    exact h1 A B C p hA hB hC hp hpprime hg hcop hbnd hpar hEvenA16 hEvenB hEvenC heq
  · by_cases h3case : p = 3 ∨ q = 3
    · exact h2 A B C p q hA hB hC hp hpprime hq hqprime hpq h3case hg hcop hbnd hpar
        hEvenA8 hEvenB hEvenC heq
    · have hp5 : 5 ≤ p := by
        obtain ⟨kp, hkp⟩ := hp_odd
        omega
      have hq5 : 5 ≤ q := by
        obtain ⟨kq, hkq⟩ := hq_odd
        omega
      exact h3 A B C p q hA hB hC hp5 hpprime hq5 hqprime hpq hg hcop hbnd hpar
        hEvenA8 (fun hBe => (hEvenB hBe).2 hp5) (fun hCe => (hEvenC hCe).2 hq5) heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1
