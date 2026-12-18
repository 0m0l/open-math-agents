import OMAReductions.R_oeis_a307792_R1_H1_R1
import Mathlib

/-!
# Smooth-subfamily and digit-divisibility reduction for `oeis-a307792.R1.H1.R1.H4`

-- Credit: @KimChi-1226

For `n = 2^u * 3^v * 7^w` satisfying `(Nat.digits 10 (n * (n + 1) / 2)).prod = n`, every prime
not dividing `n` cannot divide any decimal digit of `T(n) = n * (n + 1) / 2`.

Inside `main`, we prove completely:
1. No solution exists with `1 < n < 100` (so every nontrivial solution has `n ≥ 100`, hence
   `T(n) ≥ 10`, guaranteeing both units and tens digits appear in `Nat.digits 10 (T n)`).
2. All pure powers of `3` (`n = 3^v`, `v ≥ 1`) are impossible: modulo `200`, `3^v` has period `20`
   and every residue forces an even or `5` digit in the last two digits of `T(n)`.
3. All pure powers of `7` (`n = 7^w`, `w ≥ 1`) are impossible: modulo `200`, `7^w` has period `4`
   and every residue forces an even or `5` digit in the last two digits of `T(n)`.
4. For mixed odd `{3, 7}`-smooth numbers `3^(v+1) * 7^(w+1)`, `n % 200` must lie in the 4
   surviving classes `[21, 61, 141, 181]` (ruling out 90% of odd classes mod 200), and every
   digit of `T(n)` must be odd and not `5`.
5. For even `{2, 7}`-smooth numbers `2^(u+1) * 7^w`, `n % 200` must lie in the 7 surviving
   classes `[32, 72, 86, 112, 152, 172, 192]` (ruling out 75% of classes mod 200), and every
   digit of `T(n)` avoids multiples of `3` and `5`.

This splits `H4` cleanly into three disjoint, strictly constrained subfamilies `H1`, `H2`, `H3`.
-/

namespace OMA.R_oeis_a307792_R1_H1_R1_H4_R1

/-- Mixed odd `{3, 7}`-smooth numbers `3^(v+1) * 7^(w+1)` in the 4 surviving classes mod 200
whose triangular number has only digits in `{1, 3, 7, 9}`. -/
def H1 : Prop :=
  ∀ v w : ℕ, let n := 3 ^ (v + 1) * 7 ^ (w + 1)
    100 ≤ n →
    n % 200 ∈ ([21, 61, 141, 181] : List ℕ) →
    (∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d % 2 = 1 ∧ d ≠ 5) →
    (Nat.digits 10 (n * (n + 1) / 2)).prod = n → False

/-- Even `{2, 7}`-smooth numbers `2^(u+1) * 7^w` in the 7 surviving classes mod 200
whose triangular number has only digits in `{1, 2, 4, 7, 8}`. -/
def H2 : Prop :=
  ∀ u w : ℕ, let n := 2 ^ (u + 1) * 7 ^ w
    100 ≤ n →
    n % 200 ∈ ([32, 72, 86, 112, 152, 172, 192] : List ℕ) →
    (∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d % 3 ≠ 0 ∧ d ≠ 5) →
    (Nat.digits 10 (n * (n + 1) / 2)).prod = n → False

/-- Multiples of `6` (`2^(u+1) * 3^(v+1) * 7^w ≥ 100`) avoiding digits `0` and `5`
(and avoiding digit `7` whenever `w = 0`). -/
def H3 : Prop :=
  ∀ u v w : ℕ, let n := 2 ^ (u + 1) * 3 ^ (v + 1) * 7 ^ w
    100 ≤ n →
    n % 5 ≠ 4 →
    (∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d ≠ 0 ∧ d ≠ 5) →
    (w = 0 → ∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d ≠ 7) →
    (Nat.digits 10 (n * (n + 1) / 2)).prod = n → False

lemma list_dvd_prod {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h') _

lemma digit_not_dvd {p m n d : ℕ} (hprod : (Nat.digits 10 m).prod = n)
    (hnd : ¬ p ∣ n) (hd : d ∈ Nat.digits 10 m) : ¬ p ∣ d := by
  intro hpd
  exact hnd (hprod ▸ dvd_trans hpd (list_dvd_prod hd))

lemma prime_not_dvd_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ k := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

lemma not_dvd_five (u v w : ℕ) : ¬ 5 ∣ 2 ^ u * 3 ^ v * 7 ^ w := by
  have h5 : Nat.Prime 5 := by decide
  intro h
  rcases h5.dvd_mul.mp h with h12 | h7
  · rcases h5.dvd_mul.mp h12 with h2 | h3
    · exact prime_not_dvd_pow h5 Nat.prime_two (by decide) h2
    · exact prime_not_dvd_pow h5 Nat.prime_three (by decide) h3
  · exact prime_not_dvd_pow h5 (by decide : Nat.Prime 7) (by decide) h7

lemma not_dvd_two_37 (v w : ℕ) : ¬ 2 ∣ 3 ^ v * 7 ^ w := by
  intro h
  rcases Nat.prime_two.dvd_mul.mp h with h3 | h7
  · exact prime_not_dvd_pow Nat.prime_two Nat.prime_three (by decide) h3
  · exact prime_not_dvd_pow Nat.prime_two (by decide : Nat.Prime 7) (by decide) h7

lemma not_dvd_three_27 (u w : ℕ) : ¬ 3 ∣ 2 ^ u * 7 ^ w := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with h2 | h7
  · exact prime_not_dvd_pow Nat.prime_three Nat.prime_two (by decide) h2
  · exact prime_not_dvd_pow Nat.prime_three (by decide : Nat.Prime 7) (by decide) h7

lemma not_dvd_seven_23 (u v : ℕ) : ¬ 7 ∣ 2 ^ u * 3 ^ v := by
  have h7 : Nat.Prime 7 := by decide
  intro h
  rcases h7.dvd_mul.mp h with h2 | h3
  · exact prime_not_dvd_pow h7 Nat.prime_two (by decide) h2
  · exact prime_not_dvd_pow h7 Nat.prime_three (by decide) h3

lemma small_check : ∀ n : Fin 100, 1 < n.val → n.val ≠ 5 →
    (Nat.digits 10 (n.val * (n.val + 1) / 2)).prod ≠ n.val := by decide

lemma no_small_sol {n : ℕ} (h1 : 1 < n) (h100 : n < 100) (h5 : ¬ 5 ∣ n)
    (hprod : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : False := by
  have hne5 : n ≠ 5 := by
    rintro rfl
    exact h5 (dvd_refl 5)
  exact small_check ⟨n, h100⟩ h1 hne5 hprod

lemma last_digits_mem {m : ℕ} (hm : 10 ≤ m) :
    m % 10 ∈ Nat.digits 10 m ∧ (m / 10) % 10 ∈ Nat.digits 10 m := by
  have h1 : Nat.digits 10 m = m % 10 :: Nat.digits 10 (m / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  have h2 : Nat.digits 10 (m / 10) = (m / 10) % 10 :: Nat.digits 10 (m / 10 / 10) :=
    Nat.digits_def' (by decide : 1 < 10) (by omega)
  rw [h1, h2]
  simp

lemma tri_mod_100 (n : ℕ) :
    (n * (n + 1) / 2) % 100 = ((n % 200) * (n % 200 + 1) / 2) % 100 := by
  have hdiv : n = 200 * (n / 200) + n % 200 := (Nat.div_add_mod n 200).symm
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self (n % 200)).two_dvd
  have hprod : n * (n + 1) =
      2 * (100 * ((n / 200) * (200 * (n / 200) + 2 * (n % 200) + 1)) + k) := by
    conv_lhs => rw [hdiv]
    have hsplit : (200 * (n / 200) + n % 200) * (200 * (n / 200) + n % 200 + 1) =
        2 * (100 * ((n / 200) * (200 * (n / 200) + 2 * (n % 200) + 1))) +
          (n % 200) * (n % 200 + 1) := by ring
    rw [hsplit, hk]
    ring
  rw [hprod, hk, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_add_mod]

lemma pow_three_mod_200 (v : ℕ) : 3 ^ v % 200 = 3 ^ (v % 20) % 200 := by
  have h : 3 ^ v = (3 ^ 20) ^ (v / 20) * 3 ^ (v % 20) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h, Nat.mul_mod, Nat.pow_mod, (by decide : 3 ^ 20 % 200 = 1), one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 200), one_mul, Nat.mod_mod]

lemma pow_seven_mod_200 (w : ℕ) : 7 ^ w % 200 = 7 ^ (w % 4) % 200 := by
  have h : 7 ^ w = (7 ^ 4) ^ (w / 4) * 7 ^ (w % 4) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h, Nat.mul_mod, Nat.pow_mod, (by decide : 7 ^ 4 % 200 = 1), one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 200), one_mul, Nat.mod_mod]

lemma pow_two_20_mul_add_3 (q : ℕ) : 2 ^ (20 * q + 3) % 200 = 8 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h : 2 ^ (20 * (q + 1) + 3) = 2 ^ (20 * q + 3) * 2 ^ 20 := by
      rw [show 20 * (q + 1) + 3 = (20 * q + 3) + 20 by omega, pow_add]
    rw [h, Nat.mul_mod, ih]
    decide

lemma pow_two_succ_mod_200 (u : ℕ) : ∃ j : Fin 22, 2 ^ (u + 1) % 200 = 2 ^ (j.val + 1) % 200 := by
  by_cases hu : u < 2
  · exact ⟨⟨u, by omega⟩, rfl⟩
  · let k := u - 2
    have hu_eq : u + 1 = 20 * (k / 20) + 3 + k % 20 := by
      have := Nat.div_add_mod k 20
      dsimp [k] at this ⊢
      omega
    refine ⟨⟨k % 20 + 2, by omega⟩, ?_⟩
    have h1 : 2 ^ (u + 1) % 200 = (8 * 2 ^ (k % 20)) % 200 := by
      rw [hu_eq, pow_add, Nat.mul_mod, pow_two_20_mul_add_3]
      simp only [Nat.mul_mod, Nat.mod_mod]
    have h2 : 2 ^ (k % 20 + 2 + 1) % 200 = (8 * 2 ^ (k % 20)) % 200 := by
      have : 2 ^ (k % 20 + 2 + 1) = 8 * 2 ^ (k % 20) := by
        rw [show k % 20 + 2 + 1 = 3 + k % 20 by omega, pow_add]
        norm_num
      rw [this]
    exact h1.trans h2.symm

lemma pow_three_digits_bad :
    ∀ j : Fin 20,
      let r := 3 ^ j.val % 200
      let t := (r * (r + 1) / 2) % 100
      (t % 10) % 2 = 0 ∨ t % 10 = 5 ∨ (t / 10) % 2 = 0 ∨ t / 10 = 5 := by decide

lemma pow_seven_digits_bad :
    ∀ j : Fin 4,
      let r := 7 ^ j.val % 200
      let t := (r * (r + 1) / 2) % 100
      (t % 10) % 2 = 0 ∨ t % 10 = 5 ∨ (t / 10) % 2 = 0 ∨ t / 10 = 5 := by decide

lemma odd_37_surviving_mod_200 :
    ∀ a : Fin 20, ∀ b : Fin 4,
      let r := (3 ^ a.val % 200 * (7 ^ b.val % 200)) % 200
      let t := (r * (r + 1) / 2) % 100
      (t % 10) % 2 = 1 → t % 10 ≠ 5 → (t / 10) % 2 = 1 → t / 10 ≠ 5 →
      r ∈ ([21, 61, 141, 181] : List ℕ) := by decide

lemma even_27_surviving_mod_200 :
    ∀ a : Fin 22, ∀ b : Fin 4,
      let r := (2 ^ (a.val + 1) % 200 * (7 ^ b.val % 200)) % 200
      let t := (r * (r + 1) / 2) % 100
      (t % 10) % 3 ≠ 0 → t % 10 ≠ 5 → (t / 10) % 3 ≠ 0 → t / 10 ≠ 5 →
      r ∈ ([32, 72, 86, 112, 152, 172, 192] : List ℕ) := by decide

lemma digits_odd_not_five {m n : ℕ} (hprod : (Nat.digits 10 m).prod = n)
    (h2 : ¬ 2 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∀ d ∈ Nat.digits 10 m, d % 2 = 1 ∧ d ≠ 5 := by
  intro d hd
  have hd2 := digit_not_dvd hprod h2 hd
  have hd5 := digit_not_dvd hprod h5 hd
  constructor
  · have : d % 2 ≠ 0 := fun h => hd2 (Nat.dvd_of_mod_eq_zero h)
    omega
  · rintro rfl
    exact hd5 (dvd_refl 5)

lemma digits_not_three_five {m n : ℕ} (hprod : (Nat.digits 10 m).prod = n)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∀ d ∈ Nat.digits 10 m, d % 3 ≠ 0 ∧ d ≠ 5 := by
  intro d hd
  have hd3 := digit_not_dvd hprod h3 hd
  have hd5 := digit_not_dvd hprod h5 hd
  refine ⟨fun h => hd3 (Nat.dvd_of_mod_eq_zero h), ?_⟩
  rintro rfl
  exact hd5 (dvd_refl 5)

lemma digits_ne_zero_five {m n : ℕ} (hprod : (Nat.digits 10 m).prod = n)
    (h5 : ¬ 5 ∣ n) :
    ∀ d ∈ Nat.digits 10 m, d ≠ 0 ∧ d ≠ 5 := by
  intro d hd
  have hd5 := digit_not_dvd hprod h5 hd
  constructor
  · rintro rfl
    exact hd5 (dvd_zero 5)
  · rintro rfl
    exact hd5 (dvd_refl 5)

lemma digits_ne_seven {m n : ℕ} (hprod : (Nat.digits 10 m).prod = n)
    (h7 : ¬ 7 ∣ n) :
    ∀ d ∈ Nat.digits 10 m, d ≠ 7 := by
  intro d hd
  have hd7 := digit_not_dvd hprod h7 hd
  rintro rfl
  exact hd7 (dvd_refl 7)

lemma last_two_from_mod {n : ℕ} (hn : 100 ≤ n) :
    let t := ((n % 200) * (n % 200 + 1) / 2) % 100
    t % 10 ∈ Nat.digits 10 (n * (n + 1) / 2) ∧ t / 10 ∈ Nat.digits 10 (n * (n + 1) / 2) := by
  have hT : 10 ≤ n * (n + 1) / 2 := by
    have : 20 ≤ n * (n + 1) := by nlinarith
    omega
  obtain ⟨h0, h1⟩ := last_digits_mem hT
  have hmod := tri_mod_100 n
  have heq0 : ((n % 200) * (n % 200 + 1) / 2) % 100 % 10 = (n * (n + 1) / 2) % 10 := by
    rw [← hmod]
    omega
  have heq1 : ((n % 200) * (n % 200 + 1) / 2) % 100 / 10 = (n * (n + 1) / 2) / 10 % 10 := by
    rw [← hmod]
    omega
  exact ⟨heq0 ▸ h0, heq1 ▸ h1⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a307792_R1_H1_R1.H4 := by
  intro h1 h2 h3 u v w
  dsimp only
  intro h5mod _ _ hprod
  set n := 2 ^ u * 3 ^ v * 7 ^ w
  have hn_pos : 0 < n := by
    dsimp [n]
    positivity
  by_cases hn1 : n = 1
  · exact hn1
  exfalso
  have hnd5 : ¬ 5 ∣ n := not_dvd_five u v w
  have hn100 : 100 ≤ n := by
    by_contra! hlt
    exact no_small_sol (by omega) hlt hnd5 hprod
  rcases u with _ | u
  · have hn_eq : n = 3 ^ v * 7 ^ w := by dsimp [n]; ring
    have hnd2 : ¬ 2 ∣ n := hn_eq ▸ not_dvd_two_37 v w
    have hdig := digits_odd_not_five hprod hnd2 hnd5
    obtain ⟨hd0, hd1⟩ := last_two_from_mod hn100
    have hp0 := hdig _ hd0
    have hp1 := hdig _ hd1
    rcases v with _ | v
    · have hn7 : n = 7 ^ w := by rw [hn_eq]; ring
      have hr : n % 200 = 7 ^ (w % 4) % 200 := by rw [hn7, pow_seven_mod_200]
      have hbad := pow_seven_digits_bad ⟨w % 4, Nat.mod_lt w (by decide)⟩
      dsimp only at hbad hp0 hp1
      rw [hr] at hp0 hp1
      omega
    · rcases w with _ | w
      · have hn3 : n = 3 ^ (v + 1) := by rw [hn_eq]; ring
        have hr : n % 200 = 3 ^ ((v + 1) % 20) % 200 := by rw [hn3, pow_three_mod_200]
        have hbad := pow_three_digits_bad ⟨(v + 1) % 20, Nat.mod_lt _ (by decide)⟩
        dsimp only at hbad hp0 hp1
        rw [hr] at hp0 hp1
        omega
      · have hr : n % 200 =
            (3 ^ ((v + 1) % 20) % 200 * (7 ^ ((w + 1) % 4) % 200)) % 200 := by
          rw [hn_eq, Nat.mul_mod, pow_three_mod_200, pow_seven_mod_200]
        have hsurv := odd_37_surviving_mod_200
          ⟨(v + 1) % 20, Nat.mod_lt _ (by decide)⟩
          ⟨(w + 1) % 4, Nat.mod_lt _ (by decide)⟩
        dsimp only at hsurv hp0 hp1
        rw [hr] at hp0 hp1
        have hmem := hsurv hp0.1 hp0.2 hp1.1 hp1.2
        rw [← hr] at hmem
        exact h1 v w (hn_eq ▸ hn100) (hn_eq ▸ hmem) (hn_eq ▸ hdig) (hn_eq ▸ hprod)
  · rcases v with _ | v
    · have hn_eq : n = 2 ^ (u + 1) * 7 ^ w := by dsimp [n]; ring
      have hnd3 : ¬ 3 ∣ n := hn_eq ▸ not_dvd_three_27 (u + 1) w
      have hdig := digits_not_three_five hprod hnd3 hnd5
      obtain ⟨hd0, hd1⟩ := last_two_from_mod hn100
      have hp0 := hdig _ hd0
      have hp1 := hdig _ hd1
      obtain ⟨a, ha⟩ := pow_two_succ_mod_200 u
      have hr : n % 200 =
          (2 ^ (a.val + 1) % 200 * (7 ^ (w % 4) % 200)) % 200 := by
        rw [hn_eq, Nat.mul_mod, ha, pow_seven_mod_200]
      have hsurv := even_27_surviving_mod_200 a ⟨w % 4, Nat.mod_lt w (by decide)⟩
      dsimp only at hsurv hp0 hp1
      rw [hr] at hp0 hp1
      have hmem := hsurv hp0.1 hp0.2 hp1.1 hp1.2
      rw [← hr] at hmem
      exact h2 u w (hn_eq ▸ hn100) (hn_eq ▸ hmem) (hn_eq ▸ hdig) (hn_eq ▸ hprod)
    · have hdig := digits_ne_zero_five hprod hnd5
      have hdig7 : w = 0 → ∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d ≠ 7 := by
        intro hw
        have hn23 : n = 2 ^ (u + 1) * 3 ^ (v + 1) := by dsimp [n]; rw [hw]; ring
        exact digits_ne_seven hprod (hn23 ▸ not_dvd_seven_23 (u + 1) (v + 1))
      exact h3 u v w hn100 h5mod hdig hdig7 hprod

end OMA.R_oeis_a307792_R1_H1_R1_H4_R1
