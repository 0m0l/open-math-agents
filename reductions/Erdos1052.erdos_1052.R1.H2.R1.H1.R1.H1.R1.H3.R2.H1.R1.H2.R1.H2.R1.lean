import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R1.H2.R1 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R1.H2
-- Credit: @rterzini

/-!
# Cofactor Squarefreeness, Least-Prime Descent, and Multi-Step `W 5` Chain Exclusions

Reduces `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1.H2` by proving:
1. The composite cofactor `c` in `3 ^ e + 1 = 10 * c` is odd, coprime to `3` and `5`, and
   `Squarefree c` (any `p ^ 2 ∣ c` with `p > 5` would force `2 ≤ W p c`, contradicting the cap).
2. Factoring `c = p * r` at its least prime divisor `p = c.minFac` gives `7 ≤ p < r`, `¬ p ∣ r`,
   `Squarefree r`, exact transfer of the `W 2`, `W 3`, `W 5` and large-prime weight invariants
   across `p ↦ p + 1`, and splits cleanly into semiprime `c = p * r` (`r.Prime`, descending both
   `p` and `r`) versus `¬ r.Prime` (`c` has at least three distinct prime factors `≥ 7`).
3. Multi-step `W 5 = 0` chain exclusions eliminate 4 new `e` residues (`326, 398, 554, 614`) and
   12 new `a` residues (`44, 78, 89, 102, 113, 130, 173, 174, 189, 194, 209, 254`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1

private def powModFuel (a n m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if n = 0 then 1 % m
    else
      let h := powModFuel a (n / 2) m fuel
      let sq := (h * h) % m
      if n % 2 = 0 then sq else (sq * (a % m)) % m

private lemma powModFuel_eq (a m : ℕ) :
    ∀ fuel n : ℕ, n < 2 ^ fuel → powModFuel a n m fuel = a ^ n % m
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [powModFuel]
  | fuel + 1, n, hn => by
    unfold powModFuel
    split_ifs with h0 hev
    · subst h0; simp
    · have hhalf : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn
        omega
      have ih := powModFuel_eq a m fuel (n / 2) hhalf
      have hne : n = n / 2 + n / 2 := by omega
      dsimp only
      conv_rhs => rw [hne, pow_add]
      rw [ih, ← Nat.mul_mod]
    · have hhalf : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn
        omega
      have ih := powModFuel_eq a m fuel (n / 2) hhalf
      have hne : n = n / 2 + n / 2 + 1 := by omega
      dsimp only
      conv_rhs => rw [hne, pow_succ, pow_add]
      rw [ih, Nat.mul_mod (a ^ (n / 2) * a ^ (n / 2)) a m,
        Nat.mul_mod (a ^ (n / 2)) (a ^ (n / 2)) m]

private lemma dvd_pow_add_one_of_powMod {a d q fuel : ℕ}
    (hq : 1 < q) (hd : d < 2 ^ fuel) (hpm : powModFuel a d q fuel = q - 1) :
    q ∣ a ^ d + 1 := by
  have hmod : a ^ d % q = q - 1 := by
    rw [← powModFuel_eq a q fuel d hd]
    exact hpm
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hmod]
  have h1 : 1 % q = 1 := Nat.mod_eq_of_lt hq
  rw [h1, show q - 1 + 1 = q by omega, Nat.mod_self]

private lemma pm_e_326 : powModFuel 3 326 653 10 = 652 := by decide
private lemma pm_e_398 : powModFuel 3 398 797 10 = 796 := by decide
private lemma pm_e_554 : powModFuel 3 554 1109 11 = 1108 := by decide
private lemma pm_e_614 : powModFuel 3 614 1229 11 = 1228 := by decide

private lemma pm_a_44 : powModFuel 2 44 353 8 = 352 := by decide
private lemma pm_a_78 : powModFuel 2 78 313 8 = 312 := by decide
private lemma pm_a_89 : powModFuel 2 89 179 8 = 178 := by decide
private lemma pm_a_102 : powModFuel 2 102 409 8 = 408 := by decide
private lemma pm_a_113 : powModFuel 2 113 227 8 = 226 := by decide
private lemma pm_a_130 : powModFuel 2 130 521 9 = 520 := by decide
private lemma pm_a_173 : powModFuel 2 173 347 9 = 346 := by decide
private lemma pm_a_174 : powModFuel 2 174 349 9 = 348 := by decide
private lemma pm_a_189 : powModFuel 2 189 379 9 = 378 := by decide
private lemma pm_a_194 : powModFuel 2 194 389 9 = 388 := by decide
private lemma pm_a_209 : powModFuel 2 209 419 9 = 418 := by decide
private lemma pm_a_254 : powModFuel 2 254 509 9 = 508 := by decide

private lemma W5_ge_one_of_step {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : q ∣ p + 1) (hq : 1 ≤ W 5 q) :
    1 ≤ W 5 p := by
  have hstep := Erdos1052R2H1R1Helpers.W_step_dvd (b := 5) (p := p) (q := q) mult shift hp hp5 hd
  omega

private lemma not_dvd_of_W5_pos {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    {x q : ℕ} (hx : x ≠ 0) (hw0 : W 5 x = 0) (hq : 1 ≤ W 5 q) : ¬ q ∣ x := by
  intro hd
  have hle := Erdos1052R2H1R1Helpers.weight_mono_dvd (b := 5) mult hx hd
  omega

private lemma excl_e_of_W5 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    {e c d q fuel : ℕ} (hc_eq : 3 ^ e + 1 = 10 * c) (hc5 : 5 < c) (hw5c : W 5 c = 0)
    (hqP : q.Prime) (hq10 : 10 < q) (hw5q : 1 ≤ W 5 q)
    (hdf : d < 2 ^ fuel) (hpm : powModFuel 3 d q fuel = q - 1) :
    e % (2 * d) ≠ d := by
  intro hmod
  have h1 : q ∣ 3 ^ d + 1 := dvd_pow_add_one_of_powMod (by omega) hdf hpm
  have h2 : 3 ^ d + 1 ∣ 3 ^ e + 1 :=
    Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (x := 3) (d := d) (by decide) hmod
  have h3 : q ∣ 10 * c := hc_eq ▸ h1.trans h2
  rcases hqP.dvd_mul.mp h3 with hq_ten | hqc
  · have hle := Nat.le_of_dvd (by decide : 0 < 10) hq_ten
    omega
  · exact not_dvd_of_W5_pos mult (by omega) hw5c hw5q hqc

private lemma excl_a_of_W5 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    {a d q fuel : ℕ} (hw5a : W 5 (2 ^ a + 1) = 0)
    (hq1 : 1 < q) (hw5q : 1 ≤ W 5 q)
    (hdf : d < 2 ^ fuel) (hpm : powModFuel 2 d q fuel = q - 1) :
    a % (2 * d) ≠ d := by
  intro hmod
  have h1 : q ∣ 2 ^ d + 1 := dvd_pow_add_one_of_powMod hq1 hdf hpm
  have h2 : 2 ^ d + 1 ∣ 2 ^ a + 1 :=
    Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (x := 2) (d := d) (by decide) hmod
  exact not_dvd_of_W5_pos mult (by positivity) hw5a hw5q (h1.trans h2)

private lemma new_e_exclusions {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e c : ℕ} (hc_eq : 3 ^ e + 1 = 10 * c) (hc5 : 5 < c) (hw5c : W 5 c = 0) :
    ∀ d ∈ ({326, 398, 554, 614} : Finset ℕ), e % (2 * d) ≠ d := by
  have hw5 : 1 ≤ W 5 5 :=
    Erdos1052R2H1R1Helpers.W_prime_ge_one (W := W) (p := 5) shift (by decide) (by decide)
  have hw19 : 1 ≤ W 5 19 :=
    W5_ge_one_of_step mult shift (by decide) (by decide) (by decide : 5 ∣ 20) hw5
  have hw109 : 1 ≤ W 5 109 :=
    W5_ge_one_of_step mult shift (by decide) (by decide) (by decide : 5 ∣ 110) hw5
  have hw653 : 1 ≤ W 5 653 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 109 ∣ 654) hw109
  have hw797 : 1 ≤ W 5 797 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 19 ∣ 798) hw19
  have hw1109 : 1 ≤ W 5 1109 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 1110) hw5
  have hw1229 : 1 ≤ W 5 1229 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 1230) hw5
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact excl_e_of_W5 mult hc_eq hc5 hw5c (by norm_num) (by decide) hw653
      (by decide) pm_e_326
  · exact excl_e_of_W5 mult hc_eq hc5 hw5c (by norm_num) (by decide) hw797
      (by decide) pm_e_398
  · exact excl_e_of_W5 mult hc_eq hc5 hw5c (by norm_num) (by decide) hw1109
      (by decide) pm_e_554
  · exact excl_e_of_W5 mult hc_eq hc5 hw5c (by norm_num) (by decide) hw1229
      (by decide) pm_e_614

private lemma new_a_exclusions {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (hw5a : W 5 (2 ^ a + 1) = 0) :
    ∀ d ∈ ({44, 78, 89, 102, 113, 130, 173, 174, 189, 194, 209, 254} : Finset ℕ),
      a % (2 * d) ≠ d := by
  have hw5 : 1 ≤ W 5 5 :=
    Erdos1052R2H1R1Helpers.W_prime_ge_one (W := W) (p := 5) shift (by decide) (by decide)
  have hw19 : 1 ≤ W 5 19 :=
    W5_ge_one_of_step mult shift (by decide) (by decide) (by decide : 5 ∣ 20) hw5
  have hw29 : 1 ≤ W 5 29 :=
    W5_ge_one_of_step mult shift (by decide) (by decide) (by decide : 5 ∣ 30) hw5
  have hw59 : 1 ≤ W 5 59 :=
    W5_ge_one_of_step mult shift (by decide) (by decide) (by decide : 5 ∣ 60) hw5
  have hw79 : 1 ≤ W 5 79 :=
    W5_ge_one_of_step mult shift (by decide) (by decide) (by decide : 5 ∣ 80) hw5
  have hw157 : 1 ≤ W 5 157 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 79 ∣ 158) hw79
  have hw313 : 1 ≤ W 5 313 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 157 ∣ 314) hw157
  have hw353 : 1 ≤ W 5 353 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 59 ∣ 354) hw59
  have hw179 : 1 ≤ W 5 179 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 180) hw5
  have hw409 : 1 ≤ W 5 409 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 410) hw5
  have hw227 : 1 ≤ W 5 227 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 19 ∣ 228) hw19
  have hw521 : 1 ≤ W 5 521 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 29 ∣ 522) hw29
  have hw347 : 1 ≤ W 5 347 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 29 ∣ 348) hw29
  have hw349 : 1 ≤ W 5 349 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 350) hw5
  have hw379 : 1 ≤ W 5 379 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 380) hw5
  have hw389 : 1 ≤ W 5 389 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 390) hw5
  have hw419 : 1 ≤ W 5 419 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 420) hw5
  have hw509 : 1 ≤ W 5 509 :=
    W5_ge_one_of_step mult shift (by norm_num) (by decide) (by decide : 5 ∣ 510) hw5
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excl_a_of_W5 mult hw5a (by decide) hw353 (by decide) pm_a_44
  · exact excl_a_of_W5 mult hw5a (by decide) hw313 (by decide) pm_a_78
  · exact excl_a_of_W5 mult hw5a (by decide) hw179 (by decide) pm_a_89
  · exact excl_a_of_W5 mult hw5a (by decide) hw409 (by decide) pm_a_102
  · exact excl_a_of_W5 mult hw5a (by decide) hw227 (by decide) pm_a_113
  · exact excl_a_of_W5 mult hw5a (by decide) hw521 (by decide) pm_a_130
  · exact excl_a_of_W5 mult hw5a (by decide) hw347 (by decide) pm_a_173
  · exact excl_a_of_W5 mult hw5a (by decide) hw349 (by decide) pm_a_174
  · exact excl_a_of_W5 mult hw5a (by decide) hw379 (by decide) pm_a_189
  · exact excl_a_of_W5 mult hw5a (by decide) hw389 (by decide) pm_a_194
  · exact excl_a_of_W5 mult hw5a (by decide) hw419 (by decide) pm_a_209
  · exact excl_a_of_W5 mult hw5a (by decide) hw509 (by decide) pm_a_254

private lemma cofactor_squarefree {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e a c : ℕ} (he : 200 < e) (he4 : e % 4 = 2)
    (hc_eq : 3 ^ e + 1 = 10 * c) (hc5 : 5 < c) (hw5c : W 5 c = 0)
    (hcap : ∀ p : ℕ, p.Prime → 5 < p → W p (2 ^ a + 1) + W p c ≤ 1) :
    c % 2 = 1 ∧ ¬ 3 ∣ c ∧ ¬ 5 ∣ c ∧ Squarefree c := by
  have hc_odd : c % 2 = 1 := by
    have he_eq : e = 4 * (e / 4) + 2 := by omega
    have hpow4 : ∀ k : ℕ, 3 ^ (4 * k) % 8 = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
        rfl
    have h3e : 3 ^ e % 8 = 1 := by
      rw [he_eq, pow_add, Nat.mul_mod, hpow4 (e / 4)]
      rfl
    have h10c : (10 * c) % 8 = 2 := by
      rw [← hc_eq, Nat.add_mod, h3e]
    omega
  have hnot3 : ¬ 3 ∣ c := by
    intro h3c
    have h3_10c : 3 ∣ 10 * c := dvd_mul_of_dvd_right h3c 10
    rw [← hc_eq] at h3_10c
    have h3_pow : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
    have h3_1 : 3 ∣ 1 := (Nat.dvd_add_right h3_pow).mp h3_10c
    have hle := Nat.le_of_dvd (by decide) h3_1
    omega
  have hnot5 : ¬ 5 ∣ c := by
    have hw5 : 1 ≤ W 5 5 :=
      Erdos1052R2H1R1Helpers.W_prime_ge_one (W := W) (p := 5) shift (by decide) (by decide)
    exact not_dvd_of_W5_pos mult (by omega) hw5c hw5
  have hsq : Squarefree c := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp_dvd : p ∣ c := (dvd_mul_right p p).trans hpp
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hp3 : p ≠ 3 := by rintro rfl; exact hnot3 hp_dvd
    have hp5 : p ≠ 5 := by rintro rfl; exact hnot5 hp_dvd
    have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have hp2le := hp.two_le
    have hp_gt5 : 5 < p := by omega
    have hwp : 1 ≤ W p p :=
      Erdos1052R2H1R1Helpers.W_prime_ge_one (W := W) (p := p) shift hp hp_gt5.le
    have hwpp : 2 ≤ W p (p * p) := by
      rw [mult p p p hp.ne_zero hp.ne_zero]
      omega
    have hle := Erdos1052R2H1R1Helpers.weight_mono_dvd (b := p) mult (by omega : c ≠ 0) hpp
    have hcap_p := hcap p hp hp_gt5
    omega
  exact ⟨hc_odd, hnot3, hnot5, hsq⟩

/-- Semiprime cofactor case `3 ^ e + 1 = 10 * (p * r)` with distinct primes `7 ≤ p < r`, both
descended to `p + 1` and `r + 1`, plus 16 new multi-step `W 5` residue exclusions. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a p r : ℕ, 200 < e → e % 4 = 2 →
    a % 4 ≠ 2 → a % 18 ≠ 9 → a % 22 ≠ 11 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ), a % (2 * d) ≠ d) →
    e % 508 ≠ 254 →
    (∀ d ∈ ({326, 398, 554, 614} : Finset ℕ), e % (2 * d) ≠ d) →
    (∀ d ∈ ({44, 78, 89, 102, 113, 130, 173, 174, 189, 194, 209, 254} : Finset ℕ),
      a % (2 * d) ≠ d) →
    3 ^ e + 1 = 10 * (p * r) → p.Prime → r.Prime → 7 ≤ p → p < r →
    W 2 (2 ^ a + 1) + W 2 (p + 1) + W 2 (r + 1) + 1 = a →
    W 3 (2 ^ a + 1) + W 3 (p + 1) + W 3 (r + 1) + 1 = e →
    W 5 (2 ^ a + 1) = 0 → W 5 (p + 1) = 0 → W 5 (r + 1) = 0 →
    (∀ q : ℕ, q.Prime → 5 < q →
      W q (2 ^ a + 1) + W q (p + 1) + W q (r + 1) +
        (if q = p then 1 else 0) + (if q = r then 1 else 0) ≤ 1) → e ≤ K

/-- Composite-cofactor remainder case `3 ^ e + 1 = 10 * (p * r)` where `p = c.minFac` (`7 ≤ p < r`),
`¬ r.Prime`, `Squarefree r`, `¬ p ∣ r`, `r` is coprime to `30`, and `p` is descended to `p + 1`. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a p r : ℕ, 200 < e → e % 4 = 2 →
    a % 4 ≠ 2 → a % 18 ≠ 9 → a % 22 ≠ 11 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ), a % (2 * d) ≠ d) →
    e % 508 ≠ 254 →
    (∀ d ∈ ({326, 398, 554, 614} : Finset ℕ), e % (2 * d) ≠ d) →
    (∀ d ∈ ({44, 78, 89, 102, 113, 130, 173, 174, 189, 194, 209, 254} : Finset ℕ),
      a % (2 * d) ≠ d) →
    3 ^ e + 1 = 10 * (p * r) → p.Prime → ¬ r.Prime → 7 ≤ p → p < r →
    r % 2 = 1 → ¬ 3 ∣ r → ¬ 5 ∣ r → ¬ p ∣ r → Squarefree r →
    W 2 (2 ^ a + 1) + W 2 (p + 1) + W 2 r + 1 = a →
    W 3 (2 ^ a + 1) + W 3 (p + 1) + W 3 r + 1 = e →
    W 5 (2 ^ a + 1) = 0 → W 5 (p + 1) = 0 → W 5 r = 0 →
    (∀ q : ℕ, q.Prime → 5 < q →
      W q (2 ^ a + 1) + W q (p + 1) + W q r + (if q = p then 1 else 0) ≤ 1) → e ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro hsemi hcomp W mult two three shift
  obtain ⟨K₁, hK₁⟩ := hsemi W mult two three shift
  obtain ⟨K₂, hK₂⟩ := hcomp W mult two three shift
  refine ⟨max K₁ K₂, ?_⟩
  intro e a c he he4 _ ha4 ha18 ha22 he3 he5 he7 he11 he13 sieveE sieveA
    hc_eq hc5 hc_notP _ ex254 w2 w3 w5a w5c hcap
  obtain ⟨hc_odd, hnot3, hnot5, hc_sq⟩ :=
    cofactor_squarefree mult shift he he4 hc_eq hc5 w5c hcap
  have hnewE := new_e_exclusions mult shift hc_eq hc5 w5c
  have hnewA := new_a_exclusions mult shift w5a
  let p := c.minFac
  let r := c / p
  have hpP : p.Prime := Nat.minFac_prime (by omega)
  have hpc : p ∣ c := Nat.minFac_dvd c
  have hpr : p * r = c := Nat.mul_div_cancel' hpc
  have hp2 : p ≠ 2 := by intro h; rw [h] at hpc; have := Nat.dvd_iff_mod_eq_zero.mp hpc; omega
  have hp3 : p ≠ 3 := by intro h; rw [h] at hpc; exact hnot3 hpc
  have hp5 : p ≠ 5 := by intro h; rw [h] at hpc; exact hnot5 hpc
  have hp4 : p ≠ 4 := by intro h; rw [h] at hpP; exact (by decide : ¬ Nat.Prime 4) hpP
  have hp6 : p ≠ 6 := by intro h; rw [h] at hpP; exact (by decide : ¬ Nat.Prime 6) hpP
  have hp2le := hpP.two_le
  have hp7 : 7 ≤ p := by omega
  have hp_sq : p ^ 2 ≤ c := Nat.minFac_sq_le_self (by omega) hc_notP
  have hpr_le : p ≤ r := by
    have : p * p ≤ p * r := by rw [← pow_two, hpr]; exact hp_sq
    exact Nat.le_of_mul_le_mul_left this hpP.pos
  have hnot_pr : ¬ p ∣ r := by
    intro hdiv
    have hpp : p * p ∣ c := by rw [← hpr]; exact Nat.mul_dvd_mul_left p hdiv
    exact (Nat.squarefree_iff_prime_squarefree.mp hc_sq) p hpP hpp
  have hpr_lt : p < r := by
    by_contra! hge
    have heq : p = r := by omega
    exact hnot_pr (by rw [← heq])
  have hrc : r ∣ c := ⟨p, by rw [mul_comm, hpr]⟩
  have hr_odd : r % 2 = 1 := by
    by_contra h
    have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    have h2c : 2 ∣ c := h2r.trans hrc
    omega
  have hr_not3 : ¬ 3 ∣ r := fun h => hnot3 (h.trans hrc)
  have hr_not5 : ¬ 5 ∣ r := fun h => hnot5 (h.trans hrc)
  have hr_sq : Squarefree r := hc_sq.squarefree_of_dvd hrc
  have hc_pr : 3 ^ e + 1 = 10 * (p * r) := by rw [hpr, hc_eq]
  have hw_split (b : ℕ) : W b c = W b (p + 1) + (if b = p then 1 else 0) + W b r := by
    rw [← hpr, mult b p r hpP.ne_zero (by omega), shift b p hpP (by omega)]
  have hw2_c : W 2 c = W 2 (p + 1) + W 2 r := by
    simpa [show (2 : ℕ) ≠ p by omega] using hw_split 2
  have hw3_c : W 3 c = W 3 (p + 1) + W 3 r := by
    simpa [show (3 : ℕ) ≠ p by omega] using hw_split 3
  have hw5_c : W 5 c = W 5 (p + 1) + W 5 r := by
    simpa [show (5 : ℕ) ≠ p by omega] using hw_split 5
  have hw2' : W 2 (2 ^ a + 1) + W 2 (p + 1) + W 2 r + 1 = a := by omega
  have hw3' : W 3 (2 ^ a + 1) + W 3 (p + 1) + W 3 r + 1 = e := by omega
  have hw5p : W 5 (p + 1) = 0 := by omega
  have hw5r : W 5 r = 0 := by omega
  have hcap' : ∀ q : ℕ, q.Prime → 5 < q →
      W q (2 ^ a + 1) + W q (p + 1) + W q r + (if q = p then 1 else 0) ≤ 1 := by
    intro q hq hq5
    have hq_c := hcap q hq hq5
    rw [hw_split q] at hq_c
    omega
  by_cases hrP : r.Prime
  · have hr2 : W 2 r = W 2 (r + 1) := by
      simpa [show (2 : ℕ) ≠ r by omega] using shift 2 r hrP (by omega)
    have hr3 : W 3 r = W 3 (r + 1) := by
      simpa [show (3 : ℕ) ≠ r by omega] using shift 3 r hrP (by omega)
    have hr5 : W 5 r = W 5 (r + 1) := by
      simpa [show (5 : ℕ) ≠ r by omega] using shift 5 r hrP (by omega)
    have hcap_semi : ∀ q : ℕ, q.Prime → 5 < q →
        W q (2 ^ a + 1) + W q (p + 1) + W q (r + 1) +
          (if q = p then 1 else 0) + (if q = r then 1 else 0) ≤ 1 := by
      intro q hq hq5
      have hq' := hcap' q hq hq5
      rw [shift q r hrP (by omega)] at hq'
      omega
    exact (hK₁ e a p r he he4 ha4 ha18 ha22 he3 he5 he7 he11 he13 sieveE sieveA ex254 hnewE hnewA
      hc_pr hpP hrP hp7 hpr_lt (by omega) (by omega) w5a hw5p (by omega) hcap_semi).trans
      (le_max_left K₁ K₂)
  · exact (hK₂ e a p r he he4 ha4 ha18 ha22 he3 he5 he7 he11 he13 sieveE sieveA ex254 hnewE hnewA
      hc_pr hpP hrP hp7 hpr_lt hr_odd hr_not3 hr_not5 hnot_pr hr_sq
      hw2' hw3' w5a hw5p hw5r hcap').trans (le_max_right K₁ K₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1
