import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H1.R2 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R1.H1
-- Credit: @njridings
-- Establishes the complete cyclotomic, coprimality, and 30-adic structural invariants for the first
-- Poonen equation (13) branch (d = s^3, Phi_5(v + d, v) = t^3, 5 nmid s):
-- proves t odd (from s.Coprime v), t % 5 = 1 (from d^4 % 5 = 1), hence t % 10 = 1 and 11 <= t;
-- proves full pairwise coprimality (s.Coprime v, t.Coprime s, t.Coprime v); proves via orderOf in
-- (ZMod p)* that every prime p | t satisfies p % 5 = 1; and splits the 3-adic dichotomy on s:
--   H1: 3 | s (forcing v % 9 in {2, 7}, t^3 % 9 = 8, t % 30 = 11, and 11 <= t).
--   H2: not 3 | s (forcing v % 9 = 0 or 9 | v + s^3, t^3 % 9 = 1, t % 30 = 1, and 31 <= t).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H1_R2

private theorem zmod_eq_of_mod {m n r : ℕ} (h : n % m = r) :
    (n : ZMod m) = (r : ZMod m) := by
  rw [← ZMod.natCast_mod n m, h]

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem cube_mod_nine_eq_one {t : ℕ} (h : t ^ 3 % 9 = 1) : t % 3 = 1 := by
  have h9 : t % 9 = 0 ∨ t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 3 ∨ t % 9 = 4 ∨
      t % 9 = 5 ∨ t % 9 = 6 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
  rcases h9 with ht | ht | ht | ht | ht | ht | ht | ht | ht <;>
    (rw [Nat.pow_mod, ht] at h; omega)

private theorem cube_mod_nine_eq_eight {t : ℕ} (h : t ^ 3 % 9 = 8) : t % 3 = 2 := by
  have h9 : t % 9 = 0 ∨ t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 3 ∨ t % 9 = 4 ∨
      t % 9 = 5 ∨ t % 9 = 6 ∨ t % 9 = 7 ∨ t % 9 = 8 := by omega
  rcases h9 with ht | ht | ht | ht | ht | ht | ht | ht | ht <;>
    (rw [Nat.pow_mod, ht] at h; omega)

private theorem not_dvd3_cube_mod9 {s : ℕ} (hs : s % 3 ≠ 0) :
    s ^ 3 % 9 = 1 ∨ s ^ 3 % 9 = 8 := by
  have h9 : s % 9 = 1 ∨ s % 9 = 2 ∨ s % 9 = 4 ∨ s % 9 = 5 ∨ s % 9 = 7 ∨ s % 9 = 8 := by omega
  rcases h9 with h | h | h | h | h | h
  · left; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]
  · left; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]
  · left; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]

private theorem quartic_mod2_odd {v d : ℕ} (hnot : ¬ (v % 2 = 0 ∧ d % 2 = 0)) :
    (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3)) % 2 = 1 := by
  have hvd : (v % 2 = 1 ∧ d % 2 = 0) ∨ (v % 2 = 0 ∧ d % 2 = 1) ∨
      (v % 2 = 1 ∧ d % 2 = 1) := by omega
  have heval : ∀ rv rd : ℕ, v % 2 = rv → d % 2 = rd →
      (5 * ((rv : ℕ) : ZMod 2) ^ 4 + ((rd : ℕ) : ZMod 2) *
        (10 * ((rv : ℕ) : ZMod 2) ^ 3 + 10 * ((rv : ℕ) : ZMod 2) ^ 2 * ((rd : ℕ) : ZMod 2) +
         5 * ((rv : ℕ) : ZMod 2) * ((rd : ℕ) : ZMod 2) ^ 2 + ((rd : ℕ) : ZMod 2) ^ 3)) =
        (1 : ZMod 2) →
      (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3)) % 2 = 1 := by
    intro rv rd hv hd hres
    have hcast : ((5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d +
        5 * v * d ^ 2 + d ^ 3) : ℕ) : ZMod 2) = (1 : ZMod 2) := by
      calc ((5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d +
              5 * v * d ^ 2 + d ^ 3) : ℕ) : ZMod 2)
          = 5 * (v : ZMod 2) ^ 4 + (d : ZMod 2) *
            (10 * (v : ZMod 2) ^ 3 + 10 * (v : ZMod 2) ^ 2 * (d : ZMod 2) +
             5 * (v : ZMod 2) * (d : ZMod 2) ^ 2 + (d : ZMod 2) ^ 3) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = 5 * ((rv : ℕ) : ZMod 2) ^ 4 + ((rd : ℕ) : ZMod 2) *
            (10 * ((rv : ℕ) : ZMod 2) ^ 3 + 10 * ((rv : ℕ) : ZMod 2) ^ 2 * ((rd : ℕ) : ZMod 2) +
             5 * ((rv : ℕ) : ZMod 2) * ((rd : ℕ) : ZMod 2) ^ 2 + ((rd : ℕ) : ZMod 2) ^ 3) := by
            rw [zmod_eq_of_mod hv, zmod_eq_of_mod hd]
        _ = (1 : ZMod 2) := hres
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast] at hval
    exact hval
  rcases hvd with ⟨hv, hd⟩ | ⟨hv, hd⟩ | ⟨hv, hd⟩
  · exact heval 1 0 hv hd (by decide)
  · exact heval 0 1 hv hd (by decide)
  · exact heval 1 1 hv hd (by decide)

private theorem h1_poly_mod9_eval {v d rv rd : ℕ} (hv : v % 9 = rv) (hd : d % 9 = rd)
    (heval : (5 * ((rv : ℕ) : ZMod 9) ^ 4 + ((rd : ℕ) : ZMod 9) *
      (10 * ((rv : ℕ) : ZMod 9) ^ 3 + 10 * ((rv : ℕ) : ZMod 9) ^ 2 * ((rd : ℕ) : ZMod 9) +
       5 * ((rv : ℕ) : ZMod 9) * ((rd : ℕ) : ZMod 9) ^ 2 + ((rd : ℕ) : ZMod 9) ^ 3)) =
      (1 : ZMod 9)) :
    (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3)) % 9 = 1 := by
  have hcast : ((5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d +
      5 * v * d ^ 2 + d ^ 3) : ℕ) : ZMod 9) = (1 : ZMod 9) := by
    calc ((5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d +
            5 * v * d ^ 2 + d ^ 3) : ℕ) : ZMod 9)
        = 5 * (v : ZMod 9) ^ 4 + (d : ZMod 9) *
          (10 * (v : ZMod 9) ^ 3 + 10 * (v : ZMod 9) ^ 2 * (d : ZMod 9) +
           5 * (v : ZMod 9) * (d : ZMod 9) ^ 2 + (d : ZMod 9) ^ 3) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = 5 * ((rv : ℕ) : ZMod 9) ^ 4 + ((rd : ℕ) : ZMod 9) *
          (10 * ((rv : ℕ) : ZMod 9) ^ 3 + 10 * ((rv : ℕ) : ZMod 9) ^ 2 * ((rd : ℕ) : ZMod 9) +
           5 * ((rv : ℕ) : ZMod 9) * ((rd : ℕ) : ZMod 9) ^ 2 + ((rd : ℕ) : ZMod 9) ^ 3) := by
          rw [zmod_eq_of_mod hv, zmod_eq_of_mod hd]
      _ = (1 : ZMod 9) := heval
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast] at hval
  exact hval

private theorem h1_poly_mod9 {v d : ℕ} (hd : d % 9 = 1 ∨ d % 9 = 8)
    (hv : v % 9 = 0 ∨ (v + d) % 9 = 0) :
    (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3)) % 9 = 1 := by
  have hvd : (v % 9 = 0 ∧ d % 9 = 1) ∨ (v % 9 = 8 ∧ d % 9 = 1) ∨
      (v % 9 = 0 ∧ d % 9 = 8) ∨ (v % 9 = 1 ∧ d % 9 = 8) := by omega
  rcases hvd with ⟨hv9, hd9⟩ | ⟨hv9, hd9⟩ | ⟨hv9, hd9⟩ | ⟨hv9, hd9⟩
  · exact h1_poly_mod9_eval hv9 hd9 (by decide)
  · exact h1_poly_mod9_eval hv9 hd9 (by decide)
  · exact h1_poly_mod9_eval hv9 hd9 (by decide)
  · exact h1_poly_mod9_eval hv9 hd9 (by decide)

private theorem prime_dvd_t_mod5 {v d t p : ℕ} (hp : p.Prime) (hpt : p ∣ t)
    (hpd : ¬ p ∣ d) (hpv : ¬ p ∣ v)
    (heq : 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) = t ^ 3) :
    p % 5 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpowN : (v + d) ^ 5 = v ^ 5 + d * t ^ 3 := by
    calc (v + d) ^ 5 = v ^ 5 + d * (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d +
            5 * v * d ^ 2 + d ^ 3)) := by ring
      _ = v ^ 5 + d * t ^ 3 := by rw [heq]
  have htZ : (t : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff t p).mpr hpt
  have hpowZ : ((v + d : ℕ) : ZMod p) ^ 5 = (v : ZMod p) ^ 5 := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hpowN
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, htZ, zero_pow (by decide : 3 ≠ 0),
      mul_zero, add_zero] at hcast
    simpa only [Nat.cast_add] using hcast
  have hvZ : (v : ZMod p) ≠ 0 := fun h => hpv ((ZMod.natCast_eq_zero_iff v p).mp h)
  rcases equal_or_split Nat.prime_five hvZ hpowZ with hveq | h5p
  · exfalso
    have hdZ : (d : ZMod p) = 0 := by
      have h1 : (v : ZMod p) + (d : ZMod p) = (v : ZMod p) := by
        simpa only [Nat.cast_add] using hveq
      exact add_left_cancel (by simpa only [add_zero] using h1)
    exact hpd ((ZMod.natCast_eq_zero_iff d p).mp hdZ)
  · obtain ⟨k, hk⟩ := h5p
    have hp2 : 2 ≤ p := hp.two_le
    omega

def H1 : Prop :=
  ∀ {v s t : ℕ}, 0 < v → 0 < s → 11 ≤ t → 3 ∣ s →
    s.Coprime v → t.Coprime s → t.Coprime v → ¬ 5 ∣ s →
    (v % 9 = 2 ∨ v % 9 = 7) →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) →
    t % 30 = 11 →
    let d := s ^ 3
    5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) ≠ t ^ 3

def H2 : Prop :=
  ∀ {v s t : ℕ}, 0 < v → 0 < s → 31 ≤ t → ¬ 3 ∣ s →
    s.Coprime v → t.Coprime s → t.Coprime v → ¬ 5 ∣ s →
    (v % 9 = 0 ∨ (v + s ^ 3) % 9 = 0) →
    (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) →
    t % 30 = 1 →
    let d := s ^ 3
    5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) ≠ t ^ 3

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 v s t hv hs _ht hcop h5s hmod
  dsimp only
  intro heq
  set d : ℕ := s ^ 3
  have hsv : s.Coprime v := hcop.coprime_dvd_left (dvd_pow_self s (by decide : 3 ≠ 0))
  have ht_odd : t % 2 = 1 := by
    have hnot : ¬ (v % 2 = 0 ∧ d % 2 = 0) := by
      rintro ⟨hv2, hd2⟩
      have h2v : 2 ∣ v := Nat.dvd_of_mod_eq_zero hv2
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd2
      have h2g : 2 ∣ d.gcd v := Nat.dvd_gcd h2d h2v
      rw [hcop.gcd_eq_one] at h2g
      exact (by decide : ¬ 2 ∣ 1) h2g
    have ht3_2 : t ^ 3 % 2 = 1 := by
      rw [← heq]
      exact quartic_mod2_odd hnot
    by_contra hte
    have ht0 : t % 2 = 0 := by omega
    rw [Nat.pow_mod, ht0] at ht3_2
    omega
  have h5d : ¬ 5 ∣ d := fun h => h5s (Nat.prime_five.dvd_of_dvd_pow h)
  have ht_mod5 : t % 5 = 1 := by
    have hd5 : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by
      have : d % 5 ≠ 0 := fun h => h5d (Nat.dvd_of_mod_eq_zero h)
      omega
    have hd4 : d ^ 4 % 5 = 1 := by
      rcases hd5 with h | h | h | h <;> rw [Nat.pow_mod, h]
    have ht3_5 : t ^ 3 % 5 = 1 := by
      have hsplit : t ^ 3 = d ^ 4 +
          5 * (v ^ 4 + d * (2 * v ^ 3 + 2 * v ^ 2 * d + v * d ^ 2)) := by
        rw [← heq]
        ring
      omega
    have ht5 : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    rcases ht5 with h | h | h | h | h <;> (rw [Nat.pow_mod, h] at ht3_5; omega)
  have ht10 : t % 10 = 1 := by omega
  have ht11 : 11 ≤ t := by
    have hv4 : 1 ≤ v ^ 4 := pow_pos hv 4
    have hge5 : 5 ≤ t ^ 3 := by
      rw [← heq]
      omega
    have htne1 : t ≠ 1 := by
      rintro rfl
      omega
    omega
  have hts : t.Coprime s := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpt hps
    have hpne5 : p ≠ 5 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hpt
      omega
    have hpd : p ∣ d := dvd_pow hps (by decide : 3 ≠ 0)
    have hp5v4 : p ∣ 5 * v ^ 4 := by
      have hsum : p ∣ 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) := by
        rw [heq]
        exact dvd_pow hpt (by decide : 3 ≠ 0)
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd _)).mp hsum
    have hpv4 : p ∣ v ^ 4 :=
      (hp.dvd_mul.mp hp5v4).resolve_left
        (fun h => hpne5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h))
    have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv4
    have hpg : p ∣ s.gcd v := Nat.dvd_gcd hps hpv
    rw [hsv.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have htv : t.Coprime v := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpt hpv
    have hpd4 : p ∣ d ^ 4 := by
      have hhead : p ∣ 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2) := by
        have hfac : 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2) =
            v * (5 * v ^ 3 + 10 * d * v ^ 2 + 10 * d ^ 2 * v + 5 * d ^ 3) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_left hpv _
      have hsum : p ∣ (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2)) + d ^ 4 := by
        have hre : (5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2)) + d ^ 4 =
            t ^ 3 := by
          rw [← heq]
          ring
        rw [hre]
        exact dvd_pow hpt (by decide : 3 ≠ 0)
      exact (Nat.dvd_add_right hhead).mp hsum
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd4
    have hps : p ∣ s := hp.dvd_of_dvd_pow hpd
    have hpg : p ∣ s.gcd v := Nat.dvd_gcd hps hpv
    rw [hsv.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have hp5 : ∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1 := by
    intro p hp hpt
    have hpd : ¬ p ∣ d := by
      intro hpd'
      have hps : p ∣ s := hp.dvd_of_dvd_pow hpd'
      have hpg : p ∣ t.gcd s := Nat.dvd_gcd hpt hps
      rw [hts.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
    have hpv : ¬ p ∣ v := by
      intro hpv'
      have hpg : p ∣ t.gcd v := Nat.dvd_gcd hpt hpv'
      rw [htv.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
    exact prime_dvd_t_mod5 hp hpt hpd hpv heq
  by_cases hs0 : s % 3 = 0
  · rw [if_pos hs0] at hmod
    have h3s : 3 ∣ s := Nat.dvd_of_mod_eq_zero hs0
    obtain ⟨s1, hs1⟩ := h3s
    have ht3_9 : t ^ 3 % 9 = 8 := by
      have hsplit : t ^ 3 = 5 * v ^ 4 +
          9 * (3 * s1 ^ 3 * (10 * v ^ 3 + 10 * v ^ 2 * (27 * s1 ^ 3) +
            5 * v * (27 * s1 ^ 3) ^ 2 + (27 * s1 ^ 3) ^ 3)) := by
        have hd_eq : d = 27 * s1 ^ 3 := by dsimp only [d]; rw [hs1]; ring
        rw [← heq, hd_eq]
        ring
      have hv4 : 5 * v ^ 4 % 9 = 8 := by
        rcases hmod with hv2 | hv7
        · rw [Nat.mul_mod, Nat.pow_mod, hv2]
        · rw [Nat.mul_mod, Nat.pow_mod, hv7]
      omega
    have ht3 : t % 3 = 2 := cube_mod_nine_eq_eight ht3_9
    have ht30 : t % 30 = 11 := by omega
    exact h1 hv hs ht11 ⟨s1, hs1⟩ hsv hts htv h5s hmod hp5 ht30 heq
  · rw [if_neg hs0] at hmod
    have hnot3s : ¬ 3 ∣ s := fun h => hs0 (Nat.mod_eq_zero_of_dvd h)
    have hd_9 : d % 9 = 1 ∨ d % 9 = 8 := not_dvd3_cube_mod9 hs0
    have ht3_9 : t ^ 3 % 9 = 1 := by
      rw [← heq]
      exact h1_poly_mod9 hd_9 hmod
    have ht3 : t % 3 = 1 := cube_mod_nine_eq_one ht3_9
    have ht30 : t % 30 = 1 := by omega
    have ht31 : 31 ≤ t := by omega
    exact h2 hv hs ht31 hnot3s hsv hts htv h5s hmod hp5 ht30 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H1_R2
