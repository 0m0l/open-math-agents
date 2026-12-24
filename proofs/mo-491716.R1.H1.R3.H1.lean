import OMAReductions.R_mo_491716_R1_H1_R3
import Mathlib

-- Credit: @bigdegenenergy
-- Step mo-491716.R1.H1.R3.H1: for each prime factor l of Q 29 (seven primes),
-- X^(Q 29 / l) is not 1 modulo X^29 - X - 1 over ZMod 29. The power is computed by
-- square-and-multiply on coefficient lists (kernel evaluation); each list operation is
-- proved correct modulo X^29 - X - 1, and a nonzero remainder of degree < 29 cannot be
-- divisible by a degree-29 polynomial.

namespace OMA.P_mo_491716_R1_H1_R3_H1

open Polynomial

instance fact29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- The Artin-Schreier modulus at p = 29. -/
noncomputable abbrev A : (ZMod 29)[X] := X ^ 29 - X - 1

/-- Coefficient list (lowest degree first) to polynomial. -/
noncomputable def toPL : List ℕ → (ZMod 29)[X]
  | [] => 0
  | a :: l => C (a : ZMod 29) + X * toPL l

def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) % 29 :: addL as bs

def smulL (c : ℕ) (l : List ℕ) : List ℕ := l.map (fun x => c * x % 29)

/-- Multiplication by X, reducing X^29 = X + 1 on full-length lists. -/
def mulX : List ℕ → List ℕ
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28] =>
      [c28, (c0 + c28) % 29, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27]
  | l => 0 :: l

def hornerL : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, b => addL (smulL x b) (mulX (hornerL xs b))

/-- Square-and-multiply with fuel. -/
def pwF : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => [1]
  | f + 1, a, e =>
      if e = 0 then [1]
      else if e % 2 = 1 then hornerL a (pwF f (hornerL a a) (e / 2))
      else pwF f (hornerL a a) (e / 2)

theorem toPL_addL : ∀ u v : List ℕ, toPL (addL u v) = toPL u + toPL v
  | [], l => by simp [addL, toPL]
  | a :: as, [] => by simp [addL, toPL]
  | a :: as, b :: bs => by
      simp only [addL, toPL, toPL_addL as bs, ZMod.natCast_mod, Nat.cast_add, map_add]
      ring

theorem toPL_smulL (c : ℕ) : ∀ l : List ℕ, toPL (smulL c l) = C (c : ZMod 29) * toPL l
  | [] => by simp [smulL, toPL]
  | a :: l => by
      have ih := toPL_smulL c l
      simp only [smulL, List.map_cons] at ih ⊢
      simp only [toPL, ih, ZMod.natCast_mod, Nat.cast_mul, map_mul]
      ring

theorem tr {x y z : (ZMod 29)[X]} (h1 : A ∣ x - y) (h2 : A ∣ y - z) : A ∣ x - z := by
  have h := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at h

theorem mulX_spec (l : List ℕ) : A ∣ X * toPL l - toPL (mulX l) := by
  unfold mulX
  split
  · rename_i c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28
    refine ⟨C (c28 : ZMod 29), ?_⟩
    simp only [toPL, ZMod.natCast_mod, Nat.cast_add, map_add, A]
    ring
  · simp [toPL]

theorem hornerL_spec : ∀ a b : List ℕ, A ∣ toPL (hornerL a b) - toPL a * toPL b
  | [], b => by simp [hornerL, toPL]
  | x :: xs, b => by
      have h1 := mulX_spec (hornerL xs b)
      have h2 := hornerL_spec xs b
      have e : toPL (hornerL (x :: xs) b) - toPL (x :: xs) * toPL b
          = -(X * toPL (hornerL xs b) - toPL (mulX (hornerL xs b)))
            + X * (toPL (hornerL xs b) - toPL xs * toPL b) := by
        simp only [hornerL, toPL, toPL_addL, toPL_smulL]
        ring
      rw [e]
      exact dvd_add ((dvd_neg).mpr h1) (dvd_mul_of_dvd_right h2 _)

theorem toPL_one : toPL [1] = 1 := by simp [toPL]

theorem pwF_spec : ∀ (f : ℕ) (a : List ℕ) (e : ℕ), e < 2 ^ f →
    A ∣ toPL (pwF f a e) - toPL a ^ e
  | 0, a, e, he => by
      have h0 : e = 0 := by simpa using he
      subst h0
      simp [pwF, toPL_one]
  | f + 1, a, e, he => by
      by_cases h0 : e = 0
      · subst h0
        simp [pwF, toPL_one]
      · have hk : e / 2 < 2 ^ f := by
          rw [pow_succ] at he
          omega
        have ih := pwF_spec f (hornerL a a) (e / 2) hk
        have hsq : A ∣ toPL (pwF f (hornerL a a) (e / 2)) - toPL a ^ (2 * (e / 2)) := by
          refine tr ih ?_
          rw [pow_mul, sq]
          exact (hornerL_spec a a).trans (sub_dvd_pow_sub_pow _ _ _)
        rw [pwF, if_neg h0]
        split_ifs with hodd
        · have hpow : toPL a ^ e = toPL a * toPL a ^ (2 * (e / 2)) := by
            rw [← pow_succ']
            congr 1
            omega
          rw [hpow]
          refine tr (hornerL_spec a _) ?_
          rw [← mul_sub]
          exact dvd_mul_of_dvd_right hsq _
        · have hpow : toPL a ^ e = toPL a ^ (2 * (e / 2)) := by
            congr 1
            omega
          rw [hpow]
          exact hsq

theorem coeff_toPL : ∀ (l : List ℕ) (i : ℕ), (toPL l).coeff i = ((l.getD i 0 : ℕ) : ZMod 29)
  | [], i => by simp [toPL]
  | a :: l, 0 => by simp [toPL]
  | a :: l, i + 1 => by
      simp [toPL, coeff_X_mul, coeff_toPL l i]

theorem natDegree_A : A.natDegree = 29 :=
  OMA.BellProjective.trinomial_degree (k := ZMod 29) (by norm_num)

/-- One Boolean test: short remainder with nonzero constant coefficient. -/
def okL (s : List ℕ) : Bool :=
  decide (s.length ≤ 29) && decide (((s.getD 0 0 : ℕ) : ZMod 29) ≠ 0)

theorem key (M : ℕ) (hM : M < 2 ^ 140)
    (hok : okL (addL (pwF 140 [0, 1] M) [28]) = true) :
    ¬ A ∣ X ^ M - 1 := by
  simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hlen, h0⟩ := hok
  intro hd
  have hX : toPL [0, 1] = X := by simp [toPL]
  have h1 : A ∣ toPL (pwF 140 [0, 1] M) - X ^ M := by
    have h := pwF_spec 140 [0, 1] M hM
    rwa [hX] at h
  have e16 : toPL [28] = -1 := by
    show C ((28 : ℕ) : ZMod 29) + X * 0 = -1
    rw [show ((28 : ℕ) : ZMod 29) = -1 from by decide]
    simp
  set s := addL (pwF 140 [0, 1] M) [28] with hs
  have h2 : A ∣ toPL s := by
    have e : toPL s = (toPL (pwF 140 [0, 1] M) - X ^ M) + (X ^ M - 1) := by
      rw [hs, toPL_addL, e16]
      ring
    rw [e]
    exact dvd_add h1 hd
  have hne : toPL s ≠ 0 := by
    intro hz
    have h := coeff_toPL s 0
    rw [hz, coeff_zero] at h
    exact h0 h.symm
  have hdeg : (toPL s).natDegree ≤ 28 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_toPL, List.getD_eq_default _ _ (by omega)]
    simp
  have := natDegree_le_of_dvd h2 hne
  rw [natDegree_A] at this
  omega

theorem pow_dvd_step {u t : ℕ} (hd : A ∣ X ^ u - 1) : A ∣ X ^ (t * u) - 1 := by
  refine hd.trans ?_
  have h := sub_dvd_pow_sub_pow (X ^ u : (ZMod 29)[X]) 1 t
  rwa [one_pow, ← pow_mul, mul_comm] at h



set_option maxRecDepth 100000 in
theorem ok_0 : okL (addL (pwF 140 [0, 1] 1554289438959570904698443229256063030559) [28]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p_0 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 100000 in
theorem ok_1 : okL (addL (pwF 140 [0, 1] 5470564749663824099338313579079384287) [28]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p_1 : Nat.Prime 16763 := by norm_num

set_option maxRecDepth 100000 in
theorem ok_2 : okL (addL (pwF 140 [0, 1] 1085898908200389387407881094223824069) [28]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p_2 : Nat.Prime 84449 := by norm_num

set_option maxRecDepth 100000 in
theorem ok_3 : okL (addL (pwF 140 [0, 1] 37760003861773657321636559403349253) [28]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p_3 : Nat.Prime 2428577 := by norm_num

set_option maxRecDepth 100000 in
theorem ok_4 : okL (addL (pwF 140 [0, 1] 6498483034150804915154992161059159) [28]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p_4 : Nat.Prime 14111459 := by norm_num

set_option maxRecDepth 100000 in
theorem ok_5 : okL (addL (pwF 140 [0, 1] 1572385921932658485948239418538297) [28]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p_5 : Nat.Prime 58320973 := by norm_num

set_option maxRecDepth 100000 in
theorem ok_6 : okL (addL (pwF 140 [0, 1] 166934778345011971101505095402287) [28]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p_6 : Nat.Prime 549334763 := by norm_num

set_option maxRecDepth 100000 in
theorem Q29 : OMA.S_mo_491716.Q 29 = 59 * 16763 * 84449 * 2428577 * 14111459 * 58320973 * 549334763 := by
  norm_num [OMA.S_mo_491716.Q]

end OMA.P_mo_491716_R1_H1_R3_H1

set_option maxRecDepth 100000 in
open Polynomial OMA.P_mo_491716_R1_H1_R3_H1 in
theorem OMA.solution : OMA.R_mo_491716_R1_H1_R3.H1 := by
  intro ℓ k u hℓ hQ hd
  have hQv := Q29
  have hv : 59 * 16763 * 84449 * 2428577 * 14111459 * 58320973 * 549334763 = ℓ * (ℓ ^ k * u) := by
    rw [← hQv, hQ, pow_succ]
    ring
  have g6 : ℓ ∣ 59 * 16763 * 84449 * 2428577 * 14111459 * 58320973 * 549334763 := ⟨_, hv⟩
  have hd' : A ∣ X ^ (ℓ ^ k * u) - 1 := pow_dvd_step hd
  rcases (Nat.Prime.dvd_mul hℓ).mp g6 with g5 | h6
  · rcases (Nat.Prime.dvd_mul hℓ).mp g5 with g4 | h5
    · rcases (Nat.Prime.dvd_mul hℓ).mp g4 with g3 | h4
      · rcases (Nat.Prime.dvd_mul hℓ).mp g3 with g2 | h3
        · rcases (Nat.Prime.dvd_mul hℓ).mp g2 with g1 | h2
          · rcases (Nat.Prime.dvd_mul hℓ).mp g1 with g0 | h1
            · have e : ℓ = 59 := (Nat.prime_dvd_prime_iff_eq hℓ p_0).mp g0
              subst e
              have hw : 59 ^ k * u = 1554289438959570904698443229256063030559 := by omega
              rw [hw] at hd'
              exact key 1554289438959570904698443229256063030559 (by norm_num) ok_0 hd'
            · have e : ℓ = 16763 := (Nat.prime_dvd_prime_iff_eq hℓ p_1).mp h1
              subst e
              have hw : 16763 ^ k * u = 5470564749663824099338313579079384287 := by omega
              rw [hw] at hd'
              exact key 5470564749663824099338313579079384287 (by norm_num) ok_1 hd'
          · have e : ℓ = 84449 := (Nat.prime_dvd_prime_iff_eq hℓ p_2).mp h2
            subst e
            have hw : 84449 ^ k * u = 1085898908200389387407881094223824069 := by omega
            rw [hw] at hd'
            exact key 1085898908200389387407881094223824069 (by norm_num) ok_2 hd'
        · have e : ℓ = 2428577 := (Nat.prime_dvd_prime_iff_eq hℓ p_3).mp h3
          subst e
          have hw : 2428577 ^ k * u = 37760003861773657321636559403349253 := by omega
          rw [hw] at hd'
          exact key 37760003861773657321636559403349253 (by norm_num) ok_3 hd'
      · have e : ℓ = 14111459 := (Nat.prime_dvd_prime_iff_eq hℓ p_4).mp h4
        subst e
        have hw : 14111459 ^ k * u = 6498483034150804915154992161059159 := by omega
        rw [hw] at hd'
        exact key 6498483034150804915154992161059159 (by norm_num) ok_4 hd'
    · have e : ℓ = 58320973 := (Nat.prime_dvd_prime_iff_eq hℓ p_5).mp h5
      subst e
      have hw : 58320973 ^ k * u = 1572385921932658485948239418538297 := by omega
      rw [hw] at hd'
      exact key 1572385921932658485948239418538297 (by norm_num) ok_5 hd'
  · have e : ℓ = 549334763 := (Nat.prime_dvd_prime_iff_eq hℓ p_6).mp h6
    subst e
    have hw : 549334763 ^ k * u = 166934778345011971101505095402287 := by omega
    rw [hw] at hd'
    exact key 166934778345011971101505095402287 (by norm_num) ok_6 hd'
