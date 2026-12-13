import OMAReductions.R_Erdos396_erdos_396_R42
import Mathlib

/-!
A short gap to the next multiple of a prime power forces carries at all scales in the shifted
digit run. The progression also makes the binomial factor of the falling factorial prime to
the selected prime, since the corresponding addition has no carries.
-/

namespace Erdos396R42

open Finset

private theorem carryBurst (p n a r : ℕ) (hp : p.Prime)
    (h : p ^ (a + r) ≤ n % p ^ (a + r) + p ^ a) :
    r ≤ n.centralBinom.factorization p := by
  let d := p ^ (a + r) - n % p ^ (a + r)
  have hrem := Nat.mod_lt n (pow_pos hp.pos (a + r))
  have hdpos : 0 < d := Nat.sub_pos_of_lt hrem
  have hdle : d ≤ p ^ a := by dsimp [d]; omega
  have hsum : n % p ^ (a + r) + d = p ^ (a + r) := by dsimp [d]; omega
  have hdvd : p ^ (a + r) ∣ n + d := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine ((Nat.mod_modEq n (p ^ (a + r))).symm.add_right d).trans ?_
    rw [hsum]
    exact (dvd_refl _).modEq_zero_nat
  let b := max (Nat.log p (n + n)) (a + r) + 1
  have hb : Nat.log p (n + n) < b := Nat.lt_succ_of_le (le_max_left _ _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  calc
    r = (Ioc a (a + r)).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      have ⟨haj, hjr⟩ := mem_Ioc.mp hj
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
      · exact Nat.lt_succ_of_le (hjr.trans (le_max_right _ _))
      · have hjdvd : p ^ j ∣ n + d := (pow_dvd_pow p hjr).trans hdvd
        have hrdvd : p ^ j ∣ n % p ^ j + d :=
          Nat.modEq_zero_iff_dvd.mp
            (((Nat.mod_modEq n (p ^ j)).add_right d).trans hjdvd.modEq_zero_nat)
        have hgap := Nat.le_of_dvd (hdpos.trans_le (Nat.le_add_left _ _)) hrdvd
        have hscale : p ^ a + p ^ a ≤ p ^ j := calc
          p ^ a + p ^ a = p ^ a * 2 := (Nat.mul_two _).symm
          _ ≤ p ^ a * p := Nat.mul_le_mul_left _ hp.two_le
          _ = p ^ (a + 1) := (pow_succ p a).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos haj
        omega

private theorem descFactorial_factorization_of_modEq {p n m a : ℕ} (hp : p.Prime)
    (hmn : m ≤ n) (hm : m < p ^ a) (hmod : n ≡ m [MOD p ^ a]) :
    (n.descFactorial m).factorization p = m.factorial.factorization p := by
  have hdvd : p ^ a ∣ n - m := hmod.symm.dvd'
  have hchoose : (n.choose m).factorization p = 0 := by
    rw [Nat.factorization_choose hp hmn (Nat.lt_succ_self _), card_eq_zero,
      filter_eq_empty_iff]
    intro j _
    let d := p ^ min a j
    have hdq : d ∣ p ^ j := pow_dvd_pow p (min_le_right _ _)
    have hdr : d ∣ (n - m) % p ^ j :=
      (Nat.dvd_mod_iff hdq).mpr ((pow_dvd_pow p (min_le_left _ _)).trans hdvd)
    have hjpos := pow_pos hp.pos j
    have hrem := Nat.mod_lt (n - m) hjpos
    -- The positive gap from the second remainder to the modulus is a multiple of d.
    have hgap : d ≤ p ^ j - (n - m) % p ^ j :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hrem) (Nat.dvd_sub hdq hdr)
    have hsmall : m % p ^ j < d := by
      have hmono : Monotone (fun i : ℕ => p ^ i) := fun _ _ hle => Nat.pow_le_pow_right hp.pos hle
      change m % p ^ j < p ^ min a j
      rw [hmono.map_min]
      exact lt_min ((Nat.mod_le _ _).trans_lt hm) (Nat.mod_lt _ hjpos)
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hmn).ne',
    Finsupp.coe_add, Pi.add_apply, hchoose, add_zero]

private theorem progression (p k n a : ℕ) (hp : p.Prime) (hkn : k < n)
    (ha : k + 1 < p ^ a)
    (h : n % p ^ (a + (k + 1).factorial.factorization p) =
      (p ^ (k + 1).factorial.factorization p - 1) * p ^ a + (k + 1)) :
    (n.descFactorial (k + 1)).factorization p = (k + 1).factorial.factorization p ∧
      (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p := by
  set v := (k + 1).factorial.factorization p
  have hmod : n ≡ k + 1 [MOD p ^ a] := by
    have hlow := (Nat.mod_modEq n (p ^ (a + v))).symm.of_dvd
      (pow_dvd_pow p (Nat.le_add_right a v))
    rw [h] at hlow
    refine hlow.trans ?_
    rw [mul_comm (p ^ v - 1) (p ^ a)]
    exact Nat.ModEq.modulus_mul_add
  have heq := descFactorial_factorization_of_modEq hp (Nat.succ_le_of_lt hkn) ha hmod
  refine ⟨heq, ?_⟩
  rw [heq]
  apply carryBurst p n a v hp
  rw [h, pow_add, mul_comm (p ^ a) (p ^ v)]
  have hpow : (p ^ v - 1) * p ^ a + p ^ a = p ^ v * p ^ a := calc
    (p ^ v - 1) * p ^ a + p ^ a = (p ^ v - 1 + 1) * p ^ a := by rw [add_mul, one_mul]
    _ = p ^ v * p ^ a := by rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
  omega

end Erdos396R42

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R42.H1 := by
  refine ⟨Erdos396R42.carryBurst, Erdos396R42.progression, ?_⟩
  intro k n hkn h
  have hn : n.descFactorial (k + 1) ≠ 0 :=
    (Nat.descFactorial_pos.mpr (Nat.succ_le_of_lt hkn)).ne'
  apply (Nat.factorization_le_iff_dvd hn (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ n.descFactorial (k + 1)
    · rcases h p hp hd with ⟨a, ha, hprog⟩ | hle
      · exact (Erdos396R42.progression p k n a hp hkn ha hprog).2
      · exact hle
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
