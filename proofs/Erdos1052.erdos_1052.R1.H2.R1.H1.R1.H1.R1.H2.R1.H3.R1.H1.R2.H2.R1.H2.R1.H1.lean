import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime

/-!
A collision on 5 rules out the residue class 409 modulo 818 at exponent 19.
The first successor chain comes from a factor of `2^409 + 1`.
The second starts with a factor of `3^19 + 1`.
-/

namespace OMA.Erdos1052Residue409

-- The Lucas checker is adapted from the reduction of the repeated-5 branch
-- by @7fff-zip, Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1.
theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem prime_101917 : Nat.Prime 101917 := L _ 5 [2, 2, 3, 3, 19, 149]
@[simp] theorem c5 : Nat.Prime 55624103 := L _ 5 [2, 17, 73, 73, 307]
@[simp] theorem c6 : Nat.Prime 1303947917 := L _ 2 [2, 2, 31, 137, 76757]
@[simp] theorem c4 : Nat.Prime 1481112700037870778417029 := L _ 2 [2, 2, 7, 729301, 55624103, 1303947917]
@[simp] theorem c3 : Nat.Prime 26660028600681674011506523 := L _ 2 [2, 3, 3, 1481112700037870778417029]
@[simp] theorem prime_4905445262525428018117200233 : Nat.Prime 4905445262525428018117200233 := L _ 3 [2, 2, 2, 23, 26660028600681674011506523]
@[simp] theorem c8 : Nat.Prime 29390981 := L _ 10 [2, 2, 5, 47, 31267]
@[simp] theorem c7 : Nat.Prime 477572942758053959 := L _ 11 [2, 52859, 153701, 29390981]
@[simp] theorem prime_176596029450915408652219208387 : Nat.Prime 176596029450915408652219208387 := L _ 5 [2, 409, 761, 594023, 477572942758053959]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)

private theorem impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrepeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 19)
    (hres : padicValNat 2 n % 818 = 409) : False := by
  have hn0 := hn.2.ne'
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have hpos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hrepeated p).mp ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3 (by decide) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨successor, binary, unique, _, _, _, repeated, _⟩ := facts hP hK balance

  have h409 : 176596029450915408652219208387 ∣ 1 + 2 ^ (padicValNat 2 n) :=
    (by decide +kernel : 176596029450915408652219208387 ∣ 1 + 2 ^ (409 : ℕ)).trans
      (one_add_pow_dvd_of_odd_mul hres)
  have hBinary := binary 176596029450915408652219208387 prime_176596029450915408652219208387 (by decide) (by decide) (by
    simpa only [add_comm] using h409)
  have hIntermediate := successor 4905445262525428018117200233 prime_4905445262525428018117200233 (by decide) (by decide)
    176596029450915408652219208387 hBinary (by decide +kernel)
  have h139 := successor 139 (by norm_num) (by decide) (by decide)
    4905445262525428018117200233 hIntermediate (by decide +kernel)

  have hTernary := repeated 101917 prime_101917 (by decide) (by decide) (by decide +kernel)
  have h389 := successor 389 (by norm_num) (by decide) (by decide) 101917 hTernary (by decide)
  exact (by decide : (139 : ℕ) ≠ 389)
    (unique 5 (by norm_num) (by decide) (by decide) 139 h139 389 h389 (by decide) (by decide))

end OMA.Erdos1052Residue409

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hrepeat he _ _ _ _ _ hres
  exact (OMA.Erdos1052Residue409.impossible hn hrepeat he hres).elim
