import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1
import Mathlib

/-!
Above the ratio `n+1`, the full powers of two and three in `n(n+1)`
must divide opposite factors. The starting value is smaller than the
product of those powers, so the two congruences determine it as the least
Chinese remainder representative. Conversely a representative gives the
two power divisibilities needed for a lower bound on the smooth part.

The zero input threshold follows from the existing powers-of-two family.
At each positive threshold, the cofinal antecedent splits according to
which adjacent factor is even, while the conclusion allows either orientation.
-/

namespace OMA.R_Erdos933_erdos_933_R1_H2_R1_H2_R1

open Erdos933

private theorem moduli_coprime (a b : ℕ) : Nat.Coprime (2^a) (3^b) :=
  ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b

private def firstRemainder (evenFirst : Bool) (a : ℕ) : ℕ :=
  if evenFirst then 0 else 2^a-1

private def secondRemainder (evenFirst : Bool) (b : ℕ) : ℕ :=
  if evenFirst then 3^b-1 else 0

private def representative (evenFirst : Bool) (a b : ℕ) : ℕ :=
  (Nat.chineseRemainder (moduli_coprime a b) (firstRemainder evenFirst a)
    (secondRemainder evenFirst b)).val

private theorem dvd_succ_iff_mod {d n : ℕ} (hd : 0 < d) :
    d ∣ n+1 ↔ n ≡ d-1 [MOD d] := by
  have h : (d-1)+1 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d)] using (dvd_refl d))
  constructor
  · intro hn
    exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hn).trans h.symm)
  · intro hn
    exact Nat.modEq_zero_iff_dvd.mp ((hn.add_right 1).trans h)

private theorem representative_eq {n a b : ℕ} (evenFirst : Bool)
    (hn : n < 2^a*3^b) (h2 : n ≡ firstRemainder evenFirst a [MOD 2^a])
    (h3 : n ≡ secondRemainder evenFirst b [MOD 3^b]) :
    n = representative evenFirst a b := by
  exact (Nat.chineseRemainder_modEq_unique (moduli_coprime a b) h2 h3).eq_of_lt_of_lt hn
    (Nat.chineseRemainder_lt_mul (moduli_coprime a b) _ _ (by positivity) (by positivity))

private theorem valuation_side {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    p ^ padicValNat p (n*(n+1)) ∣ n ∨ p ^ padicValNat p (n*(n+1)) ∣ n+1 := by
  have hn1 : n+1 ≠ 0 := by omega
  by_cases hd : p ∣ n
  · have hnot : ¬ p ∣ n+1 := by
      intro hs
      have h := Nat.dvd_sub hs hd
      have hp : p.Prime := Fact.out
      exact hp.not_dvd_one (by simpa using h)
    left
    rw [padicValNat.mul hn.ne' hn1, padicValNat.eq_zero_of_not_dvd hnot, add_zero]
    exact (padicValNat_dvd_iff_le hn.ne').mpr le_rfl
  · right
    rw [padicValNat.mul hn.ne' hn1, padicValNat.eq_zero_of_not_dvd hd, zero_add]
    exact (padicValNat_dvd_iff_le hn1).mpr le_rfl

private theorem exists_representative {n : ℕ} (hn : 0 < n)
    (hlarge : n+1 < 2^(k n)*3^(l n)) :
    ∃ s : Bool, 0 < k n ∧ 0 < l n ∧ n = representative s (k n) (l n) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : 2^(k n) ∣ n ∨ 2^(k n) ∣ n+1 := valuation_side (p := 2) hn
  have h3 : 3^(l n) ∣ n ∨ 3^(l n) ∣ n+1 := valuation_side (p := 3) hn
  have h2le : 2^(k n) ≤ n+1 := by
    rcases h2 with h | h
    · exact (Nat.le_of_dvd hn h).trans (by omega)
    · exact Nat.le_of_dvd (by omega) h
  have h3le : 3^(l n) ≤ n+1 := by
    rcases h3 with h | h
    · exact (Nat.le_of_dvd hn h).trans (by omega)
    · exact Nat.le_of_dvd (by omega) h
  have hk : 0 < k n := by
    by_contra! hz
    have hzero : k n = 0 := by omega
    rw [hzero, pow_zero, one_mul] at hlarge
    omega
  have hl : 0 < l n := by
    by_contra! hz
    have hzero : l n = 0 := by omega
    rw [hzero, pow_zero, mul_one] at hlarge
    omega
  have hcop := moduli_coprime (k n) (l n)
  have hsmall : n < 2^(k n)*3^(l n) := by omega
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · have h := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd h2 h3)
    omega
  · exact ⟨true, hk, hl, representative_eq true hsmall
      (Nat.modEq_zero_iff_dvd.mpr h2) ((dvd_succ_iff_mod (by positivity)).mp h3)⟩
  · exact ⟨false, hk, hl, representative_eq false hsmall
      ((dvd_succ_iff_mod (by positivity)).mp h2) (Nat.modEq_zero_iff_dvd.mpr h3)⟩
  · have h := Nat.le_of_dvd (by omega : 0 < n+1) (hcop.mul_dvd_of_dvd_of_dvd h2 h3)
    omega

private theorem representative_product_le (s : Bool) (a b : ℕ)
    (hn : 0 < representative s a b) :
    2^a*3^b ≤ 2^(k (representative s a b))*3^(l (representative s a b)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let n := representative s a b
  let r := Nat.chineseRemainder (moduli_coprime a b) (firstRemainder s a) (secondRemainder s b)
  have h2 : n ≡ firstRemainder s a [MOD 2^a] := r.property.1
  have h3 : n ≡ secondRemainder s b [MOD 3^b] := r.property.2
  have hn' : 0 < n := hn
  have hprod : n*(n+1) ≠ 0 := by positivity
  have hdiv : 2^a ∣ n*(n+1) ∧ 3^b ∣ n*(n+1) := by
    cases s
    · exact ⟨dvd_mul_of_dvd_right ((dvd_succ_iff_mod (by positivity)).mpr h2) _,
        dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp h3) _⟩
    · exact ⟨dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp h2) _,
        dvd_mul_of_dvd_right ((dvd_succ_iff_mod (by positivity)).mpr h3) _⟩
  have ha : a ≤ k n := (padicValNat_dvd_iff_le hprod).mp hdiv.1
  have hb : b ≤ l n := (padicValNat_dvd_iff_le hprod).mp hdiv.2
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)

-- Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/933.lean
private theorem zero_threshold (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2*n*(Nat.log 2 n+1) < 2^(k n)*3^(l n) := by
  let m := 3^(N+1)
  have hm : 3 ≤ m := by
    calc
      3 = (3:ℕ)^1 := (pow_one _).symm
      _ ≤ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hNm : N+1 < m := Nat.lt_pow_self (by decide : 1 < (3 : ℕ))
  have hm2 : m < 2^m := Nat.lt_pow_self (by decide : 1 < (2 : ℕ))
  have hk : k (2 ^ m) = m := by
    rw [k, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd
        ((Even.pow_of_ne_zero (by norm_num) (by positivity)).add_one).not_two_dvd_nat, add_zero]
  have hl : l (2 ^ m) = N + 2 := by
    rw [l, padicValNat.mul (by positivity) (by positivity),
      padicValNat_prime_prime_pow (p := 3) (q := 2) m (by norm_num), zero_add]
    rw [show 2 ^ m + 1 = 2 ^ m + 1 ^ m by simp,
      padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by norm_num)
        (by norm_num) (by norm_num) (by simpa [m] using (by norm_num : Odd 3).pow)]
    simp [m]
    lia
  have hscale : (3:ℕ)^(N+2) = 3*m := by
    change (3:ℕ)^(N+2) = 3*3^(N+1)
    rw [show N+2 = (N+1)+1 by omega, pow_succ (3:ℕ) (N+1)]
    ring
  have hstrict : 2*(m+1) < (3:ℕ)^(N+2) := by omega
  refine ⟨2^m, by omega, ?_⟩
  rw [hk, hl, Nat.log_pow (by decide : 1 < (2 : ℕ))]
  calc
    _ = (2^m)*(2*(m+1)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hstrict (by positivity)

private def cofinalResidues (evenFirst : Bool) (passed : ℕ → ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ N ≤ representative evenFirst a b ∧
    passed (representative evenFirst a b) (2^a*3^b)

private def cofinalEither (passed : ℕ → ℕ → Prop) : Prop :=
  cofinalResidues true passed ∨ cofinalResidues false passed

private theorem input_uses_residues {M : ℕ} (hm : 0 < M)
    (hin : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M*n*Nat.log 3 n < 2^(k n)*3^(l n)) :
    cofinalEither (fun n product ↦ M*n*Nat.log 3 n < product) := by
  have hex (N : ℕ) : ∃ (s : Bool) (a b : ℕ), 0 < a ∧ 0 < b ∧ N ≤ representative s a b ∧
      M*(representative s a b)*Nat.log 3 (representative s a b) < 2^a*3^b := by
    obtain ⟨n, hnN, hQ⟩ := hin (max N 9)
    have hn9 := (le_max_right N 9).trans hnN
    have hlog : 2 ≤ Nat.log 3 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn9)
    have hnM : n ≤ M*n := by simpa only [one_mul] using Nat.mul_le_mul_right n (by omega : 1 ≤ M)
    have hbound : n+1 ≤ M*n*Nat.log 3 n := calc
      n+1 ≤ n*2 := by omega
      _ ≤ _ := Nat.mul_le_mul hnM hlog
    obtain ⟨s, hk, hl, hr⟩ := exists_representative (by omega) (hbound.trans_lt hQ)
    refine ⟨s,k n,l n,hk,hl,?_,?_⟩
    · rw [← hr]
      exact (le_max_left N 9).trans hnN
    · rw [← hr]
      exact hQ
  by_cases he : cofinalResidues true (fun n product ↦ M*n*Nat.log 3 n < product)
  · exact Or.inl he
  · refine Or.inr ?_
    unfold cofinalResidues at he
    obtain ⟨B, hB⟩ := not_forall.mp he
    intro N
    obtain ⟨s, a, b, ha, hb, han, hq⟩ := hex (max B N)
    cases s
    · exact ⟨a,b,ha,hb,(le_max_right B N).trans han,hq⟩
    · exact False.elim (hB ⟨a,b,ha,hb,(le_max_left B N).trans han,hq⟩)

private theorem output_from_residues {M : ℕ}
    (h : cofinalEither (fun n product ↦ (M+2)*n*(Nat.log 2 n+1) < product)) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (M+2)*n*(Nat.log 2 n+1) < 2^(k n)*3^(l n) := by
  intro N
  have hex : ∃ s : Bool, cofinalResidues s (fun n product ↦ (M+2)*n*(Nat.log 2 n+1) < product) := by
    rcases h with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨s, hs⟩ := hex
  obtain ⟨a,b,_ha,_hb,hn,hQ⟩ := hs (max N 1)
  have hpos : 0 < representative s a b := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  exact ⟨representative s a b, (le_max_left N 1).trans hn,
    hQ.trans_le (representative_product_le s a b hpos)⟩

/-- In the cofinal antecedent, the power of two divides the lower integer. -/
def H1 : Prop :=
  ∀ M : ℕ, 0 < M →
    cofinalResidues true (fun n product ↦ M*n*Nat.log 3 n < product) →
    cofinalEither (fun n product ↦ (M+2)*n*(Nat.log 2 n+1) < product)

/-- In the cofinal antecedent, the power of two divides the upper integer. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M →
    cofinalResidues false (fun n product ↦ M*n*Nat.log 3 n < product) →
    cofinalEither (fun n product ↦ (M+2)*n*(Nat.log 2 n+1) < product)

theorem main : H1 → H2 → OMA.R_Erdos933_erdos_933_R1_H2_R1.H2 := by
  intro h1 h2 M hin
  by_cases hz : M = 0
  · subst M
    simpa only [zero_add] using zero_threshold
  · have hm : 0 < M := Nat.pos_of_ne_zero hz
    apply output_from_residues
    rcases input_uses_residues hm hin with he | ho
    · exact h1 M hm he
    · exact h2 M hm ho

end OMA.R_Erdos933_erdos_933_R1_H2_R1_H2_R1
