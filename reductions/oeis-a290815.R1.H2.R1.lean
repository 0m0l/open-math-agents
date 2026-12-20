import OMAReductions.R_oeis_a290815_R1

/-! At the prime 3, every squared inverse of a totative contributes 1.
Clearing the whole sum simultaneously forces a totient divisibility condition. -/
namespace OMA.R_oeis_a290815_R1_H2_R1

open OMA.S_oeis_a290815 OMA.R_oeis_a290815_R1
open scoped BigOperators

private lemma coprime_three_not_dvd {n : ℕ} (h : Nat.Coprime n 3) :
    ¬ 3 ∣ n := by
  intro hd
  have hv := Nat.dvd_gcd hd (dvd_refl 3)
  rw [h.gcd_eq_one] at hv
  norm_num at hv

private lemma sum_mod_three {m : ℕ} (hm : 3 ≤ m) (h3 : 3 ∣ m)
    (hn : (3 : ℤ) ∣ (H 2 m).num) : 3 ∣ m.totient := by
  let T := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  let P := ∏ k ∈ T, k
  let S := ∑ k ∈ T, (P / k) ^ 2
  have hmul : (P : ℚ) ^ 2 * H 2 m = (S : ℚ) := by
    unfold H
    rw [Finset.mul_sum]
    change (∑ k ∈ T, (P : ℚ)^2 * (1 / (k : ℚ)^2)) = (S : ℚ)
    simp only [S, Nat.cast_sum, Nat.cast_pow]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkD : k ∣ P := Finset.dvd_prod_of_mem (fun x => x) hk
    have hk1 := (mem_T_lt_m hm hk).1
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_div hkD hk0]
    field_simp
  have hden : ((H 2 m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H 2 m).den_nz
  have hx : (S : ℚ) * ((H 2 m).den : ℚ) = (P : ℚ)^2 * ((H 2 m).num : ℚ) := by
    have hh : H 2 m * ((H 2 m).den : ℚ) = ((H 2 m).num : ℚ) := by
      conv_lhs => lhs; rw [← Rat.num_div_den (H 2 m)]
      field_simp [hden]
    rw [← hmul, mul_assoc, hh]
  have hxi : (S : ℤ) * ((H 2 m).den : ℤ) = (P : ℤ)^2 * (H 2 m).num := by
    exact_mod_cast hx
  have hnum0 : ((H 2 m).num : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  have hz := congrArg (fun v : ℤ => (v : ZMod 3)) hxi
  push_cast at hz
  rw [hnum0, mul_zero] at hz
  have hden0 : ((H 2 m).den : ZMod 3) ≠ 0 := by
    intro hd
    exact coprime_three_not_dvd ((den_H2_coprime m).coprime_dvd_right h3)
      ((ZMod.natCast_eq_zero_iff _ _).mp hd)
  have hsz : (S : ZMod 3) = 0 := (mul_eq_zero.mp hz).resolve_right hden0
  have hP : Nat.Coprime P 3 := (prod_T_coprime m).coprime_dvd_right h3
  have honeterm (k : ℕ) (hk : k ∈ T) : ((P / k : ℕ) : ZMod 3)^2 = 1 := by
    have hkD : k ∣ P := Finset.dvd_prod_of_mem (fun x => x) hk
    have hc : Nat.Coprime (P / k) 3 := hP.coprime_dvd_left (Nat.div_dvd_of_dvd hkD)
    have hne : P / k % 3 ≠ 0 := fun h =>
      coprime_three_not_dvd hc (Nat.dvd_of_mod_eq_zero h)
    rcases (show P / k % 3 = 1 ∨ P / k % 3 = 2 by omega) with hr | hr <;>
      rw [← ZMod.natCast_mod (P/k) 3, hr] <;> decide
  have hcast : (S : ZMod 3) = (T.card : ZMod 3) := by
    rw [show (S : ZMod 3) = ∑ k ∈ T, ((P/k : ℕ) : ZMod 3)^2 by
      simp only [S, Nat.cast_sum, Nat.cast_pow]]
    rw [Finset.sum_congr rfl (fun k hk => honeterm k hk), Finset.sum_const, nsmul_one]
  have hT : T = (Finset.range m).filter (fun k => m.Coprime k) := by
    ext k
    constructor
    · intro hk
      obtain ⟨_, hlt, hc⟩ := mem_T_lt_m hm hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hc.symm⟩
    · intro hk
      obtain ⟨hkm,hc⟩ := Finset.mem_filter.mp hk
      have hlt := Finset.mem_range.mp hkm
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hc
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc.symm⟩
  rw [hT, ← Nat.totient_eq_card_coprime] at hcast
  exact (ZMod.natCast_eq_zero_iff _ _).mp (hcast.symm.trans hsz)

private lemma totient_three_support {m : ℕ} (hm : m ≠ 0) (h : 3 ∣ m.totient) :
    9 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 1 := by
  have hp : Nat.Prime 3 := by decide
  rw [Nat.totient_eq_prod_factorization hm, Finsupp.prod, Nat.support_factorization] at h
  obtain ⟨q,hq,hqd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  obtain ⟨hqp,hqm,_⟩ := Nat.mem_primeFactors.mp hq
  rcases hp.dvd_mul.mp hqd with hpow | hm1
  · have hd := hp.dvd_of_dvd_pow hpow
    have heq : q = 3 := by
      rcases hqp.eq_one_or_self_of_dvd 3 hd with hz | hz
      · omega
      · omega
    subst q
    have hge : 2 ≤ m.factorization 3 := by
      by_contra! he
      have hz : m.factorization 3 - 1 = 0 := by omega
      simp [hz] at hpow
    exact Or.inl ((hp.pow_dvd_iff_le_factorization hm).mpr hge)
  · exact Or.inr ⟨q,hqp,hqm,by
      have hz := Nat.mod_eq_zero_of_dvd hm1
      have hq2 := hqp.two_le
      omega⟩

/-- The high-exponent branch away from the prime 3. -/
def H1 : Prop :=
  ∀ m e : ℕ, 3 ≤ m → ¬ 3 ∣ m → 5 ≤ e →
    (m : ℤ)^e ∣ (H 1 m).num → (m : ℤ)^(e-1) ∣ (H 2 m).num

/-- A remaining multiple of 3 must contain 9 or a prime 1 modulo 3. -/
def H2 : Prop :=
  ∀ m e : ℕ, 3 ≤ m → 3 ∣ m →
    (9 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 1) → 5 ≤ e →
    (m : ℤ)^e ∣ (H 1 m).num → (m : ℤ)^(e-1) ∣ (H 2 m).num

theorem main : H1 → H2 → OMA.R_oeis_a290815_R1.H2 := by
  intro h1 h2 m e hm he h
  by_cases h3 : 3 ∣ m
  · have hlow := solve_le_three (e := 3) hm (by decide) (by decide)
      (dvd_trans (pow_dvd_pow (m : ℤ) (show 3 ≤ e by omega)) h)
    have hm2 : (m : ℤ)^2 ∣ (H 2 m).num := hlow
    have h3z : (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h3
    have h3sq : (3 : ℤ) ∣ (m : ℤ)^2 := dvd_trans h3z (dvd_pow_self _ (by decide))
    have htot := sum_mod_three hm h3 (dvd_trans h3sq hm2)
    exact h2 m e hm h3 (totient_three_support (by omega) htot) he h
  · exact h1 m e hm h3 he h

end OMA.R_oeis_a290815_R1_H2_R1
