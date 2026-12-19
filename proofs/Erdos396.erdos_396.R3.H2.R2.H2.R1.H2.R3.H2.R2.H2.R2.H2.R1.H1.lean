import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1

/-!
Petits premiers dans la reduction du probleme Erdős396.
Source: https://www.erdosproblems.com/396
Reduction exacte: @idyllize, PR138759. Formalisation: @bouchetcyril-commits.

La congruence n+1=0 modulo ((k+1)!)^2 fixe les valuations
du produit descendant. Les chiffres terminaux p-1 fournissent
ensuite assez de retenues. Seule la feuille H1 est demontree;
aucune existence globale de n ni resolution de la conjecture racine.
-/

namespace E396SmallPrimes

lemma carry_count_ge {p n e : ℕ} (hp : 2 ≤ p) (hd : p ^ e ∣ n + 1) :
    e ≤ ((Finset.Ico 1 (2 * n + 1)).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hsub : Finset.Icc 1 e ⊆ (Finset.Ico 1 (2 * n + 1)).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hje⟩ := Finset.mem_Icc.mp hj
    have hdj : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hje).trans hd
    have hjpow : j < p ^ j := Nat.lt_pow_self (by omega : 1 < p)
    have hpow : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.zero_lt_succ n) hdj
    have hq : 1 < p ^ j := by omega
    have hmod : (n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdj
    have hdiv : p ^ j ∣ n % p ^ j + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hq] using hmod
    have hlow : p ^ j ≤ n % p ^ j + 1 := Nat.le_of_dvd (Nat.zero_lt_succ _) hdiv
    have hrem : n % p ^ j < p ^ j := Nat.mod_lt n (by omega)
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_Ico.mpr ⟨hj1, by omega⟩
    · omega
  simpa using Finset.card_le_card hsub

end E396SmallPrimes

namespace E396SmallPrimes

open Finset

lemma factorization_eq_of_pow_dvd_sum {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : p ^ (b.factorization p + 1) ∣ a + b) :
    a.factorization p = b.factorization p := by
  have hlo : b.factorization p ≤ a.factorization p := by
    apply (hp.pow_dvd_iff_le_factorization ha).mp
    have hdb : p ^ b.factorization p ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb).mpr le_rfl
    exact (Nat.dvd_add_iff_left hdb).mpr
      ((pow_dvd_pow p (Nat.le_succ _)).trans hd)
  have hhi : a.factorization p < b.factorization p + 1 := by
    by_contra h
    have hda : p ^ (b.factorization p + 1) ∣ a :=
      (hp.pow_dvd_iff_le_factorization ha).mpr (by omega)
    exact Nat.pow_succ_factorization_not_dvd hb hp
      ((Nat.dvd_add_iff_right hda).mpr hd)
  omega

lemma desc_factorization_eq_factorial {p n m : ℕ} (hp : p.Prime)
    (hpm : p ≤ m) (hmn : m ≤ n) (hd : m.factorial ^ 2 ∣ n + 1) :
    (n.descFactorial m).factorization p = m.factorial.factorization p := by
  have hm0 := Nat.factorial_ne_zero m
  have hepos : 0 < m.factorial.factorization p :=
    hp.factorization_pos_of_dvd hm0 (Nat.dvd_factorial hp.pos hpm)
  have hpow : p ^ (2 * m.factorial.factorization p) ∣ n + 1 := by
    apply dvd_trans _ hd
    apply (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm0)).mpr
    simp [Nat.factorization_pow, Finsupp.smul_apply]
  have hterm (i : ℕ) (hi : i ∈ range m) :
      (n - i).factorization p = (i + 1).factorization p := by
    have him : i < m := mem_range.mp hi
    have hiv : (i + 1).factorization p ≤ m.factorial.factorization p :=
      ((Nat.factorization_le_iff_dvd (by omega) hm0).mpr
        (Nat.dvd_factorial (by omega) (by omega))) p
    apply factorization_eq_of_pow_dvd_sum hp (by omega) (by omega)
    have hle : (i + 1).factorization p + 1 ≤ 2 * m.factorial.factorization p := by omega
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    rw [hsum]
    exact (pow_dvd_pow p hle).trans hpow
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod_apply (fun i hi => by have := mem_range.mp hi; omega)]
  rw [Nat.factorial_eq_prod_range_add_one,
    Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i)]
  exact sum_congr rfl hterm

end E396SmallPrimes

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hd
  rw [E396SmallPrimes.desc_factorization_eq_factorial hp hpk (by omega) hd]
  apply E396SmallPrimes.carry_count_ge hp.two_le
  have hfac : p ^ (k + 1).factorial.factorization p ∣ (k + 1).factorial :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr le_rfl
  exact hfac.trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
