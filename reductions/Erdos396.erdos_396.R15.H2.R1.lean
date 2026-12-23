import OMAReductions.R_Erdos396_erdos_396_R15

namespace OMA.R_Erdos396_erdos_396_R15_H2_R1

open Finset OMA.R_Erdos396_erdos_396_R15

/-- Uniform lower bound for the sieve restricted to primes above the
r-th root of the progression length. The margin is independent of r. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B d : ℕ, k + 2 ≤ B ∧ 0 < d ∧
    ∀ r N : ℕ, 1 ≤ r → ∃ T : ℕ, N ≤ T ∧
      let M := (∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1))
      ∃ S ⊆ range T,
        (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / d < S.card ∧
        ∀ t ∈ S, ∀ p : ℕ, B < p → T < p ^ r →
          let n := M * (t + 1) - 1
          ¬ (p.Prime ∧ (∃ j ≤ k, p ∣ n - j) ∧
            ∀ a : ℕ, 1 ≤ a → n % p ^ a + n % p ^ a < p ^ a)

/-- Small primes give a negligible exceptional set as r grows.
Only residue tests with modulus at most T are needed for this estimate. -/
def H2 : Prop :=
  ∀ k B d : ℕ, k + 2 ≤ B → 0 < d → ∃ r N : ℕ, 1 ≤ r ∧
    ∀ T : ℕ, N ≤ T →
      let M := (∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1))
      ∃ E : Finset ℕ, E.card ≤ T / d ∧
        ∀ t < T, ∀ p : ℕ, p.Prime → B < p → p ^ r ≤ T →
          let n := M * (t + 1) - 1
          (∃ j ≤ k, p ∣ n - j) →
          (∀ a : ℕ, 1 ≤ a → p ^ a ≤ T → n % p ^ a + n % p ^ a < p ^ a) → t ∈ E

lemma obstruction {k B n p : ℕ} (hkB : k + 2 ≤ B) (hk : k < n) (hm : (∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)) ∣ n + 1)
    (hp : p.Prime) (hc : p ∣ n.choose (k + 1)) (hn : ¬ p ∣ catalan n) :
    B < p ∧ (p.Prime ∧ (∃ j ≤ k, p ∣ n - j) ∧
      ∀ a : ℕ, 1 ≤ a → n % p ^ a + n % p ^ a < p ^ a) := by
  have hf := hp.factorization_pos_of_dvd (Nat.choose_pos hk).ne' hc
  rw [Nat.factorization_choose hp hk (Nat.lt_succ_self _)] at hf
  obtain ⟨a, ha⟩ := card_pos.mp hf
  obtain ⟨ha, hcarry⟩ := mem_filter.mp ha
  have ha1 := (mem_Ico.mp ha).1
  let j := n % p ^ a
  change p ^ a ≤ (k + 1) % p ^ a + (n - (k + 1)) % p ^ a at hcarry
  have hlt := Nat.mod_lt (n - (k + 1)) (pow_pos hp.pos a)
  have hrem := Nat.mod_lt (k + 1) (pow_pos hp.pos a)
  have he : j = ((k + 1) % p ^ a + (n - (k + 1)) % p ^ a) % p ^ a := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hk]
  have hsub : (k + 1) % p ^ a + (n - (k + 1)) % p ^ a - p ^ a < p ^ a := by omega
  rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt hsub] at he
  have hjlt : j < (k + 1) % p ^ a := by rw [he]; omega
  have hj : j ≤ k := Nat.le_of_lt_succ (hjlt.trans_le (Nat.mod_le _ _))
  have hd : p ^ a ∣ n - j := by
    have he := Nat.mod_add_div n (p ^ a)
    change j + _ = n at he
    exact ⟨n / p ^ a, by omega⟩
  have hdiff : ∀ u : ℕ, u ∣ n - j → u ∣ n + 1 → u ∣ j + 1 := by
    intro u hu hv
    have eq : n + 1 - (n - j) = j + 1 := by omega
    exact eq ▸ (Nat.dvd_sub hv hu : u ∣ n + 1 - (n - j))
  have hpd := dvd_trans (dvd_pow_self p (by omega : a ≠ 0)) hd
  have hB : B < p := by
    by_contra! h
    have hpow : p ^ (k + 1) ∣ n + 1 :=
      dvd_trans (dvd_prod_of_mem (fun q : ℕ => q ^ (k + 1))
        (show p ∈ (Icc 1 B).filter Nat.Prime from
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, h⟩, hp⟩)) hm
    rcases le_total a (k + 1) with hle | hle
    · have hu := hdiff _ hd (dvd_trans (pow_dvd_pow p hle) hpow)
      exact (Nat.not_le_of_gt (show j + 1 < p ^ a from Nat.lt_of_le_of_lt hjlt hrem))
        (Nat.le_of_dvd (Nat.succ_pos j) hu)
    · have hu := hdiff _ (dvd_trans (pow_dvd_pow p hle) hd) hpow
      have := Nat.le_of_dvd (by omega : 0 < j + 1) hu
      have hlt : k + 1 < p ^ (k + 1) :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
      exact hlt.not_ge (this.trans (Nat.succ_le_succ hj))
  refine ⟨hB, hp, ⟨j, hj, hpd⟩, ?_⟩
  intro b hb
  by_contra! h
  have hbin : p ∣ n.centralBinom := by
    rw [Nat.centralBinom, two_mul]
    by_contra hnd
    have hz := Nat.factorization_eq_zero_of_not_dvd hnd
    rw [Nat.factorization_choose' hp (show Nat.log p (n + n) <
      Nat.log p (n + n) + b + 1 by omega)] at hz
    exact (card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_Ico.mpr ⟨hb, by omega⟩, h⟩⟩).ne' hz
  rw [← succ_mul_catalan_eq_centralBinom] at hbin
  have := Nat.le_of_dvd (by omega : 0 < j + 1) (hdiff p hpd ((hp.dvd_mul.mp hbin).resolve_right hn))
  -- The shift must be shorter than the prime.
  exact (Nat.not_le_of_gt (lt_of_le_of_lt hkB hB)) (this.trans ((Nat.succ_le_succ hj).trans (Nat.le_succ _)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R15.H2 := by
  intro hlarge hsmall k
  obtain ⟨B, d, hB, hd, hs⟩ := hlarge k
  obtain ⟨r, N, hr, he⟩ := hsmall k B d hB hd
  obtain ⟨T, hT, S, hS, hsize, hgood⟩ := hs r N hr
  obtain ⟨E, hE, hbad⟩ := he T hT
  refine ⟨B, hB, T, S \ E, (sdiff_subset).trans hS, ?_, ?_⟩
  · have hle := card_le_card_sdiff_add_card (s := S) (t := E)
    change (k + 1) * (T / B + Nat.sqrt ((∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)) * T) + 1) < (S \ E).card
    omega
  intro t ht
  obtain ⟨htS, htE⟩ := mem_sdiff.mp ht
  let M := (∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1))
  let n := M * (t + 1) - 1
  have hM : k + 2 ≤ M * (t + 1) :=
    (primorial_pow_ge_succ_succ hB).trans (Nat.le_mul_of_pos_right M (by omega))
  have hk : k < n := by unfold n; omega
  have hm : (∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)) ∣ n + 1 := ⟨t + 1, by change n + 1 = M * (t + 1); unfold n; omega⟩
  intro _ p hp hc
  by_contra hn
  obtain ⟨hBp, hmiss⟩ := obstruction hB hk hm hp hc hn
  rcases lt_or_ge T (p ^ r) with h | h
  · exact hgood t htS p hBp h hmiss
  · exact htE (hbad t (mem_range.mp (hS htS)) p hp hBp h hmiss.2.1
      (fun a ha _ => hmiss.2.2 a ha))

end OMA.R_Erdos396_erdos_396_R15_H2_R1
