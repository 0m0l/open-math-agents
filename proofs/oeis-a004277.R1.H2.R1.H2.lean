import OMAReductions.R_oeis_a004277_R1_H2_R1

-- Credit: @teamwong111
namespace OMA.A004277Partial

def goodResidue (h p : ℕ) : ℕ := if p ∣ h + 1 then 2 else 1

lemma goodResidue_spec {h p : ℕ} (hh : Even h) (hp : Nat.Prime p) :
    ¬ p ∣ goodResidue h p ∧ ¬ p ∣ goodResidue h p + h := by
  have hp1 := hp.one_lt
  by_cases h1 : p ∣ h + 1
  · simp only [goodResidue, if_pos h1]
    constructor
    · intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
      subst p
      obtain ⟨m, hm⟩ := hh
      omega
    · intro hd
      have hd' : p ∣ (h + 1) + 1 := by rwa [show (h + 1) + 1 = 2 + h by omega]
      have hbad : p ∣ 1 := (Nat.dvd_add_right h1).1 hd'
      simp_all
  · simp only [goodResidue, if_neg h1]
    exact ⟨by simpa using hp.ne_one, by simpa [Nat.add_comm] using h1⟩

/-- Simultaneously avoid all primes through the given bound at both endpoints. -/
lemma roughPair {h : ℕ} (hh : Even h) (B L : ℕ) :
    ∃ x : ℕ, L < x ∧ ∀ q ≤ B, Nat.Prime q → ¬ q ∣ x ∧ ¬ q ∣ x + h := by
  classical
  let S := (Finset.range (B + 1)).filter Nat.Prime
  have hs : ∀ q ∈ S, q ≠ 0 := fun _ hq => (Finset.mem_filter.1 hq).2.ne_zero
  have hc : Set.Pairwise (S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2).2 hne
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset (goodResidue h) id S hs hc
  let x := r + (L + 1) * B.factorial
  have hfact := Nat.factorial_pos B
  refine ⟨x, by dsimp [x]; nlinarith, ?_⟩
  intro q hqB hq
  have hqS : q ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq⟩
  have hd : q ∣ (L + 1) * B.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos hqB) _
  have hx : x ≡ goodResidue h q [MOD q] := by
    simpa [x] using (hr q hqS).add hd.modEq_zero_nat
  have hgood := goodResidue_spec hh hq
  exact ⟨fun hb => hgood.1 ((hx.dvd_iff (dvd_refl _)).1 hb),
    fun hb => hgood.2 (((hx.add_right h).dvd_iff (dvd_refl _)).1 hb)⟩

end OMA.A004277Partial

open OMA.A004277Partial

/-- For every even distance, the left endpoint may in addition be required to be
a genuine prime, still arbitrarily far out. -/
theorem OMA.solution : OMA.R_oeis_a004277_R1_H2_R1.H2 := by
  intro h hh B L
  classical
  obtain ⟨x, hx, hrough⟩ := roughPair hh (max h B) (L + 1)
  let I := Finset.Ioo 0 h
  let D := ∏ i ∈ I, (x + i)
  let M := B.factorial * D
  have hD : 0 < D := Finset.prod_pos fun i _ => by omega
  have hM : M ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.factorial_pos B) hD)
  have hcFact : x.Coprime B.factorial := by
    by_contra hn
    obtain ⟨q, hq, hqx, hqF⟩ := Nat.Prime.not_coprime_iff_dvd.1 hn
    exact (hrough q ((hq.dvd_factorial.1 hqF).trans (Nat.le_max_right ..)) hq).1 hqx
  have hcD : x.Coprime D := by
    apply Nat.coprime_prod_right_iff.2
    intro i hi
    obtain ⟨hi₀, hih⟩ := Finset.mem_Ioo.1 hi
    by_contra hn
    obtain ⟨q, hq, hqx, hqxi⟩ := Nat.Prime.not_coprime_iff_dvd.1 hn
    have hqi : q ∣ i := (Nat.dvd_add_right hqx).1 hqxi
    have hqB := (Nat.le_of_dvd hi₀ hqi).trans (hih.le.trans (Nat.le_max_left h B))
    exact (hrough q hqB hq).1 hqx
  obtain ⟨p, hxp, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq x hM (hcFact.mul_right hcD)
  refine ⟨p, by omega, hp, ?_, ?_⟩
  · intro i hi hih
    have hiI : i ∈ I := Finset.mem_Ioo.2 ⟨hi, hih⟩
    have hd : x + i ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => x+j) hiI) _
    have hdiv : x + i ∣ p + i := ((hmod.add_right i).dvd_iff hd).2 (dvd_refl _)
    exact Nat.not_prime_of_dvd_of_lt hdiv (by omega) (by omega)
  · intro q hqB hq hbad
    have hd : q ∣ M := dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos hqB) D
    have hbad' := ((hmod.add_right h).dvd_iff hd).1 hbad
    exact (hrough q (hqB.trans (Nat.le_max_right ..)) hq).2 hbad'
