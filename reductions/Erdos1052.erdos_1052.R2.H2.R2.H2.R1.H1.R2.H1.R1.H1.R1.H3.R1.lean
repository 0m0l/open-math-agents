import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1

/-! Fixed small companions and two large simple children. -/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H1.R1.H3
-- Credit: @John-A-McMahon

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1_H3_R1

/-- Separate the variable binary component from the fixed odd core. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 0 < a →
    (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) =
      (2 ^ a + 1) * ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)

/-- A fixed small companion, chosen from the finite set of odd primes at most c. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ t ∈ (Finset.Icc 3 c).filter Nat.Prime, ∃ B : ℕ,
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := (2 ^ a + 1) * ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q →
      ∀ g ∈ S, g.Prime → c < g → g ∣ 1 + p → ¬ g ∣ 2 ^ a + 1 →
      g ≠ q → g ≠ p → g ≠ r → (∀ s ∈ S.erase p, ¬ g ∣ 1 + s) →
      (1 + p).factorization g = 1 →
      g < p → (t ∣ c ∨ t ∈ S) → 2 * t * g ∣ 1 + p → g ≤ B

/-- Two large simple children, both exceeding c, with strict descent and unique parent. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ,
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := (2 ^ a + 1) * ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q →
      ∀ g ∈ S, g.Prime → c < g → g ∣ 1 + p → ¬ g ∣ 2 ^ a + 1 →
      g ≠ q → g ≠ p → g ≠ r → (∀ s ∈ S.erase p, ¬ g ∣ 1 + s) →
      (1 + p).factorization g = 1 →
      ∀ t ∈ S, c < t → t ≠ g → g < p → t < p → t ≠ r →
      ¬ t ∣ 2 ^ a + 1 → (∀ s ∈ S.erase p, ¬ t ∣ 1 + s) →
      (1 + p).factorization t = 1 → 2 * t * g ∣ 1 + p → max g t ≤ B

lemma branch_descent {p g t : ℕ}
    (hp : p.Prime) (hg : g.Prime) (ht : t.Prime)
    (hp3 : 3 ≤ p) (hg3 : 3 ≤ g) (ht3 : 3 ≤ t) (hgt : g ≠ t)
    (hgp : g ∣ 1 + p) (htp : t ∣ 1 + p) :
    2 * t * g ∣ 1 + p ∧ g < p ∧ t < p := by
  have hcop : Nat.Coprime g t := hg.coprime_iff_not_dvd.mpr fun hd =>
    hgt ((Nat.prime_dvd_prime_iff_eq hg ht).mp hd)
  have hprod : g * t ∣ 1 + p := hcop.mul_dvd_of_dvd_of_dvd hgp htp
  have h2g : Nat.Coprime 2 g := Nat.coprime_two_left.mpr (hg.odd_of_ne_two (by omega))
  have h2t : Nat.Coprime 2 t := Nat.coprime_two_left.mpr (ht.odd_of_ne_two (by omega))
  have h2p : 2 ∣ 1 + p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hfull : 2 * t * g ∣ 1 + p := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (h2g.mul_right h2t).mul_dvd_of_dvd_of_dvd h2p hprod
  have hle : 2 * t * g ≤ 1 + p := Nat.le_of_dvd (by omega) hfull
  have hgle : 2 * g ≤ 1 + p :=
    (Nat.mul_le_mul_right g (show 2 ≤ 2 * t by omega)).trans hle
  have htle : 2 * t ≤ 1 + p := (Nat.le_mul_of_pos_right (2 * t) hg.pos).trans hle
  exact ⟨hfull, by omega, by omega⟩

lemma shift_multiplicity_one {a c x p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hpS : p ∈ S) (hxS : x ∈ S) (hx2 : x ≠ 2) (hxp : x ∣ 1 + p) :
    (1 + p).factorization x = 1 := by
  have hx := (hS x hxS).1
  have hxnc : ¬ x ∣ c := fun hd => (hS x hxS).2 (dvd_mul_of_dvd_right hd _)
  have hdiv : 1 + p ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s : ℕ => 1 + s) hpS) _
  have hprodpos : 0 < ∏ s ∈ S, s := Finset.prod_pos fun s hs => (hS s hs).1.pos
  have hrhspos : 0 < (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
    have hcpos := hc.pos
    positivity
  have hupper := (Nat.factorization_le_iff_dvd (by omega) hrhspos.ne').2 hdiv x
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1.rhs_odd_val
    hc.pos (fun s hs => (hS s hs).1) hx2,
    Nat.factorization_eq_zero_of_not_dvd hxnc, if_pos hxS, zero_add] at hupper
  have hlower : 1 ≤ (1 + p).factorization x :=
    (hx.pow_dvd_iff_le_factorization (by omega)).mp (by simpa only [pow_one] using hxp)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1.H3 := by
  classical
  intro h1 h2 h3 c hc hpow
  choose F hF using fun t : {t : ℕ // t ∈ (Finset.Icc 3 c).filter Nat.Prime} =>
    h2 c hc hpow t.1 t.2
  obtain ⟨B3, hB3⟩ := h3 c hc hpow
  refine ⟨max (((Finset.Icc 3 c).filter Nat.Prime).attach.sup F) B3, ?_⟩
  intro a S b u ha hae hcard hsub hS hbal q hqS hq3 hqa hq4 hq2 p r hpS hrS hpr hrq
    hpa hra huniq hprq g hgS hg hcg hgp hga hgq hgpne hgr hguniq
    t ht htp ht2 htg hor
  have hu : u = (2 ^ a + 1) * ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s) :=
    h1 c a hc (by omega)
  have hsub' : S ⊆ Finset.Icc 3
      ((2 ^ a + 1) * ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)) := by
    rwa [← hu]
  have hbal' : ((2 ^ a + 1) * ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s := by
    rwa [← hu]
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hpS)).1
  have hg3 : 3 ≤ g := (Finset.mem_Icc.mp (hsub hgS)).1
  have ht3 : 3 ≤ t := by have := ht.two_le; omega
  obtain ⟨hdtg, hgp_lt, htp_lt⟩ :=
    branch_descent (hS p hpS).1 hg ht hp3 hg3 ht3 (Ne.symm htg) hgp htp
  have hgm := shift_multiplicity_one hc hS hbal hpS hgS (by omega) hgp
  by_cases htc : t ≤ c
  · have htmem : t ∈ (Finset.Icc 3 c).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht3, htc⟩, ht⟩
    have hbound : g ≤ F ⟨t, htmem⟩ :=
      hF ⟨t, htmem⟩ a S ha hae hcard hsub' hS hbal' q hqS hq3 hqa hq4 hq2
        p r hpS hrS hpr hrq hpa hra huniq hprq
        g hgS hg hcg hgp hga hgq hgpne hgr hguniq hgm hgp_lt hor hdtg
    exact hbound.trans ((Finset.le_sup (Finset.mem_attach _ ⟨t, htmem⟩)).trans (le_max_left _ _))
  · have hct : c < t := by omega
    have htS : t ∈ S := hor.resolve_left fun hd => htc (Nat.le_of_dvd hc.pos hd)
    obtain ⟨htns, htuniq⟩ :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2.unique_parent_and_nonseed
        (by omega) hc hS hbal hpS htS htp
    have hpq : p ≠ q := fun heq => hpa (heq ▸ hqa)
    have htr : t ≠ r := by
      intro heq
      exact (huniq p (Finset.mem_erase.mpr ⟨hpq, hpS⟩)).2 (heq ▸ htp)
    have htm := shift_multiplicity_one hc hS hbal hpS htS ht2 htp
    have hbound := hB3 a S ha hae hcard hsub' hS hbal' q hqS hq3 hqa hq4 hq2
      p r hpS hrS hpr hrq hpa hra huniq hprq
      g hgS hg hcg hgp hga hgq hgpne hgr hguniq hgm
      t htS hct htg hgp_lt htp_lt htr htns htuniq htm hdtg
    exact (le_max_left g t).trans (hbound.trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1_H3_R1
