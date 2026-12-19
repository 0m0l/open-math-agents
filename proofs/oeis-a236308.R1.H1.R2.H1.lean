import OMAReductions.R_oeis_a236308_R1_H1_R2

/-! Small exceptional range `p ≤ 400` of the A236308 discrepancy split: a kernel-checked table.
Primality below `400` is decided by trial division up to `20`, the odd prime factors of `p - 1`
by trial division, and Catalan numbers through factorials; each is proved equal to the
corresponding Mathlib notion before the table is applied. -/

namespace OMA.P_oeis_a236308_R1_H1_R2_H1

/-- Catalan numbers through factorials (fast evaluation). -/
def cat' (n : ℕ) : ℕ := (2 * n).factorial / (n.factorial * n.factorial) / (n + 1)

/-- Trial division up to `20` (valid primality test below `400`). -/
def fp (q : ℕ) : Prop := 2 ≤ q ∧ ∀ m ∈ Finset.Ico 2 21, m * m ≤ q → ¬ m ∣ q

instance : DecidablePred fp := fun q => by unfold fp; infer_instance

theorem fp_iff {q : ℕ} (hq : q ≤ 400) : fp q ↔ q.Prime := by
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hq1 : q ≠ 1 := by omega
    have hmp := Nat.minFac_prime hq1
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hm2 := hmp.two_le
    have hm20 : Nat.minFac q < 21 := by nlinarith
    exact h _ (Finset.mem_Ico.2 ⟨hm2, hm20⟩) (by nlinarith) (Nat.minFac_dvd q)
  · intro hp
    refine ⟨hp.two_le, fun m hm hmm hdvd => ?_⟩
    have hm2 := (Finset.mem_Ico.1 hm).1
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · omega
    · subst h; nlinarith

/-- Odd prime factors of `p - 1`, by trial division. -/
def R (p : ℕ) : Finset ℕ := (Finset.range p).filter (fun r : ℕ => r ∣ p - 1 ∧ r ≠ 2 ∧ fp r)

def good (p q : ℕ) : Prop := ∀ r ∈ R p, (cat' q % p) ^ ((p - 1) / r) % p ≠ 1 % p

instance (p : ℕ) : DecidablePred (good p) := fun q => by
  unfold good
  exact Finset.decidableDforallFinset

def Qs (p : ℕ) : Finset ℕ := (Finset.range p).filter (fun q : ℕ => 2 * q < p ∧ fp q)

def Ineq (p : ℕ) : Prop := (Qs p).card * (p - 1).totient ≤ (p - 1) * ((Qs p).filter (good p)).card

instance : DecidablePred Ineq := fun p => by unfold Ineq; infer_instance

theorem chunk0 : ∀ p ∈ Finset.Ico 0 100, fp p → 3 < p → p ≠ 41 →
    ¬ ((p - 1) % 2 = 0 ∧ fp ((p - 1) / 2)) → ¬ ((p - 1) % 4 = 0 ∧ fp ((p - 1) / 4)) →
    (∀ a ∈ Finset.range 10, p - 1 ≠ 2 ^ a) → Ineq p := by
  decide +kernel

theorem chunk1 : ∀ p ∈ Finset.Ico 100 200, fp p → 3 < p → p ≠ 41 →
    ¬ ((p - 1) % 2 = 0 ∧ fp ((p - 1) / 2)) → ¬ ((p - 1) % 4 = 0 ∧ fp ((p - 1) / 4)) →
    (∀ a ∈ Finset.range 10, p - 1 ≠ 2 ^ a) → Ineq p := by
  decide +kernel

theorem chunk2 : ∀ p ∈ Finset.Ico 200 300, fp p → 3 < p → p ≠ 41 →
    ¬ ((p - 1) % 2 = 0 ∧ fp ((p - 1) / 2)) → ¬ ((p - 1) % 4 = 0 ∧ fp ((p - 1) / 4)) →
    (∀ a ∈ Finset.range 10, p - 1 ≠ 2 ^ a) → Ineq p := by
  decide +kernel

theorem chunk3 : ∀ p ∈ Finset.Ico 300 401, fp p → 3 < p → p ≠ 41 →
    ¬ ((p - 1) % 2 = 0 ∧ fp ((p - 1) / 2)) → ¬ ((p - 1) % 4 = 0 ∧ fp ((p - 1) / 4)) →
    (∀ a ∈ Finset.range 10, p - 1 ≠ 2 ^ a) → Ineq p := by
  decide +kernel

theorem table (p : ℕ) (hp : p ≤ 400) : fp p → 3 < p → p ≠ 41 →
    ¬ ((p - 1) % 2 = 0 ∧ fp ((p - 1) / 2)) → ¬ ((p - 1) % 4 = 0 ∧ fp ((p - 1) / 4)) →
    (∀ a ∈ Finset.range 10, p - 1 ≠ 2 ^ a) → Ineq p := by
  by_cases h0 : p < 100
  · exact chunk0 p (Finset.mem_Ico.2 ⟨by omega, h0⟩)
  by_cases h1 : p < 200
  · exact chunk1 p (Finset.mem_Ico.2 ⟨by omega, h1⟩)
  by_cases h2 : p < 300
  · exact chunk2 p (Finset.mem_Ico.2 ⟨by omega, h2⟩)
  exact chunk3 p (Finset.mem_Ico.2 ⟨by omega, by omega⟩)

theorem catalan_eq (n : ℕ) : catalan n = cat' n := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by omega), show 2 * n - n = n by omega, cat']

theorem conv (p q k : ℕ) :
    (catalan q : ZMod p) ^ k = 1 ↔ (cat' q % p) ^ k % p = 1 % p := by
  rw [show (catalan q : ZMod p) ^ k = ((catalan q ^ k : ℕ) : ZMod p) by push_cast; rfl,
    show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp, ZMod.natCast_eq_natCast_iff', Nat.pow_mod,
    catalan_eq]

end OMA.P_oeis_a236308_R1_H1_R2_H1

open OMA.P_oeis_a236308_R1_H1_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a236308_R1_H1_R2.H1 := by
  intro p hp h3 h41 h2r h4r hpow hle
  have c2 : ¬ ((p - 1) % 2 = 0 ∧ fp ((p - 1) / 2)) := fun ⟨h, hr⟩ =>
    h2r _ ((fp_iff (by omega)).1 hr) (by omega)
  have c4 : ¬ ((p - 1) % 4 = 0 ∧ fp ((p - 1) / 4)) := fun ⟨h, hr⟩ =>
    h4r _ ((fp_iff (by omega)).1 hr) (by omega)
  have t := table p hle ((fp_iff hle).2 hp) h3 h41 c2 c4 (fun a _ => hpow a)
  have hR : (p - 1).primeFactors.erase 2 = R p := by
    ext r
    simp only [Finset.mem_erase, Nat.mem_primeFactors, R, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h2, hpr, hd, hne⟩
      have := Nat.le_of_dvd (by omega) hd
      exact ⟨by omega, hd, h2, (fp_iff (by omega)).2 hpr⟩
    · rintro ⟨hlt, hd, h2, hf⟩
      exact ⟨h2, (fp_iff (by omega)).1 hf, hd, by omega⟩
  have hQ : (Finset.range p).filter (fun q => q.Prime ∧ 2 * q < p) = Qs p := by
    unfold Qs
    apply Finset.filter_congr
    intro q hq
    rw [Finset.mem_range] at hq
    rw [fp_iff (by omega)]
    exact And.comm
  have hA : (Qs p).filter (fun q => ∀ r ∈ R p, (catalan q : ZMod p) ^ ((p - 1) / r) ≠ 1) =
      (Qs p).filter (good p) :=
    Finset.filter_congr fun q _ => forall₂_congr fun r _ => not_congr (conv p q _)
  unfold Ineq at t
  dsimp only
  rw [hQ, hR, hA]
  exact t
