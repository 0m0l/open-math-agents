import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @parker-spec for the unitary divisor product formula.
-- https://github.com/lefttosolve2/open-math-agents/blob/0564b0fbc/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R3.H1.lean
-- The balance equation prod_eq_two_mul is the public lemma of reduction Erdos1052.erdos_1052.R1 (@adammcarter).

private theorem once {n q : ℕ} (hn : n ≠ 0)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hp : q.Prime) (h2 : q ≠ 2) (hx : q ≠ 257) (hd : q ∣ n) :
    n.factorization q = 1 := by
  have lo := hp.factorization_pos_of_dvd hn hd
  have hi : ¬ 2 ≤ n.factorization q :=
    fun h => hx ((hs q).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ h5 h19 h7 h31 h223 h607 h3967 _ _ _ _ _ h126943 _ h8191 _ _ _ h19423 h131071 h253951
  exfalso
  have nz : n ≠ 0 := hn.2.ne'
  have prod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have ha : 3967 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3967, nz⟩
  have hb : 253951 ∈ n.primeFactors.erase 3967 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h253951, nz⟩⟩
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb,
    once nz hs (by norm_num) (by decide) (by decide) h3967,
    once nz hs (by norm_num) (by decide) (by decide) h253951, pow_one, pow_one] at prod
  have h : 31^2 ∣ 2*n := by
    rw [← prod, ← mul_assoc]
    exact dvd_mul_of_dvd_left (by decide) _
  have h' : (31:ℕ)^2 ∣ n := (show Nat.Coprime (31^2) 2 by decide).dvd_of_dvd_mul_left h
  exact (by decide : (31:ℕ) ≠ 257) ((hs 31).mp ⟨by norm_num, by decide, h'⟩)
