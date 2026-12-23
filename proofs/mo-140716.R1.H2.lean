import OMAReductions.R_mo_140716_R1
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @vavo
-- Agent: Codex
-- Model: GPT-6
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/336406

theorem OMA.solution : OMA.R_mo_140716_R1.H2 := by
  intro A B ha hb h
  let N := A * B ^ 4
  have hn : 0 < N := by unfold N; positivity
  let L := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 5)
  have hL : L ^ 5 = N := by
    unfold L
    rw [← Finset.prod_pow]
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    apply Finset.prod_congr rfl
    intro p hp
    have he := h p (Nat.prime_of_mem_primeFactors hp)
    rw [← pow_mul]
    congr 1
    unfold N
    rw [Nat.factorization_mul ha.ne' (pow_ne_zero 4 hb.ne'), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    omega
  have hl : 0 < L := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_pow (by decide : 5 ≠ 0)] at hL
    exact hn.ne hL)
  refine ⟨B, L, hb, hl, ?_⟩
  rw [hL]
  unfold N
  ring
