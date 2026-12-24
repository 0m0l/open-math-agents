import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1.H2,
-- solved in proofs/Erdos396.erdos_396.R6.H2.R1.H1.R1.H2.R2.H2.lean (LTS 0d75067). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/Erdos396.erdos_396.R6.H2.R1.H1.R1.H2.R2.H2.lean (via LTS Wiki)

open Finset Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro M s hM hs
  refine ⟨4 * s, by omega, M, ?_⟩
  intro T hT n hn hnT
  let b := nthRoot (2 * s) T + 1
  let S := (range (nthRoot s T + 1)).filter fun q =>
    q.Prime ∧ nthRoot (2 * s) T < q ∧ q ∣ n
  change S.card ≤ 4 * s
  have hd : (∏ q ∈ S, q) ∣ n :=
    prod_primes_dvd n (fun q hq => (mem_filter.mp hq).2.1.prime)
      (fun q hq => (mem_filter.mp hq).2.2.2)
  have hb : b ^ S.card ≤ ∏ q ∈ S, q := by
    simpa using (prod_le_prod' (s := S) (f := fun _ => b) (g := fun q => q)
      (fun q hq => (mem_filter.mp hq).2.2.1))
  have hroot : T < b ^ (2 * s) := lt_pow_nthRoot_add_one (by omega) T
  by_contra! hcard
  have hexp : b ^ ((2 * s) * 2) ≤ b ^ S.card :=
    pow_le_pow_right' (by dsimp [b]; omega) (by omega)
  rw [pow_mul, sq] at hexp
  have hprod := hexp.trans (hb.trans (Nat.le_of_dvd hn hd))
  have hsquare : T * T < b ^ (2 * s) * b ^ (2 * s) := Nat.mul_self_lt_mul_self hroot
  exact (Nat.not_lt_of_ge (hprod.trans (hnT.trans (Nat.mul_le_mul_right T hT)))) hsquare
