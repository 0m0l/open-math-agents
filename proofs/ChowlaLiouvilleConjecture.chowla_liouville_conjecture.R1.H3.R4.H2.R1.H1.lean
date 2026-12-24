import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4.H2.R1.H1`

Proves by strong induction on `h ≥ 1` that if `f (p * N) - f N → 0` for every prime `p`, then
`f (h * N) - f N → 0` for every `h ≥ 1`: factor out the least prime factor `p = h.minFac` as
`h = p * m` (`1 ≤ m < h`) and telescope
`f (p * m * N) - f N = (f (p * (m * N)) - f (m * N)) + (f (m * N) - f N)`.
-/

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H2_R1.H1 := by
  intro f hp h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hh
    by_cases h1 : h = 1
    · subst h1
      simp only [one_mul, sub_self]
      exact tendsto_const_nhds
    · let p : ℕ := h.minFac
      have hprime : p.Prime := Nat.minFac_prime h1
      obtain ⟨m, hm_eq⟩ := Nat.minFac_dvd h
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm' : m = 0 := by omega
        rw [hm', mul_zero] at hm_eq
        omega
      have hm_lt : m < h := by
        have hp2 : 2 ≤ p := hprime.two_le
        nlinarith
      have ihm : Tendsto (fun N : ℕ => f (m * N) - f N) atTop (𝓝 0) := ih m hm_lt hm_pos
      have hmul_top : Tendsto (fun N : ℕ => m * N) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha =>
          calc b ≤ a := ha
          _ = 1 * a := (one_mul a).symm
          _ ≤ m * a := Nat.mul_le_mul_right a hm_pos⟩
      have hcomp : Tendsto (fun N : ℕ => f (p * (m * N)) - f (m * N)) atTop (𝓝 0) :=
        (hp p hprime).comp hmul_top
      have hadd : Tendsto (fun N : ℕ => (f (p * (m * N)) - f (m * N)) + (f (m * N) - f N))
          atTop (𝓝 (0 + 0)) := hcomp.add ihm
      rw [add_zero] at hadd
      refine hadd.congr fun N => ?_
      rw [hm_eq, mul_assoc]
      ring
