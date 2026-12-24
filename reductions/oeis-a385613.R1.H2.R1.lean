import OMAReductions.R_oeis_a385613_R1

-- Credit: @kimihiro64
-- Source: https://oeis.org/A385613.

namespace OMA.R_oeis_a385613_R1_H2_R1

open OMA.S_oeis_a385613 Function

private def seed (u : ℕ) : ℕ := u^2 + u + (u+1)/3

private def witnessBlock : ℕ → Array ℕ
  | 0 => #[0, 0, 4, 0, 1, 0, 1, 0, 3, 0, 0, 0, 2, 0, 4, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 4, 0, 12, 0, 0, 0]
  | 1 => #[6, 0, 4, 0, 8, 0, 0, 0, 0, 0, 11, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 5, 0, 4, 0, 0, 0, 4, 0]
  | 2 => #[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 0, 4, 0, 0, 0, 33, 0, 11, 0, 14, 0, 6, 0, 0, 0, 5, 0, 0, 0]
  | 3 => #[6, 0, 0, 0, 0, 0, 4, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0]
  | 4 => #[5, 0, 0, 0, 20, 0, 0, 0, 0, 0, 5, 0, 0, 0, 15, 0, 0, 0, 6, 0, 24, 0, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0]
  | 5 => #[0, 0, 4, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 5, 0, 5, 0, 0, 0]
  | 6 => #[0, 0, 15, 0, 5, 0, 5, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 19, 0, 4, 0, 4, 0, 6, 0, 0, 0, 0, 0]
  | 7 => #[5, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 6, 0, 0, 0]
  | _ => #[]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2500000 in
private theorem rows (b : Fin 8) :
    ∀ j : Fin 32,
      let u := 1 + 32 * b.val + j.val
      let k := (witnessBlock b.val).getD j.val 0
      (3*u+2).Prime → f^[k] (seed u) ≤ 3*u+2 ∨ f^[k] (seed u) = 122827 := by
  fin_cases b <;> intro j <;> fin_cases j <;>
    norm_num [witnessBlock, seed, Function.iterate_succ_apply', f, Nat.odd_iff, Nat.even_iff]

private theorem finite_range (u : ℕ) (hu : 0 < u) (hhi : u ≤ 256) (hp : (3*u+2).Prime) :
    ∃ k : ℕ, f^[k] (seed u) ≤ 3*u+2 ∨ f^[k] (seed u) = 122827 := by
  let b : Fin 8 := ⟨(u-1)/32, by omega⟩
  let j : Fin 32 := ⟨(u-1)%32, Nat.mod_lt _ (by decide)⟩
  have h : 1 + 32 * b.val + j.val = u := by dsimp [b,j]; omega
  exact ⟨(witnessBlock b.val).getD j.val 0, (h ▸ rows b j) hp⟩

private theorem extra_even_step {u : ℕ} (hu : u % 2 = 1) (hres : u % 6 ≠ 3) :
    f (seed u) = seed u / 3 := by
  have hsq : u^2 % 2 = 1 := by rw [Nat.pow_mod, hu]
  have ha : (u^2+u) % 2 = 0 := by rw [Nat.add_mod, hsq, hu]
  have hb : ((u+1)/3) % 2 = 0 := by omega
  have hc : Even (seed u) := by
    rw [Nat.even_iff]
    unfold seed
    rw [Nat.add_mod, ha, hb]
  exact OMA.R_oeis_a385613_R1.even_step _ hc

/-- The unresolved starts whose quadratic seed is odd. -/
def H1 : Prop :=
  ∀ u : ℕ, 256 < u → (3*u+2).Prime → u % 6 = 3 →
    ∃ k : ℕ, let y := f^[k] (u^2 + u + (u+1)/3); y ≤ 3*u+2 ∨ y = 122827

/-- In the other prime residue classes, start after the forced division by three. -/
def H2 : Prop :=
  ∀ u : ℕ, 256 < u → (3*u+2).Prime → (u % 6 = 1 ∨ u % 6 = 5) →
    ∃ k : ℕ, let y := f^[k] ((u^2 + u + (u+1)/3) / 3); y ≤ 3*u+2 ∨ y = 122827

theorem main : H1 → H2 → OMA.R_oeis_a385613_R1.H2 := by
  intro h1 h2 u hu hp
  by_cases hsmall : u ≤ 256
  · exact finite_range u hu hsmall hp
  · have hn2 : 3*u+2 ≠ 2 := by omega
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hn2)
    have hu2 : u % 2 = 1 := by omega
    by_cases h : u % 6 = 3
    · exact h1 u (by omega) hp h
    · obtain ⟨k,hk⟩ := h2 u (by omega) hp (by omega)
      refine ⟨k+1,?_⟩
      have hstep : f (seed u) = seed u / 3 := extra_even_step hu2 h
      change f^[k+1] (seed u) ≤ 3*u+2 ∨ f^[k+1] (seed u) = 122827
      rw [iterate_succ_apply, hstep]
      exact hk

end OMA.R_oeis_a385613_R1_H2_R1
