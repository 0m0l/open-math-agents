import OMAStatements.S_higman_porc_conjecture

-- Reduction higman-porc-conjecture.R1 of Higman's PORC conjecture on the number of groups of order pⁿ
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_higman_porc_conjecture_R1

open OMA.S_higman_porc_conjecture

/-- PORC for groups of order `p^n` with no nontrivial cyclic direct factor. -/
def H1 : Prop := ∀ n : ℕ, ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
  ∀ p : ℕ, p.Prime → (Nat.card {q : Quotient (groupIso (p^n)) //
    letI : Group (Fin (p^n)) := q.out
    ∀ j < n, ¬ ∃ i : Multiplicative (ZMod (p^(j+1))) →* Fin (p^n),
      ∃ r : Fin (p^n) →* Multiplicative (ZMod (p^(j+1))),
        r.comp i = MonoidHom.id _ ∧ ∀ c, i c ∈ Subgroup.center _} : ℚ) =
    (f ⟨p % N,Nat.mod_lt p hN⟩).eval (p : ℚ)

/-- The total count is a prime-independent nonnegative combination of cyclic-factor-free counts. -/
def H2 : Prop := ∀ n : ℕ, ∃ w : Fin (n+1) → ℕ, w (Fin.last n) = 1 ∧
  ∀ p : ℕ, p.Prime → groupCount (p^n) = ∑ d : Fin (n+1), w d *
    Nat.card {q : Quotient (groupIso (p^d.val)) //
      letI : Group (Fin (p^d.val)) := q.out
      ∀ j < d.val, ¬ ∃ i : Multiplicative (ZMod (p^(j+1))) →* Fin (p^d.val),
        ∃ r : Fin (p^d.val) →* Multiplicative (ZMod (p^(j+1))),
          r.comp i = MonoidHom.id _ ∧ ∀ c, i c ∈ Subgroup.center _}

theorem main : H1 → H2 → type_of% @OMA.S_higman_porc_conjecture.main := by
  classical
  intro hpure hweights n
  obtain ⟨w,_,hw⟩ := hweights n
  choose M hM f hf using hpure
  let N := ∏ d : Fin (n+1), M d.val
  have hN : 0 < N := Finset.prod_pos (fun d _ ↦ hM d.val)
  let g (r : Fin N) : Polynomial ℚ := ∑ d : Fin (n+1),
    Polynomial.C (w d : ℚ) * f d.val ⟨r.val % M d.val,Nat.mod_lt _ (hM d.val)⟩
  refine ⟨N,hN,g,?_⟩
  intro p hp
  rw [hw p hp, Nat.cast_sum]
  change _ = (∑ d : Fin (n+1), Polynomial.C (w d : ℚ) *
    f d.val ⟨(p%N)%M d.val,_⟩).eval (p : ℚ)
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro d _
  have hd : M d.val ∣ N := Finset.dvd_prod_of_mem (fun i : Fin (n+1) ↦ M i.val) (Finset.mem_univ d)
  simp only [Nat.cast_mul,Polynomial.eval_mul,Polynomial.eval_C,Nat.mod_mod_of_dvd p hd,hf d.val p hp]

end OMA.R_higman_porc_conjecture_R1
