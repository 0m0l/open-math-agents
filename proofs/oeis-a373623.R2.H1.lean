import OMAReductions.R_oeis_a373623_R2

-- Step oeis-a373623.R2.H1: hypothesis H1 of reduction oeis-a373623.R2
-- Credit: @para1lel
-- H1 := ∀ m : ℕ, 1 ≤ m → Even m → ∃ n ≥ 1, a n=m

open OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

theorem OMA.solution : OMA.R_oeis_a373623_R2.H1 := by
  intro m hm he
  apply force_multiple (p := 2) (by decide) (even_iff_two_dvd.mp he) hm
  intro K
  by_contra! h
  have oddTarget (k : ℕ) (hk : K ≤ k) : target (terms k) % 2 = 1 := by
    have := h k hk
    omega
  have evenHead (k : ℕ) (hk : K ≤ k) : (terms k).headD 0 % 2 = 0 := by
    have := (invariant k).2.2
    have := oddTarget k hk
    omega
  have frozen (k : ℕ) (hk : K ≤ k) : target (terms k) = target (terms K) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [tstep, if_pos ((evenHead (k+1) (by omega)).trans (evenHead k hk).symm), ih]
  let q := target (terms K)
  have hq : 1 < q := (invariant K).2.1
  have active : ∀ i, ∃ k ≥ i, q ∣ target (terms k) := by
    intro i
    exact ⟨max K i, le_max_right .., (frozen _ (le_max_left ..)) ▸ dvd_refl q⟩
  let t := 2 * (terms K).sum + 3
  have bound : t ≤ q*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ q by omega)
  have big : (terms K).sum < q*t := by dsimp [t] at bound ⊢; omega
  have gt : 2 < q*t := by dsimp [t] at bound ⊢; omega
  obtain ⟨k, hk, hh⟩ := later_index big gt
    (force_multiple hq (dvd_mul_right q t) (by omega) active)
  have hp := evenHead (k+1) (by omega)
  rw [hh, Nat.mul_mod, show q % 2 = 1 from oddTarget K le_rfl,
    show t % 2 = 1 by dsimp [t]; omega] at hp
  contradiction

