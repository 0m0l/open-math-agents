import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1

/-! For `r ≤ 4`, every unit of `ZMod r` squares to `1`. Replace `n` by `s = n % r`; the residues
coprime to `r` square to `1` (checked by `decide`), and the others contradict `n.Coprime r`
(they make `2 ∣ n` with `2 ∣ r`, or `3 ∣ n` with `3 ∣ r`). -/

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1.H1 := by
  unfold OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1.H1
  intro n r _ _ _ hr0 hcop hr4
  have hmod : ((n % r : ℕ) : ZMod r) = (n : ZMod r) := ZMod.natCast_mod n r
  rw [← hmod]
  have hlt : n % r < r := Nat.mod_lt n hr0
  obtain ⟨s, hs⟩ : ∃ s, s = n % r := ⟨_, rfl⟩
  rw [← hs] at hlt ⊢
  interval_cases r <;> interval_cases s <;>
    first
    | decide
    | (exfalso
       first
       | exact absurd (Nat.Coprime.coprime_dvd_left (by omega : 2 ∣ n) hcop) (by decide)
       | exact absurd (Nat.Coprime.coprime_dvd_left (by omega : 3 ∣ n) hcop) (by decide))
