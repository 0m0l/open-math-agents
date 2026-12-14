import OMAReductions.R_mo_496898_R1_H1_R1

-- Step mo-496898.R1.H1.R1.H2: hypothesis H2 of reduction mo-496898.R1.H1.R1
-- Credit: @poyih (Claude Code, claude-opus-5-5)
-- H2 := ∀ f : ℕ → ℕ, StrictMono f →
--   (∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ n : ℕ, f n % p ≠ c.val) →
--   ∃ h : ℕ → ℕ, StrictMono h ∧
--     ∀ k : ℕ, ∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ i ≤ k, (f (h i) + c.val) % p ≠ 0
--
-- Proof. Take h = id. For a prime p, the hypothesis gives a residue c₀ < p that f never
-- hits modulo p. Shift by c = (p - c₀) % p: if p ∣ f i + c, then f i + c ≡ 0 ≡ c₀ + c
-- (mod p), so f i ≡ c₀ (mod p) and f i % p = c₀, which is excluded.

theorem OMA.solution : OMA.R_mo_496898_R1_H1_R1.H2 := by
  intro f _ adm
  refine ⟨id, strictMono_id, ?_⟩
  intro k p hp
  obtain ⟨c₀, hc₀⟩ := adm p hp
  have hp0 : 0 < p := hp.pos
  have hclt : c₀.val < p := c₀.isLt
  refine ⟨⟨(p - c₀.val) % p, Nat.mod_lt _ hp0⟩, ?_⟩
  intro i _ hzero
  apply hc₀ i
  have hA : (f i + (p - c₀.val) % p) % p = 0 := hzero
  have hB : (c₀.val + (p - c₀.val) % p) % p = 0 := by
    rw [Nat.add_mod_mod, Nat.add_sub_of_le hclt.le, Nat.mod_self]
  have hmod : f i + (p - c₀.val) % p ≡ c₀.val + (p - c₀.val) % p [MOD p] := by
    unfold Nat.ModEq
    rw [hA, hB]
  have h2 : f i ≡ c₀.val [MOD p] := Nat.ModEq.add_right_cancel' _ hmod
  unfold Nat.ModEq at h2
  rw [h2, Nat.mod_eq_of_lt hclt]
