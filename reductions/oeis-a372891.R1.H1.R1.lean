import OMAReductions.R_oeis_a372891_R1

/-! Quadratic reciprocity turns tail squares into simultaneous tests on the
prime itself, including a Jacobi-symbol test at the composite fifth Fermat
number. The two remaining branches record the eight exact residues modulo 17. -/

namespace OMA.R_oeis_a372891_R1_H1_R1

private lemma reciprocal_tail {p : ℕ} (hp : p.Prime) (hl : 97 ≤ p)
    (hm : p % 24 = 13) (hs : ∀ i ≥ 2, IsSquare (Nat.fermatNumber i : ZMod p)) :
    ∀ i ≥ 2, jacobiSym (p : ℤ) (Nat.fermatNumber i) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  intro i hi
  have h8 : p % 8 ≠ 1 := by omega
  have hn : (Nat.fermatNumber i : ZMod p) ≠ 0 := by
    intro hz
    exact AntiEliteTail.no_fermat_factor hp (by omega) h8 i ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have he : 2 ≤ (2 : ℕ) ^ i :=
    calc 2 = (2 : ℕ) ^ 1 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : 4 ∣ (2 : ℕ) ^ ((2 : ℕ) ^ i) := pow_dvd_pow 2 he
  have hf4 : Nat.fermatNumber i % 4 = 1 := by
    have hzero := Nat.mod_eq_zero_of_dvd hd
    unfold Nat.fermatNumber
    omega
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four hf4 ho, ← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff' p hn).mpr (hs i hi)

private lemma residue17 {p : ℕ} (h : jacobiSym (p : ℤ) 17 = 1) :
    (p % 17 = 1 ∨ p % 17 = 2 ∨ p % 17 = 4 ∨ p % 17 = 8) ∨
    (p % 17 = 9 ∨ p % 17 = 13 ∨ p % 17 = 15 ∨ p % 17 = 16) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have hn : (p : ZMod 17) ≠ 0 := by
    intro hz
    have h0 : legendreSym 17 (p : ℤ) = 0 := (legendreSym.eq_zero_iff 17 (p : ℤ)).mpr (by simpa only [Int.cast_natCast] using hz)
    omega
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff' 17 hn).mp h
  have hval := congrArg ZMod.val hx
  simp only [ZMod.val_natCast, ZMod.val_mul] at hval
  have tab : ∀ t : Fin 17,
      (t.val * t.val) % 17 = 0 ∨ (t.val * t.val) % 17 = 1 ∨
      (t.val * t.val) % 17 = 2 ∨ (t.val * t.val) % 17 = 4 ∨
      (t.val * t.val) % 17 = 8 ∨ (t.val * t.val) % 17 = 9 ∨
      (t.val * t.val) % 17 = 13 ∨ (t.val * t.val) % 17 = 15 ∨
      (t.val * t.val) % 17 = 16 := by decide
  have hcases := tab ⟨x.val, ZMod.val_lt x⟩
  change (x.val * x.val) % 17 = 0 ∨
    (x.val * x.val) % 17 = 1 ∨
    (x.val * x.val) % 17 = 2 ∨
    (x.val * x.val) % 17 = 4 ∨
    (x.val * x.val) % 17 = 8 ∨
    (x.val * x.val) % 17 = 9 ∨
    (x.val * x.val) % 17 = 13 ∨
    (x.val * x.val) % 17 = 15 ∨
    (x.val * x.val) % 17 = 16 at hcases
  have hnot : p % 17 ≠ 0 := by
    intro hz
    exact hn ((ZMod.natCast_eq_zero_iff p 17).mpr (Nat.dvd_of_mod_eq_zero hz))
  omega

/-- The reciprocal square residues on the lower half modulo 17. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 97 ≤ p → p % 24 = 13 →
    (p % 17 = 1 ∨ p % 17 = 2 ∨ p % 17 = 4 ∨ p % 17 = 8) →
    jacobiSym (p : ℤ) 257 = 1 → jacobiSym (p : ℤ) 65537 = 1 →
    jacobiSym (p : ℤ) 4294967297 = 1 →
    ¬ (∀ i ≥ 2, IsSquare (Nat.fermatNumber i : ZMod p))

/-- The reciprocal square residues on the upper half modulo 17. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 97 ≤ p → p % 24 = 13 →
    (p % 17 = 9 ∨ p % 17 = 13 ∨ p % 17 = 15 ∨ p % 17 = 16) →
    jacobiSym (p : ℤ) 257 = 1 → jacobiSym (p : ℤ) 65537 = 1 →
    jacobiSym (p : ℤ) 4294967297 = 1 →
    ¬ (∀ i ≥ 2, IsSquare (Nat.fermatNumber i : ZMod p))

theorem main : H1 → H2 → OMA.R_oeis_a372891_R1.H1 := by
  intro h1 h2 p hp hl hm hs
  have hj := reciprocal_tail hp hl hm hs
  have h17 : jacobiSym (p : ℤ) 17 = 1 := hj 2 (by decide)
  have h257 : jacobiSym (p : ℤ) 257 = 1 := hj 3 (by decide)
  have h65537 : jacobiSym (p : ℤ) 65537 = 1 := hj 4 (by decide)
  have h4294967297 : jacobiSym (p : ℤ) 4294967297 = 1 := hj 5 (by decide)
  rcases residue17 h17 with hr | hr
  · exact h1 p hp hl hm hr h257 h65537 h4294967297 hs
  · exact h2 p hp hl hm hr h257 h65537 h4294967297 hs

end OMA.R_oeis_a372891_R1_H1_R1
