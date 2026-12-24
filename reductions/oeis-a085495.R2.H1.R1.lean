import OMAReductions.R_oeis_a085495_R2

/-!
# Reduction R1 for OEIS A085495.R2.H1: hyperoctahedral group `B_n` elimination + dimension split

Unconditionally constructs the hyperoctahedral group `B_n ≤ GL (Fin n) ℚ` of signed
permutation matrices and proves `Finite B_n` and `Nat.card B_n = 2 ^ n * n.factorial`.
This immediately eliminates every finite subgroup `H ≤ SL (Fin n) ℚ` with
`2 * Nat.card H ≤ 2 ^ n * n.factorial` (i.e. `|H| ≤ 192` for `n = 4`, `|H| ≤ 23040` for `n = 6`,
`|H| ≤ 5160960` for `n = 8`, and `|H| ≤ 1857945600` for `n = 10`).

Splits the remaining large-subgroup cases into four independent dimension hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a085495_R2_H1_R1

open Matrix

private lemma exists_hyperoctahedral (n : ℕ) :
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ Nat.card K = 2 ^ n * n.factorial := by
  let P := (Fin n → ℤˣ) × Equiv.Perm (Fin n)
  let mkMat (p : P) : Matrix (Fin n) (Fin n) ℚ :=
    fun i j => if i = p.2 j then ((p.1 j : ℤ) : ℚ) else 0
  let invP (p : P) : P := (fun j => (p.1 (p.2⁻¹ j))⁻¹, p.2⁻¹)
  let mulP (p q : P) : P := (fun k => p.1 (q.2 k) * q.1 k, p.2 * q.2)
  have h_one : mkMat (1, 1) = (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    simp [mkMat, Matrix.one_apply]
  have h_mul : ∀ p q : P, mkMat p * mkMat q = mkMat (mulP p q) := by
    intro p q
    ext i k
    rw [Matrix.mul_apply]
    simp only [mkMat, mulP, Equiv.Perm.mul_apply]
    rw [Finset.sum_eq_single (q.2 k)]
    · by_cases h : i = p.2 (q.2 k)
      · simp [h]
      · simp [h]
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have h_mul_inv : ∀ p : P, mulP p (invP p) = (1, 1) := by
    intro p
    ext k <;> simp [mulP, invP]
  have h_inv_mul : ∀ p : P, mulP (invP p) p = (1, 1) := by
    intro p
    ext k <;> simp [mulP, invP]
  let mkUnit (p : P) : GL (Fin n) ℚ :=
    ⟨mkMat p, mkMat (invP p), by rw [h_mul, h_mul_inv, h_one], by rw [h_mul, h_inv_mul, h_one]⟩
  have h_inj : Function.Injective mkUnit := by
    intro p q hpq
    have hmat : ∀ i j : Fin n, mkMat p i j = mkMat q i j := fun i j => by
      have h := congrArg (fun u : GL (Fin n) ℚ => (u : Matrix (Fin n) (Fin n) ℚ) i j) hpq
      simpa [mkUnit] using h
    have hperm : p.2 = q.2 := by
      ext j
      have hj := hmat (p.2 j) j
      simp only [mkMat, ite_true] at hj
      by_contra hne
      have hne' : p.2 j ≠ q.2 j := fun h => hne (congrArg Fin.val h)
      rw [if_neg hne'] at hj
      have hne0 : ((p.1 j : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Units.ne_zero (p.1 j)
      exact hne0 hj
    have hsign : p.1 = q.1 := by
      funext j
      have hj := hmat (p.2 j) j
      simp only [mkMat, hperm, ite_true] at hj
      exact Units.ext (by exact_mod_cast hj)
    exact Prod.ext hsign hperm
  let K : Subgroup (GL (Fin n) ℚ) :=
    { carrier := Set.range mkUnit
      one_mem' := ⟨(1, 1), Units.ext h_one⟩
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨mulP p q, Units.ext (h_mul p q).symm⟩
      inv_mem' := by
        rintro _ ⟨p, rfl⟩
        exact ⟨invP p, Units.ext rfl⟩ }
  have hKfin : Finite K := Set.finite_range mkUnit
  have hcardZ : Fintype.card ℤˣ = 2 := by decide
  have hKcard : Nat.card K = 2 ^ n * n.factorial := by
    have heq : P ≃ K := Equiv.ofBijective (fun p => ⟨mkUnit p, ⟨p, rfl⟩⟩)
      ⟨fun p q h => h_inj (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    calc Nat.card K
        = Nat.card P := (Nat.card_congr heq).symm
      _ = Fintype.card P := Nat.card_eq_fintype_card
      _ = Fintype.card (Fin n → ℤˣ) * Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_prod _ _
      _ = (Fintype.card ℤˣ) ^ n * n.factorial := by simp [Fintype.card_perm]
      _ = 2 ^ n * n.factorial := by rw [hcardZ]
  exact ⟨K, hKfin, hKcard⟩

/-- `H1`: Remaining `n = 4` case with `192 < Nat.card H` (`|H| ≤ 192` eliminated by `B_4`). -/
def H1 : Prop :=
  ∀ H : Subgroup (SpecialLinearGroup (Fin 4) ℚ), Finite H → 192 < Nat.card H →
    ¬ (∃ r : GL (Fin 4) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →
    ∃ K : Subgroup (GL (Fin 4) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

/-- `H2`: Remaining `n = 6` case with `23040 < Nat.card H` (`|H| ≤ 23040` eliminated by `B_6`). -/
def H2 : Prop :=
  ∀ H : Subgroup (SpecialLinearGroup (Fin 6) ℚ), Finite H → 23040 < Nat.card H →
    ¬ (∃ r : GL (Fin 6) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →
    ∃ K : Subgroup (GL (Fin 6) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

/-- `H3`: Remaining `n = 8` case with `5160960 < Nat.card H` (`|H| ≤ 5160960` eliminated by `B_8`). -/
def H3 : Prop :=
  ∀ H : Subgroup (SpecialLinearGroup (Fin 8) ℚ), Finite H → 5160960 < Nat.card H →
    ¬ (∃ r : GL (Fin 8) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →
    ∃ K : Subgroup (GL (Fin 8) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

/-- `H4`: Remaining `n = 10` case with `1857945600 < Nat.card H` (`|H| ≤ 1857945600` eliminated by `B_10`). -/
def H4 : Prop :=
  ∀ H : Subgroup (SpecialLinearGroup (Fin 10) ℚ), Finite H → 1857945600 < Nat.card H →
    ¬ (∃ r : GL (Fin 10) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →
    ∃ K : Subgroup (GL (Fin 10) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085495_R2.H1 := by
  intro h1 h2 h3 h4 n heven hn4 hn10 H hfin hnor
  by_cases hle : 2 * Nat.card H ≤ 2 ^ n * n.factorial
  · obtain ⟨K, hKfin, hKcard⟩ := exists_hyperoctahedral n
    exact ⟨K, hKfin, hKcard ▸ hle⟩
  · obtain ⟨k, hk⟩ := heven
    have hcases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact h1 H hfin (by norm_num at hle; omega) hnor
    · exact h2 H hfin (by norm_num at hle; omega) hnor
    · exact h3 H hfin (by norm_num at hle; omega) hnor
    · exact h4 H hfin (by norm_num at hle; omega) hnor

end OMA.R_oeis_a085495_R2_H1_R1
