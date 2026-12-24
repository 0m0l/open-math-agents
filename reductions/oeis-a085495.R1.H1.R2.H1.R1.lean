import OMAReductions.R_oeis_a085495_R1_H1_R2

/-!
# Reduction R1 for OEIS A085495.R1.H1.R2.H1: hyperoctahedral witnesses `B_2`, `B_4`, `B_6`

Unconditionally constructs the hyperoctahedral group `B_n ≤ GL (Fin n) ℚ` of signed permutation
matrices of exact order `2 ^ n * n.factorial` (`exists_hyperoctahedral`), eliminating all finite
subgroups `H ≤ SL (Fin n) ℚ` with:
- `n = 2` and `Nat.card H ≤ 4` (via `|B_2| = 8`),
- `n = 4` and `Nat.card H ≤ 192` (via `|B_4| = 384`),
- `n = 6` and `Nat.card H ≤ 23040` (via `|B_6| = 46080`).

Splits `OMA.R_oeis_a085495_R1_H1_R2.H1` cleanly into three dimension-specific high-order branches
`H1` (`n = 2`, `4 < |H|`), `H2` (`n = 4`, `192 < |H|`), and `H3` (`n = 6`, `23040 < |H|`).
-/

namespace OMA.R_oeis_a085495_R1_H1_R2_H1_R1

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

/-- `H1`: Remaining `n = 2` case with `4 < Nat.card H` (`|H| ≤ 4` eliminated by `B_2`). -/
def H1 : Prop :=
  ∀ H : Subgroup (SpecialLinearGroup (Fin 2) ℚ), Finite H →
  4 < Nat.card H →
  (∀ K : Subgroup (GL (Fin 2) ℚ), Finite K →
    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →
  ∃ K : Subgroup (GL (Fin 2) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

/-- `H2`: Remaining `n = 4` case with `192 < Nat.card H` (`|H| ≤ 192` eliminated by `B_4`). -/
def H2 : Prop :=
  ∀ H : Subgroup (SpecialLinearGroup (Fin 4) ℚ), Finite H →
  192 < Nat.card H →
  (∀ K : Subgroup (GL (Fin 4) ℚ), Finite K →
    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →
  ∃ K : Subgroup (GL (Fin 4) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

/-- `H3`: Remaining `n = 6` case with `23040 < Nat.card H` (`|H| ≤ 23040` eliminated by `B_6`). -/
def H3 : Prop :=
  ∀ H : Subgroup (SpecialLinearGroup (Fin 6) ℚ), Finite H →
  23040 < Nat.card H →
  (∀ K : Subgroup (GL (Fin 6) ℚ), Finite K →
    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →
  ∃ K : Subgroup (GL (Fin 6) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085495_R1_H1_R2.H1 := by
  intro h1 h2 h3 n heven hn2 hn6 H hH hmax
  have hn_cases : n = 2 ∨ n = 4 ∨ n = 6 := by
    obtain ⟨k, hk⟩ := heven
    omega
  rcases hn_cases with rfl | rfl | rfl
  · by_cases hle : Nat.card H ≤ 4
    · obtain ⟨K, hKfin, hKcard⟩ := exists_hyperoctahedral 2
      have h8 : 8 = Nat.card K := by norm_num at hKcard; exact hKcard.symm
      exact ⟨K, hKfin, by omega⟩
    · exact h1 H hH (by omega) hmax
  · by_cases hle : Nat.card H ≤ 192
    · obtain ⟨K, hKfin, hKcard⟩ := exists_hyperoctahedral 4
      have h384 : 384 = Nat.card K := by norm_num at hKcard; exact hKcard.symm
      exact ⟨K, hKfin, by omega⟩
    · exact h2 H hH (by omega) hmax
  · by_cases hle : Nat.card H ≤ 23040
    · obtain ⟨K, hKfin, hKcard⟩ := exists_hyperoctahedral 6
      have h46080 : 46080 = Nat.card K := by norm_num at hKcard; exact hKcard.symm
      exact ⟨K, hKfin, by omega⟩
    · exact h3 H hH (by omega) hmax

end OMA.R_oeis_a085495_R1_H1_R2_H1_R1
