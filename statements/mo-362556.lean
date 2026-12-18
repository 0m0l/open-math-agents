import Mathlib

/-!
# The number of uniformly finite subgroups of some Lie groups

Let G be SO(n), SU(n), or Sp(n), and let F_m be the set of G-conjugacy classes of finite
subgroups of G of order at most m. Is F_m finite for every n and m (i.e., bounded in cardinality
by a finite constant C(n, m))?

Here SO(n) is `Matrix.specialOrthogonalGroup (Fin n) ℝ`, SU(n) is
`Matrix.specialUnitaryGroup (Fin n) ℂ`, and the compact symplectic group Sp(n) is realized in
standard form as `U(2n) ∩ Sp(2n, ℂ)` via `Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ` and
`Matrix.symplecticGroup (Fin n) ℂ`.

Source: https://mathoverflow.net/questions/362556
Credit: @Andyi955
-/

namespace OMA.S_mo_362556

/-- The compact symplectic group `Sp(n)`, realized as `U(2n) ∩ Sp(2n, ℂ)`. -/
def compactSymplecticGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) where
  carrier := {A | (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ Matrix.symplecticGroup (Fin n) ℂ}
  mul_mem' {A B} hA hB := Submonoid.mul_mem (Matrix.symplecticGroup (Fin n) ℂ) hA hB
  one_mem' := Submonoid.one_mem (Matrix.symplecticGroup (Fin n) ℂ)
  inv_mem' {A} hA := by
    change star (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈ Matrix.symplecticGroup (Fin n) ℂ
    have hmap : star (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) =
        (Matrix.transpose (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)).map (starRingEnd ℂ) := by
      ext i j
      rfl
    rw [hmap]
    exact SymplecticGroup.map_mem (SymplecticGroup.transpose_mem hA) (starRingEnd ℂ)

/-- The type of finite subgroups of `G` of order at most `m`. -/
def FiniteSubgroupBounded (G : Type*) [Group G] (m : ℕ) : Type _ :=
  {H : Subgroup G // Finite H ∧ Nat.card H ≤ m}

/-- Conjugacy equivalence relation on finite subgroups of `G` of order at most `m`. -/
def conjugateSubgroupSetoid (G : Type*) [Group G] (m : ℕ) :
    Setoid (FiniteSubgroupBounded G m) where
  r H₁ H₂ := ∃ g : G, Subgroup.map (MulAut.conj g).toMonoidHom H₁.1 = H₂.1
  iseqv :=
    { refl := fun H => ⟨1, by ext x; simp⟩
      symm := fun {H₁ H₂} ⟨g, hg⟩ =>
        ⟨g⁻¹, by
          rw [← hg, Subgroup.map_map]
          have hcomp : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
              MonoidHom.id G := by
            ext x
            simp [MulAut.conj_apply]
            group
          rw [hcomp, Subgroup.map_id]⟩
      trans := fun {H₁ H₂ H₃} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ =>
        ⟨g₂ * g₁, by
          rw [← h₂, ← h₁, Subgroup.map_map]
          have hcomp : (MulAut.conj g₂).toMonoidHom.comp (MulAut.conj g₁).toMonoidHom =
              (MulAut.conj (g₂ * g₁)).toMonoidHom := by
            ext x
            simp [MulAut.conj_apply, mul_assoc]
          rw [hcomp]⟩ }

/-- For `G ∈ {SO(n), SU(n), Sp(n)}`, the collection `F_m` of `G`-conjugacy classes of finite
subgroups of `G` of order at most `m` is finite for every `n` and `m`. -/
theorem main :
    ∀ n m : ℕ,
      Finite (Quotient (conjugateSubgroupSetoid (Matrix.specialOrthogonalGroup (Fin n) ℝ) m)) ∧
      Finite (Quotient (conjugateSubgroupSetoid (Matrix.specialUnitaryGroup (Fin n) ℂ) m)) ∧
      Finite (Quotient (conjugateSubgroupSetoid (compactSymplecticGroup n) m)) := by
  sorry

end OMA.S_mo_362556
