import OMAStatements.S_mo_436293

namespace OMA.S_mo_436293

open scoped BigOperators InnerProductSpace
open Module.End

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private def asEnd {n : ℕ} (ρ : Action n V)
    (g : Equiv.Perm (Fin n)) : Module.End ℂ V :=
  (ρ g).toLinearEquiv.toLinearMap

private theorem asEnd_mul {n : ℕ} (ρ : Action n V) (g h : Equiv.Perm (Fin n)) :
    asEnd ρ (g * h) = asEnd ρ g * asEnd ρ h := by
  rw [asEnd, map_mul]
  rfl

private theorem swap_lt_iff {n : ℕ} {a i j x : Fin n} (ha : a < i) (hi : i < j) :
    Equiv.swap a i x < j ↔ x < j := by
  by_cases hxa : x = a
  · subst x
    simp [hi, ha.trans hi]
  by_cases hxi : x = i
  · subst x
    simp [hi, ha.trans hi]
  simp [Equiv.swap_apply_of_ne_of_ne hxa hxi]

private theorem swap_commutes {n : ℕ} (ρ : Action n V) {a i j : Fin n}
    (ha : a < i) (hi : i < j) :
    Commute (asEnd ρ (Equiv.swap a i)) (jucys ρ j) := by
  classical
  let p := Equiv.swap a i
  have hpj : p j = j := Equiv.swap_apply_of_ne_of_ne (ha.trans hi).ne' hi.ne'
  change asEnd ρ p * jucys ρ j = jucys ρ j * asEnd ρ p
  change asEnd ρ p * (∑ x ∈ Finset.Iio j, asEnd ρ (Equiv.swap x j)) =
    (∑ x ∈ Finset.Iio j, asEnd ρ (Equiv.swap x j)) * asEnd ρ p
  simp only [Finset.mul_sum, Finset.sum_mul, ← asEnd_mul]
  apply Finset.sum_equiv p
  · intro x
    simpa only [Finset.mem_Iio] using (swap_lt_iff (x := x) ha hi).symm
  · intro x _
    congr 1
    simpa only [hpj] using (Equiv.mul_swap_eq_swap_mul p x j)

private theorem jucys_commutes {n : ℕ} (ρ : Action n V) {i j : Fin n}
    (h : i < j) : Commute (jucys ρ i) (jucys ρ j) := by
  change (∑ a ∈ Finset.Iio i, asEnd ρ (Equiv.swap a i)) * jucys ρ j =
    jucys ρ j * (∑ a ∈ Finset.Iio i, asEnd ρ (Equiv.swap a i))
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact swap_commutes ρ (Finset.mem_Iio.mp ha) h

private theorem jucys_symmetric {n : ℕ} (ρ : Action n V) (i : Fin n) :
    (jucys ρ i).IsSymmetric := by
  intro x y
  simp only [jucys, LinearMap.sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro a _
  let e := ρ (Equiv.swap a i)
  change ⟪e x, y⟫_ℂ = ⟪x, e y⟫_ℂ
  have he : e (e y) = y := by
    change ((ρ (Equiv.swap a i) * ρ (Equiv.swap a i)) y) = y
    rw [← map_mul, Equiv.swap_mul_self, map_one]
    rfl
  calc
    ⟪e x, y⟫_ℂ = ⟪e x, e (e y)⟫_ℂ := by rw [he]
    _ = ⟪x, e y⟫_ℂ := e.inner_map_map x (e y)

end OMA.S_mo_436293

open OMA.S_mo_436293 Module.End

theorem OMA.solution : type_of% @OMA.S_mo_436293.main := by
  intro V W _ _ _ _
  constructor
  · intro n _ ρ
    classical
    apply LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute (jucys_symmetric ρ)
    intro i j h
    rcases lt_or_gt_of_ne h with hij | hji
    · exact jucys_commutes ρ hij
    · exact (jucys_commutes ρ hji).symm
  · intro n ρ σ f hf χ v hv
    change v ∈ (⨅ i, eigenspace (jucys ρ i) (χ i)) at hv
    change f v ∈ (⨅ i, eigenspace (jucys σ i) (χ i))
    rw [Submodule.mem_iInf] at hv ⊢
    intro i
    rw [mem_eigenspace_iff]
    have hv' := mem_eigenspace_iff.mp (hv i)
    calc
      jucys σ i (f v) = f (jucys ρ i v) := by
        simp only [jucys, LinearMap.sum_apply, map_sum]
        apply Finset.sum_congr rfl
        intro a _
        exact (hf (Equiv.swap a i) v).symm
      _ = χ i • f v := by rw [hv', map_smul]

