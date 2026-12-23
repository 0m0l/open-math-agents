import OMAStatements.S_mo_436293

open OMA.S_mo_436293
open scoped BigOperators
open Module.End

namespace OMA.P_mo_436293

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

abbrev op {n : ℕ} (ρ : Action n V) (g : Equiv.Perm (Fin n)) : Module.End ℂ V :=
  (ρ g).toLinearEquiv.toLinearMap

lemma op_mul {n : ℕ} (ρ : Action n V) (g h : Equiv.Perm (Fin n)) :
    op ρ (g * h) = op ρ g * op ρ h := by
  unfold op
  rw [map_mul]
  rfl

lemma symm_j {n : ℕ} (ρ : Action n V) (i : Fin n) :
    (jucys ρ i).IsSymmetric := by
  unfold jucys
  apply LinearMap.isSymmetric_sum
  intro a ha x y
  change inner ℂ (ρ (Equiv.swap a i) x) y =
    inner ℂ x (ρ (Equiv.swap a i) y)
  have hs : ρ (Equiv.swap a i) * ρ (Equiv.swap a i) = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have hy : ρ (Equiv.swap a i) (ρ (Equiv.swap a i) y) = y :=
    congrArg (fun e : V ≃ₗᵢ[ℂ] V => e y) hs
  simpa only [hy] using
    (ρ (Equiv.swap a i)).inner_map_map x (ρ (Equiv.swap a i) y)

lemma comm_swap_j {n : ℕ} (ρ : Action n V) {a i j : Fin n}
    (hai : a < i) (hij : i < j) :
    Commute (op ρ (Equiv.swap a i)) (jucys ρ j) := by
  have haj : a < j := lt_trans hai hij
  let p : Equiv.Perm (Fin n) := Equiv.swap a i
  have hpj : p j = j := Equiv.swap_apply_of_ne_of_ne haj.ne.symm hij.ne.symm
  have hp : ∀ b : Fin n, b ∈ Finset.Iio j ↔ p b ∈ Finset.Iio j := by
    intro b
    simp only [Finset.mem_Iio, p, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · subst b
      exact iff_of_true haj hij
    · subst b
      exact iff_of_true hij haj
    · rfl
  change op ρ p * (∑ b ∈ Finset.Iio j, op ρ (Equiv.swap b j)) =
    (∑ b ∈ Finset.Iio j, op ρ (Equiv.swap b j)) * op ρ p
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_equiv p hp
  intro b hb
  rw [← op_mul, ← op_mul, Equiv.mul_swap_eq_swap_mul, hpj]

lemma comm_j_lt {n : ℕ} (ρ : Action n V) {i j : Fin n} (h : i < j) :
    Commute (jucys ρ i) (jucys ρ j) := by
  unfold jucys at *
  apply Commute.sum_left
  intro a ha
  exact comm_swap_j ρ (Finset.mem_Iio.mp ha) h

lemma comm_j {n : ℕ} (ρ : Action n V) :
    Pairwise (fun i j => Commute (jucys ρ i) (jucys ρ j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact comm_j_lt ρ h
  · exact (comm_j_lt ρ h).symm

end OMA.P_mo_436293

open OMA.P_mo_436293

theorem OMA.solution : type_of% @OMA.S_mo_436293.main := by
  intro V W _ _ _ _
  constructor
  · intro n _ ρ
    classical
    exact LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
      (symm_j ρ) (comm_j ρ)
  · intro n ρ σ f hf χ v hv
    unfold Joint at hv ⊢
    rw [Submodule.mem_iInf] at hv ⊢
    intro i
    rw [mem_eigenspace_iff] at ⊢
    have he := mem_eigenspace_iff.mp (hv i)
    have hcomm : f (jucys ρ i v) = jucys σ i (f v) := by
      simp only [jucys, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl (fun a ha => hf (Equiv.swap a i) v)
    rw [← hcomm, he, map_smul]
