import OMAStatements.S_mo_430763

/-!
A counterexample using the positively graded submonoid of ℕ × S₃.
Write X, U, V for the basis elements of degree one corresponding to the
identity, a three-cycle, and a transposition. The relation X V U = U² V
makes X times the commutator of V with U - X equal to U (U - X) V.
As U and V both have augmentation one, membership of U - X in one
power of the augmentation ideal implies membership in the next.
-/

namespace GradedAugmentationCounterexample

open OMA.S_mo_430763

section Augmentation

variable {M : Type*} [Monoid M]

private noncomputable abbrev augmentation : MonoidAlgebra ℤ M →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ)

private noncomputable abbrev powers (M : Type*) [Monoid M] (n : ℕ) :
    AddSubgroup (MonoidAlgebra ℤ M) :=
  idealPow (augIdeal M) n

private theorem mul_mem_next {n : ℕ} {a b : MonoidAlgebra ℤ M}
    (ha : a ∈ augIdeal M) (hb : b ∈ powers M n) :
    a * b ∈ powers M (n + 1) := by
  change a * b ∈ AddSubgroup.closure
    {z | ∃ x ∈ augIdeal M, ∃ y ∈ powers M n, z = x * y}
  exact AddSubgroup.subset_closure ⟨a, ha, b, hb, rfl⟩

private theorem mul_mem_power (a : MonoidAlgebra ℤ M) {n : ℕ}
    {b : MonoidAlgebra ℤ M} (hb : b ∈ powers M n) :
    a * b ∈ powers M n := by
  cases n with
  | zero => simp [powers, idealPow]
  | succ n =>
    change b ∈ AddSubgroup.closure
      {z | ∃ x ∈ augIdeal M, ∃ y ∈ powers M n, z = x * y} at hb
    refine AddSubgroup.closure_induction
      (p := fun z _ => a * z ∈ powers M (n + 1)) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      change augmentation x = 0 at hx
      rw [← mul_assoc]
      exact mul_mem_next (show a * x ∈ augIdeal M by
        change augmentation (a * x) = 0
        rw [map_mul, hx, mul_zero]) hy
    · rw [mul_zero]
      exact (powers M (n + 1)).zero_mem
    · intro x y _ _ hx hy
      rw [mul_add]
      exact (powers M (n + 1)).add_mem hx hy
    · intro x _ hx
      rw [mul_neg]
      exact (powers M (n + 1)).neg_mem hx

private theorem mem_next_mul {a : MonoidAlgebra ℤ M} (ha : a ∈ augIdeal M)
    {n : ℕ} {b : MonoidAlgebra ℤ M} (hb : b ∈ powers M n) :
    b * a ∈ powers M (n + 1) := by
  induction n generalizing b with
  | zero =>
    have hba : b * a ∈ augIdeal M := by
      change augmentation a = 0 at ha
      change augmentation (b * a) = 0
      rw [map_mul, ha, mul_zero]
    simpa only [mul_one] using
      mul_mem_next hba (show (1 : MonoidAlgebra ℤ M) ∈ powers M 0 by
        simp [powers, idealPow])
  | succ n ih =>
    change b ∈ AddSubgroup.closure
      {z | ∃ x ∈ augIdeal M, ∃ y ∈ powers M n, z = x * y} at hb
    refine AddSubgroup.closure_induction
      (p := fun z _ => z * a ∈ powers M (n + 1 + 1)) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [mul_assoc]
      exact mul_mem_next hx (ih hy)
    · rw [zero_mul]
      exact (powers M (n + 1 + 1)).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]
      exact (powers M (n + 1 + 1)).add_mem hx hy
    · intro x _ hx
      rw [neg_mul]
      exact (powers M (n + 1 + 1)).neg_mem hx

end Augmentation

private def gradedMonoid : Submonoid (Multiplicative ℕ × Equiv.Perm (Fin 3)) where
  carrier := {a | a.1.toAdd = 0 → a.2 = 1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb h
    change a.1.toAdd + b.1.toAdd = 0 at h
    change a.2 * b.2 = 1
    rw [ha (by omega), hb (by omega), mul_one]

private abbrev G := ↥gradedMonoid

private def degree (a : G) : ℕ := a.val.1.toAdd

private def degreeOne (g : Equiv.Perm (Fin 3)) : G :=
  ⟨(Multiplicative.ofAdd 1, g), by
    change (1 : ℕ) = 0 → g = 1
    omega⟩

private def rotation : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private def flip : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem gradeOne_comm (g : Equiv.Perm (Fin 3)) :
    degreeOne 1 * degreeOne g = degreeOne g * degreeOne 1 := by
  apply Subtype.ext
  exact Prod.ext rfl (by change 1 * g = g * 1; simp)

private theorem monoid_relation :
    degreeOne 1 * degreeOne flip * degreeOne rotation =
      degreeOne rotation * degreeOne rotation * degreeOne flip := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (1 * flip) * rotation = (rotation * rotation) * flip
  rw [one_mul]
  ext i
  fin_cases i <;> decide

private theorem distinct_gradeOne : degreeOne rotation ≠ degreeOne 1 := by
  intro h
  have he := congrArg (fun a : G => a.val.2 (0 : Fin 3)) h
  exact (by decide : rotation (0 : Fin 3) ≠ (1 : Equiv.Perm (Fin 3)) 0) he

private theorem counterexample :
    ∃ p : MonoidAlgebra ℤ G, p ≠ 0 ∧ ∀ n : ℕ, p ∈ powers G n := by
  let X := MonoidAlgebra.of ℤ G (degreeOne 1)
  let U := MonoidAlgebra.of ℤ G (degreeOne rotation)
  let V := MonoidAlgebra.of ℤ G (degreeOne flip)
  have hXU : X * U = U * X := by
    simpa only [map_mul] using
      congrArg (MonoidAlgebra.of ℤ G) (gradeOne_comm rotation)
  have hXV : X * V = V * X := by
    simpa only [map_mul] using
      congrArg (MonoidAlgebra.of ℤ G) (gradeOne_comm flip)
  have hrel : X * V * U = U * U * V := by
    simpa only [map_mul] using congrArg (MonoidAlgebra.of ℤ G) monoid_relation
  have hU : U - 1 ∈ augIdeal G := by
    change augmentation (U - 1) = 0
    simp [U, augmentation]
  have hV : V - 1 ∈ augIdeal G := by
    change augmentation (V - 1) = 0
    simp [V, augmentation]
  refine ⟨U - X, sub_ne_zero.mpr ?_, ?_⟩
  · intro h
    exact distinct_gradeOne (MonoidAlgebra.of_injective h)
  · intro n
    induction n with
    | zero => simp [powers, idealPow]
    | succ n ih =>
      have hcomm : (V - 1) * (U - X) - (U - X) * (V - 1) ∈ powers G (n + 1) :=
        (powers G (n + 1)).sub_mem (mul_mem_next hV ih) (mem_next_mul hV ih)
      have hmul :
          X * ((V - 1) * (U - X) - (U - X) * (V - 1)) =
            U * (U - X) * V := by
        calc
          _ = X * V * U - X * U * V := by
            simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, ← hXV]
            abel
          _ = U * (U - X) * V := by
            rw [hrel, mul_sub, sub_mul, ← hXU]
      have hlarge : U * (U - X) * V ∈ powers G (n + 1) :=
        hmul ▸ mul_mem_power X hcomm
      have hcorrection :
          (U - 1) * (U - X) + (U * (U - X)) * (V - 1) ∈ powers G (n + 1) :=
        (powers G (n + 1)).add_mem (mul_mem_next hU ih)
          (mem_next_mul hV (mul_mem_power U ih))
      have hdiff :
          U * (U - X) * V - ((U - 1) * (U - X) + (U * (U - X)) * (V - 1)) =
            U - X := by noncomm_ring
      exact hdiff ▸ (powers G (n + 1)).sub_mem hlarge hcorrection

end GradedAugmentationCounterexample

open GradedAugmentationCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430763.main) := by
  intro h
  obtain ⟨p, hp, hall⟩ := counterexample
  have hzero : ∀ a : G, degree a = 0 → a = 1 := by
    intro a ha
    apply Subtype.ext
    exact Prod.ext (congrArg Multiplicative.ofAdd ha) (a.property ha)
  exact hp (h G degree rfl (fun _ _ => rfl) hzero p fun n _ => hall n)
