import OMAStatements.S_mo_430763
import Mathlib

namespace OMA.P_mo_430763

open OMA.S_mo_430763

private lemma mem_next {M : Type*} [Monoid M] {n : ℕ} {x y : MonoidAlgebra ℤ M}
    (hx : x ∈ augIdeal M) (hy : y ∈ idealPow (augIdeal M) n) :
    x * y ∈ idealPow (augIdeal M) (n + 1) :=
  AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩

private lemma mul_right {M : Type*} [Monoid M] (r : MonoidAlgebra ℤ M) (n : ℕ)
    {x : MonoidAlgebra ℤ M} (hx : x ∈ idealPow (augIdeal M) n) :
    x * r ∈ idealPow (augIdeal M) n := by
  induction n generalizing x with
  | zero => simp [idealPow]
  | succ n ih =>
    rw [idealPow] at hx
    refine AddSubgroup.closure_induction
      (p := fun z _ => z * r ∈ idealPow (augIdeal M) (n + 1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [mul_assoc]
      exact mem_next ha (ih hb)
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]
      exact (idealPow (augIdeal M) (n + 1)).add_mem ha hb
    · intro a _ ha
      rw [neg_mul]
      exact (idealPow (augIdeal M) (n + 1)).neg_mem ha

private lemma mul_aug {M : Type*} [Monoid M] {r : MonoidAlgebra ℤ M} (hr : r ∈ augIdeal M)
    (n : ℕ) {x : MonoidAlgebra ℤ M} (hx : x ∈ idealPow (augIdeal M) n) :
    x * r ∈ idealPow (augIdeal M) (n + 1) := by
  induction n generalizing x with
  | zero =>
    change MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) r = 0 at hr
    have hxr : x * r ∈ augIdeal M := by
      change MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) (x * r) = 0
      simp [hr]
    simpa only [mul_one] using mem_next hxr
      (show (1 : MonoidAlgebra ℤ M) ∈ idealPow (augIdeal M) 0 from AddSubgroup.mem_top _)
  | succ n ih =>
    rw [idealPow] at hx
    refine AddSubgroup.closure_induction
      (p := fun z _ => z * r ∈ idealPow (augIdeal M) (n + 1 + 1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [mul_assoc]
      exact mem_next ha (ih hb)
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]
      exact (idealPow (augIdeal M) (n + 1 + 1)).add_mem ha hb
    · intro a _ ha
      rw [neg_mul]
      exact (idealPow (augIdeal M) (n + 1 + 1)).neg_mem ha

private abbrev GradedPerm := Multiplicative ℕ × Equiv.Perm (Fin 3)

/-- The identity is the only element of degree zero. -/
private def positiveMonoid : Submonoid GradedPerm where
  carrier := {x | x.1.toAdd = 0 → x.2 = 1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb hz
    change a.1.toAdd = 0 → a.2 = 1 at ha
    change b.1.toAdd = 0 → b.2 = 1 at hb
    change a.1.toAdd + b.1.toAdd = 0 at hz
    change a.2 * b.2 = 1
    obtain ⟨hza, hzb⟩ := Nat.add_eq_zero_iff.mp hz
    simp [ha hza, hb hzb]

private def a : positiveMonoid :=
  ⟨(Multiplicative.ofAdd 1, Equiv.swap 0 1), by
    intro h
    change (1 : ℕ) = 0 at h
    omega⟩

private def b : positiveMonoid :=
  ⟨(Multiplicative.ofAdd 1, Equiv.swap 1 2), by
    intro h
    change (1 : ℕ) = 0 at h
    omega⟩

private lemma a_ne_b : a ≠ b := by
  intro h
  have he := congrArg (fun x : positiveMonoid => x.val.2 (0 : Fin 3)) h
  exact (by decide : a.val.2 0 ≠ b.val.2 0) he

private lemma braid : a * b * a = b * a * b := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> decide

private lemma all_powers_of_braid {M : Type*} [Monoid M] (A B : MonoidAlgebra ℤ M)
    (hA : MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) A = 1)
    (hB : MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) B = 1)
    (hbraid : A * B * A = B * A * B) (n : ℕ) :
    A - B ∈ idealPow (augIdeal M) n := by
  let D := A - B
  have hBA : 1 - B * A ∈ augIdeal M := by
    change MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) (1 - B * A) = 0
    simp [hA, hB]
  have hB₁ : B - 1 ∈ augIdeal M := by
    change MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) (B - 1) = 0
    simp [hB]
  have hD : D =
      (1 - B * A) * D + ((B - 1) * D - D * (B - 1)) * A := by
    calc
      D = D - (A * B * A - B * A * B) := by rw [hbraid, sub_self, sub_zero]
      _ = _ := by dsimp [D]; noncomm_ring
  change D ∈ idealPow (augIdeal M) n
  induction n with
  | zero => simp [idealPow]
  | succ n ih =>
    rw [hD]
    exact (idealPow (augIdeal M) (n + 1)).add_mem (mem_next hBA ih)
      (mul_right A (n + 1) ((idealPow (augIdeal M) (n + 1)).sub_mem
        (mem_next hB₁ ih) (mul_aug hB₁ n ih)))

end OMA.P_mo_430763

open OMA.P_mo_430763 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430763.main) := by
  intro h
  let A := MonoidAlgebra.of ℤ positiveMonoid a
  let B := MonoidAlgebra.of ℤ positiveMonoid b
  have hbraid : A * B * A = B * A * B := by
    simpa only [map_mul] using congrArg (MonoidAlgebra.of ℤ positiveMonoid) braid
  have hA : MonoidAlgebra.lift ℤ ℤ positiveMonoid (1 : positiveMonoid →* ℤ) A = 1 := by
    simp [A]
  have hB : MonoidAlgebra.lift ℤ ℤ positiveMonoid (1 : positiveMonoid →* ℤ) B = 1 := by
    simp [B]
  have hzero := h positiveMonoid (fun x => x.val.1.toAdd) rfl (fun _ _ => rfl)
    (fun x hx => Subtype.ext (Prod.ext hx (x.property hx)))
    (A - B) (fun n _ => all_powers_of_braid A B hA hB hbraid n)
  exact a_ne_b (MonoidAlgebra.of_injective (sub_eq_zero.mp hzero))
